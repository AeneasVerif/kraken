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
# FrameCalc V2.10 Eberly Multi-Hole Bridging WP Proofs (`21`–`24`)

`Γ`-parametric FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`,
`0 sorry`, `0 maxHeartbeats`, `100%` `#assert_std3`) WP proofs for functions `21`–`24`:
* `21`: `brep_vk_eberly_pick_dup_wp`
* `22`: `brep_vk_find_eberly_bridge_wp`
* `23`: `brep_vk_ear_prep_holes_wp`
* `24`: `brep_vk_ear_bridge_all_wp`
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

private theorem ear_ld_u64 {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {base i : BitVec 64} {xs : List Nat} {k : BitVec 64 → Expr Val Cont rs}
    (hRo : VkPolyU64RoArrayAt base xs m) (hi : i.toNat < xs.length)
    (hk : wp Γ Q X (k (BitVec.ofNat 64 (xs[i.toNat]'hi))) m) :
    wp Γ Q X (Expr.load i64 (Arg.var (base + i * 8#64)) k) m := by
  rw [vkPoly_bv64_mul_stride base i 8 (by decide)]
  exact ⟨_, (hRo.2 i.toNat hi).2, hk⟩

private theorem ear_ld_pt2_u {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {base i : BitVec 64} {pts : List VkPolyPt2Model} {k : BitVec 64 → Expr Val Cont rs}
    (hRo : VkPolyPt2RoArrayAt base pts m) (hi : i.toNat < pts.length)
    (hk : wp Γ Q X (k (BitVec.ofInt 64 (pts[i.toNat]'hi).u)) m) :
    wp Γ Q X (Expr.load i64 (Arg.var (base + i * 16#64)) k) m := by
  rw [vkPoly_bv64_mul_stride base i 16 (by decide)]
  exact ⟨_, (hRo.2 i.toNat hi).2.2.1, hk⟩

private theorem ear_ld_pt2_v {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {base i : BitVec 64} {pts : List VkPolyPt2Model} {k : BitVec 64 → Expr Val Cont rs}
    (hRo : VkPolyPt2RoArrayAt base pts m) (hi : i.toNat < pts.length)
    (hk : wp Γ Q X (k (BitVec.ofInt 64 (pts[i.toNat]'hi).v)) m) :
    wp Γ Q X (Expr.load i64 (Arg.var (base + i * 16#64 + 8#64)) k) m := by
  rw [vkPoly_bv64_mul_stride base i 16 (by decide)]
  exact ⟨_, (hRo.2 i.toNat hi).2.2.2, hk⟩

private theorem ear_ring_lt {ring : List Nat} {pts : List VkPolyPt2Model} {i : Nat}
    (hAll : ∀ k, k < ring.length → ring.getD k 0 < pts.length) (hi : i < ring.length) :
    ring[i]'hi < pts.length := by
  have h := hAll i hi
  rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at h

private theorem ear_inc_dec {i : BitVec 64} {n : Nat} (hi : i.toNat < n) (hn : n < 2 ^ 64) :
    n - (i + 1).toNat < n - i.toNat := by
  have := vkPoly_bv64_add1_toNat (x := i) (by omega); omega

private theorem ear_inc_le {i : BitVec 64} {n : Nat} (hi : i.toNat < n) (hn : n < 2 ^ 64) :
    (i + 1).toNat ≤ n := by
  have := vkPoly_bv64_add1_toNat (x := i) (by omega); omega

/-! ## 1. `21`: `brep_vk_eberly_pick_dup_wp` -/

public theorem brep_vk_eberly_pick_dup_wp (Γ : Env)
    (hOri : Γ.Has "brep_vk_orient2d" brepVkOrient2dSpec) :
    ∀ xs m Q X, brepVkEberlyPickDupSpec xs m Q X →
      Func.wp Γ brep_vk_eberly_pick_dup.body xs m Q X := by
  dsimp only [brep_vk_eberly_pick_dup]
  rintro ⟨ptsPtr, ringPtr, rlenBv, mIdxBv, bestPosBv, ⟨⟩⟩ m Q X
    ⟨pts, ring, hPts, hRing, hRLen, hRLen3, hMLt, hBpLt, hRingLt, hQ⟩
  have hPts64 : pts.length < 2 ^ 64 := Nat.lt_trans hPts.1 (by decide)
  have hRing64 : ring.length < 2 ^ 64 := Nat.lt_trans hRing.1 (by decide)
  dsimp only [Func.wp, brep_vk_eberly_pick_dup_body]
  sym =>
  fsteps_nogrp; ftactic => apply ear_ld_pt2_u hPts hMLt
  fsteps_nogrp; ftactic => apply ear_ld_pt2_v hPts hMLt
  fsteps_nogrp; ftactic => apply ear_ld_u64 hRing (by omega)
  ftactic =>
  floop_inv
    (inv := fun (chosen, r, ()) ml => m = ml ∧ r.toNat ≤ rlenBv.toNat ∧ chosen.toNat < rlenBv.toNat)
    (μ := fun (_, r, ()) => rlenBv.toNat - r.toNat)
  · fjump; exact ⟨rfl, Nat.zero_le _, hBpLt⟩
  rename_i ihR hrLe hChLt
  sym =>
  fsteps_nogrp
  · ftactic =>
      have hrLt : r.toNat < rlenBv.toNat := by assumption
      have hrRL : r.toNat < ring.length := by omega
      apply wp_join_group (ts := [i64])
        (P := fun (ch', ()) ml' => m = ml' ∧ ch'.toNat < rlenBv.toNat)
      · rintro _Jr ⟨ch', ⟨⟩⟩ ml' ⟨rfl, hCh'⟩
        sym =>
        fsteps_nogrp
        · ftactic => exact ear_inc_dec hrLt (by omega)
        ftactic => exact ⟨rfl, ear_inc_le hrLt (by omega), hCh'⟩
      · intro Jr hJr
        sym =>
        ftactic => apply ear_ld_u64 hRing hrRL
        fsteps_nogrp
        · ftactic =>
            apply wp_join_group (ts := [i64])
              (P := fun (rp, ()) ml1 => m = ml1 ∧ rp.toNat < rlenBv.toNat)
            · rintro _Jrp ⟨rp, ⟨⟩⟩ ml1 ⟨rfl, hrpLt⟩
              apply wp_join_group (ts := [i64])
                (P := fun (rn, ()) ml2 => m = ml2 ∧ rn.toNat < rlenBv.toNat)
              · rintro _Jrn ⟨rn, ⟨⟩⟩ ml2 ⟨rfl, hrnLt⟩
                sym =>
                fsteps_nogrp; ftactic => apply ear_ld_u64 hRing (by omega)
                fsteps_nogrp; ftactic =>
                  apply ear_ld_pt2_u hPts (by
                    rw [vkPoly_bv64_ofNat_toNat (hRing.2 rp.toNat (by omega)).1]
                    exact ear_ring_lt hRingLt (by omega))
                fsteps_nogrp; ftactic => apply ear_ld_u64 hRing (by omega)
                fsteps_nogrp; ftactic =>
                  apply ear_ld_pt2_v hPts (by
                    rw [vkPoly_bv64_ofNat_toNat (hRing.2 rp.toNat (by omega)).1]
                    exact ear_ring_lt hRingLt (by omega))
                fsteps_nogrp; ftactic => apply ear_ld_u64 hRing hrRL
                fsteps_nogrp; ftactic =>
                  apply ear_ld_pt2_u hPts (by
                    rw [vkPoly_bv64_ofNat_toNat (hRing.2 r.toNat hrRL).1]
                    exact ear_ring_lt hRingLt hrRL)
                fsteps_nogrp; ftactic => apply ear_ld_u64 hRing hrRL
                fsteps_nogrp; ftactic =>
                  apply ear_ld_pt2_v hPts (by
                    rw [vkPoly_bv64_ofNat_toNat (hRing.2 r.toNat hrRL).1]
                    exact ear_ring_lt hRingLt hrRL)
                fsteps_nogrp; ftactic => apply ear_ld_u64 hRing (by omega)
                fsteps_nogrp; ftactic =>
                  apply ear_ld_pt2_u hPts (by
                    rw [vkPoly_bv64_ofNat_toNat (hRing.2 rn.toNat (by omega)).1]
                    exact ear_ring_lt hRingLt (by omega))
                fsteps_nogrp; ftactic => apply ear_ld_u64 hRing (by omega)
                fsteps_nogrp; ftactic =>
                  apply ear_ld_pt2_v hPts (by
                    rw [vkPoly_bv64_ofNat_toNat (hRing.2 rn.toNat (by omega)).1]
                    exact ear_ring_lt hRingLt (by omega))
                fsteps_nogrp
                ftactic =>
                  apply wp_call_of_spec; apply hOri; dsimp only [vals, Arg.val, brepVkOrient2dSpec]
                fsteps_nogrp
                ftactic =>
                  apply wp_call_of_spec; apply hOri; dsimp only [vals, Arg.val, brepVkOrient2dSpec]
                fsteps_nogrp
                ftactic =>
                  apply wp_call_of_spec; apply hOri; dsimp only [vals, Arg.val, brepVkOrient2dSpec]
                fsteps
                all_goals ftactic => first | exact ⟨rfl, hrLt⟩ | exact ⟨rfl, hChLt⟩
              · intro Jrn hJrn
                sym =>
                fsteps
                · ftactic => exact ⟨rfl, show (0 : Nat) < rlenBv.toNat by omega⟩
                · ftactic =>
                    dsimp only [lift2]
                    have hInc := vkPoly_bv64_add1_toNat (x := r) (by omega)
                    have hne : (r + 1).toNat ≠ rlenBv.toNat := fun h =>
                      (by assumption : r + 1 ≠ rlenBv) (BitVec.eq_of_toNat_eq h)
                    exact ⟨rfl, by omega⟩
            · intro Jrp hJrp
              sym =>
              fsteps
              · ftactic =>
                  have hpos : (0 : BitVec 64).toNat < r.toNat := by assumption
                  have hsub : (r - (1 : BitVec 64)).toNat = r.toNat - 1 := by
                    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; show 1 ≤ r.toNat; omega)]
                    rfl
                  exact ⟨rfl, by omega⟩
              · ftactic =>
                  have hsub : (rlenBv - (1 : BitVec 64)).toNat = rlenBv.toNat - 1 := by
                    rw [BitVec.toNat_sub_of_le
                      (by rw [BitVec.le_def]; show 1 ≤ rlenBv.toNat; omega)]
                    rfl
                  exact ⟨rfl, by omega⟩
        · ftactic => exact ⟨rfl, hChLt⟩
  ftactic => exact hChLt

#assert_std3 brep_vk_eberly_pick_dup_wp

/-! ## 2. Local Helpers for `22`–`25` -/

private theorem ear_add_vi {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (h : wp Γ Q X (k (a + b, ())) m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var a, Arg.imm b, ())) k) m := h

private theorem ear_add_vv {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (h : wp Γ Q X (k (a + b, ())) m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var a, Arg.var b, ())) k) m := h

private theorem ear_sub_vv {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (h : wp Γ Q X (k (a - b, ())) m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.sub i64) (Arg.var a, Arg.var b, ())) k) m := h

private theorem ear_sub_vi {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (h : wp Γ Q X (k (a - b, ())) m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.sub i64) (Arg.var a, Arg.imm b, ())) k) m := h

private theorem ear_mul_vi {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (h : wp Γ Q X (k (a * b, ())) m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var a, Arg.imm b, ())) k) m := h

private theorem ear_mul_iv {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (h : wp Γ Q X (k (a * b, ())) m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.mul i64) (Arg.imm a, Arg.var b, ())) k) m := h

private theorem ear_mul_vv {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (h : wp Γ Q X (k (a * b, ())) m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var a, Arg.var b, ())) k) m := h

private theorem ear_load_u64 {m : Mem 64} {base i : BitVec 64} {xs : List Nat}
    (hRo : VkPolyU64RoArrayAt base xs m) (hi : i.toNat < xs.length) :
    loadVal m i64 (base + i * 8) = some (BitVec.ofNat 64 (xs[i.toNat]'hi)) := by
  change loadVal m i64 (base + i * 8#64) = _
  rw [vkPoly_bv64_mul_stride base i 8 (by decide)]; exact (hRo.2 i.toNat hi).2

private theorem ear_load_pt2_u {m : Mem 64} {base i : BitVec 64} {pts : List VkPolyPt2Model}
    (hRo : VkPolyPt2RoArrayAt base pts m) (hi : i.toNat < pts.length) :
    loadVal m i64 (base + i * 16) = some (BitVec.ofInt 64 (pts[i.toNat]'hi).u) := by
  change loadVal m i64 (base + i * 16#64) = _
  rw [vkPoly_bv64_mul_stride base i 16 (by decide)]; exact (hRo.2 i.toNat hi).2.2.1

private theorem ear_load_pt2_v {m : Mem 64} {base i : BitVec 64} {pts : List VkPolyPt2Model}
    (hRo : VkPolyPt2RoArrayAt base pts m) (hi : i.toNat < pts.length) :
    loadVal m i64 (base + i * 16 + 8) = some (BitVec.ofInt 64 (pts[i.toNat]'hi).v) := by
  change loadVal m i64 (base + i * 16#64 + 8#64) = _
  rw [vkPoly_bv64_mul_stride base i 16 (by decide)]; exact (hRo.2 i.toNat hi).2.2.2

private theorem ear_pt2_frame {A : Mem 64 → Prop} {mR m : Mem 64} {base : BitVec 64}
    {pts : List VkPolyPt2Model} (hm : (A ⋆ Eq mR) m) (h : VkPolyPt2RoArrayAt base pts mR) :
    VkPolyPt2RoArrayAt base pts m :=
  ⟨h.1, fun i hi => by
    have ⟨h1, h2, l1, l2⟩ := h.2 i hi
    exact ⟨h1, h2, vkPoly_load_eq hm l1, vkPoly_load_eq hm l2⟩⟩

private theorem ear_lp2_frame {A : Mem 64 → Prop} {mR m : Mem 64} {base : BitVec 64}
    {lps : List VkPolyLoop2Model} (hm : (A ⋆ Eq mR) m) (h : VkPolyLoop2RoArrayAt base lps mR) :
    VkPolyLoop2RoArrayAt base lps m :=
  ⟨h.1, fun i hi => by
    have ⟨h1, h2, l1, l2⟩ := h.2 i hi
    exact ⟨h1, h2, vkPoly_load_eq hm l1, vkPoly_load_eq hm l2⟩⟩

private theorem ear_bound_ok {v : Int} (hv : vkPolyInI64 v)
    (h : ¬ BitVec.toNat (524288 : BitVec 64) <
      (BitVec.ofInt 64 v + (262144 : BitVec 64)).toNat) :
    -vkPolyCoordBound ≤ v ∧ v ≤ vkPolyCoordBound := by
  rw [BitVec.toNat_add] at h
  exact vkPoly_bv64_bound_ok hv (B := 262144) (by decide) h

/-! ## 3. `22`: `brep_vk_find_eberly_bridge_wp` -/

public theorem brep_vk_find_eberly_bridge_wp (Γ : Env)
    (hOri : Γ.Has "brep_vk_orient2d" brepVkOrient2dSpec)
    (hDup : Γ.Has "brep_vk_eberly_pick_dup" brepVkEberlyPickDupSpec) :
    ∀ xs m Q X, brepVkFindEberlyBridgeSpec xs m Q X →
      Func.wp Γ brep_vk_find_eberly_bridge.body xs m Q X := by
  dsimp only [brep_vk_find_eberly_bridge]
  rintro ⟨ptsPtr, ringPtr, rlenBv, mIdxBv, ⟨⟩⟩ m Q X
    ⟨pts, ring, hPts, hRing, hRLen, hMLt, hRingLt, hQ⟩
  have hRL58 : rlenBv.toNat < 2 ^ 58 := hRLen ▸ hRing.1
  dsimp only [Func.wp, brep_vk_find_eberly_bridge_body]
  apply vkPoly_wp_let; dsimp only [Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
  apply vkPoly_wp_jnz; · (intro _; exact hQ rlenBv (Nat.le_refl _))
  intro hcGe3
  have hRLen3 : 3 ≤ rlenBv.toNat := by
    have h := vkPoly_ult_false hcGe3; rw [show (3 : BitVec 64).toNat = 3 from rfl] at h; omega
  apply ear_mul_vi; dsimp only; apply ear_add_vv; dsimp only
  apply vkPoly_wp_load64 (ear_load_pt2_u hPts hMLt)
  apply ear_mul_vi; dsimp only; apply ear_add_vv; dsimp only; apply ear_add_vi; dsimp only
  apply vkPoly_wp_load64 (ear_load_pt2_v hPts hMLt)
  -- Loop 1 (`k < ring_len`): find closest +u horizontal ray intersection edge
  floop_inv
    (inv := fun (found, _bestNum, _bestDen, bestEdge, bestPPos, k, ()) ml =>
      m = ml ∧ k.toNat ≤ rlenBv.toNat ∧
      (found ≠ 0#64 → bestEdge.toNat < rlenBv.toNat ∧ bestPPos.toNat < rlenBv.toNat))
    (μ := fun (_, _, _, _, _, k, ()) => rlenBv.toNat - k.toNat)
  · fjump; exact ⟨rfl, Nat.zero_le _, fun h => absurd rfl h⟩
  rename_i ih1 hkLe hFoundOk
  constructor
  · intro hcKLt
    dsimp only [Arg.val] at hcKLt
    have hkLt : k.toNat < rlenBv.toNat := vkPoly_ult_true hcKLt
    have hkRL : k.toNat < ring.length := by omega
    apply ear_add_vi; dsimp only
    apply wp_join_group (ts := [i64]) (P := fun (kn, ()) ml' => m = ml' ∧ kn.toNat < rlenBv.toNat)
    · rintro _Jkn ⟨kn, ⟨⟩⟩ ml' ⟨rfl, hknLt⟩
      simp only [Blocks.get]
      have hknRL : kn.toNat < ring.length := by omega
      have hRkLt : (BitVec.ofNat 64 (ring[k.toNat]'hkRL)).toNat < pts.length := by
        rw [vkPoly_bv64_ofNat_toNat (hRing.2 k.toNat hkRL).1]; exact ear_ring_lt hRingLt hkRL
      have hRknLt : (BitVec.ofNat 64 (ring[kn.toNat]'hknRL)).toNat < pts.length := by
        rw [vkPoly_bv64_ofNat_toNat (hRing.2 kn.toNat hknRL).1]; exact ear_ring_lt hRingLt hknRL
      dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
      refine ⟨_, ear_load_u64 hRing hkRL, _, ear_load_pt2_u hPts hRkLt,
        _, ear_load_u64 hRing hkRL, _, ear_load_pt2_v hPts hRkLt,
        _, ear_load_u64 hRing hknRL, _, ear_load_pt2_u hPts hRknLt,
        _, ear_load_u64 hRing hknRL, _, ear_load_pt2_v hPts hRknLt, ?_⟩
      intro Js ⟨hJs, _⟩
      have hKeep : ∀ (f bn bd be bp : BitVec 64),
          (f ≠ 0#64 → be.toNat < rlenBv.toNat ∧ bp.toNat < rlenBv.toNat) →
          Js.1 (f, bn, bd, be, bp, ()) m := by
        intro f bn bd be bp hf
        apply hJs _ m
        dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
        apply ih1 (f, bn, bd, be, bp, k + 1, ()) m (ear_inc_dec hkLt (by omega))
        exact ⟨rfl, ear_inc_le hkLt (by omega), hf⟩
      constructor
      · intro _; constructor
        · intro _; constructor
          · intro _
            intro Js1 ⟨hJs1, _⟩
            have hKeep1 : ∀ (f bn bd be bp : BitVec 64),
                (f ≠ 0#64 → be.toNat < rlenBv.toNat ∧ bp.toNat < rlenBv.toNat) →
                Js1.1 (f, bn, bd, be, bp, ()) m :=
              fun f bn bd be bp hf => hJs1 _ m (hKeep f bn bd be bp hf)
            constructor
            · intro _
              intro Jb ⟨hJb, _⟩
              have hAfterB : ∀ b : BitVec 64, Jb.1 (b, ()) m := by
                intro b; apply hJb _ m
                dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
                intro Js2 ⟨hJs2, _⟩
                have hKeep2 : ∀ (f bn bd be bp : BitVec 64),
                    (f ≠ 0#64 → be.toNat < rlenBv.toNat ∧ bp.toNat < rlenBv.toNat) →
                    Js2.1 (f, bn, bd, be, bp, ()) m :=
                  fun f bn bd be bp hf => hJs2 _ m (hKeep1 f bn bd be bp hf)
                constructor
                · intro _
                  intro Jp ⟨hJp, _⟩
                  have hSetP : ∀ bp : BitVec 64, bp.toNat < rlenBv.toNat → Jp.1 (bp, ()) m :=
                    fun bp hbp => hJp _ m (hKeep2 1#64 _ _ k bp (fun _ => ⟨hkLt, hbp⟩))
                  constructor
                  · intro _; exact hSetP k hkLt
                  · intro _; intro Jp2 ⟨hJp2, _⟩; constructor
                    · intro _; exact hJp2 _ m (hSetP kn hknLt)
                    · intro _; intro Jp3 ⟨hJp3, _⟩; constructor
                      · intro _; exact hJp3 _ m (hJp2 _ m (hSetP k hkLt))
                      · intro _; exact hJp3 _ m (hJp2 _ m (hSetP kn hknLt))
                · intro _; exact hKeep2 _ _ _ _ _ hFoundOk
              constructor
              · intro _; exact hAfterB 1#64
              · intro _; intro Jb2 ⟨hJb2, _⟩; constructor
                · intro _; exact hJb2 _ m (hAfterB 1#64)
                · intro _; exact hJb2 _ m (hAfterB 0#64)
            · intro _; exact hKeep1 _ _ _ _ _ hFoundOk
          · intro _; exact hKeep _ _ _ _ _ hFoundOk
        · intro _; exact hKeep _ _ _ _ _ hFoundOk
      · intro _; exact hKeep _ _ _ _ _ hFoundOk
    · intro Jkn hJkn
      dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
      constructor
      · intro _; exact hJkn _ m ⟨rfl, by rw [show (0 : BitVec 64).toNat = 0 from rfl]; omega⟩
      · intro hcNe
        have hInc := vkPoly_bv64_add1_toNat (x := k) (by omega)
        have hne : (k + 1).toNat ≠ rlenBv.toNat := fun h =>
          vkPoly_eq_false hcNe (BitVec.eq_of_toNat_eq h)
        exact hJkn _ m ⟨rfl, by omega⟩
  intro _
  apply vkPoly_wp_let; dsimp only [Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
  apply vkPoly_wp_jnz; · (intro _; exact hQ rlenBv (Nat.le_refl _))
  intro hcFoundNe0
  dsimp only [Arg.val] at hcFoundNe0
  have ⟨hBeLt, hBpLt⟩ := hFoundOk (vkPoly_eq_false hcFoundNe0)
  apply ear_add_vi; dsimp only
  apply wp_join_group (ts := [i64]) (P := fun (ekn, ()) ml' => m = ml' ∧ ekn.toNat < rlenBv.toNat)
  · rintro _Jekn ⟨ekn, ⟨⟩⟩ ml' ⟨rfl, heknLt⟩
    simp only [Blocks.get]
    have hBeRL : bestEdge.toNat < ring.length := by omega
    have hEknRL : ekn.toNat < ring.length := by omega
    have hBpRL : bestPPos.toNat < ring.length := by omega
    have hRbeLt : (BitVec.ofNat 64 (ring[bestEdge.toNat]'hBeRL)).toNat < pts.length := by
      rw [vkPoly_bv64_ofNat_toNat (hRing.2 bestEdge.toNat hBeRL).1]; exact ear_ring_lt hRingLt hBeRL
    have hReknLt : (BitVec.ofNat 64 (ring[ekn.toNat]'hEknRL)).toNat < pts.length := by
      rw [vkPoly_bv64_ofNat_toNat (hRing.2 ekn.toNat hEknRL).1]; exact ear_ring_lt hRingLt hEknRL
    have hRbpLt : (BitVec.ofNat 64 (ring[bestPPos.toNat]'hBpRL)).toNat < pts.length := by
      rw [vkPoly_bv64_ofNat_toNat (hRing.2 bestPPos.toNat hBpRL).1]; exact ear_ring_lt hRingLt hBpRL
    apply ear_mul_vi; dsimp only; apply ear_add_vv; dsimp only
    apply vkPoly_wp_load64 (ear_load_u64 hRing hBeRL)
    apply ear_mul_vi; dsimp only; apply ear_add_vv; dsimp only
    apply vkPoly_wp_load64 (ear_load_pt2_u hPts hRbeLt)
    apply ear_mul_vi; dsimp only; apply ear_add_vv; dsimp only
    apply vkPoly_wp_load64 (ear_load_u64 hRing hBeRL)
    apply ear_mul_vi; dsimp only; apply ear_add_vv; dsimp only; apply ear_add_vi; dsimp only
    apply vkPoly_wp_load64 (ear_load_pt2_v hPts hRbeLt)
    apply ear_mul_vi; dsimp only; apply ear_add_vv; dsimp only
    apply vkPoly_wp_load64 (ear_load_u64 hRing hEknRL)
    apply ear_mul_vi; dsimp only; apply ear_add_vv; dsimp only
    apply vkPoly_wp_load64 (ear_load_pt2_u hPts hReknLt)
    apply ear_mul_vi; dsimp only; apply ear_add_vv; dsimp only
    apply vkPoly_wp_load64 (ear_load_u64 hRing hEknRL)
    apply ear_mul_vi; dsimp only; apply ear_add_vv; dsimp only; apply ear_add_vi; dsimp only
    apply vkPoly_wp_load64 (ear_load_pt2_v hPts hReknLt)
    apply ear_mul_vi; dsimp only; apply ear_add_vv; dsimp only
    apply vkPoly_wp_load64 (ear_load_u64 hRing hBpRL)
    apply ear_mul_vi; dsimp only; apply ear_add_vv; dsimp only
    apply vkPoly_wp_load64 (ear_load_pt2_u hPts hRbpLt)
    apply ear_mul_vi; dsimp only; apply ear_add_vv; dsimp only
    apply vkPoly_wp_load64 (ear_load_u64 hRing hBpRL)
    apply ear_mul_vi; dsimp only; apply ear_add_vv; dsimp only; apply ear_add_vi; dsimp only
    apply vkPoly_wp_load64 (ear_load_pt2_v hPts hRbpLt)
    -- Loop 2 (`r < ring_len`): scan reflex vertices inside triangle (M, I, P)
    floop_inv
      (inv := fun (bestPos, _hasRef, _refDu, _refDv, _refD2, r, ()) ml =>
        m = ml ∧ r.toNat ≤ rlenBv.toNat ∧ bestPos.toNat < rlenBv.toNat)
      (μ := fun (_, _, _, _, _, r, ()) => rlenBv.toNat - r.toNat)
    · fjump; exact ⟨rfl, Nat.zero_le _, hBpLt⟩
    rename_i ih2 hrLe hBestPosLt
    constructor
    · intro hcRLt
      dsimp only [Arg.val] at hcRLt
      have hrLt : r.toNat < rlenBv.toNat := vkPoly_ult_true hcRLt
      have hrRL : r.toNat < ring.length := by omega
      have hRrLt : (BitVec.ofNat 64 (ring[r.toNat]'hrRL)).toNat < pts.length := by
        rw [vkPoly_bv64_ofNat_toNat (hRing.2 r.toNat hrRL).1]; exact ear_ring_lt hRingLt hrRL
      apply ear_mul_vi; dsimp only; apply ear_add_vv; dsimp only
      apply vkPoly_wp_load64 (ear_load_u64 hRing hrRL)
      apply ear_mul_vi; dsimp only; apply ear_add_vv; dsimp only
      apply vkPoly_wp_load64 (ear_load_pt2_u hPts hRrLt)
      apply ear_mul_vi; dsimp only; apply ear_add_vv; dsimp only
      apply vkPoly_wp_load64 (ear_load_u64 hRing hrRL)
      apply ear_mul_vi; dsimp only; apply ear_add_vv; dsimp only; apply ear_add_vi; dsimp only
      apply vkPoly_wp_load64 (ear_load_pt2_v hPts hRrLt)
      apply wp_join_group (ts := [i64, i64, i64, i64, i64])
        (P := fun (bp', _, _, _, _, ()) ml' => m = ml' ∧ bp'.toNat < rlenBv.toNat)
      · rintro _Jr ⟨bp', hr', du', dv', d2', ⟨⟩⟩ ml' ⟨rfl, hbp'Lt⟩
        simp only [Blocks.get]
        dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
        apply ih2 (bp', hr', du', dv', d2', r + 1, ()) m (ear_inc_dec hrLt (by omega))
        exact ⟨rfl, ear_inc_le hrLt (by omega), hbp'Lt⟩
      · intro Jr hJr
        have hStay : Jr (bestPos, _hasRef, _refDu, _refDv, _refD2, ()) m :=
          hJr _ m ⟨rfl, hBestPosLt⟩
        apply wp_join_group (ts := []) (P := fun _ ml' => m = ml')
        · rintro _Jc1 ⟨⟩ ml' rfl
          simp only [Blocks.get]
          apply wp_join_group (ts := []) (P := fun _ ml' => m = ml')
          · rintro _Jc2 ⟨⟩ ml' rfl
            simp only [Blocks.get]
            apply vkPoly_wp_let; dsimp only [Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
            apply vkPoly_wp_jnz
            · intro _
              apply ear_sub_vv; dsimp only
              apply wp_join_group (ts := [i64]) (P := fun _ ml' => m = ml')
              · rintro _Jit ⟨_it, ⟨⟩⟩ ml' rfl
                simp only [Blocks.get]
                dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
                intro Js ⟨hJs, _⟩
                have hStay' : Js.1 (bestPos, _hasRef, _refDu, _refDv, _refD2, ()) m :=
                  hJs _ m hStay
                constructor
                · intro _
                  intro Jdv ⟨hJdv, _⟩
                  have hAfterDv : ∀ dv : BitVec 64, Jdv.1 (dv, ()) m := by
                    intro dv; apply hJdv _ m
                    dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
                    intro Jtk ⟨hJtk, _⟩
                    have hAfterTk : ∀ tk : BitVec 64, Jtk.1 (tk, ()) m := by
                      intro tk; apply hJtk _ m
                      dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
                      intro Js1 ⟨hJs1, _⟩
                      exact ⟨fun _ => hJs1 _ m (hJs _ m (hJr _ m ⟨rfl, hrLt⟩)),
                        fun _ => hJs1 _ m hStay'⟩
                    constructor
                    · intro _; exact hAfterTk 1#64
                    · intro _; intro Jtk2 ⟨hJtk2, _⟩; constructor
                      · intro _; exact hJtk2 _ m (hAfterTk 1#64)
                      · intro _; constructor
                        · intro _; constructor
                          · intro _; exact hJtk2 _ m (hAfterTk 1#64)
                          · intro _; exact hJtk2 _ m (hAfterTk 0#64)
                        · intro _; exact hJtk2 _ m (hAfterTk 0#64)
                  exact ⟨fun _ => hAfterDv _, fun _ => hAfterDv _⟩
                · intro _; exact hStay'
              · intro Jit hJit
                apply vkPoly_wp_let; dsimp only [Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
                apply vkPoly_wp_jnz
                · intro _
                  dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
                  intro Js1 ⟨hJs1, _⟩
                  exact ⟨fun _ => ⟨fun _ => hJs1 _ m (hJit _ m rfl),
                    fun _ => hJs1 _ m (hJit _ m rfl)⟩, fun _ => hJs1 _ m (hJit _ m rfl)⟩
                · intro _
                  apply ear_sub_vv; dsimp only
                  apply wp_call_of_spec; apply hOri; dsimp only [brepVkOrient2dSpec, vals, Arg.val]
                  apply wp_call_of_spec; apply hOri; dsimp only [brepVkOrient2dSpec, vals, Arg.val]
                  dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
                  intro Js1 ⟨hJs1, _⟩
                  constructor
                  · intro _; intro Js2 ⟨hJs2, _⟩
                    exact ⟨fun _ => ⟨fun _ => ⟨fun _ => hJs2 _ m (hJs1 _ m (hJit _ m rfl)),
                      fun _ => hJs2 _ m (hJs1 _ m (hJit _ m rfl))⟩,
                      fun _ => hJs2 _ m (hJs1 _ m (hJit _ m rfl))⟩,
                      fun _ => hJs2 _ m (hJs1 _ m (hJit _ m rfl))⟩
                  · intro _; intro Js2 ⟨hJs2, _⟩
                    exact ⟨fun _ => ⟨fun _ => ⟨fun _ => hJs2 _ m (hJs1 _ m (hJit _ m rfl)),
                      fun _ => hJs2 _ m (hJs1 _ m (hJit _ m rfl))⟩,
                      fun _ => hJs2 _ m (hJs1 _ m (hJit _ m rfl))⟩,
                      fun _ => hJs2 _ m (hJs1 _ m (hJit _ m rfl))⟩
            · intro _; exact hStay
          · intro Jc2 hJc2
            dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
            exact ⟨fun _ => hJc2 () m rfl, fun _ => ⟨fun _ => hJc2 () m rfl, fun _ => hStay⟩⟩
        · intro Jc1 hJc1
          dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
          exact ⟨fun _ => hJc1 () m rfl, fun _ => ⟨fun _ => hJc1 () m rfl, fun _ => hStay⟩⟩
    intro _
    apply wp_call_of_spec; apply hDup; dsimp only [vals, Arg.val]
    exact ⟨pts, ring, hPts, hRing, hRLen, hRLen3, hMLt, hBestPosLt, hRingLt,
      fun ch hch => hQ ch (by omega)⟩
  · intro Jekn hJekn
    dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
    constructor
    · intro _; exact hJekn _ m ⟨rfl, by rw [show (0 : BitVec 64).toNat = 0 from rfl]; omega⟩
    · intro hcNe
      have hInc := vkPoly_bv64_add1_toNat (x := bestEdge) (by omega)
      have hne : (bestEdge + 1).toNat ≠ rlenBv.toNat := fun h =>
        vkPoly_eq_false hcNe (BitVec.eq_of_toNat_eq h)
      exact hJekn _ m ⟨rfl, by omega⟩

#assert_std3 brep_vk_find_eberly_bridge_wp

/-! ## 4. `23`: `brep_vk_ear_prep_holes_wp` -/

private def earGoSum (pts : List VkPolyPt2Model) (r0 : Nat) : List Nat → Int
  | [] => 0
  | [last] => vkPolyShoelaceEdge (pts.getD last default) (pts.getD r0 default)
  | a :: b :: rest =>
      vkPolyShoelaceEdge (pts.getD a default) (pts.getD b default) + earGoSum pts r0 (b :: rest)

private theorem ear_ringArea2_eq_goSum (pts : List VkPolyPt2Model) (st cnt : Nat) (h3 : 3 ≤ cnt) :
    vkPolyRingArea2 pts (vkPolyLoopIndices ⟨st, cnt⟩) =
      earGoSum pts st (vkPolyLoopIndices ⟨st, cnt⟩) := by
  have hGoEq : ∀ r0 xs, vkPolyRingArea2.go pts r0 xs = earGoSum pts r0 xs := by
    intro r0 xs
    induction xs with
    | nil => rfl
    | cons a rest ih =>
      cases rest with
      | nil => rfl
      | cons b rest2 =>
        unfold vkPolyRingArea2.go earGoSum
        rw [ih]
  have hLen : 2 ≤ (vkPolyLoopIndices ⟨st, cnt⟩).length := by unfold vkPolyLoopIndices; simp; omega
  have hHd : (vkPolyLoopIndices ⟨st, cnt⟩).head? = some st := by
    unfold vkPolyLoopIndices
    cases cnt with
    | zero => omega
    | succ n => simp [List.range_succ_eq_map]
  match hL : vkPolyLoopIndices ⟨st, cnt⟩ with
  | [] => rw [hL] at hLen; simp at hLen
  | [_] => rw [hL] at hLen; simp at hLen
  | r0 :: r1 :: rest =>
    rw [hL] at hHd; simp at hHd; subst hHd
    unfold vkPolyRingArea2
    exact hGoEq r0 (r0 :: r1 :: rest)

private theorem ear_shoelace_step (pts : List VkPolyPt2Model) (st cnt : Nat) (h3 : 3 ≤ cnt) :
    ∀ (m : Nat), 1 ≤ m → m ≤ cnt →
      (List.range (cnt - m)).foldl (fun acc j =>
        acc + vkPolyShoelaceEdge (pts.getD (st + j) default)
          (pts.getD (st + (j + 1)) default)) 0 +
      earGoSum pts st ((List.range m).map (fun j => st + (cnt - m + j))) =
      (List.range cnt).foldl (fun acc j =>
        acc + vkPolyShoelaceEdge (pts.getD (st + j) default)
          (pts.getD (st + (if j + 1 = cnt then 0 else j + 1)) default)) 0 := by
  intro m hm1 hmLe
  induction m with
  | zero => omega
  | succ m' ih =>
    cases m' with
    | zero =>
      have hSub : cnt = (cnt - 1) + 1 := by omega
      have hL1 : (List.range 1).map (fun j => st + (cnt - 1 + j)) = [st + (cnt - 1)] := by
        simp [List.range_succ]
      rw [hL1]; unfold earGoSum
      have hRhs : (List.range cnt).foldl (fun acc j =>
            acc + vkPolyShoelaceEdge (pts.getD (st + j) default)
              (pts.getD (st + (if j + 1 = cnt then 0 else j + 1)) default)) 0 =
          (List.range (cnt - 1)).foldl (fun acc j =>
            acc + vkPolyShoelaceEdge (pts.getD (st + j) default)
              (pts.getD (st + (if j + 1 = cnt then 0 else j + 1)) default)) 0 +
          vkPolyShoelaceEdge (pts.getD (st + (cnt - 1)) default)
            (pts.getD (st + 0) default) := by
        have hR0 : List.range cnt = List.range (cnt - 1) ++ [cnt - 1] := by
          have := List.range_succ (n := cnt - 1)
          rwa [show (cnt - 1).succ = cnt by omega] at this
        rw [hR0, List.foldl_append]; simp [show cnt - 1 + 1 = cnt by omega]
      have hEqPref : (List.range (cnt - 1)).foldl (fun acc j =>
            acc + vkPolyShoelaceEdge (pts.getD (st + j) default)
              (pts.getD (st + (j + 1)) default)) 0 =
          (List.range (cnt - 1)).foldl (fun acc j =>
            acc + vkPolyShoelaceEdge (pts.getD (st + j) default)
              (pts.getD (st + (if j + 1 = cnt then 0 else j + 1)) default)) 0 := by
        have hGen : ∀ (k : Nat), k < cnt →
            (List.range k).foldl (fun acc j =>
              acc + vkPolyShoelaceEdge (pts.getD (st + j) default)
                (pts.getD (st + (j + 1)) default)) 0 =
            (List.range k).foldl (fun acc j =>
              acc + vkPolyShoelaceEdge (pts.getD (st + j) default)
                (pts.getD (st + (if j + 1 = cnt then 0 else j + 1)) default)) 0 := by
          intro k hk
          induction k with
          | zero => rfl
          | succ k' ihk =>
            rw [List.range_succ, List.foldl_append, List.foldl_append, ihk (by omega)]
            simp [show k' + 1 ≠ cnt by omega]
        exact hGen (cnt - 1) (by omega)
      rw [hRhs, hEqPref]; simp
    | succ m'' =>
      have hSub : cnt - (m'' + 1) = (cnt - (m'' + 2)) + 1 := by omega
      have hMap : (List.range (m'' + 2)).map (fun j => st + (cnt - (m'' + 2) + j)) =
          (st + (cnt - (m'' + 2))) :: (st + (cnt - (m'' + 1))) ::
            (List.range m'').map (fun j => st + (cnt - (m'' + 1) + (j + 1))) := by
        rw [List.range_succ_eq_map, List.map_cons, List.range_succ_eq_map, List.map_cons,
          List.map_cons, List.map_map, List.map_map]
        simp only [Nat.add_zero, Function.comp_def]
        congr 1; congr 1
        · congr 1; omega
        · apply List.map_congr_left; intro x _; congr 1; omega
      have hMapPrev : (List.range (m'' + 1)).map (fun j => st + (cnt - (m'' + 1) + j)) =
          (st + (cnt - (m'' + 1))) ::
            (List.range m'').map (fun j => st + (cnt - (m'' + 1) + (j + 1))) := by
        rw [List.range_succ_eq_map, List.map_cons, List.map_map]
        simp only [Nat.add_zero, Function.comp_def]
      have hPrev := ih (by omega) (by omega)
      have hR0 : List.range (cnt - (m'' + 1)) =
          List.range (cnt - (m'' + 2)) ++ [cnt - (m'' + 2)] := by
        have := List.range_succ (n := cnt - (m'' + 2))
        rwa [show (cnt - (m'' + 2)).succ = cnt - (m'' + 1) by omega] at this
      rw [hMap]; unfold earGoSum; rw [← hMapPrev]
      rw [hR0, List.foldl_append] at hPrev
      simp only [List.foldl_cons, List.foldl_nil] at hPrev
      have hIdx : st + (cnt - (m'' + 2) + 1) = st + (cnt - (m'' + 1)) := by omega
      rw [hIdx] at hPrev
      rw [show m'' + 1 + 1 = m'' + 2 by omega]
      omega

private theorem ear_shoelace_eq (pts : List VkPolyPt2Model) (st cnt : Nat) (h3 : 3 ≤ cnt) :
    (List.range cnt).foldl (fun acc j =>
      acc + vkPolyShoelaceEdge (pts.getD (st + j) default)
        (pts.getD (st + (if j + 1 = cnt then 0 else j + 1)) default)) 0 =
    vkPolyRingArea2 pts (vkPolyLoopIndices ⟨st, cnt⟩) := by
  have h := ear_shoelace_step pts st cnt h3 cnt (by omega) (Nat.le_refl _)
  simp only [Nat.sub_self, List.range_zero, List.foldl_nil, Nat.zero_add, Int.zero_add] at h
  rw [← h, ear_ringArea2_eq_goSum pts st cnt h3]; rfl

private theorem ear_shoelace_bound {a b : VkPolyPt2Model} (ha : a.Bounded) (hb : b.Bounded) :
    -(2 ^ 37 : Int) ≤ vkPolyShoelaceEdge a b ∧ vkPolyShoelaceEdge a b ≤ 2 ^ 37 := by
  unfold vkPolyShoelaceEdge
  rcases ha with ⟨au1, au2, av1, av2⟩; rcases hb with ⟨bu1, bu2, bv1, bv2⟩
  unfold vkPolyCoordBound at au1 au2 av1 av2 bu1 bu2 bv1 bv2
  have h1 : -(2 ^ 36 : Int) ≤ a.u * b.v ∧ a.u * b.v ≤ 2 ^ 36 := by
    have : a.u.natAbs * b.v.natAbs ≤ 262144 * 262144 :=
      Nat.mul_le_mul (by omega) (by omega)
    have hEq : (a.u * b.v).natAbs = a.u.natAbs * b.v.natAbs := Int.natAbs_mul a.u b.v
    omega
  have h2 : -(2 ^ 36 : Int) ≤ b.u * a.v ∧ b.u * a.v ≤ 2 ^ 36 := by
    have : b.u.natAbs * a.v.natAbs ≤ 262144 * 262144 :=
      Nat.mul_le_mul (by omega) (by omega)
    have hEq : (b.u * a.v).natAbs = b.u.natAbs * a.v.natAbs := Int.natAbs_mul b.u a.v
    omega
  omega

private theorem ear_foldl_loops_eq {loops : List VkPolyLoop2Model} {l : Nat}
    (hl : l < loops.length) {f : Int → VkPolyLoop2Model → Int} {init : Int} :
    (loops.take (l + 1)).foldl f init = f ((loops.take l).foldl f init) (loops[l]'hl) := by
  rw [List.take_succ_eq_append_getElem hl, List.foldl_append]; rfl

private theorem ear_foldl_loops_nat_eq {loops : List VkPolyLoop2Model} {l : Nat}
    (hl : l < loops.length) {f : Nat → VkPolyLoop2Model → Nat} {init : Nat} :
    (loops.take (l + 1)).foldl f init = f ((loops.take l).foldl f init) (loops[l]'hl) := by
  rw [List.take_succ_eq_append_getElem hl, List.foldl_append]; rfl

private def earSumExcl (loops : List VkPolyLoop2Model) (hoWs : List (BitVec 64))
    (n skip : Nat) : Nat :=
  (List.range n).foldl (fun acc k =>
    if k = skip then acc else acc + (loops.getD (hoWs.getD k 0#64).toNat default).count) 0

private theorem ear_sum_split (loops : List VkPolyLoop2Model) (hoWs : List (BitVec 64))
    (n pos : Nat) (hpos : pos < n) :
    (List.range n).foldl (fun acc k =>
      acc + (loops.getD (hoWs.getD k 0#64).toNat default).count) 0 =
    earSumExcl loops hoWs n pos +
      (loops.getD (hoWs.getD pos 0#64).toNat default).count := by
  have hGen : ∀ m,
      (List.range m).foldl (fun acc k =>
        acc + (loops.getD (hoWs.getD k 0#64).toNat default).count) 0 =
      earSumExcl loops hoWs m pos +
        (if pos < m then (loops.getD (hoWs.getD pos 0#64).toNat default).count else 0) := by
    intro m
    induction m with
    | zero => simp [earSumExcl]
    | succ m' ih =>
      unfold earSumExcl at ih ⊢
      rw [List.range_succ, List.foldl_append, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil, ih]
      by_cases hEq : m' = pos
      · subst hEq; simp only [↓reduceIte, show ¬ m' < m' by omega, show m' < m' + 1 by omega]; omega
      · simp only [hEq, ↓reduceIte]
        by_cases hlt : pos < m'
        · simp only [hlt, show pos < m' + 1 by omega, ↓reduceIte]; omega
        · simp only [hlt, show ¬ pos < m' + 1 by omega, ↓reduceIte]; omega
  have := hGen n; simpa [hpos] using this

private theorem ear_sumExcl_set_same (loops : List VkPolyLoop2Model) (hoWs : List (BitVec 64))
    (n pos : Nat) (v : BitVec 64) :
    earSumExcl loops (hoWs.set pos v) n pos = earSumExcl loops hoWs n pos := by
  unfold earSumExcl
  have hGen : ∀ m, (List.range m).foldl (fun acc k =>
      if k = pos then acc
      else acc + (loops.getD ((hoWs.set pos v).getD k 0#64).toNat default).count) 0 =
    (List.range m).foldl (fun acc k =>
      if k = pos then acc else acc + (loops.getD (hoWs.getD k 0#64).toNat default).count) 0 := by
    intro m; induction m with
    | zero => rfl
    | succ m' ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil, ih]
      by_cases hEq : m' = pos
      · simp [hEq]
      · simp only [hEq, ↓reduceIte, vkPoly_getD_set_ne hoWs (Ne.symm hEq)]
  exact hGen n

private theorem ear_sumExcl_shift (loops : List VkPolyLoop2Model) (hoWs : List (BitVec 64))
    (n pos : Nat) (hpos1 : 1 ≤ pos) (hposLt : pos < n) (hposLen : pos < hoWs.length) :
    earSumExcl loops (hoWs.set pos (hoWs.getD (pos - 1) 0#64)) n (pos - 1) =
    earSumExcl loops hoWs n pos := by
  have hS1 := ear_sum_split loops (hoWs.set pos (hoWs.getD (pos - 1) 0#64)) n (pos - 1) (by omega)
  have hS2 := ear_sum_split loops (hoWs.set pos (hoWs.getD (pos - 1) 0#64)) n pos hposLt
  rw [vkPoly_getD_set_ne hoWs (show pos ≠ pos - 1 by omega)] at hS1
  rw [vkPoly_getD_set_self hoWs hposLen] at hS2
  have hE := ear_sumExcl_set_same loops hoWs n pos (hoWs.getD (pos - 1) 0#64)
  omega

private theorem ear_sum_id_eq {loops : List VkPolyLoop2Model} {hoWs : List (BitVec 64)}
    (hId : ∀ k, k < loops.length → (hoWs.getD k 0#64).toNat = k) :
    (List.range loops.length).foldl (fun acc k =>
      acc + (loops.getD (hoWs.getD k 0#64).toNat default).count) 0 =
    loops.foldl (fun acc lp => acc + lp.count) 0 := by
  have hGen : ∀ m, m ≤ loops.length →
      (List.range m).foldl (fun acc k =>
        acc + (loops.getD (hoWs.getD k 0#64).toNat default).count) 0 =
      (loops.take m).foldl (fun acc lp => acc + lp.count) 0 := by
    intro m hm; induction m with
    | zero => rfl
    | succ m' ih =>
      rw [List.range_succ, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil, ih (by omega)]
      rw [ear_foldl_loops_nat_eq (by omega), hId m' (by omega), vkPoly_getD_eq loops (by omega)]
  simpa using hGen loops.length (Nat.le_refl _)

private theorem ear_out_reframe {outPtr ptsPtr lpsPtr rPtr hoPtr hrPtr tPtr : BitVec 64}
    {pts : List VkPolyPt2Model} {loops : List VkPolyLoop2Model}
    {rCap hCap tCap nt pad : Nat} {a2 : Int}
    {rWs hoWs hrWs tWs : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (array64 outPtr
        [ rPtr, BitVec.ofNat 64 rCap, hoPtr, hrPtr, BitVec.ofNat 64 hCap
        , tPtr, BitVec.ofNat 64 tCap, BitVec.ofNat 64 nt
        , BitVec.ofInt 64 a2, BitVec.ofNat 64 pad ] ⋆
       array64 rPtr rWs ⋆ array64 hoPtr hoWs ⋆ array64 hrPtr hrWs ⋆ array64 tPtr tWs ⋆ R) m)
    (hRoR : ∀ mR, R mR → VkPolyPt2RoArrayAt ptsPtr pts mR ∧ VkPolyLoop2RoArrayAt lpsPtr loops mR) :
    (VkPolyPt2RoArrayAt ptsPtr pts m ∧ VkPolyLoop2RoArrayAt lpsPtr loops m) ∧
    (∃ mR, (array64 hoPtr hoWs ⋆ (array64 hrPtr hrWs ⋆ Eq mR)) m ∧
      loadVal mR i64 (outPtr + 16#64) = some hoPtr ∧
      loadVal mR i64 (outPtr + 24#64) = some hrPtr ∧
      VkPolyPt2RoArrayAt ptsPtr pts mR ∧ VkPolyLoop2RoArrayAt lpsPtr loops mR ∧
      ∀ hoWs' hrWs' m', (array64 hoPtr hoWs' ⋆ (array64 hrPtr hrWs' ⋆ Eq mR)) m' →
        (array64 outPtr
          [ rPtr, BitVec.ofNat 64 rCap, hoPtr, hrPtr, BitVec.ofNat 64 hCap
          , tPtr, BitVec.ofNat 64 tCap, BitVec.ofNat 64 nt
          , BitVec.ofInt 64 a2, BitVec.ofNat 64 pad ] ⋆
         array64 rPtr rWs ⋆ array64 hoPtr hoWs' ⋆ array64 hrPtr hrWs' ⋆ array64 tPtr tWs ⋆ R) m') ∧
    (∃ mR, (array64 rPtr rWs ⋆ Eq mR) m ∧
      loadVal mR i64 outPtr = some rPtr ∧
      loadVal mR i64 (outPtr + 16#64) = some hoPtr ∧
      loadVal mR i64 (outPtr + 24#64) = some hrPtr ∧
      (∀ i, i < hoWs.length →
        loadVal mR i64 (hoPtr + BitVec.ofNat 64 (8 * i)) = some (hoWs.getD i 0#64)) ∧
      (∀ i, i < hrWs.length →
        loadVal mR i64 (hrPtr + BitVec.ofNat 64 (8 * i)) = some (hrWs.getD i 0#64)) ∧
      VkPolyPt2RoArrayAt ptsPtr pts mR ∧ VkPolyLoop2RoArrayAt lpsPtr loops mR ∧
      ∀ rWs' m', (array64 rPtr rWs' ⋆ Eq mR) m' →
        (array64 outPtr
          [ rPtr, BitVec.ofNat 64 rCap, hoPtr, hrPtr, BitVec.ofNat 64 hCap
          , tPtr, BitVec.ofNat 64 tCap, BitVec.ofNat 64 nt
          , BitVec.ofInt 64 a2, BitVec.ofNat 64 pad ] ⋆
         array64 rPtr rWs' ⋆ array64 hoPtr hoWs ⋆ array64 hrPtr hrWs ⋆
         array64 tPtr tWs ⋆ R) m') := by
  let hdr := array64 outPtr
    [ rPtr, BitVec.ofNat 64 rCap, hoPtr, hrPtr, BitVec.ofNat 64 hCap
    , tPtr, BitVec.ofNat 64 tCap, BitVec.ofNat 64 nt
    , BitVec.ofInt 64 a2, BitVec.ofNat 64 pad ]
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨mB, mR0, hu, hdj, hB, hRm0⟩ := sep_iff.mp (by fperm hm :
      ((hdr ⋆ array64 rPtr rWs ⋆ array64 hoPtr hoWs ⋆ array64 hrPtr hrWs ⋆
        array64 tPtr tWs) ⋆ R) m)
    exact ⟨ear_pt2_frame (sep_iff.mpr ⟨mB, mR0, hu, hdj, hB, rfl⟩) (hRoR mR0 hRm0).1,
      ear_lp2_frame (sep_iff.mpr ⟨mB, mR0, hu, hdj, hB, rfl⟩) (hRoR mR0 hRm0).2⟩
  · obtain ⟨mA, mR, hu, hdj, hA, hR⟩ := sep_iff.mp (by fperm hm :
      ((array64 hoPtr hoWs ⋆ array64 hrPtr hrWs) ⋆
        (hdr ⋆ array64 rPtr rWs ⋆ array64 tPtr tWs ⋆ R)) m)
    obtain ⟨mB, mR0, huR, hdjR, hB, hRm0⟩ := sep_iff.mp (by fperm hR :
      ((hdr ⋆ array64 rPtr rWs ⋆ array64 tPtr tWs) ⋆ R) mR)
    have hh : (hdr ⋆ (array64 rPtr rWs ⋆ array64 tPtr tWs ⋆ R)) mR := by fperm hR
    exact ⟨mR, by have := sep_iff.mpr ⟨mA, mR, hu, hdj, hA, rfl⟩; fperm this,
      by simpa using vkPoly_array64_load hh (idx := 2) (by simp),
      by simpa using vkPoly_array64_load hh (idx := 3) (by simp),
      ear_pt2_frame (sep_iff.mpr ⟨mB, mR0, huR, hdjR, hB, rfl⟩) (hRoR mR0 hRm0).1,
      ear_lp2_frame (sep_iff.mpr ⟨mB, mR0, huR, hdjR, hB, rfl⟩) (hRoR mR0 hRm0).2,
      fun _ _ _ h' => by have := vkPoly_sep_eq_weaken hR (by fperm h'); fperm this⟩
  · obtain ⟨mA, mR, hu, hdj, hA, hR⟩ := sep_iff.mp (by fperm hm :
      (array64 rPtr rWs ⋆ (hdr ⋆ array64 hoPtr hoWs ⋆ array64 hrPtr hrWs ⋆
        array64 tPtr tWs ⋆ R)) m)
    obtain ⟨mB, mR0, huR, hdjR, hB, hRm0⟩ := sep_iff.mp (by fperm hR :
      ((hdr ⋆ array64 hoPtr hoWs ⋆ array64 hrPtr hrWs ⋆ array64 tPtr tWs) ⋆ R) mR)
    have hh : (hdr ⋆ (array64 hoPtr hoWs ⋆ array64 hrPtr hrWs ⋆ array64 tPtr tWs ⋆ R)) mR := by
      fperm hR
    have hho : (array64 hoPtr hoWs ⋆ (hdr ⋆ array64 hrPtr hrWs ⋆ array64 tPtr tWs ⋆ R)) mR := by
      fperm hR
    have hhr : (array64 hrPtr hrWs ⋆ (hdr ⋆ array64 hoPtr hoWs ⋆ array64 tPtr tWs ⋆ R)) mR := by
      fperm hR
    exact ⟨mR, sep_iff.mpr ⟨mA, mR, hu, hdj, hA, rfl⟩,
      by simpa [BitVec.add_zero] using vkPoly_array64_load hh (idx := 0) (by simp),
      by simpa using vkPoly_array64_load hh (idx := 2) (by simp),
      by simpa using vkPoly_array64_load hh (idx := 3) (by simp),
      fun i hi => by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
        exact vkPoly_array64_load hho hi,
      fun i hi => by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
        exact vkPoly_array64_load hhr hi,
      ear_pt2_frame (sep_iff.mpr ⟨mB, mR0, huR, hdjR, hB, rfl⟩) (hRoR mR0 hRm0).1,
      ear_lp2_frame (sep_iff.mpr ⟨mB, mR0, huR, hdjR, hB, rfl⟩) (hRoR mR0 hRm0).2,
      fun _ _ h' => by have := vkPoly_sep_eq_weaken hR h'; fperm this⟩

private def EarHoHrOk (pts : List VkPolyPt2Model) (loops : List VkPolyLoop2Model)
    (hoWs hrWs : List (BitVec 64)) (lim : Nat) : Prop :=
  ∀ l, l < lim →
    let hid := (hoWs.getD l 0#64).toNat
    let hrm := (hrWs.getD l 0#64).toNat
    hid < loops.length ∧ hrm < pts.length ∧
    (loops.getD hid default).start ≤ hrm ∧
    hrm < (loops.getD hid default).start + (loops.getD hid default).count

private theorem ear_shoelace_bv64 {pts : List VkPolyPt2Model} {s0 s1 : Nat}
    (hs0 : s0 < pts.length) (hs1 : s1 < pts.length)
    (hb0 : (pts[s0]'hs0).Bounded) (hb1 : (pts[s1]'hs1).Bounded)
    {la2 : BitVec 64} {k : Nat} (hk : k ≤ 4096)
    (hlaB : -(k * 2 ^ 37 : Int) ≤ la2.toInt ∧ la2.toInt ≤ k * 2 ^ 37) :
    let u0 := BitVec.ofInt 64 (pts[s0]'hs0).u
    let v0 := BitVec.ofInt 64 (pts[s0]'hs0).v
    let u1 := BitVec.ofInt 64 (pts[s1]'hs1).u
    let v1 := BitVec.ofInt 64 (pts[s1]'hs1).v
    let la2' := la2 + (u0 * v1 - u1 * v0)
    la2'.toInt = la2.toInt + vkPolyShoelaceEdge (pts.getD s0 default) (pts.getD s1 default) ∧
    -((k + 1) * 2 ^ 37 : Int) ≤ la2'.toInt ∧ la2'.toInt ≤ (k + 1) * 2 ^ 37 := by
  have ⟨bu0a, bu0b, bv0a, bv0b⟩ := hb0
  have ⟨bu1a, bu1b, bv1a, bv1b⟩ := hb1
  unfold vkPolyCoordBound at bu0a bu0b bv0a bv0b bu1a bu1b bv1a bv1b
  have hEdgeB := ear_shoelace_bound hb0 hb1
  have h1B : -(2 ^ 36 : Int) ≤ (pts[s0]'hs0).u * (pts[s1]'hs1).v ∧
      (pts[s0]'hs0).u * (pts[s1]'hs1).v ≤ 2 ^ 36 := by
    have : (pts[s0]'hs0).u.natAbs * (pts[s1]'hs1).v.natAbs ≤ 262144 * 262144 :=
      Nat.mul_le_mul (by omega) (by omega)
    have hEq := Int.natAbs_mul (pts[s0]'hs0).u (pts[s1]'hs1).v; omega
  have h2B : -(2 ^ 36 : Int) ≤ (pts[s1]'hs1).u * (pts[s0]'hs0).v ∧
      (pts[s1]'hs1).u * (pts[s0]'hs0).v ≤ 2 ^ 36 := by
    have : (pts[s1]'hs1).u.natAbs * (pts[s0]'hs0).v.natAbs ≤ 262144 * 262144 :=
      Nat.mul_le_mul (by omega) (by omega)
    have hEq := Int.natAbs_mul (pts[s1]'hs1).u (pts[s0]'hs0).v; omega
  have hm1 : (BitVec.ofInt 64 (pts[s0]'hs0).u * BitVec.ofInt 64 (pts[s1]'hs1).v).toInt =
      (pts[s0]'hs0).u * (pts[s1]'hs1).v := by
    rw [← BitVec.ofInt_mul, vkPoly_bv64_ofInt_toInt ⟨by omega, by omega⟩]
  have hm2 : (BitVec.ofInt 64 (pts[s1]'hs1).u * BitVec.ofInt 64 (pts[s0]'hs0).v).toInt =
      (pts[s1]'hs1).u * (pts[s0]'hs0).v := by
    rw [← BitVec.ofInt_mul, vkPoly_bv64_ofInt_toInt ⟨by omega, by omega⟩]
  have hDiff : (BitVec.ofInt 64 (pts[s0]'hs0).u * BitVec.ofInt 64 (pts[s1]'hs1).v -
      BitVec.ofInt 64 (pts[s1]'hs1).u * BitVec.ofInt 64 (pts[s0]'hs0).v).toInt =
      vkPolyShoelaceEdge (pts[s0]'hs0) (pts[s1]'hs1) := by
    rw [BitVec.toInt_sub, hm1, hm2, Int.bmod_eq_of_le (by omega) (by omega)]; rfl
  have hAdd : (la2 + (BitVec.ofInt 64 (pts[s0]'hs0).u * BitVec.ofInt 64 (pts[s1]'hs1).v -
      BitVec.ofInt 64 (pts[s1]'hs1).u * BitVec.ofInt 64 (pts[s0]'hs0).v)).toInt =
      la2.toInt + vkPolyShoelaceEdge (pts[s0]'hs0) (pts[s1]'hs1) := by
    rw [BitVec.toInt_add, hDiff, Int.bmod_eq_of_le (by omega) (by omega)]
  rw [vkPoly_getD_eq pts hs0, vkPoly_getD_eq pts hs1]
  refine ⟨hAdd, by rw [hAdd]; omega, by rw [hAdd]; omega⟩

private theorem ear_prep_pack_final {outPtr rPtr hoPtr hrPtr tPtr : BitVec 64}
    {rCap hCap tCap nt pad : Nat} {a20 : Int} {expA2 : BitVec 64}
    {rWs hoWs hrWs tWs : List (BitVec 64)} {R : Mem 64 → Prop} {ml : Mem 64}
    (hm : (array64 outPtr
      [ rPtr, BitVec.ofNat 64 rCap, hoPtr, hrPtr, BitVec.ofNat 64 hCap
      , tPtr, BitVec.ofNat 64 tCap, BitVec.ofNat 64 nt
      , BitVec.ofInt 64 a20, BitVec.ofNat 64 pad ] ⋆
      array64 rPtr rWs ⋆ array64 hoPtr hoWs ⋆ array64 hrPtr hrWs ⋆ array64 tPtr tWs ⋆ R) ml) :
    storeOk ml i64 (outPtr + BitVec.ofNat 64 (8 * 8)) ∧
    (array64 outPtr
      [ rPtr, BitVec.ofNat 64 rCap, hoPtr, hrPtr, BitVec.ofNat 64 hCap
      , tPtr, BitVec.ofNat 64 tCap, BitVec.ofNat 64 nt
      , BitVec.ofInt 64 expA2.toInt, BitVec.ofNat 64 pad ] ⋆
      array64 rPtr rWs ⋆ array64 hoPtr hoWs ⋆ array64 hrPtr hrWs ⋆ array64 tPtr tWs ⋆ R)
      (storeMem ml i64 (outPtr + BitVec.ofNat 64 (8 * 8)) expA2) := by
  have hm0 : (array64 outPtr
      [ rPtr, BitVec.ofNat 64 rCap, hoPtr, hrPtr, BitVec.ofNat 64 hCap
      , tPtr, BitVec.ofNat 64 tCap, BitVec.ofNat 64 nt
      , BitVec.ofInt 64 a20, BitVec.ofNat 64 pad ] ⋆
      (array64 rPtr rWs ⋆ array64 hoPtr hoWs ⋆ array64 hrPtr hrWs ⋆ array64 tPtr tWs ⋆ R)) ml := by
    fperm hm
  have ⟨hOk, hm1⟩ := vkPoly_stIdx 8 expA2 (by simp) hm0
  simp only [List.set] at hm1
  refine ⟨hOk, ?_⟩
  rw [BitVec.ofInt_toInt]
  fperm hm1

private theorem ear_prep_shift_step {pts : List VkPolyPt2Model} {loops : List VkPolyLoop2Model}
    {hoWs hrWs : List (BitVec 64)} {hCap : Nat} {pos keyL : BitVec 64}
    (hhoL : hoWs.length = hCap) (hhrL : hrWs.length = hCap)
    (hHCap : loops.length ≤ hCap) (hPos1 : 1 < pos.toNat) (hPosLt : pos.toNat < loops.length)
    (hHoHr : EarHoHrOk pts loops hoWs hrWs loops.length)
    (hSum : earSumExcl loops hoWs loops.length pos.toNat +
      (loops.getD keyL.toNat default).count = pts.length)
    (hHo0 : (hoWs.getD 0 0#64).toNat = 0) :
    let pm1 := (pos - 1).toNat
    have hPm1 : pm1 = pos.toNat - 1 := by
      dsimp only [pm1]
      rw [vkPoly_bv64_sub_toNat (by rw [show (1 : BitVec 64).toNat = 1 from rfl]; omega)]; rfl
    let hoWs' := hoWs.set pos.toNat (hoWs[pm1]'(by omega))
    let hrWs' := hrWs.set pos.toNat (hrWs[pm1]'(by omega))
    hoWs'.length = hCap ∧ hrWs'.length = hCap ∧
    EarHoHrOk pts loops hoWs' hrWs' loops.length ∧
    earSumExcl loops hoWs' loops.length pm1 + (loops.getD keyL.toNat default).count = pts.length ∧
    (hoWs'.getD 0 0#64).toNat = 0 := by
  have hPm1 : (pos - 1).toNat = pos.toNat - 1 := by
    rw [vkPoly_bv64_sub_toNat (by rw [show (1 : BitVec 64).toNat = 1 from rfl]; omega)]; rfl
  have hPrevHo : hoWs[(pos - 1).toNat]'(by omega) = hoWs.getD (pos.toNat - 1) 0#64 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]; congr 1
  have hPrevHr : hrWs[(pos - 1).toNat]'(by omega) = hrWs.getD (pos.toNat - 1) 0#64 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]; congr 1
  refine ⟨by simp [hhoL], by simp [hhrL], ?_, ?_,
    by rw [vkPoly_getD_set_ne hoWs (by omega)]; exact hHo0⟩
  · intro k hk
    by_cases hEq : k = pos.toNat
    · subst hEq
      rw [vkPoly_getD_set_self hoWs (by omega), vkPoly_getD_set_self hrWs (by omega),
        hPrevHo, hPrevHr]
      exact hHoHr (pos.toNat - 1) (by omega)
    · rw [vkPoly_getD_set_ne hoWs (Ne.symm hEq), vkPoly_getD_set_ne hrWs (Ne.symm hEq)]
      exact hHoHr k hk
  · rw [hPrevHo, hPm1, ear_sumExcl_shift loops hoWs loops.length pos.toNat
      (by omega) (by omega) (by omega)]
    exact hSum

public theorem brep_vk_ear_prep_holes_wp (Γ : Env) :
    ∀ xs m Q X, brepVkEarPrepHolesSpec xs m Q X →
      Func.wp Γ brep_vk_ear_prep_holes.body xs m Q X := by
  dsimp only [brep_vk_ear_prep_holes]
  rintro ⟨ptsPtr, npBv, lpsPtr, nlBv, outPtr, ⟨⟩⟩ m Q X
    ⟨pts, loops, rCap, hCap, tCap, R,
     hNpEq, hNlEq, hNlGe1, hNlMax, hNpGe3, hNpMax, hNlHCap, hmSlots, hRoR, hQ⟩
  obtain ⟨mSl, mR0, hu0, hdj0, ⟨_tris0, a20, hOut0⟩, hRm0⟩ := sep_iff.mp hmSlots
  rcases hOut0 with ⟨rPtr, hoPtr, hrPtr, tPtr, rWs0, hoWs0, hrWs0, tWs0, pad0,
    hRC56, hHC56, hTC56, hNtLe0, hA20I, hPad064, hrL0, hhoL0, hhrL0, htL0, _, hOutSep0⟩
  let hdr0 := array64 outPtr
    [ rPtr, BitVec.ofNat 64 rCap, hoPtr, hrPtr, BitVec.ofNat 64 hCap
    , tPtr, BitVec.ofNat 64 tCap, BitVec.ofNat 64 _tris0.length
    , BitVec.ofInt 64 a20, BitVec.ofNat 64 pad0 ]
  have hmFlat : (hdr0 ⋆ array64 rPtr rWs0 ⋆ array64 hoPtr hoWs0 ⋆
      array64 hrPtr hrWs0 ⋆ array64 tPtr tWs0 ⋆ R) m := by
    have h1 : ((hdr0 ⋆ array64 rPtr rWs0 ⋆ array64 hoPtr hoWs0 ⋆
        array64 hrPtr hrWs0 ⋆ array64 tPtr tWs0) ⋆ R) m :=
      sep_iff.mpr ⟨mSl, mR0, hu0, hdj0, hOutSep0, hRm0⟩
    fperm h1
  have ⟨hPtsM, hLpsM⟩ := (ear_out_reframe hmFlat hRoR).1
  have hNp4096 : pts.length ≤ 4096 := hNpMax
  have hNl64 : loops.length ≤ 64 := hNlMax
  have hFail6M : Q (6#64, ()) m :=
    hQ 6#64 rPtr hoPtr hrPtr tPtr rWs0 hoWs0 hrWs0 tWs0 _tris0.length pad0 a20 m
      (Or.inr (Or.inr rfl)) hRC56 hHC56 hTC56 hNtLe0 hA20I hPad064 hrL0 hhoL0 hhrL0 htL0
      hmFlat (fun h => absurd h (by decide))
  clear hmSlots hOutSep0
  dsimp only [Func.wp, brep_vk_ear_prep_holes_body]
  -- Loop 1 (`i < n_pts`): validate `pts[i].Bounded`
  floop_inv
    (inv := fun (i, ()) ml =>
      m = ml ∧ i.toNat ≤ pts.length ∧
      ∀ k (hk : k < pts.length), k < i.toNat → (pts[k]'hk).Bounded)
    (μ := fun (i, ()) => pts.length - i.toNat)
  · fjump; exact ⟨rfl, Nat.zero_le _, fun _ _ h => False.elim (Nat.not_lt_zero _ h)⟩
  rename_i ih1 hiLe1 hBndPrev
  constructor
  · intro hcLt
    dsimp only [Arg.val] at hcLt
    have hiLt : i.toNat < pts.length := by have := vkPoly_ult_true hcLt; omega
    have ⟨uI, vI, _, _⟩ := hPtsM.2 i.toNat hiLt
    dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
    refine ⟨_, ear_load_pt2_u hPtsM hiLt, fun _ => hFail6M, fun hcU =>
      ⟨_, ear_load_pt2_v hPtsM hiLt, fun _ => hFail6M, fun hcV => ?_⟩⟩
    apply ih1 (i + 1, ()) m (ear_inc_dec hiLt (by omega))
    dsimp only
    have huOk := ear_bound_ok uI (vkPoly_ugt_false hcU)
    have hvOk := ear_bound_ok vI (vkPoly_ugt_false hcV)
    have hInc := vkPoly_bv64_add1_toNat (x := i) (by omega)
    refine ⟨rfl, ear_inc_le hiLt (by omega), fun k hk hlt1 => ?_⟩
    by_cases hlt : k < i.toNat
    · exact hBndPrev k hk hlt
    · have hkEq : k = i.toNat := by omega
      subst hkEq; exact ⟨huOk.1, huOk.2, hvOk.1, hvOk.2⟩
  intro hcGe
  dsimp only [Arg.val] at hcGe
  have hiEq1 : i.toNat = pts.length := by have := vkPoly_ult_false hcGe; omega
  have hAllBnd : ∀ k (hk : k < pts.length), (pts[k]'hk).Bounded :=
    fun k hk => hBndPrev k hk (by omega)
  -- Reframe to `array64 hoPtr hoWs0 ⋆ (array64 hrPtr hrWs0 ⋆ Eq mR1)` for Loops 2 & 3
  obtain ⟨mR1, hmHR0, hHo1, hHr1, hPts1, hLps1, hBack1⟩ := (ear_out_reframe hmFlat hRoR).2.1
  clear ih1 hiLe1 hBndPrev hPtsM hLpsM hmFlat
  -- Loop 2 (`l < n_loops`): validate loops, compute exact area2, populate `hole_order`/`hole_rm`
  floop_inv
    (inv := fun (cur, expA2, l, ()) ml =>
      l.toNat ≤ loops.length ∧ cur.toNat ≤ pts.length ∧
      cur.toNat = (loops.take l.toNat).foldl (fun acc x => acc + x.count) 0 ∧
      expA2.toInt = (loops.take l.toNat).foldl
        (fun acc lp => acc + vkPolyRingArea2 pts (vkPolyLoopIndices lp)) 0 ∧
      -(cur.toNat * 2 ^ 37 : Int) ≤ expA2.toInt ∧ expA2.toInt ≤ cur.toNat * 2 ^ 37 ∧
      (∀ k (hk : k < loops.length), k < l.toNat →
        let lp := loops[k]'hk
        3 ≤ lp.count ∧
        lp.start = (loops.take k).foldl (fun acc x => acc + x.count) 0 ∧
        (if k = 0 then 0 < vkPolyRingArea2 pts (vkPolyLoopIndices lp)
         else vkPolyRingArea2 pts (vkPolyLoopIndices lp) < 0)) ∧
      ∃ hoWs hrWs : List (BitVec 64), hoWs.length = hCap ∧ hrWs.length = hCap ∧
        (array64 hoPtr hoWs ⋆ (array64 hrPtr hrWs ⋆ Eq mR1)) ml ∧
        (∀ k, k < l.toNat → (hoWs.getD k 0#64).toNat = k) ∧
        EarHoHrOk pts loops hoWs hrWs l.toNat)
    (μ := fun (_, _, l, ()) => loops.length - l.toNat)
  · fjump; exact ⟨Nat.zero_le _, Nat.zero_le _, rfl, rfl,
      by simp, by simp, fun _ _ h => False.elim (Nat.not_lt_zero _ h),
      hoWs0, hrWs0, hhoL0, hhrL0, hmHR0,
      fun _ h => False.elim (Nat.not_lt_zero _ h), fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
  rename_i ml2 ih2 hlLe2 hCurLe2 hCurSum hExpEq hExpB1 hExpB2 hLpsPrev
    hoWs hrWs hhoL hhrL hml2 hHoId hHoHrPrev
  have hFail2 : ∀ rc : BitVec 64, (rc = 3#64 ∨ rc = 6#64) → Q (rc, ()) ml2 := fun rc hrc =>
    hQ rc rPtr hoPtr hrPtr tPtr rWs0 hoWs hrWs tWs0 _tris0.length pad0 a20 ml2
      (Or.inr hrc) hRC56 hHC56 hTC56 hNtLe0 hA20I hPad064 hrL0 hhoL hhrL htL0
      (hBack1 hoWs hrWs ml2 hml2)
      (fun h => by rcases hrc with rfl | rfl <;> exact absurd h (by decide))
  constructor
  · intro hcLt
    dsimp only [Arg.val] at hcLt
    have hlLt : l.toNat < loops.length := by have := vkPoly_ult_true hcLt; omega
    have ⟨st64, cnt64, lst, lcnt⟩ := hLps1.2 l.toNat hlLt
    apply ear_mul_vi; dsimp only; apply ear_add_vv; dsimp only
    apply vkPoly_wp_load64 (vkPoly_load_eq2_0 (by decide) hml2 lst)
    apply ear_mul_vi; dsimp only; apply ear_add_vv; dsimp only; apply ear_add_vi; dsimp only
    apply vkPoly_wp_load64 (vkPoly_load_eq2_off (by decide) hml2 lcnt)
    apply vkPoly_wp_let; dsimp only [Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
    apply vkPoly_wp_jnz; · (intro _; exact hFail2 6#64 (Or.inr rfl))
    intro hcStEq
    apply vkPoly_wp_let; dsimp only [Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
    apply vkPoly_wp_jnz; · (intro _; exact hFail2 6#64 (Or.inr rfl))
    intro hcCntGe3
    apply ear_sub_vv; dsimp only
    apply vkPoly_wp_let; dsimp only [Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
    apply vkPoly_wp_jnz; · (intro _; exact hFail2 6#64 (Or.inr rfl))
    intro hcCntLe
    have hStEq : (loops[l.toNat]'hlLt).start = cur.toNat := by
      have := congrArg BitVec.toNat (vkPoly_ne_false hcStEq)
      rwa [vkPoly_bv64_ofNat_toNat st64] at this
    have hCntGe3 : 3 ≤ (loops[l.toNat]'hlLt).count := by
      have h := vkPoly_ult_false hcCntGe3
      rw [vkPoly_bv64_ofNat_toNat cnt64, show (3 : BitVec 64).toNat = 3 from rfl] at h; omega
    have hCntLe : (loops[l.toNat]'hlLt).count ≤ pts.length - cur.toNat := by
      have hSub : (npBv - cur).toNat = pts.length - cur.toNat := by
        rw [vkPoly_bv64_sub_toNat (by omega)]; omega
      have h := vkPoly_ugt_false hcCntLe; rw [vkPoly_bv64_ofNat_toNat cnt64, hSub] at h; omega
    floop_inv
      (inv := fun (la2, bestRm, j, ()) ml =>
        ml2 = ml ∧ j.toNat ≤ (loops[l.toNat]'hlLt).count ∧
        (loops[l.toNat]'hlLt).start ≤ bestRm.toNat ∧
        bestRm.toNat < (loops[l.toNat]'hlLt).start + (loops[l.toNat]'hlLt).count ∧
        la2.toInt = (List.range j.toNat).foldl (fun acc k =>
          acc + vkPolyShoelaceEdge (pts.getD ((loops[l.toNat]'hlLt).start + k) default)
            (pts.getD ((loops[l.toNat]'hlLt).start +
              (if k + 1 = (loops[l.toNat]'hlLt).count then 0 else k + 1)) default)) 0 ∧
        -(j.toNat * 2 ^ 37 : Int) ≤ la2.toInt ∧ la2.toInt ≤ j.toNat * 2 ^ 37)
      (μ := fun (_, _, j, ()) => (loops[l.toNat]'hlLt).count - j.toNat)
    · fjump; exact ⟨rfl, Nat.zero_le _, by rw [vkPoly_bv64_ofNat_toNat st64]; omega,
        by rw [vkPoly_bv64_ofNat_toNat st64]; omega, rfl, by simp, by simp⟩
    rename_i ihJ hjLe hRmGe hRmLt hLaEq hLaB1 hLaB2
    constructor
    · intro hcJLt
      dsimp only [Arg.val] at hcJLt
      have hjLt : j.toNat < (loops[l.toNat]'hlLt).count := by
        have := vkPoly_ult_true hcJLt; rw [vkPoly_bv64_ofNat_toNat cnt64] at this; exact this
      apply ear_add_vv; dsimp only; apply ear_add_vi; dsimp only
      apply wp_join_group (ts := [i64])
        (P := fun (jn, ()) ml' => ml2 = ml' ∧
          jn.toNat = if j.toNat + 1 = (loops[l.toNat]'hlLt).count then 0 else j.toNat + 1)
      · rintro _Jjn ⟨jn, ⟨⟩⟩ ml' ⟨rfl, hjnEq⟩
        simp only [Blocks.get]
        have hs0N : (BitVec.ofNat 64 (loops[l.toNat]'hlLt).start + j).toNat =
            (loops[l.toNat]'hlLt).start + j.toNat := by
          rw [vkPoly_bv64_add_toNat (by rw [vkPoly_bv64_ofNat_toNat st64]; omega),
            vkPoly_bv64_ofNat_toNat st64]
        have hs1N : (BitVec.ofNat 64 (loops[l.toNat]'hlLt).start + jn).toNat =
            (loops[l.toNat]'hlLt).start +
              (if j.toNat + 1 = (loops[l.toNat]'hlLt).count then 0 else j.toNat + 1) := by
          rw [vkPoly_bv64_add_toNat
            (by rw [vkPoly_bv64_ofNat_toNat st64]; split at hjnEq <;> omega),
            vkPoly_bv64_ofNat_toNat st64, hjnEq]
        have hs0Lt : (BitVec.ofNat 64 (loops[l.toNat]'hlLt).start + j).toNat < pts.length := by
          omega
        have hs1Lt : (BitVec.ofNat 64 (loops[l.toNat]'hlLt).start + jn).toNat < pts.length := by
          split at hs1N <;> omega
        have hRmPLt : bestRm.toNat < pts.length := by omega
        have hPts2 := ear_pt2_frame (A := array64 hoPtr hoWs ⋆ array64 hrPtr hrWs)
          (by fperm hml2) hPts1
        have ⟨hLa', hLaB1', hLaB2'⟩ := ear_shoelace_bv64 hs0Lt hs1Lt (hAllBnd _ hs0Lt)
          (hAllBnd _ hs1Lt) (k := j.toNat) (by omega) ⟨hLaB1, hLaB2⟩
        dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
        refine ⟨_, ear_load_pt2_u hPts2 hs0Lt, _, ear_load_pt2_v hPts2 hs1Lt,
          _, ear_load_pt2_u hPts2 hs1Lt, _, ear_load_pt2_v hPts2 hs0Lt, ?_⟩
        intro Jrm ⟨hJrm, _⟩
        have hGoNext : ∀ rm' : BitVec 64,
            (loops[l.toNat]'hlLt).start ≤ rm'.toNat →
            rm'.toNat < (loops[l.toNat]'hlLt).start + (loops[l.toNat]'hlLt).count →
            Jrm.1 (rm', ()) ml2 := by
          intro rm' hrm1 hrm2
          apply hJrm _ ml2
          dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
          apply ihJ (_, rm', j + 1, ()) ml2 (ear_inc_dec hjLt (by omega))
          dsimp only
          have hInc := vkPoly_bv64_add1_toNat (x := j) (by omega)
          refine ⟨rfl, ear_inc_le hjLt (by omega), hrm1, hrm2, ?_,
            by rw [hInc]; exact hLaB1', by rw [hInc]; exact hLaB2'⟩
          rw [hInc, List.range_succ, List.foldl_append]
          simp only [List.foldl_cons, List.foldl_nil, ← hLaEq]
          rw [hLa', hs0N, hs1N]
        refine ⟨_, ear_load_pt2_u hPts2 hs0Lt, _, ear_load_pt2_u hPts2 hRmPLt,
          fun _ => hGoNext _ (by omega) (by omega), fun _ =>
          ⟨_, ear_load_pt2_u hPts2 hs0Lt, _, ear_load_pt2_u hPts2 hRmPLt, fun _ =>
            ⟨_, ear_load_pt2_v hPts2 hs0Lt, _, ear_load_pt2_v hPts2 hRmPLt,
              fun _ => hGoNext _ (by omega) (by omega),
              fun _ => hGoNext bestRm hRmGe hRmLt⟩,
            fun _ => hGoNext bestRm hRmGe hRmLt⟩⟩
      · intro Jjn hJjn
        dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
        have hInc := vkPoly_bv64_add1_toNat (x := j) (by omega)
        constructor
        · intro hcEq
          have hE : j.toNat + 1 = (loops[l.toNat]'hlLt).count := by
            have := congrArg BitVec.toNat (vkPoly_eq_true hcEq)
            rw [hInc, vkPoly_bv64_ofNat_toNat cnt64] at this; exact this
          exact hJjn _ ml2 ⟨rfl, by simp [hE]⟩
        · intro hcNe
          have hNe : j.toNat + 1 ≠ (loops[l.toNat]'hlLt).count := fun h =>
            vkPoly_eq_false hcNe (BitVec.eq_of_toNat_eq
              (by rw [hInc, vkPoly_bv64_ofNat_toNat cnt64]; exact h))
          exact hJjn _ ml2 ⟨rfl, by rw [hInc]; simp [hNe]⟩
    intro hcJGe
    dsimp only [Arg.val] at hcJGe
    have hjEq : j.toNat = (loops[l.toNat]'hlLt).count := by
      have := vkPoly_ult_false hcJGe; rw [vkPoly_bv64_ofNat_toNat cnt64] at this; omega
    have hAreaEq : la2.toInt = vkPolyRingArea2 pts (vkPolyLoopIndices (loops[l.toNat]'hlLt)) := by
      rw [hLaEq, hjEq]; exact ear_shoelace_eq pts _ _ hCntGe3
    -- Check sign of `la2`: `l == 0 -> la2 > 0`, `l > 0 -> la2 < 0`
    apply wp_join_group (ts := [])
      (P := fun _ ml' => ml2 = ml' ∧
        if l.toNat = 0 then 0 < vkPolyRingArea2 pts (vkPolyLoopIndices (loops[l.toNat]'hlLt))
        else vkPolyRingArea2 pts (vkPolyLoopIndices (loops[l.toNat]'hlLt)) < 0)
    · rintro _Jsg ⟨⟩ ml' ⟨rfl, hSignOk⟩
      simp only [Blocks.get]
      dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
      have ⟨hO1, hm1⟩ := vkPoly_stFlat l l (by omega) hml2
      have hm1s := vkPoly_sep_swap hm1
      have ⟨hO2, hm2⟩ := vkPoly_stFlat l bestRm (by omega) hm1s
      refine ⟨_, vkPoly_load_eq2 hml2 hHo1, hO1, _, vkPoly_load_eq2 hm1 hHr1, hO2, ?_⟩
      apply ih2 (cur + BitVec.ofNat 64 (loops[l.toNat]'hlLt).count, expA2 + la2, l + 1, ()) _
        (ear_inc_dec hlLt (by omega))
      dsimp only
      have hInc := vkPoly_bv64_add1_toNat (x := l) (by omega)
      have hCurAdd : (cur + BitVec.ofNat 64 (loops[l.toNat]'hlLt).count).toNat =
          cur.toNat + (loops[l.toNat]'hlLt).count := by
        rw [vkPoly_bv64_add_toNat (by rw [vkPoly_bv64_ofNat_toNat cnt64]; omega),
          vkPoly_bv64_ofNat_toNat cnt64]
      have hExpAdd : (expA2 + la2).toInt = expA2.toInt + la2.toInt := by
        rw [BitVec.toInt_add, Int.bmod_eq_of_le (by omega) (by omega)]
      refine ⟨ear_inc_le hlLt (by omega), by omega,
        by rw [hCurAdd, hCurSum, hInc, ear_foldl_loops_nat_eq hlLt],
        by rw [hExpAdd, hExpEq, hAreaEq, hInc, ear_foldl_loops_eq hlLt],
        by rw [hCurAdd, hExpAdd]; omega, by rw [hCurAdd, hExpAdd]; omega, ?_,
        _, _, by simp [hhoL], by simp [hhrL], vkPoly_sep_swap hm2, ?_, ?_⟩
      · intro k hk hlt1
        by_cases hlt : k < l.toNat
        · exact hLpsPrev k hk hlt
        · have hkEq : k = l.toNat := by omega
          subst hkEq; exact ⟨hCntGe3, by omega, hSignOk⟩
      · intro k hlt1
        by_cases hlt : k < l.toNat
        · rw [vkPoly_getD_set_ne hoWs (by omega)]; exact hHoId k hlt
        · have hkEq : k = l.toNat := by omega
          subst hkEq; rw [vkPoly_getD_set_self hoWs (by omega)]
      · intro k hlt1
        by_cases hlt : k < l.toNat
        · rw [vkPoly_getD_set_ne hoWs (by omega), vkPoly_getD_set_ne hrWs (by omega)]
          exact hHoHrPrev k hlt
        · have hkEq : k = l.toNat := by omega
          subst hkEq
          rw [vkPoly_getD_set_self hoWs (by omega), vkPoly_getD_set_self hrWs (by omega)]
          dsimp only
          rw [vkPoly_getD_eq loops hlLt]
          exact ⟨hlLt, by omega, hRmGe, hRmLt⟩
    · intro Jsg hJsg
      dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
      constructor
      · intro hcL0
        have hl0 : l.toNat = 0 := by
          have := congrArg BitVec.toNat (vkPoly_eq_true hcL0); exact this
        constructor
        · intro _; exact hFail2 3#64 (Or.inl rfl)
        · intro hcGt0
          have hGt : 0 < la2.toInt := by
            have := vkPoly_sle_false hcGt0; rw [show (0 : BitVec 64).toInt = 0 from rfl] at this
            exact this
          have hPos : if l.toNat = 0 then
              0 < vkPolyRingArea2 pts (vkPolyLoopIndices (loops[l.toNat]'hlLt))
              else vkPolyRingArea2 pts (vkPolyLoopIndices (loops[l.toNat]'hlLt)) < 0 := by
            split
            · rwa [← hAreaEq]
            · omega
          exact hJsg () ml2 ⟨rfl, hPos⟩
      · intro hcLNe0
        have hlNe0 : l.toNat ≠ 0 := fun h =>
          vkPoly_eq_false hcLNe0 (BitVec.eq_of_toNat_eq h)
        constructor
        · intro _; exact hFail2 3#64 (Or.inl rfl)
        · intro hcLt0
          have hLt : la2.toInt < 0 := by
            have := vkPoly_sge_false hcLt0; rw [show (0 : BitVec 64).toInt = 0 from rfl] at this
            exact this
          exact hJsg () ml2 ⟨rfl, by simp only [hlNe0, ↓reduceIte]; rwa [← hAreaEq]⟩
  intro hcGe2
  dsimp only [Arg.val] at hcGe2
  have hlEq2 : l.toNat = loops.length := by have := vkPoly_ult_false hcGe2; omega
  apply vkPoly_wp_let; dsimp only [Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
  apply vkPoly_wp_jnz; · (intro _; exact hFail2 3#64 (Or.inl rfl))
  intro hcCurEq
  apply vkPoly_wp_let; dsimp only [Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
  apply vkPoly_wp_jnz; · (intro _; exact hFail2 3#64 (Or.inl rfl))
  intro hcExpGt0
  have hCurNp : cur.toNat = pts.length := by
    have := congrArg BitVec.toNat (vkPoly_ne_false hcCurEq); omega
  have hExpPos : 0 < expA2.toInt := by
    have := vkPoly_sle_false hcExpGt0
    rw [show (0 : BitVec 64).toInt = 0 from rfl] at this; exact this
  have hExpTotal : expA2.toInt = vkPolyLoopsTotalArea2 pts loops := by
    rw [hExpEq, hlEq2, List.take_length]; rfl
  have hSumInit : (List.range loops.length).foldl (fun acc k =>
      acc + (loops.getD (hoWs.getD k 0#64).toNat default).count) 0 = pts.length := by
    rw [ear_sum_id_eq (fun k hk => hHoId k (by omega)), ← List.take_length (l := loops),
      ← hlEq2, ← hCurSum, hCurNp]
  have hInputWf : VkPolyEarInputWf pts loops :=
    ⟨hNlGe1, hNlMax, hNpGe3, hNpMax, hAllBnd,
     by rw [← List.take_length (l := loops), ← hlEq2, ← hCurSum, hCurNp],
     fun k hk => hLpsPrev k hk (by omega)⟩
  have hHo0Init : (hoWs.getD 0 0#64).toNat = 0 := hHoId 0 (by omega)
  have hHoHrInit : EarHoHrOk pts loops hoWs hrWs loops.length := by rw [← hlEq2]; exact hHoHrPrev
  clear ih2 hlLe2 hCurLe2 hCurSum hExpEq hLpsPrev hHoId hHoHrPrev hFail2
  floop_inv
    (inv := fun (l, ()) ml =>
      2 ≤ l.toNat ∧
      ∃ hoWs' hrWs' : List (BitVec 64), hoWs'.length = hCap ∧ hrWs'.length = hCap ∧
        (array64 hoPtr hoWs' ⋆ (array64 hrPtr hrWs' ⋆ Eq mR1)) ml ∧
        EarHoHrOk pts loops hoWs' hrWs' loops.length ∧
        (List.range loops.length).foldl (fun acc k =>
          acc + (loops.getD (hoWs'.getD k 0#64).toNat default).count) 0 = pts.length ∧
        (hoWs'.getD 0 0#64).toNat = 0)
    (μ := fun (l, ()) => loops.length - l.toNat)
  · fjump; exact ⟨by decide, hoWs, hrWs, hhoL, hhrL, hml2, hHoHrInit, hSumInit, hHo0Init⟩
  rename_i ml3 ih3 hlGe2 hoWs' hrWs' hhoL' hhrL' hml3 hHoHr3 hSum3 hHo03
  constructor
  · intro hcLt3
    dsimp only [Arg.val] at hcLt3
    have hlLt3 : l.toNat < loops.length := by have := vkPoly_ult_true hcLt3; omega
    have hkl := hHoHr3 l.toNat hlLt3
    apply ear_add_vi; dsimp only; apply vkPoly_ld_sep2 hml3 hHo1
    apply ear_mul_vi; dsimp only; apply ear_add_vv; dsimp only
    apply vkPoly_wp_load64 (vkPoly_load_arr_flat l (by omega) hml3)
    apply ear_add_vi; dsimp only; apply vkPoly_ld_sep2 hml3 hHr1
    apply ear_mul_vi; dsimp only; apply ear_add_vv; dsimp only
    apply vkPoly_wp_load64 (vkPoly_load_arr_flat l (by omega) (vkPoly_sep_swap hml3))
    have hKeyHoEq : hoWs'[l.toNat]'(by omega) = hoWs'.getD l.toNat 0#64 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    have hKeyHrEq : hrWs'[l.toNat]'(by omega) = hrWs'.getD l.toNat 0#64 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    floop_inv
      (inv := fun (pos, moving, ()) ml =>
        1 ≤ pos.toNat ∧ pos.toNat ≤ l.toNat ∧
        ∃ hoWs'' hrWs'' : List (BitVec 64), hoWs''.length = hCap ∧ hrWs''.length = hCap ∧
          (array64 hoPtr hoWs'' ⋆ (array64 hrPtr hrWs'' ⋆ Eq mR1)) ml ∧
          EarHoHrOk pts loops hoWs'' hrWs'' loops.length ∧
          earSumExcl loops hoWs'' loops.length pos.toNat +
            (loops.getD (hoWs'[l.toNat]'(by omega)).toNat default).count = pts.length ∧
          (hoWs''.getD 0 0#64).toNat = 0)
      (μ := fun (pos, moving, ()) => pos.toNat + if moving = 0#64 then 0 else 1)
    · fjump; refine ⟨by omega, Nat.le_refl _, hoWs', hrWs', hhoL', hhrL', hml3, hHoHr3, ?_, hHo03⟩
      rw [hKeyHoEq, ← ear_sum_split loops hoWs' loops.length l.toNat hlLt3]; exact hSum3
    rename_i mlP ihP hposGe1 hposLeL hoWs'' hrWs'' hhoL'' hhrL'' hmlP hHoHrP hSumExclP hHo0P
    apply wp_join_group (ts := []) (P := fun _ ml' => mlP = ml')
    · rintro _Jex ⟨⟩ ml' rfl
      simp only [Blocks.get]; dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
      have ⟨hO1, hm1⟩ := vkPoly_stFlat pos (hoWs'[l.toNat]'(by omega)) (by omega) hmlP
      have ⟨hO2, hm2⟩ := vkPoly_stFlat pos (hrWs'[l.toNat]'(by omega)) (by omega)
        (vkPoly_sep_swap hm1)
      refine ⟨_, vkPoly_load_eq2 hmlP hHo1, hO1, _, vkPoly_load_eq2 hm1 hHr1, hO2, ?_⟩
      apply ih3 (l + 1, ()) _ (ear_inc_dec hlLt3 (by omega)); dsimp only
      have hInc := vkPoly_bv64_add1_toNat (x := l) (by omega)
      refine ⟨by omega, _, _, by simp [hhoL''], by simp [hhrL''], vkPoly_sep_swap hm2, ?_, ?_, ?_⟩
      · intro k hk; by_cases hEq : k = pos.toNat
        · subst hEq; rw [vkPoly_getD_set_self hoWs'' (by omega),
            vkPoly_getD_set_self hrWs'' (by omega), hKeyHoEq, hKeyHrEq]; exact hkl
        · rw [vkPoly_getD_set_ne hoWs'' (Ne.symm hEq), vkPoly_getD_set_ne hrWs'' (Ne.symm hEq)]
          exact hHoHrP k hk
      · rw [ear_sum_split loops _ loops.length pos.toNat (by omega),
          ear_sumExcl_set_same, vkPoly_getD_set_self hoWs'' (by omega)]; exact hSumExclP
      · rw [vkPoly_getD_set_ne hoWs'' (by omega)]; exact hHo0P
    · intro Jex hJex
      dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
      constructor
      · intro hcGt1
        have hposGt1 : 1 < pos.toNat := by
          have := vkPoly_ugt_true hcGt1
          rw [show (1 : BitVec 64).toNat = 1 from rfl] at this; exact this
        constructor
        · intro hcMovNe0
          have hMovNe0 : moving ≠ 0#64 := vkPoly_ne_true hcMovNe0
          have hPm1N : (pos - 1).toNat = pos.toNat - 1 := by
            rw [vkPoly_bv64_sub_toNat (by rw [show (1 : BitVec 64).toNat = 1 from rfl]; omega)]; rfl
          have hPrevOk := hHoHrP (pos.toNat - 1) (by omega)
          have hPtsP := ear_pt2_frame (A := array64 hoPtr hoWs'' ⋆ array64 hrPtr hrWs'')
            (by fperm hmlP) hPts1
          have hKeyRmLt : (hrWs'[l.toNat]'(by omega)).toNat < pts.length := by
            rw [hKeyHrEq]; exact hkl.2.1
          have hPrevRmEq : hrWs''[(pos - 1).toNat]'(by omega) =
              hrWs''.getD (pos.toNat - 1) 0#64 := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
            congr 1
          have hPrevRmLt : (hrWs''[(pos - 1).toNat]'(by omega)).toNat < pts.length := by
            rw [hPrevRmEq]; exact hPrevOk.2.1
          refine ⟨_, vkPoly_load_eq2 hmlP hHr1,
            _, vkPoly_load_arr_flat (pos - 1) (by omega) (vkPoly_sep_swap hmlP), ?_⟩
          intro Jm ⟨hJm, _⟩
          have hSetMove0 : Jm.1 (pos, 0#64, ()) mlP := by
            apply hJm _ mlP; dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
            apply ihP (pos, 0#64, ()) mlP (by simp [hMovNe0])
            exact ⟨hposGe1, hposLeL, hoWs'', hrWs'', hhoL'', hhrL'', hmlP, hHoHrP, hSumExclP, hHo0P⟩
          have hDoSh : ∀ (_ : True),
              ∃ v, loadVal mlP i64 (outPtr + 16) = some v ∧
                ∃ v_1, loadVal mlP i64 (outPtr + 16) = some v_1 ∧
                  ∃ v_2, loadVal mlP i64 (v_1 + (pos - 1) * 8) = some v_2 ∧
                    storeOk mlP i64 (v + pos * 8) ∧
                      ∃ v_3, loadVal (storeMem mlP i64 (v + pos * 8) v_2) i64 (outPtr + 24) =
                        some v_3 ∧
                        storeOk (storeMem mlP i64 (v + pos * 8) v_2) i64 (v_3 + pos * 8) ∧
                          Jm.1 (pos - 1, moving, ())
                            (storeMem (storeMem mlP i64 (v + pos * 8) v_2) i64 (v_3 + pos * 8)
                              (hrWs''[(pos - 1).toNat]'(by omega))) := by
            intro _
            have ⟨hO1, hm1⟩ := vkPoly_stFlat pos (hoWs''[(pos - 1).toNat]'(by omega))
              (by omega) hmlP
            have ⟨hO2, hm2⟩ := vkPoly_stFlat pos (hrWs''[(pos - 1).toNat]'(by omega))
              (by omega) (vkPoly_sep_swap hm1)
            refine ⟨_, vkPoly_load_eq2 hmlP hHo1, _, vkPoly_load_eq2 hmlP hHo1,
              _, vkPoly_load_arr_flat (pos - 1) (by omega) hmlP, hO1,
              _, vkPoly_load_eq2 hm1 hHr1, hO2, ?_⟩
            apply hJm _ _; dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
            apply ihP (pos - 1, moving, ()) _ (by dsimp only; rw [hPm1N]; omega); dsimp only
            have ⟨hl1, hl2, hHH, hSm, hZ⟩ :=
              ear_prep_shift_step hhoL'' hhrL'' hNlHCap hposGt1 (by omega) hHoHrP hSumExclP hHo0P
            exact ⟨by omega, by omega, _, _, hl1, hl2, vkPoly_sep_swap hm2, hHH, hSm, hZ⟩
          intro Jc ⟨hJc, _⟩
          exact ⟨_, ear_load_pt2_u hPtsP hKeyRmLt, _, ear_load_pt2_u hPtsP hPrevRmLt,
            fun _ => hJc () mlP (hDoSh trivial),
            fun _ => ⟨_, ear_load_pt2_u hPtsP hKeyRmLt, _, ear_load_pt2_u hPtsP hPrevRmLt,
              fun _ => ⟨_, ear_load_pt2_v hPtsP hKeyRmLt, _, ear_load_pt2_v hPtsP hPrevRmLt,
                fun _ => hJc () mlP (hDoSh trivial), fun _ => hSetMove0⟩,
              fun _ => hSetMove0⟩⟩
        · intro _; exact hJex () mlP rfl
      · intro _; exact hJex () mlP rfl
  intro _
  -- Write `out->total_area2 = expected_area2` and return `BREP_OK`
  have ⟨hStA2, hmFinal⟩ := ear_prep_pack_final (expA2 := expA2) (hBack1 hoWs' hrWs' ml3 hml3)
  dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
  exact ⟨hStA2, hQ 1#64 rPtr hoPtr hrPtr tPtr rWs0 hoWs' hrWs' tWs0 _tris0.length pad0
    expA2.toInt _ (Or.inl rfl) hRC56 hHC56 hTC56 hNtLe0 (vkPoly_bv64_toInt_inRange expA2)
    hPad064 hrL0 hhoL' hhrL' htL0 hmFinal
    (fun _ => ⟨hInputWf, hExpTotal, hExpPos, hHoHr3, hSum3, hHo03⟩)⟩

#assert_std3 brep_vk_ear_prep_holes_wp

/-! ## 5. `24`: `brep_vk_ear_bridge_all_wp` -/

private theorem ear_range_sum_mono {loops : List VkPolyLoop2Model} {hoWs : List (BitVec 64)}
    {a b : Nat} (hab : a ≤ b) :
    (List.range a).foldl (fun acc k =>
      acc + (loops.getD (hoWs.getD k 0#64).toNat default).count) 0 ≤
    (List.range b).foldl (fun acc k =>
      acc + (loops.getD (hoWs.getD k 0#64).toNat default).count) 0 := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha
    exact Nat.le_refl _
  | succ b' ih =>
    by_cases hEq : a = b' + 1
    · subst hEq; exact Nat.le_refl _
    · rw [List.range_succ, List.foldl_append]; simp only [List.foldl_cons, List.foldl_nil]
      have := ih (by omega); omega

private theorem ear_array64_to_u64Ro {base : BitVec 64} {ws : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} {n : Nat}
    (hn : n ≤ ws.length) (hn58 : n < 2 ^ 58) (hm : (array64 base ws ⋆ R) m) :
    VkPolyU64RoArrayAt base ((List.range n).map (fun k => (ws.getD k 0#64).toNat)) m := by
  refine ⟨by simp; exact hn58, fun i hi => ?_⟩
  simp only [List.length_map, List.length_range] at hi
  simp only [List.getElem_map, List.getElem_range]
  refine ⟨(ws.getD i 0#64).isLt, ?_⟩
  have hL := vkPoly_array64_load hm (idx := i) (by omega)
  have hG : ws.getD i 0#64 = ws[i]'(by omega) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  rw [hG, BitVec.ofNat_toNat, BitVec.setWidth_eq]; exact hL

private theorem ear_loop_end_le_pts {pts : List VkPolyPt2Model} {loops : List VkPolyLoop2Model}
    (hWf : VkPolyEarInputWf pts loops) {hid : Nat} (hhid : hid < loops.length) :
    (loops.getD hid default).start + (loops.getD hid default).count ≤ pts.length := by
  rw [vkPoly_getD_eq loops hhid]
  have ⟨_, hSt, _⟩ := hWf.2.2.2.2.2.2 hid hhid
  rw [hSt, ← ear_foldl_loops_nat_eq (f := fun acc x => acc + x.count) (init := 0) hhid,
    ← hWf.2.2.2.2.2.1]
  have hTakeLe : ∀ (k : Nat) (hk : k ≤ loops.length),
      (loops.take k).foldl (fun acc x => acc + x.count) 0 ≤
      loops.foldl (fun acc x => acc + x.count) 0 := by
    intro k hk
    have hSp : loops = loops.take k ++ loops.drop k := (List.take_append_drop k loops).symm
    have hGe : ∀ (xs : List VkPolyLoop2Model) (init : Nat),
        init ≤ xs.foldl (fun acc x => acc + x.count) init := by
      intro xs; induction xs with
      | nil => intro init; exact Nat.le_refl _
      | cons x rest ih =>
        intro init; simp only [List.foldl_cons]
        exact Nat.le_trans (by omega) (ih (init + x.count))
    have hRHS : loops.foldl (fun acc x => acc + x.count) 0 =
        (loops.take k ++ loops.drop k).foldl (fun acc x => acc + x.count) 0 :=
      congrArg (List.foldl (fun acc x => acc + x.count) 0) (List.take_append_drop k loops).symm
    rw [hRHS, List.foldl_append]; exact hGe _ _
  exact hTakeLe (hid + 1) (by omega)

private theorem ear_sext32_0 {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (h : wp Γ Q X (k (0#64, ())) m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.sext 32 64) (Arg.imm 0#32, ())) k) m := by
  dsimp only [wp, Op.wp, OpCode.wp, lift1, vals, Arg.val]
  have heq : (0#32 : BitVec 32).signExtend 64 = 0#64 := by decide
  rw [heq]; exact h

public theorem brep_vk_ear_bridge_all_wp (Γ : Env)
    (hBridge : Γ.Has "brep_vk_find_eberly_bridge" brepVkFindEberlyBridgeSpec) :
    ∀ xs m Q X, brepVkEarBridgeAllSpec xs m Q X →
      Func.wp Γ brep_vk_ear_bridge_all.body xs m Q X := by
  dsimp only [brep_vk_ear_bridge_all]
  rintro ⟨ptsPtr, lpsPtr, nlBv, outPtr, ⟨⟩⟩ m Q X
    ⟨pts, loops, rPtr, hoPtr, hrPtr, tPtr, rCap, hCap, tCap, nt, pad, a2,
     rWs0, hoWs, hrWs, tWs, R,
     hNlEq, hWf, hRCapOk, hHCapOk, hRC56, hHC56, hTC56, hNtLe, hA2I, hPad64,
     hrL0, hhoL, hhrL, htL, hHoHr, hSumPts, hHo0, hm0, hRoR, hQ⟩
  have hNlGe1 : 1 ≤ loops.length := hWf.1
  have hNl64 : loops.length ≤ 64 := hWf.2.1
  have hNp4096 : pts.length ≤ 4096 := hWf.2.2.2.1
  obtain ⟨mR1, hmR0, hOutR, hOutHo, hOutHr, hHoLd, hHrLd, hPts1, hLps1, hBack1⟩ :=
    (ear_out_reframe hm0 hRoR).2.2
  have ⟨lp0St64, lp0Cnt64, _, llp0Cnt⟩ := hLps1.2 0 (by omega)
  have hLp0St : (loops[0]'(by omega)).start = 0 := (hWf.2.2.2.2.2.2 0 (by omega)).2.1
  have hLp0End : (loops[0]'(by omega)).count ≤ pts.length := by
    have := ear_loop_end_le_pts hWf (hid := 0) (by omega)
    rw [vkPoly_getD_eq loops (by omega), hLp0St, Nat.zero_add] at this; exact this
  have hLp0Ge3 : 3 ≤ (loops[0]'(by omega)).count := (hWf.2.2.2.2.2.2 0 (by omega)).1
  clear hm0
  dsimp only [Func.wp, brep_vk_ear_bridge_all_body]
  apply vkPoly_ld_sep hmR0 hOutR
  apply ear_sext32_0; dsimp only; apply ear_mul_vi; dsimp only
  apply ear_add_vv; dsimp only; apply ear_add_vi; dsimp only
  have llp0Cnt' : loadVal mR1 i64 (lpsPtr + 0#64 * 16 + 8) =
      some (BitVec.ofNat 64 (loops[0]'(by omega)).count) := llp0Cnt
  apply vkPoly_ld_sep hmR0 llp0Cnt'
  -- Loop 1 (`i < rlen`): initialize outer ring `[0, 1, ..., loops[0].count - 1]`
  floop_inv
    (inv := fun (i, ()) ml =>
      i.toNat ≤ (loops[0]'(by omega)).count ∧
      ∃ rWs : List (BitVec 64), rWs.length = rCap ∧ (array64 rPtr rWs ⋆ Eq mR1) ml ∧
        ∀ k, k < i.toNat → (rWs.getD k 0#64).toNat < pts.length)
    (μ := fun (i, ()) => (loops[0]'(by omega)).count - i.toNat)
  · fjump; exact ⟨Nat.zero_le _, rWs0, hrL0, hmR0, fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
  rename_i ml1 ih1 hiLe1 rWs1 hrL1 hml1 hR1Prev
  constructor
  · intro hcLt
    dsimp only [Arg.val] at hcLt
    have hiLt : i.toNat < (loops[0]'(by omega)).count := by
      have := vkPoly_ult_true hcLt; rw [vkPoly_bv64_ofNat_toNat lp0Cnt64] at this; exact this
    dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
    have ⟨hO, hm'⟩ := vkPoly_stFlat i i (by omega) hml1
    refine ⟨hO, ?_⟩
    apply ih1 (i + 1, ()) _ (ear_inc_dec hiLt (by omega))
    dsimp only
    have hInc := vkPoly_bv64_add1_toNat (x := i) (by omega)
    refine ⟨ear_inc_le hiLt (by omega), _, by simp [hrL1], hm', fun k hlt1 => ?_⟩
    by_cases hlt : k < i.toNat
    · rw [vkPoly_getD_set_ne rWs1 (by omega)]; exact hR1Prev k hlt
    · have hkEq : k = i.toNat := by omega
      subst hkEq; rw [vkPoly_getD_set_self rWs1 (by omega)]; omega
  intro hcGe1
  dsimp only [Arg.val] at hcGe1
  have hiEq1 : i.toNat = (loops[0]'(by omega)).count := by
    have := vkPoly_ult_false hcGe1; rw [vkPoly_bv64_ofNat_toNat lp0Cnt64] at this; omega
  have hR1Done : ∀ k, k < (loops[0]'(by omega)).count → (rWs1.getD k 0#64).toNat < pts.length :=
    fun k hk => hR1Prev k (by omega)
  clear ih1 hiLe1 hR1Prev hmR0
  -- Loop 2 (`l = 1..n_loops - 1`): splice each sorted hole via Eberly bridge
  floop_inv
    (inv := fun (rlen, l, ()) ml =>
      1 ≤ l.toNat ∧ l.toNat ≤ loops.length ∧
      rlen.toNat = (List.range l.toNat).foldl (fun acc k =>
        acc + (loops.getD (hoWs.getD k 0#64).toNat default).count) 0 + 2 * (l.toNat - 1) ∧
      ∃ rWs : List (BitVec 64), rWs.length = rCap ∧ (array64 rPtr rWs ⋆ Eq mR1) ml ∧
        ∀ k, k < rlen.toNat → (rWs.getD k 0#64).toNat < pts.length)
    (μ := fun (_, l, ()) => loops.length - l.toNat)
  · fjump
    have h1 : (1 : BitVec 64).toNat = 1 := rfl
    have h0Lt : 0 < loops.length := by omega
    refine ⟨by omega, by omega, ?_, rWs1, hrL1, hml1, ?_⟩
    · rw [vkPoly_bv64_ofNat_toNat lp0Cnt64, h1]
      simp only [Nat.sub_self, Nat.mul_zero, Nat.add_zero, List.range_one, List.foldl_cons,
        List.foldl_nil, Nat.zero_add, hHo0, vkPoly_getD_eq loops h0Lt]
    · rw [vkPoly_bv64_ofNat_toNat lp0Cnt64]; exact hR1Done
  rename_i ml2 ih2 hlGe1 hlLe2 hRlenEq rWs2 hrL2 hml2 hR2Ok
  have hRlenLe : rlen.toNat ≤ pts.length + 2 * (loops.length - 1) := by
    have := ear_range_sum_mono (loops := loops) (hoWs := hoWs) hlLe2; omega
  constructor
  · intro hcLt2
    dsimp only [Arg.val] at hcLt2
    have hlLt2 : l.toNat < loops.length := by have := vkPoly_ult_true hcLt2; omega
    have ⟨hHidLt, hHrmLt, hHrmGe, hHrmEnd⟩ := hHoHr l.toNat hlLt2
    have hHst64 := (hLps1.2 (hoWs.getD l.toNat 0#64).toNat hHidLt).1
    have hHcnt64 := (hLps1.2 (hoWs.getD l.toNat 0#64).toNat hHidLt).2.1
    have lHst := (hLps1.2 (hoWs.getD l.toNat 0#64).toNat hHidLt).2.2.1
    have lHcnt := (hLps1.2 (hoWs.getD l.toNat 0#64).toNat hHidLt).2.2.2
    have hHstN : (loops.getD (hoWs.getD l.toNat 0#64).toNat default).start =
        (loops[(hoWs.getD l.toNat 0#64).toNat]'hHidLt).start := by
      rw [vkPoly_getD_eq loops hHidLt]
    have hHcntN : (loops.getD (hoWs.getD l.toNat 0#64).toNat default).count =
        (loops[(hoWs.getD l.toNat 0#64).toNat]'hHidLt).count := by
      rw [vkPoly_getD_eq loops hHidLt]
    have hHEndPts : (loops[(hoWs.getD l.toNat 0#64).toNat]'hHidLt).start +
        (loops[(hoWs.getD l.toNat 0#64).toNat]'hHidLt).count ≤ pts.length := by
      have := ear_loop_end_le_pts hWf hHidLt; rwa [hHstN, hHcntN] at this
    have hRlenNext : rlen.toNat + ((loops[(hoWs.getD l.toNat 0#64).toNat]'hHidLt).count + 2) ≤
        pts.length + 2 * (loops.length - 1) := by
      have hM := ear_range_sum_mono (loops := loops) (hoWs := hoWs) (a := l.toNat + 1)
        (b := loops.length) (by omega)
      rw [List.range_succ, List.foldl_append] at hM
      simp only [List.foldl_cons, List.foldl_nil, hHcntN] at hM
      omega
    have lHoL := hHoLd l.toNat (by omega)
    have lHrL := hHrLd l.toNat (by omega)
    apply ear_add_vi; dsimp only; apply vkPoly_ld_sep hml2 hOutHo
    apply ear_mul_vi; dsimp only; apply ear_add_vv; dsimp only
    apply vkPoly_ld_sep0 (by decide) hml2 lHoL
    apply ear_add_vi; dsimp only; apply vkPoly_ld_sep hml2 hOutHr
    apply ear_mul_vi; dsimp only; apply ear_add_vv; dsimp only
    apply vkPoly_ld_sep0 (by decide) hml2 lHrL
    apply ear_mul_vi; dsimp only; apply ear_add_vv; dsimp only
    apply vkPoly_ld_sep0 (by decide) hml2 lHst
    apply ear_mul_vi; dsimp only; apply ear_add_vv; dsimp only; apply ear_add_vi; dsimp only
    apply vkPoly_ld_sep_off (by decide) hml2 lHcnt
    -- Call `brep_vk_find_eberly_bridge(pts, ring, rlen, m_idx)`
    apply wp_call_of_spec; apply hBridge; dsimp only [vals, Arg.val]
    refine ⟨pts, (List.range rlen.toNat).map (fun k => (rWs2.getD k 0#64).toNat),
      ear_pt2_frame hml2 hPts1,
      ear_array64_to_u64Ro (by omega) (by omega) hml2,
      by simp, hHrmLt, ?_, fun bpos hbposLe => ?_⟩
    · intro k hk
      simp only [List.length_map, List.length_range] at hk
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; exact hk),
        Option.getD_some, List.getElem_map, List.getElem_range]
      exact hR2Ok k hk
    -- Check `bpos >= rlen`
    apply vkPoly_wp_let; dsimp only [Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
    apply vkPoly_wp_jnz
    · intro _
      exact hQ 0#64 rWs2 ml2 hrL2 (hBack1 rWs2 ml2 hml2) (Or.inl rfl)
    intro hcBposLt
    have hbposLt : bpos.toNat < rlen.toNat := by have := vkPoly_uge_false hcBposLt; omega
    apply ear_add_vi; dsimp only
    apply ear_mul_vi; dsimp only; apply ear_add_vv; dsimp only
    apply vkPoly_wp_load64 (vkPoly_load_arr_flat bpos (by omega) hml2)
    have hBvidLt : (rWs2[bpos.toNat]'(by omega)).toNat < pts.length := by
      have := hR2Ok bpos.toNat hbposLt
      rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
        Option.getD_some] at this
    have hAddN : (BitVec.ofNat 64 (loops[(hoWs.getD l.toNat 0#64).toNat]'hHidLt).count +
        (2 : BitVec 64)).toNat =
        (loops[(hoWs.getD l.toNat 0#64).toNat]'hHidLt).count + 2 := by
      rw [vkPoly_bv64_add_toNat
        (by rw [vkPoly_bv64_ofNat_toNat hHcnt64, show (2 : BitVec 64).toNat = 2 from rfl]; omega),
        vkPoly_bv64_ofNat_toNat hHcnt64]; rfl
    have hBp1N : (bpos + (1 : BitVec 64)).toNat = bpos.toNat + 1 :=
      vkPoly_bv64_add1_toNat (x := bpos) (by omega)
    -- Shift tail loop (`mv > bpos + 1`)
    floop_inv
      (inv := fun (mv, ()) ml =>
        bpos.toNat + 1 ≤ mv.toNat ∧ mv.toNat ≤ rlen.toNat ∧
        ∃ rWs : List (BitVec 64), rWs.length = rCap ∧ (array64 rPtr rWs ⋆ Eq mR1) ml ∧
          (∀ k, k < mv.toNat → (rWs.getD k 0#64).toNat < pts.length) ∧
          (∀ k, mv.toNat + ((loops[(hoWs.getD l.toNat 0#64).toNat]'hHidLt).count + 2) ≤ k →
            k < rlen.toNat + ((loops[(hoWs.getD l.toNat 0#64).toNat]'hHidLt).count + 2) →
            (rWs.getD k 0#64).toNat < pts.length))
      (μ := fun (mv, ()) => mv.toNat)
    · fjump; exact ⟨by omega, Nat.le_refl _, rWs2, hrL2, hml2, hR2Ok, fun _ h1 h2 => by omega⟩
    rename_i mlMv ihMv hmvGe hmvLe rWsMv hrLMv hmlMv hMvPre hMvPost
    constructor
    · intro hcMvGt
      dsimp only [lift2, Arg.val] at hcMvGt
      have hmvGt : bpos.toNat + 1 < mv.toNat := by
        have := vkPoly_ugt_true hcMvGt; rw [hBp1N] at this; exact this
      have hMvSubN : (mv - (1 : BitVec 64)).toNat = mv.toNat - 1 := by
        rw [vkPoly_bv64_sub_toNat (by rw [show (1 : BitVec 64).toNat = 1 from rfl]; omega)]; rfl
      have hDstN : ((mv - (1 : BitVec 64)) + (BitVec.ofNat 64
          (loops[(hoWs.getD l.toNat 0#64).toNat]'hHidLt).count + (2 : BitVec 64))).toNat =
          (mv.toNat - 1) + ((loops[(hoWs.getD l.toNat 0#64).toNat]'hHidLt).count + 2) := by
        rw [vkPoly_bv64_add_toNat (by rw [hMvSubN, hAddN]; omega), hMvSubN, hAddN]
      dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
      have ⟨hO, hm'⟩ := vkPoly_stFlat ((mv - (1 : BitVec 64)) + (BitVec.ofNat 64
          (loops[(hoWs.getD l.toNat 0#64).toNat]'hHidLt).count + (2 : BitVec 64)))
          (rWsMv[(mv - (1 : BitVec 64)).toNat]'(by omega)) (by omega) hmlMv
      refine ⟨_, vkPoly_load_arr_flat (mv - (1 : BitVec 64)) (by omega) hmlMv, hO, ?_⟩
      apply ihMv (mv - (1 : BitVec 64), ()) _ (by dsimp only; omega)
      dsimp only
      have hSrcOk : (rWsMv[(mv - (1 : BitVec 64)).toNat]'(by omega)).toNat < pts.length := by
        have h0 := hMvPre (mv.toNat - 1) (by omega)
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
          Option.getD_some] at h0
        have hEqE : rWsMv[(mv - (1 : BitVec 64)).toNat]'(by omega) =
            rWsMv[mv.toNat - 1]'(by omega) := by
          congr 1
        rw [hEqE]; exact h0
      refine ⟨by omega, by omega, _, by simp [hrLMv], hm', ?_, ?_⟩
      · intro k hk
        rw [vkPoly_getD_set_ne rWsMv (by omega)]; exact hMvPre k (by omega)
      · intro k hk1 hk2
        by_cases hEq : k = (mv.toNat - 1) +
            ((loops[(hoWs.getD l.toNat 0#64).toNat]'hHidLt).count + 2)
        · have hkD : k = ((mv - (1 : BitVec 64)) + (BitVec.ofNat 64
              (loops[(hoWs.getD l.toNat 0#64).toNat]'hHidLt).count + (2 : BitVec 64))).toNat := by
            rw [hDstN]; exact hEq
          rw [hkD, vkPoly_getD_set_self rWsMv (by omega)]; exact hSrcOk
        · rw [vkPoly_getD_set_ne rWsMv (by omega)]; exact hMvPost k (by omega) hk2
    intro hcMvLe
    dsimp only [lift2, Arg.val] at hcMvLe
    have hmvEq : mv.toNat = bpos.toNat + 1 := by
      have := vkPoly_ugt_false hcMvLe; rw [hBp1N] at this; omega
    apply ear_sub_vv; dsimp only
    rw [hHstN] at hHrmGe hHrmEnd
    have hMoffN : (hrWs.getD l.toNat 0#64 -
        BitVec.ofNat 64 (loops[(hoWs.getD l.toNat 0#64).toNat]'hHidLt).start).toNat =
        (hrWs.getD l.toNat 0#64).toNat - (loops[(hoWs.getD l.toNat 0#64).toNat]'hHidLt).start := by
      rw [vkPoly_bv64_sub_toNat (by rw [vkPoly_bv64_ofNat_toNat hHst64]; omega),
        vkPoly_bv64_ofNat_toNat hHst64]
    -- Hole-copy loop (`j < h_cnt`)
    floop_inv
      (inv := fun (j, ()) ml =>
        j.toNat ≤ (loops[(hoWs.getD l.toNat 0#64).toNat]'hHidLt).count ∧
        ∃ rWs : List (BitVec 64), rWs.length = rCap ∧ (array64 rPtr rWs ⋆ Eq mR1) ml ∧
          (∀ k, k < bpos.toNat + 1 + j.toNat → (rWs.getD k 0#64).toNat < pts.length) ∧
          (∀ k, bpos.toNat + 1 + ((loops[(hoWs.getD l.toNat 0#64).toNat]'hHidLt).count + 2) ≤ k →
            k < rlen.toNat + ((loops[(hoWs.getD l.toNat 0#64).toNat]'hHidLt).count + 2) →
            (rWs.getD k 0#64).toNat < pts.length))
      (μ := fun (j, ()) => (loops[(hoWs.getD l.toNat 0#64).toNat]'hHidLt).count - j.toNat)
    · fjump
      exact ⟨Nat.zero_le _, rWsMv, hrLMv, hmlMv,
        fun k hk => hMvPre k (by rw [show (0 : BitVec 64).toNat = 0 from rfl] at hk; omega),
        fun k hk1 hk2 => hMvPost k (by omega) hk2⟩
    rename_i mlJ ihJ hjLe rWsJ hrLJ hmlJ hJPre hJPost
    constructor
    · intro hcJLt
      dsimp only [Arg.val] at hcJLt
      have hjLt : j.toNat < (loops[(hoWs.getD l.toNat 0#64).toNat]'hHidLt).count := by
        have := vkPoly_ult_true hcJLt; rw [vkPoly_bv64_ofNat_toNat hHcnt64] at this; exact this
      apply ear_add_vv; dsimp only
      apply wp_join_group (ts := [i64])
        (P := fun (hoff, ()) ml' => mlJ = ml' ∧
          hoff.toNat < (loops[(hoWs.getD l.toNat 0#64).toNat]'hHidLt).count)
      · rintro _Jho ⟨hoff, ⟨⟩⟩ ml' ⟨rfl, hhoffLt⟩
        simp only [Blocks.get]
        have hDstN : (bpos + (1 : BitVec 64) + j).toNat = bpos.toNat + 1 + j.toNat := by
          rw [vkPoly_bv64_add_toNat (by rw [hBp1N]; omega), hBp1N]
        have hValN : (BitVec.ofNat 64 (loops[(hoWs.getD l.toNat 0#64).toNat]'hHidLt).start +
            hoff).toNat =
            (loops[(hoWs.getD l.toNat 0#64).toNat]'hHidLt).start + hoff.toNat := by
          rw [vkPoly_bv64_add_toNat (by rw [vkPoly_bv64_ofNat_toNat hHst64]; omega),
            vkPoly_bv64_ofNat_toNat hHst64]
        dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
        have ⟨hO, hm'⟩ := vkPoly_stFlat (bpos + (1 : BitVec 64) + j)
          (BitVec.ofNat 64 (loops[(hoWs.getD l.toNat 0#64).toNat]'hHidLt).start + hoff)
          (by omega) hmlJ
        refine ⟨hO, ?_⟩
        apply ihJ (j + 1, ()) _ (ear_inc_dec hjLt (by omega))
        dsimp only
        have hInc := vkPoly_bv64_add1_toNat (x := j) (by omega)
        refine ⟨ear_inc_le hjLt (by omega), _, by simp [hrLJ], hm', ?_, ?_⟩
        · intro k hk
          by_cases hEq : k = bpos.toNat + 1 + j.toNat
          · rw [show k = (bpos + (1 : BitVec 64) + j).toNat by rw [hDstN]; exact hEq,
              vkPoly_getD_set_self rWsJ (by omega)]
            omega
          · rw [vkPoly_getD_set_ne rWsJ (by omega)]; exact hJPre k (by omega)
        · intro k hk1 hk2
          rw [vkPoly_getD_set_ne rWsJ (by omega)]; exact hJPost k hk1 hk2
      · intro Jho hJho
        dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
        have hSumN : ((hrWs.getD l.toNat 0#64 -
            BitVec.ofNat 64 (loops[(hoWs.getD l.toNat 0#64).toNat]'hHidLt).start) + j).toNat =
            ((hrWs.getD l.toNat 0#64).toNat -
              (loops[(hoWs.getD l.toNat 0#64).toNat]'hHidLt).start) + j.toNat := by
          rw [vkPoly_bv64_add_toNat (by rw [hMoffN]; omega), hMoffN]
        constructor
        · intro hcGe
          have hGe : (loops[(hoWs.getD l.toNat 0#64).toNat]'hHidLt).count ≤
              ((hrWs.getD l.toNat 0#64 -
                BitVec.ofNat 64 (loops[(hoWs.getD l.toNat 0#64).toNat]'hHidLt).start) +
                j).toNat := by
            have := vkPoly_uge_true hcGe; rw [vkPoly_bv64_ofNat_toNat hHcnt64] at this; exact this
          have hSub : (((hrWs.getD l.toNat 0#64 -
              BitVec.ofNat 64 (loops[(hoWs.getD l.toNat 0#64).toNat]'hHidLt).start) + j) -
              BitVec.ofNat 64 (loops[(hoWs.getD l.toNat 0#64).toNat]'hHidLt).count).toNat =
              ((hrWs.getD l.toNat 0#64).toNat -
                (loops[(hoWs.getD l.toNat 0#64).toNat]'hHidLt).start) + j.toNat -
              (loops[(hoWs.getD l.toNat 0#64).toNat]'hHidLt).count := by
            rw [vkPoly_bv64_sub_toNat (by rw [vkPoly_bv64_ofNat_toNat hHcnt64]; omega),
              vkPoly_bv64_ofNat_toNat hHcnt64, hSumN]
          exact hJho _ mlJ ⟨rfl, by omega⟩
        · intro hcLt
          have hLt := vkPoly_uge_false hcLt
          rw [vkPoly_bv64_ofNat_toNat hHcnt64] at hLt
          exact hJho _ mlJ ⟨rfl, by omega⟩
    intro hcJGe
    dsimp only [Arg.val] at hcJGe
    have hjEq : j.toNat = (loops[(hoWs.getD l.toNat 0#64).toNat]'hHidLt).count := by
      have := vkPoly_ult_false hcJGe; rw [vkPoly_bv64_ofNat_toNat hHcnt64] at this; omega
    -- Write the two bridge closing vertices `m_idx` and `b_vid`, advance `rlen` & `l`
    have hIdx1 : (bpos + (1 : BitVec 64) + BitVec.ofNat 64
        (loops[(hoWs.getD l.toNat 0#64).toNat]'hHidLt).count).toNat =
        bpos.toNat + 1 + (loops[(hoWs.getD l.toNat 0#64).toNat]'hHidLt).count := by
      rw [vkPoly_bv64_add_toNat (by rw [hBp1N, vkPoly_bv64_ofNat_toNat hHcnt64]; omega),
        hBp1N, vkPoly_bv64_ofNat_toNat hHcnt64]
    have hBp2N : (bpos + (2 : BitVec 64)).toNat = bpos.toNat + 2 := by
      rw [vkPoly_bv64_add_toNat (by rw [show (2 : BitVec 64).toNat = 2 from rfl]; omega)]; rfl
    have hIdx2 : (bpos + (2 : BitVec 64) + BitVec.ofNat 64
        (loops[(hoWs.getD l.toNat 0#64).toNat]'hHidLt).count).toNat =
        bpos.toNat + 2 + (loops[(hoWs.getD l.toNat 0#64).toNat]'hHidLt).count := by
      rw [vkPoly_bv64_add_toNat (by rw [hBp2N, vkPoly_bv64_ofNat_toNat hHcnt64]; omega),
        hBp2N, vkPoly_bv64_ofNat_toNat hHcnt64]
    dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
    have ⟨hO1, hm1⟩ := vkPoly_stFlat (bpos + (1 : BitVec 64) + BitVec.ofNat 64
        (loops[(hoWs.getD l.toNat 0#64).toNat]'hHidLt).count)
      (hrWs.getD l.toNat 0#64) (by omega) hmlJ
    have ⟨hO2, hm2⟩ := vkPoly_stFlat (bpos + (2 : BitVec 64) + BitVec.ofNat 64
        (loops[(hoWs.getD l.toNat 0#64).toNat]'hHidLt).count)
      (rWs2[bpos.toNat]'(by omega)) (by rw [List.length_set]; omega) hm1
    refine ⟨hO1, hO2, ?_⟩
    apply ih2 (rlen + (BitVec.ofNat 64 (loops[(hoWs.getD l.toNat 0#64).toNat]'hHidLt).count +
      (2 : BitVec 64)), l + 1, ()) _ (ear_inc_dec hlLt2 (by omega))
    dsimp only
    have hInc := vkPoly_bv64_add1_toNat (x := l) (by omega)
    have hRlenAdd : (rlen + (BitVec.ofNat 64
        (loops[(hoWs.getD l.toNat 0#64).toNat]'hHidLt).count + (2 : BitVec 64))).toNat =
        rlen.toNat + ((loops[(hoWs.getD l.toNat 0#64).toNat]'hHidLt).count + 2) := by
      rw [vkPoly_bv64_add_toNat (by rw [hAddN]; omega), hAddN]
    refine ⟨by omega, ear_inc_le hlLt2 (by omega), ?_, _, by simp [hrLJ], hm2, ?_⟩
    · rw [hRlenAdd, hRlenEq, hInc, List.range_succ, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil, hHcntN]; omega
    · intro k hk
      rw [hRlenAdd] at hk
      by_cases h2 : k = bpos.toNat + 2 + (loops[(hoWs.getD l.toNat 0#64).toNat]'hHidLt).count
      · have hk2 : k = (bpos + (2 : BitVec 64) + BitVec.ofNat 64
            (loops[(hoWs.getD l.toNat 0#64).toNat]'hHidLt).count).toNat := by rw [hIdx2]; exact h2
        rw [hk2, vkPoly_getD_set_self _ (by rw [List.length_set]; omega)]
        exact hBvidLt
      · rw [vkPoly_getD_set_ne _ (by omega)]
        by_cases h1 : k = bpos.toNat + 1 + (loops[(hoWs.getD l.toNat 0#64).toNat]'hHidLt).count
        · have hk1 : k = (bpos + (1 : BitVec 64) + BitVec.ofNat 64
              (loops[(hoWs.getD l.toNat 0#64).toNat]'hHidLt).count).toNat := by rw [hIdx1]; exact h1
          rw [hk1, vkPoly_getD_set_self rWsJ (by omega)]
          exact hHrmLt
        · rw [vkPoly_getD_set_ne rWsJ (by omega)]
          by_cases hPre : k < bpos.toNat + 1 + (loops[(hoWs.getD l.toNat 0#64).toNat]'hHidLt).count
          · exact hJPre k (by omega)
          · exact hJPost k (by omega) hk
  intro hcGe2
  dsimp only [Arg.val] at hcGe2
  have hlEq2 : l.toNat = loops.length := by have := vkPoly_ult_false hcGe2; omega
  exact hQ rlen rWs2 ml2 hrL2 (hBack1 rWs2 ml2 hml2)
    (Or.inr ⟨by rw [hRlenEq, hlEq2, hSumPts], hR2Ok⟩)

#assert_std3 brep_vk_ear_bridge_all_wp


end LeanQbe.T.Examples.BRep.Proofs
