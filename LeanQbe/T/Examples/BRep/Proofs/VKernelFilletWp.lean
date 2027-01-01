/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.VKernelFillet
public import LeanQbe.T.Examples.BRep.Spec.VKernelFillet
public import LeanQbe.T.Examples.BRep.Proofs.VKernelFilletMath
public import LeanQbe.T.Examples.BRep.Proofs.VKernelFilletCoreWp
public import LeanQbe.T.Examples.BRep.Proofs.VKernelFilletShellWp
public import LeanQbe.T.Examples.BRep.Proofs.VKernelFilletV2Math
public import LeanQbe.T.Examples.BRep.Proofs.VKernelFilletV2Wp
public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Native.ExecConfig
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
# FrameCalc V2.10 Filleted-Box WP Proofs & Closed `brepVKernelFilletUnit` (`VKernelFilletWp.lean`)

`Γ`-parametric FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`,
`0 sorry`, `0 maxHeartbeats`, `100%` `#assert_std3`) WP proofs for functions `16a`–`20` plus the
closed, zero-extern, acyclic `ModuleOk` & `QbeUnit` (`brepVKernelFilletUnit`) covering all `24`
pure-GPR C0 functions in `BRep/Src/VKernelFillet.lean`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.BRep.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.Native
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Src.VKernelFillet
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC

/-! ## 1. Local Arithmetic & Store-Sequence Helpers -/

local macro "flet_eval" : tactic =>
  `(tactic| repeat first | apply vkFillet_wp_let_add64 | apply vkFillet_wp_let_mul64)

local macro "fstore1 " s:ident hp:ident : tactic =>
  `(tactic| (flet_eval; dsimp only [Arg.val]; rw [$hp:ident]; apply vkFillet_wp_store64_arg $s))

local macro "fstore1v " s:ident hp:ident hv:ident : tactic =>
  `(tactic| (
    flet_eval; dsimp only [Arg.val]; rw [$hp:ident]; try rw [$hv:ident]
    apply vkFillet_wp_store64_arg $s))

local macro "fstore16_surf " hok:ident hp:ident hx:ident hy:ident hz:ident : tactic =>
  `(tactic| (
    obtain ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, _⟩ := $hok
    dsimp only; rw [$hp:ident]; apply vkFillet_wp_store64_arg s0
    fstore1 s1 $hp; fstore1v s2 $hp $hx; fstore1v s3 $hp $hy; fstore1v s4 $hp $hz
    fstore1 s5 $hp; fstore1 s6 $hp; fstore1 s7 $hp; fstore1 s8 $hp; fstore1 s9 $hp
    fstore1 s10 $hp; fstore1 s11 $hp; fstore1 s12 $hp; fstore1 s13 $hp
    fstore1 s14 $hp; fstore1 s15 $hp))

private theorem wp_let_sext32_64 {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a : Arg Val i32} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a.val.signExtend 64, ())) m) :
    wp Γ Q X (.let_ { sig := [i32], code := .sext 32 64, args := (a, ()) } k) m := by
  rw [wp_let]; exact hk

private theorem wp_let_sub64 {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a.val - b.val, ())) m) :
    wp Γ Q X (.let_ { sig := [i64, i64], code := .sub i64, args := (a, b, ()) } k) m := by
  rw [wp_let]; exact hk

private theorem wp_store64_addr_eq {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {v : Arg Val i64} {a a' : BitVec 64} {k : Expr Val Cont rs}
    (ha : a = a') (hok : storeOk m i64 a') (hk : wp Γ Q X k (storeMem m i64 a' v.val)) :
    wp Γ Q X (Expr.store (t := i64) v (Arg.var a) k) m := ha ▸ ⟨hok, hk⟩

private theorem wp_store64_var {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {v v' a a' : BitVec 64} {k : Expr Val Cont rs}
    (hv : v = v') (ha : a = a') (hok : storeOk m i64 a')
    (hk : wp Γ Q X k (storeMem m i64 a' v')) :
    wp Γ Q X (Expr.store (t := i64) (Arg.var v) (Arg.var a) k) m := by
  subst hv; subst ha; exact ⟨hok, hk⟩

private theorem wp_store64_imm {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {v v' a a' : BitVec 64} {k : Expr Val Cont rs}
    (hv : v = v') (ha : a = a') (hok : storeOk m i64 a')
    (hk : wp Γ Q X k (storeMem m i64 a' v')) :
    wp Γ Q X (Expr.store (t := i64) (Arg.imm v) (Arg.var a) k) m := by
  subst hv; subst ha; exact ⟨hok, hk⟩

private theorem bv64_sext6_128 :
    BitVec.signExtend 64 (6 : BitVec 32) * (128 : BitVec 64) = BitVec.ofNat 64 (128 * 6) := rfl

local macro "flet_rw" : tactic =>
  `(tactic| repeat first
    | apply vkFillet_wp_let_add64
    | apply vkFillet_wp_let_mul64
    | apply wp_let_sext32_64
    | apply wp_let_sub64)

local macro "fstore4_const " hok:ident : tactic =>
  `(tactic| (
    obtain ⟨s0, s1, s2, s3, _⟩ := $hok
    flet_eval; dsimp only [Arg.val]; apply vkFillet_wp_store64_arg s0
    flet_eval; dsimp only [Arg.val]; apply vkFillet_wp_store64_arg s1
    flet_eval; dsimp only [Arg.val]; apply vkFillet_wp_store64_arg s2
    flet_eval; dsimp only [Arg.val]; apply vkFillet_wp_store64_arg s3))

private theorem fbox_arith_in_i64 {b : VkFilletBoxModel} (hb : b.Valid) :
    vkFilletInI64Range (b.x0 + b.r) ∧ vkFilletInI64Range (b.x1 - b.r) ∧
    vkFilletInI64Range (b.y0 + b.r) ∧ vkFilletInI64Range (b.y1 - b.r) ∧
    vkFilletInI64Range (b.z1 - b.r) := by
  rcases hb with ⟨hx0, hx1, hy0, hy1, hz0, hz1, _, _, _, hr, _, _⟩
  unfold vkFilletInCoord vkFilletValidRadius vkFilletCoordBound vkFilletInI64Range at *
  refine ⟨by omega, by omega, by omega, by omega, by omega⟩

private theorem fbox4_ring_in_i64 {b : VkFilletBoxModel} (hb : b.Valid) (q : Nat) (hq : q < 4) :
    let ax0 := b.x0 + b.r; let ax1 := b.x1 - b.r
    let ay0 := b.y0 + b.r; let ay1 := b.y1 - b.r
    let ix : Int := (q % 2 : Nat); let iy : Int := (q / 2 : Nat)
    vkFilletInI64Range (b.x0 + ix * (b.x1 - b.x0)) ∧
    vkFilletInI64Range (ay0 + iy * (ay1 - ay0)) ∧
    vkFilletInI64Range (ax0 + ix * (ax1 - ax0)) ∧
    vkFilletInI64Range (b.y0 + iy * (b.y1 - b.y0)) := by
  dsimp only
  rcases hb with ⟨hx0, hx1, hy0, hy1, hz0, hz1, _, _, _, hr, _, _⟩
  unfold vkFilletInCoord vkFilletValidRadius vkFilletCoordBound vkFilletInI64Range at *
  have hqCases : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by omega
  rcases hqCases with rfl | rfl | rfl | rfl <;>
    refine ⟨by omega, by omega, by omega, by omega⟩

private theorem fbox4_bit0_eq (q : BitVec 64) :
    q &&& (1 : BitVec 64) = BitVec.ofInt 64 (q.toNat % 2 : Nat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (1 : BitVec 64).toNat = 1 from rfl, Nat.and_one_is_mod]
  change q.toNat % 2 = (BitVec.ofNat 64 (q.toNat % 2)).toNat
  rw [vkFillet_bv64_ofNat_toNat (by omega)]

private theorem fbox4_shr1_eq (q : BitVec 64) (hq : q.toNat < 4) :
    q >>> (1 : Nat) = BitVec.ofInt 64 (q.toNat / 2 : Nat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one]
  change q.toNat / 2 = (BitVec.ofNat 64 (q.toNat / 2)).toNat
  rw [vkFillet_bv64_ofNat_toNat (by omega)]

private theorem fbox4_ring_len (f : Nat → List VkFilletVertModel)
    (h2 : ∀ q, (f q).length = 2) (n : Nat) :
    ((List.range n).flatMap f).length = 2 * n := by
  induction n with
  | zero => rfl
  | succ k ih => rw [List.range_succ, List.flatMap_append, List.length_append, ih]; simp [h2]; omega

/-! ## 2. Function 16a: `vkFillet_emit_fbox1_geom_wp` -/

private theorem wp_emit_fbox1_vert {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {m : Mem 64} {vPtr vx vy vz : BitVec 64} {idx : BitVec 32}
    {vs : List VkFilletVertModel} {rem : Nat} {R : Mem 64 → Prop}
    {k : Expr Val Cont rs}
    (v : VkFilletVertModel)
    (hxR : vkFilletInI64Range v.x) (hyR : vkFilletInI64Range v.y)
    (hzR : vkFilletInI64Range v.z) (hpad : v.pad = 0)
    (hvx : vx = BitVec.ofInt 64 v.x) (hvy : vy = BitVec.ofInt 64 v.y)
    (hvz : vz = BitVec.ofInt 64 v.z)
    (hidx : idx.signExtend 64 * 32#64 = BitVec.ofNat 64 (32 * vs.length))
    (hm : (VkFilletVertArrayAt vPtr vs ⋆
           VkFilletVertSlots (vPtr + BitVec.ofNat 64 (32 * vs.length)) (rem + 1) ⋆ R) m)
    (hk : ∀ m',
      (VkFilletVertArrayAt vPtr (vs ++ [v]) ⋆
       VkFilletVertSlots (vPtr + BitVec.ofNat 64 (32 * (vs ++ [v]).length)) rem ⋆ R) m' →
      wp Γ Q X k m') :
    wp Γ Q X
      (.let_ { sig := [i32], code := .sext 32 64, args := (Arg.imm idx, ()) } fun p0 =>
       .let_ { sig := [i64, i64], code := .mul i64,
               args := (Arg.var p0.1, Arg.imm 32#64, ()) } fun p1 =>
       .let_ { sig := [i64, i64], code := .add i64,
               args := (Arg.var vPtr, Arg.var p1.1, ()) } fun p2 =>
       .store (t := i64) (Arg.var vx) (Arg.var p2.1)
      (.let_ { sig := [i32], code := .sext 32 64, args := (Arg.imm idx, ()) } fun p3 =>
       .let_ { sig := [i64, i64], code := .mul i64,
               args := (Arg.var p3.1, Arg.imm 32#64, ()) } fun p4 =>
       .let_ { sig := [i64, i64], code := .add i64,
               args := (Arg.var vPtr, Arg.var p4.1, ()) } fun p5 =>
       .let_ { sig := [i64, i64], code := .add i64,
               args := (Arg.var p5.1, Arg.imm 8#64, ()) } fun p6 =>
       .store (t := i64) (Arg.var vy) (Arg.var p6.1)
      (.let_ { sig := [i32], code := .sext 32 64, args := (Arg.imm idx, ()) } fun p7 =>
       .let_ { sig := [i64, i64], code := .mul i64,
               args := (Arg.var p7.1, Arg.imm 32#64, ()) } fun p8 =>
       .let_ { sig := [i64, i64], code := .add i64,
               args := (Arg.var vPtr, Arg.var p8.1, ()) } fun p9 =>
       .let_ { sig := [i64, i64], code := .add i64,
               args := (Arg.var p9.1, Arg.imm 16#64, ()) } fun p10 =>
       .store (t := i64) (Arg.var vz) (Arg.var p10.1)
      (.let_ { sig := [i32], code := .sext 32 64, args := (Arg.imm idx, ()) } fun p11 =>
       .let_ { sig := [i64, i64], code := .mul i64,
               args := (Arg.var p11.1, Arg.imm 32#64, ()) } fun p12 =>
       .let_ { sig := [i64, i64], code := .add i64,
               args := (Arg.var vPtr, Arg.var p12.1, ()) } fun p13 =>
       .let_ { sig := [i64, i64], code := .add i64,
               args := (Arg.var p13.1, Arg.imm 24#64, ()) } fun p14 =>
       .store (t := i64) (Arg.imm 0#64) (Arg.var p14.1) k)))) m := by
  have hpadR : v.pad < 2 ^ 64 := by rw [hpad]; decide
  obtain ⟨st, hm'⟩ := vkFillet_vertSlots_append_one (Nat.succ_pos rem) v hxR hyR hzR hpadR hm
  simp only [vkFilletStoreSeqOk, vkFilletStoreSeq, BitVec.add_zero] at st hm'
  obtain ⟨s0, s1, s2, s3, _⟩ := st
  have hp0 : BitVec.ofNat 64 v.pad = 0#64 := by rw [hpad]
  have ha0 : vPtr + idx.signExtend 64 * 32#64 = vPtr + BitVec.ofNat 64 (32 * vs.length) := by
    rw [hidx]
  have ha1 : vPtr + idx.signExtend 64 * 32#64 + 8#64 =
      vPtr + BitVec.ofNat 64 (32 * vs.length) + BitVec.ofNat 64 (0 + 8) := by
    rw [hidx]
  have ha2 : vPtr + idx.signExtend 64 * 32#64 + 16#64 =
      vPtr + BitVec.ofNat 64 (32 * vs.length) + BitVec.ofNat 64 (0 + 8 + 8) := by
    rw [hidx]
  have ha3 : vPtr + idx.signExtend 64 * 32#64 + 24#64 =
      vPtr + BitVec.ofNat 64 (32 * vs.length) + BitVec.ofNat 64 (0 + 8 + 8 + 8) := by
    rw [hidx]
  flet_rw; apply wp_store64_var hvx ha0 s0
  flet_rw; apply wp_store64_var hvy ha1 s1
  flet_rw; apply wp_store64_var hvz ha2 s2
  flet_rw; apply wp_store64_imm hp0.symm ha3 s3
  simp only [List.length_append, List.length_singleton] at hk
  exact hk _ hm'

private theorem wp_emit_fbox1_vert_xsub {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {m : Mem 64} {vPtr vxA vxB vy vz : BitVec 64} {idx : BitVec 32}
    {vs : List VkFilletVertModel} {rem : Nat} {R : Mem 64 → Prop}
    {k : Expr Val Cont rs}
    (v : VkFilletVertModel)
    (hxR : vkFilletInI64Range v.x) (hyR : vkFilletInI64Range v.y)
    (hzR : vkFilletInI64Range v.z) (hpad : v.pad = 0)
    (hvx : vxA - vxB = BitVec.ofInt 64 v.x) (hvy : vy = BitVec.ofInt 64 v.y)
    (hvz : vz = BitVec.ofInt 64 v.z)
    (hidx : idx.signExtend 64 * 32#64 = BitVec.ofNat 64 (32 * vs.length))
    (hm : (VkFilletVertArrayAt vPtr vs ⋆
           VkFilletVertSlots (vPtr + BitVec.ofNat 64 (32 * vs.length)) (rem + 1) ⋆ R) m)
    (hk : ∀ m',
      (VkFilletVertArrayAt vPtr (vs ++ [v]) ⋆
       VkFilletVertSlots (vPtr + BitVec.ofNat 64 (32 * (vs ++ [v]).length)) rem ⋆ R) m' →
      wp Γ Q X k m') :
    wp Γ Q X
      (.let_ { sig := [i32], code := .sext 32 64, args := (Arg.imm idx, ()) } fun p0 =>
       .let_ { sig := [i64, i64], code := .mul i64,
               args := (Arg.var p0.1, Arg.imm 32#64, ()) } fun p1 =>
       .let_ { sig := [i64, i64], code := .add i64,
               args := (Arg.var vPtr, Arg.var p1.1, ()) } fun p2 =>
       .let_ { sig := [i64, i64], code := .sub i64,
               args := (Arg.var vxA, Arg.var vxB, ()) } fun px =>
       .store (t := i64) (Arg.var px.1) (Arg.var p2.1)
      (.let_ { sig := [i32], code := .sext 32 64, args := (Arg.imm idx, ()) } fun p3 =>
       .let_ { sig := [i64, i64], code := .mul i64,
               args := (Arg.var p3.1, Arg.imm 32#64, ()) } fun p4 =>
       .let_ { sig := [i64, i64], code := .add i64,
               args := (Arg.var vPtr, Arg.var p4.1, ()) } fun p5 =>
       .let_ { sig := [i64, i64], code := .add i64,
               args := (Arg.var p5.1, Arg.imm 8#64, ()) } fun p6 =>
       .store (t := i64) (Arg.var vy) (Arg.var p6.1)
      (.let_ { sig := [i32], code := .sext 32 64, args := (Arg.imm idx, ()) } fun p7 =>
       .let_ { sig := [i64, i64], code := .mul i64,
               args := (Arg.var p7.1, Arg.imm 32#64, ()) } fun p8 =>
       .let_ { sig := [i64, i64], code := .add i64,
               args := (Arg.var vPtr, Arg.var p8.1, ()) } fun p9 =>
       .let_ { sig := [i64, i64], code := .add i64,
               args := (Arg.var p9.1, Arg.imm 16#64, ()) } fun p10 =>
       .store (t := i64) (Arg.var vz) (Arg.var p10.1)
      (.let_ { sig := [i32], code := .sext 32 64, args := (Arg.imm idx, ()) } fun p11 =>
       .let_ { sig := [i64, i64], code := .mul i64,
               args := (Arg.var p11.1, Arg.imm 32#64, ()) } fun p12 =>
       .let_ { sig := [i64, i64], code := .add i64,
               args := (Arg.var vPtr, Arg.var p12.1, ()) } fun p13 =>
       .let_ { sig := [i64, i64], code := .add i64,
               args := (Arg.var p13.1, Arg.imm 24#64, ()) } fun p14 =>
       .store (t := i64) (Arg.imm 0#64) (Arg.var p14.1) k)))) m := by
  have hpadR : v.pad < 2 ^ 64 := by rw [hpad]; decide
  obtain ⟨st, hm'⟩ := vkFillet_vertSlots_append_one (Nat.succ_pos rem) v hxR hyR hzR hpadR hm
  simp only [vkFilletStoreSeqOk, vkFilletStoreSeq, BitVec.add_zero] at st hm'
  obtain ⟨s0, s1, s2, s3, _⟩ := st
  have hp0 : BitVec.ofNat 64 v.pad = 0#64 := by rw [hpad]
  have ha0 : vPtr + idx.signExtend 64 * 32#64 = vPtr + BitVec.ofNat 64 (32 * vs.length) := by
    rw [hidx]
  have ha1 : vPtr + idx.signExtend 64 * 32#64 + 8#64 =
      vPtr + BitVec.ofNat 64 (32 * vs.length) + BitVec.ofNat 64 (0 + 8) := by
    rw [hidx]
  have ha2 : vPtr + idx.signExtend 64 * 32#64 + 16#64 =
      vPtr + BitVec.ofNat 64 (32 * vs.length) + BitVec.ofNat 64 (0 + 8 + 8) := by
    rw [hidx]
  have ha3 : vPtr + idx.signExtend 64 * 32#64 + 24#64 =
      vPtr + BitVec.ofNat 64 (32 * vs.length) + BitVec.ofNat 64 (0 + 8 + 8 + 8) := by
    rw [hidx]
  flet_rw; apply wp_store64_var hvx ha0 s0
  flet_rw; apply wp_store64_var hvy ha1 s1
  flet_rw; apply wp_store64_var hvz ha2 s2
  flet_rw; apply wp_store64_imm hp0.symm ha3 s3
  simp only [List.length_append, List.length_singleton] at hk
  exact hk _ hm'

private theorem wp_emit_fbox1_vert_zsub {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {m : Mem 64} {vPtr vx vy vzA vzB : BitVec 64} {idx : BitVec 32}
    {vs : List VkFilletVertModel} {rem : Nat} {R : Mem 64 → Prop}
    {k : Expr Val Cont rs}
    (v : VkFilletVertModel)
    (hxR : vkFilletInI64Range v.x) (hyR : vkFilletInI64Range v.y)
    (hzR : vkFilletInI64Range v.z) (hpad : v.pad = 0)
    (hvx : vx = BitVec.ofInt 64 v.x) (hvy : vy = BitVec.ofInt 64 v.y)
    (hvz : vzA - vzB = BitVec.ofInt 64 v.z)
    (hidx : idx.signExtend 64 * 32#64 = BitVec.ofNat 64 (32 * vs.length))
    (hm : (VkFilletVertArrayAt vPtr vs ⋆
           VkFilletVertSlots (vPtr + BitVec.ofNat 64 (32 * vs.length)) (rem + 1) ⋆ R) m)
    (hk : ∀ m',
      (VkFilletVertArrayAt vPtr (vs ++ [v]) ⋆
       VkFilletVertSlots (vPtr + BitVec.ofNat 64 (32 * (vs ++ [v]).length)) rem ⋆ R) m' →
      wp Γ Q X k m') :
    wp Γ Q X
      (.let_ { sig := [i32], code := .sext 32 64, args := (Arg.imm idx, ()) } fun p0 =>
       .let_ { sig := [i64, i64], code := .mul i64,
               args := (Arg.var p0.1, Arg.imm 32#64, ()) } fun p1 =>
       .let_ { sig := [i64, i64], code := .add i64,
               args := (Arg.var vPtr, Arg.var p1.1, ()) } fun p2 =>
       .store (t := i64) (Arg.var vx) (Arg.var p2.1)
      (.let_ { sig := [i32], code := .sext 32 64, args := (Arg.imm idx, ()) } fun p3 =>
       .let_ { sig := [i64, i64], code := .mul i64,
               args := (Arg.var p3.1, Arg.imm 32#64, ()) } fun p4 =>
       .let_ { sig := [i64, i64], code := .add i64,
               args := (Arg.var vPtr, Arg.var p4.1, ()) } fun p5 =>
       .let_ { sig := [i64, i64], code := .add i64,
               args := (Arg.var p5.1, Arg.imm 8#64, ()) } fun p6 =>
       .store (t := i64) (Arg.var vy) (Arg.var p6.1)
      (.let_ { sig := [i32], code := .sext 32 64, args := (Arg.imm idx, ()) } fun p7 =>
       .let_ { sig := [i64, i64], code := .mul i64,
               args := (Arg.var p7.1, Arg.imm 32#64, ()) } fun p8 =>
       .let_ { sig := [i64, i64], code := .add i64,
               args := (Arg.var vPtr, Arg.var p8.1, ()) } fun p9 =>
       .let_ { sig := [i64, i64], code := .sub i64,
               args := (Arg.var vzA, Arg.var vzB, ()) } fun pz =>
       .let_ { sig := [i64, i64], code := .add i64,
               args := (Arg.var p9.1, Arg.imm 16#64, ()) } fun p10 =>
       .store (t := i64) (Arg.var pz.1) (Arg.var p10.1)
      (.let_ { sig := [i32], code := .sext 32 64, args := (Arg.imm idx, ()) } fun p11 =>
       .let_ { sig := [i64, i64], code := .mul i64,
               args := (Arg.var p11.1, Arg.imm 32#64, ()) } fun p12 =>
       .let_ { sig := [i64, i64], code := .add i64,
               args := (Arg.var vPtr, Arg.var p12.1, ()) } fun p13 =>
       .let_ { sig := [i64, i64], code := .add i64,
               args := (Arg.var p13.1, Arg.imm 24#64, ()) } fun p14 =>
       .store (t := i64) (Arg.imm 0#64) (Arg.var p14.1) k)))) m := by
  have hpadR : v.pad < 2 ^ 64 := by rw [hpad]; decide
  obtain ⟨st, hm'⟩ := vkFillet_vertSlots_append_one (Nat.succ_pos rem) v hxR hyR hzR hpadR hm
  simp only [vkFilletStoreSeqOk, vkFilletStoreSeq, BitVec.add_zero] at st hm'
  obtain ⟨s0, s1, s2, s3, _⟩ := st
  have hp0 : BitVec.ofNat 64 v.pad = 0#64 := by rw [hpad]
  have ha0 : vPtr + idx.signExtend 64 * 32#64 = vPtr + BitVec.ofNat 64 (32 * vs.length) := by
    rw [hidx]
  have ha1 : vPtr + idx.signExtend 64 * 32#64 + 8#64 =
      vPtr + BitVec.ofNat 64 (32 * vs.length) + BitVec.ofNat 64 (0 + 8) := by
    rw [hidx]
  have ha2 : vPtr + idx.signExtend 64 * 32#64 + 16#64 =
      vPtr + BitVec.ofNat 64 (32 * vs.length) + BitVec.ofNat 64 (0 + 8 + 8) := by
    rw [hidx]
  have ha3 : vPtr + idx.signExtend 64 * 32#64 + 24#64 =
      vPtr + BitVec.ofNat 64 (32 * vs.length) + BitVec.ofNat 64 (0 + 8 + 8 + 8) := by
    rw [hidx]
  flet_rw; apply wp_store64_var hvx ha0 s0
  flet_rw; apply wp_store64_var hvy ha1 s1
  flet_rw; apply wp_store64_var hvz ha2 s2
  flet_rw; apply wp_store64_imm hp0.symm ha3 s3
  simp only [List.length_append, List.length_singleton] at hk
  exact hk _ hm'

public theorem vkFillet_emit_fbox1_geom_wp (Γ : Env)
    (hWritePl : Γ.Has "brep_vkfillet_write_plane" vkFilletWritePlaneSpec) :
    ∀ xs m Q X, vkFilletEmitFbox1GeomSpec xs m Q X →
      Func.wp Γ brep_vkfillet_emit_fbox1_geom.body xs m Q X := by
  dsimp only [brep_vkfillet_emit_fbox1_geom]
  rintro ⟨boxPtr, vPtr, sPtr, ⟨⟩⟩ m Q X ⟨b, R, hbV, hm0, hRro, hQ⟩
  rcases vkFillet_boxRoAt_frame
      (fperm% hm0 : ((VkFilletVertSlots vPtr 10 ⋆ VkFilletSurfSlots sPtr 7) ⋆ R) m) hRro with
    ⟨hx0R, hx1R, hy0R, hy1R, hz0R, hz1R, hrR, _, lx0, lx1, ly0, ly1, lz0, lz1, lr, _⟩
  have hAr := fbox_arith_in_i64 hbV
  have hK1 : (1 : Nat) < 2 ^ 64 := by decide
  have hK2 : (2 : Nat) < 2 ^ 64 := by decide
  have h0R : vkFilletInI64Range 0 := ⟨by decide, by decide⟩
  have h1R : vkFilletInI64Range 1 := ⟨by decide, by decide⟩
  have hV0 : (VkFilletVertArrayAt vPtr [] ⋆
      VkFilletVertSlots (vPtr + BitVec.ofNat 64 (32 * 0)) 10 ⋆
      (VkFilletSurfSlots sPtr 7 ⋆ R)) m := by
    simp only [VkFilletVertArrayAt, Nat.mul_zero, BitVec.add_zero]; fperm hm0
  clear hm0
  have hSubX : BitVec.ofInt 64 b.x1 - BitVec.ofInt 64 b.r = BitVec.ofInt 64 (b.x1 - b.r) :=
    vkFillet_bv64_ofInt_sub _ _
  have hSubZ : BitVec.ofInt 64 b.z1 - BitVec.ofInt 64 b.r = BitVec.ofInt 64 (b.z1 - b.r) :=
    vkFillet_bv64_ofInt_sub _ _
  unfold Func.wp brep_vkfillet_emit_fbox1_geom_body
  flet_rw; dsimp only [Arg.val]; apply vkFillet_wp_load64 lx0; clear lx0
  flet_rw; dsimp only [Arg.val]; apply vkFillet_wp_load64 lx1; clear lx1
  flet_rw; dsimp only [Arg.val]; apply vkFillet_wp_load64 ly0; clear ly0
  flet_rw; dsimp only [Arg.val]; apply vkFillet_wp_load64 ly1; clear ly1
  flet_rw; dsimp only [Arg.val]; apply vkFillet_wp_load64 lz0; clear lz0
  flet_rw; dsimp only [Arg.val]; apply vkFillet_wp_load64 lz1; clear lz1
  flet_rw; dsimp only [Arg.val]; apply vkFillet_wp_load64 lr; clear lr
  apply wp_emit_fbox1_vert ⟨b.x0, b.y0, b.z0, 0⟩
    hx0R hy0R hz0R rfl rfl rfl rfl (by simp) hV0
  intro _ m1; clear hV0
  apply wp_emit_fbox1_vert ⟨b.x1, b.y0, b.z0, 0⟩
    hx1R hy0R hz0R rfl rfl rfl rfl (by simp) m1
  intro _ m2; clear m1
  apply wp_emit_fbox1_vert ⟨b.x1, b.y1, b.z0, 0⟩
    hx1R hy1R hz0R rfl rfl rfl rfl (by simp) m2
  intro _ m3; clear m2
  apply wp_emit_fbox1_vert ⟨b.x0, b.y1, b.z0, 0⟩
    hx0R hy1R hz0R rfl rfl rfl rfl (by simp) m3
  intro _ m4; clear m3
  apply wp_emit_fbox1_vert ⟨b.x0, b.y0, b.z1, 0⟩
    hx0R hy0R hz1R rfl rfl rfl rfl (by simp) m4
  intro _ m5; clear m4
  apply wp_emit_fbox1_vert ⟨b.x0, b.y1, b.z1, 0⟩
    hx0R hy1R hz1R rfl rfl rfl rfl (by simp) m5
  intro _ m6; clear m5
  apply wp_emit_fbox1_vert_xsub ⟨b.x1 - b.r, b.y0, b.z1, 0⟩
    hAr.2.1 hy0R hz1R rfl hSubX rfl rfl (by simp) m6
  intro _ m7; clear m6
  apply wp_emit_fbox1_vert_xsub ⟨b.x1 - b.r, b.y1, b.z1, 0⟩
    hAr.2.1 hy1R hz1R rfl hSubX rfl rfl (by simp) m7
  intro _ m8; clear m7
  apply wp_emit_fbox1_vert_zsub ⟨b.x1, b.y0, b.z1 - b.r, 0⟩
    hx1R hy0R hAr.2.2.2.2 rfl rfl rfl hSubZ (by simp) m8
  intro _ m9; clear m8
  apply wp_emit_fbox1_vert_zsub ⟨b.x1, b.y1, b.z1 - b.r, 0⟩
    hx1R hy1R hAr.2.2.2.2 rfl rfl rfl hSubZ (by simp) m9
  intro m10v m10; clear m9
  have hS0 : (VkFilletSurfArrayAt sPtr [] ⋆
      VkFilletSurfSlots (sPtr + BitVec.ofNat 64 (128 * 0)) 7 ⋆
      (VkFilletVertArrayAt vPtr (vkFilletFbox1Verts b) ⋆ R)) m10v := by
    simp only [List.nil_append, List.cons_append,
      VkFilletVertSlots, VkFilletSurfArrayAt, Nat.mul_zero, BitVec.add_zero] at m10 ⊢
    unfold vkFilletFbox1Verts; fperm m10
  clear m10
  flet_rw
  apply vkFillet_call_write_plane_append hWritePl hS0 rfl (by decide) (by simp)
    b.x0 b.y0 b.z0 hx0R hy0R hz0R rfl rfl rfl (by decide)
  intro _ p1; clear hS0
  flet_rw
  apply vkFillet_call_write_plane_append hWritePl p1 rfl (by decide) (by simp)
    b.x0 b.y0 b.z1 hx0R hy0R hz1R rfl rfl rfl (by decide)
  intro _ p2; clear p1
  flet_rw
  apply vkFillet_call_write_plane_append hWritePl p2 rfl (by decide) (by simp)
    b.x0 b.y0 b.z0 hx0R hy0R hz0R rfl rfl rfl (by decide)
  intro _ p3; clear p2
  flet_rw
  apply vkFillet_call_write_plane_append hWritePl p3 rfl (by decide) (by simp)
    b.x0 b.y1 b.z0 hx0R hy1R hz0R rfl rfl rfl (by decide)
  intro _ p4; clear p3
  flet_rw
  apply vkFillet_call_write_plane_append hWritePl p4 rfl (by decide) (by simp)
    b.x0 b.y0 b.z0 hx0R hy0R hz0R rfl rfl rfl (by decide)
  intro _ p5; clear p4
  flet_rw
  apply vkFillet_call_write_plane_append hWritePl p5 rfl (by decide) (by simp)
    b.x1 b.y0 b.z0 hx1R hy0R hz0R rfl rfl rfl (by decide)
  intro m6 p6; clear p5
  have p6' : (VkFilletSurfArrayAt sPtr
      [vkFilletPlaneSurfOfDir b.x0 b.y0 b.z0 0, vkFilletPlaneSurfOfDir b.x0 b.y0 b.z1 1,
       vkFilletPlaneSurfOfDir b.x0 b.y0 b.z0 2, vkFilletPlaneSurfOfDir b.x0 b.y1 b.z0 3,
       vkFilletPlaneSurfOfDir b.x0 b.y0 b.z0 4, vkFilletPlaneSurfOfDir b.x1 b.y0 b.z0 5] ⋆
      VkFilletSurfSlots (sPtr + BitVec.ofNat 64 (128 * 6)) 1 ⋆
      (VkFilletVertArrayAt vPtr (vkFilletFbox1Verts b) ⋆ R)) m6 := by
    have h6 : (0 + 1 + 1 + 1 + 1 + 1 + 1 : Nat) = 6 := rfl
    have h1 : (7 - 1 - 1 - 1 - 1 - 1 - 1 : Nat) = 1 := rfl
    have hd0 : ((Arg.imm (t := i64) 0).val : BitVec 64).toNat = 0 := rfl
    have hd1 : ((Arg.imm (t := i64) 1).val : BitVec 64).toNat = 1 := rfl
    have hd2 : ((Arg.imm (t := i64) 2).val : BitVec 64).toNat = 2 := rfl
    have hd3 : ((Arg.imm (t := i64) 3).val : BitVec 64).toNat = 3 := rfl
    have hd4 : ((Arg.imm (t := i64) 4).val : BitVec 64).toNat = 4 := rfl
    have hd5 : ((Arg.imm (t := i64) 5).val : BitVec 64).toNat = 5 := rfl
    simpa only [List.nil_append, List.cons_append, List.length_cons, List.length_nil,
      h6, h1, hd0, hd1, hd2, hd3, hd4, hd5] using p6
  clear p6
  obtain ⟨stCyl, m7⟩ := vkFillet_surfSlots_append_one (by decide : 0 < 1)
    ⟨2, 1, b.x1 - b.r, b.y0, b.z1 - b.r, 0, 1, 0, 0, 0, 1, b.r, 0, b.y0, b.y1, 1⟩
    hK2 h1R hAr.2.1 hy0R hAr.2.2.2.2 h0R h1R h0R h0R h0R h1R hrR h0R hy0R hy1R hK1 p6'
  simp only [vkFilletStoreSeqOk, List.length_cons, List.length_nil, BitVec.add_zero] at stCyl
  simp only [vkFilletStoreSeq, List.cons_append, List.nil_append, List.length_cons,
    List.length_nil, Nat.sub_self, BitVec.add_zero, VkFilletSurfSlots] at m7
  clear p6'
  have hs6 : sPtr + BitVec.signExtend 64 (6 : BitVec 32) * (128 : BitVec 64) =
      sPtr + BitVec.ofNat 64 (128 * (0 + 1 + 1 + 1 + 1 + 1 + 1)) := by
    rw [bv64_sext6_128]
  obtain ⟨u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, _⟩ := stCyl
  flet_rw; dsimp only [Arg.val]; rw [hs6]
  apply wp_store64_imm rfl rfl u0
  flet_rw; dsimp only [Arg.val]; apply wp_store64_imm rfl rfl u1
  flet_rw; dsimp only [Arg.val]; apply wp_store64_var hSubX rfl u2
  flet_rw; dsimp only [Arg.val]; apply wp_store64_var rfl rfl u3
  flet_rw; dsimp only [Arg.val]; apply wp_store64_var hSubZ rfl u4
  flet_rw; dsimp only [Arg.val]; apply wp_store64_imm rfl rfl u5
  flet_rw; dsimp only [Arg.val]; apply wp_store64_imm rfl rfl u6
  flet_rw; dsimp only [Arg.val]; apply wp_store64_imm rfl rfl u7
  flet_rw; dsimp only [Arg.val]; apply wp_store64_imm rfl rfl u8
  flet_rw; dsimp only [Arg.val]; apply wp_store64_imm rfl rfl u9
  flet_rw; dsimp only [Arg.val]; apply wp_store64_imm rfl rfl u10
  flet_rw; dsimp only [Arg.val]; apply wp_store64_var rfl rfl u11
  flet_rw; dsimp only [Arg.val]; apply wp_store64_imm rfl rfl u12
  flet_rw; dsimp only [Arg.val]; apply wp_store64_var rfl rfl u13
  flet_rw; dsimp only [Arg.val]; apply wp_store64_var rfl rfl u14
  flet_rw; dsimp only [Arg.val]; apply wp_store64_imm rfl rfl u15
  have hRet : ∀ m',
      (VkFilletSurfArrayAt sPtr
        [vkFilletPlaneSurfOfDir b.x0 b.y0 b.z0 0, vkFilletPlaneSurfOfDir b.x0 b.y0 b.z1 1,
         vkFilletPlaneSurfOfDir b.x0 b.y0 b.z0 2, vkFilletPlaneSurfOfDir b.x0 b.y1 b.z0 3,
         vkFilletPlaneSurfOfDir b.x0 b.y0 b.z0 4, vkFilletPlaneSurfOfDir b.x1 b.y0 b.z0 5,
         ⟨2, 1, b.x1 - b.r, b.y0, b.z1 - b.r, 0, 1, 0, 0, 0, 1, b.r, 0, b.y0, b.y1, 1⟩] ⋆
       emp ⋆ (VkFilletVertArrayAt vPtr (vkFilletFbox1Verts b) ⋆ R)) m' →
      (VkFilletVertArrayAt vPtr (vkFilletFbox1Verts b) ⋆
       VkFilletSurfArrayAt sPtr (vkFilletFbox1Surfs b) ⋆ R) m' := fun _ h => by
    unfold vkFilletFbox1Surfs; fperm h
  exact hQ _ (hRet _ m7)

/-! ## 3. Function 16b: `vkFillet_emit_fbox1_topo_wp` -/

private theorem fbox1Hes_len : vkFilletFbox1Hes.length = 30 := by decide +kernel

local macro "fstep_fbox1_he " hW:ident hm:ident : tactic =>
  `(tactic| (
    have hTmp := $hm; clear $hm
    apply vkFillet_call_write_he_take $hW hTmp rfl rfl (by rw [fbox1Hes_len]; decide)
      (by decide +kernel)
    clear hTmp; intro _ $hm))

local macro "fstep_fbox1_he6 " hW:ident hm:ident : tactic =>
  `(tactic| (
    fstep_fbox1_he $hW $hm; fstep_fbox1_he $hW $hm; fstep_fbox1_he $hW $hm
    fstep_fbox1_he $hW $hm; fstep_fbox1_he $hW $hm; fstep_fbox1_he $hW $hm))

public theorem vkFillet_emit_fbox1_topo_wp (Γ : Env)
    (hWriteHe : Γ.Has "brep_vkfillet_write_he" vkFilletWriteHeSpec) :
    ∀ xs m Q X, vkFilletEmitFbox1TopoSpec xs m Q X →
      Func.wp Γ brep_vkfillet_emit_fbox1_topo.body xs m Q X := by
  dsimp only [brep_vkfillet_emit_fbox1_topo]
  rintro ⟨fPtr, hPtr, ⟨⟩⟩ m Q X ⟨R, hm0, hQ⟩
  have hF0 : (VkFilletFaceArrayAt fPtr [] ⋆
      VkFilletFaceSlots (fPtr + BitVec.ofNat 64 (32 * 0)) 7 ⋆
      (VkFilletHeSlots hPtr 30 ⋆ R)) m := by
    simp only [VkFilletFaceArrayAt, Nat.mul_zero, BitVec.add_zero]; fperm hm0
  clear hm0
  obtain ⟨st0, m1⟩ := vkFillet_faceSlots_append_one (by decide : 0 < 7)
    ⟨0, 0, 4, 0⟩ (by decide) (by decide) (by decide) (by decide) hF0
  obtain ⟨st1, m2⟩ := vkFillet_faceSlots_append_one (by decide : 0 < 6)
    ⟨1, 4, 4, 0⟩ (by decide) (by decide) (by decide) (by decide) m1
  obtain ⟨st2, m3⟩ := vkFillet_faceSlots_append_one (by decide : 0 < 5)
    ⟨2, 8, 5, 0⟩ (by decide) (by decide) (by decide) (by decide) m2
  obtain ⟨st3, m4⟩ := vkFillet_faceSlots_append_one (by decide : 0 < 4)
    ⟨3, 13, 5, 0⟩ (by decide) (by decide) (by decide) (by decide) m3
  obtain ⟨st4, m5⟩ := vkFillet_faceSlots_append_one (by decide : 0 < 3)
    ⟨4, 18, 4, 0⟩ (by decide) (by decide) (by decide) (by decide) m4
  obtain ⟨st5, m6⟩ := vkFillet_faceSlots_append_one (by decide : 0 < 2)
    ⟨5, 22, 4, 0⟩ (by decide) (by decide) (by decide) (by decide) m5
  obtain ⟨st6, m7⟩ := vkFillet_faceSlots_append_one (by decide : 0 < 1)
    ⟨6, 26, 4, 1⟩ (by decide) (by decide) (by decide) (by decide) m6
  simp only [vkFilletStoreSeqOk, vkFilletStoreSeq, BitVec.add_zero] at st0 st1 st2 st3
  simp only [vkFilletStoreSeqOk, vkFilletStoreSeq, BitVec.add_zero] at st4 st5 st6
  simp only [vkFilletStoreSeq, BitVec.add_zero] at m7
  clear hF0 m1 m2 m3 m4 m5 m6
  have hHe : (VkFilletHeArrayAt (hPtr + BitVec.ofNat 64 (64 * 0)) (vkFilletFbox1Hes.take 0) ⋆
      VkFilletHeSlots (hPtr + BitVec.ofNat 64 (64 * (0 + 0))) 30 ⋆
      (VkFilletFaceArrayAt fPtr vkFilletFbox1Faces ⋆ R)) _ :=
    (show ∀ m',
        (VkFilletFaceArrayAt fPtr vkFilletFbox1Faces ⋆
         VkFilletFaceSlots (fPtr + BitVec.ofNat 64 (32 * 7)) 0 ⋆
         (VkFilletHeSlots hPtr 30 ⋆ R)) m' →
        (VkFilletHeArrayAt (hPtr + BitVec.ofNat 64 (64 * 0)) (vkFilletFbox1Hes.take 0) ⋆
         VkFilletHeSlots (hPtr + BitVec.ofNat 64 (64 * (0 + 0))) 30 ⋆
         (VkFilletFaceArrayAt fPtr vkFilletFbox1Faces ⋆ R)) m' from fun _ h => by
      simp only [VkFilletFaceSlots, List.take_zero, VkFilletHeArrayAt, Nat.add_zero,
        Nat.mul_zero, BitVec.add_zero] at h ⊢
      fperm h) _ m7
  clear m7
  unfold Func.wp brep_vkfillet_emit_fbox1_topo_body
  fstore4_const st0; fstore4_const st1; fstore4_const st2; fstore4_const st3
  fstore4_const st4; fstore4_const st5; fstore4_const st6
  fstep_fbox1_he6 hWriteHe hHe; fstep_fbox1_he6 hWriteHe hHe; fstep_fbox1_he6 hWriteHe hHe
  fstep_fbox1_he6 hWriteHe hHe; fstep_fbox1_he6 hWriteHe hHe
  have hTake30 : vkFilletFbox1Hes.take 30 = vkFilletFbox1Hes := by decide +kernel
  simp only [Nat.mul_zero, BitVec.add_zero, VkFilletHeSlots, hTake30] at hHe
  sym => fsteps_nogrp; ftactic =>
  fperm hHe

/-! ## 4. Function 17a: `vkFillet_emit_fbox4_verts_wp` -/

public theorem vkFillet_emit_fbox4_verts_wp (Γ : Env) :
    ∀ xs m Q X, vkFilletEmitFbox4VertsSpec xs m Q X →
      Func.wp Γ brep_vkfillet_emit_fbox4_verts.body xs m Q X := by
  dsimp only [brep_vkfillet_emit_fbox4_verts]
  rintro ⟨boxPtr, vPtr, ⟨⟩⟩ m Q X ⟨b, R, hbV, hm0, hRro, hQ⟩
  rcases vkFillet_boxRoAt_frame hm0 hRro with
    ⟨hx0R, hx1R, hy0R, hy1R, hz0R, hz1R, hrR, _, lx0, lx1, ly0, ly1, lz0, lz1, lr, _⟩
  have hAr := fbox_arith_in_i64 hbV
  have h0Bv : (0 : BitVec 64).toNat = 0 := rfl
  have h4Bv : (4 : BitVec 64).toNat = 4 := rfl
  have hK0 : (0 : Nat) < 2 ^ 64 := by decide
  let ax0 := b.x0 + b.r; let ax1 := b.x1 - b.r
  let ay0 := b.y0 + b.r; let ay1 := b.y1 - b.r
  let az1 := b.z1 - b.r
  let ringFn (z : Int) (q : Nat) : List VkFilletVertModel :=
    let ix : Int := (q % 2 : Nat); let iy : Int := (q / 2 : Nat)
    [ ⟨b.x0 + ix * (b.x1 - b.x0), ay0 + iy * (ay1 - ay0), z, 0⟩
    , ⟨ax0 + ix * (ax1 - ax0), b.y0 + iy * (b.y1 - b.y0), z, 0⟩ ]
  let topFn (q : Nat) : VkFilletVertModel :=
    let ix : Int := (q % 2 : Nat); let iy : Int := (q / 2 : Nat)
    ⟨ax0 + ix * (ax1 - ax0), ay0 + iy * (ay1 - ay0), b.z1, 0⟩
  have hAx0 : BitVec.ofInt 64 b.x0 + BitVec.ofInt 64 b.r = BitVec.ofInt 64 ax0 :=
    vkFillet_bv64_ofInt_add _ _
  have hAx1 : BitVec.ofInt 64 b.x1 - BitVec.ofInt 64 b.r = BitVec.ofInt 64 ax1 :=
    vkFillet_bv64_ofInt_sub _ _
  have hAy0 : BitVec.ofInt 64 b.y0 + BitVec.ofInt 64 b.r = BitVec.ofInt 64 ay0 :=
    vkFillet_bv64_ofInt_add _ _
  have hAy1 : BitVec.ofInt 64 b.y1 - BitVec.ofInt 64 b.r = BitVec.ofInt 64 ay1 :=
    vkFillet_bv64_ofInt_sub _ _
  have hAz1 : BitVec.ofInt 64 b.z1 - BitVec.ofInt 64 b.r = BitVec.ofInt 64 az1 :=
    vkFillet_bv64_ofInt_sub _ _
  unfold Func.wp brep_vkfillet_emit_fbox4_verts_body
  sym =>
  fsteps_nogrp; ftactic => (apply vkFillet_wp_load64 lx0; clear lx0)
  fsteps_nogrp; ftactic => (apply vkFillet_wp_load64 lx1; clear lx1)
  fsteps_nogrp; ftactic => (apply vkFillet_wp_load64 ly0; clear ly0)
  fsteps_nogrp; ftactic => (apply vkFillet_wp_load64 ly1; clear ly1)
  fsteps_nogrp; ftactic => (apply vkFillet_wp_load64 lz0; clear lz0)
  fsteps_nogrp; ftactic => (apply vkFillet_wp_load64 lz1; clear lz1)
  fsteps_nogrp; ftactic => (apply vkFillet_wp_load64 lr; clear lr)
  fsteps_nogrp; ftactic =>
  -- Loop 1: bottom ring (q0 = 0..3, verts 0..7)
  floop_inv
    (inv := fun (q0, ()) ml =>
      q0.toNat ≤ 4 ∧
      (VkFilletVertArrayAt vPtr ((List.range q0.toNat).flatMap (ringFn b.z0)) ⋆
       VkFilletVertSlots (vPtr + BitVec.ofNat 64 (32 * (2 * q0.toNat))) (20 - 2 * q0.toNat) ⋆
       R) ml)
    (μ := fun (q0, ()) => 4 - q0.toNat)
  · fjump; refine ⟨Nat.zero_le _, ?_⟩
    rw [h0Bv]
    simp only [List.range_zero, List.flatMap_nil, VkFilletVertArrayAt, Nat.mul_zero,
      BitVec.add_zero, Nat.sub_zero]; fperm hm0
  rename_i ml ih0 hq0Le hml0
  sym =>
  fsteps_nogrp
  · ftactic =>
      have hq0Lt : q0.toNat < 4 := by rw [h4Bv] at hc; exact hc
      let xs := (List.range q0.toNat).flatMap (ringFn b.z0)
      have hxsLen : xs.length = 2 * q0.toNat :=
        fbox4_ring_len (ringFn b.z0) (fun _ => rfl) q0.toNat
      have hR4 := fbox4_ring_in_i64 hbV q0.toNat hq0Lt
      let ix : Int := (q0.toNat % 2 : Nat); let iy : Int := (q0.toNat / 2 : Nat)
      let v0 : VkFilletVertModel :=
        ⟨b.x0 + ix * (b.x1 - b.x0), ay0 + iy * (ay1 - ay0), b.z0, 0⟩
      let v1 : VkFilletVertModel :=
        ⟨ax0 + ix * (ax1 - ax0), b.y0 + iy * (b.y1 - b.y0), b.z0, 0⟩
      have hml0' : (VkFilletVertArrayAt vPtr xs ⋆
          VkFilletVertSlots (vPtr + BitVec.ofNat 64 (32 * xs.length)) (20 - 2 * q0.toNat) ⋆
          R) ml := by simpa only [hxsLen] using hml0
      obtain ⟨st0, hm1⟩ := vkFillet_vertSlots_append_one (by omega : 0 < 20 - 2 * q0.toNat) v0
        hR4.1 hR4.2.1 hz0R hK0 hml0'
      have hxs1 : (xs ++ [v0]).length = xs.length + 1 := by simp
      rw [← hxs1] at hm1
      obtain ⟨st1, hm2⟩ := vkFillet_vertSlots_append_one (by omega : 0 < 20 - 2 * q0.toNat - 1) v1
        hR4.2.2.1 hR4.2.2.2 hz0R hK0 hm1
      simp only [vkFilletStoreSeqOk, BitVec.add_zero] at st0
      simp only [vkFilletStoreSeqOk, vkFilletStoreSeq, BitVec.add_zero] at st1
      simp only [vkFilletStoreSeq, BitVec.add_zero] at hm2
      rcases st0 with ⟨a0, a1, a2, a3, _⟩
      rcases st1 with ⟨b0, b1, b2, b3, _⟩
      have hk0 : vPtr + (q0 + q0) * (32 : BitVec 64) =
          vPtr + BitVec.ofNat 64 (32 * xs.length) := by
        change vPtr + (q0 + q0) * 32#64 = _
        rw [vkFillet_bv64_mul_stride 32, hxsLen]; congr 2
        simp only [BitVec.toNat_add]; omega
      have hk1 : vPtr + (q0 + q0 + (1 : BitVec 64)) * (32 : BitVec 64) =
          vPtr + BitVec.ofNat 64 (32 * (xs ++ [v0]).length) := by
        change vPtr + (q0 + q0 + 1#64) * 32#64 = _
        rw [vkFillet_bv64_mul_stride 32, hxs1, hxsLen]; congr 2
        simp only [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl]; omega
      have hX0 : BitVec.ofInt 64 b.x0 + (q0 &&& (1 : BitVec 64)) *
          (BitVec.ofInt 64 b.x1 - BitVec.ofInt 64 b.x0) = BitVec.ofInt 64 v0.x := by
        rw [fbox4_bit0_eq, vkFillet_bv64_ofInt_sub, vkFillet_bv64_ofInt_mul,
          vkFillet_bv64_ofInt_add]
      have hY0 : BitVec.ofInt 64 ay0 + (q0 >>> (1 : Nat)) *
          (BitVec.ofInt 64 ay1 - BitVec.ofInt 64 ay0) = BitVec.ofInt 64 v0.y := by
        rw [fbox4_shr1_eq q0 hq0Lt, vkFillet_bv64_ofInt_sub, vkFillet_bv64_ofInt_mul,
          vkFillet_bv64_ofInt_add]
      have hX1 : BitVec.ofInt 64 ax0 + (q0 &&& (1 : BitVec 64)) *
          (BitVec.ofInt 64 ax1 - BitVec.ofInt 64 ax0) = BitVec.ofInt 64 v1.x := by
        rw [fbox4_bit0_eq, vkFillet_bv64_ofInt_sub, vkFillet_bv64_ofInt_mul,
          vkFillet_bv64_ofInt_add]
      have hY1 : BitVec.ofInt 64 b.y0 + (q0 >>> (1 : Nat)) *
          (BitVec.ofInt 64 b.y1 - BitVec.ofInt 64 b.y0) = BitVec.ofInt 64 v1.y := by
        rw [fbox4_shr1_eq q0 hq0Lt, vkFillet_bv64_ofInt_sub, vkFillet_bv64_ofInt_mul,
          vkFillet_bv64_ofInt_add]
      clear hml0 hml0' hm1
      sym =>
      fsteps_nogrp; ftactic => (dsimp only; rw [hk0, hX0]; apply vkFillet_wp_store64 a0)
      fsteps_nogrp; ftactic =>
        (dsimp only; rw [hk0, hAy0, hAy1, hY0]; apply vkFillet_wp_store64 a1)
      fsteps_nogrp; ftactic => (dsimp only; rw [hk0]; apply vkFillet_wp_store64 a2)
      fsteps_nogrp; ftactic => (dsimp only; rw [hk0]; apply vkFillet_wp_store64_arg a3)
      fsteps_nogrp; ftactic =>
        (dsimp only; rw [hk1, hAx0, hAx1, hX1]; apply vkFillet_wp_store64 b0)
      fsteps_nogrp; ftactic => (dsimp only; rw [hk1, hY1]; apply vkFillet_wp_store64 b1)
      fsteps_nogrp; ftactic => (dsimp only; rw [hk1]; apply vkFillet_wp_store64 b2)
      fsteps_nogrp; ftactic => (dsimp only; rw [hk1]; apply vkFillet_wp_store64_arg b3)
      fsteps_nogrp
      · ftactic =>
          have h1 := vkFillet_bv64_add1_toNat (x := q0) (by omega)
          rw [h1]; exact Nat.sub_succ_lt_self 4 q0.toNat hq0Lt
      ftactic =>
      have hStep := vkFillet_bv64_add1_toNat (x := q0) (by omega)
      refine ⟨by omega, ?_⟩
      rw [hStep, List.range_succ, List.flatMap_append]
      have hEqL : (xs ++ [v0]) ++ [v1] =
          (List.range q0.toNat).flatMap (ringFn b.z0) ++ [q0.toNat].flatMap (ringFn b.z0) := by
        simp only [xs, List.flatMap_cons, List.flatMap_nil, List.append_nil, ringFn, v0, v1,
          List.append_assoc]; rfl
      have hLen2 : (xs ++ [v0]).length + 1 = 2 * (q0.toNat + 1) := by omega
      have hRem2 : 20 - 2 * q0.toNat - 1 - 1 = 20 - 2 * (q0.toNat + 1) := by omega
      rw [hEqL, hLen2, hRem2] at hm2; exact hm2
  ftactic =>
  have hq0End : q0.toNat = 4 := by rw [h4Bv] at hc; omega
  rw [hq0End] at hml0; clear ih0 hq0Le hq0End hc
  sym => fsteps_nogrp; ftactic =>
  -- Loop 2: mid ring (q1 = 0..3, verts 8..15)
  let vpref1 := (List.range 4).flatMap (ringFn b.z0)
  floop_inv
    (inv := fun (q1, ()) ml =>
      q1.toNat ≤ 4 ∧
      (VkFilletVertArrayAt vPtr (vpref1 ++ (List.range q1.toNat).flatMap (ringFn az1)) ⋆
       VkFilletVertSlots (vPtr + BitVec.ofNat 64 (32 * (8 + 2 * q1.toNat))) (12 - 2 * q1.toNat) ⋆
       R) ml)
    (μ := fun (q1, ()) => 4 - q1.toNat)
  · fjump; refine ⟨Nat.zero_le _, ?_⟩
    rw [h0Bv]
    simpa only [vpref1, List.range_zero, List.flatMap_nil, List.append_nil, Nat.mul_zero,
      Nat.add_zero, Nat.sub_zero] using hml0
  rename_i ml ih1 hq1Le hml1
  sym =>
  fsteps_nogrp
  · ftactic =>
      have hq1Lt : q1.toNat < 4 := by rw [h4Bv] at hc; exact hc
      let xs := vpref1 ++ (List.range q1.toNat).flatMap (ringFn az1)
      have hxsLen : xs.length = 8 + 2 * q1.toNat := by
        simp only [xs, List.length_append]
        rw [fbox4_ring_len (ringFn b.z0) (fun _ => rfl) 4,
          fbox4_ring_len (ringFn az1) (fun _ => rfl) q1.toNat]
      have hR4 := fbox4_ring_in_i64 hbV q1.toNat hq1Lt
      let ix : Int := (q1.toNat % 2 : Nat); let iy : Int := (q1.toNat / 2 : Nat)
      let v0 : VkFilletVertModel :=
        ⟨b.x0 + ix * (b.x1 - b.x0), ay0 + iy * (ay1 - ay0), az1, 0⟩
      let v1 : VkFilletVertModel :=
        ⟨ax0 + ix * (ax1 - ax0), b.y0 + iy * (b.y1 - b.y0), az1, 0⟩
      have hml1' : (VkFilletVertArrayAt vPtr xs ⋆
          VkFilletVertSlots (vPtr + BitVec.ofNat 64 (32 * xs.length)) (12 - 2 * q1.toNat) ⋆
          R) ml := by simpa only [hxsLen] using hml1
      obtain ⟨st0, hm1⟩ := vkFillet_vertSlots_append_one (by omega : 0 < 12 - 2 * q1.toNat) v0
        hR4.1 hR4.2.1 hAr.2.2.2.2 hK0 hml1'
      have hxs1 : (xs ++ [v0]).length = xs.length + 1 := by simp
      rw [← hxs1] at hm1
      obtain ⟨st1, hm2⟩ := vkFillet_vertSlots_append_one (by omega : 0 < 12 - 2 * q1.toNat - 1) v1
        hR4.2.2.1 hR4.2.2.2 hAr.2.2.2.2 hK0 hm1
      simp only [vkFilletStoreSeqOk, BitVec.add_zero] at st0
      simp only [vkFilletStoreSeqOk, vkFilletStoreSeq, BitVec.add_zero] at st1
      simp only [vkFilletStoreSeq, BitVec.add_zero] at hm2
      rcases st0 with ⟨a0, a1, a2, a3, _⟩
      rcases st1 with ⟨b0, b1, b2, b3, _⟩
      have hk0 : vPtr + ((8 : BitVec 64) + q1 + q1) * (32 : BitVec 64) =
          vPtr + BitVec.ofNat 64 (32 * xs.length) := by
        change vPtr + (8#64 + q1 + q1) * 32#64 = _
        rw [vkFillet_bv64_mul_stride 32, hxsLen]; congr 2
        simp only [BitVec.toNat_add, show (8#64 : BitVec 64).toNat = 8 from rfl]; omega
      have hk1 : vPtr + ((8 : BitVec 64) + q1 + q1 + (1 : BitVec 64)) * (32 : BitVec 64) =
          vPtr + BitVec.ofNat 64 (32 * (xs ++ [v0]).length) := by
        change vPtr + (8#64 + q1 + q1 + 1#64) * 32#64 = _
        rw [vkFillet_bv64_mul_stride 32, hxs1, hxsLen]; congr 2
        simp only [BitVec.toNat_add, show (8#64 : BitVec 64).toNat = 8 from rfl,
          show (1#64 : BitVec 64).toNat = 1 from rfl]; omega
      have hX0 : BitVec.ofInt 64 b.x0 + (q1 &&& (1 : BitVec 64)) *
          (BitVec.ofInt 64 b.x1 - BitVec.ofInt 64 b.x0) = BitVec.ofInt 64 v0.x := by
        rw [fbox4_bit0_eq, vkFillet_bv64_ofInt_sub, vkFillet_bv64_ofInt_mul,
          vkFillet_bv64_ofInt_add]
      have hY0 : BitVec.ofInt 64 ay0 + (q1 >>> (1 : Nat)) *
          (BitVec.ofInt 64 ay1 - BitVec.ofInt 64 ay0) = BitVec.ofInt 64 v0.y := by
        rw [fbox4_shr1_eq q1 hq1Lt, vkFillet_bv64_ofInt_sub, vkFillet_bv64_ofInt_mul,
          vkFillet_bv64_ofInt_add]
      have hX1 : BitVec.ofInt 64 ax0 + (q1 &&& (1 : BitVec 64)) *
          (BitVec.ofInt 64 ax1 - BitVec.ofInt 64 ax0) = BitVec.ofInt 64 v1.x := by
        rw [fbox4_bit0_eq, vkFillet_bv64_ofInt_sub, vkFillet_bv64_ofInt_mul,
          vkFillet_bv64_ofInt_add]
      have hY1 : BitVec.ofInt 64 b.y0 + (q1 >>> (1 : Nat)) *
          (BitVec.ofInt 64 b.y1 - BitVec.ofInt 64 b.y0) = BitVec.ofInt 64 v1.y := by
        rw [fbox4_shr1_eq q1 hq1Lt, vkFillet_bv64_ofInt_sub, vkFillet_bv64_ofInt_mul,
          vkFillet_bv64_ofInt_add]
      clear hml1 hml1' hm1
      sym =>
      fsteps_nogrp; ftactic => (dsimp only; rw [hk0, hX0]; apply vkFillet_wp_store64 a0)
      fsteps_nogrp; ftactic =>
        (dsimp only; rw [hk0, hAy0, hAy1, hY0]; apply vkFillet_wp_store64 a1)
      fsteps_nogrp; ftactic => (dsimp only; rw [hk0, hAz1]; apply vkFillet_wp_store64 a2)
      fsteps_nogrp; ftactic => (dsimp only; rw [hk0]; apply vkFillet_wp_store64_arg a3)
      fsteps_nogrp; ftactic =>
        (dsimp only; rw [hk1, hAx0, hAx1, hX1]; apply vkFillet_wp_store64 b0)
      fsteps_nogrp; ftactic => (dsimp only; rw [hk1, hY1]; apply vkFillet_wp_store64 b1)
      fsteps_nogrp; ftactic => (dsimp only; rw [hk1]; apply vkFillet_wp_store64 b2)
      fsteps_nogrp; ftactic => (dsimp only; rw [hk1]; apply vkFillet_wp_store64_arg b3)
      fsteps_nogrp
      · ftactic =>
          have h1 := vkFillet_bv64_add1_toNat (x := q1) (by omega)
          rw [h1]; exact Nat.sub_succ_lt_self 4 q1.toNat hq1Lt
      ftactic =>
      have hStep := vkFillet_bv64_add1_toNat (x := q1) (by omega)
      refine ⟨by omega, ?_⟩
      rw [hStep, List.range_succ, List.flatMap_append]
      have hEqL : (xs ++ [v0]) ++ [v1] =
          vpref1 ++ ((List.range q1.toNat).flatMap (ringFn az1) ++
            [q1.toNat].flatMap (ringFn az1)) := by
        simp only [xs, List.flatMap_cons, List.flatMap_nil, List.append_nil, ringFn, v0, v1,
          List.append_assoc]; rfl
      have hLen2 : (xs ++ [v0]).length + 1 = 8 + 2 * (q1.toNat + 1) := by omega
      have hRem2 : 12 - 2 * q1.toNat - 1 - 1 = 12 - 2 * (q1.toNat + 1) := by omega
      rw [hEqL, hLen2, hRem2] at hm2; exact hm2
  ftactic =>
  have hq1End : q1.toNat = 4 := by rw [h4Bv] at hc; omega
  rw [hq1End] at hml1; clear ih1 hq1Le hq1End hc
  sym => fsteps_nogrp; ftactic =>
  -- Loop 3: top ring (q2 = 0..3, verts 16..19)
  let vpref2 := vpref1 ++ (List.range 4).flatMap (ringFn az1)
  floop_inv
    (inv := fun (q2, ()) ml =>
      q2.toNat ≤ 4 ∧
      (VkFilletVertArrayAt vPtr (vpref2 ++ (List.range q2.toNat).map topFn) ⋆
       VkFilletVertSlots (vPtr + BitVec.ofNat 64 (32 * (16 + q2.toNat))) (4 - q2.toNat) ⋆
       R) ml)
    (μ := fun (q2, ()) => 4 - q2.toNat)
  · fjump; refine ⟨Nat.zero_le _, ?_⟩
    rw [h0Bv]
    simpa only [vpref2, List.range_zero, List.map_nil, List.append_nil, Nat.add_zero,
      Nat.sub_zero] using hml1
  rename_i ml ih2 hq2Le hml2
  sym =>
  fsteps_nogrp
  · ftactic =>
      have hq2Lt : q2.toNat < 4 := by rw [h4Bv] at hc; exact hc
      let xs := vpref2 ++ (List.range q2.toNat).map topFn
      have hxsLen : xs.length = 16 + q2.toNat := by
        simp only [xs, vpref2, vpref1, List.length_append, List.length_map, List.length_range]
        rw [fbox4_ring_len (ringFn b.z0) (fun _ => rfl) 4,
          fbox4_ring_len (ringFn az1) (fun _ => rfl) 4]
      have hR4 := fbox4_ring_in_i64 hbV q2.toNat hq2Lt
      have hml2' : (VkFilletVertArrayAt vPtr xs ⋆
          VkFilletVertSlots (vPtr + BitVec.ofNat 64 (32 * xs.length)) (4 - q2.toNat) ⋆
          R) ml := by simpa only [hxsLen] using hml2
      obtain ⟨st0, hm1⟩ := vkFillet_vertSlots_append_one (by omega : 0 < 4 - q2.toNat)
        (topFn q2.toNat) hR4.2.2.1 hR4.2.1 hz1R hK0 hml2'
      simp only [vkFilletStoreSeqOk, BitVec.add_zero] at st0
      simp only [vkFilletStoreSeq, BitVec.add_zero] at hm1
      rcases st0 with ⟨a0, a1, a2, a3, _⟩
      have hk0 : vPtr + ((16 : BitVec 64) + q2) * (32 : BitVec 64) =
          vPtr + BitVec.ofNat 64 (32 * xs.length) := by
        change vPtr + (16#64 + q2) * 32#64 = _
        rw [vkFillet_bv64_mul_stride 32, hxsLen]; congr 2
        simp only [BitVec.toNat_add, show (16#64 : BitVec 64).toNat = 16 from rfl]; omega
      have hX : BitVec.ofInt 64 ax0 + (q2 &&& (1 : BitVec 64)) *
          (BitVec.ofInt 64 ax1 - BitVec.ofInt 64 ax0) = BitVec.ofInt 64 (topFn q2.toNat).x := by
        rw [fbox4_bit0_eq, vkFillet_bv64_ofInt_sub, vkFillet_bv64_ofInt_mul,
          vkFillet_bv64_ofInt_add]
      have hY : BitVec.ofInt 64 ay0 + (q2 >>> (1 : Nat)) *
          (BitVec.ofInt 64 ay1 - BitVec.ofInt 64 ay0) = BitVec.ofInt 64 (topFn q2.toNat).y := by
        rw [fbox4_shr1_eq q2 hq2Lt, vkFillet_bv64_ofInt_sub, vkFillet_bv64_ofInt_mul,
          vkFillet_bv64_ofInt_add]
      clear hml2 hml2'
      sym =>
      fsteps_nogrp; ftactic =>
        (dsimp only; rw [hk0, hAx0, hAx1, hX]; apply vkFillet_wp_store64 a0)
      fsteps_nogrp; ftactic =>
        (dsimp only; rw [hk0, hAy0, hAy1, hY]; apply vkFillet_wp_store64 a1)
      fsteps_nogrp; ftactic => (dsimp only; rw [hk0]; apply vkFillet_wp_store64 a2)
      fsteps_nogrp; ftactic => (dsimp only; rw [hk0]; apply vkFillet_wp_store64_arg a3)
      fsteps_nogrp
      · ftactic =>
          have h1 := vkFillet_bv64_add1_toNat (x := q2) (by omega)
          rw [h1]; exact Nat.sub_succ_lt_self 4 q2.toNat hq2Lt
      ftactic =>
      have hStep := vkFillet_bv64_add1_toNat (x := q2) (by omega)
      refine ⟨by omega, ?_⟩
      rw [hStep, List.range_succ, List.map_append, List.map_singleton, ← List.append_assoc]
      have hL : xs.length + 1 = 16 + (q2.toNat + 1) := by omega
      have hR' : 4 - q2.toNat - 1 = 4 - (q2.toNat + 1) := by omega
      rw [hL, hR'] at hm1; exact hm1
  ftactic =>
  have hq2End : q2.toNat = 4 := by rw [h4Bv] at hc; omega
  rw [hq2End] at hml2
  simp only [Nat.sub_self, VkFilletVertSlots] at hml2
  sym => fsteps_nogrp; ftactic =>
  unfold vkFilletFbox4Verts; simp only [vpref2, vpref1, ringFn, topFn, ax0, ax1, ay0, ay1, az1]
    at hml2
  fperm hml2

/-! ## 5. Function 17b: `vkFillet_emit_fbox4_surfs_wp` -/

public theorem vkFillet_emit_fbox4_surfs_wp (Γ : Env)
    (hWritePl : Γ.Has "brep_vkfillet_write_plane" vkFilletWritePlaneSpec) :
    ∀ xs m Q X, vkFilletEmitFbox4SurfsSpec xs m Q X →
      Func.wp Γ brep_vkfillet_emit_fbox4_surfs.body xs m Q X := by
  dsimp only [brep_vkfillet_emit_fbox4_surfs]
  rintro ⟨boxPtr, sPtr, ⟨⟩⟩ m Q X ⟨b, R, hbV, hm0, hRro, hQ⟩
  rcases vkFillet_boxRoAt_frame hm0 hRro with
    ⟨hx0R, hx1R, hy0R, hy1R, hz0R, hz1R, hrR, _, lx0, lx1, ly0, ly1, lz0, lz1, lr, _⟩
  have hAr := fbox_arith_in_i64 hbV
  have h0R : vkFilletInI64Range 0 := ⟨by decide, by decide⟩
  have h1R : vkFilletInI64Range 1 := ⟨by decide, by decide⟩
  have hK1 : (1 : Nat) < 2 ^ 64 := by decide
  have hK2 : (2 : Nat) < 2 ^ 64 := by decide
  have hK4 : (4 : Nat) < 2 ^ 64 := by decide
  have h0Bv : (0 : BitVec 64).toNat = 0 := rfl
  have h2Bv : (2 : BitVec 64).toNat = 2 := rfl
  have h4Bv : (4 : BitVec 64).toNat = 4 := rfl
  let ax0 := b.x0 + b.r; let ax1 := b.x1 - b.r
  let ay0 := b.y0 + b.r; let ay1 := b.y1 - b.r
  let az1 := b.z1 - b.r
  have hAx0 : BitVec.ofInt 64 b.x0 + BitVec.ofInt 64 b.r = BitVec.ofInt 64 ax0 :=
    vkFillet_bv64_ofInt_add _ _
  have hAx1 : BitVec.ofInt 64 b.x1 - BitVec.ofInt 64 b.r = BitVec.ofInt 64 ax1 :=
    vkFillet_bv64_ofInt_sub _ _
  have hAy0 : BitVec.ofInt 64 b.y0 + BitVec.ofInt 64 b.r = BitVec.ofInt 64 ay0 :=
    vkFillet_bv64_ofInt_add _ _
  have hAy1 : BitVec.ofInt 64 b.y1 - BitVec.ofInt 64 b.r = BitVec.ofInt 64 ay1 :=
    vkFillet_bv64_ofInt_sub _ _
  have hAz1 : BitVec.ofInt 64 b.z1 - BitVec.ofInt 64 b.r = BitVec.ofInt 64 az1 :=
    vkFillet_bv64_ofInt_sub _ _
  let plSurfs : List VkFilletSurfModel :=
    [ ⟨1, 1, b.x0, b.y0, b.z0,  0,  0, -1, 1, 0, 0, 0, 0, 0, 0, 0⟩
    , ⟨1, 1, b.x0, b.y0, b.z1,  0,  0,  1, 1, 0, 0, 0, 0, 0, 0, 0⟩
    , ⟨1, 1, b.x0, b.y0, b.z0,  0, -1,  0, 1, 0, 0, 0, 0, 0, 0, 0⟩
    , ⟨1, 1, b.x0, b.y1, b.z0,  0,  1,  0, 1, 0, 0, 0, 0, 0, 0, 0⟩
    , ⟨1, 1, b.x0, b.y0, b.z0, -1,  0,  0, 0, 1, 0, 0, 0, 0, 0, 0⟩
    , ⟨1, 1, b.x1, b.y0, b.z0,  1,  0,  0, 0, 1, 0, 0, 0, 0, 0, 0⟩ ]
  let zcFn (q : Nat) : VkFilletSurfModel :=
    let ix : Int := (q % 2 : Nat); let iy : Int := (q / 2 : Nat)
    ⟨2, 1, ax0 + ix * (ax1 - ax0), ay0 + iy * (ay1 - ay0), b.z0,
      0, 0, 1, 1, 0, 0, b.r, 0, b.z0, az1, 1⟩
  let xcFn (q : Nat) : VkFilletSurfModel :=
    ⟨2, 1, ax0, ay0 + (q : Int) * (ay1 - ay0), az1, 1, 0, 0, 0, 1, 0, b.r, 0, ax0, ax1, 1⟩
  let ycFn (q : Nat) : VkFilletSurfModel :=
    ⟨2, 1, ax0 + (q : Int) * (ax1 - ax0), ay0, az1, 0, 1, 0, 0, 0, 1, b.r, 0, ay0, ay1, 1⟩
  let spFn (q : Nat) : VkFilletSurfModel :=
    let ix : Int := (q % 2 : Nat); let iy : Int := (q / 2 : Nat)
    ⟨4, 1, ax0 + ix * (ax1 - ax0), ay0 + iy * (ay1 - ay0), az1,
      0, 0, 1, 1, 0, 0, b.r, 0, 0, 0, 2⟩
  have hP0 : (VkFilletSurfArrayAt sPtr [] ⋆
      VkFilletSurfSlots (sPtr + BitVec.ofNat 64 (128 * 0)) 18 ⋆ R) m := by
    simp only [VkFilletSurfArrayAt, Nat.mul_zero, BitVec.add_zero]; fperm hm0
  clear hm0
  unfold Func.wp brep_vkfillet_emit_fbox4_surfs_body
  sym =>
  fsteps_nogrp; ftactic => (apply vkFillet_wp_load64 lx0; clear lx0)
  fsteps_nogrp; ftactic => (apply vkFillet_wp_load64 lx1; clear lx1)
  fsteps_nogrp; ftactic => (apply vkFillet_wp_load64 ly0; clear ly0)
  fsteps_nogrp; ftactic => (apply vkFillet_wp_load64 ly1; clear ly1)
  fsteps_nogrp; ftactic => (apply vkFillet_wp_load64 lz0; clear lz0)
  fsteps_nogrp; ftactic => (apply vkFillet_wp_load64 lz1; clear lz1)
  fsteps_nogrp; ftactic => (apply vkFillet_wp_load64 lr; clear lr)
  fsteps_nogrp; ftactic =>
  apply vkFillet_call_write_plane_append hWritePl hP0 rfl (by decide) (by simp)
    b.x0 b.y0 b.z0 hx0R hy0R hz0R rfl rfl rfl (by decide)
  intro _ m1; clear hP0
  sym => fsteps_nogrp; ftactic =>
  apply vkFillet_call_write_plane_append hWritePl m1 rfl (by decide) (by simp)
    b.x0 b.y0 b.z1 hx0R hy0R hz1R rfl rfl rfl (by decide)
  intro _ m2; clear m1
  sym => fsteps_nogrp; ftactic =>
  apply vkFillet_call_write_plane_append hWritePl m2 rfl (by decide) (by simp)
    b.x0 b.y0 b.z0 hx0R hy0R hz0R rfl rfl rfl (by decide)
  intro _ m3; clear m2
  sym => fsteps_nogrp; ftactic =>
  apply vkFillet_call_write_plane_append hWritePl m3 rfl (by decide) (by simp)
    b.x0 b.y1 b.z0 hx0R hy1R hz0R rfl rfl rfl (by decide)
  intro _ m4; clear m3
  sym => fsteps_nogrp; ftactic =>
  apply vkFillet_call_write_plane_append hWritePl m4 rfl (by decide) (by simp)
    b.x0 b.y0 b.z0 hx0R hy0R hz0R rfl rfl rfl (by decide)
  intro _ m5; clear m4
  sym => fsteps_nogrp; ftactic =>
  apply vkFillet_call_write_plane_append hWritePl m5 rfl (by decide) (by simp)
    b.x1 b.y0 b.z0 hx1R hy0R hz0R rfl rfl rfl (by decide)
  intro _ m6; clear m5
  have m6' : (VkFilletSurfArrayAt sPtr plSurfs ⋆
      VkFilletSurfSlots (sPtr + BitVec.ofNat 64 (128 * 6)) 12 ⋆ R) _ := m6
  clear m6
  have hTriv : (0 : Nat) = 0 := rfl
  sym => fsteps_nogrp; ftactic =>
  -- Loop 1: 4 vertical Z-cyls (6..9)
  floop_inv
    (inv := fun (qz, ()) ml =>
      qz.toNat ≤ 4 ∧
      (VkFilletSurfArrayAt sPtr (plSurfs ++ (List.range qz.toNat).map zcFn) ⋆
       VkFilletSurfSlots (sPtr + BitVec.ofNat 64 (128 * (6 + qz.toNat))) (12 - qz.toNat) ⋆
       R) ml)
    (μ := fun (qz, ()) => 4 - qz.toNat)
  · fjump; refine ⟨Nat.zero_le _, ?_⟩
    rw [h0Bv]
    simpa only [List.range_zero, List.map_nil, List.append_nil, Nat.add_zero, Nat.sub_zero]
      using m6'
  rename_i ml ih1 hqzLe hml1
  sym =>
  fsteps_nogrp
  · ftactic =>
      have hqzLt : qz.toNat < 4 := by rw [h4Bv] at hc; exact hc
      let xs := plSurfs ++ (List.range qz.toNat).map zcFn
      have hxsLen : xs.length = 6 + qz.toNat := by simp [xs, plSurfs]; omega
      have hR4 := fbox4_ring_in_i64 hbV qz.toNat hqzLt
      have hml1' : (VkFilletSurfArrayAt sPtr xs ⋆
          VkFilletSurfSlots (sPtr + BitVec.ofNat 64 (128 * xs.length)) (12 - qz.toNat) ⋆
          R) ml := by simpa only [hxsLen] using hml1
      obtain ⟨st, hm'⟩ := vkFillet_surfSlots_append_one (by omega : 0 < 12 - qz.toNat)
        (zcFn qz.toNat) hK2 h1R hR4.2.2.1 hR4.2.1 hz0R h0R h0R h1R h1R h0R h0R
        hrR h0R hz0R hAr.2.2.2.2 hK1 hml1'
      simp only [vkFilletStoreSeqOk, BitVec.add_zero] at st
      simp only [vkFilletStoreSeq, BitVec.add_zero] at hm'
      have hPtr : sPtr + ((6 : BitVec 64) + qz) * (128 : BitVec 64) =
          sPtr + BitVec.ofNat 64 (128 * xs.length) := by
        change sPtr + (6#64 + qz) * 128#64 = _
        rw [vkFillet_bv64_mul_stride 128, hxsLen]; congr 2
        rw [BitVec.toNat_add, show (6#64 : BitVec 64).toNat = 6 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      have hOx : BitVec.ofInt 64 b.x0 + BitVec.ofInt 64 b.r + (qz &&& (1 : BitVec 64)) *
          (BitVec.ofInt 64 b.x1 - BitVec.ofInt 64 b.r -
            (BitVec.ofInt 64 b.x0 + BitVec.ofInt 64 b.r)) =
          BitVec.ofInt 64 (zcFn qz.toNat).ox := by
        rw [hAx0, hAx1, fbox4_bit0_eq, vkFillet_bv64_ofInt_sub, vkFillet_bv64_ofInt_mul,
          vkFillet_bv64_ofInt_add]
      have hOy : BitVec.ofInt 64 b.y0 + BitVec.ofInt 64 b.r + (qz >>> (1 : Nat)) *
          (BitVec.ofInt 64 b.y1 - BitVec.ofInt 64 b.r -
            (BitVec.ofInt 64 b.y0 + BitVec.ofInt 64 b.r)) =
          BitVec.ofInt 64 (zcFn qz.toNat).oy := by
        rw [hAy0, hAy1, fbox4_shr1_eq qz hqzLt, vkFillet_bv64_ofInt_sub, vkFillet_bv64_ofInt_mul,
          vkFillet_bv64_ofInt_add]
      clear hml1 hml1'
      obtain ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, _⟩ := st
      dsimp only; rw [hPtr]; apply vkFillet_wp_store64_arg s0
      fstore1 s1 hPtr
      flet_eval; dsimp only [Arg.val]; rw [hPtr, hOx]; apply vkFillet_wp_store64_arg s2
      flet_eval; dsimp only [Arg.val]; rw [hPtr, hOy]; apply vkFillet_wp_store64_arg s3
      fstore1 s4 hPtr; fstore1 s5 hPtr; fstore1 s6 hPtr; fstore1 s7 hPtr
      fstore1 s8 hPtr; fstore1 s9 hPtr; fstore1 s10 hPtr; fstore1 s11 hPtr
      fstore1 s12 hPtr; fstore1 s13 hPtr
      flet_eval; dsimp only [Arg.val]; rw [hPtr, hAz1]; apply vkFillet_wp_store64_arg s14
      fstore1 s15 hPtr
      sym =>
      fsteps_nogrp
      · ftactic =>
          have h1 := vkFillet_bv64_add1_toNat (x := qz) (by omega)
          rw [h1]; exact Nat.sub_succ_lt_self 4 qz.toNat hqzLt
      ftactic =>
      have hStep := vkFillet_bv64_add1_toNat (x := qz) (by omega)
      refine ⟨by omega, ?_⟩
      rw [hStep, List.range_succ, List.map_append, List.map_singleton, ← List.append_assoc]
      have hL : xs.length + 1 = 6 + (qz.toNat + 1) := by omega
      have hR' : 12 - qz.toNat - 1 = 12 - (qz.toNat + 1) := by omega
      rw [hL, hR'] at hm'; exact hm'
  ftactic =>
  have hqzEnd : qz.toNat = 4 := by rw [h4Bv] at hc; omega
  rw [hqzEnd] at hml1; clear ih1 hqzLe hqzEnd hc
  sym => fsteps_nogrp; ftactic =>
  -- Loop 2: 2 top X-cyls (10..11)
  let spref1 := plSurfs ++ (List.range 4).map zcFn
  floop_inv
    (inv := fun (qx, ()) ml =>
      qx.toNat ≤ 2 ∧
      (VkFilletSurfArrayAt sPtr (spref1 ++ (List.range qx.toNat).map xcFn) ⋆
       VkFilletSurfSlots (sPtr + BitVec.ofNat 64 (128 * (10 + qx.toNat))) (8 - qx.toNat) ⋆
       R) ml)
    (μ := fun (qx, ()) => 2 - qx.toNat)
  · fjump; refine ⟨Nat.zero_le _, ?_⟩
    rw [h0Bv]
    simpa only [spref1, List.range_zero, List.map_nil, List.append_nil, Nat.add_zero,
      Nat.sub_zero] using hml1
  rename_i ml ih2 hqxLe hml2
  sym =>
  fsteps_nogrp
  · ftactic =>
      have hqxLt : qx.toNat < 2 := by rw [h2Bv] at hc; exact hc
      let xs := spref1 ++ (List.range qx.toNat).map xcFn
      have hxsLen : xs.length = 10 + qx.toNat := by simp [xs, spref1, plSurfs]; omega
      have hOyR : vkFilletInI64Range (ay0 + (qx.toNat : Int) * (ay1 - ay0)) := by
        have hq01 : qx.toNat = 0 ∨ qx.toNat = 1 := by omega
        rcases hq01 with h0 | h1
        · rw [h0]; simpa using hAr.2.2.1
        · rw [h1]; have hEq : ay0 + ((1 : Nat) : Int) * (ay1 - ay0) = ay1 := by omega
          rw [hEq]; exact hAr.2.2.2.1
      have hml2' : (VkFilletSurfArrayAt sPtr xs ⋆
          VkFilletSurfSlots (sPtr + BitVec.ofNat 64 (128 * xs.length)) (8 - qx.toNat) ⋆
          R) ml := by simpa only [hxsLen] using hml2
      obtain ⟨st, hm'⟩ := vkFillet_surfSlots_append_one (by omega : 0 < 8 - qx.toNat)
        (xcFn qx.toNat) hK2 h1R hAr.1 hOyR hAr.2.2.2.2 h1R h0R h0R h0R h1R h0R
        hrR h0R hAr.1 hAr.2.1 hK1 hml2'
      simp only [vkFilletStoreSeqOk, BitVec.add_zero] at st
      simp only [vkFilletStoreSeq, BitVec.add_zero] at hm'
      have hPtr : sPtr + ((10 : BitVec 64) + qx) * (128 : BitVec 64) =
          sPtr + BitVec.ofNat 64 (128 * xs.length) := by
        change sPtr + (10#64 + qx) * 128#64 = _
        rw [vkFillet_bv64_mul_stride 128, hxsLen]; congr 2
        rw [BitVec.toNat_add, show (10#64 : BitVec 64).toNat = 10 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      have hQint : qx = BitVec.ofInt 64 (qx.toNat : Int) := by
        apply BitVec.eq_of_toNat_eq
        have hOf : BitVec.ofInt 64 (qx.toNat : Int) = BitVec.ofNat 64 qx.toNat := rfl
        rw [hOf, vkFillet_bv64_ofNat_toNat (by omega)]
      have hOy : BitVec.ofInt 64 b.y0 + BitVec.ofInt 64 b.r + qx *
          (BitVec.ofInt 64 b.y1 - BitVec.ofInt 64 b.r -
            (BitVec.ofInt 64 b.y0 + BitVec.ofInt 64 b.r)) =
          BitVec.ofInt 64 (xcFn qx.toNat).oy := by
        conv => lhs; rw [hAy0, hAy1, hQint, vkFillet_bv64_ofInt_sub, vkFillet_bv64_ofInt_mul,
          vkFillet_bv64_ofInt_add]
      clear hml2 hml2'
      obtain ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, _⟩ := st
      dsimp only; rw [hPtr]; apply vkFillet_wp_store64_arg s0
      fstore1 s1 hPtr
      flet_eval; dsimp only [Arg.val]; rw [hPtr, hAx0]; apply vkFillet_wp_store64_arg s2
      flet_eval; dsimp only [Arg.val]; rw [hPtr, hOy]; apply vkFillet_wp_store64_arg s3
      flet_eval; dsimp only [Arg.val]; rw [hPtr, hAz1]; apply vkFillet_wp_store64_arg s4
      fstore1 s5 hPtr; fstore1 s6 hPtr; fstore1 s7 hPtr; fstore1 s8 hPtr
      fstore1 s9 hPtr; fstore1 s10 hPtr; fstore1 s11 hPtr; fstore1 s12 hPtr
      fstore1 s13 hPtr
      flet_eval; dsimp only [Arg.val]; rw [hPtr, hAx1]; apply vkFillet_wp_store64_arg s14
      fstore1 s15 hPtr
      sym =>
      fsteps_nogrp
      · ftactic =>
          have h1 := vkFillet_bv64_add1_toNat (x := qx) (by omega)
          rw [h1]; exact Nat.sub_succ_lt_self 2 qx.toNat hqxLt
      ftactic =>
      have hStep := vkFillet_bv64_add1_toNat (x := qx) (by omega)
      refine ⟨by omega, ?_⟩
      rw [hStep, List.range_succ, List.map_append, List.map_singleton, ← List.append_assoc]
      have hL : xs.length + 1 = 10 + (qx.toNat + 1) := by omega
      have hR' : 8 - qx.toNat - 1 = 8 - (qx.toNat + 1) := by omega
      rw [hL, hR'] at hm'; exact hm'
  ftactic =>
  have hqxEnd : qx.toNat = 2 := by rw [h2Bv] at hc; omega
  rw [hqxEnd] at hml2; clear ih2 hqxLe hqxEnd hc
  sym => fsteps_nogrp; ftactic =>
  -- Loop 3: 2 top Y-cyls (12..13)
  let spref2 := spref1 ++ (List.range 2).map xcFn
  floop_inv
    (inv := fun (qy, ()) ml =>
      qy.toNat ≤ 2 ∧
      (VkFilletSurfArrayAt sPtr (spref2 ++ (List.range qy.toNat).map ycFn) ⋆
       VkFilletSurfSlots (sPtr + BitVec.ofNat 64 (128 * (12 + qy.toNat))) (6 - qy.toNat) ⋆
       R) ml)
    (μ := fun (qy, ()) => 2 - qy.toNat)
  · fjump; refine ⟨Nat.zero_le _, ?_⟩
    rw [h0Bv]
    simpa only [spref2, List.range_zero, List.map_nil, List.append_nil, Nat.add_zero,
      Nat.sub_zero] using hml2
  rename_i ml ih3 hqyLe hml3
  sym =>
  fsteps_nogrp
  · ftactic =>
      have hqyLt : qy.toNat < 2 := by rw [h2Bv] at hc; exact hc
      let xs := spref2 ++ (List.range qy.toNat).map ycFn
      have hxsLen : xs.length = 12 + qy.toNat := by simp [xs, spref2, spref1, plSurfs]; omega
      have hOxR : vkFilletInI64Range (ax0 + (qy.toNat : Int) * (ax1 - ax0)) := by
        have hq01 : qy.toNat = 0 ∨ qy.toNat = 1 := by omega
        rcases hq01 with h0 | h1
        · rw [h0]; simpa using hAr.1
        · rw [h1]; have hEq : ax0 + ((1 : Nat) : Int) * (ax1 - ax0) = ax1 := by omega
          rw [hEq]; exact hAr.2.1
      have hml3' : (VkFilletSurfArrayAt sPtr xs ⋆
          VkFilletSurfSlots (sPtr + BitVec.ofNat 64 (128 * xs.length)) (6 - qy.toNat) ⋆
          R) ml := by simpa only [hxsLen] using hml3
      obtain ⟨st, hm'⟩ := vkFillet_surfSlots_append_one (by omega : 0 < 6 - qy.toNat)
        (ycFn qy.toNat) hK2 h1R hOxR hAr.2.2.1 hAr.2.2.2.2 h0R h1R h0R h0R h0R h1R
        hrR h0R hAr.2.2.1 hAr.2.2.2.1 hK1 hml3'
      simp only [vkFilletStoreSeqOk, BitVec.add_zero] at st
      simp only [vkFilletStoreSeq, BitVec.add_zero] at hm'
      have hPtr : sPtr + ((12 : BitVec 64) + qy) * (128 : BitVec 64) =
          sPtr + BitVec.ofNat 64 (128 * xs.length) := by
        change sPtr + (12#64 + qy) * 128#64 = _
        rw [vkFillet_bv64_mul_stride 128, hxsLen]; congr 2
        rw [BitVec.toNat_add, show (12#64 : BitVec 64).toNat = 12 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      have hQint : qy = BitVec.ofInt 64 (qy.toNat : Int) := by
        apply BitVec.eq_of_toNat_eq
        have hOf : BitVec.ofInt 64 (qy.toNat : Int) = BitVec.ofNat 64 qy.toNat := rfl
        rw [hOf, vkFillet_bv64_ofNat_toNat (by omega)]
      have hOx : BitVec.ofInt 64 b.x0 + BitVec.ofInt 64 b.r + qy *
          (BitVec.ofInt 64 b.x1 - BitVec.ofInt 64 b.r -
            (BitVec.ofInt 64 b.x0 + BitVec.ofInt 64 b.r)) =
          BitVec.ofInt 64 (ycFn qy.toNat).ox := by
        conv => lhs; rw [hAx0, hAx1, hQint, vkFillet_bv64_ofInt_sub, vkFillet_bv64_ofInt_mul,
          vkFillet_bv64_ofInt_add]
      clear hml3 hml3'
      obtain ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, _⟩ := st
      dsimp only; rw [hPtr]; apply vkFillet_wp_store64_arg s0
      fstore1 s1 hPtr
      flet_eval; dsimp only [Arg.val]; rw [hPtr, hOx]; apply vkFillet_wp_store64_arg s2
      flet_eval; dsimp only [Arg.val]; rw [hPtr, hAy0]; apply vkFillet_wp_store64_arg s3
      flet_eval; dsimp only [Arg.val]; rw [hPtr, hAz1]; apply vkFillet_wp_store64_arg s4
      fstore1 s5 hPtr; fstore1 s6 hPtr; fstore1 s7 hPtr; fstore1 s8 hPtr
      fstore1 s9 hPtr; fstore1 s10 hPtr; fstore1 s11 hPtr; fstore1 s12 hPtr
      fstore1 s13 hPtr
      flet_eval; dsimp only [Arg.val]; rw [hPtr, hAy1]; apply vkFillet_wp_store64_arg s14
      fstore1 s15 hPtr
      sym =>
      fsteps_nogrp
      · ftactic =>
          have h1 := vkFillet_bv64_add1_toNat (x := qy) (by omega)
          rw [h1]; exact Nat.sub_succ_lt_self 2 qy.toNat hqyLt
      ftactic =>
      have hStep := vkFillet_bv64_add1_toNat (x := qy) (by omega)
      refine ⟨by omega, ?_⟩
      rw [hStep, List.range_succ, List.map_append, List.map_singleton, ← List.append_assoc]
      have hL : xs.length + 1 = 12 + (qy.toNat + 1) := by omega
      have hR' : 6 - qy.toNat - 1 = 6 - (qy.toNat + 1) := by omega
      rw [hL, hR'] at hm'; exact hm'
  ftactic =>
  have hqyEnd : qy.toNat = 2 := by rw [h2Bv] at hc; omega
  rw [hqyEnd] at hml3; clear ih3 hqyLe hqyEnd hc
  sym => fsteps_nogrp; ftactic =>
  -- Loop 4: 4 top corner spheres (14..17)
  let spref3 := spref2 ++ (List.range 2).map ycFn
  floop_inv
    (inv := fun (qs, ()) ml =>
      qs.toNat ≤ 4 ∧
      (VkFilletSurfArrayAt sPtr (spref3 ++ (List.range qs.toNat).map spFn) ⋆
       VkFilletSurfSlots (sPtr + BitVec.ofNat 64 (128 * (14 + qs.toNat))) (4 - qs.toNat) ⋆
       R) ml)
    (μ := fun (qs, ()) => 4 - qs.toNat)
  · fjump; refine ⟨Nat.zero_le _, ?_⟩
    rw [h0Bv]
    simpa only [spref3, List.range_zero, List.map_nil, List.append_nil, Nat.add_zero,
      Nat.sub_zero] using hml3
  rename_i ml ih4 hqsLe hml4
  sym =>
  fsteps_nogrp
  · ftactic =>
      have hqsLt : qs.toNat < 4 := by rw [h4Bv] at hc; exact hc
      let xs := spref3 ++ (List.range qs.toNat).map spFn
      have hxsLen : xs.length = 14 + qs.toNat := by
        simp [xs, spref3, spref2, spref1, plSurfs]; omega
      have hR4 := fbox4_ring_in_i64 hbV qs.toNat hqsLt
      have hml4' : (VkFilletSurfArrayAt sPtr xs ⋆
          VkFilletSurfSlots (sPtr + BitVec.ofNat 64 (128 * xs.length)) (4 - qs.toNat) ⋆
          R) ml := by simpa only [hxsLen] using hml4
      obtain ⟨st, hm'⟩ := vkFillet_surfSlots_append_one (by omega : 0 < 4 - qs.toNat)
        (spFn qs.toNat) hK4 h1R hR4.2.2.1 hR4.2.1 hAr.2.2.2.2 h0R h0R h1R h1R h0R h0R
        hrR h0R h0R h0R hK2 hml4'
      simp only [vkFilletStoreSeqOk, BitVec.add_zero] at st
      simp only [vkFilletStoreSeq, BitVec.add_zero] at hm'
      have hPtr : sPtr + ((14 : BitVec 64) + qs) * (128 : BitVec 64) =
          sPtr + BitVec.ofNat 64 (128 * xs.length) := by
        change sPtr + (14#64 + qs) * 128#64 = _
        rw [vkFillet_bv64_mul_stride 128, hxsLen]; congr 2
        rw [BitVec.toNat_add, show (14#64 : BitVec 64).toNat = 14 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      have hOx : BitVec.ofInt 64 b.x0 + BitVec.ofInt 64 b.r + (qs &&& (1 : BitVec 64)) *
          (BitVec.ofInt 64 b.x1 - BitVec.ofInt 64 b.r -
            (BitVec.ofInt 64 b.x0 + BitVec.ofInt 64 b.r)) =
          BitVec.ofInt 64 (spFn qs.toNat).ox := by
        rw [hAx0, hAx1, fbox4_bit0_eq, vkFillet_bv64_ofInt_sub, vkFillet_bv64_ofInt_mul,
          vkFillet_bv64_ofInt_add]
      have hOy : BitVec.ofInt 64 b.y0 + BitVec.ofInt 64 b.r + (qs >>> (1 : Nat)) *
          (BitVec.ofInt 64 b.y1 - BitVec.ofInt 64 b.r -
            (BitVec.ofInt 64 b.y0 + BitVec.ofInt 64 b.r)) =
          BitVec.ofInt 64 (spFn qs.toNat).oy := by
        rw [hAy0, hAy1, fbox4_shr1_eq qs hqsLt, vkFillet_bv64_ofInt_sub, vkFillet_bv64_ofInt_mul,
          vkFillet_bv64_ofInt_add]
      clear hml4 hml4'
      fstore16_surf st hPtr hOx hOy hAz1
      sym =>
      fsteps_nogrp
      · ftactic =>
          have h1 := vkFillet_bv64_add1_toNat (x := qs) (by omega)
          rw [h1]; exact Nat.sub_succ_lt_self 4 qs.toNat hqsLt
      ftactic =>
      have hStep := vkFillet_bv64_add1_toNat (x := qs) (by omega)
      refine ⟨by omega, ?_⟩
      rw [hStep, List.range_succ, List.map_append, List.map_singleton, ← List.append_assoc]
      have hL : xs.length + 1 = 14 + (qs.toNat + 1) := by omega
      have hR' : 4 - qs.toNat - 1 = 4 - (qs.toNat + 1) := by omega
      rw [hL, hR'] at hm'; exact hm'
  ftactic =>
  have hqsEnd : qs.toNat = 4 := by rw [h4Bv] at hc; omega
  rw [hqsEnd] at hml4
  simp only [Nat.sub_self, VkFilletSurfSlots] at hml4
  have hFinalEq : spref3 ++ (List.range 4).map spFn = vkFilletFbox4Surfs b := by
    have hAy : b.y0 + b.r + (b.y1 - b.r - (b.y0 + b.r)) = b.y1 - b.r := by omega
    have hAx : b.x0 + b.r + (b.x1 - b.r - (b.x0 + b.r)) = b.x1 - b.r := by omega
    unfold vkFilletFbox4Surfs
    simp only [spref3, spref2, spref1, plSurfs, zcFn, xcFn, ycFn, spFn, ax0, ax1, ay0, ay1, az1,
      List.range_succ, List.range_zero, List.map_append, List.map_singleton,
      List.nil_append, List.append_assoc, Int.ofNat_zero, Int.zero_mul, Int.add_zero,
      Int.ofNat_one, Int.one_mul, hAy, hAx]
    rfl
  rw [hFinalEq] at hml4
  sym => fsteps_nogrp; ftactic =>
  fperm hml4

/-! ## 6. Function 18: `vkFillet_emit_fbox4_planes_topo_wp` -/

private theorem fbox4PlaneHes_len : (vkFilletFbox4Hes.take 28).length = 28 := by decide +kernel

local macro "fstep_fbox4p_he " hW:ident hm:ident : tactic =>
  `(tactic| (
    have hTmp := $hm; clear $hm
    apply vkFillet_call_write_he_take $hW hTmp rfl rfl (by rw [fbox4PlaneHes_len]; decide)
      (by decide +kernel)
    clear hTmp; intro _ $hm))

local macro "fstep_fbox4p_he7 " hW:ident hm:ident : tactic =>
  `(tactic| (
    fstep_fbox4p_he $hW $hm; fstep_fbox4p_he $hW $hm; fstep_fbox4p_he $hW $hm
    fstep_fbox4p_he $hW $hm; fstep_fbox4p_he $hW $hm; fstep_fbox4p_he $hW $hm
    fstep_fbox4p_he $hW $hm))

public theorem vkFillet_emit_fbox4_planes_topo_wp (Γ : Env)
    (hWriteHe : Γ.Has "brep_vkfillet_write_he" vkFilletWriteHeSpec) :
    ∀ xs m Q X, vkFilletEmitFbox4PlanesTopoSpec xs m Q X →
      Func.wp Γ brep_vkfillet_emit_fbox4_planes_topo.body xs m Q X := by
  dsimp only [brep_vkfillet_emit_fbox4_planes_topo]
  rintro ⟨fPtr, hPtr, ⟨⟩⟩ m Q X ⟨R, hm0, hQ⟩
  have h0Bv : (0 : BitVec 64).toNat = 0 := rfl
  have h4Bv : (4 : BitVec 64).toNat = 4 := rfl
  have h5Bv : (5 : BitVec 64).toNat = 5 := rfl
  have h13Bv : (13 : BitVec 64).toNat = 13 := rfl
  have hK2 : (2 : Nat) < 2 ^ 64 := by decide
  have hK3 : (3 : Nat) < 2 ^ 64 := by decide
  have hK4 : (4 : Nat) < 2 ^ 64 := by decide
  have hF0 : (VkFilletFaceArrayAt fPtr [] ⋆
      VkFilletFaceSlots (fPtr + BitVec.ofNat 64 (32 * 0)) 18 ⋆
      (VkFilletHeSlots hPtr 28 ⋆ R)) m := by
    simp only [VkFilletFaceArrayAt, Nat.mul_zero, BitVec.add_zero]; fperm hm0
  obtain ⟨st0, m1⟩ := vkFillet_faceSlots_append_one (by decide : 0 < 18)
    ⟨0, 0, 8, 0⟩ (by decide) (by decide) (by decide) (by decide) hF0
  simp only [vkFilletStoreSeqOk, BitVec.add_zero] at st0
  simp only [vkFilletStoreSeq, BitVec.add_zero] at m1
  clear hm0 hF0
  unfold Func.wp brep_vkfillet_emit_fbox4_planes_topo_body
  fstore4_const st0
  sym => fsteps_nogrp; ftactic =>
  -- Face Loop 1: 13 quad faces (k = 0..12, faces 1..13)
  let f0 : List VkFilletFaceModel := [⟨0, 0, 8, 0⟩]
  floop_inv
    (inv := fun (k, ()) ml =>
      k.toNat ≤ 13 ∧
      (VkFilletFaceArrayAt fPtr
          (f0 ++ (List.range k.toNat).map fun j => ⟨1 + j, 8 + 4 * j, 4, if j < 5 then 0 else 1⟩) ⋆
       VkFilletFaceSlots (fPtr + BitVec.ofNat 64 (32 * (1 + k.toNat))) (17 - k.toNat) ⋆
       VkFilletHeSlots hPtr 28 ⋆ R) ml)
    (μ := fun (k, ()) => 13 - k.toNat)
  · fjump; refine ⟨Nat.zero_le _, ?_⟩
    rw [h0Bv]
    simp only [f0, List.range_zero, List.map_nil, List.append_nil, Nat.add_zero, Nat.sub_zero]
    have hM1 : (VkFilletFaceArrayAt fPtr [⟨0, 0, 8, 0⟩] ⋆
        VkFilletFaceSlots (fPtr + BitVec.ofNat 64 (32 * 1)) 17 ⋆
        VkFilletHeSlots hPtr 28 ⋆ R) _ := fperm% m1
    exact hM1
  rename_i ml ihF1 hkLe hmlF1
  sym =>
  fsteps_nogrp
  · ftactic =>
      have hkLt : k.toNat < 13 := by rw [h13Bv] at hc; exact hc
      let xs := f0 ++ (List.range k.toNat).map fun j =>
        (⟨1 + j, 8 + 4 * j, 4, if j < 5 then 0 else 1⟩ : VkFilletFaceModel)
      have hxsLen : xs.length = 1 + k.toNat := by simp [xs, f0]; omega
      let fc : VkFilletFaceModel := ⟨1 + k.toNat, 8 + 4 * k.toNat, 4, if k.toNat < 5 then 0 else 1⟩
      have hmlF1' : (VkFilletFaceArrayAt fPtr xs ⋆
          VkFilletFaceSlots (fPtr + BitVec.ofNat 64 (32 * xs.length)) (17 - k.toNat) ⋆
          (VkFilletHeSlots hPtr 28 ⋆ R)) ml := by rw [hxsLen]; fperm hmlF1
      obtain ⟨st, hm'⟩ := vkFillet_faceSlots_append_one (by omega : 0 < 17 - k.toNat) fc
        (by dsimp [fc]; omega) (by dsimp [fc]; omega) hK4 (by dsimp [fc]; split <;> decide) hmlF1'
      simp only [vkFilletStoreSeqOk, BitVec.add_zero] at st
      simp only [vkFilletStoreSeq, BitVec.add_zero] at hm'
      rcases st with ⟨s0, s1, s2, s3, _⟩
      have hFi : (1 : BitVec 64) + k = BitVec.ofNat 64 (1 + k.toNat) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
          vkFillet_bv64_ofNat_toNat (by omega), Nat.mod_eq_of_lt (by omega)]
      have hPtr : fPtr + ((1 : BitVec 64) + k) * (32 : BitVec 64) =
          fPtr + BitVec.ofNat 64 (32 * xs.length) := by
        change fPtr + ((1 : BitVec 64) + k) * 32#64 = _
        rw [hFi, vkFillet_bv64_mul_stride 32, vkFillet_bv64_ofNat_toNat (by omega), hxsLen]
      have hFhe : (8 : BitVec 64) + (k <<< (2 : Nat)) = BitVec.ofNat 64 (8 + 4 * k.toNat) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, show (8 : BitVec 64).toNat = 8 from rfl,
          Nat.shiftLeft_eq, vkFillet_bv64_ofNat_toNat (by omega)]; omega
      clear hmlF1 hmlF1'
      sym =>
      fsteps_nogrp; ftactic => (dsimp only; rw [hPtr]; apply vkFillet_wp_store64_eq hFi s0)
      fsteps_nogrp; ftactic => (dsimp only; rw [hPtr]; apply vkFillet_wp_store64_eq hFhe s1)
      fsteps_nogrp; ftactic => (dsimp only; rw [hPtr]; apply vkFillet_wp_store64_arg s2)
      fsteps_nogrp; ftactic =>
      apply wp_join_group (ts := [i64])
        (P := fun (tg, ()) m1 => m1 = storeMem (storeMem (storeMem ml i64
            (fPtr + BitVec.ofNat 64 (32 * xs.length)) (BitVec.ofNat 64 (1 + k.toNat))) i64
            (fPtr + BitVec.ofNat 64 (32 * xs.length) + 8#64) (BitVec.ofNat 64 (8 + 4 * k.toNat)))
            i64 (fPtr + BitVec.ofNat 64 (32 * xs.length) + 16#64) 4#64 ∧
          tg = BitVec.ofNat 64 (if k.toNat < 5 then 0 else 1))
      · rintro _Jt ⟨tg, ⟨⟩⟩ m1 ⟨rfl, rfl⟩
        sym =>
        fsteps_nogrp; ftactic => (dsimp only; rw [hPtr]; apply vkFillet_wp_store64 s3)
        fsteps_nogrp
        · ftactic =>
            have h1 := vkFillet_bv64_add1_toNat (x := k) (by omega)
            rw [h1]; exact Nat.sub_succ_lt_self 13 k.toNat hkLt
        ftactic =>
        have hStep := vkFillet_bv64_add1_toNat (x := k) (by omega)
        refine ⟨by omega, ?_⟩
        rw [hStep, List.range_succ, List.map_append, List.map_singleton, ← List.append_assoc]
        have hL : xs.length + 1 = 1 + (k.toNat + 1) := by omega
        have hR' : 17 - k.toNat - 1 = 17 - (k.toNat + 1) := by omega
        rw [hL, hR'] at hm'; fperm hm'
      · intro Jt hJt
        sym =>
        fsteps_nogrp
        · ftactic =>
            have hlt5 : k.toNat < 5 := by rw [h5Bv] at hc; exact hc
            exact ⟨rfl, by rw [ite_eq_left_of_eq_true _ _ (eq_true hlt5)]; rfl⟩
        ftactic =>
        have hge5 : ¬ k.toNat < 5 := by rw [h5Bv] at hc; exact hc
        exact ⟨rfl, by rw [ite_eq_right_of_eq_false _ _ (eq_false hge5)]; rfl⟩
  ftactic =>
  have hkEnd : k.toNat = 13 := by rw [h13Bv] at hc; omega
  rw [hkEnd] at hmlF1; clear ihF1 hkLe hkEnd hc
  sym => fsteps_nogrp; ftactic =>
  -- Face Loop 2: 4 corner sphere faces (q = 0..3, faces 14..17)
  let fpref := f0 ++ (List.range 13).map fun j =>
    (⟨1 + j, 8 + 4 * j, 4, if j < 5 then 0 else 1⟩ : VkFilletFaceModel)
  floop_inv
    (inv := fun (q, ()) ml =>
      q.toNat ≤ 4 ∧
      (VkFilletFaceArrayAt fPtr (fpref ++
          (List.range q.toNat).map fun j => ⟨14 + j, 60 + 3 * j, 3, 2⟩) ⋆
       VkFilletFaceSlots (fPtr + BitVec.ofNat 64 (32 * (14 + q.toNat))) (4 - q.toNat) ⋆
       VkFilletHeSlots hPtr 28 ⋆ R) ml)
    (μ := fun (q, ()) => 4 - q.toNat)
  · fjump; refine ⟨Nat.zero_le _, ?_⟩
    rw [h0Bv]
    simpa only [fpref, List.range_zero, List.map_nil, List.append_nil, Nat.add_zero,
      Nat.sub_zero] using hmlF1
  rename_i ml ihF2 hqLe hmlF2
  sym =>
  fsteps_nogrp
  · ftactic =>
      have hqLt : q.toNat < 4 := by rw [h4Bv] at hc; exact hc
      let xs := fpref ++ (List.range q.toNat).map fun j =>
        (⟨14 + j, 60 + 3 * j, 3, 2⟩ : VkFilletFaceModel)
      have hxsLen : xs.length = 14 + q.toNat := by simp [xs, fpref, f0]; omega
      let fc : VkFilletFaceModel := ⟨14 + q.toNat, 60 + 3 * q.toNat, 3, 2⟩
      have hmlF2' : (VkFilletFaceArrayAt fPtr xs ⋆
          VkFilletFaceSlots (fPtr + BitVec.ofNat 64 (32 * xs.length)) (4 - q.toNat) ⋆
          (VkFilletHeSlots hPtr 28 ⋆ R)) ml := by rw [hxsLen]; fperm hmlF2
      obtain ⟨st, hm'⟩ := vkFillet_faceSlots_append_one (by omega : 0 < 4 - q.toNat) fc
        (by dsimp [fc]; omega) (by dsimp [fc]; omega) hK3 hK2 hmlF2'
      simp only [vkFilletStoreSeqOk, BitVec.add_zero] at st
      simp only [vkFilletStoreSeq, BitVec.add_zero] at hm'
      rcases st with ⟨s0, s1, s2, s3, _⟩
      have hFi : (14 : BitVec 64) + q = BitVec.ofNat 64 (14 + q.toNat) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, show (14 : BitVec 64).toNat = 14 from rfl,
          vkFillet_bv64_ofNat_toNat (by omega), Nat.mod_eq_of_lt (by omega)]
      have hPtr : fPtr + ((14 : BitVec 64) + q) * (32 : BitVec 64) =
          fPtr + BitVec.ofNat 64 (32 * xs.length) := by
        change fPtr + ((14 : BitVec 64) + q) * 32#64 = _
        rw [hFi, vkFillet_bv64_mul_stride 32, vkFillet_bv64_ofNat_toNat (by omega), hxsLen]
      have hFhe : (60 : BitVec 64) + q + q + q = BitVec.ofNat 64 (60 + 3 * q.toNat) := by
        apply BitVec.eq_of_toNat_eq
        rw [vkFillet_bv64_ofNat_toNat (by omega)]
        simp only [BitVec.toNat_add, show (60 : BitVec 64).toNat = 60 from rfl]; omega
      clear hmlF2 hmlF2'
      sym =>
      fsteps_nogrp; ftactic => (dsimp only; rw [hPtr]; apply vkFillet_wp_store64_eq hFi s0)
      fsteps_nogrp; ftactic => (dsimp only; rw [hPtr]; apply vkFillet_wp_store64_eq hFhe s1)
      fsteps_nogrp; ftactic => (dsimp only; rw [hPtr]; apply vkFillet_wp_store64_arg s2)
      fsteps_nogrp; ftactic => (dsimp only; rw [hPtr]; apply vkFillet_wp_store64_arg s3)
      fsteps_nogrp
      · ftactic =>
          have h1 := vkFillet_bv64_add1_toNat (x := q) (by omega)
          rw [h1]; exact Nat.sub_succ_lt_self 4 q.toNat hqLt
      ftactic =>
      have hStep := vkFillet_bv64_add1_toNat (x := q) (by omega)
      refine ⟨by omega, ?_⟩
      rw [hStep, List.range_succ, List.map_append, List.map_singleton, ← List.append_assoc]
      have hL : xs.length + 1 = 14 + (q.toNat + 1) := by omega
      have hR' : 4 - q.toNat - 1 = 4 - (q.toNat + 1) := by omega
      rw [hL, hR'] at hm'; fperm hm'
  ftactic =>
  have hqEnd : q.toNat = 4 := by rw [h4Bv] at hc; omega
  rw [hqEnd] at hmlF2
  simp only [Nat.sub_self, VkFilletFaceSlots] at hmlF2
  clear ihF2 hqLe hqEnd hc
  have hHe : (VkFilletHeArrayAt (hPtr + BitVec.ofNat 64 (64 * 0))
      ((vkFilletFbox4Hes.take 28).take 0) ⋆
      VkFilletHeSlots (hPtr + BitVec.ofNat 64 (64 * (0 + 0))) 28 ⋆
      (VkFilletFaceArrayAt fPtr vkFilletFbox4Faces ⋆ R)) ml := by
    simp only [List.take_zero, VkFilletHeArrayAt, Nat.add_zero, Nat.mul_zero, BitVec.add_zero]
    have hfEq : fpref ++ (List.range 4).map (fun j => ⟨14 + j, 60 + 3 * j, 3, 2⟩) =
        vkFilletFbox4Faces := rfl
    rw [← hfEq]; fperm hmlF2
  clear hmlF2
  fstep_fbox4p_he7 hWriteHe hHe; fstep_fbox4p_he7 hWriteHe hHe
  fstep_fbox4p_he7 hWriteHe hHe; fstep_fbox4p_he7 hWriteHe hHe
  have hTake28 : (vkFilletFbox4Hes.take 28).take 28 = vkFilletFbox4Hes.take 28 := by decide +kernel
  simp only [Nat.mul_zero, BitVec.add_zero, VkFilletHeSlots, hTake28] at hHe
  sym => fsteps_nogrp; ftactic =>
  fperm hHe

/-! ## 7. Function 19: `vkFillet_emit_fbox4_blends_topo_wp` -/

private theorem fbox4BlendHes_len : (vkFilletFbox4Hes.drop 28).length = 44 := by decide +kernel

local macro "fstep_fbox4b_he " hW:ident hm:ident : tactic =>
  `(tactic| (
    have hTmp := $hm; clear $hm
    apply vkFillet_call_write_he_take $hW hTmp rfl rfl (by rw [fbox4BlendHes_len]; decide)
      (by decide +kernel)
    clear hTmp; intro _ $hm))

local macro "fstep_fbox4b_he4 " hW:ident hm:ident : tactic =>
  `(tactic| (
    fstep_fbox4b_he $hW $hm; fstep_fbox4b_he $hW $hm
    fstep_fbox4b_he $hW $hm; fstep_fbox4b_he $hW $hm))

public theorem vkFillet_emit_fbox4_blends_topo_wp (Γ : Env)
    (hWriteHe : Γ.Has "brep_vkfillet_write_he" vkFilletWriteHeSpec) :
    ∀ xs m Q X, vkFilletEmitFbox4BlendsTopoSpec xs m Q X →
      Func.wp Γ brep_vkfillet_emit_fbox4_blends_topo.body xs m Q X := by
  dsimp only [brep_vkfillet_emit_fbox4_blends_topo]
  rintro ⟨hPtr, ⟨⟩⟩ m Q X ⟨R, hm0, hQ⟩
  have hHe : (VkFilletHeArrayAt (hPtr + BitVec.ofNat 64 (64 * 28))
      ((vkFilletFbox4Hes.drop 28).take 0) ⋆
      VkFilletHeSlots (hPtr + BitVec.ofNat 64 (64 * (28 + 0))) 44 ⋆ R) m := by
    simp only [List.take_zero, VkFilletHeArrayAt, Nat.add_zero]; fperm hm0
  clear hm0
  unfold Func.wp brep_vkfillet_emit_fbox4_blends_topo_body
  fstep_fbox4b_he4 hWriteHe hHe; fstep_fbox4b_he4 hWriteHe hHe; fstep_fbox4b_he4 hWriteHe hHe
  fstep_fbox4b_he4 hWriteHe hHe; fstep_fbox4b_he4 hWriteHe hHe; fstep_fbox4b_he4 hWriteHe hHe
  fstep_fbox4b_he4 hWriteHe hHe; fstep_fbox4b_he4 hWriteHe hHe; fstep_fbox4b_he4 hWriteHe hHe
  fstep_fbox4b_he4 hWriteHe hHe; fstep_fbox4b_he4 hWriteHe hHe
  have hTake44 : (vkFilletFbox4Hes.drop 28).take 44 = vkFilletFbox4Hes.drop 28 := by decide +kernel
  simp only [VkFilletHeSlots, hTake44] at hHe
  sym => fsteps_nogrp; ftactic =>
  fperm hHe

/-! ## 8. Function 20: `vkFillet_produce_filleted_box_wp` -/

public theorem vkFillet_produce_filleted_box_wp (Γ : Env)
    (hBox : Γ.Has "brep_vkfillet_check_box" vkFilletCheckBoxSpec)
    (hF1g : Γ.Has "brep_vkfillet_emit_fbox1_geom" vkFilletEmitFbox1GeomSpec)
    (hF1t : Γ.Has "brep_vkfillet_emit_fbox1_topo" vkFilletEmitFbox1TopoSpec)
    (hF4v : Γ.Has "brep_vkfillet_emit_fbox4_verts" vkFilletEmitFbox4VertsSpec)
    (hF4s : Γ.Has "brep_vkfillet_emit_fbox4_surfs" vkFilletEmitFbox4SurfsSpec)
    (hF4tp : Γ.Has "brep_vkfillet_emit_fbox4_planes_topo" vkFilletEmitFbox4PlanesTopoSpec)
    (hF4tb : Γ.Has "brep_vkfillet_emit_fbox4_blends_topo" vkFilletEmitFbox4BlendsTopoSpec) :
    ∀ xs m Q X, vkFilletProduceFilletedBoxSpec xs m Q X →
      Func.wp Γ brep_vkfillet_produce_filleted_box.body xs m Q X := by
  dsimp only [brep_vkfillet_produce_filleted_box]
  rintro ⟨boxPtr, bufsPtr, cntPtr, ⟨⟩⟩ m Q X
    ⟨b, vPtr, sPtr, fPtr, hPtr, vCap, sCap, fCap, hCap, R,
      hv57, hs55, hf57, hh56, hm0, hRro, hQ⟩
  have hBoxRo := vkFillet_boxRoAt_frame
    (fperm% hm0 : ((VkFilletVertSlots vPtr vCap ⋆ VkFilletSurfSlots sPtr sCap ⋆
      VkFilletFaceSlots fPtr fCap ⋆ VkFilletHeSlots hPtr hCap ⋆ VkFilletCountsSlot cntPtr) ⋆ R) m)
    (fun mR h => (hRro mR h).1)
  have hBufsRo := vkFillet_shellBufsRoAt_frame
    (fperm% hm0 : ((VkFilletVertSlots vPtr vCap ⋆ VkFilletSurfSlots sPtr sCap ⋆
      VkFilletFaceSlots fPtr fCap ⋆ VkFilletHeSlots hPtr hCap ⋆ VkFilletCountsSlot cntPtr) ⋆ R) m)
    (fun mR h => (hRro mR h).2)
  let ok1 := b.Valid ∧ b.mode = vkFilletModeFillet1 ∧
    10 ≤ vCap ∧ 7 ≤ sCap ∧ 7 ≤ fCap ∧ 30 ≤ hCap
  let ok4 := b.Valid ∧ b.mode = vkFilletModeFillet4Top ∧
    20 ≤ vCap ∧ 18 ≤ sCap ∧ 18 ≤ fCap ∧ 72 ≤ hCap
  have hFail6 : ¬ (ok1 ∨ ok4) → Q (6#64, ()) m := fun hN =>
    hQ 6#64 m (Or.inr (Or.inr rfl)) (vkFillet_fail6_iff hN)
      (fun h _ => absurd h (by decide)) (fun h _ => absurd h (by decide)) (fun _ => rfl)
  have hFail5 : ¬ (ok1 ∨ ok4) → Q (5#64, ()) m := fun hN =>
    hQ 5#64 m (Or.inr (Or.inl rfl)) (vkFillet_fail5_iff hN)
      (fun h _ => absurd h (by decide)) (fun h _ => absurd h (by decide)) (fun _ => rfl)
  have hOk1 : ∀ m', ok1 →
      (VkFilletVertArrayAt vPtr (vkFilletFbox1Verts b) ⋆
       VkFilletVertSlots (vPtr + BitVec.ofNat 64 (32 * 10)) (vCap - 10) ⋆
       VkFilletSurfArrayAt sPtr (vkFilletFbox1Surfs b) ⋆
       VkFilletSurfSlots (sPtr + BitVec.ofNat 64 (128 * 7)) (sCap - 7) ⋆
       VkFilletFaceArrayAt fPtr vkFilletFbox1Faces ⋆
       VkFilletFaceSlots (fPtr + BitVec.ofNat 64 (32 * 7)) (fCap - 7) ⋆
       VkFilletHeArrayAt hPtr vkFilletFbox1Hes ⋆
       VkFilletHeSlots (hPtr + BitVec.ofNat 64 (64 * 30)) (hCap - 30) ⋆
       VkFilletCountsAt cntPtr vkFilletFbox1Counts ⋆ R) m' → Q (1#64, ()) m' := fun m' h1 hm' =>
    hQ 1#64 m' (Or.inl rfl) ⟨fun _ => Or.inl h1, fun _ => rfl⟩ (fun _ _ => hm')
      (fun _ hmd => by
        have h1m := h1.2.1
        unfold vkFilletModeFillet1 at h1m; unfold vkFilletModeFillet4Top at hmd; omega)
      (fun h => absurd rfl h)
  have hOk4 : ∀ m', ok4 →
      (VkFilletVertArrayAt vPtr (vkFilletFbox4Verts b) ⋆
       VkFilletVertSlots (vPtr + BitVec.ofNat 64 (32 * 20)) (vCap - 20) ⋆
       VkFilletSurfArrayAt sPtr (vkFilletFbox4Surfs b) ⋆
       VkFilletSurfSlots (sPtr + BitVec.ofNat 64 (128 * 18)) (sCap - 18) ⋆
       VkFilletFaceArrayAt fPtr vkFilletFbox4Faces ⋆
       VkFilletFaceSlots (fPtr + BitVec.ofNat 64 (32 * 18)) (fCap - 18) ⋆
       VkFilletHeArrayAt hPtr vkFilletFbox4Hes ⋆
       VkFilletHeSlots (hPtr + BitVec.ofNat 64 (64 * 72)) (hCap - 72) ⋆
       VkFilletCountsAt cntPtr vkFilletFbox4Counts ⋆ R) m' → Q (1#64, ()) m' := fun m' h4 hm' =>
    hQ 1#64 m' (Or.inl rfl) ⟨fun _ => Or.inr h4, fun _ => rfl⟩
      (fun _ hmd => by
        have h4m := h4.2.1
        unfold vkFilletModeFillet4Top at h4m; unfold vkFilletModeFillet1 at hmd; omega)
      (fun _ _ => hm') (fun h => absurd rfl h)
  clear hQ
  unfold Func.wp brep_vkfillet_produce_filleted_box_body
  sym =>
  fsteps_nogrp; ftactic =>
  apply wp_call_of_spec; apply hBox; dsimp only [vals, Arg.val, vkFilletCheckBoxSpec]
  refine ⟨b, hBoxRo, fun rc _ hIff => ?_⟩
  sym =>
  fsteps_nogrp
  · ftactic => exact hFail6 fun h =>
      (by assumption : rc ≠ 1#64) (hIff.mpr (h.elim (·.1) (·.1)))
  ftactic =>
  have hbV : b.Valid := hIff.mp hc
  rcases hBoxRo with ⟨_, _, _, _, _, _, _, hmd64, _, _, _, _, _, _, _, lmd⟩
  rcases hBufsRo with ⟨hv64, hs64, hf64, hh64, lvP, lvC, lsP, lsC, lfP, lfC, lhP, lhC⟩
  sym =>
  fsteps_nogrp; ftactic => (apply vkFillet_wp_load64 lmd; clear lmd)
  fsteps_nogrp
  · ftactic =>
      have hmd1 : b.mode = vkFilletModeFillet1 := by
        have h1 := congrArg BitVec.toNat (hc : BitVec.ofNat 64 b.mode = 1#64)
        rwa [vkFillet_bv64_ofNat_toNat hmd64] at h1
      have hNot4 : ¬ ok4 := fun h => by
        have := h.2.1; unfold vkFilletModeFillet1 vkFilletModeFillet4Top at *; omega
      sym =>
      fsteps_nogrp; ftactic => (apply vkFillet_wp_load64 lvC; clear lvC)
      fsteps_nogrp
      · ftactic =>
          exact hFail5 fun h => by
            rcases h with h1 | h4
            · have hlt : vCap % 2 ^ 64 < (10 : BitVec 64).toNat := by assumption
              have h10 : (10 : BitVec 64).toNat = 10 := rfl
              rw [Nat.mod_eq_of_lt hv64, h10] at hlt; have := h1.2.2.1; omega
            · exact hNot4 h4
      fsteps_nogrp; ftactic => (apply vkFillet_wp_load64 lsC; clear lsC)
      fsteps_nogrp
      · ftactic =>
          exact hFail5 fun h => by
            rcases h with h1 | h4
            · have hlt : sCap % 2 ^ 64 < (7 : BitVec 64).toNat := by assumption
              have h7 : (7 : BitVec 64).toNat = 7 := rfl
              rw [Nat.mod_eq_of_lt hs64, h7] at hlt; have := h1.2.2.2.1; omega
            · exact hNot4 h4
      fsteps_nogrp; ftactic => (apply vkFillet_wp_load64 lfC; clear lfC)
      fsteps_nogrp
      · ftactic =>
          exact hFail5 fun h => by
            rcases h with h1 | h4
            · have hlt : fCap % 2 ^ 64 < (7 : BitVec 64).toNat := by assumption
              have h7 : (7 : BitVec 64).toNat = 7 := rfl
              rw [Nat.mod_eq_of_lt hf64, h7] at hlt; have := h1.2.2.2.2.1; omega
            · exact hNot4 h4
      fsteps_nogrp; ftactic => (apply vkFillet_wp_load64 lhC; clear lhC)
      fsteps_nogrp
      · ftactic =>
          exact hFail5 fun h => by
            rcases h with h1 | h4
            · have hlt : hCap % 2 ^ 64 < (30 : BitVec 64).toNat := by assumption
              have h30 : (30 : BitVec 64).toNat = 30 := rfl
              rw [Nat.mod_eq_of_lt hh64, h30] at hlt; have := h1.2.2.2.2.2; omega
            · exact hNot4 h4
      ftactic =>
      rename_i _ _ cv cs cf
      have h10 : (10 : BitVec 64).toNat = 10 := rfl
      have h7 : (7 : BitVec 64).toNat = 7 := rfl
      have h30 : (30 : BitVec 64).toNat = 30 := rfl
      have hvOk : 10 ≤ vCap := by rw [Nat.mod_eq_of_lt hv64, h10] at cv; omega
      have hsOk : 7 ≤ sCap := by rw [Nat.mod_eq_of_lt hs64, h7] at cs; omega
      have hfOk : 7 ≤ fCap := by rw [Nat.mod_eq_of_lt hf64, h7] at cf; omega
      have hhOk : 30 ≤ hCap := by rw [Nat.mod_eq_of_lt hh64, h30] at hc; omega
      have hP1 : ok1 := ⟨hbV, hmd1, hvOk, hsOk, hfOk, hhOk⟩
      have hSplitV : VkFilletVertSlots vPtr vCap =
          (VkFilletVertSlots vPtr 10 ⋆
            VkFilletVertSlots (vPtr + BitVec.ofNat 64 (32 * 10)) (vCap - 10)) := by
        conv => lhs; rw [show vCap = 10 + (vCap - 10) by omega]
        exact vkFillet_vertSlots_split 10 (vCap - 10)
      have hSplitS : VkFilletSurfSlots sPtr sCap =
          (VkFilletSurfSlots sPtr 7 ⋆
            VkFilletSurfSlots (sPtr + BitVec.ofNat 64 (128 * 7)) (sCap - 7)) := by
        conv => lhs; rw [show sCap = 7 + (sCap - 7) by omega]
        exact vkFillet_surfSlots_split 7 (sCap - 7)
      have hSplitF : VkFilletFaceSlots fPtr fCap =
          (VkFilletFaceSlots fPtr 7 ⋆
            VkFilletFaceSlots (fPtr + BitVec.ofNat 64 (32 * 7)) (fCap - 7)) := by
        conv => lhs; rw [show fCap = 7 + (fCap - 7) by omega]
        exact vkFillet_faceSlots_split 7 (fCap - 7)
      have hSplitH : VkFilletHeSlots hPtr hCap =
          (VkFilletHeSlots hPtr 30 ⋆
            VkFilletHeSlots (hPtr + BitVec.ofNat 64 (64 * 30)) (hCap - 30)) := by
        conv => lhs; rw [show hCap = 30 + (hCap - 30) by omega]
        exact vkFillet_heSlots_split 30 (hCap - 30)
      rw [hSplitV, hSplitS, hSplitF, hSplitH] at hm0
      let Rrem := VkFilletVertSlots (vPtr + BitVec.ofNat 64 (32 * 10)) (vCap - 10) ⋆
        VkFilletSurfSlots (sPtr + BitVec.ofNat 64 (128 * 7)) (sCap - 7) ⋆
        VkFilletFaceSlots (fPtr + BitVec.ofNat 64 (32 * 7)) (fCap - 7) ⋆
        VkFilletHeSlots (hPtr + BitVec.ofNat 64 (64 * 30)) (hCap - 30) ⋆
        VkFilletCountsSlot cntPtr
      sym =>
      fsteps_nogrp; ftactic => (apply vkFillet_wp_load64 lvP; clear lvP)
      fsteps_nogrp; ftactic => (apply vkFillet_wp_load64 lsP; clear lsP)
      fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hF1g; dsimp only [vals, Arg.val, vkFilletEmitFbox1GeomSpec]
      let Rg := (VkFilletFaceSlots fPtr 7 ⋆ VkFilletHeSlots hPtr 30 ⋆ Rrem) ⋆ R
      refine ⟨b, Rg, hbV,
        (fperm% hm0 : (VkFilletVertSlots vPtr 10 ⋆ VkFilletSurfSlots sPtr 7 ⋆ Rg) m),
        fun mR h => vkFillet_boxRoAt_frame h (fun mR' h' => (hRro mR' h').1), fun m1 hm1 => ?_⟩
      have hBufs1 := vkFillet_shellBufsRoAt_frame
        (fperm% hm1 : ((VkFilletVertArrayAt vPtr (vkFilletFbox1Verts b) ⋆
          VkFilletSurfArrayAt sPtr (vkFilletFbox1Surfs b) ⋆ VkFilletFaceSlots fPtr 7 ⋆
          VkFilletHeSlots hPtr 30 ⋆ Rrem) ⋆ R) m1)
        (fun mR h => (hRro mR h).2)
      rcases hBufs1 with ⟨_, _, _, _, _, _, _, _, lfP1, _, lhP1, _⟩
      sym =>
      fsteps_nogrp; ftactic => (apply vkFillet_wp_load64 lfP1; clear lfP1)
      fsteps_nogrp; ftactic => (apply vkFillet_wp_load64 lhP1; clear lhP1)
      fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hF1t; dsimp only [vals, Arg.val, vkFilletEmitFbox1TopoSpec]
      let Rt := VkFilletVertArrayAt vPtr (vkFilletFbox1Verts b) ⋆
        VkFilletSurfArrayAt sPtr (vkFilletFbox1Surfs b) ⋆ Rrem ⋆ R
      refine ⟨Rt, (fperm% hm1 : (VkFilletFaceSlots fPtr 7 ⋆ VkFilletHeSlots hPtr 30 ⋆ Rt) m1),
        fun m2 hm2 => ?_⟩
      obtain ⟨stCnt, hm3⟩ := vkFillet_countsSlot_store vkFilletFbox1Counts
        (by decide) (by decide) (by decide) (by decide) (by decide) ⟨by decide, by decide⟩
        (by decide) (by decide) (fperm% hm2 : (VkFilletCountsSlot cntPtr ⋆ _) m2)
      simp only [vkFilletStoreSeqOk, BitVec.add_zero] at stCnt
      simp only [vkFilletStoreSeq, BitVec.add_zero] at hm3
      rcases stCnt with ⟨c0, c1, c2, c3, c4, c5, c6, c7, _⟩
      clear hm2
      sym =>
      fsteps_nogrp; ftactic => apply vkFillet_wp_store64_arg c0
      fsteps_nogrp; ftactic => apply vkFillet_wp_store64_arg c1
      fsteps_nogrp; ftactic => apply vkFillet_wp_store64_arg c2
      fsteps_nogrp; ftactic => apply vkFillet_wp_store64_arg c3
      fsteps_nogrp; ftactic => apply vkFillet_wp_store64_arg c4
      fsteps_nogrp; ftactic => apply vkFillet_wp_store64_arg c5
      fsteps_nogrp; ftactic => apply vkFillet_wp_store64_arg c6
      fsteps_nogrp; ftactic => apply vkFillet_wp_store64_arg c7
      fsteps_nogrp; ftactic =>
      have hPost : ∀ m3,
          (VkFilletCountsAt cntPtr vkFilletFbox1Counts ⋆
            VkFilletFaceArrayAt fPtr vkFilletFbox1Faces ⋆
            VkFilletHeArrayAt hPtr vkFilletFbox1Hes ⋆
            VkFilletVertArrayAt vPtr (vkFilletFbox1Verts b) ⋆
            VkFilletSurfArrayAt sPtr (vkFilletFbox1Surfs b) ⋆
            VkFilletVertSlots (vPtr + BitVec.ofNat 64 (32 * 10)) (vCap - 10) ⋆
            VkFilletSurfSlots (sPtr + BitVec.ofNat 64 (128 * 7)) (sCap - 7) ⋆
            VkFilletFaceSlots (fPtr + BitVec.ofNat 64 (32 * 7)) (fCap - 7) ⋆
            VkFilletHeSlots (hPtr + BitVec.ofNat 64 (64 * 30)) (hCap - 30) ⋆ R) m3 →
          (VkFilletVertArrayAt vPtr (vkFilletFbox1Verts b) ⋆
            VkFilletVertSlots (vPtr + BitVec.ofNat 64 (32 * 10)) (vCap - 10) ⋆
            VkFilletSurfArrayAt sPtr (vkFilletFbox1Surfs b) ⋆
            VkFilletSurfSlots (sPtr + BitVec.ofNat 64 (128 * 7)) (sCap - 7) ⋆
            VkFilletFaceArrayAt fPtr vkFilletFbox1Faces ⋆
            VkFilletFaceSlots (fPtr + BitVec.ofNat 64 (32 * 7)) (fCap - 7) ⋆
            VkFilletHeArrayAt hPtr vkFilletFbox1Hes ⋆
            VkFilletHeSlots (hPtr + BitVec.ofNat 64 (64 * 30)) (hCap - 30) ⋆
            VkFilletCountsAt cntPtr vkFilletFbox1Counts ⋆ R) m3 := fun m3 h3 => by fperm h3
      have hFin := hPost _ (by fperm hm3)
      exact hOk1 _ hP1 hFin
  · ftactic =>
      have hmd2 : b.mode = vkFilletModeFillet4Top := by
        have h1 := congrArg BitVec.toNat (hc : BitVec.ofNat 64 b.mode = 2#64)
        rwa [vkFillet_bv64_ofNat_toNat hmd64] at h1
      have hNot1 : ¬ ok1 := fun h => by
        have := h.2.1; unfold vkFilletModeFillet1 vkFilletModeFillet4Top at *; omega
      sym =>
      fsteps_nogrp; ftactic => (apply vkFillet_wp_load64 lvC; clear lvC)
      fsteps_nogrp
      · ftactic =>
          exact hFail5 fun h => by
            rcases h with h1 | h4
            · exact hNot1 h1
            · have hlt : vCap % 2 ^ 64 < (20 : BitVec 64).toNat := by assumption
              have h20 : (20 : BitVec 64).toNat = 20 := rfl
              rw [Nat.mod_eq_of_lt hv64, h20] at hlt; have := h4.2.2.1; omega
      fsteps_nogrp; ftactic => (apply vkFillet_wp_load64 lsC; clear lsC)
      fsteps_nogrp
      · ftactic =>
          exact hFail5 fun h => by
            rcases h with h1 | h4
            · exact hNot1 h1
            · have hlt : sCap % 2 ^ 64 < (18 : BitVec 64).toNat := by assumption
              have h18 : (18 : BitVec 64).toNat = 18 := rfl
              rw [Nat.mod_eq_of_lt hs64, h18] at hlt; have := h4.2.2.2.1; omega
      fsteps_nogrp; ftactic => (apply vkFillet_wp_load64 lfC; clear lfC)
      fsteps_nogrp
      · ftactic =>
          exact hFail5 fun h => by
            rcases h with h1 | h4
            · exact hNot1 h1
            · have hlt : fCap % 2 ^ 64 < (18 : BitVec 64).toNat := by assumption
              have h18 : (18 : BitVec 64).toNat = 18 := rfl
              rw [Nat.mod_eq_of_lt hf64, h18] at hlt; have := h4.2.2.2.2.1; omega
      fsteps_nogrp; ftactic => (apply vkFillet_wp_load64 lhC; clear lhC)
      fsteps_nogrp
      · ftactic =>
          exact hFail5 fun h => by
            rcases h with h1 | h4
            · exact hNot1 h1
            · have hlt : hCap % 2 ^ 64 < (72 : BitVec 64).toNat := by assumption
              have h72 : (72 : BitVec 64).toNat = 72 := rfl
              rw [Nat.mod_eq_of_lt hh64, h72] at hlt; have := h4.2.2.2.2.2; omega
      ftactic =>
      rename_i _ _ _ cv cs cf
      have h20 : (20 : BitVec 64).toNat = 20 := rfl
      have h18 : (18 : BitVec 64).toNat = 18 := rfl
      have h72 : (72 : BitVec 64).toNat = 72 := rfl
      have hvOk : 20 ≤ vCap := by rw [Nat.mod_eq_of_lt hv64, h20] at cv; omega
      have hsOk : 18 ≤ sCap := by rw [Nat.mod_eq_of_lt hs64, h18] at cs; omega
      have hfOk : 18 ≤ fCap := by rw [Nat.mod_eq_of_lt hf64, h18] at cf; omega
      have hhOk : 72 ≤ hCap := by rw [Nat.mod_eq_of_lt hh64, h72] at hc; omega
      have hP4 : ok4 := ⟨hbV, hmd2, hvOk, hsOk, hfOk, hhOk⟩
      have hSplitV : VkFilletVertSlots vPtr vCap =
          (VkFilletVertSlots vPtr 20 ⋆
            VkFilletVertSlots (vPtr + BitVec.ofNat 64 (32 * 20)) (vCap - 20)) := by
        conv => lhs; rw [show vCap = 20 + (vCap - 20) by omega]
        exact vkFillet_vertSlots_split 20 (vCap - 20)
      have hSplitS : VkFilletSurfSlots sPtr sCap =
          (VkFilletSurfSlots sPtr 18 ⋆
            VkFilletSurfSlots (sPtr + BitVec.ofNat 64 (128 * 18)) (sCap - 18)) := by
        conv => lhs; rw [show sCap = 18 + (sCap - 18) by omega]
        exact vkFillet_surfSlots_split 18 (sCap - 18)
      have hSplitF : VkFilletFaceSlots fPtr fCap =
          (VkFilletFaceSlots fPtr 18 ⋆
            VkFilletFaceSlots (fPtr + BitVec.ofNat 64 (32 * 18)) (fCap - 18)) := by
        conv => lhs; rw [show fCap = 18 + (fCap - 18) by omega]
        exact vkFillet_faceSlots_split 18 (fCap - 18)
      have hSplitH : VkFilletHeSlots hPtr hCap =
          (VkFilletHeSlots hPtr 28 ⋆
            VkFilletHeSlots (hPtr + BitVec.ofNat 64 (64 * 28)) 44 ⋆
            VkFilletHeSlots (hPtr + BitVec.ofNat 64 (64 * 72)) (hCap - 72)) := by
        have h1 : VkFilletHeSlots hPtr hCap =
            (VkFilletHeSlots hPtr 72 ⋆
              VkFilletHeSlots (hPtr + BitVec.ofNat 64 (64 * 72)) (hCap - 72)) := by
          conv => lhs; rw [show hCap = 72 + (hCap - 72) by omega]
          exact vkFillet_heSlots_split 72 (hCap - 72)
        have h2 : VkFilletHeSlots hPtr 72 =
            (VkFilletHeSlots hPtr 28 ⋆ VkFilletHeSlots (hPtr + BitVec.ofNat 64 (64 * 28)) 44) :=
          vkFillet_heSlots_split 28 44
        rw [h1, h2]
      rw [hSplitV, hSplitS, hSplitF, hSplitH] at hm0
      let Rrem := VkFilletVertSlots (vPtr + BitVec.ofNat 64 (32 * 20)) (vCap - 20) ⋆
        VkFilletSurfSlots (sPtr + BitVec.ofNat 64 (128 * 18)) (sCap - 18) ⋆
        VkFilletFaceSlots (fPtr + BitVec.ofNat 64 (32 * 18)) (fCap - 18) ⋆
        VkFilletHeSlots (hPtr + BitVec.ofNat 64 (64 * 72)) (hCap - 72) ⋆
        VkFilletCountsSlot cntPtr
      sym =>
      fsteps_nogrp; ftactic => (apply vkFillet_wp_load64 lvP; clear lvP)
      fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hF4v; dsimp only [vals, Arg.val, vkFilletEmitFbox4VertsSpec]
      let Rv := (VkFilletSurfSlots sPtr 18 ⋆ VkFilletFaceSlots fPtr 18 ⋆
        VkFilletHeSlots hPtr 28 ⋆ VkFilletHeSlots (hPtr + BitVec.ofNat 64 (64 * 28)) 44 ⋆ Rrem) ⋆ R
      refine ⟨b, Rv, hbV, (fperm% hm0 : (VkFilletVertSlots vPtr 20 ⋆ Rv) m),
        fun mR h => vkFillet_boxRoAt_frame h (fun mR' h' => (hRro mR' h').1), fun m1 hm1 => ?_⟩
      have hBufs1 := vkFillet_shellBufsRoAt_frame
        (fperm% hm1 : ((VkFilletVertArrayAt vPtr (vkFilletFbox4Verts b) ⋆
          VkFilletSurfSlots sPtr 18 ⋆ VkFilletFaceSlots fPtr 18 ⋆
          VkFilletHeSlots hPtr 28 ⋆ VkFilletHeSlots (hPtr + BitVec.ofNat 64 (64 * 28)) 44 ⋆ Rrem) ⋆
          R) m1)
        (fun mR h => (hRro mR h).2)
      rcases hBufs1 with ⟨_, _, _, _, _, _, lsP1, _, lfP1, _, lhP1, _⟩
      sym =>
      fsteps_nogrp; ftactic => (apply vkFillet_wp_load64 lsP1; clear lsP1)
      fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hF4s; dsimp only [vals, Arg.val, vkFilletEmitFbox4SurfsSpec]
      let Rs := (VkFilletVertArrayAt vPtr (vkFilletFbox4Verts b) ⋆ VkFilletFaceSlots fPtr 18 ⋆
        VkFilletHeSlots hPtr 28 ⋆ VkFilletHeSlots (hPtr + BitVec.ofNat 64 (64 * 28)) 44 ⋆ Rrem) ⋆ R
      refine ⟨b, Rs, hbV, (fperm% hm1 : (VkFilletSurfSlots sPtr 18 ⋆ Rs) m1),
        fun mR h => vkFillet_boxRoAt_frame h (fun mR' h' => (hRro mR' h').1), fun m2 hm2 => ?_⟩
      have hBufs2 := vkFillet_shellBufsRoAt_frame
        (fperm% hm2 : ((VkFilletVertArrayAt vPtr (vkFilletFbox4Verts b) ⋆
          VkFilletSurfArrayAt sPtr (vkFilletFbox4Surfs b) ⋆ VkFilletFaceSlots fPtr 18 ⋆
          VkFilletHeSlots hPtr 28 ⋆ VkFilletHeSlots (hPtr + BitVec.ofNat 64 (64 * 28)) 44 ⋆ Rrem) ⋆
          R) m2)
        (fun mR h => (hRro mR h).2)
      rcases hBufs2 with ⟨_, _, _, _, _, _, _, _, lfP2, _, lhP2, _⟩
      sym =>
      fsteps_nogrp; ftactic => (apply vkFillet_wp_load64 lfP2; clear lfP2)
      fsteps_nogrp; ftactic => (apply vkFillet_wp_load64 lhP2; clear lhP2)
      fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hF4tp
      dsimp only [vals, Arg.val, vkFilletEmitFbox4PlanesTopoSpec]
      let Rtp := (VkFilletVertArrayAt vPtr (vkFilletFbox4Verts b) ⋆
        VkFilletSurfArrayAt sPtr (vkFilletFbox4Surfs b) ⋆
        VkFilletHeSlots (hPtr + BitVec.ofNat 64 (64 * 28)) 44 ⋆ Rrem) ⋆ R
      refine ⟨Rtp, (fperm% hm2 : (VkFilletFaceSlots fPtr 18 ⋆ VkFilletHeSlots hPtr 28 ⋆ Rtp) m2),
        fun m3 hm3 => ?_⟩
      have hBufs3 := vkFillet_shellBufsRoAt_frame
        (fperm% hm3 : ((VkFilletVertArrayAt vPtr (vkFilletFbox4Verts b) ⋆
          VkFilletSurfArrayAt sPtr (vkFilletFbox4Surfs b) ⋆
          VkFilletFaceArrayAt fPtr vkFilletFbox4Faces ⋆
          VkFilletHeArrayAt hPtr (vkFilletFbox4Hes.take 28) ⋆
          VkFilletHeSlots (hPtr + BitVec.ofNat 64 (64 * 28)) 44 ⋆ Rrem) ⋆ R) m3)
        (fun mR h => (hRro mR h).2)
      rcases hBufs3 with ⟨_, _, _, _, _, _, _, _, _, _, lhP3, _⟩
      sym =>
      fsteps_nogrp; ftactic => (apply vkFillet_wp_load64 lhP3; clear lhP3)
      fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hF4tb
      dsimp only [vals, Arg.val, vkFilletEmitFbox4BlendsTopoSpec]
      let Rtb := VkFilletVertArrayAt vPtr (vkFilletFbox4Verts b) ⋆
        VkFilletSurfArrayAt sPtr (vkFilletFbox4Surfs b) ⋆
        VkFilletFaceArrayAt fPtr vkFilletFbox4Faces ⋆
        VkFilletHeArrayAt hPtr (vkFilletFbox4Hes.take 28) ⋆ Rrem ⋆ R
      refine ⟨Rtb, (fperm% hm3 : (VkFilletHeSlots (hPtr + BitVec.ofNat 64 (64 * 28)) 44 ⋆ Rtb) m3),
        fun m4 hm4 => ?_⟩
      have hHeJoin : VkFilletHeArrayAt hPtr vkFilletFbox4Hes =
          (VkFilletHeArrayAt hPtr (vkFilletFbox4Hes.take 28) ⋆
            VkFilletHeArrayAt (hPtr + BitVec.ofNat 64 (64 * 28)) (vkFilletFbox4Hes.drop 28)) := by
        have hEq : vkFilletFbox4Hes =
            vkFilletFbox4Hes.take 28 ++ vkFilletFbox4Hes.drop 28 := by decide +kernel
        conv => lhs; rw [hEq]
        rw [vkFillet_heArray_append, fbox4PlaneHes_len]
      obtain ⟨stCnt, hm5⟩ := vkFillet_countsSlot_store vkFilletFbox4Counts
        (by decide) (by decide) (by decide) (by decide) (by decide) ⟨by decide, by decide⟩
        (by decide) (by decide) (fperm% hm4 : (VkFilletCountsSlot cntPtr ⋆ _) m4)
      simp only [vkFilletStoreSeqOk, BitVec.add_zero] at stCnt
      simp only [vkFilletStoreSeq, BitVec.add_zero] at hm5
      rcases stCnt with ⟨c0, c1, c2, c3, c4, c5, c6, c7, _⟩
      clear hm4
      sym =>
      fsteps_nogrp; ftactic => apply vkFillet_wp_store64_arg c0
      fsteps_nogrp; ftactic => apply vkFillet_wp_store64_arg c1
      fsteps_nogrp; ftactic => apply vkFillet_wp_store64_arg c2
      fsteps_nogrp; ftactic => apply vkFillet_wp_store64_arg c3
      fsteps_nogrp; ftactic => apply vkFillet_wp_store64_arg c4
      fsteps_nogrp; ftactic => apply vkFillet_wp_store64_arg c5
      fsteps_nogrp; ftactic => apply vkFillet_wp_store64_arg c6
      fsteps_nogrp; ftactic => apply vkFillet_wp_store64_arg c7
      fsteps_nogrp; ftactic =>
      have hPost : ∀ m5,
          (VkFilletCountsAt cntPtr vkFilletFbox4Counts ⋆
            VkFilletHeArrayAt (hPtr + BitVec.ofNat 64 (64 * 28)) (vkFilletFbox4Hes.drop 28) ⋆
            VkFilletVertArrayAt vPtr (vkFilletFbox4Verts b) ⋆
            VkFilletSurfArrayAt sPtr (vkFilletFbox4Surfs b) ⋆
            VkFilletFaceArrayAt fPtr vkFilletFbox4Faces ⋆
            VkFilletHeArrayAt hPtr (vkFilletFbox4Hes.take 28) ⋆
            VkFilletVertSlots (vPtr + BitVec.ofNat 64 (32 * 20)) (vCap - 20) ⋆
            VkFilletSurfSlots (sPtr + BitVec.ofNat 64 (128 * 18)) (sCap - 18) ⋆
            VkFilletFaceSlots (fPtr + BitVec.ofNat 64 (32 * 18)) (fCap - 18) ⋆
            VkFilletHeSlots (hPtr + BitVec.ofNat 64 (64 * 72)) (hCap - 72) ⋆ R) m5 →
          (VkFilletVertArrayAt vPtr (vkFilletFbox4Verts b) ⋆
            VkFilletVertSlots (vPtr + BitVec.ofNat 64 (32 * 20)) (vCap - 20) ⋆
            VkFilletSurfArrayAt sPtr (vkFilletFbox4Surfs b) ⋆
            VkFilletSurfSlots (sPtr + BitVec.ofNat 64 (128 * 18)) (sCap - 18) ⋆
            VkFilletFaceArrayAt fPtr vkFilletFbox4Faces ⋆
            VkFilletFaceSlots (fPtr + BitVec.ofNat 64 (32 * 18)) (fCap - 18) ⋆
            VkFilletHeArrayAt hPtr vkFilletFbox4Hes ⋆
            VkFilletHeSlots (hPtr + BitVec.ofNat 64 (64 * 72)) (hCap - 72) ⋆
            VkFilletCountsAt cntPtr vkFilletFbox4Counts ⋆ R) m5 := fun m5 h5 => by
        rw [hHeJoin]; fperm h5
      have hFin := hPost _ (by fperm hm5)
      exact hOk4 _ hP4 hFin
  ftactic =>
  rename_i _ hne1
  exact hFail6 fun h => by
    rcases h with h1 | h4
    · exact hne1 (by rw [h1.2.1]; rfl)
    · exact hc (by rw [h4.2.1]; rfl)

/-! ## 9. Closed `ModuleOk` & `QbeUnit` (`brepVKernelFilletUnit`) -/

@[expose] public def brepVKernelFilletEnv : Env := Env.ofTable vkFilletAllSpecs

public theorem brepVKernelFilletSegCert :
    SegCert [] brepVKernelFillet_fns vkFilletAllSpecs := by
  intro Γ _ hOwn
  have hPl : Γ.Has "brep_vkfillet_check_plane" vkFilletCheckPlaneSpec :=
    hOwn.has (e := ⟨"brep_vkfillet_check_plane", [i64], [i64], vkFilletCheckPlaneSpec, false⟩)
      (by simp [vkFilletAllSpecs, vkFilletSpecs]) (by xfree)
  have hBox : Γ.Has "brep_vkfillet_check_box" vkFilletCheckBoxSpec :=
    hOwn.has (e := ⟨"brep_vkfillet_check_box", [i64], [i64], vkFilletCheckBoxSpec, false⟩)
      (by simp [vkFilletAllSpecs, vkFilletSpecs]) (by xfree)
  have hWHe : Γ.Has "brep_vkfillet_write_he" vkFilletWriteHeSpec :=
    hOwn.has (e := ⟨"brep_vkfillet_write_he", [i64, i64, i64, i64, i64, i64], [i64],
      vkFilletWriteHeSpec, false⟩) (by simp [vkFilletAllSpecs, vkFilletSpecs]) (by xfree)
  have hWPl : Γ.Has "brep_vkfillet_write_plane" vkFilletWritePlaneSpec :=
    hOwn.has (e := ⟨"brep_vkfillet_write_plane", [i64, i64, i64, i64, i64, i64], [i64],
      vkFilletWritePlaneSpec, false⟩) (by simp [vkFilletAllSpecs, vkFilletSpecs]) (by xfree)
  have hRV : Γ.Has "brep_vkfillet_emit_rbox_verts" vkFilletEmitRboxVertsSpec :=
    hOwn.has (e := ⟨"brep_vkfillet_emit_rbox_verts", [i64, i64], [i64],
      vkFilletEmitRboxVertsSpec, false⟩) (by simp [vkFilletAllSpecs, vkFilletSpecs]) (by xfree)
  have hRS : Γ.Has "brep_vkfillet_emit_rbox_surfs" vkFilletEmitRboxSurfsSpec :=
    hOwn.has (e := ⟨"brep_vkfillet_emit_rbox_surfs", [i64, i64], [i64],
      vkFilletEmitRboxSurfsSpec, false⟩) (by simp [vkFilletAllSpecs, vkFilletSpecs]) (by xfree)
  have hRTp : Γ.Has "brep_vkfillet_emit_rbox_planes_topo" vkFilletEmitRboxPlanesTopoSpec :=
    hOwn.has (e := ⟨"brep_vkfillet_emit_rbox_planes_topo", [i64, i64], [i64],
      vkFilletEmitRboxPlanesTopoSpec, false⟩) (by simp [vkFilletAllSpecs, vkFilletSpecs]) (by xfree)
  have hRTb : Γ.Has "brep_vkfillet_emit_rbox_blends_topo" vkFilletEmitRboxBlendsTopoSpec :=
    hOwn.has (e := ⟨"brep_vkfillet_emit_rbox_blends_topo", [i64], [i64],
      vkFilletEmitRboxBlendsTopoSpec, false⟩) (by simp [vkFilletAllSpecs, vkFilletSpecs]) (by xfree)
  have hF1g : Γ.Has "brep_vkfillet_emit_fbox1_geom" vkFilletEmitFbox1GeomSpec :=
    hOwn.has (e := ⟨"brep_vkfillet_emit_fbox1_geom", [i64, i64, i64], [i64],
      vkFilletEmitFbox1GeomSpec, false⟩) (by simp [vkFilletAllSpecs, vkFilletSpecs]) (by xfree)
  have hF1t : Γ.Has "brep_vkfillet_emit_fbox1_topo" vkFilletEmitFbox1TopoSpec :=
    hOwn.has (e := ⟨"brep_vkfillet_emit_fbox1_topo", [i64, i64], [i64],
      vkFilletEmitFbox1TopoSpec, false⟩) (by simp [vkFilletAllSpecs, vkFilletSpecs]) (by xfree)
  have hF4v : Γ.Has "brep_vkfillet_emit_fbox4_verts" vkFilletEmitFbox4VertsSpec :=
    hOwn.has (e := ⟨"brep_vkfillet_emit_fbox4_verts", [i64, i64], [i64],
      vkFilletEmitFbox4VertsSpec, false⟩) (by simp [vkFilletAllSpecs, vkFilletSpecs]) (by xfree)
  have hF4s : Γ.Has "brep_vkfillet_emit_fbox4_surfs" vkFilletEmitFbox4SurfsSpec :=
    hOwn.has (e := ⟨"brep_vkfillet_emit_fbox4_surfs", [i64, i64], [i64],
      vkFilletEmitFbox4SurfsSpec, false⟩) (by simp [vkFilletAllSpecs, vkFilletSpecs]) (by xfree)
  have hF4tp : Γ.Has "brep_vkfillet_emit_fbox4_planes_topo" vkFilletEmitFbox4PlanesTopoSpec :=
    hOwn.has (e := ⟨"brep_vkfillet_emit_fbox4_planes_topo", [i64, i64], [i64],
      vkFilletEmitFbox4PlanesTopoSpec, false⟩)
      (by simp [vkFilletAllSpecs, vkFilletSpecs]) (by xfree)
  have hF4tb : Γ.Has "brep_vkfillet_emit_fbox4_blends_topo" vkFilletEmitFbox4BlendsTopoSpec :=
    hOwn.has (e := ⟨"brep_vkfillet_emit_fbox4_blends_topo", [i64], [i64],
      vkFilletEmitFbox4BlendsTopoSpec, false⟩)
      (by simp [vkFilletAllSpecs, vkFilletSpecs]) (by xfree)
  have hQN : Γ.Has "brep_vkfillet_check_qnorm" vkFilletCheckQNormSpec :=
    hOwn.has (e := ⟨"brep_vkfillet_check_qnorm", [i64, i64, i64, i64, i64], [i64],
      vkFilletCheckQNormSpec, false⟩) (by simp [vkFilletAllSpecs, vkFilletSpecs]) (by xfree)
  have hFr : Γ.Has "brep_vkfillet_check_frame" vkFilletCheckFrameSpec :=
    hOwn.has (e := ⟨"brep_vkfillet_check_frame", [i64], [i64],
      vkFilletCheckFrameSpec, false⟩) (by simp [vkFilletAllSpecs, vkFilletSpecs]) (by xfree)
  simp only [TableImpl, brepVKernelFillet_fns, vkFilletAllSpecs, vkFilletSpecs, List.cons_append,
    List.nil_append]
  exact ⟨
    ⟨⟨rfl, rfl, rfl⟩, vkFillet_check_plane_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, vkFillet_check_box_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, vkFillet_plane_plane_cyl_wp Γ hPl⟩,
    ⟨⟨rfl, rfl, rfl⟩, vkFillet_plane_cyl_torus_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, vkFillet_3plane_sphere_wp Γ hPl⟩,
    ⟨⟨rfl, rfl, rfl⟩, vkFillet_check_cyl_g1_cert_wp Γ hPl⟩,
    ⟨⟨rfl, rfl, rfl⟩, vkFillet_check_torus_g1_cert_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, vkFillet_check_sphere_g1_cert_wp Γ hPl⟩,
    ⟨⟨rfl, rfl, rfl⟩, vkFillet_eval_rounded_box_sdf_sign_wp Γ hBox⟩,
    ⟨⟨rfl, rfl, rfl⟩, vkFillet_check_shell_watertight_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, vkFillet_write_he_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, vkFillet_write_plane_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, vkFillet_emit_rbox_verts_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, vkFillet_emit_rbox_surfs_wp Γ hWPl⟩,
    ⟨⟨rfl, rfl, rfl⟩, vkFillet_emit_rbox_planes_topo_wp Γ hWHe⟩,
    ⟨⟨rfl, rfl, rfl⟩, vkFillet_emit_rbox_blends_topo_wp Γ hWHe⟩,
    ⟨⟨rfl, rfl, rfl⟩, vkFillet_produce_rounded_box_wp Γ hBox hRV hRS hRTp hRTb⟩,
    ⟨⟨rfl, rfl, rfl⟩, vkFillet_emit_fbox1_geom_wp Γ hWPl⟩,
    ⟨⟨rfl, rfl, rfl⟩, vkFillet_emit_fbox1_topo_wp Γ hWHe⟩,
    ⟨⟨rfl, rfl, rfl⟩, vkFillet_emit_fbox4_verts_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, vkFillet_emit_fbox4_surfs_wp Γ hWPl⟩,
    ⟨⟨rfl, rfl, rfl⟩, vkFillet_emit_fbox4_planes_topo_wp Γ hWHe⟩,
    ⟨⟨rfl, rfl, rfl⟩, vkFillet_emit_fbox4_blends_topo_wp Γ hWHe⟩,
    ⟨⟨rfl, rfl, rfl⟩, vkFillet_produce_filleted_box_wp Γ hBox hF1g hF1t hF4v hF4s hF4tp hF4tb⟩,
    ⟨⟨rfl, rfl, rfl⟩, vkFillet_check_qnorm_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, vkFillet_check_frame_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, vkFillet_chamfer_dihedral_plane_wp Γ hQN⟩,
    ⟨⟨rfl, rfl, rfl⟩, vkFillet_chamfer_cyl_countersink_wp Γ hFr⟩,
    ⟨⟨rfl, rfl, rfl⟩, vkFillet_blend_dihedral_cyl_wp Γ hQN⟩,
    ⟨⟨rfl, rfl, rfl⟩, vkFillet_blend_plane_cyl_torus_wp Γ hFr⟩,
    ⟨⟨rfl, rfl, rfl⟩, vkFillet_blend_corner_sphere_general_wp Γ hQN⟩,
    trivial⟩

public theorem brepVKernelFilletMod_checkAcyclic : brepVKernelFilletMod.checkAcyclic = true := by
  decide +kernel

public theorem brepVKernelFillet_allFns_wf : AllFns Fn.Wf brepVKernelFilletMod.fns := by
  simp only [AllFns, brepVKernelFilletMod, brepVKernelFillet_fns]
  exact ⟨brep_vkfillet_check_plane_wf, brep_vkfillet_check_box_wf,
    brep_vkfillet_plane_plane_cyl_wf, brep_vkfillet_plane_cyl_torus_wf,
    brep_vkfillet_3plane_sphere_wf, brep_vkfillet_check_cyl_g1_cert_wf,
    brep_vkfillet_check_torus_g1_cert_wf, brep_vkfillet_check_sphere_g1_cert_wf,
    brep_vkfillet_eval_rounded_box_sdf_sign_wf, brep_vkfillet_check_shell_watertight_wf,
    brep_vkfillet_write_he_wf, brep_vkfillet_write_plane_wf,
    brep_vkfillet_emit_rbox_verts_wf, brep_vkfillet_emit_rbox_surfs_wf,
    brep_vkfillet_emit_rbox_planes_topo_wf, brep_vkfillet_emit_rbox_blends_topo_wf,
    brep_vkfillet_produce_rounded_box_wf, brep_vkfillet_emit_fbox1_geom_wf,
    brep_vkfillet_emit_fbox1_topo_wf, brep_vkfillet_emit_fbox4_verts_wf,
    brep_vkfillet_emit_fbox4_surfs_wf, brep_vkfillet_emit_fbox4_planes_topo_wf,
    brep_vkfillet_emit_fbox4_blends_topo_wf, brep_vkfillet_produce_filleted_box_wf,
    brep_vkfillet_check_qnorm_wf, brep_vkfillet_check_frame_wf,
    brep_vkfillet_chamfer_dihedral_plane_wf, brep_vkfillet_chamfer_cyl_countersink_wf,
    brep_vkfillet_blend_dihedral_cyl_wf, brep_vkfillet_blend_plane_cyl_torus_wf,
    brep_vkfillet_blend_corner_sphere_general_wf, trivial⟩

public theorem brepVKernelFilletSpecs_sigs :
    vkFilletAllSpecs.map SpecEntry.sig = brepVKernelFilletMod.fns.map Fn.sig := by
  rfl

public theorem brepVKernelFilletMod_ok :
    ModuleOk brepVKernelFilletEnv brepVKernelFilletMod :=
  ModuleOk.ofCanonicalSigs brepVKernelFilletMod_checkAcyclic brepVKernelFillet_allFns_wf
    brepVKernelFilletSpecs_sigs fun Γ hSat => brepVKernelFilletSegCert Γ (Env.Sat.nil Γ) hSat

@[expose] public def brepVKernelFilletUnit : QbeUnit :=
  ⟨brepVKernelFilletMod, brepVKernelFilletEnv, brepVKernelFilletMod_ok⟩

#assert_std3 vkFillet_emit_fbox1_geom_wp
#assert_std3 vkFillet_emit_fbox1_topo_wp
#assert_std3 vkFillet_emit_fbox4_verts_wp
#assert_std3 vkFillet_emit_fbox4_surfs_wp
#assert_std3 vkFillet_emit_fbox4_planes_topo_wp
#assert_std3 vkFillet_emit_fbox4_blends_topo_wp
#assert_std3 vkFillet_produce_filleted_box_wp
#assert_std3 brepVKernelFilletEnv
#assert_std3 brepVKernelFilletSegCert
#assert_std3 brepVKernelFilletMod_checkAcyclic
#assert_std3 brepVKernelFillet_allFns_wf
#assert_std3 brepVKernelFilletSpecs_sigs
#assert_std3 brepVKernelFilletMod_ok
#assert_std3 brepVKernelFilletUnit

end LeanQbe.T.Examples.BRep.Proofs
