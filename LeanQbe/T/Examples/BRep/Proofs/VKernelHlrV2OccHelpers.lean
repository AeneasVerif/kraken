/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.VKernelHlr
public import LeanQbe.T.Examples.BRep.Spec.VKernelHlr
public import LeanQbe.T.Examples.BRep.Proofs.VKernelHlrMath
public import LeanQbe.T.Examples.BRep.Proofs.VKernelHlrV2Math
public import LeanQbe.T.Examples.BRep.Proofs.VKernelHlrCoreWp
public import LeanQbe.T.Examples.BRep.Proofs.VKernelHlrV2Wp
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation

/-!
# Ray-Quadric/Surface Occlusion Pure-WP Steppers, Bounds, & Core Sub-Block Lemmas
  (`BRep/Proofs/VKernelHlrV2OccHelpers.lean`)

Arch-independent, `<= std3`, `0 sorry`, `0 maxHeartbeats`, `0 maxRecDepth`, `100% #assert_std3`.
Provides typed pure-WP steppers, `BitVec 64` arithmetic lemmas, exact coefficient/clip/output
bounds, and reusable sub-block WP lemmas (`vk_occ_vavb_wp`, `vk_occ_abs64_wp`, `vk_occ_cmp_cl_wp`,
`vk_occ_torus_slice_quad_wp`) for `brep_vkhlr_ray_quadric_occlude_wp`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.BRep.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Src.VKernelHlr
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC

/-! ## 1. Typed Pure-WP Steppers -/

public theorem vk_wp_add_vv {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a + b, ())) m) :
    wp Γ Q X (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var a, Arg.var b, ()) } k) m := hk

public theorem vk_wp_add_vi {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a + b, ())) m) :
    wp Γ Q X (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var a, Arg.imm b, ()) } k) m := hk

public theorem vk_wp_sub_vv {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a - b, ())) m) :
    wp Γ Q X (Expr.let_ { sig := [i64, i64], code := OpCode.sub i64,
                          args := (Arg.var a, Arg.var b, ()) } k) m := hk

public theorem vk_wp_sub_iv {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a - b, ())) m) :
    wp Γ Q X (Expr.let_ { sig := [i64, i64], code := OpCode.sub i64,
                          args := (Arg.imm a, Arg.var b, ()) } k) m := hk

public theorem vk_wp_mul_vv {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a * b, ())) m) :
    wp Γ Q X (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                          args := (Arg.var a, Arg.var b, ()) } k) m := hk

public theorem vk_wp_mul_iv {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a * b, ())) m) :
    wp Γ Q X (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                          args := (Arg.imm a, Arg.var b, ()) } k) m := hk

public theorem vk_wp_or_vv {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a ||| b, ())) m) :
    wp Γ Q X (Expr.let_ { sig := [i64, i64], code := OpCode.or i64,
                          args := (Arg.var a, Arg.var b, ()) } k) m := hk

public theorem vk_wp_shl_vi {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a <<< (b.toNat % 64), ())) m) :
    wp Γ Q X (Expr.let_ { sig := [i64, i64], code := OpCode.shl i64,
                          args := (Arg.var a, Arg.imm b, ()) } k) m := hk

public theorem vk_wp_zext32 {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a : BitVec 32} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a.zeroExtend 64, ())) m) :
    wp Γ Q X (Expr.let_ { sig := [i32], code := OpCode.zext 32 64,
                          args := (Arg.var a, ()) } k) m := hk

public theorem vk_wp_load64 {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a v : BitVec 64} {k : BitVec 64 → Expr Val Cont rs}
    (h : loadVal m i64 a = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (Expr.load i64 (Arg.var a) k) m :=
  ⟨v, h, hk⟩

public theorem vk_wp_load32 {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a : BitVec 64} {v : BitVec 32} {k : BitVec 32 → Expr Val Cont rs}
    (h : loadVal m i32 a = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (Expr.load i32 (Arg.var a) k) m :=
  ⟨v, h, hk⟩

public theorem vk_wp_store64_at {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {p p' v v' : BitVec 64} {k : Expr Val Cont rs}
    (hv : v = v') (hp : p = p') (hok : storeOk m i64 p')
    (hk : wp Γ Q X k (storeMem m i64 p' v')) :
    wp Γ Q X (Expr.store (t := i64) (Arg.var v) (Arg.var p) k) m := by
  subst hv; subst hp; exact ⟨hok, hk⟩

public theorem vk_wp_store64_imm_at {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {p p' v v' : BitVec 64} {k : Expr Val Cont rs}
    (hv : v = v') (hp : p = p') (hok : storeOk m i64 p')
    (hk : wp Γ Q X k (storeMem m i64 p' v')) :
    wp Γ Q X (Expr.store (t := i64) (Arg.imm v) (Arg.var p) k) m := by
  subst hv; subst hp; exact ⟨hok, hk⟩

public theorem vk_wp_call1_v {Γ : Env} {f : Sym} {rs : List Ty} {S : Spec [i64] [i64]}
    {Q : Cont rs} {X : XPost} {m : Mem 64} {a : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hHas : Γ.Has f S) (hPre : S (a, ()) m (fun r m' => wp Γ Q X (k r) m') X) :
    wp Γ Q X (.call (as := [i64]) (bs := [i64]) f (Arg.var a, ()) k) m :=
  wp_call_of_spec (as := [i64]) (bs := [i64]) (Arg.var a, ()) k (hHas _ _ _ _ hPre)

public theorem vk_wp_call4_vvvv {Γ : Env} {f : Sym} {rs : List Ty}
    {S : Spec [i64, i64, i64, i64] [i64]} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a b c d : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hHas : Γ.Has f S) (hPre : S (a, b, c, d, ()) m (fun r m' => wp Γ Q X (k r) m') X) :
    wp Γ Q X (.call (as := [i64, i64, i64, i64]) (bs := [i64]) f
      (Arg.var a, Arg.var b, Arg.var c, Arg.var d, ()) k) m :=
  wp_call_of_spec (as := [i64, i64, i64, i64]) (bs := [i64])
    (Arg.var a, Arg.var b, Arg.var c, Arg.var d, ()) k (hHas _ _ _ _ hPre)

public theorem vk_wp_call5_vvvvv {Γ : Env} {f : Sym} {rs : List Ty}
    {S : Spec [i64, i64, i64, i64, i64] [i64]} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a b c d e : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hHas : Γ.Has f S) (hPre : S (a, b, c, d, e, ()) m (fun r m' => wp Γ Q X (k r) m') X) :
    wp Γ Q X (.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) f
      (Arg.var a, Arg.var b, Arg.var c, Arg.var d, Arg.var e, ()) k) m :=
  wp_call_of_spec (as := [i64, i64, i64, i64, i64]) (bs := [i64])
    (Arg.var a, Arg.var b, Arg.var c, Arg.var d, Arg.var e, ()) k (hHas _ _ _ _ hPre)

public theorem vk_wp_join_id {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {body : Tup Val ts → Expr Val Cont rs} {entry : Tup Cont [ts] → Expr Val Cont rs}
    (P : Tup Val ts → Mem 64 → Prop)
    (hbody : ∀ (st : Tup Val ts) (ml : Mem 64), P st ml → wp Γ Q X (body st) ml)
    (hentry : ∀ J : Cont ts, (∀ st ml, P st ml → J st ml) → wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (.group (sig := [ts]) (fun _ => Blocks.cons body Blocks.nil) entry) m :=
  wp_join_group P (fun _ st ml h => hbody st ml h) hentry

public theorem vk_wp_join_fwd3 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {P : Tup Val [i64, i64, i64] → Mem 64 → Prop} {J : Cont [i64, i64, i64]}
    {entry : Tup Cont [[i64, i64, i64]] → Expr Val Cont rs}
    (hJ : ∀ st ml, P st ml → J st ml)
    (h : ∀ J' : Cont [i64, i64, i64], (∀ st ml, P st ml → J' st ml) →
      wp Γ Q X (entry (J', ())) m) :
    wp Γ Q X (.group (sig := [[i64, i64, i64]])
      (fun _ => Blocks.cons
        (fun p => Expr.jump J (Arg.var p.1, Arg.var p.2.1, Arg.var p.2.2.1, ()))
        Blocks.nil) entry) m :=
  vk_wp_join_id P (fun ⟨a, b, c, ⟨⟩⟩ ml hp => hJ (a, b, c, ()) ml hp) h

public theorem vk_wp_join_fwd7 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {P : Tup Val [i64, i64, i64, i64, i64, i64, i64] → Mem 64 → Prop}
    {J : Cont [i64, i64, i64, i64, i64, i64, i64]}
    {entry : Tup Cont [[i64, i64, i64, i64, i64, i64, i64]] → Expr Val Cont rs}
    (hJ : ∀ st ml, P st ml → J st ml)
    (h : ∀ J' : Cont [i64, i64, i64, i64, i64, i64, i64], (∀ st ml, P st ml → J' st ml) →
      wp Γ Q X (entry (J', ())) m) :
    wp Γ Q X (.group (sig := [[i64, i64, i64, i64, i64, i64, i64]])
      (fun _ => Blocks.cons
        (fun p => Expr.jump J (Arg.var p.1, Arg.var p.2.1, Arg.var p.2.2.1, Arg.var p.2.2.2.1,
          Arg.var p.2.2.2.2.1, Arg.var p.2.2.2.2.2.1, Arg.var p.2.2.2.2.2.2.1, ()))
        Blocks.nil) entry) m :=
  vk_wp_join_id P (fun ⟨a, b, c, d, e, f, g, ⟨⟩⟩ ml hp => hJ (a, b, c, d, e, f, g, ()) ml hp) h

public theorem vk_wp_jnz_eq {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {t e : Expr Val Cont rs}
    (ht : a.val = b.val → wp Γ Q X t m) (he : a.val ≠ b.val → wp Γ Q X e m) :
    wp Γ Q X (Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                          args := (a, b, ()) } fun p => Expr.jnz (Arg.var p.1) t e) m := by
  sym =>
    fsteps_nogrp
    · ftactic => exact ht hc
    · ftactic => exact he hc

public theorem vk_wp_jnz_ne {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {t e : Expr Val Cont rs}
    (ht : a.val ≠ b.val → wp Γ Q X t m) (he : a.val = b.val → wp Γ Q X e m) :
    wp Γ Q X (Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                          args := (a, b, ()) } fun p => Expr.jnz (Arg.var p.1) t e) m := by
  sym =>
    fsteps_nogrp
    · ftactic => exact ht hc
    · ftactic => exact he hc

public theorem vk_wp_jnz_ult {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {t e : Expr Val Cont rs}
    (ht : a.val.toNat < b.val.toNat → wp Γ Q X t m)
    (he : ¬ a.val.toNat < b.val.toNat → wp Γ Q X e m) :
    wp Γ Q X (Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool rfl,
                          args := (a, b, ()) } fun p => Expr.jnz (Arg.var p.1) t e) m := by
  sym =>
    fsteps_nogrp
    · ftactic => exact ht hc
    · ftactic => exact he hc

public theorem vk_wp_jnz_ugt {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {t e : Expr Val Cont rs}
    (ht : b.val.toNat < a.val.toNat → wp Γ Q X t m)
    (he : ¬ b.val.toNat < a.val.toNat → wp Γ Q X e m) :
    wp Γ Q X (Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 Ty.bool rfl,
                          args := (a, b, ()) } fun p => Expr.jnz (Arg.var p.1) t e) m := by
  sym =>
    fsteps_nogrp
    · ftactic => exact ht hc
    · ftactic => exact he hc

public theorem vk_wp_jnz_slt {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {t e : Expr Val Cont rs}
    (ht : a.val.slt b.val = true → wp Γ Q X t m)
    (he : a.val.slt b.val = false → wp Γ Q X e m) :
    wp Γ Q X (Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.slt i64 Ty.bool rfl,
                          args := (a, b, ()) } fun p => Expr.jnz (Arg.var p.1) t e) m := by
  sym =>
    fsteps_nogrp
    · ftactic => exact ht hc
    · ftactic => exact he hc

public theorem vk_wp_jnz_sgt {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {t e : Expr Val Cont rs}
    (ht : b.val.slt a.val = true → wp Γ Q X t m)
    (he : b.val.slt a.val = false → wp Γ Q X e m) :
    wp Γ Q X (Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.sgt i64 Ty.bool rfl,
                          args := (a, b, ()) } fun p => Expr.jnz (Arg.var p.1) t e) m := by
  sym =>
    fsteps_nogrp
    · ftactic => exact ht hc
    · ftactic => exact he hc

public theorem vk_wp_jnz_sle {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {t e : Expr Val Cont rs}
    (ht : a.val.sle b.val = true → wp Γ Q X t m)
    (he : a.val.sle b.val = false → wp Γ Q X e m) :
    wp Γ Q X (Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.sle i64 Ty.bool rfl,
                          args := (a, b, ()) } fun p => Expr.jnz (Arg.var p.1) t e) m := by
  sym =>
    fsteps_nogrp
    · ftactic => exact ht hc
    · ftactic => exact he hc

public theorem vk_wp_jnz_sge {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {t e : Expr Val Cont rs}
    (ht : b.val.sle a.val = true → wp Γ Q X t m)
    (he : b.val.sle a.val = false → wp Γ Q X e m) :
    wp Γ Q X (Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.sge i64 Ty.bool rfl,
                          args := (a, b, ()) } fun p => Expr.jnz (Arg.var p.1) t e) m := by
  sym =>
    fsteps_nogrp
    · ftactic => exact ht hc
    · ftactic => exact he hc

/-! ## 2. `BitVec 64` Arithmetic, Output Store, & Exact Bounds -/

public theorem vk_bv64_ofNat_toNat {n : Nat} (hn : n < 2 ^ 64) :
    (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

public theorem vk_bv64_ofInt_toInt {v : Int} (hv : vkHlrInI64 v) :
    (BitVec.ofInt 64 v).toInt = v :=
  BitVec.toInt_ofInt_eq_self (by decide) hv.1 hv.2

public theorem vk_bv64_ofInt_mul (a b : Int) :
    BitVec.ofInt 64 a * BitVec.ofInt 64 b = BitVec.ofInt 64 (a * b) :=
  (BitVec.ofInt_mul (n := 64) (x := a) (y := b)).symm

public theorem vk_bv64_ofInt_add (a b : Int) :
    BitVec.ofInt 64 a + BitVec.ofInt 64 b = BitVec.ofInt 64 (a + b) :=
  (BitVec.ofInt_add (n := 64) (x := a) (y := b)).symm

public theorem vk_bv64_ofInt_sub (a b : Int) :
    BitVec.ofInt 64 a - BitVec.ofInt 64 b = BitVec.ofInt 64 (a - b) := by
  rw [BitVec.sub_eq_add_neg, ← BitVec.ofInt_neg, vk_bv64_ofInt_add, ← Int.sub_eq_add_neg]

public theorem vk_bv64_ofInt_slt_true {a b : Int} (ha : vkHlrInI64 a) (hb : vkHlrInI64 b) :
    (BitVec.ofInt 64 a).slt (BitVec.ofInt 64 b) = true ↔ a < b := by
  rw [BitVec.slt_iff_toInt_lt, vk_bv64_ofInt_toInt ha, vk_bv64_ofInt_toInt hb]

public theorem vk_bv64_ofInt_slt_false {a b : Int} (ha : vkHlrInI64 a) (hb : vkHlrInI64 b) :
    (BitVec.ofInt 64 a).slt (BitVec.ofInt 64 b) = false ↔ b ≤ a := by
  rw [← Bool.not_eq_true, vk_bv64_ofInt_slt_true ha hb, Int.not_lt]

public theorem vk_bv64_ofInt_eq_iff {a b : Int} (ha : vkHlrInI64 a) (hb : vkHlrInI64 b) :
    BitVec.ofInt 64 a = BitVec.ofInt 64 b ↔ a = b := by
  constructor
  · intro h; have hi := congrArg BitVec.toInt h
    rw [vk_bv64_ofInt_toInt ha, vk_bv64_ofInt_toInt hb] at hi; exact hi
  · intro h; subst h; rfl

public theorem vk_bv64_ofInt_toNat_nonneg {v : Int} (h0 : 0 ≤ v) (hlt : v < 2 ^ 64) :
    (BitVec.ofInt 64 v).toNat = v.toNat := by
  have hN : v.toNat < 2 ^ 64 := Int.ofNat_lt.mp (by rw [Int.toNat_of_nonneg h0]; exact hlt)
  rw [← Int.toNat_of_nonneg h0, BitVec.ofInt_natCast]; exact vk_bv64_ofNat_toNat hN

public theorem vk_bv64_ofInt_neg (a : Int) :
    (0 : BitVec 64) - BitVec.ofInt 64 a = BitVec.ofInt 64 (-a) := by
  rw [show (0 : BitVec 64) = BitVec.ofInt 64 0 from rfl, vk_bv64_ofInt_sub, Int.zero_sub]

private theorem vk_array64_eight_eq (p w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 64) :
    array64 p [w0, w1, w2, w3, w4, w5, w6, w7] =
      (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2 ⋆ cell64 (p + 24#64) w3 ⋆
       cell64 (p + 32#64) w4 ⋆ cell64 (p + 40#64) w5 ⋆ cell64 (p + 48#64) w6 ⋆
       cell64 (p + 56#64) w7) := by
  simp only [array64, sep_emp]; sep_perm!

public theorem vk_store_rayOccOutSlot_cont {p : BitVec 64} (o : VkHlrRayOccOutModel)
    (h0 : o.occluded < 2 ^ 64) (h1 : o.surfKind < 2 ^ 64)
    (h2 : vkHlrInI64 o.coefA) (h3 : vkHlrInI64 o.coefB) (h4 : vkHlrInI64 o.coefC)
    (h5 : o.discNeg < 2 ^ 64) (h6 : o.nRoots < 2 ^ 64) (h7 : o.pad < 2 ^ 64)
    {R : Mem 64 → Prop} {m : Mem 64} {P : Mem 64 → Prop}
    (hm : (VkHlrRayOccOutSlot p ⋆ R) m)
    (hCont :
      let m1 := storeMem m i64 p (BitVec.ofNat 64 o.occluded)
      let m2 := storeMem m1 i64 (p + 8#64) (BitVec.ofNat 64 o.surfKind)
      let m3 := storeMem m2 i64 (p + 16#64) (BitVec.ofInt 64 o.coefA)
      let m4 := storeMem m3 i64 (p + 24#64) (BitVec.ofInt 64 o.coefB)
      let m5 := storeMem m4 i64 (p + 32#64) (BitVec.ofInt 64 o.coefC)
      let m6 := storeMem m5 i64 (p + 40#64) (BitVec.ofNat 64 o.discNeg)
      let m7 := storeMem m6 i64 (p + 48#64) (BitVec.ofNat 64 o.nRoots)
      let m8 := storeMem m7 i64 (p + 56#64) (BitVec.ofNat 64 o.pad)
      storeOk m i64 p → storeOk m1 i64 (p + 8#64) → storeOk m2 i64 (p + 16#64) →
      storeOk m3 i64 (p + 24#64) → storeOk m4 i64 (p + 32#64) → storeOk m5 i64 (p + 40#64) →
      storeOk m6 i64 (p + 48#64) → storeOk m7 i64 (p + 56#64) →
      ∀ (mFin : Mem 64), mFin = m8 → (VkHlrRayOccOutAt p o ⋆ R) mFin → P m) : P m := by
  obtain ⟨ma, mb, hU, hdj, ⟨ws, hlen, harr⟩, hmb⟩ := sep_iff.mp hm
  match ws, hlen, harr with
  | [w0, w1, w2, w3, w4, w5, w6, w7], _, harr =>
    rw [vk_array64_eight_eq] at harr
    have hInit : ((cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2 ⋆
        cell64 (p + 24#64) w3 ⋆ cell64 (p + 32#64) w4 ⋆ cell64 (p + 40#64) w5 ⋆
        cell64 (p + 48#64) w6 ⋆ cell64 (p + 56#64) w7) ⋆ Eq mb) m :=
      sep_iff.mpr ⟨ma, mb, hU, hdj, harr, rfl⟩
    obtain ⟨ok0, hm1⟩ := store_cell64 (BitVec.ofNat 64 o.occluded)
      (fperm% hInit : (cell64 p _ ⋆ _) m)
    obtain ⟨ok1, hm2⟩ := store_cell64 (BitVec.ofNat 64 o.surfKind)
      (fperm% hm1 : (cell64 (p + 8#64) _ ⋆ _) _)
    obtain ⟨ok2, hm3⟩ := store_cell64 (BitVec.ofInt 64 o.coefA)
      (fperm% hm2 : (cell64 (p + 16#64) _ ⋆ _) _)
    obtain ⟨ok3, hm4⟩ := store_cell64 (BitVec.ofInt 64 o.coefB)
      (fperm% hm3 : (cell64 (p + 24#64) _ ⋆ _) _)
    obtain ⟨ok4, hm5⟩ := store_cell64 (BitVec.ofInt 64 o.coefC)
      (fperm% hm4 : (cell64 (p + 32#64) _ ⋆ _) _)
    obtain ⟨ok5, hm6⟩ := store_cell64 (BitVec.ofNat 64 o.discNeg)
      (fperm% hm5 : (cell64 (p + 40#64) _ ⋆ _) _)
    obtain ⟨ok6, hm7⟩ := store_cell64 (BitVec.ofNat 64 o.nRoots)
      (fperm% hm6 : (cell64 (p + 48#64) _ ⋆ _) _)
    obtain ⟨ok7, hm8⟩ := store_cell64 (BitVec.ofNat 64 o.pad)
      (fperm% hm7 : (cell64 (p + 56#64) _ ⋆ _) _)
    let m8 := storeMem (storeMem (storeMem (storeMem (storeMem (storeMem (storeMem (storeMem m
      i64 p (BitVec.ofNat 64 o.occluded)) i64 (p + 8#64) (BitVec.ofNat 64 o.surfKind))
      i64 (p + 16#64) (BitVec.ofInt 64 o.coefA)) i64 (p + 24#64) (BitVec.ofInt 64 o.coefB))
      i64 (p + 32#64) (BitVec.ofInt 64 o.coefC)) i64 (p + 40#64) (BitVec.ofNat 64 o.discNeg))
      i64 (p + 48#64) (BitVec.ofNat 64 o.nRoots)) i64 (p + 56#64) (BitVec.ofNat 64 o.pad)
    obtain ⟨mN, mR', hu', hdj', hCells, hR'⟩ := sep_iff.mp (by
      fperm hm8 : ((cell64 p (BitVec.ofNat 64 o.occluded) ⋆
        cell64 (p + 8#64) (BitVec.ofNat 64 o.surfKind) ⋆
        cell64 (p + 16#64) (BitVec.ofInt 64 o.coefA) ⋆
        cell64 (p + 24#64) (BitVec.ofInt 64 o.coefB) ⋆
        cell64 (p + 32#64) (BitVec.ofInt 64 o.coefC) ⋆
        cell64 (p + 40#64) (BitVec.ofNat 64 o.discNeg) ⋆
        cell64 (p + 48#64) (BitVec.ofNat 64 o.nRoots) ⋆
        cell64 (p + 56#64) (BitVec.ofNat 64 o.pad)) ⋆ Eq mb) m8)
    subst hR'
    have hOut : VkHlrRayOccOutAt p o mN :=
      ⟨h0, h1, h2, h3, h4, h5, h6, h7, by rw [vk_array64_eight_eq]; exact hCells⟩
    exact hCont ok0 ok1 ok2 ok3 ok4 ok5 ok6 ok7 m8 rfl
      (sep_iff.mpr ⟨mN, mb, hu', hdj', hOut, hmb⟩)

public theorem vk_int_mul_bnd {a b A B : Int}
    (ha1 : -A ≤ a) (ha2 : a ≤ A) (hb1 : -B ≤ b) (hb2 : b ≤ B) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    -(A * B) ≤ a * b ∧ a * b ≤ A * B := by
  by_cases ha0 : 0 ≤ a <;> by_cases hb0 : 0 ≤ b
  · exact ⟨by have := Int.mul_nonneg ha0 hb0; have := Int.mul_nonneg hA hB; omega,
           Int.mul_le_mul ha2 hb2 hb0 hA⟩
  · have hnb : 0 ≤ -b := by omega
    have h1 := Int.mul_le_mul ha2 (show -b ≤ B by omega) hnb hA
    have h2 := Int.mul_nonneg ha0 hnb; have h3 := Int.mul_nonneg hA hB
    rw [Int.mul_neg] at h1 h2; omega
  · have hna : 0 ≤ -a := by omega
    have h1 := Int.mul_le_mul (show -a ≤ A by omega) hb2 hb0 hA
    have h2 := Int.mul_nonneg hna hb0; have h3 := Int.mul_nonneg hA hB
    rw [Int.neg_mul] at h1 h2; omega
  · have hna : 0 ≤ -a := by omega
    have hnb : 0 ≤ -b := by omega
    have h1 := Int.mul_le_mul (show -a ≤ A by omega) (show -b ≤ B by omega) hnb hA
    have h2 := Int.mul_nonneg hna hnb; have h3 := Int.mul_nonneg hA hB
    rw [Int.neg_mul_neg] at h1 h2; omega

public theorem vk_occ_local_bounds {r : VkHlrRayOccInModel} {s : VkHlrSurfModel}
    (hOk : VkHlrRayOccOk r s) :
    let sc : Int := (s.frameScale : Int)
    let rx := r.ox - s.cx; let ry := r.oy - s.cy; let rz := r.oz - s.cz
    let oxl := rx * s.ux + ry * s.uy + rz * s.uz
    let oyl := rx * s.vx + ry * s.vy + rz * s.vz
    let ozl := rx * s.wx + ry * s.wy + rz * s.wz
    let dxl := r.dx * s.ux + r.dy * s.uy + r.dz * s.uz
    let dyl := r.dx * s.vx + r.dy * s.vy + r.dz * s.vz
    let dzl := r.dx * s.wx + r.dy * s.wy + r.dz * s.wz
    (-(524288 : Int) ≤ oxl ∧ oxl ≤ 524288 ∧
     -(524288 : Int) ≤ oyl ∧ oyl ≤ 524288 ∧
     -(524288 : Int) ≤ ozl ∧ ozl ≤ 524288 ∧
     -(16384 : Int) ≤ dxl ∧ dxl ≤ 16384 ∧
     -(16384 : Int) ≤ dyl ∧ dyl ≤ 16384 ∧
     -(16384 : Int) ≤ dzl ∧ dzl ≤ 16384 ∧
     0 ≤ sc * s.r1 ∧ sc * s.r1 ≤ 16384 ∧
     0 ≤ sc * s.r2 ∧ sc * s.r2 ≤ 16384 ∧
     0 ≤ s.r1 * s.r1 ∧ s.r1 * s.r1 ≤ 65536 ∧
     0 ≤ s.r2 * s.r2 ∧ s.r2 * s.r2 ≤ 65536) := by
  rcases hOk with ⟨hSV, hox1, hox2, hoy1, hoy2, hoz1, hoz2, hdx1, hdx2, hdy1, hdy2, hdz1, hdz2, _⟩
  rcases hSV with ⟨_, _, hs1, hs2, hcx1, hcx2, hcy1, hcy2, hcz1, hcz2,
    hux1, hux2, huy1, huy2, huz1, huz2, hvx1, hvx2, hvy1, hvy2, hvz1, hvz2,
    hwx1, hwx2, hwy1, hwy2, hwz1, hwz2, hr1a, hr1b, hr2a, hr2b, _⟩
  unfold vkHlrV2CoordBound vkHlrV2DirBound vkHlrV2ScaleMax vkHlrV2RadMax at *
  have hrx1 : -(2048 : Int) ≤ r.ox - s.cx := by omega
  have hrx2 : r.ox - s.cx ≤ 2048 := by omega
  have hry1 : -(2048 : Int) ≤ r.oy - s.cy := by omega
  have hry2 : r.oy - s.cy ≤ 2048 := by omega
  have hrz1 : -(2048 : Int) ≤ r.oz - s.cz := by omega
  have hrz2 : r.oz - s.cz ≤ 2048 := by omega
  have h1 := vk_int_mul_bnd hrx1 hrx2 hux1 hux2 (by decide) (by decide)
  have h2 := vk_int_mul_bnd hry1 hry2 huy1 huy2 (by decide) (by decide)
  have h3 := vk_int_mul_bnd hrz1 hrz2 huz1 huz2 (by decide) (by decide)
  have h4 := vk_int_mul_bnd hrx1 hrx2 hvx1 hvx2 (by decide) (by decide)
  have h5 := vk_int_mul_bnd hry1 hry2 hvy1 hvy2 (by decide) (by decide)
  have h6 := vk_int_mul_bnd hrz1 hrz2 hvz1 hvz2 (by decide) (by decide)
  have h7 := vk_int_mul_bnd hrx1 hrx2 hwx1 hwx2 (by decide) (by decide)
  have h8 := vk_int_mul_bnd hry1 hry2 hwy1 hwy2 (by decide) (by decide)
  have h9 := vk_int_mul_bnd hrz1 hrz2 hwz1 hwz2 (by decide) (by decide)
  have h10 := vk_int_mul_bnd hdx1 hdx2 hux1 hux2 (by decide) (by decide)
  have h11 := vk_int_mul_bnd hdy1 hdy2 huy1 huy2 (by decide) (by decide)
  have h12 := vk_int_mul_bnd hdz1 hdz2 huz1 huz2 (by decide) (by decide)
  have h13 := vk_int_mul_bnd hdx1 hdx2 hvx1 hvx2 (by decide) (by decide)
  have h14 := vk_int_mul_bnd hdy1 hdy2 hvy1 hvy2 (by decide) (by decide)
  have h15 := vk_int_mul_bnd hdz1 hdz2 hvz1 hvz2 (by decide) (by decide)
  have h16 := vk_int_mul_bnd hdx1 hdx2 hwx1 hwx2 (by decide) (by decide)
  have h17 := vk_int_mul_bnd hdy1 hdy2 hwy1 hwy2 (by decide) (by decide)
  have h18 := vk_int_mul_bnd hdz1 hdz2 hwz1 hwz2 (by decide) (by decide)
  have hsr1 := Int.mul_le_mul (show (s.frameScale : Int) ≤ 64 by omega) hr1b hr1a (by decide)
  have hsr2 := Int.mul_le_mul (show (s.frameScale : Int) ≤ 64 by omega) hr2b hr2a (by decide)
  have hsr10 := Int.mul_nonneg (show (0 : Int) ≤ (s.frameScale : Int) by omega) hr1a
  have hsr20 := Int.mul_nonneg (show (0 : Int) ≤ (s.frameScale : Int) by omega) hr2a
  have hr12 := Int.mul_le_mul hr1b hr1b hr1a (by decide)
  have hr22 := Int.mul_le_mul hr2b hr2b hr2a (by decide)
  have hr120 := Int.mul_nonneg hr1a hr1a
  have hr220 := Int.mul_nonneg hr2a hr2a
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, by omega, by omega, by omega,
    hsr10, hsr1, hsr20, hsr2, hr120, hr12, hr220, hr22⟩

public theorem vk_occ_coef_bounds {r : VkHlrRayOccInModel} {s : VkHlrSurfModel}
    (hOk : VkHlrRayOccOk r s) :
    let sc : Int := (s.frameScale : Int)
    let rx := r.ox - s.cx; let ry := r.oy - s.cy; let rz := r.oz - s.cz
    let oxl := rx * s.ux + ry * s.uy + rz * s.uz
    let oyl := rx * s.vx + ry * s.vy + rz * s.vz
    let cIn : Int := oxl * oxl + oyl * oyl - (sc * (s.r1 - s.r2)) * (sc * (s.r1 - s.r2))
    let o := vkHlrComputeRayOcc r s
    (-(2 ^ 60 : Int) ≤ o.coefA ∧ o.coefA ≤ 2 ^ 60) ∧
    (-(2 ^ 60 : Int) ≤ o.coefB ∧ o.coefB ≤ 2 ^ 60) ∧
    (-(2 ^ 60 : Int) ≤ o.coefC ∧ o.coefC ≤ 2 ^ 60) ∧
    (-(2 ^ 60 : Int) ≤ cIn ∧ cIn ≤ 2 ^ 60) := by
  have hLB := vk_occ_local_bounds hOk
  dsimp only at hLB
  rcases hLB with ⟨hox1, hox2, hoy1, hoy2, hoz1, hoz2, hdx1, hdx2, hdy1, hdy2, hdz1, hdz2, _⟩
  rcases hOk.1 with ⟨_, _, hs1N, hs2N, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hr1a, hr1b, hr2a, hr2b, _⟩
  unfold vkHlrV2ScaleMax at hs2N
  unfold vkHlrV2RadMax at hr1b hr2b
  have hs1 : 1 ≤ (s.frameScale : Int) := by omega
  have hs2 : (s.frameScale : Int) ≤ 64 := by omega
  let sc : Int := (s.frameScale : Int)
  let rx := r.ox - s.cx; let ry := r.oy - s.cy; let rz := r.oz - s.cz
  let oxl := rx * s.ux + ry * s.uy + rz * s.uz
  let oyl := rx * s.vx + ry * s.vy + rz * s.vz
  let ozl := rx * s.wx + ry * s.wy + rz * s.wz
  let dxl := r.dx * s.ux + r.dy * s.uy + r.dz * s.uz
  let dyl := r.dx * s.vx + r.dy * s.vy + r.dz * s.vz
  let dzl := r.dx * s.wx + r.dy * s.wy + r.dz * s.wz
  change -(524288 : Int) ≤ oxl at hox1; change oxl ≤ 524288 at hox2
  change -(524288 : Int) ≤ oyl at hoy1; change oyl ≤ 524288 at hoy2
  change -(524288 : Int) ≤ ozl at hoz1; change ozl ≤ 524288 at hoz2
  change -(16384 : Int) ≤ dxl at hdx1; change dxl ≤ 16384 at hdx2
  change -(16384 : Int) ≤ dyl at hdy1; change dyl ≤ 16384 at hdy2
  change -(16384 : Int) ≤ dzl at hdz1; change dzl ≤ 16384 at hdz2
  have hdxx := vk_int_mul_bnd hdx1 hdx2 hdx1 hdx2 (by decide) (by decide)
  have hdyy := vk_int_mul_bnd hdy1 hdy2 hdy1 hdy2 (by decide) (by decide)
  have hdzz := vk_int_mul_bnd hdz1 hdz2 hdz1 hdz2 (by decide) (by decide)
  have hoxx := vk_int_mul_bnd hox1 hox2 hox1 hox2 (by decide) (by decide)
  have hoyy := vk_int_mul_bnd hoy1 hoy2 hoy1 hoy2 (by decide) (by decide)
  have hozz := vk_int_mul_bnd hoz1 hoz2 hoz1 hoz2 (by decide) (by decide)
  have hodx := vk_int_mul_bnd hox1 hox2 hdx1 hdx2 (by decide) (by decide)
  have hody := vk_int_mul_bnd hoy1 hoy2 hdy1 hdy2 (by decide) (by decide)
  have hodz := vk_int_mul_bnd hoz1 hoz2 hdz1 hdz2 (by decide) (by decide)
  have hr12 := vk_int_mul_bnd (a := s.r1) (b := s.r1) (A := 256) (B := 256)
    (by omega) hr1b (by omega) hr1b (by decide) (by decide)
  have hr22 := vk_int_mul_bnd (a := s.r2) (b := s.r2) (A := 256) (B := 256)
    (by omega) hr2b (by omega) hr2b (by decide) (by decide)
  have hsr1 := vk_int_mul_bnd (a := sc) (b := s.r1) (A := 64) (B := 256)
    (by omega) hs2 (by omega) hr1b (by decide) (by decide)
  have hsr12 := vk_int_mul_bnd hsr1.1 hsr1.2 hsr1.1 hsr1.2 (by decide) (by decide)
  have hsrO := vk_int_mul_bnd (a := sc) (b := s.r1 + s.r2) (A := 64) (B := 512)
    (by omega) hs2 (by omega) (by omega) (by decide) (by decide)
  have hsrO2 := vk_int_mul_bnd hsrO.1 hsrO.2 hsrO.1 hsrO.2 (by decide) (by decide)
  have hsrI := vk_int_mul_bnd (a := sc) (b := s.r1 - s.r2) (A := 64) (B := 256)
    (by omega) hs2 (by omega) (by omega) (by decide) (by decide)
  have hsrI2 := vk_int_mul_bnd hsrI.1 hsrI.2 hsrI.1 hsrI.2 (by decide) (by decide)
  have hcA1 := vk_int_mul_bnd hr22.1 hr22.2 (a := s.r2 * s.r2) (b := dxl * dxl + dyl * dyl)
    (A := 256 * 256) (B := 2 * (16384 * 16384)) (by omega) (by omega) (by decide) (by decide)
  have hcA2 := vk_int_mul_bnd hr12.1 hr12.2 (a := s.r1 * s.r1) (b := dzl * dzl)
    (A := 256 * 256) (B := 16384 * 16384) (by omega) (by omega) (by decide) (by decide)
  have hcB1 := vk_int_mul_bnd hr22.1 hr22.2 (a := s.r2 * s.r2) (b := oxl * dxl + oyl * dyl)
    (A := 256 * 256) (B := 2 * (524288 * 16384)) (by omega) (by omega) (by decide) (by decide)
  have hcB2 := vk_int_mul_bnd hr12.1 hr12.2 (a := s.r1 * s.r1) (b := ozl * dzl)
    (A := 256 * 256) (B := 524288 * 16384) (by omega) (by omega) (by decide) (by decide)
  have hcC1 := vk_int_mul_bnd hr22.1 hr22.2 (a := s.r2 * s.r2) (b := oxl * oxl + oyl * oyl)
    (A := 256 * 256) (B := 2 * (524288 * 524288)) (by omega) (by omega) (by decide) (by decide)
  have hcC2 := vk_int_mul_bnd hr12.1 hr12.2 (a := s.r1 * s.r1) (b := ozl * ozl)
    (A := 256 * 256) (B := 524288 * 524288) (by omega) (by omega) (by decide) (by decide)
  dsimp only [sc, rx, ry, rz, oxl, oyl, ozl, dxl, dyl, dzl] at *
  dsimp only [vkHlrComputeRayOcc]
  by_cases h0 : s.kind = vkHlrSurfPlane
  · simp only [h0, ↓reduceIte]
    exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  · simp only [h0, ↓reduceIte]
    by_cases h1 : s.kind = vkHlrSurfCylinder
    · simp only [h1, ↓reduceIte]
      exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
    · simp only [h1, ↓reduceIte]
      by_cases h2 : s.kind = vkHlrSurfCone
      · simp only [h2, ↓reduceIte]
        exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega,
          by omega⟩⟩
      · simp only [h2, ↓reduceIte]
        by_cases h3 : s.kind = vkHlrSurfSphere
        · simp only [h3, ↓reduceIte]
          exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega,
            by omega⟩⟩
        · simp only [h3, ↓reduceIte]
          exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega,
            by omega⟩⟩

public theorem vk_occ_qrc_le2 (a b c d e : Nat) : vkHlrQuadRootCount a b c d e ≤ 2 := by
  have hCap : ∀ n : Nat, (if n > 2 then 2 else n) ≤ 2 := fun n => by split <;> omega
  unfold vkHlrQuadRootCount; dsimp only
  split
  · split <;> omega
  · exact hCap _

public theorem vk_occ_upward_le2 (a b c : Int) (p1 q1 c1 p2 q2 c2 e : Nat) :
    (vkHlrUpwardQuadRoots a b c p1 q1 c1 p2 q2 c2 e).1 ≤ 1 ∧
    (vkHlrUpwardQuadRoots a b c p1 q1 c1 p2 q2 c2 e).2 ≤ 2 := by
  unfold vkHlrUpwardQuadRoots; dsimp only
  by_cases h : c > 0 ∧ b * b < 4 * a * c
  · rw [ite_eq_left h]; simp only [ne_eq, Nat.one_ne_zero, not_false_eq_true, ↓reduceIte]
    exact ⟨by omega, by omega⟩
  · rw [ite_eq_right h]; simp only [ne_eq, not_true_eq_false, ↓reduceIte]
    exact ⟨by omega, vk_occ_qrc_le2 _ _ _ _ _⟩

public theorem vk_occ_out_bounds (r : VkHlrRayOccInModel) (s : VkHlrSurfModel) :
    let o := vkHlrComputeRayOcc r s
    o.occluded < 2 ^ 64 ∧ o.discNeg < 2 ^ 64 ∧ o.nRoots < 2 ^ 64 := by
  have h3 : ∀ (t : Nat × Nat × Nat), t.1 ≤ 1 ∧ t.2.1 ≤ 1 ∧ t.2.2 ≤ 2 →
      t.1 < 2 ^ 64 ∧ t.2.1 < 2 ^ 64 ∧ t.2.2 < 2 ^ 64 := fun _ ⟨h1, h2, h3⟩ => by omega
  have hPair : ∀ (n1 n2 : Nat), n1 ≤ 2 → n2 ≤ 2 →
      let nr := if n1 > 0 then n1 else n2
      (if nr > 0 then 1 else 0, 0, nr).1 ≤ 1 ∧
      (if nr > 0 then 1 else 0, 0, nr).2.1 ≤ 1 ∧
      (if nr > 0 then 1 else 0, 0, nr).2.2 ≤ 2 := fun n1 n2 h1 h2 => by
    dsimp only; split <;> (try split) <;> omega
  have hIte3 : ∀ (P : Prop) [Decidable P] (t1 t2 : Nat × Nat × Nat),
      (t1.1 ≤ 1 ∧ t1.2.1 ≤ 1 ∧ t1.2.2 ≤ 2) → (t2.1 ≤ 1 ∧ t2.2.1 ≤ 1 ∧ t2.2.2 ≤ 2) →
      (if P then t1 else t2).1 ≤ 1 ∧ (if P then t1 else t2).2.1 ≤ 1 ∧
      (if P then t1 else t2).2.2 ≤ 2 := fun P _ t1 t2 h1 h2 => by
    by_cases hP : P
    · rw [ite_eq_left hP]; exact h1
    · rw [ite_eq_right hP]; exact h2
  have hZ : (0, 0, 0).1 ≤ 1 ∧ (0, 0, 0).2.1 ≤ 1 ∧ (0, 0, 0).2.2 ≤ 2 := by decide
  have hD : (0, 1, 0).1 ≤ 1 ∧ (0, 1, 0).2.1 ≤ 1 ∧ (0, 1, 0).2.2 ≤ 2 := by decide
  have h1 : (1, 0, 1).1 ≤ 1 ∧ (1, 0, 1).2.1 ≤ 1 ∧ (1, 0, 1).2.2 ≤ 2 := by decide
  dsimp only [vkHlrComputeRayOcc]
  apply h3
  apply hIte3; exact hD
  apply hIte3
  · apply hIte3; exact hD
    apply hIte3
    · apply hIte3
      · apply hIte3; exact h1; exact hZ
      · exact hZ
    · apply hIte3
      · exact hPair _ _ (vk_occ_upward_le2 _ _ _ _ _ _ _ _ _ _).2
          (vk_occ_upward_le2 _ _ _ _ _ _ _ _ _ _).2
      · exact hZ
  · apply hIte3
    · apply hIte3
      · apply hIte3; exact h1; exact hZ
      · apply hIte3
        · apply hIte3; exact h1; exact hZ
        · exact hZ
    · have hUp3 : ∀ (u : Nat × Nat), u.1 ≤ 1 ∧ u.2 ≤ 2 →
          (if u.2 > 0 then 1 else 0, u.1, u.2).1 ≤ 1 ∧
          (if u.2 > 0 then 1 else 0, u.1, u.2).2.1 ≤ 1 ∧
          (if u.2 > 0 then 1 else 0, u.1, u.2).2.2 ≤ 2 := fun u ⟨h1, h2⟩ => by
        dsimp only; split <;> omega
      exact hUp3 _ (vk_occ_upward_le2 _ _ _ _ _ _ _ _ _ _)

public theorem vk_occ_clip_bounds {ozl dzl ezLo ezHi : Int} {tNum tDen effSlab : Nat}
    (hoz : -(524288 : Int) ≤ ozl ∧ ozl ≤ 524288)
    (hdz : -(16384 : Int) ≤ dzl ∧ dzl ≤ 16384)
    (htn : 1 ≤ tNum ∧ tNum ≤ 4096) (htd : 1 ≤ tDen ∧ tDen ≤ 64)
    (hez1 : -(524288 : Int) ≤ ezLo ∧ ezLo ≤ 524288)
    (hez2 : -(524288 : Int) ≤ ezHi ∧ ezHi ≤ 524288) :
    let c := vkHlrClipInterval ozl dzl tNum tDen effSlab ezLo ezHi
    c.2.1 ≤ 2 ^ 24 ∧ c.2.2.1 ≤ 2 ^ 24 ∧ c.2.2.2.1 ≤ 1 ∧
    c.2.2.2.2.1 ≤ 2 ^ 24 ∧ c.2.2.2.2.2.1 ≤ 2 ^ 24 ∧
    c.2.2.2.2.2.2.1 ≤ 1 ∧ c.2.2.2.2.2.2.2 ≤ 1 := by
  have hPost : ∀ (em : Bool) (pa qa acl pb qb bcl : Nat),
      pa ≤ 2 ^ 24 → qa ≤ 2 ^ 24 → acl ≤ 1 → pb ≤ 2 ^ 24 → qb ≤ 2 ^ 24 → bcl ≤ 1 →
      let r := if em = true then (true, pa, qa, acl, pb, qb, bcl, 0)
        else if pa * qb > pb * qa then (true, pa, qa, acl, pb, qb, bcl, 0)
        else if pa * qb = pb * qa then
          if acl ≠ 0 ∧ bcl ≠ 0 then (false, pa, qa, acl, pb, qb, bcl, 1)
          else (true, pa, qa, acl, pb, qb, bcl, 0)
        else (false, pa, qa, acl, pb, qb, bcl, 0)
      r.2.1 ≤ 2 ^ 24 ∧ r.2.2.1 ≤ 2 ^ 24 ∧ r.2.2.2.1 ≤ 1 ∧
      r.2.2.2.2.1 ≤ 2 ^ 24 ∧ r.2.2.2.2.2.1 ≤ 2 ^ 24 ∧
      r.2.2.2.2.2.2.1 ≤ 1 ∧ r.2.2.2.2.2.2.2 ≤ 1 :=
    fun em pa qa acl pb qb bcl h1 h2 h3 h4 h5 h6 => by
      dsimp only; cases em
      · simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases hg : pa * qb > pb * qa
        · simp only [hg, ↓reduceIte]; omega
        · simp only [hg, ↓reduceIte]
          by_cases he : pa * qb = pb * qa
          · simp only [he, ↓reduceIte]; split <;> (dsimp only; omega)
          · simp only [he, ↓reduceIte]; omega
      · simp only [↓reduceIte]; omega
  unfold vkHlrClipInterval
  by_cases h0 : effSlab = 0
  · simp only [h0, ↓reduceIte]; omega
  · simp only [h0, ↓reduceIte]
    by_cases h1 : ezLo > ezHi
    · simp only [h1, ↓reduceIte]; omega
    · simp only [h1, ↓reduceIte]
      by_cases h2 : dzl = 0
      · simp only [h2, ↓reduceIte]; omega
      · simp only [h2, ↓reduceIte]
        by_cases h3 : dzl > 0
        · simp only [h3, ↓reduceIte]
          by_cases h4 : ezLo > ozl <;> by_cases h5 : ezHi ≤ ozl <;> simp only [h4, h5, ↓reduceIte]
          · exact hPost true _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by
              omega)
          · by_cases h6 : (ezHi - ozl).toNat * tDen < tNum * dzl.toNat <;>
              simp only [h6, ↓reduceIte] <;>
              exact hPost false _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)
                (by omega)
          · exact hPost true _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by
              omega)
          · by_cases h6 : (ezHi - ozl).toNat * tDen < tNum * dzl.toNat <;>
              simp only [h6, ↓reduceIte] <;>
              exact hPost false _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)
                (by omega)
        · simp only [h3, ↓reduceIte]
          by_cases h4 : ozl > ezHi <;> by_cases h5 : ozl ≤ ezLo <;> simp only [h4, h5, ↓reduceIte]
          · exact hPost true _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by
              omega)
          · by_cases h6 : (ozl - ezLo).toNat * tDen < tNum * (-dzl).toNat <;>
              simp only [h6, ↓reduceIte] <;>
              exact hPost false _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)
                (by omega)
          · exact hPost true _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by
              omega)
          · by_cases h6 : (ozl - ezLo).toNat * tDen < tNum * (-dzl).toNat <;>
              simp only [h6, ↓reduceIte] <;>
              exact hPost false _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)
                (by omega)

/-! ## 3. Reusable Sub-Block WP Lemmas (`vavb`, `abs`, `cmp_cl`, `torus_slice_quad`) -/

public theorem vk_occ_vavb_flags_bv (va vb : Nat) (hva : va ≤ 1) (hvb : vb ≤ 1) :
    BitVec.ofNat 64 va ||| (BitVec.ofNat 64 vb <<< ((1 : BitVec 64).toNat % 64)) =
      BitVec.ofNat 64 (va ||| (vb <<< 1)) := by
  rcases (show va = 0 ∨ va = 1 by omega) with rfl | rfl <;>
    rcases (show vb = 0 ∨ vb = 1 by omega) with rfl | rfl <;> decide

public theorem vk_occ_abcl_flags_bv (acl bcl aEqB : Nat)
    (ha : acl ≤ 1) (hb : bcl ≤ 1) (he : aEqB ≤ 1) :
    BitVec.ofNat 64 acl ||| (BitVec.ofNat 64 bcl <<< ((1 : BitVec 64).toNat % 64)) |||
      (BitVec.ofNat 64 aEqB <<< ((2 : BitVec 64).toNat % 64)) =
    BitVec.ofNat 64 (acl ||| (bcl <<< 1) ||| (aEqB <<< 2)) := by
  rcases (show acl = 0 ∨ acl = 1 by omega) with rfl | rfl <;>
    rcases (show bcl = 0 ∨ bcl = 1 by omega) with rfl | rfl <;>
    rcases (show aEqB = 0 ∨ aEqB = 1 by omega) with rfl | rfl <;> decide

public theorem vk_occ_vavb_wp {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    (hCmp : Γ.Has "brep_vkhlr_cmp_mul_u64" brepVkHlrCmpMulU64Spec)
    {ap bp : Int} {pa qa pb qb : Nat}
    (hap1 : 1 ≤ ap) (hap2 : ap ≤ 2 ^ 60) (hbp : -(2 ^ 60 : Int) ≤ bp ∧ bp ≤ 2 ^ 60)
    (hpa : pa ≤ 2 ^ 24) (hqa : qa ≤ 2 ^ 24) (hpb : pb ≤ 2 ^ 24) (hqb : qb ≤ 2 ^ 24)
    {body : Tup Val [i64, i64] → Expr Val Cont rs}
    (hk :
      let va : Nat := if bp < 0 ∧ pa * (2 * ap.toNat) < (-bp).toNat * qa then 1 else 0
      let vb : Nat := if bp < 0 then (if (-bp).toNat * qb < pb * (2 * ap.toNat) then 1 else 0)
                      else (if pb > 0 ∨ bp > 0 then 1 else 0)
      wp Γ Q X (body (BitVec.ofNat 64 va, BitVec.ofNat 64 vb, ())) m) :
    wp Γ Q X
      (Expr.group (sig := [[i64, i64]]) (fun _ => Blocks.cons body Blocks.nil) fun Js =>
        Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.slt i64 Ty.bool rfl,
                    args := (Arg.var (BitVec.ofInt 64 bp), Arg.imm 0, ()) } fun p =>
        Expr.jnz (Arg.var p.1)
          (Expr.let_ { sig := [i64, i64], code := OpCode.sub i64,
                       args := (Arg.imm 0, Arg.var (BitVec.ofInt 64 bp), ()) } fun nb =>
           Expr.group (sig := [[i64]]) (fun _ => Blocks.cons (fun pva =>
             Expr.group (sig := [[i64]]) (fun _ => Blocks.cons (fun pvb =>
               Expr.jump Js.1 (Arg.var pva.1, Arg.var pvb.1, ())) Blocks.nil) fun Jb =>
             Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                         args := (Arg.imm 2, Arg.var (BitVec.ofInt 64 ap), ()) } fun t2a =>
             Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "brep_vkhlr_cmp_mul_u64"
               (Arg.var nb.1, Arg.var (BitVec.ofNat 64 qb), Arg.var (BitVec.ofNat 64 pb),
                Arg.var t2a.1, ()) fun cr =>
             Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                         args := (Arg.var cr.1, Arg.imm 1, ()) } fun c1 =>
             Expr.jnz (Arg.var c1.1) (Expr.jump Jb.1 (Arg.imm 1, ()))
               (Expr.jump Jb.1 (Arg.imm 0, ())))
             Blocks.nil) fun Ja =>
           Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                       args := (Arg.imm 2, Arg.var (BitVec.ofInt 64 ap), ()) } fun t2a =>
           Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "brep_vkhlr_cmp_mul_u64"
             (Arg.var (BitVec.ofNat 64 pa), Arg.var t2a.1, Arg.var nb.1,
              Arg.var (BitVec.ofNat 64 qa), ()) fun cr =>
           Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                       args := (Arg.var cr.1, Arg.imm 1, ()) } fun c1 =>
           Expr.jnz (Arg.var c1.1) (Expr.jump Ja.1 (Arg.imm 1, ()))
             (Expr.jump Ja.1 (Arg.imm 0, ())))
          (Expr.group (sig := [[i64]]) (fun _ => Blocks.cons (fun pvb =>
             Expr.jump Js.1 (Arg.imm 0, Arg.var pvb.1, ())) Blocks.nil) fun Jb =>
           Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 Ty.bool rfl,
                       args := (Arg.var (BitVec.ofNat 64 pb), Arg.imm 0, ()) } fun cp =>
           Expr.jnz (Arg.var cp.1) (Expr.jump Jb.1 (Arg.imm 1, ()))
             (Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.sgt i64 Ty.bool rfl,
                          args := (Arg.var (BitVec.ofInt 64 bp), Arg.imm 0, ()) } fun cb =>
              Expr.jnz (Arg.var cb.1) (Expr.jump Jb.1 (Arg.imm 1, ()))
                (Expr.jump Jb.1 (Arg.imm 0, ()))))) m := by
  let va : Nat := if bp < 0 ∧ pa * (2 * ap.toNat) < (-bp).toNat * qa then 1 else 0
  let vb : Nat := if bp < 0 then (if (-bp).toNat * qb < pb * (2 * ap.toNat) then 1 else 0)
                  else (if pb > 0 ∨ bp > 0 then 1 else 0)
  have h0I : (0 : BitVec 64) = BitVec.ofInt 64 0 := rfl
  have h2aToNat : ((2 : BitVec 64) * BitVec.ofInt 64 ap).toNat = 2 * ap.toNat := by
    rw [show (2 : BitVec 64) = BitVec.ofInt 64 2 from rfl, vk_bv64_ofInt_mul,
      vk_bv64_ofInt_toNat_nonneg (by omega) (by omega)]; omega
  apply vk_wp_join_id (ts := [i64, i64])
    (P := fun (vaBv, vbBv, ()) m' =>
      m = m' ∧ vaBv = BitVec.ofNat 64 va ∧ vbBv = BitVec.ofNat 64 vb)
  · rintro ⟨vaBv, vbBv, ⟨⟩⟩ m' ⟨rfl, rfl, rfl⟩; exact hk
  · intro Js hJs
    apply vk_wp_jnz_slt
    · intro hNeg'; dsimp only [Arg.val] at hNeg'; rw [h0I] at hNeg'
      have hNeg : bp < 0 :=
        (vk_bv64_ofInt_slt_true ⟨by omega, by omega⟩ ⟨by decide, by decide⟩).mp hNeg'
      have hnbToNat : ((0 : BitVec 64) - BitVec.ofInt 64 bp).toNat = (-bp).toNat := by
        rw [vk_bv64_ofInt_neg, vk_bv64_ofInt_toNat_nonneg (by omega) (by omega)]
      apply vk_wp_sub_iv
      apply vk_wp_join_id (ts := [i64])
        (P := fun (vaBv, ()) m' => m = m' ∧ vaBv = BitVec.ofNat 64 va)
      · rintro ⟨vaBv, ⟨⟩⟩ m' ⟨rfl, rfl⟩
        apply vk_wp_join_id (ts := [i64])
          (P := fun (vbBv, ()) m'' => m = m'' ∧ vbBv = BitVec.ofNat 64 vb)
        · rintro ⟨vbBv, ⟨⟩⟩ m'' ⟨rfl, rfl⟩; exact hJs _ m ⟨rfl, rfl, rfl⟩
        · intro Jb hJb
          apply vk_wp_mul_iv; apply vk_wp_call4_vvvv hCmp; dsimp only [brepVkHlrCmpMulU64Spec]
          rw [hnbToNat, h2aToNat, vk_bv64_ofNat_toNat (by omega), vk_bv64_ofNat_toNat (by omega)]
          apply vk_wp_jnz_eq
          · intro h1; dsimp only [Arg.val] at h1
            have hlt : (-bp).toNat * qb < pb * (2 * ap.toNat) :=
              Classical.byContradiction fun hn => by
                unfold vkHlrCmpMulNat at h1; rw [ite_eq_right hn] at h1
                split at h1 <;> exact absurd h1 (by decide)
            apply hJb _ m; refine ⟨rfl, ?_⟩
            dsimp only [vb, vals, Arg.val]; rw [ite_eq_left hNeg, ite_eq_left hlt]; rfl
          · intro hne; dsimp only [Arg.val] at hne
            have hnl : ¬ (-bp).toNat * qb < pb * (2 * ap.toNat) := fun hl => by
              unfold vkHlrCmpMulNat at hne; rw [ite_eq_left hl] at hne; exact hne rfl
            apply hJb _ m; refine ⟨rfl, ?_⟩
            dsimp only [vb, vals, Arg.val]; rw [ite_eq_left hNeg, ite_eq_right hnl]; rfl
      · intro Ja hJa
        apply vk_wp_mul_iv; apply vk_wp_call4_vvvv hCmp; dsimp only [brepVkHlrCmpMulU64Spec]
        rw [hnbToNat, h2aToNat, vk_bv64_ofNat_toNat (by omega), vk_bv64_ofNat_toNat (by omega)]
        apply vk_wp_jnz_eq
        · intro h1; dsimp only [Arg.val] at h1
          have hlt : pa * (2 * ap.toNat) < (-bp).toNat * qa :=
            Classical.byContradiction fun hn => by
              unfold vkHlrCmpMulNat at h1; rw [ite_eq_right hn] at h1
              split at h1 <;> exact absurd h1 (by decide)
          apply hJa _ m; refine ⟨rfl, ?_⟩
          dsimp only [va, vals, Arg.val]; rw [ite_eq_left ⟨hNeg, hlt⟩]; rfl
        · intro hne; dsimp only [Arg.val] at hne
          have hnl : ¬ pa * (2 * ap.toNat) < (-bp).toNat * qa := fun hl => by
            unfold vkHlrCmpMulNat at hne; rw [ite_eq_left hl] at hne; exact hne rfl
          apply hJa _ m; refine ⟨rfl, ?_⟩
          dsimp only [va, vals, Arg.val]; rw [ite_eq_right (fun ⟨_, h⟩ => hnl h)]; rfl
    · intro hNonneg'; dsimp only [Arg.val] at hNonneg'; rw [h0I] at hNonneg'
      have hNonneg : 0 ≤ bp :=
        (vk_bv64_ofInt_slt_false ⟨by omega, by omega⟩ ⟨by decide, by decide⟩).mp hNonneg'
      have hNotNeg : ¬ bp < 0 := by omega
      have hva0 : va = 0 := by dsimp only [va]; rw [ite_eq_right (fun ⟨h, _⟩ => hNotNeg h)]
      apply vk_wp_join_id (ts := [i64])
        (P := fun (vbBv, ()) m' => m = m' ∧ vbBv = BitVec.ofNat 64 vb)
      · rintro ⟨vbBv, ⟨⟩⟩ m' ⟨rfl, rfl⟩; exact hJs _ m ⟨rfl, by rw [hva0]; rfl, rfl⟩
      · intro Jb hJb
        apply vk_wp_jnz_ugt
        · intro hpbPos'; dsimp only [Arg.val] at hpbPos'
          rw [vk_bv64_ofNat_toNat (by omega), show (0 : BitVec 64).toNat = 0 from rfl] at hpbPos'
          apply hJb _ m; refine ⟨rfl, ?_⟩
          dsimp only [vb, vals, Arg.val]
          rw [ite_eq_right hNotNeg, ite_eq_left (Or.inl hpbPos')]; rfl
        · intro hpb0'; dsimp only [Arg.val] at hpb0'
          rw [vk_bv64_ofNat_toNat (by omega), show (0 : BitVec 64).toNat = 0 from rfl] at hpb0'
          apply vk_wp_jnz_sgt
          · intro hbpPos'; dsimp only [Arg.val] at hbpPos'; rw [h0I] at hbpPos'
            have hbpPos : 0 < bp :=
              (vk_bv64_ofInt_slt_true ⟨by decide, by decide⟩ ⟨by omega, by omega⟩).mp hbpPos'
            apply hJb _ m; refine ⟨rfl, ?_⟩
            dsimp only [vb, vals, Arg.val]
            rw [ite_eq_right hNotNeg, ite_eq_left (Or.inr hbpPos)]; rfl
          · intro hbpLe0'; dsimp only [Arg.val] at hbpLe0'; rw [h0I] at hbpLe0'
            have hbpLe0 : bp ≤ 0 :=
              (vk_bv64_ofInt_slt_false ⟨by decide, by decide⟩ ⟨by omega, by omega⟩).mp hbpLe0'
            apply hJb _ m; refine ⟨rfl, ?_⟩
            dsimp only [vb, vals, Arg.val]
            rw [ite_eq_right hNotNeg, ite_eq_right (by omega)]; rfl

public theorem vk_occ_abs64_wp {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {v : Int} (hv : -(2 ^ 60 : Int) ≤ v ∧ v ≤ 2 ^ 60)
    {body : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (body (BitVec.ofNat 64 v.natAbs, ())) m) :
    wp Γ Q X
      (Expr.group (sig := [[i64]]) (fun _ => Blocks.cons body Blocks.nil) fun Js =>
        Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.slt i64 Ty.bool rfl,
                    args := (Arg.var (BitVec.ofInt 64 v), Arg.imm 0, ()) } fun p =>
        Expr.jnz (Arg.var p.1)
          (Expr.let_ { sig := [i64, i64], code := OpCode.sub i64,
                       args := (Arg.imm 0, Arg.var (BitVec.ofInt 64 v), ()) } fun nv =>
           Expr.jump Js.1 (Arg.var nv.1, ()))
          (Expr.jump Js.1 (Arg.var (BitVec.ofInt 64 v), ()))) m := by
  have h0I : (0 : BitVec 64) = BitVec.ofInt 64 0 := rfl
  apply vk_wp_join_id (ts := [i64])
    (P := fun (ab, ()) m' => m = m' ∧ ab = BitVec.ofNat 64 v.natAbs)
  · rintro ⟨ab, ⟨⟩⟩ m' ⟨rfl, rfl⟩; exact hk
  · intro Js hJs
    apply vk_wp_jnz_slt
    · intro hNeg'; dsimp only [Arg.val] at hNeg'; rw [h0I] at hNeg'
      have hNeg : v < 0 :=
        (vk_bv64_ofInt_slt_true ⟨by omega, by omega⟩ ⟨by decide, by decide⟩).mp hNeg'
      apply vk_wp_sub_iv; apply hJs _ m; refine ⟨rfl, ?_⟩
      dsimp only [vals, Arg.val]; rw [vk_bv64_ofInt_neg]
      apply BitVec.eq_of_toNat_eq
      rw [vk_bv64_ofInt_toNat_nonneg (by omega) (by omega), vk_bv64_ofNat_toNat (by omega)]; omega
    · intro hPos'; dsimp only [Arg.val] at hPos'; rw [h0I] at hPos'
      have hPos : 0 ≤ v :=
        (vk_bv64_ofInt_slt_false ⟨by omega, by omega⟩ ⟨by decide, by decide⟩).mp hPos'
      apply hJs _ m; refine ⟨rfl, ?_⟩
      dsimp only [vals, Arg.val]; apply BitVec.eq_of_toNat_eq
      rw [vk_bv64_ofInt_toNat_nonneg hPos (by omega), vk_bv64_ofNat_toNat (by omega)]; omega

public theorem vk_occ_upward_disc_cmp {ap bp cp : Int}
    (hap1 : 1 ≤ ap) (hap2 : ap ≤ 2 ^ 60) (hbp : -(2 ^ 60 : Int) ≤ bp ∧ bp ≤ 2 ^ 60)
    (hcp1 : 0 < cp) (hcp2 : cp ≤ 2 ^ 60) :
    let lhs := (BitVec.ofNat 64 bp.natAbs).toNat * (BitVec.ofNat 64 bp.natAbs).toNat
    let rhs := ((4 : BitVec 64) * BitVec.ofInt 64 ap).toNat * (BitVec.ofInt 64 cp).toNat
    (lhs < rhs ↔ bp * bp < 4 * ap * cp) ∧ (rhs < lhs ↔ 4 * ap * cp < bp * bp) ∧
    (lhs = rhs ↔ bp * bp = 4 * ap * cp) := by
  dsimp only
  have hbpN : (BitVec.ofNat 64 bp.natAbs).toNat = bp.natAbs := vk_bv64_ofNat_toNat (by omega)
  have h4aN : ((4 : BitVec 64) * BitVec.ofInt 64 ap).toNat = 4 * ap.toNat := by
    rw [show (4 : BitVec 64) = BitVec.ofInt 64 4 from rfl, vk_bv64_ofInt_mul,
      vk_bv64_ofInt_toNat_nonneg (by omega) (by omega)]; omega
  have hcpN : (BitVec.ofInt 64 cp).toNat = cp.toNat :=
    vk_bv64_ofInt_toNat_nonneg (by omega) (by omega)
  have hL : ((bp.natAbs * bp.natAbs : Nat) : Int) = bp * bp := by
    rw [Int.natCast_mul]; exact Int.natAbs_mul_self
  have hR : ((4 * ap.toNat * cp.toNat : Nat) : Int) = 4 * ap * cp := by
    rw [Int.natCast_mul, Int.natCast_mul, Int.toNat_of_nonneg (by omega),
      Int.toNat_of_nonneg (by omega)]; rfl
  rw [hbpN, h4aN, hcpN]
  exact ⟨by rw [← Int.ofNat_lt, hL, hR], by rw [← Int.ofNat_lt, hL, hR],
         by rw [← Int.ofNat_inj, hL, hR]⟩

public theorem vk_occ_torus_miss_dzero_eq {ca cb cc : Int} {pa qa acl pb qb bcl aEqB : Nat}
    (_hca : 1 ≤ ca) (hcb : cb = 0) (_hcc : cc = 0) (_hqa : 1 ≤ qa) (_hqb : 1 ≤ qb) :
    let sa := vkHlrSignQuadRat ca cb cc pa qa
    let sb := vkHlrSignQuadRat ca cb cc pb qb
    let va : Nat := if cb < 0 ∧ pa * (2 * ca.toNat) < (-cb).toNat * qa then 1 else 0
    let vb : Nat := if cb < 0 then (if (-cb).toNat * qb < pb * (2 * ca.toNat) then 1 else 0)
                    else (if pb > 0 ∨ cb > 0 then 1 else 0)
    vkHlrQuadRootCount sa sb (va ||| (vb <<< 1)) (acl ||| (bcl <<< 1) ||| (aEqB <<< 2)) 0 =
    vkHlrQuadRootCount sa sb (va ||| (vb <<< 1)) (acl ||| (bcl <<< 1) ||| (aEqB <<< 2)) 1 := by
  dsimp only
  have hva0 : (if cb < 0 ∧ pa * (2 * ca.toNat) < (-cb).toNat * qa then 1 else 0) = 0 := by
    rw [hcb]; simp
  rw [hva0]
  unfold vkHlrQuadRootCount
  split
  · rfl
  · dsimp only
    have hBit0 : ∀ x : Nat, ((0 ||| (x <<< 1)) &&& 1) = 0 := fun x => by
      have : (0 ||| (x <<< 1)) = x * 2 := by simp [Nat.shiftLeft_eq]
      rw [this, Nat.and_one_is_mod]; omega
    rw [hBit0]; simp only [ne_eq, not_true_eq_false, false_and, and_false, ↓reduceIte]

public theorem vk_occ_cmp_cl_wp {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a b c d cl : Nat} (hcl : cl ≤ 1)
    {body : Tup Val [i64] → Expr Val Cont rs}
    (hk :
      let ok : Nat := if a * b < c * d ∨ (cl ≠ 0 ∧ a * b = c * d) then 1 else 0
      wp Γ Q X (body (BitVec.ofNat 64 ok, ())) m) :
    wp Γ Q X
      (Expr.group (sig := [[i64]]) (fun _ => Blocks.cons body Blocks.nil) fun Js =>
        Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                    args := (Arg.var (BitVec.ofNat 64 (vkHlrCmpMulNat a b c d)),
                             Arg.imm 1, ()) } fun p1 =>
        Expr.jnz (Arg.var p1.1) (Expr.jump Js.1 (Arg.imm 1, ()))
          (Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                       args := (Arg.var (BitVec.ofNat 64 cl), Arg.imm 0, ()) } fun p2 =>
           Expr.jnz (Arg.var p2.1)
             (Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                          args := (Arg.var (BitVec.ofNat 64 (vkHlrCmpMulNat a b c d)),
                                   Arg.imm 0, ()) } fun p3 =>
              Expr.jnz (Arg.var p3.1) (Expr.jump Js.1 (Arg.imm 1, ()))
                (Expr.jump Js.1 (Arg.imm 0, ())))
             (Expr.jump Js.1 (Arg.imm 0, ())))) m := by
  let ok : Nat := if a * b < c * d ∨ (cl ≠ 0 ∧ a * b = c * d) then 1 else 0
  apply vk_wp_join_id (ts := [i64])
    (P := fun (okBv, ()) m' => m = m' ∧ okBv = BitVec.ofNat 64 ok)
  · rintro ⟨okBv, ⟨⟩⟩ m' ⟨rfl, rfl⟩; exact hk
  · intro Js hJs
    apply vk_wp_jnz_eq
    · intro h1; dsimp only [Arg.val] at h1
      have hlt : a * b < c * d := Classical.byContradiction fun hn => by
        unfold vkHlrCmpMulNat at h1; rw [ite_eq_right hn] at h1
        split at h1 <;> exact absurd h1 (by decide)
      apply hJs _ m; refine ⟨rfl, ?_⟩
      dsimp only [ok, vals, Arg.val]; rw [ite_eq_left (Or.inl hlt)]; rfl
    · intro hne1; dsimp only [Arg.val] at hne1
      have hnl : ¬ a * b < c * d := fun hl => by
        unfold vkHlrCmpMulNat at hne1; rw [ite_eq_left hl] at hne1; exact hne1 rfl
      apply vk_wp_jnz_ne
      · intro hclNe0'; dsimp only [Arg.val] at hclNe0'
        have hclNe0 : cl ≠ 0 := fun h0 => hclNe0' (by rw [h0]; rfl)
        apply vk_wp_jnz_eq
        · intro h0; dsimp only [Arg.val] at h0
          have heq : a * b = c * d := Classical.byContradiction fun hn => by
            unfold vkHlrCmpMulNat at h0; rw [ite_eq_right hnl] at h0
            have hgt : c * d < a * b := by omega
            rw [ite_eq_left hgt] at h0; exact absurd h0 (by decide)
          apply hJs _ m; refine ⟨rfl, ?_⟩
          dsimp only [ok, vals, Arg.val]; rw [ite_eq_left (Or.inr ⟨hclNe0, heq⟩)]; rfl
        · intro hne0; dsimp only [Arg.val] at hne0
          have hne : a * b ≠ c * d := fun he => by
            unfold vkHlrCmpMulNat at hne0
            rw [ite_eq_right hnl, ite_eq_right (by omega : ¬ c * d < a * b)] at hne0
            exact hne0 rfl
          apply hJs _ m; refine ⟨rfl, ?_⟩
          dsimp only [ok, vals, Arg.val]
          rw [ite_eq_right (fun h => Or.elim h (fun h1 => hnl h1) (fun ⟨_, h2⟩ => hne h2))]; rfl
      · intro hcl0'; dsimp only [Arg.val] at hcl0'
        have hcl0 : cl = 0 := by
          have := congrArg BitVec.toNat hcl0'
          rw [vk_bv64_ofNat_toNat (by omega), show (0 : BitVec 64).toNat = 0 from rfl] at this
          exact this
        apply hJs _ m; refine ⟨rfl, ?_⟩
        dsimp only [ok, vals, Arg.val]; rw [ite_eq_right (by omega)]; rfl

public theorem vk_occ_torus_slice_quad_wp {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {m : Mem 64}
    (hCmp : Γ.Has "brep_vkhlr_cmp_mul_u64" brepVkHlrCmpMulU64Spec)
    (hSign : Γ.Has "brep_vkhlr_sign_quad_rat" brepVkHlrSignQuadRatSpec)
    (hQrc : Γ.Has "brep_vkhlr_quad_root_count" brepVkHlrQuadRootCountSpec)
    {ca cb cVal : Int} {pa qa acl pb qb bcl aEqB : Nat}
    (hca1 : 1 ≤ ca) (hca2 : ca ≤ 2 ^ 60) (hcb : -(2 ^ 60 : Int) ≤ cb ∧ cb ≤ 2 ^ 60)
    (hcVal : -(2 ^ 60 : Int) ≤ cVal ∧ cVal ≤ 2 ^ 60)
    (hpa : pa ≤ 2 ^ 24) (hqa : qa ≤ 2 ^ 24) (hpb : pb ≤ 2 ^ 24) (hqb : qb ≤ 2 ^ 24)
    (hacl : acl ≤ 1) (hbcl : bcl ≤ 1) (haeq : aEqB ≤ 1)
    {zArg : Arg Val i64} (hz : zArg.val = 0#64)
    {body : Tup Val [i64] → Expr Val Cont rs}
    (hk :
      wp Γ Q X (body (BitVec.ofNat 64
        (vkHlrUpwardQuadRoots ca cb cVal pa qa acl pb qb bcl aEqB).2, ())) m) :
    let va : Nat := if cb < 0 ∧ pa * (2 * ca.toNat) < (-cb).toNat * qa then 1 else 0
    let vb : Nat := if cb < 0 then (if (-cb).toNat * qb < pb * (2 * ca.toNat) then 1 else 0)
                    else (if pb > 0 ∨ cb > 0 then 1 else 0)
    let flV := BitVec.ofNat 64 (va ||| (vb <<< 1))
    let flC := BitVec.ofNat 64 (acl ||| (bcl <<< 1) ||| (aEqB <<< 2))
    wp Γ Q X
      (Expr.group (sig := [[i64]]) (fun _ => Blocks.cons (fun pcd =>
        Expr.group (sig := [[i64]]) (fun _ => Blocks.cons body Blocks.nil) fun Jnr =>
        Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                    args := (Arg.var pcd.1, Arg.imm 1, ()) } fun p1 =>
        Expr.jnz (Arg.var p1.1)
          (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "brep_vkhlr_sign_quad_rat"
             (Arg.var (BitVec.ofInt 64 ca), Arg.var (BitVec.ofInt 64 cb),
              Arg.var (BitVec.ofInt 64 cVal),
              Arg.var (BitVec.ofNat 64 pa), Arg.var (BitVec.ofNat 64 qa), ()) fun psa =>
           Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "brep_vkhlr_sign_quad_rat"
             (Arg.var (BitVec.ofInt 64 ca), Arg.var (BitVec.ofInt 64 cb),
              Arg.var (BitVec.ofInt 64 cVal),
              Arg.var (BitVec.ofNat 64 pb), Arg.var (BitVec.ofNat 64 qb), ()) fun psb =>
           Expr.group (sig := [[i64]]) (fun _ => Blocks.cons (fun pdz =>
             Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64])
               "brep_vkhlr_quad_root_count"
               (Arg.var psa.1, Arg.var psb.1, Arg.var flV, Arg.var flC,
                Arg.var pdz.1, ()) fun pnr =>
             Expr.jump Jnr.1 (Arg.var pnr.1, ())) Blocks.nil) fun Jdz =>
           Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                       args := (Arg.var pcd.1, Arg.imm 0, ()) } fun p2 =>
           Expr.jnz (Arg.var p2.1) (Expr.jump Jdz.1 (Arg.imm 1, ()))
             (Expr.jump Jdz.1 (Arg.imm 0, ())))
          (Expr.jump Jnr.1 (zArg, ()))) Blocks.nil) fun Jcd =>
        Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.sgt i64 Ty.bool rfl,
                    args := (Arg.var (BitVec.ofInt 64 cVal), Arg.imm 0, ()) } fun p0 =>
        Expr.jnz (Arg.var p0.1)
          (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                       args := (Arg.imm 4, Arg.var (BitVec.ofInt 64 ca), ()) } fun p4a =>
           Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "brep_vkhlr_cmp_mul_u64"
             (Arg.var (BitVec.ofNat 64 cb.natAbs), Arg.var (BitVec.ofNat 64 cb.natAbs),
              Arg.var p4a.1, Arg.var (BitVec.ofInt 64 cVal), ()) fun pcr =>
           Expr.jump Jcd.1 (Arg.var pcr.1, ()))
          (Expr.group (sig := [[i64]]) (fun _ => Blocks.cons (fun pcd2 =>
             Expr.jump Jcd.1 (Arg.var pcd2.1, ())) Blocks.nil) fun Jcd2 =>
           Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                       args := (Arg.var (BitVec.ofInt 64 cVal), Arg.imm 0, ()) } fun pc0 =>
           Expr.jnz (Arg.var pc0.1)
             (Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                          args := (Arg.var (BitVec.ofInt 64 cb), Arg.imm 0, ()) } fun pb0 =>
              Expr.jnz (Arg.var pb0.1) (Expr.jump Jcd2.1 (Arg.imm 0, ()))
                (Expr.jump Jcd2.1 (Arg.imm 2, ())))
             (Expr.jump Jcd2.1 (Arg.imm 2, ())))) m := by
  dsimp only
  have h0I : (0 : BitVec 64) = BitVec.ofInt 64 0 := rfl
  let cdModel : Nat :=
    if cVal > 0 ∧ cb * cb < 4 * ca * cVal then 1
    else if (cVal > 0 ∧ cb * cb = 4 * ca * cVal) ∨ (cVal = 0 ∧ cb = 0) then 0
    else 2
  apply vk_wp_join_id (ts := [i64])
    (P := fun (cdBv, ()) m' => m = m' ∧ cdBv = BitVec.ofNat 64 cdModel)
  · rintro ⟨cdBv, ⟨⟩⟩ m' ⟨rfl, rfl⟩
    apply vk_wp_join_id (ts := [i64])
      (P := fun (nrBv, ()) m'' =>
        m = m'' ∧ nrBv = BitVec.ofNat 64
          (vkHlrUpwardQuadRoots ca cb cVal pa qa acl pb qb bcl aEqB).2)
    · rintro ⟨nrBv, ⟨⟩⟩ m'' ⟨rfl, rfl⟩; exact hk
    · intro Jnr hJnr
      apply vk_wp_jnz_ne
      · intro hNe1; dsimp only [Arg.val] at hNe1
        have hNotDn : ¬ (cVal > 0 ∧ cb * cb < 4 * ca * cVal) := fun hdn => by
          apply hNe1; dsimp only [cdModel]; rw [ite_eq_left hdn]; rfl
        have hcaI := vk_bv64_ofInt_toInt (v := ca) ⟨by omega, by omega⟩
        have hcbI := vk_bv64_ofInt_toInt (v := cb) ⟨by omega, by omega⟩
        have hcI := vk_bv64_ofInt_toInt (v := cVal) ⟨by omega, by omega⟩
        have hpaN := vk_bv64_ofNat_toNat (n := pa) (by omega)
        have hqaN := vk_bv64_ofNat_toNat (n := qa) (by omega)
        have hpbN := vk_bv64_ofNat_toNat (n := pb) (by omega)
        have hqbN := vk_bv64_ofNat_toNat (n := qb) (by omega)
        apply vk_wp_call5_vvvvv hSign
        refine ⟨by rw [hcaI]; omega, by rw [hcaI]; omega, by rw [hcbI]; omega,
          by rw [hcbI]; omega, by rw [hcI]; omega, by rw [hcI]; omega,
          by rw [hpaN]; exact hpa, by rw [hqaN]; exact hqa, ?_⟩
        rw [hcaI, hcbI, hcI, hpaN, hqaN]
        apply vk_wp_call5_vvvvv hSign
        refine ⟨by rw [hcaI]; omega, by rw [hcaI]; omega, by rw [hcbI]; omega,
          by rw [hcbI]; omega, by rw [hcI]; omega, by rw [hcI]; omega,
          by rw [hpbN]; exact hpb, by rw [hqbN]; exact hqb, ?_⟩
        rw [hcaI, hcbI, hcI, hpbN, hqbN]
        let dzN : Nat :=
          if (cVal > 0 ∧ cb * cb = 4 * ca * cVal) ∨ (cVal = 0 ∧ cb = 0) then 1 else 0
        apply vk_wp_join_id (ts := [i64])
          (P := fun (dzBv, ()) m'' => m = m'' ∧ dzBv = BitVec.ofNat 64 dzN)
        · rintro ⟨dzBv, ⟨⟩⟩ m'' ⟨rfl, rfl⟩
          apply vk_wp_call5_vvvvv hQrc; dsimp only [brepVkHlrQuadRootCountSpec]
          have hsa64 : vkHlrSignQuadRat ca cb cVal pa qa < 2 ^ 64 := by
            unfold vkHlrSignQuadRat; dsimp only; split <;> (try split) <;> decide
          have hsb64 : vkHlrSignQuadRat ca cb cVal pb qb < 2 ^ 64 := by
            unfold vkHlrSignQuadRat; dsimp only; split <;> (try split) <;> decide
          have hfv64 : ((if cb < 0 ∧ pa * (2 * ca.toNat) < (-cb).toNat * qa then 1 else 0) |||
              ((if cb < 0 then if (-cb).toNat * qb < pb * (2 * ca.toNat) then 1 else 0
                else if pb > 0 ∨ cb > 0 then 1 else 0) <<< 1)) < 2 ^ 64 := by
            split <;> split <;> (try split) <;> decide
          have hfc64 : (acl ||| (bcl <<< 1) ||| (aEqB <<< 2)) < 2 ^ 64 := by
            rcases (show acl = 0 ∨ acl = 1 by omega) with rfl | rfl <;>
              rcases (show bcl = 0 ∨ bcl = 1 by omega) with rfl | rfl <;>
              rcases (show aEqB = 0 ∨ aEqB = 1 by omega) with rfl | rfl <;> decide
          have hdz64 : dzN < 2 ^ 64 := by dsimp only [dzN]; split <;> decide
          rw [vk_bv64_ofNat_toNat hsa64, vk_bv64_ofNat_toNat hsb64, vk_bv64_ofNat_toNat hfv64,
            vk_bv64_ofNat_toNat hfc64, vk_bv64_ofNat_toNat hdz64]
          apply hJnr _ m; refine ⟨rfl, ?_⟩
          dsimp only [vals, Arg.val]; unfold vkHlrUpwardQuadRoots
          simp only [hNotDn, ↓reduceIte, ne_eq, not_true_eq_false]; rfl
        · intro Jdz hJdz
          apply vk_wp_jnz_eq
          · intro hEq0; dsimp only [Arg.val] at hEq0
            have hDz : (cVal > 0 ∧ cb * cb = 4 * ca * cVal) ∨ (cVal = 0 ∧ cb = 0) :=
              Classical.byContradiction fun hn => by
                dsimp only [cdModel] at hEq0; rw [ite_eq_right hNotDn, ite_eq_right hn] at hEq0
                exact absurd hEq0 (by decide)
            apply hJdz _ m; refine ⟨rfl, ?_⟩
            dsimp only [dzN, vals, Arg.val]; rw [ite_eq_left hDz]; rfl
          · intro hNe0; dsimp only [Arg.val] at hNe0
            have hNotDz : ¬ ((cVal > 0 ∧ cb * cb = 4 * ca * cVal) ∨ (cVal = 0 ∧ cb = 0)) :=
              fun hd => by
                apply hNe0; dsimp only [cdModel]; rw [ite_eq_right hNotDn, ite_eq_left hd]; rfl
            apply hJdz _ m; refine ⟨rfl, ?_⟩
            dsimp only [dzN, vals, Arg.val]; rw [ite_eq_right hNotDz]; rfl
      · intro hEq1; dsimp only [Arg.val] at hEq1
        have hDn : cVal > 0 ∧ cb * cb < 4 * ca * cVal := Classical.byContradiction fun hn => by
          dsimp only [cdModel] at hEq1; rw [ite_eq_right hn] at hEq1
          split at hEq1 <;> exact absurd hEq1 (by decide)
        apply hJnr _ m; refine ⟨rfl, ?_⟩
        rw [hz]; unfold vkHlrUpwardQuadRoots
        simp only [hDn]; rfl
  · intro Jcd hJcd
    apply vk_wp_jnz_sgt
    · intro hcPos'; dsimp only [Arg.val] at hcPos'; rw [h0I] at hcPos'
      have hcPos : 0 < cVal :=
        (vk_bv64_ofInt_slt_true ⟨by decide, by decide⟩ ⟨by omega, by omega⟩).mp hcPos'
      apply vk_wp_mul_iv; apply vk_wp_call4_vvvv hCmp; dsimp only [brepVkHlrCmpMulU64Spec]
      have hD := vk_occ_upward_disc_cmp hca1 hca2 hcb hcPos hcVal.2
      dsimp only at hD
      apply hJcd _ m; refine ⟨rfl, ?_⟩
      dsimp only [cdModel, vals, Arg.val]; unfold vkHlrCmpMulNat
      by_cases hlt : cb * cb < 4 * ca * cVal
      · rw [ite_eq_left (hD.1.mpr hlt),
          ite_eq_left (c := cVal > 0 ∧ cb * cb < 4 * ca * cVal) ⟨hcPos, hlt⟩]
      · rw [ite_eq_right (fun h => hlt (hD.1.mp h)),
          ite_eq_right (c := cVal > 0 ∧ cb * cb < 4 * ca * cVal) (fun ⟨_, h⟩ => hlt h)]
        by_cases hgt : 4 * ca * cVal < cb * cb
        · have hgt' : (BitVec.ofNat 64 cb.natAbs).toNat * (BitVec.ofNat 64 cb.natAbs).toNat >
              (4 * BitVec.ofInt 64 ca).toNat * (BitVec.ofInt 64 cVal).toNat := hD.2.1.mpr hgt
          rw [ite_eq_left hgt', ite_eq_right (by omega)]
        · have heq : cb * cb = 4 * ca * cVal := by omega
          have hng : ¬ ((BitVec.ofNat 64 cb.natAbs).toNat * (BitVec.ofNat 64 cb.natAbs).toNat >
              (4 * BitVec.ofInt 64 ca).toNat * (BitVec.ofInt 64 cVal).toNat) := fun h =>
            hgt (hD.2.1.mp h)
          rw [ite_eq_right hng, ite_eq_left (Or.inl ⟨hcPos, heq⟩)]
    · intro hcLe0'; dsimp only [Arg.val] at hcLe0'; rw [h0I] at hcLe0'
      have hcLe0 : cVal ≤ 0 :=
        (vk_bv64_ofInt_slt_false ⟨by decide, by decide⟩ ⟨by omega, by omega⟩).mp hcLe0'
      apply vk_wp_join_id (ts := [i64])
        (P := fun (cdBv, ()) m' => m = m' ∧ cdBv = BitVec.ofNat 64 cdModel)
      · rintro ⟨cdBv, ⟨⟩⟩ m' ⟨rfl, rfl⟩; exact hJcd _ m ⟨rfl, rfl⟩
      · intro Jcd2 hJcd2
        apply vk_wp_jnz_eq
        · intro hc0'; dsimp only [Arg.val] at hc0'; rw [h0I] at hc0'
          have hc0 : cVal = 0 :=
            (vk_bv64_ofInt_eq_iff ⟨by omega, by omega⟩ ⟨by decide, by decide⟩).mp hc0'
          apply vk_wp_jnz_eq
          · intro hb0'; dsimp only [Arg.val] at hb0'; rw [h0I] at hb0'
            have hb0 : cb = 0 :=
              (vk_bv64_ofInt_eq_iff ⟨by omega, by omega⟩ ⟨by decide, by decide⟩).mp hb0'
            apply hJcd2 _ m; refine ⟨rfl, ?_⟩
            dsimp only [cdModel, vals, Arg.val]
            rw [ite_eq_right (by omega), ite_eq_left (Or.inr ⟨hc0, hb0⟩)]; rfl
          · intro hbNe0'; dsimp only [Arg.val] at hbNe0'
            have hbNe0 : cb ≠ 0 := fun h0 => hbNe0' (by rw [h0]; rfl)
            apply hJcd2 _ m; refine ⟨rfl, ?_⟩
            dsimp only [cdModel, vals, Arg.val]
            rw [ite_eq_right (by omega), ite_eq_right (by omega)]; rfl
        · intro hcNe0'; dsimp only [Arg.val] at hcNe0'
          have hcNe0 : cVal ≠ 0 := fun h0 => hcNe0' (by rw [h0]; rfl)
          apply hJcd2 _ m; refine ⟨rfl, ?_⟩
          dsimp only [cdModel, vals, Arg.val]
          rw [ite_eq_right (by omega), ite_eq_right (by omega)]; rfl

#assert_std3 vk_wp_add_vv
#assert_std3 vk_wp_add_vi
#assert_std3 vk_wp_sub_vv
#assert_std3 vk_wp_sub_iv
#assert_std3 vk_wp_mul_vv
#assert_std3 vk_wp_mul_iv
#assert_std3 vk_wp_or_vv
#assert_std3 vk_wp_shl_vi
#assert_std3 vk_wp_zext32
#assert_std3 vk_wp_load64
#assert_std3 vk_wp_load32
#assert_std3 vk_wp_store64_at
#assert_std3 vk_wp_store64_imm_at
#assert_std3 vk_wp_call1_v
#assert_std3 vk_wp_call4_vvvv
#assert_std3 vk_wp_call5_vvvvv
#assert_std3 vk_wp_join_id
#assert_std3 vk_wp_join_fwd3
#assert_std3 vk_wp_join_fwd7
#assert_std3 vk_wp_jnz_eq
#assert_std3 vk_wp_jnz_ne
#assert_std3 vk_wp_jnz_ult
#assert_std3 vk_wp_jnz_ugt
#assert_std3 vk_wp_jnz_slt
#assert_std3 vk_wp_jnz_sgt
#assert_std3 vk_wp_jnz_sle
#assert_std3 vk_wp_jnz_sge
#assert_std3 vk_bv64_ofNat_toNat
#assert_std3 vk_bv64_ofInt_toInt
#assert_std3 vk_bv64_ofInt_mul
#assert_std3 vk_bv64_ofInt_add
#assert_std3 vk_bv64_ofInt_sub
#assert_std3 vk_bv64_ofInt_slt_true
#assert_std3 vk_bv64_ofInt_slt_false
#assert_std3 vk_bv64_ofInt_eq_iff
#assert_std3 vk_bv64_ofInt_toNat_nonneg
#assert_std3 vk_bv64_ofInt_neg
#assert_std3 vk_store_rayOccOutSlot_cont
#assert_std3 vk_int_mul_bnd
#assert_std3 vk_occ_local_bounds
#assert_std3 vk_occ_coef_bounds
#assert_std3 vk_occ_qrc_le2
#assert_std3 vk_occ_upward_le2
#assert_std3 vk_occ_out_bounds
#assert_std3 vk_occ_clip_bounds
#assert_std3 vk_occ_vavb_flags_bv
#assert_std3 vk_occ_abcl_flags_bv
#assert_std3 vk_occ_vavb_wp
#assert_std3 vk_occ_abs64_wp
#assert_std3 vk_occ_upward_disc_cmp
#assert_std3 vk_occ_torus_miss_dzero_eq
#assert_std3 vk_occ_cmp_cl_wp
#assert_std3 vk_occ_torus_slice_quad_wp

end LeanQbe.T.Examples.BRep.Proofs
