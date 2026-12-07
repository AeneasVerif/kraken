/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.Field.Spec
public import LeanQbe.T.Examples.GrindCheckers.Field.Program
import LeanQbe.T.Examples.GrindCheckers.Field.Proofs.Helpers
import LeanQbe.T.Examples.GrindCheckers.Field.Proofs.I64Proofs
import LeanQbe.T.Examples.GrindCheckers.Field.Proofs.I64EvalProofs
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.LimbHelpers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.L2cHelpers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNum
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNumMath
import LeanQbe.T.WPLemmas
import LeanQbe.T.Logic.Rules
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.ProofKit

/-!
# WP Soundness Proofs for `frat_bn_gcd`, `frat_bn_reduce_and_store`, and `frat_bn_swap_num_den`
(`GrindCheckers.Field.Proofs.BnGcdReduceProofs`)

Also exports shared `Arg`-generic `*_call_wp` wrappers and `99`-word `BnSlotInv` split/join
lemmas reused across `BnArithProofs` and `BnEvalProofs` (`framecalc.check true`, `<= std3`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.GrindCheckers.Field.Proofs

open Std.ExtHashMap
open LeanQbe.T
open scoped LeanQbe.T.FC
open LeanQbe.T.ProofKit
open LeanQbe.T.ProofUtil
open LeanQbe.T.LeanLCNF.Runtime.Ref
open LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib
open LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum
open LeanQbe.T.Examples.GrindCheckers.Field
open LeanQbe.T.Examples.GrindCheckers.Field.Wire
open LeanQbe.T.Examples.GrindCheckers.Field.Spec

/-! ## 1. `Arg`-Generic Call Combinators & Pure List/Limb Helpers -/

public theorem limbLenNat_zero_iff (n : Nat) : limbLenNat n = 0 ↔ n = 0 := by
  unfold limbLenNat; split <;> omega

public theorem limbLenNat_pos_iff (n : Nat) : 0 < limbLenNat n ↔ 0 < n := by
  unfold limbLenNat; split <;> omega

public theorem list_take_drop_len {a b : List (BitVec 64)} {k : Nat}
    (hk : k ≤ a.length) (hkb : k ≤ b.length) :
    (a.take k ++ b.drop k).length = b.length := by
  rw [List.length_append, List.length_take_of_le hk, List.length_drop]; omega

public theorem list_take_drop_take {a b : List (BitVec 64)} {k : Nat}
    (hk : k ≤ a.length) :
    (a.take k ++ b.drop k).take k = a.take k := by
  rw [List.take_append_of_le_length (by rw [List.length_take_of_le hk]; exact Nat.le_refl k),
    List.take_take, Nat.min_self]

public theorem list_len3_set3 {xs : List (BitVec 64)} (h : xs.length = 3)
    (v0 v1 v2 : BitVec 64) :
    ((xs.set 0 v0).set 1 v1).set 2 v2 = [v0, v1, v2] := by
  cases xs with
  | nil => simp at h
  | cons _ r1 => cases r1 with
    | nil => simp at h
    | cons _ r2 => cases r2 with
      | nil => simp at h
      | cons _ r3 => cases r3 with
        | nil => rfl
        | cons _ _ => simp at h

public theorem list_len3_set12 {xs : List (BitVec 64)} (h : xs.length = 3)
    (v1 v2 : BitVec 64) :
    (xs.set 1 v1).set 2 v2 = [xs[0]!, v1, v2] := by
  cases xs with
  | nil => simp at h
  | cons _ r1 => cases r1 with
    | nil => simp at h
    | cons _ r2 => cases r2 with
      | nil => simp at h
      | cons _ r3 => cases r3 with
        | nil => rfl
        | cons _ _ => simp at h

public theorem frat_bn_trim_call_wp {Γ : Env} (hCallee : Γ.Has "bn_trim" bnTrimSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost}
    {buf n : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs} {m : Mem 64}
    (xs : List (BitVec 64)) {R : Mem 64 → Prop}
    (hlen : n.val.toNat ≤ xs.length) (hm : (array64 buf.val xs ⋆ R) m)
    (hk : wp Γ Q X (k (BitVec.ofNat 64 (trimLenLoop xs n.val.toNat), ())) m) :
    wp Γ Q X (Expr.call (as := [i64, i64]) (bs := [i64]) "bn_trim" (buf, n, ()) k) m :=
  ⟨fun r m' => wp Γ Q X (k r) m', X, hCallee _ m _ _ ⟨xs, R, hlen, hm, hk⟩,
    fun _ _ h => h, fun _ _ _ _ h => h⟩

public theorem frat_bn_copy_call_wp {Γ : Env} (hCallee : Γ.Has "bn_copy" bnCopySpec)
    {rs : List Ty} {Q : Post rs} {X : XPost}
    {dst src n : Arg Val i64} {k : Tup Val [] → Expr Val Cont rs} {m : Mem 64}
    (dstXs srcXs : List (BitVec 64)) {R : Mem 64 → Prop}
    (hd : n.val.toNat ≤ dstXs.length) (hs : n.val.toNat ≤ srcXs.length)
    (hm : (array64 dst.val dstXs ⋆ array64 src.val srcXs ⋆ R) m)
    (hk : ∀ m',
      (array64 dst.val (srcXs.take n.val.toNat ++ dstXs.drop n.val.toNat) ⋆
        array64 src.val srcXs ⋆ R) m' →
      wp Γ Q X (k ()) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := []) "bn_copy" (dst, src, n, ()) k) m :=
  ⟨fun r m' => wp Γ Q X (k r) m', X, hCallee _ m _ _ ⟨dstXs, srcXs, R, hd, hs, hm, hk⟩,
    fun _ _ h => h, fun _ _ _ _ h => h⟩

public theorem frat_bn_divmod_call_wp {Γ : Env} (hCallee : Γ.Has "bn_divmod" bnDivModSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost}
    {a na b nb q r : Arg Val i64} {k : Tup Val [] → Expr Val Cont rs} {m : Mem 64}
    (aXs bXs qXs rXs : List (BitVec 64)) {R : Mem 64 → Prop}
    (hapos : 0 < na.val.toNat) (hbpos : 0 < nb.val.toNat)
    (ha : na.val.toNat ≤ aXs.length) (hb : nb.val.toNat ≤ bXs.length)
    (hq : na.val.toNat ≤ qXs.length) (hr : nb.val.toNat ≤ rXs.length)
    (hnz : bXs[nb.val.toNat - 1]! ≠ 0#64)
    (hm : (array64 a.val aXs ⋆ array64 b.val bXs ⋆ array64 q.val qXs ⋆ array64 r.val rXs ⋆ R) m)
    (hk : ∀ qXs' rXs' m',
      qXs'.length = qXs.length → rXs'.length = rXs.length →
      limbsVal (qXs'.take na.val.toNat) =
        limbsVal (aXs.take na.val.toNat) / limbsVal (bXs.take nb.val.toNat) →
      limbsVal (rXs'.take nb.val.toNat) =
        limbsVal (aXs.take na.val.toNat) % limbsVal (bXs.take nb.val.toNat) →
      (array64 a.val aXs ⋆ array64 b.val bXs ⋆ array64 q.val qXs' ⋆ array64 r.val rXs' ⋆ R) m' →
      wp Γ Q X (k ()) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := []) "bn_divmod"
      (a, na, b, nb, q, r, ()) k) m :=
  ⟨fun res m' => wp Γ Q X (k res) m', X,
    hCallee _ m _ _ ⟨aXs, bXs, qXs, rXs, R, hapos, hbpos, ha, hb, hq, hr, hnz, hm, hk⟩,
    fun _ _ h => h, fun _ _ _ _ h => h⟩

public theorem frat_bn_mul_call_wp {Γ : Env} (hCallee : Γ.Has "bn_mul" bnMulSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost}
    {a na b nb out : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs} {m : Mem 64}
    (aXs bXs outXs : List (BitVec 64)) {R : Mem 64 → Prop}
    (ha : na.val.toNat ≤ aXs.length) (hb : nb.val.toNat ≤ bXs.length)
    (hout : na.val.toNat + nb.val.toNat ≤ outXs.length)
    (hlt : na.val.toNat + nb.val.toNat < 2 ^ 64)
    (hm : (array64 a.val aXs ⋆ array64 b.val bXs ⋆ array64 out.val outXs ⋆ R) m)
    (hk : ∀ outXs' m',
      outXs'.length = outXs.length →
      limbLenNat (limbsVal (aXs.take na.val.toNat) * limbsVal (bXs.take nb.val.toNat)) ≤
        outXs.length →
      limbsVal (outXs'.take
        (limbLenNat (limbsVal (aXs.take na.val.toNat) * limbsVal (bXs.take nb.val.toNat)))) =
        limbsVal (aXs.take na.val.toNat) * limbsVal (bXs.take nb.val.toNat) →
      (array64 a.val aXs ⋆ array64 b.val bXs ⋆ array64 out.val outXs' ⋆ R) m' →
      wp Γ Q X (k (BitVec.ofNat 64
        (limbLenNat (limbsVal (aXs.take na.val.toNat) * limbsVal (bXs.take nb.val.toNat))),
        ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "bn_mul"
      (a, na, b, nb, out, ()) k) m :=
  ⟨fun res m' => wp Γ Q X (k res) m', X,
    hCallee _ m _ _ ⟨aXs, bXs, outXs, R, ha, hb, hout, hlt, hm, hk⟩,
    fun _ _ h => h, fun _ _ _ _ h => h⟩

public theorem frat_bn_add_call_wp {Γ : Env} (hCallee : Γ.Has "bn_add" bnAddSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost}
    {a na b nb out : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs} {m : Mem 64}
    (aXs bXs outXs : List (BitVec 64)) {R : Mem 64 → Prop}
    (ha : na.val.toNat ≤ aXs.length) (hb : nb.val.toNat ≤ bXs.length)
    (hout : max na.val.toNat nb.val.toNat + 1 ≤ outXs.length)
    (hlt : max na.val.toNat nb.val.toNat + 1 < 2 ^ 64)
    (hm : (array64 a.val aXs ⋆ array64 b.val bXs ⋆ array64 out.val outXs ⋆ R) m)
    (hk : ∀ outXs' m',
      outXs'.length = outXs.length →
      limbLenNat (limbsVal (aXs.take na.val.toNat) + limbsVal (bXs.take nb.val.toNat)) ≤
        outXs.length →
      limbsVal (outXs'.take
        (limbLenNat (limbsVal (aXs.take na.val.toNat) + limbsVal (bXs.take nb.val.toNat)))) =
        limbsVal (aXs.take na.val.toNat) + limbsVal (bXs.take nb.val.toNat) →
      (array64 a.val aXs ⋆ array64 b.val bXs ⋆ array64 out.val outXs' ⋆ R) m' →
      wp Γ Q X (k (BitVec.ofNat 64
        (limbLenNat (limbsVal (aXs.take na.val.toNat) + limbsVal (bXs.take nb.val.toNat))),
        ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "bn_add"
      (a, na, b, nb, out, ()) k) m :=
  ⟨fun res m' => wp Γ Q X (k res) m', X,
    hCallee _ m _ _ ⟨aXs, bXs, outXs, R, ha, hb, hout, hlt, hm, hk⟩,
    fun _ _ h => h, fun _ _ _ _ h => h⟩

public theorem frat_bn_sub_call_wp {Γ : Env} (hCallee : Γ.Has "bn_sub" bnSubSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost}
    {a na b nb out : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs} {m : Mem 64}
    (aXs bXs outXs : List (BitVec 64)) {R : Mem 64 → Prop}
    (ha : na.val.toNat ≤ aXs.length) (hb : nb.val.toNat ≤ bXs.length)
    (hout : na.val.toNat ≤ outXs.length)
    (hle : limbsVal (bXs.take nb.val.toNat) ≤ limbsVal (aXs.take na.val.toNat))
    (hm : (array64 a.val aXs ⋆ array64 b.val bXs ⋆ array64 out.val outXs ⋆ R) m)
    (hk : ∀ outXs' m',
      outXs'.length = outXs.length →
      limbLenNat (limbsVal (aXs.take na.val.toNat) - limbsVal (bXs.take nb.val.toNat)) ≤
        outXs.length →
      limbsVal (outXs'.take
        (limbLenNat (limbsVal (aXs.take na.val.toNat) - limbsVal (bXs.take nb.val.toNat)))) =
        limbsVal (aXs.take na.val.toNat) - limbsVal (bXs.take nb.val.toNat) →
      (array64 a.val aXs ⋆ array64 b.val bXs ⋆ array64 out.val outXs' ⋆ R) m' →
      wp Γ Q X (k (BitVec.ofNat 64
        (limbLenNat (limbsVal (aXs.take na.val.toNat) - limbsVal (bXs.take nb.val.toNat))),
        ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "bn_sub"
      (a, na, b, nb, out, ()) k) m :=
  ⟨fun res m' => wp Γ Q X (k res) m', X,
    hCallee _ m _ _ ⟨aXs, bXs, outXs, R, ha, hb, hout, hle, hm, hk⟩,
    fun _ _ h => h, fun _ _ _ _ h => h⟩

public theorem frat_bn_cmp_call_wp {Γ : Env} (hCallee : Γ.Has "bn_cmp" bnCmpSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost}
    {a na b nb : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs} {m : Mem 64}
    (aXs bXs : List (BitVec 64)) {R : Mem 64 → Prop}
    (ha : na.val.toNat ≤ aXs.length) (hb : nb.val.toNat ≤ bXs.length)
    (hm : (array64 a.val aXs ⋆ array64 b.val bXs ⋆ R) m)
    (hk : wp Γ Q X
      (k (cmpResult64 (limbsVal (aXs.take na.val.toNat))
        (limbsVal (bXs.take nb.val.toNat)), ())) m) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "bn_cmp"
      (a, na, b, nb, ()) k) m :=
  ⟨fun res m' => wp Γ Q X (k res) m', X, hCallee _ m _ _ ⟨aXs, bXs, R, ha, hb, hm, hk⟩,
    fun _ _ h => h, fun _ _ _ _ h => h⟩

public theorem frat_u64_gcd_call_wp {Γ : Env} (hCallee : Γ.Has "frat_u64_gcd" fratU64GcdSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost}
    {a b : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs} {m : Mem 64}
    (hk : wp Γ Q X (k (BitVec.ofNat 64 (Nat.gcd a.val.toNat b.val.toNat), ())) m) :
    wp Γ Q X (Expr.call (as := [i64, i64]) (bs := [i64]) "frat_u64_gcd" (a, b, ()) k) m :=
  ⟨fun res m' => wp Γ Q X (k res) m', X, hCallee _ m _ _ hk,
    fun _ _ h => h, fun _ _ _ _ h => h⟩

public theorem frat_bn_gcd_call_wp {Γ : Env} (hCallee : Γ.Has "frat_bn_gcd" fratBnGcdSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost}
    {a na b nb scrBase : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs} {m : Mem 64}
    (aXs bXs ga gb q r g : List (BitVec 64)) {R : Mem 64 → Prop}
    (ha : na.val.toNat ≤ aXs.length) (hb : nb.val.toNat ≤ bXs.length)
    (ha100 : na.val.toNat ≤ 100) (hb100 : nb.val.toNat ≤ 100)
    (hga : ga.length = 100) (hgb : gb.length = 100) (hq : q.length = 100)
    (hr : r.length = 100) (hg : g.length = 100)
    (hm : (array64 a.val aXs ⋆ array64 b.val bXs ⋆
      bnGcdScrMem scrBase.val ga gb q r g ⋆ R) m)
    (hk : ∀ ga' gb' q' r' g' m',
      ga'.length = 100 ∧ gb'.length = 100 ∧ q'.length = 100 ∧
      r'.length = 100 ∧ g'.length = 100 →
      limbLenNat (Nat.gcd (limbsVal (aXs.take na.val.toNat))
        (limbsVal (bXs.take nb.val.toNat))) ≤ 100 →
      limbsVal (g'.take (limbLenNat (Nat.gcd (limbsVal (aXs.take na.val.toNat))
        (limbsVal (bXs.take nb.val.toNat))))) =
        Nat.gcd (limbsVal (aXs.take na.val.toNat)) (limbsVal (bXs.take nb.val.toNat)) →
      (array64 a.val aXs ⋆ array64 b.val bXs ⋆
        bnGcdScrMem scrBase.val ga' gb' q' r' g' ⋆ R) m' →
      wp Γ Q X (k (BitVec.ofNat 64
        (limbLenNat (Nat.gcd (limbsVal (aXs.take na.val.toNat))
          (limbsVal (bXs.take nb.val.toNat)))), ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "frat_bn_gcd"
      (a, na, b, nb, scrBase, ()) k) m :=
  ⟨fun res m' => wp Γ Q X (k res) m', X,
    hCallee _ m _ _ ⟨aXs, bXs, ga, gb, q, r, g, R, ha, hb, ha100, hb100,
      hga, hgb, hq, hr, hg, hm, hk⟩,
    fun _ _ h => h, fun _ _ _ _ h => h⟩

public theorem frat_bn_reduce_call_wp {Γ : Env}
    (hCallee : Γ.Has "frat_bn_reduce_and_store" fratBnReduceAndStoreSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost}
    {rsArg ln ld dstSlot workPtr : Arg Val i64}
    {k : Tup Val [i64] → Expr Val Cont rs} {m : Mem 64}
    (lhsSave p1 p2 t1 t2 ga gb q r g dstXs : List (BitVec 64)) {R : Mem 64 → Prop}
    (hrs : rsArg.val = 0#64 ∨ rsArg.val = 1#64)
    (hln : ln.val.toNat ≤ 100) (hld : ld.val.toNat ≤ 100)
    (hdst : dstXs.length = 99) (hlhs : lhsSave.length = 99)
    (hwf : BnScrWf p1 p2 t1 t2 ga gb q r g)
    (hm : (array64 workPtr.val lhsSave ⋆
      bnScrMem (workPtr.val + 792#64) p1 p2 t1 t2 ga gb q r g ⋆
      array64 dstSlot.val dstXs ⋆ R) m)
    (hk : ∀ rc dstXs' m',
      dstXs'.length = 99 →
      (rc = 0#64 ∨ rc = 1#64) →
      (rc = 1#64 → 0 < limbsVal (t1.take ld.val.toNat) ∧
        BnSlotInv dstXs' (ratOfSigned (rsArg.val == 1#64)
          (limbsVal (t2.take ln.val.toNat)) (limbsVal (t1.take ld.val.toNat)))) →
      (array64 workPtr.val lhsSave ⋆ bnScrAny (workPtr.val + 792#64) ⋆
        array64 dstSlot.val dstXs' ⋆ R) m' →
      wp Γ Q X (k (rc, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64])
      "frat_bn_reduce_and_store" (rsArg, ln, ld, dstSlot, workPtr, ()) k) m :=
  ⟨fun res m' => wp Γ Q X (k res) m', X,
    hCallee _ m _ _ ⟨lhsSave, p1, p2, t1, t2, ga, gb, q, r, g, dstXs, R,
      hrs, hln, hld, hdst, hlhs, hwf, hm, hk⟩,
    fun _ _ h => h, fun _ _ _ _ h => h⟩

public theorem frat_bn_swap_call_wp {Γ : Env}
    (hCallee : Γ.Has "frat_bn_swap_num_den" fratBnSwapNumDenSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost}
    {slotPtr tmpPtr : Arg Val i64} {k : Tup Val [] → Expr Val Cont rs} {m : Mem 64}
    (slotXs tmpXs : List (BitVec 64)) (a : Rat) {R : Mem 64 → Prop}
    (ha : a ≠ 0) (hslot : BnSlotInv slotXs a) (htmp : tmpXs.length = 100)
    (hm : (array64 slotPtr.val slotXs ⋆ array64 tmpPtr.val tmpXs ⋆ R) m)
    (hk : ∀ slotXs' tmpXs' m',
      tmpXs'.length = 100 → BnSlotInv slotXs' a⁻¹ →
      (array64 slotPtr.val slotXs' ⋆ array64 tmpPtr.val tmpXs' ⋆ R) m' →
      wp Γ Q X (k ()) m') :
    wp Γ Q X (Expr.call (as := [i64, i64]) (bs := []) "frat_bn_swap_num_den"
      (slotPtr, tmpPtr, ()) k) m :=
  ⟨fun res m' => wp Γ Q X (k res) m', X,
    hCallee _ m _ _ ⟨slotXs, tmpXs, a, R, ha, hslot, htmp, hm, hk⟩,
    fun _ _ h => h, fun _ _ _ _ h => h⟩

/-! ## 2. `99`-Word BigNum Slot Decomposition & `BnSlotInv` Constructors -/

public theorem bnSlot_split3 (slotPtr : BitVec 64) (xs : List (BitVec 64))
    (hlen : xs.length = 99) :
    ∃ hdr num den : List (BitVec 64),
      hdr = xs.take 3 ∧ num = xs.extract 3 51 ∧ den = xs.drop 51 ∧
      hdr.length = 3 ∧ num.length = 48 ∧ den.length = 48 ∧
      hdr[0]! = xs[0]! ∧ hdr[1]! = xs[1]! ∧ hdr[2]! = xs[2]! ∧
      (∀ k ≤ 48, num.take k = xs.extract 3 (3 + k)) ∧
      (∀ k ≤ 48, den.take k = xs.extract 51 (51 + k)) ∧
      array64 slotPtr xs =
        (array64 slotPtr hdr ⋆
          array64 (slotPtr + 24#64) num ⋆
          array64 (slotPtr + 408#64) den) := by
  have h1 : (xs.take 3).length = 3 := List.length_take_of_le (by omega)
  have h2 : (xs.extract 3 51).length = 48 := by
    rw [List.extract_eq_take_drop, List.length_take, List.length_drop]; omega
  have h3 : (xs.drop 51).length = 48 := by rw [List.length_drop]; omega
  have hg0 : (xs.take 3)[0]! = xs[0]! := by
    rw [getElem!_pos _ 0 (by omega), getElem!_pos _ 0 (by omega), List.getElem_take]
  have hg1 : (xs.take 3)[1]! = xs[1]! := by
    rw [getElem!_pos _ 1 (by omega), getElem!_pos _ 1 (by omega), List.getElem_take]
  have hg2 : (xs.take 3)[2]! = xs[2]! := by
    rw [getElem!_pos _ 2 (by omega), getElem!_pos _ 2 (by omega), List.getElem_take]
  refine ⟨xs.take 3, xs.extract 3 51, xs.drop 51, rfl, rfl, rfl, h1, h2, h3, hg0, hg1, hg2,
    ?_, ?_, ?_⟩
  · intro k hk
    rw [List.extract_eq_take_drop, List.extract_eq_take_drop, List.take_take,
      Nat.add_sub_cancel_left, Nat.min_eq_left (by omega)]
  · intro k _
    rw [List.extract_eq_take_drop, Nat.add_sub_cancel_left]
  · simpa only [show BitVec.ofNat 64 (8 * 3) = 24#64 by decide,
      show BitVec.ofNat 64 (8 * (3 + 48)) = 408#64 by decide] using
      array64_extract_range slotPtr xs 3 48 (by omega)

public theorem bnSlot_join3 (slotPtr : BitVec 64) (hdr num den : List (BitVec 64))
    (hh : hdr.length = 3) (hn : num.length = 48) (hd : den.length = 48) :
    (hdr ++ num ++ den).length = 99 ∧
    (array64 slotPtr hdr ⋆
      array64 (slotPtr + 24#64) num ⋆
      array64 (slotPtr + 408#64) den) =
      array64 slotPtr (hdr ++ num ++ den) := by
  refine ⟨by simp [hh, hn, hd], ?_⟩
  simpa only [show BitVec.ofNat 64 (8 * 3) = 24#64 by decide,
    show BitVec.ofNat 64 (8 * (3 + 48)) = 408#64 by decide] using
    array64_join3 slotPtr hdr num den 3 48 hh hn

public theorem bnSlotInv_of_parts {s rn rd : BitVec 64} {num den : List (BitVec 64)} {q : Rat}
    (hnL : num.length = 48) (hdL : den.length = 48)
    (hrn : rn.toNat ≤ 48) (hrd1 : 1 ≤ rd.toNat) (hrd48 : rd.toNat ≤ 48)
    (hllN : limbLenNat (limbsVal (num.take rn.toNat)) = rn.toNat)
    (hllD : limbLenNat (limbsVal (den.take rd.toNat)) = rd.toNat)
    (hs : s = 0#64 ∨ (s = 1#64 ∧ 0 < limbsVal (num.take rn.toNat)))
    (hdPos : 0 < limbsVal (den.take rd.toNat))
    (hq : q = ratOfSigned (s == 1#64) (limbsVal (num.take rn.toNat))
      (limbsVal (den.take rd.toNat))) :
    BnSlotInv ([s, rn, rd] ++ num ++ den) q := by
  have hlen : ([s, rn, rd] ++ num ++ den).length = 99 := by simp [hnL, hdL]
  have hx0 : ([s, rn, rd] ++ num ++ den)[0]! = s := rfl
  have hx1 : ([s, rn, rd] ++ num ++ den)[1]! = rn := rfl
  have hx2 : ([s, rn, rd] ++ num ++ den)[2]! = rd := rfl
  have hexN : ([s, rn, rd] ++ num ++ den).extract 3 (3 + rn.toNat) = num.take rn.toNat := by
    rw [List.extract_eq_take_drop, Nat.add_sub_cancel_left, List.append_assoc,
      List.drop_append, show [s, rn, rd].length = 3 from rfl,
      List.drop_of_length_le (by simp), Nat.sub_self, List.nil_append, List.drop_zero,
      List.take_append_of_le_length (by omega)]
  have hexD : ([s, rn, rd] ++ num ++ den).extract 51 (51 + rd.toNat) = den.take rd.toNat := by
    rw [List.extract_eq_take_drop, Nat.add_sub_cancel_left,
      List.drop_append, show ([s, rn, rd] ++ num).length = 51 by simp [hnL],
      List.drop_of_length_le (by simp [hnL]), Nat.sub_self, List.nil_append, List.drop_zero]
  unfold BnSlotInv
  rw [hx0, hx1, hx2, hexN, hexD]
  exact ⟨hlen, hrn, hrd1, hrd48, hllN, hllD, hs, hdPos, hq⟩

public theorem bnSlotInv_zero {num den : List (BitVec 64)}
    (hnL : num.length = 48) (hdL : den.length = 48) (hd0 : den[0]! = 1#64) :
    BnSlotInv ([0#64, 0#64, 1#64] ++ num ++ den) 0 := by
  have hden1 : den.take 1 = [1#64] := by
    cases den with
    | nil => simp at hdL
    | cons d _ =>
      have : d = 1#64 := by simpa using hd0
      subst this; rfl
  refine bnSlotInv_of_parts hnL hdL (by decide) (by decide) (by decide) ?_ ?_ (Or.inl rfl) ?_ ?_
  · rw [show (0#64 : BitVec 64).toNat = 0 from rfl, List.take_zero, limbsVal_nil, limbLenNat_zero]
  · rw [show (1#64 : BitVec 64).toNat = 1 from rfl, hden1, limbsVal_singleton]
    exact limbLenNat_eq_one_of_pos_lt (by decide) (by decide)
  · rw [show (1#64 : BitVec 64).toNat = 1 from rfl, hden1, limbsVal_singleton]; decide
  · rw [show (0#64 : BitVec 64).toNat = 0 from rfl, List.take_zero, limbsVal_nil,
      ratOfSigned_zero_num]

public theorem bnSlotInv_one {num den : List (BitVec 64)}
    (hnL : num.length = 48) (hdL : den.length = 48)
    (hn0 : num[0]! = 1#64) (hd0 : den[0]! = 1#64) :
    BnSlotInv ([0#64, 1#64, 1#64] ++ num ++ den) 1 := by
  have hnum1 : num.take 1 = [1#64] := by
    cases num with
    | nil => simp at hnL
    | cons x _ =>
      have hx : x = 1#64 := by simpa using hn0
      rw [hx]; rfl
  have hden1 : den.take 1 = [1#64] := by
    cases den with
    | nil => simp at hdL
    | cons d _ =>
      have hd : d = 1#64 := by simpa using hd0
      rw [hd]; rfl
  refine bnSlotInv_of_parts hnL hdL (by decide) (by decide) (by decide) ?_ ?_ (Or.inl rfl) ?_ ?_
  · rw [show (1#64 : BitVec 64).toNat = 1 from rfl, hnum1, limbsVal_singleton]
    exact limbLenNat_eq_one_of_pos_lt (by decide) (by decide)
  · rw [show (1#64 : BitVec 64).toNat = 1 from rfl, hden1, limbsVal_singleton]
    exact limbLenNat_eq_one_of_pos_lt (by decide) (by decide)
  · rw [show (1#64 : BitVec 64).toNat = 1 from rfl, hden1, limbsVal_singleton]; decide
  · rw [show (1#64 : BitVec 64).toNat = 1 from rfl, hnum1, hden1, limbsVal_singleton]
    exact ratOfSigned_one.symm

/-! ## 3. `frat_bn_swap_num_den_wp` -/

public theorem frat_bn_swap_num_den_wp (Γ : Env) (hCopy : Γ.Has "bn_copy" bnCopySpec) :
    ∀ xs m Q X, fratBnSwapNumDenSpec xs m Q X →
      Func.wp Γ frat_bn_swap_num_den.body xs m Q X := by
  rintro ⟨slotPtr, tmpPtr, ⟨⟩⟩ m Q X ⟨slotXs, tmpXs, a, R, haNz, hslot, htmp, hm, hQ⟩
  rcases hslot with ⟨hslLen, hnLe, hd1, hdLe, hllN, hllD, hsInv, hdPos, haEq⟩
  obtain ⟨hdr, num, den, _, _, _, hhL, hnumL, hdenL, hg0, hg1, hg2, hnumTk, hdenTk, hsplit⟩ :=
    bnSlot_split3 slotPtr slotXs hslLen
  have hnPos : 0 < limbsVal (slotXs.extract 3 (3 + slotXs[1]!.toNat)) := by
    by_cases hn0 : limbsVal (slotXs.extract 3 (3 + slotXs[1]!.toNat)) = 0
    · exfalso; apply haNz; rw [haEq, hn0, ratOfSigned_zero_num]
    · exact Nat.pos_of_ne_zero hn0
  have hn1 : 1 ≤ slotXs[1]!.toNat := by
    rw [← hllN]; exact (limbLenNat_pos_iff _).mpr hnPos
  have hmHdr : (array64 slotPtr hdr ⋆
      (array64 (slotPtr + 24#64) num ⋆ array64 (slotPtr + 408#64) den ⋆
        array64 tmpPtr tmpXs ⋆ R)) m := by
    rw [hsplit] at hm; framecalc using hm
  clear hm
  dsimp only [Func.wp, frat_bn_swap_num_den, frat_bn_swap_num_den_body]
  refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
  refine wp_load_array64 (i := 1) (by dsimp [Arg.val]) (by omega) hmHdr ?_
  refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
  refine wp_load_array64 (i := 2) (by dsimp [Arg.val]) (by omega) hmHdr ?_
  refine wp_step_add_i64 ?_
  have hhdr1 : hdr[1]'(by omega) = slotXs[1]! := by
    rw [← getElem!_pos hdr 1 (by omega)]; exact hg1
  have hhdr2 : hdr[2]'(by omega) = slotXs[2]! := by
    rw [← getElem!_pos hdr 2 (by omega)]; exact hg2
  apply frat_bn_copy_call_wp hCopy tmpXs num
    (R := array64 slotPtr hdr ⋆ array64 (slotPtr + 408#64) den ⋆ R)
    (by dsimp [Arg.val]; rw [hhdr1]; omega)
    (by dsimp [Arg.val]; rw [hhdr1]; omega)
    (by dsimp [Arg.val]; framecalc using hmHdr)
  intro m1 hm1
  dsimp only [Arg.val] at hm1 ⊢
  rw [hhdr1] at hm1
  obtain ⟨tmp1, htmp1Def⟩ : ∃ l, l = num.take slotXs[1]!.toNat ++ tmpXs.drop slotXs[1]!.toNat :=
    ⟨_, rfl⟩
  rw [← htmp1Def] at hm1
  have htmp1L : tmp1.length = 100 := by
    rw [htmp1Def, list_take_drop_len (by omega) (by omega), htmp]
  refine wp_step_add_i64 ?_; refine wp_step_add_i64 ?_
  apply frat_bn_copy_call_wp hCopy num den
    (R := array64 slotPtr hdr ⋆ array64 tmpPtr tmp1 ⋆ R)
    (by dsimp [Arg.val]; rw [hhdr2]; omega)
    (by dsimp [Arg.val]; rw [hhdr2]; omega)
    (by dsimp [Arg.val]; framecalc using hm1)
  intro m2 hm2
  dsimp only [Arg.val] at hm2 ⊢
  rw [hhdr2] at hm2
  obtain ⟨num1, hnum1Def⟩ : ∃ l, l = den.take slotXs[2]!.toNat ++ num.drop slotXs[2]!.toNat :=
    ⟨_, rfl⟩
  rw [← hnum1Def] at hm2
  have hnum1L : num1.length = 48 := by
    rw [hnum1Def, list_take_drop_len (by omega) (by omega), hnumL]
  refine wp_step_add_i64 ?_
  apply frat_bn_copy_call_wp hCopy den tmp1
    (R := array64 slotPtr hdr ⋆ array64 (slotPtr + 24#64) num1 ⋆ R)
    (by dsimp [Arg.val]; rw [hhdr1]; omega)
    (by dsimp [Arg.val]; rw [hhdr1]; omega)
    (by dsimp [Arg.val]; framecalc using hm2)
  intro m3 hm3
  dsimp only [Arg.val] at hm3 ⊢
  rw [hhdr1] at hm3
  obtain ⟨den1, hden1Def⟩ : ∃ l, l = tmp1.take slotXs[1]!.toNat ++ den.drop slotXs[1]!.toNat :=
    ⟨_, rfl⟩
  rw [← hden1Def] at hm3
  have hden1L : den1.length = 48 := by
    rw [hden1Def, list_take_drop_len (by omega) (by omega), hdenL]
  have hm3Hdr : (array64 slotPtr hdr ⋆
      (array64 (slotPtr + 24#64) num1 ⋆ array64 (slotPtr + 408#64) den1 ⋆
        array64 tmpPtr tmp1 ⋆ R)) m3 := by framecalc using hm3
  refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
  refine wp_store_array64 (i := 1) (by dsimp [Arg.val]) (by omega) hm3Hdr ?_
  intro m4 hm4
  refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
  refine wp_store_array64 (i := 2) (by dsimp [Arg.val]) (by rw [List.length_set]; omega) hm4 ?_
  intro m5 hm5
  rw [wp_ret]
  dsimp only [Arg.val] at hm5
  rw [hhdr1, hhdr2, list_len3_set12 hhL, hg0] at hm5
  have hj := bnSlot_join3 slotPtr [slotXs[0]!, slotXs[2]!, slotXs[1]!] num1 den1
    rfl hnum1L hden1L
  have hmFin : (array64 slotPtr ([slotXs[0]!, slotXs[2]!, slotXs[1]!] ++ num1 ++ den1) ⋆
      array64 tmpPtr tmp1 ⋆ R) m5 := by
    rw [← hj.2]; framecalc using hm5
  refine hQ _ tmp1 m5 htmp1L ?_ hmFin
  have hnum1_tk : num1.take slotXs[2]!.toNat = slotXs.extract 51 (51 + slotXs[2]!.toNat) := by
    rw [hnum1Def, list_take_drop_take (by omega), hdenTk _ hdLe]
  have hden1_tk : den1.take slotXs[1]!.toNat = slotXs.extract 3 (3 + slotXs[1]!.toNat) := by
    rw [hden1Def, list_take_drop_take (by omega), htmp1Def, list_take_drop_take (by omega),
      hnumTk _ hnLe]
  refine bnSlotInv_of_parts hnum1L hden1L hdLe hn1 hnLe ?_ ?_ ?_ (by rwa [hden1_tk]) ?_
  · rw [hnum1_tk]; exact hllD
  · rw [hden1_tk]; exact hllN
  · rw [hnum1_tk]; exact hsInv.elim Or.inl (fun h => Or.inr ⟨h.1, hdPos⟩)
  · rw [hnum1_tk, hden1_tk, haEq]
    exact ratOfSigned_inv (slotXs[0]! == 1#64) hnPos hdPos

/-! ## 4. `frat_bn_gcd_wp` -/

private theorem gcd_u64_single_limb {a0 b0 : BitVec 64} {aVal bVal : Nat}
    (ha1 : a0.toNat = aVal) (_hb1 : b0.toNat = bVal) (haPos : 0 < aVal) :
    let gVal := Nat.gcd aVal bVal
    limbLenNat gVal = 1 ∧ (BitVec.ofNat 64 gVal).toNat = gVal := by
  dsimp only
  have hgPos : 0 < Nat.gcd aVal bVal := Nat.gcd_pos_of_pos_left _ haPos
  have hgLt : Nat.gcd aVal bVal < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.gcd_le_left _ haPos) (ha1 ▸ a0.isLt)
  exact ⟨limbLenNat_eq_one_of_pos_lt hgPos hgLt,
    by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hgLt]⟩

private theorem frat_bn_gcd_loop_wp {Γ : Env}
    (hTrim : Γ.Has "bn_trim" bnTrimSpec)
    (hCopy : Γ.Has "bn_copy" bnCopySpec)
    (hDivMod : Γ.Has "bn_divmod" bnDivModSpec)
    (hU64 : Γ.Has "frat_u64_gcd" fratU64GcdSpec)
    {Q : Post [i64]} {X : XPost} {a b scrBase : BitVec 64}
    {aXs bXs gaInit gbInit q0 r0 g0 : List (BitVec 64)} {R : Mem 64 → Prop} {m2 : Mem 64}
    {aVal bVal tna tnb : Nat}
    (haPos : 0 < aVal) (hbPos : 0 < bVal)
    (hgaInitL : gaInit.length = 100) (hgbInitL : gbInit.length = 100)
    (hqL : q0.length = 100) (hrL : r0.length = 100) (hgL : g0.length = 100)
    (htna_eq : tna = limbLenNat aVal) (htnb_eq : tnb = limbLenNat bVal)
    (htna100 : tna ≤ 100) (htnb100 : tnb ≤ 100)
    (htna_to : (BitVec.ofNat 64 tna).toNat = tna)
    (htnb_to : (BitVec.ofNat 64 tnb).toNat = tnb)
    (hgaInitV : limbsVal (gaInit.take tna) = aVal)
    (hgbInitV : limbsVal (gbInit.take tnb) = bVal)
    (hm2 : (array64 a aXs ⋆ array64 b bXs ⋆ array64 (scrBase + 3200#64) gaInit ⋆
      array64 (scrBase + 4000#64) gbInit ⋆ array64 (scrBase + 4800#64) q0 ⋆
      array64 (scrBase + 5600#64) r0 ⋆ array64 (scrBase + 6400#64) g0 ⋆ R) m2)
    (hQ : ∀ ga' gb' q' r' g' m',
      ga'.length = 100 ∧ gb'.length = 100 ∧ q'.length = 100 ∧
      r'.length = 100 ∧ g'.length = 100 →
      limbLenNat (Nat.gcd aVal bVal) ≤ 100 →
      limbsVal (g'.take (limbLenNat (Nat.gcd aVal bVal))) = Nat.gcd aVal bVal →
      (array64 a aXs ⋆ array64 b bXs ⋆ bnGcdScrMem scrBase ga' gb' q' r' g' ⋆ R) m' →
      Q (BitVec.ofNat 64 (limbLenNat (Nat.gcd aVal bVal)), ()) m')
    {eLoop : Tup Cont [[i64, i64]] → Expr Val Cont [i64]}
    (heLoop : eLoop = fun (Jbrk : Tup Cont [[i64, i64]]) =>
      Expr.group
        (fun (Jloop : Tup Cont [[i64, i64]]) =>
          Blocks.cons (fun (st : Tup Val [i64, i64]) =>
            Expr.let_ (op2 (.cmp .ugt i64 Ty.bool) (Arg.var st.snd.fst) (Arg.imm 0#64)) fun p0 =>
            Expr.jnz (Arg.var p0.fst)
              (Expr.group
                (fun _ => Blocks.cons (fun (_ : Tup Val []) =>
                  Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := []) "bn_divmod"
                    (Arg.var (scrBase + 3200#64), Arg.var st.fst,
                     Arg.var (scrBase + 4000#64), Arg.var st.snd.fst,
                     Arg.var (scrBase + 4800#64), Arg.var (scrBase + 5600#64), ()) fun _ =>
                  Expr.call (as := [i64, i64]) (bs := [i64]) "bn_trim"
                    (Arg.var (scrBase + 5600#64), Arg.var st.snd.fst, ()) fun pnr =>
                  Expr.call (as := [i64, i64, i64]) (bs := []) "bn_copy"
                    (Arg.var (scrBase + 3200#64), Arg.var (scrBase + 4000#64),
                     Arg.var st.snd.fst, ()) fun _ =>
                  Expr.let_ (op2 (.cmp .eq i64 Ty.bool) (Arg.var pnr.fst) (Arg.imm 0#64)) fun pz =>
                  Expr.jnz (Arg.var pz.fst)
                    (Expr.jump Jbrk.fst (Arg.var st.snd.fst, Arg.var st.snd.fst, ()))
                    (Expr.call (as := [i64, i64, i64]) (bs := []) "bn_copy"
                      (Arg.var (scrBase + 4000#64), Arg.var (scrBase + 5600#64),
                       Arg.var pnr.fst, ()) fun _ =>
                      Expr.jump Jloop.fst (Arg.var st.snd.fst, Arg.var pnr.fst, ()))) Blocks.nil)
                fun Jdiv =>
                Expr.let_ (op2 (.cmp .eq i64 Ty.bool) (Arg.var st.fst) (Arg.imm 1#64)) fun p1 =>
                Expr.jnz (Arg.var p1.fst)
                  (Expr.let_ (op2 (.cmp .eq i64 Ty.bool) (Arg.var st.snd.fst) (Arg.imm 1#64))
                    fun p2 =>
                  Expr.jnz (Arg.var p2.fst)
                    (Expr.let_ (op2 (.mul i64) (Arg.imm 0#64) (Arg.imm 8#64)) fun pm1 =>
                    Expr.let_ (op2 (.add i64) (Arg.var (scrBase + 3200#64)) (Arg.var pm1.fst))
                      fun pa1 =>
                    Expr.load i64 (Arg.var pa1.fst) fun va =>
                    Expr.let_ (op2 (.mul i64) (Arg.imm 0#64) (Arg.imm 8#64)) fun pm2 =>
                    Expr.let_ (op2 (.add i64) (Arg.var (scrBase + 4000#64)) (Arg.var pm2.fst))
                      fun pa2 =>
                    Expr.load i64 (Arg.var pa2.fst) fun vb =>
                    Expr.call (as := [i64, i64]) (bs := [i64]) "frat_u64_gcd"
                      (Arg.var va, Arg.var vb, ()) fun pg =>
                    Expr.let_ (op2 (.mul i64) (Arg.imm 0#64) (Arg.imm 8#64)) fun pm3 =>
                    Expr.let_ (op2 (.add i64) (Arg.var (scrBase + 6400#64)) (Arg.var pm3.fst))
                      fun pa3 =>
                    Expr.store (Arg.var pg.fst) (Arg.var pa3.fst)
                      (Expr.ret (Arg.imm 1#64, ())))
                    (Expr.jump Jdiv.fst ()))
                  (Expr.jump Jdiv.fst ()))
              (Expr.jump Jbrk.fst (Arg.var st.fst, Arg.var st.snd.fst, ()))) Blocks.nil)
        fun Jloop =>
        Expr.jump Jloop.fst
          (Arg.var (BitVec.ofNat 64 tna), Arg.var (BitVec.ofNat 64 tnb), ())) :
    wp Γ Q X
      (Expr.group
        (fun _ => Blocks.cons (fun (pf : Tup Val [i64, i64]) =>
          Expr.call (as := [i64, i64, i64]) (bs := []) "bn_copy"
            (Arg.var (scrBase + 6400#64), Arg.var (scrBase + 3200#64), Arg.var pf.fst, ())
            fun _ => Expr.ret (Arg.var pf.fst, ())) Blocks.nil)
        eLoop) m2 := by
  subst heLoop
  let gVal := Nat.gcd aVal bVal
  intro ⟨Jbrk, ⟨⟩⟩ ⟨hJbrk, _⟩
  dsimp only
  have hAfterLoop : ∀ (naF nbF : BitVec 64) (gaF gbF qF rF : List (BitVec 64)) (mF : Mem 64),
      gaF.length = 100 → gbF.length = 100 → qF.length = 100 → rF.length = 100 →
      naF.toNat = limbLenNat gVal → naF.toNat ≤ 100 →
      limbsVal (gaF.take (limbLenNat gVal)) = gVal →
      (array64 a aXs ⋆ array64 b bXs ⋆ array64 (scrBase + 3200#64) gaF ⋆
        array64 (scrBase + 4000#64) gbF ⋆ array64 (scrBase + 4800#64) qF ⋆
        array64 (scrBase + 5600#64) rF ⋆ array64 (scrBase + 6400#64) g0 ⋆ R) mF →
      Jbrk (naF, nbF, ()) mF := by
    intro naF nbF gaF gbF qF rF mF hgaFL hgbFL hqFL hrFL hnaFEq hnaF100 hgaFV hmF
    apply hJbrk (naF, nbF, ()) mF
    apply frat_bn_copy_call_wp hCopy g0 gaF
      (R := array64 a aXs ⋆ array64 b bXs ⋆ array64 (scrBase + 4000#64) gbF ⋆
        array64 (scrBase + 4800#64) qF ⋆ array64 (scrBase + 5600#64) rF ⋆ R)
      (by dsimp [Arg.val]; omega)
      (by dsimp [Arg.val]; omega)
      (by dsimp [Arg.val]; framecalc using hmF)
    intro mOut hmOut
    rw [wp_ret]
    dsimp only [Arg.val] at hmOut ⊢
    obtain ⟨gOut, hgOutDef⟩ : ∃ l, l = gaF.take naF.toNat ++ g0.drop naF.toNat := ⟨_, rfl⟩
    rw [← hgOutDef] at hmOut
    have hgOutL : gOut.length = 100 := by
      rw [hgOutDef, list_take_drop_len (by omega) (by omega), hgL]
    have hnaF_bv : naF = BitVec.ofNat 64 (limbLenNat gVal) := by
      apply BitVec.eq_of_toNat_eq
      rw [hnaFEq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    change Q (naF, ()) mOut
    rw [hnaF_bv]
    refine hQ gaF gbF qF rF gOut mOut ⟨hgaFL, hgbFL, hqFL, hrFL, hgOutL⟩
      (by dsimp [gVal] at hnaFEq; omega) ?_ (by unfold bnGcdScrMem; framecalc using hmOut)
    change limbsVal (gOut.take (limbLenNat gVal)) = gVal
    rw [← hnaFEq, hgOutDef, list_take_drop_take (by omega), hnaFEq, hgaFV]
  let Inv : Nat → Tup Val [i64, i64] → Mem 64 → Prop :=
    fun bCur ⟨naC, nbC, ⟨⟩⟩ mL =>
      ∃ (aCur : Nat) (gaC gbC qC rC : List (BitVec 64)),
        0 < aCur ∧ 0 < bCur ∧
        gaC.length = 100 ∧ gbC.length = 100 ∧ qC.length = 100 ∧ rC.length = 100 ∧
        naC.toNat = limbLenNat aCur ∧ nbC.toNat = limbLenNat bCur ∧
        naC.toNat ≤ 100 ∧ nbC.toNat ≤ 100 ∧
        limbsVal (gaC.take (limbLenNat aCur)) = aCur ∧
        limbsVal (gbC.take (limbLenNat bCur)) = bCur ∧
        Nat.gcd aCur bCur = gVal ∧
        (array64 a aXs ⋆ array64 b bXs ⋆ array64 (scrBase + 3200#64) gaC ⋆
          array64 (scrBase + 4000#64) gbC ⋆ array64 (scrBase + 4800#64) qC ⋆
          array64 (scrBase + 5600#64) rC ⋆ array64 (scrBase + 6400#64) g0 ⋆ R) mL
  refine wp_loop_group Inv ?_ ?_
  · rintro Jloop bCur ⟨naC, nbC, ⟨⟩⟩ mL hIH
      ⟨aCur, gaC, gbC, qC, rC, haCPos, hbCPos, hgaCL, hgbCL, hqCL, hrCL,
        hnaCEq, hnbCEq, hnaC100, hnbC100, hgaCV, hgbCV, hgcdC, hmL⟩
    dsimp only [Blocks.get_here]
    have hnbCPos : 0 < nbC.toNat := by
      rw [hnbCEq]; exact (limbLenNat_pos_iff bCur).mpr hbCPos
    have hnaCPos : 0 < naC.toNat := by
      rw [hnaCEq]; exact (limbLenNat_pos_iff aCur).mpr haCPos
    refine wp_step_cmp_i64 .ugt ?_
    rw [wp_jnz]
    constructor
    · intro _
      intro ⟨Jdiv, ⟨⟩⟩ ⟨hJdiv, _⟩
      dsimp only
      have hDivPath : Jdiv () mL := by
        apply hJdiv () mL
        have hgbLast : gbC[nbC.toNat - 1]! ≠ 0#64 := by
          rw [hnbCEq]
          exact limb_last_nonzero_of_limbLenNat (by omega)
            (by rw [← hnbCEq]; exact hnbCPos) (by rw [hgbCV])
        apply frat_bn_divmod_call_wp hDivMod gaC gbC qC rC
          (R := array64 a aXs ⋆ array64 b bXs ⋆ array64 (scrBase + 6400#64) g0 ⋆ R)
          (by dsimp [Arg.val]; exact hnaCPos)
          (by dsimp [Arg.val]; exact hnbCPos)
          (by dsimp [Arg.val]; omega) (by dsimp [Arg.val]; omega)
          (by dsimp [Arg.val]; omega) (by dsimp [Arg.val]; omega)
          (by dsimp [Arg.val]; exact hgbLast)
          (by dsimp [Arg.val]; framecalc using hmL)
        intro qC1 rC1 mL1 hqC1L hrC1L _ hremV hmL1
        dsimp only [Arg.val] at hremV hmL1
        rw [hnaCEq, hnbCEq, hgaCV, hgbCV] at hremV
        apply frat_bn_trim_call_wp hTrim rC1
          (R := array64 a aXs ⋆ array64 b bXs ⋆ array64 (scrBase + 3200#64) gaC ⋆
            array64 (scrBase + 4000#64) gbC ⋆ array64 (scrBase + 4800#64) qC1 ⋆
            array64 (scrBase + 6400#64) g0 ⋆ R)
          (by dsimp [Arg.val]; omega)
          (by dsimp [Arg.val]; framecalc using hmL1)
        have htl_rem : trimLenLoop rC1 nbC.toNat = limbLenNat (aCur % bCur) := by
          rw [← hremV, ← hnbCEq]
          exact (limbLenNat_trimLenLoop (xs := rC1) (n := nbC.toNat) (by omega)).symm
        have hrem100 : limbLenNat (aCur % bCur) ≤ 100 :=
          Nat.le_trans
            (limbLenNat_mono (Nat.le_of_lt (Nat.mod_lt aCur hbCPos)))
            (hnbCEq ▸ hnbC100)
        have hnr_to : (BitVec.ofNat 64 (trimLenLoop rC1 nbC.toNat)).toNat =
            limbLenNat (aCur % bCur) := by
          rw [htl_rem, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        have hremTake : limbsVal (rC1.take (limbLenNat (aCur % bCur))) = aCur % bCur := by
          rw [← htl_rem, ← hremV, ← hnbCEq]
          exact limbsVal_trimLenLoop rC1 nbC.toNat (by omega)
        apply frat_bn_copy_call_wp hCopy gaC gbC
          (R := array64 a aXs ⋆ array64 b bXs ⋆ array64 (scrBase + 4800#64) qC1 ⋆
            array64 (scrBase + 5600#64) rC1 ⋆ array64 (scrBase + 6400#64) g0 ⋆ R)
          (by dsimp [Arg.val]; omega)
          (by dsimp [Arg.val]; omega)
          (by dsimp [Arg.val]; framecalc using hmL1)
        intro mL2 hmL2
        dsimp only [Arg.val] at hmL2
        obtain ⟨gaNext, hgaNDef⟩ : ∃ l, l = gbC.take nbC.toNat ++ gaC.drop nbC.toNat :=
          ⟨_, rfl⟩
        rw [← hgaNDef] at hmL2
        have hgaNextL : gaNext.length = 100 := by
          rw [hgaNDef, list_take_drop_len (by omega) (by omega), hgaCL]
        have hgaNextV : limbsVal (gaNext.take (limbLenNat bCur)) = bCur := by
          rw [hgaNDef, ← hnbCEq, list_take_drop_take (by omega), hnbCEq, hgbCV]
        have hgcdNext : Nat.gcd bCur (aCur % bCur) = gVal := by
          rw [Nat.gcd_comm, ← Nat.gcd_rec, Nat.gcd_comm]; exact hgcdC
        refine wp_step_cmp_i64 .eq ?_
        rw [wp_jnz]
        constructor
        · intro hnr0B
          rw [wp_jump]
          dsimp only [Arg.val, CmpOp.evalBits] at hnr0B
          have hnr0 : limbLenNat (aCur % bCur) = 0 := by
            have := congrArg BitVec.toNat (of_decide_eq_true hnr0B)
            simpa [hnr_to] using this
          have hmod0 : aCur % bCur = 0 := (limbLenNat_zero_iff _).mp hnr0
          have hbEqG : bCur = gVal := by
            rw [hmod0, Nat.gcd_zero_right] at hgcdNext; exact hgcdNext
          exact hAfterLoop nbC nbC gaNext gbC qC1 rC1 mL2
            hgaNextL hgbCL (by omega) (by omega) (hbEqG ▸ hnbCEq) hnbC100
            (hbEqG ▸ hgaNextV) (by framecalc using hmL2)
        · intro hnrNzB
          dsimp only [Arg.val, CmpOp.evalBits] at hnrNzB
          have hremPos : 0 < aCur % bCur := by
            have h := of_decide_eq_false hnrNzB
            by_cases h0 : aCur % bCur = 0
            · exfalso; apply h; rw [htl_rem, h0, limbLenNat_zero]
            · exact Nat.pos_of_ne_zero h0
          apply frat_bn_copy_call_wp hCopy gbC rC1
            (R := array64 a aXs ⋆ array64 b bXs ⋆ array64 (scrBase + 3200#64) gaNext ⋆
              array64 (scrBase + 4800#64) qC1 ⋆ array64 (scrBase + 6400#64) g0 ⋆ R)
            (by dsimp [Arg.val]; rw [hnr_to]; omega)
            (by dsimp [Arg.val]; rw [hnr_to]; omega)
            (by dsimp [Arg.val]; framecalc using hmL2)
          intro mL3 hmL3
          rw [wp_jump]
          dsimp only [Arg.val] at hmL3
          rw [hnr_to] at hmL3
          obtain ⟨gbNext, hgbNDef⟩ :
              ∃ l, l = rC1.take (limbLenNat (aCur % bCur)) ++
                gbC.drop (limbLenNat (aCur % bCur)) := ⟨_, rfl⟩
          rw [← hgbNDef] at hmL3
          have hgbNextL : gbNext.length = 100 := by
            rw [hgbNDef, list_take_drop_len (by omega) (by omega), hgbCL]
          have hgbNextV : limbsVal (gbNext.take (limbLenNat (aCur % bCur))) =
              aCur % bCur := by
            rw [hgbNDef, list_take_drop_take (by omega), hremTake]
          exact hIH (aCur % bCur)
            (nbC, BitVec.ofNat 64 (trimLenLoop rC1 nbC.toNat), ()) mL3
            (Nat.mod_lt aCur hbCPos)
            ⟨bCur, gaNext, gbNext, qC1, rC1, hbCPos, hremPos, hgaNextL, hgbNextL,
              by omega, by omega, hnbCEq, hnr_to, hnbC100,
              by rw [hnr_to]; exact hrem100, hgaNextV, hgbNextV, hgcdNext,
              by framecalc using hmL3⟩
      refine wp_step_cmp_i64 .eq ?_
      rw [wp_jnz]
      constructor
      · intro hna1B
        dsimp only [Arg.val, CmpOp.evalBits] at hna1B
        have hna1 : naC.toNat = 1 := by
          have h := of_decide_eq_true hna1B; subst h; rfl
        refine wp_step_cmp_i64 .eq ?_
        rw [wp_jnz]
        constructor
        · intro hnb1B
          dsimp only [Arg.val, CmpOp.evalBits] at hnb1B
          have hnb1 : nbC.toNat = 1 := by
            have h := of_decide_eq_true hnb1B; subst h; rfl
          have hmGa : (array64 (scrBase + 3200#64) gaC ⋆
              (array64 a aXs ⋆ array64 b bXs ⋆ array64 (scrBase + 4000#64) gbC ⋆
                array64 (scrBase + 4800#64) qC ⋆ array64 (scrBase + 5600#64) rC ⋆
                array64 (scrBase + 6400#64) g0 ⋆ R)) mL := by framecalc using hmL
          have hmGb : (array64 (scrBase + 4000#64) gbC ⋆
              (array64 a aXs ⋆ array64 b bXs ⋆ array64 (scrBase + 3200#64) gaC ⋆
                array64 (scrBase + 4800#64) qC ⋆ array64 (scrBase + 5600#64) rC ⋆
                array64 (scrBase + 6400#64) g0 ⋆ R)) mL := by framecalc using hmL
          have hmG0 : (array64 (scrBase + 6400#64) g0 ⋆
              (array64 a aXs ⋆ array64 b bXs ⋆ array64 (scrBase + 3200#64) gaC ⋆
                array64 (scrBase + 4000#64) gbC ⋆ array64 (scrBase + 4800#64) qC ⋆
                array64 (scrBase + 5600#64) rC ⋆ R)) mL := by framecalc using hmL
          refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
          refine wp_load_array64 (i := 0) (by dsimp [Arg.val]) (by omega) hmGa ?_
          refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
          refine wp_load_array64 (i := 0) (by dsimp [Arg.val]) (by omega) hmGb ?_
          apply frat_u64_gcd_call_wp hU64
          refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
          refine wp_store_array64 (i := 0) (by dsimp [Arg.val]) (by omega) hmG0 ?_
          intro mOut hmOut
          rw [wp_ret]
          dsimp only [Arg.val] at hmOut
          have ha0V : (gaC[0]'(by omega)).toNat = aCur := by
            have h1 : gaC.take 1 = [gaC[0]'(by omega)] := by
              cases gaC with | nil => simp at hgaCL | cons _ _ => rfl
            rw [← hnaCEq, hna1, h1, limbsVal_singleton] at hgaCV; exact hgaCV
          have hb0V : (gbC[0]'(by omega)).toNat = bCur := by
            have h1 : gbC.take 1 = [gbC[0]'(by omega)] := by
              cases gbC with | nil => simp at hgbCL | cons _ _ => rfl
            rw [← hnbCEq, hnb1, h1, limbsVal_singleton] at hgbCV; exact hgbCV
          obtain ⟨hgl1, hgTo⟩ := gcd_u64_single_limb ha0V hb0V haCPos
          rw [hgcdC] at hgl1 hgTo
          change Q (1#64, ()) mOut
          rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 (limbLenNat gVal) by rw [hgl1]]
          let gOut := g0.set 0 (BitVec.ofNat 64
            (Nat.gcd (gaC[0]'(by omega)).toNat (gbC[0]'(by omega)).toNat))
          refine hQ gaC gbC qC rC gOut mOut
            ⟨hgaCL, hgbCL, hqCL, hrCL, by simp [gOut, hgL]⟩
            (by change limbLenNat gVal ≤ 100; rw [hgl1]; decide) ?_
            (by unfold bnGcdScrMem; dsimp [gOut]; framecalc using hmOut)
          change limbsVal (gOut.take (limbLenNat gVal)) = gVal
          rw [hgl1]
          have hgTake1 : gOut.take 1 = [BitVec.ofNat 64 gVal] := by
            dsimp [gOut]; rw [ha0V, hb0V, hgcdC]
            cases g0 with | nil => simp at hgL | cons _ _ => rfl
          rw [hgTake1, limbsVal_singleton, hgTo]
        · intro _; rw [wp_jump]; exact hDivPath
      · intro _; rw [wp_jump]; exact hDivPath
    · intro hnbLeB
      exfalso
      dsimp only [Arg.val, CmpOp.evalBits, BitVec.ult] at hnbLeB
      exact (of_decide_eq_false hnbLeB) hnbCPos
  · intro Jloop hJloop
    rw [wp_jump]
    exact hJloop bVal (BitVec.ofNat 64 tna, BitVec.ofNat 64 tnb, ()) m2
      ⟨aVal, gaInit, gbInit, q0, r0, haPos, hbPos, hgaInitL, hgbInitL, hqL, hrL,
        by rw [htna_to, htna_eq], by rw [htnb_to, htnb_eq],
        by rw [htna_to]; exact htna100, by rw [htnb_to]; exact htnb100,
        by rw [← htna_eq]; exact hgaInitV, by rw [← htnb_eq]; exact hgbInitV,
        rfl, by framecalc using hm2⟩

public theorem frat_bn_gcd_wp (Γ : Env)
    (hTrim : Γ.Has "bn_trim" bnTrimSpec)
    (hCopy : Γ.Has "bn_copy" bnCopySpec)
    (hDivMod : Γ.Has "bn_divmod" bnDivModSpec)
    (hU64 : Γ.Has "frat_u64_gcd" fratU64GcdSpec) :
    ∀ xs m Q X, fratBnGcdSpec xs m Q X →
      Func.wp Γ frat_bn_gcd.body xs m Q X := by
  rintro ⟨a, na0, b, nb0, scrBase, ⟨⟩⟩ m Q X
    ⟨aXs, bXs, ga0, gb0, q0, r0, g0, R, hnaL, hnbL, hna100, hnb100,
      hgaL, hgbL, hqL, hrL, hgL, hm, hQ⟩
  let aVal := limbsVal (aXs.take na0.toNat)
  let bVal := limbsVal (bXs.take nb0.toNat)
  let gVal := Nat.gcd aVal bVal
  unfold bnGcdScrMem at hm
  dsimp only [Func.wp, frat_bn_gcd, frat_bn_gcd_body]
  t_wp_unfold
  apply frat_bn_trim_call_wp hTrim aXs (by dsimp [Arg.val]; exact hnaL)
    (by dsimp [Arg.val]; framecalc using hm)
  apply frat_bn_trim_call_wp hTrim bXs (by dsimp [Arg.val]; exact hnbL)
    (by dsimp [Arg.val]; framecalc using hm)
  let tna := trimLenLoop aXs na0.toNat
  let tnb := trimLenLoop bXs nb0.toNat
  have htna_le : tna ≤ na0.toNat := trimLenLoop_le aXs na0.toNat
  have htnb_le : tnb ≤ nb0.toNat := trimLenLoop_le bXs nb0.toNat
  have htna_eq : tna = limbLenNat aVal :=
    (limbLenNat_trimLenLoop (xs := aXs) (n := na0.toNat) hnaL).symm
  have htnb_eq : tnb = limbLenNat bVal :=
    (limbLenNat_trimLenLoop (xs := bXs) (n := nb0.toNat) hnbL).symm
  have htna100 : tna ≤ 100 := Nat.le_trans htna_le hna100
  have htnb100 : tnb ≤ 100 := Nat.le_trans htnb_le hnb100
  have htna_to : (BitVec.ofNat 64 tna).toNat = tna := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have htnb_to : (BitVec.ofNat 64 tnb).toNat = tnb := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have ha_take : limbsVal (aXs.take tna) = aVal := limbsVal_trimLenLoop aXs na0.toNat hnaL
  have hb_take : limbsVal (bXs.take tnb) = bVal := limbsVal_trimLenLoop bXs nb0.toNat hnbL
  refine wp_step_cmp_i64 .eq ?_
  rw [wp_jnz]
  constructor
  · intro hna0B
    dsimp only [Arg.val, CmpOp.evalBits] at hna0B
    have htna0 : tna = 0 := by
      have := congrArg BitVec.toNat (of_decide_eq_true hna0B)
      simpa [tna, htna_to] using this
    have haVal0 : aVal = 0 := (limbLenNat_zero_iff aVal).mp (htna_eq ▸ htna0)
    have hgEq : gVal = bVal := by dsimp [gVal]; rw [haVal0, Nat.gcd_zero_left]
    apply frat_bn_copy_call_wp hCopy g0 bXs
      (R := array64 a aXs ⋆ array64 (scrBase + 3200#64) ga0 ⋆
        array64 (scrBase + 4000#64) gb0 ⋆ array64 (scrBase + 4800#64) q0 ⋆
        array64 (scrBase + 5600#64) r0 ⋆ R)
      (by dsimp [Arg.val]; rw [show trimLenLoop bXs nb0.toNat = tnb from rfl, htnb_to, hgL]; omega)
      (by dsimp [Arg.val]; rw [show trimLenLoop bXs nb0.toNat = tnb from rfl, htnb_to]; omega)
      (by dsimp [Arg.val]; framecalc using hm)
    intro m1 hm1
    rw [wp_ret]
    dsimp only [Arg.val] at hm1 ⊢
    rw [show trimLenLoop bXs nb0.toNat = tnb from rfl, htnb_to] at hm1
    obtain ⟨g1, hg1Def⟩ : ∃ l, l = bXs.take tnb ++ g0.drop tnb := ⟨_, rfl⟩
    rw [← hg1Def] at hm1
    have hg1L : g1.length = 100 := by
      rw [hg1Def, list_take_drop_len (by omega) (by omega), hgL]
    have hgl : limbLenNat gVal = tnb := by rw [hgEq, ← htnb_eq]
    change Q (BitVec.ofNat 64 tnb, ()) m1
    rw [← hgl]
    refine hQ ga0 gb0 q0 r0 g1 m1 ⟨hgaL, hgbL, hqL, hrL, hg1L⟩
      (by change limbLenNat gVal ≤ 100; rw [hgl]; exact htnb100) ?_
      (by unfold bnGcdScrMem; framecalc using hm1)
    change limbsVal (g1.take (limbLenNat gVal)) = gVal
    rw [hgl, hg1Def, list_take_drop_take (by omega), hb_take, hgEq]
  · intro hnaNzB
    dsimp only [Arg.val, CmpOp.evalBits] at hnaNzB
    have htnaPos : 0 < tna := by
      have h := of_decide_eq_false hnaNzB
      by_cases h0 : tna = 0
      · exfalso; apply h; dsimp [tna] at h0; rw [h0]; rfl
      · exact Nat.pos_of_ne_zero h0
    have haPos : 0 < aVal := (limbLenNat_pos_iff aVal).mp (htna_eq ▸ htnaPos)
    refine wp_step_cmp_i64 .eq ?_
    rw [wp_jnz]
    constructor
    · intro hnb0B
      dsimp only [Arg.val, CmpOp.evalBits] at hnb0B
      have htnb0 : tnb = 0 := by
        have := congrArg BitVec.toNat (of_decide_eq_true hnb0B)
        simpa [tnb, htnb_to] using this
      have hbVal0 : bVal = 0 := (limbLenNat_zero_iff bVal).mp (htnb_eq ▸ htnb0)
      have hgEq : gVal = aVal := by dsimp [gVal]; rw [hbVal0, Nat.gcd_zero_right]
      apply frat_bn_copy_call_wp hCopy g0 aXs
        (R := array64 b bXs ⋆ array64 (scrBase + 3200#64) ga0 ⋆
          array64 (scrBase + 4000#64) gb0 ⋆ array64 (scrBase + 4800#64) q0 ⋆
          array64 (scrBase + 5600#64) r0 ⋆ R)
        (by dsimp [Arg.val]; rw [show trimLenLoop aXs na0.toNat = tna from rfl, htna_to]; omega)
        (by dsimp [Arg.val]; rw [show trimLenLoop aXs na0.toNat = tna from rfl, htna_to]; omega)
        (by dsimp [Arg.val]; framecalc using hm)
      intro m1 hm1
      rw [wp_ret]
      dsimp only [Arg.val] at hm1 ⊢
      rw [show trimLenLoop aXs na0.toNat = tna from rfl, htna_to] at hm1
      obtain ⟨g1, hg1Def⟩ : ∃ l, l = aXs.take tna ++ g0.drop tna := ⟨_, rfl⟩
      rw [← hg1Def] at hm1
      have hg1L : g1.length = 100 := by
        rw [hg1Def, list_take_drop_len (by omega) (by omega), hgL]
      have hgl : limbLenNat gVal = tna := by rw [hgEq, ← htna_eq]
      change Q (BitVec.ofNat 64 tna, ()) m1
      rw [← hgl]
      refine hQ ga0 gb0 q0 r0 g1 m1 ⟨hgaL, hgbL, hqL, hrL, hg1L⟩
        (by change limbLenNat gVal ≤ 100; rw [hgl]; exact htna100) ?_
        (by unfold bnGcdScrMem; framecalc using hm1)
      change limbsVal (g1.take (limbLenNat gVal)) = gVal
      rw [hgl, hg1Def, list_take_drop_take (by omega), ha_take, hgEq]
    · intro hnbNzB
      dsimp only [Arg.val, CmpOp.evalBits] at hnbNzB
      have htnbPos : 0 < tnb := by
        have h := of_decide_eq_false hnbNzB
        by_cases h0 : tnb = 0
        · exfalso; apply h; dsimp [tnb] at h0; rw [h0]; rfl
        · exact Nat.pos_of_ne_zero h0
      have hbPos : 0 < bVal := (limbLenNat_pos_iff bVal).mp (htnb_eq ▸ htnbPos)
      intro ⟨Jmain, ⟨⟩⟩ ⟨hJmain, _⟩
      dsimp only
      have hMainPath : Jmain () m := by
        apply hJmain () m
        apply frat_bn_copy_call_wp hCopy ga0 aXs
          (R := array64 b bXs ⋆ array64 (scrBase + 4000#64) gb0 ⋆
            array64 (scrBase + 4800#64) q0 ⋆ array64 (scrBase + 5600#64) r0 ⋆
            array64 (scrBase + 6400#64) g0 ⋆ R)
          (by dsimp [Arg.val]; rw [show trimLenLoop aXs na0.toNat = tna from rfl, htna_to]; omega)
          (by dsimp [Arg.val]; rw [show trimLenLoop aXs na0.toNat = tna from rfl, htna_to]; omega)
          (by dsimp [Arg.val]; framecalc using hm)
        intro m1 hm1
        dsimp only [Arg.val] at hm1
        rw [show trimLenLoop aXs na0.toNat = tna from rfl, htna_to] at hm1
        obtain ⟨gaInit, hgaIDef⟩ : ∃ l, l = aXs.take tna ++ ga0.drop tna := ⟨_, rfl⟩
        rw [← hgaIDef] at hm1
        have hgaInitL : gaInit.length = 100 := by
          rw [hgaIDef, list_take_drop_len (by omega) (by omega), hgaL]
        have hgaInitV : limbsVal (gaInit.take tna) = aVal := by
          rw [hgaIDef, list_take_drop_take (by omega), ha_take]
        apply frat_bn_copy_call_wp hCopy gb0 bXs
          (R := array64 a aXs ⋆ array64 (scrBase + 3200#64) gaInit ⋆
            array64 (scrBase + 4800#64) q0 ⋆ array64 (scrBase + 5600#64) r0 ⋆
            array64 (scrBase + 6400#64) g0 ⋆ R)
          (by dsimp [Arg.val]; rw [show trimLenLoop bXs nb0.toNat = tnb from rfl, htnb_to]; omega)
          (by dsimp [Arg.val]; rw [show trimLenLoop bXs nb0.toNat = tnb from rfl, htnb_to]; omega)
          (by dsimp [Arg.val]; framecalc using hm1)
        intro m2 hm2
        dsimp only [Arg.val] at hm2
        rw [show trimLenLoop bXs nb0.toNat = tnb from rfl, htnb_to] at hm2
        obtain ⟨gbInit, hgbIDef⟩ : ∃ l, l = bXs.take tnb ++ gb0.drop tnb := ⟨_, rfl⟩
        rw [← hgbIDef] at hm2
        have hgbInitL : gbInit.length = 100 := by
          rw [hgbIDef, list_take_drop_len (by omega) (by omega), hgbL]
        have hgbInitV : limbsVal (gbInit.take tnb) = bVal := by
          rw [hgbIDef, list_take_drop_take (by omega), hb_take]
        exact frat_bn_gcd_loop_wp hTrim hCopy hDivMod hU64 haPos hbPos
          hgaInitL hgbInitL hqL hrL hgL htna_eq htnb_eq htna100 htnb100 htna_to htnb_to
          hgaInitV hgbInitV (by framecalc using hm2) hQ rfl
      refine wp_step_cmp_i64 .eq ?_
      rw [wp_jnz]
      constructor
      · intro hna1B
        dsimp only [Arg.val, CmpOp.evalBits] at hna1B
        have htna1 : tna = 1 := by
          have := congrArg BitVec.toNat (of_decide_eq_true hna1B)
          simpa [tna, htna_to] using this
        refine wp_step_cmp_i64 .eq ?_
        rw [wp_jnz]
        constructor
        · intro hnb1B
          dsimp only [Arg.val, CmpOp.evalBits] at hnb1B
          have htnb1 : tnb = 1 := by
            have := congrArg BitVec.toNat (of_decide_eq_true hnb1B)
            simpa [tnb, htnb_to] using this
          have haLen1 : 1 ≤ aXs.length := by omega
          have hbLen1 : 1 ≤ bXs.length := by omega
          have hmA : (array64 a aXs ⋆
              (array64 b bXs ⋆ array64 (scrBase + 3200#64) ga0 ⋆
                array64 (scrBase + 4000#64) gb0 ⋆ array64 (scrBase + 4800#64) q0 ⋆
                array64 (scrBase + 5600#64) r0 ⋆ array64 (scrBase + 6400#64) g0 ⋆ R)) m := by
            framecalc using hm
          have hmB : (array64 b bXs ⋆
              (array64 a aXs ⋆ array64 (scrBase + 3200#64) ga0 ⋆
                array64 (scrBase + 4000#64) gb0 ⋆ array64 (scrBase + 4800#64) q0 ⋆
                array64 (scrBase + 5600#64) r0 ⋆ array64 (scrBase + 6400#64) g0 ⋆ R)) m := by
            framecalc using hm
          have hmG : (array64 (scrBase + 6400#64) g0 ⋆
              (array64 a aXs ⋆ array64 b bXs ⋆ array64 (scrBase + 3200#64) ga0 ⋆
                array64 (scrBase + 4000#64) gb0 ⋆ array64 (scrBase + 4800#64) q0 ⋆
                array64 (scrBase + 5600#64) r0 ⋆ R)) m := by
            framecalc using hm
          refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
          refine wp_load_array64 (i := 0) (by dsimp [Arg.val]) haLen1 hmA ?_
          refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
          refine wp_load_array64 (i := 0) (by dsimp [Arg.val]) hbLen1 hmB ?_
          apply frat_u64_gcd_call_wp hU64
          refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
          refine wp_store_array64 (i := 0) (by dsimp [Arg.val]) (by omega) hmG ?_
          intro mOut hmOut
          rw [wp_ret]
          dsimp only [Arg.val] at hmOut
          have ha0V : (aXs[0]'haLen1).toNat = aVal := by
            have h1 : aXs.take 1 = [aXs[0]'haLen1] := by
              cases aXs with | nil => simp at haLen1 | cons _ _ => rfl
            rw [htna1, h1, limbsVal_singleton] at ha_take; exact ha_take
          have hb0V : (bXs[0]'hbLen1).toNat = bVal := by
            have h1 : bXs.take 1 = [bXs[0]'hbLen1] := by
              cases bXs with | nil => simp at hbLen1 | cons _ _ => rfl
            rw [htnb1, h1, limbsVal_singleton] at hb_take; exact hb_take
          obtain ⟨hgl1, hgTo⟩ := gcd_u64_single_limb ha0V hb0V haPos
          change Q (1#64, ()) mOut
          rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 (limbLenNat gVal) by rw [hgl1]]
          let gOut := g0.set 0 (BitVec.ofNat 64
            (Nat.gcd (aXs[0]'haLen1).toNat (bXs[0]'hbLen1).toNat))
          refine hQ ga0 gb0 q0 r0 gOut mOut
            ⟨hgaL, hgbL, hqL, hrL, by simp [gOut, hgL]⟩
            (by change limbLenNat gVal ≤ 100; rw [hgl1]; decide) ?_
            (by unfold bnGcdScrMem; dsimp [gOut]; framecalc using hmOut)
          change limbsVal (gOut.take (limbLenNat gVal)) = gVal
          rw [hgl1]
          have hgTake1 : gOut.take 1 = [BitVec.ofNat 64 gVal] := by
            dsimp [gOut]; rw [ha0V, hb0V]
            cases g0 with | nil => simp at hgL | cons _ _ => rfl
          rw [hgTake1, limbsVal_singleton, hgTo]
        · intro _; rw [wp_jump]; exact hMainPath
      · intro _; rw [wp_jump]; exact hMainPath

/-! ## 5. `frat_bn_reduce_and_store_wp` -/

private theorem frat_bn_reduce_div_wp {Γ : Env}
    (hTrim : Γ.Has "bn_trim" bnTrimSpec)
    (hCopy : Γ.Has "bn_copy" bnCopySpec)
    (hDivMod : Γ.Has "bn_divmod" bnDivModSpec)
    {Q : Post [i64]} {X : XPost} {rs dstSlot workPtr : BitVec 64}
    {lhsSave p1 p2 t1 t2 ga1 gb1 q1 r1 g1 hdr num0 den0 : List (BitVec 64)}
    {R : Mem 64 → Prop} {m1 : Mem 64}
    {nVal dVal tln tld : Nat}
    (hrs : rs = 0#64 ∨ rs = 1#64)
    (hp1L : p1.length = 100) (hp2L : p2.length = 100)
    (ht1L : t1.length = 100) (ht2L : t2.length = 100)
    (hga1L : ga1.length = 100) (hgb1L : gb1.length = 100)
    (hq1L : q1.length = 100) (hr1L : r1.length = 100) (hg1L : g1.length = 100)
    (hhdrL : hdr.length = 3) (hnumL : num0.length = 48) (hdenL : den0.length = 48)
    (hnPos : 0 < nVal) (hdPos : 0 < dVal)
    (htlnPos : 0 < tln) (htldPos : 0 < tld)
    (htln100 : tln ≤ 100) (htld100 : tld ≤ 100)
    (htln_to : (BitVec.ofNat 64 tln).toNat = tln)
    (htld_to : (BitVec.ofNat 64 tld).toNat = tld)
    (hn_take : limbsVal (t2.take tln) = nVal)
    (hd_take : limbsVal (t1.take tld) = dVal)
    (hgl100 : limbLenNat (Nat.gcd nVal dVal) ≤ 100)
    (hgVal : limbsVal (g1.take (limbLenNat (Nat.gcd nVal dVal))) = Nat.gcd nVal dVal)
    (hm1 : (array64 workPtr lhsSave ⋆
      array64 (workPtr + 792#64) p1 ⋆ array64 (workPtr + 792#64 + 800#64) p2 ⋆
      array64 (workPtr + 792#64 + 1600#64) t1 ⋆ array64 (workPtr + 792#64 + 2400#64) t2 ⋆
      array64 (workPtr + 792#64 + 3200#64) ga1 ⋆ array64 (workPtr + 792#64 + 4000#64) gb1 ⋆
      array64 (workPtr + 792#64 + 4800#64) q1 ⋆ array64 (workPtr + 792#64 + 5600#64) r1 ⋆
      array64 (workPtr + 792#64 + 6400#64) g1 ⋆
      array64 dstSlot hdr ⋆ array64 (dstSlot + 24#64) num0 ⋆
      array64 (dstSlot + 408#64) den0 ⋆ R) m1)
    (hRejoinErr : ∀ (p1' p2' ga' gb' q' r' g' hd nm dn : List (BitVec 64)) (m' : Mem 64),
      p1'.length = 100 → p2'.length = 100 → ga'.length = 100 → gb'.length = 100 →
      q'.length = 100 → r'.length = 100 → g'.length = 100 →
      hd.length = 3 → nm.length = 48 → dn.length = 48 →
      (array64 workPtr lhsSave ⋆
        array64 (workPtr + 792#64) p1' ⋆ array64 (workPtr + 792#64 + 800#64) p2' ⋆
        array64 (workPtr + 792#64 + 1600#64) t1 ⋆ array64 (workPtr + 792#64 + 2400#64) t2 ⋆
        array64 (workPtr + 792#64 + 3200#64) ga' ⋆ array64 (workPtr + 792#64 + 4000#64) gb' ⋆
        array64 (workPtr + 792#64 + 4800#64) q' ⋆ array64 (workPtr + 792#64 + 5600#64) r' ⋆
        array64 (workPtr + 792#64 + 6400#64) g' ⋆
        array64 dstSlot hd ⋆ array64 (dstSlot + 24#64) nm ⋆
        array64 (dstSlot + 408#64) dn ⋆ R) m' →
      Q (0#64, ()) m')
    (hQ : ∀ rc dstXs' m',
      dstXs'.length = 99 →
      (rc = 0#64 ∨ rc = 1#64) →
      (rc = 1#64 → 0 < dVal ∧ BnSlotInv dstXs' (ratOfSigned (rs == 1#64) nVal dVal)) →
      (array64 workPtr lhsSave ⋆ bnScrAny (workPtr + 792#64) ⋆
        array64 dstSlot dstXs' ⋆ R) m' →
      Q (rc, ()) m')
    {eDiv : Expr Val Cont [i64]}
    (heDiv : eDiv =
      let scrBase := workPtr + 792#64
      let lg := BitVec.ofNat 64 (limbLenNat (Nat.gcd nVal dVal))
      Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := []) "bn_divmod"
        (Arg.var (scrBase + 2400#64), Arg.var (BitVec.ofNat 64 tln),
         Arg.var (scrBase + 6400#64), Arg.var lg,
         Arg.var scrBase, Arg.var (scrBase + 5600#64), ()) fun _ =>
      Expr.call (as := [i64, i64]) (bs := [i64]) "bn_trim"
        (Arg.var scrBase, Arg.var (BitVec.ofNat 64 tln), ()) fun prn =>
      Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := []) "bn_divmod"
        (Arg.var (scrBase + 1600#64), Arg.var (BitVec.ofNat 64 tld),
         Arg.var (scrBase + 6400#64), Arg.var lg,
         Arg.var (scrBase + 800#64), Arg.var (scrBase + 5600#64), ()) fun _ =>
      Expr.call (as := [i64, i64]) (bs := [i64]) "bn_trim"
        (Arg.var (scrBase + 800#64), Arg.var (BitVec.ofNat 64 tld), ()) fun prd =>
      Expr.let_ (op2 (.cmp .ugt i64 Ty.bool) (Arg.var prn.fst) (Arg.imm 48#64)) fun b1 =>
      Expr.jnz (Arg.var b1.fst) (Expr.ret (Arg.imm 0#64, ()))
        (Expr.let_ (op2 (.cmp .ugt i64 Ty.bool) (Arg.var prd.fst) (Arg.imm 48#64)) fun b2 =>
        Expr.jnz (Arg.var b2.fst) (Expr.ret (Arg.imm 0#64, ()))
          (Expr.let_ (op2 (.cmp .eq i64 Ty.bool) (Arg.var prd.fst) (Arg.imm 0#64)) fun b3 =>
          Expr.jnz (Arg.var b3.fst) (Expr.ret (Arg.imm 0#64, ()))
            (Expr.let_ (op2 (.mul i64) (Arg.imm 0#64) (Arg.imm 8#64)) fun m0 =>
            Expr.let_ (op2 (.add i64) (Arg.var dstSlot) (Arg.var m0.fst)) fun a0 =>
            Expr.group
              (fun _ => Blocks.cons (fun (ps : Tup Val [i64]) =>
                Expr.store (Arg.var ps.fst) (Arg.var a0.fst)
                  (Expr.let_ (op2 (.mul i64) (Arg.imm 1#64) (Arg.imm 8#64)) fun m1' =>
                  Expr.let_ (op2 (.add i64) (Arg.var dstSlot) (Arg.var m1'.fst)) fun a1 =>
                  Expr.store (Arg.var prn.fst) (Arg.var a1.fst)
                    (Expr.let_ (op2 (.mul i64) (Arg.imm 2#64) (Arg.imm 8#64)) fun m2' =>
                    Expr.let_ (op2 (.add i64) (Arg.var dstSlot) (Arg.var m2'.fst)) fun a2 =>
                    Expr.store (Arg.var prd.fst) (Arg.var a2.fst)
                      (Expr.group
                        (fun _ => Blocks.cons (fun (_ : Tup Val []) =>
                          Expr.let_ (op2 (.add i64) (Arg.var dstSlot) (Arg.imm 408#64))
                            fun adn =>
                          Expr.call (as := [i64, i64, i64]) (bs := []) "bn_copy"
                            (Arg.var adn.fst, Arg.var (scrBase + 800#64), Arg.var prd.fst, ())
                            fun _ => Expr.ret (Arg.imm 1#64, ())) Blocks.nil)
                        fun JcpN =>
                        Expr.let_ (op2 (.cmp .ugt i64 Ty.bool) (Arg.var prn.fst) (Arg.imm 0#64))
                          fun b4 =>
                        Expr.jnz (Arg.var b4.fst)
                          (Expr.let_ (op2 (.add i64) (Arg.var dstSlot) (Arg.imm 24#64))
                            fun anm =>
                          Expr.call (as := [i64, i64, i64]) (bs := []) "bn_copy"
                            (Arg.var anm.fst, Arg.var scrBase, Arg.var prn.fst, ()) fun _ =>
                            Expr.jump JcpN.fst ())
                          (Expr.jump JcpN.fst ()))))) Blocks.nil)
              fun Jsign =>
              Expr.let_ (op2 (.cmp .eq i64 Ty.bool) (Arg.var prn.fst) (Arg.imm 0#64)) fun bz =>
              Expr.jnz (Arg.var bz.fst)
                (Expr.jump Jsign.fst (Arg.imm 0#64, ()))
                (Expr.jump Jsign.fst (Arg.var rs, ())))))) :
    wp Γ Q X eDiv m1 := by
  subst heDiv
  let scrBase := workPtr + 792#64
  let gVal := Nat.gcd nVal dVal
  let gl := limbLenNat gVal
  have hglLe100 : gl ≤ 100 := hgl100
  have hgPos : 0 < gVal := Nat.gcd_pos_of_pos_left _ hnPos
  have hglPos : 0 < gl := (limbLenNat_pos_iff gVal).mpr hgPos
  have hgl_to : (BitVec.ofNat 64 gl).toNat = gl := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hgLast : g1[gl - 1]! ≠ 0#64 :=
    limb_last_nonzero_of_limbLenNat (by omega) hglPos (by rw [hgVal])
  apply frat_bn_divmod_call_wp hDivMod t2 g1 p1 r1
    (R := array64 workPtr lhsSave ⋆ array64 (scrBase + 800#64) p2 ⋆
      array64 (scrBase + 1600#64) t1 ⋆ array64 (scrBase + 3200#64) ga1 ⋆
      array64 (scrBase + 4000#64) gb1 ⋆ array64 (scrBase + 4800#64) q1 ⋆
      array64 dstSlot hdr ⋆ array64 (dstSlot + 24#64) num0 ⋆
      array64 (dstSlot + 408#64) den0 ⋆ R)
    (by dsimp [Arg.val]; rw [htln_to]; exact htlnPos)
    (by dsimp [Arg.val]; rw [hgl_to]; exact hglPos)
    (by dsimp [Arg.val]; rw [htln_to]; omega)
    (by dsimp [Arg.val]; rw [hgl_to]; omega)
    (by dsimp [Arg.val]; rw [htln_to]; omega)
    (by dsimp [Arg.val]; rw [hgl_to]; omega)
    (by dsimp [Arg.val]; rw [hgl_to]; exact hgLast)
    (by dsimp [Arg.val]; framecalc using hm1)
  intro p1' r1' m2 hp1'L hr1'L hqN _ hm2
  dsimp only [Arg.val] at hqN hm2
  rw [htln_to, hgl_to, hn_take, hgVal] at hqN
  apply frat_bn_trim_call_wp hTrim p1'
    (by dsimp [Arg.val]; rw [htln_to, hp1'L]; omega)
    (by dsimp [Arg.val]; framecalc using hm2)
  apply frat_bn_divmod_call_wp hDivMod t1 g1 p2 r1'
    (R := array64 workPtr lhsSave ⋆ array64 scrBase p1' ⋆
      array64 (scrBase + 2400#64) t2 ⋆ array64 (scrBase + 3200#64) ga1 ⋆
      array64 (scrBase + 4000#64) gb1 ⋆ array64 (scrBase + 4800#64) q1 ⋆
      array64 dstSlot hdr ⋆ array64 (dstSlot + 24#64) num0 ⋆
      array64 (dstSlot + 408#64) den0 ⋆ R)
    (by dsimp [Arg.val]; rw [htld_to]; exact htldPos)
    (by dsimp [Arg.val]; rw [hgl_to]; exact hglPos)
    (by dsimp [Arg.val]; rw [htld_to]; omega)
    (by dsimp [Arg.val]; rw [hgl_to]; omega)
    (by dsimp [Arg.val]; rw [htld_to]; omega)
    (by dsimp [Arg.val]; rw [hgl_to]; omega)
    (by dsimp [Arg.val]; rw [hgl_to]; exact hgLast)
    (by dsimp [Arg.val]; framecalc using hm2)
  intro p2' r2' m3 hp2'L hr2'L hqD _ hm3
  dsimp only [Arg.val] at hqD hm3
  rw [htld_to, hgl_to, hd_take, hgVal] at hqD
  apply frat_bn_trim_call_wp hTrim p2'
    (by dsimp [Arg.val]; rw [htld_to, hp2'L]; omega)
    (by dsimp [Arg.val]; framecalc using hm3)
  let trn := trimLenLoop p1' (BitVec.ofNat 64 tln).toNat
  let trd := trimLenLoop p2' (BitVec.ofNat 64 tld).toNat
  have htrn_eq : trn = limbLenNat (nVal / gVal) := by
    dsimp [trn]; rw [htln_to, ← hqN]
    exact (limbLenNat_trimLenLoop (xs := p1') (n := tln) (by omega)).symm
  have htrd_eq : trd = limbLenNat (dVal / gVal) := by
    dsimp [trd]; rw [htld_to, ← hqD]
    exact (limbLenNat_trimLenLoop (xs := p2') (n := tld) (by omega)).symm
  have htrn100 : trn ≤ 100 :=
    Nat.le_trans (trimLenLoop_le p1' _) (by rw [htln_to]; exact htln100)
  have htrd100 : trd ≤ 100 :=
    Nat.le_trans (trimLenLoop_le p2' _) (by rw [htld_to]; exact htld100)
  have htrn_to : (BitVec.ofNat 64 trn).toNat = trn := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have htrd_to : (BitVec.ofNat 64 trd).toNat = trd := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hqn_take : limbsVal (p1'.take trn) = nVal / gVal := by
    dsimp [trn]; rw [limbsVal_trimLenLoop p1' _ (by rw [htln_to]; omega), htln_to, hqN]
  have hqd_take : limbsVal (p2'.take trd) = dVal / gVal := by
    dsimp [trd]; rw [limbsVal_trimLenLoop p2' _ (by rw [htld_to]; omega), htld_to, hqD]
  have hnDivPos : 0 < nVal / gVal :=
    Nat.div_pos (Nat.le_of_dvd hnPos (Nat.gcd_dvd_left nVal dVal)) hgPos
  have hdDivPos : 0 < dVal / gVal :=
    Nat.div_pos (Nat.le_of_dvd hdPos (Nat.gcd_dvd_right nVal dVal)) hgPos
  have htrnPos : 0 < trn := (limbLenNat_pos_iff _).mpr hnDivPos |> (htrn_eq ▸ ·)
  have hBad : Q (0#64, ()) m3 :=
    hRejoinErr p1' p2' ga1 gb1 q1 r2' g1 hdr num0 den0 m3
      (by omega) (by omega) hga1L hgb1L hq1L (by omega) hg1L hhdrL hnumL hdenL
      (by framecalc using hm3)
  refine wp_step_cmp_i64 .ugt ?_; rw [wp_jnz]; constructor
  · intro _; rw [wp_ret]; exact hBad
  · intro hrn48B
    dsimp only [Arg.val, CmpOp.evalBits, BitVec.ult] at hrn48B
    have htrn48 : trn ≤ 48 := by
      have h := of_decide_eq_false hrn48B
      rw [show trimLenLoop p1' (BitVec.ofNat 64 tln).toNat = trn from rfl, htrn_to] at h
      change ¬ (48 < trn) at h; omega
    refine wp_step_cmp_i64 .ugt ?_; rw [wp_jnz]; constructor
    · intro _; rw [wp_ret]; exact hBad
    · intro hrd48B
      dsimp only [Arg.val, CmpOp.evalBits, BitVec.ult] at hrd48B
      have htrd48 : trd ≤ 48 := by
        have h := of_decide_eq_false hrd48B
        rw [show trimLenLoop p2' (BitVec.ofNat 64 tld).toNat = trd from rfl, htrd_to] at h
        change ¬ (48 < trd) at h; omega
      refine wp_step_cmp_i64 .eq ?_; rw [wp_jnz]; constructor
      · intro _; rw [wp_ret]; exact hBad
      · intro hrd0B
        dsimp only [Arg.val, CmpOp.evalBits] at hrd0B
        have htrdPos : 1 ≤ trd := by
          have h := of_decide_eq_false hrd0B
          by_cases h0 : trd = 0
          · exfalso; apply h; dsimp [trd] at h0; rw [h0]
          · omega
        refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
        intro ⟨Jsign, ⟨⟩⟩ ⟨hJsign, _⟩
        dsimp only
        have hAfterSign : ∀ sv : BitVec 64, sv = rs → Jsign (sv, ()) m3 := by
          intro sv hsvEq
          subst sv
          apply hJsign (rs, ()) m3
          have hm3Hdr : (array64 dstSlot hdr ⋆
              (array64 (dstSlot + 24#64) num0 ⋆ array64 (dstSlot + 408#64) den0 ⋆
                array64 workPtr lhsSave ⋆
                array64 scrBase p1' ⋆ array64 (scrBase + 800#64) p2' ⋆
                array64 (scrBase + 1600#64) t1 ⋆ array64 (scrBase + 2400#64) t2 ⋆
                array64 (scrBase + 3200#64) ga1 ⋆ array64 (scrBase + 4000#64) gb1 ⋆
                array64 (scrBase + 4800#64) q1 ⋆ array64 (scrBase + 5600#64) r2' ⋆
                array64 (scrBase + 6400#64) g1 ⋆ R)) m3 := by framecalc using hm3
          refine wp_store_array64 (i := 0) (by dsimp [Arg.val]) (by omega) hm3Hdr ?_
          intro m4 hm4
          refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
          refine wp_store_array64 (i := 1) (by dsimp [Arg.val])
            (by rw [List.length_set]; omega) hm4 ?_
          intro m5 hm5
          refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
          refine wp_store_array64 (i := 2) (by dsimp [Arg.val])
            (by simp [List.length_set]; omega) hm5 ?_
          intro m6 hm6
          dsimp only [Arg.val] at hm6 ⊢
          rw [list_len3_set3 hhdrL] at hm6
          change wp Γ Q X (Expr.group
            (fun _ => Blocks.cons (fun (_ : Tup Val []) =>
              Expr.let_ (op2 (.add i64) (Arg.var dstSlot) (Arg.imm 408#64)) fun adn =>
              Expr.call (as := [i64, i64, i64]) (bs := []) "bn_copy"
                (Arg.var adn.fst, Arg.var (scrBase + 800#64), Arg.var (BitVec.ofNat 64 trd), ())
                fun _ => Expr.ret (Arg.imm 1#64, ())) Blocks.nil)
            fun JcpN =>
            Expr.let_ (op2 (.cmp .ugt i64 Ty.bool) (Arg.var (BitVec.ofNat 64 trn)) (Arg.imm 0#64))
              fun b4 =>
            Expr.jnz (Arg.var b4.fst)
              (Expr.let_ (op2 (.add i64) (Arg.var dstSlot) (Arg.imm 24#64)) fun anm =>
              Expr.call (as := [i64, i64, i64]) (bs := []) "bn_copy"
                (Arg.var anm.fst, Arg.var scrBase, Arg.var (BitVec.ofNat 64 trn), ()) fun _ =>
                Expr.jump JcpN.fst ())
              (Expr.jump JcpN.fst ())) m6
          change (array64 dstSlot [rs, BitVec.ofNat 64 trn, BitVec.ofNat 64 trd] ⋆ _) m6 at hm6
          intro ⟨JcpN, ⟨⟩⟩ ⟨hJcpN, _⟩
          dsimp only
          refine wp_step_cmp_i64 .ugt ?_; rw [wp_jnz]; constructor
          · intro _
            refine wp_step_add_i64 ?_
            apply frat_bn_copy_call_wp hCopy num0 p1'
              (R := array64 dstSlot [rs, BitVec.ofNat 64 trn, BitVec.ofNat 64 trd] ⋆
                array64 (dstSlot + 408#64) den0 ⋆ array64 workPtr lhsSave ⋆
                array64 (scrBase + 800#64) p2' ⋆ array64 (scrBase + 1600#64) t1 ⋆
                array64 (scrBase + 2400#64) t2 ⋆ array64 (scrBase + 3200#64) ga1 ⋆
                array64 (scrBase + 4000#64) gb1 ⋆ array64 (scrBase + 4800#64) q1 ⋆
                array64 (scrBase + 5600#64) r2' ⋆ array64 (scrBase + 6400#64) g1 ⋆ R)
              (by dsimp [Arg.val]; rw [htrn_to]; omega)
              (by dsimp [Arg.val]; rw [htrn_to]; omega)
              (by dsimp [Arg.val]; framecalc using hm6)
            intro m7 hm7
            rw [wp_jump]
            apply hJcpN () m7
            dsimp only [Arg.val] at hm7
            rw [htrn_to] at hm7
            obtain ⟨num1, hnum1Def⟩ : ∃ l, l = p1'.take trn ++ num0.drop trn := ⟨_, rfl⟩
            rw [← hnum1Def] at hm7
            have hnum1L : num1.length = 48 := by
              rw [hnum1Def, list_take_drop_len (by omega) (by omega), hnumL]
            refine wp_step_add_i64 ?_
            apply frat_bn_copy_call_wp hCopy den0 p2'
              (R := array64 dstSlot [rs, BitVec.ofNat 64 trn, BitVec.ofNat 64 trd] ⋆
                array64 (dstSlot + 24#64) num1 ⋆ array64 workPtr lhsSave ⋆
                array64 scrBase p1' ⋆ array64 (scrBase + 1600#64) t1 ⋆
                array64 (scrBase + 2400#64) t2 ⋆ array64 (scrBase + 3200#64) ga1 ⋆
                array64 (scrBase + 4000#64) gb1 ⋆ array64 (scrBase + 4800#64) q1 ⋆
                array64 (scrBase + 5600#64) r2' ⋆ array64 (scrBase + 6400#64) g1 ⋆ R)
              (by dsimp [Arg.val]; rw [htrd_to]; omega)
              (by dsimp [Arg.val]; rw [htrd_to]; omega)
              (by dsimp [Arg.val]; framecalc using hm7)
            intro m8 hm8
            rw [wp_ret]
            dsimp only [Arg.val] at hm8
            rw [htrd_to] at hm8
            obtain ⟨den1, hden1Def⟩ : ∃ l, l = p2'.take trd ++ den0.drop trd := ⟨_, rfl⟩
            rw [← hden1Def] at hm8
            have hden1L : den1.length = 48 := by
              rw [hden1Def, list_take_drop_len (by omega) (by omega), hdenL]
            have hj := bnSlot_join3 dstSlot
              [rs, BitVec.ofNat 64 trn, BitVec.ofNat 64 trd] num1 den1 rfl hnum1L hden1L
            refine hQ 1#64 _ m8 hj.1 (Or.inr rfl) (fun _ => ⟨hdPos, ?_⟩) ?_
            · have hnum1_tk : limbsVal (num1.take trn) = nVal / gVal := by
                rw [hnum1Def, list_take_drop_take (by omega), hqn_take]
              have hden1_tk : limbsVal (den1.take trd) = dVal / gVal := by
                rw [hden1Def, list_take_drop_take (by omega), hqd_take]
              refine bnSlotInv_of_parts hnum1L hden1L
                (by rw [htrn_to]; exact htrn48) (by rw [htrd_to]; exact htrdPos)
                (by rw [htrd_to]; exact htrd48)
                (by rw [htrn_to, hnum1_tk, htrn_eq])
                (by rw [htrd_to, hden1_tk, htrd_eq])
                (by rw [htrn_to, hnum1_tk]; exact hrs.elim Or.inl (fun h => Or.inr ⟨h, hnDivPos⟩))
                (by rw [htrd_to, hden1_tk]; exact hdDivPos)
                (by
                  rw [htrn_to, htrd_to, hnum1_tk, hden1_tk]
                  exact (ratOfSigned_div_gcd (rs == 1#64) hdPos hgPos
                    (Nat.gcd_dvd_left nVal dVal) (Nat.gcd_dvd_right nVal dVal)).symm)
            · have hmScr : (bnScrMem scrBase p1' p2' t1 t2 ga1 gb1 q1 r2' g1 ⋆
                  (array64 workPtr lhsSave ⋆
                    array64 dstSlot
                      ([rs, BitVec.ofNat 64 trn, BitVec.ofNat 64 trd] ++ num1 ++ den1) ⋆ R))
                  m8 := by
                unfold bnScrMem; rw [← hj.2]; framecalc using hm8
              have hmAny := sep_mono (fun _ => bnScrMem_intro_any
                ⟨by omega, by omega, ht1L, ht2L, hga1L, hgb1L, hq1L, by omega, hg1L⟩) hmScr
              have hac : (bnScrAny scrBase ⋆
                  (array64 workPtr lhsSave ⋆
                    array64 dstSlot
                      ([rs, BitVec.ofNat 64 trn, BitVec.ofNat 64 trd] ++ num1 ++ den1) ⋆ R)) =
                  (array64 workPtr lhsSave ⋆ bnScrAny (workPtr + 792#64) ⋆
                    array64 dstSlot
                      ([rs, BitVec.ofNat 64 trn, BitVec.ofNat 64 trd] ++ num1 ++ den1) ⋆ R) := by
                dsimp only [scrBase]; ac_rfl
              exact hac ▸ hmAny
          · intro hrnLe0B
            exfalso
            dsimp only [Arg.val, CmpOp.evalBits, BitVec.ult] at hrnLe0B
            have h := of_decide_eq_false hrnLe0B
            rw [htrn_to] at h; exact h htrnPos
        refine wp_step_cmp_i64 .eq ?_; rw [wp_jnz]; constructor
        · intro hrn0B
          exfalso
          dsimp only [Arg.val, CmpOp.evalBits] at hrn0B
          have := congrArg BitVec.toNat (of_decide_eq_true hrn0B)
          rw [show trimLenLoop p1' (BitVec.ofNat 64 tln).toNat = trn from rfl, htrn_to]
            at this
          exact Nat.ne_of_gt htrnPos this
        · intro _; rw [wp_jump]; exact hAfterSign rs rfl

public theorem frat_bn_reduce_and_store_wp (Γ : Env)
    (hTrim : Γ.Has "bn_trim" bnTrimSpec)
    (hCopy : Γ.Has "bn_copy" bnCopySpec)
    (hDivMod : Γ.Has "bn_divmod" bnDivModSpec)
    (hGcd : Γ.Has "frat_bn_gcd" fratBnGcdSpec) :
    ∀ xs m Q X, fratBnReduceAndStoreSpec xs m Q X →
      Func.wp Γ frat_bn_reduce_and_store.body xs m Q X := by
  rintro ⟨rs, ln0, ld0, dstSlot, workPtr, ⟨⟩⟩ m Q X
    ⟨lhsSave, p1, p2, t1, t2, ga, gb, q, r, g, dstXs, R,
      hrs, hln100, hld100, hdstL, hlhsL, hwf, hm, hQ⟩
  rcases hwf with ⟨hp1L, hp2L, ht1L, ht2L, hgaL, hgbL, hqL, hrL, hgL⟩
  let nVal := limbsVal (t2.take ln0.toNat)
  let dVal := limbsVal (t1.take ld0.toNat)
  let scrBase := workPtr + 792#64
  obtain ⟨hdr, num0, den0, _, _, _, hhdrL, hnumL, hdenL, _, _, _, _, _, hdstSplit⟩ :=
    bnSlot_split3 dstSlot dstXs hdstL
  have hRejoinErr : ∀ (p1' p2' ga' gb' q' r' g' hd nm dn : List (BitVec 64)) (m' : Mem 64),
      p1'.length = 100 → p2'.length = 100 → ga'.length = 100 → gb'.length = 100 →
      q'.length = 100 → r'.length = 100 → g'.length = 100 →
      hd.length = 3 → nm.length = 48 → dn.length = 48 →
      (array64 workPtr lhsSave ⋆
        array64 scrBase p1' ⋆ array64 (scrBase + 800#64) p2' ⋆
        array64 (scrBase + 1600#64) t1 ⋆ array64 (scrBase + 2400#64) t2 ⋆
        array64 (scrBase + 3200#64) ga' ⋆ array64 (scrBase + 4000#64) gb' ⋆
        array64 (scrBase + 4800#64) q' ⋆ array64 (scrBase + 5600#64) r' ⋆
        array64 (scrBase + 6400#64) g' ⋆
        array64 dstSlot hd ⋆ array64 (dstSlot + 24#64) nm ⋆
        array64 (dstSlot + 408#64) dn ⋆ R) m' →
      Q (0#64, ()) m' := by
    intro p1' p2' ga' gb' q' r' g' hd nm dn m' hp1' hp2' hga' hgb' hq' hr' hg' hhd hnm hdn hm'
    have hj := bnSlot_join3 dstSlot hd nm dn hhd hnm hdn
    refine hQ 0#64 (hd ++ nm ++ dn) m' hj.1 (Or.inl rfl) (by simp) ?_
    have hmScr : (bnScrMem scrBase p1' p2' t1 t2 ga' gb' q' r' g' ⋆
        (array64 workPtr lhsSave ⋆ array64 dstSlot (hd ++ nm ++ dn) ⋆ R)) m' := by
      unfold bnScrMem; rw [← hj.2]; framecalc using hm'
    have hmAny := sep_mono (fun _ => bnScrMem_intro_any
      ⟨hp1', hp2', ht1L, ht2L, hga', hgb', hq', hr', hg'⟩) hmScr
    have hac : (bnScrAny scrBase ⋆
        (array64 workPtr lhsSave ⋆ array64 dstSlot (hd ++ nm ++ dn) ⋆ R)) =
        (array64 workPtr lhsSave ⋆ bnScrAny (workPtr + 792#64) ⋆
          array64 dstSlot (hd ++ nm ++ dn) ⋆ R) := by
      dsimp only [scrBase]; ac_rfl
    exact hac ▸ hmAny
  have hmFlat : (array64 workPtr lhsSave ⋆
      array64 scrBase p1 ⋆ array64 (scrBase + 800#64) p2 ⋆
      array64 (scrBase + 1600#64) t1 ⋆ array64 (scrBase + 2400#64) t2 ⋆
      array64 (scrBase + 3200#64) ga ⋆ array64 (scrBase + 4000#64) gb ⋆
      array64 (scrBase + 4800#64) q ⋆ array64 (scrBase + 5600#64) r ⋆
      array64 (scrBase + 6400#64) g ⋆
      array64 dstSlot hdr ⋆ array64 (dstSlot + 24#64) num0 ⋆
      array64 (dstSlot + 408#64) den0 ⋆ R) m := by
    unfold bnScrMem at hm; rw [hdstSplit] at hm; dsimp [scrBase]; framecalc using hm
  clear hm
  dsimp only [Func.wp, frat_bn_reduce_and_store, frat_bn_reduce_and_store_body]
  t_wp_unfold
  apply frat_bn_trim_call_wp hTrim t2 (by dsimp [Arg.val]; omega)
    (by dsimp [Arg.val]; framecalc using hmFlat)
  apply frat_bn_trim_call_wp hTrim t1 (by dsimp [Arg.val]; omega)
    (by dsimp [Arg.val]; framecalc using hmFlat)
  let tln := trimLenLoop t2 ln0.toNat
  let tld := trimLenLoop t1 ld0.toNat
  have htln_eq : tln = limbLenNat nVal :=
    (limbLenNat_trimLenLoop (xs := t2) (n := ln0.toNat) (by omega)).symm
  have htld_eq : tld = limbLenNat dVal :=
    (limbLenNat_trimLenLoop (xs := t1) (n := ld0.toNat) (by omega)).symm
  have htln100 : tln ≤ 100 := Nat.le_trans (trimLenLoop_le t2 ln0.toNat) hln100
  have htld100 : tld ≤ 100 := Nat.le_trans (trimLenLoop_le t1 ld0.toNat) hld100
  have htln_to : (BitVec.ofNat 64 tln).toNat = tln := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have htld_to : (BitVec.ofNat 64 tld).toNat = tld := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hn_take : limbsVal (t2.take tln) = nVal := limbsVal_trimLenLoop t2 ln0.toNat (by omega)
  have hd_take : limbsVal (t1.take tld) = dVal := limbsVal_trimLenLoop t1 ld0.toNat (by omega)
  refine wp_step_cmp_i64 .eq ?_
  rw [wp_jnz]
  constructor
  · intro _; rw [wp_ret]
    exact hRejoinErr p1 p2 ga gb q r g hdr num0 den0 m
      hp1L hp2L hgaL hgbL hqL hrL hgL hhdrL hnumL hdenL hmFlat
  · intro htldNzB
    dsimp only [Arg.val, CmpOp.evalBits] at htldNzB
    have htldPos : 0 < tld := by
      have h := of_decide_eq_false htldNzB
      by_cases h0 : tld = 0
      · exfalso; apply h; dsimp [tld] at h0; rw [h0]; rfl
      · exact Nat.pos_of_ne_zero h0
    have hdPos : 0 < dVal := (limbLenNat_pos_iff dVal).mp (htld_eq ▸ htldPos)
    refine wp_step_cmp_i64 .eq ?_
    rw [wp_jnz]
    constructor
    · intro htln0B
      dsimp only [Arg.val, CmpOp.evalBits] at htln0B
      have htln0 : tln = 0 := by
        have := congrArg BitVec.toNat (of_decide_eq_true htln0B)
        simpa [tln, htln_to] using this
      have hnVal0 : nVal = 0 := (limbLenNat_zero_iff nVal).mp (htln_eq ▸ htln0)
      have hmHdr : (array64 dstSlot hdr ⋆
          (array64 (dstSlot + 24#64) num0 ⋆ array64 (dstSlot + 408#64) den0 ⋆
            array64 workPtr lhsSave ⋆
            array64 scrBase p1 ⋆ array64 (scrBase + 800#64) p2 ⋆
            array64 (scrBase + 1600#64) t1 ⋆ array64 (scrBase + 2400#64) t2 ⋆
            array64 (scrBase + 3200#64) ga ⋆ array64 (scrBase + 4000#64) gb ⋆
            array64 (scrBase + 4800#64) q ⋆ array64 (scrBase + 5600#64) r ⋆
            array64 (scrBase + 6400#64) g ⋆ R)) m := by framecalc using hmFlat
      refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
      refine wp_store_array64 (i := 0) (by dsimp [Arg.val]) (by omega) hmHdr ?_
      intro m1 hm1
      refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
      refine wp_store_array64 (i := 1) (by dsimp [Arg.val]) (by rw [List.length_set]; omega) hm1 ?_
      intro m2 hm2
      refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
      refine wp_store_array64 (i := 2) (by dsimp [Arg.val]) (by simp [List.length_set]; omega)
        hm2 ?_
      intro m3 hm3
      dsimp only [Arg.val] at hm3
      rw [list_len3_set3 hhdrL] at hm3
      have hmDen : (array64 (dstSlot + 408#64) den0 ⋆
          (array64 dstSlot [0#64, 0#64, 1#64] ⋆ array64 (dstSlot + 24#64) num0 ⋆
            array64 workPtr lhsSave ⋆
            array64 scrBase p1 ⋆ array64 (scrBase + 800#64) p2 ⋆
            array64 (scrBase + 1600#64) t1 ⋆ array64 (scrBase + 2400#64) t2 ⋆
            array64 (scrBase + 3200#64) ga ⋆ array64 (scrBase + 4000#64) gb ⋆
            array64 (scrBase + 4800#64) q ⋆ array64 (scrBase + 5600#64) r ⋆
            array64 (scrBase + 6400#64) g ⋆ R)) m3 := by framecalc using hm3
      refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
      refine wp_store_array64 (i := 0)
        (by dsimp [Arg.val]; rw [BitVec.add_zero]) (by omega) hmDen ?_
      intro m4 hm4
      rw [wp_ret]
      dsimp only [Arg.val] at hm4
      let den1 := den0.set 0 1#64
      have hden1L : den1.length = 48 := by simp [den1, hdenL]
      have hj := bnSlot_join3 dstSlot [0#64, 0#64, 1#64] num0 den1 rfl hnumL hden1L
      refine hQ 1#64 ([0#64, 0#64, 1#64] ++ num0 ++ den1) m4 hj.1 (Or.inr rfl)
        (fun _ => ⟨hdPos, ?_⟩) ?_
      · change BnSlotInv _ (ratOfSigned (rs == 1#64) nVal dVal)
        rw [hnVal0, ratOfSigned_zero_num]
        exact bnSlotInv_zero hnumL hden1L (by
          dsimp [den1]
          rw [getElem!_pos _ 0 (by rw [List.length_set, hdenL]; decide),
            List.getElem_set, ite_eq_left rfl])
      · have hmScr : (bnScrMem scrBase p1 p2 t1 t2 ga gb q r g ⋆
            (array64 workPtr lhsSave ⋆
              array64 dstSlot ([0#64, 0#64, 1#64] ++ num0 ++ den1) ⋆ R)) m4 := by
          unfold bnScrMem; rw [← hj.2]; dsimp [den1]; framecalc using hm4
        have hmAny := sep_mono (fun _ => bnScrMem_intro_any
          ⟨hp1L, hp2L, ht1L, ht2L, hgaL, hgbL, hqL, hrL, hgL⟩) hmScr
        have hac : (bnScrAny scrBase ⋆
            (array64 workPtr lhsSave ⋆
              array64 dstSlot ([0#64, 0#64, 1#64] ++ num0 ++ den1) ⋆ R)) =
            (array64 workPtr lhsSave ⋆ bnScrAny (workPtr + 792#64) ⋆
              array64 dstSlot ([0#64, 0#64, 1#64] ++ num0 ++ den1) ⋆ R) := by
          dsimp only [scrBase]; ac_rfl
        exact hac ▸ hmAny
    · intro htlnNzB
      dsimp only [Arg.val, CmpOp.evalBits] at htlnNzB
      have htlnPos : 0 < tln := by
        have h := of_decide_eq_false htlnNzB
        by_cases h0 : tln = 0
        · exfalso; apply h; dsimp [tln] at h0; rw [h0]; rfl
        · exact Nat.pos_of_ne_zero h0
      have hnPos : 0 < nVal := (limbLenNat_pos_iff nVal).mp (htln_eq ▸ htlnPos)
      apply frat_bn_gcd_call_wp hGcd t2 t1 ga gb q r g
        (R := array64 workPtr lhsSave ⋆ array64 scrBase p1 ⋆
          array64 (scrBase + 800#64) p2 ⋆ array64 dstSlot hdr ⋆
          array64 (dstSlot + 24#64) num0 ⋆ array64 (dstSlot + 408#64) den0 ⋆ R)
        (by dsimp [Arg.val]; rw [show trimLenLoop t2 ln0.toNat = tln from rfl, htln_to]; omega)
        (by dsimp [Arg.val]; rw [show trimLenLoop t1 ld0.toNat = tld from rfl, htld_to]; omega)
        (by dsimp [Arg.val]; rw [show trimLenLoop t2 ln0.toNat = tln from rfl, htln_to]; omega)
        (by dsimp [Arg.val]; rw [show trimLenLoop t1 ld0.toNat = tld from rfl, htld_to]; omega)
        hgaL hgbL hqL hrL hgL
        (by dsimp [Arg.val]; unfold bnGcdScrMem; framecalc using hmFlat)
      intro ga1 gb1 q1 r1 g1 m1 hgwL hgl100 hgVal hm1
      dsimp only [Arg.val] at hgl100 hgVal hm1 ⊢
      unfold bnGcdScrMem at hm1
      rw [show trimLenLoop t2 ln0.toNat = tln from rfl,
        show trimLenLoop t1 ld0.toNat = tld from rfl,
        htln_to, htld_to, hn_take, hd_take] at hgl100 hgVal ⊢
      rcases hgwL with ⟨hga1L, hgb1L, hq1L, hr1L, hg1L⟩
      intro ⟨Jdiv, ⟨⟩⟩ ⟨hJdiv, _⟩
      dsimp only
      have hDivBranch : Jdiv () m1 :=
        hJdiv () m1 (frat_bn_reduce_div_wp hTrim hCopy hDivMod hrs
          hp1L hp2L ht1L ht2L hga1L hgb1L hq1L hr1L hg1L hhdrL hnumL hdenL
          hnPos hdPos htlnPos htldPos htln100 htld100 htln_to htld_to hn_take hd_take
          hgl100 hgVal (by framecalc using hm1) hRejoinErr hQ (by
            dsimp only
            simp only [show (8 : BitVec 64) * 99 = 792#64 by decide,
              show (8 : BitVec 64) * 100 = 800#64 by decide,
              show (8 : BitVec 64) * 200 = 1600#64 by decide,
              show (8 : BitVec 64) * 300 = 2400#64 by decide,
              show (8 : BitVec 64) * 700 = 5600#64 by decide,
              show (8 : BitVec 64) * 800 = 6400#64 by decide,
              op2_eq_mk]
            rfl))
      refine wp_step_cmp_i64 .eq ?_; rw [wp_jnz]; constructor
      · intro _
        have hm1G : (array64 (scrBase + 6400#64) g1 ⋆
            (array64 workPtr lhsSave ⋆ array64 scrBase p1 ⋆ array64 (scrBase + 800#64) p2 ⋆
              array64 (scrBase + 1600#64) t1 ⋆ array64 (scrBase + 2400#64) t2 ⋆
              array64 (scrBase + 3200#64) ga1 ⋆ array64 (scrBase + 4000#64) gb1 ⋆
              array64 (scrBase + 4800#64) q1 ⋆ array64 (scrBase + 5600#64) r1 ⋆
              array64 dstSlot hdr ⋆ array64 (dstSlot + 24#64) num0 ⋆
              array64 (dstSlot + 408#64) den0 ⋆ R)) m1 := by framecalc using hm1
        refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
        refine wp_load_array64 (i := 0) (by dsimp [Arg.val]) (by omega) hm1G ?_
        refine wp_step_cmp_i64 .eq ?_; rw [wp_jnz]; constructor
        · intro _
          have hBad1 : Q (0#64, ()) m1 :=
            hRejoinErr p1 p2 ga1 gb1 q1 r1 g1 hdr num0 den0 m1
              hp1L hp2L hga1L hgb1L hq1L hr1L hg1L hhdrL hnumL hdenL (by framecalc using hm1)
          have hscr99 : (8 : BitVec 64) * 99 = 792#64 := by decide
          have hscr200 : (8 : BitVec 64) * 200 = 1600#64 := by decide
          have hscr300 : (8 : BitVec 64) * 300 = 2400#64 := by decide
          refine wp_step_cmp_i64 .ugt ?_; rw [wp_jnz]; constructor
          · intro _; rw [wp_ret]; exact hBad1
          · intro hln48B
            dsimp only [Arg.val, CmpOp.evalBits, BitVec.ult] at hln48B
            have htln48 : tln ≤ 48 := by
              have h := of_decide_eq_false hln48B
              rw [htln_to] at h; change ¬ (48 < tln) at h; omega
            refine wp_step_cmp_i64 .ugt ?_; rw [wp_jnz]; constructor
            · intro _; rw [wp_ret]; exact hBad1
            · intro hld48B
              dsimp only [Arg.val, CmpOp.evalBits, BitVec.ult] at hld48B
              have htld48 : tld ≤ 48 := by
                have h := of_decide_eq_false hld48B
                rw [htld_to] at h; change ¬ (48 < tld) at h; omega
              have hm1Hdr : (array64 dstSlot hdr ⋆
                  (array64 (dstSlot + 24#64) num0 ⋆ array64 (dstSlot + 408#64) den0 ⋆
                    array64 workPtr lhsSave ⋆ array64 scrBase p1 ⋆
                    array64 (scrBase + 800#64) p2 ⋆ array64 (scrBase + 1600#64) t1 ⋆
                    array64 (scrBase + 2400#64) t2 ⋆ array64 (scrBase + 3200#64) ga1 ⋆
                    array64 (scrBase + 4000#64) gb1 ⋆ array64 (scrBase + 4800#64) q1 ⋆
                    array64 (scrBase + 5600#64) r1 ⋆ array64 (scrBase + 6400#64) g1 ⋆ R)) m1 := by
                framecalc using hm1
              refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
              refine wp_store_array64 (i := 0) (by dsimp [Arg.val]) (by omega) hm1Hdr ?_
              intro m2 hm2
              refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
              refine wp_store_array64 (i := 1) (by dsimp [Arg.val])
                (by rw [List.length_set]; omega) hm2 ?_
              intro m3 hm3
              refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
              refine wp_store_array64 (i := 2) (by dsimp [Arg.val])
                (by simp [List.length_set]; omega) hm3 ?_
              intro m4 hm4
              dsimp only [Arg.val] at hm4
              rw [list_len3_set3 hhdrL] at hm4
              refine wp_step_add_i64 ?_
              apply frat_bn_copy_call_wp hCopy num0 t2
                (R := array64 dstSlot [rs, BitVec.ofNat 64 tln, BitVec.ofNat 64 tld] ⋆
                  array64 (dstSlot + 408#64) den0 ⋆ array64 workPtr lhsSave ⋆
                  array64 scrBase p1 ⋆ array64 (scrBase + 800#64) p2 ⋆
                  array64 (scrBase + 1600#64) t1 ⋆ array64 (scrBase + 3200#64) ga1 ⋆
                  array64 (scrBase + 4000#64) gb1 ⋆ array64 (scrBase + 4800#64) q1 ⋆
                  array64 (scrBase + 5600#64) r1 ⋆ array64 (scrBase + 6400#64) g1 ⋆ R)
                (by dsimp [Arg.val]; rw [htln_to]; omega)
                (by dsimp [Arg.val]; rw [htln_to]; omega)
                (by
                  dsimp only [Arg.val]
                  rw [show (24 : BitVec 64) = 24#64 from rfl, hscr99, hscr300]
                  framecalc using hm4)
              intro m5 hm5
              dsimp only [Arg.val] at hm5
              rw [show (24 : BitVec 64) = 24#64 from rfl, hscr99, hscr300, htln_to] at hm5
              obtain ⟨num1, hnum1Def⟩ : ∃ l, l = t2.take tln ++ num0.drop tln := ⟨_, rfl⟩
              rw [← hnum1Def] at hm5
              have hnum1L : num1.length = 48 := by
                rw [hnum1Def, list_take_drop_len (by omega) (by omega), hnumL]
              refine wp_step_add_i64 ?_
              apply frat_bn_copy_call_wp hCopy den0 t1
                (R := array64 dstSlot [rs, BitVec.ofNat 64 tln, BitVec.ofNat 64 tld] ⋆
                  array64 (dstSlot + 24#64) num1 ⋆ array64 workPtr lhsSave ⋆
                  array64 scrBase p1 ⋆ array64 (scrBase + 800#64) p2 ⋆
                  array64 (scrBase + 2400#64) t2 ⋆ array64 (scrBase + 3200#64) ga1 ⋆
                  array64 (scrBase + 4000#64) gb1 ⋆ array64 (scrBase + 4800#64) q1 ⋆
                  array64 (scrBase + 5600#64) r1 ⋆ array64 (scrBase + 6400#64) g1 ⋆ R)
                (by dsimp only [Arg.val]; rw [htld_to]; omega)
                (by dsimp only [Arg.val]; rw [htld_to]; omega)
                (by
                  dsimp only [Arg.val]
                  rw [show (408 : BitVec 64) = 408#64 from rfl, hscr99, hscr200]
                  framecalc using hm5)
              intro m6 hm6
              rw [wp_ret]
              dsimp only [Arg.val] at hm6
              rw [show (408 : BitVec 64) = 408#64 from rfl, hscr99, hscr200, htld_to] at hm6
              obtain ⟨den1, hden1Def⟩ : ∃ l, l = t1.take tld ++ den0.drop tld := ⟨_, rfl⟩
              rw [← hden1Def] at hm6
              have hden1L : den1.length = 48 := by
                rw [hden1Def, list_take_drop_len (by omega) (by omega), hdenL]
              have hj := bnSlot_join3 dstSlot
                [rs, BitVec.ofNat 64 tln, BitVec.ofNat 64 tld] num1 den1 rfl hnum1L hden1L
              refine hQ 1#64 _ m6 hj.1 (Or.inr rfl) (fun _ => ⟨hdPos, ?_⟩) ?_
              · have hnum1_tk : limbsVal (num1.take tln) = nVal := by
                  rw [hnum1Def, list_take_drop_take (by omega), hn_take]
                have hden1_tk : limbsVal (den1.take tld) = dVal := by
                  rw [hden1Def, list_take_drop_take (by omega), hd_take]
                refine bnSlotInv_of_parts hnum1L hden1L
                  (by rw [htln_to]; exact htln48) (by rw [htld_to]; exact htldPos)
                  (by rw [htld_to]; exact htld48)
                  (by rw [htln_to, hnum1_tk, htln_eq])
                  (by rw [htld_to, hden1_tk, htld_eq])
                  (by rw [htln_to, hnum1_tk]; exact hrs.elim Or.inl (fun h => Or.inr ⟨h, hnPos⟩))
                  (by rw [htld_to, hden1_tk]; exact hdPos)
                  (by rw [htln_to, htld_to, hnum1_tk, hden1_tk])
              · have hmScr : (bnScrMem scrBase p1 p2 t1 t2 ga1 gb1 q1 r1 g1 ⋆
                    (array64 workPtr lhsSave ⋆
                      array64 dstSlot
                        ([rs, BitVec.ofNat 64 tln, BitVec.ofNat 64 tld] ++ num1 ++ den1) ⋆ R))
                    m6 := by
                  unfold bnScrMem; rw [← hj.2]; framecalc using hm6
                have hmAny := sep_mono (fun _ => bnScrMem_intro_any
                  ⟨hp1L, hp2L, ht1L, ht2L, hga1L, hgb1L, hq1L, hr1L, hg1L⟩) hmScr
                have hac : (bnScrAny scrBase ⋆
                    (array64 workPtr lhsSave ⋆
                      array64 dstSlot
                        ([rs, BitVec.ofNat 64 tln, BitVec.ofNat 64 tld] ++ num1 ++ den1) ⋆ R)) =
                    (array64 workPtr lhsSave ⋆ bnScrAny (workPtr + 792#64) ⋆
                      array64 dstSlot
                        ([rs, BitVec.ofNat 64 tln, BitVec.ofNat 64 tld] ++ num1 ++ den1) ⋆ R) := by
                  dsimp only [scrBase]; ac_rfl
                exact hac ▸ hmAny
        · intro _; rw [wp_jump]; exact hDivBranch
      · intro _; rw [wp_jump]; exact hDivBranch

end LeanQbe.T.Examples.GrindCheckers.Field.Proofs
