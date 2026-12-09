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
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude

/-!
# WP Soundness Proofs for `frat_bn_gcd`, `frat_bn_reduce_and_store`, and `frat_bn_swap_num_den`
(`GrindCheckers.Field.Proofs.BnGcdReduceProofs`)

Also exports shared `Arg`-generic `*_call_wp` wrappers and `99`-word `BnSlotInv` split/join
lemmas reused across `BnArithProofs` and `BnEvalProofs` (`framecalc.check true`, `<= std3`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.GrindCheckers.Field.Proofs

open Std.ExtHashMap
open LeanQbe.T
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
  unfold limbLenNat
  by_cases h : n = 0
  · subst h; decide
  · rw [ite_eq_right (fun hn => absurd hn h)]
    exact ⟨fun h0 => absurd h0 (Nat.succ_ne_zero _), fun hn => absurd hn h⟩

public theorem limbLenNat_pos_iff (n : Nat) : 0 < limbLenNat n ↔ 0 < n := by
  unfold limbLenNat
  by_cases h : n = 0
  · subst h; decide
  · rw [ite_eq_right (fun hn => absurd hn h)]
    exact ⟨fun _ => Nat.pos_of_ne_zero h, fun _ => Nat.zero_lt_succ _⟩

public theorem list_take_drop_len {a b : List (BitVec 64)} {k : Nat}
    (hk : k ≤ a.length) (hkb : k ≤ b.length) :
    (a.take k ++ b.drop k).length = b.length := by
  rw [List.length_append, List.length_take_of_le hk, List.length_drop, Nat.add_sub_cancel' hkb]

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

private theorem bv64_toNat_ofNat_le100 {n : Nat} (h : n ≤ 100) :
    (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt h (by decide))]

private theorem eq_zero_of_bv64_eq_zero {n : Nat} (h : n ≤ 100)
    (heq : BitVec.ofNat 64 n = 0#64) : n = 0 := by
  have h1 := congrArg BitVec.toNat heq
  rwa [bv64_toNat_ofNat_le100 h] at h1

private theorem eq_one_of_bv64_eq_one {n : Nat} (h : n ≤ 100)
    (heq : BitVec.ofNat 64 n = 1#64) : n = 1 := by
  have h1 := congrArg BitVec.toNat heq
  rwa [bv64_toNat_ofNat_le100 h] at h1

private theorem pos_of_bv64_ne_zero {n : Nat} (hne : BitVec.ofNat 64 n ≠ 0#64) : 0 < n := by
  cases n with
  | zero => exact absurd rfl hne
  | succ _ => exact Nat.zero_lt_succ _

private theorem le_len_of_le100 {n : Nat} {xs : List (BitVec 64)}
    (hn : n ≤ 100) (hxs : xs.length = 100) : n ≤ xs.length :=
  hxs ▸ hn

private theorem le_len_of_le48 {n : Nat} {xs : List (BitVec 64)}
    (hn : n ≤ 48) (hxs : xs.length = 48) : n ≤ xs.length :=
  hxs ▸ hn

private theorem le100_of_le48 {n : Nat} (hn : n ≤ 48) : n ≤ 100 :=
  Nat.le_trans hn (by decide)

private theorem lt_len_of_eq100 {xs : List (BitVec 64)} (h : xs.length = 100) : 0 < xs.length :=
  h ▸ (by decide)

private theorem lt_len_of_eq48 {xs : List (BitVec 64)} (h : xs.length = 48) : 0 < xs.length :=
  h ▸ (by decide)

private theorem wp_load_imm {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {base : BitVec 64} {i : Nat} {xs : List (BitVec 64)} {R : Mem 64 → Prop}
    {k : Val i64 → Expr Val Cont rs} {m : Mem 64}
    (hi : i < xs.length) (hm : (array64 base xs ⋆ R) m)
    (haddr : base + BitVec.ofNat 64 i * 8#64 = base + BitVec.ofNat 64 (8 * i))
    (hk : wp Γ Q X (k (xs[i]'hi)) m) :
    wp Γ Q X
      (Expr.let_ (op2 (.mul i64) (Arg.imm (BitVec.ofNat 64 i)) (Arg.imm 8#64)) fun pm =>
       Expr.let_ (op2 (.add i64) (Arg.var base) (Arg.var pm.fst)) fun pa =>
       Expr.load i64 (Arg.var pa.fst) k) m := by
  refine wp_step_mul_i64 ?_
  refine wp_step_add_i64 ?_
  exact wp_load_array64 (i := i) haddr hi hm hk

private theorem wp_store_imm {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {base val : Val i64} {i : Nat} {xs : List (BitVec 64)} {R : Mem 64 → Prop}
    {k : Expr Val Cont rs} {m : Mem 64}
    (hi : i < xs.length) (hm : (array64 base xs ⋆ R) m)
    (haddr : base + BitVec.ofNat 64 i * 8#64 = base + BitVec.ofNat 64 (8 * i))
    (hk : ∀ m', (array64 base (xs.set i val) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X
      (Expr.let_ (op2 (.mul i64) (Arg.imm (BitVec.ofNat 64 i)) (Arg.imm 8#64)) fun pm =>
       Expr.let_ (op2 (.add i64) (Arg.var base) (Arg.var pm.fst)) fun pa =>
       Expr.store (Arg.var val) (Arg.var pa.fst) k) m := by
  refine wp_step_mul_i64 ?_
  refine wp_step_add_i64 ?_
  exact wp_store_array64 (i := i) haddr hi hm hk

private theorem wp_store_hdr3 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {dstSlot : BitVec 64} {v0 v1 v2 : Arg Val i64} {hdr : List (BitVec 64)}
    {R : Mem 64 → Prop} {k : Expr Val Cont rs} {m : Mem 64}
    (hhL : hdr.length = 3) (hm : (array64 dstSlot hdr ⋆ R) m)
    (hk : ∀ m', (array64 dstSlot [v0.val, v1.val, v2.val] ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X
      (Expr.let_ (op2 (.mul i64) (Arg.imm 0#64) (Arg.imm 8#64)) fun m0 =>
       Expr.let_ (op2 (.add i64) (Arg.var dstSlot) (Arg.var m0.fst)) fun a0 =>
       Expr.store v0 (Arg.var a0.fst)
         (Expr.let_ (op2 (.mul i64) (Arg.imm 1#64) (Arg.imm 8#64)) fun m1 =>
          Expr.let_ (op2 (.add i64) (Arg.var dstSlot) (Arg.var m1.fst)) fun a1 =>
          Expr.store v1 (Arg.var a1.fst)
            (Expr.let_ (op2 (.mul i64) (Arg.imm 2#64) (Arg.imm 8#64)) fun m2 =>
             Expr.let_ (op2 (.add i64) (Arg.var dstSlot) (Arg.var m2.fst)) fun a2 =>
             Expr.store v2 (Arg.var a2.fst) k))) m := by
  refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
  refine wp_store_array64 (i := 0) rfl (hhL ▸ (by decide : 0 < 3)) hm ?_
  intro m1 hm1
  refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
  refine wp_store_array64 (i := 1) rfl (by rw [List.length_set, hhL]; decide) hm1 ?_
  intro m2 hm2
  refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
  refine wp_store_array64 (i := 2) rfl
    (by rw [List.length_set, List.length_set, hhL]; decide) hm2 ?_
  intro m3 hm3
  rw [list_len3_set3 hhL] at hm3
  exact hk m3 hm3

private theorem wp_store_hdr3_after0 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {dstSlot : BitVec 64} {v0 v1 v2 : Arg Val i64} {hdr : List (BitVec 64)}
    {R : Mem 64 → Prop} {k : Expr Val Cont rs} {m : Mem 64}
    (hhL : hdr.length = 3) (hm : (array64 dstSlot hdr ⋆ R) m)
    (hk : ∀ m', (array64 dstSlot [v0.val, v1.val, v2.val] ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X
      (Expr.store v0 (Arg.var (dstSlot + 0#64 * 8#64))
        (Expr.let_ (op2 (.mul i64) (Arg.imm 1#64) (Arg.imm 8#64)) fun m1 =>
         Expr.let_ (op2 (.add i64) (Arg.var dstSlot) (Arg.var m1.fst)) fun a1 =>
         Expr.store v1 (Arg.var a1.fst)
           (Expr.let_ (op2 (.mul i64) (Arg.imm 2#64) (Arg.imm 8#64)) fun m2 =>
            Expr.let_ (op2 (.add i64) (Arg.var dstSlot) (Arg.var m2.fst)) fun a2 =>
            Expr.store v2 (Arg.var a2.fst) k))) m := by
  refine wp_store_array64 (i := 0) rfl (hhL ▸ (by decide : 0 < 3)) hm ?_
  intro m1 hm1
  refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
  refine wp_store_array64 (i := 1) rfl (by rw [List.length_set, hhL]; decide) hm1 ?_
  intro m2 hm2
  refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
  refine wp_store_array64 (i := 2) rfl
    (by rw [List.length_set, List.length_set, hhL]; decide) hm2 ?_
  intro m3 hm3
  rw [list_len3_set3 hhL] at hm3
  exact hk m3 hm3

private theorem bnScrMem_eq_parts (scrBase : BitVec 64)
    (p1 p2 t1 t2 ga gb q r g : List (BitVec 64)) :
    bnScrMem scrBase p1 p2 t1 t2 ga gb q r g =
      (array64 scrBase p1 ⋆ array64 (scrBase + 800#64) p2 ⋆
       array64 (scrBase + 1600#64) t1 ⋆ array64 (scrBase + 2400#64) t2 ⋆
       bnGcdScrMem scrBase ga gb q r g) := by
  unfold bnScrMem bnGcdScrMem; ac_rfl

private theorem bnScrMem_eq_div (scrBase : BitVec 64)
    (p1 p2 t1 t2 ga gb q r g : List (BitVec 64)) :
    bnScrMem scrBase p1 p2 t1 t2 ga gb q r g =
      (array64 scrBase p1 ⋆ array64 (scrBase + 800#64) p2 ⋆
       array64 (scrBase + 1600#64) t1 ⋆ array64 (scrBase + 2400#64) t2 ⋆
       array64 (scrBase + 5600#64) r ⋆ array64 (scrBase + 6400#64) g ⋆
       (array64 (scrBase + 3200#64) ga ⋆ array64 (scrBase + 4000#64) gb ⋆
        array64 (scrBase + 4800#64) q)) := by
  unfold bnScrMem; ac_rfl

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
  have h1 : (xs.take 3).length = 3 := List.length_take_of_le (hlen ▸ (by decide : 3 ≤ 99))
  have h2 : (xs.extract 3 51).length = 48 := by
    rw [List.extract_eq_take_drop, List.length_take, List.length_drop, hlen]; decide
  have h3 : (xs.drop 51).length = 48 := by rw [List.length_drop, hlen]
  have hgk {k : Nat} (hk : k < 3) : (xs.take 3)[k]! = xs[k]! := by
    rw [getElem!_pos _ k (h1.symm ▸ hk),
      getElem!_pos _ k (hlen ▸ Nat.lt_trans hk (by decide : 3 < 99)), List.getElem_take]
  refine ⟨xs.take 3, xs.extract 3 51, xs.drop 51, rfl, rfl, rfl, h1, h2, h3,
    hgk (by decide), hgk (by decide), hgk (by decide), ?_, ?_, ?_⟩
  · intro k hk
    rw [List.extract_eq_take_drop, List.extract_eq_take_drop, List.take_take,
      Nat.add_sub_cancel_left, Nat.min_eq_left hk]
  · intro k _
    rw [List.extract_eq_take_drop, Nat.add_sub_cancel_left]
  · simpa only [show BitVec.ofNat 64 (8 * 3) = 24#64 by decide,
      show BitVec.ofNat 64 (8 * (3 + 48)) = 408#64 by decide] using
      array64_extract_range slotPtr xs 3 48 (hlen ▸ (by decide : 3 + 48 ≤ 99))

public theorem bnSlot_join3 (slotPtr : BitVec 64) (hdr num den : List (BitVec 64))
    (hh : hdr.length = 3) (hn : num.length = 48) (hd : den.length = 48) :
    (hdr ++ num ++ den).length = 99 ∧
    (array64 slotPtr hdr ⋆
      array64 (slotPtr + 24#64) num ⋆
      array64 (slotPtr + 408#64) den) =
      array64 slotPtr (hdr ++ num ++ den) := by
  refine ⟨by rw [List.length_append, List.length_append, hh, hn, hd], ?_⟩
  simpa only [show BitVec.ofNat 64 (8 * 3) = 24#64 by decide,
    show BitVec.ofNat 64 (8 * (3 + 48)) = 408#64 by decide] using
    array64_join3 slotPtr hdr num den 3 48 hh hn

private theorem bnScrMem_to_any_slot {workPtr dstSlot : BitVec 64}
    {lhsSave p1 p2 t1 t2 ga gb q r g hdr nm dn : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hwf : BnScrWf p1 p2 t1 t2 ga gb q r g)
    (hhd : hdr.length = 3) (hnm : nm.length = 48) (hdn : dn.length = 48)
    (hm : (array64 workPtr lhsSave ⋆
      bnScrMem (workPtr + 792#64) p1 p2 t1 t2 ga gb q r g ⋆
      array64 dstSlot hdr ⋆ array64 (dstSlot + 24#64) nm ⋆
      array64 (dstSlot + 408#64) dn ⋆ R) m) :
    (array64 workPtr lhsSave ⋆ bnScrAny (workPtr + 792#64) ⋆
      array64 dstSlot (hdr ++ nm ++ dn) ⋆ R) m := by
  have hj := bnSlot_join3 dstSlot hdr nm dn hhd hnm hdn
  have hm1 : (bnScrMem (workPtr + 792#64) p1 p2 t1 t2 ga gb q r g ⋆
      (array64 workPtr lhsSave ⋆ array64 dstSlot (hdr ++ nm ++ dn) ⋆ R)) m := by
    rw [← hj.2]
    exact sep_cast hm (by ac_rfl)
  have hmAny : (bnScrAny (workPtr + 792#64) ⋆
      (array64 workPtr lhsSave ⋆ array64 dstSlot (hdr ++ nm ++ dn) ⋆ R)) m :=
    sep_mono (fun _ => bnScrMem_intro_any hwf) hm1
  exact sep_cast hmAny (by ac_rfl)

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
  have hlen : ([s, rn, rd] ++ num ++ den).length = 99 := by
    rw [List.length_append, List.length_append, hnL, hdL]; rfl
  have hx0 : ([s, rn, rd] ++ num ++ den)[0]! = s := rfl
  have hx1 : ([s, rn, rd] ++ num ++ den)[1]! = rn := rfl
  have hx2 : ([s, rn, rd] ++ num ++ den)[2]! = rd := rfl
  have hexN : ([s, rn, rd] ++ num ++ den).extract 3 (3 + rn.toNat) = num.take rn.toNat := by
    rw [List.extract_eq_take_drop, Nat.add_sub_cancel_left, List.append_assoc,
      List.drop_append, show [s, rn, rd].length = 3 from rfl,
      List.drop_of_length_le (Nat.le_refl 3), Nat.sub_self, List.nil_append, List.drop_zero,
      List.take_append_of_le_length (hnL ▸ hrn)]
  have hexD : ([s, rn, rd] ++ num ++ den).extract 51 (51 + rd.toNat) = den.take rd.toNat := by
    have h51 : ([s, rn, rd] ++ num).length = 51 := by rw [List.length_append, hnL]; rfl
    rw [List.extract_eq_take_drop, Nat.add_sub_cancel_left, List.drop_append, h51,
      List.drop_of_length_le (h51 ▸ Nat.le_refl 51), Nat.sub_self, List.nil_append, List.drop_zero]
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
    rw [hsplit] at hm; exact sep_cast hm (by ac_rfl)
  clear hm
  have h1lt : 1 < hdr.length := hhL ▸ (by decide : 1 < 3)
  have h2lt : 2 < hdr.length := hhL ▸ (by decide : 2 < 3)
  have hhdr1 : hdr[1]'h1lt = slotXs[1]! := by rw [← getElem!_pos hdr 1 h1lt]; exact hg1
  have hhdr2 : hdr[2]'h2lt = slotXs[2]! := by rw [← getElem!_pos hdr 2 h2lt]; exact hg2
  dsimp only [Func.wp, frat_bn_swap_num_den, frat_bn_swap_num_den_body]
  refine wp_load_imm h1lt hmHdr rfl ?_
  refine wp_load_imm h2lt hmHdr rfl ?_
  refine wp_step_add_i64 ?_
  apply frat_bn_copy_call_wp hCopy tmpXs num
    (R := array64 slotPtr hdr ⋆ array64 (slotPtr + 408#64) den ⋆ R)
    (by dsimp only [Arg.val]; rw [hhdr1]; exact le_len_of_le100 (le100_of_le48 hnLe) htmp)
    (by dsimp only [Arg.val]; rw [hhdr1]; exact le_len_of_le48 hnLe hnumL)
    (by dsimp only [Arg.val]
        change (array64 tmpPtr tmpXs ⋆ array64 (slotPtr + 24#64) num ⋆
          (array64 slotPtr hdr ⋆ array64 (slotPtr + 408#64) den ⋆ R)) m
        exact sep_cast hmHdr (by ac_rfl))
  intro m1 hm1
  dsimp only [Arg.val] at hm1 ⊢
  change (array64 tmpPtr _ ⋆ array64 (slotPtr + 24#64) num ⋆
    (array64 slotPtr hdr ⋆ array64 (slotPtr + 408#64) den ⋆ R)) m1 at hm1
  rw [hhdr1] at hm1
  obtain ⟨tmp1, htmp1Def⟩ : ∃ l, l = num.take slotXs[1]!.toNat ++ tmpXs.drop slotXs[1]!.toNat :=
    ⟨_, rfl⟩
  rw [← htmp1Def] at hm1
  have htmp1L : tmp1.length = 100 := by
    rw [htmp1Def, list_take_drop_len (le_len_of_le48 hnLe hnumL)
      (le_len_of_le100 (le100_of_le48 hnLe) htmp), htmp]
  refine wp_step_add_i64 ?_; refine wp_step_add_i64 ?_
  apply frat_bn_copy_call_wp hCopy num den
    (R := array64 slotPtr hdr ⋆ array64 tmpPtr tmp1 ⋆ R)
    (by dsimp only [Arg.val]; rw [hhdr2]; exact le_len_of_le48 hdLe hnumL)
    (by dsimp only [Arg.val]; rw [hhdr2]; exact le_len_of_le48 hdLe hdenL)
    (by dsimp only [Arg.val]
        change (array64 (slotPtr + 24#64) num ⋆ array64 (slotPtr + 408#64) den ⋆
          (array64 slotPtr hdr ⋆ array64 tmpPtr tmp1 ⋆ R)) m1
        exact sep_cast hm1 (by ac_rfl))
  intro m2 hm2
  dsimp only [Arg.val] at hm2 ⊢
  change (array64 (slotPtr + 24#64) _ ⋆ array64 (slotPtr + 408#64) den ⋆
    (array64 slotPtr hdr ⋆ array64 tmpPtr tmp1 ⋆ R)) m2 at hm2
  rw [hhdr2] at hm2
  obtain ⟨num1, hnum1Def⟩ : ∃ l, l = den.take slotXs[2]!.toNat ++ num.drop slotXs[2]!.toNat :=
    ⟨_, rfl⟩
  rw [← hnum1Def] at hm2
  have hnum1L : num1.length = 48 := by
    rw [hnum1Def, list_take_drop_len (le_len_of_le48 hdLe hdenL) (le_len_of_le48 hdLe hnumL), hnumL]
  refine wp_step_add_i64 ?_
  apply frat_bn_copy_call_wp hCopy den tmp1
    (R := array64 slotPtr hdr ⋆ array64 (slotPtr + 24#64) num1 ⋆ R)
    (by dsimp only [Arg.val]; rw [hhdr1]; exact le_len_of_le48 hnLe hdenL)
    (by dsimp only [Arg.val]; rw [hhdr1]; exact le_len_of_le100 (le100_of_le48 hnLe) htmp1L)
    (by dsimp only [Arg.val]
        change (array64 (slotPtr + 408#64) den ⋆ array64 tmpPtr tmp1 ⋆
          (array64 slotPtr hdr ⋆ array64 (slotPtr + 24#64) num1 ⋆ R)) m2
        exact sep_cast hm2 (by ac_rfl))
  intro m3 hm3
  dsimp only [Arg.val] at hm3 ⊢
  change (array64 (slotPtr + 408#64) _ ⋆ array64 tmpPtr tmp1 ⋆
    (array64 slotPtr hdr ⋆ array64 (slotPtr + 24#64) num1 ⋆ R)) m3 at hm3
  rw [hhdr1] at hm3
  obtain ⟨den1, hden1Def⟩ : ∃ l, l = tmp1.take slotXs[1]!.toNat ++ den.drop slotXs[1]!.toNat :=
    ⟨_, rfl⟩
  rw [← hden1Def] at hm3
  have hden1L : den1.length = 48 := by
    rw [hden1Def, list_take_drop_len (le_len_of_le100 (le100_of_le48 hnLe) htmp1L)
      (le_len_of_le48 hnLe hdenL), hdenL]
  have hm3Hdr : (array64 slotPtr hdr ⋆
      (array64 (slotPtr + 24#64) num1 ⋆ array64 (slotPtr + 408#64) den1 ⋆
        array64 tmpPtr tmp1 ⋆ R)) m3 := sep_cast hm3 (by ac_rfl)
  refine wp_store_imm h1lt hm3Hdr rfl ?_
  intro m4 hm4
  refine wp_store_imm (by rw [List.length_set]; exact h2lt) hm4 rfl ?_
  intro m5 hm5
  rw [wp_ret]
  rw [hhdr1, hhdr2, list_len3_set12 hhL, hg0] at hm5
  have hj := bnSlot_join3 slotPtr [slotXs[0]!, slotXs[2]!, slotXs[1]!] num1 den1
    rfl hnum1L hden1L
  have hmFin : (array64 slotPtr ([slotXs[0]!, slotXs[2]!, slotXs[1]!] ++ num1 ++ den1) ⋆
      array64 tmpPtr tmp1 ⋆ R) m5 := by
    rw [← hj.2]; exact sep_cast hm5 (by ac_rfl)
  refine hQ _ tmp1 m5 htmp1L ?_ hmFin
  have hnum1_tk : num1.take slotXs[2]!.toNat = slotXs.extract 51 (51 + slotXs[2]!.toNat) := by
    rw [hnum1Def, list_take_drop_take (le_len_of_le48 hdLe hdenL), hdenTk _ hdLe]
  have hden1_tk : den1.take slotXs[1]!.toNat = slotXs.extract 3 (3 + slotXs[1]!.toNat) := by
    rw [hden1Def, list_take_drop_take (le_len_of_le100 (le100_of_le48 hnLe) htmp1L),
      htmp1Def, list_take_drop_take (le_len_of_le48 hnLe hnumL), hnumTk _ hnLe]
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

private theorem take1_limbsVal_eq_get0 {xs : List (BitVec 64)} {v : Nat}
    (hpos : 0 < xs.length) (hv : limbsVal (xs.take 1) = v) :
    (xs[0]'hpos).toNat = v := by
  cases xs with
  | nil => exact absurd hpos (by decide)
  | cons x _ => exact (limbsVal_singleton x).symm.trans hv

private theorem frat_bn_gcd_u64_fast_wp {Γ : Env}
    (hU64 : Γ.Has "frat_u64_gcd" fratU64GcdSpec)
    {Q : Post [i64]} {X : XPost} {pA pB pG : BitVec 64}
    {xsA xsB g0 : List (BitVec 64)} {Ra Rb Rg : Mem 64 → Prop} {m : Mem 64}
    {aVal bVal gVal : Nat}
    (haPos : 0 < aVal) (hgEq : Nat.gcd aVal bVal = gVal)
    (haLen1 : 0 < xsA.length) (hbLen1 : 0 < xsB.length) (hgL : g0.length = 100)
    (haTake : limbsVal (xsA.take 1) = aVal) (hbTake : limbsVal (xsB.take 1) = bVal)
    (hmA : (array64 pA xsA ⋆ Ra) m) (hmB : (array64 pB xsB ⋆ Rb) m)
    (hmG : (array64 pG g0 ⋆ Rg) m)
    (hDone : ∀ gOut mOut, gOut.length = 100 → limbLenNat gVal ≤ 100 →
      limbsVal (gOut.take (limbLenNat gVal)) = gVal →
      (array64 pG gOut ⋆ Rg) mOut →
      Q (BitVec.ofNat 64 (limbLenNat gVal), ()) mOut) :
    wp Γ Q X
      (Expr.let_ (op2 (.mul i64) (Arg.imm 0#64) (Arg.imm 8#64)) fun pm1 =>
       Expr.let_ (op2 (.add i64) (Arg.var pA) (Arg.var pm1.fst)) fun pa1 =>
       Expr.load i64 (Arg.var pa1.fst) fun va =>
       Expr.let_ (op2 (.mul i64) (Arg.imm 0#64) (Arg.imm 8#64)) fun pm2 =>
       Expr.let_ (op2 (.add i64) (Arg.var pB) (Arg.var pm2.fst)) fun pa2 =>
       Expr.load i64 (Arg.var pa2.fst) fun vb =>
       Expr.call (as := [i64, i64]) (bs := [i64]) "frat_u64_gcd"
         (Arg.var va, Arg.var vb, ()) fun pg =>
       Expr.let_ (op2 (.mul i64) (Arg.imm 0#64) (Arg.imm 8#64)) fun pm3 =>
       Expr.let_ (op2 (.add i64) (Arg.var pG) (Arg.var pm3.fst)) fun pa3 =>
       Expr.store (Arg.var pg.fst) (Arg.var pa3.fst)
         (Expr.ret (Arg.imm 1#64, ()))) m := by
  refine wp_load_imm haLen1 hmA rfl ?_
  refine wp_load_imm hbLen1 hmB rfl ?_
  apply frat_u64_gcd_call_wp hU64
  refine wp_store_imm (lt_len_of_eq100 hgL) hmG rfl ?_
  intro mOut hmOut
  rw [wp_ret]
  have ha0V : (xsA[0]'haLen1).toNat = aVal := take1_limbsVal_eq_get0 haLen1 haTake
  have hb0V : (xsB[0]'hbLen1).toNat = bVal := take1_limbsVal_eq_get0 hbLen1 hbTake
  obtain ⟨hgl1, hgTo⟩ := gcd_u64_single_limb ha0V hb0V haPos
  rw [hgEq] at hgl1 hgTo
  change Q (1#64, ()) mOut
  rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 (limbLenNat gVal) by rw [hgl1]]
  let gOut := g0.set 0 (BitVec.ofNat 64
    (Nat.gcd (xsA[0]'haLen1).toNat (xsB[0]'hbLen1).toNat))
  refine hDone gOut mOut (by rw [List.length_set, hgL]) (by rw [hgl1]; decide) ?_ hmOut
  rw [hgl1]
  have hgTake1 : gOut.take 1 = [BitVec.ofNat 64 gVal] := by
    dsimp only [gOut]; rw [ha0V, hb0V, hgEq]
    cases g0 with | nil => simp at hgL | cons _ _ => rfl
  rw [hgTake1, limbsVal_singleton, hgTo]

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
  obtain ⟨Rab, hRab⟩ : ∃ P : Mem 64 → Prop, P = (array64 a aXs ⋆ array64 b bXs ⋆ R) := ⟨_, rfl⟩
  obtain ⟨Rfix, hRfix⟩ : ∃ P : Mem 64 → Prop, P = (array64 (scrBase + 6400#64) g0 ⋆ Rab) :=
    ⟨_, rfl⟩
  have hm2B : (array64 (scrBase + 3200#64) gaInit ⋆ array64 (scrBase + 4000#64) gbInit ⋆
      array64 (scrBase + 4800#64) q0 ⋆ array64 (scrBase + 5600#64) r0 ⋆ Rfix) m2 := by
    rw [hRfix, hRab]; exact sep_cast hm2 (by ac_rfl)
  intro ⟨Jbrk, ⟨⟩⟩ ⟨hJbrk, _⟩
  dsimp only
  have hAfterLoop : ∀ (naF nbF : BitVec 64) (gaF gbF qF rF : List (BitVec 64)) (mF : Mem 64),
      gaF.length = 100 → gbF.length = 100 → qF.length = 100 → rF.length = 100 →
      naF.toNat = limbLenNat gVal → naF.toNat ≤ 100 →
      limbsVal (gaF.take (limbLenNat gVal)) = gVal →
      (array64 (scrBase + 3200#64) gaF ⋆ array64 (scrBase + 4000#64) gbF ⋆
        array64 (scrBase + 4800#64) qF ⋆ array64 (scrBase + 5600#64) rF ⋆ Rfix) mF →
      Jbrk (naF, nbF, ()) mF := by
    intro naF nbF gaF gbF qF rF mF hgaFL hgbFL hqFL hrFL hnaFEq hnaF100 hgaFV hmF
    apply hJbrk (naF, nbF, ()) mF
    apply frat_bn_copy_call_wp hCopy g0 gaF
      (R := array64 (scrBase + 4000#64) gbF ⋆ array64 (scrBase + 4800#64) qF ⋆
        array64 (scrBase + 5600#64) rF ⋆ Rab)
      (by dsimp only [Arg.val]; exact le_len_of_le100 hnaF100 hgL)
      (by dsimp only [Arg.val]; exact le_len_of_le100 hnaF100 hgaFL)
      (by dsimp only [Arg.val]; rw [hRfix] at hmF; exact sep_cast hmF (by ac_rfl))
    intro mOut hmOut
    rw [wp_ret]
    dsimp only [Arg.val] at hmOut ⊢
    obtain ⟨gOut, hgOutDef⟩ : ∃ l, l = gaF.take naF.toNat ++ g0.drop naF.toNat := ⟨_, rfl⟩
    rw [← hgOutDef] at hmOut
    have hgOutL : gOut.length = 100 := by
      rw [hgOutDef, list_take_drop_len (le_len_of_le100 hnaF100 hgaFL)
        (le_len_of_le100 hnaF100 hgL), hgL]
    have hnaF_bv : naF = BitVec.ofNat 64 (limbLenNat gVal) := by
      apply BitVec.eq_of_toNat_eq
      rw [hnaFEq, bv64_toNat_ofNat_le100 (hnaFEq ▸ hnaF100)]
    change Q (naF, ()) mOut
    rw [hnaF_bv]
    refine hQ gaF gbF qF rF gOut mOut ⟨hgaFL, hgbFL, hqFL, hrFL, hgOutL⟩ (hnaFEq ▸ hnaF100) ?_ ?_
    · change limbsVal (gOut.take (limbLenNat gVal)) = gVal
      rw [← hnaFEq, hgOutDef, list_take_drop_take (le_len_of_le100 hnaF100 hgaFL), hnaFEq, hgaFV]
    · unfold bnGcdScrMem; rw [hRab] at hmOut; exact sep_cast hmOut (by ac_rfl)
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
        (array64 (scrBase + 3200#64) gaC ⋆ array64 (scrBase + 4000#64) gbC ⋆
          array64 (scrBase + 4800#64) qC ⋆ array64 (scrBase + 5600#64) rC ⋆ Rfix) mL
  refine wp_loop_group Inv ?_ ?_
  · rintro Jloop bCur ⟨naC, nbC, ⟨⟩⟩ mL hIH
      ⟨aCur, gaC, gbC, qC, rC, haCPos, hbCPos, hgaCL, hgbCL, hqCL, hrCL,
        hnaCEq, hnbCEq, hnaC100, hnbC100, hgaCV, hgbCV, hgcdC, hmL⟩
    dsimp only [Blocks.get_here]
    have hnbCPos : 0 < nbC.toNat := hnbCEq ▸ (limbLenNat_pos_iff bCur).mpr hbCPos
    have hnaCPos : 0 < naC.toNat := hnaCEq ▸ (limbLenNat_pos_iff aCur).mpr haCPos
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
          exact limb_last_nonzero_of_limbLenNat (hnbCEq ▸ le_len_of_le100 hnbC100 hgbCL)
            (hnbCEq ▸ hnbCPos) (by rw [hgbCV])
        apply frat_bn_divmod_call_wp hDivMod gaC gbC qC rC (R := Rfix)
          (by dsimp only [Arg.val]; exact hnaCPos)
          (by dsimp only [Arg.val]; exact hnbCPos)
          (by dsimp only [Arg.val]; exact le_len_of_le100 hnaC100 hgaCL)
          (by dsimp only [Arg.val]; exact le_len_of_le100 hnbC100 hgbCL)
          (by dsimp only [Arg.val]; exact le_len_of_le100 hnaC100 hqCL)
          (by dsimp only [Arg.val]; exact le_len_of_le100 hnbC100 hrCL)
          (by dsimp only [Arg.val]; exact hgbLast)
          (by dsimp only [Arg.val]; exact sep_cast hmL (by ac_rfl))
        intro qC1 rC1 mL1 hqC1L hrC1L _ hremV hmL1
        dsimp only [Arg.val] at hremV hmL1
        rw [hnaCEq, hnbCEq, hgaCV, hgbCV] at hremV
        have hqC1L' : qC1.length = 100 := hqC1L.trans hqCL
        have hrC1L' : rC1.length = 100 := hrC1L.trans hrCL
        apply frat_bn_trim_call_wp hTrim rC1
          (R := array64 (scrBase + 3200#64) gaC ⋆ array64 (scrBase + 4000#64) gbC ⋆
            array64 (scrBase + 4800#64) qC1 ⋆ Rfix)
          (by dsimp only [Arg.val]; exact le_len_of_le100 hnbC100 hrC1L')
          (by dsimp only [Arg.val]; exact sep_cast hmL1 (by ac_rfl))
        have htl_rem : trimLenLoop rC1 nbC.toNat = limbLenNat (aCur % bCur) := by
          rw [← hremV, ← hnbCEq]
          exact (limbLenNat_trimLenLoop (xs := rC1) (n := nbC.toNat)
            (le_len_of_le100 hnbC100 hrC1L')).symm
        have hrem100 : limbLenNat (aCur % bCur) ≤ 100 :=
          Nat.le_trans
            (limbLenNat_mono (Nat.le_of_lt (Nat.mod_lt aCur hbCPos)))
            (hnbCEq ▸ hnbC100)
        have hnr_to : (BitVec.ofNat 64 (trimLenLoop rC1 nbC.toNat)).toNat =
            limbLenNat (aCur % bCur) := by
          rw [htl_rem, bv64_toNat_ofNat_le100 hrem100]
        have hremTake : limbsVal (rC1.take (limbLenNat (aCur % bCur))) = aCur % bCur := by
          rw [← htl_rem, ← hremV, ← hnbCEq]
          exact limbsVal_trimLenLoop rC1 nbC.toNat (le_len_of_le100 hnbC100 hrC1L')
        apply frat_bn_copy_call_wp hCopy gaC gbC
          (R := array64 (scrBase + 4800#64) qC1 ⋆ array64 (scrBase + 5600#64) rC1 ⋆ Rfix)
          (by dsimp only [Arg.val]; exact le_len_of_le100 hnbC100 hgaCL)
          (by dsimp only [Arg.val]; exact le_len_of_le100 hnbC100 hgbCL)
          (by dsimp only [Arg.val]; exact sep_cast hmL1 (by ac_rfl))
        intro mL2 hmL2
        dsimp only [Arg.val] at hmL2
        obtain ⟨gaNext, hgaNDef⟩ : ∃ l, l = gbC.take nbC.toNat ++ gaC.drop nbC.toNat := ⟨_, rfl⟩
        rw [← hgaNDef] at hmL2
        have hgaNextL : gaNext.length = 100 := by
          rw [hgaNDef, list_take_drop_len (le_len_of_le100 hnbC100 hgbCL)
            (le_len_of_le100 hnbC100 hgaCL), hgaCL]
        have hgaNextV : limbsVal (gaNext.take (limbLenNat bCur)) = bCur := by
          rw [hgaNDef, ← hnbCEq, list_take_drop_take (le_len_of_le100 hnbC100 hgbCL), hnbCEq, hgbCV]
        have hgcdNext : Nat.gcd bCur (aCur % bCur) = gVal := by
          rw [Nat.gcd_comm, ← Nat.gcd_rec, Nat.gcd_comm]; exact hgcdC
        refine wp_step_cmp_i64 .eq ?_
        rw [wp_jnz]
        constructor
        · intro hnr0B
          rw [wp_jump]
          dsimp only [Arg.val, CmpOp.evalBits] at hnr0B
          have hnr0 : limbLenNat (aCur % bCur) = 0 := by
            have h1 := congrArg BitVec.toNat (of_decide_eq_true hnr0B)
            rwa [hnr_to] at h1
          have hmod0 : aCur % bCur = 0 := (limbLenNat_zero_iff _).mp hnr0
          have hbEqG : bCur = gVal := by
            rw [hmod0, Nat.gcd_zero_right] at hgcdNext; exact hgcdNext
          exact hAfterLoop nbC nbC gaNext gbC qC1 rC1 mL2
            hgaNextL hgbCL hqC1L' hrC1L' (hbEqG ▸ hnbCEq) hnbC100 (hbEqG ▸ hgaNextV)
            (sep_cast hmL2 (by ac_rfl))
        · intro hnrNzB
          dsimp only [Arg.val, CmpOp.evalBits] at hnrNzB
          have hremPos : 0 < aCur % bCur := by
            have hne := of_decide_eq_false hnrNzB
            rw [htl_rem] at hne
            exact (limbLenNat_pos_iff _).mp (pos_of_bv64_ne_zero hne)
          apply frat_bn_copy_call_wp hCopy gbC rC1
            (R := array64 (scrBase + 3200#64) gaNext ⋆ array64 (scrBase + 4800#64) qC1 ⋆ Rfix)
            (by dsimp only [Arg.val]; rw [hnr_to]; exact le_len_of_le100 hrem100 hgbCL)
            (by dsimp only [Arg.val]; rw [hnr_to]; exact le_len_of_le100 hrem100 hrC1L')
            (by dsimp only [Arg.val]; exact sep_cast hmL2 (by ac_rfl))
          intro mL3 hmL3
          rw [wp_jump]
          dsimp only [Arg.val] at hmL3
          rw [hnr_to] at hmL3
          obtain ⟨gbNext, hgbNDef⟩ :
              ∃ l, l = rC1.take (limbLenNat (aCur % bCur)) ++
                gbC.drop (limbLenNat (aCur % bCur)) := ⟨_, rfl⟩
          rw [← hgbNDef] at hmL3
          have hgbNextL : gbNext.length = 100 := by
            rw [hgbNDef, list_take_drop_len (le_len_of_le100 hrem100 hrC1L')
              (le_len_of_le100 hrem100 hgbCL), hgbCL]
          have hgbNextV : limbsVal (gbNext.take (limbLenNat (aCur % bCur))) = aCur % bCur := by
            rw [hgbNDef, list_take_drop_take (le_len_of_le100 hrem100 hrC1L'), hremTake]
          exact hIH (aCur % bCur)
            (nbC, BitVec.ofNat 64 (trimLenLoop rC1 nbC.toNat), ()) mL3
            (Nat.mod_lt aCur hbCPos)
            ⟨bCur, gaNext, gbNext, qC1, rC1, hbCPos, hremPos, hgaNextL, hgbNextL,
              hqC1L', hrC1L', hnbCEq, hnr_to, hnbC100, hnr_to.symm ▸ hrem100,
              hgaNextV, hgbNextV, hgcdNext, sep_cast hmL3 (by ac_rfl)⟩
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
              (array64 (scrBase + 4000#64) gbC ⋆ array64 (scrBase + 4800#64) qC ⋆
                array64 (scrBase + 5600#64) rC ⋆ Rfix)) mL := sep_cast hmL (by ac_rfl)
          have hmGb : (array64 (scrBase + 4000#64) gbC ⋆
              (array64 (scrBase + 3200#64) gaC ⋆ array64 (scrBase + 4800#64) qC ⋆
                array64 (scrBase + 5600#64) rC ⋆ Rfix)) mL := sep_cast hmL (by ac_rfl)
          have hmG0 : (array64 (scrBase + 6400#64) g0 ⋆
              (array64 (scrBase + 3200#64) gaC ⋆ array64 (scrBase + 4000#64) gbC ⋆
                array64 (scrBase + 4800#64) qC ⋆ array64 (scrBase + 5600#64) rC ⋆ Rab)) mL := by
            rw [hRfix] at hmL; exact sep_cast hmL (by ac_rfl)
          refine frat_bn_gcd_u64_fast_wp hU64 haCPos hgcdC
            (lt_len_of_eq100 hgaCL) (lt_len_of_eq100 hgbCL) hgL
            (by rw [← hna1, hnaCEq]; exact hgaCV) (by rw [← hnb1, hnbCEq]; exact hgbCV)
            hmGa hmGb hmG0 ?_
          intro gOut mOut hgOutL hgl100 hgOutV hmOut
          refine hQ gaC gbC qC rC gOut mOut ⟨hgaCL, hgbCL, hqCL, hrCL, hgOutL⟩ hgl100 hgOutV ?_
          unfold bnGcdScrMem; rw [hRab] at hmOut; exact sep_cast hmOut (by ac_rfl)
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
        htna_to.trans htna_eq, htnb_to.trans htnb_eq,
        htna_to.symm ▸ htna100, htnb_to.symm ▸ htnb100,
        htna_eq ▸ hgaInitV, htnb_eq ▸ hgbInitV, rfl, hm2B⟩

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
  obtain ⟨Rqr, hRqr⟩ : ∃ P : Mem 64 → Prop,
      P = (array64 (scrBase + 4800#64) q0 ⋆ array64 (scrBase + 5600#64) r0 ⋆ R) := ⟨_, rfl⟩
  have hmS : (array64 a aXs ⋆ array64 b bXs ⋆ array64 (scrBase + 3200#64) ga0 ⋆
      array64 (scrBase + 4000#64) gb0 ⋆ array64 (scrBase + 6400#64) g0 ⋆ Rqr) m := by
    unfold bnGcdScrMem at hm; rw [hRqr]; exact sep_cast hm (by ac_rfl)
  dsimp only [Func.wp, frat_bn_gcd, frat_bn_gcd_body]
  t_wp_unfold
  apply frat_bn_trim_call_wp hTrim aXs
    (R := array64 b bXs ⋆ array64 (scrBase + 3200#64) ga0 ⋆
      array64 (scrBase + 4000#64) gb0 ⋆ array64 (scrBase + 6400#64) g0 ⋆ Rqr)
    (by dsimp only [Arg.val]; exact hnaL)
    (by dsimp only [Arg.val]; exact sep_cast hmS (by ac_rfl))
  apply frat_bn_trim_call_wp hTrim bXs
    (R := array64 a aXs ⋆ array64 (scrBase + 3200#64) ga0 ⋆
      array64 (scrBase + 4000#64) gb0 ⋆ array64 (scrBase + 6400#64) g0 ⋆ Rqr)
    (by dsimp only [Arg.val]; exact hnbL)
    (by dsimp only [Arg.val]; exact sep_cast hmS (by ac_rfl))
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
  have htnaA : tna ≤ aXs.length := Nat.le_trans htna_le hnaL
  have htnbB : tnb ≤ bXs.length := Nat.le_trans htnb_le hnbL
  have htna_to : (BitVec.ofNat 64 tna).toNat = tna := bv64_toNat_ofNat_le100 htna100
  have htnb_to : (BitVec.ofNat 64 tnb).toNat = tnb := bv64_toNat_ofNat_le100 htnb100
  have ha_take : limbsVal (aXs.take tna) = aVal := limbsVal_trimLenLoop aXs na0.toNat hnaL
  have hb_take : limbsVal (bXs.take tnb) = bVal := limbsVal_trimLenLoop bXs nb0.toNat hnbL
  have hsb400 : @HAdd.hAdd (Val i64) (Val i64) (Val i64) _ scrBase ((8 : BitVec 64) * 400) =
      (scrBase : BitVec 64) + 3200#64 := by
    change (scrBase : BitVec 64) + (8 : BitVec 64) * 400 = _
    rw [show (8 : BitVec 64) * 400 = 3200#64 by decide]
  have hsb500 : @HAdd.hAdd (Val i64) (Val i64) (Val i64) _ scrBase ((8 : BitVec 64) * 500) =
      (scrBase : BitVec 64) + 4000#64 := by
    change (scrBase : BitVec 64) + (8 : BitVec 64) * 500 = _
    rw [show (8 : BitVec 64) * 500 = 4000#64 by decide]
  have hsb800 : @HAdd.hAdd (Val i64) (Val i64) (Val i64) _ scrBase ((8 : BitVec 64) * 800) =
      (scrBase : BitVec 64) + 6400#64 := by
    change (scrBase : BitVec 64) + (8 : BitVec 64) * 800 = _
    rw [show (8 : BitVec 64) * 800 = 6400#64 by decide]
  refine wp_step_cmp_i64 .eq ?_
  rw [wp_jnz]
  constructor
  · intro hna0B
    dsimp only [Arg.val, CmpOp.evalBits] at hna0B
    have htna0 : tna = 0 := eq_zero_of_bv64_eq_zero htna100 (of_decide_eq_true hna0B)
    have haVal0 : aVal = 0 := (limbLenNat_zero_iff aVal).mp (htna_eq ▸ htna0)
    have hgEq : gVal = bVal := by dsimp only [gVal]; rw [haVal0, Nat.gcd_zero_left]
    apply frat_bn_copy_call_wp hCopy g0 bXs
      (R := array64 a aXs ⋆ array64 (scrBase + 3200#64) ga0 ⋆
        array64 (scrBase + 4000#64) gb0 ⋆ Rqr)
      (by dsimp only [Arg.val]; rw [show trimLenLoop bXs nb0.toNat = tnb from rfl, htnb_to]
          exact le_len_of_le100 htnb100 hgL)
      (by dsimp only [Arg.val]; rw [show trimLenLoop bXs nb0.toNat = tnb from rfl, htnb_to]
          exact htnbB)
      (by dsimp only [Arg.val]; rw [hsb800]; exact sep_cast hmS (by ac_rfl))
    intro m1 hm1
    rw [wp_ret]
    dsimp only [Arg.val] at hm1 ⊢
    rw [hsb800, show trimLenLoop bXs nb0.toNat = tnb from rfl, htnb_to] at hm1
    obtain ⟨g1, hg1Def⟩ : ∃ l, l = bXs.take tnb ++ g0.drop tnb := ⟨_, rfl⟩
    rw [← hg1Def] at hm1
    have hg1L : g1.length = 100 := by
      rw [hg1Def, list_take_drop_len htnbB (le_len_of_le100 htnb100 hgL), hgL]
    have hgl : limbLenNat gVal = tnb := by rw [hgEq, ← htnb_eq]
    change Q (BitVec.ofNat 64 tnb, ()) m1
    rw [← hgl]
    refine hQ ga0 gb0 q0 r0 g1 m1 ⟨hgaL, hgbL, hqL, hrL, hg1L⟩ (hgl.symm ▸ htnb100) ?_ ?_
    · change limbsVal (g1.take (limbLenNat gVal)) = gVal
      rw [hgl, hg1Def, list_take_drop_take htnbB, hb_take, hgEq]
    · unfold bnGcdScrMem; rw [hRqr] at hm1; exact sep_cast hm1 (by ac_rfl)
  · intro hnaNzB
    dsimp only [Arg.val, CmpOp.evalBits] at hnaNzB
    have htnaPos : 0 < tna := pos_of_bv64_ne_zero (of_decide_eq_false hnaNzB)
    have haPos : 0 < aVal := (limbLenNat_pos_iff aVal).mp (htna_eq ▸ htnaPos)
    refine wp_step_cmp_i64 .eq ?_
    rw [wp_jnz]
    constructor
    · intro hnb0B
      dsimp only [Arg.val, CmpOp.evalBits] at hnb0B
      have htnb0 : tnb = 0 := eq_zero_of_bv64_eq_zero htnb100 (of_decide_eq_true hnb0B)
      have hbVal0 : bVal = 0 := (limbLenNat_zero_iff bVal).mp (htnb_eq ▸ htnb0)
      have hgEq : gVal = aVal := by dsimp only [gVal]; rw [hbVal0, Nat.gcd_zero_right]
      apply frat_bn_copy_call_wp hCopy g0 aXs
        (R := array64 b bXs ⋆ array64 (scrBase + 3200#64) ga0 ⋆
          array64 (scrBase + 4000#64) gb0 ⋆ Rqr)
        (by dsimp only [Arg.val]; rw [show trimLenLoop aXs na0.toNat = tna from rfl, htna_to]
            exact le_len_of_le100 htna100 hgL)
        (by dsimp only [Arg.val]; rw [show trimLenLoop aXs na0.toNat = tna from rfl, htna_to]
            exact htnaA)
        (by dsimp only [Arg.val]; rw [hsb800]; exact sep_cast hmS (by ac_rfl))
      intro m1 hm1
      rw [wp_ret]
      dsimp only [Arg.val] at hm1 ⊢
      rw [hsb800, show trimLenLoop aXs na0.toNat = tna from rfl, htna_to] at hm1
      obtain ⟨g1, hg1Def⟩ : ∃ l, l = aXs.take tna ++ g0.drop tna := ⟨_, rfl⟩
      rw [← hg1Def] at hm1
      have hg1L : g1.length = 100 := by
        rw [hg1Def, list_take_drop_len htnaA (le_len_of_le100 htna100 hgL), hgL]
      have hgl : limbLenNat gVal = tna := by rw [hgEq, ← htna_eq]
      change Q (BitVec.ofNat 64 tna, ()) m1
      rw [← hgl]
      refine hQ ga0 gb0 q0 r0 g1 m1 ⟨hgaL, hgbL, hqL, hrL, hg1L⟩ (hgl.symm ▸ htna100) ?_ ?_
      · change limbsVal (g1.take (limbLenNat gVal)) = gVal
        rw [hgl, hg1Def, list_take_drop_take htnaA, ha_take, hgEq]
      · unfold bnGcdScrMem; rw [hRqr] at hm1; exact sep_cast hm1 (by ac_rfl)
    · intro hnbNzB
      dsimp only [Arg.val, CmpOp.evalBits] at hnbNzB
      have htnbPos : 0 < tnb := pos_of_bv64_ne_zero (of_decide_eq_false hnbNzB)
      have hbPos : 0 < bVal := (limbLenNat_pos_iff bVal).mp (htnb_eq ▸ htnbPos)
      intro ⟨Jmain, ⟨⟩⟩ ⟨hJmain, _⟩
      dsimp only
      have hMainPath : Jmain () m := by
        apply hJmain () m
        apply frat_bn_copy_call_wp hCopy ga0 aXs
          (R := array64 b bXs ⋆ array64 (scrBase + 4000#64) gb0 ⋆
            array64 (scrBase + 6400#64) g0 ⋆ Rqr)
          (by dsimp only [Arg.val]; rw [show trimLenLoop aXs na0.toNat = tna from rfl, htna_to]
              exact le_len_of_le100 htna100 hgaL)
          (by dsimp only [Arg.val]; rw [show trimLenLoop aXs na0.toNat = tna from rfl, htna_to]
              exact htnaA)
          (by dsimp only [Arg.val]; rw [hsb400]; exact sep_cast hmS (by ac_rfl))
        intro m1 hm1
        dsimp only [Arg.val] at hm1
        rw [hsb400, show trimLenLoop aXs na0.toNat = tna from rfl, htna_to] at hm1
        obtain ⟨gaInit, hgaIDef⟩ : ∃ l, l = aXs.take tna ++ ga0.drop tna := ⟨_, rfl⟩
        rw [← hgaIDef] at hm1
        have hgaInitL : gaInit.length = 100 := by
          rw [hgaIDef, list_take_drop_len htnaA (le_len_of_le100 htna100 hgaL), hgaL]
        have hgaInitV : limbsVal (gaInit.take tna) = aVal := by
          rw [hgaIDef, list_take_drop_take htnaA, ha_take]
        apply frat_bn_copy_call_wp hCopy gb0 bXs
          (R := array64 a aXs ⋆ array64 (scrBase + 3200#64) gaInit ⋆
            array64 (scrBase + 6400#64) g0 ⋆ Rqr)
          (by dsimp only [Arg.val]; rw [show trimLenLoop bXs nb0.toNat = tnb from rfl, htnb_to]
              exact le_len_of_le100 htnb100 hgbL)
          (by dsimp only [Arg.val]; rw [show trimLenLoop bXs nb0.toNat = tnb from rfl, htnb_to]
              exact htnbB)
          (by dsimp only [Arg.val]; rw [hsb500]; exact sep_cast hm1 (by ac_rfl))
        intro m2 hm2
        dsimp only [Arg.val] at hm2
        rw [hsb500, show trimLenLoop bXs nb0.toNat = tnb from rfl, htnb_to] at hm2
        obtain ⟨gbInit, hgbIDef⟩ : ∃ l, l = bXs.take tnb ++ gb0.drop tnb := ⟨_, rfl⟩
        rw [← hgbIDef] at hm2
        have hgbInitL : gbInit.length = 100 := by
          rw [hgbIDef, list_take_drop_len htnbB (le_len_of_le100 htnb100 hgbL), hgbL]
        have hgbInitV : limbsVal (gbInit.take tnb) = bVal := by
          rw [hgbIDef, list_take_drop_take htnbB, hb_take]
        exact frat_bn_gcd_loop_wp hTrim hCopy hDivMod hU64 haPos hbPos
          hgaInitL hgbInitL hqL hrL hgL htna_eq htnb_eq htna100 htnb100 htna_to htnb_to
          hgaInitV hgbInitV (by rw [hRqr] at hm2; exact sep_cast hm2 (by ac_rfl)) hQ rfl
      refine wp_step_cmp_i64 .eq ?_
      rw [wp_jnz]
      constructor
      · intro hna1B
        dsimp only [Arg.val, CmpOp.evalBits] at hna1B
        have htna1 : tna = 1 := eq_one_of_bv64_eq_one htna100 (of_decide_eq_true hna1B)
        refine wp_step_cmp_i64 .eq ?_
        rw [wp_jnz]
        constructor
        · intro hnb1B
          dsimp only [Arg.val, CmpOp.evalBits] at hnb1B
          have htnb1 : tnb = 1 := eq_one_of_bv64_eq_one htnb100 (of_decide_eq_true hnb1B)
          have hmA : (array64 a aXs ⋆
              (array64 b bXs ⋆ array64 (scrBase + 3200#64) ga0 ⋆
                array64 (scrBase + 4000#64) gb0 ⋆ array64 (scrBase + 6400#64) g0 ⋆ Rqr)) m :=
            sep_cast hmS (by ac_rfl)
          have hmB : (array64 b bXs ⋆
              (array64 a aXs ⋆ array64 (scrBase + 3200#64) ga0 ⋆
                array64 (scrBase + 4000#64) gb0 ⋆ array64 (scrBase + 6400#64) g0 ⋆ Rqr)) m :=
            sep_cast hmS (by ac_rfl)
          have hmG : (array64 (scrBase + 6400#64) g0 ⋆
              (array64 a aXs ⋆ array64 b bXs ⋆ array64 (scrBase + 3200#64) ga0 ⋆
                array64 (scrBase + 4000#64) gb0 ⋆ Rqr)) m :=
            sep_cast hmS (by ac_rfl)
          rw [hsb800]
          refine frat_bn_gcd_u64_fast_wp hU64 haPos rfl
            (by rwa [htna1] at htnaA) (by rwa [htnb1] at htnbB) hgL
            (htna1 ▸ ha_take) (htnb1 ▸ hb_take) hmA hmB hmG ?_
          intro gOut mOut hgOutL hgl100 hgOutV hmOut
          refine hQ ga0 gb0 q0 r0 gOut mOut ⟨hgaL, hgbL, hqL, hrL, hgOutL⟩ hgl100 hgOutV ?_
          unfold bnGcdScrMem; rw [hRqr] at hmOut; exact sep_cast hmOut (by ac_rfl)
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
      bnScrMem (workPtr + 792#64) p1 p2 t1 t2 ga1 gb1 q1 r1 g1 ⋆
      array64 dstSlot hdr ⋆ array64 (dstSlot + 24#64) num0 ⋆
      array64 (dstSlot + 408#64) den0 ⋆ R) m1)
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
  obtain ⟨scrBase, hscrBase⟩ : ∃ x : BitVec 64, x = workPtr + 792#64 := ⟨_, rfl⟩
  dsimp only
  rw [← hscrBase] at hm1 ⊢
  let gVal := Nat.gcd nVal dVal
  let gl := limbLenNat gVal
  have hgPos : 0 < gVal := Nat.gcd_pos_of_pos_left _ hnPos
  have hglPos : 0 < gl := (limbLenNat_pos_iff gVal).mpr hgPos
  have hgl_to : (BitVec.ofNat 64 gl).toNat = gl := bv64_toNat_ofNat_le100 hgl100
  have hgLast : g1[gl - 1]! ≠ 0#64 :=
    limb_last_nonzero_of_limbLenNat (le_len_of_le100 hgl100 hg1L) hglPos (by rw [hgVal])
  obtain ⟨Rgabq, hRgabq⟩ : ∃ P : Mem 64 → Prop,
      P = (array64 (scrBase + 3200#64) ga1 ⋆ array64 (scrBase + 4000#64) gb1 ⋆
        array64 (scrBase + 4800#64) q1) := ⟨_, rfl⟩
  obtain ⟨Rfixed, hRfixed⟩ : ∃ P : Mem 64 → Prop,
      P = (array64 workPtr lhsSave ⋆ Rgabq ⋆ R) := ⟨_, rfl⟩
  obtain ⟨Rdst0, hRdst0⟩ : ∃ P : Mem 64 → Prop,
      P = (array64 dstSlot hdr ⋆ array64 (dstSlot + 24#64) num0 ⋆
        array64 (dstSlot + 408#64) den0) := ⟨_, rfl⟩
  have hm1B : (array64 (scrBase + 2400#64) t2 ⋆ array64 (scrBase + 6400#64) g1 ⋆
      array64 scrBase p1 ⋆ array64 (scrBase + 5600#64) r1 ⋆
      array64 (scrBase + 800#64) p2 ⋆ array64 (scrBase + 1600#64) t1 ⋆ Rdst0 ⋆ Rfixed) m1 := by
    rw [bnScrMem_eq_div] at hm1
    have h1 : (array64 workPtr lhsSave ⋆
        (array64 scrBase p1 ⋆ array64 (scrBase + 800#64) p2 ⋆
          array64 (scrBase + 1600#64) t1 ⋆ array64 (scrBase + 2400#64) t2 ⋆
          array64 (scrBase + 5600#64) r1 ⋆ array64 (scrBase + 6400#64) g1 ⋆ Rgabq) ⋆
        Rdst0 ⋆ R) m1 := by
      rw [hRdst0, hRgabq]; exact sep_cast hm1 (by ac_rfl)
    rw [hRfixed]; exact sep_cast h1 (by ac_rfl)
  apply frat_bn_divmod_call_wp hDivMod t2 g1 p1 r1
    (R := array64 (scrBase + 800#64) p2 ⋆ array64 (scrBase + 1600#64) t1 ⋆ Rdst0 ⋆ Rfixed)
    (by dsimp only [Arg.val]; rw [htln_to]; exact htlnPos)
    (by dsimp only [Arg.val]; rw [hgl_to]; exact hglPos)
    (by dsimp only [Arg.val]; rw [htln_to]; exact le_len_of_le100 htln100 ht2L)
    (by dsimp only [Arg.val]; rw [hgl_to]; exact le_len_of_le100 hgl100 hg1L)
    (by dsimp only [Arg.val]; rw [htln_to]; exact le_len_of_le100 htln100 hp1L)
    (by dsimp only [Arg.val]; rw [hgl_to]; exact le_len_of_le100 hgl100 hr1L)
    (by dsimp only [Arg.val]; rw [hgl_to]; exact hgLast)
    (by dsimp only [Arg.val]; exact sep_cast hm1B (by ac_rfl))
  intro p1' r1' m2 hp1'L hr1'L hqN _ hm2
  dsimp only [Arg.val] at hqN hm2
  rw [htln_to, hgl_to, hn_take, hgVal] at hqN
  have hp1'L' : p1'.length = 100 := hp1'L.trans hp1L
  have hr1'L' : r1'.length = 100 := hr1'L.trans hr1L
  apply frat_bn_trim_call_wp hTrim p1'
    (R := array64 (scrBase + 2400#64) t2 ⋆ array64 (scrBase + 6400#64) g1 ⋆
      array64 (scrBase + 5600#64) r1' ⋆ array64 (scrBase + 800#64) p2 ⋆
      array64 (scrBase + 1600#64) t1 ⋆ Rdst0 ⋆ Rfixed)
    (by dsimp only [Arg.val]; rw [htln_to]; exact le_len_of_le100 htln100 hp1'L')
    (by dsimp only [Arg.val]; exact sep_cast hm2 (by ac_rfl))
  apply frat_bn_divmod_call_wp hDivMod t1 g1 p2 r1'
    (R := array64 scrBase p1' ⋆ array64 (scrBase + 2400#64) t2 ⋆ Rdst0 ⋆ Rfixed)
    (by dsimp only [Arg.val]; rw [htld_to]; exact htldPos)
    (by dsimp only [Arg.val]; rw [hgl_to]; exact hglPos)
    (by dsimp only [Arg.val]; rw [htld_to]; exact le_len_of_le100 htld100 ht1L)
    (by dsimp only [Arg.val]; rw [hgl_to]; exact le_len_of_le100 hgl100 hg1L)
    (by dsimp only [Arg.val]; rw [htld_to]; exact le_len_of_le100 htld100 hp2L)
    (by dsimp only [Arg.val]; rw [hgl_to]; exact le_len_of_le100 hgl100 hr1'L')
    (by dsimp only [Arg.val]; rw [hgl_to]; exact hgLast)
    (by dsimp only [Arg.val]; exact sep_cast hm2 (by ac_rfl))
  intro p2' r2' m3 hp2'L hr2'L hqD _ hm3
  dsimp only [Arg.val] at hqD hm3
  rw [htld_to, hgl_to, hd_take, hgVal] at hqD
  have hp2'L' : p2'.length = 100 := hp2'L.trans hp2L
  have hr2'L' : r2'.length = 100 := hr2'L.trans hr1'L'
  apply frat_bn_trim_call_wp hTrim p2'
    (R := array64 (scrBase + 1600#64) t1 ⋆ array64 (scrBase + 6400#64) g1 ⋆
      array64 (scrBase + 5600#64) r2' ⋆ array64 scrBase p1' ⋆
      array64 (scrBase + 2400#64) t2 ⋆ Rdst0 ⋆ Rfixed)
    (by dsimp only [Arg.val]; rw [htld_to]; exact le_len_of_le100 htld100 hp2'L')
    (by dsimp only [Arg.val]; exact sep_cast hm3 (by ac_rfl))
  let trn := trimLenLoop p1' (BitVec.ofNat 64 tln).toNat
  let trd := trimLenLoop p2' (BitVec.ofNat 64 tld).toNat
  have htrn_eq : trn = limbLenNat (nVal / gVal) := by
    dsimp only [trn]; rw [htln_to, ← hqN]
    exact (limbLenNat_trimLenLoop (xs := p1') (n := tln) (le_len_of_le100 htln100 hp1'L')).symm
  have htrd_eq : trd = limbLenNat (dVal / gVal) := by
    dsimp only [trd]; rw [htld_to, ← hqD]
    exact (limbLenNat_trimLenLoop (xs := p2') (n := tld) (le_len_of_le100 htld100 hp2'L')).symm
  have htrn100 : trn ≤ 100 := Nat.le_trans (trimLenLoop_le p1' _) (htln_to.symm ▸ htln100)
  have htrd100 : trd ≤ 100 := Nat.le_trans (trimLenLoop_le p2' _) (htld_to.symm ▸ htld100)
  have htrn_to : (BitVec.ofNat 64 trn).toNat = trn := bv64_toNat_ofNat_le100 htrn100
  have htrd_to : (BitVec.ofNat 64 trd).toNat = trd := bv64_toNat_ofNat_le100 htrd100
  have hqn_take : limbsVal (p1'.take trn) = nVal / gVal := by
    dsimp only [trn]
    rw [limbsVal_trimLenLoop p1' _ (htln_to.symm ▸ le_len_of_le100 htln100 hp1'L'), htln_to, hqN]
  have hqd_take : limbsVal (p2'.take trd) = dVal / gVal := by
    dsimp only [trd]
    rw [limbsVal_trimLenLoop p2' _ (htld_to.symm ▸ le_len_of_le100 htld100 hp2'L'), htld_to, hqD]
  have hnDivPos : 0 < nVal / gVal :=
    Nat.div_pos (Nat.le_of_dvd hnPos (Nat.gcd_dvd_left nVal dVal)) hgPos
  have hdDivPos : 0 < dVal / gVal :=
    Nat.div_pos (Nat.le_of_dvd hdPos (Nat.gcd_dvd_right nVal dVal)) hgPos
  have htrnPos : 0 < trn := htrn_eq ▸ (limbLenNat_pos_iff _).mpr hnDivPos
  have hwf' : BnScrWf p1' p2' t1 t2 ga1 gb1 q1 r2' g1 :=
    ⟨hp1'L', hp2'L', ht1L, ht2L, hga1L, hgb1L, hq1L, hr2'L', hg1L⟩
  obtain ⟨RscrKeep, hRscrKeep⟩ : ∃ P : Mem 64 → Prop,
      P = (array64 (scrBase + 1600#64) t1 ⋆ array64 (scrBase + 2400#64) t2 ⋆
        array64 (scrBase + 5600#64) r2' ⋆ array64 (scrBase + 6400#64) g1 ⋆ Rfixed) := ⟨_, rfl⟩
  have hm3B : (array64 scrBase p1' ⋆ array64 (scrBase + 800#64) p2' ⋆ Rdst0 ⋆ RscrKeep) m3 := by
    rw [hRscrKeep]; exact sep_cast hm3 (by ac_rfl)
  have hBad : Q (0#64, ()) m3 := by
    have hj := bnSlot_join3 dstSlot hdr num0 den0 hhdrL hnumL hdenL
    refine hQ 0#64 (hdr ++ num0 ++ den0) m3 hj.1 (Or.inl rfl) (by simp) ?_
    refine bnScrMem_to_any_slot hwf' hhdrL hnumL hdenL ?_
    rw [bnScrMem_eq_div]
    have h1 : (array64 workPtr lhsSave ⋆
        (array64 scrBase p1' ⋆ array64 (scrBase + 800#64) p2' ⋆
          array64 (scrBase + 1600#64) t1 ⋆ array64 (scrBase + 2400#64) t2 ⋆
          array64 (scrBase + 5600#64) r2' ⋆ array64 (scrBase + 6400#64) g1 ⋆ Rgabq) ⋆
        Rdst0 ⋆ R) m3 := by
      rw [hRscrKeep, hRfixed] at hm3B; exact sep_cast hm3B (by ac_rfl)
    rw [hRdst0, hRgabq] at h1; rw [← hscrBase]; exact sep_cast h1 (by ac_rfl)
  refine wp_step_cmp_i64 .ugt ?_; rw [wp_jnz]; constructor
  · intro _; rw [wp_ret]; exact hBad
  · intro hrn48B
    dsimp only [Arg.val, CmpOp.evalBits, BitVec.ult] at hrn48B
    have htrn48 : trn ≤ 48 := by
      have h := of_decide_eq_false hrn48B
      rw [show trimLenLoop p1' (BitVec.ofNat 64 tln).toNat = trn from rfl, htrn_to] at h
      exact Nat.le_of_not_lt h
    refine wp_step_cmp_i64 .ugt ?_; rw [wp_jnz]; constructor
    · intro _; rw [wp_ret]; exact hBad
    · intro hrd48B
      dsimp only [Arg.val, CmpOp.evalBits, BitVec.ult] at hrd48B
      have htrd48 : trd ≤ 48 := by
        have h := of_decide_eq_false hrd48B
        rw [show trimLenLoop p2' (BitVec.ofNat 64 tld).toNat = trd from rfl, htrd_to] at h
        exact Nat.le_of_not_lt h
      refine wp_step_cmp_i64 .eq ?_; rw [wp_jnz]; constructor
      · intro _; rw [wp_ret]; exact hBad
      · intro hrd0B
        dsimp only [Arg.val, CmpOp.evalBits] at hrd0B
        have htrdPos : 1 ≤ trd := pos_of_bv64_ne_zero (of_decide_eq_false hrd0B)
        refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
        intro ⟨Jsign, ⟨⟩⟩ ⟨hJsign, _⟩
        dsimp only
        have hAfterSign : ∀ sv : BitVec 64, sv = rs → Jsign (sv, ()) m3 := by
          intro sv hsvEq; subst sv
          apply hJsign (rs, ()) m3
          have hm3Hdr : (array64 dstSlot hdr ⋆
              (array64 (dstSlot + 24#64) num0 ⋆ array64 (dstSlot + 408#64) den0 ⋆
                array64 scrBase p1' ⋆ array64 (scrBase + 800#64) p2' ⋆ RscrKeep)) m3 := by
            rw [hRdst0] at hm3B; exact sep_cast hm3B (by ac_rfl)
          refine wp_store_hdr3_after0 hhdrL hm3Hdr ?_
          intro m6 hm6
          dsimp only [Arg.val] at hm6 ⊢
          change (array64 dstSlot [rs, BitVec.ofNat 64 trn, BitVec.ofNat 64 trd] ⋆ _) m6 at hm6
          intro ⟨JcpN, ⟨⟩⟩ ⟨hJcpN, _⟩
          dsimp only
          refine wp_step_cmp_i64 .ugt ?_; rw [wp_jnz]; constructor
          · intro _
            refine wp_step_add_i64 ?_
            apply frat_bn_copy_call_wp hCopy num0 p1'
              (R := array64 dstSlot [rs, BitVec.ofNat 64 trn, BitVec.ofNat 64 trd] ⋆
                array64 (dstSlot + 408#64) den0 ⋆ array64 (scrBase + 800#64) p2' ⋆ RscrKeep)
              (by dsimp only [Arg.val]
                  rw [show trimLenLoop p1' (BitVec.ofNat 64 tln).toNat = trn from rfl, htrn_to]
                  exact le_len_of_le48 htrn48 hnumL)
              (by dsimp only [Arg.val]
                  rw [show trimLenLoop p1' (BitVec.ofNat 64 tln).toNat = trn from rfl, htrn_to]
                  exact le_len_of_le100 htrn100 hp1'L')
              (by dsimp only [Arg.val]
                  change (array64 (dstSlot + 24#64) num0 ⋆ array64 scrBase p1' ⋆ _) m6
                  exact sep_cast hm6 (by ac_rfl))
            intro m7 hm7
            rw [wp_jump]
            apply hJcpN () m7
            dsimp only [Arg.val] at hm7
            change (array64 (dstSlot + 24#64) _ ⋆ array64 scrBase p1' ⋆ _) m7 at hm7
            rw [show trimLenLoop p1' (BitVec.ofNat 64 tln).toNat = trn from rfl, htrn_to] at hm7
            obtain ⟨num1, hnum1Def⟩ : ∃ l, l = p1'.take trn ++ num0.drop trn := ⟨_, rfl⟩
            rw [← hnum1Def] at hm7
            have hnum1L : num1.length = 48 := by
              rw [hnum1Def, list_take_drop_len (le_len_of_le100 htrn100 hp1'L')
                (le_len_of_le48 htrn48 hnumL), hnumL]
            refine wp_step_add_i64 ?_
            apply frat_bn_copy_call_wp hCopy den0 p2'
              (R := array64 dstSlot [rs, BitVec.ofNat 64 trn, BitVec.ofNat 64 trd] ⋆
                array64 (dstSlot + 24#64) num1 ⋆ array64 scrBase p1' ⋆ RscrKeep)
              (by dsimp only [Arg.val]
                  rw [show trimLenLoop p2' (BitVec.ofNat 64 tld).toNat = trd from rfl, htrd_to]
                  exact le_len_of_le48 htrd48 hdenL)
              (by dsimp only [Arg.val]
                  rw [show trimLenLoop p2' (BitVec.ofNat 64 tld).toNat = trd from rfl, htrd_to]
                  exact le_len_of_le100 htrd100 hp2'L')
              (by dsimp only [Arg.val]
                  change (array64 (dstSlot + 408#64) den0 ⋆ array64 (scrBase + 800#64) p2' ⋆ _) m7
                  exact sep_cast hm7 (by ac_rfl))
            intro m8 hm8
            rw [wp_ret]
            dsimp only [Arg.val] at hm8
            change (array64 (dstSlot + 408#64) _ ⋆ array64 (scrBase + 800#64) p2' ⋆ _) m8 at hm8
            rw [show trimLenLoop p2' (BitVec.ofNat 64 tld).toNat = trd from rfl, htrd_to] at hm8
            obtain ⟨den1, hden1Def⟩ : ∃ l, l = p2'.take trd ++ den0.drop trd := ⟨_, rfl⟩
            rw [← hden1Def] at hm8
            have hden1L : den1.length = 48 := by
              rw [hden1Def, list_take_drop_len (le_len_of_le100 htrd100 hp2'L')
                (le_len_of_le48 htrd48 hdenL), hdenL]
            have hj := bnSlot_join3 dstSlot
              [rs, BitVec.ofNat 64 trn, BitVec.ofNat 64 trd] num1 den1 rfl hnum1L hden1L
            refine hQ 1#64 _ m8 hj.1 (Or.inr rfl) (fun _ => ⟨hdPos, ?_⟩) ?_
            · have hnum1_tk : limbsVal (num1.take trn) = nVal / gVal := by
                rw [hnum1Def, list_take_drop_take (le_len_of_le100 htrn100 hp1'L'), hqn_take]
              have hden1_tk : limbsVal (den1.take trd) = dVal / gVal := by
                rw [hden1Def, list_take_drop_take (le_len_of_le100 htrd100 hp2'L'), hqd_take]
              refine bnSlotInv_of_parts hnum1L hden1L
                (htrn_to.symm ▸ htrn48) (htrd_to.symm ▸ htrdPos) (htrd_to.symm ▸ htrd48)
                (by rw [htrn_to, hnum1_tk, htrn_eq]) (by rw [htrd_to, hden1_tk, htrd_eq])
                (by rw [htrn_to, hnum1_tk]; exact hrs.elim Or.inl (fun h => Or.inr ⟨h, hnDivPos⟩))
                (by rw [htrd_to, hden1_tk]; exact hdDivPos)
                (by
                  rw [htrn_to, htrd_to, hnum1_tk, hden1_tk]
                  exact (ratOfSigned_div_gcd (rs == 1#64) hdPos hgPos
                    (Nat.gcd_dvd_left nVal dVal) (Nat.gcd_dvd_right nVal dVal)).symm)
            · refine bnScrMem_to_any_slot hwf' rfl hnum1L hden1L ?_
              rw [bnScrMem_eq_div]
              have h1 : (array64 workPtr lhsSave ⋆
                  (array64 scrBase p1' ⋆ array64 (scrBase + 800#64) p2' ⋆
                    array64 (scrBase + 1600#64) t1 ⋆ array64 (scrBase + 2400#64) t2 ⋆
                    array64 (scrBase + 5600#64) r2' ⋆ array64 (scrBase + 6400#64) g1 ⋆ Rgabq) ⋆
                  (array64 dstSlot [rs, BitVec.ofNat 64 trn, BitVec.ofNat 64 trd] ⋆
                    array64 (dstSlot + 24#64) num1 ⋆ array64 (dstSlot + 408#64) den1) ⋆ R) m8 := by
                rw [hRscrKeep, hRfixed] at hm8; exact sep_cast hm8 (by ac_rfl)
              rw [hRgabq] at h1; rw [← hscrBase]; exact sep_cast h1 (by ac_rfl)
          · intro hrnLe0B
            exfalso
            dsimp only [Arg.val, CmpOp.evalBits, BitVec.ult] at hrnLe0B
            have h := of_decide_eq_false hrnLe0B
            rw [show trimLenLoop p1' (BitVec.ofNat 64 tln).toNat = trn from rfl, htrn_to] at h
            exact h htrnPos
        refine wp_step_cmp_i64 .eq ?_; rw [wp_jnz]; constructor
        · intro hrn0B
          exfalso
          dsimp only [Arg.val, CmpOp.evalBits] at hrn0B
          exact Nat.ne_of_gt htrnPos
            (eq_zero_of_bv64_eq_zero htrn100 (of_decide_eq_true hrn0B))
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
  obtain ⟨scrBase, hscrBase⟩ : ∃ x : BitVec 64, x = workPtr + 792#64 := ⟨_, rfl⟩
  have hscr99 : (8 : BitVec 64) * 99 = 792#64 := by decide
  have hscr200 : (8 : BitVec 64) * 200 = 1600#64 := by decide
  have hscr300 : (8 : BitVec 64) * 300 = 2400#64 := by decide
  have hscr800 : (8 : BitVec 64) * 800 = 6400#64 := by decide
  obtain ⟨hdr, num0, den0, _, _, _, hhdrL, hnumL, hdenL, _, _, _, _, _, hdstSplit⟩ :=
    bnSlot_split3 dstSlot dstXs hdstL
  obtain ⟨Rdst0, hRdst0⟩ : ∃ P : Mem 64 → Prop,
      P = (array64 dstSlot hdr ⋆ array64 (dstSlot + 24#64) num0 ⋆
        array64 (dstSlot + 408#64) den0) := ⟨_, rfl⟩
  obtain ⟨Rp12, hRp12⟩ : ∃ P : Mem 64 → Prop,
      P = (array64 workPtr lhsSave ⋆ array64 scrBase p1 ⋆
        array64 (scrBase + 800#64) p2 ⋆ R) := ⟨_, rfl⟩
  have hmS : (array64 (scrBase + 2400#64) t2 ⋆ array64 (scrBase + 1600#64) t1 ⋆
      bnGcdScrMem scrBase ga gb q r g ⋆ Rdst0 ⋆ Rp12) m := by
    have h0 : (array64 workPtr lhsSave ⋆
        (array64 scrBase p1 ⋆ array64 (scrBase + 800#64) p2 ⋆
          array64 (scrBase + 1600#64) t1 ⋆ array64 (scrBase + 2400#64) t2 ⋆
          bnGcdScrMem scrBase ga gb q r g) ⋆ Rdst0 ⋆ R) m := by
      rw [bnScrMem_eq_parts, hdstSplit] at hm
      rw [hRdst0, hscrBase]; exact hm
    rw [hRp12]; exact sep_cast h0 (by ac_rfl)
  dsimp only [Func.wp, frat_bn_reduce_and_store, frat_bn_reduce_and_store_body]
  t_wp_unfold
  apply frat_bn_trim_call_wp hTrim t2
    (R := array64 (scrBase + 1600#64) t1 ⋆ bnGcdScrMem scrBase ga gb q r g ⋆ Rdst0 ⋆ Rp12)
    (by dsimp only [Arg.val]; exact le_len_of_le100 hln100 ht2L)
    (by dsimp only [Arg.val]; rw [hscr99, ← hscrBase, hscr300]; exact sep_cast hmS (by ac_rfl))
  apply frat_bn_trim_call_wp hTrim t1
    (R := array64 (scrBase + 2400#64) t2 ⋆ bnGcdScrMem scrBase ga gb q r g ⋆ Rdst0 ⋆ Rp12)
    (by dsimp only [Arg.val]; exact le_len_of_le100 hld100 ht1L)
    (by dsimp only [Arg.val]; rw [hscr99, ← hscrBase, hscr200]; exact sep_cast hmS (by ac_rfl))
  let tln := trimLenLoop t2 ln0.toNat
  let tld := trimLenLoop t1 ld0.toNat
  have htln_eq : tln = limbLenNat nVal :=
    (limbLenNat_trimLenLoop (xs := t2) (n := ln0.toNat) (le_len_of_le100 hln100 ht2L)).symm
  have htld_eq : tld = limbLenNat dVal :=
    (limbLenNat_trimLenLoop (xs := t1) (n := ld0.toNat) (le_len_of_le100 hld100 ht1L)).symm
  have htln100 : tln ≤ 100 := Nat.le_trans (trimLenLoop_le t2 ln0.toNat) hln100
  have htld100 : tld ≤ 100 := Nat.le_trans (trimLenLoop_le t1 ld0.toNat) hld100
  have htln_to : (BitVec.ofNat 64 tln).toNat = tln := bv64_toNat_ofNat_le100 htln100
  have htld_to : (BitVec.ofNat 64 tld).toNat = tld := bv64_toNat_ofNat_le100 htld100
  have hn_take : limbsVal (t2.take tln) = nVal :=
    limbsVal_trimLenLoop t2 ln0.toNat (le_len_of_le100 hln100 ht2L)
  have hd_take : limbsVal (t1.take tld) = dVal :=
    limbsVal_trimLenLoop t1 ld0.toNat (le_len_of_le100 hld100 ht1L)
  have hwf0 : BnScrWf p1 p2 t1 t2 ga gb q r g :=
    ⟨hp1L, hp2L, ht1L, ht2L, hgaL, hgbL, hqL, hrL, hgL⟩
  refine wp_step_cmp_i64 .eq ?_
  rw [wp_jnz]
  constructor
  · intro _; rw [wp_ret]
    refine hQ 0#64 dstXs m hdstL (Or.inl rfl) (by simp) ?_
    have hm1 : (bnScrMem (workPtr + 792#64) p1 p2 t1 t2 ga gb q r g ⋆
        (array64 workPtr lhsSave ⋆ array64 dstSlot dstXs ⋆ R)) m := sep_cast hm (by ac_rfl)
    have hmAny : (bnScrAny (workPtr + 792#64) ⋆
        (array64 workPtr lhsSave ⋆ array64 dstSlot dstXs ⋆ R)) m :=
      sep_mono (fun _ => bnScrMem_intro_any hwf0) hm1
    exact sep_cast hmAny (by ac_rfl)
  · intro htldNzB
    dsimp only [Arg.val, CmpOp.evalBits] at htldNzB
    have htldPos : 0 < tld := pos_of_bv64_ne_zero (of_decide_eq_false htldNzB)
    have hdPos : 0 < dVal := (limbLenNat_pos_iff dVal).mp (htld_eq ▸ htldPos)
    refine wp_step_cmp_i64 .eq ?_
    rw [wp_jnz]
    constructor
    · intro htln0B
      dsimp only [Arg.val, CmpOp.evalBits] at htln0B
      have htln0 : tln = 0 := eq_zero_of_bv64_eq_zero htln100 (of_decide_eq_true htln0B)
      have hnVal0 : nVal = 0 := (limbLenNat_zero_iff nVal).mp (htln_eq ▸ htln0)
      obtain ⟨Rscr0, hRscr0⟩ : ∃ P : Mem 64 → Prop,
          P = (array64 workPtr lhsSave ⋆ bnScrMem scrBase p1 p2 t1 t2 ga gb q r g ⋆ R) := ⟨_, rfl⟩
      have hmHdr : (array64 dstSlot hdr ⋆
          (array64 (dstSlot + 24#64) num0 ⋆ array64 (dstSlot + 408#64) den0 ⋆ Rscr0)) m := by
        rw [hdstSplit] at hm; rw [hRscr0, hscrBase]; exact sep_cast hm (by ac_rfl)
      refine wp_store_hdr3 hhdrL hmHdr ?_
      intro m3 hm3
      have hmDen : (array64 (dstSlot + 408#64) den0 ⋆
          (array64 dstSlot [0#64, 0#64, 1#64] ⋆ array64 (dstSlot + 24#64) num0 ⋆ Rscr0)) m3 :=
        sep_cast hm3 (by dsimp only [Arg.val] at hm3; ac_rfl)
      refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
      refine wp_store_array64 (i := 0)
        (by dsimp only [Arg.val]; rw [BitVec.add_zero]; congr 1)
        (lt_len_of_eq48 hdenL) hmDen ?_
      intro m4 hm4
      rw [wp_ret]
      dsimp only [Arg.val] at hm4
      let den1 := den0.set 0 1#64
      have hden1L : den1.length = 48 := by rw [List.length_set, hdenL]
      have hj := bnSlot_join3 dstSlot [0#64, 0#64, 1#64] num0 den1 rfl hnumL hden1L
      refine hQ 1#64 ([0#64, 0#64, 1#64] ++ num0 ++ den1) m4 hj.1 (Or.inr rfl)
        (fun _ => ⟨hdPos, ?_⟩) ?_
      · change BnSlotInv _ (ratOfSigned (rs == 1#64) nVal dVal)
        rw [hnVal0, ratOfSigned_zero_num]
        exact bnSlotInv_zero hnumL hden1L (by
          dsimp only [den1]
          rw [getElem!_pos _ 0 (by rw [List.length_set, hdenL]; decide),
            List.getElem_set, ite_eq_left rfl])
      · refine bnScrMem_to_any_slot hwf0 rfl hnumL hden1L ?_
        rw [hRscr0, hscrBase] at hm4; exact sep_cast hm4 (by ac_rfl)
    · intro htlnNzB
      dsimp only [Arg.val, CmpOp.evalBits] at htlnNzB
      have htlnPos : 0 < tln := pos_of_bv64_ne_zero (of_decide_eq_false htlnNzB)
      have hnPos : 0 < nVal := (limbLenNat_pos_iff nVal).mp (htln_eq ▸ htlnPos)
      apply frat_bn_gcd_call_wp hGcd t2 t1 ga gb q r g (R := Rdst0 ⋆ Rp12)
        (by dsimp only [Arg.val]; rw [show trimLenLoop t2 ln0.toNat = tln from rfl, htln_to]
            exact le_len_of_le100 htln100 ht2L)
        (by dsimp only [Arg.val]; rw [show trimLenLoop t1 ld0.toNat = tld from rfl, htld_to]
            exact le_len_of_le100 htld100 ht1L)
        (by dsimp only [Arg.val]; rw [show trimLenLoop t2 ln0.toNat = tln from rfl, htln_to]
            exact htln100)
        (by dsimp only [Arg.val]; rw [show trimLenLoop t1 ld0.toNat = tld from rfl, htld_to]
            exact htld100)
        hgaL hgbL hqL hrL hgL
        (by dsimp only [Arg.val]; rw [hscr99, ← hscrBase, hscr300, hscr200]
            exact sep_cast hmS (by ac_rfl))
      intro ga1 gb1 q1 r1 g1 m1 hgwL hgl100 hgVal hm1
      dsimp only [Arg.val] at hgl100 hgVal hm1 ⊢
      rw [hscr99, ← hscrBase, hscr300, hscr200] at hm1
      rw [show trimLenLoop t2 ln0.toNat = tln from rfl,
        show trimLenLoop t1 ld0.toNat = tld from rfl,
        htln_to, htld_to, hn_take, hd_take] at hgl100 hgVal ⊢
      rcases hgwL with ⟨hga1L, hgb1L, hq1L, hr1L, hg1L⟩
      have hwf1 : BnScrWf p1 p2 t1 t2 ga1 gb1 q1 r1 g1 :=
        ⟨hp1L, hp2L, ht1L, ht2L, hga1L, hgb1L, hq1L, hr1L, hg1L⟩
      have hm1Full : (array64 workPtr lhsSave ⋆
          bnScrMem (workPtr + 792#64) p1 p2 t1 t2 ga1 gb1 q1 r1 g1 ⋆
          array64 dstSlot hdr ⋆ array64 (dstSlot + 24#64) num0 ⋆
          array64 (dstSlot + 408#64) den0 ⋆ R) m1 := by
        rw [bnScrMem_eq_parts]
        have h1 : (array64 workPtr lhsSave ⋆
            (array64 scrBase p1 ⋆ array64 (scrBase + 800#64) p2 ⋆
              array64 (scrBase + 1600#64) t1 ⋆ array64 (scrBase + 2400#64) t2 ⋆
              bnGcdScrMem scrBase ga1 gb1 q1 r1 g1) ⋆ Rdst0 ⋆ R) m1 := by
          rw [hRp12] at hm1; exact sep_cast hm1 (by ac_rfl)
        rw [hRdst0] at h1; rw [← hscrBase]; exact sep_cast h1 (by ac_rfl)
      intro ⟨Jdiv, ⟨⟩⟩ ⟨hJdiv, _⟩
      dsimp only
      have hDivBranch : Jdiv () m1 :=
        hJdiv () m1 (frat_bn_reduce_div_wp hTrim hCopy hDivMod hrs
          hp1L hp2L ht1L ht2L hga1L hgb1L hq1L hr1L hg1L hhdrL hnumL hdenL
          hnPos hdPos htlnPos htldPos htln100 htld100 htln_to htld_to hn_take hd_take
          hgl100 hgVal hm1Full hQ (by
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
            (array64 (scrBase + 2400#64) t2 ⋆ array64 (scrBase + 1600#64) t1 ⋆
              array64 (scrBase + 3200#64) ga1 ⋆ array64 (scrBase + 4000#64) gb1 ⋆
              array64 (scrBase + 4800#64) q1 ⋆ array64 (scrBase + 5600#64) r1 ⋆
              Rdst0 ⋆ Rp12)) m1 := by
          unfold bnGcdScrMem at hm1; exact sep_cast hm1 (by ac_rfl)
        rw [hscr99, ← hscrBase, hscr800]
        refine wp_load_imm (lt_len_of_eq100 hg1L) hm1G rfl ?_
        refine wp_step_cmp_i64 .eq ?_; rw [wp_jnz]; constructor
        · intro _
          have hBad1 : Q (0#64, ()) m1 := by
            have hj := bnSlot_join3 dstSlot hdr num0 den0 hhdrL hnumL hdenL
            refine hQ 0#64 (hdr ++ num0 ++ den0) m1 hj.1 (Or.inl rfl) (by simp)
              (bnScrMem_to_any_slot hwf1 hhdrL hnumL hdenL hm1Full)
          refine wp_step_cmp_i64 .ugt ?_; rw [wp_jnz]; constructor
          · intro _; rw [wp_ret]; exact hBad1
          · intro hln48B
            dsimp only [Arg.val, CmpOp.evalBits, BitVec.ult] at hln48B
            have htln48 : tln ≤ 48 := by
              have h := of_decide_eq_false hln48B
              rw [htln_to] at h; exact Nat.le_of_not_lt h
            refine wp_step_cmp_i64 .ugt ?_; rw [wp_jnz]; constructor
            · intro _; rw [wp_ret]; exact hBad1
            · intro hld48B
              dsimp only [Arg.val, CmpOp.evalBits, BitVec.ult] at hld48B
              have htld48 : tld ≤ 48 := by
                have h := of_decide_eq_false hld48B
                rw [htld_to] at h; exact Nat.le_of_not_lt h
              obtain ⟨Rg1Rest, hRg1Rest⟩ : ∃ P : Mem 64 → Prop,
                  P = (bnGcdScrMem scrBase ga1 gb1 q1 r1 g1 ⋆ Rp12) := ⟨_, rfl⟩
              have hm1Hdr : (array64 dstSlot hdr ⋆
                  (array64 (dstSlot + 24#64) num0 ⋆ array64 (dstSlot + 408#64) den0 ⋆
                    array64 (scrBase + 2400#64) t2 ⋆ array64 (scrBase + 1600#64) t1 ⋆
                    Rg1Rest)) m1 := by
                rw [hRdst0] at hm1; rw [hRg1Rest]; exact sep_cast hm1 (by ac_rfl)
              refine wp_store_hdr3 hhdrL hm1Hdr ?_
              intro m4 hm4
              dsimp only [Arg.val] at hm4
              refine wp_step_add_i64 ?_
              apply frat_bn_copy_call_wp hCopy num0 t2
                (R := array64 dstSlot [rs, BitVec.ofNat 64 tln, BitVec.ofNat 64 tld] ⋆
                  array64 (dstSlot + 408#64) den0 ⋆ array64 (scrBase + 1600#64) t1 ⋆ Rg1Rest)
                (by dsimp only [Arg.val]; rw [htln_to]; exact le_len_of_le48 htln48 hnumL)
                (by dsimp only [Arg.val]; rw [htln_to]; exact le_len_of_le100 htln100 ht2L)
                (by
                  dsimp only [Arg.val]
                  rw [hscr300]
                  change (array64 (dstSlot + 24#64) num0 ⋆ array64 (scrBase + 2400#64) t2 ⋆ _) m4
                  exact sep_cast hm4 (by ac_rfl))
              intro m5 hm5
              dsimp only [Arg.val] at hm5
              rw [hscr300, htln_to] at hm5
              change (array64 (dstSlot + 24#64) _ ⋆ array64 (scrBase + 2400#64) t2 ⋆ _) m5 at hm5
              obtain ⟨num1, hnum1Def⟩ : ∃ l, l = t2.take tln ++ num0.drop tln := ⟨_, rfl⟩
              rw [← hnum1Def] at hm5
              have hnum1L : num1.length = 48 := by
                rw [hnum1Def, list_take_drop_len (le_len_of_le100 htln100 ht2L)
                  (le_len_of_le48 htln48 hnumL), hnumL]
              refine wp_step_add_i64 ?_
              apply frat_bn_copy_call_wp hCopy den0 t1
                (R := array64 dstSlot [rs, BitVec.ofNat 64 tln, BitVec.ofNat 64 tld] ⋆
                  array64 (dstSlot + 24#64) num1 ⋆ array64 (scrBase + 2400#64) t2 ⋆ Rg1Rest)
                (by dsimp only [Arg.val]; rw [htld_to]; exact le_len_of_le48 htld48 hdenL)
                (by dsimp only [Arg.val]; rw [htld_to]; exact le_len_of_le100 htld100 ht1L)
                (by
                  dsimp only [Arg.val]
                  rw [hscr200]
                  change (array64 (dstSlot + 408#64) den0 ⋆ array64 (scrBase + 1600#64) t1 ⋆ _) m5
                  exact sep_cast hm5 (by ac_rfl))
              intro m6 hm6
              rw [wp_ret]
              dsimp only [Arg.val] at hm6
              rw [hscr200, htld_to] at hm6
              change (array64 (dstSlot + 408#64) _ ⋆ array64 (scrBase + 1600#64) t1 ⋆ _) m6 at hm6
              obtain ⟨den1, hden1Def⟩ : ∃ l, l = t1.take tld ++ den0.drop tld := ⟨_, rfl⟩
              rw [← hden1Def] at hm6
              have hden1L : den1.length = 48 := by
                rw [hden1Def, list_take_drop_len (le_len_of_le100 htld100 ht1L)
                  (le_len_of_le48 htld48 hdenL), hdenL]
              have hj := bnSlot_join3 dstSlot
                [rs, BitVec.ofNat 64 tln, BitVec.ofNat 64 tld] num1 den1 rfl hnum1L hden1L
              refine hQ 1#64 _ m6 hj.1 (Or.inr rfl) (fun _ => ⟨hdPos, ?_⟩) ?_
              · have hnum1_tk : limbsVal (num1.take tln) = nVal := by
                  rw [hnum1Def, list_take_drop_take (le_len_of_le100 htln100 ht2L), hn_take]
                have hden1_tk : limbsVal (den1.take tld) = dVal := by
                  rw [hden1Def, list_take_drop_take (le_len_of_le100 htld100 ht1L), hd_take]
                refine bnSlotInv_of_parts hnum1L hden1L
                  (htln_to.symm ▸ htln48) (htld_to.symm ▸ htldPos) (htld_to.symm ▸ htld48)
                  (by rw [htln_to, hnum1_tk, htln_eq]) (by rw [htld_to, hden1_tk, htld_eq])
                  (by rw [htln_to, hnum1_tk]; exact hrs.elim Or.inl (fun h => Or.inr ⟨h, hnPos⟩))
                  (by rw [htld_to, hden1_tk]; exact hdPos)
                  (by rw [htln_to, htld_to, hnum1_tk, hden1_tk])
              · refine bnScrMem_to_any_slot hwf1 rfl hnum1L hden1L ?_
                rw [bnScrMem_eq_parts, ← hscrBase]
                have h1 : (array64 workPtr lhsSave ⋆
                    (array64 scrBase p1 ⋆ array64 (scrBase + 800#64) p2 ⋆
                      array64 (scrBase + 1600#64) t1 ⋆ array64 (scrBase + 2400#64) t2 ⋆
                      bnGcdScrMem scrBase ga1 gb1 q1 r1 g1) ⋆
                    array64 dstSlot [rs, BitVec.ofNat 64 tln, BitVec.ofNat 64 tld] ⋆
                    array64 ((dstSlot : BitVec 64) + 24#64) num1 ⋆
                    array64 ((dstSlot : BitVec 64) + 408#64) den1 ⋆ R) m6 := by
                  rw [hRg1Rest, hRp12] at hm6
                  change (array64 ((dstSlot : BitVec 64) + 408#64) den1 ⋆
                    array64 (scrBase + 1600#64) t1 ⋆
                    (array64 dstSlot [rs, BitVec.ofNat 64 tln, BitVec.ofNat 64 tld] ⋆
                      array64 ((dstSlot : BitVec 64) + 24#64) num1 ⋆
                      array64 (scrBase + 2400#64) t2 ⋆
                      (bnGcdScrMem scrBase ga1 gb1 q1 r1 g1 ⋆
                        (array64 workPtr lhsSave ⋆ array64 scrBase p1 ⋆
                          array64 (scrBase + 800#64) p2 ⋆ R)))) m6 at hm6
                  exact sep_cast hm6 (by ac_rfl)
                exact h1
        · intro _; rw [wp_jump]; exact hDivBranch
      · intro _; rw [wp_jump]; exact hDivBranch

end LeanQbe.T.Examples.GrindCheckers.Field.Proofs
