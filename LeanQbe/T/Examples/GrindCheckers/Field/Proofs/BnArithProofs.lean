/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.Field.Spec
public import LeanQbe.T.Examples.GrindCheckers.Field.Program
import LeanQbe.T.Examples.GrindCheckers.Field.Proofs.Helpers
import LeanQbe.T.Examples.GrindCheckers.Field.Proofs.I64EvalProofs
import LeanQbe.T.Examples.GrindCheckers.Field.Proofs.BnGcdReduceProofs
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.LimbHelpers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNum
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNumMath
import LeanQbe.T.WPLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude

/-!
# WP Soundness Proofs for `frat_bn_add`, `frat_bn_mul`, and `frat_bn_pow`
(`GrindCheckers.Field.Proofs.BnArithProofs`)

Also exports `64`-slot BigNum stack focus/rejoin lemmas (`bnStack_split_slot`, `bnStack_join_slot`,
`bnStack_split_top2`, `bnStack_join_top2`) and `Arg`-generic `*_call_wp` wrappers for `BnEvalProofs`
(`framecalc.check true`, `<= std3`).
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

/-! ## 1. `Arg`-Generic Call Wrappers & Stack Slot Focus/Rejoin Lemmas -/

public theorem frat_bn_add_fn_call_wp {Γ : Env}
    (hCallee : Γ.Has "frat_bn_add" fratBnAddSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost}
    {stkPtr sp workPtr : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs} {m : Mem 64}
    (stkXs lhsSave : List (BitVec 64)) (b a : Rat) (rest : List Rat) {R : Mem 64 → Prop}
    (hsp2 : 2 ≤ sp.val.toNat) (hinv : BnStackInv stkXs sp.val.toNat (b :: a :: rest))
    (hlhs : lhsSave.length = 99)
    (hm : (array64 stkPtr.val stkXs ⋆ array64 workPtr.val lhsSave ⋆
      bnScrAny (workPtr.val + 792#64) ⋆ R) m)
    (hk : ∀ rc stkXs' m',
      stkXs'.length = 6336 →
      (rc = 0#64 ∨ rc = 1#64) →
      (rc = 1#64 → BnStackInv stkXs' (sp.val.toNat - 1) ((a + b) :: rest)) →
      (array64 stkPtr.val stkXs' ⋆ array64 workPtr.val lhsSave ⋆
        bnScrAny (workPtr.val + 792#64) ⋆ R) m' →
      wp Γ Q X (k (rc, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "frat_bn_add"
      (stkPtr, sp, workPtr, ()) k) m :=
  ⟨fun res m' => wp Γ Q X (k res) m', X,
    hCallee _ m _ _ ⟨stkXs, lhsSave, b :: a :: rest, b, a, rest, R,
      hsp2, rfl, hinv, hlhs, hm, hk⟩,
    fun _ _ h => h, fun _ _ _ _ h => h⟩

public theorem frat_bn_mul_fn_call_wp {Γ : Env}
    (hCallee : Γ.Has "frat_bn_mul" fratBnMulSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost}
    {stkPtr sp workPtr : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs} {m : Mem 64}
    (stkXs lhsSave : List (BitVec 64)) (b a : Rat) (rest : List Rat) {R : Mem 64 → Prop}
    (hsp2 : 2 ≤ sp.val.toNat) (hinv : BnStackInv stkXs sp.val.toNat (b :: a :: rest))
    (hlhs : lhsSave.length = 99)
    (hm : (array64 stkPtr.val stkXs ⋆ array64 workPtr.val lhsSave ⋆
      bnScrAny (workPtr.val + 792#64) ⋆ R) m)
    (hk : ∀ rc stkXs' m',
      stkXs'.length = 6336 →
      (rc = 0#64 ∨ rc = 1#64) →
      (rc = 1#64 → BnStackInv stkXs' (sp.val.toNat - 1) ((a * b) :: rest)) →
      (array64 stkPtr.val stkXs' ⋆ array64 workPtr.val lhsSave ⋆
        bnScrAny (workPtr.val + 792#64) ⋆ R) m' →
      wp Γ Q X (k (rc, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "frat_bn_mul"
      (stkPtr, sp, workPtr, ()) k) m :=
  ⟨fun res m' => wp Γ Q X (k res) m', X,
    hCallee _ m _ _ ⟨stkXs, lhsSave, b :: a :: rest, b, a, rest, R,
      hsp2, rfl, hinv, hlhs, hm, hk⟩,
    fun _ _ h => h, fun _ _ _ _ h => h⟩

public theorem frat_bn_pow_fn_call_wp {Γ : Env}
    (hCallee : Γ.Has "frat_bn_pow" fratBnPowSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost}
    {slotPtr exp workPtr : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs} {m : Mem 64}
    (slotXs lhsSave : List (BitVec 64)) (a : Rat) {R : Mem 64 → Prop}
    (hslot : BnSlotInv slotXs a) (hlhs : lhsSave.length = 99)
    (hm : (array64 slotPtr.val slotXs ⋆ array64 workPtr.val lhsSave ⋆
      bnScrAny (workPtr.val + 792#64) ⋆ R) m)
    (hk : ∀ rc slotXs' m',
      slotXs'.length = 99 →
      (rc = 0#64 ∨ rc = 1#64) →
      (rc = 1#64 → BnSlotInv slotXs' (a ^ exp.val.toNat)) →
      (array64 slotPtr.val slotXs' ⋆ array64 workPtr.val lhsSave ⋆
        bnScrAny (workPtr.val + 792#64) ⋆ R) m' →
      wp Γ Q X (k (rc, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "frat_bn_pow"
      (slotPtr, exp, workPtr, ()) k) m :=
  ⟨fun res m' => wp Γ Q X (k res) m', X,
    hCallee _ m _ _ ⟨slotXs, lhsSave, a, R, hslot, hlhs, hm, hk⟩,
    fun _ _ h => h, fun _ _ _ _ h => h⟩

private theorem mul99_add99_le_6336 {idx : Nat} (hidx : idx < 64) : 99 * idx + 99 ≤ 6336 := by
  have h1 : idx + 1 ≤ 64 := hidx
  have h2 := Nat.mul_le_mul_left 99 h1
  rwa [Nat.mul_add, Nat.mul_one] at h2

private theorem mul99_le_6336 {idx : Nat} (hidx : idx ≤ 64) : 99 * idx ≤ 6336 :=
  Nat.mul_le_mul_left 99 hidx

private theorem mul99_add99_le_mul99 {i idx : Nat} (hi : i < idx) : 99 * i + 99 ≤ 99 * idx := by
  have h := Nat.mul_le_mul_left 99 (Nat.succ_le_of_lt hi)
  rwa [Nat.succ_eq_add_one, Nat.mul_add, Nat.mul_one] at h

private theorem mul99_sub2_add99 {n : Nat} (h2 : 2 ≤ n) : 99 * (n - 2) + 99 = 99 * (n - 1) := by
  have h : n - 2 + 1 = n - 1 := by
    cases n with
    | zero => exact absurd h2 (by decide)
    | succ k => cases k with
      | zero => exact absurd h2 (by decide)
      | succ _ => rfl
  rw [← h, Nat.mul_add, Nat.mul_one]

private theorem mul99_sub1_add99 {n : Nat} (h1 : 1 ≤ n) : 99 * (n - 1) + 99 = 99 * n := by
  rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel h1]

public theorem bn_slot_addr_eq (stkPtr idx : BitVec 64) (hidx : idx.toNat < 64) :
    stkPtr + (8 : BitVec 64) * ((99 : BitVec 64) * idx) =
      stkPtr + BitVec.ofNat 64 (8 * (99 * idx.toNat)) := by
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
  have hlt : 99 * idx.toNat < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (mul99_le_6336 (Nat.le_of_lt hidx)) (by decide)
  rw [show BitVec.toNat (8 : BitVec 64) = 8 from rfl,
    show BitVec.toNat (99 : BitVec 64) = 99 from rfl, Nat.mod_eq_of_lt hlt]

/-- Focus single `99`-word slot `idx < 64` inside `6336`-word BigNum stack `stkXs`. -/
public theorem bnStack_split_slot (stkPtr : BitVec 64) (stkXs : List (BitVec 64))
    (idx : Nat) (hlen : stkXs.length = 6336) (hidx : idx < 64) :
    ∃ pre slotXs post : List (BitVec 64),
      pre = stkXs.take (99 * idx) ∧
      slotXs = stkXs.extract (99 * idx) (99 * idx + 99) ∧
      post = stkXs.drop (99 * idx + 99) ∧
      pre.length = 99 * idx ∧ slotXs.length = 99 ∧ post.length = 6336 - (99 * idx + 99) ∧
      array64 stkPtr stkXs =
        (array64 stkPtr pre ⋆
          array64 (stkPtr + BitVec.ofNat 64 (8 * (99 * idx))) slotXs ⋆
          array64 (stkPtr + BitVec.ofNat 64 (8 * (99 * idx + 99))) post) := by
  have hle := hlen ▸ mul99_add99_le_6336 hidx
  have hle0 := hlen ▸ mul99_le_6336 (Nat.le_of_lt hidx)
  refine ⟨stkXs.take (99 * idx), stkXs.extract (99 * idx) (99 * idx + 99),
    stkXs.drop (99 * idx + 99), rfl, rfl, rfl,
    List.length_take_of_le hle0, ?_, by rw [List.length_drop, hlen],
    array64_extract_range stkPtr stkXs (99 * idx) 99 hle⟩
  rw [List.extract_eq_take_drop, Nat.add_sub_cancel_left, List.length_take, List.length_drop,
    Nat.min_eq_left (Nat.le_sub_of_add_le' hle)]

/-- Rejoin single `99`-word slot `idx < 64` into `6336`-word BigNum stack. -/
public theorem bnStack_join_slot (stkPtr : BitVec 64) (stkXs pre slotXs' post : List (BitVec 64))
    (idx : Nat) (hlen : stkXs.length = 6336) (hidx : idx < 64)
    (hpre : pre = stkXs.take (99 * idx)) (hpost : post = stkXs.drop (99 * idx + 99))
    (hslotL : slotXs'.length = 99) :
    let stkXs' := pre ++ slotXs' ++ post
    stkXs'.length = 6336 ∧
    stkXs'.extract (99 * idx) (99 * idx + 99) = slotXs' ∧
    (∀ i, i < idx → stkXs'.extract (99 * i) (99 * i + 99) = stkXs.extract (99 * i) (99 * i + 99)) ∧
    (array64 stkPtr pre ⋆
      array64 (stkPtr + BitVec.ofNat 64 (8 * (99 * idx))) slotXs' ⋆
      array64 (stkPtr + BitVec.ofNat 64 (8 * (99 * idx + 99))) post) =
      array64 stkPtr stkXs' := by
  dsimp only
  have hle := hlen ▸ mul99_add99_le_6336 hidx
  have hpreL : pre.length = 99 * idx := by
    rw [hpre]; exact List.length_take_of_le (hlen ▸ mul99_le_6336 (Nat.le_of_lt hidx))
  have hj := array64_join_range stkPtr stkXs pre slotXs' post (99 * idx) 99
    hpre hpost hpreL hslotL hle
  dsimp only at hj
  refine ⟨by rw [hj.1, hlen], hj.2.1, ?_, hj.2.2⟩
  intro i hi
  have hleI := mul99_add99_le_mul99 hi
  simp only [List.extract_eq_take_drop, Nat.add_sub_cancel_left, List.append_assoc]
  rw [List.drop_append,
    List.take_append_of_le_length
      (by rw [List.length_drop, hpreL]; exact Nat.le_sub_of_add_le' hleI),
    hpre, List.drop_take, List.take_take, Nat.min_eq_left (Nat.le_sub_of_add_le' hleI)]

/-- Focus top two `99`-word slots (`sp - 2` and `sp - 1`) of `BnStackInv`. -/
public theorem bnStack_split_top2 (stkPtr sp : BitVec 64) (stkXs : List (BitVec 64))
    (b a : Rat) (rest : List Rat)
    (hsp2 : 2 ≤ sp.toNat) (hinv : BnStackInv stkXs sp.toNat (b :: a :: rest)) :
    let slotA := stkPtr + (8 : BitVec 64) * ((99 : BitVec 64) * (sp - 2#64))
    let slotB := stkPtr + (8 : BitVec 64) * ((99 : BitVec 64) * (sp - 1#64))
    ∃ pre xsA xsB post : List (BitVec 64),
      sp.toNat ≤ 64 ∧
      pre = stkXs.take (99 * (sp.toNat - 2)) ∧
      post = stkXs.drop (99 * sp.toNat) ∧
      pre.length = 99 * (sp.toNat - 2) ∧ xsA.length = 99 ∧ xsB.length = 99 ∧
      post.length = 6336 - 99 * sp.toNat ∧
      BnSlotInv xsA a ∧ BnSlotInv xsB b ∧
      array64 stkPtr stkXs =
        (array64 stkPtr pre ⋆ array64 slotA xsA ⋆ array64 slotB xsB ⋆
          array64 (stkPtr + BitVec.ofNat 64 (8 * (99 * sp.toNat))) post) := by
  dsimp only
  have hlen : stkXs.length = 6336 := hinv.1
  have hsp64 : sp.toNat ≤ 64 := hinv.2.1
  have hsp1 : 1 ≤ sp.toNat := Nat.le_trans (by decide) hsp2
  have hsub2 : (sp - 2#64).toNat = sp.toNat - 2 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hsp2)]; rfl
  have hsub1 : (sp - 1#64).toNat = sp.toNat - 1 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hsp1)]; rfl
  have hlt2 : sp.toNat - 2 < 64 :=
    Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.lt_of_lt_of_le (by decide) hsp2) (by decide)) hsp64
  have hlt1 : sp.toNat - 1 < 64 :=
    Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.lt_of_lt_of_le (by decide) hsp1) (by decide)) hsp64
  have haddrA : stkPtr + (8 : BitVec 64) * ((99 : BitVec 64) * (sp - 2#64)) =
      stkPtr + BitVec.ofNat 64 (8 * (99 * (sp.toNat - 2))) := by
    rw [bn_slot_addr_eq stkPtr (sp - 2#64) (hsub2.symm ▸ hlt2), hsub2]
  have haddrB : stkPtr + (8 : BitVec 64) * ((99 : BitVec 64) * (sp - 1#64)) =
      stkPtr + BitVec.ofNat 64 (8 * (99 * (sp.toNat - 1))) := by
    rw [bn_slot_addr_eq stkPtr (sp - 1#64) (hsub1.symm ▸ hlt1), hsub1]
  let offA := 99 * (sp.toNat - 2)
  let offB := 99 * (sp.toNat - 1)
  have hoffB_eq : offB = offA + 99 := (mul99_sub2_add99 hsp2).symm
  have hoffEnd : offB + 99 = 99 * sp.toNat := mul99_sub1_add99 hsp1
  let pre := stkXs.take offA
  let xsA := stkXs.extract offA (offA + 99)
  let xsB := stkXs.extract offB (offB + 99)
  let post := stkXs.drop (99 * sp.toNat)
  have hpreL : pre.length = offA :=
    List.length_take_of_le (hlen ▸ mul99_le_6336 (Nat.le_of_lt hlt2))
  have hxsAL : xsA.length = 99 := by
    dsimp only [xsA]
    rw [List.extract_eq_take_drop, Nat.add_sub_cancel_left, List.length_take, List.length_drop,
      Nat.min_eq_left (Nat.le_sub_of_add_le' (hlen ▸ mul99_add99_le_6336 hlt2))]
  have hxsBL : xsB.length = 99 := by
    dsimp only [xsB]
    rw [List.extract_eq_take_drop, Nat.add_sub_cancel_left, List.length_take, List.length_drop,
      Nat.min_eq_left (Nat.le_sub_of_add_le' (hlen ▸ mul99_add99_le_6336 hlt1))]
  have hpostL : post.length = 6336 - 99 * sp.toNat := by
    dsimp only [post]; rw [List.length_drop, hlen]
  have hslotA := bnStackInv_get hinv (idx := sp.toNat - 2)
    (Nat.sub_lt (Nat.lt_of_lt_of_le (by decide) hsp2) (by decide))
  have hslotB := bnStackInv_get hinv (idx := sp.toNat - 1)
    (Nat.sub_lt (Nat.lt_of_lt_of_le (by decide) hsp1) (by decide))
  have hidxA : sp.toNat - 1 - (sp.toNat - 2) = 1 := by
    cases h : sp.toNat with
    | zero => rw [h] at hsp2; exact absurd hsp2 (by decide)
    | succ k => cases k with
      | zero => rw [h] at hsp2; exact absurd hsp2 (by decide)
      | succ m =>
        rw [Nat.succ_sub_one, show m + 1 + 1 - 2 = m from Nat.add_sub_cancel m 2,
          Nat.add_sub_cancel_left]
  rw [hidxA, show (b :: a :: rest)[1]! = a from rfl] at hslotA
  rw [Nat.sub_self, show (b :: a :: rest)[0]! = b from rfl] at hslotB
  have hcat : stkXs = pre ++ xsA ++ xsB ++ post := by
    have h1 : pre ++ xsA = stkXs.take (offA + 99) := by
      dsimp only [pre, xsA]
      rw [List.extract_eq_take_drop, Nat.add_sub_cancel_left, ← List.take_add]
    have h2 : stkXs.take offB ++ xsB = stkXs.take (offB + 99) := by
      dsimp only [xsB]; rw [List.extract_eq_take_drop, Nat.add_sub_cancel_left, ← List.take_add]
    rw [h1, ← hoffB_eq, h2, hoffEnd]; dsimp only [post]; exact (List.take_append_drop _ stkXs).symm
  refine ⟨pre, xsA, xsB, post, hsp64, rfl, rfl, hpreL, hxsAL, hxsBL, hpostL, hslotA, hslotB, ?_⟩
  conv => lhs; rw [hcat]
  rw [array64_append, array64_append, array64_append]
  simp only [List.length_append, hpreL, hxsAL, hxsBL]
  rw [haddrA, haddrB, ← hoffB_eq, hoffEnd]

/-- Rejoin top two `99`-word slots after updating `slotA` to `xsA'`. -/
public theorem bnStack_join_top2 (stkPtr sp : BitVec 64)
    (stkXs pre xsA' xsB post : List (BitVec 64))
    (b a : Rat) (rest : List Rat)
    (hsp2 : 2 ≤ sp.toNat) (hinv : BnStackInv stkXs sp.toNat (b :: a :: rest))
    (hpre : pre = stkXs.take (99 * (sp.toNat - 2)))
    (hpost : post = stkXs.drop (99 * sp.toNat))
    (hxsAL : xsA'.length = 99) (hxsBL : xsB.length = 99) :
    let slotA := stkPtr + (8 : BitVec 64) * ((99 : BitVec 64) * (sp - 2#64))
    let slotB := stkPtr + (8 : BitVec 64) * ((99 : BitVec 64) * (sp - 1#64))
    let stkXs' := pre ++ xsA' ++ xsB ++ post
    stkXs'.length = 6336 ∧
    (∀ q', BnSlotInv xsA' q' → BnStackInv stkXs' (sp.toNat - 1) (q' :: rest)) ∧
    (array64 stkPtr pre ⋆ array64 slotA xsA' ⋆ array64 slotB xsB ⋆
      array64 (stkPtr + BitVec.ofNat 64 (8 * (99 * sp.toNat))) post) =
      array64 stkPtr stkXs' := by
  dsimp only
  have hlen : stkXs.length = 6336 := hinv.1
  have hsp64 : sp.toNat ≤ 64 := hinv.2.1
  have hsp1 : 1 ≤ sp.toNat := Nat.le_trans (by decide) hsp2
  have hsub2 : (sp - 2#64).toNat = sp.toNat - 2 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hsp2)]; rfl
  have hsub1 : (sp - 1#64).toNat = sp.toNat - 1 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hsp1)]; rfl
  have hlt2 : sp.toNat - 2 < 64 :=
    Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.lt_of_lt_of_le (by decide) hsp2) (by decide)) hsp64
  have hlt1 : sp.toNat - 1 < 64 :=
    Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.lt_of_lt_of_le (by decide) hsp1) (by decide)) hsp64
  have haddrA : stkPtr + (8 : BitVec 64) * ((99 : BitVec 64) * (sp - 2#64)) =
      stkPtr + BitVec.ofNat 64 (8 * (99 * (sp.toNat - 2))) := by
    rw [bn_slot_addr_eq stkPtr (sp - 2#64) (hsub2.symm ▸ hlt2), hsub2]
  have haddrB : stkPtr + (8 : BitVec 64) * ((99 : BitVec 64) * (sp - 1#64)) =
      stkPtr + BitVec.ofNat 64 (8 * (99 * (sp.toNat - 1))) := by
    rw [bn_slot_addr_eq stkPtr (sp - 1#64) (hsub1.symm ▸ hlt1), hsub1]
  have hpreL : pre.length = 99 * (sp.toNat - 2) := by
    rw [hpre]; exact List.length_take_of_le (hlen ▸ mul99_le_6336 (Nat.le_of_lt hlt2))
  have hpostL : post.length = 6336 - 99 * sp.toNat := by rw [hpost, List.length_drop, hlen]
  have hoffB := mul99_sub2_add99 hsp2
  have hoffE := mul99_sub1_add99 hsp1
  have hlen' : (pre ++ xsA' ++ xsB ++ post).length = 6336 := by
    rw [List.length_append, List.length_append, List.length_append, hpreL, hxsAL, hxsBL, hpostL,
      hoffB, hoffE, Nat.add_sub_cancel' (mul99_le_6336 hsp64)]
  refine ⟨hlen', ?_, ?_⟩
  · intro q' hq'
    refine bnStackInv_pop2_replace hsp2 hinv hlen' ?_ ?_
    · intro i hi
      have hleI := mul99_add99_le_mul99 hi
      simp only [List.extract_eq_take_drop, Nat.add_sub_cancel_left, List.append_assoc]
      rw [List.drop_append,
        List.take_append_of_le_length
          (by rw [List.length_drop, hpreL]; exact Nat.le_sub_of_add_le' hleI),
        hpre, List.drop_take, List.take_take, Nat.min_eq_left (Nat.le_sub_of_add_le' hleI)]
    · simp only [List.extract_eq_take_drop, Nat.add_sub_cancel_left, List.append_assoc]
      rw [List.drop_append, List.drop_of_length_le (hpreL ▸ Nat.le_refl _), hpreL, Nat.sub_self,
        List.nil_append, List.drop_zero,
        List.take_append_of_le_length (hxsAL ▸ Nat.le_refl 99),
        List.take_of_length_le (hxsAL ▸ Nat.le_refl 99)]
      exact hq'
  · rw [array64_append, array64_append, array64_append]
    simp only [List.length_append, hpreL, hxsAL, hxsBL]
    rw [haddrA, haddrB, hoffB, hoffE]

/-! ## 2. Private Helpers & `frat_bn_add_wp` -/

public theorem unpack_bnScrAny {scrBase : BitVec 64} {R' : Mem 64 → Prop} {m : Mem 64}
    (h : (bnScrAny scrBase ⋆ R') m) :
    ∃ p1 p2 t1 t2 ga gb q r g, BnScrWf p1 p2 t1 t2 ga gb q r g ∧
      (bnScrMem scrBase p1 p2 t1 t2 ga gb q r g ⋆ R') m := by
  unfold bnScrAny at h
  obtain ⟨p1, h⟩ := sep_ex_l.mp h
  obtain ⟨p2, h⟩ := sep_ex_l.mp h
  obtain ⟨t1, h⟩ := sep_ex_l.mp h
  obtain ⟨t2, h⟩ := sep_ex_l.mp h
  obtain ⟨ga, h⟩ := sep_ex_l.mp h
  obtain ⟨gb, h⟩ := sep_ex_l.mp h
  obtain ⟨q, h⟩ := sep_ex_l.mp h
  obtain ⟨r, h⟩ := sep_ex_l.mp h
  obtain ⟨g, h⟩ := sep_ex_l.mp h
  obtain ⟨hwf, hm0⟩ := sep_pure_l.mp h
  exact ⟨p1, p2, t1, t2, ga, gb, q, r, g, hwf, hm0⟩

private theorem limbLenNat_le_of_lt_pow {x k : Nat} (h : x < 2 ^ (64 * k)) :
    limbLenNat x ≤ k := by
  unfold limbLenNat
  by_cases hx : x = 0
  · simp only [hx, ↓reduceIte]; exact Nat.zero_le k
  · simp only [hx, ↓reduceIte]
    exact Nat.succ_le_of_lt (Nat.div_lt_of_lt_mul ((Nat.log2_lt hx).mpr h))

private theorem limbLenNat_mul_le_add {aXs bXs : List (BitVec 64)} {na nb : Nat} :
    limbLenNat (limbsVal (aXs.take na) * limbsVal (bXs.take nb)) ≤ na + nb := by
  have ha := limbsVal_take_lt_pow aXs na
  have hb := limbsVal_take_lt_pow bXs nb
  have hprod : limbsVal (aXs.take na) * limbsVal (bXs.take nb) < 2 ^ (64 * (na + nb)) := by
    rw [Nat.mul_add, Nat.pow_add]
    exact Nat.mul_lt_mul'' ha hb
  exact limbLenNat_le_of_lt_pow hprod

private theorem cmpResult64_sge_zero_iff (x y : Nat) :
    (CmpOp.sge.evalBits (cmpResult64 x y) 0#64 = true → y ≤ x) ∧
    (CmpOp.sge.evalBits (cmpResult64 x y) 0#64 = false → x < y) := by
  unfold cmpResult64
  by_cases hlt : x < y
  · simp only [hlt, ↓reduceIte, CmpOp.evalBits]
    exact ⟨fun h => absurd h (by decide), fun _ => trivial⟩
  · by_cases hgt : x > y
    · simp only [hlt, hgt, ↓reduceIte, CmpOp.evalBits]
      exact ⟨fun _ => Nat.le_of_lt hgt, fun h => absurd h (by decide)⟩
    · simp only [hlt, hgt, ↓reduceIte, CmpOp.evalBits]
      exact ⟨fun _ => Nat.le_of_not_lt hlt, fun h => absurd h (by decide)⟩

private theorem bv64_toNat_le100 {n : Nat} (h : n ≤ 100) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt h (by decide))]

private theorem le100_of_le48 {n : Nat} (h : n ≤ 48) : n ≤ 100 := Nat.le_trans h (by decide)

private theorem le48_add_le100 {a b : Nat} (ha : a ≤ 48) (hb : b ≤ 48) : a + b ≤ 100 :=
  Nat.le_trans (Nat.add_le_add ha hb) (by decide)

private theorem le48_add_le96 {a b : Nat} (ha : a ≤ 48) (hb : b ≤ 48) : a + b ≤ 96 :=
  Nat.add_le_add ha hb

private theorem lt_pow64_of_le100 {n : Nat} (h : n ≤ 100) : n < 2 ^ 64 :=
  Nat.lt_of_le_of_lt h (by decide)

private theorem max_add1_le100 {a b : Nat} (ha : a ≤ 96) (hb : b ≤ 96) : max a b + 1 ≤ 100 :=
  Nat.le_trans (Nat.add_le_add_right (Nat.max_le.mpr ⟨ha, hb⟩) 1) (by decide)

private theorem bv64_mod2_eq1 {x : BitVec 64} (h : x &&& 1#64 ≠ 0#64) : x.toNat % 2 = 1 := by
  have hlt := Nat.mod_lt x.toNat (by decide : 0 < 2)
  cases hm : x.toNat % 2 with
  | zero =>
    exfalso; apply h; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 1 from rfl,
      show (0#64 : BitVec 64).toNat = 0 from rfl, Nat.and_one_is_mod, hm]
  | succ k =>
    cases k with
    | zero => rfl
    | succ m => rw [hm] at hlt; exact absurd hlt (Nat.not_lt.mpr (Nat.le_add_left 2 m))

private theorem bv64_mod2_eq0 {x : BitVec 64} (h : x &&& 1#64 = 0#64) : x.toNat % 2 = 0 := by
  have ht := congrArg BitVec.toNat h
  rwa [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 1 from rfl,
    show (0#64 : BitVec 64).toNat = 0 from rfl, Nat.and_one_is_mod] at ht

private theorem bnScrMem_eq_arith (scrBase : BitVec 64)
    (p1 p2 t1 t2 ga gb q r g : List (BitVec 64)) :
    bnScrMem scrBase p1 p2 t1 t2 ga gb q r g =
      (array64 scrBase p1 ⋆ array64 (scrBase + 800#64) p2 ⋆
       array64 (scrBase + 1600#64) t1 ⋆ array64 (scrBase + 2400#64) t2 ⋆
       bnGcdScrMem scrBase ga gb q r g) := by
  unfold bnScrMem bnGcdScrMem; ac_rfl

private theorem bnScrMem_eq_pow (scrBase : BitVec 64)
    (p1 p2 t1 t2 ga gb q r g : List (BitVec 64)) :
    bnScrMem scrBase p1 p2 t1 t2 ga gb q r g =
      (array64 scrBase p1 ⋆ array64 (scrBase + 800#64) p2 ⋆
       array64 (scrBase + 1600#64) t1 ⋆ array64 (scrBase + 2400#64) t2 ⋆
       array64 (scrBase + 4800#64) q ⋆ array64 (scrBase + 5600#64) r ⋆
       (array64 (scrBase + 3200#64) ga ⋆ array64 (scrBase + 4000#64) gb ⋆
        array64 (scrBase + 6400#64) g)) := by
  unfold bnScrMem; ac_rfl

private theorem wp_load_hdr3 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {base : Val i64} {hdr : List (BitVec 64)} {R : Mem 64 → Prop}
    {k : Val i64 → Val i64 → Val i64 → Expr Val Cont rs} {m : Mem 64}
    (hhL : hdr.length = 3) (hm : (array64 base hdr ⋆ R) m)
    (hk : wp Γ Q X (k hdr[0]! hdr[1]! hdr[2]!) m) :
    wp Γ Q X
      (Expr.let_ (op2 (.mul i64) (Arg.imm 0#64) (Arg.imm 8#64)) fun m0 =>
       Expr.let_ (op2 (.add i64) (Arg.var base) (Arg.var m0.fst)) fun a0 =>
       Expr.load i64 (Arg.var a0.fst) fun v0 =>
       Expr.let_ (op2 (.mul i64) (Arg.imm 1#64) (Arg.imm 8#64)) fun m1 =>
       Expr.let_ (op2 (.add i64) (Arg.var base) (Arg.var m1.fst)) fun a1 =>
       Expr.load i64 (Arg.var a1.fst) fun v1 =>
       Expr.let_ (op2 (.mul i64) (Arg.imm 2#64) (Arg.imm 8#64)) fun m2 =>
       Expr.let_ (op2 (.add i64) (Arg.var base) (Arg.var m2.fst)) fun a2 =>
       Expr.load i64 (Arg.var a2.fst) fun v2 => k v0 v1 v2) m := by
  have h0 : 0 < hdr.length := hhL ▸ (by decide : 0 < 3)
  have h1 : 1 < hdr.length := hhL ▸ (by decide : 1 < 3)
  have h2 : 2 < hdr.length := hhL ▸ (by decide : 2 < 3)
  refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
  refine wp_load_array64 (i := 0) rfl h0 hm ?_
  refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
  refine wp_load_array64 (i := 1) rfl h1 hm ?_
  refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
  refine wp_load_array64 (i := 2) rfl h2 hm ?_
  rw [← getElem!_pos hdr 0 h0, ← getElem!_pos hdr 1 h1, ← getElem!_pos hdr 2 h2]
  exact hk

private theorem wp_store_hdr3 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {base : Val i64} {v0 v1 v2 : Arg Val i64} {hdr : List (BitVec 64)}
    {R : Mem 64 → Prop} {k : Expr Val Cont rs} {m : Mem 64}
    (hhL : hdr.length = 3) (hm : (array64 base hdr ⋆ R) m)
    (hk : ∀ m', (array64 base [v0.val, v1.val, v2.val] ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X
      (Expr.let_ (op2 (.mul i64) (Arg.imm 0#64) (Arg.imm 8#64)) fun m0 =>
       Expr.let_ (op2 (.add i64) (Arg.var base) (Arg.var m0.fst)) fun a0 =>
       Expr.store v0 (Arg.var a0.fst)
         (Expr.let_ (op2 (.mul i64) (Arg.imm 1#64) (Arg.imm 8#64)) fun m1 =>
          Expr.let_ (op2 (.add i64) (Arg.var base) (Arg.var m1.fst)) fun a1 =>
          Expr.store v1 (Arg.var a1.fst)
            (Expr.let_ (op2 (.mul i64) (Arg.imm 2#64) (Arg.imm 8#64)) fun m2 =>
             Expr.let_ (op2 (.add i64) (Arg.var base) (Arg.var m2.fst)) fun a2 =>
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

private theorem bnScr_to_any {scrBase : BitVec 64}
    {p1 p2 t1 t2 ga gb q r g : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hwf : BnScrWf p1 p2 t1 t2 ga gb q r g)
    (hm : (bnScrMem scrBase p1 p2 t1 t2 ga gb q r g ⋆ R) m) :
    (bnScrAny scrBase ⋆ R) m :=
  sep_mono (fun _ => bnScrMem_intro_any hwf) hm

public theorem frat_bn_add_wp (Γ : Env)
    (hMul : Γ.Has "bn_mul" bnMulSpec)
    (hAdd : Γ.Has "bn_add" bnAddSpec)
    (hSub : Γ.Has "bn_sub" bnSubSpec)
    (hCmp : Γ.Has "bn_cmp" bnCmpSpec)
    (hRed : Γ.Has "frat_bn_reduce_and_store" fratBnReduceAndStoreSpec) :
    ∀ xs m Q X, fratBnAddSpec xs m Q X →
      Func.wp Γ frat_bn_add.body xs m Q X := by
  rintro ⟨(stkPtr : BitVec 64), (sp : BitVec 64), (workPtr : BitVec 64), ⟨⟩⟩ m Q X
    ⟨stkXs, lhsSave, rstk, b, a, rest, R, hsp2, hrstk, hinv, hlhsL, hm, hQ⟩
  subst hrstk
  obtain ⟨pre, xsA, xsB, post, _, hpreDef, hpostDef, _, hxsAL, hxsBL, _,
    hslotA, hslotB, hstkSplit⟩ := bnStack_split_top2 stkPtr sp stkXs b a rest hsp2 hinv
  obtain ⟨slotA, hslotADef⟩ :
      ∃ x : BitVec 64, x = stkPtr + (8 : BitVec 64) * ((99 : BitVec 64) * (sp - 2#64)) := ⟨_, rfl⟩
  obtain ⟨slotB, hslotBDef⟩ :
      ∃ x : BitVec 64, x = stkPtr + (8 : BitVec 64) * ((99 : BitVec 64) * (sp - 1#64)) := ⟨_, rfl⟩
  obtain ⟨scrBase, hscrBase⟩ : ∃ x : BitVec 64, x = workPtr + 792#64 := ⟨_, rfl⟩
  rw [← hslotADef, ← hslotBDef] at hstkSplit
  rcases hslotA with ⟨_, hn1Le, _, hd1Le, _, _, hs1Inv, hd1Pos, haEq⟩
  rcases hslotB with ⟨_, hn2Le, _, hd2Le, _, _, hs2Inv, hd2Pos, hbEq⟩
  obtain ⟨hdrA, numA, denA, _, _, _, hhdrAL, hnumAL, hdenAL, hgA0, hgA1, hgA2,
    hnumATk, hdenATk, hspA⟩ := bnSlot_split3 slotA xsA hxsAL
  obtain ⟨hdrB, numB, denB, _, _, _, hhdrBL, hnumBL, hdenBL, hgB0, hgB1, hgB2,
    hnumBTk, hdenBTk, hspB⟩ := bnSlot_split3 slotB xsB hxsBL
  have hmUnpack : (bnScrAny scrBase ⋆
      (array64 stkPtr stkXs ⋆ array64 workPtr lhsSave ⋆ R)) m := by
    rw [hscrBase]; exact sep_cast hm (by ac_rfl)
  clear hm
  obtain ⟨p1, p2, t1, t2, ga, gb, q, r, g,
    ⟨hp1L, hp2L, ht1L, ht2L, hgaL, hgbL, hqL, hrL, hgL⟩, hm0⟩ := unpack_bnScrAny hmUnpack
  clear hmUnpack
  obtain ⟨Rstk, hRstk⟩ : ∃ P : Mem 64 → Prop,
      P = (array64 stkPtr pre ⋆
        array64 (stkPtr + BitVec.ofNat 64 (8 * (99 * sp.toNat))) post ⋆ R) := ⟨_, rfl⟩
  obtain ⟨Rfix, hRfix⟩ : ∃ P : Mem 64 → Prop,
      P = (array64 workPtr lhsSave ⋆ bnGcdScrMem scrBase ga gb q r g ⋆ Rstk) := ⟨_, rfl⟩
  obtain ⟨Rbody, hRbody⟩ : ∃ P : Mem 64 → Prop,
      P = (array64 slotA hdrA ⋆ array64 slotB hdrB ⋆ Rfix) := ⟨_, rfl⟩
  have hmSplit : (array64 slotA hdrA ⋆ array64 slotB hdrB ⋆
      array64 (slotA + 24#64) numA ⋆ array64 (slotA + 408#64) denA ⋆
      array64 (slotB + 24#64) numB ⋆ array64 (slotB + 408#64) denB ⋆
      array64 scrBase p1 ⋆ array64 (scrBase + 800#64) p2 ⋆
      array64 (scrBase + 1600#64) t1 ⋆ array64 (scrBase + 2400#64) t2 ⋆ Rfix) m := by
    rw [bnScrMem_eq_arith, hstkSplit, hspA, hspB] at hm0
    have h1 : (array64 workPtr lhsSave ⋆ bnGcdScrMem scrBase ga gb q r g ⋆ Rstk ⋆
        (array64 scrBase p1 ⋆ array64 (scrBase + 800#64) p2 ⋆
          array64 (scrBase + 1600#64) t1 ⋆ array64 (scrBase + 2400#64) t2) ⋆
        (array64 slotA hdrA ⋆ array64 (slotA + 24#64) numA ⋆ array64 (slotA + 408#64) denA) ⋆
        (array64 slotB hdrB ⋆ array64 (slotB + 24#64) numB ⋆
          array64 (slotB + 408#64) denB)) m := by
      rw [hRstk]; exact sep_cast hm0 (by ac_rfl)
    rw [hRfix]; exact sep_cast h1 (by ac_rfl)
  clear hm0
  have hmHdrA : (array64 slotA hdrA ⋆
      (array64 slotB hdrB ⋆ array64 (slotA + 24#64) numA ⋆ array64 (slotA + 408#64) denA ⋆
        array64 (slotB + 24#64) numB ⋆ array64 (slotB + 408#64) denB ⋆
        array64 scrBase p1 ⋆ array64 (scrBase + 800#64) p2 ⋆
        array64 (scrBase + 1600#64) t1 ⋆ array64 (scrBase + 2400#64) t2 ⋆ Rfix)) m :=
    sep_cast hmSplit (by ac_rfl)
  have hmHdrB : (array64 slotB hdrB ⋆
      (array64 slotA hdrA ⋆ array64 (slotA + 24#64) numA ⋆ array64 (slotA + 408#64) denA ⋆
        array64 (slotB + 24#64) numB ⋆ array64 (slotB + 408#64) denB ⋆
        array64 scrBase p1 ⋆ array64 (scrBase + 800#64) p2 ⋆
        array64 (scrBase + 1600#64) t1 ⋆ array64 (scrBase + 2400#64) t2 ⋆ Rfix)) m :=
    sep_cast hmSplit (by ac_rfl)
  have hmB : (array64 (slotA + 24#64) numA ⋆ array64 (slotA + 408#64) denA ⋆
      array64 (slotB + 24#64) numB ⋆ array64 (slotB + 408#64) denB ⋆
      array64 scrBase p1 ⋆ array64 (scrBase + 800#64) p2 ⋆
      array64 (scrBase + 1600#64) t1 ⋆ array64 (scrBase + 2400#64) t2 ⋆ Rbody) m := by
    rw [hRbody]; exact sep_cast hmSplit (by ac_rfl)
  clear hmSplit
  have hscr99 : (8 : BitVec 64) * 99 = 792#64 := by decide
  have hscr100 : (8 : BitVec 64) * 100 = 800#64 := by decide
  have hscr200 : (8 : BitVec 64) * 200 = 1600#64 := by decide
  have hscr300 : (8 : BitVec 64) * 300 = 2400#64 := by decide
  dsimp only [Func.wp, frat_bn_add, frat_bn_add_body]
  refine wp_step_sub_i64 ?_; refine wp_step_mul_i64 ?_; refine wp_step_mul_i64 ?_
  refine wp_step_add_i64 ?_
  refine wp_step_sub_i64 ?_; refine wp_step_mul_i64 ?_; refine wp_step_mul_i64 ?_
  refine wp_step_add_i64 ?_
  dsimp only [Arg.val]
  rw [show stkPtr + (8 : BitVec 64) * ((99 : BitVec 64) * (sp - 2)) = slotA from hslotADef.symm,
      show stkPtr + (8 : BitVec 64) * ((99 : BitVec 64) * (sp - 1)) = slotB from hslotBDef.symm]
  refine wp_load_hdr3 hhdrAL hmHdrA ?_
  refine wp_load_hdr3 hhdrBL hmHdrB ?_
  rw [hgA0, hgA1, hgA2, hgB0, hgB1, hgB2]
  t_wp_unfold
  let nA := limbsVal (numA.take xsA[1]!.toNat)
  let dA := limbsVal (denA.take xsA[2]!.toNat)
  let nB := limbsVal (numB.take xsB[1]!.toNat)
  let dB := limbsVal (denB.take xsB[2]!.toNat)
  have haEq' : a = ratOfSigned (xsA[0]! == 1#64) nA dA := by
    dsimp only [nA, dA]; rw [hnumATk _ hn1Le, hdenATk _ hd1Le]; exact haEq
  have hbEq' : b = ratOfSigned (xsB[0]! == 1#64) nB dB := by
    dsimp only [nB, dB]; rw [hnumBTk _ hn2Le, hdenBTk _ hd2Le]; exact hbEq
  have hdAPos : 0 < dA := by dsimp only [dA]; rw [hdenATk _ hd1Le]; exact hd1Pos
  have hdBPos : 0 < dB := by dsimp only [dB]; rw [hdenBTk _ hd2Le]; exact hd2Pos
  apply frat_bn_mul_call_wp hMul numA denB p1
    (R := array64 (slotA + 408#64) denA ⋆ array64 (slotB + 24#64) numB ⋆
      array64 (scrBase + 800#64) p2 ⋆ array64 (scrBase + 1600#64) t1 ⋆
      array64 (scrBase + 2400#64) t2 ⋆ Rbody)
    (by dsimp only [Arg.val]; exact hnumAL.symm ▸ hn1Le)
    (by dsimp only [Arg.val]; exact hdenBL.symm ▸ hd2Le)
    (by dsimp only [Arg.val]; exact hp1L.symm ▸ le48_add_le100 hn1Le hd2Le)
    (by dsimp only [Arg.val]; exact lt_pow64_of_le100 (le48_add_le100 hn1Le hd2Le))
    (by dsimp only [Arg.val]; rw [hscr99, ← hscrBase]
        change (array64 (slotA + 24#64) numA ⋆ array64 (slotB + 408#64) denB ⋆
          array64 scrBase p1 ⋆ _) m
        exact sep_cast hmB (by ac_rfl))
  intro p1' m1 hp1'L hl1Le hp1'V hm1
  dsimp only [Arg.val] at hl1Le hp1'V hm1 ⊢
  rw [hscr99, ← hscrBase] at hm1
  change (array64 (slotA + 24#64) numA ⋆ array64 (slotB + 408#64) denB ⋆
    array64 scrBase p1' ⋆ _) m1 at hm1
  have hp1'L' : p1'.length = 100 := hp1'L.trans hp1L
  have hl1_96 : limbLenNat (nA * dB) ≤ 96 :=
    Nat.le_trans limbLenNat_mul_le_add (le48_add_le96 hn1Le hd2Le)
  have hl1_100 : limbLenNat (nA * dB) ≤ 100 := Nat.le_trans hl1_96 (by decide)
  have hl1_to : (BitVec.ofNat 64 (limbLenNat (nA * dB))).toNat = limbLenNat (nA * dB) :=
    bv64_toNat_le100 hl1_100
  t_wp_unfold
  apply frat_bn_mul_call_wp hMul numB denA p2
    (R := array64 (slotA + 24#64) numA ⋆ array64 (slotB + 408#64) denB ⋆
      array64 scrBase p1' ⋆ array64 (scrBase + 1600#64) t1 ⋆
      array64 (scrBase + 2400#64) t2 ⋆ Rbody)
    (by dsimp only [Arg.val]; exact hnumBL.symm ▸ hn2Le)
    (by dsimp only [Arg.val]; exact hdenAL.symm ▸ hd1Le)
    (by dsimp only [Arg.val]; exact hp2L.symm ▸ le48_add_le100 hn2Le hd1Le)
    (by dsimp only [Arg.val]; exact lt_pow64_of_le100 (le48_add_le100 hn2Le hd1Le))
    (by dsimp only [Arg.val]; rw [hscr99, ← hscrBase, hscr100]
        change (array64 (slotB + 24#64) numB ⋆ array64 (slotA + 408#64) denA ⋆
          array64 (scrBase + 800#64) p2 ⋆ _) m1
        exact sep_cast hm1 (by ac_rfl))
  intro p2' m2 hp2'L hl2Le hp2'V hm2
  dsimp only [Arg.val] at hl2Le hp2'V hm2 ⊢
  rw [hscr99, ← hscrBase, hscr100] at hm2
  change (array64 (slotB + 24#64) numB ⋆ array64 (slotA + 408#64) denA ⋆
    array64 (scrBase + 800#64) p2' ⋆ _) m2 at hm2
  have hp2'L' : p2'.length = 100 := hp2'L.trans hp2L
  have hl2_96 : limbLenNat (nB * dA) ≤ 96 :=
    Nat.le_trans limbLenNat_mul_le_add (le48_add_le96 hn2Le hd1Le)
  have hl2_100 : limbLenNat (nB * dA) ≤ 100 := Nat.le_trans hl2_96 (by decide)
  have hl2_to : (BitVec.ofNat 64 (limbLenNat (nB * dA))).toNat = limbLenNat (nB * dA) :=
    bv64_toNat_le100 hl2_100
  t_wp_unfold
  apply frat_bn_mul_call_wp hMul denA denB t1
    (R := array64 (slotA + 24#64) numA ⋆ array64 (slotB + 24#64) numB ⋆
      array64 scrBase p1' ⋆ array64 (scrBase + 800#64) p2' ⋆
      array64 (scrBase + 2400#64) t2 ⋆ Rbody)
    (by dsimp only [Arg.val]; exact hdenAL.symm ▸ hd1Le)
    (by dsimp only [Arg.val]; exact hdenBL.symm ▸ hd2Le)
    (by dsimp only [Arg.val]; exact ht1L.symm ▸ le48_add_le100 hd1Le hd2Le)
    (by dsimp only [Arg.val]; exact lt_pow64_of_le100 (le48_add_le100 hd1Le hd2Le))
    (by dsimp only [Arg.val]; rw [hscr99, ← hscrBase, hscr200]
        change (array64 (slotA + 408#64) denA ⋆ array64 (slotB + 408#64) denB ⋆
          array64 (scrBase + 1600#64) t1 ⋆ _) m2
        exact sep_cast hm2 (by ac_rfl))
  intro t1' m3 ht1'L hldLe ht1'V hm3
  dsimp only [Arg.val] at hldLe ht1'V hm3 ⊢
  rw [hscr99, ← hscrBase, hscr200] at hm3
  change (array64 (slotA + 408#64) denA ⋆ array64 (slotB + 408#64) denB ⋆
    array64 (scrBase + 1600#64) t1' ⋆ _) m3 at hm3
  have ht1'L' : t1'.length = 100 := ht1'L.trans ht1L
  have hld_100 : limbLenNat (dA * dB) ≤ 100 := ht1L ▸ hldLe
  have hld_to : (BitVec.ofNat 64 (limbLenNat (dA * dB))).toNat = limbLenNat (dA * dB) :=
    bv64_toNat_le100 hld_100
  obtain ⟨RmulOut, hRmulOut⟩ : ∃ P : Mem 64 → Prop,
      P = (array64 (slotA + 24#64) numA ⋆ array64 (slotA + 408#64) denA ⋆
        array64 (slotB + 24#64) numB ⋆ array64 (slotB + 408#64) denB ⋆
        array64 (scrBase + 1600#64) t1' ⋆ Rbody) := ⟨_, rfl⟩
  have hm3S : (array64 scrBase p1' ⋆ array64 (scrBase + 800#64) p2' ⋆
      array64 (scrBase + 2400#64) t2 ⋆ RmulOut) m3 := by
    rw [hRmulOut]; exact sep_cast hm3 (by ac_rfl)
  intro ⟨Jadd, ⟨⟩⟩ ⟨hJadd, _⟩
  dsimp only
  have hFinish : ∀ (ln rs : BitVec 64) (t2' : List (BitVec 64)) (m4 : Mem 64),
      t2'.length = 100 → (rs = 0#64 ∨ rs = 1#64) → ln.toNat ≤ 100 →
      ratOfSigned (rs == 1#64) (limbsVal (t2'.take ln.toNat)) (dA * dB) = a + b →
      (array64 scrBase p1' ⋆ array64 (scrBase + 800#64) p2' ⋆
        array64 (scrBase + 2400#64) t2' ⋆ RmulOut) m4 →
      Jadd (ln, rs, ()) m4 := by
    intro ln rs t2' m4 ht2'L hrs hln100 hratEq hm4
    apply hJadd (ln, rs, ()) m4
    have hm4Red : (array64 workPtr lhsSave ⋆
        bnScrMem (workPtr + 792#64) p1' p2' t1' t2' ga gb q r g ⋆
        array64 slotA xsA ⋆ (array64 slotB xsB ⋆ Rstk)) m4 := by
      rw [bnScrMem_eq_arith, ← hscrBase, hspA, hspB]
      have h1 : (array64 scrBase p1' ⋆ array64 (scrBase + 800#64) p2' ⋆
          array64 (scrBase + 1600#64) t1' ⋆ array64 (scrBase + 2400#64) t2' ⋆
          (array64 slotA hdrA ⋆ array64 (slotA + 24#64) numA ⋆ array64 (slotA + 408#64) denA) ⋆
          (array64 slotB hdrB ⋆ array64 (slotB + 24#64) numB ⋆ array64 (slotB + 408#64) denB) ⋆
          Rfix) m4 := by
        rw [hRmulOut, hRbody] at hm4; exact sep_cast hm4 (by ac_rfl)
      rw [hRfix] at h1; exact sep_cast h1 (by ac_rfl)
    apply frat_bn_reduce_call_wp hRed lhsSave p1' p2' t1' t2' ga gb q r g xsA
      (R := array64 slotB xsB ⋆ Rstk)
      (by dsimp only [Arg.val]; exact hrs)
      (by dsimp only [Arg.val]; exact hln100)
      (by dsimp only [Arg.val]; rw [hld_to]; exact hld_100)
      hxsAL hlhsL ⟨hp1'L', hp2'L', ht1'L', ht2'L, hgaL, hgbL, hqL, hrL, hgL⟩
      (by dsimp only [Arg.val]; exact hm4Red)
    intro rc xsA' m5 hxsA'L hrc hrcOk hm5
    rw [wp_ret]
    dsimp only [Arg.val] at hrcOk hm5
    have hj := bnStack_join_top2 stkPtr sp stkXs pre xsA' xsB post b a rest hsp2 hinv
      hpreDef hpostDef hxsA'L hxsBL
    dsimp only at hj
    rw [← hslotADef, ← hslotBDef] at hj
    have hm5Fin : (array64 stkPtr (pre ++ xsA' ++ xsB ++ post) ⋆
        array64 workPtr lhsSave ⋆ bnScrAny (workPtr + 792#64) ⋆ R) m5 := by
      rw [← hj.2.2]; rw [hRstk] at hm5; exact sep_cast hm5 (by ac_rfl)
    refine hQ rc _ m5 hj.1 hrc (fun h1 => hj.2.1 (a + b) ?_) hm5Fin
    have hslot' := (hrcOk h1).2
    rw [hld_to, ht1'V, hratEq] at hslot'
    exact hslot'
  refine wp_step_cmp_i64 .eq ?_; rw [wp_jnz]; constructor
  · intro hsEqB
    dsimp only [Arg.val, CmpOp.evalBits] at hsEqB
    have hsEq : xsA[0]! = xsB[0]! := of_decide_eq_true hsEqB
    apply frat_bn_add_call_wp hAdd p1' p2' t2 (R := RmulOut)
      (by dsimp only [Arg.val]; rw [hl1_to]; exact hp1'L'.symm ▸ hl1_100)
      (by dsimp only [Arg.val]; rw [hl2_to]; exact hp2'L'.symm ▸ hl2_100)
      (by dsimp only [Arg.val]; rw [hl1_to, hl2_to]; exact ht2L.symm ▸ max_add1_le100 hl1_96 hl2_96)
      (by dsimp only [Arg.val]; rw [hl1_to, hl2_to]
          exact lt_pow64_of_le100 (max_add1_le100 hl1_96 hl2_96))
      (by dsimp only [Arg.val]; rw [hscr99, ← hscrBase, hscr100, hscr300]
          exact sep_cast hm3S (by ac_rfl))
    intro t2' m4 ht2'L hlnLe ht2'V hm4
    rw [wp_jump]
    dsimp only [vals, Arg.val] at hlnLe ht2'V hm4 ⊢
    rw [hscr99, ← hscrBase, hscr100, hscr300] at hm4
    rw [hl1_to, hl2_to, hp1'V, hp2'V] at hlnLe ht2'V ⊢
    have hln100 : limbLenNat (nA * dB + nB * dA) ≤ 100 := ht2L ▸ hlnLe
    have hln_to : (BitVec.ofNat 64 (limbLenNat (nA * dB + nB * dA))).toNat =
        limbLenNat (nA * dB + nB * dA) := bv64_toNat_le100 hln100
    refine hFinish _ _ t2' m4 (ht2'L.trans ht2L) (hs1Inv.elim Or.inl (fun h => Or.inr h.1))
      (hln_to.symm ▸ hln100) ?_ (sep_cast hm4 (by ac_rfl))
    rw [hln_to, ht2'V, haEq', hbEq', ← hsEq, ratOfSigned_add hdAPos hdBPos]
    dsimp only [nA, dA, nB, dB]; simp
  · intro hsNeB
    dsimp only [Arg.val, CmpOp.evalBits] at hsNeB
    have hsNe : xsA[0]! ≠ xsB[0]! := of_decide_eq_false hsNeB
    have hsBeqF : ((xsA[0]! == 1#64) == (xsB[0]! == 1#64)) = false := by
      rcases hs1Inv with h1 | ⟨h1, _⟩ <;> rcases hs2Inv with h2 | ⟨h2, _⟩
      · exact absurd (h1.trans h2.symm) hsNe
      · rw [h1, h2]; rfl
      · rw [h1, h2]; rfl
      · exact absurd (h1.trans h2.symm) hsNe
    intro ⟨Jadd2, ⟨⟩⟩ ⟨hJadd2, _⟩
    dsimp only
    have hFinish2 : ∀ (ln rs : BitVec 64) (t2' : List (BitVec 64)) (m4 : Mem 64),
        t2'.length = 100 → (rs = 0#64 ∨ rs = 1#64) → ln.toNat ≤ 100 →
        ratOfSigned (rs == 1#64) (limbsVal (t2'.take ln.toNat)) (dA * dB) = a + b →
        (array64 scrBase p1' ⋆ array64 (scrBase + 800#64) p2' ⋆
          array64 (scrBase + 2400#64) t2' ⋆ RmulOut) m4 →
        Jadd2 (ln, rs, ()) m4 := by
      intro ln rs t2' m4 ht2'L hrs hln100 hratEq hm4
      apply hJadd2 (ln, rs, ()) m4
      rw [wp_jump]
      exact hFinish ln rs t2' m4 ht2'L hrs hln100 hratEq hm4
    apply frat_bn_cmp_call_wp hCmp p1' p2' (R := array64 (scrBase + 2400#64) t2 ⋆ RmulOut)
      (by dsimp only [Arg.val]; rw [hl1_to]; exact hp1'L'.symm ▸ hl1_100)
      (by dsimp only [Arg.val]; rw [hl2_to]; exact hp2'L'.symm ▸ hl2_100)
      (by dsimp only [Arg.val]; rw [hscr99, ← hscrBase, hscr100]; exact sep_cast hm3S (by ac_rfl))
    refine wp_step_sext32_64 ?_; refine wp_step_cmp_i64 .sge ?_; rw [wp_jnz]; constructor
    · intro hgeB
      dsimp only [Arg.val] at hgeB
      rw [show BitVec.signExtend 64 (0 : BitVec 32) = 0#64 by decide,
        hl1_to, hl2_to, hp1'V, hp2'V] at hgeB
      have hle : nB * dA ≤ nA * dB := (cmpResult64_sge_zero_iff _ _).1 hgeB
      apply frat_bn_sub_call_wp hSub p1' p2' t2 (R := RmulOut)
        (by dsimp only [Arg.val]; rw [hl1_to]; exact hp1'L'.symm ▸ hl1_100)
        (by dsimp only [Arg.val]; rw [hl2_to]; exact hp2'L'.symm ▸ hl2_100)
        (by dsimp only [Arg.val]; rw [hl1_to]; exact ht2L.symm ▸ hl1_100)
        (by dsimp only [Arg.val]; rw [hl1_to, hl2_to, hp1'V, hp2'V]; exact hle)
        (by dsimp only [Arg.val]; rw [hscr99, ← hscrBase, hscr100, hscr300]
            exact sep_cast hm3S (by ac_rfl))
      intro t2' m4 ht2'L hlnLe ht2'V hm4
      rw [wp_jump]
      dsimp only [vals, Arg.val] at hlnLe ht2'V hm4 ⊢
      rw [hscr99, ← hscrBase, hscr100, hscr300] at hm4
      rw [hl1_to, hl2_to, hp1'V, hp2'V] at hlnLe ht2'V ⊢
      have hln100 : limbLenNat (nA * dB - nB * dA) ≤ 100 := ht2L ▸ hlnLe
      have hln_to : (BitVec.ofNat 64 (limbLenNat (nA * dB - nB * dA))).toNat =
          limbLenNat (nA * dB - nB * dA) := bv64_toNat_le100 hln100
      refine hFinish2 _ _ t2' m4 (ht2'L.trans ht2L) (hs1Inv.elim Or.inl (fun h => Or.inr h.1))
        (hln_to.symm ▸ hln100) ?_ (sep_cast hm4 (by ac_rfl))
      rw [hln_to, ht2'V, haEq', hbEq', ratOfSigned_add hdAPos hdBPos, hsBeqF]
      change ratOfSigned (xsA[0]! == 1#64) (nA * dB - nB * dA) (dA * dB) = _
      simp only [Bool.false_eq_true, ↓reduceIte, hle]
      by_cases heqP : nA * dB = nB * dA
      · simp [heqP, ratOfSigned_zero_num]
      · simp [beq_false_of_ne heqP]
    · intro hltB
      dsimp only [Arg.val] at hltB
      rw [show BitVec.signExtend 64 (0 : BitVec 32) = 0#64 by decide,
        hl1_to, hl2_to, hp1'V, hp2'V] at hltB
      have hlt : nA * dB < nB * dA := (cmpResult64_sge_zero_iff _ _).2 hltB
      apply frat_bn_sub_call_wp hSub p2' p1' t2 (R := RmulOut)
        (by dsimp only [Arg.val]; rw [hl2_to]; exact hp2'L'.symm ▸ hl2_100)
        (by dsimp only [Arg.val]; rw [hl1_to]; exact hp1'L'.symm ▸ hl1_100)
        (by dsimp only [Arg.val]; rw [hl2_to]; exact ht2L.symm ▸ hl2_100)
        (by dsimp only [Arg.val]; rw [hl1_to, hl2_to, hp1'V, hp2'V]; exact Nat.le_of_lt hlt)
        (by dsimp only [Arg.val]; rw [hscr99, ← hscrBase, hscr100, hscr300]
            exact sep_cast hm3S (by ac_rfl))
      intro t2' m4 ht2'L hlnLe ht2'V hm4
      rw [wp_jump]
      dsimp only [vals, Arg.val] at hlnLe ht2'V hm4 ⊢
      rw [hscr99, ← hscrBase, hscr100, hscr300] at hm4
      rw [hl1_to, hl2_to, hp1'V, hp2'V] at hlnLe ht2'V ⊢
      have hln100 : limbLenNat (nB * dA - nA * dB) ≤ 100 := ht2L ▸ hlnLe
      have hln_to : (BitVec.ofNat 64 (limbLenNat (nB * dA - nA * dB))).toNat =
          limbLenNat (nB * dA - nA * dB) := bv64_toNat_le100 hln100
      refine hFinish2 _ _ t2' m4 (ht2'L.trans ht2L) (hs2Inv.elim Or.inl (fun h => Or.inr h.1))
        (hln_to.symm ▸ hln100) ?_ (sep_cast hm4 (by ac_rfl))
      rw [hln_to, ht2'V, haEq', hbEq', ratOfSigned_add hdAPos hdBPos, hsBeqF]
      change ratOfSigned (xsB[0]! == 1#64) (nB * dA - nA * dB) (dA * dB) = _
      have hnle : ¬ (nB * dA ≤ nA * dB) := Nat.not_le.mpr hlt
      simp [hnle]

/-! ## 3. `frat_bn_mul_wp` -/

private theorem bv64_xor_sign {s1 s2 : BitVec 64}
    (h1 : s1 = 0#64 ∨ s1 = 1#64) (h2 : s2 = 0#64 ∨ s2 = 1#64) :
    ((s1 ^^^ s2) = 0#64 ∨ (s1 ^^^ s2) = 1#64) ∧
    (((s1 ^^^ s2) == 1#64) = ((s1 == 1#64) != (s2 == 1#64))) := by
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> decide

public theorem frat_bn_mul_wp (Γ : Env)
    (hMul : Γ.Has "bn_mul" bnMulSpec)
    (hRed : Γ.Has "frat_bn_reduce_and_store" fratBnReduceAndStoreSpec) :
    ∀ xs m Q X, fratBnMulSpec xs m Q X →
      Func.wp Γ frat_bn_mul.body xs m Q X := by
  rintro ⟨(stkPtr : BitVec 64), (sp : BitVec 64), (workPtr : BitVec 64), ⟨⟩⟩ m Q X
    ⟨stkXs, lhsSave, rstk, b, a, rest, R, hsp2, hrstk, hinv, hlhsL, hm, hQ⟩
  subst hrstk
  obtain ⟨pre, xsA, xsB, post, _, hpreDef, hpostDef, _, hxsAL, hxsBL, _,
    hslotA, hslotB, hstkSplit⟩ := bnStack_split_top2 stkPtr sp stkXs b a rest hsp2 hinv
  obtain ⟨slotA, hslotADef⟩ :
      ∃ x : BitVec 64, x = stkPtr + (8 : BitVec 64) * ((99 : BitVec 64) * (sp - 2#64)) := ⟨_, rfl⟩
  obtain ⟨slotB, hslotBDef⟩ :
      ∃ x : BitVec 64, x = stkPtr + (8 : BitVec 64) * ((99 : BitVec 64) * (sp - 1#64)) := ⟨_, rfl⟩
  obtain ⟨scrBase, hscrBase⟩ : ∃ x : BitVec 64, x = workPtr + 792#64 := ⟨_, rfl⟩
  rw [← hslotADef, ← hslotBDef] at hstkSplit
  rcases hslotA with ⟨_, hn1Le, _, hd1Le, _, _, hs1Inv, hd1Pos, haEq⟩
  rcases hslotB with ⟨_, hn2Le, _, hd2Le, _, _, hs2Inv, hd2Pos, hbEq⟩
  obtain ⟨hdrA, numA, denA, _, _, _, hhdrAL, hnumAL, hdenAL, hgA0, hgA1, hgA2,
    hnumATk, hdenATk, hspA⟩ := bnSlot_split3 slotA xsA hxsAL
  obtain ⟨hdrB, numB, denB, _, _, _, hhdrBL, hnumBL, hdenBL, hgB0, hgB1, hgB2,
    hnumBTk, hdenBTk, hspB⟩ := bnSlot_split3 slotB xsB hxsBL
  obtain ⟨Rstk, hRstk⟩ : ∃ P : Mem 64 → Prop,
      P = (array64 stkPtr pre ⋆
        array64 (stkPtr + BitVec.ofNat 64 (8 * (99 * sp.toNat))) post ⋆ R) := ⟨_, rfl⟩
  obtain ⟨Rwork, hRwork⟩ : ∃ P : Mem 64 → Prop,
      P = (array64 workPtr lhsSave ⋆ bnScrAny scrBase ⋆ Rstk) := ⟨_, rfl⟩
  have hmBase : (array64 slotA hdrA ⋆ array64 (slotA + 24#64) numA ⋆
      array64 (slotA + 408#64) denA ⋆ array64 slotB hdrB ⋆ array64 (slotB + 24#64) numB ⋆
      array64 (slotB + 408#64) denB ⋆ Rwork) m := by
    rw [hstkSplit, hspA, hspB] at hm
    rw [hRwork, hRstk, hscrBase]; exact sep_cast hm (by ac_rfl)
  clear hm
  have hmHdrA : (array64 slotA hdrA ⋆
      (array64 (slotA + 24#64) numA ⋆ array64 (slotA + 408#64) denA ⋆
        array64 slotB hdrB ⋆ array64 (slotB + 24#64) numB ⋆
        array64 (slotB + 408#64) denB ⋆ Rwork)) m := sep_cast hmBase (by ac_rfl)
  have hmHdrB : (array64 slotB hdrB ⋆
      (array64 slotA hdrA ⋆ array64 (slotA + 24#64) numA ⋆ array64 (slotA + 408#64) denA ⋆
        array64 (slotB + 24#64) numB ⋆ array64 (slotB + 408#64) denB ⋆ Rwork)) m :=
    sep_cast hmBase (by ac_rfl)
  dsimp only [Func.wp, frat_bn_mul, frat_bn_mul_body]
  refine wp_step_sub_i64 ?_; refine wp_step_mul_i64 ?_; refine wp_step_mul_i64 ?_
  refine wp_step_add_i64 ?_
  refine wp_step_sub_i64 ?_; refine wp_step_mul_i64 ?_; refine wp_step_mul_i64 ?_
  refine wp_step_add_i64 ?_
  dsimp only [Arg.val]
  rw [show stkPtr + (8 : BitVec 64) * ((99 : BitVec 64) * (sp - 2)) = slotA from hslotADef.symm,
      show stkPtr + (8 : BitVec 64) * ((99 : BitVec 64) * (sp - 1)) = slotB from hslotBDef.symm]
  refine wp_load_hdr3 hhdrAL hmHdrA ?_
  refine wp_load_hdr3 hhdrBL hmHdrB ?_
  rw [hgA0, hgA1, hgA2, hgB0, hgB1, hgB2]
  t_wp_unfold
  let nA := limbsVal (numA.take xsA[1]!.toNat)
  let dA := limbsVal (denA.take xsA[2]!.toNat)
  let nB := limbsVal (numB.take xsB[1]!.toNat)
  let dB := limbsVal (denB.take xsB[2]!.toNat)
  have haEq' : a = ratOfSigned (xsA[0]! == 1#64) nA dA := by
    dsimp only [nA, dA]; rw [hnumATk _ hn1Le, hdenATk _ hd1Le]; exact haEq
  have hbEq' : b = ratOfSigned (xsB[0]! == 1#64) nB dB := by
    dsimp only [nB, dB]; rw [hnumBTk _ hn2Le, hdenBTk _ hd2Le]; exact hbEq
  intro ⟨Jzero, ⟨⟩⟩ ⟨hJzero, _⟩
  dsimp only
  have hZeroBranch : (xsA[1]! = 0#64 ∨ xsB[1]! = 0#64) → Jzero () m := by
    intro hzero
    apply hJzero () m
    obtain ⟨Rzero, hRzero⟩ : ∃ P : Mem 64 → Prop,
        P = (array64 slotB xsB ⋆ Rwork) := ⟨_, rfl⟩
    have hmZ : (array64 slotA hdrA ⋆
        (array64 (slotA + 24#64) numA ⋆ array64 (slotA + 408#64) denA ⋆ Rzero)) m := by
      rw [hRzero, hspB]; exact sep_cast hmBase (by ac_rfl)
    refine wp_store_hdr3 hhdrAL hmZ ?_
    intro m3 hm3
    have hm3Den : (array64 (slotA + 408#64) denA ⋆
        (array64 slotA [0#64, 0#64, 1#64] ⋆ array64 (slotA + 24#64) numA ⋆ Rzero)) m3 :=
      sep_cast hm3 (by dsimp only [Arg.val] at hm3; ac_rfl)
    refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
    refine wp_store_array64 (i := 0)
      (by dsimp only [Arg.val]; rw [BitVec.add_zero]; congr 1)
      (hdenAL ▸ (by decide : 0 < 48)) hm3Den ?_
    intro m4 hm4
    rw [wp_ret]
    dsimp only [Arg.val] at hm4
    let denA1 := denA.set 0 1#64
    have hdenA1L : denA1.length = 48 := by rw [List.length_set, hdenAL]
    let xsA' := [0#64, 0#64, 1#64] ++ numA ++ denA1
    have hjA := bnSlot_join3 slotA [0#64, 0#64, 1#64] numA denA1 rfl hnumAL hdenA1L
    have hjS := bnStack_join_top2 stkPtr sp stkXs pre xsA' xsB post b a rest hsp2 hinv
      hpreDef hpostDef hjA.1 hxsBL
    dsimp only at hjS
    rw [← hslotADef, ← hslotBDef] at hjS
    have hm4Fin : (array64 stkPtr (pre ++ xsA' ++ xsB ++ post) ⋆
        array64 workPtr lhsSave ⋆ bnScrAny (workPtr + 792#64) ⋆ R) m4 := by
      rw [← hjS.2.2, ← hjA.2]
      rw [hRzero, hRwork, hRstk, hscrBase] at hm4
      exact sep_cast hm4 (by ac_rfl)
    refine hQ 1#64 _ m4 hjS.1 (Or.inr rfl) (fun _ => hjS.2.1 (a * b) ?_) hm4Fin
    have hab0 : a * b = 0 := by
      rcases hzero with h1 | h2
      · have ha0 : a = 0 := by
          rw [haEq, h1, BitVec.toNat_zero,
            show xsA.extract 3 3 = [] by simp [List.extract_eq_take_drop],
            limbsVal_nil, ratOfSigned_zero_num]
        rw [ha0]; simp
      · have hb0 : b = 0 := by
          rw [hbEq, h2, BitVec.toNat_zero,
            show xsB.extract 3 3 = [] by simp [List.extract_eq_take_drop],
            limbsVal_nil, ratOfSigned_zero_num]
        rw [hb0]; simp
    rw [hab0]
    exact bnSlotInv_zero hnumAL hdenA1L (by
      dsimp only [denA1]
      rw [getElem!_pos _ 0 (by rw [List.length_set, hdenAL]; decide),
        List.getElem_set, ite_eq_left rfl])
  refine wp_step_cmp_i64 .eq ?_; rw [wp_jnz]; constructor
  · intro hn1B; rw [wp_jump]; dsimp only [Arg.val, CmpOp.evalBits] at hn1B
    exact hZeroBranch (Or.inl (of_decide_eq_true hn1B))
  · intro _
    refine wp_step_cmp_i64 .eq ?_; rw [wp_jnz]; constructor
    · intro hn2B; rw [wp_jump]; dsimp only [Arg.val, CmpOp.evalBits] at hn2B
      exact hZeroBranch (Or.inr (of_decide_eq_true hn2B))
    · intro _
      have hmUnpack : (bnScrAny scrBase ⋆
          (array64 slotA hdrA ⋆ array64 (slotA + 24#64) numA ⋆ array64 (slotA + 408#64) denA ⋆
            array64 slotB hdrB ⋆ array64 (slotB + 24#64) numB ⋆ array64 (slotB + 408#64) denB ⋆
            array64 workPtr lhsSave ⋆ Rstk)) m := by
        rw [hRwork] at hmBase; exact sep_cast hmBase (by ac_rfl)
      obtain ⟨p1, p2, t1, t2, ga, gb, q, r, g,
        ⟨hp1L, hp2L, ht1L, ht2L, hgaL, hgbL, hqL, hrL, hgL⟩, hm0⟩ := unpack_bnScrAny hmUnpack
      obtain ⟨RmulFix, hRmulFix⟩ : ∃ P : Mem 64 → Prop,
          P = (array64 scrBase p1 ⋆ array64 (scrBase + 800#64) p2 ⋆
            bnGcdScrMem scrBase ga gb q r g ⋆ array64 slotA hdrA ⋆ array64 slotB hdrB ⋆
            array64 workPtr lhsSave ⋆ Rstk) := ⟨_, rfl⟩
      have hmM : (array64 (slotA + 24#64) numA ⋆ array64 (slotA + 408#64) denA ⋆
          array64 (slotB + 24#64) numB ⋆ array64 (slotB + 408#64) denB ⋆
          array64 (scrBase + 1600#64) t1 ⋆ array64 (scrBase + 2400#64) t2 ⋆ RmulFix) m := by
        rw [bnScrMem_eq_arith] at hm0
        rw [hRmulFix]; exact sep_cast hm0 (by ac_rfl)
      have hscr99 : (8 : BitVec 64) * 99 = 792#64 := by decide
      have hscr200 : (8 : BitVec 64) * 200 = 1600#64 := by decide
      have hscr300 : (8 : BitVec 64) * 300 = 2400#64 := by decide
      t_wp_unfold
      apply frat_bn_mul_call_wp hMul numA numB t2
        (R := array64 (slotA + 408#64) denA ⋆ array64 (slotB + 408#64) denB ⋆
          array64 (scrBase + 1600#64) t1 ⋆ RmulFix)
        (by dsimp only [Arg.val]; exact hnumAL.symm ▸ hn1Le)
        (by dsimp only [Arg.val]; exact hnumBL.symm ▸ hn2Le)
        (by dsimp only [Arg.val]; exact ht2L.symm ▸ le48_add_le100 hn1Le hn2Le)
        (by dsimp only [Arg.val]; exact lt_pow64_of_le100 (le48_add_le100 hn1Le hn2Le))
        (by dsimp only [Arg.val]; rw [hscr99, ← hscrBase, hscr300]
            change (array64 (slotA + 24#64) numA ⋆ array64 (slotB + 24#64) numB ⋆
              array64 (scrBase + 2400#64) t2 ⋆ _) m
            exact sep_cast hmM (by ac_rfl))
      intro t2' m1 ht2'L hlnLe ht2'V hm1
      dsimp only [Arg.val] at hlnLe ht2'V hm1 ⊢
      rw [hscr99, ← hscrBase, hscr300] at hm1
      change (array64 (slotA + 24#64) numA ⋆ array64 (slotB + 24#64) numB ⋆
        array64 (scrBase + 2400#64) t2' ⋆ _) m1 at hm1
      have ht2'L' : t2'.length = 100 := ht2'L.trans ht2L
      have hln100 : limbLenNat (nA * nB) ≤ 100 := ht2L ▸ hlnLe
      have hln_to : (BitVec.ofNat 64 (limbLenNat (nA * nB))).toNat = limbLenNat (nA * nB) :=
        bv64_toNat_le100 hln100
      t_wp_unfold
      apply frat_bn_mul_call_wp hMul denA denB t1
        (R := array64 (slotA + 24#64) numA ⋆ array64 (slotB + 24#64) numB ⋆
          array64 (scrBase + 2400#64) t2' ⋆ RmulFix)
        (by dsimp only [Arg.val]; exact hdenAL.symm ▸ hd1Le)
        (by dsimp only [Arg.val]; exact hdenBL.symm ▸ hd2Le)
        (by dsimp only [Arg.val]; exact ht1L.symm ▸ le48_add_le100 hd1Le hd2Le)
        (by dsimp only [Arg.val]; exact lt_pow64_of_le100 (le48_add_le100 hd1Le hd2Le))
        (by dsimp only [Arg.val]; rw [hscr99, ← hscrBase, hscr200]
            change (array64 (slotA + 408#64) denA ⋆ array64 (slotB + 408#64) denB ⋆
              array64 (scrBase + 1600#64) t1 ⋆ _) m1
            exact sep_cast hm1 (by ac_rfl))
      intro t1' m2 ht1'L hldLe ht1'V hm2
      dsimp only [Arg.val] at hldLe ht1'V hm2 ⊢
      rw [hscr99, ← hscrBase, hscr200] at hm2
      change (array64 (slotA + 408#64) denA ⋆ array64 (slotB + 408#64) denB ⋆
        array64 (scrBase + 1600#64) t1' ⋆ _) m2 at hm2
      have ht1'L' : t1'.length = 100 := ht1'L.trans ht1L
      have hld100 : limbLenNat (dA * dB) ≤ 100 := ht1L ▸ hldLe
      have hld_to : (BitVec.ofNat 64 (limbLenNat (dA * dB))).toNat = limbLenNat (dA * dB) :=
        bv64_toNat_le100 hld100
      t_wp_unfold
      have hxor := bv64_xor_sign
        (hs1Inv.elim Or.inl (fun h => Or.inr h.1))
        (hs2Inv.elim Or.inl (fun h => Or.inr h.1))
      have hm2Red : (array64 workPtr lhsSave ⋆
          bnScrMem (workPtr + 792#64) p1 p2 t1' t2' ga gb q r g ⋆
          array64 slotA xsA ⋆ (array64 slotB xsB ⋆ Rstk)) m2 := by
        rw [bnScrMem_eq_arith, ← hscrBase, hspA, hspB]
        rw [hRmulFix] at hm2; exact sep_cast hm2 (by ac_rfl)
      apply frat_bn_reduce_call_wp hRed lhsSave p1 p2 t1' t2' ga gb q r g xsA
        (R := array64 slotB xsB ⋆ Rstk)
        (by dsimp only [Arg.val]; exact hxor.1)
        (by dsimp only [Arg.val]; rw [hln_to]; exact hln100)
        (by dsimp only [Arg.val]; rw [hld_to]; exact hld100)
        hxsAL hlhsL ⟨hp1L, hp2L, ht1'L', ht2'L', hgaL, hgbL, hqL, hrL, hgL⟩
        (by dsimp only [Arg.val]; exact hm2Red)
      intro rc xsA' m3 hxsA'L hrc hrcOk hm3
      rw [wp_ret]
      dsimp only [Arg.val] at hrcOk hm3
      have hjS := bnStack_join_top2 stkPtr sp stkXs pre xsA' xsB post b a rest hsp2 hinv
        hpreDef hpostDef hxsA'L hxsBL
      dsimp only at hjS
      rw [← hslotADef, ← hslotBDef] at hjS
      have hm3Fin : (array64 stkPtr (pre ++ xsA' ++ xsB ++ post) ⋆
          array64 workPtr lhsSave ⋆ bnScrAny (workPtr + 792#64) ⋆ R) m3 := by
        rw [← hjS.2.2]; rw [hRstk] at hm3; exact sep_cast hm3 (by ac_rfl)
      refine hQ rc _ m3 hjS.1 hrc (fun h1 => hjS.2.1 (a * b) ?_) hm3Fin
      have hslot' := (hrcOk h1).2
      have hdAPos : 0 < dA := by dsimp only [dA]; rw [hdenATk _ hd1Le]; exact hd1Pos
      have hdBPos : 0 < dB := by dsimp only [dB]; rw [hdenBTk _ hd2Le]; exact hd2Pos
      rw [hln_to, hld_to, ht2'V, ht1'V, hxor.2,
        ← ratOfSigned_mul hdAPos hdBPos, ← haEq', ← hbEq'] at hslot'
      exact hslot'

/-! ## 4. `frat_bn_pow_wp` -/

private theorem nat_pow_sq_pow (x : Nat) : ∀ k : Nat, (x * x) ^ k = x ^ (2 * k)
  | 0 => rfl
  | k + 1 => by
    rw [Nat.pow_succ, nat_pow_sq_pow x k, Nat.mul_add, Nat.mul_one,
      Nat.pow_succ, Nat.pow_succ, ← Nat.mul_assoc]

private theorem nat_pow_odd_step {acc base e target : Nat}
    (h : acc * base ^ e = target) (hodd : e % 2 = 1) :
    (acc * base) * base ^ (2 * (e / 2)) = target := by
  have he : e = 2 * (e / 2) + 1 := by rw [← hodd, Nat.div_add_mod]
  rw [Nat.mul_assoc, Nat.mul_comm base _, ← Nat.pow_succ, Nat.succ_eq_add_one, ← he]; exact h

private theorem nat_pow_even_step {acc base e target : Nat}
    (h : acc * base ^ e = target) (heven : e % 2 = 0) :
    acc * base ^ (2 * (e / 2)) = target := by
  have he : e = 2 * (e / 2) := by rw [← Nat.add_zero (2 * (e / 2)), ← heven, Nat.div_add_mod]
  rw [← he]; exact h

private theorem frat_bn_pow_sq_step_wp {Γ : Env}
    (hCopy : Γ.Has "bn_copy" bnCopySpec)
    (hMul : Γ.Has "bn_mul" bnMulSpec)
    {Q : Post [i64]} {X : XPost}
    {dstPtr rPtr qPtr aLen : BitVec 64}
    {dst r q : List (BitVec 64)} {aVal : Nat}
    {R : Mem 64 → Prop} {m0 : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hdstL : dst.length = 100) (hrL : r.length = 100) (hqL : q.length = 100)
    (haLen : aLen.toNat ≤ 48) (hdstV : limbsVal (dst.take aLen.toNat) = aVal)
    (hm0 : (array64 dstPtr dst ⋆ array64 qPtr q ⋆ array64 rPtr r ⋆ R) m0)
    (hErr : ∀ q' r' mE, q'.length = 100 → r'.length = 100 →
      (array64 dstPtr dst ⋆ array64 qPtr q' ⋆ array64 rPtr r' ⋆ R) mE → Q (0#64, ()) mE)
    (hk : ∀ (prodLen : BitVec 64) dst' q' r' m',
      dst'.length = 100 → q'.length = 100 → r'.length = 100 →
      prodLen.toNat = limbLenNat (aVal * aVal) → prodLen.toNat ≤ 48 →
      limbsVal (dst'.take prodLen.toNat) = aVal * aVal →
      (array64 dstPtr dst' ⋆ array64 qPtr q' ⋆ array64 rPtr r' ⋆ R) m' →
      wp Γ Q X (k (prodLen, ())) m') :
    wp Γ Q X
      (Expr.call (as := [i64, i64, i64]) (bs := []) "bn_copy"
        (Arg.var rPtr, Arg.var dstPtr, Arg.var aLen, ()) fun _ =>
       Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "bn_mul"
        (Arg.var dstPtr, Arg.var aLen, Arg.var rPtr, Arg.var aLen, Arg.var qPtr, ()) fun psq =>
       Expr.let_ (op2 (.cmp .ugt i64 Ty.bool) (Arg.var psq.fst) (Arg.imm 48#64)) fun pb =>
       Expr.jnz (Arg.var pb.fst) (Expr.ret (Arg.imm 0#64, ()))
         (Expr.call (as := [i64, i64, i64]) (bs := []) "bn_copy"
           (Arg.var dstPtr, Arg.var qPtr, Arg.var psq.fst, ()) fun _ => k psq)) m0 := by
  have ha100 : aLen.toNat ≤ 100 := le100_of_le48 haLen
  apply frat_bn_copy_call_wp hCopy r dst (R := array64 qPtr q ⋆ R)
    (by dsimp only [Arg.val]; exact hrL.symm ▸ ha100)
    (by dsimp only [Arg.val]; exact hdstL.symm ▸ ha100)
    (by dsimp only [Arg.val]; exact sep_cast hm0 (by ac_rfl))
  intro m1 hm1
  dsimp only [Arg.val] at hm1
  obtain ⟨r', hr'Def⟩ : ∃ l, l = dst.take aLen.toNat ++ r.drop aLen.toNat := ⟨_, rfl⟩
  rw [← hr'Def] at hm1
  have hr'L : r'.length = 100 := by
    rw [hr'Def, list_take_drop_len (hdstL.symm ▸ ha100) (hrL.symm ▸ ha100), hrL]
  have hr'V : limbsVal (r'.take aLen.toNat) = aVal := by
    rw [hr'Def, list_take_drop_take (hdstL.symm ▸ ha100), hdstV]
  apply frat_bn_mul_call_wp hMul dst r' q (R := R)
    (by dsimp only [Arg.val]; exact hdstL.symm ▸ ha100)
    (by dsimp only [Arg.val]; exact hr'L.symm ▸ ha100)
    (by dsimp only [Arg.val]; exact hqL.symm ▸ le48_add_le100 haLen haLen)
    (by dsimp only [Arg.val]; exact lt_pow64_of_le100 (le48_add_le100 haLen haLen))
    (by dsimp only [Arg.val]; exact sep_cast hm1 (by ac_rfl))
  intro q' m2 hq'L hq'Bnd hq'V hm2
  dsimp only [Arg.val] at hq'Bnd hq'V hm2 ⊢
  rw [hdstV, hr'V] at hq'Bnd hq'V ⊢
  have hq'L' : q'.length = 100 := hq'L.trans hqL
  have hsq100 : limbLenNat (aVal * aVal) ≤ 100 := hqL ▸ hq'Bnd
  have hsq_to : (BitVec.ofNat 64 (limbLenNat (aVal * aVal))).toNat = limbLenNat (aVal * aVal) :=
    bv64_toNat_le100 hsq100
  refine wp_step_cmp_i64 .ugt ?_; rw [wp_jnz]; constructor
  · intro _; rw [wp_ret]
    exact hErr q' r' m2 hq'L' hr'L (sep_cast hm2 (by ac_rfl))
  · intro hsq48B
    dsimp only [Arg.val, CmpOp.evalBits, BitVec.ult] at hsq48B
    have hsq48 : limbLenNat (aVal * aVal) ≤ 48 := by
      have h := of_decide_eq_false hsq48B
      rw [hsq_to] at h; exact Nat.le_of_not_lt h
    apply frat_bn_copy_call_wp hCopy dst q' (R := array64 rPtr r' ⋆ R)
      (by dsimp only [Arg.val]; rw [hsq_to]; exact hdstL.symm ▸ hsq100)
      (by dsimp only [Arg.val]; rw [hsq_to]; exact hq'L'.symm ▸ hsq100)
      (by dsimp only [Arg.val]; exact sep_cast hm2 (by ac_rfl))
    intro m3 hm3
    dsimp only [Arg.val] at hm3
    rw [hsq_to] at hm3
    obtain ⟨dst', hdst'Def⟩ : ∃ l, l = q'.take (limbLenNat (aVal * aVal)) ++
        dst.drop (limbLenNat (aVal * aVal)) := ⟨_, rfl⟩
    rw [← hdst'Def] at hm3
    have hdst'L : dst'.length = 100 := by
      rw [hdst'Def, list_take_drop_len (hq'L'.symm ▸ hsq100) (hdstL.symm ▸ hsq100), hdstL]
    have hdst'V : limbsVal (dst'.take (limbLenNat (aVal * aVal))) = aVal * aVal := by
      rw [hdst'Def, list_take_drop_take (hq'L'.symm ▸ hsq100), hq'V]
    exact hk (BitVec.ofNat 64 (limbLenNat (aVal * aVal))) dst' q' r' m3
      hdst'L hq'L' hr'L hsq_to (hsq_to.symm ▸ hsq48) (hsq_to.symm ▸ hdst'V)
      (sep_cast hm3 (by ac_rfl))

private theorem frat_bn_pow_mul_step_wp {Γ : Env}
    (hCopy : Γ.Has "bn_copy" bnCopySpec)
    (hMul : Γ.Has "bn_mul" bnMulSpec)
    {Q : Post [i64]} {X : XPost}
    {dstPtr srcPtr rPtr qPtr aLen bLen : BitVec 64}
    {dst src r q : List (BitVec 64)} {aVal bVal : Nat}
    {R : Mem 64 → Prop} {m0 : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hdstL : dst.length = 100) (hsrcL : src.length = 100)
    (hrL : r.length = 100) (hqL : q.length = 100)
    (haLen : aLen.toNat ≤ 48) (hbLen : bLen.toNat ≤ 48)
    (hdstV : limbsVal (dst.take aLen.toNat) = aVal)
    (hsrcV : limbsVal (src.take bLen.toNat) = bVal)
    (hm0 : (array64 dstPtr dst ⋆ array64 srcPtr src ⋆
      array64 qPtr q ⋆ array64 rPtr r ⋆ R) m0)
    (hErr : ∀ q' r' mE, q'.length = 100 → r'.length = 100 →
      (array64 dstPtr dst ⋆ array64 srcPtr src ⋆
        array64 qPtr q' ⋆ array64 rPtr r' ⋆ R) mE → Q (0#64, ()) mE)
    (hk : ∀ (prodLen : BitVec 64) dst' q' r' m',
      dst'.length = 100 → q'.length = 100 → r'.length = 100 →
      prodLen.toNat = limbLenNat (aVal * bVal) → prodLen.toNat ≤ 48 →
      limbsVal (dst'.take prodLen.toNat) = aVal * bVal →
      (array64 dstPtr dst' ⋆ array64 srcPtr src ⋆
        array64 qPtr q' ⋆ array64 rPtr r' ⋆ R) m' →
      wp Γ Q X (k (prodLen, ())) m') :
    wp Γ Q X
      (Expr.call (as := [i64, i64, i64]) (bs := []) "bn_copy"
        (Arg.var rPtr, Arg.var dstPtr, Arg.var aLen, ()) fun _ =>
       Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "bn_mul"
        (Arg.var rPtr, Arg.var aLen, Arg.var srcPtr, Arg.var bLen, Arg.var qPtr, ()) fun pp =>
       Expr.let_ (op2 (.cmp .ugt i64 Ty.bool) (Arg.var pp.fst) (Arg.imm 48#64)) fun pb =>
       Expr.jnz (Arg.var pb.fst) (Expr.ret (Arg.imm 0#64, ()))
         (Expr.call (as := [i64, i64, i64]) (bs := []) "bn_copy"
           (Arg.var dstPtr, Arg.var qPtr, Arg.var pp.fst, ()) fun _ => k pp)) m0 := by
  have ha100 : aLen.toNat ≤ 100 := le100_of_le48 haLen
  have hb100 : bLen.toNat ≤ 100 := le100_of_le48 hbLen
  apply frat_bn_copy_call_wp hCopy r dst (R := array64 srcPtr src ⋆ array64 qPtr q ⋆ R)
    (by dsimp only [Arg.val]; exact hrL.symm ▸ ha100)
    (by dsimp only [Arg.val]; exact hdstL.symm ▸ ha100)
    (by dsimp only [Arg.val]; exact sep_cast hm0 (by ac_rfl))
  intro m1 hm1
  dsimp only [Arg.val] at hm1
  obtain ⟨r', hr'Def⟩ : ∃ l, l = dst.take aLen.toNat ++ r.drop aLen.toNat := ⟨_, rfl⟩
  rw [← hr'Def] at hm1
  have hr'L : r'.length = 100 := by
    rw [hr'Def, list_take_drop_len (hdstL.symm ▸ ha100) (hrL.symm ▸ ha100), hrL]
  have hr'V : limbsVal (r'.take aLen.toNat) = aVal := by
    rw [hr'Def, list_take_drop_take (hdstL.symm ▸ ha100), hdstV]
  apply frat_bn_mul_call_wp hMul r' src q (R := array64 dstPtr dst ⋆ R)
    (by dsimp only [Arg.val]; exact hr'L.symm ▸ ha100)
    (by dsimp only [Arg.val]; exact hsrcL.symm ▸ hb100)
    (by dsimp only [Arg.val]; exact hqL.symm ▸ le48_add_le100 haLen hbLen)
    (by dsimp only [Arg.val]; exact lt_pow64_of_le100 (le48_add_le100 haLen hbLen))
    (by dsimp only [Arg.val]; exact sep_cast hm1 (by ac_rfl))
  intro q' m2 hq'L hq'Bnd hq'V hm2
  dsimp only [Arg.val] at hq'Bnd hq'V hm2 ⊢
  rw [hr'V, hsrcV] at hq'Bnd hq'V ⊢
  have hq'L' : q'.length = 100 := hq'L.trans hqL
  have hp100 : limbLenNat (aVal * bVal) ≤ 100 := hqL ▸ hq'Bnd
  have hp_to : (BitVec.ofNat 64 (limbLenNat (aVal * bVal))).toNat = limbLenNat (aVal * bVal) :=
    bv64_toNat_le100 hp100
  refine wp_step_cmp_i64 .ugt ?_; rw [wp_jnz]; constructor
  · intro _; rw [wp_ret]
    exact hErr q' r' m2 hq'L' hr'L (sep_cast hm2 (by ac_rfl))
  · intro hp48B
    dsimp only [Arg.val, CmpOp.evalBits, BitVec.ult] at hp48B
    have hp48 : limbLenNat (aVal * bVal) ≤ 48 := by
      have h := of_decide_eq_false hp48B
      rw [hp_to] at h; exact Nat.le_of_not_lt h
    apply frat_bn_copy_call_wp hCopy dst q' (R := array64 srcPtr src ⋆ array64 rPtr r' ⋆ R)
      (by dsimp only [Arg.val]; rw [hp_to]; exact hdstL.symm ▸ hp100)
      (by dsimp only [Arg.val]; rw [hp_to]; exact hq'L'.symm ▸ hp100)
      (by dsimp only [Arg.val]; exact sep_cast hm2 (by ac_rfl))
    intro m3 hm3
    dsimp only [Arg.val] at hm3
    rw [hp_to] at hm3
    obtain ⟨dst', hdst'Def⟩ : ∃ l, l = q'.take (limbLenNat (aVal * bVal)) ++
        dst.drop (limbLenNat (aVal * bVal)) := ⟨_, rfl⟩
    rw [← hdst'Def] at hm3
    have hdst'L : dst'.length = 100 := by
      rw [hdst'Def, list_take_drop_len (hq'L'.symm ▸ hp100) (hdstL.symm ▸ hp100), hdstL]
    have hdst'V : limbsVal (dst'.take (limbLenNat (aVal * bVal))) = aVal * bVal := by
      rw [hdst'Def, list_take_drop_take (hq'L'.symm ▸ hp100), hq'V]
    exact hk (BitVec.ofNat 64 (limbLenNat (aVal * bVal))) dst' q' r' m3
      hdst'L hq'L' hr'L hp_to (hp_to.symm ▸ hp48) (hp_to.symm ▸ hdst'V)
      (sep_cast hm3 (by ac_rfl))

private theorem frat_bn_pow_loop_wp {Γ : Env}
    (hCopy : Γ.Has "bn_copy" bnCopySpec)
    (hMul : Γ.Has "bn_mul" bnMulSpec)
    (hRed : Γ.Has "frat_bn_reduce_and_store" fratBnReduceAndStoreSpec)
    {Q : Post [i64]} {X : XPost}
    {slotPtr exp0 workPtr rs bn0 bd0 : BitVec 64}
    {slotXs lhsSave p1Init p2Init t1Init t2Init ga gb q0 r0 g0 : List (BitVec 64)}
    {a : Rat} {R : Mem 64 → Prop} {mInit : Mem 64}
    {n0 d0 : Nat}
    (hslLen : slotXs.length = 99) (hlhsL : lhsSave.length = 99)
    (hrs : rs = 0#64 ∨ rs = 1#64)
    (hrsPow : a ^ exp0.toNat = ratOfSigned (rs == 1#64) (n0 ^ exp0.toNat) (d0 ^ exp0.toNat))
    (hp1L : p1Init.length = 100) (hp2L : p2Init.length = 100)
    (ht1L : t1Init.length = 100) (ht2L : t2Init.length = 100)
    (hgaL : ga.length = 100) (hgbL : gb.length = 100)
    (hqL : q0.length = 100) (hrL : r0.length = 100) (hgL : g0.length = 100)
    (hbn0Le : bn0.toNat ≤ 48) (hbd0Le : bd0.toNat ≤ 48)
    (hp1V : limbsVal (p1Init.take bn0.toNat) = n0)
    (hp2V : limbsVal (p2Init.take bd0.toNat) = d0)
    (ht2V : limbsVal (t2Init.take 1) = 1)
    (ht1V : limbsVal (t1Init.take 1) = 1)
    (hmInit : (array64 slotPtr slotXs ⋆ array64 workPtr lhsSave ⋆
      bnScrMem (workPtr + 792#64) p1Init p2Init t1Init t2Init ga gb q0 r0 g0 ⋆ R) mInit)
    (hQ : ∀ rc slotXs' m',
      slotXs'.length = 99 →
      (rc = 0#64 ∨ rc = 1#64) →
      (rc = 1#64 → BnSlotInv slotXs' (a ^ exp0.toNat)) →
      (array64 slotPtr slotXs' ⋆ array64 workPtr lhsSave ⋆
        bnScrAny (workPtr + 792#64) ⋆ R) m' →
      Q (rc, ()) m')
    {eLoop : Expr Val Cont [i64]}
    (heLoop : eLoop =
      let scrBase := workPtr + 792#64
      Expr.group
        (fun (Jloop : Tup Cont [[i64, i64, i64, i64, i64]]) =>
          Blocks.cons (fun (st : Tup Val [i64, i64, i64, i64, i64]) =>
            let expC := st.fst; let bnC := st.snd.fst; let bdC := st.snd.snd.fst
            let anC := st.snd.snd.snd.fst; let adC := st.snd.snd.snd.snd.fst
            Expr.let_ (op2 (.cmp .ugt i64 Ty.bool) (Arg.var expC) (Arg.imm 0#64)) fun pc =>
            Expr.jnz (Arg.var pc.fst)
              (Expr.group
                (fun _ => Blocks.cons (fun (pa : Tup Val [i64, i64]) =>
                  let an1 := pa.fst; let ad1 := pa.snd.fst
                  Expr.let_ (op1 (.sext 32 64) (Arg.imm 1#32)) fun psh =>
                  Expr.let_ (op2 (.lshr i64) (Arg.var expC) (Arg.var psh.fst)) fun pexp1 =>
                  Expr.group
                    (fun _ => Blocks.cons (fun (psq : Tup Val [i64, i64]) =>
                      Expr.jump Jloop.fst (Arg.var pexp1.fst, Arg.var psq.fst, Arg.var psq.snd.fst,
                        Arg.var an1, Arg.var ad1, ())) Blocks.nil)
                    fun Jsq =>
                    Expr.let_ (op2 (.cmp .ugt i64 Ty.bool) (Arg.var pexp1.fst) (Arg.imm 0#64))
                      fun pc2 =>
                    Expr.jnz (Arg.var pc2.fst)
                      (Expr.call (as := [i64, i64, i64]) (bs := []) "bn_copy"
                        (Arg.var (scrBase + 5600#64), Arg.var scrBase, Arg.var bnC, ()) fun _ =>
                      Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "bn_mul"
                        (Arg.var scrBase, Arg.var bnC, Arg.var (scrBase + 5600#64), Arg.var bnC,
                         Arg.var (scrBase + 4800#64), ()) fun psqn =>
                      Expr.let_ (op2 (.cmp .ugt i64 Ty.bool) (Arg.var psqn.fst) (Arg.imm 48#64))
                        fun pb3 =>
                      Expr.jnz (Arg.var pb3.fst) (Expr.ret (Arg.imm 0#64, ()))
                        (Expr.call (as := [i64, i64, i64]) (bs := []) "bn_copy"
                          (Arg.var scrBase, Arg.var (scrBase + 4800#64), Arg.var psqn.fst, ())
                          fun _ =>
                        Expr.call (as := [i64, i64, i64]) (bs := []) "bn_copy"
                          (Arg.var (scrBase + 5600#64), Arg.var (scrBase + 800#64), Arg.var bdC, ())
                          fun _ =>
                        Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "bn_mul"
                          (Arg.var (scrBase + 800#64), Arg.var bdC, Arg.var (scrBase + 5600#64),
                           Arg.var bdC, Arg.var (scrBase + 4800#64), ()) fun psqd =>
                        Expr.let_ (op2 (.cmp .ugt i64 Ty.bool) (Arg.var psqd.fst) (Arg.imm 48#64))
                          fun pb4 =>
                        Expr.jnz (Arg.var pb4.fst) (Expr.ret (Arg.imm 0#64, ()))
                          (Expr.call (as := [i64, i64, i64]) (bs := []) "bn_copy"
                            (Arg.var (scrBase + 800#64), Arg.var (scrBase + 4800#64),
                             Arg.var psqd.fst, ()) fun _ =>
                          Expr.jump Jsq.fst (Arg.var psqn.fst, Arg.var psqd.fst, ()))))
                      (Expr.jump Jsq.fst (Arg.var bnC, Arg.var bdC, ()))) Blocks.nil)
                fun Jodd =>
                Expr.let_ (op2 (.and i64) (Arg.var expC) (Arg.imm 1#64)) fun pand =>
                Expr.let_ (op2 (.cmp .ne i64 Ty.bool) (Arg.var pand.fst) (Arg.imm 0#64)) fun podd =>
                Expr.jnz (Arg.var podd.fst)
                  (Expr.call (as := [i64, i64, i64]) (bs := []) "bn_copy"
                    (Arg.var (scrBase + 5600#64), Arg.var (scrBase + 2400#64), Arg.var anC, ())
                    fun _ =>
                  Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "bn_mul"
                    (Arg.var (scrBase + 5600#64), Arg.var anC, Arg.var scrBase, Arg.var bnC,
                     Arg.var (scrBase + 4800#64), ()) fun ppn =>
                  Expr.let_ (op2 (.cmp .ugt i64 Ty.bool) (Arg.var ppn.fst) (Arg.imm 48#64))
                    fun pb1 =>
                  Expr.jnz (Arg.var pb1.fst) (Expr.ret (Arg.imm 0#64, ()))
                    (Expr.call (as := [i64, i64, i64]) (bs := []) "bn_copy"
                      (Arg.var (scrBase + 2400#64), Arg.var (scrBase + 4800#64),
                       Arg.var ppn.fst, ()) fun _ =>
                    Expr.call (as := [i64, i64, i64]) (bs := []) "bn_copy"
                      (Arg.var (scrBase + 5600#64), Arg.var (scrBase + 1600#64), Arg.var adC, ())
                      fun _ =>
                    Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "bn_mul"
                      (Arg.var (scrBase + 5600#64), Arg.var adC, Arg.var (scrBase + 800#64),
                       Arg.var bdC, Arg.var (scrBase + 4800#64), ()) fun ppd =>
                    Expr.let_ (op2 (.cmp .ugt i64 Ty.bool) (Arg.var ppd.fst) (Arg.imm 48#64))
                      fun pb2 =>
                    Expr.jnz (Arg.var pb2.fst) (Expr.ret (Arg.imm 0#64, ()))
                      (Expr.call (as := [i64, i64, i64]) (bs := []) "bn_copy"
                        (Arg.var (scrBase + 1600#64), Arg.var (scrBase + 4800#64), Arg.var ppd.fst,
                         ()) fun _ =>
                      Expr.jump Jodd.fst (Arg.var ppn.fst, Arg.var ppd.fst, ()))))
                  (Expr.jump Jodd.fst (Arg.var anC, Arg.var adC, ())))
              (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "frat_bn_reduce_and_store"
                (Arg.var rs, Arg.var anC, Arg.var adC, Arg.var slotPtr, Arg.var workPtr, ())
                fun prc => Expr.ret (Arg.var prc.fst, ()))) Blocks.nil)
        fun Jloop =>
        Expr.jump Jloop.fst (Arg.var exp0, Arg.var bn0, Arg.var bd0, Arg.imm 1#64, Arg.imm 1#64,
          ())) :
    wp Γ Q X eLoop mInit := by
  subst heLoop
  obtain ⟨scrBase, hscrBase⟩ : ∃ x : BitVec 64, x = workPtr + 792#64 := ⟨_, rfl⟩
  dsimp only
  rw [← hscrBase] at hmInit ⊢
  obtain ⟨Rgbg, hRgbg⟩ : ∃ P : Mem 64 → Prop,
      P = (array64 (scrBase + 3200#64) ga ⋆ array64 (scrBase + 4000#64) gb ⋆
        array64 (scrBase + 6400#64) g0) := ⟨_, rfl⟩
  obtain ⟨RpowFix, hRpowFix⟩ : ∃ P : Mem 64 → Prop,
      P = (array64 slotPtr slotXs ⋆ array64 workPtr lhsSave ⋆ Rgbg ⋆ R) := ⟨_, rfl⟩
  have hRetErr : ∀ (p1' p2' t1' t2' q' r' : List (BitVec 64)) (mE : Mem 64),
      p1'.length = 100 → p2'.length = 100 → t1'.length = 100 → t2'.length = 100 →
      q'.length = 100 → r'.length = 100 →
      (array64 scrBase p1' ⋆ array64 (scrBase + 800#64) p2' ⋆
        array64 (scrBase + 1600#64) t1' ⋆ array64 (scrBase + 2400#64) t2' ⋆
        array64 (scrBase + 4800#64) q' ⋆ array64 (scrBase + 5600#64) r' ⋆ RpowFix) mE →
      Q (0#64, ()) mE := by
    intro p1' p2' t1' t2' q' r' mE hp1' hp2' ht1' ht2' hq' hr' hmE
    have hmScr : (bnScrMem scrBase p1' p2' t1' t2' ga gb q' r' g0 ⋆
        (array64 slotPtr slotXs ⋆ array64 workPtr lhsSave ⋆ R)) mE := by
      rw [bnScrMem_eq_pow, ← hRgbg]; rw [hRpowFix] at hmE; exact sep_cast hmE (by ac_rfl)
    have hmAny := bnScr_to_any ⟨hp1', hp2', ht1', ht2', hgaL, hgbL, hq', hr', hgL⟩ hmScr
    refine hQ 0#64 slotXs mE hslLen (Or.inl rfl) (by simp) ?_
    rw [← hscrBase]; exact sep_cast hmAny (by ac_rfl)
  let Inv : Nat → Tup Val [i64, i64, i64, i64, i64] → Mem 64 → Prop :=
    fun eNat ⟨expC, bnC, bdC, anC, adC, ⟨⟩⟩ mL =>
      ∃ (accN accD baseN baseD : Nat) (p1C p2C t1C t2C qC rC : List (BitVec 64)),
        eNat = expC.toNat ∧ p1C.length = 100 ∧ p2C.length = 100 ∧ t1C.length = 100 ∧
        t2C.length = 100 ∧ qC.length = 100 ∧ rC.length = 100 ∧
        bnC.toNat ≤ 48 ∧ bdC.toNat ≤ 48 ∧ anC.toNat ≤ 48 ∧ adC.toNat ≤ 48 ∧
        limbsVal (p1C.take bnC.toNat) = baseN ∧ limbsVal (p2C.take bdC.toNat) = baseD ∧
        limbsVal (t2C.take anC.toNat) = accN ∧ limbsVal (t1C.take adC.toNat) = accD ∧
        accN * baseN ^ expC.toNat = n0 ^ exp0.toNat ∧
        accD * baseD ^ expC.toNat = d0 ^ exp0.toNat ∧
        (array64 scrBase p1C ⋆ array64 (scrBase + 800#64) p2C ⋆
          array64 (scrBase + 1600#64) t1C ⋆ array64 (scrBase + 2400#64) t2C ⋆
          array64 (scrBase + 4800#64) qC ⋆ array64 (scrBase + 5600#64) rC ⋆ RpowFix) mL
  refine wp_loop_group Inv ?_ ?_
  · rintro Jloop eNat ⟨expC, bnC, bdC, anC, adC, ⟨⟩⟩ mL hIH
      ⟨accN, accD, baseN, baseD, p1C, p2C, t1C, t2C, qC, rC,
        heEq, hp1CL, hp2CL, ht1CL, ht2CL, hqCL, hrCL,
        hbnLe, hbdLe, hanLe, hadLe, hp1CV, hp2CV, ht2CV, ht1CV, hpowN, hpowD, hmL⟩
    dsimp only [Blocks.get_here]
    refine wp_step_cmp_i64 .ugt ?_; rw [wp_jnz]; constructor
    · intro hexpPosB
      dsimp only [Arg.val, CmpOp.evalBits, BitVec.ult] at hexpPosB
      have hexpPos : 0 < expC.toNat := of_decide_eq_true hexpPosB
      intro ⟨Jodd, ⟨⟩⟩ ⟨hJodd, _⟩
      dsimp only
      have hAfterOdd : ∀ (an1 ad1 : BitVec 64) (accN1 accD1 : Nat)
          (t1_1 t2_1 q_1 r_1 : List (BitVec 64)) (m1 : Mem 64),
          t1_1.length = 100 → t2_1.length = 100 → q_1.length = 100 → r_1.length = 100 →
          an1.toNat ≤ 48 → ad1.toNat ≤ 48 →
          limbsVal (t2_1.take an1.toNat) = accN1 →
          limbsVal (t1_1.take ad1.toNat) = accD1 →
          accN1 * baseN ^ (2 * (expC.toNat / 2)) = n0 ^ exp0.toNat →
          accD1 * baseD ^ (2 * (expC.toNat / 2)) = d0 ^ exp0.toNat →
          (array64 scrBase p1C ⋆ array64 (scrBase + 800#64) p2C ⋆
            array64 (scrBase + 1600#64) t1_1 ⋆ array64 (scrBase + 2400#64) t2_1 ⋆
            array64 (scrBase + 4800#64) q_1 ⋆ array64 (scrBase + 5600#64) r_1 ⋆ RpowFix) m1 →
          Jodd (an1, ad1, ()) m1 := by
        intro an1 ad1 accN1 accD1 t1_1 t2_1 q_1 r_1 m1
          ht1_1L ht2_1L hq_1L hr_1L han1Le had1Le ht2_1V ht1_1V hpowN1 hpowD1 hm1
        apply hJodd (an1, ad1, ()) m1
        refine wp_step_sext32_64 ?_; refine wp_step_lshr_i64 ?_
        have hsh_to : (expC >>> ((BitVec.signExtend 64 1#32).toNat % 64)).toNat =
            expC.toNat / 2 := by
          rw [show (BitVec.signExtend 64 1#32).toNat % 64 = 1 by decide,
            BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
        intro ⟨Jsq, ⟨⟩⟩ ⟨hJsq, _⟩
        dsimp only
        refine wp_step_cmp_i64 .ugt ?_; rw [wp_jnz]; constructor
        · intro _
          refine frat_bn_pow_sq_step_wp hCopy hMul hp1CL hr_1L hq_1L hbnLe hp1CV
            (R := array64 (scrBase + 800#64) p2C ⋆ array64 (scrBase + 1600#64) t1_1 ⋆
              array64 (scrBase + 2400#64) t2_1 ⋆ RpowFix)
            (sep_cast hm1 (by ac_rfl))
            (fun q' r' mE hq' hr' hmE => hRetErr p1C p2C t1_1 t2_1 q' r' mE hp1CL hp2CL
              ht1_1L ht2_1L hq' hr' (sep_cast hmE (by ac_rfl)))
            fun psqn p1_1 q_2 r_2 m4 hp1_1L hq_2L hr_2L _ hsqn48 hp1_1V hm4 => ?_
          refine frat_bn_pow_sq_step_wp hCopy hMul hp2CL hr_2L hq_2L hbdLe hp2CV
            (R := array64 scrBase p1_1 ⋆ array64 (scrBase + 1600#64) t1_1 ⋆
              array64 (scrBase + 2400#64) t2_1 ⋆ RpowFix)
            (sep_cast hm4 (by ac_rfl))
            (fun q' r' mE hq' hr' hmE => hRetErr p1_1 p2C t1_1 t2_1 q' r' mE hp1_1L hp2CL
              ht1_1L ht2_1L hq' hr' (sep_cast hmE (by ac_rfl)))
            fun psqd p2_1 q_3 r_3 m7 hp2_1L hq_3L hr_3L _ hsqd48 hp2_1V hm7 => ?_
          rw [wp_jump]; dsimp only [vals, Arg.val]
          apply hJsq _ m7
          rw [wp_jump]; dsimp only [vals, Arg.val]
          exact hIH (expC.toNat / 2) _ m7 (heEq.symm ▸ Nat.div_lt_self hexpPos (by decide))
            ⟨accN1, accD1, baseN * baseN, baseD * baseD, p1_1, p2_1, t1_1, t2_1, q_3, r_3,
              hsh_to.symm, hp1_1L, hp2_1L, ht1_1L, ht2_1L, hq_3L, hr_3L,
              hsqn48, hsqd48, han1Le, had1Le, hp1_1V, hp2_1V, ht2_1V, ht1_1V,
              by rw [hsh_to, nat_pow_sq_pow]; exact hpowN1,
              by rw [hsh_to, nat_pow_sq_pow]; exact hpowD1,
              sep_cast hm7 (by ac_rfl)⟩
        · intro hsh0B
          rw [wp_jump]
          dsimp only [vals, Arg.val, CmpOp.evalBits, BitVec.ult] at hsh0B ⊢
          apply hJsq _ m1
          rw [wp_jump]
          dsimp only [vals, Arg.val]
          have hsh0 : expC.toNat / 2 = 0 := by
            have h := of_decide_eq_false hsh0B
            rw [hsh_to, show (0#64).toNat = 0 from rfl] at h
            exact Nat.eq_zero_of_le_zero (Nat.le_of_not_lt h)
          exact hIH 0 _ m1 (heEq.symm ▸ hexpPos)
            ⟨accN1, accD1, baseN, baseD, p1C, p2C, t1_1, t2_1, q_1, r_1,
              (hsh_to.trans hsh0).symm, hp1CL, hp2CL, ht1_1L, ht2_1L, hq_1L, hr_1L,
              hbnLe, hbdLe, han1Le, had1Le, hp1CV, hp2CV, ht2_1V, ht1_1V,
              by rw [hsh_to, hsh0]; simpa [hsh0] using hpowN1,
              by rw [hsh_to, hsh0]; simpa [hsh0] using hpowD1,
              hm1⟩
      refine wp_step_and_i64 ?_; refine wp_step_cmp_i64 .ne ?_; rw [wp_jnz]; constructor
      · intro hoddB
        dsimp only [Arg.val, CmpOp.evalBits] at hoddB
        have hodd : expC.toNat % 2 = 1 := bv64_mod2_eq1 (of_decide_eq_true hoddB)
        refine frat_bn_pow_mul_step_wp hCopy hMul ht2CL hp1CL hrCL hqCL hanLe hbnLe ht2CV hp1CV
          (R := array64 (scrBase + 800#64) p2C ⋆ array64 (scrBase + 1600#64) t1C ⋆ RpowFix)
          (sep_cast hmL (by ac_rfl))
          (fun q' r' mE hq' hr' hmE => hRetErr p1C p2C t1C t2C q' r' mE hp1CL hp2CL ht1CL ht2CL
            hq' hr' (sep_cast hmE (by ac_rfl)))
          fun ppn t2_1 q_1 r_1 m3 ht2_1L hq_1L hr_1L _ hpn48 ht2_1V hm3 => ?_
        refine frat_bn_pow_mul_step_wp hCopy hMul ht1CL hp2CL hr_1L hq_1L hadLe hbdLe ht1CV hp2CV
          (R := array64 scrBase p1C ⋆ array64 (scrBase + 2400#64) t2_1 ⋆ RpowFix)
          (sep_cast hm3 (by ac_rfl))
          (fun q' r' mE hq' hr' hmE => hRetErr p1C p2C t1C t2_1 q' r' mE hp1CL hp2CL ht1CL ht2_1L
            hq' hr' (sep_cast hmE (by ac_rfl)))
          fun ppd t1_1 q_2 r_2 m6 ht1_1L hq_2L hr_2L _ hpd48 ht1_1V hm6 => ?_
        rw [wp_jump]; dsimp only [vals, Arg.val]
        exact hAfterOdd ppn ppd (accN * baseN) (accD * baseD) t1_1 t2_1 q_2 r_2 m6
          ht1_1L ht2_1L hq_2L hr_2L hpn48 hpd48 ht2_1V ht1_1V
          (nat_pow_odd_step hpowN hodd) (nat_pow_odd_step hpowD hodd)
          (sep_cast hm6 (by ac_rfl))
      · intro hevenB; rw [wp_jump]; dsimp only [vals, Arg.val, CmpOp.evalBits] at hevenB ⊢
        have heven : expC.toNat % 2 = 0 :=
          bv64_mod2_eq0 (Classical.not_not.mp (of_decide_eq_false hevenB))
        exact hAfterOdd anC adC accN accD t1C t2C qC rC mL ht1CL ht2CL hqCL hrCL hanLe hadLe
          ht2CV ht1CV (nat_pow_even_step hpowN heven) (nat_pow_even_step hpowD heven) hmL
    · intro hexp0B; dsimp only [Arg.val, CmpOp.evalBits, BitVec.ult] at hexp0B
      have hexpC0 : expC.toNat = 0 := by
        have h := of_decide_eq_false hexp0B
        rw [show (0#64).toNat = 0 from rfl] at h
        exact Nat.eq_zero_of_le_zero (Nat.le_of_not_lt h)
      rw [hexpC0, Nat.pow_zero, Nat.mul_one] at hpowN hpowD
      have hmLRed : (array64 workPtr lhsSave ⋆
          bnScrMem (workPtr + 792#64) p1C p2C t1C t2C ga gb qC rC g0 ⋆
          array64 slotPtr slotXs ⋆ R) mL := by
        rw [bnScrMem_eq_pow, ← hscrBase, ← hRgbg]
        rw [hRpowFix] at hmL; exact sep_cast hmL (by ac_rfl)
      apply frat_bn_reduce_call_wp hRed lhsSave p1C p2C t1C t2C ga gb qC rC g0 slotXs
        (R := R)
        (by dsimp only [Arg.val]; exact hrs)
        (by dsimp only [Arg.val]; exact le100_of_le48 hanLe)
        (by dsimp only [Arg.val]; exact le100_of_le48 hadLe)
        hslLen hlhsL ⟨hp1CL, hp2CL, ht1CL, ht2CL, hgaL, hgbL, hqCL, hrCL, hgL⟩
        (by dsimp only [Arg.val]; exact hmLRed)
      intro rc slotXs' mF hsl'L hrc hrcOk hmF; rw [wp_ret]; dsimp only [Arg.val] at hrcOk hmF
      refine hQ rc slotXs' mF hsl'L hrc (fun h1 => ?_) (sep_cast hmF (by ac_rfl))
      have hsl' := (hrcOk h1).2; rwa [ht2CV, ht1CV, hpowN, hpowD, ← hrsPow] at hsl'
  · intro Jloop hJloop; rw [wp_jump]
    have hmStart : (array64 scrBase p1Init ⋆ array64 (scrBase + 800#64) p2Init ⋆
        array64 (scrBase + 1600#64) t1Init ⋆ array64 (scrBase + 2400#64) t2Init ⋆
        array64 (scrBase + 4800#64) q0 ⋆ array64 (scrBase + 5600#64) r0 ⋆ RpowFix) mInit := by
      rw [bnScrMem_eq_pow, ← hRgbg] at hmInit
      rw [hRpowFix]; exact sep_cast hmInit (by ac_rfl)
    exact hJloop exp0.toNat (exp0, bn0, bd0, 1#64, 1#64, ()) mInit
      ⟨1, 1, n0, d0, p1Init, p2Init, t1Init, t2Init, q0, r0, rfl, hp1L, hp2L, ht1L, ht2L, hqL, hrL,
        hbn0Le, hbd0Le, by decide, by decide, hp1V, hp2V, ht2V, ht1V, by simp, by simp, hmStart⟩

public theorem frat_bn_pow_wp (Γ : Env)
    (hCopy : Γ.Has "bn_copy" bnCopySpec)
    (hMul : Γ.Has "bn_mul" bnMulSpec)
    (hRed : Γ.Has "frat_bn_reduce_and_store" fratBnReduceAndStoreSpec) :
    ∀ xs m Q X, fratBnPowSpec xs m Q X →
      Func.wp Γ frat_bn_pow.body xs m Q X := by
  rintro ⟨(slotPtr : BitVec 64), (exp0 : BitVec 64), (workPtr : BitVec 64), ⟨⟩⟩ m Q X
    ⟨slotXs, lhsSave, a, R, hslot, hlhsL, hm, hQ⟩
  rcases hslot with ⟨hslLen, hnLe, _, hdLe, _, _, hsInv, hdPos, haEq⟩
  obtain ⟨hdr, num, den, _, _, _, hhdrL, hnumL, hdenL, hg0, hg1, hg2,
    hnumTk, hdenTk, hspS⟩ := bnSlot_split3 slotPtr slotXs hslLen
  obtain ⟨scrBase, hscrBase⟩ : ∃ x : BitVec 64, x = workPtr + 792#64 := ⟨_, rfl⟩
  obtain ⟨Rwork, hRwork⟩ : ∃ P : Mem 64 → Prop,
      P = (array64 workPtr lhsSave ⋆ bnScrAny (workPtr + 792#64) ⋆ R) := ⟨_, rfl⟩
  have hmSlot : (array64 slotPtr hdr ⋆
      (array64 (slotPtr + 24#64) num ⋆ array64 (slotPtr + 408#64) den ⋆ Rwork)) m := by
    rw [hspS] at hm; rw [hRwork]; exact sep_cast hm (by ac_rfl)
  dsimp only [Func.wp, frat_bn_pow, frat_bn_pow_body]
  refine wp_step_cmp_i64 .eq ?_; rw [wp_jnz]; constructor
  · intro hexp0B
    dsimp only [Arg.val, CmpOp.evalBits] at hexp0B
    have hexp0 : exp0.toNat = 0 := by have h := of_decide_eq_true hexp0B; subst h; rfl
    refine wp_store_hdr3 hhdrL hmSlot ?_
    intro m3 hm3
    have hm3Num : (array64 (slotPtr + 24#64) num ⋆
        (array64 slotPtr [0#64, 1#64, 1#64] ⋆ array64 (slotPtr + 408#64) den ⋆ Rwork)) m3 :=
      sep_cast hm3 (by dsimp only [Arg.val] at hm3; ac_rfl)
    refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
    refine wp_store_array64 (i := 0)
      (by dsimp only [Arg.val]; rw [BitVec.add_zero]; congr 1)
      (hnumL ▸ (by decide : 0 < 48)) hm3Num ?_
    intro m4 hm4
    dsimp only [Arg.val] at hm4
    let num1 := num.set 0 1#64
    have hnum1L : num1.length = 48 := by rw [List.length_set, hnumL]
    have hm4Den : (array64 (slotPtr + 408#64) den ⋆
        (array64 slotPtr [0#64, 1#64, 1#64] ⋆ array64 (slotPtr + 24#64) num1 ⋆ Rwork)) m4 :=
      sep_cast hm4 (by ac_rfl)
    refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
    refine wp_store_array64 (i := 0)
      (by dsimp only [Arg.val]; rw [BitVec.add_zero]; congr 1)
      (hdenL ▸ (by decide : 0 < 48)) hm4Den ?_
    intro m5 hm5
    rw [wp_ret]
    dsimp only [Arg.val] at hm5
    let den1 := den.set 0 1#64
    have hden1L : den1.length = 48 := by rw [List.length_set, hdenL]
    have hj := bnSlot_join3 slotPtr [0#64, 1#64, 1#64] num1 den1 rfl hnum1L hden1L
    have hm5Fin : (array64 slotPtr ([0#64, 1#64, 1#64] ++ num1 ++ den1) ⋆
        array64 workPtr lhsSave ⋆ bnScrAny (workPtr + 792#64) ⋆ R) m5 := by
      rw [← hj.2]; rw [hRwork] at hm5; exact sep_cast hm5 (by ac_rfl)
    refine hQ 1#64 _ m5 hj.1 (Or.inr rfl) (fun _ => ?_) hm5Fin
    rw [hexp0, Rat.pow_zero]
    exact bnSlotInv_one hnum1L hden1L
      (by dsimp only [num1]; rw [getElem!_pos _ 0 (by rw [List.length_set, hnumL]; decide),
            List.getElem_set, ite_eq_left rfl])
      (by dsimp only [den1]; rw [getElem!_pos _ 0 (by rw [List.length_set, hdenL]; decide),
            List.getElem_set, ite_eq_left rfl])
  · intro hexpNzB
    dsimp only [Arg.val, CmpOp.evalBits] at hexpNzB
    have hexpNz : exp0.toNat ≠ 0 := fun h0 =>
      of_decide_eq_false hexpNzB (BitVec.eq_of_toNat_eq h0)
    refine wp_load_hdr3 hhdrL hmSlot ?_
    rw [hg0, hg1, hg2]
    refine wp_step_cmp_i64 .eq ?_; rw [wp_jnz]; constructor
    · intro hbn0B
      dsimp only [Arg.val, CmpOp.evalBits] at hbn0B
      have hbn0 : slotXs[1]! = 0#64 := of_decide_eq_true hbn0B
      refine wp_store_hdr3 hhdrL hmSlot ?_
      intro m3 hm3
      have hm3Den : (array64 (slotPtr + 408#64) den ⋆
          (array64 slotPtr [0#64, 0#64, 1#64] ⋆ array64 (slotPtr + 24#64) num ⋆ Rwork)) m3 :=
        sep_cast hm3 (by dsimp only [Arg.val] at hm3; ac_rfl)
      refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
      refine wp_store_array64 (i := 0)
        (by dsimp only [Arg.val]; rw [BitVec.add_zero]; congr 1)
        (hdenL ▸ (by decide : 0 < 48)) hm3Den ?_
      intro m4 hm4
      rw [wp_ret]
      dsimp only [Arg.val] at hm4
      let den1 := den.set 0 1#64
      have hden1L : den1.length = 48 := by rw [List.length_set, hdenL]
      have hj := bnSlot_join3 slotPtr [0#64, 0#64, 1#64] num den1 rfl hnumL hden1L
      have hm4Fin : (array64 slotPtr ([0#64, 0#64, 1#64] ++ num ++ den1) ⋆
          array64 workPtr lhsSave ⋆ bnScrAny (workPtr + 792#64) ⋆ R) m4 := by
        rw [← hj.2]; rw [hRwork] at hm4; exact sep_cast hm4 (by ac_rfl)
      refine hQ 1#64 _ m4 hj.1 (Or.inr rfl) (fun _ => ?_) hm4Fin
      have ha0 : a = 0 := by
        rw [haEq, hbn0, BitVec.toNat_zero,
          show slotXs.extract 3 3 = [] by simp [List.extract_eq_take_drop],
          limbsVal_nil, ratOfSigned_zero_num]
      have h0pow : (0 : Rat) ^ exp0.toNat = 0 := by
        cases h : exp0.toNat with
        | zero => exact absurd h hexpNz
        | succ k => rw [Rat.pow_succ, Rat.mul_zero]
      rw [ha0, h0pow]
      exact bnSlotInv_zero hnumL hden1L (by
        dsimp only [den1]
        rw [getElem!_pos _ 0 (by rw [List.length_set, hdenL]; decide),
          List.getElem_set, ite_eq_left rfl])
    · intro _
      have hmUnpack : (bnScrAny scrBase ⋆
          (array64 slotPtr slotXs ⋆ array64 workPtr lhsSave ⋆ R)) m := by
        rw [hscrBase]; exact sep_cast hm (by ac_rfl)
      obtain ⟨p1, p2, t1, t2, ga, gb, q, r, g,
        ⟨hp1L, hp2L, ht1L, ht2L, hgaL, hgbL, hqL, hrL, hgL⟩, hm0⟩ := unpack_bnScrAny hmUnpack
      obtain ⟨Rrest, hRrest⟩ : ∃ P : Mem 64 → Prop,
          P = (array64 slotPtr hdr ⋆ bnGcdScrMem scrBase ga gb q r g ⋆
            array64 workPtr lhsSave ⋆ R) := ⟨_, rfl⟩
      have hmP : (array64 (slotPtr + 24#64) num ⋆ array64 (slotPtr + 408#64) den ⋆
          array64 scrBase p1 ⋆ array64 (scrBase + 800#64) p2 ⋆
          array64 (scrBase + 1600#64) t1 ⋆ array64 (scrBase + 2400#64) t2 ⋆ Rrest) m := by
        rw [bnScrMem_eq_arith, hspS] at hm0
        rw [hRrest]; exact sep_cast hm0 (by ac_rfl)
      have hscr99 : (8 : BitVec 64) * 99 = 792#64 := by decide
      have hscr100 : (8 : BitVec 64) * 100 = 800#64 := by decide
      have hscr200 : (8 : BitVec 64) * 200 = 1600#64 := by decide
      have hscr300 : (8 : BitVec 64) * 300 = 2400#64 := by decide
      t_wp_unfold
      intro ⟨Jrs, ⟨⟩⟩ ⟨hJrs, _⟩
      dsimp only
      let n0 := limbsVal (num.take slotXs[1]!.toNat)
      let d0 := limbsVal (den.take slotXs[2]!.toNat)
      have haEq' : a = ratOfSigned (slotXs[0]! == 1#64) n0 d0 := by
        dsimp only [n0, d0]; rw [hnumTk _ hnLe, hdenTk _ hdLe]; exact haEq
      have hd0Pos : 0 < d0 := by dsimp only [d0]; rw [hdenTk _ hdLe]; exact hdPos
      have hAfterRs : ∀ rs : BitVec 64,
          (rs = 0#64 ∨ rs = 1#64) →
          (rs == 1#64) = (if decide (exp0.toNat % 2 = 1) then (slotXs[0]! == 1#64) else false) →
          Jrs (rs, ()) m := by
        intro rs hrs hrsB
        apply hJrs (rs, ()) m
        t_wp_unfold
        apply frat_bn_copy_call_wp hCopy p1 num
          (R := array64 (slotPtr + 408#64) den ⋆ array64 (scrBase + 800#64) p2 ⋆
            array64 (scrBase + 1600#64) t1 ⋆ array64 (scrBase + 2400#64) t2 ⋆ Rrest)
          (by dsimp only [Arg.val]; exact hp1L.symm ▸ le100_of_le48 hnLe)
          (by dsimp only [Arg.val]; exact hnumL.symm ▸ hnLe)
          (by dsimp only [Arg.val]; rw [hscr99, ← hscrBase]
              change (array64 scrBase p1 ⋆ array64 (slotPtr + 24#64) num ⋆ _) m
              exact sep_cast hmP (by ac_rfl))
        intro m1 hm1
        dsimp only [Arg.val] at hm1
        rw [hscr99, ← hscrBase] at hm1
        change (array64 scrBase _ ⋆ array64 (slotPtr + 24#64) num ⋆ _) m1 at hm1
        obtain ⟨p1_0, hp1_0Def⟩ :
            ∃ l, l = num.take slotXs[1]!.toNat ++ p1.drop slotXs[1]!.toNat := ⟨_, rfl⟩
        rw [← hp1_0Def] at hm1
        have hp1_0L : p1_0.length = 100 := by
          rw [hp1_0Def, list_take_drop_len (hnumL.symm ▸ hnLe)
            (hp1L.symm ▸ le100_of_le48 hnLe), hp1L]
        have hp1_0V : limbsVal (p1_0.take slotXs[1]!.toNat) = n0 := by
          rw [hp1_0Def, list_take_drop_take (hnumL.symm ▸ hnLe)]
        t_wp_unfold
        apply frat_bn_copy_call_wp hCopy p2 den
          (R := array64 (slotPtr + 24#64) num ⋆ array64 scrBase p1_0 ⋆
            array64 (scrBase + 1600#64) t1 ⋆ array64 (scrBase + 2400#64) t2 ⋆ Rrest)
          (by dsimp only [Arg.val]; exact hp2L.symm ▸ le100_of_le48 hdLe)
          (by dsimp only [Arg.val]; exact hdenL.symm ▸ hdLe)
          (by dsimp only [Arg.val]; rw [hscr99, ← hscrBase, hscr100]
              change (array64 (scrBase + 800#64) p2 ⋆ array64 (slotPtr + 408#64) den ⋆ _) m1
              exact sep_cast hm1 (by ac_rfl))
        intro m2 hm2
        dsimp only [Arg.val] at hm2
        rw [hscr99, ← hscrBase, hscr100] at hm2
        change (array64 (scrBase + 800#64) _ ⋆ array64 (slotPtr + 408#64) den ⋆ _) m2 at hm2
        obtain ⟨p2_0, hp2_0Def⟩ :
            ∃ l, l = den.take slotXs[2]!.toNat ++ p2.drop slotXs[2]!.toNat := ⟨_, rfl⟩
        rw [← hp2_0Def] at hm2
        have hp2_0L : p2_0.length = 100 := by
          rw [hp2_0Def, list_take_drop_len (hdenL.symm ▸ hdLe)
            (hp2L.symm ▸ le100_of_le48 hdLe), hp2L]
        have hp2_0V : limbsVal (p2_0.take slotXs[2]!.toNat) = d0 := by
          rw [hp2_0Def, list_take_drop_take (hdenL.symm ▸ hdLe)]
        have hm2T2 : (array64 (scrBase + 2400#64) t2 ⋆
            (array64 (scrBase + 1600#64) t1 ⋆ array64 (slotPtr + 24#64) num ⋆
              array64 (slotPtr + 408#64) den ⋆ array64 scrBase p1_0 ⋆
              array64 (scrBase + 800#64) p2_0 ⋆ Rrest)) m2 := sep_cast hm2 (by ac_rfl)
        refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
        refine wp_store_array64 (i := 0)
          (by dsimp only [Arg.val]; rw [hscr99, ← hscrBase, hscr300]; rfl)
          (ht2L ▸ (by decide : 0 < 100)) hm2T2 ?_
        intro m3 hm3
        dsimp only [Arg.val] at hm3
        let t2_0 := t2.set 0 1#64
        have ht2_0L : t2_0.length = 100 := by rw [List.length_set, ht2L]
        have ht2_0V : limbsVal (t2_0.take 1) = 1 := by
          dsimp only [t2_0]; cases t2 with | nil => simp at ht2L | cons _ _ => rfl
        have hm3T1 : (array64 (scrBase + 1600#64) t1 ⋆
            (array64 (scrBase + 2400#64) t2_0 ⋆ array64 (slotPtr + 24#64) num ⋆
              array64 (slotPtr + 408#64) den ⋆ array64 scrBase p1_0 ⋆
              array64 (scrBase + 800#64) p2_0 ⋆ Rrest)) m3 := sep_cast hm3 (by ac_rfl)
        refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
        refine wp_store_array64 (i := 0)
          (by dsimp only [Arg.val]; rw [hscr99, ← hscrBase, hscr200]; rfl)
          (ht1L ▸ (by decide : 0 < 100)) hm3T1 ?_
        intro m4 hm4
        dsimp only [Arg.val] at hm4
        let t1_0 := t1.set 0 1#64
        have ht1_0L : t1_0.length = 100 := by rw [List.length_set, ht1L]
        have ht1_0V : limbsVal (t1_0.take 1) = 1 := by
          dsimp only [t1_0]; cases t1 with | nil => simp at ht1L | cons _ _ => rfl
        have hrsPow : a ^ exp0.toNat =
            ratOfSigned (rs == 1#64) (n0 ^ exp0.toNat) (d0 ^ exp0.toNat) := by
          rw [haEq', ratOfSigned_pow _ hd0Pos exp0.toNat, ite_eq_right hexpNz, hrsB]
        have hm4Init : (array64 slotPtr slotXs ⋆ array64 workPtr lhsSave ⋆
            bnScrMem (workPtr + 792#64) p1_0 p2_0 t1_0 t2_0 ga gb q r g ⋆ R) m4 := by
          rw [bnScrMem_eq_arith, ← hscrBase, hspS]
          rw [hRrest] at hm4; exact sep_cast hm4 (by ac_rfl)
        exact frat_bn_pow_loop_wp (bn0 := slotXs[1]!) (bd0 := slotXs[2]!)
          hCopy hMul hRed hslLen hlhsL hrs hrsPow
          hp1_0L hp2_0L ht1_0L ht2_0L hgaL hgbL hqL hrL hgL
          hnLe hdLe hp1_0V hp2_0V ht2_0V ht1_0V hm4Init hQ (by
            dsimp only
            simp only [hscr99, hscr100, hscr200, hscr300,
              show (8 : BitVec 64) * 600 = 4800#64 by decide,
              show (8 : BitVec 64) * 700 = 5600#64 by decide,
              op1_eq_mk, op2_eq_mk]
            rfl)
      refine wp_step_and_i64 ?_; refine wp_step_cmp_i64 .ne ?_; rw [wp_jnz]; constructor
      · intro hodd0B
        rw [wp_jump]
        have hodd0 : exp0.toNat % 2 = 1 := bv64_mod2_eq1 (of_decide_eq_true hodd0B)
        exact hAfterRs slotXs[0]! (hsInv.elim Or.inl (fun h => Or.inr h.1)) (by simp [hodd0])
      · intro heven0B
        rw [wp_jump]
        have heven0 : exp0.toNat % 2 = 0 :=
          bv64_mod2_eq0 (Classical.not_not.mp (of_decide_eq_false heven0B))
        exact hAfterRs 0#64 (Or.inl rfl) (by simp [heven0])

end LeanQbe.T.Examples.GrindCheckers.Field.Proofs
