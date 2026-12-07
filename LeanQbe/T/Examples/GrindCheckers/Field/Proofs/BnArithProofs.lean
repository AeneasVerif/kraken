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
import LeanQbe.T.Logic.Rules
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.ProofKit

/-!
# WP Soundness Proofs for `frat_bn_add`, `frat_bn_mul`, and `frat_bn_pow`
(`GrindCheckers.Field.Proofs.BnArithProofs`)

Also exports `64`-slot BigNum stack focus/rejoin lemmas (`bnStack_split_slot`, `bnStack_join_slot`,
`bnStack_split_top2`, `bnStack_join_top2`) and `Arg`-generic `*_call_wp` wrappers for `BnEvalProofs`
(`framecalc.check true`, `<= std3`).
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

public theorem bn_slot_addr_eq (stkPtr idx : BitVec 64) (hidx : idx.toNat < 64) :
    stkPtr + (8 : BitVec 64) * ((99 : BitVec 64) * idx) =
      stkPtr + BitVec.ofNat 64 (8 * (99 * idx.toNat)) := by
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
  rw [show BitVec.toNat (8 : BitVec 64) = 8 from rfl,
    show BitVec.toNat (99 : BitVec 64) = 99 from rfl,
    Nat.mod_eq_of_lt (by omega : 99 * idx.toNat < 2 ^ 64)]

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
  refine ⟨stkXs.take (99 * idx), stkXs.extract (99 * idx) (99 * idx + 99),
    stkXs.drop (99 * idx + 99), rfl, rfl, rfl,
    List.length_take_of_le (by omega), ?_,
    by rw [List.length_drop]; omega,
    array64_extract_range stkPtr stkXs (99 * idx) 99 (by omega)⟩
  rw [List.extract_eq_take_drop, Nat.add_sub_cancel_left, List.length_take, List.length_drop]
  omega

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
  have hpreL : pre.length = 99 * idx := by rw [hpre]; exact List.length_take_of_le (by omega)
  have hj := array64_join_range stkPtr stkXs pre slotXs' post (99 * idx) 99
    hpre hpost hpreL hslotL (by omega)
  dsimp only at hj
  refine ⟨by rw [hj.1, hlen], hj.2.1, ?_, hj.2.2⟩
  intro i hi
  simp only [List.extract_eq_take_drop, Nat.add_sub_cancel_left, List.append_assoc]
  rw [List.drop_append, List.take_append_of_le_length (by rw [List.length_drop]; omega),
    hpre, List.drop_take, List.take_take, Nat.min_eq_left (by omega)]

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
  have hsub2 : (sp - 2#64).toNat = sp.toNat - 2 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hsp2)]; rfl
  have hsub1 : (sp - 1#64).toNat = sp.toNat - 1 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, show (1#64).toNat = 1 from rfl]; omega)]; rfl
  have haddrA : stkPtr + (8 : BitVec 64) * ((99 : BitVec 64) * (sp - 2#64)) =
      stkPtr + BitVec.ofNat 64 (8 * (99 * (sp.toNat - 2))) := by
    rw [bn_slot_addr_eq stkPtr (sp - 2#64) (by omega), hsub2]
  have haddrB : stkPtr + (8 : BitVec 64) * ((99 : BitVec 64) * (sp - 1#64)) =
      stkPtr + BitVec.ofNat 64 (8 * (99 * (sp.toNat - 1))) := by
    rw [bn_slot_addr_eq stkPtr (sp - 1#64) (by omega), hsub1]
  let offA := 99 * (sp.toNat - 2)
  let offB := 99 * (sp.toNat - 1)
  have hoffB_eq : offB = offA + 99 := by dsimp [offA, offB]; omega
  have hoffEnd : offB + 99 = 99 * sp.toNat := by dsimp [offB]; omega
  let pre := stkXs.take offA
  let xsA := stkXs.extract offA (offA + 99)
  let xsB := stkXs.extract offB (offB + 99)
  let post := stkXs.drop (99 * sp.toNat)
  have hpreL : pre.length = offA := List.length_take_of_le (by omega)
  have hxsAL : xsA.length = 99 := by
    dsimp [xsA]; rw [Nat.add_sub_cancel_left, List.length_take, List.length_drop]; omega
  have hxsBL : xsB.length = 99 := by
    dsimp [xsB]; rw [Nat.add_sub_cancel_left, List.length_take, List.length_drop]; omega
  have hpostL : post.length = 6336 - 99 * sp.toNat := by
    dsimp [post]; rw [List.length_drop, hlen]
  have hslotA := bnStackInv_get hinv (idx := sp.toNat - 2) (by omega)
  have hslotB := bnStackInv_get hinv (idx := sp.toNat - 1) (by omega)
  rw [show sp.toNat - 1 - (sp.toNat - 2) = 1 by omega,
    show (b :: a :: rest)[1]! = a from rfl] at hslotA
  rw [show sp.toNat - 1 - (sp.toNat - 1) = 0 by omega,
    show (b :: a :: rest)[0]! = b from rfl] at hslotB
  have hcat : stkXs = pre ++ xsA ++ xsB ++ post := by
    have h1 : pre ++ xsA = stkXs.take (offA + 99) := by
      dsimp [pre, xsA]; rw [Nat.add_sub_cancel_left, ← List.take_add]
    have h2 : stkXs.take offB ++ xsB = stkXs.take (offB + 99) := by
      dsimp [xsB]; rw [Nat.add_sub_cancel_left, ← List.take_add]
    rw [h1, ← hoffB_eq, h2, hoffEnd]; dsimp [post]; exact (List.take_append_drop _ stkXs).symm
  refine ⟨pre, xsA, xsB, post, hsp64, rfl, rfl, hpreL, hxsAL, hxsBL, hpostL, hslotA, hslotB, ?_⟩
  conv => lhs; rw [hcat]
  rw [array64_append, array64_append, array64_append]
  simp only [List.length_append, hpreL, hxsAL, hxsBL]
  rw [haddrA, haddrB, show offA + 99 + 99 = 99 * sp.toNat by omega,
    show offA + 99 = 99 * (sp.toNat - 1) by omega]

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
  have hsub2 : (sp - 2#64).toNat = sp.toNat - 2 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hsp2)]; rfl
  have hsub1 : (sp - 1#64).toNat = sp.toNat - 1 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, show (1#64).toNat = 1 from rfl]; omega)]; rfl
  have haddrA : stkPtr + (8 : BitVec 64) * ((99 : BitVec 64) * (sp - 2#64)) =
      stkPtr + BitVec.ofNat 64 (8 * (99 * (sp.toNat - 2))) := by
    rw [bn_slot_addr_eq stkPtr (sp - 2#64) (by omega), hsub2]
  have haddrB : stkPtr + (8 : BitVec 64) * ((99 : BitVec 64) * (sp - 1#64)) =
      stkPtr + BitVec.ofNat 64 (8 * (99 * (sp.toNat - 1))) := by
    rw [bn_slot_addr_eq stkPtr (sp - 1#64) (by omega), hsub1]
  have hpreL : pre.length = 99 * (sp.toNat - 2) := by
    rw [hpre]; exact List.length_take_of_le (by omega)
  have hpostL : post.length = 6336 - 99 * sp.toNat := by
    rw [hpost, List.length_drop, hlen]
  have hlen' : (pre ++ xsA' ++ xsB ++ post).length = 6336 := by
    simp [hpreL, hxsAL, hxsBL, hpostL]; omega
  refine ⟨hlen', ?_, ?_⟩
  · intro q' hq'
    refine bnStackInv_pop2_replace hsp2 hinv hlen' ?_ ?_
    · intro i hi
      simp only [List.extract_eq_take_drop, Nat.add_sub_cancel_left, List.append_assoc]
      rw [List.drop_append, List.take_append_of_le_length (by rw [List.length_drop]; omega),
        hpre, List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
    · simp only [List.extract_eq_take_drop, Nat.add_sub_cancel_left, List.append_assoc]
      rw [List.drop_append, List.drop_of_length_le (by omega),
        show 99 * (sp.toNat - 2) - pre.length = 0 by omega, List.nil_append, List.drop_zero,
        List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
      exact hq'
  · rw [array64_append, array64_append, array64_append]
    simp only [List.length_append, hpreL, hxsAL, hxsBL]
    rw [haddrA, haddrB,
      show 99 * (sp.toNat - 2) + 99 + 99 = 99 * sp.toNat by omega,
      show 99 * (sp.toNat - 2) + 99 = 99 * (sp.toNat - 1) by omega]

/-! ## 2. `frat_bn_add_wp` -/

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
  · simp [hx]
  · simp only [hx, ↓reduceIte]
    have hlog : x.log2 < 64 * k := (Nat.log2_lt hx).mpr h
    omega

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
  · simp [hlt, CmpOp.evalBits]
  · by_cases hgt : x > y
    · simp [hlt, hgt, CmpOp.evalBits]; omega
    · simp [hlt, hgt, CmpOp.evalBits]; omega

public theorem frat_bn_add_wp (Γ : Env)
    (hMul : Γ.Has "bn_mul" bnMulSpec)
    (hAdd : Γ.Has "bn_add" bnAddSpec)
    (hSub : Γ.Has "bn_sub" bnSubSpec)
    (hCmp : Γ.Has "bn_cmp" bnCmpSpec)
    (hRed : Γ.Has "frat_bn_reduce_and_store" fratBnReduceAndStoreSpec) :
    ∀ xs m Q X, fratBnAddSpec xs m Q X →
      Func.wp Γ frat_bn_add.body xs m Q X := by
  rintro ⟨stkPtr, sp, workPtr, ⟨⟩⟩ m Q X
    ⟨stkXs, lhsSave, rstk, b, a, rest, R, hsp2, hrstk, hinv, hlhsL, hm, hQ⟩
  subst hrstk
  obtain ⟨pre, xsA, xsB, post, hsp64, hpreDef, hpostDef, hpreL, hxsAL, hxsBL, _,
    hslotA, hslotB, hstkSplit⟩ := bnStack_split_top2 stkPtr sp stkXs b a rest hsp2 hinv
  let slotA := stkPtr + (8 : BitVec 64) * ((99 : BitVec 64) * (sp - 2#64))
  let slotB := stkPtr + (8 : BitVec 64) * ((99 : BitVec 64) * (sp - 1#64))
  let scrBase := workPtr + 792#64
  rcases hslotA with ⟨_, hn1Le, hd1_1, hd1Le, _, _, hs1Inv, hd1Pos, haEq⟩
  rcases hslotB with ⟨_, hn2Le, hd2_1, hd2Le, _, _, hs2Inv, hd2Pos, hbEq⟩
  obtain ⟨hdrA, numA, denA, _, _, _, hhdrAL, hnumAL, hdenAL, hgA0, hgA1, hgA2,
    hnumATk, hdenATk, hspA⟩ := bnSlot_split3 slotA xsA hxsAL
  obtain ⟨hdrB, numB, denB, _, _, _, hhdrBL, hnumBL, hdenBL, hgB0, hgB1, hgB2,
    hnumBTk, hdenBTk, hspB⟩ := bnSlot_split3 slotB xsB hxsBL
  have hmUnpack : (bnScrAny scrBase ⋆
      (array64 stkPtr stkXs ⋆ array64 workPtr lhsSave ⋆ R)) m := by
    have hac : (array64 stkPtr stkXs ⋆ array64 workPtr lhsSave ⋆ bnScrAny (workPtr + 792#64) ⋆ R) =
        (bnScrAny scrBase ⋆ (array64 stkPtr stkXs ⋆ array64 workPtr lhsSave ⋆ R)) := by
      dsimp only [scrBase]; ac_rfl
    exact hac ▸ hm
  clear hm
  obtain ⟨p1, p2, t1, t2, ga, gb, q, r, g,
    ⟨hp1L, hp2L, ht1L, ht2L, hgaL, hgbL, hqL, hrL, hgL⟩, hm0⟩ := unpack_bnScrAny hmUnpack
  clear hmUnpack
  let mInit := m
  have hmFlat : (array64 slotA hdrA ⋆ array64 (slotA + 24#64) numA ⋆ array64 (slotA + 408#64) denA ⋆
      array64 slotB hdrB ⋆ array64 (slotB + 24#64) numB ⋆ array64 (slotB + 408#64) denB ⋆
      array64 scrBase p1 ⋆ array64 (scrBase + 800#64) p2 ⋆
      array64 (scrBase + 1600#64) t1 ⋆ array64 (scrBase + 2400#64) t2 ⋆
      array64 (scrBase + 3200#64) ga ⋆ array64 (scrBase + 4000#64) gb ⋆
      array64 (scrBase + 4800#64) q ⋆ array64 (scrBase + 5600#64) r ⋆
      array64 (scrBase + 6400#64) g ⋆
      array64 stkPtr pre ⋆ array64 (stkPtr + BitVec.ofNat 64 (8 * (99 * sp.toNat))) post ⋆
      array64 workPtr lhsSave ⋆ R) mInit := by
    unfold bnScrMem at hm0; rw [hstkSplit, hspA, hspB] at hm0; framecalc using hm0
  clear hm0
  change wp Γ Q X _ mInit
  dsimp only [Func.wp, frat_bn_add, frat_bn_add_body]
  have hmHdrA : (array64 slotA hdrA ⋆
      (array64 (slotA + 24#64) numA ⋆ array64 (slotA + 408#64) denA ⋆
        array64 slotB hdrB ⋆ array64 (slotB + 24#64) numB ⋆ array64 (slotB + 408#64) denB ⋆
        array64 scrBase p1 ⋆ array64 (scrBase + 800#64) p2 ⋆
        array64 (scrBase + 1600#64) t1 ⋆ array64 (scrBase + 2400#64) t2 ⋆
        array64 (scrBase + 3200#64) ga ⋆ array64 (scrBase + 4000#64) gb ⋆
        array64 (scrBase + 4800#64) q ⋆ array64 (scrBase + 5600#64) r ⋆
        array64 (scrBase + 6400#64) g ⋆
        array64 stkPtr pre ⋆ array64 (stkPtr + BitVec.ofNat 64 (8 * (99 * sp.toNat))) post ⋆
        array64 workPtr lhsSave ⋆ R)) mInit := by framecalc using hmFlat
  have hmHdrB : (array64 slotB hdrB ⋆
      (array64 slotA hdrA ⋆ array64 (slotA + 24#64) numA ⋆ array64 (slotA + 408#64) denA ⋆
        array64 (slotB + 24#64) numB ⋆ array64 (slotB + 408#64) denB ⋆
        array64 scrBase p1 ⋆ array64 (scrBase + 800#64) p2 ⋆
        array64 (scrBase + 1600#64) t1 ⋆ array64 (scrBase + 2400#64) t2 ⋆
        array64 (scrBase + 3200#64) ga ⋆ array64 (scrBase + 4000#64) gb ⋆
        array64 (scrBase + 4800#64) q ⋆ array64 (scrBase + 5600#64) r ⋆
        array64 (scrBase + 6400#64) g ⋆
        array64 stkPtr pre ⋆ array64 (stkPtr + BitVec.ofNat 64 (8 * (99 * sp.toNat))) post ⋆
        array64 workPtr lhsSave ⋆ R)) mInit := by framecalc using hmFlat
  refine wp_step_sub_i64 ?_; refine wp_step_mul_i64 ?_; refine wp_step_mul_i64 ?_
  refine wp_step_add_i64 ?_
  refine wp_step_sub_i64 ?_; refine wp_step_mul_i64 ?_; refine wp_step_mul_i64 ?_
  refine wp_step_add_i64 ?_
  refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
  refine wp_load_array64 (i := 0) (by dsimp [Arg.val, slotA]) (by omega) hmHdrA ?_
  refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
  refine wp_load_array64 (i := 1) (by dsimp [Arg.val, slotA]) (by omega) hmHdrA ?_
  refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
  refine wp_load_array64 (i := 2) (by dsimp [Arg.val, slotA]) (by omega) hmHdrA ?_
  refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
  refine wp_load_array64 (i := 0) (by dsimp [Arg.val, slotB]) (by omega) hmHdrB ?_
  refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
  refine wp_load_array64 (i := 1) (by dsimp [Arg.val, slotB]) (by omega) hmHdrB ?_
  refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
  refine wp_load_array64 (i := 2) (by dsimp [Arg.val, slotB]) (by omega) hmHdrB ?_
  t_wp_unfold
  have hhA0 : hdrA[0]'(by omega) = xsA[0]! := by rw [← getElem!_pos hdrA 0 (by omega)]; exact hgA0
  have hhA1 : hdrA[1]'(by omega) = xsA[1]! := by rw [← getElem!_pos hdrA 1 (by omega)]; exact hgA1
  have hhA2 : hdrA[2]'(by omega) = xsA[2]! := by rw [← getElem!_pos hdrA 2 (by omega)]; exact hgA2
  have hhB0 : hdrB[0]'(by omega) = xsB[0]! := by rw [← getElem!_pos hdrB 0 (by omega)]; exact hgB0
  have hhB1 : hdrB[1]'(by omega) = xsB[1]! := by rw [← getElem!_pos hdrB 1 (by omega)]; exact hgB1
  have hhB2 : hdrB[2]'(by omega) = xsB[2]! := by rw [← getElem!_pos hdrB 2 (by omega)]; exact hgB2
  let nA := limbsVal (numA.take xsA[1]!.toNat)
  let dA := limbsVal (denA.take xsA[2]!.toNat)
  let nB := limbsVal (numB.take xsB[1]!.toNat)
  let dB := limbsVal (denB.take xsB[2]!.toNat)
  have haEq' : a = ratOfSigned (xsA[0]! == 1#64) nA dA := by
    dsimp [nA, dA]; rw [hnumATk _ hn1Le, hdenATk _ hd1Le]; exact haEq
  have hbEq' : b = ratOfSigned (xsB[0]! == 1#64) nB dB := by
    dsimp [nB, dB]; rw [hnumBTk _ hn2Le, hdenBTk _ hd2Le]; exact hbEq
  apply frat_bn_mul_call_wp hMul numA denB p1
    (by dsimp [Arg.val]; rw [hhA1]; omega)
    (by dsimp [Arg.val]; rw [hhB2]; omega)
    (by dsimp [Arg.val]; rw [hhA1, hhB2]; omega)
    (by dsimp [Arg.val]; rw [hhA1, hhB2]; omega)
    (by dsimp [Arg.val, slotA, slotB]; framecalc using hmFlat)
  intro p1' m1 hp1'L hl1Le hp1'V hm1
  dsimp only [Arg.val] at hl1Le hp1'V hm1 ⊢
  rw [hhA1, hhB2] at hl1Le hp1'V ⊢
  have hl1_to : (BitVec.ofNat 64 (limbLenNat (nA * dB))).toNat = limbLenNat (nA * dB) := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by dsimp [nA, dB]; omega)]
  t_wp_unfold
  apply frat_bn_mul_call_wp hMul numB denA p2
    (by dsimp [Arg.val]; rw [hhB1]; omega)
    (by dsimp [Arg.val]; rw [hhA2]; omega)
    (by dsimp [Arg.val]; rw [hhB1, hhA2]; omega)
    (by dsimp [Arg.val]; rw [hhB1, hhA2]; omega)
    (by dsimp [Arg.val, slotA, slotB]; framecalc using hm1)
  intro p2' m2 hp2'L hl2Le hp2'V hm2
  dsimp only [Arg.val] at hl2Le hp2'V hm2 ⊢
  rw [hhB1, hhA2] at hl2Le hp2'V ⊢
  have hl2_to : (BitVec.ofNat 64 (limbLenNat (nB * dA))).toNat = limbLenNat (nB * dA) := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by dsimp [nB, dA]; omega)]
  t_wp_unfold
  apply frat_bn_mul_call_wp hMul denA denB t1
    (by dsimp [Arg.val]; omega)
    (by dsimp [Arg.val]; omega)
    (by dsimp [Arg.val]; omega)
    (by dsimp [Arg.val]; omega)
    (by dsimp [Arg.val, slotA, slotB]; framecalc using hm2)
  intro t1' m3 ht1'L hldLe ht1'V hm3
  dsimp only [Arg.val] at hldLe ht1'V hm3 ⊢
  have hld_to : (BitVec.ofNat 64 (limbLenNat (dA * dB))).toNat = limbLenNat (dA * dB) := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by dsimp [dA, dB]; omega)]
  -- Notice `p1` cannot grow past `n1 + d2 <= 96`! Wait: `hl1Le` says `<= 100`, what about `bn_add`
  -- needing `max l1 l2 + 1 <= 100`?!
  have hl1_96 : limbLenNat (nA * dB) ≤ 96 := Nat.le_trans limbLenNat_mul_le_add (by omega)
  have hl2_96 : limbLenNat (nB * dA) ≤ 96 := Nat.le_trans limbLenNat_mul_le_add (by omega)
  -- `if (s1 == s2) ... else if (bn_cmp >= 0) ... else ...` join `(ln, rs)`
  intro ⟨Jadd, ⟨⟩⟩ ⟨hJadd, _⟩
  dsimp only
  have hFinish : ∀ (ln rs : BitVec 64) (t2' : List (BitVec 64)) (m4 : Mem 64),
      t2'.length = 100 → (rs = 0#64 ∨ rs = 1#64) → ln.toNat ≤ 100 →
      ratOfSigned (rs == 1#64) (limbsVal (t2'.take ln.toNat)) (dA * dB) = a + b →
      (array64 slotA hdrA ⋆ array64 (slotA + 24#64) numA ⋆ array64 (slotA + 408#64) denA ⋆
        array64 slotB hdrB ⋆ array64 (slotB + 24#64) numB ⋆ array64 (slotB + 408#64) denB ⋆
        array64 scrBase p1' ⋆ array64 (scrBase + 800#64) p2' ⋆
        array64 (scrBase + 1600#64) t1' ⋆ array64 (scrBase + 2400#64) t2' ⋆
        array64 (scrBase + 3200#64) ga ⋆ array64 (scrBase + 4000#64) gb ⋆
        array64 (scrBase + 4800#64) q ⋆ array64 (scrBase + 5600#64) r ⋆
        array64 (scrBase + 6400#64) g ⋆
        array64 stkPtr pre ⋆ array64 (stkPtr + BitVec.ofNat 64 (8 * (99 * sp.toNat))) post ⋆
        array64 workPtr lhsSave ⋆ R) m4 →
      Jadd (ln, rs, ()) m4 := by
    intro ln rs t2' m4 ht2'L hrs hln100 hratEq hm4
    apply hJadd (ln, rs, ()) m4
    have hm4Red : (array64 workPtr lhsSave ⋆
        bnScrMem (workPtr + 792#64) p1' p2' t1' t2' ga gb q r g ⋆
        array64 slotA xsA ⋆
        (array64 stkPtr pre ⋆ array64 slotB xsB ⋆
          array64 (stkPtr + BitVec.ofNat 64 (8 * (99 * sp.toNat))) post ⋆ R)) m4 := by
      unfold bnScrMem; rw [hspA, hspB]; framecalc using hm4
    apply frat_bn_reduce_call_wp hRed lhsSave p1' p2' t1' t2' ga gb q r g xsA
      (by dsimp [Arg.val]; exact hrs)
      (by dsimp [Arg.val]; exact hln100)
      (by dsimp [Arg.val]; rw [hld_to]; dsimp [dA, dB]; omega)
      hxsAL hlhsL
      ⟨by omega, by omega, by omega, ht2'L, hgaL, hgbL, hqL, hrL, hgL⟩
      (by dsimp [Arg.val]; exact hm4Red)
    intro rc xsA' m5 hxsA'L hrc hrcOk hm5
    rw [wp_ret]
    dsimp only [Arg.val] at hrcOk hm5
    have hj := bnStack_join_top2 stkPtr sp stkXs pre xsA' xsB post b a rest hsp2 hinv
      hpreDef hpostDef hxsA'L hxsBL
    dsimp only at hj
    have hm5Fin : (array64 stkPtr (pre ++ xsA' ++ xsB ++ post) ⋆
        array64 workPtr lhsSave ⋆ bnScrAny (workPtr + 792#64) ⋆ R) m5 := by
      rw [← hj.2.2]; framecalc using hm5
    refine hQ rc _ m5 hj.1 hrc (fun h1 => hj.2.1 (a + b) ?_) hm5Fin
    have hslot' := (hrcOk h1).2
    rw [hld_to, ht1'V, hratEq] at hslot'
    exact hslot'
  refine wp_step_cmp_i64 .eq ?_; rw [wp_jnz]; constructor
  · -- s1 == s2
    intro hsEqB
    dsimp only [Arg.val, CmpOp.evalBits] at hsEqB
    have hsEq : xsA[0]! = xsB[0]! := by
      have h := of_decide_eq_true hsEqB; rwa [hhA0, hhB0] at h
    apply frat_bn_add_call_wp hAdd p1' p2' t2
      (by dsimp [Arg.val]; rw [hl1_to]; omega)
      (by dsimp [Arg.val]; rw [hl2_to]; omega)
      (by dsimp [Arg.val]; rw [hl1_to, hl2_to]; omega)
      (by dsimp [Arg.val]; rw [hl1_to, hl2_to]; omega)
      (by dsimp [Arg.val]; framecalc using hm3)
    intro t2' m4 ht2'L hlnLe ht2'V hm4
    rw [wp_jump]
    dsimp only [vals, Arg.val] at hlnLe ht2'V hm4 ⊢
    rw [hl1_to, hl2_to, hp1'V, hp2'V] at hlnLe ht2'V ⊢
    have hln_to : (BitVec.ofNat 64 (limbLenNat (nA * dB + nB * dA))).toNat =
        limbLenNat (nA * dB + nB * dA) := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by dsimp [nA, dB, nB, dA]; omega)]
    refine hFinish _ _ t2' m4 (by omega)
      (by rw [hhA0]; exact hs1Inv.elim Or.inl (fun h => Or.inr h.1))
      (by rw [hln_to]; dsimp [nA, dB, nB, dA]; omega) ?_ (by framecalc using hm4)
    have hdAPos : 0 < dA := by dsimp [dA]; rw [hdenATk _ hd1Le]; exact hd1Pos
    have hdBPos : 0 < dB := by dsimp [dB]; rw [hdenBTk _ hd2Le]; exact hd2Pos
    rw [hln_to, ht2'V, hhA0, haEq', hbEq', ← hsEq, ratOfSigned_add hdAPos hdBPos]
    dsimp only [nA, dA, nB, dB]; simp
  · -- s1 != s2
    intro hsNeB
    dsimp only [Arg.val, CmpOp.evalBits] at hsNeB
    have hsNe : xsA[0]! ≠ xsB[0]! := by
      have h := of_decide_eq_false hsNeB; rwa [hhA0, hhB0] at h
    have hsBeqF : ((xsA[0]! == 1#64) == (xsB[0]! == 1#64)) = false := by
      rcases hs1Inv with h1 | ⟨h1, _⟩ <;> rcases hs2Inv with h2 | ⟨h2, _⟩
      · exfalso; exact hsNe (h1.trans h2.symm)
      · rw [h1, h2]; rfl
      · rw [h1, h2]; rfl
      · exfalso; exact hsNe (h1.trans h2.symm)
    have hdAPos : 0 < dA := by dsimp [dA]; rw [hdenATk _ hd1Le]; exact hd1Pos
    have hdBPos : 0 < dB := by dsimp [dB]; rw [hdenBTk _ hd2Le]; exact hd2Pos
    intro ⟨Jadd2, ⟨⟩⟩ ⟨hJadd2, _⟩
    dsimp only
    have hFinish2 : ∀ (ln rs : BitVec 64) (t2' : List (BitVec 64)) (m4 : Mem 64),
        t2'.length = 100 → (rs = 0#64 ∨ rs = 1#64) → ln.toNat ≤ 100 →
        ratOfSigned (rs == 1#64) (limbsVal (t2'.take ln.toNat)) (dA * dB) = a + b →
        (array64 slotA hdrA ⋆ array64 (slotA + 24#64) numA ⋆ array64 (slotA + 408#64) denA ⋆
          array64 slotB hdrB ⋆ array64 (slotB + 24#64) numB ⋆ array64 (slotB + 408#64) denB ⋆
          array64 scrBase p1' ⋆ array64 (scrBase + 800#64) p2' ⋆
          array64 (scrBase + 1600#64) t1' ⋆ array64 (scrBase + 2400#64) t2' ⋆
          array64 (scrBase + 3200#64) ga ⋆ array64 (scrBase + 4000#64) gb ⋆
          array64 (scrBase + 4800#64) q ⋆ array64 (scrBase + 5600#64) r ⋆
          array64 (scrBase + 6400#64) g ⋆
          array64 stkPtr pre ⋆ array64 (stkPtr + BitVec.ofNat 64 (8 * (99 * sp.toNat))) post ⋆
          array64 workPtr lhsSave ⋆ R) m4 →
        Jadd2 (ln, rs, ()) m4 := by
      intro ln rs t2' m4 ht2'L hrs hln100 hratEq hm4
      apply hJadd2 (ln, rs, ()) m4
      rw [wp_jump]
      exact hFinish ln rs t2' m4 ht2'L hrs hln100 hratEq hm4
    apply frat_bn_cmp_call_wp hCmp p1' p2'
      (by dsimp [Arg.val]; rw [hl1_to]; omega)
      (by dsimp [Arg.val]; rw [hl2_to]; omega)
      (by dsimp [Arg.val]; framecalc using hm3)
    refine wp_step_sext32_64 ?_; refine wp_step_cmp_i64 .sge ?_; rw [wp_jnz]; constructor
    · -- bn_cmp >= 0 (`nB * dA <= nA * dB`)
      intro hgeB
      dsimp only [Arg.val] at hgeB
      rw [show BitVec.signExtend 64 (0 : BitVec 32) = 0#64 by decide,
        hl1_to, hl2_to, hp1'V, hp2'V] at hgeB
      have hle : nB * dA ≤ nA * dB := (cmpResult64_sge_zero_iff _ _).1 hgeB
      apply frat_bn_sub_call_wp hSub p1' p2' t2
        (by dsimp [Arg.val]; rw [hl1_to]; omega)
        (by dsimp [Arg.val]; rw [hl2_to]; omega)
        (by dsimp [Arg.val]; rw [hl1_to]; omega)
        (by dsimp [Arg.val]; rw [hl1_to, hl2_to, hp1'V, hp2'V]; exact hle)
        (by dsimp [Arg.val]; framecalc using hm3)
      intro t2' m4 ht2'L hlnLe ht2'V hm4
      rw [wp_jump]
      dsimp only [vals, Arg.val] at hlnLe ht2'V hm4 ⊢
      rw [hl1_to, hl2_to, hp1'V, hp2'V] at hlnLe ht2'V ⊢
      have hln_to : (BitVec.ofNat 64 (limbLenNat (nA * dB - nB * dA))).toNat =
          limbLenNat (nA * dB - nB * dA) := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by dsimp [nA, dB, nB, dA]; omega)]
      refine hFinish2 _ _ t2' m4 (by omega)
        (by rw [hhA0]; exact hs1Inv.elim Or.inl (fun h => Or.inr h.1))
        (by rw [hln_to]; dsimp [nA, dB, nB, dA]; omega) ?_ (by framecalc using hm4)
      rw [hln_to, ht2'V, hhA0, haEq', hbEq', ratOfSigned_add hdAPos hdBPos, hsBeqF]
      change ratOfSigned (xsA[0]! == 1#64) (nA * dB - nB * dA) (dA * dB) = _
      simp only [Bool.false_eq_true, ↓reduceIte, hle]
      by_cases heqP : nA * dB = nB * dA
      · simp [heqP, ratOfSigned_zero_num]
      · simp [beq_false_of_ne heqP]
    · -- bn_cmp < 0 (`nA * dB < nB * dA`)
      intro hltB
      dsimp only [Arg.val] at hltB
      rw [show BitVec.signExtend 64 (0 : BitVec 32) = 0#64 by decide,
        hl1_to, hl2_to, hp1'V, hp2'V] at hltB
      have hlt : nA * dB < nB * dA := (cmpResult64_sge_zero_iff _ _).2 hltB
      apply frat_bn_sub_call_wp hSub p2' p1' t2
        (by dsimp [Arg.val]; rw [hl2_to]; omega)
        (by dsimp [Arg.val]; rw [hl1_to]; omega)
        (by dsimp [Arg.val]; rw [hl2_to]; omega)
        (by
          dsimp [Arg.val]; rw [hl1_to, hl2_to, hp1'V, hp2'V]
          dsimp [nA, dA, nB, dB] at hlt; omega)
        (by dsimp [Arg.val]; framecalc using hm3)
      intro t2' m4 ht2'L hlnLe ht2'V hm4
      rw [wp_jump]
      dsimp only [vals, Arg.val] at hlnLe ht2'V hm4 ⊢
      rw [hl1_to, hl2_to, hp1'V, hp2'V] at hlnLe ht2'V ⊢
      have hln_to : (BitVec.ofNat 64 (limbLenNat (nB * dA - nA * dB))).toNat =
          limbLenNat (nB * dA - nA * dB) := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by dsimp [nA, dB, nB, dA]; omega)]
      refine hFinish2 _ _ t2' m4 (by omega)
        (by rw [hhB0]; exact hs2Inv.elim Or.inl (fun h => Or.inr h.1))
        (by rw [hln_to]; dsimp [nA, dB, nB, dA]; omega) ?_ (by framecalc using hm4)
      rw [hln_to, ht2'V, hhB0, haEq', hbEq', ratOfSigned_add hdAPos hdBPos, hsBeqF]
      change ratOfSigned (xsB[0]! == 1#64) (nB * dA - nA * dB) (dA * dB) = _
      have hnle : ¬ (nB * dA ≤ nA * dB) := by omega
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
  rintro ⟨stkPtr, sp, workPtr, ⟨⟩⟩ m Q X
    ⟨stkXs, lhsSave, rstk, b, a, rest, R, hsp2, hrstk, hinv, hlhsL, hm, hQ⟩
  subst hrstk
  obtain ⟨pre, xsA, xsB, post, _, hpreDef, hpostDef, _, hxsAL, hxsBL, _,
    hslotA, hslotB, hstkSplit⟩ := bnStack_split_top2 stkPtr sp stkXs b a rest hsp2 hinv
  let slotA := stkPtr + (8 : BitVec 64) * ((99 : BitVec 64) * (sp - 2#64))
  let slotB := stkPtr + (8 : BitVec 64) * ((99 : BitVec 64) * (sp - 1#64))
  let scrBase := workPtr + 792#64
  rcases hslotA with ⟨_, hn1Le, _, hd1Le, hllN1, _, hs1Inv, hd1Pos, haEq⟩
  rcases hslotB with ⟨_, hn2Le, _, hd2Le, hllN2, _, hs2Inv, hd2Pos, hbEq⟩
  obtain ⟨hdrA, numA, denA, _, _, _, hhdrAL, hnumAL, hdenAL, hgA0, hgA1, hgA2,
    hnumATk, hdenATk, hspA⟩ := bnSlot_split3 slotA xsA hxsAL
  obtain ⟨hdrB, numB, denB, _, _, _, _, _, _, hgB0, hgB1, hgB2,
    hnumBTk, hdenBTk, hspB⟩ := bnSlot_split3 slotB xsB hxsBL
  have hmUnpack : (bnScrAny scrBase ⋆
      (array64 stkPtr stkXs ⋆ array64 workPtr lhsSave ⋆ R)) m := by
    have hac : (array64 stkPtr stkXs ⋆ array64 workPtr lhsSave ⋆ bnScrAny (workPtr + 792#64) ⋆ R) =
        (bnScrAny scrBase ⋆ (array64 stkPtr stkXs ⋆ array64 workPtr lhsSave ⋆ R)) := by
      dsimp only [scrBase]; ac_rfl
    exact hac ▸ hm
  clear hm
  obtain ⟨p1, p2, t1, t2, ga, gb, q, r, g,
    ⟨hp1L, hp2L, ht1L, ht2L, hgaL, hgbL, hqL, hrL, hgL⟩, hm0⟩ := unpack_bnScrAny hmUnpack
  clear hmUnpack
  let mInit := m
  have hmFlat : (array64 slotA hdrA ⋆ array64 (slotA + 24#64) numA ⋆ array64 (slotA + 408#64) denA ⋆
      array64 slotB hdrB ⋆ array64 (slotB + 24#64) numB ⋆ array64 (slotB + 408#64) denB ⋆
      array64 scrBase p1 ⋆ array64 (scrBase + 800#64) p2 ⋆
      array64 (scrBase + 1600#64) t1 ⋆ array64 (scrBase + 2400#64) t2 ⋆
      array64 (scrBase + 3200#64) ga ⋆ array64 (scrBase + 4000#64) gb ⋆
      array64 (scrBase + 4800#64) q ⋆ array64 (scrBase + 5600#64) r ⋆
      array64 (scrBase + 6400#64) g ⋆
      array64 stkPtr pre ⋆ array64 (stkPtr + BitVec.ofNat 64 (8 * (99 * sp.toNat))) post ⋆
      array64 workPtr lhsSave ⋆ R) mInit := by
    unfold bnScrMem at hm0; rw [hstkSplit, hspA, hspB] at hm0; framecalc using hm0
  clear hm0
  change wp Γ Q X _ mInit
  dsimp only [Func.wp, frat_bn_mul, frat_bn_mul_body]
  have hmHdrA : (array64 slotA hdrA ⋆
      (array64 (slotA + 24#64) numA ⋆ array64 (slotA + 408#64) denA ⋆
        array64 slotB hdrB ⋆ array64 (slotB + 24#64) numB ⋆ array64 (slotB + 408#64) denB ⋆
        array64 scrBase p1 ⋆ array64 (scrBase + 800#64) p2 ⋆
        array64 (scrBase + 1600#64) t1 ⋆ array64 (scrBase + 2400#64) t2 ⋆
        array64 (scrBase + 3200#64) ga ⋆ array64 (scrBase + 4000#64) gb ⋆
        array64 (scrBase + 4800#64) q ⋆ array64 (scrBase + 5600#64) r ⋆
        array64 (scrBase + 6400#64) g ⋆
        array64 stkPtr pre ⋆ array64 (stkPtr + BitVec.ofNat 64 (8 * (99 * sp.toNat))) post ⋆
        array64 workPtr lhsSave ⋆ R)) mInit := by framecalc using hmFlat
  have hmHdrB : (array64 slotB hdrB ⋆
      (array64 slotA hdrA ⋆ array64 (slotA + 24#64) numA ⋆ array64 (slotA + 408#64) denA ⋆
        array64 (slotB + 24#64) numB ⋆ array64 (slotB + 408#64) denB ⋆
        array64 scrBase p1 ⋆ array64 (scrBase + 800#64) p2 ⋆
        array64 (scrBase + 1600#64) t1 ⋆ array64 (scrBase + 2400#64) t2 ⋆
        array64 (scrBase + 3200#64) ga ⋆ array64 (scrBase + 4000#64) gb ⋆
        array64 (scrBase + 4800#64) q ⋆ array64 (scrBase + 5600#64) r ⋆
        array64 (scrBase + 6400#64) g ⋆
        array64 stkPtr pre ⋆ array64 (stkPtr + BitVec.ofNat 64 (8 * (99 * sp.toNat))) post ⋆
        array64 workPtr lhsSave ⋆ R)) mInit := by framecalc using hmFlat
  refine wp_step_sub_i64 ?_; refine wp_step_mul_i64 ?_; refine wp_step_mul_i64 ?_
  refine wp_step_add_i64 ?_
  refine wp_step_sub_i64 ?_; refine wp_step_mul_i64 ?_; refine wp_step_mul_i64 ?_
  refine wp_step_add_i64 ?_
  refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
  refine wp_load_array64 (i := 0) (by dsimp [Arg.val, slotA]) (by omega) hmHdrA ?_
  refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
  refine wp_load_array64 (i := 1) (by dsimp [Arg.val, slotA]) (by omega) hmHdrA ?_
  refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
  refine wp_load_array64 (i := 2) (by dsimp [Arg.val, slotA]) (by omega) hmHdrA ?_
  refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
  refine wp_load_array64 (i := 0) (by dsimp [Arg.val, slotB]) (by omega) hmHdrB ?_
  refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
  refine wp_load_array64 (i := 1) (by dsimp [Arg.val, slotB]) (by omega) hmHdrB ?_
  refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
  refine wp_load_array64 (i := 2) (by dsimp [Arg.val, slotB]) (by omega) hmHdrB ?_
  t_wp_unfold
  have hhA0 : hdrA[0]'(by omega) = xsA[0]! := by rw [← getElem!_pos hdrA 0 (by omega)]; exact hgA0
  have hhA1 : hdrA[1]'(by omega) = xsA[1]! := by rw [← getElem!_pos hdrA 1 (by omega)]; exact hgA1
  have hhA2 : hdrA[2]'(by omega) = xsA[2]! := by rw [← getElem!_pos hdrA 2 (by omega)]; exact hgA2
  have hhB0 : hdrB[0]'(by omega) = xsB[0]! := by rw [← getElem!_pos hdrB 0 (by omega)]; exact hgB0
  have hhB1 : hdrB[1]'(by omega) = xsB[1]! := by rw [← getElem!_pos hdrB 1 (by omega)]; exact hgB1
  have hhB2 : hdrB[2]'(by omega) = xsB[2]! := by rw [← getElem!_pos hdrB 2 (by omega)]; exact hgB2
  let nA := limbsVal (numA.take xsA[1]!.toNat)
  let dA := limbsVal (denA.take xsA[2]!.toNat)
  let nB := limbsVal (numB.take xsB[1]!.toNat)
  let dB := limbsVal (denB.take xsB[2]!.toNat)
  have haEq' : a = ratOfSigned (xsA[0]! == 1#64) nA dA := by
    dsimp [nA, dA]; rw [hnumATk _ hn1Le, hdenATk _ hd1Le]; exact haEq
  have hbEq' : b = ratOfSigned (xsB[0]! == 1#64) nB dB := by
    dsimp [nB, dB]; rw [hnumBTk _ hn2Le, hdenBTk _ hd2Le]; exact hbEq
  -- `if (n1 == 0 || n2 == 0)`
  intro ⟨Jzero, ⟨⟩⟩ ⟨hJzero, _⟩
  dsimp only
  have hZeroBranch : (xsA[1]! = 0#64 ∨ xsB[1]! = 0#64) → Jzero () mInit := by
    intro hzero
    apply hJzero () mInit
    refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
    refine wp_store_array64 (i := 0) (by dsimp [Arg.val, slotA]) (by omega) hmHdrA ?_
    intro m1 hm1
    refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
    refine wp_store_array64 (i := 1)
      (by dsimp [Arg.val, slotA]) (by rw [List.length_set]; omega) hm1 ?_
    intro m2 hm2
    refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
    refine wp_store_array64 (i := 2)
      (by dsimp [Arg.val, slotA]) (by simp [List.length_set]; omega) hm2 ?_
    intro m3 hm3
    dsimp only [Arg.val] at hm3
    rw [list_len3_set3 hhdrAL] at hm3
    have hm3Den : (array64 (slotA + 408#64) denA ⋆
        (array64 slotA [0#64, 0#64, 1#64] ⋆ array64 (slotA + 24#64) numA ⋆
          array64 slotB hdrB ⋆ array64 (slotB + 24#64) numB ⋆ array64 (slotB + 408#64) denB ⋆
          array64 scrBase p1 ⋆ array64 (scrBase + 800#64) p2 ⋆
          array64 (scrBase + 1600#64) t1 ⋆ array64 (scrBase + 2400#64) t2 ⋆
          array64 (scrBase + 3200#64) ga ⋆ array64 (scrBase + 4000#64) gb ⋆
          array64 (scrBase + 4800#64) q ⋆ array64 (scrBase + 5600#64) r ⋆
          array64 (scrBase + 6400#64) g ⋆
          array64 stkPtr pre ⋆ array64 (stkPtr + BitVec.ofNat 64 (8 * (99 * sp.toNat))) post ⋆
          array64 workPtr lhsSave ⋆ R)) m3 := by framecalc using hm3
    refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
    refine wp_store_array64 (i := 0)
      (by dsimp [Arg.val, slotA]; rw [BitVec.add_zero]) (by omega) hm3Den ?_
    intro m4 hm4
    rw [wp_ret]
    dsimp only [Arg.val] at hm4
    let denA1 := denA.set 0 1#64
    have hdenA1L : denA1.length = 48 := by simp [denA1, hdenAL]
    let xsA' := [0#64, 0#64, 1#64] ++ numA ++ denA1
    have hjA := bnSlot_join3 slotA [0#64, 0#64, 1#64] numA denA1 rfl hnumAL hdenA1L
    have hjS := bnStack_join_top2 stkPtr sp stkXs pre xsA' xsB post b a rest hsp2 hinv
      hpreDef hpostDef hjA.1 hxsBL
    dsimp only at hjS
    have hm4Scr : (bnScrMem scrBase p1 p2 t1 t2 ga gb q r g ⋆
        (array64 stkPtr (pre ++ xsA' ++ xsB ++ post) ⋆ array64 workPtr lhsSave ⋆ R)) m4 := by
      unfold bnScrMem; rw [← hjS.2.2, ← hjA.2, hspB]; dsimp [denA1]; framecalc using hm4
    have hm4Any := sep_mono (fun _ => bnScrMem_intro_any
      ⟨hp1L, hp2L, ht1L, ht2L, hgaL, hgbL, hqL, hrL, hgL⟩) hm4Scr
    have hac : (bnScrAny scrBase ⋆
        (array64 stkPtr (pre ++ xsA' ++ xsB ++ post) ⋆ array64 workPtr lhsSave ⋆ R)) =
        (array64 stkPtr (pre ++ xsA' ++ xsB ++ post) ⋆ array64 workPtr lhsSave ⋆
          bnScrAny (workPtr + 792#64) ⋆ R) := by dsimp only [scrBase]; ac_rfl
    refine hQ 1#64 _ m4 hjS.1 (Or.inr rfl) (fun _ => hjS.2.1 (a * b) ?_) (hac ▸ hm4Any)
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
      dsimp [denA1]
      rw [getElem!_pos _ 0 (by rw [List.length_set, hdenAL]; decide)]; simp)
  refine wp_step_cmp_i64 .eq ?_; rw [wp_jnz]; constructor
  · intro hn1B
    rw [wp_jump]
    dsimp only [Arg.val, CmpOp.evalBits] at hn1B
    exact hZeroBranch (Or.inl (hhA1 ▸ of_decide_eq_true hn1B))
  · intro _
    refine wp_step_cmp_i64 .eq ?_; rw [wp_jnz]; constructor
    · intro hn2B
      rw [wp_jump]
      dsimp only [Arg.val, CmpOp.evalBits] at hn2B
      exact hZeroBranch (Or.inr (hhB1 ▸ of_decide_eq_true hn2B))
    · intro _
      t_wp_unfold
      apply frat_bn_mul_call_wp hMul numA numB t2
        (by dsimp [Arg.val]; rw [hhA1]; omega)
        (by dsimp [Arg.val]; rw [hhB1]; omega)
        (by dsimp [Arg.val]; rw [hhA1, hhB1]; omega)
        (by dsimp [Arg.val]; rw [hhA1, hhB1]; omega)
        (by dsimp [Arg.val, slotA, slotB]; framecalc using hmFlat)
      intro t2' m1 ht2'L hlnLe ht2'V hm1
      dsimp only [Arg.val] at hlnLe ht2'V hm1 ⊢
      rw [hhA1, hhB1] at hlnLe ht2'V ⊢
      have hln_to : (BitVec.ofNat 64 (limbLenNat (nA * nB))).toNat = limbLenNat (nA * nB) := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by dsimp [nA, nB]; omega)]
      t_wp_unfold
      apply frat_bn_mul_call_wp hMul denA denB t1
        (by dsimp [Arg.val]; rw [hhA2]; omega)
        (by dsimp [Arg.val]; rw [hhB2]; omega)
        (by dsimp [Arg.val]; rw [hhA2, hhB2]; omega)
        (by dsimp [Arg.val]; rw [hhA2, hhB2]; omega)
        (by dsimp [Arg.val, slotA, slotB]; framecalc using hm1)
      intro t1' m2 ht1'L hldLe ht1'V hm2
      dsimp only [Arg.val] at hldLe ht1'V hm2 ⊢
      rw [hhA2, hhB2] at hldLe ht1'V ⊢
      have hld_to : (BitVec.ofNat 64 (limbLenNat (dA * dB))).toNat = limbLenNat (dA * dB) := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by dsimp [dA, dB]; omega)]
      t_wp_unfold
      have hxor := bv64_xor_sign
        (hs1Inv.elim Or.inl (fun h => Or.inr h.1))
        (hs2Inv.elim Or.inl (fun h => Or.inr h.1))
      have hm2Red : (array64 workPtr lhsSave ⋆
          bnScrMem (workPtr + 792#64) p1 p2 t1' t2' ga gb q r g ⋆
          array64 slotA xsA ⋆
          (array64 stkPtr pre ⋆ array64 slotB xsB ⋆
            array64 (stkPtr + BitVec.ofNat 64 (8 * (99 * sp.toNat))) post ⋆ R)) m2 := by
        unfold bnScrMem; rw [hspA, hspB]; framecalc using hm2
      apply frat_bn_reduce_call_wp hRed lhsSave p1 p2 t1' t2' ga gb q r g xsA
        (by dsimp [Arg.val]; rw [hhA0, hhB0]; exact hxor.1)
        (by dsimp [Arg.val]; rw [hln_to]; dsimp [nA, nB]; omega)
        (by dsimp [Arg.val]; rw [hld_to]; dsimp [dA, dB]; omega)
        hxsAL hlhsL
        ⟨hp1L, hp2L, by omega, by omega, hgaL, hgbL, hqL, hrL, hgL⟩
        (by dsimp [Arg.val]; exact hm2Red)
      intro rc xsA' m3 hxsA'L hrc hrcOk hm3
      rw [wp_ret]
      dsimp only [Arg.val] at hrcOk hm3
      have hjS := bnStack_join_top2 stkPtr sp stkXs pre xsA' xsB post b a rest hsp2 hinv
        hpreDef hpostDef hxsA'L hxsBL
      dsimp only at hjS
      have hm3Fin : (array64 stkPtr (pre ++ xsA' ++ xsB ++ post) ⋆
          array64 workPtr lhsSave ⋆ bnScrAny (workPtr + 792#64) ⋆ R) m3 := by
        rw [← hjS.2.2]; framecalc using hm3
      refine hQ rc _ m3 hjS.1 hrc (fun h1 => hjS.2.1 (a * b) ?_) hm3Fin
      have hslot' := (hrcOk h1).2
      have hdAPos : 0 < dA := by dsimp [dA]; rw [hdenATk _ hd1Le]; exact hd1Pos
      have hdBPos : 0 < dB := by dsimp [dB]; rw [hdenBTk _ hd2Le]; exact hd2Pos
      rw [hln_to, hld_to, ht2'V, ht1'V, hhA0, hhB0, hxor.2,
        ← ratOfSigned_mul hdAPos hdBPos, ← haEq', ← hbEq'] at hslot'
      exact hslot'

/-! ## 4. `frat_bn_pow_wp` -/

private theorem nat_pow_sq_pow (x : Nat) : ∀ k : Nat, (x * x) ^ k = x ^ (2 * k)
  | 0 => by simp
  | k + 1 => by
    rw [Nat.pow_succ, nat_pow_sq_pow x k, show 2 * (k + 1) = (2 * k + 1) + 1 by omega,
      Nat.pow_succ, Nat.pow_succ, ← Nat.mul_assoc]

private theorem nat_pow_odd_step {acc base e target : Nat}
    (h : acc * base ^ e = target) (hodd : e % 2 = 1) :
    (acc * base) * base ^ (2 * (e / 2)) = target := by
  have he : e = 2 * (e / 2) + 1 := by omega
  rw [Nat.mul_assoc, Nat.mul_comm base _, ← Nat.pow_succ, Nat.succ_eq_add_one, ← he]; exact h

private theorem nat_pow_even_step {acc base e target : Nat}
    (h : acc * base ^ e = target) (heven : e % 2 = 0) :
    acc * base ^ (2 * (e / 2)) = target := by
  have he : e = 2 * (e / 2) := by omega
  rw [← he]; exact h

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
  let scrBase := workPtr + 792#64
  have hRetErr : ∀ (p1' p2' t1' t2' q' r' : List (BitVec 64)) (mE : Mem 64),
      p1'.length = 100 → p2'.length = 100 → t1'.length = 100 → t2'.length = 100 →
      q'.length = 100 → r'.length = 100 →
      (array64 slotPtr slotXs ⋆ array64 workPtr lhsSave ⋆
        array64 scrBase p1' ⋆ array64 (scrBase + 800#64) p2' ⋆
        array64 (scrBase + 1600#64) t1' ⋆ array64 (scrBase + 2400#64) t2' ⋆
        array64 (scrBase + 3200#64) ga ⋆ array64 (scrBase + 4000#64) gb ⋆
        array64 (scrBase + 4800#64) q' ⋆ array64 (scrBase + 5600#64) r' ⋆
        array64 (scrBase + 6400#64) g0 ⋆ R) mE →
      Q (0#64, ()) mE := by
    intro p1' p2' t1' t2' q' r' mE hp1' hp2' ht1' ht2' hq' hr' hmE
    have hmScr : (bnScrMem scrBase p1' p2' t1' t2' ga gb q' r' g0 ⋆
        (array64 slotPtr slotXs ⋆ array64 workPtr lhsSave ⋆ R)) mE := by
      unfold bnScrMem; framecalc using hmE
    have hmAny := sep_mono (fun _ => bnScrMem_intro_any
      ⟨hp1', hp2', ht1', ht2', hgaL, hgbL, hq', hr', hgL⟩) hmScr
    have hac : (bnScrAny scrBase ⋆ (array64 slotPtr slotXs ⋆ array64 workPtr lhsSave ⋆ R)) =
        (array64 slotPtr slotXs ⋆ array64 workPtr lhsSave ⋆ bnScrAny (workPtr + 792#64) ⋆ R) := by
      dsimp only [scrBase]; ac_rfl
    exact hQ 0#64 slotXs mE hslLen (Or.inl rfl) (by simp) (hac ▸ hmAny)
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
        (array64 slotPtr slotXs ⋆ array64 workPtr lhsSave ⋆
          array64 scrBase p1C ⋆ array64 (scrBase + 800#64) p2C ⋆
          array64 (scrBase + 1600#64) t1C ⋆ array64 (scrBase + 2400#64) t2C ⋆
          array64 (scrBase + 3200#64) ga ⋆ array64 (scrBase + 4000#64) gb ⋆
          array64 (scrBase + 4800#64) qC ⋆ array64 (scrBase + 5600#64) rC ⋆
          array64 (scrBase + 6400#64) g0 ⋆ R) mL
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
          (array64 slotPtr slotXs ⋆ array64 workPtr lhsSave ⋆
            array64 scrBase p1C ⋆ array64 (scrBase + 800#64) p2C ⋆
            array64 (scrBase + 1600#64) t1_1 ⋆ array64 (scrBase + 2400#64) t2_1 ⋆
            array64 (scrBase + 3200#64) ga ⋆ array64 (scrBase + 4000#64) gb ⋆
            array64 (scrBase + 4800#64) q_1 ⋆ array64 (scrBase + 5600#64) r_1 ⋆
            array64 (scrBase + 6400#64) g0 ⋆ R) m1 →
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
        · -- exp >> 1 > 0: square baseN and baseD
          intro _
          apply frat_bn_copy_call_wp hCopy r_1 p1C
            (by dsimp [Arg.val]; omega) (by dsimp [Arg.val]; omega)
            (by dsimp [Arg.val]; framecalc using hm1)
          intro m2 hm2
          dsimp only [Arg.val] at hm2
          obtain ⟨r_2, hr_2Def⟩ : ∃ l, l = p1C.take bnC.toNat ++ r_1.drop bnC.toNat := ⟨_, rfl⟩
          rw [← hr_2Def] at hm2
          have hr_2L : r_2.length = 100 := by
            rw [hr_2Def, list_take_drop_len (by omega) (by omega), hr_1L]
          have hr_2V : limbsVal (r_2.take bnC.toNat) = baseN := by
            rw [hr_2Def, list_take_drop_take (by omega), hp1CV]
          apply frat_bn_mul_call_wp hMul p1C r_2 q_1
            (by dsimp [Arg.val]; omega) (by dsimp [Arg.val]; omega)
            (by dsimp [Arg.val]; omega) (by dsimp [Arg.val]; omega)
            (by dsimp [Arg.val]; framecalc using hm2)
          intro q_2 m3 hq_2L hq_2Bnd hq_2V hm3
          dsimp only [Arg.val] at hq_2Bnd hq_2V hm3 ⊢
          rw [hp1CV, hr_2V] at hq_2Bnd hq_2V ⊢
          have hsqn100 : limbLenNat (baseN * baseN) ≤ 100 := by omega
          have hsqn_to : (BitVec.ofNat 64 (limbLenNat (baseN * baseN))).toNat =
              limbLenNat (baseN * baseN) := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          refine wp_step_cmp_i64 .ugt ?_; rw [wp_jnz]; constructor
          · intro _; rw [wp_ret]
            exact hRetErr p1C p2C t1_1 t2_1 q_2 r_2 m3 hp1CL hp2CL ht1_1L ht2_1L
              (by omega) hr_2L (by framecalc using hm3)
          · intro hsqn48B
            dsimp only [Arg.val, CmpOp.evalBits, BitVec.ult] at hsqn48B
            have hsqn48 : limbLenNat (baseN * baseN) ≤ 48 := by
              have h := of_decide_eq_false hsqn48B
              rw [hsqn_to] at h; change ¬ (48 < limbLenNat (baseN * baseN)) at h; omega
            apply frat_bn_copy_call_wp hCopy p1C q_2
              (by dsimp [Arg.val]; rw [hsqn_to]; omega)
              (by dsimp [Arg.val]; rw [hsqn_to]; omega)
              (by dsimp [Arg.val]; framecalc using hm3)
            intro m4 hm4
            dsimp only [Arg.val] at hm4
            rw [hsqn_to] at hm4
            obtain ⟨p1_1, hp1_1Def⟩ : ∃ l, l = q_2.take (limbLenNat (baseN * baseN)) ++
                p1C.drop (limbLenNat (baseN * baseN)) := ⟨_, rfl⟩
            rw [← hp1_1Def] at hm4
            have hp1_1L : p1_1.length = 100 := by
              rw [hp1_1Def, list_take_drop_len (by omega) (by omega), hp1CL]
            have hp1_1V : limbsVal (p1_1.take (limbLenNat (baseN * baseN))) = baseN * baseN := by
              rw [hp1_1Def, list_take_drop_take (by omega), hq_2V]
            apply frat_bn_copy_call_wp hCopy r_2 p2C
              (by dsimp [Arg.val]; omega) (by dsimp [Arg.val]; omega)
              (by dsimp [Arg.val]; framecalc using hm4)
            intro m5 hm5
            dsimp only [Arg.val] at hm5
            obtain ⟨r_3, hr_3Def⟩ : ∃ l, l = p2C.take bdC.toNat ++ r_2.drop bdC.toNat := ⟨_, rfl⟩
            rw [← hr_3Def] at hm5
            have hr_3L : r_3.length = 100 := by
              rw [hr_3Def, list_take_drop_len (by omega) (by omega), hr_2L]
            have hr_3V : limbsVal (r_3.take bdC.toNat) = baseD := by
              rw [hr_3Def, list_take_drop_take (by omega), hp2CV]
            apply frat_bn_mul_call_wp hMul p2C r_3 q_2
              (by dsimp [Arg.val]; omega) (by dsimp [Arg.val]; omega)
              (by dsimp [Arg.val]; omega) (by dsimp [Arg.val]; omega)
              (by dsimp [Arg.val]; framecalc using hm5)
            intro q_3 m6 hq_3L hq_3Bnd hq_3V hm6
            dsimp only [Arg.val] at hq_3Bnd hq_3V hm6 ⊢
            rw [hp2CV, hr_3V] at hq_3Bnd hq_3V ⊢
            have hsqd_to : (BitVec.ofNat 64 (limbLenNat (baseD * baseD))).toNat =
                limbLenNat (baseD * baseD) := by
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
            refine wp_step_cmp_i64 .ugt ?_; rw [wp_jnz]; constructor
            · intro _; rw [wp_ret]
              exact hRetErr p1_1 p2C t1_1 t2_1 q_3 r_3 m6 hp1_1L hp2CL ht1_1L ht2_1L
                (by omega) hr_3L (by framecalc using hm6)
            · intro hsqd48B
              dsimp only [Arg.val, CmpOp.evalBits, BitVec.ult] at hsqd48B
              have hsqd48 : limbLenNat (baseD * baseD) ≤ 48 := by
                have h := of_decide_eq_false hsqd48B
                rw [hsqd_to] at h; change ¬ (48 < limbLenNat (baseD * baseD)) at h; omega
              apply frat_bn_copy_call_wp hCopy p2C q_3
                (by dsimp [Arg.val]; rw [hsqd_to]; omega)
                (by dsimp [Arg.val]; rw [hsqd_to]; omega)
                (by dsimp [Arg.val]; framecalc using hm6)
              intro m7 hm7
              rw [wp_jump]
              dsimp only [vals, Arg.val] at hm7 ⊢
              apply hJsq _ m7
              rw [wp_jump]
              dsimp only [vals, Arg.val] at hm7 ⊢
              rw [hsqd_to] at hm7
              obtain ⟨p2_1, hp2_1Def⟩ : ∃ l, l = q_3.take (limbLenNat (baseD * baseD)) ++
                  p2C.drop (limbLenNat (baseD * baseD)) := ⟨_, rfl⟩
              rw [← hp2_1Def] at hm7
              have hp2_1L : p2_1.length = 100 := by
                rw [hp2_1Def, list_take_drop_len (by omega) (by omega), hp2CL]
              have hp2_1V : limbsVal (p2_1.take (limbLenNat (baseD * baseD))) = baseD * baseD := by
                rw [hp2_1Def, list_take_drop_take (by omega), hq_3V]
              exact hIH (expC.toNat / 2) _ m7 (by omega)
                ⟨accN1, accD1, baseN * baseN, baseD * baseD, p1_1, p2_1, t1_1, t2_1, q_3, r_3,
                  hsh_to.symm, hp1_1L, hp2_1L, ht1_1L, ht2_1L, by omega, hr_3L,
                  by rw [hsqn_to]; exact hsqn48, by rw [hsqd_to]; exact hsqd48, han1Le, had1Le,
                  by rw [hsqn_to]; exact hp1_1V, by rw [hsqd_to]; exact hp2_1V, ht2_1V, ht1_1V,
                  by rw [hsh_to, nat_pow_sq_pow]; exact hpowN1,
                  by rw [hsh_to, nat_pow_sq_pow]; exact hpowD1,
                  by framecalc using hm7⟩
        · -- exp >> 1 == 0
          intro hsh0B
          rw [wp_jump]
          dsimp only [vals, Arg.val, CmpOp.evalBits, BitVec.ult] at hsh0B ⊢
          apply hJsq _ m1
          rw [wp_jump]
          dsimp only [vals, Arg.val]
          have hsh0 : expC.toNat / 2 = 0 := by
            have h := of_decide_eq_false hsh0B
            rw [hsh_to, show (0#64).toNat = 0 from rfl] at h; omega
          exact hIH 0 _ m1 (by omega)
            ⟨accN1, accD1, baseN, baseD, p1C, p2C, t1_1, t2_1, q_1, r_1,
              (hsh_to.trans hsh0).symm, hp1CL, hp2CL, ht1_1L, ht2_1L, hq_1L, hr_1L,
              hbnLe, hbdLe, han1Le, had1Le, hp1CV, hp2CV, ht2_1V, ht1_1V,
              by rw [hsh_to, hsh0]; simpa [hsh0] using hpowN1,
              by rw [hsh_to, hsh0]; simpa [hsh0] using hpowD1,
              hm1⟩
      -- Odd check `if ((exp & 1) != 0)`
      refine wp_step_and_i64 ?_; refine wp_step_cmp_i64 .ne ?_; rw [wp_jnz]; constructor
      · intro hoddB
        dsimp only [Arg.val, CmpOp.evalBits] at hoddB
        have hodd : expC.toNat % 2 = 1 := by
          have h := of_decide_eq_true hoddB
          by_cases hm : expC.toNat % 2 = 0
          · exfalso; apply h; apply BitVec.eq_of_toNat_eq
            simp [BitVec.toNat_and, Nat.and_one_is_mod, hm]
          · omega
        apply frat_bn_copy_call_wp hCopy rC t2C
          (by dsimp [Arg.val]; omega) (by dsimp [Arg.val]; omega)
          (by dsimp [Arg.val]; framecalc using hmL)
        intro m1 hm1
        dsimp only [Arg.val] at hm1
        obtain ⟨r_1, hr_1Def⟩ : ∃ l, l = t2C.take anC.toNat ++ rC.drop anC.toNat := ⟨_, rfl⟩
        rw [← hr_1Def] at hm1
        have hr_1L : r_1.length = 100 := by
          rw [hr_1Def, list_take_drop_len (by omega) (by omega), hrCL]
        have hr_1V : limbsVal (r_1.take anC.toNat) = accN := by
          rw [hr_1Def, list_take_drop_take (by omega), ht2CV]
        apply frat_bn_mul_call_wp hMul r_1 p1C qC
          (by dsimp [Arg.val]; omega) (by dsimp [Arg.val]; omega)
          (by dsimp [Arg.val]; omega) (by dsimp [Arg.val]; omega)
          (by dsimp [Arg.val]; framecalc using hm1)
        intro q_1 m2 hq_1L hq_1Bnd hq_1V hm2
        dsimp only [Arg.val] at hq_1Bnd hq_1V hm2 ⊢
        rw [hr_1V, hp1CV] at hq_1Bnd hq_1V ⊢
        have hpn_to : (BitVec.ofNat 64 (limbLenNat (accN * baseN))).toNat =
            limbLenNat (accN * baseN) := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        refine wp_step_cmp_i64 .ugt ?_; rw [wp_jnz]; constructor
        · intro _; rw [wp_ret]
          exact hRetErr p1C p2C t1C t2C q_1 r_1 m2 hp1CL hp2CL ht1CL ht2CL
            (by omega) hr_1L (by framecalc using hm2)
        · intro hpn48B
          dsimp only [Arg.val, CmpOp.evalBits, BitVec.ult] at hpn48B
          have hpn48 : limbLenNat (accN * baseN) ≤ 48 := by
            have h := of_decide_eq_false hpn48B
            rw [hpn_to] at h; change ¬ (48 < limbLenNat (accN * baseN)) at h; omega
          apply frat_bn_copy_call_wp hCopy t2C q_1
            (by dsimp [Arg.val]; rw [hpn_to]; omega)
            (by dsimp [Arg.val]; rw [hpn_to]; omega)
            (by dsimp [Arg.val]; framecalc using hm2)
          intro m3 hm3
          dsimp only [Arg.val] at hm3
          rw [hpn_to] at hm3
          obtain ⟨t2_1, ht2_1Def⟩ : ∃ l, l = q_1.take (limbLenNat (accN * baseN)) ++
              t2C.drop (limbLenNat (accN * baseN)) := ⟨_, rfl⟩
          rw [← ht2_1Def] at hm3
          have ht2_1L : t2_1.length = 100 := by
            rw [ht2_1Def, list_take_drop_len (by omega) (by omega), ht2CL]
          have ht2_1V : limbsVal (t2_1.take (limbLenNat (accN * baseN))) = accN * baseN := by
            rw [ht2_1Def, list_take_drop_take (by omega), hq_1V]
          apply frat_bn_copy_call_wp hCopy r_1 t1C
            (by dsimp [Arg.val]; omega) (by dsimp [Arg.val]; omega)
            (by dsimp [Arg.val]; framecalc using hm3)
          intro m4 hm4
          dsimp only [Arg.val] at hm4
          obtain ⟨r_2, hr_2Def⟩ : ∃ l, l = t1C.take adC.toNat ++ r_1.drop adC.toNat := ⟨_, rfl⟩
          rw [← hr_2Def] at hm4
          have hr_2L : r_2.length = 100 := by
            rw [hr_2Def, list_take_drop_len (by omega) (by omega), hr_1L]
          have hr_2V : limbsVal (r_2.take adC.toNat) = accD := by
            rw [hr_2Def, list_take_drop_take (by omega), ht1CV]
          apply frat_bn_mul_call_wp hMul r_2 p2C q_1
            (by dsimp [Arg.val]; omega) (by dsimp [Arg.val]; omega)
            (by dsimp [Arg.val]; omega) (by dsimp [Arg.val]; omega)
            (by dsimp [Arg.val]; framecalc using hm4)
          intro q_2 m5 hq_2L hq_2Bnd hq_2V hm5
          dsimp only [Arg.val] at hq_2Bnd hq_2V hm5 ⊢
          rw [hr_2V, hp2CV] at hq_2Bnd hq_2V ⊢
          have hpd_to : (BitVec.ofNat 64 (limbLenNat (accD * baseD))).toNat =
              limbLenNat (accD * baseD) := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          refine wp_step_cmp_i64 .ugt ?_; rw [wp_jnz]; constructor
          · intro _; rw [wp_ret]
            exact hRetErr p1C p2C t1C t2_1 q_2 r_2 m5 hp1CL hp2CL ht1CL ht2_1L
              (by omega) hr_2L (by framecalc using hm5)
          · intro hpd48B
            dsimp only [Arg.val, CmpOp.evalBits, BitVec.ult] at hpd48B
            have hpd48 : limbLenNat (accD * baseD) ≤ 48 := by
              have h := of_decide_eq_false hpd48B
              rw [hpd_to] at h; change ¬ (48 < limbLenNat (accD * baseD)) at h; omega
            apply frat_bn_copy_call_wp hCopy t1C q_2
              (by dsimp [Arg.val]; rw [hpd_to]; omega)
              (by dsimp [Arg.val]; rw [hpd_to]; omega)
              (by dsimp [Arg.val]; framecalc using hm5)
            intro m6 hm6
            rw [wp_jump]
            dsimp only [vals, Arg.val] at hm6 ⊢
            rw [hpd_to] at hm6
            obtain ⟨t1_1, ht1_1Def⟩ : ∃ l, l = q_2.take (limbLenNat (accD * baseD)) ++
                t1C.drop (limbLenNat (accD * baseD)) := ⟨_, rfl⟩
            rw [← ht1_1Def] at hm6
            have ht1_1L : t1_1.length = 100 := by
              rw [ht1_1Def, list_take_drop_len (by omega) (by omega), ht1CL]
            have ht1_1V : limbsVal (t1_1.take (limbLenNat (accD * baseD))) = accD * baseD := by
              rw [ht1_1Def, list_take_drop_take (by omega), hq_2V]
            exact hAfterOdd _ _ (accN * baseN) (accD * baseD) t1_1 t2_1 q_2 r_2 m6
              ht1_1L ht2_1L (by omega) hr_2L
              (by rw [hpn_to]; exact hpn48) (by rw [hpd_to]; exact hpd48)
              (by rw [hpn_to]; exact ht2_1V) (by rw [hpd_to]; exact ht1_1V)
              (nat_pow_odd_step hpowN hodd) (nat_pow_odd_step hpowD hodd)
              (by framecalc using hm6)
      · intro hevenB; rw [wp_jump]; dsimp only [vals, Arg.val, CmpOp.evalBits] at hevenB ⊢
        have heven : expC.toNat % 2 = 0 := by
          have h := Classical.not_not.mp (of_decide_eq_false hevenB)
          simpa [BitVec.toNat_and, Nat.and_one_is_mod] using congrArg BitVec.toNat h
        exact hAfterOdd anC adC accN accD t1C t2C qC rC mL ht1CL ht2CL hqCL hrCL hanLe hadLe
          ht2CV ht1CV (nat_pow_even_step hpowN heven) (nat_pow_even_step hpowD heven) hmL
    · intro hexp0B; dsimp only [Arg.val, CmpOp.evalBits, BitVec.ult] at hexp0B
      have hexpC0 : expC.toNat = 0 := by
        have h := of_decide_eq_false hexp0B; rw [show (0#64).toNat = 0 from rfl] at h; omega
      rw [hexpC0, Nat.pow_zero, Nat.mul_one] at hpowN hpowD
      have hmLRed : (array64 workPtr lhsSave ⋆
          bnScrMem (workPtr + 792#64) p1C p2C t1C t2C ga gb qC rC g0 ⋆
          array64 slotPtr slotXs ⋆ R) mL := by
        unfold bnScrMem; dsimp only [scrBase] at hmL; framecalc using hmL
      apply frat_bn_reduce_call_wp hRed lhsSave p1C p2C t1C t2C ga gb qC rC g0 slotXs
        (by dsimp [Arg.val]; exact hrs) (by dsimp [Arg.val]; omega) (by dsimp [Arg.val]; omega)
        hslLen hlhsL ⟨hp1CL, hp2CL, ht1CL, ht2CL, hgaL, hgbL, hqCL, hrCL, hgL⟩
        (by dsimp [Arg.val]; exact hmLRed)
      intro rc slotXs' mF hsl'L hrc hrcOk hmF; rw [wp_ret]; dsimp only [Arg.val] at hrcOk hmF
      have hac : (array64 workPtr lhsSave ⋆ bnScrAny (workPtr + 792#64) ⋆
          array64 slotPtr slotXs' ⋆ R) =
          (array64 slotPtr slotXs' ⋆ array64 workPtr lhsSave ⋆
            bnScrAny (workPtr + 792#64) ⋆ R) := by ac_rfl
      refine hQ rc slotXs' mF hsl'L hrc (fun h1 => ?_) (hac ▸ hmF)
      have hsl' := (hrcOk h1).2; rwa [ht2CV, ht1CV, hpowN, hpowD, ← hrsPow] at hsl'
  · intro Jloop hJloop; rw [wp_jump]; unfold bnScrMem at hmInit
    exact hJloop exp0.toNat (exp0, bn0, bd0, 1#64, 1#64, ()) mInit
      ⟨1, 1, n0, d0, p1Init, p2Init, t1Init, t2Init, q0, r0, rfl, hp1L, hp2L, ht1L, ht2L, hqL, hrL,
        hbn0Le, hbd0Le, by decide, by decide, hp1V, hp2V, ht2V, ht1V, by simp, by simp,
        by dsimp only [scrBase]; framecalc using hmInit⟩

public theorem frat_bn_pow_wp (Γ : Env)
    (hCopy : Γ.Has "bn_copy" bnCopySpec)
    (hMul : Γ.Has "bn_mul" bnMulSpec)
    (hRed : Γ.Has "frat_bn_reduce_and_store" fratBnReduceAndStoreSpec) :
    ∀ xs m Q X, fratBnPowSpec xs m Q X →
      Func.wp Γ frat_bn_pow.body xs m Q X := by
  rintro ⟨slotPtr, exp0, workPtr, ⟨⟩⟩ m Q X
    ⟨slotXs, lhsSave, a, R, hslot, hlhsL, hm, hQ⟩
  rcases hslot with ⟨hslLen, hnLe, _, hdLe, hllN, _, hsInv, hdPos, haEq⟩
  obtain ⟨hdr, num, den, _, _, _, hhdrL, hnumL, hdenL, hg0, hg1, hg2,
    hnumTk, hdenTk, hspS⟩ := bnSlot_split3 slotPtr slotXs hslLen
  let scrBase := workPtr + 792#64
  have hmUnpack : (bnScrAny scrBase ⋆
      (array64 slotPtr slotXs ⋆ array64 workPtr lhsSave ⋆ R)) m := by
    have hac : (array64 slotPtr slotXs ⋆ array64 workPtr lhsSave ⋆
        bnScrAny (workPtr + 792#64) ⋆ R) =
        (bnScrAny scrBase ⋆ (array64 slotPtr slotXs ⋆ array64 workPtr lhsSave ⋆ R)) := by
      dsimp only [scrBase]; ac_rfl
    exact hac ▸ hm
  clear hm
  obtain ⟨p1, p2, t1, t2, ga, gb, q, r, g,
    ⟨hp1L, hp2L, ht1L, ht2L, hgaL, hgbL, hqL, hrL, hgL⟩, hm0⟩ := unpack_bnScrAny hmUnpack
  clear hmUnpack
  let mInit := m
  have hmFlat : (array64 slotPtr hdr ⋆ (array64 (slotPtr + 24#64) num ⋆
      array64 (slotPtr + 408#64) den ⋆
      array64 scrBase p1 ⋆ array64 (scrBase + 800#64) p2 ⋆
      array64 (scrBase + 1600#64) t1 ⋆ array64 (scrBase + 2400#64) t2 ⋆
      array64 (scrBase + 3200#64) ga ⋆ array64 (scrBase + 4000#64) gb ⋆
      array64 (scrBase + 4800#64) q ⋆ array64 (scrBase + 5600#64) r ⋆
      array64 (scrBase + 6400#64) g ⋆
      array64 workPtr lhsSave ⋆ R)) mInit := by
    unfold bnScrMem at hm0; rw [hspS] at hm0; framecalc using hm0
  clear hm0
  change wp Γ Q X _ mInit
  dsimp only [Func.wp, frat_bn_pow, frat_bn_pow_body]
  refine wp_step_cmp_i64 .eq ?_; rw [wp_jnz]; constructor
  · -- exp == 0: store 1/1
    intro hexp0B
    dsimp only [Arg.val, CmpOp.evalBits] at hexp0B
    have hexp0 : exp0.toNat = 0 := by have h := of_decide_eq_true hexp0B; subst h; rfl
    refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
    refine wp_store_array64 (i := 0) (by dsimp [Arg.val]) (by omega) hmFlat ?_
    intro m1 hm1
    refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
    refine wp_store_array64 (i := 1) (by dsimp [Arg.val]) (by rw [List.length_set]; omega) hm1 ?_
    intro m2 hm2
    refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
    refine wp_store_array64 (i := 2) (by dsimp [Arg.val]) (by simp [List.length_set]; omega) hm2 ?_
    intro m3 hm3
    dsimp only [Arg.val] at hm3
    rw [list_len3_set3 hhdrL] at hm3
    have hm3Num : (array64 (slotPtr + 24#64) num ⋆
        (array64 slotPtr [0#64, 1#64, 1#64] ⋆ array64 (slotPtr + 408#64) den ⋆
          array64 scrBase p1 ⋆ array64 (scrBase + 800#64) p2 ⋆
          array64 (scrBase + 1600#64) t1 ⋆ array64 (scrBase + 2400#64) t2 ⋆
          array64 (scrBase + 3200#64) ga ⋆ array64 (scrBase + 4000#64) gb ⋆
          array64 (scrBase + 4800#64) q ⋆ array64 (scrBase + 5600#64) r ⋆
          array64 (scrBase + 6400#64) g ⋆ array64 workPtr lhsSave ⋆ R)) m3 := by
      framecalc using hm3
    refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
    refine wp_store_array64 (i := 0)
      (by dsimp [Arg.val]; rw [BitVec.add_zero]) (by omega) hm3Num ?_
    intro m4 hm4
    dsimp only [Arg.val] at hm4
    let num1 := num.set 0 1#64
    have hnum1L : num1.length = 48 := by simp [num1, hnumL]
    have hm4Den : (array64 (slotPtr + 408#64) den ⋆
        (array64 slotPtr [0#64, 1#64, 1#64] ⋆ array64 (slotPtr + 24#64) num1 ⋆
          array64 scrBase p1 ⋆ array64 (scrBase + 800#64) p2 ⋆
          array64 (scrBase + 1600#64) t1 ⋆ array64 (scrBase + 2400#64) t2 ⋆
          array64 (scrBase + 3200#64) ga ⋆ array64 (scrBase + 4000#64) gb ⋆
          array64 (scrBase + 4800#64) q ⋆ array64 (scrBase + 5600#64) r ⋆
          array64 (scrBase + 6400#64) g ⋆ array64 workPtr lhsSave ⋆ R)) m4 := by
      dsimp [num1]; framecalc using hm4
    refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
    refine wp_store_array64 (i := 0)
      (by dsimp [Arg.val]; rw [BitVec.add_zero]) (by omega) hm4Den ?_
    intro m5 hm5
    rw [wp_ret]
    dsimp only [Arg.val] at hm5
    let den1 := den.set 0 1#64
    have hden1L : den1.length = 48 := by simp [den1, hdenL]
    have hj := bnSlot_join3 slotPtr [0#64, 1#64, 1#64] num1 den1 rfl hnum1L hden1L
    have hm5Scr : (bnScrMem scrBase p1 p2 t1 t2 ga gb q r g ⋆
        (array64 slotPtr ([0#64, 1#64, 1#64] ++ num1 ++ den1) ⋆ array64 workPtr lhsSave ⋆ R)) m5 :=
      by unfold bnScrMem; rw [← hj.2]; dsimp [den1]; framecalc using hm5
    have hm5Any := sep_mono (fun _ => bnScrMem_intro_any
      ⟨hp1L, hp2L, ht1L, ht2L, hgaL, hgbL, hqL, hrL, hgL⟩) hm5Scr
    have hac : (bnScrAny scrBase ⋆
        (array64 slotPtr ([0#64, 1#64, 1#64] ++ num1 ++ den1) ⋆ array64 workPtr lhsSave ⋆ R)) =
        (array64 slotPtr ([0#64, 1#64, 1#64] ++ num1 ++ den1) ⋆ array64 workPtr lhsSave ⋆
          bnScrAny (workPtr + 792#64) ⋆ R) := by dsimp only [scrBase]; ac_rfl
    refine hQ 1#64 _ m5 hj.1 (Or.inr rfl) (fun _ => ?_) (hac ▸ hm5Any)
    rw [hexp0, Rat.pow_zero]
    exact bnSlotInv_one hnum1L hden1L
      (by dsimp [num1]; rw [getElem!_pos _ 0 (by rw [List.length_set, hnumL]; decide)]; simp)
      (by dsimp [den1]; rw [getElem!_pos _ 0 (by rw [List.length_set, hdenL]; decide)]; simp)
  · -- exp > 0
    intro hexpNzB
    dsimp only [Arg.val, CmpOp.evalBits] at hexpNzB
    have hexpNz : exp0.toNat ≠ 0 := fun h0 =>
      of_decide_eq_false hexpNzB (BitVec.eq_of_toNat_eq h0)
    refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
    refine wp_load_array64 (i := 0) (by dsimp [Arg.val]) (by omega) hmFlat ?_
    refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
    refine wp_load_array64 (i := 1) (by dsimp [Arg.val]) (by omega) hmFlat ?_
    refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
    refine wp_load_array64 (i := 2) (by dsimp [Arg.val]) (by omega) hmFlat ?_
    have hh0 : hdr[0]'(by omega) = slotXs[0]! := by rw [← getElem!_pos hdr 0 (by omega)]; exact hg0
    have hh1 : hdr[1]'(by omega) = slotXs[1]! := by rw [← getElem!_pos hdr 1 (by omega)]; exact hg1
    have hh2 : hdr[2]'(by omega) = slotXs[2]! := by rw [← getElem!_pos hdr 2 (by omega)]; exact hg2
    refine wp_step_cmp_i64 .eq ?_; rw [wp_jnz]; constructor
    · -- bn == 0 (`a = 0`, `0 ^ exp0 = 0`)
      intro hbn0B
      dsimp only [Arg.val, CmpOp.evalBits] at hbn0B
      have hbn0 : slotXs[1]! = 0#64 := hh1 ▸ of_decide_eq_true hbn0B
      refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
      refine wp_store_array64 (i := 0) (by dsimp [Arg.val]) (by omega) hmFlat ?_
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
      have hm3Den : (array64 (slotPtr + 408#64) den ⋆
          (array64 slotPtr [0#64, 0#64, 1#64] ⋆ array64 (slotPtr + 24#64) num ⋆
            array64 scrBase p1 ⋆ array64 (scrBase + 800#64) p2 ⋆
            array64 (scrBase + 1600#64) t1 ⋆ array64 (scrBase + 2400#64) t2 ⋆
            array64 (scrBase + 3200#64) ga ⋆ array64 (scrBase + 4000#64) gb ⋆
            array64 (scrBase + 4800#64) q ⋆ array64 (scrBase + 5600#64) r ⋆
            array64 (scrBase + 6400#64) g ⋆ array64 workPtr lhsSave ⋆ R)) m3 := by
        framecalc using hm3
      refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
      refine wp_store_array64 (i := 0)
        (by dsimp [Arg.val]; rw [BitVec.add_zero]) (by omega) hm3Den ?_
      intro m4 hm4
      rw [wp_ret]
      dsimp only [Arg.val] at hm4
      let den1 := den.set 0 1#64
      have hden1L : den1.length = 48 := by simp [den1, hdenL]
      have hj := bnSlot_join3 slotPtr [0#64, 0#64, 1#64] num den1 rfl hnumL hden1L
      have hm4Scr : (bnScrMem scrBase p1 p2 t1 t2 ga gb q r g ⋆
          (array64 slotPtr ([0#64, 0#64, 1#64] ++ num ++ den1) ⋆ array64 workPtr lhsSave ⋆ R)) m4 :=
        by unfold bnScrMem; rw [← hj.2]; dsimp [den1]; framecalc using hm4
      have hm4Any := sep_mono (fun _ => bnScrMem_intro_any
        ⟨hp1L, hp2L, ht1L, ht2L, hgaL, hgbL, hqL, hrL, hgL⟩) hm4Scr
      have hac : (bnScrAny scrBase ⋆
          (array64 slotPtr ([0#64, 0#64, 1#64] ++ num ++ den1) ⋆ array64 workPtr lhsSave ⋆ R)) =
          (array64 slotPtr ([0#64, 0#64, 1#64] ++ num ++ den1) ⋆ array64 workPtr lhsSave ⋆
            bnScrAny (workPtr + 792#64) ⋆ R) := by dsimp only [scrBase]; ac_rfl
      refine hQ 1#64 _ m4 hj.1 (Or.inr rfl) (fun _ => ?_) (hac ▸ hm4Any)
      have ha0 : a = 0 := by
        rw [haEq, hbn0, BitVec.toNat_zero,
          show slotXs.extract 3 3 = [] by simp [List.extract_eq_take_drop],
          limbsVal_nil, ratOfSigned_zero_num]
      have h0pow : (0 : Rat) ^ exp0.toNat = 0 := by
        cases h : exp0.toNat with
        | zero => exact absurd h hexpNz
        | succ k => rw [Rat.pow_succ, Rat.mul_zero]
      rw [ha0, h0pow]
      exact bnSlotInv_zero hnumL hden1L
        (by dsimp [den1]; rw [getElem!_pos _ 0 (by rw [List.length_set, hdenL]; decide)]; simp)
    · -- exp > 0 && bn > 0
      intro _
      t_wp_unfold
      intro ⟨Jrs, ⟨⟩⟩ ⟨hJrs, _⟩
      dsimp only
      let n0 := limbsVal (num.take slotXs[1]!.toNat)
      let d0 := limbsVal (den.take slotXs[2]!.toNat)
      have haEq' : a = ratOfSigned (slotXs[0]! == 1#64) n0 d0 := by
        dsimp [n0, d0]; rw [hnumTk _ hnLe, hdenTk _ hdLe]; exact haEq
      have hd0Pos : 0 < d0 := by dsimp [d0]; rw [hdenTk _ hdLe]; exact hdPos
      have hAfterRs : ∀ rs : BitVec 64,
          (rs = 0#64 ∨ rs = 1#64) →
          (rs == 1#64) = (if decide (exp0.toNat % 2 = 1) then (slotXs[0]! == 1#64) else false) →
          Jrs (rs, ()) mInit := by
        intro rs hrs hrsB
        apply hJrs (rs, ()) mInit
        t_wp_unfold
        apply frat_bn_copy_call_wp hCopy p1 num
          (by dsimp [Arg.val]; rw [hh1]; omega)
          (by dsimp [Arg.val]; rw [hh1]; omega)
          (by dsimp [Arg.val]; framecalc using hmFlat)
        intro m1 hm1
        dsimp only [Arg.val] at hm1
        rw [hh1] at hm1
        obtain ⟨p1_0, hp1_0Def⟩ :
            ∃ l, l = num.take slotXs[1]!.toNat ++ p1.drop slotXs[1]!.toNat := ⟨_, rfl⟩
        rw [← hp1_0Def] at hm1
        have hp1_0L : p1_0.length = 100 := by
          rw [hp1_0Def, list_take_drop_len (by omega) (by omega), hp1L]
        have hp1_0V : limbsVal (p1_0.take slotXs[1]!.toNat) = n0 := by
          rw [hp1_0Def, list_take_drop_take (by omega)]
        t_wp_unfold
        apply frat_bn_copy_call_wp hCopy p2 den
          (by dsimp [Arg.val]; rw [hh2]; omega)
          (by dsimp [Arg.val]; rw [hh2]; omega)
          (by dsimp [Arg.val]; framecalc using hm1)
        intro m2 hm2
        dsimp only [Arg.val] at hm2
        rw [hh2] at hm2
        obtain ⟨p2_0, hp2_0Def⟩ :
            ∃ l, l = den.take slotXs[2]!.toNat ++ p2.drop slotXs[2]!.toNat := ⟨_, rfl⟩
        rw [← hp2_0Def] at hm2
        have hp2_0L : p2_0.length = 100 := by
          rw [hp2_0Def, list_take_drop_len (by omega) (by omega), hp2L]
        have hp2_0V : limbsVal (p2_0.take slotXs[2]!.toNat) = d0 := by
          rw [hp2_0Def, list_take_drop_take (by omega)]
        have hm2T2 : (array64 (scrBase + 2400#64) t2 ⋆
            (array64 (scrBase + 1600#64) t1 ⋆
              array64 slotPtr hdr ⋆ array64 (slotPtr + 24#64) num ⋆
              array64 (slotPtr + 408#64) den ⋆
              array64 scrBase p1_0 ⋆ array64 (scrBase + 800#64) p2_0 ⋆
              array64 (scrBase + 3200#64) ga ⋆ array64 (scrBase + 4000#64) gb ⋆
              array64 (scrBase + 4800#64) q ⋆ array64 (scrBase + 5600#64) r ⋆
              array64 (scrBase + 6400#64) g ⋆ array64 workPtr lhsSave ⋆ R)) m2 := by
          framecalc using hm2
        refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
        refine wp_store_array64 (i := 0) (by dsimp [Arg.val]) (by omega) hm2T2 ?_
        intro m3 hm3
        dsimp only [Arg.val] at hm3
        let t2_0 := t2.set 0 1#64
        have ht2_0L : t2_0.length = 100 := by simp [t2_0, ht2L]
        have ht2_0V : limbsVal (t2_0.take 1) = 1 := by
          dsimp [t2_0]; cases t2 with | nil => simp at ht2L | cons _ _ => rfl
        have hm3T1 : (array64 (scrBase + 1600#64) t1 ⋆
            (array64 (scrBase + 2400#64) t2_0 ⋆
              array64 slotPtr hdr ⋆ array64 (slotPtr + 24#64) num ⋆
              array64 (slotPtr + 408#64) den ⋆
              array64 scrBase p1_0 ⋆ array64 (scrBase + 800#64) p2_0 ⋆
              array64 (scrBase + 3200#64) ga ⋆ array64 (scrBase + 4000#64) gb ⋆
              array64 (scrBase + 4800#64) q ⋆ array64 (scrBase + 5600#64) r ⋆
              array64 (scrBase + 6400#64) g ⋆ array64 workPtr lhsSave ⋆ R)) m3 := by
          dsimp [t2_0]; framecalc using hm3
        refine wp_step_mul_i64 ?_; refine wp_step_add_i64 ?_
        refine wp_store_array64 (i := 0) (by dsimp [Arg.val]) (by omega) hm3T1 ?_
        intro m4 hm4
        dsimp only [Arg.val] at hm4
        let t1_0 := t1.set 0 1#64
        have ht1_0L : t1_0.length = 100 := by simp [t1_0, ht1L]
        have ht1_0V : limbsVal (t1_0.take 1) = 1 := by
          dsimp [t1_0]; cases t1 with | nil => simp at ht1L | cons _ _ => rfl
        have hrsPow : a ^ exp0.toNat =
            ratOfSigned (rs == 1#64) (n0 ^ exp0.toNat) (d0 ^ exp0.toNat) := by
          rw [haEq', ratOfSigned_pow _ hd0Pos exp0.toNat, ite_eq_right hexpNz, hrsB]
        exact frat_bn_pow_loop_wp (bn0 := hdr[1]'(by omega)) (bd0 := hdr[2]'(by omega))
          hCopy hMul hRed hslLen hlhsL hrs hrsPow
          hp1_0L hp2_0L ht1_0L ht2_0L hgaL hgbL hqL hrL hgL
          (by rw [hh1]; exact hnLe) (by rw [hh2]; exact hdLe)
          (by rw [hh1]; exact hp1_0V) (by rw [hh2]; exact hp2_0V)
          ht2_0V ht1_0V
          (by unfold bnScrMem; rw [hspS]; dsimp [t1_0, t2_0]; framecalc using hm4)
          hQ (by
            dsimp only
            simp only [show (8 : BitVec 64) * 99 = 792#64 by decide,
              show (8 : BitVec 64) * 100 = 800#64 by decide,
              show (8 : BitVec 64) * 200 = 1600#64 by decide,
              show (8 : BitVec 64) * 300 = 2400#64 by decide,
              show (8 : BitVec 64) * 600 = 4800#64 by decide,
              show (8 : BitVec 64) * 700 = 5600#64 by decide,
              op1_eq_mk, op2_eq_mk]
            rfl)
      refine wp_step_and_i64 ?_; refine wp_step_cmp_i64 .ne ?_; rw [wp_jnz]; constructor
      · intro hodd0B
        rw [wp_jump]
        have hodd0 : exp0.toNat % 2 = 1 := by
          have h : exp0 &&& 1#64 ≠ 0#64 := of_decide_eq_true hodd0B
          by_cases hm : exp0.toNat % 2 = 0
          · exfalso; apply h; apply BitVec.eq_of_toNat_eq
            simp [BitVec.toNat_and, Nat.and_one_is_mod, hm]
          · omega
        exact hAfterRs (hdr[0]'(by omega))
          (by rw [hh0]; exact hsInv.elim Or.inl (fun h => Or.inr h.1))
          (by simp [hh0, hodd0])
      · intro heven0B
        rw [wp_jump]
        have heven0 : exp0.toNat % 2 ≠ 1 := by
          have h : exp0 &&& 1#64 = 0#64 := Classical.not_not.mp (of_decide_eq_false heven0B)
          have ht := congrArg BitVec.toNat h
          rw [BitVec.toNat_and, show (1#64).toNat = 1 from rfl,
            show (0#64).toNat = 0 from rfl, Nat.and_one_is_mod] at ht
          omega
        exact hAfterRs 0#64 (Or.inl rfl) (by simp [heven0])

end LeanQbe.T.Examples.GrindCheckers.Field.Proofs
