/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj2
public import LeanQbe.T.Examples.LeanKernel.Core.Abstract
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgCommon
import LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeapLib
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import Kraken.Separation
/-!
# FrameCalc WP Proofs: `Core/Abstract.lean` (`ProofsCoreAlgAbstract.lean`)
`Γ`-parametric, `XPost := False`, `<= std3`, `0`-`sorry` FrameCalc WP proofs for all 4 functions in
`Core/Abstract.lean`: `lk_expr_abstract`, `lk_expr_abstract1`, `lk_expr_abstract_range`,
`lk_expr_abstract_array`.
-/
set_option autoImplicit false
set_option framecalc.check true
namespace LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgAbstract

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 Rep Std.Alloc.Spec
open Std.Alloc.Spec.Slab Std.Alloc.Growable.Spec.MultiHeap Std.Alloc.Growable.Proofs.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsLeanObj2
open Runtime.ProofsLeanObjDecOom Core.Name Core.Level Core.Expr Core.Replace Core.Abstract
open Core.Spec Core.ProofsData Core.ProofsExpr Core.ProofsReplaceUpdaters Core.ProofsCoreAlgReplace
open Core.ProofsCoreAlgName Core.ProofsCoreAlgLevel Core.ProofsCoreAlgCommon
open scoped LeanQbe.T.FC

public section
/-! ## 1. Element-Wise `Expr` List Realization & Public Specifications -/
/-- Element-wise `Expr` realization of a C `u64 *subst` array `substPtrs` against `subst`. -/
@[expose] def LkExprListReal {rt pool : BitVec 64} {σ : Type}
    (W : LkBaseWorld rt pool σ) (s : σ) : List LkExpr → List (BitVec 64) → Prop
  | [], [] => True
  | e :: es, p :: ps => W.RealE s e p ∧ LkExprListReal W s es ps
  | _, _ => False
/-- Full WP spec of `lk_expr_abstract(rt, pool, e, n, subst)`. -/
@[expose] def lkExprAbstractSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (rt, pool, e, n, subst, ()) m Q _ =>
    ∃ (σ : Type) (W : LkBaseWorld rt pool σ) (_E : LkExprWorldOps W) (s : σ) (ext : AllocMap)
      (e0 : LkExpr) (substExprs : List LkExpr) (substPtrs : List (BitVec 64)) (F : Mem 64 → Prop),
      W.RealE s e0 e ∧ LkExprListReal W s substExprs substPtrs ∧ substExprs.length = n.toNat ∧
      (W.Inv s ext ⋆ array64 subst substPtrs ⋆ F) m ∧
      ∀ (r : BitVec 64) (s' : σ) (m' : Mem 64), W.Step s s' →
        (W.Inv s' ext ⋆ array64 subst substPtrs ⋆ F) m' →
        (r = 0#64 ∨ (r ≠ 0#64 ∧ W.RealE s' (e0.abstractPure 0 substExprs) r)) → Q (r, ()) m'
/-- Full WP spec of `lk_expr_abstract1(rt, pool, e, fv)`. -/
@[expose] def lkExprAbstract1Spec : Spec [i64, i64, i64, i64] [i64] :=
  fun (rt, pool, e, fv, ()) m Q _ =>
    ∃ (σ : Type) (W : LkBaseWorld rt pool σ) (_E : LkExprWorldOps W) (s : σ) (ext : AllocMap)
      (e0 fvExpr : LkExpr) (F : Mem 64 → Prop),
      W.RealE s e0 e ∧ W.RealE s fvExpr fv ∧ (W.Inv s ext ⋆ F) m ∧
      ∀ (r : BitVec 64) (s' : σ) (m' : Mem 64), W.Step s s' → (W.Inv s' ext ⋆ F) m' →
        (r = 0#64 ∨ (r ≠ 0#64 ∧ W.RealE s' (e0.abstractPure 0 [fvExpr]) r)) → Q (r, ()) m'
/-- Full WP spec of `lk_expr_abstract_range(rt, pool, e, n_nat, subst_arr)`. -/
@[expose] def lkExprAbstractRangeSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (rt, pool, e, n_nat, subst_arr, ()) m Q _ =>
    ∃ (σ : Type) (W : LkBaseWorld rt pool σ) (_E : LkExprWorldOps W) (s : σ) (ext : AllocMap)
      (e0 : LkExpr) (substExprs : List LkExpr) (substPtrs : List (BitVec 64)) (F : Mem 64 → Prop),
      W.RealE s e0 e ∧ LkExprListReal W s substExprs substPtrs ∧ substExprs.length < 2 ^ 64 ∧
      (W.Inv s ext ⋆ cell64 (subst_arr + 8#64) (BitVec.ofNat 64 substExprs.length) ⋆
        array64 (subst_arr + 24#64) substPtrs ⋆ F) m ∧
      let cnt := if isTaggedScalar n_nat then Nat.min (lkUnbox n_nat).toNat substExprs.length
        else substExprs.length
      ∀ (r : BitVec 64) (s' : σ) (m' : Mem 64), W.Step s s' →
        (W.Inv s' ext ⋆ cell64 (subst_arr + 8#64) (BitVec.ofNat 64 substExprs.length) ⋆
          array64 (subst_arr + 24#64) substPtrs ⋆ F) m' →
        (r = 0#64 ∨ (r ≠ 0#64 ∧ W.RealE s' (e0.abstractPure 0 (substExprs.take cnt)) r)) →
        Q (r, ()) m'
/-- Full WP spec of `lk_expr_abstract_array(rt, pool, e, subst_arr)`. -/
@[expose] def lkExprAbstractArraySpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (rt, pool, e, subst_arr, ()) m Q _ =>
    ∃ (σ : Type) (W : LkBaseWorld rt pool σ) (_E : LkExprWorldOps W) (s : σ) (ext : AllocMap)
      (e0 : LkExpr) (substExprs : List LkExpr) (substPtrs : List (BitVec 64)) (F : Mem 64 → Prop),
      W.RealE s e0 e ∧ LkExprListReal W s substExprs substPtrs ∧ substExprs.length < 2 ^ 64 ∧
      (W.Inv s ext ⋆ cell64 (subst_arr + 8#64) (BitVec.ofNat 64 substExprs.length) ⋆
        array64 (subst_arr + 24#64) substPtrs ⋆ F) m ∧
      ∀ (r : BitVec 64) (s' : σ) (m' : Mem 64), W.Step s s' →
        (W.Inv s' ext ⋆ cell64 (subst_arr + 8#64) (BitVec.ofNat 64 substExprs.length) ⋆
          array64 (subst_arr + 24#64) substPtrs ⋆ F) m' →
        (r = 0#64 ∨ (r ≠ 0#64 ∧ W.RealE s' (e0.abstractPure 0 substExprs) r)) → Q (r, ()) m'
end

/-! ## 2. Pure `lkAbstractScan`, 5-Word Stack, Frame Chain, & `AllocMap` Helpers -/
section SecPure
variable {rt pool : BitVec 64} {σ : Type} {W : LkBaseWorld rt pool σ}
private theorem lkExprListReal_length {s : σ} : ∀ {es : List LkExpr} {ps : List (BitVec 64)},
    LkExprListReal W s es ps → es.length = ps.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, ⟨_, h⟩ => congrArg Nat.succ (lkExprListReal_length h)
private theorem lkExprListReal_getElem {s : σ} : ∀ {es : List LkExpr} {ps : List (BitVec 64)}
    {i : Nat}, LkExprListReal W s es ps → (hi : i < es.length) → (hp : i < ps.length) →
    W.RealE s es[i] ps[i]
  | _ :: _, _ :: _, 0, ⟨h0, _⟩, _, _ => h0
  | _ :: _, _ :: _, _ + 1, ⟨_, hr⟩, hi, hp =>
    lkExprListReal_getElem hr (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hp)
private theorem lkExprListReal_mono {s1 s2 : σ} (hst : W.Step s1 s2) :
    ∀ {es : List LkExpr} {ps : List (BitVec 64)},
      LkExprListReal W s1 es ps → LkExprListReal W s2 es ps
  | [], [], _ => trivial
  | _ :: _, _ :: _, ⟨h0, hr⟩ => ⟨W.realE_mono hst h0, lkExprListReal_mono hst hr⟩
private theorem lkExprListReal_take {s : σ} : ∀ {es : List LkExpr} {ps : List (BitVec 64)}
    (k : Nat), LkExprListReal W s es ps → LkExprListReal W s (es.take k) (ps.take k)
  | _, _, 0, _ | [], [], _ + 1, _ => trivial
  | _ :: _, _ :: _, k + 1, ⟨h0, hr⟩ => ⟨h0, lkExprListReal_take k hr⟩
private theorem lkName_beq_comm (a b : LkName) : (a == b) = (b == a) := by
  by_cases h : a = b; · subst h; rfl
  rw [beq_false_of_ne h, beq_false_of_ne (Ne.symm h)]
private theorem lkAbstractScan_drop_step (off n : Nat) (target : LkExpr) (subst : List LkExpr)
    (j : Nat) (hj : j < subst.length) :
    lkAbstractScan off n target (subst.drop j) j =
      match lkAbstractScan off n target (subst.drop (j + 1)) (j + 1) with
      | some idx => some idx
      | none => match target, subst[j] with
        | .fvar n1, .fvar n2 | .mvar n1, .mvar n2 =>
          if n1 == n2 then some (off + n - j - 1) else none
        | _, _ => none := by rw [List.drop_eq_getElem_cons hj]; rfl
private theorem lkAbstractScan_drop_some_aux (off n : Nat) (target : LkExpr) :
    ∀ (xs : List LkExpr) (i k idx : Nat),
      lkAbstractScan off n target (xs.drop k) (i + k) = some idx →
      lkAbstractScan off n target xs i = some idx
  | _, _, 0, _, h => by simpa using h
  | [], _, _ + 1, _, h => by simp [lkAbstractScan] at h
  | _ :: xs, i, k + 1, idx, h => by
    simp only [List.drop_succ_cons] at h
    have h1 := lkAbstractScan_drop_some_aux off n target xs (i + 1) k idx
      (by simpa [Nat.add_assoc, Nat.add_comm 1 k] using h)
    simp [lkAbstractScan, h1]
private theorem region_split_k {p : BitVec 64} {k n : Nat} (hk : k ≤ n) (hfit : n ≤ 2 ^ 64) :
    region p n = (region p k ⋆ region (p + BitVec.ofNat 64 k) (n - k)) := by
  have h := (region_merge_eq (a := p) (n1 := k) (n2 := n - k) rfl (by omega)).symm
  rwa [show k + (n - k) = n by omega] at h
private theorem array64_split_k (p : BitVec 64) (xs : List (BitVec 64)) (k : Nat)
    (hk : k ≤ xs.length) :
    array64 p xs = (array64 p (xs.take k) ⋆ array64 (p + BitVec.ofNat 64 (8 * k)) (xs.drop k)) := by
  have h1 := array64_append p (xs.take k) (xs.drop k)
  rw [List.take_append_drop, List.length_take_of_le hk] at h1; exact h1
private theorem bv64_pos_of_ne_zero {x : BitVec 64} (h : x ≠ 0#64) : 0 < x.toNat :=
  Nat.pos_of_ne_zero fun h0 => h (BitVec.eq_of_toNat_eq h0)
private theorem bv64_sub1_toNat {x : BitVec 64} (h : 0 < x.toNat) :
    (x - 1#64).toNat = x.toNat - 1 := by
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1 ≤ _; omega)]; rfl
private theorem bv64_add1_toNat {x : BitVec 64} (h : x.toNat + 1 < 2 ^ 64) :
    (x + 1#64).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt h]
private theorem bv64_ule_t {a b : BitVec 64} (h : a.toNat ≤ b.toNat) : a.ule b = true :=
  decide_eq_true h
private theorem bv64_ule_f {a b : BitVec 64} (h : ¬ a.toNat ≤ b.toNat) : a.ule b = false :=
  decide_eq_false h
private theorem bv64_ult_t {a b : BitVec 64} (h : a.toNat < b.toNat) : a.ult b = true :=
  decide_eq_true h
private theorem bv64_ult_f {a b : BitVec 64} (h : ¬ a.toNat < b.toNat) : a.ult b = false :=
  decide_eq_false h
private theorem allocMap_erase_insert_none {ext : AllocMap} {p : BitVec 64} {cap : Nat}
    (h : ext p = none) : AllocMap.erase (AllocMap.insert ext p cap) p = ext := by
  funext q; unfold AllocMap.erase AllocMap.insert; by_cases hq : q = p <;> simp_all
private theorem bv64_mul8_any (x : BitVec 64) : x * 8#64 = BitVec.ofNat 64 (8 * x.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, show (8#64 : BitVec 64).toNat = 8 from rfl, BitVec.toNat_ofNat,
    Nat.mul_comm]
private theorem loadVal_bytes64_word {base : BitVec 64} {ws : List (BitVec 64)} {tail : List UInt8}
    {F : Mem 64 → Prop} {m : Mem 64} {idx : Nat} (hidx : idx < ws.length)
    (hfit : 8 * ws.length + tail.length < 2 ^ 64) (hm : (bytes base (bytes64 ws ++ tail) ⋆ F) m) :
    loadVal m i64 (base + BitVec.ofNat 64 (8 * idx)) = some ws[idx] :=
  loadVal_cell64 (by have h := bytes64_split_word hidx hfit hm; sep_ac h :
    (cell64 (base + BitVec.ofNat 64 (8 * idx)) ws[idx] ⋆ (bytes base (bytes64 (ws.take idx)) ⋆
      bytes (base + BitVec.ofNat 64 (8 * (idx + 1))) (bytes64 (ws.drop (idx + 1)) ++ tail) ⋆ F)) m)
private theorem wp_store_bytes64_push {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {base p : BitVec 64} (a : Arg Val i64) {ws : List (BitVec 64)} {tail : List UInt8}
    {F : Mem 64 → Prop} {m : Mem 64} {k : Expr Val Cont rs}
    (htail : 8 ≤ tail.length) (hfit : 8 * ws.length + tail.length ≤ 2 ^ 64)
    (hm : (bytes base (bytes64 ws ++ tail) ⋆ F) m)
    (haddr : p = base + BitVec.ofNat 64 (8 * ws.length))
    (hk : ∀ m', (bytes base (bytes64 (ws ++ [a.val]) ++ tail.drop 8) ⋆ F) m' → wp Γ Q X k m') :
    wp Γ Q X (.store (t := i64) a (.var p) k) m := by
  subst haddr; t_wp_unfold; obtain ⟨_, hsp⟩ := bytes_u64_push_split htail hfit hm
  obtain ⟨hok, hm'⟩ := store_cell64 a.val hsp
  exact ⟨hok, hk _ (bytes_u64_push_merge (by rw [List.length_drop]; omega) hm')⟩
private theorem wp_store_bytes64_word {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {base p : BitVec 64} (a : Arg Val i64) {ws : List (BitVec 64)} {tail : List UInt8}
    {F : Mem 64 → Prop} {m : Mem 64} {idx : Nat} {k : Expr Val Cont rs}
    (hidx : idx < ws.length) (hfit : 8 * ws.length + tail.length < 2 ^ 64)
    (hm : (bytes base (bytes64 ws ++ tail) ⋆ F) m) (haddr : p = base + BitVec.ofNat 64 (8 * idx))
    (hk : ∀ m', (bytes base (bytes64 (ws.set idx a.val) ++ tail) ⋆ F) m' → wp Γ Q X k m') :
    wp Γ Q X (.store (t := i64) a (.var p) k) m := by
  subst haddr; t_wp_unfold
  obtain ⟨hok, hm'⟩ := store_cell64 a.val (by have h := bytes64_split_word hidx hfit hm; sep_ac h :
    (cell64 (base + BitVec.ofNat 64 (8 * idx)) ws[idx] ⋆ (bytes base (bytes64 (ws.take idx)) ⋆
      bytes (base + BitVec.ofNat 64 (8 * (idx + 1))) (bytes64 (ws.drop (idx + 1)) ++ tail) ⋆ F)) m)
  exact ⟨hok, hk _ (bytes64_merge_word hidx hfit (by sep_ac hm'))⟩
private structure AbsFrame where
  origExpr : LkExpr
  origPtr : BitVec 64
  foff : BitVec 64
  st : Nat
  w3 : BitVec 64
  w4 : BitVec 64
private def AbsFrame.words (fr : AbsFrame) : List (BitVec 64) :=
  [fr.origPtr, fr.foff, BitVec.ofNat 64 fr.st, fr.w3, fr.w4]
private def absFramesWords (frames : List AbsFrame) : List (BitVec 64) :=
  frames.flatMap AbsFrame.words
private theorem absFramesWords_length (frames : List AbsFrame) :
    (absFramesWords frames).length = 5 * frames.length := by
  induction frames with
  | nil => rfl
  | cons _ _ ih => simp only [absFramesWords, List.flatMap_cons, List.length_append,
      AbsFrame.words, List.length_cons, List.length_nil] at ih ⊢; omega
private theorem absFramesWords_getElem : ∀ (frames : List AbsFrame) (k r : Nat)
    (hk : k < frames.length) (hr : r < 5),
    (absFramesWords frames)[5 * k + r]'(by rw [absFramesWords_length]; omega) =
      (frames[k]'hk).words[r]'(by simp [AbsFrame.words]; omega)
  | [], _, _, hk, _ => by simp at hk
  | fr :: rest, 0, r, _, hr => by
    have heq : absFramesWords (fr :: rest) = fr.words ++ absFramesWords rest := rfl
    simp only [heq, Nat.mul_zero, Nat.zero_add, List.getElem_cons_zero]
    exact List.getElem_append_left (by simp [AbsFrame.words]; omega)
  | fr :: rest, k + 1, r, hk, hr => by
    have heq : absFramesWords (fr :: rest) = fr.words ++ absFramesWords rest := rfl
    simp only [heq, List.getElem_cons_succ, List.getElem_append_right
      (show fr.words.length ≤ 5 * (k + 1) + r by simp [AbsFrame.words]; omega)]
    rw [← absFramesWords_getElem rest k r (by simp at hk; omega) hr]
    congr 1; simp [AbsFrame.words]; omega
private theorem absFramesWords_set_last (init : List AbsFrame) (ws : List (BitVec 64))
    (r : Nat) (v : BitVec 64) :
    (List.flatMap AbsFrame.words init ++ ws).set (5 * init.length + r) v =
      List.flatMap AbsFrame.words init ++ ws.set r v := by
  have hl : (List.flatMap AbsFrame.words init).length = 5 * init.length :=
    absFramesWords_length init
  rw [List.set_append, ite_eq_right (by omega), show 5 * init.length + r - _ = r by omega]
private def absExpectedChild : LkExpr → Nat → Nat → Option (LkExpr × Nat)
  | .app f _, off, 0 => some (f, off) | .app _ a, off, 1 => some (a, off)
  | .lam _ ty _ _, off, 0 | .forallE _ ty _ _, off, 0 | .letE _ ty _ _ _, off, 0 => some (ty, off)
  | .lam _ _ b _, off, 1 | .forallE _ _ b _, off, 1 => some (b, off + 1)
  | .letE _ _ val _ _, off, 1 => some (val, off) | .letE _ _ _ b _, off, 2 => some (b, off + 1)
  | .mdata _ e', off, 0 | .proj _ _ e', off, 0 => some (e', off) | _, _, _ => none
private def AbsFrame.savedOk (W : LkBaseWorld rt pool σ) (s : σ) (subst : List LkExpr)
    (fr : AbsFrame) : Prop :=
  W.RealE s fr.origExpr fr.origPtr ∧
  match fr.origExpr, fr.st with
  | .app _ _, 0 | .lam _ _ _ _, 0 | .forallE _ _ _ _, 0 | .letE _ _ _ _ _, 0
  | .mdata _ _, 0 | .proj _ _ _, 0 => True
  | .app f _, 1 => W.RealE s (f.abstractPure fr.foff.toNat subst) fr.w3
  | .lam _ ty _ _, 1 | .forallE _ ty _ _, 1 | .letE _ ty _ _ _, 1 =>
    W.RealE s (ty.abstractPure fr.foff.toNat subst) fr.w3
  | .letE _ ty val _ _, 2 => W.RealE s (ty.abstractPure fr.foff.toNat subst) fr.w3 ∧
      W.RealE s (val.abstractPure fr.foff.toNat subst) fr.w4
  | _, _ => False
private theorem absFrame_savedOk_mono {s1 s2 : σ} {subst : List LkExpr} {fr : AbsFrame}
    (hst : W.Step s1 s2) (h : fr.savedOk W s1 subst) : fr.savedOk W s2 subst := by
  rcases fr with ⟨origExpr, _, _, st, _, _⟩; refine ⟨W.realE_mono hst h.1, ?_⟩
  have h2 := h.2; dsimp only [AbsFrame.savedOk] at h2 ⊢
  cases origExpr <;> rcases st with _ | _ | _ | _ <;> simp only at h2 ⊢
  all_goals first
    | exact trivial | exact False.elim h2 | exact W.realE_mono hst h2
    | exact ⟨W.realE_mono hst h2.1, W.realE_mono hst h2.2⟩
private def AbsChainFrom (W : LkBaseWorld rt pool σ) (s : σ) (subst : List LkExpr) :
    Nat → LkExpr → Nat → List AbsFrame → LkExpr → Nat → Prop
  | _, expE, expOff, [], curE, curOff => curE = expE ∧ curOff = expOff
  | k, expE, expOff, fr :: rest, curE, curOff =>
    fr.origExpr = expE ∧ fr.foff.toNat = expOff ∧ fr.foff.toNat ≤ k ∧ fr.savedOk W s subst ∧
    ∃ nextE nextOff, absExpectedChild fr.origExpr fr.foff.toNat fr.st = some (nextE, nextOff) ∧
      AbsChainFrom W s subst (k + 1) nextE nextOff rest curE curOff
private theorem absChainFrom_mono {s1 s2 : σ} {subst : List LkExpr} (hst : W.Step s1 s2) :
    ∀ {k expE expOff frames curE curOff},
      AbsChainFrom W s1 subst k expE expOff frames curE curOff →
      AbsChainFrom W s2 subst k expE expOff frames curE curOff
  | _, _, _, [], _, _, h => h
  | _, _, _, _ :: _, _, _, ⟨h1, h2, h3, h4, nE, nO, h5, h6⟩ =>
    ⟨h1, h2, h3, absFrame_savedOk_mono hst h4, nE, nO, h5, absChainFrom_mono hst h6⟩
private theorem absChainFrom_valid {s : σ} {subst : List LkExpr} :
    ∀ {k expE expOff frames curE curOff},
      AbsChainFrom W s subst k expE expOff frames curE curOff → ∀ {i} (hi : i < frames.length),
        ((1#64).ule (BitVec.ofNat 64 (frames[i]'hi).st) = true → W.ValidObj s (frames[i]'hi).w3) ∧
        ((2#64).ule (BitVec.ofNat 64 (frames[i]'hi).st) = true → W.ValidObj s (frames[i]'hi).w4)
  | _, _, _, [], _, _, _, _, hi => by simp at hi
  | _, _, _, fr :: _, _, _, ⟨_, _, _, hsav, _, _, _, _⟩, 0, _ => by
    simp only [List.getElem_cons_zero]
    rcases fr with ⟨e, _, _, st, _, _⟩; have h2 := hsav.2; dsimp only [AbsFrame.savedOk] at h2 ⊢
    cases e <;> rcases st with _ | _ | _ | _ <;> simp only at h2 ⊢
    all_goals (first
      | exact False.elim h2
      | exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
      | exact ⟨fun _ => W.valid_of_realE h2, fun h => absurd h (by decide)⟩
      | exact ⟨fun _ => W.valid_of_realE h2.1, fun _ => W.valid_of_realE h2.2⟩)
  | _, _, _, _ :: _, _, _, ⟨_, _, _, _, _, _, _, hr⟩, _ + 1, hi =>
    absChainFrom_valid hr (Nat.lt_of_succ_lt_succ hi)
private theorem absExpectedChild_off_le {e : LkExpr} {off st : Nat} {e' : LkExpr} {off' : Nat}
    (h : absExpectedChild e off st = some (e', off')) : off' ≤ off + 1 := by
  cases e <;> rcases st with _ | _ | _ | _ <;> simp only [absExpectedChild] at h
  all_goals (cases h; try omega)
private theorem absChainFrom_off_le {s : σ} {subst : List LkExpr} :
    ∀ {k expE expOff frames curE curOff}, expOff ≤ k →
      AbsChainFrom W s subst k expE expOff frames curE curOff → curOff ≤ k + frames.length
  | _, _, _, [], _, _, hle, ⟨_, heq⟩ => by subst heq; simpa using hle
  | k, _, _, _ :: rest, _, _, hle, ⟨_, hfoff, _, _, _, _, hexp, hrest⟩ => by
    have h1 := absExpectedChild_off_le hexp; have h2 := absChainFrom_off_le (by omega) hrest
    simp only [List.length_cons]; omega
private theorem absChainFrom_snoc (W : LkBaseWorld rt pool σ) {s : σ} {subst : List LkExpr} :
    ∀ (k : Nat) (expE : LkExpr) (expOff : Nat) (init : List AbsFrame) (fr : AbsFrame)
      (curE : LkExpr) (curOff : Nat),
      AbsChainFrom W s subst k expE expOff (init ++ [fr]) curE curOff ↔
        AbsChainFrom W s subst k expE expOff init fr.origExpr fr.foff.toNat ∧
        fr.foff.toNat ≤ k + init.length ∧ fr.savedOk W s subst ∧
        absExpectedChild fr.origExpr fr.foff.toNat fr.st = some (curE, curOff)
  | k, expE, expOff, [], fr, curE, curOff => by
    simp only [List.nil_append, AbsChainFrom, List.length_nil, Nat.add_zero]
    exact ⟨fun ⟨h1, h2, h3, h4, _, _, h5, rfl, rfl⟩ => ⟨⟨h1, h2⟩, h3, h4, h5⟩,
      fun ⟨⟨h1, h2⟩, h3, h4, h5⟩ => ⟨h1, h2, h3, h4, curE, curOff, h5, rfl, rfl⟩⟩
  | k, expE, expOff, x :: xs, fr, curE, curOff => by
    simp only [List.cons_append, AbsChainFrom, List.length_cons]
    exact ⟨fun ⟨h1, h2, h3, h4, nE, nO, h5, h6⟩ =>
      let ⟨ha, hb, hc, hd⟩ := (absChainFrom_snoc W (k + 1) nE nO xs fr curE curOff).mp h6
      ⟨⟨h1, h2, h3, h4, nE, nO, h5, ha⟩, by omega, hc, hd⟩,
      fun ⟨⟨h1, h2, h3, h4, nE, nO, h5, ha⟩, hb, hc, hd⟩ =>
      ⟨h1, h2, h3, h4, nE, nO, h5,
        (absChainFrom_snoc W (k + 1) nE nO xs fr curE curOff).mpr ⟨ha, by omega, hc, hd⟩⟩⟩
private def absFramesWork (frames : List AbsFrame) : Nat :=
  lkExprStackWork (frames.map fun fr => (fr.origExpr, fr.st))
private theorem absFramesWork_snoc (init : List AbsFrame) (fr : AbsFrame) :
    absFramesWork (init ++ [fr]) = absFramesWork init + lkExprFrameWork fr.origExpr fr.st := by
  simp only [absFramesWork, List.map_append, List.map_cons, List.map_nil,
    lkExprStackWork_append, lkExprStackWork, Nat.add_zero]
private def absExt (ext0 : AllocMap) (craw : BitVec 64) (crawCap : Nat) (stk : BitVec 64)
    (stkCap : Nat) (cb : LkRepCacheBuf craw) : AllocMap :=
  let base := AllocMap.insert (AllocMap.insert ext0 craw crawCap) stk stkCap
  if cb.es = craw then base else AllocMap.insert base cb.es cb.spilledCap
private def AbsExtOk (ext0 : AllocMap) (craw stk : BitVec 64) (cb : LkRepCacheBuf craw) : Prop :=
  ext0 craw = none ∧ ext0 stk = none ∧ stk ≠ craw ∧ (cb.es ≠ craw → ext0 cb.es = none ∧ cb.es ≠ stk)
private theorem absExt_craw {ext0 : AllocMap} {craw stk : BitVec 64} {crawCap stkCap : Nat}
    {cb : LkRepCacheBuf craw} (hok : AbsExtOk ext0 craw stk cb) :
    absExt ext0 craw crawCap stk stkCap cb craw = some crawCap := by
  rcases hok with ⟨_, _, hsc, _⟩; unfold absExt
  by_cases hc : cb.es = craw <;> simp [hc, AllocMap.insert, Ne.symm hsc, Ne.symm]
private theorem absExt_stk {ext0 : AllocMap} {craw stk : BitVec 64} {crawCap stkCap : Nat}
    {cb : LkRepCacheBuf craw} (hok : AbsExtOk ext0 craw stk cb) :
    absExt ext0 craw crawCap stk stkCap cb stk = some stkCap := by
  rcases hok with ⟨_, _, _, hcb⟩; unfold absExt; by_cases hc : cb.es = craw
  · rw [ite_eq_left hc]; simp [AllocMap.insert]
  · rw [ite_eq_right hc]; simp [AllocMap.insert, Ne.symm (hcb hc).2]
private theorem absExt_realloc {ext0 : AllocMap} {craw stk np : BitVec 64}
    {crawCap stkCap newCap : Nat} {cb : LkRepCacheBuf craw} (hok : AbsExtOk ext0 craw stk cb)
    (hnone : AllocMap.erase (absExt ext0 craw crawCap stk stkCap cb) stk np = none) :
    AbsExtOk ext0 craw np cb ∧
    AllocMap.insert (AllocMap.erase (absExt ext0 craw crawCap stk stkCap cb) stk) np newCap =
      absExt ext0 craw crawCap np newCap cb ∧
    (cb.es ≠ craw → absExt ext0 craw crawCap np newCap cb cb.es =
      absExt ext0 craw crawCap stk stkCap cb cb.es) := by
  rcases hok with ⟨hc0, hs0, hsc, hcb⟩
  have hnpc : np ≠ craw := fun h => by
    subst h; have h1 := absExt_craw (crawCap := crawCap) (stkCap := stkCap) ⟨hc0, hs0, hsc, hcb⟩
    simp [AllocMap.erase, Ne.symm hsc, h1] at hnone
  have hnpcb : cb.es ≠ craw → cb.es ≠ np := fun hne h => by
    subst h; have h1 : absExt ext0 craw crawCap stk stkCap cb cb.es = some cb.spilledCap := by
      unfold absExt; rw [ite_eq_right hne]; simp [AllocMap.insert]
    simp [AllocMap.erase, (hcb hne).2, h1] at hnone
  have hnp0 : ext0 np = none := by
    by_cases hns : np = stk; · rwa [hns]
    have h1 : absExt ext0 craw crawCap stk stkCap cb np = none := by
      simpa [AllocMap.erase, hns] using hnone
    unfold absExt at h1; by_cases hc : cb.es = craw
    · rw [ite_eq_left hc] at h1; simpa [AllocMap.insert, hns, hnpc] using h1
    · rw [ite_eq_right hc] at h1; simpa [AllocMap.insert, Ne.symm (hnpcb hc), hns, hnpc] using h1
  refine ⟨⟨hc0, hnp0, hnpc, fun hne => ⟨(hcb hne).1, hnpcb hne⟩⟩, ?_, fun hne => by
    unfold absExt; rw [ite_eq_right hne, ite_eq_right hne]; simp [AllocMap.insert]⟩
  funext q; unfold absExt AllocMap.insert AllocMap.erase; by_cases hc : cb.es = craw
  · rw [ite_eq_left hc, ite_eq_left hc]; by_cases q = np <;> by_cases q = stk <;>
      by_cases q = craw <;> simp_all
  · rw [ite_eq_right hc, ite_eq_right hc]; have := (hcb hc).2; have := hnpcb hc
    by_cases q = np <;> by_cases q = cb.es <;> by_cases q = stk <;> by_cases q = craw <;> simp_all
private theorem absExt_cache_insert {craw stk : BitVec 64} {s s' : σ} {ext0 ext' : AllocMap}
    {crawCap stkCap : Nat} {f : Nat → LkExpr → LkExpr} {cb cb' : LkRepCacheBuf craw}
    (hok : AbsExtOk ext0 craw stk cb)
    (hwf : cb.Wf (absExt ext0 craw crawCap stk stkCap cb) (W.RealE s) f)
    (hwf' : cb'.Wf ext' (W.RealE s') f)
    (hupd : (cb'.es = cb.es ∧ ext' = absExt ext0 craw crawCap stk stkCap cb) ∨
      (cb'.es ≠ craw ∧ absExt ext0 craw crawCap stk stkCap cb cb'.es = none ∧
       ext' = AllocMap.insert (if cb.es = craw then absExt ext0 craw crawCap stk stkCap cb
         else AllocMap.erase (absExt ext0 craw crawCap stk stkCap cb) cb.es)
         cb'.es cb'.spilledCap)) :
    AbsExtOk ext0 craw stk cb' ∧ ext' = absExt ext0 craw crawCap stk stkCap cb' := by
  rcases hok with ⟨hc0, hs0, hsc, hcb⟩; rcases hupd with ⟨hes, hext'⟩ | ⟨hne', hnone', hext'⟩
  · refine ⟨⟨hc0, hs0, hsc, fun h => by rw [hes] at h ⊢; exact hcb h⟩, ?_⟩
    rw [hext']; unfold absExt; by_cases hc : cb.es = craw
    · rw [ite_eq_left hc, ite_eq_left (hes.trans hc)]
    · have hc' : cb'.es ≠ craw := fun h => hc (hes.symm.trans h)
      rw [ite_eq_right hc, ite_eq_right hc']
      have hcap1 := (hwf.2.2.2.2.2.2.1 hc).2.2; have hcap2 := (hwf'.2.2.2.2.2.2.1 hc').2.2
      rw [hext', hes] at hcap2; rw [hes, Option.some.inj (hcap2.symm.trans hcap1)]
  · have hcs' : cb'.es ≠ stk := fun h => by
      have hstk := absExt_stk (crawCap := crawCap) (stkCap := stkCap) ⟨hc0, hs0, hsc, hcb⟩
      rw [h, hstk] at hnone'; cases hnone'
    have hc0' : ext0 cb'.es = none := by
      unfold absExt at hnone'; by_cases hc : cb.es = craw
      · rw [ite_eq_left hc] at hnone'; simpa [AllocMap.insert, hcs', hne'] using hnone'
      · rw [ite_eq_right hc] at hnone'
        have hcc' : cb'.es ≠ cb.es := fun h => by rw [h] at hnone'; simp [AllocMap.insert] at hnone'
        simpa [AllocMap.insert, hcc', hcs', hne'] using hnone'
    refine ⟨⟨hc0, hs0, hsc, fun _ => ⟨hc0', hcs'⟩⟩, ?_⟩
    rw [hext']; unfold absExt; rw [ite_eq_right hne']; congr 1
    by_cases hc : cb.es = craw; · rw [ite_eq_left hc, ite_eq_left hc]
    rw [ite_eq_right hc, ite_eq_right hc]; have := (hcb hc).1; have := (hcb hc).2
    funext q; unfold AllocMap.erase AllocMap.insert
    by_cases q = cb.es <;> by_cases q = stk <;> by_cases q = craw <;> simp_all
private theorem absExt_teardown {ext0 : AllocMap} {craw stk : BitVec 64} {crawCap stkCap : Nat}
    {cb : LkRepCacheBuf craw} (hok : AbsExtOk ext0 craw stk cb) :
    let ext1 := AllocMap.erase (absExt ext0 craw crawCap stk stkCap cb) stk
    let ext2 := if cb.es = craw then ext1 else AllocMap.erase ext1 cb.es
    (cb.es ≠ craw → ext1 cb.es = absExt ext0 craw crawCap stk stkCap cb cb.es) ∧
    ext2 = AllocMap.insert ext0 craw crawCap ∧ ext2 craw = some crawCap ∧
    AllocMap.erase ext2 craw = ext0 := by
  rcases hok with ⟨hc0, hs0, hsc, hcb⟩
  have h2 : (if cb.es = craw then AllocMap.erase (absExt ext0 craw crawCap stk stkCap cb) stk
      else AllocMap.erase (AllocMap.erase (absExt ext0 craw crawCap stk stkCap cb) stk) cb.es) =
      AllocMap.insert ext0 craw crawCap := by
    funext q; unfold absExt AllocMap.erase AllocMap.insert; by_cases hc : cb.es = craw
    · rw [ite_eq_left hc, ite_eq_left hc]; by_cases q = stk <;> by_cases q = craw <;> simp_all
    · rw [ite_eq_right hc, ite_eq_right hc]; have := (hcb hc).1; have := (hcb hc).2
      by_cases q = cb.es <;> by_cases q = stk <;> by_cases q = craw <;> simp_all
  exact ⟨fun hne => by simp [AllocMap.erase, (hcb hne).2], h2, by rw [h2]; simp [AllocMap.insert],
    by rw [h2]; exact allocMap_erase_insert_none hc0⟩
private theorem abs_slot_addr (stk k : BitVec 64) (r : Nat) (hk : k.toNat < 2 ^ 58) (hr : r < 5) :
    stk + (k * 5 + BitVec.ofNat 64 r) * 8 = stk + BitVec.ofNat 64 (8 * (5 * k.toNat + r)) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  change (((k.toNat * 5) % 2 ^ 64 + r % 2 ^ 64) % 2 ^ 64 * 8) % 2 ^ 64 =
    (8 * (5 * k.toNat + r)) % 2 ^ 64
  rw [Nat.mod_eq_of_lt (a := k.toNat * 5) (by omega), Nat.mod_eq_of_lt (a := r) (by omega),
    Nat.mod_eq_of_lt (a := k.toNat * 5 + r) (by omega)]; congr 1; omega
private abbrev eBin (op : OpCode [i64, i64] [i64]) (a b : Arg Val i64)
    (k : Tup Val [i64] → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  .let_ { sig := [i64, i64], code := op, args := (a, b, ()) } k
private abbrev eCmp (c : CmpOp) (t : Ty) (a b : Arg Val t)
    (k : Tup Val [Ty.bool] → Expr Val Cont [i64]) (h : Ty.bool = t.mask := by rfl) :
    Expr Val Cont [i64] :=
  .let_ { sig := [t, t], code := OpCode.cmp c t Ty.bool h, args := (a, b, ()) } k
private theorem abs_realloc_arith {cap : BitVec 64} (hpos : 0 < cap.toNat)
    (hle : cap.toNat ≤ 0x01000000) :
    (cap <<< (1 : BitVec 64)).toNat = 2 * cap.toNat ∧ (cap <<< (1 : BitVec 64)).ule cap = false ∧
    ((cap <<< (1 : BitVec 64)) * 40#64).toNat = 40 * (2 * cap.toNat) ∧
    (cap <<< (1 : BitVec 64)) * 40#64 ≠ 0#64 := by
  have hncap : (cap <<< (1 : BitVec 64)).toNat = 2 * cap.toNat := by
    rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, show (1 : BitVec 64).toNat = 1 from rfl,
      Nat.shiftLeft_eq, Nat.mul_comm, Nat.mod_eq_of_lt (by omega)]
  have hmul : ((cap <<< (1 : BitVec 64)) * 40#64).toNat = 40 * (2 * cap.toNat) := by
    rw [BitVec.toNat_mul, hncap, show (40#64 : BitVec 64).toNat = 40 from rfl,
      Nat.mod_eq_of_lt (by omega), Nat.mul_comm]
  exact ⟨hncap, bv64_ule_f (by omega), hmul, fun h => by
    have ht := congrArg BitVec.toNat h; rw [hmul] at ht; change 40 * (2 * cap.toNat) = 0 at ht
    omega⟩
private structure AbsLoopSt {craw : BitVec 64} (σ : Type) where
  cap : BitVec 64
  stk : BitVec 64
  top : BitVec 64
  cur : BitVec 64
  off : BitVec 64
  hasRes : BitVec 32
  res : BitVec 64
  oom : BitVec 32
  s : σ
  stkCap : Nat
  cb : LkRepCacheBuf craw
  frames : List AbsFrame
  tail : List UInt8
  curE : LkExpr
  curOff : Nat
private def AbsLoopSt.proj {craw : BitVec 64} (st : AbsLoopSt (craw := craw) σ) :
    Tup Val [i64, i64, i64, i64, i64, i32, i64, i32] :=
  (st.cap, st.stk, st.top, st.cur, st.off, st.hasRes, st.res, st.oom, ())
private def AbsLoopSt.meas {craw : BitVec 64} (st : AbsLoopSt (craw := craw) σ) : Nat :=
  if st.oom = 0#32 then
    1 + absFramesWork st.frames + (if st.hasRes = 0#32 then lkExprDfsWork st.curE else 0)
  else 0
private def AbsLoopInv {craw : BitVec 64} (W : LkBaseWorld rt pool σ) (s0 : σ) (ext0 : AllocMap)
    (crawCap : Nat) (e0 : LkExpr) (subst : List LkExpr) (st : AbsLoopSt (craw := craw) σ) : Prop :=
  W.Step s0 st.s ∧ AbsExtOk ext0 craw st.stk st.cb ∧
  st.cb.Wf (absExt ext0 craw crawCap st.stk st.stkCap st.cb) (W.RealE st.s)
    (fun off x => x.abstractPure off subst) ∧
  st.stk ≠ 0#64 ∧ 0 < st.cap.toNat ∧ st.cap.toNat ≤ 0x01000000 ∧
  st.frames.length = st.top.toNat ∧ st.top.toNat ≤ st.cap.toNat ∧
  40 * st.cap.toNat ≤ st.stkCap ∧ st.stkCap < 2 ^ 64 ∧ st.stk.toNat + st.stkCap < 2 ^ 64 ∧
  40 * st.frames.length + st.tail.length = st.stkCap ∧
  AbsChainFrom W st.s subst 0 e0 0 st.frames st.curE st.curOff ∧
  (st.oom = 0#32 →
    if st.hasRes = 0#32 then st.off.toNat = st.curOff ∧ W.RealE st.s st.curE st.cur
    else W.RealE st.s (st.curE.abstractPure st.curOff subst) st.res)
private def AbsLoopMem {craw : BitVec 64} (W : LkBaseWorld rt pool σ) (ext0 : AllocMap)
    (crawCap : Nat) (st : AbsLoopSt (craw := craw) σ) : Mem 64 → Prop :=
  W.Inv st.s (absExt ext0 craw crawCap st.stk st.stkCap st.cb) ⋆
  bytes st.stk (bytes64 (absFramesWords st.frames) ++ st.tail) ⋆ st.cb.mem
private theorem lkExpr_abstractPure_eq (subst : List LkExpr) (hne : subst ≠ []) :
    (∀ off id, (LkExpr.fvar id).abstractPure off subst =
      match lkAbstractScan off subst.length (.fvar id) subst 0 with
      | some idx => .bvar idx | none => .fvar id) ∧
    (∀ off id, (LkExpr.mvar id).abstractPure off subst =
      match lkAbstractScan off subst.length (.mvar id) subst 0 with
      | some idx => .bvar idx | none => .mvar id) ∧
    (∀ off f a, (LkExpr.app f a).abstractPure off subst =
      .app (f.abstractPure off subst) (a.abstractPure off subst)) ∧
    (∀ off nm t b bi, (LkExpr.lam nm t b bi).abstractPure off subst =
      .lam nm (t.abstractPure off subst) (b.abstractPure (off + 1) subst) bi) ∧
    (∀ off nm t b bi, (LkExpr.forallE nm t b bi).abstractPure off subst =
      .forallE nm (t.abstractPure off subst) (b.abstractPure (off + 1) subst) bi) ∧
    (∀ off nm t v b nd, (LkExpr.letE nm t v b nd).abstractPure off subst =
      .letE nm (t.abstractPure off subst) (v.abstractPure off subst)
        (b.abstractPure (off + 1) subst) nd) ∧
    (∀ off md e', (LkExpr.mdata md e').abstractPure off subst =
      .mdata md (e'.abstractPure off subst)) ∧
    (∀ off sn idx e', (LkExpr.proj sn idx e').abstractPure off subst =
      .proj sn idx (e'.abstractPure off subst)) := by
  have he : subst.isEmpty = false := by cases subst; exact absurd rfl hne; rfl
  refine ⟨fun _ _ => ?_, fun _ _ => ?_, fun _ _ _ => ?_, fun _ _ _ _ _ => ?_,
    fun _ _ _ _ _ => ?_, fun _ _ _ _ _ _ => ?_, fun _ _ _ => ?_, fun _ _ _ _ => ?_⟩ <;>
    (conv => lhs; unfold LkExpr.abstractPure; rw [he]; simp only [Bool.false_eq_true, ↓reduceIte])
  all_goals rfl
private theorem abs_top_frame_loads {stk top : BitVec 64} {cap stkCap : Nat}
    {frames init : List AbsFrame} {fr : AbsFrame} {tail : List UInt8}
    {F : Mem 64 → Prop} {m : Mem 64} (hfrEq : frames = init ++ [fr])
    (htopEq : frames.length = top.toNat) (htopLe : top.toNat ≤ cap) (hcapLe : cap ≤ 0x01000000)
    (hcapLt : stkCap < 2 ^ 64) (htotLen : 40 * frames.length + tail.length = stkCap)
    (htop0 : top ≠ 0#64) (hm : (bytes stk (bytes64 (absFramesWords frames) ++ tail) ⋆ F) m) :
    (top - 1#64).toNat = top.toNat - 1 ∧ init.length = (top - 1#64).toNat ∧
    (top - 1#64).toNat < 2 ^ 58 ∧
    8 * (absFramesWords (init ++ [fr])).length + tail.length < 2 ^ 64 ∧
    ∀ (r : Nat) (hr : r < 5), loadVal m i64 (stk + ((top - 1) * 5 + BitVec.ofNat 64 r) * 8) =
      some (fr.words[r]'(by simp [AbsFrame.words]; omega)) := by
  have htopSub := bv64_sub1_toNat (bv64_pos_of_ne_zero htop0)
  have hinitLen : init.length = (top - 1#64).toNat := by
    rw [hfrEq, List.length_append, List.length_singleton] at htopEq; omega
  have htopSubLt : (top - 1#64).toNat < 2 ^ 58 := by omega
  have hfitWs : 8 * (absFramesWords (init ++ [fr])).length + tail.length < 2 ^ 64 := by
    rw [absFramesWords_length, ← hfrEq]; omega
  refine ⟨htopSub, hinitLen, htopSubLt, hfitWs, fun r hr => ?_⟩
  have hg := absFramesWords_getElem (init ++ [fr]) init.length r (by simp) hr
  simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_cons_zero] at hg
  rw [show (top - 1 : BitVec 64) = top - 1#64 from rfl, abs_slot_addr stk _ r htopSubLt hr,
    ← hinitLen, ← hg]
  exact loadVal_bytes64_word (idx := 5 * init.length + r) (F := F)
    (by rw [absFramesWords_length, List.length_append, List.length_singleton]; omega)
    hfitWs (hfrEq ▸ hm)
private structure AbsEnv (Γ : Env) : Prop where
  hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec
  hBox : Γ.Has "lk_box" lkBoxSpec
  hTag : Γ.Has "lk_obj_tag" lkObjTagSpec
  hInc : Γ.Has "lk_inc" lkIncSpec
  hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec
  hNameEq : Γ.Has "lk_name_eq" lkNameEqSpec
  hMkBVar : Γ.Has "lk_expr_mk_bvar" lkExprMkBVarSpec
  hUnshared : Γ.Has "lk_is_likely_unshared" lkIsLikelyUnsharedSpec
  hRepInsert : Γ.Has "lk_rep_cache_insert" lkRepCacheInsertSpec
  hUpdApp : Γ.Has "lk_expr_update_app" lkExprUpdateAppSpec
  hUpdLam : Γ.Has "lk_expr_update_lam" (lkExprUpdateBinderSpec 6 29#32)
  hUpdForall : Γ.Has "lk_expr_update_forall" (lkExprUpdateBinderSpec 7 31#32)
  hUpdLet : Γ.Has "lk_expr_update_let" lkExprUpdateLetSpec
  hUpdMData : Γ.Has "lk_expr_update_mdata" lkExprUpdateMDataSpec
  hUpdProj : Γ.Has "lk_expr_update_proj" lkExprUpdateProjSpec
end SecPure

/-! ## 3. Factored Sub-Block WP Helpers for `lk_expr_abstract` -/
section SecHelpers
variable {Γ : Env} {Q : Post [i64]} {X : XPost} {rt pool craw : BitVec 64} {σ : Type}
private theorem wp_call' {as bs rs : List Ty} {f : Sym} {S : Spec as bs}
    {xs : Tup (Arg Val) as} {vs : Tup Val as} {k : Tup Val bs → Expr Val Cont rs}
    {m : Mem 64} {Q' : Post rs} (h : Γ.Has f S)
    (hs : S vs m (fun r m' => wp Γ Q' X (k r) m') X) (hvs : vals xs = vs := by rfl) :
    wp Γ Q' X (.call (as := as) (bs := bs) f xs k) m :=
  wp_call_of_spec xs k (h _ _ _ _ (hvs.symm ▸ hs))
private abbrev eGet (p : BitVec 64) (i : BitVec 32)
    (k : Tup Val [i64] → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  .call (as := [i64, i32]) (bs := [i64]) "lk_ctor_get" (.var p, .imm i, ()) k
private abbrev eLoadSlot (stk fIdx off : BitVec 64)
    (k : BitVec 64 → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  eBin (.add i64) (.var fIdx) (.imm off) fun p1 => eBin (.mul i64) (.var p1.1) (.imm 8) fun p2 =>
  eBin (.add i64) (.var stk) (.var p2.1) fun p3 => .load i64 (.var p3.1) k
private abbrev eStoreSlot (stk fIdx off : BitVec 64) (a : Arg Val i64)
    (k : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  eBin (.add i64) (.var fIdx) (.imm off) fun p1 => eBin (.mul i64) (.var p1.1) (.imm 8) fun p2 =>
  eBin (.add i64) (.var stk) (.var p2.1) fun p3 => .store (t := i64) a (.var p3.1) k
private abbrev eStore2 (stk fIdx stVal slot res : BitVec 64) (k : Expr Val Cont [i64]) :
    Expr Val Cont [i64] :=
  eStoreSlot stk fIdx 2 (.imm stVal) (eStoreSlot stk fIdx slot (.var res) k)
private abbrev eWasShared (orig : BitVec 64) (body : Tup Val [i32] → Expr Val Cont [i64]) :
    Expr Val Cont [i64] :=
  .group (sig := [[i32]]) (fun _ => .cons body .nil) fun Js =>
    .call (as := [i64]) (bs := [i32]) "lk_is_likely_unshared" (.var orig, ()) fun p =>
    eCmp .eq i32 (.var p.1) (.imm 0) fun p2 =>
    .jnz (.var p2.1) (.jump Js.1 (.imm 1, ())) (.jump Js.1 (.imm 0, ()))
private abbrev eAfterUpd (rt craw orig foff out oldRes : BitVec 64) (wasShared oldOom : BitVec 32)
    (body : Tup Val [i64, i32] → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  .group (sig := [[i64, i32]]) (fun _ => .cons body .nil) fun Js =>
    eCmp .eq i64 (.var out) (.imm 0) fun p_32 =>
    .jnz (.var p_32.1) (.jump Js.1 (.var oldRes, .imm 1, ()))
      (.group (sig := [[]]) (fun _ => .cons (fun _ => .jump Js.1 (.var out, .var oldOom, ())) .nil)
        fun Js2 => eCmp .ne i32 (.var wasShared) (.imm 0) fun p_33 => .jnz (.var p_33.1)
          (.let_ { sig := [i64], code := .trunc 64 32, args := (.var foff, ()) } fun p_34 =>
            .call (as := [i64, i64, i64, i32, i64]) (bs := [i64]) "lk_rep_cache_insert"
              (.var rt, .var craw, .var orig, .var p_34.1, .var out, ()) fun _ => .jump Js2.1 ())
          (.jump Js2.1 ()))
private abbrev eAscFwd (J : Cont [i64, i64, i64, i32, i64, i32])
    (e : Tup Cont [[i64, i64, i64, i32, i64, i32]] → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  .group (sig := [[i64, i64, i64, i32, i64, i32]]) (fun _ => .cons (fun p => .jump J (.var p.1,
    .var p.2.1, .var p.2.2.1, .var p.2.2.2.1, .var p.2.2.2.2.1, .var p.2.2.2.2.2.1, ())) .nil) e
private theorem abs_has_var_wp {e : BitVec 64} (W : LkBaseWorld rt pool σ) (E : LkExprWorldOps W)
    {s : σ} {ext : AllocMap} {eE : LkExpr} {F : Mem 64 → Prop} {m : Mem 64}
    {onNoVar : Expr Val Cont [i64]} {JHas : Cont []}
    (hHasFVar : Γ.Has "lk_expr_has_fvar" lkExprHasFVarSpec)
    (hHasEMVar : Γ.Has "lk_expr_has_expr_mvar" lkExprHasExprMVarSpec)
    (he : W.RealE s eE e) (hm : (W.Inv s ext ⋆ F) m)
    (hNo : eE.structHasFVar = false → eE.structHasExprMVar = false → wp Γ Q X onNoVar m)
    (hYes : (eE.structHasFVar = true ∨ eE.structHasExprMVar = true) → JHas () m) :
    wp Γ Q X (.call (as := [i64]) (bs := [i32]) "lk_expr_has_fvar" (.var e, ()) fun p1 =>
      eCmp .eq i32 (.var p1.1) (.imm 0) fun p2 => .jnz (.var p2.1)
        (.call (as := [i64]) (bs := [i32]) "lk_expr_has_expr_mvar" (.var e, ()) fun p3 =>
          eCmp .eq i32 (.var p3.1) (.imm 0) fun p4 => .jnz (.var p4.1) onNoVar (.jump JHas ()))
        (.jump JHas ())) m := by
  refine wp_call' hHasFVar (E.expr_has_fvar_ok he hm ?_); by_cases hfv : eE.structHasFVar = true
  · rw [ite_eq_left hfv]; t_wp_unfold
    exact ⟨fun h => absurd h (by decide), fun _ => hYes (Or.inl hfv)⟩
  · have hfvF := Bool.eq_false_iff.mpr hfv; rw [ite_eq_right hfv]; t_wp_unfold
    refine ⟨fun _ => wp_call' hHasEMVar (E.expr_has_expr_mvar_ok he hm ?_), fun h => absurd rfl h⟩
    by_cases hmv : eE.structHasExprMVar = true
    · rw [ite_eq_left hmv]; t_wp_unfold
      exact ⟨fun h => absurd h (by decide), fun _ => hYes (Or.inr hmv)⟩
    · have hmvF := Bool.eq_false_iff.mpr hmv; rw [ite_eq_right hmv]; t_wp_unfold
      exact ⟨fun _ => hNo hfvF hmvF, fun h => absurd rfl h⟩
private theorem abs_descent_leaf_wp {n subst cap stk top cur off res0 : BitVec 64}
    {hasRes oom : BitVec 32} (hE : AbsEnv Γ) (W : LkBaseWorld rt pool σ) (E : LkExprWorldOps W)
    {s0 : σ} {ext : AllocMap} {curE : LkExpr} {curName : LkName}
    {substExprs : List LkExpr} {substPtrs : List (BitVec 64)} {F : Mem 64 → Prop} {m0 : Mem 64}
    {JOut : Cont [i64, i64, i64, i64, i32, i64, i32]} (hsubNe : substExprs ≠ [])
    (hnLen : substExprs.length = n.toNat)
    (hleaf : (curE = .fvar curName ∧ lkExprTag curE = 1#32) ∨
      (curE = .mvar curName ∧ lkExprTag curE = 2#32))
    (hcurReal : W.RealE s0 curE cur) (hsubR : LkExprListReal W s0 substExprs substPtrs)
    (hm0 : (W.Inv s0 ext ⋆ array64 subst substPtrs ⋆ F) m0)
    (hRes : ∀ r s' m', W.Step s0 s' → (W.Inv s' ext ⋆ array64 subst substPtrs ⋆ F) m' →
      W.RealE s' (curE.abstractPure off.toNat substExprs) r →
      JOut (cap, stk, top, cur, 1#32, r, oom, ()) m')
    (hOom : ∀ r s' m', W.Step s0 s' → (W.Inv s' ext ⋆ array64 subst substPtrs ⋆ F) m' →
      JOut (cap, stk, top, cur, hasRes, r, 1#32, ()) m') :
    wp Γ Q X (eGet cur 0 fun p_17 => .group (sig := [[i64, i64, i32]]) (fun Js6 => .cons
      (fun p_18 => .group (sig := [[]]) (fun _ => .cons (fun _ =>
        .group (sig := [[i32, i64, i32]]) (fun _ => .cons (fun p => .jump JOut (.var cap, .var stk,
          .var top, .var cur, .var p.1, .var p.2.1, .var p.2.2.1, ())) .nil) fun Js =>
          eCmp .eq i32 (.var p_18.2.2.1) (.imm 0) fun p => .jnz (.var p.1)
            (.call (as := [i64]) (bs := []) "lk_inc" (.var cur, ()) fun _ =>
              .jump Js.1 (.imm 1, .var cur, .var oom, ()))
            (.group (sig := [[i32, i32]]) (fun _ => .cons (fun p => .jump Js.1 (.var p.1,
              .var p_18.1, .var p.2.1, ())) .nil) fun Js2 => eCmp .eq i64 (.var p_18.1) (.imm 0)
              fun p => .jnz (.var p.1) (.jump Js2.1 (.var hasRes, .imm 1, ()))
                (.jump Js2.1 (.imm 1, .var oom, ())))) .nil) fun JsExit =>
      eCmp .ugt i64 (.var p_18.2.1) (.imm 0) fun p_19 => .jnz (.var p_19.1)
        (eCmp .eq i32 (.var p_18.2.2.1) (.imm 0) fun p_20 => .jnz (.var p_20.1)
          (eBin (.sub i64) (.var p_18.2.1) (.imm 1) fun p_21 =>
          eBin (.mul i64) (.var p_21.1) (.imm 8) fun p_22 =>
          eBin (.add i64) (.var subst) (.var p_22.1) fun p_23 => .load i64 (.var p_23.1) fun ld =>
          .group (sig := [[i64, i32]]) (fun _ => .cons (fun p => .jump Js6.1 (.var p.1,
            .var p_21.1, .var p.2.1, ())) .nil) fun JsIter =>
            .call (as := [i64]) (bs := [i32]) "lk_obj_tag" (.var ld, ()) fun p_24 =>
            eCmp .eq i32 (.var p_24.1) (.var (lkExprTag curE)) fun p_25 => .jnz (.var p_25.1)
              (eGet ld 0 fun p_26 => .call (as := [i64, i64, i64]) (bs := [i32]) "lk_name_eq"
                (.var pool, .var p_26.1, .var p_17.1, ()) fun p_27 =>
              eCmp .ne i32 (.var p_27.1) (.imm 0) fun p_28 => .jnz (.var p_28.1)
                (eBin (.sub i64) (.var n) (.var p_21.1) fun p_29 =>
                eBin (.sub i64) (.var p_29.1) (.imm 1) fun p_30 => .group (sig := [[i64]])
                  (fun _ => .cons (fun p => .jump JsIter.1 (.var p.1, .imm 1, ())) .nil) fun JsBvr
                  => eCmp .uge i64 (.var off) (.imm 1048575) fun p_31 => .jnz (.var p_31.1)
                    (.jump JsBvr.1 (.imm 0, ()))
                    (eBin (.sub i64) (.imm 1048575) (.var off) fun p_32 =>
                    eCmp .uge i64 (.var p_30.1) (.var p_32.1) fun p_33 => .jnz (.var p_33.1)
                      (.jump JsBvr.1 (.imm 0, ()))
                      (eBin (.add i64) (.var off) (.var p_30.1) fun p_34 =>
                      .call (as := [i64]) (bs := [i64]) "lk_box" (.var p_34.1, ()) fun p_35 =>
                      .call (as := [i64, i64]) (bs := [i64]) "lk_expr_mk_bvar"
                        (.var rt, .var p_35.1, ()) fun p => .jump JsBvr.1 (.var p.1, ()))))
                (.jump JsIter.1 (.var p_18.1, .var p_18.2.2.1, ())))
              (.jump JsIter.1 (.var p_18.1, .var p_18.2.2.1, ())))
          (.jump JsExit.1 ())) (.jump JsExit.1 ())) .nil)
      fun Js6 => .jump Js6.1 (.var res0, .var n, .imm 0, ())) m0 := by
  obtain ⟨hFVarEq, hMVarEq, _⟩ := lkExpr_abstractPure_eq substExprs hsubNe
  let F0 := array64 subst substPtrs ⋆ F; let sc := lkAbstractScan off.toNat substExprs.length curE
  have hlenPtr := (lkExprListReal_length hsubR).symm
  have habsLeaf : curE.abstractPure off.toNat substExprs =
      match sc substExprs 0 with | some idx => .bvar idx | none => curE := by
    dsimp only [sc]; rcases hleaf with ⟨hce, _⟩ | ⟨hce, _⟩; · rw [hce]; exact hFVarEq _ _
    · rw [hce]; exact hMVarEq _ _
  refine wp_call' hE.hGet ((show ∀ Q', (∀ curNm, W.RealN s0 curName curNm → Q' (curNm, ()) m0) →
      lkCtorGetSpec (cur, 0#32, ()) m0 Q' X from fun Q' hQ' => by
    rcases hleaf with ⟨hce, _⟩ | ⟨hce, _⟩
    · exact E.expr_fvar_name_ok (hce ▸ hcurReal) (F := F0) (by dsimp only [F0]; sep_ac hm0) hQ'
    · exact E.expr_mvar_name_ok (hce ▸ hcurReal) (F := F0) (by dsimp only [F0]; sep_ac hm0) hQ')
    _ fun curNm hnm => ?_)
  refine wp_while_record (ts := [i64, i64, i32]) (α := BitVec 64 × BitVec 64 × BitVec 32 × σ)
    (fun st => (st.1, st.2.1, st.2.2.1, ()))
    (fun st => if st.2.2.1 = 0#32 then st.2.1.toNat + 1 else 0)
    (fun st => let (res, j, found, s) := st; j.toNat ≤ substExprs.length ∧ W.Step s0 s ∧
      ((found = 0#32 ∧ sc (substExprs.drop j.toNat) j.toNat = none) ∨
       (found = 1#32 ∧ ∃ idx, sc substExprs 0 = some idx ∧
        (res = 0#64 ∨ W.RealE s (.bvar idx) res))))
    (fun st => W.Inv st.2.2.2 ext) F0
    (fun _L hL => hL (res0, n, 0#32, s0) m0
      ⟨by omega, W.step_refl s0, Or.inl ⟨rfl, by rw [← hnLen, List.drop_length]; rfl⟩⟩
      (by dsimp only [F0]; sep_ac hm0)) fun _L ⟨res, j, found, s⟩ m1 ⟨hjLe, hst, hinv⟩ hm1 ih => ?_
  dsimp only [Blocks.get] at hjLe hst hinv hm1 ⊢
  refine wp_join_state0 (α := Unit) (fun _ m' => m' = m1 ∧ (j = 0#64 ∨ found ≠ 0#32))
    (fun _J _ m' ⟨hmEq, hexit⟩ => by
      subst hmEq; refine wp_join_group (fun p m'' => JOut (cap, stk, top, cur, p.1, p.2.1,
        p.2.2.1, ()) m'') (fun _ _ _ h => h) fun JPost hJPost => ?_
      rcases hinv with ⟨rfl, hnone⟩ | ⟨rfl, idx, hsome, hresBvr⟩
      · have hnone0 : sc substExprs 0 = none := by
          rcases hexit with rfl | hne; · simpa using hnone
          exact absurd rfl hne
        t_wp_unfold; exact ⟨fun _ => wp_call' hE.hInc (W.inc_ok
          (W.valid_mono hst (W.valid_of_realE hcurReal)) (F := F0) hm1 fun s'' m'' hst''
          hm'' => hJPost _ _ (hRes cur s'' m'' (W.step_trans hst hst'')
            (by dsimp only [F0] at hm''; sep_ac hm'')
            (by rw [habsLeaf, hnone0]; exact W.realE_mono (W.step_trans hst hst'') hcurReal))),
          fun h => absurd rfl h⟩
      · t_wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ =>
          wp_join_group (fun p m'' => JPost (p.1, res, p.2.1, ()) m'') (fun _ _ _ h => h)
            fun JFound hJFound => ?_⟩
        by_cases hr0 : res = 0#64
        · t_wp_unfold; exact ⟨fun _ => hJFound _ _ (hJPost _ _
            (hOom res s m' hst (by dsimp only [F0] at hm1; sep_ac hm1))), fun h => absurd hr0 h⟩
        · rcases hresBvr with hbad | hbvrReal; · exact absurd hbad hr0
          t_wp_unfold; exact ⟨fun h => absurd h hr0, fun _ => hJFound _ _ (hJPost _ _
            (hRes res s m' hst (by dsimp only [F0] at hm1; sep_ac hm1)
              (by rw [habsLeaf, hsome]; exact hbvrReal)))⟩) (fun JExit hJExit => ?_)
  by_cases hj0 : j = 0#64
  · subst hj0; t_wp_unfold; exact ⟨fun h => absurd h (by decide),
      fun _ => hJExit () m1 ⟨rfl, Or.inl rfl⟩⟩
  · have hjPos := bv64_pos_of_ne_zero hj0
    have hgt : (0 : BitVec 64).ult j = true := bv64_ult_t hjPos
    rcases hinv with ⟨rfl, hnone⟩ | ⟨rfl, hsome⟩
    · have hj1 := bv64_sub1_toNat hjPos
      have hj1Lt : (j - 1#64).toNat < substExprs.length := by omega
      have hld : loadVal m1 i64 (subst + (j - 1) * 8) =
          some (substPtrs[(j - 1#64).toNat]'(by omega)) := by
        rw [show (j - 1 : BitVec 64) = j - 1#64 from rfl, show (8 : BitVec 64) = 8#64 from rfl,
          bv64_mul8_any]
        exact loadVal_array64 (R := W.Inv s ext ⋆ F) (by omega)
          (by dsimp only [F0] at hm1; sep_ac hm1)
      have hsReal := lkExprListReal_getElem (lkExprListReal_mono hst hsubR) hj1Lt (by omega)
      have hstepScan := lkAbstractScan_drop_step off.toNat substExprs.length curE
        substExprs (j - 1#64).toNat hj1Lt
      dsimp only [sc] at hnone
      rw [show (j - 1#64).toNat + 1 = j.toNat by omega, hnone] at hstepScan
      t_wp_unfold; refine ⟨fun _ => ⟨fun _ => ⟨_, hld, ?_⟩, fun h => absurd rfl h⟩,
        fun h => absurd (hgt.symm.trans h) (by decide)⟩
      refine wp_join_state (ts := [i64, i32]) (α := BitVec 64 × BitVec 32 × σ)
        (fun st => (st.1, st.2.1, ()))
        (fun st m2 => let (nres, nfound, s2) := st; W.Step s0 s2 ∧ (W.Inv s2 ext ⋆ F0) m2 ∧
          ((nfound = 0#32 ∧ sc (substExprs.drop (j - 1#64).toNat) (j - 1#64).toNat = none) ∨
           (nfound = 1#32 ∧ ∃ idx, sc substExprs 0 = some idx ∧
             (nres = 0#64 ∨ W.RealE s2 (.bvar idx) nres))))
        (fun _J ⟨nres, nfound, s2⟩ m2 ⟨hst2, hm2, hinv2⟩ => by
          dsimp only [Blocks.get]; refine ih (nres, j - 1#64, nfound, s2) m2 ?_
            ⟨by omega, hst2, hinv2⟩ hm2
          rcases hinv2 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> dsimp only
          · rw [ite_eq_left rfl, ite_eq_left rfl]; omega
          · rw [ite_eq_right (by decide), ite_eq_left rfl]; omega)
        (fun JIter hJIter => wp_call' hE.hTag (E.expr_tag_ok hsReal hm1 ?_))
      by_cases htagEq : lkExprTag substExprs[(j - 1#64).toNat] = lkExprTag curE
      · have hmatch : (∃ sNm, substExprs[(j - 1#64).toNat] = .fvar sNm ∧ curE = .fvar curName) ∨
            (∃ sNm, substExprs[(j - 1#64).toNat] = .mvar sNm ∧ curE = .mvar curName) := by
          rcases hleaf with ⟨hce, ht⟩ | ⟨hce, ht⟩ <;>
            (rw [ht] at htagEq; cases hsE : substExprs[(j - 1#64).toNat] <;>
              simp only [hsE, lkExprTag] at htagEq)
          all_goals first
            | exact Or.inl ⟨_, rfl, hce⟩ | exact Or.inr ⟨_, rfl, hce⟩
            | exact absurd htagEq (by decide)
        t_wp_unfold; refine ⟨fun _ => wp_call' hE.hGet ((show ∀ Q', (∀ sNm sNmP, W.RealN s sNm sNmP
            → ((substExprs[(j - 1#64).toNat] = .fvar sNm ∧ curE = .fvar curName) ∨
               (substExprs[(j - 1#64).toNat] = .mvar sNm ∧ curE = .mvar curName)) →
            Q' (sNmP, ()) m1) → lkCtorGetSpec _ m1 Q' X from fun Q' hQ' => by
          rcases hmatch with ⟨sNm, hsE, hce⟩ | ⟨sNm, hsE, hce⟩
          · exact E.expr_fvar_name_ok (hsE ▸ hsReal) hm1 fun p hp =>
              hQ' sNm p hp (Or.inl ⟨hsE, hce⟩)
          · exact E.expr_mvar_name_ok (hsE ▸ hsReal) hm1 fun p hp =>
              hQ' sNm p hp (Or.inr ⟨hsE, hce⟩)) _ fun sNm sNmP hsNmP hpair =>
          wp_call' hE.hNameEq (E.name_eq_ok hsNmP (W.realN_mono hst hnm) hm1 ?_)),
          fun h => absurd htagEq h⟩
        by_cases hneq : (sNm == curName) = true
        · rw [ite_eq_left hneq]
          have hidxEq : sc (substExprs.drop (j - 1#64).toNat) (j - 1#64).toNat =
              some (off.toNat + substExprs.length - (j - 1#64).toNat - 1) := by
            dsimp only [sc]; rw [hstepScan]
            have hc : (curName == sNm) = true := by rw [lkName_beq_comm]; exact hneq
            rcases hpair with ⟨hsE, hce⟩ | ⟨hsE, hce⟩ <;> simp only [hsE, hce, hc, ↓reduceIte]
          have hdelta : ((n - (j - 1#64)) - 1#64).toNat =
              substExprs.length - (j - 1#64).toNat - 1 := by
            have hnj : (n - (j - 1#64)).toNat = n.toNat - (j - 1#64).toNat :=
              BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)
            rw [bv64_sub1_toNat (by omega), hnj]; omega
          t_wp_unfold; refine ⟨fun _ => wp_join_state (ts := [i64]) (α := BitVec 64 × σ)
            (fun st => (st.1, ())) (fun st m2 => W.Step s0 st.2 ∧ (W.Inv st.2 ext ⋆ F0) m2 ∧
              (st.1 = 0#64 ∨
                W.RealE st.2 (.bvar (off.toNat + substExprs.length - (j - 1#64).toNat - 1)) st.1))
            (fun _J ⟨r, s2⟩ m2 ⟨hst2, hm2, hr⟩ => hJIter (r, 1#32, s2) m2
              ⟨hst2, hm2, Or.inr ⟨rfl, _, lkAbstractScan_drop_some_aux _ _ _ _ 0 _ _
                (by simpa using hidxEq), hr⟩⟩)
            (fun JBvr hJBvr => ?_), fun h => by simp at h⟩
          by_cases hoffBig : lkExprMaxBvr ≤ off.toNat
          · have huge1 : (1048575 : BitVec 64).ule off = true := bv64_ule_t hoffBig
            t_wp_unfold; exact ⟨fun _ => hJBvr (0#64, s) m1 ⟨hst, hm1, Or.inl rfl⟩,
              fun h => absurd (huge1.symm.trans h) (by decide)⟩
          · have huge1 : (1048575 : BitVec 64).ule off = false := bv64_ule_f hoffBig
            have hrem : (1048575 - off : BitVec 64).toNat = lkExprMaxBvr - off.toNat := by
              unfold lkExprMaxBvr at hoffBig ⊢
              rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change off.toNat ≤ 1048575; omega)]
              rfl
            t_wp_unfold; refine ⟨fun h => absurd (huge1.symm.trans h) (by decide), fun _ => ?_⟩
            by_cases hdelBig : lkExprMaxBvr - off.toNat ≤ ((n - (j - 1#64)) - 1#64).toNat
            · have huge2 : (1048575 - off : BitVec 64).ule ((n - (j - 1)) - 1) = true :=
                bv64_ule_t (by rw [hrem]; exact hdelBig)
              exact ⟨fun _ => hJBvr (0#64, s) m1 ⟨hst, hm1, Or.inl rfl⟩,
                fun h => absurd (huge2.symm.trans h) (by decide)⟩
            · have huge2 : (1048575 - off : BitVec 64).ule ((n - (j - 1)) - 1) = false :=
                bv64_ule_f (by rw [hrem]; exact hdelBig)
              have hidxLt : off.toNat + substExprs.length - (j - 1#64).toNat - 1 <
                  lkExprMaxBvr := by unfold lkExprMaxBvr at hoffBig hdelBig ⊢; omega
              have hsumEq : off + ((n - (j - 1)) - 1) =
                  BitVec.ofNat 64 (off.toNat + substExprs.length - (j - 1#64).toNat - 1) := by
                apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add,
                  show ((n - (j - 1)) - 1 : BitVec 64) = (n - (j - 1#64)) - 1#64 from rfl,
                  hdelta, BitVec.toNat_ofNat]; unfold lkExprMaxBvr at hidxLt; omega
              refine ⟨fun h => absurd (huge2.symm.trans h) (by decide), fun _ => ?_⟩
              refine wp_call' hE.hBox ?_; dsimp only [vals, Arg.val, lkBoxSpec]
              refine wp_call' hE.hMkBVar ?_; dsimp only [vals, Arg.val]; rw [hsumEq]
              exact E.mk_bvar_ok hidxLt hm1 fun r s2 m2 hst2 hm2 hr =>
                hJBvr (r, s2) m2 ⟨W.step_trans hst hst2, hm2,
                  hr.elim Or.inl (fun ⟨_, hre⟩ => Or.inr hre)⟩
        · rw [ite_eq_right hneq]; have hnone' : sc (substExprs.drop (j - 1#64).toNat)
              (j - 1#64).toNat = none := by
            dsimp only [sc]; rw [hstepScan]; have hc : (curName == sNm) = false := by
              rw [lkName_beq_comm]; exact Bool.eq_false_iff.mpr hneq
            rcases hpair with ⟨hsE, hce⟩ | ⟨hsE, hce⟩ <;>
              simp only [hsE, hce, hc, Bool.false_eq_true, ↓reduceIte]
          t_wp_unfold; exact ⟨fun h => absurd rfl h,
            fun _ => hJIter (res, 0#32, s) m1 ⟨hst, hm1, Or.inl ⟨rfl, hnone'⟩⟩⟩
      · have hnone' : sc (substExprs.drop (j - 1#64).toNat) (j - 1#64).toNat = none := by
          dsimp only [sc]; rw [hstepScan]; rcases hleaf with ⟨hce, ht⟩ | ⟨hce, ht⟩ <;>
            (rw [ht] at htagEq; cases hsE : substExprs[(j - 1#64).toNat] <;>
              simp only [hsE, hce, lkExprTag] at htagEq ⊢)
          all_goals first | rfl | exact absurd trivial htagEq
        t_wp_unfold; exact ⟨fun h => absurd h htagEq,
          fun _ => hJIter (res, 0#32, s) m1 ⟨hst, hm1, Or.inl ⟨rfl, hnone'⟩⟩⟩
    · t_wp_unfold; exact ⟨fun _ => ⟨fun h => absurd h (by decide),
        fun _ => hJExit () m1 ⟨rfl, Or.inr (by decide)⟩⟩,
        fun h => absurd (hgt.symm.trans h) (by decide)⟩
private theorem abs_was_shared_wp {orig : BitVec 64} (hE : AbsEnv Γ) (W : LkBaseWorld rt pool σ)
    (E : LkExprWorldOps W) {s : σ} {ext : AllocMap} {origE : LkExpr} {F : Mem 64 → Prop}
    {m : Mem 64} {body : Tup Val [i32] → Expr Val Cont [i64]} (horig : W.RealE s origE orig)
    (hm : (W.Inv s ext ⋆ F) m)
    (hBody : ∀ ws : BitVec 32, (ws = 0#32 ∨ ws = 1#32) → wp Γ Q X (body (ws, ())) m) :
    wp Γ Q X (eWasShared orig body) m :=
  wp_join_state1 (t := i32) (α := BitVec 32) id (fun ws m' => m' = m ∧ (ws = 0#32 ∨ ws = 1#32))
    (fun _J ws m' ⟨hmEq, hws⟩ => hmEq ▸ hBody ws hws) (fun J hJ =>
      wp_call' hE.hUnshared (E.expr_is_unshared_ok horig hm fun b hb => by
        rcases hb with rfl | rfl <;> t_wp_unfold
        · exact ⟨fun _ => hJ 1#32 m ⟨rfl, Or.inr rfl⟩, fun h => absurd rfl h⟩
        · exact ⟨fun h => absurd h (by decide), fun _ => hJ 0#32 m ⟨rfl, Or.inl rfl⟩⟩))
private theorem abs_after_update_wp {stk orig foff out oldRes : BitVec 64}
    {wasShared oldOom : BitVec 32} (hE : AbsEnv Γ) (W : LkBaseWorld rt pool σ)
    (E : LkExprWorldOps W) {s : σ} {ext0 : AllocMap} {crawCap stkCap : Nat}
    {cb : LkRepCacheBuf craw} {origE : LkExpr} {subst : List LkExpr} {F : Mem 64 → Prop}
    {m : Mem 64} {body : Tup Val [i64, i32] → Expr Val Cont [i64]}
    (hextOk : AbsExtOk ext0 craw stk cb)
    (hcbWf : cb.Wf (absExt ext0 craw crawCap stk stkCap cb) (W.RealE s)
      (fun off x => x.abstractPure off subst))
    (hfoff32 : foff.toNat < 2 ^ 32) (horig : W.RealE s origE orig)
    (hout : out = 0#64 ∨ (out ≠ 0#64 ∧ W.RealE s (origE.abstractPure foff.toNat subst) out))
    (hm : (W.Inv s (absExt ext0 craw crawCap stk stkCap cb) ⋆ cb.mem ⋆ F) m)
    (hBody : ∀ nres noom s' (cb' : LkRepCacheBuf craw) m', W.Step s s' → AbsExtOk ext0 craw stk cb'
      → cb'.Wf (absExt ext0 craw crawCap stk stkCap cb') (W.RealE s')
        (fun off x => x.abstractPure off subst) →
      (W.Inv s' (absExt ext0 craw crawCap stk stkCap cb') ⋆ cb'.mem ⋆ F) m' →
      (noom = 1#32 ∨ (noom = oldOom ∧ W.RealE s' (origE.abstractPure foff.toNat subst) nres)) →
      wp Γ Q X (body (nres, noom, ())) m') :
    wp Γ Q X (eAfterUpd rt craw orig foff out oldRes wasShared oldOom body) m := by
  let ext (c : LkRepCacheBuf craw) := absExt ext0 craw crawCap stk stkCap c
  refine wp_join_state (ts := [i64, i32]) (α := BitVec 64 × BitVec 32 × σ × LkRepCacheBuf craw)
    (fun st => (st.1, st.2.1, ())) (fun st m' => let (nres, noom, s', cb') := st
      W.Step s s' ∧ AbsExtOk ext0 craw stk cb' ∧
      cb'.Wf (ext cb') (W.RealE s') (fun off x => x.abstractPure off subst) ∧
      (W.Inv s' (ext cb') ⋆ cb'.mem ⋆ F) m' ∧
      (noom = 1#32 ∨ (noom = oldOom ∧ W.RealE s' (origE.abstractPure foff.toNat subst) nres)))
    (fun _J ⟨nres, noom, s', cb'⟩ m' ⟨h1, h2, h3, h4, h5⟩ =>
      hBody nres noom s' cb' m' h1 h2 h3 h4 h5) (fun J hJ => ?_)
  rcases hout with rfl | ⟨houtNe, houtReal⟩
  · t_wp_unfold; exact ⟨fun _ => hJ (oldRes, 1#32, s, cb) m
      ⟨W.step_refl s, hextOk, hcbWf, hm, Or.inl rfl⟩, fun h => absurd rfl h⟩
  · t_wp_unfold; refine ⟨fun h => absurd h houtNe, fun _ => wp_join_state0
      (α := σ × LkRepCacheBuf craw) (fun st m' => let (s', cb') := st
        W.Step s s' ∧ AbsExtOk ext0 craw stk cb' ∧
        cb'.Wf (ext cb') (W.RealE s') (fun off x => x.abstractPure off subst) ∧
        (W.Inv s' (ext cb') ⋆ cb'.mem ⋆ F) m')
      (fun _J2 ⟨s', cb'⟩ m' ⟨h1, h2, h3, h4⟩ =>
        hJ (out, oldOom, s', cb') m' ⟨h1, h2, h3, h4, Or.inr ⟨rfl, W.realE_mono h1 houtReal⟩⟩)
      (fun J2 hJ2 => ?_)⟩
    by_cases hsh : wasShared = 0#32
    · subst hsh; t_wp_unfold; exact ⟨fun h => absurd rfl h,
        fun _ => hJ2 (s, cb) m ⟨W.step_refl s, hextOk, hcbWf, hm⟩⟩
    · have htrunc : (foff.setWidth 32).toNat = foff.toNat := by
        rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt hfoff32]
      t_wp_unfold; refine ⟨fun _ => wp_call' hE.hRepInsert (E.rep_cache_insert_ok hcbWf horig
        (by rw [htrunc]; exact houtReal) hm fun _ s' ext' cb' m' hst' hupd hcbWf' hm' => ?_),
        fun h => absurd h hsh⟩
      obtain ⟨hextOk', hextEq⟩ := absExt_cache_insert hextOk hcbWf hcbWf' hupd
      rw [hextEq] at hcbWf' hm'; exact hJ2 (s', cb') m' ⟨hst', hextOk', hcbWf', hm'⟩
private theorem abs_store2_wp {stk top res : BitVec 64} {init : List AbsFrame} {fr : AbsFrame}
    {tail : List UInt8} {F : Mem 64 → Prop} {m : Mem 64} {k : Expr Val Cont [i64]}
    (st2 : Bool) (hinitLen : init.length = (top - 1#64).toNat)
    (htopSubLt : (top - 1#64).toNat < 2 ^ 58)
    (hfitWs : 8 * (absFramesWords (init ++ [fr])).length + tail.length < 2 ^ 64)
    (hm : (bytes stk (bytes64 (absFramesWords (init ++ [fr])) ++ tail) ⋆ F) m)
    (hk : ∀ m2, (bytes stk (bytes64 (absFramesWords (init ++ [if st2 then
        { fr with st := 2, w4 := res } else { fr with st := 1, w3 := res }])) ++ tail) ⋆ F) m2 →
      wp Γ Q X k m2) :
    wp Γ Q X (eStore2 stk ((top - 1) * 5) (if st2 then 2 else 1) (if st2 then 4 else 3) res k)
      m := by
  have ha : ∀ (r : Nat) (hr : r < 5), stk + ((top - 1) * 5 + BitVec.ofNat 64 r) * 8 =
      stk + BitVec.ofNat 64 (8 * (5 * init.length + r)) := fun r hr => by
    rw [show (top - 1 : BitVec 64) = top - 1#64 from rfl,
      abs_slot_addr stk _ r htopSubLt hr, ← hinitLen]
  have hlen : 5 * init.length + 4 < (absFramesWords (init ++ [fr])).length := by
    rw [absFramesWords_length, List.length_append, List.length_singleton]; omega
  cases st2
  · exact wp_store_bytes64_word (.imm 1) (idx := 5 * init.length + 2) (F := F) (by omega) hfitWs hm
      (ha 2 (by omega)) fun m1 hm1 => wp_store_bytes64_word (.var res) (idx := 5 * init.length + 3)
        (F := F) (by rw [List.length_set]; omega) (by rw [List.length_set]; exact hfitWs) hm1
        (ha 3 (by omega)) fun m2 hm2 => hk m2 (by
          dsimp only [Arg.val, absFramesWords] at hm2 ⊢
          simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
            absFramesWords_set_last] at hm2 ⊢; exact hm2)
  · exact wp_store_bytes64_word (.imm 2) (idx := 5 * init.length + 2) (F := F) (by omega) hfitWs hm
      (ha 2 (by omega)) fun m1 hm1 => wp_store_bytes64_word (.var res) (idx := 5 * init.length + 4)
        (F := F) (by rw [List.length_set]; omega) (by rw [List.length_set]; exact hfitWs) hm1
        (ha 4 (by omega)) fun m2 hm2 => hk m2 (by
          dsimp only [Arg.val, absFramesWords] at hm2 ⊢
          simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
            absFramesWords_set_last] at hm2 ⊢; exact hm2)
private theorem abs_descent_compound_wp (hE : AbsEnv Γ) (W : LkBaseWorld rt pool σ)
    (E : LkExprWorldOps W) {s0 : σ} {ext0 : AllocMap} {crawCap : Nat} {e0 : LkExpr}
    {substExprs : List LkExpr} {F : Mem 64 → Prop} {st : AbsLoopSt (craw := craw) σ} {mL : Mem 64}
    {L : Cont [i64, i64, i64, i64, i64, i32, i64, i32]}
    {JOut : Cont [i64, i64, i64, i64, i32, i64, i32]}
    (hInv : AbsLoopInv W s0 ext0 crawCap e0 substExprs st) (hoom0 : st.oom = 0#32)
    (hhr0 : st.hasRes = 0#32)
    (hhasVar : st.curE.structHasFVar = true ∨ st.curE.structHasExprMVar = true)
    (ht1 : lkExprTag st.curE ≠ 1#32) (ht2 : lkExprTag st.curE ≠ 2#32)
    (hmL : (AbsLoopMem W ext0 crawCap st ⋆ F) mL)
    (ih : ∀ (st' : AbsLoopSt (craw := craw) σ) ml', st'.meas < st.meas →
      AbsLoopInv W s0 ext0 crawCap e0 substExprs st' →
      (AbsLoopMem W ext0 crawCap st' ⋆ F) ml' → L st'.proj ml')
    (hJOut : ∀ (p : Tup Val [i64, i64, i64, i64, i32, i64, i32]) (m : Mem 64),
      L (p.1, p.2.1, p.2.2.1, p.2.2.2.1, st.off,
        p.2.2.2.2.1, p.2.2.2.2.2.1, p.2.2.2.2.2.2.1, ()) m → JOut p m) :
    wp Γ Q X (.group (sig := [[i64, i64, i32]]) (fun _ => .cons (fun p =>
      eBin (.mul i64) (.var st.top) (.imm 5) fun p_18 =>
      eBin (.mul i64) (.var p_18.1) (.imm 8) fun p_19 =>
      eBin (.add i64) (.var p.2.1) (.var p_19.1) fun p_20 =>
      .store (t := i64) (.var st.cur) (.var p_20.1)
      (eStoreSlot p.2.1 p_18.1 1 (.var st.off) (eStoreSlot p.2.1 p_18.1 2 (.imm 0)
      (eStoreSlot p.2.1 p_18.1 3 (.imm 0) (eStoreSlot p.2.1 p_18.1 4 (.imm 0)
      (eBin (.add i64) (.var st.top) (.imm 1) fun p_33 => .group (sig := [[i64]])
        (fun _ => .cons (fun p_34 => .jump JOut (.var p.1, .var p.2.1, .var p_33.1, .var p_34.1,
          .var st.hasRes, .var st.res, .var p.2.2.1, ())) .nil) fun Js =>
        eCmp .eq i32 (.var (lkExprTag st.curE)) (.imm 5) fun q => .jnz (.var q.1)
          (eGet st.cur 0 fun q => .jump Js.1 (.var q.1, ()))
          (.group (sig := [[i64]]) (fun _ => .cons (fun q => .jump Js.1 (.var q.1, ())) .nil)
            fun Js1 => .group (sig := [[]]) (fun _ => .cons (fun _ => eGet st.cur 1 fun q =>
              .jump Js1.1 (.var q.1, ())) .nil) fun JsBind =>
              eCmp .eq i32 (.var (lkExprTag st.curE)) (.imm 6) fun q => .jnz (.var q.1)
                (.jump JsBind.1 ())
                (eCmp .eq i32 (.var (lkExprTag st.curE)) (.imm 7) fun q => .jnz (.var q.1)
                  (.jump JsBind.1 ())
                  (eCmp .eq i32 (.var (lkExprTag st.curE)) (.imm 8) fun q => .jnz (.var q.1)
                    (.jump JsBind.1 ())
                    (.group (sig := [[i64]]) (fun _ => .cons (fun q =>
                      .jump Js1.1 (.var q.1, ())) .nil) fun Js2 =>
                      eCmp .eq i32 (.var (lkExprTag st.curE)) (.imm 10) fun q => .jnz (.var q.1)
                        (eGet st.cur 1 fun q => .jump Js2.1 (.var q.1, ()))
                        (eGet st.cur 2 fun q => .jump Js2.1 (.var q.1, ())))))))))))) .nil)
      fun Js => eCmp .eq i64 (.var st.top) (.var st.cap) fun p_18 => .jnz (.var p_18.1)
      (eBin (.shl i64) (.var st.cap) (.imm 1) fun p_19 =>
      eCmp .ule i64 (.var p_19.1) (.var st.cap) fun p_20 => .jnz (.var p_20.1)
        (.jump L (.var st.cap, .var st.stk, .var st.top, .var st.cur, .var st.off, .var st.hasRes,
          .var st.res, .imm 1, ()))
        (eCmp .ugt i64 (.var p_19.1) (.imm 16777216) fun p_21 => .jnz (.var p_21.1)
          (.jump L (.var st.cap, .var st.stk, .var st.top, .var st.cur, .var st.off, .var st.hasRes,
            .var st.res, .imm 1, ()))
          (eBin (.mul i64) (.var p_19.1) (.imm 40) fun p_22 =>
          .call (as := [i64, i64, i64]) (bs := [i64]) "c0_mheap_realloc"
            (.var rt, .var st.stk, .var p_22.1, ()) fun p =>
          eCmp .eq i64 (.var p.1) (.imm 0) fun p_23 => .jnz (.var p_23.1)
            (.jump L (.var st.cap, .var st.stk, .var st.top, .var st.cur, .var st.off,
              .var st.hasRes, .var st.res, .imm 1, ()))
            (.jump Js.1 (.var p_19.1, .var p.1, .var st.oom, ())))))
      (.jump Js.1 (.var st.cap, .var st.stk, .var st.oom, ()))) mL := by
  rcases hInv with ⟨hstL, hextL, hcbWfL, hstk0L, hcapPosL, hcapLeL, htopEqL, htopLeL,
    hcapBytesL, hcapLtL, hfitL, htotLenL, hchainL, hresOkL⟩
  have hcurOkL := hresOkL hoom0; rw [ite_eq_left hhr0] at hcurOkL
  rcases hcurOkL with ⟨hoffEq, hcurReal⟩; dsimp only [AbsLoopMem] at hmL
  have hoffLe : st.off.toNat ≤ st.frames.length := by
    rw [hoffEq]; simpa using absChainFrom_off_le (Nat.zero_le 0) hchainL
  let ext (p : BitVec 64) (c : Nat) := absExt ext0 craw crawCap p c st.cb
  have hOomStep : ∀ mO, (W.Inv st.s (ext st.stk st.stkCap) ⋆
      bytes st.stk (bytes64 (absFramesWords st.frames) ++ st.tail) ⋆ st.cb.mem ⋆ F) mO →
      L (st.cap, st.stk, st.top, st.cur, st.off, st.hasRes, st.res, 1#32, ()) mO := fun mO hmO =>
    ih { st with oom := 1#32 } mO (by simp only [AbsLoopSt.meas, hoom0, ↓reduceIte,
        show (1#32 : BitVec 32) = 0#32 ↔ False by decide]; omega)
      ⟨hstL, hextL, hcbWfL, hstk0L, hcapPosL, hcapLeL, htopEqL, htopLeL, hcapBytesL, hcapLtL,
        hfitL, htotLenL, hchainL, fun h => by dsimp only at h; exact absurd h (by decide)⟩
      (by dsimp only [AbsLoopMem, ext] at hmO ⊢; sep_ac hmO)
  refine wp_join_state (ts := [i64, i64, i32]) (α := BitVec 64 × BitVec 64 × Nat × List UInt8)
    (fun q => (q.1, q.2.1, st.oom, ())) (fun q m' => let (cap', stk', stkCap', tail') := q
      AbsExtOk ext0 craw stk' st.cb ∧
      st.cb.Wf (ext stk' stkCap') (W.RealE st.s) (fun off x => x.abstractPure off substExprs) ∧
      stk' ≠ 0#64 ∧ 0 < cap'.toNat ∧ cap'.toNat ≤ 0x01000000 ∧ st.top.toNat < cap'.toNat ∧
      40 * cap'.toNat ≤ stkCap' ∧ stkCap' < 2 ^ 64 ∧ stk'.toNat + stkCap' < 2 ^ 64 ∧
      40 * st.frames.length + tail'.length = stkCap' ∧ (W.Inv st.s (ext stk' stkCap') ⋆
        bytes stk' (bytes64 (absFramesWords st.frames) ++ tail') ⋆ st.cb.mem ⋆ F) m')
    (fun _J ⟨cap', stk', stkCap', tail'⟩ m2 ⟨hext1, hcbWf1, hstk01, hcapPos1, hcapLe1, htopLt1,
      hcapBytes1, hcapLt1, hfit1, htotLen1, hm2⟩ => ?_) (fun J hJ => by
      by_cases hfull : st.top = st.cap
      · obtain ⟨hncap, hule, hmul, hne⟩ := abs_realloc_arith hcapPosL hcapLeL
        t_wp_unfold; refine ⟨fun _ => ⟨fun h => absurd (hule.symm.trans h) (by decide),
          fun _ => ?_⟩, fun h => absurd hfull h⟩
        by_cases hbig : 0x01000000 < 2 * st.cap.toNat
        · have hugt : (16777216 : BitVec 64).ult (st.cap <<< (1 : BitVec 64)) = true :=
            bv64_ult_t (by rw [hncap]; exact hbig)
          exact ⟨fun _ => hOomStep mL (by dsimp only [ext]; sep_ac hmL),
            fun h => absurd (hugt.symm.trans h) (by decide)⟩
        · have hugt : (16777216 : BitVec 64).ult (st.cap <<< (1 : BitVec 64)) = false :=
            bv64_ult_f (by rw [hncap]; exact hbig)
          have hlenBs : (bytes64 (absFramesWords st.frames) ++ st.tail).length = st.stkCap := by
            rw [List.length_append, bytes64_length, absFramesWords_length]; omega
          refine ⟨fun h => absurd (hugt.symm.trans h) (by decide), fun _ => wp_call' hE.hRealloc
            (W.realloc_ok (F := st.cb.mem ⋆ F) (absExt_stk hextL) hlenBs hne (by sep_ac hmL) ?_)⟩
          rintro np m1 (⟨rfl, hm1⟩ | ⟨newCap, bs', hnp0, hnewLe, hnewLt64, hfit', hnone, hbsLen',
            hpre, hm1⟩)
          · t_wp_unfold; exact ⟨fun _ => hOomStep m1 (by dsimp only [ext]; sep_ac hm1),
              fun h => absurd rfl h⟩
          · obtain ⟨hextOk', hextEq, hcbEq⟩ := absExt_realloc (crawCap := crawCap)
              (stkCap := st.stkCap) (newCap := newCap) hextL hnone
            rw [hextEq] at hm1
            have hwsLen : 8 * (absFramesWords st.frames).length = 40 * st.frames.length := by
              rw [absFramesWords_length]; omega
            have hnewLe' : 40 * (2 * st.cap.toNat) ≤ newCap := by
              change ((st.cap <<< (1 : BitVec 64)) * 40#64).toNat ≤ newCap at hnewLe
              rwa [hmul] at hnewLe
            have hbsEq : bs' = bytes64 (absFramesWords st.frames) ++
                bs'.drop (40 * st.frames.length) := by
              rw [← hwsLen]; exact bytes_u64_realloc_eq hpre (by omega)
                (by rw [hwsLen]; change _ ≤ ((st.cap <<< (1 : BitVec 64)) * 40#64).toNat
                    rw [hmul]; omega)
            t_wp_unfold; exact ⟨fun h => absurd h hnp0, fun _ =>
              hJ (st.cap <<< (1 : BitVec 64), np, newCap, bs'.drop (40 * st.frames.length)) m1
                ⟨hextOk', lkRepCacheBuf_wf_step W (W.step_refl st.s) hcbEq hcbWfL, hnp0, by omega,
                  by omega, by omega, by rw [hncap]; exact hnewLe', hnewLt64, hfit',
                  by rw [List.length_drop, hbsLen']; omega,
                  by dsimp only [ext]; rw [← hbsEq]; sep_ac hm1⟩⟩
      · have htopLt : st.top.toNat < st.cap.toNat := by
          have : st.top.toNat ≠ st.cap.toNat := fun h => hfull (BitVec.eq_of_toNat_eq h); omega
        t_wp_unfold; exact ⟨fun h => absurd h hfull, fun _ =>
          hJ (st.cap, st.stk, st.stkCap, st.tail) mL ⟨hextL, hcbWfL, hstk0L, hcapPosL, hcapLeL,
            htopLt, hcapBytesL, hcapLtL, hfitL, htotLenL, by dsimp only [ext]; sep_ac hmL⟩⟩)
  dsimp only [Blocks.get]
  have hlen0 : (absFramesWords st.frames).length = 5 * st.top.toNat := by
    rw [absFramesWords_length, htopEqL]
  have htopLt58 : st.top.toNat < 2 ^ 58 := by omega
  have ha : ∀ (r : Nat) (hr : r < 5) (ws : List (BitVec 64)), ws.length = 5 * st.top.toNat + r →
      stk' + (st.top * 5 + BitVec.ofNat 64 r) * 8 = stk' + BitVec.ofNat 64 (8 * ws.length) :=
    fun r hr ws hw => by rw [abs_slot_addr stk' st.top r htopLt58 hr, hw]
  let Fp := W.Inv st.s (ext stk' stkCap') ⋆ st.cb.mem ⋆ F
  refine wp_store_bytes64_push (.var st.cur) (tail := tail') (F := Fp) (by omega)
    (by rw [hlen0]; omega) (by dsimp only [Fp]; sep_ac hm2)
    (by change stk' + st.top * 5 * 8 = _; have h := ha 0 (by omega) _ hlen0
        rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h)
    fun m3a hm3a => wp_store_bytes64_push (.var st.off) (F := Fp) (by rw [List.length_drop]; omega)
      (by simp [hlen0, List.length_drop]; omega) hm3a
      (by change stk' + (st.top * 5 + 1) * 8 = _; exact ha 1 (by omega) _
            (by simp [List.length_append, hlen0])) fun m3b hm3b =>
    wp_store_bytes64_push (.imm 0) (F := Fp) (by simp [List.length_drop]; omega)
      (by simp [hlen0, List.length_drop]; omega) hm3b
      (by change stk' + (st.top * 5 + 2) * 8 = _; exact ha 2 (by omega) _
            (by simp [List.length_append, hlen0])) fun m3c hm3c =>
    wp_store_bytes64_push (.imm 0) (F := Fp) (by simp [List.length_drop]; omega)
      (by simp [hlen0, List.length_drop]; omega) hm3c
      (by change stk' + (st.top * 5 + 3) * 8 = _; exact ha 3 (by omega) _
            (by simp [List.length_append, hlen0])) fun m3d hm3d =>
    wp_store_bytes64_push (.imm 0) (F := Fp) (by simp [List.length_drop]; omega)
      (by simp [hlen0, List.length_drop]; omega) hm3d
      (by change stk' + (st.top * 5 + 4) * 8 = _; exact ha 4 (by omega) _
            (by simp [List.length_append, hlen0])) fun m3 hm3 => ?_
  let newFr : AbsFrame := ⟨st.curE, st.cur, st.off, 0, 0#64, 0#64⟩
  have hm3' : (W.Inv st.s (ext stk' stkCap') ⋆
      (bytes stk' (bytes64 (absFramesWords (st.frames ++ [newFr])) ++ tail'.drop 40) ⋆
        st.cb.mem ⋆ F)) m3 := by
    have hwsEq : ((((absFramesWords st.frames ++ [st.cur]) ++ [st.off]) ++ [0#64]) ++ [0#64]) ++
        [0#64] = absFramesWords (st.frames ++ [newFr]) := by
      simp [absFramesWords, List.flatMap_append, AbsFrame.words, List.append_assoc, newFr]
    dsimp only [Arg.val] at hm3; have h0eq : (0 : BitVec 64) = 0#64 := rfl
    simp only [h0eq, List.drop_drop] at hm3; rw [hwsEq] at hm3; dsimp only [Fp] at hm3; sep_ac hm3
  have htop1 := bv64_add1_toNat (x := st.top) (by omega)
  change wp Γ Q X (.group (sig := [[i64]]) _ _) m3
  refine wp_join_state1 (t := i64) (α := BitVec 64) id
    (fun chP m' => m' = m3 ∧ ∃ chE, W.RealE st.s chE chP ∧
      absExpectedChild st.curE st.off.toNat 0 = some (chE, st.off.toNat) ∧
      newFr.savedOk W st.s substExprs ∧
      lkExprFrameWork st.curE 0 + lkExprDfsWork chE < lkExprDfsWork st.curE)
    (fun _J chP m' ⟨hmEq, chE, hchP, hexp, hsav, hworkLt⟩ => by
      subst hmEq; have hchain' := (absChainFrom_snoc W 0 e0 0 st.frames newFr chE st.off.toNat).mpr
        ⟨hoffEq ▸ hchainL, by simpa using hoffLe, hsav, hexp⟩
      exact hJOut _ _ (ih
        { st with
          cap := cap', stk := stk', top := st.top + 1#64, cur := chP, stkCap := stkCap',
          frames := st.frames ++ [newFr], tail := tail'.drop 40,
          curE := chE, curOff := st.off.toNat } m'
        (by simp only [AbsLoopSt.meas, hoom0, hhr0, ↓reduceIte, absFramesWork_snoc, newFr]; omega)
        ⟨hstL, hext1, hcbWf1, hstk01, hcapPos1, hcapLe1, by simp [htopEqL, htop1],
          by dsimp only; omega, hcapBytes1, hcapLt1, hfit1, by simp [List.length_drop]; omega,
          hchain', fun _ => by dsimp only; rw [ite_eq_left hhr0]; exact ⟨rfl, hchP⟩⟩
        (by dsimp only [AbsLoopMem, ext] at hm3' ⊢; sep_ac hm3'))) (fun JCh hJCh => ?_)
  cases hce : st.curE with
  | bvar _ | sort _ | const _ _ | lit _ =>
    simp [hce, LkExpr.structHasFVar, LkExpr.structHasExprMVar] at hhasVar
  | fvar _ => exact absurd (by rw [hce]; rfl) ht1
  | mvar _ => exact absurd (by rw [hce]; rfl) ht2
  | app f a =>
    dsimp only [lkExprTag]; t_wp_unfold
    exact ⟨fun _ => wp_call' hE.hGet (E.expr_app_fn_ok (hce ▸ hcurReal) hm3' fun fp hfp =>
      hJCh fp m3 ⟨rfl, f, hfp, by simp [hce, absExpectedChild], ⟨hcurReal, by simp [newFr, hce]⟩,
        by simp [hce, lkExprFrameWork, lkExprDfsWork]; omega⟩), fun h => absurd rfl h⟩
  | lam _ ty _ _ | forallE _ ty _ _ | letE _ ty _ _ _ =>
    have hgetDom : ∀ Q', (∀ tp, W.RealE st.s ty tp → Q' (tp, ()) m3) →
        lkCtorGetSpec (st.cur, 1#32, ()) m3 Q' X := fun Q' hQ' => by
      first
        | exact E.expr_lam_dom_ok (hce ▸ hcurReal) hm3' hQ'
        | exact E.expr_forall_dom_ok (hce ▸ hcurReal) hm3' hQ'
        | exact E.expr_let_ty_ok (hce ▸ hcurReal) hm3' hQ'
    dsimp only [lkExprTag]; t_wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ =>
      wp_join_group JCh (fun _ _ _ h => h) fun JCh1 hJCh1 => wp_join_state0 (α := Unit)
        (fun _ m' => m' = m3) (fun _ _ m' hmEq => hmEq ▸ wp_call' hE.hGet (hgetDom _ fun tp htp =>
          hJCh1 _ _ (hJCh tp m3 ⟨rfl, ty, htp, by simp [hce, absExpectedChild],
            ⟨hcurReal, by simp [newFr, hce]⟩,
            by simp [hce, lkExprFrameWork, lkExprDfsWork]; omega⟩)))
        fun JBind hJBind => by
          t_wp_unfold; first
            | exact ⟨fun _ => hJBind () m3 rfl, fun h => absurd rfl h⟩
            | exact ⟨fun h => absurd h (by decide),
                fun _ => ⟨fun _ => hJBind () m3 rfl, fun h => absurd rfl h⟩⟩
            | exact ⟨fun h => absurd h (by decide), fun _ => ⟨fun h => absurd h (by decide),
                fun _ => ⟨fun _ => hJBind () m3 rfl, fun h => absurd rfl h⟩⟩⟩⟩
  | mdata _ e' | proj _ _ e' =>
    dsimp only [lkExprTag]; t_wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ =>
      wp_join_group JCh (fun _ _ _ h => h) fun JCh1 hJCh1 => wp_join_state0 (α := Unit)
        (fun _ _ => False) (fun _ _ _ h => h.elim) fun _ _ => by
          t_wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ =>
            ⟨fun h => absurd h (by decide), fun _ => ⟨fun h => absurd h (by decide), fun _ =>
              wp_join_group JCh1 (fun _ _ _ h => h) fun JCh2 hJCh2 => by
                t_wp_unfold; first
                  | exact ⟨fun _ => wp_call' hE.hGet (E.expr_mdata_expr_ok (hce ▸ hcurReal) hm3'
                      fun ep hep => hJCh2 _ _ (hJCh1 _ _ (hJCh ep m3 ⟨rfl, e', hep,
                        by simp [hce, absExpectedChild], ⟨hcurReal, by simp [newFr, hce]⟩,
                        by simp [hce, lkExprFrameWork, lkExprDfsWork]⟩))), fun h => absurd rfl h⟩
                  | exact ⟨fun h => absurd h (by decide), fun _ => wp_call' hE.hGet
                      (E.expr_proj_expr_ok (hce ▸ hcurReal) hm3' fun ep hep => hJCh2 _ _
                        (hJCh1 _ _ (hJCh ep m3 ⟨rfl, e', hep, by simp [hce, absExpectedChild],
                          ⟨hcurReal, by simp [newFr, hce]⟩,
                          by simp [hce, lkExprFrameWork, lkExprDfsWork]⟩)))⟩⟩⟩⟩⟩
private theorem abs_ascent_wp (hE : AbsEnv Γ) (W : LkBaseWorld rt pool σ) (E : LkExprWorldOps W)
    {s0 : σ} {ext0 : AllocMap} {crawCap : Nat} {e0 : LkExpr} {substExprs : List LkExpr}
    {F : Mem 64 → Prop} {st : AbsLoopSt (craw := craw) σ} {init : List AbsFrame} {fr : AbsFrame}
    {mL : Mem 64} {L JLoop : Cont [i64, i64, i64, i64, i64, i32, i64, i32]}
    (hsubNe : substExprs ≠ []) (hInv : AbsLoopInv W s0 ext0 crawCap e0 substExprs st)
    (hoom0 : st.oom = 0#32) (hhr0 : st.hasRes ≠ 0#32) (htop0 : st.top ≠ 0#64)
    (hfrEq : st.frames = init ++ [fr]) (hmL : (AbsLoopMem W ext0 crawCap st ⋆ F) mL)
    (ih : ∀ (st' : AbsLoopSt (craw := craw) σ) ml', st'.meas < st.meas →
      AbsLoopInv W s0 ext0 crawCap e0 substExprs st' →
      (AbsLoopMem W ext0 crawCap st' ⋆ F) ml' → L st'.proj ml')
    (hJLoop : ∀ xs m, L xs m → JLoop xs m) :
    wp Γ Q X (.call (as := [i64]) (bs := [i32]) "lk_obj_tag" (.var fr.origPtr, ()) fun p_23 =>
      .group (sig := [[i64, i64, i64, i32, i64, i32]]) (fun _ => .cons (fun p =>
        .jump JLoop (.var st.cap, .var st.stk, .var p.1, .var p.2.1, .var p.2.2.1,
          .var p.2.2.2.1, .var p.2.2.2.2.1, .var p.2.2.2.2.2.1, ())) .nil) fun Js =>
        eCmp .eq i32 (.var p_23.1) (.imm 5) fun p_24 => .jnz (.var p_24.1)
          (eAscFwd Js.1 fun JApp => eCmp .eq i64 (.var (BitVec.ofNat 64 fr.st)) (.imm 0) fun p =>
            .jnz (.var p.1) (eStore2 st.stk ((st.top - 1) * 5) 1 3 st.res (eGet fr.origPtr 1
              fun p => .jump JApp.1 (.var st.top, .var p.1, .var fr.foff, .imm 0, .imm 0,
                .var st.oom, ())))
            (eLoadSlot st.stk ((st.top - 1) * 5) 3 fun nfn => eBin (.sub i64) (.var st.top) (.imm 1)
              fun pt1 => eWasShared fr.origPtr fun pws =>
              .call (as := [i64, i64, i64, i64]) (bs := [i64]) "lk_expr_update_app"
                (.var rt, .var fr.origPtr, .var nfn, .var st.res, ()) fun pout =>
              eAfterUpd rt craw fr.origPtr fr.foff pout.1 st.res pws.1 st.oom fun p => .jump JApp.1
                (.var pt1.1, .var st.cur, .var st.off, .var st.hasRes, .var p.1, .var p.2.1, ())))
          (eAscFwd Js.1 fun Js1 => .group (sig := [[]]) (fun _ => .cons (fun _ =>
            eAscFwd Js1.1 fun JB => eCmp .eq i64 (.var (BitVec.ofNat 64 fr.st)) (.imm 0) fun p =>
              .jnz (.var p.1) (eStore2 st.stk ((st.top - 1) * 5) 1 3 st.res (eGet fr.origPtr 2
                fun p => eBin (.add i64) (.var fr.foff) (.imm 1) fun poff => .jump JB.1
                  (.var st.top, .var p.1, .var poff.1, .imm 0, .imm 0, .var st.oom, ())))
              (eLoadSlot st.stk ((st.top - 1) * 5) 3 fun nty => eBin (.sub i64) (.var st.top)
                (.imm 1) fun pt1 => eWasShared fr.origPtr fun pws => .group (sig := [[i64]])
                  (fun _ => .cons (fun pout => eAfterUpd rt craw fr.origPtr fr.foff pout.1 st.res
                    pws.1 st.oom fun p => .jump JB.1 (.var pt1.1, .var st.cur, .var st.off,
                      .var st.hasRes, .var p.1, .var p.2.1, ())) .nil) fun JOut =>
                  eCmp .eq i32 (.var p_23.1) (.imm 6) fun p => .jnz (.var p.1)
                    (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "lk_expr_update_lam"
                      (.var rt, .var fr.origPtr, .var nty, .var st.res, ()) fun p =>
                      .jump JOut.1 (.var p.1, ()))
                    (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "lk_expr_update_forall"
                      (.var rt, .var fr.origPtr, .var nty, .var st.res, ()) fun p =>
                      .jump JOut.1 (.var p.1, ())))) .nil) fun JBind =>
            eCmp .eq i32 (.var p_23.1) (.imm 6) fun p => .jnz (.var p.1) (.jump JBind.1 ())
              (eCmp .eq i32 (.var p_23.1) (.imm 7) fun p => .jnz (.var p.1) (.jump JBind.1 ())
                (eAscFwd Js1.1 fun Js2 => eCmp .eq i32 (.var p_23.1) (.imm 8) fun p =>
                  .jnz (.var p.1) (eAscFwd Js2.1 fun JL1 =>
                    eCmp .eq i64 (.var (BitVec.ofNat 64 fr.st)) (.imm 0) fun p => .jnz (.var p.1)
                      (eStore2 st.stk ((st.top - 1) * 5) 1 3 st.res (eGet fr.origPtr 2 fun p =>
                        .jump JL1.1 (.var st.top, .var p.1, .var fr.foff, .imm 0, .imm 0,
                          .var st.oom, ())))
                      (eAscFwd JL1.1 fun JL2 =>
                        eCmp .eq i64 (.var (BitVec.ofNat 64 fr.st)) (.imm 1) fun p =>
                        .jnz (.var p.1) (eStore2 st.stk ((st.top - 1) * 5) 2 4 st.res
                          (eGet fr.origPtr 3 fun p => eBin (.add i64) (.var fr.foff) (.imm 1)
                            fun poff => .jump JL2.1 (.var st.top, .var p.1, .var poff.1, .imm 0,
                              .imm 0, .var st.oom, ())))
                        (eLoadSlot st.stk ((st.top - 1) * 5) 3 fun nty =>
                        eLoadSlot st.stk ((st.top - 1) * 5) 4 fun nval =>
                        eBin (.sub i64) (.var st.top) (.imm 1) fun pt1 => eWasShared fr.origPtr
                        fun pws => .call (as := [i64, i64, i64, i64, i64]) (bs := [i64])
                          "lk_expr_update_let" (.var rt, .var fr.origPtr, .var nty, .var nval,
                            .var st.res, ()) fun pout =>
                        eAfterUpd rt craw fr.origPtr fr.foff pout.1 st.res pws.1 st.oom fun p =>
                          .jump JL2.1 (.var pt1.1, .var st.cur, .var st.off, .var st.hasRes,
                            .var p.1, .var p.2.1, ()))))
                  (eBin (.sub i64) (.var st.top) (.imm 1) fun pt1 => eWasShared fr.origPtr
                    fun pws => .group (sig := [[i64]]) (fun _ => .cons (fun pout =>
                      eAfterUpd rt craw fr.origPtr fr.foff pout.1 st.res pws.1 st.oom fun p =>
                        .jump Js2.1 (.var pt1.1, .var st.cur, .var st.off, .var st.hasRes,
                          .var p.1, .var p.2.1, ())) .nil) fun JOut =>
                    eCmp .eq i32 (.var p_23.1) (.imm 10) fun p => .jnz (.var p.1)
                      (.call (as := [i64, i64, i64]) (bs := [i64]) "lk_expr_update_mdata"
                        (.var rt, .var fr.origPtr, .var st.res, ()) fun p =>
                        .jump JOut.1 (.var p.1, ()))
                      (.call (as := [i64, i64, i64]) (bs := [i64]) "lk_expr_update_proj"
                        (.var rt, .var fr.origPtr, .var st.res, ()) fun p =>
                        .jump JOut.1 (.var p.1, ()))))))) mL := by
  obtain ⟨_, _, hAppEq, hLamEq, hForallEq, hLetEq, hMDataEq, hProjEq⟩ :=
    lkExpr_abstractPure_eq substExprs hsubNe
  rcases hInv with ⟨hstL, hextL, hcbWfL, hstk0L, hcapPosL, hcapLeL, htopEqL, htopLeL,
    hcapBytesL, hcapLtL, hfitL, htotLenL, hchainL, hresOkL⟩
  have hcurOkL := hresOkL hoom0; rw [ite_eq_right hhr0] at hcurOkL
  let ext (c : LkRepCacheBuf craw) := absExt ext0 craw crawCap st.stk st.stkCap c
  let fBs (fr' : AbsFrame) := bytes st.stk (bytes64 (absFramesWords (init ++ [fr'])) ++ st.tail)
  let Fst := fBs fr ⋆ F; dsimp only [AbsLoopMem] at hmL
  obtain ⟨htopSub, hinitLen, htopSubLt, hfitWs, hldSlot⟩ := abs_top_frame_loads hfrEq htopEqL
    htopLeL hcapLeL hcapLtL htotLenL htop0 (F := W.Inv st.s (ext st.cb) ⋆ st.cb.mem ⋆ F)
    (by dsimp only [ext]; sep_ac hmL)
  obtain ⟨hchainInit, hfoffLe, hfrSav, hexpCh⟩ :=
    (absChainFrom_snoc W 0 e0 0 init fr st.curE st.curOff).mp (hfrEq ▸ hchainL)
  have hfoff32 : fr.foff.toNat < 2 ^ 32 := by omega
  have hmL_snoc : (W.Inv st.s (ext st.cb) ⋆ fBs fr ⋆ st.cb.mem ⋆ F) mL := by
    dsimp only [fBs, ext]; rw [← hfrEq]; sep_ac hmL
  have hld3 := hldSlot 3 (by omega); have hld4 := hldSlot 4 (by omega)
  refine wp_call' hE.hTag (E.expr_tag_ok hfrSav.1 (F := st.cb.mem ⋆ Fst)
    (by dsimp only [Fst]; sep_ac hmL_snoc) ?_)
  refine wp_join_group (fun p m' => JLoop (st.cap, st.stk, p.1, p.2.1, p.2.2.1, p.2.2.2.1,
    p.2.2.2.2.1, p.2.2.2.2.2.1, ()) m') (fun _ _ _ h => h) fun JAsc hJAsc => ?_
  have hPop : ∀ nres noom s' (cb' : LkRepCacheBuf craw) m', W.Step st.s s' →
      AbsExtOk ext0 craw st.stk cb' →
      cb'.Wf (ext cb') (W.RealE s') (fun off x => x.abstractPure off substExprs) →
      (W.Inv s' (ext cb') ⋆ cb'.mem ⋆ Fst) m' → (noom = 1#32 ∨ (noom = st.oom ∧
        W.RealE s' (fr.origExpr.abstractPure fr.foff.toNat substExprs) nres)) →
      0 < lkExprFrameWork fr.origExpr fr.st →
      JAsc (st.top - 1#64, st.cur, st.off, st.hasRes, nres, noom, ()) m' := by
    intro nres noom s' cb' m' hst' hext' hcbWf' hm' hres' hfwPos
    have hpopBytes : bytes64 (absFramesWords (init ++ [fr])) ++ st.tail =
        bytes64 (absFramesWords init) ++ (bytes64 fr.words ++ st.tail) := by
      simp [absFramesWords, List.flatMap_append, bytes64_append, List.append_assoc]
    dsimp only [Fst, fBs, ext] at hm'; rw [hpopBytes] at hm'
    have htailPop : 40 * init.length + (bytes64 fr.words ++ st.tail).length = st.stkCap := by
      rw [List.length_append, bytes64_length]
      simp only [AbsFrame.words, List.length_cons, List.length_nil]
      rw [hfrEq, List.length_append, List.length_singleton] at htotLenL; omega
    exact hJAsc _ _ (hJLoop _ _ (ih { st with
        top := st.top - 1#64, res := nres, oom := noom, s := s', cb := cb',
        frames := init, tail := bytes64 fr.words ++ st.tail,
        curE := fr.origExpr, curOff := fr.foff.toNat } m'
      (by rcases hres' with rfl | ⟨rfl, _⟩
          · simp only [AbsLoopSt.meas, hoom0, ↓reduceIte,
              show (1#32 : BitVec 32) = 0#32 ↔ False by decide]; omega
          · simp only [AbsLoopSt.meas, hoom0, ite_eq_right hhr0, hfrEq,
              absFramesWork_snoc, ↓reduceIte]; omega)
      ⟨W.step_trans hstL hst', hext', hcbWf', hstk0L, hcapPosL, hcapLeL, hinitLen,
        by dsimp only; omega, hcapBytesL, hcapLtL, hfitL, htailPop,
        absChainFrom_mono hst' hchainInit, fun ho0 => by
        rcases hres' with rfl | ⟨_, hre⟩; · dsimp only at ho0; exact absurd ho0 (by decide)
        dsimp only; rw [ite_eq_right hhr0]; exact hre⟩
      (by dsimp only [AbsLoopMem]; sep_ac hm')))
  have hAdv : ∀ (fr' : AbsFrame) chE chP nextOff m', fr'.origExpr = fr.origExpr →
      fr'.foff = fr.foff → fr'.savedOk W st.s substExprs →
      absExpectedChild fr'.origExpr fr'.foff.toNat fr'.st = some (chE, nextOff.toNat) →
      W.RealE st.s chE chP →
      lkExprFrameWork fr'.origExpr fr'.st + lkExprDfsWork chE < lkExprFrameWork fr.origExpr fr.st →
      (fBs fr' ⋆ (W.Inv st.s (ext st.cb) ⋆ st.cb.mem ⋆ F)) m' →
      JAsc (st.top, chP, nextOff, 0#32, 0#64, st.oom, ()) m' := by
    intro fr' chE chP nextOff m' hfe hfo hsav' hexp' hchP hdecW hm'
    have hchain' := (absChainFrom_snoc W 0 e0 0 init fr' chE nextOff.toNat).mpr
      ⟨hfe.symm ▸ hfo.symm ▸ hchainInit, by rw [hfo]; exact hfoffLe, hsav', hexp'⟩
    exact hJAsc _ _ (hJLoop _ _ (ih { st with
        cur := chP, off := nextOff, hasRes := 0#32, res := 0#64,
        frames := init ++ [fr'], curE := chE, curOff := nextOff.toNat } m'
      (by simp only [AbsLoopSt.meas, hoom0, ite_eq_right hhr0, ↓reduceIte,
            hfrEq, absFramesWork_snoc]; omega)
      ⟨hstL, hextL, hcbWfL, hstk0L, hcapPosL, hcapLeL, by simp [hfrEq] at htopEqL ⊢; exact htopEqL,
        htopLeL, hcapBytesL, hcapLtL, hfitL, by simp [hfrEq] at htotLenL ⊢; exact htotLenL,
        hchain', fun _ => by dsimp only; rw [ite_eq_left rfl]; exact ⟨rfl, hchP⟩⟩
      (by dsimp only [AbsLoopMem, fBs, ext] at hm' ⊢; sep_ac hm')))
  have hSt2 : ∀ (st2 : Bool) {k : Expr Val Cont [i64]},
      (∀ m2, (fBs (if st2 then { fr with st := 2, w4 := st.res } else
        { fr with st := 1, w3 := st.res }) ⋆ (W.Inv st.s (ext st.cb) ⋆ st.cb.mem ⋆ F)) m2 →
        wp Γ Q X k m2) →
      wp Γ Q X (eStore2 st.stk ((st.top - 1) * 5) (if st2 then 2 else 1) (if st2 then 4 else 3)
        st.res k) mL := fun st2 _ hk =>
    abs_store2_wp st2 hinitLen htopSubLt hfitWs (F := W.Inv st.s (ext st.cb) ⋆ st.cb.mem ⋆ F)
      (by dsimp only [fBs, ext] at hmL_snoc ⊢; sep_ac hmL_snoc) hk
  have hUpdPair : ∀ {JTgt : Cont [i64, i64, i64, i32, i64, i32]}
      {eDis : Tup Cont [[i64]] → Expr Val Cont [i64]}, (∀ p m', JAsc p m' → JTgt p m') →
      0 < lkExprFrameWork fr.origExpr fr.st → (∀ JOut : Cont [i64], (∀ out s1 m1, W.Step st.s s1 →
        (W.Inv s1 (ext st.cb) ⋆ st.cb.mem ⋆ Fst) m1 → (out = 0#64 ∨ (out ≠ 0#64 ∧
          W.RealE s1 (fr.origExpr.abstractPure fr.foff.toNat substExprs) out)) →
        JOut (out, ()) m1) → wp Γ Q X (eDis (JOut, ())) mL) →
      wp Γ Q X (eWasShared fr.origPtr fun pws => .group (sig := [[i64]]) (fun _ => .cons
        (fun pout => eAfterUpd rt craw fr.origPtr fr.foff pout.1 st.res pws.1 st.oom fun p =>
          .jump JTgt (.var (st.top - 1), .var st.cur, .var st.off, .var st.hasRes,
            .var p.1, .var p.2.1, ())) .nil) eDis) mL := fun hJT hfwPos hDis =>
    abs_was_shared_wp hE W E (F := st.cb.mem ⋆ Fst) hfrSav.1 (by dsimp only [Fst]; sep_ac hmL_snoc)
      fun _ _ => wp_join_state (ts := [i64]) (α := BitVec 64 × σ) (fun p => (p.1, ()))
        (fun p m1 => W.Step st.s p.2 ∧ (W.Inv p.2 (ext st.cb) ⋆ st.cb.mem ⋆ Fst) m1 ∧ (p.1 = 0#64 ∨
          (p.1 ≠ 0#64 ∧ W.RealE p.2 (fr.origExpr.abstractPure fr.foff.toNat substExprs) p.1)))
        (fun _J ⟨out, s1⟩ m1 ⟨hst1, hm1, hout⟩ => abs_after_update_wp hE W E (F := Fst) hextL
          (lkRepCacheBuf_wf_step W hst1 (fun _ => rfl) hcbWfL) hfoff32 (W.realE_mono hst1 hfrSav.1)
          hout hm1 fun nres noom s2 cb2 m2 hst2 hext2 hcbWf2 hm2 hres2 => hJT _ _
            (hPop nres noom s2 cb2 m2 (W.step_trans hst1 hst2) hext2 hcbWf2 hm2 hres2 hfwPos))
        (fun JOut hJOut => hDis JOut fun out s1 m1 hst1 hm1 hout =>
          hJOut (out, s1) m1 ⟨hst1, hm1, hout⟩)
  have hChReal : ∀ {e' : LkExpr} {o' : Nat},
      absExpectedChild fr.origExpr fr.foff.toNat fr.st = some (e', o') →
      W.RealE st.s (e'.abstractPure o' substExprs) st.res := fun h => by
    obtain ⟨hce, hco⟩ := Prod.mk.inj (Option.some.inj (h.symm.trans hexpCh)); rwa [hce, hco]
  by_cases htag5 : lkExprTag fr.origExpr = 5#32
  · cases hfrE : fr.origExpr <;> simp only [hfrE, lkExprTag] at htag5
    all_goals try (exact absurd htag5 (by decide))
    rename_i f a; dsimp only [lkExprTag]; t_wp_unfold
    refine ⟨fun _ => wp_join_group JAsc (fun _ _ _ h => h) fun JApp hJApp => ?_,
      fun h => absurd rfl h⟩
    rcases hfrSt : fr.st with _ | _ | _
    · have hcur := hChReal (by rw [hfrE, hfrSt]; rfl)
      t_wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
      refine hSt2 false fun m2 hm2 => ?_
      exact wp_call' hE.hGet (E.expr_app_arg_ok (hfrE ▸ hfrSav.1)
        (F := fBs { fr with st := 1, w3 := st.res } ⋆ st.cb.mem ⋆ F)
        (by dsimp only [fBs, ext] at hm2 ⊢; sep_ac hm2) fun ap hap =>
        hJApp _ _ (hAdv { fr with st := 1, w3 := st.res } a ap fr.foff m2 rfl rfl
          ⟨hfrSav.1, by simp [hfrE, hcur]⟩ (by simp [hfrE, absExpectedChild]) hap
          (by simp [hfrE, hfrSt, lkExprFrameWork]) hm2))
    · have hcur := hChReal (by rw [hfrE, hfrSt]; rfl)
      have hw3 : W.RealE st.s (f.abstractPure fr.foff.toNat substExprs) fr.w3 := by
        simpa [hfrE, hfrSt] using hfrSav.2
      t_wp_unfold; exact ⟨fun h => absurd h (by decide), fun _ => ⟨_, hld3,
        abs_was_shared_wp hE W E (F := st.cb.mem ⋆ Fst) hfrSav.1
          (by dsimp only [Fst]; sep_ac hmL_snoc) fun _ _ => wp_call' hE.hUpdApp
            (E.upd_app_ok (hfrE ▸ hfrSav.1) hw3 hcur (F := st.cb.mem ⋆ Fst)
              (by dsimp only [Fst]; sep_ac hmL_snoc) fun out s1 m1 hst1 hm1 hout =>
              abs_after_update_wp hE W E (F := Fst) hextL
                (lkRepCacheBuf_wf_step W hst1 (fun _ => rfl) hcbWfL) hfoff32
                (W.realE_mono hst1 hfrSav.1) (by rw [hfrE, hAppEq]; exact hout) (by sep_ac hm1)
                fun nres noom s2 cb2 m2 hst2 hext2 hcbWf2 hm2 hres2 => hJApp _ _ (hPop nres noom s2
                  cb2 m2 (W.step_trans hst1 hst2) hext2 hcbWf2 hm2 hres2
                  (by simp [hfrE, hfrSt, lkExprFrameWork])))⟩⟩
    · have hbad := hfrSav.2; simp [hfrE, hfrSt] at hbad
  · t_wp_unfold; refine ⟨fun h => absurd h htag5, fun _ => wp_join_group JAsc (fun _ _ _ h => h)
      fun JAsc1 hJAsc1 => ?_⟩
    refine wp_join_state0 (α := Unit) (fun _ m' => m' = mL ∧ ((∃ nm ty b bi,
        fr.origExpr = .lam nm ty b bi) ∨ (∃ nm ty b bi, fr.origExpr = .forallE nm ty b bi)))
      (fun _ _ m' ⟨hmEq, hbind⟩ => by
        subst hmEq; refine wp_join_group JAsc1 (fun _ _ _ h => h) fun JB hJB => ?_
        rcases hfrSt : fr.st with _ | _ | _
        · have hfoff1 := bv64_add1_toNat (x := fr.foff) (by omega)
          t_wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
          refine hSt2 false fun m2 hm2 => ?_
          rcases hbind with ⟨nm, ty, b, bi, hfe⟩ | ⟨nm, ty, b, bi, hfe⟩ <;>
            (have hcur := hChReal (by rw [hfe, hfrSt]; rfl)
             first
              | refine wp_call' hE.hGet (E.expr_lam_body_ok (hfe ▸ hfrSav.1)
                  (F := fBs { fr with st := 1, w3 := st.res } ⋆ st.cb.mem ⋆ F)
                  (by dsimp only [fBs, ext] at hm2 ⊢; sep_ac hm2) fun bp hbp => ?_)
              | refine wp_call' hE.hGet (E.expr_forall_body_ok (hfe ▸ hfrSav.1)
                  (F := fBs { fr with st := 1, w3 := st.res } ⋆ st.cb.mem ⋆ F)
                  (by dsimp only [fBs, ext] at hm2 ⊢; sep_ac hm2) fun bp hbp => ?_);
             exact hJB _ _ (hJAsc1 _ _ (hAdv { fr with st := 1, w3 := st.res } b bp
               (fr.foff + 1#64) m2 rfl rfl ⟨hfrSav.1, by simp [hfe, hcur]⟩
               (by rw [hfoff1]; simp [hfe, absExpectedChild]) hbp
               (by simp [hfe, hfrSt, lkExprFrameWork]) hm2)))
        · t_wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ⟨_, hld3, ?_⟩⟩
          refine hUpdPair (fun p m' h => hJB _ _ (hJAsc1 _ _ h))
            (by rcases hbind with ⟨_, _, _, _, hfe⟩ | ⟨_, _, _, _, hfe⟩ <;>
                  simp [hfe, hfrSt, lkExprFrameWork]) fun JOut hJOut => ?_
          rcases hbind with ⟨nm, ty, b, bi, hfe⟩ | ⟨nm, ty, b, bi, hfe⟩
          · have hcur := hChReal (by rw [hfe, hfrSt]; rfl)
            have hw3 : W.RealE st.s (ty.abstractPure fr.foff.toNat substExprs) fr.w3 := by
              simpa [hfe, hfrSt] using hfrSav.2
            rw [show lkExprTag fr.origExpr = 6#32 by rw [hfe]; rfl]; t_wp_unfold
            exact ⟨fun _ => wp_call' hE.hUpdLam (E.upd_lam_ok (hfe ▸ hfrSav.1) hw3 hcur
              (F := st.cb.mem ⋆ Fst) (by dsimp only [Fst]; sep_ac hmL_snoc)
              fun out s1 m1 hst1 hm1 hout => hJOut out s1 m1 hst1
                (by dsimp only [ext] at hm1 ⊢; sep_ac hm1) (by rw [hfe, hLamEq]; exact hout)),
              fun h => absurd rfl h⟩
          · have hcur := hChReal (by rw [hfe, hfrSt]; rfl)
            have hw3 : W.RealE st.s (ty.abstractPure fr.foff.toNat substExprs) fr.w3 := by
              simpa [hfe, hfrSt] using hfrSav.2
            rw [show lkExprTag fr.origExpr = 7#32 by rw [hfe]; rfl]; t_wp_unfold
            exact ⟨fun h => absurd h (by decide), fun _ => wp_call' hE.hUpdForall
              (E.upd_forall_ok (hfe ▸ hfrSav.1) hw3 hcur (F := st.cb.mem ⋆ Fst)
                (by dsimp only [Fst]; sep_ac hmL_snoc) fun out s1 m1 hst1 hm1 hout =>
                hJOut out s1 m1 hst1 (by dsimp only [ext] at hm1 ⊢; sep_ac hm1)
                  (by rw [hfe, hForallEq]; exact hout))⟩
        · have hbad := hfrSav.2
          rcases hbind with ⟨_, _, _, _, hfe⟩ | ⟨_, _, _, _, hfe⟩ <;> simp [hfe, hfrSt] at hbad)
      (fun JBind hJBind => ?_)
    by_cases htag6 : lkExprTag fr.origExpr = 6#32
    · cases hfrE : fr.origExpr <;> simp only [hfrE, lkExprTag] at htag6
      all_goals try (exact absurd htag6 (by decide))
      dsimp only [lkExprTag]; t_wp_unfold
      exact ⟨fun _ => hJBind () mL ⟨rfl, Or.inl ⟨_, _, _, _, hfrE⟩⟩, fun h => absurd rfl h⟩
    · by_cases htag7 : lkExprTag fr.origExpr = 7#32
      · cases hfrE : fr.origExpr <;> simp only [hfrE, lkExprTag] at htag7
        all_goals try (exact absurd htag7 (by decide))
        dsimp only [lkExprTag]; t_wp_unfold; exact ⟨fun h => absurd h (by decide),
          fun _ => ⟨fun _ => hJBind () mL ⟨rfl, Or.inr ⟨_, _, _, _, hfrE⟩⟩, fun h => absurd rfl h⟩⟩
      · t_wp_unfold; refine ⟨fun h => absurd h htag6, fun _ => ⟨fun h => absurd h htag7,
          fun _ => wp_join_group JAsc1 (fun _ _ _ h => h) fun Js2 hJs2 => ?_⟩⟩
        by_cases htag8 : lkExprTag fr.origExpr = 8#32
        · cases hfrE : fr.origExpr <;> simp only [hfrE, lkExprTag] at htag8
          all_goals try (exact absurd htag8 (by decide))
          rename_i nm ty val b nd; dsimp only [lkExprTag]; t_wp_unfold
          refine ⟨fun _ => wp_join_group Js2 (fun _ _ _ h => h) fun JL1 hJL1 => ?_,
            fun h => absurd rfl h⟩
          rcases hfrSt : fr.st with _ | _ | _ | _
          · have hcur := hChReal (by rw [hfrE, hfrSt]; rfl)
            t_wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
            refine hSt2 false fun m2 hm2 => ?_
            exact wp_call' hE.hGet (E.expr_let_val_ok (hfrE ▸ hfrSav.1)
              (F := fBs { fr with st := 1, w3 := st.res } ⋆ st.cb.mem ⋆ F)
              (by dsimp only [fBs, ext] at hm2 ⊢; sep_ac hm2) fun vp hvp =>
              hJL1 _ _ (hJs2 _ _ (hJAsc1 _ _ (hAdv { fr with st := 1, w3 := st.res } val vp fr.foff
                m2 rfl rfl ⟨hfrSav.1, by simp [hfrE, hcur]⟩ (by simp [hfrE, absExpectedChild])
                hvp (by simp [hfrE, hfrSt, lkExprFrameWork]; omega) hm2))))
          · have hcur := hChReal (by rw [hfrE, hfrSt]; rfl)
            have hw3 : W.RealE st.s (ty.abstractPure fr.foff.toNat substExprs) fr.w3 := by
              simpa [hfrE, hfrSt] using hfrSav.2
            t_wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ =>
              wp_join_group JL1 (fun _ _ _ h => h) fun JL2 hJL2 => ?_⟩
            have hfoff1 := bv64_add1_toNat (x := fr.foff) (by omega)
            t_wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
            refine hSt2 true fun m2 hm2 => ?_
            exact wp_call' hE.hGet (E.expr_let_body_ok (hfrE ▸ hfrSav.1)
              (F := fBs { fr with st := 2, w4 := st.res } ⋆ st.cb.mem ⋆ F)
              (by dsimp only [fBs, ext] at hm2 ⊢; sep_ac hm2) fun bp hbp =>
              hJL2 _ _ (hJL1 _ _ (hJs2 _ _ (hJAsc1 _ _ (hAdv { fr with st := 2, w4 := st.res } b bp
                (fr.foff + 1#64) m2 rfl rfl ⟨hfrSav.1, by simp [hfrE, hw3, hcur]⟩
                (by rw [hfoff1]; simp [hfrE, absExpectedChild]) hbp
                (by simp [hfrE, hfrSt, lkExprFrameWork]) hm2)))))
          · have hcur := hChReal (by rw [hfrE, hfrSt]; rfl)
            have hw34 : W.RealE st.s (ty.abstractPure fr.foff.toNat substExprs) fr.w3 ∧
                W.RealE st.s (val.abstractPure fr.foff.toNat substExprs) fr.w4 := by
              simpa [hfrE, hfrSt] using hfrSav.2
            t_wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ =>
              wp_join_group JL1 (fun _ _ _ h => h) fun JL2 hJL2 => ?_⟩
            t_wp_unfold; exact ⟨fun h => absurd h (by decide), fun _ => ⟨_, hld3, _, hld4,
              abs_was_shared_wp hE W E (F := st.cb.mem ⋆ Fst) hfrSav.1
                (by dsimp only [Fst]; sep_ac hmL_snoc) fun _ _ => wp_call' hE.hUpdLet
                  (E.upd_let_ok (hfrE ▸ hfrSav.1) hw34.1 hw34.2 hcur (F := st.cb.mem ⋆ Fst)
                    (by dsimp only [Fst]; sep_ac hmL_snoc) fun out s1 m1 hst1 hm1 hout =>
                    abs_after_update_wp hE W E (F := Fst) hextL
                      (lkRepCacheBuf_wf_step W hst1 (fun _ => rfl) hcbWfL) hfoff32
                      (W.realE_mono hst1 hfrSav.1) (by rw [hfrE, hLetEq]; exact hout)
                      (by sep_ac hm1) fun nres noom s2 cb2 m2 hst2 hext2 hcbWf2 hm2 hres2 =>
                        hJL2 _ _ (hJL1 _ _ (hJs2 _ _ (hJAsc1 _ _ (hPop nres noom s2 cb2 m2
                          (W.step_trans hst1 hst2) hext2 hcbWf2 hm2 hres2
                          (by simp [hfrE, hfrSt, lkExprFrameWork]))))))⟩⟩
          · have hbad := hfrSav.2; simp [hfrE, hfrSt] at hbad
        · have hunary : (∃ md e', fr.origExpr = .mdata md e') ∨
              (∃ sn idx e', fr.origExpr = .proj sn idx e') := by
            cases hfrE : fr.origExpr
            all_goals first
              | exact Or.inl ⟨_, _, rfl⟩ | exact Or.inr ⟨_, _, _, rfl⟩
              | exact absurd (by rw [hfrE]; rfl) htag5 | exact absurd (by rw [hfrE]; rfl) htag6
              | exact absurd (by rw [hfrE]; rfl) htag7 | exact absurd (by rw [hfrE]; rfl) htag8
              | (have hbad := hfrSav.2; simp [hfrE] at hbad)
          t_wp_unfold; refine ⟨fun h => absurd h htag8, fun _ => ?_⟩
          rcases hfrSt : fr.st with _ | _
          · change wp Γ Q X (eWasShared fr.origPtr _) mL
            refine hUpdPair (fun p m' h => hJs2 _ _ (hJAsc1 _ _ h))
              (by rcases hunary with ⟨_, _, hfe⟩ | ⟨_, _, _, hfe⟩ <;>
                    simp [hfe, hfrSt, lkExprFrameWork]) fun JOut hJOut => ?_
            rcases hunary with ⟨md, e', hfe⟩ | ⟨sn, idx, e', hfe⟩
            · have hcur := hChReal (by rw [hfe, hfrSt]; rfl)
              rw [show lkExprTag fr.origExpr = 10#32 by rw [hfe]; rfl]; t_wp_unfold
              exact ⟨fun _ => wp_call' hE.hUpdMData (E.upd_mdata_ok (hfe ▸ hfrSav.1) hcur
                (F := st.cb.mem ⋆ Fst) (by dsimp only [Fst]; sep_ac hmL_snoc)
                fun out s1 m1 hst1 hm1 hout => hJOut out s1 m1 hst1
                  (by dsimp only [ext] at hm1 ⊢; sep_ac hm1) (by rw [hfe, hMDataEq]; exact hout)),
                fun h => absurd rfl h⟩
            · have hcur := hChReal (by rw [hfe, hfrSt]; rfl)
              rw [show lkExprTag fr.origExpr = 11#32 by rw [hfe]; rfl]; t_wp_unfold
              exact ⟨fun h => absurd h (by decide), fun _ => wp_call' hE.hUpdProj
                (E.upd_proj_ok (hfe ▸ hfrSav.1) hcur (F := st.cb.mem ⋆ Fst)
                  (by dsimp only [Fst]; sep_ac hmL_snoc) fun out s1 m1 hst1 hm1 hout =>
                  hJOut out s1 m1 hst1 (by dsimp only [ext] at hm1 ⊢; sep_ac hm1)
                    (by rw [hfe, hProjEq]; exact hout))⟩
          · have hbad := hfrSav.2
            rcases hunary with ⟨_, _, hfe⟩ | ⟨_, _, _, hfe⟩ <;> simp [hfe, hfrSt] at hbad
end SecHelpers
/-! ## 4. Main WP Proof: `lk_expr_abstract_wp` -/
public section
theorem lk_expr_abstract_wp (Γ : Env) (hMalloc : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec) (hBox : Γ.Has "lk_box" lkBoxSpec)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec) (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hDec : Γ.Has "lk_dec" lkDecCoreSpec) (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hNameEq : Γ.Has "lk_name_eq" lkNameEqSpec)
    (hHasFVar : Γ.Has "lk_expr_has_fvar" lkExprHasFVarSpec)
    (hHasEMVar : Γ.Has "lk_expr_has_expr_mvar" lkExprHasExprMVarSpec)
    (hMkBVar : Γ.Has "lk_expr_mk_bvar" lkExprMkBVarSpec)
    (hUnshared : Γ.Has "lk_is_likely_unshared" lkIsLikelyUnsharedSpec)
    (hRepInit : Γ.Has "lk_rep_cache_init" lkRepCacheInitSpec)
    (hRepLookup : Γ.Has "lk_rep_cache_lookup" lkRepCacheLookupSpec)
    (hRepInsert : Γ.Has "lk_rep_cache_insert" lkRepCacheInsertSpec)
    (hRepDestroy : Γ.Has "lk_rep_cache_destroy" lkRepCacheDestroySpec)
    (hUpdApp : Γ.Has "lk_expr_update_app" lkExprUpdateAppSpec)
    (hUpdLam : Γ.Has "lk_expr_update_lam" (lkExprUpdateBinderSpec 6 29#32))
    (hUpdForall : Γ.Has "lk_expr_update_forall" (lkExprUpdateBinderSpec 7 31#32))
    (hUpdLet : Γ.Has "lk_expr_update_let" lkExprUpdateLetSpec)
    (hUpdMData : Γ.Has "lk_expr_update_mdata" lkExprUpdateMDataSpec)
    (hUpdProj : Γ.Has "lk_expr_update_proj" lkExprUpdateProjSpec) :
    ∀ xs m Q X, lkExprAbstractSpec xs m Q X → Func.wp Γ lk_expr_abstract.body xs m Q X := by
  dsimp [lk_expr_abstract]
  rintro ⟨rt, pool, e, n, subst, ⟨⟩⟩ m0 Q X
    ⟨σ, W, E, s0, ext0, e0, substExprs, substPtrs, F, he0, hsubR, hnLen, hm0, hQ0⟩
  let hE : AbsEnv Γ := ⟨hRealloc, hBox, hTag, hInc, hGet, hNameEq, hMkBVar, hUnshared, hRepInsert,
    hUpdApp, hUpdLam, hUpdForall, hUpdLet, hUpdMData, hUpdProj⟩
  unfold Func.wp lk_expr_abstract_body
  refine wp_join_state0 (α := Unit) (fun _ m1 => m1 = m0 ∧ e0.abstractPure 0 substExprs = e0)
    (fun _J _ m1 ⟨hmEq, heq⟩ => hmEq ▸ wp_call' hInc (W.inc_ok (W.valid_of_realE he0)
      (F := array64 subst substPtrs ⋆ F) (by sep_ac hm0) fun s1 m1 hst hm1 => by
      have hre : W.RealE s1 (e0.abstractPure 0 substExprs) e := heq.symm ▸ W.realE_mono hst he0
      by_cases hr0 : e = 0#64
      · exact hQ0 e s1 m1 hst (by sep_ac hm1) (Or.inl hr0)
      · exact hQ0 e s1 m1 hst (by sep_ac hm1) (Or.inr ⟨hr0, hre⟩))) (fun JSc hJSc => ?_)
  by_cases hn0 : n = 0#64
  · have hnil : substExprs = [] := List.eq_nil_of_length_eq_zero (by rw [hnLen, hn0]; rfl)
    t_wp_unfold; exact ⟨fun _ => hJSc () m0 ⟨rfl, abstractPure_shortCircuit e0 0 _ (Or.inr hnil)⟩,
      fun h => absurd hn0 h⟩
  · have hsubNe : substExprs ≠ [] := fun h => by
      subst h; simp at hnLen; exact hn0 (BitVec.eq_of_toNat_eq hnLen.symm)
    t_wp_unfold; refine ⟨fun h => absurd h hn0, fun _ => ?_⟩
    refine wp_join_state0 (α := Unit) (fun _ m1 => m1 = m0) (fun _J _ m1 hmEq => ?_)
      (fun JWork hJWork => abs_has_var_wp W E hHasFVar hHasEMVar he0
        (F := array64 subst substPtrs ⋆ F) (by sep_ac hm0)
        (fun hfvF hmvF => hJSc () m0
          ⟨rfl, abstractPure_shortCircuit e0 0 substExprs (Or.inl ⟨hfvF, hmvF⟩)⟩)
        (fun _ => hJWork () m0 rfl))
    subst hmEq; refine wp_call' hMalloc (W.malloc_ok (F := array64 subst substPtrs ⋆ F)
      (by sep_ac hm0) ?_)
    rintro craw m1 (⟨rfl, hm1⟩ | ⟨crawCap, hcraw0, hcrawLe, hcrawLt64, _, hcrawNone, hm1⟩)
    · t_wp_unfold; exact ⟨fun _ => hQ0 0#64 s0 m1 (W.step_refl s0) (by sep_ac hm1) (Or.inl rfl),
        fun h => absurd rfl h⟩
    · have hcraw408 : 408 ≤ crawCap := hcrawLe
      have hspCraw := region_split_k (p := craw) hcraw408 (by omega); rw [hspCraw] at hm1
      let Frame := region (craw + 408#64) (crawCap - 408) ⋆ array64 subst substPtrs ⋆ F
      t_wp_unfold; refine ⟨fun h => absurd h hcraw0, fun _ => ?_⟩
      refine wp_call' hRepInit (lkRepCacheBuf_init W
        (f := fun off x => x.abstractPure off substExprs) hcraw0 (F := Frame)
        (by dsimp only [Frame]; sep_ac hm1) fun cb0 m2 hcb0Es hcb0Wf hm2 => ?_)
      refine wp_call' hMalloc (W.malloc_ok (F := cb0.mem ⋆ Frame) (by sep_ac hm2) ?_)
      rintro sraw m3 (⟨rfl, hm3⟩ | ⟨stkCap0, hsraw0, hsrawLe, hsrawLt64, hsrawFit, hsrawNone, hm3⟩)
      · t_wp_unfold; refine ⟨fun _ => wp_call' hRepDestroy (E.rep_cache_destroy_ok hcb0Wf
          (F := Frame) (by sep_ac hm3) fun s1 m4 hst1 hm4 => ?_), fun h => absurd rfl h⟩
        rw [ite_eq_left hcb0Es] at hm4
        have hm4' : (W.Inv s1 (AllocMap.insert ext0 craw crawCap) ⋆ region craw crawCap ⋆
            (array64 subst substPtrs ⋆ F)) m4 := by
          rw [hspCraw]; dsimp only [Frame] at hm4; sep_ac hm4
        refine wp_call' hFree (W.free_ok hcraw0 (by simp [AllocMap.insert]) hm4' fun m5 hm5 => ?_)
        rw [allocMap_erase_insert_none hcrawNone] at hm5
        exact hQ0 0#64 s1 m5 hst1 (by sep_ac hm5) (Or.inl rfl)
      · have hsraw1280 : 1280 ≤ stkCap0 := hsrawLe
        have hsrawNeCraw : sraw ≠ craw := fun h => by
          rw [h] at hsrawNone; simp [AllocMap.insert] at hsrawNone
        have hsrawNone0 : ext0 sraw = none := by
          unfold AllocMap.insert at hsrawNone; rwa [ite_eq_right hsrawNeCraw] at hsrawNone
        have hextOk0 : AbsExtOk ext0 craw sraw cb0 :=
          ⟨hcrawNone, hsrawNone0, hsrawNeCraw, fun h => absurd hcb0Es h⟩
        have hextEq0 : AllocMap.insert (AllocMap.insert ext0 craw crawCap) sraw stkCap0 =
            absExt ext0 craw crawCap sraw stkCap0 cb0 := by unfold absExt; rw [ite_eq_left hcb0Es]
        rw [hextEq0] at hm3
        obtain ⟨bs0, hbs0Len, hm3b⟩ := region_sep_unpack (by sep_ac hm3 :
          (region sraw stkCap0 ⋆ (W.Inv s0 (absExt ext0 craw crawCap sraw stkCap0 cb0) ⋆
            cb0.mem ⋆ Frame)) m3)
        have hcb0Wf' := lkRepCacheBuf_wf_step W (ext' := absExt ext0 craw crawCap sraw stkCap0 cb0)
          (W.step_refl s0) (fun h => absurd hcb0Es h) hcb0Wf
        t_wp_unfold; refine ⟨fun h => absurd h hsraw0, fun _ => ?_⟩
        let stInit : AbsLoopSt (craw := craw) σ :=
          ⟨32#64, sraw, 0#64, e, 0#64, 0#32, 0#64, 0#32, s0, stkCap0, cb0, [], bs0, e0, 0⟩
        refine wp_while_record_break (brkTs := [i64, i64, i64, i64, i64, i32, i64, i32])
          (lpTs := [i64, i64, i64, i64, i64, i32, i64, i32])
          (β := AbsLoopSt (craw := craw) σ) (α := AbsLoopSt (craw := craw) σ) AbsLoopSt.proj
          (fun bst => AbsLoopInv W s0 ext0 crawCap e0 substExprs bst ∧
            (bst.oom ≠ 0#32 ∨ (bst.hasRes ≠ 0#32 ∧ bst.top = 0#64)))
          (AbsLoopMem W ext0 crawCap) AbsLoopSt.proj AbsLoopSt.meas
          (AbsLoopInv W s0 ext0 crawCap e0 substExprs) (AbsLoopMem W ext0 crawCap) Frame ?_ ?_
          (fun _B _L _ hL => hL stInit m3
            ⟨W.step_refl s0, hextOk0, hcb0Wf', hsraw0, by dsimp [stInit]; decide,
              by dsimp [stInit]; decide, rfl, by dsimp [stInit]; decide,
              by dsimp [stInit]; exact hsraw1280, hsrawLt64, hsrawFit, by dsimp [stInit]; omega,
              ⟨rfl, rfl⟩, fun _ => by dsimp [stInit]; exact ⟨rfl, he0⟩⟩
            (by dsimp only [AbsLoopMem, stInit, absFramesWords, List.flatMap_nil, bytes64]
                sep_ac hm3b))
        · -- Post-loop OOM unwind + `free(stk)` + `rep_cache_destroy` + `free(craw)`
          rintro _B bst mB ⟨⟨hstB, hextB, hcbWfB, hstk0B, _, hcapLeB, htopEqB, htopLeB, _,
            hcapLtB, _, htotLenB, hchainB, hresOkB⟩, hDone⟩ hmB
          let extB := absExt ext0 craw crawCap bst.stk bst.stkCap bst.cb
          let ws := absFramesWords bst.frames
          have hwsLen : ws.length = 5 * bst.top.toNat := by
            simp only [ws, absFramesWords_length, htopEqB]
          have hfit : 8 * ws.length + bst.tail.length < 2 ^ 64 := by
            simp only [ws, absFramesWords_length]; omega
          dsimp only [Blocks.get, AbsLoopSt.proj, AbsLoopMem] at hmB ⊢
          refine wp_join_state (ts := [i64, i64]) (α := BitVec 64 × BitVec 64 × σ)
            (fun p => (p.1, p.2.1, ()))
            (fun p mC => W.Step bst.s p.2.2 ∧
              (W.Inv p.2.2 extB ⋆ bytes bst.stk (bytes64 ws ++ bst.tail) ⋆ bst.cb.mem ⋆ Frame) mC ∧
              (p.2.1 = 0#64 ∨ W.RealE p.2.2 (e0.abstractPure 0 substExprs) p.2.1))
            (fun _J ⟨_, finRes, sC⟩ mC ⟨hstC, hmC, hfinC⟩ => by
              dsimp only [Blocks.get]; obtain ⟨hextCb, hext2Eq, hcrawSome, hcrawErase⟩ :=
                absExt_teardown (crawCap := crawCap) (stkCap := bst.stkCap) hextB
              have hlenBs : (bytes64 ws ++ bst.tail).length = bst.stkCap := by
                rw [List.length_append, bytes64_length, absFramesWords_length]; omega
              have hmC_reg : (W.Inv sC extB ⋆ region bst.stk bst.stkCap ⋆
                  (bst.cb.mem ⋆ Frame)) mC := bytes_to_region_sep hlenBs (by sep_ac hmC)
              refine wp_call' hFree (W.free_ok hstk0B (absExt_stk hextB) hmC_reg fun mD hmD =>
                wp_call' hRepDestroy (E.rep_cache_destroy_ok
                  (lkRepCacheBuf_wf_step W hstC hextCb hcbWfB) (F := Frame) (by sep_ac hmD)
                  fun sD mE hstD hmE => ?_))
              have hmE' : (W.Inv sD (AllocMap.insert ext0 craw crawCap) ⋆ region craw crawCap ⋆
                  (array64 subst substPtrs ⋆ F)) mE := by
                rw [hext2Eq] at hmE; rw [hspCraw]; dsimp only [Frame] at hmE; sep_ac hmE
              refine wp_call' hFree (W.free_ok hcraw0 (by rw [← hext2Eq]; exact hcrawSome) hmE'
                fun mF hmF => ?_)
              rw [show AllocMap.erase (AllocMap.insert ext0 craw crawCap) craw = ext0 by
                rw [← hext2Eq]; exact hcrawErase] at hmF
              have hstTot := W.step_trans hstB (W.step_trans hstC hstD)
              rcases hfinC with rfl | hre
              · exact hQ0 0#64 sD mF hstTot (by sep_ac hmF) (Or.inl rfl)
              · by_cases hr0 : finRes = 0#64
                · exact hQ0 finRes sD mF hstTot (by sep_ac hmF) (Or.inl hr0)
                · exact hQ0 finRes sD mF hstTot (by sep_ac hmF)
                    (Or.inr ⟨hr0, W.realE_mono hstD hre⟩))
            (fun JFin hJFin => ?_)
          by_cases hoom0 : bst.oom = 0#32
          · rcases hDone with hne | ⟨hhr, htop0⟩; · exact absurd hoom0 hne
            have hreal := hresOkB hoom0; rw [ite_eq_right hhr] at hreal
            have hnil : bst.frames = [] :=
              List.eq_nil_of_length_eq_zero (by rw [htopEqB, htop0]; rfl)
            rw [hnil] at hchainB; rcases hchainB with ⟨hce, hco⟩; rw [hce, hco] at hreal
            t_wp_unfold; exact ⟨fun h => absurd hoom0 h, fun _ => hJFin (bst.top, bst.res, bst.s)
              mB ⟨W.step_refl bst.s, by dsimp only [extB, ws]; sep_ac hmB, Or.inr hreal⟩⟩
          · t_wp_unfold; refine ⟨fun _ => ?_, fun h => absurd h hoom0⟩
            let Floop := bytes bst.stk (bytes64 ws ++ bst.tail) ⋆ bst.cb.mem ⋆ Frame
            have hdecIf : ∀ {st1 : σ} {m1 : Mem 64} {v thr slot : BitVec 64} {k : Nat}
                {body : Tup Val [] → Expr Val Cont [i64]},
                W.Step bst.s st1 → (W.Inv st1 extB ⋆ Floop) m1 →
                (∃ w, loadVal m1 i64 (bst.stk + (BitVec.ofNat 64 k * 5 + slot) * 8) = some w ∧
                  (thr.ule v = true → W.ValidObj st1 w)) →
                (∀ st2 m2, W.Step bst.s st2 → (W.Inv st2 extB ⋆ Floop) m2 →
                  wp Γ Q X (body ()) m2) →
                wp Γ Q X (.group (sig := [[]]) (fun _ => .cons body .nil) fun J =>
                  eCmp .uge i64 (.var v) (.imm thr) fun p => .jnz (.var p.1)
                    (eLoadSlot bst.stk (BitVec.ofNat 64 k * 5) slot fun ld =>
                      .call (as := [i64, i64]) (bs := [i32]) "lk_dec" (.var rt, .var ld, ())
                        fun _ => .jump J.1 ()) (.jump J.1 ())) m1 := by
              intro st1 m1 v thr slot k body hst1 hm1 ⟨_, hld, hval⟩ hBody
              refine wp_join_state0 (α := σ) (fun st2 m2 => W.Step bst.s st2 ∧
                (W.Inv st2 extB ⋆ Floop) m2) (fun _ st2 m2 ⟨h1, h2⟩ => hBody st2 m2 h1 h2)
                fun J hJ => ?_
              by_cases hge : thr.ule v = true
              · t_wp_unfold; exact ⟨fun _ => ⟨_, hld, wp_call' hDec (W.dec_ok (hval hge) hm1
                  fun _ st2 m2 hs hm2 => hJ st2 m2 ⟨W.step_trans hst1 hs, hm2⟩)⟩,
                  fun h => absurd (hge.symm.trans h) (by decide)⟩
              · have hgeF := Bool.eq_false_iff.mpr hge; t_wp_unfold
                exact ⟨fun h => absurd (hgeF.symm.trans h) (by decide),
                  fun _ => hJ st1 m1 ⟨hst1, hm1⟩⟩
            refine wp_while_record (ts := [i64]) (α := BitVec 64 × σ) (fun st => (st.1, ()))
              (fun st => st.1.toNat) (fun st => st.1.toNat ≤ bst.top.toNat ∧ W.Step bst.s st.2)
              (fun st => W.Inv st.2 extB) Floop (fun _L hL => hL (bst.top, bst.s) mB
                ⟨Nat.le_refl _, W.step_refl bst.s⟩ (by dsimp only [Floop, extB, ws]; sep_ac hmB))
              fun _L ⟨top, s⟩ m1 ⟨htopLe, hst⟩ hm1 ih => ?_
            dsimp only [Blocks.get] at htopLe hst hm1 ⊢; by_cases htop0 : top = 0#64
            · subst htop0; t_wp_unfold; exact ⟨fun h => absurd h (by decide), fun _ =>
                hJFin (0#64, 0#64, s) m1 ⟨hst, by dsimp only [Floop] at hm1; sep_ac hm1,
                  Or.inl rfl⟩⟩
            · have htopPos := bv64_pos_of_ne_zero htop0
              have hgt : (0 : BitVec 64).ult top = true := bv64_ult_t htopPos
              have hsub := bv64_sub1_toNat htopPos
              have hkLt : (top - 1#64).toNat < 2 ^ 58 := by omega
              have htopEqBv := (BitVec.ofNat_toNat 64 (top - 1#64)).symm
              have hkFr : (top - 1#64).toNat < bst.frames.length := by omega
              obtain ⟨hval3, hval4⟩ := absChainFrom_valid hchainB hkFr
              have hldSlot : ∀ {st' : σ} {m' : Mem 64} (r : Nat) (hr : r < 5),
                  (W.Inv st' extB ⋆ Floop) m' →
                  loadVal m' i64 (bst.stk + ((top - 1#64) * 5 + BitVec.ofNat 64 r) * 8) =
                    some ((bst.frames[(top - 1#64).toNat]'hkFr).words[r]'(by
                      simp [AbsFrame.words]; omega)) := fun {st' _} r hr hm' => by
                rw [abs_slot_addr bst.stk _ r hkLt hr,
                  ← absFramesWords_getElem bst.frames _ r hkFr hr]
                exact loadVal_bytes64_word (F := W.Inv st' extB ⋆ bst.cb.mem ⋆ Frame)
                  (by rw [absFramesWords_length]; omega)
                  hfit (by dsimp only [Floop] at hm'; sep_ac hm')
              t_wp_unfold; refine ⟨fun _ => ⟨_, hldSlot 2 (by omega) hm1, ?_⟩,
                fun h => absurd (hgt.symm.trans h) (by decide)⟩
              rw [show (top - 1 : BitVec 64) = BitVec.ofNat 64 (top - 1#64).toNat from htopEqBv]
              refine hdecIf (slot := 3) hst hm1
                ⟨_, by rw [← htopEqBv]; exact hldSlot 3 (by omega) hm1,
                  fun hge => W.valid_mono hst (hval3 hge)⟩
                fun st1 m2 hst1 hm2 => hdecIf (slot := 4) hst1 hm2
                  ⟨_, by rw [← htopEqBv]; exact hldSlot 4 (by omega) hm2,
                    fun hge => W.valid_mono hst1 (hval4 hge)⟩ fun st2 m3 hst2 hm3 => by
                    rw [← htopEqBv]; exact ih (top - 1#64, st2) m3 (by dsimp only; omega)
                      ⟨by dsimp only; omega, hst2⟩ hm3
        · intro B L st mL hB ih hInvL hmL
          dsimp only [Blocks.get, AbsLoopSt.proj] at hmL ⊢; by_cases hoom0 : st.oom = 0#32
          · t_wp_unfold; refine ⟨fun _ => wp_join_group L (fun _ _ _ h => h) fun JLoop hJLoop => ?_,
              fun h => absurd hoom0 h⟩
            by_cases hhr0 : st.hasRes = 0#32
            · have ⟨hstL, hextL, hcbWfL, hstk0L, hcapPosL, hcapLeL, htopEqL, htopLeL, hcapBytesL,
                hcapLtL, hfitL, htotLenL, hchainL, hresOkL⟩ := hInvL
              have hcurOkL := hresOkL hoom0; rw [ite_eq_left hhr0] at hcurOkL
              rcases hcurOkL with ⟨hoffEq, hcurReal⟩; dsimp only [AbsLoopMem] at hmL
              have hoffLe : st.off.toNat ≤ st.frames.length := by
                rw [hoffEq]; simpa using absChainFrom_off_le (Nat.zero_le 0) hchainL
              have hoff32 : st.off.toNat < 2 ^ 32 := by omega
              let ext := absExt ext0 craw crawCap st.stk st.stkCap st.cb
              let bStk := bytes st.stk (bytes64 (absFramesWords st.frames) ++ st.tail)
              let Fstk := bStk ⋆ st.cb.mem ⋆ Frame
              t_wp_unfold; refine ⟨fun _ => wp_join_group (fun p m' => JLoop (p.1, p.2.1, p.2.2.1,
                p.2.2.2.1, st.off, p.2.2.2.2.1, p.2.2.2.2.2.1, p.2.2.2.2.2.2.1, ()) m')
                (fun _ _ _ h => h) fun JDesc hJDesc => ?_, fun h => absurd hhr0 h⟩
              have hStepRes : ∀ r s' m', W.Step st.s s' → (W.Inv s' ext ⋆ Fstk) m' →
                  W.RealE s' (st.curE.abstractPure st.curOff substExprs) r →
                  JDesc (st.cap, st.stk, st.top, st.cur, 1#32, r, st.oom, ()) m' := by
                intro r s' m' hst' hm' hre; have hwork := lkExprDfsWork_ge2 st.curE
                exact hJDesc _ _ (hJLoop _ _ (ih { st with hasRes := 1#32, res := r, s := s' } m'
                  (by simp only [AbsLoopSt.meas, hoom0, hhr0, ↓reduceIte,
                        show (1#32 : BitVec 32) = 0#32 ↔ False by decide]; omega)
                  ⟨W.step_trans hstL hst', hextL, lkRepCacheBuf_wf_step W hst' (fun _ => rfl)
                    hcbWfL, hstk0L, hcapPosL, hcapLeL, htopEqL, htopLeL, hcapBytesL, hcapLtL,
                    hfitL, htotLenL, absChainFrom_mono hst' hchainL, fun _ => by
                      dsimp only; rw [ite_eq_right (by decide)]; exact hre⟩
                  (by dsimp only [AbsLoopMem, ext, Fstk, bStk] at hm' ⊢; sep_ac hm')))
              refine wp_join_state0 (α := Unit) (fun _ m' => m' = mL ∧
                  (st.curE.structHasFVar = true ∨ st.curE.structHasExprMVar = true))
                (fun _J _ m' ⟨hmEq, hhasVar⟩ => ?_)
                (fun JNoSc hJNoSc => abs_has_var_wp W E hHasFVar hHasEMVar hcurReal (F := Fstk)
                  (by dsimp only [Fstk, bStk]; sep_ac hmL)
                  (fun hfvF hmvF => wp_call' hInc (W.inc_ok (W.valid_of_realE hcurReal)
                    (F := Fstk) (by dsimp only [Fstk, bStk]; sep_ac hmL) fun s' m' hst' hm' =>
                      hStepRes st.cur s' m' hst' (by dsimp only [ext]; exact hm')
                        (by rw [abstractPure_shortCircuit st.curE st.curOff _ (Or.inl ⟨hfvF, hmvF⟩)]
                            exact W.realE_mono hst' hcurReal)))
                  (fun hv => hJNoSc () mL ⟨rfl, hv⟩))
              subst hmEq
              refine wp_join_state1 (t := i64) (α := BitVec 64) id
                (fun hit m'' => m'' = m' ∧ (hit = 0#64 ∨
                  (hit ≠ 0#64 ∧ W.RealE st.s (st.curE.abstractPure st.curOff substExprs) hit)))
                (fun _J hit m'' ⟨hmEq2, hhit⟩ => ?_)
                (fun JHit hJHit => wp_call' hUnshared (E.expr_is_unshared_ok hcurReal (F := Fstk)
                  (by dsimp only [Fstk, bStk]; sep_ac hmL) fun b hb => by
                    rcases hb with rfl | rfl <;> t_wp_unfold
                    · refine ⟨fun _ => wp_call' hRepLookup (lkRepCacheBuf_lookup W hcbWfL hcurReal
                        (F := bStk ⋆ Frame) (by dsimp only [bStk]; sep_ac hmL) fun r hr => ?_),
                        fun h => absurd rfl h⟩
                      dsimp only [Arg.val] at hr
                      rw [show (st.off.setWidth 32).toNat = st.curOff by
                        rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt hoff32, hoffEq]] at hr
                      exact hJHit r m' ⟨rfl, hr⟩
                    · exact ⟨fun h => absurd h (by decide),
                        fun _ => hJHit 0#64 m' ⟨rfl, Or.inl rfl⟩⟩))
              subst hmEq2
              refine wp_join_group JDesc (fun _ _ _ h => h) fun JPostHit hJPostHit => ?_
              rcases hhit with rfl | ⟨hhitNe, hhitReal⟩
              · t_wp_unfold; refine ⟨fun h => absurd rfl h, fun _ => wp_call' hTag
                  (E.expr_tag_ok hcurReal (F := Fstk) (by dsimp only [Fstk, bStk]; sep_ac hmL) ?_)⟩
                refine wp_join_group JPostHit (fun _ _ _ h => h) fun JPostLeaf hJPostLeaf => ?_
                refine wp_join_state0 (α := LkName)
                  (fun nm m3 => m3 = m'' ∧ ((st.curE = .fvar nm ∧ lkExprTag st.curE = 1#32) ∨
                    (st.curE = .mvar nm ∧ lkExprTag st.curE = 2#32)))
                  (fun _J curName m3 ⟨hmEq3, hleaf⟩ => by
                    subst hmEq3
                    let Fscan := region (craw + 408#64) (crawCap - 408) ⋆ F ⋆ bStk ⋆ st.cb.mem
                    exact abs_descent_leaf_wp hE W E (F := Fscan) hsubNe hnLen hleaf hcurReal
                      (lkExprListReal_mono hstL hsubR)
                      (by dsimp only [Fscan, bStk, Frame] at hmL ⊢; sep_ac hmL)
                      (fun r s' m4 hst' hm4 hre => hJPostLeaf _ _ (hJPostHit _ _
                        (hStepRes r s' m4 hst'
                          (by dsimp only [ext, Fstk, Fscan, Frame] at hm4 ⊢; sep_ac hm4)
                          (hoffEq ▸ hre))))
                      (fun r s' m4 hst' hm4 => hJPostLeaf _ _ (hJPostHit _ _ (hJDesc _ _ (hJLoop _ _
                        (ih { st with s := s', oom := 1#32, res := r } m4
                          (by simp only [AbsLoopSt.meas, hoom0, ↓reduceIte,
                                show (1#32 : BitVec 32) = 0#32 ↔ False by decide]; omega)
                          ⟨W.step_trans hstL hst', hextL,
                            lkRepCacheBuf_wf_step W hst' (fun _ => rfl) hcbWfL, hstk0L, hcapPosL,
                            hcapLeL, htopEqL, htopLeL, hcapBytesL, hcapLtL, hfitL, htotLenL,
                            absChainFrom_mono hst' hchainL,
                            fun h => by dsimp only at h; exact absurd h (by decide)⟩
                          (by dsimp only [AbsLoopMem, Fscan, bStk, Frame] at hm4 ⊢
                              sep_ac hm4))))))) (fun JLeaf hJLeaf => ?_)
                by_cases ht1 : lkExprTag st.curE = 1#32
                · cases hcurE : st.curE <;> simp only [hcurE, lkExprTag] at ht1
                  all_goals try (exact absurd ht1 (by decide))
                  dsimp only [lkExprTag]; t_wp_unfold
                  exact ⟨fun _ => hJLeaf _ m'' ⟨rfl, Or.inl ⟨hcurE, by rw [hcurE]; rfl⟩⟩,
                    fun h => absurd rfl h⟩
                · by_cases ht2 : lkExprTag st.curE = 2#32
                  · cases hcurE : st.curE <;> simp only [hcurE, lkExprTag] at ht2
                    all_goals try (exact absurd ht2 (by decide))
                    dsimp only [lkExprTag]; t_wp_unfold
                    exact ⟨fun h => absurd h (by decide), fun _ =>
                      ⟨fun _ => hJLeaf _ m'' ⟨rfl, Or.inr ⟨hcurE, by rw [hcurE]; rfl⟩⟩,
                        fun h => absurd rfl h⟩⟩
                  · t_wp_unfold; exact ⟨fun h => absurd h ht1, fun _ => ⟨fun h => absurd h ht2,
                      fun _ => abs_descent_compound_wp hE W E (F := Frame) hInvL hoom0 hhr0 hhasVar
                        ht1 ht2 (by dsimp only [AbsLoopMem]; sep_ac hmL) ih
                        (fun p m h => hJPostLeaf _ _ (hJPostHit _ _ (hJDesc _ _ (hJLoop _ _ h))))⟩⟩
              · t_wp_unfold; exact ⟨fun _ => wp_call' hInc (W.inc_ok (W.valid_of_realE hhitReal)
                  (F := Fstk) (by dsimp only [Fstk, bStk]; sep_ac hmL) fun s' m' hst' hm' =>
                  hJPostHit _ _ (hStepRes hit s' m' hst' (by dsimp only [ext]; exact hm')
                    (W.realE_mono hst' hhitReal))), fun h => absurd h hhitNe⟩
            · t_wp_unfold; refine ⟨fun h => absurd h hhr0, fun _ => ?_⟩
              by_cases htop0 : st.top = 0#64
              · exact ⟨fun _ => hB st mL ⟨hInvL, Or.inr ⟨hhr0, htop0⟩⟩ hmL, fun h => absurd htop0 h⟩
              · have ⟨_, _, _, _, _, hcapLeL, htopEqL, htopLeL, _, hcapLtL, _, htotLenL, _, _⟩ :=
                  hInvL
                have htopPos := bv64_pos_of_ne_zero htop0
                have hfrNe : st.frames ≠ [] := fun h => by rw [h] at htopEqL; simp at htopEqL; omega
                obtain ⟨init, fr, hfrEq⟩ := list_exists_snoc hfrNe
                obtain ⟨_, _, _, _, hldSlot⟩ := abs_top_frame_loads hfrEq htopEqL htopLeL hcapLeL
                  hcapLtL htotLenL htop0
                  (F := W.Inv st.s (absExt ext0 craw crawCap st.stk st.stkCap st.cb) ⋆
                    st.cb.mem ⋆ Frame) (by dsimp only [AbsLoopMem] at hmL; sep_ac hmL)
                have hld0 : loadVal mL i64 (st.stk + (st.top - 1) * 5 * 8) = some fr.origPtr := by
                  have h := hldSlot 0 (by omega)
                  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h; exact h
                exact ⟨fun h => absurd h htop0, fun _ => ⟨_, hld0, _, hldSlot 1 (by omega), _,
                  hldSlot 2 (by omega), abs_ascent_wp hE W E (F := Frame) hsubNe hInvL hoom0 hhr0
                    htop0 hfrEq hmL ih hJLoop⟩⟩
          · t_wp_unfold
            exact ⟨fun h => absurd h hoom0, fun _ => hB st mL ⟨hInvL, Or.inl hoom0⟩ hmL⟩
/-! ## 5. Wrapper WP Proofs (`abstract1`, `abstract_range`, `abstract_array`) -/
theorem lk_expr_abstract1_wp (Γ : Env)
    (hMalloc : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec) (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hHasFVar : Γ.Has "lk_expr_has_fvar" lkExprHasFVarSpec)
    (hHasEMVar : Γ.Has "lk_expr_has_expr_mvar" lkExprHasExprMVarSpec)
    (hAbs : Γ.Has "lk_expr_abstract" lkExprAbstractSpec) : ∀ xs m Q X, lkExprAbstract1Spec xs m Q X
      → Func.wp Γ lk_expr_abstract1.body xs m Q X := by
  dsimp [lk_expr_abstract1]; rintro ⟨rt, pool, e, fv, ⟨⟩⟩ m0 Q X
    ⟨σ, W, E, s0, ext0, e0, fvExpr, F, he0, hfv0, hm0, hQ0⟩
  unfold Func.wp lk_expr_abstract1_body
  refine wp_join_state0 (α := Unit) (fun _ m1 => m1 = m0) (fun _J _ m1 hmEq => ?_)
    (fun JAlloc hJAlloc => abs_has_var_wp W E hHasFVar hHasEMVar he0 hm0
      (fun hfvF hmvF => wp_call' hInc (W.inc_ok (W.valid_of_realE he0) hm0 fun s1 m1 hst hm1 => by
        have hre : W.RealE s1 (e0.abstractPure 0 [fvExpr]) e := by
          rw [abstractPure_shortCircuit e0 0 [fvExpr] (Or.inl ⟨hfvF, hmvF⟩)]
          exact W.realE_mono hst he0
        by_cases hr0 : e = 0#64
        · exact hQ0 e s1 m1 hst hm1 (Or.inl hr0)
        · exact hQ0 e s1 m1 hst hm1 (Or.inr ⟨hr0, hre⟩))) (fun _ => hJAlloc () m0 rfl))
  subst hmEq; refine wp_call' hMalloc (W.malloc_ok hm0 ?_)
  rintro raw m1 (⟨rfl, hm1⟩ | ⟨cap, hraw0, hcapLe, hcapLt64, _, hrawNone, hm1⟩)
  · t_wp_unfold; exact ⟨fun _ => hQ0 0#64 s0 m1 (W.step_refl s0) hm1 (Or.inl rfl),
      fun h => absurd rfl h⟩
  · have hcap8 : 8 ≤ cap := hcapLe
    have hsp := region_split_k (p := raw) hcap8 (by omega); rw [hsp] at hm1
    obtain ⟨v0, hv0⟩ := sep_ex_l.mp (sep_mono (fun _ h => region_to_cell_bits (b := 8) h)
      (by sep_ac hm1 : (region raw 8 ⋆ (W.Inv s0 (AllocMap.insert ext0 raw cap) ⋆
        region (raw + 8#64) (cap - 8) ⋆ F)) m1))
    t_wp_unfold; refine ⟨fun h => absurd h hraw0, fun _ => ?_⟩
    rw [show raw + (0 : BitVec 64) * 8 = raw by change raw + 0#64 = raw; rw [BitVec.add_zero]]
    obtain ⟨hok, hm2⟩ := store_cell64 fv hv0; refine ⟨hok, wp_call' hAbs ?_⟩
    have hm2_arr : (W.Inv s0 (AllocMap.insert ext0 raw cap) ⋆ array64 raw [fv] ⋆
        (region (raw + 8#64) (cap - 8) ⋆ F)) (storeMem m1 i64 raw fv) := by
      rw [show array64 raw [fv] = cell64 raw fv by simp [array64, sep_emp]]; sep_ac hm2
    dsimp only [vals, Arg.val, lkExprAbstractSpec]
    refine ⟨σ, W, E, s0, AllocMap.insert ext0 raw cap, e0, [fvExpr], [fv],
      region (raw + 8#64) (cap - 8) ⋆ F, he0, ⟨hfv0, trivial⟩, rfl, hm2_arr,
      fun r s1 m3 hst1 hm3 hr => ?_⟩
    have hm3_reg : (W.Inv s1 (AllocMap.insert ext0 raw cap) ⋆ region raw cap ⋆ F) m3 := by
      rw [show array64 raw [fv] = bytes raw (Int.toBytes 8 fv.toInt) by
        simp [array64, sep_emp, ProofsCoreAlgLevel.cell64_eq_bytes]] at hm3
      have h3r := bytes_to_region_sep (Int.toBytes_length 8 fv.toInt) hm3; rw [hsp]; sep_ac h3r
    refine wp_call' hFree (W.free_ok hraw0 (by simp [AllocMap.insert]) hm3_reg fun m4 hm4 => ?_)
    rw [allocMap_erase_insert_none hrawNone] at hm4; exact hQ0 r s1 m4 hst1 hm4 hr

theorem lk_expr_abstract_range_wp (Γ : Env) (hArrSz : Γ.Has "lk_array_size" lkArraySizeSpec)
    (hAbs : Γ.Has "lk_expr_abstract" lkExprAbstractSpec) : ∀ xs m Q X, lkExprAbstractRangeSpec xs m
      Q X → Func.wp Γ lk_expr_abstract_range.body xs m Q X := by
  dsimp [lk_expr_abstract_range]; rintro ⟨rt, pool, e, nNat, substArr, ⟨⟩⟩ m0 Q X
    ⟨σ, W, E, s0, ext0, e0, substExprs, substPtrs, F, he0, hsubR, hlenLt, hm0, hQ0⟩
  unfold Func.wp lk_expr_abstract_range_body
  have hlenPtr := (lkExprListReal_length hsubR).symm
  let cnt : Nat := if isTaggedScalar nNat then Nat.min (lkUnbox nNat).toNat substExprs.length
    else substExprs.length
  have hcntLe : cnt ≤ substExprs.length := by
    dsimp only [cnt]; split; · exact Nat.min_le_right _ _
    exact Nat.le_refl _
  refine wp_call' hArrSz ?_; dsimp only [vals, Arg.val, lkArraySizeSpec]
  refine ⟨BitVec.ofNat 64 substExprs.length,
    W.Inv s0 ext0 ⋆ array64 (substArr + 24#64) substPtrs ⋆ F, by sep_ac hm0, ?_⟩
  refine wp_join_state1 (t := i64) (α := BitVec 64) id (fun cntBv m' => m' = m0 ∧ cntBv.toNat = cnt)
    (fun _J cntBv m' ⟨hmEq, hcntEq⟩ => by
      subst hmEq; have hspArr := array64_split_k (substArr + 24#64) substPtrs cnt (by omega)
      have hm0_sp : (W.Inv s0 ext0 ⋆ array64 (substArr + 24#64) (substPtrs.take cnt) ⋆
          (cell64 (substArr + 8#64) (BitVec.ofNat 64 substExprs.length) ⋆
           array64 (substArr + 24#64 + BitVec.ofNat 64 (8 * cnt))
             (substPtrs.drop cnt) ⋆ F)) m' := by rw [hspArr] at hm0; framecalc using hm0
      t_wp_unfold; refine wp_call' hAbs ?_; dsimp only [vals, Arg.val, lkExprAbstractSpec]
      have h24 : substArr + (24 : BitVec 64) = substArr + 24#64 := rfl
      refine ⟨σ, W, E, s0, ext0, e0, substExprs.take cnt, substPtrs.take cnt,
        cell64 (substArr + 8#64) (BitVec.ofNat 64 substExprs.length) ⋆
          array64 (substArr + 24#64 + BitVec.ofNat 64 (8 * cnt)) (substPtrs.drop cnt) ⋆ F,
        he0, lkExprListReal_take cnt hsubR,
        by dsimp only [id]; rw [List.length_take_of_le hcntLe, hcntEq], by rw [h24]; exact hm0_sp,
        fun r s1 m1 hst1 hm1 hr => hQ0 r s1 m1 hst1 (by rw [h24] at hm1; rw [hspArr]; framecalc
          using hm1) hr⟩) (fun JCall hJCall => ?_)
  have hszToNat : (BitVec.ofNat 64 substExprs.length).toNat = substExprs.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlenLt]
  by_cases hsc : isTaggedScalar nNat = true
  · have handNe : (nNat &&& 1#64) ≠ 0#64 := fun h => by
      have hf := (isTaggedScalar_false_iff_and1_eq nNat).mpr h; rw [hf] at hsc; cases hsc
    t_wp_unfold; refine ⟨fun _ => wp_join_group JCall (fun _ _ _ h => h) fun JCl hJCl => ?_,
      fun h => absurd h handNe⟩
    have hunb : nNat >>> (1 : BitVec 64) = lkUnbox nNat := rfl
    by_cases hlt : (lkUnbox nNat).toNat < substExprs.length
    · have hult : (nNat >>> (1 : BitVec 64)).ult (BitVec.ofNat 64 substExprs.length) = true :=
        bv64_ult_t (by rw [hunb, hszToNat]; exact hlt)
      t_wp_unfold; exact ⟨fun _ => hJCl _ _ (hJCall (nNat >>> (1 : BitVec 64)) m0
          ⟨rfl, by dsimp only [cnt]; rw [ite_eq_left hsc, hunb]; unfold Nat.min; omega⟩),
        fun h => absurd (hult.symm.trans h) (by decide)⟩
    · have hult : (nNat >>> (1 : BitVec 64)).ult (BitVec.ofNat 64 substExprs.length) = false :=
        bv64_ult_f (by rw [hunb, hszToNat]; exact hlt)
      t_wp_unfold; exact ⟨fun h => absurd (hult.symm.trans h) (by decide),
        fun _ => hJCl _ _ (hJCall (BitVec.ofNat 64 substExprs.length) m0
          ⟨rfl, by dsimp only [cnt]; rw [ite_eq_left hsc, hszToNat]; unfold Nat.min; omega⟩)⟩
  · have hand0 := (isTaggedScalar_false_iff_and1_eq nNat).mp (Bool.eq_false_iff.mpr hsc)
    t_wp_unfold; exact ⟨fun h => absurd hand0 h, fun _ => hJCall (BitVec.ofNat 64 substExprs.length)
      m0 ⟨rfl, by dsimp only [cnt]; rw [ite_eq_right hsc, hszToNat]⟩⟩

theorem lk_expr_abstract_array_wp (Γ : Env) (hArrSz : Γ.Has "lk_array_size" lkArraySizeSpec)
    (hAbs : Γ.Has "lk_expr_abstract" lkExprAbstractSpec) : ∀ xs m Q X, lkExprAbstractArraySpec xs m
      Q X → Func.wp Γ lk_expr_abstract_array.body xs m Q X := by
  dsimp [lk_expr_abstract_array]; rintro ⟨rt, pool, e, substArr, ⟨⟩⟩ m0 Q X
    ⟨σ, W, E, s0, ext0, e0, substExprs, substPtrs, F, he0, hsubR, hlenLt, hm0, hQ0⟩
  unfold Func.wp lk_expr_abstract_array_body
  refine wp_call' hArrSz ?_; dsimp only [vals, Arg.val, lkArraySizeSpec]
  refine ⟨BitVec.ofNat 64 substExprs.length,
    W.Inv s0 ext0 ⋆ array64 (substArr + 24#64) substPtrs ⋆ F, by sep_ac hm0, ?_⟩
  t_wp_unfold; refine wp_call' hAbs ?_; dsimp only [vals, Arg.val, lkExprAbstractSpec]
  exact ⟨σ, W, E, s0, ext0, e0, substExprs, substPtrs,
    cell64 (substArr + 8#64) (BitVec.ofNat 64 substExprs.length) ⋆ F, he0, hsubR,
    by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlenLt], by sep_ac hm0,
    fun r s1 m1 hst1 hm1 hr => hQ0 r s1 m1 hst1 (by sep_ac hm1) hr⟩

end

end LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgAbstract
