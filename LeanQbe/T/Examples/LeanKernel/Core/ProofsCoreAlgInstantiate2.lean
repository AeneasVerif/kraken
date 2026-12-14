/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Core.Instantiate
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgCommon
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgInstantiate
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
# FrameCalc WP Proofs: `Core/Instantiate.lean` Part 2 (`ProofsCoreAlgInstantiate2.lean`)

`Γ`-parametric, `XPost := False`, `<= std3`, `0`-`sorry` FrameCalc WP soundness proofs for the
5 loose-bvar substitution functions in `Core/Instantiate.lean`:
- `lk_expr_instantiate_from` (`lkExprInstantiateFromSpec`)
- `lk_expr_instantiate_core` (`lkExprInstantiateCoreSpec`)
- `lk_expr_instantiate` (`lkExprInstantiateSpec`)
- `lk_expr_instantiate_rev` (`lkExprInstantiateRevSpec`)
- `lk_expr_instantiate1` (`lkExprInstantiate1Spec`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgInstantiate2

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime LeanQbe.T.Examples.LeanKernel.Core
open LeanObj ProofsLeanObj ProofsLeanObjDecOom Expr Replace Instantiate Spec ProofsData ProofsExpr
open ProofsExprCtors ProofsReplaceUpdaters ProofsCoreAlgReplace ProofsCoreAlgLevel
open ProofsCoreAlgCommon ProofsCoreAlgInstantiate
open scoped LeanQbe.T.FC

public section

/-! ## 1. Element-Wise `Expr` Realization & Public Specifications -/

/-- Element-wise `Expr` realization + `BVarRangeBounded` for a `u64 *subst` pointer array. -/
@[expose] def LkExprListRealBvr {rt pool : BitVec 64} {σ : Type}
    (W : LkBaseWorld rt pool σ) (s : σ) : List LkExpr → List (BitVec 64) → Prop
  | [], [] => True
  | e :: es, p :: ps => W.RealE s e p ∧ e.BVarRangeBounded ∧ LkExprListRealBvr W s es ps
  | _, _ => False
/-- Pure `instantiate_from` transformation parameterized by binder depth `off`. -/
@[expose] def lkInstFromFn (start : BitVec 64) (subst : List LkExpr) (rev : BitVec 32)
    (off : Nat) (e : LkExpr) : LkExpr :=
  e.instantiateFromPure start.toNat off subst (rev != 0#32)
/-- Shared array-substitution WP contract parameterized by pure result `g e substExprs`. -/
@[expose] def LkInstArrSpec (g : LkExpr → List LkExpr → LkExpr) (rt ep n subst : BitVec 64)
    (m : Mem 64) (Q : Post [i64]) : Prop :=
  ∃ (pool : BitVec 64) (σ : Type) (W : LkBaseWorld rt pool σ) (_ops : LkExprWorldOps W)
    (s0 : σ) (ext : AllocMap) (e : LkExpr) (substExprs : List LkExpr)
    (substPtrs : List (BitVec 64)) (F : Mem 64 → Prop),
    W.RealE s0 e ep ∧ e.BVarRangeBounded ∧
    LkExprListRealBvr W s0 substExprs substPtrs ∧ substExprs.length = n.toNat ∧
    (W.Inv s0 ext ⋆ array64 subst substPtrs ⋆ F) m ∧
    ∀ (r : BitVec 64) (s' : σ) (m' : Mem 64),
      W.Step s0 s' → (W.Inv s' ext ⋆ array64 subst substPtrs ⋆ F) m' →
      (r = 0#64 ∨ (r ≠ 0#64 ∧ W.RealE s' (g e substExprs) r)) → Q (r, ()) m'
/-- FrameCalc WP specification of `lk_expr_instantiate_from`. -/
@[expose] def lkExprInstantiateFromSpec : Spec [i64, i64, i64, i64, i64, i32] [i64] :=
  fun (rt, ep, start, n, subst, rev, ()) m Q _ =>
    LkInstArrSpec (fun e ss => e.instantiateFromPure start.toNat 0 ss (rev != 0#32))
      rt ep n subst m Q
/-- FrameCalc WP specification of `lk_expr_instantiate_core`. -/
@[expose] def lkExprInstantiateCoreSpec : Spec [i64, i64, i64, i64, i32] [i64] :=
  fun (rt, ep, n, subst, rev, ()) m Q _ =>
    LkInstArrSpec (fun e ss => e.instantiatePure 0 ss (rev != 0#32)) rt ep n subst m Q
/-- FrameCalc WP specification of `lk_expr_instantiate`. -/
@[expose] def lkExprInstantiateSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (rt, ep, n, subst, ()) m Q _ =>
    LkInstArrSpec (fun e ss => e.instantiatePure 0 ss false) rt ep n subst m Q
/-- FrameCalc WP specification of `lk_expr_instantiate_rev`. -/
@[expose] def lkExprInstantiateRevSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (rt, ep, n, subst, ()) m Q _ =>
    LkInstArrSpec (fun e ss => e.instantiatePure 0 ss true) rt ep n subst m Q
/-- FrameCalc WP specification of `lk_expr_instantiate1`. -/
@[expose] def lkExprInstantiate1Spec : Spec [i64, i64, i64] [i64] :=
  fun (rt, ep, vp, ()) m Q _ =>
    ∃ (pool : BitVec 64) (σ : Type) (W : LkBaseWorld rt pool σ) (_ops : LkExprWorldOps W)
      (s0 : σ) (ext : AllocMap) (e v : LkExpr) (F : Mem 64 → Prop),
      W.RealE s0 e ep ∧ e.BVarRangeBounded ∧ W.RealE s0 v vp ∧ v.BVarRangeBounded ∧
      (W.Inv s0 ext ⋆ F) m ∧
      ∀ (r : BitVec 64) (s' : σ) (m' : Mem 64),
        W.Step s0 s' → (W.Inv s' ext ⋆ F) m' →
        (r = 0#64 ∨ (r ≠ 0#64 ∧ W.RealE s' (e.instantiatePure 0 [v] false) r)) → Q (r, ()) m'
theorem lkExprListRealBvr_length {rt pool : BitVec 64} {σ : Type} {W : LkBaseWorld rt pool σ}
    {s : σ} : ∀ {es : List LkExpr} {ps : List (BitVec 64)},
      LkExprListRealBvr W s es ps → es.length = ps.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, ⟨_, _, h⟩ => congrArg Nat.succ (lkExprListRealBvr_length h)
theorem lkExprListRealBvr_getElem {rt pool : BitVec 64} {σ : Type} {W : LkBaseWorld rt pool σ}
    {s : σ} : ∀ {es : List LkExpr} {ps : List (BitVec 64)} {i : Nat},
      LkExprListRealBvr W s es ps → (hi : i < es.length) → (hp : i < ps.length) →
      W.RealE s es[i] ps[i] ∧ es[i].BVarRangeBounded
  | _ :: _, _ :: _, 0, ⟨h0, hb0, _⟩, _, _ => ⟨h0, hb0⟩
  | _ :: _, _ :: _, _ + 1, ⟨_, _, hr⟩, hi, hp =>
    lkExprListRealBvr_getElem hr (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hp)
theorem lkExprListRealBvr_mono {rt pool : BitVec 64} {σ : Type} {W : LkBaseWorld rt pool σ}
    {s1 s2 : σ} (hst : W.Step s1 s2) : ∀ {es : List LkExpr} {ps : List (BitVec 64)},
      LkExprListRealBvr W s1 es ps → LkExprListRealBvr W s2 es ps
  | [], [], _ => trivial
  | _ :: _, _ :: _, ⟨h0, hb0, hr⟩ => ⟨W.realE_mono hst h0, hb0, lkExprListRealBvr_mono hst hr⟩
theorem lkExprListRealBvr_drop {rt pool : BitVec 64} {σ : Type} {W : LkBaseWorld rt pool σ}
    {s : σ} : ∀ {es : List LkExpr} {ps : List (BitVec 64)} (k : Nat),
      LkExprListRealBvr W s es ps → LkExprListRealBvr W s (es.drop k) (ps.drop k)
  | _, _, 0, h => h | [], [], _ + 1, _ => trivial
  | _ :: _, _ :: _, k + 1, ⟨_, _, hr⟩ => lkExprListRealBvr_drop k hr
theorem instantiateFromPure_zero_eq (e : LkExpr) (off : Nat) (subst : List LkExpr) (rev : Bool) :
    e.instantiateFromPure 0 off subst rev = e.instantiatePure off subst rev := by
  cases subst with
  | nil => unfold LkExpr.instantiateFromPure LkExpr.instantiatePure; rfl
  | cons _ _ =>
    induction e generalizing off <;>
      simp [LkExpr.instantiateFromPure, LkExpr.instantiatePure, *]
theorem instantiateFromPure_shortCircuit (e : LkExpr) (start off : Nat) (subst : List LkExpr)
    (rev : Bool) (h : e.structLooseBVarRange ≤ start + off ∨ subst = []) :
    e.instantiateFromPure start off subst rev = e := by
  cases subst with
  | nil => unfold LkExpr.instantiateFromPure; rfl
  | cons _ _ =>
    have hle : e.structLooseBVarRange ≤ start + off := by rcases h with h1 | h0; exact h1; cases h0
    clear h; induction e generalizing off with
    | bvar i =>
      simp only [LkExpr.structLooseBVarRange] at hle
      simp [LkExpr.instantiateFromPure, show i < start + off by omega]
    | fvar _ | mvar _ | sort _ | const _ _ | lit _ => rfl
    | app _ _ ihf iha =>
      simp only [LkExpr.structLooseBVarRange, Nat.max] at hle
      simp only [LkExpr.instantiateFromPure, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
        ihf off (by omega), iha off (by omega)]
    | lam _ _ _ _ iht ihb | forallE _ _ _ _ iht ihb =>
      simp only [LkExpr.structLooseBVarRange, Nat.max] at hle
      simp only [LkExpr.instantiateFromPure, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
        iht off (by omega), ihb (off + 1) (by omega)]
    | letE _ _ _ _ _ iht ihv ihb =>
      simp only [LkExpr.structLooseBVarRange, Nat.max] at hle
      simp only [LkExpr.instantiateFromPure, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
        iht off (by omega), ihv off (by omega), ihb (off + 1) (by omega)]
    | mdata _ _ ih | proj _ _ _ ih =>
      simp only [LkExpr.structLooseBVarRange] at hle
      simp only [LkExpr.instantiateFromPure, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
        ih off hle]
theorem instantiateFromPure_data_shortCircuit (e : LkExpr) (hb : e.BVarRangeBounded)
    (start off : Nat) (subst : List LkExpr) (rev : Bool)
    (h : lkDataLooseBVarRange e.data ≤ start + off ∨ subst = []) :
    e.instantiateFromPure start off subst rev = e := by
  rw [(lkExpr_data_invariant e hb).1] at h
  exact instantiateFromPure_shortCircuit e start off subst rev h
end
/-! ## 2. Pure Substitution, BitVec, & `AllocMap` Helpers -/
local fc_simp_set! wpU := [
  op1_eq_mk, op2_eq_mk, op3_eq_mk,
  wp_let_copy_eq, wp_let_add_eq, wp_let_sub_eq, wp_let_mul_eq, wp_let_and_eq, wp_let_or_eq,
  wp_let_shl_eq, wp_let_lshr_eq, wp_let_cmp_eq, wp_let_zext_eq, wp_let_trunc_eq,
  wp_load, wp_store, wp_jnz, wp_jump, wp_ret,
  OpCode.eq, OpCode.ne, OpCode.ult, OpCode.ule, OpCode.ugt, OpCode.uge,
  vals_nil, vals_cons, Arg.val_var, Arg.val_imm, Blocks.get_here, Blocks.get_there,
  evalBits_eq_beq, evalBits_ne_bne, evalBits_ult_eq, evalBits_ule_eq, evalBits_ugt_eq,
  evalBits_uge_eq, evalBool_eq_beq, evalBool_ne_bne, evalBool_ult_eq, evalBool_ule_eq,
  evalBool_ugt_eq, evalBool_uge_eq, lift1, lift2, liftCmp, shl_three, cast_eq,
  Bool.false_eq_true, Bool.true_eq_false, ite_true, ite_false,
  true_and, and_true, false_implies, true_implies, Option.some.injEq, exists_eq_left',
  decide_eq_true_eq, decide_eq_false_iff_not, beq_iff_eq, bne_iff_ne, ne_eq,
  Bool.not_eq_true, beq_eq_false_iff_ne, bne_eq_false_iff_eq, beq_self_eq_true,
  BitVec.reduceToNat, Nat.reduceMod, Nat.reduceLeDiff
]
private theorem jnz_t {b : Bool} {P Q : Prop} (hb : b = true) (hp : P) :
    (b = true → P) ∧ (b = false → Q) := ⟨fun _ => hp, fun h => (by rw [hb] at h; cases h)⟩
private theorem jnz_f {b : Bool} {P Q : Prop} (hb : b = false) (hq : Q) :
    (b = true → P) ∧ (b = false → Q) := ⟨fun h => (by rw [hb] at h; cases h), fun _ => hq⟩
private theorem jnz_p {P A B : Prop} (hp : P) (ha : A) : (P → A) ∧ (¬P → B) :=
  ⟨fun _ => ha, fun h => absurd hp h⟩
private theorem jnz_np {P A B : Prop} (hp : ¬P) (hb : B) : (P → A) ∧ (¬P → B) :=
  ⟨fun h => absurd h hp, fun _ => hb⟩
private theorem list_isEmpty_false_of_ne {α : Type} {xs : List α} (h : xs ≠ []) :
    xs.isEmpty = false := by cases xs with | nil => exact absurd rfl h | cons _ _ => rfl
private theorem lkInstFromFn_range_sc {start : BitVec 64} {subst : List LkExpr} {rev : BitVec 32}
    {off : Nat} {e : LkExpr} (hb : e.BVarRangeBounded)
    (hle : lkDataLooseBVarRange e.data ≤ start.toNat + off) :
    lkInstFromFn start subst rev off e = e :=
  instantiateFromPure_data_shortCircuit e hb start.toNat off subst (rev != 0#32) (Or.inl hle)
private theorem lkInstFromFn_ctors {start : BitVec 64} {subst : List LkExpr} {rev : BitVec 32}
    {off : Nat} (hne : subst ≠ []) :
    let f := lkInstFromFn start subst rev
    (∀ fn a, f off (.app fn a) = .app (f off fn) (f off a)) ∧
    (∀ nm t b bi, f off (.lam nm t b bi) = .lam nm (f off t) (f (off + 1) b) bi) ∧
    (∀ nm t b bi, f off (.forallE nm t b bi) = .forallE nm (f off t) (f (off + 1) b) bi) ∧
    (∀ nm t v b nd, f off (.letE nm t v b nd) = .letE nm (f off t) (f off v) (f (off + 1) b) nd) ∧
    (∀ md e', f off (.mdata md e') = .mdata md (f off e')) ∧
    (∀ sn i e', f off (.proj sn i e') = .proj sn i (f off e')) := by
  have hem := list_isEmpty_false_of_ne hne
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;>
    (unfold lkInstFromFn; conv => lhs; unfold LkExpr.instantiateFromPure
     simp only [hem, Bool.false_eq_true, ↓reduceIte])
private theorem lkInstFromFn_bvar_lt {start : BitVec 64} {subst : List LkExpr} {rev : BitVec 32}
    {off i idx : Nat} (hne : subst ≠ []) (hle : start.toNat + off ≤ i)
    (hrel : i - (start.toNat + off) < subst.length)
    (hidx : idx = if rev != 0#32 then subst.length - 1 - (i - (start.toNat + off))
                  else i - (start.toNat + off))
    (hidxLt : idx < subst.length) :
    lkInstFromFn start subst rev off (.bvar i) =
      if off = 0 then subst[idx] else subst[idx].liftLooseBVarsPure 0 off := by
  have hem := list_isEmpty_false_of_ne hne; unfold lkInstFromFn LkExpr.instantiateFromPure
  simp only [hem, Bool.false_eq_true, ↓reduceIte, show ¬ (i < start.toNat + off) by omega, hrel,
    ← hidx, list_getD_eq_getElem subst (.bvar 0) hidxLt]
private theorem lkInstFromFn_bvar_ge {start : BitVec 64} {subst : List LkExpr} {rev : BitVec 32}
    {off i : Nat} (hne : subst ≠ []) (hle : start.toNat + off ≤ i)
    (hge : subst.length ≤ i - (start.toNat + off)) :
    lkInstFromFn start subst rev off (.bvar i) = .bvar (i - subst.length) := by
  have hem := list_isEmpty_false_of_ne hne; unfold lkInstFromFn LkExpr.instantiateFromPure
  simp only [hem, Bool.false_eq_true, ↓reduceIte, show ¬ (i < start.toNat + off) by omega,
    show ¬ (i - (start.toNat + off) < subst.length) by omega]
private theorem lkDataLooseBVarRange_lt (w : BitVec 64) : lkDataLooseBVarRange w < 2 ^ 20 := by
  unfold lkDataLooseBVarRange
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; have := w.isLt; omega
private theorem bv64_bvr_ule_eq (e : LkExpr) (c : BitVec 64) :
    (BitVec.ofNat 64 (lkDataLooseBVarRange e.data)).ule c =
      decide (lkDataLooseBVarRange e.data ≤ c.toNat) := by
  have := lkDataLooseBVarRange_lt e.data
  unfold BitVec.ule; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
private theorem bv64_setWidth32_toNat {x : BitVec 64} (hlt : x.toNat < 2 ^ 32) :
    (x.setWidth 32).toNat = x.toNat := by rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt hlt]
private theorem bv64_mul8_any (x : BitVec 64) : x * 8#64 = BitVec.ofNat 64 (8 * x.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, show (8#64 : BitVec 64).toNat = 8 from rfl, BitVec.toNat_ofNat,
    Nat.mul_comm]
private theorem bv64_stack_realloc_arith {cap : BitVec 64}
    (hcapPos : 0 < cap.toNat) (hcapLe : cap.toNat ≤ 0x01000000) :
    (cap <<< (1 : BitVec 64)).toNat = 2 * cap.toNat ∧ (cap <<< (1 : BitVec 64)).ule cap = false ∧
    ((cap <<< (1 : BitVec 64)) * (40 : BitVec 64)).toNat = 40 * (2 * cap.toNat) ∧
    (cap <<< (1 : BitVec 64)) * (40 : BitVec 64) ≠ 0#64 := by
  have hncap : (cap <<< (1 : BitVec 64)).toNat = 2 * cap.toNat := by
    rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, show (1 : BitVec 64).toNat = 1 from rfl,
      Nat.shiftLeft_eq, Nat.mul_comm, Nat.mod_eq_of_lt (by omega)]
  have hsz : ((cap <<< (1 : BitVec 64)) * (40 : BitVec 64)).toNat = 40 * (2 * cap.toNat) := by
    rw [BitVec.toNat_mul, hncap, show (40 : BitVec 64).toNat = 40 from rfl,
      Nat.mul_comm _ 40, Nat.mod_eq_of_lt (by omega)]
  exact ⟨hncap, Bool.eq_false_iff.mpr (by unfold BitVec.ule; rw [hncap]; simp; omega), hsz,
    fun h => by have ht := congrArg BitVec.toNat h; rw [hsz] at ht; simp at ht; omega⟩
private theorem bv64_word_off (stk k : BitVec 64) (j : Nat) :
    stk + (((k * (5 : BitVec 64)) + BitVec.ofNat 64 j) * (8 : BitVec 64)) =
      stk + BitVec.ofNat 64 (8 * (5 * k.toNat + j)) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_ofNat,
    show (5 : BitVec 64).toNat = 5 from rfl, show (8 : BitVec 64).toNat = 8 from rfl]; omega
private theorem bv64_word_off0 (stk k : BitVec 64) :
    stk + ((k * (5 : BitVec 64)) * (8 : BitVec 64)) =
      stk + BitVec.ofNat 64 (8 * (5 * k.toNat)) := by simpa using bv64_word_off stk k 0
private def cacheBaseExt (craw : BitVec 64) (cb : LkRepCacheBuf craw) (ext : AllocMap) :
    AllocMap := if cb.es = craw then ext else AllocMap.erase ext cb.es
private theorem allocMap_erase_insert_self {m : AllocMap} {p : BitVec 64} {v : Nat}
    (hnone : m p = none) : AllocMap.erase (AllocMap.insert m p v) p = m := by
  funext q; unfold AllocMap.erase AllocMap.insert; by_cases hq : q = p <;> simp [hq, hnone]
private theorem cacheBaseExt_insert_pres {craw : BitVec 64} {cb cb' : LkRepCacheBuf craw}
    {ext ext' : AllocMap}
    (h : (cb'.es = cb.es ∧ ext' = ext) ∨ (cb'.es ≠ craw ∧ ext cb'.es = none ∧
      ext' = AllocMap.insert (if cb.es = craw then ext else AllocMap.erase ext cb.es)
        cb'.es cb'.spilledCap)) : cacheBaseExt craw cb' ext' = cacheBaseExt craw cb ext := by
  rcases h with ⟨hes, hext⟩ | ⟨hne, hnone, hext⟩
  · unfold cacheBaseExt; rw [hes, hext]
  · unfold cacheBaseExt; rw [ite_eq_right hne, hext]; refine allocMap_erase_insert_self ?_
    by_cases hc : cb.es = craw
    · rw [ite_eq_left hc]; exact hnone
    · rw [ite_eq_right hc]; unfold AllocMap.erase; by_cases he : cb'.es = cb.es <;> simp [he, hnone]
private theorem cacheBaseExt_stk_some {craw stk : BitVec 64} {cb : LkRepCacheBuf craw}
    {ext ext0 : AllocMap} {crawCap stkCap : Nat} (hne : stk ≠ craw)
    (hbase : cacheBaseExt craw cb ext =
      AllocMap.insert (AllocMap.insert ext0 craw crawCap) stk stkCap) :
    ext stk = some stkCap ∧ cb.es ≠ stk := by
  have hB : (cacheBaseExt craw cb ext) stk = some stkCap := by rw [hbase]; simp [AllocMap.insert]
  unfold cacheBaseExt at hB; by_cases hc : cb.es = craw
  · rw [ite_eq_left hc] at hB; exact ⟨hB, by rw [hc]; exact hne.symm⟩
  · rw [ite_eq_right hc] at hB; unfold AllocMap.erase at hB
    by_cases he : stk = cb.es <;> simp [he] at hB; exact ⟨hB, Ne.symm he⟩
private theorem cacheBaseExt_erase_stk {craw stk : BitVec 64} {cb : LkRepCacheBuf craw}
    {ext ext0 : AllocMap} {crawCap stkCap : Nat} (hne : stk ≠ craw) (hnone0 : ext0 stk = none)
    (hbase : cacheBaseExt craw cb ext =
      AllocMap.insert (AllocMap.insert ext0 craw crawCap) stk stkCap) :
    (cb.es ≠ craw → (AllocMap.erase ext stk) cb.es = ext cb.es) ∧
    cacheBaseExt craw cb (AllocMap.erase ext stk) = AllocMap.insert ext0 craw crawCap := by
  obtain ⟨_, hcbNe⟩ := cacheBaseExt_stk_some hne hbase
  have heraseB := allocMap_erase_insert_self (m := AllocMap.insert ext0 craw crawCap)
    (p := stk) (v := stkCap) (by unfold AllocMap.insert; simp [hne, hnone0])
  refine ⟨fun _ => by unfold AllocMap.erase; simp [hcbNe], ?_⟩; unfold cacheBaseExt at hbase ⊢
  by_cases hc : cb.es = craw
  · rw [ite_eq_left hc] at hbase ⊢; rw [hbase, heraseB]
  · rw [ite_eq_right hc] at hbase ⊢; rw [← heraseB, ← hbase]; funext q; unfold AllocMap.erase
    by_cases h1 : q = cb.es <;> by_cases h2 : q = stk <;> simp [h1, h2]
private theorem cacheBaseExt_realloc_stk {rt pool craw stk np : BitVec 64} {σ : Type}
    {W : LkBaseWorld rt pool σ} {s : σ} {f : Nat → LkExpr → LkExpr} {cb : LkRepCacheBuf craw}
    {ext ext0 : AllocMap} {crawCap stkCap newCap : Nat}
    (hne : stk ≠ craw) (hnone0 : ext0 stk = none) (hwf : cb.Wf ext (W.RealE s) f)
    (hbase : cacheBaseExt craw cb ext =
      AllocMap.insert (AllocMap.insert ext0 craw crawCap) stk stkCap)
    (hnpNone : (AllocMap.erase ext stk) np = none) :
    np ≠ craw ∧ ext0 np = none ∧
    (cb.es ≠ craw → (AllocMap.insert (AllocMap.erase ext stk) np newCap) cb.es = ext cb.es) ∧
    cacheBaseExt craw cb (AllocMap.insert (AllocMap.erase ext stk) np newCap) =
      AllocMap.insert (AllocMap.insert ext0 craw crawCap) np newCap := by
  obtain ⟨hpres, herase⟩ := cacheBaseExt_erase_stk hne hnone0 hbase
  have hcrawSome : (AllocMap.erase ext stk) craw = some crawCap := by
    have h1 : (cacheBaseExt craw cb (AllocMap.erase ext stk)) craw = some crawCap := by
      rw [herase]; simp [AllocMap.insert]
    unfold cacheBaseExt at h1; by_cases hc : cb.es = craw
    · rwa [ite_eq_left hc] at h1
    · rw [ite_eq_right hc] at h1; unfold AllocMap.erase at h1; rwa [ite_eq_right (Ne.symm hc)] at h1
  have hnpCraw : np ≠ craw := fun h => by subst h; rw [hcrawSome] at hnpNone; cases hnpNone
  have hnpCb : cb.es ≠ craw → np ≠ cb.es := fun hneC hEq => by
    subst hEq; have := (hwf.2.2.2.2.2.2.1 hneC).2.2; rw [hpres hneC, this] at hnpNone; cases hnpNone
  have hnpExt0 : ext0 np = none := by
    have h1 : (cacheBaseExt craw cb (AllocMap.erase ext stk)) np = none := by
      unfold cacheBaseExt; by_cases hc : cb.es = craw
      · rw [ite_eq_left hc]; exact hnpNone
      · rw [ite_eq_right hc]; unfold AllocMap.erase; rw [ite_eq_right (hnpCb hc)]; exact hnpNone
    rw [herase] at h1; unfold AllocMap.insert at h1; rwa [ite_eq_right hnpCraw] at h1
  refine ⟨hnpCraw, hnpExt0,
    fun hneC => by unfold AllocMap.insert; rw [ite_eq_right (Ne.symm (hnpCb hneC)), hpres hneC], ?_⟩
  unfold cacheBaseExt at herase ⊢; by_cases hc : cb.es = craw
  · rw [ite_eq_left hc] at herase ⊢; rw [herase]
  · rw [ite_eq_right hc] at herase ⊢; rw [← herase]; funext q
    unfold AllocMap.erase AllocMap.insert
    by_cases h1 : q = cb.es <;> by_cases h2 : q = np <;> simp_all [Ne.symm (hnpCb hc)]
/-! ## 3. 5-Word Stack Memory, Frame Semantics, & Sub-Expression Extractors -/
private structure LkInstFrame where
  mk :: (orig : LkExpr) (origp foff : BitVec 64) (st : Nat) (slot3 slot4 : BitVec 64)
private def LkInstFrame.words (fr : LkInstFrame) : List (BitVec 64) :=
  [fr.origp, fr.foff, BitVec.ofNat 64 fr.st, fr.slot3, fr.slot4]
private def framesWords (frames : List LkInstFrame) : List (BitVec 64) :=
  frames.flatMap LkInstFrame.words
private theorem framesWords_length (frames : List LkInstFrame) :
    (framesWords frames).length = 5 * frames.length := by
  induction frames with
  | nil => rfl
  | cons _ _ ih =>
    simp only [framesWords, List.flatMap_cons, List.length_append, List.length_cons,
      LkInstFrame.words, List.length_nil] at ih ⊢; omega
private theorem framesWords_rev_cons (fr : LkInstFrame) (rest : List LkInstFrame) :
    framesWords (fr :: rest).reverse = framesWords rest.reverse ++ fr.words := by
  rw [List.reverse_cons]; simp [framesWords, List.flatMap_append]
private theorem bytes64_frames_pop {stk : BitVec 64} {fr : LkInstFrame}
    {rest : List LkInstFrame} {tail : List UInt8} :
    bytes stk (bytes64 (framesWords (fr :: rest).reverse) ++ tail) =
      bytes stk (bytes64 (framesWords rest.reverse) ++ (bytes64 fr.words ++ tail)) := by
  rw [framesWords_rev_cons, bytes64_append, List.append_assoc]
private theorem list_set_append_right_local {α : Type} :
    ∀ (a b : List α) (j : Nat) (v : α), (a ++ b).set (a.length + j) v = a ++ b.set j v
  | [], _, _, _ => by simp
  | x :: xs, b, j, v => by
    simp only [List.cons_append, List.length_cons, Nat.succ_add, List.set_cons_succ]
    exact congrArg (x :: ·) (list_set_append_right_local xs b j v)
private theorem stk5_split_top {stk : BitVec 64} {fr : LkInstFrame} {rest : List LkInstFrame}
    {tail : List UInt8} {F : Mem 64 → Prop} {m : Mem 64} (j : Nat) (hj : j < 5)
    (hfit : 40 * (rest.length + 1) + tail.length < 2 ^ 64)
    (hm : (bytes stk (bytes64 (framesWords (fr :: rest).reverse) ++ tail) ⋆ F) m) :
    let ws := framesWords (fr :: rest).reverse; let k := 5 * rest.length + j
    (cell64 (stk + BitVec.ofNat 64 (8 * k)) (fr.words[j]'(by simp [LkInstFrame.words]; omega)) ⋆
      (bytes stk (bytes64 (ws.take k)) ⋆
       bytes (stk + BitVec.ofNat 64 (8 * (k + 1))) (bytes64 (ws.drop (k + 1)) ++ tail) ⋆ F)) m := by
  have hl : (framesWords (fr :: rest).reverse).length = 5 * (rest.length + 1) := by
    rw [framesWords_length, List.length_reverse, List.length_cons]
  have hsp := bytes64_split_word (base := stk) (ws := framesWords (fr :: rest).reverse)
    (tail := tail) (F := F) (k := 5 * rest.length + j) (by omega) (by omega) hm
  have hval : (framesWords (fr :: rest).reverse)[5 * rest.length + j]'(by omega) =
      fr.words[j]'(by simp [LkInstFrame.words]; omega) := by
    simp only [framesWords_rev_cons]
    rw [List.getElem_append_right (by rw [framesWords_length, List.length_reverse]; omega)]
    simp [framesWords_length, List.length_reverse]
  rw [hval] at hsp; dsimp only; fperm hsp
private theorem stk5_load_word {stk p : BitVec 64} {fr : LkInstFrame} {rest : List LkInstFrame}
    {tail : List UInt8} {F : Mem 64 → Prop} {m : Mem 64} {Q : BitVec 64 → Prop}
    (j : Nat) (v : BitVec 64) (hj : j < 5)
    (hv : fr.words[j]'(by simp [LkInstFrame.words]; omega) = v)
    (hfit : 40 * (rest.length + 1) + tail.length < 2 ^ 64)
    (hm : (bytes stk (bytes64 (framesWords (fr :: rest).reverse) ++ tail) ⋆ F) m)
    (haddr : p = stk + BitVec.ofNat 64 (8 * (5 * rest.length + j))) (hk : Q v) :
    ∃ x, loadVal m i64 p = some x ∧ Q x := by
  have hsp := stk5_split_top j hj hfit hm; rw [hv] at hsp; exact load_cell64_step _ hsp haddr hk
private theorem stk5_store_top {stk p v : BitVec 64} {fr fr' : LkInstFrame}
    {rest : List LkInstFrame} {tail : List UInt8} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Mem 64 → Prop} (j : Nat) (hj : j < 5) (hupd : fr.words.set j v = fr'.words)
    (hfit : 40 * (rest.length + 1) + tail.length < 2 ^ 64)
    (hm : (bytes stk (bytes64 (framesWords (fr :: rest).reverse) ++ tail) ⋆ F) m)
    (haddr : p = stk + BitVec.ofNat 64 (8 * (5 * rest.length + j)))
    (hk : ∀ m', (bytes stk (bytes64 (framesWords (fr' :: rest).reverse) ++ tail) ⋆ F) m' → Q m') :
    storeOk m i64 p ∧ Q (storeMem m i64 p v) := by
  have hl : (framesWords (fr :: rest).reverse).length = 5 * (rest.length + 1) := by
    rw [framesWords_length, List.length_reverse, List.length_cons]
  refine store_cell64_step _ v (stk5_split_top j hj hfit hm) haddr fun m' hm' => ?_
  have hmg := bytes64_merge_word (base := stk) (ws := framesWords (fr :: rest).reverse)
    (tail := tail) (F := F) (k := 5 * rest.length + j) (v := v) (by omega) (by omega)
    (by fperm hm')
  rw [show (framesWords (fr :: rest).reverse).set (5 * rest.length + j) v =
      framesWords (fr' :: rest).reverse from by
    rw [framesWords_rev_cons, framesWords_rev_cons,
      show 5 * rest.length = (framesWords rest.reverse).length by
        rw [framesWords_length, List.length_reverse], list_set_append_right_local, hupd]] at hmg
  exact hk m' hmg
private theorem stk5_adv_store2 {stk tm1 v1 v2 : BitVec 64} {fr fr1 fr2 : LkInstFrame}
    {rest : List LkInstFrame} {tail : List UInt8} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Mem 64 → Prop} (j2 : Nat) (hj2 : j2 < 5) (hu1 : fr.words.set 2 v1 = fr1.words)
    (hu2 : fr1.words.set j2 v2 = fr2.words) (hfit : 40 * (rest.length + 1) + tail.length < 2 ^ 64)
    (hm : (bytes stk (bytes64 (framesWords (fr :: rest).reverse) ++ tail) ⋆ F) m)
    (haddr : ∀ j < 5, stk + ((tm1 * (5 : BitVec 64) + BitVec.ofNat 64 j) * (8 : BitVec 64)) =
      stk + BitVec.ofNat 64 (8 * (5 * rest.length + j)))
    (hk : ∀ m', (bytes stk (bytes64 (framesWords (fr2 :: rest).reverse) ++ tail) ⋆ F) m' → Q m') :
    let p1 := stk + (tm1 * (5 : BitVec 64) + (2 : BitVec 64)) * (8 : BitVec 64)
    let p2 := stk + (tm1 * (5 : BitVec 64) + BitVec.ofNat 64 j2) * (8 : BitVec 64)
    storeOk m i64 p1 ∧ storeOk (storeMem m i64 p1 v1) i64 p2 ∧
      Q (storeMem (storeMem m i64 p1 v1) i64 p2 v2) := by
  obtain ⟨o1, m1⟩ := stk5_store_top 2 (by decide) hu1 hfit hm (haddr 2 (by decide)) (fun _ h => h)
  obtain ⟨o2, m2⟩ := stk5_store_top j2 hj2 hu2 hfit m1 (haddr j2 hj2) (fun _ h => h)
  exact ⟨o1, o2, hk _ m2⟩
private theorem bytes_u64_push1_step {stk p : BitVec 64} (x : BitVec 64) {ws : List (BitVec 64)}
    {tail : List UInt8} {F : Mem 64 → Prop} {m : Mem 64} (htail : 8 ≤ tail.length)
    (hfit : 8 * ws.length + tail.length ≤ 2 ^ 64) (hm : (bytes stk (bytes64 ws ++ tail) ⋆ F) m)
    (haddr : p = stk + BitVec.ofNat 64 (8 * ws.length)) :
    storeOk m i64 p ∧
      (bytes stk (bytes64 (ws ++ [x]) ++ tail.drop 8) ⋆ F) (storeMem m i64 p x) := by
  obtain ⟨_, hsp⟩ := bytes_u64_push_split htail hfit hm
  exact store_cell64_step _ x hsp haddr fun _ hm' =>
    bytes_u64_push_merge (by rw [List.length_drop]; omega) hm'
private theorem stk5_push_frame_step {stk top : BitVec 64} (fr : LkInstFrame)
    {frames : List LkInstFrame} {tail : List UInt8} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Mem 64 → Prop} (hflen : frames.length = top.toNat)
    (h40 : 40 ≤ tail.length) (hfit : 40 * frames.length + tail.length ≤ 2 ^ 64)
    (hm : (bytes stk (bytes64 (framesWords frames.reverse) ++ tail) ⋆ F) m)
    (hk : ∀ m', (bytes stk (bytes64 (framesWords (fr :: frames).reverse) ++ tail.drop 40) ⋆ F) m' →
      Q m') :
    let p0 := stk + (top * (5 : BitVec 64)) * (8 : BitVec 64)
    let p1 := stk + (top * (5 : BitVec 64) + (1 : BitVec 64)) * (8 : BitVec 64)
    let p2 := stk + (top * (5 : BitVec 64) + (2 : BitVec 64)) * (8 : BitVec 64)
    let p3 := stk + (top * (5 : BitVec 64) + (3 : BitVec 64)) * (8 : BitVec 64)
    let p4 := stk + (top * (5 : BitVec 64) + (4 : BitVec 64)) * (8 : BitVec 64)
    let m1 := storeMem m i64 p0 fr.origp; let m2 := storeMem m1 i64 p1 fr.foff
    let m3 := storeMem m2 i64 p2 (BitVec.ofNat 64 fr.st); let m4 := storeMem m3 i64 p3 fr.slot3
    storeOk m i64 p0 ∧ storeOk m1 i64 p1 ∧ storeOk m2 i64 p2 ∧
    storeOk m3 i64 p3 ∧ storeOk m4 i64 p4 ∧ Q (storeMem m4 i64 p4 fr.slot4) := by
  have hl : (framesWords frames.reverse).length = 5 * frames.length := by
    rw [framesWords_length, List.length_reverse]
  have hfa : ∀ (k : Nat) (x : List (BitVec 64)), x.length = 5 * frames.length + k →
      stk + (top * (5 : BitVec 64) + BitVec.ofNat 64 k) * (8 : BitVec 64) =
        stk + BitVec.ofNat 64 (8 * x.length) := fun k x hx => by
    rw [hx, hflen]; exact bv64_word_off stk top k
  obtain ⟨o0, m1⟩ := bytes_u64_push1_step (p := stk + (top * (5 : BitVec 64)) * (8 : BitVec 64))
    fr.origp (by omega) (by omega) hm (by rw [hl, hflen]; exact bv64_word_off0 stk top)
  obtain ⟨o1, m2⟩ := bytes_u64_push1_step
    (p := stk + (top * (5 : BitVec 64) + (1 : BitVec 64)) * (8 : BitVec 64)) fr.foff
    (by simp; omega) (by simp [hl]; omega) m1 (hfa 1 _ (by simp [hl]))
  obtain ⟨o2, m3⟩ := bytes_u64_push1_step
    (p := stk + (top * (5 : BitVec 64) + (2 : BitVec 64)) * (8 : BitVec 64)) (BitVec.ofNat 64 fr.st)
    (by simp; omega) (by simp [hl]; omega) m2 (hfa 2 _ (by simp [hl]))
  obtain ⟨o3, m4⟩ := bytes_u64_push1_step
    (p := stk + (top * (5 : BitVec 64) + (3 : BitVec 64)) * (8 : BitVec 64)) fr.slot3
    (by simp; omega) (by simp [hl]; omega) m3 (hfa 3 _ (by simp [hl]))
  obtain ⟨o4, m5⟩ := bytes_u64_push1_step
    (p := stk + (top * (5 : BitVec 64) + (4 : BitVec 64)) * (8 : BitVec 64)) fr.slot4
    (by simp; omega) (by simp [hl]; omega) m4 (hfa 4 _ (by simp [hl]))
  rw [show ((((framesWords frames.reverse ++ [fr.origp]) ++ [fr.foff]) ++
      [BitVec.ofNat 64 fr.st]) ++ [fr.slot3]) ++ [fr.slot4] = framesWords (fr :: frames).reverse
    from by rw [framesWords_rev_cons]; simp [LkInstFrame.words, List.append_assoc],
    List.drop_drop, List.drop_drop, List.drop_drop, List.drop_drop] at m5
  exact ⟨o0, o1, o2, o3, o4, hk _ m5⟩
private def LkInstFrame.expectChild (fr : LkInstFrame) : LkExpr × Nat :=
  match fr.orig with
  | .app fn arg => if fr.st = 0 then (fn, fr.foff.toNat) else (arg, fr.foff.toNat)
  | .lam _ ty b _ | .forallE _ ty b _ =>
    if fr.st = 0 then (ty, fr.foff.toNat) else (b, fr.foff.toNat + 1)
  | .letE _ ty val b _ =>
    if fr.st = 0 then (ty, fr.foff.toNat)
    else if fr.st = 1 then (val, fr.foff.toNat) else (b, fr.foff.toNat + 1)
  | .mdata _ e' | .proj _ _ e' => (e', fr.foff.toNat)
  | e => (e, fr.foff.toNat)
section FramePreds
variable {rt pool : BitVec 64} {σ : Type}
private abbrev LkInstFrame.StWf (W : LkBaseWorld rt pool σ) (f : Nat → LkExpr → LkExpr)
    (s : σ) (fr : LkInstFrame) : Prop :=
  match fr.orig with
  | .app fn _ => fr.st = 0 ∨ (fr.st = 1 ∧ W.RealE s (f fr.foff.toNat fn) fr.slot3)
  | .lam _ ty _ _ | .forallE _ ty _ _ =>
    fr.st = 0 ∨ (fr.st = 1 ∧ W.RealE s (f fr.foff.toNat ty) fr.slot3)
  | .letE _ ty val _ _ =>
    fr.st = 0 ∨ (fr.st = 1 ∧ W.RealE s (f fr.foff.toNat ty) fr.slot3) ∨
    (fr.st = 2 ∧ W.RealE s (f fr.foff.toNat ty) fr.slot3 ∧
      W.RealE s (f fr.foff.toNat val) fr.slot4)
  | .mdata _ _ | .proj _ _ _ => fr.st = 0 | _ => False
private def LkInstFrame.Wf (W : LkBaseWorld rt pool σ) (f : Nat → LkExpr → LkExpr)
    (s : σ) (fr : LkInstFrame) : Prop :=
  W.RealE s fr.orig fr.origp ∧ fr.orig.BVarRangeBounded ∧ fr.StWf W f s
private theorem lkInstFrame_wf_step {W : LkBaseWorld rt pool σ} {f : Nat → LkExpr → LkExpr}
    {s s' : σ} {fr : LkInstFrame} (hst : W.Step s s') (hwf : fr.Wf W f s) : fr.Wf W f s' := by
  rcases fr with ⟨orig, origp, foff, st, s3, s4⟩; rcases hwf with ⟨hr, hb, hm⟩
  refine ⟨W.realE_mono hst hr, hb, ?_⟩
  cases orig with
  | app _ _ | lam _ _ _ _ | forallE _ _ _ _ =>
    rcases hm with h0 | ⟨h1, h3⟩; exact Or.inl h0; exact Or.inr ⟨h1, W.realE_mono hst h3⟩
  | letE _ _ _ _ _ =>
    rcases hm with h0 | ⟨h1, h3⟩ | ⟨h2, h3, h4⟩
    · exact Or.inl h0
    · exact Or.inr (Or.inl ⟨h1, W.realE_mono hst h3⟩)
    · exact Or.inr (Or.inr ⟨h2, W.realE_mono hst h3, W.realE_mono hst h4⟩)
  | _ => exact hm
private def LkInstFramesOk (W : LkBaseWorld rt pool σ) (f : Nat → LkExpr → LkExpr)
    (e0 : LkExpr) (s : σ) : List LkInstFrame → LkExpr → Nat → Prop
  | [], topE, topOff => topE = e0 ∧ topOff = 0
  | fr :: rest, topE, topOff =>
    fr.Wf W f s ∧ fr.expectChild = (topE, topOff) ∧
    LkInstFramesOk W f e0 s rest fr.orig fr.foff.toNat
private theorem lkInstFramesOk_step {W : LkBaseWorld rt pool σ} {f : Nat → LkExpr → LkExpr}
    {e0 : LkExpr} {s s' : σ} {frames : List LkInstFrame} {topE : LkExpr} {topOff : Nat}
    (hst : W.Step s s') (hok : LkInstFramesOk W f e0 s frames topE topOff) :
    LkInstFramesOk W f e0 s' frames topE topOff := by
  induction frames generalizing topE topOff with
  | nil => exact hok
  | cons _ _ ih =>
    rcases hok with ⟨hwf, hexp, hrest⟩; exact ⟨lkInstFrame_wf_step hst hwf, hexp, ih hrest⟩
private theorem lkInstFramesOk_all_wf {W : LkBaseWorld rt pool σ} {f : Nat → LkExpr → LkExpr}
    {e0 : LkExpr} {s : σ} {frames : List LkInstFrame} {topE : LkExpr} {topOff : Nat}
    (hok : LkInstFramesOk W f e0 s frames topE topOff) : ∀ fr ∈ frames, fr.Wf W f s := by
  induction frames generalizing topE topOff with
  | nil => intro _ h; cases h
  | cons _ _ ih => rintro _ hx; exact (List.mem_cons.mp hx).elim (· ▸ hok.1) (ih hok.2.2 _)
private theorem lkInstFrame_wf_slots {W : LkBaseWorld rt pool σ} {f : Nat → LkExpr → LkExpr}
    {s : σ} {fr : LkInstFrame} (hwf : fr.Wf W f s) :
    ((BitVec.ofNat 64 1).ule (BitVec.ofNat 64 fr.st) = true → W.ValidObj s fr.slot3) ∧
    ((BitVec.ofNat 64 2).ule (BitVec.ofNat 64 fr.st) = true → W.ValidObj s fr.slot4) := by
  rcases fr with ⟨orig, _, _, st, _, _⟩; rcases hwf with ⟨_, _, hm⟩; dsimp only at hm ⊢
  cases orig <;> try exact False.elim hm
  all_goals first
    | (rcases hm with rfl; exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩)
    | (rcases hm with rfl | ⟨rfl, h3⟩ | ⟨rfl, h3, h4⟩
       · exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
       · exact ⟨fun _ => W.valid_of_realE h3, fun h => absurd h (by decide)⟩
       · exact ⟨fun _ => W.valid_of_realE h3, fun _ => W.valid_of_realE h4⟩)
    | (rcases hm with rfl | ⟨rfl, h3⟩
       · exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
       · exact ⟨fun _ => W.valid_of_realE h3, fun h => absurd h (by decide)⟩)
private theorem lkInstFramesOk_off_le {W : LkBaseWorld rt pool σ} {f : Nat → LkExpr → LkExpr}
    {e0 : LkExpr} {s : σ} {frames : List LkInstFrame} {topE : LkExpr} {topOff : Nat}
    (hok : LkInstFramesOk W f e0 s frames topE topOff) : topOff ≤ frames.length := by
  induction frames generalizing topE topOff with
  | nil => rcases hok with ⟨_, rfl⟩; exact Nat.zero_le _
  | cons fr rest ih =>
    rcases fr with ⟨orig, _, foff, st, _, _⟩; rcases hok with ⟨_, hexp, hrest⟩
    have hprev := ih hrest; have h2 := congrArg Prod.snd hexp
    dsimp only [LkInstFrame.expectChild] at hprev h2
    have hstep : topOff ≤ foff.toNat + 1 := by
      cases orig <;> dsimp only at h2 <;> try omega
      all_goals split at h2 <;> (try split at h2) <;> simp at h2 <;> omega
    simp only [List.length_cons]; omega
private theorem lkInstFramesOk_topE_bounded {W : LkBaseWorld rt pool σ} {f : Nat → LkExpr → LkExpr}
    {e0 : LkExpr} {s : σ} {frames : List LkInstFrame} {topE : LkExpr} {topOff : Nat}
    (hb0 : e0.BVarRangeBounded) (hok : LkInstFramesOk W f e0 s frames topE topOff) :
    topE.BVarRangeBounded := by
  cases frames with
  | nil => rcases hok with ⟨rfl, _⟩; exact hb0
  | cons fr _ =>
    rcases fr with ⟨orig, _, _, st, _, _⟩; rcases hok with ⟨⟨_, hb, _⟩, hexp, _⟩
    have h1 := congrArg Prod.fst hexp; dsimp only [LkInstFrame.expectChild] at h1
    cases orig <;> dsimp only at h1 <;> try (subst h1; exact hb)
    all_goals split at h1 <;> (try split at h1) <;> dsimp only at h1 <;> subst h1 <;>
      first | exact hb.1 | exact hb.2.1 | exact hb.2.2 | exact hb.2
end FramePreds
private abbrev InstLoopTs : List Ty := [i64, i64, i64, i64, i64, i32, i64, i32]
private abbrev InstDescTs : List Ty := [i64, i64, i64, i64, i32, i64, i32]
private abbrev InstAscTs : List Ty := [i64, i64, i64, i32, i64, i32]
private structure LkInstEnv (Γ : Env) : Prop where
  mk ::
  (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec)
  (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec)
  (hBox : Γ.Has "lk_box" lkBoxSpec) (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
  (hInc : Γ.Has "lk_inc" lkIncSpec) (hDec : Γ.Has "lk_dec" lkDecCoreSpec)
  (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec) (hMkBVar : Γ.Has "lk_expr_mk_bvar" lkExprMkBVarSpec)
  (hBvr : Γ.Has "lk_expr_loose_bvar_range" lkExprLooseBVarRangeSpec)
  (hLift : Γ.Has "lk_expr_lift_loose_bvars" lkExprLiftLooseBVarsSpec)
  (hUnsh : Γ.Has "lk_is_likely_unshared" lkIsLikelyUnsharedSpec)
  (hRepLk : Γ.Has "lk_rep_cache_lookup" lkRepCacheLookupSpec)
  (hRepIns : Γ.Has "lk_rep_cache_insert" lkRepCacheInsertSpec)
  (hRepDes : Γ.Has "lk_rep_cache_destroy" lkRepCacheDestroySpec)
  (hUpdApp : Γ.Has "lk_expr_update_app" lkExprUpdateAppSpec)
  (hUpdLam : Γ.Has "lk_expr_update_lam" (lkExprUpdateBinderSpec 6 29#32))
  (hUpdFor : Γ.Has "lk_expr_update_forall" (lkExprUpdateBinderSpec 7 31#32))
  (hUpdLet : Γ.Has "lk_expr_update_let" lkExprUpdateLetSpec)
  (hUpdMd : Γ.Has "lk_expr_update_mdata" lkExprUpdateMDataSpec)
  (hUpdProj : Γ.Has "lk_expr_update_proj" lkExprUpdateProjSpec)
private structure LkInstLoopSt (σ : Type) (craw : BitVec 64) where
  mk ::
  (cap stk top cur off : BitVec 64) (hasRes : BitVec 32) (res : BitVec 64) (oom : BitVec 32)
  (stW : σ) (ext : AllocMap) (cb : LkRepCacheBuf craw) (stkCap : Nat)
  (frames : List LkInstFrame) (tail : List UInt8) (topE : LkExpr) (topOff : Nat)
private def LkInstLoopSt.proj {σ : Type} {craw : BitVec 64}
    (st : LkInstLoopSt σ craw) : Tup Val InstLoopTs :=
  (st.cap, st.stk, st.top, st.cur, st.off, st.hasRes, st.res, st.oom, ())
private def LkInstLoopSt.meas {σ : Type} {craw : BitVec 64} (st : LkInstLoopSt σ craw) : Nat :=
  (if st.oom = 0#32 then 1 else 0) + lkExprStackWork (st.frames.map fun fr => (fr.orig, fr.st)) +
  (if st.hasRes = 0#32 then lkExprDfsWork st.topE else 0)
section InstPreds
variable {rt pool craw : BitVec 64} {σ : Type} (W : LkBaseWorld rt pool σ)
  (s0 : σ) (ext0 : AllocMap) (crawCap : Nat) (e0 : LkExpr) (f : Nat → LkExpr → LkExpr)
private def LkInstLoopInv (st : LkInstLoopSt σ craw) : Prop :=
  W.Step s0 st.stW ∧ st.stk ≠ 0#64 ∧ st.stk ≠ craw ∧ ext0 st.stk = none ∧
  cacheBaseExt craw st.cb st.ext =
    AllocMap.insert (AllocMap.insert ext0 craw crawCap) st.stk st.stkCap ∧
  st.cb.Wf st.ext (W.RealE st.stW) f ∧ st.frames.length = st.top.toNat ∧
  st.top.toNat ≤ st.cap.toNat ∧ 0 < st.cap.toNat ∧ st.cap.toNat ≤ 0x01000000 ∧
  40 * st.cap.toNat ≤ st.stkCap ∧ st.stkCap < 2 ^ 64 ∧ st.stk.toNat + st.stkCap < 2 ^ 64 ∧
  40 * st.frames.length + st.tail.length = st.stkCap ∧
  (st.oom = 0#32 ∨ (st.oom = 1#32 ∧ ∀ fr ∈ st.frames, fr.Wf W f st.stW)) ∧
  (st.oom = 0#32 → (st.hasRes = 0#32 ∨ st.hasRes = 1#32) ∧
    LkInstFramesOk W f e0 st.stW st.frames st.topE st.topOff ∧
    (st.hasRes = 0#32 → W.RealE st.stW st.topE st.cur ∧ st.off.toNat = st.topOff) ∧
    (st.hasRes = 1#32 → W.RealE st.stW (f st.topOff st.topE) st.res))
private def LkInstLoopMem (F1 : Mem 64 → Prop) (st : LkInstLoopSt σ craw) : Mem 64 → Prop :=
  W.Inv st.stW st.ext ⋆ st.cb.mem ⋆
    bytes st.stk (bytes64 (framesWords st.frames.reverse) ++ st.tail) ⋆ F1
private def LkInstBrkInv (st : LkInstLoopSt σ craw) : Prop :=
  LkInstLoopInv W s0 ext0 crawCap e0 f st ∧
  (st.oom = 0#32 → st.frames = [] ∧ W.RealE st.stW (f 0 e0) st.res)
private abbrev InstContOk (F1 : Mem 64 → Prop) (st : LkInstLoopSt σ craw)
    (K : Cont InstLoopTs) : Prop :=
  ∀ (st' : LkInstLoopSt σ craw) m', st'.meas < st.meas →
    LkInstLoopInv W s0 ext0 crawCap e0 f st' → LkInstLoopMem W F1 st' m' → K st'.proj m'
private abbrev InstDescContOk (F1 : Mem 64 → Prop) (st : LkInstLoopSt σ craw)
    (K : Cont InstDescTs) : Prop :=
  ∀ (st' : LkInstLoopSt σ craw) m', st'.meas < st.meas →
    LkInstLoopInv W s0 ext0 crawCap e0 f st' → LkInstLoopMem W F1 st' m' → st'.off = st.off →
    K (st'.cap, st'.stk, st'.top, st'.cur, st'.hasRes, st'.res, st'.oom, ()) m'
private abbrev InstAscContOk (F1 : Mem 64 → Prop) (st : LkInstLoopSt σ craw)
    (K : Cont InstAscTs) : Prop :=
  ∀ (st' : LkInstLoopSt σ craw) m', st'.meas < st.meas →
    LkInstLoopInv W s0 ext0 crawCap e0 f st' → LkInstLoopMem W F1 st' m' →
    st'.cap = st.cap → st'.stk = st.stk →
    K (st'.top, st'.cur, st'.off, st'.hasRes, st'.res, st'.oom, ()) m'
end InstPreds
private theorem wp_fwd_join {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {b : Tup Val ts → Expr Val Cont rs} {entry : Tup Cont [ts] → Expr Val Cont rs}
    (h : ∀ J : Cont ts, (∀ xs ml, wp Γ Q X (b xs) ml → J xs ml) → wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (.group (sig := [ts]) (fun _ => .cons b .nil) entry) m :=
  wp_join_group (fun xs ml => wp Γ Q X (b xs) ml) (fun _ _ _ hb => hb) h
private abbrev E64 := Expr Val Cont [i64]
private abbrev e0r : E64 := .ret (.imm 0, ())
private def kLet {ts : List Ty} (x : Tup Val ts) : E64 → E64
  | .let_ (ts := ts') _ k => if h : ts' = ts then k (h ▸ x) else e0r | _ => e0r
private def kLoad (x : BitVec 64) : E64 → E64
  | .load (t := t') _ k => if h : t' = i64 then k (h ▸ x) else e0r | _ => e0r
private def kCall {bs : List Ty} (x : Tup Val bs) : E64 → E64
  | .call _ (bs := bs') _ k _ => if h : bs' = bs then k (h ▸ x) else e0r | _ => e0r
private def kJnzT : E64 → E64 | .jnz _ t _ => t | _ => e0r
private def kJnzE : E64 → E64 | .jnz _ _ e => e | _ => e0r
private def kGrpB0 {ts : List Ty} (J : Cont ts) (x : Tup Val ts) : E64 → E64
  | .group (sig := s) b _ => if h : s = [ts] then Blocks.get (h ▸ b (h ▸ (J, ()))) .here x else e0r
  | _ => e0r
private def kGrpE {ts : List Ty} (J : Cont ts) : E64 → E64
  | .group (sig := s) _ e => if h : s = [ts] then e (h ▸ (J, ())) else e0r | _ => e0r
private abbrev kF (e : E64) := e |> kLet (ts := [Ty.bool]) (false, ()) |> kJnzE
private abbrev kL0 (e : E64) := e |> kLet (ts := [i64]) (0#64, ())
section InstExprs
variable (rt e0p start n subst : BitVec 64) (rev : BitVec 32) (craw sraw : BitVec 64)
private def instLoopRoot : E64 :=
  lk_expr_instantiate_from_body Val Cont (rt, e0p, start, n, subst, rev, ())
  |> kGrpE (ts := []) (fun _ _ => True) |> kF |> kCall (bs := [i64]) (0#64, ()) |> kF
  |> kCall (bs := [i64]) (craw, ()) |> kF |> kCall (bs := []) ()
  |> kLet (ts := [i64]) (1280#64, ()) |> kCall (bs := [i64]) (sraw, ()) |> kF
private def instAfterExpr (B : Cont InstLoopTs) (st : Tup Val InstLoopTs) :=
  instLoopRoot rt e0p start n subst rev craw sraw |> kGrpB0 B st
private def instIterExpr (B L : Cont InstLoopTs) (st : Tup Val InstLoopTs) :=
  instLoopRoot rt e0p start n subst rev craw sraw |> kGrpE B |> kGrpB0 L st
private def instDescentExpr (B L Jc : Cont InstLoopTs) (st : Tup Val InstLoopTs) :=
  instIterExpr rt e0p start n subst rev craw sraw B L st
  |> kLet (ts := [Ty.bool]) (true, ()) |> kJnzT |> kGrpE Jc
  |> kLet (ts := [Ty.bool]) (true, ()) |> kJnzT
private def instDescentTagBody (B L Jc : Cont InstLoopTs) (Jd3 : Cont InstDescTs)
    (s1 : BitVec 64) (tag : BitVec 32) (st : Tup Val InstLoopTs) :=
  instDescentExpr rt e0p start n subst rev craw sraw B L Jc st
  |> kGrpB0 (ts := [i64]) (fun _ _ => True) (s1, ())
  |> kGrpE (ts := InstDescTs) (fun _ _ => True) |> kCall (bs := [i64]) (0#64, ()) |> kF
  |> kGrpB0 (ts := [i64]) (fun _ _ => True) (0#64, ())
  |> kGrpE (ts := InstDescTs) (fun _ _ => True) |> kF
  |> kCall (bs := [i32]) (tag, ()) |> kGrpE Jd3 |> kLet (ts := [Ty.bool]) (true, ())
private def instAscentExpr (B L Jc : Cont InstLoopTs) (st : Tup Val InstLoopTs) :=
  instIterExpr rt e0p start n subst rev craw sraw B L st
  |> kLet (ts := [Ty.bool]) (true, ()) |> kJnzT |> kGrpE Jc
  |> kLet (ts := [Ty.bool]) (true, ()) |> kJnzE
private def instAscentTailExpr (B L Jc : Cont InstLoopTs) (Ja1 : Cont InstAscTs)
    (origp foff fst : BitVec 64) (tag : BitVec 32) (st : Tup Val InstLoopTs) :=
  let tm1 := st.snd.snd.fst - (1 : BitVec 64)
  instAscentExpr rt e0p start n subst rev craw sraw B L Jc st |> kF
  |> kLet (ts := [i64]) (tm1, ()) |> kLet (ts := [i64]) (tm1 * (5 : BitVec 64), ())
  |> kL0 |> kL0 |> kLoad origp |> kL0 |> kL0 |> kL0 |> kLoad foff |> kL0 |> kL0 |> kL0 |> kLoad fst
  |> kCall (bs := [i32]) (tag, ()) |> kGrpE (ts := InstAscTs) (fun _ _ => True)
  |> kF |> kGrpE Ja1 |> kGrpE (ts := []) (fun _ _ => True) |> kF |> kF
end InstExprs
/-! ## 4. Loop Transition Lemmas & Shared Factored Helpers -/
section InstLoopHelpers
variable {Γ : Env} {rt pool e0p start n subst craw sraw : BitVec 64} {rev : BitVec 32} {σ : Type}
  {W : LkBaseWorld rt pool σ} {s0 : σ} {ext0 : AllocMap} {crawCap : Nat} {e0 : LkExpr}
  {F1 : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
private theorem region_craw_rejoin {A F : Mem 64 → Prop} {m : Mem 64}
    (hle : 408 ≤ crawCap) (hlt : crawCap < 2 ^ 64)
    (hm : (A ⋆ region craw 408 ⋆ (region (craw + 408#64) (crawCap - 408) ⋆ F)) m) :
    (A ⋆ region craw crawCap ⋆ F) m := by
  rw [region_split_at (p := craw) (a := 408) (b := crawCap) hle (by omega)]; fperm hm
private theorem lkInstLoopInv_set_oom {f : Nat → LkExpr → LkExpr} {st : LkInstLoopSt σ craw}
    {sw' : σ} {res' : BitVec 64} (hinv : LkInstLoopInv W s0 ext0 crawCap e0 f st)
    (hstep : W.Step st.stW sw') :
    LkInstLoopInv W s0 ext0 crawCap e0 f { st with res := res', oom := 1#32, stW := sw' } := by
  rcases hinv with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, hoom, hok⟩
  have hfrs : ∀ fr ∈ st.frames, fr.Wf W f sw' := fun fr hfr =>
    lkInstFrame_wf_step hstep (hoom.elim (fun h => lkInstFramesOk_all_wf (hok h).2.1 fr hfr)
      fun h => h.2 fr hfr)
  exact ⟨W.step_trans h0 hstep, h1, h2, h3, h4, lkRepCacheBuf_wf_step W hstep (fun _ => rfl) h5,
    h6, h7, h8, h9, h10, h11, h12, h13, Or.inr ⟨rfl, hfrs⟩, fun h => by cases h⟩
private theorem lkInstLoopInv_set_res {f : Nat → LkExpr → LkExpr} {st : LkInstLoopSt σ craw}
    {sw' : σ} {res' : BitVec 64} (hinv : LkInstLoopInv W s0 ext0 crawCap e0 f st)
    (hoom0 : st.oom = 0#32) (hstep : W.Step st.stW sw')
    (hres : W.RealE sw' (f st.topOff st.topE) res') :
    LkInstLoopInv W s0 ext0 crawCap e0 f { st with hasRes := 1#32, res := res', stW := sw' } := by
  rcases hinv with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, _, hok⟩
  obtain ⟨_, hfrs, _, _⟩ := hok hoom0
  exact ⟨W.step_trans h0 hstep, h1, h2, h3, h4, lkRepCacheBuf_wf_step W hstep (fun _ => rfl) h5,
    h6, h7, h8, h9, h10, h11, h12, h13, Or.inl hoom0,
    fun _ => ⟨Or.inr rfl, lkInstFramesOk_step hstep hfrs, (fun h => by cases h), fun _ => hres⟩⟩
private theorem lkInstLoopInv_advance {f : Nat → LkExpr → LkExpr} {st : LkInstLoopSt σ craw}
    {fr fr' : LkInstFrame} {rest : List LkInstFrame} {ch : LkExpr} {chp off' : BitVec 64}
    (hinv : LkInstLoopInv W s0 ext0 crawCap e0 f st) (hfrEq : st.frames = fr :: rest)
    (hoom0 : st.oom = 0#32) (horigEq : fr'.orig = fr.orig) (hfoffEq : fr'.foff = fr.foff)
    (hfrWf' : fr'.Wf W f st.stW) (hexp' : fr'.expectChild = (ch, off'.toNat))
    (hchR : W.RealE st.stW ch chp) :
    LkInstLoopInv W s0 ext0 crawCap e0 f { st with
      cur := chp, off := off', hasRes := 0#32, res := 0#64, frames := fr' :: rest,
      topE := ch, topOff := off'.toNat } := by
  rcases hinv with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, _, hok⟩
  obtain ⟨_, hfrs, _, _⟩ := hok hoom0; rw [hfrEq] at hfrs h6 h13; rcases hfrs with ⟨_, _, hrest⟩
  exact ⟨h0, h1, h2, h3, h4, h5, by simpa using h6, h7, h8, h9, h10, h11, h12, by simpa using h13,
    Or.inl hoom0, fun _ => ⟨Or.inl rfl, ⟨hfrWf', hexp', horigEq ▸ hfoffEq ▸ hrest⟩,
      fun _ => ⟨hchR, rfl⟩, (fun h => by cases h)⟩⟩
private theorem lkInst_pop_arith {tp : BitVec 64} {fr : LkInstFrame} {rest : List LkInstFrame}
    {tl : List UInt8} {cap : Nat} (hfl : rest.length + 1 = tp.toNat)
    (htl : 40 * (rest.length + 1) + tl.length = cap) :
    (tp - 1#64).toNat = rest.length ∧
    40 * rest.length + (bytes64 fr.words ++ tl).length = cap := by
  refine ⟨by rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1 ≤ _; omega),
    show (1#64 : BitVec 64).toNat = 1 from rfl]; omega, ?_⟩
  rw [List.length_append, bytes64_length]
  simp only [LkInstFrame.words, List.length_cons, List.length_nil]; omega
private theorem lkInstLoopInv_pop_oom {f : Nat → LkExpr → LkExpr} {st : LkInstLoopSt σ craw}
    {fr : LkInstFrame} {rest : List LkInstFrame} {sw' : σ}
    (hinv : LkInstLoopInv W s0 ext0 crawCap e0 f st) (hfrEq : st.frames = fr :: rest)
    (hstep : W.Step st.stW sw') :
    LkInstLoopInv W s0 ext0 crawCap e0 f { st with
      top := st.top - 1#64, oom := 1#32, stW := sw',
      frames := rest, tail := bytes64 fr.words ++ st.tail } := by
  rcases hinv with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, hoom, hok⟩
  have hfrs : ∀ x ∈ rest, x.Wf W f sw' := fun x hx => by
    have hx' : x ∈ st.frames := hfrEq ▸ List.mem_cons_of_mem _ hx
    exact lkInstFrame_wf_step hstep
      (hoom.elim (fun h => lkInstFramesOk_all_wf (hok h).2.1 x hx') fun h => h.2 x hx')
  rw [hfrEq, List.length_cons] at h6 h13; obtain ⟨hsub, hpop⟩ := lkInst_pop_arith h6 h13
  exact ⟨W.step_trans h0 hstep, h1, h2, h3, h4, lkRepCacheBuf_wf_step W hstep (fun _ => rfl) h5,
    hsub.symm, by dsimp only; omega, h8, h9, h10, h11, h12, hpop, Or.inr ⟨rfl, hfrs⟩,
    fun h => by cases h⟩
private theorem lkInstLoopInv_pop_ok {f : Nat → LkExpr → LkExpr} {st : LkInstLoopSt σ craw}
    {fr : LkInstFrame} {rest : List LkInstFrame}
    {sw' : σ} {ext' : AllocMap} {cb' : LkRepCacheBuf craw} {out : BitVec 64}
    (hinv : LkInstLoopInv W s0 ext0 crawCap e0 f st) (hfrEq : st.frames = fr :: rest)
    (hoom0 : st.oom = 0#32) (hstep : W.Step st.stW sw')
    (hbase' : cacheBaseExt craw cb' ext' = cacheBaseExt craw st.cb st.ext)
    (hcbWf' : cb'.Wf ext' (W.RealE sw') f) (hout : W.RealE sw' (f fr.foff.toNat fr.orig) out) :
    LkInstLoopInv W s0 ext0 crawCap e0 f { st with
      top := st.top - 1#64, hasRes := 1#32, res := out, stW := sw', ext := ext', cb := cb',
      frames := rest, tail := bytes64 fr.words ++ st.tail,
      topE := fr.orig, topOff := fr.foff.toNat } := by
  rcases hinv with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, _, hok⟩
  obtain ⟨_, hfrs, _, _⟩ := hok hoom0; rw [hfrEq] at hfrs; rcases hfrs with ⟨_, _, hrest⟩
  rw [hfrEq, List.length_cons] at h6 h13; obtain ⟨hsub, hpop⟩ := lkInst_pop_arith h6 h13
  exact ⟨W.step_trans h0 hstep, h1, h2, h3, hbase'.trans h4, hcbWf', hsub.symm,
    by dsimp only; omega, h8, h9, h10, h11, h12, hpop, Or.inl hoom0,
    fun _ => ⟨Or.inr rfl, lkInstFramesOk_step hstep hrest, (fun h => by cases h), fun _ => hout⟩⟩
private theorem lkInst_push_work_lt (e ch : LkExpr)
    (hch : match e with
      | .app fn _ => ch = fn | .lam _ ty _ _ | .forallE _ ty _ _ | .letE _ ty _ _ _ => ch = ty
      | .mdata _ e' | .proj _ _ e' => ch = e' | _ => False) :
    lkExprFrameWork e 0 + lkExprDfsWork ch < lkExprDfsWork e := by
  cases e with
  | app _ _ | lam _ _ _ _ | forallE _ _ _ _ | letE _ _ _ _ _ | mdata _ _ | proj _ _ _ =>
    dsimp only at hch; subst hch; simp only [lkExprFrameWork, lkExprDfsWork]; omega
  | _ => exact False.elim hch
private theorem mk_bvar_box_eq (ops : LkExprWorldOps W) {s : σ} {ext : AllocMap}
    {i : Nat} {v : BitVec 64} {F : Mem 64 → Prop} {m : Mem 64} {Q' : Post [i64]}
    (hv : v = BitVec.ofNat 64 i) (hi : i < lkExprMaxBvr) (hm : (W.Inv s ext ⋆ F) m)
    (hQ : ∀ r s' m', W.Step s s' → (W.Inv s' ext ⋆ F) m' →
      (r = 0#64 ∨ (r ≠ 0#64 ∧ W.RealE s' (.bvar i) r)) → Q' (r, ()) m') :
    lkExprMkBVarSpec (rt, lkBox v, ()) m Q' X := by subst hv; exact ops.mk_bvar_ok hi hm hQ
private abbrev wasSharedExpr (origp : BitVec 64) (Jws : Cont [i32]) : Expr Val Cont [i64] :=
  .call "lk_is_likely_unshared" (as := [i64]) (bs := [i32]) (.var origp, ()) fun p =>
    .let_ { sig := [i32, i32], code := .cmp .eq i32 .bool (by decide),
            args := (.var p.fst, .imm 0, ()) } fun p1 =>
      .jnz (.var p1.fst) (.jump Jws (.imm 1, ())) (.jump Jws (.imm 0, ()))
private theorem lk_inst_was_shared_join (env : LkInstEnv Γ) (ops : LkExprWorldOps W)
    {s1 : σ} {ext1 : AllocMap} {e : LkExpr} {ep : BitVec 64} {F : Mem 64 → Prop} {m : Mem 64}
    {body : Tup Val [i32] → Expr Val Cont [i64]} (he : W.RealE s1 e ep) (hm : (W.Inv s1 ext1 ⋆ F) m)
    (hbody : ∀ ws : BitVec 32, wp Γ Q X (body (ws, ())) m) :
    wp Γ Q X (.group (sig := [[i32]]) (fun _ => .cons body .nil)
      fun Jws => wasSharedExpr ep Jws.fst) m :=
  wp_join_state1 (t := i32) (α := BitVec 32) id (fun _ ml => m = ml)
    (fun _ ws _ h => h ▸ hbody ws) fun Jws hJws => by
      apply wp_call_of_spec; apply env.hUnsh; dsimp only [vals, Arg.val]
      refine ops.expr_is_unshared_ok he hm fun b hb => ?_; fsimp [wpU]
      rcases hb with rfl | rfl
      · exact jnz_p rfl (hJws 1#32 m rfl)
      · exact jnz_np (by decide) (hJws 0#32 m rfl)
/-! ## 5. OOM Cleanup & Final Teardown Helper (`lk_inst_after_loop_wp`) -/
private theorem lk_inst_oom_dec_slot_wp (env : LkInstEnv Γ) {st : LkInstLoopSt σ craw}
    {fr : LkInstFrame} {rest : List LkInstFrame} {tl : List UInt8} {sw : σ} {tp : BitVec 64}
    {m1 : Mem 64} {J : Cont []} (j : Nat) (v : BitVec 64) (thr : Nat) (hj : j < 5)
    (hv : fr.words[j]'(by simp [LkInstFrame.words]; omega) = v)
    (hvOk : (BitVec.ofNat 64 thr).ule (BitVec.ofNat 64 fr.st) = true → W.ValidObj sw v)
    (hsw : W.Step st.stW sw)
    (htpSub : (tp - 1#64).toNat = rest.length) (hfitL : 40 * (rest.length + 1) + tl.length < 2 ^ 64)
    (hm1 : (W.Inv sw st.ext ⋆ st.cb.mem ⋆
      bytes st.stk (bytes64 (framesWords (fr :: rest).reverse) ++ tl) ⋆ F1) m1)
    (hJ : ∀ sw' m', W.Step st.stW sw' ∧ (W.Inv sw' st.ext ⋆ st.cb.mem ⋆
      bytes st.stk (bytes64 (framesWords (fr :: rest).reverse) ++ tl) ⋆ F1) m' → J () m') :
    wp Γ Q X
      (.let_ { sig := [i64, i64], code := .cmp .uge i64 .bool (by decide),
               args := (.var (BitVec.ofNat 64 fr.st), .imm thr, ()) } fun p1 =>
        .jnz (.var p1.fst)
          (.let_ { sig := [i64, i64], code := .add i64,
                   args := (.var ((tp - 1#64) * 5#64), .imm j, ()) } fun p2 =>
            .let_ { sig := [i64, i64], code := .mul i64, args := (.var p2.fst, .imm 8, ()) }
              fun p3 =>
              .let_ { sig := [i64, i64], code := .add i64, args := (.var st.stk, .var p3.fst, ()) }
                fun p4 => .load i64 (.var p4.fst) fun ld =>
                  .call "lk_dec" (as := [i64, i64]) (bs := [i32]) (.var rt, .var ld, ())
                    fun _ => .jump J ()) (.jump J ())) m1 := by
  fsimp [wpU]; by_cases hge : (BitVec.ofNat 64 thr).ule (BitVec.ofNat 64 fr.st) = true
  · refine jnz_t hge ?_
    have haddr := bv64_word_off st.stk (tp - 1#64) j; rw [htpSub] at haddr
    refine stk5_load_word j v hj hv hfitL (by fperm hm1 :
      (bytes st.stk _ ⋆ (W.Inv sw st.ext ⋆ st.cb.mem ⋆ F1)) m1) haddr ?_
    apply wp_call_of_spec; apply env.hDec; dsimp only [vals, Arg.val]
    exact W.dec_ok (hvOk hge)
      (by fperm hm1 : (W.Inv sw st.ext ⋆ (st.cb.mem ⋆ bytes st.stk _ ⋆ F1)) m1)
      fun _ sw' m' hstep hm' => hJ sw' m' ⟨W.step_trans hsw hstep, by fperm hm'⟩
  · exact jnz_f (Bool.eq_false_iff.mpr hge) (hJ sw m1 ⟨hsw, hm1⟩)
private theorem lk_inst_after_loop_wp (env : LkInstEnv Γ) (ops : LkExprWorldOps W)
    {substExprs : List LkExpr} {F : Mem 64 → Prop} {B : Cont InstLoopTs}
    {st : LkInstLoopSt σ craw} {m : Mem 64}
    (hcraw0 : craw ≠ 0#64) (hcrawNone : ext0 craw = none)
    (hcrawLe : 408 ≤ crawCap) (hcrawLt : crawCap < 2 ^ 64)
    (hQ0 : ∀ (r : BitVec 64) (s' : σ) (m' : Mem 64), W.Step s0 s' → (W.Inv s' ext0 ⋆ F) m' →
      (r = 0#64 ∨ (r ≠ 0#64 ∧ W.RealE s' (lkInstFromFn start substExprs rev 0 e0) r)) →
      Q (r, ()) m')
    (hbrk : LkInstBrkInv W s0 ext0 crawCap e0 (lkInstFromFn start substExprs rev) st)
    (hm : LkInstLoopMem W (region (craw + 408#64) (crawCap - 408) ⋆ F) st m) :
    wp Γ Q X (instAfterExpr rt e0p start n subst rev craw sraw B st.proj) m := by
  rcases hbrk with ⟨⟨hstep0, hstk0, hstkCraw, hstkNone, hbase, hcbWf, hflen, htopLe,
    _, hcapLe, _, hstkCapLt, _, htotLen, hoomOr, _⟩, hokDone⟩
  let F2 := region (craw + 408#64) (crawCap - 408) ⋆ F; let f := lkInstFromFn start substExprs rev
  dsimp only [instAfterExpr, instLoopRoot, kF, kLet, kCall, kJnzE, kGrpB0, kGrpE,
    lk_expr_instantiate_from_body, Blocks.get, LkInstLoopSt.proj]
  refine wp_join_state (ts := [i64, i64])
    (α := BitVec 64 × BitVec 64 × σ × List LkInstFrame × List UInt8) (fun a => (a.1, a.2.1, ()))
    (fun a m1 => let (_, res', sw', frs', tl') := a
      W.Step st.stW sw' ∧ 40 * frs'.length + tl'.length = st.stkCap ∧
      (res' = 0#64 ∨ (res' ≠ 0#64 ∧ W.RealE sw' (f 0 e0) res')) ∧
      (W.Inv sw' st.ext ⋆ st.cb.mem ⋆
        bytes st.stk (bytes64 (framesWords frs'.reverse) ++ tl') ⋆ F2) m1) ?_ ?_
  · rintro _Jd ⟨_, res', sw', frs', tl'⟩ m1 ⟨hsw', hlen', hres', hm1⟩; dsimp only [Blocks.get]
    obtain ⟨hstkSome, _⟩ := cacheBaseExt_stk_some hstkCraw hbase
    obtain ⟨hcbPres, heraseBase⟩ := cacheBaseExt_erase_stk hstkCraw hstkNone hbase
    have hbsLen : (bytes64 (framesWords frs'.reverse) ++ tl').length = st.stkCap := by
      rw [List.length_append, bytes64_length, framesWords_length, List.length_reverse]; omega
    apply wp_call_of_spec; apply env.hFree; dsimp only [vals, Arg.val]
    refine W.free_ok hstk0 hstkSome
      (bytes_to_region_sep (A := W.Inv sw' st.ext) (B := st.cb.mem ⋆ F2) hbsLen
        (by fperm hm1)) fun m2 hm2 => ?_
    apply wp_call_of_spec; apply env.hRepDes; dsimp only [vals, Arg.val]
    refine ops.rep_cache_destroy_ok (F := F2) (lkRepCacheBuf_wf_step W hsw' hcbPres hcbWf)
      (by fperm hm2 : (W.Inv sw' _ ⋆ st.cb.mem ⋆ F2) m2) fun s3 m3 hst23 hm3 => ?_
    rw [show (if st.cb.es = craw then AllocMap.erase st.ext st.stk
        else AllocMap.erase (AllocMap.erase st.ext st.stk) st.cb.es) =
        AllocMap.insert ext0 craw crawCap from heraseBase] at hm3
    apply wp_call_of_spec; apply env.hFree; dsimp only [vals, Arg.val]
    refine W.free_ok hcraw0 (by simp [AllocMap.insert]) (region_craw_rejoin hcrawLe hcrawLt hm3)
      fun m4 hm4 => ?_
    rw [allocMap_erase_insert_self hcrawNone] at hm4
    refine hQ0 res' s3 m4 (W.step_trans (W.step_trans hstep0 hsw') hst23) hm4 ?_
    rcases hres' with rfl | ⟨hne, hr⟩; exact Or.inl rfl; exact Or.inr ⟨hne, W.realE_mono hst23 hr⟩
  · intro Jd hJd; rcases hoomOr with hoom0 | ⟨hoom1, hfrWf⟩
    · rw [hoom0]
      have hJ := hJd (st.top, st.res, st.stW, st.frames, st.tail) m ⟨W.step_refl _, htotLen,
        by by_cases h : st.res = 0#64; exact Or.inl h; exact Or.inr ⟨h, (hokDone hoom0).2⟩, hm⟩
      sym => fsteps; tactic => exact hJ
    · rw [hoom1]; sym =>
        fsteps_nogrp
        ftactic =>
          refine wp_while_record (ts := [i64])
            (α := BitVec 64 × σ × List LkInstFrame × List UInt8)
            (fun a => (a.1, ())) (fun a => a.2.2.1.length)
            (fun a => let (tp, sw, frs, tl) := a
              W.Step st.stW sw ∧ frs.length = tp.toNat ∧ tp.toNat ≤ 0x01000000 ∧
              40 * frs.length + tl.length = st.stkCap ∧ ∀ fr ∈ frs, fr.Wf W f st.stW)
            (fun a => let (_, sw, frs, tl) := a
              W.Inv sw st.ext ⋆ st.cb.mem ⋆
                bytes st.stk (bytes64 (framesWords frs.reverse) ++ tl) ⋆ F2) emp
            (fun _L hL => hL (st.top, st.stW, st.frames, st.tail) m
              ⟨W.step_refl _, hflen, by omega, htotLen, hfrWf⟩ (by rw [sep_emp]; exact hm))
            fun _L ⟨tp, sw, frs, tl⟩ m1 ⟨hsw, hfl, htpLe, htlLen, hfrsWf⟩ hm1 ih => ?_
          rw [sep_emp] at hm1; dsimp only [Blocks.get] at hm1 ⊢
          cases frs with
          | nil =>
            have htp0 : tp = 0#64 := BitVec.eq_of_toNat_eq (by
              simp only [List.length_nil] at hfl; change tp.toNat = 0; omega)
            subst htp0; have hJ := hJd (0#64, 0#64, sw, [], tl) m1 ⟨hsw, htlLen, Or.inl rfl, hm1⟩
            sym => fsteps; tactic => exact hJ
          | cons fr rest =>
            simp only [List.length_cons] at hfl htlLen
            obtain ⟨htpSub, htlPop⟩ := lkInst_pop_arith (fr := fr) hfl htlLen
            have hgt : (0#64 : BitVec 64).ult tp = true := by unfold BitVec.ult; simp; omega
            have hfitL : 40 * (rest.length + 1) + tl.length < 2 ^ 64 := by omega
            have haddr2 := bv64_word_off st.stk (tp - 1#64) 2; rw [htpSub] at haddr2
            have hslots := lkInstFrame_wf_slots (hfrsWf fr List.mem_cons_self)
            sym =>
              fsteps_nogrp
              ftactic =>
                refine stk5_load_word 2 (BitVec.ofNat 64 fr.st) (by decide) rfl hfitL
                  (by fperm hm1 : (bytes st.stk _ ⋆ (W.Inv sw st.ext ⋆ st.cb.mem ⋆ F2))
                    m1) haddr2 ?_
                let Pdec : σ → Mem 64 → Prop := fun swk mk => W.Step st.stW swk ∧
                  (W.Inv swk st.ext ⋆ st.cb.mem ⋆
                    bytes st.stk (bytes64 (framesWords (fr :: rest).reverse) ++ tl) ⋆ F2) mk
                refine wp_join_state0 Pdec ?_ fun _ hJ1 => lk_inst_oom_dec_slot_wp (F1 := F2)
                  env 3 fr.slot3 1 (by decide) rfl (fun h => W.valid_mono hsw (hslots.1 h))
                  hsw htpSub hfitL hm1 hJ1
                rintro _ sw2 m2 ⟨hsw2, hm2⟩; dsimp only [Blocks.get]
                refine wp_join_state0 Pdec ?_ fun _ hJ2 => lk_inst_oom_dec_slot_wp (F1 := F2)
                  env 4 fr.slot4 2 (by decide) rfl (fun h => W.valid_mono hsw2 (hslots.2 h))
                  hsw2 htpSub hfitL hm2 hJ2
                rintro _ sw3 m3 ⟨hsw3, hm3⟩; rw [bytes64_frames_pop] at hm3
                exact ih (tp - 1#64, sw3, rest, bytes64 fr.words ++ tl) m3 (by simp)
                  ⟨hsw3, htpSub.symm, by omega, htlPop,
                    fun x hx => hfrsWf x (List.mem_cons_of_mem _ hx)⟩
                  (by rw [sep_emp]; exact hm3)
/-! ## 6. Descent Helpers (`bvar`, `push`, and `lk_inst_descent_wp`) -/
private theorem lk_inst_inc_res_wp (env : LkInstEnv Γ) {f : Nat → LkExpr → LkExpr}
    {st : LkInstLoopSt σ craw} {p : BitVec 64} {m : Mem 64} {J : Cont InstDescTs}
    (hinv : LkInstLoopInv W s0 ext0 crawCap e0 f st) (hoom0 : st.oom = 0#32)
    (hhr0 : st.hasRes = 0#32) (hp : W.RealE st.stW (f st.topOff st.topE) p)
    (hm : (W.Inv st.stW st.ext ⋆ (st.cb.mem ⋆
      bytes st.stk (bytes64 (framesWords st.frames.reverse) ++ st.tail) ⋆ F1)) m)
    (hJ : InstDescContOk W s0 ext0 crawCap e0 f F1 st J) :
    wp Γ Q X (.call "lk_inc" (as := [i64]) (bs := []) (.var p, ()) fun _ =>
      .jump J (.var st.cap, .var st.stk, .var st.top, .var st.cur, .imm 1, .var p, .var st.oom,
        ())) m := by
  unfold InstDescContOk LkInstLoopMem at hJ
  apply wp_call_of_spec; apply env.hInc; dsimp only [vals, Arg.val]
  refine W.inc_ok (W.valid_of_realE hp) hm fun sw' m1 hst1 hm1 =>
    hJ { st with hasRes := 1#32, res := p, stW := sw' } m1
    (by dsimp only [LkInstLoopSt.meas]; rw [hoom0, hhr0]
        have := lkExprDfsWork_ge2 st.topE; simp; omega)
    (lkInstLoopInv_set_res hinv hoom0 hst1 (W.realE_mono hst1 hp)) (by fperm hm1) rfl
private theorem lk_inst_descent_bvar_wp (env : LkInstEnv Γ) (ops : LkExprWorldOps W)
    {substExprs : List LkExpr} {substPtrs : List (BitVec 64)} {F2 : Mem 64 → Prop} {i : Nat}
    {B L Jc : Cont InstLoopTs} {Jd3 : Cont InstDescTs} {s1 : BitVec 64}
    {st : LkInstLoopSt σ craw} {m : Mem 64}
    (hsubR : LkExprListRealBvr W s0 substExprs substPtrs)
    (hnLen : substExprs.length = n.toNat) (hne : substExprs ≠ [])
    (hinv : LkInstLoopInv W s0 ext0 crawCap e0 (lkInstFromFn start substExprs rev) st)
    (hoom0 : st.oom = 0#32) (hhr0 : st.hasRes = 0#32) (he : st.topE = .bvar i)
    (hs1Eq : s1.toNat = start.toNat + st.off.toNat) (hleI : start.toNat + st.off.toNat ≤ i)
    (hm : LkInstLoopMem W (array64 subst substPtrs ⋆ F2) st m)
    (hJd3 : InstDescContOk W s0 ext0 crawCap e0 (lkInstFromFn start substExprs rev)
      (array64 subst substPtrs ⋆ F2) st Jd3) :
    wp Γ Q X (instDescentTagBody rt e0p start n subst rev craw sraw B L Jc Jd3 s1
      (lkExprTag st.topE) st.proj |> kJnzT) m := by
  let f := lkInstFromFn start substExprs rev; let F1 := array64 subst substPtrs ⋆ F2
  have hstep0 := hinv.1
  obtain ⟨hcurReal, hoffEq⟩ := (hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hoom0).2.2.1 hhr0
  rw [he] at hcurReal; unfold LkInstLoopMem at hm; unfold InstDescContOk LkInstLoopMem at hJd3
  have hm_w : (W.Inv st.stW st.ext ⋆
      (st.cb.mem ⋆ bytes st.stk (bytes64 (framesWords st.frames.reverse) ++ st.tail) ⋆ F1)) m := by
    dsimp only [F1]; fperm hm
  have hlenPtr : substPtrs.length = substExprs.length := (lkExprListRealBvr_length hsubR).symm
  dsimp only [instDescentTagBody, instDescentExpr, instIterExpr, instLoopRoot, kF, kLet, kCall,
    kJnzT, kJnzE, kGrpB0, kGrpE, lk_expr_instantiate_from_body, Blocks.get, LkInstLoopSt.proj]
  apply wp_call_of_spec; apply env.hGet; dsimp only [vals, Arg.val]
  refine ops.expr_bvar_idx_ok hcurReal hm_w fun ip _ hunb hiLt => ?_; fsimp [wpU]
  refine wp_join_state1 (t := i64) (α := BitVec 64 × σ) Prod.fst
    (fun p m1 => W.Step st.stW p.2 ∧
      (W.Inv p.2 st.ext ⋆ st.cb.mem ⋆
        bytes st.stk (bytes64 (framesWords st.frames.reverse) ++ st.tail) ⋆ F1) m1 ∧
      (p.1 = 0#64 ∨ (p.1 ≠ 0#64 ∧ W.RealE p.2 (f st.topOff (.bvar i)) p.1))) ?_ ?_
  · rintro _Jb ⟨r, sw'⟩ m1 ⟨hst1, hm1, hr⟩
    refine wp_fwd_join fun Jb2 hJb2 => ?_; fsimp [wpU]; by_cases hr0 : r = 0#64
    · exact jnz_p hr0 (hJb2 _ m1 (hJd3 { st with res := r, oom := 1#32, stW := sw' } m1
        (by dsimp only [LkInstLoopSt.meas]; rw [hoom0, hhr0]; simp)
        (lkInstLoopInv_set_oom hinv hst1) hm1 rfl))
    · refine jnz_np hr0 ?_
      have hreal' : W.RealE sw' (f st.topOff st.topE) r := by
        rcases hr with h0 | ⟨_, hrr⟩; exact absurd h0 hr0; rw [he]; exact hrr
      exact hJb2 _ m1 (hJd3 { st with hasRes := 1#32, res := r, stW := sw' } m1
        (by dsimp only [LkInstLoopSt.meas]; rw [hoom0, hhr0]
            have := lkExprDfsWork_ge2 st.topE; simp; omega)
        (lkInstLoopInv_set_res hinv hoom0 hst1 hreal') hm1 rfl)
  · intro Jb hJb
    have hiv : (ip >>> (1 : BitVec 64)).toNat = i := by change (lkUnbox ip).toNat = i; exact hunb
    have hrelN : ((ip >>> (1 : BitVec 64)) - s1).toNat = i - (start.toNat + st.off.toNat) := by
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hiv, hs1Eq]; exact hleI), hiv, hs1Eq]
    by_cases hrelLt : ((ip >>> (1 : BitVec 64)) - s1).ult n = true
    · refine jnz_t hrelLt ?_
      have hrelLtN : i - (start.toNat + st.off.toNat) < substExprs.length := by
        unfold BitVec.ult at hrelLt; rw [hrelN, ← hnLen] at hrelLt; simpa using hrelLt
      refine wp_join_state1 (t := i64) (α := BitVec 64) id
        (fun idx m1 => m = m1 ∧ idx.toNat < substExprs.length ∧
          idx.toNat = if rev != 0#32 then substExprs.length - 1 - (i - (start.toNat + st.off.toNat))
                      else i - (start.toNat + st.off.toNat)) ?_ ?_
      · rintro _Jidx idx _ ⟨rfl, hidxLt, hidxEq⟩; dsimp only [Blocks.get]; fsimp [wpU]
        have hld : loadVal m i64 (subst + idx * (8 : BitVec 64)) =
            some (substPtrs[idx.toNat]'(by omega)) := by
          rw [show (8 : BitVec 64) = 8#64 from rfl, bv64_mul8_any]
          exact loadVal_array64 (R := W.Inv st.stW st.ext ⋆ st.cb.mem ⋆
            bytes st.stk (bytes64 (framesWords st.frames.reverse) ++ st.tail) ⋆ F2)
            (by omega) (by fperm hm)
        obtain ⟨hsvR, hsvB⟩ := lkExprListRealBvr_getElem (lkExprListRealBvr_mono hstep0 hsubR)
          hidxLt (by omega)
        have hfbEq := lkInstFromFn_bvar_lt (start := start) (rev := rev) hne hleI hrelLtN hidxEq
          hidxLt
        refine ⟨_, hld, wp_fwd_join fun Jr hJr => ?_⟩; fsimp [wpU]
        by_cases hoff0 : (0#64 : BitVec 64).ult st.off = true
        · refine jnz_t hoff0 ?_
          have hoffPos : st.off.toNat ≠ 0 := by unfold BitVec.ult at hoff0; simp at hoff0; omega
          apply wp_call_of_spec; apply env.hLift
          dsimp only [vals, Arg.val, lkExprLiftLooseBVarsSpec]
          refine ⟨pool, σ, W, ops, st.stW, st.ext, substExprs[idx.toNat],
            st.cb.mem ⋆ bytes st.stk (bytes64 (framesWords st.frames.reverse) ++ st.tail) ⋆ F1,
            hsvR, hsvB, hm_w, fun r sw' m1 hst1 hm1 hr => hJr _ m1 (hJb (r, sw') m1
              ⟨hst1, by fperm hm1, ?_⟩)⟩
          rcases hr with rfl | ⟨hr0, hrE⟩; exact Or.inl rfl
          refine Or.inr ⟨hr0, ?_⟩
          dsimp only [f]; rw [← hoffEq, hfbEq, ite_eq_right hoffPos]; exact hrE
        · have hoffZ : st.off.toNat = 0 := by
            have hf := Bool.eq_false_iff.mpr hoff0; unfold BitVec.ult at hf; simp at hf; omega
          refine jnz_f (Bool.eq_false_iff.mpr hoff0) ?_
          apply wp_call_of_spec; apply env.hInc; dsimp only [vals, Arg.val]
          refine W.inc_ok (W.valid_of_realE hsvR) hm_w fun sw' m1 hst1 hm1 =>
            hJr _ m1 (hJb (substPtrs[idx.toNat], sw') m1
            ⟨hst1, by fperm hm1, ?_⟩)
          by_cases hsv0 : substPtrs[idx.toNat] = 0#64; exact Or.inl hsv0
          refine Or.inr ⟨hsv0, ?_⟩
          dsimp only [f]; rw [← hoffEq, hfbEq, ite_eq_left hoffZ]; exact W.realE_mono hst1 hsvR
      · intro Jidx hJidx; fsimp [wpU]; by_cases hrev0 : rev = 0#32
        · exact ⟨fun h => absurd hrev0 h, fun _ => hJidx ((ip >>> (1 : BitVec 64)) - s1) m
            ⟨rfl, by rw [hrelN]; exact hrelLtN, by rw [hrelN, hrev0]; rfl⟩⟩
        · refine ⟨fun _ => ?_, fun h => absurd h hrev0⟩
          have hsub1 : (n - 1#64).toNat = substExprs.length - 1 := by
            rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1 ≤ n.toNat; omega),
              show (1#64 : BitVec 64).toNat = 1 from rfl, hnLen]
          have hsub2 : ((n - 1#64) - ((ip >>> (1 : BitVec 64)) - s1)).toNat =
              substExprs.length - 1 - (i - (start.toNat + st.off.toNat)) := by
            rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hsub1, hrelN]; omega), hsub1, hrelN]
          exact hJidx ((n - 1#64) - ((ip >>> (1 : BitVec 64)) - s1)) m
            ⟨rfl, by rw [hsub2]; omega, by
              rw [hsub2, show (rev != 0#32) = true from bne_iff_ne.mpr hrev0]; rfl⟩
    · have hrelGe : substExprs.length ≤ i - (start.toNat + st.off.toNat) := by
        have hf := Bool.eq_false_iff.mpr hrelLt
        unfold BitVec.ult at hf; rw [hrelN, ← hnLen] at hf; simp at hf; omega
      refine jnz_f (Bool.eq_false_iff.mpr hrelLt) (wp_fwd_join fun Jr hJr => ?_); fsimp [wpU]
      have hnLeI : n.toNat ≤ i := by omega
      have hltF : (ip >>> (1 : BitVec 64)).ult n = false := by
        unfold BitVec.ult; rw [hiv]; simp; omega
      refine jnz_f hltF ?_
      have hsubI : ((ip >>> (1 : BitVec 64)) - n).toNat = i - substExprs.length := by
        rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hiv]; exact hnLeI), hiv, hnLen]
      have hbigF : (1048575#64 : BitVec 64).ule ((ip >>> (1 : BitVec 64)) - n) = false := by
        unfold BitVec.ule; rw [hsubI]; unfold lkExprMaxBvr at hiLt; simp; omega
      refine jnz_f hbigF ?_
      apply wp_call_of_spec; apply env.hBox; dsimp only [vals, Arg.val, lkBoxSpec]
      apply wp_call_of_spec; apply env.hMkBVar; dsimp only [vals, Arg.val]
      refine mk_bvar_box_eq ops (i := i - substExprs.length)
        (by apply BitVec.eq_of_toNat_eq; change ((ip >>> (1 : BitVec 64)) - n).toNat = _
            rw [hsubI, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by unfold lkExprMaxBvr at hiLt; omega)])
        (by omega) hm_w fun r sw' m1 hst1 hm1 hr => ?_
      have hfbGe := lkInstFromFn_bvar_ge (start := start) (rev := rev) hne hleI hrelGe
      rw [← hfbGe, hoffEq] at hr
      exact hJr _ m1 (hJb (r, sw') m1 ⟨hst1, by fperm hm1, hr⟩)
private theorem lk_inst_descent_push_wp (env : LkInstEnv Γ) (ops : LkExprWorldOps W)
    {substExprs : List LkExpr} {B L Jc : Cont InstLoopTs} {Jd3 : Cont InstDescTs}
    {s1 : BitVec 64} {st : LkInstLoopSt σ craw} {m : Mem 64}
    (hb0 : e0.BVarRangeBounded)
    (hinv : LkInstLoopInv W s0 ext0 crawCap e0 (lkInstFromFn start substExprs rev) st)
    (hoom0 : st.oom = 0#32) (hhr0 : st.hasRes = 0#32)
    (hcomp : match st.topE with
      | .app _ _ | .lam _ _ _ _ | .forallE _ _ _ _ | .letE _ _ _ _ _ | .mdata _ _ | .proj _ _ _ =>
        True | _ => False)
    (hm : LkInstLoopMem W F1 st m)
    (hL : InstContOk W s0 ext0 crawCap e0 (lkInstFromFn start substExprs rev) F1 st L)
    (hJd3 : InstDescContOk W s0 ext0 crawCap e0 (lkInstFromFn start substExprs rev) F1 st Jd3) :
    wp Γ Q X (instDescentTagBody rt e0p start n subst rev craw sraw B L Jc Jd3 s1
      (lkExprTag st.topE) st.proj |> kJnzE) m := by
  have hinvFull := hinv
  rcases hinv with ⟨hstep0, hstk0, hstkCraw, hstkNone, hbase, hcbWf, hflen, htopLe,
    hcapPos, hcapLe, hstkCapLe, hstkCapLt, hstkFit, htotLen, _, hok⟩
  obtain ⟨_, hfrs, hhr0Ok, _⟩ := hok hoom0; obtain ⟨hcurReal, hoffEq⟩ := hhr0Ok hhr0
  let f := lkInstFromFn start substExprs rev; have htopB := lkInstFramesOk_topE_bounded hb0 hfrs
  unfold LkInstLoopMem at hm; unfold InstContOk LkInstLoopMem at hL
  unfold InstDescContOk LkInstLoopMem at hJd3
  dsimp only [instDescentTagBody, instDescentExpr, instIterExpr, instLoopRoot, kF, kLet, kCall,
    kJnzT, kJnzE, kGrpB0, kGrpE, lk_expr_instantiate_from_body, Blocks.get, LkInstLoopSt.proj]
  refine wp_join_state (ts := [i64, i64, i32])
    (α := BitVec 64 × BitVec 64 × AllocMap × Nat × List UInt8) (fun a => (a.1, a.2.1, 0#32, ()))
    (fun a m1 => let (cap', stk', ext', stkCap', tl') := a
      stk' ≠ 0#64 ∧ stk' ≠ craw ∧ ext0 stk' = none ∧
      cacheBaseExt craw st.cb ext' =
        AllocMap.insert (AllocMap.insert ext0 craw crawCap) stk' stkCap' ∧
      st.cb.Wf ext' (W.RealE st.stW) f ∧ st.top.toNat < cap'.toNat ∧ 0 < cap'.toNat ∧
      cap'.toNat ≤ 0x01000000 ∧ 40 * cap'.toNat ≤ stkCap' ∧ stkCap' < 2 ^ 64 ∧
      stk'.toNat + stkCap' < 2 ^ 64 ∧ 40 * st.frames.length + tl'.length = stkCap' ∧
      (W.Inv st.stW ext' ⋆ st.cb.mem ⋆
        bytes stk' (bytes64 (framesWords st.frames.reverse) ++ tl') ⋆ F1) m1) ?_ ?_
  · rintro _Jr ⟨cap', stk', ext', stkCap', tl'⟩ m1
      ⟨hstk0', hstkCraw', hstkNone', hbase', hcbWf', htopLt', hcapPos', hcapLe',
       hstkCapLe', hstkCapLt', hstkFit', htotLen', hm1⟩
    dsimp only [Blocks.get]; let frNew : LkInstFrame := ⟨st.topE, st.cur, st.off, 0, 0#64, 0#64⟩
    fsimp [wpU]
    refine stk5_push_frame_step frNew (top := st.top) (tail := tl') hflen (by omega)
      (by omega) (by fperm hm1 : (bytes stk' _ ⋆ (W.Inv st.stW ext' ⋆ st.cb.mem ⋆ F1))
        m1) fun m6 hm6 => ?_
    have hm6_w : (W.Inv st.stW ext' ⋆ (st.cb.mem ⋆
        bytes stk' (bytes64 (framesWords (frNew :: st.frames).reverse) ++ tl'.drop 40) ⋆ F1)) m6 :=
      by fperm hm6
    have htop1 : (st.top + 1#64).toNat = st.top.toNat + 1 := by
      rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    have hfrWf : frNew.Wf W f st.stW := by
      refine ⟨hcurReal, htopB, ?_⟩; dsimp only [frNew]; cases he : st.topE with
      | app _ _ | lam _ _ _ _ | forallE _ _ _ _ | letE _ _ _ _ _ => exact Or.inl rfl
      | mdata _ _ | proj _ _ _ => rfl
      | _ => rw [he] at hcomp; exact False.elim hcomp
    have hfin : ∀ (ch : LkExpr) (chp : BitVec 64), W.RealE st.stW ch chp →
        frNew.expectChild = (ch, st.off.toNat) →
        lkExprFrameWork st.topE 0 + lkExprDfsWork ch < lkExprDfsWork st.topE →
        Jd3 (cap', stk', st.top + 1#64, chp, st.hasRes, st.res, 0#32, ()) m6 := by
      intro ch chp hchR hexp hwk
      let stN : LkInstLoopSt σ craw :=
        ⟨cap', stk', st.top + 1#64, chp, st.off, 0#32, st.res, 0#32, st.stW, ext',
          st.cb, stkCap', frNew :: st.frames, tl'.drop 40, ch, st.off.toNat⟩
      rw [hhr0]; refine hJd3 stN m6 ?_ ?_ (by fperm hm6) rfl
      · simp only [stN, LkInstLoopSt.meas, List.map_cons, lkExprStackWork, frNew]
        rw [hoom0, hhr0]; simp only [↓reduceIte]; omega
      · exact ⟨hstep0, hstk0', hstkCraw', hstkNone', hbase', hcbWf', by simp [stN, htop1, hflen],
          by dsimp only [stN]; rw [htop1]; omega, hcapPos', hcapLe', hstkCapLe', hstkCapLt',
          hstkFit', by simp only [stN, List.length_cons, List.length_drop]; omega, Or.inl rfl,
          fun _ => ⟨Or.inl rfl, ⟨hfrWf, hexp, hoffEq ▸ hfrs⟩,
            fun _ => ⟨hchR, rfl⟩, (fun h => by cases h)⟩⟩
    refine wp_fwd_join fun Jc1 hJc1 => ?_
    cases he : st.topE with
    | app fn arg =>
      rw [he] at hcurReal; dsimp only [lkExprTag]; fsimp [wpU]; refine jnz_p rfl ?_
      apply wp_call_of_spec; apply env.hGet; dsimp only [vals, Arg.val]
      exact ops.expr_app_fn_ok hcurReal hm6_w fun chp hchR =>
        hJc1 _ m6 (hfin fn chp hchR (by simp [frNew, LkInstFrame.expectChild, he])
          (lkInst_push_work_lt _ _ (by rw [he])))
    | lam nm ty b bi | forallE nm ty b bi | letE nm ty val b nd =>
      rw [he] at hcurReal; dsimp only [lkExprTag]; fsimp [wpU]; refine jnz_np (by decide) ?_
      refine wp_fwd_join fun Jc2 hJc2 => wp_join_state0 (α := Unit) (fun _ ml => m6 = ml)
        (fun _ _ _ hmEq => by
          subst hmEq; apply wp_call_of_spec; apply env.hGet; dsimp only [vals, Arg.val]
          have hgo : ∀ chp, W.RealE st.stW ty chp → Jc2 (chp, ()) m6 := fun chp hchR =>
            hJc2 _ m6 (hJc1 _ m6 (hfin ty chp hchR (by simp [frNew, LkInstFrame.expectChild, he])
              (lkInst_push_work_lt _ _ (by rw [he]))))
          first | exact ops.expr_lam_dom_ok hcurReal hm6_w hgo
                | exact ops.expr_forall_dom_ok hcurReal hm6_w hgo
                | exact ops.expr_let_ty_ok hcurReal hm6_w hgo)
        fun Jb0 hJb0 => by sym => fsteps; tactic => exact hJb0 () m6 rfl
    | mdata md e' | proj sn idx e' =>
      rw [he] at hcurReal; dsimp only [lkExprTag]; fsimp [wpU]; refine jnz_np (by decide) ?_
      refine wp_fwd_join fun Jc2 hJc2 =>
        wp_join_state0 (α := Unit) (fun _ _ => False) (fun _ _ _ hf => False.elim hf) fun _ _ => ?_
      sym =>
        fsteps_nogrp
        ftactic =>
          refine wp_fwd_join fun Jc3 hJc3 => ?_; fsimp [wpU]
          have hgo : ∀ chp, W.RealE st.stW e' chp → Jc3 (chp, ()) m6 := fun chp hchR =>
            hJc3 _ m6 (hJc2 _ m6 (hJc1 _ m6 (hfin e' chp hchR
              (by simp [frNew, LkInstFrame.expectChild, he])
              (lkInst_push_work_lt _ _ (by rw [he])))))
          first
          | (refine jnz_p rfl ?_; apply wp_call_of_spec; apply env.hGet; dsimp only [vals, Arg.val]
             exact ops.expr_mdata_expr_ok hcurReal hm6_w hgo)
          | (refine jnz_np (by decide) ?_; apply wp_call_of_spec; apply env.hGet
             dsimp only [vals, Arg.val]; exact ops.expr_proj_expr_ok hcurReal hm6_w hgo)
    | _ => rw [he] at hcomp; exact False.elim hcomp
  · intro Jr hJr; fsimp [wpU]; by_cases hfull : st.top = st.cap
    · refine jnz_p hfull ?_
      obtain ⟨hncap, huleF, hnsz, hnszNe⟩ := bv64_stack_realloc_arith hcapPos hcapLe
      have hoomStep : ∀ m1, (W.Inv st.stW st.ext ⋆ st.cb.mem ⋆
          bytes st.stk (bytes64 (framesWords st.frames.reverse) ++ st.tail) ⋆ F1) m1 →
          L { st with oom := 1#32 }.proj m1 := fun m1 hm1 =>
        hL { st with oom := 1#32 } m1
          (by dsimp only [LkInstLoopSt.meas]; rw [hoom0, hhr0]; simp)
          (lkInstLoopInv_set_oom hinvFull (W.step_refl _)) hm1
      refine jnz_f huleF ?_
      by_cases hbig : (0x01000000#64 : BitVec 64).ult (st.cap <<< (1 : BitVec 64)) = true
      · exact jnz_t hbig (hoomStep m hm)
      · have hsm := Bool.eq_false_iff.mpr hbig
        have hncapLe : (st.cap <<< (1 : BitVec 64)).toNat ≤ 0x01000000 := by
          unfold BitVec.ult at hsm; simp at hsm; omega
        refine jnz_f hsm ?_
        obtain ⟨hstkSome, _⟩ := cacheBaseExt_stk_some hstkCraw hbase
        have hbsLen : (bytes64 (framesWords st.frames.reverse) ++ st.tail).length = st.stkCap := by
          rw [List.length_append, bytes64_length, framesWords_length, List.length_reverse]; omega
        apply wp_call_of_spec; apply env.hRealloc; dsimp only [vals, Arg.val]
        refine W.realloc_ok hstkSome hbsLen hnszNe (by fperm hm :
            (W.Inv st.stW st.ext ⋆ bytes st.stk _ ⋆ (st.cb.mem ⋆ F1)) m) fun np m1 hresR => ?_
        rcases hresR with ⟨rfl, hm1⟩ | ⟨newCap, bs', hnp0, hnewLe, hnewLt, hnpFit,
          hnpNone, hbs'Len, hpre', hm1⟩
        · fsimp [wpU]; exact jnz_p rfl (hoomStep m1 (by fperm hm1))
        · fsimp [wpU]; refine jnz_np hnp0 ?_
          obtain ⟨hnpCraw, hnpExt0, hcbPres', hbase'⟩ :=
            cacheBaseExt_realloc_stk (newCap := newCap) hstkCraw hstkNone hcbWf hbase hnpNone
          have hwsLen : (framesWords st.frames.reverse).length = 5 * st.frames.length := by
            rw [framesWords_length, List.length_reverse]
          rw [bytes_u64_realloc_eq hpre' (by rw [hwsLen]; omega) (by
            rw [hwsLen]; change _ ≤ ((st.cap <<< (1 : BitVec 64)) * (40 : BitVec 64)).toNat
            rw [hnsz]; omega)] at hm1
          have hnewLe' : 40 * (2 * st.cap.toNat) ≤ newCap := by
            change ((st.cap <<< (1 : BitVec 64)) * (40 : BitVec 64)).toNat ≤ newCap at hnewLe
            rwa [hnsz] at hnewLe
          rw [hoom0]
          exact hJr (st.cap <<< (1 : BitVec 64), np,
              AllocMap.insert (AllocMap.erase st.ext st.stk) np newCap,
              newCap, bs'.drop (8 * (framesWords st.frames.reverse).length)) m1
            ⟨hnp0, hnpCraw, hnpExt0, hbase', lkRepCacheBuf_wf_step W (W.step_refl _) hcbPres' hcbWf,
              by rw [hncap]; omega, by rw [hncap]; omega, hncapLe, by rw [hncap]; exact hnewLe',
              hnewLt, hnpFit, by rw [List.length_drop, hbs'Len, hwsLen]; omega,
              by fperm hm1⟩
    · refine jnz_np hfull ?_; rw [hoom0]
      exact hJr (st.cap, st.stk, st.ext, st.stkCap, st.tail) m
        ⟨hstk0, hstkCraw, hstkNone, hbase, hcbWf,
          by have : st.top.toNat ≠ st.cap.toNat := fun h => hfull (BitVec.eq_of_toNat_eq h); omega,
          hcapPos, hcapLe, hstkCapLe, hstkCapLt, hstkFit, htotLen, hm⟩
private theorem lk_inst_descent_wp (env : LkInstEnv Γ) (ops : LkExprWorldOps W)
    {substExprs : List LkExpr} {substPtrs : List (BitVec 64)} {F2 : Mem 64 → Prop}
    {B L Jc : Cont InstLoopTs} {st : LkInstLoopSt σ craw} {m : Mem 64}
    (hb0 : e0.BVarRangeBounded)
    (hsubR : LkExprListRealBvr W s0 substExprs substPtrs)
    (hnLen : substExprs.length = n.toNat) (hne : substExprs ≠ [])
    (hinv : LkInstLoopInv W s0 ext0 crawCap e0 (lkInstFromFn start substExprs rev) st)
    (hoom0 : st.oom = 0#32) (hhr0 : st.hasRes = 0#32)
    (hm : LkInstLoopMem W (array64 subst substPtrs ⋆ F2) st m)
    (hL : InstContOk W s0 ext0 crawCap e0 (lkInstFromFn start substExprs rev)
      (array64 subst substPtrs ⋆ F2) st L)
    (hJc : InstContOk W s0 ext0 crawCap e0 (lkInstFromFn start substExprs rev)
      (array64 subst substPtrs ⋆ F2) st Jc) :
    wp Γ Q X (instDescentExpr rt e0p start n subst rev craw sraw B L Jc st.proj) m := by
  have hinvFull := hinv; let F1 := array64 subst substPtrs ⋆ F2
  rcases hinv with ⟨_, _, _, _, _, hcbWf, hflen, htopLe, _, hcapLe, _, _, _, _, _, hok⟩
  obtain ⟨_, hfrs, hhr0Ok, _⟩ := hok hoom0; obtain ⟨hcurReal, hoffEq⟩ := hhr0Ok hhr0
  let f := lkInstFromFn start substExprs rev
  unfold LkInstLoopMem at hm; unfold InstContOk LkInstLoopMem at hL hJc
  have hm_w : (W.Inv st.stW st.ext ⋆
      (st.cb.mem ⋆ bytes st.stk (bytes64 (framesWords st.frames.reverse) ++ st.tail) ⋆ F1)) m := by
    dsimp only [F1]; fperm hm
  have htopB := lkInstFramesOk_topE_bounded hb0 hfrs
  have hoffLe : st.off.toNat ≤ st.frames.length := hoffEq ▸ lkInstFramesOk_off_le hfrs
  have hoff32 : (st.off.setWidth 32).toNat = st.off.toNat := bv64_setWidth32_toNat (by omega)
  dsimp only [instDescentExpr, instIterExpr, instLoopRoot, kF, kLet, kCall, kJnzT, kJnzE,
    kGrpB0, kGrpE, lk_expr_instantiate_from_body, Blocks.get, LkInstLoopSt.proj]
  refine wp_join_state1 (t := i64) (α := BitVec 64) id
    (fun s1 m1 => m = m1 ∧
      (lkDataLooseBVarRange st.topE.data ≤ s1.toNat →
        lkDataLooseBVarRange st.topE.data ≤ start.toNat + st.off.toNat) ∧
      (s1.toNat < lkDataLooseBVarRange st.topE.data → s1.toNat = start.toNat + st.off.toNat)) ?_ ?_
  · rintro _Jcs s1 _ ⟨rfl, hscImp, hltEq⟩; dsimp only [Blocks.get]
    refine wp_fwd_join fun Jd hJd => ?_
    have hJd' : InstDescContOk W s0 ext0 crawCap e0 f F1 st Jd :=
      fun st' m' hmt hi' hm' hoff' => hJd _ m' (by
        dsimp only [wp, vals, Arg.val]; rw [← hoff']; exact hJc st' m' hmt hi' hm')
    apply wp_call_of_spec; apply env.hBvr; dsimp only [vals, Arg.val]
    refine ops.expr_loose_bvar_range_ok hcurReal hm_w ?_; fsimp [wpU]; rw [bv64_bvr_ule_eq]
    by_cases hsc : lkDataLooseBVarRange st.topE.data ≤ s1.toNat
    · refine jnz_t (decide_eq_true hsc) ?_
      have heq : f st.topOff st.topE = st.topE := by
        rw [← hoffEq]; exact lkInstFromFn_range_sc htopB (hscImp hsc)
      exact lk_inst_inc_res_wp env hinvFull hoom0 hhr0
        (by dsimp only [f] at heq; rw [heq]; exact hcurReal) hm_w hJd'
    · have hs1Eq : s1.toNat = start.toNat + st.off.toNat := hltEq (by omega)
      have hltBvr : start.toNat + st.off.toNat < lkDataLooseBVarRange st.topE.data := by omega
      refine jnz_f (decide_eq_false hsc) (wp_join_state1 (t := i64) (α := BitVec 64) id
        (fun hit m1 => m = m1 ∧
          (hit = 0#64 ∨ (hit ≠ 0#64 ∧ W.RealE st.stW (f st.topOff st.topE) hit))) ?_ ?_)
      · rintro _Jh hit _ ⟨rfl, hhit⟩
        refine wp_fwd_join fun Jd2 hJd2 => ?_; fsimp [wpU]; by_cases hhit0 : hit = 0#64
        · refine ⟨fun h => absurd hhit0 h, fun _ => ?_⟩
          apply wp_call_of_spec; apply env.hTag; dsimp only [vals, Arg.val]
          refine ops.expr_tag_ok hcurReal hm_w (wp_fwd_join fun Jd3 hJd3 => ?_)
          have hJd3' : InstDescContOk W s0 ext0 crawCap e0 f F1 st Jd3 :=
            fun st' m' hmt hi' hm' hoff' => hJd3 _ m' (hJd2 _ m' (hJd' st' m' hmt hi' hm' hoff'))
          rw [(lkExpr_data_invariant st.topE htopB).1] at hltBvr
          have htagCases :
              (∃ i, st.topE = .bvar i ∧ lkExprTag st.topE = 0#32 ∧
                start.toNat + st.off.toNat ≤ i) ∨
              (lkExprTag st.topE ≠ 0#32 ∧ match st.topE with
                | .app _ _ | .lam _ _ _ _ | .forallE _ _ _ _ | .letE _ _ _ _ _
                | .mdata _ _ | .proj _ _ _ => True | _ => False) := by
            cases he : st.topE <;> rw [he] at hltBvr
            · exact Or.inl ⟨_, rfl, rfl, by simp [LkExpr.structLooseBVarRange] at hltBvr; omega⟩
            all_goals first
              | (simp [LkExpr.structLooseBVarRange] at hltBvr; done)
              | exact Or.inr ⟨by dsimp [lkExprTag]; decide, trivial⟩
          apply FC.Head.head_wp_cmp_eq rfl rfl
          rcases htagCases with ⟨i, he, htag0, hleI⟩ | ⟨htagNe0, hcomp⟩
          · exact jnz_t (beq_iff_eq.mpr htag0) (lk_inst_descent_bvar_wp (e0p := e0p)
              (sraw := sraw) (B := B) (L := L) (Jc := Jc) (Jd3 := Jd3) (s1 := s1)
              env ops hsubR hnLen hne hinvFull hoom0 hhr0 he hs1Eq hleI hm hJd3')
          · exact jnz_f (beq_false_of_ne htagNe0) (lk_inst_descent_push_wp (e0p := e0p)
              (n := n) (subst := subst) (sraw := sraw) (B := B) (L := L) (Jc := Jc) (Jd3 := Jd3)
              (s1 := s1) env ops hb0 hinvFull hoom0 hhr0 hcomp hm hL hJd3')
        · refine ⟨fun _ => lk_inst_inc_res_wp env hinvFull hoom0 hhr0
            (by rcases hhit with h0 | ⟨_, hr⟩; exact absurd h0 hhit0; exact hr) hm_w
            (fun st' m' hmt hi' hm' ho => hJd2 _ m' (hJd' st' m' hmt hi' hm' ho)),
            fun h => absurd h hhit0⟩
      · intro Jh hJh; apply wp_call_of_spec; apply env.hUnsh; dsimp only [vals, Arg.val]
        refine ops.expr_is_unshared_ok hcurReal hm_w fun b hb => ?_; fsimp [wpU]
        rcases hb with rfl | rfl
        · refine jnz_p rfl ?_; apply wp_call_of_spec; apply env.hRepLk; dsimp only [vals, Arg.val]
          refine lkRepCacheBuf_lookup W hcbWf hcurReal (by dsimp only [F1]; fperm hm :
            (W.Inv st.stW st.ext ⋆ st.cb.mem ⋆ (bytes st.stk _ ⋆ F1)) m) fun r hr => ?_
          rw [hoff32, hoffEq] at hr; exact hJh r m ⟨rfl, hr⟩
        · exact jnz_np (by decide) (hJh 0#64 m ⟨rfl, Or.inl rfl⟩)
  · intro Jcs hJcs; fsimp [wpU]
    have hmaxSub : (0xFFFFFFFFFFFFFFFF#64 - start).toNat = 2 ^ 64 - 1 - start.toNat := by
      have := start.isLt
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change start.toNat ≤ 2 ^ 64 - 1; omega)]
      rfl
    by_cases hovf : (0xFFFFFFFFFFFFFFFF#64 - start).ult st.off = true
    · have hgt : 2 ^ 64 - 1 - start.toNat < st.off.toNat := by
        unfold BitVec.ult at hovf; rw [hmaxSub] at hovf; simpa using hovf
      have := lkDataLooseBVarRange_lt st.topE.data
      exact jnz_t hovf (hJcs 0xFFFFFFFFFFFFFFFF#64 m ⟨rfl, fun _ => by omega,
        fun hlt => by change 2 ^ 64 - 1 < _ at hlt; omega⟩)
    · have hno := Bool.eq_false_iff.mpr hovf
      have hle : start.toNat + st.off.toNat < 2 ^ 64 := by
        unfold BitVec.ult at hno; rw [hmaxSub] at hno; simp at hno; omega
      have hsum : (start + st.off).toNat = start.toNat + st.off.toNat := by
        rw [BitVec.toNat_add, Nat.mod_eq_of_lt hle]
      exact jnz_f hno (hJcs (start + st.off) m ⟨rfl, by omega, fun _ => hsum⟩)
/-! ## 7. Ascent Helpers (`post_upd`, `let/mdata/proj`, and `lk_inst_ascent_wp`) -/
private abbrev postUpdGroupExpr (rt craw : BitVec 64) (fr : LkInstFrame)
    (st : LkInstLoopSt σ craw) (wasShared : BitVec 32) (out : BitVec 64)
    (JaOut : Cont InstAscTs) : Expr Val Cont [i64] :=
  .group (sig := [[i64, i32]])
    (fun _ => .cons (fun p3 =>
      .jump JaOut (.var (st.top - (1 : BitVec 64)), .var st.cur, .var st.off,
        .var st.hasRes, .var p3.fst, .var p3.snd.fst, ())) .nil)
    fun Ju =>
      .let_ { sig := [i64, i64], code := .cmp .eq i64 .bool (by decide),
              args := (.var out, .imm 0, ()) } fun pc =>
        .jnz (.var pc.fst) (.jump Ju.fst (.var st.res, .imm 1, ()))
          (.group (sig := [[]])
            (fun _ => .cons (fun _ => .jump Ju.fst (.var out, .var st.oom, ())) .nil)
            fun J2 =>
              .let_ { sig := [i32, i32], code := .cmp .ne i32 .bool (by decide),
                      args := (.var wasShared, .imm 0, ()) } fun pw =>
                .jnz (.var pw.fst)
                  (.let_ { sig := [i64], code := .trunc 64 32, args := (.var fr.foff, ()) }
                    fun pt =>
                      .call "lk_rep_cache_insert" (as := [i64, i64, i64, i32, i64])
                        (bs := [i64]) (.var rt, .var craw, .var fr.origp, .var pt.fst,
                          .var out, ()) fun _ => .jump J2.fst ())
                  (.jump J2.fst ()))
private theorem lk_inst_post_upd_wp (env : LkInstEnv Γ) (ops : LkExprWorldOps W)
    {f : Nat → LkExpr → LkExpr} {st : LkInstLoopSt σ craw} {fr : LkInstFrame}
    {rest : List LkInstFrame} {JaOut : Cont InstAscTs} {sw1 : σ} {out : BitVec 64}
    {wasShared : BitVec 32} {m1 : Mem 64}
    (hinv : LkInstLoopInv W s0 ext0 crawCap e0 f st) (hfrEq : st.frames = fr :: rest)
    (hoom0 : st.oom = 0#32) (hhr1 : st.hasRes = 1#32) (hstep1 : W.Step st.stW sw1)
    (hfrSt : lkExprFrameWork fr.orig fr.st = 1)
    (hfoff32 : (fr.foff.setWidth 32).toNat = fr.foff.toNat)
    (hfrOrigR : W.RealE sw1 fr.orig fr.origp)
    (houtOr : out = 0#64 ∨ (out ≠ 0#64 ∧ W.RealE sw1 (f fr.foff.toNat fr.orig) out))
    (hm1 : (W.Inv sw1 st.ext ⋆ st.cb.mem ⋆
      bytes st.stk (bytes64 (framesWords rest.reverse) ++ (bytes64 fr.words ++ st.tail)) ⋆ F1) m1)
    (hJa : InstAscContOk W s0 ext0 crawCap e0 f F1 st JaOut) :
    wp Γ Q X (postUpdGroupExpr rt craw fr st wasShared out JaOut) m1 := by
  have hcbWf1 := lkRepCacheBuf_wf_step W hstep1 (fun _ => rfl) hinv.2.2.2.2.2.1
  unfold postUpdGroupExpr; refine wp_fwd_join fun Ju hJu => ?_; fsimp [wpU]
  have hmeasPop : ∀ (o' hr' : BitVec 32) (sw' : σ) (ext' : AllocMap) (cb' : LkRepCacheBuf craw)
      (r' : BitVec 64) (e' : LkExpr) (off' : Nat), hr' = 1#32 →
      ({ st with
          top := st.top - 1#64, hasRes := hr', res := r', oom := o', stW := sw',
          ext := ext', cb := cb', frames := rest, tail := bytes64 fr.words ++ st.tail,
          topE := e', topOff := off' } : LkInstLoopSt σ craw).meas < st.meas := by
    intro o' hr' _ _ _ _ _ _ hhr'; dsimp only [LkInstLoopSt.meas]; rw [hoom0, hhr1, hfrEq, hhr']
    simp only [List.map_cons, lkExprStackWork, hfrSt,
      show (1#32 : BitVec 32) ≠ 0#32 by decide, ↓reduceIte]
    split <;> omega
  by_cases hout0 : out = 0#64
  · exact jnz_p hout0 (hJu _ m1 (hJa { st with
      top := st.top - 1#64, oom := 1#32, stW := sw1,
      frames := rest, tail := bytes64 fr.words ++ st.tail } m1
      (by simpa [hhr1] using hmeasPop 1#32 1#32 sw1 st.ext st.cb st.res st.topE st.topOff rfl)
      (lkInstLoopInv_pop_oom hinv hfrEq hstep1) hm1 rfl rfl))
  · refine jnz_np hout0 ?_
    have houtR : W.RealE sw1 (f fr.foff.toNat fr.orig) out := by
      rcases houtOr with h0 | ⟨_, hr⟩; exact absurd h0 hout0; exact hr
    refine wp_join_state0 (α := σ × AllocMap × LkRepCacheBuf craw)
      (fun a m2 => let (sw2, ext2, cb2) := a
        W.Step sw1 sw2 ∧ cacheBaseExt craw cb2 ext2 = cacheBaseExt craw st.cb st.ext ∧
        cb2.Wf ext2 (W.RealE sw2) f ∧
        (W.Inv sw2 ext2 ⋆ cb2.mem ⋆
          bytes st.stk (bytes64 (framesWords rest.reverse) ++ (bytes64 fr.words ++ st.tail)) ⋆
          F1) m2) ?_ ?_
    · rintro _J2 ⟨sw2, ext2, cb2⟩ m2 ⟨hstep12, hbase2, hcbWf2, hm2⟩
      refine hJu _ m2 ?_; dsimp only [wp, vals, Arg.val]; rw [hhr1]
      exact hJa { st with
        top := st.top - 1#64, hasRes := 1#32, res := out, stW := sw2,
        ext := ext2, cb := cb2, frames := rest, tail := bytes64 fr.words ++ st.tail,
        topE := fr.orig, topOff := fr.foff.toNat } m2
        (hmeasPop st.oom 1#32 sw2 ext2 cb2 out fr.orig fr.foff.toNat rfl)
        (lkInstLoopInv_pop_ok hinv hfrEq hoom0 (W.step_trans hstep1 hstep12) hbase2 hcbWf2
          (W.realE_mono hstep12 houtR)) hm2 rfl rfl
    · intro J2 hJ2; fsimp [wpU]; by_cases hws0 : wasShared = 0#32
      · exact ⟨fun h => absurd hws0 h, fun _ =>
          hJ2 (sw1, st.ext, st.cb) m1 ⟨W.step_refl _, rfl, hcbWf1, hm1⟩⟩
      · refine ⟨fun _ => ?_, fun h => absurd h hws0⟩
        apply wp_call_of_spec; apply env.hRepIns; dsimp only [vals, Arg.val]
        exact ops.rep_cache_insert_ok hcbWf1 hfrOrigR (hfoff32.symm ▸ houtR)
          (by fperm hm1 : (W.Inv sw1 st.ext ⋆ st.cb.mem ⋆ (bytes st.stk _ ⋆ F1)) m1)
          fun _ sw2 ext2 cb2 m2 hst12 hext2 hcbWf2 hm2 =>
            hJ2 (sw2, ext2, cb2) m2 ⟨hst12, cacheBaseExt_insert_pres hext2, hcbWf2,
              by fperm hm2⟩
private theorem lk_inst_ascent_prep {f : Nat → LkExpr → LkExpr} {st : LkInstLoopSt σ craw}
    {fr : LkInstFrame} {rest : List LkInstFrame} {m : Mem 64}
    (hinv : LkInstLoopInv W s0 ext0 crawCap e0 f st) (hfrEq : st.frames = fr :: rest)
    (hoom0 : st.oom = 0#32) (hhr1 : st.hasRes = 1#32) (hm : LkInstLoopMem W F1 st m) :
    st.top ≠ 0#64 ∧ 40 * (rest.length + 1) + st.tail.length < 2 ^ 64 ∧
    fr.Wf W f st.stW ∧ fr.expectChild = (st.topE, st.topOff) ∧
    W.RealE st.stW (f st.topOff st.topE) st.res ∧
    (fr.foff.setWidth 32).toNat = fr.foff.toNat ∧
    (fr.foff + (1 : BitVec 64)).toNat = fr.foff.toNat + 1 ∧
    (∀ j < 5, st.stk + (((st.top - 1#64) * (5 : BitVec 64) + BitVec.ofNat 64 j) *
      (8 : BitVec 64)) = st.stk + BitVec.ofNat 64 (8 * (5 * rest.length + j))) ∧
    (bytes st.stk (bytes64 (framesWords (fr :: rest).reverse) ++ st.tail) ⋆
      (W.Inv st.stW st.ext ⋆ st.cb.mem ⋆ F1)) m ∧
    (W.Inv st.stW st.ext ⋆ (st.cb.mem ⋆
      bytes st.stk (bytes64 (framesWords (fr :: rest).reverse) ++ st.tail) ⋆ F1)) m ∧
    (W.Inv st.stW st.ext ⋆ (st.cb.mem ⋆
      bytes st.stk (bytes64 (framesWords rest.reverse) ++ (bytes64 fr.words ++ st.tail)) ⋆ F1))
      m := by
  rcases hinv with ⟨_, _, _, _, _, _, hflen, htopLe, _, hcapLe, _, hstkCapLt, _, htotLen, _, hok⟩
  obtain ⟨_, hfrs, _, hhr1Ok⟩ := hok hoom0
  unfold LkInstLoopMem at hm; rw [hfrEq] at hflen htotLen hfrs hm
  simp only [List.length_cons] at hflen htotLen; rcases hfrs with ⟨hfrWf, hexp, hrest⟩
  have htopSub := (lkInst_pop_arith (fr := fr) hflen htotLen).1
  have hfoffLe := lkInstFramesOk_off_le hrest
  have hm_w : (W.Inv st.stW st.ext ⋆ (st.cb.mem ⋆
      bytes st.stk (bytes64 (framesWords (fr :: rest).reverse) ++ st.tail) ⋆ F1)) m :=
    by fperm hm
  refine ⟨fun h => by have := congrArg BitVec.toNat h; change st.top.toNat = 0 at this; omega,
    by omega, hfrWf, hexp, hhr1Ok hhr1, bv64_setWidth32_toNat (by omega),
    by rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)],
    fun j _ => by have h := bv64_word_off st.stk (st.top - 1#64) j; rwa [htopSub] at h,
    by fperm hm, hm_w, by rw [← bytes64_frames_pop]; exact hm_w⟩
private theorem lk_inst_adv_finish {f : Nat → LkExpr → LkExpr} {st : LkInstLoopSt σ craw}
    {fr : LkInstFrame} (fr2 : LkInstFrame) {rest : List LkInstFrame}
    {ch : LkExpr} {chp off' : BitVec 64} {m1 : Mem 64} {J : Cont InstAscTs}
    (hinv : LkInstLoopInv W s0 ext0 crawCap e0 f st) (hfrEq : st.frames = fr :: rest)
    (hoom0 : st.oom = 0#32) (hhr1 : st.hasRes = 1#32)
    (horigEq : fr2.orig = fr.orig) (horigpEq : fr2.origp = fr.origp) (hfoffEq : fr2.foff = fr.foff)
    (hfrStWf : fr2.StWf W f st.stW) (hexp2 : fr2.expectChild = (ch, off'.toNat))
    (hchR : W.RealE st.stW ch chp)
    (hwk : lkExprFrameWork fr2.orig fr2.st + lkExprDfsWork ch < lkExprFrameWork fr.orig fr.st)
    (hm1 : (bytes st.stk (bytes64 (framesWords (fr2 :: rest).reverse) ++ st.tail) ⋆
      (W.Inv st.stW st.ext ⋆ st.cb.mem ⋆ F1)) m1)
    (hJ : InstAscContOk W s0 ext0 crawCap e0 f F1 st J) :
    J (st.top, chp, off', 0#32, 0#64, st.oom, ()) m1 := by
  have hfrs := (hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hoom0).2.1; rw [hfrEq] at hfrs
  let stN : LkInstLoopSt σ craw :=
    { st with
      cur := chp, off := off', hasRes := 0#32, res := 0#64,
      frames := fr2 :: rest, topE := ch, topOff := off'.toNat }
  exact hJ stN m1 (by
    simp only [stN, LkInstLoopSt.meas, hoom0, hhr1, hfrEq, List.map_cons, lkExprStackWork,
      show (1#32 : BitVec 32) ≠ 0#32 by decide, ↓reduceIte]; omega)
    (lkInstLoopInv_advance hinv hfrEq hoom0 horigEq hfoffEq
      ⟨horigEq.symm ▸ horigpEq.symm ▸ hfrs.1.1, horigEq.symm ▸ hfrs.1.2.1, hfrStWf⟩ hexp2 hchR)
    (by unfold LkInstLoopMem; fperm hm1) rfl rfl
private theorem lk_inst_ascent_bin_upd_wp (env : LkInstEnv Γ) (ops : LkExprWorldOps W)
    {f : Nat → LkExpr → LkExpr} {st : LkInstLoopSt σ craw} {fr : LkInstFrame}
    {rest : List LkInstFrame} {JaOut : Cont InstAscTs} {m : Mem 64}
    {selBody : Tup Cont [[i64]] → Expr Val Cont [i64]}
    (hinv : LkInstLoopInv W s0 ext0 crawCap e0 f st) (hfrEq : st.frames = fr :: rest)
    (hoom0 : st.oom = 0#32) (hhr1 : st.hasRes = 1#32) (hfrSt : lkExprFrameWork fr.orig fr.st = 1)
    (hfoff32 : (fr.foff.setWidth 32).toNat = fr.foff.toNat)
    (horigR : W.RealE st.stW fr.orig fr.origp)
    (hm_w : (W.Inv st.stW st.ext ⋆ (st.cb.mem ⋆
      bytes st.stk (bytes64 (framesWords (fr :: rest).reverse) ++ st.tail) ⋆ F1)) m)
    (hsel : ∀ (Jo : Cont [i64]),
      (∀ (out : BitVec 64) (sw1 : σ) (m1 : Mem 64), W.Step st.stW sw1 →
        (W.Inv sw1 st.ext ⋆ st.cb.mem ⋆ bytes st.stk
          (bytes64 (framesWords rest.reverse) ++ (bytes64 fr.words ++ st.tail)) ⋆ F1) m1 →
        (out = 0#64 ∨ (out ≠ 0#64 ∧ W.RealE sw1 (f fr.foff.toNat fr.orig) out)) →
        Jo (out, ()) m1) → wp Γ Q X (selBody (Jo, ())) m)
    (hJa : InstAscContOk W s0 ext0 crawCap e0 f F1 st JaOut) :
    wp Γ Q X (.group (sig := [[i32]]) (fun _ => .cons (fun p1 =>
      .group (sig := [[i64]])
        (fun _ => .cons (fun p2 => postUpdGroupExpr rt craw fr st p1.fst p2.fst JaOut) .nil)
        selBody) .nil) fun Jws => wasSharedExpr fr.origp Jws.fst) m := by
  refine lk_inst_was_shared_join env ops horigR hm_w fun _ => ?_
  exact wp_join_state1 (t := i64) (α := BitVec 64 × σ) Prod.fst
    (fun p m1 => W.Step st.stW p.2 ∧
      (W.Inv p.2 st.ext ⋆ st.cb.mem ⋆ bytes st.stk
        (bytes64 (framesWords rest.reverse) ++ (bytes64 fr.words ++ st.tail)) ⋆ F1) m1 ∧
      (p.1 = 0#64 ∨ (p.1 ≠ 0#64 ∧ W.RealE p.2 (f fr.foff.toNat fr.orig) p.1)))
    (fun _ ⟨out, sw1⟩ m1 ⟨hst1, hm1, hout⟩ => lk_inst_post_upd_wp env ops (fr := fr)
      (rest := rest) hinv hfrEq hoom0 hhr1 hst1 hfrSt hfoff32 (W.realE_mono hst1 horigR)
      hout hm1 hJa)
    fun Jo hJo => hsel Jo fun out sw1 m1 hst1 hm1 hout => hJo (out, sw1) m1 ⟨hst1, hm1, hout⟩
private theorem lk_inst_ascent_tail_wp (env : LkInstEnv Γ) (ops : LkExprWorldOps W)
    {substExprs : List LkExpr} {B L Jc : Cont InstLoopTs} {Ja1 : Cont InstAscTs}
    {st : LkInstLoopSt σ craw} {fr : LkInstFrame} {rest : List LkInstFrame} {m : Mem 64}
    (hne : substExprs ≠ [])
    (hinv : LkInstLoopInv W s0 ext0 crawCap e0 (lkInstFromFn start substExprs rev) st)
    (hfrEq : st.frames = fr :: rest) (hoom0 : st.oom = 0#32) (hhr1 : st.hasRes = 1#32)
    (htailC : match fr.orig with | .letE _ _ _ _ _ | .mdata _ _ | .proj _ _ _ => True | _ => False)
    (hm : LkInstLoopMem W F1 st m)
    (hJa1 : InstAscContOk W s0 ext0 crawCap e0 (lkInstFromFn start substExprs rev) F1 st Ja1) :
    wp Γ Q X (instAscentTailExpr rt e0p start n subst rev craw sraw B L Jc Ja1
      fr.origp fr.foff (BitVec.ofNat 64 fr.st) (lkExprTag fr.orig) st.proj) m := by
  let f := lkInstFromFn start substExprs rev
  obtain ⟨_, hfitL, hfrWf, hexp, hresReal, hfoff32, hfoff1, haddrJ, hm_stk, hm_w, hm_pop⟩ :=
    lk_inst_ascent_prep hinv hfrEq hoom0 hhr1 hm
  dsimp only [instAscentTailExpr, instAscentExpr, instIterExpr, instLoopRoot, kF, kL0, kLet,
    kLoad, kCall, kJnzT, kJnzE, kGrpB0, kGrpE, lk_expr_instantiate_from_body, Blocks.get,
    LkInstLoopSt.proj]
  refine wp_fwd_join fun Ja2 hJa2 => ?_
  rcases fr with ⟨orig, origp, foff, fst, s3, s4⟩; rcases hfrWf with ⟨horigR, horigB, hstWf⟩
  dsimp only [LkInstFrame.expectChild] at hexp; cases he : orig with
  | letE nm ty val b nd =>
    rw [he] at hexp horigR horigB hstWf; dsimp only [lkExprTag]
    fsimp [wpU]; refine jnz_p rfl (wp_fwd_join fun Ja3 hJa3 => ?_); fsimp [wpU]
    rcases hstWf with rfl | ⟨rfl, hs3R⟩ | ⟨rfl, hs3R, hs4R⟩
    · simp only [↓reduceIte, Prod.mk.injEq] at hexp; rw [← hexp.1, ← hexp.2] at hresReal
      refine jnz_p rfl ?_; let fr2 : LkInstFrame := ⟨orig, origp, foff, 1, st.res, s4⟩
      refine stk5_adv_store2 (fr := ⟨orig, origp, foff, 0, s3, s4⟩)
        (fr1 := ⟨orig, origp, foff, 1, s3, s4⟩) (fr2 := fr2) 3 (by decide) rfl rfl hfitL hm_stk
        haddrJ fun m1 hm1 => ?_
      apply wp_call_of_spec; apply env.hGet; dsimp only [vals, Arg.val]
      refine ops.expr_let_val_ok horigR (by fperm hm1 :
        (W.Inv st.stW st.ext ⋆ (st.cb.mem ⋆ bytes st.stk _ ⋆ F1)) m1) fun valp hvalR =>
        lk_inst_adv_finish fr2 hinv hfrEq hoom0 hhr1 rfl rfl rfl
          (by simp only [fr2, he]; exact Or.inr (Or.inl ⟨rfl, hresReal⟩))
          (by simp [fr2, LkInstFrame.expectChild, he]) hvalR
          (by simp [fr2, he, lkExprFrameWork]; omega) hm1
          fun st' m' hmt hi' hm' hc hs => hJa3 _ m' (hJa2 _ m' (hJa1 st' m' hmt hi' hm' hc hs))
    · simp only [Nat.one_ne_zero, ↓reduceIte, Prod.mk.injEq] at hexp
      rw [← hexp.1, ← hexp.2] at hresReal
      refine jnz_np (by decide) (wp_fwd_join fun Ja4 hJa4 => ?_); fsimp [wpU]; refine jnz_p rfl ?_
      let fr2 : LkInstFrame := ⟨orig, origp, foff, 2, s3, st.res⟩
      refine stk5_adv_store2 (fr := ⟨orig, origp, foff, 1, s3, s4⟩)
        (fr1 := ⟨orig, origp, foff, 2, s3, s4⟩) (fr2 := fr2) 4 (by decide) rfl rfl hfitL hm_stk
        haddrJ fun m1 hm1 => ?_
      apply wp_call_of_spec; apply env.hGet; dsimp only [vals, Arg.val]
      refine ops.expr_let_body_ok horigR (by fperm hm1 :
        (W.Inv st.stW st.ext ⋆ (st.cb.mem ⋆ bytes st.stk _ ⋆ F1)) m1) fun bp hbR => ?_
      fsimp [wpU]; dsimp only at hfoff1
      exact lk_inst_adv_finish fr2 hinv hfrEq hoom0 hhr1 rfl rfl rfl
        (by simp only [fr2, he]; exact Or.inr (Or.inr ⟨rfl, hs3R, hresReal⟩))
        (by simp only [fr2, LkInstFrame.expectChild, he, hfoff1, show (2 : Nat) ≠ 0 by decide,
          show (2 : Nat) ≠ 1 by decide, ↓reduceIte]) hbR (by simp [fr2, he, lkExprFrameWork]) hm1
        fun st' m' hmt hi' hm' hc hs =>
          hJa4 _ m' (hJa3 _ m' (hJa2 _ m' (hJa1 st' m' hmt hi' hm' hc hs)))
    · simp only [show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide,
        ↓reduceIte, Prod.mk.injEq] at hexp; rw [← hexp.1, ← hexp.2] at hresReal
      refine jnz_np (by decide) (wp_fwd_join fun Ja4 hJa4 => ?_); fsimp [wpU]
      refine jnz_np (by decide) ?_
      refine stk5_load_word 3 s3 (by decide) rfl hfitL hm_stk (haddrJ 3 (by decide)) ?_
      refine stk5_load_word 4 s4 (by decide) rfl hfitL hm_stk (haddrJ 4 (by decide)) ?_
      refine lk_inst_was_shared_join env ops horigR hm_w fun _ => ?_
      apply wp_call_of_spec; apply env.hUpdLet; dsimp only [vals, Arg.val]
      refine ops.upd_let_ok horigR hs3R hs4R hresReal hm_pop fun out sw1 m1 hst1 hm1 hout => ?_
      rw [← (lkInstFromFn_ctors hne).2.2.2.1 nm ty val b nd, ← he] at hout
      exact lk_inst_post_upd_wp env ops (fr := ⟨orig, origp, foff, 2, s3, s4⟩) (rest := rest)
        hinv hfrEq hoom0 hhr1 hst1 (by rw [he]; rfl) hfoff32
        (by rw [he]; exact W.realE_mono hst1 horigR) hout (by fperm hm1)
        fun st' m' hmt hi' hm' hc hs =>
          hJa4 _ m' (hJa3 _ m' (hJa2 _ m' (hJa1 st' m' hmt hi' hm' hc hs)))
  | mdata md e' | proj sn idx e' =>
    rw [he] at hexp horigR horigB hstWf; subst hstWf; simp only [Prod.mk.injEq] at hexp
    rw [← hexp.1, ← hexp.2] at hresReal; dsimp only [lkExprTag]; fsimp [wpU]
    refine jnz_np (by decide) (lk_inst_ascent_bin_upd_wp env ops
      (fr := ⟨orig, origp, foff, 0, s3, s4⟩) (rest := rest) (JaOut := Ja2) hinv hfrEq hoom0 hhr1
      (by rw [he]; rfl) hfoff32 (by rw [he]; exact horigR) hm_w (fun Jo hJo => by
        fsimp [wpU]; first
        | (refine jnz_p rfl ?_; apply wp_call_of_spec; apply env.hUpdMd; dsimp only [vals, Arg.val]
           refine ops.upd_mdata_ok horigR hresReal hm_pop fun out sw1 m1 hst1 hm1 hout => ?_
           rw [← (lkInstFromFn_ctors hne).2.2.2.2.1 md e', ← he] at hout
           exact hJo out sw1 m1 hst1 (by fperm hm1) hout)
        | (refine jnz_np (by decide) ?_; apply wp_call_of_spec; apply env.hUpdProj
           dsimp only [vals, Arg.val]
           refine ops.upd_proj_ok horigR hresReal hm_pop fun out sw1 m1 hst1 hm1 hout => ?_
           rw [← (lkInstFromFn_ctors hne).2.2.2.2.2 sn idx e', ← he] at hout
           exact hJo out sw1 m1 hst1 (by fperm hm1) hout))
      fun st' m' hmt hi' hm' hcp' hsk' => hJa2 _ m' (hJa1 st' m' hmt hi' hm' hcp' hsk'))
  | _ => rw [he] at htailC; exact False.elim htailC
private theorem lk_inst_ascent_wp (env : LkInstEnv Γ) (ops : LkExprWorldOps W)
    {substExprs : List LkExpr} {B L Jc : Cont InstLoopTs} {st : LkInstLoopSt σ craw} {m : Mem 64}
    (hne : substExprs ≠ [])
    (hinv : LkInstLoopInv W s0 ext0 crawCap e0 (lkInstFromFn start substExprs rev) st)
    (hoom0 : st.oom = 0#32) (hhr1 : st.hasRes = 1#32) (hm : LkInstLoopMem W F1 st m)
    (hB : ∀ (bst : LkInstLoopSt σ craw) m',
      LkInstBrkInv W s0 ext0 crawCap e0 (lkInstFromFn start substExprs rev) bst →
      LkInstLoopMem W F1 bst m' → B bst.proj m')
    (hJc : InstContOk W s0 ext0 crawCap e0 (lkInstFromFn start substExprs rev) F1 st Jc) :
    wp Γ Q X (instAscentExpr rt e0p start n subst rev craw sraw B L Jc st.proj) m := by
  let f := lkInstFromFn start substExprs rev
  dsimp only [instAscentExpr, instIterExpr, instLoopRoot, kF, kLet, kCall, kJnzT, kJnzE,
    kGrpB0, kGrpE, lk_expr_instantiate_from_body, Blocks.get, LkInstLoopSt.proj]
  apply FC.Head.head_wp_cmp_eq rfl rfl; cases hfrEq : st.frames with
  | nil =>
    have hflen := hinv.2.2.2.2.2.2.1; rw [hfrEq] at hflen
    obtain ⟨_, hfrs, _, hhr1Ok⟩ := hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hoom0
    rw [hfrEq] at hfrs; rcases hfrs with ⟨htopE0, htopOff0⟩
    have htop0 : st.top = 0#64 := BitVec.eq_of_toNat_eq (by
      simp only [List.length_nil] at hflen; rw [show (0#64 : BitVec 64).toNat = 0 from rfl]; omega)
    exact jnz_t (beq_iff_eq.mpr htop0)
      (hB st m ⟨hinv, fun _ => ⟨hfrEq, by simpa [htopE0, htopOff0] using hhr1Ok hhr1⟩⟩ hm)
  | cons fr rest =>
    obtain ⟨htopNe0, hfitL, hfrWf, hexp, hresReal, hfoff32, hfoff1, haddrJ,
      hm_stk, hm_w, hm_pop⟩ := lk_inst_ascent_prep hinv hfrEq hoom0 hhr1 hm
    refine jnz_f (beq_false_of_ne htopNe0) ?_; fsimp [wpU]
    refine stk5_load_word 0 fr.origp (by decide) rfl hfitL hm_stk
      (by simpa using haddrJ 0 (by decide)) ?_
    refine stk5_load_word 1 fr.foff (by decide) rfl hfitL hm_stk (haddrJ 1 (by decide)) ?_
    refine stk5_load_word 2 (BitVec.ofNat 64 fr.st) (by decide) rfl hfitL hm_stk
      (haddrJ 2 (by decide)) ?_
    apply wp_call_of_spec; apply env.hTag; dsimp only [vals, Arg.val]
    refine ops.expr_tag_ok hfrWf.1 hm_w (wp_fwd_join fun Ja hJa => ?_)
    have hJa' : InstAscContOk W s0 ext0 crawCap e0 f F1 st Ja :=
      fun st' m' hmt hi' hm' hc hs => hJa _ m' (by
        dsimp only [wp, vals, Arg.val]; rw [← hc, ← hs]; exact hJc st' m' hmt hi' hm')
    have hbranch : (∃ fn arg, fr.orig = .app fn arg) ∨
        (∃ nm ty b bi, fr.orig = .lam nm ty b bi ∨ fr.orig = .forallE nm ty b bi) ∨
        (lkExprTag fr.orig ≠ 5#32 ∧ lkExprTag fr.orig ≠ 6#32 ∧ lkExprTag fr.orig ≠ 7#32 ∧
          match fr.orig with
          | .letE _ _ _ _ _ | .mdata _ _ | .proj _ _ _ => True | _ => False) := by
      have hwf := hfrWf.2.2; unfold LkInstFrame.StWf at hwf; cases he : fr.orig with
      | app _ _ => exact Or.inl ⟨_, _, rfl⟩
      | lam _ _ _ _ => exact Or.inr (Or.inl ⟨_, _, _, _, Or.inl rfl⟩)
      | forallE _ _ _ _ => exact Or.inr (Or.inl ⟨_, _, _, _, Or.inr rfl⟩)
      | letE _ _ _ _ _ | mdata _ _ | proj _ _ _ =>
        exact Or.inr (Or.inr ⟨by dsimp [lkExprTag]; decide, by dsimp [lkExprTag]; decide,
          by dsimp [lkExprTag]; decide, trivial⟩)
      | _ => rw [he] at hwf; exact False.elim hwf
    rcases hbranch with ⟨fn, arg, he⟩ | ⟨nm, ty, b, bi, hlf⟩ | ⟨hne5, hne6, hne7, htailC⟩
    · rcases fr with ⟨orig, origp, foff, fst, s3, s4⟩; rcases hfrWf with ⟨horigR, horigB, hstWf⟩
      dsimp only [LkInstFrame.expectChild] at hexp he; rw [he] at hexp horigR horigB hstWf
      rw [show lkExprTag orig = 5#32 from by rw [he]; rfl]
      fsimp [wpU]; refine jnz_p rfl (wp_fwd_join fun Ja1 hJa1 => ?_); fsimp [wpU]
      rcases hstWf with rfl | ⟨rfl, hs3R⟩
      · simp only [↓reduceIte, Prod.mk.injEq] at hexp; rw [← hexp.1, ← hexp.2] at hresReal
        refine jnz_p rfl ?_; let fr2 : LkInstFrame := ⟨orig, origp, foff, 1, st.res, s4⟩
        refine stk5_adv_store2 (fr := ⟨orig, origp, foff, 0, s3, s4⟩)
          (fr1 := ⟨orig, origp, foff, 1, s3, s4⟩) (fr2 := fr2) 3 (by decide) rfl rfl hfitL hm_stk
          haddrJ fun m1 hm1 => ?_
        apply wp_call_of_spec; apply env.hGet; dsimp only [vals, Arg.val]
        refine ops.expr_app_arg_ok horigR (by fperm hm1 :
          (W.Inv st.stW st.ext ⋆ (st.cb.mem ⋆ bytes st.stk _ ⋆ F1)) m1) fun argp hargR =>
          lk_inst_adv_finish fr2 hinv hfrEq hoom0 hhr1 rfl rfl rfl
            (by simp only [fr2, he]; exact Or.inr ⟨rfl, hresReal⟩)
            (by simp [fr2, LkInstFrame.expectChild, he]) hargR (by simp [fr2, he, lkExprFrameWork])
            hm1 fun st' m' hmt hi' hm' hc hs => hJa1 _ m' (hJa' st' m' hmt hi' hm' hc hs)
      · simp only [Nat.one_ne_zero, ↓reduceIte, Prod.mk.injEq] at hexp
        rw [← hexp.1, ← hexp.2] at hresReal; refine jnz_np (by decide) ?_
        refine stk5_load_word 3 s3 (by decide) rfl hfitL hm_stk (haddrJ 3 (by decide)) ?_
        refine lk_inst_was_shared_join env ops horigR hm_w fun _ => ?_
        apply wp_call_of_spec; apply env.hUpdApp; dsimp only [vals, Arg.val]
        refine ops.upd_app_ok horigR hs3R hresReal hm_pop fun out sw1 m1 hst1 hm1 hout => ?_
        rw [← (lkInstFromFn_ctors hne).1 fn arg, ← he] at hout
        exact lk_inst_post_upd_wp env ops (fr := ⟨orig, origp, foff, 1, s3, s4⟩)
          (rest := rest) hinv hfrEq hoom0 hhr1 hst1 (by rw [he]; rfl) hfoff32
          (by rw [he]; exact W.realE_mono hst1 horigR) hout (by fperm hm1)
          fun st' m' hmt hi' hm' hc hs => hJa1 _ m' (hJa' st' m' hmt hi' hm' hc hs)
    · rcases fr with ⟨orig, origp, foff, fst, s3, s4⟩; rcases hfrWf with ⟨horigR, horigB, hstWf⟩
      dsimp only [LkInstFrame.expectChild] at hexp hlf
      rcases hlf with he | he <;>
        (rw [he] at hexp horigR horigB hstWf
         rw [show lkExprTag orig = _ from by rw [he]]; dsimp only [lkExprTag]
         fsimp [wpU]; refine jnz_np (by decide) (wp_fwd_join fun Ja1 hJa1 => ?_)
         refine wp_join_state0 (α := Unit) (fun _ ml => m = ml)
           (fun _ _ _ hmEq => by
             subst hmEq; refine wp_fwd_join fun Ja2 hJa2 => ?_; fsimp [wpU]
             rcases hstWf with rfl | ⟨rfl, hs3R⟩
             · simp only [↓reduceIte, Prod.mk.injEq] at hexp; rw [← hexp.1, ← hexp.2] at hresReal
               refine jnz_p rfl ?_; let fr2 : LkInstFrame := ⟨orig, origp, foff, 1, st.res, s4⟩
               refine stk5_adv_store2 (fr := ⟨orig, origp, foff, 0, s3, s4⟩)
                 (fr1 := ⟨orig, origp, foff, 1, s3, s4⟩) (fr2 := fr2) 3 (by decide) rfl rfl hfitL
                 hm_stk haddrJ fun m1 hm1 => ?_
               apply wp_call_of_spec; apply env.hGet; dsimp only [vals, Arg.val]
               have hstepBody : ∀ bp, W.RealE st.stW b bp →
                   Ja2 (st.top, bp, foff + (1 : BitVec 64), 0#32, 0#64, st.oom, ()) m1 :=
                 fun bp hbR => by
                 dsimp only at hfoff1
                 exact lk_inst_adv_finish fr2 hinv hfrEq hoom0 hhr1 rfl rfl rfl
                   (by simp only [fr2, he]; exact Or.inr ⟨rfl, hresReal⟩)
                   (by simp only [fr2, LkInstFrame.expectChild, he, hfoff1, Nat.one_ne_zero,
                     ↓reduceIte]) hbR (by simp [fr2, he, lkExprFrameWork]) hm1
                   fun st' m' hmt hi' hm' hc hs =>
                     hJa2 _ m' (hJa1 _ m' (hJa' st' m' hmt hi' hm' hc hs))
               have hm1_w : (W.Inv st.stW st.ext ⋆ (st.cb.mem ⋆
                   bytes st.stk (bytes64 (framesWords (fr2 :: rest).reverse) ++ st.tail) ⋆ F1))
                   m1 := by fperm hm1
               first | exact ops.expr_lam_body_ok horigR hm1_w hstepBody
                     | exact ops.expr_forall_body_ok horigR hm1_w hstepBody
             · simp only [Nat.one_ne_zero, ↓reduceIte, Prod.mk.injEq] at hexp
               rw [← hexp.1, ← hexp.2] at hresReal; refine jnz_np (by decide) ?_
               refine stk5_load_word 3 s3 (by decide) rfl hfitL hm_stk (haddrJ 3 (by decide)) ?_
               refine lk_inst_ascent_bin_upd_wp env ops (fr := ⟨orig, origp, foff, 1, s3, s4⟩)
                 (rest := rest) (JaOut := Ja2) hinv hfrEq hoom0 hhr1 (by rw [he]; rfl) hfoff32
                 (by rw [he]; exact horigR) hm_w (fun Jo hJo => by
                   fsimp [wpU]; first
                   | (refine jnz_p rfl ?_; apply wp_call_of_spec; apply env.hUpdLam
                      dsimp only [vals, Arg.val]
                      refine ops.upd_lam_ok horigR hs3R hresReal hm_pop
                        fun out sw1 m1 hst1 hm1 hout => ?_
                      rw [← (lkInstFromFn_ctors hne).2.1 nm ty b bi, ← he] at hout
                      exact hJo out sw1 m1 hst1 (by fperm hm1) hout)
                   | (refine jnz_np (by decide) ?_; apply wp_call_of_spec; apply env.hUpdFor
                      dsimp only [vals, Arg.val]
                      refine ops.upd_forall_ok horigR hs3R hresReal hm_pop
                        fun out sw1 m1 hst1 hm1 hout => ?_
                      rw [← (lkInstFromFn_ctors hne).2.2.1 nm ty b bi, ← he] at hout
                      exact hJo out sw1 m1 hst1 (by fperm hm1) hout))
                 fun st' m' hmt hi' hm' hc hs =>
                   hJa2 _ m' (hJa1 _ m' (hJa' st' m' hmt hi' hm' hc hs)))
           fun Jb0 hJb0 => by sym => fsteps; tactic => exact hJb0 () m rfl)
    · apply FC.Head.head_wp_cmp_eq rfl rfl
      refine jnz_f (beq_false_of_ne hne5) (wp_fwd_join fun Ja1 hJa1 =>
        wp_join_state0 (α := Unit) (fun _ _ => False) (fun _ _ _ hf => False.elim hf) fun _ _ => ?_)
      apply FC.Head.head_wp_cmp_eq rfl rfl; refine jnz_f (beq_false_of_ne hne6) ?_
      apply FC.Head.head_wp_cmp_eq rfl rfl; refine jnz_f (beq_false_of_ne hne7) ?_
      dsimp only [Prod.fst]
      exact lk_inst_ascent_tail_wp (e0p := e0p) (n := n) (subst := subst) (sraw := sraw) (B := B)
        (L := L) (Jc := Jc) (Ja1 := Ja1) (fr := fr) (rest := rest) env ops hne hinv hfrEq hoom0
        hhr1 htailC hm fun st' m' hmt hi' hm' hc hs => hJa1 _ m' (hJa' st' m' hmt hi' hm' hc hs)
end InstLoopHelpers
/-! ## 8. Public WP Soundness Theorems (`instantiate_from`, `core`, `instantiate`, `rev`, `1`) -/
public section
theorem lk_expr_instantiate_from_wp (Γ : Env)
    (hMalloc : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec)
    (hBox : Γ.Has "lk_box" lkBoxSpec) (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hInc : Γ.Has "lk_inc" lkIncSpec) (hDec : Γ.Has "lk_dec" lkDecCoreSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec) (hMkBVar : Γ.Has "lk_expr_mk_bvar" lkExprMkBVarSpec)
    (hBvr : Γ.Has "lk_expr_loose_bvar_range" lkExprLooseBVarRangeSpec)
    (hLift : Γ.Has "lk_expr_lift_loose_bvars" lkExprLiftLooseBVarsSpec)
    (hUnsh : Γ.Has "lk_is_likely_unshared" lkIsLikelyUnsharedSpec)
    (hRepInit : Γ.Has "lk_rep_cache_init" lkRepCacheInitSpec)
    (hRepLk : Γ.Has "lk_rep_cache_lookup" lkRepCacheLookupSpec)
    (hRepIns : Γ.Has "lk_rep_cache_insert" lkRepCacheInsertSpec)
    (hRepDes : Γ.Has "lk_rep_cache_destroy" lkRepCacheDestroySpec)
    (hUpdApp : Γ.Has "lk_expr_update_app" lkExprUpdateAppSpec)
    (hUpdLam : Γ.Has "lk_expr_update_lam" (lkExprUpdateBinderSpec 6 29#32))
    (hUpdFor : Γ.Has "lk_expr_update_forall" (lkExprUpdateBinderSpec 7 31#32))
    (hUpdLet : Γ.Has "lk_expr_update_let" lkExprUpdateLetSpec)
    (hUpdMd : Γ.Has "lk_expr_update_mdata" lkExprUpdateMDataSpec)
    (hUpdProj : Γ.Has "lk_expr_update_proj" lkExprUpdateProjSpec) :
    ∀ xs m Q X, lkExprInstantiateFromSpec xs m Q X →
      Func.wp Γ lk_expr_instantiate_from.body xs m Q X := by
  have env : LkInstEnv Γ := ⟨hRealloc, hFree, hBox, hTag, hInc, hDec, hGet, hMkBVar, hBvr,
    hLift, hUnsh, hRepLk, hRepIns, hRepDes, hUpdApp, hUpdLam, hUpdFor, hUpdLet, hUpdMd, hUpdProj⟩
  dsimp [lk_expr_instantiate_from]
  rintro ⟨rt, e0p, start, n, subst, rev, ⟨⟩⟩ m0 Q X
    ⟨pool, σ, W, ops, s0, ext0, e0, substExprs, substPtrs, F, he0, hb0, hsubR, hnLen, hm0, hQ0⟩
  unfold Func.wp lk_expr_instantiate_from_body
  let f := lkInstFromFn start substExprs rev; let Fa := array64 subst substPtrs ⋆ F
  have hQ0' : ∀ (r : BitVec 64) (s' : σ) (m' : Mem 64), W.Step s0 s' → (W.Inv s' ext0 ⋆ Fa) m' →
      (r = 0#64 ∨ (r ≠ 0#64 ∧ W.RealE s' (f 0 e0) r)) → Q (r, ()) m' := fun r s' m' hst hm' hr =>
    hQ0 r s' m' hst (by dsimp only [Fa] at hm'; fperm hm') hr
  refine wp_join_state0 (α := Unit) (fun _ ml => m0 = ml ∧ f 0 e0 = e0) (fun _ _ _ ⟨hEq, hfeq⟩ => by
    subst hEq; apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
    refine W.inc_ok (W.valid_of_realE he0) (F := Fa) (by dsimp only [Fa]; fperm hm0)
      fun s1 m1 hst1 hm1 => hQ0' e0p s1 m1 hst1 hm1 ?_
    by_cases h0 : e0p = 0#64; exact Or.inl h0
    exact Or.inr ⟨h0, by rw [hfeq]; exact W.realE_mono hst1 he0⟩) fun Jsc hJsc => ?_
  fsimp [wpU]; by_cases hn0 : n = 0#64
  · refine jnz_p hn0 (hJsc () m0 ⟨rfl, ?_⟩)
    have hnil : substExprs = [] := List.eq_nil_of_length_eq_zero (by rw [hnLen, hn0]; rfl)
    exact instantiateFromPure_shortCircuit e0 start.toNat 0 substExprs (rev != 0#32) (Or.inr hnil)
  · have hsubNe : substExprs ≠ [] := fun h => by
      subst h; simp only [List.length_nil] at hnLen
      exact hn0 (BitVec.eq_of_toNat_eq hnLen.symm)
    refine jnz_np hn0 ?_; apply wp_call_of_spec; apply hBvr; dsimp only [vals, Arg.val]
    refine ops.expr_loose_bvar_range_ok he0 (F := Fa) (by dsimp only [Fa]; fperm hm0) ?_
    fsimp [wpU]; rw [bv64_bvr_ule_eq]
    by_cases hle : lkDataLooseBVarRange e0.data ≤ start.toNat
    · exact jnz_t (decide_eq_true hle)
        (hJsc () m0 ⟨rfl, lkInstFromFn_range_sc hb0 (by simpa using hle)⟩)
    · refine jnz_f (decide_eq_false hle) ?_
      apply wp_call_of_spec; apply hMalloc; dsimp only [vals, Arg.val]
      refine W.malloc_ok (F := Fa) (by dsimp only [Fa]; fperm hm0) fun craw m1 hresC => ?_
      rcases hresC with ⟨rfl, hm1⟩ | ⟨crawCap, hcraw0, hcrawLe, hcrawLt, _, hcrawNone, hm1⟩
      · fsimp [wpU]; exact jnz_p rfl (hQ0' 0#64 s0 m1 (W.step_refl _) hm1 (Or.inl rfl))
      · fsimp [wpU]; refine jnz_np hcraw0 ?_
        have hcrawLe' : 408 ≤ crawCap := by simpa using hcrawLe
        rw [region_split_at (p := craw) (a := 408) (b := crawCap) hcrawLe' (by omega)] at hm1
        let F2 := region (craw + 408#64) (crawCap - 408) ⋆ F
        let F1 := array64 subst substPtrs ⋆ F2
        have hF1eq : (region (craw + 408#64) (crawCap - 408) ⋆ Fa) = F1 := by
          dsimp only [Fa, F1, F2]; ac_rfl
        apply wp_call_of_spec; apply hRepInit; dsimp only [vals, Arg.val]
        refine lkRepCacheBuf_init W (f := f) (F := F1) hcraw0
          (by dsimp only [F1, F2, Fa] at hm1 ⊢; fperm hm1) fun cb0 m2 hcb0Es hcb0Wf hm2 => ?_
        apply wp_call_of_spec; apply hMalloc; dsimp only [vals, Arg.val]
        refine W.malloc_ok (F := cb0.mem ⋆ F1) (by fperm hm2) fun sraw m3 hresS => ?_
        rcases hresS with ⟨rfl, hm3⟩ | ⟨stkCap, hsraw0, hstkLe, hstkLt, hstkFit, hstkNone1, hm3⟩
        · fsimp [wpU]; refine jnz_p rfl ?_
          apply wp_call_of_spec; apply hRepDes; dsimp only [vals, Arg.val]
          refine ops.rep_cache_destroy_ok (F := F1) hcb0Wf (by fperm hm3)
            fun s4 m4 hst04 hm4 => ?_
          rw [ite_eq_left hcb0Es, ← hF1eq] at hm4
          apply wp_call_of_spec; apply hFree; dsimp only [vals, Arg.val]
          refine W.free_ok hcraw0 (by simp [AllocMap.insert])
            (region_craw_rejoin (F := Fa) hcrawLe' hcrawLt hm4) fun m5 hm5 => ?_
          rw [allocMap_erase_insert_self hcrawNone] at hm5
          exact hQ0' 0#64 s4 m5 hst04 hm5 (Or.inl rfl)
        · fsimp [wpU]; refine jnz_np hsraw0 ?_
          have hsrawCraw : sraw ≠ craw := fun h => by
            subst h; unfold AllocMap.insert at hstkNone1; simp at hstkNone1
          have hsrawNone0 : ext0 sraw = none := by
            unfold AllocMap.insert at hstkNone1; rwa [ite_eq_right hsrawCraw] at hstkNone1
          obtain ⟨bs0, hbs0Len, hm3u⟩ := region_sep_unpack (by fperm hm3 :
            (region sraw stkCap ⋆ (W.Inv s0 _ ⋆ cb0.mem ⋆ F1)) m3)
          let st0 : LkInstLoopSt σ craw :=
            ⟨32#64, sraw, 0#64, e0p, 0#64, 0#32, 0#64, 0#32, s0,
              AllocMap.insert (AllocMap.insert ext0 craw crawCap) sraw stkCap,
              cb0, stkCap, [], bs0, e0, 0⟩
          refine wp_while_record_break (brkTs := InstLoopTs) (lpTs := InstLoopTs)
            (β := LkInstLoopSt σ craw) (α := LkInstLoopSt σ craw)
            LkInstLoopSt.proj (LkInstBrkInv W s0 ext0 crawCap e0 f) (LkInstLoopMem W F1)
            LkInstLoopSt.proj LkInstLoopSt.meas
            (LkInstLoopInv W s0 ext0 crawCap e0 f) (LkInstLoopMem W F1) emp
            (fun B bst ml hbrk hml => lk_inst_after_loop_wp (e0p := e0p) (n := n) (subst := subst)
              (sraw := sraw) (B := B) env ops hcraw0 hcrawNone hcrawLe' hcrawLt hQ0' hbrk (by
                rw [sep_emp] at hml; unfold LkInstLoopMem at hml ⊢; rw [hF1eq]; exact hml))
            (fun B L stL ml hB ih hinvL hml => by
              rw [sep_emp] at hml; dsimp only [Blocks.get, LkInstLoopSt.proj]
              apply FC.Head.head_wp_cmp_eq rfl rfl
              rcases hinvL.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with hoom0 | ⟨hoom1, _⟩
              · refine jnz_t (beq_iff_eq.mpr hoom0) (wp_join_state (ts := InstLoopTs)
                  (α := LkInstLoopSt σ craw) LkInstLoopSt.proj
                  (fun st' m' => st'.meas < stL.meas ∧
                    LkInstLoopInv W s0 ext0 crawCap e0 f st' ∧ LkInstLoopMem W F1 st' m')
                  (fun _ st' m' ⟨hmt, hi', hm'⟩ => ih st' m' hmt hi' (by rw [sep_emp]; exact hm'))
                  fun Jc hJc => ?_)
                apply FC.Head.head_wp_cmp_eq rfl rfl
                rcases (hinvL.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hoom0).1 with hhr0 | hhr1
                · exact jnz_t (beq_iff_eq.mpr hhr0) (lk_inst_descent_wp (e0p := e0p)
                    (sraw := sraw) (B := B) (L := L) (Jc := Jc) env ops hb0 hsubR hnLen hsubNe
                    hinvL hoom0 hhr0 hml (fun st' m' hmt hi' hm' => ih st' m' hmt hi'
                      (by rw [sep_emp]; exact hm')) fun st' m' hmt hi' hm' =>
                      hJc st' m' ⟨hmt, hi', hm'⟩)
                · exact jnz_f (by dsimp only [Arg.val, Prod.fst, Prod.snd]; rw [hhr1]; decide)
                    (lk_inst_ascent_wp (e0p := e0p) (n := n) (subst := subst) (sraw := sraw)
                      (B := B) (L := L) (Jc := Jc) env ops hsubNe hinvL hoom0 hhr1 hml
                      (fun bst m' hbk hmb => hB bst m' hbk (by rw [sep_emp]; exact hmb))
                      fun st' m' hmt hi' hm' => hJc st' m' ⟨hmt, hi', hm'⟩)
              · exact jnz_f (by dsimp only [Arg.val, Prod.fst, Prod.snd]; rw [hoom1]; decide)
                  (hB stL ml ⟨hinvL, fun h => absurd (hoom1.symm.trans h) (by decide)⟩
                    (by rw [sep_emp]; exact hml)))
            fun _ _ _ hL => hL st0 m3
              ⟨W.step_refl _, hsraw0, hsrawCraw, hsrawNone0, by simp [cacheBaseExt, st0, hcb0Es],
                lkRepCacheBuf_wf_step W (W.step_refl _) (fun h => absurd hcb0Es h) hcb0Wf,
                rfl, by dsimp only [st0]; decide, by dsimp only [st0]; decide,
                by dsimp only [st0]; decide,
                by change 1280 ≤ stkCap at hstkLe; dsimp [st0]; omega,
                hstkLt, hstkFit, by simp [st0, hbs0Len], Or.inl rfl,
                fun _ => ⟨Or.inl rfl, ⟨rfl, rfl⟩, fun _ => ⟨he0, rfl⟩, fun h => by cases h⟩⟩
              (by rw [sep_emp]; unfold LkInstLoopMem; dsimp only [st0, List.reverse_nil,
                framesWords, List.flatMap_nil, bytes64, List.nil_append]; fperm hm3u)
theorem lk_expr_instantiate_core_wp (Γ : Env)
    (hFrom : Γ.Has "lk_expr_instantiate_from" lkExprInstantiateFromSpec) :
    ∀ xs m Q X, lkExprInstantiateCoreSpec xs m Q X →
      Func.wp Γ lk_expr_instantiate_core.body xs m Q X := by
  dsimp [lk_expr_instantiate_core]
  rintro ⟨rt, ep, n, subst, rev, ⟨⟩⟩ m Q X
    ⟨pool, σ, W, ops, s0, ext, e, substExprs, substPtrs, F, he, hb, hsubR, hnLen, hm, hQ⟩
  unfold Func.wp lk_expr_instantiate_core_body
  apply wp_call_of_spec; apply hFrom
  dsimp only [vals, Arg.val, lkExprInstantiateFromSpec, LkInstArrSpec]
  refine ⟨pool, σ, W, ops, s0, ext, e, substExprs, substPtrs, F, he, hb, hsubR, hnLen, hm,
    fun r s' m' hst hm' hr => hQ r s' m' hst hm'
      (by rwa [show (0 : BitVec 64).toNat = 0 from rfl, instantiateFromPure_zero_eq] at hr)⟩
theorem lk_expr_instantiate_wp (Γ : Env)
    (hCore : Γ.Has "lk_expr_instantiate_core" lkExprInstantiateCoreSpec) :
    ∀ xs m Q X, lkExprInstantiateSpec xs m Q X →
      Func.wp Γ lk_expr_instantiate.body xs m Q X := by
  dsimp [lk_expr_instantiate]
  rintro ⟨rt, ep, n, subst, ⟨⟩⟩ m Q X
    ⟨pool, σ, W, ops, s0, ext, e, substExprs, substPtrs, F, he, hb, hsubR, hnLen, hm, hQ⟩
  unfold Func.wp lk_expr_instantiate_body
  apply wp_call_of_spec; apply hCore
  dsimp only [vals, Arg.val, lkExprInstantiateCoreSpec, LkInstArrSpec]
  exact ⟨pool, σ, W, ops, s0, ext, e, substExprs, substPtrs, F, he, hb, hsubR, hnLen, hm,
    fun r s' m' hst hm' hr => hQ r s' m' hst hm'
      (by simpa [show ((0 : BitVec 32) != 0#32) = false by decide] using hr)⟩
theorem lk_expr_instantiate_rev_wp (Γ : Env)
    (hCore : Γ.Has "lk_expr_instantiate_core" lkExprInstantiateCoreSpec) :
    ∀ xs m Q X, lkExprInstantiateRevSpec xs m Q X →
      Func.wp Γ lk_expr_instantiate_rev.body xs m Q X := by
  dsimp [lk_expr_instantiate_rev]
  rintro ⟨rt, ep, n, subst, ⟨⟩⟩ m Q X
    ⟨pool, σ, W, ops, s0, ext, e, substExprs, substPtrs, F, he, hb, hsubR, hnLen, hm, hQ⟩
  unfold Func.wp lk_expr_instantiate_rev_body
  apply wp_call_of_spec; apply hCore
  dsimp only [vals, Arg.val, lkExprInstantiateCoreSpec, LkInstArrSpec]
  exact ⟨pool, σ, W, ops, s0, ext, e, substExprs, substPtrs, F, he, hb, hsubR, hnLen, hm,
    fun r s' m' hst hm' hr => hQ r s' m' hst hm'
      (by simpa [show ((1 : BitVec 32) != 0#32) = true by decide] using hr)⟩
theorem lk_expr_instantiate1_wp (Γ : Env)
    (hMalloc : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec)
    (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hBvr : Γ.Has "lk_expr_loose_bvar_range" lkExprLooseBVarRangeSpec)
    (hCore : Γ.Has "lk_expr_instantiate_core" lkExprInstantiateCoreSpec) :
    ∀ xs m Q X, lkExprInstantiate1Spec xs m Q X →
      Func.wp Γ lk_expr_instantiate1.body xs m Q X := by
  dsimp [lk_expr_instantiate1]
  rintro ⟨rt, ep, vp, ⟨⟩⟩ m0 Q X
    ⟨pool, σ, W, ops, s0, ext0, e0, v0, F, he0, hbe0, hv0, hbv0, hm0, hQ0⟩
  unfold Func.wp lk_expr_instantiate1_body
  apply wp_call_of_spec; apply hBvr; dsimp only [vals, Arg.val]
  refine ops.expr_loose_bvar_range_ok he0 hm0 ?_; fsimp [wpU]
  have hbvrLt := lkDataLooseBVarRange_lt e0.data
  by_cases hbvr0 : BitVec.ofNat 64 (lkDataLooseBVarRange e0.data) = 0#64
  · refine jnz_p hbvr0 ?_
    have hzero : lkDataLooseBVarRange e0.data = 0 := by
      have ht := congrArg BitVec.toNat hbvr0
      rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht
    apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
    refine W.inc_ok (W.valid_of_realE he0) hm0 fun s1 m1 hst1 hm1 => hQ0 ep s1 m1 hst1 hm1 ?_
    by_cases he00 : ep = 0#64; exact Or.inl he00
    refine Or.inr ⟨he00, ?_⟩
    rw [instantiatePure_data_shortCircuit e0 hbe0 0 [v0] false (Or.inl (by omega))]
    exact W.realE_mono hst1 he0
  · refine jnz_np hbvr0 ?_; apply wp_call_of_spec; apply hMalloc; dsimp only [vals, Arg.val]
    refine W.malloc_ok hm0 ?_
    rintro raw m1 (⟨rfl, hm1⟩ | ⟨cap, hraw0, hcapLe, hcapLt64, _, hrawNone, hm1⟩)
    · fsimp [wpU]; exact jnz_p rfl (hQ0 0#64 s0 m1 (W.step_refl _) hm1 (Or.inl rfl))
    · have hsp := region_split_at (p := raw) (a := 8) (b := cap) hcapLe (by omega); rw [hsp] at hm1
      obtain ⟨w0, hw0⟩ := sep_ex_l.mp (sep_mono (fun _ h => region_to_cell_bits (b := 8) h)
        (by fperm hm1 : (region raw 8 ⋆ (W.Inv s0 (AllocMap.insert ext0 raw cap) ⋆
          region (raw + 8#64) (cap - 8) ⋆ F)) m1))
      fsimp [wpU]; refine jnz_np hraw0 ?_
      rw [show raw + (0 : BitVec 64) * (8 : BitVec 64) = raw by
        change raw + 0#64 = raw; rw [BitVec.add_zero]]
      obtain ⟨hok, hm2⟩ := store_cell64 vp hw0; refine ⟨hok, ?_⟩
      apply wp_call_of_spec; apply hCore
      dsimp only [vals, Arg.val, lkExprInstantiateCoreSpec, LkInstArrSpec]
      refine ⟨pool, σ, W, ops, s0, AllocMap.insert ext0 raw cap, e0, [v0], [vp],
        region (raw + 8#64) (cap - 8) ⋆ F, he0, hbe0, ⟨hv0, hbv0, trivial⟩, rfl,
        by rw [show array64 raw [vp] = cell64 raw vp by simp [array64, sep_emp]]; fperm hm2,
        fun r s1 m3 hst1 hm3 hr => ?_⟩
      have hm3_reg : (W.Inv s1 (AllocMap.insert ext0 raw cap) ⋆ region raw cap ⋆ F) m3 := by
        rw [show array64 raw [vp] = bytes raw (Int.toBytes 8 vp.toInt) by
          simp [array64, sep_emp, ProofsCoreAlgLevel.cell64_eq_bytes]] at hm3
        have h3r := bytes_to_region_sep (Int.toBytes_length 8 vp.toInt) hm3
        rw [hsp]; fperm h3r
      apply wp_call_of_spec; apply hFree; dsimp only [vals, Arg.val]
      refine W.free_ok hraw0 (by simp [AllocMap.insert]) hm3_reg fun m4 hm4 => ?_
      rw [allocMap_erase_insert_self hrawNone] at hm4
      exact hQ0 r s1 m4 hst1 hm4
        (by simpa [show ((0 : BitVec 32) != 0#32) = false by decide] using hr)

end

end LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgInstantiate2
