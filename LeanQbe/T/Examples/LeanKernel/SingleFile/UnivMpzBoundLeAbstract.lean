/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeInst
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermAlgExt1
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpBind
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 Inclusive-MPZ `lower_loose_bvars` & `abstract` WPs (`SingleFile/UnivMpzBoundLeAbstract`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`) inclusive-MPZ
(`LkAlgHeapInvLe`) compiled C0 WPs for `lk_expr_lower_loose_bvars` and `lk_expr_abstract`, plus
the `lk_lctx_mk_{binding,pi,lambda}` specs (`sfMsMk{Binding,Pi,Lambda}LeSpec`)!
-/

set_option autoImplicit false
set_option framecalc.check true
set_option Elab.async false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeAbstract

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeap
open LeanQbe.T.Std.BigNum LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.MpzBridge
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsContainers
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsContainers2
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsHashMap
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge2
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Core.Expr
open LeanQbe.T.Examples.LeanKernel.Core.Replace
open LeanQbe.T.Examples.LeanKernel.Core.Instantiate
open LeanQbe.T.Examples.LeanKernel.Core.Abstract
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsData
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Core.ProofsExpr
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel
  (bytes64_append region_sep_unpack bytes_to_region_sep bytes8_to_cell64 bytes_u64_realloc_eq)
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgCommon
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgPset
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgInstantiate (lkShiftBVarFn)
open LeanQbe.T.Examples.LeanKernel.Env.ProofsUpstreamBase
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState (SpecMono)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic (lkMDataDepth)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase (rcUnit)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase
  (LkRcInv rcAdd1 rcFull rcSupp)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInstBase
  (allocMapUnion LkHeapMpzBoundWf)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase (liveNameIn_upNameAt)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpCtors
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpCache
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpBase
  (LkHeapMpzBoundLe LkAlgHeapInvLe)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpInstCore hiding LkRcDfsLoopMem
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpBindCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpBind
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermAlgExt1
  (lkExprHasLooseBVarHeapSpec)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeCoreOps
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePin
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeCtors
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeCache
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeInstCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeInstAsc
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeInst
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivMpzBoundLeAbstract leaked arch imports: {arch.toList}"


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

private theorem wp_fwd_join_a {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {b : Tup Val ts → Expr Val Cont rs} {entry : Tup Cont [ts] → Expr Val Cont rs}
    (h : ∀ J : Cont ts, (∀ xs ml, wp Γ Q X (b xs) ml → J xs ml) → wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (.group (sig := [ts]) (fun _ => .cons b .nil) entry) m :=
  wp_join_group (fun xs ml => wp Γ Q X (b xs) ml) (fun _ _ _ hb => hb) h

private theorem region_sep_unpack_a {p : BitVec 64} {n : Nat} {F : Mem 64 → Prop} {m : Mem 64}
    (h : (region p n ⋆ F) m) : ∃ bs : List UInt8, bs.length = n ∧ (bytes p bs ⋆ F) m :=
  region_sep_unpack h

private theorem bytes_to_region_a {p : BitVec 64} {bs : List UInt8} {n : Nat} {F : Mem 64 → Prop}
    {m : Mem 64} (hlen : bs.length = n) (h : (bytes p bs ⋆ F) m) : (region p n ⋆ F) m := by
  have h1 := bytes_to_region_sep (A := emp) (B := F) hlen (by rw [emp_sep]; exact h)
  rw [emp_sep] at h1; exact h1


private theorem liveExprIn_maxSubMDataDepth_le_a {M : Nat} {H : LkHeapMap}
    (hmd : ∀ p e, LiveExprIn H p e → lkMDataDepth e ≤ M ∧ LkExprEmptyMData e) :
    ∀ {p : BitVec 64} {e : LkExpr}, LiveExprIn H p e → lkExprMaxSubMDataDepth e ≤ M := by
  intro p e he; induction e generalizing p with
  | app _ _ ihf iha => rcases he with ⟨_, _, _, hf, ha⟩; exact Nat.max_le.mpr ⟨ihf hf, iha ha⟩
  | lam _ _ _ _ iht ihb | forallE _ _ _ _ iht ihb =>
      rcases he with ⟨_, _, _, _, _, ht, hb⟩; exact Nat.max_le.mpr ⟨iht ht, ihb hb⟩
  | letE _ _ _ _ _ iht ihv ihb =>
      rcases he with ⟨_, _, _, _, _, _, ht, hv, hb⟩
      exact Nat.max_le.mpr ⟨iht ht, Nat.max_le.mpr ⟨ihv hv, ihb hb⟩⟩
  | mdata _ _ ihe =>
      have h1 := (hmd p _ he).1
      rcases he with ⟨_, _, _, _, he'⟩
      exact Nat.max_le.mpr ⟨h1, ihe he'⟩
  | proj _ _ _ ihe => rcases he with ⟨_, _, _, _, _, _, he'⟩; exact ihe he'
  | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | lit _ => exact Nat.zero_le _

public section

/-! ## 2. `lk_expr_lower_loose_bvars` Exact-RC `LkTwoZoneExtInv` WP -/

/-- Exact-RC WP spec of `lk_expr_lower_loose_bvars(rt, e, s, d)` on `LkTwoZoneExtInv` +
`LkAlgHeapInvLe`, preserving `LkHeapPin H H'` (`H ⊆_heap H'` on all branches including OOM). -/
@[expose] def lkExprLowerLooseBVarsLeSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (rt, ep, s, d, ()) m Q _ =>
    ∃ (M : Nat) (H : LkHeapMap) (R : BitVec 64 → Nat) (ext : AllocMap)
      (e : LkExpr) (F : Mem 64 → Prop),
      LkExtFramed ext F ∧ LkAlgHeapInvLe M H R ∧ LiveExprIn H ep e ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m ∧
      ∀ r H' m', LkHeapPin H H' →
        LkAlgHeapInvLe M H' (if r = 0#64 then R else rcAdd1 R r) →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' →
        (r ≠ 0#64 → LiveExprIn H' r (e.lowerLooseBVarsPure s.toNat d.toNat)) → Q (r, ()) m'

theorem lkExprLowerLooseBVarsLeSpec_xfree : lkExprLowerLooseBVarsLeSpec.XFree := by xfree

theorem lkExprLowerLooseBVarsLeSpec_mono : SpecMono lkExprLowerLooseBVarsLeSpec := by
  rintro ⟨rt, ep, s, d, ⟨⟩⟩ m Q1 Q2 _ _ ⟨M, H, R, ext, e, F, hFr, hSt, he, hm, hQ⟩ himp
  exact ⟨M, H, R, ext, e, F, hFr, hSt, he, hm,
    fun r H' m' hPin hSt' hm' hr => himp _ _ (hQ r H' m' hPin hSt' hm' hr)⟩

theorem lk_expr_lower_loose_bvars_le_wp (Γ : Env)
    (hCore : Γ.Has "lk_expr_shift_loose_bvars_core" lkExprShiftLooseBVarsCoreLeSpec) :
    ∀ xs m Q X, lkExprLowerLooseBVarsLeSpec xs m Q X →
      Func.wp Γ lk_expr_lower_loose_bvars.body xs m Q X := by
  dsimp [lk_expr_lower_loose_bvars]; rintro ⟨rt, ep, s, d, ⟨⟩⟩ m Q X
    ⟨M, H, R, ext, e, F, hFr, hSt, he, hm, hQ⟩
  unfold Func.wp lk_expr_lower_loose_bvars_body
  apply wp_call_of_spec; apply hCore; dsimp only [vals, Arg.val, lkExprShiftLooseBVarsCoreLeSpec]
  exact ⟨M, H, R, ext, e, F, hFr, hSt, he, hm, fun r H' m' hPin hSt' hm' hr =>
    hQ r H' m' hPin hSt' hm'
      (by simpa [lkShiftBVarFn, show (1 : BitVec 32) ≠ 0#32 by decide] using hr)⟩


/-! ## 4. `lk_expr_abstract` Exact-RC `LkTwoZoneExtInv` WP (`lk_expr_abstract_le_wp`) -/

/-- Exact-RC WP spec of `lk_expr_abstract(rt, pool, e, n, subst)` on `LkTwoZoneExtInv` +
`LkAlgHeapInvLe`, preserving fixed `M` and `H ⊆_heap H'` unconditionally (including OOM)! -/
@[expose] def lkExprAbstractLeSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (rt, _pool, ep, n, subst, ()) m Q _ =>
    ∃ (M : Nat) (H : LkHeapMap) (R : BitVec 64 → Nat) (ext : AllocMap) (e : LkExpr)
      (substExprs : List LkExpr) (substPtrs : List (BitVec 64)) (F : Mem 64 → Prop),
      LkExtFramed ext (array64 subst substPtrs ⋆ F) ∧ LkAlgHeapInvLe M H R ∧
      LiveExprIn H ep e ∧ LkExprListLiveBvr H substExprs substPtrs ∧
      substExprs.length = n.toNat ∧ 8 * substPtrs.length < 2 ^ 64 ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ array64 subst substPtrs ⋆ F) m ∧
      ∀ r H' m', H ⊆_heap H' →
        LkAlgHeapInvLe M H' (if r = 0#64 then R else rcAdd1 R r) →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ array64 subst substPtrs ⋆ F) m' →
        (r ≠ 0#64 → LiveExprIn H' r (e.abstractPure 0 substExprs)) → Q (r, ()) m'

theorem lkExprAbstractLeSpec_xfree : lkExprAbstractLeSpec.XFree := by xfree

theorem lkExprAbstractLeSpec_mono : SpecMono lkExprAbstractLeSpec := by
  rintro ⟨rt, pool, ep, n, subst, ⟨⟩⟩ m Q1 Q2 _ _
    ⟨M, H, R, ext, e, ss, ps, F, hFr, hSt, he, hsub, hlen, hfit, hm, hQ⟩ himp
  exact ⟨M, H, R, ext, e, ss, ps, F, hFr, hSt, he, hsub, hlen, hfit, hm,
    fun r H' m' hle hSt' hm' hr => himp _ _ (hQ r H' m' hle hSt' hm' hr)⟩

end

/-! ### Private `lk_expr_abstract` Pure & Exact-RC DFS Helpers -/

private theorem lkAbstractScan_drop_cons (off n : Nat) (e : LkExpr) (ss : List LkExpr)
    {j : Nat} (hj : j < ss.length) :
    lkAbstractScan off n e (ss.drop j) j =
      match lkAbstractScan off n e (ss.drop (j + 1)) (j + 1) with
      | some idx => some idx
      | none =>
        match e, ss[j] with
        | .fvar n1, .fvar n2 => if n1 == n2 then some (off + n - j - 1) else none
        | .mvar n1, .mvar n2 => if n1 == n2 then some (off + n - j - 1) else none
        | _, _ => none := by
  rw [List.drop_eq_getElem_cons hj]; rfl

private theorem lkAbsPure_ctors (ss : List LkExpr) (hne : ss ≠ []) (off : Nat) :
    (∀ fn a, (LkExpr.app fn a).abstractPure off ss =
      .app (fn.abstractPure off ss) (a.abstractPure off ss)) ∧
    (∀ nm t b bi, (LkExpr.lam nm t b bi).abstractPure off ss =
      .lam nm (t.abstractPure off ss) (b.abstractPure (off + 1) ss) bi) ∧
    (∀ nm t b bi, (LkExpr.forallE nm t b bi).abstractPure off ss =
      .forallE nm (t.abstractPure off ss) (b.abstractPure (off + 1) ss) bi) ∧
    (∀ nm t v b nd, (LkExpr.letE nm t v b nd).abstractPure off ss =
      .letE nm (t.abstractPure off ss) (v.abstractPure off ss) (b.abstractPure (off + 1) ss) nd) ∧
    (∀ md e', (LkExpr.mdata md e').abstractPure off ss = .mdata md (e'.abstractPure off ss)) ∧
    (∀ sn i e', (LkExpr.proj sn i e').abstractPure off ss =
      .proj sn i (e'.abstractPure off ss)) := by
  have hem : ss.isEmpty = false := by cases ss with | nil => exact absurd rfl hne | cons _ _ => rfl
  refine ⟨fun _ _ => ?_, fun _ _ _ _ => ?_, fun _ _ _ _ => ?_, fun _ _ _ _ _ => ?_,
    fun _ _ => ?_, fun _ _ _ => ?_⟩ <;> simp [LkExpr.abstractPure, hem]

private theorem lkMDataDepth_abs_le (ss : List LkExpr) :
    ∀ off u, lkMDataDepth (u.abstractPure off ss) ≤ lkMDataDepth u + 0 := by
  intro off u; simp only [Nat.add_zero]
  by_cases hem : ss.isEmpty = true
  · unfold LkExpr.abstractPure; rw [ite_eq_left hem]; exact Nat.le_refl _
  · induction u generalizing off with
    | mdata md c ih =>
      unfold LkExpr.abstractPure; rw [ite_eq_right hem]
      simp only [lkMDataDepth]; exact Nat.add_le_add_right (ih off) 1
    | fvar _ | mvar _ =>
      unfold LkExpr.abstractPure; rw [ite_eq_right hem]
      dsimp only; split <;> exact Nat.zero_le _
    | _ => unfold LkExpr.abstractPure; rw [ite_eq_right hem]; exact Nat.zero_le _

private theorem tz_expr_hasFVar_ok {M : Nat} {rt p : BitVec 64} {e : LkExpr}
    {H : LkHeapMap} {R : BitVec 64 → Nat} {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i32]} {X : XPost} (hSt : LkAlgHeapInvLe M H R) (he : LiveExprIn H p e)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : Q (if e.structHasFVar then 1#32 else 0#32, ()) m) :
    lkExprHasFVarSpec (p, ()) m Q X := by
  have hinv := lkTwoZoneExt_to_liveHeapInv hm hSt.2.2.2.2.2.1
  obtain ⟨hdr, R0, hmem⟩ := lkLiveHeapInv_extract_expr_data hinv he
  have hinvD := (lkExpr_data_invariant e (liveExprIn_bvarBounded he)).2.1
  refine ⟨hdr, e.data, R0, hmem, ?_⟩; dsimp only; rw [hinvD]; exact hQ

private theorem tz_expr_hasEMVar_ok {M : Nat} {rt p : BitVec 64} {e : LkExpr}
    {H : LkHeapMap} {R : BitVec 64 → Nat} {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i32]} {X : XPost} (hSt : LkAlgHeapInvLe M H R) (he : LiveExprIn H p e)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : Q (if e.structHasExprMVar then 1#32 else 0#32, ()) m) :
    lkExprHasExprMVarSpec (p, ()) m Q X := by
  have hinv := lkTwoZoneExt_to_liveHeapInv hm hSt.2.2.2.2.2.1
  obtain ⟨hdr, R0, hmem⟩ := lkLiveHeapInv_extract_expr_data hinv he
  have hinvD := (lkExpr_data_invariant e (liveExprIn_bvarBounded he)).2.2.1
  refine ⟨hdr, e.data, R0, hmem, ?_⟩; dsimp only; rw [hinvD]; exact hQ

private theorem lkExprListLiveBvr_len {H : LkHeapMap} :
    ∀ {ss : List LkExpr} {ps : List (BitVec 64)}, LkExprListLiveBvr H ss ps → ss.length = ps.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, ⟨_, h⟩ => congrArg Nat.succ (lkExprListLiveBvr_len h)

private theorem lkExprListLiveBvr_get {H : LkHeapMap} :
    ∀ {ss : List LkExpr} {ps : List (BitVec 64)} {i : Nat},
      LkExprListLiveBvr H ss ps → (hs : i < ss.length) → (hp : i < ps.length) →
      LiveExprIn H (ps[i]'hp) (ss[i]'hs)
  | _ :: _, _ :: _, 0, ⟨h0, _⟩, _, _ => h0
  | _ :: _, _ :: _, _ + 1, ⟨_, hr⟩, hs, hp =>
    lkExprListLiveBvr_get hr (Nat.lt_of_succ_lt_succ hs) (Nat.lt_of_succ_lt_succ hp)

private theorem lkExprListLiveBvr_mono {H H' : LkHeapMap} (hle : H ⊆_heap H') :
    ∀ {ss : List LkExpr} {ps : List (BitVec 64)},
      LkExprListLiveBvr H ss ps → LkExprListLiveBvr H' ss ps
  | [], [], _ => trivial
  | _ :: _, _ :: _, ⟨h1, hr⟩ => ⟨liveExprIn_mono hle h1, lkExprListLiveBvr_mono hle hr⟩

private theorem dfsFramesWords_len_a (frames : List LkRcDfsFrame) :
    (dfsFramesWords frames).length = 5 * frames.length := by
  induction frames with
  | nil => rfl
  | cons _ _ ih =>
    simp only [dfsFramesWords, List.flatMap_cons, List.length_append, List.length_cons,
      LkRcDfsFrame.words, List.length_nil] at ih ⊢; omega

private def absLoopRoot (rt pool e0p n subst craw sraw : BitVec 64) : E64d :=
  lk_expr_abstract_body Val Cont (rt, pool, e0p, n, subst, ())
  |> kGrpED (ts := []) (fun _ _ => True) |> kFD
  |> kGrpB0D (ts := []) (fun _ _ => True) ()
  |> kCallD (bs := [i64]) (craw, ()) |> kFD |> kCallD (bs := []) ()
  |> kLetD (ts := [i64]) (1280#64, ()) |> kCallD (bs := [i64]) (sraw, ()) |> kFD

private def absLeafScanExpr (rt pool n subst craw : BitVec 64)
    (B L Jc : Cont DfsLoopTs) (Jd3 : Cont DfsDescTs)
    (tag : BitVec 32) (st : Tup Val DfsLoopTs) : E64d :=
  absLoopRoot rt pool 0#64 n subst craw 0#64 |> kGrpED B |> kGrpB0D L st
  |> kLetD (ts := [Ty.bool]) (true, ()) |> kJnzTD |> kGrpED Jc
  |> kLetD (ts := [Ty.bool]) (true, ()) |> kJnzTD |> kGrpED (ts := DfsDescTs) (fun _ _ => True)
  |> kGrpB0D (ts := []) (fun _ _ => True) ()
  |> kGrpB0D (ts := [i64]) (fun _ _ => True) (0#64, ())
  |> kGrpED (ts := DfsDescTs) (fun _ _ => True) |> kFD
  |> kCallD (bs := [i32]) (tag, ()) |> kGrpED Jd3
  |> kGrpB0D (ts := []) (fun _ _ => True) ()

private theorem abs_leaf_scan_wp {Γ : Env}
    (hBox : Γ.Has "lk_box" lkBoxSpec) (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hInc : Γ.Has "lk_inc" lkIncSpec) (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hNameEq : Γ.Has "lk_name_eq" Env.ProofsUpstreamBase.lkNameEqSpec)
    (hMkBVar : Γ.Has "lk_expr_mk_bvar" lkExprMkBVarExtSpec)
    {M : Nat} {rt pool n subst craw : BitVec 64} {crawCap : Nat}
    {H0 : LkHeapMap} {R0 : BitVec 64 → Nat} {ext0 : AllocMap}
    {e0 : LkExpr} {ss : List LkExpr} {ps : List (BitVec 64)} {F : Mem 64 → Prop}
    {B L Jc : Cont DfsLoopTs} {Jd3 : Cont DfsDescTs}
    {stL : LkRcDfsSt craw} {curNm : LkName} {ml : Mem 64} {Q : Post [i64]} {X : XPost}
    (hsubR : LkExprListLiveBvr H0 ss ps) (hnLen : ss.length = n.toNat)
    (hfit8 : 8 * ps.length < 2 ^ 64) (hsubNe : ss ≠ [])
    (hinvL : LkLeDfsLoopInv M H0 R0 ext0 crawCap e0 (fun off u => u.abstractPure off ss) stL)
    (hoom0 : stL.oom = 0#32) (hhr0 : stL.hasRes = 0#32)
    (hoffEq : stL.off.toNat = stL.topOff) (hcurH : LiveExprIn stL.H stL.cur stL.topE)
    (hml_w : (LkTwoZoneExtInv rt stL.H LkPersistMap.empty stL.ext ⋆
      (stL.cb.mem ⋆ bytes stL.stk (bytes64 (dfsFramesWords stL.frames.reverse) ++ stL.tail) ⋆
        (region (craw + 408#64) (crawCap - 408) ⋆ (array64 subst ps ⋆ F)))) ml)
    (hJd3' : DfsDescContOkLe M H0 R0 ext0 crawCap e0 (fun off u => u.abstractPure off ss) rt
      (region (craw + 408#64) (crawCap - 408) ⋆ (array64 subst ps ⋆ F)) stL Jd3)
    (hleaf : (stL.topE = .fvar curNm ∧ lkExprTag stL.topE = 1#32) ∨
      (stL.topE = .mvar curNm ∧ lkExprTag stL.topE = 2#32)) :
    wp Γ Q X (absLeafScanExpr rt pool n subst craw B L Jc Jd3
      (lkExprTag stL.topE) stL.proj) ml := by
  let f : Nat → LkExpr → LkExpr := fun off u => u.abstractPure off ss
  let Fa := array64 subst ps ⋆ F
  let F1 := region (craw + 408#64) (crawCap - 408) ⋆ Fa
  dsimp only [absLeafScanExpr, absLoopRoot, kFD, kLetD, kCallD, kJnzTD, kJnzED,
    kGrpB0D, kGrpED, lk_expr_abstract_body, Blocks.get, LkRcDfsSt.proj]
  obtain ⟨_, hfrs, _, _⟩ := hinvL.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hoom0
  have hcurNmC : ∃ nmP, LiveNameIn stL.H nmP curNm ∧
      ∃ sc, LkTwoZoneCtor stL.H LkPersistMap.empty stL.cur
        (lkExprTag stL.topE).toNat [nmP] sc := by
    rcases hleaf with ⟨he, ht⟩ | ⟨he, ht⟩ <;> rw [he] at hcurH <;>
      rcases hcurH with ⟨nmP, hc, hnm⟩
    · exact ⟨nmP, hnm, _, by rw [ht]; exact hc⟩
    · exact ⟨nmP, hnm, _, by rw [ht]; exact hc⟩
  obtain ⟨nmP, hnmP, _, hcLeaf⟩ := hcurNmC
  apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
  refine tz_ctor_get_ok_le hinvL.2.1 hcLeaf (idx := 0#32) (by simp) hml_w ?_
  dsimp only [List.getElem_cons_zero]
  have hsubH := lkExprListLiveBvr_mono hinvL.1.1 hsubR
  have hpsLen : ss.length = ps.length := lkExprListLiveBvr_len hsubH
  let Rcur := dfsTotalRc R0 stL.cb stL.frames stL.oom stL.hasRes stL.res
  let sc := lkAbstractScan stL.off.toNat ss.length stL.topE
  have habsLeaf : f stL.topOff stL.topE =
      match sc ss 0 with | some idx => .bvar idx | none => stL.topE := by
    dsimp only [f, sc]; rw [← hoffEq]
    have hem : ss.isEmpty = false := by
      cases ss with | nil => exact absurd rfl hsubNe | cons _ _ => rfl
    rcases hleaf with ⟨he, _⟩ | ⟨he, _⟩ <;>
      (rw [he]; simp only [LkExpr.abstractPure, hem, Bool.false_eq_true,
        ↓reduceIte]; rfl)
  let Fl := stL.cb.mem ⋆
    bytes stL.stk (bytes64 (dfsFramesWords stL.frames.reverse) ++ stL.tail) ⋆ F1
  refine wp_while_record (ts := [i64, i64, i32])
    (α := BitVec 64 × BitVec 64 × BitVec 32 × LkHeapMap)
    (fun s => (s.1, s.2.1, s.2.2.1, ()))
    (fun s => if s.2.2.1 = 0#32 then s.2.1.toNat + 1 else 0)
    (fun ⟨r, j, fd, Hc⟩ => j.toNat ≤ ss.length ∧ LkHeapPin stL.H Hc ∧
      ((fd = 0#32 ∧ Hc = stL.H ∧ sc (ss.drop j.toNat) j.toNat = none) ∨
       (fd = 1#32 ∧
         LkAlgHeapInvLe M Hc (if r = 0#64 then Rcur else rcAdd1 Rcur r) ∧
         ∃ idx, sc ss 0 = some idx ∧
           (r = 0#64 ∨ LiveExprIn Hc r (.bvar idx)))))
    (fun ⟨_, _, _, Hc⟩ => LkTwoZoneExtInv rt Hc LkPersistMap.empty stL.ext) Fl
    (fun _L hL => hL (stL.res, n, 0#32, stL.H) ml
      ⟨by omega, lkHeapPin_refl stL.H,
       Or.inl ⟨rfl, rfl, by rw [← hnLen, List.drop_length]; rfl⟩⟩
      hml_w)
    fun _L ⟨r, j, fd, Hc⟩ m1 ⟨hjLe, hPinC, hstC⟩ hm1 ihS => ?_
  dsimp only [Blocks.get] at hjLe hPinC hstC hm1 ihS ⊢
  refine wp_join_state0 (α := Unit)
    (fun _ m' => m' = m1 ∧ (j = 0#64 ∨ fd ≠ 0#32)) ?_ (fun Jex hJex => ?_)
  · rintro _ _ m1' ⟨hmEq, hexit⟩
    have hm1' : (LkTwoZoneExtInv rt Hc LkPersistMap.empty stL.ext ⋆ Fl) m1' :=
      hmEq ▸ hm1
    refine wp_fwd_join_a fun Jp hJp => ?_; fsimp [wpU]
    rcases hstC with ⟨rfl, rfl, hnone⟩ | ⟨rfl, hStC, idx, hsome, hresB⟩
    · have hnone0 : sc ss 0 = none := by
        rcases hexit with rfl | hne
        · simpa using hnone
        · exact absurd rfl hne
      refine jnz_p rfl ?_
      apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
      refine lkAlgLe_inc hinvL.2.1 (liveExprIn_liveObjAt hcurH) hm1'
        fun m2 hle2 hSt2 hm2 => ?_
      have hRc1 : rcAdd1 Rcur stL.cur =
          dfsTotalRc R0 stL.cb stL.frames stL.oom 1#32 stL.cur := by
        funext q; dsimp only [Rcur]; unfold dfsTotalRc
        simp only [hoom0, hhr0, show (0#32 : BitVec 32) ≠ 1#32 by decide,
          and_false, and_true, ↓reduceIte, rcAdd1, rcUnit]; omega
      have hPin2 := lkHeapPin_incAtN stL.cur hinvL.1
      have hcb2 : lkRepCacheWfOn stL.cb stL.ext (stL.H.incAtN stL.cur 1) f := by
        rcases hinvL.2.2.2.2.2.2.1 with ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩
        exact ⟨a1, a2, a3, a4, a5, a6, a7, fun ent hE hk =>
          let ⟨e, hK, hV⟩ := a8 ent hE hk
          ⟨e, liveExprIn_mono hle2 hK, liveExprIn_mono hle2 hV⟩⟩
      have hfrs2 := dfsFramesOk_mono (Rbase := fun _ => 0)
        (hle2.to_on.anti fun _ _ => trivial) hfrs
      exact hJp (1#32, stL.cur, stL.oom, ()) m2 (by
        dsimp only [wp, vals, Arg.val]
        let stN : LkRcDfsSt craw :=
          { stL with hasRes := 1#32, res := stL.cur,
                     H := stL.H.incAtN stL.cur 1 }
        exact hJd3' stN m2
          (by dsimp only [stN, LkRcDfsSt.meas]; rw [hoom0, hhr0]
              simp only [↓reduceIte]
              rw [ite_eq_right (by decide : (1#32 : BitVec 32) ≠ 0#32)]
              have hpos : 0 < lkExprDfsWork stL.topE := by
                cases stL.topE <;> simp [lkExprDfsWork] <;> omega
              omega)
          ⟨hPin2, hRc1 ▸ hSt2, hinvL.2.2.1, hinvL.2.2.2.1, hinvL.2.2.2.2.1,
            hinvL.2.2.2.2.2.1, hcb2, hinvL.2.2.2.2.2.2.2.1,
            hinvL.2.2.2.2.2.2.2.2.1, hinvL.2.2.2.2.2.2.2.2.2.1,
            hinvL.2.2.2.2.2.2.2.2.2.2.1, hinvL.2.2.2.2.2.2.2.2.2.2.2.1,
            hinvL.2.2.2.2.2.2.2.2.2.2.2.2.1,
            hinvL.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
            hinvL.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
            hinvL.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, Or.inl hoom0,
            hinvL.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, fun _ =>
              ⟨Or.inr rfl, hfrs2, (fun h => by cases h),
               (fun _ => by
                 change LiveExprIn _ _ (f stL.topOff stL.topE)
                 rw [habsLeaf, hnone0]; exact liveExprIn_mono hle2 hcurH)⟩⟩
          (by unfold LkRcDfsLoopMem; dsimp only [Fl] at hm2; fperm hm2) rfl)
    · refine jnz_np (by decide) (wp_fwd_join_a fun Jf hJf => ?_); fsimp [wpU]
      have hPin01 := lkHeapPin_trans hinvL.1 hPinC
      have hcb' : lkRepCacheWfOn stL.cb stL.ext Hc f := by
        rcases hinvL.2.2.2.2.2.2.1 with ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩
        exact ⟨a1, a2, a3, a4, a5, a6, a7, fun ent hE hk =>
          let ⟨e, hK, hV⟩ := a8 ent hE hk
          ⟨e, liveExprIn_mono hPinC.1 hK, liveExprIn_mono hPinC.1 hV⟩⟩
      by_cases hr0 : r = 0#64
      · rw [ite_eq_left hr0] at hStC
        have hRcO : Rcur =
            dfsTotalRc R0 stL.cb stL.frames 1#32 stL.hasRes r := by
          funext q; dsimp only [Rcur]; unfold dfsTotalRc
          simp only [hhr0, show (0#32 : BitVec 32) ≠ 1#32 by decide,
            show (1#32 : BitVec 32) ≠ 0#32 by decide, and_false, ↓reduceIte]
        exact jnz_p hr0 (hJf _ m1' (by
          dsimp only [wp, vals, Arg.val]
          exact hJp _ m1' (by
            dsimp only [wp, vals, Arg.val]
            exact hJd3' { stL with res := r, oom := 1#32, H := Hc } m1'
              (by dsimp only [LkRcDfsSt.meas]; rw [hoom0, hhr0]; simp)
              ⟨hPin01, hRcO ▸ hStC, hinvL.2.2.1, hinvL.2.2.2.1, hinvL.2.2.2.2.1,
                hinvL.2.2.2.2.2.1, hcb', hinvL.2.2.2.2.2.2.2.1,
                hinvL.2.2.2.2.2.2.2.2.1, hinvL.2.2.2.2.2.2.2.2.2.1,
                hinvL.2.2.2.2.2.2.2.2.2.2.1, hinvL.2.2.2.2.2.2.2.2.2.2.2.1,
                hinvL.2.2.2.2.2.2.2.2.2.2.2.2.1,
                hinvL.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                hinvL.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                hinvL.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, Or.inr rfl,
                hinvL.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, fun h => by cases h⟩
              (by unfold LkRcDfsLoopMem; dsimp only [Fl] at hm1'; fperm hm1')
              rfl)))
      · rw [ite_eq_right hr0] at hStC
        have hbvrH : LiveExprIn Hc r (.bvar idx) := hresB.resolve_left hr0
        have hRc1 : rcAdd1 Rcur r =
            dfsTotalRc R0 stL.cb stL.frames stL.oom 1#32 r := by
          funext q; dsimp only [Rcur]; unfold dfsTotalRc
          simp only [hoom0, hhr0, show (0#32 : BitVec 32) ≠ 1#32 by decide,
            and_false, and_true, ↓reduceIte, rcAdd1, rcUnit]; omega
        have hfrs' := dfsFramesOk_mono (Rbase := fun _ => 0)
          (hPinC.1.to_on.anti fun _ _ => trivial) hfrs
        exact jnz_np hr0 (hJf _ m1' (by
          dsimp only [wp, vals, Arg.val]
          exact hJp _ m1' (by
            dsimp only [wp, vals, Arg.val]
            exact hJd3' { stL with hasRes := 1#32, res := r, H := Hc } m1'
              (by dsimp only [LkRcDfsSt.meas]; rw [hoom0, hhr0]
                  simp only [↓reduceIte]
                  rw [ite_eq_right (by decide : (1#32 : BitVec 32) ≠ 0#32)]
                  have hpos : 0 < lkExprDfsWork stL.topE := by
                    cases stL.topE <;> simp [lkExprDfsWork] <;> omega
                  omega)
              ⟨hPin01, hRc1 ▸ hStC, hinvL.2.2.1, hinvL.2.2.2.1, hinvL.2.2.2.2.1,
                hinvL.2.2.2.2.2.1, hcb', hinvL.2.2.2.2.2.2.2.1,
                hinvL.2.2.2.2.2.2.2.2.1, hinvL.2.2.2.2.2.2.2.2.2.1,
                hinvL.2.2.2.2.2.2.2.2.2.2.1, hinvL.2.2.2.2.2.2.2.2.2.2.2.1,
                hinvL.2.2.2.2.2.2.2.2.2.2.2.2.1,
                hinvL.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                hinvL.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                hinvL.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, Or.inl hoom0,
                hinvL.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, fun _ =>
                  ⟨Or.inr rfl, hfrs', (fun h => by cases h),
                   (fun _ => by
                     change LiveExprIn _ _ (f stL.topOff stL.topE)
                     rw [habsLeaf, hsome]; exact hbvrH)⟩⟩
              (by unfold LkRcDfsLoopMem; dsimp only [Fl] at hm1'; fperm hm1')
              rfl)))
  · by_cases hj0 : j = 0#64
    · subst hj0; fsimp [wpU]
      exact jnz_f (by decide) (hJex () m1 ⟨rfl, Or.inl rfl⟩)
    · have hjPos : 0 < j.toNat :=
        Nat.pos_of_ne_zero fun h => hj0 (BitVec.eq_of_toNat_eq h)
      have hgt : (0#64 : BitVec 64).ult j = true := by simp [BitVec.ult, hjPos]
      rcases hstC with ⟨rfl, rfl, hnone⟩ | ⟨rfl, _⟩
      · have hj1Nat : (j - 1#64).toNat = j.toNat - 1 := by
          rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
            change 1 ≤ j.toNat; omega))]; rfl
        have hj1Lt : (j - 1#64).toNat < ss.length := by omega
        have hld : loadVal m1 i64 (subst + (j - 1#64) * 8#64) =
            some (ps[(j - 1#64).toNat]'(by omega)) := by
          rw [bv64_mul8_d]
          exact loadVal_array64_at_d (p := subst) (xs := ps)
            (i := (j - 1#64).toNat) (by omega) hfit8
            (by dsimp only [Fl, F1, Fa] at hm1; fperm hm1)
        have hsjL := lkExprListLiveBvr_get hsubH hj1Lt (by omega)
        fsimp [wpU]
        refine jnz_t hgt (jnz_p rfl ⟨_, hld, ?_⟩)
        refine wp_join_state (ts := [i64, i32])
          (α := BitVec 64 × BitVec 32 × LkHeapMap)
          (fun p => (p.1, p.2.1, ()))
          (fun ⟨r', fd', H'⟩ m2 => LkHeapPin stL.H H' ∧
            ((fd' = 0#32 ∧ H' = stL.H ∧
              sc (ss.drop (j - 1#64).toNat) (j - 1#64).toNat = none) ∨
             (fd' = 1#32 ∧
               LkAlgHeapInvLe M H' (if r' = 0#64 then Rcur else rcAdd1 Rcur r') ∧
               ∃ idx, sc ss 0 = some idx ∧
                 (r' = 0#64 ∨ LiveExprIn H' r' (.bvar idx)))) ∧
            (LkTwoZoneExtInv rt H' LkPersistMap.empty stL.ext ⋆ Fl) m2)
          (fun _ ⟨r', fd', H'⟩ m2 ⟨hP', hS', hm2⟩ =>
            ihS (r', j - 1#64, fd', H') m2
              (by dsimp only; rw [hj1Nat]
                  by_cases hf : fd' = 0#32 <;> simp [hf] <;> omega)
              ⟨by rw [hj1Nat]; omega, hP', hS'⟩ hm2) fun Ji hJi => ?_
        have hnone' : lkAbstractScan stL.off.toNat ss.length stL.topE
            (ss.drop ((j - 1#64).toNat + 1)) ((j - 1#64).toNat + 1) = none := by
          dsimp only [sc] at hnone
          rwa [show (j - 1#64).toNat + 1 = j.toNat by omega]
        apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
        refine tz_expr_tag_ok_le hinvL.2.1 hsjL hm1 ?_; fsimp [wpU]
        by_cases htgEq : lkExprTag (ss[(j - 1#64).toNat]'hj1Lt) =
            lkExprTag stL.topE
        · refine jnz_p htgEq ?_
          have hsjNm : ∃ sNm sNmP,
              ((stL.topE = .fvar curNm ∧
                  ss[(j - 1#64).toNat]'hj1Lt = .fvar sNm) ∨
               (stL.topE = .mvar curNm ∧
                  ss[(j - 1#64).toNat]'hj1Lt = .mvar sNm)) ∧
              LiveNameIn stL.H sNmP sNm ∧
              ∃ scS, LkTwoZoneCtor stL.H LkPersistMap.empty
                (ps[(j - 1#64).toNat]'(by omega))
                (lkExprTag stL.topE).toNat [sNmP] scS := by
            rcases hleaf with ⟨hce, hte⟩ | ⟨hce, hte⟩ <;> rw [hte] at htgEq
            · cases hsj : ss[(j - 1#64).toNat]'hj1Lt <;>
                simp only [hsj, lkExprTag] at htgEq
              all_goals try (exact absurd htgEq (by decide))
              rw [hsj] at hsjL; rcases hsjL with ⟨sNmP, hcS, hsnm⟩
              exact ⟨_, sNmP, Or.inl ⟨hce, rfl⟩, hsnm, _,
                by rw [hte]; exact hcS⟩
            · cases hsj : ss[(j - 1#64).toNat]'hj1Lt <;>
                simp only [hsj, lkExprTag] at htgEq
              all_goals try (exact absurd htgEq (by decide))
              rw [hsj] at hsjL; rcases hsjL with ⟨sNmP, hcS, hsnm⟩
              exact ⟨_, sNmP, Or.inr ⟨hce, rfl⟩, hsnm, _,
                by rw [hte]; exact hcS⟩
          obtain ⟨sNm, sNmP, hpair, hsNmL, _, hcS⟩ := hsjNm
          apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
          refine tz_ctor_get_ok_le hinvL.2.1 hcS (idx := 0#32) (by simp) hm1 ?_
          dsimp only [List.getElem_cons_zero]
          have hLH := lkTwoZoneExt_to_liveHeapInv hm1 hinvL.2.1.2.2.2.2.2.1
          have hmpz31 : UnivTcDefEqDeltaWpBase.LkHeapMpzWf stL.H :=
            fun p o a s d ls c hp hpay => Nat.lt_of_le_of_lt
              (hinvL.2.1.2.2.2.2.1 p o a s d ls c hp hpay) (by decide)
          apply wp_call_of_spec; apply hNameEq; dsimp only [vals, Arg.val]
          refine ⟨sNm, curNm, liveNameIn_upNameAt hLH hmpz31 hsNmL,
            liveNameIn_upNameAt hLH hmpz31 hnmP, ?_⟩
          by_cases hnmEq : sNm = curNm
          · rw [ite_eq_left hnmEq]; fsimp [wpU]
            refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
            have hidxEq : stL.off.toNat + ss.length - (j - 1#64).toNat - 1 =
                stL.off.toNat + (ss.length - (j - 1#64).toNat - 1) := by omega
            have hscDrop : sc (ss.drop (j - 1#64).toNat) (j - 1#64).toNat =
                some (stL.off.toNat + (ss.length - (j - 1#64).toNat - 1)) := by
              dsimp only [sc]
              rw [lkAbstractScan_drop_cons _ _ _ _ hj1Lt, hnone']
              rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
                (rw [h1, h2]; simp only [beq_iff_eq, hnmEq, ↓reduceIte, hidxEq])
            have hsc0 : sc ss 0 =
                some (stL.off.toNat + (ss.length - (j - 1#64).toNat - 1)) := by
              have haux : ∀ d, d ≤ (j - 1#64).toNat →
                  sc (ss.drop ((j - 1#64).toNat - d))
                    ((j - 1#64).toNat - d) =
                    some (stL.off.toNat +
                      (ss.length - (j - 1#64).toNat - 1)) := by
                intro d; induction d with
                | zero => intro _; simpa using hscDrop
                | succ d' ihD =>
                  intro hd
                  dsimp only [sc] at ihD ⊢
                  rw [lkAbstractScan_drop_cons _ _ _ _ (by omega),
                    show (j - 1#64).toNat - (d' + 1) + 1 =
                      (j - 1#64).toNat - d' by omega,
                    ihD (by omega)]
              simpa using haux (j - 1#64).toNat (Nat.le_refl _)
            have hdelta : (n - (j - 1#64) - 1#64).toNat =
                ss.length - (j - 1#64).toNat - 1 := by
              have h1 : (n - (j - 1#64)).toNat = n.toNat - (j - 1#64).toNat :=
                BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega))
              rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
                change 1 ≤ (n - (j - 1#64)).toNat; rw [h1]; omega)), h1]
              change n.toNat - (j - 1#64).toNat - 1 = _; omega
            refine wp_join_state1 (t := i64)
              (α := BitVec 64 × LkHeapMap) Prod.fst
              (fun ⟨r', H'⟩ m2 => LkHeapPin stL.H H' ∧
                LkAlgHeapInvLe M H' (if r' = 0#64 then Rcur else rcAdd1 Rcur r') ∧
                (LkTwoZoneExtInv rt H' LkPersistMap.empty stL.ext ⋆ Fl) m2 ∧
                (r' = 0#64 ∨ LiveExprIn H' r'
                  (.bvar (stL.off.toNat + (ss.length - (j - 1#64).toNat - 1)))))
              (fun _ ⟨r', H'⟩ m2 ⟨hP', hS', hm2, hr'⟩ =>
                hJi (r', 1#32, H') m2
                  ⟨hP', Or.inr ⟨rfl, hS', _, hsc0, hr'⟩, hm2⟩) fun Jb hJb => ?_
            fsimp [wpU]
            by_cases hoffBig : (1048575#64 : BitVec 64).ule stL.off = true
            · exact jnz_t hoffBig (hJb (0#64, stL.H) m1
                ⟨lkHeapPin_refl _, by rw [ite_eq_left rfl]; exact hinvL.2.1,
                  hm1, Or.inl rfl⟩)
            · have hoffLt : stL.off.toNat < 1048575 := by
                have hf := Bool.eq_false_iff.mpr hoffBig
                unfold BitVec.ule at hf; simp at hf; exact hf
              refine jnz_f (Bool.eq_false_iff.mpr hoffBig) ?_
              have hsubMax : (1048575#64 - stL.off).toNat =
                  1048575 - stL.off.toNat := by
                rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
                  change stL.off.toNat ≤ 1048575; omega))]; rfl
              by_cases hdelBig :
                  (1048575#64 - stL.off).ule (n - (j - 1#64) - 1#64) = true
              · exact jnz_t hdelBig (hJb (0#64, stL.H) m1
                  ⟨lkHeapPin_refl _, by rw [ite_eq_left rfl]; exact hinvL.2.1,
                    hm1, Or.inl rfl⟩)
              · have hdelLt : ss.length - (j - 1#64).toNat - 1 <
                    1048575 - stL.off.toNat := by
                  have hf := Bool.eq_false_iff.mpr hdelBig
                  unfold BitVec.ule at hf; rw [hsubMax, hdelta] at hf
                  exact Nat.lt_of_not_le fun h => by
                    rw [decide_eq_true h] at hf; cases hf
                refine jnz_f (Bool.eq_false_iff.mpr hdelBig) ?_
                apply wp_call_of_spec; apply hBox; dsimp only [vals, Arg.val,
                  lkBoxSpec]
                let idxN := stL.off.toNat + (ss.length - (j - 1#64).toNat - 1)
                have hsumEq :
                    stL.off + (n - (j - (1 : BitVec 64)) - (1 : BitVec 64)) =
                      BitVec.ofNat 64 idxN := by
                  apply BitVec.eq_of_toNat_eq
                  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
                  change (stL.off.toNat + (n - (j - 1#64) - 1#64).toNat) %
                      2 ^ 64 = idxN % 2 ^ 64
                  rw [hdelta]
                rw [hsumEq]
                have hleSm : idxN ≤ lkMaxSmallNat := by
                  unfold lkMaxSmallNat; dsimp only [idxN]; omega
                apply wp_call_of_spec; apply hMkBVar; dsimp only [vals, Arg.val]
                exact lkAlgLe_expr_mk_bvar hinvL.2.1
                  (Or.inl (Or.inl ⟨hleSm, rfl⟩)) (isTaggedScalar_lkBox _) hm1
                  fun r' H' m2 hP' _ hS' hm2 hr' =>
                    hJb (r', H') m2 ⟨hP', hS', hm2,
                      if h0 : r' = 0#64 then Or.inl h0 else Or.inr (hr' h0)⟩
          · rw [ite_eq_right hnmEq]; fsimp [wpU]
            have hscNone : sc (ss.drop (j - 1#64).toNat) (j - 1#64).toNat =
                none := by
              dsimp only [sc]
              rw [lkAbstractScan_drop_cons _ _ _ _ hj1Lt, hnone']
              rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
                (rw [h1, h2]
                 simp only [beq_iff_eq, Ne.symm hnmEq, ↓reduceIte])
            exact ⟨fun h => absurd rfl h, fun _ =>
              hJi (r, 0#32, stL.H) m1
                ⟨lkHeapPin_refl _, Or.inl ⟨rfl, rfl, hscNone⟩, hm1⟩⟩
        · have hscNone : sc (ss.drop (j - 1#64).toNat) (j - 1#64).toNat =
              none := by
            dsimp only [sc]
            rw [lkAbstractScan_drop_cons _ _ _ _ hj1Lt, hnone']
            rcases hleaf with ⟨h1, h1t⟩ | ⟨h1, h1t⟩ <;>
              cases hsj : ss[(j - 1#64).toNat]'hj1Lt <;>
              simp [h1] <;>
              (rw [hsj, h1t] at htgEq; exact absurd rfl htgEq)
          exact jnz_np htgEq
            (hJi (r, 0#32, stL.H) m1
              ⟨lkHeapPin_refl _, Or.inl ⟨rfl, rfl, hscNone⟩, hm1⟩)
      · fsimp [wpU]
        exact jnz_t hgt (jnz_np (by decide)
          (hJex () m1 ⟨rfl, Or.inr (by decide)⟩))

public section

theorem lk_expr_abstract_le_wp (Γ : Env)
    (hMalloc : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec)
    (hBox : Γ.Has "lk_box" lkBoxSpec) (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hInc : Γ.Has "lk_inc" lkIncSpec) (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hNameEq : Γ.Has "lk_name_eq" Env.ProofsUpstreamBase.lkNameEqSpec)
    (hHasFVar : Γ.Has "lk_expr_has_fvar" lkExprHasFVarSpec)
    (hHasEMVar : Γ.Has "lk_expr_has_expr_mvar" lkExprHasExprMVarSpec)
    (hBvr : Γ.Has "lk_expr_loose_bvar_range" lkExprLooseBVarRangeSpec)
    (hMkBVar : Γ.Has "lk_expr_mk_bvar" lkExprMkBVarExtSpec)
    (hUnsh : Γ.Has "lk_is_likely_unshared" lkIsLikelyUnsharedSpec)
    (hRepInit : Γ.Has "lk_rep_cache_init" lkRepCacheInitSpec)
    (hRepLk : Γ.Has "lk_rep_cache_lookup" lkRepCacheLookupSpec)
    (hRepIns : Γ.Has "lk_rep_cache_insert" lkRepCacheInsertRcSpec)
    (hRepDes : Γ.Has "lk_rep_cache_destroy" lkRepCacheDestroyExtSpec)
    (hUpdApp : Γ.Has "lk_expr_update_app" lkExprUpdateAppExtSpec)
    (hUpdLam : Γ.Has "lk_expr_update_lam" (lkExprUpdateBinderExtSpec 6 29#32))
    (hUpdFor : Γ.Has "lk_expr_update_forall" (lkExprUpdateBinderExtSpec 7 31#32))
    (hUpdLet : Γ.Has "lk_expr_update_let" lkExprUpdateLetExtSpec)
    (hUpdMd : Γ.Has "lk_expr_update_mdata" lkExprUpdateMDataExtSpec)
    (hUpdProj : Γ.Has "lk_expr_update_proj" lkExprUpdateProjExtSpec) :
    ∀ xs m Q X, lkExprAbstractLeSpec xs m Q X → Func.wp Γ lk_expr_abstract.body xs m Q X := by
  have env : LkRcDfsEnv Γ := ⟨hRealloc, hFree, hBox, hTag, hInc, hDec, hGet, hBvr, hMkBVar,
    hUnsh, hRepLk, hRepIns, hRepDes, hUpdApp, hUpdLam, hUpdFor, hUpdLet, hUpdMd, hUpdProj⟩
  dsimp [lk_expr_abstract]; rintro ⟨rt, pool, e0p, n, subst, ⟨⟩⟩ m0 Q X
    ⟨M, H0, R0', ext0, e0, ss, ps, F, hFr0, hSt0', he0, hsubR, hnLen, hfit8, hm0, hQ0⟩
  obtain ⟨R0, hR0Le, hPinBase, hSt0, hPin0⟩ := lkPinBase_of_algLe hSt0'
  unfold Func.wp lk_expr_abstract_body
  let f : Nat → LkExpr → LkExpr := fun off u => u.abstractPure off ss
  let Fa := array64 subst ps ⋆ F
  have hMdBound : lkExprMaxSubMDataDepth e0 + 0 ≤ M := by
    simp only [Nat.add_zero]
    exact liveExprIn_maxSubMDataDepth_le_a hSt0.2.2.1 he0
  have hQ0' : ∀ r H' m', LkHeapPin H0 H' →
      LkAlgHeapInvLe M H' (if r = 0#64 then R0 else rcAdd1 R0 r) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext0 ⋆ Fa) m' →
      (r ≠ 0#64 → LiveExprIn H' r (f 0 e0)) → Q (r, ()) m' := fun r H' m' hPin' hSt' hm' hr =>
    hQ0 r H' m' hPin'.1
      (lkAlgLe_weaken_R (fun q => by by_cases h : r = 0#64 <;> simp [h, rcAdd1, hR0Le q]) hSt')
      (by dsimp only [Fa] at hm'; fperm hm') hr
  refine wp_join_state0 (α := Unit) (fun _ ml => m0 = ml ∧ f 0 e0 = e0) (fun _ _ _ ⟨hEq, hfeq⟩ => by
    subst hEq; apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
    refine lkAlgLe_inc hSt0 (liveExprIn_liveObjAt he0) (by fperm hm0)
      fun m1 hle1 hSt1 hm1 => ?_
    have he0Ne := (UnivTcCicRuntimeWpBase.liveExprIn_heap_some he0).1
    exact hQ0' e0p _ m1 (lkHeapPin_incAtN e0p hPin0) (by rw [ite_eq_right he0Ne]; exact hSt1) hm1
      fun _ => by rw [hfeq]; exact liveExprIn_mono hle1 he0) fun Jsc hJsc => ?_
  fsimp [wpU]; by_cases hn0 : n = 0#64
  · refine jnz_p hn0 (hJsc () m0 ⟨rfl, ?_⟩)
    have hnil : ss = [] := List.eq_nil_of_length_eq_zero (by rw [hnLen, hn0]; rfl)
    exact abstractPure_shortCircuit e0 0 ss (Or.inr hnil)
  · have hsubNe : ss ≠ [] := fun h => by
      subst h; simp only [List.length_nil] at hnLen; exact hn0 (BitVec.eq_of_toNat_eq hnLen.symm)
    refine jnz_np hn0 ?_
    refine wp_join_state0 (α := Unit) (fun _ ml => m0 = ml) (fun _ _ _ hEq => ?_)
      (fun Jw hJw => by
        apply wp_call_of_spec; apply hHasFVar; dsimp only [vals, Arg.val]
        refine tz_expr_hasFVar_ok hSt0 he0 (by fperm hm0) ?_; fsimp [wpU]
        cases hfv : e0.structHasFVar with
        | true => exact jnz_np (by decide) (hJw () m0 rfl)
        | false =>
          refine jnz_p rfl ?_; apply wp_call_of_spec; apply hHasEMVar; dsimp only [vals, Arg.val]
          refine tz_expr_hasEMVar_ok hSt0 he0 (by fperm hm0) ?_; fsimp [wpU]
          cases hmv : e0.structHasExprMVar with
          | true => exact jnz_np (by decide) (hJw () m0 rfl)
          | false =>
            exact jnz_p rfl (hJsc () m0
              ⟨rfl, abstractPure_shortCircuit e0 0 ss (Or.inl ⟨hfv, hmv⟩)⟩))
    subst hEq
    apply wp_call_of_spec; apply hMalloc; dsimp only [vals, Arg.val]
    refine lkTwoZoneExt_malloc_buf (F := Fa) (by fperm hm0) fun craw m1 hresC => ?_
    rcases hresC with ⟨rfl, hm1⟩ |
      ⟨crawCap, hcraw0, _, hcrawLe, _, _, _, hcrawFit, hcrawNone, _, hm1⟩
    · fsimp [wpU]
      exact jnz_p rfl (hQ0' 0#64 H0 m1 hPin0
        (by rw [ite_eq_left rfl]; exact hSt0) hm1 fun h => absurd rfl h)
    · fsimp [wpU]; refine jnz_np hcraw0 ?_
      have hcrawLe' : 408 ≤ crawCap := by simpa using hcrawLe
      have hcrawLt : crawCap < 2 ^ 64 := by omega
      rw [region_split_at (p := craw) (a := 408) (b := crawCap) hcrawLe' (by omega)] at hm1
      let F1 := region (craw + 408#64) (crawCap - 408) ⋆ Fa
      apply wp_call_of_spec; apply hRepInit; dsimp only [vals, Arg.val]
      refine lkRepCacheBuf_rc_init (ext := ext0.insert craw crawCap) (H := H0) (f := f)
        hcraw0 (by fperm hm1) fun cb0 hcb0Es hcb0Rc hcb0K0 hcb0Wf m2 hm2 => ?_
      apply wp_call_of_spec; apply hMalloc; dsimp only [vals, Arg.val]
      refine lkTwoZoneExt_malloc_buf (F := cb0.mem ⋆ F1) (by fperm hm2) fun sraw m3 hresS => ?_
      rcases hresS with ⟨rfl, hm3⟩ |
        ⟨stkCap, hsraw0, _, hstkLe, _, _, _, hstkFit, hstkNone1, _, hm3⟩
      · fsimp [wpU]; refine jnz_p rfl ?_
        have hStCb0 : LkAlgHeapInvLe M H0 (fun q => R0 q + lkRepSlotRc cb0.slots q) := by
          have : (fun q => R0 q + lkRepSlotRc cb0.slots q) = R0 := by
            funext q; rw [hcb0Rc q]; omega
          exact this.symm ▸ hSt0
        have hFrDes0 : LkExtFramed (if cb0.es = craw then ext0.insert craw crawCap
            else (ext0.insert craw crawCap).erase cb0.es) (region craw 408 ⋆ F1) := by
          rw [ite_eq_left hcb0Es]
          exact fun p c hp m' hm' => lkExtFramed_dfs_craw_only hFr0 p c hp m'
            (by dsimp only [F1] at hm'; fperm hm')
        apply wp_call_of_spec; apply hRepDes; dsimp only [vals, Arg.val]
        refine lkRepCacheBuf_le_destroy hFrDes0 hPinBase hPin0 (fun _ => Nat.le_refl _)
          hStCb0 hcb0Wf (by fperm hm3) fun H4 m4 hPin04 _ hSt4 hm4 => ?_
        rw [ite_eq_left hcb0Es] at hm4
        have hregC : (LkTwoZoneExtInv rt H4 LkPersistMap.empty (ext0.insert craw crawCap) ⋆
            region craw crawCap ⋆ Fa) m4 := by
          rw [region_split_at (p := craw) (a := 408) (b := crawCap) hcrawLe' (by omega)]
          dsimp only [F1] at hm4; fperm hm4
        have hFrC : LkExtFramed ((ext0.insert craw crawCap).erase craw) Fa := by
          rw [allocMap_er_ins_d hcrawNone]; exact hFr0
        apply wp_call_of_spec; apply hFree; dsimp only [vals, Arg.val]
        refine lkTwoZoneExt_free_buf hcraw0 (by omega) (AllocMap.insert_self _ _ _) hFrC hregC
          fun m5 hm5 => ?_
        rw [allocMap_er_ins_d hcrawNone] at hm5
        exact hQ0' 0#64 H4 m5 hPin04 (by rw [ite_eq_left rfl]; exact hSt4) hm5
          fun h => absurd rfl h
      · fsimp [wpU]; refine jnz_np hsraw0 ?_
        have hsrawCraw : sraw ≠ craw := fun h => by
          subst h; unfold AllocMap.insert at hstkNone1; simp at hstkNone1
        have hsrawNone0 : ext0 sraw = none := by
          unfold AllocMap.insert at hstkNone1; rwa [ite_eq_right hsrawCraw] at hstkNone1
        obtain ⟨bs0, hbs0Len, hm3u⟩ := region_sep_unpack_a (by fperm hm3 :
          (region sraw stkCap ⋆ (LkTwoZoneExtInv rt H0 LkPersistMap.empty _ ⋆ cb0.mem ⋆ F1)) m3)
        let st0 : LkRcDfsSt craw :=
          ⟨32#64, sraw, 0#64, e0p, 0#64, 0#32, 0#64, 0#32, H0,
            (ext0.insert craw crawCap).insert sraw stkCap, cb0, stkCap, [], bs0, e0, 0⟩
        refine wp_while_record_break (brkTs := DfsLoopTs) (lpTs := DfsLoopTs)
          (β := LkRcDfsSt craw) (α := LkRcDfsSt craw)
          LkRcDfsSt.proj (LkLeDfsBrkInv M H0 R0 ext0 crawCap e0 f) (LkRcDfsLoopMem rt F1)
          LkRcDfsSt.proj LkRcDfsSt.meas
          (LkLeDfsLoopInv M H0 R0 ext0 crawCap e0 f) (LkRcDfsLoopMem rt F1) emp
          (fun B bst ml hbrk hml => by
            rw [sep_emp] at hml; dsimp only [Blocks.get, LkRcDfsSt.proj]
            have h := dfs_after_loop_le_wp (F := Fa) (B := B) (X := X) env hPinBase hFr0 hcraw0
              hcrawNone hcrawLe' hcrawLt hQ0' hbrk hml
            exact h)
          (fun B L stL ml hB ih hinvL hml => by
            rw [sep_emp] at hml; dsimp only [Blocks.get, LkRcDfsSt.proj]
            apply FC.Head.head_wp_cmp_eq rfl rfl
            rcases hinvL.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with hoom0 | hoom1
            · refine jnz_t (beq_iff_eq.mpr hoom0) (wp_join_state (ts := DfsLoopTs)
                (α := LkRcDfsSt craw) LkRcDfsSt.proj
                (fun st' m' => st'.meas < stL.meas ∧
                  LkLeDfsLoopInv M H0 R0 ext0 crawCap e0 f st' ∧ LkRcDfsLoopMem rt F1 st' m')
                (fun _ st' m' ⟨hmt, hi', hm'⟩ => ih st' m' hmt hi' (by rw [sep_emp]; exact hm'))
                fun Jc hJc => ?_)
              apply FC.Head.head_wp_cmp_eq rfl rfl
              rcases (hinvL.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hoom0).1 with hhr0 | hhr1
              · refine jnz_t (beq_iff_eq.mpr hhr0) ?_
                obtain ⟨_, hfrs, hhr0Ok, _⟩ :=
                  hinvL.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hoom0
                obtain ⟨hcur0, hoffEq⟩ := hhr0Ok hhr0
                have hcurH := liveExprIn_mono hinvL.1.1 hcur0
                have hoffLe : stL.off.toNat ≤ stL.frames.length :=
                  hoffEq ▸ dfsFramesOk_off_le hfrs
                have hoff32 : (stL.off.setWidth 32).toNat = stL.off.toNat :=
                  bv64_sw32_d (by have := hinvL.2.2.2.2.2.2.2.2.1
                                  have := hinvL.2.2.2.2.2.2.2.2.2.1
                                  have := hinvL.2.2.2.2.2.2.2.2.2.2.2.1; omega)
                have hml_w : (LkTwoZoneExtInv rt stL.H LkPersistMap.empty stL.ext ⋆
                    (stL.cb.mem ⋆ bytes stL.stk
                      (bytes64 (dfsFramesWords stL.frames.reverse) ++ stL.tail) ⋆ F1)) ml := by
                  unfold LkRcDfsLoopMem at hml; fperm hml
                refine wp_fwd_join_a fun Jd hJd => ?_
                have hJd' : DfsDescContOkLe M H0 R0 ext0 crawCap e0 f rt F1 stL Jd :=
                  fun st' m' hmt hi' hm' hoff' => hJd _ m' (by
                    dsimp only [wp, vals, Arg.val]; rw [← hoff']
                    exact hJc st' m' ⟨hmt, hi', hm'⟩)
                refine wp_join_state0 (α := Unit) (fun _ m1 => ml = m1 ∧
                    (stL.topE.structHasFVar = true ∨ stL.topE.structHasExprMVar = true))
                  (fun _ _ _ ⟨rfl, hhasV⟩ => ?_)
                  (fun Jns hJns => by
                    apply wp_call_of_spec; apply hHasFVar; dsimp only [vals, Arg.val]
                    refine tz_expr_hasFVar_ok hinvL.2.1 hcurH hml_w ?_; fsimp [wpU]
                    cases hfv : stL.topE.structHasFVar with
                    | true => exact jnz_np (by decide) (hJns () ml ⟨rfl, Or.inl hfv⟩)
                    | false =>
                      refine jnz_p rfl ?_
                      apply wp_call_of_spec; apply hHasEMVar; dsimp only [vals, Arg.val]
                      refine tz_expr_hasEMVar_ok hinvL.2.1 hcurH hml_w ?_; fsimp [wpU]
                      cases hmv : stL.topE.structHasExprMVar with
                      | true => exact jnz_np (by decide) (hJns () ml ⟨rfl, Or.inr hmv⟩)
                      | false =>
                        refine jnz_p rfl (dfs_inc_res_le_wp env hinvL hoom0 hhr0 ?_ hml_w hJd')
                        have heq : f stL.topOff stL.topE = stL.topE :=
                          abstractPure_shortCircuit stL.topE stL.topOff ss (Or.inl ⟨hfv, hmv⟩)
                        rw [heq]; exact hcurH)
                refine wp_join_state1 (t := i64) (α := BitVec 64) id
                  (fun hit m1 => ml = m1 ∧
                    (hit = 0#64 ∨ (hit ≠ 0#64 ∧ LiveExprIn stL.H hit (f stL.topOff stL.topE))))
                  ?_ ?_
                · rintro _ hit _ ⟨rfl, hhit⟩
                  refine wp_fwd_join_a fun Jd2 hJd2 => ?_; fsimp [wpU]
                  by_cases hhit0 : hit = 0#64
                  · refine ⟨fun h => absurd hhit0 h, fun _ => ?_⟩
                    apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
                    refine tz_expr_tag_ok_le hinvL.2.1 hcurH hml_w
                      (wp_fwd_join_a fun Jd3 hJd3 => ?_)
                    have hJd3' : DfsDescContOkLe M H0 R0 ext0 crawCap e0 f rt F1 stL Jd3 :=
                      fun st' m' hmt hi' hm' ho =>
                        hJd3 _ m' (hJd2 _ m' (hJd' st' m' hmt hi' hm' ho))
                    refine wp_join_state0 (α := LkName)
                      (fun curNm m1 => ml = m1 ∧
                        ((stL.topE = .fvar curNm ∧ lkExprTag stL.topE = 1#32) ∨
                         (stL.topE = .mvar curNm ∧ lkExprTag stL.topE = 2#32)))
                      (fun _ curNm _ ⟨rfl, hleaf⟩ => ?_) (fun Jlf hJlf => ?_)
                    · exact abs_leaf_scan_wp (pool := pool) (B := B) (L := L) (Jc := Jc)
                        (Q := Q) (X := X) hBox hTag hInc hGet hNameEq hMkBVar hsubR hnLen
                        hfit8 hsubNe hinvL hoom0 hhr0 hoffEq hcurH hml_w hJd3' hleaf
                    · -- Dispatch FVAR / MVAR vs compound push
                      fsimp [wpU]
                      by_cases ht1 : lkExprTag stL.topE = 1#32
                      · cases he : stL.topE <;> simp only [he, lkExprTag] at ht1
                        all_goals try (exact absurd ht1 (by decide))
                        exact jnz_p rfl (hJlf _ ml ⟨rfl, Or.inl ⟨he, by rw [he]; rfl⟩⟩)
                      · refine jnz_np ht1 ?_
                        by_cases ht2 : lkExprTag stL.topE = 2#32
                        · cases he : stL.topE <;> simp only [he, lkExprTag] at ht2
                          all_goals try (exact absurd ht2 (by decide))
                          exact jnz_p rfl (hJlf _ ml ⟨rfl, Or.inr ⟨he, by rw [he]; rfl⟩⟩)
                        · refine jnz_np ht2 ?_
                          have hcomp : match stL.topE with
                            | .app _ _ | .lam _ _ _ _ | .forallE _ _ _ _ | .letE _ _ _ _ _
                            | .mdata _ _ | .proj _ _ _ => True | _ => False := by
                            cases he : stL.topE
                            all_goals first
                              | trivial
                              | (rw [he] at ht1; exact absurd rfl ht1)
                              | (rw [he] at ht2; exact absurd rfl ht2)
                              | (rw [he] at hhasV; simp [LkExpr.structHasFVar,
                                  LkExpr.structHasExprMVar] at hhasV)
                          have h := dfs_push_le_wp (F := Fa) (Q := Q) (X := X) (B := B) (L := L)
                            (Jc := Jc) (Jd3 := Jd3) env hinvL hoom0 hhr0 hcomp hml
                            (fun st' m' hmt hi' hm' =>
                              ih st' m' hmt hi' (by rw [sep_emp]; exact hm'))
                            hJd3'
                          dsimp only [dfsPushExprD, shiftLoopRootD, kFD, kLetD, kCallD, kJnzTD,
                            kJnzED, kGrpB0D, kGrpED, lk_expr_shift_loose_bvars_core_body,
                            Blocks.get, LkRcDfsSt.proj] at h
                          exact h
                  · exact ⟨fun _ => dfs_inc_res_le_wp env hinvL hoom0 hhr0
                      (by rcases hhit with h0 | ⟨_, hr⟩; exact absurd h0 hhit0; exact hr)
                      hml_w fun st' m' hmt hi' hm' ho => hJd2 _ m' (hJd' st' m' hmt hi' hm' ho),
                      fun h => absurd h hhit0⟩
                · intro Jh hJh; apply wp_call_of_spec; apply hUnsh; dsimp only [vals, Arg.val]
                  refine tz_expr_unsh_ok_le hinvL.2.1 hcurH hml_w fun b hb => ?_; fsimp [wpU]
                  rcases hb with rfl | rfl
                  · refine jnz_p rfl ?_; apply wp_call_of_spec; apply hRepLk
                    dsimp only [vals, Arg.val]
                    refine lkRepCacheBuf_rc_lookup hinvL.2.1.1 hinvL.2.2.2.2.2.2.1 hcurH
                      (by unfold LkRcDfsLoopMem at hml; fperm hml) fun r hr => ?_
                    rw [hoff32, hoffEq] at hr; exact hJh r ml ⟨rfl, hr⟩
                  · exact jnz_np (by decide) (hJh 0#64 ml ⟨rfl, Or.inl rfl⟩)
              · refine jnz_f (by dsimp only [Arg.val, Prod.fst, Prod.snd]; rw [hhr1]; decide) ?_
                have h := dfs_ascent_le_wp (F := Fa) (Q := Q) (X := X) (B := B) (L := L) (Jc := Jc)
                  (K := 0) env hPinBase hFr0 hMdBound (lkMDataDepth_abs_le ss)
                  (lkAbsPure_ctors ss hsubNe) hinvL hoom0 hhr1 hml
                  (fun bst m' hbk hmb => hB bst m' hbk (by rw [sep_emp]; exact hmb))
                  fun st' m' hmt hi' hm' => hJc st' m' ⟨hmt, hi', hm'⟩
                dsimp only [dfsAscentExprD, shiftLoopRootD, kFD, kLetD, kCallD, kJnzTD, kJnzED,
                  kGrpB0D, kGrpED, lk_expr_shift_loose_bvars_core_body, Blocks.get,
                  LkRcDfsSt.proj] at h
                exact h
            · exact jnz_f (by dsimp only [Arg.val, Prod.fst, Prod.snd]; rw [hoom1]; decide)
                (hB stL ml ⟨hinvL, fun h => absurd (hoom1.symm.trans h) (by decide)⟩
                  (by rw [sep_emp]; exact hml)))
          fun _ _ _ hL => hL st0 m3
            ⟨hPin0,
              by have hRc0 : dfsTotalRc R0 cb0 [] 0#32 0#32 0#64 = R0 := by
                   funext q; unfold dfsTotalRc dfsStackRc; rw [hcb0Rc q]
                   rw [ite_eq_right (fun h => absurd h.2 (by decide))]; omega
                 exact hRc0.symm ▸ hSt0,
              hsraw0, hsrawCraw, hsrawNone0, by simp [cacheBaseExtD, st0, hcb0Es],
              by rcases hcb0Wf with ⟨a1, a2, a3, a4, a5, a6, _, a8⟩
                 exact ⟨a1, a2, a3, a4, a5, a6, fun h => absurd hcb0Es h, a8⟩,
              fun ent hE hk => absurd (hcb0K0 ent hE) hk, rfl,
              by dsimp only [st0]; decide, by dsimp only [st0]; decide,
              by dsimp only [st0]; decide, by change 1280 ≤ stkCap at hstkLe; dsimp [st0]; omega,
              by dsimp only [st0]; omega, hstkFit, by simp [st0, hbs0Len], Or.inl rfl,
              (fun _ h => by cases h),
              fun _ => ⟨Or.inl rfl, ⟨rfl, rfl⟩, fun _ => ⟨he0, rfl⟩, fun h => by cases h⟩⟩
            (by rw [sep_emp]; unfold LkRcDfsLoopMem; dsimp only [st0, List.reverse_nil,
              dfsFramesWords, List.flatMap_nil, bytes64, List.nil_append]; fperm hm3u)

end


public section

/-- Inclusive-MPZ exact-RC spec of `lk_lctx_mk_binding` (`0` `LkExprBindFastOk` restriction!). -/
abbrev sfMsMkBindingLeSpec : Spec [i64, i64, i64, i64, i64, i32] [i64] :=
  lkLctxMkBindingExtSpec lkExprAbstractLeSpec lkExprHasLooseBVarHeapSpec lkExprLowerLooseBVarsLeSpec

/-- Inclusive-MPZ exact-RC spec of `lk_lctx_mk_pi`. -/
abbrev sfMsMkPiLeSpec : Spec [i64, i64, i64, i64, i64, i32] [i64] :=
  lkLctxMkPiExtSpec lkExprAbstractLeSpec lkExprHasLooseBVarHeapSpec lkExprLowerLooseBVarsLeSpec

/-- Inclusive-MPZ exact-RC spec of `lk_lctx_mk_lambda`. -/
abbrev sfMsMkLambdaLeSpec : Spec [i64, i64, i64, i64, i64, i32] [i64] :=
  lkLctxMkLambdaExtSpec lkExprAbstractLeSpec lkExprHasLooseBVarHeapSpec lkExprLowerLooseBVarsLeSpec

end

-- Direct `#assert_std3` on 100% of public declarations!
#assert_std3 lkExprLowerLooseBVarsLeSpec
#assert_std3 lkExprLowerLooseBVarsLeSpec_xfree
#assert_std3 lkExprLowerLooseBVarsLeSpec_mono
#assert_std3 lk_expr_lower_loose_bvars_le_wp
#assert_std3 lkExprAbstractLeSpec
#assert_std3 lkExprAbstractLeSpec_xfree
#assert_std3 lkExprAbstractLeSpec_mono
#assert_std3 lk_expr_abstract_le_wp
#assert_std3 sfMsMkBindingLeSpec
#assert_std3 sfMsMkPiLeSpec
#assert_std3 sfMsMkLambdaLeSpec

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeAbstract
