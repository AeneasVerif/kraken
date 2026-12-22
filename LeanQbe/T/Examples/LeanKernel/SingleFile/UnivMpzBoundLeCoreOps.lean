/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpCtors
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel2
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevelNormLt
import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprEq2Base
import LeanQbe.T.Examples.LeanKernel.Core.Level
import LeanQbe.T.Examples.LeanKernel.Env.WhnfLit
import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState2
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcMemSafeLowerPin
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpFreshRc
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpMpzAdd
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.FrameCalcExt.OomFrame
import LeanQbe.T.Logic.FrameCalcExt.GrindPacks
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 Inclusive-MPZ Core Helpers & Compiled C0 WPs (`SingleFile/UnivMpzBoundLeCoreOps`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`) core inclusive-MPZ
(`LkAlgHeapInvLe` / `LkHeapStrictSub`) combinators and compiled C0 WPs:

1. **Core `LkAlgHeapInvLe` Combinators (`lkAlgLe_inc`, `lkAlgLe_insert_fresh_steal`,
   `lkAlgLe_pinBase`, `lkAlgLe_dec_pin`, `lkAlgLe_split_multiHeap_sub`,
   `lkAlgLe_mkConstStr2_nil_step`, `lkAlgLe_exprMkApp_step`, `lkAlgLe_levelMkBin_raw_step`):**
   Universal inclusive-MPZ (`≤ lkMaxMpzLimbs`) RC, constructor, and read-only subheap projection
   lemmas reused across ALL subsequent `UnivMpzBoundLe*` shards.
2. **Zero-Reproof Read-Only `SfTcMemSafeInvAtMemReach` Lifts:**
   - `msReach_exprEqv_ok` (via `lkExprEqvHeapSpec` on strict subheap `H ⊆ H_real`)
   - `msReach_hasLooseBVar_spec` (via `lkExprHasLooseBVarHeapSpec` on strict subheap `H ⊆ H_real`)
3. **Compiled C0 WP over `LkAlgHeapInvLe` (`0` mocks, `0` C0 edits):**
   - `lk_nat_lit_to_ctor_le_wp` (`lkNatLitToCtorLeSpec`)
   - Strict-subheap read-only comparators (`lkTwoZoneExt_{name_eq,level_eq,level_subsumes,
     level_norm_lt}_sub`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeCoreOps

open Std.ExtHashMap LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T hiding VEnv
open LeanQbe.T.Std.Alloc.Spec
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Level (lk_level_mk_max lk_level_mk_max_body
  lk_level_mk_imax lk_level_mk_imax_body)
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgName
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel2
  (lkNatPairCompat_lift_m lkNameMemAt_lift_m lkNameMemDet_of_nat_det
   lkLevelEqSpec lkLevelSubsumesSpec)
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprEq2Base (lkLevelMemDet_of_nat_det)
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevelNormLt
  (lkLevelNormLtLex lkLevelNormLtSpec)
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.WhnfLit (lk_nat_lit_to_ctor lk_nat_lit_to_ctor_body)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState2 (lkAsciiPackedBytes)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic (lkMDataDepth)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpCore (LkHeapTcWf LkLiveObjAt)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCtors
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpFreshRc
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpMpzAdd
  (lkAlg_natSub_twoZoneExt lkNatSubViewSpec)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
  (lkTwoZoneExt_to_liveHeapInv lkTwoZoneExt_inc_step lkTwoZoneExt_unpack_mh lkDecExtCoreSpec)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpExprEq (lkExprEqvHeapSpec)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase
  hiding LkHeapNoDanglingH LkLiveObjAtH LiveFootprint liveExprIn_heap_some
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInstBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase hiding LkHeapMpzWf LkHeapExt
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpNat
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpCtors
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermAlgExt1 (lkExprHasLooseBVarHeapSpec)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcMemSafeLowerBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcMemSafeLowerPin
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeBase
open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivMpzBoundLeCoreOps leaked arch imports: {arch.toList}"

private theorem lkHeapObjsMem_split_sub_c {H H_real : LkHeapMap}
    (hsub : ∀ p o, H p = some o → H_real p = some o) :
    ∀ (addrs : List (BitVec 64)) (F : Mem 64 → Prop) (m : Mem 64),
      (lkHeapObjsMem H_real addrs ⋆ F) m →
      (lkHeapObjsMem H (addrs.filter fun p => (H p).isSome) ⋆
        (lkHeapObjsMem H_real (addrs.filter fun p => (H p).isNone) ⋆ F)) m
  | [], F, m, hm => by
    simp only [List.filter_nil, lkHeapObjsMem] at hm ⊢
    rw [emp_sep] at hm ⊢; rw [emp_sep]; exact hm
  | p :: ps, F, m, hm => by
    cases hRp : H_real p with
    | none =>
      unfold lkHeapObjsMem at hm; rw [hRp] at hm
      obtain ⟨_, _, _, _, h1, _⟩ := sep_iff.mp hm
      obtain ⟨_, _, _, _, hF, _⟩ := sep_iff.mp h1
      exact False.elim hF
    | some oR =>
      unfold lkHeapObjsMem at hm; rw [hRp] at hm
      have hm1 : (lkHeapObjsMem H_real ps ⋆ (oR.atPtr p ⋆ F)) m := by fperm hm
      have ih := lkHeapObjsMem_split_sub_c hsub ps (oR.atPtr p ⋆ F) m hm1
      cases hHp : H p with
      | none =>
        simp only [List.filter_cons, hHp, Option.isSome_none, Option.isNone_none,
          Bool.false_eq_true, ↓reduceIte, lkHeapObjsMem]
        rw [hRp]; fperm ih
      | some o =>
        have hEq : o = oR := by
          have h1 := hsub p o hHp; rw [hRp] at h1; exact (Option.some.inj h1).symm
        subst hEq
        simp only [List.filter_cons, hHp, Option.isSome_some, Option.isNone_some,
          Bool.false_eq_true, ↓reduceIte, lkHeapObjsMem]
        fperm ih

private theorem liveLevel_zero_iff_l {H : LkHeapMap} {p : BitVec 64} {l : LkLevel}
    (hl : LiveLevelIn H p l) : (p = 1#64 ↔ l = .zero) ∧ (p = 1#64 → l = .zero) := by
  have hiff : p = 1#64 ↔ l = .zero := by
    cases l with
    | zero => dsimp only [LiveLevelIn, LkLevel.Realizes] at hl; simp [hl]
    | succ _ | param _ | mvar _ =>
      rcases hl with ⟨_, hc, _⟩
      exact ⟨fun h => absurd (by rw [h]; decide : isTaggedScalar p = true) (by rw [hc.2.1]; decide),
        fun h => by cases h⟩
    | max _ _ | imax _ _ =>
      rcases hl with ⟨_, _, hc, _⟩
      exact ⟨fun h => absurd (by rw [h]; decide : isTaggedScalar p = true) (by rw [hc.2.1]; decide),
        fun h => by cases h⟩
  exact ⟨hiff, hiff.mp⟩

private theorem wp_call_spec_le {Γ : Env} {nm : Sym} {as bs rs : List Ty} {S : Spec as bs}
    (hHas : Γ.Has nm S) {args : Tup (Arg Val) as} {k : Tup Val bs → Expr Val Cont rs}
    {m : Mem 64} {Q : Post rs} {X : XPost}
    (hS : S (vals args) m (fun r m' => wp Γ Q X (k r) m') X) :
    wp Γ Q X (.call nm args k) m :=
  wp_call_of_spec args k (hHas _ _ _ _ hS)

private def IsExprTreeObj (o : LkHeapObj) : Prop :=
  (∃ objs sc, o.pay = .ctor objs sc) ∨ (∃ sz cap ul d, o.pay = .string sz cap ul d) ∨
  (∃ a s d ls lc, o.pay = .mpz a s d ls lc)

private theorem twoZoneEdge_of_ctor {H : LkHeapMap} {p : BitVec 64} {tag : Nat}
    {objs : List (BitVec 64)} {sc : List UInt8}
    (hc : LkTwoZoneCtor H LkPersistMap.empty p tag objs sc) {c : BitVec 64}
    (he : TwoZoneEdge H LkPersistMap.empty p c) : c ∈ objs := by
  rcases hc with ⟨_, _, ⟨o, ho, _, _, hpay⟩ | ⟨_, hp, _⟩⟩
  · rcases he with ⟨_, os', _, ⟨_, _, ⟨o', ho', _, _, hpay'⟩ | ⟨_, hp, _⟩⟩, hmem⟩ |
      ⟨_, ⟨_, _, ⟨o', _, ho', _, hpay'⟩ | ⟨_, _, _, hp, _⟩⟩, _⟩
    · rw [ho] at ho'; cases ho'; rw [hpay] at hpay'; cases hpay'; exact hmem
    · cases hp
    · rw [ho] at ho'; cases ho'; rw [hpay] at hpay'; cases hpay'
    · cases hp
  · cases hp

private theorem twoZoneEdge_empty_of_leaf {H : LkHeapMap} {p : BitVec 64} {o : LkHeapObj}
    (hp : H p = some o)
    (hl : (∃ sz cap ul d, o.pay = .string sz cap ul d) ∨ (∃ a s d ls lc, o.pay = .mpz a s d ls lc))
    {c : BitVec 64} (he : TwoZoneEdge H LkPersistMap.empty p c) : False := by
  rcases he with ⟨_, _, _, ⟨_, _, ⟨o', ho', _, _, hpay'⟩ | ⟨_, hpe, _⟩⟩, _⟩ |
    ⟨_, ⟨_, _, ⟨o', _, ho', _, hpay'⟩ | ⟨_, _, _, hpe, _⟩⟩, _⟩
  · rw [hp] at ho'; cases ho'
    rcases hl with ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, _, h⟩ <;> (rw [h] at hpay'; cases hpay')
  · cases hpe
  · rw [hp] at ho'; cases ho'
    rcases hl with ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, _, h⟩ <;> (rw [h] at hpay'; cases hpay')
  · cases hpe

private theorem twoZoneReach_head_cases {H : LkHeapMap} {R : BitVec 64 → Prop} {q : BitVec 64}
    (hr : HeapReach H R q) : R q ∨ ∃ r c, R r ∧ TwoZoneEdge H LkPersistMap.empty r c ∧
      HeapReach H (Eq c) q := by
  induction hr with
  | root h => exact Or.inl h
  | @step x y hrx he ih =>
    rcases ih with hRx | ⟨r, c, hRr, he1, hrc⟩
    · exact Or.inr ⟨x, y, hRx, he, TwoZoneReach.root rfl⟩
    · exact Or.inr ⟨r, c, hRr, he1, TwoZoneReach.step hrc he⟩

private theorem isTaggedScalar_lkBox (v : BitVec 64) : isTaggedScalar (lkBox v) = true := by
  unfold isTaggedScalar lkBox
  have h1 : (((v <<< 1) ||| 1#64) &&& 1#64) = 1#64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
    cases i with
    | zero => simp
    | succ k => simp
  rw [h1]; decide

private theorem isTaggedScalar_one : isTaggedScalar 1#64 = true := by decide

private theorem liveNatIn_reach_shape {H : LkHeapMap} (hwf : LkHeapWf H) {p : BitVec 64} {n : Nat}
    (hn : LkNatTwoZone H LkPersistMap.empty p n) :
    ∀ q o, HeapReach H (Eq p) q → H q = some o → IsExprTreeObj o := by
  intro q o hr hq
  rcases hn with (⟨_, rfl⟩ | ⟨_, op, _, _, _, _, _, hop, _, hpay, _⟩) | ⟨_, _, _, _, hpe, _⟩
  · rcases twoZoneReach_head_cases hr with rfl | ⟨_, _, rfl, he, _⟩
    · have h := (hwf _ o hq).2; rw [isTaggedScalar_lkBox] at h; cases h
    · rcases he with ⟨_, _, _, ⟨_, hns, _⟩, _⟩ | ⟨_, ⟨_, hns, _⟩, _⟩ <;>
        (rw [isTaggedScalar_lkBox] at hns; cases hns)
  · rcases twoZoneReach_head_cases hr with rfl | ⟨_, _, rfl, he, _⟩
    · rw [hop] at hq; cases hq; exact Or.inr (Or.inr ⟨_, _, _, _, _, hpay⟩)
    · exact False.elim (twoZoneEdge_empty_of_leaf hop (Or.inr ⟨_, _, _, _, _, hpay⟩) he)
  · cases hpe

private theorem liveStringIn_reach_shape {H : LkHeapMap} {p : BitVec 64} {s : List UInt8}
    (hs : LkStringRealizes H LkPersistMap.empty p s) :
    ∀ q o, HeapReach H (Eq p) q → H q = some o → IsExprTreeObj o := by
  intro q o hr hq
  rcases hs with ⟨_, _, _, ⟨op, _, _, _, hop, _, hpay, _⟩ | ⟨_, _, _, _, hpe, _⟩⟩
  · rcases twoZoneReach_head_cases hr with rfl | ⟨_, _, rfl, he, _⟩
    · rw [hop] at hq; cases hq; exact Or.inr (Or.inl ⟨_, _, _, _, hpay⟩)
    · exact False.elim (twoZoneEdge_empty_of_leaf hop (Or.inl ⟨_, _, _, _, hpay⟩) he)
  · cases hpe

private theorem liveNameIn_reach_shape {H : LkHeapMap} (hwf : LkHeapWf H) :
    ∀ {p : BitVec 64} {nm : LkName}, LiveNameIn H p nm →
      ∀ q o, HeapReach H (Eq p) q → H q = some o → IsExprTreeObj o := by
  intro p nm hnm
  induction nm generalizing p with
  | anonymous =>
    intro q o hr hq
    have hp1 : p = 1#64 := hnm
    subst hp1
    rcases twoZoneReach_head_cases hr with rfl | ⟨_, _, rfl, he, _⟩
    · have h := (hwf 1#64 o hq).2; rw [isTaggedScalar_one] at h; cases h
    · rcases he with ⟨_, _, _, ⟨_, hns, _⟩, _⟩ | ⟨_, ⟨_, hns, _⟩, _⟩ <;>
        (rw [isTaggedScalar_one] at hns; cases hns)
  | str pre s ih =>
    rcases hnm with ⟨pp, sp, hc, hpre, hs⟩
    intro q o hr hq
    rcases twoZoneReach_head_cases hr with rfl | ⟨_, c, rfl, he, hrc⟩
    · rcases hc with ⟨_, _, ⟨op, hop, _, _, hpay⟩ | ⟨_, hpe, _⟩⟩
      · rw [hop] at hq; cases hq; exact Or.inl ⟨_, _, hpay⟩
      · cases hpe
    · have hmem := twoZoneEdge_of_ctor hc he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl
      · exact ih hpre q o hrc hq
      · exact liveStringIn_reach_shape hs q o hrc hq
  | num pre k ih =>
    rcases hnm with ⟨pp, np, hc, hpre, hk⟩
    intro q o hr hq
    rcases twoZoneReach_head_cases hr with rfl | ⟨_, c, rfl, he, hrc⟩
    · rcases hc with ⟨_, _, ⟨op, hop, _, _, hpay⟩ | ⟨_, hpe, _⟩⟩
      · rw [hop] at hq; cases hq; exact Or.inl ⟨_, _, hpay⟩
      · cases hpe
    · have hmem := twoZoneEdge_of_ctor hc he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl
      · exact ih hpre q o hrc hq
      · exact liveNatIn_reach_shape hwf hk q o hrc hq

private theorem liveLevelIn_reach_shape {H : LkHeapMap} (hwf : LkHeapWf H) :
    ∀ {p : BitVec 64} {l : LkLevel}, LiveLevelIn H p l →
      ∀ q o, HeapReach H (Eq p) q → H q = some o → IsExprTreeObj o := by
  intro p l hl
  induction l generalizing p with
  | zero =>
    intro q o hr hq
    have hp1 : p = 1#64 := hl
    subst hp1
    rcases twoZoneReach_head_cases hr with rfl | ⟨_, _, rfl, he, _⟩
    · have h := (hwf 1#64 o hq).2; rw [isTaggedScalar_one] at h; cases h
    · rcases he with ⟨_, _, _, ⟨_, hns, _⟩, _⟩ | ⟨_, ⟨_, hns, _⟩, _⟩ <;>
        (rw [isTaggedScalar_one] at hns; cases hns)
  | succ u ih =>
    rcases hl with ⟨up, hc, hu⟩
    intro q o hr hq
    rcases twoZoneReach_head_cases hr with rfl | ⟨_, c, rfl, he, hrc⟩
    · rcases hc with ⟨_, _, ⟨op, hop, _, _, hpay⟩ | ⟨_, hpe, _⟩⟩
      · rw [hop] at hq; cases hq; exact Or.inl ⟨_, _, hpay⟩
      · cases hpe
    · have hmem := twoZoneEdge_of_ctor hc he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      subst hmem; exact ih hu q o hrc hq
  | max u v ihu ihv | imax u v ihu ihv =>
    rcases hl with ⟨up, vp, hc, hu, hv⟩
    intro q o hr hq
    rcases twoZoneReach_head_cases hr with rfl | ⟨_, c, rfl, he, hrc⟩
    · rcases hc with ⟨_, _, ⟨op, hop, _, _, hpay⟩ | ⟨_, hpe, _⟩⟩
      · rw [hop] at hq; cases hq; exact Or.inl ⟨_, _, hpay⟩
      · cases hpe
    · have hmem := twoZoneEdge_of_ctor hc he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl
      · exact ihu hu q o hrc hq
      · exact ihv hv q o hrc hq
  | param nm | mvar nm =>
    rcases hl with ⟨np, hc, hnm⟩
    intro q o hr hq
    rcases twoZoneReach_head_cases hr with rfl | ⟨_, c, rfl, he, hrc⟩
    · rcases hc with ⟨_, _, ⟨op, hop, _, _, hpay⟩ | ⟨_, hpe, _⟩⟩
      · rw [hop] at hq; cases hq; exact Or.inl ⟨_, _, hpay⟩
      · cases hpe
    · have hmem := twoZoneEdge_of_ctor hc he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      subst hmem; exact liveNameIn_reach_shape hwf hnm q o hrc hq

private theorem liveLevelsIn_reach_shape {H : LkHeapMap} (hwf : LkHeapWf H) :
    ∀ {p : BitVec 64} {ls : List LkLevel}, LiveLevelsIn H p ls →
      ∀ q o, HeapReach H (Eq p) q → H q = some o → IsExprTreeObj o := by
  intro p ls hls
  induction ls generalizing p with
  | nil =>
    intro q o hr hq
    have hp1 : p = 1#64 := hls
    subst hp1
    rcases twoZoneReach_head_cases hr with rfl | ⟨_, _, rfl, he, _⟩
    · have h := (hwf 1#64 o hq).2; rw [isTaggedScalar_one] at h; cases h
    · rcases he with ⟨_, _, _, ⟨_, hns, _⟩, _⟩ | ⟨_, ⟨_, hns, _⟩, _⟩ <;>
        (rw [isTaggedScalar_one] at hns; cases hns)
  | cons u tl ih =>
    rcases hls with ⟨up, tp, hc, hu, htl⟩
    intro q o hr hq
    rcases twoZoneReach_head_cases hr with rfl | ⟨_, c, rfl, he, hrc⟩
    · rcases hc with ⟨_, _, ⟨op, hop, _, _, hpay⟩ | ⟨_, hpe, _⟩⟩
      · rw [hop] at hq; cases hq; exact Or.inl ⟨_, _, hpay⟩
      · cases hpe
    · have hmem := twoZoneEdge_of_ctor hc he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl
      · exact liveLevelIn_reach_shape hwf hu q o hrc hq
      · exact ih htl q o hrc hq

private theorem liveLitIn_reach_shape {H : LkHeapMap} (hwf : LkHeapWf H) {p : BitVec 64}
    {lit : LkLiteral} (hl : LiveLitIn H p lit) :
    ∀ q o, HeapReach H (Eq p) q → H q = some o → IsExprTreeObj o := by
  cases lit with
  | natVal n =>
    rcases hl with ⟨np, hc, hn⟩
    intro q o hr hq
    rcases twoZoneReach_head_cases hr with rfl | ⟨_, c, rfl, he, hrc⟩
    · rcases hc with ⟨_, _, ⟨op, hop, _, _, hpay⟩ | ⟨_, hpe, _⟩⟩
      · rw [hop] at hq; cases hq; exact Or.inl ⟨_, _, hpay⟩
      · cases hpe
    · have hmem := twoZoneEdge_of_ctor hc he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      subst hmem; exact liveNatIn_reach_shape hwf hn q o hrc hq
  | strVal s =>
    rcases hl with ⟨sp, hc, hs⟩
    intro q o hr hq
    rcases twoZoneReach_head_cases hr with rfl | ⟨_, c, rfl, he, hrc⟩
    · rcases hc with ⟨_, _, ⟨op, hop, _, _, hpay⟩ | ⟨_, hpe, _⟩⟩
      · rw [hop] at hq; cases hq; exact Or.inl ⟨_, _, hpay⟩
      · cases hpe
    · have hmem := twoZoneEdge_of_ctor hc he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      subst hmem; exact liveStringIn_reach_shape hs q o hrc hq

private theorem liveExprIn_reach_shape {H : LkHeapMap} (hwf : LkHeapWf H) :
    ∀ {p : BitVec 64} {e : LkExpr}, LiveExprIn H p e → LkExprEmptyMData e →
      ∀ q o, HeapReach H (Eq p) q → H q = some o → IsExprTreeObj o := by
  intro p e he heMd
  induction e generalizing p with
  | bvar n =>
    rcases he with ⟨np, hc, hn⟩; intro q o hr hq
    rcases twoZoneReach_head_cases hr with rfl | ⟨_, c, rfl, hedge, hrc⟩
    · rcases hc with ⟨_, _, ⟨op, hop, _, _, hpay⟩ | ⟨_, hpe, _⟩⟩
      · rw [hop] at hq; cases hq; exact Or.inl ⟨_, _, hpay⟩
      · cases hpe
    · have hmem := twoZoneEdge_of_ctor hc hedge
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; subst hmem
      exact liveNatIn_reach_shape hwf hn.1 q o hrc hq
  | fvar nm | mvar nm =>
    rcases he with ⟨np, hc, hnm⟩; intro q o hr hq
    rcases twoZoneReach_head_cases hr with rfl | ⟨_, c, rfl, hedge, hrc⟩
    · rcases hc with ⟨_, _, ⟨op, hop, _, _, hpay⟩ | ⟨_, hpe, _⟩⟩
      · rw [hop] at hq; cases hq; exact Or.inl ⟨_, _, hpay⟩
      · cases hpe
    · have hmem := twoZoneEdge_of_ctor hc hedge
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; subst hmem
      exact liveNameIn_reach_shape hwf hnm q o hrc hq
  | sort u =>
    rcases he with ⟨up, hc, hu⟩; intro q o hr hq
    rcases twoZoneReach_head_cases hr with rfl | ⟨_, c, rfl, hedge, hrc⟩
    · rcases hc with ⟨_, _, ⟨op, hop, _, _, hpay⟩ | ⟨_, hpe, _⟩⟩
      · rw [hop] at hq; cases hq; exact Or.inl ⟨_, _, hpay⟩
      · cases hpe
    · have hmem := twoZoneEdge_of_ctor hc hedge
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; subst hmem
      exact liveLevelIn_reach_shape hwf hu.1 q o hrc hq
  | const nm us =>
    rcases he with ⟨np, up, hc, hnm, hus⟩; intro q o hr hq
    rcases twoZoneReach_head_cases hr with rfl | ⟨_, c, rfl, hedge, hrc⟩
    · rcases hc with ⟨_, _, ⟨op, hop, _, _, hpay⟩ | ⟨_, hpe, _⟩⟩
      · rw [hop] at hq; cases hq; exact Or.inl ⟨_, _, hpay⟩
      · cases hpe
    · have hmem := twoZoneEdge_of_ctor hc hedge
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl
      · exact liveNameIn_reach_shape hwf hnm q o hrc hq
      · exact liveLevelsIn_reach_shape hwf hus.1 q o hrc hq
  | app f a ihf iha =>
    rcases he with ⟨fp, ap, hc, hf, ha⟩; intro q o hr hq
    rcases twoZoneReach_head_cases hr with rfl | ⟨_, c, rfl, hedge, hrc⟩
    · rcases hc with ⟨_, _, ⟨op, hop, _, _, hpay⟩ | ⟨_, hpe, _⟩⟩
      · rw [hop] at hq; cases hq; exact Or.inl ⟨_, _, hpay⟩
      · cases hpe
    · have hmem := twoZoneEdge_of_ctor hc hedge
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl
      · exact ihf hf heMd.1 q o hrc hq
      · exact iha ha heMd.2 q o hrc hq
  | lam nm ty bd _ iht ihb | forallE nm ty bd _ iht ihb =>
    rcases he with ⟨np, tp, bp, hc, hnm, ht, hb⟩; intro q o hr hq
    rcases twoZoneReach_head_cases hr with rfl | ⟨_, c, rfl, hedge, hrc⟩
    · rcases hc with ⟨_, _, ⟨op, hop, _, _, hpay⟩ | ⟨_, hpe, _⟩⟩
      · rw [hop] at hq; cases hq; exact Or.inl ⟨_, _, hpay⟩
      · cases hpe
    · have hmem := twoZoneEdge_of_ctor hc hedge
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl
      · exact liveNameIn_reach_shape hwf hnm q o hrc hq
      · exact iht ht heMd.1 q o hrc hq
      · exact ihb hb heMd.2 q o hrc hq
  | letE nm ty val bd _ iht ihv ihb =>
    rcases he with ⟨np, tp, vp, bp, hc, hnm, ht, hv, hb⟩; intro q o hr hq
    rcases twoZoneReach_head_cases hr with rfl | ⟨_, c, rfl, hedge, hrc⟩
    · rcases hc with ⟨_, _, ⟨op, hop, _, _, hpay⟩ | ⟨_, hpe, _⟩⟩
      · rw [hop] at hq; cases hq; exact Or.inl ⟨_, _, hpay⟩
      · cases hpe
    · have hmem := twoZoneEdge_of_ctor hc hedge
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl
      · exact liveNameIn_reach_shape hwf hnm q o hrc hq
      · exact iht ht heMd.1 q o hrc hq
      · exact ihv hv heMd.2.1 q o hrc hq
      · exact ihb hb heMd.2.2 q o hrc hq
  | lit l =>
    rcases he with ⟨lp, hc, hl⟩; intro q o hr hq
    rcases twoZoneReach_head_cases hr with rfl | ⟨_, c, rfl, hedge, hrc⟩
    · rcases hc with ⟨_, _, ⟨op, hop, _, _, hpay⟩ | ⟨_, hpe, _⟩⟩
      · rw [hop] at hq; cases hq; exact Or.inl ⟨_, _, hpay⟩
      · cases hpe
    · have hmem := twoZoneEdge_of_ctor hc hedge
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; subst hmem
      exact liveLitIn_reach_shape hwf hl q o hrc hq
  | mdata md inner ihi =>
    rcases he with ⟨mp, ip, hc, hmdP, hi⟩; intro q o hr hq
    rcases twoZoneReach_head_cases hr with rfl | ⟨_, c, rfl, hedge, hrc⟩
    · rcases hc with ⟨_, _, ⟨op, hop, _, _, hpay⟩ | ⟨_, hpe, _⟩⟩
      · rw [hop] at hq; cases hq; exact Or.inl ⟨_, _, hpay⟩
      · cases hpe
    · have hmem := twoZoneEdge_of_ctor hc hedge
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl
      · rcases heMd with ⟨rfl, _⟩
        have hmp1 : c = 1#64 := hmdP
        subst hmp1
        rcases twoZoneReach_head_cases hrc with rfl | ⟨_, _, rfl, he', _⟩
        · have h := (hwf 1#64 o hq).2; rw [isTaggedScalar_one] at h; cases h
        · rcases he' with ⟨_, _, _, ⟨_, hns, _⟩, _⟩ | ⟨_, ⟨_, hns, _⟩, _⟩ <;>
            (rw [isTaggedScalar_one] at hns; cases hns)
      · exact ihi hi heMd.2 q o hrc hq
  | proj sn idx st ihs =>
    rcases he with ⟨sp, ip, stp, hc, hsn, hi, hst⟩; intro q o hr hq
    rcases twoZoneReach_head_cases hr with rfl | ⟨_, c, rfl, hedge, hrc⟩
    · rcases hc with ⟨_, _, ⟨op, hop, _, _, hpay⟩ | ⟨_, hpe, _⟩⟩
      · rw [hop] at hq; cases hq; exact Or.inl ⟨_, _, hpay⟩
      · cases hpe
    · have hmem := twoZoneEdge_of_ctor hc hedge
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl
      · exact liveNameIn_reach_shape hwf hsn q o hrc hq
      · exact liveNatIn_reach_shape hwf hi q o hrc hq
      · exact ihs hst heMd q o hrc hq

private theorem heapReach_or_cases {H : LkHeapMap} {R1 R2 : BitVec 64 → Prop} {q : BitVec 64}
    (hr : HeapReach H (fun p => R1 p ∨ R2 p) q) : HeapReach H R1 q ∨ HeapReach H R2 q := by
  induction hr with
  | root h => exact h.elim (Or.inl ∘ TwoZoneReach.root) (Or.inr ∘ TwoZoneReach.root)
  | step _ hedge ih =>
    exact ih.elim (fun h => Or.inl (TwoZoneReach.step h hedge))
      (fun h => Or.inr (TwoZoneReach.step h hedge))

private theorem exprTree_reachPart_noDangling {H : LkHeapMap} {S : BitVec 64 → Prop}
    (hwf : LkHeapWf H) (hnd : LkHeapNoDanglingH H)
    (hwfO : ∀ p o, H p = some o → o.pay.Wf o.hdr o.cap)
    (hshape : ∀ q o, HeapReach H S q → H q = some o → IsExprTreeObj o) :
    LkHeapNoDanglingH (lkHeapReachPart H S) := by
  classical
  intro q o hq c hc
  unfold lkHeapReachPart at hq
  by_cases hrq : HeapReach H S q
  · rw [ite_eq_left hrq] at hq
    rcases hshape q o hrq hq with ⟨objs, sc, hpay⟩ | ⟨_, _, _, _, hpay⟩ | ⟨_, _, _, _, _, hpay⟩
    · rw [hpay] at hc; dsimp only [LkObjPayload.children] at hc
      rcases hnd q o hq c (by rw [hpay]; exact hc) with rfl | hsc | ⟨oc, hoc⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl hsc)
      · have hwfq := hwfO q o hq; rw [hpay] at hwfq
        have hedge : TwoZoneEdge H LkPersistMap.empty q c :=
          Or.inl ⟨o.hdr.tag.toNat, objs, sc,
            ⟨(hwf q o hq).1, (hwf q o hq).2, Or.inl ⟨o, hq, rfl, hwfq.2.1, hpay⟩⟩, hc⟩
        have hrc : HeapReach H S c := TwoZoneReach.step hrq hedge
        exact Or.inr (Or.inr ⟨oc, by unfold lkHeapReachPart; rw [ite_eq_left hrc]; exact hoc⟩)
    · rw [hpay] at hc; cases hc
    · rw [hpay] at hc; cases hc
  · rw [ite_eq_right hrq] at hq; cases hq

public section

/-! ## 1. Universal `LkAlgHeapInvLe` & `LkHeapStrictSub` Combinators -/

/-- Exact `LkHeapMpzBoundWfOnReach` preservation whenever every newly allocated object in
`H2 \ H1` is non-MPZ (used across all non-MPZ Expr / Level / LocalCtx operations!). -/
theorem lkHeapMpzBoundWfOnReach_of_newNonMpz {H1 H2 : LkHeapMap}
    {roots1 roots2 : BitVec 64 → Prop}
    (_hB1 : LkHeapMpzBoundWfOnReach H1 roots1)
    (_hnd1 : LkHeapNoDanglingH H1) (_hwf2 : LkHeapWf H2)
    (_hLive1 : ∀ q, roots1 q → LkLiveObjAtH H1 q)
    (_hle : LkHeapLeOn (HeapReach H1 roots1) H1 H2)
    (hle2 : LkHeapMpzBoundLe H2)
    (hNewNonMpz : ∀ p o2, H2 p = some o2 →
      (∃ o1, H1 p = some o1 ∧ o2.pay = o1.pay) ∨
      (∀ a s d ls c, o2.pay ≠ .mpz a s d ls c))
    (hOldStrict : ∀ p o1 a s d ls c,
      HeapReach H2 roots2 p → H1 p = some o1 → o1.pay = .mpz a s d ls c →
      ls.length < lkMaxMpzLimbs) :
    LkHeapMpzBoundWfOnReach H2 roots2 := by
  refine ⟨hle2, fun p o2 a s d ls c hr2 hp2 hpay2 => ?_⟩
  rcases hNewNonMpz p o2 hp2 with ⟨o1, ho1, hpayEq⟩ | hnm
  · exact hOldStrict p o1 a s d ls c hr2 ho1 (hpayEq.symm.trans hpay2)
  · exact absurd hpay2 (hnm a s d ls c)

/-- Exact `LkHeapMpzBoundWfOnReach` preservation when every new node in `H2 \ H1` is non-MPZ and
every child of a new node that already lived in `H1` already lived in `H_sub`! -/
theorem lkHeapMpzBoundWfOnReach_of_sub_newClosed {H_sub H1 H2 : LkHeapMap}
    {roots1 roots2 : BitVec 64 → Prop}
    (hSub : LkHeapStrictSub H_sub H1 roots1)
    (hle : H1 ⊆_heap H2) (hle2 : LkHeapMpzBoundLe H2)
    (hNewNonMpz : ∀ p o2, H2 p = some o2 →
      (∃ o1, H1 p = some o1 ∧ o2.pay = o1.pay) ∨
      (∀ a s d ls c, o2.pay ≠ .mpz a s d ls c))
    (hNewChildSub : ∀ x ox2, H1 x = none → H2 x = some ox2 →
      ∀ y oy1, y ∈ ox2.pay.children → H1 y = some oy1 → H_sub y = some oy1)
    (hRoots2 : ∀ q o1, roots2 q → H1 q = some o1 → H_sub q = some o1) :
    LkHeapMpzBoundWfOnReach H2 roots2 := by
  have hInSub : ∀ p, HeapReach H2 roots2 p → ∀ o1, H1 p = some o1 → H_sub p = some o1 := by
    intro p hr2
    induction hr2 with
    | root hr => intro o1 ho1; exact hRoots2 _ o1 hr ho1
    | @step x y _ hedge ih =>
      intro oy hoy
      cases hHx : H1 x with
      | none =>
        rcases hedge with ⟨_, objs, _, ⟨_, _, ⟨ox2, hox2, _, _, hpay2⟩ | ⟨_, hpe, _⟩⟩, hmem⟩ |
          ⟨elems, ⟨_, _, ⟨ox2, _, hox2, _, hpay2⟩ | ⟨_, _, _, hpe, _⟩⟩, hmem⟩
        · exact hNewChildSub x ox2 hHx hox2 y oy (by rw [hpay2]; exact hmem) hoy
        · cases hpe
        · exact hNewChildSub x ox2 hHx hox2 y oy (by rw [hpay2]; exact hmem) hoy
        · cases hpe
      | some ox1 =>
        have hSubX : H_sub x = some ox1 := ih ox1 hHx
        obtain ⟨ox2, hox2, hpayEq, htEq, hotEq, _⟩ := hle x ox1 trivial hHx
        have hedge1 : TwoZoneEdge H1 LkPersistMap.empty x y := by
          rcases hedge with ⟨t, objs, sc, ⟨hx0, hns, ⟨ox, hox, ht, hot, hpay⟩ | ⟨_, hpe, _⟩⟩,
              hmem⟩ |
            ⟨elems, ⟨hx0, hns, ⟨ox, ac, hox, ht, hpay⟩ | ⟨_, _, _, hpe, _⟩⟩, hmem⟩
          · rw [hox2] at hox; injection hox with hEq; subst hEq
            exact Or.inl ⟨t, objs, sc, ⟨hx0, hns, Or.inl ⟨ox1, hHx,
              by rw [← congrArg BitVec.toNat htEq]; exact ht,
              by rw [← congrArg BitVec.toNat hotEq]; exact hot,
              hpayEq.symm.trans hpay⟩⟩, hmem⟩
          · cases hpe
          · rw [hox2] at hox; injection hox with hEq; subst hEq
            exact Or.inr ⟨elems, ⟨hx0, hns, Or.inl ⟨ox1, ac, hHx,
              by rw [← congrArg BitVec.toNat htEq]; exact ht,
              hpayEq.symm.trans hpay⟩⟩, hmem⟩
          · cases hpe
        exact hSub.2.2.1 x ox1 hSubX y hedge1 oy hoy
  refine ⟨hle2, fun p o2 a s d ls c hr2 hp2 hpay2 => ?_⟩
  rcases hNewNonMpz p o2 hp2 with ⟨o1, ho1, hpayEq⟩ | hnm
  · exact hSub.2.1 p o1 a s d ls c (hInSub p hr2 o1 ho1) (hpayEq.symm.trans hpay2)
  · exact absurd hpay2 (hnm a s d ls c)

theorem lkAlgLe_weaken_R {M : Nat} {H : LkHeapMap} {R1 R2 : BitVec 64 → Nat}
    (hle : ∀ p, R1 p ≤ R2 p) (h : LkAlgHeapInvLe M H R2) : LkAlgHeapInvLe M H R1 :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
    lkRcInv_weaken_R hle h.2.2.2.2.2.2.1,
    fun p hp => h.2.2.2.2.2.2.2 p (Nat.lt_of_lt_of_le hp (hle p))⟩

theorem lkAlgLe_add_scalar {M : Nat} {H : LkHeapMap} {R : BitVec 64 → Nat} {s : BitVec 64}
    (hs : s = 0#64 ∨ isTaggedScalar s = true) (h : LkAlgHeapInvLe M H R) :
    LkAlgHeapInvLe M H (rcAdd1 R s) := by
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, ?_, fun p hp => ?_⟩
  · rcases h.2.2.2.2.2.2.1 with ⟨addrs, hnd, hdom, hbal⟩
    refine ⟨addrs, hnd, hdom, fun p op hp => ?_⟩
    have hps : p ≠ s := fun hEq => by
      subst hEq; rcases hs with rfl | hsc
      · exact (h.1 0#64 op hp).1 rfl
      · rw [(h.1 p op hp).2] at hsc; cases hsc
    unfold rcAdd1; rw [ite_eq_right hps]; exact hbal p op hp
  · by_cases hps : p = s
    · subst hps; exact hs.elim Or.inl (Or.inr ∘ Or.inl)
    · exact h.2.2.2.2.2.2.2 p (by
        unfold rcSupp at hp ⊢; unfold rcAdd1 at hp; rw [ite_eq_right hps] at hp; exact hp)

theorem lkAlgLe_inc {M : Nat} {rt x : BitVec 64} {H : LkHeapMap} {R : BitVec 64 → Nat}
    {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post []} {X : XPost}
    (hSt : LkAlgHeapInvLe M H R) (hx : LkLiveObjAtH H x)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ m', H ⊆_heap H.incAtN x 1 → LkAlgHeapInvLe M (H.incAtN x 1) (rcAdd1 R x) →
      (LkTwoZoneExtInv rt (H.incAtN x 1) LkPersistMap.empty ext ⋆ F) m' → Q () m') :
    lkIncSpec (x, ()) m Q X := by
  have hle : H ⊆_heap H.incAtN x 1 := lkHeapLe_of_incAtN H x 1
  have hincFields : ∀ hdr : LeanObjHdr,
      (lkIncRcN hdr 1).tag = hdr.tag ∧ (lkIncRcN hdr 1).other = hdr.other ∧
      (lkIncRcN hdr 1).csSz = hdr.csSz := fun hdr => by
    unfold lkIncRcN
    split
    · exact ⟨rfl, rfl, rfl⟩
    · split
      · split <;> exact ⟨rfl, rfl, rfl⟩
      · split
        · exact ⟨rfl, rfl, rfl⟩
        · split <;> exact ⟨rfl, rfl, rfl⟩
  have hleBack : H.incAtN x 1 ⊆_heap H := fun q o' _ hq => by
    unfold LkHeapMap.incAtN at hq; cases hHx : H x with
    | none => rw [hHx] at hq; exact ⟨o', hq, rfl, rfl, rfl, rfl⟩
    | some ox =>
      rw [hHx] at hq; by_cases hqx : q = x
      · subst hqx; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq; subst hq
        exact ⟨ox, hHx, rfl, (hincFields ox.hdr).1.symm,
          (hincFields ox.hdr).2.1.symm, (hincFields ox.hdr).2.2.symm⟩
      · simp only [LkHeapMap.insert, hqx, ↓reduceIte] at hq; exact ⟨o', hq, rfl, rfl, rfl, rfl⟩
  have hInc : LkAlgHeapInvLe M (H.incAtN x 1) (rcAdd1 R x) := by
    rcases hSt with ⟨hwf, hnd, hmd, hmpz, hmpzLe, hcs, ⟨addrs, hacc⟩, hLive⟩
    have hup : ∀ q, LkLiveObjAtH H q → LkLiveObjAtH (H.incAtN x 1) q := fun q hq =>
      hq.elim Or.inl fun h1 => h1.elim (Or.inr ∘ Or.inl) fun ⟨oq, hoq⟩ =>
        let ⟨oq', hoq', _⟩ := hle q oq trivial hoq; Or.inr (Or.inr ⟨oq', hoq'⟩)
    refine ⟨fun q o' hq => let ⟨o0, ho0, _⟩ := hleBack q o' trivial hq; hwf q o0 ho0,
      fun q o' hq c hc => let ⟨o0, ho0, hpe, _⟩ := hleBack q o' trivial hq
        hup c (hnd q o0 ho0 c (hpe ▸ hc)),
      fun q e he => hmd q e (liveExprIn_mono hleBack he),
      fun q o' a s d ls c hq hpay => let ⟨o0, ho0, hpe, _⟩ := hleBack q o' trivial hq
        hmpz q o0 a s d ls c ho0 (hpe ▸ hpay),
      fun q o' a s d ls c hq hpay => let ⟨o0, ho0, hpe, _⟩ := hleBack q o' trivial hq
        hmpzLe q o0 a s d ls c ho0 (hpe ▸ hpay),
      fun q o' hq => by
        unfold LkHeapMap.incAtN at hq; cases hHx : H x with
        | none => rw [hHx] at hq; exact hcs q o' hq
        | some ox =>
          rw [hHx] at hq; by_cases hqx : q = x
          · subst hqx; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq; subst hq
            intro objs sc hpay; rw [(hincFields ox.hdr).2.2]; exact hcs q ox hHx objs sc hpay
          · simp only [LkHeapMap.insert, hqx, ↓reduceIte] at hq; exact hcs q o' hq,
      ⟨addrs, lkRcAcc_inc hacc x⟩,
      fun q hq => by
        by_cases hqx : q = x
        · subst hqx; exact hup q hx
        · exact hup q (hLive q (by
            unfold rcSupp at hq ⊢; unfold rcAdd1 at hq; rw [ite_eq_right hqx] at hq; exact hq))⟩
  rcases hx with rfl | hsc | ⟨eo, heo⟩
  · have hEq : H.incAtN 0#64 1 = H := by
      unfold LkHeapMap.incAtN
      cases h0 : H 0#64 with
      | none => rfl
      | some o0 => exact False.elim ((hSt.1 0#64 o0 h0).1 rfl)
    dsimp only [lkIncSpec]; rw [ite_eq_left (Or.inl rfl)]
    exact hQ m hle hInc (by rw [hEq]; exact hm)
  · have hEq : H.incAtN x 1 = H := by
      unfold LkHeapMap.incAtN
      cases hx0 : H x with
      | none => rfl
      | some ox => rw [(hSt.1 x ox hx0).2] at hsc; cases hsc
    dsimp only [lkIncSpec]; rw [ite_eq_left (Or.inr hsc)]
    exact hQ m hle hInc (by rw [hEq]; exact hm)
  · exact lkTwoZoneExt_inc_step hm (Or.inr (Or.inr ⟨eo, heo⟩)) fun m' hm' => hQ m' hle hInc hm'

/-- Generic fresh non-MPZ ctor insertion into `LkAlgHeapInvLe M H (rcAddList R cs)` stealing `cs`
into fresh `rc = 1` object `eo` at `p`, returning
`LkAlgHeapInvLe M (H.insert p eo) (rcAdd1 R p)`. -/
theorem lkAlgLe_insert_fresh_steal {M : Nat} {H : LkHeapMap} {R : BitVec 64 → Nat}
    {cs : List (BitVec 64)} {p : BitVec 64} {eo : LkHeapObj}
    (hSt : LkAlgHeapInvLe M H (rcAddList R cs))
    (hp0 : p ≠ 0#64) (hns : isTaggedScalar p = false) (hfresh : H p = none)
    (hrc1 : eo.hdr.rc = 1#32) (hch : eo.pay.children = cs)
    (hnm : ∀ a s d ls c, eo.pay ≠ .mpz a s d ls c) (hcsEo : LkObjCsSzWf eo)
    (hchLive : ∀ c ∈ cs, LkLiveObjAtH H c)
    (hMdAtP : ∀ e, LiveExprIn (H.insert p eo) p e → lkMDataDepth e ≤ M ∧ LkExprEmptyMData e) :
    H ⊆_heap H.insert p eo ∧ LkAlgHeapInvLe M (H.insert p eo) (rcAdd1 R p) := by
  rcases hSt with ⟨hwf, hnd, hmd, hmpz, hmpzLe, hcs, ⟨addrs, hacc⟩, hRlive⟩
  have hle := lkHeapLe_of_alloc (obj := eo) hfresh
  have hR0live : ∀ q, rcSupp R q → LkLiveObjAtH H q := fun q hq =>
    hRlive q (Nat.lt_of_lt_of_le hq (rcAddList_ge_base R cs q))
  have hup : ∀ q, LkLiveObjAtH H q → LkLiveObjAtH (H.insert p eo) q := fun q hq =>
    hq.elim Or.inl fun h1 => h1.elim (Or.inr ∘ Or.inl) fun ⟨oq, hoq⟩ =>
      let ⟨oq', hoq', _⟩ := hle q oq trivial hoq; Or.inr (Or.inr ⟨oq', hoq'⟩)
  have hnd' : LkHeapNoDanglingH (H.insert p eo) := fun q o hq c hc => by
    by_cases hqp : q = p
    · subst hqp; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq; subst hq
      rw [hch] at hc; exact hup c (hchLive c hc)
    · simp only [LkHeapMap.insert, hqp, ↓reduceIte] at hq; exact hup c (hnd q o hq c hc)
  have hmd' : ∀ q e, LiveExprIn (H.insert p eo) q e → lkMDataDepth e ≤ M ∧ LkExprEmptyMData e := by
    intro q e he
    by_cases hqp : q = p
    · subst hqp; exact hMdAtP e he
    · -- `q ≠ p` and `p` is fresh with no incoming edges from `H`: `LiveExprIn H q e`!
      have he0 : LiveExprIn H q e := by
        have hSubBack : LkHeapLeOn (fun x => x ≠ p) (H.insert p eo) H := fun x ox hxne hxo => by
          simp only [LkHeapMap.insert, hxne, ↓reduceIte] at hxo
          exact ⟨ox, hxo, rfl, rfl, rfl, rfl⟩
        have hclBack : HeapClosed (H.insert p eo) (fun x => x ≠ p) := by
          intro x y hxne hedge
          rcases hedge with ⟨_, objs, _, ⟨_, _, ⟨ox, hox, _, _, hpayx⟩ | ⟨_, hpe, _⟩⟩, hmem⟩ |
            ⟨_, ⟨_, _, ⟨ox, _, hox, _, hpayx⟩ | ⟨_, _, _, hpe, _⟩⟩, hmem⟩
          · simp only [LkHeapMap.insert, hxne, ↓reduceIte] at hox
            rcases hnd x ox hox y (by rw [hpayx]; exact hmem) with rfl | hsc | ⟨oy, hoy⟩
            · exact Ne.symm hp0
            · exact fun hEq => by subst hEq; rw [hns] at hsc; cases hsc
            · exact fun hEq => by subst hEq; rw [hfresh] at hoy; cases hoy
          · cases hpe
          · simp only [LkHeapMap.insert, hxne, ↓reduceIte] at hox
            rcases hnd x ox hox y (by rw [hpayx]; exact hmem) with rfl | hsc | ⟨oy, hoy⟩
            · exact Ne.symm hp0
            · exact fun hEq => by subst hEq; rw [hns] at hsc; cases hsc
            · exact fun hEq => by subst hEq; rw [hfresh] at hoy; cases hoy
          · cases hpe
        exact liveExprIn_mono_on hSubBack hclBack hqp he
      exact hmd q e he0
  have hmpz' : LkHeapMpzWf (H.insert p eo) := fun q o a s d ls c hq hpay => by
    by_cases hqp : q = p
    · subst hqp; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq; subst hq
      exact absurd hpay (hnm a s d ls c)
    · simp only [LkHeapMap.insert, hqp, ↓reduceIte] at hq; exact hmpz q o a s d ls c hq hpay
  have hmpzLe' : LkHeapMpzBoundLe (H.insert p eo) := fun q o a s d ls c hq hpay => by
    by_cases hqp : q = p
    · subst hqp; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq; subst hq
      exact absurd hpay (hnm a s d ls c)
    · simp only [LkHeapMap.insert, hqp, ↓reduceIte] at hq; exact hmpzLe q o a s d ls c hq hpay
  have hcs' : ∀ q o, (H.insert p eo) q = some o → LkObjCsSzWf o := fun q o hq => by
    by_cases hqp : q = p
    · subst hqp; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq; subst hq
      exact hcsEo
    · simp only [LkHeapMap.insert, hqp, ↓reduceIte] at hq; exact hcs q o hq
  have hRc' : LkRcInv (H.insert p eo) (rcAdd1 R p) :=
    ⟨p :: addrs, lkRcAcc_alloc_steal_list hacc hnd hR0live hp0 hns hfresh hrc1 hch fun c hc => by
      rcases hchLive c hc with rfl | hsc | ⟨oc, hoc⟩
      · exact Ne.symm hp0
      · exact fun hEq => by subst hEq; rw [hns] at hsc; cases hsc
      · exact fun hEq => by subst hEq; rw [hfresh] at hoc; cases hoc⟩
  have hLive' : ∀ q, rcSupp (rcAdd1 R p) q → LkLiveObjAtH (H.insert p eo) q := fun q hq => by
    by_cases hqp : q = p
    · subst hqp; exact Or.inr (Or.inr ⟨eo, by simp [LkHeapMap.insert]⟩)
    · exact hup q (hR0live q (by
        unfold rcSupp at hq ⊢; unfold rcAdd1 at hq; rw [ite_eq_right hqp] at hq; exact hq))
  exact ⟨hle,
    (fun q o hq => by
      by_cases hqp : q = p
      · subst hqp; exact ⟨hp0, hns⟩
      · simp only [LkHeapMap.insert, hqp, ↓reduceIte] at hq; exact hwf q o hq),
    hnd', hmd', hmpz', hmpzLe', hcs', hRc', hLive'⟩

/-- Split `LkTwoZoneExtInv rt H_real ...` into `MultiHeapInv rt regs live ⋆ Eq mR` alongside
strict-subheap `lkHeapObjsMem H addrs_H` AND `LkNatPairCompat (LiveNatIn H) mR`! -/
theorem lkAlgLe_split_multiHeap_sub {rt : BitVec 64} {H H_real : LkHeapMap}
    {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64}
    (hwfR : LkHeapWf H_real)
    (hsub : ∀ p o, H p = some o → H_real p = some o) (hmpzB : LkHeapMpzBoundWf H)
    (hm : (LkTwoZoneExtInv rt H_real LkPersistMap.empty ext ⋆ F) m) :
    ∃ (regs : List RegionEntry) (live : AllocMap) (addrsH : List (BitVec 64))
      (mR : Mem 64) (Fsub : Mem 64 → Prop),
      addrsH.Nodup ∧ (∀ p, (∃ o, H p = some o) ↔ p ∈ addrsH) ∧
      LkHeapWf H ∧ (∀ p o, H p = some o → o.pay.Wf o.hdr o.cap) ∧
      (MultiHeapInv rt regs live ⋆ Eq mR) m ∧
      (lkHeapObjsMem H addrsH ⋆ Fsub) mR ∧
      LkNatPairCompat (LiveNatIn H) mR ∧
      (∀ regs' m', (MultiHeapInv rt regs' live ⋆ Eq mR) m' →
        (LkTwoZoneExtInv rt H_real LkPersistMap.empty ext ⋆ F) m') := by
  obtain ⟨regs, live, addrs, mR, F0, hnd, hdom, hwfO, hmMH, hmObjs, hRep⟩ :=
    lkAlgRc_split_multiHeap hm
  have hmSplit := lkHeapObjsMem_split_sub_c hsub addrs F0 mR hmObjs
  have hndH : (addrs.filter fun p => (H p).isSome).Nodup := hnd.filter _
  have hdomH : ∀ p, (∃ o, H p = some o) ↔ p ∈ addrs.filter (fun p => (H p).isSome) := by
    intro p; rw [List.mem_filter]; constructor
    · rintro ⟨o, ho⟩; exact ⟨(hdom p).mp ⟨o, hsub p o ho⟩, by simp [ho]⟩
    · rintro ⟨_, his⟩; exact Option.isSome_iff_exists.mp his
  have hwfH : LkHeapWf H := fun p o hp => hwfR p o (hsub p o hp)
  have hwfOH : ∀ p o, H p = some o → o.pay.Wf o.hdr o.cap := fun p o hp => hwfO p o (hsub p o hp)
  have hNC : LkNatPairCompat (LiveNatIn H) mR :=
    lkHeapObjsMem_to_natPairCompat hndH hdomH hwfH hwfOH hmpzB hmSplit
  exact ⟨regs, live, addrs.filter (fun p => (H p).isSome), mR,
    lkHeapObjsMem H_real (addrs.filter fun p => (H p).isNone) ⋆ F0,
    hndH, hdomH, hwfH, hwfOH, hmMH, hmSplit, hNC, hRep⟩

/-! ## 2. Zero-Reproof Read-Only `SfTcMemSafeInvAtMemReach` Lifts (`exprEqv`, `hasLooseBVar`) -/

/-- Unconditional `TcMsExprOps.exprEqv_ok` over `SfTcMemSafeInvAtMemReachEx` directly from
`sfAssemblyCore_compiledCalleeEnv.hExprEqvHeap` on strict subheap `H ⊆ H_real`! -/
theorem msReach_exprEqv_ok {cfg rawBase extInv Ψ H R A F d k a aE b bE m} {Q : Post [i32]}
    (hm : SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H R A F d k m)
    (ha : LiveExprIn H a aE) (hb : LiveExprIn H b bE)
    (hQ : ∀ r m', SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H R A F d k m' → Q (r, ()) m') :
    sfTcTotalTermCompiledEnv Ψ "lk_expr_eqv" [i64, i64, i64, i64] [i32]
      (cfg.rt, cfg.pool, a, b, ()) m Q (fun _ _ _ _ => False) := by
  apply sfMs_lift_asm (sfAssemblyCore_compiledCalleeEnv Ψ).hExprEqvHeap
  rcases hm with ⟨mF, mExt, mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm, nodes,
    hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC, hdisjBA,
    hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen,
    hch, hlp, hng, hngIdx, hmem⟩
  let H_ab := lkHeapReachPart H (fun q => q = a ∨ q = b)
  have hSubAbH : ∀ p o, H_ab p = some o → H p = some o := fun p o hp => by
    classical
    unfold H_ab lkHeapReachPart at hp
    split at hp
    · exact hp
    · cases hp
  have hSubAbR : ∀ p o, H_ab p = some o → H_real p = some o := fun p o hp =>
    hSub.1 p o (hSubAbH p o hp)
  have hmpzAb : LkHeapMpzBoundWf H_ab := fun p o a0 s d ls c hp hpay =>
    hSub.2.1 p o a0 s d ls c (hSubAbH p o hp) hpay
  obtain ⟨regs, live, addrsH, mR, Fsub, hndH, hdomH, hwfH, hwfOH, hmMH, hmSub, _, hRep⟩ :=
    lkAlgLe_split_multiHeap_sub hwf hSubAbR hmpzAb hmem
  have haR : LiveExprIn H_real a aE := liveExprIn_mono (lkHeapStrictSub_le hSub) ha
  have hbR : LiveExprIn H_real b bE := liveExprIn_mono (lkHeapStrictSub_le hSub) hb
  have hwfH0 : LkHeapWf H := fun p o hp => hwf p o (hSub.1 p o hp)
  have hSubH_R : ∀ p o, H p = some o → o.pay.Wf o.hdr o.cap := by
    obtain ⟨_, _, _, _, _, _, _, _, hwfOR, _, _, _, _⟩ :=
      lkAlgLe_split_multiHeap_sub hwf hSub.1 hSub.2.1 hmem
    exact hwfOR
  have hndH_ab : LkHeapNoDanglingH H_ab := by
    classical
    intro q o hq c hc
    unfold H_ab lkHeapReachPart at hq
    by_cases hrq : HeapReach H (fun p => p = a ∨ p = b) q
    · rw [ite_eq_left hrq] at hq
      have hshape : IsExprTreeObj o := by
        rcases heapReach_or_cases hrq with hra | hrb
        · exact liveExprIn_reach_shape hwfH0 ha (hmd a aE haR).2 q o
            (heapReach_mono_root (fun _ h => h.symm) _ hra) hq
        · exact liveExprIn_reach_shape hwfH0 hb (hmd b bE hbR).2 q o
            (heapReach_mono_root (fun _ h => h.symm) _ hrb) hq
      rcases hshape with ⟨objs, sc, hpay⟩ | ⟨_, _, _, _, hpay⟩ | ⟨_, _, _, _, _, hpay⟩
      · rw [hpay] at hc; dsimp only [LkObjPayload.children] at hc
        rcases hnd q o (hSub.1 q o hq) c (by rw [hpay]; exact hc) with rfl | hsc | ⟨oc, hoc⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl hsc)
        · have hwfq := hSubH_R q o hq; rw [hpay] at hwfq
          have hedgeR : TwoZoneEdge H_real LkPersistMap.empty q c :=
            Or.inl ⟨o.hdr.tag.toNat, objs, sc,
              ⟨(hwf q o (hSub.1 q o hq)).1, (hwf q o (hSub.1 q o hq)).2,
               Or.inl ⟨o, hSub.1 q o hq, rfl, hwfq.2.1, hpay⟩⟩, hc⟩
          have hocH : H c = some oc := hSub.2.2.1 q o hq c hedgeR oc hoc
          have hedgeH : TwoZoneEdge H LkPersistMap.empty q c :=
            Or.inl ⟨o.hdr.tag.toNat, objs, sc,
              ⟨(hwfH0 q o hq).1, (hwfH0 q o hq).2, Or.inl ⟨o, hq, rfl, hwfq.2.1, hpay⟩⟩, hc⟩
          have hrc : HeapReach H (fun p => p = a ∨ p = b) c := TwoZoneReach.step hrq hedgeH
          exact Or.inr (Or.inr
            ⟨oc, by unfold H_ab lkHeapReachPart; rw [ite_eq_left hrc]; exact hocH⟩)
      · rw [hpay] at hc; cases hc
      · rw [hpay] at hc; cases hc
    · rw [ite_eq_right hrq] at hq; cases hq
  have hleAb : LkHeapLeOn (HeapReach H (fun q => q = a ∨ q = b)) H H_ab := fun p o hp hHp => by
    classical exact ⟨o,
      by unfold H_ab lkHeapReachPart; rw [ite_eq_left hp]; exact hHp, rfl, rfl, rfl, rfl⟩
  have haAb : LiveExprIn H_ab a aE :=
    liveExprIn_mono_on hleAb (heapClosed_reach H _) (TwoZoneReach.root (Or.inl rfl)) ha
  have hbAb : LiveExprIn H_ab b bE :=
    liveExprIn_mono_on hleAb (heapClosed_reach H _) (TwoZoneReach.root (Or.inr rfl)) hb
  have htcSub : LkHeapTcWf cfg.M H_ab :=
    ⟨hmpzAb, hndH_ab, fun p e he => hmd p e (liveExprIn_mono
      (fun q o _ hq => ⟨o, hSubAbR q o hq, rfl, rfl, rfl, rfl⟩) he)⟩
  refine ⟨cfg.M, H_ab, addrsH, Fsub, aE, bE, regs, live, mR, hndH, hdomH, hwfH, hwfOH, htcSub,
    hmMH, hmSub, haAb, hbAb, fun res regs' m' _ hm' _ => ?_⟩
  exact hQ res m' ⟨mF, mExt, mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm, nodes,
    hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC, hdisjBA,
    hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen,
    hch, hlp, hng, hngIdx, hRep regs' m' hm'⟩

/-! ## 3. Compiled C0 WP #1: `lk_nat_lit_to_ctor` over `LkAlgHeapInvLe` -/

/-- Inclusive-MPZ (`LkAlgHeapInvLe`) specification for compiled `lk_nat_lit_to_ctor`. -/
@[expose] def lkNatLitToCtorLeSpec : Spec [i64, i64, i64] [i64] :=
  fun (rt, _pool, e, ()) m Q _ =>
    ∃ (M : Nat) (H : LkHeapMap) (R : BitVec 64 → Nat) (eE : LkExpr)
      (ext : AllocMap) (F : Mem 64 → Prop),
      LkExtFramed ext F ∧ LkAlgHeapInvLe M H R ∧ LiveExprIn H e eE ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m ∧
      ∀ (r : BitVec 64) (H' : LkHeapMap) (m' : Mem 64),
        LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
        LkAlgHeapInvLe M H' (if r = 0#64 then R else rcAdd1 R r) →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' →
        (r ≠ 0#64 → H ⊆_heap H' ∧ H r = none ∧ ∃ n : Nat,
          (eE = .lit (.natVal n) ∨ (n = 0 ∧ eE = .const (lkStrName2 "Nat" "zero") [])) ∧
          ((n = 0 ∧ LiveExprIn H' r (.const (lkStrName2 "Nat" "zero") [])) ∨
           (0 < n ∧ LiveExprIn H' r
             (.app (.const (lkStrName2 "Nat" "succ") []) (.lit (.natVal (n - 1))))))) →
        Q (r, ()) m'

theorem lkNatLitToCtorLeSpec_xfree : lkNatLitToCtorLeSpec.XFree := by xfree

theorem lkNatLitToCtorLeSpec_mono :
    ∀ xs m Q1 Q2 X1 X2, lkNatLitToCtorLeSpec xs m Q1 X1 →
      (∀ r m', Q1 r m' → Q2 r m') → lkNatLitToCtorLeSpec xs m Q2 X2 := by
  rintro ⟨rt, pool, e, ⟨⟩⟩ m Q1 Q2 _ _ ⟨M, H, R, eE, ext, F, hFr, hinv, he, hm, hQ⟩ himp
  exact ⟨M, H, R, eE, ext, F, hFr, hinv, he, hm,
    fun r H' m' hle hinv' hm' hr => himp _ _ (hQ r H' m' hle hinv' hm' hr)⟩

/-- Unconditional `lk_expr_mk_app` step over `LkAlgHeapInvLe` (`≤ lkMaxMpzLimbs`). -/
theorem lkAlgLe_exprMkApp_step {M : Nat} {rt fnP argP : BitVec 64} {fnE argE : LkExpr}
    {H : LkHeapMap} {R : BitVec 64 → Nat} {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hExtFr : LkExtFramed ext F)
    (hinv : LkAlgHeapInvLe M H (rcAdd1 (rcAdd1 R fnP) argP))
    (hfn : LiveExprIn H fnP fnE) (harg : LiveExprIn H argP argE)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ r H' m',
      ((r = 0#64 ∧ LkHeapLeOn (HeapReach H (rcSupp R)) H H' ∧
        LkAlgHeapInvLe M H' R ∧ (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m') ∨
       (r ≠ 0#64 ∧ H ⊆_heap H' ∧ H r = none ∧
        LkAlgHeapInvLe M H' (rcAdd1 R r) ∧
        LiveExprIn H' r (.app fnE argE) ∧
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m')) → Q (r, ()) m') :
    lkExprMkAppExtSpec (rt, fnP, argP, ()) m Q X := by
  have hinvL : LkLiveHeapInv rt H m := lkTwoZoneExt_to_liveHeapInv hm hinv.2.2.2.2.2.1
  obtain ⟨fHdr, _, hmF⟩ := lkLiveHeapInv_extract_expr_data hinvL hfn
  obtain ⟨aHdr, _, hmA⟩ := lkLiveHeapInv_extract_expr_data hinvL harg
  obtain ⟨regs, live, rm, R0, hmU, _, hKeep, hIns⟩ := lkTwoZoneExt_unpack_mh hm
  refine ⟨fHdr, aHdr, fnE.data, argE.data, regs, live, rm, R0, ⟨_, hmF⟩, ⟨_, hmA⟩, hmU,
    fun m1 _ hm1' => ?_, fun p m' hres => ?_⟩
  · have hm1TZ := hKeep regs m1 ⟨rfl, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩ hm1'
    have hSwap : rcAdd1 (rcAdd1 R fnP) argP = rcAdd1 (rcAdd1 R argP) fnP := by
      funext q; unfold rcAdd1; split <;> split <;> omega
    refine lkAlg_dec_step_le hExtFr (hSwap ▸ hinv) hm1TZ fun _ H1 m2 hle1 hLe1 _ hm2 => ?_
    refine lkAlg_dec_step_le hExtFr hLe1 hm2 fun _ H2 m3 hle2 hLe2 _ hm3 => ?_
    have hle02 : LkHeapLeOn (HeapReach H (rcSupp R)) H H2 := by
      intro p o hp hHo
      have hp1 : HeapReach H (rcSupp (rcAdd1 R argP)) p :=
        heapReach_mono_root (rcSupp_sub_add1 R argP) p hp
      obtain ⟨o1, ho1, h1, h2, h3, h4⟩ := hle1 p o hp1 hHo
      have hpR1 : HeapReach H1 (rcSupp R) p :=
        heapReach_mono_leOn_sub (heapClosed_reach H _) hle1
          (fun q hq => TwoZoneReach.root (rcSupp_sub_add1 R argP q hq)) p hp
      obtain ⟨o2, ho2, h5, h6, h7, h8⟩ := hle2 p o1 hpR1 ho1
      exact ⟨o2, ho2, h5.trans h1, h6.trans h2, h7.trans h3, h8.trans h4⟩
    exact hQ 0#64 H2 m3 (Or.inl ⟨rfl, hle02, hLe2, hm3⟩)
  · rcases hres with ⟨regs', cap, hgeom, hp0, hpAl, hpNs, h32, hcapEq, hnone, hm1⟩
    have hcapLt : cap ≤ 2 ^ 64 := by subst hcapEq; decide
    let eo : LkHeapObj :=
      { hdr := lkMkCtorHdr 5 2 8, cap := cap
        pay := .ctor [fnP, argP] (scalarToBytes i64 (LkExpr.app fnE argE).data) }
    have heoWf : eo.pay.Wf eo.hdr eo.cap := by
      dsimp only [eo, LkObjPayload.Wf, lkMkCtorHdr]
      rw [scalarToBytes_length, show [fnP, argP].length = 2 from rfl]
      exact ⟨by decide, by decide, by decide, by omega, hcapLt⟩
    have heoCs : LkObjCsSzWf eo := by
      intro objs sc hpay; dsimp only [eo] at hpay; cases hpay
      dsimp only [eo]; rw [scalarToBytes_length, show [fnP, argP].length = 2 from rfl,
        show (lkMkCtorHdr 5 2 8).csSz.toNat = 32 by decide]
      exact ⟨by decide, by omega⟩
    have hdataEq : lkExprMkAppData fnE.data argE.data = (LkExpr.app fnE argE).data := rfl
    have hm1Pay : (MultiHeapInv rt regs' (live.insert p cap) ⋆
        lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
        LeanObjHdr.bytesRep.atPtr p eo.hdr ⋆ eo.pay.atPtr p cap ⋆ R0) m' := by
      have hpay : eo.pay.atPtr p cap = (cell64 (p + 8#64) fnP ⋆ cell64 (p + 16#64) argP ⋆
          cell64 (p + 24#64) (LkExpr.app fnE argE).data ⋆ region (p + 32#64) (cap - 32)) := by
        funext m0; dsimp only [eo, LkObjPayload.atPtr]
        rw [array64_cons, array64_cons, array64_nil, sep_emp]
        have hsc : bytes (p + 24#64) (scalarToBytes i64 (LkExpr.app fnE argE).data) =
            cell64 (p + 24#64) (LkExpr.app fnE argE).data := rfl
        have hlen2 : [fnP, argP].length = 2 := rfl
        have ha1 : p + 8#64 + 8 = p + 16#64 := by bv_omega
        have ha2 : p + BitVec.ofNat 64 (8 + [fnP, argP].length * 8) = p + 24#64 := by
          rw [hlen2]
        have ha3 : p + BitVec.ofNat 64
            (8 + [fnP, argP].length * 8 + (scalarToBytes i64 (LkExpr.app fnE argE).data).length) =
            p + 32#64 := by rw [hlen2, scalarToBytes_length]; rfl
        have hs1 : 8 + [fnP, argP].length * 8 +
            (scalarToBytes i64 (LkExpr.app fnE argE).data).length = 32 := by
          rw [hlen2, scalarToBytes_length]; rfl
        rw [ha1, ha2, ha3, hs1, hsc]
      dsimp only [eo] at hpay ⊢; rw [hpay, ← hdataEq]; fperm hm1
    obtain ⟨hHnone, hmTZ'⟩ := hIns p cap regs' m' eo.hdr eo.pay hgeom hp0 hpAl hpNs
      (show (lkMkCtorHdr 5 2 8).rc ≠ 0#32 by decide) hnone heoWf rfl hm1Pay
    have hRList : rcAdd1 (rcAdd1 R fnP) argP = rcAddList R [fnP, argP] := by
      funext q; simp only [rcAddList, rcAdd1]; split <;> split <;> omega
    have hMdP : ∀ e, LiveExprIn (H.insert p eo) p e → lkMDataDepth e ≤ M ∧ LkExprEmptyMData e := by
      intro e he
      have hApp : LiveExprIn (H.insert p eo) p (.app fnE argE) :=
        ⟨fnP, argP, ⟨hp0, hpNs, Or.inl ⟨eo, by simp [LkHeapMap.insert], rfl, rfl, rfl⟩⟩,
          liveExprIn_mono (lkHeapLe_of_alloc hHnone) hfn,
          liveExprIn_mono (lkHeapLe_of_alloc hHnone) harg⟩
      have hwf' : LkHeapWf (H.insert p eo) := fun q o hq => by
        by_cases hqp : q = p
        · subst hqp; exact ⟨hp0, hpNs⟩
        · simp only [LkHeapMap.insert, hqp, ↓reduceIte] at hq; exact hinv.1 q o hq
      have hEq := liveExprIn_func hwf' he hApp; subst hEq
      have hfMd := hinv.2.2.1 fnP fnE hfn
      have haMd := hinv.2.2.1 argP argE harg
      exact ⟨by unfold lkMDataDepth; exact Nat.zero_le _, ⟨hfMd.2, haMd.2⟩⟩
    have ⟨hle, hLe'⟩ := lkAlgLe_insert_fresh_steal (hRList ▸ hinv) hp0 hpNs hHnone
      (show (lkMkCtorHdr 5 2 8).rc = 1#32 by decide) rfl
      (fun _ _ _ _ _ h => by cases h) heoCs
      (fun c hc => by
        dsimp only [eo, LkObjPayload.children] at hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl
        · exact UnivTcDefEqDeltaWpBase.liveExprIn_liveObjAtH hfn
        · exact UnivTcDefEqDeltaWpBase.liveExprIn_liveObjAtH harg)
      hMdP
    have hApp : LiveExprIn (H.insert p eo) p (.app fnE argE) :=
      ⟨fnP, argP, ⟨hp0, hpNs, Or.inl ⟨eo, by simp [LkHeapMap.insert], rfl, rfl, rfl⟩⟩,
        liveExprIn_mono hle hfn, liveExprIn_mono hle harg⟩
    exact hQ p (H.insert p eo) m' (Or.inr ⟨hp0, hle, hHnone, hLe', hApp, hmTZ'⟩)

/-! ## 4. General `LkFreshRcOk → LkAlgHeapInvLe`, Subheap Comparators, & `lk_nat_lit_to_ctor` -/

private theorem lkInDeg_perm_le {H : LkHeapMap} {xs ys : List (BitVec 64)}
    (hperm : xs.Perm ys) (p : BitVec 64) : lkInDeg H xs p = lkInDeg H ys p := by
  induction hperm with
  | nil => rfl
  | cons a _ ih => simp only [lkInDeg, ih]
  | swap a b _ => simp only [lkInDeg]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private theorem lkFresh_expr_no_mdata_le {H0 H : LkHeapMap}
    (hFrObj : ∀ p o, H p = some o → H0 p = none → LkFreshObjWf H0 H p o) :
    ∀ {p : BitVec 64} {e : LkExpr}, H0 p = none → LiveExprIn H p e →
      lkMDataDepth e = 0 ∧ LkExprEmptyMData e := by
  intro p e hp0 he
  induction e generalizing p with
  | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | lit _ => exact ⟨rfl, trivial⟩
  | app f a ihf iha =>
    rcases he with ⟨fp, ap, ⟨_, _, ⟨op, hop, _, _, hpay⟩ | ⟨_, hpe, _⟩⟩, hf, ha⟩
    · have hch := (hFrObj p op hop hp0).2.2.2.2.2
      have hfp0 : H0 fp = none := by
        rcases hch fp (by rw [hpay]; simp [LkObjPayload.children]) with rfl | hsc | ⟨hn, _⟩
        · exact False.elim ((UnivTcCicRuntimeWpBase.liveExprIn_heap_some hf).1 rfl)
        · rw [(UnivTcCicRuntimeWpBase.liveExprIn_heap_some hf).2.1] at hsc; cases hsc
        · exact hn
      have hap0 : H0 ap = none := by
        rcases hch ap (by rw [hpay]; simp [LkObjPayload.children]) with rfl | hsc | ⟨hn, _⟩
        · exact False.elim ((UnivTcCicRuntimeWpBase.liveExprIn_heap_some ha).1 rfl)
        · rw [(UnivTcCicRuntimeWpBase.liveExprIn_heap_some ha).2.1] at hsc; cases hsc
        · exact hn
      exact ⟨rfl, ⟨(ihf hfp0 hf).2, (iha hap0 ha).2⟩⟩
    · cases hpe
  | lam _ ty bd _ iht ihb | forallE _ ty bd _ iht ihb =>
    rcases he with ⟨_, tp, bp, ⟨_, _, ⟨op, hop, _, _, hpay⟩ | ⟨_, hpe, _⟩⟩, _, ht, hb⟩
    · have hch := (hFrObj p op hop hp0).2.2.2.2.2
      have htp0 : H0 tp = none := by
        rcases hch tp (by rw [hpay]; simp [LkObjPayload.children]) with rfl | hsc | ⟨hn, _⟩
        · exact False.elim ((UnivTcCicRuntimeWpBase.liveExprIn_heap_some ht).1 rfl)
        · rw [(UnivTcCicRuntimeWpBase.liveExprIn_heap_some ht).2.1] at hsc; cases hsc
        · exact hn
      have hbp0 : H0 bp = none := by
        rcases hch bp (by rw [hpay]; simp [LkObjPayload.children]) with rfl | hsc | ⟨hn, _⟩
        · exact False.elim ((UnivTcCicRuntimeWpBase.liveExprIn_heap_some hb).1 rfl)
        · rw [(UnivTcCicRuntimeWpBase.liveExprIn_heap_some hb).2.1] at hsc; cases hsc
        · exact hn
      exact ⟨rfl, ⟨(iht htp0 ht).2, (ihb hbp0 hb).2⟩⟩
    · cases hpe
  | letE _ ty val bd _ iht ihv ihb =>
    rcases he with ⟨_, tp, vp, bp, ⟨_, _, ⟨op, hop, _, _, hpay⟩ | ⟨_, hpe, _⟩⟩, _, ht, hv, hb⟩
    · have hch := (hFrObj p op hop hp0).2.2.2.2.2
      have htp0 : H0 tp = none := by
        rcases hch tp (by rw [hpay]; simp [LkObjPayload.children]) with rfl | hsc | ⟨hn, _⟩
        · exact False.elim ((UnivTcCicRuntimeWpBase.liveExprIn_heap_some ht).1 rfl)
        · rw [(UnivTcCicRuntimeWpBase.liveExprIn_heap_some ht).2.1] at hsc; cases hsc
        · exact hn
      have hvp0 : H0 vp = none := by
        rcases hch vp (by rw [hpay]; simp [LkObjPayload.children]) with rfl | hsc | ⟨hn, _⟩
        · exact False.elim ((UnivTcCicRuntimeWpBase.liveExprIn_heap_some hv).1 rfl)
        · rw [(UnivTcCicRuntimeWpBase.liveExprIn_heap_some hv).2.1] at hsc; cases hsc
        · exact hn
      have hbp0 : H0 bp = none := by
        rcases hch bp (by rw [hpay]; simp [LkObjPayload.children]) with rfl | hsc | ⟨hn, _⟩
        · exact False.elim ((UnivTcCicRuntimeWpBase.liveExprIn_heap_some hb).1 rfl)
        · rw [(UnivTcCicRuntimeWpBase.liveExprIn_heap_some hb).2.1] at hsc; cases hsc
        · exact hn
      exact ⟨rfl, ⟨(iht htp0 ht).2, (ihv hvp0 hv).2, (ihb hbp0 hb).2⟩⟩
    · cases hpe
  | mdata _ _ _ =>
    rcases he with ⟨_, _, ⟨_, _, ⟨op, hop, ht, _, _⟩ | ⟨_, hpe, _⟩⟩, _, _⟩
    · exact False.elim ((hFrObj p op hop hp0).2.2.1 (BitVec.eq_of_toNat_eq ht))
    · cases hpe
  | proj _ _ st ihs =>
    rcases he with ⟨_, _, stp, ⟨_, _, ⟨op, hop, _, _, hpay⟩ | ⟨_, hpe, _⟩⟩, _, _, hst⟩
    · have hch := (hFrObj p op hop hp0).2.2.2.2.2
      have hsp0 : H0 stp = none := by
        rcases hch stp (by rw [hpay]; simp [LkObjPayload.children]) with rfl | hsc | ⟨hn, _⟩
        · exact False.elim ((UnivTcCicRuntimeWpBase.liveExprIn_heap_some hst).1 rfl)
        · rw [(UnivTcCicRuntimeWpBase.liveExprIn_heap_some hst).2.1] at hsc; cases hsc
        · exact hn
      exact ⟨rfl, (ihs hsp0 hst).2⟩
    · cases hpe

/-- Universal fresh-subgraph lifting `LkFreshRcOk H0 H roots → LkAlgHeapInvLe M H (R0 + roots)`. -/
theorem lkAlgLe_freshRcOk_to_algLe {M : Nat} {H0 H : LkHeapMap} {R0 : BitVec 64 → Nat}
    {roots : List (BitVec 64)}
    (hinv : LkAlgHeapInvLe M H0 R0) (hfr : LkFreshRcOk H0 H roots) :
    LkAlgHeapInvLe M H (fun p => R0 p + roots.count p) := by
  obtain ⟨hwf0, hnd0, hmd0, hmpz0, hmpzLe0, hcs0, ⟨addrs0, hacc0⟩, hR0live⟩ := hinv
  have hcsH : ∀ q o, H q = some o → LkObjCsSzWf o := lkFreshRcOk_to_csSzWf hcs0 hfr
  obtain ⟨h0Sub, _, _, _, _, hFrObj, _, _, hRootsFr, addrs, hndA, hdomA, hFrRc⟩ := hfr
  have hwfH : LkHeapWf H := fun p o hp => by
    cases h0 : H0 p with
    | some o0 => exact hwf0 p o0 h0
    | none => exact ⟨(hFrObj p o hp h0).1, (hFrObj p o hp h0).2.1⟩
  have hliveUp : ∀ p, LkLiveObjAtH H0 p → LkLiveObjAtH H p := fun p hp =>
    hp.elim Or.inl fun h1 => h1.elim (Or.inr ∘ Or.inl) fun ⟨o, ho⟩ =>
      Or.inr (Or.inr ⟨o, (h0Sub p o ho).2.2⟩)
  have hndH : LkHeapNoDanglingH H := fun p o hp c hc => by
    cases h0 : H0 p with
    | some o0 =>
      have hoEq : o = o0 := Option.some.inj (hp.symm.trans (h0Sub p o0 h0).2.2)
      subst hoEq; exact hliveUp c (hnd0 p o h0 c hc)
    | none =>
      rcases (hFrObj p o hp h0).2.2.2.2.2 c hc with rfl | hsc | ⟨_, oc, hoc⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl hsc)
      · exact Or.inr (Or.inr ⟨oc, hoc⟩)
  have hmdH : ∀ q e, LiveExprIn H q e → lkMDataDepth e ≤ M ∧ LkExprEmptyMData e := fun q e he => by
    cases h0 : H0 q with
    | none =>
      have ⟨hd, hem⟩ := lkFresh_expr_no_mdata_le hFrObj h0 he
      exact ⟨by omega, hem⟩
    | some oq =>
      have hleBack : LkHeapLeOn (LkLiveObjAtH H0) H H0 := fun r obj hr hobj => by
        cases h0r : H0 r with
        | some o0 =>
          have heq := (h0Sub r o0 h0r).2.2; rw [hobj] at heq; cases heq
          exact ⟨obj, rfl, rfl, rfl, rfl, rfl⟩
        | none =>
          have hw := hFrObj r obj hobj h0r
          rcases hr with r0 | rsc | ⟨o0, ho0⟩
          · exact absurd r0 hw.1
          · rw [hw.2.1] at rsc; cases rsc
          · rw [h0r] at ho0; cases ho0
      have hcl : HeapClosed H (LkLiveObjAtH H0) := by
        intro r s hr hedge
        rcases hedge with ⟨_, objs, _, ⟨_, _, ⟨o, ho, _, _, hpay⟩ | ⟨_, hp, _⟩⟩, hmem⟩ |
          ⟨elems, ⟨_, _, ⟨o, _, ho, _, hpay⟩ | ⟨_, _, _, hp, _⟩⟩, hmem⟩
        · cases h0r : H0 r with
          | some o0 =>
            have heq := (h0Sub r o0 h0r).2.2; rw [ho] at heq; cases heq
            exact hnd0 r o h0r s (by rw [hpay]; exact hmem)
          | none =>
            have hw := hFrObj r o ho h0r
            rcases hr with r0 | rsc | ⟨o0, ho0⟩
            · exact absurd r0 hw.1
            · rw [hw.2.1] at rsc; cases rsc
            · rw [h0r] at ho0; cases ho0
        · cases hp
        · cases h0r : H0 r with
          | some o0 =>
            have heq := (h0Sub r o0 h0r).2.2; rw [ho] at heq; cases heq
            exact hnd0 r o h0r s (by rw [hpay]; exact hmem)
          | none =>
            have hw := hFrObj r o ho h0r
            rcases hr with r0 | rsc | ⟨o0, ho0⟩
            · exact absurd r0 hw.1
            · rw [hw.2.1] at rsc; cases rsc
            · rw [h0r] at ho0; cases ho0
        · cases hp
      exact hmd0 q e (liveExprIn_mono_on hleBack hcl (Or.inr (Or.inr ⟨oq, h0⟩)) he)
  have hmpzH : LkHeapMpzWf H := fun p o a s d ls c hp hpay => by
    cases h0 : H0 p with
    | some o0 =>
      have hoEq : o = o0 := Option.some.inj (hp.symm.trans (h0Sub p o0 h0).2.2)
      subst hoEq; exact hmpz0 p o a s d ls c h0 hpay
    | none => exact absurd hpay ((hFrObj p o hp h0).2.2.2.1 a s d ls c)
  have hmpzLeH : LkHeapMpzBoundLe H := fun p o a s d ls c hp hpay => by
    cases h0 : H0 p with
    | some o0 =>
      have hoEq : o = o0 := Option.some.inj (hp.symm.trans (h0Sub p o0 h0).2.2)
      subst hoEq; exact hmpzLe0 p o a s d ls c h0 hpay
    | none => exact absurd hpay ((hFrObj p o hp h0).2.2.2.1 a s d ls c)
  have hInDegFresh : ∀ (xs : List (BitVec 64)) (p : BitVec 64) (op : LkHeapObj),
      (∀ x ∈ xs, ∃ o, H x = some o) → H p = some op → H0 p = none →
      lkInDeg H xs p = lkFreshMapRefs H0 H xs p := by
    intro xs p op hdom hp hp0
    induction xs with
    | nil => rfl
    | cons a tl ih =>
      obtain ⟨oa, hoa⟩ := hdom a List.mem_cons_self
      simp only [lkInDeg, lkFreshMapRefs, List.map_cons, List.sum_cons, lkFreshObjRefs, hoa]
      cases ha0 : H0 a with
      | none =>
        simp only [Option.isNone_none, ↓reduceIte]
        rw [ih (fun x hx => hdom x (List.mem_cons_of_mem _ hx))]; rfl
      | some oa0 =>
        have hoaEq : oa = oa0 := Option.some.inj (hoa.symm.trans (h0Sub a oa0 ha0).2.2)
        subst hoaEq
        have hcnt0 : oa.pay.children.count p = 0 := List.count_eq_zero.mpr fun hmem => by
          rcases hnd0 a oa ha0 p hmem with h0 | hsc | ⟨_, hop0⟩
          · exact (hFrObj p op hp hp0).1 h0
          · rw [(hFrObj p op hp hp0).2.1] at hsc; exact Bool.noConfusion hsc
          · rw [hp0] at hop0; cases hop0
        simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte, hcnt0, Nat.zero_add]
        exact ih (fun x hx => hdom x (List.mem_cons_of_mem _ hx))
  have hInDegOld : ∀ (xs : List (BitVec 64)) (p : BitVec 64) (o0 : LkHeapObj),
      (∀ x ∈ xs, ∃ o, H x = some o) → H0 p = some o0 →
      lkInDeg H xs p = lkInDeg H0 (xs.filter fun q => (H0 q).isSome) p := by
    intro xs p o0 hdom hp0
    induction xs with
    | nil => rfl
    | cons a tl ih =>
      obtain ⟨oa, hoa⟩ := hdom a List.mem_cons_self
      simp only [lkInDeg, hoa, List.filter_cons]
      cases ha0 : H0 a with
      | none =>
        have hcnt0 : oa.pay.children.count p = 0 := List.count_eq_zero.mpr fun hmem => by
          rcases (hFrObj a oa hoa ha0).2.2.2.2.2 p hmem with h0 | hsc | ⟨hnone, _⟩
          · exact (hwf0 p o0 hp0).1 h0
          · rw [(hwf0 p o0 hp0).2] at hsc; exact Bool.noConfusion hsc
          · rw [hp0] at hnone; cases hnone
        simp [Option.isSome_none, hcnt0, ih (fun x hx => hdom x (List.mem_cons_of_mem _ hx))]
      | some oa0 =>
        have hoaEq : oa = oa0 := Option.some.inj (hoa.symm.trans (h0Sub a oa0 ha0).2.2)
        subst hoaEq
        simp only [Option.isSome_some, ↓reduceIte, lkInDeg, ha0,
          ih (fun x hx => hdom x (List.mem_cons_of_mem _ hx))]
  have hFiltPerm : (addrs.filter fun q => (H0 q).isSome).Perm addrs0 :=
    (List.perm_ext_iff_of_nodup (hndA.filter _) hacc0.1).mpr fun q => by
      simp only [List.mem_filter, Option.isSome_iff_exists, ← hdomA q, ← hacc0.2.1 q]
      exact ⟨fun ⟨_, h0⟩ => h0, fun ⟨o0, ho0⟩ => ⟨⟨o0, (h0Sub q o0 ho0).2.2⟩, ⟨o0, ho0⟩⟩⟩
  refine ⟨hwfH, hndH, hmdH, hmpzH, hmpzLeH, hcsH, ⟨addrs, hndA, hdomA, fun p o hp => by
    cases hp0 : H0 p with
    | some o0 =>
      have hoEq : o = o0 := Option.some.inj (hp.symm.trans (h0Sub p o0 hp0).2.2)
      subst hoEq
      have hrcCnt0 : roots.count p = 0 := List.count_eq_zero.mpr fun hmem => by
        rcases hRootsFr p hmem with h0 | hsc | ⟨hnone, _⟩
        · exact (hwf0 p o hp0).1 h0
        · rw [(hwf0 p o hp0).2] at hsc; exact Bool.noConfusion hsc
        · rw [hp0] at hnone; cases hnone
      have hindEq : lkInDeg H addrs p = lkInDeg H0 addrs0 p :=
        (hInDegOld addrs p o (fun x hx => (hdomA x).mpr hx) hp0).trans
          (lkInDeg_perm_le hFiltPerm p)
      dsimp only; rw [hindEq, hrcCnt0, Nat.add_zero]; exact hacc0.2.2 p o hp0
    | none =>
      have hR0z : R0 p = 0 := by
        by_cases hz : R0 p = 0
        · exact hz
        · exfalso
          rcases hR0live p (Nat.pos_of_ne_zero hz) with h0 | hsc | ⟨o0, ho0⟩
          · exact (hFrObj p o hp hp0).1 h0
          · rw [(hFrObj p o hp hp0).2.1] at hsc; exact Bool.noConfusion hsc
          · rw [hp0] at ho0; cases ho0
      have hindEq := hInDegFresh addrs p o (fun x hx => (hdomA x).mpr hx) hp hp0
      rcases hFrRc p o hp hp0 with hsk | ⟨_, _, heq⟩
      · exact Or.inl hsk
      · right; dsimp only; rw [hindEq, hR0z, Nat.zero_add]
        simp only [List.count_nil, Nat.add_zero, lkFreshMapRefs, List.map_nil, List.sum_nil]
          at heq
        unfold lkFreshMapRefs; omega⟩,
   fun p hsupp => by
    unfold rcSupp at hsupp; dsimp only at hsupp
    by_cases h1 : 0 < R0 p
    · exact hliveUp p (hR0live p h1)
    · have hmem : p ∈ roots := List.count_pos_iff.mp (by omega)
      rcases hRootsFr p hmem with rfl | hsc | ⟨_, oc, hoc⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl hsc)
      · exact Or.inr (Or.inr ⟨oc, hoc⟩)⟩

/-- Fresh `lk_mk_const_str2(rt, l1, w1, l2, w2, 1#64)` step over `LkAlgHeapInvLe`! -/
theorem lkAlgLe_mkConstStr2_nil_step {M : Nat} {rt l1 w1 l2 w2 : BitVec 64} {H : LkHeapMap}
    {R : BitVec 64 → Nat} {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hl1 : l1.toNat ≤ 8) (hl2 : l2.toNat ≤ 8)
    (hExtFr : LkExtFramed ext F) (hinv : LkAlgHeapInvLe M H R)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ p H' m',
      ((p = 0#64 ∧ H ⊆_heap H' ∧ LkAlgHeapInvLe M H' R ∧
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m') ∨
       (p ≠ 0#64 ∧ H ⊆_heap H' ∧ H p = none ∧
        LkAlgHeapInvLe M H' (rcAdd1 R p) ∧
        LiveExprIn H' p
          (.const (.str (.str .anonymous (lkAsciiPackedBytes l1.toNat w1))
            (lkAsciiPackedBytes l2.toNat w2)) []) ∧
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m')) → Q (p, ()) m') :
    lkMkConstStr2ExtSpec (rt, l1, w1, l2, w2, 1#64, ()) m Q X := by
  have hcs := hinv.2.2.2.2.2.1
  have hFr0 : LkFreshRcOk H H [1#64] :=
    lkFreshRcOk_add_scalar (s := 1#64) (Or.inr (by decide)) (lkFreshRcOk_init hm)
  refine lkFresh_mkConstStr2_step hl1 hl2 hExtFr hcs hFr0 (us := []) rfl (fun _ h => by cases h)
    hm fun p H' m' hres => ?_
  rcases hres with ⟨rfl, hFr', hm'⟩ | ⟨hp0, hle', hFr', hE', _, hm'⟩
  · have hLe' := lkAlgLe_freshRcOk_to_algLe hinv hFr'
    have hEqR : (fun q => R q + ([] : List (BitVec 64)).count q) = R := by funext q; simp
    rw [hEqR] at hLe'
    exact hQ 0#64 H' m' (Or.inl ⟨rfl, lkFreshRcOk_to_heapLe hFr', hLe', hm'⟩)
  · have hLe' := lkAlgLe_freshRcOk_to_algLe hinv hFr'
    have hEqR : (fun q => R q + [p].count q) = rcAdd1 R p := by
      funext q; unfold rcAdd1; by_cases hqp : q = p
      · subst hqp; simp
      · simp [hqp, Ne.symm hqp]
    rw [hEqR] at hLe'
    have hHpNone : H p = none := by
      obtain ⟨_, _, _, _, _, _, _, _, hRootsFr, _⟩ := hFr'
      rcases hRootsFr p (by simp) with h0 | hsc | ⟨hnone, _⟩
      · exact absurd h0 hp0
      · have hns := (UnivTcCicRuntimeWpBase.liveExprIn_heap_some hE').2.1
        rw [hns] at hsc; cases hsc
      · exact hnone
    exact hQ p H' m' (Or.inr ⟨hp0, hle', hHpNone, hLe', hE', hm'⟩)

/-- Compiled C0 WP for `lk_nat_lit_to_ctor.body` over `LkAlgHeapInvLe` (`≤ lkMaxMpzLimbs`, `0`
mocks, `0` C0 edits)! -/
theorem lk_nat_lit_to_ctor_le_wp (Γ : Env)
    (hToNat : Γ.Has "lk_expr_to_nat_val" lkExprToNatValLiveSpec)
    (hNil : Γ.Has "lk_list_nil" lkListNilSpec)
    (hMkC2 : Γ.Has "lk_mk_const_str2" lkMkConstStr2ExtSpec)
    (hSub : Γ.Has "lk_nat_sub" lkNatSubViewSpec)
    (hLitNat : Γ.Has "lk_lit_mk_nat" (lkLitMkExtSpec 0))
    (hMkLit : Γ.Has "lk_expr_mk_lit" lkExprMkLitExtSpec)
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec)
    (hMkApp : Γ.Has "lk_expr_mk_app" lkExprMkAppExtSpec) :
    ∀ xs m Q X, lkNatLitToCtorLeSpec xs m Q X →
      Func.wp Γ lk_nat_lit_to_ctor.body xs m Q X := by
  dsimp [lk_nat_lit_to_ctor]; rintro ⟨rt, pool, e, ⟨⟩⟩ m Q X
    ⟨M, H, R, eE, ext, F, hExtFr, hinv, he, hm, hQ⟩
  unfold Func.wp lk_nat_lit_to_ctor_body
  have hinvL : LkLiveHeapInv rt H m := lkTwoZoneExt_to_liveHeapInv hm hinv.2.2.2.2.2.1
  have heapLe_trans_on : ∀ {H0 H1 H2 : LkHeapMap} {R0 : BitVec 64 → Nat},
      LkHeapNoDanglingH H0 → (∀ p, rcSupp R0 p → LkLiveObjAtH H0 p) →
      H0 ⊆_heap H1 → LkHeapLeOn (HeapReach H1 (rcSupp R0)) H1 H2 →
      LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H2 := fun hnd0 hR0 h12 h23 =>
    h12.to_on.trans (h23.anti fun p hp =>
      heapReach_of_heapLeOn (liveFootprint_reach hnd0 hR0) h12.to_on
        (fun _ h => TwoZoneReach.root h) p hp)
  have heapNone_of_le : ∀ {H0 H1 : LkHeapMap} {p : BitVec 64},
      H0 ⊆_heap H1 → H1 p = none → H0 p = none := by
    intro H0 H1 p hle hnone
    cases h : H0 p with
    | none => rfl
    | some o => obtain ⟨_, ho', _⟩ := hle p o trivial h; rw [hnone] at ho'; cases ho'
  refine wp_call_spec_le hToNat ⟨rt, H, eE, hinvL, he, fun v hv => ?_⟩
  by_cases hv0 : v = 0#64
  · subst hv0; sym => fsteps; ftactic =>
      exact hQ 0#64 H m (LkHeapLeOn.refl _ H) (by rw [ite_eq_left rfl]; exact hinv) hm
        fun h => absurd rfl h
  · obtain ⟨n, hnat, _, hcase⟩ := hv hv0
    by_cases hv1 : v = 1#64
    · subst hv1
      have hn0 : n = 0 := liveNatIn_func hinv.1 hnat (Or.inl (Or.inl ⟨Nat.zero_le _, rfl⟩))
      subst hn0
      sym => fsteps_nogrp; ftactic =>
        refine wp_call_spec_le hNil ?_; dsimp only [vals, Arg.val, lkListNilSpec]
        refine wp_call_spec_le hMkC2 (lkAlgLe_mkConstStr2_nil_step (by decide) (by decide)
          hExtFr hinv hm fun p H1 m1 hres => ?_)
        rcases hres with ⟨rfl, hle1, hinv1, hm1⟩ | ⟨hp0, hle1, hnone1, hinv1, hE1, hm1⟩
        · exact hQ 0#64 H1 m1 (LkHeapLe.to_on hle1) (by rw [ite_eq_left rfl]; exact hinv1) hm1
            fun h => absurd rfl h
        · have hE1' : LiveExprIn H1 p (.const (lkStrName2 "Nat" "zero") []) := by
            change LiveExprIn H1 p (.const ((LkName.anonymous.str
              (lkAsciiPackedBytes 3 7627086#64)).str (lkAsciiPackedBytes 4 1869768058#64)) [])
              at hE1
            rw [lkAsciiPackedBytes_nat, lkAsciiPackedBytes_zero] at hE1
            exact hE1
          exact hQ p H1 m1 (LkHeapLe.to_on hle1) (by rw [ite_eq_right hp0]; exact hinv1) hm1
            fun _ => ⟨hle1, hnone1, 0, hcase, Or.inl ⟨rfl, hE1'⟩⟩
    · have hnPos : 0 < n := by
        cases n with
        | zero =>
          exfalso; rcases hnat with (⟨_, rfl⟩ | ⟨hgt, _⟩) | ⟨hgt, _⟩
          · exact hv1 rfl
          · omega
          · omega
        | succ _ => exact Nat.succ_pos _
      have hOne : LiveNatIn H 3#64 1 := Or.inl (Or.inl ⟨by unfold lkMaxSmallNat; decide, rfl⟩)
      sym => fsteps_nogrp; ftactic =>
        refine wp_call_spec_le hSub (lkAlg_natSub_twoZoneExt hinv.2.2.2.2.1 hnat hOne hm
          fun pred H1 m1 hStep1 _ hm1 => ?_)
        obtain ⟨hle1, hinv1, _⟩ := lkAlgHeapInvLe_of_freshMpzStep hinv hStep1
        by_cases hp0 : pred = 0#64
        · subst hp0; rw [ite_eq_left rfl] at hinv1
          sym => fsteps; ftactic =>
            exact hQ 0#64 H1 m1 (LkHeapLe.to_on hle1) (by rw [ite_eq_left rfl]; exact hinv1) hm1
              fun h => absurd rfl h
        · rw [ite_eq_right hp0] at hinv1
          have hPredNat : LiveNatIn H1 pred (n - 1) := (hStep1.2 hp0).1
          sym => fsteps_nogrp; ftactic =>
            refine wp_call_spec_le hLitNat (lkAlg_litMkNat_step_le hExtFr hinv1 hPredNat hm1
              fun plit H2 m2 hres2 => ?_)
            rcases hres2 with ⟨rfl, hle2, hinv2, _, hm2⟩ | ⟨hl0, hle2, _, hinv2, _, hLit2, hm2⟩
            · have hle02 := heapLe_trans_on hinv.2.1 hinv.2.2.2.2.2.2.2 hle1 hle2
              sym => fsteps; ftactic =>
                exact hQ 0#64 H2 m2 hle02 (by rw [ite_eq_left rfl]; exact hinv2) hm2
                  fun h => absurd rfl h
            · have hle02 := hle1.trans hle2
              sym => fsteps_nogrp; ftactic =>
                refine wp_call_spec_le hMkLit (lkAlg_exprMkLit_nat_step_le hExtFr hinv2 hLit2
                  hm2 fun pexpr H3 m3 hres3 => ?_)
                rcases hres3 with ⟨rfl, hle3, hinv3, _, hm3⟩ | ⟨he0, hle3, _, hinv3, _, hPE3, hm3⟩
                · have hle03 := heapLe_trans_on hinv.2.1 hinv.2.2.2.2.2.2.2 hle02 hle3
                  sym => fsteps; ftactic =>
                    exact hQ 0#64 H3 m3 hle03 (by rw [ite_eq_left rfl]; exact hinv3) hm3
                      fun h => absurd rfl h
                · have hle03 := hle02.trans hle3
                  sym => fsteps_nogrp; ftactic =>
                    refine wp_call_spec_le hNil ?_; dsimp only [vals, Arg.val, lkListNilSpec]
                    refine wp_call_spec_le hMkC2 (lkAlgLe_mkConstStr2_nil_step (by decide)
                      (by decide) hExtFr hinv3 hm3 fun succC H4 m4 hres4 => ?_)
                    rcases hres4 with ⟨rfl, hle4, hinv4, hm4⟩ |
                        ⟨hs0, hle4, _, hinv4, hSucc4, hm4⟩
                    · have hle04 := hle03.trans hle4
                      sym => fsteps_nogrp; ftactic =>
                        refine wp_call_spec_le hDec (lkAlg_dec_step_le hExtFr hinv4 hm4
                          fun _ H5 m5 hle5 hinv5 _ hm5 => ?_)
                        have hle05 := heapLe_trans_on hinv.2.1 hinv.2.2.2.2.2.2.2 hle04 hle5
                        sym => fsteps; ftactic =>
                          exact hQ 0#64 H5 m5 hle05 (by rw [ite_eq_left rfl]; exact hinv5) hm5
                            fun h => absurd rfl h
                    · have hSucc4' : LiveExprIn H4 succC (.const (lkStrName2 "Nat" "succ") []) := by
                        change LiveExprIn H4 succC (.const ((LkName.anonymous.str
                          (lkAsciiPackedBytes 3 7627086#64)).str
                          (lkAsciiPackedBytes 4 1667462515#64)) []) at hSucc4
                        rw [lkAsciiPackedBytes_nat, lkAsciiPackedBytes_succ] at hSucc4
                        exact hSucc4
                      have hle04 := hle03.trans hle4
                      have hPE4 : LiveExprIn H4 pexpr (.lit (.natVal (n - 1))) :=
                        liveExprIn_mono hle4 hPE3
                      have hinv4' : LkAlgHeapInvLe M H4 (rcAdd1 (rcAdd1 R succC) pexpr) := by
                        have hReq : rcAdd1 (rcAdd1 R pexpr) succC =
                            rcAdd1 (rcAdd1 R succC) pexpr := by
                          funext q; unfold rcAdd1; split <;> split <;> omega
                        rwa [← hReq]
                      sym => fsteps_nogrp; ftactic =>
                        refine wp_call_spec_le hMkApp (lkAlgLe_exprMkApp_step hExtFr hinv4' hSucc4'
                          hPE4 hm4 fun out H5 m5 hres5 => ?_)
                        rcases hres5 with ⟨rfl, hle5, hinv5, hm5⟩ |
                            ⟨ho0, hle5, hnone5, hinv5, hOut5, hm5⟩
                        · have hle05 := heapLe_trans_on hinv.2.1 hinv.2.2.2.2.2.2.2 hle04 hle5
                          exact hQ 0#64 H5 m5 hle05 (by rw [ite_eq_left rfl]; exact hinv5) hm5
                            fun h => absurd rfl h
                        · exact hQ out H5 m5 (LkHeapLe.to_on (hle04.trans hle5))
                            (by rw [ite_eq_right ho0]; exact hinv5) hm5
                            fun _ => ⟨hle04.trans hle5, heapNone_of_le hle04 hnone5, n, hcase,
                              Or.inr ⟨hnPos, hOut5⟩⟩

/-! ## 5. Strict-Subheap Comparators & `lk_level_mk_{max,imax}` over `LkAlgHeapInvLe` -/

/-- Strict-subheap `lk_name_eq` over `LkTwoZoneExtInv` with `LkHeapStrictSub H_sub H_real`. -/
theorem lkTwoZoneExt_name_eq_sub {rt pool a b : BitVec 64} {H_sub H_real : LkHeapMap}
    {roots : BitVec 64 → Prop} {na nb : LkName} {ext : AllocMap} {F : Mem 64 → Prop}
    {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hwfR : LkHeapWf H_real) (hSub : LkHeapStrictSub H_sub H_real roots)
    (hm : (LkTwoZoneExtInv rt H_real LkPersistMap.empty ext ⋆ F) m)
    (ha : LiveNameIn H_sub a na) (hb : LiveNameIn H_sub b nb)
    (hQ : Q (if na == nb then 1#32 else 0#32, ()) m) :
    lkNameEqSpec (pool, a, b, ()) m Q X := by
  obtain ⟨_, _, addrsH, mR, _, _, hdomH, _, hwfOH, hmMH, hmSub, hNC, _⟩ :=
    lkAlgLe_split_multiHeap_sub hwfR hSub.1 hSub.2.1 hm
  have hLift : ∀ p n, LiveNatIn H_sub p n → LiveNatIn H_sub p n := fun _ _ h => h
  have hF : (MultiHeapInv rt _ _ ⋆ Eq mR) m := hmMH
  exact ⟨LiveNatIn H_sub, na, nb, lkNatPairCompat_lift_m hF hNC,
    lkNameMemDet_of_nat_det (lkNatPairCompat_lift_m hF hNC).2,
    lkNameMemAt_lift_m hF (lkHeapObjsMem_to_nameMemAt hdomH hwfOH hmSub ha),
    lkNameMemAt_lift_m hF (lkHeapObjsMem_to_nameMemAt hdomH hwfOH hmSub hb), hQ⟩

/-- Strict-subheap `lk_level_eq` over `LkTwoZoneExtInv` with `LkHeapStrictSub H_sub H_real`. -/
theorem lkTwoZoneExt_level_eq_sub {rt pool a b : BitVec 64} {H_sub H_real : LkHeapMap}
    {roots : BitVec 64 → Prop} {la lb : LkLevel} {ext : AllocMap} {F : Mem 64 → Prop}
    {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hwfR : LkHeapWf H_real) (hSub : LkHeapStrictSub H_sub H_real roots)
    (hm : (LkTwoZoneExtInv rt H_real LkPersistMap.empty ext ⋆ F) m)
    (ha : LiveLevelIn H_sub a la) (hb : LiveLevelIn H_sub b lb)
    (hQ : ∀ res m', (LkTwoZoneExtInv rt H_real LkPersistMap.empty ext ⋆ F) m' →
      (res = (if la == lb then 1#32 else 0#32) ∨ res = 2#32) → Q (res, ()) m') :
    lkLevelEqSpec (rt, pool, a, b, ()) m Q X := by
  obtain ⟨regs, live, addrsH, mR, _, _, hdomH, _, hwfOH, hmMH, hmSub, hNC, hRep⟩ :=
    lkAlgLe_split_multiHeap_sub hwfR hSub.1 hSub.2.1 hm
  exact ⟨LiveNatIn H_sub, la, lb, regs, live, mR, hmMH, hNC, lkLevelMemDet_of_nat_det hNC.2,
    lkHeapObjsMem_to_levelMemAt hdomH hwfOH hmSub ha,
    lkHeapObjsMem_to_levelMemAt hdomH hwfOH hmSub hb,
    fun res regs' m' _ hm' hr => hQ res m' (hRep regs' m' hm') hr⟩

/-- Strict-subheap `lk_level_subsumes` over `LkTwoZoneExtInv` with `LkHeapStrictSub`. -/
theorem lkTwoZoneExt_level_subsumes_sub {rt pool a b : BitVec 64} {H_sub H_real : LkHeapMap}
    {roots : BitVec 64 → Prop} {la lb : LkLevel} {ext : AllocMap} {F : Mem 64 → Prop}
    {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hwfR : LkHeapWf H_real) (hSub : LkHeapStrictSub H_sub H_real roots)
    (hm : (LkTwoZoneExtInv rt H_real LkPersistMap.empty ext ⋆ F) m)
    (ha : LiveLevelIn H_sub a la) (hb : LiveLevelIn H_sub b lb)
    (hfa : la.getOffset < 2 ^ 64) (hfb : lb.getOffset < 2 ^ 64)
    (hQ : ∀ res m', (LkTwoZoneExtInv rt H_real LkPersistMap.empty ext ⋆ F) m' →
      (res = (if la.subsumes lb then 1#32 else 0#32) ∨ res = 2#32) → Q (res, ()) m') :
    lkLevelSubsumesSpec (rt, pool, a, b, ()) m Q X := by
  obtain ⟨regs, live, addrsH, mR, _, _, hdomH, _, hwfOH, hmMH, hmSub, hNC, hRep⟩ :=
    lkAlgLe_split_multiHeap_sub hwfR hSub.1 hSub.2.1 hm
  exact ⟨LiveNatIn H_sub, la, lb, regs, live, mR, hfa, hfb, hmMH, hNC,
    lkLevelMemDet_of_nat_det hNC.2,
    lkHeapObjsMem_to_levelMemAt hdomH hwfOH hmSub ha,
    lkHeapObjsMem_to_levelMemAt hdomH hwfOH hmSub hb,
    fun res regs' m' _ hm' hr => hQ res m' (hRep regs' m' hm') hr⟩

/-- Strict-subheap `lk_level_norm_lt` over `LkTwoZoneExtInv` with `LkHeapStrictSub`. -/
theorem lkTwoZoneExt_level_norm_lt_sub {rt pool a b : BitVec 64} {H_sub H_real : LkHeapMap}
    {roots : BitVec 64 → Prop} {la lb : LkLevel} {ext : AllocMap} {F : Mem 64 → Prop}
    {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hwfR : LkHeapWf H_real) (hSub : LkHeapStrictSub H_sub H_real roots)
    (hm : (LkTwoZoneExtInv rt H_real LkPersistMap.empty ext ⋆ F) m)
    (ha : LiveLevelIn H_sub a la) (hb : LiveLevelIn H_sub b lb)
    (hQ : ∀ res m', (LkTwoZoneExtInv rt H_real LkPersistMap.empty ext ⋆ F) m' →
      (res = (if lkLevelNormLtLex la lb then 1#32 else 0#32) ∨ res = 2#32) → Q (res, ()) m') :
    lkLevelNormLtSpec (rt, pool, a, b, ()) m Q X := by
  obtain ⟨regs, live, addrsH, mR, _, _, hdomH, _, hwfOH, hmMH, hmSub, hNC, hRep⟩ :=
    lkAlgLe_split_multiHeap_sub hwfR hSub.1 hSub.2.1 hm
  exact ⟨LiveNatIn H_sub, la, lb, regs, live, mR, hmMH, hNC, lkNameMemDet_of_nat_det hNC.2,
    lkLevelMemDet_of_nat_det hNC.2,
    lkHeapObjsMem_to_levelMemAt hdomH hwfOH hmSub ha,
    lkHeapObjsMem_to_levelMemAt hdomH hwfOH hmSub hb,
    fun res regs' m' _ hm' hr => hQ res m' (hRep regs' m' hm') hr⟩

/-- Zero-reproof `lk_expr_has_loose_bvar` lift on `SfTcMemSafeInvAtMemReachEx`. -/
theorem msReach_hasLooseBVar_spec {cfg rawBase extInv H R A F d k e eE idx m} {Q : Post [i32]}
    (hm : SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H R A F d k m)
    (he : LiveExprIn H e eE)
    (hQ : ∀ r m', SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H R A F d k m' → Q (r, ()) m') :
    lkExprHasLooseBVarHeapSpec (cfg.rt, e, idx, ()) m Q (fun _ _ _ _ => False) := by
  rcases hm with ⟨mF, mExt, mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm, nodes,
    hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC, hdisjBA,
    hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen,
    hch, hlp, hng, hngIdx, hmem⟩
  let H_e := lkHeapReachPart H (Eq e)
  have hSubEH : ∀ p o, H_e p = some o → H p = some o := fun p o hp => by
    classical unfold H_e lkHeapReachPart at hp; split at hp; exact hp; cases hp
  have hSubER : ∀ p o, H_e p = some o → H_real p = some o := fun p o hp =>
    hSub.1 p o (hSubEH p o hp)
  have hmpzE : LkHeapMpzBoundWf H_e := fun p o a0 s d ls c hp hpay =>
    hSub.2.1 p o a0 s d ls c (hSubEH p o hp) hpay
  obtain ⟨regs, live, addrsH, mR, Fsub, hndH, hdomH, hwfH, hwfOH, hmMH, hmSub, _, hRep⟩ :=
    lkAlgLe_split_multiHeap_sub hwf hSubER hmpzE hmem
  have heR : LiveExprIn H_real e eE := liveExprIn_mono (lkHeapStrictSub_le hSub) he
  have hwfH0 : LkHeapWf H := fun p o hp => hwf p o (hSub.1 p o hp)
  have hSubH_R : ∀ p o, H p = some o → o.pay.Wf o.hdr o.cap := by
    obtain ⟨_, _, _, _, _, _, _, _, hwfOR, _, _, _, _⟩ :=
      lkAlgLe_split_multiHeap_sub hwf hSub.1 hSub.2.1 hmem
    exact hwfOR
  have hndH_e : LkHeapNoDanglingH H_e := by
    classical
    intro q o hq c hc
    unfold H_e lkHeapReachPart at hq
    by_cases hrq : HeapReach H (Eq e) q
    · rw [ite_eq_left hrq] at hq
      have hshape := liveExprIn_reach_shape hwfH0 he (hmd e eE heR).2 q o hrq hq
      rcases hshape with ⟨objs, sc, hpay⟩ | ⟨_, _, _, _, hpay⟩ | ⟨_, _, _, _, _, hpay⟩
      · rw [hpay] at hc; dsimp only [LkObjPayload.children] at hc
        rcases hnd q o (hSub.1 q o hq) c (by rw [hpay]; exact hc) with rfl | hsc | ⟨oc, hoc⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl hsc)
        · have hwfq := hSubH_R q o hq; rw [hpay] at hwfq
          have hedgeR : TwoZoneEdge H_real LkPersistMap.empty q c :=
            Or.inl ⟨o.hdr.tag.toNat, objs, sc,
              ⟨(hwf q o (hSub.1 q o hq)).1, (hwf q o (hSub.1 q o hq)).2,
               Or.inl ⟨o, hSub.1 q o hq, rfl, hwfq.2.1, hpay⟩⟩, hc⟩
          have hocH : H c = some oc := hSub.2.2.1 q o hq c hedgeR oc hoc
          have hedgeH : TwoZoneEdge H LkPersistMap.empty q c :=
            Or.inl ⟨o.hdr.tag.toNat, objs, sc,
              ⟨(hwfH0 q o hq).1, (hwfH0 q o hq).2, Or.inl ⟨o, hq, rfl, hwfq.2.1, hpay⟩⟩, hc⟩
          have hrc' : HeapReach H (Eq e) c := TwoZoneReach.step hrq hedgeH
          exact Or.inr (Or.inr
            ⟨oc, by unfold H_e lkHeapReachPart; rw [ite_eq_left hrc']; exact hocH⟩)
      · rw [hpay] at hc; cases hc
      · rw [hpay] at hc; cases hc
    · rw [ite_eq_right hrq] at hq; cases hq
  have hleE : LkHeapLeOn (HeapReach H (Eq e)) H H_e := fun p o hp hHp => by
    classical exact ⟨o,
      by unfold H_e lkHeapReachPart; rw [ite_eq_left hp]; exact hHp, rfl, rfl, rfl, rfl⟩
  have heE : LiveExprIn H_e e eE :=
    liveExprIn_mono_on hleE (heapClosed_reach H _) (TwoZoneReach.root rfl) he
  have htcE : LkHeapTcWf cfg.M H_e :=
    ⟨hmpzE, hndH_e, fun p ex hex => hmd p ex (liveExprIn_mono
      (fun q o _ hq => ⟨o, hSubER q o hq, rfl, rfl, rfl, rfl⟩) hex)⟩
  refine ⟨cfg.M, H_e, addrsH, Fsub, eE, regs, live, mR, hndH, hdomH, hwfH, hwfOH, htcE,
    hmMH, hmSub, heE, fun res regs' m' _ hm' _ => ?_⟩
  exact hQ res m' ⟨mF, mExt, mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm, nodes,
    hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC, hdisjBA,
    hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen,
    hch, hlp, hng, hngIdx, hRep regs' m' hm'⟩

end

-- Direct `#assert_std3` on 100% of public declarations!
#assert_std3 lkHeapMpzBoundWfOnReach_of_newNonMpz
#assert_std3 lkHeapMpzBoundWfOnReach_of_sub_newClosed
#assert_std3 lkAlgLe_weaken_R
#assert_std3 lkAlgLe_add_scalar
#assert_std3 lkAlgLe_inc
#assert_std3 lkAlgLe_insert_fresh_steal
#assert_std3 lkAlgLe_split_multiHeap_sub
#assert_std3 msReach_exprEqv_ok
#assert_std3 lkNatLitToCtorLeSpec
#assert_std3 lkNatLitToCtorLeSpec_xfree
#assert_std3 lkNatLitToCtorLeSpec_mono
#assert_std3 lkAlgLe_exprMkApp_step
#assert_std3 lkAlgLe_freshRcOk_to_algLe
#assert_std3 lkAlgLe_mkConstStr2_nil_step
#assert_std3 lk_nat_lit_to_ctor_le_wp
#assert_std3 lkTwoZoneExt_name_eq_sub
#assert_std3 lkTwoZoneExt_level_eq_sub
#assert_std3 lkTwoZoneExt_level_subsumes_sub
#assert_std3 lkTwoZoneExt_level_norm_lt_sub
#assert_std3 msReach_hasLooseBVar_spec

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeCoreOps
