/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeCache
import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge2
import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel
import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel2
import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevelNormLt
import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprHelpers
import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgAbstract
import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgInstantiate
import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgInstantiate2
import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgInstantiate3
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 Pure AST Nat-Bound & Reachable-MPZ Bridge (`SingleFile/UnivMpzBoundLeNats`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`) pure AST nat-limb-bound
characterization eliminating `H_sub` threading across `Level`, `Expr`, `LocalCtx`, and `LParams`:

1. **`LkNameNatsBound`, `LkLevelNatsBound`, `LkLitNatsBound`, `LkExprNatsBound`:**
   Pure structural predicates asserting every `Nat` occurring in an AST has
   `limbLenNat n < lkMaxMpzLimbs`.
2. **Exact Heap ↔ AST Equivalence:**
   - Forward (`live*_to_natsBound`): extracted for free from `LkHeapMpzBoundWf H` (or
     `LkHeapStrictSub H_sub H`).
   - Backward (`live*_natsBound_mpzOnReach`): proves `LkHeapMpzBoundWfOnReach H (Eq p)` directly
     from `LkHeapWf H ∧ LkHeapMpzBoundLe H ∧ Live*In H p x ∧ Lk*NatsBound x`!
3. **Zero-`H_sub` Comparator Wrappers:**
   `lkTwoZoneExt_{name_eq,level_eq,level_subsumes,level_norm_lt}_le` fire on `LkTwoZoneExtInv`
   given only `LkHeapWf H ∧ LkHeapMpzBoundLe H` + pure `Lk*NatsBound`!
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeNats

open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec
open LeanQbe.T.LeanLCNF.Runtime.Ref (limbLenNat)
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge2 (limbLenNat_eq_of_nonzero_last)
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgName
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel2
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevelNormLt
open LeanQbe.T.Examples.LeanKernel.Env.Spec (lkMkAppSpine)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpBase (LkExprEmptyMData)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase (LiveLevelsIn)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase
  hiding LkHeapNoDanglingH LkLiveObjAtH LiveFootprint liveExprIn_heap_some
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInstBase (LkHeapMpzBoundWf)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpBase (LkHeapMpzBoundLe)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeCoreOps
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivMpzBoundLeNats leaked arch imports: {arch.toList}"

private theorem isTaggedScalar_lkBox_n (v : BitVec 64) : isTaggedScalar (lkBox v) = true := by
  unfold isTaggedScalar lkBox
  have h1 : (((v <<< 1) ||| 1#64) &&& 1#64) = 1#64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
    cases i with
    | zero => simp
    | succ k => simp
  rw [h1]; decide

private theorem isTaggedScalar_one_n : isTaggedScalar 1#64 = true := by decide

private theorem twoZoneReach_head_cases_n {H : LkHeapMap} {R : BitVec 64 → Prop} {q : BitVec 64}
    (hr : HeapReach H R q) :
    R q ∨ ∃ r c, R r ∧ TwoZoneEdge H LkPersistMap.empty r c ∧ HeapReach H (Eq c) q := by
  induction hr with
  | root h => exact Or.inl h
  | @step x y _ he ih =>
    rcases ih with hRx | ⟨r, c, hRr, hrc, hcx⟩
    · exact Or.inr ⟨x, y, hRx, he, TwoZoneReach.root rfl⟩
    · exact Or.inr ⟨r, c, hRr, hrc, TwoZoneReach.step hcx he⟩

private theorem twoZoneEdge_of_ctor_n {H : LkHeapMap} {p : BitVec 64} {tag : Nat}
    {objs : List (BitVec 64)} {sc : List UInt8}
    (hc : LkTwoZoneCtor H LkPersistMap.empty p tag objs sc) {c : BitVec 64}
    (he : TwoZoneEdge H LkPersistMap.empty p c) : c ∈ objs := by
  rcases hc with ⟨_, _, ⟨o, ho, _, _, hpay⟩ | ⟨_, hp, _⟩⟩
  · rcases he with ⟨_, objs', _, ⟨_, _, ⟨o', ho', _, _, hpay'⟩ | ⟨_, hp', _⟩⟩, hmem⟩ |
      ⟨_, ⟨_, _, ⟨o', _, ho', _, hpay'⟩ | ⟨_, _, _, hp', _⟩⟩, _⟩
    · rw [ho] at ho'; cases ho'; rw [hpay] at hpay'; cases hpay'; exact hmem
    · cases hp'
    · rw [ho] at ho'; cases ho'; rw [hpay] at hpay'; cases hpay'
    · cases hp'
  · cases hp

private theorem twoZoneEdge_empty_of_leaf_n {H : LkHeapMap} {p : BitVec 64} {o : LkHeapObj}
    (ho : H p = some o)
    (hleaf : (∃ sz ac ul d, o.pay = .string sz ac ul d) ∨
      (∃ a s d ls lc, o.pay = .mpz a s d ls lc))
    {c : BitVec 64} (he : TwoZoneEdge H LkPersistMap.empty p c) : False := by
  rcases he with ⟨_, _, _, ⟨_, _, ⟨o', ho', _, _, hpay'⟩ | ⟨_, hp', _⟩⟩, _⟩ |
    ⟨_, ⟨_, _, ⟨o', _, ho', _, hpay'⟩ | ⟨_, _, _, hp', _⟩⟩, _⟩
  · rw [ho] at ho'; cases ho'
    rcases hleaf with ⟨_, _, _, _, hp⟩ | ⟨_, _, _, _, _, hp⟩ <;> (rw [hp] at hpay'; cases hpay')
  · cases hp'
  · rw [ho] at ho'; cases ho'
    rcases hleaf with ⟨_, _, _, _, hp⟩ | ⟨_, _, _, _, _, hp⟩ <;> (rw [hp] at hpay'; cases hpay')
  · cases hp'

private theorem limbLenNat_lt_of_small_n {n : Nat} (h : n ≤ lkMaxSmallNat) :
    limbLenNat n < lkMaxMpzLimbs := by
  have hlt64 : n < 2 ^ 64 := by unfold lkMaxSmallNat at h; omega
  have h1 : limbLenNat n ≤ 1 := by
    unfold limbLenNat
    by_cases hn0 : n = 0
    · simp [hn0]
    · simp only [hn0, ↓reduceIte]
      have hlg : Nat.log2 n < 64 := (Nat.log2_lt hn0).mpr hlt64
      omega
  unfold lkMaxMpzLimbs; omega

private theorem limbLenNat_lt_of_lt64_n {n : Nat} (h : n < 2 ^ 64) :
    limbLenNat n < lkMaxMpzLimbs := by
  have h1 : limbLenNat n ≤ 1 := by
    unfold limbLenNat
    by_cases hn0 : n = 0
    · simp [hn0]
    · simp only [hn0, ↓reduceIte]
      have hlg : Nat.log2 n < 64 := (Nat.log2_lt hn0).mpr h
      omega
  unfold lkMaxMpzLimbs; omega

public section

/-! ## 1. Pure Structural Nat-Limb-Bound Predicates on `LkName`, `LkLevel`, `LkLit`, `LkExpr` -/

@[expose] def LkNameNatsBound : LkName → Prop
  | .anonymous => True
  | .str pre _ => LkNameNatsBound pre
  | .num pre n => LkNameNatsBound pre ∧ limbLenNat n < lkMaxMpzLimbs

@[expose] def LkLevelNatsBound : LkLevel → Prop
  | .zero => True
  | .succ u => LkLevelNatsBound u
  | .max u v => LkLevelNatsBound u ∧ LkLevelNatsBound v
  | .imax u v => LkLevelNatsBound u ∧ LkLevelNatsBound v
  | .param nm => LkNameNatsBound nm
  | .mvar nm => LkNameNatsBound nm

@[expose] def LkLitNatsBound : LkLiteral → Prop
  | .natVal n => limbLenNat n < lkMaxMpzLimbs
  | .strVal _ => True

@[expose] def LkExprNatsBound : LkExpr → Prop
  | .bvar n => limbLenNat n < lkMaxMpzLimbs
  | .fvar nm => LkNameNatsBound nm
  | .mvar nm => LkNameNatsBound nm
  | .sort u => LkLevelNatsBound u
  | .const nm us => LkNameNatsBound nm ∧ ∀ u ∈ us, LkLevelNatsBound u
  | .app fn arg => LkExprNatsBound fn ∧ LkExprNatsBound arg
  | .lam nm ty bd _ => LkNameNatsBound nm ∧ LkExprNatsBound ty ∧ LkExprNatsBound bd
  | .forallE nm ty bd _ => LkNameNatsBound nm ∧ LkExprNatsBound ty ∧ LkExprNatsBound bd
  | .letE nm ty val bd _ =>
      LkNameNatsBound nm ∧ LkExprNatsBound ty ∧ LkExprNatsBound val ∧ LkExprNatsBound bd
  | .lit l => LkLitNatsBound l
  | .mdata _ e => LkExprNatsBound e
  | .proj sn idx e => LkNameNatsBound sn ∧ limbLenNat idx < lkMaxMpzLimbs ∧ LkExprNatsBound e

/-! ## 2. Forward Extraction (`LkHeapMpzBoundWf` → `Lk*NatsBound`) -/

theorem liveNatIn_to_natsBound {H : LkHeapMap} (hmpzB : LkHeapMpzBoundWf H)
    {p : BitVec 64} {n : Nat} (hn : LiveNatIn H p n) : limbLenNat n < lkMaxMpzLimbs := by
  rcases hn with (⟨hsm, _⟩ | ⟨_, e, mpA, mpS, mpD, ls, lc, hHp, _, hpay, _, _, hpos, htop,
      hval⟩) | ⟨_, _, _, _, hp, _⟩
  · exact limbLenNat_lt_of_small_n hsm
  · have hlen := limbLenNat_eq_of_nonzero_last hpos htop
    rw [← hval, ← hlen]
    exact hmpzB p e mpA mpS mpD ls lc hHp hpay
  · cases hp

theorem liveNameIn_to_natsBound {H : LkHeapMap} (hmpzB : LkHeapMpzBoundWf H) :
    ∀ {p : BitVec 64} {nm : LkName}, LiveNameIn H p nm → LkNameNatsBound nm := by
  intro p nm hnm; induction nm generalizing p with
  | anonymous => exact trivial
  | str _ _ ih => rcases hnm with ⟨_, _, _, hpre, _⟩; exact ih hpre
  | num _ _ ih =>
      rcases hnm with ⟨_, _, _, hpre, hn⟩
      exact ⟨ih hpre, liveNatIn_to_natsBound hmpzB hn⟩

theorem liveLevelIn_to_natsBound {H : LkHeapMap} (hmpzB : LkHeapMpzBoundWf H) :
    ∀ {p : BitVec 64} {u : LkLevel}, LiveLevelIn H p u → LkLevelNatsBound u := by
  intro p u hu; induction u generalizing p with
  | zero => exact trivial
  | succ _ ih => rcases hu with ⟨_, _, hu'⟩; exact ih hu'
  | max _ _ ihu ihv => rcases hu with ⟨_, _, _, hu', hv'⟩; exact ⟨ihu hu', ihv hv'⟩
  | imax _ _ ihu ihv => rcases hu with ⟨_, _, _, hu', hv'⟩; exact ⟨ihu hu', ihv hv'⟩
  | param _ => rcases hu with ⟨_, _, hnm⟩; exact liveNameIn_to_natsBound hmpzB hnm
  | mvar _ => rcases hu with ⟨_, _, hnm⟩; exact liveNameIn_to_natsBound hmpzB hnm

theorem liveLevelsIn_to_natsBound {H : LkHeapMap} (hmpzB : LkHeapMpzBoundWf H) :
    ∀ {p : BitVec 64} {us : List LkLevel}, LiveLevelsIn H p us →
      ∀ u ∈ us, LkLevelNatsBound u := by
  intro p us hus; induction us generalizing p with
  | nil => intro _ h; cases h
  | cons _ _ ih =>
      rcases hus with ⟨_, _, _, hu, htl⟩
      intro u hm; rcases List.mem_cons.mp hm with rfl | hmem
      · exact liveLevelIn_to_natsBound hmpzB hu
      · exact ih htl u hmem

theorem liveLitIn_to_natsBound {H : LkHeapMap} (hmpzB : LkHeapMpzBoundWf H)
    {p : BitVec 64} {l : LkLiteral} (hl : LiveLitIn H p l) : LkLitNatsBound l := by
  cases l with
  | natVal _ => rcases hl with ⟨_, _, hn⟩; exact liveNatIn_to_natsBound hmpzB hn
  | strVal _ => trivial

theorem liveExprIn_to_natsBound {H : LkHeapMap} (hmpzB : LkHeapMpzBoundWf H) :
    ∀ {p : BitVec 64} {e : LkExpr}, LiveExprIn H p e → LkExprNatsBound e := by
  intro p e he; induction e generalizing p with
  | bvar _ => rcases he with ⟨_, _, hn⟩; exact liveNatIn_to_natsBound hmpzB hn.1
  | fvar _ | mvar _ => rcases he with ⟨_, _, hnm⟩; exact liveNameIn_to_natsBound hmpzB hnm
  | sort _ => rcases he with ⟨_, _, hu⟩; exact liveLevelIn_to_natsBound hmpzB hu.1
  | const _ _ =>
      rcases he with ⟨_, _, _, hnm, hus⟩
      exact ⟨liveNameIn_to_natsBound hmpzB hnm, liveLevelsIn_to_natsBound hmpzB hus.1⟩
  | app _ _ ihf iha => rcases he with ⟨_, _, _, hf, ha⟩; exact ⟨ihf hf, iha ha⟩
  | lam _ _ _ _ iht ihb | forallE _ _ _ _ iht ihb =>
      rcases he with ⟨_, _, _, _, hnm, ht, hb⟩
      exact ⟨liveNameIn_to_natsBound hmpzB hnm, iht ht, ihb hb⟩
  | letE _ _ _ _ _ iht ihv ihb =>
      rcases he with ⟨_, _, _, _, _, hnm, ht, hv, hb⟩
      exact ⟨liveNameIn_to_natsBound hmpzB hnm, iht ht, ihv hv, ihb hb⟩
  | lit _ => rcases he with ⟨_, _, hl⟩; exact liveLitIn_to_natsBound hmpzB hl
  | mdata _ _ ihe => rcases he with ⟨_, _, _, _, he'⟩; exact ihe he'
  | proj _ _ _ ihe =>
      rcases he with ⟨_, _, _, _, hsn, hi, he'⟩
      exact ⟨liveNameIn_to_natsBound hmpzB hsn, liveNatIn_to_natsBound hmpzB hi, ihe he'⟩

/-! ## 3. Backward Reachable-MPZ Bound (`Lk*NatsBound` → `LkHeapMpzBoundWfOnReach`) -/

theorem liveNatIn_natsBound_mpzOnReach {H : LkHeapMap} (hwf : LkHeapWf H)
    (hle : LkHeapMpzBoundLe H) {p : BitVec 64} {n : Nat}
    (hn : LiveNatIn H p n) (hb : limbLenNat n < lkMaxMpzLimbs) :
    LkHeapMpzBoundWfOnReach H (Eq p) := by
  refine ⟨hle, fun q o mpA mpS mpD ls lc hr hq hpay => ?_⟩
  rcases hn with (⟨_, rfl⟩ | ⟨_, op, ma, ms, md, ols, olc, hop, _, hpayO, _, _, hpos, htop,
      hval⟩) | ⟨_, _, _, _, hp, _⟩
  · rcases twoZoneReach_head_cases_n hr with rfl | ⟨_, _, rfl, he, _⟩
    · have h := (hwf _ o hq).2; rw [isTaggedScalar_lkBox_n] at h; cases h
    · rcases he with ⟨_, _, _, ⟨_, hns, _⟩, _⟩ | ⟨_, ⟨_, hns, _⟩, _⟩ <;>
        (rw [isTaggedScalar_lkBox_n] at hns; cases hns)
  · rcases twoZoneReach_head_cases_n hr with rfl | ⟨_, _, rfl, he, _⟩
    · rw [hop] at hq; cases hq; rw [hpayO] at hpay; cases hpay
      have hlen := limbLenNat_eq_of_nonzero_last hpos htop
      rw [← hval] at hb; rw [← hlen] at hb; exact hb
    · exact False.elim (twoZoneEdge_empty_of_leaf_n hop (Or.inr ⟨_, _, _, _, _, hpayO⟩) he)
  · cases hp

private theorem liveStringIn_noMpz_reach {H : LkHeapMap} {p : BitVec 64} {s : List UInt8}
    (hs : LkStringRealizes H LkPersistMap.empty p s) :
    ∀ q o mpA mpS mpD ls lc, HeapReach H (Eq p) q → H q = some o →
      o.pay = .mpz mpA mpS mpD ls lc → ls.length < lkMaxMpzLimbs := by
  intro q o mpA mpS mpD ls lc hr hq hpay
  rcases hs with ⟨_, _, _, ⟨op, _, _, _, hop, _, hpayO, _⟩ | ⟨_, _, _, _, hpe, _⟩⟩
  · rcases twoZoneReach_head_cases_n hr with rfl | ⟨_, _, rfl, he, _⟩
    · rw [hop] at hq; cases hq; rw [hpayO] at hpay; cases hpay
    · exact False.elim (twoZoneEdge_empty_of_leaf_n hop (Or.inl ⟨_, _, _, _, hpayO⟩) he)
  · cases hpe

private theorem ctor_head_noMpz_n {H : LkHeapMap} {p : BitVec 64} {tag : Nat}
    {objs : List (BitVec 64)} {sc : List UInt8}
    (hc : LkTwoZoneCtor H LkPersistMap.empty p tag objs sc)
    {o : LkHeapObj} {mpA mpS : BitVec 32} {mpD : BitVec 64} {ls : List (BitVec 64)} {lc : Nat}
    (hp : H p = some o) (hpay : o.pay = .mpz mpA mpS mpD ls lc) : False := by
  rcases hc with ⟨_, _, ⟨op, hop, _, _, hpayO⟩ | ⟨_, hpe, _⟩⟩
  · rw [hop] at hp; cases hp; rw [hpayO] at hpay; cases hpay
  · cases hpe

theorem liveNameIn_natsBound_mpzOnReach {H : LkHeapMap} (hwf : LkHeapWf H)
    (hle : LkHeapMpzBoundLe H) :
    ∀ {p : BitVec 64} {nm : LkName}, LiveNameIn H p nm → LkNameNatsBound nm →
      LkHeapMpzBoundWfOnReach H (Eq p) := by
  intro p nm hnm hb
  refine ⟨hle, ?_⟩
  induction nm generalizing p with
  | anonymous =>
    intro q o _ _ _ _ _ hr hq _
    have hp1 : p = 1#64 := hnm; subst hp1
    rcases twoZoneReach_head_cases_n hr with rfl | ⟨_, _, rfl, he, _⟩
    · have h := (hwf 1#64 o hq).2; rw [isTaggedScalar_one_n] at h; cases h
    · rcases he with ⟨_, _, _, ⟨_, hns, _⟩, _⟩ | ⟨_, ⟨_, hns, _⟩, _⟩ <;>
        (rw [isTaggedScalar_one_n] at hns; cases hns)
  | str pre s ih =>
    rcases hnm with ⟨pp, sp, hc, hpre, hs⟩
    intro q o mpA mpS mpD ls lc hr hq hpay
    rcases twoZoneReach_head_cases_n hr with rfl | ⟨_, c, rfl, he, hrc⟩
    · exact False.elim (ctor_head_noMpz_n hc hq hpay)
    · have hm := twoZoneEdge_of_ctor_n hc he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl
      · exact ih hpre hb q o mpA mpS mpD ls lc hrc hq hpay
      · exact liveStringIn_noMpz_reach hs q o mpA mpS mpD ls lc hrc hq hpay
  | num pre n ih =>
    rcases hnm with ⟨pp, np, hc, hpre, hn⟩
    intro q o mpA mpS mpD ls lc hr hq hpay
    rcases twoZoneReach_head_cases_n hr with rfl | ⟨_, c, rfl, he, hrc⟩
    · exact False.elim (ctor_head_noMpz_n hc hq hpay)
    · have hm := twoZoneEdge_of_ctor_n hc he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl
      · exact ih hpre hb.1 q o mpA mpS mpD ls lc hrc hq hpay
      · exact (liveNatIn_natsBound_mpzOnReach hwf hle hn hb.2).2 q o mpA mpS mpD ls lc hrc hq hpay

theorem liveLevelIn_natsBound_mpzOnReach {H : LkHeapMap} (hwf : LkHeapWf H)
    (hle : LkHeapMpzBoundLe H) :
    ∀ {p : BitVec 64} {u : LkLevel}, LiveLevelIn H p u → LkLevelNatsBound u →
      LkHeapMpzBoundWfOnReach H (Eq p) := by
  intro p u hu hb
  refine ⟨hle, ?_⟩
  induction u generalizing p with
  | zero =>
    intro q o _ _ _ _ _ hr hq _
    have hp1 : p = 1#64 := hu; subst hp1
    rcases twoZoneReach_head_cases_n hr with rfl | ⟨_, _, rfl, he, _⟩
    · have h := (hwf 1#64 o hq).2; rw [isTaggedScalar_one_n] at h; cases h
    · rcases he with ⟨_, _, _, ⟨_, hns, _⟩, _⟩ | ⟨_, ⟨_, hns, _⟩, _⟩ <;>
        (rw [isTaggedScalar_one_n] at hns; cases hns)
  | succ u ih =>
    rcases hu with ⟨up, hc, hu'⟩
    intro q o mpA mpS mpD ls lc hr hq hpay
    rcases twoZoneReach_head_cases_n hr with rfl | ⟨_, c, rfl, he, hrc⟩
    · exact False.elim (ctor_head_noMpz_n hc hq hpay)
    · have hm := twoZoneEdge_of_ctor_n hc he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      subst hm; exact ih hu' hb q o mpA mpS mpD ls lc hrc hq hpay
  | max u v ihu ihv =>
    rcases hu with ⟨up, vp, hc, hu', hv'⟩
    intro q o mpA mpS mpD ls lc hr hq hpay
    rcases twoZoneReach_head_cases_n hr with rfl | ⟨_, c, rfl, he, hrc⟩
    · exact False.elim (ctor_head_noMpz_n hc hq hpay)
    · have hm := twoZoneEdge_of_ctor_n hc he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl
      · exact ihu hu' hb.1 q o mpA mpS mpD ls lc hrc hq hpay
      · exact ihv hv' hb.2 q o mpA mpS mpD ls lc hrc hq hpay
  | imax u v ihu ihv =>
    rcases hu with ⟨up, vp, hc, hu', hv'⟩
    intro q o mpA mpS mpD ls lc hr hq hpay
    rcases twoZoneReach_head_cases_n hr with rfl | ⟨_, c, rfl, he, hrc⟩
    · exact False.elim (ctor_head_noMpz_n hc hq hpay)
    · have hm := twoZoneEdge_of_ctor_n hc he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl
      · exact ihu hu' hb.1 q o mpA mpS mpD ls lc hrc hq hpay
      · exact ihv hv' hb.2 q o mpA mpS mpD ls lc hrc hq hpay
  | param nm =>
    rcases hu with ⟨np, hc, hnm⟩
    intro q o mpA mpS mpD ls lc hr hq hpay
    rcases twoZoneReach_head_cases_n hr with rfl | ⟨_, c, rfl, he, hrc⟩
    · exact False.elim (ctor_head_noMpz_n hc hq hpay)
    · have hm := twoZoneEdge_of_ctor_n hc he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      subst hm
      exact (liveNameIn_natsBound_mpzOnReach hwf hle hnm hb).2 q o mpA mpS mpD ls lc hrc hq hpay
  | mvar nm =>
    rcases hu with ⟨np, hc, hnm⟩
    intro q o mpA mpS mpD ls lc hr hq hpay
    rcases twoZoneReach_head_cases_n hr with rfl | ⟨_, c, rfl, he, hrc⟩
    · exact False.elim (ctor_head_noMpz_n hc hq hpay)
    · have hm := twoZoneEdge_of_ctor_n hc he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      subst hm
      exact (liveNameIn_natsBound_mpzOnReach hwf hle hnm hb).2 q o mpA mpS mpD ls lc hrc hq hpay

theorem liveLevelsIn_natsBound_mpzOnReach {H : LkHeapMap} (hwf : LkHeapWf H)
    (hle : LkHeapMpzBoundLe H) :
    ∀ {p : BitVec 64} {us : List LkLevel}, LiveLevelsIn H p us →
      (∀ u ∈ us, LkLevelNatsBound u) → LkHeapMpzBoundWfOnReach H (Eq p) := by
  intro p us hus hb
  refine ⟨hle, ?_⟩
  induction us generalizing p with
  | nil =>
    intro q o _ _ _ _ _ hr hq _
    have hp1 : p = 1#64 := hus; subst hp1
    rcases twoZoneReach_head_cases_n hr with rfl | ⟨_, _, rfl, he, _⟩
    · have h := (hwf 1#64 o hq).2; rw [isTaggedScalar_one_n] at h; cases h
    · rcases he with ⟨_, _, _, ⟨_, hns, _⟩, _⟩ | ⟨_, ⟨_, hns, _⟩, _⟩ <;>
        (rw [isTaggedScalar_one_n] at hns; cases hns)
  | cons u tl ih =>
    rcases hus with ⟨up, tp, hc, hu, htl⟩
    intro q o mpA mpS mpD ls lc hr hq hpay
    rcases twoZoneReach_head_cases_n hr with rfl | ⟨_, c, rfl, he, hrc⟩
    · exact False.elim (ctor_head_noMpz_n hc hq hpay)
    · have hm := twoZoneEdge_of_ctor_n hc he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl
      · exact (liveLevelIn_natsBound_mpzOnReach hwf hle hu
          (hb u List.mem_cons_self)).2 q o mpA mpS mpD ls lc hrc hq hpay
      · exact ih htl (fun v hv => hb v (List.mem_cons_of_mem _ hv))
          q o mpA mpS mpD ls lc hrc hq hpay

theorem liveLitIn_natsBound_mpzOnReach {H : LkHeapMap} (hwf : LkHeapWf H)
    (hle : LkHeapMpzBoundLe H) {p : BitVec 64} {l : LkLiteral}
    (hl : LiveLitIn H p l) (hb : LkLitNatsBound l) :
    LkHeapMpzBoundWfOnReach H (Eq p) := by
  refine ⟨hle, fun q o mpA mpS mpD ls lc hr hq hpay => ?_⟩
  cases l with
  | natVal n =>
    rcases hl with ⟨np, hc, hn⟩
    rcases twoZoneReach_head_cases_n hr with rfl | ⟨_, c, rfl, he, hrc⟩
    · exact False.elim (ctor_head_noMpz_n hc hq hpay)
    · have hm := twoZoneEdge_of_ctor_n hc he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; subst hm
      exact (liveNatIn_natsBound_mpzOnReach hwf hle hn hb).2 q o mpA mpS mpD ls lc hrc hq hpay
  | strVal s =>
    rcases hl with ⟨sp, hc, hs⟩
    rcases twoZoneReach_head_cases_n hr with rfl | ⟨_, c, rfl, he, hrc⟩
    · exact False.elim (ctor_head_noMpz_n hc hq hpay)
    · have hm := twoZoneEdge_of_ctor_n hc he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; subst hm
      exact liveStringIn_noMpz_reach hs q o mpA mpS mpD ls lc hrc hq hpay

theorem liveExprIn_natsBound_mpzOnReach {H : LkHeapMap} (hwf : LkHeapWf H)
    (hle : LkHeapMpzBoundLe H) :
    ∀ {p : BitVec 64} {e : LkExpr}, LiveExprIn H p e → LkExprEmptyMData e → LkExprNatsBound e →
      LkHeapMpzBoundWfOnReach H (Eq p) := by
  intro p e he hmd hb
  refine ⟨hle, ?_⟩
  induction e generalizing p with
  | bvar n =>
    rcases he with ⟨np, hc, hn⟩
    intro q o mpA mpS mpD ls lc hr hq hpay
    rcases twoZoneReach_head_cases_n hr with rfl | ⟨_, c, rfl, he', hrc⟩
    · exact False.elim (ctor_head_noMpz_n hc hq hpay)
    · have hm := twoZoneEdge_of_ctor_n hc he'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; subst hm
      exact (liveNatIn_natsBound_mpzOnReach hwf hle hn.1 hb).2 q o mpA mpS mpD ls lc hrc hq hpay
  | fvar nm | mvar nm =>
    rcases he with ⟨np, hc, hnm⟩
    intro q o mpA mpS mpD ls lc hr hq hpay
    rcases twoZoneReach_head_cases_n hr with rfl | ⟨_, c, rfl, he', hrc⟩
    · exact False.elim (ctor_head_noMpz_n hc hq hpay)
    · have hm := twoZoneEdge_of_ctor_n hc he'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; subst hm
      exact (liveNameIn_natsBound_mpzOnReach hwf hle hnm hb).2 q o mpA mpS mpD ls lc hrc hq hpay
  | sort u =>
    rcases he with ⟨up, hc, hu⟩
    intro q o mpA mpS mpD ls lc hr hq hpay
    rcases twoZoneReach_head_cases_n hr with rfl | ⟨_, c, rfl, he', hrc⟩
    · exact False.elim (ctor_head_noMpz_n hc hq hpay)
    · have hm := twoZoneEdge_of_ctor_n hc he'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; subst hm
      exact (liveLevelIn_natsBound_mpzOnReach hwf hle hu.1 hb).2 q o mpA mpS mpD ls lc hrc hq hpay
  | const nm us =>
    rcases he with ⟨np, usp, hc, hnm, hus⟩
    intro q o mpA mpS mpD ls lc hr hq hpay
    rcases twoZoneReach_head_cases_n hr with rfl | ⟨_, c, rfl, he', hrc⟩
    · exact False.elim (ctor_head_noMpz_n hc hq hpay)
    · have hm := twoZoneEdge_of_ctor_n hc he'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl
      · exact (liveNameIn_natsBound_mpzOnReach hwf hle hnm hb.1).2 q o mpA mpS mpD ls lc hrc hq hpay
      · exact (liveLevelsIn_natsBound_mpzOnReach hwf hle hus.1 hb.2).2
          q o mpA mpS mpD ls lc hrc hq hpay
  | app fn arg ihf iha =>
    rcases he with ⟨fp, ap, hc, hf, ha⟩
    intro q o mpA mpS mpD ls lc hr hq hpay
    rcases twoZoneReach_head_cases_n hr with rfl | ⟨_, c, rfl, he', hrc⟩
    · exact False.elim (ctor_head_noMpz_n hc hq hpay)
    · have hm := twoZoneEdge_of_ctor_n hc he'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl
      · exact ihf hf hmd.1 hb.1 q o mpA mpS mpD ls lc hrc hq hpay
      · exact iha ha hmd.2 hb.2 q o mpA mpS mpD ls lc hrc hq hpay
  | lam nm ty bd bi iht ihb | forallE nm ty bd bi iht ihb =>
    rcases he with ⟨np, tp, bp, hc, hnm, ht, hbd⟩
    intro q o mpA mpS mpD ls lc hr hq hpay
    rcases twoZoneReach_head_cases_n hr with rfl | ⟨_, c, rfl, he', hrc⟩
    · exact False.elim (ctor_head_noMpz_n hc hq hpay)
    · have hm := twoZoneEdge_of_ctor_n hc he'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl
      · exact (liveNameIn_natsBound_mpzOnReach hwf hle hnm hb.1).2 q o mpA mpS mpD ls lc hrc hq hpay
      · exact iht ht hmd.1 hb.2.1 q o mpA mpS mpD ls lc hrc hq hpay
      · exact ihb hbd hmd.2 hb.2.2 q o mpA mpS mpD ls lc hrc hq hpay
  | letE nm ty val bd nd iht ihv ihb =>
    rcases he with ⟨np, tp, vp, bp, hc, hnm, ht, hv, hbd⟩
    intro q o mpA mpS mpD ls lc hr hq hpay
    rcases twoZoneReach_head_cases_n hr with rfl | ⟨_, c, rfl, he', hrc⟩
    · exact False.elim (ctor_head_noMpz_n hc hq hpay)
    · have hm := twoZoneEdge_of_ctor_n hc he'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl
      · exact (liveNameIn_natsBound_mpzOnReach hwf hle hnm hb.1).2 q o mpA mpS mpD ls lc hrc hq hpay
      · exact iht ht hmd.1 hb.2.1 q o mpA mpS mpD ls lc hrc hq hpay
      · exact ihv hv hmd.2.1 hb.2.2.1 q o mpA mpS mpD ls lc hrc hq hpay
      · exact ihb hbd hmd.2.2 hb.2.2.2 q o mpA mpS mpD ls lc hrc hq hpay
  | lit l =>
    rcases he with ⟨lp, hc, hl⟩
    intro q o mpA mpS mpD ls lc hr hq hpay
    rcases twoZoneReach_head_cases_n hr with rfl | ⟨_, c, rfl, he', hrc⟩
    · exact False.elim (ctor_head_noMpz_n hc hq hpay)
    · have hm := twoZoneEdge_of_ctor_n hc he'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; subst hm
      exact (liveLitIn_natsBound_mpzOnReach hwf hle hl hb).2 q o mpA mpS mpD ls lc hrc hq hpay
  | mdata md e ihe =>
    rcases he with ⟨mdp, ep, hc, hmdR, he'⟩
    obtain ⟨hmdNil, hmdE⟩ := hmd; subst hmdNil
    have hmd1 : mdp = 1#64 := hmdR; subst hmd1
    intro q o mpA mpS mpD ls lc hr hq hpay
    rcases twoZoneReach_head_cases_n hr with rfl | ⟨_, c, rfl, he'', hrc⟩
    · exact False.elim (ctor_head_noMpz_n hc hq hpay)
    · have hm := twoZoneEdge_of_ctor_n hc he''
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl
      · rcases twoZoneReach_head_cases_n hrc with rfl | ⟨_, _, rfl, he1, _⟩
        · have h := (hwf 1#64 o hq).2; rw [isTaggedScalar_one_n] at h; cases h
        · rcases he1 with ⟨_, _, _, ⟨_, hns, _⟩, _⟩ | ⟨_, ⟨_, hns, _⟩, _⟩ <;>
            (rw [isTaggedScalar_one_n] at hns; cases hns)
      · exact ihe he' hmdE hb q o mpA mpS mpD ls lc hrc hq hpay
  | proj sn idx e ihe =>
    rcases he with ⟨sp, ip, ep, hc, hsn, hi, he'⟩
    intro q o mpA mpS mpD ls lc hr hq hpay
    rcases twoZoneReach_head_cases_n hr with rfl | ⟨_, c, rfl, he'', hrc⟩
    · exact False.elim (ctor_head_noMpz_n hc hq hpay)
    · have hm := twoZoneEdge_of_ctor_n hc he''
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl
      · exact (liveNameIn_natsBound_mpzOnReach hwf hle hsn hb.1).2 q o mpA mpS mpD ls lc hrc hq hpay
      · exact (liveNatIn_natsBound_mpzOnReach hwf hle hi hb.2.1).2 q o mpA mpS mpD ls lc hrc hq hpay
      · exact ihe he' hmd hb.2.2 q o mpA mpS mpD ls lc hrc hq hpay

/-! ## 4. Zero-`H_sub` Inclusive-MPZ Comparator Wrappers & `rcAdd1` Union -/

theorem lkHeapMpzBoundWfOnReach_or {H : LkHeapMap} {R1 R2 : BitVec 64 → Prop}
    (h1 : LkHeapMpzBoundWfOnReach H R1) (h2 : LkHeapMpzBoundWfOnReach H R2) :
    LkHeapMpzBoundWfOnReach H (fun q => R1 q ∨ R2 q) := by
  have hor : ∀ {p}, HeapReach H (fun q => R1 q ∨ R2 q) p →
      HeapReach H R1 p ∨ HeapReach H R2 p := by
    intro p hr
    induction hr with
    | root h => exact h.elim (Or.inl ∘ TwoZoneReach.root) (Or.inr ∘ TwoZoneReach.root)
    | step _ he ih =>
        exact ih.elim (fun h => Or.inl (TwoZoneReach.step h he))
          (fun h => Or.inr (TwoZoneReach.step h he))
  refine ⟨h1.1, fun p o mpA mpS mpD ls lc hr hp hpay => ?_⟩
  exact (hor hr).elim (fun h => h1.2 p o mpA mpS mpD ls lc h hp hpay)
    (fun h => h2.2 p o mpA mpS mpD ls lc h hp hpay)

theorem lkHeapMpzBoundWfOnReach_rcAdd1 {H : LkHeapMap} {R : BitVec 64 → Nat} {r : BitVec 64}
    (hR : LkHeapMpzBoundWfOnReach H (rcSupp R)) (hr : LkHeapMpzBoundWfOnReach H (Eq r)) :
    LkHeapMpzBoundWfOnReach H (rcSupp (rcAdd1 R r)) := by
  have hu := lkHeapMpzBoundWfOnReach_or hR hr
  refine ⟨hR.1, fun p o a s d ls c hrc hp hpay =>
    hu.2 p o a s d ls c (heapReach_mono_root (fun q hq => ?_) p hrc) hp hpay⟩
  unfold rcSupp rcAdd1 at hq; unfold rcSupp
  by_cases hqr : q = r
  · exact Or.inr hqr.symm
  · rw [ite_eq_right hqr, Nat.add_zero] at hq; exact Or.inl hq

/-- Zero-`H_sub` `lk_name_eq` on `LkTwoZoneExtInv` + `LkHeapMpzBoundLe` + `LkNameNatsBound`! -/
theorem lkTwoZoneExt_name_eq_le {rt pool a b : BitVec 64} {H : LkHeapMap}
    {na nb : LkName} {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hwf : LkHeapWf H) (hle : LkHeapMpzBoundLe H)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (ha : LiveNameIn H a na) (hb : LiveNameIn H b nb)
    (hba : LkNameNatsBound na) (hbb : LkNameNatsBound nb)
    (hQ : Q (if na == nb then 1#32 else 0#32, ()) m) :
    lkNameEqSpec (pool, a, b, ()) m Q X := by
  let roots : BitVec 64 → Prop := fun q => a = q ∨ b = q
  have hBnd : LkHeapMpzBoundWfOnReach H roots :=
    lkHeapMpzBoundWfOnReach_or (liveNameIn_natsBound_mpzOnReach hwf hle ha hba)
      (liveNameIn_natsBound_mpzOnReach hwf hle hb hbb)
  have hSub := lkHeapReachPart_strictSub hBnd
  have hlePart : LkHeapLeOn (HeapReach H roots) H (lkHeapReachPart H roots) :=
    fun p o hr hp => by
      classical exact ⟨o, by unfold lkHeapReachPart; rw [ite_eq_left hr]; exact hp,
      rfl, rfl, rfl, rfl⟩
  exact lkTwoZoneExt_name_eq_sub hwf hSub hm
    (liveNameIn_mono_on hlePart (heapClosed_reach H _) (TwoZoneReach.root (Or.inl rfl)) ha)
    (liveNameIn_mono_on hlePart (heapClosed_reach H _) (TwoZoneReach.root (Or.inr rfl)) hb) hQ

/-- Zero-`H_sub` `lk_level_eq` on `LkTwoZoneExtInv` + `LkHeapMpzBoundLe` + `LkLevelNatsBound`! -/
theorem lkTwoZoneExt_level_eq_le {rt pool a b : BitVec 64} {H : LkHeapMap}
    {la lb : LkLevel} {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hwf : LkHeapWf H) (hle : LkHeapMpzBoundLe H)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (ha : LiveLevelIn H a la) (hb : LiveLevelIn H b lb)
    (hba : LkLevelNatsBound la) (hbb : LkLevelNatsBound lb)
    (hQ : ∀ res m', (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m' →
      (res = (if la == lb then 1#32 else 0#32) ∨ res = 2#32) → Q (res, ()) m') :
    lkLevelEqSpec (rt, pool, a, b, ()) m Q X := by
  let roots : BitVec 64 → Prop := fun q => a = q ∨ b = q
  have hBnd : LkHeapMpzBoundWfOnReach H roots :=
    lkHeapMpzBoundWfOnReach_or (liveLevelIn_natsBound_mpzOnReach hwf hle ha hba)
      (liveLevelIn_natsBound_mpzOnReach hwf hle hb hbb)
  have hSub := lkHeapReachPart_strictSub hBnd
  have hlePart : LkHeapLeOn (HeapReach H roots) H (lkHeapReachPart H roots) :=
    fun p o hr hp => by
      classical exact ⟨o, by unfold lkHeapReachPart; rw [ite_eq_left hr]; exact hp,
      rfl, rfl, rfl, rfl⟩
  exact lkTwoZoneExt_level_eq_sub hwf hSub hm
    (liveLevelIn_mono_on hlePart (heapClosed_reach H _) (TwoZoneReach.root (Or.inl rfl)) ha)
    (liveLevelIn_mono_on hlePart (heapClosed_reach H _) (TwoZoneReach.root (Or.inr rfl)) hb) hQ

/-- Zero-`H_sub` `lk_level_subsumes` directly on `LkTwoZoneExtInv` + `LkHeapMpzBoundLe`! -/
theorem lkTwoZoneExt_level_subsumes_le {rt pool a b : BitVec 64} {H : LkHeapMap}
    {la lb : LkLevel} {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hwf : LkHeapWf H) (hle : LkHeapMpzBoundLe H)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (ha : LiveLevelIn H a la) (hb : LiveLevelIn H b lb)
    (hba : LkLevelNatsBound la) (hbb : LkLevelNatsBound lb)
    (hfa : la.getOffset < 2 ^ 64) (hfb : lb.getOffset < 2 ^ 64)
    (hQ : ∀ res m', (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m' →
      (res = (if la.subsumes lb then 1#32 else 0#32) ∨ res = 2#32) → Q (res, ()) m') :
    lkLevelSubsumesSpec (rt, pool, a, b, ()) m Q X := by
  let roots : BitVec 64 → Prop := fun q => a = q ∨ b = q
  have hBnd : LkHeapMpzBoundWfOnReach H roots :=
    lkHeapMpzBoundWfOnReach_or (liveLevelIn_natsBound_mpzOnReach hwf hle ha hba)
      (liveLevelIn_natsBound_mpzOnReach hwf hle hb hbb)
  have hSub := lkHeapReachPart_strictSub hBnd
  have hlePart : LkHeapLeOn (HeapReach H roots) H (lkHeapReachPart H roots) :=
    fun p o hr hp => by
      classical exact ⟨o, by unfold lkHeapReachPart; rw [ite_eq_left hr]; exact hp,
      rfl, rfl, rfl, rfl⟩
  exact lkTwoZoneExt_level_subsumes_sub hwf hSub hm
    (liveLevelIn_mono_on hlePart (heapClosed_reach H _) (TwoZoneReach.root (Or.inl rfl)) ha)
    (liveLevelIn_mono_on hlePart (heapClosed_reach H _) (TwoZoneReach.root (Or.inr rfl)) hb)
    hfa hfb hQ

/-- Zero-`H_sub` `lk_level_norm_lt` directly on `LkTwoZoneExtInv` + `LkHeapMpzBoundLe`! -/
theorem lkTwoZoneExt_level_norm_lt_le {rt pool a b : BitVec 64} {H : LkHeapMap}
    {la lb : LkLevel} {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hwf : LkHeapWf H) (hle : LkHeapMpzBoundLe H)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (ha : LiveLevelIn H a la) (hb : LiveLevelIn H b lb)
    (hba : LkLevelNatsBound la) (hbb : LkLevelNatsBound lb)
    (hQ : ∀ res m', (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m' →
      (res = (if lkLevelNormLtLex la lb then 1#32 else 0#32) ∨ res = 2#32) → Q (res, ()) m') :
    lkLevelNormLtSpec (rt, pool, a, b, ()) m Q X := by
  let roots : BitVec 64 → Prop := fun q => a = q ∨ b = q
  have hBnd : LkHeapMpzBoundWfOnReach H roots :=
    lkHeapMpzBoundWfOnReach_or (liveLevelIn_natsBound_mpzOnReach hwf hle ha hba)
      (liveLevelIn_natsBound_mpzOnReach hwf hle hb hbb)
  have hSub := lkHeapReachPart_strictSub hBnd
  have hlePart : LkHeapLeOn (HeapReach H roots) H (lkHeapReachPart H roots) :=
    fun p o hr hp => by
      classical exact ⟨o, by unfold lkHeapReachPart; rw [ite_eq_left hr]; exact hp,
      rfl, rfl, rfl, rfl⟩
  exact lkTwoZoneExt_level_norm_lt_sub hwf hSub hm
    (liveLevelIn_mono_on hlePart (heapClosed_reach H _) (TwoZoneReach.root (Or.inl rfl)) ha)
    (liveLevelIn_mono_on hlePart (heapClosed_reach H _) (TwoZoneReach.root (Or.inr rfl)) hb) hQ

/-! ## 5. Pure AST Preservation Lemmas (`Lk*NatsBound` across Kernel Transforms) -/

theorem lkLevelNatsBound_getLevelOffset : ∀ {u : LkLevel},
    LkLevelNatsBound u → LkLevelNatsBound u.getLevelOffset := by
  intro u hu; induction u with
  | zero | max _ _ | imax _ _ | param _ | mvar _ => exact hu
  | succ _ ih => exact ih hu

theorem lkLevelNatsBound_mkMax {u v : LkLevel}
    (hu : LkLevelNatsBound u) (hv : LkLevelNatsBound v) :
    LkLevelNatsBound (LkLevel.mkMax u v) := by
  unfold LkLevel.mkMax
  repeat (first | exact hu | exact hv | exact ⟨hu, hv⟩ | split)

theorem lkLevelNatsBound_mkIMax {u v : LkLevel}
    (hu : LkLevelNatsBound u) (hv : LkLevelNatsBound v) :
    LkLevelNatsBound (LkLevel.mkIMax u v) := by
  unfold LkLevel.mkIMax
  repeat (first | exact trivial | exact hu | exact hv |
    exact lkLevelNatsBound_mkMax hu hv | exact ⟨hu, hv⟩ | split)

theorem lkExprNatsBound_mkAppSpine {fn : LkExpr} {args : List LkExpr}
    (hfn : LkExprNatsBound fn) (hargs : ∀ a ∈ args, LkExprNatsBound a) :
    LkExprNatsBound (lkMkAppSpine fn args) := by
  induction args generalizing fn with
  | nil => exact hfn
  | cons a tl ih =>
    exact ih ⟨hfn, hargs a List.mem_cons_self⟩ (fun x hx => hargs x (List.mem_cons_of_mem _ hx))

theorem lkExprNatsBound_of_bvar_lt64 {n : Nat} (h : n < 2 ^ 64) :
    LkExprNatsBound (.bvar n) := limbLenNat_lt_of_lt64_n h

end

-- Direct `#assert_std3` on 100% of public declarations!
#assert_std3 LkNameNatsBound
#assert_std3 LkLevelNatsBound
#assert_std3 LkLitNatsBound
#assert_std3 LkExprNatsBound
#assert_std3 liveNatIn_to_natsBound
#assert_std3 liveNameIn_to_natsBound
#assert_std3 liveLevelIn_to_natsBound
#assert_std3 liveLevelsIn_to_natsBound
#assert_std3 liveLitIn_to_natsBound
#assert_std3 liveExprIn_to_natsBound
#assert_std3 liveNatIn_natsBound_mpzOnReach
#assert_std3 liveNameIn_natsBound_mpzOnReach
#assert_std3 liveLevelIn_natsBound_mpzOnReach
#assert_std3 liveLevelsIn_natsBound_mpzOnReach
#assert_std3 liveLitIn_natsBound_mpzOnReach
#assert_std3 liveExprIn_natsBound_mpzOnReach
#assert_std3 lkHeapMpzBoundWfOnReach_or
#assert_std3 lkHeapMpzBoundWfOnReach_rcAdd1
#assert_std3 lkTwoZoneExt_name_eq_le
#assert_std3 lkTwoZoneExt_level_eq_le
#assert_std3 lkTwoZoneExt_level_subsumes_le
#assert_std3 lkTwoZoneExt_level_norm_lt_le
#assert_std3 lkLevelNatsBound_getLevelOffset
#assert_std3 lkLevelNatsBound_mkMax
#assert_std3 lkLevelNatsBound_mkIMax
#assert_std3 lkExprNatsBound_mkAppSpine
#assert_std3 lkExprNatsBound_of_bvar_lt64

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeNats
