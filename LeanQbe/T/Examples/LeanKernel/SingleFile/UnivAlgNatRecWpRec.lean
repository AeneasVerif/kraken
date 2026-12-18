/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpNat
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWp
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpWitness
import LeanQbe.T.Std.Alloc.Growable.Proofs.Cert
import LeanQbe.T.Det.FlatInterpDet
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E3 Real Compiled C0 Recursor/Ctor/Quot Lifts, Closed Zero-Mock Env, & Non-Vacuity Witness
(`SingleFile/UnivAlgNatRecWpRec`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`) completion of Wave-E3:

1. **Real Compiled C0 Lifts for the `3` Recursor / Ctor / Quot Targets (`H' = H`, `m' = m`)**:
   - `lk_tc_is_quot_name` (`lkAlg_isQuotName_live`, `sfu_isQuotName_ok`),
   - `lk_tc_is_constructor_app` (`lkAlg_isCtorApp_live`, `sfu_isCtorApp_ok`),
   - `lk_tc_get_rec_rule_for` (`lkAlg_getRecRuleFor_live`, `sfu_getRecRuleFor_ok`).
2. **Closed Zero-Mock Compiled Environment (`sfAlgNatRecCompiledEnv Ψ`) & Soundness**:
   - Extends `sfUnifiedCompiledEnv Ψ` with `21` real compiled C0 `Fn`s (`sfAlgNatRecExtraFns`),
     ALL proved `∈ lkSfFullMod.fns` (`sfAlgNatRecExtraFns_sub_lkSfFullMod`).
   - `sfAlgNatRecCompiledEnv_sound`: every call accepted by `sfAlgNatRecCompiledEnv Ψ` is backed
     by a real compiled `f.body` with `Func.wpRoInd` (`0` mocks, `0` `Env.override` shadowing!).
   - `SfAlgNatRecCalleeEnv` + `sfAlgNatRecCalleeEnv_compiled`: discharges ALL `7` target C0 specs
     (`lk_nat_succ`, `lk_expr_to_nat_val`, `lk_nat_lit_to_ctor`, `lk_reduce_nat_binop`,
     `lk_tc_get_rec_rule_for`, `lk_tc_is_constructor_app`, `lk_tc_is_quot_name`).
3. **Concrete `0`-Hypothesis Non-Vacuity Witness (`nv_algNatRec_all7_zero_hyp`)**:
   - Constructs a concrete `3`-object finite `Mem 64` (`pSort`, `pCv`, `pRv` with real
     `LiveRecValIn H pRv rv`) via the verified `c0MultiHeapMod` allocator (`0` hypotheses!),
     proves `SfUnifiedTcInvAt`, and fires ALL `7` real compiled C0 targets in
     `sfAlgNatRecCompiledEnv sfMissCodeSpecEnv` (including chained positive `.lit (.natVal 3)` calls
     to `lk_expr_to_nat_val` and `lk_nat_lit_to_ctor` from `lk_reduce_nat_binop ADD 1 2`)!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpRec

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.LinkRec LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeap LeanQbe.T.Std.Alloc.Growable.Proofs.Cert
open LeanQbe.T.Std.BigNum LeanQbe.T.LeanLCNF LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.MpzBridge
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.Cert
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge2
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Cert
open LeanQbe.T.Examples.LeanKernel.Core.FullCert
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Core.ProofsExprCtors
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgReplace
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprMap
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.WhnfLit
open LeanQbe.T.Examples.LeanKernel.Env.CertSegs
open LeanQbe.T.Examples.LeanKernel.Env.ProofsDecl
open LeanQbe.T.Examples.LeanKernel.Env.ProofsEnv
open LeanQbe.T.Examples.LeanKernel.Env.ProofsUpstreamBase
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaSound
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.State
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState2
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCtors
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCacheBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpInv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpState
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCompiled
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInstBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpWitness
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpMpzAdd
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpMpzDiv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpMpzPow
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpMpzBit
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpNat
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivAlgNatRecWpRec leaked arch imports: {arch.toList}"

/-! ## 0. Private Helpers for Field-Read, Ctor-Kind, & List Traversal on `LkLiveHeapInv` -/

private theorem liveCtor_fieldGet0_r {rt : BitVec 64} {H : LkHeapMap} {p v0 : BitVec 64}
    {tag : Nat} {tl : List (BitVec 64)} {sc : List UInt8} {m : Mem 64} {Q : Post [i64]}
    (hinv : LkLiveHeapInv rt H m) (hc : LkTwoZoneCtor H LkPersistMap.empty p tag (v0 :: tl) sc)
    (hQ : Q (v0, ()) m) : lkCps (lkFieldGetSpec 0) (p, ()) Q m := by
  obtain ⟨hdr, F, _, _, _, hm⟩ := liveCtor_sep hinv hc
  rw [array64_cons] at hm
  exact ⟨v0, _, by fperm hm, hQ⟩

private theorem liveCtor_fieldGet6_r {rt : BitVec 64} {H : LkHeapMap}
    {p v0 v1 v2 v3 v4 v5 v6 : BitVec 64} {tag : Nat} {sc : List UInt8} {m : Mem 64}
    {Q : Post [i64]} (hinv : LkLiveHeapInv rt H m)
    (hc : LkTwoZoneCtor H LkPersistMap.empty p tag [v0, v1, v2, v3, v4, v5, v6] sc)
    (hQ : Q (v6, ()) m) : lkCps (lkFieldGetSpec 6) (p, ()) Q m := by
  obtain ⟨hdr, F, _, _, _, hm⟩ := liveCtor_sep hinv hc
  rw [array64_cons, array64_cons, array64_cons, array64_cons, array64_cons, array64_cons,
    array64_cons, array64_nil] at hm
  have ha : p + 8#64 + 8 + 8 + 8 + 8 + 8 + 8 = p + BitVec.ofNat 64 (8 + 6 * 8) := by
    simp only [BitVec.add_assoc]; rfl
  rw [ha] at hm
  exact ⟨v6, _, by fperm hm, hQ⟩

private theorem liveCtor_listHead_r {rt : BitVec 64} {H : LkHeapMap} {p h t : BitVec 64}
    {m : Mem 64} {Q : Post [i64]}
    (hinv : LkLiveHeapInv rt H m) (hc : LkTwoZoneCtor H LkPersistMap.empty p 1 [h, t] [])
    (hQ : Q (h, ()) m) : lkCps lkListHeadSpec (p, ()) Q m := by
  obtain ⟨hdr, F, _, _, _, hm⟩ := liveCtor_sep hinv hc
  rw [array64_cons, array64_cons, array64_nil] at hm
  exact ⟨h, _, by fperm hm, hQ⟩

private theorem liveCtor_listTail_r {rt : BitVec 64} {H : LkHeapMap} {p h t : BitVec 64}
    {m : Mem 64} {Q : Post [i64]}
    (hinv : LkLiveHeapInv rt H m) (hc : LkTwoZoneCtor H LkPersistMap.empty p 1 [h, t] [])
    (hQ : Q (t, ()) m) : lkCps lkListTailSpec (p, ()) Q m := by
  obtain ⟨hdr, F, _, _, _, hm⟩ := liveCtor_sep hinv hc
  rw [array64_cons, array64_cons, array64_nil, BitVec.add_assoc,
    show (8#64 : BitVec 64) + 8 = 16#64 by decide] at hm
  exact ⟨t, _, by fperm hm, hQ⟩

private theorem liveCInfo_isCtor_r {rt : BitVec 64} {H : LkHeapMap} {ciP : BitVec 64}
    {ci : LkConstInfo} {m : Mem 64} {Q : Post [i32]}
    (hinv : LkLiveHeapInv rt H m) (hci : LiveCInfoIn H ciP ci)
    (hQ : ∀ r : BitVec 32, (r ≠ 0#32 → ∃ cv, ci = .ctorInfo cv) → Q (r, ()) m) :
    lkCps (lkCinfoIsKindSpec 6#32) (ciP, ()) Q m := by
  dsimp only [lkCps, lkCinfoIsKindSpec, lkRhIsTagSpec]
  cases ci with
  | ctorInfo cv =>
    rcases hci with ⟨_, hc, _⟩
    exact liveCtor_objTag hinv hc (by decide) (by
      dsimp only; exact hQ 1#32 fun _ => ⟨cv, rfl⟩)
  | axInfo _ | defnInfo _ | thmInfo _ | opaqueInfo _ | quotInfo _ | inductInfo _ | recInfo _ =>
    rcases hci with ⟨_, hc, _⟩
    exact liveCtor_objTag hinv hc (by decide) (by
      dsimp only; exact hQ 0#32 fun h => absurd rfl h)

private theorem liveRecRuleLoop_r {rt pool fnNm : BitVec 64} {H : LkHeapMap} {fnN : LkName}
    {rvP : BitVec 64} {m : Mem 64} {Q : Post [i64]}
    (hinv : LkLiveHeapInv rt H m) (hmpz : LkHeapMpzBoundWf H)
    (hFnUp : UpNameAt m fnNm fnN) :
    ∀ (rules : List LkRecursorRule) (rulesP : BitVec 64),
      LkListRealizes H LkPersistMap.empty (LkRecursorRule.Realizes H LkPersistMap.empty)
        rules rulesP →
      HeapReach H (fun p => p = rvP) rulesP →
      (∀ rP : BitVec 64,
        (rP ≠ 0#64 → ∃ rV : LkRecursorRule,
          LiveRecRuleIn H rP rV ∧ rV ∈ rules ∧
          HeapReach H (fun p => p = rvP) rP ∧ rV.ctor = fnN) →
        Q (rP, ()) m) →
      lkTcGetRecRuleLoop pool fnNm rules.length rulesP Q m
  | [], rulesP, hL, _, hQ => by
    subst hL
    exact ⟨by decide, hQ 0#64 fun h => absurd rfl h⟩
  | r0 :: rs, rulesP, ⟨rp, tp, hcCons, hr0, htl⟩, hReachCons, hQ => by
    have hEdgeH : TwoZoneEdge H LkPersistMap.empty rulesP rp := Or.inl ⟨_, _, _, hcCons, by simp⟩
    have hEdgeT : TwoZoneEdge H LkPersistMap.empty rulesP tp := Or.inl ⟨_, _, _, hcCons, by simp⟩
    have hReachR : HeapReach H (fun p => p = rvP) rp := TwoZoneReach.step hReachCons hEdgeH
    have hReachT : HeapReach H (fun p => p = rvP) tp := TwoZoneReach.step hReachCons hEdgeT
    refine ⟨isTaggedScalar_false_and1 hcCons.2.1, ?_⟩
    refine liveCtor_listHead_r hinv hcCons ?_
    rcases r0 with ⟨ctor0, nf0, rhs0⟩
    rcases hr0 with ⟨cp0, nfp0, rhp0, hcR0, hCtor0, hNf0, hRhs0⟩
    refine liveCtor_fieldGet0_r hinv hcR0 ?_
    refine ⟨ctor0, fnN, liveNameIn_to_upNameAt hinv hmpz hCtor0, hFnUp, ?_⟩
    dsimp only
    by_cases heq : ctor0 = fnN
    · rw [ite_eq_left heq, ite_eq_left (by decide)]
      exact hQ rp fun _ =>
        ⟨⟨ctor0, nf0, rhs0⟩, ⟨cp0, nfp0, rhp0, hcR0, hCtor0, hNf0, hRhs0⟩,
         List.mem_cons_self, hReachR, heq⟩
    · rw [ite_eq_right heq, ite_eq_right (by decide)]
      refine liveCtor_listTail_r hinv hcCons ?_
      exact liveRecRuleLoop_r hinv hmpz hFnUp rs tp htl hReachT fun rP hrP =>
        hQ rP fun hr0 =>
          let ⟨rV, hLive, hMem, hR, hCt⟩ := hrP hr0
          ⟨rV, hLive, List.mem_cons_of_mem _ hMem, hR, hCt⟩

public section

/-! ## 1. Real Compiled C0 Lifts for the `3` Recursor / Ctor / Quot Targets -/

/-- Live-heap lift of real compiled `lkTcIsQuotNameSpec` (`lk_tc_is_quot_name`, read-only). -/
theorem lkAlg_isQuotName_live {rt : BitVec 64} {H : LkHeapMap} {nm : BitVec 64} {nmN : LkName}
    {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hinv : LkLiveHeapInv rt H m) (hnm : LiveNameIn H nm nmN)
    (hQ : ∀ r : BitVec 32,
      (r = 1#32 → nmN = lkStrName2 "Quot" "mk") →
      (r = 2#32 → nmN = lkStrName2 "Quot" "lift") →
      (r = 3#32 → nmN = lkStrName2 "Quot" "ind") → Q (r, ()) m) :
    lkTcIsQuotNameSpec (nm, ()) m Q X := by
  dsimp only [lkTcIsQuotNameSpec]
  cases nmN with
  | anonymous =>
    rw [hnm, ite_eq_left (by decide)]
    exact hQ 0#32 (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
  | num _ _ =>
    rcases hnm with ⟨_, _, hc, _, _⟩
    rw [ite_eq_right (by rw [isTaggedScalar_false_and1 hc.2.1]; decide)]
    exact liveCtor_objTag hinv hc (by decide) (by
      dsimp only; rw [ite_eq_left (by decide)]
      exact hQ 0#32 (fun h => by cases h) (fun h => by cases h) (fun h => by cases h))
  | str pre bs =>
    rcases hnm with ⟨pp, sp, hc, hpre, hs⟩
    rw [ite_eq_right (by rw [isTaggedScalar_false_and1 hc.2.1]; decide)]
    refine liveCtor_objTag hinv hc (by decide) (by
      dsimp only; rw [ite_eq_right (by decide)]
      refine liveCtor_ctorGet hinv hc (i := 0) (v := pp) (by simp) (by decide) rfl ?_
      refine lkAlg_liveName_isStr1 hinv hpre (by decide) fun isQ hQpre => ?_; dsimp only
      by_cases h0 : isQ = 0#32
      · rw [ite_eq_left h0]
        exact hQ 0#32 (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
      · rw [ite_eq_right h0]
        obtain ⟨pbs, rfl, hpm⟩ := hQpre h0
        have hpQuot : pbs = "Quot".toUTF8.toList := lkBytesMatchU64Le_quot hpm
        refine liveCtor_ctorGet hinv hc (i := 1) (v := sp) (by simp) (by decide) rfl ?_
        dsimp only [lkQuotNameTable, lkStrMatchChain]
        refine lkAlg_liveStr_eqU64Le hinv hs (by decide) fun r1 hr1 => ?_; dsimp only
        by_cases h1 : r1 ≠ 0#32
        · rw [ite_eq_left h1]
          have hbs := lkBytesMatchU64Le_mk (hr1 h1)
          exact hQ 1#32 (fun _ => by rw [hpQuot, hbs]; rfl) (fun h => by cases h)
            (fun h => by cases h)
        · rw [ite_eq_right h1]
          refine lkAlg_liveStr_eqU64Le hinv hs (by decide) fun r2 hr2 => ?_; dsimp only
          by_cases h2 : r2 ≠ 0#32
          · rw [ite_eq_left h2]
            have hbs := lkBytesMatchU64Le_lift (hr2 h2)
            exact hQ 2#32 (fun h => by cases h) (fun _ => by rw [hpQuot, hbs]; rfl)
              (fun h => by cases h)
          · rw [ite_eq_right h2]
            refine lkAlg_liveStr_eqU64Le hinv hs (by decide) fun r3 hr3 => ?_; dsimp only
            by_cases h3 : r3 ≠ 0#32
            · rw [ite_eq_left h3]
              have hbs := lkBytesMatchU64Le_ind (hr3 h3)
              exact hQ 3#32 (fun h => by cases h) (fun h => by cases h)
                (fun _ => by rw [hpQuot, hbs]; rfl)
            · rw [ite_eq_right h3]
              exact hQ 0#32 (fun h => by cases h) (fun h => by cases h) (fun h => by cases h))

/-- `SfUnifiedTcInvAt` discharge of `WhnfCastBLowerExtH.isQuotName_ok` from real compiled
`lk_tc_is_quot_name` (`H' = H`, `m' = m`)! -/
theorem sfu_isQuotName_ok {InBound bud env oc lkenv v okV cfg Ψ} {Γ : Env}
    {fvSt H Fr Δ lps k nm nmN m} {Q : Post [i32]}
    (hQuotNm : Γ.Has "lk_tc_is_quot_name" lkTcIsQuotNameSpec)
    (hm : SfUnifiedTcInvAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt H Fr Δ lps k m)
    (hnm : LiveNameIn H nm nmN)
    (hQ : ∀ r : BitVec 32,
      (r = 1#32 → nmN = lkStrName2 "Quot" "mk") →
      (r = 2#32 → nmN = lkStrName2 "Quot" "lift") →
      (r = 3#32 → nmN = lkStrName2 "Quot" "ind") → Q (r, ()) m) :
    Γ "lk_tc_is_quot_name" [i64] [i32] (nm, ()) m Q (fun _ _ _ _ => False) :=
  hQuotNm _ _ _ _ (lkAlg_isQuotName_live hm.to_liveHeapInv hnm hQ)

/-- Live-heap lift of real compiled `lkTcIsConstructorAppSpec lkSfEnvFindRtLocalSpec`
(`lk_tc_is_constructor_app`, read-only with exact `lkenv.find?` constructor soundness!). -/
theorem lkAlg_isCtorApp_live {tc st rt pool envP : BitVec 64} {H : LkHeapMap}
    {lkenv : LkEnv} {e : BitVec 64} {eE : LkExpr} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hinv : LkLiveHeapInv rt H m) (hmpz : LkHeapMpzBoundWf H)
    (hTcSt : ∃ R0, (cell64 tc st ⋆ cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆
      cell64 (st + 16#64) envP ⋆ R0) m)
    (hEnv : ∃ Fe, (lkEnvLiveMem H envP lkenv ⋆ Fe) m)
    (hPow : ∀ (cap : BitVec 64) (Rc : Mem 64 → Prop),
      (cell64 (envP + 8#64) cap ⋆ Rc) m → cap ≠ 0#64 →
      (cap &&& (cap - 1#64)) = 0#64 ∧ cap.toNat < 2 ^ 59)
    (he : LiveExprIn H e eE)
    (hQ : ∀ r : BitVec 32,
      (r ≠ 0#32 → ∃ nm us args cv,
        eE = lkMkAppSpine (.const nm us) args ∧ lkenv.find? nm = some (.ctorInfo cv)) →
      Q (r, ()) m) :
    lkTcIsConstructorAppSpec lkSfEnvFindRtLocalSpec (tc, e, ()) m Q X := by
  obtain ⟨hd, fnE, revP, revE, _, hhd, _, _, hSpineEq, hsp, _⟩ := liveExpr_appSpine hinv he
  dsimp only [lkTcIsConstructorAppSpec]
  refine ⟨hd, revP.length, hsp, ?_⟩
  refine liveExpr_objTag_ctor hinv hhd fun t _ _ h4 _ _ => ?_; dsimp only
  by_cases ht4 : t ≠ 4#32
  · rw [ite_eq_left ht4]; exact hQ 0#32 fun h => absurd rfl h
  · rw [ite_eq_right ht4]
    obtain ⟨nm, us, rfl⟩ := h4 (Decidable.of_not_not ht4)
    obtain ⟨R0, hm0⟩ := hTcSt
    obtain ⟨Fe, hmE⟩ := hEnv
    have hEnvNe : envP ≠ 0#64 := by
      obtain ⟨_, _, _, _, hL, _⟩ := sep_iff.mp hmE; exact hL.1
    refine ⟨st, envP, cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ R0, by fperm hm0, ?_⟩
    rw [ite_eq_right hEnvNe]
    refine ⟨rt, pool, R0, hm0, ?_⟩
    rcases hhd with ⟨nmp, usp, hcHd, hnm, _, _⟩
    refine liveCtor_ctorGet hinv hcHd (i := 0) (v := nmp) (by simp) (by decide) rfl ?_
    dsimp only [lkCps, lkSfEnvFindRtLocalSpec]
    refine lkEnvLiveMem_to_sfEnvFindLocal hinv hmpz hnm hmE hPow fun ciP hci => ?_
    dsimp only
    by_cases hci0 : ciP = 0#64
    · rw [ite_eq_left hci0]; exact hQ 0#32 fun h => absurd rfl h
    · rw [ite_eq_right hci0]
      obtain ⟨ci, hLiveCi, hFind⟩ := hci hci0
      exact liveCInfo_isCtor_r hinv hLiveCi fun r hr =>
        hQ r fun hr0 =>
          let ⟨cv, hEq⟩ := hr hr0
          ⟨nm, us, revE.reverse, cv, hSpineEq, hEq ▸ hFind⟩

/-- `SfUnifiedTcInvAt` discharge of `WhnfCastBLowerExtH.isCtorApp_ok` + semantic constructor
soundness from real compiled `lk_tc_is_constructor_app` (`H' = H`, `m' = m`)! -/
theorem sfu_isCtorApp_ok {InBound bud env oc lkenv v okV cfg Ψ} {Γ : Env}
    {fvSt H Fr Δ lps k e eE m} {Q : Post [i32]}
    (hCtorApp : Γ.Has "lk_tc_is_constructor_app"
      (lkTcIsConstructorAppSpec lkSfEnvFindRtLocalSpec))
    (hm : SfUnifiedTcInvAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt H Fr Δ lps k m)
    (he : LiveExprIn H e eE)
    (hQ : ∀ r : BitVec 32,
      (r ≠ 0#32 → ∃ nm us args cv,
        eE = lkMkAppSpine (.const nm us) args ∧ lkenv.find? nm = some (.ctorInfo cv)) →
      Q (r, ()) m) :
    Γ "lk_tc_is_constructor_app" [i64, i64] [i32] (cfg.base.tc, e, ()) m Q
      (fun _ _ _ _ => False) := by
  have hinv := hm.to_liveHeapInv
  rcases hm with ⟨_, dyn, cs, _, _, _, _, _, _, hmpzB, _, _, _, _, _, _, _, _, _, _, hmem⟩
  have hTcSt : ∃ R0, (cell64 cfg.base.tc cfg.base.st ⋆ cell64 cfg.base.st cfg.base.rt ⋆
      cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
      cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆ R0) m := by
    unfold lkTypeCheckerMem at hmem; exact ⟨_, by fperm hmem⟩
  have hEnvCov : ∃ Fe,
      (lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆ Fe) m :=
    ⟨_, by fperm hmem⟩
  obtain ⟨Fe, hmCov⟩ := hEnvCov
  have hEnv : ∃ Fe', (lkEnvLiveMem H cfg.base.envP lkenv ⋆ Fe') m :=
    ⟨Fe, sep_mono (fun _ h => lkEnvLiveMemCov_to_liveMem h.1) hmCov⟩
  have hPow : ∀ (cap : BitVec 64) (Rc : Mem 64 → Prop),
      (cell64 (cfg.base.envP + 8#64) cap ⋆ Rc) m → cap ≠ 0#64 →
      (cap &&& (cap - 1#64)) = 0#64 ∧ cap.toNat < 2 ^ 59 := by
    intro cap Rc hcap hc0
    obtain ⟨mE, mF, rfl, hd, hCov, _⟩ := sep_iff.mp hmCov
    have hcapE : ∃ Re, (cell64 (cfg.base.envP + 8#64) cap ⋆ Re) mE := by
      rcases lkEnvLiveMemCov_to_liveMem hCov.1 with ⟨_, es, cap0, len, tomb, ver, up, qi, tl, sl,
        _, _, _, _, _, _, hmE⟩
      unfold lkEnvStructMem at hmE
      have hmE0 : (cell64 (cfg.base.envP + 8#64) cap0 ⋆
          (cell64 cfg.base.envP es ⋆ cell64 (cfg.base.envP + 16#64) len ⋆
           cell64 (cfg.base.envP + 24#64) tomb ⋆ cell (t := i32) (cfg.base.envP + 32#64) qi ⋆
           cell (t := i32) (cfg.base.envP + 36#64) tl ⋆ cell64 (cfg.base.envP + 40#64) ver ⋆
           cell64 (cfg.base.envP + 48#64) 0#64 ⋆ cell64 (cfg.base.envP + 56#64) up ⋆
           (if cap0 = 0#64 then emp else lkEnvEntriesMem es sl))) mE := by fperm hmE
      have hcap0 : ((cell64 (cfg.base.envP + 8#64) cap0 ⋆
          (cell64 cfg.base.envP es ⋆ cell64 (cfg.base.envP + 16#64) len ⋆
           cell64 (cfg.base.envP + 24#64) tomb ⋆ cell (t := i32) (cfg.base.envP + 32#64) qi ⋆
           cell (t := i32) (cfg.base.envP + 36#64) tl ⋆ cell64 (cfg.base.envP + 40#64) ver ⋆
           cell64 (cfg.base.envP + 48#64) 0#64 ⋆ cell64 (cfg.base.envP + 56#64) up ⋆
           (if cap0 = 0#64 then emp else lkEnvEntriesMem es sl))) ⋆ Eq mF) (mE ∪ mF) :=
        sep_iff.mpr ⟨mE, mF, rfl, hd, hmE0, rfl⟩
      have heq : cap = cap0 := Option.some.inj ((loadVal_cell64 hcap).symm.trans
        (loadVal_cell64 (by fperm hcap0)))
      subst heq; exact ⟨_, hmE0⟩
    obtain ⟨Re, hRe⟩ := hcapE
    exact hCov.2.2 cap Re hRe hc0
  exact hCtorApp _ _ _ _ (lkAlg_isCtorApp_live hinv hmpzB hTcSt hEnv hPow he hQ)

/-- Live-heap lift of real compiled `lkTcGetRecRuleForSpec` (`lk_tc_get_rec_rule_for`, read-only,
exact `WhnfCastBLowerExtH.getRecRuleFor_ok` postcondition!). -/
theorem lkAlg_getRecRuleFor_live {tc st rt pool rvP maj : BitVec 64} {H : LkHeapMap}
    {rv : LkRecursorVal} {majE : LkExpr} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hinv : LkLiveHeapInv rt H m) (hmpz : LkHeapMpzBoundWf H)
    (hTcPool : ∃ R0, (cell64 tc st ⋆ cell64 (st + 8#64) pool ⋆ R0) m)
    (hrv : LiveRecValIn H rvP rv) (hmaj : LiveExprIn H maj majE)
    (hQ : ∀ rP : BitVec 64,
      (rP ≠ 0#64 → ∃ rV us args, LiveRecRuleIn H rP rV ∧ rV ∈ rv.rules ∧
        HeapReach H (fun p => p = rvP) rP ∧
        majE = lkMkAppSpine (.const rV.ctor us) args) →
      Q (rP, ()) m) :
    lkTcGetRecRuleForSpec (tc, rvP, maj, ()) m Q X := by
  obtain ⟨hd, fnE, revP, revE, _, hhd, _, _, hSpineEq, hsp, _⟩ := liveExpr_appSpine hinv hmaj
  dsimp only [lkTcGetRecRuleForSpec]
  refine ⟨hd, revP.length, hsp, ?_⟩
  refine liveExpr_objTag_ctor hinv hhd fun t _ _ h4 _ _ => ?_; dsimp only
  by_cases ht4 : t ≠ 4#32
  · rw [ite_eq_left ht4]; exact hQ 0#64 fun h => absurd rfl h
  · rw [ite_eq_right ht4]
    obtain ⟨nm, us, rfl⟩ := h4 (Decidable.of_not_not ht4)
    rcases hhd with ⟨nmp, usp, hcHd, hnm, _, _⟩
    refine liveCtor_ctorGet hinv hcHd (i := 0) (v := nmp) (by simp) (by decide) rfl ?_
    obtain ⟨R0, hm0⟩ := hTcPool
    rcases rv with ⟨cv, all, np, ni, nMaj, nMin, rules, kFlag, iuFlag⟩
    rcases hrv with ⟨cvp, ap, npp, nip, nmp0, nminp, rules0, hcRv, _, _, _, _, _, _, hRules⟩
    have hEdgeRv : TwoZoneEdge H LkPersistMap.empty rvP rules0 :=
      Or.inl ⟨_, _, _, hcRv, by simp⟩
    have hReach0 : HeapReach H (fun p => p = rvP) rules0 :=
      TwoZoneReach.step (TwoZoneReach.root rfl) hEdgeRv
    refine ⟨st, pool, rules.length, R0, hm0, ?_⟩
    refine liveCtor_fieldGet6_r hinv hcRv ?_
    exact liveRecRuleLoop_r hinv hmpz (liveNameIn_to_upNameAt hinv hmpz hnm) rules rules0
      hRules hReach0 fun rP hrP => hQ rP fun hr0 =>
        let ⟨rV, hLive, hMem, hR, hCt⟩ := hrP hr0
        ⟨rV, us, revE.reverse, hLive, hMem, hR, hCt ▸ hSpineEq⟩

/-- `SfUnifiedTcInvAt` discharge of `WhnfCastBLowerExtH.getRecRuleFor_ok` from real compiled
`lk_tc_get_rec_rule_for` (`H' = H`, `m' = m`)! -/
theorem sfu_getRecRuleFor_ok {InBound bud env oc lkenv v okV cfg Ψ} {Γ : Env}
    {fvSt H Fr Δ lps k rvP rv maj majE m} {Q : Post [i64]}
    (hRecRule : Γ.Has "lk_tc_get_rec_rule_for" lkTcGetRecRuleForSpec)
    (hm : SfUnifiedTcInvAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt H Fr Δ lps k m)
    (hrv : LiveRecValIn H rvP rv) (hmaj : LiveExprIn H maj majE)
    (hQ : ∀ rP : BitVec 64,
      (rP ≠ 0#64 → ∃ rV us args, LiveRecRuleIn H rP rV ∧ rV ∈ rv.rules ∧
        HeapReach H (fun p => p = rvP) rP ∧
        majE = lkMkAppSpine (.const rV.ctor us) args) →
      Q (rP, ()) m) :
    Γ "lk_tc_get_rec_rule_for" [i64, i64, i64] [i64] (cfg.base.tc, rvP, maj, ()) m Q
      (fun _ _ _ _ => False) := by
  have hinv := hm.to_liveHeapInv
  rcases hm with ⟨_, _, _, _, _, _, _, _, _, hmpzB, _, _, _, _, _, _, _, _, _, _, hmem⟩
  have hTcPool : ∃ R0, (cell64 cfg.base.tc cfg.base.st ⋆
      cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆ R0) m := by
    unfold lkTypeCheckerMem at hmem; exact ⟨_, by fperm hmem⟩
  exact hRecRule _ _ _ _ (lkAlg_getRecRuleFor_live hinv hmpzB hTcPool hrv hmaj hQ)

/-! ## 2. Closed Zero-Mock Compiled Environment (`sfAlgNatRecCompiledEnv Ψ`) & Soundness -/

/-- The `21` real compiled C0 functions (ALL verified `∈ lkSfFullMod.fns`!) given view-preserving
MPZ / `LkTwoZoneExtInv` + `LkRcInv` / `lkSfEnvFindRtLocalSpec` WP specifications. -/
@[expose] def sfAlgNatRecExtraFns : List Fn :=
  [ bn_bitwise
  , lk_mpz_add_u64, lk_mpz_add_mpz, lk_nat_succ, lk_nat_add, lk_nat_sub
  , lk_nat_divmod, lk_nat_div, lk_nat_mod, lk_nat_gcd
  , lk_nat_pow, lk_nat_shl, lk_nat_shr
  , lk_nat_bitwise_slow, lk_nat_land, lk_nat_lor, lk_nat_lxor
  , lk_expr_to_nat_val, lk_nat_lit_to_ctor, lk_reduce_nat_binop
  , lk_tc_is_constructor_app ]

/-- Real compiled C0 specification table for the `21` functions in `sfAlgNatRecExtraFns`. -/
@[expose] def sfAlgNatRecExtraSpecs : List SpecEntry :=
  [ ⟨"bn_bitwise", [i64, i64, i64, i64, i64, i64], [i64], bnBitwiseFullSpec, false⟩
  , ⟨"lk_mpz_add_u64", [i64, i64, i64], [i64], lkMpzAddU64ViewSpec, false⟩
  , ⟨"lk_mpz_add_mpz", [i64, i64, i64], [i64], lkMpzAddMpzViewSpec, false⟩
  , ⟨"lk_nat_succ", [i64, i64, i64], [i64], lkNatSuccViewSpec, false⟩
  , ⟨"lk_nat_add", [i64, i64, i64, i64], [i64], lkNatAddViewSpec, false⟩
  , ⟨"lk_nat_sub", [i64, i64, i64, i64], [i64], lkNatSubViewSpec, false⟩
  , ⟨"lk_nat_divmod", [i64, i64, i64, i64], [i64], lkNatDivModViewSpec, false⟩
  , ⟨"lk_nat_div", [i64, i64, i64, i64], [i64], lkNatDivViewSpec, false⟩
  , ⟨"lk_nat_mod", [i64, i64, i64, i64], [i64], lkNatModViewSpec, false⟩
  , ⟨"lk_nat_gcd", [i64, i64, i64, i64], [i64], lkNatGcdViewSpec, false⟩
  , ⟨"lk_nat_pow", [i64, i64, i64, i64], [i64], lkNatPowTwoZoneExtSpec, false⟩
  , ⟨"lk_nat_shl", [i64, i64, i64, i64], [i64], lkNatShlViewSpec, false⟩
  , ⟨"lk_nat_shr", [i64, i64, i64, i64], [i64], lkNatShrViewSpec, false⟩
  , ⟨"lk_nat_bitwise_slow", [i64, i64, i64, i64], [i64], lkNatBitwiseSlowViewSpec, false⟩
  , ⟨"lk_nat_land", [i64, i64, i64, i64], [i64], lkNatLandViewSpec, false⟩
  , ⟨"lk_nat_lor", [i64, i64, i64, i64], [i64], lkNatLorViewSpec, false⟩
  , ⟨"lk_nat_lxor", [i64, i64, i64, i64], [i64], lkNatLxorViewSpec, false⟩
  , ⟨"lk_expr_to_nat_val", [i64], [i64], lkExprToNatValLiveSpec, false⟩
  , ⟨"lk_nat_lit_to_ctor", [i64, i64, i64], [i64], lkNatLitToCtorLiveSpec, false⟩
  , ⟨"lk_reduce_nat_binop", [i64, i64, i32, i64, i64], [i64], lkReduceNatBinopLiveSpec, false⟩
  , ⟨"lk_tc_is_constructor_app", [i64, i64], [i32],
      lkTcIsConstructorAppSpec lkSfEnvFindRtLocalSpec, false⟩ ]

/-- **Closed Zero-Mock Compiled Environment (`sfAlgNatRecCompiledEnv Ψ`)**: extends
`sfUnifiedCompiledEnv Ψ` with all `21` real compiled C0 Nat/MPZ/Ctor specs (`0` mocks, `0`
`Env.override` shadowing!). -/
abbrev sfAlgNatRecCompiledEnv (Ψ : CodeSpecEnv) : Env :=
  envOr (sfUnifiedCompiledEnv Ψ) (Env.ofTable sfAlgNatRecExtraSpecs)

/-- Master callee bundle combining `SfUnifiedCompiledCalleeEnv` with ALL `7` Wave-E3 target
compiled C0 helper specifications! -/
structure SfAlgNatRecCalleeEnv (Γ : Env) (Ψ : CodeSpecEnv) : Prop where
  hUnified : SfUnifiedCompiledCalleeEnv Γ Ψ
  hNatSucc : Γ.Has "lk_nat_succ" lkNatSuccViewSpec
  hExprToNatVal : Γ.Has "lk_expr_to_nat_val" lkExprToNatValLiveSpec
  hNatLitToCtor : Γ.Has "lk_nat_lit_to_ctor" lkNatLitToCtorLiveSpec
  hReduceNatBinop : Γ.Has "lk_reduce_nat_binop" lkReduceNatBinopLiveSpec
  hGetRecRuleFor : Γ.Has "lk_tc_get_rec_rule_for" lkTcGetRecRuleForSpec
  hIsCtorApp : Γ.Has "lk_tc_is_constructor_app" (lkTcIsConstructorAppSpec lkSfEnvFindRtLocalSpec)
  hIsQuotName : Γ.Has "lk_tc_is_quot_name" lkTcIsQuotNameSpec

/-- Every function in `sfAlgNatRecExtraFns` is literally a member of `lkSfFullMod.fns`. -/
theorem sfAlgNatRecExtraFns_sub_lkSfFullMod :
    ∀ f ∈ sfAlgNatRecExtraFns, f ∈ lkSfFullMod.fns := by
  obtain ⟨h1, h2, h3, h4, _, h6, _⟩ := lk_alg_natrec_all7_mem_lkSfFullMod
  obtain ⟨mBw, mAddU64, mAddMpz, mBwSlow, mDivMod, mAdd, mSub, _, mDiv, mMod, mGcd, mPow,
    mLand, mLor, mLxor, mShl, mShr⟩ := lk_alg_mpz_callees_mem_lkSfFullMod
  intro f hf
  simp only [sfAlgNatRecExtraFns, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mBw
  · exact mAddU64
  · exact mAddMpz
  · exact h1
  · exact mAdd
  · exact mSub
  · exact mDivMod
  · exact mDiv
  · exact mMod
  · exact mGcd
  · exact mPow
  · exact mShl
  · exact mShr
  · exact mBwSlow
  · exact mLand
  · exact mLor
  · exact mLxor
  · exact h2
  · exact h3
  · exact h4
  · exact h6

end

/-! ## 3. Private Soundness Helpers for `sfAlgNatRecCompiledEnv Ψ` -/

private theorem func_wp_to_wpRoInd_r {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {as rs : List Ty} {f : Func as rs} {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Func.wp Γ f xs m Q X) : Func.wpRoInd ro Γ Ψ f xs m Q X :=
  wpRoInd_conseq
    ⟨⟨fun _ _ h0 => by simp [RoState.empty] at h0,
      fun _ _ h0 => by simp [RoState.empty] at h0⟩,
     fun _ _ h0 => by simp [RoState.empty] at h0⟩
    (fun _ _ _ _ _ _ _ hg => hg) (fun _ _ _ _ _ _ _ hp => False.elim hp)
    (fun _ _ hq => hq) (fun _ _ _ _ hx => hx) _ m ((wp_iff_wpRoInd_empty _ m).mp h)

private theorem envOfTable_impl_sound_r {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {fs : List Fn} {tbl : List SpecEntry} (hok : TableImplRoInd ro Γ Ψ fs tbl) :
    ∀ nm as bs xs m Q X, Env.ofTable tbl nm as bs xs m Q X →
      ∃ f ∈ fs, f.name = nm ∧ ∃ (has : f.as = as) (hrs : f.rs = bs),
        Func.wpRoInd ro Γ Ψ f.body (has ▸ xs) m (fun r m' => Q (hrs ▸ r) m') X := by
  induction tbl generalizing fs with
  | nil => intro _ _ _ _ _ _ _ h; exact False.elim h
  | cons e es ih =>
    cases fs with
    | nil => exact False.elim hok
    | cons f fs' =>
      obtain ⟨⟨hnm, has0, hrs0, hwp⟩, hrest⟩ := hok
      intro nm as bs xs m Q X h
      rcases h with ⟨⟨rfl, rfl, rfl⟩, heff⟩ | ⟨_, htail⟩
      · exact ⟨f, List.mem_cons_self, hnm, has0, hrs0, hwp xs m Q X heff⟩
      · obtain ⟨f', hf', hfn, has', hrs', hwp'⟩ := ih hrest nm as bs xs m Q X htail
        exact ⟨f', List.mem_cons_of_mem _ hf', hfn, has', hrs', hwp'⟩

private theorem sfAlgNatRecExtraSpecs_nodup :
    (sfAlgNatRecExtraSpecs.map SpecEntry.name).Nodup := by
  have hEq : sfAlgNatRecExtraSpecs.map SpecEntry.name =
      [ "bn_bitwise"
      , "lk_mpz_add_u64", "lk_mpz_add_mpz", "lk_nat_succ", "lk_nat_add", "lk_nat_sub"
      , "lk_nat_divmod", "lk_nat_div", "lk_nat_mod", "lk_nat_gcd"
      , "lk_nat_pow", "lk_nat_shl", "lk_nat_shr"
      , "lk_nat_bitwise_slow", "lk_nat_land", "lk_nat_lor", "lk_nat_lxor"
      , "lk_expr_to_nat_val", "lk_nat_lit_to_ctor", "lk_reduce_nat_binop"
      , "lk_tc_is_constructor_app" ] := rfl
  rw [hEq]; decide

private theorem sat_append_split_r {Γ : Env} {s1 s2 : List SpecEntry}
    (h : Γ.Sat (s1 ++ s2)) : Γ.Sat s1 ∧ Γ.Sat s2 :=
  ⟨fun e he => h e (List.mem_append_left s2 he),
   fun e he => h e (List.mem_append_right s1 he)⟩

private theorem has_of_sat_mem_r {Γ : Env} {tbl : List SpecEntry} (hSat : Γ.Sat tbl)
    {nm : Sym} {as bs : List Ty} {S : Spec as bs}
    (hmem : ⟨nm, as, bs, S, false⟩ ∈ tbl) : Γ.Has nm S :=
  Env.Sat.has_of_noExit_false hSat hmem rfl

local macro "mem_spec_r" tbl:ident : tactic =>
  `(tactic| (dsimp only [$tbl:ident]
             repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))

private theorem lkSfEnvFindRtLocalSpec_mono_r : SpecMono lkSfEnvFindRtLocalSpec := by
  rintro ⟨rt, pool, envP, nm, ⟨⟩⟩ m Q1 Q2 _ _ h himp
  dsimp only [lkSfEnvFindRtLocalSpec, lkSfEnvFindLocalSpec] at h ⊢
  by_cases h0 : envP = 0#64 ∨ nm = 0#64
  · rw [ite_eq_left h0] at h ⊢; exact himp _ _ h
  · rw [ite_eq_right h0] at h ⊢
    rcases h with ⟨es, cap, R1, hm1, hbr⟩; refine ⟨es, cap, R1, hm1, ?_⟩
    by_cases hne : cap ≠ 0#64 ∧ es ≠ 0#64
    · rw [ite_eq_left hne] at hbr ⊢
      rcases hbr with ⟨slots, kns, qnm, Rs, h1, h2, h3, h4, h5, h6, hQ⟩
      refine ⟨slots, kns, qnm, Rs, h1, h2, h3, h4, h5, h6, ?_⟩
      cases hfl : lkEnvFindSlot slots kns qnm.hash qnm (cap - 1#64)
          (qnm.hash &&& (cap - 1#64)) cap.toNat <;> (rw [hfl] at hQ; exact himp _ _ hQ)
    · rw [ite_eq_right hne] at hbr ⊢; exact himp _ _ hbr

private theorem sfLowerExtraSpecs_nodup_r (Ψ : CodeSpecEnv) :
    ((sfLowerExtraSpecs Ψ).map SpecEntry.name).Nodup := by
  have hEq : (sfLowerExtraSpecs Ψ).map SpecEntry.name =
      [ "lk_drop_children", "lk_dec"
      , "lk_lit_mk_nat", "lk_expr_mk_lit", "lk_name_mk_str", "lk_expr_mk_const", "lk_expr_mk_app"
      , "lk_list_cons", "lk_mk_const_str1", "lk_mk_const_str2", "lk_level_mk_succ"
      , "lk_expr_mk_sort", "lk_nat_sub", "lk_expr_instantiate_lparams", "lk_expr_eq_core"
      , "lk_expr_eqv", "lk_hmap_insert", "lk_level_check_with_vis", "lk_level_check_structural"
      , "lk_str_lit_to_ctor", "lk_expr_map_find", "lk_expr_map_insert"
      , "lk_expr_pset_contains_ordered", "lk_expr_pset_contains", "lk_expr_pset_insert"
      , "lk_lit_type", "lk_is_str_oflist_app"
      , "lk_lctx_find_decl", "lk_lctx_find_decl_fvar"
      , "lk_lctx_is_let_fvar", "lk_lctx_get_let_value", "lk_lctx_whnf_fvar"
      , "lk_sf_env_is_quot_init", "lk_sf_env_find_local", "lk_env_find_rt"
      , "lk_tc_check_level", "lk_tc_is_nat_succ", "lk_tc_is_delta", "lk_apply_rev_args"
      , "lk_tc_unfold_definition_core", "lk_tc_unfold_definition"
      , "lk_sf_tc_unfold_app_spine"
      , "lk_cpp0_try_reduce_accel", "lk_cpp0_try_reduce_accel_gated", "lk_tc_accel_dispatch"
      , "lk_sf_tc_unfold_definition" ] := rfl
  rw [hEq]; decide

private theorem lkTcStateFullCertSpecs_nodup_r :
    (lkTcStateFullCertSpecs.map SpecEntry.name).Nodup :=
  nodup_of_checkAcyclicTrie lkTcStateFullCertMod_checkAcyclicTrie
    (by have h := congrArg (List.map Prod.fst) lkTcStateFullCertSpecs_sigs
        simpa only [List.map_map, Function.comp_def, SpecEntry.sig, Fn.sig] using h)

private theorem lkUnivRtCoreSpecs_nodup_r : (lkUnivRtCoreSpecsTable.map SpecEntry.name).Nodup := by
  have h2 : (lkUnivRtCoreExtraSpecs.map SpecEntry.name).Nodup := by decide
  have hdisj : ∀ nm ∈ lkUnivRtCoreExtraSpecs.map SpecEntry.name,
      nm ∉ lkCoreFullCertSpecs.map SpecEntry.name := by
    have hEq : lkCoreFullCertSpecs.map SpecEntry.name = lkCoreFullCertMod.fns.map Fn.name := by
      have h := congrArg (List.map Prod.fst) lkCoreFullCertSpecs_sigs
      simpa only [List.map_map, Function.comp_def, SpecEntry.sig, Fn.sig] using h
    rw [hEq]; intro nm hnm hmem
    have hchk : (lkCoreFullCertMod.fns.any fun f =>
        f.name == "lk_nat_size_in_bytes" || f.name == "lk_nat_to_u64_sat") = false := by
      t_kernel_rfl
    have hnot := List.any_eq_false.mp hchk
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hmem
    simp only [lkUnivRtCoreExtraSpecs, List.map_cons, List.map_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hnm
    have hf0 := hnot f hf
    rcases hnm with hEq | hEq <;> simp [hEq] at hf0
  rw [lkUnivRtCoreSpecsTable, List.map_append]
  exact List.nodup_append.mpr
    ⟨lkCoreFullCertSpecs_nodup, h2, fun a ha b hb hab => hdisj b hb (hab ▸ ha)⟩

private theorem sfAlgNatRecExtraSpecs_tableImplRoInd (ro : RoState) (Ψ : CodeSpecEnv) :
    TableImplRoInd ro (sfAlgNatRecCompiledEnv Ψ) Ψ sfAlgNatRecExtraFns sfAlgNatRecExtraSpecs := by
  let Γ := sfAlgNatRecCompiledEnv Ψ
  have hLUni : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs},
      (sfUnifiedCompiledEnv Ψ).Has nm S → Γ.Has nm S :=
    fun h xs m Q X hs => Or.inl (h xs m Q X hs)
  have hLLow : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs},
      (sfLowerCompiledEnv Ψ).Has nm S → Γ.Has nm S :=
    fun h => hLUni (fun xs m Q X hs => Or.inl (h xs m Q X hs))
  have hLCore : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs},
      lkUnivRtCoreEnv.Has nm S → Γ.Has nm S :=
    fun h => hLLow (fun xs m Q X hs => Or.inl (Or.inl (Or.inl (h xs m Q X hs))))
  have hLRt : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs},
      lkRuntimeCertEnv.Has nm S → Γ.Has nm S :=
    fun h => hLLow (fun xs m Q X hs => Or.inl (Or.inl (Or.inr (h xs m Q X hs))))
  have hLTc : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs},
      lkTcStateFullCertEnv.Has nm S → Γ.Has nm S :=
    fun h => hLLow (fun xs m Q X hs => Or.inl (Or.inr (h xs m Q X hs)))
  have hLExLow : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs},
      (Env.ofTable (sfLowerExtraSpecs Ψ)).Has nm S → Γ.Has nm S :=
    fun h => hLLow (fun xs m Q X hs => Or.inr (h xs m Q X hs))
  have hLExA : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs},
      (Env.ofTable sfAlgNatRecExtraSpecs).Has nm S → Γ.Has nm S :=
    fun h xs m Q X hs => Or.inr (h xs m Q X hs)
  have hSatCoreAll : lkUnivRtCoreEnv.Sat lkUnivRtCoreSpecsTable :=
    Env.Sat.ofTable_self lkUnivRtCoreSpecs_nodup_r
  obtain ⟨hsatFull, _⟩ := sat_append_split_r hSatCoreAll
  obtain ⟨hF0, _⟩ := sat_append_split_r hsatFull
  obtain ⟨hF1, _⟩ := sat_append_split_r hF0
  obtain ⟨hF2, _⟩ := sat_append_split_r hF1
  obtain ⟨hsatCore, _⟩ := sat_append_split_r hF2
  obtain ⟨hC0, _⟩ := sat_append_split_r hsatCore
  obtain ⟨hC1, _⟩ := sat_append_split_r hC0
  obtain ⟨hC2, hsatNl⟩ := sat_append_split_r hC1
  obtain ⟨hsatMh, _⟩ := sat_append_split_r hC2
  have hSatRtAll : lkRuntimeCertEnv.Sat lkRuntimeCertSpecs :=
    Env.Sat.ofTable_self lkRuntimeCertSpecs_nodup
  obtain ⟨hR0, _⟩ := sat_append_split_r hSatRtAll
  obtain ⟨hR1, hsatMpz⟩ := sat_append_split_r hR0
  obtain ⟨hR2, _⟩ := sat_append_split_r hR1
  obtain ⟨_, hsatBn⟩ := sat_append_split_r hR2
  have hSatTcAll : lkTcStateFullCertEnv.Sat lkTcStateFullCertSpecs :=
    Env.Sat.ofTable_self lkTcStateFullCertSpecs_nodup_r
  obtain ⟨hT0, _⟩ := sat_append_split_r hSatTcAll
  obtain ⟨hT1, hsatHlp⟩ := sat_append_split_r hT0
  obtain ⟨hT2, _⟩ := sat_append_split_r hT1
  obtain ⟨hsatEnv, _⟩ := sat_append_split_r hT2
  obtain ⟨hE0, _⟩ := sat_append_split_r hsatEnv
  obtain ⟨hE1, _⟩ := sat_append_split_r hE0
  obtain ⟨hE2, _⟩ := sat_append_split_r hE1
  obtain ⟨_, hsatDecl⟩ := sat_append_split_r hE2
  have hSatExLow : (Env.ofTable (sfLowerExtraSpecs Ψ)).Sat (sfLowerExtraSpecs Ψ) :=
    Env.Sat.ofTable_self (sfLowerExtraSpecs_nodup_r Ψ)
  have hSatExA : (Env.ofTable sfAlgNatRecExtraSpecs).Sat sfAlgNatRecExtraSpecs :=
    Env.Sat.ofTable_self sfAlgNatRecExtraSpecs_nodup
  -- MultiHeap + Core + Runtime + Decl + Lower callees
  have hMalloc : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec := hLCore (has_of_sat_mem_r hsatMh (by
    dsimp only [multiHeapSpecs]; apply List.mem_append_right; mem_spec_r mheapSpecs))
  have hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec := hLCore (has_of_sat_mem_r hsatMh (by
    dsimp only [multiHeapSpecs]; apply List.mem_append_right; mem_spec_r mheapSpecs))
  have hTag : Γ.Has "lk_obj_tag" lkObjTagSpec := hLCore lkUnivRtCoreEnv_specs.tag_has
  have hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec := hLCore lkUnivRtCoreEnv_specs.ctorGet_has
  have hGetAppFn : Γ.Has "lk_expr_get_app_fn" lkExprGetAppFnSpec :=
    hLCore lkUnivRtCoreEnv_specs.getAppFn_has
  have hNil : Γ.Has "lk_list_nil" lkListNilSpec :=
    hLCore (has_of_sat_mem_r hsatNl (by mem_spec_r lkCoreNameLevelSpecs))
  have hTrim : Γ.Has "bn_trim" bnTrimSpec :=
    hLRt (has_of_sat_mem_r hsatBn (by mem_spec_r lkBnCertSpecs))
  have hCopy : Γ.Has "bn_copy" bnCopySpec :=
    hLRt (has_of_sat_mem_r hsatBn (by mem_spec_r lkBnCertSpecs))
  have hZero : Γ.Has "bn_zero" bnZeroSpec :=
    hLRt (has_of_sat_mem_r hsatBn (by mem_spec_r lkBnCertSpecs))
  have hSubBn : Γ.Has "bn_sub" bnSubSpec :=
    hLRt (has_of_sat_mem_r hsatBn (by mem_spec_r lkBnCertSpecs))
  have hDivModBn : Γ.Has "bn_divmod" bnDivModSpec :=
    hLRt (has_of_sat_mem_r hsatBn (by mem_spec_r lkBnCertSpecs))
  have hShlBn : Γ.Has "bn_shl" bnShlSpec :=
    hLRt (has_of_sat_mem_r hsatBn (by mem_spec_r lkBnCertSpecs))
  have hShrBn : Γ.Has "bn_shr" bnShrSpec :=
    hLRt (has_of_sat_mem_r hsatBn (by mem_spec_r lkBnCertSpecs))
  have hFinish : Γ.Has "lk_finish_mpz_limbs" lkFinishMpzLimbsSpec :=
    hLRt (has_of_sat_mem_r hsatMpz (by mem_spec_r lkMpzCertSpecs))
  have hAllocLimbs : Γ.Has "lk_alloc_mpz_limbs" lkAllocMpzLimbsSpec :=
    hLRt (has_of_sat_mem_r hsatMpz (by mem_spec_r lkMpzCertSpecs))
  have hAllocU64 : Γ.Has "lk_alloc_mpz_u64" lkAllocMpzU64Spec :=
    hLRt (has_of_sat_mem_r hsatMpz (by mem_spec_r lkMpzCertSpecs))
  have hBeq : Γ.Has "lk_nat_beq" lkNatBeqSpec :=
    hLRt (has_of_sat_mem_r hsatMpz (by mem_spec_r lkMpzCertSpecs))
  have hBle : Γ.Has "lk_nat_ble" lkNatBleSpec :=
    hLRt (has_of_sat_mem_r hsatMpz (by mem_spec_r lkMpzCertSpecs))
  have hMul : Γ.Has "lk_nat_mul" lkNatMulSpec :=
    hLRt (has_of_sat_mem_r hsatMpz (by mem_spec_r lkMpzCertSpecs))
  have hNameNatOp : Γ.Has "lk_name_is_nat_op" lkNameIsNatOpSpec :=
    hLTc (has_of_sat_mem_r hsatHlp (by mem_spec_r lkTcExtraHelpersSpecs))
  have hIsCtor : Γ.Has "lk_cinfo_is_ctor" (lkCinfoIsKindSpec 6#32) :=
    hLTc (has_of_sat_mem_r hsatDecl (by mem_spec_r lkEnvDeclFullSpecs))
  have hDecExt : Γ.Has "lk_dec" lkDecExtCoreSpec :=
    hLExLow (has_of_sat_mem_r hSatExLow (by mem_spec_r sfLowerExtraSpecs))
  have hLitNatExt : Γ.Has "lk_lit_mk_nat" (lkLitMkExtSpec 0) :=
    hLExLow (has_of_sat_mem_r hSatExLow (by mem_spec_r sfLowerExtraSpecs))
  have hMkLitExt : Γ.Has "lk_expr_mk_lit" lkExprMkLitExtSpec :=
    hLExLow (has_of_sat_mem_r hSatExLow (by mem_spec_r sfLowerExtraSpecs))
  have hMkAppExt : Γ.Has "lk_expr_mk_app" lkExprMkAppExtSpec :=
    hLExLow (has_of_sat_mem_r hSatExLow (by mem_spec_r sfLowerExtraSpecs))
  have hMkC2Ext : Γ.Has "lk_mk_const_str2" lkMkConstStr2ExtSpec :=
    hLExLow (has_of_sat_mem_r hSatExLow (by mem_spec_r sfLowerExtraSpecs))
  have hFindRt : Γ.Has "lk_env_find_rt" lkSfEnvFindRtLocalSpec :=
    hLExLow (has_of_sat_mem_r hSatExLow (by mem_spec_r sfLowerExtraSpecs))
  -- Self-table callees from `sfAlgNatRecExtraSpecs`
  have hBwFull : Γ.Has "bn_bitwise" bnBitwiseFullSpec :=
    hLExA (has_of_sat_mem_r hSatExA (by mem_spec_r sfAlgNatRecExtraSpecs))
  have hAddU64 : Γ.Has "lk_mpz_add_u64" lkMpzAddU64ViewSpec :=
    hLExA (has_of_sat_mem_r hSatExA (by mem_spec_r sfAlgNatRecExtraSpecs))
  have hAddMpz : Γ.Has "lk_mpz_add_mpz" lkMpzAddMpzViewSpec :=
    hLExA (has_of_sat_mem_r hSatExA (by mem_spec_r sfAlgNatRecExtraSpecs))
  have hAddV : Γ.Has "lk_nat_add" lkNatAddViewSpec :=
    hLExA (has_of_sat_mem_r hSatExA (by mem_spec_r sfAlgNatRecExtraSpecs))
  have hSubV : Γ.Has "lk_nat_sub" lkNatSubViewSpec :=
    hLExA (has_of_sat_mem_r hSatExA (by mem_spec_r sfAlgNatRecExtraSpecs))
  have hDivModV : Γ.Has "lk_nat_divmod" lkNatDivModViewSpec :=
    hLExA (has_of_sat_mem_r hSatExA (by mem_spec_r sfAlgNatRecExtraSpecs))
  have hDivV : Γ.Has "lk_nat_div" lkNatDivViewSpec :=
    hLExA (has_of_sat_mem_r hSatExA (by mem_spec_r sfAlgNatRecExtraSpecs))
  have hModV : Γ.Has "lk_nat_mod" lkNatModViewSpec :=
    hLExA (has_of_sat_mem_r hSatExA (by mem_spec_r sfAlgNatRecExtraSpecs))
  have hGcdV : Γ.Has "lk_nat_gcd" lkNatGcdViewSpec :=
    hLExA (has_of_sat_mem_r hSatExA (by mem_spec_r sfAlgNatRecExtraSpecs))
  have hPowV : Γ.Has "lk_nat_pow" lkNatPowTwoZoneExtSpec :=
    hLExA (has_of_sat_mem_r hSatExA (by mem_spec_r sfAlgNatRecExtraSpecs))
  have hShlV : Γ.Has "lk_nat_shl" lkNatShlViewSpec :=
    hLExA (has_of_sat_mem_r hSatExA (by mem_spec_r sfAlgNatRecExtraSpecs))
  have hShrV : Γ.Has "lk_nat_shr" lkNatShrViewSpec :=
    hLExA (has_of_sat_mem_r hSatExA (by mem_spec_r sfAlgNatRecExtraSpecs))
  have hBwSlow : Γ.Has "lk_nat_bitwise_slow" lkNatBitwiseSlowViewSpec :=
    hLExA (has_of_sat_mem_r hSatExA (by mem_spec_r sfAlgNatRecExtraSpecs))
  have hLandV : Γ.Has "lk_nat_land" lkNatLandViewSpec :=
    hLExA (has_of_sat_mem_r hSatExA (by mem_spec_r sfAlgNatRecExtraSpecs))
  have hLorV : Γ.Has "lk_nat_lor" lkNatLorViewSpec :=
    hLExA (has_of_sat_mem_r hSatExA (by mem_spec_r sfAlgNatRecExtraSpecs))
  have hLxorV : Γ.Has "lk_nat_lxor" lkNatLxorViewSpec :=
    hLExA (has_of_sat_mem_r hSatExA (by mem_spec_r sfAlgNatRecExtraSpecs))
  have hToNatV : Γ.Has "lk_expr_to_nat_val" lkExprToNatValLiveSpec :=
    hLExA (has_of_sat_mem_r hSatExA (by mem_spec_r sfAlgNatRecExtraSpecs))
  have wpRow : ∀ {f : Fn} {S : Spec f.as f.rs},
      (∀ xs m Q X, S xs m Q X → Func.wp Γ f.body xs m Q X) →
      (f.name = f.name ∧ ∃ (has : f.as = f.as) (hrs : f.rs = f.rs),
        ∀ xs m Q X, S xs m Q X → Func.wpRoInd ro Γ Ψ f.body (has ▸ xs) m
          (fun r m' => Q (hrs ▸ r) m') X) :=
    fun h => ⟨rfl, rfl, rfl, fun xs m Q X hs => func_wp_to_wpRoInd_r (h xs m Q X hs)⟩
  dsimp only [TableImplRoInd, sfAlgNatRecExtraFns, sfAlgNatRecExtraSpecs, SpecEntry.eff]
  refine ⟨wpRow (bn_bitwise_full_wp Γ hTrim),
    wpRow (lk_mpz_add_u64_view_wp Γ hMalloc hFinish),
    wpRow (lk_mpz_add_mpz_view_wp Γ hMalloc hFinish),
    wpRow (lk_nat_succ_view_wp Γ hAllocU64 hAddU64),
    wpRow (lk_nat_add_view_wp Γ hAllocU64 hAddU64 hAddMpz),
    wpRow (lk_nat_sub_view_wp Γ hBle hMalloc hSubBn hFinish),
    wpRow (lk_nat_divmod_view_wp Γ hAllocLimbs hBeq hBle hMalloc hFree hDivModBn hFinish),
    wpRow (lk_nat_div_view_wp Γ hDivModV),
    wpRow (lk_nat_mod_view_wp Γ hDivModV),
    wpRow (lk_nat_gcd_view_wp Γ hAllocLimbs hBeq hMalloc hFree hCopy hDivModBn hTrim hFinish),
    wpRow (lk_nat_pow_twoZoneExt_wp Γ hAllocLimbs hMul hDecExt),
    wpRow (lk_nat_shl_view_wp Γ hMalloc hZero hShlBn hFinish),
    wpRow (lk_nat_shr_view_wp Γ hMalloc hShrBn hFinish),
    wpRow (lk_nat_bitwise_slow_view_wp Γ hMalloc hBwFull hFinish),
    wpRow (lk_nat_land_view_wp Γ hBwSlow),
    wpRow (lk_nat_lor_view_wp Γ hBwSlow),
    wpRow (lk_nat_lxor_view_wp Γ hBwSlow),
    wpRow (lk_expr_to_nat_val_live_wp Γ hTag hGet hNameNatOp),
    wpRow (lk_nat_lit_to_ctor_live_wp Γ hToNatV hNil hMkC2Ext hSubV hLitNatExt hMkLitExt hDecExt
      hMkAppExt),
    wpRow (lk_reduce_nat_binop_live_wp Γ hBeq hBle hNil hMkC2Ext hAddV hSubV hMul hDivV hModV
      hGcdV hPowV hLandV hLorV hLxorV hShlV hShrV hLitNatExt hMkLitExt),
    wpRow (lk_tc_is_constructor_app_wp Γ lkSfEnvFindRtLocalSpec lkSfEnvFindRtLocalSpec_mono_r
      hGetAppFn hTag hGet hFindRt hIsCtor),
    trivial⟩

public section

/-- **Closed Zero-Mock Compiled Soundness (`sfAlgNatRecCompiledEnv_sound`)**: EVERY call accepted
by `sfAlgNatRecCompiledEnv Ψ` is implemented by a real compiled function `f` (in
`sfLowerCompiledMod.fns` OR `sfAlgNatRecExtraFns ⊆ lkSfFullMod.fns`) whose `.body` satisfies
`Func.wpRoInd ro (sfAlgNatRecCompiledEnv Ψ) Ψ` (`0` mocks, `0` externs, `0` `Env.override`!). -/
theorem sfAlgNatRecCompiledEnv_sound (ro : RoState) (Ψ : CodeSpecEnv)
    (hΨM : ∀ p as bs, SpecMono (Ψ p as bs)) :
    ∀ nm as bs xs m Q X,
      sfAlgNatRecCompiledEnv Ψ nm as bs xs m Q X →
      ∃ f, (f ∈ sfLowerCompiledMod.fns ∨ f ∈ sfAlgNatRecExtraFns) ∧
        f.name = nm ∧ ∃ (has : f.as = as) (hrs : f.rs = bs),
          Func.wpRoInd ro (sfAlgNatRecCompiledEnv Ψ) Ψ f.body
            (has ▸ xs) m (fun r m' => Q (hrs ▸ r) m') X := by
  intro nm as bs xs m Q X h
  rcases h with hUni | hEx
  · obtain ⟨f, hf, hfn, has, hrs, hwp⟩ :=
      sfUnifiedCompiledEnv_sound ro Ψ hΨM nm as bs xs m Q X hUni
    exact ⟨f, Or.inl hf, hfn, has, hrs,
      wpRoInd_conseq ⟨⟨fun _ _ h => h, fun _ _ h => h⟩, fun _ _ h => h⟩
        (fun _ _ _ _ _ _ _ hg => Or.inl hg) (fun _ _ _ _ _ _ _ hp => hp)
        (fun _ _ hq => hq) (fun _ _ _ _ hx => hx) _ m hwp⟩
  · obtain ⟨f, hf, hfn, has, hrs, hwp⟩ :=
      envOfTable_impl_sound_r (sfAlgNatRecExtraSpecs_tableImplRoInd ro Ψ) nm as bs xs m Q X hEx
    exact ⟨f, Or.inr hf, hfn, has, hrs, hwp⟩

/-- **Zero-Mock Compiled `SfAlgNatRecCalleeEnv` Discharge**: discharges `SfUnifiedCompiledCalleeEnv`
AND ALL `7` Wave-E3 target specifications directly on `sfAlgNatRecCompiledEnv Ψ`! -/
theorem sfAlgNatRecCalleeEnv_compiled (Ψ : CodeSpecEnv) :
    SfAlgNatRecCalleeEnv (sfAlgNatRecCompiledEnv Ψ) Ψ := by
  have hLUni : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs},
      (sfUnifiedCompiledEnv Ψ).Has nm S → (sfAlgNatRecCompiledEnv Ψ).Has nm S :=
    fun h xs m Q X hs => Or.inl (h xs m Q X hs)
  have hLTc : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs},
      lkTcStateFullCertEnv.Has nm S → (sfAlgNatRecCompiledEnv Ψ).Has nm S :=
    fun h => hLUni (fun xs m Q X hs => Or.inl (Or.inl (Or.inr (h xs m Q X hs))))
  have hLExA : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs},
      (Env.ofTable sfAlgNatRecExtraSpecs).Has nm S → (sfAlgNatRecCompiledEnv Ψ).Has nm S :=
    fun h xs m Q X hs => Or.inr (h xs m Q X hs)
  have hSatTcAll : lkTcStateFullCertEnv.Sat lkTcStateFullCertSpecs :=
    Env.Sat.ofTable_self lkTcStateFullCertSpecs_nodup_r
  obtain ⟨_, hsatSt⟩ := sat_append_split_r hSatTcAll
  have hSatExA : (Env.ofTable sfAlgNatRecExtraSpecs).Sat sfAlgNatRecExtraSpecs :=
    Env.Sat.ofTable_self sfAlgNatRecExtraSpecs_nodup
  have hU0 := sfUnifiedCompiledCalleeEnv_compiled Ψ
  exact
    { hUnified :=
        { hRtCore :=
            { inc_has := hLUni hU0.hRtCore.inc_has, dec_has := hLUni hU0.hRtCore.dec_has
              tag_has := hLUni hU0.hRtCore.tag_has, ctorGet_has := hLUni hU0.hRtCore.ctorGet_has
              natSizeInBytes_has := hLUni hU0.hRtCore.natSizeInBytes_has
              hasLooseBvars_has := hLUni hU0.hRtCore.hasLooseBvars_has
              hasFvar_has := hLUni hU0.hRtCore.hasFvar_has
              getAppFn_has := hLUni hU0.hRtCore.getAppFn_has
              normZero_has := hLUni hU0.hRtCore.normZero_has
              levelEquiv_has := hLUni hU0.hRtCore.levelEquiv_has
              levelEq_has := hLUni hU0.hRtCore.levelEq_has
              levelMkSucc_has := hLUni hU0.hRtCore.levelMkSucc_has
              exprMkSort_has := hLUni hU0.hRtCore.exprMkSort_has
              exprEqv_has := hLUni hU0.hRtCore.exprEqv_has
              litEq_has := hLUni hU0.hRtCore.litEq_has
              litType_has := hLUni hU0.hRtCore.litType_has
              nameEq_has := hLUni hU0.hRtCore.nameEq_has
              stringEq_has := hLUni hU0.hRtCore.stringEq_has
              natBeq_has := hLUni hU0.hRtCore.natBeq_has
              natToU64Sat_has := hLUni hU0.hRtCore.natToU64Sat_has
              exprData_has := hLUni hU0.hRtCore.exprData_has
              exprBinderInfo_has := hLUni hU0.hRtCore.exprBinderInfo_has
              exprGetAppNumArgs_has := hLUni hU0.hRtCore.exprGetAppNumArgs_has
              listHead_has := hLUni hU0.hRtCore.listHead_has
              listTail_has := hLUni hU0.hRtCore.listTail_has
              box_has := hLUni hU0.hRtCore.box_has }
          hLower :=
            { hSetErr := hLUni hU0.hLower.hSetErr, hSyncEnv := hLUni hU0.hLower.hSyncEnv
              hIsEager := hLUni hU0.hLower.hIsEager, hToProj := hLUni hU0.hLower.hToProj
              hChkNat := hLUni hU0.hLower.hChkNat, hChkLvl := hLUni hU0.hLower.hChkLvl
              hBoolT := hLUni hU0.hLower.hBoolT, hNatZ := hLUni hU0.hLower.hNatZ
              hNatS := hLUni hU0.hLower.hNatS, hUnfold := hLUni hU0.hLower.hUnfold
              hSfUnfold := hLUni hU0.hLower.hSfUnfold, hQuot := hLUni hU0.hLower.hQuot
              hSfQuot := hLUni hU0.hLower.hSfQuot, hStrOfList := hLUni hU0.hLower.hStrOfList
              hStrToCtor := hLUni hU0.hLower.hStrToCtor, hLitTy := hLUni hU0.hLower.hLitTy
              hMapIns := hLUni hU0.hLower.hMapIns, hMapFind := hLUni hU0.hLower.hMapFind
              hPsetIns := hLUni hU0.hLower.hPsetIns, hPsetCont := hLUni hU0.hLower.hPsetCont
              hIsLet := hLUni hU0.hLower.hIsLet, hFindFvar := hLUni hU0.hLower.hFindFvar
              hCtorGet := hLUni hU0.hLower.hCtorGet, hWhnfFvar := hLUni hU0.hLower.hWhnfFvar
              hAccel := hLUni hU0.hLower.hAccel }
          hDecExt := hLUni hU0.hDecExt, hLvlMkSuccExt := hLUni hU0.hLvlMkSuccExt
          hMkSortExt := hLUni hU0.hMkSortExt, hExprEqvHeap := hLUni hU0.hExprEqvHeap
          hNatSubRc := hLUni hU0.hNatSubRc, hNatSuccRc := hLUni hU0.hNatSuccRc
          hMapRehRc := hLUni hU0.hMapRehRc, hMapInsRc := hLUni hU0.hMapInsRc
          hMapFindRc := hLUni hU0.hMapFindRc, hPsetContRc := hLUni hU0.hPsetContRc
          hPsetInsRc := hLUni hU0.hPsetInsRc, hUnfoldPlainRc := hLUni hU0.hUnfoldPlainRc
          hSfUnfoldRc := hLUni hU0.hSfUnfoldRc }
      hNatSucc := hLExA (has_of_sat_mem_r hSatExA (by mem_spec_r sfAlgNatRecExtraSpecs))
      hExprToNatVal := hLExA (has_of_sat_mem_r hSatExA (by mem_spec_r sfAlgNatRecExtraSpecs))
      hNatLitToCtor := hLExA (has_of_sat_mem_r hSatExA (by mem_spec_r sfAlgNatRecExtraSpecs))
      hReduceNatBinop := hLExA (has_of_sat_mem_r hSatExA (by mem_spec_r sfAlgNatRecExtraSpecs))
      hGetRecRuleFor := hLTc (has_of_sat_mem_r hsatSt (by mem_spec_r lkTcStateClosedSpecs))
      hIsCtorApp := hLExA (has_of_sat_mem_r hSatExA (by mem_spec_r sfAlgNatRecExtraSpecs))
      hIsQuotName := hLTc (has_of_sat_mem_r hsatSt (by mem_spec_r lkTcStateClosedSpecs)) }

end

/-! ## 4. Private Concrete `3`-Object Heap Witness (`pSort`, `pCv`, `pRv`) -/

private theorem at_append_sep_r {P Q : Mem 64 → Prop} {bs1 bs2 : List UInt8}
    {p q : BitVec 64} {n1 n2 : Nat}
    (h1len : bs1.length = n1) (h2len : bs2.length = n2)
    (hle : n1 + n2 ≤ 2 ^ 64) (hq : p + BitVec.ofNat 64 n1 = q)
    (h1 : P (bs1.At p)) (h2 : Q (bs2.At q)) :
    (P ⋆ Q) ((bs1 ++ bs2).At p) := by
  have hlen : bs1.length + bs2.length ≤ 2 ^ 64 := by omega
  rw [← hq, ← h1len] at h2
  rw [List.At_append bs1 bs2 p hlen]
  exact sep_iff.mpr ⟨bs1.At p, bs2.At (p + BitVec.ofNat 64 bs1.length), rfl,
    List.disjoint_At_append bs1 bs2 p hlen, h1, h2⟩

private theorem i32_pair_at_r (p : BitVec 64) (a b : BitVec 32) :
    (cell (t := i32) p a ⋆ cell (t := i32) (p + 4#64) b) ((bytesOf (t := i32) [a, b]).At p) := by
  have h := array_bytes (t := i32) p [a, b] (by simp [Ty.bytes, Ty.size])
  rw [array_cons, array_cons, array_nil, sep_emp] at h; exact h

private theorem array64_2_r (p a b : BitVec 64) :
    (cell64 p a ⋆ cell64 (p + 8#64) b) ((bytes64 [a, b]).At p) := by
  have h := array64_bytes p [a, b] (by simp)
  rw [array64_cons, array64_cons, array64_nil, sep_emp] at h; exact h

private theorem array64_3_r (p a b c : BitVec 64) :
    (cell64 p a ⋆ cell64 (p + 8#64) b ⋆ cell64 (p + 16#64) c) ((bytes64 [a, b, c]).At p) := by
  have h := array64_bytes p [a, b, c] (by simp)
  rw [array64_cons, array64_cons, array64_cons, array64_nil, sep_emp] at h
  change (cell64 p a ⋆ (cell64 (p + 8#64) b ⋆ cell64 (p + 8#64 + 8#64) c)) _ at h
  rw [show p + 8#64 + 8#64 = p + 16#64 by rw [BitVec.add_assoc]; rfl] at h; fperm h

private theorem array64_4_r (p a b c d : BitVec 64) :
    (cell64 p a ⋆ cell64 (p + 8#64) b ⋆ cell64 (p + 16#64) c ⋆ cell64 (p + 24#64) d)
      ((bytes64 [a, b, c, d]).At p) := by
  have h := array64_bytes p [a, b, c, d] (by simp)
  rw [array64_cons, array64_cons, array64_cons, array64_cons, array64_nil, sep_emp] at h
  change (cell64 p a ⋆ (cell64 (p + 8#64) b ⋆
    (cell64 (p + 8#64 + 8#64) c ⋆ cell64 (p + 8#64 + 8#64 + 8#64) d))) _ at h
  rw [show p + 8#64 + 8#64 = p + 16#64 by rw [BitVec.add_assoc]; rfl,
    show p + 16#64 + 8#64 = p + 24#64 by rw [BitVec.add_assoc]; rfl] at h; fperm h

private theorem array64_5_r (p a b c d e : BitVec 64) :
    (cell64 p a ⋆ cell64 (p + 8#64) b ⋆ cell64 (p + 16#64) c ⋆
     cell64 (p + 24#64) d ⋆ cell64 (p + 32#64) e) ((bytes64 [a, b, c, d, e]).At p) := by
  have h := array64_bytes p [a, b, c, d, e] (by simp)
  rw [array64_cons, array64_cons, array64_cons, array64_cons, array64_cons, array64_nil,
    sep_emp] at h
  change (cell64 p a ⋆ (cell64 (p + 8#64) b ⋆ (cell64 (p + 8#64 + 8#64) c ⋆
    (cell64 (p + 8#64 + 8#64 + 8#64) d ⋆ cell64 (p + 8#64 + 8#64 + 8#64 + 8#64) e)))) _ at h
  rw [show p + 8#64 + 8#64 = p + 16#64 by rw [BitVec.add_assoc]; rfl,
    show p + 16#64 + 8#64 = p + 24#64 by rw [BitVec.add_assoc]; rfl,
    show p + 24#64 + 8#64 = p + 32#64 by rw [BitVec.add_assoc]; rfl] at h; fperm h

private theorem array64_6_r (p a b c d e f : BitVec 64) :
    (cell64 p a ⋆ cell64 (p + 8#64) b ⋆ cell64 (p + 16#64) c ⋆
     cell64 (p + 24#64) d ⋆ cell64 (p + 32#64) e ⋆ cell64 (p + 40#64) f)
      ((bytes64 [a, b, c, d, e, f]).At p) := by
  have h := array64_bytes p [a, b, c, d, e, f] (by simp)
  rw [array64_cons, array64_cons, array64_cons, array64_cons, array64_cons, array64_cons,
    array64_nil, sep_emp] at h
  change (cell64 p a ⋆ (cell64 (p + 8#64) b ⋆ (cell64 (p + 8#64 + 8#64) c ⋆
    (cell64 (p + 8#64 + 8#64 + 8#64) d ⋆ (cell64 (p + 8#64 + 8#64 + 8#64 + 8#64) e ⋆
     cell64 (p + 8#64 + 8#64 + 8#64 + 8#64 + 8#64) f))))) _ at h
  rw [show p + 8#64 + 8#64 = p + 16#64 by rw [BitVec.add_assoc]; rfl,
    show p + 16#64 + 8#64 = p + 24#64 by rw [BitVec.add_assoc]; rfl,
    show p + 24#64 + 8#64 = p + 32#64 by rw [BitVec.add_assoc]; rfl,
    show p + 32#64 + 8#64 = p + 40#64 by rw [BitVec.add_assoc]; rfl] at h; fperm h

private theorem region_replace_r {a : BitVec 64} {n : Nat} {P F : Mem 64 → Prop} {m : Mem 64}
    (hm : (region a n ⋆ F) m) (mNew : Mem 64) (hNew : P mNew) (hReg : region a n mNew) :
    ∃ m', (P ⋆ F) m' := by
  obtain ⟨m1, m2, _, hd, h1, h2⟩ := sep_iff.mp hm
  rcases h1 with ⟨bs1, hlen1, rfl⟩; rcases hReg with ⟨bs2, hlen2, rfl⟩
  have hdisj : (bs2.At a) ∩ m2 = ∅ := by
    apply Std.ExtHashMap.eq_empty_iff_forall_not_mem.mpr; intro k hk
    have hki := Std.ExtHashMap.mem_inter_iff.mp hk
    obtain ⟨i, hi, rfl⟩ := (mem_At_iff bs2 a k).mp hki.1
    exact (Std.ExtHashMap.eq_empty_iff_forall_not_mem.mp hd _)
      (Std.ExtHashMap.mem_inter_iff.mpr ⟨(mem_At_iff bs1 a _).mpr ⟨i, by omega, rfl⟩, hki.2⟩)
  exact ⟨bs2.At a ∪ m2, sep_iff.mpr ⟨bs2.At a, m2, rfl, hdisj, hNew, h2⟩⟩

private theorem region_to_mheapSlot_r (mh : BitVec 64) {m : Mem 64}
    (hm : region mh 1552 m) : mheapSlot mh m := by
  have h1 : region mh 1552 = (region mh 8 ⋆ region (mh + 8#64) 1544) :=
    (region_merge_eq (by decide) (by decide)).symm
  have h2 : region (mh + 8#64) 1544 = (region (mh + 8#64) 8 ⋆ region (mh + 8#64 + 8#64) 1536) :=
    (region_merge_eq (by decide) (by decide)).symm
  have h3 : region (mh + 16#64) 1536 =
      (region (mh + 16#64) 512 ⋆ region (mh + 16#64 + 512#64) 1024) :=
    (region_merge_eq (by decide) (by decide)).symm
  have h4 : region (mh + 528#64) 1024 =
      (region (mh + 528#64) 512 ⋆ region (mh + 528#64 + 512#64) 512) :=
    (region_merge_eq (by decide) (by decide)).symm
  have ha1 : mh + 8#64 + 8#64 = mh + 16#64 := by rw [BitVec.add_assoc]; rfl
  have ha2 : mh + 16#64 + 512#64 = mh + 528#64 := by rw [BitVec.add_assoc]; rfl
  have ha3 : mh + 528#64 + 512#64 = mh + 1040#64 := by rw [BitVec.add_assoc]; rfl
  rw [h1, h2, ha1, h3, ha2, h4, ha3] at hm
  rcases sep_iff.mp hm with ⟨m1, m2345, hu1, hd1, hm1, hm2345⟩
  rcases sep_iff.mp hm2345 with ⟨m2, m345, hu2, hd2, hm2, hm345⟩
  rcases sep_iff.mp hm345 with ⟨m3, m45, hu3, hd3, hm3, hm45⟩
  rcases sep_iff.mp hm45 with ⟨m4, m5, hu4, hd4, hm4, hm5⟩
  obtain ⟨nr, hnr⟩ := region_to_cell_bits (b := 8) hm1
  obtain ⟨act, hact⟩ := region_to_cell_bits (b := 8) hm2
  obtain ⟨hs, hhs, hmh⟩ := region_to_array64 64 (by decide) hm3
  obtain ⟨bs, hbs, hmb⟩ := region_to_array64 64 (by decide) hm4
  obtain ⟨es, hes, hme⟩ := region_to_array64 64 (by decide) hm5
  refine ⟨nr, act, hs, bs, es, hhs, hbs, hes, ?_⟩
  have hall : (cell64 mh nr ⋆ (cell64 (mh + 8#64) act ⋆
      (array64 (mh + 16#64) hs ⋆ (array64 (mh + 528#64) bs ⋆ array64 (mh + 1040#64) es)))) m :=
    sep_iff.mpr ⟨m1, m2345, hu1, hd1, hnr,
      sep_iff.mpr ⟨m2, m345, hu2, hd2, hact,
        sep_iff.mpr ⟨m3, m45, hu3, hd3, hmh,
          sep_iff.mpr ⟨m4, m5, hu4, hd4, hmb, hme⟩⟩⟩⟩
  fperm hall

private theorem mheap_run_step_r {fn : Fn} (hfn : fn ∈ c0MultiHeapMod.fns)
    {xs : Tup Val fn.as} {m : Mem 64} {Q : Post fn.rs}
    (hspec : c0MultiHeapEnv fn.name fn.as fn.rs xs m Q (fun _ _ _ _ => False)) :
    ∃ r m', Q r m' := by
  haveI : ModuleNoStackAlloc c0MultiHeapMod := ⟨by decide⟩
  have hsig : fn.sig ∈ c0MultiHeapMod.sigs := by
    simp only [Module.sigs, List.mem_append]; exact Or.inl (List.mem_map.mpr ⟨fn, hfn, rfl⟩)
  obtain ⟨_, _, _, res, _, hne, hok⟩ :=
    envTerminates_of_moduleOk c0MultiHeapMod_moduleOk rfl fn.name fn.as fn.rs xs m Q
      (fun _ _ _ _ => False) ⟨hsig, hspec⟩
  cases res with
  | outOfFuel => exact False.elim (hne rfl)
  | ub => exact False.elim hok
  | exit _ _ _ => exact False.elim hok
  | ok r m' => exact ⟨r, m', hok⟩

private theorem mem_c0Mheap_r {f : Fn} (hf : f ∈ c0_mheap_fns) : f ∈ c0MultiHeapMod.fns := by
  rw [c0MultiHeapMod_fns]; exact List.mem_append_right _ hf

private theorem wit_add_and_alloc_r (regs : List RegionEntry) {live : AllocMap}
    {F : Mem 64 → Prop} {base sz : BitVec 64} {m : Mem 64}
    (hlen : regs.length < mheapMaxRegions)
    (hbaseFit : base.toNat + 33500 < 2 ^ 64) (hpad0 : initPad base = 0)
    (hdisjR : ∀ r ∈ regs,
      base.toNat + 33500 ≤ r.base.toNat ∨ r.base.toNat + r.cap ≤ base.toNat)
    (hszPos : 0 < sz.toNat) (hszLe : sz.toNat ≤ 80)
    (hm : (MultiHeapInv sfuWitRt regs live ⋆ region base 33500 ⋆ F) m) :
    ∃ (p : BitVec 64) (regs' : List RegionEntry) (m' : Mem 64),
      p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ isTaggedScalar p = false ∧ live p = none ∧
      (∀ r ∈ regs', (r.base = base ∧ r.cap = 33500) ∨
        ∃ r0 ∈ regs, r.base = r0.base ∧ r.cap = r0.cap) ∧
      regs'.length = regs.length + 1 ∧
      (MultiHeapInv sfuWitRt regs' (live.insert p (allocCap sz.toNat)) ⋆
       region p (allocCap sz.toNat) ⋆ F) m' := by
  have hSat := c0MultiHeapEnv_sat.right
  have hcap33500 : (33500#64 : BitVec 64).toNat = 33500 := rfl
  let rNew : RegionEntry :=
    { h := base + BitVec.ofNat 64 (initPad base), base := base, cap := 33500
      live := AllocMap.empty }
  obtain ⟨⟨_, ⟨⟩⟩, m1, hm1⟩ := mheap_run_step_r (fn := c0_mheap_add_region)
    (mem_c0Mheap_r (by simp [c0_mheap_fns]))
    (has_c0_mheap_add_region hSat (sfuWitRt, base, 33500#64, ()) m
      (fun (ok1, ()) m1 => (MultiHeapInv sfuWitRt (regs ++ [rNew]) live ⋆ F) m1) _
      ⟨regs, live, F, by rw [hcap33500]; fperm hm, fun ok1 m1 hres => by
        rcases hres with ⟨_, hbad, _⟩ | ⟨_, _, _, _, _, _, hm1⟩
        · exfalso; rcases hbad with h1 | h2 | h3 | h4 | ⟨r, hr, hnd⟩
          · omega
          · exact absurd h2 (by decide)
          · rw [hcap33500] at h3; omega
          · rw [hcap33500, hpad0] at h4; unfold heapBytes pageStride at h4; omega
          · rw [hcap33500] at hnd; exact hnd (hdisjR r hr)
        · rw [hcap33500] at hm1; exact hm1⟩)
  obtain ⟨⟨p, ⟨⟩⟩, m2, hp0, hpAl, hpNone, regs', hgeom, hm2⟩ :=
    mheap_run_step_r (fn := c0_mheap_malloc) (mem_c0Mheap_r (by simp [c0_mheap_fns]))
      (has_c0_mheap_malloc hSat (sfuWitRt, sz, ()) m1
        (fun (p, ()) m2 => p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ live p = none ∧
          ∃ regs', SameRegionsGeom (regs ++ [rNew]) regs' ∧
            (MultiHeapInv sfuWitRt regs' (live.insert p (allocCap sz.toNat)) ⋆
             region p (allocCap sz.toNat) ⋆ F) m2) _
        ⟨regs ++ [rNew], live, F, hm1, fun p m2 hres => by
          rcases hres with ⟨_, hoom, _⟩ |
              ⟨regs', cap', hgeom, hp0, hpal, _, hcapAc, _, _, _, hnone, hm2⟩
          · exfalso
            have hrM : rNew ∈ regs ++ [rNew] := List.mem_append_right _ List.mem_cons_self
            exact not_mayOom_small_empty (by omega) (hoom rNew hrM)
          · subst hcapAc; exact ⟨hp0, hpal, hnone, regs', hgeom, hm2⟩⟩)
  have hpNs : isTaggedScalar p = false := by
    unfold isTaggedScalar; simp only [bne_eq_false_iff_eq]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.and_one_is_mod]
    change p.toNat % 2 = 0; omega
  have hlen' : regs'.length = regs.length + 1 := by
    have := hgeom.1; simp at this; omega
  have hmemR : ∀ r ∈ regs', (r.base = base ∧ r.cap = 33500) ∨
      ∃ r0 ∈ regs, r.base = r0.base ∧ r.cap = r0.cap := by
    intro r hr; obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
    have hi0 : i < (regs ++ [rNew]).length := by rw [← hgeom.1]; exact hi
    have hgi := hgeom.2 i hi0 hi
    have hmem0 := List.getElem_mem hi0
    rcases List.mem_append.mp hmem0 with hL | hR
    · exact Or.inr ⟨_, hL, hgi.2.1, hgi.2.2⟩
    · rw [List.mem_singleton] at hR
      exact Or.inl ⟨hgi.2.1.trans (by rw [hR]), hgi.2.2.trans (by rw [hR])⟩
  exact ⟨p, regs', m2, hp0, hpAl, hpNs, hpNone, hmemR, hlen', hm2⟩

private theorem wit_extract_3_blocks_r :
    ∃ (pSort pCv pRv : BitVec 64) (regs : List RegionEntry) (m : Mem 64),
      pSort ≠ 0#64 ∧ pSort.toNat % 16 = 0 ∧ isTaggedScalar pSort = false ∧
      pCv ≠ 0#64 ∧ pCv.toNat % 16 = 0 ∧ isTaggedScalar pCv = false ∧ pCv ≠ pSort ∧
      pRv ≠ 0#64 ∧ pRv.toNat % 16 = 0 ∧ isTaggedScalar pRv = false ∧
      pRv ≠ pSort ∧ pRv ≠ pCv ∧
      (MultiHeapInv sfuWitRt regs
        (((AllocMap.empty.insert pSort 32).insert pCv 32).insert pRv 80) ⋆
       region pSort 32 ⋆ region pCv 32 ⋆ region pRv 80 ⋆
       region (sfuWitRt + 1552#64) 496) m := by
  let slab0 : Mem 64 := (List.replicate 0x50000 0).At 0#64
  have h0 : region 0#64 0x50000 slab0 := ⟨List.replicate 0x50000 0, List.length_replicate, rfl⟩
  rw [show (0x50000 : Nat) = 0x10000 + (1552 + (496 + (63488 + (33500 + (32036 +
      (33500 + (32036 + (33500 + 32036)))))))) from rfl] at h0
  rw [region_split (by decide), region_split (by decide), region_split (by decide),
    region_split (by decide), region_split (by decide), region_split (by decide),
    region_split (by decide), region_split (by decide), region_split (by decide)] at h0
  have a1 : (0#64 : BitVec 64) + BitVec.ofNat 64 0x10000 = sfuWitRt := by decide
  have a2 : sfuWitRt + BitVec.ofNat 64 1552 + BitVec.ofNat 64 496 + BitVec.ofNat 64 63488 =
      0x20000#64 := by decide
  have a3 : 0x20000#64 + BitVec.ofNat 64 33500 + BitVec.ofNat 64 32036 = 0x30000#64 := by decide
  have a4 : 0x30000#64 + BitVec.ofNat 64 33500 + BitVec.ofNat 64 32036 = 0x40000#64 := by decide
  rw [a1, a2, a3, a4] at h0
  let Rsl : Mem 64 → Prop :=
    region 0#64 0x10000 ⋆ region (sfuWitRt + 1552#64 + 496#64) 63488 ⋆
    region (0x20000#64 + 33500#64) 32036 ⋆ region (0x30000#64 + 33500#64) 32036 ⋆
    region (0x40000#64 + 33500#64) 32036
  have hmInit0 : (mheapSlot sfuWitRt ⋆ (region (sfuWitRt + 1552#64) 496 ⋆
      region 0x20000#64 33500 ⋆ region 0x30000#64 33500 ⋆
      region 0x40000#64 33500 ⋆ Rsl)) slab0 := by
    dsimp only [Rsl]; sep_frame h0; exact fun _ => region_to_mheapSlot_r sfuWitRt
  have hSat := c0MultiHeapEnv_sat.right
  obtain ⟨_, m1, hm1⟩ := mheap_run_step_r (fn := c0_mheap_init)
    (mem_c0Mheap_r (by simp [c0_mheap_fns]))
    (has_c0_mheap_init hSat (sfuWitRt, ()) slab0
      (fun () m1 => (MultiHeapInv sfuWitRt [] AllocMap.empty ⋆
        (region (sfuWitRt + 1552#64) 496 ⋆ region 0x20000#64 33500 ⋆
         region 0x30000#64 33500 ⋆ region 0x40000#64 33500 ⋆ Rsl)) m1) _
      ⟨_, hmInit0, fun _ h => h⟩)
  obtain ⟨pSort, regs1, m2, hS0, hSal, hSns, _, hRm1, hRl1, hm2⟩ :=
    wit_add_and_alloc_r [] (base := 0x20000#64) (sz := 32#64)
      (F := region (sfuWitRt + 1552#64) 496 ⋆ region 0x30000#64 33500 ⋆
        region 0x40000#64 33500 ⋆ Rsl)
      (by decide) (by decide) (by decide) (fun _ h => by cases h) (by decide) (by decide)
      (by fperm hm1)
  have hac32 : allocCap (32#64 : BitVec 64).toNat = 32 := by decide
  rw [hac32] at hm2
  obtain ⟨pCv, regs2, m3, hC0, hCal, hCns, hCnone, hRm2, hRl2, hm3⟩ :=
    wit_add_and_alloc_r regs1 (base := 0x30000#64) (sz := 32#64)
      (F := region pSort 32 ⋆ region (sfuWitRt + 1552#64) 496 ⋆
        region 0x40000#64 33500 ⋆ Rsl)
      (by rw [hRl1]; decide) (by decide) (by decide)
      (fun r hr => by
        rcases hRm1 r hr with ⟨hb, hc⟩ | ⟨_, h, _⟩
        · right; rw [hb, hc]; decide
        · cases h)
      (by decide) (by decide) (by fperm hm2)
  rw [hac32] at hm3
  have hCS : pCv ≠ pSort := fun h => by subst h; simp [AllocMap.insert] at hCnone
  obtain ⟨pRv, regs3, m4, hR0, hRal, hRns, hRnone, _, _, hm4⟩ :=
    wit_add_and_alloc_r regs2 (base := 0x40000#64) (sz := 72#64)
      (F := region pCv 32 ⋆ region pSort 32 ⋆ region (sfuWitRt + 1552#64) 496 ⋆ Rsl)
      (by rw [hRl2, hRl1]; decide) (by decide) (by decide)
      (fun r hr => by
        rcases hRm2 r hr with ⟨hb, hc⟩ | ⟨r0, hr0, hb, hc⟩
        · right; rw [hb, hc]; decide
        · rcases hRm1 r0 hr0 with ⟨hb0, hc0⟩ | ⟨_, h, _⟩
          · right; rw [hb, hb0, hc, hc0]; decide
          · cases h)
      (by decide) (by decide) (by fperm hm3)
  have hac72 : allocCap (72#64 : BitVec 64).toNat = 80 := by decide
  rw [hac72] at hm4
  have hRC : pRv ≠ pCv := fun h => by subst h; simp [AllocMap.insert] at hRnone
  have hRS : pRv ≠ pSort := fun h => by
    subst h; simp only [AllocMap.insert, hRC, ↓reduceIte] at hRnone; cases hRnone
  obtain ⟨mKeep, _, _, _, hKeep, _⟩ := sep_iff.mp (by fperm hm4 :
    ((MultiHeapInv sfuWitRt regs3
        (((AllocMap.empty.insert pSort 32).insert pCv 32).insert pRv 80) ⋆
      region pSort 32 ⋆ region pCv 32 ⋆ region pRv 80 ⋆
      region (sfuWitRt + 1552#64) 496) ⋆ Rsl) m4)
  exact ⟨pSort, pCv, pRv, regs3, mKeep, hS0, hSal, hSns, hC0, hCal, hCns, hCS,
    hR0, hRal, hRns, hRS, hRC, hKeep⟩

private def witSortObj_r : LkHeapObj :=
  { hdr := { rc := 2#32, csSz := 24#16, other := 1#8, tag := 3#8 }
    cap := 32, pay := .ctor [1#64] (scalarToBytes i64 (LkExpr.sort .zero).data) }

private def witCvObj_r (pSort : BitVec 64) : LkHeapObj :=
  { hdr := { rc := 1#32, csSz := 32#16, other := 3#8, tag := 0#8 }
    cap := 32, pay := .ctor [1#64, 1#64, pSort] [] }

private def witRvObj_r (pCv : BitVec 64) : LkHeapObj :=
  { hdr := { rc := 1#32, csSz := 72#16, other := 7#8, tag := 0#8 }
    cap := 80, pay := .ctor [pCv, 1#64, 1#64, 1#64, 1#64, 1#64, 1#64] [0, 0] }

private theorem witSortObj_mem_r (p : BitVec 64) :
    ∃ mObj, witSortObj_r.atPtr p mObj ∧ region p 32 mObj := by
  let bs : List UInt8 :=
    bytes64 [witSortObj_r.hdr.toWord, 1#64] ++
    scalarToBytes i64 (LkExpr.sort .zero).data ++ List.replicate 8 0
  have hsc : (scalarToBytes i64 (LkExpr.sort .zero).data).length = 8 := scalarToBytes_length i64 _
  have hlen : bs.length = 32 := by simp [bs, bytes64_length, hsc]
  refine ⟨bs.At p, ?_, ⟨bs, hlen, rfl⟩⟩
  have h1 := array64_2_r p witSortObj_r.hdr.toWord 1#64
  have h2 : bytes (p + 16#64) (scalarToBytes i64 (LkExpr.sort .zero).data)
      ((scalarToBytes i64 (LkExpr.sort .zero).data).At (p + 16#64)) := rfl
  have h3 : region (p + 24#64) 8 ((List.replicate 8 0).At (p + 24#64)) :=
    ⟨List.replicate 8 0, List.length_replicate, rfl⟩
  have s2 := at_append_sep_r (n1 := 8) (n2 := 8) hsc List.length_replicate (by decide)
    (by rw [BitVec.add_assoc]; rfl) h2 h3
  have s1 := at_append_sep_r (n1 := 16) (n2 := 16) (by simp [bytes64_length])
    (by simp [hsc]) (by decide) rfl h1 s2
  unfold LkHeapObj.atPtr LkObjPayload.atPtr; dsimp only [witSortObj_r, bs] at s1 ⊢
  change (cell64 p _ ⋆ _) _
  simp only [array64_cons, array64_nil, sep_emp, List.length_cons, List.length_nil, hsc,
    List.append_assoc]
  fperm s1

private theorem witCvObj_mem_r (p pSort : BitVec 64) :
    ∃ mObj, (witCvObj_r pSort).atPtr p mObj ∧ region p 32 mObj := by
  let bs : List UInt8 := bytes64 [(witCvObj_r pSort).hdr.toWord, 1#64, 1#64, pSort]
  have hlen : bs.length = 32 := by simp [bs, bytes64_length]
  refine ⟨bs.At p, ?_, ⟨bs, hlen, rfl⟩⟩
  have h1 := array64_4_r p (witCvObj_r pSort).hdr.toWord 1#64 1#64 pSort
  unfold LkHeapObj.atPtr LkObjPayload.atPtr; dsimp only [witCvObj_r, bs] at h1 ⊢
  change (cell64 p _ ⋆ _) _
  simp only [array64_cons, array64_nil, bytes_nil, sep_emp, List.length_cons, List.length_nil,
    show (32 : Nat) - (8 + (0 + 1 + 1 + 1) * 8 + 0) = 0 from rfl, region_zero,
    show p + 8#64 + 8 = p + 16#64 by rw [BitVec.add_assoc]; rfl,
    show p + 16#64 + 8 = p + 24#64 by rw [BitVec.add_assoc]; rfl]
  fperm h1

private theorem witRvObj_mem_r (p pCv : BitVec 64) :
    ∃ mObj, (witRvObj_r pCv).atPtr p mObj ∧ region p 80 mObj := by
  let w8 : List (BitVec 64) :=
    [(witRvObj_r pCv).hdr.toWord, pCv, 1#64, 1#64, 1#64, 1#64, 1#64, 1#64]
  let bs : List UInt8 := bytes64 w8 ++ ([0, 0] : List UInt8) ++ List.replicate 14 0
  have hlen : bs.length = 80 := by simp [bs, w8, bytes64_length]
  refine ⟨bs.At p, ?_, ⟨bs, hlen, rfl⟩⟩
  have h1 := array64_bytes p w8 (by simp [w8])
  have h2 : bytes (p + 64#64) ([0, 0] : List UInt8) (([0, 0] : List UInt8).At (p + 64#64)) := rfl
  have h3 : region (p + 66#64) 14 ((List.replicate 14 0).At (p + 66#64)) :=
    ⟨List.replicate 14 0, List.length_replicate, rfl⟩
  have s2 := at_append_sep_r (n1 := 2) (n2 := 14) rfl List.length_replicate (by decide)
    (by rw [BitVec.add_assoc]; rfl) h2 h3
  have s1 := at_append_sep_r (n1 := 64) (n2 := 16) (by simp [w8, bytes64_length])
    (by simp) (by decide) rfl h1 s2
  unfold LkHeapObj.atPtr LkObjPayload.atPtr; dsimp only [witRvObj_r, bs, w8] at s1 ⊢
  change (cell64 p _ ⋆ _) _
  rw [array64_cons] at s1
  simp only [List.length_cons, List.length_nil, List.append_assoc]
  fperm s1

private theorem witTail496_mem_r :
    let rm3 : LkRtMeta :=
      { delStack := 0#64, delLen := 0, delCap := 0
        liveObjs := 3, liveMpzLimbs := 0, oomDrops := 0 }
    ∃ mT,
      (lkRtMetaMem sfuWitRt rm3 ⋆
       cell64 sfuWitSt sfuWitRt ⋆ cell64 (sfuWitSt + 8#64) 0#64 ⋆
       cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆ region (sfuWitSt + 24#64) 16 ⋆
       sfuWitEmptyCaches.mem sfuWitSt ⋆
       cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64) ⋆
       lkTypeCheckerMem sfuWitTc sfuWitSt 1#64 0#64 0#64 0#32 0#32 1#64 0#64 100#64 100#64
         0#32 0#32 0#64 0#64 0#64 sfuWitHooks 1024#64 ⋆
       lkEnvLiveMemVerCov LkHeapMap.empty (fun _ => 0) sfuWitEnvP 0#64 lkEnvEmpty ⋆
       lkAccelHooksMem sfuWitHooks 0x90000#64 0#64 0#32 1#32 0#64 0#64 0#64) mT ∧
      region (sfuWitRt + 1552#64) 496 mT := by
  let rm3 : LkRtMeta :=
    { delStack := 0#64, delLen := 0, delCap := 0
      liveObjs := 3, liveMpzLimbs := 0, oomDrops := 0 }
  let metaBytes3 : List UInt8 := bytes64 [0#64, 0#64, 0#64, 3#64, 0#64, 0#64]
  let tailBytes : List UInt8 :=
    metaBytes3 ++ sfuWitStBytes ++ sfuWitTcBytes sfuWitHooks ++ sfuWitEnvBytes ++ sfuWitHooksBytes
  have hMeta3 : lkRtMetaMem sfuWitRt rm3 (metaBytes3.At (sfuWitRt + 1552#64)) := by
    unfold lkRtMetaMem; dsimp only [rm3, metaBytes3]
    have h := array64_6_r (sfuWitRt + 1552#64) 0#64 0#64 0#64 3#64 0#64 0#64
    have e1 : sfuWitRt + 1552#64 + 8#64 = sfuWitRt + 1560#64 := by decide
    have e2 : sfuWitRt + 1552#64 + 16#64 = sfuWitRt + 1568#64 := by decide
    have e3 : sfuWitRt + 1552#64 + 24#64 = sfuWitRt + 1576#64 := by decide
    have e4 : sfuWitRt + 1552#64 + 32#64 = sfuWitRt + 1584#64 := by decide
    have e5 : sfuWitRt + 1552#64 + 40#64 = sfuWitRt + 1592#64 := by decide
    rw [e1, e2, e3, e4, e5] at h; fperm h
  have hSt : (cell64 sfuWitSt sfuWitRt ⋆ cell64 (sfuWitSt + 8#64) 0#64 ⋆
      cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆ region (sfuWitSt + 24#64) 16 ⋆
      sfuWitEmptyCaches.mem sfuWitSt ⋆
      cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64)) (sfuWitStBytes.At sfuWitSt) := by
    have h0 := array64_3_r sfuWitSt sfuWitRt 0#64 sfuWitEnvP
    have hReg : region (sfuWitSt + 24#64) 16 ((bytes64 [0#64, 0#64]).At (sfuWitSt + 24#64)) :=
      array64_to_region (by decide) (array64_bytes (sfuWitSt + 24#64) [0#64, 0#64] (by decide))
    have mkMap : ∀ p : BitVec 64, sfuWitEmptyMap.mem p ((bytes64 [0#64, 0#64, 0#64]).At p) :=
      fun p => by
        unfold SfMapState.mem sfuWitEmptyMap lkExprMapHdrMem lkExprMapBufFoot
        simp only [↓reduceIte, sep_emp]; exact array64_3_r p 0#64 0#64 0#64
    have mkPset : ∀ p : BitVec 64, sfuWitEmptyPset.mem p ((bytes64 [0#64, 0#64, 0#64]).At p) :=
      fun p => by
        unfold SfPsetState.mem sfuWitEmptyPset lkExprPsetHdrMem lkExprPsetBufFoot
        simp only [↓reduceIte, sep_emp]; exact array64_3_r p 0#64 0#64 0#64
    have hVer : cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64)
        ((bytes64 [lkTcEnvVerTag sfuWitEnvP 0#64]).At (sfuWitSt + 208#64)) := by
      have h := array64_bytes (sfuWitSt + 208#64) [lkTcEnvVerTag sfuWitEnvP 0#64] (by decide)
      rw [array64_cons, array64_nil, sep_emp] at h; exact h
    have r8 := at_append_sep_r (n1 := 24) (n2 := 8) (by simp [bytes64_length])
      (by simp [bytes64_length]) (by decide) (by decide) (mkPset (sfuWitSt + 184#64)) hVer
    have r7 := at_append_sep_r (n1 := 24) (n2 := 32) (by simp [bytes64_length])
      (by simp [bytes64_length]) (by decide) (by decide) (mkPset (sfuWitSt + 160#64)) r8
    have r6 := at_append_sep_r (n1 := 24) (n2 := 56) (by simp [bytes64_length])
      (by simp [bytes64_length]) (by decide) (by decide) (mkMap (sfuWitSt + 136#64)) r7
    have r5 := at_append_sep_r (n1 := 24) (n2 := 80) (by simp [bytes64_length])
      (by simp [bytes64_length]) (by decide) (by decide) (mkMap (sfuWitSt + 112#64)) r6
    have r4 := at_append_sep_r (n1 := 24) (n2 := 104) (by simp [bytes64_length])
      (by simp [bytes64_length]) (by decide) (by decide) (mkMap (sfuWitSt + 88#64)) r5
    have r3 := at_append_sep_r (n1 := 24) (n2 := 128) (by simp [bytes64_length])
      (by simp [bytes64_length]) (by decide) (by decide) (mkMap (sfuWitSt + 64#64)) r4
    have r2 := at_append_sep_r (n1 := 24) (n2 := 152) (by simp [bytes64_length])
      (by simp [bytes64_length]) (by decide) (by decide) (mkMap (sfuWitSt + 40#64)) r3
    have r1 := at_append_sep_r (n1 := 16) (n2 := 176) (by simp [bytes64_length])
      (by simp [bytes64_length]) (by decide) (by decide) hReg r2
    have r0 := at_append_sep_r (n1 := 24) (n2 := 192) (by simp [bytes64_length])
      (by simp [bytes64_length]) (by decide) (by decide) h0 r1
    unfold SfTcCaches.mem sfuWitEmptyCaches; dsimp only [sfuWitStBytes]
    simp only [List.append_assoc]; fperm r0
  have hTc : lkTypeCheckerMem sfuWitTc sfuWitSt 1#64 0#64 0#64 0#32 0#32 1#64 0#64 100#64 100#64
      0#32 0#32 0#64 0#64 0#64 sfuWitHooks 1024#64 ((sfuWitTcBytes sfuWitHooks).At sfuWitTc) := by
    have h1 := array64_4_r sfuWitTc sfuWitSt 1#64 0#64 0#64
    have h2 := i32_pair_at_r (sfuWitTc + 32#64) 0#32 0#32
    have h3 := array64_4_r (sfuWitTc + 40#64) 1#64 0#64 100#64 100#64
    have h4 := i32_pair_at_r (sfuWitTc + 72#64) 0#32 0#32
    have h5 := array64_5_r (sfuWitTc + 80#64) 0#64 0#64 0#64 sfuWitHooks 1024#64
    have s4 := at_append_sep_r (n1 := 8) (n2 := 40)
      (by simp [bytesOf_length, Ty.bytes, Ty.size]) (by simp [bytes64_length])
      (by decide) (by decide) h4 h5
    have s3 := at_append_sep_r (n1 := 32) (n2 := 48) (by simp [bytes64_length])
      (by simp [bytes64_length, bytesOf_length, Ty.bytes, Ty.size]) (by decide) (by decide) h3 s4
    have s2 := at_append_sep_r (n1 := 8) (n2 := 80)
      (by simp [bytesOf_length, Ty.bytes, Ty.size])
      (by simp [bytes64_length, bytesOf_length, Ty.bytes, Ty.size]) (by decide) (by decide) h2 s3
    have s1 := at_append_sep_r (n1 := 32) (n2 := 88) (by simp [bytes64_length])
      (by simp [bytes64_length, bytesOf_length, Ty.bytes, Ty.size]) (by decide) (by decide) h1 s2
    unfold lkTypeCheckerMem lkLocalCtxMem lkKernelDiagMem; dsimp only [sfuWitTcBytes]
    have e1 : sfuWitTc + 8#64 + 8#64 = sfuWitTc + 16#64 := by decide
    have e2 : sfuWitTc + 8#64 + 16#64 = sfuWitTc + 24#64 := by decide
    have e3 : sfuWitTc + 32#64 + 4#64 = sfuWitTc + 36#64 := by decide
    have e4 : sfuWitTc + 40#64 + 8#64 = sfuWitTc + 48#64 := by decide
    have e5 : sfuWitTc + 40#64 + 16#64 = sfuWitTc + 56#64 := by decide
    have e6 : sfuWitTc + 40#64 + 24#64 = sfuWitTc + 64#64 := by decide
    have e7 : sfuWitTc + 72#64 + 4#64 = sfuWitTc + 76#64 := by decide
    have e8 : sfuWitTc + 72#64 + 8#64 = sfuWitTc + 80#64 := by decide
    have e9 : sfuWitTc + 72#64 + 16#64 = sfuWitTc + 88#64 := by decide
    have e10 : sfuWitTc + 72#64 + 24#64 = sfuWitTc + 96#64 := by decide
    have e11 : sfuWitTc + 80#64 + 8#64 = sfuWitTc + 88#64 := by decide
    have e12 : sfuWitTc + 80#64 + 16#64 = sfuWitTc + 96#64 := by decide
    have e13 : sfuWitTc + 80#64 + 24#64 = sfuWitTc + 104#64 := by decide
    have e14 : sfuWitTc + 80#64 + 32#64 = sfuWitTc + 112#64 := by decide
    rw [e1, e2, e8, e9, e10]; rw [e3, e4, e5, e6, e7, e11, e12, e13, e14] at s1
    simp only [List.append_assoc]; fperm s1
  have hEnv : lkEnvLiveMemVerCov LkHeapMap.empty (fun _ => 0) sfuWitEnvP 0#64 lkEnvEmpty
      (sfuWitEnvBytes.At sfuWitEnvP) := by
    have h1 := array64_4_r sfuWitEnvP 0#64 0#64 0#64 0#64
    have h2 := i32_pair_at_r (sfuWitEnvP + 32#64) 0#32 0#32
    have h3 := array64_3_r (sfuWitEnvP + 40#64) 0#64 0#64 0#64
    have s2 := at_append_sep_r (n1 := 8) (n2 := 24)
      (by simp [bytesOf_length, Ty.bytes, Ty.size]) (by simp [bytes64_length])
      (by decide) (by decide) h2 h3
    have s1 := at_append_sep_r (n1 := 32) (n2 := 32) (by simp [bytes64_length])
      (by simp [bytes64_length, bytesOf_length, Ty.bytes, Ty.size]) (by decide) (by decide) h1 s2
    have e1 : sfuWitEnvP + 32#64 + 4#64 = sfuWitEnvP + 36#64 := by decide
    have e2 : sfuWitEnvP + 40#64 + 8#64 = sfuWitEnvP + 48#64 := by decide
    have e3 : sfuWitEnvP + 40#64 + 16#64 = sfuWitEnvP + 56#64 := by decide
    rw [e1, e2, e3] at s1
    have hMem : (lkEnvStructMem sfuWitEnvP 0#64 0#64 0#64 0#64 0#32 0#32 ⋆
        cell64 (sfuWitEnvP + 40#64) 0#64 ⋆ cell64 (sfuWitEnvP + 48#64) 0#64 ⋆
        cell64 (sfuWitEnvP + 56#64) 0#64 ⋆
        (if (0#64 : BitVec 64) = 0#64 then emp else lkEnvEntriesMem 0#64 []))
        (sfuWitEnvBytes.At sfuWitEnvP) := by
      rw [ite_eq_left rfl, sep_emp]; unfold lkEnvStructMem; dsimp only [sfuWitEnvBytes]
      simp only [List.append_assoc]; fperm s1
    refine ⟨⟨by decide, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#32, 0#32, [],
        rfl, rfl, rfl, fun h => absurd rfl h, (fun _ h _ => by cases h),
        (fun _ _ h => by simp [LkEnv.find?, lkEnvEmpty] at h), hMem⟩,
      ⟨_, by fperm hMem⟩, fun cap Rc hcap hc0 => ?_⟩
    have hEq : cap = 0#64 :=
      Option.some.inj ((loadVal_cell64 hcap).symm.trans
        (loadVal_cell64 (by unfold lkEnvStructMem at hMem; fperm hMem)))
    exact absurd hEq hc0
  have hHooks : lkAccelHooksMem sfuWitHooks 0x90000#64 0#64 0#32 1#32 0#64 0#64 0#64
      (sfuWitHooksBytes.At sfuWitHooks) := by
    have h1 := array64_2_r sfuWitHooks 0x90000#64 0#64
    have h2 := i32_pair_at_r (sfuWitHooks + 16#64) 0#32 1#32
    have h3 := array64_3_r (sfuWitHooks + 24#64) 0#64 0#64 0#64
    have s2 := at_append_sep_r (n1 := 8) (n2 := 24)
      (by simp [bytesOf_length, Ty.bytes, Ty.size]) (by simp [bytes64_length])
      (by decide) (by decide) h2 h3
    have s1 := at_append_sep_r (n1 := 16) (n2 := 32) (by simp [bytes64_length])
      (by simp [bytes64_length, bytesOf_length, Ty.bytes, Ty.size]) (by decide) (by decide) h1 s2
    have e1 : sfuWitHooks + 16#64 + 4#64 = sfuWitHooks + 20#64 := by decide
    have e2 : sfuWitHooks + 24#64 + 8#64 = sfuWitHooks + 32#64 := by decide
    have e3 : sfuWitHooks + 24#64 + 16#64 = sfuWitHooks + 40#64 := by decide
    rw [e1, e2, e3] at s1
    unfold lkAccelHooksMem; dsimp only [sfuWitHooksBytes]; simp only [List.append_assoc]; fperm s1
  have h45 := at_append_sep_r (n1 := 64) (n2 := 48)
    (by simp [sfuWitEnvBytes, bytes64_length, bytesOf_length, Ty.bytes, Ty.size])
    (by simp [sfuWitHooksBytes, bytes64_length, bytesOf_length, Ty.bytes, Ty.size])
    (by decide) (by decide) hEnv hHooks
  have h345 := at_append_sep_r (n1 := 120) (n2 := 112)
    (by simp [sfuWitTcBytes, bytes64_length, bytesOf_length, Ty.bytes, Ty.size])
    (by simp [sfuWitEnvBytes, sfuWitHooksBytes, bytes64_length, bytesOf_length, Ty.bytes, Ty.size])
    (by decide) (by decide) hTc h45
  have h2345 := at_append_sep_r (n1 := 216) (n2 := 232)
    (by simp [sfuWitStBytes, bytes64_length])
    (by simp [sfuWitTcBytes, sfuWitEnvBytes, sfuWitHooksBytes, bytes64_length, bytesOf_length,
      Ty.bytes, Ty.size])
    (by decide) (by decide) hSt h345
  have h12345 := at_append_sep_r (n1 := 48) (n2 := 448)
    (by simp [metaBytes3, bytes64_length])
    (by simp [sfuWitStBytes, sfuWitTcBytes, sfuWitEnvBytes, sfuWitHooksBytes, bytes64_length,
      bytesOf_length, Ty.bytes, Ty.size])
    (by decide) (by decide) hMeta3 h2345
  have hlen496 : tailBytes.length = 496 := by
    simp [tailBytes, metaBytes3, sfuWitStBytes, sfuWitTcBytes, sfuWitEnvBytes, sfuWitHooksBytes,
      bytes64_length, bytesOf_length, Ty.bytes, Ty.size]
  refine ⟨tailBytes.At (sfuWitRt + 1552#64), ?_, ⟨tailBytes, hlen496, rfl⟩⟩
  dsimp only [tailBytes]; simp only [List.append_assoc]; fperm h12345

private theorem wit_rec_base_r :
    let rv : LkRecursorVal :=
      ⟨⟨.anonymous, [], .sort .zero⟩, [], 0, 0, 0, 0, [], false, false⟩
    ∃ (budC : VBudget) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop)
      (pSort pRv : BitVec 64) (H : LkHeapMap) (m0 : Mem 64),
      let cfg := sfuWitCfgModeV budC oc
      LiveExprIn H pSort (.sort .zero) ∧
      LiveRecValIn H pRv rv ∧
      SfUnifiedTcInvAt cfg sfMissCodeSpecEnv SfFVarStore.empty H
        (rcAdd1 (rcUnit pRv) pSort, AllocMap.empty, emp) .empty [] 100 m0 := by
  obtain ⟨budC, oc, _⟩ := sfUnifiedCicMeta_empty
  obtain ⟨pSort, pCv, pRv, regs, mRaw, hS0, hSal, hSns, hC0, hCal, hCns, hCS,
    hR0, hRal, hRns, hRS, hRC, hmRaw⟩ := wit_extract_3_blocks_r
  let live3 := ((AllocMap.empty.insert pSort 32).insert pCv 32).insert pRv 80
  let H : LkHeapMap :=
    ((LkHeapMap.empty.insert pSort witSortObj_r).insert pCv (witCvObj_r pSort)).insert
      pRv (witRvObj_r pCv)
  obtain ⟨mS, hSm, hSreg⟩ := witSortObj_mem_r pSort
  obtain ⟨mC, hCm, hCreg⟩ := witCvObj_mem_r pCv pSort
  obtain ⟨mR, hRm, hRreg⟩ := witRvObj_mem_r pRv pCv
  obtain ⟨mT, hTm, hTreg⟩ := witTail496_mem_r
  obtain ⟨m1, hm1⟩ := region_replace_r (F := MultiHeapInv sfuWitRt regs live3 ⋆ region pCv 32 ⋆
    region pRv 80 ⋆ region (sfuWitRt + 1552#64) 496) (by fperm hmRaw) mS hSm hSreg
  obtain ⟨m2, hm2⟩ := region_replace_r (F := MultiHeapInv sfuWitRt regs live3 ⋆
    witSortObj_r.atPtr pSort ⋆ region pRv 80 ⋆ region (sfuWitRt + 1552#64) 496)
    (by fperm hm1) mC hCm hCreg
  obtain ⟨m3, hm3⟩ := region_replace_r (F := MultiHeapInv sfuWitRt regs live3 ⋆
    witSortObj_r.atPtr pSort ⋆ (witCvObj_r pSort).atPtr pCv ⋆ region (sfuWitRt + 1552#64) 496)
    (by fperm hm2) mR hRm hRreg
  obtain ⟨m0, hm0⟩ := region_replace_r (F := MultiHeapInv sfuWitRt regs live3 ⋆
    witSortObj_r.atPtr pSort ⋆ (witCvObj_r pSort).atPtr pCv ⋆ (witRvObj_r pCv).atPtr pRv)
    (by fperm hm3) mT hTm hTreg
  have hH_Rv : H pRv = some (witRvObj_r pCv) := by simp [H, LkHeapMap.insert]
  have hH_Cv : H pCv = some (witCvObj_r pSort) := by simp [H, LkHeapMap.insert, Ne.symm hRC]
  have hH_Sort : H pSort = some witSortObj_r := by
    simp [H, LkHeapMap.insert, Ne.symm hRS, Ne.symm hCS]
  have hH_cases : ∀ q o, H q = some o →
      (q = pRv ∧ o = witRvObj_r pCv) ∨ (q = pCv ∧ o = witCvObj_r pSort) ∨
      (q = pSort ∧ o = witSortObj_r) := by
    intro q o hq
    by_cases h1 : q = pRv
    · subst h1; rw [hH_Rv] at hq; injection hq with e; exact Or.inl ⟨rfl, e.symm⟩
    by_cases h2 : q = pCv
    · subst h2; rw [hH_Cv] at hq; injection hq with e; exact Or.inr (Or.inl ⟨rfl, e.symm⟩)
    by_cases h3 : q = pSort
    · subst h3; rw [hH_Sort] at hq; injection hq with e; exact Or.inr (Or.inr ⟨rfl, e.symm⟩)
    simp [H, LkHeapMap.insert, LkHeapMap.empty, h1, h2, h3] at hq
  let addrs : List (BitVec 64) := [pSort, pCv, pRv]
  have hndA : addrs.Nodup := by simp [addrs, Ne.symm hCS, Ne.symm hRS, Ne.symm hRC]
  have hdomA : ∀ q, (∃ o, H q = some o) ↔ q ∈ addrs := fun q => by
    constructor
    · rintro ⟨o, ho⟩; rcases hH_cases q o ho with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp [addrs]
    · intro hq; simp only [addrs, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · exact ⟨_, hH_Sort⟩
      · exact ⟨_, hH_Cv⟩
      · exact ⟨_, hH_Rv⟩
  let rm3 : LkRtMeta :=
    { delStack := 0#64, delLen := 0, delCap := 0
      liveObjs := 3, liveMpzLimbs := 0, oomDrops := 0 }
  have hscSort : (scalarToBytes i64 (LkExpr.sort .zero).data).length = 8 :=
    scalarToBytes_length i64 _
  have hObjWf : ∀ p o, H p = some o →
      p ≠ 0#64 ∧ isTaggedScalar p = false ∧ p.toNat % 16 = 0 ∧ o.hdr.rc ≠ 0#32 ∧
      live3 p = some o.cap ∧ o.pay.Wf o.hdr o.cap ∧
      ∀ mpD lcap, o.pay.mpzBuf? = some (mpD, lcap) →
        mpD ≠ 0#64 ∧ mpD ≠ p ∧ live3 mpD = some lcap := by
    intro q o hq
    rcases hH_cases q o hq with ⟨hqE, hoE⟩ | ⟨hqE, hoE⟩ | ⟨hqE, hoE⟩ <;> rw [hqE, hoE]
    · exact ⟨hR0, hRns, hRal, by simp [witRvObj_r], by simp [live3, witRvObj_r],
        ⟨by simp [witRvObj_r, lkMaxCtorTag], by simp [witRvObj_r], by simp [lkMaxCtorNumObjs],
         by simp [witRvObj_r], by simp [witRvObj_r]⟩, fun _ _ h => by cases h⟩
    · exact ⟨hC0, hCns, hCal, by simp [witCvObj_r],
        by simp [live3, AllocMap.insert, Ne.symm hRC, witCvObj_r],
        ⟨by simp [witCvObj_r, lkMaxCtorTag], by simp [witCvObj_r], by simp [lkMaxCtorNumObjs],
         by simp [witCvObj_r], by simp [witCvObj_r]⟩, fun _ _ h => by cases h⟩
    · exact ⟨hS0, hSns, hSal, by decide,
        by simp [live3, AllocMap.insert, Ne.symm hRS, Ne.symm hCS, witSortObj_r],
        ⟨by decide, by decide, by decide, by simp [witSortObj_r, hscSort], by decide⟩,
        fun _ _ h => by cases h⟩
  have hObjsAt : (MultiHeapInv sfuWitRt regs live3 ⋆ lkRtMetaMem sfuWitRt rm3 ⋆
      lkDelStackMem rm3 [] [] 0 ⋆ lkHeapObjsMem H addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
      LkPersistMem LkPersistMap.empty ⋆
      cell64 sfuWitSt sfuWitRt ⋆ cell64 (sfuWitSt + 8#64) 0#64 ⋆
      cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆ region (sfuWitSt + 24#64) 16 ⋆
      sfuWitEmptyCaches.mem sfuWitSt ⋆
      cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64) ⋆
      lkTypeCheckerMem sfuWitTc sfuWitSt 1#64 0#64 0#64 0#32 0#32 1#64 0#64 100#64 100#64
        0#32 0#32 0#64 0#64 0#64 sfuWitHooks 1024#64 ⋆
      lkEnvLiveMemVerCov LkHeapMap.empty (fun _ => 0) sfuWitEnvP 0#64 lkEnvEmpty ⋆
      lkAccelHooksMem sfuWitHooks 0x90000#64 0#64 0#32 1#32 0#64 0#64 0#64) m0 := by
    unfold lkDelStackMem
    simp only [addrs, lkHeapObjsMem, hH_Sort, hH_Cv, hH_Rv, rm3, ↓reduceIte, sep_emp]
    have h1 : (LkPersistMem LkPersistMap.empty ⋆
        (MultiHeapInv sfuWitRt regs live3 ⋆ lkRtMetaMem sfuWitRt rm3 ⋆
         witSortObj_r.atPtr pSort ⋆ (witCvObj_r pSort).atPtr pCv ⋆ (witRvObj_r pCv).atPtr pRv ⋆
         cell64 sfuWitSt sfuWitRt ⋆ cell64 (sfuWitSt + 8#64) 0#64 ⋆
         cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆ region (sfuWitSt + 24#64) 16 ⋆
         sfuWitEmptyCaches.mem sfuWitSt ⋆
         cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64) ⋆
         lkTypeCheckerMem sfuWitTc sfuWitSt 1#64 0#64 0#64 0#32 0#32 1#64 0#64 100#64 100#64
           0#32 0#32 0#64 0#64 0#64 sfuWitHooks 1024#64 ⋆
         lkEnvLiveMemVerCov LkHeapMap.empty (fun _ => 0) sfuWitEnvP 0#64 lkEnvEmpty ⋆
         lkAccelHooksMem sfuWitHooks 0x90000#64 0#64 0#32 1#32 0#64 0#64 0#64)) m0 := by
      refine sep_mono (fun _ h => ⟨[], List.nodup_nil, fun _ => by simp [LkPersistMap.empty],
        fun _ _ h0 => by simp [LkPersistMap.empty] at h0, h⟩) ?_
      change (emp ⋆ _) m0; rw [emp_sep]; fperm hm0
    dsimp only [rm3] at h1 ⊢; fperm h1
  let Frest : Mem 64 → Prop :=
    cell64 sfuWitSt sfuWitRt ⋆ cell64 (sfuWitSt + 8#64) 0#64 ⋆
    cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆ region (sfuWitSt + 24#64) 16 ⋆
    sfuWitEmptyCaches.mem sfuWitSt ⋆
    cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64) ⋆
    lkTypeCheckerMem sfuWitTc sfuWitSt 1#64 0#64 0#64 0#32 0#32 1#64 0#64 100#64 100#64
      0#32 0#32 0#64 0#64 0#64 sfuWitHooks 1024#64 ⋆
    lkEnvLiveMemVerCov LkHeapMap.empty (fun _ => 0) sfuWitEnvP 0#64 lkEnvEmpty ⋆
    lkAccelHooksMem sfuWitHooks 0x90000#64 0#64 0#32 1#32 0#64 0#64 0#64
  have hCore : (LkZoneCoreInv sfuWitRt H [] LkHeapMap.empty 0 AllocMap.empty 0 ⋆
      (LkPersistMem LkPersistMap.empty ⋆ Frest)) m0 := by
    refine sep_mono (fun _ hc =>
      ⟨regs, live3, rm3, addrs, [], 0, hndA, List.nodup_nil, (fun _ => Or.inr rfl), hdomA,
       (fun _ => by simp [LkHeapMap.empty]), rfl, Nat.le_refl 0, Nat.le_refl 0, rfl,
       (fun _ => ⟨rfl, rfl, rfl⟩), (fun h => absurd h (by decide)),
       (fun _ _ h => by simp [AllocMap.empty] at h),
       (fun q o ho => by
         rcases ho with h1 | h2
         · exact hObjWf q o h1
         · simp [LkHeapMap.empty] at h2),
       (fun q => by
         simp only [live3, AllocMap.insert, AllocMap.empty, rm3]
         constructor
         · rintro ⟨c, hq⟩
           by_cases h1 : q = pRv; · subst h1; exact Or.inl (by simp [addrs])
           by_cases h2 : q = pCv; · subst h2; exact Or.inl (by simp [addrs])
           by_cases h3 : q = pSort; · subst h3; exact Or.inl (by simp [addrs])
           simp [h1, h2, h3] at hq
         · rintro (hq | hq | ⟨h0, _⟩ | ⟨_, hq⟩ | ⟨r, o, lc, hr, hmp⟩)
           · simp only [addrs, List.mem_cons, List.not_mem_nil, or_false] at hq
             rcases hq with rfl | rfl | rfl
             · exact ⟨32, by simp [Ne.symm hRS, Ne.symm hCS]⟩
             · exact ⟨32, by simp [Ne.symm hRC]⟩
             · exact ⟨80, by simp⟩
           · cases hq
           · cases h0
           · cases hq
           · rcases hr with h1 | h2
             · rcases hH_cases r o h1 with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
                 simp [witSortObj_r, witCvObj_r, witRvObj_r, LkObjPayload.mpzBuf?] at hmp
             · simp [LkHeapMap.empty] at h2),
       hc⟩) (by dsimp only [Frest]; fperm hObjsAt)
  have hTwoZone : (LkTwoZoneExtInv sfuWitRt H LkPersistMap.empty AllocMap.empty ⋆ Frest) m0 :=
    sep_mono (fun _ h => ⟨fun _ => Or.inr rfl, h⟩) (by fperm hCore)
  let cfg := sfuWitCfgModeV budC oc
  have hHooksNe : cfg.base.hooks ≠ 0#64 := show sfuWitHooks ≠ 0#64 by decide
  have hSound := sfUnifiedModeVAccelSound_miss_witness cfg hHooksNe
  have hEnvLift : lkEnvLiveMemVerCov H cfg.R_env sfuWitEnvP 0#64 lkEnvEmpty =
      lkEnvLiveMemVerCov LkHeapMap.empty (fun _ => 0) sfuWitEnvP 0#64 lkEnvEmpty := by
    funext mE; apply propext
    have go : ∀ (Ha Hb : LkHeapMap) (Ra Rb : BitVec 64 → Nat),
        lkEnvLiveMemVerCov Ha Ra sfuWitEnvP 0#64 lkEnvEmpty mE →
        lkEnvLiveMemVerCov Hb Rb sfuWitEnvP 0#64 lkEnvEmpty mE := fun Ha Hb Ra Rb h => by
      rcases h with ⟨⟨h1, e, cap, len, t, ver, up, qi, tl, sl, h2, h3, h4, h5, h6, h7, hm⟩, h8, h9⟩
      refine ⟨⟨h1, e, cap, len, t, ver, up, qi, tl, sl, h2, h3, h4, h5, fun ent hmE hsE => ?_,
        fun nm ci hci => by simp [LkEnv.find?, lkEnvEmpty] at hci, hm⟩, h8, h9⟩
      obtain ⟨_, _, _, _, _, _, _, _, hfi⟩ := h6 ent hmE hsE
      simp [LkEnv.find?, lkEnvEmpty] at hfi
    exact ⟨go _ _ _ _, go _ _ _ _⟩
  have hbufEmp : allocMapUnion sfuWitEmptyCaches.bufLive AllocMap.empty = AllocMap.empty := by
    funext q; simp [allocMapUnion, sfuWitEmptyCaches, sfuWitEmptyMap, sfuWitEmptyPset,
      SfTcCaches.bufLive, AllocMap.empty]
  have hMem0 : (LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty
        (allocMapUnion sfuWitEmptyCaches.bufLive AllocMap.empty) ⋆
       lkTypeCheckerMem cfg.base.tc cfg.base.st 1#64 0#64 cfg.base.pool cfg.base.defSafety
         0#32 1#64 0#64 100#64 100#64 0#32 0#32 0#64 0#64 0#64 cfg.base.hooks cfg.base.natMax ⋆
       cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
       cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆ region (cfg.base.st + 24#64) 16 ⋆
       sfuWitEmptyCaches.mem cfg.base.st ⋆
       cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
       lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkEnvEmpty ⋆
       SfUnifiedHooksMem cfg sfMissCodeSpecEnv ⋆ emp) m0 := by
    dsimp only [cfg, sfuWitCfgModeV] at hEnvLift ⊢; rw [hbufEmp, sep_emp, hEnvLift]
    have hH := sep_mono (P' := SfUnifiedHooksMem cfg sfMissCodeSpecEnv)
      (fun _ hx => Or.inr ⟨hHooksNe, 0x90000#64, 0#64, 0#32, 1#32, 0#64, 0#64, 0#64, hx, hSound⟩)
      (by dsimp only [Frest] at hTwoZone; fperm hTwoZone :
        (lkAccelHooksMem sfuWitHooks 0x90000#64 0#64 0#32 1#32 0#64 0#64 0#64 ⋆ _) m0)
    dsimp only [cfg, sfuWitCfgModeV] at hH; fperm hH
  have hwfH : LkHeapWf H := fun q o hq => ⟨(hObjWf q o hq).1, (hObjWf q o hq).2.1⟩
  have hndH : LkHeapNoDanglingH H := fun q o hq c hc => by
    rcases hH_cases q o hq with ⟨hqE, hoE⟩ | ⟨hqE, hoE⟩ | ⟨hqE, hoE⟩ <;> (subst hqE; subst hoE)
    · simp only [witRvObj_r, LkObjPayload.children, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inr (Or.inr ⟨_, hH_Cv⟩)
      all_goals exact Or.inr (Or.inl (by decide))
    · simp only [witCvObj_r, LkObjPayload.children, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl
      · exact Or.inr (Or.inl (by decide))
      · exact Or.inr (Or.inl (by decide))
      · exact Or.inr (Or.inr ⟨_, hH_Sort⟩)
    · simp only [witSortObj_r, LkObjPayload.children, List.mem_singleton] at hc
      subst hc; exact Or.inr (Or.inl (by decide))
  have htcH : LkHeapTcWf 16 H := by
    have hBadTag : ∀ {q tag objs sc}, LkTwoZoneCtor H LkPersistMap.empty q tag objs sc →
        tag ≠ 0 → tag ≠ 3 → False := fun {q tag _ _} hc ht0 ht3 => by
      rcases hc with ⟨_, _, ⟨o, ho, ht, _, _⟩ | ⟨_, hp, _⟩⟩
      · rcases hH_cases q o ho with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
        · exact ht0 (by simp [witRvObj_r] at ht; omega)
        · exact ht0 (by simp [witCvObj_r] at ht; omega)
        · exact ht3 (by simp [witSortObj_r] at ht; omega)
      · simp [LkPersistMap.empty] at hp
    refine ⟨(fun q o _ _ _ _ _ hq hpy => by
        rcases hH_cases q o hq with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases hpy),
      hndH, fun q e he => ?_⟩
    cases e with
    | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | lit _ => exact ⟨Nat.zero_le _, trivial⟩
    | app _ _ => rcases he with ⟨_, _, hc, _⟩; exact False.elim (hBadTag hc (by decide) (by decide))
    | lam _ _ _ _ =>
      rcases he with ⟨_, _, _, hc, _⟩; exact False.elim (hBadTag hc (by decide) (by decide))
    | forallE _ _ _ _ =>
      rcases he with ⟨_, _, _, hc, _⟩; exact False.elim (hBadTag hc (by decide) (by decide))
    | letE _ _ _ _ _ =>
      rcases he with ⟨_, _, _, _, hc, _⟩; exact False.elim (hBadTag hc (by decide) (by decide))
    | mdata _ _ =>
      rcases he with ⟨_, _, hc, _⟩; exact False.elim (hBadTag hc (by decide) (by decide))
    | proj _ _ _ =>
      rcases he with ⟨_, _, _, hc, _⟩; exact False.elim (hBadTag hc (by decide) (by decide))
  have hmpzH : LkHeapMpzWf H := fun q o _ _ _ _ _ hq hpy => by
    rcases hH_cases q o hq with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases hpy
  have hmpzBH : LkHeapMpzBoundWf H := fun q o _ _ _ _ _ hq hpy => by
    rcases hH_cases q o hq with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases hpy
  have hcs0H : ∀ q o, H q = some o → LkObjCsSzWf o := fun q o hq objs sc hpy => by
    rcases hH_cases q o hq with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · injection hpy with h1 h2; subst h1; subst h2
      exact ⟨by simp [witRvObj_r], by simp [witRvObj_r]⟩
    · injection hpy with h1 h2; subst h1; subst h2
      exact ⟨by simp [witCvObj_r], by simp [witCvObj_r]⟩
    · injection hpy with h1 h2; subst h1; subst h2
      exact ⟨by simp [witSortObj_r, hscSort], by decide⟩
  have hrcInv : LkRcInv H (fun p => (rcUnit 1#64 p + sfTcCachesMapRc sfuWitEmptyCaches p + 0) +
      rcFull cfg.R_env (rcAdd1 (rcUnit pRv) pSort) p) := by
    refine ⟨addrs, hndA, hdomA, fun q o hq => Or.inr ⟨?_,
      by rcases hH_cases q o hq with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
           simp [witRvObj_r, witCvObj_r, witSortObj_r],
      by rcases hH_cases q o hq with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
           simp [witRvObj_r, witCvObj_r, witSortObj_r]⟩⟩
    have hMap0 : ∀ x, sfTcCachesMapRc sfuWitEmptyCaches x = 0 := fun x => by
      simp [sfTcCachesMapRc, sfuWitEmptyCaches, sfuWitEmptyMap, sfMapSlotRc]
    have h1Ne : ∀ x, isTaggedScalar x = false → x ≠ 1#64 := fun x hx h1 => by
      subst h1; exact absurd hx (by decide)
    rcases hH_cases q o hq with ⟨hqE, hoE⟩ | ⟨hqE, hoE⟩ | ⟨hqE, hoE⟩ <;> rw [hqE, hoE]
    · simp only [lkInDeg, addrs, hH_Sort, hH_Cv, hH_Rv, witSortObj_r, witCvObj_r, witRvObj_r,
        LkObjPayload.children, List.count_cons, List.count_nil, hMap0, rcUnit, rcFull, rcAdd1, cfg,
        sfuWitCfgModeV, beq_eq_false_iff_ne.mpr (h1Ne pRv hRns).symm,
        beq_eq_false_iff_ne.mpr hRS.symm, beq_eq_false_iff_ne.mpr hRC.symm,
        ite_eq_right (h1Ne pRv hRns), ite_eq_right hRS, ↓reduceIte]; decide
    · simp only [lkInDeg, addrs, hH_Sort, hH_Cv, hH_Rv, witSortObj_r, witCvObj_r, witRvObj_r,
        LkObjPayload.children, List.count_cons, List.count_nil, hMap0, rcUnit, rcFull, rcAdd1, cfg,
        sfuWitCfgModeV, beq_self_eq_true, beq_eq_false_iff_ne.mpr (h1Ne pCv hCns).symm,
        beq_eq_false_iff_ne.mpr hCS.symm, ite_eq_right (h1Ne pCv hCns), ite_eq_right hRC.symm,
        ite_eq_right hCS]; decide
    · simp only [lkInDeg, addrs, hH_Sort, hH_Cv, hH_Rv, witSortObj_r, witCvObj_r, witRvObj_r,
        LkObjPayload.children, List.count_cons, List.count_nil, hMap0, rcUnit, rcFull, rcAdd1, cfg,
        sfuWitCfgModeV, beq_self_eq_true, beq_eq_false_iff_ne.mpr (h1Ne pSort hSns).symm,
        beq_eq_false_iff_ne.mpr hCS, ite_eq_right (h1Ne pSort hSns), ite_eq_right hRS.symm,
        ↓reduceIte]; decide
  have hRlive : ∀ p, rcSupp (fun q => (rcUnit 1#64 q + sfTcCachesMapRc sfuWitEmptyCaches q + 0) +
      rcFull cfg.R_env (rcAdd1 (rcUnit pRv) pSort) q) p → LkLiveObjAtH H p := by
    intro p hp; unfold rcSupp rcUnit sfTcCachesMapRc sfMapSlotRc rcFull rcAdd1 at hp
    simp only [sfuWitEmptyCaches, sfuWitEmptyMap, cfg, sfuWitCfgModeV] at hp
    by_cases h1 : p = 1#64; · subst h1; exact Or.inr (Or.inl (by decide))
    by_cases h2 : p = pRv; · subst h2; exact Or.inr (Or.inr ⟨_, hH_Rv⟩)
    by_cases h3 : p = pSort; · subst h3; exact Or.inr (Or.inr ⟨_, hH_Sort⟩)
    simp only [h1, h2, h3, ↓reduceIte] at hp; omega
  have hCachesWfH : SfUnifiedCachesWf (fun k => k ≤ 8) budC VEnv.empty oc lkEnvEmpty [] (fun _ => 0)
      SfFVarStore.empty H (fun _ => 0) sfuWitEmptyCaches := by
    have hM : sfuWitEmptyMap.Wf := ⟨Nat.zero_le _, ⟨fun _ => rfl, fun _ => rfl⟩, fun _ => rfl,
      fun h => absurd rfl h⟩
    have hP : sfuWitEmptyPset.Wf := ⟨Nat.zero_le _, ⟨fun _ => rfl, fun _ => rfl⟩, fun _ => rfl,
      fun h => absurd rfl h⟩
    refine ⟨hM, (fun _ h => by cases h), (fun _ h _ => by cases h),
      hM, (fun _ h => by cases h), (fun _ h _ => by cases h),
      hM, (fun _ h => by cases h), (fun _ h _ => by cases h),
      hM, (fun _ h => by cases h), (fun _ h _ => by cases h),
      hM, (fun _ h => by cases h), (fun _ h _ => by cases h),
      hP, (fun _ h => by cases h), (fun _ h _ => by cases h), (fun _ h _ => by cases h),
      hP, (fun _ h => by cases h), (fun _ h _ => by cases h), (fun _ h _ => by cases h)⟩
  have hInv0 : SfUnifiedTcInvAt cfg sfMissCodeSpecEnv SfFVarStore.empty H
      (rcAdd1 (rcUnit pRv) pSort, AllocMap.empty, emp) .empty [] 100 m0 :=
    ⟨lkExtFramed_empty emp,
     ⟨1#64, 0#64, 0#32, 1#64, 0#64, 100#64, 100#64, 0#32, 0#32, 0#64, 0#64, 0#64⟩,
     sfuWitEmptyCaches, fun _ => 0, fun _ => Or.inr rfl, hwfH, hndH, htcH, hmpzH, hmpzBH, hcs0H,
     hrcInv, hRlive, hCachesWfH, by decide, sfCtxCompatCastB_empty, trivial, rfl, rfl, Or.inl rfl,
     hMem0⟩
  have hLiveSort : LiveExprIn H pSort (.sort .zero) :=
    ⟨1#64, ⟨hS0, hSns, Or.inl ⟨witSortObj_r, hH_Sort, rfl, rfl, rfl⟩⟩, rfl,
      by simp [LkLevel.DepthBounded, LkLevel.structDepth, lkLevelMaxDepth]⟩
  have hLiveCv : LkConstantVal.Realizes H LkPersistMap.empty ⟨.anonymous, [], .sort .zero⟩ pCv :=
    ⟨1#64, 1#64, pSort, ⟨hC0, hCns, Or.inl ⟨witCvObj_r pSort, hH_Cv, rfl, rfl, rfl⟩⟩,
     rfl, rfl, hLiveSort⟩
  have hLiveRv : LiveRecValIn H pRv
      ⟨⟨.anonymous, [], .sort .zero⟩, [], 0, 0, 0, 0, [], false, false⟩ :=
    ⟨pCv, 1#64, 1#64, 1#64, 1#64, 1#64, 1#64,
     ⟨hR0, hRns, Or.inl ⟨witRvObj_r pCv, hH_Rv, rfl, rfl, rfl⟩⟩, hLiveCv, rfl,
     Or.inl (Or.inl ⟨Nat.zero_le _, rfl⟩), Or.inl (Or.inl ⟨Nat.zero_le _, rfl⟩),
     Or.inl (Or.inl ⟨Nat.zero_le _, rfl⟩), Or.inl (Or.inl ⟨Nat.zero_le _, rfl⟩), rfl⟩
  exact ⟨budC, oc, pSort, pRv, H, m0, hLiveSort, hLiveRv, hInv0⟩

public section

/-! ## 5. Concrete `0`-Hypothesis Non-Vacuity Witness (All `7` Real Compiled C0 Targets!) -/

/-- **Concrete `0`-Hypothesis Non-Vacuity Witness (`nv_algNatRec_all7_zero_hyp`)**:
proves zero-mock compiled soundness (`sfAlgNatRecCompiledEnv_sound`) AND `lkSfFullMod` membership
for all `7` targets, builds a concrete `3`-object finite `Mem 64` (`pSort`, `pCv`, `pRv` with real
`LiveRecValIn H pRv rv`) satisfying `SfUnifiedTcInvAt`, and concretely fires ALL `7` real compiled
C0 WPs in `sfAlgNatRecCompiledEnv sfMissCodeSpecEnv` (including chained positive `.lit (.natVal 3)`
calls to `lk_expr_to_nat_val` and `lk_nat_lit_to_ctor` from `lk_reduce_nat_binop ADD 1 2`)! -/
theorem nv_algNatRec_all7_zero_hyp :
    let Γ := sfAlgNatRecCompiledEnv sfMissCodeSpecEnv
    let rv : LkRecursorVal := ⟨⟨.anonymous, [], .sort .zero⟩, [], 0, 0, 0, 0, [], false, false⟩
    (∀ nm as bs xs m Q X, Γ nm as bs xs m Q X →
      ∃ f, (f ∈ sfLowerCompiledMod.fns ∨ f ∈ sfAlgNatRecExtraFns) ∧ f.name = nm ∧
        ∃ (has : f.as = as) (hrs : f.rs = bs),
          Func.wpRoInd RoState.empty Γ sfMissCodeSpecEnv f.body
            (has ▸ xs) m (fun r m' => Q (hrs ▸ r) m') X) ∧
    (lk_nat_succ ∈ lkSfFullMod.fns ∧ lk_expr_to_nat_val ∈ lkSfFullMod.fns ∧
     lk_nat_lit_to_ctor ∈ lkSfFullMod.fns ∧ lk_reduce_nat_binop ∈ lkSfFullMod.fns ∧
     lk_tc_get_rec_rule_for ∈ lkSfFullMod.fns ∧ lk_tc_is_constructor_app ∈ lkSfFullMod.fns ∧
     lk_tc_is_quot_name ∈ lkSfFullMod.fns) ∧
    ∃ (budC : VBudget) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop)
      (pSort pRv : BitVec 64) (H : LkHeapMap) (m0 : Mem 64),
      let cfg := sfuWitCfgModeV budC oc
      let R0 := rcAdd1 (rcUnit pRv) pSort
      SfUnifiedTcInvAt cfg sfMissCodeSpecEnv SfFVarStore.empty H (R0, AllocMap.empty, emp)
        .empty [] 100 m0 ∧
      -- 1. `lk_nat_succ(rt, 0, 3#64)` (`1 + 1 = 2`, strict!)
      Γ "lk_nat_succ" [i64, i64, i64] [i64] (sfuWitRt, 0#64, 3#64, ()) m0
        (fun (p, ()) m' => ∃ H', H ⊆_heap H' ∧
          SfUnifiedTcInvAt cfg sfMissCodeSpecEnv SfFVarStore.empty H'
            (if p = 0#64 then R0 else rcAdd1 R0 p, AllocMap.empty, emp) .empty [] 100 m' ∧
          (p ≠ 0#64 → LiveNatIn H' p 2))
        (fun _ _ _ _ => False) ∧
      -- 2. `lk_expr_to_nat_val(pSort)`
      Γ "lk_expr_to_nat_val" [i64] [i64] (pSort, ()) m0
        (fun (val, ()) m' => m' = m0 ∧ (val ≠ 0#64 → ∃ n, LiveNatIn H val n))
        (fun _ _ _ _ => False) ∧
      -- 3. `lk_nat_lit_to_ctor(rt, 0, pSort)`
      Γ "lk_nat_lit_to_ctor" [i64, i64, i64] [i64] (sfuWitRt, 0#64, pSort, ()) m0
        (fun (r, ()) m' => ∃ H', LkHeapLeOn (sfRcReach cfg H R0) H H' ∧
          SfUnifiedTcInvAt cfg sfMissCodeSpecEnv SfFVarStore.empty H'
            (if r = 0#64 then R0 else rcAdd1 R0 r, AllocMap.empty, emp) .empty [] 100 m')
        (fun _ _ _ _ => False) ∧
      -- 4. `lk_reduce_nat_binop(rt, 0, ADD=2, 1, 2)` -> chains POSITIVE `.lit (.natVal 3)` calls
      --    to `lk_expr_to_nat_val` AND `lk_nat_lit_to_ctor`, PLUS `BEQ=9` (`1 == 1 -> Bool.true`)!
      Γ "lk_reduce_nat_binop" [i64, i64, i32, i64, i64] [i64]
        (sfuWitRt, 0#64, 2#32, 3#64, 5#64, ()) m0
        (fun (res, ()) m1 => ∃ H1, LkHeapLeOn (sfRcReach cfg H R0) H H1 ∧
          SfUnifiedTcInvAt cfg sfMissCodeSpecEnv SfFVarStore.empty H1
            (if res = 0#64 then R0 else rcAdd1 R0 res, AllocMap.empty, emp) .empty [] 100 m1 ∧
          (res ≠ 0#64 → LiveExprIn H1 res (.lit (.natVal 3)) ∧
            Γ "lk_expr_to_nat_val" [i64] [i64] (res, ()) m1
              (fun (v, ()) _ => v ≠ 0#64 → ∃ n, LiveNatIn H1 v n ∧ trNatLit 3 = trNatLit n)
              (fun _ _ _ _ => False) ∧
            Γ "lk_nat_lit_to_ctor" [i64, i64, i64] [i64] (sfuWitRt, 0#64, res, ()) m1
              (fun (c, ()) m2 => ∃ H2, LkHeapLeOn (sfRcReach cfg H1 (rcAdd1 R0 res)) H1 H2 ∧
                SfUnifiedTcInvAt cfg sfMissCodeSpecEnv SfFVarStore.empty H2
                  (if c = 0#64 then rcAdd1 R0 res else rcAdd1 (rcAdd1 R0 res) c,
                    AllocMap.empty, emp) .empty [] 100 m2)
              (fun _ _ _ _ => False)))
        (fun _ _ _ _ => False) ∧
      Γ "lk_reduce_nat_binop" [i64, i64, i32, i64, i64] [i64]
        (sfuWitRt, 0#64, 9#32, 3#64, 3#64, ()) m0
        (fun (res, ()) m1 => ∃ H1, LkHeapLeOn (sfRcReach cfg H R0) H H1 ∧
          SfUnifiedTcInvAt cfg sfMissCodeSpecEnv SfFVarStore.empty H1
            (if res = 0#64 then R0 else rcAdd1 R0 res, AllocMap.empty, emp) .empty [] 100 m1 ∧
          (res ≠ 0#64 → LiveExprIn H1 res (.const (lkStrName2 "Bool" "true") [])))
        (fun _ _ _ _ => False) ∧
      -- 5. `lk_tc_get_rec_rule_for(tc, pRv, pSort)` (real `LiveRecValIn H pRv rv`!)
      Γ "lk_tc_get_rec_rule_for" [i64, i64, i64] [i64] (sfuWitTc, pRv, pSort, ()) m0
        (fun (rP, ()) m' => m' = m0 ∧ (rP ≠ 0#64 → ∃ rV, LiveRecRuleIn H rP rV ∧ rV ∈ rv.rules))
        (fun _ _ _ _ => False) ∧
      -- 6. `lk_tc_is_constructor_app(tc, pSort)`
      Γ "lk_tc_is_constructor_app" [i64, i64] [i32] (sfuWitTc, pSort, ()) m0
        (fun (r, ()) m' => m' = m0 ∧ r = 0#32)
        (fun _ _ _ _ => False) ∧
      -- 7. `lk_tc_is_quot_name(1#64)`
      Γ "lk_tc_is_quot_name" [i64] [i32] (1#64, ()) m0
        (fun (r, ()) m' => m' = m0 ∧
          (r = 1#32 → LkName.anonymous = lkStrName2 "Quot" "mk"))
        (fun _ _ _ _ => False) := by
  refine ⟨sfAlgNatRecCompiledEnv_sound RoState.empty sfMissCodeSpecEnv sfMissCodeSpecEnv_mono,
    lk_alg_natrec_all7_mem_lkSfFullMod, ?_⟩
  obtain ⟨budC, oc, pSort, pRv, H, m0, hLiveSort, hLiveRv, hInv0⟩ := wit_rec_base_r
  have hCal := sfAlgNatRecCalleeEnv_compiled sfMissCodeSpecEnv
  have hNat1 : LiveNatIn H 3#64 1 := Or.inl (Or.inl ⟨by unfold lkMaxSmallNat; decide, rfl⟩)
  have hNat2 : LiveNatIn H 5#64 2 := Or.inl (Or.inl ⟨by unfold lkMaxSmallNat; decide, rfl⟩)
  have hLim2 : limbLenNat 2 < lkMaxMpzLimbs := by unfold limbLenNat lkMaxMpzLimbs; decide
  have hLim3 : lkNatBinOpStrictOk 2#32 1 2 := fun _ => by
    unfold lkNatBinOpEval limbLenNat lkMaxMpzLimbs; decide
  have hLimBeq : lkNatBinOpStrictOk 9#32 1 1 := fun h => by rcases h with h | h | h | h <;> cases h
  refine ⟨budC, oc, pSort, pRv, H, m0, hInv0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact sfu_natSucc_ok hCal.hNatSucc hInv0 hNat1 hLim2 fun p H' m' hle hm' hp =>
      ⟨H', hle, hm', fun hne => (hp hne).1⟩
  · exact sfu_exprToNatVal_ok hCal.hExprToNatVal hInv0 hLiveSort fun val hv =>
      ⟨rfl, fun hne => let ⟨n, hn, _, _⟩ := hv hne; ⟨n, hn⟩⟩
  · exact sfu_natLitToCtor_ok hCal.hNatLitToCtor hInv0 hLiveSort fun r H' m' hle hm' _ =>
      ⟨H', hle, hm'⟩
  · refine sfu_reduceNatBinop_ok hCal.hReduceNatBinop hInv0 hNat1 hNat2 hLim3
      fun res H1 m1 hle1 hm1 hres => ⟨H1, hle1, hm1, fun hr0 => ?_⟩
    have hLit3 : LiveExprIn H1 res (.lit (.natVal 3)) :=
      (hres hr0).2.2.1 (Or.inl rfl)
    rw [ite_eq_right hr0] at hm1
    refine ⟨hLit3,
      sfu_exprToNatVal_ok hCal.hExprToNatVal hm1 hLit3 (fun v hv => fun hv0 =>
        let ⟨n, hn, _, htr⟩ := hv hv0; ⟨n, hn, htr _ .lit⟩),
      sfu_natLitToCtor_ok hCal.hNatLitToCtor hm1 hLit3 (fun c H2 m2 hle2 hm2 _ =>
        ⟨H2, hle2, hm2⟩)⟩
  · refine sfu_reduceNatBinop_ok hCal.hReduceNatBinop hInv0 hNat1 hNat1 hLimBeq
      fun res H1 m1 hle1 hm1 hres => ⟨H1, hle1, hm1, fun hr0 => ?_⟩
    simpa [lkNatPredEval] using (hres hr0).2.2.2 (Or.inl rfl)
  · exact sfu_getRecRuleFor_ok hCal.hGetRecRuleFor hInv0 hLiveRv hLiveSort fun rP hrP =>
      ⟨rfl, fun hne => let ⟨rV, _, _, hL, hM, _, _⟩ := hrP hne; ⟨rV, hL, hM⟩⟩
  · exact sfu_isCtorApp_ok hCal.hIsCtorApp hInv0 hLiveSort fun r hr =>
      ⟨rfl, Classical.byContradiction fun hne => by
        obtain ⟨_, _, _, _, _, hFind⟩ := hr hne
        simp [LkEnv.find?, lkEnvEmpty] at hFind⟩
  · exact sfu_isQuotName_ok hCal.hIsQuotName hInv0 (nmN := .anonymous) rfl fun r h1 _ _ =>
      ⟨rfl, h1⟩

end

/-! ## 6. Direct `#assert_std3` Audit Guards (100% of Public Declarations) -/

#assert_std3 lkAlg_isQuotName_live
#assert_std3 sfu_isQuotName_ok
#assert_std3 lkAlg_isCtorApp_live
#assert_std3 sfu_isCtorApp_ok
#assert_std3 lkAlg_getRecRuleFor_live
#assert_std3 sfu_getRecRuleFor_ok
#assert_std3 sfAlgNatRecExtraFns
#assert_std3 sfAlgNatRecExtraSpecs
#assert_std3 sfAlgNatRecCompiledEnv
#assert_std3 SfAlgNatRecCalleeEnv
#assert_std3 sfAlgNatRecExtraFns_sub_lkSfFullMod
#assert_std3 sfAlgNatRecCompiledEnv_sound
#assert_std3 sfAlgNatRecCalleeEnv_compiled
#assert_std3 nv_algNatRec_all7_zero_hyp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpRec
