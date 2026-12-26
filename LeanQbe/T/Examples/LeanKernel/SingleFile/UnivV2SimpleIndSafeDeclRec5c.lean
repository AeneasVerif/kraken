/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeDeclRecBase
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.FrameCalcExt.GrindPacks
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

set_option framecalc.check true
set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeDeclRec5c

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.Name Core.Level Core.ProofsTwoZone
open Core.ProofsCoreAlgName
open Env.Decl Env.Spec Env.ProofsEnv
open TypeChecker.LocalCtxProofs TypeChecker.EngineWpState TypeChecker.EngineWpFullCic
open Kernel SimpleInductV2 Wp FullWpL1Env FullWpL1Env2 FullWpL2Plain FullWpL3Plain
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeBridgeWpBase
open UnivArenaTotalSafetyWpBase UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeDec
open UnivV2SimpleIndSafeState UnivV2SimpleIndSafeSpecs UnivV2SimpleIndSafeBase
open UnivV2SimpleIndSafeTcAdapters UnivV2SimpleIndSafeStOps UnivV2SimpleIndSafePos
open UnivV2SimpleIndSafeChecksBase UnivV2SimpleIndSafeChecks1 UnivV2SimpleIndSafeL1
open UnivV2SimpleIndSafeCheckCtorsBase UnivV2SimpleIndSafeRecArg UnivV2SimpleIndSafeDeclInd
open UnivV2SimpleIndSafeRecBase UnivV2SimpleIndSafeBuildMinorBase UnivV2SimpleIndSafeBuildRuleBase
open UnivV2SimpleIndSafeDeclRecBase
open UnivTcDefEqDeltaWpBase (LiveLevelsIn liveLevelsIn_mono_on)
open UnivTcCicEnvWpCtors (lkExprMkAppExtSpec)
open UnivTcCicEnvWpZoneEx (lkTwoZoneExt_to_liveHeapInv lkDecExtCoreSpec)
open UnivTcWhnfDeepWpBase (LkLiveObjAtH rcAdd1 rcSupp)
open UnivTcTotalTermBase (LiveLctxChainMemSafe LiveLctxEntryMemSafe)
open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2SimpleIndSafeDeclRec5c leaked arch imports: {arch.toList}"

public section

/-! ## 1. Small Bag, Rule-List & Join/Loop Invariants -/

private theorem v2_dr_bagPrefix_split_last {xs : List (BitVec 64)} {n : Nat}
    (hlt : n < xs.length) :
    v2BagOfArrPrefix (n + 1) xs =
      bagAdd (v2BagOfOptPtr (xs[n]'hlt)) (v2BagOfArrPrefix n xs) := by
  funext q
  have h1 := v2_bagOfArrPrefix_set_append (arr := xs) (n := n) (x := xs[n]'hlt) hlt q
  rw [List.set_getElem_self] at h1
  exact h1

private theorem v2_dr_bagPrefix_set_ge {xs : List (BitVec 64)} {k i : Nat} {v : BitVec 64}
    (hle : k ≤ i) : v2BagOfArrPrefix k (xs.set i v) = v2BagOfArrPrefix k xs := by
  induction k generalizing xs i with
  | zero => rfl
  | succ k ih =>
    cases xs with
    | nil => rfl
    | cons x tl =>
      cases i with
      | zero => omega
      | succ i' =>
        simp only [List.set_cons_succ, v2BagOfArrPrefix]
        rw [ih (by omega)]

private theorem v2_dr_rule_mono {H H' : LkHeapMap} {S : BitVec 64 → Prop}
    {r : LkRecursorRule} {p : BitVec 64}
    (hle : LkHeapLeOn (HeapReach H S) H H') (hp : HeapReach H S p)
    (hL : LkRecursorRule.Realizes H LkPersistMap.empty r p) :
    LkRecursorRule.Realizes H' LkPersistMap.empty r p := by
  rcases hL with ⟨cnmP, nfP, rhsP, hc, hcnm, hnf, hrhs⟩
  have ⟨h1, _, _, _⟩ := v2_ctor_obj_cell64 (rt := 0#64) hc (k := 0) (by simp) (by simp)
  have ⟨h2, _, _, _⟩ := v2_ctor_obj_cell64 (rt := 0#64) hc (k := 1) (by simp) (by simp)
  have ⟨h3, _, _, _⟩ := v2_ctor_obj_cell64 (rt := 0#64) hc (k := 2) (by simp) (by simp)
  exact ⟨cnmP, nfP, rhsP,
    lkTwoZoneCtor_monoOn hle.to_lkHeapMonoOn hp hc,
    liveNameIn_mono_on hle v2Step (TwoZoneReach.step hp h1) hcnm,
    liveNatIn_mono_on hle (TwoZoneReach.step hp h2) hnf,
    liveExprIn_mono_on hle v2Step (TwoZoneReach.step hp h3) hrhs⟩

private theorem v2_dr_ctor_list_mono {H H' : LkHeapMap} {S : BitVec 64 → Prop}
    {cs : List LkConstructor} {p : BitVec 64}
    (hle : LkHeapLeOn (HeapReach H S) H H') (hp : HeapReach H S p)
    (hL : LkListRealizes H LkPersistMap.empty (LkConstructor.Realizes H LkPersistMap.empty) cs p) :
    LkListRealizes H' LkPersistMap.empty (LkConstructor.Realizes H' LkPersistMap.empty) cs p :=
  lkListRealizes_monoOn hle.to_lkHeapMonoOn v2Step
    (fun _ _ hR h => by
      rcases h with ⟨nmP, tyP, hc, hnm, hty⟩
      have ⟨h1, _, _, _⟩ := v2_ctor_obj_cell64 (rt := 0#64) hc (k := 0) (by simp) (by simp)
      have ⟨h2, _, _, _⟩ := v2_ctor_obj_cell64 (rt := 0#64) hc (k := 1) (by simp) (by simp)
      exact ⟨nmP, tyP, lkTwoZoneCtor_monoOn hle.to_lkHeapMonoOn hR hc,
        liveNameIn_mono_on hle v2Step (TwoZoneReach.step hR h1) hnm,
        liveExprIn_mono_on hle v2Step (TwoZoneReach.step hR h2) hty⟩)
    hp hL

/-- Join postcondition at exit of `if (st->has_large_elim != 0u)` in Pass 5c-rules. -/
@[expose] def v2DrPass5cJoinPost
    (st rt pool envRaw stRaw lh0 ln0 nparams indName indConst ngPfx ngIdx0 nindices levels recNm
      tmpFv0 lparams origTy ctors elimLvl nAdd0 lh1 ln1 mC1 nMin1 nIdxInit1 mMaj1 recTy recLps :
      BitVec 64)
    (tmpErr0 isK hasLE : BitVec 32)
    (params ta0 minors0 ti0 ui0 bu0 uv0 vv0 xs0 indices0 added0 rulesArr0
      minors1 ti1 indices1 lctxN1 : List (BitVec 64))
    (H0 H1 : LkHeapMap) (ext0 : AllocMap) (ed0 : LkDecodeEnvData)
    (rest : Bag) (recTyE : LkExpr) (recLpsV : List LkName) (F : Mem 64 → Prop) :
    Tup Val [i64, i64] → Mem 64 → Prop :=
  let Rbase := bagAdd (v2BagOfOptPtr ngPfx) rest
  let Radded := bagAdd (v2BagOfArrPrefix nMin1.toNat minors1)
    (bagAdd (v2BagOfArrPrefix nIdxInit1.toNat indices1)
      (bagAdd (v2BagOfOptPtr mC1) (v2BagOfOptPtr mMaj1)))
  let Rbase1 := bagAdd Radded Rbase
  fun (_, rulesF, ()) mF =>
    ∃ (ngF tmpFvF : BitVec 64) (teF : BitVec 32)
      (taF uiF buF uvF vvF xsF rulesArrF : List (BitVec 64))
      (HF : LkHeapMap) (extF : AllocMap) (tdF : LkDecodeTcStateData)
      (rulesV : List LkRecursorRule),
      taF.length = 32 ∧ uiF.length = 16 ∧ buF.length = 64 ∧ uvF.length = 64 ∧
      vvF.length = 64 ∧ xsF.length = 32 ∧ rulesArrF.length = 64 ∧
      ngF.toNat ≤ ngIdx0.toNat + 2600000 ∧
      LkHeapLeOn (HeapReach H0 (rcSupp Rbase)) H0 HF ∧
      LkHeapLeOn (HeapReach H1 (rcSupp Rbase1)) H1 HF ∧
      (∀ q c, (q = stRaw ∨ q = envRaw ∨
      ∀ mX, v2IndTcOuterMem st rt pool envRaw stRaw lh0 ln0 tmpErr0
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngIdx0 nindices params ta0
          (v2RecBuildExtraMem st levels recNm 0#64 0#64 tmpFv0 minors0 ti0 ui0 bu0 uv0 vv0 xs0
            (v2RecFullExtraMem st lparams origTy ctors elimLvl isK hasLE 0#64 0#64 nAdd0
              indices0 added0 rulesArr0 F))) mX → q ∈ mX) →
        q ≠ 0#64 ∧ 16 ≤ c ∧ q.toNat + c < 2 ^ 64 → ext0 q = some c → extF q = some c) ∧
      LiveExprIn HF recTy recTyE ∧ LiveLpsIn HF recLps recLpsV ∧
      rulesF ≠ 0#64 ∧
      LkListRealizes HF LkPersistMap.empty (LkRecursorRule.Realizes HF LkPersistMap.empty)
        rulesV rulesF ∧
      v2IndTcPre st rt pool envRaw stRaw lh1 ln1 teF HF extF ed0 tdF lctxN1
        (bagAdd (v2BagOfOptPtr rulesF) (bagAdd (v2BagOfOptPtr recLps)
          (bagAdd (v2BagOfOptPtr recTy) Rbase1)))
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngF nindices params taF
          (v2RecBuildExtraMem st levels recNm mC1 nMin1 tmpFvF minors1 ti1 uiF buF uvF vvF xsF
            (v2RecFullExtraMem st lparams origTy ctors elimLvl isK hasLE nIdxInit1 mMaj1 nAdd0
              indices1 added0 rulesArrF F))) mF

/-- Loop-1 invariant (`while (lk_is_scalar(cs) == 0u)`) in Pass 5c-rules. -/
@[expose] def v2DrPass5cBuildInv
    (st rt pool envRaw stRaw lh0 ln0 nparams indName indConst ngPfx ngIdx0 nindices levels recNm
      tmpFv0 lparams origTy ctors elimLvl nAdd0 lh1 ln1 mC1 nMin1 nIdxInit1 mMaj1 recTy recLps
      recLvls : BitVec 64)
    (tmpErr0 isK hasLE : BitVec 32)
    (params ta0 minors0 ti0 ui0 bu0 uv0 vv0 xs0 indices0 added0 rulesArr0
      minors1 ti1 indices1 lctxN1 : List (BitVec 64))
    (H0 H1 : LkHeapMap) (ext0 : AllocMap) (ed0 : LkDecodeEnvData)
    (rest : Bag) (recTyE : LkExpr) (recLpsV : List LkName) (recLvlUs : List LkLevel)
    (ctorList : List LkConstructor) (F : Mem 64 → Prop) :
    (BitVec 64 × BitVec 64 × List LkConstructor × BitVec 64 × BitVec 64 × BitVec 32 ×
      List (BitVec 64) × List (BitVec 64) × List (BitVec 64) × List (BitVec 64) ×
      List (BitVec 64) × List (BitVec 64) × List (BitVec 64) ×
      LkHeapMap × AllocMap × LkDecodeTcStateData) → Mem 64 → Prop :=
  let Rbase := bagAdd (v2BagOfOptPtr ngPfx) rest
  let Radded := bagAdd (v2BagOfArrPrefix nMin1.toNat minors1)
    (bagAdd (v2BagOfArrPrefix nIdxInit1.toNat indices1)
      (bagAdd (v2BagOfOptPtr mC1) (v2BagOfOptPtr mMaj1)))
  let Rbase1 := bagAdd Radded Rbase
  fun ⟨cidx, cs, remC, ngI, tmpFvI, teI, taI, uiI, buI, uvI, vvI, xsI, rArrI, HI, extI, tdI⟩ mI =>
    taI.length = 32 ∧ uiI.length = 16 ∧ buI.length = 64 ∧ uvI.length = 64 ∧
    vvI.length = 64 ∧ xsI.length = 32 ∧ rArrI.length = 64 ∧
    cidx.toNat + remC.length = ctorList.length ∧
    ngI.toNat + remC.length * 20000 ≤ ngIdx0.toNat + 2600000 ∧
    (∀ c ∈ remC, nparams.toNat ≤ v2ForallArity c.type ∧ v2ForallArity c.type ≤ nparams.toNat + 64) ∧
    LkListRealizes HI LkPersistMap.empty (LkConstructor.Realizes HI LkPersistMap.empty) remC cs ∧
    HeapReach HI (rcSupp Rbase) cs ∧
    LkHeapLeOn (HeapReach H0 (rcSupp Rbase)) H0 HI ∧
    LkHeapLeOn (HeapReach H1 (rcSupp Rbase1)) H1 HI ∧
    (∀ q c, (q = stRaw ∨ q = envRaw ∨
      ∀ mX, v2IndTcOuterMem st rt pool envRaw stRaw lh0 ln0 tmpErr0
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngIdx0 nindices params ta0
        (v2RecBuildExtraMem st levels recNm 0#64 0#64 tmpFv0 minors0 ti0 ui0 bu0 uv0 vv0 xs0
          (v2RecFullExtraMem st lparams origTy ctors elimLvl isK hasLE 0#64 0#64 nAdd0
            indices0 added0 rulesArr0 F))) mX → q ∈ mX) →
      q ≠ 0#64 ∧ 16 ≤ c ∧ q.toNat + c < 2 ^ 64 → ext0 q = some c → extI q = some c) ∧
    LiveExprIn HI recTy recTyE ∧ LiveLpsIn HI recLps recLpsV ∧
    LiveLevelsIn HI recLvls recLvlUs ∧
    (∀ k (_hk : k < cidx.toNat) (hkl : k < rArrI.length),
      ∃ r0 : LkRecursorRule, LkRecursorRule.Realizes HI LkPersistMap.empty r0 (rArrI[k]'hkl)) ∧
    v2IndTcPre st rt pool envRaw stRaw lh1 ln1 teI HI extI ed0 tdI lctxN1
      (bagAdd (v2BagOfArrPrefix cidx.toNat rArrI)
        (bagAdd (v2BagOfOptPtr recLvls) (bagAdd (v2BagOfOptPtr recLps)
          (bagAdd (v2BagOfOptPtr recTy) Rbase1))))
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngI nindices params taI
        (v2RecBuildExtraMem st levels recNm mC1 nMin1 tmpFvI minors1 ti1 uiI buI uvI vvI xsI
          (v2RecFullExtraMem st lparams origTy ctors elimLvl isK hasLE nIdxInit1 mMaj1 nAdd0
            indices1 added0 rArrI F))) mI

/-- Exact continuation at the `then` branch (`has_large_elim != 0`) of Pass 5c-rules. -/
@[expose] def v2DrPass5cThenExpr (st rt recTy recLps recLvls ctors : BitVec 64)
    (J : Cont [i64, i64]) : Expr Val Cont [i32] :=
  v2KLoad (t := i64) ctors (v2DrSkip 1 (v2KJnzT (v2DrSkip 3
    (v2KGrpE (ts := [i64, i64]) J
      (v2KCall (bs := [i64]) (1#64, ()) (v2DrPass5cRulesExpr st rt recTy recLps recLvls))))))

/-- Exact continuation at the `nil` exit of Loop 1 (`lk_dec(rt, rec_lvls)` + reverse-cons loop). -/
@[expose] def v2DrPass5cRevExpr (st rt recTy recLps recLvls cidx cs : BitVec 64)
    (J : Cont [i64, i64]) : Expr Val Cont [i32] :=
  v2DrSkip 3
    (v2KGrpB0 (ts := [i64, i64]) (fun _ _ => True) (cs, cidx, ())
      (v2DrPass5cThenExpr st rt recTy recLps recLvls 0#64 J))

/-- Exact continuation inside Loop 1 (`cons` branch: `lk_ctor_get(cs, 0)` + `build_rule` + store).
-/
@[expose] def v2DrPass5cBuildStepExpr (st rt recTy recLps recLvls cidx cs : BitVec 64)
    (J : Cont [i64, i64]) (L1 : Cont [i64, i64]) : Expr Val Cont [i32] :=
  v2KJnzT
    (v2DrSkip 2
      (v2KGrpB0 (ts := [i64, i64]) L1 (cs, cidx, ())
        (v2DrPass5cThenExpr st rt recTy recLps recLvls 0#64 J)))

/-! ## 2. Reverse-Cons Loop (`v2_dr_pass5c_rev_loop_wp`) -/

theorem v2_dr_pass5c_rev_loop_wp {Γ : Env} {Q : Post [i32]}
    {st rt pool envRaw stRaw lh0 ln0 nparams indName indConst ngPfx ngIdx0 nindices levels recNm
      tmpFv0 lparams origTy ctors elimLvl nAdd0 lh1 ln1 ngI mC1 nMin1 tmpFvI nIdxInit1 mMaj1
      recTy recLps recLvls cidx : BitVec 64}
    {tmpErr0 isK hasLE teI : BitVec 32}
    {params ta0 minors0 ti0 ui0 bu0 uv0 vv0 xs0 indices0 added0 rulesArr0
      taI minors1 ti1 uiI buI uvI vvI xsI indices1 rArrI lctxN1 : List (BitVec 64)}
    {H0 H1 HI : LkHeapMap} {ext0 extI : AllocMap} {ed0 : LkDecodeEnvData}
    {tdI : LkDecodeTcStateData}
    {rest : Bag} {recTyE : LkExpr} {recLpsV : List LkName} {ctorList : List LkConstructor}
    {F : Mem 64 → Prop} {J : Cont [i64, i64]} {mI : Mem 64}
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec)
    (hDecArr : Γ.Has "lk_v2_ind_dec_arr" lkV2IndDecArrSpec)
    (hConsRule : Γ.Has "lk_list_cons"
      (v2ListConsSpec (fun H p r => LkRecursorRule.Realizes H LkPersistMap.empty r p)))
    (htaI : taI.length = 32) (hmin1 : minors1.length = 64) (hti1 : ti1.length = 16)
    (huiI : uiI.length = 16) (hbuI : buI.length = 64) (huvI : uvI.length = 64)
    (hvvI : vvI.length = 64) (hxsI : xsI.length = 32) (hidx1 : indices1.length = 16)
    (hadd0 : added0.length = 68) (hrulI : rArrI.length = 64)
    (hnIdxLe : nIdxInit1.toNat ≤ nindices.toNat) (hnMinLe : nMin1.toNat ≤ ctorList.length)
    (hcidxLe : cidx.toNat ≤ 64) (hngILe : ngI.toNat ≤ ngIdx0.toNat + 2600000)
    (hAddLive0 : ∀ k (_hk : k < nAdd0.toNat) (hkl : k < added0.length),
      ∃ nm, LiveNameIn H0 (added0[k]'hkl) nm ∧
        HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) rest)) (added0[k]'hkl))
    (hRecTyNe : recTy ≠ 0#64) (hRecTyI : LiveExprIn HI recTy recTyE)
    (hRecLpsNe : recLps ≠ 0#64) (hRecLpsI : LiveLpsIn HI recLps recLpsV)
    (hRecLvlsNe : recLvls ≠ 0#64)
    (hle0I : LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) rest))) H0 HI)
    (hle1I : LkHeapLeOn (HeapReach H1 (rcSupp (bagAdd (bagAdd (v2BagOfArrPrefix nMin1.toNat minors1)
      (bagAdd (v2BagOfArrPrefix nIdxInit1.toNat indices1)
        (bagAdd (v2BagOfOptPtr mC1) (v2BagOfOptPtr mMaj1))))
      (bagAdd (v2BagOfOptPtr ngPfx) rest)))) H1 HI)
    (hKeepI : ∀ q c, (q = stRaw ∨ q = envRaw ∨
      ∀ mX, v2IndTcOuterMem st rt pool envRaw stRaw lh0 ln0 tmpErr0
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngIdx0 nindices params ta0
        (v2RecBuildExtraMem st levels recNm 0#64 0#64 tmpFv0 minors0 ti0 ui0 bu0 uv0 vv0 xs0
          (v2RecFullExtraMem st lparams origTy ctors elimLvl isK hasLE 0#64 0#64 nAdd0
            indices0 added0 rulesArr0 F))) mX → q ∈ mX) →
      q ≠ 0#64 ∧ 16 ≤ c ∧ q.toNat + c < 2 ^ 64 → ext0 q = some c → extI q = some c)
    (hrArrOkI : ∀ k (_hk : k < cidx.toNat) (hkl : k < rArrI.length),
      ∃ r0 : LkRecursorRule, LkRecursorRule.Realizes HI LkPersistMap.empty r0 (rArrI[k]'hkl))
    (hTcI : v2IndTcPre st rt pool envRaw stRaw lh1 ln1 teI HI extI ed0 tdI lctxN1
      (bagAdd (v2BagOfArrPrefix cidx.toNat rArrI)
        (bagAdd (v2BagOfOptPtr recLvls) (bagAdd (v2BagOfOptPtr recLps)
          (bagAdd (v2BagOfOptPtr recTy)
            (bagAdd (bagAdd (v2BagOfArrPrefix nMin1.toNat minors1)
              (bagAdd (v2BagOfArrPrefix nIdxInit1.toNat indices1)
                (bagAdd (v2BagOfOptPtr mC1) (v2BagOfOptPtr mMaj1))))
              (bagAdd (v2BagOfOptPtr ngPfx) rest))))))
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngI nindices params taI
        (v2RecBuildExtraMem st levels recNm mC1 nMin1 tmpFvI minors1 ti1 uiI buI uvI vvI xsI
          (v2RecFullExtraMem st lparams origTy ctors elimLvl isK hasLE nIdxInit1 mMaj1 nAdd0
            indices1 added0 rArrI F))) mI)
    (hJ : ∀ xs m, v2DrPass5cJoinPost st rt pool envRaw stRaw lh0 ln0 nparams indName indConst
      ngPfx ngIdx0 nindices levels recNm tmpFv0 lparams origTy ctors elimLvl nAdd0 lh1 ln1 mC1
      nMin1 nIdxInit1 mMaj1 recTy recLps tmpErr0 isK hasLE params ta0 minors0 ti0 ui0 bu0 uv0 vv0
      xs0 indices0 added0 rulesArr0 minors1 ti1 indices1 lctxN1 H0 H1 ext0 ed0 rest recTyE
      recLpsV F xs m → J xs m)
    (hQ : ∀ (rc te' : BitVec 32) (lh' ln' ng' mC' nMin' tmpFv' nIdxInit' mMaj' nAdd' : BitVec 64)
      (ta' minors' ti' ui' bu' uv' vv' xs' indices' added' rulesArr' lctxN' : List (BitVec 64))
      (H' : LkHeapMap) (ext' : AllocMap) (ed' : LkDecodeEnvData) (td' : LkDecodeTcStateData)
      (m' : Mem 64),
      let Radded := bagAdd (v2BagOfArrPrefix nMin'.toNat minors')
        (bagAdd (v2BagOfArrPrefix nIdxInit'.toNat indices')
          (bagAdd (v2BagOfOptPtr mC') (v2BagOfOptPtr mMaj')))
      let Rbase' := bagAdd Radded (bagAdd (v2BagOfOptPtr ngPfx) rest)
      ta'.length = 32 → minors'.length = 64 → ti'.length = 16 → ui'.length = 16 →
      bu'.length = 64 → uv'.length = 64 → vv'.length = 64 → xs'.length = 32 →
      indices'.length = 16 → added'.length = 68 → rulesArr'.length = 64 →
      nIdxInit'.toNat ≤ nindices.toNat → nMin'.toNat ≤ ctorList.length →
      nAdd'.toNat ≤ nAdd0.toNat + 1 → ng'.toNat ≤ ngIdx0.toNat + 2600000 →
      LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) rest))) H0 H' →
      (∀ q c, (q = stRaw ∨ q = envRaw ∨
      ∀ mX, v2IndTcOuterMem st rt pool envRaw stRaw lh0 ln0 tmpErr0
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngIdx0 nindices params ta0
          (v2RecBuildExtraMem st levels recNm 0#64 0#64 tmpFv0 minors0 ti0 ui0 bu0 uv0 vv0 xs0
            (v2RecFullExtraMem st lparams origTy ctors elimLvl isK hasLE 0#64 0#64 nAdd0
              indices0 added0 rulesArr0 F))) mX → q ∈ mX) →
        q ≠ 0#64 ∧ 16 ≤ c ∧ q.toNat + c < 2 ^ 64 → ext0 q = some c → ext' q = some c) →
      (∀ k (_hk : k < nAdd'.toNat) (hkl : k < added'.length),
        ∃ nm, LiveNameIn H' (added'[k]'hkl) nm ∧
          HeapReach H' (rcSupp Rbase') (added'[k]'hkl)) →
      (rc = 0#32 →
        (∃ mCFid, LiveExprIn H' mC' (.fvar mCFid) ∧ HeapReach H' (rcSupp Rbase') mC') ∧
        (∀ k (_hk : k < nMin'.toNat) (hkl : k < minors'.length),
          ∃ fid, LiveExprIn H' (minors'[k]'hkl) (.fvar fid) ∧
            HeapReach H' (rcSupp Rbase') (minors'[k]'hkl))) →
      v2IndTcPre st rt pool envRaw stRaw lh' ln' te' H' ext' ed' td' lctxN' Rbase'
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng' nindices params ta'
          (v2RecBuildExtraMem st levels recNm mC' nMin' tmpFv' minors' ti' ui' bu' uv' vv' xs'
            (v2RecFullExtraMem st lparams origTy ctors elimLvl isK hasLE nIdxInit' mMaj' nAdd'
              indices' added' rulesArr' F))) m' →
      Q (rc, ()) m') :
    wp Γ Q (fun _ _ _ _ => False) (v2DrPass5cRevExpr st rt recTy recLps recLvls cidx 1#64 J)
      mI := by
  let Rbase := bagAdd (v2BagOfOptPtr ngPfx) rest
  let Radded := bagAdd (v2BagOfArrPrefix nMin1.toNat minors1)
    (bagAdd (v2BagOfArrPrefix nIdxInit1.toNat indices1)
      (bagAdd (v2BagOfOptPtr mC1) (v2BagOfOptPtr mMaj1)))
  let Rbase1 := bagAdd Radded Rbase
  have hAddOk : ∀ (H' : LkHeapMap), LkHeapLeOn (HeapReach H0 (rcSupp Rbase)) H0 H' →
      ∀ k (_hk : k < nAdd0.toNat) (hkl : k < added0.length),
        ∃ nm, LiveNameIn H' (added0[k]'hkl) nm ∧ HeapReach H' (rcSupp Rbase1) (added0[k]'hkl) := by
    intro H' hle0' k hk hkl
    obtain ⟨nm, hL, hR⟩ := hAddLive0 k hk hkl
    exact ⟨nm, liveNameIn_mono_on hle0' v2Step hR hL,
      heapReach_mono_roots (fun q hq => by
        simp only [rcSupp, Rbase1, Radded, Rbase, bagAdd] at hq ⊢; omega)
        (v2RMono hle0' hR)⟩
  conv => arg 4; whnf
  have hTcI_d := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr recLvls)
    (bagAdd (v2BagOfArrPrefix cidx.toNat rArrI)
      (bagAdd (v2BagOfOptPtr recLps) (bagAdd (v2BagOfOptPtr recTy) Rbase1))))
    (fun q => by simp only [Rbase1, Radded, Rbase, bagAdd]; omega) hTcI
  apply wp_call_of_spec; dsimp only [vals, Arg.val]
  refine v2_pos_dec_extra_step hDec hRecLvlsNe hTcI_d fun _ H2 m2 hleI2 hTc2 => ?_
  have hleI2_r : LkHeapLeOn (HeapReach HI (rcSupp Rbase1)) HI H2 :=
    hleI2.anti fun p hp => heapReach_mono_roots
      (fun q hq => by simp only [rcSupp, Rbase1, Radded, Rbase, bagAdd] at hq ⊢; omega) hp
  have hle02 : LkHeapLeOn (HeapReach H0 (rcSupp Rbase)) H0 H2 :=
    lkHeapLeOn_reach_trans hle0I
      (hleI2_r.anti fun p hp => heapReach_mono_roots
        (fun q hq => by simp only [rcSupp, Rbase1, Radded, Rbase, bagAdd] at hq ⊢; omega) hp)
  have hle12 : LkHeapLeOn (HeapReach H1 (rcSupp Rbase1)) H1 H2 :=
    lkHeapLeOn_reach_trans hle1I hleI2_r
  have hRecTy2 := liveExprIn_mono_on hleI2 v2Step
    (TwoZoneReach.root (by
      simp only [rcSupp, bagAdd, v2BagOfOptPtr, hRecTyNe, ↓reduceIte, bagSingle]; omega)) hRecTyI
  have hRecLps2 := liveLpsIn_mono_on hleI2 v2Step
    (TwoZoneReach.root (by
      simp only [rcSupp, bagAdd, v2BagOfOptPtr, hRecLpsNe, ↓reduceIte, bagSingle]; omega)) hRecLpsI
  have hrArrOk2 : ∀ k (_hk : k < cidx.toNat) (hkl : k < rArrI.length),
      ∃ r0 : LkRecursorRule, LkRecursorRule.Realizes H2 LkPersistMap.empty r0 (rArrI[k]'hkl) := by
    intro k hk hkl; obtain ⟨r0, hr0⟩ := hrArrOkI k hk hkl
    have hne : rArrI[k]'hkl ≠ 0#64 := by rcases hr0 with ⟨_, _, _, hc, _⟩; exact hc.1
    have hR := v2_rec_arr_in_bag hk hkl hne
    exact ⟨r0, v2_dr_rule_mono hleI2 (TwoZoneReach.root (by simp only [rcSupp, bagAdd]; omega)) hr0⟩
  have hTc2_nil : v2IndTcPre st rt pool envRaw stRaw lh1 ln1 teI H2 extI ed0 tdI lctxN1
      (bagAdd (v2BagOfArrPrefix cidx.toNat rArrI)
        (bagAdd (v2BagOfOptPtr 1#64) (bagAdd (v2BagOfOptPtr recLps)
          (bagAdd (v2BagOfOptPtr recTy) Rbase1))))
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngI nindices params taI
        (v2RecBuildExtraMem st levels recNm mC1 nMin1 tmpFvI minors1 ti1 uiI buI uvI vvI xsI
          (v2RecFullExtraMem st lparams origTy ctors elimLvl isK hasLE nIdxInit1 mMaj1 nAdd0
            indices1 added0 rArrI F))) m2 := by
    have hInvS := v2HeapInv_add_scalar (s := 1#64) hTc2.2.2.2.2.2.2.2.2.1 (Or.inr (by decide))
    have hEq : rcAdd1 (bagAdd tdI.bag (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lh1)
        (bagAdd (v2BagOfArrPrefix cidx.toNat rArrI)
          (bagAdd (v2BagOfOptPtr recLps) (bagAdd (v2BagOfOptPtr recTy) Rbase1)))))) 1#64 =
        bagAdd tdI.bag (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lh1)
          (bagAdd (v2BagOfArrPrefix cidx.toNat rArrI)
            (bagAdd (v2BagOfOptPtr 1#64) (bagAdd (v2BagOfOptPtr recLps)
              (bagAdd (v2BagOfOptPtr recTy) Rbase1)))))) := by
      funext q; simp only [rcAdd1, bagAdd, v2BagOfOptPtr]
      have h10 : (1#64 : BitVec 64) ≠ 0#64 := by decide
      rw [ite_eq_right h10]; simp only [bagSingle]
      by_cases hq1 : q = 1#64
      · subst hq1; simp; omega
      · simp [hq1]
    exact ⟨hTc2.1, hTc2.2.1, hTc2.2.2.1, hTc2.2.2.2.1, hTc2.2.2.2.2.1, hTc2.2.2.2.2.2.1,
      hTc2.2.2.2.2.2.2.1, hTc2.2.2.2.2.2.2.2.1, hEq ▸ hInvS, hTc2.2.2.2.2.2.2.2.2.2.1,
      hTc2.2.2.2.2.2.2.2.2.2.2.1, hTc2.2.2.2.2.2.2.2.2.2.2.2⟩
  let invR : (BitVec 64 × BitVec 64 × List LkRecursorRule × List (BitVec 64) × LkHeapMap) →
      Mem 64 → Prop :=
    fun ⟨rj, rulesR, rulesVR, rArrR, HR⟩ mR =>
      rArrR.length = 64 ∧ rj.toNat ≤ cidx.toNat ∧
      LkHeapLeOn (HeapReach H0 (rcSupp Rbase)) H0 HR ∧
      LkHeapLeOn (HeapReach H1 (rcSupp Rbase1)) H1 HR ∧
      LiveExprIn HR recTy recTyE ∧ LiveLpsIn HR recLps recLpsV ∧
      rulesR ≠ 0#64 ∧
      LkListRealizes HR LkPersistMap.empty (LkRecursorRule.Realizes HR LkPersistMap.empty)
        rulesVR rulesR ∧
      (∀ k (_hk : k < rj.toNat) (hkl : k < rArrR.length),
        ∃ r0 : LkRecursorRule, LkRecursorRule.Realizes HR LkPersistMap.empty r0 (rArrR[k]'hkl)) ∧
      v2IndTcPre st rt pool envRaw stRaw lh1 ln1 teI HR extI ed0 tdI lctxN1
        (bagAdd (v2BagOfArrPrefix rj.toNat rArrR)
          (bagAdd (v2BagOfOptPtr rulesR) (bagAdd (v2BagOfOptPtr recLps)
            (bagAdd (v2BagOfOptPtr recTy) Rbase1))))
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngI nindices params taI
          (v2RecBuildExtraMem st levels recNm mC1 nMin1 tmpFvI minors1 ti1 uiI buI uvI vvI xsI
            (v2RecFullExtraMem st lparams origTy ctors elimLvl isK hasLE nIdxInit1 mMaj1 nAdd0
              indices1 added0 rArrR F))) mR
  refine wp_while_record (ts := [i64, i64])
    (α := BitVec 64 × BitVec 64 × List LkRecursorRule × List (BitVec 64) × LkHeapMap)
    (fun s => (s.2.1, s.1, ())) (fun s => s.1.toNat) (fun _ => True) invR emp
    (fun _L hL => hL (cidx, 1#64, [], rArrI, H2) m2 trivial (by
      rw [sep_emp]
      exact ⟨hrulI, Nat.le_refl _, hle02, hle12, hRecTy2, hRecLps2, by decide, rfl,
        hrArrOk2, hTc2_nil⟩))
    fun L2 ⟨rj, rulesR, rulesVR, rArrR, HR⟩ mR _ hmR ih2 => ?_
  rw [sep_emp] at hmR
  rcases hmR with ⟨hrulR, hrjLe, hle0R, hle1R, hRecTyR, hRecLpsR, hRulesNeR, hRulesLR,
    hrArrOkR, hTcR⟩
  dsimp only [Blocks.get]
  by_cases hrj0 : rj = 0#64
  · subst hrj0
    sym => fsteps; ftactic =>
      have hTcR' := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr rulesR)
        (bagAdd (v2BagOfOptPtr recLps) (bagAdd (v2BagOfOptPtr recTy) Rbase1)))
        (fun q => by
          simp only [BitVec.toNat_ofNat, Nat.zero_mod, v2BagOfArrPrefix, bagAdd,
            bagEmpty]; omega) hTcR
      exact ⟨ngI, tmpFvI, teI, taI, uiI, buI, uvI, vvI, xsI, rArrR, HR, extI, tdI, rulesVR,
         htaI, huiI, hbuI, huvI, hvvI, hxsI, hrulR, hngILe,
         hle0R, hle1R, hKeepI, hRecTyR, hRecLpsR, hRulesNeR, hRulesLR, hTcR'⟩
  · have hrjPos : 0 < rj.toNat := by bv_omega
    let rj' : BitVec 64 := rj - 1#64
    have hrj'Nat : rj'.toNat = rj.toNat - 1 := by
      simp only [rj']; bv_omega
    have hrj'Lt : rj'.toNat < rArrR.length := by omega
    have hrj'LtRj : rj'.toNat < rj.toNat := by omega
    obtain ⟨r0, hr0L⟩ := hrArrOkR rj'.toNat hrj'LtRj hrj'Lt
    have hr0Ne : rArrR[rj'.toNat]'hrj'Lt ≠ 0#64 := by rcases hr0L with ⟨_, _, _, hc, _⟩; exact hc.1
    have hrj'Div : ((rj - 1#64) * 8#64).toNat / 8 = rj'.toNat := by
      simp only [rj']; bv_omega
    have hAddrEq : st + 4400#64 + BitVec.ofNat 64 (8 * rj'.toNat) =
        st + 4400#64 + (rj - 1#64) * 8#64 := by
      congr 1; apply BitVec.eq_of_toNat_eq; simp only [rj', BitVec.toNat_mul,
        BitVec.toNat_ofNat]; omega
    obtain ⟨_, hmR_cell⟩ : ∃ R, (cell64 (st + 4400#64 + (rj - 1#64) * 8#64)
        (rArrR[rj'.toNat]'hrj'Lt) ⋆ R) mR := by
      have hm := hTcR.2.2.2.2.2.2.2.2.2.2.2
      unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem
        v2RecFullExtraMem at hm
      obtain ⟨Rarr, hArr⟩ : ∃ R, (array64 (st + 4400#64) rArrR ⋆ R) mR := ⟨_, by fperm hm⟩
      rw [array64_focus (st + 4400#64) rArrR hrj'Lt, hAddrEq] at hArr
      exact ⟨_, by fperm hArr⟩
    sym => fsteps; ftactic =>
      clear hmR_cell
      have hBagSplit : v2BagOfArrPrefix rj.toNat rArrR =
          bagAdd (v2BagOfOptPtr (rArrR[rj'.toNat]'hrj'Lt)) (v2BagOfArrPrefix rj'.toNat rArrR) := by
        have hEqN : rj.toNat = rj'.toNat + 1 := by omega
        rw [hEqN]; exact v2_dr_bagPrefix_split_last hrj'Lt
      have hTcR_c := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr (rArrR[rj'.toNat]'hrj'Lt))
        (bagAdd (v2BagOfOptPtr rulesR) (bagAdd (v2BagOfArrPrefix rj'.toNat rArrR)
          (bagAdd (v2BagOfOptPtr recLps) (bagAdd (v2BagOfOptPtr recTy) Rbase1)))))
        (fun q => by rw [hBagSplit]; simp only [bagAdd]; omega) hTcR
      apply wp_call_of_spec; dsimp only [vals, Arg.val]
      refine v2_rec_list_cons_step hConsRule hr0Ne hRulesNeR hTcR_c hr0L hRulesLR
        fun node H3 m3 hleR3 hnodeL hTc3 => ?_
      have hleR3_r : LkHeapLeOn (HeapReach HR (rcSupp Rbase1)) HR H3 :=
        hleR3.anti fun p hp => heapReach_mono_roots
          (fun q hq => by simp only [rcSupp, Rbase1, Radded, Rbase, bagAdd] at hq ⊢; omega) hp
      have hle03 : LkHeapLeOn (HeapReach H0 (rcSupp Rbase)) H0 H3 :=
        lkHeapLeOn_reach_trans hle0R
          (hleR3_r.anti fun p hp => heapReach_mono_roots
            (fun q hq => by simp only [rcSupp, Rbase1, Radded, Rbase, bagAdd] at hq ⊢; omega) hp)
      have hle13 : LkHeapLeOn (HeapReach H1 (rcSupp Rbase1)) H1 H3 :=
        lkHeapLeOn_reach_trans hle1R hleR3_r
      have hRecTy3 := liveExprIn_mono_on hleR3 v2Step
        (TwoZoneReach.root (by
          simp only [rcSupp, bagAdd, v2BagOfOptPtr, hRecTyNe, ↓reduceIte,
            bagSingle]; omega)) hRecTyR
      have hRecLps3 := liveLpsIn_mono_on hleR3 v2Step
        (TwoZoneReach.root (by
          simp only [rcSupp, bagAdd, v2BagOfOptPtr, hRecLpsNe, ↓reduceIte,
            bagSingle]; omega)) hRecLpsR
      let rArr3 := rArrR.set rj'.toNat 0#64
      have hrul3 : rArr3.length = 64 := by simp [rArr3, hrulR]
      have hrArrOk3 : ∀ k (_hk : k < rj'.toNat) (hkl : k < rArr3.length),
          ∃ r0 : LkRecursorRule, LkRecursorRule.Realizes H3 LkPersistMap.empty r0
            (rArr3[k]'hkl) := by
        intro k hk hkl
        have hklR : k < rArrR.length := by omega
        have hget : rArr3[k]'hkl = rArrR[k]'hklR := by
          simp [rArr3, List.getElem_set_ne (by omega : rj'.toNat ≠ k)]
        rw [hget]
        obtain ⟨rk, hrkL⟩ := hrArrOkR k (by omega) hklR
        have hne : rArrR[k]'hklR ≠ 0#64 := by rcases hrkL with ⟨_, _, _, hc, _⟩; exact hc.1
        have hR := v2_rec_arr_in_bag hk hklR hne
        exact ⟨rk, v2_dr_rule_mono hleR3
          (TwoZoneReach.root (by simp only [rcSupp, bagAdd]; omega)) hrkL⟩
      have hBagSet : v2BagOfArrPrefix rj'.toNat rArrR = v2BagOfArrPrefix rj'.toNat rArr3 :=
        (v2_dr_bagPrefix_set_ge (Nat.le_refl _)).symm
      have hm3_arr : (array64 (st + 4400#64) rArrR ⋆
          (LkTwoZoneExtInv rt H3 LkPersistMap.empty extI ⋆
           tdI.mem (H3, extI) stRaw rt pool envRaw ⋆ ed0.mem (H3, extI) envRaw ⋆
           v2IndTcOuterMem st rt pool envRaw stRaw lh1 ln1 teI
             (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngI nindices params taI
               (v2RecBuildExtraMem st levels recNm mC1 nMin1 tmpFvI minors1 ti1 uiI buI uvI vvI xsI
                 (cell64 (st + 40#64) lparams ⋆ cell64 (st + 72#64) origTy ⋆
                  cell64 (st + 80#64) ctors ⋆ cell64 (st + 120#64) elimLvl ⋆
                  cell (t := i32) (st + 144#64) isK ⋆ cell (t := i32) (st + 156#64) hasLE ⋆
                  cell64 (st + 224#64) nIdxInit1 ⋆ cell64 (st + 232#64) mMaj1 ⋆
                  cell64 (st + 256#64) nAdd0 ⋆ array64 (st + 400#64) indices1 ⋆
                  array64 (st + 1040#64) added0 ⋆ F))))) m3 := by
        have hm := hTc3.2.2.2.2.2.2.2.2.2.2.2
        unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem
          v2RecFullExtraMem at hm
        unfold v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem; fperm hm
      rw [array64_focus (st + 4400#64) rArrR hrj'Lt, hAddrEq] at hm3_arr
      by_cases hnode0 : node = 0#64
      · subst hnode0
        sym => fsteps; ftactic =>
          rename_i m3s hm3s
          clear hm3_arr
          have hSetFocus : array64 (st + 4400#64) rArr3 =
              (cell64 (st + 4400#64 + (rj - 1#64) * 8#64) 0#64 ⋆
               (array64 (st + 4400#64) (rArrR.take rj'.toNat) ⋆
                array64 (st + 4400#64 + (rj - 1#64) * 8#64 + 8#64)
                  (rArrR.drop (rj'.toNat + 1)))) := by
            have hrj'Lt3 : rj'.toNat < rArr3.length := by simp [rArr3, hrj'Lt]
            rw [array64_focus (st + 4400#64) rArr3 hrj'Lt3, hAddrEq]
            simp [rArr3, List.take_set_of_le, List.drop_set_of_lt]
          have hTc3s : v2IndTcPre st rt pool envRaw stRaw lh1 ln1 teI H3 extI ed0 tdI lctxN1
              (bagAdd (v2BagOfOptPtr 0#64) (bagAdd (v2BagOfArrPrefix rj'.toNat rArr3)
                (bagAdd (v2BagOfOptPtr recLps) (bagAdd (v2BagOfOptPtr recTy) Rbase1))))
              (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngI nindices params taI
                (v2RecBuildExtraMem st levels recNm mC1 nMin1 tmpFvI minors1 ti1 uiI buI uvI vvI xsI
                  (v2RecFullExtraMem st lparams origTy ctors elimLvl isK hasLE nIdxInit1 mMaj1 nAdd0
                    indices1 added0 rArr3 F))) m3s :=
            v2_rec_full_tcPre_upd (lh2 := lh1) (ln2 := ln1) (ng2 := ngI) (mC2 := mC1)
              (nMin2 := nMin1) (tf2 := tmpFvI) (nIdx2 := nIdxInit1) (mMaj2 := mMaj1)
              (nAdd2 := nAdd0) (e2 := teI) (ta2 := taI) (min2 := minors1) (ti2 := ti1)
              (ui2 := uiI) (bu2 := buI) (uv2 := uvI) (vv2 := vvI) (xs2 := xsI)
              (idx2 := indices1) (add2 := added0) (rul2 := rArr3)
              rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by simp [rArr3])
              hTc3 hTc3.2.2.2.2.2.2.2.1 (by rw [← hBagSet]; exact hTc3.2.2.2.2.2.2.2.2.1)
              (by
                unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem
                  v2RecFullExtraMem
                rw [hSetFocus]
                unfold v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem at hm3s
                fperm hm3s)
          have hTc3s_d := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfArrPrefix rj'.toNat rArr3)
            (bagAdd (v2BagOfOptPtr recTy) (bagAdd (v2BagOfOptPtr recLps) Rbase1)))
            (fun q => by simp only [bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]; omega) hTc3s
          let rArr4 := List.replicate rj'.toNat 0#64 ++ rArr3.drop rj'.toNat
          have hrul4 : rArr4.length = 64 := by
            simp only [rArr4, List.length_append, List.length_replicate, List.length_drop,
              hrul3]; omega
          apply wp_call_of_spec; dsimp only [vals, Arg.val]
          refine v2_rec_dec_arr_step (F' := v2IndPosExtraMem st pool nparams indName indConst
              ngPfx ngI nindices params taI (v2RecBuildExtraMem st levels recNm mC1 nMin1 tmpFvI
                minors1 ti1 uiI buI uvI vvI xsI (v2RecFullExtraMem st lparams origTy ctors
                  elimLvl isK hasLE nIdxInit1 mMaj1 nAdd0 indices1 added0 rArr4 F)))
            hDecArr (by change rj'.toNat ≤ _; omega) (by rw [hrul3]; decide) hTc3s_d
            (fun mx => by
              unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem
                v2RecFullExtraMem
              constructor <;> (intro hm; fperm hm))
            (fun H' mx hm => by
              have h1 := sep_mono (fun _ => v2_pos_tc_mem_mono (HA := H3) (HB := H')) (by fperm hm)
              have h2 := sep_mono (fun _ => v2_pos_env_mem_mono (HA := H3) (HB := H')) (by fperm h1)
              unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem
                v2RecFullExtraMem
              fperm h2)
            (v2_rec_full_split_upd rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by omega)
              hTc3s_d.2.2.2.2.2.2.2.2.2.1)
            fun H4 m4 hle34 hTc4 => ?_
          apply wp_call_of_spec; dsimp only [vals, Arg.val]
          refine v2_pos_dec_extra_step hDec hRecTyNe hTc4 fun _ H5 m5 hle45 hTc5 => ?_
          apply wp_call_of_spec; dsimp only [vals, Arg.val]
          refine v2_pos_dec_extra_step hDec hRecLpsNe hTc5 fun _ H6 m6 hle56 hTc6 => ?_
          have hle36 : LkHeapLeOn (HeapReach H3 (rcSupp Rbase)) H3 H6 :=
            lkHeapLeOn_reach_trans
              (hle34.anti fun p hp => heapReach_mono_roots
                (fun q hq => by
                  simp only [rcSupp, Rbase1, Radded, Rbase, bagAdd] at hq ⊢; omega) hp)
              (lkHeapLeOn_reach_trans
                (hle45.anti fun p hp => heapReach_mono_roots
                  (fun q hq => by
                    simp only [rcSupp, Rbase1, Radded, Rbase, bagAdd] at hq ⊢; omega) hp)
                (hle56.anti fun p hp => heapReach_mono_roots
                  (fun q hq => by
                    simp only [rcSupp, Rbase1, Radded, Rbase, bagAdd] at hq ⊢; omega) hp))
          have hle06 := lkHeapLeOn_reach_trans hle03 hle36
          simp only [wp_ret, vals, Arg.val]
          exact hQ 15#32 teI lh1 ln1 ngI mC1 nMin1 tmpFvI nIdxInit1 mMaj1 nAdd0
            taI minors1 ti1 uiI buI uvI vvI xsI indices1 added0 rArr4 lctxN1
            H6 extI ed0 tdI m6 htaI hmin1 hti1 huiI hbuI huvI hvvI hxsI hidx1 hadd0 (by omega)
            hnIdxLe hnMinLe (by omega) hngILe hle06 hKeepI
            (hAddOk H6 hle06) (fun h => absurd h (by decide)) hTc6
      · sym => fsteps; ftactic =>
          rename_i m3s hm3s
          clear hm3_arr
          have hSetFocus : array64 (st + 4400#64) rArr3 =
              (cell64 (st + 4400#64 + (rj - 1#64) * 8#64) 0#64 ⋆
               (array64 (st + 4400#64) (rArrR.take rj'.toNat) ⋆
                array64 (st + 4400#64 + (rj - 1#64) * 8#64 + 8#64)
                  (rArrR.drop (rj'.toNat + 1)))) := by
            have hrj'Lt3 : rj'.toNat < rArr3.length := by simp [rArr3, hrj'Lt]
            rw [array64_focus (st + 4400#64) rArr3 hrj'Lt3, hAddrEq]
            simp [rArr3, List.take_set_of_le, List.drop_set_of_lt]
          have hTc3s : v2IndTcPre st rt pool envRaw stRaw lh1 ln1 teI H3 extI ed0 tdI lctxN1
              (bagAdd (v2BagOfOptPtr node) (bagAdd (v2BagOfArrPrefix rj'.toNat rArr3)
                (bagAdd (v2BagOfOptPtr recLps) (bagAdd (v2BagOfOptPtr recTy) Rbase1))))
              (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngI nindices params taI
                (v2RecBuildExtraMem st levels recNm mC1 nMin1 tmpFvI minors1 ti1 uiI buI uvI vvI xsI
                  (v2RecFullExtraMem st lparams origTy ctors elimLvl isK hasLE nIdxInit1 mMaj1 nAdd0
                    indices1 added0 rArr3 F))) m3s :=
            v2_rec_full_tcPre_upd (lh2 := lh1) (ln2 := ln1) (ng2 := ngI) (mC2 := mC1)
              (nMin2 := nMin1) (tf2 := tmpFvI) (nIdx2 := nIdxInit1) (mMaj2 := mMaj1)
              (nAdd2 := nAdd0) (e2 := teI) (ta2 := taI) (min2 := minors1) (ti2 := ti1)
              (ui2 := uiI) (bu2 := buI) (uv2 := uvI) (vv2 := vvI) (xs2 := xsI)
              (idx2 := indices1) (add2 := added0) (rul2 := rArr3)
              rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by simp [rArr3])
              hTc3 hTc3.2.2.2.2.2.2.2.1 (by rw [← hBagSet]; exact hTc3.2.2.2.2.2.2.2.2.1)
              (by
                unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem
                  v2RecFullExtraMem
                rw [hSetFocus]
                unfold v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem at hm3s
                fperm hm3s)
          have hTc3s_r := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfArrPrefix rj'.toNat rArr3)
            (bagAdd (v2BagOfOptPtr node) (bagAdd (v2BagOfOptPtr recLps)
              (bagAdd (v2BagOfOptPtr recTy) Rbase1))))
            (fun q => by simp only [bagAdd]; omega) hTc3s
          exact ih2 (rj', node, r0 :: rulesVR, rArr3, H3) m3s (by omega) trivial (by
            rw [sep_emp]
            exact ⟨hrul3, by omega, hle03, hle13, hRecTy3, hRecLps3, hnode0,
              hnodeL hnode0, hrArrOk3, hTc3s_r⟩)

/-! ## 3. Loop-1 Build-Rule Step (`v2_dr_pass5c_build_step_wp`) -/

theorem v2_dr_pass5c_build_step_wp {Γ : Env} {Q : Post [i32]}
    {st rt pool envRaw stRaw lh0 ln0 nparams indName indConst ngPfx ngIdx0 nindices levels recNm
      tmpFv0 lparams origTy ctors elimLvl nAdd0 lh1 ln1 ngI mC1 nMin1 tmpFvI nIdxInit1 mMaj1
      recTy recLps recLvls cidx cs cnstr tlP : BitVec 64}
    {tmpErr0 isK hasLE teI : BitVec 32}
    {params ta0 minors0 ti0 ui0 bu0 uv0 vv0 xs0 indices0 added0 rulesArr0
      taI minors1 ti1 uiI buI uvI vvI xsI indices1 rArrI lctxN1 : List (BitVec 64)}
    {H0 H1 HI : LkHeapMap} {ext0 extI : AllocMap} {ed0 : LkDecodeEnvData}
    {tdI : LkDecodeTcStateData}
    {rest : Bag} {indNm recNmV pfxNm : LkName} {indConstE recTyE : LkExpr}
    {recLpsV : List LkName} {recLvlUs : List LkLevel}
    {c0 : LkConstructor} {restC ctorList : List LkConstructor}
    {F : Mem 64 → Prop} {J L1 : Cont [i64, i64]} {mI : Mem 64}
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec)
    (hDecArr : Γ.Has "lk_v2_ind_dec_arr" lkV2IndDecArrSpec)
    (hBuildRule : Γ.Has "lk_v2_ind_build_rule" (lkV2IndBuildRuleSpec rt pool))
    (hNgNe : st + 192#64 ≠ 0#64) (hUiNe : st + 2480#64 ≠ 0#64)
    (hnpLe : nparams.toNat ≤ 16) (hniLe : nindices.toNat ≤ 16)
    (hctLen : ctorList.length ≤ 64) (hnMinEq : nMin1.toNat = ctorList.length)
    (hpL : params.length = 16)
    (hta0 : ta0.length = 32) (hmin0 : minors0.length = 64) (hti0 : ti0.length = 16)
    (hui0 : ui0.length = 16) (hbu0 : bu0.length = 64) (huv0 : uv0.length = 64)
    (hvv0 : vv0.length = 64) (hxs0 : xs0.length = 32) (hidx0 : indices0.length = 16)
    (hadd0 : added0.length = 68) (hrul0 : rulesArr0.length = 64)
    (htaI : taI.length = 32) (hmin1 : minors1.length = 64) (hti1 : ti1.length = 16)
    (huiI : uiI.length = 16) (hbuI : buI.length = 64) (huvI : uvI.length = 64)
    (hvvI : vvI.length = 64) (hxsI : xsI.length = 32) (hidx1 : indices1.length = 16)
    (hrulI : rArrI.length = 64)
    (hnIdxLe : nIdxInit1.toNat ≤ nindices.toNat)
    (hcidxEq : cidx.toNat + (c0 :: restC).length = ctorList.length)
    (hngIBud : ngI.toNat + (c0 :: restC).length * 20000 ≤ ngIdx0.toNat + 2600000)
    (hngMax : ngIdx0.toNat + 2600000 ≤ 0xFFFFFFFF)
    (hArRem : ∀ c ∈ c0 :: restC, nparams.toNat ≤ v2ForallArity c.type ∧
      v2ForallArity c.type ≤ nparams.toNat + 64)
    (hcsCtor : LkTwoZoneCtor HI LkPersistMap.empty cs 1 [cnstr, tlP] [])
    (hc0L : LkConstructor.Realizes HI LkPersistMap.empty c0 cnstr)
    (htlL : LkListRealizes HI LkPersistMap.empty (LkConstructor.Realizes HI LkPersistMap.empty)
      restC tlP)
    (hcsRI : HeapReach HI (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) rest)) cs)
    (hIndNm0 : LiveNameIn H0 indName indNm)
    (hIndNmR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) rest)) indName)
    (hIndC0 : LiveExprIn H0 indConst indConstE)
    (hIndCR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) rest)) indConst)
    (hRecNm0 : LiveNameIn H0 recNm recNmV)
    (hRecNmR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) rest)) recNm)
    (hPfx0 : LiveNameIn H0 ngPfx pfxNm)
    (hPar0 : ∀ k (_hk : k < nparams.toNat) (hkl : k < params.length),
      ∃ fid, LiveExprIn H0 (params[k]'hkl) (.fvar fid) ∧
        HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) rest)) (params[k]'hkl))
    (hAddLive0 : ∀ k (_hk : k < nAdd0.toNat) (hkl : k < added0.length),
      ∃ nm, LiveNameIn H0 (added0[k]'hkl) nm ∧
        HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) rest)) (added0[k]'hkl))
    (hmC1Ok : ∃ mCFid, LiveExprIn H1 mC1 (.fvar mCFid) ∧
      HeapReach H1 (rcSupp (bagAdd (bagAdd (v2BagOfArrPrefix nMin1.toNat minors1)
        (bagAdd (v2BagOfArrPrefix nIdxInit1.toNat indices1)
          (bagAdd (v2BagOfOptPtr mC1) (v2BagOfOptPtr mMaj1))))
        (bagAdd (v2BagOfOptPtr ngPfx) rest))) mC1)
    (hMin1Ok : ∀ k (_hk : k < nMin1.toNat) (hkl : k < minors1.length),
      ∃ fid, LiveExprIn H1 (minors1[k]'hkl) (.fvar fid) ∧
        HeapReach H1 (rcSupp (bagAdd (bagAdd (v2BagOfArrPrefix nMin1.toNat minors1)
          (bagAdd (v2BagOfArrPrefix nIdxInit1.toNat indices1)
            (bagAdd (v2BagOfOptPtr mC1) (v2BagOfOptPtr mMaj1))))
          (bagAdd (v2BagOfOptPtr ngPfx) rest))) (minors1[k]'hkl))
    (hRecTyNe : recTy ≠ 0#64) (hRecTyI : LiveExprIn HI recTy recTyE)
    (hRecLpsNe : recLps ≠ 0#64) (hRecLpsI : LiveLpsIn HI recLps recLpsV)
    (hRecLvlsNe : recLvls ≠ 0#64) (hRecLvlsI : LiveLevelsIn HI recLvls recLvlUs)
    (hRecLvlsDb : ∀ u ∈ recLvlUs, u.DepthBounded)
    (hle0I : LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) rest))) H0 HI)
    (hle1I : LkHeapLeOn (HeapReach H1 (rcSupp (bagAdd (bagAdd (v2BagOfArrPrefix nMin1.toNat minors1)
      (bagAdd (v2BagOfArrPrefix nIdxInit1.toNat indices1)
        (bagAdd (v2BagOfOptPtr mC1) (v2BagOfOptPtr mMaj1))))
      (bagAdd (v2BagOfOptPtr ngPfx) rest)))) H1 HI)
    (hKeepI : ∀ q c, (q = stRaw ∨ q = envRaw ∨
      ∀ mX, v2IndTcOuterMem st rt pool envRaw stRaw lh0 ln0 tmpErr0
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngIdx0 nindices params ta0
        (v2RecBuildExtraMem st levels recNm 0#64 0#64 tmpFv0 minors0 ti0 ui0 bu0 uv0 vv0 xs0
          (v2RecFullExtraMem st lparams origTy ctors elimLvl isK hasLE 0#64 0#64 nAdd0
            indices0 added0 rulesArr0 F))) mX → q ∈ mX) →
      q ≠ 0#64 ∧ 16 ≤ c ∧ q.toNat + c < 2 ^ 64 → ext0 q = some c → extI q = some c)
    (hrArrOkI : ∀ k (_hk : k < cidx.toNat) (hkl : k < rArrI.length),
      ∃ r0 : LkRecursorRule, LkRecursorRule.Realizes HI LkPersistMap.empty r0 (rArrI[k]'hkl))
    (hTcI : v2IndTcPre st rt pool envRaw stRaw lh1 ln1 teI HI extI ed0 tdI lctxN1
      (bagAdd (v2BagOfArrPrefix cidx.toNat rArrI)
        (bagAdd (v2BagOfOptPtr recLvls) (bagAdd (v2BagOfOptPtr recLps)
          (bagAdd (v2BagOfOptPtr recTy)
            (bagAdd (bagAdd (v2BagOfArrPrefix nMin1.toNat minors1)
              (bagAdd (v2BagOfArrPrefix nIdxInit1.toNat indices1)
                (bagAdd (v2BagOfOptPtr mC1) (v2BagOfOptPtr mMaj1))))
              (bagAdd (v2BagOfOptPtr ngPfx) rest))))))
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngI nindices params taI
        (v2RecBuildExtraMem st levels recNm mC1 nMin1 tmpFvI minors1 ti1 uiI buI uvI vvI xsI
          (v2RecFullExtraMem st lparams origTy ctors elimLvl isK hasLE nIdxInit1 mMaj1 nAdd0
            indices1 added0 rArrI F))) mI)
    (ih1 : ∀ s m, s.2.2.1.length < (c0 :: restC).length → True →
      (v2DrPass5cBuildInv st rt pool envRaw stRaw lh0 ln0 nparams indName indConst ngPfx ngIdx0
        nindices levels recNm tmpFv0 lparams origTy ctors elimLvl nAdd0 lh1 ln1 mC1 nMin1
        nIdxInit1 mMaj1 recTy recLps recLvls tmpErr0 isK hasLE params ta0 minors0 ti0 ui0 bu0 uv0
        vv0 xs0 indices0 added0 rulesArr0 minors1 ti1 indices1 lctxN1 H0 H1 ext0 ed0 rest recTyE
        recLpsV recLvlUs ctorList F s ⋆ emp) m → L1 (s.2.1, s.1, ()) m)
    (hQ : ∀ (rc te' : BitVec 32) (lh' ln' ng' mC' nMin' tmpFv' nIdxInit' mMaj' nAdd' : BitVec 64)
      (ta' minors' ti' ui' bu' uv' vv' xs' indices' added' rulesArr' lctxN' : List (BitVec 64))
      (H' : LkHeapMap) (ext' : AllocMap) (ed' : LkDecodeEnvData) (td' : LkDecodeTcStateData)
      (m' : Mem 64),
      let Radded := bagAdd (v2BagOfArrPrefix nMin'.toNat minors')
        (bagAdd (v2BagOfArrPrefix nIdxInit'.toNat indices')
          (bagAdd (v2BagOfOptPtr mC') (v2BagOfOptPtr mMaj')))
      let Rbase' := bagAdd Radded (bagAdd (v2BagOfOptPtr ngPfx) rest)
      ta'.length = 32 → minors'.length = 64 → ti'.length = 16 → ui'.length = 16 →
      bu'.length = 64 → uv'.length = 64 → vv'.length = 64 → xs'.length = 32 →
      indices'.length = 16 → added'.length = 68 → rulesArr'.length = 64 →
      nIdxInit'.toNat ≤ nindices.toNat → nMin'.toNat ≤ ctorList.length →
      nAdd'.toNat ≤ nAdd0.toNat + 1 → ng'.toNat ≤ ngIdx0.toNat + 2600000 →
      LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) rest))) H0 H' →
      (∀ q c, (q = stRaw ∨ q = envRaw ∨
      ∀ mX, v2IndTcOuterMem st rt pool envRaw stRaw lh0 ln0 tmpErr0
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngIdx0 nindices params ta0
          (v2RecBuildExtraMem st levels recNm 0#64 0#64 tmpFv0 minors0 ti0 ui0 bu0 uv0 vv0 xs0
            (v2RecFullExtraMem st lparams origTy ctors elimLvl isK hasLE 0#64 0#64 nAdd0
              indices0 added0 rulesArr0 F))) mX → q ∈ mX) →
        q ≠ 0#64 ∧ 16 ≤ c ∧ q.toNat + c < 2 ^ 64 → ext0 q = some c → ext' q = some c) →
      (∀ k (_hk : k < nAdd'.toNat) (hkl : k < added'.length),
        ∃ nm, LiveNameIn H' (added'[k]'hkl) nm ∧
          HeapReach H' (rcSupp Rbase') (added'[k]'hkl)) →
      (rc = 0#32 →
        (∃ mCFid, LiveExprIn H' mC' (.fvar mCFid) ∧ HeapReach H' (rcSupp Rbase') mC') ∧
        (∀ k (_hk : k < nMin'.toNat) (hkl : k < minors'.length),
          ∃ fid, LiveExprIn H' (minors'[k]'hkl) (.fvar fid) ∧
            HeapReach H' (rcSupp Rbase') (minors'[k]'hkl))) →
      v2IndTcPre st rt pool envRaw stRaw lh' ln' te' H' ext' ed' td' lctxN' Rbase'
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng' nindices params ta'
          (v2RecBuildExtraMem st levels recNm mC' nMin' tmpFv' minors' ti' ui' bu' uv' vv' xs'
            (v2RecFullExtraMem st lparams origTy ctors elimLvl isK hasLE nIdxInit' mMaj' nAdd'
              indices' added' rulesArr' F))) m' →
      Q (rc, ()) m') :
    wp Γ Q (fun _ _ _ _ => False)
      (v2DrPass5cBuildStepExpr st rt recTy recLps recLvls cidx cs J L1) mI := by
  let Rbase := bagAdd (v2BagOfOptPtr ngPfx) rest
  let Radded := bagAdd (v2BagOfArrPrefix nMin1.toNat minors1)
    (bagAdd (v2BagOfArrPrefix nIdxInit1.toNat indices1)
      (bagAdd (v2BagOfOptPtr mC1) (v2BagOfOptPtr mMaj1)))
  let Rbase1 := bagAdd Radded Rbase
  have hAddOk : ∀ (H' : LkHeapMap), LkHeapLeOn (HeapReach H0 (rcSupp Rbase)) H0 H' →
      ∀ k (_hk : k < nAdd0.toNat) (hkl : k < added0.length),
        ∃ nm, LiveNameIn H' (added0[k]'hkl) nm ∧ HeapReach H' (rcSupp Rbase1) (added0[k]'hkl) := by
    intro H' hle0' k hk hkl
    obtain ⟨nm, hL, hR⟩ := hAddLive0 k hk hkl
    exact ⟨nm, liveNameIn_mono_on hle0' v2Step hR hL,
      heapReach_mono_roots (fun q hq => by
        simp only [rcSupp, Rbase1, Radded, Rbase, bagAdd] at hq ⊢; omega)
        (v2RMono hle0' hR)⟩
  conv => arg 4; whnf
  have hLhI : LkLiveHeapInv rt HI mI :=
    lkTwoZoneExt_to_liveHeapInv (by have hm := hTcI.2.2.2.2.2.2.2.2.2.2.2; fperm hm :
      (LkTwoZoneExtInv rt HI LkPersistMap.empty extI ⋆ _) mI) hTcI.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1
  have ⟨hedCn, _, _, hGetCn⟩ := v2_ctor_obj_cell64 (rt := rt) hcsCtor (k := 0) (by simp) (by simp)
  have ⟨hedTl, _, _, _⟩ := v2_ctor_obj_cell64 (rt := rt) hcsCtor (k := 1) (by simp) (by simp)
  apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
  refine hGetCn (by decide) mI hLhI _ _ ?_
  have hcidxLt : cidx.toNat < nMin1.toNat := by
    simp at hcidxEq; omega
  have hArC0 := hArRem c0 List.mem_cons_self
  let hRestBag := bagAdd (v2BagOfArrPrefix cidx.toNat rArrI)
    (bagAdd (v2BagOfOptPtr recLvls) (bagAdd (v2BagOfOptPtr recLps)
      (bagAdd (v2BagOfOptPtr recTy) (bagAdd Radded rest))))
  let RkeepB := bagAdd (v2BagOfOptPtr lh1) (bagAdd (v2BagOfOptPtr ngPfx) hRestBag)
  have hRbaseToKeep : ∀ q, rcSupp Rbase q → rcSupp RkeepB q := fun q hq => by
    simp only [rcSupp, RkeepB, hRestBag, Rbase, bagAdd] at hq ⊢; omega
  have hRbase1ToKeep : ∀ q, rcSupp Rbase1 q → rcSupp RkeepB q := fun q hq => by
    simp only [rcSupp, RkeepB, hRestBag, Rbase1, Radded, Rbase, bagAdd] at hq ⊢; omega
  have hTcI_br : v2IndTcPre st rt pool envRaw stRaw lh1 ln1 teI HI extI ed0 tdI lctxN1
      (bagAdd (v2BagOfOptPtr ngPfx) hRestBag)
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngI nindices params taI
        (v2RecBuildExtraMem st levels recNm mC1 nMin1 tmpFvI minors1 ti1 uiI buI uvI vvI xsI
          (v2RecFullExtraMem st lparams origTy ctors elimLvl isK hasLE nIdxInit1 mMaj1 nAdd0
            indices1 added0 rArrI F))) mI :=
    v2_pos_tcPre_rebag (fun q => by simp only [hRestBag, Radded, bagAdd]; omega) hTcI
  obtain ⟨mCFid, hmCL1, hmCR1⟩ := hmC1Ok
  have hmCLI := liveExprIn_mono_on hle1I v2Step hmCR1 hmCL1
  have hmCRI : HeapReach HI (rcSupp RkeepB) mC1 :=
    heapReach_mono_roots hRbase1ToKeep
      (v2RMono hle1I hmCR1)
  have hIndNmI := liveNameIn_mono_on hle0I v2Step hIndNmR0 hIndNm0
  have hIndCI := liveExprIn_mono_on hle0I v2Step hIndCR0 hIndC0
  have hRecNmI := liveNameIn_mono_on hle0I v2Step hRecNmR0 hRecNm0
  have hPfxI := liveNameIn_mono_on hle0I v2Step
    (TwoZoneReach.root (by
      have hne : ngPfx ≠ 0#64 := by
        cases pfxNm with
        | anonymous => rw [hPfx0]; decide
        | str _ _ => rcases hPfx0 with ⟨_, _, hc, _⟩; exact hc.1
        | num _ _ => rcases hPfx0 with ⟨_, _, hc, _⟩; exact hc.1
      simp only [rcSupp, bagAdd, v2BagOfOptPtr, hne, ↓reduceIte, bagSingle]; omega)) hPfx0
  apply wp_call_of_spec; apply hBuildRule; dsimp only [vals, Arg.val]
  refine ⟨envRaw, stRaw, lh1, ln1, nparams, indName, indConst, ngPfx, ngI, nindices,
    levels, recNm, mC1, nMin1, tmpFvI, teI, params, taI, minors1, ti1, uiI, buI, uvI, vvI,
    xsI, lctxN1, HI, extI, ed0, tdI, hRestBag, indNm, recNmV, pfxNm, mCFid, indConstE,
    recLvlUs, c0,
    v2RecFullExtraMem st lparams origTy ctors elimLvl isK hasLE nIdxInit1 mMaj1 nAdd0
      indices1 added0 rArrI F,
    hNgNe, hUiNe, hnpLe, hniLe, by omega, hcidxLt, hpL, htaI, hmin1, hti1, huiI, hbuI,
    huvI, hvvI, hxsI, by
      simp at hngIBud; omega, hArC0.1, hArC0.2,
        hc0L, TwoZoneReach.step (heapReach_mono_roots hRbaseToKeep hcsRI) hedCn,
    hIndNmI, heapReach_mono_roots hRbaseToKeep
      (v2RMono hle0I hIndNmR0),
    hIndCI, heapReach_mono_roots hRbaseToKeep
      (v2RMono hle0I hIndCR0),
    hRecNmI, heapReach_mono_roots hRbaseToKeep
      (v2RMono hle0I hRecNmR0),
    hRecLvlsI, hRecLvlsDb,
    TwoZoneReach.root (by
      simp only [rcSupp, hRestBag, bagAdd, v2BagOfOptPtr, hRecLvlsNe,
        ↓reduceIte, bagSingle]; omega),
    hmCLI, hmCRI, hPfxI,
    (fun k hk hkl => by
      obtain ⟨fid, hfL0, hfR0⟩ := hPar0 k hk hkl
      exact ⟨fid, liveExprIn_mono_on hle0I v2Step hfR0 hfL0,
        heapReach_mono_roots hRbaseToKeep
          (v2RMono hle0I hfR0)⟩),
    (fun k hk hkl => by
      obtain ⟨fid, hfL1, hfR1⟩ := hMin1Ok k hk hkl
      exact ⟨fid, liveExprIn_mono_on hle1I v2Step hfR1 hfL1,
        heapReach_mono_roots hRbase1ToKeep
          (v2RMono hle1I hfR1)⟩),
    hTcI_br,
    fun rule ng2 tmpFv2 te2 ta2 ui2 bu2 uv2 vv2 xs2 H2 ext2 td2 m2
      hta2 hui2 hbu2 huv2 hvv2 hxs2 hng2Le hleI2 hKeepI2 hte2Ne hruleOk hTc2 => ?_⟩
  have hleI2 : LkHeapLeOn (HeapReach HI (rcSupp (bagAdd (v2BagOfOptPtr lh1)
      (bagAdd (v2BagOfOptPtr ngPfx) hRestBag)))) HI H2 :=
    hleI2.anti fun p hp => heapReach_mono_roots (fun q hq => by
      simp only [rcSupp, bagAdd] at hq ⊢; omega) hp
  have hleI2_r1 : LkHeapLeOn (HeapReach HI (rcSupp Rbase1)) HI H2 :=
    hleI2.anti fun p hp => heapReach_mono_roots hRbase1ToKeep hp
  have hle02 : LkHeapLeOn (HeapReach H0 (rcSupp Rbase)) H0 H2 :=
    lkHeapLeOn_reach_trans hle0I
      (hleI2_r1.anti fun p hp => heapReach_mono_roots
        (fun q hq => by simp only [rcSupp, Rbase1, Radded, Rbase, bagAdd] at hq ⊢; omega) hp)
  have hle12 : LkHeapLeOn (HeapReach H1 (rcSupp Rbase1)) H1 H2 :=
    lkHeapLeOn_reach_trans hle1I hleI2_r1
  have hKeep2 : ∀ q c, (q = stRaw ∨ q = envRaw ∨
      ∀ mX, v2IndTcOuterMem st rt pool envRaw stRaw lh0 ln0 tmpErr0
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngIdx0 nindices params ta0
        (v2RecBuildExtraMem st levels recNm 0#64 0#64 tmpFv0 minors0 ti0 ui0 bu0 uv0 vv0 xs0
          (v2RecFullExtraMem st lparams origTy ctors elimLvl isK hasLE 0#64 0#64 nAdd0
            indices0 added0 rulesArr0 F))) mX → q ∈ mX) →
      q ≠ 0#64 ∧ 16 ≤ c ∧ q.toNat + c < 2 ^ 64 → ext0 q = some c → ext2 q = some c :=
    fun q c hq hbd heq0 =>
      hKeepI2 q c
        (Or.imp_right (Or.imp_right (v2_dr_outer_dom_transfer (lh1 := lh0) (lh2 := lh1)
          (ln1 := ln0) (ln2 := ln1)
          (ng1 := ngIdx0) (ng2 := ngI) (mC1 := 0#64) (mC2 := mC1)
          (nMin1 := 0#64) (nMin2 := nMin1) (tf1 := tmpFv0) (tf2 := tmpFvI)
          (nIdx1 := 0#64) (nIdx2 := nIdxInit1) (mMaj1 := 0#64) (mMaj2 := mMaj1)
          (nAdd1 := nAdd0) (nAdd2 := nAdd0) (e1 := tmpErr0) (e2 := teI)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) rfl (by omega))) hq)
        hbd (hKeepI q c hq hbd heq0)
  by_cases hrule0 : rule = 0#64
  · subst hrule0
    sym => fsteps; ftactic =>
      have hTc2_d := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfArrPrefix cidx.toNat rArrI)
        (bagAdd (v2BagOfOptPtr recTy) (bagAdd (v2BagOfOptPtr recLps)
          (bagAdd (v2BagOfOptPtr recLvls) Rbase1))))
        (fun q => by
          simp only [hRestBag, Rbase1, Radded, Rbase, bagAdd, v2BagOfOptPtr, ↓reduceIte,
            bagEmpty]; omega) hTc2
      let rArr3 := List.replicate cidx.toNat 0#64 ++ rArrI.drop cidx.toNat
      have hrul3 : rArr3.length = 64 := by
        simp only [rArr3, List.length_append,
          List.length_replicate, List.length_drop, hrulI]; simp only [List.length_cons] at hcidxEq;
        omega
      apply wp_call_of_spec; dsimp only [vals, Arg.val]
      refine v2_rec_dec_arr_step (F' := v2IndPosExtraMem st pool nparams indName indConst
          ngPfx ng2 nindices params ta2 (v2RecBuildExtraMem st levels recNm mC1 nMin1 tmpFv2
            minors1 ti1 ui2 bu2 uv2 vv2 xs2 (v2RecFullExtraMem st lparams origTy ctors
              elimLvl isK hasLE nIdxInit1 mMaj1 nAdd0 indices1 added0 rArr3 F)))
        hDecArr (by simp only [List.length_cons] at hcidxEq; omega) (by rw [hrulI]; decide) hTc2_d
        (fun mx => by
          unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem
            v2RecFullExtraMem
          constructor <;> (intro hm; fperm hm))
        (fun H' mx hm => by
          have h1 := sep_mono (fun _ => v2_pos_tc_mem_mono (HA := H2) (HB := H')) (by fperm hm)
          have h2 := sep_mono (fun _ => v2_pos_env_mem_mono (HA := H2) (HB := H')) (by fperm h1)
          unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem
            v2RecFullExtraMem
          fperm h2)
        (v2_rec_full_split_upd rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by omega)
          hTc2_d.2.2.2.2.2.2.2.2.2.1)
        fun H3 m3 hle23 hTc3 => ?_
      apply wp_call_of_spec; dsimp only [vals, Arg.val]
      refine v2_pos_dec_extra_step hDec hRecTyNe hTc3 fun _ H4 m4 hle34 hTc4 => ?_
      apply wp_call_of_spec; dsimp only [vals, Arg.val]
      refine v2_pos_dec_extra_step hDec hRecLpsNe hTc4 fun _ H5 m5 hle45 hTc5 => ?_
      apply wp_call_of_spec; dsimp only [vals, Arg.val]
      refine v2_pos_dec_extra_step hDec hRecLvlsNe hTc5 fun _ H6 m6 hle56 hTc6 => ?_
      have hle26 : LkHeapLeOn (HeapReach H2 (rcSupp Rbase)) H2 H6 :=
        lkHeapLeOn_reach_trans
          (hle23.anti fun p hp => heapReach_mono_roots
            (fun q hq => by simp only [rcSupp, Rbase1, Radded, Rbase, bagAdd] at hq ⊢; omega) hp)
          (lkHeapLeOn_reach_trans
            (hle34.anti fun p hp => heapReach_mono_roots
              (fun q hq => by simp only [rcSupp, Rbase1, Radded, Rbase, bagAdd] at hq ⊢; omega) hp)
            (lkHeapLeOn_reach_trans
              (hle45.anti fun p hp => heapReach_mono_roots
                (fun q hq => by
                  simp only [rcSupp, Rbase1, Radded, Rbase, bagAdd] at hq ⊢; omega) hp)
              (hle56.anti fun p hp => heapReach_mono_roots
                (fun q hq => by
                  simp only [rcSupp, Rbase1, Radded, Rbase, bagAdd] at hq ⊢; omega) hp)))
      have hle06 := lkHeapLeOn_reach_trans hle02 hle26
      obtain ⟨_, hm6_te⟩ : ∃ R, (cell (t := i32) (st + 164#64) te2 ⋆ R) m6 := by
        have hm := hTc6.2.2.2.2.2.2.2.2.2.2.2
        unfold v2IndTcSliceMem v2IndTcOuterMem at hm; exact ⟨_, by fperm hm⟩
      sym => fsteps; ftactic =>
        clear hm6_te
        exact hQ te2 te2 lh1 ln1 ng2 mC1 nMin1 tmpFv2 nIdxInit1 mMaj1 nAdd0
          ta2 minors1 ti1 ui2 bu2 uv2 vv2 xs2 indices1 added0 rArr3 lctxN1
          H6 ext2 ed0 td2 m6 hta2 hmin1 hti1 hui2 hbu2 huv2 hvv2 hxs2 hidx1 hadd0 (by omega)
          hnIdxLe (by omega) (by omega) (by simp at hngIBud; omega) hle06 hKeep2
          (hAddOk H6 hle06) (fun hte0 => absurd hte0 (hte2Ne rfl)) hTc6
  · obtain ⟨rNew, hrNewL⟩ := hruleOk hrule0
    have hcidxLtR : cidx.toNat < rArrI.length := by
      simp at hcidxEq; omega
    have hcidxDiv : (cidx * 8#64).toNat / 8 = cidx.toNat := by bv_omega
    have hm2_arr : (array64 (st + 4400#64) rArrI ⋆
        (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext2 ⋆
         td2.mem (H2, ext2) stRaw rt pool envRaw ⋆ ed0.mem (H2, ext2) envRaw ⋆
         v2IndTcOuterMem st rt pool envRaw stRaw lh1 ln1 te2
           (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng2 nindices params ta2
             (v2RecBuildExtraMem st levels recNm mC1 nMin1 tmpFv2 minors1 ti1 ui2 bu2 uv2 vv2 xs2
               (cell64 (st + 40#64) lparams ⋆ cell64 (st + 72#64) origTy ⋆
                cell64 (st + 80#64) ctors ⋆ cell64 (st + 120#64) elimLvl ⋆
                cell (t := i32) (st + 144#64) isK ⋆ cell (t := i32) (st + 156#64) hasLE ⋆
                cell64 (st + 224#64) nIdxInit1 ⋆ cell64 (st + 232#64) mMaj1 ⋆
                cell64 (st + 256#64) nAdd0 ⋆ array64 (st + 400#64) indices1 ⋆
                array64 (st + 1040#64) added0 ⋆ F))))) m2 := by
      have hm := hTc2.2.2.2.2.2.2.2.2.2.2.2
      unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem
        v2RecFullExtraMem at hm
      unfold v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem; fperm hm
    sym => fsteps; ftactic =>
      rename_i m2s pk hpk _ hm2s
      rw [hcidxDiv] at hpk; subst hpk
      clear hm2_arr
      let rArr2 := rArrI.set cidx.toNat rule
      have hrul2 : rArr2.length = 64 := by simp [rArr2, hrulI]
      have hBagApp : v2BagOfArrPrefix (cidx + 1#64).toNat rArr2 =
          bagAdd (v2BagOfOptPtr rule) (v2BagOfArrPrefix cidx.toNat rArrI) := by
        have hEqN : (cidx + 1#64).toNat = cidx.toNat + 1 := by bv_omega
        rw [hEqN]; funext q
        exact v2_bagOfArrPrefix_set_append (arr := rArrI) (n := cidx.toNat) (x := rule) hcidxLtR q
      have hTc2s : v2IndTcPre st rt pool envRaw stRaw lh1 ln1 te2 H2 ext2 ed0 td2 lctxN1
          (bagAdd (v2BagOfArrPrefix (cidx + 1#64).toNat rArr2)
            (bagAdd (v2BagOfOptPtr recLvls) (bagAdd (v2BagOfOptPtr recLps)
              (bagAdd (v2BagOfOptPtr recTy) Rbase1))))
          (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng2 nindices params ta2
            (v2RecBuildExtraMem st levels recNm mC1 nMin1 tmpFv2 minors1 ti1 ui2 bu2 uv2 vv2 xs2
              (v2RecFullExtraMem st lparams origTy ctors elimLvl isK hasLE nIdxInit1 mMaj1 nAdd0
                indices1 added0 rArr2 F))) m2s :=
        v2_rec_full_tcPre_upd (lh2 := lh1) (ln2 := ln1) (ng2 := ng2) (mC2 := mC1)
          (nMin2 := nMin1) (tf2 := tmpFv2) (nIdx2 := nIdxInit1) (mMaj2 := mMaj1)
          (nAdd2 := nAdd0) (e2 := te2) (ta2 := ta2) (min2 := minors1) (ti2 := ti1)
          (ui2 := ui2) (bu2 := bu2) (uv2 := uv2) (vv2 := vv2) (xs2 := xs2)
          (idx2 := indices1) (add2 := added0) (rul2 := rArr2)
          rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by simp [rArr2])
          hTc2 hTc2.2.2.2.2.2.2.2.1
          (by
            have hEq : bagAdd td2.bag (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lh1)
                (bagAdd (v2BagOfOptPtr rule) (bagAdd (v2BagOfOptPtr ngPfx) hRestBag)))) =
                bagAdd td2.bag (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lh1)
                  (bagAdd (v2BagOfArrPrefix (cidx + 1#64).toNat rArr2)
                    (bagAdd (v2BagOfOptPtr recLvls) (bagAdd (v2BagOfOptPtr recLps)
                      (bagAdd (v2BagOfOptPtr recTy) Rbase1)))))) := by
              funext q; rw [hBagApp]; simp only [hRestBag, Rbase1, Radded, Rbase, bagAdd]; omega
            exact hEq ▸ hTc2.2.2.2.2.2.2.2.2.1)
          (by
            unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem
              v2RecFullExtraMem
            unfold v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem at hm2s
            fperm hm2s)
      have hLh2s : LkLiveHeapInv rt H2 m2s :=
        lkTwoZoneExt_to_liveHeapInv (by have hm := hTc2s.2.2.2.2.2.2.2.2.2.2.2; fperm hm :
          (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext2 ⋆ _) m2s)
            hTc2s.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1
      have hcsCtor2 := lkTwoZoneCtor_monoOn hleI2.to_lkHeapMonoOn
        (heapReach_mono_roots hRbaseToKeep hcsRI) hcsCtor
      have ⟨hedTl2, _, _, hGetTl2⟩ := v2_ctor_obj_cell64 (rt := rt) hcsCtor2 (k := 1) (by simp) (by
        simp)
      apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
      refine hGetTl2 (by decide) m2s hLh2s _ _ ?_
      have htlL2 := v2_dr_ctor_list_mono hleI2
        (TwoZoneReach.step (heapReach_mono_roots hRbaseToKeep hcsRI) hedTl) htlL
      have htlR2 : HeapReach H2 (rcSupp Rbase) tlP :=
        TwoZoneReach.step
          (UnivMpzBoundLeBase.heapReach_mono_leOn_sub v2Step
            (hleI2.anti fun p hp => heapReach_mono_roots hRbaseToKeep hp)
            (fun _ h => TwoZoneReach.root h) _ hcsRI) hedTl2
      have hRecTy2 := liveExprIn_mono_on hleI2 v2Step
        (TwoZoneReach.root (by
          simp only [rcSupp, hRestBag, bagAdd, v2BagOfOptPtr, hRecTyNe,
            ↓reduceIte, bagSingle]; omega)) hRecTyI
      have hRecLps2 := liveLpsIn_mono_on hleI2 v2Step
        (TwoZoneReach.root (by
          simp only [rcSupp, hRestBag, bagAdd, v2BagOfOptPtr, hRecLpsNe,
            ↓reduceIte, bagSingle]; omega)) hRecLpsI
      have hRecLvls2 := liveLevelsIn_mono_on hleI2 v2Step
        (TwoZoneReach.root (by
          simp only [rcSupp, hRestBag, bagAdd, v2BagOfOptPtr, hRecLvlsNe,
            ↓reduceIte, bagSingle]; omega)) hRecLvlsI
      have hrArrOk2 : ∀ k (_hk : k < (cidx + 1#64).toNat) (hkl : k < rArr2.length),
          ∃ r0 : LkRecursorRule, LkRecursorRule.Realizes H2 LkPersistMap.empty r0
            (rArr2[k]'hkl) := by
        intro k hk hkl
        have hk1 : k < cidx.toNat + 1 := by bv_omega
        by_cases hkeq : k = cidx.toNat
        · subst hkeq; simp only [rArr2, List.getElem_set_self]; exact ⟨rNew, hrNewL⟩
        · have hklt : k < cidx.toNat := by omega
          have hklI : k < rArrI.length := by omega
          simp only [rArr2, List.getElem_set_ne (Ne.symm hkeq)]
          obtain ⟨rk, hrkL⟩ := hrArrOkI k hklt hklI
          have hne : rArrI[k]'hklI ≠ 0#64 := by rcases hrkL with ⟨_, _, _, hc, _⟩; exact hc.1
          have hR := v2_rec_arr_in_bag hklt hklI hne
          exact ⟨rk, v2_dr_rule_mono hleI2
            (TwoZoneReach.root (by simp only [rcSupp, hRestBag, bagAdd]; omega)) hrkL⟩
      sym => fsteps; ftactic =>
        exact ih1 (cidx + 1#64, tlP, restC, ng2, tmpFv2, te2, ta2, ui2, bu2, uv2, vv2, xs2,
            rArr2, H2, ext2, td2) m2s (by simp) trivial (by
          rw [sep_emp]
          have hcidxN : (cidx + 1#64).toNat = cidx.toNat + 1 := by bv_omega
          exact ⟨hta2, hui2, hbu2, huv2, hvv2, hxs2, hrul2, by
            simp at hcidxEq; omega, by simp at hngIBud; omega,
            fun c hc => hArRem c (List.mem_cons_of_mem _ hc),
            htlL2, htlR2, hle02, hle12, hKeep2, hRecTy2, hRecLps2, hRecLvls2, hrArrOk2, hTc2s⟩)

/-! ## 4. Pass 5c-Rules `then` Branch & Main Theorem (`v2_dr_pass5c_rules_wp`) -/

theorem v2_dr_pass5c_then_wp {Γ : Env} {Q : Post [i32]}
    {st rt pool envRaw stRaw lh0 ln0 nparams indName indConst ngPfx ngIdx0 nindices levels recNm
      tmpFv0 lparams origTy ctors elimLvl nAdd0 : BitVec 64}
    {tmpErr0 isK hasLE : BitVec 32}
    {lh1 ln1 ng1 mC1 nMin1 tmpFv1 nIdxInit1 mMaj1 recTy recLps recLvls : BitVec 64}
    {te1 : BitVec 32}
    {params ta0 minors0 ti0 ui0 bu0 uv0 vv0 xs0 indices0 added0 rulesArr0
      ta1 minors1 ti1 ui1 bu1 uv1 vv1 xs1 indices1 rulesArr1 lctxN1 : List (BitVec 64)}
    {H0 H1 : LkHeapMap} {ext0 ext1 : AllocMap} {ed0 : LkDecodeEnvData} {td1 : LkDecodeTcStateData}
    {rest : Bag} {indNm recNmV pfxNm : LkName} {indConstE recTyE : LkExpr}
    {recLpsV : List LkName} {recLvlUs : List LkLevel} {ctorList : List LkConstructor}
    {F : Mem 64 → Prop} {J : Cont [i64, i64]} {m1 : Mem 64}
    (hIsSc : Γ.Has "lk_is_scalar" lkIsScalarSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec)
    (hDecArr : Γ.Has "lk_v2_ind_dec_arr" lkV2IndDecArrSpec)
    (hConsRule : Γ.Has "lk_list_cons"
      (v2ListConsSpec (fun H p r => LkRecursorRule.Realizes H LkPersistMap.empty r p)))
    (hBuildRule : Γ.Has "lk_v2_ind_build_rule" (lkV2IndBuildRuleSpec rt pool))
    (hNgNe : st + 192#64 ≠ 0#64) (hUiNe : st + 2480#64 ≠ 0#64)
    (hnpLe : nparams.toNat ≤ 16) (hniLe : nindices.toNat ≤ 16)
    (hctLen : ctorList.length ≤ 64) (hnMinEq : nMin1.toNat = ctorList.length)
    (hpL : params.length = 16)
    (hta0 : ta0.length = 32) (hmin0 : minors0.length = 64) (hti0 : ti0.length = 16)
    (hui0 : ui0.length = 16) (hbu0 : bu0.length = 64) (huv0 : uv0.length = 64)
    (hvv0 : vv0.length = 64) (hxs0 : xs0.length = 32) (hidx0 : indices0.length = 16)
    (hadd0 : added0.length = 68) (hrul0 : rulesArr0.length = 64)
    (hta1 : ta1.length = 32) (hmin1 : minors1.length = 64) (hti1 : ti1.length = 16)
    (hui1 : ui1.length = 16) (hbu1 : bu1.length = 64) (huv1 : uv1.length = 64)
    (hvv1 : vv1.length = 64) (hxs1 : xs1.length = 32) (hidx1 : indices1.length = 16)
    (hrul1 : rulesArr1.length = 64)
    (hnIdxLe : nIdxInit1.toNat ≤ nindices.toNat)
    (hng1Bud : ng1.toNat + ctorList.length * 20000 ≤ ngIdx0.toNat + 2600000)
    (hngMax : ngIdx0.toNat + 2600000 ≤ 0xFFFFFFFF)
    (hArAll : ∀ c ∈ ctorList, nparams.toNat ≤ v2ForallArity c.type ∧
      v2ForallArity c.type ≤ nparams.toNat + 64)
    (hCtors0 : LkListRealizes H0 LkPersistMap.empty (LkConstructor.Realizes H0 LkPersistMap.empty)
      ctorList ctors)
    (hCtorsR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) rest)) ctors)
    (hIndNm0 : LiveNameIn H0 indName indNm)
    (hIndNmR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) rest)) indName)
    (hIndC0 : LiveExprIn H0 indConst indConstE)
    (hIndCR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) rest)) indConst)
    (hRecNm0 : LiveNameIn H0 recNm recNmV)
    (hRecNmR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) rest)) recNm)
    (hPfx0 : LiveNameIn H0 ngPfx pfxNm)
    (hPar0 : ∀ k (_hk : k < nparams.toNat) (hkl : k < params.length),
      ∃ fid, LiveExprIn H0 (params[k]'hkl) (.fvar fid) ∧
        HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) rest)) (params[k]'hkl))
    (hAddLive0 : ∀ k (_hk : k < nAdd0.toNat) (hkl : k < added0.length),
      ∃ nm, LiveNameIn H0 (added0[k]'hkl) nm ∧
        HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) rest)) (added0[k]'hkl))
    (hmC1Ok : ∃ mCFid, LiveExprIn H1 mC1 (.fvar mCFid) ∧
      HeapReach H1 (rcSupp (bagAdd (bagAdd (v2BagOfArrPrefix nMin1.toNat minors1)
        (bagAdd (v2BagOfArrPrefix nIdxInit1.toNat indices1)
          (bagAdd (v2BagOfOptPtr mC1) (v2BagOfOptPtr mMaj1))))
        (bagAdd (v2BagOfOptPtr ngPfx) rest))) mC1)
    (hMin1Ok : ∀ k (_hk : k < nMin1.toNat) (hkl : k < minors1.length),
      ∃ fid, LiveExprIn H1 (minors1[k]'hkl) (.fvar fid) ∧
        HeapReach H1 (rcSupp (bagAdd (bagAdd (v2BagOfArrPrefix nMin1.toNat minors1)
          (bagAdd (v2BagOfArrPrefix nIdxInit1.toNat indices1)
            (bagAdd (v2BagOfOptPtr mC1) (v2BagOfOptPtr mMaj1))))
          (bagAdd (v2BagOfOptPtr ngPfx) rest))) (minors1[k]'hkl))
    (hRecTyNe : recTy ≠ 0#64) (hRecTyL : LiveExprIn H1 recTy recTyE)
    (hRecLpsNe : recLps ≠ 0#64) (hRecLpsL : LiveLpsIn H1 recLps recLpsV)
    (hRecLvlsNe : recLvls ≠ 0#64) (hRecLvlsL : LiveLevelsIn H1 recLvls recLvlUs)
    (hRecLvlsDb : ∀ u ∈ recLvlUs, u.DepthBounded)
    (hle01 : LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) rest))) H0 H1)
    (hKeep1 : ∀ q c, (q = stRaw ∨ q = envRaw ∨
      ∀ mX, v2IndTcOuterMem st rt pool envRaw stRaw lh0 ln0 tmpErr0
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngIdx0 nindices params ta0
        (v2RecBuildExtraMem st levels recNm 0#64 0#64 tmpFv0 minors0 ti0 ui0 bu0 uv0 vv0 xs0
          (v2RecFullExtraMem st lparams origTy ctors elimLvl isK hasLE 0#64 0#64 nAdd0
            indices0 added0 rulesArr0 F))) mX → q ∈ mX) →
      q ≠ 0#64 ∧ 16 ≤ c ∧ q.toNat + c < 2 ^ 64 → ext0 q = some c → ext1 q = some c)
    (hTc1 : v2IndTcPre st rt pool envRaw stRaw lh1 ln1 te1 H1 ext1 ed0 td1 lctxN1
      (bagAdd (v2BagOfOptPtr recLvls) (bagAdd (v2BagOfOptPtr recLps) (bagAdd (v2BagOfOptPtr recTy)
        (bagAdd (bagAdd (v2BagOfArrPrefix nMin1.toNat minors1)
          (bagAdd (v2BagOfArrPrefix nIdxInit1.toNat indices1)
            (bagAdd (v2BagOfOptPtr mC1) (v2BagOfOptPtr mMaj1))))
          (bagAdd (v2BagOfOptPtr ngPfx) rest)))))
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng1 nindices params ta1
        (v2RecBuildExtraMem st levels recNm mC1 nMin1 tmpFv1 minors1 ti1 ui1 bu1 uv1 vv1 xs1
          (v2RecFullExtraMem st lparams origTy ctors elimLvl isK hasLE nIdxInit1 mMaj1 nAdd0
            indices1 added0 rulesArr1 F))) m1)
    (hJ : ∀ xs m, v2DrPass5cJoinPost st rt pool envRaw stRaw lh0 ln0 nparams indName indConst
      ngPfx ngIdx0 nindices levels recNm tmpFv0 lparams origTy ctors elimLvl nAdd0 lh1 ln1 mC1
      nMin1 nIdxInit1 mMaj1 recTy recLps tmpErr0 isK hasLE params ta0 minors0 ti0 ui0 bu0 uv0 vv0
      xs0 indices0 added0 rulesArr0 minors1 ti1 indices1 lctxN1 H0 H1 ext0 ed0 rest recTyE
      recLpsV F xs m → J xs m)
    (hQ : ∀ (rc te' : BitVec 32) (lh' ln' ng' mC' nMin' tmpFv' nIdxInit' mMaj' nAdd' : BitVec 64)
      (ta' minors' ti' ui' bu' uv' vv' xs' indices' added' rulesArr' lctxN' : List (BitVec 64))
      (H' : LkHeapMap) (ext' : AllocMap) (ed' : LkDecodeEnvData) (td' : LkDecodeTcStateData)
      (m' : Mem 64),
      let Radded := bagAdd (v2BagOfArrPrefix nMin'.toNat minors')
        (bagAdd (v2BagOfArrPrefix nIdxInit'.toNat indices')
          (bagAdd (v2BagOfOptPtr mC') (v2BagOfOptPtr mMaj')))
      let Rbase' := bagAdd Radded (bagAdd (v2BagOfOptPtr ngPfx) rest)
      ta'.length = 32 → minors'.length = 64 → ti'.length = 16 → ui'.length = 16 →
      bu'.length = 64 → uv'.length = 64 → vv'.length = 64 → xs'.length = 32 →
      indices'.length = 16 → added'.length = 68 → rulesArr'.length = 64 →
      nIdxInit'.toNat ≤ nindices.toNat → nMin'.toNat ≤ ctorList.length →
      nAdd'.toNat ≤ nAdd0.toNat + 1 → ng'.toNat ≤ ngIdx0.toNat + 2600000 →
      LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) rest))) H0 H' →
      (∀ q c, (q = stRaw ∨ q = envRaw ∨
      ∀ mX, v2IndTcOuterMem st rt pool envRaw stRaw lh0 ln0 tmpErr0
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngIdx0 nindices params ta0
          (v2RecBuildExtraMem st levels recNm 0#64 0#64 tmpFv0 minors0 ti0 ui0 bu0 uv0 vv0 xs0
            (v2RecFullExtraMem st lparams origTy ctors elimLvl isK hasLE 0#64 0#64 nAdd0
              indices0 added0 rulesArr0 F))) mX → q ∈ mX) →
        q ≠ 0#64 ∧ 16 ≤ c ∧ q.toNat + c < 2 ^ 64 → ext0 q = some c → ext' q = some c) →
      (∀ k (_hk : k < nAdd'.toNat) (hkl : k < added'.length),
        ∃ nm, LiveNameIn H' (added'[k]'hkl) nm ∧
          HeapReach H' (rcSupp Rbase') (added'[k]'hkl)) →
      (rc = 0#32 →
        (∃ mCFid, LiveExprIn H' mC' (.fvar mCFid) ∧ HeapReach H' (rcSupp Rbase') mC') ∧
        (∀ k (_hk : k < nMin'.toNat) (hkl : k < minors'.length),
          ∃ fid, LiveExprIn H' (minors'[k]'hkl) (.fvar fid) ∧
            HeapReach H' (rcSupp Rbase') (minors'[k]'hkl))) →
      v2IndTcPre st rt pool envRaw stRaw lh' ln' te' H' ext' ed' td' lctxN' Rbase'
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng' nindices params ta'
          (v2RecBuildExtraMem st levels recNm mC' nMin' tmpFv' minors' ti' ui' bu' uv' vv' xs'
            (v2RecFullExtraMem st lparams origTy ctors elimLvl isK hasLE nIdxInit' mMaj' nAdd'
              indices' added' rulesArr' F))) m' →
      Q (rc, ()) m') :
    wp Γ Q (fun _ _ _ _ => False) (v2DrPass5cThenExpr st rt recTy recLps recLvls ctors J) m1 := by
  let Rbase := bagAdd (v2BagOfOptPtr ngPfx) rest
  let Radded := bagAdd (v2BagOfArrPrefix nMin1.toNat minors1)
    (bagAdd (v2BagOfArrPrefix nIdxInit1.toNat indices1)
      (bagAdd (v2BagOfOptPtr mC1) (v2BagOfOptPtr mMaj1)))
  let Rbase1 := bagAdd Radded Rbase
  conv => arg 4; whnf
  refine wp_while_record (ts := [i64, i64])
    (α := BitVec 64 × BitVec 64 × List LkConstructor × BitVec 64 × BitVec 64 × BitVec 32 ×
      List (BitVec 64) × List (BitVec 64) × List (BitVec 64) × List (BitVec 64) ×
      List (BitVec 64) × List (BitVec 64) × List (BitVec 64) ×
      LkHeapMap × AllocMap × LkDecodeTcStateData)
    (fun s => (s.2.1, s.1, ())) (fun s => s.2.2.1.length) (fun _ => True)
    (v2DrPass5cBuildInv st rt pool envRaw stRaw lh0 ln0 nparams indName indConst ngPfx ngIdx0
      nindices levels recNm tmpFv0 lparams origTy ctors elimLvl nAdd0 lh1 ln1 mC1 nMin1
      nIdxInit1 mMaj1 recTy recLps recLvls tmpErr0 isK hasLE params ta0 minors0 ti0 ui0 bu0 uv0
      vv0 xs0 indices0 added0 rulesArr0 minors1 ti1 indices1 lctxN1 H0 H1 ext0 ed0 rest recTyE
      recLpsV recLvlUs ctorList F) emp
    (fun _L hL => hL (0#64, ctors, ctorList, ng1, tmpFv1, te1, ta1, ui1, bu1, uv1, vv1, xs1,
        rulesArr1, H1, ext1, td1) m1 trivial (by
      rw [sep_emp]
      have hCtors1 := v2_dr_ctor_list_mono hle01 hCtorsR0 hCtors0
      have hCtorsR1 : HeapReach H1 (rcSupp Rbase) ctors :=
        v2RMono hle01 hCtorsR0
      have hTc1_b := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfArrPrefix (0#64 : BitVec 64).toNat
        rulesArr1)
        (bagAdd (v2BagOfOptPtr recLvls) (bagAdd (v2BagOfOptPtr recLps) (bagAdd (v2BagOfOptPtr recTy)
          Rbase1))))
        (fun q => by
          simp only [Rbase1, Radded, Rbase, BitVec.toNat_ofNat, Nat.zero_mod,
            v2BagOfArrPrefix, bagAdd, bagEmpty]; omega) hTc1
      exact ⟨hta1, hui1, hbu1, huv1, hvv1, hxs1, hrul1, by simp, hng1Bud, hArAll, hCtors1, hCtorsR1,
        hle01, LkHeapLeOn.refl _ H1, hKeep1, hRecTyL, hRecLpsL, hRecLvlsL,
        fun k hk _ => by simp at hk, hTc1_b⟩))
    fun L1 ⟨cidx, cs, remC, ngI, tmpFvI, teI, taI, uiI, buI, uvI, vvI, xsI, rArrI, HI, extI, tdI⟩
      mI _ hmI ih1 => ?_
  rw [sep_emp] at hmI
  rcases hmI with ⟨htaI, huiI, hbuI, huvI, hvvI, hxsI, hrulI, hcidxEq, hngIBud, hArRem,
    hRemL, hcsRI, hle0I, hle1I, hKeepI, hRecTyI, hRecLpsI, hRecLvlsI, hrArrOkI, hTcI⟩
  dsimp only [Blocks.get]
  apply wp_call_of_spec; apply hIsSc; dsimp only [vals, Arg.val, lkIsScalarSpec]
  cases remC with
  | nil =>
    rcases hRemL with rfl
    have hsc1 : isTaggedScalar 1#64 = true := by decide
    simp only [hsc1, ↓reduceIte]
    sym => fsteps_nogrp; ftactic =>
      have hRev := v2_dr_pass5c_rev_loop_wp hDec hDecArr hConsRule
        htaI hmin1 hti1 huiI hbuI huvI hvvI hxsI hidx1 hadd0 hrulI
        hnIdxLe (by omega) (by simp at hcidxEq; omega) (by simp at hngIBud; omega)
        hAddLive0 hRecTyNe hRecTyI hRecLpsNe hRecLpsI hRecLvlsNe hle0I hle1I hKeepI hrArrOkI
        hTcI hJ hQ
      dsimp only [v2DrPass5cRevExpr, v2DrPass5cThenExpr, v2DrPass5cRulesExpr,
        v2DrPass5cAfterLpsExpr, v2DrPass5cHeadExpr, v2DrPass5bExpr, v2DrPass5aTailExpr] at hRev
      exact hRev
  | cons c0 restC =>
    rcases hRemL with ⟨cnstr, tlP, hcsCtor, hc0L, htlL⟩
    have hcsSc : isTaggedScalar cs = false := hcsCtor.2.1
    simp only [hcsSc, Bool.false_eq_true, ↓reduceIte]
    sym => fsteps_nogrp; ftactic =>
      have hStep := v2_dr_pass5c_build_step_wp (J := J) hGet hDec hDecArr hBuildRule hNgNe hUiNe
        hnpLe hniLe
        hctLen hnMinEq hpL hta0 hmin0 hti0 hui0 hbu0 huv0 hvv0 hxs0 hidx0 hadd0 hrul0
        htaI hmin1 hti1 huiI hbuI huvI hvvI hxsI hidx1 hrulI hnIdxLe hcidxEq hngIBud hngMax
        hArRem hcsCtor hc0L htlL hcsRI hIndNm0 hIndNmR0 hIndC0 hIndCR0 hRecNm0 hRecNmR0 hPfx0
        hPar0 hAddLive0 hmC1Ok hMin1Ok hRecTyNe hRecTyI hRecLpsNe hRecLpsI hRecLvlsNe hRecLvlsI
        hRecLvlsDb hle0I hle1I hKeepI hrArrOkI hTcI ih1 hQ
      dsimp only [v2DrPass5cBuildStepExpr, v2DrPass5cThenExpr, v2DrPass5cRulesExpr,
        v2DrPass5cAfterLpsExpr, v2DrPass5cHeadExpr, v2DrPass5bExpr, v2DrPass5aTailExpr] at hStep
      exact hStep

theorem v2_dr_pass5c_rules_wp {Γ : Env} {Q : Post [i32]}
    {st rt pool envRaw stRaw lh0 ln0 nparams indName indConst ngPfx ngIdx0 nindices levels recNm
      tmpFv0 lparams origTy ctors elimLvl nAdd0 : BitVec 64}
    {tmpErr0 isK hasLE : BitVec 32}
    {lh1 ln1 ng1 mC1 nMin1 tmpFv1 nIdxInit1 mMaj1 recTy recLps recLvls : BitVec 64}
    {te1 : BitVec 32}
    {params ta0 minors0 ti0 ui0 bu0 uv0 vv0 xs0 indices0 added0 rulesArr0
      ta1 minors1 ti1 ui1 bu1 uv1 vv1 xs1 indices1 rulesArr1 lctxN1 : List (BitVec 64)}
    {H0 H1 : LkHeapMap} {ext0 ext1 : AllocMap} {ed0 : LkDecodeEnvData} {td1 : LkDecodeTcStateData}
    {rest : Bag} {indNm recNmV pfxNm : LkName} {indConstE recTyE : LkExpr}
    {recLpsV : List LkName} {recLvlUs : List LkLevel} {ctorList : List LkConstructor}
    {F : Mem 64 → Prop} {m1 : Mem 64}
    (hIsSc : Γ.Has "lk_is_scalar" lkIsScalarSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec)
    (hDecArr : Γ.Has "lk_v2_ind_dec_arr" lkV2IndDecArrSpec)
    (hNil : Γ.Has "lk_list_nil" lkListNilSpec)
    (hConsNm : Γ.Has "lk_list_cons" (v2ListConsSpec LiveNameIn))
    (hConsRule : Γ.Has "lk_list_cons"
      (v2ListConsSpec (fun H p r => LkRecursorRule.Realizes H LkPersistMap.empty r p)))
    (hBuildRule : Γ.Has "lk_v2_ind_build_rule" (lkV2IndBuildRuleSpec rt pool))
    (hCval : Γ.Has "lk_cval_mk" v2CvalMkSpec)
    (hBox : Γ.Has "lk_box" lkBoxSpec)
    (hRvMk : Γ.Has "lk_rec_val_mk" v2RecValMkSpec)
    (hRvFin : Γ.Has "lk_rec_val_finish" v2RecValFinishSpec)
    (hCiRec : Γ.Has "lk_cinfo_mk_rec"
      (v2CinfoMkSpec (fun H rv p => LkRecursorVal.Realizes H LkPersistMap.empty rv p)
        LkConstInfo.recInfo))
    (hAddC : Γ.Has "lk_v2_ind_add_const" lkV2IndAddConstSpec)
    (hNgNe : st + 192#64 ≠ 0#64) (hUiNe : st + 2480#64 ≠ 0#64)
    (hnpLe : nparams.toNat ≤ 16) (hniLe : nindices.toNat ≤ 16)
    (hctLen : ctorList.length ≤ 64) (hnMinEq : nMin1.toNat = ctorList.length)
    (hpL : params.length = 16)
    (hta0 : ta0.length = 32) (hmin0 : minors0.length = 64) (hti0 : ti0.length = 16)
    (hui0 : ui0.length = 16) (hbu0 : bu0.length = 64) (huv0 : uv0.length = 64)
    (hvv0 : vv0.length = 64) (hxs0 : xs0.length = 32) (hidx0 : indices0.length = 16)
    (hadd0 : added0.length = 68) (hrul0 : rulesArr0.length = 64)
    (hta1 : ta1.length = 32) (hmin1 : minors1.length = 64) (hti1 : ti1.length = 16)
    (hui1 : ui1.length = 16) (hbu1 : bu1.length = 64) (huv1 : uv1.length = 64)
    (hvv1 : vv1.length = 64) (hxs1 : xs1.length = 32) (hidx1 : indices1.length = 16)
    (hrul1 : rulesArr1.length = 64)
    (hnIdxLe : nIdxInit1.toNat ≤ nindices.toNat)
    (hng1Bud : ng1.toNat + ctorList.length * 20000 ≤ ngIdx0.toNat + 2600000)
    (hngMax : ngIdx0.toNat + 2600000 ≤ 0xFFFFFFFF)
    (hArAll : ∀ c ∈ ctorList, nparams.toNat ≤ v2ForallArity c.type ∧
      v2ForallArity c.type ≤ nparams.toNat + 64)
    (hCtors0 : LkListRealizes H0 LkPersistMap.empty (LkConstructor.Realizes H0 LkPersistMap.empty)
      ctorList ctors)
    (hCtorsR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) rest)) ctors)
    (hIndNm0 : LiveNameIn H0 indName indNm)
    (hIndNmR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) rest)) indName)
    (hIndC0 : LiveExprIn H0 indConst indConstE)
    (hIndCR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) rest)) indConst)
    (hRecNm0 : LiveNameIn H0 recNm recNmV)
    (hRecNmR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) rest)) recNm)
    (hPfx0 : LiveNameIn H0 ngPfx pfxNm)
    (hPar0 : ∀ k (_hk : k < nparams.toNat) (hkl : k < params.length),
      ∃ fid, LiveExprIn H0 (params[k]'hkl) (.fvar fid) ∧
        HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) rest)) (params[k]'hkl))
    (hAddLive0 : ∀ k (_hk : k < nAdd0.toNat) (hkl : k < added0.length),
      ∃ nm, LiveNameIn H0 (added0[k]'hkl) nm ∧
        HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) rest)) (added0[k]'hkl))
    (hmC1Ok : ∃ mCFid, LiveExprIn H1 mC1 (.fvar mCFid) ∧
      HeapReach H1 (rcSupp (bagAdd (bagAdd (v2BagOfArrPrefix nMin1.toNat minors1)
        (bagAdd (v2BagOfArrPrefix nIdxInit1.toNat indices1)
          (bagAdd (v2BagOfOptPtr mC1) (v2BagOfOptPtr mMaj1))))
        (bagAdd (v2BagOfOptPtr ngPfx) rest))) mC1)
    (hMin1Ok : ∀ k (_hk : k < nMin1.toNat) (hkl : k < minors1.length),
      ∃ fid, LiveExprIn H1 (minors1[k]'hkl) (.fvar fid) ∧
        HeapReach H1 (rcSupp (bagAdd (bagAdd (v2BagOfArrPrefix nMin1.toNat minors1)
          (bagAdd (v2BagOfArrPrefix nIdxInit1.toNat indices1)
            (bagAdd (v2BagOfOptPtr mC1) (v2BagOfOptPtr mMaj1))))
          (bagAdd (v2BagOfOptPtr ngPfx) rest))) (minors1[k]'hkl))
    (hRecTyNe : recTy ≠ 0#64) (hRecTyL : LiveExprIn H1 recTy recTyE)
    (hRecLpsNe : recLps ≠ 0#64) (hRecLpsL : LiveLpsIn H1 recLps recLpsV)
    (hRecLvlsNe : recLvls ≠ 0#64) (hRecLvlsL : LiveLevelsIn H1 recLvls recLvlUs)
    (hRecLvlsDb : ∀ u ∈ recLvlUs, u.DepthBounded)
    (hle01 : LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) rest))) H0 H1)
    (hKeep1 : ∀ q c, (q = stRaw ∨ q = envRaw ∨
      ∀ mX, v2IndTcOuterMem st rt pool envRaw stRaw lh0 ln0 tmpErr0
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngIdx0 nindices params ta0
        (v2RecBuildExtraMem st levels recNm 0#64 0#64 tmpFv0 minors0 ti0 ui0 bu0 uv0 vv0 xs0
          (v2RecFullExtraMem st lparams origTy ctors elimLvl isK hasLE 0#64 0#64 nAdd0
            indices0 added0 rulesArr0 F))) mX → q ∈ mX) →
      q ≠ 0#64 ∧ 16 ≤ c ∧ q.toNat + c < 2 ^ 64 → ext0 q = some c → ext1 q = some c)
    (hTc1 : v2IndTcPre st rt pool envRaw stRaw lh1 ln1 te1 H1 ext1 ed0 td1 lctxN1
      (bagAdd (v2BagOfOptPtr recLvls) (bagAdd (v2BagOfOptPtr recLps) (bagAdd (v2BagOfOptPtr recTy)
        (bagAdd (bagAdd (v2BagOfArrPrefix nMin1.toNat minors1)
          (bagAdd (v2BagOfArrPrefix nIdxInit1.toNat indices1)
            (bagAdd (v2BagOfOptPtr mC1) (v2BagOfOptPtr mMaj1))))
          (bagAdd (v2BagOfOptPtr ngPfx) rest)))))
      (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng1 nindices params ta1
        (v2RecBuildExtraMem st levels recNm mC1 nMin1 tmpFv1 minors1 ti1 ui1 bu1 uv1 vv1 xs1
          (v2RecFullExtraMem st lparams origTy ctors elimLvl isK hasLE nIdxInit1 mMaj1 nAdd0
            indices1 added0 rulesArr1 F))) m1)
    (hQ : ∀ (rc te' : BitVec 32) (lh' ln' ng' mC' nMin' tmpFv' nIdxInit' mMaj' nAdd' : BitVec 64)
      (ta' minors' ti' ui' bu' uv' vv' xs' indices' added' rulesArr' lctxN' : List (BitVec 64))
      (H' : LkHeapMap) (ext' : AllocMap) (ed' : LkDecodeEnvData) (td' : LkDecodeTcStateData)
      (m' : Mem 64),
      let Radded := bagAdd (v2BagOfArrPrefix nMin'.toNat minors')
        (bagAdd (v2BagOfArrPrefix nIdxInit'.toNat indices')
          (bagAdd (v2BagOfOptPtr mC') (v2BagOfOptPtr mMaj')))
      let Rbase' := bagAdd Radded (bagAdd (v2BagOfOptPtr ngPfx) rest)
      ta'.length = 32 → minors'.length = 64 → ti'.length = 16 → ui'.length = 16 →
      bu'.length = 64 → uv'.length = 64 → vv'.length = 64 → xs'.length = 32 →
      indices'.length = 16 → added'.length = 68 → rulesArr'.length = 64 →
      nIdxInit'.toNat ≤ nindices.toNat → nMin'.toNat ≤ ctorList.length →
      nAdd'.toNat ≤ nAdd0.toNat + 1 → ng'.toNat ≤ ngIdx0.toNat + 2600000 →
      LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) rest))) H0 H' →
      (∀ q c, (q = stRaw ∨ q = envRaw ∨
      ∀ mX, v2IndTcOuterMem st rt pool envRaw stRaw lh0 ln0 tmpErr0
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ngIdx0 nindices params ta0
          (v2RecBuildExtraMem st levels recNm 0#64 0#64 tmpFv0 minors0 ti0 ui0 bu0 uv0 vv0 xs0
            (v2RecFullExtraMem st lparams origTy ctors elimLvl isK hasLE 0#64 0#64 nAdd0
              indices0 added0 rulesArr0 F))) mX → q ∈ mX) →
        q ≠ 0#64 ∧ 16 ≤ c ∧ q.toNat + c < 2 ^ 64 → ext0 q = some c → ext' q = some c) →
      (∀ k (_hk : k < nAdd'.toNat) (hkl : k < added'.length),
        ∃ nm, LiveNameIn H' (added'[k]'hkl) nm ∧
          HeapReach H' (rcSupp Rbase') (added'[k]'hkl)) →
      (rc = 0#32 →
        (∃ mCFid, LiveExprIn H' mC' (.fvar mCFid) ∧ HeapReach H' (rcSupp Rbase') mC') ∧
        (∀ k (_hk : k < nMin'.toNat) (hkl : k < minors'.length),
          ∃ fid, LiveExprIn H' (minors'[k]'hkl) (.fvar fid) ∧
            HeapReach H' (rcSupp Rbase') (minors'[k]'hkl))) →
      v2IndTcPre st rt pool envRaw stRaw lh' ln' te' H' ext' ed' td' lctxN' Rbase'
        (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng' nindices params ta'
          (v2RecBuildExtraMem st levels recNm mC' nMin' tmpFv' minors' ti' ui' bu' uv' vv' xs'
            (v2RecFullExtraMem st lparams origTy ctors elimLvl isK hasLE nIdxInit' mMaj' nAdd'
              indices' added' rulesArr' F))) m' →
      Q (rc, ()) m') :
    wp Γ Q (fun _ _ _ _ => False) (v2DrPass5cRulesExpr st rt recTy recLps recLvls) m1 := by
  let Rbase := bagAdd (v2BagOfOptPtr ngPfx) rest
  let Radded := bagAdd (v2BagOfArrPrefix nMin1.toNat minors1)
    (bagAdd (v2BagOfArrPrefix nIdxInit1.toNat indices1)
      (bagAdd (v2BagOfOptPtr mC1) (v2BagOfOptPtr mMaj1)))
  let Rbase1 := bagAdd Radded Rbase
  conv => arg 4; whnf
  apply wp_call_of_spec; apply hNil; dsimp only [vals, Arg.val, lkListNilSpec]
  refine wp_join_group (ts := [i64, i64])
    (v2DrPass5cJoinPost st rt pool envRaw stRaw lh0 ln0 nparams indName indConst ngPfx ngIdx0
      nindices levels recNm tmpFv0 lparams origTy ctors elimLvl nAdd0 lh1 ln1 mC1 nMin1 nIdxInit1
      mMaj1 recTy recLps tmpErr0 isK hasLE params ta0 minors0 ti0 ui0 bu0 uv0 vv0 xs0 indices0
      added0 rulesArr0 minors1 ti1 indices1 lctxN1 H0 H1 ext0 ed0 rest recTyE recLpsV F)
    (fun _J ⟨_, rulesF, ()⟩ mF ⟨ngF, tmpFvF, teF, taF, uiF, buF, uvF, vvF, xsF, rulesArrF,
        HF, extF, tdF, rulesV, htaF, huiF, hbuF, huvF, hvvF, hxsF, hrulF, hngF, hle0F, hle1F,
        hKeepF, hRecTyF, hRecLpsF, hRulesNeF, hRulesLF, hTcF⟩ => by
      have hmCF : ∃ mCFid, LiveExprIn HF mC1 (.fvar mCFid) ∧ HeapReach HF (rcSupp Rbase1) mC1 := by
        obtain ⟨fid, hL, hR⟩ := hmC1Ok
        exact ⟨fid, liveExprIn_mono_on hle1F v2Step hR hL,
          v2RMono hle1F hR⟩
      have hMinF : ∀ k (_hk : k < nMin1.toNat) (hkl : k < minors1.length),
          ∃ fid, LiveExprIn HF (minors1[k]'hkl) (.fvar fid) ∧
            HeapReach HF (rcSupp Rbase1) (minors1[k]'hkl) := by
        intro k hk hkl; obtain ⟨fid, hL, hR⟩ := hMin1Ok k hk hkl
        exact ⟨fid, liveExprIn_mono_on hle1F v2Step hR hL,
          v2RMono hle1F hR⟩
      have h5d := v2_dr_pass5d_wp hInc hDec hNil hConsNm hCval hBox hRvMk hRvFin hCiRec hAddC
        hnpLe hniLe hctLen hta0 hmin0 hti0 hui0 hbu0 huv0 hvv0 hxs0 hidx0 hadd0 hrul0
        htaF hmin1 hti1 huiF hbuF huvF hvvF hxsF hidx1 hrulF hnIdxLe (by omega) hngF
        hIndNm0 hIndNmR0 hRecNm0 hRecNmR0 hAddLive0 hmCF hMinF
        hRecTyNe hRecTyF hRecLpsNe hRecLpsF hRulesNeF hRulesLF hle0F hKeepF hTcF hQ
      dsimp only [v2DrPass5dExpr, v2DrPass5cRulesExpr, v2DrPass5cAfterLpsExpr,
        v2DrPass5cHeadExpr, v2DrPass5bExpr, v2DrPass5aTailExpr] at h5d
      exact h5d)
    (fun J hJ => ?_)
  obtain ⟨_, hm1_he⟩ : ∃ R, (cell (t := i32) (st + 156#64) hasLE ⋆ cell64 (st + 80#64) ctors ⋆
    R) m1 := by
    have hm := hTc1.2.2.2.2.2.2.2.2.2.2.2
    unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2RecBuildExtraMem
      v2RecFullExtraMem at hm
    exact ⟨_, by fperm hm⟩
  by_cases hLE0 : hasLE = 0#32
  · subst hLE0
    sym => fsteps; ftactic =>
      clear hm1_he
      apply wp_call_of_spec; dsimp only [vals, Arg.val]
      refine v2_pos_dec_extra_step hDec hRecLvlsNe hTc1 fun _ H2 m2 hle12 hTc2 => ?_
      have hle12_r : LkHeapLeOn (HeapReach H1 (rcSupp Rbase1)) H1 H2 :=
        hle12.anti fun p hp => heapReach_mono_roots
          (fun q hq => by simp only [rcSupp, Rbase1, Radded, Rbase, bagAdd] at hq ⊢; omega) hp
      have hle02 : LkHeapLeOn (HeapReach H0 (rcSupp Rbase)) H0 H2 :=
        lkHeapLeOn_reach_trans hle01
          (hle12_r.anti fun p hp => heapReach_mono_roots
            (fun q hq => by simp only [rcSupp, Rbase1, Radded, Rbase, bagAdd] at hq ⊢; omega) hp)
      have hRecTy2 := liveExprIn_mono_on hle12 v2Step
        (TwoZoneReach.root (by
          simp only [rcSupp, bagAdd, v2BagOfOptPtr, hRecTyNe, ↓reduceIte,
            bagSingle]; omega)) hRecTyL
      have hRecLps2 := liveLpsIn_mono_on hle12 v2Step
        (TwoZoneReach.root (by
          simp only [rcSupp, bagAdd, v2BagOfOptPtr, hRecLpsNe, ↓reduceIte,
            bagSingle]; omega)) hRecLpsL
      have hTc2_nil : v2IndTcPre st rt pool envRaw stRaw lh1 ln1 te1 H2 ext1 ed0 td1 lctxN1
          (bagAdd (v2BagOfOptPtr 1#64) (bagAdd (v2BagOfOptPtr recLps)
            (bagAdd (v2BagOfOptPtr recTy) Rbase1)))
          (v2IndPosExtraMem st pool nparams indName indConst ngPfx ng1 nindices params ta1
            (v2RecBuildExtraMem st levels recNm mC1 nMin1 tmpFv1 minors1 ti1 ui1 bu1 uv1 vv1 xs1
              (v2RecFullExtraMem st lparams origTy ctors elimLvl isK 0#32 nIdxInit1 mMaj1 nAdd0
                indices1 added0 rulesArr1 F))) m2 := by
        have hInvS := v2HeapInv_add_scalar (s := 1#64) hTc2.2.2.2.2.2.2.2.2.1 (Or.inr (by decide))
        have hEq : rcAdd1 (bagAdd td1.bag (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lh1)
            (bagAdd (v2BagOfOptPtr recLps) (bagAdd (v2BagOfOptPtr recTy) Rbase1))))) 1#64 =
            bagAdd td1.bag (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr lh1)
              (bagAdd (v2BagOfOptPtr 1#64) (bagAdd (v2BagOfOptPtr recLps)
                (bagAdd (v2BagOfOptPtr recTy) Rbase1))))) := by
          funext q; simp only [rcAdd1, bagAdd, v2BagOfOptPtr]
          have h10 : (1#64 : BitVec 64) ≠ 0#64 := by decide
          rw [ite_eq_right h10]; simp only [bagSingle]
          by_cases hq1 : q = 1#64
          · subst hq1; simp; omega
          · simp [hq1]
        exact ⟨hTc2.1, hTc2.2.1, hTc2.2.2.1, hTc2.2.2.2.1, hTc2.2.2.2.2.1, hTc2.2.2.2.2.2.1,
          hTc2.2.2.2.2.2.2.1, hTc2.2.2.2.2.2.2.2.1, hEq ▸ hInvS, hTc2.2.2.2.2.2.2.2.2.2.1,
          hTc2.2.2.2.2.2.2.2.2.2.2.1, hTc2.2.2.2.2.2.2.2.2.2.2.2⟩
      dsimp only [wp]; exact hJ (1#64, 1#64, ()) m2
        ⟨ng1, tmpFv1, te1, ta1, ui1, bu1, uv1, vv1, xs1, rulesArr1, H2, ext1, td1, [],
         hta1, hui1, hbu1, huv1, hvv1, hxs1, hrul1, by omega, hle02, hle12_r, hKeep1,
         hRecTy2, hRecLps2, by decide, rfl, hTc2_nil⟩
  · sym => fsteps_nogrp; ftactic =>
      clear hm1_he
      have hThen := v2_dr_pass5c_then_wp hIsSc hGet hDec hDecArr hConsRule hBuildRule hNgNe hUiNe
        hnpLe hniLe hctLen hnMinEq hpL hta0 hmin0 hti0 hui0 hbu0 huv0 hvv0 hxs0 hidx0 hadd0 hrul0
        hta1 hmin1 hti1 hui1 hbu1 huv1 hvv1 hxs1 hidx1 hrul1 hnIdxLe hng1Bud hngMax hArAll
        hCtors0 hCtorsR0 hIndNm0 hIndNmR0 hIndC0 hIndCR0 hRecNm0 hRecNmR0 hPfx0 hPar0 hAddLive0
        hmC1Ok hMin1Ok hRecTyNe hRecTyL hRecLpsNe hRecLpsL hRecLvlsNe hRecLvlsL hRecLvlsDb
        hle01 hKeep1 hTc1 hJ hQ
      dsimp only [v2DrPass5cThenExpr, v2DrPass5cRulesExpr, v2DrPass5cAfterLpsExpr,
        v2DrPass5cHeadExpr, v2DrPass5bExpr, v2DrPass5aTailExpr] at hThen
      exact hThen

#assert_std3 v2DrPass5cJoinPost
#assert_std3 v2DrPass5cBuildInv
#assert_std3 v2DrPass5cThenExpr
#assert_std3 v2DrPass5cRevExpr
#assert_std3 v2DrPass5cBuildStepExpr
#assert_std3 v2_dr_pass5c_rev_loop_wp
#assert_std3 v2_dr_pass5c_build_step_wp
#assert_std3 v2_dr_pass5c_then_wp
#assert_std3 v2_dr_pass5c_rules_wp

end
end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeDeclRec5c
