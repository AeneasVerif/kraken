/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeCheckType
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeCheckCtors
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeDeclRecBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeCheckRec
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

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeAddIndBase

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsLeanObjDec
open Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.Name Core.Level Core.ProofsTwoZone
open Core.ProofsCoreAlgName Core.ProofsCoreAlgLevel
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
open UnivV2SimpleIndSafeDeclRecBase UnivV2SimpleIndSafeCheckRecBase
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
    throwError "SingleFile.UnivV2SimpleIndSafeAddIndBase leaked arch imports: {arch.toList}"

public section

/-! ## 1. `lkSfV2AdAddInductiveSpec` & Continuation Extractors -/

/-- Exact total memory-safety WP spec of `lk_sf_v2_ad_add_inductive` (`32/32`, `0` leaks,
`M = 0`, `fuel = 128`, `XPost := False`, ZERO open hypothesis structures!). -/
@[expose] def lkSfV2AdAddInductiveSpec (rt pool : BitVec 64) :
    Spec [i64, i64, i64, i64, i64, i64] [i32] :=
  fun (tcCtx, rtArg, poolArg, envRaw, decl, outErr, ()) m Q _ =>
    rtArg = rt ∧ poolArg = pool ∧
    ∃ (stRaw hooks mrdP fuelP : BitVec 64) (errP padP oe0 : BitVec 32)
      (H0 : LkHeapMap) (ext0 : AllocMap) (ed0 : LkDecodeEnvData) (td0 : LkDecodeTcStateData)
      (declV : LkDecl) (R0 : Bag) (F : Mem 64 → Prop),
      let outMem : BitVec 32 → Mem 64 → Prop :=
        fun oe => if outErr = 0#64 then emp else cell (t := i32) outErr oe
      let F_call : BitVec 32 → Mem 64 → Prop :=
        fun oe => sfCtxMem tcCtx stRaw hooks mrdP fuelP errP padP ⋆ outMem oe ⋆ F
      rt ≠ 0#64 ∧ tcCtx ≠ 0#64 ∧ envRaw ≠ 0#64 ∧ stRaw ≠ 0#64 ∧ decl ≠ 0#64 ∧
      sfSafeEnvInv (H0, ext0) envRaw ed0 ∧ sfSafeTcInv (H0, ext0) stRaw envRaw td0 ∧
      v2EnvRecArityOk (H0, ext0) ed0 ∧ td0.ngIdx.toNat ≤ 0xFFFFFFFF ∧
      LiveDeclIn H0 decl declV ∧ HeapReach H0 (rcSupp R0) decl ∧
      v2HeapInv H0 (bagAdd td0.bag (bagAdd ed0.bag R0)) ∧
      v2ExtFramedSplit ext0 0#64 stRaw envRaw ed0 td0 (F_call oe0) ∧
      LkExtFramed ext0
        (td0.mem (H0, ext0) stRaw rt pool envRaw ⋆ ed0.mem (H0, ext0) envRaw ⋆ F_call oe0) ∧
      (LkTwoZoneExtInv rt H0 LkPersistMap.empty ext0 ⋆
       td0.mem (H0, ext0) stRaw rt pool envRaw ⋆ ed0.mem (H0, ext0) envRaw ⋆ F_call oe0) m ∧
      ∀ (rc : BitVec 32) (H' : LkHeapMap) (ext' : AllocMap) (ed' : LkDecodeEnvData)
        (td' : LkDecodeTcStateData) (m' : Mem 64),
        LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H' →
        (∀ q c, (q = stRaw ∨ q = envRaw ∨ ∀ mF, F_call oe0 mF → q ∈ mF) →
          q ≠ 0#64 ∧ 16 ≤ c ∧ q.toNat + c < 2 ^ 64 → ext0 q = some c → ext' q = some c) →
        sfSafeEnvInv (H', ext') envRaw ed' → sfSafeTcInv (H', ext') stRaw envRaw td' →
        v2EnvRecArityOk (H', ext') ed' → td'.ngIdx.toNat ≤ 0xFFFFFFFF →
        v2HeapInv H' (bagAdd td'.bag (bagAdd ed'.bag R0)) →
        (∃ mF', F_call rc mF' ∧
          v2ExtFramedSplit ext' 0#64 stRaw envRaw ed' td' (Eq mF') ∧
          LkExtFramed ext'
            (td'.mem (H', ext') stRaw rt pool envRaw ⋆ ed'.mem (H', ext') envRaw ⋆ Eq mF') ∧
          (LkTwoZoneExtInv rt H' LkPersistMap.empty ext' ⋆
           td'.mem (H', ext') stRaw rt pool envRaw ⋆ ed'.mem (H', ext') envRaw ⋆ Eq mF') m') →
        Q (rc, ()) m'

/-- Strengthened `lkV2IndDeclareIndCtorsSpec` tracking that every `added'[k]` is reachable from
caller's `Rsrc` (`Rsrc ⊆ R`, independent of TC caches `td.bag`). -/
@[expose] def lkV2IndDeclareIndCtorsSpecSrc : Spec [i64] [i32] :=
  fun (st, ()) m Q _ =>
    ∃ (rt pool envRaw lparams nparams indName origTy ctors nctors : BitVec 64)
      (isImp isK hasPrj hasEta hasLE isRec : BitVec 32) (nindices nAdd0 : BitVec 64)
      (added0 seenCtors : List (BitVec 64)) (H0 : LkHeapMap) (ext0 : AllocMap) (R Rsrc : Bag)
      (envData0 : LkDecodeEnvData) (lps : List LkName) (indNm : LkName) (origTyE : LkExpr)
      (ctorList : List LkConstructor) (F : Mem 64 → Prop),
      rt ≠ 0#64 ∧ added0.length = 68 ∧ seenCtors.length = 64 ∧
      nparams.toNat ≤ 16 ∧ nindices.toNat ≤ 16 ∧ nctors.toNat = ctorList.length ∧
      nctors.toNat ≤ 64 ∧ nAdd0.toNat + 1 + nctors.toNat ≤ 68 ∧
      (∀ q, Rsrc q ≤ R q) ∧
      (∀ c ∈ ctorList, nparams.toNat ≤ v2ForallArity c.type ∧
        v2ForallArity c.type ≤ nparams.toNat + 64) ∧
      (∀ k (_hk : k < nAdd0.toNat) (hkl : k < added0.length),
        ∃ nm, LiveNameIn H0 (added0[k]'hkl) nm ∧ HeapReach H0 (rcSupp Rsrc) (added0[k]'hkl)) ∧
      (∀ k (_hk : k < nctors.toNat) (hkl : k < seenCtors.length),
        ∃ nm, LiveNameIn H0 (seenCtors[k]'hkl) nm ∧ HeapReach H0 (rcSupp R) (seenCtors[k]'hkl)) ∧
      LiveLpsIn H0 lparams lps ∧ HeapReach H0 (rcSupp R) lparams ∧
      LiveNameIn H0 indName indNm ∧ HeapReach H0 (rcSupp Rsrc) indName ∧
      LiveExprIn H0 origTy origTyE ∧ HeapReach H0 (rcSupp R) origTy ∧
      LkListRealizes H0 LkPersistMap.empty (LkConstructor.Realizes H0 LkPersistMap.empty)
        ctorList ctors ∧ HeapReach H0 (rcSupp Rsrc) ctors ∧
      sfSafeEnvInv (H0, ext0) envRaw envData0 ∧ v2EnvRecArityOk (H0, ext0) envData0 ∧
      v2HeapInv H0 (bagAdd envData0.bag R) ∧
      v2EnvExtSplit ext0 envRaw envData0
        (v2DiSliceMem st rt pool envRaw lparams nparams indName origTy ctors nctors
          isImp isK hasPrj hasEta hasLE isRec nindices nAdd0 added0 seenCtors F) ∧
      (LkTwoZoneExtInv rt H0 LkPersistMap.empty ext0 ⋆ envData0.mem (H0, ext0) envRaw ⋆
        v2DiSliceMem st rt pool envRaw lparams nparams indName origTy ctors nctors
          isImp isK hasPrj hasEta hasLE isRec nindices nAdd0 added0 seenCtors F) m ∧
      ∀ (rc : BitVec 32) (nAdd' : BitVec 64) (added' : List (BitVec 64))
        (H' : LkHeapMap) (ext' : AllocMap) (envData' : LkDecodeEnvData) (m' : Mem 64),
        added'.length = 68 → nAdd'.toNat ≤ nAdd0.toNat + 1 + nctors.toNat →
        LkHeapLeOn (HeapReach H0 (rcSupp R)) H0 H' →
        (∀ q c, (q = envRaw ∨ ∀ mF, v2DiSliceMem st rt pool envRaw lparams nparams indName origTy
          ctors nctors isImp isK hasPrj hasEta hasLE isRec nindices nAdd0 added0 seenCtors F mF →
          q ∈ mF) →
          ext0 q = some c → ext' q = some c) →
        (∀ q c, ext' q = some c → (envData'.es ≠ 0#64 ∧ q = envData'.es) ∨
          ((envData0.es ≠ 0#64 → q ≠ envData0.es) ∧ ext0 q = some c)) →
        (∀ k (_hk : k < nAdd'.toNat) (hkl : k < added'.length),
          ∃ nm, LiveNameIn H' (added'[k]'hkl) nm ∧ HeapReach H' (rcSupp Rsrc) (added'[k]'hkl)) →
        sfSafeEnvInv (H', ext') envRaw envData' → v2EnvRecArityOk (H', ext') envData' →
        v2HeapInv H' (bagAdd envData'.bag R) →
        LkExtFramed ext' (envData'.mem (H', ext') envRaw ⋆
          v2DiSliceMem st rt pool envRaw lparams nparams indName origTy ctors nctors
            isImp isK hasPrj hasEta hasLE isRec nindices nAdd' added' seenCtors F) →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext' ⋆ envData'.mem (H', ext') envRaw ⋆
          v2DiSliceMem st rt pool envRaw lparams nparams indName origTy ctors nctors
            isImp isK hasPrj hasEta hasLE isRec nindices nAdd' added' seenCtors F) m' →
        Q (rc, ()) m'

/-- Tail-recursive stepper skipping through `lk_sf_v2_ad_add_inductive_body` to call `fn`. -/
@[expose] def v2AiSkipTo (fn : Sym) : Nat → Expr Val Cont [i32] → Expr Val Cont [i32]
  | 0, e => e
  | n + 1, e =>
    match e with
    | .call (bs := bs) f _ k =>
      if f == fn then e else v2AiSkipTo fn n (k (v2CcDefaultTup bs))
    | .let_ (ts := ts) _ k => v2AiSkipTo fn n (k (v2CcDefaultTup ts))
    | .load (t := t) _ k => v2AiSkipTo fn n (k (default : Val t))
    | .store _ _ k => v2AiSkipTo fn n k
    | .jnz _ _ fls => v2AiSkipTo fn n fls
    | .group (sig := [ts]) bs k =>
      if ts.isEmpty then v2AiSkipTo fn n (k (fun _ _ => True, ()))
      else v2AiSkipTo fn n ((bs (fun _ _ => True, ())).get .here (v2CcDefaultTup ts))
    | _ => e

/-- Continuation starting at `u32 rc = lk_v2_ind_check_type(st);` (Phases 1–6 + cleanup). -/
@[expose] def v2AiPhases13Expr (tcCtx rt pool envRaw decl outErr st : BitVec 64) :
    Expr Val Cont [i32] :=
  v2AiSkipTo "lk_v2_ind_check_type" 120
    (v2KCall (bs := [i64]) (st, ())
      (v2AiSkipTo "c0_mheap_malloc" 60
        (lk_sf_v2_ad_add_inductive_body Val Cont (tcCtx, rt, pool, envRaw, decl, outErr, ()))))

/-- Continuation starting at `if (rc == 0) rc = lk_v2_ind_declare_ind_ctors(st);` (Phases 4–6 +
cleanup). -/
@[expose] def v2AiPhases46Expr (tcCtx rt pool envRaw decl outErr st : BitVec 64) (rc3 : BitVec 32) :
    Expr Val Cont [i32] :=
  v2KGrpB0 (ts := [i32]) (fun _ _ => True) (rc3, ())
    (v2DrSkip 2 (v2AiPhases13Expr tcCtx rt pool envRaw decl outErr st))

/-- Continuation starting at `if (rc == 0) { update_clean_induct_block; destroy(st, 0); } else {
destroy(st, 1); }`! -/
@[expose] def v2AiFinishExpr (tcCtx rt pool envRaw decl outErr st : BitVec 64) (rc : BitVec 32) :
    Expr Val Cont [i32] :=
  v2KGrpB0 (ts := [i32]) (fun _ _ => True) (rc, ())
    (v2DrSkip 2 (v2AiPhases46Expr tcCtx rt pool envRaw decl outErr st 0#32))

/-! ## 2. Out-Error Domain & Split Helpers -/

theorem v2_ai_outMem_dom_eq {tcCtx stRaw hooks mrdP fuelP outErr q : BitVec 64}
    {errP padP oe1 oe2 : BitVec 32} {F : Mem 64 → Prop}
    (h : ∀ mF, (sfCtxMem tcCtx stRaw hooks mrdP fuelP errP padP ⋆
      (if outErr = 0#64 then emp else cell (t := i32) outErr oe1) ⋆ F) mF → q ∈ mF) :
    ∀ mF, (sfCtxMem tcCtx stRaw hooks mrdP fuelP errP padP ⋆
      (if outErr = 0#64 then emp else cell (t := i32) outErr oe2) ⋆ F) mF → q ∈ mF := by
  by_cases ho : outErr = 0#64
  · rw [ite_eq_left ho] at h ⊢; exact h
  · rw [ite_eq_right ho] at h ⊢
    intro mF hmF
    have hE : LkExtFramed (AllocMap.insert AllocMap.empty q 1)
        (cell (t := i32) outErr oe1 ⋆ (sfCtxMem tcCtx stRaw hooks mrdP fuelP errP padP ⋆ F)) := by
      intro q' c hq' mx hmx; simp only [AllocMap.insert, AllocMap.empty] at hq'
      split at hq'
      · subst_vars; exact h mx (by fperm hmx)
      · cases hq'
    exact v2_extFramed_cell32_upd (v2 := oe2) hE q 1 (by simp only [AllocMap.insert, ↓reduceIte])
      mF (by fperm hmF)

theorem v2_ai_split_after_destroy {ext : AllocMap}
    {st stRaw envRaw tcCtx hooks mrdP fuelP outErr : BitVec 64} {errP padP oe0 rc : BitVec 32}
    {ed : LkDecodeEnvData} {td : LkDecodeTcStateData} {F : Mem 64 → Prop}
    (hDisj : ∀ q c, (AllocMap.erase ext st) q = some c →
      q = stRaw ∨ q = envRaw ∨ (ed.es ≠ 0#64 ∧ q = ed.es) ∨
      v2TcCacheBufs td q = some c ∨
      (∀ mF, (sfCtxMem tcCtx stRaw hooks mrdP fuelP errP padP ⋆
        (if outErr = 0#64 then emp else cell (t := i32) outErr oe0) ⋆ F) mF → q ∈ mF)) :
    v2ExtFramedSplit (AllocMap.erase ext st) 0#64 stRaw envRaw ed td
      (sfCtxMem tcCtx stRaw hooks mrdP fuelP errP padP ⋆
        (if outErr = 0#64 then emp else cell (t := i32) outErr rc) ⋆ F) := by
  intro q c hq
  rcases hDisj q c hq with h | h | h | h | hF
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · right; right; right; right; right
    exact v2_ai_outMem_dom_eq hF

/-! ## 4. Large-Block Disjointness (`v2_ai_ext_large_disj` & `v2_ai_hStOnly_of_split`) -/

private theorem v2_ai_slabStride_le_2048 (sc : Nat) : slabStride sc ≤ 2048 := by
  unfold slabStride; split <;> try omega
  repeat (first | split | omega)

private theorem v2_ai_multiLive_exists {regs : List RegionEntry} {p : BitVec 64} {c : Nat}
    (h : multiLive regs p = some c) :
    ∃ (i : Nat) (hi : i < regs.length), (regs[i]'hi).live p = some c := by
  induction regs with
  | nil => simp [multiLive, AllocMap.empty] at h
  | cons r rs ih =>
    simp only [multiLive] at h
    cases hr : r.live p with
    | some c' =>
      rw [hr] at h; cases h; exact ⟨0, by simp, hr⟩
    | none =>
      rw [hr] at h
      obtain ⟨i, hi, hri⟩ := ih h
      exact ⟨i + 1, by simp; omega, hri⟩

private theorem v2_ai_regionsMem_extract {regs : List RegionEntry} {i : Nat}
    (hi : i < regs.length) {m : Mem 64} (hm : regionsMem regs m) :
    ∃ R, (AllocHeapInv (regs[i]'hi).h (regs[i]'hi).base (regs[i]'hi).cap (regs[i]'hi).live ⋆
      R) m := by
  induction regs generalizing i m with
  | nil => simp at hi
  | cons r rs ih =>
    cases i with
    | zero => exact ⟨regionsMem rs, hm⟩
    | succ i' =>
      obtain ⟨m1, m2, hu, hd, hm1, hm2⟩ := sep_iff.mp hm
      obtain ⟨R', hR'⟩ := ih (by simp at hi; omega) hm2
      refine ⟨AllocHeapInv r.h r.base r.cap r.live ⋆ R', ?_⟩
      have h1 : (AllocHeapInv r.h r.base r.cap r.live ⋆
          (AllocHeapInv (rs[i']'(by simp at hi; omega)).h (rs[i']'(by simp at hi; omega)).base
            (rs[i']'(by simp at hi; omega)).cap (rs[i']'(by simp at hi; omega)).live ⋆ R')) m :=
        sep_iff.mpr ⟨m1, m2, hu, hd, hm1, hR'⟩
      fperm h1

/-- Any distinct `ext` key `q ≠ st` in `LkTwoZoneExtInv` lies strictly outside a large (`≥ 4952` B)
live block `[st, st + stCap)`. -/
theorem v2_ai_ext_large_disj {rt st q : BitVec 64} {stCap c : Nat}
    {H : LkHeapMap} {ext : AllocMap} {R : Mem 64 → Prop} {m : Mem 64}
    (hcap : 4952 ≤ stCap) (hSt : ext st = some stCap) (hQ : ext q = some c) (hne : q ≠ st)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ R) m) :
    ¬(st.toNat ≤ q.toNat ∧ q.toNat < st.toNat + stCap) := by
  intro ⟨hlo, hhi⟩
  rcases sep_pure_l.mp hm with ⟨_, hm1⟩
  obtain ⟨w, hmW⟩ := lkZoneCore_unpack (by fperm hm1 :
    (LkZoneCoreInv rt H [] LkHeapMap.empty 0 ext 0 ⋆ (LkPersistMem LkPersistMap.empty ⋆ R)) m)
  have hliveSt : w.live st = some stCap := w.extra st stCap hSt
  have hliveQ : w.live q = some c := w.extra q c hQ
  dsimp only [LkZoneCoreData.mem] at hmW
  obtain ⟨mMh, _, _, _, hMh, _⟩ := sep_iff.mp (by fperm hmW : (MultiHeapInv rt w.regs w.live ⋆ _) m)
  rcases hMh with ⟨ms, hMsWf, hRegsEq, hLiveEq, hMsMem⟩
  rw [← hRegsEq] at hLiveEq
  rw [← hLiveEq] at hliveSt hliveQ
  obtain ⟨i, hi, hriSt⟩ := v2_ai_multiLive_exists hliveSt
  obtain ⟨j, hj, hrjQ⟩ := v2_ai_multiLive_exists hliveQ
  unfold mheapMem at hMsMem
  obtain ⟨mRegs, _, _, _, hmRegs, _⟩ := sep_iff.mp (by fperm hMsMem : (regionsMem ms.regs ⋆ _) mMh)
  obtain ⟨_, hAi⟩ := v2_ai_regionsMem_extract hi hmRegs
  obtain ⟨mAi, _, _, _, hAllocI, _⟩ := sep_iff.mp hAi
  rcases hAllocI with ⟨hs, hAwf, hHsLive, _⟩
  have hHsWf : hs.Wf (ms.regs[i]'hi).h (ms.regs[i]'hi).base (ms.regs[i]'hi).cap := hAwf.1
  have hStAt : hs.liveAt st = some stCap := hHsLive.symm ▸ hriSt
  unfold HeapState.liveAt at hStAt
  split at hStAt
  · rename_i hStIn
    dsimp only at hStAt
    cases hPmSt : hs.pages[(st.toNat - hs.dataBase.toNat) >>> pageShift]? with
    | none => simp [hPmSt] at hStAt
    | some pmSt =>
      rw [hPmSt] at hStAt; dsimp only at hStAt
      by_cases hL : pmSt.state = pageLarge ∧ ((st.toNat - hs.dataBase.toNat) &&& pageMask) = 0
      · rw [ite_eq_left hL] at hStAt
        have hCapEq : pmSt.run_pages.toNat * pageSize = stCap := Option.some.inj hStAt
        have hpidxLt : (st.toNat - hs.dataBase.toNat) >>> pageShift < hs.pages.length := by
          cases hlt : decide ((st.toNat - hs.dataBase.toNat) >>> pageShift < hs.pages.length)
          · simp [List.getElem?_eq_none (by simpa using hlt)] at hPmSt
          · simpa using hlt
        have hPmInfo := hHsWf.2.1.1 ((st.toNat - hs.dataBase.toNat) >>> pageShift) hpidxLt
        have hGetD : hs.pages.getD ((st.toNat - hs.dataBase.toNat) >>> pageShift) default =
          pmSt := by
          rw [List.getD_eq_getElem?_getD, hPmSt]; rfl
        rw [hGetD] at hPmInfo
        obtain ⟨hRunPos, hRunEnd, hInt⟩ := hPmInfo.2.2.1 hL.1
        rcases hHsWf.1 with ⟨hPbEq, hPcEq, hFitI, hMinCapI, hHEq, _, _, hNpEq, _, hNpMax, _, hDbEq,
          hDeEq, hPgsL, _, _⟩
        have hRegWf := (hMsWf.2.2.2.2.2.2.2 i hi).1
        have hPadLe : initPad (ms.regs[i]'hi).base + heapBytes + pageStride * hs.numPages ≤
          (ms.regs[i]'hi).cap := by
          rw [hNpEq]; unfold calcNumPages
          have h1 : min ((ms.regs[i]'hi).cap - initPad (ms.regs[i]'hi).base -
            heapBytes |> (· / pageStride)) maxPages ≤
              ((ms.regs[i]'hi).cap - initPad (ms.regs[i]'hi).base - heapBytes) / pageStride :=
                Nat.min_le_left _ _
          have h2 := Nat.mul_le_mul_left pageStride h1
          have h3 := Nat.mul_div_le ((ms.regs[i]'hi).cap - initPad (ms.regs[i]'hi).base -
            heapBytes) pageStride
          have hMin : initPad (ms.regs[i]'hi).base + heapBytes + pageStride ≤ (ms.regs[i]'hi).cap :=
            hMinCapI
          dsimp only at h2; omega
        have hHdrNat : (ms.regs[i]'hi).h.toNat = (ms.regs[i]'hi).base.toNat +
          initPad (ms.regs[i]'hi).base := by
          rw [hRegWf.2.1]; have h1 := hFitI; have h2 := hMinCapI; unfold heapBytes pageStride at h2;
            bv_omega
        have hS : pageStride = metaBytes + pageSize := rfl
        have hDbNat : hs.dataBase.toNat =
            (ms.regs[i]'hi).base.toNat + initPad (ms.regs[i]'hi).base + heapBytes + metaBytes *
              hs.numPages := by
          change hs.hdr.data_base.toNat = _; rw [hDbEq]
          have hMetaLe : metaBytes * hs.numPages ≤ pageStride * hs.numPages :=
            Nat.mul_le_mul_right _ (by rw [hS]; omega)
          have hBnd : (ms.regs[i]'hi).h.toNat + (heapBytes + metaBytes * hs.numPages) < 2 ^ 64 := by
            omega
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by
            omega), Nat.mod_eq_of_lt (by omega)]; omega
        have hDeNat : hs.dataEnd.toNat =
            (ms.regs[i]'hi).base.toNat + initPad (ms.regs[i]'hi).base + heapBytes + pageStride *
              hs.numPages := by
          change hs.hdr.data_end.toNat = _; rw [hDeEq]
          have hBnd : (ms.regs[i]'hi).h.toNat + (heapBytes + pageStride * hs.numPages) <
            2 ^ 64 := by omega
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by
            omega), Nat.mod_eq_of_lt (by omega)]; omega
        have hBaseLe : (ms.regs[i]'hi).base.toNat ≤ hs.dataBase.toNat := by omega
        have hEndLe : hs.dataEnd.toNat ≤ (ms.regs[i]'hi).base.toNat + (ms.regs[i]'hi).cap := by
          omega
        have hSpanLe : hs.dataBase.toNat + hs.pages.length * pageSize = hs.dataEnd.toNat := by
          rw [hPgsL, hDbNat, hDeNat, hS, Nat.add_mul, Nat.mul_comm hs.numPages pageSize]; omega
        have hShiftEq : ∀ x : Nat, x >>> pageShift = x / pageSize := fun x => by
          unfold pageShift pageSize; exact Nat.shiftRight_eq_div_pow x 12
        have hMaskEq : ∀ x : Nat, x &&& pageMask = x % pageSize := fun x => by
          unfold pageMask pageSize; exact Nat.and_two_pow_sub_one_eq_mod x 12
        have hpSz : pageSize = 4096 := rfl
        have hStMod : (st.toNat - hs.dataBase.toNat) % 4096 = 0 := by
          rw [← hpSz, ← hMaskEq]; exact hL.2
        rw [hpSz] at hSpanLe hCapEq
        have hQInData : hs.dataBase.toNat ≤ q.toNat ∧ q.toNat < hs.dataEnd.toNat := by
          rw [hShiftEq, hpSz] at hRunEnd
          have hStEq : st.toNat - hs.dataBase.toNat =
              ((st.toNat - hs.dataBase.toNat) / 4096) * 4096 := by
            have := Nat.div_add_mod (st.toNat - hs.dataBase.toNat) 4096; omega
          omega
        have hQiContains : (ms.regs[i]'hi).contains q := ⟨by omega, by omega⟩
        by_cases hij : i = j
        · subst hij
          have hQAt : hs.liveAt q = some c := hHsLive.symm ▸ hrjQ
          unfold HeapState.liveAt at hQAt
          rw [ite_eq_left hQInData] at hQAt
          dsimp only at hQAt
          let pidxSt := (st.toNat - hs.dataBase.toNat) >>> pageShift
          let pidxQ := (q.toNat - hs.dataBase.toNat) >>> pageShift
          have hPidxRange : pidxSt ≤ pidxQ ∧ pidxQ < pidxSt + pmSt.run_pages.toNat := by
            dsimp only [pidxSt, pidxQ]; rw [hShiftEq, hShiftEq, hpSz]
            have hStEq : st.toNat - hs.dataBase.toNat =
                ((st.toNat - hs.dataBase.toNat) / 4096) * 4096 := by
              have := Nat.div_add_mod (st.toNat - hs.dataBase.toNat) 4096; omega
            omega
          by_cases hpeq : pidxQ = pidxSt
          · have hPmQ : hs.pages[pidxQ]? = some pmSt := by
              rw [hpeq]; exact hPmSt
            change (match hs.pages[pidxQ]? with | some pm => _ | none => none) = some c at hQAt
            rw [hPmQ] at hQAt; dsimp only at hQAt
            have hNeSlab : pmSt.state ≠ pageSlab := by
              rw [hL.1]; decide
            by_cases hpo0 : ((q.toNat - hs.dataBase.toNat) &&& pageMask) = 0
            · have hQMod : (q.toNat - hs.dataBase.toNat) % 4096 = 0 := by
                rw [← hpSz, ← hMaskEq]; exact hpo0
              have hpeq' : (q.toNat - hs.dataBase.toNat) / 4096 =
                  (st.toNat - hs.dataBase.toNat) / 4096 := by
                dsimp only [pidxQ, pidxSt] at hpeq; rwa [hShiftEq, hShiftEq, hpSz] at hpeq
              have hEqNat : q.toNat = st.toNat := by
                have h1 := Nat.div_add_mod (q.toNat - hs.dataBase.toNat) 4096
                have h2 := Nat.div_add_mod (st.toNat - hs.dataBase.toNat) 4096
                omega
              exact hne (BitVec.eq_of_toNat_eq hEqNat)
            · simp only [hL.1, hpo0, and_false, ↓reduceIte] at hQAt; cases hQAt
          · have hPmInt := hInt pidxQ (by omega) hPidxRange.2
            have hQlt : pidxQ < hs.pages.length := by omega
            have hPmQ : hs.pages[pidxQ]? = some (hs.pages[pidxQ]'hQlt) :=
              List.getElem?_eq_getElem hQlt
            have hGetDQ : hs.pages.getD pidxQ default = hs.pages[pidxQ]'hQlt := by
              rw [List.getD_eq_getElem?_getD, hPmQ]; rfl
            rw [hGetDQ] at hPmInt
            change (match hs.pages[pidxQ]? with | some pm => _ | none => none) = some c at hQAt
            rw [hPmQ] at hQAt; dsimp only at hQAt
            have hNeL : (hs.pages[pidxQ]'hQlt).state ≠ pageLarge := by
              rw [hPmInt]; decide
            have hNeS : (hs.pages[pidxQ]'hQlt).state ≠ pageSlab := by rw [hPmInt]; decide
            simp only [hNeL, false_and, ↓reduceIte, hNeS] at hQAt; cases hQAt
        · have hDisj := hMsWf.2.2.2.2.2.2.1 i j hi hj hij
          have hQjContains := (hMsWf.2.2.2.2.2.2.2 j hj).1.2.2.2.2.2 q c hrjQ
          rcases hDisj with h1 | h2 <;>
            (rcases hQiContains with ⟨a1, a2⟩; rcases hQjContains with ⟨b1, b2⟩; omega)
      · rw [ite_eq_right hL] at hStAt
        split at hStAt
        · split at hStAt
          · have hEq := Option.some.inj hStAt
            have hLe := v2_ai_slabStride_le_2048 pmSt.sc_or_ord.toNat
            omega
          · cases hStAt
        · cases hStAt
  · simp at hStAt

/-- Derive `hStOnly` on `Eq mF_actual` directly from `v2ExtFramedSplit` + `LkTwoZoneExtInv`! -/
theorem v2_ai_hStOnly_of_split {rt pool st stRaw envRaw : BitVec 64} {stCap : Nat}
    {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {stMem : Mem 64 → Prop} {m mF_actual : Mem 64}
    (hcap : 4952 ≤ stCap) (hstFit : st.toNat + stCap < 2 ^ 64) (hextSt : ext st = some stCap)
    (hstReg : ∀ mS, stMem mS → region st stCap mS)
    (hSp : v2ExtFramedSplit ext 0#64 stRaw envRaw ed td (stMem ⋆ Eq mF_actual))
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
      td.mem (H, ext) stRaw rt pool envRaw ⋆ ed.mem (H, ext) envRaw ⋆ stMem ⋆ Eq mF_actual) m) :
    ∀ q c, (AllocMap.erase ext st) q = some c →
      q = stRaw ∨ q = envRaw ∨ (ed.es ≠ 0#64 ∧ q = ed.es) ∨
      v2TcCacheBufs td q = some c ∨ (∀ mF, Eq mF_actual mF → q ∈ mF) := by
  intro q c hq
  have hne : q ≠ st := fun heq => by subst heq; simp [AllocMap.erase] at hq
  simp only [AllocMap.erase, hne, ↓reduceIte] at hq
  rcases hSp q c hq with ⟨h0, _⟩ | rfl | rfl | hEs | hCb | hSF
  · exact absurd rfl h0
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl hEs))
  · exact Or.inr (Or.inr (Or.inr (Or.inl hCb)))
  · right; right; right; right
    intro mF hmF; subst hmF
    obtain ⟨mSF, _, _, _, hmSF, _⟩ := sep_iff.mp (by fperm hm : ((stMem ⋆ Eq mF_actual) ⋆ _) m)
    have hqIn : q ∈ mSF := hSF mSF hmSF
    obtain ⟨mS, mF', hu, _, hmS, hmF'⟩ := sep_iff.mp hmSF
    subst hmF'; subst hu
    by_cases hqF : q ∈ mF_actual
    · exact hqF
    · exfalso
      have hqS : q ∈ mS := by
        rw [ExtHashMap.mem_iff_isSome_getElem?] at hqIn ⊢
        have hU : (mS.union mF_actual)[q]? = (mS ∪ mF_actual)[q]? := rfl
        rw [hU, ExtHashMap.getElem?_union] at hqIn
        cases h1 : mS[q]? with
        | some v => simp
        | none =>
          simp only [h1, Option.or_none] at hqIn
          rw [← ExtHashMap.mem_iff_isSome_getElem?] at hqIn
          exact absurd hqIn hqF
      obtain ⟨bs, hbsL, hbsEq⟩ := hstReg mS hmS
      have hIn : st.toNat ≤ q.toNat ∧ q.toNat < st.toNat + stCap := by
        rw [hbsEq, ExtHashMap.mem_iff_isSome_getElem?, get?_At bs st q (by omega)] at hqS
        have hlt : (q - st).toNat < bs.length := Classical.byContradiction fun hge => by
          rw [List.getElem?_eq_none (by omega)] at hqS; simp at hqS
        rw [hbsL] at hlt
        have hSub : (q - st).toNat < stCap := hlt
        bv_omega
      exact v2_ai_ext_large_disj hcap hextSt hq hne
        (by fperm hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ _) m) hIn

/-! ## 3. Commit / Rollback + `lk_v2_ind_destroy` + `*out_err = rc` (`v2_ai_finish_wp`) -/

private theorem v2_ai_cell64_mem_base {a v : BitVec 64} {m : Mem 64}
    (hm : cell64 a v m) : a ∈ m := by
  have h1 : m = (Int.toBytes 8 v.toInt).At a := hm.symm
  rw [h1, ExtHashMap.mem_iff_isSome_getElem?,
    get?_At _ _ _ (by rw [Int.toBytes_length]; decide)]
  simp [BitVec.sub_self, Int.toBytes_length]

theorem v2_ai_finish_wp {Γ : Env} {Q : Post [i32]}
    {tcCtx rt pool envRaw decl outErr st stRaw hooks mrdP fuelP : BitVec 64}
    {errP padP oe0 rc : BitVec 32}
    {lparams nparams indType indName origTy ctors nctors levels indConst resLvl elimLvl recNm :
      BitVec 64}
    {isNz isImp isK hasPrj hasEta hasLE isRec tmpErr : BitVec 32}
    {lh ln ngPfx ngIdx nPInit nIdx nIdxInit mMaj mC nMin nAdd tmpFv : BitVec 64}
    {params indices minors added seenCtors tmpArgs tmpIdxs uIdxs bU uVec vVec xs rulesArr :
      List (BitVec 64)}
    {stCap : Nat} {H0 H : LkHeapMap} {ext0 ext : AllocMap}
    {ed : LkDecodeEnvData} {td : LkDecodeTcStateData} {R0 : Bag} {F : Mem 64 → Prop}
    {m mF_actual : Mem 64}
    (hClean : Γ.Has "lk_env_update_clean_induct_block" v2EnvCleanInductBlkSpec)
    (hDestroy : Γ.Has "lk_v2_ind_destroy" lkV2IndDestroySpec)
    (hstNe : st ≠ 0#64) (hcap4952 : 4952 ≤ stCap) (hstFit : st.toNat + stCap < 2 ^ 64)
    (hextSt : ext st = some stCap)
    (hpL : params.length = 16) (hiL : indices.length = 16) (hmL : minors.length = 64)
    (haL : added.length = 68) (hsL : seenCtors.length = 64) (htaL : tmpArgs.length = 32)
    (htiL : tmpIdxs.length = 16) (huiL : uIdxs.length = 16) (hbL : bU.length = 64)
    (huL : uVec.length = 64) (hvL : vVec.length = 64) (hxL : xs.length = 32)
    (hrL : rulesArr.length = 64)
    (hnMin : nMin.toNat ≤ 64) (hnIdx : nIdxInit.toNat ≤ 16)
    (hnP : nPInit.toNat ≤ 16) (hnAdd : nAdd.toNat ≤ 68)
    (hAddedLive : ∀ k (_hk : k < nAdd.toNat) (hkl : k < added.length),
      ∃ nm, LiveNameIn H (added[k]'hkl) nm ∧
        HeapReach H (rcSupp (bagAdd (v2IndStBag minors indices params nMin nIdxInit nPInit mC mMaj
          recNm elimLvl resLvl indConst levels lh ngPfx) R0)) (added[k]'hkl))
    (hle0 : LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H)
    (hKeep0 : ∀ q c, (q = stRaw ∨ q = envRaw ∨ q ∈ mF_actual) →
      q ≠ 0#64 ∧ 16 ≤ c ∧ q.toNat + c < 2 ^ 64 → ext0 q = some c → ext q = some c)
    (hmFCall : (sfCtxMem tcCtx stRaw hooks mrdP fuelP errP padP ⋆
      (if outErr = 0#64 then emp else cell (t := i32) outErr oe0) ⋆ F) mF_actual)
    (hEnv : sfSafeEnvInv (H, ext) envRaw ed) (hTc : sfSafeTcInv (H, ext) stRaw envRaw td)
    (hAr : v2EnvRecArityOk (H, ext) ed) (hNg : td.ngIdx.toNat ≤ 0xFFFFFFFF)
    (hInv : v2HeapInv H (bagAdd td.bag (bagAdd ed.bag
      (bagAdd (v2IndStBag minors indices params nMin nIdxInit nPInit mC mMaj recNm elimLvl
        resLvl indConst levels lh ngPfx) R0))))
    (hSp : v2ExtFramedSplit ext 0#64 stRaw envRaw ed td
      (v2IndStHdrMem st rt pool envRaw stRaw hooks lparams nparams indType indName origTy ctors
         nctors levels indConst resLvl elimLvl recNm isNz isImp isK hasPrj hasEta hasLE isRec
         tmpErr ⋆
       v2IndStCtxMem st lh ln pool ngPfx ngIdx nPInit nIdx nIdxInit mMaj mC nMin nAdd tmpFv ⋆
       v2IndStArrsMem st params indices minors added seenCtors tmpArgs tmpIdxs uIdxs bU uVec
         vVec xs rulesArr stRaw ⋆
       region (st + 4952#64) (stCap - 4952) ⋆ Eq mF_actual))
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
       td.mem (H, ext) stRaw rt pool envRaw ⋆ ed.mem (H, ext) envRaw ⋆
       v2IndStHdrMem st rt pool envRaw stRaw hooks lparams nparams indType indName origTy ctors
         nctors levels indConst resLvl elimLvl recNm isNz isImp isK hasPrj hasEta hasLE isRec
         tmpErr ⋆
       v2IndStCtxMem st lh ln pool ngPfx ngIdx nPInit nIdx nIdxInit mMaj mC nMin nAdd tmpFv ⋆
       v2IndStArrsMem st params indices minors added seenCtors tmpArgs tmpIdxs uIdxs bU uVec
         vVec xs rulesArr stRaw ⋆
       region (st + 4952#64) (stCap - 4952) ⋆ Eq mF_actual) m)
    (hQ : ∀ (rc' : BitVec 32) (H' : LkHeapMap) (ext' : AllocMap) (ed' : LkDecodeEnvData)
      (td' : LkDecodeTcStateData) (m' : Mem 64),
      let F_call := fun oe => sfCtxMem tcCtx stRaw hooks mrdP fuelP errP padP ⋆
        (if outErr = 0#64 then emp else cell (t := i32) outErr oe) ⋆ F
      LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H' →
      (∀ q c, (q = stRaw ∨ q = envRaw ∨ ∀ mF, F_call oe0 mF → q ∈ mF) →
        q ≠ 0#64 ∧ 16 ≤ c ∧ q.toNat + c < 2 ^ 64 → ext0 q = some c → ext' q = some c) →
      sfSafeEnvInv (H', ext') envRaw ed' → sfSafeTcInv (H', ext') stRaw envRaw td' →
      v2EnvRecArityOk (H', ext') ed' → td'.ngIdx.toNat ≤ 0xFFFFFFFF →
      v2HeapInv H' (bagAdd td'.bag (bagAdd ed'.bag R0)) →
      (∃ mF', F_call rc' mF' ∧
        v2ExtFramedSplit ext' 0#64 stRaw envRaw ed' td' (Eq mF') ∧
        LkExtFramed ext' (td'.mem (H', ext') stRaw rt pool envRaw ⋆ ed'.mem (H', ext') envRaw ⋆
          Eq mF') ∧
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext' ⋆
         td'.mem (H', ext') stRaw rt pool envRaw ⋆ ed'.mem (H', ext') envRaw ⋆ Eq mF') m') →
      Q (rc', ()) m') :
    wp Γ Q (fun _ _ _ _ => False) (v2AiFinishExpr tcCtx rt pool envRaw decl outErr st rc) m := by
  let stBag := v2IndStBag minors indices params nMin nIdxInit nPInit mC mMaj recNm elimLvl
    resLvl indConst levels lh ngPfx
  let stMem :=
    v2IndStHdrMem st rt pool envRaw stRaw hooks lparams nparams indType indName origTy ctors
      nctors levels indConst resLvl elimLvl recNm isNz isImp isK hasPrj hasEta hasLE isRec tmpErr ⋆
    v2IndStCtxMem st lh ln pool ngPfx ngIdx nPInit nIdx nIdxInit mMaj mC nMin nAdd tmpFv ⋆
    v2IndStArrsMem st params indices minors added seenCtors tmpArgs tmpIdxs uIdxs bU uVec
      vVec xs rulesArr stRaw ⋆
    region (st + 4952#64) (stCap - 4952)
  let F_call : BitVec 32 → Mem 64 → Prop := fun oe =>
    sfCtxMem tcCtx stRaw hooks mrdP fuelP errP padP ⋆
    (if outErr = 0#64 then emp else cell (t := i32) outErr oe) ⋆ F
  have hstReg : ∀ mS, stMem mS → region st stCap mS := fun mS hmS => by
    have h1 : (v2IndStHdrMem st rt pool envRaw stRaw hooks lparams nparams indType indName origTy
        ctors nctors levels indConst resLvl elimLvl recNm isNz isImp isK hasPrj hasEta hasLE isRec
          tmpErr ⋆
      v2IndStCtxMem st lh ln pool ngPfx ngIdx nPInit nIdx nIdxInit mMaj mC nMin nAdd tmpFv ⋆
      array64 (st + 272#64) params ⋆ array64 (st + 400#64) indices ⋆
      array64 (st + 528#64) minors ⋆ array64 (st + 1040#64) added ⋆
      array64 (st + 1584#64) seenCtors ⋆ array64 (st + 2096#64) tmpArgs ⋆
      array64 (st + 2352#64) tmpIdxs ⋆ array64 (st + 2480#64) uIdxs ⋆
      array64 (st + 2608#64) bU ⋆ array64 (st + 3120#64) uVec ⋆
      array64 (st + 3632#64) vVec ⋆ array64 (st + 4144#64) xs ⋆
      array64 (st + 4400#64) rulesArr ⋆
      sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
      region (st + 4952#64) (stCap - 4952)) mS := by
      dsimp only [stMem] at hmS; unfold v2IndStArrsMem at hmS; fperm hmS
    have h2 := v2_indSt_to_region4952 hpL hiL hmL haL hsL htaL htiL huiL hbL huL hvL hxL hrL h1
    rw [← region_merge_eq (n1 := 4952) (n2 := stCap - 4952) (n := stCap) (by omega) (by omega)]
    exact h2
  have hStOnly : ∀ q c, (AllocMap.erase ext st) q = some c →
      q = stRaw ∨ q = envRaw ∨ (ed.es ≠ 0#64 ∧ q = ed.es) ∨
      v2TcCacheBufs td q = some c ∨ (∀ mF, Eq mF_actual mF → q ∈ mF) :=
    v2_ai_hStOnly_of_split hcap4952 hstFit hextSt hstReg
      (by intro q c hq; rcases hSp q c hq with h | h | h | h | h | hF
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
          · right; right; right; right; right; intro mx hmx; exact hF mx (by
              dsimp only [stMem] at hmx; fperm hmx))
      (by dsimp only [stMem]; fperm hm)
  have hFr : LkExtFramed ext (ed.mem (H, ext) envRaw ⋆ stMem ⋆ (td.mem (H,
    ext) stRaw rt pool envRaw ⋆ Eq mF_actual)) :=
    fun q c hq mx hmx => v2ExtFramed_of_split (H := H) (rt := rt) (pool := pool) hSp q c hq mx
      (by dsimp only [stMem] at hmx; fperm hmx)
  have hFrErase : ∀ q c, (AllocMap.erase ext st) q = some c →
      q = envRaw ∨ (ed.es ≠ 0#64 ∧ q = ed.es) ∨
      (∀ mF, (td.mem (H, ext) stRaw rt pool envRaw ⋆ Eq mF_actual) mF → q ∈ mF) := by
    intro q c hq
    rcases hStOnly q c hq with rfl | rfl | hEs | hCb | hFc
    · right; right; intro mF hmF
      exact sep_mem_of_left (P := cell64 q rt)
        (by unfold LkDecodeTcStateData.mem at hmF; fperm hmF) (fun _ => v2_ai_cell64_mem_base)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl hEs)
    · right; right; intro mF hmF
      exact sep_mem_of_left hmF (fun _ => v2_cacheBufs_mem_td hCb)
    · right; right; intro mF hmF
      exact sep_mem_of_left (by fperm hmF : (Eq mF_actual ⋆ _) mF) hFc
  have hNotSt : ∀ q, q ∈ mF_actual → q ≠ st := by
    intro q hq heq; subst heq
    obtain ⟨_, hmSplit⟩ : ∃ R, (Eq mF_actual ⋆ (cell64 q rt ⋆ R)) m := by
      unfold v2IndStHdrMem at hm; exact ⟨_, by fperm hm⟩
    obtain ⟨m1, m2, _, hd, hm1, hm2⟩ := sep_iff.mp hmSplit
    exact sep_disjoint_mem_ne (sep_iff.mpr ⟨m1, m2, rfl, hd, hm1, hm2⟩) (fun _ hm' => hm' ▸ hq)
      (fun _ h => sep_mem_of_left h fun _ => v2_ai_cell64_mem_base) rfl
  have hNotStTd : ∀ q, (∀ mT, td.mem (H, ext) stRaw rt pool envRaw mT → q ∈ mT) → q ≠ st := by
    intro q hq heq; subst heq
    obtain ⟨_, hmSplit⟩ : ∃ R, (td.mem (H, ext) stRaw rt pool envRaw ⋆ (cell64 q rt ⋆ R)) m := by
      unfold v2IndStHdrMem at hm; exact ⟨_, by fperm hm⟩
    obtain ⟨m1, m2, _, hd, hm1, hm2⟩ := sep_iff.mp hmSplit
    exact sep_disjoint_mem_ne (sep_iff.mpr ⟨m1, m2, rfl, hd, hm1, hm2⟩) hq
      (fun _ h => sep_mem_of_left h fun _ => v2_ai_cell64_mem_base) rfl
  have hStRawNeSt : stRaw ≠ st := hNotStTd stRaw fun _ hT => by
    unfold LkDecodeTcStateData.mem at hT
    exact sep_mem_of_left (by fperm hT : (cell64 stRaw rt ⋆ _) _) fun _ => v2_ai_cell64_mem_base
  have hEnvRawNeSt : envRaw ≠ st := by
    intro heq; subst heq
    obtain ⟨_, hmSplit⟩ : ∃ R, (ed.mem (H, ext) envRaw ⋆ (cell64 envRaw rt ⋆ R)) m := by
      unfold v2IndStHdrMem at hm; exact ⟨_, by fperm hm⟩
    obtain ⟨m1, m2, _, hd, hm1, hm2⟩ := sep_iff.mp hmSplit
    exact sep_disjoint_mem_ne (sep_iff.mpr ⟨m1, m2, rfl, hd, hm1, hm2⟩)
      (fun _ hE => by
        unfold LkDecodeEnvData.mem at hE
        by_cases hes : ed.es = 0#64
        · rw [ite_eq_left hes] at hE; unfold lkEnvFullMem lkEnvStructMem at hE
          exact sep_mem_of_left (by fperm hE.2.2 : (cell64 envRaw 0#64 ⋆ _) _)
            fun _ => v2_ai_cell64_mem_base
        · rw [ite_eq_right hes] at hE
          cases ht : ed.tokEs with
          | none => rw [ht] at hE; exact False.elim hE
          | some _ =>
            rw [ht] at hE; unfold lkEnvFullMem lkEnvStructMem at hE
            exact sep_mem_of_left (by fperm hE.2.2 : (cell64 envRaw ed.es ⋆ _) _)
              fun _ => v2_ai_cell64_mem_base)
      (fun _ h => sep_mem_of_left h fun _ => v2_ai_cell64_mem_base) rfl
  have hDoDestroy : ∀ (doRb : BitVec 32) (ed1 : LkDecodeEnvData) (m1 : Mem 64),
      ed1.bag = ed.bag → ed1.es = ed.es →
      sfSafeEnvInv (H, ext) envRaw ed1 → v2EnvRecArityOk (H, ext) ed1 →
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ ed1.mem (H, ext) envRaw ⋆
        stMem ⋆ (td.mem (H, ext) stRaw rt pool envRaw ⋆ Eq mF_actual)) m1 →
      ∀ (J : Cont []),
        (∀ (H' : LkHeapMap) (ed' : LkDecodeEnvData) (m' : Mem 64),
          LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H' →
          ed'.es = ed.es →
          sfSafeEnvInv (H', AllocMap.erase ext st) envRaw ed' →
          sfSafeTcInv (H', AllocMap.erase ext st) stRaw envRaw td →
          v2EnvRecArityOk (H', AllocMap.erase ext st) ed' →
          v2HeapInv H' (bagAdd td.bag (bagAdd ed'.bag R0)) →
          (LkTwoZoneExtInv rt H' LkPersistMap.empty (AllocMap.erase ext st) ⋆
           td.mem (H', AllocMap.erase ext st) stRaw rt pool envRaw ⋆
           ed'.mem (H', AllocMap.erase ext st) envRaw ⋆ Eq mF_actual) m' → J () m') →
        wp Γ Q (fun _ _ _ _ => False)
          (.call (as := [i64, i32]) (bs := []) "lk_v2_ind_destroy" (Arg.var st, Arg.imm doRb.toNat,
            ())
            fun _ => .jump J ()) m1 := by
    intro doRb ed1 m1 hBag1 hEs1 hEnv1 hAr1 hm1 J hJ
    apply wp_call_of_spec; apply hDestroy; dsimp only [vals, Arg.val]
    have hInv1 : v2HeapInv H (bagAdd ed1.bag (bagAdd stBag (bagAdd td.bag R0))) := by
      have hEq : bagAdd td.bag (bagAdd ed.bag (bagAdd stBag R0)) =
          bagAdd ed1.bag (bagAdd stBag (bagAdd td.bag R0)) := by
        funext q; simp only [hBag1, bagAdd]; omega
      exact hEq ▸ hInv
    have hFr1 : LkExtFramed ext (ed1.mem (H, ext) envRaw ⋆ stMem ⋆ (td.mem (H,
      ext) stRaw rt pool envRaw ⋆ Eq mF_actual)) := by
      have hSp1 : v2ExtFramedSplit ext 0#64 stRaw envRaw ed1 td (stMem ⋆ Eq mF_actual) := by
        intro q c hq; rcases hSp q c hq with h | h | h | ⟨hne, hqe⟩ | h | hF
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hEs1 ▸ hne, hEs1 ▸ hqe⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
        · right; right; right; right; right; intro mx hmx; exact hF mx (by
            dsimp only [stMem] at hmx; fperm hmx)
      exact fun q c hq mx hmx => v2ExtFramed_of_split (H := H) (rt := rt) (pool :=
        pool) hSp1 q c hq mx (by fperm hmx)
    refine ⟨rt, pool, envRaw, stRaw, hooks, lparams, nparams, indType, indName, origTy, ctors,
      nctors, levels, indConst, resLvl, elimLvl, recNm, isNz, isImp, isK, hasPrj, hasEta, hasLE,
      isRec, tmpErr, lh, ln, ngPfx, ngIdx, nPInit, nIdx, nIdxInit, mMaj, mC, nMin, nAdd, tmpFv,
      params, indices, minors, added, seenCtors, tmpArgs, tmpIdxs, uIdxs, bU, uVec, vVec, xs,
      rulesArr, stCap, H, ext, bagAdd td.bag R0, ed1,
      td.mem (H, ext) stRaw rt pool envRaw ⋆ Eq mF_actual,
      hstNe, hcap4952, hstFit, hextSt, hpL, hiL, hmL, haL, hsL, htaL, htiL, huiL, hbL, huL, hvL,
      hxL, hrL, hnMin, hnIdx, hnP, hnAdd,
      (fun _ k hk hkl => by
        obtain ⟨nm, hL, hR⟩ := hAddedLive k hk hkl
        exact ⟨nm, hL, heapReach_mono_roots (fun q hq => by
          simp only [rcSupp, bagAdd] at hq ⊢; omega) hR⟩),
      hEnv1, hAr1, hInv1, hFr1, (by rw [hEs1]; exact hFrErase), hm1,
      fun H' ed' m' hleD _ hEs' hEnv' hAr' hInv' hm' => ?_⟩
    have hle0' : LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H' :=
      lkHeapLeOn_reach_trans hle0
        (hleD.anti fun p hp => heapReach_mono_roots (fun q hq => by
          simp only [rcSupp, bagAdd] at hq ⊢; omega) hp)
    have hKeepTd : ∀ q c, (∀ mT, td.mem (H, ext) stRaw rt pool envRaw mT → q ∈ mT) →
        ext q = some c → (AllocMap.erase ext st) q = some c := fun q c hq heq => by
      simp only [AllocMap.erase, hNotStTd q hq, ↓reduceIte]; exact heq
    have hTc' : sfSafeTcInv (H', AllocMap.erase ext st) stRaw envRaw td :=
      sfSafeTcInv_preserve (KeepRaw := fun _ => False) hTc
        (lkDecodePreservesOn_of_heapLeOn
          (hleD.anti fun p hp => heapReach_mono_roots (fun q hq => by
            simp only [rcSupp, bagAdd] at hq ⊢; omega) hp)
          fun _ _ h => False.elim h)
    have hInv'' : v2HeapInv H' (bagAdd td.bag (bagAdd ed'.bag R0)) := by
      have hEq : bagAdd ed'.bag (bagAdd td.bag R0) = bagAdd td.bag (bagAdd ed'.bag R0) := by
        funext q; simp only [bagAdd]; omega
      exact hEq ▸ hInv'
    have hm'' : (LkTwoZoneExtInv rt H' LkPersistMap.empty (AllocMap.erase ext st) ⋆
        td.mem (H', AllocMap.erase ext st) stRaw rt pool envRaw ⋆
        ed'.mem (H', AllocMap.erase ext st) envRaw ⋆ Eq mF_actual) m' := by
      have h1 := sep_mono (fun _ => v2_tc_mem_mono_ext (HA := H) (HB := H') (extA := ext)
        (extB := AllocMap.erase ext st) hKeepTd) (by fperm hm' : (td.mem (H,
          ext) stRaw rt pool envRaw ⋆ _) m')
      fperm h1
    dsimp only [wp]; exact hJ H' ed' m' hle0' (hEs'.trans hEs1) hEnv' hTc' hAr' hInv'' hm''
  conv => arg 4; whnf
  refine wp_join_group (ts := [])
    (fun () mD => ∃ (H' : LkHeapMap) (ed' : LkDecodeEnvData),
      LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H' ∧
      ed'.es = ed.es ∧
      sfSafeEnvInv (H', AllocMap.erase ext st) envRaw ed' ∧
      sfSafeTcInv (H', AllocMap.erase ext st) stRaw envRaw td ∧
      v2EnvRecArityOk (H', AllocMap.erase ext st) ed' ∧
      v2HeapInv H' (bagAdd td.bag (bagAdd ed'.bag R0)) ∧
      (LkTwoZoneExtInv rt H' LkPersistMap.empty (AllocMap.erase ext st) ⋆
       td.mem (H', AllocMap.erase ext st) stRaw rt pool envRaw ⋆
       ed'.mem (H', AllocMap.erase ext st) envRaw ⋆ Eq mF_actual) mD)
    (fun _JD () mD ⟨H', ed', hle0', hEs', hEnv', hTc', hAr', hInv', hmD⟩ => by
      have hKeepFinal : ∀ q c, (q = stRaw ∨ q = envRaw ∨ ∀ mF, F_call oe0 mF → q ∈ mF) →
          q ≠ 0#64 ∧ 16 ≤ c ∧ q.toNat + c < 2 ^ 64 → ext0 q = some c →
          (AllocMap.erase ext st) q = some c := fun q c hq hbd heq0 => by
        rcases hq with rfl | rfl | hq
        · simp only [AllocMap.erase, hStRawNeSt, ↓reduceIte]
          exact hKeep0 q c (Or.inl rfl) hbd heq0
        · simp only [AllocMap.erase, hEnvRawNeSt, ↓reduceIte]
          exact hKeep0 q c (Or.inr (Or.inl rfl)) hbd heq0
        · have hqIn : q ∈ mF_actual := hq mF_actual hmFCall
          simp only [AllocMap.erase, hNotSt q hqIn, ↓reduceIte]
          exact hKeep0 q c (Or.inr (Or.inr hqIn)) hbd heq0
      -- `if ((u64)out_err != 0ULL) { *out_err = rc; } return rc;`
      refine wp_join_group (ts := [])
        (fun () mF =>
          ∃ mF', F_call rc mF' ∧ (∀ q, q ∈ mF_actual → q ∈ mF') ∧
          (LkTwoZoneExtInv rt H' LkPersistMap.empty (AllocMap.erase ext st) ⋆
           td.mem (H', AllocMap.erase ext st) stRaw rt pool envRaw ⋆
           ed'.mem (H', AllocMap.erase ext st) envRaw ⋆ Eq mF') mF)
        (fun _Jo () mF ⟨mF', hmFCall', hDom', hmF⟩ => by
          have hSpFinal : v2ExtFramedSplit (AllocMap.erase ext st) 0#64 stRaw envRaw ed' td (Eq
            mF') := by
            intro q c hq
            rcases hStOnly q c hq with rfl | rfl | hEs | hCb | hFc
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr (Or.inl rfl))
            · exact Or.inr (Or.inr (Or.inr (Or.inl (hEs' ▸ hEs))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hCb))))
            · right; right; right; right; right
              intro mx hmx; subst hmx; exact hDom' q (hFc mF_actual rfl)
          have hFrFinal : LkExtFramed (AllocMap.erase ext st)
              (td.mem (H', AllocMap.erase ext st) stRaw rt pool envRaw ⋆
               ed'.mem (H', AllocMap.erase ext st) envRaw ⋆ Eq mF') :=
            fun q c hq mx hmx => v2ExtFramed_of_split (H := H') (rt := rt) (pool :=
              pool) hSpFinal q c hq mx (by fperm hmx)
          sym => fsteps; ftactic =>
            exact hQ rc H' (AllocMap.erase ext st) ed' td mF hle0' hKeepFinal hEnv' hTc' hAr' hNg
              hInv' ⟨mF', hmFCall', hSpFinal, hFrFinal, hmF⟩)
        (fun Jo hJo => by
          by_cases ho : outErr = 0#64
          · subst ho; sym => fsteps; ftactic =>
              refine ⟨mF_actual, ?_, fun _ h => h, hmD⟩
              dsimp only [F_call] at hmFCall ⊢; rw [ite_eq_left rfl] at hmFCall ⊢; exact hmFCall
          · have hmF_oe : (cell (t := i32) outErr oe0 ⋆
                (sfCtxMem tcCtx stRaw hooks mrdP fuelP errP padP ⋆ F)) mF_actual := by
              rw [ite_eq_right ho] at hmFCall; fperm hmFCall
            obtain ⟨hStOk, hmF_out⟩ := store_cell (t := i32) rc (by decide) hmF_oe
            let mF' := storeMem mF_actual i32 outErr rc
            have hDom' : ∀ q, q ∈ mF_actual → q ∈ mF' := fun q hq => by
              dsimp only [mF', storeMem]
              rw [mem_storeInt_def, mem_storeBytes_def, ExtHashMap.union_eq,
                ExtHashMap.mem_union_iff]
              exact Or.inl hq
            have hM : (Eq mF_actual ⋆
                (LkTwoZoneExtInv rt H' LkPersistMap.empty (AllocMap.erase ext st) ⋆
                 td.mem (H', AllocMap.erase ext st) stRaw rt pool envRaw ⋆
                 ed'.mem (H', AllocMap.erase ext st) envRaw)) mD := by fperm hmD
            have hStOkD : storeOk mD i32 outErr := storeOk_frame hM hStOk
            have hStoreD := storeMem_frame hM hStOk rc
            rw [wp_let]; refine ⟨fun _ => ?_, fun h => absurd h (by
              simp [Arg.val, liftCmp, CmpOp.evalBits, ho])⟩
            rw [wp_store]; refine ⟨hStOkD, ?_⟩
            dsimp only [wp, vals, Arg.val]
            refine hJo () (storeMem mD i32 outErr rc) ⟨mF', ?_, hDom', ?_⟩
            · dsimp only [F_call]; rw [ite_eq_right ho]; fperm hmF_out
            · fperm hStoreD))
    (fun JD hJD => by
      by_cases hrc0 : rc = 0#32
      · subst hrc0
        obtain ⟨_, hm_ld⟩ : ∃ R, (cell64 (st + 8#64) pool ⋆ cell64 (st + 256#64) nAdd ⋆ R) m := by
          unfold v2IndStHdrMem v2IndStCtxMem at hm; exact ⟨_, by fperm hm⟩
        sym => fsteps; ftactic =>
          clear hm_ld
          apply wp_call_of_spec; apply hClean; dsimp only [vals, Arg.val]
          let F_cln := td.mem (H, ext) stRaw rt pool envRaw ⋆
            v2IndStHdrMem st rt pool envRaw stRaw hooks lparams nparams indType indName origTy ctors
              nctors levels indConst resLvl elimLvl recNm isNz isImp isK hasPrj hasEta hasLE isRec
                tmpErr ⋆
            v2IndStCtxMem st lh ln pool ngPfx ngIdx nPInit nIdx nIdxInit mMaj mC nMin nAdd tmpFv ⋆
            array64 (st + 272#64) params ⋆ array64 (st + 400#64) indices ⋆
            array64 (st + 528#64) minors ⋆ array64 (st + 1584#64) seenCtors ⋆
            array64 (st + 2096#64) tmpArgs ⋆ array64 (st + 2352#64) tmpIdxs ⋆
            array64 (st + 2480#64) uIdxs ⋆ array64 (st + 2608#64) bU ⋆
            array64 (st + 3120#64) uVec ⋆ array64 (st + 3632#64) vVec ⋆
            array64 (st + 4144#64) xs ⋆ array64 (st + 4400#64) rulesArr ⋆
            sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
            region (st + 4952#64) (stCap - 4952) ⋆ Eq mF_actual
          have hInvC : v2HeapInv H (bagAdd ed.bag (bagAdd td.bag (bagAdd stBag R0))) := by
            have hEq : bagAdd td.bag (bagAdd ed.bag (bagAdd stBag R0)) =
                bagAdd ed.bag (bagAdd td.bag (bagAdd stBag R0)) := by
              funext q; simp only [bagAdd]; omega
            exact hEq ▸ hInv
          refine ⟨H, ext, bagAdd td.bag (bagAdd stBag R0), ed, added, F_cln,
            hEnv, hAr, hInvC, by omega, by
              rw [haL]; decide, (fun k hk hkl => by
              obtain ⟨nm, hL, hR⟩ := hAddedLive k hk hkl
              exact ⟨nm, hL, heapReach_mono_roots (fun q hq => by
                simp only [rcSupp, stBag, bagAdd] at hq ⊢; omega) hR⟩),
            (fun q c hq mx hmx => hFr q c hq mx (by
              dsimp only [stMem, F_cln] at hmx ⊢; unfold v2IndStArrsMem; fperm hmx)),
            (by dsimp only [F_cln]; unfold v2IndStArrsMem at hm; fperm hm),
            fun _ ed1 m1 hBag1 hEs1 hEnv1 hAr1 hm1 => ?_⟩
          exact hDoDestroy 0#32 ed1 m1 hBag1 hEs1 hEnv1 hAr1
            (by dsimp only [stMem, F_cln] at hm1 ⊢; unfold v2IndStArrsMem; fperm hm1)
            JD fun H' ed' m' hle0' hEs' hEnv' hTc' hAr' hInv' hm' =>
              hJD () m' ⟨H', ed', hle0', hEs', hEnv', hTc', hAr', hInv', hm'⟩
      · sym => fsteps; ftactic =>
          exact hDoDestroy 1#32 ed m rfl rfl hEnv hAr
            (by dsimp only [stMem]; fperm hm)
            JD fun H' ed' m' hle0' hEs' hEnv' hTc' hAr' hInv' hm' =>
              hJD () m' ⟨H', ed', hle0', hEs', hEnv', hTc', hAr', hInv', hm'⟩)

#assert_std3 lkSfV2AdAddInductiveSpec
#assert_std3 lkV2IndDeclareIndCtorsSpecSrc
#assert_std3 v2AiSkipTo
#assert_std3 v2AiPhases13Expr
#assert_std3 v2AiPhases46Expr
#assert_std3 v2AiFinishExpr
#assert_std3 v2_ai_outMem_dom_eq
#assert_std3 v2_ai_split_after_destroy
#assert_std3 v2_ai_finish_wp
#assert_std3 v2_ai_ext_large_disj
#assert_std3 v2_ai_hStOnly_of_split

end
end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeAddIndBase
