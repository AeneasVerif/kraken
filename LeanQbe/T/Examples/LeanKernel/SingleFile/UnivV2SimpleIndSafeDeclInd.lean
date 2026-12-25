/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeChecksBase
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

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeDeclInd

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.Name Core.Level Core.ProofsTwoZone
open Env.Decl Env.Spec Env.ProofsEnv
open Kernel SimpleInductV2 Wp FullWpL1Env FullWpL1Env2 FullWpL2Plain FullWpL3Plain
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeBridgeWpBase
open UnivArenaTotalSafetyWpBase UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeDec
open UnivV2SimpleIndSafeState UnivV2SimpleIndSafeSpecs UnivV2SimpleIndSafeBase
open UnivV2SimpleIndSafeTcAdapters UnivV2SimpleIndSafeStOps UnivV2SimpleIndSafePos
open UnivV2SimpleIndSafeChecksBase
open UnivTcCicEnvWpZoneEx (lkTwoZoneExt_to_liveHeapInv lkDecExtCoreSpec)
open UnivTcWhnfDeepWpBase (LkLiveObjAtH rcAdd1 rcSupp)
open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2SimpleIndSafeDeclInd leaked arch imports: {arch.toList}"

public section

/-- Exact local footprint of `lk_v2_ind_declare_ind_ctors(st)` (`0` TC / `0` lctx touches!). -/
@[expose] def v2DiSliceMem (st rt pool envRaw lparams nparams indName origTy ctors nctors : BitVec
  64)
    (isImp isK hasPrj hasEta hasLE isRec : BitVec 32) (nindices nAdd : BitVec 64)
    (added seenCtors : List (BitVec 64)) (F : Mem 64 → Prop) : Mem 64 → Prop :=
  cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) envRaw ⋆
  cell64 (st + 40#64) lparams ⋆ cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
  cell64 (st + 72#64) origTy ⋆ cell64 (st + 80#64) ctors ⋆ cell64 (st + 88#64) nctors ⋆
  cell (t := i32) (st + 140#64) isImp ⋆ cell (t := i32) (st + 144#64) isK ⋆
  cell (t := i32) (st + 148#64) hasPrj ⋆ cell (t := i32) (st + 152#64) hasEta ⋆
  cell (t := i32) (st + 156#64) hasLE ⋆ cell (t := i32) (st + 160#64) isRec ⋆
  cell64 (st + 216#64) nindices ⋆ cell64 (st + 256#64) nAdd ⋆
  array64 (st + 1040#64) added ⋆ array64 (st + 1584#64) seenCtors ⋆ F

theorem v2_di_liveNat_lkBox {H : LkHeapMap} (n : BitVec 64) (hlt : n.toNat < 2 ^ 63) :
    LiveNatIn H (lkBox n) n.toNat :=
  Or.inl (Or.inl ⟨by unfold lkMaxSmallNat; omega, by simp [BitVec.ofNat_toNat]⟩)

theorem v2_di_isTaggedScalar_lkBox (n : BitVec 64) : isTaggedScalar (lkBox n) = true := by
  unfold isTaggedScalar lkBox
  have h1 : (((n <<< 1) ||| 1#64) &&& 1#64) = 1#64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
    cases i with
    | zero => simp
    | succ k => simp
  rw [h1]; decide

private theorem v2_di_sub_leOn {H H' : LkHeapMap} {P : BitVec 64 → Prop}
    (h : H ⊆_heap H') : LkHeapLeOn P H H' := h.anti fun _ _ => trivial

private theorem v2_di_rsrc_le {H0 H' : LkHeapMap} {R Rsrc : Bag}
    (hRsrc : ∀ q, Rsrc q ≤ R q) (hle : LkHeapLeOn (HeapReach H0 (rcSupp R)) H0 H') :
    LkHeapLeOn (HeapReach H0 (rcSupp Rsrc)) H0 H' :=
  hle.anti fun _ hp => heapReach_mono_roots (fun q hq => by
    simp only [rcSupp] at hq ⊢; have := hRsrc q; omega) hp

private theorem v2_di_reach_rsrc {H : LkHeapMap} {R Rsrc : Bag} {p : BitVec 64}
    (hRsrc : ∀ q, Rsrc q ≤ R q) (hp : HeapReach H (rcSupp Rsrc) p) :
    HeapReach H (rcSupp R) p :=
  heapReach_mono_roots (fun q hq => by simp only [rcSupp] at hq ⊢; have := hRsrc q; omega) hp

/-- Strengthened `lkV2IndDeclareIndCtorsSpec` tracking `added'[k]` reachability in `Rsrc ⊆ R`. -/
@[expose] def lkV2IndDeclareIndCtorsSpecRsrc : Spec [i64] [i32] :=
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
        (∀ q c, (q = envRaw ∨
      ∀ mF, v2DiSliceMem st rt pool envRaw lparams nparams indName origTy ctors nctors
          isImp isK hasPrj hasEta hasLE isRec nindices nAdd0 added0 seenCtors F mF → q ∈ mF) →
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

theorem v2_di_add_box_scalar {H : LkHeapMap} {R : Bag} (n : BitVec 64) (h : v2HeapInv H R) :
    v2HeapInv H (rcAdd1 R (lkBox n)) :=
  v2HeapInv_add_scalar h (Or.inr (v2_di_isTaggedScalar_lkBox n))

/-- Exact WP spec of `lk_v2_ind_declare_ind_ctors(st)` (`27/32`, `0` leaks, `0` TC calls). -/
@[expose] def lkV2IndDeclareIndCtorsSpec : Spec [i64] [i32] :=
  fun (st, ()) m Q _ =>
    ∃ (rt pool envRaw lparams nparams indName origTy ctors nctors : BitVec 64)
      (isImp isK hasPrj hasEta hasLE isRec : BitVec 32) (nindices nAdd0 : BitVec 64)
      (added0 seenCtors : List (BitVec 64)) (H0 : LkHeapMap) (ext0 : AllocMap) (R : Bag)
      (envData0 : LkDecodeEnvData) (lps : List LkName) (indNm : LkName) (origTyE : LkExpr)
      (ctorList : List LkConstructor) (F : Mem 64 → Prop),
      rt ≠ 0#64 ∧ added0.length = 68 ∧ seenCtors.length = 64 ∧
      nparams.toNat ≤ 16 ∧ nindices.toNat ≤ 16 ∧ nctors.toNat = ctorList.length ∧
      nctors.toNat ≤ 64 ∧ nAdd0.toNat + 1 + nctors.toNat ≤ 68 ∧
      (∀ c ∈ ctorList, nparams.toNat ≤ v2ForallArity c.type ∧
        v2ForallArity c.type ≤ nparams.toNat + 64) ∧
      (∀ k (_hk : k < nAdd0.toNat) (hkl : k < added0.length),
        ∃ nm, LiveNameIn H0 (added0[k]'hkl) nm ∧ HeapReach H0 (rcSupp R) (added0[k]'hkl)) ∧
      (∀ k (_hk : k < nctors.toNat) (hkl : k < seenCtors.length),
        ∃ nm, LiveNameIn H0 (seenCtors[k]'hkl) nm ∧ HeapReach H0 (rcSupp R) (seenCtors[k]'hkl)) ∧
      LiveLpsIn H0 lparams lps ∧ HeapReach H0 (rcSupp R) lparams ∧
      LiveNameIn H0 indName indNm ∧ HeapReach H0 (rcSupp R) indName ∧
      LiveExprIn H0 origTy origTyE ∧ HeapReach H0 (rcSupp R) origTy ∧
      LkListRealizes H0 LkPersistMap.empty (LkConstructor.Realizes H0 LkPersistMap.empty)
        ctorList ctors ∧ HeapReach H0 (rcSupp R) ctors ∧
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
        (∀ q c, (q = envRaw ∨
      ∀ mF, v2DiSliceMem st rt pool envRaw lparams nparams indName origTy ctors nctors
          isImp isK hasPrj hasEta hasLE isRec nindices nAdd0 added0 seenCtors F mF → q ∈ mF) →
          ext0 q = some c → ext' q = some c) →
        (∀ q c, ext' q = some c → (envData'.es ≠ 0#64 ∧ q = envData'.es) ∨
          ((envData0.es ≠ 0#64 → q ≠ envData0.es) ∧ ext0 q = some c)) →
        (∀ k (_hk : k < nAdd'.toNat) (hkl : k < added'.length),
          ∃ nm, LiveNameIn H' (added'[k]'hkl) nm ∧ HeapReach H' (rcSupp R) (added'[k]'hkl)) →
        sfSafeEnvInv (H', ext') envRaw envData' → v2EnvRecArityOk (H', ext') envData' →
        v2HeapInv H' (bagAdd envData'.bag R) →
        LkExtFramed ext' (envData'.mem (H', ext') envRaw ⋆
          v2DiSliceMem st rt pool envRaw lparams nparams indName origTy ctors nctors
            isImp isK hasPrj hasEta hasLE isRec nindices nAdd' added' seenCtors F) →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext' ⋆ envData'.mem (H', ext') envRaw ⋆
          v2DiSliceMem st rt pool envRaw lparams nparams indName origTy ctors nctors
            isImp isK hasPrj hasEta hasLE isRec nindices nAdd' added' seenCtors F) m' →
        Q (rc, ()) m'

/-- Helper updating `sfSafeEnvInv`, `v2EnvRecArityOk`, and `envData.mem` across any heap step
`LkHeapLeOn (HeapReach H (rcSupp (bagAdd envData.bag R))) H H'` with unchanged `ext`, `envData`. -/
private theorem v2_di_env_mono {st rt pool envRaw lparams nparams indName origTy ctors nctors :
  BitVec 64}
    {isImp isK hasPrj hasEta hasLE isRec : BitVec 32} {nindices nAdd : BitVec 64}
    {added seenCtors : List (BitVec 64)} {H H' : LkHeapMap} {ext : AllocMap}
    {R R' : Bag} {envData : LkDecodeEnvData} {F : Mem 64 → Prop} {m' : Mem 64}
    (hEnv : sfSafeEnvInv (H, ext) envRaw envData) (hAr : v2EnvRecArityOk (H, ext) envData)
    (hle : LkHeapLeOn (HeapReach H (rcSupp (bagAdd envData.bag R))) H H')
    (hInv' : v2HeapInv H' (bagAdd envData.bag R'))
    (hm' : (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ envData.mem (H, ext) envRaw ⋆
      v2DiSliceMem st rt pool envRaw lparams nparams indName origTy ctors nctors
        isImp isK hasPrj hasEta hasLE isRec nindices nAdd added seenCtors F) m') :
    sfSafeEnvInv (H', ext) envRaw envData ∧ v2EnvRecArityOk (H', ext) envData ∧
    (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ envData.mem (H', ext) envRaw ⋆
      v2DiSliceMem st rt pool envRaw lparams nparams indName origTy ctors nctors
        isImp isK hasPrj hasEta hasLE isRec nindices nAdd added seenCtors F) m' := by
  have hleE : LkHeapLeOn (HeapReach H (rcSupp envData.bag)) H H' :=
    hle.anti fun p hp => heapReach_mono_roots (fun q hq => by
      simp only [rcSupp, bagAdd] at hq ⊢; omega) hp
  refine ⟨sfSafeEnvInv_preserve (KeepRaw := fun _ => True) hEnv
      (lkDecodePreservesOn_of_heapLeOn hleE fun _ _ _ h => h) hInv'.1.1,
    v2_pos_envRecArityOk_mono (R := bagEmpty) hEnv hAr hInv'.1.1
      (hleE.anti fun p hp => heapReach_mono_roots (fun q hq => by
        simp only [rcSupp, bagAdd, bagEmpty] at hq ⊢; omega) hp),
    ?_⟩
  have h1 := sep_mono (fun _ => v2_pos_env_mem_mono (HA := H) (HB := H')) (by fperm hm')
  fperm h1

private theorem v2_di_slice_mem_equiv {st rt pool envRaw lparams nparams indName origTy ctors
  nctors : BitVec 64}
    {isImp isK hasPrj hasEta hasLE isRec : BitVec 32} {nindices n1 n2 : BitVec 64}
    {a1 a2 seenCtors : List (BitVec 64)} {F : Mem 64 → Prop} {q : BitVec 64}
    (ha : a1.length = a2.length)
    (h1 : ∀ mF, v2DiSliceMem st rt pool envRaw lparams nparams indName origTy ctors nctors
      isImp isK hasPrj hasEta hasLE isRec nindices n1 a1 seenCtors F mF → q ∈ mF) :
    ∀ mF, v2DiSliceMem st rt pool envRaw lparams nparams indName origTy ctors nctors
      isImp isK hasPrj hasEta hasLE isRec nindices n2 a2 seenCtors F mF → q ∈ mF := by
  intro mF hmF
  have hE : LkExtFramed (AllocMap.insert AllocMap.empty q 1)
      (v2DiSliceMem st rt pool envRaw lparams nparams indName origTy ctors nctors
        isImp isK hasPrj hasEta hasLE isRec nindices n1 a1 seenCtors F) := by
    intro q' c hq' mx hmx; simp only [AllocMap.insert, AllocMap.empty] at hq'
    split at hq'
    · subst_vars; exact h1 mx hmx
    · cases hq'
  let Frest := cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) envRaw ⋆
    cell64 (st + 40#64) lparams ⋆ cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
    cell64 (st + 72#64) origTy ⋆ cell64 (st + 80#64) ctors ⋆ cell64 (st + 88#64) nctors ⋆
    cell (t := i32) (st + 140#64) isImp ⋆ cell (t := i32) (st + 144#64) isK ⋆
    cell (t := i32) (st + 148#64) hasPrj ⋆ cell (t := i32) (st + 152#64) hasEta ⋆
    cell (t := i32) (st + 156#64) hasLE ⋆ cell (t := i32) (st + 160#64) isRec ⋆
    cell64 (st + 216#64) nindices ⋆ array64 (st + 1584#64) seenCtors ⋆ F
  have u1 : LkExtFramed (AllocMap.insert AllocMap.empty q 1)
      (cell64 (st + 256#64) n2 ⋆ (array64 (st + 1040#64) a1 ⋆ Frest)) :=
    v2_extFramed_cell64_upd (v2 := n2)
      (fun q' c hq' mx hmx => hE q' c hq' mx (by
        unfold v2DiSliceMem; dsimp only [Frest] at hmx; fperm hmx))
  have u2 : LkExtFramed (AllocMap.insert AllocMap.empty q 1)
      (array64 (st + 1040#64) a2 ⋆ (cell64 (st + 256#64) n2 ⋆ Frest)) :=
    v2_extFramed_array64_len (ys := a2) ha
      (fun q' c hq' mx hmx => u1 q' c hq' mx (by fperm hmx))
  exact u2 q 1 (by simp [AllocMap.insert]) mF (by
    unfold v2DiSliceMem at hmF; dsimp only [Frest]; fperm hmF)

/-- `lk_v2_ind_declare_ind_ctors` (`27/32`): 100% total memory safety (`0` leaks, `0` TC calls)! -/

private def v2DiField (v : BitVec 64) (e : Expr Val Cont [i32]) : Expr Val Cont [i32] :=
  e |> v2KLet (ts := [i64]) (0#64, ()) |> v2KLoad (t := i64) v

private def v2DiJnzEF (e : Expr Val Cont [i32]) : Expr Val Cont [i32] :=
  e |> v2KLet (ts := [.bool]) (false, ()) |> v2KJnzE

private def v2DefaultTup : (ts : List Ty) → Tup Val ts
  | [] => ()
  | _ :: ts => (default, v2DefaultTup ts)

private def v2DiSkipToCall (fn : Sym) : Nat → Expr Val Cont [i32] → Expr Val Cont [i32]
  | 0, e => e
  | n + 1, e =>
    match e with
    | .call (bs := bs) f _ k => if f == fn then e else v2DiSkipToCall fn n (k (v2DefaultTup bs))
    | .let_ (ts := ts) _ k => v2DiSkipToCall fn n (k (v2DefaultTup ts))
    | .load (t := t) _ k => v2DiSkipToCall fn n (k (default : Val t))
    | .store _ _ k => v2DiSkipToCall fn n k
    | .jnz _ _ fls => v2DiSkipToCall fn n fls
    | _ => e

private def v2DiStage3Expr (st rt all cnF : BitVec 64) (Lcn : Cont [i64, i64]) :
    Expr Val Cont [i32] :=
  lk_v2_ind_declare_ind_ctors_body Val Cont (st, ())
    |> v2KLoad (t := i64) rt
    |> v2DiField 0#64 |> v2KCall (bs := []) ()
    |> v2DiField 0#64 |> v2KCall (bs := [i64]) (1#64, ()) |> v2KCall (bs := [i64]) (all, ())
    |> v2DiJnzEF
    |> v2KCall (bs := [i64]) (1#64, ())
    |> v2DiField 0#64
    |> v2KGrpB0 (ts := [i64, i64]) Lcn (cnF, 0#64, ())
    |> v2DiJnzEF

private def v2DiStage4Expr (st rt ctors : BitVec 64) (Lcn : Cont [i64, i64]) :
    Expr Val Cont [i32] :=
  v2DiSkipToCall "lk_dec" 200 (v2DiStage3Expr st rt 0#64 0#64 Lcn)
    |> v2KCall (bs := [i32]) (0#32, ()) |> v2DiJnzEF |> v2DiField ctors



private def v2DiCtorBodyExpr (st rt ctors cidx cs cnmP ctyP arF : BitVec 64)
    (Lcn : Cont [i64, i64]) (Lc : Cont [i32, i64, i64])
    (Lar : Cont [i64, i64]) (Jar : Cont []) : Expr Val Cont [i32] :=
  v2DiStage4Expr st rt ctors Lcn
    |> v2KGrpB0 (ts := [i32, i64, i64]) Lc (0#32, cidx, cs, ())
    |> v2KCall (bs := [i32]) (0#32, ()) |> v2KLet (ts := [.bool]) (true, ()) |> v2KJnzT
    |> v2KCall (bs := [i64]) (0#64, ())
    |> v2KCall (bs := [i64]) (cnmP, ())
    |> v2KCall (bs := [i64]) (ctyP, ())
    |> v2KGrpB0 (ts := [i64, i64]) Lar (arF, 0#64, ())
    |> v2KGrpB0 (ts := []) Jar ()


private abbrev v2DiPostQ (Q : Post [i32])
    (st rt pool envRaw lparams nparams indName origTy ctors nctors : BitVec 64)
    (isImp isK hasPrj hasEta hasLE isRec : BitVec 32)
    (nindices nAdd0 : BitVec 64) (added0 seenCtors : List (BitVec 64))
    (H0 : LkHeapMap) (ext0 : AllocMap) (envData0 : LkDecodeEnvData) (R Rsrc : Bag)
    (ctorList : List LkConstructor) (F : Mem 64 → Prop) : Prop :=
  ∀ (rc : BitVec 32) (nAdd' : BitVec 64) (added' : List (BitVec 64)) (H' : LkHeapMap)
    (ext' : AllocMap) (envData' : LkDecodeEnvData) (m' : Mem 64),
    added'.length = 68 → nAdd'.toNat ≤ nAdd0.toNat + 1 + ctorList.length →
    LkHeapLeOn (HeapReach H0 (rcSupp R)) H0 H' →
    (∀ q c, (q = envRaw ∨
      ∀ mF, v2DiSliceMem st rt pool envRaw lparams nparams indName origTy ctors nctors
      isImp isK hasPrj hasEta hasLE isRec nindices nAdd0 added0 seenCtors F mF → q ∈ mF) →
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

private abbrev v2DiCtorInv
    (st rt pool envRaw lparams nparams indName origTy ctors nctors : BitVec 64)
    (isImp isK hasPrj hasEta hasLE isRec : BitVec 32)
    (nindices nAdd0 : BitVec 64) (added0 seenCtors : List (BitVec 64))
    (H0 : LkHeapMap) (ext0 : AllocMap) (envData0 : LkDecodeEnvData) (R Rsrc : Bag)
    (ctorList : List LkConstructor) (F : Mem 64 → Prop)
    (s : BitVec 64 × BitVec 64 × List LkConstructor × BitVec 64 × List (BitVec 64) ×
      LkHeapMap × AllocMap × LkDecodeEnvData) (m : Mem 64) : Prop :=
  s.1.toNat + s.2.2.1.length = ctorList.length ∧
  s.2.2.2.2.1.length = 68 ∧ s.2.2.2.1.toNat = nAdd0.toNat + 1 + s.1.toNat ∧
  (∀ c ∈ s.2.2.1, nparams.toNat ≤ v2ForallArity c.type ∧
    v2ForallArity c.type ≤ nparams.toNat + 64) ∧
  LkListRealizes s.2.2.2.2.2.1 LkPersistMap.empty
    (LkConstructor.Realizes s.2.2.2.2.2.1 LkPersistMap.empty) s.2.2.1 s.2.1 ∧
  HeapReach s.2.2.2.2.2.1 (rcSupp Rsrc) s.2.1 ∧
  LkHeapLeOn (HeapReach H0 (rcSupp R)) H0 s.2.2.2.2.2.1 ∧
  (∀ q c, (q = envRaw ∨
      ∀ mF, v2DiSliceMem st rt pool envRaw lparams nparams indName origTy ctors nctors
    isImp isK hasPrj hasEta hasLE isRec nindices nAdd0 added0 seenCtors F mF → q ∈ mF) →
    ext0 q = some c → s.2.2.2.2.2.2.1 q = some c) ∧
  (∀ q c, s.2.2.2.2.2.2.1 q = some c → (s.2.2.2.2.2.2.2.es ≠ 0#64 ∧ q = s.2.2.2.2.2.2.2.es) ∨
    ((envData0.es ≠ 0#64 → q ≠ envData0.es) ∧ ext0 q = some c)) ∧
  (∀ k (_hk : k < s.2.2.2.1.toNat) (hkl : k < s.2.2.2.2.1.length),
    ∃ nm, LiveNameIn s.2.2.2.2.2.1 (s.2.2.2.2.1[k]'hkl) nm ∧
      HeapReach s.2.2.2.2.2.1 (rcSupp Rsrc) (s.2.2.2.2.1[k]'hkl)) ∧
  sfSafeEnvInv (s.2.2.2.2.2.1, s.2.2.2.2.2.2.1) envRaw s.2.2.2.2.2.2.2 ∧
  v2EnvRecArityOk (s.2.2.2.2.2.1, s.2.2.2.2.2.2.1) s.2.2.2.2.2.2.2 ∧
  v2HeapInv s.2.2.2.2.2.1 (bagAdd s.2.2.2.2.2.2.2.bag R) ∧
  LkExtFramed s.2.2.2.2.2.2.1 (s.2.2.2.2.2.2.2.mem (s.2.2.2.2.2.1, s.2.2.2.2.2.2.1) envRaw ⋆
    v2DiSliceMem st rt pool envRaw lparams nparams indName origTy ctors nctors
      isImp isK hasPrj hasEta hasLE isRec nindices s.2.2.2.1 s.2.2.2.2.1 seenCtors F) ∧
  (LkTwoZoneExtInv rt s.2.2.2.2.2.1 LkPersistMap.empty s.2.2.2.2.2.2.1 ⋆
    s.2.2.2.2.2.2.2.mem (s.2.2.2.2.2.1, s.2.2.2.2.2.2.1) envRaw ⋆
    v2DiSliceMem st rt pool envRaw lparams nparams indName origTy ctors nctors
      isImp isK hasPrj hasEta hasLE isRec nindices s.2.2.2.1 s.2.2.2.2.1 seenCtors F) m

private theorem v2_di_oom_q {Q : Post [i32]}
    {st rt pool envRaw lparams nparams indName origTy ctors nctors : BitVec 64}
    {isImp isK hasPrj hasEta hasLE isRec : BitVec 32}
    {nindices nAdd0 nAddI : BitVec 64} {added0 addedI seenCtors : List (BitVec 64)}
    {H0 HI H' : LkHeapMap} {ext0 extI : AllocMap} {envData0 edI : LkDecodeEnvData}
    {R Rsrc : Bag} {ctorList : List LkConstructor} {F : Mem 64 → Prop} {m' : Mem 64}
    (hRsrc : ∀ q, Rsrc q ≤ R q) (haLI : addedI.length = 68)
    (hnAddLe : nAddI.toNat ≤ nAdd0.toNat + 1 + ctorList.length)
    (hle0I_R : LkHeapLeOn (HeapReach H0 (rcSupp R)) H0 HI)
    (hleI : LkHeapLeOn (HeapReach HI (rcSupp (bagAdd edI.bag R))) HI H')
    (hExtKeepI : ∀ q c, (q = envRaw ∨
      ∀ mF, v2DiSliceMem st rt pool envRaw lparams nparams indName origTy ctors
      nctors isImp isK hasPrj hasEta hasLE isRec nindices nAdd0 added0 seenCtors F mF → q ∈ mF) →
      ext0 q = some c → extI q = some c)
    (hExtNewI : ∀ q c, extI q = some c → (edI.es ≠ 0#64 ∧ q = edI.es) ∨
      ((envData0.es ≠ 0#64 → q ≠ envData0.es) ∧ ext0 q = some c))
    (hAddLiveI : ∀ k (_hk : k < nAddI.toNat) (hkl : k < addedI.length),
      ∃ nm, LiveNameIn HI (addedI[k]'hkl) nm ∧ HeapReach HI (rcSupp Rsrc) (addedI[k]'hkl))
    (hEnvI : sfSafeEnvInv (HI, extI) envRaw edI) (hArI : v2EnvRecArityOk (HI, extI) edI)
    (hInv' : v2HeapInv H' (bagAdd edI.bag R))
    (hFrI : LkExtFramed extI (edI.mem (HI, extI) envRaw ⋆
      v2DiSliceMem st rt pool envRaw lparams nparams indName origTy ctors nctors
        isImp isK hasPrj hasEta hasLE isRec nindices nAddI addedI seenCtors F))
    (hm' : (LkTwoZoneExtInv rt H' LkPersistMap.empty extI ⋆ edI.mem (HI, extI) envRaw ⋆
      v2DiSliceMem st rt pool envRaw lparams nparams indName origTy ctors nctors
        isImp isK hasPrj hasEta hasLE isRec nindices nAddI addedI seenCtors F) m')
    (hQ : v2DiPostQ Q st rt pool envRaw lparams nparams indName origTy ctors nctors
      isImp isK hasPrj hasEta hasLE isRec nindices nAdd0 added0 seenCtors
      H0 ext0 envData0 R Rsrc ctorList F) :
    Q (15#32, ()) m' := by
  have hleI_R : LkHeapLeOn (HeapReach HI (rcSupp R)) HI H' :=
    hleI.anti fun _ hp => heapReach_mono_roots
      (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp
  have hle0_R := lkHeapLeOn_reach_trans hle0I_R hleI_R
  have hleI_s := v2_di_rsrc_le hRsrc hleI_R
  obtain ⟨hEnv', hAr', hm''⟩ := v2_di_env_mono hEnvI hArI hleI hInv' hm'
  exact hQ 15#32 nAddI addedI H' extI edI m' haLI hnAddLe hle0_R hExtKeepI hExtNewI
    (fun k hk hkl => by
      obtain ⟨nm, hnmI, hnmRI⟩ := hAddLiveI k hk hkl
      exact ⟨nm, liveNameIn_mono_on hleI_s v2Step hnmRI hnmI, v2RMono hleI_s hnmRI⟩)
    hEnv' hAr' hInv'
    (fun q c hq mx hmx => hFrI q c hq mx (by
      have h1 := sep_mono (fun _ => v2_pos_env_mem_mono (HA := H') (HB := HI)) hmx; fperm h1))
    hm''

private theorem v2_di_ctor_body_wp {Γ : Env} {Q : Post [i32]}
    {st rt pool envRaw lparams nparams indName origTy ctors nctors : BitVec 64}
    {isImp isK hasPrj hasEta hasLE isRec : BitVec 32}
    {nindices nAdd0 cidx cs nAddI c0P cnmP ctyP tlP arF : BitVec 64}
    {added0 addedI seenCtors : List (BitVec 64)}
    {H0 HI : LkHeapMap} {ext0 extI : AllocMap}
    {envData0 edI : LkDecodeEnvData} {R Rsrc : Bag}
    {lps : List LkName} {indNm : LkName} {ctorList restC : List LkConstructor}
    {c0 : LkConstructor} {F : Mem 64 → Prop}
    {Lcn : Cont [i64, i64]} {Lc : Cont [i32, i64, i64]}
    {Lar : Cont [i64, i64]} {Jar : Cont []} {mI : Mem 64}
    (hInc : Γ.Has "lk_inc" lkIncSpec) (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec)
    (hCval : Γ.Has "lk_cval_mk" v2CvalMkSpec) (hBox : Γ.Has "lk_box" lkBoxSpec)
    (hAddC : Γ.Has "lk_v2_ind_add_const" lkV2IndAddConstSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hCtorMk : Γ.Has "lk_ctor_val_mk" v2CtorValMkSpec)
    (hCtorU : Γ.Has "lk_ctor_val_set_unsafe" v2CtorValSetUnsafeSpec)
    (hCiCtor : Γ.Has "lk_cinfo_mk_ctor"
      (v2CinfoMkSpec (fun H cv p => LkConstructorVal.Realizes H LkPersistMap.empty cv p)
        LkConstInfo.ctorInfo))
    (hRsrc : ∀ q, Rsrc q ≤ R q)
    (hrtNe : rt ≠ 0#64) (hnpLe : nparams.toNat ≤ 16) (hncLe : ctorList.length ≤ 64)
    (hnAddLe : nAdd0.toNat + 1 + ctorList.length ≤ 68)
    (hcidSum : cidx.toNat + (c0 :: restC).length = ctorList.length)
    (haL0 : added0.length = 68) (haLI : addedI.length = 68)
    (hnAddI : nAddI.toNat = nAdd0.toNat + 1 + cidx.toNat)
    (hArRem : ∀ c ∈ c0 :: restC, nparams.toNat ≤ v2ForallArity c.type ∧
      v2ForallArity c.type ≤ nparams.toNat + 64)
    (hArC0 : nparams.toNat ≤ v2ForallArity c0.type ∧ v2ForallArity c0.type ≤ nparams.toNat + 64)
    (harEq : arF.toNat = v2ForallArity c0.type)
    (hindNm0 : LiveNameIn H0 indName indNm) (hindNmR0 : HeapReach H0 (rcSupp Rsrc) indName)
    (hlps0 : LiveLpsIn H0 lparams lps) (hlpsR0 : HeapReach H0 (rcSupp R) lparams)
    (hcnmL : LiveNameIn HI cnmP c0.name) (hctyL : LiveExprIn HI ctyP c0.type)
    (hcnmR : HeapReach HI (rcSupp Rsrc) cnmP) (hctyR : HeapReach HI (rcSupp R) ctyP)
    (hcsR : HeapReach HI (rcSupp Rsrc) cs) (hedTl : TwoZoneEdge HI LkPersistMap.empty cs tlP)
    (htlL : LkListRealizes HI LkPersistMap.empty (LkConstructor.Realizes HI LkPersistMap.empty)
      restC tlP)
    (hcCons : LkTwoZoneCtor HI LkPersistMap.empty cs 1 [c0P, tlP] [])
    (hle0I_R : LkHeapLeOn (HeapReach H0 (rcSupp R)) H0 HI)
    (hExtKeepI : ∀ q c, (q = envRaw ∨
      ∀ mF, v2DiSliceMem st rt pool envRaw lparams nparams indName origTy ctors
      nctors isImp isK hasPrj hasEta hasLE isRec nindices nAdd0 added0 seenCtors F mF → q ∈ mF) →
      ext0 q = some c → extI q = some c)
    (hExtNewI : ∀ q c, extI q = some c →
      (edI.es ≠ 0#64 ∧ q = edI.es) ∨ ((envData0.es ≠ 0#64 → q ≠ envData0.es) ∧ ext0 q = some c))
    (hAddLiveI : ∀ k (_hk : k < nAddI.toNat) (hkl : k < addedI.length),
      ∃ nm, LiveNameIn HI (addedI[k]'hkl) nm ∧ HeapReach HI (rcSupp Rsrc) (addedI[k]'hkl))
    (hEnvI : sfSafeEnvInv (HI, extI) envRaw edI) (hArI : v2EnvRecArityOk (HI, extI) edI)
    (hInvI : v2HeapInv HI (bagAdd edI.bag R))
    (hSp0 : v2EnvExtSplit ext0 envRaw envData0
      (v2DiSliceMem st rt pool envRaw lparams nparams indName origTy ctors nctors
        isImp isK hasPrj hasEta hasLE isRec nindices nAdd0 added0 seenCtors F))
    (hFrI : LkExtFramed extI (edI.mem (HI, extI) envRaw ⋆
      v2DiSliceMem st rt pool envRaw lparams nparams indName origTy ctors nctors
        isImp isK hasPrj hasEta hasLE isRec nindices nAddI addedI seenCtors F))
    (hmI : (LkTwoZoneExtInv rt HI LkPersistMap.empty extI ⋆ edI.mem (HI, extI) envRaw ⋆
      v2DiSliceMem st rt pool envRaw lparams nparams indName origTy ctors nctors
        isImp isK hasPrj hasEta hasLE isRec nindices nAddI addedI seenCtors F) mI)
    (ihC : ∀ s m, s.2.2.1.length < (c0 :: restC).length → True →
      v2DiCtorInv st rt pool envRaw lparams nparams indName origTy ctors nctors
        isImp isK hasPrj hasEta hasLE isRec nindices nAdd0 added0 seenCtors
        H0 ext0 envData0 R Rsrc ctorList F s m → Lc (0#32, s.1, s.2.1, ()) m)
    (hQ : v2DiPostQ Q st rt pool envRaw lparams nparams indName origTy ctors nctors
      isImp isK hasPrj hasEta hasLE isRec nindices nAdd0 added0 seenCtors
      H0 ext0 envData0 R Rsrc ctorList F) :
    wp Γ Q (fun _ _ _ _ => False) (v2DiCtorBodyExpr st rt ctors cidx cs cnmP ctyP arF Lcn Lc Lar
      Jar) mI := by
  let F_sl0 := v2DiSliceMem st rt pool envRaw lparams nparams indName origTy ctors nctors
    isImp isK hasPrj hasEta hasLE isRec nindices nAdd0 added0 seenCtors F
  have hFr0 : LkExtFramed ext0 (envData0.mem (H0, ext0) envRaw ⋆ F_sl0) :=
    v2EnvExtSplit_to_extFramed hSp0
  conv => arg 4; whnf
  have hArGe : arF.ult nparams = false := by simp [BitVec.ult]; omega
  have hSubEq : (arF - nparams).toNat = arF.toNat - nparams.toNat := by
    rw [BitVec.toNat_sub_of_le (by simp [BitVec.le_def]; omega)]
  have hmI_c := hmI; unfold v2DiSliceMem at hmI_c
  sym => fsteps; ftactic =>
    clear hmI_c
    let F_slI := v2DiSliceMem st rt pool envRaw lparams nparams indName origTy ctors nctors
      isImp isK hasPrj hasEta hasLE isRec nindices nAddI addedI seenCtors F
    have hlpsI := liveLpsIn_mono_on hle0I_R v2Step hlpsR0 hlps0
    have hlpsRI := v2RMono hle0I_R hlpsR0
    have hindNmI := liveNameIn_mono_on (v2_di_rsrc_le hRsrc hle0I_R) v2Step hindNmR0 hindNm0
    have hindNmRI := UnivMpzBoundLeBase.heapReach_mono_leOn_sub v2Step (v2_di_rsrc_le hRsrc hle0I_R)
      (fun _ h => TwoZoneReach.root h) _ hindNmR0
    -- `lk_inc(cnm); lk_inc(lparams); lk_inc(cty); ccval = lk_cval_mk(...)`
    apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
    refine v2HeapInv_inc hInvI (v2_liveName_liveObj hcnmL)
      (Or.inr (Or.inr (heapReach_mono_roots (fun q hq => by
        simp only [rcSupp, bagAdd] at hq ⊢; omega) (v2_di_reach_rsrc hRsrc hcnmR))))
      (by fperm hmI) fun mC1 hsubI1 hInvC1 hmC1 => ?_
    let HC1 := LkHeapMap.incAtN HI cnmP 1
    have hleI1 : LkHeapLeOn (HeapReach HI (rcSupp (bagAdd edI.bag R))) HI HC1 :=
      v2_di_sub_leOn hsubI1
    have hlpsC1 := liveLpsIn_mono_on hleI1 v2Step
      (heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hlpsRI) hlpsI
    have hmC1_u := hmC1; unfold v2DiSliceMem at hmC1_u
    sym => fsteps; ftactic =>
      clear hmC1_u
      apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
      refine v2HeapInv_inc hInvC1 (v2_liveLps_liveObj hlpsC1).2
        (Or.inr (Or.inr (heapReach_mono_roots (fun q hq => by
          simp only [rcSupp, rcAdd1, bagAdd] at hq ⊢; split <;> omega)
          (UnivMpzBoundLeBase.heapReach_mono_leOn_sub v2Step
            (hleI1.anti fun _ hp => heapReach_mono_roots (fun q hq => by
              simp only [rcSupp, bagAdd] at hq ⊢; omega) hp)
            (fun _ h => TwoZoneReach.root h) _ hlpsRI))))
        hmC1 fun mC2 hsubC12 hInvC2 hmC2 => ?_
      let HC2 := LkHeapMap.incAtN HC1 lparams 1
      have hleC12 : LkHeapLeOn (HeapReach HC1 (rcSupp (rcAdd1 (bagAdd edI.bag R) cnmP))) HC1 HC2 :=
        v2_di_sub_leOn hsubC12
      have hleI_C2 := lkHeapLeOn_reach_trans hleI1 (hleC12.anti fun _ hp =>
        heapReach_mono_roots (fun q hq => by simp only [rcSupp, rcAdd1] at hq ⊢; split <;> omega)
          hp)
      have hctyC2 := liveExprIn_mono_on hleI_C2 v2Step
        (heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hctyR)
        hctyL
      sym => fsteps; ftactic =>
        apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
        refine v2HeapInv_inc hInvC2 (v2_pos_liveExpr_liveObj hctyC2)
          (Or.inr (Or.inr (heapReach_mono_roots (fun q hq => by
            simp only [rcSupp, rcAdd1, bagAdd] at hq ⊢; split <;> split <;> omega)
            (UnivMpzBoundLeBase.heapReach_mono_leOn_sub v2Step
              (hleI_C2.anti fun _ hp => heapReach_mono_roots (fun q hq => by
                simp only [rcSupp, bagAdd] at hq ⊢; omega) hp)
              (fun _ h => TwoZoneReach.root h) _ hctyR))))
          hmC2 fun mC3 hsubC23 hInvC3 hmC3 => ?_
        let HC3 := LkHeapMap.incAtN HC2 ctyP 1
        have hleC23 : LkHeapLeOn (HeapReach HC2 (rcSupp (rcAdd1 (rcAdd1 (bagAdd edI.bag R) cnmP)
          lparams))) HC2 HC3 := v2_di_sub_leOn hsubC23
        have hleI_C3 := lkHeapLeOn_reach_trans hleI_C2 (hleC23.anti fun _ hp =>
          heapReach_mono_roots (fun q hq => by
            simp only [rcSupp, rcAdd1] at hq ⊢; split <;> split <;> omega) hp)
        have hcnmC3 := liveNameIn_mono_on hleI_C3 v2Step (heapReach_mono_roots (fun q hq => by
          simp only [rcSupp, bagAdd] at hq ⊢; omega) (v2_di_reach_rsrc hRsrc hcnmR)) hcnmL
        have hlpsC3 := liveLpsIn_mono_on hleI_C3 v2Step (heapReach_mono_roots (fun q hq => by
          simp only [rcSupp, bagAdd] at hq ⊢; omega) hlpsRI) hlpsI
        have hctyC3 := liveExprIn_mono_on hleI_C3 v2Step (heapReach_mono_roots (fun q hq => by
          simp only [rcSupp, bagAdd] at hq ⊢; omega) hctyR) hctyL
        have hmC3_u := hmC3; unfold v2DiSliceMem at hmC3_u
        sym => fsteps; ftactic => {
  clear hmC3_u
  apply wp_call_of_spec; apply hCval; dsimp only [vals, Arg.val]
  refine ⟨HC3, extI, bagAdd edI.bag R, c0.name, lps, c0.type, edI.mem (HI, extI) envRaw ⋆ F_slI,
    hInvC3, fun q c hq mx hmx => hFrI q c hq mx (by dsimp only [F_slI] at hmx; fperm hmx),
    hcnmC3, hlpsC3, hctyC3, by dsimp only [F_slI]; fperm hmC3,
    fun ccval HC4 mC4 hleC34 hInvC4 hccvL hmC4 => ?_⟩
  have hleI_C4 := lkHeapLeOn_reach_trans hleI_C3 hleC34
  by_cases hcc0 : ccval = 0#64
  · subst hcc0; rw [ite_eq_left rfl] at hInvC4
    sym => fsteps; ftactic =>
      exact v2_di_oom_q hRsrc haLI (by omega) hle0I_R hleI_C4 hExtKeepI hExtNewI hAddLiveI hEnvI
        hArI hInvC4 hFrI (by dsimp only [F_slI] at hmC4; fperm hmC4) hQ
  · rw [ite_eq_right hcc0] at hInvC4
    -- `lk_inc(ind_name); ctorv = lk_ctor_val_mk(...); set_unsafe; cinfo_mk_ctor; add_const; dec`!
    have hleI_C4_s := v2_di_rsrc_le hRsrc (hleI_C4.anti fun _ hp =>
      heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp)
    have hindNmC4 := liveNameIn_mono_on hleI_C4_s v2Step hindNmRI hindNmI
    have hindNmRC4 := v2RMono hleI_C4_s hindNmRI
    have hmC4_u := hmC4; dsimp only [F_slI] at hmC4_u; unfold v2DiSliceMem at hmC4_u
    sym => fsteps; ftactic =>
      clear hmC4_u
      apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
      refine v2HeapInv_inc hInvC4 (v2_liveName_liveObj hindNmC4)
        (Or.inr (Or.inr (heapReach_mono_roots (fun q hq => by
          simp only [rcSupp, rcAdd1, bagAdd] at hq ⊢; split <;> omega)
          (v2_di_reach_rsrc hRsrc hindNmRC4))))
        hmC4 fun mC5 hsubC45 hInvC5 hmC5 => ?_
      let HC5 := LkHeapMap.incAtN HC4 indName 1
      have hleC45 : LkHeapLeOn (HeapReach HC4 (rcSupp (rcAdd1 (bagAdd edI.bag R) ccval))) HC4 HC5 :=
        v2_di_sub_leOn hsubC45
      have hccv5 : LkConstantVal.Realizes HC5 LkPersistMap.empty ⟨c0.name, lps, c0.type⟩ ccval := by
        rcases hccvL hcc0 with ⟨np, lp, tp, hcc, hn, hl, ht⟩
        have hr : HeapReach HC4 (rcSupp (rcAdd1 (bagAdd edI.bag R) ccval)) ccval :=
          TwoZoneReach.root (by simp only [rcSupp, rcAdd1, ↓reduceIte]; omega)
        exact ⟨np, lp, tp, lkTwoZoneCtor_monoOn hleC45.to_lkHeapMonoOn hr hcc,
          liveNameIn_mono_on hleC45 v2Step (TwoZoneReach.step hr (Or.inl ⟨0, [np, lp, tp], [], hcc,
            by simp⟩)) hn,
          liveLpsIn_mono_on hleC45 v2Step (TwoZoneReach.step hr (Or.inl ⟨0, [np, lp, tp], [], hcc,
            by simp⟩)) hl,
          liveExprIn_mono_on hleC45 v2Step (TwoZoneReach.step hr (Or.inl ⟨0, [np, lp, tp], [], hcc,
            by simp⟩)) ht⟩
      have hindNmC5 := liveNameIn_mono_on hleC45 v2Step
        (heapReach_mono_roots (fun q hq => by
          simp only [rcSupp, rcAdd1, bagAdd] at hq ⊢; split <;> omega)
          (v2_di_reach_rsrc hRsrc hindNmRC4)) hindNmC4
      have hmC5_u := hmC5; dsimp only [F_slI] at hmC5_u; unfold v2DiSliceMem at hmC5_u
      sym => fsteps; ftactic =>
        apply wp_call_of_spec; apply hBox; dsimp only [vals, Arg.val, lkBoxSpec]
        sym => fsteps; ftactic =>
          apply wp_call_of_spec; apply hBox; dsimp only [vals, Arg.val, lkBoxSpec]
          sym => fsteps; ftactic =>
            clear hmC5_u
            apply wp_call_of_spec; apply hBox; dsimp only [vals, Arg.val, lkBoxSpec]
            sym => fsteps; ftactic =>
              apply wp_call_of_spec; apply hCtorMk; dsimp only [vals, Arg.val]
              refine ⟨HC5, extI, bagAdd edI.bag R, ⟨c0.name, lps, c0.type⟩, indNm, cidx.toNat,
                nparams.toNat, (arF - nparams).toNat, edI.mem (HI, extI) envRaw ⋆ F_slI,
                v2_di_add_box_scalar (arF - nparams) (v2_di_add_box_scalar nparams
                  (v2_di_add_box_scalar cidx hInvC5)),
                fun q c hq mx hmx => hFrI q c hq mx (by dsimp only [F_slI] at hmx; fperm hmx),
                hccv5, hindNmC5, v2_di_liveNat_lkBox cidx (by omega),
                v2_di_liveNat_lkBox nparams (by omega),
                v2_di_liveNat_lkBox (arF - nparams) (by omega), by dsimp only [F_slI]; fperm hmC5,
                fun ctorv0 HC6 mC6 hleC56 hInvC6 hcv0L hmC6 => ?_⟩
              have hleI_C6 := lkHeapLeOn_reach_trans hleI_C4
                (lkHeapLeOn_reach_trans (hleC45.anti fun _ hp => heapReach_mono_roots
                  (fun q hq => by simp only [rcSupp, rcAdd1] at hq ⊢; split <;> omega) hp) hleC56)
              have hInvC6s : v2HeapInv HC6 (bagAdd (v2BagOfOptPtr ctorv0) (bagAdd edI.bag R)) := by
                by_cases h0 : ctorv0 = 0#64
                · subst h0; rw [ite_eq_left rfl] at hInvC6
                  have hEq : bagAdd edI.bag R = bagAdd (v2BagOfOptPtr 0#64) (bagAdd edI.bag R) := by
                    funext q; simp only [bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]; omega
                  exact hEq ▸ hInvC6
                · rw [ite_eq_right h0] at hInvC6
                  have hEq : rcAdd1 (bagAdd edI.bag R) ctorv0 =
                      bagAdd (v2BagOfOptPtr ctorv0) (bagAdd edI.bag R) := by
                    funext q; simp only [rcAdd1, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right h0]
                    simp only [bagSingle]; split <;> omega
                  exact hEq ▸ hInvC6
              sym => fsteps; ftactic => {
  apply wp_call_of_spec; apply hCtorU; dsimp only [vals, Arg.val]
  refine ⟨rt, HC6, extI, bagAdd edI.bag R, edI.mem (HI, extI) envRaw ⋆ F_slI,
    (by by_cases h0 : ctorv0 = 0#64; exact Or.inl h0; exact Or.inr ⟨_, hcv0L h0⟩),
    hInvC6s, fun q c hq mx hmx => hFrI q c hq mx (by dsimp only [F_slI] at hmx; fperm hmx),
    by dsimp only [F_slI]; fperm hmC6, fun HC7 mC7 hleC67 hInvC7 hcv7L hmC7 => ?_⟩
  have hleI_C7 := lkHeapLeOn_reach_trans hleI_C6 hleC67
  by_cases hcv0 : ctorv0 = 0#64
  · subst hcv0
    have hInvC7' : v2HeapInv HC7 (bagAdd edI.bag R) := by
      have hEq : bagAdd (v2BagOfOptPtr 0#64) (bagAdd edI.bag R) = bagAdd edI.bag R := by
        funext q; simp only [bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]; omega
      exact hEq ▸ hInvC7
    sym => fsteps; ftactic =>
      exact v2_di_oom_q hRsrc haLI (by omega) hle0I_R hleI_C7 hExtKeepI hExtNewI hAddLiveI hEnvI
        hArI hInvC7' hFrI (by dsimp only [F_slI] at hmC7; fperm hmC7) hQ
  · obtain ⟨ctorV7, hctorV7⟩ := hcv7L hcv0
    have hInvC7s : v2HeapInv HC7 (rcAdd1 (bagAdd edI.bag R) ctorv0) := by
      have hEq : bagAdd (v2BagOfOptPtr ctorv0) (bagAdd edI.bag R) =
          rcAdd1 (bagAdd edI.bag R) ctorv0 := by
        funext q; simp only [rcAdd1, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hcv0]
        simp only [bagSingle]; split <;> omega
      exact hEq ▸ hInvC7
    sym => fsteps; ftactic =>
      apply wp_call_of_spec; apply hCiCtor; dsimp only [vals, Arg.val]
      refine ⟨HC7, extI, bagAdd edI.bag R, ctorV7, edI.mem (HI, extI) envRaw ⋆ F_slI, hInvC7s,
        fun q c hq mx hmx => hFrI q c hq mx (by dsimp only [F_slI] at hmx; fperm hmx),
        hctorV7, by dsimp only [F_slI]; fperm hmC7,
        fun cci HC8 mC8 hleC78 hInvC8 hcciL hmC8 => ?_⟩
      have hleI_C8 := lkHeapLeOn_reach_trans hleI_C7 hleC78
      by_cases hcci0 : cci = 0#64
      · subst hcci0; rw [ite_eq_left rfl] at hInvC8
        sym => fsteps; ftactic =>
          exact v2_di_oom_q hRsrc haLI (by omega) hle0I_R hleI_C8 hExtKeepI hExtNewI hAddLiveI
            hEnvI hArI hInvC8 hFrI (by dsimp only [F_slI] at hmC8; fperm hmC8) hQ
      · rw [ite_eq_right hcci0] at hInvC8
        have hInvC8s : v2HeapInv HC8 (bagAdd edI.bag (rcAdd1 R cci)) := by
          have hEq : rcAdd1 (bagAdd edI.bag R) cci = bagAdd edI.bag (rcAdd1 R cci) := by
            funext q; simp only [rcAdd1, bagAdd]; split <;> omega
          exact hEq ▸ hInvC8
        obtain ⟨hEnvC8, hArC8, hmC8'⟩ :=
          v2_di_env_mono hEnvI hArI hleI_C8 hInvC8s (by dsimp only [F_slI] at hmC8; fperm hmC8)
        let F_ac := cell64 (st + 40#64) lparams ⋆ cell64 (st + 48#64) nparams ⋆
          cell64 (st + 64#64) indName ⋆ cell64 (st + 72#64) origTy ⋆ cell64 (st + 80#64) ctors ⋆
          cell64 (st + 88#64) nctors ⋆ cell (t := i32) (st + 140#64) isImp ⋆
          cell (t := i32) (st + 144#64) isK ⋆ cell (t := i32) (st + 148#64) hasPrj ⋆
          cell (t := i32) (st + 152#64) hasEta ⋆ cell (t := i32) (st + 156#64) hasLE ⋆
          cell (t := i32) (st + 160#64) isRec ⋆ cell64 (st + 216#64) nindices ⋆
          array64 (st + 1584#64) seenCtors ⋆ F
        sym => fsteps; ftactic =>
          apply wp_call_of_spec; apply hAddC; dsimp only [vals, Arg.val]
          refine ⟨rt, pool, envRaw, nAddI, HC8, extI, rcAdd1 R cci, .ctorInfo ctorV7, edI, addedI,
            F_ac, hrtNe, haLI, hEnvC8, hArC8, (fun _ h => by cases h), hcciL hcci0,
            TwoZoneReach.root (by simp only [rcSupp, rcAdd1, ↓reduceIte]; omega), hInvC8s,
            v2EnvExtSplit_mono (v2EnvExtSplit_of_add hSp0 hExtNewI) (fun _ hq mx hmx =>
              v2_di_slice_mem_equiv (a1 := added0) (a2 := addedI) (by omega) hq mx
                (by dsimp only [F_ac] at hmx; unfold v2DiSliceMem; fperm hmx)),
            by dsimp only [F_ac]; unfold v2DiSliceMem at hmC8'; fperm hmC8',
            fun rcC nAddC addedC HC9 extC edC mC9 hsub89 hExtKeepC hExtNewC
              hEnvC9 hArC9 hInvC9 hOkC hErrC hFrC9 hmC9 => ?_⟩
          have hInvC9s : v2HeapInv HC9 (rcAdd1 (bagAdd edC.bag R) cci) := by
            have hEq : bagAdd edC.bag (rcAdd1 R cci) = rcAdd1 (bagAdd edC.bag R) cci := by
              funext q; simp only [rcAdd1, bagAdd]; split <;> omega
            exact hEq ▸ hInvC9
          sym => fsteps; ftactic =>
            apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
            refine v2HeapInv_dec hFrC9 hInvC9s (by fperm hmC9)
              fun _ HC10 mC10 hleC910 _ hInvC10 hmC10 => ?_
            have hleI_10_R : LkHeapLeOn (HeapReach HI (rcSupp R)) HI HC10 :=
              lkHeapLeOn_reach_trans (hleI_C8.anti fun _ hp => heapReach_mono_roots
                (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp)
                (lkHeapLeOn_reach_trans (v2_di_sub_leOn hsub89) (hleC910.anti fun _ hp =>
                  heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
                    hp))
            have hle0_10_R := lkHeapLeOn_reach_trans hle0I_R hleI_10_R
            obtain ⟨hEnvC10, hArC10, hmC10'⟩ := v2_di_env_mono hEnvC9 hArC9 hleC910 hInvC10
              (by dsimp only [F_ac] at hmC10; unfold v2DiSliceMem; fperm hmC10)
            have hFrC10 : LkExtFramed extC (edC.mem (HC10, extC) envRaw ⋆
                v2DiSliceMem st rt pool envRaw lparams nparams indName origTy ctors nctors
                  isImp isK hasPrj hasEta hasLE isRec nindices nAddC addedC seenCtors F) :=
              fun q c hq mx hmx => hFrC9 q c hq mx (by
                have h1 := sep_mono (fun _ => v2_pos_env_mem_mono (HA := HC10) (HB := HC9)) hmx
                dsimp only [F_ac]; unfold v2DiSliceMem at h1; fperm h1)
            have hExtKeep10 : ∀ q c, (q = envRaw ∨
                ∀ mF, F_sl0 mF → q ∈ mF) → ext0 q = some c →
                extC q = some c := fun q c hq h0 =>
              hExtKeepC q c (Or.imp_right (fun hq' mF hmF =>
                v2_di_slice_mem_equiv (a1 := added0) (a2 := addedI)
                  (by omega) hq' mF (by dsimp only [F_ac] at hmF; unfold v2DiSliceMem; fperm hmF))
                hq)
                (hExtKeepI q c hq h0)
            have hExtNew10 : ∀ q c, extC q = some c → (edC.es ≠ 0#64 ∧ q = edC.es) ∨
                ((envData0.es ≠ 0#64 → q ≠ envData0.es) ∧ ext0 q = some c) := fun q c hq => by
              rcases hExtNewC q c hq with h | ⟨hneq, hI⟩
              · exact Or.inl h
              · rcases hExtNewI q c hI with ⟨hne, heq⟩ | h0
                · exact absurd heq (hneq hne)
                · exact Or.inr h0
            by_cases hrcC : rcC = 0#32
            · subst hrcC
              obtain ⟨_, rfl, rfl⟩ := hOkC rfl
              have hcid1 : (cidx + 1#64).toNat = cidx.toNat + 1 := by
                rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                  Nat.mod_eq_of_lt (by omega)]
              have hnAdd10 : (nAddI + 1#64).toNat = nAddI.toNat + 1 := by
                rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                  Nat.mod_eq_of_lt (by omega)]
              have hLh10 : LkLiveHeapInv rt HC10 mC10 :=
                lkTwoZoneExt_to_liveHeapInv (by
                  fperm hmC10' : (LkTwoZoneExtInv rt HC10 LkPersistMap.empty extC ⋆ _) mC10)
                  hInvC10.1.2.2.2.2.2.1
              have hcCons10 := lkTwoZoneCtor_monoOn hleI_10_R.to_lkHeapMonoOn
                (v2_di_reach_rsrc hRsrc hcsR) hcCons
              have ⟨_, _, _, hGetTl10⟩ := v2_ctor_obj_cell64 (rt := rt) hcCons10 (k := 1)
                (by simp) (by simp)
              sym => fsteps; ftactic =>
                apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
                refine hGetTl10 (by decide) mC10 hLh10 _ _ ?_
                sym => fsteps; ftactic =>
                  exact ihC (cidx + 1#64, tlP, restC, nAddI + 1#64, addedI.set nAddI.toNat cnmP,
                    HC10, extC, edC) mC10 (by simp) trivial
                    ⟨by dsimp only; rw [hcid1]; simp only [List.length_cons] at hcidSum; omega,
                     by simp [haLI], by dsimp only; rw [hnAdd10, hcid1]; omega,
                     fun c hc => hArRem c (List.mem_cons_of_mem _ hc),
                     lkListRealizes_monoOn hleI_10_R.to_lkHeapMonoOn v2Step
                       (fun _ _ hp hc => by
                         rcases hc with ⟨np, tp, hcc, hn, ht⟩
                         exact ⟨np, tp, lkTwoZoneCtor_monoOn hleI_10_R.to_lkHeapMonoOn hp hcc,
                           liveNameIn_mono_on hleI_10_R v2Step (TwoZoneReach.step hp
                             (Or.inl ⟨0, [np, tp], [], hcc, by simp⟩)) hn,
                           liveExprIn_mono_on hleI_10_R v2Step (TwoZoneReach.step hp
                             (Or.inl ⟨0, [np, tp], [], hcc, by simp⟩)) ht⟩)
                       (TwoZoneReach.step (v2_di_reach_rsrc hRsrc hcsR) hedTl) htlL,
                     UnivMpzBoundLeBase.heapReach_mono_leOn_sub v2Step
                       (v2_di_rsrc_le hRsrc hleI_10_R) (fun _ h => TwoZoneReach.root h) _
                       (TwoZoneReach.step hcsR hedTl),
                     hle0_10_R, hExtKeep10, hExtNew10,
                     (fun k hk hkl => by
                       dsimp only at hk hkl; rw [hnAdd10] at hk; simp only [List.length_set] at hkl
                       have hleI_10_s := v2_di_rsrc_le hRsrc hleI_10_R
                       by_cases hke : k = nAddI.toNat
                       · subst hke; simp only [List.getElem_set_self]
                         exact ⟨c0.name, liveNameIn_mono_on hleI_10_s v2Step hcnmR hcnmL,
                           v2RMono hleI_10_s hcnmR⟩
                       · rw [List.getElem_set_ne (by omega)]
                         obtain ⟨nm, hnmI, hnmRI⟩ := hAddLiveI k (by omega) (by omega)
                         exact ⟨nm, liveNameIn_mono_on hleI_10_s v2Step hnmRI hnmI,
                           v2RMono hleI_10_s hnmRI⟩),
                     hEnvC10, hArC10, hInvC10, hFrC10, hmC10'⟩
            · obtain ⟨rfl, rfl⟩ := hErrC hrcC
              sym => fsteps; ftactic =>
                exact hQ rcC nAddC addedC HC10 extC edC mC10 haLI (by omega) hle0_10_R hExtKeep10
                  hExtNew10
                  (fun k hk hkl => by
                    obtain ⟨nm, hnmI, hnmRI⟩ := hAddLiveI k hk hkl
                    have hleI_10_s := v2_di_rsrc_le hRsrc hleI_10_R
                    exact ⟨nm, liveNameIn_mono_on hleI_10_s v2Step hnmRI hnmI,
                      v2RMono hleI_10_s hnmRI⟩)
                  hEnvC10 hArC10 hInvC10 hFrC10 hmC10'
              }
        }

private theorem v2_di_stage4_wp {Γ : Env} {Q : Post [i32]}
    {st rt pool envRaw lparams nparams indName origTy ctors nctors : BitVec 64}
    {isImp isK hasPrj hasEta hasLE isRec : BitVec 32}
    {nindices nAdd0 : BitVec 64} {added0 added1 seenCtors : List (BitVec 64)}
    {H0 H9 : LkHeapMap} {ext0 ext8 : AllocMap}
    {envData0 envData8 : LkDecodeEnvData} {R Rsrc : Bag}
    {lps : List LkName} {indNm : LkName} {ctorList : List LkConstructor}
    {F : Mem 64 → Prop} {Lcn : Cont [i64, i64]} {m9 : Mem 64}
    (hInc : Γ.Has "lk_inc" lkIncSpec) (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec)
    (hCval : Γ.Has "lk_cval_mk" v2CvalMkSpec) (hBox : Γ.Has "lk_box" lkBoxSpec)
    (hAddC : Γ.Has "lk_v2_ind_add_const" lkV2IndAddConstSpec) (hScal : Γ.Has "lk_is_scalar"
      lkIsScalarSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec) (hCnm : Γ.Has "lk_ctor_decl_name" (lkFieldGetSpec 0))
    (hCty : Γ.Has "lk_ctor_decl_type" (lkFieldGetSpec 1)) (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hCtorMk : Γ.Has "lk_ctor_val_mk" v2CtorValMkSpec) (hCtorU : Γ.Has "lk_ctor_val_set_unsafe"
      v2CtorValSetUnsafeSpec)
    (hCiCtor : Γ.Has "lk_cinfo_mk_ctor"
      (v2CinfoMkSpec (fun H cv p => LkConstructorVal.Realizes H LkPersistMap.empty cv p)
        LkConstInfo.ctorInfo))
    (hRsrc : ∀ q, Rsrc q ≤ R q)
    (hrtNe : rt ≠ 0#64) (hnpLe : nparams.toNat ≤ 16) (hncLe : ctorList.length ≤ 64)
    (hnAddLe : nAdd0.toNat + 1 + ctorList.length ≤ 68)
    (haL0 : added0.length = 68) (haL1 : added1.length = 68) (hnAdd1 : (nAdd0 + 1#64).toNat =
      nAdd0.toNat + 1)
    (hArAll : ∀ c ∈ ctorList, nparams.toNat ≤ v2ForallArity c.type ∧
      v2ForallArity c.type ≤ nparams.toNat + 64)
    (hindNm0 : LiveNameIn H0 indName indNm) (hindNmR0 : HeapReach H0 (rcSupp Rsrc) indName)
    (hlps0 : LiveLpsIn H0 lparams lps) (hlpsR0 : HeapReach H0 (rcSupp R) lparams)
    (hctors9 : LkListRealizes H9 LkPersistMap.empty (LkConstructor.Realizes H9 LkPersistMap.empty)
      ctorList ctors)
    (hctorsR9 : HeapReach H9 (rcSupp Rsrc) ctors)
    (hle09_R : LkHeapLeOn (HeapReach H0 (rcSupp R)) H0 H9)
    (hExtKeep8 : ∀ q c, (q = envRaw ∨
      ∀ mF, v2DiSliceMem st rt pool envRaw lparams nparams indName origTy ctors
      nctors
      isImp isK hasPrj hasEta hasLE isRec nindices nAdd0 added0 seenCtors F mF → q ∈ mF) →
      ext0 q = some c → ext8 q = some c)
    (hExtNew8 : ∀ q c, ext8 q = some c →
      (envData8.es ≠ 0#64 ∧ q = envData8.es) ∨
      ((envData0.es ≠ 0#64 → q ≠ envData0.es) ∧ ext0 q = some c))
    (hAddLive1 : ∀ k (_hk : k < (nAdd0 + 1#64).toNat) (hkl : k < added1.length),
      ∃ nm, LiveNameIn H9 (added1[k]'hkl) nm ∧ HeapReach H9 (rcSupp Rsrc) (added1[k]'hkl))
    (hEnv9 : sfSafeEnvInv (H9, ext8) envRaw envData8)
    (hAr9 : v2EnvRecArityOk (H9, ext8) envData8)
    (hInv9 : v2HeapInv H9 (bagAdd envData8.bag R))
    (hSp0 : v2EnvExtSplit ext0 envRaw envData0
      (v2DiSliceMem st rt pool envRaw lparams nparams indName origTy ctors nctors
        isImp isK hasPrj hasEta hasLE isRec nindices nAdd0 added0 seenCtors F))
    (hFr9 : LkExtFramed ext8 (envData8.mem (H9, ext8) envRaw ⋆
      v2DiSliceMem st rt pool envRaw lparams nparams indName origTy ctors nctors
        isImp isK hasPrj hasEta hasLE isRec nindices (nAdd0 + 1#64) added1 seenCtors F))
    (hm9' : (LkTwoZoneExtInv rt H9 LkPersistMap.empty ext8 ⋆ envData8.mem (H9, ext8) envRaw ⋆
      v2DiSliceMem st rt pool envRaw lparams nparams indName origTy ctors nctors
        isImp isK hasPrj hasEta hasLE isRec nindices (nAdd0 + 1#64) added1 seenCtors F) m9)
    (hQ : ∀ (rc : BitVec 32) (nAdd' : BitVec 64) (added' : List (BitVec 64)) (H' : LkHeapMap)
      (ext' : AllocMap) (envData' : LkDecodeEnvData) (m' : Mem 64),
      added'.length = 68 → nAdd'.toNat ≤ nAdd0.toNat + 1 + ctorList.length →
      LkHeapLeOn (HeapReach H0 (rcSupp R)) H0 H' →
      (∀ q c, (q = envRaw ∨
      ∀ mF, v2DiSliceMem st rt pool envRaw lparams nparams indName origTy ctors nctors
        isImp isK hasPrj hasEta hasLE isRec nindices nAdd0 added0 seenCtors F mF → q ∈ mF) →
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
      Q (rc, ()) m') :
    wp Γ Q (fun _ _ _ _ => False) (v2DiStage4Expr st rt ctors Lcn) m9 := by
  let F_sl0 := v2DiSliceMem st rt pool envRaw lparams nparams indName origTy ctors nctors
    isImp isK hasPrj hasEta hasLE isRec nindices nAdd0 added0 seenCtors F
  have hFr0 : LkExtFramed ext0 (envData0.mem (H0, ext0) envRaw ⋆ F_sl0) :=
    v2EnvExtSplit_to_extFramed hSp0
  conv => arg 4; whnf
  let invC : (BitVec 64 × BitVec 64 × List LkConstructor × BitVec 64 × List (BitVec 64) ×
      LkHeapMap × AllocMap × LkDecodeEnvData) → Mem 64 → Prop :=
    fun ⟨cidx, cs, remC, nAddI, addedI, HI, extI, edI⟩ mI =>
      cidx.toNat + remC.length = ctorList.length ∧
      addedI.length = 68 ∧ nAddI.toNat = nAdd0.toNat + 1 + cidx.toNat ∧
      (∀ c ∈ remC, nparams.toNat ≤ v2ForallArity c.type ∧ v2ForallArity c.type ≤ nparams.toNat +
        64) ∧
      LkListRealizes HI LkPersistMap.empty (LkConstructor.Realizes HI LkPersistMap.empty) remC cs ∧
      HeapReach HI (rcSupp Rsrc) cs ∧
      LkHeapLeOn (HeapReach H0 (rcSupp R)) H0 HI ∧
      (∀ q c, (q = envRaw ∨
      ∀ mF, F_sl0 mF → q ∈ mF) → ext0 q = some c → extI q = some c) ∧
      (∀ q c, extI q = some c → (edI.es ≠ 0#64 ∧ q = edI.es) ∨ ((envData0.es ≠ 0#64 →
        q ≠ envData0.es) ∧ ext0 q = some c)) ∧
      (∀ k (_hk : k < nAddI.toNat) (hkl : k < addedI.length), ∃ nm,
        LiveNameIn HI (addedI[k]'hkl) nm ∧ HeapReach HI (rcSupp Rsrc) (addedI[k]'hkl)) ∧
      sfSafeEnvInv (HI, extI) envRaw edI ∧ v2EnvRecArityOk (HI, extI) edI ∧
      v2HeapInv HI (bagAdd edI.bag R) ∧
      LkExtFramed extI (edI.mem (HI, extI) envRaw ⋆
        v2DiSliceMem st rt pool envRaw lparams nparams indName origTy ctors nctors
          isImp isK hasPrj hasEta hasLE isRec nindices nAddI addedI seenCtors F) ∧
      (LkTwoZoneExtInv rt HI LkPersistMap.empty extI ⋆ edI.mem (HI, extI) envRaw ⋆
        v2DiSliceMem st rt pool envRaw lparams nparams indName origTy ctors nctors
          isImp isK hasPrj hasEta hasLE isRec nindices nAddI addedI seenCtors F) mI
  refine wp_while_record (ts := [i32, i64, i64])
    (α := BitVec 64 × BitVec 64 × List LkConstructor × BitVec 64 × List (BitVec 64) × LkHeapMap ×
      AllocMap × LkDecodeEnvData)
    (fun s => (0#32, s.1, s.2.1, ())) (fun s => s.2.2.1.length) (fun _ => True) invC emp
    (fun _L hL => hL (0#64, ctors, ctorList, nAdd0 + 1#64, added1, H9, ext8,
      envData8) m9 trivial (by
      rw [sep_emp]
      exact ⟨by simp, haL1, by rw [hnAdd1]; simp, hArAll, hctors9, hctorsR9, hle09_R,
        hExtKeep8, hExtNew8, hAddLive1, hEnv9, hAr9, hInv9, hFr9, hm9'⟩))
    fun Lc ⟨cidx, cs, remC, nAddI, addedI, HI, extI, edI⟩ mI _ hmI ihC => ?_
  rw [sep_emp] at hmI
  rcases hmI with ⟨hcidSum, haLI, hnAddI, hArRem, hcsL, hcsR, hle0I_R, hExtKeepI, hExtNewI,
    hAddLiveI, hEnvI, hArI, hInvI, hFrI, hmI⟩
  dsimp only [Blocks.get]
  apply wp_call_of_spec; apply hScal; dsimp only [vals, Arg.val, lkIsScalarSpec]
  cases remC with
  | nil =>
    have hcs1 : cs = 1#64 := hcsL; subst hcs1
    rw [ite_eq_left (by decide)]
    sym => fsteps; ftactic =>
      exact hQ 0#32 nAddI addedI HI extI edI mI haLI (by omega) hle0I_R
        hExtKeepI hExtNewI hAddLiveI hEnvI hArI hInvI hFrI hmI
  | cons c0 restC =>
    rcases hcsL with ⟨c0P, tlP, hcCons, ⟨cnmP, ctyP, hcCtor, hcnmL, hctyL⟩, htlL⟩
    rw [ite_eq_right (by rw [hcCons.2.1]; decide)]
    have hLhI : LkLiveHeapInv rt HI mI :=
      lkTwoZoneExt_to_liveHeapInv (by fperm hmI : (LkTwoZoneExtInv rt HI LkPersistMap.empty extI ⋆
        _) mI)
        hInvI.1.2.2.2.2.2.1
    have ⟨hedC0, _, _, hGetC0⟩ := v2_ctor_obj_cell64 (rt := rt) hcCons (k := 0) (by simp) (by simp)
    have ⟨hedTl, _, _, hGetTl⟩ := v2_ctor_obj_cell64 (rt := rt) hcCons (k := 1) (by simp) (by simp)
    have ⟨hedCnm, _, hGetCnm, _⟩ := v2_ctor_obj_cell64 (rt := rt) hcCtor (k := 0) (by simp) (by
      simp)
    have ⟨hedCty, _, hGetCty, _⟩ := v2_ctor_obj_cell64 (rt := rt) hcCtor (k := 1) (by simp) (by
      simp)
    have hcnmR : HeapReach HI (rcSupp Rsrc) cnmP := TwoZoneReach.step (TwoZoneReach.step hcsR hedC0)
      hedCnm
    have hctyR : HeapReach HI (rcSupp R) ctyP := TwoZoneReach.step (TwoZoneReach.step
      (v2_di_reach_rsrc hRsrc hcsR) hedC0) hedCty
    have hArC0 := hArRem c0 List.mem_cons_self
    sym => fsteps; ftactic =>
      apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
      refine hGetC0 (by decide) mI hLhI _ _ ?_
      sym => fsteps; ftactic =>
        apply wp_call_of_spec; apply hCnm; dsimp only [vals, Arg.val]
        refine hGetCnm mI hLhI _ _ ?_
        sym => fsteps; ftactic =>
          apply wp_call_of_spec; apply hCty; dsimp only [vals, Arg.val]
          refine hGetCty mI hLhI _ _ ?_
          -- Inner arity loop: `while (lk_is_scalar(t) == 0 && lk_obj_tag(t) == 7)`
          sym => fsteps_nogrp; ftactic =>
            let invA : (BitVec 64 × BitVec 64 × LkExpr) → Mem 64 → Prop :=
              fun ⟨ar, t, tE⟩ mA => mA = mI ∧ LiveExprIn HI t tE ∧
                ar.toNat + v2ForallArity tE = v2ForallArity c0.type
            refine wp_while_record (ts := [i64, i64]) (α := BitVec 64 × BitVec 64 × LkExpr)
              (fun s => (s.1, s.2.1, ())) (fun s => v2ForallArity s.2.2) (fun _ => True) invA emp
              (fun _L hL => hL (0#64, ctyP, c0.type) mI trivial (by
                rw [sep_emp]; exact ⟨rfl, hctyL, by simp⟩))
              fun Lar ⟨ar, t, tE⟩ mA _ hmA ihA => ?_
            rw [sep_emp] at hmA; rcases hmA with ⟨rfl, htL, harSum⟩
            dsimp only [Blocks.get]
            refine wp_join_group (ts := [])
              (fun _ mE => mE = mA ∧ ar.toNat = v2ForallArity c0.type)
              (fun Jar _ mE ⟨rfl, harEq⟩ => by
                exact v2_di_ctor_body_wp (ctors := ctors) (Lcn := Lcn) (Lc := Lc) (Lar :=
                  Lar) (Jar := Jar)
                  hInc hDec hCval hBox hAddC hGet hCtorMk hCtorU hCiCtor hRsrc
                  hrtNe hnpLe hncLe hnAddLe hcidSum haL0 haLI hnAddI hArRem hArC0 harEq
                  hindNm0 hindNmR0 hlps0 hlpsR0 hcnmL hctyL hcnmR hctyR hcsR hedTl htlL
                  hcCons
                  hle0I_R hExtKeepI hExtNewI hAddLiveI hEnvI hArI hInvI hSp0 hFrI hmI
                  (fun s m h1 h2 hInv => ihC s m h1 h2 (by rw [sep_emp]; exact hInv)) hQ)
              fun Jar hJar => by
                obtain ⟨_, htNs, tagT, _, hTagT, _, hFor7T⟩ := v2_pos_expr_info (rt := rt) htL
                apply wp_call_of_spec; apply hScal; dsimp only [vals, Arg.val, lkIsScalarSpec]
                rw [ite_eq_right (by rw [htNs]; decide)]
                sym => fsteps; ftactic =>
                  apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
                  refine hTagT mA hLhI _ _ ?_
                  by_cases h7 : tagT = 7
                  · subst h7
                    obtain ⟨_, _, bodyT, _, _, _, bPT, rfl, _, _, hbLT, _, _, _, _, hGetBT⟩ :=
                      hFor7T rfl
                    have har1 : (ar + 1#64).toNat = ar.toNat + 1 := by
                      rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                        Nat.mod_eq_of_lt (by simp [v2ForallArity] at harSum; omega)]
                    sym => fsteps; ftactic =>
                      apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
                      refine hGetBT mA hLhI _ _ ?_
                      sym => fsteps; ftactic =>
                        exact ihA (ar + 1#64, bPT, bodyT) mA (by
                          dsimp only [v2ForallArity]; omega) trivial
                          (by rw [sep_emp]; exact ⟨rfl, hbLT, by
                            rw [har1]; simp only [v2ForallArity] at harSum; omega⟩)
                  · have hne7 : BitVec.ofNat 32 tagT ≠ 7#32 := fun h => h7 (by
                      have := congrArg BitVec.toNat h; simp at this; omega)
                    have hAr0 : v2ForallArity tE = 0 := by
                      cases tE with
                      | forallE _ _ _ _ =>
                        rcases htL with ⟨_, _, _, ⟨_, hns7, ⟨o, ho, ht7, _, _⟩ | ⟨_, hp, _⟩⟩, _, _,
                          _⟩
                        · obtain ⟨F7, hm7⟩ := lkLiveHeapInv_obj_sep hLhI ho
                          have hspec := hTagT mA hLhI (fun (v, _) _ =>
                            v = BitVec.ofNat 32 tagT) (fun _ _ _ _ => False) rfl
                          dsimp only [lkObjTagSpec] at hspec; rw [ite_eq_right (by
                            rw [hns7]; decide)] at hspec
                          rcases hspec with ⟨hdr2, R2, hm2, heq2⟩
                          have hhdr : hdr2 = o.hdr := by
                            dsimp only [LkHeapObj.atPtr] at hm7
                            have ha := sep_mono (fun _ h => LeanObjHdr.bytesRep_atPtr_eq_cell64 t
                              hdr2 ▸ h) hm2
                            have hb := sep_mono (fun _ h => LeanObjHdr.bytesRep_atPtr_eq_cell64 t
                              o.hdr ▸ h) (by fperm hm7 : (LeanObjHdr.bytesRep.atPtr t o.hdr ⋆ _) mA)
                            have hEq64 : hdr2.toWord = o.hdr.toWord :=
                              Option.some.inj ((loadVal_cell64 (by
                                fperm ha)).symm.trans (loadVal_cell64 (by fperm hb)))
                            rw [← LeanObjHdr.fromWord_toWord hdr2, hEq64,
                              LeanObjHdr.fromWord_toWord o.hdr]
                          rw [hhdr] at heq2
                          have htEq : tagT = 7 := by
                            have h1 := congrArg BitVec.toNat heq2
                            simp [BitVec.toNat_setWidth, ht7] at h1
                            have htl : tagT < 2 ^ 32 := by omega
                            rw [Nat.mod_eq_of_lt htl] at h1; exact h1.symm
                          exact absurd htEq h7
                        · cases hp
                      | _ => rfl
                    sym => fsteps; ftactic => exact ⟨rfl, by omega⟩



private theorem v2_di_stage3_wp {Γ : Env} {Q : Post [i32]}
    {st rt pool envRaw lparams nparams indName origTy ctors nctors : BitVec 64}
    {isImp isK hasPrj hasEta hasLE isRec : BitVec 32}
    {nindices nAdd0 all cnF : BitVec 64} {added0 seenCtors : List (BitVec 64)}
    {H0 HF : LkHeapMap} {ext0 : AllocMap} {envData0 : LkDecodeEnvData} {R Rsrc : Bag}
    {lps cnNms : List LkName} {indNm : LkName} {origTyE : LkExpr}
    {ctorList : List LkConstructor} {F : Mem 64 → Prop}
    {Lcn : Cont [i64, i64]} {mF : Mem 64}
    (hInc : Γ.Has "lk_inc" lkIncSpec) (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec)
    (hCval : Γ.Has "lk_cval_mk" v2CvalMkSpec) (hBox : Γ.Has "lk_box" lkBoxSpec)
    (hIndMk : Γ.Has "lk_induct_val_mk" v2InductValMkSpec)
    (hIndFin : Γ.Has "lk_induct_val_finish" v2InductValFinishSpec)
    (hCiInd : Γ.Has "lk_cinfo_mk_induct"
      (v2CinfoMkSpec (fun H iv p => LkInductiveVal.Realizes H LkPersistMap.empty iv p)
        LkConstInfo.inductInfo))
    (hAddC : Γ.Has "lk_v2_ind_add_const" lkV2IndAddConstSpec)
    (hScal : Γ.Has "lk_is_scalar" lkIsScalarSpec) (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hCnm : Γ.Has "lk_ctor_decl_name" (lkFieldGetSpec 0))
    (hCty : Γ.Has "lk_ctor_decl_type" (lkFieldGetSpec 1))
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec) (hCtorMk : Γ.Has "lk_ctor_val_mk" v2CtorValMkSpec)
    (hCtorU : Γ.Has "lk_ctor_val_set_unsafe" v2CtorValSetUnsafeSpec)
    (hCiCtor : Γ.Has "lk_cinfo_mk_ctor"
      (v2CinfoMkSpec (fun H cv p => LkConstructorVal.Realizes H LkPersistMap.empty cv p)
        LkConstInfo.ctorInfo))
    (hRsrc : ∀ q, Rsrc q ≤ R q)
    (hrtNe : rt ≠ 0#64) (hnpLe : nparams.toNat ≤ 16) (hniLe : nindices.toNat ≤ 16)
    (hncLe : ctorList.length ≤ 64) (haL0 : added0.length = 68)
    (hnAddLe : nAdd0.toNat + 1 + ctorList.length ≤ 68)
    (hArAll : ∀ c ∈ ctorList, nparams.toNat ≤ v2ForallArity c.type ∧
      v2ForallArity c.type ≤ nparams.toNat + 64)
    (hindNm0 : LiveNameIn H0 indName indNm) (hindNmR0 : HeapReach H0 (rcSupp Rsrc) indName)
    (hlps0 : LiveLpsIn H0 lparams lps) (hlpsR0 : HeapReach H0 (rcSupp R) lparams)
    (horig0 : LiveExprIn H0 origTy origTyE) (horigR0 : HeapReach H0 (rcSupp R) origTy)
    (hctors0 : LkListRealizes H0 LkPersistMap.empty (LkConstructor.Realizes H0 LkPersistMap.empty)
      ctorList ctors)
    (hctorsR0 : HeapReach H0 (rcSupp Rsrc) ctors)
    (hAddLive0 : ∀ k (_hk : k < nAdd0.toNat) (hkl : k < added0.length),
      ∃ nm, LiveNameIn H0 (added0[k]'hkl) nm ∧ HeapReach H0 (rcSupp Rsrc) (added0[k]'hkl))
    (hEnv0 : sfSafeEnvInv (H0, ext0) envRaw envData0) (hAr0 : v2EnvRecArityOk (H0, ext0) envData0)
    (hSp0 : v2EnvExtSplit ext0 envRaw envData0
      (v2DiSliceMem st rt pool envRaw lparams nparams indName origTy ctors nctors
        isImp isK hasPrj hasEta hasLE isRec nindices nAdd0 added0 seenCtors F))
    (hExtRefl : ∀ q c, ext0 q = some c → (envData0.es ≠ 0#64 ∧ q = envData0.es) ∨
      ((envData0.es ≠ 0#64 → q ≠ envData0.es) ∧ ext0 q = some c))
    (hle0F : LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd envData0.bag R))) H0 HF)
    (hallF : LiveLpsIn HF all [indNm]) (hcnF : LiveLpsIn HF cnF cnNms)
    (hInvF : v2HeapInv HF (rcAdd1 (rcAdd1 (bagAdd envData0.bag R) all) cnF))
    (hmF : (LkTwoZoneExtInv rt HF LkPersistMap.empty ext0 ⋆ envData0.mem (H0, ext0) envRaw ⋆
      v2DiSliceMem st rt pool envRaw lparams nparams indName origTy ctors nctors
        isImp isK hasPrj hasEta hasLE isRec nindices nAdd0 added0 seenCtors F) mF)
    (hQ : v2DiPostQ Q st rt pool envRaw lparams nparams indName origTy ctors nctors
      isImp isK hasPrj hasEta hasLE isRec nindices nAdd0 added0 seenCtors
      H0 ext0 envData0 R Rsrc ctorList F) :
    wp Γ Q (fun _ _ _ _ => False) (v2DiStage3Expr st rt all cnF Lcn) mF := by
  let F_sl0 := v2DiSliceMem st rt pool envRaw lparams nparams indName origTy ctors nctors
    isImp isK hasPrj hasEta hasLE isRec nindices nAdd0 added0 seenCtors F
  have hFr0 : LkExtFramed ext0 (envData0.mem (H0, ext0) envRaw ⋆ F_sl0) :=
    v2EnvExtSplit_to_extFramed hSp0
  conv => arg 4; whnf
  have hle0F_R : LkHeapLeOn (HeapReach H0 (rcSupp R)) H0 HF :=
    hle0F.anti fun _ hp => heapReach_mono_roots
      (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp
  have hindNmF := liveNameIn_mono_on (v2_di_rsrc_le hRsrc hle0F_R) v2Step hindNmR0 hindNm0
  have hindNmRF := UnivMpzBoundLeBase.heapReach_mono_leOn_sub v2Step (v2_di_rsrc_le hRsrc hle0F_R)
    (fun _ h => TwoZoneReach.root h) _ hindNmR0
  have hlpsF := liveLpsIn_mono_on hle0F_R v2Step hlpsR0 hlps0
  have hlpsRF := v2RMono hle0F_R hlpsR0
  have horigF := liveExprIn_mono_on hle0F_R v2Step horigR0 horig0
  have horigRF := v2RMono hle0F_R horigR0
  have hmF_3 := hmF; unfold v2DiSliceMem at hmF_3
  sym => fsteps; ftactic =>
    clear hmF_3
    apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
    refine v2HeapInv_inc hInvF (v2_liveName_liveObj hindNmF)
      (Or.inr (Or.inr (heapReach_mono_roots (fun q hq => by
        simp only [rcSupp, rcAdd1,
          bagAdd] at hq ⊢; split <;> split <;> omega) (v2_di_reach_rsrc hRsrc hindNmRF))))
      (by fperm hmF) fun mF1 hsubF1 hInvF1 hmF1 => ?_
    let HF1 := LkHeapMap.incAtN HF indName 1
    have hleF1 : LkHeapLeOn (HeapReach HF (rcSupp (rcAdd1 (rcAdd1 (bagAdd envData0.bag R) all)
      cnF))) HF HF1 := v2_di_sub_leOn hsubF1
    have hlpsF1 := liveLpsIn_mono_on hleF1 v2Step
      (heapReach_mono_roots (fun q hq => by
        simp only [rcSupp, rcAdd1, bagAdd] at hq ⊢; split <;> split <;> omega) hlpsRF) hlpsF
    have hmF1_u := hmF1; unfold v2DiSliceMem at hmF1_u
    sym => fsteps; ftactic =>
      clear hmF1_u
      apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
      refine v2HeapInv_inc hInvF1 (v2_liveLps_liveObj hlpsF1).2
        (Or.inr (Or.inr (heapReach_mono_roots (fun q hq => by
          simp only [rcSupp, rcAdd1, bagAdd] at hq ⊢; split <;> split <;> split <;> omega)
          (UnivMpzBoundLeBase.heapReach_mono_leOn_sub v2Step
            (hleF1.anti fun _ hp => heapReach_mono_roots (fun q hq => by
              simp only [rcSupp, rcAdd1, bagAdd] at hq ⊢; split <;> split <;> omega) hp)
            (fun _ h => TwoZoneReach.root h) _ hlpsRF))))
        hmF1 fun mF2 hsubF12 hInvF2 hmF2 => ?_
      let HF2 := LkHeapMap.incAtN HF1 lparams 1
      have hleF12 : LkHeapLeOn (HeapReach HF1 (rcSupp (rcAdd1 (rcAdd1 (rcAdd1 (bagAdd envData0.bag
        R) all) cnF) indName))) HF1 HF2 := v2_di_sub_leOn hsubF12
      have hleF_2 : LkHeapLeOn (HeapReach HF (rcSupp (rcAdd1 (rcAdd1 (bagAdd envData0.bag R) all)
        cnF))) HF HF2 :=
        lkHeapLeOn_reach_trans hleF1 (hleF12.anti fun _ hp => heapReach_mono_roots (fun q hq => by
          simp only [rcSupp, rcAdd1] at hq ⊢; by_cases h1 : q = indName <;> simp_all <;> omega) hp)
      have horigF2 := liveExprIn_mono_on hleF_2 v2Step
        (heapReach_mono_roots (fun q hq => by
          simp only [rcSupp, rcAdd1, bagAdd] at hq ⊢; split <;> split <;> omega) horigRF) horigF
      have hmF2_u := hmF2; unfold v2DiSliceMem at hmF2_u
      sym => fsteps; ftactic =>
        clear hmF2_u
        apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
        refine v2HeapInv_inc hInvF2 (v2_pos_liveExpr_liveObj horigF2)
          (Or.inr (Or.inr (heapReach_mono_roots (fun q hq => by
            simp only [rcSupp, rcAdd1, bagAdd] at hq ⊢; split <;> split <;> split <;> split <;>
            omega)
            (UnivMpzBoundLeBase.heapReach_mono_leOn_sub v2Step
              (hleF_2.anti fun _ hp => heapReach_mono_roots (fun q hq => by
                simp only [rcSupp, rcAdd1, bagAdd] at hq ⊢; split <;> split <;> omega) hp)
              (fun _ h => TwoZoneReach.root h) _ horigRF))))
          hmF2 fun mF3 hsubF23 hInvF3 hmF3 => ?_
        let HF3 := LkHeapMap.incAtN HF2 origTy 1
        have hleF23 : LkHeapLeOn (HeapReach HF2 (rcSupp (rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 (bagAdd
          envData0.bag R) all) cnF) indName) lparams))) HF2 HF3 := v2_di_sub_leOn hsubF23
        have hleF_3 : LkHeapLeOn (HeapReach HF (rcSupp (rcAdd1 (rcAdd1 (bagAdd envData0.bag R) all)
          cnF))) HF HF3 :=
          lkHeapLeOn_reach_trans hleF_2 (hleF23.anti fun _ hp =>
            heapReach_mono_roots (fun q hq => by
              simp only [rcSupp, rcAdd1] at hq ⊢
              by_cases h1 : q = lparams <;> by_cases h2 : q = indName <;> simp_all <;> omega) hp)
        have hindNmF3 := liveNameIn_mono_on hleF_3 v2Step
          (heapReach_mono_roots (fun q hq => by
            simp only [rcSupp, rcAdd1,
              bagAdd] at hq ⊢; split <;> split <;> omega) (v2_di_reach_rsrc hRsrc hindNmRF)) hindNmF
        have hlpsF3 := liveLpsIn_mono_on hleF_3 v2Step
          (heapReach_mono_roots (fun q hq => by
            simp only [rcSupp, rcAdd1, bagAdd] at hq ⊢; split <;> split <;> omega) hlpsRF) hlpsF
        have horigF3 := liveExprIn_mono_on hleF_3 v2Step
          (heapReach_mono_roots (fun q hq => by
            simp only [rcSupp, rcAdd1, bagAdd] at hq ⊢; split <;> split <;> omega) horigRF) horigF
        have hallF3 := liveLpsIn_mono_on hleF_3 v2Step
          (TwoZoneReach.root (by
            simp only [rcSupp, rcAdd1]; by_cases h1 : all = cnF <;> simp [h1] <;> omega)) hallF
        have hcnF3 := liveLpsIn_mono_on hleF_3 v2Step
          (TwoZoneReach.root (by simp only [rcSupp, rcAdd1, ↓reduceIte]; omega)) hcnF
        have hmF3_u := hmF3; unfold v2DiSliceMem at hmF3_u
        sym => fsteps; ftactic => {
  clear hmF3_u
  apply wp_call_of_spec; apply hCval; dsimp only [vals, Arg.val]
  refine ⟨HF3, ext0, rcAdd1 (rcAdd1 (bagAdd envData0.bag R) all) cnF, indNm, lps, origTyE,
    envData0.mem (H0, ext0) envRaw ⋆ F_sl0, hInvF3,
    fun q c hq mx hmx => hFr0 q c hq mx (by dsimp only [F_sl0] at hmx; fperm hmx),
    hindNmF3, hlpsF3, horigF3, by dsimp only [F_sl0]; fperm hmF3,
    fun cval H4 m4 hle34 hInv4 hcvL hm4 => ?_⟩
  have hle0_4 := lkHeapLeOn_reach_trans hle0F
    (lkHeapLeOn_reach_trans (hleF_3.anti fun _ hp => heapReach_mono_roots (fun q hq => by
      simp only [rcSupp, rcAdd1] at hq ⊢; split <;> split <;> omega) hp)
      (hle34.anti fun _ hp => heapReach_mono_roots (fun q hq => by
        simp only [rcSupp, rcAdd1] at hq ⊢; split <;> split <;> omega) hp))
  by_cases hcv0 : cval = 0#64
  · subst hcv0; rw [ite_eq_left rfl] at hInv4
    have hInv4s : v2HeapInv H4 (rcAdd1 (rcAdd1 (bagAdd envData0.bag R) cnF) all) := by
      have hEq : rcAdd1 (rcAdd1 (bagAdd envData0.bag R) all) cnF =
          rcAdd1 (rcAdd1 (bagAdd envData0.bag R) cnF) all := by
        funext q; simp only [rcAdd1]; split <;> split <;> omega
      exact hEq ▸ hInv4
    sym => fsteps; ftactic =>
      apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
      refine v2HeapInv_dec (fun q c hq mx hmx => hFr0 q c hq mx (by fperm hmx))
        hInv4s hm4 fun _ HD1 mD1 hle4D1 _ hInvD1 hmD1 => ?_
      sym => fsteps; ftactic =>
        apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
        refine v2HeapInv_dec (fun q c hq mx hmx => hFr0 q c hq mx (by fperm hmx))
          hInvD1 hmD1 fun _ HD2 mD2 hleD12 _ hInvD2 hmD2 => ?_
        have hle0D2 := lkHeapLeOn_reach_trans hle0_4
          (lkHeapLeOn_reach_trans (hle4D1.anti fun _ hp => heapReach_mono_roots (fun q hq => by
            simp only [rcSupp, rcAdd1] at hq ⊢; split <;> omega) hp) hleD12)
        sym => fsteps; ftactic =>
          exact v2_di_oom_q hRsrc haL0 (by omega) (LkHeapLeOn.refl _ H0) hle0D2
            (fun _ _ _ h => h) hExtRefl hAddLive0 hEnv0 hAr0 hInvD2 hFr0
            (by dsimp only [F_sl0] at hmD2; fperm hmD2) hQ
  · rw [ite_eq_right hcv0] at hInv4
    -- `flags`, `lk_box`, `lk_induct_val_mk`, `lk_induct_val_finish`, `lk_cinfo_mk_induct`,
    -- `lk_v2_ind_add_const`, `lk_dec`!
    have hall4 := liveLpsIn_mono_on hle34 v2Step
      (TwoZoneReach.root (by
        simp only [rcSupp, rcAdd1]; by_cases h1 : all = cnF <;> simp [h1] <;> omega)) hallF3
    have hcn4 := liveLpsIn_mono_on hle34 v2Step
      (TwoZoneReach.root (by simp only [rcSupp, rcAdd1, ↓reduceIte]; omega)) hcnF3
    have hm4_fl := hm4; dsimp only [F_sl0] at hm4_fl; unfold v2DiSliceMem at hm4_fl
    sym => fsteps; ftactic =>
      apply wp_call_of_spec; apply hBox; dsimp only [vals, Arg.val, lkBoxSpec]
      sym => fsteps; ftactic =>
        clear hm4_fl
        apply wp_call_of_spec; apply hBox; dsimp only [vals, Arg.val, lkBoxSpec]
        sym => fsteps; ftactic =>
          apply wp_call_of_spec; apply hIndMk; dsimp only [vals, Arg.val]
          have hInv4_mk : v2HeapInv H4 (rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 (bagAdd
            envData0.bag R) cval) (lkBox nparams)) (lkBox nindices)) all) cnF) := by
            have h1 := v2_di_add_box_scalar nindices (v2_di_add_box_scalar nparams hInv4)
            have hEq : rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 (bagAdd envData0.bag R) all)
              cnF) cval) (lkBox nparams)) (lkBox nindices) =
              rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 (bagAdd envData0.bag R) cval) (lkBox
              nparams)) (lkBox nindices)) all) cnF := by
              funext q; simp only [rcAdd1]; split <;> split <;> split <;> split <;> split <;> omega
            exact hEq ▸ h1
          refine ⟨H4, ext0, bagAdd envData0.bag R, ⟨indNm, lps, origTyE⟩, nparams.toNat,
            nindices.toNat, [indNm], cnNms, envData0.mem (H0, ext0) envRaw ⋆ F_sl0, hInv4_mk,
            fun q c hq mx hmx => hFr0 q c hq mx (by dsimp only [F_sl0] at hmx; fperm hmx),
            hcvL hcv0, v2_di_liveNat_lkBox nparams (by omega),
            v2_di_liveNat_lkBox nindices (by omega), hall4, hcn4, by dsimp only [F_sl0]; fperm hm4,
            fun ival0 H5 m5 hle45 hInv5 hival0L hm5 => ?_⟩
          have hle05 := lkHeapLeOn_reach_trans hle0_4 hle45
          sym => fsteps; ftactic =>
            apply wp_call_of_spec; apply hBox; dsimp only [vals, Arg.val, lkBoxSpec]
            sym => fsteps; ftactic =>
              apply wp_call_of_spec; apply hIndFin; dsimp only [vals, Arg.val]
              have hInv5_f : v2HeapInv H5 (bagAdd (v2BagOfOptPtr ival0) (rcAdd1 (bagAdd
                envData0.bag R) (lkBox 0#64))) := by
                have h1 := v2_di_add_box_scalar 0#64 hInv5
                by_cases hi0 : ival0 = 0#64
                · subst hi0; rw [ite_eq_left rfl] at h1
                  have hEq : rcAdd1 (bagAdd envData0.bag R) (lkBox 0#64) =
                      bagAdd (v2BagOfOptPtr 0#64) (rcAdd1 (bagAdd envData0.bag R) (lkBox 0#64)) :=
                    by funext q; simp only [bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]; omega
                  exact hEq ▸ h1
                · rw [ite_eq_right hi0] at h1
                  have hEq : rcAdd1 (rcAdd1 (bagAdd envData0.bag R) ival0) (lkBox 0#64) =
                      bagAdd (v2BagOfOptPtr ival0) (rcAdd1 (bagAdd envData0.bag R) (lkBox 0#64)) :=
                    by funext q; simp only [rcAdd1, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hi0]
                       simp only [bagSingle]; split <;> split <;> omega
                  exact hEq ▸ h1
              refine ⟨H5, ext0, bagAdd envData0.bag R, 0, envData0.mem (H0, ext0) envRaw ⋆ F_sl0,
                (by by_cases hi0 : ival0 = 0#64; exact Or.inl hi0; exact Or.inr ⟨_, hival0L hi0⟩),
                hInv5_f, fun q c hq mx hmx => hFr0 q c hq mx (by
                  dsimp only [F_sl0] at hmx; fperm hmx),
                v2_di_liveNat_lkBox 0#64 (by decide), by dsimp only [F_sl0]; fperm hm5,
                fun ival H6 m6 hle56 hInv6 hivalL hm6 => ?_⟩
              have hle06 := lkHeapLeOn_reach_trans hle05 hle56
              by_cases hiv0 : ival = 0#64
              · subst hiv0; rw [ite_eq_left rfl] at hInv6
                sym => fsteps; ftactic =>
                  exact v2_di_oom_q hRsrc haL0 (by omega) (LkHeapLeOn.refl _ H0) hle06
                    (fun _ _ _ h => h) hExtRefl hAddLive0 hEnv0 hAr0 hInv6 hFr0
                    (by dsimp only [F_sl0] at hm6; fperm hm6) hQ
              · rw [ite_eq_right hiv0] at hInv6
                obtain ⟨iv6, hiv6⟩ := hivalL hiv0
                sym => fsteps; ftactic => {
  apply wp_call_of_spec; apply hCiInd; dsimp only [vals, Arg.val]
  refine ⟨H6, ext0, bagAdd envData0.bag R, iv6, envData0.mem (H0, ext0) envRaw ⋆ F_sl0, hInv6,
    fun q c hq mx hmx => hFr0 q c hq mx (by dsimp only [F_sl0] at hmx; fperm hmx),
    hiv6, by dsimp only [F_sl0]; fperm hm6, fun ici H7 m7 hle67 hInv7 hiciL hm7 => ?_⟩
  have hle07 := lkHeapLeOn_reach_trans hle06 hle67
  by_cases hici0 : ici = 0#64
  · subst hici0; rw [ite_eq_left rfl] at hInv7
    sym => fsteps; ftactic =>
      exact v2_di_oom_q hRsrc haL0 (by omega) (LkHeapLeOn.refl _ H0) hle07
        (fun _ _ _ h => h) hExtRefl hAddLive0 hEnv0 hAr0 hInv7 hFr0
        (by dsimp only [F_sl0] at hm7; fperm hm7) hQ
  · rw [ite_eq_right hici0] at hInv7
    -- `rc = lk_v2_ind_add_const(st, ici, st->ind_name); lk_dec(rt, ici);`
    have hle07_R : LkHeapLeOn (HeapReach H0 (rcSupp R)) H0 H7 :=
      hle07.anti fun _ hp => heapReach_mono_roots
        (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp
    have hInv7s : v2HeapInv H7 (bagAdd envData0.bag (rcAdd1 R ici)) := by
      have hEq : rcAdd1 (bagAdd envData0.bag R) ici = bagAdd envData0.bag (rcAdd1 R ici) := by
        funext q; simp only [rcAdd1, bagAdd]; split <;> omega
      exact hEq ▸ hInv7
    obtain ⟨hEnv7, hAr7, hm7'⟩ :=
      v2_di_env_mono hEnv0 hAr0 hle07 hInv7s (by dsimp only [F_sl0] at hm7; fperm hm7)
    have hm7_in := hm7'; unfold v2DiSliceMem at hm7_in
    sym => fsteps; ftactic =>
      clear hm7_in
      let F_ac := cell64 (st + 40#64) lparams ⋆ cell64 (st + 48#64) nparams ⋆
        cell64 (st + 64#64) indName ⋆ cell64 (st + 72#64) origTy ⋆ cell64 (st + 80#64) ctors ⋆
        cell64 (st + 88#64) nctors ⋆ cell (t := i32) (st + 140#64) isImp ⋆
        cell (t := i32) (st + 144#64) isK ⋆ cell (t := i32) (st + 148#64) hasPrj ⋆
        cell (t := i32) (st + 152#64) hasEta ⋆ cell (t := i32) (st + 156#64) hasLE ⋆
        cell (t := i32) (st + 160#64) isRec ⋆ cell64 (st + 216#64) nindices ⋆
        array64 (st + 1584#64) seenCtors ⋆ F
      apply wp_call_of_spec; apply hAddC; dsimp only [vals, Arg.val]
      refine ⟨rt, pool, envRaw, nAdd0, H7, ext0, rcAdd1 R ici, .inductInfo iv6, envData0, added0,
        F_ac, hrtNe, haL0, hEnv7, hAr7, (fun _ h => by cases h), hiciL hici0,
        TwoZoneReach.root (by simp only [rcSupp, rcAdd1, ↓reduceIte]; omega), hInv7s,
        v2EnvExtSplit_mono hSp0 (fun _ hq mx hmx => hq mx (by
          dsimp only [F_ac] at hmx; unfold v2DiSliceMem; fperm hmx)),
        by dsimp only [F_ac]; unfold v2DiSliceMem at hm7'; fperm hm7',
        fun rc1 nAdd1 added1 H8 ext8 envData8 m8 hsub78 hExtKeep8 hExtNew8
          hEnv8 hAr8 hInv8 hOk1 hErr1 hFr8 hm8 => ?_⟩
      -- `lk_dec(rt, ici)`
      have hInv8s : v2HeapInv H8 (rcAdd1 (bagAdd envData8.bag R) ici) := by
        have hEq : bagAdd envData8.bag (rcAdd1 R ici) = rcAdd1 (bagAdd envData8.bag R) ici := by
          funext q; simp only [rcAdd1, bagAdd]; split <;> omega
        exact hEq ▸ hInv8
      sym => fsteps; ftactic =>
        apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
        refine v2HeapInv_dec hFr8 hInv8s (by fperm hm8) fun _ H9 m9 hle89 _ hInv9 hm9 => ?_
        have hle09_R : LkHeapLeOn (HeapReach H0 (rcSupp R)) H0 H9 :=
          lkHeapLeOn_reach_trans hle07_R
            (lkHeapLeOn_reach_trans (v2_di_sub_leOn hsub78) (hle89.anti fun _ hp =>
              heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp))
        obtain ⟨hEnv9, hAr9, hm9'⟩ := v2_di_env_mono hEnv8 hAr8 hle89 hInv9
          (by dsimp only [F_ac] at hm9; unfold v2DiSliceMem; fperm hm9)
        have hFr9 : LkExtFramed ext8 (envData8.mem (H9, ext8) envRaw ⋆
            v2DiSliceMem st rt pool envRaw lparams nparams indName origTy ctors nctors
              isImp isK hasPrj hasEta hasLE isRec nindices nAdd1 added1 seenCtors F) :=
          fun q c hq mx hmx => hFr8 q c hq mx (by
            have h1 := sep_mono (fun _ => v2_pos_env_mem_mono (HA := H9) (HB := H8)) hmx
            dsimp only [F_ac]; unfold v2DiSliceMem at h1; fperm h1)
        by_cases hrc1 : rc1 = 0#32
        · subst hrc1
          obtain ⟨hnAddLt, rfl, rfl⟩ := hOk1 rfl
          -- 4. Ctor loop `while (lk_is_scalar(cs) == 0u)`!
          let added1 := added0.set nAdd0.toNat indName
          have haL1 : added1.length = 68 := by simp [added1, haL0]
          have hnAdd1 : (nAdd0 + 1#64).toNat = nAdd0.toNat + 1 := by
            rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by omega)]
          have hAddLive1 : ∀ k (_hk : k < (nAdd0 + 1#64).toNat) (hkl : k < added1.length),
              ∃ nm, LiveNameIn H9 (added1[k]'hkl) nm ∧ HeapReach H9 (rcSupp Rsrc) (added1[k]'hkl) :=
            by
              intro k hk hkl
              have hle09_s := v2_di_rsrc_le hRsrc hle09_R
              by_cases hke : k = nAdd0.toNat
              · subst hke; simp only [added1, List.getElem_set_self]
                exact ⟨indNm, liveNameIn_mono_on hle09_s v2Step hindNmR0 hindNm0,
                  v2RMono hle09_s hindNmR0⟩
              · rw [List.getElem_set_ne (by omega)]
                obtain ⟨nm, hnm0, hnmR0⟩ := hAddLive0 k (by omega) (by omega)
                exact ⟨nm, liveNameIn_mono_on hle09_s v2Step hnmR0 hnm0, v2RMono hle09_s hnmR0⟩
          have hctors9 : LkListRealizes H9 LkPersistMap.empty
              (LkConstructor.Realizes H9 LkPersistMap.empty) ctorList ctors :=
            lkListRealizes_monoOn hle09_R.to_lkHeapMonoOn v2Step
              (fun _ _ hp hc => by
                rcases hc with ⟨np, tp, hcc, hn, ht⟩
                exact ⟨np, tp, lkTwoZoneCtor_monoOn hle09_R.to_lkHeapMonoOn hp hcc,
                  liveNameIn_mono_on hle09_R v2Step (TwoZoneReach.step hp
                    (Or.inl ⟨0, [np, tp], [], hcc, by simp⟩)) hn,
                  liveExprIn_mono_on hle09_R v2Step (TwoZoneReach.step hp
                    (Or.inl ⟨0, [np, tp], [], hcc, by simp⟩)) ht⟩)
              (v2_di_reach_rsrc hRsrc hctorsR0) hctors0
          have hctorsR9 := UnivMpzBoundLeBase.heapReach_mono_leOn_sub v2Step
            (v2_di_rsrc_le hRsrc hle09_R) (fun _ h => TwoZoneReach.root h) _ hctorsR0
          have hm9_cs := hm9'; unfold v2DiSliceMem at hm9_cs
          sym => fsteps_nogrp; ftactic =>
            clear hm9_cs
            exact v2_di_stage4_wp (Lcn := Lcn) hInc hDec hCval hBox hAddC hScal
              hGet hCnm hCty hTag hCtorMk hCtorU hCiCtor hRsrc hrtNe hnpLe hncLe
              hnAddLe haL0 haL1 hnAdd1 hArAll hindNm0 hindNmR0 hlps0 hlpsR0
              hctors9 hctorsR9 hle09_R
              (fun q c hq => hExtKeep8 q c (Or.imp_right (fun hq' mF hmF => hq' mF (by
                dsimp only [F_ac] at hmF; unfold v2DiSliceMem; fperm hmF)) hq))
              hExtNew8 hAddLive1 hEnv9 hAr9 hInv9 hSp0 hFr9 hm9' hQ
        · obtain ⟨rfl, rfl⟩ := hErr1 hrc1
          sym => fsteps; ftactic =>
            exact hQ rc1 nAdd1 added1 H9 ext8 envData8 m9 haL0 (by omega) hle09_R
              (fun q c hq => hExtKeep8 q c (Or.imp_right (fun hq' mF hmF => hq' mF (by
                dsimp only [F_ac] at hmF; unfold v2DiSliceMem; fperm hmF)) hq))
              hExtNew8
              (fun k hk hkl => by
                obtain ⟨nm, hnm0, hnmR0⟩ := hAddLive0 k hk hkl
                exact ⟨nm, liveNameIn_mono_on (v2_di_rsrc_le hRsrc hle09_R) v2Step hnmR0 hnm0,
                  UnivMpzBoundLeBase.heapReach_mono_leOn_sub v2Step (v2_di_rsrc_le hRsrc hle09_R)
                    (fun _ h => TwoZoneReach.root h) _ hnmR0⟩)
              hEnv9 hAr9 hInv9 hFr9 hm9'
                }
        }

/-- Strengthened `lk_v2_ind_declare_ind_ctors` WP tracking `added'[k]` reachability
in `Rsrc ⊆ R`. -/
theorem lk_v2_ind_declare_ind_ctors_src_wp (Γ : Env)
    (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec)
    (hNil : Γ.Has "lk_list_nil" lkListNilSpec)
    (hCons : Γ.Has "lk_list_cons" (v2ListConsSpec LiveNameIn))
    (hCval : Γ.Has "lk_cval_mk" v2CvalMkSpec)
    (hBox : Γ.Has "lk_box" lkBoxSpec)
    (hIndMk : Γ.Has "lk_induct_val_mk" v2InductValMkSpec)
    (hIndFin : Γ.Has "lk_induct_val_finish" v2InductValFinishSpec)
    (hCiInd : Γ.Has "lk_cinfo_mk_induct"
      (v2CinfoMkSpec (fun H iv p => LkInductiveVal.Realizes H LkPersistMap.empty iv p)
        LkConstInfo.inductInfo))
    (hAddC : Γ.Has "lk_v2_ind_add_const" lkV2IndAddConstSpec)
    (hScal : Γ.Has "lk_is_scalar" lkIsScalarSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hCnm : Γ.Has "lk_ctor_decl_name" (lkFieldGetSpec 0))
    (hCty : Γ.Has "lk_ctor_decl_type" (lkFieldGetSpec 1))
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hCtorMk : Γ.Has "lk_ctor_val_mk" v2CtorValMkSpec)
    (hCtorU : Γ.Has "lk_ctor_val_set_unsafe" v2CtorValSetUnsafeSpec)
    (hCiCtor : Γ.Has "lk_cinfo_mk_ctor"
      (v2CinfoMkSpec (fun H cv p => LkConstructorVal.Realizes H LkPersistMap.empty cv p)
        LkConstInfo.ctorInfo)) :
    ∀ xs m Q, lkV2IndDeclareIndCtorsSpecRsrc xs m Q (fun _ _ _ _ => False) →
      Func.wp Γ lk_v2_ind_declare_ind_ctors.body xs m Q (fun _ _ _ _ => False) := by
  dsimp [lk_v2_ind_declare_ind_ctors]; rintro ⟨st, ⟨⟩⟩ m0 Q
    ⟨rt, pool, envRaw, lparams, nparams, indName, origTy, ctors, nctors,
      isImp, isK, hasPrj, hasEta, hasLE, isRec, nindices, nAdd0, added0, seenCtors,
      H0, ext0, R, Rsrc, envData0, lps, indNm, origTyE, ctorList, F,
      hrtNe, haL0, hsL0, hnpLe, hniLe, hncEq, hncLe, hnAddBud, hRsrc, hArityOk, hAddLive0,
        hSeenLive0,
      hlps0, hlpsR0, hindNm0, hindNmR0, horig0, horigR0, hctors0, hctorsR0,
      hEnv0, hAr0, hInv0, hSp0, hm0, hQ⟩
  unfold Func.wp lk_v2_ind_declare_ind_ctors_body
  let F_sl0 := v2DiSliceMem st rt pool envRaw lparams nparams indName origTy ctors nctors
    isImp isK hasPrj hasEta hasLE isRec nindices nAdd0 added0 seenCtors F
  have hFr0 : LkExtFramed ext0 (envData0.mem (H0, ext0) envRaw ⋆ F_sl0) :=
    v2EnvExtSplit_to_extFramed hSp0
  have hExtRefl : ∀ q c, ext0 q = some c → (envData0.es ≠ 0#64 ∧ q = envData0.es) ∨
      ((envData0.es ≠ 0#64 → q ≠ envData0.es) ∧ ext0 q = some c) := fun q c hq => by
    by_cases h : envData0.es ≠ 0#64 ∧ q = envData0.es
    · exact Or.inl h
    · exact Or.inr ⟨fun hne hqe => h ⟨hne, hqe⟩, hq⟩
  -- 1. `lk_inc(st->ind_name); all = lk_list_cons(rt, st->ind_name, lk_list_nil());`
  have hm0_1 : (cell64 st rt ⋆ cell64 (st + 64#64) indName ⋆
      (LkTwoZoneExtInv rt H0 LkPersistMap.empty ext0 ⋆ envData0.mem (H0, ext0) envRaw ⋆
       cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) envRaw ⋆ cell64 (st + 40#64) lparams ⋆
       cell64 (st + 48#64) nparams ⋆ cell64 (st + 72#64) origTy ⋆ cell64 (st + 80#64) ctors ⋆
       cell64 (st + 88#64) nctors ⋆ cell (t := i32) (st + 140#64) isImp ⋆
       cell (t := i32) (st + 144#64) isK ⋆ cell (t := i32) (st + 148#64) hasPrj ⋆
       cell (t := i32) (st + 152#64) hasEta ⋆ cell (t := i32) (st + 156#64) hasLE ⋆
       cell (t := i32) (st + 160#64) isRec ⋆ cell64 (st + 216#64) nindices ⋆
       cell64 (st + 256#64) nAdd0 ⋆ array64 (st + 1040#64) added0 ⋆
       array64 (st + 1584#64) seenCtors ⋆ F)) m0 := by
    unfold v2DiSliceMem at hm0; fperm hm0
  sym => fsteps; ftactic =>
    clear hm0_1
    apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
    refine v2HeapInv_inc hInv0 (v2_liveName_liveObj hindNm0)
      (Or.inr (Or.inr (heapReach_mono_roots (fun q hq => by
        simp only [rcSupp, bagAdd] at hq ⊢; omega) (v2_di_reach_rsrc hRsrc hindNmR0))))
      (by fperm hm0) fun m1 hsub01 hInv1 hm1 => ?_
    let H1 := LkHeapMap.incAtN H0 indName 1
    have hle01 : LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd envData0.bag R))) H0 H1 :=
      v2_di_sub_leOn hsub01
    have hindNm1 := liveNameIn_mono_on hle01 v2Step
      (heapReach_mono_roots (fun q hq => by
        simp only [rcSupp, bagAdd] at hq ⊢; omega) (v2_di_reach_rsrc hRsrc hindNmR0)) hindNm0
    have hm1_l : (cell64 (st + 64#64) indName ⋆
        (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext0 ⋆ envData0.mem (H0, ext0) envRaw ⋆
         cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) envRaw ⋆
         cell64 (st + 40#64) lparams ⋆ cell64 (st + 48#64) nparams ⋆ cell64 (st + 72#64) origTy ⋆
         cell64 (st + 80#64) ctors ⋆ cell64 (st + 88#64) nctors ⋆ cell (t :=
           i32) (st + 140#64) isImp ⋆
         cell (t := i32) (st + 144#64) isK ⋆ cell (t := i32) (st + 148#64) hasPrj ⋆
         cell (t := i32) (st + 152#64) hasEta ⋆ cell (t := i32) (st + 156#64) hasLE ⋆
         cell (t := i32) (st + 160#64) isRec ⋆ cell64 (st + 216#64) nindices ⋆
         cell64 (st + 256#64) nAdd0 ⋆ array64 (st + 1040#64) added0 ⋆
         array64 (st + 1584#64) seenCtors ⋆ F)) m1 := by
      unfold v2DiSliceMem at hm1; fperm hm1
    sym => fsteps; ftactic =>
      clear hm1_l
      apply wp_call_of_spec; apply hNil; dsimp only [vals, Arg.val, lkListNilSpec]
      sym => fsteps; ftactic =>
        apply wp_call_of_spec; apply hCons; dsimp only [vals, Arg.val]
        refine ⟨H1, ext0, bagAdd envData0.bag R, indNm, [], envData0.mem (H0, ext0) envRaw ⋆ F_sl0,
          v2HeapInv_add_scalar (s := 1#64) hInv1 (Or.inr (by decide)),
          fun q c hq mx hmx => hFr0 q c hq mx (by dsimp only [F_sl0] at hmx; fperm hmx),
          hindNm1, rfl, by dsimp only [F_sl0]; fperm hm1,
          fun all H2 m2 hle12 hInv2 hallL hm2 => ?_⟩
        have hle02 := lkHeapLeOn_reach_trans hle01 hle12
        have hle02_R : LkHeapLeOn (HeapReach H0 (rcSupp R)) H0 H2 :=
          hle02.anti fun p hp => heapReach_mono_roots (fun q hq => by
            simp only [rcSupp, bagAdd] at hq ⊢; omega) hp
        by_cases hall0 : all = 0#64
        · subst hall0; rw [ite_eq_left rfl] at hInv2
          obtain ⟨hEnv2, hAr2, hm2'⟩ := v2_di_env_mono hEnv0 hAr0 hle02 hInv2 (by
            dsimp only [F_sl0] at hm2; fperm hm2)
          sym => fsteps; ftactic =>
            exact hQ 15#32 nAdd0 added0 H2 ext0 envData0 m2 haL0 (by omega) hle02_R
              (fun _ _ _ h => h) hExtRefl
              (fun k hk hkl => by
                obtain ⟨nm, hnm0, hnmR0⟩ := hAddLive0 k hk hkl
                exact ⟨nm, liveNameIn_mono_on (v2_di_rsrc_le hRsrc hle02_R) v2Step hnmR0 hnm0,
                  UnivMpzBoundLeBase.heapReach_mono_leOn_sub v2Step (v2_di_rsrc_le hRsrc hle02_R)
                    (fun _ h => TwoZoneReach.root h) _ hnmR0⟩)
              hEnv2 hAr2 hInv2
              (fun q c hq mx hmx => hFr0 q c hq mx (by
                have h1 := sep_mono (fun _ => v2_pos_env_mem_mono (HA := H2) (HB :=
                  H0)) hmx; fperm h1))
              hm2'
        · rw [ite_eq_right hall0] at hInv2
          have hallLive2 : LiveLpsIn H2 all [indNm] := hallL hall0
          -- 2. `cn_list = lk_list_nil(); ci_idx = st->nctors; while (ci_idx > 0) { ... }`
          have hm2_nc : (cell64 (st + 88#64) nctors ⋆ (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext0
            ⋆
              envData0.mem (H0, ext0) envRaw ⋆ cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆
              cell64 (st + 16#64) envRaw ⋆ cell64 (st + 40#64) lparams ⋆
                cell64 (st + 48#64) nparams ⋆
              cell64 (st + 64#64) indName ⋆ cell64 (st + 72#64) origTy ⋆ cell64 (st + 80#64) ctors ⋆
              cell (t := i32) (st + 140#64) isImp ⋆ cell (t := i32) (st + 144#64) isK ⋆
              cell (t := i32) (st + 148#64) hasPrj ⋆ cell (t := i32) (st + 152#64) hasEta ⋆
              cell (t := i32) (st + 156#64) hasLE ⋆ cell (t := i32) (st + 160#64) isRec ⋆
              cell64 (st + 216#64) nindices ⋆ cell64 (st + 256#64) nAdd0 ⋆
              array64 (st + 1040#64) added0 ⋆ array64 (st + 1584#64) seenCtors ⋆ F)) m2 := by
            dsimp only [F_sl0] at hm2; unfold v2DiSliceMem at hm2; fperm hm2
          sym => fsteps; ftactic =>
            apply wp_call_of_spec; apply hNil; dsimp only [vals, Arg.val, lkListNilSpec]
            -- Loop building `cn_list` from `seen_ctors[nctors-1..0]`
            let invCn : (BitVec 64 × BitVec 64 × List LkName × LkHeapMap) → Mem 64 → Prop :=
              fun ⟨cnL, ciIdx, cnNms, HI⟩ mI =>
                ciIdx.toNat ≤ nctors.toNat ∧
                LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd envData0.bag R))) H0 HI ∧
                LiveLpsIn HI all [indNm] ∧ LiveLpsIn HI cnL cnNms ∧
                v2HeapInv HI (rcAdd1 (rcAdd1 (bagAdd envData0.bag R) all) cnL) ∧
                (LkTwoZoneExtInv rt HI LkPersistMap.empty ext0 ⋆ envData0.mem (H0, ext0) envRaw ⋆
                  F_sl0) mI
            sym => fsteps_nogrp; ftactic =>
            sym => fsteps_nogrp; ftactic =>
              clear hm2_nc
              refine wp_while_record (ts := [i64, i64])
                (α := BitVec 64 × BitVec 64 × List LkName × LkHeapMap)
                (fun s => (s.1, s.2.1, ())) (fun s => s.2.1.toNat) (fun _ => True) invCn emp
                (fun _L hL => hL (1#64, nctors, [], H2) m2 trivial (by
                  rw [sep_emp]
                  exact ⟨Nat.le_refl _, hle02, hallLive2, rfl,
                    v2HeapInv_add_scalar (s := 1#64) hInv2 (Or.inr (by decide)), by fperm hm2⟩))
                fun Lcn ⟨cnL, ciIdx, cnNms, HI⟩ mI _ hmI ihCn => ?_
              rw [sep_emp] at hmI
              rcases hmI with ⟨hciLe, hle0I, hallI, hcnI, hInvI, hmI⟩
              dsimp only [Blocks.get]
              by_cases hci0 : ciIdx = 0#64
              · subst hci0
                sym => fsteps_nogrp; ftactic =>
                  exact v2_di_stage3_wp (Lcn := Lcn) hInc hDec hCval hBox hIndMk hIndFin
                      hCiInd hAddC hScal hGet hCnm hCty hTag hCtorMk hCtorU hCiCtor hRsrc
                      hrtNe hnpLe hniLe (hncEq ▸ hncLe) haL0 (hncEq ▸ hnAddBud) hArityOk
                      hindNm0 hindNmR0 hlps0 hlpsR0 horig0 horigR0 hctors0 hctorsR0
                      hAddLive0 hEnv0 hAr0 hSp0 hExtRefl hle0I hallI hcnI hInvI hmI (fun rc na ad H'
                        e' ed' m' h1 h2 => hQ rc na ad H' e' ed' m' h1 (by rw [hncEq]; exact h2))
              · have hciPos : 0 < ciIdx.toNat :=
                  Nat.pos_of_ne_zero fun h => hci0 (BitVec.eq_of_toNat_eq (by simpa using h))
                have hgt0 : (0#64 : BitVec 64).ult ciIdx = true := by
                  simpa [BitVec.ult] using hciPos
                have hcm1 : (ciIdx - 1#64).toNat = ciIdx.toNat - 1 := by
                  rw [BitVec.toNat_sub_of_le (by simp [BitVec.le_def]; omega)]; simp
                have hcmLt : (ciIdx - 1#64).toNat < seenCtors.length := by omega
                have hIdxDiv : ((ciIdx - 1#64) * 8#64).toNat / 8 = (ciIdx - 1#64).toNat := by
                  rw [BitVec.toNat_mul, show (8#64 : BitVec 64).toNat = 8 from rfl,
                    Nat.mod_eq_of_lt (by omega)]; omega
                have hGetEq : seenCtors[((ciIdx - 1#64) * 8#64).toNat / 8]'(by omega) =
                    seenCtors[(ciIdx - 1#64).toNat]'hcmLt := by congr 1
                have hmI_s : (array64 (st + 1584#64) seenCtors ⋆
                    (LkTwoZoneExtInv rt HI LkPersistMap.empty ext0 ⋆ envData0.mem (H0,
                      ext0) envRaw ⋆
                     cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) envRaw ⋆
                     cell64 (st + 40#64) lparams ⋆ cell64 (st + 48#64) nparams ⋆
                       cell64 (st + 64#64) indName ⋆
                     cell64 (st + 72#64) origTy ⋆ cell64 (st + 80#64) ctors ⋆
                       cell64 (st + 88#64) nctors ⋆
                     cell (t := i32) (st + 140#64) isImp ⋆ cell (t := i32) (st + 144#64) isK ⋆
                     cell (t := i32) (st + 148#64) hasPrj ⋆ cell (t := i32) (st + 152#64) hasEta ⋆
                     cell (t := i32) (st + 156#64) hasLE ⋆ cell (t := i32) (st + 160#64) isRec ⋆
                     cell64 (st + 216#64) nindices ⋆ cell64 (st + 256#64) nAdd0 ⋆
                     array64 (st + 1040#64) added0 ⋆ F)) mI := by
                  dsimp only [F_sl0] at hmI; unfold v2DiSliceMem at hmI; fperm hmI
                have hmI_box : Unit → _ := fun () => hmI; clear hmI
                sym => fsteps; ftactic =>
                  clear hmI_s; have hmI := hmI_box ()
                  rw [hGetEq]
                  obtain ⟨snmV, hsnm0, hsnmR0⟩ := hSeenLive0 (ciIdx - 1#64).toNat (by omega) hcmLt
                  have hsnmI := liveNameIn_mono_on
                    (hle0I.anti fun p hp => heapReach_mono_roots (fun q hq => by
                      simp only [rcSupp, bagAdd] at hq ⊢; omega) hp)
                    v2Step hsnmR0 hsnm0
                  have hsnmRI : HeapReach HI (rcSupp (rcAdd1 (rcAdd1 (bagAdd envData0.bag R) all)
                    cnL))
                      (seenCtors[(ciIdx - 1#64).toNat]'hcmLt) :=
                    heapReach_mono_roots (fun q hq => by
                      simp only [rcSupp, rcAdd1, bagAdd] at hq ⊢; split <;> split <;> omega)
                      (UnivMpzBoundLeBase.heapReach_mono_leOn_sub v2Step
                        (hle0I.anti fun p hp => heapReach_mono_roots (fun q hq => by
                          simp only [rcSupp, bagAdd] at hq ⊢; omega) hp)
                        (fun _ h => TwoZoneReach.root h) _ hsnmR0)
                  apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
                  refine v2HeapInv_inc hInvI (v2_liveName_liveObj hsnmI) (Or.inr (Or.inr hsnmRI))
                    (by fperm hmI)
                    fun mI1 hsubI1 hInvI1 hmI1 => ?_
                  let HI1 := LkHeapMap.incAtN HI (seenCtors[(ciIdx - 1#64).toNat]'hcmLt) 1
                  have hleI1 : LkHeapLeOn (HeapReach HI (rcSupp (rcAdd1 (rcAdd1 (bagAdd envData0.bag
                    R) all) cnL))) HI HI1 := v2_di_sub_leOn hsubI1
                  have hInvI1s : v2HeapInv HI1 (rcAdd1 (rcAdd1 (rcAdd1 (bagAdd envData0.bag R) all)
                    (seenCtors[(ciIdx - 1#64).toNat]'hcmLt)) cnL) := by
                    have hEq : rcAdd1 (rcAdd1 (rcAdd1 (bagAdd envData0.bag R) all) cnL)
                      (seenCtors[(ciIdx - 1#64).toNat]'hcmLt) =
                      rcAdd1 (rcAdd1 (rcAdd1 (bagAdd envData0.bag R) all) (seenCtors[(ciIdx -
                      1#64).toNat]'hcmLt)) cnL := by
                      funext q; simp only [rcAdd1]; split <;> split <;> omega
                    exact hEq ▸ hInvI1
                  have hsnmI1 := liveNameIn_mono_on hleI1 v2Step hsnmRI hsnmI
                  have hcnI1 := liveLpsIn_mono_on hleI1 v2Step
                    (TwoZoneReach.root (by simp only [rcSupp, rcAdd1, ↓reduceIte]; omega)) hcnI
                  have hallI1 := liveLpsIn_mono_on hleI1 v2Step
                    (TwoZoneReach.root (by
                      simp only [rcSupp, rcAdd1]; split <;> (try split) <;> omega)) hallI
                  sym => fsteps; ftactic =>
                    apply wp_call_of_spec; apply hCons; dsimp only [vals, Arg.val]
                    refine ⟨HI1, ext0, rcAdd1 (bagAdd envData0.bag R) all, snmV, cnNms,
                      envData0.mem (H0, ext0) envRaw ⋆ F_sl0, hInvI1s,
                      fun q c hq mx hmx => hFr0 q c hq mx (by dsimp only [F_sl0] at hmx; fperm hmx),
                      hsnmI1, hcnI1, by dsimp only [F_sl0]; fperm hmI1,
                      fun node HI2 mI2 hle12 hInvI2 hnodeL hmI2 => ?_⟩
                    have hleI_2 : LkHeapLeOn (HeapReach HI (rcSupp (rcAdd1 (bagAdd envData0.bag R)
                      all))) HI HI2 :=
                      lkHeapLeOn_reach_trans
                        (hleI1.anti fun p hp => heapReach_mono_roots (fun q hq => by
                          simp only [rcSupp, rcAdd1] at hq ⊢; by_cases h1 : q =
                          all <;> by_cases h2 : q = cnL <;> simp_all <;> omega) hp)
                        hle12
                    have hle0I2 : LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd envData0.bag R))) H0
                      HI2 :=
                      lkHeapLeOn_reach_trans hle0I (hleI_2.anti fun p hp =>
                        heapReach_mono_roots (fun q hq => by
                          simp only [rcSupp, rcAdd1] at hq ⊢; split <;> omega) hp)
                    by_cases hn0 : node = 0#64
                    · subst hn0; rw [ite_eq_left rfl] at hInvI2
                      sym => fsteps; ftactic =>
                        apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                        refine v2HeapInv_dec
                          (fun q c hq mx hmx => hFr0 q c hq mx (by
                            dsimp only [F_sl0] at hmx; fperm hmx))
                          hInvI2 hmI2 fun _ HD mD hle2D _ hInvD hmD => ?_
                        have hle0D := lkHeapLeOn_reach_trans hle0I2 hle2D
                        have hle0D_R : LkHeapLeOn (HeapReach H0 (rcSupp R)) H0 HD :=
                          hle0D.anti fun p hp => heapReach_mono_roots (fun q hq => by
                          simp only [rcSupp, bagAdd] at hq ⊢; omega) hp
                        obtain ⟨hEnvD, hArD, hmD'⟩ := v2_di_env_mono hEnv0 hAr0 hle0D hInvD (by
                          dsimp only [F_sl0] at hmD; fperm hmD)
                        sym => fsteps; ftactic =>
                          exact hQ 15#32 nAdd0 added0 HD ext0 envData0 mD haL0 (by omega) hle0D_R
                            (fun _ _ _ h => h) hExtRefl
                            (fun k hk hkl => by
                              obtain ⟨nm, hnm0, hnmR0⟩ := hAddLive0 k hk hkl
                              exact ⟨nm, liveNameIn_mono_on (v2_di_rsrc_le hRsrc hle0D_R) v2Step
                                hnmR0 hnm0,
                                UnivMpzBoundLeBase.heapReach_mono_leOn_sub v2Step (v2_di_rsrc_le
                                  hRsrc hle0D_R) (fun _ h => TwoZoneReach.root h) _ hnmR0⟩)
                            hEnvD hArD hInvD
                            (fun q c hq mx hmx => hFr0 q c hq mx (by
                              have h1 := sep_mono (fun _ => v2_pos_env_mem_mono (HA := HD) (HB :=
                                H0)) hmx; fperm h1))
                            hmD'
                    · rw [ite_eq_right hn0] at hInvI2
                      have hallI2 := liveLpsIn_mono_on hle12 v2Step
                        (TwoZoneReach.root (by
                          simp only [rcSupp, rcAdd1, ↓reduceIte]; omega)) hallI1
                      sym => fsteps; ftactic =>
                        exact ihCn (node, ciIdx - 1#64, snmV :: cnNms, HI2) mI2
                          (by dsimp only; rw [hcm1]; omega) trivial
                          (by rw [sep_emp]; exact ⟨by rw [hcm1]; omega, hle0I2, hallI2, hnodeL hn0,
                            hInvI2, by fperm hmI2⟩)

/-- Original single-bag specialization (`Rsrc := R`) of `lk_v2_ind_declare_ind_ctors_src_wp`. -/
theorem lk_v2_ind_declare_ind_ctors_wp (Γ : Env)
    (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec)
    (hNil : Γ.Has "lk_list_nil" lkListNilSpec)
    (hCons : Γ.Has "lk_list_cons" (v2ListConsSpec LiveNameIn))
    (hCval : Γ.Has "lk_cval_mk" v2CvalMkSpec)
    (hBox : Γ.Has "lk_box" lkBoxSpec)
    (hIndMk : Γ.Has "lk_induct_val_mk" v2InductValMkSpec)
    (hIndFin : Γ.Has "lk_induct_val_finish" v2InductValFinishSpec)
    (hCiInd : Γ.Has "lk_cinfo_mk_induct"
      (v2CinfoMkSpec (fun H iv p => LkInductiveVal.Realizes H LkPersistMap.empty iv p)
        LkConstInfo.inductInfo))
    (hAddC : Γ.Has "lk_v2_ind_add_const" lkV2IndAddConstSpec)
    (hScal : Γ.Has "lk_is_scalar" lkIsScalarSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hCnm : Γ.Has "lk_ctor_decl_name" (lkFieldGetSpec 0))
    (hCty : Γ.Has "lk_ctor_decl_type" (lkFieldGetSpec 1))
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hCtorMk : Γ.Has "lk_ctor_val_mk" v2CtorValMkSpec)
    (hCtorU : Γ.Has "lk_ctor_val_set_unsafe" v2CtorValSetUnsafeSpec)
    (hCiCtor : Γ.Has "lk_cinfo_mk_ctor"
      (v2CinfoMkSpec (fun H cv p => LkConstructorVal.Realizes H LkPersistMap.empty cv p)
        LkConstInfo.ctorInfo)) :
    ∀ xs m Q, lkV2IndDeclareIndCtorsSpec xs m Q (fun _ _ _ _ => False) →
      Func.wp Γ lk_v2_ind_declare_ind_ctors.body xs m Q (fun _ _ _ _ => False) := by
  rintro ⟨st, ⟨⟩⟩ m0 Q
    ⟨rt, pool, envRaw, lparams, nparams, indName, origTy, ctors, nctors,
      isImp, isK, hasPrj, hasEta, hasLE, isRec, nindices, nAdd0, added0, seenCtors,
      H0, ext0, R, envData0, lps, indNm, origTyE, ctorList, F,
      h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
      h20, h21, h22, h23, h24, h25⟩
  exact lk_v2_ind_declare_ind_ctors_src_wp Γ hInc hDec hNil hCons hCval hBox hIndMk hIndFin
    hCiInd hAddC hScal hGet hCnm hCty hTag hCtorMk hCtorU hCiCtor (st, ()) m0 Q
    ⟨rt, pool, envRaw, lparams, nparams, indName, origTy, ctors, nctors,
      isImp, isK, hasPrj, hasEta, hasLE, isRec, nindices, nAdd0, added0, seenCtors,
      H0, ext0, R, R, envData0, lps, indNm, origTyE, ctorList, F,
      h1, h2, h3, h4, h5, h6, h7, h8, fun _ => Nat.le_refl _, h9, h10, h11, h12, h13, h14, h15,
      h16, h17, h18, h19, h20, h21, h22, h23, h24, h25⟩

end

#assert_std3 v2DiSliceMem
#assert_std3 v2_di_liveNat_lkBox
#assert_std3 v2_di_isTaggedScalar_lkBox
#assert_std3 v2_di_add_box_scalar
#assert_std3 lkV2IndDeclareIndCtorsSpecRsrc
#assert_std3 lkV2IndDeclareIndCtorsSpec
#assert_std3 lk_v2_ind_declare_ind_ctors_src_wp
#assert_std3 lk_v2_ind_declare_ind_ctors_wp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeDeclInd
