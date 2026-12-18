/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpRec
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpRec2
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInstBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInst
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpNv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Complete Heap-Indexed `Whnf`/`Nat`/`Proj`/`Recursor`/`Quot` Deep-WP Proofs (`UnivTcWhnfDeepWp`)

Architecture-free (`0` ISA imports, `0` `sorry`, `0` `axiom`, `0` `unsafe`, `0` `maxHeartbeats`,
`<= std3`, `#assert_std3` on 100% of public declarations) completion of ALL **`13`** non-`Infer`
fields of `EngineWpFullCic2.TcLowerDeepInv` indexed explicitly over `H : LkHeapMap`, caller RC map
`R : BitVec 64 → Nat`, scratch allocations `A : AllocMap`, and concrete `TcConcreteInvH` (with
`whnf_cache` mapped at `cfg.st + 88#64`, slab-slack `u64VecMem` framing, exact binder-peeling
`lkRecMajorInductName`, and **40** real compiled C0 specs discharged in `UnivTcWhnfDeepWpInst`):

1. **Field 13 (`induct_rec_deep_wp`, `leanTcInductiveReduceRecSpec`):**
   - Walks all 4 stages (`recInfo`/`indCi` lookup via exact `lkRecMajorInductName`, `rec_args`
     collection, K-reduction, `!is_prop` WHNF, `Nat`/`String` lit or structure-η, rule lookup,
     `major_args` collection, level instantiation with `lkExprLevelsReduced`/`lkExprLevelsDepthLt`/
     `getOffset < 2^63` guards, and 3-stage `lk_tc_mk_app_slice`) with exact `rcAdd1` RC accounting.
2. **Heap-Indexed 13-Field Bundle (`TcLowerDeepWhnfRecPartH`):**
   - `tcLowerDeepWhnfRecPartH_of_lower`: assembles all `13` fields from `TcEnvMetaPure`,
     `WhnfRecCicRules`, and `WhnfRecLowerExtH`.
   - `tcLowerDeepWhnfRecPartH_of_compiled`: instantiates `TcLowerDeepWhnfRecPartH` directly on
     `TcConcreteInvH` from `LkWhnfRecCompiledSpecs` (`40` real compiled C0 specs) + `WhnfRecAlgExt`
     (`21` remaining guarded algebraic/allocating externs).
   - `reduce_proj_core_exact_deep` & `reduce_nat_exact_deep`: exact caller-guard-free corollaries.
3. **7 Machine-Checked Obstruction Theorems:**
   - Proves why unguarded `reduce_{bin_nat_op,pow,shiftLeft,bin_nat_pred}`, `mk_nullary_cnstr`,
     `expand_eta_struct`, and unframed `quot_rec` cannot hold for real compiled C0 (with exact
     `v1 = 1#64 = lkBox 0` arithmetic `0 + 1 = 1 ≠ 0 ^ 1 = 0` and `0 + 1 = 1 ≠ 0 <<< 1 = 0`).
4. **Genuine Non-Empty-Heap Positive Non-Vacuity (`nonvacuity_tcLowerDeepWhnfRecPartH_compiled`):**
   - Wires `tcLowerDeepWhnfRecPartH_of_compiled` directly to `UnivTcWhnfDeepWpNv` (`c0MultiHeapMod`
     live heap with `.sort .zero` at `p1 ≠ 0#64`, `40/40` compiled C0 specs, positive `tag`/`get`/
     `inc`/`dec`/`u64VecAlloc`/`Free`, and fresh heap insertion `H1.insert p2` + worklist drop).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWp

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.LinkRec LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Core.Spec LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgInstantiate3
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Spec LeanQbe.T.Examples.LeanKernel.Spec.Cert
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpWhnf
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpRecursor
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullRec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpRec
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpRec2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInstBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInst
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpNv
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcWhnfDeepWp leaked arch imports: {arch.toList}"

local macro "wcall" hext:ident h:term : tactic =>
  `(tactic| (refine cCall_of_extSub $hext ($h) (by decide)))

private theorem reach_trans_sub {H : LkHeapMap} {R : BitVec 64 → Nat} {a b : BitVec 64}
    (ha : HeapReach H (rcSupp R) a) (hab : HeapReach H (fun p => p = a) b) :
    HeapReach H (rcSupp R) b :=
  heapReach_sub_of_closed (heapClosed_reach H (rcSupp R)) (fun p (h : p = a) => h ▸ ha) b hab

private theorem reach_of_add1 {H : LkHeapMap} {R : BitVec 64 → Nat} {x p : BitVec 64}
    (h : HeapReach H (rcSupp R) p) : HeapReach H (rcSupp (rcAdd1 R x)) p :=
  heapReach_mono_root (rcSupp_sub_add1 R x) p h

private theorem reach_add1_self {H : LkHeapMap} {R : BitVec 64 → Nat} (x : BitVec 64) :
    HeapReach H (rcSupp (rcAdd1 R x)) x :=
  TwoZoneReach.root (rcAdd1_self_pos R x)

private theorem reach_mono_leOn {H H' : LkHeapMap} {R : BitVec 64 → Nat} {p : BitVec 64}
    (hnd : LkHeapNoDanglingH H) (hR : ∀ q, rcSupp R q → LkLiveObjAtH H q)
    (hle : LkHeapLeOn (HeapReach H (rcSupp R)) H H') (hp : HeapReach H (rcSupp R) p) :
    HeapReach H' (rcSupp R) p :=
  heapReach_of_heapLeOn (liveFootprint_reach hnd hR) hle (fun _ h => TwoZoneReach.root h) p hp

private theorem liveExpr_step {H H' : LkHeapMap} {R : BitVec 64 → Nat} {p : BitVec 64} {e : LkExpr}
    (hle : LkHeapLeOn (HeapReach H (rcSupp R)) H H') (hp : HeapReach H (rcSupp R) p)
    (he : LiveExprIn H p e) : LiveExprIn H' p e :=
  liveExprIn_mono_on hle (heapClosed_reach H (rcSupp R)) hp he

private theorem liveCInfo_step {H H' : LkHeapMap} {R : BitVec 64 → Nat} {p : BitVec 64}
    {ci : LkConstInfo} (hle : LkHeapLeOn (HeapReach H (rcSupp R)) H H')
    (hp : HeapReach H (rcSupp R) p) (hci : LiveCInfoIn H p ci) : LiveCInfoIn H' p ci :=
  liveCInfoIn_mono_on hle (heapClosed_reach H (rcSupp R)) hp hci

private theorem liveRecVal_step {H H' : LkHeapMap} {R : BitVec 64 → Nat} {p : BitVec 64}
    {rv : LkRecursorVal} (hle : LkHeapLeOn (HeapReach H (rcSupp R)) H H')
    (hp : HeapReach H (rcSupp R) p) (hrv : LiveRecValIn H p rv) : LiveRecValIn H' p rv :=
  liveRecValIn_mono_on hle (heapClosed_reach H (rcSupp R)) hp hrv

private theorem liveInductVal_step {H H' : LkHeapMap} {R : BitVec 64 → Nat} {p : BitVec 64}
    {iv : LkInductiveVal} (hle : LkHeapLeOn (HeapReach H (rcSupp R)) H H')
    (hp : HeapReach H (rcSupp R) p) (hiv : LiveInductValIn H p iv) : LiveInductValIn H' p iv :=
  liveInductValIn_mono_on hle (heapClosed_reach H (rcSupp R)) hp hiv

private theorem rcAdd1_comm (R : BitVec 64 → Nat) (a b : BitVec 64) :
    rcAdd1 (rcAdd1 R a) b = rcAdd1 (rcAdd1 R b) a := by
  funext p; unfold rcAdd1; split <;> split <;> omega

private theorem bufA_comm (A : AllocMap) (d1 : BitVec 64) (c1 : Nat) (d2 : BitVec 64) (c2 : Nat)
    (h1 : d1 ≠ 0#64) (h2 : d2 ≠ 0#64) (hne : d1 ≠ d2) :
    bufA (bufA A d1 c1) d2 c2 = bufA (bufA A d2 c2) d1 c1 := by
  simp only [bufA, h1, h2, ↓reduceIte]
  funext p; by_cases hp1 : p = d1
  · subst hp1; simp [AllocMap.insert, hne]
  · by_cases hp2 : p = d2
    · subst hp2; simp [AllocMap.insert, Ne.symm hne]
    · simp [AllocMap.insert, hp1, hp2]

private theorem bufA_swap (A : AllocMap) (d1 : BitVec 64) (c1 : Nat) (d2 : BitVec 64) (c2 : Nat)
    (h1 : d1 ≠ 0#64) (hfresh2 : d2 ≠ 0#64 → (bufA A d1 c1) d2 = none) :
    bufA (bufA A d1 c1) d2 c2 = bufA (bufA A d2 c2) d1 c1 := by
  by_cases h2 : d2 = 0#64
  · simp [bufA, h2]
  · have hne : d1 ≠ d2 := fun heq => by
      subst heq; have := hfresh2 h2; simp [bufA, h1, AllocMap.insert] at this
    exact bufA_comm A d1 c1 d2 c2 h1 h2 hne

public section

/-! ## 1. Field 13: `induct_rec_deep_wp` (`leanTcInductiveReduceRecSpec`) -/

private theorem induct_rec_after_rhs_deep {cfg invH Γext Γc}
    (hr : WhnfRecCicRules cfg.env cfg.lkenv) (hl : WhnfRecLowerExtH cfg invH Γext)
    (hext : ExtSub Γext Γc)
    {H0 R A k Δ lps recVal recData recCapB recSz majData majCapB majSz majorIdx ruleNf major rhsRaw}
    {e' Aty Tmaj : VExpr} {F mK} {Q : Post tExpOE}
    {recNmN : LkName} {recUs : List LkLevel} {recUs' : List VLevel}
    {rv : LkRecursorVal} {iv : LkInductiveVal} {ruleV : LkRecursorRule}
    {recArgEs majArgEs : List LkExpr} {recPtrs majPtrs : List (BitVec 64)}
    {recArgVs majArgVs : List VExpr} {majUs' : List VLevel} {HK : LkHeapMap}
    (hwf : cfg.env.CtxWF lps.length Δ.toVCtx)
    (hnd0 : LkHeapNoDanglingH H0) (hR0 : ∀ p, rcSupp R p → LkLiveObjAtH H0 p)
    (hrecFind : cfg.lkenv.find? recNmN = some (.recInfo rv))
    (hindFind : cfg.lkenv.find? (lkRecMajorInductName rv) = some (.inductInfo iv))
    (hruleMem : ruleV ∈ rv.rules) (hlenUsEq : recUs.length = rv.toConstantVal.levelParams.length)
    (hrecLs : lkLevelsToVLevels lps recUs = some recUs')
    (hszRLt : recSz.toNat < 2 ^ 61) (hlenRE : recArgEs.length = recSz.toNat)
    (hlenRP : recPtrs.length = recSz.toNat) (hlenRV : recArgVs.length = recArgEs.length)
    (hlenME : majArgEs.length = majSz.toNat) (hlenMP : majPtrs.length = majSz.toNat)
    (hlenMV : majArgVs.length = majArgEs.length)
    (hdzM : majData = 0#64 → majSz = 0#64)
    (htrRecArgs : ∀ (i : Nat) (hi : i < recArgEs.length),
      TrExprS cfg.env cfg.lkenv lps Δ recArgEs[i] (recArgVs[i]'(hlenRV.symm ▸ hi)))
    (htrMajArgs : ∀ (i : Nat) (hi : i < majArgEs.length),
      TrExprS cfg.env cfg.lkenv lps Δ majArgEs[i] (majArgVs[i]'(hlenMV.symm ▸ hi)))
    (heEq : e' = VExpr.apps (.const (lkNameToVName recNmN) recUs') recArgVs)
    (heT : cfg.env.HasType lps.length Δ.toVCtx e' Aty)
    (hmajIdxEq : majorIdx.toNat = rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices)
    (hmajLt : majorIdx.toNat < recSz.toNat) (hrecDataNe : recData ≠ 0#64)
    (hmajV : majorIdx.toNat < recArgVs.length)
    (hnfLe : ruleNf.toNat ≤ majSz.toNat) (hnfEq : ruleNf.toNat = ruleV.nfields)
    (hdeqMaj : cfg.env.IsDefEq lps.length Δ.toVCtx (recArgVs[majorIdx.toNat]'hmajV)
      (VExpr.apps (.const (lkNameToVName ruleV.ctor) majUs') majArgVs) Tmaj)
    (hFr1 : LkExtFramed (bufA A recData recCapB) (bufF recData recCapB recPtrs F))
    (htokM : BufTok (bufA A recData recCapB) majData majCapB majPtrs)
    (hle0K : LkHeapLeOn (HeapReach H0 (rcSupp R)) H0 HK)
    (hFreeAll : ∀ (ok hv : Bool) (r : BitVec 64) (ec : BitVec 32) H' m',
      LkHeapLeOn (HeapReach H0 (rcSupp R)) H0 H' →
      ((ok = false ∨ hv = false) →
        (invH H' (rcAdd1 R major) (bufA (bufA A recData recCapB) majData majCapB) Δ lps k ⋆
          bufF majData majCapB majPtrs (bufF recData recCapB recPtrs F)) m') →
      (ok = true → hv = true →
        (invH H' (rcAdd1 (rcAdd1 R r) major) (bufA (bufA A recData recCapB) majData majCapB)
          Δ lps k ⋆ bufF majData majCapB majPtrs (bufF recData recCapB recPtrs F)) m' ∧
        ∃ r', denVOfH cfg.env cfg.lkenv lps H' Δ r r' ∧
          cfg.env.IsDefEq lps.length Δ.toVCtx e' r' Aty) →
      cCall0 Γc "lk_tc_u64_vec_free" t2 (cfg.rt, majData, ())
        (cDec Γc cfg.rt major (cCall0 Γc "lk_tc_u64_vec_free" t2 (cfg.rt, recData, ())
          (fun m'' => Q (ok, hv, r, ec, ()) m''))) m')
    (hrvK : LiveRecValIn HK recVal rv)
    (hdRhsK : LiveExprIn HK rhsRaw
      (ruleV.rhs.instantiateLParamsPure rv.toConstantVal.levelParams recUs))
    (hdenRecK : ∀ (i : Nat) (hi : i < recArgEs.length),
      LiveExprIn HK (recPtrs[i]'(hlenRP.trans hlenRE.symm ▸ hi)) recArgEs[i] ∧
      HeapReach HK (rcSupp R) (recPtrs[i]'(hlenRP.trans hlenRE.symm ▸ hi)))
    (hdenMajK : ∀ (i : Nat) (hi : i < majArgEs.length),
      LiveExprIn HK (majPtrs[i]'(hlenMP.trans hlenME.symm ▸ hi)) majArgEs[i] ∧
      HeapReach HK (rcSupp (rcAdd1 R major)) (majPtrs[i]'(hlenMP.trans hlenME.symm ▸ hi)))
    (hmK : (invH HK (rcAdd1 (rcAdd1 R major) rhsRaw)
      (bufA (bufA A recData recCapB) majData majCapB) Δ lps k ⋆
      bufF majData majCapB majPtrs (bufF recData recCapB recPtrs F)) mK) :
    recIndAfterRhs Γc cfg.rt cfg.tc recVal recData recSz majorIdx major majData majSz ruleNf
      rhsRaw Q mK := by
  let A2 := bufA (bufA A recData recCapB) majData majCapB
  let F2 := bufF majData majCapB majPtrs (bufF recData recCapB recPtrs F)
  let Fm := bufF majData majCapB majPtrs F
  have hFr2 : LkExtFramed A2 F2 := lkExtFramed_bufF hFr1 htokM
  have hA2sw : A2 = bufA (bufA A majData majCapB) recData recCapB :=
    bufA_swap A recData recCapB majData majCapB hrecDataNe fun hm0 => (htokM hm0).1
  have hFr2sw : LkExtFramed A2 (bufF recData recCapB recPtrs Fm) := by
    intro q c hqc m' hm'; exact hFr2 q c hqc m' (bufF_swap.mpr hm')
  dsimp only [recIndAfterRhs]
  wcall hext (hl.recValNparams_ok HK (rcAdd1 (rcAdd1 R major) rhsRaw) A2 Δ lps k recVal rv F2 mK _
    hmK hrvK fun npR hnpR => ?_)
  wcall hext (hl.natToU64Sat_ok HK (rcAdd1 (rcAdd1 R major) rhsRaw) A2 Δ lps k npR rv.numParams F2
    mK _ hmK hnpR fun np hnpSat => ?_)
  wcall hext (hl.recValNmotives_ok HK (rcAdd1 (rcAdd1 R major) rhsRaw) A2 Δ lps k recVal rv F2 mK _
    hmK hrvK fun nmR hnmR => ?_)
  wcall hext (hl.natToU64Sat_ok HK (rcAdd1 (rcAdd1 R major) rhsRaw) A2 Δ lps k nmR rv.numMotives F2
    mK _ hmK hnmR fun nm hnmSat => ?_)
  wcall hext (hl.recValNminors_ok HK (rcAdd1 (rcAdd1 R major) rhsRaw) A2 Δ lps k recVal rv F2 mK _
    hmK hrvK fun nmiR hnmiR => ?_)
  wcall hext (hl.natToU64Sat_ok HK (rcAdd1 (rcAdd1 R major) rhsRaw) A2 Δ lps k nmiR rv.numMinors F2
    mK _ hmK hnmiR fun nmi hnmiSat => ?_)
  have hnpEq : np.toNat = rv.numParams := hnpSat.2 (by omega)
  have hnmEq : nm.toNat = rv.numMotives := hnmSat.2 (by omega)
  have hnmiEq : nmi.toNat = rv.numMinors := hnmiSat.2 (by omega)
  have hpmmEq : (np + nm + nmi).toNat = rv.numParams + rv.numMotives + rv.numMinors := by
    have h12 : (np + nm).toNat = np.toNat + nm.toNat := bv64_add_toNat np nm (by omega)
    rw [bv64_add_toNat (np + nm) nmi (by omega), h12, hnpEq, hnmEq, hnmiEq]
  have hmKsw : (invH HK (rcAdd1 (rcAdd1 R major) rhsRaw) A2 Δ lps k ⋆
      bufF recData recCapB recPtrs Fm) mK :=
    sep_mono_r_local hmK fun _ h => bufF_swap.mp h
  have ⟨_, _, hndK, _, _, hRK⟩ := hl.inv_wf HK (rcAdd1 (rcAdd1 R major) rhsRaw) A2 Δ lps k F2 mK hmK
  have hRKMaj : ∀ p, rcSupp (rcAdd1 R major) p → LkLiveObjAtH HK p :=
    fun p hp => hRK p (rcSupp_sub_add1 _ rhsRaw p hp)
  have hRKBase : ∀ p, rcSupp R p → LkLiveObjAtH HK p :=
    fun p hp => hRKMaj p (rcSupp_sub_add1 R major p hp)
  wcall hext (hl.mkAppSlice_ok HK (rcAdd1 R major) A2 Δ lps k rhsRaw
    (ruleV.rhs.instantiateLParamsPure rv.toConstantVal.levelParams recUs)
    recData recCapB recPtrs recArgEs 0#64 (np + nm + nmi) Fm mK _ hFr2sw hmKsw
    (fun hd0 => absurd hd0 hrecDataNe) hdRhsK (hlenRP.trans hlenRE.symm)
    (fun i hi => (hdenRecK i hi).1) (by simp [hpmmEq]; omega) fun r1 H1 m1 hle1 hr10 hr11 => ?_)
  have hle01 : LkHeapLeOn (HeapReach H0 (rcSupp R)) H0 H1 :=
    lkHeapLeOn_reach_trans hnd0 hR0 hle0K (lkHeapLeOn_reach_weaken (rc_le_add1 R major) hle1)
  dsimp only; by_cases hr1Z : r1 = 0#64
  · rw [ite_eq_left hr1Z]
    have hm1 : (invH H1 (rcAdd1 R major) A2 Δ lps k ⋆ F2) m1 :=
      sep_mono_r_local (hr10 hr1Z) fun _ h => bufF_swap.mpr h
    refine wFailH hext hl hm1 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) fun ec H2 m2 hle2 hm2 => ?_
    wcall hext (hl.dec_one_ok H2 (rcAdd1 R major) A2 Δ lps k F2 m2 _ hm2 fun _ m3 hm3 =>
      hFreeAll false false 0#64 ec H2 m3 (lkHeapLeOn_reach_trans hnd0 hR0 hle01 hle2.to_on)
        (fun _ => hm3) fun hc => by cases hc)
  · rw [ite_eq_right hr1Z]
    obtain ⟨hm1sw, hdR1⟩ := hr11 hr1Z
    have hm1 : (invH H1 (rcAdd1 (rcAdd1 R major) r1) A2 Δ lps k ⋆ F2) m1 :=
      sep_mono_r_local hm1sw fun _ h => bufF_swap.mpr h
    wcall hext (hl.dec_one_ok H1 (rcAdd1 (rcAdd1 R major) r1) A2 Δ lps k F2 m1 _ hm1
      fun _ m2 hm2 => ?_)
    have hstart2 : (majSz - ruleNf).toNat = majArgEs.length - ruleV.nfields := by
      rw [bv64_sub_toNat majSz ruleNf hnfLe, hlenME, hnfEq]
    wcall hext (hl.mkAppSlice_ok H1 (rcAdd1 R major) A2 Δ lps k r1 _ majData majCapB majPtrs
      majArgEs (majSz - ruleNf) ruleNf (bufF recData recCapB recPtrs F) m2 _ hFr2 hm2
      (fun hd0 => List.eq_nil_of_length_eq_zero (by rw [hlenME, hdzM hd0]; rfl))
      hdR1 (hlenMP.trans hlenME.symm)
      (fun i hi => liveExpr_step hle1 (hdenMajK i hi).2 (hdenMajK i hi).1)
      (by rw [hstart2, hnfEq]; omega) fun r2 H2 m3 hle2 hr20 hr21 => ?_)
    have hleK2 : LkHeapLeOn (HeapReach HK (rcSupp (rcAdd1 R major))) HK H2 :=
      lkHeapLeOn_reach_trans hndK hRKMaj hle1 hle2
    have hle02 : LkHeapLeOn (HeapReach H0 (rcSupp R)) H0 H2 :=
      lkHeapLeOn_reach_trans hnd0 hR0 hle0K (lkHeapLeOn_reach_weaken (rc_le_add1 R major) hleK2)
    dsimp only; by_cases hr2Z : r2 = 0#64
    · rw [ite_eq_left hr2Z]
      refine wFailH hext hl (hr20 hr2Z) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
        fun ec H3 m4 hle3 hm4 => ?_
      wcall hext (hl.dec_one_ok H3 (rcAdd1 R major) A2 Δ lps k F2 m4 _ hm4 fun _ m5 hm5 =>
        hFreeAll false false 0#64 ec H3 m5 (lkHeapLeOn_reach_trans hnd0 hR0 hle02 hle3.to_on)
          (fun _ => hm5) fun hc => by cases hc)
    · rw [ite_eq_right hr2Z]
      obtain ⟨hm3, hdR2⟩ := hr21 hr2Z
      wcall hext (hl.dec_one_ok H2 (rcAdd1 (rcAdd1 R major) r2) A2 Δ lps k F2 m3 _ hm3
        fun _ m4 hm4 => ?_)
      have hmajV' : rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices < recArgVs.length :=
        hmajIdxEq ▸ hmajV
      have hdeqMaj' : cfg.env.IsDefEq lps.length Δ.toVCtx
          (recArgVs[rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices]'hmajV')
          (VExpr.apps (.const (lkNameToVName ruleV.ctor) majUs') majArgVs) Tmaj := by
        simpa only [hmajIdxEq] using hdeqMaj
      obtain ⟨rhs', htrRhs', hIota⟩ := hr.induct_iota_sound hwf hrecFind hindFind hruleMem hlenUsEq
        hrecLs hmajV' (by omega) (heEq ▸ heT) hdeqMaj'
      let r1E := lkMkAppSpine (ruleV.rhs.instantiateLParamsPure rv.toConstantVal.levelParams recUs)
        ((recArgEs.drop 0).take (np + nm + nmi).toNat)
      let r2E := lkMkAppSpine r1E ((majArgEs.drop (majSz - ruleNf).toNat).take ruleNf.toNat)
      have htrR1 : TrExprS cfg.env cfg.lkenv lps Δ r1E
          (VExpr.apps rhs' (recArgVs.take (rv.numParams + rv.numMotives + rv.numMinors))) := by
        simpa only [r1E, hpmmEq, List.drop_zero] using
          trExprS_mkAppSpine_slice hlenRV 0 (np + nm + nmi).toNat htrRhs' htrRecArgs
      have htrR2 : TrExprS cfg.env cfg.lkenv lps Δ r2E
          (VExpr.apps rhs' (recArgVs.take (rv.numParams + rv.numMotives + rv.numMinors) ++
            majArgVs.drop (majArgVs.length - ruleV.nfields))) := by
        rw [VExpr.apps_append]
        have htk : (majArgVs.drop (majSz - ruleNf).toNat).take ruleNf.toNat =
            majArgVs.drop (majArgVs.length - ruleV.nfields) := by
          rw [hstart2, hlenMV, hnfEq, List.take_of_length_le (by simp [hlenMV]; omega)]
        rw [← htk]
        exact trExprS_mkAppSpine_slice hlenMV (majSz - ruleNf).toNat ruleNf.toNat htrR1 htrMajArgs
      by_cases hextra : (majorIdx + 1#64).ult recSz = true
      · rw [ite_eq_left hextra]
        have hm1Eq : (majorIdx + 1#64).toNat = majorIdx.toNat + 1 :=
          bv64_add_toNat majorIdx 1#64 (by simp; omega)
        have hm1Lt : majorIdx.toNat + 1 < recSz.toNat := by
          have := (bv64_ult_iff (majorIdx + 1#64) recSz).mp hextra; rwa [hm1Eq] at this
        have hsub1 : (recSz - majorIdx).toNat = recSz.toNat - majorIdx.toNat :=
          bv64_sub_toNat recSz majorIdx (Nat.le_of_lt hmajLt)
        have hremEq : (recSz - majorIdx - 1#64).toNat = recSz.toNat - majorIdx.toNat - 1 := by
          rw [bv64_sub_toNat (recSz - majorIdx) 1#64 (by simp [hsub1]; omega), hsub1]; rfl
        have hm4sw : (invH H2 (rcAdd1 (rcAdd1 R major) r2) A2 Δ lps k ⋆
            bufF recData recCapB recPtrs Fm) m4 :=
          sep_mono_r_local hm4 fun _ h => bufF_swap.mp h
        wcall hext (hl.mkAppSlice_ok H2 (rcAdd1 R major) A2 Δ lps k r2 r2E recData recCapB recPtrs
          recArgEs (majorIdx + 1#64) (recSz - majorIdx - 1#64) Fm m4 _ hFr2sw hm4sw
          (fun hd0 => absurd hd0 hrecDataNe) hdR2 (hlenRP.trans hlenRE.symm)
          (fun i hi => liveExpr_step (lkHeapLeOn_reach_weaken (rc_le_add1 R major) hleK2)
            (hdenRecK i hi).2 (hdenRecK i hi).1)
          (by rw [hm1Eq, hremEq, hlenRE]; omega) fun r3 H3 m5 hle3 hr30 hr31 => ?_)
        have hle03 : LkHeapLeOn (HeapReach H0 (rcSupp R)) H0 H3 :=
          lkHeapLeOn_reach_trans hnd0 hR0 hle02 (lkHeapLeOn_reach_weaken (rc_le_add1 R major) hle3)
        dsimp only; by_cases hr3Z : r3 = 0#64
        · rw [ite_eq_left hr3Z]
          have hm5 : (invH H3 (rcAdd1 R major) A2 Δ lps k ⋆ F2) m5 :=
            sep_mono_r_local (hr30 hr3Z) fun _ h => bufF_swap.mpr h
          refine wFailH hext hl hm5 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
            fun ec H4 m6 hle4 hm6 => ?_
          wcall hext (hl.dec_one_ok H4 (rcAdd1 R major) A2 Δ lps k F2 m6 _ hm6 fun _ m7 hm7 =>
            hFreeAll false false 0#64 ec H4 m7 (lkHeapLeOn_reach_trans hnd0 hR0 hle03 hle4.to_on)
              (fun _ => hm7) fun hc => by cases hc)
        · rw [ite_eq_right hr3Z]
          obtain ⟨hm5sw, hdR3⟩ := hr31 hr3Z
          have hm5 : (invH H3 (rcAdd1 (rcAdd1 R major) r3) A2 Δ lps k ⋆ F2) m5 :=
            sep_mono_r_local hm5sw fun _ h => bufF_swap.mpr h
          wcall hext (hl.dec_one_ok H3 (rcAdd1 (rcAdd1 R major) r3) A2 Δ lps k F2 m5 _ hm5
            fun _ m6 hm6 => ?_)
          have hm6' : (invH H3 (rcAdd1 (rcAdd1 R r3) major) A2 Δ lps k ⋆ F2) m6 := by
            rw [rcAdd1_comm R major r3] at hm6; exact hm6
          refine hFreeAll true true r3 0#32 H3 m6 hle03
            (fun h => by rcases h with h | h <;> cases h) fun _ _ => ⟨hm6', ?_⟩
          have htk3 : (recArgVs.drop (majorIdx + 1#64).toNat).take
              (recSz - majorIdx - 1#64).toNat =
              recArgVs.drop (rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices + 1) := by
            rw [hm1Eq, hmajIdxEq, hremEq,
              List.take_of_length_le (by simp [hlenRV, hlenRE, hmajIdxEq]; omega)]
          have htrR3 : TrExprS cfg.env cfg.lkenv lps Δ
              (lkMkAppSpine r2E
                ((recArgEs.drop (majorIdx + 1#64).toNat).take (recSz - majorIdx - 1#64).toNat))
              (VExpr.apps rhs' (recArgVs.take (rv.numParams + rv.numMotives + rv.numMinors) ++
                majArgVs.drop (majArgVs.length - ruleV.nfields) ++
                recArgVs.drop (rv.numParams + rv.numMotives + rv.numMinors +
                  rv.numIndices + 1))) := by
            rw [VExpr.apps_append, ← htk3]
            exact trExprS_mkAppSpine_slice hlenRV (majorIdx + 1#64).toNat
              (recSz - majorIdx - 1#64).toNat htrR2 htrRecArgs
          exact ⟨_, ⟨_, hdR3, htrR3⟩, heEq.symm ▸ hIota⟩
      · rw [ite_eq_right hextra]
        have hge : recSz.toNat ≤ majorIdx.toNat + 1 := by
          have := (bv64_ult_false_iff (majorIdx + 1#64) recSz).mp
            (by cases h : (majorIdx + 1#64).ult recSz <;> simp_all)
          rwa [bv64_add_toNat majorIdx 1#64 (by simp; omega)] at this
        have hdropNil : recArgVs.drop (rv.numParams + rv.numMotives + rv.numMinors +
            rv.numIndices + 1) = [] := List.drop_eq_nil_of_le (by omega)
        rw [hdropNil, List.append_nil] at hIota
        have hm4' : (invH H2 (rcAdd1 (rcAdd1 R r2) major) A2 Δ lps k ⋆ F2) m4 := by
          rw [rcAdd1_comm R major r2] at hm4; exact hm4
        exact hFreeAll true true r2 0#32 H2 m4 hle02
          (fun h => by rcases h with h | h <;> cases h) fun _ _ =>
            ⟨hm4', _, ⟨_, hdR2, htrR2⟩, heEq.symm ▸ hIota⟩
  where
    sep_mono_r_local {P Q1 Q2 : Mem 64 → Prop} {m : Mem 64}
        (h : (P ⋆ Q1) m) (hq : ∀ m2, Q1 m2 → Q2 m2) : (P ⋆ Q2) m :=
      let ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp h; sep_iff.mpr ⟨m1, m2, hu, hd, h1, hq m2 h2⟩

private theorem induct_rec_after_norm_deep {cfg invH Γext Γc}
    (hmE : TcEnvMetaPure cfg.env cfg.lkenv) (hr : WhnfRecCicRules cfg.env cfg.lkenv)
    (hl : WhnfRecLowerExtH cfg invH Γext) (hext : ExtSub Γext Γc)
    {H0 R A k Δ lps recFn recInfo recVal recData recCapB recSz majorIdx major e' Aty Tmaj F mA}
    {Q : Post tExpOE} {recNmN : LkName} {recUs : List LkLevel} {recUs' : List VLevel}
    {rv : LkRecursorVal} {iv : LkInductiveVal} {HA : LkHeapMap}
    {recArgEs : List LkExpr} {recPtrs : List (BitVec 64)} {recArgVs : List VExpr} {maj' : VExpr}
    (hwf : cfg.env.CtxWF lps.length Δ.toVCtx)
    (hnd0 : LkHeapNoDanglingH H0) (hR0 : ∀ p, rcSupp R p → LkLiveObjAtH H0 p)
    (htokR : BufTok A recData recCapB recPtrs) (hFr : LkExtFramed A F)
    (hdRecFn0 : LiveExprIn H0 recFn (.const recNmN recUs))
    (hrRecFn0 : HeapReach H0 (rcSupp R) recFn)
    (hrecCi0 : LiveCInfoIn H0 recInfo (.recInfo rv)) (hrRecCi0 : HeapReach H0 (rcSupp R) recInfo)
    (hrecFind : cfg.lkenv.find? recNmN = some (.recInfo rv))
    (hrv0 : LiveRecValIn H0 recVal rv) (hrRv0 : HeapReach H0 (rcSupp R) recVal)
    (hindFind : cfg.lkenv.find? (lkRecMajorInductName rv) = some (.inductInfo iv))
    (hszRLt : recSz.toNat < 2 ^ 61) (hlenRE : recArgEs.length = recSz.toNat)
    (hlenRP : recPtrs.length = recSz.toNat) (hlenRV : recArgVs.length = recArgEs.length)
    (hdenRecArgs0 : ∀ (i : Nat) (hi : i < recSz.toNat),
      LiveExprIn H0 (recPtrs[i]'(hlenRP.symm ▸ hi)) (recArgEs[i]'(hlenRE.symm ▸ hi)) ∧
      HeapReach H0 (rcSupp R) (recPtrs[i]'(hlenRP.symm ▸ hi)))
    (htrRecArgs : ∀ (i : Nat) (hi : i < recArgEs.length),
      TrExprS cfg.env cfg.lkenv lps Δ recArgEs[i] (recArgVs[i]'(hlenRV.symm ▸ hi)))
    (hrecLs : lkLevelsToVLevels lps recUs = some recUs')
    (heEq : e' = VExpr.apps (.const (lkNameToVName recNmN) recUs') recArgVs)
    (heT : cfg.env.HasType lps.length Δ.toVCtx e' Aty)
    (hmajIdxEq : majorIdx.toNat = rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices)
    (hmajLt : majorIdx.toNat < recSz.toNat) (hrecDataNe : recData ≠ 0#64)
    (hmajV : majorIdx.toNat < recArgVs.length)
    (hle0A : LkHeapLeOn (HeapReach H0 (rcSupp R)) H0 HA)
    (hmA : (invH HA (rcAdd1 R major) (bufA A recData recCapB) Δ lps k ⋆
      bufF recData recCapB recPtrs F) mA)
    (hdMaj : denVOfH cfg.env cfg.lkenv lps HA Δ major maj')
    (hdeqMaj : cfg.env.IsDefEq lps.length Δ.toVCtx (recArgVs[majorIdx.toNat]'hmajV) maj' Tmaj)
    (hQ : OptDefEqQH cfg invH H0 R A k Δ lps e' Aty F Q) :
    recIndAfterNorm Γc cfg.rt cfg.tc recFn recInfo recVal recData recSz majorIdx major Q mA := by
  let A1 := bufA A recData recCapB
  let F1 := bufF recData recCapB recPtrs F
  have hFr1 : LkExtFramed A1 F1 := lkExtFramed_bufF hFr htokR
  have hFreeRec : ∀ (ok hv : Bool) (r : BitVec 64) (ec : BitVec 32) H' m',
      LkHeapLeOn (HeapReach H0 (rcSupp R)) H0 H' →
      ((ok = false ∨ hv = false) → (invH H' R A1 Δ lps k ⋆ F1) m') →
      (ok = true → hv = true → (invH H' (rcAdd1 R r) A1 Δ lps k ⋆ F1) m' ∧
        ∃ r', denVOfH cfg.env cfg.lkenv lps H' Δ r r' ∧
          cfg.env.IsDefEq lps.length Δ.toVCtx e' r' Aty) →
      cCall0 Γc "lk_tc_u64_vec_free" t2 (cfg.rt, recData, ())
        (fun m'' => Q (ok, hv, r, ec, ()) m'') m' := fun ok hv r ec H' m' hle' h0 h1 => by
    by_cases hok : ok = true ∧ hv = true
    · obtain ⟨rfl, rfl⟩ := hok; obtain ⟨hm', hres⟩ := h1 rfl rfl
      exact wVecFreeH hext hl htokR hm' fun m'' hm'' =>
        hQ true true r ec H' m'' hle' (fun h => by rcases h with h | h <;> cases h)
          fun _ _ => ⟨hm'', hres⟩
    · have hnot : ok = false ∨ hv = false := by cases ok <;> cases hv <;> simp_all
      exact wVecFreeH hext hl htokR (h0 hnot) fun m'' hm'' =>
        hQ ok hv r ec H' m'' hle' (fun _ => hm'') fun ho hh => absurd ⟨ho, hh⟩ hok
  obtain ⟨majE, hdMajE, htrMaj⟩ := hdMaj
  have hrvA : LiveRecValIn HA recVal rv := liveRecVal_step hle0A hrRv0 hrv0
  dsimp only [recIndAfterNorm]
  wcall hext (hl.getRecRuleFor_ok HA (rcAdd1 R major) A1 Δ lps k recVal rv major majE F1 mA _ hmA
    hrvA hdMajE fun rule HB mB hleAB hmB hrule => ?_)
  have hle0B : LkHeapLeOn (HeapReach H0 (rcSupp R)) H0 HB :=
    lkHeapLeOn_reach_trans hnd0 hR0 hle0A hleAB.to_on
  have hdMajB : LiveExprIn HB major majE := liveExprIn_mono hleAB hdMajE
  dsimp only; by_cases hru : rule = 0#64
  · rw [ite_eq_left hru]
    wcall hext (hl.dec_ok HB R A1 Δ lps k major F1 mB _ hFr1 hmB (liveExprIn_liveObjAtH hdMajB)
      fun _ HC mC hleBC hmC =>
        hFreeRec true false 0#64 0#32 HC mC (lkHeapLeOn_reach_trans hnd0 hR0 hle0B hleBC)
          (fun _ => hmC) fun _ hc => by cases hc)
  · rw [ite_eq_right hru]
    obtain ⟨ruleV, majUs, majArgs0, hruleR, hruleMem, hrRule, hmajSp0⟩ := hrule hru
    refine wCollectArgsH hext hl hmB hdMajB
      (fun mC hmC => by
        dsimp only [recIndAfterMajorArgs]; rw [ite_eq_left rfl]
        refine wFailH hext hl hmC (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) fun ec HC mD hleC hmD => ?_
        have hle0C : LkHeapLeOn (HeapReach H0 (rcSupp R)) H0 HC :=
          lkHeapLeOn_reach_trans hnd0 hR0 hle0B hleC.to_on
        wcall hext (hl.u64VecFree_ok HC (rcAdd1 R major) A1 Δ lps k 0#64 0 [] F1 mD _
          (fun h => absurd rfl h) (by simpa [bufA, bufF] using hmD) fun mE hmE => ?_)
        wcall hext (hl.dec_ok HC R A1 Δ lps k major F1 mE _ hFr1 hmE
          (liveExprIn_liveObjAtH (liveExprIn_mono hleC hdMajB)) fun _ HD mF hleD hmF =>
            hFreeRec false false 0#64 ec HD mF (lkHeapLeOn_reach_trans hnd0 hR0 hle0C hleD)
              (fun _ => hmF) fun hc => by cases hc))
      (fun majData majCapB majSz majHd majHdE majArgEs majPtrs mC hmh0 hdzM hszMLt htokM hspM hnaM
        hlenME hlenMP hdMH _ hdenMajArgs hbfM => ?_)
    dsimp only [recIndAfterMajorArgs]; rw [ite_eq_right hmh0]
    let A2 := bufA A1 majData majCapB
    let F2 := bufF majData majCapB majPtrs F1
    have hFr2 : LkExtFramed A2 F2 := lkExtFramed_bufF hFr1 htokM
    have hFreeAll : ∀ (ok hv : Bool) (r : BitVec 64) (ec : BitVec 32) H' m',
        LkHeapLeOn (HeapReach H0 (rcSupp R)) H0 H' →
        ((ok = false ∨ hv = false) → (invH H' (rcAdd1 R major) A2 Δ lps k ⋆ F2) m') →
        (ok = true → hv = true → (invH H' (rcAdd1 (rcAdd1 R r) major) A2 Δ lps k ⋆ F2) m' ∧
          ∃ r', denVOfH cfg.env cfg.lkenv lps H' Δ r r' ∧
            cfg.env.IsDefEq lps.length Δ.toVCtx e' r' Aty) →
        cCall0 Γc "lk_tc_u64_vec_free" t2 (cfg.rt, majData, ())
          (cDec Γc cfg.rt major (cCall0 Γc "lk_tc_u64_vec_free" t2 (cfg.rt, recData, ())
            (fun m'' => Q (ok, hv, r, ec, ()) m''))) m' := fun ok hv r ec H' m' hle' h0 h1 => by
      by_cases hok : ok = true ∧ hv = true
      · obtain ⟨rfl, rfl⟩ := hok; obtain ⟨hm', r', ⟨rE, hdr', htrR'⟩, hdeq'⟩ := h1 rfl rfl
        have ⟨_, _, hnd', _, _, hR'⟩ :=
          hl.inv_wf H' (rcAdd1 (rcAdd1 R r) major) A2 Δ lps k F2 m' hm'
        refine wVecFreeH hext hl htokM hm' fun m1' hm1' => ?_
        wcall hext (hl.dec_ok H' (rcAdd1 R r) A1 Δ lps k major F1 m1' _ hFr1 hm1'
          (hR' major (rcAdd1_self_pos _ major)) fun _ H2' m2' hle2' hm2' => ?_)
        have hle02' : LkHeapLeOn (HeapReach H0 (rcSupp R)) H0 H2' :=
          lkHeapLeOn_reach_trans hnd0 hR0 hle' (lkHeapLeOn_reach_weaken (rc_le_add1 R r) hle2')
        exact hFreeRec true true r ec H2' m2' hle02' (fun h => by rcases h with h | h <;> cases h)
          fun _ _ => ⟨hm2', r', ⟨rE, liveExpr_step hle2' (reach_add1_self r) hdr', htrR'⟩, hdeq'⟩
      · have hnot : ok = false ∨ hv = false := by cases ok <;> cases hv <;> simp_all
        have hm' := h0 hnot
        have ⟨_, _, _, _, _, hR'⟩ := hl.inv_wf H' (rcAdd1 R major) A2 Δ lps k F2 m' hm'
        refine wVecFreeH hext hl htokM hm' fun m1' hm1' => ?_
        wcall hext (hl.dec_ok H' R A1 Δ lps k major F1 m1' _ hFr1 hm1'
          (hR' major (rcAdd1_self_pos R major)) fun _ H2' m2' hle2' hm2' =>
            hFreeRec ok hv r ec H2' m2' (lkHeapLeOn_reach_trans hnd0 hR0 hle' hle2')
              (fun _ => hm2') fun ho hh => absurd ⟨ho, hh⟩ hok)
    have ⟨hmajH, _⟩ := lkMkAppSpine_inj (fun _ _ h => by cases h) hnaM (hmajSp0.symm.trans hspM)
    subst hmajH
    wcall hext (hl.recRuleNfields_ok HB (rcAdd1 R major) A2 Δ lps k rule ruleV F2 mC _ hbfM hruleR
      fun rfRaw hrf => ?_)
    wcall hext (hl.natToU64Sat_ok HB (rcAdd1 R major) A2 Δ lps k rfRaw ruleV.nfields F2 mC _
      hbfM hrf fun ruleNf hnfSat => ?_)
    dsimp only; by_cases hnfUlt : majSz.ult ruleNf = true
    · rw [ite_eq_left hnfUlt]
      exact hFreeAll true false 0#64 0#32 HB mC hle0B (fun _ => hbfM) fun _ hc => by cases hc
    · rw [ite_eq_right hnfUlt]
      have hnfLe : ruleNf.toNat ≤ majSz.toNat :=
        (bv64_ult_false_iff majSz ruleNf).mp (by cases h : majSz.ult ruleNf <;> simp_all)
      have hnfNe : ruleNf ≠ 0xFFFFFFFFFFFFFFFF#64 := fun h => by
        have : ruleNf.toNat = 2 ^ 64 - 1 := by rw [h]; rfl
        omega
      have hnfEq : ruleNf.toNat = ruleV.nfields := hnfSat.1 hnfNe
      have hdRecFnB : LiveExprIn HB recFn (.const recNmN recUs) :=
        liveExpr_step hle0B hrRecFn0 hdRecFn0
      have hrecCiB : LiveCInfoIn HB recInfo (.recInfo rv) := liveCInfo_step hle0B hrRecCi0 hrecCi0
      refine wGetConstLvlsH hext hl hbfM hdRecFnB fun recUsP hrecUsP _ _ => ?_
      wcall hext (hl.cinfoLparams_ok HB (rcAdd1 R major) A2 Δ lps k recInfo (.recInfo rv) F2 mC _
        hbfM hrecCiB fun recLpsP hrecLpsP _ => ?_)
      have ⟨Trec, hrecHdT⟩ := hasType_apps_head hmE hwf (heEq ▸ heT)
      have hUsLenEq : recUs.length = rv.toConstantVal.levelParams.length :=
        hr.rec_us_len_eq hrecFind hrecLs hrecHdT
      have hLpsLenLt : rv.toConstantVal.levelParams.length < 2 ^ 64 :=
        hr.rec_lparams_len_lt hrecFind
      have hUsLenLt : recUs.length < 2 ^ 64 := hUsLenEq ▸ hLpsLenLt
      wcall hext (hl.listLength_ok HB (rcAdd1 R major) A2 Δ lps k recUsP F2 mC _ hbfM
        (Or.inr ⟨recUs, hrecUsP, hUsLenLt⟩) fun usLen _ husLen => ?_)
      wcall hext (hl.listLength_ok HB (rcAdd1 R major) A2 Δ lps k recLpsP F2 mC _ hbfM
        (Or.inl ⟨rv.toConstantVal.levelParams, hrecLpsP, hLpsLenLt⟩) fun lpsLen hlpsLen _ => ?_)
      dsimp only; by_cases hlenNe : usLen ≠ lpsLen
      · rw [ite_eq_left hlenNe]
        exact hFreeAll true false 0#64 0#32 HB mC hle0B (fun _ => hbfM) fun _ hc => by cases hc
      · rw [ite_eq_right hlenNe]
        obtain ⟨R1, _, R3, _, h1, _, h3, _⟩ := hl.inv_ptrs HB (rcAdd1 R major) A2 Δ lps k F2 mC hbfM
        refine ⟨cfg.st, R1, h1, cfg.pool, R3, h3, ?_⟩
        wcall hext (hl.recRuleRhs_ok HB (rcAdd1 R major) A2 Δ lps k rule ruleV F2 mC _ hbfM hruleR
          fun ruleRhs hruleRhs _ => ?_)
        have hOffsLt : ∀ v ∈ recUs, v.getOffset < 2 ^ 63 := by
          rcases hdRecFnB with ⟨_, _, _, _, _, hdb⟩
          exact fun v hv => lkLevel_depthBounded_getOffset_lt (hdb v hv)
        wcall hext (hl.exprInstLparams_ok HB (rcAdd1 R major) A2 Δ lps k ruleRhs ruleV.rhs recLpsP
          rv.toConstantVal.levelParams recUsP recUs F2 mC _ hbfM hruleRhs hrecLpsP hrecUsP
          (hr.rec_rule_rhs_reduced hrecFind hruleMem)
          (lkExpr_bVarRangeBounded_levelsDepthLt (liveExprIn_bvarBounded hruleRhs)) hOffsLt
          fun rhsRaw HK mK hleBK hrhs0 hrhs1 => ?_)
        have hle0K : LkHeapLeOn (HeapReach H0 (rcSupp R)) H0 HK :=
          lkHeapLeOn_reach_trans hnd0 hR0 hle0B (lkHeapLeOn_reach_weaken (rc_le_add1 R major) hleBK)
        refine wAdoptExprH hext hl hrhs0
          (fun ec H' m' hle' hm' =>
            hFreeAll false false 0#64 ec H' m' (lkHeapLeOn_reach_trans hnd0 hR0 hle0K hle'.to_on)
              (fun _ => hm') fun hc => by cases hc)
          (fun hrhsNe0 => ?_)
        obtain ⟨hmK, hdRhsK⟩ := hrhs1 hrhsNe0
        obtain ⟨majHd', majArgVs, hlenMV, htrMajHd, htrMajArgs, hmajEq⟩ :=
          trExprS_mkAppSpine_inv (hspM ▸ htrMaj)
        cases htrMajHd with
        | const _ =>
          rename_i majUs'
          have ⟨_, _, hndB, _, _, hRB⟩ := hl.inv_wf HB (rcAdd1 R major) A2 Δ lps k F2 mC hbfM
          exact induct_rec_after_rhs_deep hr hl hext hwf hnd0 hR0 hrecFind hindFind hruleMem
            hUsLenEq hrecLs hszRLt hlenRE hlenRP hlenRV hlenME hlenMP hlenMV hdzM htrRecArgs
            htrMajArgs heEq heT hmajIdxEq hmajLt hrecDataNe hmajV hnfLe hnfEq
            (by simpa only [hmajEq] using hdeqMaj) hFr1 htokM hle0K hFreeAll
            (liveRecVal_step hle0K hrRv0 hrv0) hdRhsK
            (fun i hi =>
              ⟨liveExpr_step hle0K (hdenRecArgs0 i (hlenRE ▸ hi)).2
                (hdenRecArgs0 i (hlenRE ▸ hi)).1,
               reach_mono_leOn hnd0 hR0 hle0K (hdenRecArgs0 i (hlenRE ▸ hi)).2⟩)
            (fun i hi =>
              have hrMajI : HeapReach HB (rcSupp (rcAdd1 R major))
                  (majPtrs[i]'(hlenMP.trans hlenME.symm ▸ hi)) :=
                reach_trans_sub (reach_add1_self major) (hdenMajArgs i (hlenME ▸ hi)).2
              ⟨liveExpr_step hleBK hrMajI (hdenMajArgs i (hlenME ▸ hi)).1,
               reach_mono_leOn hndB hRB hleBK hrMajI⟩)
            hmK

private theorem induct_rec_after_whnf_deep {cfg invH Γext Γc}
    (hl : WhnfRecLowerExtH cfg invH Γext) (hext : ExtSub Γext Γc)
    {H0 R A k Δ lps recFn recInfo recVal inductVal recData recCapB recSz majorIdx flags major}
    {iv : LkInductiveVal} {recPtrs : List (BitVec 64)} {e' Aty maj0' maj' Tmaj : VExpr}
    {F mW} {Q : Post tExpOE} {HW : LkHeapMap}
    (hnd0 : LkHeapNoDanglingH H0) (hR0 : ∀ p, rcSupp R p → LkLiveObjAtH H0 p)
    (htokR : BufTok A recData recCapB recPtrs) (hFr : LkExtFramed A F)
    (hiv0 : LiveInductValIn H0 inductVal iv) (hriv0 : HeapReach H0 (rcSupp R) inductVal)
    (hindFind' : cfg.lkenv.find? iv.toConstantVal.name = some (.inductInfo iv))
    (hWhnf : LkWhnfOkH cfg invH Γc k Δ lps) (hWhnfC : LkWhnfCoreOkH cfg invH Γc k Δ lps)
    (hToStruct : ToCnstrWhenStructOkH cfg invH Γc k Δ lps)
    (hQ : OptDefEqQH cfg invH H0 R A k Δ lps e' Aty F Q)
    (hAfterNorm : ∀ maj1 maj1' HA mA, LkHeapLeOn (HeapReach H0 (rcSupp R)) H0 HA →
      (invH HA (rcAdd1 R maj1) (bufA A recData recCapB) Δ lps k ⋆
        bufF recData recCapB recPtrs F) mA →
      denVOfH cfg.env cfg.lkenv lps HA Δ maj1 maj1' →
      cfg.env.IsDefEq lps.length Δ.toVCtx maj0' maj1' Tmaj →
      recIndAfterNorm Γc cfg.rt cfg.tc recFn recInfo recVal recData recSz majorIdx maj1 Q mA)
    (hle0W : LkHeapLeOn (HeapReach H0 (rcSupp R)) H0 HW)
    (hmW : (invH HW (rcAdd1 R major) (bufA A recData recCapB) Δ lps k ⋆
      bufF recData recCapB recPtrs F) mW)
    (hdMaj : denVOfH cfg.env cfg.lkenv lps HW Δ major maj')
    (hdeqMaj : cfg.env.IsDefEq lps.length Δ.toVCtx maj0' maj' Tmaj) :
    recIndAfterWhnf Γc cfg.rt cfg.tc recFn recInfo recVal inductVal recData recSz majorIdx flags
      major Q mW := by
  let A1 := bufA A recData recCapB
  let F1 := bufF recData recCapB recPtrs F
  have hFr1 : LkExtFramed A1 F1 := lkExtFramed_bufF hFr htokR
  have hFreeMaj : ∀ ec H' m', LkHeapLeOn (HeapReach H0 (rcSupp R)) H0 H' →
      (invH H' (rcAdd1 R major) A1 Δ lps k ⋆ F1) m' →
      cDec Γc cfg.rt major (cCall0 Γc "lk_tc_u64_vec_free" t2 (cfg.rt, recData, ())
        (fun m'' => Q (false, false, 0#64, ec, ()) m'')) m' := fun ec H' m' hle' hm' => by
    have ⟨_, _, _, _, _, hR'⟩ := hl.inv_wf H' (rcAdd1 R major) A1 Δ lps k F1 m' hm'
    wcall hext (hl.dec_ok H' R A1 Δ lps k major F1 m' _ hFr1 hm'
      (hR' major (rcAdd1_self_pos R major)) fun _ H2' m2' hle2' hm2' =>
        wVecFreeH hext hl htokR hm2' fun m3' hm3' =>
          hQ false false 0#64 ec H2' m3' (lkHeapLeOn_reach_trans hnd0 hR0 hle' hle2')
            (fun _ => hm3') fun hc => by cases hc)
  obtain ⟨majE, hdMajE, htrMaj⟩ := hdMaj
  dsimp only [recIndAfterWhnf]
  refine wTagExprH hext hl hmW hdMajE fun mt _ _ h9 => ?_
  by_cases hmt : mt = 9#32
  · rw [ite_eq_left hmt]
    obtain ⟨l, rfl⟩ := h9 hmt
    refine wGetLitH hext hl hmW hdMajE fun lv hlv _ => ?_
    refine wTagLitH hext hl hmW hlv fun lt _ _ => ?_
    by_cases hlt0 : lt = 0#32
    · rw [ite_eq_left hlt0]
      obtain ⟨R1, _, R3, _, h1, _, h3, _⟩ := hl.inv_ptrs HW (rcAdd1 R major) A1 Δ lps k F1 mW hmW
      refine ⟨cfg.st, R1, h1, cfg.pool, R3, h3, ?_⟩
      wcall hext (hl.natLitToCtor_ok HW (rcAdd1 R major) A1 Δ lps k major (.lit l) F1 mW _ hmW
        hdMajE fun ncRaw H1 m1 hle1 hnc0 hnc1 => ?_)
      have hle01 : LkHeapLeOn (HeapReach H0 (rcSupp R)) H0 H1 :=
        lkHeapLeOn_reach_trans hnd0 hR0 hle0W (lkHeapLeOn_reach_weaken (rc_le_add1 R major) hle1)
      refine wAdoptExprH hext hl hnc0
        (fun ec H2 m2 hle2 hm2 =>
          hFreeMaj ec H2 m2 (lkHeapLeOn_reach_trans hnd0 hR0 hle01 hle2.to_on) hm2)
        (fun hncNe0 => ?_)
      obtain ⟨hm1, hncPost⟩ := hnc1 hncNe0
      obtain ⟨nc', ⟨ncE, hdNc1, htrNc⟩, hdeqNc⟩ := hncPost maj' Tmaj htrMaj hdeqMaj.refl_r
      have hm1' : (invH H1 (rcAdd1 (rcAdd1 R ncRaw) major) A1 Δ lps k ⋆ F1) m1 := by
        rw [rcAdd1_comm R major ncRaw] at hm1; exact hm1
      have ⟨_, _, _, _, _, hR1⟩ :=
        hl.inv_wf H1 (rcAdd1 (rcAdd1 R ncRaw) major) A1 Δ lps k F1 m1 hm1'
      wcall hext (hl.dec_ok H1 (rcAdd1 R ncRaw) A1 Δ lps k major F1 m1 _ hFr1 hm1'
        (hR1 major (rcAdd1_self_pos _ major)) fun _ H2 m2 hle2 hm2 => ?_)
      have hle02 : LkHeapLeOn (HeapReach H0 (rcSupp R)) H0 H2 :=
        lkHeapLeOn_reach_trans hnd0 hR0 hle01 (lkHeapLeOn_reach_weaken (rc_le_add1 R ncRaw) hle2)
      have hdNc2 : LiveExprIn H2 ncRaw ncE := liveExpr_step hle2 (reach_add1_self ncRaw) hdNc1
      wcall hext (hl.dec_one_ok H2 (rcAdd1 R ncRaw) A1 Δ lps k F1 m2 _ hm2 fun _ m3 hm3 =>
        hAfterNorm ncRaw nc' H2 m3 hle02 hm3 ⟨ncE, hdNc2, htrNc⟩ (.trans hdeqMaj hdeqNc))
    · rw [ite_eq_right hlt0]
      wcall hext (hl.strLitToCtor_ok HW (rcAdd1 R major) A1 Δ lps k major (.lit l) F1 mW _ hmW
        hdMajE fun scRaw H1 m1 hle1 hsc0 hsc1 => ?_)
      have hle01 : LkHeapLeOn (HeapReach H0 (rcSupp R)) H0 H1 :=
        lkHeapLeOn_reach_trans hnd0 hR0 hle0W (lkHeapLeOn_reach_weaken (rc_le_add1 R major) hle1)
      refine wAdoptExprH hext hl hsc0
        (fun ec H2 m2 hle2 hm2 =>
          hFreeMaj ec H2 m2 (lkHeapLeOn_reach_trans hnd0 hR0 hle01 hle2.to_on) hm2)
        (fun hscNe0 => ?_)
      obtain ⟨hm1, hscPost⟩ := hsc1 hscNe0
      obtain ⟨sc', hdSc', hdeqSc⟩ := hscPost maj' Tmaj htrMaj hdeqMaj.refl_r
      refine wRecWhnfMajorH hext hl hFr1 hm1
        (fun hm' => hWhnf hFr1 hm' hdSc' (reach_add1_self scRaw) hdeqSc.refl_r)
        (fun hm' => hWhnfC hFr1 hm' hdSc' (reach_add1_self scRaw) hdeqSc.refl_r)
        (fun ec H2 m2 hle2 hm2 => by
          have hle02 : LkHeapLeOn (HeapReach H0 (rcSupp R)) H0 H2 :=
            lkHeapLeOn_reach_trans hnd0 hR0 hle01
              (lkHeapLeOn_reach_weaken (fun p => Nat.le_trans (rc_le_add1 R major p)
                (rc_le_add1 _ scRaw p)) hle2)
          have ⟨_, _, _, _, _, hR2⟩ :=
            hl.inv_wf H2 (rcAdd1 (rcAdd1 R major) scRaw) A1 Δ lps k F1 m2 hm2
          wcall hext (hl.dec_ok H2 (rcAdd1 R major) A1 Δ lps k scRaw F1 m2 _ hFr1 hm2
            (hR2 scRaw (rcAdd1_self_pos _ scRaw)) fun _ H3 m3 hle3 hm3 =>
              hFreeMaj ec H3 m3
                (lkHeapLeOn_reach_trans hnd0 hR0 hle02
                  (lkHeapLeOn_reach_weaken (rc_le_add1 R major) hle3))
                hm3))
        (fun wsc wsc' H2 m2 hle2 hm2 ⟨wscE, hdWsc2, htrWsc⟩ hdeqWsc => by
          have hle02 : LkHeapLeOn (HeapReach H0 (rcSupp R)) H0 H2 :=
            lkHeapLeOn_reach_trans hnd0 hR0 hle01
              (lkHeapLeOn_reach_weaken (fun p => Nat.le_trans (rc_le_add1 R major p)
                (rc_le_add1 _ scRaw p)) hle2)
          have hm2' :
              (invH H2 (rcAdd1 (rcAdd1 (rcAdd1 R wsc) scRaw) major) A1 Δ lps k ⋆ F1) m2 := by
            rw [rcAdd1_comm _ scRaw wsc, rcAdd1_comm R major wsc, rcAdd1_comm _ major scRaw] at hm2
            exact hm2
          have ⟨_, _, _, _, _, hR2⟩ :=
            hl.inv_wf H2 (rcAdd1 (rcAdd1 (rcAdd1 R wsc) scRaw) major) A1 Δ lps k F1 m2 hm2'
          wcall hext (hl.dec_ok H2 (rcAdd1 (rcAdd1 R wsc) scRaw) A1 Δ lps k major F1 m2 _ hFr1 hm2'
            (hR2 major (rcAdd1_self_pos _ major)) fun _ H3 m3 hle3 hm3 => ?_)
          have hle03 : LkHeapLeOn (HeapReach H0 (rcSupp R)) H0 H3 :=
            lkHeapLeOn_reach_trans hnd0 hR0 hle02
              (lkHeapLeOn_reach_weaken (fun p => Nat.le_trans (rc_le_add1 R wsc p)
                (rc_le_add1 _ scRaw p)) hle3)
          have hdWsc3 : LiveExprIn H3 wsc wscE :=
            liveExpr_step hle3 (reach_of_add1 (reach_add1_self wsc)) hdWsc2
          have ⟨_, _, _, _, _, hR3⟩ :=
            hl.inv_wf H3 (rcAdd1 (rcAdd1 R wsc) scRaw) A1 Δ lps k F1 m3 hm3
          wcall hext (hl.dec_one_ok H3 (rcAdd1 (rcAdd1 R wsc) scRaw) A1 Δ lps k F1 m3 _ hm3
            fun _ m4 hm4 => ?_)
          wcall hext (hl.dec_ok H3 (rcAdd1 R wsc) A1 Δ lps k scRaw F1 m4 _ hFr1 hm4
            (hR3 scRaw (rcAdd1_self_pos _ scRaw)) fun _ H4 m5 hle4 hm5 => ?_)
          have hle04 : LkHeapLeOn (HeapReach H0 (rcSupp R)) H0 H4 :=
            lkHeapLeOn_reach_trans hnd0 hR0 hle03 (lkHeapLeOn_reach_weaken (rc_le_add1 R wsc) hle4)
          exact hAfterNorm wsc wsc' H4 m5 hle04 hm5
            ⟨wscE, liveExpr_step hle4 (reach_add1_self wsc) hdWsc3, htrWsc⟩
            (.trans hdeqMaj (.trans hdeqSc hdeqWsc)))
  · rw [ite_eq_right hmt]
    have hivW : LiveInductValIn HW inductVal iv := liveInductVal_step hle0W hriv0 hiv0
    have hrivW : HeapReach HW (rcSupp (rcAdd1 R major)) inductVal :=
      reach_of_add1 (reach_mono_leOn hnd0 hR0 hle0W hriv0)
    refine cCall_intro (hToStruct hFr1 hmW hivW hrivW hindFind' ⟨majE, hdMajE, htrMaj⟩
      (reach_add1_self major) hdeqMaj.refl_r fun ok sm err H1 m1 hle1 hsm0 hsm1 => ?_)
    have hle01 : LkHeapLeOn (HeapReach H0 (rcSupp R)) H0 H1 :=
      lkHeapLeOn_reach_trans hnd0 hR0 hle0W (lkHeapLeOn_reach_weaken (rc_le_add1 R major) hle1)
    dsimp only; cases ok
    · simp only [↓reduceIte]; exact hFreeMaj err H1 m1 hle01 (hsm0 rfl)
    · simp only [Bool.true_eq_false, ↓reduceIte]
      obtain ⟨hm1, sm', ⟨smE, hdSm1, htrSm⟩, hdeqSm⟩ := hsm1 rfl
      have hm1' : (invH H1 (rcAdd1 (rcAdd1 R sm) major) A1 Δ lps k ⋆ F1) m1 := by
        rw [rcAdd1_comm R major sm] at hm1; exact hm1
      have ⟨_, _, _, _, _, hR1⟩ := hl.inv_wf H1 (rcAdd1 (rcAdd1 R sm) major) A1 Δ lps k F1 m1 hm1'
      wcall hext (hl.dec_ok H1 (rcAdd1 R sm) A1 Δ lps k major F1 m1 _ hFr1 hm1'
        (hR1 major (rcAdd1_self_pos _ major)) fun _ H2 m2 hle2 hm2 => ?_)
      have hle02 : LkHeapLeOn (HeapReach H0 (rcSupp R)) H0 H2 :=
        lkHeapLeOn_reach_trans hnd0 hR0 hle01 (lkHeapLeOn_reach_weaken (rc_le_add1 R sm) hle2)
      have hdSm2 : LiveExprIn H2 sm smE := liveExpr_step hle2 (reach_add1_self sm) hdSm1
      wcall hext (hl.dec_one_ok H2 (rcAdd1 R sm) A1 Δ lps k F1 m2 _ hm2 fun _ m3 hm3 =>
        hAfterNorm sm sm' H2 m3 hle02 hm3 ⟨smE, hdSm2, htrSm⟩ (.trans hdeqMaj hdeqSm))

private theorem induct_rec_after_k_deep {cfg invH Γext Γc}
    (hl : WhnfRecLowerExtH cfg invH Γext) (hext : ExtSub Γext Γc)
    {H0 R A k Δ lps recFn recInfo recVal inductVal recData recCapB recSz majorIdx flags major}
    {recPtrs : List (BitVec 64)} {e' Aty maj0' maj' Tmaj : VExpr} {F mK} {Q : Post tExpOE}
    {HK : LkHeapMap}
    (hnd0 : LkHeapNoDanglingH H0) (hR0 : ∀ p, rcSupp R p → LkLiveObjAtH H0 p)
    (htokR : BufTok A recData recCapB recPtrs) (hFr : LkExtFramed A F)
    (hInf : LkInferOkH cfg invH Γc k Δ lps) (hIsProp : LkIsPropOkH cfg invH Γc k Δ lps)
    (hWhnf : LkWhnfOkH cfg invH Γc k Δ lps) (hWhnfC : LkWhnfCoreOkH cfg invH Γc k Δ lps)
    (hQ : OptDefEqQH cfg invH H0 R A k Δ lps e' Aty F Q)
    (hAfterWhnf : ∀ maj1 maj1' HW mW, LkHeapLeOn (HeapReach H0 (rcSupp R)) H0 HW →
      (invH HW (rcAdd1 R maj1) (bufA A recData recCapB) Δ lps k ⋆
        bufF recData recCapB recPtrs F) mW →
      denVOfH cfg.env cfg.lkenv lps HW Δ maj1 maj1' →
      cfg.env.IsDefEq lps.length Δ.toVCtx maj0' maj1' Tmaj →
      recIndAfterWhnf Γc cfg.rt cfg.tc recFn recInfo recVal inductVal recData recSz majorIdx flags
        maj1 Q mW)
    (hle0K : LkHeapLeOn (HeapReach H0 (rcSupp R)) H0 HK)
    (hmK : (invH HK (rcAdd1 R major) (bufA A recData recCapB) Δ lps k ⋆
      bufF recData recCapB recPtrs F) mK)
    (hdMaj : denVOfH cfg.env cfg.lkenv lps HK Δ major maj')
    (hdeqMaj : cfg.env.IsDefEq lps.length Δ.toVCtx maj0' maj' Tmaj) :
    recIndAfterK Γc cfg.rt cfg.tc recFn recInfo recVal inductVal recData recSz majorIdx flags
      major Q mK := by
  let A1 := bufA A recData recCapB
  let F1 := bufF recData recCapB recPtrs F
  have hFr1 : LkExtFramed A1 F1 := lkExtFramed_bufF hFr htokR
  have hFreeMaj : ∀ ec H' m', LkHeapLeOn (HeapReach H0 (rcSupp R)) H0 H' →
      (invH H' (rcAdd1 R major) A1 Δ lps k ⋆ F1) m' →
      cDec Γc cfg.rt major (cCall0 Γc "lk_tc_u64_vec_free" t2 (cfg.rt, recData, ())
        (fun m'' => Q (false, false, 0#64, ec, ()) m'')) m' := fun ec H' m' hle' hm' => by
    have ⟨_, _, _, _, _, hR'⟩ := hl.inv_wf H' (rcAdd1 R major) A1 Δ lps k F1 m' hm'
    wcall hext (hl.dec_ok H' R A1 Δ lps k major F1 m' _ hFr1 hm'
      (hR' major (rcAdd1_self_pos R major)) fun _ H2' m2' hle2' hm2' =>
        wVecFreeH hext hl htokR hm2' fun m3' hm3' =>
          hQ false false 0#64 ec H2' m3' (lkHeapLeOn_reach_trans hnd0 hR0 hle' hle2')
            (fun _ => hm3') fun hc => by cases hc)
  obtain ⟨majE, hdMajE, htrMaj⟩ := hdMaj
  dsimp only [recIndAfterK]
  refine wRecInferExtH hext hl hFr1 hmK
    (fun hm' => hInf hFr1 hm' hdMajE (reach_add1_self major)
      fun _ => ⟨maj', Tmaj, htrMaj, hdeqMaj.refl_r⟩)
    (fun ec H1 m1 hle1 hm1 =>
      hFreeMaj ec H1 m1
        (lkHeapLeOn_reach_trans hnd0 hR0 hle0K (lkHeapLeOn_reach_weaken (rc_le_add1 R major) hle1))
        hm1)
    (fun mty H1 m1 hle1 hm1 hmtyPost => ?_)
  obtain ⟨mtyE, _, mty', uM, hdMty1, _, _, htrMty, _, hmtySort⟩ := hmtyPost
  have hle01 : LkHeapLeOn (HeapReach H0 (rcSupp R)) H0 H1 :=
    lkHeapLeOn_reach_trans hnd0 hR0 hle0K (lkHeapLeOn_reach_weaken (rc_le_add1 R major) hle1)
  have hdMaj1 : LiveExprIn H1 major majE := liveExpr_step hle1 (reach_add1_self major) hdMajE
  refine wRecIsPropExtH hext hl hm1
    (fun hm' => hIsProp hFr1 hm' hdMty1 (reach_add1_self mty)
      fun _ => ⟨mty', .sort uM, htrMty, hmtySort⟩)
    (fun ec H2 m2 hle2 hm2 => by
      have hle02 : LkHeapLeOn (HeapReach H0 (rcSupp R)) H0 H2 :=
        lkHeapLeOn_reach_trans hnd0 hR0 hle01
          (lkHeapLeOn_reach_weaken (fun p => Nat.le_trans (rc_le_add1 R major p)
            (rc_le_add1 _ mty p)) hle2)
      have ⟨_, _, _, _, _, hR2⟩ := hl.inv_wf H2 (rcAdd1 (rcAdd1 R major) mty) A1 Δ lps k F1 m2 hm2
      wcall hext (hl.dec_ok H2 (rcAdd1 R major) A1 Δ lps k mty F1 m2 _ hFr1 hm2
        (hR2 mty (rcAdd1_self_pos _ mty)) fun _ H3 m3 hle3 hm3 =>
          hFreeMaj ec H3 m3
            (lkHeapLeOn_reach_trans hnd0 hR0 hle02
                  (lkHeapLeOn_reach_weaken (rc_le_add1 R major) hle3))
            hm3))
    (fun isP H2 m2 hle2 hm2 => ?_)
  have hle02 : LkHeapLeOn (HeapReach H0 (rcSupp R)) H0 H2 :=
    lkHeapLeOn_reach_trans hnd0 hR0 hle01
      (lkHeapLeOn_reach_weaken (fun p => Nat.le_trans (rc_le_add1 R major p)
        (rc_le_add1 _ mty p)) hle2)
  have hdMaj2 : LiveExprIn H2 major majE :=
    liveExpr_step hle2 (reach_of_add1 (reach_add1_self major)) hdMaj1
  cases isP
  · simp only [↓reduceIte]
    refine wRecWhnfMajorH hext hl hFr1 hm2
      (fun hm' => hWhnf hFr1 hm' ⟨majE, hdMaj2, htrMaj⟩
        (reach_of_add1 (reach_add1_self major)) hdeqMaj.refl_r)
      (fun hm' => hWhnfC hFr1 hm' ⟨majE, hdMaj2, htrMaj⟩
        (reach_of_add1 (reach_add1_self major)) hdeqMaj.refl_r)
      (fun ec H3 m3 hle3 hm3 => by
        have hle03 : LkHeapLeOn (HeapReach H0 (rcSupp R)) H0 H3 :=
          lkHeapLeOn_reach_trans hnd0 hR0 hle02
            (lkHeapLeOn_reach_weaken (fun p => Nat.le_trans (rc_le_add1 R major p)
              (rc_le_add1 _ mty p)) hle3)
        have ⟨_, _, _, _, _, hR3⟩ := hl.inv_wf H3 (rcAdd1 (rcAdd1 R major) mty) A1 Δ lps k F1 m3 hm3
        wcall hext (hl.dec_ok H3 (rcAdd1 R major) A1 Δ lps k mty F1 m3 _ hFr1 hm3
          (hR3 mty (rcAdd1_self_pos _ mty)) fun _ H4 m4 hle4 hm4 =>
            hFreeMaj ec H4 m4
              (lkHeapLeOn_reach_trans hnd0 hR0 hle03
                (lkHeapLeOn_reach_weaken (rc_le_add1 R major) hle4))
              hm4))
      (fun wm wm' H3 m3 hle3 hm3 ⟨wmE, hdWm3, htrWm⟩ hdeqWm => by
        have hle03 : LkHeapLeOn (HeapReach H0 (rcSupp R)) H0 H3 :=
          lkHeapLeOn_reach_trans hnd0 hR0 hle02
            (lkHeapLeOn_reach_weaken (fun p => Nat.le_trans (rc_le_add1 R major p)
              (rc_le_add1 _ mty p)) hle3)
        have hm3' : (invH H3 (rcAdd1 (rcAdd1 (rcAdd1 R wm) mty) major) A1 Δ lps k ⋆ F1) m3 := by
          rw [rcAdd1_comm _ mty wm, rcAdd1_comm R major wm, rcAdd1_comm _ major mty] at hm3
          exact hm3
        have ⟨_, _, _, _, _, hR3⟩ :=
          hl.inv_wf H3 (rcAdd1 (rcAdd1 (rcAdd1 R wm) mty) major) A1 Δ lps k F1 m3 hm3'
        wcall hext (hl.dec_ok H3 (rcAdd1 (rcAdd1 R wm) mty) A1 Δ lps k major F1 m3 _ hFr1 hm3'
          (hR3 major (rcAdd1_self_pos _ major)) fun _ H4 m4 hle4 hm4 => ?_)
        have hle04 : LkHeapLeOn (HeapReach H0 (rcSupp R)) H0 H4 :=
          lkHeapLeOn_reach_trans hnd0 hR0 hle03
            (lkHeapLeOn_reach_weaken (fun p => Nat.le_trans (rc_le_add1 R wm p)
              (rc_le_add1 _ mty p)) hle4)
        have hdWm4 : LiveExprIn H4 wm wmE :=
          liveExpr_step hle4 (reach_of_add1 (reach_add1_self wm)) hdWm3
        have ⟨_, _, _, _, _, hR4⟩ := hl.inv_wf H4 (rcAdd1 (rcAdd1 R wm) mty) A1 Δ lps k F1 m4 hm4
        wcall hext (hl.dec_one_ok H4 (rcAdd1 (rcAdd1 R wm) mty) A1 Δ lps k F1 m4 _ hm4
          fun _ m5 hm5 => ?_)
        wcall hext (hl.dec_ok H4 (rcAdd1 R wm) A1 Δ lps k mty F1 m5 _ hFr1 hm5
          (hR4 mty (rcAdd1_self_pos _ mty)) fun _ H5 m6 hle5 hm6 => ?_)
        have hle05 : LkHeapLeOn (HeapReach H0 (rcSupp R)) H0 H5 :=
          lkHeapLeOn_reach_trans hnd0 hR0 hle04 (lkHeapLeOn_reach_weaken (rc_le_add1 R wm) hle5)
        exact hAfterWhnf wm wm' H5 m6 hle05 hm6
          ⟨wmE, liveExpr_step hle5 (reach_add1_self wm) hdWm4, htrWm⟩ (.trans hdeqMaj hdeqWm))
  · simp only [Bool.true_eq_false, ↓reduceIte]
    have ⟨_, _, _, _, _, hR2⟩ := hl.inv_wf H2 (rcAdd1 (rcAdd1 R major) mty) A1 Δ lps k F1 m2 hm2
    wcall hext (hl.dec_ok H2 (rcAdd1 R major) A1 Δ lps k mty F1 m2 _ hFr1 hm2
      (hR2 mty (rcAdd1_self_pos _ mty)) fun _ H3 m3 hle3 hm3 => ?_)
    have hle03 : LkHeapLeOn (HeapReach H0 (rcSupp R)) H0 H3 :=
      lkHeapLeOn_reach_trans hnd0 hR0 hle02 (lkHeapLeOn_reach_weaken (rc_le_add1 R major) hle3)
    exact hAfterWhnf major maj' H3 m3 hle03 hm3
      ⟨majE, liveExpr_step hle3 (reach_add1_self major) hdMaj2, htrMaj⟩ hdeqMaj

/-- Field 13: heap-indexed `lean__tc_inductive_reduce_rec` (`leanTcInductiveReduceRecSpec`),
using exact binder-peeling `lkRecMajorInductName`, `< 2^64 - 1` major-idx & level-length bounds,
and exact `rcAdd1` RC accounting across all 4 stages! -/
theorem induct_rec_deep_wp {cfg invH Γext Γc}
    (hmE : TcEnvMetaPure cfg.env cfg.lkenv) (hr : WhnfRecCicRules cfg.env cfg.lkenv)
    (hl : WhnfRecLowerExtH cfg invH Γext) (hext : ExtSub Γext Γc)
    {H R A k Δ lps e cr cp e' Aty F m Q}
    (hFr : LkExtFramed A F) (hm : (invH H R A Δ lps k ⋆ F) m)
    (hd : denVOfH cfg.env cfg.lkenv lps H Δ e e') (hre : HeapReach H (rcSupp R) e)
    (heT : cfg.env.HasType lps.length Δ.toVCtx e' Aty)
    (hInf : LkInferOkH cfg invH Γc k Δ lps) (hIsProp : LkIsPropOkH cfg invH Γc k Δ lps)
    (hWhnf : LkWhnfOkH cfg invH Γc k Δ lps) (hWhnfC : LkWhnfCoreOkH cfg invH Γc k Δ lps)
    (hToK : ToCnstrWhenKOkH cfg invH Γc k Δ lps)
    (hToStruct : ToCnstrWhenStructOkH cfg invH Γc k Δ lps)
    (hQ : OptDefEqQH cfg invH H R A k Δ lps e' Aty F Q) :
    leanTcInductiveReduceRecSpec Γc (cfg.rt, cfg.tc, e, cr, cp, ()) m Q (fun _ _ _ _ => False) := by
  have ⟨hwf, _, hnd, _, _, hR⟩ := hl.inv_wf H R A Δ lps k F m hm
  obtain ⟨eE, hdE, htrE⟩ := hd
  dsimp only [leanTcInductiveReduceRecSpec]
  wcall hext (hl.getAppFn_ok H R A Δ lps k e eE F m _ hm hdE fun recFn hrecFn => ?_)
  rcases hrecFn with ⟨recHdE, recArgs0, hrecSp0, hdRecFn, hrRecFn0, hrecNa0⟩
  have hrRecFn : HeapReach H (rcSupp R) recFn := reach_trans_sub hre hrRecFn0
  refine wTagExprH hext hl hm hdRecFn fun ft h4 _ _ => ?_
  by_cases hft : ft ≠ 4#32
  · rw [ite_eq_left hft]
    exact hQ true false 0#64 0#32 H m (LkHeapLeOn.refl _ H) (fun _ => hm) fun _ hc => by cases hc
  · rw [ite_eq_right hft]
    obtain ⟨recNmN, recUs, rfl⟩ := h4 (Decidable.of_not_not hft)
    refine wGetConstNmH hext hl hm hdRecFn fun recNm hrecNm _ => ?_
    refine wRecTcFindCinfoH hext hl hm hrecNm fun recInfo H1 m1 hle1 hm1 hrecInfo => ?_
    dsimp only [recIndAfterRecInfo]
    by_cases hri0 : recInfo = 0#64
    · rw [ite_eq_left hri0]
      exact hQ true false 0#64 0#32 H1 m1 hle1.to_on (fun _ => hm1) fun _ hc => by cases hc
    · rw [ite_eq_right hri0]
      obtain ⟨recCiV, hrecCi, _, hrecFind, hrRecCi1⟩ := hrecInfo hri0
      wcall hext (hl.cinfoIsRec_ok H1 R A Δ lps k recInfo recCiV F m1 _ hm1 hrecCi
        fun isRec hisRec => ?_); dsimp only
      by_cases hisR0 : isRec = 0#32
      · rw [ite_eq_left hisR0]
        exact hQ true false 0#64 0#32 H1 m1 hle1.to_on (fun _ => hm1) fun _ hc => by cases hc
      · rw [ite_eq_right hisR0]
        obtain ⟨rv, rfl⟩ := hisRec hisR0
        wcall hext (hl.cinfoVal_ok H1 R A Δ lps k recInfo (.recInfo rv) F m1 _ hm1 hrecCi
          fun recVal hrRv1 _ _ hrv => ?_)
        have hrvR := hrv rv rfl
        have hrRv : HeapReach H1 (rcSupp R) recVal := reach_trans_sub hrRecCi1 hrRv1
        wcall hext (hl.recValRules_ok H1 R A Δ lps k recVal rv F m1 _ hm1 hrvR fun rules => ?_)
        dsimp only; by_cases hru0 : rules = 0#64 ∨ (rules &&& 1#64) ≠ 0#64
        · rw [ite_eq_left hru0]
          exact hQ true false 0#64 0#32 H1 m1 hle1.to_on (fun _ => hm1) fun _ hc => by cases hc
        · rw [ite_eq_right hru0]
          have hIdxLt : rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices < 2 ^ 64 - 1 :=
            hr.rec_idx_lt hrecFind
          wcall hext (hl.recValGetMajorInduct_ok H1 R A Δ lps k recVal rv F m1 _ hm1 hrvR hIdxLt
            fun majIndNm hdmajInd _ => ?_)
          refine wRecTcFindCinfoH hext hl hm1 hdmajInd fun indCi H2 m2 hle12 hm2 hindCi => ?_
          have hle02 : H ⊆_heap H2 := LkHeapLe.trans hle1 hle12
          dsimp only [recIndAfterIndCi]
          by_cases hic0 : indCi = 0#64
          · rw [ite_eq_left hic0]
            exact hQ true false 0#64 0#32 H2 m2 hle02.to_on (fun _ => hm2) fun _ hc => by cases hc
          · rw [ite_eq_right hic0]
            obtain ⟨indCiV, hindCiR, hindNmEq, hindFind, hrIndCi2⟩ := hindCi hic0
            wcall hext (hl.cinfoIsInduct_ok H2 R A Δ lps k indCi indCiV F m2 _ hm2 hindCiR
              fun isInd hisInd => ?_); dsimp only
            by_cases hisI0 : isInd = 0#32
            · rw [ite_eq_left hisI0]
              exact hQ true false 0#64 0#32 H2 m2 hle02.to_on (fun _ => hm2) fun _ hc => by cases hc
            · rw [ite_eq_right hisI0]
              obtain ⟨iv, rfl⟩ := hisInd hisI0
              wcall hext (hl.cinfoVal_ok H2 R A Δ lps k indCi (.inductInfo iv) F m2 _ hm2 hindCiR
                fun inductVal hrIv2 _ hiv _ => ?_)
              have hivR := hiv iv rfl
              have hrIv : HeapReach H2 (rcSupp R) inductVal := reach_trans_sub hrIndCi2 hrIv2
              wcall hext (hl.inductValHasLargeElim_ok H2 R A Δ lps k inductVal iv F m2 _ hm2 hivR
                fun hle => ?_); dsimp only
              by_cases hle0 : hle = 0#32
              · rw [ite_eq_left hle0]
                exact hQ true false 0#64 0#32 H2 m2 hle02.to_on (fun _ => hm2)
                  fun _ hc => by cases hc
              · rw [ite_eq_right hle0]
                have hdE2 : LiveExprIn H2 e eE := liveExprIn_mono hle02 hdE
                have hre2 : HeapReach H2 (rcSupp R) e := reach_mono_leOn hnd hR hle02.to_on hre
                refine wCollectArgsH hext hl hm2 hdE2
                  (fun m3 hm3 => by
                    dsimp only [recIndAfterRecArgs]; rw [ite_eq_left rfl]
                    refine wFailH hext hl hm3 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
                      fun ec H3 m4 hle23 hm4 => ?_
                    wcall hext (hl.u64VecFree_ok H3 R A Δ lps k 0#64 0 [] F m4 _
                      (fun h => absurd rfl h) (by simpa [bufA, bufF] using hm4) fun m5 hm5 =>
                        hQ false false 0#64 ec H3 m5 (LkHeapLe.trans hle02 hle23).to_on
                          (fun _ => hm5) fun hc => by cases hc))
                  (fun recData recCapB recSz recHd recHdE1 recArgEs recPtrs m3 hrh0 hdzR hszRLt
                    htokR hspR hnaR hlenRE hlenRP hdRH _ hdenRecArgs hbfR => ?_)
                dsimp only [recIndAfterRecArgs]; rw [ite_eq_right hrh0]
                let A1 := bufA A recData recCapB
                let F1 := bufF recData recCapB recPtrs F
                have hFr1 : LkExtFramed A1 F1 := lkExtFramed_bufF hFr htokR
                have ⟨_, _, hnd2, _, _, hR2⟩ := hl.inv_wf H2 R A1 Δ lps k F1 m3 hbfR
                have hFreeRec : ∀ (ok hv : Bool) (r : BitVec 64) (ec : BitVec 32) H' m',
                    LkHeapLeOn (HeapReach H2 (rcSupp R)) H2 H' →
                    ((ok = false ∨ hv = false) → (invH H' R A1 Δ lps k ⋆ F1) m') →
                    (ok = true → hv = true → (invH H' (rcAdd1 R r) A1 Δ lps k ⋆ F1) m' ∧
                      ∃ r', denVOfH cfg.env cfg.lkenv lps H' Δ r r' ∧
                        cfg.env.IsDefEq lps.length Δ.toVCtx e' r' Aty) →
                    cCall0 Γc "lk_tc_u64_vec_free" t2 (cfg.rt, recData, ())
                      (fun m'' => Q (ok, hv, r, ec, ()) m'') m' :=
                  fun ok hv r ec H' m' hle' h0 h1 => by
                    have hle0' := lkHeapLeOn_reach_trans hnd hR hle02.to_on hle'
                    by_cases hok : ok = true ∧ hv = true
                    · obtain ⟨rfl, rfl⟩ := hok; obtain ⟨hm', hres⟩ := h1 rfl rfl
                      exact wVecFreeH hext hl htokR hm' fun m'' hm'' =>
                        hQ true true r ec H' m'' hle0'
                          (fun h => by rcases h with h | h <;> cases h) fun _ _ => ⟨hm'', hres⟩
                    · have hnot : ok = false ∨ hv = false := by cases ok <;> cases hv <;> simp_all
                      exact wVecFreeH hext hl htokR (h0 hnot) fun m'' hm'' =>
                        hQ ok hv r ec H' m'' hle0' (fun _ => hm'') fun ho hh => absurd ⟨ho, hh⟩ hok
                have ⟨hrecH, _⟩ := lkMkAppSpine_inj (fun _ _ h => by cases h) hnaR
                  (hrecSp0.symm.trans hspR)
                subst hrecH
                have hrv2 : LiveRecValIn H2 recVal rv := liveRecValIn_mono hle12 hrvR
                wcall hext (hl.recValGetMajorIdx_ok H2 R A1 Δ lps k recVal rv F1 m3 _ hbfR hrv2
                  hIdxLt fun majorIdx hmajIdxEq => ?_)
                dsimp only; by_cases hmajUlt : majorIdx.ult recSz = false
                · rw [ite_eq_left hmajUlt]
                  exact hFreeRec true false 0#64 0#32 H2 m3 (LkHeapLeOn.refl _ H2)
                    (fun _ => hbfR) fun _ hc => by cases hc
                · rw [ite_eq_right hmajUlt]
                  have hmajLt : majorIdx.toNat < recSz.toNat :=
                    (bv64_ult_iff majorIdx recSz).mp (by cases h : majorIdx.ult recSz <;> simp_all)
                  have hrecDataNe : recData ≠ 0#64 := fun hd0 => by
                    have hz := hdzR hd0; rw [hz] at hmajLt; exact absurd hmajLt (Nat.not_lt_zero _)
                  obtain ⟨recHd', recArgVs, hlenRV, htrRecHd, htrRecArgs, heEq⟩ :=
                    trExprS_mkAppSpine_inv (hspR ▸ htrE)
                  cases htrRecHd with
                  | const hrecLs =>
                    have hmajP : majorIdx.toNat < recPtrs.length := hlenRP.symm ▸ hmajLt
                    have hmajE : majorIdx.toNat < recArgEs.length := hlenRE.symm ▸ hmajLt
                    have hmajV : majorIdx.toNat < recArgVs.length := hlenRV.symm ▸ hmajE
                    obtain ⟨Tmaj, hmaj0T⟩ := hasType_apps_arg hmE hwf (heEq ▸ heT)
                      majorIdx.toNat hmajV
                    have hindNmEq' : iv.toConstantVal.name = lkRecMajorInductName rv := hindNmEq
                    have hindFind' :
                        cfg.lkenv.find? iv.toConstantVal.name = some (.inductInfo iv) :=
                      hindNmEq'.symm ▸ hindFind
                    have ⟨_, _, hnd1, _, _, hR1⟩ := hl.inv_wf H1 R A Δ lps k F m1 hm1
                    have hQ2 : OptDefEqQH cfg invH H2 R A k Δ lps e' Aty F Q :=
                      fun ok hv r ec H' m' hle' => hQ ok hv r ec H' m'
                        (lkHeapLeOn_reach_trans hnd hR hle02.to_on hle')
                    have hAfterK : ∀ maj1 maj1' HK mK, LkHeapLeOn (HeapReach H2 (rcSupp R)) H2 HK →
                        (invH HK (rcAdd1 R maj1) A1 Δ lps k ⋆ F1) mK →
                        denVOfH cfg.env cfg.lkenv lps HK Δ maj1 maj1' →
                        cfg.env.IsDefEq lps.length Δ.toVCtx (recArgVs[majorIdx.toNat]'hmajV)
                          maj1' Tmaj →
                        recIndAfterK Γc cfg.rt cfg.tc recFn recInfo recVal inductVal recData recSz
                          majorIdx (recPackCheap cr cp) maj1 Q mK :=
                      fun maj1 maj1' HK mK hle2K hmK hdM hD =>
                        induct_rec_after_k_deep hl hext hnd2 hR2 htokR hFr hInf hIsProp hWhnf hWhnfC
                          hQ2 (fun maj2 maj2' HW mW hle2W hmW hdM2 hD2 =>
                            induct_rec_after_whnf_deep hl hext hnd2 hR2 htokR hFr hivR hrIv
                              hindFind' hWhnf hWhnfC hToStruct hQ2
                              (fun maj3 maj3' HA mA hle2A hmA hdM3 hD3 =>
                                induct_rec_after_norm_deep hmE hr hl hext hwf hnd2 hR2 htokR hFr
                                  (liveExprIn_mono hle02 hdRecFn)
                                  (reach_mono_leOn hnd hR hle02.to_on hrRecFn)
                                  (liveCInfoIn_mono hle12 hrecCi)
                                  (reach_mono_leOn hnd1 hR1 hle12.to_on hrRecCi1)
                                  hrecFind hrv2 (reach_mono_leOn hnd1 hR1 hle12.to_on hrRv)
                                  hindFind hszRLt hlenRE hlenRP hlenRV
                                  (fun i hi => ⟨(hdenRecArgs i hi).1,
                                    reach_trans_sub hre2 (hdenRecArgs i hi).2⟩)
                                  htrRecArgs hrecLs heEq heT hmajIdxEq hmajLt hrecDataNe hmajV
                                  hle2A hmA hdM3 hD3 hQ2)
                              hle2W hmW hdM2 hD2)
                          hle2K hmK hdM hD
                    obtain ⟨Rm0, hRm0⟩ := bufF_rd64 hbfR hrecDataNe hmajP
                    have hmulMaj : majorIdx * 8#64 = BitVec.ofNat 64 (majorIdx.toNat * 8) :=
                      bv64_mul8_eq majorIdx (by omega)
                    rw [← hmulMaj] at hRm0
                    refine ⟨recPtrs[majorIdx.toNat]'hmajP, Rm0, hRm0, ?_⟩
                    have hmajLive2 : LiveExprIn H2 (recPtrs[majorIdx.toNat]'hmajP)
                        (recArgEs[majorIdx.toNat]'hmajE) := (hdenRecArgs majorIdx.toNat hmajLt).1
                    wcall hext (hl.inc_ok H2 R A1 Δ lps k (recPtrs[majorIdx.toNat]'hmajP) F1 m3 _
                      hbfR (liveExprIn_liveObjAtH hmajLive2) fun m4 hm4 => ?_)
                    let H3 := H2.incAtN (recPtrs[majorIdx.toNat]'hmajP) 1
                    have hle23 : H2 ⊆_heap H3 := lkHeapLe_of_incAtN H2 _ 1
                    wcall hext (hl.recValK_ok H3 (rcAdd1 R (recPtrs[majorIdx.toNat]'hmajP)) A1
                      Δ lps k recVal rv F1 m4 _ hm4 (liveRecValIn_mono hle23 hrv2)
                      fun isK hisK => ?_)
                    dsimp only; by_cases hk0 : isK ≠ 0#32
                    · rw [ite_eq_left hk0]
                      obtain ⟨hKtgt, hnpEqIv⟩ := hr.rec_k_target hrecFind hindFind (hisK hk0)
                      wcall hext (hl.recValNparams_ok H3 (rcAdd1 R (recPtrs[majorIdx.toNat]'hmajP))
                        A1 Δ lps k recVal rv F1 m4 _ hm4 (liveRecValIn_mono hle23 hrv2)
                        fun npR hnpR => ?_)
                      wcall hext (hl.natToU64Sat_ok H3 (rcAdd1 R (recPtrs[majorIdx.toNat]'hmajP))
                        A1 Δ lps k npR rv.numParams F1 m4 _ hm4 hnpR fun nparams hnpSat => ?_)
                      have hnpIv : nparams.toNat = iv.numParams := by
                        rw [hnpSat.2 (by omega), hnpEqIv]
                      refine cCall_intro (hToK hFr1 hm4 (liveInductValIn_mono hle23 hivR)
                        (reach_of_add1 (reach_mono_leOn hnd2 hR2 hle23.to_on hrIv)) hKtgt hnpIv
                        ⟨recArgEs[majorIdx.toNat]'hmajE, liveExprIn_mono hle23 hmajLive2,
                          htrRecArgs _ hmajE⟩ (reach_add1_self _) hmaj0T
                        fun ok mkV err H4 m5 hle34 hmk0 hmk1 => ?_)
                      have hle24 : LkHeapLeOn (HeapReach H2 (rcSupp R)) H2 H4 :=
                        lkHeapLeOn_reach_trans hnd2 hR2 hle23.to_on
                          (lkHeapLeOn_reach_weaken (rc_le_add1 R _) hle34)
                      dsimp only; cases ok
                      · simp only [↓reduceIte]
                        have hm5 := hmk0 rfl
                        have ⟨_, _, _, _, _, hR4⟩ := hl.inv_wf H4
                          (rcAdd1 R (recPtrs[majorIdx.toNat]'hmajP)) A1 Δ lps k F1 m5 hm5
                        wcall hext (hl.dec_ok H4 R A1 Δ lps k
                          (recPtrs[majorIdx.toNat]'hmajP) F1 m5 _
                          hFr1 hm5 (hR4 _ (rcAdd1_self_pos R _)) fun _ H5 m6 hle45 hm6 =>
                            hFreeRec false false 0#64 err H5 m6
                              (lkHeapLeOn_reach_trans hnd2 hR2 hle24 hle45)
                              (fun _ => hm6) fun hc => by cases hc)
                      · simp only [Bool.true_eq_false, ↓reduceIte]
                        obtain ⟨hm5, mkV', ⟨mkVE, hdMk4, htrMk⟩, hdeqMkV⟩ := hmk1 rfl
                        have hm5' : (invH H4 (rcAdd1 (rcAdd1 R mkV) (recPtrs[majorIdx.toNat]'hmajP))
                            A1 Δ lps k ⋆ F1) m5 := by
                          rw [rcAdd1_comm R _ mkV] at hm5; exact hm5
                        have ⟨_, _, _, _, _, hR4⟩ := hl.inv_wf H4
                          (rcAdd1 (rcAdd1 R mkV) (recPtrs[majorIdx.toNat]'hmajP)) A1 Δ lps k F1 m5
                          hm5'
                        wcall hext (hl.dec_ok H4 (rcAdd1 R mkV) A1 Δ lps k
                          (recPtrs[majorIdx.toNat]'hmajP) F1 m5 _ hFr1 hm5'
                          (hR4 _ (rcAdd1_self_pos _ _)) fun _ H5 m6 hle45 hm6 => ?_)
                        have hle25 : LkHeapLeOn (HeapReach H2 (rcSupp R)) H2 H5 :=
                          lkHeapLeOn_reach_trans hnd2 hR2 hle24
                            (lkHeapLeOn_reach_weaken (rc_le_add1 R mkV) hle45)
                        have hdMk5 : LiveExprIn H5 mkV mkVE :=
                          liveExpr_step hle45 (reach_add1_self mkV) hdMk4
                        wcall hext (hl.dec_one_ok H5 (rcAdd1 R mkV) A1 Δ lps k F1 m6 _ hm6
                          fun _ m7 hm7 =>
                            hAfterK mkV mkV' H5 m7 hle25 hm7 ⟨mkVE, hdMk5, htrMk⟩ hdeqMkV)
                    · rw [ite_eq_right hk0]
                      exact hAfterK (recPtrs[majorIdx.toNat]'hmajP)
                        (recArgVs[majorIdx.toNat]'hmajV) H3 m4 hle23.to_on hm4
                        ⟨recArgEs[majorIdx.toNat]'hmajE, liveExprIn_mono hle23 hmajLive2,
                          htrRecArgs _ hmajE⟩ hmaj0T

/-! ## 2. Complete Heap-Indexed 13-Field Bundle (`TcLowerDeepWhnfRecPartH`) & Corollaries -/

/-- Complete heap-indexed `13`-field non-`Infer` half of `EngineWpFullCic2.TcLowerDeepInv`
(`reduce_proj_core`, `reduce_{bin_nat_op,pow,shiftLeft,bin_nat_pred,nat}`, `whnf_core_app`,
`quot_rec`, `mk_nullary_cnstr`, `expand_eta_struct`, `to_cnstr_when_{K,structure}`, `induct_rec`),
indexed over explicit `(H, R, A)` with caller-established guards and `LkExtFramed A F` frames! -/
structure TcLowerDeepWhnfRecPartH (cfg : WhnfRecCfg)
    (invH : LkHeapMap → (BitVec 64 → Nat) → AllocMap → VLCtx → List LkName → Nat → Mem 64 → Prop)
    (Γext : Env) : Prop where
  reduce_proj_core_realizes : ∀ {Γc}, ExtSub Γext Γc →
    ∀ {H R A k Δ lps c sn idx snN idxN inner' innerTy c' proj' projTy Aty F m Q},
    LkExtFramed A F → (invH H R A Δ lps k ⋆ F) m →
    denVOfH cfg.env cfg.lkenv lps H Δ c c' → HeapReach H (rcSupp R) c →
    LiveNameIn H sn snN → HeapReach H (rcSupp R) sn → idx.toNat = idxN →
    cfg.env.IsDefEq lps.length Δ.toVCtx inner' c' innerTy →
    TrProj cfg.env cfg.lkenv lps.length Δ.toVCtx snN idxN inner' innerTy proj' projTy →
    cfg.env.HasType lps.length Δ.toVCtx proj' Aty →
    WhnfFnOkH cfg invH Γc k Δ lps →
    OptDefEqQH cfg invH H R A k Δ lps proj' Aty F Q →
    leanTcReduceProjCoreSpec Γc (cfg.rt, cfg.tc, c, sn, idx, ()) m Q (fun _ _ _ _ => False)
  reduce_bin_nat_op_realizes : ∀ {Γc}, ExtSub Γext Γc →
    ∀ {H R A k Δ lps op e cs fnm a1E a2E e' Aty F m Q},
    LkExtFramed A F → (invH H R A Δ lps k ⋆ F) m →
    LiveExprIn H e (.app (.app (.const fnm []) a1E) a2E) → HeapReach H (rcSupp R) e →
    LkNatBinOpMatch fnm op →
    TrExprS cfg.env cfg.lkenv lps Δ (.app (.app (.const fnm []) a1E) a2E) e' →
    cfg.env.HasType lps.length Δ.toVCtx e' Aty → WhnfFnOkH cfg invH Γc k Δ lps →
    OptDefEqQH cfg invH H R A k Δ lps e' Aty F Q →
    leanTcReduceBinNatOpSpec Γc (cfg.rt, cfg.tc, op, e, cs, ()) m Q (fun _ _ _ _ => False)
  reduce_pow_realizes : ∀ {Γc}, ExtSub Γext Γc →
    ∀ {H R A k Δ lps e fnm a1E a2E e' Aty F m Q},
    LkExtFramed A F → (invH H R A Δ lps k ⋆ F) m →
    LiveExprIn H e (.app (.app (.const fnm []) a1E) a2E) → HeapReach H (rcSupp R) e →
    fnm = lkStrName2 "Nat" "pow" →
    TrExprS cfg.env cfg.lkenv lps Δ (.app (.app (.const fnm []) a1E) a2E) e' →
    cfg.env.HasType lps.length Δ.toVCtx e' Aty → WhnfFnOkH cfg invH Γc k Δ lps →
    OptDefEqQH cfg invH H R A k Δ lps e' Aty F Q →
    leanTcReducePowSpec Γc (cfg.rt, cfg.tc, e, ()) m Q (fun _ _ _ _ => False)
  reduce_shiftLeft_realizes : ∀ {Γc}, ExtSub Γext Γc →
    ∀ {H R A k Δ lps e fnm a1E a2E e' Aty F m Q},
    LkExtFramed A F → (invH H R A Δ lps k ⋆ F) m →
    LiveExprIn H e (.app (.app (.const fnm []) a1E) a2E) → HeapReach H (rcSupp R) e →
    fnm = lkStrName2 "Nat" "shiftLeft" →
    TrExprS cfg.env cfg.lkenv lps Δ (.app (.app (.const fnm []) a1E) a2E) e' →
    cfg.env.HasType lps.length Δ.toVCtx e' Aty → WhnfFnOkH cfg invH Γc k Δ lps →
    OptDefEqQH cfg invH H R A k Δ lps e' Aty F Q →
    leanTcReduceShiftLeftSpec Γc (cfg.rt, cfg.tc, e, ()) m Q (fun _ _ _ _ => False)
  reduce_bin_nat_pred_realizes : ∀ {Γc}, ExtSub Γext Γc →
    ∀ {H R A k Δ lps op e fnm a1E a2E e' Aty F m Q},
    LkExtFramed A F → (invH H R A Δ lps k ⋆ F) m →
    LiveExprIn H e (.app (.app (.const fnm []) a1E) a2E) → HeapReach H (rcSupp R) e →
    LkNatPredMatch fnm op →
    TrExprS cfg.env cfg.lkenv lps Δ (.app (.app (.const fnm []) a1E) a2E) e' →
    cfg.env.HasType lps.length Δ.toVCtx e' Aty → WhnfFnOkH cfg invH Γc k Δ lps →
    OptDefEqQH cfg invH H R A k Δ lps e' Aty F Q →
    leanTcReduceBinNatPredSpec Γc (cfg.rt, cfg.tc, op, e, ()) m Q (fun _ _ _ _ => False)
  reduce_nat_realizes : ∀ {Γc}, ExtSub Γext Γc →
    ∀ {H R A k Δ lps e e' Aty F m Q},
    LkExtFramed A F → (invH H R A Δ lps k ⋆ F) m →
    denVOfH cfg.env cfg.lkenv lps H Δ e e' → HeapReach H (rcSupp R) e →
    cfg.env.HasType lps.length Δ.toVCtx e' Aty → WhnfFnOkH cfg invH Γc k Δ lps →
    (∀ {H1 R1 A1 op x cs fnm a1E a2E x' T F1 m' Q'}, LkExtFramed A1 F1 →
      (invH H1 R1 A1 Δ lps k ⋆ F1) m' →
      LiveExprIn H1 x (.app (.app (.const fnm []) a1E) a2E) → HeapReach H1 (rcSupp R1) x →
      LkNatBinOpMatch fnm op →
      TrExprS cfg.env cfg.lkenv lps Δ (.app (.app (.const fnm []) a1E) a2E) x' →
      cfg.env.HasType lps.length Δ.toVCtx x' T → OptDefEqQH cfg invH H1 R1 A1 k Δ lps x' T F1 Q' →
      Γc "lean__tc_reduce_bin_nat_op" tBinNat tExpOE (cfg.rt, cfg.tc, op, x, cs, ()) m' Q'
        (fun _ _ _ _ => False)) →
    (∀ {H1 R1 A1 x fnm a1E a2E x' T F1 m' Q'}, LkExtFramed A1 F1 →
      (invH H1 R1 A1 Δ lps k ⋆ F1) m' →
      LiveExprIn H1 x (.app (.app (.const fnm []) a1E) a2E) → HeapReach H1 (rcSupp R1) x →
      fnm = lkStrName2 "Nat" "pow" →
      TrExprS cfg.env cfg.lkenv lps Δ (.app (.app (.const fnm []) a1E) a2E) x' →
      cfg.env.HasType lps.length Δ.toVCtx x' T → OptDefEqQH cfg invH H1 R1 A1 k Δ lps x' T F1 Q' →
      Γc "lean__tc_reduce_pow" t3 tExpOE (cfg.rt, cfg.tc, x, ()) m' Q' (fun _ _ _ _ => False)) →
    (∀ {H1 R1 A1 x fnm a1E a2E x' T F1 m' Q'}, LkExtFramed A1 F1 →
      (invH H1 R1 A1 Δ lps k ⋆ F1) m' →
      LiveExprIn H1 x (.app (.app (.const fnm []) a1E) a2E) → HeapReach H1 (rcSupp R1) x →
      fnm = lkStrName2 "Nat" "shiftLeft" →
      TrExprS cfg.env cfg.lkenv lps Δ (.app (.app (.const fnm []) a1E) a2E) x' →
      cfg.env.HasType lps.length Δ.toVCtx x' T → OptDefEqQH cfg invH H1 R1 A1 k Δ lps x' T F1 Q' →
      Γc "lean__tc_reduce_shiftLeft" t3 tExpOE (cfg.rt, cfg.tc, x, ()) m' Q'
        (fun _ _ _ _ => False)) →
    (∀ {H1 R1 A1 op x fnm a1E a2E x' T F1 m' Q'}, LkExtFramed A1 F1 →
      (invH H1 R1 A1 Δ lps k ⋆ F1) m' →
      LiveExprIn H1 x (.app (.app (.const fnm []) a1E) a2E) → HeapReach H1 (rcSupp R1) x →
      LkNatPredMatch fnm op →
      TrExprS cfg.env cfg.lkenv lps Δ (.app (.app (.const fnm []) a1E) a2E) x' →
      cfg.env.HasType lps.length Δ.toVCtx x' T → OptDefEqQH cfg invH H1 R1 A1 k Δ lps x' T F1 Q' →
      Γc "lean__tc_reduce_bin_nat_pred" tBinPred tExpOE (cfg.rt, cfg.tc, op, x, ()) m' Q'
        (fun _ _ _ _ => False)) →
    OptDefEqQH cfg invH H R A k Δ lps e' Aty F Q →
    leanTcReduceNatSpec Γc (cfg.rt, cfg.tc, e, ()) m Q (fun _ _ _ _ => False)
  whnf_core_app_realizes : ∀ {Γc}, ExtSub Γext Γc →
    ∀ {H R A k Δ lps e cr cp cache fE aE e' Aty F m Q},
    LkExtFramed A F → (invH H R A Δ lps k ⋆ F) m →
    LiveExprIn H e (.app fE aE) → HeapReach H (rcSupp R) e →
    TrExprS cfg.env cfg.lkenv lps Δ (.app fE aE) e' →
    cfg.env.HasType lps.length Δ.toVCtx e' Aty →
    (∀ {H1 R1 A1 x x' T cr' cp' F1 m' Q'}, LkExtFramed A1 F1 → (invH H1 R1 A1 Δ lps k ⋆ F1) m' →
      denVOfH cfg.env cfg.lkenv lps H1 Δ x x' → HeapReach H1 (rcSupp R1) x →
      cfg.env.HasType lps.length Δ.toVCtx x' T → ExpDefEqQH cfg invH H1 R1 A1 k Δ lps x' T F1 Q' →
      Γc "lean__tc_whnf_core" t3bb tExpE (cfg.rt, cfg.tc, x, cr', cp', ()) m' Q'
        (fun _ _ _ _ => False)) →
    (∀ {H1 R1 A1 x x' T cr' cp' ca' F1 m' Q'}, LkExtFramed A1 F1 → (invH H1 R1 A1 Δ lps k ⋆ F1) m' →
      denVOfH cfg.env cfg.lkenv lps H1 Δ x x' → HeapReach H1 (rcSupp R1) x →
      cfg.env.HasType lps.length Δ.toVCtx x' T → ExpDefEqQH cfg invH H1 R1 A1 k Δ lps x' T F1 Q' →
      Γc "lean__tc_whnf_core_cached" t3bbb tExpE (cfg.rt, cfg.tc, x, cr', cp', ca', ()) m' Q'
        (fun _ _ _ _ => False)) →
    (∀ {H1 R1 A1 x x' T cr' cp' F1 m' Q'}, LkExtFramed A1 F1 → (invH H1 R1 A1 Δ lps k ⋆ F1) m' →
      denVOfH cfg.env cfg.lkenv lps H1 Δ x x' → HeapReach H1 (rcSupp R1) x →
      cfg.env.HasType lps.length Δ.toVCtx x' T →
      (∀ r H2 m'', LkHeapLeOn (HeapReach H1 (rcSupp R1)) H1 H2 →
        (r = 0#64 → (invH H2 R1 A1 Δ lps k ⋆ F1) m'') →
        (r ≠ 0#64 → (invH H2 (rcAdd1 R1 r) A1 Δ lps k ⋆ F1) m'' ∧
          ∃ r', denVOfH cfg.env cfg.lkenv lps H2 Δ r r' ∧
            cfg.env.IsDefEq lps.length Δ.toVCtx x' r' T) → Q' (r, ()) m'') →
      Γc "lk_tc_reduce_recursor" t2ii t1 (cfg.tc, x, cr', cp', ()) m' Q' (fun _ _ _ _ => False)) →
    ExpDefEqQH cfg invH H R A k Δ lps e' Aty F Q →
    leanTcWhnfCoreApp Γc cfg.rt cfg.tc cfg.st cfg.pool e cr cp cache Q m
  quot_rec_realizes : ∀ {Γc}, ExtSub Γext Γc →
    ∀ {H R A k Δ lps e e' Aty F m Q},
    LkExtFramed A F → (invH H R A Δ lps k ⋆ F) m →
    denVOfH cfg.env cfg.lkenv lps H Δ e e' → HeapReach H (rcSupp R) e →
    cfg.env.HasType lps.length Δ.toVCtx e' Aty → cfg.lkenv.quotInit = true →
    LkWhnfOkH cfg invH Γc k Δ lps →
    OptDefEqQH cfg invH H R A k Δ lps e' Aty F Q →
    leanTcQuotReduceRecSpec Γc (cfg.rt, cfg.tc, e, ()) m Q (fun _ _ _ _ => False)
  mk_nullary_cnstr_realizes : ∀ {Γc}, ExtSub Γext Γc →
    ∀ {H R A k Δ lps iv ty np indV ty' w F m Q},
    LkExtFramed A F → (invH H R A Δ lps k ⋆ F) m →
    LiveInductValIn H iv indV → HeapReach H (rcSupp R) iv →
    IsKTargetInEnv cfg.env cfg.lkenv indV → np.toNat = indV.numParams →
    HeadIsConstH H ty indV.toConstantVal.name →
    denVOfH cfg.env cfg.lkenv lps H Δ ty ty' → HeapReach H (rcSupp R) ty →
    cfg.env.HasType lps.length Δ.toVCtx ty' (.sort w) →
    (∀ ok hv nc err H' m', LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      ((ok = false ∨ hv = false) → (invH H' R A Δ lps k ⋆ F) m') →
      (ok = true → hv = true → (invH H' (rcAdd1 R nc) A Δ lps k ⋆ F) m' ∧
        ∃ ncE nc' T, LiveExprIn H' nc ncE ∧ TrExprS cfg.env cfg.lkenv lps Δ ncE nc' ∧
          cfg.env.HasType lps.length Δ.toVCtx nc' T ∧
          (∀ e' w', cfg.env.HasType lps.length Δ.toVCtx e' ty' →
            cfg.env.IsDefEq lps.length Δ.toVCtx ty' T (.sort w') →
            cfg.env.IsDefEq lps.length Δ.toVCtx e' nc' ty')) →
      Q (ok, hv, nc, err, ()) m') →
    leanTcMkNullaryCnstrSpec Γc (cfg.rt, cfg.tc, iv, ty, np, ()) m Q (fun _ _ _ _ => False)
  expand_eta_struct_realizes : ∀ {Γc}, ExtSub Γext Γc →
    ∀ {H R A k Δ lps iv eType e indV eTy' e' Aty F m Q},
    LkExtFramed A F → (invH H R A Δ lps k ⋆ F) m →
    LiveInductValIn H iv indV → HeapReach H (rcSupp R) iv →
    IsEtaStructInEnv cfg.env cfg.lkenv indV →
    HeadIsConstH H eType indV.toConstantVal.name →
    denVOfH cfg.env cfg.lkenv lps H Δ eType eTy' → HeapReach H (rcSupp R) eType →
    denVOfH cfg.env cfg.lkenv lps H Δ e e' → HeapReach H (rcSupp R) e →
    cfg.env.HasType lps.length Δ.toVCtx e' eTy' → cfg.env.HasType lps.length Δ.toVCtx e' Aty →
    ExpDefEqQH cfg invH H R A k Δ lps e' Aty F Q →
    leanTcExpandEtaStructSpec Γc (cfg.rt, cfg.tc, iv, eType, e, ()) m Q (fun _ _ _ _ => False)
  to_cnstr_when_K_realizes : ∀ {Γc}, ExtSub Γext Γc →
    ∀ {H R A k Δ lps iv np e flags indV e' Aty F m Q},
    LkExtFramed A F → (invH H R A Δ lps k ⋆ F) m →
    LiveInductValIn H iv indV → HeapReach H (rcSupp R) iv →
    IsKTargetInEnv cfg.env cfg.lkenv indV → np.toNat = indV.numParams →
    denVOfH cfg.env cfg.lkenv lps H Δ e e' → HeapReach H (rcSupp R) e →
    cfg.env.HasType lps.length Δ.toVCtx e' Aty →
    MkNullaryOkH cfg invH Γc k Δ lps → LkInferOkH cfg invH Γc k Δ lps →
    LkWhnfOkH cfg invH Γc k Δ lps → LkWhnfCoreOkH cfg invH Γc k Δ lps →
    LkIsDefEqOkH cfg invH Γc k Δ lps →
    ExpDefEqQH cfg invH H R A k Δ lps e' Aty F Q →
    leanTcToCnstrWhenKSpec Γc (cfg.rt, cfg.tc, iv, np, e, flags, ()) m Q (fun _ _ _ _ => False)
  to_cnstr_when_structure_realizes : ∀ {Γc}, ExtSub Γext Γc →
    ∀ {H R A k Δ lps iv e flags indV e' Aty F m Q},
    LkExtFramed A F → (invH H R A Δ lps k ⋆ F) m →
    LiveInductValIn H iv indV → HeapReach H (rcSupp R) iv →
    cfg.lkenv.find? indV.toConstantVal.name = some (.inductInfo indV) →
    denVOfH cfg.env cfg.lkenv lps H Δ e e' → HeapReach H (rcSupp R) e →
    cfg.env.HasType lps.length Δ.toVCtx e' Aty →
    ExpandEtaOkH cfg invH Γc k Δ lps → LkInferOkH cfg invH Γc k Δ lps →
    LkWhnfOkH cfg invH Γc k Δ lps → LkWhnfCoreOkH cfg invH Γc k Δ lps →
    ExpDefEqQH cfg invH H R A k Δ lps e' Aty F Q →
    leanTcToCnstrWhenStructureSpec Γc (cfg.rt, cfg.tc, iv, e, flags, ()) m Q (fun _ _ _ _ => False)
  induct_rec_realizes : ∀ {Γc}, ExtSub Γext Γc →
    ∀ {H R A k Δ lps e cr cp e' Aty F m Q},
    LkExtFramed A F → (invH H R A Δ lps k ⋆ F) m →
    denVOfH cfg.env cfg.lkenv lps H Δ e e' → HeapReach H (rcSupp R) e →
    cfg.env.HasType lps.length Δ.toVCtx e' Aty →
    LkInferOkH cfg invH Γc k Δ lps → LkIsPropOkH cfg invH Γc k Δ lps →
    LkWhnfOkH cfg invH Γc k Δ lps → LkWhnfCoreOkH cfg invH Γc k Δ lps →
    ToCnstrWhenKOkH cfg invH Γc k Δ lps → ToCnstrWhenStructOkH cfg invH Γc k Δ lps →
    OptDefEqQH cfg invH H R A k Δ lps e' Aty F Q →
    leanTcInductiveReduceRecSpec Γc (cfg.rt, cfg.tc, e, cr, cp, ()) m Q (fun _ _ _ _ => False)

/-- Assemble ALL `13` non-`Infer` fields of `TcLowerDeepWhnfRecPartH` directly from `TcEnvMetaPure`,
`WhnfRecCicRules`, and `WhnfRecLowerExtH` (`0` axioms, `0` sorry)! -/
theorem tcLowerDeepWhnfRecPartH_of_lower {cfg invH Γext}
    (hmE : TcEnvMetaPure cfg.env cfg.lkenv) (hr : WhnfRecCicRules cfg.env cfg.lkenv)
    (hl : WhnfRecLowerExtH cfg invH Γext) :
    TcLowerDeepWhnfRecPartH cfg invH Γext where
  reduce_proj_core_realizes := fun hext => reduce_proj_core_deep_wp hmE hr hl hext
  reduce_bin_nat_op_realizes := fun hext => reduce_bin_nat_op_deep_wp hmE hr hl hext
  reduce_pow_realizes := fun hext => reduce_pow_deep_wp hmE hr hl hext
  reduce_shiftLeft_realizes := fun hext => reduce_shiftLeft_deep_wp hmE hr hl hext
  reduce_bin_nat_pred_realizes := fun hext => reduce_bin_nat_pred_deep_wp hmE hr hl hext
  reduce_nat_realizes := fun hext => reduce_nat_deep_wp hmE hr hl hext
  whnf_core_app_realizes := fun hext => whnf_core_app_deep_wp hmE hl hext
  quot_rec_realizes := fun hext => quot_rec_deep_wp hmE hr hl hext
  mk_nullary_cnstr_realizes := fun hext => mk_nullary_cnstr_deep_wp hl hext
  expand_eta_struct_realizes := fun hext => expand_eta_struct_deep_wp hmE hl hext
  to_cnstr_when_K_realizes := fun hext => to_cnstr_when_K_deep_wp hmE hl hext
  to_cnstr_when_structure_realizes := fun hext => to_cnstr_when_structure_deep_wp hmE hr hl hext
  induct_rec_realizes := fun hext => induct_rec_deep_wp hmE hr hl hext

/-- Concrete compiled-C0 instantiation of ALL `13` fields of `TcLowerDeepWhnfRecPartH` on
`TcConcreteInvH cfg` directly from all **40** real compiled C0 specs (`LkWhnfRecCompiledSpecs`) +
the remaining `21` guarded algebraic/allocating externs (`WhnfRecAlgExt`)! -/
theorem tcLowerDeepWhnfRecPartH_of_compiled {cfg Γext}
    (hmE : TcEnvMetaPure cfg.env cfg.lkenv) (hr : WhnfRecCicRules cfg.env cfg.lkenv)
    (hc : LkWhnfRecCompiledSpecs Γext) (ha : WhnfRecAlgExt cfg Γext) :
    TcLowerDeepWhnfRecPartH cfg (TcConcreteInvH cfg) Γext :=
  tcLowerDeepWhnfRecPartH_of_lower hmE hr (whnfRecLowerExtH_of_compiled hc ha)

/-- Exact caller-guard-free `reduce_proj_core` corollary on heap-indexed `invH`! -/
theorem reduce_proj_core_exact_deep {cfg invH Γext Γc}
    (hmE : TcEnvMetaPure cfg.env cfg.lkenv) (hr : WhnfRecCicRules cfg.env cfg.lkenv)
    (hl : WhnfRecLowerExtH cfg invH Γext) (hext : ExtSub Γext Γc)
    {H R A k Δ lps c sn idx snN idxN inner' innerTy c' proj' projTy Aty F m Q}
    (hFr : LkExtFramed A F) (hm : (invH H R A Δ lps k ⋆ F) m)
    (hd : denVOfH cfg.env cfg.lkenv lps H Δ c c') (hrc : HeapReach H (rcSupp R) c)
    (hsn : LiveNameIn H sn snN) (hrsn : HeapReach H (rcSupp R) sn) (hidx : idx.toNat = idxN)
    (hdeqC : cfg.env.IsDefEq lps.length Δ.toVCtx inner' c' innerTy)
    (htrP : TrProj cfg.env cfg.lkenv lps.length Δ.toVCtx snN idxN inner' innerTy proj' projTy)
    (hprojT : cfg.env.HasType lps.length Δ.toVCtx proj' Aty)
    (hWhnf : WhnfFnOkH cfg invH Γc k Δ lps)
    (hQ : OptDefEqQH cfg invH H R A k Δ lps proj' Aty F Q) :
    leanTcReduceProjCoreSpec Γc (cfg.rt, cfg.tc, c, sn, idx, ()) m Q (fun _ _ _ _ => False) :=
  reduce_proj_core_deep_wp hmE hr hl hext hFr hm hd hrc hsn hrsn hidx hdeqC htrP hprojT hWhnf hQ

/-- Exact caller-guard-free `reduce_nat` corollary taking unguarded binary `Nat` callees and
discharging all `4` operator guards automatically! -/
theorem reduce_nat_exact_deep {cfg invH Γext Γc}
    (hmE : TcEnvMetaPure cfg.env cfg.lkenv) (hr : WhnfRecCicRules cfg.env cfg.lkenv)
    (hl : WhnfRecLowerExtH cfg invH Γext) (hext : ExtSub Γext Γc)
    {H R A k Δ lps e e' Aty F m Q}
    (hFr : LkExtFramed A F) (hm : (invH H R A Δ lps k ⋆ F) m)
    (hd : denVOfH cfg.env cfg.lkenv lps H Δ e e') (hre : HeapReach H (rcSupp R) e)
    (heT : cfg.env.HasType lps.length Δ.toVCtx e' Aty)
    (hWhnf : WhnfFnOkH cfg invH Γc k Δ lps)
    (hBinNat : ∀ {H1 R1 A1 op x cs fnm a1E a2E x' T F1 m' Q'}, LkExtFramed A1 F1 →
      (invH H1 R1 A1 Δ lps k ⋆ F1) m' →
      LiveExprIn H1 x (.app (.app (.const fnm []) a1E) a2E) → HeapReach H1 (rcSupp R1) x →
      TrExprS cfg.env cfg.lkenv lps Δ (.app (.app (.const fnm []) a1E) a2E) x' →
      cfg.env.HasType lps.length Δ.toVCtx x' T → OptDefEqQH cfg invH H1 R1 A1 k Δ lps x' T F1 Q' →
      Γc "lean__tc_reduce_bin_nat_op" tBinNat tExpOE (cfg.rt, cfg.tc, op, x, cs, ()) m' Q'
        (fun _ _ _ _ => False))
    (hPow : ∀ {H1 R1 A1 x fnm a1E a2E x' T F1 m' Q'}, LkExtFramed A1 F1 →
      (invH H1 R1 A1 Δ lps k ⋆ F1) m' →
      LiveExprIn H1 x (.app (.app (.const fnm []) a1E) a2E) → HeapReach H1 (rcSupp R1) x →
      TrExprS cfg.env cfg.lkenv lps Δ (.app (.app (.const fnm []) a1E) a2E) x' →
      cfg.env.HasType lps.length Δ.toVCtx x' T → OptDefEqQH cfg invH H1 R1 A1 k Δ lps x' T F1 Q' →
      Γc "lean__tc_reduce_pow" t3 tExpOE (cfg.rt, cfg.tc, x, ()) m' Q' (fun _ _ _ _ => False))
    (hShl : ∀ {H1 R1 A1 x fnm a1E a2E x' T F1 m' Q'}, LkExtFramed A1 F1 →
      (invH H1 R1 A1 Δ lps k ⋆ F1) m' →
      LiveExprIn H1 x (.app (.app (.const fnm []) a1E) a2E) → HeapReach H1 (rcSupp R1) x →
      TrExprS cfg.env cfg.lkenv lps Δ (.app (.app (.const fnm []) a1E) a2E) x' →
      cfg.env.HasType lps.length Δ.toVCtx x' T → OptDefEqQH cfg invH H1 R1 A1 k Δ lps x' T F1 Q' →
      Γc "lean__tc_reduce_shiftLeft" t3 tExpOE (cfg.rt, cfg.tc, x, ()) m' Q' (fun _ _ _ _ => False))
    (hPred : ∀ {H1 R1 A1 op x fnm a1E a2E x' T F1 m' Q'}, LkExtFramed A1 F1 →
      (invH H1 R1 A1 Δ lps k ⋆ F1) m' →
      LiveExprIn H1 x (.app (.app (.const fnm []) a1E) a2E) → HeapReach H1 (rcSupp R1) x →
      TrExprS cfg.env cfg.lkenv lps Δ (.app (.app (.const fnm []) a1E) a2E) x' →
      cfg.env.HasType lps.length Δ.toVCtx x' T → OptDefEqQH cfg invH H1 R1 A1 k Δ lps x' T F1 Q' →
      Γc "lean__tc_reduce_bin_nat_pred" tBinPred tExpOE (cfg.rt, cfg.tc, op, x, ()) m' Q'
        (fun _ _ _ _ => False))
    (hQ : OptDefEqQH cfg invH H R A k Δ lps e' Aty F Q) :
    leanTcReduceNatSpec Γc (cfg.rt, cfg.tc, e, ()) m Q (fun _ _ _ _ => False) :=
  reduce_nat_deep_wp hmE hr hl hext hFr hm hd hre heT hWhnf
    (fun hF' hm' hd' hr' _ htr' hT' hQ' => hBinNat hF' hm' hd' hr' htr' hT' hQ')
    (fun hF' hm' hd' hr' _ htr' hT' hQ' => hPow hF' hm' hd' hr' htr' hT' hQ')
    (fun hF' hm' hd' hr' _ htr' hT' hQ' => hShl hF' hm' hd' hr' htr' hT' hQ')
    (fun hF' hm' hd' hr' _ htr' hT' hQ' => hPred hF' hm' hd' hr' htr' hT' hQ') hQ

/-! ## 3. Machine-Checked Obstruction Theorems (Candid Wave-C Interface Report) -/

/-- Deterministic C0 execution environment for binary `Nat` obstruction witnesses (`r0 ≠ 0` is
the faithfully computed literal/Bool result of `lk_reduce_nat_binop`). -/
@[expose] def obBinNatΓ (e ef a1 a2 v1 v2 r0 : BitVec 64) : Env
  | "lk_ctor_get", [.bits 64, .bits 32], [.bits 64], (o, idx, ()), m, Q, _ =>
    if o = e ∧ idx = 0#32 then Q (ef, ()) m
    else if o = ef ∧ idx = 1#32 then Q (a1, ()) m
    else if o = e ∧ idx = 1#32 then Q (a2, ()) m else False
  | "lean__tc_whnf", [.bits 64, .bits 64, .bits 64], [Ty.bool, .bits 64, .bits 32],
      (_, _, x, ()), m, Q, _ => Q (true, x, 0#32, ()) m
  | "lk_expr_to_nat_val", [.bits 64], [.bits 64], (x, ()), m, Q, _ =>
    Q (if x = a1 then v1 else v2, ()) m
  | "lk_reduce_nat_binop", [.bits 64, .bits 64, .bits 32, .bits 64, .bits 64], [.bits 64],
      _, m, Q, _ => Q (r0, ()) m
  | "lk_tc_get_count_arg", [.bits 64, .bits 64], [.bits 64], _, m, Q, _ => Q (1#64, ()) m
  | "lk_nat_size_in_bytes", [.bits 64], [.bits 64], _, m, Q, _ => Q (1#64, ()) m
  | "lk_dec", [.bits 64, .bits 64], [.bits 32], _, m, Q, _ => Q (0#32, ()) m
  | _, _, _, _, _, _, _ => False

private theorem ob_binNat_step {e ef a1 a2 v1 v2 r0 rt tc : BitVec 64} {m : Mem 64}
    {Q : Post tExpOE} (cont : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop)
    (hv1 : v1 ≠ 0#64) (hv2 : v2 ≠ 0#64) (ha12 : a2 ≠ a1) (heef : ef ≠ e)
    (h : cGet (obBinNatΓ e ef a1 a2 v1 v2 r0) e 0#32 (fun ef' =>
      cGet (obBinNatΓ e ef a1 a2 v1 v2 r0) ef' 1#32 (fun a1' =>
      cCall (obBinNatΓ e ef a1 a2 v1 v2 r0) "lean__tc_whnf" t3 tExpE (rt, tc, a1', ())
        (fun (ok1, arg1, err1, ()) m1 =>
          if ok1 = false then Q (false, false, 0#64, err1, ()) m1
          else cCall1 (obBinNatΓ e ef a1 a2 v1 v2 r0) "lk_expr_to_nat_val" t1 i64 (arg1, ())
            (fun w1 m2 =>
              if w1 = 0#64 then cDec (obBinNatΓ e ef a1 a2 v1 v2 r0) rt arg1
                (fun m' => Q (true, false, 0#64, 0#32, ()) m') m2
              else cGet (obBinNatΓ e ef a1 a2 v1 v2 r0) e 1#32 (fun a2' =>
                cCall (obBinNatΓ e ef a1 a2 v1 v2 r0) "lean__tc_whnf" t3 tExpE (rt, tc, a2', ())
                  (fun (ok2, arg2, err2, ()) m3 =>
                    if ok2 = false then cDec (obBinNatΓ e ef a1 a2 v1 v2 r0) rt arg1
                      (fun m' => Q (false, false, 0#64, err2, ()) m') m3
                    else cCall1 (obBinNatΓ e ef a1 a2 v1 v2 r0) "lk_expr_to_nat_val" t1 i64
                      (arg2, ()) (fun w2 m4 =>
                        if w2 = 0#64 then cDec (obBinNatΓ e ef a1 a2 v1 v2 r0) rt arg2
                          (cDec (obBinNatΓ e ef a1 a2 v1 v2 r0) rt arg1
                            (fun m' => Q (true, false, 0#64, 0#32, ()) m')) m4
                        else cont arg1 arg2 w1 w2 m4) m3)) m2) m1))) m) :
    cont a1 a2 v1 v2 m := by
  rcases h with ⟨P0, h0, h0'⟩
  change (if e = e ∧ 0#32 = 0#32 then P0 (ef, ()) m else _) at h0
  rw [ite_eq_left ⟨rfl, rfl⟩] at h0
  rcases h0' _ _ h0 with ⟨P1, h1, h1'⟩
  change (if ef = e ∧ 1#32 = 0#32 then P1 (ef, ()) m
    else if ef = ef ∧ 1#32 = 1#32 then P1 (a1, ()) m else _) at h1
  rw [ite_eq_right (fun h => heef h.1), ite_eq_left ⟨rfl, rfl⟩] at h1
  rcases h1' _ _ h1 with ⟨P2, h2, h2'⟩; change P2 (true, a1, 0#32, ()) m at h2
  have h3 := h2' _ _ h2; dsimp only at h3; rw [ite_eq_right (by decide)] at h3
  rcases h3 with ⟨P3, h3, h3'⟩
  change P3 (if a1 = a1 then v1 else v2, ()) m at h3; rw [ite_eq_left rfl] at h3
  have h4 := h3' _ _ h3; dsimp only at h4; rw [ite_eq_right hv1] at h4
  rcases h4 with ⟨P4, h4, h4'⟩
  change (if e = e ∧ 1#32 = 0#32 then P4 (ef, ()) m
    else if e = ef ∧ 1#32 = 1#32 then P4 (a1, ()) m
    else if e = e ∧ 1#32 = 1#32 then P4 (a2, ()) m else False) at h4
  rw [ite_eq_right (fun h => by cases h.2), ite_eq_right (fun h => heef h.1.symm),
    ite_eq_left ⟨rfl, rfl⟩] at h4
  rcases h4' _ _ h4 with ⟨P5, h5, h5'⟩; change P5 (true, a2, 0#32, ()) m at h5
  have h6 := h5' _ _ h5; dsimp only at h6; rw [ite_eq_right (by decide)] at h6
  rcases h6 with ⟨P6, h6, h6'⟩
  change P6 (if a2 = a1 then v1 else v2, ()) m at h6; rw [ite_eq_right ha12] at h6
  have h7 := h6' _ _ h6; dsimp only at h7; rw [ite_eq_right hv2] at h7; exact h7

private theorem ob_binNat_finish {e ef a1 a2 v1 v2 r0 rt tc : BitVec 64} {op32 : BitVec 32}
    {m : Mem 64} {Q : Post tExpOE} (hr0 : r0 ≠ 0#64)
    (h : mTcStPool tc (fun _ pool =>
      cCall1 (obBinNatΓ e ef a1 a2 v1 v2 r0) "lk_reduce_nat_binop" [i64, i64, i32, i64, i64] i64
        (rt, pool, op32, v1, v2, ()) (fun rRaw =>
          mAdoptExpr (obBinNatΓ e ef a1 a2 v1 v2 r0) tc rRaw
            (fun ec => cDec (obBinNatΓ e ef a1 a2 v1 v2 r0) rt a2
              (cDec (obBinNatΓ e ef a1 a2 v1 v2 r0) rt a1
                (fun m' => Q (false, false, 0#64, ec, ()) m')))
            (fun res => cDec (obBinNatΓ e ef a1 a2 v1 v2 r0) rt a2
              (cDec (obBinNatΓ e ef a1 a2 v1 v2 r0) rt a1
                (fun m' => Q (true, true, res, 0#32, ()) m'))))) m) :
    Q (true, true, r0, 0#32, ()) m := by
  rcases h with ⟨_, _, _, _, _, _, P1, h1, h1'⟩; change P1 (r0, ()) m at h1
  have h2 := h1' _ _ h1; dsimp only [mAdoptExpr] at h2; rw [ite_eq_right hr0] at h2
  rcases h2 with ⟨P2, h2, h2'⟩; change P2 (0#32, ()) m at h2
  rcases h2' _ _ h2 with ⟨P3, h3, h3'⟩; change P3 (0#32, ()) m at h3
  exact h3' _ _ h3

/-- **Obstruction 1 (`reduce_bin_nat_op`):** unguarded `TcLowerDeepInv.reduce_bin_nat_op_realizes`
called with `op = 3#32` (`sub`) on `e = Nat.add 1 1` (`≡ 2`) returns `0`, deriving `2 ≡ 0 : Nat`!
-/
theorem obstruct_unguarded_bin_nat_op {env : SpecVEnv} {lkenv : LkEnv} {den : TcDen}
    {e ef a1 a2 v1 v2 r0 rt tc : BitVec 64} {e' : VExpr} {m : Mem 64}
    (hv1 : v1 ≠ 0#64) (hv2 : v2 ≠ 0#64) (hr0 : r0 ≠ 0#64) (ha12 : a2 ≠ a1) (heef : ef ≠ e)
    (heVal : env.IsDefEq 0 [] e' (trNatLit 2) (.const vNameNat []))
    (hr0Uniq : ∀ r', denVOf env lkenv [] den.expr .empty r0 r' → r' = trNatLit 0)
    (hspec : leanTcReduceBinNatOpSpec (obBinNatΓ e ef a1 a2 v1 v2 r0)
      (rt, tc, 3#32, e, false, ()) m
      (fun (ok, hv, r, _, _) _ => ok = true → hv = true →
        ∃ r', denVOf env lkenv [] den.expr .empty r r' ∧
          env.IsDefEq 0 [] e' r' (.const vNameNat [])) (fun _ _ _ _ => False)) :
    env.IsDefEq 0 [] (trNatLit 2) (trNatLit 0) (.const vNameNat []) := by
  let Q0 : Post tExpOE := fun (ok, hv, r, _, _) _ => ok = true → hv = true →
    ∃ r', denVOf env lkenv [] den.expr .empty r r' ∧ env.IsDefEq 0 [] e' r' (.const vNameNat [])
  dsimp only [leanTcReduceBinNatOpSpec] at hspec
  have hstep := ob_binNat_step (Q := Q0) (fun arg1 arg2 w1 w2 =>
    mTcStPool tc (fun _ pool =>
      cCall1 (obBinNatΓ e ef a1 a2 v1 v2 r0) "lk_reduce_nat_binop" [i64, i64, i32, i64, i64] i64
        (rt, pool, 3#32, w1, w2, ()) (fun rRaw =>
          mAdoptExpr (obBinNatΓ e ef a1 a2 v1 v2 r0) tc rRaw
            (fun ec => cDec (obBinNatΓ e ef a1 a2 v1 v2 r0) rt arg2
              (cDec (obBinNatΓ e ef a1 a2 v1 v2 r0) rt arg1
                (fun m' => Q0 (false, false, 0#64, ec, ()) m')))
            (fun res m5 =>
              let retOk (m6 : Mem 64) : Prop :=
                cDec (obBinNatΓ e ef a1 a2 v1 v2 r0) rt arg2
                  (cDec (obBinNatΓ e ef a1 a2 v1 v2 r0) rt arg1
                    (fun m' => Q0 (true, true, res, 0#32, ()) m')) m6
              if false = true then
                cGet (obBinNatΓ e ef a1 a2 v1 v2 r0) res 0#32 (fun lit =>
                  cGet (obBinNatΓ e ef a1 a2 v1 v2 r0) lit 0#32 (fun rnat =>
                    cCall1 (obBinNatΓ e ef a1 a2 v1 v2 r0) "lk_nat_size_in_bytes" t1 i64 (rnat, ())
                      (fun nb => cCall1 (obBinNatΓ e ef a1 a2 v1 v2 r0) "lk_tc_check_nat_size"
                        t2 i32 (tc, nb, ()) (fun ok m6 =>
                          if ok = 0#32 then
                            mRd32 (tc + 72#64) (fun ec =>
                              cDec (obBinNatΓ e ef a1 a2 v1 v2 r0) rt res
                                (cDec (obBinNatΓ e ef a1 a2 v1 v2 r0) rt arg2
                                  (cDec (obBinNatΓ e ef a1 a2 v1 v2 r0) rt arg1
                                    (fun m' => Q0 (false, false, 0#64, ec, ()) m')))) m6
                          else retOk m6)))) m5
              else retOk m5)))) hv1 hv2 ha12 heef hspec
  simp only [Bool.false_eq_true, ↓reduceIte] at hstep
  obtain ⟨r', hdr', hdeq⟩ := (ob_binNat_finish hr0 hstep) rfl rfl
  exact .trans (.symm heVal) (hr0Uniq r' hdr' ▸ hdeq)

/-- **Obstruction 2 (`reduce_pow`):** unguarded `TcLowerDeepInv.reduce_pow_realizes` on
`e = Nat.add 0 1` (`≡ 1`, with `v1 = 1#64 = lkBox 0`, `v2 = 3#64 = lkBox 1`) returns `0 ^ 1 = 0`,
deriving `1 ≡ 0 : Nat`! -/
theorem obstruct_unguarded_pow {env : SpecVEnv} {lkenv : LkEnv} {den : TcDen}
    {e ef a1 a2 v1 v2 r0 rt tc : BitVec 64} {e' : VExpr} {m : Mem 64}
    (hv1 : v1 ≠ 0#64) (hv2 : v2 ≠ 0#64) (hr0 : r0 ≠ 0#64) (ha12 : a2 ≠ a1) (heef : ef ≠ e)
    (hv1Zero : v1 = lkBox 0#64)
    (heVal : env.IsDefEq 0 [] e' (trNatLit 1) (.const vNameNat []))
    (hr0Uniq : ∀ r', denVOf env lkenv [] den.expr .empty r0 r' → r' = trNatLit 0)
    (hspec : leanTcReducePowSpec (obBinNatΓ e ef a1 a2 v1 v2 r0) (rt, tc, e, ()) m
      (fun (ok, hv, r, _, _) _ => ok = true → hv = true →
        ∃ r', denVOf env lkenv [] den.expr .empty r r' ∧
          env.IsDefEq 0 [] e' r' (.const vNameNat [])) (fun _ _ _ _ => False)) :
    env.IsDefEq 0 [] (trNatLit 1) (trNatLit 0) (.const vNameNat []) := by
  let Q0 : Post tExpOE := fun (ok, hv, r, _, _) _ => ok = true → hv = true →
    ∃ r', denVOf env lkenv [] den.expr .empty r r' ∧ env.IsDefEq 0 [] e' r' (.const vNameNat [])
  dsimp only [leanTcReducePowSpec] at hspec
  have hstep := ob_binNat_step (Q := Q0) (fun arg1 arg2 base exp =>
    cCall1 (obBinNatΓ e ef a1 a2 v1 v2 r0) "lk_tc_get_count_arg" t2 i64 (tc, exp, ())
      (fun k m5 =>
        let doPow (m6 : Mem 64) : Prop :=
          mTcStPool tc (fun _ pool =>
            cCall1 (obBinNatΓ e ef a1 a2 v1 v2 r0) "lk_reduce_nat_binop"
              [i64, i64, i32, i64, i64] i64 (rt, pool, 8#32, base, exp, ()) (fun rRaw =>
                mAdoptExpr (obBinNatΓ e ef a1 a2 v1 v2 r0) tc rRaw
                  (fun ec => cDec (obBinNatΓ e ef a1 a2 v1 v2 r0) rt arg2
                    (cDec (obBinNatΓ e ef a1 a2 v1 v2 r0) rt arg1
                      (fun m' => Q0 (false, false, 0#64, ec, ()) m')))
                  (fun res => cDec (obBinNatΓ e ef a1 a2 v1 v2 r0) rt arg2
                    (cDec (obBinNatΓ e ef a1 a2 v1 v2 r0) rt arg1
                      (fun m' => Q0 (true, true, res, 0#32, ()) m'))))) m6
        if k = 0xFFFFFFFFFFFFFFFF#64 then
          mRd32 (tc + 72#64) (fun ec => cDec (obBinNatΓ e ef a1 a2 v1 v2 r0) rt arg2
            (cDec (obBinNatΓ e ef a1 a2 v1 v2 r0) rt arg1
              (fun m' => Q0 (false, false, 0#64, ec, ()) m'))) m5
        else if base ≠ 1#64 ∧ base ≠ 3#64 ∧ k ≠ 0#64 then
          cCall1 (obBinNatΓ e ef a1 a2 v1 v2 r0) "lk_nat_size_in_bytes" t1 i64 (base, ())
            (fun bsz => mRd64 (tc + 112#64) (fun maxSz m6 =>
              if (maxSz / k).ult bsz = true then
                mTcFail (obBinNatΓ e ef a1 a2 v1 v2 r0) tc 16#32 0#64 0#64 0#64
                  (fun ec => cDec (obBinNatΓ e ef a1 a2 v1 v2 r0) rt arg2
                    (cDec (obBinNatΓ e ef a1 a2 v1 v2 r0) rt arg1
                      (fun m' => Q0 (false, false, 0#64, ec, ()) m'))) m6
              else doPow m6)) m5
        else doPow m5)) hv1 hv2 ha12 heef hspec
  rcases hstep with ⟨P1, h1, h1'⟩; change P1 (1#64, ()) m at h1
  have h2 := h1' _ _ h1; dsimp only at h2
  have hv1Eq1 : v1 = 1#64 := hv1Zero.trans (by decide)
  rw [ite_eq_right (by decide), ite_eq_right (fun h => h.1 hv1Eq1)] at h2
  obtain ⟨r', hdr', hdeq⟩ := (ob_binNat_finish hr0 h2) rfl rfl
  exact .trans (.symm heVal) (hr0Uniq r' hdr' ▸ hdeq)

/-- **Obstruction 3 (`reduce_shiftLeft`):** unguarded `TcLowerDeepInv.reduce_shiftLeft_realizes`
on `e = Nat.add 0 1` (`≡ 1`, with `v1 = 1#64 = lkBox 0`, `v2 = 3#64 = lkBox 1`) returns
`0 <<< 1 = 0`, deriving `1 ≡ 0 : Nat`! -/
theorem obstruct_unguarded_shiftLeft {env : SpecVEnv} {lkenv : LkEnv} {den : TcDen}
    {e ef a1 a2 v1 v2 r0 rt tc : BitVec 64} {e' : VExpr} {m : Mem 64}
    (hv1 : v1 ≠ 0#64) (hv2 : v2 ≠ 0#64) (hr0 : r0 ≠ 0#64) (ha12 : a2 ≠ a1) (heef : ef ≠ e)
    (hv1Zero : v1 = lkBox 0#64)
    (heVal : env.IsDefEq 0 [] e' (trNatLit 1) (.const vNameNat []))
    (hr0Uniq : ∀ r', denVOf env lkenv [] den.expr .empty r0 r' → r' = trNatLit 0)
    (hspec : leanTcReduceShiftLeftSpec (obBinNatΓ e ef a1 a2 v1 v2 r0) (rt, tc, e, ()) m
      (fun (ok, hv, r, _, _) _ => ok = true → hv = true →
        ∃ r', denVOf env lkenv [] den.expr .empty r r' ∧
          env.IsDefEq 0 [] e' r' (.const vNameNat [])) (fun _ _ _ _ => False)) :
    env.IsDefEq 0 [] (trNatLit 1) (trNatLit 0) (.const vNameNat []) := by
  let Q0 : Post tExpOE := fun (ok, hv, r, _, _) _ => ok = true → hv = true →
    ∃ r', denVOf env lkenv [] den.expr .empty r r' ∧ env.IsDefEq 0 [] e' r' (.const vNameNat [])
  dsimp only [leanTcReduceShiftLeftSpec] at hspec
  have hstep := ob_binNat_step (Q := Q0) (fun arg1 arg2 v sh m4 =>
    let doShl (m5 : Mem 64) : Prop :=
      mTcStPool tc (fun _ pool =>
        cCall1 (obBinNatΓ e ef a1 a2 v1 v2 r0) "lk_reduce_nat_binop"
          [i64, i64, i32, i64, i64] i64 (rt, pool, 14#32, v, sh, ()) (fun rRaw =>
            mAdoptExpr (obBinNatΓ e ef a1 a2 v1 v2 r0) tc rRaw
              (fun ec => cDec (obBinNatΓ e ef a1 a2 v1 v2 r0) rt arg2
                (cDec (obBinNatΓ e ef a1 a2 v1 v2 r0) rt arg1
                  (fun m' => Q0 (false, false, 0#64, ec, ()) m')))
              (fun res => cDec (obBinNatΓ e ef a1 a2 v1 v2 r0) rt arg2
                (cDec (obBinNatΓ e ef a1 a2 v1 v2 r0) rt arg1
                  (fun m' => Q0 (true, true, res, 0#32, ()) m'))))) m5
    if v ≠ 1#64 then
      cCall1 (obBinNatΓ e ef a1 a2 v1 v2 r0) "lk_tc_get_count_arg" t2 i64 (tc, sh, ())
        (fun k m5 =>
          if k = 0xFFFFFFFFFFFFFFFF#64 then
            mRd32 (tc + 72#64) (fun ec => cDec (obBinNatΓ e ef a1 a2 v1 v2 r0) rt arg2
              (cDec (obBinNatΓ e ef a1 a2 v1 v2 r0) rt arg1
                (fun m' => Q0 (false, false, 0#64, ec, ()) m'))) m5
          else cCall1 (obBinNatΓ e ef a1 a2 v1 v2 r0) "lk_nat_size_in_bytes" t1 i64 (v, ())
            (fun bsz => mRd64 (tc + 112#64) (fun maxSz m6 =>
              let extra := (k >>> 3#64) + 1#64
              if maxSz.ult bsz = true ∨ (maxSz - bsz).ult extra = true then
                mTcFail (obBinNatΓ e ef a1 a2 v1 v2 r0) tc 16#32 0#64 0#64 0#64
                  (fun ec => cDec (obBinNatΓ e ef a1 a2 v1 v2 r0) rt arg2
                    (cDec (obBinNatΓ e ef a1 a2 v1 v2 r0) rt arg1
                      (fun m' => Q0 (false, false, 0#64, ec, ()) m'))) m6
              else doShl m6)) m5) m4
    else doShl m4) hv1 hv2 ha12 heef hspec
  have hv1Eq1 : v1 = 1#64 := hv1Zero.trans (by decide)
  dsimp only at hstep; rw [ite_eq_right (fun h => h hv1Eq1)] at hstep
  obtain ⟨r', hdr', hdeq⟩ := (ob_binNat_finish hr0 hstep) rfl rfl
  exact .trans (.symm heVal) (hr0Uniq r' hdr' ▸ hdeq)

/-- **Obstruction 4 (`reduce_bin_nat_pred`):** unguarded `reduce_bin_nat_pred_realizes` called
with `op = 10#32` (`ble`) on `e = Nat.beq 0 1` (`≡ Bool.false`) returns `Bool.true`! -/
theorem obstruct_unguarded_bin_nat_pred {env : SpecVEnv} {lkenv : LkEnv} {den : TcDen}
    {e ef a1 a2 v1 v2 r0 rt tc : BitVec 64} {e' : VExpr} {m : Mem 64}
    (hv1 : v1 ≠ 0#64) (hv2 : v2 ≠ 0#64) (hr0 : r0 ≠ 0#64) (ha12 : a2 ≠ a1) (heef : ef ≠ e)
    (heVal : env.IsDefEq 0 [] e' (vBoolCtor false) (.const vNameBool []))
    (hr0Uniq : ∀ r', denVOf env lkenv [] den.expr .empty r0 r' → r' = vBoolCtor true)
    (hspec : leanTcReduceBinNatPredSpec (obBinNatΓ e ef a1 a2 v1 v2 r0)
      (rt, tc, 10#32, e, ()) m
      (fun (ok, hv, r, _, _) _ => ok = true → hv = true →
        ∃ r', denVOf env lkenv [] den.expr .empty r r' ∧
          env.IsDefEq 0 [] e' r' (.const vNameBool [])) (fun _ _ _ _ => False)) :
    env.IsDefEq 0 [] (vBoolCtor false) (vBoolCtor true) (.const vNameBool []) := by
  let Q0 : Post tExpOE := fun (ok, hv, r, _, _) _ => ok = true → hv = true →
    ∃ r', denVOf env lkenv [] den.expr .empty r r' ∧ env.IsDefEq 0 [] e' r' (.const vNameBool [])
  dsimp only [leanTcReduceBinNatPredSpec] at hspec
  have hstep := ob_binNat_step (Q := Q0) (fun arg1 arg2 w1 w2 =>
    mTcStPool tc (fun _ pool =>
      cCall1 (obBinNatΓ e ef a1 a2 v1 v2 r0) "lk_reduce_nat_binop"
        [i64, i64, i32, i64, i64] i64 (rt, pool, 10#32, w1, w2, ()) (fun rRaw =>
          mAdoptExpr (obBinNatΓ e ef a1 a2 v1 v2 r0) tc rRaw
            (fun ec => cDec (obBinNatΓ e ef a1 a2 v1 v2 r0) rt arg2
              (cDec (obBinNatΓ e ef a1 a2 v1 v2 r0) rt arg1
                (fun m' => Q0 (false, false, 0#64, ec, ()) m')))
            (fun res => cDec (obBinNatΓ e ef a1 a2 v1 v2 r0) rt arg2
              (cDec (obBinNatΓ e ef a1 a2 v1 v2 r0) rt arg1
                (fun m' => Q0 (true, true, res, 0#32, ()) m')))))) hv1 hv2 ha12 heef hspec
  obtain ⟨r', hdr', hdeq⟩ := (ob_binNat_finish hr0 hstep) rfl rfl
  exact .trans (.symm heVal) (hr0Uniq r' hdr' ▸ hdeq)

/-- Deterministic C0 execution environment for `mk_nullary_cnstr` & `expand_eta_struct`
obstruction witnesses returning nullary constructor `nc ≠ 0#64` (e.g. `Bool.false`). -/
@[expose] def obRecΓ (nc : BitVec 64) : Env
  | "lk_expr_get_app_num_args", [.bits 64], [.bits 64], _, m, Q, _ => Q (0#64, ()) m
  | "lk_obj_tag", [.bits 64], [.bits 32], _, m, Q, _ => Q (4#32, ()) m
  | "lk_induct_val_ctors", [.bits 64], [.bits 64], _, m, Q, _ => Q (2#64, ()) m
  | "lk_list_head", [.bits 64], [.bits 64], _, m, Q, _ => Q (4#64, ()) m
  | "lk_env_find_rt", [.bits 64, .bits 64, .bits 64, .bits 64], [.bits 64], _, m, Q, _ =>
    Q (6#64, ()) m
  | "lk_cinfo_is_ctor", [.bits 64], [.bits 32], _, m, Q, _ => Q (1#32, ()) m
  | "lk_cinfo_val", [.bits 64], [.bits 64], _, m, Q, _ => Q (8#64, ()) m
  | "lk_ctor_val_nparams", [.bits 64], [.bits 64], _, m, Q, _ => Q (1#64, ()) m
  | "lk_ctor_val_nfields", [.bits 64], [.bits 64], _, m, Q, _ => Q (1#64, ()) m
  | "lk_nat_to_u64_sat", [.bits 64], [.bits 64], _, m, Q, _ => Q (0#64, ()) m
  | "lk_ctor_get", [.bits 64, .bits 32], [.bits 64], _, m, Q, _ => Q (1#64, ()) m
  | "lk_inc", [.bits 64], [], _, m, Q, _ => Q () m
  | "lk_expr_mk_const", [.bits 64, .bits 64, .bits 64], [.bits 64], _, m, Q, _ => Q (nc, ()) m
  | "lk_tc_mk_app_slice", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64],
      _, m, Q, _ => Q (nc, ()) m
  | "lk_dec", [.bits 64, .bits 64], [.bits 32], _, m, Q, _ => Q (0#32, ()) m
  | "lk_tc_u64_vec_free", [.bits 64, .bits 64], [], _, m, Q, _ => Q () m
  | _, _, _, _, _, _, _ => False

/-- **Obstruction 5 (`mk_nullary_cnstr`):** unguarded `TcLowerDeepInv.mk_nullary_cnstr_realizes`
called on `ty = Bool` with `iv = Bool` returns `nc = Bool.false`, deriving `Bool.true ≡ Bool.false`!
-/
theorem obstruct_unguarded_mk_nullary_cnstr {env : SpecVEnv} {lkenv : LkEnv} {den : TcDen}
    {rt tc iv ty nc : BitVec 64} {m : Mem 64} (hnc0 : nc ≠ 0#64) (hty0 : ty ≠ 0#64)
    (hTrueT : env.HasType 0 [] (vBoolCtor true) (.const vNameBool []))
    (hFalseUniq : ∀ ncE nc' T, den.expr nc ncE → TrExprS env lkenv [] .empty ncE nc' →
      env.HasType 0 [] nc' T → nc' = vBoolCtor false ∧
        ∃ w, env.IsDefEq 0 [] (.const vNameBool []) T (.sort w))
    (hspec : leanTcMkNullaryCnstrSpec (obRecΓ nc) (rt, tc, iv, ty, 0#64, ()) m
      (fun (ok, hv, r, _, _) _ => ok = true → hv = true → ∃ ncE nc' T,
        den.expr r ncE ∧ TrExprS env lkenv [] .empty ncE nc' ∧ env.HasType 0 [] nc' T ∧
        (∀ x' w', env.HasType 0 [] x' (.const vNameBool []) →
          env.IsDefEq 0 [] (.const vNameBool []) T (.sort w') →
          env.IsDefEq 0 [] x' nc' (.const vNameBool []))) (fun _ _ _ _ => False)) :
    env.IsDefEq 0 [] (vBoolCtor true) (vBoolCtor false) (.const vNameBool []) := by
  dsimp only [leanTcMkNullaryCnstrSpec, collectAppArgsSpec] at hspec
  rcases hspec with ⟨_, h1, h1'⟩; dsimp only [obRecΓ, i64, t1] at h1
  have h2 := h1' _ _ h1; dsimp only at h2; rw [ite_eq_left rfl, ite_eq_right hty0] at h2
  rcases h2 with ⟨_, h2, h2'⟩; dsimp only [obRecΓ, i64, i32, t1] at h2
  have h3 := h2' _ _ h2; dsimp only at h3; rw [ite_eq_right (by decide)] at h3
  rcases h3 with ⟨_, h3, h3'⟩; dsimp only [obRecΓ, i64, t1] at h3
  have h4 := h3' _ _ h3; dsimp only at h4; rw [ite_eq_right (by decide)] at h4
  rcases h4 with ⟨_, h4, h4'⟩; dsimp only [obRecΓ, i64, t1] at h4
  rcases h4' _ _ h4 with ⟨_, h5, h5'⟩; dsimp only [obRecΓ, i64, i32, t1] at h5
  rcases h5' _ _ h5 with ⟨_, h6, h6'⟩; dsimp only [obRecΓ, i64, t1] at h6
  rcases h6' _ _ h6 with ⟨_, h7, h7'⟩; dsimp only [obRecΓ, i64, t1] at h7
  rcases h7' _ _ h7 with ⟨_, h8, h8'⟩; dsimp only [obRecΓ, i64, t3, t1] at h8
  have h9 := h8' _ _ h8; dsimp only [mAdoptExpr] at h9; rw [ite_eq_right hnc0] at h9
  rcases h9 with ⟨_, h9, h9'⟩; dsimp only [obRecΓ, i64, t5, t1] at h9
  have h10 := h9' _ _ h9; dsimp only at h10; rw [ite_eq_right hnc0] at h10
  rcases h10 with ⟨_, h10, h10'⟩; dsimp only [obRecΓ, i64, i32, t2] at h10
  rcases h10' _ _ h10 with ⟨_, h11, h11'⟩; dsimp only [obRecΓ, i64, t2] at h11
  obtain ⟨ncE, nc', T, hdNc, htrNc, hncT, hKeq⟩ := (h11' _ _ h11) rfl rfl
  obtain ⟨rfl, w, hBoolEq⟩ := hFalseUniq ncE nc' T hdNc htrNc hncT
  exact hKeq (vBoolCtor true) w hTrueT hBoolEq

/-- **Obstruction 6 (`expand_eta_struct`):** unguarded `TcLowerDeepInv.expand_eta_struct_realizes`
called on `e = Bool.true : Bool` with a 0-field ctor (`Bool.false`) yields `Bool.true ≡ Bool.false`!
-/
theorem obstruct_unguarded_expand_eta_struct {env : SpecVEnv} {lkenv : LkEnv} {den : TcDen}
    {rt tc iv eType e nc : BitVec 64} {m : Mem 64} (hnc0 : nc ≠ 0#64) (heTy0 : eType ≠ 0#64)
    (hFalseUniq : ∀ r', denVOf env lkenv [] den.expr .empty nc r' → r' = vBoolCtor false)
    (hspec : leanTcExpandEtaStructSpec (obRecΓ nc) (rt, tc, iv, eType, e, ()) m
      (fun (ok, r, _, _) _ => ok = true → ∃ r', denVOf env lkenv [] den.expr .empty r r' ∧
        env.IsDefEq 0 [] (vBoolCtor true) r' (.const vNameBool [])) (fun _ _ _ _ => False)) :
    env.IsDefEq 0 [] (vBoolCtor true) (vBoolCtor false) (.const vNameBool []) := by
  dsimp only [leanTcExpandEtaStructSpec, collectAppArgsSpec, recEtaAfterCollect,
    recTcFindCinfo, recEtaAfterCtorCi, recExpandEtaLoop] at hspec
  rcases hspec with ⟨_, h1, h1'⟩; dsimp only [obRecΓ, i64, t1] at h1
  have h2 := h1' _ _ h1; dsimp only at h2; rw [ite_eq_left rfl, ite_eq_right heTy0] at h2
  rcases h2 with ⟨_, h2, h2'⟩; dsimp only [obRecΓ, i64, i32, t1] at h2
  have h3 := h2' _ _ h2; dsimp only at h3; rw [ite_eq_right (by decide)] at h3
  rcases h3 with ⟨_, h3, h3'⟩; dsimp only [obRecΓ, i64, t1] at h3
  have h4 := h3' _ _ h3; dsimp only at h4; rw [ite_eq_right (by decide)] at h4
  rcases h4 with ⟨_, h4, h4'⟩; dsimp only [obRecΓ, i64, t1] at h4
  rcases h4' _ _ h4 with ⟨_, _, _, envP, _, _, h5⟩; dsimp only at h5
  by_cases henv : envP ≠ 0#64
  · rw [ite_eq_left henv] at h5
    rcases h5 with ⟨_, _, _, _, _, _, _, h6, h6'⟩; dsimp only [obRecΓ, i64, t4, t1] at h6
    have h7 := h6' _ _ h6; dsimp only [recEtaAfterCtorCi] at h7; rw [ite_eq_right (by decide)] at h7
    rcases h7 with ⟨_, h7, h7'⟩; dsimp only [obRecΓ, i64, i32, t1] at h7
    have h8 := h7' _ _ h7; dsimp only at h8; rw [ite_eq_right (by decide)] at h8
    rcases h8 with ⟨_, h8, h8'⟩; dsimp only [obRecΓ, i64, t1] at h8
    rcases h8' _ _ h8 with ⟨_, h9, h9'⟩; dsimp only [obRecΓ, i64, t1] at h9
    rcases h9' _ _ h9 with ⟨_, h10, h10'⟩; dsimp only [obRecΓ, i64, t1] at h10
    rcases h10' _ _ h10 with ⟨_, h11, h11'⟩; dsimp only [obRecΓ, i64, t1] at h11
    rcases h11' _ _ h11 with ⟨_, h12, h12'⟩; dsimp only [obRecΓ, i64, t1] at h12
    rcases h12' _ _ h12 with ⟨_, h13, h13'⟩; dsimp only [obRecΓ, i64, i32, t1] at h13
    rcases h13' _ _ h13 with ⟨_, h14, h14'⟩; dsimp only [obRecΓ, i64, i32, t1] at h14
    rcases h14' _ _ h14 with ⟨_, h15, h15'⟩; dsimp only [obRecΓ, i64, t1] at h15
    rcases h15' _ _ h15 with ⟨_, h16, h16'⟩; dsimp only [obRecΓ, i64, t1] at h16
    rcases h16' _ _ h16 with ⟨_, h17, h17'⟩; dsimp only [obRecΓ, i64, t3, t1] at h17
    have h18 := h17' _ _ h17; dsimp only [mAdoptExpr] at h18; rw [ite_eq_right hnc0] at h18
    rcases h18 with ⟨_, h18, h18'⟩; dsimp only [obRecΓ, i64, t5, t1] at h18
    have h19 := h18' _ _ h18; dsimp only [mAdoptExpr] at h19; rw [ite_eq_right hnc0] at h19
    rcases h19 with ⟨_, h19, h19'⟩; dsimp only [obRecΓ, i64, i32, t2] at h19
    rcases h19' _ _ h19 with ⟨_, h20, h20'⟩; dsimp only [obRecΓ, i64, t2] at h20
    obtain ⟨r', hdr', hdeq⟩ := (h20' _ _ h20) rfl
    exact hFalseUniq r' hdr' ▸ hdeq
  · rw [ite_eq_right henv] at h5; dsimp only [recEtaAfterCtorCi] at h5; rw [ite_eq_left rfl] at h5
    rcases h5 with ⟨_, hf, _⟩; exact False.elim hf

/-- **Obstruction 7 (`quot_rec` unframed callee):** when `inv Δ lps k m := ∃ F, (invCore Δ lps k ⋆
F) m` hides the heap frame existentially, NO proof of unframed `TcLowerDeepInv.quot_rec_realizes`
can exist whenever `collectAppArgsSpec` allocates a fresh 6-slot buffer `data` disjoint from
`mCore`, because an unframed `lk_tc_whnf` callee is permitted to return `mCore` (`data + 24 ∉
mCore`), making `mRd64 (data + 24#64)` inside `leanTcQuotReduceBody` unsatisfiable (`False`)! -/
theorem obstruct_unframed_quot_rec {rt tc e data rawMk : BitVec 64} {m0 mBuf mCore : Mem 64}
    {Q : Post tExpOE} (hdata : data ≠ 0#64) (hmk0 : rawMk ≠ 0#64) (hmkNe : rawMk ≠ e)
    (hCoreErr : ∃ R, (cell (t := i32) (tc + 72#64) 0#32 ⋆ R) mCore)
    (hNoData : mCore.get? (data + 24#64) = none) :
    let Γc : Env := fun nm as rs xs m cont _ =>
      match nm, as, rs with
      | "lk_expr_get_app_fn", [.bits 64], [.bits 64] =>
        cont (if xs.1 = e then 10#64 else 11#64, ()) m
      | "lk_obj_tag", [.bits 64], [.bits 32] => cont (4#32, ()) m
      | "lk_ctor_get", [.bits 64, .bits 32], [.bits 64] =>
        cont (if xs.1 = 10#64 then 12#64 else 13#64, ()) m
      | "lk_tc_is_quot_name", [.bits 64], [.bits 32] =>
        cont (if xs.1 = 12#64 then 2#32 else 1#32, ()) m
      | "lk_expr_get_app_num_args", [.bits 64], [.bits 64] =>
        cont (if xs.1 = e then 6#64 else 3#64, ()) m
      | "lk_tc_u64_vec_alloc", [.bits 64, .bits 64, .bits 64], [.bits 64] => cont (data, ()) mBuf
      | "lk_tc_u64_vec_fill_fwd", [.bits 64, .bits 64, .bits 64], [.bits 64] =>
        cont (10#64, ()) mBuf
      | "lk_tc_whnf", [.bits 64, .bits 64], [.bits 64] => cont (rawMk, ()) mCore
      | _, _, _ => False
    ¬ leanTcQuotReduceRecSpec Γc (rt, tc, e, ()) m0 Q (fun _ _ _ _ => False) := by
  intro Γc hspec
  dsimp only [leanTcQuotReduceRecSpec, leanTcQuotReduceBody, collectAppArgsSpec,
    mAdoptTcRes] at hspec
  rcases hspec with ⟨P1, h1, h1'⟩; change P1 (if e = e then 10#64 else 11#64, ()) m0 at h1
  rw [ite_eq_left rfl] at h1
  rcases h1' _ _ h1 with ⟨P2, h2, h2'⟩; change P2 (4#32, ()) m0 at h2
  have h2b := h2' _ _ h2; dsimp only at h2b; rw [ite_eq_right (by decide)] at h2b
  rcases h2b with ⟨P3, h3, h3'⟩; change P3 (if 10#64 = 10#64 then 12#64 else 13#64, ()) m0 at h3
  rw [ite_eq_left rfl] at h3
  rcases h3' _ _ h3 with ⟨P4, h4, h4'⟩
  change P4 (if 12#64 = 12#64 then 2#32 else 1#32, ()) m0 at h4; rw [ite_eq_left rfl] at h4
  have h5 := h4' _ _ h4; dsimp only at h5; rw [ite_eq_right (by decide)] at h5
  rcases h5 with ⟨P5, h5, h5'⟩; change P5 (if e = e then 6#64 else 3#64, ()) m0 at h5
  rw [ite_eq_left rfl] at h5
  have h6 := h5' _ _ h5; dsimp only at h6; rw [ite_eq_right (by decide)] at h6
  rcases h6 with ⟨P6, h6, h6'⟩; change P6 (data, ()) mBuf at h6
  have h7 := h6' _ _ h6; dsimp only at h7; rw [ite_eq_right hdata] at h7
  rcases h7 with ⟨P7, h7, h7'⟩; change P7 (10#64, ()) mBuf at h7
  have h8 := h7' _ _ h7; dsimp only at h8
  rw [ite_eq_right (by decide), ite_eq_right (by decide)] at h8
  rcases h8 with ⟨_, _, _, P9, h9, h9'⟩; change P9 (rawMk, ()) mCore at h9
  rcases h9' _ _ h9 with ⟨err0, Re, hme, h10⟩
  obtain ⟨Rc0, hmc0⟩ := hCoreErr
  have herrEq : err0 = 0#32 := by
    have ha := loadVal_cell (by decide) hme
    have hb := loadVal_cell (by decide) hmc0
    rw [ha] at hb; injection hb
  dsimp only at h10; rw [herrEq, ite_eq_right (by decide), ite_eq_right hmk0] at h10
  rcases h10 with ⟨P11, h11, h11'⟩; change P11 (if rawMk = e then 10#64 else 11#64, ()) mCore at h11
  rw [ite_eq_right hmkNe] at h11
  rcases h11' _ _ h11 with ⟨P12, h12, h12'⟩; change P12 (4#32, ()) mCore at h12
  have h13 := h12' _ _ h12; dsimp only at h13; rw [ite_eq_right (by decide)] at h13
  rcases h13 with ⟨P13, h13, h13'⟩
  change P13 (if 11#64 = 10#64 then 12#64 else 13#64, ()) mCore at h13
  rw [ite_eq_right (by decide)] at h13
  rcases h13' _ _ h13 with ⟨P14, h14, h14'⟩
  change P14 (if 13#64 = 12#64 then 2#32 else 1#32, ()) mCore at h14
  rw [ite_eq_right (by decide)] at h14
  have h15 := h14' _ _ h14; dsimp only at h15; rw [ite_eq_right (by decide)] at h15
  rcases h15 with ⟨P15, h15, h15'⟩; change P15 (if rawMk = e then 6#64 else 3#64, ()) mCore at h15
  rw [ite_eq_right hmkNe] at h15
  have h16 := h15' _ _ h15; dsimp only at h16; rw [ite_eq_right (by decide)] at h16
  rcases h16 with ⟨v3, R3, hcell3, _⟩
  obtain ⟨mA, mB, hu, _, hmA, _⟩ := sep_iff.mp hcell3
  have hmem : data + 24#64 ∈ mA := by
    have : mA = (Int.toBytes 8 v3.toInt).At (data + 24#64) := hmA.symm
    rw [this, mem_At_iff]; exact ⟨0, by simp [Int.toBytes_length], by simp⟩
  have hmemC : data + 24#64 ∈ mCore := by
    rw [← hu]; exact Std.ExtHashMap.mem_union_iff.mpr (Or.inl hmem)
  rw [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_eq_some_getElem hmemC] at hNoData
  cases hNoData

/-! ## 4. Non-Empty-Heap Positive Non-Vacuity (`TcLowerDeepWhnfRecPartH` + `40` Compiled Specs) -/

/-- **Constructive Positive Non-Vacuity (`<= std3`, ZERO hypotheses on heap/specs!):**
Given only declarative CIC metatheory (`TcEnvMetaPure`, `WhnfRecCicRules`) on `WFStd3` `envEq`,
simultaneously inhabits:
1. All `13` heap-indexed fields of
   `TcLowerDeepWhnfRecPartH nvCfg (TcConcreteInvH nvCfg) nvCompiledΓ` discharged directly through
   `tcLowerDeepWhnfRecPartH_of_compiled` (`40/40` real compiled C0 specs + ZERO `False.elim`
   mocks!),
2. A concrete **non-empty** live `TcConcreteInvH` heap (`p1 ≠ 0#64`,
   `LiveExprIn H1 p1 (.sort .zero)`, `whnf_cache` mapped at `nvSt + 88#64`, extracted from
   verified `c0MultiHeapMod`), AND
3. Positive execution of `lkObjTagSpec`, `lkCtorGetSpec`, `lkIncSpec`, `lkDecExtSpec`,
   `lkTcU64Vec{Alloc,Free}Spec`, plus fresh heap object allocation `H1.insert p2 nvSort0Obj1`
   (`p2 ≠ p1`) and last-ref `LkWorklistDrop` preserving `p1`! -/
theorem nonvacuity_tcLowerDeepWhnfRecPartH_compiled
    (hmE : TcEnvMetaPure envEq nvLkEnv0) (hr : WhnfRecCicRules envEq nvLkEnv0) :
    TcLowerDeepWhnfRecPartH nvCfg (TcConcreteInvH nvCfg) nvCompiledΓ ∧
    (∃ (p1 : BitVec 64) (mLive : Mem 64),
      let H1 := LkHeapMap.empty.insert p1 nvSort0Obj
      p1 ≠ 0#64 ∧ H1 p1 = some nvSort0Obj ∧ LiveExprIn H1 p1 (.sort .zero) ∧
      TcConcreteInvH nvCfg H1 (rcAdd1 (fun _ => 0) p1) AllocMap.empty .empty [] 5 mLive) :=
  ⟨tcLowerDeepWhnfRecPartH_of_compiled hmE hr nv_compiledSpecs nv_algExt,
   nv_tcConcreteInvH_nonempty⟩

end

/-! ## `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 induct_rec_deep_wp
#assert_std3 TcLowerDeepWhnfRecPartH
#assert_std3 tcLowerDeepWhnfRecPartH_of_lower
#assert_std3 tcLowerDeepWhnfRecPartH_of_compiled
#assert_std3 reduce_proj_core_exact_deep
#assert_std3 reduce_nat_exact_deep
#assert_std3 obBinNatΓ
#assert_std3 obstruct_unguarded_bin_nat_op
#assert_std3 obstruct_unguarded_pow
#assert_std3 obstruct_unguarded_shiftLeft
#assert_std3 obstruct_unguarded_bin_nat_pred
#assert_std3 obRecΓ
#assert_std3 obstruct_unguarded_mk_nullary_cnstr
#assert_std3 obstruct_unguarded_expand_eta_struct
#assert_std3 obstruct_unframed_quot_rec
#assert_std3 nonvacuity_tcLowerDeepWhnfRecPartH_compiled

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWp
