/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeState
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgName2
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Option-B `SimpleInductV2` Uniform `v2HeapInv` Extern Specs & State Helpers
(`SingleFile/UnivV2SimpleIndSafeSpecs`)

Lightweight (`0` `SimpleInductV2` / `C0Stepper` imports, `0` ISA imports `#eval` guard, `<= std3`,
`100%` direct `#assert_std3`, **ZERO new `structure`/`inductive`/`class`/`abbrev .*Hyp`**)
specification layer defining:
1. Exact `ext` partition predicate `v2ExtFramedSplit` matching `MR 128` (`RawBaseFramedIn` +
   `SfTcMemSafeInvAtMemReachEx`) 1-to-1, plus `v2PlainTc5SafeEx`;
2. `v2FvarInLctx` helper ensuring `lk_lctx_find_decl` / `lk_lctx_get_type` succeed on live fvars;
3. Clean, uniform `v2HeapInv`-native `Spec` definitions + `SpecMono` proofs for every Layer-1 and
   Layer-2 extern called by `TcAdapters`, `Checks`, `Rec`, and `Entry`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeSpecs

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.Name Core.Level Core.ProofsTwoZone Core.ProofsCoreAlgName
open Core.ProofsCoreAlgName2
open Env.Decl Env.Spec Env.ProofsEnv
open TypeChecker.EngineWpState TypeChecker.EngineWpFullCic
open FullWpL1Env FullWpL1Env2 FullWpL2Plain FullWpL3Plain
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeBridgeWpBase
open UnivArenaTotalSafetyWpBase UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeDec
open UnivV2SimpleIndSafeState
open UnivTcCicEnvWpZoneEx (lkTwoZoneExt_to_liveHeapInv)
open UnivTcDefEqDeltaWpBase (LiveLevelsIn)
open UnivTcWhnfDeepWpBase (LkLiveObjAtH rcAdd1 rcSupp)
open UnivTcTotalTermBase (LiveLctxChainMemSafe LiveLctxEntryMemSafe)
open scoped LeanQbe.T.FC LeanQbe.T.BvHom

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2SimpleIndSafeSpecs leaked arch imports: {arch.toList}"

public section

/-! ## 1. Exact `MR 128` `ext` Partition & `v2PlainTc5SafeEx` -/

/-- Cache backing-buffer `AllocMap` for `LkDecodeTcStateData` (definitionally equal to
`lkDecodeTcCacheBufs`). -/
@[expose] def v2TcCacheBufs (td : LkDecodeTcStateData) : AllocMap :=
  let ins (m : AllocMap) (es : BitVec 64) (tok : Option Nat) : AllocMap :=
    if es = 0#64 then m else match tok with | some c => AllocMap.insert m es c | none => m
  ins (ins (ins (ins (ins (ins (ins AllocMap.empty
    td.c0.es td.c0.tokEs) td.c1.es td.c1.tokEs) td.c2.es td.c2.tokEs)
    td.c3.es td.c3.tokEs) td.c4.es td.c4.tokEs) td.s0.es td.s0.tokEs) td.s1.es td.s1.tokEs

/-- Exact `AllocMap` partition matching `MR 128`'s `RawBaseFramedIn` + `SfTcMemSafeInvAtMemReachEx`:
every raw allocation in `ext` is either one of the fixed TC/Env blocks (`tcRaw`, `stRaw`, `envRaw`,
`envData.es`), a live TC cache buffer in `td`, or framed inside the caller's outer memory `F`! -/
@[expose] def v2ExtFramedSplit (ext : AllocMap) (tcRaw stRaw envRaw : BitVec 64)
    (envData : LkDecodeEnvData) (td : LkDecodeTcStateData) (F : Mem 64 → Prop) : Prop :=
  ∀ q c, ext q = some c →
    (tcRaw ≠ 0#64 ∧ q = tcRaw) ∨ q = stRaw ∨ q = envRaw ∨
    (envData.es ≠ 0#64 ∧ q = envData.es) ∨
    v2TcCacheBufs td q = some c ∨ (∀ mF, F mF → q ∈ mF)

/-- Inserting a fresh `tcRaw` block into `ext` preserves `v2ExtFramedSplit`. -/
theorem v2ExtFramedSplit_insert_tc {ext : AllocMap} {tcRaw stRaw envRaw : BitVec 64} {cap : Nat}
    {envData : LkDecodeEnvData} {td : LkDecodeTcStateData} {F : Mem 64 → Prop}
    (htcNe : tcRaw ≠ 0#64) (h : v2ExtFramedSplit ext 0#64 stRaw envRaw envData td F) :
    v2ExtFramedSplit (AllocMap.insert ext tcRaw cap) tcRaw stRaw envRaw envData td F := by
  intro q c hq
  by_cases hqt : q = tcRaw
  · exact Or.inl ⟨htcNe, hqt⟩
  · simp only [AllocMap.insert, hqt, ↓reduceIte] at hq
    rcases h q c hq with ⟨h0, _⟩ | hr
    · exact absurd rfl h0
    · exact Or.inr hr

/-- Erasing `tcRaw` from `ext` preserves `v2ExtFramedSplit` with `tcRaw := 0#64`. -/
theorem v2ExtFramedSplit_erase_tc {ext : AllocMap} {tcRaw stRaw envRaw : BitVec 64}
    {envData : LkDecodeEnvData} {td : LkDecodeTcStateData} {F : Mem 64 → Prop}
    (h : v2ExtFramedSplit ext tcRaw stRaw envRaw envData td F) :
    v2ExtFramedSplit (AllocMap.erase ext tcRaw) 0#64 stRaw envRaw envData td F := by
  intro q c hq
  have hqt : q ≠ tcRaw := fun heq => by subst heq; simp [AllocMap.erase] at hq
  simp only [AllocMap.erase, hqt, ↓reduceIte] at hq
  rcases h q c hq with ⟨_, hEq⟩ | hr
  · exact absurd hEq hqt
  · exact Or.inr hr

/-- Exact `AllocMap` partition for `lk_env_add_const`: every raw allocation in `ext` is either
`envRaw`, the current hash-table backing buffer `envData.es` (when non-null), or framed inside
the caller's outer memory `F` (preventing exotic frames mentioning a freed pre-rehash buffer!). -/
@[expose] def v2EnvExtSplit (ext : AllocMap) (envRaw : BitVec 64) (envData : LkDecodeEnvData)
    (F : Mem 64 → Prop) : Prop :=
  ∀ q c, ext q = some c →
    q = envRaw ∨ (envData.es ≠ 0#64 ∧ q = envData.es) ∨ (∀ mF, F mF → q ∈ mF)

/-- Monotonicity of `v2EnvExtSplit` under domain-preserving frame rewrites. -/
theorem v2EnvExtSplit_mono {ext : AllocMap} {envRaw : BitVec 64} {envData : LkDecodeEnvData}
    {F1 F2 : Mem 64 → Prop} (h : v2EnvExtSplit ext envRaw envData F1)
    (hF : ∀ q, (∀ m1, F1 m1 → q ∈ m1) → ∀ m2, F2 m2 → q ∈ m2) :
    v2EnvExtSplit ext envRaw envData F2 := fun q c hq => by
  rcases h q c hq with rfl | hEs | h1
  · exact Or.inl rfl
  · exact Or.inr (Or.inl hEs)
  · exact Or.inr (Or.inr (hF q h1))

/-- Preserves `v2EnvExtSplit` across any `lk_env_add_const` transition (`ext → ext'`). -/
theorem v2EnvExtSplit_of_add {ext ext' : AllocMap} {envRaw : BitVec 64}
    {envData envData' : LkDecodeEnvData} {F : Mem 64 → Prop}
    (h : v2EnvExtSplit ext envRaw envData F)
    (hNew : ∀ q c, ext' q = some c → (envData'.es ≠ 0#64 ∧ q = envData'.es) ∨
      ((envData.es ≠ 0#64 → q ≠ envData.es) ∧ ext q = some c)) :
    v2EnvExtSplit ext' envRaw envData' F := fun q c hq => by
  rcases hNew q c hq with hEs' | ⟨hNe, hOld⟩
  · exact Or.inr (Or.inl hEs')
  · rcases h q c hOld with rfl | ⟨hne, rfl⟩ | hF
    · exact Or.inl rfl
    · exact absurd rfl (hNe hne)
    · exact Or.inr (Or.inr hF)

/-- Derives `LkExtFramed ext (envData.mem (H, ext) envRaw ⋆ F)` from `v2EnvExtSplit`. -/
theorem v2EnvExtSplit_to_extFramed {ext : AllocMap} {envRaw : BitVec 64} {H : LkHeapMap}
    {envData : LkDecodeEnvData} {F : Mem 64 → Prop}
    (h : v2EnvExtSplit ext envRaw envData F) :
    LkExtFramed ext (envData.mem (H, ext) envRaw ⋆ F) := by
  intro q c hq mx hmx
  rcases h q c hq with rfl | ⟨hne, rfl⟩ | hF
  · refine sep_mem_of_left hmx fun _ hm => ?_
    unfold LkDecodeEnvData.mem at hm
    by_cases hes : envData.es = 0#64
    · rw [ite_eq_left hes] at hm
      have h1 := hm.2.2; unfold lkEnvFullMem lkEnvStructMem at h1
      exact sep_mem_of_left (by fperm h1 : (cell64 q 0#64 ⋆ _) _) fun _ => cell64_mem_base
    · rw [ite_eq_right hes] at hm
      cases htok : envData.tokEs with
      | none => simp only [htok] at hm
      | some allocSz =>
        simp only [htok] at hm
        have h1 := hm.2.2; unfold lkEnvFullMem lkEnvStructMem at h1
        exact sep_mem_of_left (by fperm h1 : (cell64 q envData.es ⋆ _) _) fun _ => cell64_mem_base
  · refine sep_mem_of_left hmx fun _ hm => ?_
    unfold LkDecodeEnvData.mem at hm; rw [ite_eq_right hne] at hm
    cases htok : envData.tokEs with
    | none => simp only [htok] at hm
    | some allocSz =>
      simp only [htok] at hm; rcases hm with ⟨hslen, hlive, hmem⟩
      refine sep_mem_of_left (by fperm hmem :
        ((lkEnvSlots envData.es envData.slots ⋆
          lkDecodeModel.rawSlack envData.es (envData.cap.toNat * 32) allocSz) ⋆ _) _) fun _ hS => ?_
      cases hs : envData.slots with
      | nil =>
        have hcap0 : envData.cap.toNat = 0 := by rw [← hslen, hs]; rfl
        rw [hs, hcap0] at hS; simp only [lkEnvSlots, Nat.zero_mul] at hS
        have h16 := hlive.2.2.2.1
        dsimp only [lkDecodeModel, lkDecodeRawSlack] at hS
        simp only [BitVec.add_zero, Nat.sub_zero, emp_sep] at hS
        exact region_mem_base (by omega) hS
      | cons s tl =>
        rw [hs] at hS
        exact sep_mem_of_left (P := cell64 envData.es s.name)
          (by unfold lkEnvSlots LkEnvSlot.atPtr at hS; fperm hS) fun _ => cell64_mem_base
  · exact sep_mem_of_left (by fperm hmx : (F ⋆ _) mx) hF

/-- Pass-1 Plain 5-TC-entry contract with `v2ExtFramedSplit`, matching `MR 128`'s
`sfMpzBoundLe_budgetApi_plain_7entries_rawExt` 1-to-1 with ZERO open structures! -/
@[expose] def v2PlainTc5SafeEx (Γ : Env) (rt pool : BitVec 64) : Prop :=
  let pre := fun (H : LkHeapMap) (ext : AllocMap) (envRaw stRaw tcRaw lh ln mrd fuel : BitVec 64)
      (safety : BitVec 32) (envData : LkDecodeEnvData) (td : LkDecodeTcStateData)
      (lctxNodes : List (BitVec 64)) (rest : Bag) (F_slack F : Mem 64 → Prop) (m : Mem 64) =>
    rt ≠ 0#64 ∧ tcRaw ≠ 0#64 ∧ tcRaw + 8#64 ≠ 0#64 ∧ fuel.toNat ≤ 128 ∧
    sfSafeEnvInv (H, ext) envRaw envData ∧ sfSafeTcInv (H, ext) stRaw envRaw td ∧
    td.envVer = lkTcEnvVerTag envRaw envData.ver ∧ v2EnvRecArityOk (H, ext) envData ∧
    td.ngIdx.toNat ≤ 0xFFFFFFFF ∧ LiveLctxChainMemSafe H lctxNodes lh ∧
    v2HeapInv H (bagAdd (v2BagOfOptPtr lh) (bagAdd td.bag (bagAdd envData.bag rest))) ∧
    v2ExtFramedSplit ext tcRaw stRaw envRaw envData td F ∧
    LkExtFramed ext
      (sfTcMem tcRaw stRaw lh ln pool safety 0#32 0#64 0#64 mrd fuel
         0#32 0#32 0#64 0#64 0#64 0#64 (128#64 * 1024#64 * 1024#64) ⋆
       td.mem (H, ext) stRaw rt pool envRaw ⋆ envData.mem (H, ext) envRaw ⋆ F_slack ⋆ F) ∧
    (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
     sfTcMem tcRaw stRaw lh ln pool safety 0#32 0#64 0#64 mrd fuel
       0#32 0#32 0#64 0#64 0#64 0#64 (128#64 * 1024#64 * 1024#64) ⋆
     td.mem (H, ext) stRaw rt pool envRaw ⋆ envData.mem (H, ext) envRaw ⋆ F_slack ⋆ F) m
  let postPtr := fun (H H' : LkHeapMap) (ext ext' : AllocMap) (envRaw stRaw tcRaw r : BitVec 64)
      (envData : LkDecodeEnvData) (rest : Bag) (F_slack F : Mem 64 → Prop) (m' : Mem 64) =>
    ∃ (lh' ln' lp' : BitVec 64) (ds' er' : BitVec 32) (lps' rd' mrd' fuel' : BitVec 64)
      (err' pad' : BitVec 32) (de1' de2' dnm' hooks' nms' : BitVec 64)
      (td' : LkDecodeTcStateData),
      LkDecodePreservesReach (H, ext) (H', ext') (bagAdd envData.bag rest)
        (fun q => q = tcRaw ∨ q = stRaw ∨ q = envRaw ∨ (envData.es ≠ 0#64 ∧ q = envData.es) ∨
          ∀ mF, F mF → q ∈ mF) ∧
      (∀ q c, ext' q = some c → v2TcCacheBufs td' q = some c ∨ ext q = some c) ∧
      sfSafeEnvInv (H', ext') envRaw envData ∧ sfSafeTcInv (H', ext') stRaw envRaw td' ∧
      v2EnvRecArityOk (H', ext') envData ∧ td'.ngIdx.toNat ≤ 0xFFFFFFFF ∧
      v2HeapInv H' (bagAdd (v2BagOfOptPtr r) (bagAdd (v2BagOfTcTmp lh' de1' de2' dnm')
        (bagAdd td'.bag (bagAdd envData.bag rest)))) ∧
      v2ExtFramedSplit ext' tcRaw stRaw envRaw envData td' F ∧
      LkExtFramed ext'
        (sfTcMem tcRaw stRaw lh' ln' lp' ds' er' lps' rd' mrd' fuel' err' pad'
           de1' de2' dnm' hooks' nms' ⋆
         td'.mem (H', ext') stRaw rt pool envRaw ⋆ envData.mem (H', ext') envRaw ⋆ F_slack ⋆ F) ∧
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext' ⋆
       sfTcMem tcRaw stRaw lh' ln' lp' ds' er' lps' rd' mrd' fuel' err' pad'
         de1' de2' dnm' hooks' nms' ⋆
       td'.mem (H', ext') stRaw rt pool envRaw ⋆ envData.mem (H', ext') envRaw ⋆ F_slack ⋆ F) m'
  (∀ {H : LkHeapMap} {ext : AllocMap} {envRaw stRaw tcRaw lh ln mrd fuel e : BitVec 64}
      {safety : BitVec 32} {eE : LkExpr} {envData : LkDecodeEnvData} {td : LkDecodeTcStateData}
      {lctxNodes : List (BitVec 64)} {rest : Bag} {F_slack F : Mem 64 → Prop} {m : Mem 64}
      {Q : Post [i64]},
    pre H ext envRaw stRaw tcRaw lh ln mrd fuel safety envData td lctxNodes rest F_slack F m →
    LiveExprIn H e eE → HeapReach H (fun q => 0 < bagAdd envData.bag rest q) e →
    (∀ r H' ext' m', postPtr H H' ext ext' envRaw stRaw tcRaw r envData rest F_slack F m' →
      (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') →
    Γ "lk_tc_whnf" [i64, i64] [i64] (tcRaw, e, ()) m Q (fun _ _ _ _ => False)) ∧
  (∀ {H : LkHeapMap} {ext : AllocMap} {envRaw stRaw tcRaw lh ln mrd fuel e : BitVec 64}
      {safety : BitVec 32} {eE : LkExpr} {envData : LkDecodeEnvData} {td : LkDecodeTcStateData}
      {lctxNodes : List (BitVec 64)} {rest : Bag} {F_slack F : Mem 64 → Prop} {m : Mem 64}
      {Q : Post [i64]},
    pre H ext envRaw stRaw tcRaw lh ln mrd fuel safety envData td lctxNodes rest F_slack F m →
    LiveExprIn H e eE → HeapReach H (fun q => 0 < bagAdd envData.bag rest q) e →
    (∀ r H' ext' m', postPtr H H' ext ext' envRaw stRaw tcRaw r envData rest F_slack F m' →
      (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') →
    Γ "lk_tc_infer" [i64, i64] [i64] (tcRaw, e, ()) m Q (fun _ _ _ _ => False)) ∧
  (∀ {H : LkHeapMap} {ext : AllocMap} {envRaw stRaw tcRaw lh ln mrd fuel e lp : BitVec 64}
      {safety : BitVec 32} {eE : LkExpr} {lps : List LkName} {envData : LkDecodeEnvData}
      {td : LkDecodeTcStateData} {lctxNodes : List (BitVec 64)} {rest : Bag}
      {F_slack F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]},
    pre H ext envRaw stRaw tcRaw lh ln mrd fuel safety envData td lctxNodes rest F_slack F m →
    LiveExprIn H e eE → HeapReach H (fun q => 0 < bagAdd envData.bag rest q) e →
    LiveLpsIn H lp lps → HeapReach H (fun q => 0 < bagAdd envData.bag rest q) lp →
    (∀ r H' ext' m', postPtr H H' ext ext' envRaw stRaw tcRaw r envData rest F_slack F m' →
      (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') →
    Γ "lk_tc_check" [i64, i64, i64] [i64] (tcRaw, e, lp, ()) m Q (fun _ _ _ _ => False)) ∧
  (∀ {H : LkHeapMap} {ext : AllocMap} {envRaw stRaw tcRaw lh ln mrd fuel e s : BitVec 64}
      {safety : BitVec 32} {eE : LkExpr} {envData : LkDecodeEnvData} {td : LkDecodeTcStateData}
      {lctxNodes : List (BitVec 64)} {rest : Bag} {F_slack F : Mem 64 → Prop} {m : Mem 64}
      {Q : Post [i64]},
    pre H ext envRaw stRaw tcRaw lh ln mrd fuel safety envData td lctxNodes rest F_slack F m →
    LiveExprIn H e eE → HeapReach H (fun q => 0 < bagAdd envData.bag rest q) e →
    LkLiveObjAtH H s → (s = 0#64 ∨ HeapReach H (fun q => 0 < bagAdd envData.bag rest q) s) →
    (∀ r H' ext' m', postPtr H H' ext ext' envRaw stRaw tcRaw r envData rest F_slack F m' →
      (r ≠ 0#64 → ∃ uE, LiveExprIn H' r (.sort uE)) → Q (r, ()) m') →
    Γ "lk_tc_ensure_sort" [i64, i64, i64] [i64] (tcRaw, e, s, ()) m Q (fun _ _ _ _ => False)) ∧
  (∀ {H : LkHeapMap} {ext : AllocMap} {envRaw stRaw tcRaw lh ln mrd fuel t s : BitVec 64}
      {safety : BitVec 32} {tE sE : LkExpr} {envData : LkDecodeEnvData}
      {td : LkDecodeTcStateData} {lctxNodes : List (BitVec 64)} {rest : Bag}
      {F_slack F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]},
    pre H ext envRaw stRaw tcRaw lh ln mrd fuel safety envData td lctxNodes rest F_slack F m →
    LiveExprIn H t tE → HeapReach H (fun q => 0 < bagAdd envData.bag rest q) t →
    LiveExprIn H s sE → HeapReach H (fun q => 0 < bagAdd envData.bag rest q) s →
    (∀ res H' ext' m', postPtr H H' ext ext' envRaw stRaw tcRaw 0#64 envData rest F_slack F m' →
      Q (res, ()) m') →
    Γ "lk_tc_is_def_eq" [i64, i64, i64] [i32] (tcRaw, t, s, ()) m Q (fun _ _ _ _ => False))

/-! ## 2. Uniform `v2HeapInv` Extern Specs for `SimpleInductV2` -/

/-- `lk_tc_state_clear_caches(stRaw)` over `v2HeapInv` + `LkTwoZoneExtInv`. -/
@[expose] def v2TcClearCachesSpec : Spec [i64] [] :=
  fun (stRaw, ()) m Q _ =>
    ∃ (rt pool envRaw : BitVec 64) (H : LkHeapMap) (ext : AllocMap) (R : Bag)
      (td : LkDecodeTcStateData) (F : Mem 64 → Prop),
      sfSafeTcInv (H, ext) stRaw envRaw td ∧
      v2HeapInv H (bagAdd td.bag R) ∧
      LkExtFramed ext (td.mem (H, ext) stRaw rt pool envRaw ⋆ F) ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
       td.mem (H, ext) stRaw rt pool envRaw ⋆ F) m ∧
      ∀ (H' : LkHeapMap) (td' : LkDecodeTcStateData) (m' : Mem 64),
        LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
        (∀ p o', H' p = some o' → ∃ o0, H p = some o0 ∧ o'.pay = o0.pay) →
        v2TcCacheBufs td' = v2TcCacheBufs td →
        td'.ngIdx = td.ngIdx → td'.envVer = td.envVer →
        sfSafeTcInv (H', ext) stRaw envRaw td' ∧
        v2HeapInv H' (bagAdd td'.bag R) ∧
        LkExtFramed ext (td'.mem (H', ext) stRaw rt pool envRaw ⋆ F) →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆
         td'.mem (H', ext) stRaw rt pool envRaw ⋆ F) m' →
        Q () m'

/-- `lk_tc_destroy(tcRaw)` over `v2HeapInv` + `LkTwoZoneExtInv`. -/
@[expose] def v2TcDestroySpec : Spec [i64] [] :=
  fun (tcRaw, ()) m Q _ =>
    ∃ (rt stRaw lh ln lp : BitVec 64) (ds er : BitVec 32) (lps rd mrd fuel : BitVec 64)
      (err pad : BitVec 32) (de1 de2 dnm hooks nms : BitVec 64)
      (H : LkHeapMap) (ext : AllocMap) (R : Bag) (F : Mem 64 → Prop),
      v2HeapInv H (bagAdd (v2BagOfTcTmp lh de1 de2 dnm) R) ∧
      LkExtFramed ext
        (sfTcMem tcRaw stRaw lh ln lp ds er lps rd mrd fuel err pad de1 de2 dnm hooks nms ⋆
         cell64 stRaw rt ⋆ F) ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
       sfTcMem tcRaw stRaw lh ln lp ds er lps rd mrd fuel err pad de1 de2 dnm hooks nms ⋆
       cell64 stRaw rt ⋆ F) m ∧
      ∀ (H' : LkHeapMap) (m' : Mem 64),
        LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
        (∀ p o', H' p = some o' → ∃ o0, H p = some o0 ∧ o'.pay = o0.pay) →
        v2HeapInv H' R →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆
         sfTcMem tcRaw stRaw 1#64 0#64 lp ds er 0#64 rd mrd fuel 0#32 pad 0#64 0#64 0#64 0#64 nms ⋆
         cell64 stRaw rt ⋆ F) m' →
        Q () m'

/-- `lk_lctx_destroy(rt, lctx)` over `v2HeapInv` + `LkTwoZoneExtInv`. -/
@[expose] def v2LctxDestroySpec : Spec [i64, i64] [] :=
  fun (rt, lctx, ()) m Q _ =>
    ∃ (lh ln lp : BitVec 64) (H : LkHeapMap) (ext : AllocMap) (R : Bag) (F : Mem 64 → Prop),
      v2HeapInv H (bagAdd (v2BagOfOptPtr lh) R) ∧
      LkExtFramed ext (sfLocalCtxMem lctx lh ln lp ⋆ F) ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ sfLocalCtxMem lctx lh ln lp ⋆ F) m ∧
      ∀ (H' : LkHeapMap) (m' : Mem 64),
        LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
        (∀ p o', H' p = some o' → ∃ o0, H p = some o0 ∧ o'.pay = o0.pay) →
        v2HeapInv H' R →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ sfLocalCtxMem lctx 1#64 0#64 lp ⋆ F) m' →
        Q () m'

/-- `lk_ngen_destroy(rt, ng)` over `v2HeapInv` + `LkTwoZoneExtInv`. -/
@[expose] def v2NgenDestroySpec : Spec [i64, i64] [] :=
  fun (rt, ng, ()) m Q _ =>
    ∃ (pfx idx : BitVec 64) (H : LkHeapMap) (ext : AllocMap) (R : Bag) (F : Mem 64 → Prop),
      v2HeapInv H (bagAdd (v2BagOfOptPtr pfx) R) ∧
      LkExtFramed ext (sfNameGenMem ng pfx idx ⋆ F) ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ sfNameGenMem ng pfx idx ⋆ F) m ∧
      ∀ (H' : LkHeapMap) (m' : Mem 64),
        LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
        (∀ p o', H' p = some o' → ∃ o0, H p = some o0 ∧ o'.pay = o0.pay) →
        v2HeapInv H' R →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ sfNameGenMem ng 1#64 0#64 ⋆ F) m' →
        Q () m'

/-- `lk_ngen_init_kernel_fresh(rt, ng)` over `v2HeapInv` + `LkTwoZoneExtInv`. -/
@[expose] def v2NgenInitSpec : Spec [i64, i64] [i32] :=
  fun (rt, ng, ()) m Q _ =>
    ∃ (H : LkHeapMap) (ext : AllocMap) (R : Bag) (F : Mem 64 → Prop),
      v2HeapInv H R ∧ LkExtFramed ext (region ng 16 ⋆ F) ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ region ng 16 ⋆ F) m ∧
      (∀ (H' : LkHeapMap) (m' : Mem 64),
        LkHeapLeOn (HeapReach H (rcSupp R)) H H' → v2HeapInv H' R →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ region ng 16 ⋆ F) m' →
        Q (0#32, ()) m') ∧
      (∀ (pfx : BitVec 64) (pfxNm : LkName) (H' : LkHeapMap) (m' : Mem 64),
        H ⊆_heap H' → v2HeapInv H' (rcAdd1 R pfx) → LiveNameIn H' pfx pfxNm →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ sfNameGenMem ng pfx 0#64 ⋆ F) m' →
        Q (1#32, ()) m')

/-- `lk_lctx_mk_cdecl_fresh(rt, lctx, ng, uname, ty, bi)` over `v2HeapInv` + `LkTwoZoneExtInv`. -/
@[expose] def v2LctxMkCdeclFreshSpec : Spec [i64, i64, i64, i64, i64, i32] [i64] :=
  fun (rt, lctx, ng, unP, tyP, _bi, ()) m Q _ =>
    ∃ (lh ln lp ngPfx ngIdx : BitVec 64) (H : LkHeapMap) (ext : AllocMap) (R : Bag)
      (lctxNodes : List (BitVec 64)) (pfxNm un : LkName) (tyE : LkExpr) (F : Mem 64 → Prop),
      lctx ≠ 0#64 ∧ ng ≠ 0#64 ∧ ngIdx.toNat < 0xFFFFFFFF ∧
      LiveLctxChainMemSafe H lctxNodes lh ∧ LiveNameIn H ngPfx pfxNm ∧
      LiveNameIn H unP un ∧ HeapReach H (rcSupp R) unP ∧
      LiveExprIn H tyP tyE ∧ HeapReach H (rcSupp R) tyP ∧
      v2HeapInv H (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) R)) ∧
      LkExtFramed ext (sfLocalCtxMem lctx lh ln lp ⋆ sfNameGenMem ng ngPfx ngIdx ⋆ F) ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
       sfLocalCtxMem lctx lh ln lp ⋆ sfNameGenMem ng ngPfx ngIdx ⋆ F) m ∧
      ∀ (fv : BitVec 64) (H' : LkHeapMap) (lh' ln' ngIdx' : BitVec 64)
        (lctxNodes' : List (BitVec 64)) (m' : Mem 64),
        LkHeapLeOn (HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh)
          (bagAdd (v2BagOfOptPtr ngPfx) R)))) H H' →
        (ngIdx' = ngIdx ∨ ngIdx' = ngIdx + 1#64) →
        LiveLctxChainMemSafe H' lctxNodes' lh' →
        v2HeapInv H' (bagAdd (v2BagOfOptPtr fv)
          (bagAdd (v2BagOfOptPtr lh') (bagAdd (v2BagOfOptPtr ngPfx) R))) →
        ((fv = 0#64 → lh' = lh ∧ lctxNodes' = lctxNodes) ∧
         (fv ≠ 0#64 → ∃ fid dp, LiveExprIn H' fv (.fvar fid) ∧
          lctxNodes' = lh' :: lctxNodes ∧
          LkTwoZoneCtor H' LkPersistMap.empty lh' 0 [dp, lh] (scalarToBytes i64 fid.hash) ∧
          LiveLctxEntryMemSafe H' dp fid)) →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆
         sfLocalCtxMem lctx lh' ln' lp ⋆ sfNameGenMem ng ngPfx ngIdx' ⋆ F) m' →
        Q (fv, ()) m'

/-- `lk_env_add_const(rt, pool, env, ci)` over `v2HeapInv` + `LkTwoZoneExtInv`. -/
@[expose] def v2EnvAddConstSpec : Spec [i64, i64, i64, i64] [i32] :=
  fun (rt, _pool, envRaw, ciPtr, ()) m Q _ =>
    ∃ (H : LkHeapMap) (ext : AllocMap) (R : Bag) (ci : LkConstInfo) (envData : LkDecodeEnvData)
      (F : Mem 64 → Prop),
      rt ≠ 0#64 ∧ sfSafeEnvInv (H, ext) envRaw envData ∧ v2EnvRecArityOk (H, ext) envData ∧
      (∀ rv, ci = .recInfo rv →
        rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices < 2 ^ 64) ∧
      LiveCInfoIn H ciPtr ci ∧ HeapReach H (rcSupp R) ciPtr ∧
      v2HeapInv H (bagAdd envData.bag R) ∧
      v2EnvExtSplit ext envRaw envData F ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ envData.mem (H, ext) envRaw ⋆ F) m ∧
      ∀ (rc : BitVec 32) (H' : LkHeapMap) (ext' : AllocMap) (envData' : LkDecodeEnvData)
        (m' : Mem 64),
        H ⊆_heap H' →
        (∀ q c, (q = envRaw ∨ ∀ mF, F mF → q ∈ mF) → ext q = some c → ext' q = some c) →
        (∀ q c, ext' q = some c →
          (envData'.es ≠ 0#64 ∧ q = envData'.es) ∨
          ((envData.es ≠ 0#64 → q ≠ envData.es) ∧ ext q = some c)) →
        sfSafeEnvInv (H', ext') envRaw envData' → v2EnvRecArityOk (H', ext') envData' →
        v2HeapInv H' (bagAdd envData'.bag R) →
        LkExtFramed ext' (envData'.mem (H', ext') envRaw ⋆ F) →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext' ⋆ envData'.mem (H', ext') envRaw ⋆ F) m' →
        Q (rc, ()) m'

/-- `lk_env_erase(rt, pool, env, nm)` over `v2HeapInv` + `LkTwoZoneExtInv`. -/
@[expose] def v2EnvEraseSpec : Spec [i64, i64, i64, i64] [i32] :=
  fun (rt, _pool, envRaw, nmPtr, ()) m Q _ =>
    ∃ (H : LkHeapMap) (ext : AllocMap) (R : Bag) (nm : LkName) (envData : LkDecodeEnvData)
      (F : Mem 64 → Prop),
      sfSafeEnvInv (H, ext) envRaw envData ∧ v2EnvRecArityOk (H, ext) envData ∧
      LiveNameIn H nmPtr nm ∧ HeapReach H (rcSupp R) nmPtr ∧
      v2HeapInv H (bagAdd envData.bag R) ∧
      LkExtFramed ext (envData.mem (H, ext) envRaw ⋆ F) ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ envData.mem (H, ext) envRaw ⋆ F) m ∧
      ∀ (rc : BitVec 32) (H' : LkHeapMap) (envData' : LkDecodeEnvData) (m' : Mem 64),
        LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
        (∀ p o', H' p = some o' → ∃ o0, H p = some o0 ∧ o'.pay = o0.pay) →
        envData'.es = envData.es →
        sfSafeEnvInv (H', ext) envRaw envData' → v2EnvRecArityOk (H', ext) envData' →
        v2HeapInv H' (bagAdd envData'.bag R) →
        LkExtFramed ext (envData'.mem (H', ext) envRaw ⋆ F) →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ envData'.mem (H', ext) envRaw ⋆ F) m' →
        Q (rc, ()) m'

/-- `lk_env_contains(pool, env, nm)` over `v2HeapInv` + `LkTwoZoneExtInv` (pure read-only!). -/
@[expose] def v2EnvContainsSpec : Spec [i64, i64, i64] [i32] :=
  fun (_pool, envRaw, nmPtr, ()) m Q _ =>
    ∃ (rt : BitVec 64) (H : LkHeapMap) (ext : AllocMap) (R : Bag) (nm : LkName)
      (envData : LkDecodeEnvData) (F : Mem 64 → Prop),
      sfSafeEnvInv (H, ext) envRaw envData ∧
      LiveNameIn H nmPtr nm ∧ HeapReach H (rcSupp R) nmPtr ∧
      v2HeapInv H (bagAdd envData.bag R) ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ envData.mem (H, ext) envRaw ⋆ F) m ∧
      ∀ (rc : BitVec 32), Q (rc, ()) m

/-- `lk_env_find_rt(rt, pool, env, nm)` over `v2HeapInv` + `LkTwoZoneExtInv` (read-only borrowed
return `0#64` or a live `LkConstInfo` reachable from `envData.bag`!). -/
@[expose] def v2EnvFindRtSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (rt, _pool, envRaw, nmPtr, ()) m Q _ =>
    ∃ (H : LkHeapMap) (ext : AllocMap) (R : Bag) (nm : LkName)
      (envData : LkDecodeEnvData) (F : Mem 64 → Prop),
      sfSafeEnvInv (H, ext) envRaw envData ∧
      LiveNameIn H nmPtr nm ∧ HeapReach H (rcSupp R) nmPtr ∧
      v2HeapInv H (bagAdd envData.bag R) ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ envData.mem (H, ext) envRaw ⋆ F) m ∧
      ∀ (ci : BitVec 64),
        (ci = 0#64 ∨ ∃ ciV, LiveCInfoIn H ci ciV ∧ HeapReach H (rcSupp envData.bag) ci) →
        Q (ci, ()) m

/-- `lk_env_update_clean_induct_block(rt, pool, env, names, n)` over `v2HeapInv` +
`LkTwoZoneExtInv`: preserves `H`, `ext`, `envData.bag`, and `envData.es`! -/
@[expose] def v2EnvCleanInductBlkSpec : Spec [i64, i64, i64, i64, i64] [i32] :=
  fun (rt, _pool, envRaw, namesPtr, numNames, ()) m Q _ =>
    ∃ (H : LkHeapMap) (ext : AllocMap) (R : Bag) (envData : LkDecodeEnvData)
      (nms : List (BitVec 64)) (F : Mem 64 → Prop),
      sfSafeEnvInv (H, ext) envRaw envData ∧ v2EnvRecArityOk (H, ext) envData ∧
      v2HeapInv H (bagAdd envData.bag R) ∧
      numNames.toNat ≤ nms.length ∧ nms.length * 8 < 2 ^ 64 ∧
      (∀ k (_hk : k < numNames.toNat) (hkl : k < nms.length),
        ∃ nmV, LiveNameIn H (nms[k]'hkl) nmV ∧ HeapReach H (rcSupp R) (nms[k]'hkl)) ∧
      LkExtFramed ext (envData.mem (H, ext) envRaw ⋆ array64 namesPtr nms ⋆ F) ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
       envData.mem (H, ext) envRaw ⋆ array64 namesPtr nms ⋆ F) m ∧
      ∀ (rc : BitVec 32) (envData' : LkDecodeEnvData) (m' : Mem 64),
        envData'.bag = envData.bag → envData'.es = envData.es →
        sfSafeEnvInv (H, ext) envRaw envData' → v2EnvRecArityOk (H, ext) envData' →
        (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
         envData'.mem (H, ext) envRaw ⋆ array64 namesPtr nms ⋆ F) m' →
        Q (rc, ()) m'

/-- `lk_expr_check_structural(rt, e)` over `v2HeapInv` + `LkTwoZoneExtInv` (`H' = H, ext' = ext`).
-/
@[expose] def v2ExprCheckStructSpec : Spec [i64, i64] [i32] :=
  fun (rt, e, ()) m Q _ =>
    ∃ (H : LkHeapMap) (ext : AllocMap) (R : Bag) (eE : LkExpr) (F : Mem 64 → Prop),
      v2HeapInv H R ∧ LiveExprIn H e eE ∧ HeapReach H (rcSupp R) e ∧
      LkExtFramed ext F ∧ (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m ∧
      ∀ (rc : BitVec 32) (m' : Mem 64),
        (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m' → Q (rc, ()) m'

/-- `lk_expr_instantiate1(rt, e, v)` over `v2HeapInv` + `LkTwoZoneExtInv`. -/
@[expose] def v2ExprInst1Spec : Spec [i64, i64, i64] [i64] :=
  fun (rt, ep, vp, ()) m Q _ =>
    ∃ (H : LkHeapMap) (ext : AllocMap) (R : Bag) (eE vE : LkExpr) (F : Mem 64 → Prop),
      v2HeapInv H R ∧ LkExtFramed ext F ∧
      LiveExprIn H ep eE ∧ HeapReach H (rcSupp R) ep ∧
      LiveExprIn H vp vE ∧ HeapReach H (rcSupp R) vp ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m ∧
      ∀ (r : BitVec 64) (H' : LkHeapMap) (m' : Mem 64),
        H ⊆_heap H' → v2HeapInv H' (if r = 0#64 then R else rcAdd1 R r) →
        (r ≠ 0#64 → LiveExprIn H' r (eE.instantiatePure 0 [vE] false)) →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' → Q (r, ()) m'

/-- `lk_expr_eqv(rt, pool, a, b)` over `v2HeapInv` + `LkTwoZoneExtInv` (`H' = H, ext' = ext`). -/
@[expose] def v2ExprEqvSpec : Spec [i64, i64, i64, i64] [i32] :=
  fun (rt, _pool, a, b, ()) m Q _ =>
    ∃ (H : LkHeapMap) (ext : AllocMap) (R : Bag) (aE bE : LkExpr) (F : Mem 64 → Prop),
      v2HeapInv H R ∧ LkExtFramed ext F ∧
      LiveExprIn H a aE ∧ HeapReach H (rcSupp R) a ∧
      LiveExprIn H b bE ∧ HeapReach H (rcSupp R) b ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m ∧
      ∀ (res : BitVec 32) (m' : Mem 64),
        (res = 0#32 ∨ res = 1#32 ∨ res = 2#32) →
        (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m' → Q (res, ()) m'

/-- `lk_lctx_mk_{pi,lambda}(rt, lctx, n, fvs, body, _)` over `v2HeapInv` + `LkTwoZoneExtInv`. -/
@[expose] def v2LctxMkBindSpec : Spec [i64, i64, i64, i64, i64, i32] [i64] :=
  fun (rt, lctx, n, fvsPtr, body, _, ()) m Q _ =>
    ∃ (lh ln lp : BitVec 64) (H : LkHeapMap) (ext : AllocMap) (R : Bag)
      (lctxNodes : List (BitVec 64)) (fvPtrs : List (BitVec 64)) (bodyE : LkExpr)
      (F : Mem 64 → Prop),
      n.toNat ≤ fvPtrs.length ∧ fvPtrs.length * 8 < 2 ^ 64 ∧
      LiveLctxChainMemSafe H lctxNodes lh ∧
      LiveExprIn H body bodyE ∧ HeapReach H (rcSupp R) body ∧
      (∀ k (_hk : k < n.toNat) (hkl : k < fvPtrs.length),
        ∃ fid, LiveExprIn H (fvPtrs[k]'hkl) (.fvar fid) ∧ HeapReach H (rcSupp R) (fvPtrs[k]'hkl)) ∧
      v2HeapInv H (bagAdd (v2BagOfOptPtr lh) R) ∧
      LkExtFramed ext (sfLocalCtxMem lctx lh ln lp ⋆ array64 fvsPtr fvPtrs ⋆ F) ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
       sfLocalCtxMem lctx lh ln lp ⋆ array64 fvsPtr fvPtrs ⋆ F) m ∧
      ∀ (r : BitVec 64) (H' : LkHeapMap) (m' : Mem 64),
        LkHeapLeOn (HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh) R))) H H' →
        v2HeapInv H' (if r = 0#64 then bagAdd (v2BagOfOptPtr lh) R
          else rcAdd1 (bagAdd (v2BagOfOptPtr lh) R) r) →
        (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆
         sfLocalCtxMem lctx lh ln lp ⋆ array64 fvsPtr fvPtrs ⋆ F) m' → Q (r, ()) m'

/-- `lk_level_is_geq(rt, pool, u, v)` over `v2HeapInv` + `LkTwoZoneExtInv`. -/
@[expose] def v2LevelIsGeqSpec : Spec [i64, i64, i64, i64] [i32] :=
  fun (rt, _pool, u, v, ()) m Q _ =>
    ∃ (H : LkHeapMap) (ext : AllocMap) (R : Bag) (lu lv : LkLevel) (F : Mem 64 → Prop),
      v2HeapInv H R ∧ LkExtFramed ext F ∧
      LiveLevelIn H u lu ∧ HeapReach H (rcSupp R) u ∧
      LiveLevelIn H v lv ∧ HeapReach H (rcSupp R) v ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m ∧
      ∀ (res : BitVec 32) (H' : LkHeapMap) (m' : Mem 64),
        LkHeapLeOn (HeapReach H (rcSupp R)) H H' → v2HeapInv H' R →
        (res = 0#32 ∨ res = 1#32 ∨ res = 2#32) →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' → Q (res, ()) m'

/-- `lk_level_{is_never_zero,normalizes_to_zero}(rt, u)` over `v2HeapInv` + `LkTwoZoneExtInv`. -/
@[expose] def v2LevelUnaryPredSpec : Spec [i64, i64] [i32] :=
  fun (rt, u, ()) m Q _ =>
    ∃ (H : LkHeapMap) (ext : AllocMap) (R : Bag) (lu : LkLevel) (F : Mem 64 → Prop),
      v2HeapInv H R ∧ LkExtFramed ext F ∧
      LiveLevelIn H u lu ∧ HeapReach H (rcSupp R) u ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m ∧
      ∀ (res : BitVec 32) (m' : Mem 64),
        (res = 0#32 ∨ res = 1#32 ∨ res = 2#32) →
        (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m' → Q (res, ()) m'

/-- `lk_expr_infer_implicit(rt, e, strict)` over `v2HeapInv` + `LkTwoZoneExtInv`. -/
@[expose] def v2ExprInferImplicitSpec : Spec [i64, i64, i32] [i64] :=
  fun (rt, e, _, ()) m Q _ =>
    ∃ (H : LkHeapMap) (ext : AllocMap) (R : Bag) (eE : LkExpr) (F : Mem 64 → Prop),
      v2HeapInv H R ∧ LkExtFramed ext F ∧
      LiveExprIn H e eE ∧ HeapReach H (rcSupp R) e ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m ∧
      ∀ (r : BitVec 64) (H' : LkHeapMap) (m' : Mem 64),
        LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
        v2HeapInv H' (if r = 0#64 then R else rcAdd1 R r) →
        (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' → Q (r, ()) m'

/-- `lk_name_append_after(rt, n, suf)` over `v2HeapInv` + `LkTwoZoneExtInv`. -/
@[expose] def v2NameAppendAfterSpec : Spec [i64, i64, i64] [i64] :=
  fun (rt, n, suf, ()) m Q _ =>
    ∃ (H : LkHeapMap) (ext : AllocMap) (R : Bag) (nm : LkName) (bs : List UInt8)
      (F : Mem 64 → Prop),
      v2HeapInv H R ∧ LkExtFramed ext F ∧
      LiveNameIn H n nm ∧ HeapReach H (rcSupp R) n ∧
      LiveStrIn H suf bs ∧ HeapReach H (rcSupp R) suf ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m ∧
      ∀ (r : BitVec 64) (H' : LkHeapMap) (m' : Mem 64),
        LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
        v2HeapInv H' (if r = 0#64 then R else rcAdd1 R r) →
        (r ≠ 0#64 → LiveNameIn H' r (nm.appendAfter bs)) →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' → Q (r, ()) m'

/-- `lk_name_append_index_after(rt, n, idx)` over `v2HeapInv` + `LkTwoZoneExtInv`. -/
@[expose] def v2NameAppendIdxAfterSpec : Spec [i64, i64, i64] [i64] :=
  fun (rt, n, idx, ()) m Q _ =>
    ∃ (H : LkHeapMap) (ext : AllocMap) (R : Bag) (nm : LkName) (F : Mem 64 → Prop),
      v2HeapInv H R ∧ LkExtFramed ext F ∧
      LiveNameIn H n nm ∧ HeapReach H (rcSupp R) n ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m ∧
      ∀ (r : BitVec 64) (H' : LkHeapMap) (m' : Mem 64),
        LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
        v2HeapInv H' (if r = 0#64 then R else rcAdd1 R r) →
        (r ≠ 0#64 → LiveNameIn H' r (nm.appendAfter ((95 : UInt8) :: lkNatDecBytes idx.toNat))) →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' → Q (r, ()) m'

/-- `lk_name_replace_prefix(rt, pool, n, pfx, npfx)` over `v2HeapInv` + `LkTwoZoneExtInv`. -/
@[expose] def v2NameReplacePfxSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (rt, _pool, n, pfx, npfx, ()) m Q _ =>
    ∃ (H : LkHeapMap) (ext : AllocMap) (R : Bag) (nm pfxN npfxN : LkName) (F : Mem 64 → Prop),
      v2HeapInv H R ∧ LkExtFramed ext F ∧
      LiveNameIn H n nm ∧ HeapReach H (rcSupp R) n ∧
      LiveNameIn H pfx pfxN ∧ HeapReach H (rcSupp R) pfx ∧
      LiveNameIn H npfx npfxN ∧ HeapReach H (rcSupp R) npfx ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m ∧
      ∀ (r : BitVec 64) (H' : LkHeapMap) (m' : Mem 64),
        LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
        v2HeapInv H' (if r = 0#64 then R else rcAdd1 R r) →
        (r ≠ 0#64 → ∃ rN, LiveNameIn H' r rN) →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' → Q (r, ()) m'

/-- `lk_mk_rec_name(rt, decl_name)` over `v2HeapInv` + `LkTwoZoneExtInv`. -/
@[expose] def v2MkRecNameSpec : Spec [i64, i64] [i64] :=
  fun (rt, nmP, ()) m Q _ =>
    ∃ (H : LkHeapMap) (ext : AllocMap) (R : Bag) (nm : LkName) (F : Mem 64 → Prop),
      v2HeapInv H R ∧ LkExtFramed ext F ∧
      LiveNameIn H nmP nm ∧ HeapReach H (rcSupp R) nmP ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m ∧
      ∀ (r : BitVec 64) (H' : LkHeapMap) (m' : Mem 64),
        LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
        v2HeapInv H' (if r = 0#64 then R else rcAdd1 R r) →
        (r ≠ 0#64 → ∃ rN, LiveNameIn H' r rN) →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' → Q (r, ()) m'

/-- `lk_level_lparams_to_levels(rt, lparams)` over `v2HeapInv` + `LkTwoZoneExtInv`. -/
@[expose] def v2LparamsToLevelsSpec : Spec [i64, i64] [i64] :=
  fun (rt, lp, ()) m Q _ =>
    ∃ (H : LkHeapMap) (ext : AllocMap) (R : Bag) (lps : List LkName) (F : Mem 64 → Prop),
      v2HeapInv H R ∧ LkExtFramed ext F ∧
      LiveLpsIn H lp lps ∧ HeapReach H (rcSupp R) lp ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m ∧
      ∀ (r : BitVec 64) (H' : LkHeapMap) (m' : Mem 64),
        LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
        v2HeapInv H' (if r = 0#64 then R else rcAdd1 R r) →
        (r ≠ 0#64 → LiveLevelsIn H' r (lps.map LkLevel.param)) →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' → Q (r, ()) m'

/-- `lk_level_mk_param(rt, nm)` over `v2HeapInv` + `LkTwoZoneExtInv` (consumes `nm`). -/
@[expose] def v2LevelMkParamSpec : Spec [i64, i64] [i64] :=
  fun (rt, nmP, ()) m Q _ =>
    ∃ (H : LkHeapMap) (ext : AllocMap) (R : Bag) (nm : LkName) (F : Mem 64 → Prop),
      v2HeapInv H (rcAdd1 R nmP) ∧ LkExtFramed ext F ∧ LiveNameIn H nmP nm ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m ∧
      ∀ (r : BitVec 64) (H' : LkHeapMap) (m' : Mem 64),
        LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
        v2HeapInv H' (if r = 0#64 then R else rcAdd1 R r) →
        (r ≠ 0#64 → LiveLevelIn H' r (.param nm)) →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' → Q (r, ()) m'

/-- `lk_expr_mk_sort(rt, u)` over `v2HeapInv` + `LkTwoZoneExtInv` (consumes `u`). -/
@[expose] def v2ExprMkSortSpec : Spec [i64, i64] [i64] :=
  fun (rt, uP, ()) m Q _ =>
    ∃ (H : LkHeapMap) (ext : AllocMap) (R : Bag) (u : LkLevel) (F : Mem 64 → Prop),
      v2HeapInv H (rcAdd1 R uP) ∧ LkExtFramed ext F ∧ LiveLevelIn H uP u ∧ u.DepthBounded ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m ∧
      ∀ (r : BitVec 64) (H' : LkHeapMap) (m' : Mem 64),
        LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
        v2HeapInv H' (if r = 0#64 then R else rcAdd1 R r) →
        (r ≠ 0#64 → LiveExprIn H' r (.sort u)) →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' → Q (r, ()) m'

/-- `lk_expr_mk_const(rt, nm, us)` over `v2HeapInv` + `LkTwoZoneExtInv` (consumes `nm, us`). -/
@[expose] def v2ExprMkConstSpec : Spec [i64, i64, i64] [i64] :=
  fun (rt, nmP, usP, ()) m Q _ =>
    ∃ (H : LkHeapMap) (ext : AllocMap) (R : Bag) (nm : LkName) (us : List LkLevel)
      (F : Mem 64 → Prop),
      v2HeapInv H (rcAdd1 (rcAdd1 R nmP) usP) ∧ LkExtFramed ext F ∧
      LiveNameIn H nmP nm ∧ LiveLevelsIn H usP us ∧ (∀ u ∈ us, u.DepthBounded) ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m ∧
      ∀ (r : BitVec 64) (H' : LkHeapMap) (m' : Mem 64),
        LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
        v2HeapInv H' (if r = 0#64 then R else rcAdd1 R r) →
        (r ≠ 0#64 → LiveExprIn H' r (.const nm us)) →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' → Q (r, ()) m'

/-- Generic `lk_list_cons(rt, hd, tl)` over `v2HeapInv` + `LkTwoZoneExtInv` (consumes `hd, tl`). -/
@[expose] def v2ListConsSpec {α : Type}
    (ElemReal : LkHeapMap → BitVec 64 → α → Prop) : Spec [i64, i64, i64] [i64] :=
  fun (rt, hd, tl, ()) m Q _ =>
    ∃ (H : LkHeapMap) (ext : AllocMap) (R : Bag) (a : α) (as : List α) (F : Mem 64 → Prop),
      v2HeapInv H (rcAdd1 (rcAdd1 R hd) tl) ∧ LkExtFramed ext F ∧
      ElemReal H hd a ∧ LkListRealizes H LkPersistMap.empty (fun x y => ElemReal H y x) as tl ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m ∧
      ∀ (r : BitVec 64) (H' : LkHeapMap) (m' : Mem 64),
        LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
        v2HeapInv H' (if r = 0#64 then R else rcAdd1 R r) →
        (r ≠ 0#64 → LkListRealizes H' LkPersistMap.empty
          (fun x y => ElemReal H' y x) (a :: as) r) →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' → Q (r, ()) m'

/-- `lk_cval_mk(rt, nm, lps, ty)` over `v2HeapInv` + `LkTwoZoneExtInv` (consumes `nm, lps, ty`). -/
@[expose] def v2CvalMkSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (rt, nmP, lpP, tyP, ()) m Q _ =>
    ∃ (H : LkHeapMap) (ext : AllocMap) (R : Bag) (nm : LkName) (lps : List LkName) (ty : LkExpr)
      (F : Mem 64 → Prop),
      v2HeapInv H (rcAdd1 (rcAdd1 (rcAdd1 R nmP) lpP) tyP) ∧ LkExtFramed ext F ∧
      LiveNameIn H nmP nm ∧ LiveLpsIn H lpP lps ∧ LiveExprIn H tyP ty ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m ∧
      ∀ (r : BitVec 64) (H' : LkHeapMap) (m' : Mem 64),
        LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
        v2HeapInv H' (if r = 0#64 then R else rcAdd1 R r) →
        (r ≠ 0#64 → LkConstantVal.Realizes H' LkPersistMap.empty ⟨nm, lps, ty⟩ r) →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' → Q (r, ()) m'

/-- `lk_ax_val_mk(rt, cval, is_unsafe)` over `v2HeapInv` + `LkTwoZoneExtInv` (consumes `cval`). -/
@[expose] def v2AxValMkSpec : Spec [i64, i64, i32] [i64] :=
  fun (rt, cvP, isu, ()) m Q _ =>
    ∃ (H : LkHeapMap) (ext : AllocMap) (R : Bag) (cv : LkConstantVal) (F : Mem 64 → Prop),
      v2HeapInv H (rcAdd1 R cvP) ∧ LkExtFramed ext F ∧
      LkConstantVal.Realizes H LkPersistMap.empty cv cvP ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m ∧
      ∀ (r : BitVec 64) (H' : LkHeapMap) (m' : Mem 64),
        LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
        v2HeapInv H' (if r = 0#64 then R else rcAdd1 R r) →
        (r ≠ 0#64 → LkAxiomVal.Realizes H' LkPersistMap.empty ⟨cv, isu != 0#32⟩ r) →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' → Q (r, ()) m'

/-- `lk_induct_val_mk(rt, cv, np, ni, all, ctors)` over `v2HeapInv` + `LkTwoZoneExtInv`. -/
@[expose] def v2InductValMkSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (rt, cvP, npP, niP, allP, ctorsP, ()) m Q _ =>
    ∃ (H : LkHeapMap) (ext : AllocMap) (R : Bag) (cv : LkConstantVal) (np ni : Nat)
      (allN ctorsN : List LkName) (F : Mem 64 → Prop),
      v2HeapInv H (rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 R cvP) npP) niP) allP) ctorsP) ∧
      LkExtFramed ext F ∧ LkConstantVal.Realizes H LkPersistMap.empty cv cvP ∧
      LiveNatIn H npP np ∧ LiveNatIn H niP ni ∧ LiveLpsIn H allP allN ∧ LiveLpsIn H ctorsP ctorsN ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m ∧
      ∀ (r : BitVec 64) (H' : LkHeapMap) (m' : Mem 64),
        LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
        v2HeapInv H' (if r = 0#64 then R else rcAdd1 R r) →
        (r ≠ 0#64 → LkInductiveVal.Realizes H' LkPersistMap.empty
          { toConstantVal := cv, numParams := np, numIndices := ni, all := allN, ctors := ctorsN,
            numNested := 0, isRec := false, isUnsafe := false } r ∧
          ∃ eo, H' r = some eo ∧ eo.hdr.rc = 1#32) →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' → Q (r, ()) m'

/-- `lk_induct_val_finish(rt, o, nnested, flags)` over `v2HeapInv` + `LkTwoZoneExtInv` (handles
`o = 0#64` cleanly; requires unique `rc = 1` on non-null `o` for safe in-place finish!). -/
@[expose] def v2InductValFinishSpec : Spec [i64, i64, i64, i32] [i64] :=
  fun (rt, o, nnP, _flags, ()) m Q _ =>
    ∃ (H : LkHeapMap) (ext : AllocMap) (R : Bag) (nn : Nat) (F : Mem 64 → Prop),
      (o = 0#64 ∨ ∃ iv : LkInductiveVal, LkInductiveVal.Realizes H LkPersistMap.empty iv o ∧
        ∃ eo, H o = some eo ∧ eo.hdr.rc = 1#32) ∧
      v2HeapInv H (bagAdd (v2BagOfOptPtr o) (rcAdd1 R nnP)) ∧
      LkExtFramed ext F ∧ LiveNatIn H nnP nn ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m ∧
      ∀ (r : BitVec 64) (H' : LkHeapMap) (m' : Mem 64),
        LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
        v2HeapInv H' (if r = 0#64 then R else rcAdd1 R r) →
        (r ≠ 0#64 → ∃ iv' : LkInductiveVal, LkInductiveVal.Realizes H' LkPersistMap.empty iv' r) →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' → Q (r, ()) m'

/-- `lk_ctor_val_mk(rt, cv, ind, cidx, np, nf)` over `v2HeapInv` + `LkTwoZoneExtInv`. -/
@[expose] def v2CtorValMkSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (rt, cvP, indP, cidxP, npP, nfP, ()) m Q _ =>
    ∃ (H : LkHeapMap) (ext : AllocMap) (R : Bag) (cv : LkConstantVal) (indN : LkName)
      (cidx np nf : Nat) (F : Mem 64 → Prop),
      v2HeapInv H (rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 R cvP) indP) cidxP) npP) nfP) ∧
      LkExtFramed ext F ∧ LkConstantVal.Realizes H LkPersistMap.empty cv cvP ∧
      LiveNameIn H indP indN ∧ LiveNatIn H cidxP cidx ∧ LiveNatIn H npP np ∧ LiveNatIn H nfP nf ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m ∧
      ∀ (r : BitVec 64) (H' : LkHeapMap) (m' : Mem 64),
        LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
        v2HeapInv H' (if r = 0#64 then R else rcAdd1 R r) →
        (r ≠ 0#64 → LkConstructorVal.Realizes H' LkPersistMap.empty
          ⟨cv, indN, cidx, np, nf, false⟩ r ∧
          ∃ eo, H' r = some eo ∧ eo.hdr.rc = 1#32) →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' → Q (r, ()) m'

/-- `lk_ctor_val_set_unsafe(o, isu)` over `v2HeapInv` + `LkTwoZoneExtInv` (requires unique
`rc = 1` on non-null `o` for safe in-place flag mutation!). -/
@[expose] def v2CtorValSetUnsafeSpec : Spec [i64, i32] [i64] :=
  fun (o, _isu, ()) m Q _ =>
    ∃ (rt : BitVec 64) (H : LkHeapMap) (ext : AllocMap) (R : Bag) (F : Mem 64 → Prop),
      (o = 0#64 ∨ ∃ cv : LkConstructorVal, LkConstructorVal.Realizes H LkPersistMap.empty cv o ∧
        ∃ eo, H o = some eo ∧ eo.hdr.rc = 1#32) ∧
      v2HeapInv H (bagAdd (v2BagOfOptPtr o) R) ∧ LkExtFramed ext F ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m ∧
      ∀ (H' : LkHeapMap) (m' : Mem 64),
        LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
        v2HeapInv H' (bagAdd (v2BagOfOptPtr o) R) →
        (o ≠ 0#64 → ∃ cv', LkConstructorVal.Realizes H' LkPersistMap.empty cv' o) →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' → Q (o, ()) m'

/-- `lk_rec_rule_mk(rt, ctor, nfields, rhs)` over `v2HeapInv` + `LkTwoZoneExtInv`. -/
@[expose] def v2RecRuleMkSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (rt, ctorP, nfP, rhsP, ()) m Q _ =>
    ∃ (H : LkHeapMap) (ext : AllocMap) (R : Bag) (ctorN : LkName) (nf : Nat) (rhsE : LkExpr)
      (F : Mem 64 → Prop),
      v2HeapInv H (rcAdd1 (rcAdd1 (rcAdd1 R ctorP) nfP) rhsP) ∧ LkExtFramed ext F ∧
      LiveNameIn H ctorP ctorN ∧ LiveNatIn H nfP nf ∧ LiveExprIn H rhsP rhsE ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m ∧
      ∀ (r : BitVec 64) (H' : LkHeapMap) (m' : Mem 64),
        LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
        v2HeapInv H' (if r = 0#64 then R else rcAdd1 R r) →
        (r ≠ 0#64 → LkRecursorRule.Realizes H' LkPersistMap.empty ⟨ctorN, nf, rhsE⟩ r) →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' → Q (r, ()) m'

/-- `lk_rec_val_mk(rt, cv, all, np, ni, nm)` over `v2HeapInv` + `LkTwoZoneExtInv`. -/
@[expose] def v2RecValMkSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (rt, cvP, allP, npP, niP, nmP, ()) m Q _ =>
    ∃ (H : LkHeapMap) (ext : AllocMap) (R : Bag) (cv : LkConstantVal) (allN : List LkName)
      (np ni nm : Nat) (F : Mem 64 → Prop),
      v2HeapInv H (rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 R cvP) allP) npP) niP) nmP) ∧
      LkExtFramed ext F ∧ LkConstantVal.Realizes H LkPersistMap.empty cv cvP ∧
      LiveLpsIn H allP allN ∧ LiveNatIn H npP np ∧ LiveNatIn H niP ni ∧ LiveNatIn H nmP nm ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m ∧
      ∀ (r : BitVec 64) (H' : LkHeapMap) (m' : Mem 64),
        LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
        v2HeapInv H' (if r = 0#64 then R else rcAdd1 R r) →
        (r ≠ 0#64 → LkRecursorVal.Realizes H' LkPersistMap.empty
          ⟨cv, allN, np, ni, nm, 0, [], false, false⟩ r ∧
          ∃ eo, H' r = some eo ∧ eo.hdr.rc = 1#32) →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' → Q (r, ()) m'

/-- `lk_rec_val_finish(rt, o, nmin, rules, flags)` over `v2HeapInv` + `LkTwoZoneExtInv` (requires
unique `rc = 1` on non-null `o` for safe in-place finish!). -/
@[expose] def v2RecValFinishSpec : Spec [i64, i64, i64, i64, i32] [i64] :=
  fun (rt, o, nminP, rulesP, _flags, ()) m Q _ =>
    ∃ (H : LkHeapMap) (ext : AllocMap) (R : Bag) (nmin : Nat) (rulesV : List LkRecursorRule)
      (F : Mem 64 → Prop),
      (o = 0#64 ∨ ∃ rv : LkRecursorVal, LkRecursorVal.Realizes H LkPersistMap.empty rv o ∧
        rv.numParams + rv.numMotives + nmin + rv.numIndices < 2 ^ 64 ∧
        ∃ eo, H o = some eo ∧ eo.hdr.rc = 1#32) ∧
      v2HeapInv H (bagAdd (v2BagOfOptPtr o) (rcAdd1 (rcAdd1 R nminP) rulesP)) ∧
      LkExtFramed ext F ∧ LiveNatIn H nminP nmin ∧
      LkListRealizes H LkPersistMap.empty (LkRecursorRule.Realizes H LkPersistMap.empty)
        rulesV rulesP ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m ∧
      ∀ (r : BitVec 64) (H' : LkHeapMap) (m' : Mem 64),
        LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
        v2HeapInv H' (if r = 0#64 then R else rcAdd1 R r) →
        (r ≠ 0#64 → ∃ rv' : LkRecursorVal, LkRecursorVal.Realizes H' LkPersistMap.empty rv' r ∧
          rv'.numParams + rv'.numMotives + rv'.numMinors + rv'.numIndices < 2 ^ 64) →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' → Q (r, ()) m'

/-- `lk_cinfo_mk_{ax,induct,ctor,rec}(rt, v)` over `v2HeapInv` + `LkTwoZoneExtInv`. -/
@[expose] def v2CinfoMkSpec {α : Type}
    (ValReal : LkHeapMap → α → BitVec 64 → Prop) (toCInfo : α → LkConstInfo) :
    Spec [i64, i64] [i64] :=
  fun (rt, vP, ()) m Q _ =>
    ∃ (H : LkHeapMap) (ext : AllocMap) (R : Bag) (v : α) (F : Mem 64 → Prop),
      v2HeapInv H (rcAdd1 R vP) ∧ LkExtFramed ext F ∧ ValReal H v vP ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m ∧
      ∀ (r : BitVec 64) (H' : LkHeapMap) (m' : Mem 64),
        LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
        v2HeapInv H' (if r = 0#64 then R else rcAdd1 R r) →
        (r ≠ 0#64 → LiveCInfoIn H' r (toCInfo v)) →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' → Q (r, ()) m'

#assert_std3 v2TcCacheBufs
#assert_std3 v2ExtFramedSplit
#assert_std3 v2ExtFramedSplit_insert_tc
#assert_std3 v2ExtFramedSplit_erase_tc
#assert_std3 v2EnvExtSplit
#assert_std3 v2EnvExtSplit_mono
#assert_std3 v2EnvExtSplit_of_add
#assert_std3 v2EnvExtSplit_to_extFramed
#assert_std3 v2PlainTc5SafeEx
#assert_std3 v2TcClearCachesSpec
#assert_std3 v2TcDestroySpec
#assert_std3 v2LctxDestroySpec
#assert_std3 v2NgenDestroySpec
#assert_std3 v2NgenInitSpec
#assert_std3 v2LctxMkCdeclFreshSpec
#assert_std3 v2EnvAddConstSpec
#assert_std3 v2EnvEraseSpec
#assert_std3 v2EnvContainsSpec
#assert_std3 v2EnvFindRtSpec
#assert_std3 v2EnvCleanInductBlkSpec
#assert_std3 v2ExprCheckStructSpec
#assert_std3 v2ExprInst1Spec
#assert_std3 v2ExprEqvSpec
#assert_std3 v2LctxMkBindSpec
#assert_std3 v2LevelIsGeqSpec
#assert_std3 v2LevelUnaryPredSpec
#assert_std3 v2ExprInferImplicitSpec
#assert_std3 v2NameAppendAfterSpec
#assert_std3 v2NameAppendIdxAfterSpec
#assert_std3 v2NameReplacePfxSpec
#assert_std3 v2MkRecNameSpec
#assert_std3 v2LparamsToLevelsSpec
#assert_std3 v2LevelMkParamSpec
#assert_std3 v2ExprMkSortSpec
#assert_std3 v2ExprMkConstSpec
#assert_std3 v2ListConsSpec
#assert_std3 v2CvalMkSpec
#assert_std3 v2AxValMkSpec
#assert_std3 v2InductValMkSpec
#assert_std3 v2InductValFinishSpec
#assert_std3 v2CtorValMkSpec
#assert_std3 v2CtorValSetUnsafeSpec
#assert_std3 v2RecRuleMkSpec
#assert_std3 v2RecValMkSpec
#assert_std3 v2RecValFinishSpec
#assert_std3 v2CinfoMkSpec

end

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeSpecs
