/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafQuotSafeBuild2
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDeclStepTotalSafeAddDeclBase
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalcExt.OomFrame
import LeanQbe.T.Logic.FrameCalcExt.GrindPacks
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Complete Real-C0 Total-Safety Discharge of `lk_env_add_quot`
(`SingleFile/UnivLeafQuotSafeCore`)

100% architecture-free (`0` ISA imports `#eval` guard, `XPost := False`, `<= std3`, `100%` direct
`#assert_std3`, `0` `sorry`, `0` custom axioms, `0` `unsafe`, `0` `maxHeartbeats`) Wave-E6 shard
discharging the second half of `SfAddDeclLeafUpdQuotSlot` (`lk_env_add_quot`) directly from real
compiled C0 (`0` mocks, `0` `Env.override`) inside `sfCanonΓL1 lkSfRtLiveMod ro`:

1. **`lkQuotCore_fns` Total-Safety WPs:**
   - `lean__quot_check_fresh`, `lean__quot_add_const`, `lean__quot_mk_name_exp`,
     `lean__quot_mk_cinfo_exp`;
   - `lean__check_eq_type` (all failure, OOM, and success branches, using `lkExprEqvQuotSafeSpec`
     with ZERO `LkExprEmptyMData` restriction on `sfSafeEnvInv`);
   - `lean__env_add_quot` (covering `rt = 0 ∨ env = 0`, `quot_init ≠ 0` fast path, `check_eq_type`
     fail, all 4 `Quot`/`Quot.mk`/`Quot.lift`/`Quot.ind` constant-info constructions + freshness
     checks + atomic 4-way insert with `QuotRollback` erase/dec unwind + `mark_quot_init` +
     `is_entry_clean` / `mark_quot_clean4`);
   - `lk_env_add_quot` wrapper!
2. **Canonical Exports Matching `SfAddDeclLeafUpdQuotSlot`:**
   - `lkEnvAddQuotSafeSpec`, `lkEnvAddQuotSafeSpec_mono`,
   - `sfCanonΓL1_has_env_add_quot_safe`, `lkEnvAddQuotSafeSpec_hQuotSafe`! -/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafQuotSafeCore

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.FC.Index64
open LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj
open Core.Name Core.Level Core.Expr Core.Abstract Core.Spec Core.ProofsTwoZone
open Env.Decl Env.Environment Env.Std3CleanCacheC0 Env.Std3CleanCacheWp Env.Quot Env.Spec
open Env.QuotProofs Env.ProofsEnv
open Kernel FullWpCanon FullWpEmbed FullWpL1Env FullWpL1Check FullWpL1Clean
open Wp hiding lkSfEnvFindLocalSpec lkSfEnvIsQuotInitSpec
open UnivHeapDen hiding LkHeapDen
open UnivDecodeHelpersWp UnivDecodeBridgeWpBase UnivDecodeBridgeWpOps
open UnivArenaDriverWpBase UnivArenaTotalSafetyWpBase UnivTcCicEnvWpBase
open UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeDec UnivDeclStepTotalSafeEnvBase
open UnivDeclStepTotalSafeEnv UnivDeclStepTotalSafeAddDeclBase UnivAddDeclLeafTotalSafeBase
open UnivLeafQuotSafeBase UnivLeafQuotSafeCtors UnivLeafQuotSafeDecl UnivLeafQuotSafeExpr
open UnivLeafQuotSafeEqv UnivLeafQuotSafeBuild UnivLeafQuotSafeBuild2
open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivLeafQuotSafeCore leaked arch imports: {arch.toList}"

public section

attribute [local irreducible] sfCanonΓL1

/-! ## 1. Core Total-Safety Specs (`lkEnvAddQuotSafeSpec` & `lean__quot_*` Helpers) -/

/-- Unconditional total-safety spec for `lk_env_add_quot(rt, pool, env)` matching
`SfAddDeclLeafUpdQuotSlot.hQuotSafe` directly (`XPost := False`, OOM-safe across all paths). -/
@[expose] def lkEnvAddQuotSafeSpec : Spec [i64, i64, i64] [i32] :=
  fun (rt, _pool, envRaw, ()) m Q _ =>
    ∃ (envData : LkDecodeEnvData) (st : DecodeSt) (rest : Bag) (F : Mem 64 → Prop),
      sfSafeEnvInv st envRaw envData ∧
      (lkDecodeModel.inv rt st (bagAdd envData.bag rest) ⋆ envData.mem st envRaw ⋆ F) m ∧
      ∀ (rc : BitVec 32) (st' : DecodeSt) (ex' : Bag) (envData' : LkDecodeEnvData) (m' : Mem 64),
        LkDecodePreservesReach st st' rest (fun q => q = envRaw ∨ ∀ mF, F mF → q ∈ mF) →
        sfSafeEnvInv st' envRaw envData' →
        (lkDecodeModel.inv rt st' (bagAdd ex' (bagAdd envData'.bag rest)) ⋆
          envData'.mem st' envRaw ⋆ F) m' → Q (rc, ()) m'

theorem lkEnvAddQuotSafeSpec_mono :
    ∀ xs m Q1 Q2 X1 X2, lkEnvAddQuotSafeSpec xs m Q1 X1 →
      (∀ r m', Q1 r m' → Q2 r m') → lkEnvAddQuotSafeSpec xs m Q2 X2 := by
  rintro ⟨rt, pool, envRaw, ⟨⟩⟩ m Q1 Q2 _ _ ⟨d, st, rest, F, hEnv, hm, hq⟩ hi
  exact ⟨d, st, rest, F, hEnv, hm, fun rc st' ex' d' m' hp hE hm' =>
    hi _ _ (hq rc st' ex' d' m' hp hE hm')⟩

/-- Direct 1-line discharge of `SfAddDeclLeafUpdQuotSlot.hQuotSafe`! -/
theorem lkEnvAddQuotSafeSpec_hQuotSafe {rt pool envRaw : BitVec 64} {envData : LkDecodeEnvData}
    {st : DecodeSt} {rest : Bag} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]}
    (hEnv : sfSafeEnvInv st envRaw envData)
    (hm : (lkDecodeModel.inv rt st (bagAdd envData.bag rest) ⋆ envData.mem st envRaw ⋆ F) m)
    (hQ : ∀ (rc : BitVec 32) (st' : DecodeSt) (ex' : Bag) (envData' : LkDecodeEnvData)
        (m' : Mem 64),
      LkDecodePreservesReach st st' rest (fun q => q = envRaw ∨ ∀ mF, F mF → q ∈ mF) →
      sfSafeEnvInv st' envRaw envData' →
      (lkDecodeModel.inv rt st' (bagAdd ex' (bagAdd envData'.bag rest)) ⋆
        envData'.mem st' envRaw ⋆ F) m' → Q (rc, ()) m') :
    lkEnvAddQuotSafeSpec (rt, pool, envRaw, ()) m Q (fun _ _ _ _ => False) :=
  ⟨envData, st, rest, F, hEnv, hm, hQ⟩

@[expose] def lkLeanEnvAddQuotSafeSpec : Spec [i64, i64, i64] [.bool, i32] :=
  fun (rt, _pool, envRaw, ()) m Q _ =>
    ∃ (envData : LkDecodeEnvData) (st : DecodeSt) (rest : Bag) (F : Mem 64 → Prop),
      sfSafeEnvInv st envRaw envData ∧
      (lkDecodeModel.inv rt st (bagAdd envData.bag rest) ⋆ envData.mem st envRaw ⋆ F) m ∧
      ∀ (ok : Bool) (rc : BitVec 32) (st' : DecodeSt) (ex' : Bag) (envData' : LkDecodeEnvData)
          (m' : Mem 64),
        LkDecodePreservesReach st st' rest (fun q => q = envRaw ∨ ∀ mF, F mF → q ∈ mF) →
        sfSafeEnvInv st' envRaw envData' →
        (lkDecodeModel.inv rt st' (bagAdd ex' (bagAdd envData'.bag rest)) ⋆
          envData'.mem st' envRaw ⋆ F) m' → Q (ok, rc, ()) m'

@[expose] def lkQuotCheckFreshSafeSpec : Spec [i64, i64, i64, i64] [.bool, i32] :=
  fun (rt, _pool, envRaw, nmPtr, ()) m Q _ =>
    ∃ (nm : LkName) (st : DecodeSt) (roots : Bag) (d : LkDecodeEnvData) (R : Mem 64 → Prop),
      sfSafeEnvInv st envRaw d ∧ LiveNameIn st.1 nmPtr nm ∧
      (lkDecodeModel.inv rt st (bagAdd d.bag roots) ⋆ d.mem st envRaw ⋆ R) m ∧
      ∀ (ok : Bool) (err : BitVec 32), Q (ok, err, ()) m

@[expose] def lkQuotAddConstSafeSpec : Spec [i64, i64, i64, i64] [.bool, i32] :=
  fun (rt, _pool, envRaw, ciPtr, ()) m Q _ =>
    ∃ (ci : LkConstInfo) (st : DecodeSt) (roots : Bag) (d : LkDecodeEnvData) (F : Mem 64 → Prop),
      rt ≠ 0#64 ∧ sfSafeEnvInv st envRaw d ∧ LiveCInfoIn st.1 ciPtr ci ∧
      (lkDecodeModel.inv rt st (bagAdd d.bag roots) ⋆ d.mem st envRaw ⋆ F) m ∧
      ∀ (ok : Bool) (err : BitVec 32) (st' : DecodeSt) (d' : LkDecodeEnvData) (m' : Mem 64),
        LkDecodePreservesReach st st' roots (fun q => q = envRaw ∨ ∀ mF, F mF → q ∈ mF) →
        sfSafeEnvInv st' envRaw d' →
        (lkDecodeModel.inv rt st' (bagAdd d'.bag roots) ⋆ d'.mem st' envRaw ⋆ F) m' →
        Q (ok, err, ()) m'

@[expose] def lkQuotMkNameExpSafeSpec : Spec [i64, i64, i64] [.bool, i64, i32] :=
  fun (rt, pre, spec, ()) m Q _ =>
    ∃ (st : DecodeSt) (rest : Bag) (vPre : LkName) (R : Mem 64 → Prop),
      LkQuotNameSpecOk spec ∧ LiveNameIn st.1 pre vPre ∧
      (lkDecodeModel.inv rt st rest ⋆ R) m ∧
      (∀ (err : BitVec 32) (st' : DecodeSt) (ex' : Bag) (m' : Mem 64),
        LkReachStep st st' rest → (lkDecodeModel.inv rt st' (bagAdd ex' rest) ⋆ R) m' →
        Q (false, 0#64, err, ()) m') ∧
      (∀ (res : BitVec 64) (st' : DecodeSt) (s : List UInt8) (m' : Mem 64),
        res ≠ 0#64 → LkReachStep st st' rest → (st.1 ⊆_heap st'.1) →
        lkDecodeModel.den st' res (.name (.str vPre s)) →
        (lkDecodeModel.inv rt st' (bagAdd (bagSingle res) rest) ⋆ R) m' →
        Q (true, res, 0#32, ()) m')

@[expose] def lkQuotMkCinfoExpSafeSpec : Spec [i64, i64, i64, i64, i32] [.bool, i64, i32] :=
  fun (rt, nm, lps, ty, _kind, ()) m Q _ =>
    ∃ (st : DecodeSt) (rest : Bag) (vNm : LkName) (vLps : List LkName) (R : Mem 64 → Prop),
      0 < rest nm ∧ 0 < rest lps ∧
      lkDecodeModel.den st nm (.name vNm) ∧ lkDecodeModel.den st lps (.nameList vLps) ∧
      LkOptExprAny st ty ∧
      (lkDecodeModel.inv rt st (bagAdd (bagSingle ty) rest) ⋆ R) m ∧
      (∀ (err : BitVec 32) (st' : DecodeSt) (ex' : Bag) (m' : Mem 64),
        LkReachStep st st' rest → (lkDecodeModel.inv rt st' (bagAdd ex' rest) ⋆ R) m' →
        Q (false, 0#64, err, ()) m') ∧
      (∀ (res : BitVec 64) (st' : DecodeSt) (qv : LkQuotVal) (m' : Mem 64),
        res ≠ 0#64 → LkReachStep st st' rest →
        lkDecodeModel.den st' res (.cinfo (.quotInfo qv)) →
        (lkDecodeModel.inv rt st' (bagAdd (bagSingle res) rest) ⋆ R) m' →
        Q (true, res, 0#32, ()) m')

@[expose] def lkLeanCheckEqTypeSafeSpec : Spec [i64, i64, i64] [.bool, i32] :=
  lkLeanEnvAddQuotSafeSpec

/-! ## 2. `QuotRunInv` & `QuotRollback` Step Helpers -/

private theorem envData_mem_mono {st st' : DecodeSt} {envRaw : BitVec 64} {d : LkDecodeEnvData}
    {m : Mem 64} (hraw : ∀ ptr sz tok, lkDecodeModel.rawLive st ptr sz tok →
      lkDecodeModel.rawLive st' ptr sz tok)
    (hm : d.mem st envRaw m) : d.mem st' envRaw m := by
  unfold LkDecodeEnvData.mem at hm ⊢
  by_cases hes : d.es = 0#64
  · rw [ite_eq_left hes] at hm ⊢; exact hm
  · rw [ite_eq_right hes] at hm ⊢
    cases htok : d.tokEs with
    | none => rw [htok] at hm; exact False.elim hm
    | some tok =>
      rw [htok] at hm; exact ⟨hm.1, hraw _ _ _ hm.2.1, hm.2.2⟩

private theorem envData_mem_lift {rt envRaw : BitVec 64} {st st' : DecodeSt} {d : LkDecodeEnvData}
    {roots : Bag} {F : Mem 64 → Prop} {m : Mem 64}
    (hraw : ∀ ptr sz tok, lkDecodeModel.rawLive st ptr sz tok →
      lkDecodeModel.rawLive st' ptr sz tok)
    (hm : (lkDecodeModel.inv rt st' roots ⋆ d.mem st envRaw ⋆ F) m) :
    (lkDecodeModel.inv rt st' roots ⋆ d.mem st' envRaw ⋆ F) m := by
  have h1 : (d.mem st envRaw ⋆ (lkDecodeModel.inv rt st' roots ⋆ F)) m := by framecalc using hm
  have h2 : (d.mem st' envRaw ⋆ (lkDecodeModel.inv rt st' roots ⋆ F)) m :=
    sep_mono (fun _ hx => envData_mem_mono hraw hx) h1
  framecalc using h2

private abbrev QEnvInv (rt envRaw : BitVec 64) (st0 st : DecodeSt) (d : LkDecodeEnvData)
    (acc rest : Bag) (F : Mem 64 → Prop) (m : Mem 64) : Prop :=
  LkDecodePreservesReach st0 st rest (fun q => q = envRaw ∨ ∀ mF, F mF → q ∈ mF) ∧
  sfSafeEnvInv st envRaw d ∧
  (lkDecodeModel.inv rt st (bagAdd acc (bagAdd d.bag rest)) ⋆ d.mem st envRaw ⋆ F) m

private theorem qenv_step_ro {rt envRaw : BitVec 64} {st0 st st' : DecodeSt} {d : LkDecodeEnvData}
    {acc' rest : Bag} {F : Mem 64 → Prop} {m' : Mem 64}
    (hi : LkDecodePreservesReach st0 st rest (fun q => q = envRaw ∨ ∀ mF, F mF → q ∈ mF))
    (hEnv : sfSafeEnvInv st envRaw d)
    (hs : LkReachStep st st' (bagAdd d.bag rest))
    (hm' : (lkDecodeModel.inv rt st' (bagAdd acc' (bagAdd d.bag rest)) ⋆ d.mem st envRaw ⋆ F) m') :
    QEnvInv rt envRaw st0 st' d acc' rest F m' := by
  have hm'' := envData_mem_lift hs.1.2 hm'
  have hwf' := (lkDecodeInv_to_twoZoneExt_rc (by framecalc using hm'' :
    (lkDecodeModel.inv rt st' (bagAdd acc' (bagAdd d.bag rest)) ⋆
      (d.mem st' envRaw ⋆ F)) m')).2.2.1
  have hprD : LkDecodePreservesOn st st' d.bag (fun _ => True) :=
    ⟨fun q v hq hd => hs.1.1 q v (bagAdd_pos_left hq) hd, fun p sz tok _ h => hs.1.2 p sz tok h⟩
  have hEnv' := sfSafeEnvInv_preserve hEnv hprD hwf'
  have hprR : LkDecodePreservesReach st st' rest (fun q => q = envRaw ∨ ∀ mF, F mF → q ∈ mF) :=
    (hs.mono fun _ h => bagAdd_pos_right h).to_preservesReach
  exact ⟨hi.trans hprR, hEnv', hm''⟩

private theorem qenv_dec_one {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hDec : Γ.Has "lk_dec" lkDecReachSpec)
    {rt envRaw o : BitVec 64} {st0 st : DecodeSt} {d : LkDecodeEnvData} {acc rest : Bag}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hi : QEnvInv rt envRaw st0 st d (bagAdd (bagSingle o) acc) rest F m)
    {k : Tup Val [i32] → Expr Val Cont rs}
    (hk : ∀ rc st' ex' m', QEnvInv rt envRaw st0 st' d (bagAdd ex' acc) rest F m' →
      wp Γ Q X (k (rc, ())) m') :
    wp Γ Q X (.call (as := [i64, i64]) (bs := [i32]) "lk_dec" (Arg.var rt, Arg.var o, ()) k) m := by
  apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val, lkDecReachSpec]
  have hm0 : (lkDecodeModel.inv rt st (bagAdd (bagSingle o) (bagAdd acc (bagAdd d.bag rest))) ⋆
      (d.mem st envRaw ⋆ F)) m := by
    have hm := hi.2.2
    rw [show bagAdd (bagAdd (bagSingle o) acc) (bagAdd d.bag rest) =
      bagAdd (bagSingle o) (bagAdd acc (bagAdd d.bag rest)) by
        funext q; simp only [bagAdd]; omega] at hm
    framecalc using hm
  refine ⟨st, bagAdd acc (bagAdd d.bag rest), d.mem st envRaw ⋆ F, hm0,
    fun rc st' ex' m' hpr hle hm' => ?_⟩
  have hs : LkReachStep st st' (bagAdd d.bag rest) :=
    LkReachStep.mono ⟨hpr, hle⟩ fun _ h => bagAdd_pos_right h
  have hm'' : (lkDecodeModel.inv rt st' (bagAdd (bagAdd ex' acc) (bagAdd d.bag rest)) ⋆
      d.mem st envRaw ⋆ F) m' := by
    have hm1 : (lkDecodeModel.inv rt st' (bagAdd ex' (bagAdd acc (bagAdd d.bag rest))) ⋆
        d.mem st envRaw ⋆ F) m' := by framecalc using hm'
    rwa [show bagAdd (bagAdd ex' acc) (bagAdd d.bag rest) =
      bagAdd ex' (bagAdd acc (bagAdd d.bag rest)) by funext q; simp only [bagAdd]; omega]
  exact hk rc st' ex' m' (qenv_step_ro hi.1 hi.2.1 hs hm'')

private theorem qenv_erase_opt {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hErase : Γ.Has "lk_env_erase" lkEnvEraseExtSpec)
    {rt pool envRaw nmPtr : BitVec 64} {st0 st : DecodeSt} {d : LkDecodeEnvData} {acc rest : Bag}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hOpt : nmPtr = 0#64 ∨ ∃ nm : LkName, LiveNameIn st.1 nmPtr nm)
    (hi : QEnvInv rt envRaw st0 st d acc rest F m)
    {k : Tup Val [i32] → Expr Val Cont rs}
    (hk : ∀ rc st' ex' d' m',
      LkDecodePreservesReach st st' (bagAdd acc rest)
        (fun q => q = envRaw ∨ ∀ mF, F mF → q ∈ mF) →
      QEnvInv rt envRaw st0 st' d' (bagAdd ex' acc) rest F m' →
      wp Γ Q X (k (rc, ())) m') :
    wp Γ Q X (.call (as := [i64, i64, i64, i64]) (bs := [i32]) "lk_env_erase"
      (Arg.var rt, Arg.var pool, Arg.var envRaw, Arg.var nmPtr, ()) k) m := by
  apply wp_call_of_spec; apply hErase; dsimp only [vals, Arg.val]
  rcases hOpt with rfl | ⟨nm, hNm⟩
  · dsimp only [lkEnvEraseExtSpec]; rw [ite_eq_left (Or.inr rfl)]
    exact hk 0#32 st bagEmpty d m (LkDecodePreservesReach.refl _ _ _)
      ⟨hi.1, hi.2.1, by simpa only [bagAdd_empty_left] using hi.2.2⟩
  · have hm' : (lkDecodeModel.inv rt st (bagAdd d.bag (bagAdd acc rest)) ⋆
        d.mem st envRaw ⋆ F) m := by
      have hm := hi.2.2
      rwa [show bagAdd acc (bagAdd d.bag rest) = bagAdd d.bag (bagAdd acc rest) by
        funext q; simp only [bagAdd]; omega] at hm
    have hE := sfSafeEnv_erase_step (pool := pool) (Q := fun r m' => wp Γ Q X (k r) m')
      hi.2.1 hNm hm' fun rc st' ex' d' m' hpr hEnv' hm'' =>
        hk rc st' ex' d' m' hpr
          ⟨hi.1.trans (hpr.mono (fun _ h => bagAdd_pos_right h) fun _ h => h), hEnv', by
            have hm := hm''
            rwa [show bagAdd ex' (bagAdd d'.bag (bagAdd acc rest)) =
              bagAdd (bagAdd ex' acc) (bagAdd d'.bag rest) by
                funext q; simp only [bagAdd]; omega] at hm⟩
    exact lkEnvEraseExtSpec_mono _ _ _ _ _ _ hE fun _ _ h => h

private theorem bagOfEnvSlots_pos_cinfo {ss : List LkEnvSlot} {s : LkEnvSlot}
    (hm : s ∈ ss) (hu : (s.state &&& 3#64) = 1#64) : 0 < bagOfEnvSlots ss s.cinfo := by
  induction ss with
  | nil => cases hm
  | cons hd tl ih =>
    dsimp only [bagOfEnvSlots]
    rcases List.mem_cons.mp hm with rfl | htl
    · rw [ite_eq_left hu]
      simp only [bagAdd, bagSingle, ↓reduceIte]; omega
    · by_cases hhd : (hd.state &&& 3#64) = 1#64
      · rw [ite_eq_left hhd]; simp only [bagAdd]; have := ih htl; omega
      · rw [ite_eq_right hhd]; exact ih htl

private theorem sfSafeEnv_findRt_step_bag {rt pool envRaw nmPtr : BitVec 64} {nm : LkName}
    {st : DecodeSt} {roots : Bag} {d : LkDecodeEnvData} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hEnv : sfSafeEnvInv st envRaw d) (hNm : LiveNameIn st.1 nmPtr nm)
    (hm : (lkDecodeModel.inv rt st (bagAdd d.bag roots) ⋆ d.mem st envRaw ⋆ R) m)
    (hQ : ∀ ci : BitVec 64,
      (ci = 0#64 ∨ (0 < d.bag ci ∧ ∃ ciV : LkConstInfo, LiveCInfoIn st.1 ci ciV)) →
      Q (ci, ()) m) :
    lkSfEnvFindRtLocalSpec (rt, pool, envRaw, nmPtr, ()) m Q X := by
  dsimp only [lkSfEnvFindRtLocalSpec, lkSfEnvFindLocalSpec]
  have hup := lkDecodeInv_liveName_to_upNameAt
    (by framecalc using hm :
      (lkDecodeModel.inv rt st (bagAdd d.bag roots) ⋆ (d.mem st envRaw ⋆ R)) m) hNm
  rw [ite_eq_right (not_or.mpr ⟨hEnv.1, hup.ne_zero⟩)]
  obtain ⟨mE, mRest, hu, hd, hEm, hRest⟩ := sep_iff.mp (by framecalc using hm :
    (d.mem st envRaw ⋆ (lkDecodeModel.inv rt st (bagAdd d.bag roots) ⋆ R)) m)
  unfold LkDecodeEnvData.mem at hEm
  by_cases hes : d.es = 0#64
  · rw [ite_eq_left hes] at hEm
    have hcap0 := (hEnv.2.1 hes).1
    have hM0 : (lkEnvFullMem envRaw 0#64 0#64 d.len d.tombs d.qi d.tl d.ver 0#64 d.upGen ⋆
        Eq mRest) m := by
      have t := sep_iff.mpr ⟨mE, mRest, hu, hd, hEm.2.2, rfl⟩; rwa [hcap0] at t
    refine ⟨0#64, 0#64, _, by unfold lkEnvFullMem lkEnvStructMem at hM0; framecalc using hM0, ?_⟩
    rw [ite_eq_right (by decide)]; exact hQ 0#64 (Or.inl rfl)
  · rw [ite_eq_right hes] at hEm
    obtain ⟨hcapPos, hpow, hclt, _, _, htok, hsl, _, _, _, hliveS, _, _⟩ := hEnv.2.2 hes
    rw [htok] at hEm; rcases hEm with ⟨_, _, hMemE⟩
    have hcapNe : d.cap ≠ 0#64 := fun h => by rw [h] at hcapPos; simp at hcapPos
    obtain ⟨kns, hMeta, _⟩ := sfSafeEnvInv_to_slotsMeta
      (by framecalc using hm :
        (lkDecodeModel.inv rt st (bagAdd d.bag roots) ⋆ (d.mem st envRaw ⋆ R)) m) hEnv hes
    have hAll : (lkEnvFullMem envRaw d.es d.cap d.len d.tombs d.qi d.tl d.ver 0#64 d.upGen ⋆
        lkEnvSlots d.es d.slots ⋆
        (lkDecodeModel.rawSlack d.es (d.cap.toNat * 32) (allocCap (d.cap.toNat * 32)) ⋆
          Eq mRest)) m := by
      have t := sep_iff.mpr ⟨mE, mRest, hu, hd, hMemE, rfl⟩; framecalc using t
    refine ⟨d.es, d.cap, _, by unfold lkEnvFullMem lkEnvStructMem at hAll; framecalc using hAll, ?_⟩
    rw [ite_eq_left ⟨hcapNe, hes⟩]
    refine ⟨d.slots, kns, nm, _, hpow, hclt, hsl, by framecalc using hAll, hup, hMeta, ?_⟩
    cases hpr : lkEnvFindSlot d.slots kns nm.hash nm (d.cap - 1#64)
        (nm.hash &&& (d.cap - 1#64)) d.cap.toNat with
    | none => dsimp only; exact hQ 0#64 (Or.inl rfl)
    | some j =>
      dsimp only
      have hj := UnivAddDeclCoreWpTable.lkEnvFindSlot_some_props hpr
      have hjlt : j < d.slots.length := hj.1
      have hget : d.slots[j]! = d.slots[j]'hjlt := getElem!_pos d.slots j hjlt
      rw [hget]
      have hmem := List.getElem_mem hjlt
      obtain ⟨_, ciV, _, _, hCi, _⟩ := hliveS _ hmem hj.2.1
      exact hQ _ (Or.inr ⟨bagOfEnvSlots_pos_cinfo hmem hj.2.1, ciV, hCi⟩)

private theorem liveCInfo_den {st : DecodeSt} {p : BitVec 64} {ci : LkConstInfo}
    (h : LiveCInfoIn st.1 p ci) : lkDecodeModel.den st p (.cinfo ci) :=
  ⟨by cases ci <;> (rcases h with ⟨_, hc, _⟩; exact hc.1), h⟩

private theorem qenv_cinfo_mono {st st' : DecodeSt} {r : Bag} {p : BitVec 64} {ci : LkConstInfo}
    (hp : 0 < r p) (hCi : LiveCInfoIn st.1 p ci) (hs : LkReachStep st st' r) :
    LiveCInfoIn st'.1 p ci :=
  (hs.1.1 p (.cinfo ci) hp (liveCInfo_den hCi)).2

private theorem twoZoneCtor_heap_c {H : LkHeapMap} {p : BitVec 64} {tag : Nat}
    {objs : List (BitVec 64)} {sc : List UInt8}
    (hc : LkTwoZoneCtor H LkPersistMap.empty p tag objs sc) :
    ∃ o : LkHeapObj, H p = some o ∧ o.hdr.tag.toNat = tag ∧
      o.hdr.other.toNat = objs.length ∧ o.pay = .ctor objs sc := by
  rcases hc.2.2 with h | ⟨_, hp, _⟩
  · exact h
  · cases hp

private theorem sfCinfo_inductVal_ctors_extract_live {rt p : BitVec 64} {iv : LkInductiveVal}
    {st : DecodeSt} {roots : Bag} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (lkDecodeModel.inv rt st roots ⋆ R) m) (hCi : LiveCInfoIn st.1 p (.inductInfo iv)) :
    ∃ (vp ctP : BitVec 64) (R1 R2 : Mem 64 → Prop),
      (cell64 (p + 8#64) vp ⋆ R1) m ∧ (cell64 (vp + 40#64) ctP ⋆ R2) m ∧
      LkListRealizes st.1 LkPersistMap.empty (LkName.Realizes st.1 LkPersistMap.empty)
        iv.ctors ctP ∧
      (∀ (st' : DecodeSt) (r : Bag), 0 < r p → LkReachStep st st' r →
        LiveCInfoIn st'.1 p (.inductInfo iv) ∧
        LkListRealizes st'.1 LkPersistMap.empty (LkName.Realizes st'.1 LkPersistMap.empty)
          iv.ctors ctP) := by
  rcases hCi with ⟨vp, hc1, hrf, cvP, np, ni, allP, ctP, sc, hc2, hcv, hnp, hni, hall, hCt, hsc⟩
  obtain ⟨o1, ho1, _, _, hp1⟩ := twoZoneCtor_heap_c hc1
  obtain ⟨F1, hF1⟩ := lkDecodeInv_obj_sep_lt hm ho1
  obtain ⟨R1, h1⟩ := lkHeapObj_ctor_field_sep hp1 hF1 0 (by simp)
  obtain ⟨o2, ho2, _, _, hp2⟩ := twoZoneCtor_heap_c hc2
  obtain ⟨F2, hF2⟩ := lkDecodeInv_obj_sep_lt hm ho2
  obtain ⟨R2, h2⟩ := lkHeapObj_ctor_field_sep hp2 hF2 4 (by simp)
  refine ⟨vp, ctP, R1, R2,
    by simpa only [show (8#64 + BitVec.ofNat 64 (0 * 8) : BitVec 64) = 8#64 from rfl,
      BitVec.add_assoc, List.getElem_cons_zero] using h1,
    by simpa only [show (8#64 + BitVec.ofNat 64 (4 * 8) : BitVec 64) = 40#64 from rfl,
      BitVec.add_assoc, List.getElem_cons_succ, List.getElem_cons_zero] using h2,
    hCt, fun st' r hpos hs => ?_⟩
  have hCi' : LiveCInfoIn st'.1 p (.inductInfo iv) :=
    qenv_cinfo_mono hpos
      ⟨vp, hc1, hrf, cvP, np, ni, allP, ctP, sc, hc2, hcv, hnp, hni, hall, hCt, hsc⟩ hs
  refine ⟨hCi', ?_⟩
  rcases hCi' with ⟨vp', hc1', _, _, _, _, _, ctP', _, hc2', _, _, _, _, hCt', _⟩
  obtain ⟨o1', ho1', _, _, hp1'⟩ := twoZoneCtor_heap_c hc1'
  obtain ⟨o2', ho2', _, _, hp2'⟩ := twoZoneCtor_heap_c hc2'
  have hpR : HeapReach st.1 (fun q => 0 < r q) p := TwoZoneReach.root hpos
  obtain ⟨o1m, ho1m, hpay1, _⟩ := hs.2 p o1 hpR ho1
  have hvpeq : vp' = vp := by
    rw [ho1'] at ho1m; cases Option.some.inj ho1m
    rw [hp1', hp1] at hpay1; injection hpay1 with hL _
    exact (List.cons.inj hL).1
  subst hvpeq
  have hvpR : HeapReach st.1 (fun q => 0 < r q) vp' :=
    TwoZoneReach.step hpR (Or.inl ⟨5, [vp'], [], hc1, by simp⟩)
  obtain ⟨o2m, ho2m, hpay2, _⟩ := hs.2 vp' o2 hvpR ho2
  have hcteq : ctP' = ctP := by
    rw [ho2'] at ho2m; cases Option.some.inj ho2m
    rw [hp2', hp2] at hpay2; injection hpay2 with hL _
    have h4 := congrArg (fun l => l[4]?) hL
    simpa using h4
  rwa [← hcteq]

private theorem qenv_liveName_mono {st st' : DecodeSt} {r : Bag} {KeepRaw : BitVec 64 → Prop}
    {p : BitVec 64} {nm : LkName}
    (hp : 0 < r p) (hNm : LiveNameIn st.1 p nm) (hpr : LkDecodePreservesReach st st' r KeepRaw) :
    LiveNameIn st'.1 p nm :=
  (hpr.1.1 p (.name nm) hp (liveName_den_of_pos hNm)).2

/-! ## 3. Real-C0 WPs for `lean__quot_*` Wrappers & `lean__check_eq_type` -/

theorem lean__quot_check_fresh_safe_wp (Γ : Env)
    (hCont : Γ.Has "lk_env_contains" lkSfEnvContainsLocalSpec) :
    ∀ xs m Q X, lkQuotCheckFreshSafeSpec xs m Q X →
      Func.wp Γ lean__quot_check_fresh.body xs m Q X := by
  dsimp [lean__quot_check_fresh]
  rintro ⟨rt, pool, envRaw, nmPtr, ⟨⟩⟩ m Q X ⟨nm, st, roots, d, R, hEnv, hNm, hm, hq⟩
  unfold Func.wp lean__quot_check_fresh_body
  sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hCont; dsimp only [vals, Arg.val]
    refine (show ∀ P, lkSfEnvContainsLocalSpec (pool, envRaw, nmPtr, ()) m P
      (fun _ _ _ _ => False) → lkSfEnvContainsLocalSpec (pool, envRaw, nmPtr, ()) m P X
      from fun _ h => h) _ ?_
    refine sfSafeEnv_contains_step (pool := pool) hEnv hNm hm fun rc hrc => ?_
    rcases hrc with rfl | rfl
    · have h0 := hq true 0#32; clear hq; sym => fsteps
    · have h1 := hq false 2#32; clear hq; sym => fsteps

theorem lean__quot_add_const_safe_wp (Γ : Env)
    (hAdd : Γ.Has "lk_env_add_const" lkSfEnvAddConstLocalSpec)
    (hErr : Γ.Has "lk_quot_err_of_env_rc" lkQuotErrOfEnvRcSpec) :
    ∀ xs m Q X, lkQuotAddConstSafeSpec xs m Q X →
      Func.wp Γ lean__quot_add_const.body xs m Q X := by
  dsimp [lean__quot_add_const]
  rintro ⟨rt, pool, envRaw, ciPtr, ⟨⟩⟩ m Q X ⟨ci, st, roots, d, F, hrtNe, hEnv, hCi, hm, hq⟩
  unfold Func.wp lean__quot_add_const_body
  sym => fsteps; ftactic =>
    apply wp_call_of_spec; apply hAdd; dsimp only [vals, Arg.val]
    change lkSfEnvAddConstLocalSpec (rt, pool, envRaw, ciPtr, ()) m _ (fun _ _ _ _ => False)
    refine sfSafeEnv_addConst_step (pool := pool) hrtNe hEnv hCi hm
      fun rc st' d' m' hpr hEnv' hm' => ?_
    by_cases h0 : rc = 0#32
    · subst h0; have h1 := hq true 0#32 st' d' m' hpr hEnv' hm'; clear hq; sym => fsteps
    · sym => fsteps; ftactic =>
        apply wp_call_of_spec; apply hErr; dsimp only [vals, Arg.val, lkQuotErrOfEnvRcSpec]
        have h1 := hq false (lkQuotErrOfEnvRc rc) st' d' m' hpr hEnv' hm'
        clear hq; sym => fsteps

theorem lean__quot_mk_name_exp_safe_wp (Γ : Env)
    (hMkNm : Γ.Has "lk_quot_mk_name" lkQuotMkNameReachSpec) :
    ∀ xs m Q X, lkQuotMkNameExpSafeSpec xs m Q X →
      Func.wp Γ lean__quot_mk_name_exp.body xs m Q X := by
  dsimp [lean__quot_mk_name_exp]
  rintro ⟨rt, pre, spec, ⟨⟩⟩ m Q X ⟨st, rest, vPre, R, hSp, hPre, hm, hoom, hok⟩
  unfold Func.wp lean__quot_mk_name_exp_body
  sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hMkNm; dsimp only [vals, Arg.val, lkQuotMkNameReachSpec]
    exact ⟨st, rest, vPre, R, hSp, hPre, hm,
      fun st' ex' m' hs hm' => by
        have hq := hoom 15#32 st' ex' m' hs hm'; clear hoom hok; sym => fsteps,
      fun res st' s m' hne hs hle hden hm' => by
        have hq := hok res st' s m' hne hs hle hden hm'; clear hoom hok; sym => fsteps⟩

theorem lean__quot_mk_cinfo_exp_safe_wp (Γ : Env)
    (hMkCi : Γ.Has "lk_quot_mk_cinfo" lkQuotMkCinfoReachSpec) :
    ∀ xs m Q X, lkQuotMkCinfoExpSafeSpec xs m Q X →
      Func.wp Γ lean__quot_mk_cinfo_exp.body xs m Q X := by
  dsimp [lean__quot_mk_cinfo_exp]
  rintro ⟨rt, nm, lps, ty, kind, ⟨⟩⟩ m Q X
    ⟨st, rest, vNm, vLps, R, hpNm, hpLps, hdNm, hdLps, hty, hm, hoom, hok⟩
  unfold Func.wp lean__quot_mk_cinfo_exp_body
  sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hMkCi; dsimp only [vals, Arg.val, lkQuotMkCinfoReachSpec]
    exact ⟨st, rest, vNm, vLps, R, hpNm, hpLps, hdNm, hdLps, hty, hm,
      fun st' ex' m' hs hm' => by
        have hq := hoom 15#32 st' ex' m' hs hm'; clear hoom hok; sym => fsteps,
      fun res st' qv m' hne hs hden hm' => by
        have hq := hok res st' qv m' hne hs hden hm'; clear hoom hok; sym => fsteps⟩

theorem lean__check_eq_type_safe_wp (Γ : Env)
    (hDec : Γ.Has "lk_dec" lkDecReachSpec)
    (hHead : Γ.Has "lk_list_head" lkListHeadSpec)
    (hLen : Γ.Has "lk_list_length" lkListLengthSpec)
    (hEqv : Γ.Has "lk_expr_eqv" lkExprEqvQuotSafeSpec)
    (hIsInd : Γ.Has "lk_cinfo_is_induct" (lkCinfoIsKindSpec 5#32))
    (hVal : Γ.Has "lk_cinfo_val" lkCinfoValSpec)
    (hLps : Γ.Has "lk_cinfo_lparams" (lkCinfoCValFieldSpec 1))
    (hTy : Γ.Has "lk_cinfo_type" (lkCinfoCValFieldSpec 2))
    (hCtors : Γ.Has "lk_induct_val_ctors" (lkFieldGetSpec 4))
    (hFind : Γ.Has "lk_env_find_rt" lkSfEnvFindRtLocalSpec)
    (hMkNmE : Γ.Has "lean__quot_mk_name_exp" lkQuotMkNameExpSafeSpec)
    (hExpEq : Γ.Has "lk_quot_mk_expected_eq_type" lkQuotMkExpEqReachSpec)
    (hExpR : Γ.Has "lk_quot_mk_expected_eq_refl_type" lkQuotMkExpEqReflReachSpec) :
    ∀ xs m Q X, lkLeanCheckEqTypeSafeSpec xs m Q X →
      Func.wp Γ lean__check_eq_type.body xs m Q X := by
  dsimp [lean__check_eq_type]
  rintro ⟨rt, pool, envRaw, ⟨⟩⟩ m Q X ⟨d, st, rest, F, hEnv, hm, hq⟩
  unfold Func.wp lean__check_eq_type_body
  by_cases hb : rt = 0#64 ∨ envRaw = 0#64
  · have hdone := hq false 13#32 st bagEmpty d m (LkDecodePreservesReach.refl _ _ _) hEnv
      (by simpa only [bagAdd_empty_left] using hm)
    clear hq; rcases hb with rfl | rfl
    · sym => fsteps
    · by_cases hr0 : rt = 0#64; · subst hr0; sym => fsteps
      sym => fsteps
  have hrt0 : rt ≠ 0#64 := fun hx => hb (Or.inl hx)
  have henv0 : envRaw ≠ 0#64 := fun hx => hb (Or.inr hx)
  sym => fsteps; ftactic =>
    apply wp_call_of_spec; apply hMkNmE; dsimp only [vals, Arg.val, lkQuotMkNameExpSafeSpec]
    refine ⟨st, bagAdd d.bag rest, .anonymous, d.mem st envRaw ⋆ F,
      by unfold LkQuotNameSpecOk; decide, rfl, by framecalc using hm,
      fun err st1 ex1 m1 hs1 hm1 => by
        have hm1' : (lkDecodeModel.inv rt st1 (bagAdd ex1 (bagAdd d.bag rest)) ⋆
            d.mem st envRaw ⋆ F) m1 := by framecalc using hm1
        have hi1 := qenv_step_ro (LkDecodePreservesReach.refl _ _ _) hEnv hs1 hm1'
        have hdone := hq false err st1 ex1 d m1 hi1.1 hi1.2.1 hi1.2.2
        clear hq; sym => fsteps,
      fun nmEq st1 sEq m1 hnmEqNe hs1 hle1 hdenEq hm1 => ?_⟩
    have hm1' : (lkDecodeModel.inv rt st1 (bagAdd (bagSingle nmEq) (bagAdd d.bag rest)) ⋆
        d.mem st envRaw ⋆ F) m1 := by framecalc using hm1
    have hi1 : QEnvInv rt envRaw st st1 d (bagSingle nmEq) rest F m1 :=
      qenv_step_ro (LkDecodePreservesReach.refl _ _ _) hEnv hs1 hm1'
    have hfin1 : ∀ {stX : DecodeSt} {exX : Bag} {mX : Mem 64}
        {aOk : Arg Val .bool} {aErr : Arg Val i32},
        QEnvInv rt envRaw st stX d (bagAdd (bagSingle nmEq) exX) rest F mX →
        wp Γ Q X (.call (as := [i64, i64]) (bs := [i32]) "lk_dec" (Arg.var rt, Arg.var nmEq, ())
          fun _ => .ret (rs := [.bool, i32]) (aOk, aErr, ())) mX := by
      intro stX exX mX aOk aErr hiX
      exact qenv_dec_one hDec hiX fun _ stY exY mY hiY =>
        hq aOk.val aErr.val stY (bagAdd exY exX) d mY hiY.1 hiY.2.1 hiY.2.2
    sym => fsteps; ftactic =>
      apply wp_call_of_spec; apply hFind; dsimp only [vals, Arg.val]
      have hm1F : (lkDecodeModel.inv rt st1 (bagAdd d.bag (bagAdd (bagSingle nmEq) rest)) ⋆
          d.mem st1 envRaw ⋆ F) m1 := by
        have hm := hi1.2.2
        rwa [show bagAdd (bagSingle nmEq) (bagAdd d.bag rest) =
          bagAdd d.bag (bagAdd (bagSingle nmEq) rest) by funext q; simp only [bagAdd]; omega] at hm
      refine sfSafeEnv_findRt_step_bag hi1.2.1 hdenEq.2 hm1F fun eqInfo hEqInfo => ?_
      rcases hEqInfo with rfl | ⟨hEqBag, eqCi, hEqCi⟩
      · sym => fsteps; ftactic =>
          exact hfin1 (exX := bagEmpty)
            ⟨hi1.1, hi1.2.1, by simpa only [bagAdd_empty_right] using hi1.2.2⟩
      have heqNe : eqInfo ≠ 0#64 := by
        cases eqCi <;> (rcases hEqCi with ⟨_, hc, _⟩; exact hc.1)
      have hm1_ := hi1.2.2
      have hm1Inv : (lkDecodeModel.inv rt st1 (bagAdd (bagSingle nmEq) (bagAdd d.bag rest)) ⋆
          (d.mem st1 envRaw ⋆ F)) m1 := by framecalc using hm1_
      sym => fsteps; ftactic =>
        apply wp_call_of_spec; apply hIsInd; dsimp only [vals, Arg.val]
        refine (show ∀ P, lkCinfoIsKindSpec 5#32 (eqInfo, ()) m1 P (fun _ _ _ _ => False) →
          lkCinfoIsKindSpec 5#32 (eqInfo, ()) m1 P X from fun _ h => h) _ ?_
        refine sfCinfo_isInduct_step hm1Inv hEqCi fun isInd hIsIndRes => ?_
        rcases hIsIndRes with rfl | ⟨rfl, iv, rfl⟩
        · sym => fsteps; ftactic =>
            exact hfin1 (exX := bagEmpty)
              ⟨hi1.1, hi1.2.1, by simpa only [bagAdd_empty_right] using hi1.2.2⟩
        sym => fsteps; ftactic =>
          apply wp_call_of_spec; apply hLps; dsimp only [vals, Arg.val]
          refine (show ∀ P, lkCinfoCValFieldSpec 1 (eqInfo, ()) m1 P (fun _ _ _ _ => False) →
            lkCinfoCValFieldSpec 1 (eqInfo, ()) m1 P X from fun _ h => h) _ ?_
          refine sfCinfo_lparams_step hm1Inv hEqCi fun eqLps hEqLps => ?_
          apply wp_call_of_spec; apply hLen; dsimp only [vals, Arg.val]
          refine (show ∀ P, lkListLengthSpec (eqLps, ()) m1 P (fun _ _ _ _ => False) →
            lkListLengthSpec (eqLps, ()) m1 P X from fun _ h => h) _ ?_
          refine sfList_length_step hm1Inv hEqLps ?_
          by_cases hnl : BitVec.ofNat 64 (LkConstInfo.inductInfo iv).levelParams.length ≠ 1#64
          · sym => fsteps; ftactic =>
              exact hfin1 (exX := bagEmpty)
                ⟨hi1.1, hi1.2.1, by simpa only [bagAdd_empty_right] using hi1.2.2⟩
          have hnl1 : (LkConstInfo.inductInfo iv).levelParams.length = 1 ∨
              1 < (LkConstInfo.inductInfo iv).levelParams.length := by
            have h := Classical.not_not.mp hnl
            have h0 : (LkConstInfo.inductInfo iv).levelParams.length ≠ 0 := fun hz => by
              rw [hz] at h; exact absurd h (by decide)
            omega
          obtain ⟨uEqNm, uEqRest, hLpsCons⟩ : ∃ x xs,
              (LkConstInfo.inductInfo iv).levelParams = x :: xs := by
            cases hlp : (LkConstInfo.inductInfo iv).levelParams with
            | nil => rw [hlp] at hnl1; simp at hnl1
            | cons x xs => exact ⟨x, xs, rfl⟩
          rw [hLpsCons] at hEqLps
          sym => fsteps; ftactic =>
            obtain ⟨eqVal, eqCtors, R1, R2, hV1, hV2, hCtorsL, hCtorsMono⟩ :=
              sfCinfo_inductVal_ctors_extract_live hm1Inv hEqCi
            apply wp_call_of_spec; apply hVal
            dsimp only [vals, Arg.val, lkCinfoValSpec, lkFieldGetSpec]
            refine ⟨eqVal, R1, hV1, ?_⟩
            apply wp_call_of_spec; apply hCtors; dsimp only [vals, Arg.val, lkFieldGetSpec]
            refine ⟨eqCtors, R2, hV2, ?_⟩
            apply wp_call_of_spec; apply hLen; dsimp only [vals, Arg.val]
            refine (show ∀ P, lkListLengthSpec (eqCtors, ()) m1 P (fun _ _ _ _ => False) →
              lkListLengthSpec (eqCtors, ()) m1 P X from fun _ h => h) _ ?_
            refine sfList_length_step hm1Inv hCtorsL ?_
            by_cases hnc : BitVec.ofNat 64 iv.ctors.length ≠ 1#64
            · sym => fsteps; ftactic =>
                exact hfin1 (exX := bagEmpty)
                  ⟨hi1.1, hi1.2.1, by simpa only [bagAdd_empty_right] using hi1.2.2⟩
            obtain ⟨reflNmV, reflRest, hCtCons⟩ : ∃ x xs, iv.ctors = x :: xs := by
              have h := Classical.not_not.mp hnc
              cases hct : iv.ctors with
              | nil => rw [hct] at h; exact absurd h (by decide)
              | cons x xs => exact ⟨x, xs, rfl⟩
            sym => fsteps; ftactic =>
              apply wp_call_of_spec; apply hHead; dsimp only [vals, Arg.val]
              refine (show ∀ P, lkListHeadSpec (eqLps, ()) m1 P (fun _ _ _ _ => False) →
                lkListHeadSpec (eqLps, ()) m1 P X from fun _ h => h) _ ?_
              refine sfList_head_step hm1Inv hEqLps fun uEqP huEqP => ?_
              apply wp_call_of_spec; apply hExpEq
              dsimp only [vals, Arg.val, lkQuotMkExpEqReachSpec]
              refine ⟨st1, bagAdd (bagSingle nmEq) (bagAdd d.bag rest), uEqNm,
                d.mem st1 envRaw ⋆ F, huEqP, hm1Inv, fun expEq st2 ex2 m2 hs2 hexpEq hm2 => ?_⟩
              have hm2a : (lkDecodeModel.inv rt st2
                  (bagAdd (bagAdd (bagSingle expEq) (bagAdd (bagSingle nmEq) ex2))
                    (bagAdd d.bag rest)) ⋆ d.mem st1 envRaw ⋆ F) m2 := by
                have hm2' : (lkDecodeModel.inv rt st2 (bagAdd (bagSingle expEq) (bagAdd ex2
                    (bagAdd (bagSingle nmEq) (bagAdd d.bag rest)))) ⋆
                    d.mem st1 envRaw ⋆ F) m2 := by framecalc using hm2
                rwa [show bagAdd (bagAdd (bagSingle expEq) (bagAdd (bagSingle nmEq) ex2))
                  (bagAdd d.bag rest) = bagAdd (bagSingle expEq) (bagAdd ex2
                    (bagAdd (bagSingle nmEq) (bagAdd d.bag rest))) by
                      funext q; simp only [bagAdd]; omega]
              have hi2 : QEnvInv rt envRaw st st2 d
                  (bagAdd (bagSingle expEq) (bagAdd (bagSingle nmEq) ex2)) rest F m2 :=
                qenv_step_ro hi1.1 hi1.2.1 (hs2.mono fun _ h => bagAdd_pos_right h) hm2a
              by_cases hexp0 : expEq = 0#64
              · subst hexp0; sym => fsteps; ftactic =>
                  exact hfin1 (exX := bagAdd (bagSingle 0#64) ex2)
                    ⟨hi2.1, hi2.2.1, by
                      have hm := hi2.2.2
                      rwa [show bagAdd (bagAdd (bagSingle nmEq) (bagAdd (bagSingle 0#64) ex2))
                        (bagAdd d.bag rest) = bagAdd (bagAdd (bagSingle 0#64)
                          (bagAdd (bagSingle nmEq) ex2)) (bagAdd d.bag rest) by
                            funext q; simp only [bagAdd]; omega]⟩
              rcases hexpEq with rfl | ⟨eExpEq, hdExpEq, hshExpEq⟩; · exact absurd rfl hexp0
              have hEqPos1 : 0 < bagAdd (bagSingle nmEq) (bagAdd d.bag rest) eqInfo :=
                bagAdd_pos_right (bagAdd_pos_left hEqBag)
              have ⟨hEqCi2, _⟩ := hCtorsMono st2 _ hEqPos1 hs2
              have hm2_ := hi2.2.2
              have hm2Inv : (lkDecodeModel.inv rt st2
                  (bagAdd (bagAdd (bagSingle expEq) (bagAdd (bagSingle nmEq) ex2))
                    (bagAdd d.bag rest)) ⋆ (d.mem st2 envRaw ⋆ F)) m2 := by framecalc using hm2_
              sym => fsteps; ftactic =>
                apply wp_call_of_spec; apply hTy; dsimp only [vals, Arg.val]
                refine (show ∀ P, lkCinfoCValFieldSpec 2 (eqInfo, ()) m2 P (fun _ _ _ _ => False) →
                  lkCinfoCValFieldSpec 2 (eqInfo, ()) m2 P X from fun _ h => h) _ ?_
                refine sfCinfo_type_step hm2Inv hEqCi2 fun eqTyP hEqTy => ?_
                apply wp_call_of_spec; apply hEqv; dsimp only [vals, Arg.val, lkExprEqvQuotSafeSpec]
                refine ⟨st2, bagAdd (bagAdd (bagSingle expEq) (bagAdd (bagSingle nmEq) ex2))
                    (bagAdd d.bag rest), eExpEq, (LkConstInfo.inductInfo iv).type,
                    d.mem st2 envRaw ⋆ F, hdExpEq.2, hEqTy, Or.inl hshExpEq, hm2Inv,
                  fun eq1 m2' hm2' => ?_⟩
                have hi2' : QEnvInv rt envRaw st st2 d
                    (bagAdd (bagSingle expEq) (bagAdd (bagSingle nmEq) ex2)) rest F m2' :=
                  ⟨hi2.1, hi2.2.1, by framecalc using hm2'⟩
                have hfin2 : ∀ {aOk : Arg Val .bool} {aErr : Arg Val i32},
                    wp Γ Q X (.call (as := [i64, i64]) (bs := [i32]) "lk_dec"
                      (Arg.var rt, Arg.var expEq, ()) fun _ =>
                      .call (as := [i64, i64]) (bs := [i32]) "lk_dec"
                        (Arg.var rt, Arg.var nmEq, ()) fun _ =>
                        .ret (rs := [.bool, i32]) (aOk, aErr, ())) m2' := by
                  intro aOk aErr
                  exact qenv_dec_one hDec hi2' fun _ stX exX mX hiX =>
                    hfin1 (exX := bagAdd exX ex2) ⟨hiX.1, hiX.2.1, by
                      have hm := hiX.2.2
                      rwa [show bagAdd (bagAdd (bagSingle nmEq) (bagAdd exX ex2))
                        (bagAdd d.bag rest) = bagAdd (bagAdd exX (bagAdd (bagSingle nmEq) ex2))
                          (bagAdd d.bag rest) by funext q; simp only [bagAdd]; omega]⟩
                by_cases h2e : eq1 = 2#32
                · subst h2e; sym => fsteps; ftactic => exact hfin2
                by_cases h1e : eq1 ≠ 1#32
                · sym => fsteps; ftactic => exact hfin2
                have h1eq : eq1 = 1#32 := Classical.not_not.mp h1e; subst h1eq
                sym => fsteps; ftactic =>
                  apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val, lkDecReachSpec]
                  have hm2d : (lkDecodeModel.inv rt st2
                      (bagAdd (bagSingle expEq) (bagAdd (bagAdd (bagSingle nmEq) ex2)
                        (bagAdd d.bag rest))) ⋆ (d.mem st2 envRaw ⋆ F)) m2' := by
                    have hm := hi2'.2.2
                    rw [show bagAdd (bagAdd (bagSingle expEq) (bagAdd (bagSingle nmEq) ex2))
                      (bagAdd d.bag rest) = bagAdd (bagSingle expEq) (bagAdd
                        (bagAdd (bagSingle nmEq) ex2) (bagAdd d.bag rest)) by
                          funext q; simp only [bagAdd]; omega] at hm
                    framecalc using hm
                  refine ⟨st2, bagAdd (bagAdd (bagSingle nmEq) ex2) (bagAdd d.bag rest),
                    d.mem st2 envRaw ⋆ F, hm2d, fun _ st3 ex3 m3 hpr3 hle3 hm3 => ?_⟩
                  have hs3 : LkReachStep st2 st3
                      (bagAdd (bagAdd (bagSingle nmEq) ex2) (bagAdd d.bag rest)) := ⟨hpr3, hle3⟩
                  have hs13 : LkReachStep st1 st3
                      (bagAdd (bagSingle nmEq) (bagAdd d.bag rest)) :=
                    hs2.trans (hs3.mono fun q hq => by
                      simp only [bagAdd] at hq ⊢; omega)
                  have hm3a : (lkDecodeModel.inv rt st3
                      (bagAdd (bagAdd (bagSingle nmEq) (bagAdd ex3 ex2)) (bagAdd d.bag rest)) ⋆
                      d.mem st2 envRaw ⋆ F) m3 := by
                    have hm3' : (lkDecodeModel.inv rt st3
                        (bagAdd ex3 (bagAdd (bagAdd (bagSingle nmEq) ex2) (bagAdd d.bag rest))) ⋆
                        d.mem st2 envRaw ⋆ F) m3 := by framecalc using hm3
                    rwa [show bagAdd (bagAdd (bagSingle nmEq) (bagAdd ex3 ex2))
                      (bagAdd d.bag rest) = bagAdd ex3 (bagAdd (bagAdd (bagSingle nmEq) ex2)
                        (bagAdd d.bag rest)) by funext q; simp only [bagAdd]; omega]
                  have hi3 : QEnvInv rt envRaw st st3 d
                      (bagAdd (bagSingle nmEq) (bagAdd ex3 ex2)) rest F m3 :=
                    qenv_step_ro hi2'.1 hi2'.2.1 (hs3.mono fun _ h => bagAdd_pos_right h) hm3a
                  have ⟨_, hCtors3⟩ := hCtorsMono st3 _ hEqPos1 hs13
                  rw [hCtCons] at hCtors3
                  have hdenEq3 : lkDecodeModel.den st3 nmEq (.name (.str .anonymous sEq)) :=
                    hs13.1.1 nmEq _ (bagAdd_pos_left (bagSingle_pos nmEq)) hdenEq
                  have hm3_ := hi3.2.2
                  have hm3Inv : (lkDecodeModel.inv rt st3
                      (bagAdd (bagAdd (bagSingle nmEq) (bagAdd ex3 ex2)) (bagAdd d.bag rest)) ⋆
                      (d.mem st3 envRaw ⋆ F)) m3 := by framecalc using hm3_
                  apply wp_call_of_spec; apply hHead; dsimp only [vals, Arg.val]
                  refine (show ∀ P, lkListHeadSpec (eqCtors, ()) m3 P (fun _ _ _ _ => False) →
                    lkListHeadSpec (eqCtors, ()) m3 P X from fun _ h => h) _ ?_
                  refine sfList_head_step hm3Inv hCtors3 fun reflNmP hReflNm => ?_
                  apply wp_call_of_spec; apply hFind; dsimp only [vals, Arg.val]
                  have hm3F : (lkDecodeModel.inv rt st3
                      (bagAdd d.bag (bagAdd (bagAdd (bagSingle nmEq) (bagAdd ex3 ex2)) rest)) ⋆
                      d.mem st3 envRaw ⋆ F) m3 := by
                    have hm := hi3.2.2
                    rwa [show bagAdd (bagAdd (bagSingle nmEq) (bagAdd ex3 ex2))
                      (bagAdd d.bag rest) = bagAdd d.bag (bagAdd
                        (bagAdd (bagSingle nmEq) (bagAdd ex3 ex2)) rest) by
                          funext q; simp only [bagAdd]; omega] at hm
                  refine sfSafeEnv_findRt_step_bag hi3.2.1 hReflNm hm3F fun rInfo hrInfo => ?_
                  rcases hrInfo with rfl | ⟨hrBag, rCi, hrCi⟩
                  · sym => fsteps; ftactic => exact hfin1 hi3
                  have hrNe : rInfo ≠ 0#64 := by
                    cases rCi <;> (rcases hrCi with ⟨_, hc, _⟩; exact hc.1)
                  sym => fsteps; ftactic =>
                    apply wp_call_of_spec; apply hLps; dsimp only [vals, Arg.val]
                    refine (show ∀ P, lkCinfoCValFieldSpec 1 (rInfo, ()) m3 P
                      (fun _ _ _ _ => False) → lkCinfoCValFieldSpec 1 (rInfo, ()) m3 P X
                      from fun _ h => h) _ ?_
                    refine sfCinfo_lparams_step hm3Inv hrCi fun rLps hrLps => ?_
                    apply wp_call_of_spec; apply hLen; dsimp only [vals, Arg.val]
                    refine (show ∀ P, lkListLengthSpec (rLps, ()) m3 P (fun _ _ _ _ => False) →
                      lkListLengthSpec (rLps, ()) m3 P X from fun _ h => h) _ ?_
                    refine sfList_length_step hm3Inv hrLps ?_
                    by_cases hnrl : BitVec.ofNat 64 rCi.levelParams.length ≠ 1#64
                    · sym => fsteps; ftactic => exact hfin1 hi3
                    obtain ⟨uReflNm, uReflRest, hrLpsCons⟩ : ∃ x xs,
                        rCi.levelParams = x :: xs := by
                      have h := Classical.not_not.mp hnrl
                      cases hlp : rCi.levelParams with
                      | nil => rw [hlp] at h; exact absurd h (by decide)
                      | cons x xs => exact ⟨x, xs, rfl⟩
                    rw [hrLpsCons] at hrLps
                    sym => fsteps; ftactic =>
                      apply wp_call_of_spec; apply hHead; dsimp only [vals, Arg.val]
                      refine (show ∀ P, lkListHeadSpec (rLps, ()) m3 P (fun _ _ _ _ => False) →
                        lkListHeadSpec (rLps, ()) m3 P X from fun _ h => h) _ ?_
                      refine sfList_head_step hm3Inv hrLps fun uReflP huReflP => ?_
                      apply wp_call_of_spec; apply hExpR
                      dsimp only [vals, Arg.val, lkQuotMkExpEqReflReachSpec]
                      refine ⟨st3, bagAdd (bagAdd (bagSingle nmEq) (bagAdd ex3 ex2))
                          (bagAdd d.bag rest), .str .anonymous sEq, uReflNm,
                          d.mem st3 envRaw ⋆ F,
                          bagAdd_pos_left (bagAdd_pos_left (bagSingle_pos nmEq)),
                          hdenEq3, huReflP, hm3Inv, fun expR st4 ex4 m4 hs4 hexpR hm4 => ?_⟩
                      have hm4a : (lkDecodeModel.inv rt st4
                          (bagAdd (bagSingle expR) (bagAdd (bagSingle nmEq)
                            (bagAdd ex4 (bagAdd ex3 ex2)))) ⋆ d.mem st3 envRaw ⋆ F) m4 →
                          True := fun _ => trivial
                      have hm4b : (lkDecodeModel.inv rt st4
                          (bagAdd (bagAdd (bagSingle expR) (bagAdd (bagSingle nmEq)
                            (bagAdd ex4 (bagAdd ex3 ex2)))) (bagAdd d.bag rest)) ⋆
                          d.mem st3 envRaw ⋆ F) m4 := by
                        have hm4' : (lkDecodeModel.inv rt st4
                            (bagAdd (bagSingle expR) (bagAdd ex4
                              (bagAdd (bagAdd (bagSingle nmEq) (bagAdd ex3 ex2))
                                (bagAdd d.bag rest)))) ⋆
                            d.mem st3 envRaw ⋆ F) m4 := by framecalc using hm4
                        rwa [show bagAdd (bagAdd (bagSingle expR) (bagAdd (bagSingle nmEq)
                          (bagAdd ex4 (bagAdd ex3 ex2)))) (bagAdd d.bag rest) =
                          bagAdd (bagSingle expR) (bagAdd ex4
                            (bagAdd (bagAdd (bagSingle nmEq) (bagAdd ex3 ex2))
                              (bagAdd d.bag rest))) by funext q; simp only [bagAdd]; omega]
                      have hi4 : QEnvInv rt envRaw st st4 d
                          (bagAdd (bagSingle expR) (bagAdd (bagSingle nmEq)
                            (bagAdd ex4 (bagAdd ex3 ex2)))) rest F m4 :=
                        qenv_step_ro hi3.1 hi3.2.1 (hs4.mono fun _ h => bagAdd_pos_right h) hm4b
                      by_cases hexpR0 : expR = 0#64
                      · subst hexpR0; sym => fsteps; ftactic =>
                          exact hfin1 (exX := bagAdd (bagSingle 0#64)
                            (bagAdd ex4 (bagAdd ex3 ex2))) ⟨hi4.1, hi4.2.1, by
                              have hm := hi4.2.2
                              rwa [show bagAdd (bagAdd (bagSingle nmEq) (bagAdd (bagSingle 0#64)
                                (bagAdd ex4 (bagAdd ex3 ex2)))) (bagAdd d.bag rest) =
                                bagAdd (bagAdd (bagSingle 0#64) (bagAdd (bagSingle nmEq)
                                  (bagAdd ex4 (bagAdd ex3 ex2)))) (bagAdd d.bag rest) by
                                    funext q; simp only [bagAdd]; omega]⟩
                      rcases hexpR with rfl | ⟨eExpR, hdExpR, hshExpR⟩; · exact absurd rfl hexpR0
                      have hrCi4 : LiveCInfoIn st4.1 rInfo rCi :=
                        qenv_cinfo_mono (bagAdd_pos_right (bagAdd_pos_left hrBag)) hrCi hs4
                      have hm4_ := hi4.2.2
                      have hm4Inv : (lkDecodeModel.inv rt st4
                          (bagAdd (bagAdd (bagSingle expR) (bagAdd (bagSingle nmEq)
                            (bagAdd ex4 (bagAdd ex3 ex2)))) (bagAdd d.bag rest)) ⋆
                          (d.mem st4 envRaw ⋆ F)) m4 := by framecalc using hm4_
                      sym => fsteps; ftactic =>
                        apply wp_call_of_spec; apply hTy; dsimp only [vals, Arg.val]
                        refine (show ∀ P, lkCinfoCValFieldSpec 2 (rInfo, ()) m4 P
                          (fun _ _ _ _ => False) → lkCinfoCValFieldSpec 2 (rInfo, ()) m4 P X
                          from fun _ h => h) _ ?_
                        refine sfCinfo_type_step hm4Inv hrCi4 fun rTyP hrTy => ?_
                        apply wp_call_of_spec; apply hEqv
                        dsimp only [vals, Arg.val, lkExprEqvQuotSafeSpec]
                        refine ⟨st4, bagAdd (bagAdd (bagSingle expR) (bagAdd (bagSingle nmEq)
                            (bagAdd ex4 (bagAdd ex3 ex2)))) (bagAdd d.bag rest),
                            rCi.type, eExpR, d.mem st4 envRaw ⋆ F, hrTy, hdExpR.2,
                            Or.inr hshExpR, hm4Inv, fun eq2 m4' hm4' => ?_⟩
                        have hi4' : QEnvInv rt envRaw st st4 d
                            (bagAdd (bagSingle expR) (bagAdd (bagSingle nmEq)
                              (bagAdd ex4 (bagAdd ex3 ex2)))) rest F m4' :=
                          ⟨hi4.1, hi4.2.1, by framecalc using hm4'⟩
                        have hfin4 : ∀ {aOk : Arg Val .bool} {aErr : Arg Val i32},
                            wp Γ Q X (.call (as := [i64, i64]) (bs := [i32]) "lk_dec"
                              (Arg.var rt, Arg.var expR, ()) fun _ =>
                              .call (as := [i64, i64]) (bs := [i32]) "lk_dec"
                                (Arg.var rt, Arg.var nmEq, ()) fun _ =>
                                .ret (rs := [.bool, i32]) (aOk, aErr, ())) m4' := by
                          intro aOk aErr
                          exact qenv_dec_one hDec hi4' fun _ stY exY mY hiY =>
                            hfin1 (exX := bagAdd exY (bagAdd ex4 (bagAdd ex3 ex2)))
                              ⟨hiY.1, hiY.2.1, by
                                have hm := hiY.2.2
                                rwa [show bagAdd (bagAdd (bagSingle nmEq) (bagAdd exY
                                  (bagAdd ex4 (bagAdd ex3 ex2)))) (bagAdd d.bag rest) =
                                  bagAdd (bagAdd exY (bagAdd (bagSingle nmEq)
                                    (bagAdd ex4 (bagAdd ex3 ex2)))) (bagAdd d.bag rest) by
                                      funext q; simp only [bagAdd]; omega]⟩
                        by_cases h2e2 : eq2 = 2#32
                        · subst h2e2; sym => fsteps; ftactic => exact hfin4
                        by_cases h1e2 : eq2 ≠ 1#32
                        · sym => fsteps; ftactic => exact hfin4
                        have h1eq2 : eq2 = 1#32 := Classical.not_not.mp h1e2; subst h1eq2
                        sym => fsteps; ftactic => exact hfin4

/-! ## 4. Two-Layer CPS + `QEnvInv` Proofs for `lean__env_add_quot` & `lk_env_add_quot` -/

private def qBagList : List (BitVec 64) → Bag
  | [] => bagEmpty
  | o :: os => bagAdd (bagSingle o) (qBagList os)

private theorem qBagList_pos {o : BitVec 64} {ls : List (BitVec 64)} (h : o ∈ ls) :
    0 < qBagList ls o := by
  induction ls with
  | nil => cases h
  | cons a tl ih =>
    dsimp only [qBagList]
    rcases List.mem_cons.mp h with rfl | htl
    · exact bagAdd_pos_left (bagSingle_pos _)
    · exact bagAdd_pos_right (ih htl)

private theorem qenv_den_of_step {st st' : DecodeSt} {ls : List (BitVec 64)} {ex dBag rest : Bag}
    {p : BitVec 64} {v : LkDecVal}
    (hmem : p ∈ ls) (hd : lkDecodeModel.den st p v)
    (hs : LkReachStep st st' (bagAdd (bagAdd (qBagList ls) ex) (bagAdd dBag rest))) :
    lkDecodeModel.den st' p v :=
  hs.1.1 p v (bagAdd_pos_left (bagAdd_pos_left (qBagList_pos hmem))) hd

private theorem qenv_den_of_pres {st st' : DecodeSt} {ls : List (BitVec 64)} {ex rest : Bag}
    {KeepRaw : BitVec 64 → Prop} {p : BitVec 64} {v : LkDecVal}
    (hmem : p ∈ ls) (hd : lkDecodeModel.den st p v)
    (hpr : LkDecodePreservesReach st st' (bagAdd (bagAdd (qBagList ls) ex) rest) KeepRaw) :
    lkDecodeModel.den st' p v :=
  hpr.1.1 p v (bagAdd_pos_left (bagAdd_pos_left (qBagList_pos hmem))) hd

private theorem qenv_push_ro {rt envRaw p : BitVec 64} {ls : List (BitVec 64)}
    {st0 st st' : DecodeSt} {d : LkDecodeEnvData} {ex rest : Bag} {F : Mem 64 → Prop} {m' : Mem 64}
    (hpr0 : LkDecodePreservesReach st0 st rest (fun q => q = envRaw ∨ ∀ mF, F mF → q ∈ mF))
    (hEnv : sfSafeEnvInv st envRaw d)
    (hs : LkReachStep st st' (bagAdd (bagAdd (qBagList ls) ex) (bagAdd d.bag rest)))
    (hm' : (lkDecodeModel.inv rt st'
      (bagAdd (bagSingle p) (bagAdd (bagAdd (qBagList ls) ex) (bagAdd d.bag rest))) ⋆
      (d.mem st envRaw ⋆ F)) m') :
    QEnvInv rt envRaw st0 st' d (bagAdd (qBagList (p :: ls)) ex) rest F m' := by
  have hm1 : (lkDecodeModel.inv rt st'
      (bagAdd (bagAdd (qBagList (p :: ls)) ex) (bagAdd d.bag rest)) ⋆ d.mem st envRaw ⋆ F) m' := by
    have hm0 : (lkDecodeModel.inv rt st'
        (bagAdd (bagSingle p) (bagAdd (bagAdd (qBagList ls) ex) (bagAdd d.bag rest))) ⋆
        d.mem st envRaw ⋆ F) m' := by framecalc using hm'
    rwa [show bagAdd (bagAdd (qBagList (p :: ls)) ex) (bagAdd d.bag rest) =
      bagAdd (bagSingle p) (bagAdd (bagAdd (qBagList ls) ex) (bagAdd d.bag rest)) by
        funext q; simp only [qBagList, bagAdd]; omega]
  exact qenv_step_ro hpr0 hEnv (hs.mono fun _ h => bagAdd_pos_right h) hm1

private theorem qenv_oom_ro {rt envRaw : BitVec 64} {ls : List (BitVec 64)}
    {st0 st st' : DecodeSt} {d : LkDecodeEnvData} {ex ex' rest : Bag} {F : Mem 64 → Prop}
    {m' : Mem 64}
    (hpr0 : LkDecodePreservesReach st0 st rest (fun q => q = envRaw ∨ ∀ mF, F mF → q ∈ mF))
    (hEnv : sfSafeEnvInv st envRaw d)
    (hs : LkReachStep st st' (bagAdd (bagAdd (qBagList ls) ex) (bagAdd d.bag rest)))
    (hm' : (lkDecodeModel.inv rt st'
      (bagAdd ex' (bagAdd (bagAdd (qBagList ls) ex) (bagAdd d.bag rest))) ⋆
      (d.mem st envRaw ⋆ F)) m') :
    QEnvInv rt envRaw st0 st' d (bagAdd (qBagList ls) (bagAdd ex' ex)) rest F m' := by
  have hm1 : (lkDecodeModel.inv rt st'
      (bagAdd (bagAdd (qBagList ls) (bagAdd ex' ex)) (bagAdd d.bag rest)) ⋆
      d.mem st envRaw ⋆ F) m' := by
    have hm0 : (lkDecodeModel.inv rt st'
        (bagAdd ex' (bagAdd (bagAdd (qBagList ls) ex) (bagAdd d.bag rest))) ⋆
        d.mem st envRaw ⋆ F) m' := by framecalc using hm'
    rwa [show bagAdd (bagAdd (qBagList ls) (bagAdd ex' ex)) (bagAdd d.bag rest) =
      bagAdd ex' (bagAdd (bagAdd (qBagList ls) ex) (bagAdd d.bag rest)) by
        funext q; simp only [bagAdd]; omega]
  exact qenv_step_ro hpr0 hEnv (hs.mono fun _ h => bagAdd_pos_right h) hm1

private abbrev lkParamReachSpec : Spec [i64, i64] [i64] :=
  lkCtor1ReachSpec (fun a b => ∃ nm, a = .name nm ∧ b = .level (.param nm))

private abbrev lkConsReachSpec : Spec [i64, i64, i64] [i64] :=
  lkCtor2ReachSpec LkDecListConsStep

private def lkDecListReach (rt : BitVec 64) : List (BitVec 64) → Post [] → Mem 64 → Prop
  | [], Q, m => Q () m
  | o :: os, Q, m => lkCps lkDecReachSpec (rt, o, ()) (fun _ m' => lkDecListReach rt os Q m') m

private def lkQuotRbUnwindSafe (rt pool env n2 n1 n0 : BitVec 64)
    (os : List (BitVec 64)) (Q : Post []) (m : Mem 64) : Prop :=
  lkCps lkEnvEraseExtSpec (rt, pool, env, n2, ()) (fun _ =>
  lkCps lkEnvEraseExtSpec (rt, pool, env, n1, ()) (fun _ =>
  lkCps lkEnvEraseExtSpec (rt, pool, env, n0, ()) (fun _ m3 =>
    lkDecListReach rt os Q m3))) m

private def lkLeanEnvAddQuotCpsSpec : Spec [i64, i64, i64] [.bool, i32] :=
  fun (rt, pool, env, ()) m Q _ =>
    let errQ (e : BitVec 32) (m' : Mem 64) : Prop := Q (false, e, ()) m'
    let decErr (os : List (BitVec 64)) (e : BitVec 32) (m' : Mem 64) : Prop :=
      lkDecListReach rt os (fun () m'' => Q (false, e, ()) m'') m'
    let rbErr (n2 n1 n0 : BitVec 64) (os : List (BitVec 64)) (e : BitVec 32) (m' : Mem 64) :
        Prop :=
      lkQuotRbUnwindSafe rt pool env n2 n1 n0 os (fun () m'' => Q (false, e, ()) m'') m'
    if rt = 0#64 ∨ env = 0#64 then Q (false, 13#32, ()) m
    else lkCps lkSfEnvIsQuotInitSpec (env, ()) (fun (qi, ()) m1 =>
    if qi ≠ 0#32 then Q (true, 0#32, ()) m1
    else lkExpVoidCps lkLeanCheckEqTypeSafeSpec (rt, pool, env, ()) errQ
    (lkExpValCps lkQuotMkNameExpSafeSpec (rt, 1#64, 0x00040004746F7551#64, ()) errQ fun nmQ =>
    lkExpValCps lkQuotMkNameExpSafeSpec (rt, nmQ, 0x0002000200006B6D#64, ())
      (decErr [nmQ]) fun nmMk =>
    lkExpValCps lkQuotMkNameExpSafeSpec (rt, nmQ, 0x000400047466696C#64, ())
      (decErr [nmMk, nmQ]) fun nmL =>
    lkExpValCps lkQuotMkNameExpSafeSpec (rt, nmQ, 0x0003000300646E69#64, ())
      (decErr [nmL, nmMk, nmQ]) fun nmI =>
    let nms4 := [nmI, nmL, nmMk, nmQ]
    lkExpVoidCps lkQuotCheckFreshSafeSpec (rt, pool, env, nmQ, ()) (decErr nms4)
    (lkExpVoidCps lkQuotCheckFreshSafeSpec (rt, pool, env, nmMk, ()) (decErr nms4)
    (lkExpVoidCps lkQuotCheckFreshSafeSpec (rt, pool, env, nmL, ()) (decErr nms4)
    (lkExpVoidCps lkQuotCheckFreshSafeSpec (rt, pool, env, nmI, ()) (decErr nms4)
    (lkExpValCps lkQuotMkNameExpSafeSpec (rt, 1#64, 0x0002000200007145#64, ())
      (decErr nms4) fun nmEq =>
    lkExpValCps lkQuotMkNameExpSafeSpec (rt, 1#64, 0x0001000100000075#64, ())
      (decErr (nmEq :: nms4)) fun nmU =>
    lkExpValCps lkQuotMkNameExpSafeSpec (rt, 1#64, 0x0001000100000076#64, ())
      (decErr (nmU :: nmEq :: nms4)) fun nmV =>
    let nms7 := nmV :: nmU :: nmEq :: nms4
    lkCps lkIncSpec (nmU, ()) (fun () =>
    lkCps lkParamReachSpec (rt, nmU, ()) (fun (lvlU, ()) m14 =>
    if lvlU = 0#64 then decErr nms7 15#32 m14
    else lkCps lkIncSpec (nmV, ()) (fun () =>
    lkCps lkParamReachSpec (rt, nmV, ()) (fun (lvlV, ()) m15 =>
    if lvlV = 0#64 then decErr (lvlU :: nms7) 15#32 m15
    else lkCps lkIncSpec (nmU, ()) (fun () =>
    lkCps lkConsReachSpec (rt, nmU, 1#64, ()) (fun (lpsU, ()) m16 =>
    if lpsU = 0#64 then decErr (lvlV :: lvlU :: nms7) 15#32 m16
    else lkCps lkQuotMkLpsUVReachSpec (rt, nmU, nmV, ()) (fun (lpsUV, ()) m17 =>
    let pre11 := lpsUV :: lpsU :: lvlV :: lvlU :: nms7
    if lpsUV = 0#64 then decErr (lpsU :: lvlV :: lvlU :: nms7) 15#32 m17
    else lkCps lkQuotMkTypeReachSpec (rt, lvlU, ()) (fun (tQ, ()) =>
    lkExpValCps lkQuotMkCinfoExpSafeSpec (rt, nmQ, lpsU, tQ, 0#32, ()) (decErr pre11) fun ciQ =>
    lkCps lkQuotMkMkTypeReachSpec (rt, nmQ, lvlU, ()) (fun (tMk, ()) =>
    lkExpValCps lkQuotMkCinfoExpSafeSpec (rt, nmMk, lpsU, tMk, 1#32, ())
      (decErr (ciQ :: pre11)) fun ciMk =>
    lkCps lkQuotMkLiftTypeReachSpec (rt, nmEq, nmQ, lvlU, lvlV, ()) (fun (tL, ()) =>
    lkExpValCps lkQuotMkCinfoExpSafeSpec (rt, nmL, lpsUV, tL, 2#32, ())
      (decErr (ciMk :: ciQ :: pre11)) fun ciL =>
    lkCps lkQuotMkIndTypeReachSpec (rt, nmQ, nmMk, lvlU, ()) (fun (tI, ()) =>
    lkExpValCps lkQuotMkCinfoExpSafeSpec (rt, nmI, lpsU, tI, 3#32, ())
      (decErr (ciL :: ciMk :: ciQ :: pre11)) fun ciI =>
    let all15 := ciI :: ciL :: ciMk :: ciQ :: pre11
    lkExpVoidCps lkQuotAddConstSafeSpec (rt, pool, env, ciQ, ()) (rbErr 0#64 0#64 0#64 all15)
    (lkExpVoidCps lkQuotAddConstSafeSpec (rt, pool, env, ciMk, ()) (rbErr 0#64 0#64 nmQ all15)
    (lkExpVoidCps lkQuotAddConstSafeSpec (rt, pool, env, ciL, ()) (rbErr 0#64 nmMk nmQ all15)
    (lkExpVoidCps lkQuotAddConstSafeSpec (rt, pool, env, ciI, ()) (rbErr nmL nmMk nmQ all15)
    (lkCps lkEnvMarkQuotInitSpec (env, ()) (fun () =>
      lkCps lkEnvIsEntryCleanSpec (pool, env, nmEq, ()) (fun (ec, ()) mC =>
        let kEnd := lkQuotRbUnwindSafe rt pool env 0#64 0#64 0#64 all15
          (fun () m' => Q (true, 0#32, ()) m')
        if ec ≠ 0#32 then
          lkCps lkEnvMarkQuotClean4Spec (pool, env, nmQ, nmMk, nmL, nmI, ()) (fun () => kEnd) mC
        else kEnd mC)))))))))) m17) m16)) m15)) m14))))))) m1) m

private theorem lkSfEnvIsQuotInitSpec_mono_q : SpecMono lkSfEnvIsQuotInitSpec := by
  rintro ⟨env, ⟨⟩⟩ m Q1 Q2 _ _ h hi; dsimp only [lkSfEnvIsQuotInitSpec] at h ⊢
  by_cases h0 : env = 0#64
  · rw [ite_eq_left h0] at h ⊢; exact hi _ _ h
  · rw [ite_eq_right h0] at h ⊢
    rcases h with ⟨qi, R, hm, hq⟩; exact ⟨qi, R, hm, hi _ _ hq⟩

private theorem lkLeanEnvAddQuotSafeSpec_mono_q : SpecMono lkLeanEnvAddQuotSafeSpec := by
  rintro ⟨rt, pool, envRaw, ⟨⟩⟩ m Q1 Q2 _ _ ⟨d, st, rest, F, hE, hm, hq⟩ hi
  exact ⟨d, st, rest, F, hE, hm, fun ok rc st' ex' d' m' hp hE' hm' =>
    hi _ _ (hq ok rc st' ex' d' m' hp hE' hm')⟩

private theorem lkQuotCheckFreshSafeSpec_mono_q : SpecMono lkQuotCheckFreshSafeSpec := by
  rintro ⟨rt, pool, envRaw, nm, ⟨⟩⟩ m Q1 Q2 _ _ ⟨v, st, r, d, R, hE, hN, hm, hq⟩ hi
  exact ⟨v, st, r, d, R, hE, hN, hm, fun ok err => hi _ _ (hq ok err)⟩

private theorem lkQuotAddConstSafeSpec_mono_q : SpecMono lkQuotAddConstSafeSpec := by
  rintro ⟨rt, pool, envRaw, ci, ⟨⟩⟩ m Q1 Q2 _ _ ⟨v, st, r, d, F, hrt, hE, hC, hm, hq⟩ hi
  exact ⟨v, st, r, d, F, hrt, hE, hC, hm, fun ok err st' d' m' hp hE' hm' =>
    hi _ _ (hq ok err st' d' m' hp hE' hm')⟩

private theorem lkQuotMkNameExpSafeSpec_mono_q : SpecMono lkQuotMkNameExpSafeSpec := by
  rintro ⟨rt, pre, spec, ⟨⟩⟩ m Q1 Q2 _ _ ⟨st, rest, v, R, hS, hP, hm, h1, h2⟩ hi
  exact ⟨st, rest, v, R, hS, hP, hm, fun err st' ex' m' hs hm' => hi _ _ (h1 err st' ex' m' hs hm'),
    fun res st' s m' hne hs hle hd hm' => hi _ _ (h2 res st' s m' hne hs hle hd hm')⟩

private theorem lkQuotMkCinfoExpSafeSpec_mono_q : SpecMono lkQuotMkCinfoExpSafeSpec := by
  rintro ⟨rt, nm, lps, ty, kind, ⟨⟩⟩ m Q1 Q2 _ _
    ⟨st, r, vn, vl, R, p1, p2, d1, d2, ht, hm, h1, h2⟩ hi
  exact ⟨st, r, vn, vl, R, p1, p2, d1, d2, ht, hm,
    fun err st' ex' m' hs hm' => hi _ _ (h1 err st' ex' m' hs hm'),
    fun res st' qv m' hne hs hd hm' => hi _ _ (h2 res st' qv m' hne hs hd hm')⟩

private theorem lkParamReachSpec_mono_q : SpecMono lkParamReachSpec := by
  rintro ⟨rt, a, ⟨⟩⟩ m Q1 Q2 _ _ ⟨st, rest, va, vb, R, hp, hd, hm, h1, h2⟩ hi
  exact ⟨st, rest, va, vb, R, hp, hd, hm,
    fun st' ex m' hpr hle hm' => hi _ _ (h1 st' ex m' hpr hle hm'),
    fun res st' m' hne hpr hle hd' hm' => hi _ _ (h2 res st' m' hne hpr hle hd' hm')⟩

private theorem lkConsReachSpec_mono_q : SpecMono lkConsReachSpec := by
  rintro ⟨rt, a, b, ⟨⟩⟩ m Q1 Q2 _ _ ⟨st, rest, va, vb, vc, R, hp, da, db, hm, h1, h2⟩ hi
  exact ⟨st, rest, va, vb, vc, R, hp, da, db, hm,
    fun st' ex m' hpr hle hm' => hi _ _ (h1 st' ex m' hpr hle hm'),
    fun res st' m' hne hpr hle hd' hm' => hi _ _ (h2 res st' m' hne hpr hle hd' hm')⟩

private theorem lkQuotMkLpsUVReachSpec_mono_q : SpecMono lkQuotMkLpsUVReachSpec := by
  rintro ⟨rt, u, v, ⟨⟩⟩ m Q1 Q2 _ _ ⟨st, rest, vu, vv, R, hu, hv, hm, h1, h2⟩ hi
  exact ⟨st, rest, vu, vv, R, hu, hv, hm, fun st' ex m' hs hm' => hi _ _ (h1 st' ex m' hs hm'),
    fun res st' m' hne hs hle hd hm' => hi _ _ (h2 res st' m' hne hs hle hd hm')⟩

private theorem lkQuotMkTypeReachSpec_mono_q : SpecMono lkQuotMkTypeReachSpec := by
  rintro ⟨rt, u, ⟨⟩⟩ m Q1 Q2 _ _ ⟨st, rest, vu, R, hp, hd, hm, hq⟩ hi
  exact ⟨st, rest, vu, R, hp, hd, hm,
    fun res st' ex m' hs ho hm' => hi _ _ (hq res st' ex m' hs ho hm')⟩

private theorem lkQuotMkMkTypeReachSpec_mono_q : SpecMono lkQuotMkMkTypeReachSpec := by
  rintro ⟨rt, n, u, ⟨⟩⟩ m Q1 Q2 _ _ ⟨st, rest, vn, vu, R, p1, p2, d1, d2, hm, hq⟩ hi
  exact ⟨st, rest, vn, vu, R, p1, p2, d1, d2, hm,
    fun res st' ex m' hs ho hm' => hi _ _ (hq res st' ex m' hs ho hm')⟩

private theorem lkQuotMkLiftTypeReachSpec_mono_q : SpecMono lkQuotMkLiftTypeReachSpec := by
  rintro ⟨rt, ne, nq, u, v, ⟨⟩⟩ m Q1 Q2 _ _
    ⟨st, rest, ve, vq, vu, vv, R, p1, p2, p3, p4, d1, d2, d3, d4, hm, hq⟩ hi
  exact ⟨st, rest, ve, vq, vu, vv, R, p1, p2, p3, p4, d1, d2, d3, d4, hm,
    fun res st' ex m' hs ho hm' => hi _ _ (hq res st' ex m' hs ho hm')⟩

private theorem lkQuotMkIndTypeReachSpec_mono_q : SpecMono lkQuotMkIndTypeReachSpec := by
  rintro ⟨rt, nq, nm, u, ⟨⟩⟩ m Q1 Q2 _ _
    ⟨st, rest, vq, vm, vu, R, p1, p2, p3, d1, d2, d3, hm, hq⟩ hi
  exact ⟨st, rest, vq, vm, vu, R, p1, p2, p3, d1, d2, d3, hm,
    fun res st' ex m' hs ho hm' => hi _ _ (hq res st' ex m' hs ho hm')⟩

local macro "qs_step" hFn:ident hM:term:max h:ident : tactic =>
  `(tactic| (refine wp_call_m $hFn $hM $h ?_; clear $h; rintro _ _ $h))
local macro "qs_bind" hFn:ident hM:term:max h:ident v:ident : tactic =>
  `(tactic| (refine wp_call_m $hFn $hM $h ?_; clear $h; rintro ⟨$v, ⟨⟩⟩ _ $h))
local macro "qs_unwind" hDec:ident h:ident : tactic =>
  `(tactic| (try dsimp only [lkDecListReach] at $h:ident
             repeat (qs_step $hDec lkDecReachSpec_mono $h)
             sym => fsteps))
local macro "qs_rb_unwind" hErase:ident hDec:ident h:ident : tactic =>
  `(tactic| (try dsimp only [lkQuotRbUnwindSafe] at $h:ident
             qs_step $hErase lkEnvEraseExtSpec_mono $h
             qs_step $hErase lkEnvEraseExtSpec_mono $h
             qs_step $hErase lkEnvEraseExtSpec_mono $h
             qs_unwind $hDec $h))
local macro "qs_try_val" hFn:ident hM:term:max hDec:ident h:ident v:ident : tactic =>
  `(tactic| (refine wp_call_m $hFn $hM $h ?_; clear $h; rintro ⟨ok_, $v, _, ⟨⟩⟩ _ $h;
             cases ok_
             · simp only [↓reduceIte] at $h:ident; sym => fsteps; ftactic => qs_unwind $hDec $h
             simp only [Bool.true_eq_false, ↓reduceIte] at $h:ident))
local macro "qs_try_void" hFn:ident hM:term:max hDec:ident h:ident : tactic =>
  `(tactic| (refine wp_call_m $hFn $hM $h ?_; clear $h; rintro ⟨ok_, _, ⟨⟩⟩ _ $h;
             cases ok_
             · simp only [↓reduceIte] at $h:ident; sym => fsteps; ftactic => qs_unwind $hDec $h
             simp only [Bool.true_eq_false, ↓reduceIte] at $h:ident))
local macro "qs_try_rb" hFn:ident hM:term:max hEr:ident hDec:ident h:ident : tactic =>
  `(tactic| (refine wp_call_m $hFn $hM $h ?_; clear $h; rintro ⟨ok_, _, ⟨⟩⟩ _ $h;
             cases ok_
             · simp only [↓reduceIte] at $h:ident
               sym => fsteps; ftactic => qs_rb_unwind $hEr $hDec $h
             simp only [Bool.true_eq_false, ↓reduceIte] at $h:ident))
local macro "qs_chk_eq" v:ident c:term:max hDec:ident h:ident : tactic =>
  `(tactic| (by_cases hc_ : $v = $c
             · rw [ite_eq_left hc_] at $h:ident; subst hc_
               sym => fsteps; ftactic => qs_unwind $hDec $h
             rw [ite_eq_right hc_] at $h:ident))

private theorem lean__env_add_quot_cps_wp (Γ : Env)
    (hInc : Γ.Has "lk_inc" lkIncSpec) (hDec : Γ.Has "lk_dec" lkDecReachSpec)
    (hCons : Γ.Has "lk_list_cons" lkConsReachSpec)
    (hParam : Γ.Has "lk_level_mk_param" lkParamReachSpec)
    (hIsQ : Γ.Has "lk_env_is_quot_init" lkSfEnvIsQuotInitSpec)
    (hMarkQ : Γ.Has "lk_env_mark_quot_init" lkEnvMarkQuotInitSpec)
    (hIsClean : Γ.Has "lk_env_is_entry_clean" lkEnvIsEntryCleanSpec)
    (hMkQ4 : Γ.Has "lk_env_mark_quot_clean4" lkEnvMarkQuotClean4Spec)
    (hErase : Γ.Has "lk_env_erase" lkEnvEraseExtSpec)
    (hLpsUV : Γ.Has "lk_quot_mk_lps_uv" lkQuotMkLpsUVReachSpec)
    (hMkTy : Γ.Has "lk_quot_mk_type" lkQuotMkTypeReachSpec)
    (hMkMk : Γ.Has "lk_quot_mk_mk_type" lkQuotMkMkTypeReachSpec)
    (hMkLift : Γ.Has "lk_quot_mk_lift_type" lkQuotMkLiftTypeReachSpec)
    (hMkInd : Γ.Has "lk_quot_mk_ind_type" lkQuotMkIndTypeReachSpec)
    (hFresh : Γ.Has "lean__quot_check_fresh" lkQuotCheckFreshSafeSpec)
    (hAddE : Γ.Has "lean__quot_add_const" lkQuotAddConstSafeSpec)
    (hMkNmE : Γ.Has "lean__quot_mk_name_exp" lkQuotMkNameExpSafeSpec)
    (hMkCiE : Γ.Has "lean__quot_mk_cinfo_exp" lkQuotMkCinfoExpSafeSpec)
    (hChk : Γ.Has "lean__check_eq_type" lkLeanCheckEqTypeSafeSpec) :
    ∀ xs m Q X, lkLeanEnvAddQuotCpsSpec xs m Q X →
      Func.wp Γ lean__env_add_quot.body xs m Q X := by
  dsimp [lean__env_add_quot]; rintro ⟨rt, pool, env, ⟨⟩⟩ m Q X h
  unfold Func.wp lean__env_add_quot_body; dsimp only [lkLeanEnvAddQuotCpsSpec] at h
  by_cases hb : rt = 0#64 ∨ env = 0#64
  · rw [ite_eq_left hb] at h; rcases hb with rfl | rfl
    · sym => fsteps
    · by_cases hr0 : rt = 0#64; · subst hr0; sym => fsteps
      sym => fsteps
  rw [ite_eq_right hb] at h
  have hr0 : rt ≠ 0#64 := fun hx => hb (Or.inl hx)
  have he0 : env ≠ 0#64 := fun hx => hb (Or.inr hx)
  sym => fsteps; ftactic =>
  qs_bind hIsQ lkSfEnvIsQuotInitSpec_mono_q h qi
  by_cases hqi : qi ≠ 0#32; · rw [ite_eq_left hqi] at h; sym => fsteps
  rw [ite_eq_right hqi] at h; have hqi0 : qi = 0#32 := Classical.not_not.mp hqi
  subst hqi0; sym => fsteps; ftactic =>
  refine wp_call_m hChk lkLeanEnvAddQuotSafeSpec_mono_q h ?_; clear h
  rintro ⟨ok, chk, ⟨⟩⟩ _ h
  cases ok; · simp only [↓reduceIte] at h; sym => fsteps
  simp only [Bool.true_eq_false, ↓reduceIte] at h; clear hIsQ hChk; sym => fsteps; ftactic =>
  refine wp_call_m hMkNmE lkQuotMkNameExpSafeSpec_mono_q h ?_; clear h
  rintro ⟨ok1, nmQ, e1, ⟨⟩⟩ _ h
  cases ok1; · simp only [↓reduceIte] at h; sym => fsteps
  simp only [Bool.true_eq_false, ↓reduceIte] at h; sym => fsteps; ftactic =>
  qs_try_val hMkNmE lkQuotMkNameExpSafeSpec_mono_q hDec h nmMk; sym => fsteps; ftactic =>
  qs_try_val hMkNmE lkQuotMkNameExpSafeSpec_mono_q hDec h nmL; sym => fsteps; ftactic =>
  qs_try_val hMkNmE lkQuotMkNameExpSafeSpec_mono_q hDec h nmI; sym => fsteps; ftactic =>
  qs_try_void hFresh lkQuotCheckFreshSafeSpec_mono_q hDec h; sym => fsteps; ftactic =>
  qs_try_void hFresh lkQuotCheckFreshSafeSpec_mono_q hDec h; sym => fsteps; ftactic =>
  qs_try_void hFresh lkQuotCheckFreshSafeSpec_mono_q hDec h; sym => fsteps; ftactic =>
  qs_try_void hFresh lkQuotCheckFreshSafeSpec_mono_q hDec h; clear hFresh; sym => fsteps; ftactic =>
  qs_try_val hMkNmE lkQuotMkNameExpSafeSpec_mono_q hDec h nmEq; sym => fsteps; ftactic =>
  qs_try_val hMkNmE lkQuotMkNameExpSafeSpec_mono_q hDec h nmU; sym => fsteps; ftactic =>
  qs_try_val hMkNmE lkQuotMkNameExpSafeSpec_mono_q hDec h nmV; clear hMkNmE
  sym => fsteps; ftactic =>
  qs_step hInc lkIncSpec_mono h; qs_bind hParam lkParamReachSpec_mono_q h lvlU
  qs_chk_eq lvlU 0#64 hDec h; sym => fsteps; ftactic =>
  qs_step hInc lkIncSpec_mono h; qs_bind hParam lkParamReachSpec_mono_q h lvlV
  qs_chk_eq lvlV 0#64 hDec h; sym => fsteps; ftactic =>
  qs_step hInc lkIncSpec_mono h; qs_bind hCons lkConsReachSpec_mono_q h lpsU
  qs_chk_eq lpsU 0#64 hDec h; sym => fsteps; ftactic =>
  qs_bind hLpsUV lkQuotMkLpsUVReachSpec_mono_q h lpsUV
  qs_chk_eq lpsUV 0#64 hDec h; clear hInc hParam hCons hLpsUV; sym => fsteps; ftactic =>
  qs_step hMkTy lkQuotMkTypeReachSpec_mono_q h
  qs_try_val hMkCiE lkQuotMkCinfoExpSafeSpec_mono_q hDec h ciQ; sym => fsteps; ftactic =>
  qs_step hMkMk lkQuotMkMkTypeReachSpec_mono_q h
  qs_try_val hMkCiE lkQuotMkCinfoExpSafeSpec_mono_q hDec h ciMk; sym => fsteps; ftactic =>
  qs_step hMkLift lkQuotMkLiftTypeReachSpec_mono_q h
  qs_try_val hMkCiE lkQuotMkCinfoExpSafeSpec_mono_q hDec h ciL; sym => fsteps; ftactic =>
  qs_step hMkInd lkQuotMkIndTypeReachSpec_mono_q h
  qs_try_val hMkCiE lkQuotMkCinfoExpSafeSpec_mono_q hDec h ciI
  clear hMkTy hMkMk hMkLift hMkInd hMkCiE; sym => fsteps; ftactic =>
  qs_try_rb hAddE lkQuotAddConstSafeSpec_mono_q hErase hDec h; sym => fsteps; ftactic =>
  qs_try_rb hAddE lkQuotAddConstSafeSpec_mono_q hErase hDec h; sym => fsteps; ftactic =>
  qs_try_rb hAddE lkQuotAddConstSafeSpec_mono_q hErase hDec h; sym => fsteps; ftactic =>
  qs_try_rb hAddE lkQuotAddConstSafeSpec_mono_q hErase hDec h; sym => fsteps; ftactic =>
  qs_step hMarkQ lkEnvMarkQuotInitSpec_mono h
  sym => fsteps_nogrp; ftactic =>
    rintro ⟨_Jc, ⟨⟩⟩ ⟨hJc, _⟩; dsimp only [Blocks.get] at hJc
    qs_bind hIsClean lkEnvIsEntryCleanSpec_mono h ec
    by_cases hec : ec ≠ 0#32
    · rw [ite_eq_left hec] at h; sym => fsteps; ftactic =>
        qs_step hMkQ4 lkEnvMarkQuotClean4Spec_mono h
        apply hJc; qs_rb_unwind hErase hDec h
    · rw [ite_eq_right hec] at h; have hec0 : ec = 0#32 := Classical.not_not.mp hec; subst hec0
      sym => fsteps; ftactic => qs_rb_unwind hErase hDec h

private theorem qenv_decList_cps {rt envRaw : BitVec 64} {st0 : DecodeSt} {d : LkDecodeEnvData}
    {rest : Bag} {F : Mem 64 → Prop} {Q : Post []}
    (hq : ∀ st' ex' m', QEnvInv rt envRaw st0 st' d ex' rest F m' → Q () m') :
    ∀ (ls : List (BitVec 64)) (st : DecodeSt) (ex : Bag) (m : Mem 64),
      QEnvInv rt envRaw st0 st d (bagAdd (qBagList ls) ex) rest F m →
      lkDecListReach rt ls Q m := by
  intro ls
  induction ls with
  | nil =>
    intro st ex m hi
    exact hq st ex m ⟨hi.1, hi.2.1, by simpa only [qBagList, bagAdd_empty_left] using hi.2.2⟩
  | cons o os ih =>
    intro st ex m hi
    dsimp only [lkDecListReach, lkCps, lkDecReachSpec]
    have hm0 : (lkDecodeModel.inv rt st (bagAdd (bagSingle o)
        (bagAdd (bagAdd (qBagList os) ex) (bagAdd d.bag rest))) ⋆ (d.mem st envRaw ⋆ F)) m := by
      have hm := hi.2.2
      rw [show bagAdd (bagAdd (qBagList (o :: os)) ex) (bagAdd d.bag rest) =
        bagAdd (bagSingle o) (bagAdd (bagAdd (qBagList os) ex) (bagAdd d.bag rest)) by
          funext q; simp only [qBagList, bagAdd]; omega] at hm
      framecalc using hm
    refine ⟨st, bagAdd (bagAdd (qBagList os) ex) (bagAdd d.bag rest), d.mem st envRaw ⋆ F, hm0,
      fun _ st' ex' m' hpr hle hm' => ?_⟩
    have hm1 : (lkDecodeModel.inv rt st' (bagAdd (bagAdd (qBagList os) (bagAdd ex' ex))
        (bagAdd d.bag rest)) ⋆ d.mem st envRaw ⋆ F) m' := by
      have ht : (lkDecodeModel.inv rt st' (bagAdd ex' (bagAdd (bagAdd (qBagList os) ex)
          (bagAdd d.bag rest))) ⋆ d.mem st envRaw ⋆ F) m' := by framecalc using hm'
      rwa [show bagAdd (bagAdd (qBagList os) (bagAdd ex' ex)) (bagAdd d.bag rest) =
        bagAdd ex' (bagAdd (bagAdd (qBagList os) ex) (bagAdd d.bag rest)) by
          funext q; simp only [bagAdd]; omega]
    have hs : LkReachStep st st' (bagAdd d.bag rest) :=
      LkReachStep.mono ⟨hpr, hle⟩ fun _ h => bagAdd_pos_right h
    exact ih st' (bagAdd ex' ex) m' (qenv_step_ro hi.1 hi.2.1 hs hm1)

private theorem qenv_erase_cps {rt pool envRaw nmPtr : BitVec 64} {ls : List (BitVec 64)}
    {st0 st : DecodeSt} {d : LkDecodeEnvData} {ex rest : Bag} {F : Mem 64 → Prop} {m : Mem 64}
    {P : Mem 64 → Prop}
    (hOpt : nmPtr = 0#64 ∨ ∃ nm : LkName, LiveNameIn st.1 nmPtr nm)
    (hi : QEnvInv rt envRaw st0 st d (bagAdd (qBagList ls) ex) rest F m)
    (hk : ∀ st' ex' d' m',
      LkDecodePreservesReach st st' (bagAdd (bagAdd (qBagList ls) ex) rest)
        (fun q => q = envRaw ∨ ∀ mF, F mF → q ∈ mF) →
      QEnvInv rt envRaw st0 st' d' (bagAdd (qBagList ls) (bagAdd ex' ex)) rest F m' → P m') :
    lkCps lkEnvEraseExtSpec (rt, pool, envRaw, nmPtr, ()) (fun _ m' => P m') m := by
  dsimp only [lkCps]
  rcases hOpt with rfl | ⟨nm, hNm⟩
  · dsimp only [lkEnvEraseExtSpec]; rw [ite_eq_left (Or.inr rfl)]
    exact hk st bagEmpty d m (LkDecodePreservesReach.refl _ _ _)
      ⟨hi.1, hi.2.1, by simpa only [bagAdd_empty_left] using hi.2.2⟩
  · have hm' : (lkDecodeModel.inv rt st (bagAdd d.bag (bagAdd (bagAdd (qBagList ls) ex) rest)) ⋆
        d.mem st envRaw ⋆ F) m := by
      have hm := hi.2.2
      rwa [show bagAdd (bagAdd (qBagList ls) ex) (bagAdd d.bag rest) =
        bagAdd d.bag (bagAdd (bagAdd (qBagList ls) ex) rest) by
          funext q; simp only [bagAdd]; omega] at hm
    exact sfSafeEnv_erase_step (pool := pool) (Q := fun _ m' => P m') hi.2.1 hNm hm'
      fun _ st' ex' d' m' hpr hEnv' hm'' => hk st' ex' d' m' hpr
        ⟨hi.1.trans (hpr.mono (fun _ h => bagAdd_pos_right h) fun _ h => h), hEnv', by
          have hm := hm''
          rwa [show bagAdd ex' (bagAdd d'.bag (bagAdd (bagAdd (qBagList ls) ex) rest)) =
            bagAdd (bagAdd (qBagList ls) (bagAdd ex' ex)) (bagAdd d'.bag rest) by
              funext q; simp only [bagAdd]; omega] at hm⟩

private theorem qenv_rb_cps {rt pool envRaw n2 n1 n0 : BitVec 64} {ls : List (BitVec 64)}
    {st0 st : DecodeSt} {d : LkDecodeEnvData} {ex rest : Bag} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post []}
    (h2 : n2 = 0#64 ∨ ∃ nm : LkName, n2 ∈ ls ∧ lkDecodeModel.den st n2 (.name nm))
    (h1 : n1 = 0#64 ∨ ∃ nm : LkName, n1 ∈ ls ∧ lkDecodeModel.den st n1 (.name nm))
    (h0 : n0 = 0#64 ∨ ∃ nm : LkName, n0 ∈ ls ∧ lkDecodeModel.den st n0 (.name nm))
    (hi : QEnvInv rt envRaw st0 st d (bagAdd (qBagList ls) ex) rest F m)
    (hq : ∀ st' ex' d' m', QEnvInv rt envRaw st0 st' d' ex' rest F m' → Q () m') :
    lkQuotRbUnwindSafe rt pool envRaw n2 n1 n0 ls Q m := by
  dsimp only [lkQuotRbUnwindSafe]
  refine qenv_erase_cps (h2.elim Or.inl fun ⟨nm, _, hd⟩ => Or.inr ⟨nm, hd.2⟩) hi
    fun stA exA dA mA hprA hiA => ?_
  have h1A : n1 = 0#64 ∨ ∃ nm : LkName, n1 ∈ ls ∧ lkDecodeModel.den stA n1 (.name nm) :=
    h1.elim Or.inl fun ⟨nm, hm1, hd⟩ => Or.inr ⟨nm, hm1, qenv_den_of_pres hm1 hd hprA⟩
  have h0A : n0 = 0#64 ∨ ∃ nm : LkName, n0 ∈ ls ∧ lkDecodeModel.den stA n0 (.name nm) :=
    h0.elim Or.inl fun ⟨nm, hm0, hd⟩ => Or.inr ⟨nm, hm0, qenv_den_of_pres hm0 hd hprA⟩
  refine qenv_erase_cps (h1A.elim Or.inl fun ⟨nm, _, hd⟩ => Or.inr ⟨nm, hd.2⟩) hiA
    fun stB exB dB mB hprB hiB => ?_
  have h0B : n0 = 0#64 ∨ ∃ nm : LkName, n0 ∈ ls ∧ lkDecodeModel.den stB n0 (.name nm) :=
    h0A.elim Or.inl fun ⟨nm, hm0, hd⟩ => Or.inr ⟨nm, hm0, qenv_den_of_pres hm0 hd hprB⟩
  refine qenv_erase_cps (h0B.elim Or.inl fun ⟨nm, _, hd⟩ => Or.inr ⟨nm, hd.2⟩) hiB
    fun stC exC dC mC _ hiC => ?_
  exact qenv_decList_cps (fun st' ex' m' hi' => hq st' ex' dC m' hi') ls stC _ mC hiC

private theorem qenv_mkName_cps {rt envRaw pre spec : BitVec 64} {vPre : LkName}
    {ls : List (BitVec 64)} {st0 st : DecodeSt} {d : LkDecodeEnvData} {ex rest : Bag}
    {F : Mem 64 → Prop} {m : Mem 64} {onErr : BitVec 32 → Mem 64 → Prop}
    {onOk : BitVec 64 → Mem 64 → Prop}
    (hSp : LkQuotNameSpecOk spec) (hPre : LiveNameIn st.1 pre vPre)
    (hi : QEnvInv rt envRaw st0 st d (bagAdd (qBagList ls) ex) rest F m)
    (herr : ∀ err st' ex' m',
      QEnvInv rt envRaw st0 st' d (bagAdd (qBagList ls) (bagAdd ex' ex)) rest F m' → onErr err m')
    (hok : ∀ nm st' s m',
      (st.1 ⊆_heap st'.1) → lkDecodeModel.den st' nm (.name (.str vPre s)) →
      QEnvInv rt envRaw st0 st' d (bagAdd (qBagList (nm :: ls)) ex) rest F m' → onOk nm m') :
    lkExpValCps lkQuotMkNameExpSafeSpec (rt, pre, spec, ()) onErr onOk m := by
  dsimp only [lkExpValCps, lkCps, lkQuotMkNameExpSafeSpec]
  have hm_ := hi.2.2
  exact ⟨st, bagAdd (bagAdd (qBagList ls) ex) (bagAdd d.bag rest), vPre, d.mem st envRaw ⋆ F,
    hSp, hPre, by framecalc using hm_,
    fun err st' ex' m' hs hm' => by
      simp only [↓reduceIte]; exact herr err st' ex' m' (qenv_oom_ro hi.1 hi.2.1 hs hm'),
    fun nm st' s m' _ hs hle hden hm' => by
      simp only [Bool.true_eq_false, ↓reduceIte]
      exact hok nm st' s m' hle hden (qenv_push_ro hi.1 hi.2.1 hs hm')⟩

private theorem qenv_fresh_cps {rt pool envRaw nmPtr : BitVec 64} {nm : LkName}
    {ls : List (BitVec 64)} {st0 st : DecodeSt} {d : LkDecodeEnvData} {ex rest : Bag}
    {F : Mem 64 → Prop} {m : Mem 64} {onErr : BitVec 32 → Mem 64 → Prop} {onOk : Mem 64 → Prop}
    (hNm : LiveNameIn st.1 nmPtr nm)
    (hi : QEnvInv rt envRaw st0 st d (bagAdd (qBagList ls) ex) rest F m)
    (herr : ∀ err, onErr err m) (hok : onOk m) :
    lkExpVoidCps lkQuotCheckFreshSafeSpec (rt, pool, envRaw, nmPtr, ()) onErr onOk m := by
  dsimp only [lkExpVoidCps, lkCps, lkQuotCheckFreshSafeSpec]
  have hmF : (lkDecodeModel.inv rt st (bagAdd d.bag (bagAdd (bagAdd (qBagList ls) ex) rest)) ⋆
      d.mem st envRaw ⋆ F) m := by
    have hm := hi.2.2
    rwa [show bagAdd (bagAdd (qBagList ls) ex) (bagAdd d.bag rest) =
      bagAdd d.bag (bagAdd (bagAdd (qBagList ls) ex) rest) by funext q; simp only [bagAdd]; omega]
      at hm
  exact ⟨nm, st, _, d, F, hi.2.1, hNm, hmF, fun ok err => by
    cases ok <;> simp only [Bool.true_eq_false, ↓reduceIte]
    · exact herr err
    · exact hok⟩

private theorem qenv_inc_param_cps {rt envRaw nmPtr : BitVec 64} {vNm : LkName}
    {ls : List (BitVec 64)} {st0 st : DecodeSt} {d : LkDecodeEnvData} {ex rest : Bag}
    {F : Mem 64 → Prop} {m : Mem 64}
    {onZero : Mem 64 → Prop} {onNz : BitVec 64 → Mem 64 → Prop}
    (hdNm : lkDecodeModel.den st nmPtr (.name vNm))
    (hi : QEnvInv rt envRaw st0 st d (bagAdd (qBagList ls) ex) rest F m)
    (hoom : ∀ st' ex' m',
      QEnvInv rt envRaw st0 st' d (bagAdd (qBagList ls) (bagAdd ex' ex)) rest F m' → onZero m')
    (hok : ∀ lvl st' m',
      lvl ≠ 0#64 → (st.1 ⊆_heap st'.1) → lkDecodeModel.den st' lvl (.level (.param vNm)) →
      QEnvInv rt envRaw st0 st' d (bagAdd (qBagList (lvl :: ls)) ex) rest F m' → onNz lvl m') :
    lkCps lkIncSpec (nmPtr, ()) (fun () =>
      lkCps lkParamReachSpec (rt, nmPtr, ()) (fun (lvl, ()) m' =>
        if lvl = 0#64 then onZero m' else onNz lvl m')) m := by
  dsimp only [lkCps]; have hm_ := hi.2.2
  refine lkDecodeInv_inc_step (lkDecodeDen_liveAt hdNm.2) (by framecalc using hm_)
    fun st1 m1 hs1 hle1 hm1 => ?_
  dsimp only [lkParamReachSpec, lkCtor1ReachSpec]
  exact ⟨st1, _, .name vNm, .level (.param vNm), d.mem st envRaw ⋆ F, ⟨vNm, rfl, rfl⟩,
    lkDecodeDenNz_mono hle1 hdNm, hm1,
    fun st' ex' m' hpr hle hm' => by
      dsimp only; rw [ite_eq_left rfl]
      exact hoom st' ex' m' (qenv_oom_ro hi.1 hi.2.1 (hs1.trans ⟨hpr, hle⟩) hm'),
    fun lvl st' m' hne hpr hle hden hm' => by
      dsimp only; rw [ite_eq_right hne]
      exact hok lvl st' m' hne (hle1.trans hle) hden
        (qenv_push_ro hi.1 hi.2.1 (hs1.trans ⟨hpr, fun p eo _ ho => hle p eo trivial ho⟩) hm')⟩

private theorem qenv_inc_cons_nil_cps {rt envRaw nmPtr : BitVec 64} {vNm : LkName}
    {ls : List (BitVec 64)} {st0 st : DecodeSt} {d : LkDecodeEnvData} {ex rest : Bag}
    {F : Mem 64 → Prop} {m : Mem 64}
    {onZero : Mem 64 → Prop} {onNz : BitVec 64 → Mem 64 → Prop}
    (hdNm : lkDecodeModel.den st nmPtr (.name vNm))
    (hi : QEnvInv rt envRaw st0 st d (bagAdd (qBagList ls) ex) rest F m)
    (hoom : ∀ st' ex' m',
      QEnvInv rt envRaw st0 st' d (bagAdd (qBagList ls) (bagAdd ex' ex)) rest F m' → onZero m')
    (hok : ∀ lps st' m',
      lps ≠ 0#64 → (st.1 ⊆_heap st'.1) → lkDecodeModel.den st' lps (.nameList [vNm]) →
      QEnvInv rt envRaw st0 st' d (bagAdd (qBagList (lps :: ls)) ex) rest F m' → onNz lps m') :
    lkCps lkIncSpec (nmPtr, ()) (fun () =>
      lkCps lkConsReachSpec (rt, nmPtr, 1#64, ()) (fun (lps, ()) m' =>
        if lps = 0#64 then onZero m' else onNz lps m')) m := by
  dsimp only [lkCps]; have hm_ := hi.2.2
  refine lkDecodeInv_inc_step (lkDecodeDen_liveAt hdNm.2) (by framecalc using hm_)
    fun st1 m1 hs1 hle1 hm1 => ?_
  dsimp only [lkConsReachSpec, lkCtor2ReachSpec]
  have hm1c : (lkDecodeModel.inv rt st1 (bagAdd (bagSingle nmPtr)
      (bagAdd (bagSingle 1#64) (bagAdd (bagAdd (qBagList ls) ex) (bagAdd d.bag rest)))) ⋆
      (d.mem st envRaw ⋆ F)) m1 := by
    have h1 := lkDecodeInv_add_scalar (s := 1#64) (Or.inr (by decide)) hm1
    rwa [show bagAdd (bagSingle nmPtr) (bagAdd (bagSingle 1#64)
      (bagAdd (bagAdd (qBagList ls) ex) (bagAdd d.bag rest))) =
      bagAdd (bagSingle 1#64) (bagAdd (bagSingle nmPtr)
        (bagAdd (bagAdd (qBagList ls) ex) (bagAdd d.bag rest))) by
          funext q; simp only [bagAdd]; omega]
  exact ⟨st1, _, .name vNm, .nameList [], .nameList [vNm], d.mem st envRaw ⋆ F, .name vNm [],
    lkDecodeDenNz_mono hle1 hdNm, ⟨by decide, rfl⟩, hm1c,
    fun st' ex' m' hpr hle hm' => by
      dsimp only; rw [ite_eq_left rfl]
      exact hoom st' ex' m' (qenv_oom_ro hi.1 hi.2.1 (hs1.trans ⟨hpr, hle⟩) hm'),
    fun lps st' m' hne hpr hle hden hm' => by
      dsimp only; rw [ite_eq_right hne]
      exact hok lps st' m' hne (hle1.trans hle) hden
        (qenv_push_ro hi.1 hi.2.1 (hs1.trans ⟨hpr, fun p eo _ ho => hle p eo trivial ho⟩) hm')⟩

private theorem qenv_mkCinfo_cps {rt envRaw nm lps ty : BitVec 64} {kind : BitVec 32}
    {vNm : LkName} {vLps : List LkName} {ls : List (BitVec 64)} {st0 st st1 : DecodeSt}
    {d : LkDecodeEnvData} {ex ex1 rest : Bag} {F : Mem 64 → Prop} {m1 : Mem 64}
    {onErr : BitVec 32 → Mem 64 → Prop} {onOk : BitVec 64 → Mem 64 → Prop}
    (hNmMem : nm ∈ ls) (hLpsMem : lps ∈ ls)
    (hdNm : lkDecodeModel.den st nm (.name vNm)) (hdLps : lkDecodeModel.den st lps (.nameList vLps))
    (hpr0 : LkDecodePreservesReach st0 st rest (fun q => q = envRaw ∨ ∀ mF, F mF → q ∈ mF))
    (hEnv : sfSafeEnvInv st envRaw d)
    (hs1 : LkReachStep st st1 (bagAdd (bagAdd (qBagList ls) ex) (bagAdd d.bag rest)))
    (hty : LkOptExprAny st1 ty)
    (hm1 : (lkDecodeModel.inv rt st1
      (bagAdd (bagSingle ty) (bagAdd ex1 (bagAdd (bagAdd (qBagList ls) ex) (bagAdd d.bag rest)))) ⋆
      (d.mem st envRaw ⋆ F)) m1)
    (herr : ∀ err st2 ex2 m2,
      QEnvInv rt envRaw st0 st2 d (bagAdd (qBagList ls) (bagAdd ex2 (bagAdd ex1 ex))) rest F m2 →
      onErr err m2)
    (hok : ∀ ci st2 qv m2,
      LkReachStep st st2 (bagAdd (bagAdd (qBagList ls) ex) (bagAdd d.bag rest)) →
      lkDecodeModel.den st2 ci (.cinfo (.quotInfo qv)) →
      QEnvInv rt envRaw st0 st2 d (bagAdd (qBagList (ci :: ls)) (bagAdd ex1 ex)) rest F m2 →
      onOk ci m2) :
    lkExpValCps lkQuotMkCinfoExpSafeSpec (rt, nm, lps, ty, kind, ()) onErr onOk m1 := by
  have hm1a : (lkDecodeModel.inv rt st1 (bagAdd (bagAdd (bagSingle ty)
      (bagAdd (qBagList ls) (bagAdd ex1 ex))) (bagAdd d.bag rest)) ⋆ d.mem st envRaw ⋆ F) m1 := by
    have ht : (lkDecodeModel.inv rt st1 (bagAdd (bagSingle ty)
        (bagAdd ex1 (bagAdd (bagAdd (qBagList ls) ex) (bagAdd d.bag rest)))) ⋆
        d.mem st envRaw ⋆ F) m1 := by framecalc using hm1
    rwa [show bagAdd (bagAdd (bagSingle ty) (bagAdd (qBagList ls) (bagAdd ex1 ex)))
      (bagAdd d.bag rest) = bagAdd (bagSingle ty) (bagAdd ex1
        (bagAdd (bagAdd (qBagList ls) ex) (bagAdd d.bag rest))) by
          funext q; simp only [bagAdd]; omega]
  have hi1 := qenv_step_ro hpr0 hEnv (hs1.mono fun _ h => bagAdd_pos_right h) hm1a
  have hm1b : (lkDecodeModel.inv rt st1 (bagAdd (bagSingle ty)
      (bagAdd (bagAdd (qBagList ls) (bagAdd ex1 ex)) (bagAdd d.bag rest))) ⋆
      (d.mem st1 envRaw ⋆ F)) m1 := by
    have hm := hi1.2.2
    rw [show bagAdd (bagAdd (bagSingle ty) (bagAdd (qBagList ls) (bagAdd ex1 ex)))
      (bagAdd d.bag rest) = bagAdd (bagSingle ty) (bagAdd (bagAdd (qBagList ls) (bagAdd ex1 ex))
        (bagAdd d.bag rest)) by funext q; simp only [bagAdd]; omega] at hm
    framecalc using hm
  dsimp only [lkExpValCps, lkCps, lkQuotMkCinfoExpSafeSpec]
  exact ⟨st1, _, vNm, vLps, d.mem st1 envRaw ⋆ F,
    bagAdd_pos_left (bagAdd_pos_left (qBagList_pos hNmMem)),
    bagAdd_pos_left (bagAdd_pos_left (qBagList_pos hLpsMem)),
    qenv_den_of_step hNmMem hdNm hs1, qenv_den_of_step hLpsMem hdLps hs1, hty, hm1b,
    fun err st2 ex2 m2 hs2 hm2 => by
      simp only [↓reduceIte]; exact herr err st2 ex2 m2 (qenv_oom_ro hi1.1 hi1.2.1 hs2 hm2),
    fun ci st2 qv m2 _ hs2 hdCi hm2 => by
      simp only [Bool.true_eq_false, ↓reduceIte]
      exact hok ci st2 qv m2
        (hs1.trans (hs2.mono fun q hq => by simp only [bagAdd] at hq ⊢; omega))
        hdCi (qenv_push_ro hi1.1 hi1.2.1 hs2 hm2)⟩

private theorem qenv_addConst_cps {rt pool envRaw ciPtr : BitVec 64} {ci : LkConstInfo}
    {ls : List (BitVec 64)} {st0 st : DecodeSt} {d : LkDecodeEnvData} {ex rest : Bag}
    {F : Mem 64 → Prop} {m : Mem 64} {onErr : BitVec 32 → Mem 64 → Prop} {onOk : Mem 64 → Prop}
    (hrt0 : rt ≠ 0#64) (hCi : LiveCInfoIn st.1 ciPtr ci)
    (hi : QEnvInv rt envRaw st0 st d (bagAdd (qBagList ls) ex) rest F m)
    (herr : ∀ err st' d' m',
      LkDecodePreservesReach st st' (bagAdd (bagAdd (qBagList ls) ex) rest)
        (fun q => q = envRaw ∨ ∀ mF, F mF → q ∈ mF) →
      QEnvInv rt envRaw st0 st' d' (bagAdd (qBagList ls) ex) rest F m' → onErr err m')
    (hok : ∀ st' d' m',
      LkDecodePreservesReach st st' (bagAdd (bagAdd (qBagList ls) ex) rest)
        (fun q => q = envRaw ∨ ∀ mF, F mF → q ∈ mF) →
      QEnvInv rt envRaw st0 st' d' (bagAdd (qBagList ls) ex) rest F m' → onOk m') :
    lkExpVoidCps lkQuotAddConstSafeSpec (rt, pool, envRaw, ciPtr, ()) onErr onOk m := by
  dsimp only [lkExpVoidCps, lkCps, lkQuotAddConstSafeSpec]
  have hmF : (lkDecodeModel.inv rt st (bagAdd d.bag (bagAdd (bagAdd (qBagList ls) ex) rest)) ⋆
      d.mem st envRaw ⋆ F) m := by
    have hm := hi.2.2
    rwa [show bagAdd (bagAdd (qBagList ls) ex) (bagAdd d.bag rest) =
      bagAdd d.bag (bagAdd (bagAdd (qBagList ls) ex) rest) by funext q; simp only [bagAdd]; omega]
      at hm
  exact ⟨ci, st, _, d, F, hrt0, hi.2.1, hCi, hmF, fun ok err st' d' m' hpr hEnv' hm' => by
    have hi' : QEnvInv rt envRaw st0 st' d' (bagAdd (qBagList ls) ex) rest F m' :=
      ⟨hi.1.trans (hpr.mono (fun _ h => bagAdd_pos_right h) fun _ h => h), hEnv', by
        have hm := hm'
        rwa [show bagAdd d'.bag (bagAdd (bagAdd (qBagList ls) ex) rest) =
          bagAdd (bagAdd (qBagList ls) ex) (bagAdd d'.bag rest) by
            funext q; simp only [bagAdd]; omega] at hm⟩
    cases ok <;> simp only [Bool.true_eq_false, ↓reduceIte]
    · exact herr err st' d' m' hpr hi'
    · exact hok st' d' m' hpr hi'⟩

private theorem qenv_inv_assoc {rt envRaw : BitVec 64} {st0 st : DecodeSt} {d : LkDecodeEnvData}
    {acc rest : Bag} {F : Mem 64 → Prop} {m : Mem 64}
    (hi : QEnvInv rt envRaw st0 st d acc rest F m) :
    (lkDecodeModel.inv rt st (bagAdd acc (bagAdd d.bag rest)) ⋆ (d.mem st envRaw ⋆ F)) m := by
  have hm := hi.2.2; framecalc using hm

private theorem qenv_inv_dfront {rt envRaw : BitVec 64} {st0 st : DecodeSt} {d : LkDecodeEnvData}
    {acc rest : Bag} {F : Mem 64 → Prop} {m : Mem 64}
    (hi : QEnvInv rt envRaw st0 st d acc rest F m) :
    (lkDecodeModel.inv rt st (bagAdd d.bag (bagAdd acc rest)) ⋆ d.mem st envRaw ⋆ F) m := by
  have hm := hi.2.2
  rwa [show bagAdd acc (bagAdd d.bag rest) = bagAdd d.bag (bagAdd acc rest) by
    funext q; simp only [bagAdd]; omega] at hm

private theorem qenv_inv_dback {rt envRaw : BitVec 64} {st0 st : DecodeSt} {d : LkDecodeEnvData}
    {acc rest : Bag} {F : Mem 64 → Prop} {m : Mem 64}
    (hpr : LkDecodePreservesReach st0 st rest (fun q => q = envRaw ∨ ∀ mF, F mF → q ∈ mF))
    (hEnv : sfSafeEnvInv st envRaw d)
    (hm : (lkDecodeModel.inv rt st (bagAdd d.bag (bagAdd acc rest)) ⋆ d.mem st envRaw ⋆ F) m) :
    QEnvInv rt envRaw st0 st d acc rest F m :=
  ⟨hpr, hEnv, by
    rwa [show bagAdd d.bag (bagAdd acc rest) = bagAdd acc (bagAdd d.bag rest) by
      funext q; simp only [bagAdd]; omega] at hm⟩

private theorem qenv_cps_commit {rt pool envRaw : BitVec 64}
    {ciI ciL ciMk ciQ lpsUV lpsU lvlV lvlU nmV nmU nmEq nmI nmL nmMk nmQ : BitVec 64}
    {vQ vMk vL vI vEq : LkName} {qvQ qvMk qvL qvI : LkQuotVal}
    {st0 st16 : DecodeSt} {d1 : LkDecodeEnvData} {ex15 rest : Bag} {F : Mem 64 → Prop}
    {m16 : Mem 64} {Q : Post [.bool, i32]} (hrt0 : rt ≠ 0#64)
    (hdQ16 : lkDecodeModel.den st16 nmQ (.name vQ))
    (hdMk16 : lkDecodeModel.den st16 nmMk (.name vMk))
    (hdL16 : lkDecodeModel.den st16 nmL (.name vL))
    (hdI16 : lkDecodeModel.den st16 nmI (.name vI))
    (hdEq16 : lkDecodeModel.den st16 nmEq (.name vEq))
    (hdCiQ16 : lkDecodeModel.den st16 ciQ (.cinfo (.quotInfo qvQ)))
    (hdCiMk16 : lkDecodeModel.den st16 ciMk (.cinfo (.quotInfo qvMk)))
    (hdCiL16 : lkDecodeModel.den st16 ciL (.cinfo (.quotInfo qvL)))
    (hdCiI16 : lkDecodeModel.den st16 ciI (.cinfo (.quotInfo qvI)))
    (hi16 : QEnvInv rt envRaw st0 st16 d1
      (bagAdd (qBagList [ciI, ciL, ciMk, ciQ, lpsUV, lpsU, lvlV, lvlU, nmV, nmU, nmEq, nmI, nmL,
        nmMk, nmQ]) ex15) rest F m16)
    (hq : ∀ (ok : Bool) (rc : BitVec 32) (st' : DecodeSt) (ex' : Bag) (d' : LkDecodeEnvData)
        (m' : Mem 64),
      LkDecodePreservesReach st0 st' rest (fun q => q = envRaw ∨ ∀ mF, F mF → q ∈ mF) →
      sfSafeEnvInv st' envRaw d' →
      (lkDecodeModel.inv rt st' (bagAdd ex' (bagAdd d'.bag rest)) ⋆ d'.mem st' envRaw ⋆ F) m' →
      Q (ok, rc, ()) m') :
    let all15 := [ciI, ciL, ciMk, ciQ, lpsUV, lpsU, lvlV, lvlU, nmV, nmU, nmEq, nmI, nmL, nmMk, nmQ]
    let rbErr (n2 n1 n0 : BitVec 64) (os : List (BitVec 64)) (e : BitVec 32) (m' : Mem 64) :
        Prop :=
      lkQuotRbUnwindSafe rt pool envRaw n2 n1 n0 os (fun () m'' => Q (false, e, ()) m'') m'
    lkExpVoidCps lkQuotAddConstSafeSpec (rt, pool, envRaw, ciQ, ()) (rbErr 0#64 0#64 0#64 all15)
    (lkExpVoidCps lkQuotAddConstSafeSpec (rt, pool, envRaw, ciMk, ()) (rbErr 0#64 0#64 nmQ all15)
    (lkExpVoidCps lkQuotAddConstSafeSpec (rt, pool, envRaw, ciL, ()) (rbErr 0#64 nmMk nmQ all15)
    (lkExpVoidCps lkQuotAddConstSafeSpec (rt, pool, envRaw, ciI, ()) (rbErr nmL nmMk nmQ all15)
    (lkCps lkEnvMarkQuotInitSpec (envRaw, ()) (fun () =>
      lkCps lkEnvIsEntryCleanSpec (pool, envRaw, nmEq, ()) (fun (ec, ()) mC =>
        let kEnd := lkQuotRbUnwindSafe rt pool envRaw 0#64 0#64 0#64 all15
          (fun () m' => Q (true, 0#32, ()) m')
        if ec ≠ 0#32 then
          lkCps lkEnvMarkQuotClean4Spec (pool, envRaw, nmQ, nmMk, nmL, nmI, ()) (fun () => kEnd) mC
        else kEnd mC)))))) m16 := by
  dsimp only
  let ls15 := [ciI, ciL, ciMk, ciQ, lpsUV, lpsU, lvlV, lvlU, nmV, nmU, nmEq, nmI, nmL, nmMk, nmQ]
  have hDone : ∀ (ok : Bool) (err : BitVec 32) st' ex' d' m',
      QEnvInv rt envRaw st0 st' d' ex' rest F m' → Q (ok, err, ()) m' :=
    fun ok err st' ex' d' m' hi' => hq ok err st' ex' d' m' hi'.1 hi'.2.1 hi'.2.2
  refine qenv_addConst_cps hrt0 hdCiQ16.2 hi16
    (fun e _ _ _ _ hi17 => qenv_rb_cps (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) hi17 (hDone false e))
    fun st17 d2 m17 hpr17 hi17 => ?_
  have hdQ17 := qenv_den_of_pres (by simp) hdQ16 hpr17
  have hdMk17 := qenv_den_of_pres (by simp) hdMk16 hpr17
  have hdL17 := qenv_den_of_pres (by simp) hdL16 hpr17
  have hdI17 := qenv_den_of_pres (by simp) hdI16 hpr17
  have hdEq17 := qenv_den_of_pres (by simp) hdEq16 hpr17
  have hdCiMk17 := qenv_den_of_pres (by simp) hdCiMk16 hpr17
  have hdCiL17 := qenv_den_of_pres (by simp) hdCiL16 hpr17
  have hdCiI17 := qenv_den_of_pres (by simp) hdCiI16 hpr17
  refine qenv_addConst_cps hrt0 hdCiMk17.2 hi17
    (fun e _ _ _ hpr18 hi18 =>
      qenv_rb_cps (Or.inl rfl) (Or.inl rfl)
        (Or.inr ⟨_, by simp, qenv_den_of_pres (by simp) hdQ17 hpr18⟩) hi18 (hDone false e))
    fun st18 d3 m18 hpr18 hi18 => ?_
  have hdQ18 := qenv_den_of_pres (by simp) hdQ17 hpr18
  have hdMk18 := qenv_den_of_pres (by simp) hdMk17 hpr18
  have hdL18 := qenv_den_of_pres (by simp) hdL17 hpr18
  have hdI18 := qenv_den_of_pres (by simp) hdI17 hpr18
  have hdEq18 := qenv_den_of_pres (by simp) hdEq17 hpr18
  have hdCiL18 := qenv_den_of_pres (by simp) hdCiL17 hpr18
  have hdCiI18 := qenv_den_of_pres (by simp) hdCiI17 hpr18
  refine qenv_addConst_cps hrt0 hdCiL18.2 hi18
    (fun e _ _ _ hpr19 hi19 =>
      qenv_rb_cps (Or.inl rfl)
        (Or.inr ⟨_, by simp, qenv_den_of_pres (by simp) hdMk18 hpr19⟩)
        (Or.inr ⟨_, by simp, qenv_den_of_pres (by simp) hdQ18 hpr19⟩) hi19 (hDone false e))
    fun st19 d4 m19 hpr19 hi19 => ?_
  have hdQ19 := qenv_den_of_pres (by simp) hdQ18 hpr19
  have hdMk19 := qenv_den_of_pres (by simp) hdMk18 hpr19
  have hdL19 := qenv_den_of_pres (by simp) hdL18 hpr19
  have hdI19 := qenv_den_of_pres (by simp) hdI18 hpr19
  have hdEq19 := qenv_den_of_pres (by simp) hdEq18 hpr19
  have hdCiI19 := qenv_den_of_pres (by simp) hdCiI18 hpr19
  refine qenv_addConst_cps hrt0 hdCiI19.2 hi19
    (fun e _ _ _ hpr20 hi20 =>
      qenv_rb_cps
        (Or.inr ⟨_, by simp, qenv_den_of_pres (by simp) hdL19 hpr20⟩)
        (Or.inr ⟨_, by simp, qenv_den_of_pres (by simp) hdMk19 hpr20⟩)
        (Or.inr ⟨_, by simp, qenv_den_of_pres (by simp) hdQ19 hpr20⟩) hi20 (hDone false e))
    fun st20 d5 m20 hpr20 hi20 => ?_
  have hdQ20 := qenv_den_of_pres (by simp) hdQ19 hpr20
  have hdMk20 := qenv_den_of_pres (by simp) hdMk19 hpr20
  have hdL20 := qenv_den_of_pres (by simp) hdL19 hpr20
  have hdI20 := qenv_den_of_pres (by simp) hdI19 hpr20
  have hdEq20 := qenv_den_of_pres (by simp) hdEq19 hpr20
  dsimp only [lkCps]
  refine sfSafeEnv_markQuotInit_step hi20.2.1 (qenv_inv_dfront hi20)
    fun d6 m21 hEnv21 _ hm21 => ?_
  refine sfSafeEnv_isEntryClean_step (pool := pool) hEnv21 hdEq20.2 hm21 fun ec hec => ?_
  rcases hec with rfl | rfl
  · rw [ite_eq_right (by decide)]
    exact qenv_rb_cps (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
      (qenv_inv_dback hi20.1 hEnv21 hm21) (hDone true 0#32)
  · rw [ite_eq_left (by decide)]
    exact sfSafeEnv_markQuotClean4_step (pool := pool) hEnv21
      hdQ20.2 hdMk20.2 hdL20.2 hdI20.2 hm21 fun d7 m22 hEnv22 _ hm22 =>
        qenv_rb_cps (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
          (qenv_inv_dback hi20.1 hEnv22 hm22) (hDone true 0#32)

private theorem qenv_cps_cinfos {rt pool envRaw : BitVec 64}
    {lpsUV lpsU lvlV lvlU nmV nmU nmEq nmI nmL nmMk nmQ : BitVec 64}
    {vQ vMk vL vI vEq : LkName} {vLvlU vLvlV : LkLevel} {vLpsU vLpsUV : List LkName}
    {st0 st12 : DecodeSt} {d1 : LkDecodeEnvData} {ex1 rest : Bag} {F : Mem 64 → Prop}
    {m12 : Mem 64} {Q : Post [.bool, i32]} (hrt0 : rt ≠ 0#64)
    (hdQ12 : lkDecodeModel.den st12 nmQ (.name vQ))
    (hdMk12 : lkDecodeModel.den st12 nmMk (.name vMk))
    (hdL12 : lkDecodeModel.den st12 nmL (.name vL))
    (hdI12 : lkDecodeModel.den st12 nmI (.name vI))
    (hdEq12 : lkDecodeModel.den st12 nmEq (.name vEq))
    (hdLvlU12 : lkDecodeModel.den st12 lvlU (.level vLvlU))
    (hdLvlV12 : lkDecodeModel.den st12 lvlV (.level vLvlV))
    (hdLpsU12 : lkDecodeModel.den st12 lpsU (.nameList vLpsU))
    (hdLpsUV12 : lkDecodeModel.den st12 lpsUV (.nameList vLpsUV))
    (hi12 : QEnvInv rt envRaw st0 st12 d1
      (bagAdd (qBagList [lpsUV, lpsU, lvlV, lvlU, nmV, nmU, nmEq, nmI, nmL, nmMk, nmQ]) ex1)
      rest F m12)
    (hq : ∀ (ok : Bool) (rc : BitVec 32) (st' : DecodeSt) (ex' : Bag) (d' : LkDecodeEnvData)
        (m' : Mem 64),
      LkDecodePreservesReach st0 st' rest (fun q => q = envRaw ∨ ∀ mF, F mF → q ∈ mF) →
      sfSafeEnvInv st' envRaw d' →
      (lkDecodeModel.inv rt st' (bagAdd ex' (bagAdd d'.bag rest)) ⋆ d'.mem st' envRaw ⋆ F) m' →
      Q (ok, rc, ()) m') :
    let pre11 := [lpsUV, lpsU, lvlV, lvlU, nmV, nmU, nmEq, nmI, nmL, nmMk, nmQ]
    let decErr (os : List (BitVec 64)) (e : BitVec 32) (m' : Mem 64) : Prop :=
      lkDecListReach rt os (fun () m'' => Q (false, e, ()) m'') m'
    let rbErr (n2 n1 n0 : BitVec 64) (os : List (BitVec 64)) (e : BitVec 32) (m' : Mem 64) :
        Prop :=
      lkQuotRbUnwindSafe rt pool envRaw n2 n1 n0 os (fun () m'' => Q (false, e, ()) m'') m'
    lkCps lkQuotMkTypeReachSpec (rt, lvlU, ()) (fun (tQ, ()) =>
    lkExpValCps lkQuotMkCinfoExpSafeSpec (rt, nmQ, lpsU, tQ, 0#32, ()) (decErr pre11) fun ciQ =>
    lkCps lkQuotMkMkTypeReachSpec (rt, nmQ, lvlU, ()) (fun (tMk, ()) =>
    lkExpValCps lkQuotMkCinfoExpSafeSpec (rt, nmMk, lpsU, tMk, 1#32, ())
      (decErr (ciQ :: pre11)) fun ciMk =>
    lkCps lkQuotMkLiftTypeReachSpec (rt, nmEq, nmQ, lvlU, lvlV, ()) (fun (tL, ()) =>
    lkExpValCps lkQuotMkCinfoExpSafeSpec (rt, nmL, lpsUV, tL, 2#32, ())
      (decErr (ciMk :: ciQ :: pre11)) fun ciL =>
    lkCps lkQuotMkIndTypeReachSpec (rt, nmQ, nmMk, lvlU, ()) (fun (tI, ()) =>
    lkExpValCps lkQuotMkCinfoExpSafeSpec (rt, nmI, lpsU, tI, 3#32, ())
      (decErr (ciL :: ciMk :: ciQ :: pre11)) fun ciI =>
    let all15 := ciI :: ciL :: ciMk :: ciQ :: pre11
    lkExpVoidCps lkQuotAddConstSafeSpec (rt, pool, envRaw, ciQ, ()) (rbErr 0#64 0#64 0#64 all15)
    (lkExpVoidCps lkQuotAddConstSafeSpec (rt, pool, envRaw, ciMk, ()) (rbErr 0#64 0#64 nmQ all15)
    (lkExpVoidCps lkQuotAddConstSafeSpec (rt, pool, envRaw, ciL, ()) (rbErr 0#64 nmMk nmQ all15)
    (lkExpVoidCps lkQuotAddConstSafeSpec (rt, pool, envRaw, ciI, ()) (rbErr nmL nmMk nmQ all15)
    (lkCps lkEnvMarkQuotInitSpec (envRaw, ()) (fun () =>
      lkCps lkEnvIsEntryCleanSpec (pool, envRaw, nmEq, ()) (fun (ec, ()) mC =>
        let kEnd := lkQuotRbUnwindSafe rt pool envRaw 0#64 0#64 0#64 all15
          (fun () m' => Q (true, 0#32, ()) m')
        if ec ≠ 0#32 then
          lkCps lkEnvMarkQuotClean4Spec (pool, envRaw, nmQ, nmMk, nmL, nmI, ()) (fun () => kEnd) mC
        else kEnd mC)))))))))) m12 := by
  dsimp only [lkCps, lkQuotMkTypeReachSpec]
  have hDecErr : ∀ ls e stX exX mX,
      QEnvInv rt envRaw st0 stX d1 (bagAdd (qBagList ls) exX) rest F mX →
      lkDecListReach rt ls (fun () m'' => Q (false, e, ()) m'') mX := fun ls e stX exX mX hiX =>
    qenv_decList_cps (fun st' ex' m' hi' => hq false e st' ex' d1 m' hi'.1 hi'.2.1 hi'.2.2)
      ls stX exX mX hiX
  refine ⟨st12, _, vLvlU, d1.mem st12 envRaw ⋆ F,
    bagAdd_pos_left (bagAdd_pos_left (qBagList_pos (by simp))), hdLvlU12, qenv_inv_assoc hi12,
    fun tQ st12a ex12a m12a hs12a htyQ hm12a => ?_⟩
  refine qenv_mkCinfo_cps (by simp) (by simp) hdQ12 hdLpsU12 hi12.1 hi12.2.1 hs12a htyQ hm12a
    (fun e _ _ _ hiX => hDecErr _ e _ _ _ hiX) fun ciQ st13 qvQ m13 hs13 hdCiQ hi13 => ?_
  have hdQ13 := qenv_den_of_step (by simp) hdQ12 hs13
  have hdMk13 := qenv_den_of_step (by simp) hdMk12 hs13
  have hdL13 := qenv_den_of_step (by simp) hdL12 hs13
  have hdI13 := qenv_den_of_step (by simp) hdI12 hs13
  have hdEq13 := qenv_den_of_step (by simp) hdEq12 hs13
  have hdLvlU13 := qenv_den_of_step (by simp) hdLvlU12 hs13
  have hdLvlV13 := qenv_den_of_step (by simp) hdLvlV12 hs13
  have hdLpsU13 := qenv_den_of_step (by simp) hdLpsU12 hs13
  have hdLpsUV13 := qenv_den_of_step (by simp) hdLpsUV12 hs13
  dsimp only [lkCps, lkQuotMkMkTypeReachSpec]
  refine ⟨st13, _, vQ, vLvlU, d1.mem st13 envRaw ⋆ F,
    bagAdd_pos_left (bagAdd_pos_left (qBagList_pos (by simp))),
    bagAdd_pos_left (bagAdd_pos_left (qBagList_pos (by simp))),
    hdQ13, hdLvlU13, qenv_inv_assoc hi13, fun tMk st13a ex13a m13a hs13a htyMk hm13a => ?_⟩
  refine qenv_mkCinfo_cps (by simp) (by simp) hdMk13 hdLpsU13 hi13.1 hi13.2.1 hs13a htyMk hm13a
    (fun e _ _ _ hiX => hDecErr _ e _ _ _ hiX) fun ciMk st14 qvMk m14 hs14 hdCiMk hi14 => ?_
  have hdQ14 := qenv_den_of_step (by simp) hdQ13 hs14
  have hdMk14 := qenv_den_of_step (by simp) hdMk13 hs14
  have hdL14 := qenv_den_of_step (by simp) hdL13 hs14
  have hdI14 := qenv_den_of_step (by simp) hdI13 hs14
  have hdEq14 := qenv_den_of_step (by simp) hdEq13 hs14
  have hdLvlU14 := qenv_den_of_step (by simp) hdLvlU13 hs14
  have hdLvlV14 := qenv_den_of_step (by simp) hdLvlV13 hs14
  have hdLpsU14 := qenv_den_of_step (by simp) hdLpsU13 hs14
  have hdLpsUV14 := qenv_den_of_step (by simp) hdLpsUV13 hs14
  have hdCiQ14 := qenv_den_of_step (by simp) hdCiQ hs14
  dsimp only [lkCps, lkQuotMkLiftTypeReachSpec]
  refine ⟨st14, _, vEq, vQ, vLvlU, vLvlV, d1.mem st14 envRaw ⋆ F,
    bagAdd_pos_left (bagAdd_pos_left (qBagList_pos (by simp))),
    bagAdd_pos_left (bagAdd_pos_left (qBagList_pos (by simp))),
    bagAdd_pos_left (bagAdd_pos_left (qBagList_pos (by simp))),
    bagAdd_pos_left (bagAdd_pos_left (qBagList_pos (by simp))),
    hdEq14, hdQ14, hdLvlU14, hdLvlV14, qenv_inv_assoc hi14,
    fun tL st14a ex14a m14a hs14a htyL hm14a => ?_⟩
  refine qenv_mkCinfo_cps (by simp) (by simp) hdL14 hdLpsUV14 hi14.1 hi14.2.1 hs14a htyL hm14a
    (fun e _ _ _ hiX => hDecErr _ e _ _ _ hiX) fun ciL st15 qvL m15 hs15 hdCiL hi15 => ?_
  have hdQ15 := qenv_den_of_step (by simp) hdQ14 hs15
  have hdMk15 := qenv_den_of_step (by simp) hdMk14 hs15
  have hdL15 := qenv_den_of_step (by simp) hdL14 hs15
  have hdI15 := qenv_den_of_step (by simp) hdI14 hs15
  have hdEq15 := qenv_den_of_step (by simp) hdEq14 hs15
  have hdLvlU15 := qenv_den_of_step (by simp) hdLvlU14 hs15
  have hdLpsU15 := qenv_den_of_step (by simp) hdLpsU14 hs15
  have hdCiQ15 := qenv_den_of_step (by simp) hdCiQ14 hs15
  have hdCiMk15 := qenv_den_of_step (by simp) hdCiMk hs15
  dsimp only [lkCps, lkQuotMkIndTypeReachSpec]
  refine ⟨st15, _, vQ, vMk, vLvlU, d1.mem st15 envRaw ⋆ F,
    bagAdd_pos_left (bagAdd_pos_left (qBagList_pos (by simp))),
    bagAdd_pos_left (bagAdd_pos_left (qBagList_pos (by simp))),
    bagAdd_pos_left (bagAdd_pos_left (qBagList_pos (by simp))),
    hdQ15, hdMk15, hdLvlU15, qenv_inv_assoc hi15, fun tI st15a ex15a m15a hs15a htyI hm15a => ?_⟩
  refine qenv_mkCinfo_cps (by simp) (by simp) hdI15 hdLpsU15 hi15.1 hi15.2.1 hs15a htyI hm15a
    (fun e _ _ _ hiX => hDecErr _ e _ _ _ hiX) fun ciI st16 qvI m16 hs16 hdCiI hi16 => ?_
  exact qenv_cps_commit hrt0
    (qenv_den_of_step (by simp) hdQ15 hs16) (qenv_den_of_step (by simp) hdMk15 hs16)
    (qenv_den_of_step (by simp) hdL15 hs16) (qenv_den_of_step (by simp) hdI15 hs16)
    (qenv_den_of_step (by simp) hdEq15 hs16) (qenv_den_of_step (by simp) hdCiQ15 hs16)
    (qenv_den_of_step (by simp) hdCiMk15 hs16) (qenv_den_of_step (by simp) hdCiL hs16)
    hdCiI hi16 hq

private theorem lkLeanEnvAddQuotSafe_to_cps :
    ∀ xs m Q X, lkLeanEnvAddQuotSafeSpec xs m Q X → lkLeanEnvAddQuotCpsSpec xs m Q X := by
  rintro ⟨rt, pool, envRaw, ⟨⟩⟩ m Q X ⟨d0, st0, rest, F, hEnv0, hm0, hq⟩
  dsimp only [lkLeanEnvAddQuotCpsSpec]
  by_cases hb : rt = 0#64 ∨ envRaw = 0#64
  · rw [ite_eq_left hb]
    exact hq false 13#32 st0 bagEmpty d0 m (LkDecodePreservesReach.refl _ _ _) hEnv0
      (by simpa only [bagAdd_empty_left] using hm0)
  rw [ite_eq_right hb]
  have hrt0 : rt ≠ 0#64 := fun hx => hb (Or.inl hx)
  dsimp only [lkCps]
  refine sfSafeEnv_isQuotInit_step hEnv0 hm0 fun qi hqi => ?_
  rcases hqi with rfl | rfl
  · rw [ite_eq_right (by decide)]
    dsimp only [lkExpVoidCps, lkCps, lkLeanCheckEqTypeSafeSpec, lkLeanEnvAddQuotSafeSpec]
    refine ⟨d0, st0, rest, F, hEnv0, hm0, fun okC errC st1 ex1 d1 m1 hpr1 hEnv1 hm1 => ?_⟩
    cases okC
    · simp only [↓reduceIte]; exact hq false errC st1 ex1 d1 m1 hpr1 hEnv1 hm1
    simp only [Bool.true_eq_false, ↓reduceIte]
    have hi1 : QEnvInv rt envRaw st0 st1 d1 (bagAdd (qBagList []) ex1) rest F m1 :=
      ⟨hpr1, hEnv1, by simpa only [qBagList, bagAdd_empty_left] using hm1⟩
    have hDecErr : ∀ ls e stX exX mX,
        QEnvInv rt envRaw st0 stX d1 (bagAdd (qBagList ls) exX) rest F mX →
        lkDecListReach rt ls (fun () m'' => Q (false, e, ()) m'') mX := fun ls e stX exX mX hiX =>
      qenv_decList_cps (fun st' ex' m' hi' => hq false e st' ex' d1 m' hi'.1 hi'.2.1 hi'.2.2)
        ls stX exX mX hiX
    refine qenv_mkName_cps (vPre := .anonymous) (by unfold LkQuotNameSpecOk; decide) rfl hi1
      (fun e stX exX mX hiX => hq false e stX (bagAdd exX ex1) d1 mX hiX.1 hiX.2.1
        (by simpa only [qBagList, bagAdd_empty_left] using hiX.2.2))
      fun nmQ st2 sQ m2 _ hdQ hi2 => ?_
    refine qenv_mkName_cps (by unfold LkQuotNameSpecOk; decide) hdQ.2 hi2
      (fun e _ _ _ hiX => hDecErr _ e _ _ _ hiX) fun nmMk st3 sMk m3 hle3 hdMk hi3 => ?_
    have hdQ3 := lkDecodeDenNz_mono hle3 hdQ
    refine qenv_mkName_cps (by unfold LkQuotNameSpecOk; decide) hdQ3.2 hi3
      (fun e _ _ _ hiX => hDecErr _ e _ _ _ hiX) fun nmL st4 sL m4 hle4 hdL hi4 => ?_
    have hdQ4 := lkDecodeDenNz_mono hle4 hdQ3; have hdMk4 := lkDecodeDenNz_mono hle4 hdMk
    refine qenv_mkName_cps (by unfold LkQuotNameSpecOk; decide) hdQ4.2 hi4
      (fun e _ _ _ hiX => hDecErr _ e _ _ _ hiX) fun nmI st5 sI m5 hle5 hdI hi5 => ?_
    have hdQ5 := lkDecodeDenNz_mono hle5 hdQ4; have hdMk5 := lkDecodeDenNz_mono hle5 hdMk4
    have hdL5 := lkDecodeDenNz_mono hle5 hdL
    refine qenv_fresh_cps hdQ5.2 hi5 (fun e => hDecErr _ e _ _ _ hi5) ?_
    refine qenv_fresh_cps hdMk5.2 hi5 (fun e => hDecErr _ e _ _ _ hi5) ?_
    refine qenv_fresh_cps hdL5.2 hi5 (fun e => hDecErr _ e _ _ _ hi5) ?_
    refine qenv_fresh_cps hdI.2 hi5 (fun e => hDecErr _ e _ _ _ hi5) ?_
    refine qenv_mkName_cps (vPre := .anonymous) (by unfold LkQuotNameSpecOk; decide) rfl hi5
      (fun e _ _ _ hiX => hDecErr _ e _ _ _ hiX) fun nmEq st6 sEq m6 hle6 hdEq hi6 => ?_
    have hdQ6 := lkDecodeDenNz_mono hle6 hdQ5; have hdMk6 := lkDecodeDenNz_mono hle6 hdMk5
    have hdL6 := lkDecodeDenNz_mono hle6 hdL5; have hdI6 := lkDecodeDenNz_mono hle6 hdI
    refine qenv_mkName_cps (vPre := .anonymous) (by unfold LkQuotNameSpecOk; decide) rfl hi6
      (fun e _ _ _ hiX => hDecErr _ e _ _ _ hiX) fun nmU st7 sU m7 hle7 hdU hi7 => ?_
    have hdQ7 := lkDecodeDenNz_mono hle7 hdQ6; have hdMk7 := lkDecodeDenNz_mono hle7 hdMk6
    have hdL7 := lkDecodeDenNz_mono hle7 hdL6; have hdI7 := lkDecodeDenNz_mono hle7 hdI6
    have hdEq7 := lkDecodeDenNz_mono hle7 hdEq
    refine qenv_mkName_cps (vPre := .anonymous) (by unfold LkQuotNameSpecOk; decide) rfl hi7
      (fun e _ _ _ hiX => hDecErr _ e _ _ _ hiX) fun nmV st8 sV m8 hle8 hdV hi8 => ?_
    have hdQ8 := lkDecodeDenNz_mono hle8 hdQ7; have hdMk8 := lkDecodeDenNz_mono hle8 hdMk7
    have hdL8 := lkDecodeDenNz_mono hle8 hdL7; have hdI8 := lkDecodeDenNz_mono hle8 hdI7
    have hdEq8 := lkDecodeDenNz_mono hle8 hdEq7; have hdU8 := lkDecodeDenNz_mono hle8 hdU
    refine qenv_inc_param_cps hdU8 hi8
      (fun _ _ _ hiX => hDecErr _ 15#32 _ _ _ hiX)
      fun lvlU st9 m9 _ hle9 hdLvlU hi9 => ?_
    have hdQ9 := lkDecodeDenNz_mono hle9 hdQ8; have hdMk9 := lkDecodeDenNz_mono hle9 hdMk8
    have hdL9 := lkDecodeDenNz_mono hle9 hdL8; have hdI9 := lkDecodeDenNz_mono hle9 hdI8
    have hdEq9 := lkDecodeDenNz_mono hle9 hdEq8; have hdU9 := lkDecodeDenNz_mono hle9 hdU8
    have hdV9 := lkDecodeDenNz_mono hle9 hdV
    refine qenv_inc_param_cps hdV9 hi9
      (fun _ _ _ hiX => hDecErr _ 15#32 _ _ _ hiX)
      fun lvlV st10 m10 _ hle10 hdLvlV hi10 => ?_
    have hdQ10 := lkDecodeDenNz_mono hle10 hdQ9; have hdMk10 := lkDecodeDenNz_mono hle10 hdMk9
    have hdL10 := lkDecodeDenNz_mono hle10 hdL9; have hdI10 := lkDecodeDenNz_mono hle10 hdI9
    have hdEq10 := lkDecodeDenNz_mono hle10 hdEq9; have hdU10 := lkDecodeDenNz_mono hle10 hdU9
    have hdV10 := lkDecodeDenNz_mono hle10 hdV9; have hdLvlU10 := lkDecodeDenNz_mono hle10 hdLvlU
    refine qenv_inc_cons_nil_cps hdU10 hi10
      (fun _ _ _ hiX => hDecErr _ 15#32 _ _ _ hiX)
      fun lpsU st11 m11 _ hle11 hdLpsU hi11 => ?_
    have hdQ11 := lkDecodeDenNz_mono hle11 hdQ10; have hdMk11 := lkDecodeDenNz_mono hle11 hdMk10
    have hdL11 := lkDecodeDenNz_mono hle11 hdL10; have hdI11 := lkDecodeDenNz_mono hle11 hdI10
    have hdEq11 := lkDecodeDenNz_mono hle11 hdEq10; have hdU11 := lkDecodeDenNz_mono hle11 hdU10
    have hdV11 := lkDecodeDenNz_mono hle11 hdV10; have hdLvlU11 := lkDecodeDenNz_mono hle11 hdLvlU10
    have hdLvlV11 := lkDecodeDenNz_mono hle11 hdLvlV
    dsimp only [lkCps, lkQuotMkLpsUVReachSpec]
    refine ⟨st11, _, _, _, d1.mem st11 envRaw ⋆ F, hdU11.2, hdV11.2, qenv_inv_assoc hi11,
      fun stX exX mX hsX hmX => by
        rw [ite_eq_left rfl]; exact hDecErr _ 15#32 _ _ _ (qenv_oom_ro hi11.1 hi11.2.1 hsX hmX),
      fun lpsUV st12 m12 hne12 hs12 hle12 hdLpsUV hm12 => ?_⟩
    rw [ite_eq_right hne12]
    exact qenv_cps_cinfos hrt0
      (lkDecodeDenNz_mono hle12 hdQ11) (lkDecodeDenNz_mono hle12 hdMk11)
      (lkDecodeDenNz_mono hle12 hdL11) (lkDecodeDenNz_mono hle12 hdI11)
      (lkDecodeDenNz_mono hle12 hdEq11) (lkDecodeDenNz_mono hle12 hdLvlU11)
      (lkDecodeDenNz_mono hle12 hdLvlV11) (lkDecodeDenNz_mono hle12 hdLpsU)
      hdLpsUV (qenv_push_ro hi11.1 hi11.2.1 hs12 hm12) hq
  · rw [ite_eq_left (by decide)]
    exact hq true 0#32 st0 bagEmpty d0 m (LkDecodePreservesReach.refl _ _ _) hEnv0
      (by simpa only [bagAdd_empty_left] using hm0)

theorem lean__env_add_quot_safe_wp (Γ : Env)
    (hInc : Γ.Has "lk_inc" lkIncSpec) (hDec : Γ.Has "lk_dec" lkDecReachSpec)
    (hCons : Γ.Has "lk_list_cons" (lkCtor2ReachSpec LkDecListConsStep))
    (hParam : Γ.Has "lk_level_mk_param"
      (lkCtor1ReachSpec (fun a b => ∃ nm, a = .name nm ∧ b = .level (.param nm))))
    (hIsQ : Γ.Has "lk_env_is_quot_init" lkSfEnvIsQuotInitSpec)
    (hMarkQ : Γ.Has "lk_env_mark_quot_init" lkEnvMarkQuotInitSpec)
    (hIsClean : Γ.Has "lk_env_is_entry_clean" lkEnvIsEntryCleanSpec)
    (hMkQ4 : Γ.Has "lk_env_mark_quot_clean4" lkEnvMarkQuotClean4Spec)
    (hErase : Γ.Has "lk_env_erase" lkEnvEraseExtSpec)
    (hLpsUV : Γ.Has "lk_quot_mk_lps_uv" lkQuotMkLpsUVReachSpec)
    (hMkTy : Γ.Has "lk_quot_mk_type" lkQuotMkTypeReachSpec)
    (hMkMk : Γ.Has "lk_quot_mk_mk_type" lkQuotMkMkTypeReachSpec)
    (hMkLift : Γ.Has "lk_quot_mk_lift_type" lkQuotMkLiftTypeReachSpec)
    (hMkInd : Γ.Has "lk_quot_mk_ind_type" lkQuotMkIndTypeReachSpec)
    (hFresh : Γ.Has "lean__quot_check_fresh" lkQuotCheckFreshSafeSpec)
    (hAddE : Γ.Has "lean__quot_add_const" lkQuotAddConstSafeSpec)
    (hMkNmE : Γ.Has "lean__quot_mk_name_exp" lkQuotMkNameExpSafeSpec)
    (hMkCiE : Γ.Has "lean__quot_mk_cinfo_exp" lkQuotMkCinfoExpSafeSpec)
    (hChk : Γ.Has "lean__check_eq_type" lkLeanCheckEqTypeSafeSpec) :
    ∀ xs m Q X, lkLeanEnvAddQuotSafeSpec xs m Q X →
      Func.wp Γ lean__env_add_quot.body xs m Q X :=
  fun xs m Q X h =>
    lean__env_add_quot_cps_wp Γ hInc hDec hCons hParam hIsQ hMarkQ hIsClean hMkQ4 hErase
      hLpsUV hMkTy hMkMk hMkLift hMkInd hFresh hAddE hMkNmE hMkCiE hChk xs m Q X
      (lkLeanEnvAddQuotSafe_to_cps xs m Q X h)

theorem lk_env_add_quot_safe_wp (Γ : Env)
    (hLean : Γ.Has "lean__env_add_quot" lkLeanEnvAddQuotSafeSpec) :
    ∀ xs m Q X, lkEnvAddQuotSafeSpec xs m Q X →
      Func.wp Γ lk_env_add_quot.body xs m Q X := by
  dsimp [lk_env_add_quot]
  rintro ⟨rt, pool, envRaw, ⟨⟩⟩ m Q X ⟨d, st, rest, F, hEnv, hm, hq⟩
  unfold Func.wp lk_env_add_quot_body
  sym => fsteps; ftactic =>
    apply wp_call_of_spec; apply hLean; dsimp only [vals, Arg.val, lkLeanEnvAddQuotSafeSpec]
    refine ⟨d, st, rest, F, hEnv, hm, fun ok err st' ex' d' m' hpr hEnv' hm' => ?_⟩
    cases ok
    · have h1 := hq err st' ex' d' m' hpr hEnv' hm'; clear hq; sym => fsteps
    · have h1 := hq 0#32 st' ex' d' m' hpr hEnv' hm'; clear hq; sym => fsteps

/-! ## 5. Layer-1 `sfCanonΓL1` Lifters (`0` Mocks, `0` `Env.override`) -/

private theorem quotCore_wf {f : Fn} (h : f ∈ lkQuotCore_fns) : f.Wf :=
  lkQuotCore_fns_wf f h

theorem sfCanonΓL1_has_quot_check_fresh_safe (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lean__quot_check_fresh" lkQuotCheckFreshSafeSpec := by
  have hEnv : List.Sublist [lk_env_contains] lkSfEnvLocalCore_fns :=
    list_sublist_of_filter_eq_lt (·.name == "lk_env_contains") rfl
  have hQ : List.Sublist [lean__quot_check_fresh] lkQuot_fns :=
    list_sublist_of_filter_eq_lt (·.name == "lean__quot_check_fresh") rfl
  have hSub : List.Sublist ([lk_env_contains] ++ [lean__quot_check_fresh]) lkSfRtCoreEnv_fns := by
    have h := lkQuotAll_sub_rtCoreEnv_lt (List.nil_sublist _) (List.nil_sublist _) hEnv
      (List.nil_sublist _) (List.nil_sublist _) hQ
    simpa only [List.nil_append, List.append_nil] using h
  exact sfL1_has_of_sub_d2 ro hnd (callees := [lk_env_contains]) (f := lean__quot_check_fresh)
    hSub (by t_kernel_rfl) (quotCore_wf (by simp [lkQuotCore_fns])) (by t_kernel_rfl)
    (by t_kernel_rfl) (fun _ _ _ _ _ h => h) (fun xs m Q hs =>
      lean__quot_check_fresh_safe_wp _ (sfCanonΓL1_has_env_contains_local ro hnd) xs m Q _ hs)

theorem sfCanonΓL1_has_quot_add_const_safe (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lean__quot_add_const" lkQuotAddConstSafeSpec := by
  have hEnv : List.Sublist [lk_env_add_const] lkSfEnvLocalCore_fns :=
    list_sublist_of_filter_eq_lt (·.name == "lk_env_add_const") rfl
  have hQ : List.Sublist [lk_quot_err_of_env_rc, lean__quot_add_const] lkQuot_fns :=
    list_sublist_of_filter_eq_lt (fun f =>
      f.name == "lk_quot_err_of_env_rc" || f.name == "lean__quot_add_const") rfl
  have hSub : List.Sublist ([lk_env_add_const, lk_quot_err_of_env_rc] ++
      [lean__quot_add_const]) lkSfRtCoreEnv_fns := by
    have h := lkQuotAll_sub_rtCoreEnv_lt (List.nil_sublist _) (List.nil_sublist _) hEnv
      (List.nil_sublist _) (List.nil_sublist _) hQ
    simpa only [List.nil_append, List.append_nil, List.cons_append] using h
  exact sfL1_has_of_sub_d2 ro hnd (callees := [lk_env_add_const, lk_quot_err_of_env_rc])
    (f := lean__quot_add_const) hSub (by t_kernel_rfl) (quotCore_wf (by simp [lkQuotCore_fns]))
    (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ h => h) (fun xs m Q hs =>
      lean__quot_add_const_safe_wp _ (sfCanonΓL1_has_env_add_const_local ro hnd)
        (sfCanonΓL1_has_quot_err_of_env_rc ro hnd) xs m Q _ hs)

theorem sfCanonΓL1_has_quot_mk_name_exp_safe (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lean__quot_mk_name_exp" lkQuotMkNameExpSafeSpec := by
  have hQ : List.Sublist [lk_quot_mk_name, lean__quot_mk_name_exp] lkQuot_fns :=
    list_sublist_of_filter_eq_lt (fun f =>
      f.name == "lk_quot_mk_name" || f.name == "lean__quot_mk_name_exp") rfl
  have hSub : List.Sublist ([lk_quot_mk_name] ++ [lean__quot_mk_name_exp]) lkSfRtCoreEnv_fns := by
    have h := lkQuotAll_sub_rtCoreEnv_lt (List.nil_sublist _) (List.nil_sublist _)
      (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _) hQ
    simpa only [List.nil_append, List.append_nil, List.cons_append] using h
  exact sfL1_has_of_sub_d2 ro hnd (callees := [lk_quot_mk_name]) (f := lean__quot_mk_name_exp)
    hSub (by t_kernel_rfl) (quotCore_wf (by simp [lkQuotCore_fns])) (by t_kernel_rfl)
    (by t_kernel_rfl) (fun _ _ _ _ _ h => h) (fun xs m Q hs =>
      lean__quot_mk_name_exp_safe_wp _ (sfCanonΓL1_has_quot_mk_name ro hnd) xs m Q _ hs)

theorem sfCanonΓL1_has_quot_mk_cinfo_exp_safe (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lean__quot_mk_cinfo_exp" lkQuotMkCinfoExpSafeSpec := by
  have hQ : List.Sublist [lk_quot_mk_cinfo, lean__quot_mk_cinfo_exp] lkQuot_fns :=
    list_sublist_of_filter_eq_lt (fun f =>
      f.name == "lk_quot_mk_cinfo" || f.name == "lean__quot_mk_cinfo_exp") rfl
  have hSub : List.Sublist ([lk_quot_mk_cinfo] ++
      [lean__quot_mk_cinfo_exp]) lkSfRtCoreEnv_fns := by
    have h := lkQuotAll_sub_rtCoreEnv_lt (List.nil_sublist _) (List.nil_sublist _)
      (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _) hQ
    simpa only [List.nil_append, List.append_nil, List.cons_append] using h
  exact sfL1_has_of_sub_d2 ro hnd (callees := [lk_quot_mk_cinfo]) (f := lean__quot_mk_cinfo_exp)
    hSub (by t_kernel_rfl) (quotCore_wf (by simp [lkQuotCore_fns])) (by t_kernel_rfl)
    (by t_kernel_rfl) (fun _ _ _ _ _ h => h) (fun xs m Q hs =>
      lean__quot_mk_cinfo_exp_safe_wp _ (sfCanonΓL1_has_quot_mk_cinfo ro hnd) xs m Q _ hs)

theorem sfCanonΓL1_has_check_eq_type_safe (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lean__check_eq_type" lkLeanCheckEqTypeSafeSpec := by
  have hO : List.Sublist [lk_dec] lkObj_fns :=
    list_sublist_of_filter_eq_lt (·.name == "lk_dec") rfl
  have hL : List.Sublist [lk_list_head] lkLevel_fns :=
    list_sublist_of_filter_eq_lt (·.name == "lk_list_head") rfl
  have hEq : List.Sublist [Core.ExprEq.lk_expr_eqv] Core.ExprEq.lkExprEq_fns :=
    list_sublist_of_filter_eq_lt (·.name == "lk_expr_eqv") rfl
  have hCore : List.Sublist [lk_dec, lk_list_head, Core.ExprEq.lk_expr_eqv] lkCoreFullMod.fns := by
    have h := lkCore_sub_of_parts (List.nil_sublist _) hO (List.nil_sublist _) hL
      (List.nil_sublist _) (List.nil_sublist _) hEq
    simpa only [List.nil_append, List.append_nil, List.cons_append] using h
  have hD : List.Sublist [lk_induct_val_ctors, lk_cinfo_val, lk_cinfo_lparams, lk_cinfo_type,
      lk_list_length, lk_cinfo_is_induct] lkDecl_fns :=
    list_sublist_of_filter_eq_lt (fun f =>
      f.name == "lk_induct_val_ctors" || f.name == "lk_cinfo_val" ||
      f.name == "lk_cinfo_lparams" || f.name == "lk_cinfo_type" ||
      f.name == "lk_list_length" || f.name == "lk_cinfo_is_induct") rfl
  have hRt : List.Sublist [{ lk_sf_env_find_rt_local with name := "lk_env_find_rt" }]
      lkSfEnvLocalRt_fns :=
    list_sublist_of_filter_eq_lt (·.name == "lk_env_find_rt") rfl
  have hQ : List.Sublist [lk_quot_mk_expected_eq_type, lk_quot_mk_expected_eq_refl_type,
      lean__quot_mk_name_exp, lean__check_eq_type] lkQuot_fns :=
    list_sublist_of_filter_eq_lt (fun f =>
      f.name == "lk_quot_mk_expected_eq_type" || f.name == "lk_quot_mk_expected_eq_refl_type" ||
      f.name == "lean__quot_mk_name_exp" || f.name == "lean__check_eq_type") rfl
  have hSub : List.Sublist ([lk_dec, lk_list_head, Core.ExprEq.lk_expr_eqv,
      lk_induct_val_ctors, lk_cinfo_val, lk_cinfo_lparams, lk_cinfo_type, lk_list_length,
      lk_cinfo_is_induct, { lk_sf_env_find_rt_local with name := "lk_env_find_rt" },
      lk_quot_mk_expected_eq_type, lk_quot_mk_expected_eq_refl_type, lean__quot_mk_name_exp] ++
      [lean__check_eq_type]) lkSfRtCoreEnv_fns := by
    have h := lkQuotAll_sub_rtCoreEnv_lt hCore hD (List.nil_sublist _) hRt
      (List.nil_sublist _) hQ
    simpa only [List.nil_append, List.append_nil, List.cons_append] using h
  exact sfL1_has_of_sub_d2 ro hnd
    (callees := [lk_dec, lk_list_head, Core.ExprEq.lk_expr_eqv, lk_induct_val_ctors,
      lk_cinfo_val, lk_cinfo_lparams, lk_cinfo_type, lk_list_length, lk_cinfo_is_induct,
      { lk_sf_env_find_rt_local with name := "lk_env_find_rt" },
      lk_quot_mk_expected_eq_type, lk_quot_mk_expected_eq_refl_type, lean__quot_mk_name_exp])
    (f := lean__check_eq_type) hSub (by t_kernel_rfl) (quotCore_wf (by simp [lkQuotCore_fns]))
    (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ h => h) (fun xs m Q hs =>
      lean__check_eq_type_safe_wp _ (sfCanonΓL1_has_dec_reach ro hnd)
        (sfCanonΓL1_has_list_head ro hnd) (sfCanonΓL1_has_list_length ro hnd)
        (sfCanonΓL1_has_expr_eqv_quotSafe ro hnd) (sfCanonΓL1_has_cinfo_is_induct ro hnd)
        (sfCanonΓL1_has_cinfo_val ro hnd) (sfCanonΓL1_has_cinfo_lparams ro hnd)
        (sfCanonΓL1_has_cinfo_type ro hnd) (sfCanonΓL1_has_induct_val_ctors ro hnd)
        (sfCanonΓL1_has_env_find_rt_local ro hnd) (sfCanonΓL1_has_quot_mk_name_exp_safe ro hnd)
        (sfCanonΓL1_has_quot_mk_expected_eq_type ro hnd)
        (sfCanonΓL1_has_quot_mk_expected_eq_refl_type ro hnd) xs m Q _ hs)

theorem sfCanonΓL1_has_lean_env_add_quot_safe (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lean__env_add_quot" lkLeanEnvAddQuotSafeSpec := by
  have hO : List.Sublist [lk_inc, lk_dec] lkObj_fns :=
    list_sublist_of_filter_eq_lt (fun f => f.name == "lk_inc" || f.name == "lk_dec") rfl
  have hL : List.Sublist [lk_list_cons, lk_level_mk_param] lkLevel_fns :=
    list_sublist_of_filter_eq_lt (fun f =>
      f.name == "lk_list_cons" || f.name == "lk_level_mk_param") rfl
  have hCore : List.Sublist [lk_inc, lk_dec, lk_list_cons, lk_level_mk_param]
      lkCoreFullMod.fns := by
    have h := lkCore_sub_of_parts (List.nil_sublist _) hO (List.nil_sublist _) hL
      (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)
    simpa only [List.nil_append, List.append_nil, List.cons_append] using h
  have hEnv : List.Sublist [lk_env_mark_quot_init,
      { lk_sf_env_is_quot_init with name := "lk_env_is_quot_init" }, lk_env_erase]
      lkSfEnvLocalCore_fns :=
    list_sublist_of_filter_eq_lt (fun f =>
      f.name == "lk_env_mark_quot_init" || f.name == "lk_env_is_quot_init" ||
      f.name == "lk_env_erase") rfl
  have hSc : List.Sublist [lk_env_is_entry_clean, lk_env_mark_quot_clean4]
      lkStd3CleanCache_fns :=
    list_sublist_of_filter_eq_lt (fun f =>
      f.name == "lk_env_is_entry_clean" || f.name == "lk_env_mark_quot_clean4") rfl
  have hQ : List.Sublist [lk_quot_mk_lps_uv, lk_quot_mk_type, lk_quot_mk_mk_type,
      lk_quot_mk_lift_type, lk_quot_mk_ind_type, lean__quot_check_fresh, lean__quot_add_const,
      lean__quot_mk_name_exp, lean__quot_mk_cinfo_exp, lean__check_eq_type,
      lean__env_add_quot] lkQuot_fns :=
    list_sublist_of_filter_eq_lt (fun f =>
      f.name == "lk_quot_mk_lps_uv" || f.name == "lk_quot_mk_type" ||
      f.name == "lk_quot_mk_mk_type" || f.name == "lk_quot_mk_lift_type" ||
      f.name == "lk_quot_mk_ind_type" || f.name == "lean__quot_check_fresh" ||
      f.name == "lean__quot_add_const" || f.name == "lean__quot_mk_name_exp" ||
      f.name == "lean__quot_mk_cinfo_exp" || f.name == "lean__check_eq_type" ||
      f.name == "lean__env_add_quot") rfl
  have hSub : List.Sublist ([lk_inc, lk_dec, lk_list_cons, lk_level_mk_param,
      lk_env_mark_quot_init, { lk_sf_env_is_quot_init with name := "lk_env_is_quot_init" },
      lk_env_erase, lk_env_is_entry_clean, lk_env_mark_quot_clean4, lk_quot_mk_lps_uv,
      lk_quot_mk_type, lk_quot_mk_mk_type, lk_quot_mk_lift_type, lk_quot_mk_ind_type,
      lean__quot_check_fresh, lean__quot_add_const, lean__quot_mk_name_exp,
      lean__quot_mk_cinfo_exp, lean__check_eq_type] ++
      [lean__env_add_quot]) lkSfRtCoreEnv_fns := by
    have h := lkQuotAll_sub_rtCoreEnv_lt hCore (List.nil_sublist _) hEnv
      (List.nil_sublist _) hSc hQ
    simpa only [List.nil_append, List.append_nil, List.cons_append] using h
  exact sfL1_has_of_sub_d2 ro hnd
    (callees := [lk_inc, lk_dec, lk_list_cons, lk_level_mk_param, lk_env_mark_quot_init,
      { lk_sf_env_is_quot_init with name := "lk_env_is_quot_init" }, lk_env_erase,
      lk_env_is_entry_clean, lk_env_mark_quot_clean4, lk_quot_mk_lps_uv, lk_quot_mk_type,
      lk_quot_mk_mk_type, lk_quot_mk_lift_type, lk_quot_mk_ind_type, lean__quot_check_fresh,
      lean__quot_add_const, lean__quot_mk_name_exp, lean__quot_mk_cinfo_exp, lean__check_eq_type])
    (f := lean__env_add_quot) hSub (by t_kernel_rfl) (quotCore_wf (by simp [lkQuotCore_fns]))
    (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ h => h) (fun xs m Q hs =>
      lean__env_add_quot_safe_wp _ (sfCanonΓL1_has_inc ro hnd) (sfCanonΓL1_has_dec_reach ro hnd)
        (sfCanonΓL1_has_list_cons_reach ro hnd) (sfCanonΓL1_has_level_mk_param_reach ro hnd)
        (sfCanonΓL1_has_env_is_quot_init ro hnd) (sfCanonΓL1_has_env_mark_quot_init ro hnd)
        (sfCanonΓL1_has_env_is_entry_clean_q ro hnd) (sfCanonΓL1_has_env_mark_quot_clean4 ro hnd)
        (sfCanonΓL1_has_env_erase_ext ro hnd) (sfCanonΓL1_has_quot_mk_lps_uv ro hnd)
        (sfCanonΓL1_has_quot_mk_type ro hnd) (sfCanonΓL1_has_quot_mk_mk_type ro hnd)
        (sfCanonΓL1_has_quot_mk_lift_type ro hnd) (sfCanonΓL1_has_quot_mk_ind_type ro hnd)
        (sfCanonΓL1_has_quot_check_fresh_safe ro hnd) (sfCanonΓL1_has_quot_add_const_safe ro hnd)
        (sfCanonΓL1_has_quot_mk_name_exp_safe ro hnd)
        (sfCanonΓL1_has_quot_mk_cinfo_exp_safe ro hnd)
        (sfCanonΓL1_has_check_eq_type_safe ro hnd) xs m Q _ hs)

/-- Lifts real compiled `lk_env_add_quot` (`lkEnvAddQuotSafeSpec`) directly into
`sfCanonΓL1 lkSfRtLiveMod ro` (`0` mocks, `0` `Env.override`), closing the `lk_env_add_quot`
obligation of `SfAddDeclLeafUpdQuotSlot` / `SfSafeSnapLeaf2Slot`! -/
theorem sfCanonΓL1_has_env_add_quot_safe (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_env_add_quot" lkEnvAddQuotSafeSpec := by
  have hQ : List.Sublist [lean__env_add_quot, lk_env_add_quot] lkQuot_fns :=
    list_sublist_of_filter_eq_lt (fun f =>
      f.name == "lean__env_add_quot" || f.name == "lk_env_add_quot") rfl
  have hSub : List.Sublist ([lean__env_add_quot] ++ [lk_env_add_quot]) lkSfRtCoreEnv_fns := by
    have h := lkQuotAll_sub_rtCoreEnv_lt (List.nil_sublist _) (List.nil_sublist _)
      (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _) hQ
    simpa only [List.nil_append, List.append_nil, List.cons_append] using h
  exact sfL1_has_of_sub_d2 ro hnd (callees := [lean__env_add_quot]) (f := lk_env_add_quot)
    hSub (by t_kernel_rfl) (quotCore_wf (by simp [lkQuotCore_fns])) (by t_kernel_rfl)
    (by t_kernel_rfl) (fun _ _ _ _ _ h => h) (fun xs m Q hs =>
      lk_env_add_quot_safe_wp _ (sfCanonΓL1_has_lean_env_add_quot_safe ro hnd) xs m Q _ hs)

end

/-! ## 6. Direct `#assert_std3` Guard on 100% of Public Declarations -/

#assert_std3 lkEnvAddQuotSafeSpec
#assert_std3 lkEnvAddQuotSafeSpec_mono
#assert_std3 lkEnvAddQuotSafeSpec_hQuotSafe
#assert_std3 lkLeanEnvAddQuotSafeSpec
#assert_std3 lkQuotCheckFreshSafeSpec
#assert_std3 lkQuotAddConstSafeSpec
#assert_std3 lkQuotMkNameExpSafeSpec
#assert_std3 lkQuotMkCinfoExpSafeSpec
#assert_std3 lkLeanCheckEqTypeSafeSpec
#assert_std3 lean__quot_check_fresh_safe_wp
#assert_std3 lean__quot_add_const_safe_wp
#assert_std3 lean__quot_mk_name_exp_safe_wp
#assert_std3 lean__quot_mk_cinfo_exp_safe_wp
#assert_std3 lean__check_eq_type_safe_wp
#assert_std3 lean__env_add_quot_safe_wp
#assert_std3 lk_env_add_quot_safe_wp
#assert_std3 sfCanonΓL1_has_quot_check_fresh_safe
#assert_std3 sfCanonΓL1_has_quot_add_const_safe
#assert_std3 sfCanonΓL1_has_quot_mk_name_exp_safe
#assert_std3 sfCanonΓL1_has_quot_mk_cinfo_exp_safe
#assert_std3 sfCanonΓL1_has_check_eq_type_safe
#assert_std3 sfCanonΓL1_has_lean_env_add_quot_safe
#assert_std3 sfCanonΓL1_has_env_add_quot_safe

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafQuotSafeCore
