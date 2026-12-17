/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState2
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic3
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Concrete `LkLiveHeapInv` Bridges & CIC Lemmas for `DefEq` Delta/Post-Delta WPs (`Base`)

Architecture-free (`0` ISA imports, `0` `sorry`, `0` `axiom`, `0` `unsafe`, `0` `maxHeartbeats`,
`<= std3`, `#assert_std3` on 100% of public declarations) foundation for
`SingleFile/UnivTcDefEqDeltaWp.lean`:

1. **Pure CIC Soundness Lemmas**:
   - `VExpr.ConstsOk`, `VEnv.DefEqConstsOk`, `VEnv.IsDefEq.constsOk`, and
     `const_inv_of_defEqConstsOk` (constant-existence & arity inversion directly from `VEnv`),
   - `TcDeltaCicMeta` (textbook `defeq_cast_expr`, `const_inv`, and `TrProj` congruence),
   - `trExprS_foldl_app_const`, `fvar_after_delta_isDefEq`, and `const_after_delta_isDefEq`.
2. **Concrete `SingleFile/UnivHeapDen.lean` (`LkLiveHeapInv`) -> Compiled-Spec Bridges**:
   - `LiveLevelsIn` (`liveLevelsIn_mono_on`, `liveLevelsIn_mono`, `liveLevelsIn_func`),
     `LkHeapMpzWf`, and `array64_getElem_upCell64`,
   - Direct bridges from `LkLiveHeapInv rt H m` + `Live*In H` to `UpNatAt`, `lkStringMemAt`,
     `UpNameAt`, `lkNameEqSpec`, `lkNatBeqRoSpec`, `lkObjTagSpec`, `lkCtorGetSpec`
     (`.const`, `.fvar`, `.proj`), `lkAppSpineMem` / `lkExprGetAppFnSpec`,
     `lkListChainAt`, `lkCinfoCValFieldSpec 0`, `lkCinfoHintsSpec`, `lkCinfoHasValueSpec`,
     `lkCinfoNumLParamsSpec`, `lkRhCompareSpec`, `lkRhIsTagSpec 2#32`,
     `lkTcLevelListEquivSpec`, and `lkTcIsDeltaSpec`!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase

open Std.ExtHashMap LeanQbe.T LeanQbe.T.Rep
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevelCtors
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgReplace
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.ProofsDecl
open LeanQbe.T.Examples.LeanKernel.Env.ProofsUpstreamBase
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState2
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic3
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcDefEqDeltaWpBase leaked arch imports: {arch.toList}"

public section

/-! ## 1. Pure CIC Soundness Lemmas (`ConstsOk`, `TcDeltaCicMeta`, `const`/`fvar`/`app`) -/

/-- Every `.const c ls` occurring inside a pure `VExpr` is declared in `env` with matching
universe-parameter arity `ls.length = ci.uvars`. -/
@[expose] def vExprConstsOk (env : SpecVEnv) : VExpr → Prop
  | .bvar _ | .sort _ => True
  | .const c ls => ∃ ci, env.constants c = some ci ∧ ls.length = ci.uvars
  | .app f a => vExprConstsOk env f ∧ vExprConstsOk env a
  | .lam A b => vExprConstsOk env A ∧ vExprConstsOk env b
  | .forallE A B => vExprConstsOk env A ∧ vExprConstsOk env B

/-- Every extra definitional equality rule in `env` has constant-well-formed LHS and RHS. -/
@[expose] def vEnvDefEqConstsOk (env : SpecVEnv) : Prop :=
  ∀ df, env.defeqs df → vExprConstsOk env df.lhs ∧ vExprConstsOk env df.rhs

theorem vExprConstsOk_liftN {env : SpecVEnv} {e : VExpr} (h : vExprConstsOk env e) (n k : Nat) :
    vExprConstsOk env (e.liftN n k) := by
  induction e generalizing k with
  | bvar i => dsimp only [VExpr.liftN]; split <;> trivial
  | sort _ => trivial
  | const _ _ => exact h
  | app _ _ ihf iha => exact ⟨ihf h.1 k, iha h.2 k⟩
  | lam _ _ ihA ihb => exact ⟨ihA h.1 k, ihb h.2 (k + 1)⟩
  | forallE _ _ ihA ihB => exact ⟨ihA h.1 k, ihB h.2 (k + 1)⟩

theorem vExprConstsOk_inst {env : SpecVEnv} {e a : VExpr}
    (he : vExprConstsOk env e) (ha : vExprConstsOk env a) (k : Nat) :
    vExprConstsOk env (e.inst a k) := by
  induction e generalizing k with
  | bvar i =>
    dsimp only [VExpr.inst]
    split
    · trivial
    · split
      · exact vExprConstsOk_liftN ha k 0
      · trivial
  | sort _ => trivial
  | const _ _ => exact he
  | app _ _ ihf iha => exact ⟨ihf he.1 k, iha he.2 k⟩
  | lam _ _ ihA ihb => exact ⟨ihA he.1 k, ihb he.2 (k + 1)⟩
  | forallE _ _ ihA ihB => exact ⟨ihA he.1 k, ihB he.2 (k + 1)⟩

theorem vExprConstsOk_instL {env : SpecVEnv} {e : VExpr} (h : vExprConstsOk env e)
    (ls : List VLevel) : vExprConstsOk env (e.instL ls) := by
  induction e with
  | bvar _ | sort _ => trivial
  | const c us =>
    obtain ⟨ci, hc, hl⟩ := h
    exact ⟨ci, hc, by simp [hl]⟩
  | app _ _ ihf iha => exact ⟨ihf h.1, iha h.2⟩
  | lam _ _ ihA ihb => exact ⟨ihA h.1, ihb h.2⟩
  | forallE _ _ ihA ihB => exact ⟨ihA h.1, ihB h.2⟩

/-- Every term appearing in a `VEnv.IsDefEq` derivation under `vEnvDefEqConstsOk env` has
well-formed constants (`vExprConstsOk env`). -/
theorem isDefEq_constsOk {env : SpecVEnv} {U : Nat} {Γ : List VExpr} {e1 e2 A : VExpr}
    (hdef : vEnvDefEqConstsOk env) (h : env.IsDefEq U Γ e1 e2 A) :
    vExprConstsOk env e1 ∧ vExprConstsOk env e2 := by
  induction h with
  | bvar _ | sortDF _ _ _ => exact ⟨trivial, trivial⟩
  | symm _ ih => exact ⟨ih.2, ih.1⟩
  | trans _ _ ih1 ih2 => exact ⟨ih1.1, ih2.2⟩
  | constDF hc hl1 hl2 _ _ _ => exact ⟨⟨_, hc, hl1⟩, ⟨_, hc, hl2⟩⟩
  | appDF _ _ ihf iha => exact ⟨⟨ihf.1, iha.1⟩, ⟨ihf.2, iha.2⟩⟩
  | lamDF _ _ ihA ihb => exact ⟨⟨ihA.1, ihb.1⟩, ⟨ihA.2, ihb.2⟩⟩
  | forallEDF _ _ ihA ihB => exact ⟨⟨ihA.1, ihB.1⟩, ⟨ihA.2, ihB.2⟩⟩
  | defeq _ _ _ ihe => exact ihe
  | beta _ _ _ ihA ihb iha =>
    exact ⟨⟨⟨ihA.1, ihb.1⟩, iha.1⟩, vExprConstsOk_inst ihb.1 iha.1 0⟩
  | eta _ _ ihf ihA => exact ⟨⟨ihA.1, ⟨vExprConstsOk_liftN ihf.1 1 0, trivial⟩⟩, ihf.1⟩
  | proofIrrel _ _ _ _ ih1 ih2 => exact ⟨ih1.1, ih2.1⟩
  | extra hdf _ _ =>
    obtain ⟨hl, hr⟩ := hdef _ hdf
    exact ⟨vExprConstsOk_instL hl _, vExprConstsOk_instL hr _⟩

theorem const_inv_of_defEqConstsOk {env : SpecVEnv} (hdef : vEnvDefEqConstsOk env)
    {U : Nat} {Γ : List VExpr} {c : VName} {ls : List VLevel} {A : VExpr}
    (h : env.HasType U Γ (.const c ls) A) :
    ∃ ci, env.constants c = some ci ∧ ls.length = ci.uvars :=
  (isDefEq_constsOk hdef h).1

/-- Textbook declarative CIC metatheory boundary needed by the `DefEq` delta & post-delta proofs
(`const_after_delta_ok`, `lazy_delta_step_realizes`, `lazy_delta_proj_realizes`):
1. `defeq_cast_expr`: `CtxWF`-guarded type conversion of definitional equality (implied by typing
   uniqueness, identical to `TcEnvMeta.of_type_uniq`),
2. `const_inv`: constant-declaration & universe-arity inversion for well-typed `.const c ls`
   (discharged directly from `VEnv.DefEqConstsOk env` via `const_inv_of_defEqConstsOk`!),
3. `proj_congr`: definitional-equality congruence for `TrProj` on equivalent projected structs. -/
structure TcDeltaCicMeta (env : SpecVEnv) (lkenv : LkEnv) : Prop where
  defeq_cast_expr : ∀ {U Γ e1 e2 T1 T2},
    env.CtxWF U Γ →
    env.IsDefEq U Γ e1 e2 T1 →
    env.HasType U Γ e1 T2 →
    env.IsDefEq U Γ e1 e2 T2
  const_inv : ∀ {U Γ c ls A},
    env.CtxWF U Γ →
    env.HasType U Γ (.const c ls) A →
    ∃ ci, env.constants c = some ci ∧ ls.length = ci.uvars
  proj_congr : ∀ {U Γ snN idxN te' se' teTy seTy tN' sN' tProjTy sProjTy A},
    env.CtxWF U Γ →
    TrProj env lkenv U Γ snN idxN te' teTy tN' tProjTy →
    TrProj env lkenv U Γ snN idxN se' seTy sN' sProjTy →
    env.IsDefEq U Γ te' se' teTy →
    env.HasType U Γ tN' A →
    env.IsDefEq U Γ tN' sN' A

/-- Construct `TcDeltaCicMeta` from standard `CtxWF`-guarded typing uniqueness,
`VEnv.DefEqConstsOk`, and `TrProj` congruence. -/
theorem TcDeltaCicMeta.of_type_uniq_and_defEqConstsOk {env : SpecVEnv} {lkenv : LkEnv}
    (hdef : vEnvDefEqConstsOk env)
    (huniq : ∀ {U Γ e T1 T2}, env.CtxWF U Γ →
      env.HasType U Γ e T1 → env.HasType U Γ e T2 → ∃ u, env.IsDefEq U Γ T1 T2 (.sort u))
    (hproj : ∀ {U Γ snN idxN te' se' teTy seTy tN' sN' tProjTy sProjTy A},
      env.CtxWF U Γ →
      TrProj env lkenv U Γ snN idxN te' teTy tN' tProjTy →
      TrProj env lkenv U Γ snN idxN se' seTy sN' sProjTy →
      env.IsDefEq U Γ te' se' teTy →
      env.HasType U Γ tN' A →
      env.IsDefEq U Γ tN' sN' A) :
    TcDeltaCicMeta env lkenv where
  defeq_cast_expr := fun hwf hd ht => let ⟨_, hT⟩ := huniq hwf hd.refl_l ht; .defeq hT hd
  const_inv := fun _ ht => const_inv_of_defEqConstsOk hdef ht
  proj_congr := fun hwf hpt hps heq ht => hproj hwf hpt hps heq ht

theorem trExprS_foldl_app_head {env : SpecVEnv} {lkenv : LkEnv} {lps : List LkName}
    {Δ : VLCtx} :
    ∀ {args : List LkExpr} {hd : LkExpr} {v : VExpr},
      TrExprS env lkenv lps Δ (args.foldl .app hd) v →
      ∃ hd', TrExprS env lkenv lps Δ hd hd'
  | [], _, v, h => ⟨v, h⟩
  | a :: rest, hd, _, h => by
    obtain ⟨fa', hfa'⟩ := trExprS_foldl_app_head (args := rest) (hd := .app hd a) h
    cases hfa' with
    | app hhd _ => exact ⟨_, hhd⟩

theorem trExprS_foldl_app_const {env : SpecVEnv} {lkenv : LkEnv} {lps : List LkName}
    {Δ : VLCtx} {nm : LkName} {ls : List LkLevel} {args : List LkExpr} {v : VExpr}
    (h : TrExprS env lkenv lps Δ (args.foldl .app (.const nm ls)) v) :
    ∃ us, lkLevelsToVLevels lps ls = some us := by
  obtain ⟨hd', hhd'⟩ := trExprS_foldl_app_head h
  cases hhd' with
  | const hus => exact ⟨_, hus⟩

theorem fvar_after_delta_isDefEq {env : SpecVEnv} {lkenv : LkEnv} {lps : List LkName}
    {Δ : VLCtx} {id : LkName} {tN' sN' A : VExpr}
    (htrT : TrExprS env lkenv lps Δ (.fvar id) tN')
    (htrS : TrExprS env lkenv lps Δ (.fvar id) sN')
    (htT : env.HasType lps.length Δ.toVCtx tN' A) :
    env.IsDefEq lps.length Δ.toVCtx tN' sN' A := by
  cases htrT with
  | fvar h1 =>
    cases htrS with
    | fvar h2 =>
      rw [h1] at h2
      cases Option.some.inj h2
      exact htT

theorem const_after_delta_isDefEq {env : SpecVEnv} {lkenv : LkEnv} {lps : List LkName}
    {Δ : VLCtx} {nm : LkName} {l1 l2 : List LkLevel} {tN' sN' A : VExpr}
    (hdm : TcDeltaCicMeta env lkenv) (hwf : env.CtxWF lps.length Δ.toVCtx)
    (htrT : TrExprS env lkenv lps Δ (.const nm l1) tN')
    (htrS : TrExprS env lkenv lps Δ (.const nm l2) sN')
    (htT : env.HasType lps.length Δ.toVCtx tN' A)
    (hLeq : ∀ us1 us2, lkLevelsToVLevels lps l1 = some us1 →
      lkLevelsToVLevels lps l2 = some us2 → VLevel.ListEquiv us1 us2) :
    env.IsDefEq lps.length Δ.toVCtx tN' sN' A := by
  cases htrT with
  | const hu1 =>
    cases htrS with
    | const hu2 =>
      have heq := hLeq _ _ hu1 hu2
      obtain ⟨ci, hc, hl1⟩ := hdm.const_inv hwf htT
      have hl2 : _ = ci.uvars := (VLevel.listEquiv_length heq).symm.trans hl1
      have hDF := VEnv.IsDefEq.constDF (Γ := Δ.toVCtx) hc hl1 hl2
        (lkLevelsToVLevels_wf hu1).2 (lkLevelsToVLevels_wf hu2).2 heq
      exact hdm.defeq_cast_expr hwf hDF htT

/-! ## 2. Tracked `LkHeapMap` Level Lists & Low-Level `LkLiveHeapInv` Cell Extractors -/

/-- Tracked live-heap denotation of `List LkLevel` inside `H : LkHeapMap`. -/
@[expose] def LiveLevelsIn (H : LkHeapMap) (p : BitVec 64) (ls : List LkLevel) : Prop :=
  LkListRealizes H LkPersistMap.empty (LkLevel.Realizes H LkPersistMap.empty) ls p

/-- Non-negative `int32_t mp_size` bound (`limbs.length < 2^31`) for live `mpz` objects in `H`. -/
@[expose] def LkHeapMpzWf (H : LkHeapMap) : Prop :=
  ∀ p o mpAlloc mpSize mpD limbs limbCap,
    H p = some o → o.pay = .mpz mpAlloc mpSize mpD limbs limbCap → limbs.length < 2 ^ 31

theorem liveLevelsIn_mono_on {S : BitVec 64 → Prop} {H H' : LkHeapMap}
    (hm : LkHeapLeOn S H H') (hcl : HeapClosed H S) {p : BitVec 64} (hS : S p)
    {ls : List LkLevel} (h : LiveLevelsIn H p ls) : LiveLevelsIn H' p ls :=
  lkListRealizes_monoOn hm.to_lkHeapMonoOn hcl
    (fun _ _ hSq => liveLevelIn_mono_on hm hcl hSq) hS h

theorem liveLevelsIn_mono {H H' : LkHeapMap} (hm : H ⊆_heap H') {p : BitVec 64}
    {ls : List LkLevel} (h : LiveLevelsIn H p ls) : LiveLevelsIn H' p ls :=
  liveLevelsIn_mono_on hm (heapClosed_true H) trivial h

theorem liveLevelsIn_func {H : LkHeapMap} (hwf : LkHeapWf H) {p : BitVec 64}
    {a b : List LkLevel} (ha : LiveLevelsIn H p a) (hb : LiveLevelsIn H p b) : a = b :=
  lkListRealizes_det (R := LkLevel.Realizes H LkPersistMap.empty) (lkHeapWf_twoZoneWf hwf)
    (fun _ _ _ h1 h2 => lkLevel_realizes_det (lkHeapWf_twoZoneWf hwf) h1 h2) ha hb

theorem array64_getElem_upCell64 :
    ∀ {xs : List (BitVec 64)} {base : BitVec 64} {F : Mem 64 → Prop} {m : Mem 64},
      (array64 base xs ⋆ F) m →
      ∀ (i : Nat) (hi : i < xs.length),
        UpCell64 m (base + BitVec.ofNat 64 (i * 8)) xs[i]
  | [], _, _, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | x :: xs, base, F, m, hm, 0, _ => by
    rw [array64_cons, sep_assoc] at hm
    have h0 : UpCell64 m base x := ⟨array64 (base + 8#64) xs ⋆ F, hm⟩
    simpa only [Nat.zero_mul, BitVec.add_zero, List.getElem_cons_zero] using h0
  | x :: xs, base, F, m, hm, i + 1, hi => by
    rw [array64_cons, sep_assoc, sep_comm (cell64 base x), sep_assoc] at hm
    have ih := array64_getElem_upCell64 (xs := xs) (base := base + 8#64)
      (F := F ⋆ cell64 base x) hm i (Nat.lt_of_succ_lt_succ hi)
    have haddr : base + 8#64 + BitVec.ofNat 64 (i * 8) =
        base + BitVec.ofNat 64 ((i + 1) * 8) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 1
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega
    simpa [haddr] using ih

private theorem liveHeap_obj_wf {rt : BitVec 64} {H : LkHeapMap} {p : BitVec 64} {o : LkHeapObj}
    {m : Mem 64} (hinv : LkLiveHeapInv rt H m) (ho : H p = some o) :
    p ≠ 0#64 ∧ isTaggedScalar p = false ∧ o.pay.Wf o.hdr o.cap ∧
    ∃ F, (o.atPtr p ⋆ F) m := by
  obtain ⟨F, hsep⟩ := lkLiveHeapInv_obj_sep hinv ho
  rcases hinv with ⟨_, hs⟩
  obtain ⟨_, _, _, _, ⟨_, _, _, _, _, _, hwf, _⟩, _⟩ := sep_iff.mp hs
  have w := hwf p o ho
  exact ⟨w.1, w.2.1, w.2.2.2.2.2.1, F, hsep⟩

private theorem liveCtor_extract {rt : BitVec 64} {H : LkHeapMap} {p : BitVec 64}
    {tag : Nat} {objs : List (BitVec 64)} {sc : List UInt8} {m : Mem 64}
    (hinv : LkLiveHeapInv rt H m)
    (hc : LkTwoZoneCtor H LkPersistMap.empty p tag objs sc) :
    p ≠ 0#64 ∧ isTaggedScalar p = false ∧
    ∃ (o : LkHeapObj) (F : Mem 64 → Prop),
      H p = some o ∧ o.hdr.tag.toNat = tag ∧ o.hdr.other.toNat = objs.length ∧
      o.pay = .ctor objs sc ∧ o.pay.Wf o.hdr o.cap ∧
      (LeanObjHdr.bytesRep.atPtr p o.hdr ⋆ array64 (p + 8#64) objs ⋆
       bytes (p + BitVec.ofNat 64 (8 + objs.length * 8)) sc ⋆ F) m := by
  rcases hc with ⟨hp0, hns, ⟨o, ho, htag, hoth, hpay⟩ | ⟨_, hpers, _⟩⟩
  · obtain ⟨_, _, hwf, F, hobj⟩ := liveHeap_obj_wf hinv ho
    dsimp only [LkHeapObj.atPtr] at hobj
    rw [hpay] at hobj
    dsimp only [LkObjPayload.atPtr] at hobj
    refine ⟨hp0, hns, o, region (p + BitVec.ofNat 64 (8 + objs.length * 8 + sc.length))
        (o.cap - (8 + objs.length * 8 + sc.length)) ⋆ F, ho, htag, hoth, hpay, hwf, ?_⟩
    fperm hobj
  · cases hpers

theorem liveCtor_upHdrAt {rt : BitVec 64} {H : LkHeapMap} {p : BitVec 64}
    {tag : Nat} {objs : List (BitVec 64)} {sc : List UInt8} {m : Mem 64}
    (hinv : LkLiveHeapInv rt H m)
    (hc : LkTwoZoneCtor H LkPersistMap.empty p tag objs sc) :
    p ≠ 0#64 ∧ isTaggedScalar p = false ∧
    ∃ hdr : LeanObjHdr, hdr.tag.toNat = tag ∧ UpHdrAt m p hdr := by
  obtain ⟨hp0, hns, o, F, _, htag, _, _, _, hm⟩ := liveCtor_extract hinv hc
  rw [sep_assoc, sep_assoc] at hm
  exact ⟨hp0, hns, o.hdr, htag, _, hm⟩

theorem liveCtor_upField {rt : BitVec 64} {H : LkHeapMap} {p : BitVec 64}
    {tag : Nat} {objs : List (BitVec 64)} {sc : List UInt8} {m : Mem 64}
    (hinv : LkLiveHeapInv rt H m)
    (hc : LkTwoZoneCtor H LkPersistMap.empty p tag objs sc)
    {i : Nat} (hi : i < objs.length) :
    UpCell64 m (p + BitVec.ofNat 64 (8 + i * 8)) objs[i] := by
  obtain ⟨_, _, o, F, _, _, _, _, _, hm⟩ := liveCtor_extract hinv hc
  have hm' : (array64 (p + 8#64) objs ⋆
      (LeanObjHdr.bytesRep.atPtr p o.hdr ⋆
       bytes (p + BitVec.ofNat 64 (8 + objs.length * 8)) sc ⋆ F)) m := by
    fperm hm
  have hc' := array64_getElem_upCell64 hm' i hi
  have haddr : p + 8#64 + BitVec.ofNat 64 (i * 8) = p + BitVec.ofNat 64 (8 + i * 8) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  simpa only [haddr] using hc'

theorem liveCtor_ctorGetSpec {rt : BitVec 64} {H : LkHeapMap} {p : BitVec 64}
    {tag : Nat} {objs : List (BitVec 64)} {sc : List UInt8} {m : Mem 64}
    (hinv : LkLiveHeapInv rt H m)
    (hc : LkTwoZoneCtor H LkPersistMap.empty p tag objs sc)
    {i : Nat} (hi : i < objs.length) (hi32 : i < 2 ^ 32)
    {Q : Post [i64]} {X : XPost} (hQ : Q (objs[i], ()) m) :
    lkCtorGetSpec (p, BitVec.ofNat 32 i, ()) m Q X := by
  obtain ⟨R, hR⟩ := liveCtor_upField hinv hc hi
  have hmul : i * 8 < 2 ^ 64 := by omega
  have hoff : p + 8#64 + ((BitVec.ofNat 32 i).setWidth 64 <<< 3) =
      p + BitVec.ofNat 64 (8 + i * 8) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi32,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.shiftLeft_eq, show 2 ^ 3 = 8 from rfl,
      Nat.mod_eq_of_lt (by omega : 8 < 2 ^ 64), Nat.mod_eq_of_lt hmul]
  exact ⟨objs[i], R, by rwa [hoff], hQ⟩

theorem liveCtor_upScalar64 {rt : BitVec 64} {H : LkHeapMap} {p : BitVec 64}
    {tag : Nat} {objs : List (BitVec 64)} {w : BitVec 64} {m : Mem 64}
    (hinv : LkLiveHeapInv rt H m)
    (hc : LkTwoZoneCtor H LkPersistMap.empty p tag objs (scalarToBytes i64 w)) :
    UpCell64 m (p + BitVec.ofNat 64 (8 + objs.length * 8)) w := by
  obtain ⟨_, _, o, F, _, _, _, _, _, hm⟩ := liveCtor_extract hinv hc
  change (LeanObjHdr.bytesRep.atPtr p o.hdr ⋆ array64 (p + 8#64) objs ⋆
    cell64 (p + BitVec.ofNat 64 (8 + objs.length * 8)) w ⋆ F) m at hm
  exact ⟨LeanObjHdr.bytesRep.atPtr p o.hdr ⋆ array64 (p + 8#64) objs ⋆ F, by fperm hm⟩

theorem liveCtor_upScalar32 {rt : BitVec 64} {H : LkHeapMap} {p : BitVec 64}
    {tag : Nat} {v : BitVec 32} {m : Mem 64}
    (hinv : LkLiveHeapInv rt H m)
    (hc : LkTwoZoneCtor H LkPersistMap.empty p tag [] (scalarToBytes i32 v)) :
    ∃ (hdr : LeanObjHdr) (F : Mem 64 → Prop),
      hdr.tag.toNat = tag ∧ (LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell (t := i32) (p + 8#64) v ⋆ F) m
    := by
  obtain ⟨_, _, o, F, _, htag, _, _, _, hm⟩ := liveCtor_extract hinv hc
  simp only [List.length_nil, Nat.zero_mul, Nat.add_zero, array64_nil] at hm
  change (LeanObjHdr.bytesRep.atPtr p o.hdr ⋆ emp ⋆ cell (t := i32) (p + 8#64) v ⋆ F) m at hm
  have hm' : (emp ⋆ (LeanObjHdr.bytesRep.atPtr p o.hdr ⋆
      cell (t := i32) (p + 8#64) v ⋆ F)) m := by fperm hm
  rw [emp_sep] at hm'
  exact ⟨o.hdr, F, htag, hm'⟩

/-! ## 3. Concrete `LkLiveHeapInv` -> `UpNatAt`, `lkStringMemAt`, `UpNameAt`, & Specs -/

/-- Exact bridge from `LiveNatIn H p n` + `LkLiveHeapInv rt H m` to read-only `UpNatAt m p n`. -/
theorem liveNatIn_upNatAt {rt : BitVec 64} {H : LkHeapMap} {p : BitVec 64} {n : Nat} {m : Mem 64}
    (hinv : LkLiveHeapInv rt H m) (hmpz : LkHeapMpzWf H) (h : LiveNatIn H p n) :
    UpNatAt m p n := by
  rcases h with hden | ⟨_, _, _, _, hpers, _⟩
  · unfold UpNatAt
    rcases hden with ⟨hle, hp⟩ | ⟨hgt, o, a, s, mpD, limbs, lcap, ho, _, hpay, hd0, hsz,
        hpos, htop, hval⟩
    · rw [ite_eq_left hle]; exact hp
    · rw [ite_eq_right (by omega : ¬ n ≤ lkMaxSmallNat)]
      obtain ⟨hp0, hns, _, F, hobj⟩ := liveHeap_obj_wf hinv ho
      have hlt31 : limbs.length < 2 ^ 31 := hmpz p o a s mpD limbs lcap ho hpay
      have hsEq : s = BitVec.ofNat 32 limbs.length :=
        BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hsz)
      dsimp only [LkHeapObj.atPtr] at hobj
      rw [hpay] at hobj
      dsimp only [LkObjPayload.atPtr] at hobj
      rw [ite_eq_right hd0] at hobj
      have hszCell : UpCell32 m (p + 12#64) (BitVec.ofNat 32 limbs.length) := by
        rw [hsEq] at hobj
        exact ⟨LeanObjHdr.bytesRep.atPtr p o.hdr ⋆ cell (t := i32) (p + 8#64) a ⋆
          cell64 (p + 16#64) mpD ⋆ region (p + 24#64) (o.cap - 24) ⋆
          array64 mpD limbs ⋆
          region (mpD + BitVec.ofNat 64 (limbs.length * 8)) (lcap - limbs.length * 8) ⋆ F,
          by fperm hobj⟩
      have hmpDCell : UpCell64 m (p + 16#64) mpD :=
        ⟨LeanObjHdr.bytesRep.atPtr p o.hdr ⋆ cell (t := i32) (p + 8#64) a ⋆
          cell (t := i32) (p + 12#64) s ⋆ region (p + 24#64) (o.cap - 24) ⋆
          array64 mpD limbs ⋆
          region (mpD + BitVec.ofNat 64 (limbs.length * 8)) (lcap - limbs.length * 8) ⋆ F,
          by fperm hobj⟩
      have hRa : (array64 mpD limbs ⋆
          (LeanObjHdr.bytesRep.atPtr p o.hdr ⋆ cell (t := i32) (p + 8#64) a ⋆
           cell (t := i32) (p + 12#64) s ⋆ cell64 (p + 16#64) mpD ⋆
           region (p + 24#64) (o.cap - 24) ⋆
           region (mpD + BitVec.ofNat 64 (limbs.length * 8)) (lcap - limbs.length * 8) ⋆ F)) m := by
        fperm hobj
      exact ⟨hp0, hns, limbs, mpD, hpos, hlt31, htop, hval, hszCell, hmpDCell,
        array64_getElem_upCell64 hRa⟩
  · cases hpers

/-- Exact bridge from `LiveStrIn H p bs` + `LkLiveHeapInv rt H m` to `lkStringMemAt p bs m`. -/
theorem liveStrIn_lkStringMemAt {rt : BitVec 64} {H : LkHeapMap} {p : BitVec 64}
    {bs : List UInt8} {m : Mem 64}
    (hinv : LkLiveHeapInv rt H m) (h : LiveStrIn H p bs) :
    lkStringMemAt p bs m := by
  rcases h with ⟨_, _, hlt, ⟨o, sz, ac, ul, ho, _, hpay, hsz⟩ | ⟨_, _, _, _, hpers, _⟩⟩
  · subst hsz
    obtain ⟨_, _, _, F, hobj⟩ := liveHeap_obj_wf hinv ho
    dsimp only [LkHeapObj.atPtr] at hobj
    rw [hpay] at hobj
    dsimp only [LkObjPayload.atPtr] at hobj
    have hfit : bs.length + [0].length ≤ 2 ^ 64 := by simp; omega
    have hsp : bytes (p + 32#64) (bs ++ [0]) =
        (bytes (p + 32#64) bs ⋆ bytes (p + 32#64 + BitVec.ofNat 64 bs.length) [0]) :=
      eq_append_At (p + 32#64) bs [0] hfit
    rw [hsp] at hobj
    refine ⟨hlt, (LeanObjHdr.bytesRep.atPtr p o.hdr ⋆ cell64 (p + 16#64) (BitVec.ofNat 64 ac) ⋆
      cell64 (p + 24#64) (BitVec.ofNat 64 ul) ⋆
      bytes (p + 32#64 + BitVec.ofNat 64 bs.length) [0] ⋆
      region (p + BitVec.ofNat 64 (32 + (bs ++ [0]).length))
        (o.cap - (32 + (bs ++ [0]).length)) ⋆ F), ?_⟩
    fperm hobj
  · cases hpers

/-- Exact bridge from `LiveNameIn H p nm` + `LkLiveHeapInv rt H m` to read-only `UpNameAt m p nm`.
-/
theorem liveNameIn_upNameAt {rt : BitVec 64} {H : LkHeapMap} {m : Mem 64}
    (hinv : LkLiveHeapInv rt H m) (hmpz : LkHeapMpzWf H) :
    ∀ {p : BitVec 64} {nm : LkName}, LiveNameIn H p nm → UpNameAt m p nm
  | p, .anonymous, h => h
  | p, .str pre bs, h => by
    rcases h with ⟨pp, sp, hc, hpre, hstr⟩
    obtain ⟨hp0, hns, hdr, htag, hhdr⟩ := liveCtor_upHdrAt hinv hc
    have htag8 : hdr.tag = 1#8 := BitVec.eq_of_toNat_eq htag
    have hpp := liveCtor_upField hinv hc (i := 0) (by simp)
    have hsp := liveCtor_upField hinv hc (i := 1) (by simp)
    have hh := liveCtor_upScalar64 hinv hc
    refine ⟨hp0, hns, ⟨hdr, htag8, hhdr⟩, pp, sp, hpp, hsp, hh,
      liveNameIn_upNameAt hinv hmpz hpre, liveStrIn_lkStringMemAt hinv hstr⟩
  | p, .num pre n, h => by
    rcases h with ⟨pp, np, hc, hpre, hnat⟩
    obtain ⟨hp0, hns, hdr, htag, hhdr⟩ := liveCtor_upHdrAt hinv hc
    have htag8 : hdr.tag = 2#8 := BitVec.eq_of_toNat_eq htag
    have hpp := liveCtor_upField hinv hc (i := 0) (by simp)
    have hnp := liveCtor_upField hinv hc (i := 1) (by simp)
    have hh := liveCtor_upScalar64 hinv hc
    refine ⟨hp0, hns, ⟨hdr, htag8, hhdr⟩, pp, np, hpp, hnp, hh,
      liveNameIn_upNameAt hinv hmpz hpre, liveNatIn_upNatAt hinv hmpz hnat⟩

theorem liveNameIn_lkNameEqSpec {rt : BitVec 64} {H : LkHeapMap} {m : Mem 64}
    {pool p1 p2 : BitVec 64} {n1 n2 : LkName} {Q : Post [i32]} {X : XPost}
    (hinv : LkLiveHeapInv rt H m) (hmpz : LkHeapMpzWf H)
    (h1 : LiveNameIn H p1 n1) (h2 : LiveNameIn H p2 n2)
    (hQ : Q (if n1 = n2 then 1#32 else 0#32, ()) m) :
    Env.ProofsUpstreamBase.lkNameEqSpec (pool, p1, p2, ()) m Q X :=
  ⟨n1, n2, liveNameIn_upNameAt hinv hmpz h1, liveNameIn_upNameAt hinv hmpz h2, hQ⟩

theorem liveNatIn_lkNatBeqRoSpec {rt : BitVec 64} {H : LkHeapMap} {m : Mem 64}
    {pool p1 p2 : BitVec 64} {n1 n2 : Nat} {Q : Post [i64]} {X : XPost}
    (hinv : LkLiveHeapInv rt H m) (hmpz : LkHeapMpzWf H)
    (h1 : LiveNatIn H p1 n1) (h2 : LiveNatIn H p2 n2)
    (hQ : Q (if n1 = n2 then 1#64 else 0#64, ()) m) :
    Env.ProofsUpstreamBase.lkNatBeqRoSpec (pool, p1, p2, ()) m Q X := by
  dsimp only [Env.ProofsUpstreamBase.lkNatBeqRoSpec]
  by_cases hp : p1 = p2
  · rw [ite_eq_left hp]
    have heq : n1 = n2 := liveNatIn_func (lkLiveHeapInv_wf hinv) (hp ▸ h1) h2
    rw [ite_eq_left heq] at hQ; exact hQ
  · rw [ite_eq_right hp]
    exact ⟨n1, n2, liveNatIn_upNatAt hinv hmpz h1, liveNatIn_upNatAt hinv hmpz h2, hQ⟩

/-! ## 4. Concrete `LkLiveHeapInv` -> `Expr`, `CInfo`, `Hints`, `List`, & `State` Spec Bridges -/

/-- Exact constructor tag (`0..11`) of a kernel `LkExpr`. -/
@[expose] def lkExprTag : LkExpr → Nat
  | .bvar _ => 0
  | .fvar _ => 1
  | .mvar _ => 2
  | .sort _ => 3
  | .const _ _ => 4
  | .app _ _ => 5
  | .lam _ _ _ _ => 6
  | .forallE _ _ _ _ => 7
  | .letE _ _ _ _ _ => 8
  | .lit _ => 9
  | .mdata _ _ => 10
  | .proj _ _ _ => 11

theorem liveExprIn_upHdrAt {rt : BitVec 64} {H : LkHeapMap} {p : BitVec 64} {e : LkExpr}
    {m : Mem 64} (hinv : LkLiveHeapInv rt H m) (he : LiveExprIn H p e) :
    p ≠ 0#64 ∧ isTaggedScalar p = false ∧
    ∃ hdr : LeanObjHdr, hdr.tag.toNat = lkExprTag e ∧ UpHdrAt m p hdr := by
  cases e with
  | bvar _ => rcases he with ⟨_, hc, _, _⟩; exact liveCtor_upHdrAt hinv hc
  | fvar _ => rcases he with ⟨_, hc, _⟩; exact liveCtor_upHdrAt hinv hc
  | mvar _ => rcases he with ⟨_, hc, _⟩; exact liveCtor_upHdrAt hinv hc
  | sort _ => rcases he with ⟨_, hc, _, _⟩; exact liveCtor_upHdrAt hinv hc
  | const _ _ => rcases he with ⟨_, _, hc, _, _, _⟩; exact liveCtor_upHdrAt hinv hc
  | app _ _ => rcases he with ⟨_, _, hc, _, _⟩; exact liveCtor_upHdrAt hinv hc
  | lam _ _ _ _ => rcases he with ⟨_, _, _, hc, _, _, _⟩; exact liveCtor_upHdrAt hinv hc
  | forallE _ _ _ _ => rcases he with ⟨_, _, _, hc, _, _, _⟩; exact liveCtor_upHdrAt hinv hc
  | letE _ _ _ _ _ => rcases he with ⟨_, _, _, _, hc, _, _, _, _⟩; exact liveCtor_upHdrAt hinv hc
  | lit _ => rcases he with ⟨_, hc, _⟩; exact liveCtor_upHdrAt hinv hc
  | mdata _ _ => rcases he with ⟨_, _, hc, _, _⟩; exact liveCtor_upHdrAt hinv hc
  | proj _ _ _ => rcases he with ⟨_, _, _, hc, _, _, _⟩; exact liveCtor_upHdrAt hinv hc

theorem liveExprIn_lkObjTagSpec {rt : BitVec 64} {H : LkHeapMap} {p : BitVec 64} {e : LkExpr}
    {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hinv : LkLiveHeapInv rt H m) (he : LiveExprIn H p e)
    (hQ : Q (BitVec.ofNat 32 (lkExprTag e), ()) m) :
    lkObjTagSpec (p, ()) m Q X := by
  obtain ⟨_, hns, hdr, htag, R, hR⟩ := liveExprIn_upHdrAt hinv he
  dsimp only [lkObjTagSpec]
  rw [ite_eq_right (by simp [hns])]
  have hsw : hdr.tag.setWidth 32 = BitVec.ofNat 32 (lkExprTag e) := by
    apply BitVec.eq_of_toNat_eq
    have hlt := hdr.tag.isLt
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, htag,
      Nat.mod_eq_of_lt (by omega : lkExprTag e < 2 ^ 32)]
  exact ⟨hdr, R, hR, hsw ▸ hQ⟩

theorem liveExprIn_const_ctorGet0 {rt : BitVec 64} {H : LkHeapMap} {p : BitVec 64}
    {nm : LkName} {ls : List LkLevel} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hinv : LkLiveHeapInv rt H m) (he : LiveExprIn H p (.const nm ls))
    (hQ : ∀ np, LiveNameIn H np nm → Q (np, ()) m) :
    lkCtorGetSpec (p, 0#32, ()) m Q X := by
  rcases he with ⟨np, lp, hc, hnm, _, _⟩
  exact liveCtor_ctorGetSpec hinv hc (i := 0) (by simp) (by decide) (hQ np hnm)

theorem liveExprIn_const_ctorGet1 {rt : BitVec 64} {H : LkHeapMap} {p : BitVec 64}
    {nm : LkName} {ls : List LkLevel} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hinv : LkLiveHeapInv rt H m) (he : LiveExprIn H p (.const nm ls))
    (hQ : ∀ lp, LiveLevelsIn H lp ls → Q (lp, ()) m) :
    lkCtorGetSpec (p, 1#32, ()) m Q X := by
  rcases he with ⟨np, lp, hc, _, hls, _⟩
  exact liveCtor_ctorGetSpec hinv hc (i := 1) (by simp) (by decide) (hQ lp hls)

theorem liveExprIn_fvar_ctorGet0 {rt : BitVec 64} {H : LkHeapMap} {p : BitVec 64}
    {id : LkName} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hinv : LkLiveHeapInv rt H m) (he : LiveExprIn H p (.fvar id))
    (hQ : ∀ np, LiveNameIn H np id → Q (np, ()) m) :
    lkCtorGetSpec (p, 0#32, ()) m Q X := by
  rcases he with ⟨np, hc, hnm⟩
  exact liveCtor_ctorGetSpec hinv hc (i := 0) (by simp) (by decide) (hQ np hnm)

theorem liveExprIn_proj_ctorGet0 {rt : BitVec 64} {H : LkHeapMap} {p : BitVec 64}
    {sn : LkName} {idx : Nat} {e : LkExpr} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hinv : LkLiveHeapInv rt H m) (he : LiveExprIn H p (.proj sn idx e))
    (hQ : ∀ sp, LiveNameIn H sp sn → Q (sp, ()) m) :
    lkCtorGetSpec (p, 0#32, ()) m Q X := by
  rcases he with ⟨sp, ip, ep, hc, hsn, _, _⟩
  exact liveCtor_ctorGetSpec hinv hc (i := 0) (by simp) (by decide) (hQ sp hsn)

theorem liveExprIn_proj_ctorGet1 {rt : BitVec 64} {H : LkHeapMap} {p : BitVec 64}
    {sn : LkName} {idx : Nat} {e : LkExpr} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hinv : LkLiveHeapInv rt H m) (he : LiveExprIn H p (.proj sn idx e))
    (hQ : ∀ ip, LiveNatIn H ip idx → Q (ip, ()) m) :
    lkCtorGetSpec (p, 1#32, ()) m Q X := by
  rcases he with ⟨sp, ip, ep, hc, _, hidx, _⟩
  exact liveCtor_ctorGetSpec hinv hc (i := 1) (by simp) (by decide) (hQ ip hidx)

theorem liveExprIn_proj_ctorGet2 {rt : BitVec 64} {H : LkHeapMap} {p : BitVec 64}
    {sn : LkName} {idx : Nat} {e : LkExpr} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hinv : LkLiveHeapInv rt H m) (he : LiveExprIn H p (.proj sn idx e))
    (hQ : ∀ ep, LiveExprIn H ep e → Q (ep, ()) m) :
    lkCtorGetSpec (p, 2#32, ()) m Q X := by
  rcases he with ⟨sp, ip, ep, hc, _, _, he'⟩
  exact liveCtor_ctorGetSpec hinv hc (i := 2) (by simp) (by decide) (hQ ep he')

/-- Pure application-spine decomposition `e ↦ (hd, args)` such that `e = args.foldl .app hd`
and `hd` is not an `.app`. -/
@[expose] def lkExprAppDecomp : LkExpr → LkExpr × List LkExpr
  | .app f a =>
    let (hd, args) := lkExprAppDecomp f
    (hd, args ++ [a])
  | e => (e, [])

theorem lkExprAppDecomp_eq : ∀ e : LkExpr,
    (lkExprAppDecomp e).2.foldl .app (lkExprAppDecomp e).1 = e
  | .app f a => by
    have ih := lkExprAppDecomp_eq f
    dsimp only [lkExprAppDecomp]
    rw [List.foldl_append, ih]; rfl
  | .bvar _ | .fvar _ | .mvar _ | .sort _ | .const _ _ | .lam _ _ _ _
  | .forallE _ _ _ _ | .letE _ _ _ _ _ | .lit _ | .mdata _ _ | .proj _ _ _ => rfl

theorem lkExprAppDecomp_head_ne_app : ∀ e : LkExpr, lkExprTag (lkExprAppDecomp e).1 ≠ 5
  | .app f _ => lkExprAppDecomp_head_ne_app f
  | .bvar _ | .fvar _ | .mvar _ | .sort _ | .const _ _ | .lam _ _ _ _
  | .forallE _ _ _ _ | .letE _ _ _ _ _ | .lit _ | .mdata _ _ | .proj _ _ _ => by
    simp only [lkExprAppDecomp, lkExprTag]; decide

theorem liveExprIn_appSpine {rt : BitVec 64} {H : LkHeapMap} {m : Mem 64}
    (hinv : LkLiveHeapInv rt H m) :
    ∀ {p : BitVec 64} {e : LkExpr}, LiveExprIn H p e →
      ∃ hdP : BitVec 64,
        lkAppSpineMem m p hdP (lkExprAppDecomp e).2.length ∧
        LiveExprIn H hdP (lkExprAppDecomp e).1
  | p, .app f a, he => by
    rcases he with ⟨fp, ap, hc, hf, _⟩
    obtain ⟨_, hns, o, F, _, htag, _, _, _, hm⟩ := liveCtor_extract hinv hc
    obtain ⟨hdP, hsp, hhd⟩ := liveExprIn_appSpine hinv hf
    dsimp only [lkExprAppDecomp]
    rw [List.length_append, List.length_singleton]
    refine ⟨hdP, ⟨hns, o.hdr, fp,
      array64 (p + 8#64 + 8#64) [ap] ⋆
        bytes (p + BitVec.ofNat 64 (8 + [fp, ap].length * 8))
          (scalarToBytes i64 (LkExpr.app f a).data) ⋆ F,
      BitVec.eq_of_toNat_eq htag, ?_, hsp⟩, hhd⟩
    rw [array64_cons] at hm
    fperm hm
  | p, .bvar _, he | p, .fvar _, he | p, .mvar _, he | p, .sort _, he
  | p, .const _ _, he | p, .lam _ _ _ _, he | p, .forallE _ _ _ _, he
  | p, .letE _ _ _ _ _, he | p, .lit _, he | p, .mdata _ _, he
  | p, .proj _ _ _, he => by
    obtain ⟨_, hns, hdr, htag, R, hR⟩ := liveExprIn_upHdrAt hinv he
    refine ⟨p, ⟨rfl, hns, hdr, R, ?_, hR⟩, he⟩
    intro h5
    have : hdr.tag.toNat = 5 := by rw [h5]; rfl
    rw [htag] at this
    cases this

theorem liveExprIn_lkExprGetAppFnSpec {rt : BitVec 64} {H : LkHeapMap} {p : BitVec 64}
    {e : LkExpr} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hinv : LkLiveHeapInv rt H m) (he : LiveExprIn H p e)
    (hQ : ∀ hdP, LiveExprIn H hdP (lkExprAppDecomp e).1 → Q (hdP, ()) m) :
    lkExprGetAppFnSpec (p, ()) m Q X := by
  obtain ⟨hdP, hsp, hhd⟩ := liveExprIn_appSpine hinv he
  exact ⟨hdP, (lkExprAppDecomp e).2.length, hsp, hQ hdP hhd⟩

theorem liveList_lkListChainAt {α : Type} {R : α → BitVec 64 → Prop} {rt : BitVec 64}
    {H : LkHeapMap} {m : Mem 64} (hinv : LkLiveHeapInv rt H m) :
    ∀ {xs : List α} {p : BitVec 64},
      LkListRealizes H LkPersistMap.empty R xs p → lkListChainAt xs.length p m
  | [], p, h => by rw [h]; rfl
  | _ :: rest, p, h => by
    rcases h with ⟨hp, tp, hc, _, htl⟩
    obtain ⟨_, hns, _, _, _⟩ := liveCtor_upHdrAt hinv hc
    obtain ⟨Rf, hRf⟩ := liveCtor_upField hinv hc (i := 1) (by simp)
    exact ⟨hns, tp, Rf, hRf, liveList_lkListChainAt hinv htl⟩

private theorem liveCInfo_val_cval {rt : BitVec 64} {H : LkHeapMap} {ciP : BitVec 64}
    {ci : LkConstInfo} {m : Mem 64} (hinv : LkLiveHeapInv rt H m) (hci : LiveCInfoIn H ciP ci) :
    ∃ (vp cvp : BitVec 64),
      UpCell64 m (ciP + 8#64) vp ∧ UpCell64 m (vp + 8#64) cvp ∧
      ci.toConstantVal.Realizes H LkPersistMap.empty cvp := by
  cases ci with
  | axInfo v =>
    rcases v with ⟨cv, _⟩; rcases hci with ⟨vp, hc, cvp, hvc, hcv⟩
    exact ⟨vp, cvp, liveCtor_upField hinv hc (i := 0) (by simp),
      liveCtor_upField hinv hvc (i := 0) (by simp), hcv⟩
  | defnInfo v =>
    rcases v with ⟨cv, _, _, _, _⟩; rcases hci with ⟨vp, hc, cvp, _, _, _, hvc, hcv, _, _, _⟩
    exact ⟨vp, cvp, liveCtor_upField hinv hc (i := 0) (by simp),
      liveCtor_upField hinv hvc (i := 0) (by simp), hcv⟩
  | thmInfo v =>
    rcases v with ⟨cv, _, _⟩; rcases hci with ⟨vp, hc, cvp, _, _, hvc, hcv, _, _⟩
    exact ⟨vp, cvp, liveCtor_upField hinv hc (i := 0) (by simp),
      liveCtor_upField hinv hvc (i := 0) (by simp), hcv⟩
  | opaqueInfo v =>
    rcases v with ⟨cv, _, _, _⟩; rcases hci with ⟨vp, hc, cvp, _, _, hvc, hcv, _, _⟩
    exact ⟨vp, cvp, liveCtor_upField hinv hc (i := 0) (by simp),
      liveCtor_upField hinv hvc (i := 0) (by simp), hcv⟩
  | quotInfo v =>
    rcases v with ⟨cv, _⟩; rcases hci with ⟨vp, hc, cvp, hvc, hcv⟩
    exact ⟨vp, cvp, liveCtor_upField hinv hc (i := 0) (by simp),
      liveCtor_upField hinv hvc (i := 0) (by simp), hcv⟩
  | inductInfo v =>
    rcases v with ⟨cv, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
    rcases hci with ⟨vp, hc, _, cvp, _, _, _, _, _, hvc, hcv, _, _, _, _, _⟩
    exact ⟨vp, cvp, liveCtor_upField hinv hc (i := 0) (by simp),
      liveCtor_upField hinv hvc (i := 0) (by simp), hcv⟩
  | ctorInfo v =>
    rcases v with ⟨cv, _, _, _, _, _⟩
    rcases hci with ⟨vp, hc, cvp, _, _, _, _, hvc, hcv, _, _, _, _⟩
    exact ⟨vp, cvp, liveCtor_upField hinv hc (i := 0) (by simp),
      liveCtor_upField hinv hvc (i := 0) (by simp), hcv⟩
  | recInfo v =>
    rcases v with ⟨cv, _, _, _, _, _, _, _, _⟩
    rcases hci with ⟨vp, hc, cvp, _, _, _, _, _, _, hvc, hcv, _, _, _, _, _, _⟩
    exact ⟨vp, cvp, liveCtor_upField hinv hc (i := 0) (by simp),
      liveCtor_upField hinv hvc (i := 0) (by simp), hcv⟩

theorem liveCInfoIn_lkCinfoNameSpec {rt : BitVec 64} {H : LkHeapMap} {ciP : BitVec 64}
    {ci : LkConstInfo} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hinv : LkLiveHeapInv rt H m) (hci : LiveCInfoIn H ciP ci)
    (hQ : ∀ np, LiveNameIn H np ci.name → Q (np, ()) m) :
    lkCinfoCValFieldSpec 0 (ciP, ()) m Q X := by
  obtain ⟨vp, cvp, ⟨R1, h1⟩, ⟨R2, h2⟩, hcv⟩ := liveCInfo_val_cval hinv hci
  rcases hci_cv : ci.toConstantVal with ⟨nm, lps, ty⟩
  rw [hci_cv] at hcv
  rcases hcv with ⟨np, _, _, hcvc, hnm, _, _⟩
  obtain ⟨R3, h3⟩ := liveCtor_upField hinv hcvc (i := 0) (by simp)
  have hnmEq : nm = ci.name := by unfold LkConstInfo.name; rw [hci_cv]
  exact ⟨vp, cvp, np, R1, R2, R3, h1, h2, h3, hQ np (hnmEq ▸ hnm)⟩

theorem liveCInfoIn_lkCinfoNumLParamsSpec {rt : BitVec 64} {H : LkHeapMap} {ciP : BitVec 64}
    {ci : LkConstInfo} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hinv : LkLiveHeapInv rt H m) (hci : LiveCInfoIn H ciP ci)
    (hQ : Q (BitVec.ofNat 64 ci.toConstantVal.levelParams.length, ()) m) :
    lkCinfoNumLParamsSpec (ciP, ()) m Q X := by
  obtain ⟨vp, cvp, ⟨R1, h1⟩, ⟨R2, h2⟩, hcv⟩ := liveCInfo_val_cval hinv hci
  rcases hci_cv : ci.toConstantVal with ⟨nm, lps, ty⟩
  rw [hci_cv] at hcv hQ
  rcases hcv with ⟨_, lp, _, hcvc, _, hlps, _⟩
  obtain ⟨R3, h3⟩ := liveCtor_upField hinv hcvc (i := 1) (by simp)
  exact ⟨vp, cvp, lp, lps.length, R1, R2, R3, h1, h2, h3, liveList_lkListChainAt hinv hlps, hQ⟩

theorem liveRh_lkRhValAt {rt : BitVec 64} {H : LkHeapMap} {hp : BitVec 64}
    {rh : LkReducibilityHints} {m : Mem 64}
    (hinv : LkLiveHeapInv rt H m) (h : rh.Realizes H LkPersistMap.empty hp) :
    lkRhValAt hp rh m := by
  cases rh with
  | opaqueHint => exact h
  | abbrevHint => exact h
  | regularHint ht =>
    obtain ⟨_, hns, _, _, _⟩ := liveCtor_upHdrAt hinv h
    obtain ⟨hdr, F, htag, hmem⟩ := liveCtor_upScalar32 hinv h
    exact ⟨hns, hdr, F, BitVec.eq_of_toNat_eq htag, hmem⟩

private theorem liveCInfoIn_upHdrAt {rt : BitVec 64} {H : LkHeapMap} {ciP : BitVec 64}
    {ci : LkConstInfo} {m : Mem 64} (hinv : LkLiveHeapInv rt H m) (hci : LiveCInfoIn H ciP ci) :
    isTaggedScalar ciP = false ∧
    ∃ (hdr : LeanObjHdr) (R : Mem 64 → Prop),
      (LeanObjHdr.bytesRep.atPtr ciP hdr ⋆ R) m ∧
      (hdr.tag = 1#8 ↔ ∃ dv, ci = .defnInfo dv) := by
  cases ci with
  | axInfo _ =>
    rcases hci with ⟨_, hc, _⟩
    obtain ⟨_, hns, hdr, htag, R, hR⟩ := liveCtor_upHdrAt hinv hc
    exact ⟨hns, hdr, R, hR,
      ⟨fun h => (by rw [h] at htag; cases htag), fun ⟨_, hc⟩ => (by cases hc)⟩⟩
  | defnInfo dv =>
    rcases hci with ⟨_, hc, _⟩
    obtain ⟨_, hns, hdr, htag, R, hR⟩ := liveCtor_upHdrAt hinv hc
    exact ⟨hns, hdr, R, hR, ⟨fun _ => ⟨dv, rfl⟩, fun _ => BitVec.eq_of_toNat_eq htag⟩⟩
  | thmInfo _ =>
    rcases hci with ⟨_, hc, _⟩
    obtain ⟨_, hns, hdr, htag, R, hR⟩ := liveCtor_upHdrAt hinv hc
    exact ⟨hns, hdr, R, hR,
      ⟨fun h => (by rw [h] at htag; cases htag), fun ⟨_, hc⟩ => (by cases hc)⟩⟩
  | opaqueInfo _ =>
    rcases hci with ⟨_, hc, _⟩
    obtain ⟨_, hns, hdr, htag, R, hR⟩ := liveCtor_upHdrAt hinv hc
    exact ⟨hns, hdr, R, hR,
      ⟨fun h => (by rw [h] at htag; cases htag), fun ⟨_, hc⟩ => (by cases hc)⟩⟩
  | quotInfo _ =>
    rcases hci with ⟨_, hc, _⟩
    obtain ⟨_, hns, hdr, htag, R, hR⟩ := liveCtor_upHdrAt hinv hc
    exact ⟨hns, hdr, R, hR,
      ⟨fun h => (by rw [h] at htag; cases htag), fun ⟨_, hc⟩ => (by cases hc)⟩⟩
  | inductInfo _ =>
    rcases hci with ⟨_, hc, _⟩
    obtain ⟨_, hns, hdr, htag, R, hR⟩ := liveCtor_upHdrAt hinv hc
    exact ⟨hns, hdr, R, hR,
      ⟨fun h => (by rw [h] at htag; cases htag), fun ⟨_, hc⟩ => (by cases hc)⟩⟩
  | ctorInfo _ =>
    rcases hci with ⟨_, hc, _⟩
    obtain ⟨_, hns, hdr, htag, R, hR⟩ := liveCtor_upHdrAt hinv hc
    exact ⟨hns, hdr, R, hR,
      ⟨fun h => (by rw [h] at htag; cases htag), fun ⟨_, hc⟩ => (by cases hc)⟩⟩
  | recInfo _ =>
    rcases hci with ⟨_, hc, _⟩
    obtain ⟨_, hns, hdr, htag, R, hR⟩ := liveCtor_upHdrAt hinv hc
    exact ⟨hns, hdr, R, hR,
      ⟨fun h => (by rw [h] at htag; cases htag), fun ⟨_, hc⟩ => (by cases hc)⟩⟩

theorem liveCInfoIn_lkCinfoHintsSpec {rt : BitVec 64} {H : LkHeapMap} {ciP : BitVec 64}
    {ci : LkConstInfo} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hinv : LkLiveHeapInv rt H m) (hci : LiveCInfoIn H ciP ci)
    (hQ : ∀ hp rh, lkRhValAt hp rh m → Q (hp, ()) m) :
    lkCinfoHintsSpec (ciP, ()) m Q X := by
  obtain ⟨hns, hdr, R, hR, hiff⟩ := liveCInfoIn_upHdrAt hinv hci
  refine ⟨hns, hdr, R, hR, ?_⟩
  by_cases h1 : hdr.tag = 1#8
  · rw [ite_eq_left h1]
    obtain ⟨dv, rfl⟩ := hiff.mp h1
    rcases dv with ⟨_, _, rh, _, _⟩
    rcases hci with ⟨vp, hc, _, _, hp, _, hvc, _, _, hrh, _⟩
    obtain ⟨R1, hR1⟩ := liveCtor_upField hinv hc (i := 0) (by simp)
    obtain ⟨R2, hR2⟩ := liveCtor_upField hinv hvc (i := 2) (by simp)
    exact ⟨vp, hp, R1, R2, hR1, hR2, hQ hp rh (liveRh_lkRhValAt hinv hrh)⟩
  · rw [ite_eq_right h1]
    exact hQ 1#64 .opaqueHint rfl

theorem liveCInfoIn_lkCinfoHasValueSpec {rt : BitVec 64} {H : LkHeapMap} {ciP : BitVec 64}
    {ci : LkConstInfo} {ao : BitVec 32} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hinv : LkLiveHeapInv rt H m) (hci : LiveCInfoIn H ciP ci)
    (hQ : ∀ r, Q (r, ()) m) :
    lkCinfoHasValueSpec (ciP, ao, ()) m Q X := by
  obtain ⟨hns, hdr, R, hR, _⟩ := liveCInfoIn_upHdrAt hinv hci
  dsimp only [lkCinfoHasValueSpec, lkObjTagSpec]
  rw [ite_eq_right (by simp [hns])]
  exact ⟨hdr, R, hR, hQ _⟩

theorem lkRhValAt_lkRhCompareSpec {h1 h2 : BitVec 64} {rh1 rh2 : LkReducibilityHints}
    {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hr1 : lkRhValAt h1 rh1 m) (hr2 : lkRhValAt h2 rh2 m)
    (hQ : Q (rh1.ordCode rh2, ()) m) :
    lkRhCompareSpec (h1, h2, ()) m Q X :=
  ⟨rh1, rh2, hr1, hr2, hQ⟩

theorem lkRhValAt_lkRhIsRegularSpec {h1 : BitVec 64} {rh1 : LkReducibilityHints}
    {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hr1 : lkRhValAt h1 rh1 m) (hQ : ∀ r, Q (r, ()) m) :
    lkRhIsTagSpec 2#32 (h1, ()) m Q X := by
  dsimp only [lkRhIsTagSpec, lkObjTagSpec]
  cases rh1 with
  | opaqueHint => rw [hr1, ite_eq_left (by decide)]; exact hQ _
  | abbrevHint => rw [hr1, ite_eq_left (by decide)]; exact hQ _
  | regularHint _ =>
    rcases hr1 with ⟨hns, hdr, F, _, hm⟩
    rw [ite_eq_right (by simp [hns])]
    rw [sep_assoc] at hm
    exact ⟨hdr, _, hm, hQ _⟩

/-! ## 5. Direct Compiled-Spec Bridges for `lk_tc_level_list_equiv` & `lk_tc_is_delta` -/

/-- Direct induction over compiled `lkTcLevelListEquivLoop` (`EngineWpState2.lean:768`) backed by
`LkLiveHeapInv` and `LiveLevelsIn` at exact iteration count `Nat.min ls1.length ls2.length`! -/
theorem liveLevelsIn_lkTcLevelListEquivLoop {rt tc pool : BitVec 64}
    {lps : List LkName} {invM : Mem 64 → Prop} {SLevEqv : Spec [i64, i64, i64, i64] [i32]}
    {Q : Post [i32]}
    (hlev : ∀ p1 p2 u1 u2 H m (Q' : Post [i32]),
      invM m → LkLiveHeapInv rt H m → LiveLevelIn H p1 u1 → LiveLevelIn H p2 u2 →
      (∀ r m', invM m' → (∃ H', LkLiveHeapInv rt H' m' ∧ H ⊆_heap H') →
        (r ≠ 2#32 → r ≠ 0#32 → ∀ v1 v2,
          lkLevelToVLevel lps u1 = some v1 → lkLevelToVLevel lps u2 = some v2 → v1.Equiv v2) →
        Q' (r, ()) m') →
      lkCps SLevEqv (rt, pool, p1, p2, ()) Q' m)
    (hsetErr : ∀ m (Q' : Post []), invM m → (∀ m', invM m' → Q' () m') →
      lkCps lkTcSetErrSpec (tc, 15#32, 0#64, 0#64, 0#64, ()) Q' m) :
    ∀ {ls1 ls2 : List LkLevel} {p1 p2 : BitVec 64} {H : LkHeapMap} {m : Mem 64},
      invM m → LkLiveHeapInv rt H m → LiveLevelsIn H p1 ls1 → LiveLevelsIn H p2 ls2 →
      (∀ r m', invM m' →
        (r = 1#32 → ∀ us1 us2, lkLevelsToVLevels lps ls1 = some us1 →
          lkLevelsToVLevels lps ls2 = some us2 → VLevel.ListEquiv us1 us2) →
        Q (r, ()) m') →
      lkTcLevelListEquivLoop SLevEqv tc rt pool (Nat.min ls1.length ls2.length) p1 p2 Q m
  | [], [], p1, p2, _, m, hm, _, hp1, hp2, hQ => by
    refine ⟨?_, ?_⟩
    · rw [hp1]; exact Or.inl (by decide)
    · rw [hp1, hp2]
      exact hQ 1#32 m hm fun _ us1 us2 h1 h2 => by cases h1; cases h2; exact .nil
  | [], _ :: _, p1, p2, _, m, hm, hlive, hp1, hp2, hQ => by
    rcases hp2 with ⟨_, _, hc2, _, _⟩
    obtain ⟨_, hns2, _, _, _⟩ := liveCtor_upHdrAt hlive hc2
    have hbit2 : (p2 &&& 1#64) = 0#64 := by unfold isTaggedScalar at hns2; simpa using hns2
    refine ⟨?_, ?_⟩
    · rw [hp1]; exact Or.inl (by decide)
    · rw [ite_eq_right (fun hc => hc.2 hbit2)]
      exact hQ 0#32 m hm fun hc => absurd hc (by decide)
  | _ :: _, [], p1, p2, _, m, hm, hlive, hp1, hp2, hQ => by
    rcases hp1 with ⟨_, _, hc1, _, _⟩
    obtain ⟨_, hns1, _, _, _⟩ := liveCtor_upHdrAt hlive hc1
    have hbit1 : (p1 &&& 1#64) = 0#64 := by unfold isTaggedScalar at hns1; simpa using hns1
    refine ⟨?_, ?_⟩
    · rw [hp2]; exact Or.inr (by decide)
    · rw [ite_eq_right (fun hc => hc.1 hbit1)]
      exact hQ 0#32 m hm fun hc => absurd hc (by decide)
  | u1 :: t1, u2 :: t2, p1, p2, H, m, hm, hlive, hp1, hp2, hQ => by
    rcases hp1 with ⟨h1p, t1p, hc1, hu1, ht1⟩
    rcases hp2 with ⟨h2p, t2p, hc2, hu2, ht2⟩
    obtain ⟨_, hns1, _, _, _⟩ := liveCtor_upHdrAt hlive hc1
    obtain ⟨_, hns2, _, _, _⟩ := liveCtor_upHdrAt hlive hc2
    have hbit1 : (p1 &&& 1#64) = 0#64 := by unfold isTaggedScalar at hns1; simpa using hns1
    have hbit2 : (p2 &&& 1#64) = 0#64 := by unfold isTaggedScalar at hns2; simpa using hns2
    obtain ⟨R1h, h1h⟩ := liveCtor_upField hlive hc1 (i := 0) (by simp)
    obtain ⟨R2h, h2h⟩ := liveCtor_upField hlive hc2 (i := 0) (by simp)
    rw [show Nat.min (u1 :: t1).length (u2 :: t2).length = Nat.min t1.length t2.length + 1 by
      simp [Nat.succ_min_succ]]
    refine ⟨hbit1, hbit2, ⟨h1p, R1h, h1h, ⟨h2p, R2h, h2h, ?_⟩⟩⟩
    refine hlev h1p h2p u1 u2 H m _ hm hlive hu1 hu2 fun eq m3 hm3 ⟨H3, hlive3, hle3⟩ heqv => ?_
    dsimp only
    by_cases he2 : eq = 2#32
    · rw [ite_eq_left he2]
      exact hsetErr m3 _ hm3 fun m4 hm4 => hQ 2#32 m4 hm4 fun hc => absurd hc (by decide)
    · rw [ite_eq_right he2]
      by_cases he0 : eq = 0#32
      · rw [ite_eq_left he0]
        exact hQ 0#32 m3 hm3 fun hc => absurd hc (by decide)
      · rw [ite_eq_right he0]
        have hc1' := lkTwoZoneCtor_monoOn hle3.to_lkHeapMonoOn trivial hc1
        have hc2' := lkTwoZoneCtor_monoOn hle3.to_lkHeapMonoOn trivial hc2
        obtain ⟨R1t, h1t⟩ := liveCtor_upField hlive3 hc1' (i := 1) (by simp)
        obtain ⟨R2t, h2t⟩ := liveCtor_upField hlive3 hc2' (i := 1) (by simp)
        refine ⟨t1p, R1t, h1t, ⟨t2p, R2t, h2t, ?_⟩⟩
        exact liveLevelsIn_lkTcLevelListEquivLoop hlev hsetErr hm3 hlive3
          (liveLevelsIn_mono hle3 ht1) (liveLevelsIn_mono hle3 ht2) fun r m' hm' htlEq =>
            hQ r m' hm' fun hr1 us1 us2 hl1 hl2 => by
              simp only [lkLevelsToVLevels] at hl1 hl2
              cases hlu1 : lkLevelToVLevel lps u1 with
              | none => rw [hlu1] at hl1; cases hl1
              | some v1 =>
                cases hlt1 : lkLevelsToVLevels lps t1 with
                | none => rw [hlu1, hlt1] at hl1; cases hl1
                | some vs1 =>
                  rw [hlu1, hlt1] at hl1; cases hl1
                  cases hlu2 : lkLevelToVLevel lps u2 with
                  | none => rw [hlu2] at hl2; cases hl2
                  | some v2 =>
                    cases hlt2 : lkLevelsToVLevels lps t2 with
                    | none => rw [hlu2, hlt2] at hl2; cases hl2
                    | some vs2 =>
                      rw [hlu2, hlt2] at hl2; cases hl2
                      exact .cons (heqv he2 he0 v1 v2 hlu1 hlu2) (htlEq hr1 vs1 vs2 hlt1 hlt2)

/-- Direct discharge of compiled `lkTcLevelListEquivSpec` (`EngineWpState2.lean:786`) from
`LkLiveHeapInv` + `LiveLevelsIn`! -/
theorem liveLevelsIn_lkTcLevelListEquivSpec {rt tc st pool : BitVec 64}
    {lps : List LkName} {invM : Mem 64 → Prop} {SLevEqv : Spec [i64, i64, i64, i64] [i32]}
    {ls1 ls2 : List LkLevel} {p1 p2 : BitVec 64} {H : LkHeapMap} {m : Mem 64} {Q : Post [i32]}
    {X : XPost} {R : Mem 64 → Prop}
    (hm : invM m) (hlive : LkLiveHeapInv rt H m)
    (hptrs : (cell64 tc st ⋆ cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ R) m)
    (hp1 : LiveLevelsIn H p1 ls1) (hp2 : LiveLevelsIn H p2 ls2)
    (hlev : ∀ q1 q2 u1 u2 H0 m0 (Q' : Post [i32]),
      invM m0 → LkLiveHeapInv rt H0 m0 → LiveLevelIn H0 q1 u1 → LiveLevelIn H0 q2 u2 →
      (∀ r m', invM m' → (∃ H', LkLiveHeapInv rt H' m' ∧ H0 ⊆_heap H') →
        (r ≠ 2#32 → r ≠ 0#32 → ∀ v1 v2,
          lkLevelToVLevel lps u1 = some v1 → lkLevelToVLevel lps u2 = some v2 → v1.Equiv v2) →
        Q' (r, ()) m') →
      lkCps SLevEqv (rt, pool, q1, q2, ()) Q' m0)
    (hsetErr : ∀ m0 (Q' : Post []), invM m0 → (∀ m', invM m' → Q' () m') →
      lkCps lkTcSetErrSpec (tc, 15#32, 0#64, 0#64, 0#64, ()) Q' m0)
    (hQ : ∀ r m', invM m' →
      (r = 1#32 → ∀ us1 us2, lkLevelsToVLevels lps ls1 = some us1 →
        lkLevelsToVLevels lps ls2 = some us2 → VLevel.ListEquiv us1 us2) →
      Q (r, ()) m') :
    lkTcLevelListEquivSpec SLevEqv (tc, p1, p2, ()) m Q X :=
  ⟨st, rt, pool, Nat.min ls1.length ls2.length, R, hptrs,
    liveLevelsIn_lkTcLevelListEquivLoop hlev hsetErr hm hlive hp1 hp2 hQ⟩

/-- Direct discharge of compiled `lkTcIsDeltaSpec` (`EngineWpState2.lean:1140`) from
`LkLiveHeapInv` + `LiveExprIn` + `lk_env_find_rt` realization! -/
theorem liveExprIn_lkTcIsDeltaSpec {rt tc st pool envP : BitVec 64}
    {invM : Mem 64 → Prop} {SFind : Spec [i64, i64, i64, i64] [i64]}
    {eP : BitVec 64} {eE : LkExpr} {H : LkHeapMap} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    {R : Mem 64 → Prop}
    (hm : invM m) (hlive : LkLiveHeapInv rt H m)
    (hptrs : (cell64 tc st ⋆ cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆
      cell64 (st + 16#64) envP ⋆ R) m)
    (he : LiveExprIn H eP eE)
    (hfind : ∀ nmP nm H0 m0 (Q' : Post [i64]),
      invM m0 → LkLiveHeapInv rt H0 m0 → LiveNameIn H0 nmP nm →
      (∀ ci m', invM m' →
        (∃ H', LkLiveHeapInv rt H' m' ∧ H0 ⊆_heap H' ∧
          (ci ≠ 0#64 → ∃ ciV, LiveCInfoIn H' ci ciV ∧ ciV.name = nm)) →
        Q' (ci, ()) m') →
      lkCps SFind (rt, pool, envP, nmP, ()) Q' m0)
    (hQ : ∀ ci m', invM m' →
      (ci ≠ 0#64 → ∃ (H' : LkHeapMap) (ciV : LkConstInfo) (nm : LkName)
          (ls : List LkLevel) (args : List LkExpr),
        LkLiveHeapInv rt H' m' ∧ H ⊆_heap H' ∧
        LiveCInfoIn H' ci ciV ∧ eE = args.foldl .app (.const nm ls) ∧ ciV.name = nm) →
      Q (ci, ()) m') :
    lkTcIsDeltaSpec SFind (tc, eP, ()) m Q X := by
  dsimp only [lkTcIsDeltaSpec]
  refine liveExprIn_lkExprGetAppFnSpec hlive he fun hdP hhd => ?_
  refine liveExprIn_lkObjTagSpec hlive hhd ?_
  dsimp only
  cases hdec : (lkExprAppDecomp eE).1 with
  | const nm ls =>
    rw [hdec] at hhd
    have h4 : (BitVec.ofNat 32 (lkExprTag (LkExpr.const nm ls))) = 4#32 := rfl
    rw [h4, ite_eq_right (by decide : ¬ (4#32 : BitVec 32) ≠ 4#32)]
    refine ⟨st, envP, cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ R, by fperm hptrs, ?_⟩
    by_cases henv : envP = 0#64
    · rw [ite_eq_left henv]
      exact hQ 0#64 m hm fun h0 => (h0 rfl).elim
    · rw [ite_eq_right henv]
      refine ⟨rt, pool, R, hptrs, ?_⟩
      refine liveExprIn_const_ctorGet0 hlive hhd fun nmP hnm => ?_
      refine hfind nmP nm H m _ hm hlive hnm fun ci m4 hm4 ⟨H4, hlive4, hle4, hci⟩ => ?_
      dsimp only
      by_cases hci0 : ci = 0#64
      · rw [ite_eq_left hci0]
        exact hQ 0#64 m4 hm4 fun h0 => (h0 rfl).elim
      · rw [ite_eq_right hci0]
        obtain ⟨ciV, hciLive, hciNm⟩ := hci hci0
        refine liveCInfoIn_lkCinfoHasValueSpec hlive4 hciLive fun hv => ?_
        dsimp only
        by_cases hhv0 : hv = 0#32
        · rw [ite_eq_left hhv0]
          exact hQ 0#64 m4 hm4 fun h0 => (h0 rfl).elim
        · rw [ite_eq_right hhv0]
          have hhd4 : LiveExprIn H4 hdP (.const nm ls) := liveExprIn_mono hle4 hhd
          refine liveExprIn_const_ctorGet1 hlive4 hhd4 fun usP hus => ?_
          refine ⟨ls.length, liveList_lkListChainAt hlive4 hus, ?_⟩
          refine liveCInfoIn_lkCinfoNumLParamsSpec hlive4 hciLive ?_
          by_cases hlen : BitVec.ofNat 64 ls.length ≠
              BitVec.ofNat 64 ciV.toConstantVal.levelParams.length
          · rw [ite_eq_left hlen]
            exact hQ 0#64 m4 hm4 fun h0 => (h0 rfl).elim
          · rw [ite_eq_right hlen]
            have heEq : eE = (lkExprAppDecomp eE).2.foldl .app (.const nm ls) := by
              rw [← hdec, lkExprAppDecomp_eq]
            exact hQ ci m4 hm4 fun _ =>
              ⟨H4, ciV, nm, ls, (lkExprAppDecomp eE).2, hlive4, hle4, hciLive, heEq, hciNm⟩
  | bvar _ | fvar _ | mvar _ | sort _ | app _ _ | lam _ _ _ _ | forallE _ _ _ _
  | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
    split
    · exact hQ 0#64 m hm fun h0 => (h0 rfl).elim
    · next hc => exact (hc (by dsimp only [lkExprTag]; decide)).elim

end

/-! ## 6. `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 vExprConstsOk
#assert_std3 vEnvDefEqConstsOk
#assert_std3 vExprConstsOk_liftN
#assert_std3 vExprConstsOk_inst
#assert_std3 vExprConstsOk_instL
#assert_std3 isDefEq_constsOk
#assert_std3 const_inv_of_defEqConstsOk
#assert_std3 TcDeltaCicMeta
#assert_std3 TcDeltaCicMeta.of_type_uniq_and_defEqConstsOk
#assert_std3 trExprS_foldl_app_head
#assert_std3 trExprS_foldl_app_const
#assert_std3 fvar_after_delta_isDefEq
#assert_std3 const_after_delta_isDefEq
#assert_std3 LiveLevelsIn
#assert_std3 LkHeapMpzWf
#assert_std3 liveLevelsIn_mono_on
#assert_std3 liveLevelsIn_mono
#assert_std3 liveLevelsIn_func
#assert_std3 array64_getElem_upCell64
#assert_std3 liveCtor_upHdrAt
#assert_std3 liveCtor_upField
#assert_std3 liveCtor_ctorGetSpec
#assert_std3 liveCtor_upScalar64
#assert_std3 liveCtor_upScalar32
#assert_std3 liveNatIn_upNatAt
#assert_std3 liveStrIn_lkStringMemAt
#assert_std3 liveNameIn_upNameAt
#assert_std3 liveNameIn_lkNameEqSpec
#assert_std3 liveNatIn_lkNatBeqRoSpec
#assert_std3 lkExprTag
#assert_std3 liveExprIn_upHdrAt
#assert_std3 liveExprIn_lkObjTagSpec
#assert_std3 liveExprIn_const_ctorGet0
#assert_std3 liveExprIn_const_ctorGet1
#assert_std3 liveExprIn_fvar_ctorGet0
#assert_std3 liveExprIn_proj_ctorGet0
#assert_std3 liveExprIn_proj_ctorGet1
#assert_std3 liveExprIn_proj_ctorGet2
#assert_std3 lkExprAppDecomp
#assert_std3 lkExprAppDecomp_eq
#assert_std3 lkExprAppDecomp_head_ne_app
#assert_std3 liveExprIn_appSpine
#assert_std3 liveExprIn_lkExprGetAppFnSpec
#assert_std3 liveList_lkListChainAt
#assert_std3 liveCInfoIn_lkCinfoNameSpec
#assert_std3 liveCInfoIn_lkCinfoNumLParamsSpec
#assert_std3 liveRh_lkRhValAt
#assert_std3 liveCInfoIn_lkCinfoHintsSpec
#assert_std3 liveCInfoIn_lkCinfoHasValueSpec
#assert_std3 lkRhValAt_lkRhCompareSpec
#assert_std3 lkRhValAt_lkRhIsRegularSpec
#assert_std3 liveLevelsIn_lkTcLevelListEquivLoop
#assert_std3 liveLevelsIn_lkTcLevelListEquivSpec
#assert_std3 liveExprIn_lkTcIsDeltaSpec

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase
