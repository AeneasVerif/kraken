/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.Mem
public import LeanQbe.T.Logic.Bytes
public import LeanQbe.T.Std.Alloc.Spec.Base
public import LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
public import LeanQbe.T.Examples.LeanKernel.Runtime.Spec
public import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge
public import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge2
public import LeanQbe.T.Examples.LeanKernel.Core.Spec
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsData
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevelCtors
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsExprCtors
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsReplaceUpdaters
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgReplace
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgName
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel2
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel5
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel6Base
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgCommon
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprHelpers
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprEq2Base
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsLevelCanonicalBase
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Pure Semantic Soundness & `LkLiveHeapInvCore` Memory Bridges (`SingleFile/UnivTcCicRuntimeWpBase`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `<= std3`, `0` `sorry`,
`0` `maxHeartbeats`, `#assert_std3` on 100% of public declarations) foundation for
`SingleFile/UnivTcCicRuntimeWp`:

1. **Pure Lean `4.38.0` Universe-Level, `LkExpr.eqv`, & Literal Typing Soundness**:
   - `lkLevel_isAlwaysZero_toVLevel`: `u.isAlwaysZero = true → u'.IsZero`.
   - `lkLevelNormalizeLex_eval`: `(lkLevelNormalizeLex u).eval ρ = u.eval ρ`.
   - `lkLevel_canonLe_sem`: `l1.canonLe l2 = true → l1.eval ρ ≤ l2.eval ρ`.
   - `lkLevelIsGeqBool_sem` & `lkLevelEquivBool_sound`: full Lean `4.38.0` `Level.Canonical`
     equivalence soundness (`VLevel.Equiv l1 l2`).
   - `trExprS_of_eqv`: alpha/binder-info-invariant `LkExpr.eqv` preserves `TrExprS`.
   - `EnvLitTypesOk` & `tcInferPost_of_litTypePure`: `lkLitTypePure l` satisfies `TcInferPost`.
2. **`LkLiveHeapInvCore` Object-Mutation & Read-Only View Bridges**:
   - `LkLiveObjAt H p`, `LkDecNonFreeAt H p`, and `live*In_liveObjAt`.
   - `lkLiveHeapInvCore_inc_step`, `lkLiveHeapInvCore_dec_nonfree_step`,
     `lkLiveHeapInvCore_alloc_ctor_step`, `lkLiveHeapInvCore_alloc_str_step`.
   - `lkLiveHeapInvCore_extract_hdr`, `lkLiveHeapInvCore_extract_ctor_field`,
     `lkLiveHeapInvCore_extract_expr_data`, `lkLiveHeapInvCore_extract_level_data`.
   - `lkLiveHeapInvCore_to_natMem`, `lkLiveHeapInvCore_to_natPairCompat`,
     `lkLiveHeapInvCore_to_intPairCompat`, `lkLiveHeapInvCore_to_stringMemAt`,
     `lkLiveHeapInvCore_to_nameMemAt`, `lkLiveHeapInvCore_to_levelMemAt`,
     `lkLiveHeapInvCore_to_literalMemAt`, `lkLiveHeapInvCore_to_exprMemAt`,
     `lkExprMemDet_of_empty_mdata`, and `lkLiveHeapInvCore_to_appSpineMem`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpBase

open Std.ExtHashMap LeanQbe.T LeanQbe.T.Rep
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap LeanQbe.T.Std.BigNum
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge2
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsData
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevelCtors
open LeanQbe.T.Examples.LeanKernel.Core.ProofsExprCtors
open LeanQbe.T.Examples.LeanKernel.Core.ProofsReplaceUpdaters
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgReplace
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgName
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel2
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel5
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel6Base
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgCommon
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprHelpers
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprEq2Base
open LeanQbe.T.Examples.LeanKernel.Core.ProofsLevelCanonicalBase
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.ProofsUpstreamBase
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcCicRuntimeWpBase leaked arch imports: {arch.toList}"

public section

/-! ## 1. Pure Semantic Soundness (`Level`, `Level.Canonical`, `LkExpr.eqv`, `LkLiteral`) -/

private def lkParamEnv (lps : List LkName) (σ : Nat → Nat) (nm : LkName) : Nat :=
  match lkLookupParamIdx lps nm with
  | some i => σ i
  | none => 0

private theorem lkLevelToVLevel_eval_sigma {lps : List LkName} {u : LkLevel} {v : VLevel}
    (σ : Nat → Nat) (h : lkLevelToVLevel lps u = some v) :
    v.eval σ = u.eval (lkParamEnv lps σ) := by
  induction u generalizing v with
  | zero => cases h; rfl
  | succ u ih =>
    simp only [lkLevelToVLevel] at h
    cases hu : lkLevelToVLevel lps u with
    | none => rw [hu] at h; cases h
    | some v' =>
      rw [hu] at h; cases h
      simp only [VLevel.eval, LkLevel.eval, ih hu]
  | max u1 u2 ih1 ih2 =>
    simp only [lkLevelToVLevel] at h
    cases h1 : lkLevelToVLevel lps u1 with
    | none => rw [h1] at h; cases h
    | some v1 =>
      rw [h1] at h
      cases h2 : lkLevelToVLevel lps u2 with
      | none => rw [h2] at h; cases h
      | some v2 =>
        rw [h2] at h; cases h
        simp only [VLevel.eval, LkLevel.eval, ih1 h1, ih2 h2]
  | imax u1 u2 ih1 ih2 =>
    simp only [lkLevelToVLevel] at h
    cases h1 : lkLevelToVLevel lps u1 with
    | none => rw [h1] at h; cases h
    | some v1 =>
      rw [h1] at h
      cases h2 : lkLevelToVLevel lps u2 with
      | none => rw [h2] at h; cases h
      | some v2 =>
        rw [h2] at h; cases h
        simp only [VLevel.eval, LkLevel.eval, lkNatIMax, ih1 h1, ih2 h2]
  | param nm =>
    simp only [lkLevelToVLevel] at h
    cases hi : lkLookupParamIdx lps nm with
    | none => rw [hi] at h; cases h
    | some i =>
      rw [hi] at h; cases h
      simp only [VLevel.eval, LkLevel.eval, lkParamEnv, hi]
  | mvar _ => cases h

/-- Semantic soundness of `LkLevel.isAlwaysZero` transported to `Spec.VLevel.IsZero`. -/
theorem lkLevel_isAlwaysZero_toVLevel {lps : List LkName} {u : LkLevel} {u' : VLevel}
    (hz : u.isAlwaysZero = true) (htr : lkLevelToVLevel lps u = some u') :
    u'.IsZero := by
  intro σ
  rw [lkLevelToVLevel_eval_sigma σ htr]
  exact lkLevel_isAlwaysZero_sem (lkParamEnv lps σ) u hz

private theorem lkLevel_addOffset_eval (ρ : LkName → Nat) (u : LkLevel) (k : Nat) :
    (u.addOffset k).eval ρ = u.eval ρ + k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [LkLevel.addOffset, LkLevel.eval, ih, Nat.add_assoc]

private def lkListMaxEval (ρ : LkName → Nat) : List LkLevel → Nat
  | [] => 0
  | x :: xs => Nat.max (x.eval ρ) (lkListMaxEval ρ xs)

private theorem lkListMaxEval_le_of_mem {ρ : LkName → Nat} :
    ∀ {xs : List LkLevel} {x : LkLevel}, x ∈ xs → x.eval ρ ≤ lkListMaxEval ρ xs
  | [], _, h => nomatch h
  | y :: ys, x, h => by
    rcases List.mem_cons.mp h with rfl | hx
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (lkListMaxEval_le_of_mem hx) (Nat.le_max_right _ _)

private theorem nat_max_add_right (a b k : Nat) :
    Nat.max a b + k = Nat.max (a + k) (b + k) := by
  change max a b + k = max (a + k) (b + k)
  apply Nat.le_antisymm
  · cases Nat.le_total a b with
    | inl h => rw [Nat.max_eq_right h]; exact Nat.le_max_right _ _
    | inr h => rw [Nat.max_eq_left h]; exact Nat.le_max_left _ _
  · exact Nat.max_le.mpr
      ⟨Nat.add_le_add_right (Nat.le_max_left a b) k,
       Nat.add_le_add_right (Nat.le_max_right a b) k⟩

private theorem nat_max_assoc' (a b c : Nat) :
    Nat.max (Nat.max a b) c = Nat.max a (Nat.max b c) := by
  change max (max a b) c = max a (max b c)
  apply Nat.le_antisymm
  · exact Nat.max_le.mpr
      ⟨Nat.max_le.mpr
        ⟨Nat.le_max_left _ _, Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)⟩,
       Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)⟩
  · exact Nat.max_le.mpr
      ⟨Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _),
       Nat.max_le.mpr ⟨Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _),
        Nat.le_max_right _ _⟩⟩

private theorem nat_max_zero' (a : Nat) : Nat.max a 0 = a := Nat.max_zero a
private theorem nat_max_comm' (a b : Nat) : Nat.max a b = Nat.max b a := Nat.max_comm a b
private theorem nat_max_eq_right' {a b : Nat} (h : a ≤ b) : Nat.max a b = b := Nat.max_eq_right h

private theorem lkListMaxEval_le_iff {ρ : LkName → Nat} {b : Nat} :
    ∀ {xs : List LkLevel}, (∀ x ∈ xs, x.eval ρ ≤ b) → lkListMaxEval ρ xs ≤ b
  | [], _ => Nat.zero_le _
  | x :: _xs, h =>
    Nat.max_le.mpr
      ⟨h x List.mem_cons_self, lkListMaxEval_le_iff fun y hy => h y (List.mem_cons_of_mem _ hy)⟩

private theorem lkListMaxEval_append (ρ : LkName → Nat) (xs ys : List LkLevel) :
    lkListMaxEval ρ (xs ++ ys) = Nat.max (lkListMaxEval ρ xs) (lkListMaxEval ρ ys) := by
  induction xs with
  | nil => simp [lkListMaxEval]
  | cons x xs ih =>
    simp only [List.cons_append, lkListMaxEval, ih, Nat.max_assoc]

private theorem lkListMaxEval_flattenMax (ρ : LkName → Nat) (u : LkLevel) :
    lkListMaxEval ρ (lkFlattenMax u) = u.eval ρ := by
  induction u with
  | max a b iha ihb =>
    simp only [lkFlattenMax, lkListMaxEval_append, iha, ihb, LkLevel.eval]
  | zero | succ _ | imax _ _ | param _ | mvar _ =>
    simp [lkFlattenMax, lkListMaxEval]

private theorem lkMkNaryMax_foldl_eval (ρ : LkName → Nat) (k : Nat) :
    ∀ (xs : List LkLevel) (acc : LkLevel),
      (xs.foldl LkLevel.max acc).eval ρ =
        Nat.max (acc.eval ρ) (lkListMaxEval ρ xs)
  | [], acc => by simp [lkListMaxEval]
  | x :: xs, acc => by
    simp only [List.foldl_cons, lkMkNaryMax_foldl_eval ρ k xs, LkLevel.eval, lkListMaxEval,
      Nat.max_assoc]

private theorem lkListMaxEval_map_addOffset (ρ : LkName → Nat) (k : Nat) :
    ∀ (xs : List LkLevel), xs ≠ [] →
      lkListMaxEval ρ (xs.map (fun x => x.addOffset k)) = lkListMaxEval ρ xs + k
  | [], h => absurd rfl h
  | [x], _ => by simp [lkListMaxEval, lkLevel_addOffset_eval]
  | x :: y :: xs, _ => by
    have ih := lkListMaxEval_map_addOffset ρ k (y :: xs) (List.cons_ne_nil _ _)
    simp only [List.map_cons, lkListMaxEval] at ih ⊢
    rw [ih, lkLevel_addOffset_eval]
    exact (nat_max_add_right (x.eval ρ) (Nat.max (y.eval ρ) (lkListMaxEval ρ xs)) k).symm

private theorem lkExistsMaxOffsetSameBase :
    ∀ (xs : List LkLevel) (u : LkLevel), u ∈ xs →
      ∃ v ∈ xs, v.getLevelOffset = u.getLevelOffset ∧ u.getOffset ≤ v.getOffset ∧
        ∀ w ∈ xs, w.getLevelOffset = u.getLevelOffset → w.getOffset ≤ v.getOffset
  | [], _, hu => nomatch hu
  | x :: xs, u, hu => by
    by_cases hmem : ∃ y ∈ xs, y.getLevelOffset = u.getLevelOffset
    · obtain ⟨y, hys, hyb⟩ := hmem
      obtain ⟨v, hvs, hvb, _, hvmax⟩ := lkExistsMaxOffsetSameBase xs y hys
      have hvb' : v.getLevelOffset = u.getLevelOffset := hvb.trans hyb
      by_cases hxb : x.getLevelOffset = u.getLevelOffset
      · by_cases hle : v.getOffset ≤ x.getOffset
        · refine ⟨x, List.mem_cons_self, hxb, ?_, fun w hw hwb => ?_⟩
          · rcases List.mem_cons.mp hu with rfl | hus
            · exact Nat.le_refl _
            · exact Nat.le_trans (hvmax u hus (hyb.symm)) hle
          · rcases List.mem_cons.mp hw with rfl | hws
            · exact Nat.le_refl _
            · exact Nat.le_trans (hvmax w hws (hwb.trans hyb.symm)) hle
        · refine ⟨v, List.mem_cons_of_mem _ hvs, hvb', ?_, fun w hw hwb => ?_⟩
          · rcases List.mem_cons.mp hu with rfl | hus
            · exact Nat.le_of_lt (Nat.lt_of_not_ge hle)
            · exact hvmax u hus (hyb.symm)
          · rcases List.mem_cons.mp hw with rfl | hws
            · exact Nat.le_of_lt (Nat.lt_of_not_ge hle)
            · exact hvmax w hws (hwb.trans hyb.symm)
      · rcases List.mem_cons.mp hu with rfl | hus
        · exact absurd rfl hxb
        · refine ⟨v, List.mem_cons_of_mem _ hvs, hvb', hvmax u hus hyb.symm, fun w hw hwb => ?_⟩
          rcases List.mem_cons.mp hw with rfl | hws
          · exact absurd hwb hxb
          · exact hvmax w hws (hwb.trans hyb.symm)
    · rcases List.mem_cons.mp hu with rfl | hus
      · refine ⟨u, List.mem_cons_self, rfl, Nat.le_refl _, fun w hw hwb => ?_⟩
        rcases List.mem_cons.mp hw with rfl | hws
        · exact Nat.le_refl _
        · exact absurd ⟨w, hws, hwb⟩ hmem
      · exact absurd ⟨u, hus, rfl⟩ hmem

private theorem lkReduceMax_eval (ρ : LkName → Nat) (xs : List LkLevel) :
    lkListMaxEval ρ (lkReduceMax xs) = lkListMaxEval ρ xs := by
  apply Nat.le_antisymm
  · exact lkListMaxEval_le_iff fun x hx =>
      lkListMaxEval_le_of_mem ((lkReduceMax_mem_iff xs x).mp hx).1
  · refine lkListMaxEval_le_iff fun u hu => ?_
    obtain ⟨v, hvs, hvb, huv, hvmax⟩ := lkExistsMaxOffsetSameBase xs u hu
    have huvEval : u.eval ρ ≤ v.eval ρ := by
      rw [lkLevel_eval_getOffset ρ u, lkLevel_eval_getOffset ρ v, hvb]
      exact Nat.add_le_add_left huv _
    by_cases hvz : v.getLevelOffset = .zero
    · by_cases hdom : ∃ w ∈ xs, w.getLevelOffset ≠ .zero ∧ v.getOffset ≤ w.getOffset
      · obtain ⟨w, hws, hwnz, hvw⟩ := hdom
        obtain ⟨w', hw's, hw'b, hww', hw'max⟩ := lkExistsMaxOffsetSameBase xs w hws
        have hw'nz : w'.getLevelOffset ≠ .zero := by rw [hw'b]; exact hwnz
        have hw'mem : w' ∈ lkReduceMax xs :=
          (lkReduceMax_mem_iff xs w').mpr
            ⟨hw's, fun z hz hzb => hw'max z hz (hzb.trans hw'b), fun hc => absurd hc hw'nz⟩
        have hv_le_w' : v.eval ρ ≤ w'.eval ρ := by
          rw [lkLevel_eval_getOffset ρ v, hvz, LkLevel.eval, Nat.zero_add,
            lkLevel_eval_getOffset ρ w']
          exact Nat.le_trans (Nat.le_trans hvw hww') (Nat.le_add_left _ _)
        exact Nat.le_trans (Nat.le_trans huvEval hv_le_w') (lkListMaxEval_le_of_mem hw'mem)
      · have hvmem : v ∈ lkReduceMax xs :=
          (lkReduceMax_mem_iff xs v).mpr
            ⟨hvs, fun z hz hzb => hvmax z hz (hzb.trans hvb), fun _ w hws hwnz =>
              Nat.lt_of_not_ge fun hge => hdom ⟨w, hws, hwnz, hge⟩⟩
        exact Nat.le_trans huvEval (lkListMaxEval_le_of_mem hvmem)
    · have hvmem : v ∈ lkReduceMax xs :=
        (lkReduceMax_mem_iff xs v).mpr
          ⟨hvs, fun z hz hzb => hvmax z hz (hzb.trans hvb), fun hc => absurd hc hvz⟩
      exact Nat.le_trans huvEval (lkListMaxEval_le_of_mem hvmem)

private theorem lkReduceMax_ne_nil {xs : List LkLevel} (hne : xs ≠ []) :
    lkReduceMax xs ≠ [] := by
  have hpick : ∃ u ∈ xs, (∀ w ∈ xs, w.getOffset ≤ u.getOffset) ∧
      (u.getLevelOffset = .zero →
        ∀ w ∈ xs, w.getLevelOffset ≠ .zero → w.getOffset < u.getOffset) := by
    induction xs with
    | nil => exact absurd rfl hne
    | cons x rest ih =>
      cases rest with
      | nil =>
        refine ⟨x, List.mem_cons_self, fun w hw => by simp at hw; subst hw; exact Nat.le_refl _,
          fun hxz w hw hwnz => by simp at hw; subst hw; exact absurd hxz hwnz⟩
      | cons y ys =>
        obtain ⟨u, hus, humax, huz⟩ := ih (List.cons_ne_nil y ys)
        by_cases hgt : u.getOffset < x.getOffset
        · refine ⟨x, List.mem_cons_self, fun w hw => ?_, fun hxz w hw hwnz => ?_⟩
          · rcases List.mem_cons.mp hw with rfl | hwr
            · exact Nat.le_refl _
            · exact Nat.le_trans (humax w hwr) (Nat.le_of_lt hgt)
          · rcases List.mem_cons.mp hw with rfl | hwr
            · exact absurd hxz hwnz
            · exact Nat.lt_of_le_of_lt (humax w hwr) hgt
        · by_cases heq : x.getOffset = u.getOffset
          · by_cases hxz : x.getLevelOffset = .zero
            · refine ⟨u, List.mem_cons_of_mem _ hus, fun w hw => ?_, fun huz0 w hw hwnz => ?_⟩
              · rcases List.mem_cons.mp hw with rfl | hwr
                · exact Nat.le_of_eq heq
                · exact humax w hwr
              · rcases List.mem_cons.mp hw with rfl | hwr
                · exact absurd hxz hwnz
                · exact huz huz0 w hwr hwnz
            · refine ⟨x, List.mem_cons_self, fun w hw => ?_, fun hc => absurd hc hxz⟩
              rcases List.mem_cons.mp hw with rfl | hwr
              · exact Nat.le_refl _
              · rw [heq]; exact humax w hwr
          · have hlt : x.getOffset < u.getOffset := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hgt) heq
            refine ⟨u, List.mem_cons_of_mem _ hus, fun w hw => ?_, fun huz0 w hw hwnz => ?_⟩
            · rcases List.mem_cons.mp hw with rfl | hwr
              · exact Nat.le_of_lt hlt
              · exact humax w hwr
            · rcases List.mem_cons.mp hw with rfl | hwr
              · exact hlt
              · exact huz huz0 w hwr hwnz
  obtain ⟨u, hus, humax, huz⟩ := hpick
  have hmem : u ∈ lkReduceMax xs :=
    (lkReduceMax_mem_iff xs u).mpr ⟨hus, fun w hw _ => humax w hw, huz⟩
  intro hnil; rw [hnil] at hmem; cases hmem

private theorem lkFinishMaxLex_eval (ρ : LkName → Nat) {args : List LkLevel} (hne : args ≠ [])
    (k : Nat) :
    (lkFinishMaxLex args k).eval ρ = lkListMaxEval ρ args + k := by
  unfold lkFinishMaxLex
  have hredNe : lkReduceMax args ≠ [] := lkReduceMax_ne_nil hne
  change (match lkReduceMax args with
    | [] => LkLevel.zero.addOffset k
    | d :: ds => lkMkNaryMax ((d :: ds).map (fun x : LkLevel => x.addOffset k))).eval ρ = _
  cases h : lkReduceMax args with
  | nil => exact absurd h hredNe
  | cons d ds =>
    change (List.foldl LkLevel.max (d.addOffset k)
      (ds.map fun x : LkLevel => x.addOffset k)).eval ρ = _
    rw [lkMkNaryMax_foldl_eval ρ k]
    have hmap : lkListMaxEval ρ ((d :: ds).map (fun x => x.addOffset k)) =
        lkListMaxEval ρ (d :: ds) + k :=
      lkListMaxEval_map_addOffset ρ k (d :: ds) (List.cons_ne_nil d ds)
    simp only [List.map_cons, lkListMaxEval] at hmap
    rw [hmap]; change lkListMaxEval ρ (d :: ds) + k = _; rw [← h, lkReduceMax_eval]

private theorem lkFlattenMax_ne_nil (u : LkLevel) : lkFlattenMax u ≠ [] := by
  induction u with
  | max a b iha _ =>
    simp only [lkFlattenMax]
    intro h; exact iha (List.append_eq_nil_iff.mp h).1
  | zero | succ _ | imax _ _ | param _ | mvar _ => simp [lkFlattenMax]

private theorem lkMkIMaxAux_eval (ρ : LkName → Nat) (u v : LkLevel) :
    (lkMkIMaxAux u v).eval ρ = lkNatIMax (u.eval ρ) (v.eval ρ) := by
  unfold lkMkIMaxAux
  by_cases hv0 : (v == .zero) = true
  · rw [ite_eq_left hv0, beq_iff_eq.mp hv0]; simp [LkLevel.eval, lkNatIMax]
  · rw [ite_eq_right hv0]
    by_cases hu01 : (u == .zero || u == .succ .zero) = true
    · rw [ite_eq_left hu01]
      simp only [Bool.or_eq_true, beq_iff_eq] at hu01
      rcases hu01 with rfl | rfl
      · simp only [LkLevel.eval, lkNatIMax]
        by_cases h : v.eval ρ = 0 <;> simp [h]
      · simp only [LkLevel.eval, lkNatIMax]
        by_cases h : v.eval ρ = 0
        · simp [h]
        · simp only [h, ↓reduceIte, Nat.max_def]
          split
          · exact Nat.le_antisymm (by exact Nat.le_refl _) (Nat.le_refl _)
          · exact False.elim (by
              have h1 : 1 ≤ v.eval ρ := Nat.pos_of_ne_zero h
              exact ‹¬ 1 ≤ v.eval ρ› h1)
    · rw [ite_eq_right hu01]
      by_cases heq : (u == v) = true
      · rw [ite_eq_left heq, beq_iff_eq.mp heq]
        simp only [lkNatIMax]
        by_cases h : v.eval ρ = 0 <;> simp [h]
      · rw [ite_eq_right heq]; rfl

/-- Exact semantic preservation of `lkLevelNormalizeLex` under every valuation `ρ`. -/
theorem lkLevelNormalizeLex_eval (ρ : LkName → Nat) (u : LkLevel) :
    (lkLevelNormalizeLex u).eval ρ = u.eval ρ := by
  have hmain : ∀ n (u : LkLevel), lkLevelSize u ≤ n →
      (lkLevelNormalizeLex u).eval ρ = u.eval ρ := by
    intro n
    induction n with
    | zero => intro u h; exact absurd h (Nat.not_le_of_gt (lkLevelSize_pos u))
    | succ n ih =>
      intro u hsz
      have hbaseSz := lkLevel_getLevelOffset_size_le u
      have huEval := lkLevel_eval_getOffset ρ u
      cases hb : u.getLevelOffset with
      | zero | param _ | mvar _ =>
        have hch : lkLevelIsAlreadyNormCheap u = true :=
          (lkLevelIsAlreadyNormCheap_iff_base u).mpr (by
            first | exact Or.inl hb | exact Or.inr (Or.inl ⟨_, hb⟩) | exact Or.inr (Or.inr ⟨_, hb⟩))
        rw [lkLevelNormalizeLex_of_cheap hch]
      | succ x => exact absurd hb (lkLevel_getLevelOffset_ne_succ u x)
      | max l1 l2 =>
        rw [hb] at hbaseSz
        simp only [lkLevelSize] at hbaseSz
        have h1 : lkLevelSize l1 ≤ n :=
          Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_add_right _ _))
            (Nat.le_trans hbaseSz hsz))
        have h2 : lkLevelSize l2 ≤ n :=
          Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_add_left _ _))
            (Nat.le_trans hbaseSz hsz))
        rw [lkLevelNormalizeLex_of_base_max hb]
        have hne : lkFlattenMax (lkLevelNormalizeLex l1) ++
            lkFlattenMax (lkLevelNormalizeLex l2) ≠ [] :=
          fun hc => lkFlattenMax_ne_nil _ (List.append_eq_nil_iff.mp hc).1
        rw [lkFinishMaxLex_eval ρ hne, lkListMaxEval_append, lkListMaxEval_flattenMax,
          lkListMaxEval_flattenMax, ih l1 h1, ih l2 h2, huEval, hb, LkLevel.eval]
      | imax l1 l2 =>
        rw [hb] at hbaseSz
        simp only [lkLevelSize] at hbaseSz
        have h1 : lkLevelSize l1 ≤ n :=
          Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_add_right _ _))
            (Nat.le_trans hbaseSz hsz))
        have h2 : lkLevelSize l2 ≤ n :=
          Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_add_left _ _))
            (Nat.le_trans hbaseSz hsz))
        cases hnz : l2.isNeverZero with
        | true =>
          rw [lkLevelNormalizeLex_of_base_imax_nz hb hnz, lkLevel_addOffset_eval]
          have hne : lkFlattenMax (lkLevelNormalizeLex l1) ++
              lkFlattenMax (lkLevelNormalizeLex l2) ≠ [] :=
            fun hc => lkFlattenMax_ne_nil _ (List.append_eq_nil_iff.mp hc).1
          rw [lkFinishMaxLex_eval ρ hne, Nat.add_zero, lkListMaxEval_append,
            lkListMaxEval_flattenMax, lkListMaxEval_flattenMax, ih l1 h1, ih l2 h2,
            huEval, hb, LkLevel.eval, lkNatIMax]
          have hpos : l2.eval ρ ≠ 0 := Nat.ne_of_gt (lkLevel_isNeverZero_sem ρ l2 hnz)
          simp [hpos]
        | false =>
          rw [lkLevelNormalizeLex_of_base_imax_not_nz hb hnz, lkLevel_addOffset_eval,
            lkMkIMaxAux_eval, ih l1 h1, ih l2 h2, huEval, hb, LkLevel.eval]
  exact hmain (lkLevelSize u) u (Nat.le_refl _)

/-! ### Lean `4.38.0` `Level.Canonical` (`LkLevel.canonLe`) Semantic Soundness -/

private def lkCanonPathPos (ρ : LkName → Nat) (path : List LkName) : Bool :=
  path.all (fun n => decide (0 < ρ n))

private theorem lkCanonPathPos_iff (ρ : LkName → Nat) (path : List LkName) :
    lkCanonPathPos ρ path = true ↔ ∀ n ∈ path, 0 < ρ n := by
  simp [lkCanonPathPos]

private def lkCanonAtomEval (ρ : LkName → Nat) (a : LkCanonAtom) : Nat :=
  if lkCanonPathPos ρ a.path = true then
    (match a.var with | none => 0 | some v => ρ v) + a.k
  else 0

private def lkCanonAtomsMax (ρ : LkName → Nat) : List LkCanonAtom → Nat
  | [] => 0
  | a :: as => Nat.max (lkCanonAtomEval ρ a) (lkCanonAtomsMax ρ as)

private def LkCanonAtomsWf (acc : List LkCanonAtom) : Prop :=
  ∀ a ∈ acc, ∀ v, a.var = some v → v ∈ a.path

private def LkCanonPathDom (path : List LkName) (acc : List LkCanonAtom) : Prop :=
  ∀ v ∈ path, ∃ a ∈ acc, a.var = some v ∧ ∀ n ∈ a.path, n ∈ path

private theorem lkCanonAtomsMax_append (ρ : LkName → Nat) (xs ys : List LkCanonAtom) :
    lkCanonAtomsMax ρ (xs ++ ys) = Nat.max (lkCanonAtomsMax ρ xs) (lkCanonAtomsMax ρ ys) := by
  induction xs with
  | nil => simp [lkCanonAtomsMax]
  | cons a as ih => simp only [List.cons_append, lkCanonAtomsMax, ih, Nat.max_assoc]

private theorem lkCanonAtomsMax_le_of_mem {ρ : LkName → Nat} :
    ∀ {xs : List LkCanonAtom} {a : LkCanonAtom}, a ∈ xs → lkCanonAtomEval ρ a ≤ lkCanonAtomsMax ρ xs
  | [], _, h => nomatch h
  | b :: bs, a, h => by
    rcases List.mem_cons.mp h with rfl | ha
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (lkCanonAtomsMax_le_of_mem ha) (Nat.le_max_right _ _)

private theorem lkCanonAtomsMax_le_iff {ρ : LkName → Nat} {b : Nat} :
    ∀ {xs : List LkCanonAtom}, (∀ a ∈ xs, lkCanonAtomEval ρ a ≤ b) → lkCanonAtomsMax ρ xs ≤ b
  | [], _ => Nat.zero_le _
  | a :: _as, h =>
    Nat.max_le.mpr
      ⟨h a List.mem_cons_self, lkCanonAtomsMax_le_iff fun x hx => h x (List.mem_cons_of_mem _ hx)⟩

private theorem lkCanonPathDom_mono {path : List LkName} {acc1 acc2 : List LkCanonAtom}
    (hsub : ∀ a ∈ acc1, a ∈ acc2) (hdom : LkCanonPathDom path acc1) :
    LkCanonPathDom path acc2 := fun v hv =>
  let ⟨a, ha, hvar, hp⟩ := hdom v hv
  ⟨a, hsub a ha, hvar, hp⟩

private theorem lkCanonPathDom_ge_var {ρ : LkName → Nat} {path : List LkName}
    {acc : List LkCanonAtom} (hdom : LkCanonPathDom path acc)
    (hpos : lkCanonPathPos ρ path = true) {v : LkName} (hv : v ∈ path) :
    ρ v ≤ lkCanonAtomsMax ρ acc := by
  obtain ⟨a, ha, hvar, hp⟩ := hdom v hv
  have hposA : lkCanonPathPos ρ a.path = true :=
    (lkCanonPathPos_iff ρ a.path).mpr fun n hn => (lkCanonPathPos_iff ρ path).mp hpos n (hp n hn)
  have hev : lkCanonAtomEval ρ a = ρ v + a.k := by
    unfold lkCanonAtomEval; rw [ite_eq_left hposA, hvar]
  exact Nat.le_trans (Nat.le_add_right (ρ v) a.k) (hev ▸ lkCanonAtomsMax_le_of_mem ha)

private theorem lkCanonAddConst_props (ρ : LkName → Nat) (k : Nat) (path : List LkName)
    (acc : List LkCanonAtom) (hwf : LkCanonAtomsWf acc) (hdom : LkCanonPathDom path acc) :
    (∀ a ∈ acc, a ∈ lkCanonAddConst k path acc) ∧
    LkCanonAtomsWf (lkCanonAddConst k path acc) ∧
    LkCanonPathDom path (lkCanonAddConst k path acc) ∧
    lkCanonAtomsMax ρ (lkCanonAddConst k path acc) =
      Nat.max (lkCanonAtomsMax ρ acc) (if lkCanonPathPos ρ path = true then k else 0) := by
  unfold lkCanonAddConst
  by_cases hskip : (decide (k = 0) || (decide (k = 1) && !path.isEmpty)) = true
  · simp only [hskip, ↓reduceIte]
    refine ⟨fun _ h => h, hwf, hdom, ?_⟩
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hskip
    by_cases hp : lkCanonPathPos ρ path = true
    · rw [ite_eq_left hp]
      rcases hskip with rfl | ⟨rfl, hne⟩
      · simp
      · cases path with
        | nil => simp at hne
        | cons v _ =>
          have hvpos := (lkCanonPathPos_iff ρ _).mp hp v List.mem_cons_self
          have hge := lkCanonPathDom_ge_var hdom hp List.mem_cons_self
          exact (Nat.max_eq_left (Nat.le_trans hvpos hge)).symm
    · rw [ite_eq_right hp]; simp
  · simp only [hskip, Bool.false_eq_true, ↓reduceIte]
    refine ⟨fun a ha => List.mem_append_left _ ha, ?_,
      lkCanonPathDom_mono (fun a ha => List.mem_append_left _ ha) hdom, ?_⟩
    · intro a ha v hv
      rcases List.mem_append.mp ha with ha1 | ha2
      · exact hwf a ha1 v hv
      · simp at ha2; subst ha2; cases hv
    · rw [lkCanonAtomsMax_append]
      simp only [lkCanonAtomsMax, Nat.max_zero]
      unfold lkCanonAtomEval
      by_cases hp : lkCanonPathPos ρ path = true
      · rw [ite_eq_left hp, ite_eq_left hp, Nat.zero_add]
      · rw [ite_eq_right hp, ite_eq_right hp]

private theorem lkCanonEmitVar_props (ρ : LkName → Nat) (v : LkName) (k : Nat)
    (path : List LkName) (acc : List LkCanonAtom)
    (hwf : LkCanonAtomsWf acc) (hdom : LkCanonPathDom path acc) :
    let acc' := lkCanonEmitVar v k path acc
    let path' := if path.contains v then path else path ++ [v]
    (∀ a ∈ acc, a ∈ acc') ∧
    LkCanonAtomsWf acc' ∧
    LkCanonPathDom path' acc' ∧
    lkCanonAtomsMax ρ acc' =
      Nat.max (lkCanonAtomsMax ρ acc) (if lkCanonPathPos ρ path = true then ρ v + k else 0) := by
  dsimp only
  unfold lkCanonEmitVar
  by_cases hcont : path.contains v = true
  · have hvmem : v ∈ path := by simpa using hcont
    simp only [hcont, ↓reduceIte]
    by_cases hk0 : k = 0
    · subst hk0; simp only [↓reduceIte]
      refine ⟨fun _ h => h, hwf, hdom, ?_⟩
      by_cases hp : lkCanonPathPos ρ path = true
      · rw [ite_eq_left hp, Nat.add_zero]
        exact (Nat.max_eq_left (lkCanonPathDom_ge_var hdom hp hvmem)).symm
      · rw [ite_eq_right hp]; simp
    · simp only [hk0, ↓reduceIte]
      refine ⟨fun a ha => List.mem_append_left _ ha, ?_,
        lkCanonPathDom_mono (fun a ha => List.mem_append_left _ ha) hdom, ?_⟩
      · intro a ha w hw
        rcases List.mem_append.mp ha with ha1 | ha2
        · exact hwf a ha1 w hw
        · simp at ha2; subst ha2; cases hw; exact hvmem
      · rw [lkCanonAtomsMax_append]; simp only [lkCanonAtomsMax, Nat.max_zero]
        unfold lkCanonAtomEval
        by_cases hp : lkCanonPathPos ρ path = true
        · rw [ite_eq_left hp]
        · rw [ite_eq_right hp]
  · simp only [hcont, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨hsub1, hwf1, hdom1, hmax1⟩ := lkCanonAddConst_props ρ k path acc hwf hdom
    refine ⟨fun a ha => List.mem_append_left _ (hsub1 a ha), ?_, ?_, ?_⟩
    · intro a ha w hw
      rcases List.mem_append.mp ha with ha1 | ha2
      · exact hwf1 a ha1 w hw
      · simp at ha2; subst ha2; cases hw; exact List.mem_append_right _ List.mem_cons_self
    · intro w hw
      rcases List.mem_append.mp hw with hw1 | hw2
      · obtain ⟨a, ha, hvar, hp⟩ := hdom1 w hw1
        exact ⟨a, List.mem_append_left _ ha, hvar, fun n hn => List.mem_append_left _ (hp n hn)⟩
      · simp at hw2; subst hw2
        exact ⟨⟨some w, k, path ++ [w]⟩, List.mem_append_right _ List.mem_cons_self, rfl,
          fun _ h => h⟩
    · rw [lkCanonAtomsMax_append, hmax1]; simp only [lkCanonAtomsMax, Nat.max_zero]
      rw [nat_max_assoc']
      congr 1
      unfold lkCanonAtomEval
      by_cases hp : lkCanonPathPos ρ path = true
      · simp only [hp, ↓reduceIte]
        by_cases hvz : ρ v = 0
        · have hnot : ¬ lkCanonPathPos ρ (path ++ [v]) = true := fun h => by
            have := (lkCanonPathPos_iff ρ _).mp h v (List.mem_append_right _ List.mem_cons_self)
            rw [hvz] at this; cases this
          rw [ite_eq_right hnot, hvz, Nat.zero_add, nat_max_zero']
        · have hpos' : lkCanonPathPos ρ (path ++ [v]) = true :=
            (lkCanonPathPos_iff ρ _).mpr fun n hn => by
              rcases List.mem_append.mp hn with h1 | h2
              · exact (lkCanonPathPos_iff ρ _).mp hp n h1
              · simp at h2; subst h2; exact Nat.pos_of_ne_zero hvz
          rw [ite_eq_left hpos']
          exact nat_max_eq_right' (Nat.le_add_left k (ρ v))
      · have hnot : ¬ lkCanonPathPos ρ (path ++ [v]) = true := fun h =>
          hp ((lkCanonPathPos_iff ρ _).mpr fun n hn =>
            (lkCanonPathPos_iff ρ _).mp h n (List.mem_append_left _ hn))
        simp only [hp, hnot, Bool.false_eq_true, ↓reduceIte, nat_max_zero']

private theorem lkNatIMax_max_right (u v1 v2 : Nat) :
    lkNatIMax u (Nat.max v1 v2) = Nat.max (lkNatIMax u v1) (lkNatIMax u v2) := by
  unfold lkNatIMax
  by_cases h1 : v1 = 0 <;> by_cases h2 : v2 = 0
  · simp [h1, h2]
  · simp only [h1, h2, Nat.zero_max, ↓reduceIte]
  · simp only [h1, h2, Nat.max_zero, ↓reduceIte]
  · have hne : Nat.max v1 v2 ≠ 0 := by
      intro hc; exact h1 (Nat.eq_zero_of_le_zero (hc ▸ Nat.le_max_left v1 v2))
    simp only [h1, h2, hne, ↓reduceIte]
    apply Nat.le_antisymm
    · exact Nat.max_le.mpr
        ⟨Nat.le_trans (Nat.le_max_left u v1) (Nat.le_max_left _ _),
         Nat.max_le.mpr
           ⟨Nat.le_trans (Nat.le_max_right u v1) (Nat.le_max_left _ _),
            Nat.le_trans (Nat.le_max_right u v2) (Nat.le_max_right _ _)⟩⟩
    · exact Nat.max_le.mpr
        ⟨Nat.max_le.mpr
           ⟨Nat.le_max_left _ _, Nat.le_trans (Nat.le_max_left v1 v2) (Nat.le_max_right _ _)⟩,
         Nat.max_le.mpr
           ⟨Nat.le_max_left _ _, Nat.le_trans (Nat.le_max_right v1 v2) (Nat.le_max_right _ _)⟩⟩

private theorem lkNatIMax_imax_right (u v1 v2 : Nat) :
    lkNatIMax u (lkNatIMax v1 v2) = Nat.max (lkNatIMax u v2) (lkNatIMax v1 v2) := by
  unfold lkNatIMax
  by_cases h2 : v2 = 0
  · simp [h2]
  · have hne : Nat.max v1 v2 ≠ 0 := fun hc =>
      h2 (Nat.eq_zero_of_le_zero (hc ▸ Nat.le_max_right v1 v2))
    simp only [h2, hne, ↓reduceIte]
    apply Nat.le_antisymm
    · exact Nat.max_le.mpr
        ⟨Nat.le_trans (Nat.le_max_left u v2) (Nat.le_max_left _ _),
         Nat.max_le.mpr
           ⟨Nat.le_trans (Nat.le_max_left v1 v2) (Nat.le_max_right _ _),
            Nat.le_trans (Nat.le_max_right v1 v2) (Nat.le_max_right _ _)⟩⟩
    · exact Nat.max_le.mpr
        ⟨Nat.max_le.mpr
           ⟨Nat.le_max_left _ _, Nat.le_trans (Nat.le_max_right v1 v2) (Nat.le_max_right _ _)⟩,
         Nat.max_le.mpr ⟨Nat.le_trans (Nat.le_max_left v1 v2) (Nat.le_max_right _ _),
          Nat.le_trans (Nat.le_max_right v1 v2) (Nat.le_max_right _ _)⟩⟩

private theorem lkCanonExpandPair_props (ρ : LkName → Nat) (l : LkLevel) :
    (∀ path k acc, LkCanonAtomsWf acc → LkCanonPathDom path acc →
      (∀ a ∈ acc, a ∈ (lkCanonExpandPair l).1 path k acc) ∧
      LkCanonAtomsWf ((lkCanonExpandPair l).1 path k acc) ∧
      LkCanonPathDom path ((lkCanonExpandPair l).1 path k acc) ∧
      lkCanonAtomsMax ρ ((lkCanonExpandPair l).1 path k acc) =
        Nat.max (lkCanonAtomsMax ρ acc)
          (if lkCanonPathPos ρ path = true then l.eval ρ + k else 0)) ∧
    (∀ (expU : List LkName → Nat → List LkCanonAtom → List LkCanonAtom) (uVal : Nat),
      (∀ path k acc, LkCanonAtomsWf acc → LkCanonPathDom path acc →
        (∀ a ∈ acc, a ∈ expU path k acc) ∧
        LkCanonAtomsWf (expU path k acc) ∧
        LkCanonPathDom path (expU path k acc) ∧
        lkCanonAtomsMax ρ (expU path k acc) =
          Nat.max (lkCanonAtomsMax ρ acc) (if lkCanonPathPos ρ path = true then uVal + k else 0)) →
      ∀ path k acc, LkCanonAtomsWf acc → LkCanonPathDom path acc →
        (∀ a ∈ acc, a ∈ (lkCanonExpandPair l).2 expU path k acc) ∧
        LkCanonAtomsWf ((lkCanonExpandPair l).2 expU path k acc) ∧
        LkCanonPathDom path ((lkCanonExpandPair l).2 expU path k acc) ∧
        lkCanonAtomsMax ρ ((lkCanonExpandPair l).2 expU path k acc) =
          Nat.max (lkCanonAtomsMax ρ acc)
            (if lkCanonPathPos ρ path = true then lkNatIMax uVal (l.eval ρ) + k else 0)) := by
  induction l with
  | zero =>
    refine ⟨fun path k acc hwf hdom => ?_, fun _ _ _ path k acc hwf hdom => ?_⟩
    · simpa [lkCanonExpandPair, LkLevel.eval] using lkCanonAddConst_props ρ k path acc hwf hdom
    · simpa [lkCanonExpandPair, LkLevel.eval, lkNatIMax] using
        lkCanonAddConst_props ρ k path acc hwf hdom
  | succ u ih =>
    refine ⟨fun path k acc hwf hdom => ?_, fun expU uVal hexp path k acc hwf hdom => ?_⟩
    · obtain ⟨hsub, hwf', hdom', hmax⟩ := ih.1 path (k + 1) acc hwf hdom
      refine ⟨hsub, hwf', hdom', ?_⟩
      simpa [lkCanonExpandPair, LkLevel.eval, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
        using hmax
    · obtain ⟨hsub1, hwf1, hdom1, hmax1⟩ := hexp path k acc hwf hdom
      obtain ⟨hsub2, hwf2, hdom2, hmax2⟩ := ih.1 path (k + 1) (expU path k acc) hwf1 hdom1
      refine ⟨fun a ha => hsub2 a (hsub1 a ha), hwf2, hdom2, ?_⟩
      dsimp only [lkCanonExpandPair]
      rw [hmax2, hmax1, nat_max_assoc']
      congr 1
      by_cases hp : lkCanonPathPos ρ path = true
      · simp only [hp, ↓reduceIte, LkLevel.eval, lkNatIMax, Nat.succ_ne_zero]
        rw [nat_max_add_right, Nat.add_assoc, Nat.add_comm 1 k]
      · simp only [hp, Bool.false_eq_true, ↓reduceIte, nat_max_zero']
  | max u v ihu ihv =>
    refine ⟨fun path k acc hwf hdom => ?_, fun expU uVal hexp path k acc hwf hdom => ?_⟩
    · obtain ⟨hsub1, hwf1, hdom1, hmax1⟩ := ihu.1 path k acc hwf hdom
      obtain ⟨hsub2, hwf2, hdom2, hmax2⟩ := ihv.1 path k _ hwf1 hdom1
      refine ⟨fun a ha => hsub2 a (hsub1 a ha), hwf2, hdom2, ?_⟩
      dsimp only [lkCanonExpandPair]
      rw [hmax2, hmax1, nat_max_assoc']
      congr 1
      by_cases hp : lkCanonPathPos ρ path = true
      · simp only [hp, ↓reduceIte, LkLevel.eval, nat_max_add_right]
      · simp only [hp, Bool.false_eq_true, ↓reduceIte, nat_max_zero']
    · obtain ⟨hsub1, hwf1, hdom1, hmax1⟩ := ihu.2 expU uVal hexp path k acc hwf hdom
      obtain ⟨hsub2, hwf2, hdom2, hmax2⟩ := ihv.2 expU uVal hexp path k _ hwf1 hdom1
      refine ⟨fun a ha => hsub2 a (hsub1 a ha), hwf2, hdom2, ?_⟩
      dsimp only [lkCanonExpandPair]
      rw [hmax2, hmax1, nat_max_assoc']
      congr 1
      by_cases hp : lkCanonPathPos ρ path = true
      · simp only [hp, ↓reduceIte, LkLevel.eval, lkNatIMax_max_right, nat_max_add_right]
      · simp only [hp, Bool.false_eq_true, ↓reduceIte, nat_max_zero']
  | imax u v ihu ihv =>
    refine ⟨fun path k acc hwf hdom => ?_, fun expU uVal hexp path k acc hwf hdom => ?_⟩
    · exact ihv.2 (lkCanonExpandPair u).1 (u.eval ρ) ihu.1 path k acc hwf hdom
    · obtain ⟨hsub1, hwf1, hdom1, hmax1⟩ := ihv.2 expU uVal hexp path k acc hwf hdom
      obtain ⟨hsub2, hwf2, hdom2, hmax2⟩ := ihv.2 (lkCanonExpandPair u).1 (u.eval ρ) ihu.1
        path k _ hwf1 hdom1
      refine ⟨fun a ha => hsub2 a (hsub1 a ha), hwf2, hdom2, ?_⟩
      dsimp only [lkCanonExpandPair]
      rw [hmax2, hmax1, nat_max_assoc']
      congr 1
      by_cases hp : lkCanonPathPos ρ path = true
      · simp only [hp, ↓reduceIte, LkLevel.eval, lkNatIMax_imax_right, nat_max_add_right]
      · simp only [hp, Bool.false_eq_true, ↓reduceIte, nat_max_zero']
  | param nm | mvar nm =>
    refine ⟨fun path k acc hwf hdom => ?_, fun expU uVal hexp path k acc hwf hdom => ?_⟩
    · obtain ⟨hsub, hwf', _, hmax⟩ := lkCanonEmitVar_props ρ nm k path acc hwf hdom
      exact ⟨hsub, hwf', lkCanonPathDom_mono hsub hdom, hmax⟩
    · obtain ⟨hsub1, hwf1, hdom1, hmax1⟩ := lkCanonEmitVar_props ρ nm k path acc hwf hdom
      let path' := if path.contains nm then path else path ++ [nm]
      obtain ⟨hsub2, hwf2, _, hmax2⟩ := hexp path' k (lkCanonEmitVar nm k path acc) hwf1 hdom1
      refine ⟨fun a ha => hsub2 a (hsub1 a ha), hwf2,
        lkCanonPathDom_mono (fun a ha => hsub2 a (hsub1 a ha)) hdom, ?_⟩
      dsimp only [lkCanonExpandPair]
      rw [hmax2, hmax1, nat_max_assoc']
      congr 1
      by_cases hp : lkCanonPathPos ρ path = true
      · simp only [hp, ↓reduceIte]
        by_cases hnm : ρ nm = 0
        · have hnot : ¬ lkCanonPathPos ρ path' = true := fun h => by
            have hmem : nm ∈ path' := by
              dsimp only [path']; split
              · next hc => exact List.mem_of_elem_eq_true hc
              · exact List.mem_append_right _ List.mem_cons_self
            have := (lkCanonPathPos_iff ρ _).mp h nm hmem; rw [hnm] at this; cases this
          simp only [hnot, Bool.false_eq_true, ↓reduceIte, nat_max_zero', LkLevel.eval, hnm,
            lkNatIMax, Nat.zero_add]
        · have hpos' : lkCanonPathPos ρ path' = true :=
            (lkCanonPathPos_iff ρ _).mpr fun n hn => by
              dsimp only [path'] at hn; split at hn
              · exact (lkCanonPathPos_iff ρ _).mp hp n hn
              · rcases List.mem_append.mp hn with h1 | h2
                · exact (lkCanonPathPos_iff ρ _).mp hp n h1
                · simp at h2; subst h2; exact Nat.pos_of_ne_zero hnm
          simp only [hpos', ↓reduceIte, LkLevel.eval, lkNatIMax, hnm]
          rw [nat_max_comm', ← nat_max_add_right]
      · have hnot : ¬ lkCanonPathPos ρ path' = true := fun h =>
          hp ((lkCanonPathPos_iff ρ _).mpr fun n hn =>
            (lkCanonPathPos_iff ρ _).mp h n (by
              dsimp only [path']; split
              · exact hn
              · exact List.mem_append_left _ hn))
        simp only [hp, hnot, Bool.false_eq_true, ↓reduceIte, nat_max_zero']

private theorem lkCanonAtom_le_sem (ρ : LkName → Nat) {a1 a2 : LkCanonAtom}
    (hwf2 : ∀ v, a2.var = some v → v ∈ a2.path) (hle : a1.le a2 = true) :
    lkCanonAtomEval ρ a1 ≤ lkCanonAtomEval ρ a2 := by
  have hsub : ∀ p2 p1, lkCanonPathSubset p2 p1 = true →
      lkCanonPathPos ρ p1 = true → lkCanonPathPos ρ p2 = true := fun p2 p1 hs hp =>
    (lkCanonPathPos_iff ρ p2).mpr fun n hn => by
      have hmem := List.all_eq_true.mp hs n hn
      exact (lkCanonPathPos_iff ρ p1).mp hp n (by simpa using hmem)
  unfold lkCanonAtomEval
  by_cases hp1 : lkCanonPathPos ρ a1.path = true
  · rw [ite_eq_left hp1]
    unfold LkCanonAtom.le at hle
    cases hv1 : a1.var <;> cases hv2 : a2.var <;> rw [hv1, hv2] at hle
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hle
      rw [ite_eq_left (hsub _ _ hle.2 hp1)]; simp [hle.1]
    · rename_i v2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hle
      have hp2 := hsub _ _ hle.2 hp1
      rw [ite_eq_left hp2]
      have hv2pos : 0 < ρ v2 := (lkCanonPathPos_iff ρ _).mp hp2 v2 (hwf2 v2 hv2)
      simp only [Nat.zero_add]; omega
    · cases hle
    · rename_i v1 v2
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hle
      rcases hle with ⟨⟨hveq, hk⟩, hps⟩
      subst hveq
      rw [ite_eq_left (hsub _ _ hps hp1)]
      exact Nat.add_le_add_left hk _
  · rw [ite_eq_right hp1]; exact Nat.zero_le _

/-- **Semantic soundness of Lean `4.38.0` `LkLevel.canonLe`:** if `l1.canonLe l2 = true`, then
`l1.eval ρ ≤ l2.eval ρ` under EVERY universe valuation `ρ : LkName → Nat`! -/
theorem lkLevel_canonLe_sem (ρ : LkName → Nat) (l1 l2 : LkLevel) (h : l1.canonLe l2 = true) :
    l1.eval ρ ≤ l2.eval ρ := by
  unfold LkLevel.canonLe at h
  have h1 := (lkCanonExpandPair_props ρ l1).1 [] 0 []
    (fun _ hc => nomatch hc) (fun _ hc => nomatch hc)
  have h2 := (lkCanonExpandPair_props ρ l2).1 [] 0 []
    (fun _ hc => nomatch hc) (fun _ hc => nomatch hc)
  have hev1 : lkCanonAtomsMax ρ (lkCanonExpand l1 [] 0 []) = l1.eval ρ := by
    have t := h1.2.2.2; unfold lkCanonExpand; simp [lkCanonAtomsMax, lkCanonPathPos] at t; exact t
  have hev2 : lkCanonAtomsMax ρ (lkCanonExpand l2 [] 0 []) = l2.eval ρ := by
    have t := h2.2.2.2; unfold lkCanonExpand; simp [lkCanonAtomsMax, lkCanonPathPos] at t; exact t
  rw [← hev1, ← hev2]
  refine lkCanonAtomsMax_le_iff fun a1 ha1 => ?_
  have hany := List.all_eq_true.mp h a1 ha1
  obtain ⟨a2, ha2, hle⟩ := List.any_eq_true.mp hany
  exact Nat.le_trans (lkCanonAtom_le_sem ρ (h2.2.1 a2 ha2) hle) (lkCanonAtomsMax_le_of_mem ha2)

/-- **Semantic soundness of Lean `4.38.0` `lkLevelIsGeqBool`:** `lkLevelIsGeqBool lu lv = true →
lv.eval ρ ≤ lu.eval ρ`. -/
theorem lkLevelIsGeqBool_sem (ρ : LkName → Nat) (lu lv : LkLevel)
    (h : lkLevelIsGeqBool lu lv = true) : lv.eval ρ ≤ lu.eval ρ := by
  unfold lkLevelIsGeqBool at h
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with (rfl | hgc) | hcan
  · exact Nat.le_refl _
  · have h1 := lkLevel_geqCore_sem ρ (lkLevelNormalizeLex lu) (lkLevelNormalizeLex lv) hgc
    rwa [lkLevelNormalizeLex_eval, lkLevelNormalizeLex_eval] at h1
  · have h1 := lkLevel_canonLe_sem ρ (lkLevelNormalizeLex lv) (lkLevelNormalizeLex lu) hcan
    rwa [lkLevelNormalizeLex_eval, lkLevelNormalizeLex_eval] at h1

/-- **Full Lean `4.38.0` `lk_level_is_equivalent` Semantic Soundness:** the exact boolean formula
returned by `lkLevelIsEquivalentSpec` implies `VLevel.Equiv l1 l2`! -/
theorem lkLevelEquivBool_sound {lps : List LkName} {lu lv : LkLevel} {l1 l2 : VLevel}
    (heq : ((lu == lv) || (lkLevelNormalizeLex lu == lkLevelNormalizeLex lv) ||
      (lkLevelIsGeqBool lu lv && lkLevelIsGeqBool lv lu)) = true)
    (h1 : lkLevelToVLevel lps lu = some l1) (h2 : lkLevelToVLevel lps lv = some l2) :
    l1.Equiv l2 := by
  intro σ
  rw [lkLevelToVLevel_eval_sigma σ h1, lkLevelToVLevel_eval_sigma σ h2]
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at heq
  rcases heq with (rfl | hnorm) | ⟨huv, hvu⟩
  · rfl
  · rw [← lkLevelNormalizeLex_eval (lkParamEnv lps σ) lu,
      ← lkLevelNormalizeLex_eval (lkParamEnv lps σ) lv, hnorm]
  · exact Nat.le_antisymm
      (lkLevelIsGeqBool_sem (lkParamEnv lps σ) lv lu hvu)
      (lkLevelIsGeqBool_sem (lkParamEnv lps σ) lu lv huv)

/-- **`LkExpr.eqv` Soundness for `TrExprS`:** binder-name/binder-info-invariant `LkExpr.eqv`
preserves structural `TrExprS` translation identically! -/
theorem trExprS_of_eqv {env : SpecVEnv} {lkenv : LkEnv} {lps : List LkName} {Δ : VLCtx}
    {ea eb : LkExpr} {v : VExpr}
    (heqv : ea.eqv eb = true) (htr : TrExprS env lkenv lps Δ eb v) :
    TrExprS env lkenv lps Δ ea v := by
  induction htr generalizing ea with
  | bvar hlu =>
    cases ea <;> simp [LkExpr.eqv, LkExpr.eqWith] at heqv
    subst heqv; exact .bvar hlu
  | fvar hlu =>
    cases ea <;> simp [LkExpr.eqv, LkExpr.eqWith] at heqv
    subst heqv; exact .fvar hlu
  | sort hl =>
    cases ea <;> simp [LkExpr.eqv, LkExpr.eqWith] at heqv
    subst heqv; exact .sort hl
  | const hus =>
    cases ea <;> simp [LkExpr.eqv, LkExpr.eqWith] at heqv
    rcases heqv with ⟨rfl, rfl⟩; exact .const hus
  | app _ _ ihf iha =>
    cases ea <;> simp [LkExpr.eqv, LkExpr.eqWith] at heqv
    exact .app (ihf heqv.1) (iha heqv.2)
  | lam _ _ iht ihb =>
    cases ea <;> simp [LkExpr.eqv, LkExpr.eqWith] at heqv
    exact .lam (iht heqv.1) (ihb heqv.2)
  | forallE _ _ iht ihb =>
    cases ea <;> simp [LkExpr.eqv, LkExpr.eqWith] at heqv
    exact .forallE (iht heqv.1) (ihb heqv.2)
  | letE _ _ htyT hvalT _ iht ihv ihb =>
    cases ea <;> simp [LkExpr.eqv, LkExpr.eqWith] at heqv
    exact .letE (iht heqv.1.1.2) (ihv heqv.1.2) htyT hvalT (ihb heqv.2)
  | lit =>
    cases ea <;> simp [LkExpr.eqv, LkExpr.eqWith] at heqv
    subst heqv; exact .lit
  | mdata _ ihe =>
    cases ea <;> simp [LkExpr.eqv, LkExpr.eqWith] at heqv
    exact .mdata (ihe heqv.2)
  | proj _ heT hproj ihe =>
    cases ea <;> simp [LkExpr.eqv, LkExpr.eqWith] at heqv
    rcases heqv with ⟨⟨rfl, rfl⟩, he⟩
    exact .proj (ihe he) heT hproj

/-- Declarative literal-prelude typing contract for `lk_lit_type`: `Nat` and `String` literals
are well-typed in `env` at their respective types `.const vNameNat []` / `.const vNameString []`,
both of which live in `Sort 1`. -/
structure EnvLitTypesOk (env : SpecVEnv) : Prop where
  nat_lit_hasType : ∀ U Γ n, env.HasType U Γ (trNatLit n) (.const vNameNat [])
  nat_type_sort : ∀ U Γ, env.HasType U Γ (.const vNameNat []) (.sort (.succ .zero))
  str_lit_hasType : ∀ U Γ bs, env.HasType U Γ (trStrLit bs) (.const vNameString [])
  str_type_sort : ∀ U Γ, env.HasType U Γ (.const vNameString []) (.sort (.succ .zero))

/-- Pure `TcInferPost` bridge for `lkLitTypePure l`. -/
theorem tcInferPost_of_litTypePure {env : SpecVEnv} {lkenv : LkEnv} {lps : List LkName}
    {denE : BitVec 64 → LkExpr → Prop} {Δ : VLCtx} {l : LkLiteral} {ty : BitVec 64}
    (hLit : EnvLitTypesOk env) (hden : denE ty (lkLitTypePure l)) :
    TcInferPost env lkenv lps denE Δ (.lit l) ty := by
  cases l with
  | natVal n =>
    have hnm : lkNameToVName (.str .anonymous [78, 97, 116]) = vNameNat := by
      dsimp only [lkNameToVName, vNameNat, VName.mkStr1]
      rw [byteArray_toList_eq_data_toList]; rfl
    have htrTy : TrExprS env lkenv lps Δ (lkLitTypePure (.natVal n)) (.const vNameNat []) := by
      unfold lkLitTypePure; rw [← hnm]; exact .const (us' := []) rfl
    exact ⟨lkLitTypePure (.natVal n), trNatLit n, .const vNameNat [], .succ .zero,
      hden, .lit htrTy (hLit.nat_lit_hasType lps.length Δ.toVCtx n),
      .lit, htrTy, hLit.nat_lit_hasType lps.length Δ.toVCtx n,
      hLit.nat_type_sort lps.length Δ.toVCtx⟩
  | strVal bs =>
    have hnm : lkNameToVName (.str .anonymous [83, 116, 114, 105, 110, 103]) = vNameString := by
      dsimp only [lkNameToVName, vNameString, VName.mkStr1]
      rw [byteArray_toList_eq_data_toList]; rfl
    have htrTy : TrExprS env lkenv lps Δ (lkLitTypePure (.strVal bs)) (.const vNameString []) := by
      unfold lkLitTypePure; rw [← hnm]; exact .const (us' := []) rfl
    exact ⟨lkLitTypePure (.strVal bs), trStrLit bs, .const vNameString [], .succ .zero,
      hden, .lit htrTy (hLit.str_lit_hasType lps.length Δ.toVCtx bs),
      .lit, htrTy, hLit.str_lit_hasType lps.length Δ.toVCtx bs,
      hLit.str_type_sort lps.length Δ.toVCtx⟩

/-! ## 2. `LkLiveHeapInvCore` Live-Object Predicates & Mutation Transitions -/

/-- Pointer `p` is null, a tagged scalar, or a live object in tracked heap `H`. -/
@[expose] def LkLiveObjAt (H : LkHeapMap) (p : BitVec 64) : Prop :=
  p = 0#64 ∨ isTaggedScalar p = true ∨ ∃ o, H p = some o

/-- Pointer `p` is safely decrementable in-place without freeing (`0`, tagged scalar, or live
object in `H` with `lkRcIsLastRef o.hdr.rc = false`). -/
@[expose] def LkDecNonFreeAt (H : LkHeapMap) (p : BitVec 64) : Prop :=
  p = 0#64 ∨ isTaggedScalar p = true ∨ ∃ o, H p = some o ∧ lkRcIsLastRef o.hdr.rc = false

theorem lkLiveObjAt_mono_on {S : BitVec 64 → Prop} {H H' : LkHeapMap}
    (hm : LkHeapLeOn S H H') {p : BitVec 64} (hS : S p) (h : LkLiveObjAt H p) :
    LkLiveObjAt H' p := by
  rcases h with rfl | hsc | ⟨o, ho⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl hsc)
  · obtain ⟨o', ho', _⟩ := hm p o hS ho
    exact Or.inr (Or.inr ⟨o', ho'⟩)

/-- Every heap `LkMpz` object in `H` satisfies the limb-count bound `< lkMaxMpzLimbs`
(required by `LkNatMem` / `lk_nat_size_in_bytes` / `lk_nat_beq`). -/
@[expose] def LkHeapMpzBounded (H : LkHeapMap) : Prop :=
  ∀ p o mpA mpS mpD ls lc, H p = some o → o.pay = .mpz mpA mpS mpD ls lc →
    ls.length < lkMaxMpzLimbs

theorem lkLiveObjAt_mono {H H' : LkHeapMap} (hm : H ⊆_heap H') {p : BitVec 64}
    (h : LkLiveObjAt H p) : LkLiveObjAt H' p :=
  lkLiveObjAt_mono_on (S := fun _ => True) hm.to_on trivial h

private theorem liveCtor_heap_some {H : LkHeapMap} {p : BitVec 64} {tag : Nat}
    {objs : List (BitVec 64)} {sc : List UInt8}
    (hc : LkTwoZoneCtor H LkPersistMap.empty p tag objs sc) :
    p ≠ 0#64 ∧ isTaggedScalar p = false ∧
    ∃ o, H p = some o ∧ o.hdr.tag.toNat = tag ∧ o.hdr.other.toNat = objs.length ∧
      o.pay = .ctor objs sc := by
  rcases hc with ⟨hne, hns, ⟨o, ho, ht, hoth, hp⟩ | ⟨_, hpers, _⟩⟩
  · exact ⟨hne, hns, o, ho, ht, hoth, hp⟩
  · cases hpers

theorem liveStrIn_liveObjAt {H : LkHeapMap} {p : BitVec 64} {bs : List UInt8}
    (h : LiveStrIn H p bs) : LkLiveObjAt H p := by
  rcases h with ⟨_, _, _, ⟨o, _, _, _, ho, _⟩ | ⟨_, _, _, _, hpers, _⟩⟩
  · exact Or.inr (Or.inr ⟨o, ho⟩)
  · cases hpers

theorem liveNatIn_liveObjAt {H : LkHeapMap} {p : BitVec 64} {n : Nat}
    (h : LiveNatIn H p n) : LkLiveObjAt H p := by
  rcases h with hden | hpers
  · rcases hden with ⟨_, hp⟩ | ⟨_, o, _, _, _, _, _, ho, _⟩
    · rw [hp]; exact Or.inr (Or.inl (by
        unfold isTaggedScalar lkBox
        have h1 : (((BitVec.ofNat 64 n <<< 1) ||| 1#64) &&& 1#64) = 1#64 := by
          apply BitVec.eq_of_getLsbD_eq; intro i hi
          cases i with
          | zero => simp
          | succ j =>
            have hj : (1#64 : BitVec 64).getLsbD (j + 1) = false := by simp [BitVec.getLsbD_one]
            simp [BitVec.getLsbD_and, hj]
        rw [h1]; rfl))
    · exact Or.inr (Or.inr ⟨o, ho⟩)
  · rcases hpers with ⟨_, _, _, _, hnone, _⟩; cases hnone

theorem liveNameIn_liveObjAt {H : LkHeapMap} {p : BitVec 64} {nm : LkName}
    (h : LiveNameIn H p nm) : LkLiveObjAt H p := by
  cases nm with
  | anonymous => rw [h]; exact Or.inr (Or.inl (by decide))
  | str _ _ | num _ _ =>
    rcases h with ⟨_, _, hc, _⟩
    obtain ⟨_, _, o, ho, _⟩ := liveCtor_heap_some hc
    exact Or.inr (Or.inr ⟨o, ho⟩)

theorem liveLpsIn_liveObjAt {H : LkHeapMap} {p : BitVec 64} {lps : List LkName}
    (h : LiveLpsIn H p lps) : LkLiveObjAt H p := by
  cases lps with
  | nil => rw [h]; exact Or.inr (Or.inl (by decide))
  | cons _ _ =>
    rcases h with ⟨_, _, hc, _⟩
    obtain ⟨_, _, o, ho, _⟩ := liveCtor_heap_some hc
    exact Or.inr (Or.inr ⟨o, ho⟩)

theorem liveLevelIn_liveObjAt {H : LkHeapMap} {p : BitVec 64} {u : LkLevel}
    (h : LiveLevelIn H p u) : LkLiveObjAt H p := by
  cases u with
  | zero => rw [h]; exact Or.inr (Or.inl (by decide))
  | succ _ | param _ | mvar _ =>
    rcases h with ⟨_, hc, _⟩
    obtain ⟨_, _, o, ho, _⟩ := liveCtor_heap_some hc
    exact Or.inr (Or.inr ⟨o, ho⟩)
  | max _ _ | imax _ _ =>
    rcases h with ⟨_, _, hc, _⟩
    obtain ⟨_, _, o, ho, _⟩ := liveCtor_heap_some hc
    exact Or.inr (Or.inr ⟨o, ho⟩)

theorem liveLitIn_liveObjAt {H : LkHeapMap} {p : BitVec 64} {l : LkLiteral}
    (h : LiveLitIn H p l) : LkLiveObjAt H p := by
  cases l with
  | natVal _ | strVal _ =>
    rcases h with ⟨_, hc, _⟩
    obtain ⟨_, _, o, ho, _⟩ := liveCtor_heap_some hc
    exact Or.inr (Or.inr ⟨o, ho⟩)

theorem liveExprIn_heap_some {H : LkHeapMap} {p : BitVec 64} {e : LkExpr}
    (h : LiveExprIn H p e) :
    p ≠ 0#64 ∧ isTaggedScalar p = false ∧ ∃ o, H p = some o := by
  cases e with
  | bvar _ | fvar _ | mvar _ | sort _ | lit _ =>
    rcases h with ⟨_, hc, _⟩; obtain ⟨hn, hns, o, ho, _⟩ := liveCtor_heap_some hc
    exact ⟨hn, hns, o, ho⟩
  | const _ _ | app _ _ | mdata _ _ =>
    rcases h with ⟨_, _, hc, _⟩; obtain ⟨hn, hns, o, ho, _⟩ := liveCtor_heap_some hc
    exact ⟨hn, hns, o, ho⟩
  | lam _ _ _ _ | forallE _ _ _ _ | proj _ _ _ =>
    rcases h with ⟨_, _, _, hc, _⟩; obtain ⟨hn, hns, o, ho, _⟩ := liveCtor_heap_some hc
    exact ⟨hn, hns, o, ho⟩
  | letE _ _ _ _ _ =>
    rcases h with ⟨_, _, _, _, hc, _⟩; obtain ⟨hn, hns, o, ho, _⟩ := liveCtor_heap_some hc
    exact ⟨hn, hns, o, ho⟩

theorem liveExprIn_liveObjAt {H : LkHeapMap} {p : BitVec 64} {e : LkExpr}
    (h : LiveExprIn H p e) : LkLiveObjAt H p :=
  Or.inr (Or.inr (liveExprIn_heap_some h).2.2)

/-! ### `lkHeapObjsMem` Replacement, Extraction, & `LkLiveHeapInvCore` Transitions -/

private theorem lkHeapObjsMem_replace {H : LkHeapMap} :
    ∀ {addrs : List (BitVec 64)} {p : BitVec 64} {o o' : LkHeapObj} {m : Mem 64},
      addrs.Nodup → p ∈ addrs → H p = some o → lkHeapObjsMem H addrs m →
      ∃ R, (o.atPtr p ⋆ R) m ∧
        ∀ m', (o'.atPtr p ⋆ R) m' → lkHeapObjsMem (H.insert p o') addrs m'
  | [], _, _, _, _, _, hmem, _, _ => nomatch hmem
  | a :: as, p, o, o', m, hnd, hmem, ho, hm => by
    have hnd' := List.nodup_cons.mp hnd
    have hcongr : ∀ {H1 H2 : LkHeapMap} {xs : List (BitVec 64)},
        (∀ x ∈ xs, H1 x = H2 x) → lkHeapObjsMem H1 xs = lkHeapObjsMem H2 xs := by
      intro H1 H2 xs heq
      induction xs with
      | nil => rfl
      | cons y ys ihy =>
        funext m0; dsimp only [lkHeapObjsMem]
        rw [heq y List.mem_cons_self, ihy fun z hz => heq z (List.mem_cons_of_mem _ hz)]
    dsimp only [lkHeapObjsMem] at hm
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · rw [ho] at hm
      refine ⟨lkHeapObjsMem H as, hm, fun m' hm' => ?_⟩
      dsimp only [lkHeapObjsMem]
      rw [show (H.insert p o') p = some o' by simp [LkHeapMap.insert]]
      have heq : lkHeapObjsMem (H.insert p o') as = lkHeapObjsMem H as :=
        hcongr fun x hx => by
          have hne : x ≠ p := fun h => hnd'.1 (h ▸ hx)
          simp [LkHeapMap.insert, hne]
      rwa [heq]
    · have hne : a ≠ p := fun h => hnd'.1 (h ▸ hmem')
      obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hm
      obtain ⟨R, hR, hrep⟩ := lkHeapObjsMem_replace hnd'.2 hmem' ho h2
      have hcomb : (o.atPtr p ⋆ (Eq m1 ⋆ R)) m := by
        have h0 : (Eq m1 ⋆ (o.atPtr p ⋆ R)) m := sep_iff.mpr ⟨m1, m2, hu, hd, rfl, hR⟩
        fperm h0
      refine ⟨Eq m1 ⋆ R, hcomb, fun m' hm' => ?_⟩
      have h0 : (Eq m1 ⋆ (o'.atPtr p ⋆ R)) m' := by fperm hm'
      obtain ⟨m1', m2', hu', hd', hm1', hm2'⟩ := sep_iff.mp h0
      subst hm1'
      dsimp only [lkHeapObjsMem]
      rw [show (H.insert p o') a = H a by simp [LkHeapMap.insert, hne]]
      exact sep_iff.mpr ⟨m1, m2', hu', hd', h1, hrep m2' hm2'⟩

private theorem lkObjPayload_wf_hdr_congr {h1 h2 : LeanObjHdr} {cap : Nat} {pay : LkObjPayload}
    (ht : h1.tag = h2.tag) (hoth : h1.other = h2.other) (hwf : pay.Wf h1 cap) :
    pay.Wf h2 cap := by
  cases pay <;> simp only [LkObjPayload.Wf] at hwf ⊢ <;> (try rw [← ht]) <;>
    (try rw [← hoth]) <;> exact hwf

private theorem lkLiveHeapInvCore_rc_step {rt p : BitVec 64} {H : LkHeapMap} {o : LkHeapObj}
    {hdr' : LeanObjHdr} {F : Mem 64 → Prop} {m : Mem 64}
    (hcore : (LkLiveHeapInvCore rt H ⋆ F) m) (ho : H p = some o)
    (hrc' : hdr'.rc ≠ 0#32) (ht : hdr'.tag = o.hdr.tag) (hoth : hdr'.other = o.hdr.other)
    (hcs : hdr'.csSz = o.hdr.csSz) :
    ∃ R, (LeanObjHdr.bytesRep.atPtr p o.hdr ⋆ R) m ∧
      ∀ m', (LeanObjHdr.bytesRep.atPtr p hdr' ⋆ R) m' →
        (LkLiveHeapInvCore rt (H.insert p { o with hdr := hdr' }) ⋆ F) m' := by
  obtain ⟨mC, mF, huCF, hdCF, ⟨regs, live, rm, addrs, hnd, hdom, hwf, hmC⟩, hF⟩ := sep_iff.mp hcore
  have hmem : p ∈ addrs := (hdom p).mp ⟨o, ho⟩
  obtain ⟨mM, mO, huMO, hdMO, hM, hO⟩ := sep_iff.mp hmC
  obtain ⟨RO, hRO, hrepO⟩ := lkHeapObjsMem_replace (o' := { o with hdr := hdr' }) hnd hmem ho hO
  dsimp only [LkHeapObj.atPtr] at hRO
  have hcomb : (LeanObjHdr.bytesRep.atPtr p o.hdr ⋆
      (o.pay.atPtr p o.cap ⋆ RO ⋆ Eq mM ⋆ F)) m := by
    have h1 : ((Eq mM ⋆ ((LeanObjHdr.bytesRep.atPtr p o.hdr ⋆ o.pay.atPtr p o.cap) ⋆ RO)) ⋆ F) m :=
      sep_iff.mpr ⟨mC, mF, huCF, hdCF, sep_iff.mpr ⟨mM, mO, huMO, hdMO, rfl, hRO⟩, hF⟩
    fperm h1
  refine ⟨o.pay.atPtr p o.cap ⋆ RO ⋆ Eq mM ⋆ F, hcomb, fun m' hm' => ?_⟩
  have h1 : ((Eq mM ⋆ (({ o with hdr := hdr' }).atPtr p ⋆ RO)) ⋆ F) m' := by
    dsimp only [LkHeapObj.atPtr]; fperm hm'
  obtain ⟨mC', mF', hu', hd', hC', hF'⟩ := sep_iff.mp h1
  obtain ⟨mM', mO', hu2, hd2, hmM', hO'⟩ := sep_iff.mp hC'
  subst hmM'
  refine sep_iff.mpr ⟨mC', mF', hu', hd',
    ⟨regs, live, rm, addrs, hnd, ?_, ?_, sep_iff.mpr ⟨mM, mO', hu2, hd2, hM, hrepO mO' hO'⟩⟩, hF'⟩
  · intro q
    by_cases hqp : q = p
    · subst hqp; simp [LkHeapMap.insert, hmem]
    · simp [LkHeapMap.insert, hqp, hdom q]
  · intro q oq hq
    by_cases hqp : q = p
    · subst hqp; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq; subst hq
      have w := hwf q o ho
      refine ⟨w.1, w.2.1, w.2.2.1, hrc', w.2.2.2.2.1,
        lkObjPayload_wf_hdr_congr ht.symm hoth.symm w.2.2.2.2.2.1, ?_, w.2.2.2.2.2.2.2⟩
      intro objs sc hpay
      simpa [hcs] using w.2.2.2.2.2.2.1 objs sc hpay
    · simp only [LkHeapMap.insert, hqp, ↓reduceIte] at hq
      exact hwf q oq hq

/-- **`lkIncSpec` Transition over `LkLiveHeapInvCore rt H`:** for ANY `LkLiveObjAt H o`,
compiled `lk_inc(o)` preserves `LkLiveHeapInvCore rt H ⋆ F` with `H' = H.incAtN o 1` and
`H ⊆_heap H'`. -/
theorem lkLiveHeapInvCore_inc_step {rt o : BitVec 64} {H : LkHeapMap} {F : Mem 64 → Prop}
    {m : Mem 64} {Q : Post []} {X : XPost}
    (hobj : LkLiveObjAt H o) (hm : (LkLiveHeapInvCore rt H ⋆ F) m)
    (hQ : ∀ m', (LkLiveHeapInvCore rt (H.incAtN o 1) ⋆ F) m' → Q () m') :
    lkIncSpec (o, ()) m Q X := by
  dsimp only [lkIncSpec]
  by_cases hskip : o = 0#64 ∨ isTaggedScalar o = true
  · rw [ite_eq_left hskip]
    have hnone : H o = none := by
      cases ho : H o with
      | none => rfl
      | some obj =>
        have hwf := lkLiveHeapInv_wf (lkLiveHeapInv_of_core hm) o obj ho
        rcases hskip with h0 | hsc
        · exact absurd h0 hwf.1
        · rw [hwf.2] at hsc; cases hsc
    have heq : H.incAtN o 1 = H := by unfold LkHeapMap.incAtN; rw [hnone]
    exact hQ m (heq.symm ▸ hm)
  · rw [ite_eq_right hskip]
    rcases hobj with h0 | hsc | ⟨obj, hobj⟩
    · exact absurd (Or.inl h0) hskip
    · exact absurd (Or.inr hsc) hskip
    · have hrc0 : obj.hdr.rc ≠ 0#32 := by
        obtain ⟨_, _, _, _, ⟨_, _, _, _, _, _, hwf, _⟩, _⟩ := sep_iff.mp hm
        exact (hwf o obj hobj).2.2.2.1
      have hrc' := lkIncRcN_never_zero obj.hdr 1 hrc0
      have hflds : (lkIncRcN obj.hdr 1).tag = obj.hdr.tag ∧
          (lkIncRcN obj.hdr 1).other = obj.hdr.other ∧
          (lkIncRcN obj.hdr 1).csSz = obj.hdr.csSz := by
        unfold lkIncRcN
        split
        · exact ⟨rfl, rfl, rfl⟩
        · split
          · split <;> exact ⟨rfl, rfl, rfl⟩
          · split
            · exact ⟨rfl, rfl, rfl⟩
            · split <;> exact ⟨rfl, rfl, rfl⟩
      obtain ⟨R, hR, hrep⟩ := lkLiveHeapInvCore_rc_step hm hobj hrc' hflds.1 hflds.2.1 hflds.2.2
      refine ⟨obj.hdr, R, hR, fun m' hm' => ?_⟩
      have hincEq : H.incAtN o 1 = H.insert o { obj with hdr := lkIncRcN obj.hdr 1 } := by
        unfold LkHeapMap.incAtN; rw [hobj]
      exact hQ m' (hincEq ▸ hrep m' hm')

/-- **Non-Freeing `lkDecCoreSpec` Transition over `LkLiveHeapInvCore rt H`:** for ANY
`LkDecNonFreeAt H o` (`0`, scalar, or shared/sticky object with `lkRcIsLastRef = false`),
compiled `lk_dec(rt, o)` preserves `LkLiveHeapInvCore rt H ⋆ F` with exact `H.decSharedAt o`! -/
theorem lkLiveHeapInvCore_dec_nonfree_step {rt o : BitVec 64} {H : LkHeapMap} {F : Mem 64 → Prop}
    {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hobj : LkDecNonFreeAt H o) (hm : (LkLiveHeapInvCore rt H ⋆ F) m)
    (hQ : ∀ r m', (LkLiveHeapInvCore rt (H.decSharedAt o) ⋆ F) m' → Q (r, ()) m') :
    lkDecCoreSpec (rt, o, ()) m Q X := by
  right; dsimp only [lkDecNonFreeSpec]
  by_cases hskip : o = 0#64 ∨ isTaggedScalar o = true
  · rw [ite_eq_left hskip]
    have hnone : H o = none := by
      cases ho : H o with
      | none => rfl
      | some obj =>
        have hwf := lkLiveHeapInv_wf (lkLiveHeapInv_of_core hm) o obj ho
        rcases hskip with h0 | hsc
        · exact absurd h0 hwf.1
        · rw [hwf.2] at hsc; cases hsc
    have heq : H.decSharedAt o = H := by unfold LkHeapMap.decSharedAt; rw [hnone]
    exact hQ 0#32 m (heq.symm ▸ hm)
  · rw [ite_eq_right hskip]
    rcases hobj with h0 | hsc | ⟨obj, hobj, hnotLast⟩
    · exact absurd (Or.inl h0) hskip
    · exact absurd (Or.inr hsc) hskip
    · have hrc0 : obj.hdr.rc ≠ 0#32 := by
        obtain ⟨_, _, _, _, ⟨_, _, _, _, _, _, hwf, _⟩, _⟩ := sep_iff.mp hm
        exact (hwf o obj hobj).2.2.2.1
      have hrc' := lkDecRc1_never_zero obj.hdr hrc0
      have hflds : (lkDecRc1 obj.hdr).tag = obj.hdr.tag ∧
          (lkDecRc1 obj.hdr).other = obj.hdr.other ∧
          (lkDecRc1 obj.hdr).csSz = obj.hdr.csSz := by
        unfold lkDecRc1
        split
        · exact ⟨rfl, rfl, rfl⟩
        · split <;> exact ⟨rfl, rfl, rfl⟩
      obtain ⟨R, hR, hrep⟩ := lkLiveHeapInvCore_rc_step hm hobj hrc' hflds.1 hflds.2.1 hflds.2.2
      refine ⟨obj.hdr, R, hnotLast, hR, fun m' hm' => ?_⟩
      have hdecEq : H.decSharedAt o = H.insert o { obj with hdr := lkDecRc1 obj.hdr } := by
        unfold LkHeapMap.decSharedAt; rw [hobj]
      exact hQ 0#32 m' (hdecEq ▸ hrep m' hm')

/-- Fresh constructor insertion into `LkLiveHeapInvCore rt H` after `lk_alloc_ctor` /
`lk_level_mk_succ` / `lk_expr_mk_sort` / `lk_name_mk_str` / `lk_expr_mk_const`! -/
theorem lkLiveHeapInvCore_alloc_obj {rt p : BitVec 64} {H : LkHeapMap}
    {regs' : List RegionEntry} {live : AllocMap} {rm : LkRtMeta}
    {addrs : List (BitVec 64)} {eo : LkHeapObj} {F : Mem 64 → Prop} {m' : Mem 64}
    (hnd : addrs.Nodup) (hdom : ∀ q, (∃ o, H q = some o) ↔ q ∈ addrs)
    (hwf : ∀ q o, H q = some o →
      q ≠ 0#64 ∧ isTaggedScalar q = false ∧ q.toNat % 16 = 0 ∧
      o.hdr.rc ≠ 0#32 ∧ live q = some o.cap ∧ o.pay.Wf o.hdr o.cap ∧
      LkObjCsSzWf o ∧
      (∀ mpD lcap, o.pay.mpzBuf? = some (mpD, lcap) →
        mpD ≠ 0#64 ∧ mpD ≠ q ∧ live mpD = some lcap))
    (hp0 : p ≠ 0#64) (hns : isTaggedScalar p = false) (hal : p.toNat % 16 = 0)
    (hrc : eo.hdr.rc ≠ 0#32) (hliveNone : live p = none)
    (heoWf : eo.pay.Wf eo.hdr eo.cap) (heoCs : LkObjCsSzWf eo)
    (heoMpz : eo.pay.mpzBuf? = none)
    (hm' : (MultiHeapInv rt regs' (live.insert p eo.cap) ⋆
      lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
      eo.atPtr p ⋆ lkHeapObjsMem H addrs ⋆ F) m') :
    H p = none ∧ H ⊆_heap H.insert p eo ∧
    (LkLiveHeapInvCore rt (H.insert p eo) ⋆ F) m' := by
  have hHnone : H p = none := by
    cases hp : H p with
    | none => rfl
    | some o =>
      have hl := (hwf p o hp).2.2.2.2.1
      rw [hliveNone] at hl; cases hl
  have hpNotMem : p ∉ addrs := fun hm => by
    obtain ⟨o, ho⟩ := (hdom p).mpr hm; rw [hHnone] at ho; cases ho
  refine ⟨hHnone, lkHeapLe_of_alloc hHnone, ?_⟩
  have hcongr : lkHeapObjsMem (H.insert p eo) addrs = lkHeapObjsMem H addrs := by
    suffices ∀ xs : List (BitVec 64), p ∉ xs →
        lkHeapObjsMem (H.insert p eo) xs = lkHeapObjsMem H xs from
      this addrs hpNotMem
    intro xs hnot
    induction xs with
    | nil => rfl
    | cons y ys ih =>
      funext m0; dsimp only [lkHeapObjsMem]
      have hne : y ≠ p := fun h => hnot (h ▸ List.mem_cons_self)
      rw [show (H.insert p eo) y = H y by simp [LkHeapMap.insert, hne],
        ih fun hm => hnot (List.mem_cons_of_mem _ hm)]
  have hcoreMem : ((MultiHeapInv rt regs' (live.insert p eo.cap) ⋆
      lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
      lkHeapObjsMem (H.insert p eo) (p :: addrs)) ⋆ F) m' := by
    dsimp only [lkHeapObjsMem]
    rw [show (H.insert p eo) p = some eo by simp [LkHeapMap.insert], hcongr]
    fperm hm'
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hcoreMem
  refine sep_iff.mpr ⟨m1, m2, hu, hd,
    ⟨regs', live.insert p eo.cap,
      { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat }, p :: addrs,
      List.nodup_cons.mpr ⟨hpNotMem, hnd⟩, ?_, ?_, h1⟩, h2⟩
  · intro q
    by_cases hqp : q = p
    · subst hqp; simp [LkHeapMap.insert]
    · simp [LkHeapMap.insert, hqp, hdom q]
  · intro q oq hq
    by_cases hqp : q = p
    · subst hqp; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq; subst hq
      refine ⟨hp0, hns, hal, hrc, by simp [AllocMap.insert], heoWf, heoCs, ?_⟩
      intro _ _ hc; rw [heoMpz] at hc; cases hc
    · simp only [LkHeapMap.insert, hqp, ↓reduceIte] at hq
      have w := hwf q oq hq
      refine ⟨w.1, w.2.1, w.2.2.1, w.2.2.2.1, by simp [AllocMap.insert, hqp, w.2.2.2.2.1],
        w.2.2.2.2.2.1, w.2.2.2.2.2.2.1, fun mpD lcap hmb => ?_⟩
      have wm := w.2.2.2.2.2.2.2 mpD lcap hmb
      have hmpNe : mpD ≠ p := fun hc => by rw [hc, hliveNone] at wm; cases wm.2.2
      exact ⟨wm.1, wm.2.1, by simp [AllocMap.insert, hmpNe, wm.2.2]⟩

/-! ## 3. Read-Only Extraction Bridges from `LkLiveHeapInvCore` / `LkLiveHeapInv` -/

theorem lkLiveHeapInv_extract_hdr {rt p : BitVec 64} {H : LkHeapMap} {o : LkHeapObj} {m : Mem 64}
    (hinv : LkLiveHeapInv rt H m) (ho : H p = some o) :
    ∃ R, (LeanObjHdr.bytesRep.atPtr p o.hdr ⋆ R) m := by
  obtain ⟨F, hobj⟩ := lkLiveHeapInv_obj_sep hinv ho
  dsimp only [LkHeapObj.atPtr] at hobj
  exact ⟨o.pay.atPtr p o.cap ⋆ F, by fperm hobj⟩

private theorem array64_extract_at :
    ∀ {base : BitVec 64} {xs : List (BitVec 64)} {i : Nat} (hi : i < xs.length)
      {F : Mem 64 → Prop} {m : Mem 64},
      (array64 base xs ⋆ F) m →
      ∃ R, (cell64 (base + BitVec.ofNat 64 (i * 8)) (xs[i]'hi) ⋆ R) m
  | _, [], _, hi, _, _, _ => nomatch hi
  | base, x :: xs, 0, _, F, m, hm => by
    rw [array64_cons] at hm
    simp only [Nat.zero_mul, BitVec.add_zero, List.getElem_cons_zero]
    exact ⟨array64 (base + 8#64) xs ⋆ F, by fperm hm⟩
  | base, x :: xs, i + 1, hi, F, m, hm => by
    rw [array64_cons] at hm
    obtain ⟨R, hR⟩ := array64_extract_at (base := base + 8#64) (xs := xs) (i := i)
      (Nat.lt_of_succ_lt_succ hi) (F := cell64 base x ⋆ F) (by fperm hm)
    have ha : base + 8#64 + BitVec.ofNat 64 (i * 8) = base + BitVec.ofNat 64 ((i + 1) * 8) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 1
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega
    rw [ha] at hR
    exact ⟨R, hR⟩

private theorem bv32_shl3_eq {idx : BitVec 32} (hlt : idx.toNat < 256) :
    idx.setWidth 64 <<< 3 = BitVec.ofNat 64 (idx.toNat * 8) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : idx.toNat < 2 ^ 64),
    Nat.shiftLeft_eq, show 2 ^ 3 = 8 from rfl,
    Nat.mod_eq_of_lt (by omega : idx.toNat * 8 < 2 ^ 64)]

theorem lkLiveHeapInv_extract_ctor_field {rt o : BitVec 64} {idx : BitVec 32}
    {H : LkHeapMap} {obj : LkHeapObj} {objs : List (BitVec 64)} {sc : List UInt8} {m : Mem 64}
    (hinv : LkLiveHeapInv rt H m) (ho : H o = some obj) (hpay : obj.pay = .ctor objs sc)
    (hi : idx.toNat < objs.length) :
    ∃ R, (cell64 (o + 8#64 + (idx.setWidth 64 <<< 3)) (objs[idx.toNat]'hi) ⋆ R) m := by
  obtain ⟨F, hobj⟩ := lkLiveHeapInv_obj_sep hinv ho
  have hwO : obj.pay.Wf obj.hdr obj.cap := by
    rcases hinv with ⟨_, hsep⟩
    obtain ⟨_, _, _, _, ⟨_, _, _, _, _, _, hwf, _⟩, _⟩ := sep_iff.mp hsep
    exact (hwf o obj ho).2.2.2.2.2.1
  dsimp only [LkHeapObj.atPtr] at hobj
  rw [hpay] at hobj hwO
  have hlt256 : idx.toNat < 256 := Nat.lt_of_lt_of_le hi (Nat.le_trans hwO.2.2.1 (by decide))
  dsimp only [LkObjPayload.atPtr] at hobj
  obtain ⟨R, hR⟩ := array64_extract_at (base := o + 8#64) (xs := objs) (i := idx.toNat) hi
    (by fperm hobj)
  rw [bv32_shl3_eq hlt256]
  exact ⟨R, hR⟩

theorem lkLiveHeapInv_extract_expr_data {rt p : BitVec 64} {H : LkHeapMap} {e : LkExpr}
    {m : Mem 64} (hinv : LkLiveHeapInv rt H m) (he : LiveExprIn H p e) :
    ∃ (hdr : LeanObjHdr) (R : Mem 64 → Prop),
      (LeanObjHdr.bytesRep.atPtr p hdr ⋆
        cell64 (p + 8#64 + (hdr.other.setWidth 64 <<< 3)) e.data ⋆ R) m := by
  have hctor : ∃ (tag : Nat) (objs : List (BitVec 64)) (tail : List UInt8),
      LkTwoZoneCtor H LkPersistMap.empty p tag objs (scalarToBytes i64 e.data ++ tail) := by
    cases e with
    | bvar _ => rcases he with ⟨a, hc, _, _⟩; exact ⟨0, [a], [], by simpa using hc⟩
    | fvar _ => rcases he with ⟨a, hc, _⟩; exact ⟨1, [a], [], by simpa using hc⟩
    | mvar _ => rcases he with ⟨a, hc, _⟩; exact ⟨2, [a], [], by simpa using hc⟩
    | sort _ => rcases he with ⟨a, hc, _, _⟩; exact ⟨3, [a], [], by simpa using hc⟩
    | const _ _ => rcases he with ⟨a, b, hc, _, _, _⟩; exact ⟨4, [a, b], [], by simpa using hc⟩
    | app _ _ => rcases he with ⟨a, b, hc, _, _⟩; exact ⟨5, [a, b], [], by simpa using hc⟩
    | lam _ _ _ bi =>
      rcases he with ⟨a, b, c, hc, _, _, _⟩; exact ⟨6, [a, b, c], [bi.toU8.toNat.toUInt8], hc⟩
    | forallE _ _ _ bi =>
      rcases he with ⟨a, b, c, hc, _, _, _⟩; exact ⟨7, [a, b, c], [bi.toU8.toNat.toUInt8], hc⟩
    | letE _ _ _ _ nd =>
      rcases he with ⟨a, b, c, d, hc, _, _, _, _⟩
      exact ⟨8, [a, b, c, d], [if nd then 1 else 0], hc⟩
    | lit _ => rcases he with ⟨a, hc, _⟩; exact ⟨9, [a], [], by simpa using hc⟩
    | mdata _ _ => rcases he with ⟨a, b, hc, _, _⟩; exact ⟨10, [a, b], [], by simpa using hc⟩
    | proj _ _ _ =>
      rcases he with ⟨a, b, c, hc, _, _, _⟩; exact ⟨11, [a, b, c], [], by simpa using hc⟩
  obtain ⟨_, objs, tail, hc⟩ := hctor
  obtain ⟨_, _, o, ho, _, hoth, hpay⟩ := liveCtor_heap_some hc
  obtain ⟨F, hobj⟩ := lkLiveHeapInv_obj_sep hinv ho
  have hwO : o.pay.Wf o.hdr o.cap := by
    rcases hinv with ⟨_, hsep⟩
    obtain ⟨_, _, _, _, ⟨_, _, _, _, _, _, hwf, _⟩, _⟩ := sep_iff.mp hsep
    exact (hwf p o ho).2.2.2.2.2.1
  dsimp only [LkHeapObj.atPtr] at hobj
  rw [hpay] at hobj hwO
  have hfit : (scalarToBytes i64 e.data).length + tail.length ≤ 2 ^ 64 := by
    have h4 := hwO.2.2.2.1; have h5 := hwO.2.2.2.2
    simp only [List.length_append] at h4; omega
  dsimp only [LkObjPayload.atPtr] at hobj
  rw [show bytes (p + BitVec.ofNat 64 (8 + objs.length * 8)) (scalarToBytes i64 e.data ++ tail) =
      (cell64 (p + BitVec.ofNat 64 (8 + objs.length * 8)) e.data ⋆
       bytes (p + BitVec.ofNat 64 (8 + objs.length * 8) +
         BitVec.ofNat 64 (scalarToBytes i64 e.data).length) tail) from
    eq_append_At _ _ _ hfit] at hobj
  have hoff : p + 8#64 + (o.hdr.other.setWidth 64 <<< 3) =
      p + BitVec.ofNat 64 (8 + objs.length * 8) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    have hlt := o.hdr.other.isLt
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : o.hdr.other.toNat < 2 ^ 64),
      Nat.shiftLeft_eq, show 2 ^ 3 = 8 from rfl, hoth,
      Nat.mod_eq_of_lt (by omega : 8 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : objs.length * 8 < 2 ^ 64)]
  rw [← hoff] at hobj
  exact ⟨o.hdr, _, by fperm hobj⟩

private theorem bytes_sc64 (a v : BitVec 64) : bytes a (scalarToBytes i64 v) = cell64 a v := rfl

private theorem liveLevelIn_nonzero_ctor {H : LkHeapMap} {p : BitVec 64} {u : LkLevel}
    (hne : u ≠ .zero) (hu : LiveLevelIn H p u) :
    ∃ (tag : Nat) (objs : List (BitVec 64)),
      LkTwoZoneCtor H LkPersistMap.empty p tag objs (scalarToBytes i64 u.data) := by
  cases u with
  | zero => exact absurd rfl hne
  | succ _ => rcases hu with ⟨a, hc, _⟩; exact ⟨1, [a], hc⟩
  | max _ _ => rcases hu with ⟨a, b, hc, _, _⟩; exact ⟨2, [a, b], hc⟩
  | imax _ _ => rcases hu with ⟨a, b, hc, _, _⟩; exact ⟨3, [a, b], hc⟩
  | param _ => rcases hu with ⟨a, hc, _⟩; exact ⟨4, [a], hc⟩
  | mvar _ => rcases hu with ⟨a, hc, _⟩; exact ⟨5, [a], hc⟩

theorem lkLiveHeapInv_extract_level_data {rt p : BitVec 64} {H : LkHeapMap} {u : LkLevel}
    {m : Mem 64} (hinv : LkLiveHeapInv rt H m) (hu : LiveLevelIn H p u) :
    lkLevelDataAt p u.data m := by
  by_cases hz : u = .zero
  · subst hz; rw [hu]; dsimp only [lkLevelDataAt, LkLevel.data]
    rw [ite_eq_left (by decide)]; decide
  · obtain ⟨_, objs, hc⟩ := liveLevelIn_nonzero_ctor hz hu
    obtain ⟨_, hns, o, ho, _, hoth, hpay⟩ := liveCtor_heap_some hc
    obtain ⟨F, hobj⟩ := lkLiveHeapInv_obj_sep hinv ho
    dsimp only [LkHeapObj.atPtr] at hobj
    rw [hpay] at hobj
    dsimp only [LkObjPayload.atPtr] at hobj
    rw [bytes_sc64] at hobj
    have hoff : p + 8#64 + (o.hdr.other.setWidth 64 <<< 3) =
        p + BitVec.ofNat 64 (8 + objs.length * 8) := by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
      have hlt := o.hdr.other.isLt
      rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : o.hdr.other.toNat < 2 ^ 64),
        Nat.shiftLeft_eq, show 2 ^ 3 = 8 from rfl, hoth,
        Nat.mod_eq_of_lt (by omega : 8 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : objs.length * 8 < 2 ^ 64)]
    dsimp only [lkLevelDataAt]; rw [ite_eq_right (by simp [hns])]
    rw [← hoff] at hobj
    exact ⟨o.hdr, _, by fperm hobj⟩

/-! ### `LkLiveHeapInv` to `LkNatMem`, `LkNatPairCompat`, `lk*MemAt`, & `lkAppSpineMem` -/

private theorem lkHeapObjsMem_ext1 {H : LkHeapMap} :
    ∀ {xs : List (BitVec 64)} {q : BitVec 64} {oq : LkHeapObj} {mx : Mem 64},
      q ∈ xs → H q = some oq → lkHeapObjsMem H xs mx → ∃ R, (oq.atPtr q ⋆ R) mx
  | [], _, _, _, h, _, _ => nomatch h
  | b :: bs, q, oq, mx, hq, hoq, hmx => by
    dsimp only [lkHeapObjsMem] at hmx
    rcases List.mem_cons.mp hq with rfl | hq'
    · rw [hoq] at hmx; exact ⟨lkHeapObjsMem H bs, hmx⟩
    · obtain ⟨m1, m2, hu, hd, _, h2⟩ := sep_iff.mp hmx
      obtain ⟨R, hR⟩ := lkHeapObjsMem_ext1 hq' hoq h2
      have h0 : (Eq m1 ⋆ (oq.atPtr q ⋆ R)) mx := sep_iff.mpr ⟨m1, m2, hu, hd, rfl, hR⟩
      exact ⟨Eq m1 ⋆ R, by fperm h0⟩

private theorem lkNatMem_small_sep {p : BitVec 64} {n : Nat} {P : Mem 64 → Prop} {m : Mem 64}
    (hsm : n ≤ lkMaxSmallNat) (hp : p = lkBox (BitVec.ofNat 64 n)) (hm : P m) :
    (LkNatMem p n ⋆ P) m := by
  have h1 : (emp ⋆ P) m := by rw [sep_comm, sep_emp]; exact hm
  exact sep_mono (fun _ he => by unfold LkNatMem; rw [ite_eq_left hsm]; exact ⟨hp, he⟩) h1

theorem lkLiveHeapInv_to_natMem {rt p : BitVec 64} {H : LkHeapMap} {n : Nat} {m : Mem 64}
    (hinv : LkLiveHeapInv rt H m) (hmpz : LkHeapMpzBounded H) (hn : LiveNatIn H p n) :
    ∃ R, (LkNatMem p n ⋆ R) m := by
  rcases hn with hden | hpers
  · rcases hden with ⟨hsm, hp⟩ | ⟨hgt, o, mpAlloc, mpSize, mpD, limbs, limbCap, ho, _, hpay,
      hmpD, hsz, hpos, htop, hval⟩
    · exact ⟨Eq m, lkNatMem_small_sep hsm hp rfl⟩
    · have hwfAll : isTaggedScalar p = false ∧ o.pay.Wf o.hdr o.cap := by
        rcases hinv with ⟨_, hsep⟩
        obtain ⟨_, _, _, _, ⟨_, _, _, _, _, _, hwf, _⟩, _⟩ := sep_iff.mp hsep
        exact ⟨(hwf p o ho).2.1, (hwf p o ho).2.2.2.2.2.1⟩
      obtain ⟨F, hobj⟩ := lkLiveHeapInv_obj_sep hinv ho
      obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hobj
      refine ⟨F, sep_iff.mpr ⟨m1, m2, hu, hd, ?_, h2⟩⟩
      unfold LkNatMem; rw [ite_eq_right (Nat.not_le.mpr hgt)]
      exact ⟨o, mpAlloc, mpSize, mpD, limbs, limbCap, hwfAll.1, hpay, hwfAll.2,
        hmpD, hsz, hmpz p o mpAlloc mpSize mpD limbs limbCap ho hpay, hpos, htop, hval, h1⟩
  · rcases hpers with ⟨_, _, _, _, hnone, _⟩; cases hnone

/-- Any `LkHeapObjsMem H addrs` yields disjoint extraction of any two distinct heap objects! -/
theorem lkHeapObjsMem_sep2 {H : LkHeapMap} :
    ∀ {addrs : List (BitVec 64)} {p1 p2 : BitVec 64} {o1 o2 : LkHeapObj} {m : Mem 64},
      addrs.Nodup → p1 ≠ p2 → p1 ∈ addrs → p2 ∈ addrs →
      H p1 = some o1 → H p2 = some o2 → lkHeapObjsMem H addrs m →
      ∃ R, (o1.atPtr p1 ⋆ o2.atPtr p2 ⋆ R) m
  | [], _, _, _, _, _, _, _, h1, _, _, _, _ => nomatch h1
  | a :: as, p1, p2, o1, o2, m, hnd, hne, hm1, hm2, ho1, ho2, hm => by
    have hnd' := List.nodup_cons.mp hnd
    dsimp only [lkHeapObjsMem] at hm
    rcases List.mem_cons.mp hm1 with rfl | hm1'
    · rcases List.mem_cons.mp hm2 with hEq | hm2'
      · exact absurd hEq.symm hne
      · rw [ho1] at hm
        obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hm
        obtain ⟨R, hR⟩ := lkHeapObjsMem_ext1 hm2' ho2 h2
        have h0 : (o1.atPtr p1 ⋆ (o2.atPtr p2 ⋆ R)) m := sep_iff.mpr ⟨m1, m2, hu, hd, h1, hR⟩
        exact ⟨R, by fperm h0⟩
    · rcases List.mem_cons.mp hm2 with rfl | hm2'
      · rw [ho2] at hm
        obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hm
        obtain ⟨R, hR⟩ := lkHeapObjsMem_ext1 hm1' ho1 h2
        have h0 : (o2.atPtr p2 ⋆ (o1.atPtr p1 ⋆ R)) m := sep_iff.mpr ⟨m1, m2, hu, hd, h1, hR⟩
        exact ⟨R, by fperm h0⟩
      · obtain ⟨m1, m2, hu, hd, _, h2⟩ := sep_iff.mp hm
        obtain ⟨R, hR⟩ := lkHeapObjsMem_sep2 hnd'.2 hne hm1' hm2' ho1 ho2 h2
        have h0 : (Eq m1 ⋆ (o1.atPtr p1 ⋆ o2.atPtr p2 ⋆ R)) m :=
          sep_iff.mpr ⟨m1, m2, hu, hd, rfl, hR⟩
        exact ⟨Eq m1 ⋆ R, by fperm h0⟩

theorem lkHeapObjsMem_to_natMem {H : LkHeapMap} {addrs : List (BitVec 64)} {F : Mem 64 → Prop}
    {m : Mem 64} (hdom : ∀ q, (∃ o, H q = some o) ↔ q ∈ addrs)
    (hWfH : LkHeapWf H) (hwf : ∀ q o, H q = some o → o.pay.Wf o.hdr o.cap)
    (hmpz : LkHeapMpzBounded H)
    (hm : (lkHeapObjsMem H addrs ⋆ F) m) {p : BitVec 64} {n : Nat} (hn : LiveNatIn H p n) :
    ∃ R, (LkNatMem p n ⋆ R) m := by
  rcases hn with hden | hpers
  · rcases hden with ⟨hsm, hp⟩ | ⟨hgt, o, mpAlloc, mpSize, mpD, limbs, limbCap, ho, _, hpay,
      hmpD, hsz, hpos, htop, hval⟩
    · exact ⟨Eq m, lkNatMem_small_sep hsm hp rfl⟩
    · obtain ⟨mO, mF, hu, hd, hO, hF⟩ := sep_iff.mp hm
      obtain ⟨R, hR⟩ := lkHeapObjsMem_ext1 ((hdom p).mp ⟨o, ho⟩) ho hO
      have hcomb : (o.atPtr p ⋆ (R ⋆ F)) m := by
        have h0 : ((o.atPtr p ⋆ R) ⋆ F) m := sep_iff.mpr ⟨mO, mF, hu, hd, hR, hF⟩
        fperm h0
      obtain ⟨m1, m2, hu1, hd1, h1, h2⟩ := sep_iff.mp hcomb
      refine ⟨R ⋆ F, sep_iff.mpr ⟨m1, m2, hu1, hd1, ?_, h2⟩⟩
      unfold LkNatMem; rw [ite_eq_right (Nat.not_le.mpr hgt)]
      exact ⟨o, mpAlloc, mpSize, mpD, limbs, limbCap, (hWfH p o ho).2, hpay, hwf p o ho,
        hmpD, hsz, hmpz p o mpAlloc mpSize mpD limbs limbCap ho hpay, hpos, htop, hval, h1⟩
  · rcases hpers with ⟨_, _, _, _, hnone, _⟩; cases hnone

theorem lkHeapObjsMem_to_natPairCompat {H : LkHeapMap} {addrs : List (BitVec 64)}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hnd : addrs.Nodup) (hdom : ∀ q, (∃ o, H q = some o) ↔ q ∈ addrs)
    (hWfH : LkHeapWf H) (hwfPay : ∀ q o, H q = some o → o.pay.Wf o.hdr o.cap)
    (hmpz : LkHeapMpzBounded H) (hm : (lkHeapObjsMem H addrs ⋆ F) m) :
    LkNatPairCompat (LiveNatIn H) m := by
  refine ⟨fun p1 p2 k1 k2 h1 h2 => ?_, fun p k1 k2 h1 h2 => liveNatIn_func hWfH h1 h2⟩
  by_cases heq : p1 = p2
  · subst heq
    have hk : k1 = k2 := liveNatIn_func hWfH h1 h2; subst hk
    obtain ⟨R, hR⟩ := lkHeapObjsMem_to_natMem hdom hWfH hwfPay hmpz hm h1
    exact ⟨R, sep_mono (fun _ hx => Or.inl ⟨rfl, rfl, hx⟩) hR⟩
  · rcases h1 with hden1 | ⟨_, _, _, _, hc, _⟩
    · rcases h2 with hden2 | ⟨_, _, _, _, hc, _⟩
      · rcases hden1 with ⟨hs1, hp1⟩ | ⟨hgt1, o1, ma1, ms1, md1, l1, lc1, ho1, htag1, hpay1,
          hmd1, hsz1, hp1', ht1, hv1⟩
        · obtain ⟨R, hR⟩ := lkHeapObjsMem_to_natMem hdom hWfH hwfPay hmpz hm (Or.inl hden2)
          have h0 : ((LkNatMem p1 k1 ⋆ LkNatMem p2 k2) ⋆ R) m := by
            rw [sep_assoc]; exact lkNatMem_small_sep hs1 hp1 hR
          exact ⟨R, sep_mono (fun _ hx => Or.inr hx) h0⟩
        · rcases hden2 with ⟨hs2, hp2⟩ | ⟨hgt2, o2, ma2, ms2, md2, l2, lc2, ho2, _, hpay2,
            hmd2, hsz2, hp2', ht2, hv2⟩
          · obtain ⟨R, hR⟩ := lkHeapObjsMem_to_natMem hdom hWfH hwfPay hmpz hm
              (Or.inl (Or.inr ⟨hgt1, o1, ma1, ms1, md1, l1, lc1, ho1, htag1, hpay1,
                hmd1, hsz1, hp1', ht1, hv1⟩))
            have h0 : ((LkNatMem p1 k1 ⋆ LkNatMem p2 k2) ⋆ R) m := by
              have h1' : (LkNatMem p2 k2 ⋆ (LkNatMem p1 k1 ⋆ R)) m :=
                lkNatMem_small_sep hs2 hp2 hR
              fperm h1'
            exact ⟨R, sep_mono (fun _ hx => Or.inr hx) h0⟩
          · obtain ⟨mO, mF, hu, hd, hO, hF⟩ := sep_iff.mp hm
            obtain ⟨R, hR⟩ := lkHeapObjsMem_sep2 hnd heq ((hdom p1).mp ⟨o1, ho1⟩)
              ((hdom p2).mp ⟨o2, ho2⟩) ho1 ho2 hO
            have h0 : ((o1.atPtr p1 ⋆ o2.atPtr p2) ⋆ (R ⋆ F)) m := by
              have h' : ((o1.atPtr p1 ⋆ o2.atPtr p2 ⋆ R) ⋆ F) m :=
                sep_iff.mpr ⟨mO, mF, hu, hd, hR, hF⟩
              fperm h'
            refine ⟨R ⋆ F, sep_mono (fun mx hmx => Or.inr ?_) h0⟩
            obtain ⟨m1, m2, hu1, hd1, h1', h2'⟩ := sep_iff.mp hmx
            refine sep_iff.mpr ⟨m1, m2, hu1, hd1, ?_, ?_⟩
            · unfold LkNatMem; rw [ite_eq_right (Nat.not_le.mpr hgt1)]
              exact ⟨o1, ma1, ms1, md1, l1, lc1, (hWfH p1 o1 ho1).2, hpay1, hwfPay p1 o1 ho1,
                hmd1, hsz1, hmpz p1 o1 ma1 ms1 md1 l1 lc1 ho1 hpay1, hp1', ht1, hv1, h1'⟩
            · unfold LkNatMem; rw [ite_eq_right (Nat.not_le.mpr hgt2)]
              exact ⟨o2, ma2, ms2, md2, l2, lc2, (hWfH p2 o2 ho2).2, hpay2, hwfPay p2 o2 ho2,
                hmd2, hsz2, hmpz p2 o2 ma2 ms2 md2 l2 lc2 ho2 hpay2, hp2', ht2, hv2, h2'⟩
      · cases hc
    · cases hc

theorem lkHeapObjsMem_to_stringMemAt {H : LkHeapMap} {addrs : List (BitVec 64)}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hdom : ∀ q, (∃ o, H q = some o) ↔ q ∈ addrs)
    (hwfPay : ∀ q o, H q = some o → o.pay.Wf o.hdr o.cap)
    (hm : (lkHeapObjsMem H addrs ⋆ F) m) {p : BitVec 64} {bs : List UInt8}
    (hs : LiveStrIn H p bs) :
    lkStringMemAt p bs m := by
  rcases hs with ⟨_, _, hfit, ⟨o, sz, arrCap, ulen, ho, _, hpay, hsz⟩ | ⟨_, _, _, _, hpers, _⟩⟩
  · obtain ⟨mO, mF, hu, hd, hO, hF⟩ := sep_iff.mp hm
    obtain ⟨R, hR⟩ := lkHeapObjsMem_ext1 ((hdom p).mp ⟨o, ho⟩) ho hO
    have hwf := hwfPay p o ho; rw [hpay] at hwf
    have hcomb : (o.atPtr p ⋆ (R ⋆ F)) m := by
      have h0 : ((o.atPtr p ⋆ R) ⋆ F) m := sep_iff.mpr ⟨mO, mF, hu, hd, hR, hF⟩
      fperm h0
    dsimp only [LkHeapObj.atPtr] at hcomb; rw [hpay, hsz] at hcomb
    dsimp only [LkObjPayload.atPtr] at hcomb
    rw [show bytes (p + 32#64) (bs ++ [0]) =
        (bytes (p + 32#64) bs ⋆ bytes (p + 32#64 + BitVec.ofNat 64 bs.length) [0]) from
      eq_append_At _ _ _ (by simp; omega)] at hcomb
    exact ⟨hfit, _, by fperm hcomb⟩
  · cases hpers

private theorem lkHeapObjsMem_ctor_extract {H : LkHeapMap} {addrs : List (BitVec 64)}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hdom : ∀ q, (∃ o, H q = some o) ↔ q ∈ addrs)
    (hwfPay : ∀ q o, H q = some o → o.pay.Wf o.hdr o.cap)
    (hm : (lkHeapObjsMem H addrs ⋆ F) m) {p : BitVec 64} {tag : Nat}
    {objs : List (BitVec 64)} {sc : List UInt8}
    (hc : LkTwoZoneCtor H LkPersistMap.empty p tag objs sc) :
    p ≠ 0#64 ∧ isTaggedScalar p = false ∧
    ∃ (hdr : LeanObjHdr) (R : Mem 64 → Prop),
      hdr.tag = BitVec.ofNat 8 tag ∧ hdr.other = BitVec.ofNat 8 objs.length ∧
      8 + objs.length * 8 + sc.length ≤ 2 ^ 64 ∧
      (LeanObjHdr.bytesRep.atPtr p hdr ⋆ array64 (p + 8#64) objs ⋆
        bytes (p + BitVec.ofNat 64 (8 + objs.length * 8)) sc ⋆ R) m := by
  obtain ⟨hne, hns, o, ho, ht, hoth, hpay⟩ := liveCtor_heap_some hc
  obtain ⟨mO, mF, hu, hd, hO, hF⟩ := sep_iff.mp hm
  obtain ⟨R, hR⟩ := lkHeapObjsMem_ext1 ((hdom p).mp ⟨o, ho⟩) ho hO
  have hwf := hwfPay p o ho; rw [hpay] at hwf
  have hcomb : (o.atPtr p ⋆ (R ⋆ F)) m := by
    have h0 : ((o.atPtr p ⋆ R) ⋆ F) m := sep_iff.mpr ⟨mO, mF, hu, hd, hR, hF⟩
    fperm h0
  dsimp only [LkHeapObj.atPtr] at hcomb; rw [hpay] at hcomb
  dsimp only [LkObjPayload.atPtr] at hcomb
  have htEq : o.hdr.tag = BitVec.ofNat 8 tag := by
    apply BitVec.eq_of_toNat_eq; rw [ht, BitVec.toNat_ofNat]
    have := o.hdr.tag.isLt; rw [ht] at this; exact (Nat.mod_eq_of_lt this).symm
  have hoEq : o.hdr.other = BitVec.ofNat 8 objs.length := by
    apply BitVec.eq_of_toNat_eq; rw [hoth, BitVec.toNat_ofNat]
    have := o.hdr.other.isLt; rw [hoth] at this; exact (Nat.mod_eq_of_lt this).symm
  exact ⟨hne, hns, o.hdr, _, htEq, hoEq, Nat.le_trans hwf.2.2.2.1 hwf.2.2.2.2, by fperm hcomb⟩

theorem lkHeapObjsMem_to_nameMemAt {H : LkHeapMap} {addrs : List (BitVec 64)}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hdom : ∀ q, (∃ o, H q = some o) ↔ q ∈ addrs)
    (hwfPay : ∀ q o, H q = some o → o.pay.Wf o.hdr o.cap)
    (hm : (lkHeapObjsMem H addrs ⋆ F) m) {nm : LkName} {p : BitVec 64}
    (h : LiveNameIn H p nm) :
    lkNameMemAt (LiveNatIn H) m nm p := by
  induction nm generalizing p with
  | anonymous => exact h
  | str pre s ih =>
    rcases h with ⟨pp, sp, hc, hpre, hs⟩
    obtain ⟨_, hns, hdr, R, ht, _, _, hmem⟩ := lkHeapObjsMem_ctor_extract hdom hwfPay hm hc
    rw [array64_cons, array64_cons, array64_nil, bytes_sc64,
      show p + 8#64 + 8 = p + 16#64 by rw [BitVec.add_assoc]; rfl,
      show p + BitVec.ofNat 64 (8 + [pp, sp].length * 8) = p + 24#64 from rfl] at hmem
    exact ⟨hns, hdr, pp, sp, _, ht, by fperm hmem, ih hpre,
      lkHeapObjsMem_to_stringMemAt hdom hwfPay hm hs⟩
  | num pre k ih =>
    rcases h with ⟨pp, np, hc, hpre, hk⟩
    obtain ⟨_, hns, hdr, R, ht, _, _, hmem⟩ := lkHeapObjsMem_ctor_extract hdom hwfPay hm hc
    rw [array64_cons, array64_cons, array64_nil, bytes_sc64,
      show p + 8#64 + 8 = p + 16#64 by rw [BitVec.add_assoc]; rfl,
      show p + BitVec.ofNat 64 (8 + [pp, np].length * 8) = p + 24#64 from rfl] at hmem
    exact ⟨hns, hdr, pp, np, _, ht, by fperm hmem, ih hpre, hk⟩

theorem lkHeapObjsMem_to_levelMemAt {H : LkHeapMap} {addrs : List (BitVec 64)}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hdom : ∀ q, (∃ o, H q = some o) ↔ q ∈ addrs)
    (hwfPay : ∀ q o, H q = some o → o.pay.Wf o.hdr o.cap)
    (hm : (lkHeapObjsMem H addrs ⋆ F) m) {u : LkLevel} {p : BitVec 64}
    (h : LiveLevelIn H p u) :
    lkLevelMemAt (LiveNatIn H) m u p := by
  induction u generalizing p with
  | zero => exact h
  | succ u ih =>
    rcases h with ⟨up, hc, hu⟩
    obtain ⟨_, hns, hdr, R, ht, hoth, _, hmem⟩ := lkHeapObjsMem_ctor_extract hdom hwfPay hm hc
    rw [array64_cons, array64_nil, bytes_sc64,
      show p + BitVec.ofNat 64 (8 + [up].length * 8) = p + 16#64 from rfl] at hmem
    exact ⟨hns, hdr, up, _, ht, hoth, by fperm hmem, ih hu⟩
  | max u v ihu ihv =>
    rcases h with ⟨up, vp, hc, hu, hv⟩
    obtain ⟨_, hns, hdr, R, ht, hoth, _, hmem⟩ := lkHeapObjsMem_ctor_extract hdom hwfPay hm hc
    rw [array64_cons, array64_cons, array64_nil, bytes_sc64,
      show p + 8#64 + 8 = p + 16#64 by rw [BitVec.add_assoc]; rfl,
      show p + BitVec.ofNat 64 (8 + [up, vp].length * 8) = p + 24#64 from rfl] at hmem
    exact ⟨hns, hdr, up, vp, _, ht, hoth, by fperm hmem, ihu hu, ihv hv⟩
  | imax u v ihu ihv =>
    rcases h with ⟨up, vp, hc, hu, hv⟩
    obtain ⟨_, hns, hdr, R, ht, hoth, _, hmem⟩ := lkHeapObjsMem_ctor_extract hdom hwfPay hm hc
    rw [array64_cons, array64_cons, array64_nil, bytes_sc64,
      show p + 8#64 + 8 = p + 16#64 by rw [BitVec.add_assoc]; rfl,
      show p + BitVec.ofNat 64 (8 + [up, vp].length * 8) = p + 24#64 from rfl] at hmem
    exact ⟨hns, hdr, up, vp, _, ht, hoth, by fperm hmem, ihu hu, ihv hv⟩
  | param nm =>
    rcases h with ⟨np, hc, hnm⟩
    obtain ⟨_, hns, hdr, R, ht, hoth, _, hmem⟩ := lkHeapObjsMem_ctor_extract hdom hwfPay hm hc
    rw [array64_cons, array64_nil, bytes_sc64,
      show p + BitVec.ofNat 64 (8 + [np].length * 8) = p + 16#64 from rfl] at hmem
    exact ⟨hns, hdr, np, _, ht, hoth, by fperm hmem,
      lkHeapObjsMem_to_nameMemAt hdom hwfPay hm hnm⟩
  | mvar nm =>
    rcases h with ⟨np, hc, hnm⟩
    obtain ⟨_, hns, hdr, R, ht, hoth, _, hmem⟩ := lkHeapObjsMem_ctor_extract hdom hwfPay hm hc
    rw [array64_cons, array64_nil, bytes_sc64,
      show p + BitVec.ofNat 64 (8 + [np].length * 8) = p + 16#64 from rfl] at hmem
    exact ⟨hns, hdr, np, _, ht, hoth, by fperm hmem,
      lkHeapObjsMem_to_nameMemAt hdom hwfPay hm hnm⟩

theorem lkHeapObjsMem_to_listMemAt {α : Type} {H : LkHeapMap} {addrs : List (BitVec 64)}
    {F : Mem 64 → Prop} {m : Mem 64}
    {R1 : α → BitVec 64 → Prop} {R2 : BitVec 64 → α → Prop}
    (hdom : ∀ q, (∃ o, H q = some o) ↔ q ∈ addrs)
    (hwfPay : ∀ q o, H q = some o → o.pay.Wf o.hdr o.cap)
    (hm : (lkHeapObjsMem H addrs ⋆ F) m)
    (hStep : ∀ a q, R1 a q → R2 q a) :
    ∀ {xs : List α} {p : BitVec 64},
      LkListRealizes H LkPersistMap.empty R1 xs p → lkListMemAt R2 m xs p
  | [], _, h => h
  | x :: xs, p, ⟨hp, tp, hc, hx, htl⟩ => by
    obtain ⟨_, hns, hdr, R, ht, _, _, hmem⟩ := lkHeapObjsMem_ctor_extract hdom hwfPay hm hc
    rw [array64_cons, array64_cons, array64_nil,
      show p + 8#64 + 8 = p + 16#64 by rw [BitVec.add_assoc]; rfl] at hmem
    exact ⟨hns, hdr, hp, tp, _, ht, by fperm hmem, hStep x hp hx,
      lkHeapObjsMem_to_listMemAt hdom hwfPay hm hStep htl⟩

theorem lkHeapObjsMem_to_literalMemAt {H : LkHeapMap} {addrs : List (BitVec 64)}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hdom : ∀ q, (∃ o, H q = some o) ↔ q ∈ addrs)
    (hwfPay : ∀ q o, H q = some o → o.pay.Wf o.hdr o.cap)
    (hm : (lkHeapObjsMem H addrs ⋆ F) m) {l : LkLiteral} {p : BitVec 64}
    (h : LiveLitIn H p l) :
    lkLiteralMemAt (LiveNatIn H) m l p := by
  cases l with
  | natVal n =>
    rcases h with ⟨np, hc, hn⟩
    obtain ⟨_, hns, hdr, R, ht, _, _, hmem⟩ := lkHeapObjsMem_ctor_extract hdom hwfPay hm hc
    rw [array64_cons, array64_nil] at hmem
    exact ⟨hns, hdr, np, _, ht, by fperm hmem, hn⟩
  | strVal bs =>
    rcases h with ⟨sp, hc, hs⟩
    obtain ⟨_, hns, hdr, R, ht, _, _, hmem⟩ := lkHeapObjsMem_ctor_extract hdom hwfPay hm hc
    rw [array64_cons, array64_nil] at hmem
    exact ⟨hns, hdr, sp, _, ht, by fperm hmem, lkHeapObjsMem_to_stringMemAt hdom hwfPay hm hs⟩

/-- Predicate stating every `.mdata md _` inside `e` carries empty metadata `md = []`
(matching 100% of `SingleFile/UnivDecodeSpec` expressions!). -/
@[expose] def LkExprEmptyMData : LkExpr → Prop
  | .bvar _ | .fvar _ | .mvar _ | .sort _ | .const _ _ | .lit _ => True
  | .app f a => LkExprEmptyMData f ∧ LkExprEmptyMData a
  | .lam _ ty b _ | .forallE _ ty b _ => LkExprEmptyMData ty ∧ LkExprEmptyMData b
  | .letE _ ty v b _ => LkExprEmptyMData ty ∧ LkExprEmptyMData v ∧ LkExprEmptyMData b
  | .mdata md e => md = [] ∧ LkExprEmptyMData e
  | .proj _ _ e => LkExprEmptyMData e

private theorem bytes_single_eq_cell8 (a : BitVec 64) (b : BitVec 8) :
    bytes a [b.toNat.toUInt8] = cell (t := i8) a b := by
  funext m
  have h1 : Int.toBytes 1 b.toInt = [b.toNat.toUInt8] := by
    have hb := b.isLt
    change [UInt8.ofNat (b.toInt % 256).toNat] = [UInt8.ofNat b.toNat]
    congr 2
    rw [BitVec.toInt_eq_toNat_cond]
    split
    · omega
    · omega
  change (bytes a [b.toNat.toUInt8] m) = (Eq ((Int.toBytes 1 b.toInt).At a) m)
  rw [h1]; rfl

theorem lkHeapObjsMem_to_exprMemAt {H : LkHeapMap} {addrs : List (BitVec 64)}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hdom : ∀ q, (∃ o, H q = some o) ↔ q ∈ addrs)
    (hwfPay : ∀ q o, H q = some o → o.pay.Wf o.hdr o.cap)
    (hm : (lkHeapObjsMem H addrs ⋆ F) m) {e : LkExpr} {p : BitVec 64}
    (he : LiveExprIn H p e) (hmd : LkExprEmptyMData e) :
    lkExprMemAt (LiveNatIn H) (fun _ _ => False) m e p := by
  induction e generalizing p with
  | bvar i =>
    rcases he with ⟨ip, hc, hnat, hlt⟩
    obtain ⟨_, hns, hdr, R, ht, hoth, _, hmem⟩ := lkHeapObjsMem_ctor_extract hdom hwfPay hm hc
    rw [array64_cons, array64_nil, bytes_sc64,
      show p + BitVec.ofNat 64 (8 + [ip].length * 8) = p + 16#64 from rfl] at hmem
    have hsm : i ≤ lkMaxSmallNat := Nat.le_trans (Nat.le_of_lt hlt) (by decide)
    have hipEq : ip = lkBox (BitVec.ofNat 64 i) := by
      rcases hnat with (⟨_, hp⟩ | ⟨hgt, _⟩) | ⟨hgt, _⟩
      · exact hp
      · exact absurd hgt (Nat.not_lt.mpr hsm)
      · exact absurd hgt (Nat.not_lt.mpr hsm)
    have hsc : isTaggedScalar ip = true := by
      rw [hipEq]; unfold isTaggedScalar lkBox
      have h1 : (((BitVec.ofNat 64 i <<< 1) ||| 1#64) &&& 1#64) = 1#64 := by
        apply BitVec.eq_of_getLsbD_eq; intro j hj
        cases j with
        | zero => simp
        | succ k =>
          have hk : (1#64 : BitVec 64).getLsbD (k + 1) = false := by simp [BitVec.getLsbD_one]
          simp [BitVec.getLsbD_and, hk]
      rw [h1]; rfl
    have hlt63 : i < 2 ^ 63 := Nat.lt_of_le_of_lt hsm (by decide)
    have hunb : (lkUnbox ip).toNat = i := by
      have hbv : lkUnbox (lkBox (BitVec.ofNat 64 i)) = BitVec.ofNat 64 i := by
        apply BitVec.eq_of_getLsbD_eq; intro j hj
        unfold lkUnbox lkBox
        simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
          BitVec.getLsbD_one]
        by_cases hj63 : j + 1 < 64
        · have h1j : 1 + j < 64 := by omega
          simp [h1j]
        · have hj63eq : j = 63 := by omega
          subst hj63eq
          simp only [show ¬ (63 + 1 < 64) by decide, BitVec.getLsbD_ofNat]
          change false = Nat.testBit i 63
          unfold Nat.testBit
          rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt63]; rfl
      rw [hipEq, hbv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hlt63 (by decide))]
    exact ⟨hns, hlt, hdr, ip, _, ht, hoth, by fperm hmem, hnat, hsc, hunb⟩
  | fvar id =>
    rcases he with ⟨np, hc, hnm⟩
    obtain ⟨_, hns, hdr, R, ht, hoth, _, hmem⟩ := lkHeapObjsMem_ctor_extract hdom hwfPay hm hc
    rw [array64_cons, array64_nil, bytes_sc64,
      show p + BitVec.ofNat 64 (8 + [np].length * 8) = p + 16#64 from rfl] at hmem
    exact ⟨hns, hdr, np, _, ht, hoth, by fperm hmem,
      lkHeapObjsMem_to_nameMemAt hdom hwfPay hm hnm⟩
  | mvar id =>
    rcases he with ⟨np, hc, hnm⟩
    obtain ⟨_, hns, hdr, R, ht, hoth, _, hmem⟩ := lkHeapObjsMem_ctor_extract hdom hwfPay hm hc
    rw [array64_cons, array64_nil, bytes_sc64,
      show p + BitVec.ofNat 64 (8 + [np].length * 8) = p + 16#64 from rfl] at hmem
    exact ⟨hns, hdr, np, _, ht, hoth, by fperm hmem,
      lkHeapObjsMem_to_nameMemAt hdom hwfPay hm hnm⟩
  | sort u =>
    rcases he with ⟨up, hc, hu, _⟩
    obtain ⟨_, hns, hdr, R, ht, hoth, _, hmem⟩ := lkHeapObjsMem_ctor_extract hdom hwfPay hm hc
    rw [array64_cons, array64_nil, bytes_sc64,
      show p + BitVec.ofNat 64 (8 + [up].length * 8) = p + 16#64 from rfl] at hmem
    exact ⟨hns, hdr, up, _, ht, hoth, by fperm hmem,
      lkHeapObjsMem_to_levelMemAt hdom hwfPay hm hu⟩
  | const nm us =>
    rcases he with ⟨np, usp, hc, hnm, hus, _⟩
    obtain ⟨_, hns, hdr, R, ht, hoth, _, hmem⟩ := lkHeapObjsMem_ctor_extract hdom hwfPay hm hc
    rw [array64_cons, array64_cons, array64_nil, bytes_sc64,
      show p + 8#64 + 8 = p + 16#64 by rw [BitVec.add_assoc]; rfl,
      show p + BitVec.ofNat 64 (8 + [np, usp].length * 8) = p + 24#64 from rfl] at hmem
    exact ⟨hns, hdr, np, usp, _, ht, hoth, by fperm hmem,
      lkHeapObjsMem_to_nameMemAt hdom hwfPay hm hnm,
      lkHeapObjsMem_to_listMemAt hdom hwfPay hm
        (fun u q hu => lkHeapObjsMem_to_levelMemAt hdom hwfPay hm hu) hus⟩
  | app f a ihf iha =>
    rcases he with ⟨fp, ap, hc, hf, ha⟩
    obtain ⟨_, hns, hdr, R, ht, hoth, _, hmem⟩ := lkHeapObjsMem_ctor_extract hdom hwfPay hm hc
    rw [array64_cons, array64_cons, array64_nil, bytes_sc64,
      show p + 8#64 + 8 = p + 16#64 by rw [BitVec.add_assoc]; rfl,
      show p + BitVec.ofNat 64 (8 + [fp, ap].length * 8) = p + 24#64 from rfl] at hmem
    exact ⟨hns, hdr, fp, ap, _, ht, hoth, by fperm hmem, ihf hf hmd.1, iha ha hmd.2⟩
  | lam nm ty b bi iht ihb =>
    rcases he with ⟨np, tp, bp, hc, hnm, hty, hb⟩
    obtain ⟨_, hns, hdr, R, ht, hoth, _, hmem⟩ := lkHeapObjsMem_ctor_extract hdom hwfPay hm hc
    have hsp : bytes (p + 32#64) (scalarToBytes i64 (LkExpr.lam nm ty b bi).data ++
          [bi.toU8.toNat.toUInt8]) =
        (cell64 (p + 32#64) (LkExpr.lam nm ty b bi).data ⋆
         cell (t := i8) (p + 40#64) bi.toU8) := by
      have hlen : (scalarToBytes i64 (LkExpr.lam nm ty b bi).data).length = 8 :=
        scalarToBytes_length i64 _
      have h1 := eq_append_At (p + 32#64) (scalarToBytes i64 (LkExpr.lam nm ty b bi).data)
        [bi.toU8.toNat.toUInt8] (by rw [hlen]; exact (by decide : 8 + 1 ≤ 2 ^ 64))
      rw [show bytes (p + 32#64) (scalarToBytes i64 (LkExpr.lam nm ty b bi).data ++
          [bi.toU8.toNat.toUInt8]) =
        (bytes (p + 32#64) (scalarToBytes i64 (LkExpr.lam nm ty b bi).data) ⋆
         bytes (p + 32#64 + BitVec.ofNat 64
           (scalarToBytes i64 (LkExpr.lam nm ty b bi).data).length)
           [bi.toU8.toNat.toUInt8]) from h1,
        bytes_sc64, hlen,
        show p + 32#64 + 8#64 = p + 40#64 by rw [BitVec.add_assoc]; rfl,
        bytes_single_eq_cell8]
    rw [array64_cons, array64_cons, array64_cons, array64_nil,
      show p + 8#64 + 8 = p + 16#64 by rw [BitVec.add_assoc]; rfl,
      show p + 16#64 + 8 = p + 24#64 by rw [BitVec.add_assoc]; rfl,
      show p + BitVec.ofNat 64 (8 + [np, tp, bp].length * 8) = p + 32#64 from rfl, hsp] at hmem
    exact ⟨hns, hdr, np, tp, bp, _, ht, hoth, by fperm hmem,
      lkHeapObjsMem_to_nameMemAt hdom hwfPay hm hnm, iht hty hmd.1, ihb hb hmd.2⟩
  | forallE nm ty b bi iht ihb =>
    rcases he with ⟨np, tp, bp, hc, hnm, hty, hb⟩
    obtain ⟨_, hns, hdr, R, ht, hoth, _, hmem⟩ := lkHeapObjsMem_ctor_extract hdom hwfPay hm hc
    have hsp : bytes (p + 32#64) (scalarToBytes i64 (LkExpr.forallE nm ty b bi).data ++
          [bi.toU8.toNat.toUInt8]) =
        (cell64 (p + 32#64) (LkExpr.forallE nm ty b bi).data ⋆
         cell (t := i8) (p + 40#64) bi.toU8) := by
      have hlen : (scalarToBytes i64 (LkExpr.forallE nm ty b bi).data).length = 8 :=
        scalarToBytes_length i64 _
      have h1 := eq_append_At (p + 32#64) (scalarToBytes i64 (LkExpr.forallE nm ty b bi).data)
        [bi.toU8.toNat.toUInt8] (by rw [hlen]; exact (by decide : 8 + 1 ≤ 2 ^ 64))
      rw [show bytes (p + 32#64) (scalarToBytes i64 (LkExpr.forallE nm ty b bi).data ++
          [bi.toU8.toNat.toUInt8]) =
        (bytes (p + 32#64) (scalarToBytes i64 (LkExpr.forallE nm ty b bi).data) ⋆
         bytes (p + 32#64 + BitVec.ofNat 64
           (scalarToBytes i64 (LkExpr.forallE nm ty b bi).data).length)
           [bi.toU8.toNat.toUInt8]) from h1,
        bytes_sc64, hlen,
        show p + 32#64 + 8#64 = p + 40#64 by rw [BitVec.add_assoc]; rfl,
        bytes_single_eq_cell8]
    rw [array64_cons, array64_cons, array64_cons, array64_nil,
      show p + 8#64 + 8 = p + 16#64 by rw [BitVec.add_assoc]; rfl,
      show p + 16#64 + 8 = p + 24#64 by rw [BitVec.add_assoc]; rfl,
      show p + BitVec.ofNat 64 (8 + [np, tp, bp].length * 8) = p + 32#64 from rfl, hsp] at hmem
    exact ⟨hns, hdr, np, tp, bp, _, ht, hoth, by fperm hmem,
      lkHeapObjsMem_to_nameMemAt hdom hwfPay hm hnm, iht hty hmd.1, ihb hb hmd.2⟩
  | letE nm ty v b nd iht ihv ihb =>
    rcases he with ⟨np, tp, vp, bp, hc, hnm, hty, hv, hb⟩
    obtain ⟨_, hns, hdr, R, ht, hoth, _, hmem⟩ := lkHeapObjsMem_ctor_extract hdom hwfPay hm hc
    have hndByte : [if nd then (1 : UInt8) else 0] = [(if nd then 1#8 else 0#8).toNat.toUInt8] := by
      cases nd <;> rfl
    have hsp : bytes (p + 40#64) (scalarToBytes i64 (LkExpr.letE nm ty v b nd).data ++
          [if nd then (1 : UInt8) else 0]) =
        (cell64 (p + 40#64) (LkExpr.letE nm ty v b nd).data ⋆
         cell (t := i8) (p + 48#64) (if nd then 1#8 else 0#8)) := by
      have hlen : (scalarToBytes i64 (LkExpr.letE nm ty v b nd).data).length = 8 :=
        scalarToBytes_length i64 _
      have h1 := eq_append_At (p + 40#64) (scalarToBytes i64 (LkExpr.letE nm ty v b nd).data)
        [if nd then (1 : UInt8) else 0] (by rw [hlen]; exact (by decide : 8 + 1 ≤ 2 ^ 64))
      rw [show bytes (p + 40#64) (scalarToBytes i64 (LkExpr.letE nm ty v b nd).data ++
          [if nd then (1 : UInt8) else 0]) =
        (bytes (p + 40#64) (scalarToBytes i64 (LkExpr.letE nm ty v b nd).data) ⋆
         bytes (p + 40#64 + BitVec.ofNat 64
           (scalarToBytes i64 (LkExpr.letE nm ty v b nd).data).length)
           [if nd then (1 : UInt8) else 0]) from h1,
        bytes_sc64, hlen,
        show p + 40#64 + 8#64 = p + 48#64 by rw [BitVec.add_assoc]; rfl,
        hndByte, bytes_single_eq_cell8]
    rw [array64_cons, array64_cons, array64_cons, array64_cons, array64_nil,
      show p + 8#64 + 8 = p + 16#64 by rw [BitVec.add_assoc]; rfl,
      show p + 16#64 + 8 = p + 24#64 by rw [BitVec.add_assoc]; rfl,
      show p + 24#64 + 8 = p + 32#64 by rw [BitVec.add_assoc]; rfl,
      show p + BitVec.ofNat 64 (8 + [np, tp, vp, bp].length * 8) = p + 40#64 from rfl, hsp] at hmem
    exact ⟨hns, hdr, np, tp, vp, bp, _, ht, hoth, by fperm hmem,
      lkHeapObjsMem_to_nameMemAt hdom hwfPay hm hnm,
      iht hty hmd.1, ihv hv hmd.2.1, ihb hb hmd.2.2⟩
  | lit l =>
    rcases he with ⟨lp, hc, hl⟩
    obtain ⟨_, hns, hdr, R, ht, hoth, _, hmem⟩ := lkHeapObjsMem_ctor_extract hdom hwfPay hm hc
    rw [array64_cons, array64_nil, bytes_sc64,
      show p + BitVec.ofNat 64 (8 + [lp].length * 8) = p + 16#64 from rfl] at hmem
    exact ⟨hns, hdr, lp, _, ht, hoth, by fperm hmem,
      lkHeapObjsMem_to_literalMemAt hdom hwfPay hm hl⟩
  | mdata md ch ih =>
    rcases hmd with ⟨rfl, hch⟩
    rcases he with ⟨mp, ep, hc, hmdR, hchR⟩
    obtain ⟨_, hns, hdr, R, ht, hoth, _, hmem⟩ := lkHeapObjsMem_ctor_extract hdom hwfPay hm hc
    rw [array64_cons, array64_cons, array64_nil, bytes_sc64,
      show p + 8#64 + 8 = p + 16#64 by rw [BitVec.add_assoc]; rfl,
      show p + BitVec.ofNat 64 (8 + [mp, ep].length * 8) = p + 24#64 from rfl] at hmem
    exact ⟨hns, hdr, mp, ep, _, ht, hoth, by fperm hmem, hmdR, ih hchR hch⟩
  | proj sn idx ch ih =>
    rcases he with ⟨sp, ip, ep, hc, hsn, hidx, hchR⟩
    obtain ⟨_, hns, hdr, R, ht, hoth, _, hmem⟩ := lkHeapObjsMem_ctor_extract hdom hwfPay hm hc
    rw [array64_cons, array64_cons, array64_cons, array64_nil, bytes_sc64,
      show p + 8#64 + 8 = p + 16#64 by rw [BitVec.add_assoc]; rfl,
      show p + 16#64 + 8 = p + 24#64 by rw [BitVec.add_assoc]; rfl,
      show p + BitVec.ofNat 64 (8 + [sp, ip, ep].length * 8) = p + 32#64 from rfl] at hmem
    exact ⟨hns, hdr, sp, ip, ep, _, ht, hoth, by fperm hmem,
      lkHeapObjsMem_to_nameMemAt hdom hwfPay hm hsn, hidx, ih hchR hmd⟩

/-- Trivial `LkIntPairCompat` for `IntAt := fun _ _ => False` (empty-metadata expressions). -/
theorem lkIntPairCompat_false (m : Mem 64) : LkIntPairCompat (fun _ _ => False) m :=
  fun _ _ _ _ h => False.elim h

private theorem lkCell8_det {a : BitVec 64} {v1 v2 : BitVec 8} {R1 R2 : Mem 64 → Prop}
    {m : Mem 64} (h1 : (cell (t := i8) a v1 ⋆ R1) m) (h2 : (cell (t := i8) a v2 ⋆ R2) m) :
    v1 = v2 := by
  have hl1 := loadVal_cell (t := i8) (by decide) h1
  have hl2 := loadVal_cell (t := i8) (by decide) h2
  rw [hl1] at hl2
  exact Option.some.inj hl2

private theorem lkBinderInfo_toU8_inj {b1 b2 : LkBinderInfo} (h : b1.toU8 = b2.toU8) :
    b1 = b2 := by
  cases b1 <;> cases b2 <;> simp [LkBinderInfo.toU8] at h <;> rfl

private theorem lkStringMemAt_det {o : BitVec 64} {s1 s2 : List UInt8} {m : Mem 64}
    (h1 : lkStringMemAt o s1 m) (h2 : lkStringMemAt o s2 m) : s1 = s2 := by
  rcases h1 with ⟨hl1, F1, hm1⟩; rcases h2 with ⟨hl2, F2, hm2⟩
  have hlenEq : s1.length = s2.length := by
    have c1 : UpCell64 m (o + 8#64) (BitVec.ofNat 64 (s1.length + 1)) := ⟨_, by fperm hm1⟩
    have c2 : UpCell64 m (o + 8#64) (BitVec.ofNat 64 (s2.length + 1)) := ⟨_, by fperm hm2⟩
    have hbv := congrArg BitVec.toNat (upCell64_det c1 c2)
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl1, Nat.mod_eq_of_lt hl2] at hbv
    omega
  apply List.ext_getElem hlenEq
  intro i hi1 hi2
  obtain ⟨R1, hc1⟩ := bytes_get_cell hi1 (by omega) (by fperm hm1 : (bytes (o + 32#64) s1 ⋆ _) m)
  obtain ⟨R2, hc2⟩ := bytes_get_cell hi2 (by omega) (by fperm hm2 : (bytes (o + 32#64) s2 ⋆ _) m)
  exact UInt8.eq_of_toBitVec_eq (lkCell8_det hc1 hc2)

private theorem lkLiteralMemAt_det {NatAt : BitVec 64 → Nat → Prop} {m : Mem 64}
    (hNatDet : ∀ p k1 k2, NatAt p k1 → NatAt p k2 → k1 = k2)
    {p : BitVec 64} {l1 l2 : LkLiteral}
    (h1 : lkLiteralMemAt NatAt m l1 p) (h2 : lkLiteralMemAt NatAt m l2 p) : l1 = l2 := by
  cases l1 <;> cases l2
  · rcases h1 with ⟨_, hdr1, np1, R1, _, hm1, hn1⟩
    rcases h2 with ⟨_, hdr2, np2, R2, _, hm2, hn2⟩
    have hnp : np1 = np2 :=
      upCell64_det ⟨_, by fperm hm1⟩ ⟨_, by fperm hm2⟩
    subst hnp; rw [hNatDet _ _ _ hn1 hn2]
  · rcases h1 with ⟨_, hdr1, _, _, ht1, hm1, _⟩
    rcases h2 with ⟨_, hdr2, _, _, ht2, hm2, _⟩
    have hh := upHdrAt_det ⟨_, by fperm hm1⟩ ⟨_, by fperm hm2⟩
    rw [hh, ht2] at ht1; cases ht1
  · rcases h1 with ⟨_, hdr1, _, _, ht1, hm1, _⟩
    rcases h2 with ⟨_, hdr2, _, _, ht2, hm2, _⟩
    have hh := upHdrAt_det ⟨_, by fperm hm1⟩ ⟨_, by fperm hm2⟩
    rw [hh, ht2] at ht1; cases ht1
  · rcases h1 with ⟨_, hdr1, sp1, R1, _, hm1, hs1⟩
    rcases h2 with ⟨_, hdr2, sp2, R2, _, hm2, hs2⟩
    have hsp : sp1 = sp2 :=
      upCell64_det ⟨_, by fperm hm1⟩ ⟨_, by fperm hm2⟩
    subst hsp; rw [lkStringMemAt_det hs1 hs2]

private theorem lkListMemAt_det {α : Type} {Elem : BitVec 64 → α → Prop} {m : Mem 64}
    (hDet : ∀ p a1 a2, Elem p a1 → Elem p a2 → a1 = a2) :
    ∀ {xs ys : List α} {p : BitVec 64},
      lkListMemAt Elem m xs p → lkListMemAt Elem m ys p → xs = ys
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, h1, h2 => by subst h1; exact absurd h2.1 (by decide)
  | _ :: _, [], _, h1, h2 => by subst h2; exact absurd h1.1 (by decide)
  | x :: xs, y :: ys, p, h1, h2 => by
    rcases h1 with ⟨_, _, hp1, tp1, _, _, hm1, hx1, htl1⟩
    rcases h2 with ⟨_, _, hp2, tp2, _, _, hm2, hy2, htl2⟩
    have hhp : hp1 = hp2 := upCell64_det ⟨_, by fperm hm1⟩ ⟨_, by fperm hm2⟩
    have htp : tp1 = tp2 := upCell64_det ⟨_, by fperm hm1⟩ ⟨_, by fperm hm2⟩
    subst hhp; subst htp
    rw [hDet _ _ _ hx1 hy2, lkListMemAt_det hDet htl1 htl2]

private theorem lkExprMemAt_tag_eq {NatAt : BitVec 64 → Nat → Prop}
    {IntAt : BitVec 64 → Int → Prop} {m : Mem 64} {p : BitVec 64} {e1 e2 : LkExpr}
    (h1 : lkExprMemAt NatAt IntAt m e1 p) (h2 : lkExprMemAt NatAt IntAt m e2 p) :
    lkExprTag e1 = lkExprTag e2 := by
  obtain ⟨_, hdr1, _, ht1, hm1⟩ := lkExprMemAt_hdr_data h1
  obtain ⟨_, hdr2, _, ht2, hm2⟩ := lkExprMemAt_hdr_data h2
  have hh : hdr1 = hdr2 := upHdrAt_det ⟨_, by fperm hm1⟩ ⟨_, by fperm hm2⟩
  rw [← ht1, ← ht2, hh]

/-- **`LkExprMemDet` for All 12 Constructors Including `.mdata []`:** if every tag-10 (`Expr.mdata`)
object in `m` has `mdata = 1#64` (empty list `[]`), `lkExprMemAt` is 100% deterministic! -/
theorem lkExprMemDet_of_empty_mdata {NatAt : BitVec 64 → Nat → Prop} {m : Mem 64}
    (hNatDet : ∀ p k1 k2, NatAt p k1 → NatAt p k2 → k1 = k2)
    (hEmptyMd : ∀ p (hdr : LeanObjHdr) (mp : BitVec 64) (R : Mem 64 → Prop),
      hdr.tag = 10#8 → (LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) mp ⋆ R) m →
      mp = 1#64) :
    LkExprMemDet NatAt (fun _ _ => False) m := by
  have hNmDet := lkNameMemDet_of_nat_det (m := m) hNatDet
  have hLvDet := lkLevelMemDet_of_nat_det (m := m) hNatDet
  intro p e1 e2 h1 h2
  induction e1 generalizing e2 p with
  | bvar i1 =>
    have htag := lkExprMemAt_tag_eq h1 h2
    cases e2 <;> try (simp [lkExprTag] at htag)
    rcases h1 with ⟨_, _, _, ip1, _, _, _, hm1', hn1, _⟩
    rcases h2 with ⟨_, _, _, ip2, _, _, _, hm2', hn2, _⟩
    have hip : ip1 = ip2 := upCell64_det ⟨_, by fperm hm1'⟩ ⟨_, by fperm hm2'⟩
    subst hip; rw [hNatDet _ _ _ hn1 hn2]
  | fvar n1 =>
    have htag := lkExprMemAt_tag_eq h1 h2
    cases e2 <;> try (simp [lkExprTag] at htag)
    rcases h1 with ⟨_, _, np1, _, _, _, hm1', hn1⟩
    rcases h2 with ⟨_, _, np2, _, _, _, hm2', hn2⟩
    have hnp : np1 = np2 := upCell64_det ⟨_, by fperm hm1'⟩ ⟨_, by fperm hm2'⟩
    subst hnp; rw [hNmDet _ _ _ hn1 hn2]
  | mvar n1 =>
    have htag := lkExprMemAt_tag_eq h1 h2
    cases e2 <;> try (simp [lkExprTag] at htag)
    rcases h1 with ⟨_, _, np1, _, _, _, hm1', hn1⟩
    rcases h2 with ⟨_, _, np2, _, _, _, hm2', hn2⟩
    have hnp : np1 = np2 := upCell64_det ⟨_, by fperm hm1'⟩ ⟨_, by fperm hm2'⟩
    subst hnp; rw [hNmDet _ _ _ hn1 hn2]
  | sort u1 =>
    have htag := lkExprMemAt_tag_eq h1 h2
    cases e2 <;> try (simp [lkExprTag] at htag)
    rcases h1 with ⟨_, _, up1, _, _, _, hm1', hu1⟩
    rcases h2 with ⟨_, _, up2, _, _, _, hm2', hu2⟩
    have hup : up1 = up2 := upCell64_det ⟨_, by fperm hm1'⟩ ⟨_, by fperm hm2'⟩
    subst hup; rw [hLvDet _ _ _ hu1 hu2]
  | const n1 us1 =>
    have htag := lkExprMemAt_tag_eq h1 h2
    cases e2 <;> try (simp [lkExprTag] at htag)
    rcases h1 with ⟨_, _, np1, usp1, _, _, _, hm1', hn1, hus1⟩
    rcases h2 with ⟨_, _, np2, usp2, _, _, _, hm2', hn2, hus2⟩
    have hnp : np1 = np2 := upCell64_det ⟨_, by fperm hm1'⟩ ⟨_, by fperm hm2'⟩
    have husp : usp1 = usp2 := upCell64_det ⟨_, by fperm hm1'⟩ ⟨_, by fperm hm2'⟩
    subst hnp; subst husp
    have husEq := lkListMemAt_det (Elem := fun q u => lkLevelMemAt NatAt m u q)
      (fun q u1 u2 ha hb => hLvDet q u1 u2 ha hb) hus1 hus2
    rw [hNmDet _ _ _ hn1 hn2, husEq]
  | app f1 a1 ihf iha =>
    have htag := lkExprMemAt_tag_eq h1 h2
    cases e2 <;> try (simp [lkExprTag] at htag)
    rcases h1 with ⟨_, _, fp1, ap1, _, _, _, hm1', hf1, ha1⟩
    rcases h2 with ⟨_, _, fp2, ap2, _, _, _, hm2', hf2, ha2⟩
    have hfp : fp1 = fp2 := upCell64_det ⟨_, by fperm hm1'⟩ ⟨_, by fperm hm2'⟩
    have hap : ap1 = ap2 := upCell64_det ⟨_, by fperm hm1'⟩ ⟨_, by fperm hm2'⟩
    subst hfp; subst hap; rw [ihf fp1 _ hf1 hf2, iha ap1 _ ha1 ha2]
  | lam n1 t1 b1 bi1 iht ihb =>
    have htag := lkExprMemAt_tag_eq h1 h2
    cases e2 <;> try (simp [lkExprTag] at htag)
    rcases h1 with ⟨_, _, np1, tp1, bp1, _, _, _, hm1', hn1, ht1', hb1⟩
    rcases h2 with ⟨_, _, np2, tp2, bp2, _, _, _, hm2', hn2, ht2', hb2⟩
    have hnp : np1 = np2 := upCell64_det ⟨_, by fperm hm1'⟩ ⟨_, by fperm hm2'⟩
    have htp : tp1 = tp2 := upCell64_det ⟨_, by fperm hm1'⟩ ⟨_, by fperm hm2'⟩
    have hbp : bp1 = bp2 := upCell64_det ⟨_, by fperm hm1'⟩ ⟨_, by fperm hm2'⟩
    have hbi : bi1 = _ := lkBinderInfo_toU8_inj (lkCell8_det (by fperm hm1') (by fperm hm2'))
    subst hnp; subst htp; subst hbp
    rw [hNmDet _ _ _ hn1 hn2, iht tp1 _ ht1' ht2', ihb bp1 _ hb1 hb2, hbi]
  | forallE n1 t1 b1 bi1 iht ihb =>
    have htag := lkExprMemAt_tag_eq h1 h2
    cases e2 <;> try (simp [lkExprTag] at htag)
    rcases h1 with ⟨_, _, np1, tp1, bp1, _, _, _, hm1', hn1, ht1', hb1⟩
    rcases h2 with ⟨_, _, np2, tp2, bp2, _, _, _, hm2', hn2, ht2', hb2⟩
    have hnp : np1 = np2 := upCell64_det ⟨_, by fperm hm1'⟩ ⟨_, by fperm hm2'⟩
    have htp : tp1 = tp2 := upCell64_det ⟨_, by fperm hm1'⟩ ⟨_, by fperm hm2'⟩
    have hbp : bp1 = bp2 := upCell64_det ⟨_, by fperm hm1'⟩ ⟨_, by fperm hm2'⟩
    have hbi : bi1 = _ := lkBinderInfo_toU8_inj (lkCell8_det (by fperm hm1') (by fperm hm2'))
    subst hnp; subst htp; subst hbp
    rw [hNmDet _ _ _ hn1 hn2, iht tp1 _ ht1' ht2', ihb bp1 _ hb1 hb2, hbi]
  | letE n1 t1 v1 b1 nd1 iht ihv ihb =>
    have htag := lkExprMemAt_tag_eq h1 h2
    cases e2 <;> try (simp [lkExprTag] at htag)
    rename_i n2 t2 v2 b2 nd2
    rcases h1 with ⟨_, _, np1, tp1, vp1, bp1, _, _, _, hm1', hn1, ht1', hv1', hb1⟩
    rcases h2 with ⟨_, _, np2, tp2, vp2, bp2, _, _, _, hm2', hn2, ht2', hv2', hb2⟩
    have hnp : np1 = np2 := upCell64_det ⟨_, by fperm hm1'⟩ ⟨_, by fperm hm2'⟩
    have htp : tp1 = tp2 := upCell64_det ⟨_, by fperm hm1'⟩ ⟨_, by fperm hm2'⟩
    have hvp : vp1 = vp2 := upCell64_det ⟨_, by fperm hm1'⟩ ⟨_, by fperm hm2'⟩
    have hbp : bp1 = bp2 := upCell64_det ⟨_, by fperm hm1'⟩ ⟨_, by fperm hm2'⟩
    have hndB : (if nd1 then (1#8 : BitVec 8) else 0#8) = if nd2 then 1#8 else 0#8 :=
      lkCell8_det (by fperm hm1') (by fperm hm2')
    have hnd : nd1 = nd2 := by cases nd1 <;> cases nd2 <;> simp at hndB <;> rfl
    subst hnp; subst htp; subst hvp; subst hbp; subst hnd
    rw [hNmDet _ _ _ hn1 hn2, iht tp1 _ ht1' ht2', ihv vp1 _ hv1' hv2', ihb bp1 _ hb1 hb2]
  | lit l1 =>
    have htag := lkExprMemAt_tag_eq h1 h2
    cases e2 <;> try (simp [lkExprTag] at htag)
    rcases h1 with ⟨_, _, lp1, _, _, _, hm1', hl1⟩
    rcases h2 with ⟨_, _, lp2, _, _, _, hm2', hl2⟩
    have hlp : lp1 = lp2 := upCell64_det ⟨_, by fperm hm1'⟩ ⟨_, by fperm hm2'⟩
    subst hlp; rw [lkLiteralMemAt_det hNatDet hl1 hl2]
  | mdata md1 ch1 ih =>
    have htag := lkExprMemAt_tag_eq h1 h2
    cases e2 <;> try (simp [lkExprTag] at htag)
    rename_i md2 ch2
    rcases h1 with ⟨_, hdr1', mp1, ep1, _, ht1', _, hm1', hmd1, hch1⟩
    rcases h2 with ⟨_, hdr2', mp2, ep2, _, ht2', _, hm2', hmd2, hch2⟩
    have hmp1 : mp1 = 1#64 := hEmptyMd p hdr1' mp1 _ ht1' (by fperm hm1')
    have hmp2 : mp2 = 1#64 := hEmptyMd p hdr2' mp2 _ ht2' (by fperm hm2')
    have hmd1nil : md1 = [] := by
      cases md1 with
      | nil => rfl
      | cons _ _ => rw [hmp1] at hmd1; exact absurd hmd1.1 (by decide)
    have hmd2nil : md2 = [] := by
      cases md2 with
      | nil => rfl
      | cons _ _ => rw [hmp2] at hmd2; exact absurd hmd2.1 (by decide)
    have hep : ep1 = ep2 := upCell64_det ⟨_, by fperm hm1'⟩ ⟨_, by fperm hm2'⟩
    subst hmd1nil; subst hmd2nil; subst hep; rw [ih ep1 _ hch1 hch2]
  | proj sn1 i1 ch1 ih =>
    have htag := lkExprMemAt_tag_eq h1 h2
    cases e2 <;> try (simp [lkExprTag] at htag)
    rcases h1 with ⟨_, _, sp1, ip1, ep1, _, _, _, hm1', hsn1, hi1, hch1⟩
    rcases h2 with ⟨_, _, sp2, ip2, ep2, _, _, _, hm2', hsn2, hi2, hch2⟩
    have hsp : sp1 = sp2 := upCell64_det ⟨_, by fperm hm1'⟩ ⟨_, by fperm hm2'⟩
    have hip : ip1 = ip2 := upCell64_det ⟨_, by fperm hm1'⟩ ⟨_, by fperm hm2'⟩
    have hep : ep1 = ep2 := upCell64_det ⟨_, by fperm hm1'⟩ ⟨_, by fperm hm2'⟩
    subst hsp; subst hip; subst hep
    rw [hNmDet _ _ _ hsn1 hsn2, hNatDet _ _ _ hi1 hi2, ih ep1 _ hch1 hch2]

private theorem lkLiveHeapInv_nonApp_hdr {rt e : BitVec 64} {H : LkHeapMap} {eE : LkExpr}
    {m : Mem 64} (hinv : LkLiveHeapInv rt H m) (he : LiveExprIn H e eE)
    (hnotApp : ∀ f a, eE ≠ .app f a) :
    lkAppSpineMem m e e 0 := by
  have hctor : ∃ tag objs sc, tag ≠ 5 ∧ LkTwoZoneCtor H LkPersistMap.empty e tag objs sc := by
    cases eE with
    | app f a => exact absurd rfl (hnotApp f a)
    | bvar _ => obtain ⟨a, hc, _⟩ := he; exact ⟨0, [a], _, by decide, hc⟩
    | fvar _ => obtain ⟨a, hc, _⟩ := he; exact ⟨1, [a], _, by decide, hc⟩
    | mvar _ => obtain ⟨a, hc, _⟩ := he; exact ⟨2, [a], _, by decide, hc⟩
    | sort _ => obtain ⟨a, hc, _⟩ := he; exact ⟨3, [a], _, by decide, hc⟩
    | const _ _ => obtain ⟨a, b, hc, _⟩ := he; exact ⟨4, [a, b], _, by decide, hc⟩
    | lam _ _ _ _ => obtain ⟨a, b, c, hc, _⟩ := he; exact ⟨6, [a, b, c], _, by decide, hc⟩
    | forallE _ _ _ _ => obtain ⟨a, b, c, hc, _⟩ := he; exact ⟨7, [a, b, c], _, by decide, hc⟩
    | letE _ _ _ _ _ => obtain ⟨a, b, c, d, hc, _⟩ := he; exact ⟨8, [a, b, c, d], _, by decide, hc⟩
    | lit _ => obtain ⟨a, hc, _⟩ := he; exact ⟨9, [a], _, by decide, hc⟩
    | mdata _ _ => obtain ⟨a, b, hc, _⟩ := he; exact ⟨10, [a, b], _, by decide, hc⟩
    | proj _ _ _ => obtain ⟨a, b, c, hc, _⟩ := he; exact ⟨11, [a, b, c], _, by decide, hc⟩
  obtain ⟨tag, objs, sc, hne5, hc⟩ := hctor
  obtain ⟨_, hns, o, ho, ht, _, _⟩ := liveCtor_heap_some hc
  obtain ⟨R, hR⟩ := lkLiveHeapInv_extract_hdr hinv ho
  have hne : o.hdr.tag ≠ 5#8 := fun h => hne5 (by rw [← ht, h]; rfl)
  exact ⟨rfl, hns, o.hdr, R, hne, hR⟩

/-- Extract `lkAppSpineMem` for `lk_expr_get_app_fn` / `lk_expr_get_app_num_args` directly from
`LiveExprIn H e eE` + `LkLiveHeapInv rt H m`! -/
theorem lkLiveHeapInv_to_appSpineMem {rt : BitVec 64} {H : LkHeapMap} {m : Mem 64}
    (hinv : LkLiveHeapInv rt H m) :
    ∀ {e : BitVec 64} {eE : LkExpr}, LiveExprIn H e eE →
      ∃ hd, lkAppSpineMem m e hd (lkExprAppNumArgs eE) ∧ LiveExprIn H hd (lkExprAppHead eE)
  | e, .app f a, he => by
    rcases he with ⟨fp, ap, hc, hf, _⟩
    obtain ⟨_, hns, o, ho, ht, _, hpay⟩ := liveCtor_heap_some hc
    obtain ⟨F, hobj⟩ := lkLiveHeapInv_obj_sep hinv ho
    dsimp only [LkHeapObj.atPtr] at hobj
    rw [hpay] at hobj; dsimp only [LkObjPayload.atPtr] at hobj
    rw [array64_cons, array64_cons, array64_nil] at hobj
    obtain ⟨hd, hsp, hhd⟩ := lkLiveHeapInv_to_appSpineMem hinv hf
    have ht5 : o.hdr.tag = 5#8 := by
      apply BitVec.eq_of_toNat_eq; rw [ht]; rfl
    exact ⟨hd, ⟨hns, o.hdr, fp, _, ht5, by fperm hobj, hsp⟩, hhd⟩
  | e, .bvar _, he | e, .fvar _, he | e, .mvar _, he | e, .sort _, he | e, .const _ _, he
  | e, .lam _ _ _ _, he | e, .forallE _ _ _ _, he | e, .letE _ _ _ _ _, he | e, .lit _, he
  | e, .mdata _ _, he | e, .proj _ _ _, he =>
    ⟨e, lkLiveHeapInv_nonApp_hdr hinv he (fun _ _ hc => nomatch hc), he⟩

end

/-! ## 4. `#assert_std3` Axiom Hygiene Guards (100% Public Coverage) -/

#assert_std3 lkLevel_isAlwaysZero_toVLevel
#assert_std3 lkLevelNormalizeLex_eval
#assert_std3 lkLevel_canonLe_sem
#assert_std3 lkLevelIsGeqBool_sem
#assert_std3 lkLevelEquivBool_sound
#assert_std3 trExprS_of_eqv
#assert_std3 EnvLitTypesOk
#assert_std3 tcInferPost_of_litTypePure
#assert_std3 LkLiveObjAt
#assert_std3 LkDecNonFreeAt
#assert_std3 LkHeapMpzBounded
#assert_std3 lkLiveObjAt_mono_on
#assert_std3 lkLiveObjAt_mono
#assert_std3 liveStrIn_liveObjAt
#assert_std3 liveNatIn_liveObjAt
#assert_std3 liveNameIn_liveObjAt
#assert_std3 liveLpsIn_liveObjAt
#assert_std3 liveLevelIn_liveObjAt
#assert_std3 liveLitIn_liveObjAt
#assert_std3 liveExprIn_heap_some
#assert_std3 liveExprIn_liveObjAt
#assert_std3 lkLiveHeapInvCore_inc_step
#assert_std3 lkLiveHeapInvCore_dec_nonfree_step
#assert_std3 lkLiveHeapInvCore_alloc_obj
#assert_std3 lkLiveHeapInv_extract_hdr
#assert_std3 lkLiveHeapInv_extract_ctor_field
#assert_std3 lkLiveHeapInv_extract_expr_data
#assert_std3 lkLiveHeapInv_extract_level_data
#assert_std3 lkLiveHeapInv_to_natMem
#assert_std3 lkHeapObjsMem_sep2
#assert_std3 lkHeapObjsMem_to_natMem
#assert_std3 lkHeapObjsMem_to_natPairCompat
#assert_std3 lkHeapObjsMem_to_stringMemAt
#assert_std3 lkHeapObjsMem_to_nameMemAt
#assert_std3 lkHeapObjsMem_to_levelMemAt
#assert_std3 lkHeapObjsMem_to_listMemAt
#assert_std3 lkHeapObjsMem_to_literalMemAt
#assert_std3 LkExprEmptyMData
#assert_std3 lkHeapObjsMem_to_exprMemAt
#assert_std3 lkIntPairCompat_false
#assert_std3 lkExprMemDet_of_empty_mdata
#assert_std3 lkLiveHeapInv_to_appSpineMem

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpBase
