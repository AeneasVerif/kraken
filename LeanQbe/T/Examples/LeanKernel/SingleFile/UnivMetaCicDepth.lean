/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicBase
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Pointed Discrete Spine-Depth Model (`DepthModel`) & Unconditional `pi_spine_bound`
(`SingleFile/UnivMetaCicDepth`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`) semantic spine-depth model inside ANY
`H : SemHierarchy InBound` (instantiated unconditionally at `boundedHierarchy8` for `Sort 0..8`,
`0` extra axioms!):
- Encodes pointed discrete depth-tagged types `dType isP depth car pt` where EVERY type (even
  `Prop`, `False`, or non-`IsDType` entries of ill-formed `Γ`) has a non-empty effective carrier
  `effPt T ∈ effCar T`, so `DCtxRel` inhabits EVERY `Γ` unconditionally;
- Proves `dEval_sound` across all non-`proj_coherence` rules of 19-rule `IsDefEqCastB` (`oc =
  False`) and derives **`pi_spine_bound_of_dEnvModel`** (`∀ U Γ T w, ... → ∃ d,
  PiSpineBoundCastB ... d Γ T`) with `0` Church-Rosser and `0` `CtxWF`;
- Proves `DEnvModel` closure for `empty`, `ax`/`thm`, `defn`, `vBoolDecl`, `vNatDecl`, and
  `vPUnitDecl`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicDepth

open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Cert
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.Consistency
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastInv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructCastBWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicBase

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivMetaCicDepth leaked arch imports: {arch.toList}"

private theorem params_map_eval_getD_md {U : Nat} {us : List Nat} (hlen : us.length = U) :
    (VLevel.params U).map (VLevel.eval (fun i => us.getD i 0)) = us := by
  apply List.ext_getElem (by simp [VLevel.params, hlen])
  intro i _ hi2
  simp only [VLevel.params, List.map_map, List.getElem_map, List.getElem_range, Function.comp_apply,
    VLevel.eval, List.getD, List.getElem?_eq_getElem hi2, Option.getD_some]

private theorem vLevel_eval_inst_md (v : Nat → Nat) (ls : List VLevel) :
    ∀ l : VLevel, (l.inst ls).eval v = l.eval (fun i => (ls.map (VLevel.eval v)).getD i 0)
  | .zero => rfl
  | .succ l => by simp [VLevel.inst, VLevel.eval, vLevel_eval_inst_md v ls l]
  | .max a b | .imax a b => by
    simp [VLevel.inst, VLevel.eval, vLevel_eval_inst_md v ls a, vLevel_eval_inst_md v ls b]
  | .param i => by
    simp only [VLevel.inst, VLevel.eval, List.getD, List.getElem?_map]; cases ls[i]? <;> rfl

private theorem map_eval_of_listEquiv_md {v : Nat → Nat} {ls1 ls2 : List VLevel}
    (h : VLevel.ListEquiv ls1 ls2) : ls1.map (VLevel.eval v) = ls2.map (VLevel.eval v) := by
  induction h with
  | nil => rfl
  | cons heq _ ih => simp [List.map_cons, heq v, ih]

public section

/-! ## 3. Pointed Discrete Spine-Depth Model (`DepthModel`) & Unconditional `pi_spine_bound` -/

section DepthModelSec

variable {InBound : Nat → Prop} (H : SemHierarchy InBound)

/-- Canonical non-empty sentinel element distinct from `H.empty` (`dDefault ≠ H.empty`). -/
@[expose] def dDefault : H.Val := H.pair H.empty H.empty

theorem dDefault_ne_empty : dDefault H ≠ H.empty := H.pair_ne_empty _ _

/-- Pointed discrete depth-tagged type encoding inside `H.Val`:
`(isProp, depth, carrier, defaultPoint)`. Always `≠ H.empty`. -/
@[expose] def dType (isP : Bool) (d : Nat) (car pt : H.Val) : H.Val :=
  H.pair (H.pair (if isP then H.natVal 1 else H.natVal 0) (H.natVal d)) (H.pair car pt)

theorem dType_ne_empty (isP : Bool) (d : Nat) (car pt : H.Val) :
    dType H isP d car pt ≠ H.empty := H.pair_ne_empty _ _

@[expose] noncomputable def dIsProp (T : H.Val) : Prop :=
  H.fst (H.fst T) = H.natVal 1

@[expose] noncomputable def dDepth (T : H.Val) : Nat :=
  @dite _ (∃ n : Nat, H.snd (H.fst T) = H.natVal n) (Classical.propDecidable _)
    (fun h => Classical.choose h) (fun _ => 0)

@[expose] noncomputable def dCar (T : H.Val) : H.Val := H.fst (H.snd T)
@[expose] noncomputable def dPt (T : H.Val) : H.Val := H.snd (H.snd T)

theorem dIsProp_dType (isP : Bool) (d : Nat) (car pt : H.Val) :
    dIsProp H (dType H isP d car pt) ↔ isP = true := by
  unfold dIsProp dType
  rw [H.fst_pair, H.fst_pair]
  cases isP with
  | true => simp
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, iff_false]
    intro h; exact absurd (H.natVal_inj h) (by decide)

theorem dDepth_dType (isP : Bool) (d : Nat) (car pt : H.Val) :
    dDepth H (dType H isP d car pt) = d := by
  have h1 : H.snd (H.fst (dType H isP d car pt)) = H.natVal d := by
    unfold dType; rw [H.fst_pair, H.snd_pair]
  have hex : ∃ n : Nat, H.snd (H.fst (dType H isP d car pt)) = H.natVal n := ⟨d, h1⟩
  unfold dDepth
  rw [dite_eq_left hex]
  exact (H.natVal_inj (h1.symm.trans (Classical.choose_spec hex))).symm

theorem dCar_dType (isP : Bool) (d : Nat) (car pt : H.Val) :
    dCar H (dType H isP d car pt) = car := by
  unfold dCar dType; rw [H.snd_pair, H.fst_pair]

theorem dPt_dType (isP : Bool) (d : Nat) (car pt : H.Val) :
    dPt H (dType H isP d car pt) = pt := by
  unfold dPt dType; rw [H.snd_pair, H.snd_pair]

/-- Well-formed pointed discrete depth-tagged type:
- `isP = true` (`Prop`): carrier is `{H.empty}` and default point is `H.empty` (automatic
  proof irrelevance!);
- `isP = false` (`Type`): carrier is non-empty (`pt ∈ car`) and `H.empty ∉ car` (separating
  proofs from computational values for exact `beta`/`eta` without type annotations!). -/
@[expose] def IsDType (T : H.Val) : Prop :=
  ∃ (isP : Bool) (d : Nat) (c p : H.Val),
    T = dType H isP d c p ∧
    H.mem p c ∧
    (isP = true → c = H.singleton H.empty ∧ p = H.empty) ∧
    (isP = false → ¬ H.mem H.empty c)

/-- Total effective carrier (defaults to `{dDefault}` on non-`IsDType` so EVERY `Γ`, even
ill-formed, admits a `DCtxRel` environment!). -/
@[expose] noncomputable def effCar (T : H.Val) : H.Val :=
  @ite _ (IsDType H T) (Classical.propDecidable _) (dCar H T) (H.singleton (dDefault H))

/-- Total effective default inhabitant (`H.mem (effPt T) (effCar T)` ALWAYS holds!). -/
@[expose] noncomputable def effPt (T : H.Val) : H.Val :=
  @ite _ (IsDType H T) (Classical.propDecidable _) (dPt H T) (dDefault H)

@[expose] noncomputable def effIsProp (T : H.Val) : Prop :=
  IsDType H T ∧ dIsProp H T

theorem effCar_dType {isP : Bool} {d : Nat} {c p : H.Val} (h : IsDType H (dType H isP d c p)) :
    effCar H (dType H isP d c p) = c := by
  unfold effCar; rw [ite_eq_left h, dCar_dType]

theorem effPt_dType {isP : Bool} {d : Nat} {c p : H.Val} (h : IsDType H (dType H isP d c p)) :
    effPt H (dType H isP d c p) = p := by
  unfold effPt; rw [ite_eq_left h, dPt_dType]

theorem effPt_mem (T : H.Val) : H.mem (effPt H T) (effCar H T) := by
  unfold effPt effCar
  by_cases h : IsDType H T
  · rw [ite_eq_left h, ite_eq_left h]
    obtain ⟨isP, d, c, p, rfl, hpc, _, _⟩ := h
    rw [dPt_dType, dCar_dType]; exact hpc
  · rw [ite_eq_right h, ite_eq_right h]; exact H.mem_singleton.mpr rfl

theorem effCar_of_effIsProp {T : H.Val} (h : effIsProp H T) :
    effCar H T = H.singleton H.empty ∧ effPt H T = H.empty := by
  obtain ⟨hdt, hp⟩ := h
  have hdt' := hdt
  obtain ⟨isP, d, c, p, rfl, _, hpt, _⟩ := hdt
  have his : isP = true := (dIsProp_dType H isP d c p).mp hp
  subst his; obtain ⟨rfl, rfl⟩ := hpt rfl
  exact ⟨effCar_dType H hdt', effPt_dType H hdt'⟩

theorem not_mem_empty_effCar {T : H.Val} (h : ¬ effIsProp H T) :
    ¬ H.mem H.empty (effCar H T) := by
  unfold effCar
  by_cases hdt : IsDType H T
  · rw [ite_eq_left hdt]
    have hdt' := hdt
    obtain ⟨isP, d, c, p, rfl, _, _, hpf⟩ := hdt
    cases isP with
    | true => exact False.elim (h ⟨hdt', (dIsProp_dType H true d c p).mpr rfl⟩)
    | false => rw [dCar_dType]; exact hpf rfl
  · rw [ite_eq_right hdt, H.mem_singleton]; exact (dDefault_ne_empty H).symm

/-- Canonical `Prop` of Pi-depth `d`. -/
@[expose] def dProp (d : Nat) : H.Val := dType H true d (H.singleton H.empty) H.empty

theorem isDType_dProp (d : Nat) : IsDType H (dProp H d) :=
  ⟨true, d, H.singleton H.empty, H.empty, rfl, H.mem_singleton.mpr rfl,
    fun _ => ⟨rfl, rfl⟩, fun h => Bool.noConfusion h⟩

theorem effCar_dProp (d : Nat) : effCar H (dProp H d) = H.singleton H.empty :=
  effCar_dType H (isDType_dProp H d)

/-- Canonical 1-element non-`Prop` dummy type of depth `0`. -/
@[expose] def dUnit : H.Val := dType H false 0 (H.singleton (dDefault H)) (dDefault H)

theorem isDType_dUnit : IsDType H (dUnit H) :=
  ⟨false, 0, H.singleton (dDefault H), dDefault H, rfl, H.mem_singleton.mpr rfl,
    fun h => Bool.noConfusion h, fun _ hm => dDefault_ne_empty H (H.mem_singleton.mp hm).symm⟩

theorem dW_exists :
    ∃ W : H.Val, H.mem W (H.U 1 (Nat.le_refl 1) H.inBound_one) ∧
      (∀ n : Nat, ∃ w, H.mem w W ∧
        w = (Nat.rec (H.pair (H.natVal 0) H.empty)
          (fun _ prev => H.pair (H.natVal 1)
            (H.rawLam (H.singleton (H.natVal 0)) (fun _ => prev))) n)) := by
  have hG1 := H.groth_U 1 (Nat.le_refl 1) H.inBound_one
  let S : H.Val := H.insert (H.natVal 0) (H.singleton (H.natVal 1))
  let B : H.Val → H.Val := fun s =>
    @ite _ (s = H.natVal 0) (Classical.propDecidable _) H.empty (H.singleton (H.natVal 0))
  have hS : H.mem S (H.U 1 (Nat.le_refl 1) H.inBound_one) :=
    hG1.2.2.1 _ _ (hG1.natVal_mem 0) (hG1.singleton_mem (hG1.natVal_mem 1))
  have hB : ∀ s, H.mem s S → H.mem (B s) (H.U 1 (Nat.le_refl 1) H.inBound_one) := fun s _ => by
    dsimp only [B]; split
    · exact hG1.2.1
    · exact hG1.singleton_mem (hG1.natVal_mem 0)
  obtain ⟨W, hWU, hWintro, _⟩ :=
    H.wtype_exists (H.U 1 (Nat.le_refl 1) H.inBound_one)
      (Or.inr ⟨1, Nat.le_refl 1, H.inBound_one, rfl⟩) S B hS hB
  refine ⟨W, hWU, fun n => ?_⟩
  induction n with
  | zero =>
    refine ⟨H.pair (H.natVal 0) H.empty, ?_, rfl⟩
    have h0S : H.mem (H.natVal 0) S := H.mem_insert.mpr (Or.inl rfl)
    have hB0 : B (H.natVal 0) = H.empty := by simp [B]
    exact hWintro (H.natVal 0) H.empty h0S
      (fun _ hp => False.elim (H.not_mem_empty _ hp))
      (fun b hb => by rw [hB0] at hb; exact False.elim (H.not_mem_empty _ hb))
  | succ k ih =>
    obtain ⟨w, hwW, hweq⟩ := ih
    let f := H.rawLam (H.singleton (H.natVal 0)) (fun _ => w)
    refine ⟨H.pair (H.natVal 1) f, ?_, by simp only [f, hweq]⟩
    have h1S : H.mem (H.natVal 1) S := H.mem_insert.mpr (Or.inr (H.mem_singleton.mpr rfl))
    have h1ne0 : H.natVal 1 ≠ H.natVal 0 := fun h => absurd (H.natVal_inj h) (by decide)
    have hB1 : B (H.natVal 1) = H.singleton (H.natVal 0) := by simp [B, h1ne0]
    have hmemPi : H.mem f (H.rawPi (B (H.natVal 1)) (fun _ => W)) := by
      rw [hB1]; exact H.rawLam_mem_rawPi fun _ _ => hwW
    obtain ⟨hsub, happ⟩ := H.mem_rawPi.mp hmemPi
    exact hWintro (H.natVal 1) f h1S hsub happ

@[expose] def dWOfNat : Nat → H.Val
  | 0 => H.pair (H.natVal 0) H.empty
  | n + 1 => H.pair (H.natVal 1) (H.rawLam (H.singleton (H.natVal 0)) (fun _ => dWOfNat n))

theorem dWOfNat_inj : ∀ {m n : Nat}, dWOfNat H m = dWOfNat H n → m = n
  | 0, 0, _ => rfl
  | 0, _ + 1, h => by
    have h1 := congrArg H.fst h; simp only [dWOfNat, H.fst_pair] at h1
    exact False.elim (absurd (H.natVal_inj h1) (by decide))
  | _ + 1, 0, h => by
    have h1 := congrArg H.fst h; simp only [dWOfNat, H.fst_pair] at h1
    exact False.elim (absurd (H.natVal_inj h1) (by decide))
  | m + 1, n + 1, h => by
    have h2 := congrArg (fun x => H.rawApp (H.snd x) (H.natVal 0)) h
    simp only [dWOfNat, H.snd_pair, H.rawApp_rawLam (H.mem_singleton.mpr rfl)] at h2
    exact congrArg Nat.succ (dWOfNat_inj h2)

@[expose] noncomputable def dWNatOf (w : H.Val) : Nat :=
  @dite _ (∃ n : Nat, w = dWOfNat H n) (Classical.propDecidable _)
    (fun h => Classical.choose h) (fun _ => 0)

theorem dWNatOf_dWOfNat (n : Nat) : dWNatOf H (dWOfNat H n) = n := by
  unfold dWNatOf
  have hex : ∃ m : Nat, dWOfNat H n = dWOfNat H m := ⟨n, rfl⟩
  rw [dite_eq_left hex]
  exact (dWOfNat_inj H (Classical.choose_spec hex)).symm

/-- Carrier of `Prop` (`dU 0`): countable set `{dProp d | d : Nat} ∈ H.U 1`! -/
@[expose] noncomputable def dPropSet : H.Val :=
  H.image (fun w => dProp H (dWNatOf H w)) (Classical.choose (dW_exists H))

theorem dPropSet_mem_U1 : H.mem (dPropSet H) (H.U 1 (Nat.le_refl 1) H.inBound_one) := by
  have hG1 := H.groth_U 1 (Nat.le_refl 1) H.inBound_one
  exact hG1.2.2.2.2.2.2 _ _ (Classical.choose_spec (dW_exists H)).1 fun w _ =>
    hG1.pair_mem (hG1.pair_mem (hG1.natVal_mem 1) (hG1.natVal_mem _))
      (hG1.pair_mem (hG1.singleton_mem hG1.2.1) hG1.2.1)

theorem mem_dPropSet_iff {T : H.Val} :
    H.mem T (dPropSet H) ↔ ∃ d : Nat, T = dProp H d := by
  unfold dPropSet; rw [H.mem_image]
  constructor
  · rintro ⟨w, _, rfl⟩; exact ⟨dWNatOf H w, rfl⟩
  · rintro ⟨d, rfl⟩
    obtain ⟨w, hwW, hweq⟩ := (Classical.choose_spec (dW_exists H)).2 d
    have hwd : w = dWOfNat H d := by
      have : ∀ n, (Nat.rec (H.pair (H.natVal 0) H.empty)
          (fun _ prev => H.pair (H.natVal 1)
            (H.rawLam (H.singleton (H.natVal 0)) (fun _ => prev))) n) = dWOfNat H n := fun n => by
        induction n with | zero => rfl | succ _ ih => simp [dWOfNat, ih]
      rwa [this] at hweq
    exact ⟨w, hwW, by rw [hwd, dWNatOf_dWOfNat]⟩

/-- Carrier of `Sort k` (`dU k`): `dPropSet` at `k = 0`, and all non-`Prop` `IsDType`s in `H.U k`
at `k ≥ 1`. -/
@[expose] noncomputable def dUCar : (k : Nat) → InBound k → H.Val
  | 0, _ => dPropSet H
  | k + 1, hb =>
    H.sep (fun T => IsDType H T ∧ ¬ dIsProp H T ∧
        H.mem (dCar H T) (H.U (k + 1) (Nat.succ_le_succ (Nat.zero_le k)) hb))
      (H.U (k + 1) (Nat.succ_le_succ (Nat.zero_le k)) hb)

/-- Universe `Sort k` inside `DepthModel` (depth `0`, non-`Prop`, non-empty!). -/
@[expose] noncomputable def dU : (k : Nat) → InBound k → H.Val
  | 0, _ => dType H false 0 (dPropSet H) (dProp H 0)
  | k + 1, hb => dType H false 0 (dUCar H (k + 1) hb) (dUnit H)

theorem dUnit_mem_dUCar {k : Nat} (hk : 1 ≤ k) (hb : InBound k) :
    H.mem (dUnit H) (dUCar H k hb) := by
  cases k with
  | zero => omega
  | succ m =>
    have hGm := H.groth_U (m + 1) (Nat.succ_le_succ (Nat.zero_le m)) hb
    have hdef : H.mem (dDefault H) (H.U (m + 1) (Nat.succ_le_succ (Nat.zero_le m)) hb) :=
      hGm.pair_mem hGm.2.1 hGm.2.1
    have hcar : H.mem (H.singleton (dDefault H))
        (H.U (m + 1) (Nat.succ_le_succ (Nat.zero_le m)) hb) := hGm.singleton_mem hdef
    have huMem : H.mem (dUnit H) (H.U (m + 1) (Nat.succ_le_succ (Nat.zero_le m)) hb) :=
      hGm.pair_mem (hGm.pair_mem (hGm.natVal_mem 0) (hGm.natVal_mem 0)) (hGm.pair_mem hcar hdef)
    exact H.mem_sep.mpr ⟨huMem, isDType_dUnit H,
      (fun h => Bool.noConfusion ((dIsProp_dType H false 0 _ _).mp h)),
      (by unfold dUnit; rw [dCar_dType]; exact hcar)⟩

theorem isDType_dU (k : Nat) (hb : InBound k) : IsDType H (dU H k hb) := by
  cases k with
  | zero =>
    refine ⟨false, 0, dPropSet H, dProp H 0, rfl, (mem_dPropSet_iff H).mpr ⟨0, rfl⟩,
      fun h => Bool.noConfusion h, fun _ hm => ?_⟩
    obtain ⟨d, hd⟩ := (mem_dPropSet_iff H).mp hm
    exact dType_ne_empty H true d _ _ hd.symm
  | succ m =>
    refine ⟨false, 0, dUCar H (m + 1) hb, dUnit H, rfl,
      dUnit_mem_dUCar H (Nat.succ_le_succ (Nat.zero_le m)) hb,
      fun h => Bool.noConfusion h, fun _ hm => ?_⟩
    obtain ⟨_, hdt, _, _⟩ := H.mem_sep.mp hm
    obtain ⟨isP, d, c, p, hEq, _⟩ := hdt
    exact dType_ne_empty H isP d c p hEq.symm

theorem effCar_dU (k : Nat) (hb : InBound k) : effCar H (dU H k hb) = dUCar H k hb := by
  cases k with
  | zero => exact effCar_dType H (isDType_dU H 0 hb)
  | succ m => exact effCar_dType H (isDType_dU H (m + 1) hb)

theorem dUCar_of_pos {k : Nat} (hk : 1 ≤ k) (hb : InBound k) :
    dUCar H k hb =
      H.sep (fun T => IsDType H T ∧ ¬ dIsProp H T ∧ H.mem (dCar H T) (H.U k hk hb))
        (H.U k hk hb) := by
  cases k with
  | zero => omega
  | succ _ => rfl

theorem dU_mem_succ (k : Nat) (hk : InBound k) (hks : InBound (k + 1)) :
    H.mem (dU H k hk) (effCar H (dU H (k + 1) hks)) := by
  rw [effCar_dU H (k + 1) hks]
  cases k with
  | zero =>
    have hG1 := H.groth_U 1 (Nat.le_refl 1) hks
    have hps := dPropSet_mem_U1 H
    have hp0 : H.mem (dProp H 0) (H.U 1 (Nat.le_refl 1) hks) :=
      hG1.1 _ _ ((mem_dPropSet_iff H).mpr ⟨0, rfl⟩) hps
    have hu0 : H.mem (dU H 0 hk) (H.U 1 (Nat.le_refl 1) hks) :=
      hG1.pair_mem (hG1.pair_mem (hG1.natVal_mem 0) (hG1.natVal_mem 0)) (hG1.pair_mem hps hp0)
    exact H.mem_sep.mpr ⟨hu0, isDType_dU H 0 hk,
      (fun h => Bool.noConfusion ((dIsProp_dType H false 0 _ _).mp h)),
      (by unfold dU; rw [dCar_dType]; exact hps)⟩
  | succ m =>
    have hGs := H.groth_U (m + 2) (by omega) hks
    have hUm : H.mem (H.U (m + 1) (by omega) hk) (H.U (m + 2) (by omega) hks) :=
      H.U_succ (m + 1) (by omega) hk hks
    have hcar : H.mem (dUCar H (m + 1) hk) (H.U (m + 2) (by omega) hks) :=
      hGs.2.2.2.2.2.1 _ _ hUm
    have hpt : H.mem (dUnit H) (H.U (m + 2) (by omega) hks) :=
      hGs.1 _ _ (dUnit_mem_dUCar H (by omega) hk) hcar
    have huMem : H.mem (dU H (m + 1) hk) (H.U (m + 2) (by omega) hks) :=
      hGs.pair_mem (hGs.pair_mem (hGs.natVal_mem 0) (hGs.natVal_mem 0)) (hGs.pair_mem hcar hpt)
    exact H.mem_sep.mpr ⟨huMem, isDType_dU H (m + 1) hk,
      (fun h => Bool.noConfusion ((dIsProp_dType H false 0 _ _).mp h)),
      (by unfold dU; rw [dCar_dType]; exact hcar)⟩

/-- Elementary least-witness finder on `Nat` (`<= std3`, zero Mathlib). -/
@[expose] noncomputable def dNatMinAux (P : Nat → Prop) : Nat → Nat
  | 0 => 0
  | k + 1 => @ite _ (∃ m, m ≤ k ∧ P m) (Classical.propDecidable _) (dNatMinAux P k) (k + 1)

theorem dNatMinAux_spec (P : Nat → Prop) :
    ∀ k, (∃ m, m ≤ k ∧ P m) → P (dNatMinAux P k) ∧ ∀ j, j < dNatMinAux P k → ¬ P j
  | 0, ⟨m, hm, hp⟩ => by
    have h0 : m = 0 := by omega
    subst h0; unfold dNatMinAux; exact ⟨hp, fun j hj => by omega⟩
  | k + 1, ⟨m, hm, hp⟩ => by
    unfold dNatMinAux
    by_cases hex : ∃ n, n ≤ k ∧ P n
    · rw [ite_eq_left hex]; exact dNatMinAux_spec P k hex
    · rw [ite_eq_right hex]
      have hmk : m = k + 1 := by
        by_cases hle : m ≤ k
        · exact False.elim (hex ⟨m, hle, hp⟩)
        · omega
      subst hmk
      exact ⟨hp, fun j hj hpj => hex ⟨j, by omega, hpj⟩⟩

/-- Minimum Pi-depth over all elements of `effCar S` (exists since `effPt S ∈ effCar S`!). -/
@[expose] noncomputable def dMinDepth (S : H.Val) (F : H.Val → H.Val) : Nat :=
  dNatMinAux (fun d => ∃ x, H.mem x (effCar H S) ∧ dDepth H (F x) = d)
    (dDepth H (F (effPt H S)))

theorem dMinDepth_spec_full (S : H.Val) (F : H.Val → H.Val) :
    (∃ x, H.mem x (effCar H S) ∧ dDepth H (F x) = dMinDepth H S F) ∧
    (∀ j, j < dMinDepth H S F → ¬ ∃ x, H.mem x (effCar H S) ∧ dDepth H (F x) = j) :=
  dNatMinAux_spec (fun d => ∃ x, H.mem x (effCar H S) ∧ dDepth H (F x) = d)
    (dDepth H (F (effPt H S)))
    ⟨dDepth H (F (effPt H S)), Nat.le_refl _, effPt H S, effPt_mem H S, rfl⟩

theorem dMinDepth_spec (S : H.Val) (F : H.Val → H.Val) :
    ∃ x, H.mem x (effCar H S) ∧ dDepth H (F x) = dMinDepth H S F :=
  (dMinDepth_spec_full H S F).1

theorem dMinDepth_congr {S : H.Val} {F1 F2 : H.Val → H.Val}
    (h : ∀ x, H.mem x (effCar H S) → F1 x = F2 x) :
    dMinDepth H S F1 = dMinDepth H S F2 := by
  obtain ⟨⟨x1, hx1, hd1⟩, hmin1⟩ := dMinDepth_spec_full H S F1
  obtain ⟨⟨x2, hx2, hd2⟩, hmin2⟩ := dMinDepth_spec_full H S F2
  have hle1 : ¬ dMinDepth H S F2 < dMinDepth H S F1 := fun hlt =>
    hmin1 _ hlt ⟨x2, hx2, (h x2 hx2).symm ▸ hd2⟩
  have hle2 : ¬ dMinDepth H S F1 < dMinDepth H S F2 := fun hlt =>
    hmin2 _ hlt ⟨x1, hx1, h x1 hx1 ▸ hd1⟩
  omega

/-- Dependent function type in `DepthModel`:
- impredicatively lands in `Prop` (`dProp (dMinDepth S F + 1)`) when every fiber is `effIsProp`;
- otherwise builds `rawPi` with `rawLam` default inhabitant and depth `dMinDepth S F + 1`. -/
@[expose] noncomputable def dPi (S : H.Val) (F : H.Val → H.Val) : H.Val :=
  @ite _ (∀ x, H.mem x (effCar H S) → effIsProp H (F x)) (Classical.propDecidable _)
    (dProp H (dMinDepth H S F + 1))
    (dType H false (dMinDepth H S F + 1)
      (H.rawPi (effCar H S) (fun x => effCar H (F x)))
      (H.rawLam (effCar H S) (fun x => effPt H (F x))))

theorem dPi_congr {S : H.Val} {F1 F2 : H.Val → H.Val}
    (h : ∀ x, H.mem x (effCar H S) → F1 x = F2 x) : dPi H S F1 = dPi H S F2 := by
  unfold dPi
  have hm := dMinDepth_congr H h
  have hpi : (∀ x, H.mem x (effCar H S) → effIsProp H (F1 x)) ↔
      (∀ x, H.mem x (effCar H S) → effIsProp H (F2 x)) :=
    ⟨fun h1 x hx => h x hx ▸ h1 x hx, fun h2 x hx => (h x hx).symm ▸ h2 x hx⟩
  by_cases hp : ∀ x, H.mem x (effCar H S) → effIsProp H (F1 x)
  · rw [ite_eq_left hp, ite_eq_left (hpi.mp hp), hm]
  · rw [ite_eq_right hp, ite_eq_right (fun h2 => hp (hpi.mpr h2)), hm]
    congr 1
    · apply H.ext; intro g; rw [H.mem_rawPi, H.mem_rawPi]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨fun p hp' => let ⟨x, hx, z, hz, hpeq⟩ := h1 p hp'; ⟨x, hx, z, h x hx ▸ hz, hpeq⟩,
               fun x hx => h x hx ▸ h2 x hx⟩
      · rintro ⟨h1, h2⟩
        exact ⟨fun p hp' => let ⟨x, hx, z, hz, hpeq⟩ := h1 p hp';
            ⟨x, hx, z, (h x hx).symm ▸ hz, hpeq⟩,
               fun x hx => (h x hx).symm ▸ h2 x hx⟩
    · exact H.rawLam_congr fun x hx => congrArg (effPt H) (h x hx)

theorem dDepth_dPi (S : H.Val) (F : H.Val → H.Val) :
    dDepth H (dPi H S F) = dMinDepth H S F + 1 := by
  unfold dPi; split
  · exact dDepth_dType H true _ _ _
  · exact dDepth_dType H false _ _ _

theorem isDType_dPi (S : H.Val) (F : H.Val → H.Val) : IsDType H (dPi H S F) := by
  unfold dPi; split
  · exact isDType_dProp H _
  · refine ⟨false, _, _, _, rfl, H.rawLam_mem_rawPi (fun x _ => effPt_mem H (F x)),
      fun h => Bool.noConfusion h, fun _ hmem => ?_⟩
    have hnot : ¬ ∀ x, H.mem x (effCar H S) → effIsProp H (F x) := ‹_›
    have ⟨x0, hx0, hnp0⟩ : ∃ x, H.mem x (effCar H S) ∧ ¬ effIsProp H (F x) := by
      apply Classical.byContradiction; intro h; apply hnot
      intro x hx; apply Classical.byContradiction; intro hnp; exact h ⟨x, hx, hnp⟩
    have happ0 := (H.mem_rawPi.mp hmem).2 x0 hx0
    rw [H.rawApp_empty] at happ0
    exact not_mem_empty_effCar H hnp0 happ0

theorem effCar_dPi (S : H.Val) (F : H.Val → H.Val) :
    effCar H (dPi H S F) = dCar H (dPi H S F) := by
  unfold effCar; rw [ite_eq_left (isDType_dPi H S F)]

/-- Proof-collapsed lambda abstraction matching `dPi`'s `Prop` vs `Type` carrier split! -/
@[expose] noncomputable def dLam (S : H.Val) (b : H.Val → H.Val) : H.Val :=
  @ite _ (∀ x, H.mem x (effCar H S) → b x = H.empty) (Classical.propDecidable _)
    H.empty (H.rawLam (effCar H S) b)

/-- Proof-collapsed application (`dApp H.empty a = H.empty`, otherwise `H.rawApp f a`). -/
@[expose] noncomputable def dApp (f a : H.Val) : H.Val :=
  @ite _ (f = H.empty) (Classical.propDecidable _) H.empty (H.rawApp f a)

theorem dLam_congr {S : H.Val} {b1 b2 : H.Val → H.Val}
    (h : ∀ x, H.mem x (effCar H S) → b1 x = b2 x) : dLam H S b1 = dLam H S b2 := by
  unfold dLam
  have hiff : (∀ x, H.mem x (effCar H S) → b1 x = H.empty) ↔
      (∀ x, H.mem x (effCar H S) → b2 x = H.empty) :=
    ⟨fun h1 x hx => (h x hx).symm.trans (h1 x hx), fun h2 x hx => (h x hx).trans (h2 x hx)⟩
  by_cases hc : ∀ x, H.mem x (effCar H S) → b1 x = H.empty
  · rw [ite_eq_left hc, ite_eq_left (hiff.mp hc)]
  · rw [ite_eq_right hc, ite_eq_right (fun h2 => hc (hiff.mpr h2))]
    exact H.rawLam_congr h

theorem dApp_dLam {S a : H.Val} {b : H.Val → H.Val} (ha : H.mem a (effCar H S)) :
    dApp H (dLam H S b) a = b a := by
  unfold dLam dApp
  by_cases hc : ∀ x, H.mem x (effCar H S) → b x = H.empty
  · rw [ite_eq_left hc, ite_eq_left rfl]; exact (hc a ha).symm
  · rw [ite_eq_right hc]
    have hne : H.rawLam (effCar H S) b ≠ H.empty := by
      intro h0
      have ⟨x0, hx0, hbx⟩ : ∃ x, H.mem x (effCar H S) ∧ b x ≠ H.empty := by
        apply Classical.byContradiction; intro hn; apply hc
        intro x hx; apply Classical.byContradiction; intro hne'; exact hn ⟨x, hx, hne'⟩
      have h1 := H.rawApp_rawLam hx0 (f := b)
      rw [h0, H.rawApp_empty] at h1; exact hbx h1.symm
    rw [ite_eq_right hne, H.rawApp_rawLam ha]

theorem dLam_mem_dPi {S : H.Val} {F b : H.Val → H.Val}
    (hb : ∀ x, H.mem x (effCar H S) → H.mem (b x) (effCar H (F x))) :
    H.mem (dLam H S b) (effCar H (dPi H S F)) := by
  rw [effCar_dPi H S F]
  unfold dPi dLam
  by_cases hp : ∀ x, H.mem x (effCar H S) → effIsProp H (F x)
  · rw [ite_eq_left hp]
    have hall : ∀ x, H.mem x (effCar H S) → b x = H.empty := fun x hx => by
      have hm := hb x hx; rw [(effCar_of_effIsProp H (hp x hx)).1, H.mem_singleton] at hm; exact hm
    rw [ite_eq_left hall, dProp, dCar_dType, H.mem_singleton]
  · rw [ite_eq_right hp, dCar_dType]
    have ⟨x0, hx0, hnp0⟩ : ∃ x, H.mem x (effCar H S) ∧ ¬ effIsProp H (F x) := by
      apply Classical.byContradiction; intro hn; apply hp
      intro x hx; apply Classical.byContradiction; intro hnp; exact hn ⟨x, hx, hnp⟩
    have hnotAll : ¬ ∀ x, H.mem x (effCar H S) → b x = H.empty := fun hall =>
      not_mem_empty_effCar H hnp0 (hall x0 hx0 ▸ hb x0 hx0)
    rw [ite_eq_right hnotAll]
    exact H.rawLam_mem_rawPi hb

theorem dApp_mem_dPi {S f a : H.Val} {F : H.Val → H.Val}
    (hf : H.mem f (effCar H (dPi H S F))) (ha : H.mem a (effCar H S)) :
    H.mem (dApp H f a) (effCar H (F a)) := by
  rw [effCar_dPi H S F] at hf
  unfold dPi at hf; unfold dApp
  by_cases hp : ∀ x, H.mem x (effCar H S) → effIsProp H (F x)
  · rw [ite_eq_left hp, dProp, dCar_dType, H.mem_singleton] at hf
    rw [ite_eq_left hf, (effCar_of_effIsProp H (hp a ha)).1, H.mem_singleton]
  · rw [ite_eq_right hp, dCar_dType] at hf
    have ⟨x0, hx0, hnp0⟩ : ∃ x, H.mem x (effCar H S) ∧ ¬ effIsProp H (F x) := by
      apply Classical.byContradiction; intro hn; apply hp
      intro x hx; apply Classical.byContradiction; intro hnp; exact hn ⟨x, hx, hnp⟩
    have hfne : f ≠ H.empty := fun h0 => by
      have h1 := (H.mem_rawPi.mp hf).2 x0 hx0; rw [h0, H.rawApp_empty] at h1
      exact not_mem_empty_effCar H hnp0 h1
    rw [ite_eq_right hfne]
    exact (H.mem_rawPi.mp hf).2 a ha

theorem dLam_dApp_eta {S f : H.Val} {F : H.Val → H.Val}
    (hf : H.mem f (effCar H (dPi H S F))) :
    dLam H S (fun x => dApp H f x) = f := by
  rw [effCar_dPi H S F] at hf
  unfold dPi at hf; unfold dLam
  by_cases hp : ∀ x, H.mem x (effCar H S) → effIsProp H (F x)
  · rw [ite_eq_left hp, dProp, dCar_dType, H.mem_singleton] at hf
    subst hf; rw [ite_eq_left (fun _ _ => by simp [dApp])]
  · rw [ite_eq_right hp, dCar_dType] at hf
    have ⟨x0, hx0, hnp0⟩ : ∃ x, H.mem x (effCar H S) ∧ ¬ effIsProp H (F x) := by
      apply Classical.byContradiction; intro hn; apply hp
      intro x hx; apply Classical.byContradiction; intro hnp; exact hn ⟨x, hx, hnp⟩
    have hfne : f ≠ H.empty := fun h0 => by
      have h1 := (H.mem_rawPi.mp hf).2 x0 hx0; rw [h0, H.rawApp_empty] at h1
      exact not_mem_empty_effCar H hnp0 h1
    have hnotAll : ¬ ∀ x, H.mem x (effCar H S) → dApp H f x = H.empty := fun hall => by
      have h1 := hall x0 hx0; unfold dApp at h1; rw [ite_eq_right hfne] at h1
      exact not_mem_empty_effCar H hnp0 (h1 ▸ (H.mem_rawPi.mp hf).2 x0 hx0)
    rw [ite_eq_right hnotAll]
    have hcongr : H.rawLam (effCar H S) (fun x => dApp H f x) =
        H.rawLam (effCar H S) (fun x => H.rawApp f x) :=
      H.rawLam_congr fun x _ => by unfold dApp; rw [ite_eq_right hfne]
    rw [hcongr]; exact H.rawLam_rawApp hf

theorem dPi_mem_dU_imax {u w : Nat} (hu : InBound u) (hw : InBound w)
    {S : H.Val} {F : H.Val → H.Val}
    (hS : H.mem S (effCar H (dU H u hu)))
    (hF : ∀ x, H.mem x (effCar H S) → H.mem (F x) (effCar H (dU H w hw))) :
    let im := if w = 0 then 0 else max u w
    ∀ him : InBound im, H.mem (dPi H S F) (effCar H (dU H im him)) := by
  intro im him
  cases w with
  | zero =>
    have hall : ∀ x, H.mem x (effCar H S) → effIsProp H (F x) := fun x hx => by
      have hfx := hF x hx; rw [effCar_dU H 0 hw] at hfx
      obtain ⟨d, hEq⟩ := (mem_dPropSet_iff H).mp hfx
      rw [hEq]; exact ⟨isDType_dProp H d, (dIsProp_dType H true d _ _).mpr rfl⟩
    rw [effCar_dU H im him]
    simp only [dUCar]
    unfold dPi; rw [ite_eq_left hall]; exact (mem_dPropSet_iff H).mpr ⟨_, rfl⟩
  | succ w' =>
    have himEq : im = max u (w' + 1) := rfl
    have himGe1 : 1 ≤ im := by rw [himEq]; omega
    have hGum := H.groth_U im himGe1 him
    have hnotProp : ¬ ∀ x, H.mem x (effCar H S) → effIsProp H (F x) := fun hall => by
      have hfx := hF (effPt H S) (effPt_mem H S)
      rw [effCar_dU H (w' + 1) hw] at hfx
      exact (H.mem_sep.mp hfx).2.2.1 (hall _ (effPt_mem H S)).2
    have hCarS : H.mem (effCar H S) (H.U im himGe1 him) := by
      cases u with
      | zero =>
        rw [effCar_dU H 0 hu] at hS
        obtain ⟨d, rfl⟩ := (mem_dPropSet_iff H).mp hS
        rw [effCar_dProp H d]; exact hGum.singleton_mem hGum.2.1
      | succ u' =>
        rw [effCar_dU H (u' + 1) hu] at hS
        obtain ⟨_, hdtS, _, hcarU⟩ := H.mem_sep.mp hS
        unfold effCar; rw [ite_eq_left hdtS]
        exact H.U_mono (by omega) (by rw [himEq]; omega) hu him hcarU
    have hCarF : ∀ x, H.mem x (effCar H S) → H.mem (effCar H (F x)) (H.U im himGe1 him) := by
      intro x hx
      have hfx := hF x hx; rw [effCar_dU H (w' + 1) hw] at hfx
      obtain ⟨_, hdtF, _, hcarU⟩ := H.mem_sep.mp hfx
      unfold effCar; rw [ite_eq_left hdtF]
      exact H.U_mono (by omega) (by rw [himEq]; omega) hw him hcarU
    have hRawPi : H.mem (H.rawPi (effCar H S) (fun x => effCar H (F x))) (H.U im himGe1 him) :=
      hGum.rawPi_mem hCarS hCarF
    have hPtMem : H.mem (H.rawLam (effCar H S) (fun x => effPt H (F x))) (H.U im himGe1 him) :=
      hGum.1 _ _ (H.rawLam_mem_rawPi fun x _ => effPt_mem H (F x)) hRawPi
    have hPiMem : H.mem (dPi H S F) (H.U im himGe1 him) := by
      unfold dPi; rw [ite_eq_right hnotProp]
      exact hGum.pair_mem (hGum.pair_mem (hGum.natVal_mem 0) (hGum.natVal_mem _))
        (hGum.pair_mem hRawPi hPtMem)
    have hnotP : ¬ dIsProp H (dPi H S F) := by
      unfold dPi; rw [ite_eq_right hnotProp]
      intro h; exact Bool.noConfusion ((dIsProp_dType H false _ _ _).mp h)
    have hCarPi : H.mem (dCar H (dPi H S F)) (H.U im himGe1 him) := by
      unfold dPi; rw [ite_eq_right hnotProp, dCar_dType]; exact hRawPi
    rw [effCar_dU H im him, dUCar_of_pos H himGe1 him]
    exact H.mem_sep.mpr ⟨hPiMem, isDType_dPi H S F, hnotP, hCarPi⟩

/-- Universe lookup in `DepthModel` (separated from `dEval` so `VLevel.eval` rewrites cleanly!). -/
@[expose] noncomputable def dSort (k : Nat) : H.Val :=
  @dite _ (InBound k) (Classical.propDecidable _) (fun h => dU H k h) (fun _ => dUnit H)

theorem dSort_pos {k : Nat} (h : InBound k) : dSort H k = dU H k h := by
  unfold dSort; exact dite_eq_left h

/-- Expression evaluator in `DepthModel`. -/
@[expose] noncomputable def dEval (M : VName → List Nat → H.Val) (v : Nat → Nat) :
    List H.Val → VExpr → H.Val
  | ρ, .bvar i => ρ.getD i (dDefault H)
  | _, .sort l => dSort H (l.eval v)
  | _, .const c ls => M c (ls.map (VLevel.eval v))
  | ρ, .app f a => dApp H (dEval M v ρ f) (dEval M v ρ a)
  | ρ, .lam A b => dLam H (dEval M v ρ A) (fun x => dEval M v (x :: ρ) b)
  | ρ, .forallE A B => dPi H (dEval M v ρ A) (fun x => dEval M v (x :: ρ) B)

theorem dEval_sort_pos (M : VName → List Nat → H.Val) (v : Nat → Nat) (ρ : List H.Val)
    (l : VLevel) (h : InBound (l.eval v)) :
    dEval H M v ρ (.sort l) = dU H (l.eval v) h :=
  dSort_pos H h

theorem dEval_liftN (M : VName → List Nat → H.Val) (v : Nat → Nat) :
    ∀ (e : VExpr) (ρa ρm ρb : List H.Val),
      dEval H M v (ρa ++ ρm ++ ρb) (e.liftN ρm.length ρa.length) =
        dEval H M v (ρa ++ ρb) e
  | .bvar i, ρa, ρm, ρb => by
    simp only [VExpr.liftN]
    by_cases h : ρa.length ≤ i
    · simp only [h, ↓reduceIte, dEval, List.getD]
      rw [List.append_assoc, List.getElem?_append_right (by omega),
        List.getElem?_append_right (by omega), List.getElem?_append_right h]
      have h1 : i + ρm.length - ρa.length - ρm.length = i - ρa.length := by omega
      rw [h1]
    · simp only [h, ↓reduceIte, dEval, List.getD]
      rw [List.append_assoc, List.getElem?_append_left (by omega),
        List.getElem?_append_left (by omega)]
  | .sort _, _, _, _ => rfl
  | .const _ _, _, _, _ => rfl
  | .app f a, ρa, ρm, ρb => by
    simp only [VExpr.liftN, dEval, dEval_liftN M v f ρa ρm ρb, dEval_liftN M v a ρa ρm ρb]
  | .lam A b, ρa, ρm, ρb => by
    simp only [VExpr.liftN, dEval, dEval_liftN M v A ρa ρm ρb]
    exact dLam_congr H fun x _ => dEval_liftN M v b (x :: ρa) ρm ρb
  | .forallE A B, ρa, ρm, ρb => by
    simp only [VExpr.liftN, dEval, dEval_liftN M v A ρa ρm ρb]
    exact dPi_congr H fun x _ => dEval_liftN M v B (x :: ρa) ρm ρb

theorem dEval_inst (M : VName → List Nat → H.Val) (v : Nat → Nat) :
    ∀ (e a : VExpr) (ρa ρb : List H.Val),
      dEval H M v (ρa ++ ρb) (e.inst a ρa.length) =
        dEval H M v (ρa ++ dEval H M v ρb a :: ρb) e
  | .bvar i, a, ρa, ρb => by
    simp only [VExpr.inst]
    by_cases h1 : i < ρa.length
    · simp only [h1, ↓reduceIte, dEval, List.getD, List.getElem?_append_left h1]
    · simp only [h1, ↓reduceIte]
      by_cases h2 : i = ρa.length
      · subst h2; simp only [↓reduceIte]
        have hL := dEval_liftN H M v a [] ρa ρb
        simp only [List.nil_append, List.length_nil] at hL; rw [hL]
        simp [dEval, List.getD]
      · simp only [h2, ↓reduceIte, dEval, List.getD,
          List.getElem?_append_right (show ρa.length ≤ i - 1 by omega),
          List.getElem?_append_right (show ρa.length ≤ i by omega)]
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (show i - ρa.length ≠ 0 by omega)
        have hsub : i - 1 - ρa.length = k := by omega
        rw [hk, hsub, List.getElem?_cons_succ]
  | .sort _, _, _, _ => rfl
  | .const _ _, _, _, _ => rfl
  | .app f x, a, ρa, ρb => by
    simp only [VExpr.inst, dEval, dEval_inst M v f a ρa ρb, dEval_inst M v x a ρa ρb]
  | .lam A b, a, ρa, ρb => by
    simp only [VExpr.inst, dEval, dEval_inst M v A a ρa ρb]
    exact dLam_congr H fun x _ => dEval_inst M v b a (x :: ρa) ρb
  | .forallE A B, a, ρa, ρb => by
    simp only [VExpr.inst, dEval, dEval_inst M v A a ρa ρb]
    exact dPi_congr H fun x _ => dEval_inst M v B a (x :: ρa) ρb

theorem dEval_closed0 (M : VName → List Nat → H.Val) (v : Nat → Nat)
    {e : VExpr} (hcl : e.ClosedN 0) (ρ : List H.Val) :
    dEval H M v ρ e = dEval H M v [] e := by
  have h := dEval_liftN H M v e [] ρ []
  simp only [List.nil_append, List.append_nil, List.length_nil, VExpr.liftN_closed hcl] at h
  exact h

theorem dEval_levelWF (M : VName → List Nat → H.Val) {U : Nat} {v1 v2 : Nat → Nat}
    {e : VExpr} (hlw : e.LevelWF U) (hv : ∀ i, i < U → v1 i = v2 i) :
    ∀ ρ, dEval H M v1 ρ e = dEval H M v2 ρ e := by
  have hlv : ∀ l : VLevel, l.WF U → l.eval v1 = l.eval v2 := by
    intro l; induction l with
    | zero => intro _; rfl
    | succ _ ih => intro h; simp [VLevel.eval, ih h]
    | max _ _ ih1 ih2 | imax _ _ ih1 ih2 => intro ⟨h1, h2⟩; simp [VLevel.eval, ih1 h1, ih2 h2]
    | param i => intro hi; exact hv i hi
  induction e with
  | bvar _ => intro _; rfl
  | sort l => intro _; dsimp only [dEval]; rw [hlv l hlw]
  | const c ls =>
    intro _; simp only [dEval]
    congr 1; exact List.map_congr_left fun l hl => hlv l (hlw l hl)
  | app _ _ ih1 ih2 => intro ρ; simp only [dEval, ih1 hlw.1 ρ, ih2 hlw.2 ρ]
  | lam _ _ ih1 ih2 =>
    intro ρ; simp only [dEval, ih1 hlw.1 ρ]; exact dLam_congr H fun x _ => ih2 hlw.2 (x :: ρ)
  | forallE _ _ ih1 ih2 =>
    intro ρ; simp only [dEval, ih1 hlw.1 ρ]; exact dPi_congr H fun x _ => ih2 hlw.2 (x :: ρ)

theorem dEval_instL (M : VName → List Nat → H.Val) (v : Nat → Nat) (ls : List VLevel) :
    ∀ (e : VExpr) (ρ : List H.Val),
      dEval H M v ρ (e.instL ls) =
        dEval H M (fun i => (ls.map (VLevel.eval v)).getD i 0) ρ e
  | .bvar _, _ => rfl
  | .sort l, _ => by dsimp only [VExpr.instL, dEval]; rw [vLevel_eval_inst_md]
  | .const c ls0, _ => by
    simp only [VExpr.instL, dEval, List.map_map]; congr 1
    exact List.map_congr_left fun l _ => vLevel_eval_inst_md v ls l
  | .app f a, ρ => by simp only [VExpr.instL, dEval, dEval_instL M v ls f ρ, dEval_instL M v ls a ρ]
  | .lam A b, ρ => by
    simp only [VExpr.instL, dEval, dEval_instL M v ls A ρ]
    exact dLam_congr H fun x _ => dEval_instL M v ls b (x :: ρ)
  | .forallE A B, ρ => by
    simp only [VExpr.instL, dEval, dEval_instL M v ls A ρ]
    exact dPi_congr H fun x _ => dEval_instL M v ls B (x :: ρ)

theorem dEval_hasConst_false {M1 M2 : VName → List Nat → H.Val} {pred : VName → Bool} {e : VExpr}
    (h : e.hasConst pred = false) (hag : ∀ c us, pred c = false → M1 c us = M2 c us) (v ρ) :
    dEval H M1 v ρ e = dEval H M2 v ρ e := by
  induction e generalizing ρ with
  | bvar _ | sort _ => rfl
  | const c ls => simp only [VExpr.hasConst] at h; simp only [dEval, hag c _ h]
  | app _ _ ih1 ih2 =>
    simp only [VExpr.hasConst, Bool.or_eq_false_iff] at h
    simp only [dEval, ih1 h.1 ρ, ih2 h.2 ρ]
  | lam _ _ ih1 ih2 =>
    simp only [VExpr.hasConst, Bool.or_eq_false_iff] at h
    simp only [dEval, ih1 h.1 ρ]; exact dLam_congr H fun x _ => ih2 h.2 (x :: ρ)
  | forallE _ _ ih1 ih2 =>
    simp only [VExpr.hasConst, Bool.or_eq_false_iff] at h
    simp only [dEval, ih1 h.1 ρ]; exact dPi_congr H fun x _ => ih2 h.2 (x :: ρ)

/-- Total valuation membership for ANY `Γ : List VExpr` (including ill-formed `Γ`!). -/
inductive DCtxRel (M : VName → List Nat → H.Val) (v : Nat → Nat) :
    List VExpr → List H.Val → Prop where
  | nil : DCtxRel M v [] []
  | cons {Γ : List VExpr} {ρ : List H.Val} {A : VExpr} {x : H.Val} :
      DCtxRel M v Γ ρ →
      H.mem x (effCar H (dEval H M v ρ A)) →
      DCtxRel M v (A :: Γ) (x :: ρ)

theorem dCtxRel_exists (M : VName → List Nat → H.Val) (v : Nat → Nat) (Γ : List VExpr) :
    ∃ ρ, DCtxRel H M v Γ ρ := by
  induction Γ with
  | nil => exact ⟨[], .nil⟩
  | cons A _ ih =>
    obtain ⟨ρ, hρ⟩ := ih
    exact ⟨effPt H (dEval H M v ρ A) :: ρ, .cons hρ (effPt_mem H _)⟩

theorem dCtxRel_vLookup {M : VName → List Nat → H.Val} {v : Nat → Nat}
    {Γ : List VExpr} {ρ : List H.Val} (hρ : DCtxRel H M v Γ ρ) :
    ∀ {i : Nat} {A : VExpr}, VLookup Γ i A →
      H.mem (ρ.getD i (dDefault H)) (effCar H (dEval H M v ρ A)) := by
  induction hρ with
  | nil => intro _ _ hv; cases hv
  | @cons Γ0 ρ0 A0 x _ hx ih =>
    intro i A hv; cases hv with
    | zero =>
      have hL := dEval_liftN H M v A0 [] [x] ρ0
      simp only [List.nil_append, List.length_nil, List.length_singleton,
        List.singleton_append] at hL
      rw [hL]; exact hx
    | @succ _ _ B _ hv' =>
      have hL := dEval_liftN H M v B [] [x] ρ0
      simp only [List.nil_append, List.length_nil, List.length_singleton,
        List.singleton_append] at hL
      rw [hL]; exact ih hv'

/-- Environment model contract for `DepthModel` (for `oc = False`, or any `oc` whose projections
are preserved). -/
structure DEnvModel (bud : VBudget) (env : Spec.VEnv) (M : VName → List Nat → H.Val) : Prop where
  consts_ok : ∀ c ci us, env.constants c = some ci → us.length = ci.uvars → bud.okConst c us →
    H.mem (M c us) (effCar H (dEval H M (fun i => us.getD i 0) [] ci.type))
  defeqs_ok : ∀ df us, env.defeqs df → us.length = df.uvars → bud.okDefEq df us →
    let v := fun i => us.getD i 0
    dEval H M v [] df.lhs = dEval H M v [] df.rhs ∧
    H.mem (dEval H M v [] df.lhs) (effCar H (dEval H M v [] df.type))

/-- **Master Soundness of `DepthModel` for 19-Rule `IsDefEqCastB` (`oc = False`)**:
every `IsDefEqCastB` judgment evaluates to literal `=` and `effCar`-membership under EVERY
`DCtxRel` (including ill-formed `Γ`!) — ZERO `CtxWF`, ZERO Church-Rosser! -/
theorem dEval_sound {bud : VBudget} {env : Spec.VEnv} {M : VName → List Nat → H.Val}
    (hcl : env.Closed) (hM : DEnvModel H bud env M)
    {U : Nat} {v : Nat → Nat} {Γ : List VExpr} {e1 e2 A : VExpr}
    (h : IsDefEqCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ e1 e2 A) :
    ∀ {ρ : List H.Val}, DCtxRel H M v Γ ρ →
      dEval H M v ρ e1 = dEval H M v ρ e2 ∧
      H.mem (dEval H M v ρ e1) (effCar H (dEval H M v ρ A)) := by
  induction h with
  | bvar hl => intro ρ hρ; exact ⟨rfl, dCtxRel_vLookup H hρ hl⟩
  | symm _ ih =>
    intro ρ hρ; obtain ⟨heq, hm⟩ := ih hρ; exact ⟨heq.symm, heq ▸ hm⟩
  | trans _ _ ih1 ih2 =>
    intro ρ hρ; obtain ⟨he1, hm1⟩ := ih1 hρ; obtain ⟨he2, _⟩ := ih2 hρ
    exact ⟨he1.trans he2, hm1⟩
  | @sortDF _ l1 l2 _ _ heq hBs =>
    intro ρ _
    have hB1 : InBound (l1.eval v) := H.inBound_down (Nat.le_succ _) hBs
    have hB2 : InBound (l2.eval v) := heq v ▸ hB1
    refine ⟨?_, ?_⟩
    · rw [dEval_sort_pos H M v ρ l1 hB1, dEval_sort_pos H M v ρ l2 hB2]; congr 1; exact heq v
    · rw [dEval_sort_pos H M v ρ l1 hB1, dEval_sort_pos H M v ρ (.succ l1) hBs]
      exact dU_mem_succ H (l1.eval v) hB1 hBs
  | @constDF _ c ci ls1 ls2 hc hl1 _ _ _ heq hok =>
    intro ρ _
    have hmap : ls1.map (VLevel.eval v) = ls2.map (VLevel.eval v) := map_eval_of_listEquiv_md heq
    have hwf := hcl.1 c ci hc
    have hty : dEval H M v ρ (ci.type.instL ls1) =
        dEval H M (fun i => (ls1.map (VLevel.eval v)).getD i 0) [] ci.type := by
      rw [dEval_closed0 H M v (VExpr.closedN_instL hwf.2) ρ, dEval_instL]
    refine ⟨by simp only [dEval, hmap], ?_⟩
    rw [hty]; exact hM.consts_ok c ci (ls1.map (VLevel.eval v)) hc (by simp [hl1]) hok
  | @appDF _ _ _ a1 _ _ B _ _ ihf iha =>
    intro ρ hρ
    obtain ⟨hef, hmf⟩ := ihf hρ; obtain ⟨hea, hma⟩ := iha hρ
    have hinst := dEval_inst H M v B a1 [] ρ; simp only [List.nil_append, List.length_nil] at hinst
    refine ⟨by simp only [dEval, hef, hea], ?_⟩
    simp only [dEval] at hmf ⊢; rw [hinst]; exact dApp_mem_dPi H hmf hma
  | lamDF _ _ _ ihA ihb =>
    intro ρ hρ
    obtain ⟨heA, _⟩ := ihA hρ
    refine ⟨?_, ?_⟩
    · simp only [dEval, heA]
      exact dLam_congr H fun x hx => (ihb (.cons hρ (heA ▸ hx))).1
    · simp only [dEval]
      exact dLam_mem_dPi H fun x hx => (ihb (.cons hρ hx)).2
  | @forallEDF _ _ _ _ _ u w hBu hBw _ _ ihA ihB =>
    intro ρ hρ
    obtain ⟨heA, hmA⟩ := ihA hρ
    have hBim : InBound ((VLevel.imax u w).eval v) := by
      simp only [VLevel.eval]; split
      · exact H.inBound_zero
      · change InBound (max (u.eval v) (w.eval v))
        by_cases hle : u.eval v ≤ w.eval v
        · rw [Nat.max_eq_right hle]; exact hBw
        · rw [Nat.max_eq_left (Nat.le_of_not_le hle)]; exact hBu
    refine ⟨?_, ?_⟩
    · simp only [dEval, heA]
      exact dPi_congr H fun x hx => (ihB (.cons hρ (heA ▸ hx))).1
    · simp only [dEval, dSort_pos H hBu] at hmA
      simp only [dEval, dSort_pos H hBim]
      exact dPi_mem_dU_imax H hBu hBw hmA (fun x hx => by
        have h1 := (ihB (.cons hρ hx)).2; simp only [dEval, dSort_pos H hBw] at h1; exact h1) hBim
  | defeq _ _ _ ihAB ihe =>
    intro ρ hρ; obtain ⟨heAB, _⟩ := ihAB hρ; obtain ⟨hee, hme⟩ := ihe hρ
    exact ⟨hee, heAB ▸ hme⟩
  | @beta _ A b a B _ _ _ _ _ _ ihb iha =>
    intro ρ hρ; obtain ⟨_, hma⟩ := iha hρ
    have hb1 := dEval_inst H M v b a [] ρ
    have hB1 := dEval_inst H M v B a [] ρ
    simp only [List.nil_append, List.length_nil] at hb1 hB1
    refine ⟨?_, ?_⟩
    · simp only [dEval]; rw [dApp_dLam H hma, hb1]
    · simp only [dEval]; rw [dApp_dLam H hma, hB1]; exact (ihb (.cons hρ hma)).2
  | @eta _ f A B _ _ _ _ ihf _ =>
    intro ρ hρ; obtain ⟨_, hmf⟩ := ihf hρ
    have heta : ∀ x, dEval H M v (x :: ρ) (.app (f.liftN 1 0) (.bvar 0)) =
        dApp H (dEval H M v ρ f) x := fun x => by
      simp only [dEval, List.getD_cons_zero]
      have hL := dEval_liftN H M v f [] [x] ρ
      simp only [List.nil_append, List.length_nil, List.length_singleton,
        List.singleton_append] at hL
      rw [hL]
    have hEq : dEval H M v ρ (.lam A (.app (f.liftN 1 0) (.bvar 0))) = dEval H M v ρ f := by
      change dLam H (dEval H M v ρ A)
          (fun x => dEval H M v (x :: ρ) (.app (f.liftN 1 0) (.bvar 0))) = dEval H M v ρ f
      rw [dLam_congr H fun x _ => heta x]
      exact dLam_dApp_eta H hmf
    exact ⟨hEq, hEq ▸ hmf⟩
  | proofIrrel _ _ _ ihp ih1 ih2 =>
    intro ρ hρ
    obtain ⟨_, hmp⟩ := ihp hρ; obtain ⟨_, hm1⟩ := ih1 hρ; obtain ⟨_, hm2⟩ := ih2 hρ
    rw [dEval_sort_pos H M v ρ .zero H.inBound_zero] at hmp
    dsimp only [VLevel.eval] at hmp
    rw [effCar_dU H 0 H.inBound_zero] at hmp
    obtain ⟨d, hd⟩ := (mem_dPropSet_iff H).mp hmp
    have hc := (effCar_of_effIsProp H ⟨hd ▸ isDType_dProp H d,
      hd ▸ (dIsProp_dType H true d _ _).mpr rfl⟩).1
    rw [hc, H.mem_singleton] at hm1 hm2
    exact ⟨hm1.trans hm2.symm, by rw [hc, H.mem_singleton]; exact hm1⟩
  | @extra _ df ls hdf hlen _ hok =>
    intro ρ _
    have hwf := hcl.2 df hdf
    have hconv : ∀ (e : VExpr), e.ClosedN 0 → dEval H M v ρ (e.instL ls) =
        dEval H M (fun i => (ls.map (VLevel.eval v)).getD i 0) [] e := fun e hc => by
      rw [dEval_closed0 H M v (VExpr.closedN_instL hc) ρ, dEval_instL]
    rw [hconv df.lhs hwf.1.2, hconv df.rhs hwf.2.1.2, hconv df.type hwf.2.2.2]
    exact hM.defeqs_ok df (ls.map (VLevel.eval v)) hdf (by simp [hlen]) hok
  | defeq_cast _ _ ih1 ih2 =>
    intro ρ hρ; exact ⟨(ih1 hρ).1, (ih2 hρ).2⟩
  | @ctx_conv pre Γ0 A1 A2 _ _ _ _ _ _ _ ihA ihe =>
    intro ρ hρ
    have hsplit : ∀ (ps : List VExpr) (ρp : List H.Val),
        DCtxRel H M v (ps ++ A2 :: Γ0) ρp → DCtxRel H M v (ps ++ A1 :: Γ0) ρp := by
      intro ps; induction ps with
      | nil =>
        intro ρp hr; cases hr with | cons htl hx =>
        have hEq := (ihA htl).1; exact .cons htl (hEq ▸ hx)
      | cons B _ ihp =>
        intro ρp hr; cases hr with | cons htl hx => exact .cons (ihp _ htl) hx
    exact ihe (hsplit pre ρ hρ)
  | lam_congr_dom _ _ _ ihA ihL =>
    intro ρ hρ; obtain ⟨heA, _⟩ := ihA hρ; obtain ⟨_, hmL⟩ := ihL hρ
    exact ⟨by simp only [dEval, heA], hmL⟩
  | proj_coherence_prop h | proj_coherence_sort h | proj_coherence_eqTy h => exact False.elim h

/-- **Unconditional `pi_spine_bound` Discharge via `DepthModel` (`0` Church-Rosser, `0` `CtxWF`)**:
for ANY `SemHierarchy InBound` and ANY `DEnvModel H bud env M` (`oc = False`), EVERY `T` in EVERY
context `Γ` has a finite `PiSpineBoundCastB` bound `d := dDepth H (dEval H M v ρ T)`! -/
theorem pi_spine_bound_of_dEnvModel {bud : VBudget} {env : Spec.VEnv}
    {M : VName → List Nat → H.Val} (hcl : env.Closed) (hM : DEnvModel H bud env M)
    {U : Nat} {v : Nat → Nat} {Γ : List VExpr} {T : VExpr} :
    ∃ d : Nat, PiSpineBoundCastB InBound bud env (fun _ _ _ _ _ _ => False) U v d Γ T := by
  have haux : ∀ (d : Nat) (Γ0 : List VExpr) (T0 : VExpr) (ρ0 : List H.Val),
      DCtxRel H M v Γ0 ρ0 → dDepth H (dEval H M v ρ0 T0) = d →
      PiSpineBoundCastB InBound bud env (fun _ _ _ _ _ _ => False) U v d Γ0 T0 := by
    intro d; induction d with
    | zero =>
      intro Γ0 T0 ρ0 hρ0 hd0 A B w h
      have hEq := (dEval_sound H hcl hM h hρ0).1
      have hD := congrArg (dDepth H) hEq
      rw [hd0] at hD; simp only [dEval, dDepth_dPi] at hD
      exact Nat.succ_ne_zero _ hD.symm
    | succ k ih =>
      intro Γ0 T0 ρ0 hρ0 hdk A B w h1 nxt w' h2
      have hEq1 := (dEval_sound H hcl hM h1 hρ0).1
      have hD := congrArg (dDepth H) hEq1
      rw [hdk] at hD; simp only [dEval, dDepth_dPi] at hD
      have hmin : dMinDepth H (dEval H M v ρ0 A) (fun x => dEval H M v (x :: ρ0) B) = k :=
        Nat.succ.inj hD.symm
      obtain ⟨x0, hx0, hdx0⟩ :=
        dMinDepth_spec H (dEval H M v ρ0 A) (fun x => dEval H M v (x :: ρ0) B)
      have hρ1 : DCtxRel H M v (A :: Γ0) (x0 :: ρ0) := .cons hρ0 hx0
      have hEq2 := (dEval_sound H hcl hM h2 hρ1).1
      exact ih (A :: Γ0) nxt (x0 :: ρ0) hρ1 (by rw [← hEq2, hdx0, hmin])
  obtain ⟨ρ, hρ⟩ := dCtxRel_exists H M v Γ
  exact ⟨dDepth H (dEval H M v ρ T), haux _ Γ T ρ hρ rfl⟩

/-! ### `DEnvModel` Preservation Combinators (`empty`, `ax`/`thm`, `defn`, `Bool`, `Nat`, `PUnit`)
-/

theorem dEnvModel_empty (bud : VBudget) :
    DEnvModel H bud Spec.VEnv.empty (fun _ _ => dDefault H) :=
  ⟨(fun _ _ _ hc => nomatch hc), fun _ _ hd => False.elim hd⟩

theorem dEnvModel_mono_bud {bud bud' : VBudget} {env : Spec.VEnv} {M : VName → List Nat → H.Val}
    (hC : ∀ c us, bud'.okConst c us → bud.okConst c us)
    (hD : ∀ df us, bud'.okDefEq df us → bud.okDefEq df us)
    (hM : DEnvModel H bud env M) : DEnvModel H bud' env M :=
  ⟨fun c ci us hc hl hok => hM.consts_ok c ci us hc hl (hC c us hok),
   fun df us hd hl hok => hM.defeqs_ok df us hd hl (hD df us hok)⟩

theorem dEnvModel_addConst_fresh {bud bud' : VBudget} {env : Spec.VEnv}
    {M : VName → List Nat → H.Val} {nm : VName} {ci : VConstant}
    (huses : EnvUsesOnlyDeclared env) (hM : DEnvModel H bud env M)
    (hfresh : env.constants nm = none)
    (htyU : ci.type.hasConst (fun n => (env.constants n).isNone) = false)
    (hbudC : ∀ c us, c ≠ nm → bud'.okConst c us → bud.okConst c us)
    (hbudD : ∀ df us, bud'.okDefEq df us → bud.okDefEq df us) :
    DEnvModel H bud' (env.addConstRaw nm ci)
      (fun c us => if c = nm then effPt H (dEval H M (fun i => us.getD i 0) [] ci.type)
        else M c us) := by
  let M' := fun c us =>
    if c = nm then effPt H (dEval H M (fun i => us.getD i 0) [] ci.type) else M c us
  have hag : ∀ c us, (env.constants c).isNone = false → M' c us = M c us := fun c us hc => by
    have hne : c ≠ nm := fun h => by rw [h, hfresh] at hc; cases hc
    simp [M', hne]
  refine ⟨fun c ci0 us hc hl hok => ?_, fun df us hd hl hok => ?_⟩
  · by_cases hEq : c = nm
    · subst hEq; simp only [Spec.VEnv.addConstRaw, ↓reduceIte, Option.some.injEq] at hc; subst hc
      change H.mem (M' c us) (effCar H (dEval H M' (fun i => us.getD i 0) [] ci.type))
      rw [dEval_hasConst_false H htyU hag]; simp only [M', ↓reduceIte]; exact effPt_mem H _
    · simp only [Spec.VEnv.addConstRaw, hEq, ↓reduceIte] at hc
      change H.mem (M' c us) (effCar H (dEval H M' (fun i => us.getD i 0) [] ci0.type))
      rw [dEval_hasConst_false H (huses.1 c ci0 hc) hag]; simp only [M', hEq, ↓reduceIte]
      exact hM.consts_ok c ci0 us hc hl (hbudC c us hEq hok)
  · have hu := huses.2 df hd
    dsimp only; rw [dEval_hasConst_false H hu.1 hag, dEval_hasConst_false H hu.2.1 hag,
      dEval_hasConst_false H hu.2.2 hag]
    exact hM.defeqs_ok df us hd hl (hbudD df us hok)

theorem dEnvModel_addDefn {bud bud' : VBudget} {env : Spec.VEnv}
    {M : VName → List Nat → H.Val} {nm : VName} {uvars : Nat} {ty val : VExpr}
    (hcl : env.Closed) (huses : EnvUsesOnlyDeclared env) (hM : DEnvModel H bud env M)
    (hfresh : env.constants nm = none)
    (htyU : ty.hasConst (fun n => (env.constants n).isNone) = false)
    (hvalU : val.hasConst (fun n => (env.constants n).isNone) = false)
    (hbudC : ∀ c us, c ≠ nm → bud'.okConst c us → bud.okConst c us)
    (hbudD : ∀ df us, df ≠ ⟨uvars, .const nm (VLevel.params uvars), val, ty⟩ →
      bud'.okDefEq df us → bud.okDefEq df us)
    (hvalTy : ∀ us, us.length = uvars →
      (bud'.okConst nm us ∨ bud'.okDefEq ⟨uvars, .const nm (VLevel.params uvars), val, ty⟩ us) →
      HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) uvars (fun i => us.getD i 0) []
        val ty) :
    DEnvModel H bud'
      ((env.addConstRaw nm ⟨uvars, ty⟩).addDefEq
        ⟨uvars, .const nm (VLevel.params uvars), val, ty⟩)
      (fun c us => if c = nm then dEval H M (fun i => us.getD i 0) [] val else M c us) := by
  let M' := fun c us => if c = nm then dEval H M (fun i => us.getD i 0) [] val else M c us
  have hag : ∀ c us, (env.constants c).isNone = false → M' c us = M c us := fun c us hc => by
    have hne : c ≠ nm := fun h => by rw [h, hfresh] at hc; cases hc
    simp [M', hne]
  refine ⟨fun c ci0 us hc hl hok => ?_, fun df us hd hl hok => ?_⟩
  · by_cases hEq : c = nm
    · subst hEq; simp only [Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw, ↓reduceIte,
        Option.some.injEq] at hc; subst hc
      change H.mem (M' c us) (effCar H (dEval H M' (fun i => us.getD i 0) [] ty))
      rw [dEval_hasConst_false H htyU hag]; simp only [M', ↓reduceIte]
      exact (dEval_sound H hcl hM (hvalTy us hl (Or.inl hok)) .nil).2
    · simp only [Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw, hEq, ↓reduceIte] at hc
      change H.mem (M' c us) (effCar H (dEval H M' (fun i => us.getD i 0) [] ci0.type))
      rw [dEval_hasConst_false H (huses.1 c ci0 hc) hag]; simp only [M', hEq, ↓reduceIte]
      exact hM.consts_ok c ci0 us hc hl (hbudC c us hEq hok)
  · rcases hd with hdOld | rfl
    · have hne : df ≠ ⟨uvars, .const nm (VLevel.params uvars), val, ty⟩ := fun heq => by
        subst heq; have h1 := (huses.2 _ hdOld).1; simp [VExpr.hasConst, hfresh] at h1
      have hu := huses.2 df hdOld
      dsimp only; rw [dEval_hasConst_false H hu.1 hag, dEval_hasConst_false H hu.2.1 hag,
        dEval_hasConst_false H hu.2.2 hag]
      exact hM.defeqs_ok df us hdOld hl (hbudD df us hne hok)
    · dsimp only
      rw [dEval_hasConst_false H hvalU hag, dEval_hasConst_false H htyU hag]
      have hL : dEval H M' (fun i => us.getD i 0) [] (.const nm (VLevel.params uvars)) =
          dEval H M (fun i => us.getD i 0) [] val := by
        simp only [dEval, params_map_eval_getD_md hl, M', ↓reduceIte]
      rw [hL]
      exact ⟨rfl, (dEval_sound H hcl hM (hvalTy us hl (Or.inr hok)) .nil).2⟩

private def boolRecTyV : VExpr :=
  .forallE (.forallE (.const vNameBool []) (.sort (.param 0)))
    (.forallE (.app (.bvar 0) (.const vNameBoolFalse []))
      (.forallE (.app (.bvar 1) (.const vNameBoolTrue []))
        (.forallE (.const vNameBool []) (.app (.bvar 3) (.bvar 0)))))

private def boolIotaFalseDf : VDefEq :=
  ⟨1,
    .lam (.forallE (.const vNameBool []) (.sort (.param 0)))
      (.lam (.app (.bvar 0) (.const vNameBoolFalse []))
        (.lam (.app (.bvar 1) (.const vNameBoolTrue []))
          (.app (.app (.app (.app (.const vNameBool.mkRec [.param 0]) (.bvar 2)) (.bvar 1))
            (.bvar 0)) (.const vNameBoolFalse [])))),
    .lam (.forallE (.const vNameBool []) (.sort (.param 0)))
      (.lam (.app (.bvar 0) (.const vNameBoolFalse []))
        (.lam (.app (.bvar 1) (.const vNameBoolTrue [])) (.bvar 1))),
    .forallE (.forallE (.const vNameBool []) (.sort (.param 0)))
      (.forallE (.app (.bvar 0) (.const vNameBoolFalse []))
        (.forallE (.app (.bvar 1) (.const vNameBoolTrue []))
          (.app (.bvar 2) (.const vNameBoolFalse []))))⟩

private def boolIotaTrueDf : VDefEq :=
  ⟨1,
    .lam (.forallE (.const vNameBool []) (.sort (.param 0)))
      (.lam (.app (.bvar 0) (.const vNameBoolFalse []))
        (.lam (.app (.bvar 1) (.const vNameBoolTrue []))
          (.app (.app (.app (.app (.const vNameBool.mkRec [.param 0]) (.bvar 2)) (.bvar 1))
            (.bvar 0)) (.const vNameBoolTrue [])))),
    .lam (.forallE (.const vNameBool []) (.sort (.param 0)))
      (.lam (.app (.bvar 0) (.const vNameBoolFalse []))
        (.lam (.app (.bvar 1) (.const vNameBoolTrue [])) (.bvar 0))),
    .forallE (.forallE (.const vNameBool []) (.sort (.param 0)))
      (.forallE (.app (.bvar 0) (.const vNameBoolFalse []))
        (.forallE (.app (.bvar 1) (.const vNameBoolTrue []))
          (.app (.bvar 2) (.const vNameBoolTrue []))))⟩

private theorem vBoolDecl_constants_eq (env : Spec.VEnv) (c : VName) :
    (vBoolDecl.addInduct env).constants c =
      if c = vNameBool.mkRec then some ⟨1, boolRecTyV⟩
      else if c = vNameBoolTrue then some ⟨0, .const vNameBool []⟩
      else if c = vNameBoolFalse then some ⟨0, .const vNameBool []⟩
      else if c = vNameBool then some ⟨0, .sort (.succ .zero)⟩
      else env.constants c := rfl

private theorem vBoolDecl_allDefEqs_eq :
    vBoolDecl.allDefEqs = [boolIotaFalseDf, boolIotaTrueDf] := rfl

private theorem vBoolDecl_iotaDefEqs_eq :
    vBoolDecl.iotaDefEqs = [boolIotaFalseDf, boolIotaTrueDf] := rfl

@[expose] def dBoolFalseVal : H.Val := H.pair (H.natVal 0) H.empty

@[expose] def dBoolTrueVal : H.Val := H.pair (H.natVal 1) H.empty

@[expose] def dBoolVal : H.Val :=
  dType H false 0 (H.insert (dBoolFalseVal H) (H.singleton (dBoolTrueVal H))) (dBoolFalseVal H)

/-- Add canonical `vBoolDecl` (`Bool`, `Bool.false`, `Bool.true`, `Bool.rec` + both iota rules!)
to ANY `DEnvModel`! -/
theorem dEnvModel_addBool {bud : VBudget} {env : Spec.VEnv} {M : VName → List Nat → H.Val}
    (huses : EnvUsesOnlyDeclared env) (hM : DEnvModel H bud env M)
    (hfB : env.constants vNameBool = none) (hfF : env.constants vNameBoolFalse = none)
    (hfT : env.constants vNameBoolTrue = none) (hfR : env.constants vNameBool.mkRec = none)
    {okInd : List Nat → Prop} :
    ∃ M', DEnvModel H (addInductBudget (InBound := InBound) bud vBoolDecl okInd)
      (vBoolDecl.addInduct env) M' ∧
      (∀ c us, (env.constants c).isNone = false → M' c us = M c us) ∧
      M' vNameBool [] = dBoolVal H ∧
      M' vNameBoolFalse [] = dBoolFalseVal H ∧
      M' vNameBoolTrue [] = dBoolTrueVal H := by
  have hG1 := H.groth_U 1 (Nat.le_refl 1) H.inBound_one
  let bF : H.Val := H.pair (H.natVal 0) H.empty
  let bT : H.Val := H.pair (H.natVal 1) H.empty
  have hbFne : bF ≠ H.empty := H.pair_ne_empty _ _
  have hbTne : bT ≠ H.empty := H.pair_ne_empty _ _
  have hbFT : bF ≠ bT := fun h => absurd (H.natVal_inj (by
    have := congrArg H.fst h; simpa [bF, bT, H.fst_pair] using this)) (by decide)
  let carB : H.Val := H.insert bF (H.singleton bT)
  let tyB : H.Val := dType H false 0 carB bF
  have hdtB : IsDType H tyB :=
    ⟨false, 0, carB, bF, rfl, H.mem_insert.mpr (Or.inl rfl), fun h => Bool.noConfusion h,
     fun _ hm => (H.mem_insert.mp hm).elim (fun h => hbFne h.symm)
       (fun h => hbTne (H.mem_singleton.mp h).symm)⟩
  have hcarB_U1 : H.mem carB (H.U 1 (Nat.le_refl 1) H.inBound_one) :=
    hG1.2.2.1 _ _ (hG1.pair_mem (hG1.natVal_mem 0) hG1.2.1)
      (hG1.singleton_mem (hG1.pair_mem (hG1.natVal_mem 1) hG1.2.1))
  have htyB_U1 : H.mem tyB (H.U 1 (Nat.le_refl 1) H.inBound_one) :=
    hG1.pair_mem (hG1.pair_mem (hG1.natVal_mem 0) (hG1.natVal_mem 0))
      (hG1.pair_mem hcarB_U1 (hG1.pair_mem (hG1.natVal_mem 0) hG1.2.1))
  let recVal (u : Nat) : H.Val :=
    @dite _ (InBound u) (Classical.propDecidable _)
      (fun hu =>
        dLam H (dPi H tyB (fun _ => dU H u hu)) fun mot =>
          dLam H (dApp H mot bF) fun cf =>
            dLam H (dApp H mot bT) fun ct =>
              dLam H tyB fun x => @ite _ (x = bF) (Classical.propDecidable _) cf ct)
      (fun _ => dDefault H)
  let M' : VName → List Nat → H.Val := fun c us =>
    if c = vNameBool then tyB
    else if c = vNameBoolFalse then bF
    else if c = vNameBoolTrue then bT
    else if c = vNameBool.mkRec then recVal (us.getD 0 0)
    else M c us
  have hneBF : vNameBool ≠ vNameBoolFalse := VName.mkStr1_ne_mkStr2 "Bool" "Bool" "false"
  have hneBT : vNameBool ≠ vNameBoolTrue := VName.mkStr1_ne_mkStr2 "Bool" "Bool" "true"
  have hneBR : vNameBool ≠ vNameBool.mkRec := VName.mkStr1_ne_mkStr2 "Bool" "Bool" "rec"
  have hneFT : vNameBoolFalse ≠ vNameBoolTrue := VName.mkStr2_ne_of_snd_ne (by decide)
  have hneFR : vNameBoolFalse ≠ vNameBool.mkRec := VName.mkStr2_ne_of_snd_ne (by decide)
  have hneTR : vNameBoolTrue ≠ vNameBool.mkRec := VName.mkStr2_ne_of_snd_ne (by decide)
  have hag : ∀ c us, (env.constants c).isNone = false → M' c us = M c us := fun c us hc => by
    have h1 : c ≠ vNameBool := fun h => by rw [h, hfB] at hc; cases hc
    have h2 : c ≠ vNameBoolFalse := fun h => by rw [h, hfF] at hc; cases hc
    have h3 : c ≠ vNameBoolTrue := fun h => by rw [h, hfT] at hc; cases hc
    have h4 : c ≠ vNameBool.mkRec := fun h => by rw [h, hfR] at hc; cases hc
    simp [M', h1, h2, h3, h4]
  have hMB : ∀ us, M' vNameBool us = tyB := fun _ => by simp [M']
  have hMF : ∀ us, M' vNameBoolFalse us = bF := fun _ => by simp [M', hneBF.symm]
  have hMT : ∀ us, M' vNameBoolTrue us = bT := fun _ => by simp [M', hneBT.symm, hneFT.symm]
  have hMR : ∀ us, M' vNameBool.mkRec us = recVal (us.getD 0 0) := fun _ => by
    simp [M', hneBR.symm, hneFR.symm, hneTR.symm]
  have hRecTyMem : ∀ (u : Nat) (hu : InBound u),
      H.mem (recVal u)
        (effCar H (dPi H (dPi H tyB (fun _ => dU H u hu)) fun mot =>
          dPi H (dApp H mot bF) fun _ =>
            dPi H (dApp H mot bT) fun _ =>
              dPi H tyB fun x => dApp H mot x)) := fun u hu => by
    dsimp only [recVal]; rw [dite_eq_left hu]
    refine dLam_mem_dPi H fun mot _ => dLam_mem_dPi H fun cf hcf =>
      dLam_mem_dPi H fun ct hct => dLam_mem_dPi H fun x hx => ?_
    rw [effCar_dType H hdtB] at hx
    rcases H.mem_insert.mp hx with rfl | hxT
    · rw [ite_eq_left rfl]; exact hcf
    · rw [H.mem_singleton.mp hxT, ite_eq_right hbFT.symm]; exact hct
  have hRecEqF : ∀ (u : Nat) (hu : InBound u) (mot cf ct : H.Val),
      H.mem mot (effCar H (dPi H tyB (fun _ => dU H u hu))) →
      H.mem cf (effCar H (dApp H mot bF)) → H.mem ct (effCar H (dApp H mot bT)) →
      dApp H (dApp H (dApp H (dApp H (recVal u) mot) cf) ct) bF = cf :=
      fun u hu mot cf ct hm hf hc => by
    dsimp only [recVal]; rw [dite_eq_left hu]
    rw [dApp_dLam H hm, dApp_dLam H hf, dApp_dLam H hc,
      dApp_dLam H (by rw [effCar_dType H hdtB]; exact H.mem_insert.mpr (Or.inl rfl)),
      ite_eq_left rfl]
  have hRecEqT : ∀ (u : Nat) (hu : InBound u) (mot cf ct : H.Val),
      H.mem mot (effCar H (dPi H tyB (fun _ => dU H u hu))) →
      H.mem cf (effCar H (dApp H mot bF)) → H.mem ct (effCar H (dApp H mot bT)) →
      dApp H (dApp H (dApp H (dApp H (recVal u) mot) cf) ct) bT = ct :=
      fun u hu mot cf ct hm hf hc => by
    dsimp only [recVal]; rw [dite_eq_left hu]
    rw [dApp_dLam H hm, dApp_dLam H hf, dApp_dLam H hc,
      dApp_dLam H (by
        rw [effCar_dType H hdtB]; exact H.mem_insert.mpr (Or.inr (H.mem_singleton.mpr rfl))),
      ite_eq_right hbFT.symm]
  refine ⟨M', ⟨fun c ci us hc hl hok => ?_, fun df us hd hl hok => ?_⟩, hag,
    hMB [], hMF [], hMT []⟩
  · rw [vBoolDecl_constants_eq] at hc
    by_cases hR : c = vNameBool.mkRec
    · subst hR; simp only [↓reduceIte, Option.some.injEq] at hc; subst hc
      have hu : InBound (us.getD 0 0) := by
        have hok' : (addInductBudget (InBound := InBound) bud vBoolDecl okInd).okConst
            vNameBool.mkRec us := hok
        simp only [addInductBudget, VInductDecl.indNames, vBoolDecl, List.map_cons, List.map_nil,
          List.flatMap_cons, List.flatMap_nil, List.append_nil, List.contains_eq_mem,
          List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq,
          hneBR.symm, hneFR.symm, hneTR.symm, or_self, ↓reduceIte, elimUnivOfRec] at hok'
        simpa [List.getD] using hok'.2
      rw [hMR]
      simpa only [boolRecTyV, dEval, VLevel.eval, dSort_pos H hu, hMB, hMF, hMT,
        List.map_nil, List.getD_cons_zero, List.getD_cons_succ] using
        hRecTyMem (us.getD 0 0) hu
    · simp only [hR, ↓reduceIte] at hc
      by_cases hT : c = vNameBoolTrue
      · subst hT; simp only [↓reduceIte, Option.some.injEq] at hc; subst hc
        rw [hMT]; simp only [dEval, hMB]; rw [effCar_dType H hdtB]
        exact H.mem_insert.mpr (Or.inr (H.mem_singleton.mpr rfl))
      · simp only [hT, ↓reduceIte] at hc
        by_cases hF : c = vNameBoolFalse
        · subst hF; simp only [↓reduceIte, Option.some.injEq] at hc; subst hc
          rw [hMF]; simp only [dEval, hMB]; rw [effCar_dType H hdtB]
          exact H.mem_insert.mpr (Or.inl rfl)
        · simp only [hF, ↓reduceIte] at hc
          by_cases hB : c = vNameBool
          · subst hB; simp only [↓reduceIte, Option.some.injEq] at hc; subst hc
            rw [hMB, dEval_sort_pos H M' _ [] (.succ .zero) H.inBound_one]
            dsimp only [VLevel.eval]; rw [effCar_dU H 1 H.inBound_one]
            change H.mem tyB (H.sep _ (H.U 1 (Nat.le_refl 1) H.inBound_one))
            exact H.mem_sep.mpr ⟨htyB_U1, hdtB,
              (fun h => Bool.noConfusion ((dIsProp_dType H false 0 _ _).mp h)),
              (by rw [dCar_dType]; exact hcarB_U1)⟩
          · simp only [hB, ↓reduceIte] at hc
            have hok0 : bud.okConst c us := by
              simpa [addInductBudget, VInductDecl.indNames, vBoolDecl, hB, hF, hT, hR] using hok
            rw [hag c us (by simp [hc]), dEval_hasConst_false H (huses.1 c ci hc) hag]
            exact hM.consts_ok c ci us hc hl hok0
  · rcases hd with hdOld | hmem
    · rw [addInduct_prefix_defeqs] at hdOld
      have hnotIota : df ∉ vBoolDecl.iotaDefEqs := fun hm => by
        rw [vBoolDecl_iotaDefEqs_eq] at hm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        have hu := (huses.2 df hdOld).1
        rcases hm with rfl | rfl <;>
          simp [boolIotaFalseDf, boolIotaTrueDf, VExpr.hasConst, hfB, hfF, hfT, hfR] at hu
      have hKNone : vBoolDecl.kDefEq? = none := rfl
      have hEtaNone : vBoolDecl.structEtaDefEq? = none := by
        simp [VInductDecl.structEtaDefEq?, vBoolDecl]
      have hProjNil : vBoolDecl.projRedDefEqs = [] := rfl
      have hUnitNone : vBoolDecl.unitEqDefEq? = none := rfl
      have hok0 : bud.okDefEq df us := by
        simpa [addInductBudget, hKNone, hEtaNone, hProjNil, hUnitNone, hnotIota] using hok
      have hu := huses.2 df hdOld
      dsimp only; rw [dEval_hasConst_false H hu.1 hag, dEval_hasConst_false H hu.2.1 hag,
        dEval_hasConst_false H hu.2.2 hag]
      exact hM.defeqs_ok df us hdOld hl hok0
    · rw [vBoolDecl_allDefEqs_eq] at hmem
      have hmemI : df ∈ vBoolDecl.iotaDefEqs := by rw [vBoolDecl_iotaDefEqs_eq]; exact hmem
      have hu : InBound (us.getD 0 0) := by
        have hok' : (addInductBudget (InBound := InBound) bud vBoolDecl okInd).okDefEq df us := hok
        dsimp only [addInductBudget] at hok'
        rw [ite_eq_left (Or.inl hmemI)] at hok'
        simpa [elimUnivOfRec, vBoolDecl, List.getD] using hok'.2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl
      · dsimp only [boolIotaFalseDf]
        have hEq :
            dLam H (dPi H tyB fun _ => dU H (us.getD 0 0) hu) (fun mot =>
              dLam H (dApp H mot bF) fun cf =>
                dLam H (dApp H mot bT) fun ct =>
                  dApp H (dApp H (dApp H (dApp H (recVal (us.getD 0 0)) mot) cf) ct) bF) =
            dLam H (dPi H tyB fun _ => dU H (us.getD 0 0) hu) (fun mot =>
              dLam H (dApp H mot bF) fun cf => dLam H (dApp H mot bT) fun _ => cf) :=
          dLam_congr H fun mot hm => dLam_congr H fun cf hf => dLam_congr H fun ct hc =>
            hRecEqF (us.getD 0 0) hu mot cf ct hm hf hc
        have hMem : H.mem
            (dLam H (dPi H tyB fun _ => dU H (us.getD 0 0) hu) fun mot =>
              dLam H (dApp H mot bF) fun cf => dLam H (dApp H mot bT) fun _ => cf)
            (effCar H (dPi H (dPi H tyB fun _ => dU H (us.getD 0 0) hu) fun mot =>
              dPi H (dApp H mot bF) fun _ => dPi H (dApp H mot bT) fun _ => dApp H mot bF)) :=
          dLam_mem_dPi H fun _ _ => dLam_mem_dPi H fun _ hf => dLam_mem_dPi H fun _ _ => hf
        simpa only [dEval, VLevel.eval, dSort_pos H hu, hMB, hMF, hMT, hMR, List.map_cons,
          List.map_nil, List.getD_cons_zero, List.getD_cons_succ] using ⟨hEq, hEq.symm ▸ hMem⟩
      · dsimp only [boolIotaTrueDf]
        have hEq :
            dLam H (dPi H tyB fun _ => dU H (us.getD 0 0) hu) (fun mot =>
              dLam H (dApp H mot bF) fun cf =>
                dLam H (dApp H mot bT) fun ct =>
                  dApp H (dApp H (dApp H (dApp H (recVal (us.getD 0 0)) mot) cf) ct) bT) =
            dLam H (dPi H tyB fun _ => dU H (us.getD 0 0) hu) (fun mot =>
              dLam H (dApp H mot bF) fun _ => dLam H (dApp H mot bT) fun ct => ct) :=
          dLam_congr H fun mot hm => dLam_congr H fun cf hf => dLam_congr H fun ct hc =>
            hRecEqT (us.getD 0 0) hu mot cf ct hm hf hc
        have hMem : H.mem
            (dLam H (dPi H tyB fun _ => dU H (us.getD 0 0) hu) fun mot =>
              dLam H (dApp H mot bF) fun _ => dLam H (dApp H mot bT) fun ct => ct)
            (effCar H (dPi H (dPi H tyB fun _ => dU H (us.getD 0 0) hu) fun mot =>
              dPi H (dApp H mot bF) fun _ => dPi H (dApp H mot bT) fun _ => dApp H mot bT)) :=
          dLam_mem_dPi H fun _ _ => dLam_mem_dPi H fun _ _ => dLam_mem_dPi H fun _ hc => hc
        simpa only [dEval, VLevel.eval, dSort_pos H hu, hMB, hMF, hMT, hMR, List.map_cons,
          List.map_nil, List.getD_cons_zero, List.getD_cons_succ] using ⟨hEq, hEq.symm ▸ hMem⟩

private noncomputable def dNatRecStep (cz cs : H.Val) : Nat → H.Val
  | 0 => cz
  | k + 1 => dApp H (dApp H cs (H.pair (H.natVal k) H.empty)) (dNatRecStep cz cs k)

private def natSuccMinorTyV : VExpr :=
  .forallE (.const vNameNat [])
    (.forallE (.app (.bvar 2) (.bvar 0))
      (.app (.bvar 3) (.app (.const vNameNatSucc []) (.bvar 1))))

private def natRecTyV : VExpr :=
  .forallE (.forallE (.const vNameNat []) (.sort (.param 0)))
    (.forallE (.app (.bvar 0) (.const vNameNatZero []))
      (.forallE natSuccMinorTyV
        (.forallE (.const vNameNat []) (.app (.bvar 3) (.bvar 0)))))

private def natIotaZeroDf : VDefEq :=
  ⟨1,
    .lam (.forallE (.const vNameNat []) (.sort (.param 0)))
      (.lam (.app (.bvar 0) (.const vNameNatZero []))
        (.lam natSuccMinorTyV
          (.app (.app (.app (.app (.const vNameNat.mkRec [.param 0]) (.bvar 2)) (.bvar 1))
            (.bvar 0)) (.const vNameNatZero [])))),
    .lam (.forallE (.const vNameNat []) (.sort (.param 0)))
      (.lam (.app (.bvar 0) (.const vNameNatZero []))
        (.lam natSuccMinorTyV (.bvar 1))),
    .forallE (.forallE (.const vNameNat []) (.sort (.param 0)))
      (.forallE (.app (.bvar 0) (.const vNameNatZero []))
        (.forallE natSuccMinorTyV (.app (.bvar 2) (.const vNameNatZero []))))⟩

private def natIotaSuccDf : VDefEq :=
  ⟨1,
    .lam (.forallE (.const vNameNat []) (.sort (.param 0)))
      (.lam (.app (.bvar 0) (.const vNameNatZero []))
        (.lam natSuccMinorTyV
          (.lam (.const vNameNat [])
            (.app (.app (.app (.app (.const vNameNat.mkRec [.param 0]) (.bvar 3)) (.bvar 2))
              (.bvar 1)) (.app (.const vNameNatSucc []) (.bvar 0)))))),
    .lam (.forallE (.const vNameNat []) (.sort (.param 0)))
      (.lam (.app (.bvar 0) (.const vNameNatZero []))
        (.lam natSuccMinorTyV
          (.lam (.const vNameNat [])
            (.app (.app (.bvar 1) (.bvar 0))
              (.app (.app (.app (.app (.const vNameNat.mkRec [.param 0]) (.bvar 3)) (.bvar 2))
                (.bvar 1)) (.bvar 0)))))),
    .forallE (.forallE (.const vNameNat []) (.sort (.param 0)))
      (.forallE (.app (.bvar 0) (.const vNameNatZero []))
        (.forallE natSuccMinorTyV
          (.forallE (.const vNameNat [])
            (.app (.bvar 3) (.app (.const vNameNatSucc []) (.bvar 0))))))⟩

private def natZeroCtorV : VInductCtor :=
  { name := vNameNatZero, fields := [], fieldSorts := [], indices := [] }

private def natSuccCtorV : VInductCtor :=
  { name := vNameNatSucc, fields := [.const vNameNat []],
    fieldSorts := [.succ .zero], indices := [] }

private def natItV : VInductType :=
  { name := vNameNat, indices := [], ctors := [natZeroCtorV, natSuccCtorV] }

private theorem vNatDecl_recFields_succ :
    vNatDecl.recFieldsOf natSuccCtorV = [(0, [], 0, [])] := by
  simp [VInductDecl.recFieldsOf, VInductDecl.recFieldsOf.go, VInductDecl.hasIndOcc,
    VInductDecl.indNames, VInductDecl.parseRecField, VInductDecl.parseRecFieldAux,
    VInductDecl.parseValidIndApp, VInductDecl.findIndIdx, VInductDecl.findIndIdx.go,
    VInductDecl.indLvls, VInductDecl.numParams, VLevel.params, VExpr.hasConst,
    VExpr.getAppFn, VExpr.getAppArgs, VExpr.getAppArgsAcc, VExpr.bvars, vNatDecl, natSuccCtorV]

private theorem vNatDecl_isRec : vNatDecl.isRec = true := by
  simp [VInductDecl.isRec, VInductDecl.hasIndOcc, VInductDecl.indNames, VExpr.hasConst, vNatDecl]

private theorem vNatDecl_minorBase_succ :
    vNatDecl.minorBase 0 natSuccCtorV =
      .forallE (.const vNameNat [])
        (.forallE (.app (.bvar 1) (.bvar 0))
          (.app (.bvar 2) (.app (.const vNameNatSucc []) (.bvar 1)))) := by
  unfold VInductDecl.minorBase; rw [vNatDecl_recFields_succ]; rfl

private theorem vNatDecl_minorTele_eq :
    vNatDecl.minorTele =
      [vNatDecl.minorBase 0 natZeroCtorV, (vNatDecl.minorBase 0 natSuccCtorV).liftN 1 0] := rfl

private theorem vNatDecl_recTypeExpr_eq : vNatDecl.recTypeExpr 0 natItV = natRecTyV := by
  unfold VInductDecl.recTypeExpr
  rw [vNatDecl_minorTele_eq, vNatDecl_minorBase_succ]; rfl

private theorem vNatDecl_constants_eq (env : Spec.VEnv) (c : VName) :
    (vNatDecl.addInduct env).constants c =
      if c = vNameNat.mkRec then some ⟨1, natRecTyV⟩
      else if c = vNameNatSucc then some ⟨0, .forallE (.const vNameNat []) (.const vNameNat [])⟩
      else if c = vNameNatZero then some ⟨0, .const vNameNat []⟩
      else if c = vNameNat then some ⟨0, .sort (.succ .zero)⟩
      else env.constants c := by
  change (if c = vNameNat.mkRec then some ⟨1, vNatDecl.recTypeExpr 0 natItV⟩
      else if c = vNameNatSucc then some ⟨0, .forallE (.const vNameNat []) (.const vNameNat [])⟩
      else if c = vNameNatZero then some ⟨0, .const vNameNat []⟩
      else if c = vNameNat then some ⟨0, .sort (.succ .zero)⟩
      else env.constants c) = _
  rw [vNatDecl_recTypeExpr_eq]

private theorem vNatDecl_iotaDefEqs_eq :
    vNatDecl.iotaDefEqs = [natIotaZeroDf, natIotaSuccDf] := by
  have hIota : vNatDecl.iotaDefEqs =
      [vNatDecl.mkIotaDefEq 0 0 natItV natZeroCtorV,
       vNatDecl.mkIotaDefEq 0 1 natItV natSuccCtorV] := rfl
  rw [hIota]
  unfold VInductDecl.mkIotaDefEq
  rw [vNatDecl_minorTele_eq, vNatDecl_minorBase_succ, vNatDecl_recFields_succ]
  rfl

private theorem vNatDecl_allDefEqs_eq :
    vNatDecl.allDefEqs = [natIotaZeroDf, natIotaSuccDf] := by
  have hNonRec : vNatDecl.isNonRecStruct = false := by
    simp [VInductDecl.isNonRecStruct, vNatDecl_isRec]
  have hUnit : vNatDecl.isUnitStruct = false := by
    simp [VInductDecl.isUnitStruct, vNatDecl_isRec]
  have hK : vNatDecl.kDefEq? = none := rfl
  rw [VInductDecl.allDefEqs, vNatDecl_iotaDefEqs_eq, hK]
  simp [VInductDecl.structEtaDefEq?, VInductDecl.projRedDefEqs,
    VInductDecl.unitEqDefEq?, hNonRec, hUnit]

/-- Add canonical `vNatDecl` (`Nat`, `Nat.zero`, `Nat.succ`, `Nat.rec` + both iota rules!)
to ANY `DEnvModel`! -/
theorem dEnvModel_addNat {bud : VBudget} {env : Spec.VEnv} {M : VName → List Nat → H.Val}
    (huses : EnvUsesOnlyDeclared env) (hM : DEnvModel H bud env M)
    (hfN : env.constants vNameNat = none) (hfZ : env.constants vNameNatZero = none)
    (hfS : env.constants vNameNatSucc = none) (hfR : env.constants vNameNat.mkRec = none)
    {okInd : List Nat → Prop} :
    ∃ M', DEnvModel H (addInductBudget (InBound := InBound) bud vNatDecl okInd)
      (vNatDecl.addInduct env) M' ∧
      (∀ c us, (env.constants c).isNone = false → M' c us = M c us) := by
  have hG1 := H.groth_U 1 (Nat.le_refl 1) H.inBound_one
  let nVal (n : Nat) : H.Val := H.pair (H.natVal n) H.empty
  have hnVal_ne : ∀ n, nVal n ≠ H.empty := fun _ => H.pair_ne_empty _ _
  have hnVal_inj : ∀ {m n}, nVal m = nVal n → m = n := fun h =>
    H.natVal_inj (by have := congrArg H.fst h; simpa [nVal, H.fst_pair] using this)
  let carN : H.Val := H.image (fun w => nVal (dWNatOf H w)) (Classical.choose (dW_exists H))
  have hcarN_U1 : H.mem carN (H.U 1 (Nat.le_refl 1) H.inBound_one) :=
    hG1.2.2.2.2.2.2 _ _ (Classical.choose_spec (dW_exists H)).1 fun w _ =>
      hG1.pair_mem (hG1.natVal_mem _) hG1.2.1
  have hmem_carN : ∀ x, H.mem x carN ↔ ∃ n : Nat, x = nVal n := fun x => by
    unfold carN; rw [H.mem_image]
    constructor
    · rintro ⟨w, _, rfl⟩; exact ⟨dWNatOf H w, rfl⟩
    · rintro ⟨n, rfl⟩
      obtain ⟨w, hwW, hweq⟩ := (Classical.choose_spec (dW_exists H)).2 n
      have hwd : w = dWOfNat H n := by
        have : ∀ k, (Nat.rec (H.pair (H.natVal 0) H.empty)
            (fun _ prev => H.pair (H.natVal 1)
              (H.rawLam (H.singleton (H.natVal 0)) (fun _ => prev))) k) =
            dWOfNat H k := fun k => by
          induction k with | zero => rfl | succ _ ih => simp [dWOfNat, ih]
        rwa [this] at hweq
      exact ⟨w, hwW, by rw [hwd, dWNatOf_dWOfNat]⟩
  let tyN : H.Val := dType H false 0 carN (nVal 0)
  have hdtN : IsDType H tyN :=
    ⟨false, 0, carN, nVal 0, rfl, (hmem_carN _).mpr ⟨0, rfl⟩, fun h => Bool.noConfusion h,
     fun _ hm => let ⟨n, hn⟩ := (hmem_carN _).mp hm; hnVal_ne n hn.symm⟩
  have htyN_U1 : H.mem tyN (H.U 1 (Nat.le_refl 1) H.inBound_one) :=
    hG1.pair_mem (hG1.pair_mem (hG1.natVal_mem 0) (hG1.natVal_mem 0))
      (hG1.pair_mem hcarN_U1 (hG1.pair_mem (hG1.natVal_mem 0) hG1.2.1))
  let dNatOf (x : H.Val) : Nat :=
    @dite _ (∃ n : Nat, x = nVal n) (Classical.propDecidable _)
      (fun h => Classical.choose h) (fun _ => 0)
  have hdNatOf : ∀ n, dNatOf (nVal n) = n := fun n => by
    dsimp only [dNatOf]; have hex : ∃ m, nVal n = nVal m := ⟨n, rfl⟩
    rw [dite_eq_left hex]; exact (hnVal_inj (Classical.choose_spec hex)).symm
  let succVal : H.Val := dLam H tyN fun x => nVal (dNatOf x + 1)
  have hSuccApp : ∀ n, dApp H succVal (nVal n) = nVal (n + 1) := fun n => by
    dsimp only [succVal]
    rw [dApp_dLam H (by rw [effCar_dType H hdtN]; exact (hmem_carN _).mpr ⟨n, rfl⟩), hdNatOf]
  let recVal (u : Nat) : H.Val :=
    @dite _ (InBound u) (Classical.propDecidable _)
      (fun hu =>
        dLam H (dPi H tyN fun _ => dU H u hu) fun mot =>
          dLam H (dApp H mot (nVal 0)) fun cz =>
            dLam H (dPi H tyN fun n => dPi H (dApp H mot n) fun _ =>
                dApp H mot (dApp H succVal n)) fun cs =>
              dLam H tyN fun x => dNatRecStep H cz cs (dNatOf x))
      (fun _ => dDefault H)
  let M' : VName → List Nat → H.Val := fun c us =>
    if c = vNameNat then tyN
    else if c = vNameNatZero then nVal 0
    else if c = vNameNatSucc then succVal
    else if c = vNameNat.mkRec then recVal (us.getD 0 0)
    else M c us
  have hneNZ : vNameNat ≠ vNameNatZero := VName.mkStr1_ne_mkStr2 "Nat" "Nat" "zero"
  have hneNS : vNameNat ≠ vNameNatSucc := VName.mkStr1_ne_mkStr2 "Nat" "Nat" "succ"
  have hneNR : vNameNat ≠ vNameNat.mkRec := VName.mkStr1_ne_mkStr2 "Nat" "Nat" "rec"
  have hneZS : vNameNatZero ≠ vNameNatSucc := VName.mkStr2_ne_of_snd_ne (by decide)
  have hneZR : vNameNatZero ≠ vNameNat.mkRec := VName.mkStr2_ne_of_snd_ne (by decide)
  have hneSR : vNameNatSucc ≠ vNameNat.mkRec := VName.mkStr2_ne_of_snd_ne (by decide)
  have hag : ∀ c us, (env.constants c).isNone = false → M' c us = M c us := fun c us hc => by
    have h1 : c ≠ vNameNat := fun h => by rw [h, hfN] at hc; cases hc
    have h2 : c ≠ vNameNatZero := fun h => by rw [h, hfZ] at hc; cases hc
    have h3 : c ≠ vNameNatSucc := fun h => by rw [h, hfS] at hc; cases hc
    have h4 : c ≠ vNameNat.mkRec := fun h => by rw [h, hfR] at hc; cases hc
    simp [M', h1, h2, h3, h4]
  have hMN : ∀ us, M' vNameNat us = tyN := fun _ => by simp [M']
  have hMZ : ∀ us, M' vNameNatZero us = nVal 0 := fun _ => by simp [M', hneNZ.symm]
  have hMS : ∀ us, M' vNameNatSucc us = succVal := fun _ => by simp [M', hneNS.symm, hneZS.symm]
  have hMR : ∀ us, M' vNameNat.mkRec us = recVal (us.getD 0 0) := fun _ => by
    simp [M', hneNR.symm, hneZR.symm, hneSR.symm]
  have hRecStepMem : ∀ (mot cz cs : H.Val),
      H.mem cz (effCar H (dApp H mot (nVal 0))) →
      H.mem cs (effCar H (dPi H tyN fun n => dPi H (dApp H mot n) fun _ =>
        dApp H mot (dApp H succVal n))) →
      ∀ k : Nat, H.mem (dNatRecStep H cz cs k) (effCar H (dApp H mot (nVal k))) :=
      fun mot cz cs hz hs => by
    intro k; induction k with
    | zero => exact hz
    | succ m ih =>
      have hmN : H.mem (nVal m) (effCar H tyN) := by
        rw [effCar_dType H hdtN]; exact (hmem_carN _).mpr ⟨m, rfl⟩
      have h1 := dApp_mem_dPi H hs hmN
      have h2 := dApp_mem_dPi H h1 ih
      rwa [hSuccApp m] at h2
  have hRecTyMem : ∀ (u : Nat) (hu : InBound u),
      H.mem (recVal u)
        (effCar H (dPi H (dPi H tyN fun _ => dU H u hu) fun mot =>
          dPi H (dApp H mot (nVal 0)) fun _ =>
            dPi H (dPi H tyN fun n => dPi H (dApp H mot n) fun _ =>
              dApp H mot (dApp H succVal n)) fun _ =>
              dPi H tyN fun x => dApp H mot x)) := fun u hu => by
    dsimp only [recVal]; rw [dite_eq_left hu]
    refine dLam_mem_dPi H fun mot _ => dLam_mem_dPi H fun cz hz =>
      dLam_mem_dPi H fun cs hs => dLam_mem_dPi H fun x hx => ?_
    rw [effCar_dType H hdtN] at hx
    obtain ⟨k, rfl⟩ := (hmem_carN _).mp hx
    rw [hdNatOf k]; exact hRecStepMem mot cz cs hz hs k
  have hRecEqZ : ∀ (u : Nat) (hu : InBound u) (mot cz cs : H.Val),
      H.mem mot (effCar H (dPi H tyN fun _ => dU H u hu)) →
      H.mem cz (effCar H (dApp H mot (nVal 0))) →
      H.mem cs (effCar H (dPi H tyN fun n => dPi H (dApp H mot n) fun _ =>
        dApp H mot (dApp H succVal n))) →
      dApp H (dApp H (dApp H (dApp H (recVal u) mot) cz) cs) (nVal 0) = cz :=
      fun u hu mot cz cs hm hz hs => by
    dsimp only [recVal]; rw [dite_eq_left hu]
    rw [dApp_dLam H hm, dApp_dLam H hz, dApp_dLam H hs,
      dApp_dLam H (by rw [effCar_dType H hdtN]; exact (hmem_carN _).mpr ⟨0, rfl⟩), hdNatOf 0]
    rfl
  have hRecEqS : ∀ (u : Nat) (hu : InBound u) (mot cz cs x : H.Val),
      H.mem mot (effCar H (dPi H tyN fun _ => dU H u hu)) →
      H.mem cz (effCar H (dApp H mot (nVal 0))) →
      H.mem cs (effCar H (dPi H tyN fun n => dPi H (dApp H mot n) fun _ =>
        dApp H mot (dApp H succVal n))) →
      H.mem x (effCar H tyN) →
      dApp H (dApp H (dApp H (dApp H (recVal u) mot) cz) cs) (dApp H succVal x) =
        dApp H (dApp H cs x) (dApp H (dApp H (dApp H (dApp H (recVal u) mot) cz) cs) x) :=
      fun u hu mot cz cs x hm hz hs hx => by
    have hx' := hx; rw [effCar_dType H hdtN] at hx'
    obtain ⟨k, rfl⟩ := (hmem_carN _).mp hx'
    dsimp only [recVal]; rw [dite_eq_left hu]
    rw [hSuccApp k, dApp_dLam H hm, dApp_dLam H hz, dApp_dLam H hs,
      dApp_dLam H (by rw [effCar_dType H hdtN]; exact (hmem_carN _).mpr ⟨k + 1, rfl⟩),
      dApp_dLam H hx, hdNatOf (k + 1), hdNatOf k]
    rfl
  refine ⟨M', ⟨fun c ci us hc hl hok => ?_, fun df us hd hl hok => ?_⟩, hag⟩
  · rw [vNatDecl_constants_eq] at hc
    by_cases hR : c = vNameNat.mkRec
    · subst hR; simp only [↓reduceIte, Option.some.injEq] at hc; subst hc
      have hu : InBound (us.getD 0 0) := by
        have hok' : (addInductBudget (InBound := InBound) bud vNatDecl okInd).okConst
            vNameNat.mkRec us := hok
        simp only [addInductBudget, VInductDecl.indNames, vNatDecl, List.map_cons, List.map_nil,
          List.flatMap_cons, List.flatMap_nil, List.append_nil, List.contains_eq_mem,
          List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq,
          hneNR.symm, hneZR.symm, hneSR.symm, or_self, ↓reduceIte, elimUnivOfRec] at hok'
        simpa [List.getD] using hok'.2
      rw [hMR]
      simpa only [natRecTyV, natSuccMinorTyV, dEval, VLevel.eval, dSort_pos H hu, hMN, hMZ, hMS,
        List.map_nil, List.getD_cons_zero, List.getD_cons_succ] using
        hRecTyMem (us.getD 0 0) hu
    · simp only [hR, ↓reduceIte] at hc
      by_cases hS : c = vNameNatSucc
      · subst hS; simp only [↓reduceIte, Option.some.injEq] at hc; subst hc
        rw [hMS]; simp only [dEval, hMN]
        exact dLam_mem_dPi H fun x _ => by
          rw [effCar_dType H hdtN]; exact (hmem_carN _).mpr ⟨_, rfl⟩
      · simp only [hS, ↓reduceIte] at hc
        by_cases hZ : c = vNameNatZero
        · subst hZ; simp only [↓reduceIte, Option.some.injEq] at hc; subst hc
          rw [hMZ]; simp only [dEval, hMN]; rw [effCar_dType H hdtN]
          exact (hmem_carN _).mpr ⟨0, rfl⟩
        · simp only [hZ, ↓reduceIte] at hc
          by_cases hN : c = vNameNat
          · subst hN; simp only [↓reduceIte, Option.some.injEq] at hc; subst hc
            rw [hMN, dEval_sort_pos H M' _ [] (.succ .zero) H.inBound_one]
            dsimp only [VLevel.eval]; rw [effCar_dU H 1 H.inBound_one]
            change H.mem tyN (H.sep _ (H.U 1 (Nat.le_refl 1) H.inBound_one))
            exact H.mem_sep.mpr ⟨htyN_U1, hdtN,
              (fun h => Bool.noConfusion ((dIsProp_dType H false 0 _ _).mp h)),
              (by rw [dCar_dType]; exact hcarN_U1)⟩
          · simp only [hN, ↓reduceIte] at hc
            have hok0 : bud.okConst c us := by
              simpa [addInductBudget, VInductDecl.indNames, vNatDecl, hN, hZ, hS, hR] using hok
            rw [hag c us (by simp [hc]), dEval_hasConst_false H (huses.1 c ci hc) hag]
            exact hM.consts_ok c ci us hc hl hok0
  · rcases hd with hdOld | hmem
    · rw [addInduct_prefix_defeqs] at hdOld
      have hnotIota : df ∉ vNatDecl.iotaDefEqs := fun hm => by
        rw [vNatDecl_iotaDefEqs_eq] at hm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        have hu := (huses.2 df hdOld).1
        rcases hm with rfl | rfl <;>
          simp [natIotaZeroDf, natIotaSuccDf, natSuccMinorTyV, VExpr.hasConst, hfN, hfZ, hfS,
            hfR] at hu
      have hNonRec : vNatDecl.isNonRecStruct = false := by
        simp [VInductDecl.isNonRecStruct, vNatDecl_isRec]
      have hUnit : vNatDecl.isUnitStruct = false := by
        simp [VInductDecl.isUnitStruct, vNatDecl_isRec]
      have hKNone : vNatDecl.kDefEq? = none := rfl
      have hEtaNone : vNatDecl.structEtaDefEq? = none := by
        simp [VInductDecl.structEtaDefEq?, hNonRec]
      have hProjNil : vNatDecl.projRedDefEqs = [] := by
        simp [VInductDecl.projRedDefEqs, hNonRec]
      have hUnitNone : vNatDecl.unitEqDefEq? = none := by
        simp [VInductDecl.unitEqDefEq?, hUnit]
      have hok0 : bud.okDefEq df us := by
        simpa [addInductBudget, hKNone, hEtaNone, hProjNil, hUnitNone, hnotIota] using hok
      have hu := huses.2 df hdOld
      dsimp only; rw [dEval_hasConst_false H hu.1 hag, dEval_hasConst_false H hu.2.1 hag,
        dEval_hasConst_false H hu.2.2 hag]
      exact hM.defeqs_ok df us hdOld hl hok0
    · rw [vNatDecl_allDefEqs_eq] at hmem
      have hmemI : df ∈ vNatDecl.iotaDefEqs := by rw [vNatDecl_iotaDefEqs_eq]; exact hmem
      have hu : InBound (us.getD 0 0) := by
        have hok' : (addInductBudget (InBound := InBound) bud vNatDecl okInd).okDefEq df us := hok
        dsimp only [addInductBudget] at hok'
        rw [ite_eq_left (Or.inl hmemI)] at hok'
        simpa [elimUnivOfRec, vNatDecl, List.getD] using hok'.2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl
      · dsimp only [natIotaZeroDf]
        have hEq :
            dLam H (dPi H tyN fun _ => dU H (us.getD 0 0) hu) (fun mot =>
              dLam H (dApp H mot (nVal 0)) fun cz =>
                dLam H (dPi H tyN fun n => dPi H (dApp H mot n) fun _ =>
                    dApp H mot (dApp H succVal n)) fun cs =>
                  dApp H (dApp H (dApp H (dApp H (recVal (us.getD 0 0)) mot) cz) cs) (nVal 0)) =
            dLam H (dPi H tyN fun _ => dU H (us.getD 0 0) hu) (fun mot =>
              dLam H (dApp H mot (nVal 0)) fun cz =>
                dLam H (dPi H tyN fun n => dPi H (dApp H mot n) fun _ =>
                    dApp H mot (dApp H succVal n)) fun _ => cz) :=
          dLam_congr H fun mot hm => dLam_congr H fun cz hz => dLam_congr H fun cs hs =>
            hRecEqZ (us.getD 0 0) hu mot cz cs hm hz hs
        have hMem : H.mem
            (dLam H (dPi H tyN fun _ => dU H (us.getD 0 0) hu) fun mot =>
              dLam H (dApp H mot (nVal 0)) fun cz =>
                dLam H (dPi H tyN fun n => dPi H (dApp H mot n) fun _ =>
                    dApp H mot (dApp H succVal n)) fun _ => cz)
            (effCar H (dPi H (dPi H tyN fun _ => dU H (us.getD 0 0) hu) fun mot =>
              dPi H (dApp H mot (nVal 0)) fun _ =>
                dPi H (dPi H tyN fun n => dPi H (dApp H mot n) fun _ =>
                    dApp H mot (dApp H succVal n)) fun _ => dApp H mot (nVal 0))) :=
          dLam_mem_dPi H fun _ _ => dLam_mem_dPi H fun _ hz => dLam_mem_dPi H fun _ _ => hz
        simpa only [natSuccMinorTyV, dEval, VLevel.eval, dSort_pos H hu, hMN, hMZ, hMS, hMR,
          List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ] using
          ⟨hEq, hEq.symm ▸ hMem⟩
      · dsimp only [natIotaSuccDf]
        have hEq :
            dLam H (dPi H tyN fun _ => dU H (us.getD 0 0) hu) (fun mot =>
              dLam H (dApp H mot (nVal 0)) fun cz =>
                dLam H (dPi H tyN fun n => dPi H (dApp H mot n) fun _ =>
                    dApp H mot (dApp H succVal n)) fun cs =>
                  dLam H tyN fun x =>
                    dApp H (dApp H (dApp H (dApp H (recVal (us.getD 0 0)) mot) cz) cs)
                      (dApp H succVal x)) =
            dLam H (dPi H tyN fun _ => dU H (us.getD 0 0) hu) (fun mot =>
              dLam H (dApp H mot (nVal 0)) fun cz =>
                dLam H (dPi H tyN fun n => dPi H (dApp H mot n) fun _ =>
                    dApp H mot (dApp H succVal n)) fun cs =>
                  dLam H tyN fun x =>
                    dApp H (dApp H cs x)
                      (dApp H (dApp H (dApp H (dApp H (recVal (us.getD 0 0)) mot) cz) cs) x)) :=
          dLam_congr H fun mot hm => dLam_congr H fun cz hz => dLam_congr H fun cs hs =>
            dLam_congr H fun x hx => hRecEqS (us.getD 0 0) hu mot cz cs x hm hz hs hx
        have hMem : H.mem
            (dLam H (dPi H tyN fun _ => dU H (us.getD 0 0) hu) fun mot =>
              dLam H (dApp H mot (nVal 0)) fun cz =>
                dLam H (dPi H tyN fun n => dPi H (dApp H mot n) fun _ =>
                    dApp H mot (dApp H succVal n)) fun cs =>
                  dLam H tyN fun x =>
                    dApp H (dApp H cs x)
                      (dApp H (dApp H (dApp H (dApp H (recVal (us.getD 0 0)) mot) cz) cs) x))
            (effCar H (dPi H (dPi H tyN fun _ => dU H (us.getD 0 0) hu) fun mot =>
              dPi H (dApp H mot (nVal 0)) fun _ =>
                dPi H (dPi H tyN fun n => dPi H (dApp H mot n) fun _ =>
                    dApp H mot (dApp H succVal n)) fun _ =>
                  dPi H tyN fun x => dApp H mot (dApp H succVal x))) :=
          dLam_mem_dPi H fun mot hm => dLam_mem_dPi H fun cz hz => dLam_mem_dPi H fun cs hs =>
            dLam_mem_dPi H fun x hx => by
              have h1 := dApp_mem_dPi H hs hx
              have hrM := hRecTyMem (us.getD 0 0) hu
              have hA1 := dApp_mem_dPi H hrM hm
              have hA2 := dApp_mem_dPi H hA1 hz
              have hA3 := dApp_mem_dPi H hA2 hs
              have hrecX := dApp_mem_dPi H hA3 hx
              exact dApp_mem_dPi H h1 hrecX
        simpa only [natSuccMinorTyV, dEval, VLevel.eval, dSort_pos H hu, hMN, hMZ, hMS, hMR,
          List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ] using
          ⟨hEq, hEq.symm ▸ hMem⟩

private def punitRecTyV : VExpr :=
  .forallE (.forallE (.const vNamePUnit [.param 1]) (.sort (.param 0)))
    (.forallE (.app (.bvar 0) (.const vNamePUnitUnit [.param 1]))
      (.forallE (.const vNamePUnit [.param 1]) (.app (.bvar 2) (.bvar 0))))

private def punitIotaDf : VDefEq :=
  ⟨2,
   .lam (.forallE (.const vNamePUnit [.param 1]) (.sort (.param 0)))
     (.lam (.app (.bvar 0) (.const vNamePUnitUnit [.param 1]))
       (.app (.app (.app (.const vNamePUnit.mkRec [.param 0, .param 1]) (.bvar 1)) (.bvar 0))
         (.const vNamePUnitUnit [.param 1]))),
   .lam (.forallE (.const vNamePUnit [.param 1]) (.sort (.param 0)))
     (.lam (.app (.bvar 0) (.const vNamePUnitUnit [.param 1])) (.bvar 0)),
   .forallE (.forallE (.const vNamePUnit [.param 1]) (.sort (.param 0)))
     (.forallE (.app (.bvar 0) (.const vNamePUnitUnit [.param 1]))
       (.app (.bvar 1) (.const vNamePUnitUnit [.param 1])))⟩

private def punitEtaDf : VDefEq :=
  ⟨1,
   .lam (.const vNamePUnit [.param 0]) (.bvar 0),
   .lam (.const vNamePUnit [.param 0]) (.const vNamePUnitUnit [.param 0]),
   .forallE (.const vNamePUnit [.param 0]) (.const vNamePUnit [.param 0])⟩

private def punitUnitDf : VDefEq :=
  ⟨1,
   .lam (.const vNamePUnit [.param 0]) (.lam (.const vNamePUnit [.param 0]) (.bvar 1)),
   .lam (.const vNamePUnit [.param 0]) (.lam (.const vNamePUnit [.param 0]) (.bvar 0)),
   .forallE (.const vNamePUnit [.param 0])
     (.forallE (.const vNamePUnit [.param 0]) (.const vNamePUnit [.param 0]))⟩

private theorem vPUnitDecl_allDefEqs_eq :
    vPUnitDecl.allDefEqs = [punitIotaDf, punitEtaDf, punitUnitDf] := rfl

private theorem vPUnitDecl_iotaDefEqs_eq :
    vPUnitDecl.iotaDefEqs = [punitIotaDf] := rfl

private theorem vPUnitDecl_structEtaDefEq_eq :
    vPUnitDecl.structEtaDefEq? = some punitEtaDf := by
  simp [VInductDecl.structEtaDefEq?, vPUnitDecl, VInductDecl.isNonRecStruct,
    VInductDecl.isRec, VInductDecl.indLvls, VLevel.params, VInductDecl.numParams,
    VExpr.apps, VExpr.bvars, VExpr.lams, VExpr.foralls, mkStructProjs, punitEtaDf]

private theorem vPUnitDecl_unitEqDefEq_eq :
    vPUnitDecl.unitEqDefEq? = some punitUnitDf := rfl

/-- Add universe-polymorphic `vPUnitDecl` (`PUnit.{u}`, `PUnit.unit.{u}`, `PUnit.rec.{v, u}` +
iota, struct-η, and unit-like equality rules!) to ANY `DEnvModel`! -/
theorem dEnvModel_addPUnit {bud : VBudget} {env : Spec.VEnv} {M : VName → List Nat → H.Val}
    (huses : EnvUsesOnlyDeclared env) (hM : DEnvModel H bud env M)
    (hfP : env.constants vNamePUnit = none) (hfU : env.constants vNamePUnitUnit = none)
    (hfR : env.constants vNamePUnit.mkRec = none)
    {okInd : List Nat → Prop}
    (hokIB : ∀ us, okInd us → InBound (us.getD 0 0 + 1)) :
    ∃ M', DEnvModel H (addInductBudget (InBound := InBound) bud vPUnitDecl okInd)
      (vPUnitDecl.addInduct env) M' ∧
      (∀ c us, (env.constants c).isNone = false → M' c us = M c us) := by
  let tyP : H.Val := dUnit H
  let ptP : H.Val := dDefault H
  have hcarP : effCar H tyP = H.singleton ptP := effCar_dType H (isDType_dUnit H)
  have hptMem : H.mem ptP (effCar H tyP) := hcarP ▸ H.mem_singleton.mpr rfl
  let recVal (u : Nat) : H.Val :=
    @dite _ (InBound u) (Classical.propDecidable _)
      (fun hu =>
        dLam H (dPi H tyP (fun _ => dU H u hu)) fun mot =>
          dLam H (dApp H mot ptP) fun cu =>
            dLam H tyP fun _ => cu)
      (fun _ => dDefault H)
  let M' : VName → List Nat → H.Val := fun c us =>
    if c = vNamePUnit then tyP
    else if c = vNamePUnitUnit then ptP
    else if c = vNamePUnit.mkRec then recVal (us.getD 0 0)
    else M c us
  have hnePU : vNamePUnit ≠ vNamePUnitUnit := VName.mkStr1_ne_mkStr2 "PUnit" "PUnit" "unit"
  have hnePR : vNamePUnit ≠ vNamePUnit.mkRec := VName.mkStr1_ne_mkStr2 "PUnit" "PUnit" "rec"
  have hneUR : vNamePUnitUnit ≠ vNamePUnit.mkRec := VName.mkStr2_ne_of_snd_ne (by decide)
  have hag : ∀ c us, (env.constants c).isNone = false → M' c us = M c us := fun c us hc => by
    have h1 : c ≠ vNamePUnit := fun h => by rw [h, hfP] at hc; cases hc
    have h2 : c ≠ vNamePUnitUnit := fun h => by rw [h, hfU] at hc; cases hc
    have h3 : c ≠ vNamePUnit.mkRec := fun h => by rw [h, hfR] at hc; cases hc
    simp [M', h1, h2, h3]
  have hMP : ∀ us, M' vNamePUnit us = tyP := fun _ => by simp [M']
  have hMU : ∀ us, M' vNamePUnitUnit us = ptP := fun _ => by simp [M', hnePU.symm]
  have hMR : ∀ us, M' vNamePUnit.mkRec us = recVal (us.getD 0 0) := fun _ => by
    simp [M', hnePR.symm, hneUR.symm]
  have hConsts : ∀ c, (vPUnitDecl.addInduct env).constants c =
      if c = vNamePUnit.mkRec then some ⟨2, punitRecTyV⟩
      else if c = vNamePUnitUnit then some ⟨1, .const vNamePUnit [.param 0]⟩
      else if c = vNamePUnit then some ⟨1, .sort (.succ (.param 0))⟩
      else env.constants c := fun _ => rfl
  have hRecTyMem : ∀ (u : Nat) (hu : InBound u),
      H.mem (recVal u)
        (effCar H (dPi H (dPi H tyP (fun _ => dU H u hu)) fun mot =>
          dPi H (dApp H mot ptP) fun _ =>
            dPi H tyP fun x => dApp H mot x)) := by
    intro u hu; simp only [recVal, dite_eq_left hu]
    refine dLam_mem_dPi H fun mot _ => dLam_mem_dPi H fun cu hcu => dLam_mem_dPi H fun x hx => ?_
    have hxeq : x = ptP := H.mem_singleton.mp (hcarP ▸ hx)
    simpa [hxeq] using hcu
  have hRecEq : ∀ (u : Nat) (hu : InBound u) (mot cu : H.Val),
      H.mem mot (effCar H (dPi H tyP (fun _ => dU H u hu))) →
      H.mem cu (effCar H (dApp H mot ptP)) →
      dApp H (dApp H (dApp H (recVal u) mot) cu) ptP = cu := by
    intro u hu mot cu hm hcu; simp only [recVal, dite_eq_left hu]
    rw [dApp_dLam H hm, dApp_dLam H hcu, dApp_dLam H hptMem]
  refine ⟨M', ⟨fun c ci us hc hl hok => ?_, fun df us hd hl hok => ?_⟩, hag⟩
  · rw [hConsts] at hc
    by_cases hR : c = vNamePUnit.mkRec
    · subst hR; simp only [↓reduceIte, Option.some.injEq] at hc; subst hc
      have hu : InBound (us.getD 0 0) := by
        have hok' : (addInductBudget (InBound := InBound) bud vPUnitDecl okInd).okConst
            vNamePUnit.mkRec us := hok
        simp only [addInductBudget, VInductDecl.indNames, vPUnitDecl, List.map_cons, List.map_nil,
          List.flatMap_cons, List.flatMap_nil, List.append_nil, List.contains_eq_mem,
          List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq,
          hnePR.symm, hneUR.symm, ↓reduceIte, elimUnivOfRec] at hok'
        simpa [List.getD] using hok'.2
      rw [hMR]
      simpa only [punitRecTyV, dEval, VLevel.eval, dSort_pos H hu, hMP, hMU,
        List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ] using
        hRecTyMem (us.getD 0 0) hu
    · simp only [hR, ↓reduceIte] at hc
      by_cases hU : c = vNamePUnitUnit
      · subst hU; simp only [↓reduceIte, Option.some.injEq] at hc; subst hc
        rw [hMU]; simpa only [dEval, hMP] using hptMem
      · simp only [hU, ↓reduceIte] at hc
        by_cases hP : c = vNamePUnit
        · subst hP; simp only [↓reduceIte, Option.some.injEq] at hc; subst hc
          have hokInd : okInd us := by
            have hok' : (addInductBudget (InBound := InBound) bud vPUnitDecl okInd).okConst
                vNamePUnit us := hok
            simpa [addInductBudget, VInductDecl.indNames, vPUnitDecl] using hok'
          have hu1 : InBound (us.getD 0 0 + 1) := hokIB us hokInd
          rw [hMP, dEval_sort_pos H M' _ [] (.succ (.param 0))
            (by simpa [VLevel.eval] using hu1)]
          dsimp only [VLevel.eval]; rw [effCar_dU H (us.getD 0 0 + 1) hu1]
          exact dUnit_mem_dUCar H (Nat.succ_le_succ (Nat.zero_le _)) hu1
        · simp only [hP, ↓reduceIte] at hc
          have hok0 : bud.okConst c us := by
            simpa [addInductBudget, VInductDecl.indNames, vPUnitDecl, hP, hU, hR] using hok
          rw [hag c us (by simp [hc]), dEval_hasConst_false H (huses.1 c ci hc) hag]
          exact hM.consts_ok c ci us hc hl hok0
  · rcases hd with hdOld | hmem
    · rw [addInduct_prefix_defeqs] at hdOld
      have hnotIota : df ∉ vPUnitDecl.iotaDefEqs := fun hm => by
        rw [vPUnitDecl_iotaDefEqs_eq] at hm
        simp only [List.mem_singleton] at hm; subst hm
        have hu := (huses.2 punitIotaDf hdOld).1
        simp [punitIotaDf, VExpr.hasConst, hfP, hfU, hfR] at hu
      have hnotEta : vPUnitDecl.structEtaDefEq? ≠ some df := fun hm => by
        rw [vPUnitDecl_structEtaDefEq_eq] at hm
        injection hm with heq; subst heq
        have hu := (huses.2 punitEtaDf hdOld).1
        simp [punitEtaDf, VExpr.hasConst, hfP] at hu
      have hnotUnit : vPUnitDecl.unitEqDefEq? ≠ some df := fun hm => by
        rw [vPUnitDecl_unitEqDefEq_eq] at hm
        injection hm with heq; subst heq
        have hu := (huses.2 punitUnitDf hdOld).1
        simp [punitUnitDf, VExpr.hasConst, hfP] at hu
      have hKNone : vPUnitDecl.kDefEq? = none := rfl
      have hProjNil : vPUnitDecl.projRedDefEqs = [] := rfl
      have hok0 : bud.okDefEq df us := by
        have hok' : (addInductBudget (InBound := InBound) bud vPUnitDecl okInd).okDefEq df us := hok
        simp only [addInductBudget, Option.mem_toList, hKNone, hProjNil, List.not_mem_nil,
          hnotIota, hnotEta, hnotUnit, or_self, ↓reduceIte] at hok'
        exact hok'
      have hu := huses.2 df hdOld
      dsimp only; rw [dEval_hasConst_false H hu.1 hag, dEval_hasConst_false H hu.2.1 hag,
        dEval_hasConst_false H hu.2.2 hag]
      exact hM.defeqs_ok df us hdOld hl hok0
    · rw [vPUnitDecl_allDefEqs_eq] at hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl
      · have hmemI : punitIotaDf ∈ vPUnitDecl.iotaDefEqs := by
          rw [vPUnitDecl_iotaDefEqs_eq]; exact List.mem_cons_self
        have hu : InBound (us.getD 0 0) := by
          have hok' : (addInductBudget (InBound := InBound) bud vPUnitDecl okInd).okDefEq
              punitIotaDf us := hok
          dsimp only [addInductBudget] at hok'
          rw [ite_eq_left (Or.inl hmemI)] at hok'
          simpa [elimUnivOfRec, vPUnitDecl, List.getD] using hok'.2
        dsimp only [punitIotaDf]
        have hEq :
            dLam H (dPi H tyP fun _ => dU H (us.getD 0 0) hu) (fun mot =>
              dLam H (dApp H mot ptP) fun cu =>
                dApp H (dApp H (dApp H (recVal (us.getD 0 0)) mot) cu) ptP) =
            dLam H (dPi H tyP fun _ => dU H (us.getD 0 0) hu) (fun mot =>
              dLam H (dApp H mot ptP) fun cu => cu) :=
          dLam_congr H fun mot hm =>
            dLam_congr H fun cu hcu => hRecEq (us.getD 0 0) hu mot cu hm hcu
        have hMem : H.mem
            (dLam H (dPi H tyP fun _ => dU H (us.getD 0 0) hu) fun mot =>
              dLam H (dApp H mot ptP) fun cu => cu)
            (effCar H (dPi H (dPi H tyP fun _ => dU H (us.getD 0 0) hu) fun mot =>
              dPi H (dApp H mot ptP) fun _ => dApp H mot ptP)) :=
          dLam_mem_dPi H fun _ _ => dLam_mem_dPi H fun _ hcu => hcu
        simpa only [dEval, VLevel.eval, dSort_pos H hu, hMP, hMU, hMR, List.map_cons,
          List.map_nil, List.getD_cons_zero, List.getD_cons_succ] using ⟨hEq, hEq.symm ▸ hMem⟩
      · dsimp only [punitEtaDf]
        have hEq : dLam H tyP (fun x => x) = dLam H tyP (fun _ => ptP) :=
          dLam_congr H fun x hx => H.mem_singleton.mp (hcarP ▸ hx)
        have hMem : H.mem (dLam H tyP fun x => x) (effCar H (dPi H tyP fun _ => tyP)) :=
          dLam_mem_dPi H fun _ hx => hx
        simpa only [dEval, VLevel.eval, hMP, hMU, List.map_cons, List.map_nil,
          List.getD_cons_zero] using ⟨hEq, hMem⟩
      · dsimp only [punitUnitDf]
        have hEq : dLam H tyP (fun x => dLam H tyP fun _ => x) =
            dLam H tyP (fun _ => dLam H tyP fun y => y) :=
          dLam_congr H fun x hx => dLam_congr H fun y hy =>
            (H.mem_singleton.mp (hcarP ▸ hx)).trans (H.mem_singleton.mp (hcarP ▸ hy)).symm
        have hMem : H.mem (dLam H tyP fun x => dLam H tyP fun _ => x)
            (effCar H (dPi H tyP fun _ => dPi H tyP fun _ => tyP)) :=
          dLam_mem_dPi H fun _ hx => dLam_mem_dPi H fun _ _ => hx
        simpa only [dEval, VLevel.eval, hMP, List.map_cons, List.map_nil,
          List.getD_cons_zero] using ⟨hEq, hMem⟩

/-- Concrete `Sort 0..8` `pi_spine_bound` specialization at `boundedHierarchy8` (`<= std3`,
`0` extra axioms, `0` Church-Rosser, `0` `CtxWF`!). -/
theorem pi_spine_bound_bounded8_of_dEnvModel {bud : VBudget} {env : Spec.VEnv}
    {M : VName → List Nat → boundedHierarchy8.Val} (hcl : env.Closed)
    (hM : DEnvModel boundedHierarchy8 bud env M) {U : Nat} {v : Nat → Nat}
    {Γ : List VExpr} {T : VExpr} :
    ∃ d : Nat, PiSpineBoundCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) U v d Γ T :=
  pi_spine_bound_of_dEnvModel boundedHierarchy8 hcl hM

end DepthModelSec

end

/-! ## Direct `#assert_std3` Axiom Hygiene Guards (100% Public Coverage) -/

#assert_std3 dDefault
#assert_std3 dDefault_ne_empty
#assert_std3 dType
#assert_std3 dType_ne_empty
#assert_std3 dIsProp
#assert_std3 dDepth
#assert_std3 dCar
#assert_std3 dPt
#assert_std3 dIsProp_dType
#assert_std3 dDepth_dType
#assert_std3 dCar_dType
#assert_std3 dPt_dType
#assert_std3 IsDType
#assert_std3 effCar
#assert_std3 effPt
#assert_std3 effIsProp
#assert_std3 effCar_dType
#assert_std3 effPt_dType
#assert_std3 effPt_mem
#assert_std3 effCar_of_effIsProp
#assert_std3 not_mem_empty_effCar
#assert_std3 dProp
#assert_std3 isDType_dProp
#assert_std3 effCar_dProp
#assert_std3 dUnit
#assert_std3 isDType_dUnit
#assert_std3 dW_exists
#assert_std3 dWOfNat
#assert_std3 dWOfNat_inj
#assert_std3 dWNatOf
#assert_std3 dWNatOf_dWOfNat
#assert_std3 dPropSet
#assert_std3 dPropSet_mem_U1
#assert_std3 mem_dPropSet_iff
#assert_std3 dUCar
#assert_std3 dU
#assert_std3 dUnit_mem_dUCar
#assert_std3 isDType_dU
#assert_std3 effCar_dU
#assert_std3 dUCar_of_pos
#assert_std3 dU_mem_succ
#assert_std3 dNatMinAux
#assert_std3 dNatMinAux_spec
#assert_std3 dMinDepth
#assert_std3 dMinDepth_spec_full
#assert_std3 dMinDepth_spec
#assert_std3 dMinDepth_congr
#assert_std3 dPi
#assert_std3 dPi_congr
#assert_std3 dDepth_dPi
#assert_std3 isDType_dPi
#assert_std3 effCar_dPi
#assert_std3 dLam
#assert_std3 dApp
#assert_std3 dLam_congr
#assert_std3 dApp_dLam
#assert_std3 dLam_mem_dPi
#assert_std3 dApp_mem_dPi
#assert_std3 dLam_dApp_eta
#assert_std3 dPi_mem_dU_imax
#assert_std3 dSort
#assert_std3 dSort_pos
#assert_std3 dEval
#assert_std3 dEval_sort_pos
#assert_std3 dEval_liftN
#assert_std3 dEval_inst
#assert_std3 dEval_closed0
#assert_std3 dEval_levelWF
#assert_std3 dEval_instL
#assert_std3 dEval_hasConst_false
#assert_std3 DCtxRel
#assert_std3 dCtxRel_exists
#assert_std3 dCtxRel_vLookup
#assert_std3 DEnvModel
#assert_std3 dEval_sound
#assert_std3 pi_spine_bound_of_dEnvModel
#assert_std3 dEnvModel_empty
#assert_std3 dEnvModel_mono_bud
#assert_std3 dEnvModel_addConst_fresh
#assert_std3 dEnvModel_addDefn
#assert_std3 dBoolFalseVal
#assert_std3 dBoolTrueVal
#assert_std3 dBoolVal
#assert_std3 dEnvModel_addBool
#assert_std3 dEnvModel_addNat
#assert_std3 dEnvModel_addPUnit
#assert_std3 pi_spine_bound_bounded8_of_dEnvModel

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicDepth
