/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaWhnfRecObs
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E3 Zero-Hypothesis `Sort 8` `Quot` Obstructions (`SingleFile/UnivMetaWhnfRecObsSort8`)

Architecture-free (`0` ISA imports, `0` `sorry`, `0` `axiom`, `0` `unsafe`, `0` `maxHeartbeats`,
`<= std3`, `#assert_std3` on 100% of public declarations) extensional pure-set (`ZFSet.{9}`)
countermodel on `Cert.envQuot` + `budQuot8Top` (`WFStd3CastB (fun k => k ≤ 8)`) proving **with `0`
hypotheses**:
1. `nv_quot8Top_wfStd3CastB`: `envQuot` with `budQuot8Top` (permitting `vQuotLiftDefEq` at `[8, 1]`)
   genuinely satisfies `WFStd3CastB (fun k => k ≤ 8)`.
2. `obstruct_betaOneSoundCastB_quot_sort8`: on `(budQuot8Top, envQuot)`, `BetaOneSoundCastB` is
   **FALSE** — proving `BetaOneSoundCastB` is genuinely unprovable at `Sort 8` without `+1` binder
   headroom on `vQuotLiftDefEq`.
3. `obstruct_quot_lift_red_sound_sort8`: on `(budQuot8Top, envQuot)` (even WITH
   `budQuot8Top.okDefEq vQuotLiftDefEq [8, 1] = True`), `Quot.lift.{8, 1} ... (Quot.mk.{8} ...) ≡
   f a` is **UNPROVABLE** — contrasting sharply with `quot_ind_red_sound_of_wf` (via `proofIrrel`),
   which holds even at `Sort 8`!
4. `obstruct_lamInv_natRec_sort8` & `obstruct_lamInv_eqRec_sort8`: purely syntactic **0-hyp**
   proofs showing that standard `addInductBudget (InBound := fun k => k ≤ 8)` budgets
   `elimUnivOfRec = 8` on `Nat.rec.{8}` and `Eq.rec.{8, 0}` (`budNat8`, `budEq8`, AND every
   super-budget `budC` from `wfStd3CastB_to_cum_sync`), so unrestricted `WhnfRecSpineMetaCastB`
   (and `DefEqsLamInvCastB` on `budNat8`) forces `9 ≤ 8 → False` — establishing why `Sort 0..8`
   callers must either use `TcLowerDeepBetaSafeInvH` (0 `BetaOneSoundCastB`), a headroom-guarded
   budget (`uElim ≤ 7`, `budNat7`), or unbounded `InBound := fun _ => True`!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaWhnfRecObsSort8

open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Cert
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.ModelCastBase
open LeanQbe.T.Examples.LeanKernel.Spec.ModelCast
open LeanQbe.T.Examples.LeanKernel.Spec.Consistency
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastInv
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaSound
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCastEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfCastBWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaWhnfRecBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaWhnfRecHelpers
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaWhnfRec
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaWhnfRecObs

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivMetaWhnfRecObsSort8 leaked arch imports: {arch.toList}"

private abbrev zPF : ZFSet.{9} := ZFSet.empty
private abbrev zPT : ZFSet.{9} := ZFSet.singleton ZFSet.empty
private abbrev zPS : ZFSet.{9} := ZFSet.insert zPF (ZFSet.singleton zPT)

private theorem pset_not_mem_self_s8.{u} : ∀ x : PSet.{u}, ¬ PSet.Mem x x
  | .mk _ A, ⟨a, ha⟩ =>
      pset_not_mem_self_s8 (A a) (PSet.Mem.congr_right ha ⟨a, PSet.Equiv.refl _⟩)

private theorem zfset_not_mem_self_s8.{u} (z : ZFSet.{u}) : ¬ ZFSet.mem z z := by
  induction z using ZFSet.ind with | _ pz => exact pset_not_mem_self_s8 pz

private theorem zfset_rawApp_empty_s8 (x : ZFSet.{9}) :
    ZFSet.rawApp ZFSet.empty x = ZFSet.empty := by
  apply ZFSet.ext; intro z; simp [ZFSet.mem_rawApp, ZFSet.not_mem_empty]

private theorem zPF_ne_zPT_s8 : zPF ≠ zPT := fun h => by
  have hm : ZFSet.mem ZFSet.empty zPT := ZFSet.mem_singleton.mpr rfl
  rw [← h] at hm; exact ZFSet.not_mem_empty _ hm

private theorem zProp_cases_s8 {p : ZFSet.{9}} (hp : ZFSet.mem p zPS) : p = zPF ∨ p = zPT := by
  simpa [zPS, ZFSet.mem_insert, ZFSet.mem_singleton] using hp

private theorem zProp_irrel_s8 {p x : ZFSet.{9}} (hp : ZFSet.mem p zPS) (hx : ZFSet.mem x p) :
    p = zPT ∧ x = ZFSet.empty := by
  rcases zProp_cases_s8 hp with rfl | rfl
  · exact False.elim (ZFSet.not_mem_empty _ hx)
  · exact ⟨rfl, ZFSet.mem_singleton.mp hx⟩

private theorem u8_groth_s8 (k : Nat) (hk : 1 ≤ k) (hb : k ≤ 8) :
    ZFSet.IsGroth (boundedU8 k hk hb) := by
  have h1 : ZFSet.IsGroth u8_1 := ZFSet.isGroth_lift (ZFSet.isGroth_lift (ZFSet.isGroth_lift
    (ZFSet.isGroth_lift (ZFSet.isGroth_lift (ZFSet.isGroth_lift (ZFSet.isGroth_lift
      (ZFSet.isGroth_lift ZFSet.isGroth_univSet)))))))
  have h2 : ZFSet.IsGroth u8_2 := ZFSet.isGroth_lift (ZFSet.isGroth_lift (ZFSet.isGroth_lift
    (ZFSet.isGroth_lift (ZFSet.isGroth_lift (ZFSet.isGroth_lift
      (ZFSet.isGroth_lift ZFSet.isGroth_univSet))))))
  have h3 : ZFSet.IsGroth u8_3 := ZFSet.isGroth_lift (ZFSet.isGroth_lift (ZFSet.isGroth_lift
    (ZFSet.isGroth_lift (ZFSet.isGroth_lift (ZFSet.isGroth_lift ZFSet.isGroth_univSet)))))
  have h4 : ZFSet.IsGroth u8_4 := ZFSet.isGroth_lift (ZFSet.isGroth_lift (ZFSet.isGroth_lift
    (ZFSet.isGroth_lift (ZFSet.isGroth_lift ZFSet.isGroth_univSet))))
  have h5 : ZFSet.IsGroth u8_5 := ZFSet.isGroth_lift (ZFSet.isGroth_lift (ZFSet.isGroth_lift
    (ZFSet.isGroth_lift ZFSet.isGroth_univSet)))
  have h6 : ZFSet.IsGroth u8_6 := ZFSet.isGroth_lift (ZFSet.isGroth_lift (ZFSet.isGroth_lift
    ZFSet.isGroth_univSet))
  have h7 : ZFSet.IsGroth u8_7 := ZFSet.isGroth_lift (ZFSet.isGroth_lift ZFSet.isGroth_univSet)
  have h8 : ZFSet.IsGroth u8_8 := ZFSet.isGroth_lift ZFSet.isGroth_univSet
  match k, hk, hb with
  | 1, _, _ => exact h1 | 2, _, _ => exact h2 | 3, _, _ => exact h3 | 4, _, _ => exact h4
  | 5, _, _ => exact h5 | 6, _, _ => exact h6 | 7, _, _ => exact h7 | 8, _, _ => exact h8

private noncomputable def zSort8 (k : Nat) : ZFSet.{9} :=
  if k = 0 then zPS
  else if hk : 1 ≤ k ∧ k ≤ 8 then boundedU8 k hk.1 hk.2
  else ZFSet.empty

private theorem zSort8_succ_mem {k : Nat} (hk : k + 1 ≤ 8) :
    ZFSet.mem (zSort8 k) (zSort8 (k + 1)) := by
  have hG1 := u8_groth_s8 1 (Nat.le_refl 1) (by decide)
  cases k with
  | zero =>
    have hEq0 : zSort8 0 = zPS := rfl
    have hEq1 : zSort8 1 = u8_1 := by simp [zSort8, boundedU8]
    rw [hEq0, hEq1]
    have hs1 : ZFSet.mem zPT u8_1 := hG1.2.2.1 _ _ hG1.2.1 hG1.2.1
    exact hG1.2.2.1 _ _ hG1.2.1 (hG1.2.2.1 _ _ hs1 hG1.2.1)
  | succ m =>
    have h1 : 1 ≤ m + 1 := Nat.succ_pos m
    have h2 : m + 1 ≤ 8 := Nat.le_of_succ_le hk
    have h3 : 1 ≤ m + 2 := Nat.succ_pos (m + 1)
    simp only [zSort8, Nat.succ_ne_zero, ↓reduceIte, h1, h2, h3, hk, and_self, ↓reduceDIte]
    exact boundedHierarchy8.U_succ (m + 1) h1 h2 hk

private theorem zSort8_mono {k1 k2 : Nat} (hle : k1 ≤ k2) (hb : k2 ≤ 8) {x : ZFSet.{9}}
    (hx : ZFSet.mem x (zSort8 k1)) : ZFSet.mem x (zSort8 k2) := by
  induction hle with
  | refl => exact hx
  | @step m _ ih =>
    have hG : ZFSet.IsGroth (zSort8 (m + 1)) := by
      have h1 : 1 ≤ m + 1 := Nat.succ_pos m
      simp only [zSort8, Nat.succ_ne_zero, ↓reduceIte, h1, hb, and_self, ↓reduceDIte]
      exact u8_groth_s8 (m + 1) h1 hb
    exact hG.1 x (zSort8 m) (ih (Nat.le_of_succ_le hb)) (zSort8_succ_mem hb)

private theorem zSort8_ne_u8_8_of_mem {k : Nat} (hk : k ≤ 8) {A : ZFSet.{9}}
    (hA : ZFSet.mem A (zSort8 k)) : A ≠ u8_8 := by
  intro heq; subst heq
  have h8 : ZFSet.mem u8_8 (zSort8 8) := zSort8_mono hk (Nat.le_refl 8) hA
  have hEq8 : zSort8 8 = u8_8 := by simp [zSort8, boundedU8]
  rw [hEq8] at h8
  exact zfset_not_mem_self_s8 u8_8 h8

private noncomputable def zPi8 (A : ZFSet.{9}) (B : ZFSet.{9} → ZFSet.{9}) : ZFSet.{9} :=
  @ite _ (∀ x, ZFSet.mem x A → ZFSet.mem (B x) zPS) (Classical.propDecidable _)
    (@ite _ (∀ x, ZFSet.mem x A → B x = zPT) (Classical.propDecidable _) zPT zPF)
    (ZFSet.rawPi A B)

private theorem zPi8_congr {A1 A2 : ZFSet.{9}} {B1 B2 : ZFSet.{9} → ZFSet.{9}}
    (hA : A1 = A2) (hB : ∀ x, ZFSet.mem x A1 → B1 x = B2 x) : zPi8 A1 B1 = zPi8 A2 B2 := by
  subst hA
  have hP1 : (∀ x, ZFSet.mem x A1 → ZFSet.mem (B1 x) zPS) ↔
      (∀ x, ZFSet.mem x A1 → ZFSet.mem (B2 x) zPS) :=
    ⟨fun h x hx => hB x hx ▸ h x hx, fun h x hx => (hB x hx).symm ▸ h x hx⟩
  have hP2 : (∀ x, ZFSet.mem x A1 → B1 x = zPT) ↔ (∀ x, ZFSet.mem x A1 → B2 x = zPT) :=
    ⟨fun h x hx => (hB x hx).symm.trans (h x hx), fun h x hx => (hB x hx).trans (h x hx)⟩
  unfold zPi8
  by_cases h1 : ∀ x, ZFSet.mem x A1 → ZFSet.mem (B1 x) zPS
  · rw [ite_eq_left h1, ite_eq_left (hP1.mp h1)]
    by_cases h2 : ∀ x, ZFSet.mem x A1 → B1 x = zPT
    · rw [ite_eq_left h2, ite_eq_left (hP2.mp h2)]
    · rw [ite_eq_right h2, ite_eq_right (fun h => h2 (hP2.mpr h))]
  · rw [ite_eq_right h1, ite_eq_right (fun h => h1 (hP1.mpr h))]
    apply ZFSet.ext; intro g; simp only [ZFSet.mem_rawPi]
    constructor <;> rintro ⟨hs, ha⟩
    · refine ⟨fun p hp => ?_, fun x hx => hB x hx ▸ ha x hx⟩
      obtain ⟨x, hx, z, hz, rfl⟩ := hs p hp; exact ⟨x, hx, z, hB x hx ▸ hz, rfl⟩
    · refine ⟨fun p hp => ?_, fun x hx => (hB x hx).symm ▸ ha x hx⟩
      obtain ⟨x, hx, z, hz, rfl⟩ := hs p hp; exact ⟨x, hx, z, (hB x hx).symm ▸ hz, rfl⟩

private theorem zPi8_ne_u8_8 (A : ZFSet.{9}) (B : ZFSet.{9} → ZFSet.{9}) : zPi8 A B ≠ u8_8 := by
  have hG8 := u8_groth_s8 8 (by decide) (Nat.le_refl 8)
  have h1 : ZFSet.mem zPT u8_8 := hG8.2.2.1 _ _ hG8.2.1 hG8.2.1
  unfold zPi8; split
  · split
    · intro heq; rw [← heq] at h1
      exact zPF_ne_zPT_s8 (ZFSet.mem_singleton.mp h1).symm
    · intro heq; rw [← heq] at h1; exact ZFSet.not_mem_empty _ h1
  · intro heq; rw [← heq] at h1
    obtain ⟨x, _, z, _, hp⟩ := (ZFSet.mem_rawPi.mp h1).1 ZFSet.empty (ZFSet.mem_singleton.mpr rfl)
    exact ZFSet.pair_ne_empty x z hp.symm

private theorem zPi8_app_mem {A f a : ZFSet.{9}} {B : ZFSet.{9} → ZFSet.{9}}
    (hf : ZFSet.mem f (zPi8 A B)) (ha : ZFSet.mem a A) : ZFSet.mem (ZFSet.rawApp f a) (B a) := by
  unfold zPi8 at hf
  by_cases h1 : ∀ x, ZFSet.mem x A → ZFSet.mem (B x) zPS
  · rw [ite_eq_left h1] at hf
    by_cases h2 : ∀ x, ZFSet.mem x A → B x = zPT
    · rw [ite_eq_left h2] at hf
      have hf0 : f = ZFSet.empty := ZFSet.mem_singleton.mp hf
      rw [hf0, zfset_rawApp_empty_s8, h2 a ha]; exact ZFSet.mem_singleton.mpr rfl
    · rw [ite_eq_right h2] at hf; exact False.elim (ZFSet.not_mem_empty _ hf)
  · rw [ite_eq_right h1] at hf; exact (ZFSet.mem_rawPi.mp hf).2 a ha

private theorem zPi8_lam_mem {A : ZFSet.{9}} {b B : ZFSet.{9} → ZFSet.{9}}
    (hb : ∀ x, ZFSet.mem x A → ZFSet.mem (b x) (B x)) :
    ZFSet.mem (ZFSet.rawLam A b) (zPi8 A B) := by
  unfold zPi8
  by_cases h1 : ∀ x, ZFSet.mem x A → ZFSet.mem (B x) zPS
  · rw [ite_eq_left h1]
    have h2 : ∀ x, ZFSet.mem x A → B x = zPT := fun x hx => (zProp_irrel_s8 (h1 x hx) (hb x hx)).1
    rw [ite_eq_left h2]
    have hlam0 : ZFSet.rawLam A b = ZFSet.empty := by
      apply ZFSet.ext; intro p; simp only [ZFSet.mem_rawLam, ZFSet.not_mem_empty, iff_false]
      rintro ⟨x, hx, z, hz, _⟩
      rw [(zProp_irrel_s8 (h1 x hx) (hb x hx)).2] at hz; exact ZFSet.not_mem_empty _ hz
    rw [hlam0]; exact ZFSet.mem_singleton.mpr rfl
  · rw [ite_eq_right h1]; exact ZFSet.rawLam_mem_rawPi hb

private theorem zPi8_eta {A f : ZFSet.{9}} {B : ZFSet.{9} → ZFSet.{9}}
    (hf : ZFSet.mem f (zPi8 A B)) : ZFSet.rawLam A (fun x => ZFSet.rawApp f x) = f := by
  unfold zPi8 at hf
  by_cases h1 : ∀ x, ZFSet.mem x A → ZFSet.mem (B x) zPS
  · rw [ite_eq_left h1] at hf
    by_cases h2 : ∀ x, ZFSet.mem x A → B x = zPT
    · rw [ite_eq_left h2] at hf
      have hf0 : f = ZFSet.empty := ZFSet.mem_singleton.mp hf
      rw [hf0]; apply ZFSet.ext; intro p
      simp only [ZFSet.mem_rawLam, zfset_rawApp_empty_s8, ZFSet.not_mem_empty, iff_false]
      rintro ⟨_, _, _, hz, _⟩; exact hz
    · rw [ite_eq_right h2] at hf; exact False.elim (ZFSet.not_mem_empty _ hf)
  · rw [ite_eq_right h1] at hf; exact ZFSet.rawLam_rawApp hf

private theorem zfset_groth_rawPi_s8 {U A : ZFSet.{9}} {B : ZFSet.{9} → ZFSet.{9}}
    (hG : ZFSet.IsGroth U) (hA : ZFSet.mem A U) (hB : ∀ x, ZFSet.mem x A → ZFSet.mem (B x) U) :
    ZFSet.mem (ZFSet.rawPi A B) U := by
  have hpair : ∀ a b, ZFSet.mem a U → ZFSet.mem b U → ZFSet.mem (ZFSet.pair a b) U :=
    fun a b ha hb => hG.2.2.1 _ _ (hG.2.2.1 _ _ ha hG.2.1)
      (hG.2.2.1 _ _ (hG.2.2.1 _ _ ha (hG.2.2.1 _ _ hb hG.2.1)) hG.2.1)
  have hlam : ZFSet.mem (ZFSet.rawLam A (fun x => ZFSet.sUnion (B x))) U := by
    unfold ZFSet.rawLam
    refine hG.2.2.2.1 _ (hG.2.2.2.2.2.2.1 _ A hA fun x hx => ?_)
    have hxU : ZFSet.mem x U := hG.1 x A hx hA
    have hsU : ZFSet.mem (ZFSet.sUnion (B x)) U := hG.2.2.2.1 _ (hB x hx)
    exact hG.2.2.2.2.2.2.1 _ _ hsU fun z hz => hpair x z hxU (hG.1 z _ hz hsU)
  exact hG.2.2.2.2.2.1 _ _ (hG.2.2.2.2.1 _ hlam)

private theorem zPi8_mem_zSort8 {u w : Nat} (hu : u ≤ 8) (hw : w ≤ 8)
    {A : ZFSet.{9}} {B : ZFSet.{9} → ZFSet.{9}}
    (hA : ZFSet.mem A (zSort8 u)) (hB : ∀ x, ZFSet.mem x A → ZFSet.mem (B x) (zSort8 w)) :
    ZFSet.mem (zPi8 A B) (zSort8 (if w = 0 then 0 else Nat.max u w)) := by
  cases w with
  | zero =>
    simp only [↓reduceIte, zSort8] at hB ⊢
    unfold zPi8; rw [ite_eq_left hB]
    split <;> simp [zPS, ZFSet.mem_insert, ZFSet.mem_singleton]
  | succ m =>
    have hge1 : 1 ≤ Nat.max u (m + 1) := Nat.le_trans (Nat.succ_pos m) (Nat.le_max_right _ _)
    have hle8 : Nat.max u (m + 1) ≤ 8 := Nat.max_le.mpr ⟨hu, hw⟩
    have hnz : Nat.max u (m + 1) ≠ 0 := Nat.ne_of_gt hge1
    have hG : ZFSet.IsGroth (zSort8 (Nat.max u (m + 1))) := by
      simp only [zSort8, hnz, ↓reduceIte, hge1, hle8, and_self, ↓reduceDIte]
      exact u8_groth_s8 _ hge1 hle8
    have hA' := zSort8_mono (Nat.le_max_left u (m + 1)) hle8 hA
    have hB' : ∀ x, ZFSet.mem x A → ZFSet.mem (B x) (zSort8 (Nat.max u (m + 1))) := fun x hx =>
      zSort8_mono (Nat.le_max_right u (m + 1)) hle8 (hB x hx)
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    unfold zPi8; split
    · split
      · exact hG.2.2.1 _ _ hG.2.1 hG.2.1
      · exact hG.2.1
    · exact zfset_groth_rawPi_s8 hG hA' hB'

private inductive ZEqvGen8 (S r : ZFSet.{9}) : ZFSet.{9} → ZFSet.{9} → Prop where
  | base {a b} : ZFSet.mem a S → ZFSet.mem b S →
      ZFSet.rawApp (ZFSet.rawApp r a) b = zPT → ZEqvGen8 S r a b
  | refl {a} : ZFSet.mem a S → ZEqvGen8 S r a a
  | symm {a b} : ZEqvGen8 S r a b → ZEqvGen8 S r b a
  | trans {a b c} : ZEqvGen8 S r a b → ZEqvGen8 S r b c → ZEqvGen8 S r a c

private noncomputable def zQClass8 (S r a : ZFSet.{9}) : ZFSet.{9} :=
  ZFSet.sep (fun b => ZEqvGen8 S r a b) S

private noncomputable def zQSet8 (S r : ZFSet.{9}) : ZFSet.{9} :=
  ZFSet.image (zQClass8 S r) S

private noncomputable def zChoose8 (q : ZFSet.{9}) : ZFSet.{9} :=
  @dite _ (∃ x, ZFSet.mem x q) (Classical.propDecidable _)
    (fun h => Classical.choose h) (fun _ => ZFSet.empty)

private theorem zQSet8_mem_zSort8 {u : Nat} (hu : u ≤ 8) {S r : ZFSet.{9}}
    (hS : ZFSet.mem S (zSort8 u)) : ZFSet.mem (zQSet8 S r) (zSort8 (Nat.max 1 u)) := by
  have hge1 : 1 ≤ Nat.max 1 u := Nat.le_max_left 1 u
  have hle8 : Nat.max 1 u ≤ 8 := Nat.max_le.mpr ⟨by decide, hu⟩
  have hG : ZFSet.IsGroth (zSort8 (Nat.max 1 u)) := by
    simp only [zSort8, Nat.ne_of_gt hge1, ↓reduceIte, hge1, hle8, and_self, ↓reduceDIte]
    exact u8_groth_s8 _ hge1 hle8
  have hS' := zSort8_mono (Nat.le_max_right 1 u) hle8 hS
  exact hG.2.2.2.2.2.2.1 _ _ hS' fun _ _ => hG.2.2.2.2.2.1 _ _ hS'

private noncomputable def gAlt8 : ZFSet.{9} :=
  ZFSet.rawLam u8_8 fun S =>
    let relTy := zPi8 S fun _ => zPi8 S fun _ => zPS
    ZFSet.rawLam relTy fun r =>
      ZFSet.rawLam u8_1 fun B =>
        ZFSet.rawLam (zPi8 S fun _ => B) fun f =>
          let sanTy := zPi8 S fun a => zPi8 S fun b =>
            zPi8 (ZFSet.rawApp (ZFSet.rawApp r a) b) fun _ =>
              @ite _ (ZFSet.rawApp f a = ZFSet.rawApp f b) (Classical.propDecidable _) zPT zPF
          ZFSet.rawLam sanTy fun _ =>
            ZFSet.rawLam S fun a =>
              @ite _ (B = zPS) (Classical.propDecidable _) zPF (ZFSet.rawApp f a)

private noncomputable def gAltLift8 : ZFSet.{9} :=
  ZFSet.rawLam u8_8 fun S =>
    let relTy := zPi8 S fun _ => zPi8 S fun _ => zPS
    ZFSet.rawLam relTy fun r =>
      ZFSet.rawLam u8_1 fun B =>
        ZFSet.rawLam (zPi8 S fun _ => B) fun f =>
          let sanTy := zPi8 S fun a => zPi8 S fun b =>
            zPi8 (ZFSet.rawApp (ZFSet.rawApp r a) b) fun _ =>
              @ite _ (ZFSet.rawApp f a = ZFSet.rawApp f b) (Classical.propDecidable _) zPT zPF
          ZFSet.rawLam sanTy fun _ =>
            ZFSet.rawLam (zQSet8 S r) fun q =>
              @ite _ (B = zPS) (Classical.propDecidable _) zPF (ZFSet.rawApp f (zChoose8 q))

private noncomputable def zConst8 (c : VName) (us : List Nat) : ZFSet.{9} :=
  if c = vNameEq then
    let u := us.getD 0 0
    ZFSet.rawLam (zSort8 u) fun S => ZFSet.rawLam S fun a => ZFSet.rawLam S fun b =>
      @ite _ (a = b) (Classical.propDecidable _) zPT zPF
  else if c = vNameEqRefl then ZFSet.empty
  else if c = vNameEq.mkRec then
    let uElim := us.getD 0 0; let u := us.getD 1 0
    ZFSet.rawLam (zSort8 u) fun S => ZFSet.rawLam S fun a =>
      let mTy := zPi8 S fun b => zPi8 (@ite _ (a = b) (Classical.propDecidable _)
        zPT zPF) fun _ => zSort8 uElim
      ZFSet.rawLam mTy fun m => ZFSet.rawLam (ZFSet.rawApp (ZFSet.rawApp m a) ZFSet.empty) fun h =>
        ZFSet.rawLam S fun b =>
          ZFSet.rawLam (@ite _ (a = b) (Classical.propDecidable _) zPT zPF) fun _ => h
  else if c = vNameQuot then
    let u := us.getD 0 0
    ZFSet.rawLam (zSort8 u) fun S =>
      ZFSet.rawLam (zPi8 S fun _ => zPi8 S fun _ => zPS) fun r => zQSet8 S r
  else if c = vNameQuotMk then
    let u := us.getD 0 0
    ZFSet.rawLam (zSort8 u) fun S =>
      ZFSet.rawLam (zPi8 S fun _ => zPi8 S fun _ => zPS) fun r =>
        ZFSet.rawLam S fun a => zQClass8 S r a
  else if c = vNameQuotLift then
    if us = [8, 1] then gAltLift8
    else
      let u := us.getD 0 0; let w := us.getD 1 0
      ZFSet.rawLam (zSort8 u) fun S =>
        let relTy := zPi8 S fun _ => zPi8 S fun _ => zPS
        ZFSet.rawLam relTy fun r => ZFSet.rawLam (zSort8 w) fun B =>
          ZFSet.rawLam (zPi8 S fun _ => B) fun f =>
            let sanTy := zPi8 S fun a => zPi8 S fun b =>
              zPi8 (ZFSet.rawApp (ZFSet.rawApp r a) b) fun _ =>
                @ite _ (ZFSet.rawApp f a = ZFSet.rawApp f b) (Classical.propDecidable _) zPT zPF
            ZFSet.rawLam sanTy fun _ =>
              ZFSet.rawLam (zQSet8 S r) fun q => ZFSet.rawApp f (zChoose8 q)
  else ZFSet.empty

private theorem zConst8_eq (u : Nat) :
    zConst8 vNameEq [u] = ZFSet.rawLam (zSort8 u) fun S => ZFSet.rawLam S fun a =>
      ZFSet.rawLam S fun b => @ite _ (a = b) (Classical.propDecidable _) zPT zPF := by
  simp [zConst8]

private theorem zConst8_eqRefl (u : Nat) : zConst8 vNameEqRefl [u] = ZFSet.empty := by
  have h1 : vNameEqRefl ≠ vNameEq := VName.mkStr2_ne_mkStr1 "Eq" "refl" "Eq"
  simp [zConst8, h1]

private theorem zConst8_eqRec (uElim u : Nat) :
    zConst8 vNameEq.mkRec [uElim, u] =
      ZFSet.rawLam (zSort8 u) fun S => ZFSet.rawLam S fun a =>
        let mTy := zPi8 S fun b => zPi8 (@ite _ (a = b) (Classical.propDecidable _)
          zPT zPF) fun _ => zSort8 uElim
        ZFSet.rawLam mTy fun m =>
          ZFSet.rawLam (ZFSet.rawApp (ZFSet.rawApp m a) ZFSet.empty) fun h =>
          ZFSet.rawLam S fun b =>
            ZFSet.rawLam (@ite _ (a = b) (Classical.propDecidable _) zPT zPF) fun _ => h := by
  have h1 : vNameEq.mkRec ≠ vNameEq := VName.mkStr2_ne_mkStr1 "Eq" "rec" "Eq"
  have h2 : vNameEq.mkRec ≠ vNameEqRefl := VName.mkStr2_ne_of_snd_ne (by decide)
  simp [zConst8, h1, h2]

private theorem zConst8_quot (u : Nat) :
    zConst8 vNameQuot [u] = ZFSet.rawLam (zSort8 u) fun S =>
      ZFSet.rawLam (zPi8 S fun _ => zPi8 S fun _ => zPS) fun r => zQSet8 S r := by
  have h1 : vNameQuot ≠ vNameEq := VName.mkStr1_ne_of_ne (by decide)
  have h2 : vNameQuot ≠ vNameEqRefl := VName.mkStr1_ne_mkStr2 "Quot" "Eq" "refl"
  have h3 : vNameQuot ≠ vNameEq.mkRec := VName.mkStr1_ne_mkStr2 "Quot" "Eq" "rec"
  simp [zConst8, h1, h2, h3]

private theorem zConst8_quotMk (u : Nat) :
    zConst8 vNameQuotMk [u] = ZFSet.rawLam (zSort8 u) fun S =>
      ZFSet.rawLam (zPi8 S fun _ => zPi8 S fun _ => zPS) fun r =>
        ZFSet.rawLam S fun a => zQClass8 S r a := by
  have h1 : vNameQuotMk ≠ vNameEq := VName.mkStr2_ne_mkStr1 "Quot" "mk" "Eq"
  have h2 : vNameQuotMk ≠ vNameEqRefl := VName.mkStr2_ne_of_fst_ne (by decide)
  have h3 : vNameQuotMk ≠ vNameEq.mkRec := VName.mkStr2_ne_of_fst_ne (by decide)
  have h4 : vNameQuotMk ≠ vNameQuot := VName.mkStr2_ne_mkStr1 "Quot" "mk" "Quot"
  simp [zConst8, h1, h2, h3, h4]

private theorem zConst8_quotLift_81 : zConst8 vNameQuotLift [8, 1] = gAltLift8 := by
  have h1 : vNameQuotLift ≠ vNameEq := VName.mkStr2_ne_mkStr1 "Quot" "lift" "Eq"
  have h2 : vNameQuotLift ≠ vNameEqRefl := VName.mkStr2_ne_of_fst_ne (by decide)
  have h3 : vNameQuotLift ≠ vNameEq.mkRec := VName.mkStr2_ne_of_fst_ne (by decide)
  have h4 : vNameQuotLift ≠ vNameQuot := VName.mkStr2_ne_mkStr1 "Quot" "lift" "Quot"
  have h5 : vNameQuotLift ≠ vNameQuotMk := VName.mkStr2_ne_of_snd_ne (by decide)
  simp [zConst8, h1, h2, h3, h4, h5]

private theorem zConst8_quotLift_ne {u w : Nat} (hne : [u, w] ≠ [8, 1]) :
    zConst8 vNameQuotLift [u, w] =
      ZFSet.rawLam (zSort8 u) fun S =>
        let relTy := zPi8 S fun _ => zPi8 S fun _ => zPS
        ZFSet.rawLam relTy fun r => ZFSet.rawLam (zSort8 w) fun B =>
          ZFSet.rawLam (zPi8 S fun _ => B) fun f =>
            let sanTy := zPi8 S fun a => zPi8 S fun b =>
              zPi8 (ZFSet.rawApp (ZFSet.rawApp r a) b) fun _ =>
                @ite _ (ZFSet.rawApp f a = ZFSet.rawApp f b) (Classical.propDecidable _) zPT zPF
            ZFSet.rawLam sanTy fun _ =>
              ZFSet.rawLam (zQSet8 S r) fun q => ZFSet.rawApp f (zChoose8 q) := by
  have h1 : vNameQuotLift ≠ vNameEq := VName.mkStr2_ne_mkStr1 "Quot" "lift" "Eq"
  have h2 : vNameQuotLift ≠ vNameEqRefl := VName.mkStr2_ne_of_fst_ne (by decide)
  have h3 : vNameQuotLift ≠ vNameEq.mkRec := VName.mkStr2_ne_of_fst_ne (by decide)
  have h4 : vNameQuotLift ≠ vNameQuot := VName.mkStr2_ne_mkStr1 "Quot" "lift" "Quot"
  have h5 : vNameQuotLift ≠ vNameQuotMk := VName.mkStr2_ne_of_snd_ne (by decide)
  simp [zConst8, h1, h2, h3, h4, h5, hne]

private theorem zConst8_quotInd (u : Nat) : zConst8 vNameQuotInd [u] = ZFSet.empty := by
  have h1 : vNameQuotInd ≠ vNameEq := VName.mkStr2_ne_mkStr1 "Quot" "ind" "Eq"
  have h2 : vNameQuotInd ≠ vNameEqRefl := VName.mkStr2_ne_of_fst_ne (by decide)
  have h3 : vNameQuotInd ≠ vNameEq.mkRec := VName.mkStr2_ne_of_fst_ne (by decide)
  have h4 : vNameQuotInd ≠ vNameQuot := VName.mkStr2_ne_mkStr1 "Quot" "ind" "Quot"
  have h5 : vNameQuotInd ≠ vNameQuotMk := VName.mkStr2_ne_of_snd_ne (by decide)
  have h6 : vNameQuotInd ≠ vNameQuotLift := VName.mkStr2_ne_of_snd_ne (by decide)
  simp [zConst8, h1, h2, h3, h4, h5, h6]

private noncomputable def zLam8 (A : ZFSet.{9}) (f : ZFSet.{9} → ZFSet.{9}) : ZFSet.{9} :=
  @ite _ (A = u8_8) (Classical.propDecidable _) gAlt8 (ZFSet.rawLam A f)

private theorem zLam8_of_ne {A : ZFSet.{9}} {f : ZFSet.{9} → ZFSet.{9}} (h : A ≠ u8_8) :
    zLam8 A f = ZFSet.rawLam A f := ite_eq_right h

private theorem zLam8_of_eq {A : ZFSet.{9}} {f : ZFSet.{9} → ZFSet.{9}} (h : A = u8_8) :
    zLam8 A f = gAlt8 := ite_eq_left h

private noncomputable def evalZ8 (v : Nat → Nat) (ρ : List ZFSet.{9}) : VExpr → ZFSet.{9}
  | .bvar i => ρ.getD i ZFSet.empty
  | .sort l => zSort8 (l.eval v)
  | .const c ls => zConst8 c (ls.map (VLevel.eval v))
  | .app f a => ZFSet.rawApp (evalZ8 v ρ f) (evalZ8 v ρ a)
  | .forallE A B => zPi8 (evalZ8 v ρ A) (fun x => evalZ8 v (x :: ρ) B)
  | .lam A b => zLam8 (evalZ8 v ρ A) (fun x => evalZ8 v (x :: ρ) b)

private theorem evalZ8_lam_of_ne {v : Nat → Nat} {ρ : List ZFSet.{9}} {A b : VExpr}
    (h : evalZ8 v ρ A ≠ u8_8) :
    evalZ8 v ρ (.lam A b) = ZFSet.rawLam (evalZ8 v ρ A) (fun x => evalZ8 v (x :: ρ) b) :=
  zLam8_of_ne h

private theorem evalZ8_lam_of_eq {v : Nat → Nat} {ρ : List ZFSet.{9}} {A b : VExpr}
    (h : evalZ8 v ρ A = u8_8) : evalZ8 v ρ (.lam A b) = gAlt8 :=
  zLam8_of_eq h

private theorem evalZ8_liftN (v : Nat → Nat) :
    ∀ (e : VExpr) (ρa ρm ρb : List ZFSet.{9}),
      evalZ8 v (ρa ++ ρm ++ ρb) (e.liftN ρm.length ρa.length) = evalZ8 v (ρa ++ ρb) e
  | .bvar i, ρa, ρm, ρb => by
      simp only [VExpr.liftN]
      by_cases hlt : ρa.length ≤ i
      · rw [ite_eq_left hlt]; simp only [evalZ8, List.getD]
        rw [List.append_assoc, List.getElem?_append_right (by omega),
          List.getElem?_append_right hlt]
        have h1 : i + ρm.length - ρa.length = ρm.length + (i - ρa.length) := by omega
        rw [h1, List.getElem?_append_right (by omega)]
        simp [show ρm.length + (i - ρa.length) - ρm.length = i - ρa.length by omega]
      · rw [ite_eq_right hlt]; simp only [evalZ8, List.getD]
        rw [List.append_assoc, List.getElem?_append_left (by omega),
          List.getElem?_append_left (by omega)]
  | .sort _, _, _, _ | .const _ _, _, _, _ => rfl
  | .app f a, ρa, ρm, ρb => by
      simp only [VExpr.liftN, evalZ8, evalZ8_liftN v f, evalZ8_liftN v a]
  | .forallE A B, ρa, ρm, ρb => by
      simp only [VExpr.liftN, evalZ8, evalZ8_liftN v A]
      congr 1; funext x; exact evalZ8_liftN v B (x :: ρa) ρm ρb
  | .lam A b, ρa, ρm, ρb => by
      simp only [VExpr.liftN, evalZ8, evalZ8_liftN v A]
      congr 1; funext x; exact evalZ8_liftN v b (x :: ρa) ρm ρb

private theorem evalZ8_inst (v : Nat → Nat) :
    ∀ (e a : VExpr) (ρa ρb : List ZFSet.{9}),
      evalZ8 v (ρa ++ ρb) (e.inst a ρa.length) = evalZ8 v (ρa ++ evalZ8 v ρb a :: ρb) e
  | .bvar i, a, ρa, ρb => by
      simp only [VExpr.inst]
      by_cases hlt : i < ρa.length
      · rw [ite_eq_left hlt]; simp only [evalZ8, List.getD]
        rw [List.getElem?_append_left hlt, List.getElem?_append_left hlt]
      · rw [ite_eq_right hlt]
        by_cases heq : i = ρa.length
        · subst heq; rw [ite_eq_left rfl]
          have hl : evalZ8 v (ρa ++ ρb) (a.liftN ρa.length 0) = evalZ8 v ρb a := by
            simpa using evalZ8_liftN v a [] ρa ρb
          rw [hl]; simp [evalZ8, List.getD]
        · rw [ite_eq_right heq]; simp only [evalZ8, List.getD]
          rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]
          obtain ⟨m, hm⟩ : ∃ m, i - ρa.length = m + 1 := ⟨i - ρa.length - 1, by omega⟩
          have hm1 : i - 1 - ρa.length = m := by omega
          rw [hm, List.getElem?_cons_succ, hm1]
  | .sort _, _, _, _ | .const _ _, _, _, _ => rfl
  | .app f x, a, ρa, ρb => by
      simp only [VExpr.inst, evalZ8, evalZ8_inst v f a, evalZ8_inst v x a]
  | .forallE A B, a, ρa, ρb => by
      simp only [VExpr.inst, evalZ8, evalZ8_inst v A a]
      congr 1; funext x; exact evalZ8_inst v B a (x :: ρa) ρb
  | .lam A b, a, ρa, ρb => by
      simp only [VExpr.inst, evalZ8, evalZ8_inst v A a]
      congr 1; funext x; exact evalZ8_inst v b a (x :: ρa) ρb

private theorem evalZ8_closed0 (v : Nat → Nat) :
    ∀ {e : VExpr}, e.ClosedN 0 → ∀ ρ, evalZ8 v ρ e = evalZ8 v [] e := by
  have go : ∀ (e : VExpr) (k : Nat), e.ClosedN k → ∀ ρa ρb,
      ρa.length = k → evalZ8 v (ρa ++ ρb) e = evalZ8 v ρa e := by
    intro e; induction e with
    | bvar i =>
      intro k hk ρa ρb hlen
      have hi : i < ρa.length := by change i < k at hk; omega
      simp only [evalZ8, List.getD, List.getElem?_append_left hi]
    | sort _ | const _ _ => intro _ _ _ _ _; rfl
    | app _ _ ihf iha =>
      intro k hk ρa ρb hlen; simp only [evalZ8, ihf k hk.1 ρa ρb hlen, iha k hk.2 ρa ρb hlen]
    | forallE _ _ ihA ihB =>
      intro k hk ρa ρb hlen
      simp only [evalZ8, ihA k hk.1 ρa ρb hlen]
      congr 1; funext x; exact ihB (k + 1) hk.2 (x :: ρa) ρb (by simp [hlen])
    | lam _ _ ihA ihb =>
      intro k hk ρa ρb hlen
      simp only [evalZ8, ihA k hk.1 ρa ρb hlen]
      congr 1; funext x; exact ihb (k + 1) hk.2 (x :: ρa) ρb (by simp [hlen])
  intro e he ρ; exact go e 0 he [] ρ rfl

private theorem evalZ8_instL (v : Nat → Nat) (ls : List VLevel) :
    ∀ (e : VExpr) (ρ : List ZFSet.{9}),
      evalZ8 v ρ (e.instL ls) = evalZ8 (fun i => (ls.map (VLevel.eval v)).getD i 0) ρ e := by
  have hLv : ∀ l : VLevel, (l.inst ls).eval v =
      l.eval (fun i => (ls.map (VLevel.eval v)).getD i 0) := by
    intro l; induction l with
    | zero => rfl
    | succ _ ih => simp [VLevel.inst, VLevel.eval, ih]
    | max _ _ ih1 ih2 | imax _ _ ih1 ih2 => simp [VLevel.inst, VLevel.eval, ih1, ih2]
    | param i =>
      simp only [VLevel.inst, VLevel.eval, List.getD, List.getElem?_map]; cases ls[i]? <;> rfl
  intro e; induction e with
  | bvar _ => intro _; rfl
  | sort l => intro _; simp [VExpr.instL, evalZ8, hLv l]
  | const c us =>
    intro _; simp only [VExpr.instL, evalZ8, List.map_map]; congr 1
    exact List.map_congr_left fun l _ => hLv l
  | app _ _ ihf iha => intro ρ; simp only [VExpr.instL, evalZ8, ihf ρ, iha ρ]
  | forallE _ _ ihA ihB =>
    intro ρ; simp only [VExpr.instL, evalZ8, ihA ρ]; congr 1; funext x; exact ihB (x :: ρ)
  | lam _ _ ihA ihb =>
    intro ρ; simp only [VExpr.instL, evalZ8, ihA ρ]; congr 1; funext x; exact ihb (x :: ρ)

private inductive CtxMemZ8 (v : Nat → Nat) : List VExpr → List ZFSet.{9} → Prop where
  | nil : CtxMemZ8 v [] []
  | cons {Γ ρ A x} : CtxMemZ8 v Γ ρ → ZFSet.mem x (evalZ8 v ρ A) → CtxMemZ8 v (A :: Γ) (x :: ρ)

private theorem vLookup_memZ8 {v : Nat → Nat} {Γ : List VExpr} {i : Nat} {A : VExpr}
    (hl : VLookup Γ i A) {ρ : List ZFSet.{9}} (hρ : CtxMemZ8 v Γ ρ) :
    ZFSet.mem (ρ.getD i ZFSet.empty) (evalZ8 v ρ A) := by
  induction hl generalizing ρ with
  | @zero Γ0 A0 =>
    cases hρ with
    | @cons _ ρ0 _ x _ hx =>
      have h1 : evalZ8 v (x :: ρ0) (A0.liftN 1 0) = evalZ8 v ρ0 A0 := by
        simpa using evalZ8_liftN v A0 [] [x] ρ0
      rw [h1]; exact hx
  | @succ Γ0 A0 B0 i0 _ ih =>
    cases hρ with
    | @cons _ ρ0 _ x htl _ =>
      have h1 : evalZ8 v (x :: ρ0) (B0.liftN 1 0) = evalZ8 v ρ0 B0 := by
        simpa using evalZ8_liftN v B0 [] [x] ρ0
      rw [h1, List.getD_cons_succ]; exact ih htl

private theorem ctxMemZ8_conv {v : Nat → Nat} :
    ∀ {pre Γ : List VExpr} {A1 A2 : VExpr} {ρ : List ZFSet.{9}},
      CtxMemZ8 v (pre ++ A2 :: Γ) ρ →
      (∀ ρg, CtxMemZ8 v Γ ρg → evalZ8 v ρg A1 = evalZ8 v ρg A2) →
      CtxMemZ8 v (pre ++ A1 :: Γ) ρ
  | [], _, _, _, _, hρ, hconv => by
      cases hρ with | cons htl hx => exact .cons htl ((hconv _ htl).symm ▸ hx)
  | _ :: _, _, _, _, _, hρ, hconv => by
      cases hρ with | cons htl hx => exact .cons (ctxMemZ8_conv htl hconv) hx

public section

/-- Concrete `Sort 0..8` budget extending `budQuot8` with `[8]` / `[8, 1]` on `Quot` constants
and `vQuotLiftDefEq` (legally accepted by `AddDeclCastB.quot` since `8 ≤ 8 ∧ 1 ≤ 8`!). -/
@[expose] def budQuot8Top : VBudget where
  okConst := fun c us =>
    budQuot8.okConst c us ∨ (c = vNameQuot ∧ us = [8]) ∨
    (c = vNameQuotMk ∧ us = [8]) ∨ (c = vNameQuotLift ∧ us = [8, 1])
  okDefEq := fun df us =>
    budQuot8.okDefEq df us ∨ (df = vQuotLiftDefEq ∧ us = [8, 1])

/-- `envQuot` with `budQuot8Top` genuinely satisfies `WFStd3CastB (fun k => k ≤ 8)` with
`oc = fun _ _ _ _ _ _ => False`! -/
theorem nv_quot8Top_wfStd3CastB :
    WFStd3CastB (fun k => k ≤ 8) budQuot8Top budQuot8Top envQuot (fun _ _ _ _ _ _ => False) := by
  have hEqWFB : InductWFB (fun k => k ≤ 8) VBudget.empty VEnv.empty vEqDecl okLe6 := by
    refine ⟨vEqDecl_wf, fun us hlen hok => ?_⟩
    match us, hlen with
    | [u], _ =>
      have hu : u ≤ 6 := hok u List.mem_cons_self
      refine ⟨by simp [vEqDecl, VLevel.eval], ?_, ?_, ?_⟩
      · exact .cons (by simp [VLevel.eval]; omega)
          (.sortDF Nat.zero_lt_one Nat.zero_lt_one (fun _ => rfl) (by simp [VLevel.eval]; omega))
          (.cons (by simp [VLevel.eval]; omega) (.bvar .zero) .nil)
      · intro it hit; simp only [vEqDecl, List.mem_cons, List.not_mem_nil, or_false] at hit
        subst hit; exact .cons (by simp [VLevel.eval]; omega) (.bvar (.succ .zero)) .nil
      · intro it hit c hc
        simp only [vEqDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc
        exact ⟨.nil, .cons (.bvar .zero) .nil⟩
  have hEqHooks : RespectsStdHooks (.induct vEqDecl) := by
    have hrt : ∀ nm ∈ declDeclaredNames (.induct canonEqDecl),
        vNameRoot nm = some "Eq".toUTF8.toList := by
      intro nm hnm
      simp only [declDeclaredNames, VInductDecl.allDeclaredNames, canonEqDecl, List.map_cons,
        List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
        List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hnm
      rcases hnm with rfl | rfl | rfl <;> rfl
    have hne : ∀ s, s ≠ "Eq" → ∀ nm ∈ declDeclaredNames (.induct canonEqDecl),
        vNameRoot nm = some s.toUTF8.toList → False := fun s hs nm hnm h1 => by
      rw [hrt nm hnm] at h1; injection h1 with heq
      exact hs (String.toUTF8_toList_inj heq).symm
    exact ⟨fun _ => rfl,
      fun hm => False.elim (hne "Iff" (by decide) _ hm rfl),
      fun hm => False.elim (hne "Nonempty" (by decide) _ hm rfl),
      fun hm => False.elim (hne "Quot" (by decide) _ hm rfl),
      fun hm => False.elim (hne "Quot" (by decide) _ hm rfl),
      fun hm => False.elim (hne "False" (by decide) _ hm rfl)⟩
  have hEqOC : (fun I np ni nf nrecs curIdx =>
      False ∨ DeclOneCtorField (.induct vEqDecl) I np ni nf nrecs curIdx) =
      (fun _ _ _ _ _ _ => False) := by
    funext I np ni nf nrecs curIdx; apply propext; simp only [false_or, iff_false]
    rintro ⟨it, c, hts, hcs, _, _, _, _, _, hlt, _, _⟩
    simp only [vEqDecl, List.cons.injEq, and_true] at hts; subst hts
    simp only [List.cons.injEq, and_true] at hcs; subst hcs; cases hlt
  have hEqC : WFStd3CastB (fun k => k ≤ 8) budEq8 budEq8 envEq (fun _ _ _ _ _ _ => False) := by
    rw [← hEqOC]
    exact .decl (.empty rfl (fun _ _ h => h)) (.induct hEqWFB hEqHooks)
  have hQOC : (fun I np ni nf nrecs curIdx =>
      False ∨ DeclOneCtorField .quot I np ni nf nrecs curIdx) =
      (fun _ _ _ _ _ _ => False) := by
    funext I np ni nf nrecs curIdx; apply propext; simp [DeclOneCtorField]
  rw [← hQOC]
  refine .decl hEqC (.quot nv_quot_precond rfl (fun _ _ h => h) ?_ ?_ ?_ ?_ ?_)
  · intro c us h1 h2 h3 h4 hok
    rcases hok with h | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
    · simp [budQuot8, h1, h2, h3, h4] at h; exact h
    · exact False.elim (h1 rfl)
    · exact False.elim (h2 rfl)
    · exact False.elim (h3 rfl)
  · intro df us h1 h2 hok
    rcases hok with h | ⟨rfl, _⟩
    · simp [budQuot8, h1, h2] at h; exact h
    · exact False.elim (h1 rfl)
  · intro df us h1 h2 hok
    rcases hok with h | ⟨rfl, _⟩
    · simp [budQuot8, h1, h2] at h; exact h
    · exact False.elim (h1 rfl)
  · intro u h
    rcases h with h | h | h | h
    · rcases h with h0 | ⟨_, h8⟩ | ⟨hEq, _⟩ | ⟨hEq, _⟩
      · simp [budQuot8] at h0; omega
      · injection h8 with hu; subst hu; omega
      · exact False.elim (VName.mkStr1_ne_mkStr2 "Quot" "Quot" "mk" hEq)
      · exact False.elim (VName.mkStr1_ne_mkStr2 "Quot" "Quot" "lift" hEq)
    · rcases h with h0 | ⟨hEq, _⟩ | ⟨_, h8⟩ | ⟨hEq, _⟩
      · simp [budQuot8] at h0; omega
      · exact False.elim (VName.mkStr2_ne_mkStr1 "Quot" "mk" "Quot" hEq)
      · injection h8 with hu; subst hu; omega
      · exact False.elim (VName.mkStr2_ne_of_snd_ne (by decide) hEq)
    · rcases h with h0 | ⟨hEq, _⟩ | ⟨hEq, _⟩ | ⟨hEq, _⟩
      · simp [budQuot8] at h0; omega
      · exact False.elim (VName.mkStr2_ne_mkStr1 "Quot" "ind" "Quot" hEq)
      · exact False.elim (VName.mkStr2_ne_of_snd_ne (by decide) hEq)
      · exact False.elim (VName.mkStr2_ne_of_snd_ne (by decide) hEq)
    · rcases h with h0 | ⟨hEq, _⟩
      · simp [budQuot8] at h0; omega
      · have := congrArg VDefEq.uvars hEq; simp [vQuotIndDefEq, vQuotLiftDefEq] at this
  · intro u w h
    rcases h with h | h
    · rcases h with h0 | ⟨hEq, _⟩ | ⟨hEq, _⟩ | ⟨_, h81⟩
      · have hne1 : vNameQuotLift ≠ vNameQuot := VName.mkStr2_ne_mkStr1 "Quot" "lift" "Quot"
        have hne2 : vNameQuotLift ≠ vNameQuotMk := VName.mkStr2_ne_of_snd_ne (by decide)
        have hne3 : vNameQuotLift ≠ vNameQuotInd := VName.mkStr2_ne_of_snd_ne (by decide)
        simp [budQuot8, hne1, hne2, hne3] at h0; exact ⟨by omega, by omega⟩
      · exact False.elim (VName.mkStr2_ne_mkStr1 "Quot" "lift" "Quot" hEq)
      · exact False.elim (VName.mkStr2_ne_of_snd_ne (by decide) hEq)
      · injection h81 with hu hw'; injection hw' with hw; subst hu; subst hw
        exact ⟨by omega, by omega⟩
    · rcases h with h0 | ⟨_, h81⟩
      · simp [budQuot8] at h0; exact ⟨by omega, by omega⟩
      · injection h81 with hu hw'; injection hw' with hw; subst hu; subst hw
        exact ⟨by omega, by omega⟩

private theorem envQuot_consts_cases_s8 {c : VName} {ci : VConstant}
    (hc : envQuot.constants c = some ci) :
    (c = vNameEq ∧ ci = ⟨1, vEqType⟩) ∨
    (c = vNameEqRefl ∧ ci = ⟨1, vEqReflType⟩) ∨
    (c = vNameEq.mkRec ∧ ci = ⟨2, vEqDecl.recTypeExpr 0 (vEqDecl.types[0]'(by simp [vEqDecl]))⟩) ∨
    (c = vNameQuot ∧ ci = ⟨1, vQuotType⟩) ∨
    (c = vNameQuotMk ∧ ci = ⟨1, vQuotMkType⟩) ∨
    (c = vNameQuotLift ∧ ci = ⟨2, vQuotLiftType⟩) ∨
    (c = vNameQuotInd ∧ ci = ⟨1, vQuotIndType⟩) := by
  have hEqLook : ∀ k ci', envEq.constants k = some ci' →
      (k = vNameEq ∧ ci' = ⟨1, vEqType⟩) ∨ (k = vNameEqRefl ∧ ci' = ⟨1, vEqReflType⟩) ∨
      (k = vNameEq.mkRec ∧ ci' =
        ⟨2, vEqDecl.recTypeExpr 0 (vEqDecl.types[0]'(by simp [vEqDecl]))⟩) := by
    intro k ci' hk
    by_cases h1 : k = vNameEq
    · subst h1; left; rw [nv_quot_precond.1] at hk; injection hk with h; exact ⟨rfl, h.symm⟩
    by_cases h2 : k = vNameEqRefl
    · subst h2; right; left; rw [nv_quot_precond.2.1] at hk; injection hk with h
      exact ⟨rfl, h.symm⟩
    by_cases h3 : k = vNameEq.mkRec
    · subst h3; right; right
      have hr : envEq.constants vNameEq.mkRec =
          some ⟨2, vEqDecl.recTypeExpr 0 (vEqDecl.types[0]'(by decide))⟩ :=
        (addInduct_const_lookup vEqDecl_wf).2.2 0 (by decide)
      rw [hr] at hk; injection hk with h; exact ⟨rfl, h.symm⟩
    · have hnm : k ∉ vEqDecl.allDeclaredNames := by
        intro hm
        simp only [VInductDecl.allDeclaredNames, vEqDecl, List.map_cons, List.map_nil,
          List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
          List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl
        · exact h1 rfl
        · exact h2 rfl
        · exact h3 rfl
      rw [show envEq = vEqDecl.addInduct VEnv.empty from rfl, addInduct_lookup_old hnm] at hk
      cases hk
  simp only [envQuot, VEnv.addQuot, VEnv.addDefEqList, VEnv.addConstRaw] at hc
  split at hc
  · injection hc with h; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨‹_›, h.symm⟩)))))
  split at hc
  · injection hc with h; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨‹_›, h.symm⟩)))))
  split at hc
  · injection hc with h; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨‹_›, h.symm⟩))))
  split at hc
  · injection hc with h; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨‹_›, h.symm⟩)))
  · rcases hEqLook c ci hc with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))

private theorem envQuot_defeqs_cases_s8 {df : VDefEq} (hd : envQuot.defeqs df) :
    df ∈ vEqDecl.allDefEqs ∨ df = vQuotLiftDefEq ∨ df = vQuotIndDefEq := by
  simp only [envQuot, VEnv.addQuot, VEnv.addDefEqList, VEnv.addConstRaw, List.mem_cons,
    List.not_mem_nil, or_false] at hd
  rcases hd with h1 | rfl | rfl
  · left
    rw [show envEq = vEqDecl.addInduct VEnv.empty from rfl] at h1
    rcases (addInduct_defeqs_iff vEqDecl VEnv.empty df).mp h1 with hE | hMem
    · exact False.elim hE
    · exact hMem
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

private theorem vEqDecl_recType_eq_s8 :
    vEqDecl.recTypeExpr 0 (vEqDecl.types[0]'(by decide)) =
      .forallE (.sort (.param 1))
        (.forallE (.bvar 0)
          (.forallE (.forallE (.bvar 1)
              (.forallE (VExpr.apps (.const vNameEq [.param 1]) [.bvar 2, .bvar 1, .bvar 0])
                (.sort (.param 0))))
            (.forallE (.app (.app (.bvar 0) (.bvar 1))
                (VExpr.apps (.const vNameEqRefl [.param 1]) [.bvar 2, .bvar 1]))
              (.forallE (.bvar 3)
                (.forallE (VExpr.apps (.const vNameEq [.param 1]) [.bvar 4, .bvar 3, .bvar 0])
                  (.app (.app (.bvar 3) (.bvar 1)) (.bvar 0))))))) := by
  simp [vEqDecl, VInductDecl.recTypeExpr, VInductDecl.elimLevel, VInductDecl.motiveTele,
    VInductDecl.motiveBase, VInductDecl.minorTele, VInductDecl.allCtors, VInductDecl.allCtors.go,
    VInductDecl.minorBase, VInductDecl.recFieldsOf, VInductDecl.recFieldsOf.go,
    VInductDecl.shiftRec, VInductDecl.indLvlsInRec, VInductDecl.numParams,
    VLevel.params, VLevel.shift, VExpr.foralls, VExpr.apps, VExpr.bvars, VExpr.liftN,
    VExpr.instL, VLevel.inst]

private theorem zConst8_ok {c : VName} {ci : VConstant} {us : List Nat}
    (hc : envQuot.constants c = some ci) (hlen : us.length = ci.uvars)
    (hok : budQuot8Top.okConst c us) :
    ZFSet.mem (zConst8 c us) (evalZ8 (fun i => us.getD i 0) [] ci.type) := by
  have hneQ : ∀ s1 s2, s1 ≠ s2 → VName.mkStr1 s1 ≠ VName.mkStr1 s2 :=
    fun _ _ h => VName.mkStr1_ne_of_ne h
  rcases envQuot_consts_cases_s8 hc with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · match us, hlen with
    | [u], _ =>
      rw [zConst8_eq]
      simp only [vEqType, evalZ8, VLevel.eval, List.getD_cons_zero]
      refine zPi8_lam_mem fun _ _ => zPi8_lam_mem fun _ _ => zPi8_lam_mem fun _ _ => ?_
      split <;> simp [zSort8, zPS, ZFSet.mem_insert, ZFSet.mem_singleton]
  · match us, hlen with
    | [u], _ =>
      rw [zConst8_eqRefl]
      simp only [vEqReflType, VExpr.apps, List.foldl_cons, List.foldl_nil, evalZ8, VLevel.eval,
        List.getD_cons_zero, List.getD_cons_succ, List.map_cons, List.map_nil]
      have hAll : ∀ (A : ZFSet.{9}) (B : ZFSet.{9} → ZFSet.{9}),
          (∀ x, ZFSet.mem x A → B x = zPT) → zPi8 A B = zPT := fun A B h => by
        unfold zPi8
        rw [ite_eq_left (fun x hx => by
          rw [h x hx]; exact ZFSet.mem_insert.mpr (Or.inr (ZFSet.mem_singleton.mpr rfl))),
          ite_eq_left h]
      have hT : zPi8 (zSort8 u) (fun S => zPi8 S fun a =>
          ZFSet.rawApp (ZFSet.rawApp (ZFSet.rawApp (zConst8 vNameEq [u]) S) a) a) = zPT := by
        apply hAll; intro S hS; apply hAll; intro a ha
        rw [zConst8_eq, ZFSet.rawApp_rawLam hS, ZFSet.rawApp_rawLam ha, ZFSet.rawApp_rawLam ha,
          ite_eq_left rfl]
      rw [hT]; exact ZFSet.mem_singleton.mpr rfl
  · match us, hlen with
    | [uElim, u], _ =>
      rw [zConst8_eqRec, vEqDecl_recType_eq_s8]
      simp only [VExpr.apps, List.foldl_cons, List.foldl_nil, evalZ8, VLevel.eval,
        List.getD_cons_zero, List.getD_cons_succ, List.map_cons, List.map_nil]
      refine zPi8_lam_mem fun S hS => zPi8_lam_mem fun a ha => ?_
      have hEqEv : ∀ b, ZFSet.mem b S →
          ZFSet.rawApp (ZFSet.rawApp (ZFSet.rawApp (zConst8 vNameEq [u]) S) a) b =
            @ite _ (a = b) (Classical.propDecidable _) zPT zPF := fun b hb => by
        rw [zConst8_eq, ZFSet.rawApp_rawLam hS, ZFSet.rawApp_rawLam ha, ZFSet.rawApp_rawLam hb]
      have hReflZ : ZFSet.rawApp (ZFSet.rawApp (zConst8 vNameEqRefl [u]) S) a = ZFSet.empty := by
        rw [zConst8_eqRefl, zfset_rawApp_empty_s8, zfset_rawApp_empty_s8]
      have hMTyEq : zPi8 S (fun b => zPi8 (@ite _ (a = b) (Classical.propDecidable _) zPT zPF)
          fun _ => zSort8 uElim) =
          zPi8 S (fun b => zPi8 (ZFSet.rawApp (ZFSet.rawApp (ZFSet.rawApp
            (zConst8 vNameEq [u]) S) a) b) fun _ => zSort8 uElim) :=
        zPi8_congr rfl fun b hb => zPi8_congr (hEqEv b hb).symm fun _ _ => rfl
      rw [hMTyEq]
      refine zPi8_lam_mem fun m _ => ?_
      rw [hReflZ]
      refine zPi8_lam_mem fun h hh => zPi8_lam_mem fun b hb => ?_
      rw [← hEqEv b hb]
      refine zPi8_lam_mem fun p hp => ?_
      rw [hEqEv b hb] at hp
      by_cases hab : a = b
      · subst hab; rw [ite_eq_left rfl] at hp
        rw [ZFSet.mem_singleton.mp hp]; exact hh
      · rw [ite_eq_right hab] at hp; exact False.elim (ZFSet.not_mem_empty _ hp)
  · match us, hlen with
    | [u], _ =>
      have hu : u ≤ 8 := by
        rcases hok with h | ⟨_, h8⟩ | ⟨he, _⟩ | ⟨he, _⟩
        · simp [budQuot8] at h; omega
        · injection h8 with hu'; subst hu'; omega
        · exact False.elim (VName.mkStr1_ne_mkStr2 "Quot" "Quot" "mk" he)
        · exact False.elim (VName.mkStr1_ne_mkStr2 "Quot" "Quot" "lift" he)
      rw [zConst8_quot]
      simp only [vQuotType, vQuotRelTy, evalZ8, VLevel.eval, List.getD_cons_zero]
      refine zPi8_lam_mem fun S hS => zPi8_lam_mem fun _ _ => ?_
      have hmx : Nat.max 1 u = Nat.max u 1 := Nat.max_comm 1 u
      simpa [zSort8, hmx] using zQSet8_mem_zSort8 hu hS
  · match us, hlen with
    | [u], _ =>
      rw [zConst8_quotMk]
      simp only [vQuotMkType, vQuotRelTy, VExpr.apps, List.foldl_cons, List.foldl_nil, evalZ8,
        VLevel.eval, List.getD_cons_zero, List.getD_cons_succ, List.map_cons, List.map_nil]
      refine zPi8_lam_mem fun S hS => zPi8_lam_mem fun r hr => zPi8_lam_mem fun a ha => ?_
      have hr' : ZFSet.mem r (zPi8 S fun _ => zPi8 S fun _ => zPS) := by simpa [zSort8] using hr
      rw [zConst8_quot, ZFSet.rawApp_rawLam hS, ZFSet.rawApp_rawLam hr']
      exact ZFSet.mem_image.mpr ⟨a, ha, rfl⟩
  · match us, hlen with
    | [u, w], _ =>
      simp only [vQuotLiftType, vQuotRelTy, vQuotLiftSanity, VExpr.apps, List.foldl_cons,
        List.foldl_nil, evalZ8, VLevel.eval, List.getD_cons_zero, List.getD_cons_succ,
        List.map_cons, List.map_nil]
      have hBody : ∀ S r B f, ZFSet.mem S (zSort8 u) →
          ZFSet.mem r (zPi8 S fun _ => zPi8 S fun _ => zPS) →
          ZFSet.mem B (zSort8 w) → ZFSet.mem f (zPi8 S fun _ => B) →
          ZFSet.rawApp (ZFSet.rawApp (zConst8 vNameQuot [u]) S) r = zQSet8 S r ∧
          (zPi8 S fun a => zPi8 S fun b => zPi8 (ZFSet.rawApp (ZFSet.rawApp r a) b) fun _ =>
            ZFSet.rawApp (ZFSet.rawApp (ZFSet.rawApp (zConst8 vNameEq [w]) B)
              (ZFSet.rawApp f a)) (ZFSet.rawApp f b)) =
          (zPi8 S fun a => zPi8 S fun b => zPi8 (ZFSet.rawApp (ZFSet.rawApp r a) b) fun _ =>
            @ite _ (ZFSet.rawApp f a = ZFSet.rawApp f b) (Classical.propDecidable _) zPT zPF) := by
        intro S r B f hS hr hB hf
        refine ⟨?_, zPi8_congr rfl fun a ha => zPi8_congr rfl fun b hb =>
          zPi8_congr rfl fun _ _ => ?_⟩
        · rw [zConst8_quot, ZFSet.rawApp_rawLam hS, ZFSet.rawApp_rawLam hr]
        · rw [zConst8_eq, ZFSet.rawApp_rawLam hB, ZFSet.rawApp_rawLam (zPi8_app_mem hf ha),
            ZFSet.rawApp_rawLam (zPi8_app_mem hf hb)]
      by_cases h81 : [u, w] = [8, 1]
      · injection h81 with hu hw'; injection hw' with hw; subst hu; subst hw
        rw [zConst8_quotLift_81]; unfold gAltLift8
        have hS8 : zSort8 8 = u8_8 := by simp [zSort8, boundedU8]
        have hS1 : zSort8 1 = u8_1 := by simp [zSort8, boundedU8]
        rw [hS8, hS1]
        refine zPi8_lam_mem fun S hS => zPi8_lam_mem fun r hr =>
          zPi8_lam_mem fun B hB => zPi8_lam_mem fun f hf => ?_
        have hr' : ZFSet.mem r (zPi8 S fun _ => zPi8 S fun _ => zPS) := by simpa [zSort8] using hr
        obtain ⟨hQ, hSan⟩ := hBody S r B f (hS8 ▸ hS) hr' (hS1 ▸ hB) hf
        rw [hSan, hQ]
        refine zPi8_lam_mem fun _ _ => zPi8_lam_mem fun q hq => ?_
        by_cases hBP : B = zPS
        · subst hBP; rw [ite_eq_left rfl]; exact ZFSet.mem_insert.mpr (Or.inl rfl)
        · rw [ite_eq_right hBP]
          obtain ⟨a, ha, rfl⟩ := ZFSet.mem_image.mp hq
          have hne : ∃ x, ZFSet.mem x (zQClass8 S r a) := ⟨a, ZFSet.mem_sep.mpr ⟨ha, .refl ha⟩⟩
          have hch : ZFSet.mem (zChoose8 (zQClass8 S r a)) S := by
            have h1 := Classical.choose_spec hne
            have h2 : zChoose8 (zQClass8 S r a) = Classical.choose hne := dite_eq_left hne
            rw [h2]; exact (ZFSet.mem_sep.mp h1).1
          exact zPi8_app_mem hf hch
      · rw [zConst8_quotLift_ne h81]
        refine zPi8_lam_mem fun S hS => zPi8_lam_mem fun r hr =>
          zPi8_lam_mem fun B hB => zPi8_lam_mem fun f hf => ?_
        have hr' : ZFSet.mem r (zPi8 S fun _ => zPi8 S fun _ => zPS) := by simpa [zSort8] using hr
        obtain ⟨hQ, hSan⟩ := hBody S r B f hS hr' hB hf
        rw [hSan, hQ]
        refine zPi8_lam_mem fun _ _ => zPi8_lam_mem fun q hq => ?_
        obtain ⟨a, ha, rfl⟩ := ZFSet.mem_image.mp hq
        have hne : ∃ x, ZFSet.mem x (zQClass8 S r a) := ⟨a, ZFSet.mem_sep.mpr ⟨ha, .refl ha⟩⟩
        have hch : ZFSet.mem (zChoose8 (zQClass8 S r a)) S := by
          have h1 := Classical.choose_spec hne
          have h2 : zChoose8 (zQClass8 S r a) = Classical.choose hne := dite_eq_left hne
          rw [h2]; exact (ZFSet.mem_sep.mp h1).1
        exact zPi8_app_mem hf hch
  · match us, hlen with
    | [u], _ =>
      rw [zConst8_quotInd]
      simp only [vQuotIndType, vQuotRelTy, VExpr.apps, List.foldl_cons, List.foldl_nil, evalZ8,
        VLevel.eval, List.getD_cons_zero, List.getD_cons_succ, List.map_cons, List.map_nil]
      have hAll : ∀ (A : ZFSet.{9}) (B : ZFSet.{9} → ZFSet.{9}),
          (∀ x, ZFSet.mem x A → B x = zPT) → zPi8 A B = zPT := fun A B h => by
        unfold zPi8
        rw [ite_eq_left (fun x hx => by
          rw [h x hx]; exact ZFSet.mem_insert.mpr (Or.inr (ZFSet.mem_singleton.mpr rfl))),
          ite_eq_left h]
      have hIndT : zPi8 (zSort8 u) (fun S =>
          zPi8 (zPi8 S fun _ => zPi8 S fun _ => zSort8 0) fun r =>
            zPi8 (zPi8 (ZFSet.rawApp (ZFSet.rawApp (zConst8 vNameQuot [u]) S) r) fun _ => zSort8 0)
              fun β =>
              zPi8 (zPi8 S fun a => ZFSet.rawApp β
                (ZFSet.rawApp (ZFSet.rawApp (ZFSet.rawApp (zConst8 vNameQuotMk [u]) S) r) a))
                fun _ =>
                zPi8 (ZFSet.rawApp (ZFSet.rawApp (zConst8 vNameQuot [u]) S) r) fun q =>
                  ZFSet.rawApp β q) = zPT := by
        apply hAll; intro S hS; apply hAll; intro r hr; apply hAll; intro β hβ
        apply hAll; intro h hh; apply hAll; intro q hq
        have hr' : ZFSet.mem r (zPi8 S fun _ => zPi8 S fun _ => zPS) := by simpa [zSort8] using hr
        have hQ : ZFSet.rawApp (ZFSet.rawApp (zConst8 vNameQuot [u]) S) r = zQSet8 S r := by
          rw [zConst8_quot, ZFSet.rawApp_rawLam hS, ZFSet.rawApp_rawLam hr']
        rw [hQ] at hq; obtain ⟨a, ha, rfl⟩ := ZFSet.mem_image.mp hq
        have hMk : ZFSet.rawApp (ZFSet.rawApp (ZFSet.rawApp (zConst8 vNameQuotMk [u]) S) r) a =
            zQClass8 S r a := by
          rw [zConst8_quotMk, ZFSet.rawApp_rawLam hS, ZFSet.rawApp_rawLam hr',
            ZFSet.rawApp_rawLam ha]
        have hha := zPi8_app_mem hh ha; rw [hMk] at hha
        have hβq : ZFSet.mem (ZFSet.rawApp β (zQClass8 S r a)) zPS := by
          simpa [zSort8] using zPi8_app_mem hβ (hQ.symm ▸ ZFSet.mem_image.mpr ⟨a, ha, rfl⟩)
        exact (zProp_irrel_s8 hβq hha).1
      rw [hIndT]; exact ZFSet.mem_singleton.mpr rfl

private theorem vEqDecl_defeqs_simp_s8 :
    let dfI := vEqDecl.mkIotaDefEq 0 0 (vEqDecl.types[0]'(by decide))
      ((vEqDecl.types[0]'(by decide)).ctors[0]'(by decide))
    let teleI : List VExpr :=
      [.sort (.param 1), .bvar 0,
       .forallE (.bvar 1) (.forallE (VExpr.apps (.const vNameEq [.param 1])
         [.bvar 2, .bvar 1, .bvar 0]) (.sort (.param 0))),
       .app (.app (.bvar 0) (.bvar 1)) (VExpr.apps (.const vNameEqRefl [.param 1])
         [.bvar 2, .bvar 1])]
    let teleK : List VExpr :=
      teleI ++ [VExpr.apps (.const vNameEq [.param 1]) [.bvar 3, .bvar 2, .bvar 2]]
    let dfK : VDefEq :=
      ⟨2, VExpr.lams teleK (VExpr.apps (.const vNameEq.mkRec [.param 0, .param 1])
          [.bvar 4, .bvar 3, .bvar 2, .bvar 1, .bvar 3, .bvar 0]),
        VExpr.lams teleK (.bvar 1),
        VExpr.foralls teleK (.app (.app (.bvar 2) (.bvar 3)) (.bvar 0))⟩
    vEqDecl.allDefEqs = [dfI, dfK] ∧
    dfI.lhs = VExpr.lams teleI (VExpr.apps (.const vNameEq.mkRec [.param 0, .param 1])
      [.bvar 3, .bvar 2, .bvar 1, .bvar 0, .bvar 2,
       VExpr.apps (.const vNameEqRefl [.param 1]) [.bvar 3, .bvar 2]]) ∧
    dfI.rhs = VExpr.lams teleI (.bvar 0) ∧
    dfI.type = VExpr.foralls teleI (.app (.app (.bvar 1) (.bvar 2))
      (VExpr.apps (.const vNameEqRefl [.param 1]) [.bvar 3, .bvar 2])) ∧
    vEqDecl.kDefEq? = some dfK := by
  intro dfI teleI teleK dfK
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp [dfI, dfK, teleI, teleK, vEqDecl, VInductDecl.allDefEqs, VInductDecl.iotaDefEqs,
      VInductDecl.iotaDefEqs.go, VInductDecl.unitEqDefEq?, VInductDecl.isUnitStruct,
      VInductDecl.structEtaDefEq?, VInductDecl.isNonRecStruct, VInductDecl.isRec,
      VInductDecl.projRedDefEqs, VInductDecl.kDefEq?, VInductDecl.mkIotaDefEq,
      VInductDecl.elimLevel, VInductDecl.recUvars,
      VInductDecl.motiveTele, VInductDecl.motiveBase, VInductDecl.minorTele,
      VInductDecl.allCtors, VInductDecl.allCtors.go, VInductDecl.minorBase,
      VInductDecl.recFieldsOf, VInductDecl.recFieldsOf.go,
      VInductDecl.shiftRec, VInductDecl.indLvlsInRec,
      VInductDecl.numParams, VExpr.foralls, VExpr.lams, VExpr.apps,
      VExpr.bvars, VExpr.liftN, VExpr.instL, VLevel.params, VLevel.shift, VLevel.inst]; try rfl)

private theorem zDefEq8_eq_ok {df : VDefEq} {us : List Nat}
    (hEqDF : df ∈ vEqDecl.allDefEqs) (hlen : us.length = df.uvars)
    (hok : budQuot8Top.okDefEq df us) :
    evalZ8 (fun i => us.getD i 0) [] df.lhs = evalZ8 (fun i => us.getD i 0) [] df.rhs ∧
    ZFSet.mem (evalZ8 (fun i => us.getD i 0) [] df.lhs)
      (evalZ8 (fun i => us.getD i 0) [] df.type) := by
  obtain ⟨hAllEq, hILhs, hIRhs, hITy, hKEq⟩ := vEqDecl_defeqs_simp_s8
  let dfI := vEqDecl.mkIotaDefEq 0 0 (vEqDecl.types[0]'(by decide))
    ((vEqDecl.types[0]'(by decide)).ctors[0]'(by decide))
  let teleI : List VExpr :=
    [.sort (.param 1), .bvar 0,
     .forallE (.bvar 1) (.forallE (VExpr.apps (.const vNameEq [.param 1])
       [.bvar 2, .bvar 1, .bvar 0]) (.sort (.param 0))),
     .app (.app (.bvar 0) (.bvar 1)) (VExpr.apps (.const vNameEqRefl [.param 1])
       [.bvar 2, .bvar 1])]
  let teleK : List VExpr :=
    teleI ++ [VExpr.apps (.const vNameEq [.param 1]) [.bvar 3, .bvar 2, .bvar 2]]
  let dfK : VDefEq :=
    ⟨2, VExpr.lams teleK (VExpr.apps (.const vNameEq.mkRec [.param 0, .param 1])
        [.bvar 4, .bvar 3, .bvar 2, .bvar 1, .bvar 3, .bvar 0]),
      VExpr.lams teleK (.bvar 1),
      VExpr.foralls teleK (.app (.app (.bvar 2) (.bvar 3)) (.bvar 0))⟩
  have hEqMem : df = dfI ∨ df = dfK := by
    rw [hAllEq] at hEqDF; simpa [dfI, dfK, teleI, teleK] using hEqDF
  have hbudEq : budEq8.okDefEq df us := by
    rcases hok with h | ⟨heq, _⟩
    · have hneL : df ≠ vQuotLiftDefEq := fun h1 => by
        have h2 := congrArg VDefEq.lhs h1
        rcases hEqMem with rfl | rfl
        · rw [hILhs] at h2; simp [vQuotLiftDefEq, VExpr.lams] at h2
        · simp [dfK, teleK, teleI, vQuotLiftDefEq, VExpr.lams] at h2
      have hneI : df ≠ vQuotIndDefEq := fun h1 => by
        have h2 := congrArg VDefEq.uvars h1
        rcases hEqMem with rfl | rfl
        · simp [dfI, VInductDecl.mkIotaDefEq, VInductDecl.recUvars, vEqDecl, vQuotIndDefEq] at h2
        · simp [dfK, vQuotIndDefEq] at h2
      simpa [budQuot8, hneL, hneI] using h
    · have h2 := congrArg VDefEq.lhs heq
      rcases hEqMem with rfl | rfl
      · rw [hILhs] at h2; simp [vQuotLiftDefEq, VExpr.lams] at h2
      · simp [dfK, teleK, teleI, vQuotLiftDefEq, VExpr.lams] at h2
  have hUsOk : ∃ uElim u, us = [uElim, u] ∧ u ≤ 6 ∧ uElim ≤ 8 := by
    have hIn : df ∈ vEqDecl.iotaDefEqs ∨ df ∈ vEqDecl.kDefEq?.toList := by
      rcases hEqMem with rfl | rfl
      · exact Or.inl (mkIotaDefEq_mem_iotaDefEqs (decl := vEqDecl) (d := 0) (ci := 0)
          (by decide) (by decide))
      · rw [hKEq]; exact Or.inr List.mem_cons_self
    dsimp only [budEq8, addInductBudget] at hbudEq
    rw [ite_eq_left hIn] at hbudEq
    have hUv2 : df.uvars = 2 := by
      rcases hEqMem with rfl | rfl
      · simp [dfI, VInductDecl.mkIotaDefEq, VInductDecl.recUvars, vEqDecl]
      · rfl
    rw [hUv2] at hlen
    match us, hlen with
    | [uElim, u], _ =>
      simp only [okLe6, usIndOfRec, elimUnivOfRec, vEqDecl, List.drop_succ_cons,
        List.drop_zero] at hbudEq
      exact ⟨uElim, u, rfl, hbudEq.1 u List.mem_cons_self, hbudEq.2⟩
  obtain ⟨uElim, u, rfl, hu6, huE8⟩ := hUsOk
  have huNe8 : zSort8 u ≠ u8_8 :=
    zSort8_ne_u8_8_of_mem (k := u + 1) (by omega) (zSort8_succ_mem (by omega))
  have hEqEv : ∀ S a b, ZFSet.mem S (zSort8 u) → ZFSet.mem a S → ZFSet.mem b S →
      ZFSet.rawApp (ZFSet.rawApp (ZFSet.rawApp (zConst8 vNameEq [u]) S) a) b =
        @ite _ (a = b) (Classical.propDecidable _) zPT zPF := fun S a b hS ha hb => by
    rw [zConst8_eq, ZFSet.rawApp_rawLam hS, ZFSet.rawApp_rawLam ha, ZFSet.rawApp_rawLam hb]
  have hRecEv : ∀ S a m h b p, ZFSet.mem S (zSort8 u) → ZFSet.mem a S →
      ZFSet.mem m (zPi8 S fun b => zPi8 (@ite _ (a = b) (Classical.propDecidable _) zPT zPF)
        fun _ => zSort8 uElim) →
      ZFSet.mem h (ZFSet.rawApp (ZFSet.rawApp m a) ZFSet.empty) →
      ZFSet.mem b S → ZFSet.mem p (@ite _ (a = b) (Classical.propDecidable _) zPT zPF) →
      ZFSet.rawApp (ZFSet.rawApp (ZFSet.rawApp (ZFSet.rawApp (ZFSet.rawApp (ZFSet.rawApp
        (zConst8 vNameEq.mkRec [uElim, u]) S) a) m) h) b) p = h := by
    intro S a m h b p hS ha hm hh hb hp
    rw [zConst8_eqRec, ZFSet.rawApp_rawLam hS, ZFSet.rawApp_rawLam ha, ZFSet.rawApp_rawLam hm,
      ZFSet.rawApp_rawLam hh, ZFSet.rawApp_rawLam hb, ZFSet.rawApp_rawLam hp]
  have hEq1 : ∀ S, ZFSet.mem S (zSort8 u) → S ≠ u8_8 := fun S hS =>
    zSort8_ne_u8_8_of_mem (by omega) hS
  have hEqR : zConst8 vNameEqRefl [u] = ZFSet.empty := zConst8_eqRefl u
  rcases hEqMem with rfl | rfl
  · rw [hILhs, hIRhs, hITy]
    have hLR_I : evalZ8 (fun i => [uElim, u].getD i 0) []
        (VExpr.lams teleI (VExpr.apps (.const vNameEq.mkRec [.param 0, .param 1])
          [.bvar 3, .bvar 2, .bvar 1, .bvar 0, .bvar 2,
            VExpr.apps (.const vNameEqRefl [.param 1]) [.bvar 3, .bvar 2]])) =
        evalZ8 (fun i => [uElim, u].getD i 0) [] (VExpr.lams teleI (.bvar 0)) := by
      dsimp only [teleI, VExpr.lams, List.foldr_cons, List.foldr_nil]
      rw [evalZ8_lam_of_ne (by simpa [evalZ8, VLevel.eval] using huNe8),
        evalZ8_lam_of_ne (by simpa [evalZ8, VLevel.eval] using huNe8)]
      simp only [VExpr.apps, List.foldl_cons, List.foldl_nil, evalZ8, VLevel.eval,
        List.getD_cons_zero, List.getD_cons_succ, List.map_cons, List.map_nil]
      apply ZFSet.ext; intro p; simp only [ZFSet.mem_rawLam]
      constructor <;> rintro ⟨S, hS, z, hz, rfl⟩ <;> refine ⟨S, hS, z, ?_, rfl⟩
      all_goals
        rw [zLam8_of_ne (hEq1 S hS), ZFSet.mem_rawLam] at hz ⊢
        obtain ⟨a, ha, z1, hz1, rfl⟩ := hz; refine ⟨a, ha, z1, ?_, rfl⟩
        rw [zLam8_of_ne (zPi8_ne_u8_8 _ _), ZFSet.mem_rawLam] at hz1 ⊢
        obtain ⟨m, hm, z2, hz2, rfl⟩ := hz1; refine ⟨m, hm, z2, ?_, rfl⟩
        have hm' : ZFSet.mem m (zPi8 S fun b => zPi8 (@ite _ (a = b) (Classical.propDecidable _)
            zPT zPF) fun _ => zSort8 uElim) := by
          rwa [← zPi8_congr rfl fun b hb => zPi8_congr (hEqEv S a b hS ha hb) fun _ _ => rfl]
        have hma := zPi8_app_mem hm' ha
        have hmaE : ZFSet.rawApp (ZFSet.rawApp m a) ZFSet.empty ≠ u8_8 :=
          zSort8_ne_u8_8_of_mem huE8
            (zPi8_app_mem hma (by rw [ite_eq_left rfl]; exact ZFSet.mem_singleton.mpr rfl))
        rw [hEqR, zfset_rawApp_empty_s8, zfset_rawApp_empty_s8] at hz2 ⊢
        rw [zLam8_of_ne hmaE, ZFSet.mem_rawLam] at hz2 ⊢
        obtain ⟨h, hh, z3, hz3, rfl⟩ := hz2; refine ⟨h, hh, z3, ?_, rfl⟩
        have he := hRecEv S a m h a ZFSet.empty hS ha hm' hh ha
          (by rw [ite_eq_left rfl]; exact ZFSet.mem_singleton.mpr rfl)
        first | (rw [he] at hz3; exact hz3) | (rw [he]; exact hz3)
    refine ⟨hLR_I, ?_⟩; rw [hLR_I]
    dsimp only [teleI, VExpr.lams, VExpr.foralls, List.foldr_cons, List.foldr_nil]
    rw [evalZ8_lam_of_ne (by simpa [evalZ8, VLevel.eval] using huNe8)]
    simp only [VExpr.apps, List.foldl_cons, List.foldl_nil, evalZ8, VLevel.eval,
      List.getD_cons_zero, List.getD_cons_succ, List.map_cons, List.map_nil]
    refine zPi8_lam_mem fun S hS => ?_; rw [zLam8_of_ne (hEq1 S hS)]
    refine zPi8_lam_mem fun a ha => ?_; rw [zLam8_of_ne (zPi8_ne_u8_8 _ _)]
    refine zPi8_lam_mem fun m hm => ?_
    have hm' : ZFSet.mem m (zPi8 S fun b => zPi8 (@ite _ (a = b) (Classical.propDecidable _)
        zPT zPF) fun _ => zSort8 uElim) := by
      rwa [← zPi8_congr rfl fun b hb => zPi8_congr (hEqEv S a b hS ha hb) fun _ _ => rfl]
    have hma := zPi8_app_mem hm' ha
    have hmaE : ZFSet.rawApp (ZFSet.rawApp m a) ZFSet.empty ≠ u8_8 :=
      zSort8_ne_u8_8_of_mem huE8
        (zPi8_app_mem hma (by rw [ite_eq_left rfl]; exact ZFSet.mem_singleton.mpr rfl))
    rw [hEqR, zfset_rawApp_empty_s8, zfset_rawApp_empty_s8, zLam8_of_ne hmaE]
    exact zPi8_lam_mem fun h hh => hh
  · have hPropNe8 : zPT ≠ u8_8 := fun h => by
      have hG8 := u8_groth_s8 8 (by decide) (Nat.le_refl 8)
      have h1 : ZFSet.mem zPT u8_8 := hG8.2.2.1 _ _ hG8.2.1 hG8.2.1
      rw [← h] at h1; exact zPF_ne_zPT_s8 (ZFSet.mem_singleton.mp h1).symm
    have hLR_K : evalZ8 (fun i => [uElim, u].getD i 0) [] dfK.lhs =
        evalZ8 (fun i => [uElim, u].getD i 0) [] dfK.rhs := by
      simp only [dfK, teleK, teleI, List.cons_append, List.nil_append, VExpr.lams, List.foldr_cons,
        List.foldr_nil]
      rw [evalZ8_lam_of_ne (by simpa [evalZ8, VLevel.eval] using huNe8),
        evalZ8_lam_of_ne (by simpa [evalZ8, VLevel.eval] using huNe8)]
      simp only [VExpr.apps, List.foldl_cons, List.foldl_nil, evalZ8, VLevel.eval,
        List.getD_cons_zero, List.getD_cons_succ, List.map_cons, List.map_nil]
      apply ZFSet.ext; intro p0; simp only [ZFSet.mem_rawLam]
      constructor <;> rintro ⟨S, hS, z, hz, rfl⟩ <;> refine ⟨S, hS, z, ?_, rfl⟩
      all_goals
        rw [zLam8_of_ne (hEq1 S hS), ZFSet.mem_rawLam] at hz ⊢
        obtain ⟨a, ha, z1, hz1, rfl⟩ := hz; refine ⟨a, ha, z1, ?_, rfl⟩
        rw [zLam8_of_ne (zPi8_ne_u8_8 _ _), ZFSet.mem_rawLam] at hz1 ⊢
        obtain ⟨m, hm, z2, hz2, rfl⟩ := hz1; refine ⟨m, hm, z2, ?_, rfl⟩
        have hm' : ZFSet.mem m (zPi8 S fun b => zPi8 (@ite _ (a = b) (Classical.propDecidable _)
            zPT zPF) fun _ => zSort8 uElim) := by
          rwa [← zPi8_congr rfl fun b hb => zPi8_congr (hEqEv S a b hS ha hb) fun _ _ => rfl]
        have hma := zPi8_app_mem hm' ha
        have hmaE : ZFSet.rawApp (ZFSet.rawApp m a) ZFSet.empty ≠ u8_8 :=
          zSort8_ne_u8_8_of_mem huE8
            (zPi8_app_mem hma (by rw [ite_eq_left rfl]; exact ZFSet.mem_singleton.mpr rfl))
        rw [hEqR, zfset_rawApp_empty_s8, zfset_rawApp_empty_s8] at hz2 ⊢
        rw [zLam8_of_ne hmaE, ZFSet.mem_rawLam] at hz2 ⊢
        obtain ⟨h, hh, z3, hz3, rfl⟩ := hz2; refine ⟨h, hh, z3, ?_, rfl⟩
        have hEqAA : ZFSet.rawApp (ZFSet.rawApp (ZFSet.rawApp (zConst8 vNameEq [u]) S) a) a = zPT :=
          by rw [hEqEv S a a hS ha ha, ite_eq_left rfl]
        rw [hEqAA, zLam8_of_ne hPropNe8, ZFSet.mem_rawLam] at hz3 ⊢
        obtain ⟨q, hq, z4, hz4, rfl⟩ := hz3; refine ⟨q, hq, z4, ?_, rfl⟩
        have he := hRecEv S a m h a q hS ha hm' hh ha (by rw [ite_eq_left rfl]; exact hq)
        first | (rw [he] at hz4; exact hz4) | (rw [he]; exact hz4)
    refine ⟨hLR_K, ?_⟩; rw [hLR_K]
    simp only [dfK, teleK, teleI, List.cons_append, List.nil_append, VExpr.lams, VExpr.foralls,
      List.foldr_cons, List.foldr_nil]
    rw [evalZ8_lam_of_ne (by simpa [evalZ8, VLevel.eval] using huNe8)]
    simp only [VExpr.apps, List.foldl_cons, List.foldl_nil, evalZ8, VLevel.eval,
      List.getD_cons_zero, List.getD_cons_succ, List.map_cons, List.map_nil]
    refine zPi8_lam_mem fun S hS => ?_; rw [zLam8_of_ne (hEq1 S hS)]
    refine zPi8_lam_mem fun a ha => ?_; rw [zLam8_of_ne (zPi8_ne_u8_8 _ _)]
    refine zPi8_lam_mem fun m hm => ?_
    have hm' : ZFSet.mem m (zPi8 S fun b => zPi8 (@ite _ (a = b) (Classical.propDecidable _)
        zPT zPF) fun _ => zSort8 uElim) := by
      rwa [← zPi8_congr rfl fun b hb => zPi8_congr (hEqEv S a b hS ha hb) fun _ _ => rfl]
    have hma := zPi8_app_mem hm' ha
    have hmaE : ZFSet.rawApp (ZFSet.rawApp m a) ZFSet.empty ≠ u8_8 :=
      zSort8_ne_u8_8_of_mem huE8
        (zPi8_app_mem hma (by rw [ite_eq_left rfl]; exact ZFSet.mem_singleton.mpr rfl))
    rw [hEqR, zfset_rawApp_empty_s8, zfset_rawApp_empty_s8, zLam8_of_ne hmaE]
    refine zPi8_lam_mem fun h hh => ?_
    have hEqAA : ZFSet.rawApp (ZFSet.rawApp (ZFSet.rawApp (zConst8 vNameEq [u]) S) a) a = zPT :=
      by rw [hEqEv S a a hS ha ha, ite_eq_left rfl]
    rw [hEqAA, zLam8_of_ne hPropNe8]
    exact zPi8_lam_mem fun q hq => by rw [ZFSet.mem_singleton.mp hq]; exact hh

private theorem zDefEq8_quotLift_ok {us : List Nat} (hlen : us.length = vQuotLiftDefEq.uvars)
    (hok : budQuot8Top.okDefEq vQuotLiftDefEq us) :
    evalZ8 (fun i => us.getD i 0) [] vQuotLiftDefEq.lhs =
      evalZ8 (fun i => us.getD i 0) [] vQuotLiftDefEq.rhs ∧
    ZFSet.mem (evalZ8 (fun i => us.getD i 0) [] vQuotLiftDefEq.lhs)
      (evalZ8 (fun i => us.getD i 0) [] vQuotLiftDefEq.type) := by
  match us, hlen with
  | [u, w], _ =>
    rcases hok with h6 | ⟨_, h81⟩
    · simp only [budQuot8, true_or, ↓reduceIte] at h6
      have hu6 : u ≤ 6 := h6 u List.mem_cons_self
      have hw6 : w ≤ 6 := h6 w (List.mem_cons_of_mem _ List.mem_cons_self)
      have hne81 : [u, w] ≠ [8, 1] := fun h => by injection h with hu'; omega
      have huNe8 : zSort8 u ≠ u8_8 :=
        zSort8_ne_u8_8_of_mem (k := u + 1) (by omega) (zSort8_succ_mem (by omega))
      have hwNe8 : zSort8 w ≠ u8_8 :=
        zSort8_ne_u8_8_of_mem (k := w + 1) (by omega) (zSort8_succ_mem (by omega))
      suffices hLR : evalZ8 (fun i => [u, w].getD i 0) [] vQuotLiftDefEq.lhs =
          evalZ8 (fun i => [u, w].getD i 0) [] vQuotLiftDefEq.rhs by
        refine ⟨hLR, ?_⟩; rw [hLR]
        dsimp only [vQuotLiftDefEq, VExpr.lams, VExpr.foralls, List.foldr_cons, List.foldr_nil]
        rw [evalZ8_lam_of_ne (by simpa [evalZ8, VLevel.eval] using huNe8)]
        simp only [vQuotRelTy, vQuotLiftSanity, VExpr.apps, List.foldl_cons, List.foldl_nil,
          evalZ8, VLevel.eval, List.getD_cons_zero, List.getD_cons_succ, List.map_cons,
          List.map_nil]
        refine zPi8_lam_mem fun S hS => ?_; rw [zLam8_of_ne (zPi8_ne_u8_8 _ _)]
        refine zPi8_lam_mem fun _ _ => ?_; rw [zLam8_of_ne hwNe8]
        refine zPi8_lam_mem fun _ _ => ?_; rw [zLam8_of_ne (zPi8_ne_u8_8 _ _)]
        refine zPi8_lam_mem fun f hf => ?_; rw [zLam8_of_ne (zPi8_ne_u8_8 _ _)]
        refine zPi8_lam_mem fun _ _ => ?_
        rw [zLam8_of_ne (zSort8_ne_u8_8_of_mem (by omega) hS)]
        exact zPi8_lam_mem fun a ha => zPi8_app_mem hf ha
      dsimp only [vQuotLiftDefEq, VExpr.lams, List.foldr_cons, List.foldr_nil]
      rw [evalZ8_lam_of_ne (by simpa [evalZ8, VLevel.eval] using huNe8),
        evalZ8_lam_of_ne (by simpa [evalZ8, VLevel.eval] using huNe8)]
      simp only [vQuotRelTy, vQuotLiftSanity, VExpr.apps, List.foldl_cons, List.foldl_nil,
        evalZ8, VLevel.eval, List.getD_cons_zero, List.getD_cons_succ, List.map_cons,
        List.map_nil]
      apply ZFSet.ext; intro p; simp only [ZFSet.mem_rawLam]
      constructor <;> rintro ⟨S, hS, z, hz, rfl⟩ <;> refine ⟨S, hS, z, ?_, rfl⟩
      all_goals
        rw [zLam8_of_ne (zPi8_ne_u8_8 _ _), ZFSet.mem_rawLam] at hz ⊢
        obtain ⟨r, hr, z1, hz1, rfl⟩ := hz; refine ⟨r, hr, z1, ?_, rfl⟩
        rw [zLam8_of_ne hwNe8, ZFSet.mem_rawLam] at hz1 ⊢
        obtain ⟨B, hB, z2, hz2, rfl⟩ := hz1; refine ⟨B, hB, z2, ?_, rfl⟩
        rw [zLam8_of_ne (zPi8_ne_u8_8 _ _), ZFSet.mem_rawLam] at hz2 ⊢
        obtain ⟨f, hf, z3, hz3, rfl⟩ := hz2; refine ⟨f, hf, z3, ?_, rfl⟩
        rw [zLam8_of_ne (zPi8_ne_u8_8 _ _), ZFSet.mem_rawLam] at hz3 ⊢
        obtain ⟨h, hh, z4, hz4, rfl⟩ := hz3; refine ⟨h, hh, z4, ?_, rfl⟩
        rw [zLam8_of_ne (zSort8_ne_u8_8_of_mem (by omega) hS), ZFSet.mem_rawLam] at hz4 ⊢
        obtain ⟨a, ha, z5, hz5, rfl⟩ := hz4; refine ⟨a, ha, z5, ?_, rfl⟩
        have hr' : ZFSet.mem r (zPi8 S fun _ => zPi8 S fun _ => zPS) := by simpa [zSort8] using hr
        have hMk : ZFSet.rawApp (ZFSet.rawApp (ZFSet.rawApp (zConst8 vNameQuotMk [u]) S) r) a =
            zQClass8 S r a := by
          rw [zConst8_quotMk, ZFSet.rawApp_rawLam hS, ZFSet.rawApp_rawLam hr',
            ZFSet.rawApp_rawLam ha]
        have hSanEq : (zPi8 S fun a => zPi8 S fun b => zPi8 (ZFSet.rawApp (ZFSet.rawApp r a) b)
            fun _ => ZFSet.rawApp (ZFSet.rawApp (ZFSet.rawApp (zConst8 vNameEq [w]) B)
              (ZFSet.rawApp f a)) (ZFSet.rawApp f b)) =
            (zPi8 S fun a => zPi8 S fun b => zPi8 (ZFSet.rawApp (ZFSet.rawApp r a) b) fun _ =>
              @ite _ (ZFSet.rawApp f a = ZFSet.rawApp f b) (Classical.propDecidable _) zPT zPF) :=
          zPi8_congr rfl fun x hx => zPi8_congr rfl fun y hy => zPi8_congr rfl fun _ _ => by
            rw [zConst8_eq, ZFSet.rawApp_rawLam hB, ZFSet.rawApp_rawLam (zPi8_app_mem hf hx),
              ZFSet.rawApp_rawLam (zPi8_app_mem hf hy)]
        have hh' : ZFSet.mem h (zPi8 S fun a => zPi8 S fun b =>
            zPi8 (ZFSet.rawApp (ZFSet.rawApp r a) b) fun _ =>
              @ite _ (ZFSet.rawApp f a = ZFSet.rawApp f b) (Classical.propDecidable _) zPT zPF) :=
          hSanEq ▸ hh
        have hqMem : ZFSet.mem (zQClass8 S r a) (zQSet8 S r) := ZFSet.mem_image.mpr ⟨a, ha, rfl⟩
        have hLift : ZFSet.rawApp (ZFSet.rawApp (ZFSet.rawApp (ZFSet.rawApp (ZFSet.rawApp
            (ZFSet.rawApp (zConst8 vNameQuotLift [u, w]) S) r) B) f) h) (zQClass8 S r a) =
            ZFSet.rawApp f (zChoose8 (zQClass8 S r a)) := by
          rw [zConst8_quotLift_ne hne81, ZFSet.rawApp_rawLam hS, ZFSet.rawApp_rawLam hr',
            ZFSet.rawApp_rawLam hB, ZFSet.rawApp_rawLam hf, ZFSet.rawApp_rawLam hh',
            ZFSet.rawApp_rawLam hqMem]
        have hEqvF : ∀ x y, ZEqvGen8 S r x y → ZFSet.rawApp f x = ZFSet.rawApp f y := by
          intro x y heqv; induction heqv with
          | @base a' b' hx hy hrxy =>
            have h1a := zPi8_app_mem hh' hx
            have h1b := zPi8_app_mem h1a hy
            have h1 := zPi8_app_mem h1b
              (by rw [hrxy]; exact ZFSet.mem_singleton.mpr rfl)
            by_cases hfe : ZFSet.rawApp f a' = ZFSet.rawApp f b'
            · exact hfe
            · rw [ite_eq_right hfe] at h1; exact False.elim (ZFSet.not_mem_empty _ h1)
          | refl _ => rfl
          | symm _ ih => exact ih.symm
          | trans _ _ ih1 ih2 => exact ih1.trans ih2
        have hneC : ∃ x, ZFSet.mem x (zQClass8 S r a) := ⟨a, ZFSet.mem_sep.mpr ⟨ha, .refl ha⟩⟩
        have hChEq : ZFSet.rawApp f (zChoose8 (zQClass8 S r a)) = ZFSet.rawApp f a := by
          have h1 := Classical.choose_spec hneC
          have h2 : zChoose8 (zQClass8 S r a) = Classical.choose hneC := dite_eq_left hneC
          rw [h2]; exact (hEqvF a _ (ZFSet.mem_sep.mp h1).2).symm
        first | (rw [hMk, hLift, hChEq] at hz5; exact hz5) | (rw [hMk, hLift, hChEq]; exact hz5)
    · injection h81 with hu hw'; injection hw' with hw; subst hu; subst hw
      have hS8 : zSort8 8 = u8_8 := by simp [zSort8, boundedU8]
      have hS1 : zSort8 1 = u8_1 := by simp [zSort8, boundedU8]
      dsimp only [vQuotLiftDefEq, VExpr.lams, VExpr.foralls, List.foldr_cons, List.foldr_nil]
      rw [evalZ8_lam_of_eq (by simpa [evalZ8, VLevel.eval] using hS8),
        evalZ8_lam_of_eq (by simpa [evalZ8, VLevel.eval] using hS8)]
      simp only [vQuotRelTy, vQuotLiftSanity, VExpr.apps, List.foldl_cons, List.foldl_nil, evalZ8,
        VLevel.eval, List.getD_cons_zero, List.getD_cons_succ, List.map_cons, List.map_nil,
        hS8, hS1]
      refine ⟨trivial, ?_⟩; unfold gAlt8
      refine zPi8_lam_mem fun S hS => zPi8_lam_mem fun r _ =>
        zPi8_lam_mem fun B hB => zPi8_lam_mem fun f hf => ?_
      have hSanEq : (zPi8 S fun a => zPi8 S fun b => zPi8 (ZFSet.rawApp (ZFSet.rawApp r a) b)
          fun _ => ZFSet.rawApp (ZFSet.rawApp (ZFSet.rawApp (zConst8 vNameEq [1]) B)
            (ZFSet.rawApp f a)) (ZFSet.rawApp f b)) =
          (zPi8 S fun a => zPi8 S fun b => zPi8 (ZFSet.rawApp (ZFSet.rawApp r a) b) fun _ =>
            @ite _ (ZFSet.rawApp f a = ZFSet.rawApp f b) (Classical.propDecidable _) zPT zPF) :=
        zPi8_congr rfl fun x hx => zPi8_congr rfl fun y hy => zPi8_congr rfl fun _ _ => by
          rw [zConst8_eq, ZFSet.rawApp_rawLam (hS1 ▸ hB), ZFSet.rawApp_rawLam (zPi8_app_mem hf hx),
            ZFSet.rawApp_rawLam (zPi8_app_mem hf hy)]
      rw [hSanEq]
      refine zPi8_lam_mem fun _ _ => zPi8_lam_mem fun a ha => ?_
      by_cases hBP : B = zPS
      · subst hBP; rw [ite_eq_left rfl]; exact ZFSet.mem_insert.mpr (Or.inl rfl)
      · rw [ite_eq_right hBP]; exact zPi8_app_mem hf ha

private theorem zDefEq8_quotInd_ok {us : List Nat} (hlen : us.length = vQuotIndDefEq.uvars)
    (hok : budQuot8Top.okDefEq vQuotIndDefEq us) :
    evalZ8 (fun i => us.getD i 0) [] vQuotIndDefEq.lhs =
      evalZ8 (fun i => us.getD i 0) [] vQuotIndDefEq.rhs ∧
    ZFSet.mem (evalZ8 (fun i => us.getD i 0) [] vQuotIndDefEq.lhs)
      (evalZ8 (fun i => us.getD i 0) [] vQuotIndDefEq.type) := by
  have hneQ : ∀ s1 s2, s1 ≠ s2 → VName.mkStr1 s1 ≠ VName.mkStr1 s2 :=
    fun _ _ h => VName.mkStr1_ne_of_ne h
  match us, hlen with
  | [u], _ =>
    have hu6 : u ≤ 6 := by
      rcases hok with h | ⟨heq, _⟩
      · simp only [budQuot8, or_true, ↓reduceIte] at h; exact h u List.mem_cons_self
      · have := congrArg VDefEq.uvars heq; simp [vQuotIndDefEq, vQuotLiftDefEq] at this
    have huNe8 : zSort8 u ≠ u8_8 :=
      zSort8_ne_u8_8_of_mem (k := u + 1) (by omega) (zSort8_succ_mem (by omega))
    have hT : evalZ8 (fun i => [u].getD i 0) [] vQuotIndDefEq.type = zPT := by
      dsimp only [vQuotIndDefEq, VExpr.foralls, List.foldr_cons, List.foldr_nil]
      simp only [vQuotRelTy, VExpr.apps, List.foldl_cons, List.foldl_nil, evalZ8, VLevel.eval,
        List.getD_cons_zero, List.getD_cons_succ, List.map_cons, List.map_nil]
      have hAll : ∀ (A : ZFSet.{9}) (B : ZFSet.{9} → ZFSet.{9}),
          (∀ x, ZFSet.mem x A → B x = zPT) → zPi8 A B = zPT := fun A B h => by
        unfold zPi8
        rw [ite_eq_left (fun x hx => by
          rw [h x hx]; exact ZFSet.mem_insert.mpr (Or.inr (ZFSet.mem_singleton.mpr rfl))),
          ite_eq_left h]
      apply hAll; intro S hS; apply hAll; intro r hr; apply hAll; intro β hβ
      apply hAll; intro h hh; apply hAll; intro a ha
      have hr' : ZFSet.mem r (zPi8 S fun _ => zPi8 S fun _ => zPS) := by simpa [zSort8] using hr
      have hQ : ZFSet.rawApp (ZFSet.rawApp (zConst8 vNameQuot [u]) S) r = zQSet8 S r := by
        rw [zConst8_quot, ZFSet.rawApp_rawLam hS, ZFSet.rawApp_rawLam hr']
      have hMk : ZFSet.rawApp (ZFSet.rawApp (ZFSet.rawApp (zConst8 vNameQuotMk [u]) S) r) a =
          zQClass8 S r a := by
        rw [zConst8_quotMk, ZFSet.rawApp_rawLam hS, ZFSet.rawApp_rawLam hr',
          ZFSet.rawApp_rawLam ha]
      have hβm : ZFSet.mem (ZFSet.rawApp β (zQClass8 S r a)) zPS := by
        simpa [zSort8] using zPi8_app_mem hβ (hQ.symm ▸ ZFSet.mem_image.mpr ⟨a, ha, rfl⟩)
      have hha := zPi8_app_mem hh ha; rw [hMk] at hha ⊢
      exact (zProp_irrel_s8 hβm hha).1
    have hL : evalZ8 (fun i => [u].getD i 0) [] vQuotIndDefEq.lhs = ZFSet.empty := by
      dsimp only [vQuotIndDefEq, VExpr.lams, List.foldr_cons, List.foldr_nil]
      rw [evalZ8_lam_of_ne (by simpa [evalZ8, VLevel.eval] using huNe8)]
      simp only [vQuotRelTy, VExpr.apps, List.foldl_cons, List.foldl_nil, evalZ8, VLevel.eval,
        List.getD_cons_zero, List.getD_cons_succ, List.map_cons, List.map_nil]
      apply ZFSet.ext; intro p; simp only [ZFSet.mem_rawLam, ZFSet.not_mem_empty, iff_false]
      rintro ⟨S, hS, z, hz, _⟩
      rw [zLam8_of_ne (zPi8_ne_u8_8 _ _), ZFSet.mem_rawLam] at hz
      obtain ⟨r, _, z1, hz1, _⟩ := hz
      rw [zLam8_of_ne (zPi8_ne_u8_8 _ _), ZFSet.mem_rawLam] at hz1
      obtain ⟨β, _, z2, hz2, _⟩ := hz1
      rw [zLam8_of_ne (zPi8_ne_u8_8 _ _), ZFSet.mem_rawLam] at hz2
      obtain ⟨h, _, z3, hz3, _⟩ := hz2
      rw [zLam8_of_ne (zSort8_ne_u8_8_of_mem (by omega) hS), ZFSet.mem_rawLam] at hz3
      obtain ⟨a, _, z4, hz4, _⟩ := hz3
      rw [zConst8_quotInd, zfset_rawApp_empty_s8, zfset_rawApp_empty_s8, zfset_rawApp_empty_s8,
        zfset_rawApp_empty_s8, zfset_rawApp_empty_s8] at hz4
      exact ZFSet.not_mem_empty _ hz4
    have hR : evalZ8 (fun i => [u].getD i 0) [] vQuotIndDefEq.rhs = ZFSet.empty := by
      dsimp only [vQuotIndDefEq, VExpr.lams, List.foldr_cons, List.foldr_nil]
      rw [evalZ8_lam_of_ne (by simpa [evalZ8, VLevel.eval] using huNe8)]
      simp only [vQuotRelTy, VExpr.apps, List.foldl_cons, List.foldl_nil, evalZ8, VLevel.eval,
        List.getD_cons_zero, List.getD_cons_succ, List.map_cons, List.map_nil]
      apply ZFSet.ext; intro p; simp only [ZFSet.mem_rawLam, ZFSet.not_mem_empty, iff_false]
      rintro ⟨S, hS, z, hz, _⟩
      rw [zLam8_of_ne (zPi8_ne_u8_8 _ _), ZFSet.mem_rawLam] at hz
      obtain ⟨r, hr, z1, hz1, _⟩ := hz
      rw [zLam8_of_ne (zPi8_ne_u8_8 _ _), ZFSet.mem_rawLam] at hz1
      obtain ⟨β, hβ, z2, hz2, _⟩ := hz1
      rw [zLam8_of_ne (zPi8_ne_u8_8 _ _), ZFSet.mem_rawLam] at hz2
      obtain ⟨h, hh, z3, hz3, _⟩ := hz2
      rw [zLam8_of_ne (zSort8_ne_u8_8_of_mem (by omega) hS), ZFSet.mem_rawLam] at hz3
      obtain ⟨a, ha, z4, hz4, _⟩ := hz3
      have hr' : ZFSet.mem r (zPi8 S fun _ => zPi8 S fun _ => zPS) := by simpa [zSort8] using hr
      have hQ : ZFSet.rawApp (ZFSet.rawApp (zConst8 vNameQuot [u]) S) r = zQSet8 S r := by
        rw [zConst8_quot, ZFSet.rawApp_rawLam hS, ZFSet.rawApp_rawLam hr']
      have hMk : ZFSet.rawApp (ZFSet.rawApp (ZFSet.rawApp (zConst8 vNameQuotMk [u]) S) r) a =
          zQClass8 S r a := by
        rw [zConst8_quotMk, ZFSet.rawApp_rawLam hS, ZFSet.rawApp_rawLam hr',
          ZFSet.rawApp_rawLam ha]
      have hβm : ZFSet.mem (ZFSet.rawApp β (zQClass8 S r a)) zPS := by
        simpa [zSort8] using zPi8_app_mem hβ (hQ.symm ▸ ZFSet.mem_image.mpr ⟨a, ha, rfl⟩)
      have hha := zPi8_app_mem hh ha; rw [hMk] at hha
      rw [(zProp_irrel_s8 hβm hha).2] at hz4; exact ZFSet.not_mem_empty _ hz4
    rw [hL, hR, hT]; exact ⟨rfl, ZFSet.mem_singleton.mpr rfl⟩

private theorem listEquiv_map_eval_s8 {v : Nat → Nat} {ls1 ls2 : List VLevel}
    (h : VLevel.ListEquiv ls1 ls2) : ls1.map (VLevel.eval v) = ls2.map (VLevel.eval v) := by
  induction h with
  | nil => rfl
  | cons h1 _ ih => simp [h1 v, ih]

private theorem isDefEqCastB_evalZ8_sound {U : Nat} {v : Nat → Nat} {Γ : List VExpr}
    {e1 e2 A : VExpr}
    (h : IsDefEqCastB (fun k => k ≤ 8) budQuot8Top envQuot (fun _ _ _ _ _ _ => False) U v Γ
      e1 e2 A) :
    ∀ ρ, CtxMemZ8 v Γ ρ →
      evalZ8 v ρ e1 = evalZ8 v ρ e2 ∧ ZFSet.mem (evalZ8 v ρ e1) (evalZ8 v ρ A) := by
  have hcl : envQuot.Closed := nv_quot8Top_wfStd3CastB.closed
  induction h with
  | bvar hl => intro ρ hρ; exact ⟨rfl, vLookup_memZ8 hl hρ⟩
  | symm _ ih => intro ρ hρ; obtain ⟨heq, hm⟩ := ih ρ hρ; exact ⟨heq.symm, heq ▸ hm⟩
  | trans _ _ ih1 ih2 =>
    intro ρ hρ; obtain ⟨h12, hm1⟩ := ih1 ρ hρ; obtain ⟨h23, _⟩ := ih2 ρ hρ
    exact ⟨h12.trans h23, hm1⟩
  | @sortDF _ l1 l2 _ _ heq hBs =>
    intro ρ _
    exact ⟨by simp [evalZ8, heq v], by simpa [evalZ8, VLevel.eval] using zSort8_succ_mem hBs⟩
  | @constDF _ c ci ls1 ls2 hc hl1 _ _ _ heq hok =>
    intro ρ _
    have hwf := hcl.1 c ci hc
    have hmap := listEquiv_map_eval_s8 (v := v) heq
    have hmlen : (ls1.map (VLevel.eval v)).length = ci.uvars := by simp [hl1]
    have hmem := zConst8_ok hc hmlen hok
    have hty : evalZ8 v ρ (ci.type.instL ls1) =
        evalZ8 (fun i => (ls1.map (VLevel.eval v)).getD i 0) [] ci.type := by
      rw [evalZ8_closed0 v (VExpr.closedN_instL hwf.2) ρ, evalZ8_instL]
    refine ⟨by simp only [evalZ8, hmap], ?_⟩
    rw [hty]; exact hmem
  | @appDF _ f1 f2 a1 a2 A0 B0 _ _ ihf iha =>
    intro ρ hρ; obtain ⟨hfEq, hfM⟩ := ihf ρ hρ; obtain ⟨haEq, haM⟩ := iha ρ hρ
    have hinst : evalZ8 v ρ (B0.inst a1 0) = evalZ8 v (evalZ8 v ρ a1 :: ρ) B0 := by
      simpa using evalZ8_inst v B0 a1 [] ρ
    refine ⟨by simp only [evalZ8, hfEq, haEq], ?_⟩
    rw [hinst]; exact zPi8_app_mem hfM haM
  | @lamDF _ A1 A2 b1 b2 B0 u hBu _ _ ihA ihb =>
    intro ρ hρ; obtain ⟨hAEq, hAM⟩ := ihA ρ hρ
    have hNe8 : evalZ8 v ρ A1 ≠ u8_8 := zSort8_ne_u8_8_of_mem hBu hAM
    simp only [evalZ8]; rw [← hAEq, zLam8_of_ne hNe8, zLam8_of_ne hNe8]
    refine ⟨?_, zPi8_lam_mem fun x hx => (ihb (x :: ρ) (.cons hρ hx)).2⟩
    apply ZFSet.ext; intro p; simp only [ZFSet.mem_rawLam]
    constructor <;> rintro ⟨x, hx, z, hz, rfl⟩ <;> refine ⟨x, hx, z, ?_, rfl⟩
    · rw [← (ihb (x :: ρ) (.cons hρ hx)).1]; exact hz
    · rw [(ihb (x :: ρ) (.cons hρ hx)).1]; exact hz
  | @forallEDF _ A1 A2 B1 B2 u w hBu hBw _ _ ihA ihB =>
    intro ρ hρ; obtain ⟨hAEq, hAM⟩ := ihA ρ hρ
    simp only [evalZ8, VLevel.eval]
    exact ⟨zPi8_congr hAEq fun x hx => (ihB (x :: ρ) (.cons hρ hx)).1,
      zPi8_mem_zSort8 hBu hBw hAM fun x hx => (ihB (x :: ρ) (.cons hρ hx)).2⟩
  | defeq _ _ _ ihAB ihe =>
    intro ρ hρ; obtain ⟨hAB, _⟩ := ihAB ρ hρ; obtain ⟨he12, heM⟩ := ihe ρ hρ
    exact ⟨he12, hAB ▸ heM⟩
  | @beta _ A0 b a B0 u hBu _ _ _ ihA ihb iha =>
    intro ρ hρ; obtain ⟨_, hAM⟩ := ihA ρ hρ; obtain ⟨_, haM⟩ := iha ρ hρ
    have hNe8 : evalZ8 v ρ A0 ≠ u8_8 := zSort8_ne_u8_8_of_mem hBu hAM
    have hinstB : evalZ8 v ρ (b.inst a 0) = evalZ8 v (evalZ8 v ρ a :: ρ) b := by
      simpa using evalZ8_inst v b a [] ρ
    have hinstT : evalZ8 v ρ (B0.inst a 0) = evalZ8 v (evalZ8 v ρ a :: ρ) B0 := by
      simpa using evalZ8_inst v B0 a [] ρ
    simp only [evalZ8]; rw [zLam8_of_ne hNe8, ZFSet.rawApp_rawLam haM, hinstB, hinstT]
    exact ⟨rfl, (ihb (evalZ8 v ρ a :: ρ) (.cons hρ haM)).2⟩
  | @eta _ f A0 B0 u hBu _ _ ihf ihA =>
    intro ρ hρ; obtain ⟨_, hfM⟩ := ihf ρ hρ; obtain ⟨_, hAM⟩ := ihA ρ hρ
    have hNe8 : evalZ8 v ρ A0 ≠ u8_8 := zSort8_ne_u8_8_of_mem hBu hAM
    simp only [evalZ8, List.getD_cons_zero]; rw [zLam8_of_ne hNe8]
    have hlift : ∀ x, evalZ8 v (x :: ρ) (f.liftN 1 0) = evalZ8 v ρ f := fun x => by
      simpa using evalZ8_liftN v f [] [x] ρ
    have heta : ZFSet.rawLam (evalZ8 v ρ A0) (fun x => ZFSet.rawApp
        (evalZ8 v (x :: ρ) (f.liftN 1 0)) x) = evalZ8 v ρ f := by
      have h1 : ZFSet.rawLam (evalZ8 v ρ A0) (fun x => ZFSet.rawApp
          (evalZ8 v (x :: ρ) (f.liftN 1 0)) x) =
          ZFSet.rawLam (evalZ8 v ρ A0) (fun x => ZFSet.rawApp (evalZ8 v ρ f) x) := by
        congr 1; funext x; rw [hlift x]
      rw [h1]; exact zPi8_eta hfM
    exact ⟨heta, heta.symm ▸ hfM⟩
  | @proofIrrel _ p _ _ _ _ _ ihp ih1 ih2 =>
    intro ρ hρ; obtain ⟨_, hpM⟩ := ihp ρ hρ
    obtain ⟨_, h1M⟩ := ih1 ρ hρ; obtain ⟨_, h2M⟩ := ih2 ρ hρ
    have hpP : ZFSet.mem (evalZ8 v ρ p) zPS := hpM
    exact ⟨(zProp_irrel_s8 hpP h1M).2.trans (zProp_irrel_s8 hpP h2M).2.symm, h1M⟩
  | @extra _ df ls hdf hlen _ hok =>
    intro ρ _
    have hwf := hcl.2 df hdf
    have hmlen : (ls.map (VLevel.eval v)).length = df.uvars := by simp [hlen]
    have hOkDF : evalZ8 (fun i => (ls.map (VLevel.eval v)).getD i 0) [] df.lhs =
        evalZ8 (fun i => (ls.map (VLevel.eval v)).getD i 0) [] df.rhs ∧
        ZFSet.mem (evalZ8 (fun i => (ls.map (VLevel.eval v)).getD i 0) [] df.lhs)
          (evalZ8 (fun i => (ls.map (VLevel.eval v)).getD i 0) [] df.type) := by
      rcases envQuot_defeqs_cases_s8 hdf with hEq | rfl | rfl
      · exact zDefEq8_eq_ok hEq hmlen hok
      · exact zDefEq8_quotLift_ok hmlen hok
      · exact zDefEq8_quotInd_ok hmlen hok
    have hconv : ∀ (e : VExpr), e.ClosedN 0 →
        evalZ8 v ρ (e.instL ls) =
        evalZ8 (fun i => (ls.map (VLevel.eval v)).getD i 0) [] e := fun e he => by
      rw [evalZ8_closed0 v (VExpr.closedN_instL he) ρ, evalZ8_instL]
    rw [hconv df.lhs hwf.1.2, hconv df.rhs hwf.2.1.2, hconv df.type hwf.2.2.2]
    exact hOkDF
  | defeq_cast _ _ ih1 ih2 => intro ρ hρ; exact ⟨(ih1 ρ hρ).1, (ih2 ρ hρ).2⟩
  | ctx_conv _ _ _ ihA ihe =>
    intro ρ hρ; exact ihe ρ (ctxMemZ8_conv hρ fun ρg hρg => (ihA ρg hρg).1)
  | @lam_congr_dom _ A1 A2 b _ _ _ _ _ ihA ihL =>
    intro ρ hρ; obtain ⟨hAEq, _⟩ := ihA ρ hρ; obtain ⟨_, hLM⟩ := ihL ρ hρ
    refine ⟨?_, hLM⟩; simp only [evalZ8]; rw [hAEq]
  | proj_coherence_prop | proj_coherence_sort | proj_coherence_eqTy =>
    exfalso; assumption

@[expose] def s8L1 : VLevel := .succ .zero
@[expose] def s8L6 : VLevel := .succ (.succ (.succ (.succ (.succ (.succ .zero)))))
@[expose] def s8L7 : VLevel := .succ s8L6
@[expose] def s8L8 : VLevel := .succ s8L7

@[expose] def s8PFalse : VExpr := .forallE (.sort .zero) (.bvar 0)
@[expose] def s8PTrue : VExpr := .forallE (.sort .zero) (.forallE (.bvar 0) (.bvar 1))
@[expose] def s8R7 : VExpr := .lam (.sort s8L7) (.lam (.sort s8L7) s8PFalse)
@[expose] def s8F7 : VExpr := .lam (.sort s8L7) s8PTrue
@[expose] def s8H7 : VExpr :=
  .lam (.sort s8L7) (.lam (.sort s8L7) (.lam s8PFalse
    (.app (.bvar 0) (VExpr.apps (.const vNameEq [s8L1])
      [.sort .zero, .app s8F7 (.bvar 2), .app s8F7 (.bvar 1)]))))

private theorem s8_args_typed :
    HasTypeCastB (fun k => k ≤ 8) budQuot8Top envQuot (fun _ _ _ _ _ _ => False) 0 (fun _ => 0) []
      (.sort s8L7) (.sort s8L8) ∧
    HasTypeCastB (fun k => k ≤ 8) budQuot8Top envQuot (fun _ _ _ _ _ _ => False) 0 (fun _ => 0) []
      s8R7 (.forallE (.sort s8L7) (.forallE (.sort s8L7) (.sort .zero))) ∧
    HasTypeCastB (fun k => k ≤ 8) budQuot8Top envQuot (fun _ _ _ _ _ _ => False) 0 (fun _ => 0) []
      (.sort .zero) (.sort s8L1) ∧
    HasTypeCastB (fun k => k ≤ 8) budQuot8Top envQuot (fun _ _ _ _ _ _ => False) 0 (fun _ => 0) []
      s8F7 (.forallE (.sort s8L7) (.sort .zero)) ∧
    HasTypeCastB (fun k => k ≤ 8) budQuot8Top envQuot (fun _ _ _ _ _ _ => False) 0 (fun _ => 0) []
      s8H7 (.forallE (.sort s8L7) (.forallE (.sort s8L7) (.forallE
        (.app (.app s8R7 (.bvar 1)) (.bvar 0))
        (VExpr.apps (.const vNameEq [s8L1])
          [.sort .zero, .app s8F7 (.bvar 2), .app s8F7 (.bvar 1)])))) ∧
    HasTypeCastB (fun k => k ≤ 8) budQuot8Top envQuot (fun _ _ _ _ _ _ => False) 0 (fun _ => 0) []
      (.sort s8L6) (.sort s8L7) := by
  have hS7 : ∀ Γ, HasTypeCastB (fun k => k ≤ 8) budQuot8Top envQuot (fun _ _ _ _ _ _ => False) 0
      (fun _ => 0) Γ (.sort s8L7) (.sort s8L8) := fun Γ =>
    .sortDF (l1 := s8L7) (l2 := s8L7) trivial trivial (fun _ => rfl) (by decide)
  have hS6 : HasTypeCastB (fun k => k ≤ 8) budQuot8Top envQuot (fun _ _ _ _ _ _ => False) 0
      (fun _ => 0) [] (.sort s8L6) (.sort s8L7) :=
    .sortDF (l1 := s8L6) (l2 := s8L6) trivial trivial (fun _ => rfl) (by decide)
  have hS0 : ∀ Γ, HasTypeCastB (fun k => k ≤ 8) budQuot8Top envQuot (fun _ _ _ _ _ _ => False) 0
      (fun _ => 0) Γ (.sort .zero) (.sort s8L1) := fun Γ =>
    .sortDF (l1 := .zero) (l2 := .zero) trivial trivial (fun _ => rfl) (by decide)
  have hImCast : ∀ {Γ e1 e2 u}, u.WF 0 → u.eval (fun _ => 0) = 0 →
      IsDefEqCastB (fun k => k ≤ 8) budQuot8Top envQuot (fun _ _ _ _ _ _ => False) 0
        (fun _ => 0) Γ e1 e2 (.sort u) →
      IsDefEqCastB (fun k => k ≤ 8) budQuot8Top envQuot (fun _ _ _ _ _ _ => False) 0
        (fun _ => 0) Γ e1 e2 (.sort .zero) := fun {Γ e1 e2 u} hwf hu h =>
    .defeq (u := .succ u) (by simp [VLevel.eval, hu])
      (.sortDF (l1 := u) (l2 := .zero) hwf trivial (fun v => by
        have h0 : ∀ l : VLevel, l.WF 0 → l.eval v = l.eval (fun _ => 0) := by
          intro l; induction l with
          | zero => intro _; rfl
          | succ _ ih => intro hw; simp [VLevel.eval, ih hw]
          | max _ _ ih1 ih2 | imax _ _ ih1 ih2 => intro hw; simp [VLevel.eval, ih1 hw.1, ih2 hw.2]
          | param i => intro hw; exact False.elim (Nat.not_lt_zero i hw)
        rw [h0 u hwf, hu]; rfl) (by rw [hu]; decide)) h
  have hPF : ∀ Γ, HasTypeCastB (fun k => k ≤ 8) budQuot8Top envQuot (fun _ _ _ _ _ _ => False) 0
      (fun _ => 0) Γ s8PFalse (.sort .zero) := fun Γ =>
    hImCast (u := .imax s8L1 .zero) ⟨trivial, trivial⟩ rfl
      (.forallEDF (by decide) (by decide) (hS0 Γ) (.bvar .zero))
  have hPT : ∀ Γ, HasTypeCastB (fun k => k ≤ 8) budQuot8Top envQuot (fun _ _ _ _ _ _ => False) 0
      (fun _ => 0) Γ s8PTrue (.sort .zero) := fun Γ =>
    hImCast (u := .imax s8L1 (.imax .zero .zero)) ⟨trivial, ⟨trivial, trivial⟩⟩ rfl
      (.forallEDF (by decide) (by decide) (hS0 Γ)
        (.forallEDF (by decide) (by decide) (.bvar .zero) (.bvar (.succ .zero))))
  have hR7 : HasTypeCastB (fun k => k ≤ 8) budQuot8Top envQuot (fun _ _ _ _ _ _ => False) 0
      (fun _ => 0) [] s8R7 (.forallE (.sort s8L7) (.forallE (.sort s8L7) (.sort .zero))) :=
    .lamDF (by decide) (hS7 []) (.lamDF (by decide) (hS7 _) (hPF _))
  have hF7 : ∀ Γ, HasTypeCastB (fun k => k ≤ 8) budQuot8Top envQuot (fun _ _ _ _ _ _ => False) 0
      (fun _ => 0) Γ s8F7 (.forallE (.sort s8L7) (.sort .zero)) := fun Γ =>
    .lamDF (by decide) (hS7 Γ) (hPT _)
  have hEq1 : ∀ Γ, HasTypeCastB (fun k => k ≤ 8) budQuot8Top envQuot (fun _ _ _ _ _ _ => False) 0
      (fun _ => 0) Γ (.const vNameEq [s8L1]) (vEqType.instL [s8L1]) := fun Γ => by
    have hEqC : envQuot.constants vNameEq = some ⟨1, vEqType⟩ :=
      (VEnv.le_addQuot nv_quot_precond).1 _ _ nv_quot_precond.1
    have hok : budQuot8Top.okConst vNameEq ([s8L1].map (VLevel.eval (fun _ => 0))) := by
      left
      have h1 : vNameEq ≠ vNameQuot := VName.mkStr1_ne_of_ne (by decide)
      have h2 : vNameEq ≠ vNameQuotMk := VName.mkStr1_ne_mkStr2 "Eq" "Quot" "mk"
      have h3 : vNameEq ≠ vNameQuotInd := VName.mkStr1_ne_mkStr2 "Eq" "Quot" "ind"
      have h4 : vNameEq ≠ vNameQuotLift := VName.mkStr1_ne_mkStr2 "Eq" "Quot" "lift"
      simp [budQuot8, budEq8, addInductBudget, VInductDecl.indNames, vEqDecl, okLe6,
        s8L1, VLevel.eval, h1, h2, h3, h4]
    exact .constDF hEqC rfl rfl
      (fun l hl => by simp only [List.mem_singleton] at hl; subst hl; trivial)
      (fun l hl => by simp only [List.mem_singleton] at hl; subst hl; trivial)
      (VLevel.listEquiv_refl _) hok
  have hH7 : HasTypeCastB (fun k => k ≤ 8) budQuot8Top envQuot (fun _ _ _ _ _ _ => False) 0
      (fun _ => 0) [] s8H7 (.forallE (.sort s8L7) (.forallE (.sort s8L7) (.forallE
        (.app (.app s8R7 (.bvar 1)) (.bvar 0))
        (VExpr.apps (.const vNameEq [s8L1])
          [.sort .zero, .app s8F7 (.bvar 2), .app s8F7 (.bvar 1)])))) := by
    refine .lamDF (by decide) (hS7 []) (.lamDF (by decide) (hS7 _) ?_)
    have hRbeta : IsDefEqCastB (fun k => k ≤ 8) budQuot8Top envQuot (fun _ _ _ _ _ _ => False) 0
        (fun _ => 0) [.sort s8L7, .sort s8L7]
        (.app (.app s8R7 (.bvar 1)) (.bvar 0)) s8PFalse (.sort .zero) := by
      have hb1 : IsDefEqCastB (fun k => k ≤ 8) budQuot8Top envQuot (fun _ _ _ _ _ _ => False) 0
          (fun _ => 0) [.sort s8L7, .sort s8L7]
          (.app s8R7 (.bvar 1)) (.lam (.sort s8L7) s8PFalse)
          (.forallE (.sort s8L7) (.sort .zero)) :=
        .beta (by decide) (hS7 _) (.lamDF (by decide) (hS7 _) (hPF _)) (.bvar (.succ .zero))
      have hb2 : IsDefEqCastB (fun k => k ≤ 8) budQuot8Top envQuot (fun _ _ _ _ _ _ => False) 0
          (fun _ => 0) [.sort s8L7, .sort s8L7]
          (.app (.lam (.sort s8L7) s8PFalse) (.bvar 0)) s8PFalse (.sort .zero) :=
        .beta (by decide) (hS7 _) (hPF _) (.bvar .zero)
      exact .trans (.appDF hb1 (.bvar .zero)) hb2
    have hLamPF : HasTypeCastB (fun k => k ≤ 8) budQuot8Top envQuot (fun _ _ _ _ _ _ => False) 0
        (fun _ => 0) [.sort s8L7, .sort s8L7]
        (.lam s8PFalse (.app (.bvar 0) (VExpr.apps (.const vNameEq [s8L1])
          [.sort .zero, .app s8F7 (.bvar 2), .app s8F7 (.bvar 1)])))
        (.forallE s8PFalse (VExpr.apps (.const vNameEq [s8L1])
          [.sort .zero, .app s8F7 (.bvar 2), .app s8F7 (.bvar 1)])) := by
      refine .lamDF (by decide) (hPF _) ?_
      have hEqProp : HasTypeCastB (fun k => k ≤ 8) budQuot8Top envQuot
          (fun _ _ _ _ _ _ => False) 0 (fun _ => 0) [s8PFalse, .sort s8L7, .sort s8L7]
          (VExpr.apps (.const vNameEq [s8L1])
            [.sort .zero, .app s8F7 (.bvar 2), .app s8F7 (.bvar 1)]) (.sort .zero) := by
        have hEq1' : HasTypeCastB (fun k => k ≤ 8) budQuot8Top envQuot (fun _ _ _ _ _ _ => False) 0
            (fun _ => 0) [s8PFalse, .sort s8L7, .sort s8L7] (.const vNameEq [s8L1])
            (.forallE (.sort s8L1) (.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero)))) :=
          hEq1 _
        have hEq1'' : HasTypeCastB (fun k => k ≤ 8) budQuot8Top envQuot (fun _ _ _ _ _ _ => False) 0
            (fun _ => 0) [s8PFalse, .sort s8L7, .sort s8L7]
            (.app (.const vNameEq [s8L1]) (.sort .zero))
            (.forallE (.sort .zero) (.forallE (.sort .zero) (.sort .zero))) :=
          .appDF hEq1' (hS0 _)
        have hEq1''' : HasTypeCastB (fun k => k ≤ 8) budQuot8Top envQuot
            (fun _ _ _ _ _ _ => False) 0 (fun _ => 0) [s8PFalse, .sort s8L7, .sort s8L7]
            (.app (.app (.const vNameEq [s8L1]) (.sort .zero)) (.app s8F7 (.bvar 2)))
            (.forallE (.sort .zero) (.sort .zero)) :=
          .appDF hEq1'' (.appDF (hF7 _) (.bvar (.succ (.succ .zero))))
        exact .appDF hEq1''' (.appDF (hF7 _) (.bvar (.succ .zero)))
      exact .appDF (.bvar .zero) hEqProp
    have hPiEq : IsDefEqCastB (fun k => k ≤ 8) budQuot8Top envQuot (fun _ _ _ _ _ _ => False) 0
        (fun _ => 0) [.sort s8L7, .sort s8L7]
        (.forallE s8PFalse (VExpr.apps (.const vNameEq [s8L1])
          [.sort .zero, .app s8F7 (.bvar 2), .app s8F7 (.bvar 1)]))
        (.forallE (.app (.app s8R7 (.bvar 1)) (.bvar 0)) (VExpr.apps (.const vNameEq [s8L1])
          [.sort .zero, .app s8F7 (.bvar 2), .app s8F7 (.bvar 1)])) (.sort .zero) := by
      refine hImCast (u := .imax .zero .zero) ⟨trivial, trivial⟩ rfl
        (.forallEDF (by decide) (by decide) (.symm hRbeta) ?_)
      have hEq1' : HasTypeCastB (fun k => k ≤ 8) budQuot8Top envQuot (fun _ _ _ _ _ _ => False) 0
          (fun _ => 0) [s8PFalse, .sort s8L7, .sort s8L7] (.const vNameEq [s8L1])
          (.forallE (.sort s8L1) (.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero)))) := hEq1 _
      have hEq1'' : HasTypeCastB (fun k => k ≤ 8) budQuot8Top envQuot (fun _ _ _ _ _ _ => False) 0
          (fun _ => 0) [s8PFalse, .sort s8L7, .sort s8L7]
          (.app (.const vNameEq [s8L1]) (.sort .zero))
          (.forallE (.sort .zero) (.forallE (.sort .zero) (.sort .zero))) :=
        .appDF hEq1' (hS0 _)
      have hEq1''' : HasTypeCastB (fun k => k ≤ 8) budQuot8Top envQuot
          (fun _ _ _ _ _ _ => False) 0 (fun _ => 0) [s8PFalse, .sort s8L7, .sort s8L7]
          (.app (.app (.const vNameEq [s8L1]) (.sort .zero)) (.app s8F7 (.bvar 2)))
          (.forallE (.sort .zero) (.sort .zero)) :=
        .appDF hEq1'' (.appDF (hF7 _) (.bvar (.succ (.succ .zero))))
      exact .appDF hEq1''' (.appDF (hF7 _) (.bvar (.succ .zero)))
    exact .defeq (by decide) hPiEq hLamPF
  exact ⟨hS7 [], hR7, hS0 [], hF7 [], hH7, hS6⟩

private theorem s8_evalZ8_vals :
    evalZ8 (fun _ => 0) [] (.sort s8L7) = u8_7 ∧ ZFSet.mem u8_7 u8_8 ∧
    evalZ8 (fun _ => 0) [] (.sort s8L6) = u8_6 ∧ ZFSet.mem u8_6 u8_7 ∧
    evalZ8 (fun _ => 0) [] (.sort .zero) = zPS ∧ ZFSet.mem zPS u8_1 ∧
    evalZ8 (fun _ => 0) [] (.app s8F7 (.sort s8L6)) = zPT := by
  have hS7 : evalZ8 (fun _ => 0) [] (.sort s8L7) = u8_7 := by
    change zSort8 7 = u8_7; simp [zSort8, boundedU8]
  have hS6 : evalZ8 (fun _ => 0) [] (.sort s8L6) = u8_6 := by
    change zSort8 6 = u8_6; simp [zSort8, boundedU8]
  have hS0 : evalZ8 (fun _ => 0) [] (.sort .zero) = zPS := rfl
  have h78 : ZFSet.mem u8_7 u8_8 := by
    simpa [zSort8, boundedU8] using zSort8_succ_mem (k := 7) (by decide)
  have h67 : ZFSet.mem u8_6 u8_7 := by
    simpa [zSort8, boundedU8] using zSort8_succ_mem (k := 6) (by decide)
  have h01 : ZFSet.mem zPS u8_1 := by
    simpa [zSort8, boundedU8] using zSort8_succ_mem (k := 0) (by decide)
  have hF : evalZ8 (fun _ => 0) [] (.app s8F7 (.sort s8L6)) = zPT := by
    have h7Ne8 : u8_7 ≠ u8_8 := zSort8_ne_u8_8_of_mem (k := 8) (by decide)
      (by simpa [zSort8, boundedU8] using h78)
    have hS7' : zSort8 (s8L7.eval (fun _ => 0)) = u8_7 := hS7
    have hS6' : zSort8 (s8L6.eval (fun _ => 0)) = u8_6 := hS6
    dsimp only [s8F7]
    have hApp : evalZ8 (fun _ => 0) [] (.app (.lam (.sort s8L7) s8PTrue) (.sort s8L6)) =
        ZFSet.rawApp (evalZ8 (fun _ => 0) [] (.lam (.sort s8L7) s8PTrue))
          (evalZ8 (fun _ => 0) [] (.sort s8L6)) := rfl
    rw [hApp, evalZ8_lam_of_ne (by simpa [evalZ8, hS7'] using h7Ne8)]
    simp only [evalZ8, hS7', hS6', ZFSet.rawApp_rawLam h67, s8PTrue]
    have h1 : ∀ p, ZFSet.mem p zPS → zPi8 p (fun _ => p) = zPT := fun p hp => by
      rcases zProp_cases_s8 hp with rfl | rfl
      · unfold zPi8; rw [ite_eq_left (fun _ hx => False.elim (ZFSet.not_mem_empty _ hx)),
          ite_eq_left (fun _ hx => False.elim (ZFSet.not_mem_empty _ hx))]
      · unfold zPi8
        rw [ite_eq_left (fun _ _ => ZFSet.mem_insert.mpr (Or.inr (ZFSet.mem_singleton.mpr rfl))),
          ite_eq_left (fun _ _ => rfl)]
    have hAll : ∀ (A : ZFSet.{9}) (B : ZFSet.{9} → ZFSet.{9}),
        (∀ x, ZFSet.mem x A → B x = zPT) → zPi8 A B = zPT := fun A B h => by
      unfold zPi8
      rw [ite_eq_left (fun x hx => by
        rw [h x hx]; exact ZFSet.mem_insert.mpr (Or.inr (ZFSet.mem_singleton.mpr rfl))),
        ite_eq_left h]
    exact hAll zPS (fun p => zPi8 p fun _ => p) h1
  exact ⟨hS7, h78, hS6, h67, hS0, h01, hF⟩

private theorem s8_args_mem_z8 :
    ZFSet.mem (evalZ8 (fun _ => 0) [] s8R7) (zPi8 u8_7 fun _ => zPi8 u8_7 fun _ => zPS) ∧
    ZFSet.mem (evalZ8 (fun _ => 0) [] s8F7) (zPi8 u8_7 fun _ => zPS) ∧
    ZFSet.mem (evalZ8 (fun _ => 0) [] s8H7)
      (zPi8 u8_7 fun a => zPi8 u8_7 fun b =>
        zPi8 (ZFSet.rawApp (ZFSet.rawApp (evalZ8 (fun _ => 0) [] s8R7) a) b) fun _ =>
          @ite _ (ZFSet.rawApp (evalZ8 (fun _ => 0) [] s8F7) a =
            ZFSet.rawApp (evalZ8 (fun _ => 0) [] s8F7) b) (Classical.propDecidable _) zPT zPF) := by
  obtain ⟨_, hR7, _, hF7, hH7, _⟩ := s8_args_typed
  obtain ⟨hZ7, _, _, _, hZ0, h01, _⟩ := s8_evalZ8_vals
  have hZ7' : zSort8 (s8L7.eval (fun _ => 0)) = u8_7 := hZ7
  have hZ0' : zSort8 (VLevel.zero.eval (fun _ => 0)) = zPS := hZ0
  have hRM : ZFSet.mem (evalZ8 (fun _ => 0) [] s8R7)
      (zPi8 u8_7 fun _ => zPi8 u8_7 fun _ => zPS) := by
    have h := (isDefEqCastB_evalZ8_sound hR7 [] .nil).2
    simp only [evalZ8, hZ7', hZ0'] at h; exact h
  have hFM : ZFSet.mem (evalZ8 (fun _ => 0) [] s8F7) (zPi8 u8_7 fun _ => zPS) := by
    have h := (isDefEqCastB_evalZ8_sound hF7 [] .nil).2
    simp only [evalZ8, hZ7', hZ0'] at h; exact h
  have hHM : ZFSet.mem (evalZ8 (fun _ => 0) [] s8H7)
      (zPi8 u8_7 fun a => zPi8 u8_7 fun b =>
        zPi8 (ZFSet.rawApp (ZFSet.rawApp (evalZ8 (fun _ => 0) [] s8R7) a) b) fun _ =>
          @ite _ (ZFSet.rawApp (evalZ8 (fun _ => 0) [] s8F7) a =
            ZFSet.rawApp (evalZ8 (fun _ => 0) [] s8F7) b) (Classical.propDecidable _) zPT zPF) := by
    have hSanEq : evalZ8 (fun _ => 0) [] (.forallE (.sort s8L7) (.forallE (.sort s8L7) (.forallE
        (.app (.app s8R7 (.bvar 1)) (.bvar 0))
        (VExpr.apps (.const vNameEq [s8L1])
          [.sort .zero, .app s8F7 (.bvar 2), .app s8F7 (.bvar 1)])))) =
      (zPi8 u8_7 fun a => zPi8 u8_7 fun b =>
        zPi8 (ZFSet.rawApp (ZFSet.rawApp (evalZ8 (fun _ => 0) [] s8R7) a) b) fun _ =>
          @ite _ (ZFSet.rawApp (evalZ8 (fun _ => 0) [] s8F7) a =
            ZFSet.rawApp (evalZ8 (fun _ => 0) [] s8F7) b) (Classical.propDecidable _) zPT zPF) := by
      simp only [evalZ8, VExpr.apps, List.foldl_cons, List.foldl_nil, hZ7', hZ0',
        List.map_cons, List.map_nil]
      refine zPi8_congr rfl fun a ha => zPi8_congr rfl fun b hb => ?_
      have hRc : ∀ ρ, evalZ8 (fun _ => 0) ρ s8R7 = evalZ8 (fun _ => 0) [] s8R7 := fun ρ =>
        evalZ8_closed0 _ (by simp [s8R7, s8PFalse, VExpr.ClosedN]) ρ
      have hFc : ∀ ρ, evalZ8 (fun _ => 0) ρ s8F7 = evalZ8 (fun _ => 0) [] s8F7 := fun ρ =>
        evalZ8_closed0 _ (by simp [s8F7, s8PTrue, VExpr.ClosedN]) ρ
      simp only [hRc, hFc, List.getD_cons_zero, List.getD_cons_succ]
      refine zPi8_congr rfl fun _ _ => ?_
      rw [show s8L1.eval (fun _ => 0) = 1 from rfl, zConst8_eq,
        ZFSet.rawApp_rawLam (by simpa [zSort8, boundedU8] using h01),
        ZFSet.rawApp_rawLam (zPi8_app_mem hFM ha), ZFSet.rawApp_rawLam (zPi8_app_mem hFM hb)]
    exact hSanEq ▸ (isDefEqCastB_evalZ8_sound hH7 [] .nil).2
  exact ⟨hRM, hFM, hHM⟩

/-- **Zero-Hypothesis `Sort 8` Obstruction (`obstruct_betaOneSoundCastB_quot_sort8`):**
On `Cert.envQuot` with `WFStd3CastB (fun k => k ≤ 8) budQuot8Top budQuot8Top envQuot` (legally
permitting `vQuotLiftDefEq` at `[8, 1]`), `BetaOneSoundCastB` is **FALSE** — proved unconditionally
via our extensional pure-set `evalZ8` countermodel (`gAlt8` returns `zPF` while `s8F7 (Sort 6)`
evaluates to `zPT`)! -/
theorem obstruct_betaOneSoundCastB_quot_sort8 :
    WFStd3CastB (fun k => k ≤ 8) budQuot8Top budQuot8Top envQuot (fun _ _ _ _ _ _ => False) ∧
    ¬ BetaOneSoundCastB (fun k => k ≤ 8) budQuot8Top envQuot (fun _ _ _ _ _ _ => False)
        (fun _ => 0) := by
  refine ⟨nv_quot8Top_wfStd3CastB, fun hBeta => ?_⟩
  obtain ⟨hS7, hR7, hS0, hF7, hH7, hS6⟩ := s8_args_typed
  have hEx : IsDefEqCastB (fun k => k ≤ 8) budQuot8Top envQuot (fun _ _ _ _ _ _ => False) 0
      (fun _ => 0) [] (vQuotLiftDefEq.lhs.instL [s8L8, s8L1])
      (vQuotLiftDefEq.rhs.instL [s8L8, s8L1]) (vQuotLiftDefEq.type.instL [s8L8, s8L1]) :=
    .extra (Or.inr List.mem_cons_self) rfl
      (fun l hl => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
                      rcases hl with rfl | rfl <;> trivial)
      (Or.inr ⟨rfl, rfl⟩)
  have hRhsT : HasTypeCastB (fun k => k ≤ 8) budQuot8Top envQuot (fun _ _ _ _ _ _ => False) 0
      (fun _ => 0) [] (vQuotLiftDefEq.rhs.instL [s8L8, s8L1])
      (vQuotLiftDefEq.type.instL [s8L8, s8L1]) := .trans (.symm hEx) hEx
  have hApp1 := IsDefEqCastB.appDF hRhsT hS7
  have hRed1 := hBeta (lps := []) (Δ := .empty) hApp1
  have hRedAll := IsDefEqCastB.appDF (.appDF (.appDF (.appDF (.appDF hRed1 hR7) hS0) hF7) hH7) hS6
  have hEqZ := (isDefEqCastB_evalZ8_sound hRedAll [] .nil).1
  obtain ⟨hZ7, h78, hZ6, h67, hZ0, h01, hZF⟩ := s8_evalZ8_vals
  obtain ⟨hRMem, hFMem, hHMem⟩ := s8_args_mem_z8
  have hZ7' : zSort8 (s8L7.eval (fun _ => 0)) = u8_7 := hZ7
  have hZ6' : zSort8 (s8L6.eval (fun _ => 0)) = u8_6 := hZ6
  have hZ0' : zSort8 (VLevel.zero.eval (fun _ => 0)) = zPS := hZ0
  have hZ8' : zSort8 (s8L8.eval (fun _ => 0)) = u8_8 := by
    change zSort8 8 = u8_8; simp [zSort8, boundedU8]
  have hZ1' : zSort8 (s8L1.eval (fun _ => 0)) = u8_1 := by
    change zSort8 1 = u8_1; simp [zSort8, boundedU8]
  have hLHS : evalZ8 (fun _ => 0) [] (VExpr.apps (vQuotLiftDefEq.rhs.instL [s8L8, s8L1])
      [.sort s8L7, s8R7, .sort .zero, s8F7, s8H7, .sort s8L6]) = zPF := by
    have hRhsZ : evalZ8 (fun _ => 0) [] (vQuotLiftDefEq.rhs.instL [s8L8, s8L1]) = gAlt8 := by
      simp only [vQuotLiftDefEq, VExpr.lams, VExpr.instL, List.foldr_cons, evalZ8,
        VLevel.inst, List.getD_cons_zero, hZ8', zLam8_of_eq rfl]
    simp only [VExpr.apps, List.foldl_cons, List.foldl_nil, evalZ8, hRhsZ, hZ7', hZ0', hZ6']
    unfold gAlt8
    rw [ZFSet.rawApp_rawLam h78, ZFSet.rawApp_rawLam hRMem, ZFSet.rawApp_rawLam h01,
      ZFSet.rawApp_rawLam hFMem, ZFSet.rawApp_rawLam hHMem, ZFSet.rawApp_rawLam h67,
      ite_eq_left rfl]
  have hRHS : evalZ8 (fun _ => 0) [] (VExpr.apps
      (((List.foldr VExpr.lam ((VExpr.bvar 2).app (VExpr.bvar 0))
        [vQuotRelTy, .sort (.param 1), .forallE (.bvar 2) (.bvar 1), vQuotLiftSanity,
          .bvar 4]).instL [s8L8, s8L1]).inst (.sort s8L7) 0)
      [s8R7, .sort .zero, s8F7, s8H7, .sort s8L6]) = zPT := by
    have h1Ne8 : u8_1 ≠ u8_8 := zSort8_ne_u8_8_of_mem (k := 2) (by decide)
      (by simpa [zSort8, boundedU8] using zSort8_succ_mem (k := 1) (by decide))
    have h7Ne8 : u8_7 ≠ u8_8 := zSort8_ne_u8_8_of_mem (k := 8) (by decide)
      (by simpa [zSort8, boundedU8] using h78)
    have hInstE : evalZ8 (fun _ => 0) []
        (((List.foldr VExpr.lam ((VExpr.bvar 2).app (VExpr.bvar 0))
          [vQuotRelTy, .sort (.param 1), .forallE (.bvar 2) (.bvar 1), vQuotLiftSanity,
            .bvar 4]).instL [s8L8, s8L1]).inst (.sort s8L7) 0) =
        evalZ8 (fun _ => 0) [u8_7]
          ((List.foldr VExpr.lam ((VExpr.bvar 2).app (VExpr.bvar 0))
            [vQuotRelTy, .sort (.param 1), .forallE (.bvar 2) (.bvar 1), vQuotLiftSanity,
              .bvar 4]).instL [s8L8, s8L1]) := by
      have h := evalZ8_inst (fun _ => 0)
        ((List.foldr VExpr.lam ((VExpr.bvar 2).app (VExpr.bvar 0))
          [vQuotRelTy, .sort (.param 1), .forallE (.bvar 2) (.bvar 1), vQuotLiftSanity,
            .bvar 4]).instL [s8L8, s8L1]) (.sort s8L7) [] []
      simpa [hZ7] using h
    simp only [VExpr.apps, List.foldl_cons, List.foldl_nil, evalZ8]
    rw [hInstE, hZ0', hZ6']
    simp only [List.foldr_cons, List.foldr_nil, VExpr.instL, vQuotRelTy, vQuotLiftSanity,
      VLevel.inst, evalZ8, List.getD_cons_zero, List.getD_cons_succ, hZ0', hZ1']
    rw [zLam8_of_ne (zPi8_ne_u8_8 _ _), ZFSet.rawApp_rawLam hRMem]
    rw [zLam8_of_ne h1Ne8, ZFSet.rawApp_rawLam h01]
    rw [zLam8_of_ne (zPi8_ne_u8_8 _ _), ZFSet.rawApp_rawLam hFMem,
      zLam8_of_ne (zPi8_ne_u8_8 _ _)]
    have hSanEq2 : zPi8 u8_7 (fun a => zPi8 u8_7 fun b =>
        zPi8 (ZFSet.rawApp (ZFSet.rawApp (evalZ8 (fun _ => 0) [] s8R7) a) b) fun _ =>
          ZFSet.rawApp (ZFSet.rawApp (ZFSet.rawApp (zConst8 vNameEq [s8L1.eval (fun _ => 0)]) zPS)
            (ZFSet.rawApp (evalZ8 (fun _ => 0) [] s8F7) a))
            (ZFSet.rawApp (evalZ8 (fun _ => 0) [] s8F7) b)) =
        zPi8 u8_7 (fun a => zPi8 u8_7 fun b =>
          zPi8 (ZFSet.rawApp (ZFSet.rawApp (evalZ8 (fun _ => 0) [] s8R7) a) b) fun _ =>
            @ite _ (ZFSet.rawApp (evalZ8 (fun _ => 0) [] s8F7) a =
              ZFSet.rawApp (evalZ8 (fun _ => 0) [] s8F7) b) (Classical.propDecidable _) zPT zPF) :=
      zPi8_congr rfl fun a ha => zPi8_congr rfl fun b hb => zPi8_congr rfl fun _ _ => by
        rw [show s8L1.eval (fun _ => 0) = 1 from rfl, zConst8_eq,
          ZFSet.rawApp_rawLam (by simpa [zSort8, boundedU8] using h01),
          ZFSet.rawApp_rawLam (zPi8_app_mem hFMem ha), ZFSet.rawApp_rawLam (zPi8_app_mem hFMem hb)]
    rw [ZFSet.rawApp_rawLam (hSanEq2.symm ▸ hHMem), zLam8_of_ne h7Ne8, ZFSet.rawApp_rawLam h67]
    simpa [evalZ8, hZ6'] using hZF
  change evalZ8 (fun _ => 0) [] (VExpr.apps (vQuotLiftDefEq.rhs.instL [s8L8, s8L1])
      [.sort s8L7, s8R7, .sort .zero, s8F7, s8H7, .sort s8L6]) =
    evalZ8 (fun _ => 0) [] (VExpr.apps
      (((List.foldr VExpr.lam ((VExpr.bvar 2).app (VExpr.bvar 0))
        [vQuotRelTy, .sort (.param 1), .forallE (.bvar 2) (.bvar 1), vQuotLiftSanity,
          .bvar 4]).instL [s8L8, s8L1]).inst (.sort s8L7) 0)
      [s8R7, .sort .zero, s8F7, s8H7, .sort s8L6]) at hEqZ
  rw [hLHS, hRHS] at hEqZ
  exact zPF_ne_zPT_s8 hEqZ

/-- **Zero-Hypothesis `Sort 8` Obstruction (`obstruct_quot_lift_red_sound_sort8`):**
On the exact same `WFStd3CastB (fun k => k ≤ 8) budQuot8Top budQuot8Top envQuot` (even WITH
`budQuot8Top.okDefEq vQuotLiftDefEq [8, 1] = True`!), `Quot.lift.{8, 1} ... (Quot.mk.{8} ...) ≡ f a`
is **UNPROVABLE** — contrasting with `quot_ind_red_sound_of_wf` (via `proofIrrel`), which holds
unconditionally even at `Sort 8`! -/
theorem obstruct_quot_lift_red_sound_sort8 :
    let maj := VExpr.apps (.const vNameQuotMk [s8L8]) [.sort s8L7, s8R7, .sort s8L6]
    WFStd3CastB (fun k => k ≤ 8) budQuot8Top budQuot8Top envQuot (fun _ _ _ _ _ _ => False) ∧
    HasTypeCastB (fun k => k ≤ 8) budQuot8Top envQuot (fun _ _ _ _ _ _ => False) 0 (fun _ => 0) []
      (VExpr.apps (.const vNameQuotLift [s8L8, s8L1])
        [.sort s8L7, s8R7, .sort .zero, s8F7, s8H7, maj]) (.sort .zero) ∧
    ¬ IsDefEqCastB (fun k => k ≤ 8) budQuot8Top envQuot (fun _ _ _ _ _ _ => False) 0 (fun _ => 0) []
      (VExpr.apps (.const vNameQuotLift [s8L8, s8L1])
        [.sort s8L7, s8R7, .sort .zero, s8F7, s8H7, maj])
      (.app s8F7 (.sort s8L6)) (.sort .zero) := by
  intro maj
  obtain ⟨hS7, hR7, hS0, hF7, hH7, hS6⟩ := s8_args_typed
  have hMkC : HasTypeCastB (fun k => k ≤ 8) budQuot8Top envQuot (fun _ _ _ _ _ _ => False) 0
      (fun _ => 0) [] (.const vNameQuotMk [s8L8]) (vQuotMkType.instL [s8L8]) := by
    have hne1 : vNameQuotMk ≠ vNameQuotInd := VName.mkStr2_ne_of_snd_ne (by decide)
    have hne2 : vNameQuotMk ≠ vNameQuotLift := VName.mkStr2_ne_of_snd_ne (by decide)
    have hLk : envQuot.constants vNameQuotMk = some ⟨1, vQuotMkType⟩ := by
      simp [envQuot, VEnv.addQuot, VEnv.addDefEqList, VEnv.addConstRaw, hne1, hne2]
    exact .constDF hLk rfl rfl
      (fun l hl => by simp only [List.mem_singleton] at hl; subst hl; trivial)
      (fun l hl => by simp only [List.mem_singleton] at hl; subst hl; trivial)
      (VLevel.listEquiv_refl _) (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  have hMajT : HasTypeCastB (fun k => k ≤ 8) budQuot8Top envQuot (fun _ _ _ _ _ _ => False) 0
      (fun _ => 0) [] maj (VExpr.apps (.const vNameQuot [s8L8]) [.sort s8L7, s8R7]) :=
    .appDF (.appDF (.appDF hMkC hS7) hR7) hS6
  have hLiftC : HasTypeCastB (fun k => k ≤ 8) budQuot8Top envQuot (fun _ _ _ _ _ _ => False) 0
      (fun _ => 0) [] (.const vNameQuotLift [s8L8, s8L1]) (vQuotLiftType.instL [s8L8, s8L1]) := by
    have hne1 : vNameQuotLift ≠ vNameQuotInd := VName.mkStr2_ne_of_snd_ne (by decide)
    have hLk : envQuot.constants vNameQuotLift = some ⟨2, vQuotLiftType⟩ := by
      simp [envQuot, VEnv.addQuot, VEnv.addDefEqList, VEnv.addConstRaw, hne1]
    exact .constDF hLk rfl rfl
      (fun l hl => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
                      rcases hl with rfl | rfl <;> trivial)
      (fun l hl => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
                      rcases hl with rfl | rfl <;> trivial)
      (VLevel.listEquiv_refl _) (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
  have hAppT : HasTypeCastB (fun k => k ≤ 8) budQuot8Top envQuot (fun _ _ _ _ _ _ => False) 0
      (fun _ => 0) [] (VExpr.apps (.const vNameQuotLift [s8L8, s8L1])
        [.sort s8L7, s8R7, .sort .zero, s8F7, s8H7, maj]) (.sort .zero) :=
    .appDF (.appDF (.appDF (.appDF (.appDF (.appDF hLiftC hS7) hR7) hS0) hF7) hH7) hMajT
  refine ⟨nv_quot8Top_wfStd3CastB, hAppT, fun hRed => ?_⟩
  have hEqZ := (isDefEqCastB_evalZ8_sound hRed [] .nil).1
  obtain ⟨hZ7, h78, hZ6, h67, hZ0, h01, hZF⟩ := s8_evalZ8_vals
  obtain ⟨hRMem, hFMem, hHMem⟩ := s8_args_mem_z8
  have hZ7' : zSort8 (s8L7.eval (fun _ => 0)) = u8_7 := hZ7
  have hZ6' : zSort8 (s8L6.eval (fun _ => 0)) = u8_6 := hZ6
  have hZ0' : zSort8 (VLevel.zero.eval (fun _ => 0)) = zPS := hZ0
  have hMajZ : evalZ8 (fun _ => 0) [] maj = zQClass8 u8_7 (evalZ8 (fun _ => 0) [] s8R7) u8_6 := by
    simp only [maj, VExpr.apps, List.foldl_cons, List.foldl_nil, evalZ8, List.map_cons,
      List.map_nil, hZ7', hZ6']
    have hMk8 : zConst8 vNameQuotMk [s8L8.eval (fun _ => 0)] =
        ZFSet.rawLam u8_8 fun S => ZFSet.rawLam (zPi8 S fun _ => zPi8 S fun _ => zPS) fun r =>
          ZFSet.rawLam S fun a => zQClass8 S r a := by
      rw [show s8L8.eval (fun _ => 0) = 8 from rfl, zConst8_quotMk,
        show zSort8 8 = u8_8 by simp [zSort8, boundedU8]]
    rw [hMk8, ZFSet.rawApp_rawLam h78, ZFSet.rawApp_rawLam hRMem, ZFSet.rawApp_rawLam h67]
  have hLHS : evalZ8 (fun _ => 0) [] (VExpr.apps (.const vNameQuotLift [s8L8, s8L1])
      [.sort s8L7, s8R7, .sort .zero, s8F7, s8H7, maj]) = zPF := by
    have hL81 :
        zConst8 vNameQuotLift ([s8L8, s8L1].map (VLevel.eval (fun _ => 0))) = gAltLift8 := by
      exact zConst8_quotLift_81
    simp only [VExpr.apps, List.foldl_cons, List.foldl_nil, evalZ8, hL81, hZ7', hZ0', hMajZ]
    have hqMem : ZFSet.mem (zQClass8 u8_7 (evalZ8 (fun _ => 0) [] s8R7) u8_6)
        (zQSet8 u8_7 (evalZ8 (fun _ => 0) [] s8R7)) := ZFSet.mem_image.mpr ⟨u8_6, h67, rfl⟩
    unfold gAltLift8
    rw [ZFSet.rawApp_rawLam h78, ZFSet.rawApp_rawLam hRMem, ZFSet.rawApp_rawLam h01,
      ZFSet.rawApp_rawLam hFMem, ZFSet.rawApp_rawLam hHMem,
      ZFSet.rawApp_rawLam hqMem, ite_eq_left rfl]
  rw [hLHS, hZF] at hEqZ
  exact zPF_ne_zPT_s8 hEqZ

/-- **Zero-Hypothesis `Sort 8` `Nat.rec.{8}` Obstruction (`obstruct_lamInv_natRec_sort8`):**
Because `addInductBudget (InBound := fun k => k ≤ 8)` unconditionally accepts `elimUnivOfRec = 8`
on `vNatDecl`'s iota rule `Nat.rec.{8}` (whose outermost lambda domain is `Nat → Sort 8 : Sort 9`),
BOTH `DefEqsLamInvCastB` AND `WhnfRecSpineMetaCastB` are **UNSATISFIABLE (`→ False`)** on `budNat8`
AND on EVERY super-budget `budC` extending `budNat8` (including every `wfStd3CastB_to_cum_sync`
lift!). Purely syntactic proof via `isDefEqCastB_pi_inv_both` + `isDefEqCastB_sort_inv` (`9 ≤ 8`)!
-/
theorem obstruct_lamInv_natRec_sort8 :
    ∀ (budC : VBudget),
      (∀ df us, budNat8.okDefEq df us → budC.okDefEq df us) →
      ¬ DefEqsLamInvCastB (fun k => k ≤ 8) budC envNat (fun _ _ _ _ _ _ => False) ∧
      ∀ (lkenv : LkEnv) (v : Nat → Nat),
        ¬ WhnfRecSpineMetaCastB (fun k => k ≤ 8) budC envNat (fun _ _ _ _ _ _ => False)
            lkenv v := by
  intro budC hSub
  have hAllLams : ∀ {df : VDefEq}, envNat.defeqs df →
      (∃ A b, df.lhs = .lam A b) ∧ (∃ A b, df.rhs = .lam A b) := by
    intro df hdf
    rw [show envNat = vNatDecl.addInduct envQuot from rfl, addInduct_defeqs_iff] at hdf
    rcases hdf with hQ | hNat
    · simp only [envQuot, VEnv.addQuot, VEnv.addDefEqList, VEnv.addConstRaw, List.mem_cons,
        List.not_mem_nil, or_false] at hQ
      rcases hQ with hEq | rfl | rfl
      · rw [show envEq = vEqDecl.addInduct VEnv.empty from rfl, addInduct_defeqs_iff] at hEq
        rcases hEq with hE | hEqDF
        · exact False.elim hE
        · have hEqA := vEqDecl_defeqs_simp_s8.1
          rw [hEqA] at hEqDF
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hEqDF
          rcases hEqDF with rfl | rfl <;> exact ⟨⟨_, _, rfl⟩, ⟨_, _, rfl⟩⟩
      · exact ⟨⟨_, _, rfl⟩, ⟨_, _, rfl⟩⟩
      · exact ⟨⟨_, _, rfl⟩, ⟨_, _, rfl⟩⟩
    · have hNatA : vNatDecl.allDefEqs =
          [vNatDecl.mkIotaDefEq 0 0 (vNatDecl.types[0]'(by decide))
            ((vNatDecl.types[0]'(by decide)).ctors[0]'(by decide)),
           vNatDecl.mkIotaDefEq 0 1 (vNatDecl.types[0]'(by decide))
            ((vNatDecl.types[0]'(by decide)).ctors[1]'(by decide))] := by
        have hI : vNatDecl.iotaDefEqs =
            [vNatDecl.mkIotaDefEq 0 0 (vNatDecl.types[0]'(by decide))
              ((vNatDecl.types[0]'(by decide)).ctors[0]'(by decide)),
             vNatDecl.mkIotaDefEq 0 1 (vNatDecl.types[0]'(by decide))
              ((vNatDecl.types[0]'(by decide)).ctors[1]'(by decide))] := rfl
        unfold VInductDecl.allDefEqs; rw [hI]
        simp [VInductDecl.unitEqDefEq?, VInductDecl.isUnitStruct, VInductDecl.structEtaDefEq?,
          VInductDecl.isNonRecStruct, VInductDecl.kDefEq?, VInductDecl.projRedDefEqs, vNatDecl]
      rw [hNatA] at hNat; simp only [List.mem_cons, List.not_mem_nil, or_false] at hNat
      rcases hNat with rfl | rfl <;> exact ⟨⟨_, _, rfl⟩, ⟨_, _, rfl⟩⟩
  have hPiInv : DefEqsPiInvCastB (fun k => k ≤ 8) budC envNat (fun _ _ _ _ _ _ => False) :=
    fun df _ hd _ _ => by
      obtain ⟨⟨_, _, hL⟩, ⟨_, _, hR⟩⟩ := hAllLams hd
      rw [hL, hR]; exact ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
  have hSortInv : DefEqsSortInvCastB (fun k => k ≤ 8) budC envNat :=
    fun df _ hd _ _ => by
      obtain ⟨⟨_, _, hL⟩, ⟨_, _, hR⟩⟩ := hAllLams hd
      rw [hL, hR]; exact ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
  have hcl : envNat.Closed :=
    (VEnv.WFStd3.decl (d := .induct vNatDecl) nv_quot_wfStd3 trivial
      (.induct vNatDecl_wf)).toWF.closed
  let df0 := vNatDecl.mkIotaDefEq 0 0 (vNatDecl.types[0]'(by decide))
    ((vNatDecl.types[0]'(by decide)).ctors[0]'(by decide))
  have hMemIota : df0 ∈ vNatDecl.iotaDefEqs :=
    mkIotaDefEq_mem_iotaDefEqs (decl := vNatDecl) (d := 0) (ci := 0) (by decide) (by decide)
  have hMemAll : df0 ∈ vNatDecl.allDefEqs := by
    simp only [VInductDecl.allDefEqs, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl hMemIota)))
  have hDef0 : envNat.defeqs df0 :=
    (addInduct_defeqs_iff vNatDecl envQuot df0).mpr (Or.inr hMemAll)
  have hOk8 : budC.okDefEq df0 [8] := by
    apply hSub; dsimp only [budNat8, addInductBudget]
    rw [ite_eq_left (Or.inl hMemIota)]; exact ⟨trivial, by decide⟩
  have hLhs0 : ∃ b0, df0.lhs = .lam (.forallE (.const vNameNat []) (.sort (.param 0))) b0 :=
    ⟨_, rfl⟩
  obtain ⟨b0, hb0⟩ := hLhs0
  have hContra : ∀ (v : Nat → Nat),
      (∀ {U Γ A b T}, HasTypeCastB (fun k => k ≤ 8) budC envNat (fun _ _ _ _ _ _ => False)
          U v Γ (.lam A b) T →
        ∃ uA B, uA.eval v ≤ 8 ∧
          HasTypeCastB (fun k => k ≤ 8) budC envNat (fun _ _ _ _ _ _ => False) U v Γ A (.sort uA) ∧
          HasTypeCastB (fun k => k ≤ 8) budC envNat (fun _ _ _ _ _ _ => False)
            U v (A :: Γ) b B) → False := by
    intro v hLamInv
    have hEx : IsDefEqCastB (fun k => k ≤ 8) budC envNat (fun _ _ _ _ _ _ => False) 0 v []
        (df0.lhs.instL [s8L8]) (df0.rhs.instL [s8L8]) (df0.type.instL [s8L8]) :=
      .extra hDef0 rfl
        (fun l hl => by simp only [List.mem_singleton] at hl; subst hl; trivial)
        (by simpa [s8L8, s8L7, s8L6, VLevel.eval] using hOk8)
    have hT : HasTypeCastB (fun k => k ≤ 8) budC envNat (fun _ _ _ _ _ _ => False) 0 v []
        (.lam (.forallE (.const vNameNat []) (.sort s8L8)) (b0.instL [s8L8]))
        (df0.type.instL [s8L8]) := by
      have h1 := IsDefEqCastB.trans hEx (.symm hEx)
      simpa [HasTypeCastB, hb0, VExpr.instL, VLevel.inst] using h1
    obtain ⟨uA, _, _, hDomT, _⟩ := hLamInv hT
    obtain ⟨_, uB, _, _, _, hSort8T⟩ :=
      (isDefEqCastB_pi_inv_both hcl hPiInv (fun h => nomatch h) hDomT).1 _ _ rfl
    have h9le8 := isDefEqCastB_sort_inv hSortInv hSort8T
    simp [s8L8, s8L7, s8L6, VLevel.eval] at h9le8
  refine ⟨fun hDefLam => hContra (fun _ => 0) fun h =>
      isDefEqCastB_lam_inv hcl hDefLam (fun h' => nomatch h') h,
    fun _ v hSpine => hContra v fun h => hSpine.lam_inv h⟩

/-- **Zero-Hypothesis `Sort 8` `Eq.rec.{8, 0}` Obstruction (`obstruct_lamInv_eqRec_sort8`):**
Even on minimal `envEq` (`budEq8` and EVERY super-budget `budC ≥ budEq8`), `addInductBudget
(InBound := fun k => k ≤ 8)` budgets `Eq.rec.{8, 0}` whose 3rd lambda domain is
`(b : α) → Eq.{0} α a b → Sort 8 : Sort 9`, refuting `WhnfRecSpineMetaCastB` (and hence any
unrestricted `lam_inv`) purely syntactically (`9 ≤ 8 → False`)! -/
theorem obstruct_lamInv_eqRec_sort8 :
    ∀ (budC : VBudget),
      (∀ df us, budEq8.okDefEq df us → budC.okDefEq df us) →
      ∀ (lkenv : LkEnv) (v : Nat → Nat),
        ¬ WhnfRecSpineMetaCastB (fun k => k ≤ 8) budC envEq (fun _ _ _ _ _ _ => False)
            lkenv v := by
  intro budC hSub _ v hSpine
  have hAllLams : ∀ {df : VDefEq}, envEq.defeqs df →
      (∃ A b, df.lhs = .lam A b) ∧ (∃ A b, df.rhs = .lam A b) := by
    intro df hdf
    rw [show envEq = vEqDecl.addInduct VEnv.empty from rfl, addInduct_defeqs_iff] at hdf
    rcases hdf with hE | hEqDF
    · exact False.elim hE
    · rw [vEqDecl_defeqs_simp_s8.1] at hEqDF
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hEqDF
      rcases hEqDF with rfl | rfl <;> exact ⟨⟨_, _, rfl⟩, ⟨_, _, rfl⟩⟩
  have hPiInv : DefEqsPiInvCastB (fun k => k ≤ 8) budC envEq (fun _ _ _ _ _ _ => False) :=
    fun df _ hd _ _ => by
      obtain ⟨⟨_, _, hL⟩, ⟨_, _, hR⟩⟩ := hAllLams hd
      rw [hL, hR]; exact ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
  have hSortInv : DefEqsSortInvCastB (fun k => k ≤ 8) budC envEq :=
    fun df _ hd _ _ => by
      obtain ⟨⟨_, _, hL⟩, ⟨_, _, hR⟩⟩ := hAllLams hd
      rw [hL, hR]; exact ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
  have hcl : envEq.Closed :=
    (VEnv.WFStd3.decl (d := .induct vEqDecl) .empty trivial (.induct vEqDecl_wf)).toWF.closed
  let df0 := vEqDecl.mkIotaDefEq 0 0 (vEqDecl.types[0]'(by decide))
    ((vEqDecl.types[0]'(by decide)).ctors[0]'(by decide))
  have hMemIota : df0 ∈ vEqDecl.iotaDefEqs :=
    mkIotaDefEq_mem_iotaDefEqs (decl := vEqDecl) (d := 0) (ci := 0) (by decide) (by decide)
  have hMemAll : df0 ∈ vEqDecl.allDefEqs := by
    simp only [VInductDecl.allDefEqs, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl hMemIota)))
  have hDef0 : envEq.defeqs df0 :=
    (addInduct_defeqs_iff vEqDecl VEnv.empty df0).mpr (Or.inr hMemAll)
  have hOk80 : budC.okDefEq df0 [8, 0] := by
    apply hSub; dsimp only [budEq8, addInductBudget]
    rw [ite_eq_left (Or.inl hMemIota)]
    exact ⟨fun u hu => by simp [usIndOfRec, vEqDecl] at hu; subst hu; decide, by decide⟩
  have hEx : IsDefEqCastB (fun k => k ≤ 8) budC envEq (fun _ _ _ _ _ _ => False) 0 v []
      (df0.lhs.instL [s8L8, .zero]) (df0.rhs.instL [s8L8, .zero])
      (df0.type.instL [s8L8, .zero]) :=
    .extra hDef0 rfl
      (fun l hl => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
                      rcases hl with rfl | rfl <;> trivial)
      (by simpa [s8L8, s8L7, s8L6, VLevel.eval] using hOk80)
  have hT1 : HasTypeCastB (fun k => k ≤ 8) budC envEq (fun _ _ _ _ _ _ => False) 0 v []
      (df0.lhs.instL [s8L8, .zero]) (df0.type.instL [s8L8, .zero]) := .trans hEx (.symm hEx)
  rw [vEqDecl_defeqs_simp_s8.2.1] at hT1
  simp only [VExpr.lams, List.foldr_cons, List.foldr_nil, VExpr.instL, VLevel.inst,
    List.getD_cons_zero, List.getD_cons_succ] at hT1
  obtain ⟨_, _, _, _, hT2⟩ := hSpine.lam_inv hT1
  obtain ⟨_, _, _, _, hT3⟩ := hSpine.lam_inv hT2
  obtain ⟨_, _, _, hDom3, _⟩ := hSpine.lam_inv hT3
  obtain ⟨_, _, _, _, _, hDom3b⟩ :=
    (isDefEqCastB_pi_inv_both hcl hPiInv (fun h => nomatch h) hDom3).1 _ _ rfl
  obtain ⟨_, _, _, _, _, hSort8T⟩ :=
    (isDefEqCastB_pi_inv_both hcl hPiInv (fun h => nomatch h) hDom3b).1 _ _ rfl
  have h9le8 := isDefEqCastB_sort_inv hSortInv hSort8T
  simp [s8L8, s8L7, s8L6, VLevel.eval] at h9le8

end

-- Direct `#assert_std3` on 100% of public declarations!
#assert_std3 budQuot8Top
#assert_std3 nv_quot8Top_wfStd3CastB
#assert_std3 s8L1
#assert_std3 s8L6
#assert_std3 s8L7
#assert_std3 s8L8
#assert_std3 s8PFalse
#assert_std3 s8PTrue
#assert_std3 s8R7
#assert_std3 s8F7
#assert_std3 s8H7
#assert_std3 obstruct_betaOneSoundCastB_quot_sort8
#assert_std3 obstruct_quot_lift_red_sound_sort8
#assert_std3 obstruct_lamInv_natRec_sort8
#assert_std3 obstruct_lamInv_eqRec_sort8

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaWhnfRecObsSort8
