/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreEntry7Stages
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalcExt.OomFrame
import LeanQbe.T.Logic.FrameCalcExt.GrindPacks
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 Inductive Loop Stages Base: CPS Lifting, `lkIndPreK` Unwrap/Enter, & Loop State
(`SingleFile/UnivIndStagesLoops7Base`)

Architecture-free (`0` ISA imports `#eval` guard, `0` `@[extern]`, `0` `unsafe`, `0`
`maxHeartbeats`, `<= std3`, `100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`)
foundational shard for discharging the compiled C0 mutating loop stages (`2`, `3`, `7`–`12`) of
`SfIndCoreStagesInner7` (`UnivAddIndCoreEntry7Stages`) over `lkIndPreK`:

1. **Cell-Agreement & Fixed-Domain Update Primitives**:
   - `sfLoopCell8_agree`, `sfLoopCell32_agree`, `sfLoopCell64_agree`,
     `sfLoopCell8_write_frame`, `sfLoopCell32_write_frame`, `sfLoopCell64_write_frame`.
2. **Exact CPS Monotonicity & Conjunction-Lifting Combinators (`InductiveWp5` & `InductiveWp6`)**:
   - `wp5_mRd_lift`, `wp5_mRd64_pin`, `wp5_mWr_lift`, `wp5_mWr64_update`, `wp5_mGuard64_lift`,
     `wp5_mFuel_lift`, `wp5_cCall_mono`, `wp5_cCall1_mono`, `wp5_cDec_mono`.
   - `wp6_mRd64_lift`, `wp6_mRd64_pin`, `wp6_mRd32_lift`, `wp6_mRd32_pin`, `wp6_mWr64_lift`,
     `wp6_mWr64_update`, `wp6_cCall_mono`, `wp6_cCall1_mono`, `wp6_cCall0_mono`,
     `wp6_cDec_mono`, `wp6_cDecs_mono`, `wp6_cTryV_mono`, `wp6_cTryE_mono`,
     `wp6_cAdopt_mono`, `wp6_cVecDel_mono`, `wp6_cEraseVec_mono`.
3. **Exact `t_kernel_rfl` Unwrap & Enter Lemmas on `lkIndPreK 28/29/30/32/33/35/36/38/39`**:
   - Generic `lkIndPreK_unwrap_w4_loops` / `lkIndPreK_enter_w4_loops` for `lkIndWp4CertSpecs`,
     plus direct unwrap/enter theorems for inner loop callees (`lean__add_inductive_fn__is_rec`
     at `lkIndPreK 35` and `lkIndPreK 30`, `lk_ind_has_ind_occ` at `lkIndPreK 29`,
     `lean__add_inductive_fn__add_const_tracked` at `lkIndPreK 30/33/38`,
     `lean__add_inductive_fn__declare_inductive_types_as_axioms` at `lkIndPreK 32`,
     `lean__add_inductive_fn__mk_rec_rules` at `lkIndPreK 38`, `lk_dec` and
     `c0_mheap_malloc` at any loop prefix `k ≤ 39`).
4. **Compositional `LkIndState` Loop Frame (`LkIndStateSnap`, `LkIndLoopStageSpec`,
   `SfIndLoopStages8`)**:
   - Compatible with `lkIndState288Mem` and `SfIndStateOwned` from `UnivAddIndCoreEntry7Stages`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndStagesLoops7Base

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Cert
open LeanQbe.T.Examples.LeanKernel.Core.FullCert
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs
open LeanQbe.T.Examples.LeanKernel.Env
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Decl
open LeanQbe.T.Examples.LeanKernel.Env.QuotProofs (lkCps lkCps_mono SpecMono)
open LeanQbe.T.Examples.LeanKernel.Env.ProofsDecl
open LeanQbe.T.Examples.LeanKernel.Env.Inductive
open LeanQbe.T.Examples.LeanKernel.Env.InductiveProofs
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp2
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp3
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp4
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp5
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp6
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp7
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndSnapWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreSoundBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreEntry7Base
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreEntry7Stages
open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivIndStagesLoops7Base leaked arch imports: {arch.toList}"

local notation "ty1" => ([i64] : List Ty)
local notation "ty2" => ([i64, i64] : List Ty)
local notation "ty3" => ([i64, i64, i64] : List Ty)
local notation "ty4" => ([i64, i64, i64, i64] : List Ty)
local notation "ty5" => ([i64, i64, i64, i64, i64] : List Ty)
local notation "ty6" => ([i64, i64, i64, i64, i64, i64] : List Ty)
local notation "tyExpV" => ([Ty.bool, i32] : List Ty)
local notation "tyExpB" => ([Ty.bool, Ty.bool, i32] : List Ty)
local notation "tyExpE" => ([Ty.bool, i64, i32] : List Ty)

/-! ## Private Fast Table & `envFold` Extraction Helpers -/

private theorem list_not_mem_of_any_false_l7 {fs : List Fn} {nm : Sym}
    (h : (fs.any fun g => g.name == nm) = false) : nm ∉ fs.map Fn.name := by
  intro hm; obtain ⟨g, hg, hEq⟩ := List.mem_map.mp hm
  have ht : (fs.any fun x => x.name == nm) = true :=
    List.any_eq_true.mpr ⟨g, hg, beq_iff_eq.mpr hEq⟩
  rw [ht] at h; cases h

private theorem list_mem_of_any_true_l7 {fs : List Fn} {nm : Sym}
    (h : (fs.any fun g => g.name == nm) = true) : nm ∈ fs.map Fn.name := by
  obtain ⟨g, hg, hEq⟩ := List.any_eq_true.mp h
  exact List.mem_map.mpr ⟨g, hg, beq_iff_eq.mp hEq⟩

private theorem sym_not_mem_of_any_false_l7 {ns : List Sym} {nm : Sym}
    (h : (ns.any fun x => x == nm) = false) : nm ∉ ns := by
  intro hm
  have ht : (ns.any fun x => x == nm) = true := List.any_eq_true.mpr ⟨nm, hm, beq_self_eq_true _⟩
  rw [ht] at h; cases h

private theorem ofTable_extract_l7 {tbl : List SpecEntry} {e : SpecEntry}
    {xs : Tup Val e.as} {m0 : Mem 64} {Q0 : Post e.rs} {X0 : XPost}
    (hnd : (tbl.map (·.name)).Nodup) (hm : e ∈ tbl)
    (ht : Env.ofTable tbl e.name e.as e.rs xs m0 Q0 X0) : e.eff xs m0 Q0 X0 := by
  induction tbl with
  | nil => cases hm
  | cons _ _ ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hm with rfl | hm'
    · rcases ht with ⟨_, hc⟩ | ⟨hne, _⟩; exact hc; exact False.elim (hne ⟨rfl, rfl, rfl⟩)
    · rcases ht with ⟨⟨heq, _, _⟩, _⟩ | ⟨_, h2⟩
      · exact False.elim (hnd.1 (heq ▸ List.mem_map_of_mem hm'))
      · exact ih hnd.2 hm' h2

private theorem ofTable_enter_l7 {tbl : List SpecEntry} {e : SpecEntry}
    {xs : Tup Val e.as} {m0 : Mem 64} {Q0 : Post e.rs} {X0 : XPost}
    (hnd : (tbl.map (·.name)).Nodup) (hm : e ∈ tbl)
    (h : e.eff xs m0 Q0 X0) : Env.ofTable tbl e.name e.as e.rs xs m0 Q0 X0 := by
  induction tbl with
  | nil => cases hm
  | cons _ _ ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hm with rfl | hm'
    · exact Or.inl ⟨⟨rfl, rfl, rfl⟩, h⟩
    · exact Or.inr ⟨fun ⟨heq, _, _⟩ => hnd.1 (heq ▸ List.mem_map_of_mem hm'), ih hnd.2 hm'⟩

private theorem nodup_of_sigs_l7 {m : Module} {tbl : List SpecEntry}
    (hac : m.checkAcyclicTrie = true) (hsigs : tbl.map SpecEntry.sig = m.fns.map Fn.sig) :
    (tbl.map (·.name)).Nodup :=
  nodup_of_checkAcyclicTrie hac
    (by have h := congrArg (List.map Prod.fst) hsigs
        simpa only [List.map_map, Function.comp_def, SpecEntry.sig, Fn.sig] using h)

private theorem envFoldI_append_cons_l7 (Γ₀ : Env) (pre post : List Env.InductiveWp5.EnvStep)
    (s : Env.InductiveWp5.EnvStep) :
    Env.InductiveWp5.envFold Γ₀ (pre ++ s :: post) =
      Env.InductiveWp5.envFold
        (Env.InductiveWp5.envBind (Env.InductiveWp5.envFold Γ₀ pre) s.fn.name s.fn.as s.fn.rs
          (s.mkSpec (Env.InductiveWp5.envFold Γ₀ pre)))
        post := by
  induction pre generalizing Γ₀ with
  | nil => rfl
  | cons x xs ih => exact ih _

private theorem envFold_extract_i_l7 {Γ₀ : Env} {pre post : List Env.InductiveWp5.EnvStep}
    {s : Env.InductiveWp5.EnvStep} (hni : s.fn.name ∉ post.map (·.fn.name))
    {xs : Tup Val s.fn.as} {m : Mem 64} {Q : Post s.fn.rs} {X : XPost}
    (h : Env.InductiveWp5.envFold Γ₀ (pre ++ s :: post) s.fn.name s.fn.as s.fn.rs xs m Q X) :
    ∃ Q' : Post s.fn.rs,
      s.mkSpec (Env.InductiveWp5.envFold Γ₀ pre) xs m Q' (fun _ _ _ _ => False) ∧
      ∀ r m', Q' r m' → Q r m' := by
  rw [envFoldI_append_cons_l7,
    Env.InductiveWp5.envFold_notin _ post s.fn.name s.fn.as s.fn.rs hni] at h
  dsimp only [Env.InductiveWp5.envBind] at h
  simp only [and_self, ↓reduceDIte] at h
  exact h

private theorem envFold_enter_i_l7 {Γ₀ : Env} {pre post : List Env.InductiveWp5.EnvStep}
    {s : Env.InductiveWp5.EnvStep} (hni : s.fn.name ∉ post.map (·.fn.name))
    {xs : Tup Val s.fn.as} {m : Mem 64} {Q : Post s.fn.rs} {X : XPost}
    (h : s.mkSpec (Env.InductiveWp5.envFold Γ₀ pre) xs m Q (fun _ _ _ _ => False)) :
    Env.InductiveWp5.envFold Γ₀ (pre ++ s :: post) s.fn.name s.fn.as s.fn.rs xs m Q X := by
  rw [envFoldI_append_cons_l7,
    Env.InductiveWp5.envFold_notin _ post s.fn.name s.fn.as s.fn.rs hni]
  dsimp only [Env.InductiveWp5.envBind]
  simp only [and_self, ↓reduceDIte]
  exact ⟨Q, h, fun _ _ hx => hx⟩

private theorem lkIndSteps_all_names_l7 (Ψ : CodeSpecEnv) :
    (lkIndSteps Ψ).map (·.fn.name) = (lkIndDecl6_fns ++ lkIndRem37_fns).map Fn.name := by
  change (lkIndSteps Ψ).map (Fn.name ∘ Env.InductiveWp5.EnvStep.fn) = _
  rw [← List.map_map]; rfl

private theorem lkIndSteps_drop_take_names_l7 (Ψ : CodeSpecEnv) (d t : Nat) :
    (((lkIndSteps Ψ).take t).drop d).map (·.fn.name) =
      (((lkIndDecl6_fns ++ lkIndRem37_fns).take t).drop d).map Fn.name := by
  rw [List.map_drop, List.map_take, lkIndSteps_all_names_l7, ← List.map_take, ← List.map_drop]

private theorem lkIndSteps_take_names_l7 (Ψ : CodeSpecEnv) (t : Nat) :
    ((lkIndSteps Ψ).take t).map (·.fn.name) =
      ((lkIndDecl6_fns ++ lkIndRem37_fns).take t).map Fn.name := by
  simpa using lkIndSteps_drop_take_names_l7 Ψ 0 t

private theorem mem_indWp4_of_coreCert_l7 {e : SpecEntry} (h : e ∈ lkCoreCertSpecs) :
    e ∈ lkIndWp4CertSpecs := by
  dsimp only [lkIndWp4CertSpecs, lkIndWpCertSpecs, lkIndCoreCertSpecs]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ h)))

private theorem mem_coreCert_dec_l7 :
    ⟨"lk_dec", ty2, [i32], lkDecCoreSpec, false⟩ ∈ lkCoreCertSpecs := by
  dsimp only [lkCoreCertSpecs]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_right _ (List.mem_of_getElem? (i := 11) rfl))))

private theorem mem_coreCert_malloc_l7 :
    ⟨"c0_mheap_malloc", ty2, ty1, c0MheapMallocSpec, false⟩ ∈ lkCoreCertSpecs := by
  dsimp only [lkCoreCertSpecs]
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ ?_)))
  dsimp only [multiHeapSpecs]
  exact List.mem_append_right _ (List.mem_of_getElem? (i := 3) rfl)

private theorem hasFixedDom_cell8_l7 (a : BitVec 64) (v : BitVec 8) :
    HasFixedDom (cell (t := i8) a v) (fun k => ∃ i < 1, k = a + BitVec.ofNat 64 i) :=
  hasFixedDom_cell (t := i8) a v

private theorem hasFixedDom_cell32_l7 (a : BitVec 64) (v : BitVec 32) :
    HasFixedDom (cell (t := i32) a v) (fun k => ∃ i < 4, k = a + BitVec.ofNat 64 i) :=
  hasFixedDom_cell (t := i32) a v

public section

/-! ## 1. Cell-Agreement & Fixed-Domain Update Primitives -/

/-- Two `cell (t := i8) a` footprints in the same `Mem 64` hold equal bytes. -/
theorem sfLoopCell8_agree {a : BitVec 64} {v1 v2 : BitVec 8} {R1 R2 : Mem 64 → Prop} {m : Mem 64}
    (h1 : (cell (t := i8) a v1 ⋆ R1) m) (h2 : (cell (t := i8) a v2 ⋆ R2) m) : v1 = v2 :=
  Option.some.inj ((loadVal_cell (by decide) h1).symm.trans (loadVal_cell (by decide) h2))

/-- Two `cell (t := i32) a` footprints in the same `Mem 64` hold equal `32`-bit values. -/
theorem sfLoopCell32_agree {a : BitVec 64} {v1 v2 : BitVec 32} {R1 R2 : Mem 64 → Prop} {m : Mem 64}
    (h1 : (cell (t := i32) a v1 ⋆ R1) m) (h2 : (cell (t := i32) a v2 ⋆ R2) m) : v1 = v2 :=
  sfCell32_agree h1 h2

/-- Two `cell64 a` footprints in the same `Mem 64` hold equal `64`-bit values. -/
theorem sfLoopCell64_agree {a v1 v2 : BitVec 64} {R1 R2 : Mem 64 → Prop} {m : Mem 64}
    (h1 : (cell64 a v1 ⋆ R1) m) (h2 : (cell64 a v2 ⋆ R2) m) : v1 = v2 :=
  sfCell64_agree h1 h2

/-- Fixed-domain frame update for an `8`-bit cell write. -/
theorem sfLoopCell8_write_frame {a : BitVec 64} {old1 old2 v : BitVec 8}
    {P R : Mem 64 → Prop} {m : Mem 64}
    (hP : (cell (t := i8) a old1 ⋆ P) m) (hR : (cell (t := i8) a old2 ⋆ R) m) :
    old1 = old2 ∧
    ∃ R' : Mem 64 → Prop, (cell (t := i8) a old1 ⋆ R') m ∧
      ∀ m', (cell (t := i8) a v ⋆ R') m' →
        (cell (t := i8) a v ⋆ R) m' ∧ (cell (t := i8) a v ⋆ P) m' := by
  have heq := sfLoopCell8_agree hP hR; subst old2
  obtain ⟨mP, hmP, hPmP⟩ := sep_tighten_r hP
  obtain ⟨mR, hmR, hRmR⟩ := sep_tighten_r hR
  have hmEq : mP = mR := sep_fixedDom_cancel (hasFixedDom_cell8_l7 a old1)
    (hasFixedDom_cell8_l7 a old1) hmP hmR
  refine ⟨rfl, Eq mP, hmP, fun m' hm' => ?_⟩
  exact ⟨sep_mono_r (fun _ h => h ▸ (hmEq ▸ hRmR)) hm',
    sep_mono_r (fun _ h => h ▸ hPmP) hm'⟩

/-- Fixed-domain frame update for a `32`-bit cell write. -/
theorem sfLoopCell32_write_frame {a : BitVec 64} {old1 old2 v : BitVec 32}
    {P R : Mem 64 → Prop} {m : Mem 64}
    (hP : (cell (t := i32) a old1 ⋆ P) m) (hR : (cell (t := i32) a old2 ⋆ R) m) :
    old1 = old2 ∧
    ∃ R' : Mem 64 → Prop, (cell (t := i32) a old1 ⋆ R') m ∧
      ∀ m', (cell (t := i32) a v ⋆ R') m' →
        (cell (t := i32) a v ⋆ R) m' ∧ (cell (t := i32) a v ⋆ P) m' := by
  have heq := sfLoopCell32_agree hP hR; subst old2
  obtain ⟨mP, hmP, hPmP⟩ := sep_tighten_r hP
  obtain ⟨mR, hmR, hRmR⟩ := sep_tighten_r hR
  have hmEq : mP = mR := sep_fixedDom_cancel (hasFixedDom_cell32_l7 a old1)
    (hasFixedDom_cell32_l7 a old1) hmP hmR
  refine ⟨rfl, Eq mP, hmP, fun m' hm' => ?_⟩
  exact ⟨sep_mono_r (fun _ h => h ▸ (hmEq ▸ hRmR)) hm',
    sep_mono_r (fun _ h => h ▸ hPmP) hm'⟩

/-- Fixed-domain frame update for a `64`-bit cell write. -/
theorem sfLoopCell64_write_frame {a old1 old2 v : BitVec 64}
    {P R : Mem 64 → Prop} {m : Mem 64}
    (hP : (cell64 a old1 ⋆ P) m) (hR : (cell64 a old2 ⋆ R) m) :
    old1 = old2 ∧
    ∃ R' : Mem 64 → Prop, (cell64 a old1 ⋆ R') m ∧
      ∀ m', (cell64 a v ⋆ R') m' → (cell64 a v ⋆ R) m' ∧ (cell64 a v ⋆ P) m' := by
  have heq := sfLoopCell64_agree hP hR; subst old2
  obtain ⟨mP, hmP, hPmP⟩ := sep_tighten_r hP
  obtain ⟨mR, hmR, hRmR⟩ := sep_tighten_r hR
  have hmEq : mP = mR := sep_fixedDom_cancel (hasFixedDom_cell64 a old1)
    (hasFixedDom_cell64 a old1) hmP hmR
  refine ⟨rfl, Eq mP, hmP, fun m' hm' => ?_⟩
  exact ⟨sep_mono_r (fun _ h => h ▸ (hmEq ▸ hRmR)) hm',
    sep_mono_r (fun _ h => h ▸ hPmP) hm'⟩

/-! ## 2. CPS Monotonicity & Conjunction-Lifting Combinators (`InductiveWp5` & `InductiveWp6`) -/

/-- `InductiveWp5.mRd` monotonicity in the continuation `k`. -/
theorem wp5_mRd_lift {t : Ty} {a : BitVec 64} {k1 k2 : Val t → Mem 64 → Prop} {m : Mem 64}
    (h : Env.InductiveWp5.mRd t a k1 m)
    (himp : ∀ v, (∃ R, (cell (t := t) a v ⋆ R) m) → k1 v m → k2 v m) :
    Env.InductiveWp5.mRd t a k2 m := by
  rcases h with ⟨v, R, hm, hk⟩
  exact ⟨v, R, hm, himp v ⟨R, hm⟩ hk⟩

/-- Pin an `InductiveWp5.mRd64` value against a known `cell64 a v ⋆ P` witness. -/
theorem wp5_mRd64_pin {a v : BitVec 64} {P : Mem 64 → Prop} {k1 k2 : BitVec 64 → Mem 64 → Prop}
    {m : Mem 64} (hP : (cell64 a v ⋆ P) m)
    (h : Env.InductiveWp5.mRd64 a k1 m) (himp : k1 v m → k2 v m) :
    Env.InductiveWp5.mRd64 a k2 m := by
  rcases h with ⟨v', R, hm, hk⟩
  have hv : v' = v := sfLoopCell64_agree hm hP
  subst v'; exact ⟨v, R, hm, himp hk⟩

/-- `InductiveWp5.mWr` monotonicity in the continuation `k`. -/
theorem wp5_mWr_lift {t : Ty} {a : BitVec 64} {v : Val t} {k1 k2 : Mem 64 → Prop} {m : Mem 64}
    (h : Env.InductiveWp5.mWr t a v k1 m) (himp : ∀ m', k1 m' → k2 m') :
    Env.InductiveWp5.mWr t a v k2 m := by
  rcases h with ⟨old, R, hm, hk⟩
  exact ⟨old, R, hm, fun m' hm' => himp m' (hk m' hm')⟩

/-- Exact frame-preserving `InductiveWp5.mWr64` update on `cell64 a old ⋆ P`. -/
theorem wp5_mWr64_update {a old v : BitVec 64} {P k1 k2 : Mem 64 → Prop} {m : Mem 64}
    (hP : (cell64 a old ⋆ P) m) (h : Env.InductiveWp5.mWr64 a v k1 m)
    (himp : ∀ m', (cell64 a v ⋆ P) m' → k1 m' → k2 m') :
    Env.InductiveWp5.mWr64 a v k2 m := by
  rcases h with ⟨old', R, hm, hk⟩
  obtain ⟨heq, R', hm', hupd⟩ := sfLoopCell64_write_frame hP hm
  cases heq
  exact ⟨_, R', hm', fun m' h' =>
    let ⟨hR', hP'⟩ := hupd m' h'
    himp m' hP' (hk m' hR')⟩

/-- `InductiveWp5.mGuard64` monotonicity in the continuation `k`. -/
theorem wp5_mGuard64_lift {a : BitVec 64} {p : BitVec 64 → Prop} {k1 k2 : Mem 64 → Prop}
    {m : Mem 64}
    (h : Env.InductiveWp5.mGuard64 a p k1 m)
    (himp : (∃ v R, (cell64 a v ⋆ R) m ∧ p v) → k1 m → k2 m) :
    Env.InductiveWp5.mGuard64 a p k2 m := by
  rcases h with ⟨v, R, hm, hp, hk⟩
  exact ⟨v, R, hm, hp, himp ⟨v, R, hm, hp⟩ hk⟩

/-- `InductiveWp5.mFuel` monotonicity in the fuel predicate. -/
theorem wp5_mFuel_lift {P1 P2 : Nat → Mem 64 → Prop} {m : Mem 64}
    (h : Env.InductiveWp5.mFuel P1 m) (himp : ∀ n, P1 n m → P2 n m) :
    Env.InductiveWp5.mFuel P2 m := by
  rcases h with ⟨n, hn⟩; exact ⟨n, himp n hn⟩

/-- `InductiveWp5.cCall` postcondition monotonicity. -/
theorem wp5_cCall_mono {Γc : Env} {f : Sym} {as bs : List Ty} {xs : Tup Val as}
    {k1 k2 : Post bs} {m : Mem 64} (h : Env.InductiveWp5.cCall Γc f as bs xs k1 m)
    (himp : ∀ r m', k1 r m' → k2 r m') : Env.InductiveWp5.cCall Γc f as bs xs k2 m := by
  rcases h with ⟨Q', hc, hQ⟩; exact ⟨Q', hc, fun r m' hq => himp r m' (hQ r m' hq)⟩

/-- `InductiveWp5.cCall1` postcondition monotonicity. -/
theorem wp5_cCall1_mono {Γc : Env} {f : Sym} {as : List Ty} {b : Ty} {xs : Tup Val as}
    {k1 k2 : Val b → Mem 64 → Prop} {m : Mem 64}
    (h : Env.InductiveWp5.cCall1 Γc f as b xs k1 m)
    (himp : ∀ v m', k1 v m' → k2 v m') : Env.InductiveWp5.cCall1 Γc f as b xs k2 m :=
  wp5_cCall_mono h (fun r m' hq => himp r.1 m' hq)

/-- `InductiveWp5.cDec` continuation monotonicity. -/
theorem wp5_cDec_mono {Γc : Env} {rt o : BitVec 64} {k1 k2 : Mem 64 → Prop} {m : Mem 64}
    (h : Env.InductiveWp5.cDec Γc rt o k1 m)
    (himp : ∀ m', k1 m' → k2 m') : Env.InductiveWp5.cDec Γc rt o k2 m :=
  wp5_cCall_mono h (fun _ m' hq => himp m' hq)

/-- `InductiveWp6.mRd64` continuation monotonicity. -/
theorem wp6_mRd64_lift {a : BitVec 64} {k1 k2 : BitVec 64 → Mem 64 → Prop} {m : Mem 64}
    (h : Env.InductiveWp6.mRd64 a k1 m)
    (himp : ∀ v, (∃ R, (cell64 a v ⋆ R) m) → k1 v m → k2 v m) :
    Env.InductiveWp6.mRd64 a k2 m := by
  rcases h with ⟨v, R, hm, hk⟩; exact ⟨v, R, hm, himp v ⟨R, hm⟩ hk⟩

/-- Pin an `InductiveWp6.mRd64` value against a known `cell64 a v ⋆ P` witness. -/
theorem wp6_mRd64_pin {a v : BitVec 64} {P : Mem 64 → Prop} {k1 k2 : BitVec 64 → Mem 64 → Prop}
    {m : Mem 64} (hP : (cell64 a v ⋆ P) m)
    (h : Env.InductiveWp6.mRd64 a k1 m) (himp : k1 v m → k2 v m) :
    Env.InductiveWp6.mRd64 a k2 m := by
  rcases h with ⟨v', R, hm, hk⟩
  have hv : v' = v := sfLoopCell64_agree hm hP
  subst v'; exact ⟨v, R, hm, himp hk⟩

/-- `InductiveWp6.mRd32` continuation monotonicity. -/
theorem wp6_mRd32_lift {a : BitVec 64} {k1 k2 : BitVec 32 → Mem 64 → Prop} {m : Mem 64}
    (h : Env.InductiveWp6.mRd32 a k1 m)
    (himp : ∀ v, (∃ R, (cell (t := i32) a v ⋆ R) m) → k1 v m → k2 v m) :
    Env.InductiveWp6.mRd32 a k2 m := by
  rcases h with ⟨v, R, hm, hk⟩; exact ⟨v, R, hm, himp v ⟨R, hm⟩ hk⟩

/-- Pin an `InductiveWp6.mRd32` value against a known `cell (t := i32) a v ⋆ P` witness. -/
theorem wp6_mRd32_pin {a : BitVec 64} {v : BitVec 32} {P : Mem 64 → Prop}
    {k1 k2 : BitVec 32 → Mem 64 → Prop} {m : Mem 64} (hP : (cell (t := i32) a v ⋆ P) m)
    (h : Env.InductiveWp6.mRd32 a k1 m) (himp : k1 v m → k2 v m) :
    Env.InductiveWp6.mRd32 a k2 m := by
  rcases h with ⟨v', R, hm, hk⟩
  have hv : v' = v := sfLoopCell32_agree hm hP
  subst v'; exact ⟨v, R, hm, himp hk⟩

/-- `InductiveWp6.mWr64` continuation monotonicity. -/
theorem wp6_mWr64_lift {a v : BitVec 64} {k1 k2 : Mem 64 → Prop} {m : Mem 64}
    (h : Env.InductiveWp6.mWr64 a v k1 m) (himp : ∀ m', k1 m' → k2 m') :
    Env.InductiveWp6.mWr64 a v k2 m := by
  rcases h with ⟨old, R, hm, hk⟩; exact ⟨old, R, hm, fun m' hm' => himp m' (hk m' hm')⟩

/-- Exact frame-preserving `InductiveWp6.mWr64` update on `cell64 a old ⋆ P`. -/
theorem wp6_mWr64_update {a old v : BitVec 64} {P k1 k2 : Mem 64 → Prop} {m : Mem 64}
    (hP : (cell64 a old ⋆ P) m) (h : Env.InductiveWp6.mWr64 a v k1 m)
    (himp : ∀ m', (cell64 a v ⋆ P) m' → k1 m' → k2 m') :
    Env.InductiveWp6.mWr64 a v k2 m := by
  rcases h with ⟨old', R, hm, hk⟩
  obtain ⟨heq, R', hm', hupd⟩ := sfLoopCell64_write_frame hP hm
  cases heq
  exact ⟨_, R', hm', fun m' h' =>
    let ⟨hR', hP'⟩ := hupd m' h'
    himp m' hP' (hk m' hR')⟩

/-- `InductiveWp6.cCall` postcondition monotonicity. -/
theorem wp6_cCall_mono {Γc : Env} {f : Sym} {as bs : List Ty} {xs : Tup Val as}
    {k1 k2 : Post bs} {m : Mem 64} (h : Env.InductiveWp6.cCall Γc f as bs xs k1 m)
    (himp : ∀ r m', k1 r m' → k2 r m') : Env.InductiveWp6.cCall Γc f as bs xs k2 m := by
  rcases h with ⟨Q', hc, hQ⟩; exact ⟨Q', hc, fun r m' hq => himp r m' (hQ r m' hq)⟩

/-- `InductiveWp6.cCall1` postcondition monotonicity. -/
theorem wp6_cCall1_mono {Γc : Env} {f : Sym} {as : List Ty} {b : Ty} {xs : Tup Val as}
    {k1 k2 : Val b → Mem 64 → Prop} {m : Mem 64}
    (h : Env.InductiveWp6.cCall1 Γc f as b xs k1 m)
    (himp : ∀ v m', k1 v m' → k2 v m') : Env.InductiveWp6.cCall1 Γc f as b xs k2 m :=
  wp6_cCall_mono h (fun r m' hq => himp r.1 m' hq)

/-- `InductiveWp6.cCall0` continuation monotonicity. -/
theorem wp6_cCall0_mono {Γc : Env} {f : Sym} {as : List Ty} {xs : Tup Val as}
    {k1 k2 : Mem 64 → Prop} {m : Mem 64} (h : Env.InductiveWp6.cCall0 Γc f as xs k1 m)
    (himp : ∀ m', k1 m' → k2 m') : Env.InductiveWp6.cCall0 Γc f as xs k2 m :=
  wp6_cCall_mono h (fun _ m' hq => himp m' hq)

/-- `InductiveWp6.cDec` continuation monotonicity. -/
theorem wp6_cDec_mono {Γc : Env} {rt o : BitVec 64} {k1 k2 : Mem 64 → Prop} {m : Mem 64}
    (h : Env.InductiveWp6.cDec Γc rt o k1 m)
    (himp : ∀ m', k1 m' → k2 m') : Env.InductiveWp6.cDec Γc rt o k2 m :=
  wp6_cCall_mono h (fun _ m' hq => himp m' hq)

/-- `InductiveWp6.cDecs` continuation monotonicity. -/
theorem wp6_cDecs_mono {Γc : Env} {rt : BitVec 64} {os : List (BitVec 64)}
    {k1 k2 : Mem 64 → Prop} {m : Mem 64} (h : Env.InductiveWp6.cDecs Γc rt os k1 m)
    (himp : ∀ m', k1 m' → k2 m') : Env.InductiveWp6.cDecs Γc rt os k2 m := by
  induction os generalizing m with
  | nil => exact himp m h
  | cons x xs ih => exact wp6_cDec_mono h fun m' h' => ih h'

/-- `InductiveWp6.cTryV` continuation monotonicity. -/
theorem wp6_cTryV_mono {Γc : Env} {f : Sym} {as : List Ty} {xs : Tup Val as}
    {e1 e2 : BitVec 32 → Mem 64 → Prop} {k1 k2 : Mem 64 → Prop} {m : Mem 64}
    (h : Env.InductiveWp6.cTryV Γc f as xs e1 k1 m)
    (he : ∀ e m', e1 e m' → e2 e m') (hk : ∀ m', k1 m' → k2 m') :
    Env.InductiveWp6.cTryV Γc f as xs e2 k2 m :=
  wp6_cCall_mono h fun ⟨ok, err, ⟨⟩⟩ m' hq => by
    cases ok
    · simpa using he err m' (by simpa using hq)
    · simpa using hk m' (by simpa using hq)

/-- `InductiveWp6.cTryE` continuation monotonicity. -/
theorem wp6_cTryE_mono {Γc : Env} {f : Sym} {as : List Ty} {xs : Tup Val as}
    {e1 e2 : BitVec 32 → Mem 64 → Prop} {k1 k2 : BitVec 64 → Mem 64 → Prop} {m : Mem 64}
    (h : Env.InductiveWp6.cTryE Γc f as xs e1 k1 m)
    (he : ∀ e m', e1 e m' → e2 e m') (hk : ∀ v m', k1 v m' → k2 v m') :
    Env.InductiveWp6.cTryE Γc f as xs e2 k2 m :=
  wp6_cCall_mono h fun ⟨ok, v, err, ⟨⟩⟩ m' hq => by
    cases ok
    · simpa using he err m' (by simpa using hq)
    · simpa using hk v m' (by simpa using hq)

/-- `InductiveWp6.cAdopt` continuation monotonicity. -/
theorem wp6_cAdopt_mono {Γc : Env} {f : Sym} {as : List Ty} {xs : Tup Val as}
    {e1 e2 : BitVec 32 → Mem 64 → Prop} {k1 k2 : BitVec 64 → Mem 64 → Prop} {m : Mem 64}
    (h : Env.InductiveWp6.cAdopt Γc f as xs e1 k1 m)
    (he : ∀ e m', e1 e m' → e2 e m') (hk : ∀ v m', k1 v m' → k2 v m') :
    Env.InductiveWp6.cAdopt Γc f as xs e2 k2 m := by
  dsimp only [Env.InductiveWp6.cAdopt] at h ⊢
  exact wp6_cCall1_mono (b := i64) h fun v m' hq => by
    by_cases hv : v = 0#64
    · rw [ite_eq_left hv] at hq ⊢; exact he 1#32 m' hq
    · rw [ite_eq_right hv] at hq ⊢; exact hk v m' hq

/-- `InductiveWp6.cVecDel` continuation monotonicity. -/
theorem wp6_cVecDel_mono {Γc : Env} {rt v : BitVec 64} {k1 k2 : Mem 64 → Prop} {m : Mem 64}
    (h : Env.InductiveWp6.cVecDel Γc rt v k1 m) (himp : ∀ m', k1 m' → k2 m') :
    Env.InductiveWp6.cVecDel Γc rt v k2 m :=
  wp6_cCall0_mono h himp

/-- `InductiveWp6.cEraseVec` continuation monotonicity. -/
theorem wp6_cEraseVec_mono {Γc : Env} {rt pool env names : BitVec 64}
    {k1 k2 : Mem 64 → Prop} {m : Mem 64}
    (h : Env.InductiveWp6.cEraseVec Γc rt pool env names k1 m) (himp : ∀ m', k1 m' → k2 m') :
    Env.InductiveWp6.cEraseVec Γc rt pool env names k2 m :=
  wp6_cCall0_mono h himp

/-! ## 3. Exact `t_kernel_rfl` Unwrap & Enter Lemmas on `lkIndPreK` for Loop Stages -/

/-- Generic unwrap of any `lkIndWp4CertSpecs` entry from `lkIndPreK k Γext Ψ ro`. -/
theorem lkIndPreK_unwrap_w4_loops {k : Nat} {Γext : Env} {Ψ : RoState → CodeSpecEnv}
    {ro : RoState} {e : SpecEntry}
    (hniK : (((lkIndDecl6_fns ++ lkIndRem37_fns).take k).any fun g => g.name == e.name) = false)
    (hniOwn : (lkIndOwnNames.any fun n => n == e.name) = false)
    (hInW4 : (lkIndWp4CertMod.fns.any fun g => g.name == e.name) = true)
    (hW4 : e ∈ lkIndWp4CertSpecs)
    {xs : Tup Val e.as} {m : Mem 64} {Q : Post e.rs}
    (h : lkIndPreK k Γext Ψ ro e.name e.as e.rs xs m Q (fun _ _ _ _ => False)) :
    ∃ Q' : Post e.rs, e.eff xs m Q' (fun _ _ _ _ => False) ∧ ∀ r m', Q' r m' → Q r m' := by
  have hniK' : e.name ∉ ((lkIndSteps (Ψ ro)).take k).map (·.fn.name) := by
    rw [lkIndSteps_take_names_l7]; exact list_not_mem_of_any_false_l7 hniK
  dsimp only [lkIndPreK] at h
  rw [Env.InductiveWp5.envFold_notin _ _ e.name e.as e.rs hniK'] at h
  dsimp only [lkIndBaseEnv] at h
  rw [ite_eq_right (sym_not_mem_of_any_false_l7 hniOwn),
    ite_eq_left (list_mem_of_any_true_l7 hInW4)] at h
  rcases h with ⟨Q1, X1, hw4, hQ1, hX1⟩
  have hX1f : X1 = fun _ _ _ _ => False := by
    funext s a r m'; exact propext ⟨hX1 s a r m', False.elim⟩
  subst hX1f
  exact ⟨Q1, ofTable_extract_l7
    (nodup_of_sigs_l7 lkIndWp4CertMod_checkAcyclicTrie lkIndWp4CertSpecs_sigs) hW4 hw4, hQ1⟩

/-- Generic enter of any `lkIndWp4CertSpecs` entry into `lkIndPreK k Γext Ψ ro`. -/
theorem lkIndPreK_enter_w4_loops {k : Nat} {Γext : Env} {Ψ : RoState → CodeSpecEnv}
    {ro : RoState} {e : SpecEntry}
    (hniK : (((lkIndDecl6_fns ++ lkIndRem37_fns).take k).any fun g => g.name == e.name) = false)
    (hniOwn : (lkIndOwnNames.any fun n => n == e.name) = false)
    (hInW4 : (lkIndWp4CertMod.fns.any fun g => g.name == e.name) = true)
    (hW4 : e ∈ lkIndWp4CertSpecs)
    {xs : Tup Val e.as} {m : Mem 64} {Q : Post e.rs} {X : XPost}
    (h : e.eff xs m Q (fun _ _ _ _ => False)) :
    lkIndPreK k Γext Ψ ro e.name e.as e.rs xs m Q X := by
  have hniK' : e.name ∉ ((lkIndSteps (Ψ ro)).take k).map (·.fn.name) := by
    rw [lkIndSteps_take_names_l7]; exact list_not_mem_of_any_false_l7 hniK
  dsimp only [lkIndPreK]
  rw [Env.InductiveWp5.envFold_notin _ _ e.name e.as e.rs hniK']
  dsimp only [lkIndBaseEnv]
  rw [ite_eq_right (sym_not_mem_of_any_false_l7 hniOwn),
    ite_eq_left (list_mem_of_any_true_l7 hInW4)]
  exact ⟨Q, fun _ _ _ _ => False,
    ofTable_enter_l7 (nodup_of_sigs_l7 lkIndWp4CertMod_checkAcyclicTrie lkIndWp4CertSpecs_sigs)
      hW4 h,
    fun _ _ hx => hx, fun _ _ _ _ hx => False.elim hx⟩

/-- Unwrap `"lean__add_inductive_fn__is_rec"` (step `29`) from `lkIndPreK 35`. -/
theorem lkIndPre35_unwrap_is_rec {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt st : BitVec 64} {m : Mem 64} {Q : Post tyExpB} {X : XPost}
    (h : lkIndPreK 35 Γext Ψ ro "lean__add_inductive_fn__is_rec" ty2 tyExpB (rt, st, ()) m Q X) :
    ∃ Q' : Post tyExpB,
      lkAddIndIsRecSpec (Env.InductiveWp5.cSpec (lkIndPreK 29 Γext Ψ ro)
        "lk_ind_has_ind_occ" ty2 [i32]) (rt, st, ()) m Q' (fun _ _ _ _ => False) ∧
      ∀ r m', Q' r m' → Q r m' := by
  have hsp : (lkIndSteps (Ψ ro)).take 35 = (lkIndSteps (Ψ ro)).take 29 ++
      ⟨lean__add_inductive_fn__is_rec, fun Γ =>
        lkAddIndIsRecSpec (Env.InductiveWp5.cSpec Γ "lk_ind_has_ind_occ" ty2 [i32])⟩ ::
      ((lkIndSteps (Ψ ro)).take 35).drop 30 := rfl
  dsimp only [lkIndPreK] at h; rw [hsp] at h
  exact envFold_extract_i_l7
    (by rw [lkIndSteps_drop_take_names_l7]; exact list_not_mem_of_any_false_l7 (by t_kernel_rfl)) h

/-- Enter `"lean__add_inductive_fn__is_rec"` (step `29`) into `lkIndPreK 35`. -/
theorem lkIndPre35_enter_is_rec {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt st : BitVec 64} {m : Mem 64} {Q : Post tyExpB} {X : XPost}
    (h : lkAddIndIsRecSpec (Env.InductiveWp5.cSpec (lkIndPreK 29 Γext Ψ ro)
      "lk_ind_has_ind_occ" ty2 [i32]) (rt, st, ()) m Q (fun _ _ _ _ => False)) :
    lkIndPreK 35 Γext Ψ ro "lean__add_inductive_fn__is_rec" ty2 tyExpB (rt, st, ()) m Q X := by
  have hsp : (lkIndSteps (Ψ ro)).take 35 = (lkIndSteps (Ψ ro)).take 29 ++
      ⟨lean__add_inductive_fn__is_rec, fun Γ =>
        lkAddIndIsRecSpec (Env.InductiveWp5.cSpec Γ "lk_ind_has_ind_occ" ty2 [i32])⟩ ::
      ((lkIndSteps (Ψ ro)).take 35).drop 30 := rfl
  dsimp only [lkIndPreK]; rw [hsp]
  exact envFold_enter_i_l7
    (by rw [lkIndSteps_drop_take_names_l7]; exact list_not_mem_of_any_false_l7 (by t_kernel_rfl)) h

/-- Unwrap `"lean__add_inductive_fn__is_rec"` (step `29`) from `lkIndPreK 30`. -/
theorem lkIndPre30_unwrap_is_rec {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt st : BitVec 64} {m : Mem 64} {Q : Post tyExpB} {X : XPost}
    (h : lkIndPreK 30 Γext Ψ ro "lean__add_inductive_fn__is_rec" ty2 tyExpB (rt, st, ()) m Q X) :
    ∃ Q' : Post tyExpB,
      lkAddIndIsRecSpec (Env.InductiveWp5.cSpec (lkIndPreK 29 Γext Ψ ro)
        "lk_ind_has_ind_occ" ty2 [i32]) (rt, st, ()) m Q' (fun _ _ _ _ => False) ∧
      ∀ r m', Q' r m' → Q r m' := by
  have hsp : (lkIndSteps (Ψ ro)).take 30 = (lkIndSteps (Ψ ro)).take 29 ++
      ⟨lean__add_inductive_fn__is_rec, fun Γ =>
        lkAddIndIsRecSpec (Env.InductiveWp5.cSpec Γ "lk_ind_has_ind_occ" ty2 [i32])⟩ ::
      ((lkIndSteps (Ψ ro)).take 30).drop 30 := rfl
  dsimp only [lkIndPreK] at h; rw [hsp] at h
  exact envFold_extract_i_l7
    (by rw [lkIndSteps_drop_take_names_l7]; exact list_not_mem_of_any_false_l7 (by t_kernel_rfl)) h

/-- Enter `"lean__add_inductive_fn__is_rec"` (step `29`) into `lkIndPreK 30`. -/
theorem lkIndPre30_enter_is_rec {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt st : BitVec 64} {m : Mem 64} {Q : Post tyExpB} {X : XPost}
    (h : lkAddIndIsRecSpec (Env.InductiveWp5.cSpec (lkIndPreK 29 Γext Ψ ro)
      "lk_ind_has_ind_occ" ty2 [i32]) (rt, st, ()) m Q (fun _ _ _ _ => False)) :
    lkIndPreK 30 Γext Ψ ro "lean__add_inductive_fn__is_rec" ty2 tyExpB (rt, st, ()) m Q X := by
  have hsp : (lkIndSteps (Ψ ro)).take 30 = (lkIndSteps (Ψ ro)).take 29 ++
      ⟨lean__add_inductive_fn__is_rec, fun Γ =>
        lkAddIndIsRecSpec (Env.InductiveWp5.cSpec Γ "lk_ind_has_ind_occ" ty2 [i32])⟩ ::
      ((lkIndSteps (Ψ ro)).take 30).drop 30 := rfl
  dsimp only [lkIndPreK]; rw [hsp]
  exact envFold_enter_i_l7
    (by rw [lkIndSteps_drop_take_names_l7]; exact list_not_mem_of_any_false_l7 (by t_kernel_rfl)) h

/-- Unwrap `"lk_ind_has_ind_occ"` (step `14`) from `lkIndPreK 29`. -/
theorem lkIndPre29_unwrap_has_ind_occ {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {st e : BitVec 64} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (h : lkIndPreK 29 Γext Ψ ro "lk_ind_has_ind_occ" ty2 [i32] (st, e, ()) m Q X) :
    ∃ Q' : Post [i32],
      lkIndHasIndOccSpec (lkIndPreK 14 Γext Ψ ro) (st, e, ()) m Q' (fun _ _ _ _ => False) ∧
      ∀ r m', Q' r m' → Q r m' := by
  have hsp : (lkIndSteps (Ψ ro)).take 29 = (lkIndSteps (Ψ ro)).take 14 ++
      ⟨lk_ind_has_ind_occ, lkIndHasIndOccSpec⟩ ::
      ((lkIndSteps (Ψ ro)).take 29).drop 15 := rfl
  dsimp only [lkIndPreK] at h; rw [hsp] at h
  exact envFold_extract_i_l7
    (by rw [lkIndSteps_drop_take_names_l7]; exact list_not_mem_of_any_false_l7 (by t_kernel_rfl)) h

/-- Enter `"lk_ind_has_ind_occ"` (step `14`) into `lkIndPreK 29`. -/
theorem lkIndPre29_enter_has_ind_occ {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {st e : BitVec 64} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (h : lkIndHasIndOccSpec (lkIndPreK 14 Γext Ψ ro) (st, e, ()) m Q (fun _ _ _ _ => False)) :
    lkIndPreK 29 Γext Ψ ro "lk_ind_has_ind_occ" ty2 [i32] (st, e, ()) m Q X := by
  have hsp : (lkIndSteps (Ψ ro)).take 29 = (lkIndSteps (Ψ ro)).take 14 ++
      ⟨lk_ind_has_ind_occ, lkIndHasIndOccSpec⟩ ::
      ((lkIndSteps (Ψ ro)).take 29).drop 15 := rfl
  dsimp only [lkIndPreK]; rw [hsp]
  exact envFold_enter_i_l7
    (by rw [lkIndSteps_drop_take_names_l7]; exact list_not_mem_of_any_false_l7 (by t_kernel_rfl)) h

/-- Unwrap `"lean__add_inductive_fn__add_const_tracked"` (step `15`) from `lkIndPreK k`
for `k ∈ {30, 33, 38}`. -/
theorem lkIndPreK_unwrap_add_const_tracked {k : Nat}
    (hk : k = 30 ∨ k = 33 ∨ k = 38)
    {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt st ci nm : BitVec 64} {m : Mem 64} {Q : Post tyExpV} {X : XPost}
    (h : lkIndPreK k Γext Ψ ro "lean__add_inductive_fn__add_const_tracked" ty4 tyExpV
      (rt, st, ci, nm, ()) m Q X) :
    ∃ Q' : Post tyExpV,
      lkAddIndAddConstTrackedSpec
        (Env.InductiveWp5.cSpec (lkIndPreK 15 Γext Ψ ro) "lk_env_add_const" ty4 [i32])
        (rt, st, ci, nm, ()) m Q' (fun _ _ _ _ => False) ∧
      ∀ r m', Q' r m' → Q r m' := by
  rcases hk with rfl | rfl | rfl
  · have hsp : (lkIndSteps (Ψ ro)).take 30 = (lkIndSteps (Ψ ro)).take 15 ++
        ⟨lean__add_inductive_fn__add_const_tracked, fun Γ =>
          lkAddIndAddConstTrackedSpec (Env.InductiveWp5.cSpec Γ "lk_env_add_const" ty4 [i32])⟩ ::
        ((lkIndSteps (Ψ ro)).take 30).drop 16 := rfl
    dsimp only [lkIndPreK] at h; rw [hsp] at h
    exact envFold_extract_i_l7
      (by rw [lkIndSteps_drop_take_names_l7]
          exact list_not_mem_of_any_false_l7 (by t_kernel_rfl)) h
  · have hsp : (lkIndSteps (Ψ ro)).take 33 = (lkIndSteps (Ψ ro)).take 15 ++
        ⟨lean__add_inductive_fn__add_const_tracked, fun Γ =>
          lkAddIndAddConstTrackedSpec (Env.InductiveWp5.cSpec Γ "lk_env_add_const" ty4 [i32])⟩ ::
        ((lkIndSteps (Ψ ro)).take 33).drop 16 := rfl
    dsimp only [lkIndPreK] at h; rw [hsp] at h
    exact envFold_extract_i_l7
      (by rw [lkIndSteps_drop_take_names_l7]
          exact list_not_mem_of_any_false_l7 (by t_kernel_rfl)) h
  · have hsp : (lkIndSteps (Ψ ro)).take 38 = (lkIndSteps (Ψ ro)).take 15 ++
        ⟨lean__add_inductive_fn__add_const_tracked, fun Γ =>
          lkAddIndAddConstTrackedSpec (Env.InductiveWp5.cSpec Γ "lk_env_add_const" ty4 [i32])⟩ ::
        ((lkIndSteps (Ψ ro)).take 38).drop 16 := rfl
    dsimp only [lkIndPreK] at h; rw [hsp] at h
    exact envFold_extract_i_l7
      (by rw [lkIndSteps_drop_take_names_l7]
          exact list_not_mem_of_any_false_l7 (by t_kernel_rfl)) h

/-- Enter `"lean__add_inductive_fn__add_const_tracked"` (step `15`) into `lkIndPreK k`
for `k ∈ {30, 33, 38}`. -/
theorem lkIndPreK_enter_add_const_tracked {k : Nat}
    (hk : k = 30 ∨ k = 33 ∨ k = 38)
    {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt st ci nm : BitVec 64} {m : Mem 64} {Q : Post tyExpV} {X : XPost}
    (h : lkAddIndAddConstTrackedSpec
      (Env.InductiveWp5.cSpec (lkIndPreK 15 Γext Ψ ro) "lk_env_add_const" ty4 [i32])
      (rt, st, ci, nm, ()) m Q (fun _ _ _ _ => False)) :
    lkIndPreK k Γext Ψ ro "lean__add_inductive_fn__add_const_tracked" ty4 tyExpV
      (rt, st, ci, nm, ()) m Q X := by
  rcases hk with rfl | rfl | rfl
  · have hsp : (lkIndSteps (Ψ ro)).take 30 = (lkIndSteps (Ψ ro)).take 15 ++
        ⟨lean__add_inductive_fn__add_const_tracked, fun Γ =>
          lkAddIndAddConstTrackedSpec (Env.InductiveWp5.cSpec Γ "lk_env_add_const" ty4 [i32])⟩ ::
        ((lkIndSteps (Ψ ro)).take 30).drop 16 := rfl
    dsimp only [lkIndPreK]; rw [hsp]
    exact envFold_enter_i_l7
      (by rw [lkIndSteps_drop_take_names_l7]
          exact list_not_mem_of_any_false_l7 (by t_kernel_rfl)) h
  · have hsp : (lkIndSteps (Ψ ro)).take 33 = (lkIndSteps (Ψ ro)).take 15 ++
        ⟨lean__add_inductive_fn__add_const_tracked, fun Γ =>
          lkAddIndAddConstTrackedSpec (Env.InductiveWp5.cSpec Γ "lk_env_add_const" ty4 [i32])⟩ ::
        ((lkIndSteps (Ψ ro)).take 33).drop 16 := rfl
    dsimp only [lkIndPreK]; rw [hsp]
    exact envFold_enter_i_l7
      (by rw [lkIndSteps_drop_take_names_l7]
          exact list_not_mem_of_any_false_l7 (by t_kernel_rfl)) h
  · have hsp : (lkIndSteps (Ψ ro)).take 38 = (lkIndSteps (Ψ ro)).take 15 ++
        ⟨lean__add_inductive_fn__add_const_tracked, fun Γ =>
          lkAddIndAddConstTrackedSpec (Env.InductiveWp5.cSpec Γ "lk_env_add_const" ty4 [i32])⟩ ::
        ((lkIndSteps (Ψ ro)).take 38).drop 16 := rfl
    dsimp only [lkIndPreK]; rw [hsp]
    exact envFold_enter_i_l7
      (by rw [lkIndSteps_drop_take_names_l7]
          exact list_not_mem_of_any_false_l7 (by t_kernel_rfl)) h

/-- Unwrap `"lean__add_inductive_fn__declare_inductive_types_as_axioms"` (step `31`)
from `lkIndPreK 32`. -/
theorem lkIndPre32_unwrap_decl_axioms {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt st ax : BitVec 64} {m : Mem 64} {Q : Post tyExpV} {X : XPost}
    (h : lkIndPreK 32 Γext Ψ ro "lean__add_inductive_fn__declare_inductive_types_as_axioms"
      ty3 tyExpV (rt, st, ax, ()) m Q X) :
    ∃ Q' : Post tyExpV,
      lkAddIndDeclareAxiomsSpec (lkIndPreK 31 Γext Ψ ro) (rt, st, ax, ()) m Q'
        (fun _ _ _ _ => False) ∧
      ∀ r m', Q' r m' → Q r m' := by
  have hsp : (lkIndSteps (Ψ ro)).take 32 = (lkIndSteps (Ψ ro)).take 31 ++
      ⟨lean__add_inductive_fn__declare_inductive_types_as_axioms, lkAddIndDeclareAxiomsSpec⟩ ::
      ((lkIndSteps (Ψ ro)).take 32).drop 32 := rfl
  dsimp only [lkIndPreK] at h; rw [hsp] at h
  exact envFold_extract_i_l7
    (by rw [lkIndSteps_drop_take_names_l7]; exact list_not_mem_of_any_false_l7 (by t_kernel_rfl)) h

/-- Enter `"lean__add_inductive_fn__declare_inductive_types_as_axioms"` (step `31`)
into `lkIndPreK 32`. -/
theorem lkIndPre32_enter_decl_axioms {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt st ax : BitVec 64} {m : Mem 64} {Q : Post tyExpV} {X : XPost}
    (h : lkAddIndDeclareAxiomsSpec (lkIndPreK 31 Γext Ψ ro) (rt, st, ax, ()) m Q
      (fun _ _ _ _ => False)) :
    lkIndPreK 32 Γext Ψ ro "lean__add_inductive_fn__declare_inductive_types_as_axioms"
      ty3 tyExpV (rt, st, ax, ()) m Q X := by
  have hsp : (lkIndSteps (Ψ ro)).take 32 = (lkIndSteps (Ψ ro)).take 31 ++
      ⟨lean__add_inductive_fn__declare_inductive_types_as_axioms, lkAddIndDeclareAxiomsSpec⟩ ::
      ((lkIndSteps (Ψ ro)).take 32).drop 32 := rfl
  dsimp only [lkIndPreK]; rw [hsp]
  exact envFold_enter_i_l7
    (by rw [lkIndSteps_drop_take_names_l7]; exact list_not_mem_of_any_false_l7 (by t_kernel_rfl)) h

/-- Unwrap `"lean__add_inductive_fn__mk_rec_rules"` (step `37`) from `lkIndPreK 38`. -/
theorem lkIndPre38_unwrap_mk_rec_rules {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt st dIdx cs minors midx : BitVec 64} {m : Mem 64} {Q : Post tyExpE} {X : XPost}
    (h : lkIndPreK 38 Γext Ψ ro "lean__add_inductive_fn__mk_rec_rules"
      ty6 tyExpE (rt, st, dIdx, cs, minors, midx, ()) m Q X) :
    ∃ Q' : Post tyExpE,
      lkAddIndMkRecRulesSpec (lkIndPreK 37 Γext Ψ ro) (rt, st, dIdx, cs, minors, midx, ()) m Q'
        (fun _ _ _ _ => False) ∧
      ∀ r m', Q' r m' → Q r m' := by
  have hsp : (lkIndSteps (Ψ ro)).take 38 = (lkIndSteps (Ψ ro)).take 37 ++
      ⟨lean__add_inductive_fn__mk_rec_rules, lkAddIndMkRecRulesSpec⟩ ::
      ((lkIndSteps (Ψ ro)).take 38).drop 38 := rfl
  dsimp only [lkIndPreK] at h; rw [hsp] at h
  exact envFold_extract_i_l7
    (by rw [lkIndSteps_drop_take_names_l7]; exact list_not_mem_of_any_false_l7 (by t_kernel_rfl)) h

/-- Enter `"lean__add_inductive_fn__mk_rec_rules"` (step `37`) into `lkIndPreK 38`. -/
theorem lkIndPre38_enter_mk_rec_rules {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt st dIdx cs minors midx : BitVec 64} {m : Mem 64} {Q : Post tyExpE} {X : XPost}
    (h : lkAddIndMkRecRulesSpec (lkIndPreK 37 Γext Ψ ro) (rt, st, dIdx, cs, minors, midx, ()) m Q
      (fun _ _ _ _ => False)) :
    lkIndPreK 38 Γext Ψ ro "lean__add_inductive_fn__mk_rec_rules"
      ty6 tyExpE (rt, st, dIdx, cs, minors, midx, ()) m Q X := by
  have hsp : (lkIndSteps (Ψ ro)).take 38 = (lkIndSteps (Ψ ro)).take 37 ++
      ⟨lean__add_inductive_fn__mk_rec_rules, lkAddIndMkRecRulesSpec⟩ ::
      ((lkIndSteps (Ψ ro)).take 38).drop 38 := rfl
  dsimp only [lkIndPreK]; rw [hsp]
  exact envFold_enter_i_l7
    (by rw [lkIndSteps_drop_take_names_l7]; exact list_not_mem_of_any_false_l7 (by t_kernel_rfl)) h

/-- Unwrap `"lk_dec"` from `lkIndPreK k` for any loop-stage prefix `k ≤ 39`. -/
theorem lkIndPreK_unwrap_dec_loops {k : Nat}
    (hniK : (((lkIndDecl6_fns ++ lkIndRem37_fns).take k).any fun g => g.name == "lk_dec") = false)
    {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt o : BitVec 64} {m : Mem 64} {Q : Post [i32]}
    (h : lkIndPreK k Γext Ψ ro "lk_dec" ty2 [i32] (rt, o, ()) m Q (fun _ _ _ _ => False)) :
    ∃ Q' : Post [i32], lkDecCoreSpec (rt, o, ()) m Q' (fun _ _ _ _ => False) ∧
      ∀ r m', Q' r m' → Q r m' :=
  lkIndPreK_unwrap_w4_loops (e := ⟨"lk_dec", ty2, [i32], lkDecCoreSpec, false⟩)
    hniK (by t_kernel_rfl) (by t_kernel_rfl) (mem_indWp4_of_coreCert_l7 mem_coreCert_dec_l7) h

/-- Enter `"lk_dec"` into `lkIndPreK k` for any loop-stage prefix `k ≤ 39`. -/
theorem lkIndPreK_enter_dec_loops {k : Nat}
    (hniK : (((lkIndDecl6_fns ++ lkIndRem37_fns).take k).any fun g => g.name == "lk_dec") = false)
    {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt o : BitVec 64} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (h : lkDecCoreSpec (rt, o, ()) m Q (fun _ _ _ _ => False)) :
    lkIndPreK k Γext Ψ ro "lk_dec" ty2 [i32] (rt, o, ()) m Q X :=
  lkIndPreK_enter_w4_loops (e := ⟨"lk_dec", ty2, [i32], lkDecCoreSpec, false⟩)
    hniK (by t_kernel_rfl) (by t_kernel_rfl) (mem_indWp4_of_coreCert_l7 mem_coreCert_dec_l7) h

/-- Unwrap `"c0_mheap_malloc"` from `lkIndPreK k` for any loop-stage prefix `k ≤ 39`. -/
theorem lkIndPreK_unwrap_malloc_loops {k : Nat}
    (hniK : (((lkIndDecl6_fns ++ lkIndRem37_fns).take k).any
      fun g => g.name == "c0_mheap_malloc") = false)
    {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt n : BitVec 64} {m : Mem 64} {Q : Post ty1}
    (h : lkIndPreK k Γext Ψ ro "c0_mheap_malloc" ty2 ty1 (rt, n, ()) m Q
      (fun _ _ _ _ => False)) :
    ∃ Q' : Post ty1, c0MheapMallocSpec (rt, n, ()) m Q' (fun _ _ _ _ => False) ∧
      ∀ r m', Q' r m' → Q r m' :=
  lkIndPreK_unwrap_w4_loops (e := ⟨"c0_mheap_malloc", ty2, ty1, c0MheapMallocSpec, false⟩)
    hniK (by t_kernel_rfl) (by t_kernel_rfl) (mem_indWp4_of_coreCert_l7 mem_coreCert_malloc_l7) h

/-- Enter `"c0_mheap_malloc"` into `lkIndPreK k` for any loop-stage prefix `k ≤ 39`. -/
theorem lkIndPreK_enter_malloc_loops {k : Nat}
    (hniK : (((lkIndDecl6_fns ++ lkIndRem37_fns).take k).any
      fun g => g.name == "c0_mheap_malloc") = false)
    {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt n : BitVec 64} {m : Mem 64} {Q : Post ty1} {X : XPost}
    (h : c0MheapMallocSpec (rt, n, ()) m Q (fun _ _ _ _ => False)) :
    lkIndPreK k Γext Ψ ro "c0_mheap_malloc" ty2 ty1 (rt, n, ()) m Q X :=
  lkIndPreK_enter_w4_loops (e := ⟨"c0_mheap_malloc", ty2, ty1, c0MheapMallocSpec, false⟩)
    hniK (by t_kernel_rfl) (by t_kernel_rfl) (mem_indWp4_of_coreCert_l7 mem_coreCert_malloc_l7) h

/-! ## 4. Compositional `LkIndState` Loop Invariant & Stage Transition Contract -/

/-- Exact `288`-byte `LkIndState` snapshot record matching `lkIndState288Mem` field-for-field. -/
structure LkIndStateSnap where
  rt : BitVec 64
  pool : BitVec 64
  env : BitVec 64
  ops : BitVec 64
  ngPfx : BitVec 64
  ngIdx : BitVec 64
  lcHead : BitVec 64
  lcNum : BitVec 64
  lps : BitVec 64
  np : BitVec 64
  isU : BitVec 32
  saf : BitVec 32
  nnested : BitVec 64
  mLvls : BitVec 64
  mRes : BitVec 64
  isNotZ : BitVec 32
  kTgt : BitVec 32
  mElim : BitVec 64
  mLvl : BitVec 64
  nindPtr : BitVec 64
  recPtr : BitVec 64
  recLen : BitVec 64
  v168 : BitVec 64 × BitVec 64 × BitVec 64
  v192 : BitVec 64 × BitVec 64 × BitVec 64
  v216 : BitVec 64 × BitVec 64 × BitVec 64
  v240 : BitVec 64 × BitVec 64 × BitVec 64
  isImpred : BitVec 32
  hasLE : BitVec 32
  projPtr : BitVec 64
  etaPtr : BitVec 64

/-- Spatial `288`-byte `LkIndState` footprint parameterized by a `LkIndStateSnap`. -/
@[expose] def lkIndStateSnapMem (st : BitVec 64) (s : LkIndStateSnap) : Mem 64 → Prop :=
  lkIndState288Mem st s.rt s.pool s.env s.ops s.ngPfx s.ngIdx s.lcHead s.lcNum s.lps s.np
    s.isU s.saf s.nnested s.mLvls s.mRes s.isNotZ s.kTgt s.mElim s.mLvl s.nindPtr s.recPtr
    s.recLen s.v168 s.v192 s.v216 s.v240 s.isImpred s.hasLE s.projPtr s.etaPtr

/-- Exact region merge for `lkIndStateSnapMem` (`288` bytes). -/
theorem lkIndStateSnapMem_to_region {st : BitVec 64} {s : LkIndStateSnap} {m : Mem 64}
    (h : lkIndStateSnapMem st s m) : region st 288 m :=
  sfIndState288_to_region h

/-- Exact `SfIndCoreStagesInner7`-shape loop stage strengthening predicate for any
`Spec ty2 tyExpV` stage `S` transitioning from `InvPre` to `InvPost`. -/
@[expose] def LkIndLoopStageSpec (S : Spec ty2 tyExpV) (rt self : BitVec 64)
    (InvPre InvPost : Mem 64 → Prop) : Prop :=
  ∀ {m Q}, InvPre m →
    S (rt, self, ()) m Q (fun _ _ _ _ => False) →
    S (rt, self, ()) m
      (fun (ok, err, ()) m' => Q (ok, err, ()) m' ∧
        (ok = false → err ≠ 0#32) ∧ (ok = true → InvPost m'))
      (fun _ _ _ _ => False)

/-- Compositional `8`-stage bundle for all loop stages (`2`, `3`, `7`, `8`, `9`, `10`, `11`, `12`)
of `SfIndCoreStagesInner7` (`UnivAddIndCoreEntry7Stages:766-849`). -/
structure SfIndLoopStages8 (Γext : Env) (Ψ : RoState → CodeSpecEnv) (ro : RoState)
    (rt self : BitVec 64) (StInv : Fin 14 → Mem 64 → Prop) : Prop where
  stage2_checkTypes :
    LkIndLoopStageSpec (lkAddIndCheckTypesSpec (lkIndPreK 28 Γext Ψ ro))
      rt self (StInv 1) (StInv 2)
  stage3_initProjsEta :
    LkIndLoopStageSpec
      (lkAddIndInitProjsEtaSpec (Env.InductiveWp5.cSpec (lkIndPreK 35 Γext Ψ ro)
        "lean__add_inductive_fn__is_rec" ty2 tyExpB))
      rt self (StInv 2) (StInv 3)
  stage7_chkCtors :
    LkIndLoopStageSpec (lkAddIndChkCtorsSpec (lkIndPreK 32 Γext Ψ ro))
      rt self (StInv 6) (StInv 7)
  stage8_declareTypes :
    LkIndLoopStageSpec (lkAddIndDeclareTypesSpec (lkIndPreK 30 Γext Ψ ro))
      rt self (StInv 7) (StInv 8)
  stage9_declareCtors :
    LkIndLoopStageSpec (lkAddIndDeclareCtorsSpec (lkIndPreK 33 Γext Ψ ro))
      rt self (StInv 8) (StInv 9)
  stage10_mkRecInfos :
    LkIndLoopStageSpec (lkAddIndMkRecInfosSpec (lkIndPreK 36 Γext Ψ ro))
      rt self (StInv 9) (StInv 10)
  stage11_declareRecs :
    LkIndLoopStageSpec (lkAddIndDeclRecsSpec (lkIndPreK 38 Γext Ψ ro))
      rt self (StInv 10) (StInv 11)
  stage12_checkRecs :
    LkIndLoopStageSpec (lkAddIndChkRecsSpec (lkIndPreK 39 Γext Ψ ro))
      rt self (StInv 11) (StInv 12)

end

/-! ## 5. Direct `#assert_std3` on 100% of Public Declarations -/

#assert_std3 sfLoopCell8_agree
#assert_std3 sfLoopCell32_agree
#assert_std3 sfLoopCell64_agree
#assert_std3 sfLoopCell8_write_frame
#assert_std3 sfLoopCell32_write_frame
#assert_std3 sfLoopCell64_write_frame
#assert_std3 wp5_mRd_lift
#assert_std3 wp5_mRd64_pin
#assert_std3 wp5_mWr_lift
#assert_std3 wp5_mWr64_update
#assert_std3 wp5_mGuard64_lift
#assert_std3 wp5_mFuel_lift
#assert_std3 wp5_cCall_mono
#assert_std3 wp5_cCall1_mono
#assert_std3 wp5_cDec_mono
#assert_std3 wp6_mRd64_lift
#assert_std3 wp6_mRd64_pin
#assert_std3 wp6_mRd32_lift
#assert_std3 wp6_mRd32_pin
#assert_std3 wp6_mWr64_lift
#assert_std3 wp6_mWr64_update
#assert_std3 wp6_cCall_mono
#assert_std3 wp6_cCall1_mono
#assert_std3 wp6_cCall0_mono
#assert_std3 wp6_cDec_mono
#assert_std3 wp6_cDecs_mono
#assert_std3 wp6_cTryV_mono
#assert_std3 wp6_cTryE_mono
#assert_std3 wp6_cAdopt_mono
#assert_std3 wp6_cVecDel_mono
#assert_std3 wp6_cEraseVec_mono
#assert_std3 lkIndPreK_unwrap_w4_loops
#assert_std3 lkIndPreK_enter_w4_loops
#assert_std3 lkIndPre35_unwrap_is_rec
#assert_std3 lkIndPre35_enter_is_rec
#assert_std3 lkIndPre30_unwrap_is_rec
#assert_std3 lkIndPre30_enter_is_rec
#assert_std3 lkIndPre29_unwrap_has_ind_occ
#assert_std3 lkIndPre29_enter_has_ind_occ
#assert_std3 lkIndPreK_unwrap_add_const_tracked
#assert_std3 lkIndPreK_enter_add_const_tracked
#assert_std3 lkIndPre32_unwrap_decl_axioms
#assert_std3 lkIndPre32_enter_decl_axioms
#assert_std3 lkIndPre38_unwrap_mk_rec_rules
#assert_std3 lkIndPre38_enter_mk_rec_rules
#assert_std3 lkIndPreK_unwrap_dec_loops
#assert_std3 lkIndPreK_enter_dec_loops
#assert_std3 lkIndPreK_unwrap_malloc_loops
#assert_std3 lkIndPreK_enter_malloc_loops
#assert_std3 LkIndStateSnap
#assert_std3 lkIndStateSnapMem
#assert_std3 lkIndStateSnapMem_to_region
#assert_std3 LkIndLoopStageSpec
#assert_std3 SfIndLoopStages8
