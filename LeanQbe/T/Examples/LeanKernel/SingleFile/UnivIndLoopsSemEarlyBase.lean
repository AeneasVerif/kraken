/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndStagesInner7Top
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndStagesLoops7Top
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
# Wave-E6 Early Inductive Loops Semantics Base (`SingleFile/UnivIndLoopsSemEarlyBase`)

Architecture-free (`0` ISA imports `#eval` guard, `0` `@[extern]`, `0` `unsafe`, `0`
`maxHeartbeats`, `<= std3`, `100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`)
foundational shard for discharging the `ok = true` heap-denotation semantic invariants of Stage 0
(`hMid` post-`mkIndFreshName` tail of `lk_ind_state_new`) and Early Loop Stages `2`, `3`, `7`:

1. **Fixed-Domain Header / NameGen / ObjVec Frame Primitives**:
   - `hasFixedDom_hdr_early`, `sfEarlyHdr_agree`, `sfEarlyHdr_write_frame`,
   - `hasFixedDom_ngen_early`, `sfEarlyNgen_write_frame`,
   - `hasFixedDom_objVec_early`, `sfEarlyObjVec_write_frame`,
   - `lkIncSpec_frame_pres_scalar`, `lkIncSpec_frame_pres_heap`,
   - `lkNgenInitSpec_frame_pres_scalar`, `lkNgenInitSpec_frame_pres_heap`,
   - `lkDecNonFreeSpec_frame_pres_scalar`, `lkDecNonFreeSpec_frame_pres_heap`.
2. **Additional Stage-7 `lkIndPreK` Unwrap / Enter & WP5 Lifting Lemmas**:
   - `lkIndPre32_unwrap_check_positivity`, `lkIndPre32_enter_check_positivity`,
   - `wp5_mRd32_pin_early`, `wp5_mWr32_update_early`.
3. **Concrete Early Heap-Denotation State Invariants (`Stages 0, 2, 3, 7`)**:
   - `LkIndTypeListAt`, `lkIndObjVecBufMem`, `SfIndEarlyStage0Inv`, `sfIndEarlyStage0Inv_pool_env`,
     `SfIndEarlyStage2Inv`, `SfIndEarlyStage3Inv`, `SfIndEarlyStage7Inv`.
-/

set_option framecalc.check true
set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndLoopsSemEarly

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs
open LeanQbe.T.Examples.LeanKernel.Env
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Decl
open LeanQbe.T.Examples.LeanKernel.Env.QuotProofs
  (lkCps lkCps_mono SpecMono lkIncSpec_mono lkDecCoreSpec_mono)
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
open LeanQbe.T.Examples.LeanKernel.Env.InductiveCicBridge
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreSoundBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreEntry7Base
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreEntry7Stages
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndStagesInner7Base
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndStagesInner7StateNew
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndStagesLoops7Base
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndStagesLoops7Callees
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndStagesLoops7Top
open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext

-- Architecture-free import guard: zero ISA imports permitted.
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivIndLoopsSemEarlyBase leaked arch imports: {arch.toList}"

local notation "ty1" => ([i64] : List Ty)
local notation "ty2" => ([i64, i64] : List Ty)
local notation "ty3" => ([i64, i64, i64] : List Ty)
local notation "ty4" => ([i64, i64, i64, i64] : List Ty)
local notation "tyExpV" => ([Ty.bool, i32] : List Ty)
local notation "tyExpE" => ([Ty.bool, i64, i32] : List Ty)
local notation "tyExpB" => ([Ty.bool, Ty.bool, i32] : List Ty)

/-! ## Private `lkIndSteps` Index & Step Extraction Helpers -/

private theorem lkIndSteps_len_eb : ∀ Ψ, (lkIndSteps Ψ).length = 43 := fun _ => rfl

private theorem list_take_split_at_eb {α : Type 1} (l : List α) {i k : Nat}
    (hik : i < k) (hil : i < l.length) :
    l.take k = l.take i ++ l[i] :: (l.take k).drop (i + 1) := by
  have hlt : i < (l.take k).length := by rw [List.length_take]; exact Nat.lt_min.mpr ⟨hik, hil⟩
  have hdrop : (l.take k).drop i = (l.take k)[i] :: (l.take k).drop (i + 1) :=
    List.drop_eq_getElem_cons hlt
  have h1 : (l.take k).take i ++ (l.take k).drop i = l.take k := List.take_append_drop i (l.take k)
  rw [hdrop, List.take_take, Nat.min_eq_left (Nat.le_of_lt hik), List.getElem_take] at h1
  exact h1.symm

private theorem lkIndSteps_drop_take_names_eb (Ψ : CodeSpecEnv) (k j : Nat) :
    (((lkIndSteps Ψ).take k).drop j).map (·.fn.name) =
      (((lkIndDecl6_fns ++ lkIndRem37_fns).take k).drop j).map Fn.name := by
  have hAll : (lkIndSteps Ψ).map (·.fn.name) = (lkIndDecl6_fns ++ lkIndRem37_fns).map Fn.name := rfl
  rw [List.map_drop, List.map_take, hAll, ← List.map_take, ← List.map_drop]

private theorem list_not_mem_of_any_false_eb {fs : List Fn} {nm : Sym}
    (h : (fs.any fun g => g.name == nm) = false) : nm ∉ fs.map Fn.name := by
  intro hm
  obtain ⟨g, hg, hEq⟩ := List.mem_map.mp hm
  have ht : (fs.any fun g => g.name == nm) = true :=
    List.any_eq_true.mpr ⟨g, hg, beq_iff_eq.mpr hEq⟩
  rw [ht] at h; cases h

private theorem envFoldI_append_cons_eb (Γ₀ : Env) (pre post : List Env.InductiveWp5.EnvStep)
    (s : Env.InductiveWp5.EnvStep) :
    Env.InductiveWp5.envFold Γ₀ (pre ++ s :: post) =
      Env.InductiveWp5.envFold
        (Env.InductiveWp5.envBind (Env.InductiveWp5.envFold Γ₀ pre) s.fn.name s.fn.as s.fn.rs
          (s.mkSpec (Env.InductiveWp5.envFold Γ₀ pre)))
        post := by
  induction pre generalizing Γ₀ with
  | nil => rfl
  | cons a rest ih => exact ih _

private theorem envFold_extract_i_eb {Γ₀ : Env} {pre post : List Env.InductiveWp5.EnvStep}
    {s : Env.InductiveWp5.EnvStep} (hni : s.fn.name ∉ post.map (·.fn.name))
    {xs : Tup Val s.fn.as} {m : Mem 64} {Q : Post s.fn.rs} {X : XPost}
    (h : Env.InductiveWp5.envFold Γ₀ (pre ++ s :: post) s.fn.name s.fn.as s.fn.rs xs m Q X) :
    ∃ Q' : Post s.fn.rs,
      s.mkSpec (Env.InductiveWp5.envFold Γ₀ pre) xs m Q' (fun _ _ _ _ => False) ∧
      ∀ r m', Q' r m' → Q r m' := by
  rw [envFoldI_append_cons_eb,
    Env.InductiveWp5.envFold_notin _ post s.fn.name s.fn.as s.fn.rs hni] at h
  dsimp only [Env.InductiveWp5.envBind] at h
  simp only [and_self, ↓reduceDIte] at h
  exact h

private theorem envFold_enter_i_eb {Γ₀ : Env} {pre post : List Env.InductiveWp5.EnvStep}
    {s : Env.InductiveWp5.EnvStep} (hni : s.fn.name ∉ post.map (·.fn.name))
    {xs : Tup Val s.fn.as} {m : Mem 64} {Q : Post s.fn.rs} {X : XPost}
    (h : s.mkSpec (Env.InductiveWp5.envFold Γ₀ pre) xs m Q (fun _ _ _ _ => False)) :
    Env.InductiveWp5.envFold Γ₀ (pre ++ s :: post) s.fn.name s.fn.as s.fn.rs xs m Q X := by
  rw [envFoldI_append_cons_eb,
    Env.InductiveWp5.envFold_notin _ post s.fn.name s.fn.as s.fn.rs hni]
  dsimp only [Env.InductiveWp5.envBind]
  simp only [and_self, ↓reduceDIte]
  exact ⟨Q, h, fun _ _ hq => hq⟩

private theorem hni_pos_32_eb :
    ((((lkIndDecl6_fns ++ lkIndRem37_fns).take 32).drop 26).any
      fun g => g.name == "lk_ind_check_positivity") = false := by t_kernel_rfl

private theorem bv64_add_ofNat_eb (a : BitVec 64) (m n : Nat) :
    a + BitVec.ofNat 64 m + BitVec.ofNat 64 n = a + BitVec.ofNat 64 (m + n) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, Nat.add_assoc]

private theorem region16_of_ngen_dom_eb (ng pfx idx : BitVec 64) :
    HasFixedDom (lkNameGenMem ng pfx idx) (fun k => ∃ i < 16, k = ng + BitVec.ofNat 64 i) := by
  have h1 := hasFixedDom_cell64 ng pfx
  have h2 := hasFixedDom_cell64 (ng + 8#64) idx
  have hsep := hasFixedDom_sep h1 h2
  intro m hm k
  have hd := hsep m hm k
  rw [hd]; constructor
  · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
    · exact ⟨i, by omega, rfl⟩
    · exact ⟨8 + i, by omega, by simpa using bv64_add_ofNat_eb ng 8 i⟩
  · rintro ⟨i, hi, rfl⟩
    by_cases hlt : i < 8
    · exact Or.inl ⟨i, hlt, rfl⟩
    · refine Or.inr ⟨i - 8, by omega, ?_⟩
      have h8 : 8 + (i - 8) = i := by omega
      simpa [h8] using (bv64_add_ofNat_eb ng 8 (i - 8)).symm

private theorem bytes_agree_eb {p : BitVec 64} {bs1 bs2 : List UInt8} {R1 R2 : Mem 64 → Prop}
    {m : Mem 64} (hlen : bs1.length = bs2.length) (hfit : bs1.length ≤ 2 ^ 64)
    (hm1 : (bytes p bs1 ⋆ R1) m) (hm2 : (bytes p bs2 ⋆ R2) m) : bs1 = bs2 := by
  apply List.ext_getElem hlen
  intro i h1 h2
  have e1 := load_bytes_at h1 hfit hm1
  have e2 := load_bytes_at h2 (hlen ▸ hfit) hm2
  have hbv : bs1[i].toBitVec = bs2[i].toBitVec := by
    simpa [UInt8.toBitVec] using Option.some.inj (e1.symm.trans e2)
  exact UInt8.ofBitVec_toBitVec bs1[i] ▸ UInt8.ofBitVec_toBitVec bs2[i] ▸
    congrArg UInt8.ofBitVec hbv

public section

/-! ## 1. Fixed-Domain Header, NameGen, & ObjVec Frame Primitives -/

/-- Exact fixed `8`-byte domain of `LeanObjHdr.bytesRep.atPtr p h`. -/
theorem hasFixedDom_hdr_early (p : BitVec 64) (h : LeanObjHdr) :
    HasFixedDom (LeanObjHdr.bytesRep.atPtr p h)
      (fun k => ∃ i < 8, k = p + BitVec.ofNat 64 i) := by
  change HasFixedDom (bytes p (LeanObjHdr.toBytes h)) _
  have hb := hasFixedDom_bytes p (LeanObjHdr.toBytes h)
  have hlen : (LeanObjHdr.toBytes h).length = 8 := LeanObjHdr.toBytes_length h
  simpa [hlen] using hb

/-- Two `LeanObjHdr.bytesRep.atPtr p` footprints in the same `Mem 64` hold equal headers. -/
theorem sfEarlyHdr_agree {p : BitVec 64} {h1 h2 : LeanObjHdr} {R1 R2 : Mem 64 → Prop} {m : Mem 64}
    (hm1 : (LeanObjHdr.bytesRep.atPtr p h1 ⋆ R1) m)
    (hm2 : (LeanObjHdr.bytesRep.atPtr p h2 ⋆ R2) m) : h1 = h2 := by
  change (bytes p (LeanObjHdr.toBytes h1) ⋆ R1) m at hm1
  change (bytes p (LeanObjHdr.toBytes h2) ⋆ R2) m at hm2
  have hl1 : (LeanObjHdr.toBytes h1).length = 8 := LeanObjHdr.toBytes_length h1
  have hl2 : (LeanObjHdr.toBytes h2).length = 8 := LeanObjHdr.toBytes_length h2
  have hEqB := bytes_agree_eb (hl1.trans hl2.symm) (by omega) hm1 hm2
  have h1f := LeanObjHdr.fromBytes_toBytes h1
  have h2f := LeanObjHdr.fromBytes_toBytes h2
  rw [hEqB] at h1f
  exact h1f.symm.trans h2f

/-- Fixed-domain frame update for `LeanObjHdr.bytesRep.atPtr p`: updating `h1` to `hNew` preserves
every disjoint frame `P` alongside the callee's frame `R`! -/
theorem sfEarlyHdr_write_frame {p : BitVec 64} {h1 h2 hNew : LeanObjHdr}
    {P R : Mem 64 → Prop} {m : Mem 64}
    (hP : (LeanObjHdr.bytesRep.atPtr p h1 ⋆ P) m)
    (hR : (LeanObjHdr.bytesRep.atPtr p h2 ⋆ R) m) :
    h1 = h2 ∧
    ∃ R' : Mem 64 → Prop, (LeanObjHdr.bytesRep.atPtr p h1 ⋆ R') m ∧
      ∀ m', (LeanObjHdr.bytesRep.atPtr p hNew ⋆ R') m' →
        (LeanObjHdr.bytesRep.atPtr p hNew ⋆ R) m' ∧
        (LeanObjHdr.bytesRep.atPtr p hNew ⋆ P) m' := by
  have heq := sfEarlyHdr_agree hP hR; subst h2
  obtain ⟨mP, hmP, hPmP⟩ := sep_tighten_r hP
  obtain ⟨mR, hmR, hRmR⟩ := sep_tighten_r hR
  have hmEq := sep_fixedDom_cancel (hasFixedDom_hdr_early p h1) (hasFixedDom_hdr_early p h1) hmP hmR
  exact ⟨rfl, Eq mP, hmP, fun m' hm' =>
    ⟨sep_mono_r (fun _ h => h ▸ (hmEq ▸ hRmR)) hm',
     sep_mono_r (fun _ h => h ▸ hPmP) hm'⟩⟩

/-- Exact fixed `16`-byte domain of `lkNameGenMem ng pfx idx`. -/
theorem hasFixedDom_ngen_early (ng pfx idx : BitVec 64) :
    HasFixedDom (lkNameGenMem ng pfx idx)
      (fun k => ∃ i < 16, k = ng + BitVec.ofNat 64 i) :=
  region16_of_ngen_dom_eb ng pfx idx

/-- Fixed-domain frame update converting `region ng 16 ⋆ P` into `lkNameGenMem ng pfx idx ⋆ P`
alongside any caller frame `R` matching `region ng 16 ⋆ R`! -/
theorem sfEarlyNgen_write_frame {ng pfx idx : BitVec 64} {P R : Mem 64 → Prop} {m : Mem 64}
    (hP : (region ng 16 ⋆ P) m) (hR : (region ng 16 ⋆ R) m) :
    ∃ R' : Mem 64 → Prop, (region ng 16 ⋆ R') m ∧
      ∀ m', (lkNameGenMem ng pfx idx ⋆ R') m' →
        (lkNameGenMem ng pfx idx ⋆ R) m' ∧ (lkNameGenMem ng pfx idx ⋆ P) m' := by
  obtain ⟨mP, hmP, hPmP⟩ := sep_tighten_r hP
  obtain ⟨mR, hmR, hRmR⟩ := sep_tighten_r hR
  have hmEq := sep_fixedDom_cancel (hasFixedDom_region ng 16) (hasFixedDom_region ng 16) hmP hmR
  exact ⟨Eq mP, hmP, fun m' hm' =>
    ⟨sep_mono_r (fun _ h => h ▸ (hmEq ▸ hRmR)) hm',
     sep_mono_r (fun _ h => h ▸ hPmP) hm'⟩⟩

/-- Exact fixed `24`-byte domain of `lkIndObjVecMem v data sz cap`. -/
theorem hasFixedDom_objVec_early (v data sz cap : BitVec 64) :
    HasFixedDom (lkIndObjVecMem v data sz cap)
      (fun k => ∃ i < 24, k = v + BitVec.ofNat 64 i) := by
  have h1 := hasFixedDom_cell64 v data
  have h2 := hasFixedDom_cell64 (v + 8#64) sz
  have h3 := hasFixedDom_cell64 (v + 16#64) cap
  have hsep := hasFixedDom_sep (hasFixedDom_sep h1 h2) h3
  intro m hm k
  have hd := hsep m hm k
  rw [hd]; constructor
  · rintro ((⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩)
    · exact ⟨i, by omega, rfl⟩
    · exact ⟨8 + i, by omega, by simpa using bv64_add_ofNat_eb v 8 i⟩
    · exact ⟨16 + i, by omega, by simpa using bv64_add_ofNat_eb v 16 i⟩
  · rintro ⟨i, hi, rfl⟩
    by_cases h8 : i < 8
    · exact Or.inl (Or.inl ⟨i, h8, rfl⟩)
    · by_cases h16 : i < 16
      · refine Or.inl (Or.inr ⟨i - 8, by omega, ?_⟩)
        have hEq : 8 + (i - 8) = i := by omega
        simpa [hEq] using (bv64_add_ofNat_eb v 8 (i - 8)).symm
      · refine Or.inr ⟨i - 16, by omega, ?_⟩
        have hEq : 16 + (i - 16) = i := by omega
        simpa [hEq] using (bv64_add_ofNat_eb v 16 (i - 16)).symm

/-- Fixed-domain frame update for `lkIndObjVecMem v`: preserves any disjoint frame `P` alongside `R`
when updating `(data, sz, cap)` to `(data', sz', cap')`! -/
theorem sfEarlyObjVec_write_frame {v d1 s1 c1 d2 s2 c2 d' s' c' : BitVec 64}
    {P R : Mem 64 → Prop} {m : Mem 64}
    (hP : (lkIndObjVecMem v d1 s1 c1 ⋆ P) m)
    (hR : (lkIndObjVecMem v d2 s2 c2 ⋆ R) m) :
    d1 = d2 ∧ s1 = s2 ∧ c1 = c2 ∧
    ∃ R' : Mem 64 → Prop, (lkIndObjVecMem v d1 s1 c1 ⋆ R') m ∧
      ∀ m', (lkIndObjVecMem v d' s' c' ⋆ R') m' →
        (lkIndObjVecMem v d' s' c' ⋆ R) m' ∧ (lkIndObjVecMem v d' s' c' ⋆ P) m' := by
  have hd : d1 = d2 :=
    sfLoopCell64_agree (by dsimp only [lkIndObjVecMem] at hP; fperm hP)
      (by dsimp only [lkIndObjVecMem] at hR; fperm hR)
  have hs : s1 = s2 :=
    sfLoopCell64_agree (by dsimp only [lkIndObjVecMem] at hP; fperm hP)
      (by dsimp only [lkIndObjVecMem] at hR; fperm hR)
  have hc : c1 = c2 :=
    sfLoopCell64_agree (by dsimp only [lkIndObjVecMem] at hP; fperm hP)
      (by dsimp only [lkIndObjVecMem] at hR; fperm hR)
  subst d2; subst s2; subst c2
  obtain ⟨mP, hmP, hPmP⟩ := sep_tighten_r hP
  obtain ⟨mR, hmR, hRmR⟩ := sep_tighten_r hR
  have hmEq := sep_fixedDom_cancel (hasFixedDom_objVec_early v d1 s1 c1)
    (hasFixedDom_objVec_early v d1 s1 c1) hmP hmR
  exact ⟨rfl, rfl, rfl, Eq mP, hmP, fun m' hm' =>
    ⟨sep_mono_r (fun _ h => h ▸ (hmEq ▸ hRmR)) hm',
     sep_mono_r (fun _ h => h ▸ hPmP) hm'⟩⟩

/-- `lkIncSpec` frame preservation on null/tagged-scalar argument (`m' = m`). -/
theorem lkIncSpec_frame_pres_scalar {o : BitVec 64} {P : Mem 64 → Prop} {m : Mem 64} {Q : Post []}
    (hSc : o = 0#64 ∨ isTaggedScalar o = true) (hP : P m)
    (hSpec : lkIncSpec (o, ()) m Q (fun _ _ _ _ => False)) :
    lkIncSpec (o, ()) m (fun r m' => Q r m' ∧ P m' ∧ m' = m) (fun _ _ _ _ => False) := by
  dsimp only [lkIncSpec] at hSpec ⊢
  rw [ite_eq_left hSc] at hSpec ⊢
  exact ⟨hSpec, hP, rfl⟩

/-- `lkIncSpec` frame preservation on heap object `o`: increments `hdr` via `lkIncRcN hdr 1`
while preserving any disjoint frame `P` verbatim! -/
theorem lkIncSpec_frame_pres_heap {o : BitVec 64} {hdr : LeanObjHdr} {P : Mem 64 → Prop}
    {m : Mem 64} {Q : Post []}
    (hHeap : ¬ (o = 0#64 ∨ isTaggedScalar o = true))
    (hP : (LeanObjHdr.bytesRep.atPtr o hdr ⋆ P) m)
    (hSpec : lkIncSpec (o, ()) m Q (fun _ _ _ _ => False)) :
    lkIncSpec (o, ()) m
      (fun r m' => Q r m' ∧ (LeanObjHdr.bytesRep.atPtr o (lkIncRcN hdr 1) ⋆ P) m')
      (fun _ _ _ _ => False) := by
  dsimp only [lkIncSpec] at hSpec ⊢
  rw [ite_eq_right hHeap] at hSpec ⊢
  rcases hSpec with ⟨hdr2, R2, hm2, hk2⟩
  obtain ⟨rfl, R', hmR', hUpd⟩ := sfEarlyHdr_write_frame (hNew := lkIncRcN hdr 1) hP hm2
  exact ⟨hdr, R', hmR', fun m' hm' =>
    let ⟨hmR, hmP⟩ := hUpd m' hm'
    ⟨hk2 m' hmR, hmP⟩⟩

/-- `lkNgenInitSpec` frame preservation on null/scalar `pfx`: writes `lkNameGenMem ng pfx 0#64`
into `region ng 16` while preserving any disjoint frame `P` verbatim! -/
theorem lkNgenInitSpec_frame_pres_scalar {ng pfx : BitVec 64} {P : Mem 64 → Prop} {m : Mem 64}
    {Q : Post []} (hSc : pfx = 0#64 ∨ isTaggedScalar pfx = true)
    (hP : (region ng 16 ⋆ P) m)
    (hSpec : lkNgenInitSpec (ng, pfx, ()) m Q (fun _ _ _ _ => False)) :
    lkNgenInitSpec (ng, pfx, ()) m
      (fun r m' => Q r m' ∧ (lkNameGenMem ng pfx 0#64 ⋆ P) m')
      (fun _ _ _ _ => False) := by
  dsimp only [lkNgenInitSpec] at hSpec ⊢
  refine lkIncSpec_mono (pfx, ()) m _ _ _ _ (lkIncSpec_frame_pres_scalar hSc hP hSpec) ?_
  rintro ⟨⟩ m1 ⟨⟨R1, hm1, hk1⟩, hP1, rfl⟩
  obtain ⟨R', hmR', hUpd⟩ := sfEarlyNgen_write_frame (pfx := pfx) (idx := 0#64) hP1 hm1
  exact ⟨R', hmR', fun m2 hm2 => let ⟨hmR, hmP⟩ := hUpd m2 hm2; ⟨hk1 m2 hmR, hmP⟩⟩

/-- `lkNgenInitSpec` frame preservation on heap `pfx`: bumps `pfx`'s header `hdr → lkIncRcN hdr 1`,
writes `lkNameGenMem ng pfx 0#64` into `region ng 16`, and preserves any disjoint frame `P`! -/
theorem lkNgenInitSpec_frame_pres_heap {ng pfx : BitVec 64} {hdr : LeanObjHdr} {P : Mem 64 → Prop}
    {m : Mem 64} {Q : Post []}
    (hHeap : ¬ (pfx = 0#64 ∨ isTaggedScalar pfx = true))
    (hP : (LeanObjHdr.bytesRep.atPtr pfx hdr ⋆ region ng 16 ⋆ P) m)
    (hSpec : lkNgenInitSpec (ng, pfx, ()) m Q (fun _ _ _ _ => False)) :
    lkNgenInitSpec (ng, pfx, ()) m
      (fun r m' => Q r m' ∧
        (LeanObjHdr.bytesRep.atPtr pfx (lkIncRcN hdr 1) ⋆ lkNameGenMem ng pfx 0#64 ⋆ P) m')
      (fun _ _ _ _ => False) := by
  dsimp only [lkNgenInitSpec] at hSpec ⊢
  have hP0 : (LeanObjHdr.bytesRep.atPtr pfx hdr ⋆ (region ng 16 ⋆ P)) m := by fperm hP
  refine lkIncSpec_mono (pfx, ()) m _ _ _ _ (lkIncSpec_frame_pres_heap hHeap hP0 hSpec) ?_
  rintro ⟨⟩ m1 ⟨⟨R1, hm1, hk1⟩, hP1⟩
  have hP1' : (region ng 16 ⋆ (LeanObjHdr.bytesRep.atPtr pfx (lkIncRcN hdr 1) ⋆ P)) m1 := by
    fperm hP1
  obtain ⟨R', hmR', hUpd⟩ := sfEarlyNgen_write_frame (pfx := pfx) (idx := 0#64) hP1' hm1
  exact ⟨R', hmR', fun m2 hm2 => let ⟨hmR, hmP⟩ := hUpd m2 hm2; ⟨hk1 m2 hmR, by fperm hmP⟩⟩

/-- `lkDecNonFreeSpec` frame preservation on null/scalar argument (`m' = m`). -/
theorem lkDecNonFreeSpec_frame_pres_scalar {rt o : BitVec 64} {P : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i32]} (hSc : o = 0#64 ∨ isTaggedScalar o = true) (hP : P m)
    (hSpec : lkDecNonFreeSpec (rt, o, ()) m Q (fun _ _ _ _ => False)) :
    lkDecNonFreeSpec (rt, o, ()) m
      (fun r m' => Q r m' ∧ P m' ∧ m' = m) (fun _ _ _ _ => False) := by
  dsimp only [lkDecNonFreeSpec] at hSpec ⊢
  rw [ite_eq_left hSc] at hSpec ⊢
  exact ⟨hSpec, hP, rfl⟩

/-- `lkDecNonFreeSpec` frame preservation on shared heap object `o`: decrements `hdr → lkDecRc1 hdr`
while preserving any disjoint frame `P` verbatim! -/
theorem lkDecNonFreeSpec_frame_pres_heap {rt o : BitVec 64} {hdr : LeanObjHdr} {P : Mem 64 → Prop}
    {m : Mem 64} {Q : Post [i32]}
    (hHeap : ¬ (o = 0#64 ∨ isTaggedScalar o = true))
    (hP : (LeanObjHdr.bytesRep.atPtr o hdr ⋆ P) m)
    (hSpec : lkDecNonFreeSpec (rt, o, ()) m Q (fun _ _ _ _ => False)) :
    lkDecNonFreeSpec (rt, o, ()) m
      (fun r m' => Q r m' ∧ (LeanObjHdr.bytesRep.atPtr o (lkDecRc1 hdr) ⋆ P) m')
      (fun _ _ _ _ => False) := by
  dsimp only [lkDecNonFreeSpec] at hSpec ⊢
  rw [ite_eq_right hHeap] at hSpec ⊢
  rcases hSpec with ⟨hdr2, R2, hNotLast, hm2, hk2⟩
  obtain ⟨rfl, R', hmR', hUpd⟩ := sfEarlyHdr_write_frame (hNew := lkDecRc1 hdr) hP hm2
  exact ⟨hdr, R', hNotLast, hmR', fun m' hm' =>
    let ⟨hmR, hmP⟩ := hUpd m' hm'
    ⟨hk2 m' hmR, hmP⟩⟩

/-! ## 2. Additional Stage-7 `lkIndPreK` Unwrap / Enter & WP5 Lifting Lemmas -/

/-- Unwrap `"lk_ind_check_positivity"` (step `25`) from `lkIndPreK 32`. -/
theorem lkIndPre32_unwrap_check_positivity {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {st t : BitVec 64} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (h : lkIndPreK 32 Γext Ψ ro "lk_ind_check_positivity" ty2 [i32] (st, t, ()) m Q X) :
    ∃ Q' : Post [i32],
      lkIndCheckPositivitySpec
        (Env.InductiveWp5.cSpec (lkIndPreK 25 Γext Ψ ro) "lean__add_inductive_fn__whnf"
          ty3 tyExpE)
        (Env.InductiveWp5.cSpec (lkIndPreK 25 Γext Ψ ro) "lk_ind_has_ind_occ" ty2 [i32])
        (Env.InductiveWp5.cSpec (lkIndPreK 25 Γext Ψ ro) "lk_ind_mk_local_decl_for" ty2 ty1)
        (Env.InductiveWp5.cSpec (lkIndPreK 25 Γext Ψ ro) "lk_expr_instantiate1" ty3 ty1)
        (Env.InductiveWp5.cSpec (lkIndPreK 25 Γext Ψ ro) "lk_ind_is_valid_ind_app" ty2 ty1)
        (st, t, ()) m Q' (fun _ _ _ _ => False) ∧
      ∀ r m', Q' r m' → Q r m' := by
  have hsp := list_take_split_at_eb (lkIndSteps (Ψ ro)) (i := 25) (k := 32)
    (by omega) (by rw [lkIndSteps_len_eb]; omega)
  have hg : (lkIndSteps (Ψ ro))[25]'(by rw [lkIndSteps_len_eb]; omega) =
      ⟨lk_ind_check_positivity, fun Γ =>
        lkIndCheckPositivitySpec
          (Env.InductiveWp5.cSpec Γ "lean__add_inductive_fn__whnf" ty3 tyExpE)
          (Env.InductiveWp5.cSpec Γ "lk_ind_has_ind_occ" ty2 [i32])
          (Env.InductiveWp5.cSpec Γ "lk_ind_mk_local_decl_for" ty2 ty1)
          (Env.InductiveWp5.cSpec Γ "lk_expr_instantiate1" ty3 ty1)
          (Env.InductiveWp5.cSpec Γ "lk_ind_is_valid_ind_app" ty2 ty1)⟩ := rfl
  rw [hg] at hsp; dsimp only [lkIndPreK] at h ⊢; rw [hsp] at h
  exact envFold_extract_i_eb
    (by rw [lkIndSteps_drop_take_names_eb]; exact list_not_mem_of_any_false_eb hni_pos_32_eb) h

/-- Enter `"lk_ind_check_positivity"` (step `25`) into `lkIndPreK 32`. -/
theorem lkIndPre32_enter_check_positivity {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {st t : BitVec 64} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (h : lkIndCheckPositivitySpec
      (Env.InductiveWp5.cSpec (lkIndPreK 25 Γext Ψ ro) "lean__add_inductive_fn__whnf" ty3 tyExpE)
      (Env.InductiveWp5.cSpec (lkIndPreK 25 Γext Ψ ro) "lk_ind_has_ind_occ" ty2 [i32])
      (Env.InductiveWp5.cSpec (lkIndPreK 25 Γext Ψ ro) "lk_ind_mk_local_decl_for" ty2 ty1)
      (Env.InductiveWp5.cSpec (lkIndPreK 25 Γext Ψ ro) "lk_expr_instantiate1" ty3 ty1)
      (Env.InductiveWp5.cSpec (lkIndPreK 25 Γext Ψ ro) "lk_ind_is_valid_ind_app" ty2 ty1)
      (st, t, ()) m Q (fun _ _ _ _ => False)) :
    lkIndPreK 32 Γext Ψ ro "lk_ind_check_positivity" ty2 [i32] (st, t, ()) m Q X := by
  have hsp := list_take_split_at_eb (lkIndSteps (Ψ ro)) (i := 25) (k := 32)
    (by omega) (by rw [lkIndSteps_len_eb]; omega)
  have hg : (lkIndSteps (Ψ ro))[25]'(by rw [lkIndSteps_len_eb]; omega) =
      ⟨lk_ind_check_positivity, fun Γ =>
        lkIndCheckPositivitySpec
          (Env.InductiveWp5.cSpec Γ "lean__add_inductive_fn__whnf" ty3 tyExpE)
          (Env.InductiveWp5.cSpec Γ "lk_ind_has_ind_occ" ty2 [i32])
          (Env.InductiveWp5.cSpec Γ "lk_ind_mk_local_decl_for" ty2 ty1)
          (Env.InductiveWp5.cSpec Γ "lk_expr_instantiate1" ty3 ty1)
          (Env.InductiveWp5.cSpec Γ "lk_ind_is_valid_ind_app" ty2 ty1)⟩ := rfl
  rw [hg] at hsp; dsimp only [lkIndPreK] at h ⊢; rw [hsp]
  exact envFold_enter_i_eb
    (by rw [lkIndSteps_drop_take_names_eb]; exact list_not_mem_of_any_false_eb hni_pos_32_eb) h

/-- Pin `cell (t := i32) a v` across `Env.InductiveWp5.mRd32`. -/
theorem wp5_mRd32_pin_early {a : BitVec 64} {v : BitVec 32} {P : Mem 64 → Prop}
    {k1 k2 : BitVec 32 → Mem 64 → Prop} {m : Mem 64}
    (hm : (cell (t := i32) a v ⋆ P) m)
    (h : Env.InductiveWp5.mRd32 a k1 m)
    (hk : k1 v m → k2 v m) :
    Env.InductiveWp5.mRd32 a k2 m := by
  rcases h with ⟨v', R, hm', hk'⟩
  have heq : v' = v := sfLoopCell32_agree hm' hm
  subst v'
  exact ⟨v, R, hm', hk hk'⟩

/-- Update `cell (t := i32) a old → v` across `Env.InductiveWp5.mWr32`, preserving frame `P`. -/
theorem wp5_mWr32_update_early {a : BitVec 64} {old v : BitVec 32}
    {P k1 k2 : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell (t := i32) a old ⋆ P) m)
    (h : Env.InductiveWp5.mWr32 a v k1 m)
    (hk : ∀ m', (cell (t := i32) a v ⋆ P) m' → k1 m' → k2 m') :
    Env.InductiveWp5.mWr32 a v k2 m := by
  rcases h with ⟨old2, R, hm2, hk2⟩
  obtain ⟨rfl, R', hmR', hUpd⟩ := sfLoopCell32_write_frame (v := v) hm hm2
  exact ⟨old, R', hmR', fun m' hm' => let ⟨hR, hP⟩ := hUpd m' hm'; hk m' hP (hk2 m' hR)⟩

/-! ## 3. Concrete Early Heap-Denotation State Invariants (`Stages 0, 2, 3, 7`) -/

/-- Exact read-only Lean `List` spine denotation mapping a C0 list pointer `ts` to its element
pointers `xs : List (BitVec 64)` (`head` at `ts + 8#64`, `tail` at `ts + 16#64`, terminated by
`ts = 0#64 ∨ isTaggedScalar ts = true`). -/
@[expose] def LkIndTypeListAt (m : Mem 64) : BitVec 64 → List (BitVec 64) → Prop
  | ts, [] => ts = 0#64 ∨ isTaggedScalar ts = true
  | ts, hd :: rest =>
    ts ≠ 0#64 ∧ isTaggedScalar ts = false ∧
    (∃ R, (cell64 (ts + 8#64) hd ⋆ R) m) ∧
    ∃ nxt, (∃ R, (cell64 (ts + 16#64) nxt ⋆ R) m) ∧ LkIndTypeListAt m nxt rest

/-- Exact owned growable `LkIndObjVec` heap footprint (covering both the initial empty `data = 0`
state and any allocated `data ≠ 0` backing array with live capacity `allocCap`). -/
@[expose] def lkIndObjVecBufMem (rt v data sz cap : BitVec 64) (xs : List (BitVec 64))
    (regs : List RegionEntry) (live : AllocMap) : Mem 64 → Prop :=
  if data = 0#64 then
    fun m => sz = 0#64 ∧ cap = 0#64 ∧ xs = [] ∧
      (MultiHeapInv rt regs live ⋆ lkIndObjVecMem v 0#64 0#64 0#64) m
  else
    fun m => ∃ allocCap : Nat,
      live data = some allocCap ∧ xs.length = sz.toNat ∧
      sz.toNat ≤ cap.toNat ∧ cap.toNat * 8 ≤ allocCap ∧ allocCap < 2 ^ 64 ∧
      (MultiHeapInv rt regs live ⋆ lkIndObjVecMem v data sz cap ⋆
        lkU64Array data xs ⋆
        region (data + BitVec.ofNat 64 (sz.toNat * 8)) (allocCap - sz.toNat * 8)) m

/-- Concrete pointer & vector snapshot carried across Stage 0 (`lk_ind_state_new` exit). -/
structure SfIndEarlyStage0Snap where
  lpsP : BitVec 64
  npRaw : BitVec 64
  ngPfx : BitVec 64
  indData : BitVec 64
  indSz : BitVec 64
  indCap : BitVec 64
  nindP : BitVec 64
  projP : BitVec 64
  etaP : BitVec 64
  itPtrs : List (BitVec 64)

/-- Exact Stage-0 heap-denotation invariant produced by compiled `lk_ind_state_new` (`self ≠ 0#64`):
pins `sfIndStateNewPinMem` (`rt`, `pool`, `envPtr`, `opsPtr`, `lpsP`, `np`), `lkNameGenMem`,
`ind_types` vector `(indData, indSz, indCap)` aligned with `tys`, and zero-initialized
`nindices`/`m_has_projs`/`m_has_eta` scratch arrays! -/
structure SfIndEarlyStage0Inv (den : LkHeapDen)
    (lkenv : LkEnv) (rt pool envPtr opsPtr self : BitVec 64)
    (lps : List LkName) (np : Nat) (tys : List LkInductiveType)
    (s : SfIndEarlyStage0Snap) (m : Mem 64) : Prop where
  self_ne : self ≠ 0#64
  ngPfx_ne : s.ngPfx ≠ 0#64
  pin_mem : ∃ R, (sfIndStateNewPinMem self rt pool envPtr opsPtr s.lpsP (lkUnbox s.npRaw) ⋆ R) m
  ngen_mem : ∃ R, (lkNameGenMem (self + 32#64) s.ngPfx 0#64 ⋆ R) m
  indVec_mem : ∃ R, (lkIndObjVecMem (self + 168#64) s.indData s.indSz s.indCap ⋆ R) m
  arrays_mem : ∃ R, (cell64 (self + 144#64) s.nindP ⋆ cell64 (self + 272#64) s.projP ⋆
    cell64 (self + 280#64) s.etaP ⋆ R) m
  itPtrs_len : s.itPtrs.length = s.indSz.toNat
  tys_len : s.indSz.toNat = tys.length
  indSz_fit : s.indSz.toNat * 8 < 2 ^ 64
  itPtrs_arr : s.indSz ≠ 0#64 → ∃ R, (lkU64Array s.indData s.itPtrs ⋆ R) m
  zero_arrays : s.indSz ≠ 0#64 →
    ∃ R, (array64 s.nindP (List.replicate s.indSz.toNat 0#64) ⋆
      bytes s.projP (List.replicate s.indSz.toNat 0) ⋆
      bytes s.etaP (List.replicate s.indSz.toNat 0) ⋆ R) m
  np_eq : (lkUnbox s.npRaw).toNat = np
  den_env : den.denEnv m envPtr lkenv
  den_lps : den.denLps m s.lpsP lps

/-- Existential Stage-0 state predicate (`StInv 0`) hiding `SfIndEarlyStage0Snap`. -/
@[expose] def SfIndEarlySt0 (den : LkHeapDen)
    (lkenv : LkEnv) (rt pool envPtr opsPtr self : BitVec 64)
    (lps : List LkName) (np : Nat) (tys : List LkInductiveType) (m : Mem 64) : Prop :=
  ∃ s, SfIndEarlyStage0Inv den lkenv rt pool envPtr opsPtr self lps np tys s m

/-- Extract Stage-0 `pool`/`envPtr` cell agreement directly from `SfIndEarlySt0`. -/
theorem sfIndEarlyStage0Inv_pool_env {den : LkHeapDen} {lkenv : LkEnv}
    {rt pool envPtr opsPtr self : BitVec 64} {lps : List LkName} {np : Nat}
    {tys : List LkInductiveType} {m : Mem 64}
    (h : SfIndEarlySt0 den lkenv rt pool envPtr opsPtr self lps np tys m) :
    (∀ p R, (cell64 (self + 8#64) p ⋆ R) m → p = pool) ∧
    (∀ e R, (cell64 (self + 16#64) e ⋆ R) m → e = envPtr) := by
  rcases h with ⟨_, ⟨_, _, hpin, _⟩⟩
  exact sfIndStateNewPinMem_pool_env hpin

/-- Concrete pointer & flag snapshot carried across Stage 2 (`check_inductive_types` exit). -/
structure SfIndEarlyStage2Snap where
  lpsP : BitVec 64
  npRaw : BitVec 64
  lvls : BitVec 64
  resLvl : BitVec 64
  isNotZ : BitVec 32
  isImpred : BitVec 32
  hasLE : BitVec 32
  indData : BitVec 64
  indSz : BitVec 64
  indCap : BitVec 64
  nindP : BitVec 64
  projP : BitVec 64
  etaP : BitVec 64
  itPtrs : List (BitVec 64)

/-- Exact Stage-2 heap-denotation invariant produced by compiled `check_inductive_types`
(`ok = true`): pins `m_levels = lvls ≠ 0#64`, `m_result_level`, `is_never_zero`, `is_impred`,
`has_large_elim`, `ind_types`, `nindices`, and `LkIndPhase1RunFacts` telescope/sort/freshness
obligations for `vd`! -/
structure SfIndEarlyStage2Inv (den : LkHeapDen)
    (env : Spec.VEnv) (lkenv : LkEnv) (rt pool envPtr opsPtr self : BitVec 64)
    (lps : List LkName) (np : Nat) (tys : List LkInductiveType) (vd : VInductDecl)
    (s : SfIndEarlyStage2Snap) (m : Mem 64) : Prop where
  lvls_ne : s.lvls ≠ 0#64
  pin_mem : ∃ R, (sfIndStateNewPinMem self rt pool envPtr opsPtr s.lpsP (lkUnbox s.npRaw) ⋆ R) m
  lvls_mem : ∃ R, (cell64 (self + 104#64) s.lvls ⋆ R) m
  sort_flags_mem : ∃ R, (cell64 (self + 112#64) s.resLvl ⋆
    cell (t := i32) (self + 120#64) s.isNotZ ⋆ cell (t := i32) (self + 264#64) s.isImpred ⋆
    cell (t := i32) (self + 268#64) s.hasLE ⋆ R) m
  indVec_mem : ∃ R, (lkIndObjVecMem (self + 168#64) s.indData s.indSz s.indCap ⋆ R) m
  arrays_mem : ∃ R, (cell64 (self + 144#64) s.nindP ⋆ cell64 (self + 272#64) s.projP ⋆
    cell64 (self + 280#64) s.etaP ⋆ R) m
  lps_nodup : lps.Nodup
  nonempty : vd.types ≠ []
  uvars_eq : vd.uvars = lps.length
  nparams_eq : vd.numParams = np
  np_eq : (lkUnbox s.npRaw).toNat = np
  types_len : vd.types.length = tys.length
  indSz_eq : s.indSz.toNat = vd.types.length
  itPtrs_len : s.itPtrs.length = s.indSz.toNat
  indSz_fit : s.indSz.toNat * 8 < 2 ^ 64
  level_wf : vd.level.WF vd.uvars
  params_wf : VTelescopeWF env vd.uvars [] vd.params
  indices_wf : ∀ it ∈ vd.types, VTelescopeWF env vd.uvars vd.params.reverse it.indices
  isNotZ_sound : s.isNotZ ≠ 0#32 → vd.level.IsNotZero
  isImpred_sound : s.isImpred ≠ 0#32 → vd.level.IsZero
  ind_rec_fresh : ∀ it ∈ vd.types,
    env.constants it.name = none ∧ env.constants it.name.mkRec = none
  nind_exact : ∀ (d : Nat) (vIt : VInductType),
    vd.types[d]? = some vIt →
    ∃ R, (cell64 (s.nindP + BitVec.ofNat 64 (d * 8)) (BitVec.ofNat 64 vIt.indices.length) ⋆ R) m
  den_env : den.denEnv m envPtr lkenv

/-- Existential Stage-2 state predicate (`StInv 2`). -/
@[expose] def SfIndEarlySt2 (den : LkHeapDen)
    (env : Spec.VEnv) (lkenv : LkEnv) (rt pool envPtr opsPtr self : BitVec 64)
    (lps : List LkName) (np : Nat) (tys : List LkInductiveType) (vd : VInductDecl)
    (m : Mem 64) : Prop :=
  ∃ s, SfIndEarlyStage2Inv den env lkenv rt pool envPtr opsPtr self lps np tys vd s m

/-- Concrete Stage-3 snapshot extending `SfIndEarlyStage2Snap` with `projBytes` & `etaBytes`. -/
structure SfIndEarlyStage3Snap extends SfIndEarlyStage2Snap where
  projBytes : List (BitVec 8)
  etaBytes : List (BitVec 8)

/-- Exact Stage-3 heap-denotation invariant produced by compiled `init_projs_eta` (`ok = true`):
extends `SfIndEarlyStage2Inv` with verified `m_has_projs`/`m_has_eta` byte arrays, per-row
`lkProjsEtaStepOk` soundness, and Stage-5 `eta0 → fieldSorts.IsZero` hook! -/
structure SfIndEarlyStage3Inv (den : LkHeapDen)
    (env : Spec.VEnv) (lkenv : LkEnv) (rt pool envPtr opsPtr self : BitVec 64)
    (lps : List LkName) (np : Nat) (tys : List LkInductiveType) (vd : VInductDecl)
    (s : SfIndEarlyStage3Snap) (m : Mem 64) : Prop where
  toStage2 : SfIndEarlyStage2Inv den env lkenv rt pool envPtr opsPtr self lps np tys vd
    s.toSfIndEarlyStage2Snap m
  projBytes_len : s.projBytes.length = s.indSz.toNat
  etaBytes_len : s.etaBytes.length = s.indSz.toNat
  proj_cells : ∀ (d : Nat) (bp : BitVec 8), s.projBytes[d]? = some bp →
    ∃ R, (cell (t := i8) (s.projP + BitVec.ofNat 64 d) bp ⋆ R) m
  eta_cells : ∀ (d : Nat) (be : BitVec 8), s.etaBytes[d]? = some be →
    ∃ R, (cell (t := i8) (s.etaP + BitVec.ofNat 64 d) be ⋆ R) m
  projsEta_rows_ok : ∀ (d : Nat) (vIt : VInductType) (bp be : BitVec 8),
    vd.types[d]? = some vIt → s.projBytes[d]? = some bp → s.etaBytes[d]? = some be →
    lkProjsEtaStepOk bp be (BitVec.ofNat 64 vIt.ctors.length)
      (BitVec.ofNat 64 vIt.indices.length) s.isImpred vd.isRec = true
  eta_fields_prop : ∀ (be : BitVec 8), s.etaBytes[0]? = some be → be ≠ 0#8 →
    ∀ it c, vd.types = [it] → it.ctors = [c] →
      ∀ i, i < c.fields.length → (c.fieldSorts.getD i .zero).IsZero

/-- Existential Stage-3 state predicate (`StInv 3`). -/
@[expose] def SfIndEarlySt3 (den : LkHeapDen)
    (env : Spec.VEnv) (lkenv : LkEnv) (rt pool envPtr opsPtr self : BitVec 64)
    (lps : List LkName) (np : Nat) (tys : List LkInductiveType) (vd : VInductDecl)
    (m : Mem 64) : Prop :=
  ∃ s, SfIndEarlyStage3Inv den env lkenv rt pool envPtr opsPtr self lps np tys vd s m

/-- Exact Stage-7 heap-denotation invariant produced by compiled `check_constructors` (`ok = true`):
extends `SfIndEarlyStage3Inv` with `LkIndPhase1RunFacts.ctors_wf` (strict positivity, universe
bounds, return-index typing, no inductive occs in return indices), constructor name freshness &
distinctness, and restored pre-axiom `env`! -/
structure SfIndEarlyStage7Inv (den : LkHeapDen)
    (env : Spec.VEnv) (lkenv : LkEnv) (rt pool envPtr opsPtr self : BitVec 64)
    (lps : List LkName) (np : Nat) (tys : List LkInductiveType) (vd : VInductDecl)
    (s : SfIndEarlyStage3Snap) (m : Mem 64) : Prop where
  toStage3 : SfIndEarlyStage3Inv den env lkenv rt pool envPtr opsPtr self lps np tys vd s m
  ctors_wf : ∀ it ∈ vd.types, ∀ c ∈ it.ctors,
    VCtorFieldsWF vd (vd.addIndTypes env) 0 vd.params.reverse c.fields c.fieldSorts ∧
    (∀ idx ∈ c.indices, vd.hasIndOcc idx = false) ∧
    VIndexArgsWF (vd.addIndTypes env) vd.uvars vd.numParams c.fields.length
      (c.fields.reverse ++ vd.params.reverse) [] c.indices it.indices
  ctors_nodup : ∀ it ∈ vd.types, (it.ctors.map VInductCtor.name).Nodup
  ctors_fresh : ∀ it ∈ vd.types, ∀ c ∈ it.ctors, env.constants c.name = none

/-- Existential Stage-7 state predicate (`StInv 7`). -/
@[expose] def SfIndEarlySt7 (den : LkHeapDen)
    (env : Spec.VEnv) (lkenv : LkEnv) (rt pool envPtr opsPtr self : BitVec 64)
    (lps : List LkName) (np : Nat) (tys : List LkInductiveType) (vd : VInductDecl)
    (m : Mem 64) : Prop :=
  ∃ s, SfIndEarlyStage7Inv den env lkenv rt pool envPtr opsPtr self lps np tys vd s m

end

/-! ## 4. Direct `#assert_std3` on 100% of Public Declarations -/

#assert_std3 hasFixedDom_hdr_early
#assert_std3 sfEarlyHdr_agree
#assert_std3 sfEarlyHdr_write_frame
#assert_std3 hasFixedDom_ngen_early
#assert_std3 sfEarlyNgen_write_frame
#assert_std3 hasFixedDom_objVec_early
#assert_std3 sfEarlyObjVec_write_frame
#assert_std3 lkIncSpec_frame_pres_scalar
#assert_std3 lkIncSpec_frame_pres_heap
#assert_std3 lkNgenInitSpec_frame_pres_scalar
#assert_std3 lkNgenInitSpec_frame_pres_heap
#assert_std3 lkDecNonFreeSpec_frame_pres_scalar
#assert_std3 lkDecNonFreeSpec_frame_pres_heap
#assert_std3 lkIndPre32_unwrap_check_positivity
#assert_std3 lkIndPre32_enter_check_positivity
#assert_std3 wp5_mRd32_pin_early
#assert_std3 wp5_mWr32_update_early
#assert_std3 LkIndTypeListAt
#assert_std3 lkIndObjVecBufMem
#assert_std3 SfIndEarlyStage0Snap
#assert_std3 SfIndEarlyStage0Inv
#assert_std3 SfIndEarlySt0
#assert_std3 sfIndEarlyStage0Inv_pool_env
#assert_std3 SfIndEarlyStage2Snap
#assert_std3 SfIndEarlyStage2Inv
#assert_std3 SfIndEarlySt2
#assert_std3 SfIndEarlyStage3Snap
#assert_std3 SfIndEarlyStage3Inv
#assert_std3 SfIndEarlySt3
#assert_std3 SfIndEarlyStage7Inv
#assert_std3 SfIndEarlySt7

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndLoopsSemEarly
