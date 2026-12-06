/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Arm64.Isa
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.Examples.Kissat.Src.Full
public import LeanQbe.T.Examples.Kissat.Build.Inl.Full
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Full
public import LeanQbe.T.Examples.Bitblast.Src.Split
public import LeanQbe.T.Examples.Bitblast.FidelityPlanBridge
public import LeanQbe.T.Examples.Bitblast.Build.Arm64.Core
public import LeanQbe.T.Examples.Bitblast.Build.Arm64.KEntry
public import LeanQbe.T.Examples.Bitblast.Build.Arm64.KEmitData
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.Bitblast.Build.CertHelpers
import LeanQbe.T.Arm64.KissatFidelityObj
import LeanQbe.T.Examples.Bitblast.Build.Arm64.KHints.S15

/-!
# Zero-Recomp Modular Linked Certificate for `Kissat + Bitblast` (AAPCS64 Arm64)

Assembles `kbCert := (Full.fullCert.append Core.coreLC).append KEntry.kEntryLC` with zero Kissat
recompilation and links it directly to computable `KEmitData.{fns, hints}` (`kb_emit_eq`), closing
`emit_asm` Gap #1.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Bitblast.Build.Arm64.KLinked

open LeanQbe.T LeanQbe.T.Arm64
open LeanQbe.T.Examples
open LeanQbe.T.Examples.Kissat.Src.Full
open LeanQbe.T.Examples.Kissat.Build.Inl.Full
open LeanQbe.T.Examples.Bitblast.Src.Split
open LeanQbe.T.Examples.Bitblast.FidelityPlanBridge
open LeanQbe.T.Examples.Bitblast.Build.CertHelpers

/-- Intermediate linked module `(kissatModule.inlinePlan fullPlan).fns ++ bbCoreFns`. -/
@[expose] def kbCoreMod : Module :=
  { fns := (kissatModule.inlinePlan fullPlan).fns ++ bbCoreFns,
    externs := [], exits := [] }

/-- Combined Kissat + Bitblast linked module (`bitblastPlanLinkedModOfPkg`). -/
@[expose] def kbMod : Module :=
  { fns := (kissatModule.inlinePlan fullPlan).fns ++ bitblastModule.fns,
    externs := [], exits := [] }

private theorem stringsNodup_append_of_disj
    {xs ys : List String}
    (hx : stringsNodup xs = true) (hy : stringsNodup ys = true)
    (hdisj : ∀ y ∈ ys, y ∉ xs) :
    stringsNodup (xs ++ ys) = true := by
  have hnd : (xs ++ ys).Nodup :=
    List.nodup_append.mpr
      ⟨stringsNodup_nodup hx, stringsNodup_nodup hy,
       fun _ hxmem y hymem heq => hdisj y hymem (heq ▸ hxmem)⟩
  have hmap : ((xs ++ ys).map fun (s : String) => s.toList.reverse).Nodup := by
    refine List.Pairwise.map (R := (· ≠ ·)) (fun (s : String) => s.toList.reverse) ?_ hnd
    intro a b hab heq
    have hrev := congrArg List.reverse heq
    simp only [List.reverse_reverse] at hrev
    exact hab (String.ext hrev)
  exact listNodup_iff.mpr hmap

/-- Compose two pre-verified `checkLinkList` proofs incrementally without re-checking
`checkChunksExt` on `c₁`, `fnNameOk`, or quadratic `stringsNodup (c₁ ++ c₂)`. -/
theorem checkLinkList_append_disj
    {T : Target} {L : TargetLayout T} {lt : LegalTarget} {nX : Nat}
    {ext₀ ext₂ : List (SigEntry × Nat)}
    (c₁ c₂ : List (CompiledChunk T lt [] nX))
    (h₁ : checkLinkList L ext₀ c₁ = true)
    (h₂ : checkLinkList L ext₂ c₂ = true)
    (hext : checkChunksExt (chunksNextExt ext₀ c₁) c₂ = true)
    (hdisj : ∀ s ∈ (chunksFns c₂).map Fn.name, s ∉ (chunksFns c₁).map Fn.name)
    (hsmall : L.progSmall (chunksCode (c₁ ++ c₂) ++ ([] : List Sym).map T.frame.label) = true) :
    checkLinkList L ext₀ (c₁ ++ c₂) = true := by
  have hp₁ := checkLinkList_parts h₁
  have hp₂ := checkLinkList_parts h₂
  have hchunksExt : checkChunksExt ext₀ (c₁ ++ c₂) = true := by
    rw [checkChunksExt_append]
    simp only [Bool.and_eq_true]
    exact ⟨hp₁.1, hext⟩
  have hfnOk : ((chunksFns (c₁ ++ c₂)).map Fn.name).all fnNameOk = true := by
    rw [chunksFns_append, List.map_append, List.all_append, Bool.and_eq_true]
    exact ⟨hp₁.2.1, hp₂.2.1⟩
  have hexOk : ([] : List Sym).all fnNameOk = true := rfl
  have hnodup : stringsNodup ((chunksFns (c₁ ++ c₂)).map Fn.name ++ []) = true := by
    rw [List.append_nil, chunksFns_append, List.map_append]
    have hnd1 : stringsNodup ((chunksFns c₁).map Fn.name) = true := by
      have h := h₁
      dsimp only [checkLinkList] at h
      simp only [Bool.and_eq_true, List.append_nil] at h
      exact h.1.2
    have hnd2 : stringsNodup ((chunksFns c₂).map Fn.name) = true := by
      have h := h₂
      dsimp only [checkLinkList] at h
      simp only [Bool.and_eq_true, List.append_nil] at h
      exact h.1.2
    exact stringsNodup_append_of_disj hnd1 hnd2 hdisj
  dsimp only [checkLinkList]
  simp only [Bool.and_eq_true]
  exact ⟨⟨⟨⟨hchunksExt, hfnOk⟩, hexOk⟩, hnodup⟩, hsmall⟩

/-- Combine two `< 2 ^ 63` directive-size bounds into `L.progSmall` on concatenated chunks. -/
theorem progSmall_append_lt63
    {T : Target} {L : TargetLayout T} {lt : LegalTarget} {nX : Nat}
    (dirSize : T.Directive → Nat)
    (hps : ∀ p, L.progSmall p = decide ((p.map dirSize).sum < 2 ^ 64))
    (c₁ c₂ : List (CompiledChunk T lt [] nX))
    (h1 : (chunksCode c₁ |>.map dirSize).sum < 2 ^ 63)
    (h2 : (chunksCode c₂ |>.map dirSize).sum < 2 ^ 63) :
    L.progSmall (chunksCode (c₁ ++ c₂) ++ ([] : List Sym).map T.frame.label) = true := by
  rw [hps, List.map_nil, List.append_nil, SegChunks.chunksCode_append, List.map_append,
    List.sum_append, decide_eq_true_eq]
  omega

/-- Prove `∀ s ∈ fs₂.map Fn.name, s ∉ fs₁.map Fn.name` in `O(|fs₁| + |fs₂|)` via a separating
name predicate `p`. -/
theorem disj_of_pred (p : String → Bool) {fs₁ fs₂ : List Fn}
    (h1 : (fs₁.map Fn.name).all (fun s => !p s) = true)
    (h2 : (fs₂.map Fn.name).all p = true) :
    ∀ s ∈ fs₂.map Fn.name, s ∉ fs₁.map Fn.name := by
  intro s hs2 hs1
  have hp2 := List.all_eq_true.mp h2 s hs2
  have hp1 := List.all_eq_true.mp h1 s hs1
  rw [hp2] at hp1
  cases hp1

/-- Prove singleton name disjointness `∀ s ∈ [f₂].map Fn.name, s ∉ fs₁.map Fn.name` in
`O(|fs₁|)`. -/
theorem disj_singleton_of_not_contains {fs₁ : List Fn} {f₂ : Fn}
    (h : !(fs₁.map Fn.name).contains f₂.name = true) :
    ∀ s ∈ ([f₂] : List Fn).map Fn.name, s ∉ fs₁.map Fn.name := by
  intro s hs hmem
  simp only [List.map_cons, List.map_nil, List.mem_singleton] at hs
  subst hs
  rw [List.contains_iff_mem.mpr hmem] at h
  cases h

private def isBvName (s : String) : Bool :=
  match s.toByteArray.data.toList with
  | b0 :: b1 :: b2 :: _ =>
    b0.toBitVec.toNat == 98 && b1.toBitVec.toNat == 118 && b2.toBitVec.toNat == 95
  | _ => false

theorem h_kbCore_fns :
    kbCoreMod.fns =
      LeanQbe.T.Examples.Kissat.Build.Arm64.Full.inlMod.fns ++ bbCoreModule.fns :=
  rfl

private theorem fullCert_code_lt :
    ((chunksCode LeanQbe.T.Examples.Kissat.Build.Arm64.Full.fullCert.chunks).map
      armDirSize).sum < 2 ^ 62 :=
  of_decide_eq_true (by t_kernel_rfl)

private theorem coreLC_code_lt :
    ((chunksCode Core.coreLC.chunks).map armDirSize).sum < 2 ^ 62 :=
  of_decide_eq_true (by t_kernel_rfl)

theorem h_kbCore_link :
    checkLinkList armLayout []
      (LeanQbe.T.Examples.Kissat.Build.Arm64.Full.fullCert.chunks ++
        Core.coreLC.chunks) = true := by
  refine checkLinkList_append_disj
    LeanQbe.T.Examples.Kissat.Build.Arm64.Full.fullCert.chunks Core.coreLC.chunks
    LeanQbe.T.Examples.Kissat.Build.Arm64.Full.fullCert.linkCheck Core.coreLC.linkCheck
    (by t_kernel_rfl) ?_ ?_
  · rw [← LeanQbe.T.Examples.Kissat.Build.Arm64.Full.fullCert.fns_eq, ← Core.coreLC.fns_eq]
    exact disj_of_pred isBvName (by t_kernel_rfl) (by t_kernel_rfl)
  · exact progSmall_append_lt63 armDirSize (fun _ => rfl) _ _
      (Nat.lt_trans fullCert_code_lt (by decide)) (Nat.lt_trans coreLC_code_lt (by decide))

/-- Intermediate cert linking `Kissat.Build.Arm64.Full` and `Bitblast.Build.Arm64.Core`. -/
@[expose] noncomputable def kbCoreCert :
    LinkedCert armTarget armLayout armLegalTarget armLabelClean kbCoreMod [] [] 0 2048 :=
  LeanQbe.T.Examples.Kissat.Build.Arm64.Full.fullCert.append Core.coreLC
    h_kbCore_fns h_kbCore_link

/-- Cached `< 2 ^ 63` byte-size bound on `kbCoreCert.chunks` for downstream linkers. -/
theorem kbCore_code_lt :
    ((chunksCode kbCoreCert.chunks).map armDirSize).sum < 2 ^ 63 := by
  have hsum :
      ((chunksCode kbCoreCert.chunks).map armDirSize).sum =
        ((chunksCode LeanQbe.T.Examples.Kissat.Build.Arm64.Full.fullCert.chunks).map
            armDirSize).sum +
          ((chunksCode Core.coreLC.chunks).map armDirSize).sum := by
    change ((chunksCode (LeanQbe.T.Examples.Kissat.Build.Arm64.Full.fullCert.chunks ++
        Core.coreLC.chunks)).map armDirSize).sum = _
    rw [SegChunks.chunksCode_append, List.map_append, List.sum_append]
  rw [hsum]
  exact Nat.lt_trans (Nat.add_lt_add fullCert_code_lt coreLC_code_lt) (by decide)

theorem h_kb_fns :
    kbMod.fns = kbCoreMod.fns ++ bbKEntryModule.fns := by
  change (kissatModule.inlinePlan fullPlan).fns ++ (bbCoreFns ++ [bvSolveBytesFn]) =
    ((kissatModule.inlinePlan fullPlan).fns ++ bbCoreFns) ++ [bvSolveBytesFn]
  exact (List.append_assoc _ _ _).symm

private theorem kEntryLC_code_lt :
    ((chunksCode KEntry.kEntryLC.chunks).map armDirSize).sum < 2 ^ 63 :=
  of_decide_eq_true (by t_kernel_rfl)

theorem h_kb_link :
    checkLinkList armLayout [] (kbCoreCert.chunks ++ KEntry.kEntryLC.chunks) = true := by
  refine checkLinkList_append_disj kbCoreCert.chunks KEntry.kEntryLC.chunks
    kbCoreCert.linkCheck KEntry.kEntryLC.linkCheck (by t_kernel_rfl) ?_ ?_
  · rw [← kbCoreCert.fns_eq, ← KEntry.kEntryLC.fns_eq]
    change ∀ s ∈ ([bvSolveBytesFn] : List Fn).map Fn.name, s ∉ kbCoreMod.fns.map Fn.name
    exact disj_singleton_of_not_contains (by t_kernel_rfl)
  · exact progSmall_append_lt63 armDirSize (fun _ => rfl) _ _ kbCore_code_lt kEntryLC_code_lt

/-- Modular linked cert `(Full.fullCert.append coreLC).append kEntryLC` (`maxBound = 2048`). -/
@[expose] noncomputable def kbCert :
    LinkedCert armTarget armLayout armLegalTarget armLabelClean kbMod [] [] 0 2048 :=
  kbCoreCert.append KEntry.kEntryLC h_kb_fns h_kb_link

theorem kb_fns_eq : KEmitData.fns = chunksFns kbCert.chunks := by
  have h0 : KEmitData.fns = kbMod.fns := by
    change ((kissatModule.inlinePlan fullPlan).fns ++ bbCoreFns) ++ [bvSolveBytesFn] =
      (kissatModule.inlinePlan fullPlan).fns ++ (bbCoreFns ++ [bvSolveBytesFn])
    exact List.append_assoc _ _ _
  rw [h0]
  exact kbCert.fns_eq

theorem kb_bound_le : kbCert.bound "bv_solve_bytes" ≤ 2048 :=
  kbCert.bound_le_max "bv_solve_bytes"

theorem h_kissat_hints :
    KEmitData.kissatHints =
      chunksHints LeanQbe.T.Examples.Kissat.Build.Arm64.Full.fullCert.chunks :=
  LeanQbe.T.Arm64.KissatFidelityObj.fid_arm64_hints_eq

theorem kb_hints_eq : KEmitData.hints = chunksHints kbCert.chunks := by
  have h1 :
      KEmitData.hints =
        KEmitData.kissatHints ++
          (LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core.hints ++
           LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.KEntry.hints) := by
    change (KEmitData.kissatHints ++
        LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core.hints) ++
      LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.KEntry.hints = _
    exact List.append_assoc _ _ _
  have h2 : kbCert.chunks = kbCoreCert.chunks ++ KEntry.kEntryLC.chunks := rfl
  have h3 :
      kbCoreCert.chunks =
        LeanQbe.T.Examples.Kissat.Build.Arm64.Full.fullCert.chunks ++ Core.coreLC.chunks := rfl
  rw [h1, h2, h3, chunksHints_append, chunksHints_append, List.append_assoc, h_kissat_hints]
  have htail :
      LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.Core.hints ++
          LeanQbe.T.Examples.Bitblast.Build.Oracle.Arm64.KEntry.hints =
        chunksHints Core.coreLC.chunks ++ chunksHints KEntry.kEntryLC.chunks := by
    rw [KHints.S15.core_hints_eq, KHints.S15.kEntry_hints_eq]
    rfl
  rw [htail]

/-- Kernel-proven bridge connecting `KEmitData.{fns, hints}` directly to `kbCert`. -/
theorem kb_emit_eq :
    compileModule armIsa armLegalTarget armTarget.frame.raBytes [] [] 0
        KEmitData.fns KEmitData.hints =
      Except.ok (kbCert.code, kbCert.bounds) := by
  rw [kb_fns_eq, kb_hints_eq]
  exact kbCert.compiled.compileModule_eq

end LeanQbe.T.Examples.Bitblast.Build.Arm64.KLinked
