/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.LcnfC0Ffi
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.LeanLCNF.Runtime.Proofs.Full
public import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.Ffi
public import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.FfiNv
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Ffi.lcnf_ffi_get_end
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Ffi.lcnf_ffi_carve_scratch
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Ffi.lcnf_ffi_restore_scratch
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Ffi.lcnf_ffi_ba_ptr
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Ffi.lcnf_ffi_ba_len
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Ffi.lcnf_ffi_mk_ok
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Ffi.lcnf_ffi_ba_of_bytes
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Ffi.lcnf_ffi_ba_wrap_ok
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Ffi.lcnf_ffi_sentinel_byte_idx
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Ffi.lcnf_ffi_nat_bytes_len
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Ffi.lcnf_ffi_nat_bytes_ptr
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Ffi.lcnf_ffi_nat_of_bytes
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Ffi.lcnf_ffi_nat_wrap_ok
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Ffi.lcnf_ffi_ba_to_nat_s
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Ffi.lcnf_ffi_nat_s_to_ba
import LeanQbe.T.Logic.C0StepRules
import LeanQbe.T.Logic.Rules

/-!
# Segment Certificate Hub for `Ffi` (`Runtime.Proofs.Ffi`)

Upward-only hub assembling `specs_sigs`, `SegCert Spec.Ffi.externSpecs ffiMod.fns Spec.Ffi.specs`,
`ffiMod_moduleOk`, unified `rtC0WithFfiMod_moduleOk` (`95` functions, `0` externs), `<fn>_sound`,
and concrete `Mem 64` FFI non-vacuity theorems from the `15` per-function leaf WP proofs (`0`
`public section`, `0` legacy imports).
-/

set_option autoImplicit false

namespace LeanQbe.T.LeanLCNF.Runtime.Proofs.Ffi

open LeanQbe.T
open LeanQbe.T.LeanLCNF
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi
open LeanQbe.T.LeanLCNF.Runtime.Spec.Containers
open LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Full

/-- Signature list of `Spec.Ffi.specs` matches `ffiMod.fns` 1-to-1. -/
public theorem specs_sigs :
    Spec.Ffi.specs.map SpecEntry.sig = ffiMod.fns.map Fn.sig := rfl

/-- Canonical segment certificate for `ffiMod` (`15` functions, `deps = Spec.Ffi.externSpecs`). -/
public theorem cert :
    SegCert Spec.Ffi.externSpecs ffiMod.fns Spec.Ffi.specs := by
  intro Γ hExt hOwn
  have hAlloc := Spec.Ffi.has_lcnf_alloc hExt
  have hCopy := Spec.Ffi.has_r2_mem_copy_bytes hExt
  have hBaLen := Spec.Ffi.has_lcnf_ffi_ba_len hOwn
  have hMkOk := Spec.Ffi.has_lcnf_ffi_mk_ok hOwn
  have hBaOfBytes := Spec.Ffi.has_lcnf_ffi_ba_of_bytes hOwn
  have hBaWrapOk := Spec.Ffi.has_lcnf_ffi_ba_wrap_ok hOwn
  have hSent := Spec.Ffi.has_lcnf_ffi_sentinel_byte_idx hOwn
  have hNatBytesLen := Spec.Ffi.has_lcnf_ffi_nat_bytes_len hOwn
  have hNatBytesPtr := Spec.Ffi.has_lcnf_ffi_nat_bytes_ptr hOwn
  have hNatOfBytes := Spec.Ffi.has_lcnf_ffi_nat_of_bytes hOwn
  have hNatWrapOk := Spec.Ffi.has_lcnf_ffi_nat_wrap_ok hOwn
  simp only [TableImpl, ffiMod, lcnfFfi_fns, Spec.Ffi.specs]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, lcnf_ffi_get_end_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, lcnf_ffi_carve_scratch_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, lcnf_ffi_restore_scratch_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, lcnf_ffi_ba_ptr_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, lcnf_ffi_ba_len_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, lcnf_ffi_mk_ok_wp Γ hAlloc⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, lcnf_ffi_ba_of_bytes_wp Γ hAlloc hCopy⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, lcnf_ffi_ba_wrap_ok_wp Γ hBaOfBytes hMkOk⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, lcnf_ffi_sentinel_byte_idx_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, lcnf_ffi_nat_bytes_len_wp Γ hSent⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, lcnf_ffi_nat_bytes_ptr_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, lcnf_ffi_nat_of_bytes_wp Γ hAlloc hCopy⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, lcnf_ffi_nat_wrap_ok_wp Γ hNatOfBytes hMkOk⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, lcnf_ffi_ba_to_nat_s_wp Γ hBaLen hNatWrapOk⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, lcnf_ffi_nat_s_to_ba_wp Γ hNatBytesLen hNatBytesPtr hBaWrapOk⟩

private theorem allFns_of_forall {P : Fn → Prop} :
    ∀ {fs : List Fn}, (∀ f ∈ fs, P f) → AllFns P fs
  | [], _ => trivial
  | f :: _, h => ⟨h f List.mem_cons_self, allFns_of_forall fun g hg => h g (.tail _ hg)⟩

private theorem mem_split {α : Type 1} :
    ∀ (x : α) (xs : List α), x ∈ xs → ∃ pre post, xs = pre ++ x :: post
  | _, _ :: ys, .head _ => ⟨[], ys, rfl⟩
  | x, y :: ys, .tail _ hmem =>
    let ⟨pre, post, h⟩ := mem_split x ys hmem
    ⟨y :: pre, post, h ▸ rfl⟩

/-- Canonical `17`-row environment for `ffiMod` (`specs ++ externSpecs`). -/
public abbrev ffiEnv : Env := Env.ofTable Runtime.Spec.Ffi.allSpecs

/-- `ffiEnv` satisfies all `17` rows of `Runtime.Spec.Ffi.allSpecs`. -/
public theorem ffiEnv_sat_all : ffiEnv.Sat Runtime.Spec.Ffi.allSpecs :=
  Env.Sat.ofTable_self Runtime.Spec.Ffi.allSpecs_nodup

/-- `ffiEnv` satisfies all `15` own FFI specification rows. -/
public theorem ffiEnv_sat : ffiEnv.Sat Runtime.Spec.Ffi.specs :=
  ffiEnv_sat_all.left

/-- `ffiEnv` satisfies the `2` R0/R2 extern rows required by `ffiMod`. -/
public theorem ffiEnv_sat_extern : ffiEnv.Sat Runtime.Spec.Ffi.externSpecs :=
  ffiEnv_sat_all.right

/-- Every function in `ffiMod` is well-formed (`AllFns Fn.Wf`). -/
public theorem ffiMod_allFns_wf : AllFns Fn.Wf ffiMod.fns :=
  allFns_of_forall ffiMod_fns_wf

/-- Row-by-row `TableImpl` for `ffiMod` under canonical `ffiEnv`. -/
public theorem ffiMod_tableImpl :
    TableImpl ffiEnv ffiMod.fns Runtime.Spec.Ffi.allSpecs := by
  have hseg := cert ffiEnv ffiEnv_sat_extern ffiEnv_sat
  simpa [TableImpl, ffiMod, lcnfFfi_fns, Runtime.Spec.Ffi.allSpecs,
    Runtime.Spec.Ffi.specs] using hseg

/-- Whole-module soundness proof for `ffiMod` under canonical `ffiEnv`. -/
public theorem ffiMod_moduleOk : ModuleOk ffiEnv ffiMod :=
  Env.ofTable_moduleOk ffiMod_checkAcyclic ffiMod_allFns_wf ffiMod_tableImpl

/-- Per-function soundness extractor for `ffiMod` under `ffiEnv`. -/
public theorem ffiMod_fn_sound {fn : Fn} (hfn : fn ∈ ffiMod.fns)
    {xs : Tup Val fn.as} {m : Mem 64} {Q : Post fn.rs} {X : XPost}
    (hspec : ffiEnv fn.name fn.as fn.rs xs m Q X) :
    Func.wp ffiEnv fn.body xs m Q X :=
  Env.ofTable_sound (Module.fns_namesNodup_of_checkAcyclic ffiMod_checkAcyclic)
    ffiMod_tableImpl fn hfn xs m Q X hspec

private theorem ofTable_noExit_of_mem :
    ∀ {tbl : List SpecEntry} {fnName : Sym} {as bs : List Ty} {xs : Tup Val as} {m : Mem 64}
      {Q : Post bs} {X1 X2 : XPost},
    (∀ e ∈ tbl, e.name = fnName → e.noExit = true) →
    Env.ofTable tbl fnName as bs xs m Q X1 →
    Env.ofTable tbl fnName as bs xs m Q X2
  | [], _, _, _, _, _, _, _, _, _, h => False.elim h
  | e :: es, fnName, as, bs, xs, m, Q, X1, X2, hno, h => by
    rcases h with ⟨⟨rfl, rfl, rfl⟩, hc⟩ | ⟨hne, hrest⟩
    · refine Or.inl ⟨⟨rfl, rfl, rfl⟩, ?_⟩
      have he : e.noExit = true := hno e List.mem_cons_self rfl
      simpa only [SpecEntry.cast, SpecEntry.eff, he, ↓reduceIte] using hc
    · exact Or.inr ⟨hne, ofTable_noExit_of_mem (fun e' he' => hno e' (.tail _ he')) hrest⟩

/-- Every own FFI function in `ffiMod` has an `X`-independent `ffiEnv` contract. -/
public theorem ffiEnv_noExit_fns {fn : Fn} (hfn : fn ∈ ffiMod.fns)
    {xs : Tup Val fn.as} {m : Mem 64} {Q : Post fn.rs} {X1 X2 : XPost}
    (hpre : ffiEnv fn.name fn.as fn.rs xs m Q X1) :
    ffiEnv fn.name fn.as fn.rs xs m Q X2 := by
  refine ofTable_noExit_of_mem (fun e he hnm => ?_) hpre
  simp only [Runtime.Spec.Ffi.allSpecs, Runtime.Spec.Ffi.specs,
    Runtime.Spec.Ffi.externSpecs, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false] at he
  rcases he with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl) | (rfl | rfl)
  all_goals first | rfl | (
    have hmem : fn.name ∈ ffiMod.fns.map Fn.name := List.mem_map_of_mem hfn
    rw [← hnm] at hmem
    dsimp only at hmem
    have hnot : "lcnf_alloc" ∉ ffiMod.fns.map Fn.name ∧
        "r2_mem_copy_bytes" ∉ ffiMod.fns.map Fn.name := by decide
    exact absurd hmem (by first | exact hnot.1 | exact hnot.2))

/-- Unified function list combining the `80` core runtime fns + `15` FFI fns (`95` total). -/
@[expose] public def rtC0WithFfiFns : List Fn := rtC0CoreMod.fns ++ ffiMod.fns

/-- Closed verified C0 runtime + BigNum + Containers + Strings + FFI module (`0` externs). -/
@[expose] public def rtC0WithFfiMod : Module :=
  { fns := rtC0WithFfiFns, externs := [], exits := rtC0CoreMod.exits }

public theorem rtC0WithFfiMod_checkAcyclic : rtC0WithFfiMod.checkAcyclic = true := by
  t_kernel_rfl

public theorem rtC0WithFfiMod_allFns_wf : AllFns Fn.Wf rtC0WithFfiMod.fns :=
  AllFns.append rtC0CoreMod_allFns_wf ffiMod_allFns_wf

@[expose] public def ffiPureMod : Module := { ffiMod with externs := [] }

/-- Unified specification environment for `rtC0WithFfiMod` combining `rtC0CoreMod` and `ffiMod`. -/
@[expose] public def rtC0WithFfiEnv : Env := fun f as bs xs m Q X =>
  Env.ofModule rtC0CoreMod rtC0CoreEnv f as bs xs m Q X ∨
    Env.ofModule ffiPureMod ffiEnv f as bs xs m Q X

private theorem rtC0WithFfi_names_disjoint {f : Sym}
    (hc : f ∈ rtC0CoreMod.fns.map Fn.name) (hf : f ∈ ffiMod.fns.map Fn.name) : False := by
  have hnd : (rtC0WithFfiMod.fns.map Fn.name).Nodup :=
    Module.fns_namesNodup_of_checkAcyclic rtC0WithFfiMod_checkAcyclic
  have hnd2 := (List.nodup_append.mp (by
    simpa [rtC0WithFfiMod, rtC0WithFfiFns, List.map_append] using hnd)).2.2
  exact hnd2 f hc f hf rfl

private theorem mem_sigs_of_names {f : Sym} {as bs : List Ty} {fns : List Fn}
    (h : (f, as, bs) ∈ fns.map Fn.sig) : f ∈ fns.map Fn.name := by
  rw [List.mem_map] at h ⊢
  rcases h with ⟨fn, hfn, hsig⟩
  exact ⟨fn, hfn, (congrArg Prod.fst hsig)⟩

public theorem rtC0CoreMod_env_le_rtC0WithFfiEnv :
    ∀ f as bs xs m Q X,
      Env.restrict (Env.ofModule rtC0CoreMod rtC0CoreEnv) rtC0CoreMod.sigs f as bs xs m Q X →
      rtC0WithFfiEnv f as bs xs m Q X :=
  fun _ _ _ _ _ _ _ h => Or.inl h.2

private theorem ofTable_mem_spec_of_nodup :
    ∀ {tbl : List SpecEntry} {e : SpecEntry}, (tbl.map SpecEntry.name).Nodup → e ∈ tbl →
      ∀ {xs : Tup Val e.as} {m : Mem 64} {Q : Post e.rs} {X : XPost},
        Env.ofTable tbl e.name e.as e.rs xs m Q X → e.eff xs m Q X
  | [], _, _, h, _, _, _, _, _ => nomatch h
  | e' :: es, e, hnd, he, xs, m, Q, X, h => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp he with rfl | hmem
    · exact (Env.ofTable_cons_self _ _ _ _ _ _).mp h
    · have hne : e'.name ≠ e.name := fun h' => hnd.1 (h' ▸ List.mem_map_of_mem hmem)
      exact ofTable_mem_spec_of_nodup hnd.2 hmem ((Env.ofTable_cons_ne hne _ _ _ _).mp h)

public theorem ffiEnv_le_rtC0WithFfiEnv :
    ∀ f as bs xs m Q X,
      Env.restrict ffiEnv ffiMod.sigs f as bs xs m Q X →
      rtC0WithFfiEnv f as bs xs m Q X := by
  intro f as bs xs m Q X ⟨hmem, hffi⟩
  change (f, as, bs) ∈ ffiMod.fns.map Fn.sig ++ ffiMod.externs.map Extern.sig at hmem
  rw [List.mem_append] at hmem
  rcases hmem with hs | he
  · exact Or.inr ⟨List.mem_append_left _ hs, hffi⟩
  · apply Or.inl
    simp only [ffiMod, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false] at he
    rcases he with h | h <;> cases h
    · have hspec : Runtime.Spec.Rt.lcnfAllocRemSpec xs m Q X :=
        ofTable_mem_spec_of_nodup Runtime.Spec.Ffi.allSpecs_nodup
          (List.mem_append_right _ Runtime.Spec.Ffi.mem_lcnf_alloc) hffi
      exact ⟨by decide, rtC0CoreEnv_lcnf_alloc_rem hspec⟩
    · have hspec : r2MemCopyBytesSpec xs m Q X :=
        ofTable_mem_spec_of_nodup Runtime.Spec.Ffi.allSpecs_nodup
          (List.mem_append_right _ Runtime.Spec.Ffi.mem_r2_mem_copy_bytes) hffi
      refine ⟨by decide, ?_⟩
      exact Runtime.Spec.Containers.has_r2_mem_copy_bytes
        rtC0CoreEnv_sat_containers _ _ _ _ hspec

/-- Closed whole-module soundness certificate for all `95` functions of `rtC0WithFfiMod`. -/
public theorem rtC0WithFfiMod_moduleOk : ModuleOk rtC0WithFfiEnv rtC0WithFfiMod := by
  refine Module.moduleOk_of_checkAcyclic rtC0WithFfiMod_checkAcyclic
    rtC0WithFfiMod_allFns_wf.mem ?_
  intro fn hfn xs m Q X hpre
  simp only [rtC0WithFfiMod, rtC0WithFfiFns, List.mem_append] at hfn
  rcases hfn with hcore | hffi
  · rcases hpre with hc | hf
    · obtain ⟨pre, post, hsplit⟩ := mem_split fn rtC0CoreMod.fns hcore
      have hwp := rtC0CoreMod_moduleOk.wp_restrict hsplit hc.2
      exact wp_env_mono (fun _ _ _ _ _ _ _ hr =>
        Or.inl ⟨by
          rcases List.mem_append.mp hr.1 with hp | he
          · exact List.mem_append_left _
              (by rw [hsplit, List.map_append]; exact List.mem_append_left _ hp)
          · exact List.mem_append_right _ he, hr.2⟩) _ _ hwp
    · exact False.elim (rtC0WithFfi_names_disjoint (List.mem_map_of_mem hcore)
        (mem_sigs_of_names hf.1))
  · rcases hpre with hc | hf
    · exact False.elim (rtC0WithFfi_names_disjoint (mem_sigs_of_names hc.1)
        (List.mem_map_of_mem hffi))
    · obtain ⟨pre, post, hsplit⟩ := mem_split fn ffiMod.fns hffi
      have hwp := ffiMod_moduleOk.wp_restrict hsplit hf.2
      exact wp_env_mono (fun f as bs xs' m' Q' X' hr =>
        ffiEnv_le_rtC0WithFfiEnv f as bs xs' m' Q' X'
          ⟨by
            rcases List.mem_append.mp hr.1 with h1 | h2
            · exact List.mem_append_left _
                (by rw [hsplit, List.map_append]; exact List.mem_append_left _ h1)
            · exact List.mem_append_right _ h2, hr.2⟩) _ _ hwp

/-- Per-function soundness extractor for `rtC0WithFfiMod` under `rtC0WithFfiEnv`. -/
public theorem rtC0WithFfiMod_fn_sound {fn : Fn} (hfn : fn ∈ rtC0WithFfiMod.fns)
    {xs : Tup Val fn.as} {m : Mem 64} {Q : Post fn.rs} {X : XPost}
    (hpre : rtC0WithFfiEnv fn.name fn.as fn.rs xs m Q X) :
    Func.wp rtC0WithFfiEnv fn.body xs m Q X := by
  obtain ⟨pre, post, hsplit⟩ := mem_split fn rtC0WithFfiMod.fns hfn
  exact (rtC0WithFfiMod_moduleOk.fnsOk pre fn post hsplit).2.2 xs m Q X hpre

/-- Every FFI adapter function in `ffiMod` is `X`-independent under `rtC0WithFfiEnv`. -/
public theorem rtC0WithFfiEnv_noExit_ffi {fn : Fn} (hfn : fn ∈ ffiMod.fns)
    {xs : Tup Val fn.as} {m : Mem 64} {Q : Post fn.rs} {X1 X2 : XPost}
    (hpre : rtC0WithFfiEnv fn.name fn.as fn.rs xs m Q X1) :
    rtC0WithFfiEnv fn.name fn.as fn.rs xs m Q X2 := by
  rcases hpre with hc | hf
  · exact False.elim (rtC0WithFfi_names_disjoint
      (mem_sigs_of_names hc.1) (List.mem_map_of_mem hfn))
  · exact Or.inr ⟨hf.1, ffiEnv_noExit_fns hfn hf.2⟩

private theorem ffi_sound_in_withFfi {fn : Fn} (hfn : fn ∈ ffiMod.fns)
    {S : Spec fn.as fn.rs} (hget : ∀ xs m Q X, S xs m Q X → ffiEnv fn.name fn.as fn.rs xs m Q X) :
    ∀ xs m Q X, S xs m Q X → Func.wp rtC0WithFfiEnv fn.body xs m Q X := by
  intro xs m Q X hs
  refine rtC0WithFfiMod_fn_sound (by
      simp only [rtC0WithFfiMod, rtC0WithFfiFns, List.mem_append]; exact Or.inr hfn)
    (Or.inr ⟨List.mem_append_left _ (List.mem_map_of_mem hfn), hget xs m Q X hs⟩)

public theorem lcnf_ffi_get_end_sound :
    ∀ xs m Q X, ffiGetEndSpec xs m Q X → Func.wp rtC0WithFfiEnv lcnf_ffi_get_end.body xs m Q X :=
  @ffi_sound_in_withFfi lcnf_ffi_get_end (by simp [ffiMod, lcnfFfi_fns]) _
    (has_lcnf_ffi_get_end ffiEnv_sat)

public theorem lcnf_ffi_carve_scratch_sound :
    ∀ xs m Q X, ffiCarveScratchSpec xs m Q X →
      Func.wp rtC0WithFfiEnv lcnf_ffi_carve_scratch.body xs m Q X :=
  @ffi_sound_in_withFfi lcnf_ffi_carve_scratch (by simp [ffiMod, lcnfFfi_fns]) _
    (has_lcnf_ffi_carve_scratch ffiEnv_sat)

public theorem lcnf_ffi_restore_scratch_sound :
    ∀ xs m Q X, ffiRestoreScratchSpec xs m Q X →
      Func.wp rtC0WithFfiEnv lcnf_ffi_restore_scratch.body xs m Q X :=
  @ffi_sound_in_withFfi lcnf_ffi_restore_scratch (by simp [ffiMod, lcnfFfi_fns]) _
    (has_lcnf_ffi_restore_scratch ffiEnv_sat)

public theorem lcnf_ffi_ba_ptr_sound :
    ∀ xs m Q X, ffiBaPtrSpec xs m Q X → Func.wp rtC0WithFfiEnv lcnf_ffi_ba_ptr.body xs m Q X :=
  @ffi_sound_in_withFfi lcnf_ffi_ba_ptr (by simp [ffiMod, lcnfFfi_fns]) _
    (has_lcnf_ffi_ba_ptr ffiEnv_sat)

public theorem lcnf_ffi_ba_len_sound :
    ∀ xs m Q X, ffiBaLenSpec xs m Q X → Func.wp rtC0WithFfiEnv lcnf_ffi_ba_len.body xs m Q X :=
  @ffi_sound_in_withFfi lcnf_ffi_ba_len (by simp [ffiMod, lcnfFfi_fns]) _
    (has_lcnf_ffi_ba_len ffiEnv_sat)

public theorem lcnf_ffi_mk_ok_sound :
    ∀ xs m Q X, ffiMkOkSpec xs m Q X → Func.wp rtC0WithFfiEnv lcnf_ffi_mk_ok.body xs m Q X :=
  @ffi_sound_in_withFfi lcnf_ffi_mk_ok (by simp [ffiMod, lcnfFfi_fns]) _
    (has_lcnf_ffi_mk_ok ffiEnv_sat)

public theorem lcnf_ffi_ba_of_bytes_sound :
    ∀ xs m Q X, ffiBaOfBytesSpec xs m Q X →
      Func.wp rtC0WithFfiEnv lcnf_ffi_ba_of_bytes.body xs m Q X :=
  @ffi_sound_in_withFfi lcnf_ffi_ba_of_bytes (by simp [ffiMod, lcnfFfi_fns]) _
    (has_lcnf_ffi_ba_of_bytes ffiEnv_sat)

public theorem lcnf_ffi_ba_wrap_ok_sound :
    ∀ xs m Q X, ffiBaWrapOkSpec xs m Q X →
      Func.wp rtC0WithFfiEnv lcnf_ffi_ba_wrap_ok.body xs m Q X :=
  @ffi_sound_in_withFfi lcnf_ffi_ba_wrap_ok (by simp [ffiMod, lcnfFfi_fns]) _
    (has_lcnf_ffi_ba_wrap_ok ffiEnv_sat)

public theorem lcnf_ffi_sentinel_byte_idx_sound :
    ∀ xs m Q X, ffiSentinelByteIdxSpec xs m Q X →
      Func.wp rtC0WithFfiEnv lcnf_ffi_sentinel_byte_idx.body xs m Q X :=
  @ffi_sound_in_withFfi lcnf_ffi_sentinel_byte_idx (by simp [ffiMod, lcnfFfi_fns]) _
    (has_lcnf_ffi_sentinel_byte_idx ffiEnv_sat)

public theorem lcnf_ffi_nat_bytes_len_sound :
    ∀ xs m Q X, ffiNatBytesLenSpec xs m Q X →
      Func.wp rtC0WithFfiEnv lcnf_ffi_nat_bytes_len.body xs m Q X :=
  @ffi_sound_in_withFfi lcnf_ffi_nat_bytes_len (by simp [ffiMod, lcnfFfi_fns]) _
    (has_lcnf_ffi_nat_bytes_len ffiEnv_sat)

public theorem lcnf_ffi_nat_bytes_ptr_sound :
    ∀ xs m Q X, ffiNatBytesPtrSpec xs m Q X →
      Func.wp rtC0WithFfiEnv lcnf_ffi_nat_bytes_ptr.body xs m Q X :=
  @ffi_sound_in_withFfi lcnf_ffi_nat_bytes_ptr (by simp [ffiMod, lcnfFfi_fns]) _
    (has_lcnf_ffi_nat_bytes_ptr ffiEnv_sat)

public theorem lcnf_ffi_nat_of_bytes_sound :
    ∀ xs m Q X, ffiNatOfBytesSpec xs m Q X →
      Func.wp rtC0WithFfiEnv lcnf_ffi_nat_of_bytes.body xs m Q X :=
  @ffi_sound_in_withFfi lcnf_ffi_nat_of_bytes (by simp [ffiMod, lcnfFfi_fns]) _
    (has_lcnf_ffi_nat_of_bytes ffiEnv_sat)

public theorem lcnf_ffi_nat_wrap_ok_sound :
    ∀ xs m Q X, ffiNatWrapOkSpec xs m Q X →
      Func.wp rtC0WithFfiEnv lcnf_ffi_nat_wrap_ok.body xs m Q X :=
  @ffi_sound_in_withFfi lcnf_ffi_nat_wrap_ok (by simp [ffiMod, lcnfFfi_fns]) _
    (has_lcnf_ffi_nat_wrap_ok ffiEnv_sat)

public theorem lcnf_ffi_ba_to_nat_s_sound :
    ∀ xs m Q X, ffiBaToNatSSpec xs m Q X →
      Func.wp rtC0WithFfiEnv lcnf_ffi_ba_to_nat_s.body xs m Q X :=
  @ffi_sound_in_withFfi lcnf_ffi_ba_to_nat_s (by simp [ffiMod, lcnfFfi_fns]) _
    (has_lcnf_ffi_ba_to_nat_s ffiEnv_sat)

public theorem lcnf_ffi_nat_s_to_ba_sound :
    ∀ xs m Q X, ffiNatSToBaSpec xs m Q X →
      Func.wp rtC0WithFfiEnv lcnf_ffi_nat_s_to_ba.body xs m Q X :=
  @ffi_sound_in_withFfi lcnf_ffi_nat_s_to_ba (by simp [ffiMod, lcnfFfi_fns]) _
    (has_lcnf_ffi_nat_s_to_ba ffiEnv_sat)

/-- Concrete `Mem 64` NV 1 (`XPost := False`): scratch carve, BA wrap, and reclaim. -/
public theorem nv_ffi_carve_ba_reclaim :
    Func.wp rtC0WithFfiEnv lcnf_ffi_carve_scratch.body (nvFfiBase, 64#64, ()) nvFfiMem
      (fun (wptr, _) m1 =>
        wptr ≠ 0#64 ∧ wptr.toNat % 8 = 0 ∧
        ∃ bs : List UInt8, bs.length = 3 ∧
        Func.wp rtC0WithFfiEnv lcnf_ffi_ba_wrap_ok.body (nvFfiBase, wptr, 3#64, ()) m1
          (fun (okP, _) m2 =>
            okP ≠ 0#64 ∧ okP.toNat % 8 = 0 ∧
            Func.wp rtC0WithFfiEnv lcnf_ffi_restore_scratch.body
              (nvFfiBase, nvFfiRtSt.hdr.s_end, ()) m2
              (fun () m3 =>
                ∃ st3 ba, st3.PreservesMeta nvFfiRtSt ∧
                  st3.hdr.s_end = nvFfiRtSt.hdr.s_end ∧
                  256 - baAllocBytes 3 - 16 ≤ st3.rem ∧ st3.rem ≤ 256 ∧
                  BaCanon ba ∧ ba.scalarData = bs ∧
                  (rtC0Inv nvFfiBase st3 ⋆ lcnfObjMem (mkFfiResOkObj okP ba.addr) ⋆
                    lcnfObjMem ba ⋆ bytes nvFfiScr (List.replicate 256 0) ⋆
                    cell64 (nvFfiBase + 33672#64) nvFfiScr ⋆
                    cell64 (nvFfiBase + 33680#64) (BitVec.ofNat 64 nvFfiScrLimbs.length)) m3)
              (fun _ _ _ _ => False))
          (fun _ _ _ _ => False))
      (fun _ _ _ _ => False) :=
  nv_ffi_carve_ba_reclaim_of lcnf_ffi_carve_scratch_sound lcnf_ffi_ba_wrap_ok_sound
    lcnf_ffi_restore_scratch_sound

/-- Concrete `Mem 64` NV 2 (`XPost := False`): non-aborting OOM on FFI scratch & BA wrap. -/
public theorem nv_ffi_oom_no_abort :
    Func.wp rtC0WithFfiEnv lcnf_ffi_carve_scratch.body (nvFfiBase, 512#64, ()) nvFfiMem
      (fun (w, _) m' => w = 0#64 ∧ m' = nvFfiMem) (fun _ _ _ _ => False) ∧
    Func.wp rtC0WithFfiEnv lcnf_ffi_ba_wrap_ok.body (nvFfiBase, nvFfiScr, 248#64, ()) nvFfiMem
      (fun (w, _) m' => w = ffiResOomWord ∧ m' = nvFfiMem) (fun _ _ _ _ => False) :=
  nv_ffi_oom_no_abort_of lcnf_ffi_carve_scratch_sound lcnf_ffi_ba_wrap_ok_sound

/-- Concrete `Mem 64` NV 3 (`XPost := False`): tagged (`L=7`) and boxed MPZ (`L=8`) Nat. -/
public theorem nv_ffi_nat_tagged_and_boxed :
    Func.wp rtC0WithFfiEnv lcnf_ffi_nat_of_bytes.body (nvFfiBase, nvFfiScr, 7#64, ()) nvFfiMem
      (fun (w, _) m' =>
        w = BitVec.ofNat 64 (2 * (2 ^ 56) + 1) ∧ m' = nvFfiMem)
      (fun _ _ _ _ => False) ∧
    Func.wp rtC0WithFfiEnv lcnf_ffi_nat_of_bytes.body (nvFfiBase, nvFfiScr, 8#64, ()) nvFfiMem
      (fun (p, _) m1 =>
        ∃ (_st1 : RtC0State) (obj : LcnfObj),
          p ≠ 0#64 ∧ p.toNat % 8 = 0 ∧ (p &&& 1#64) = 0#64 ∧
          obj.addr = p ∧ RtMpzNatCanon obj (2 ^ 64) ∧
          mpzNatCanon obj (2 ^ 64) ∧
          Func.wp rtC0WithFfiEnv lcnf_ffi_nat_bytes_len.body (p, ()) m1
            (fun (len, _) m2 => len = 8#64 ∧ m2 = m1) (fun _ _ _ _ => False))
      (fun _ _ _ _ => False) :=
  nv_ffi_nat_tagged_and_boxed_of lcnf_ffi_nat_of_bytes_sound lcnf_ffi_nat_bytes_len_sound

/-- Concrete `Mem 64` NV 4 (`XPost := False`): `ByteArray ↔ Sentineled Nat` round-trip. -/
public theorem nv_ffi_ba_to_nat_to_ba :
    Func.wp rtC0WithFfiEnv lcnf_ffi_ba_of_bytes.body (nvFfiBase, nvFfiScr, 8#64, ()) nvFfiMem
      (fun (ba1, _) m1 =>
        Func.wp rtC0WithFfiEnv lcnf_ffi_ba_to_nat_s.body (nvFfiBase, ba1, ()) m1
          (fun (ok1, _) m2 =>
            ∃ okObj1 natP natObj, okObj1 = mkFfiResOkObj ok1 natP ∧
              RtMpzNatCanon natObj (2 ^ 64) ∧
              Func.wp rtC0WithFfiEnv lcnf_ffi_nat_s_to_ba.body (nvFfiBase, natP, ()) m2
                (fun (ok2, _) _m3 =>
                  ∃ okObj2 ba2Obj, okObj2 = mkFfiResOkObj ok2 ba2Obj.addr ∧
                    BaCanon ba2Obj ∧ ba2Obj.scalarData = List.replicate 8 0)
                (fun _ _ _ _ => False))
          (fun _ _ _ _ => False))
      (fun _ _ _ _ => False) :=
  nv_ffi_ba_to_nat_to_ba_of lcnf_ffi_ba_of_bytes_sound lcnf_ffi_ba_to_nat_s_sound
    lcnf_ffi_nat_s_to_ba_sound

end LeanQbe.T.LeanLCNF.Runtime.Proofs.Ffi

namespace LeanQbe.T.LeanLCNF

export LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib (
  rtMpzNatCanon_iff_bnMpzNatCanon
  nvFfiBase nvFfiWorkCap nvFfiRem nvFfiScrCap nvFfiScr nvFfiScrLimbs nvFfiRtSt
  nvFfiHdrWords nvFfiRtBytes nvFfiMem nvFfiMem_ok)

export LeanQbe.T.LeanLCNF.Runtime.Proofs.Ffi (
  ffiMod_allFns_wf ffiMod_tableImpl ffiMod_moduleOk ffiMod_fn_sound ffiEnv_noExit_fns
  rtC0WithFfiFns rtC0WithFfiMod rtC0WithFfiMod_checkAcyclic rtC0WithFfiMod_allFns_wf
  rtC0WithFfiEnv rtC0CoreMod_env_le_rtC0WithFfiEnv ffiEnv_le_rtC0WithFfiEnv
  rtC0WithFfiMod_moduleOk rtC0WithFfiMod_fn_sound rtC0WithFfiEnv_noExit_ffi
  lcnf_ffi_get_end_sound lcnf_ffi_carve_scratch_sound lcnf_ffi_restore_scratch_sound
  lcnf_ffi_ba_ptr_sound lcnf_ffi_ba_len_sound lcnf_ffi_mk_ok_sound lcnf_ffi_ba_of_bytes_sound
  lcnf_ffi_ba_wrap_ok_sound lcnf_ffi_sentinel_byte_idx_sound lcnf_ffi_nat_bytes_len_sound
  lcnf_ffi_nat_bytes_ptr_sound lcnf_ffi_nat_of_bytes_sound lcnf_ffi_nat_wrap_ok_sound
  lcnf_ffi_ba_to_nat_s_sound lcnf_ffi_nat_s_to_ba_sound
  nv_ffi_carve_ba_reclaim nv_ffi_oom_no_abort nv_ffi_nat_tagged_and_boxed nv_ffi_ba_to_nat_to_ba)

end LeanQbe.T.LeanLCNF
