/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.MainLinkReuseCover
import LeanQbe.T.MainCertSegApi
import LeanQbe.T.MainCertSegElab
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Amd64.TargLemmas
import LeanQbe.T.Examples.Kissat.Src.Arena
import LeanQbe.T.Examples.Kissat.Src.Extend
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.MainLinkReuseElab
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Examples.Kissat.Src.Arena
meta import LeanQbe.T.Examples.Kissat.Src.Extend
meta import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Extend

/-!
# Kissat `Src` x64 Relinked Reuse Dry-Run & Benchmark (`MainLinkReuseM7DryRunTest`)

End-to-end SysV x64 dry-run over multi-chunk `LinkedCert` slices of `Arena.fns ++ Extend.fns`
(`[2, 4)`, `2` fns, `2` chunks; and `[5, 7)`, `2` fns, `2` chunks) using precomputed oracle hints:

1. Uses `eval_raw_callees!` + `eval_pruned_ext!` and `calleesCover_of_checkRaw` (Option B) +
   `CalleesCoverBundle.of_eq` (Option A) to certify callee covers without running `Fn.mid`.
2. Relinks multi-chunk `LinkedCert`s both at nominal prefixes (`coreExtPrefix2`) and under a
   perturbed `shiftedCoreExt5` where verbatim `checkLinkList` fails (`false`) while
   `relinkLinkedCertCover` produces a verified `LinkedCert` preserving code and stack bounds.
-/

set_option autoImplicit false

section

namespace LeanQbeTest.T.MainLinkReuseM7DryRunTest

open LeanQbe.T LeanQbe.T.Amd64
open scoped LeanQbe.T
open LeanQbe.T.Examples.Kissat.Src

abbrev m7Fns : List Fn := Arena.fns ++ Extend.fns

private theorem append_wf {xs ys : List Fn}
    (hx : ∀ f ∈ xs, f.Wf) (hy : ∀ f ∈ ys, f.Wf) :
    ∀ f ∈ xs ++ ys, f.Wf := fun f hf =>
  (List.mem_append.mp hf).elim (hx f) (hy f)

theorem m7Fns_wf : ∀ f ∈ m7Fns, f.Wf :=
  append_wf Arena.fns_wf Extend.fns_wf

def coreExtPrefix5 : List (SigEntry × Nat) :=
  [ (("kissat_arena_next", [i64, i32], [i64]), 0)
  , (("kissat_allocate_clause", [i64, i32, i32, .bool], [i64]), 0)
  , (("kissat_weaken_binary", [i64, i32, i32], []), 0)
  , (("kissat_weaken_clause", [i64, i32, i32], []), 0)
  , (("kissat_extend_stack", [i64], []), 40) ]

def coreExtPrefix2 : List (SigEntry × Nat) :=
  coreExtPrefix5.take 2

/-! ## 1. Slice 1 (`[2, 4)`, `2` fns, `2` chunks) -/

abbrev slice1Mod : Module :=
  { fns := [Extend.kissat_weaken_binary, Extend.kissat_weaken_clause] }

linked_seg_cert! cert1 x64Target x64Layout x64LegalTarget x64LabelClean
  slice1Mod
  (hints := [ LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Extend.hint_kissat_weaken_binary
            , LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Extend.hint_kissat_weaken_clause ])
  (ext := coreExtPrefix2) (chunkSize := 1) (maxBound := 2048) (pruneExt := false)

eval_raw_callees! s1Callees x64LegalTarget ((m7Fns.drop 2).take 2)
eval_pruned_ext! s1PrunedExt s1Callees coreExtPrefix2

private theorem s1_raw_chk :
    checkRawCallsCover x64LegalTarget ((m7Fns.drop 2).take 2) s1Callees = true := by
  t_kernel_rfl

/-- Option A bundle built via Option B raw check (`0` `Fn.mid` kernel evaluation). -/
noncomputable def s1Bundle :
    CalleesCoverBundle x64LegalTarget ((m7Fns.drop 2).take 2) :=
  CalleesCoverBundle.ofCheckRaw s1Callees (wf_of_take_drop 2 2 m7Fns_wf) s1_raw_chk

/-- Target slice 1 module. -/
noncomputable def s1TargetMod : Module := { fns := (m7Fns.drop 2).take 2 }

private theorem s1_eq_chunks : s1TargetMod.fns = slice1Mod.fns :=
  rfl

private theorem s1_chunks_cov :
    CalleesCover x64LegalTarget (chunksFns cert1.chunks) s1Callees := by
  rw [← cert1.fns_eq]
  exact s1_eq_chunks ▸ s1Bundle.cover

private theorem s1_agree :
    checkChunksExtAgreeOn s1Callees cert1.chunks s1PrunedExt = true := by
  t_kernel_rfl

private theorem s1_relink_chk :
    checkChunksExt coreExtPrefix2
      (relinkChunkListCover cert1.chunks s1PrunedExt s1Callees
        s1_chunks_cov s1_agree) = true := by
  t_kernel_rfl

/-- Reused & pruned `LinkedCert` for `s1TargetMod` against `coreExtPrefix2`. -/
noncomputable def ax_s1_cert :
    LinkedCert x64Target x64Layout x64LegalTarget x64LabelClean
      s1TargetMod coreExtPrefix2 [] 0 2048 :=
  relinkLinkedCertCover cert1 s1_eq_chunks s1PrunedExt s1Callees
    s1_chunks_cov s1_agree s1_relink_chk

/-- Code and bounds are identical (`rfl`) to `cert1`. -/
theorem s1_reuses_code_bounds :
    ax_s1_cert.code = cert1.code ∧ ax_s1_cert.bounds = cert1.bounds :=
  ⟨relinkLinkedCertCover_code _ _ _ _ _ _ _, relinkLinkedCertCover_bounds _ _ _ _ _ _ _⟩

/-! ## 2. Slice 2 (`[5, 7)`, `2` fns, `2` chunks) + shifted prefix -/

abbrev slice2Mod : Module :=
  { fns := [Extend.kissat_unpermute_model, Extend.kissat_extend] }

linked_seg_cert! cert2 x64Target x64Layout x64LegalTarget x64LabelClean
  slice2Mod
  (hints := [ LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Extend.hint_kissat_unpermute_model
            , LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Extend.hint_kissat_extend ])
  (ext := coreExtPrefix5) (chunkSize := 1) (maxBound := 2048) (pruneExt := false)

eval_raw_callees! s2Callees x64LegalTarget ((m7Fns.drop 5).take 2)
eval_pruned_ext! s2PrunedExt s2Callees coreExtPrefix5

/-- Synthetic shifted prefix: bumps bounds (`+ 8`) on every uncalled prefix entry. -/
def shiftedCoreExt5 : List (SigEntry × Nat) :=
  coreExtPrefix5.map fun p =>
    if s2Callees.any (SigEntry.beq p.1) then p else (p.1, p.2 + 8)

/-- Without callee pruning, verbatim `checkLinkList` rejects `cert2.chunks`. -/
theorem unpruned_shifted_rejected :
    checkLinkList x64Layout shiftedCoreExt5 cert2.chunks = false := by
  t_kernel_rfl

private theorem s2_raw_chk :
    checkRawCallsCover x64LegalTarget ((m7Fns.drop 5).take 2) s2Callees = true := by
  t_kernel_rfl

/-- Option A bundle for slice 2 transported by `O(1)` `of_eq`. -/
noncomputable def s2Bundle :
    CalleesCoverBundle x64LegalTarget ((m7Fns.drop 5).take 2) :=
  (CalleesCoverBundle.ofCheckRaw s2Callees
    (wf_of_take_drop 5 2 m7Fns_wf) s2_raw_chk).of_eq rfl

/-- Option B direct `calleesCover_rawLegal` soundness theorem without reflection. -/
theorem ax_s2_raw :
    CalleesCover x64LegalTarget ((m7Fns.drop 5).take 2)
      (rawLegalCalleesOf x64LegalTarget ((m7Fns.drop 5).take 2)) :=
  calleesCover_rawLegal x64LegalTarget (wf_of_take_drop 5 2 m7Fns_wf)

/-- Target slice 2 module. -/
noncomputable def s2TargetMod : Module := { fns := (m7Fns.drop 5).take 2 }

private theorem s2_eq_chunks : s2TargetMod.fns = slice2Mod.fns :=
  rfl

private theorem s2_chunks_cov :
    CalleesCover x64LegalTarget (chunksFns cert2.chunks) s2Callees := by
  rw [← cert2.fns_eq]
  exact s2_eq_chunks ▸ s2Bundle.cover

private theorem s2_agree :
    checkChunksExtAgreeOn s2Callees cert2.chunks s2PrunedExt = true := by
  t_kernel_rfl

private theorem s2_relink_chk :
    checkChunksExt shiftedCoreExt5
      (relinkChunkListCover cert2.chunks s2PrunedExt s2Callees
        s2_chunks_cov s2_agree) = true := by
  t_kernel_rfl

/-- Pruned & relinked `LinkedCert` for `s2TargetMod` under `shiftedCoreExt5`. -/
noncomputable def ax_s2_cert :
    LinkedCert x64Target x64Layout x64LegalTarget x64LabelClean
      s2TargetMod shiftedCoreExt5 [] 0 2048 :=
  relinkLinkedCertCover cert2 s2_eq_chunks s2PrunedExt s2Callees
    s2_chunks_cov s2_agree s2_relink_chk

/-- Relinking preserves `cert2`'s exact emitted code and stack bounds. -/
theorem s2_reuses_code_bounds :
    ax_s2_cert.code = cert2.code ∧ ax_s2_cert.bounds = cert2.bounds :=
  ⟨relinkLinkedCertCover_code _ _ _ _ _ _ _, relinkLinkedCertCover_bounds _ _ _ _ _ _ _⟩

/-! ## 3. Axiom audit (`std3` only) -/

#assert_std3 LeanQbe.T.calleesCover_of_checkRaw
#assert_std3 LeanQbe.T.calleesCover_rawLegal
#assert_std3 LeanQbe.T.relinkLinkedCertCover
#assert_std3 ax_s1_cert
#assert_std3 ax_s2_raw
#assert_std3 ax_s2_cert

end LeanQbeTest.T.MainLinkReuseM7DryRunTest
