/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.MainLinkReuseCover
import LeanQbe.T.MainCertSegApi
import LeanQbe.T.MainCertSegElab
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Arm64.TargLemmas
import LeanQbe.T.Examples.Kissat.Src.Arena
import LeanQbe.T.Examples.Kissat.Src.Extend
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.MainLinkReuseElab
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Examples.Kissat.Src.Arena
meta import LeanQbe.T.Examples.Kissat.Src.Extend
meta import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Extend

/-!
# Kissat `Src` Arm64 Relinked Reuse Dry-Run (`MainLinkReuseM7Arm64Test`)

Dual-arch AAPCS64 Arm64 companion to `MainLinkReuseM7DryRunTest`: verifies `eval_raw_callees!`,
`eval_pruned_ext!`, `calleesCover_of_checkRaw`, `CalleesCoverBundle`, and `relinkLinkedCertCover`
on a multi-chunk `LinkedCert` over `Arena.fns ++ Extend.fns` (`[5, 7)`) under a shifted
`armExtPrefix5` using precomputed oracle hints.
-/

set_option autoImplicit false

section

namespace LeanQbeTest.T.MainLinkReuseM7Arm64Test

open LeanQbe.T LeanQbe.T.Arm64
open scoped LeanQbe.T
open LeanQbe.T.Examples.Kissat.Src

abbrev armM7Fns : List Fn := Arena.fns ++ Extend.fns

private theorem append_wf {xs ys : List Fn}
    (hx : ∀ f ∈ xs, f.Wf) (hy : ∀ f ∈ ys, f.Wf) :
    ∀ f ∈ xs ++ ys, f.Wf := fun f hf =>
  (List.mem_append.mp hf).elim (hx f) (hy f)

theorem armM7Fns_wf : ∀ f ∈ armM7Fns, f.Wf :=
  append_wf Arena.fns_wf Extend.fns_wf

def armExtPrefix5 : List (SigEntry × Nat) :=
  [ (("kissat_arena_next", [i64, i32], [i64]), 0)
  , (("kissat_allocate_clause", [i64, i32, i32, .bool], [i64]), 0)
  , (("kissat_weaken_binary", [i64, i32, i32], []), 0)
  , (("kissat_weaken_clause", [i64, i32, i32], []), 0)
  , (("kissat_extend_stack", [i64], []), 0) ]

abbrev armSlice2Mod : Module :=
  { fns := [Extend.kissat_unpermute_model, Extend.kissat_extend] }

linked_seg_cert! cert2 armTarget armLayout armLegalTarget armLabelClean
  armSlice2Mod
  (hints := [ LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Extend.hint_kissat_unpermute_model
            , LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Extend.hint_kissat_extend ])
  (ext := armExtPrefix5) (chunkSize := 1) (maxBound := 2048) (pruneExt := false)

eval_raw_callees! armS2Callees armLegalTarget ((armM7Fns.drop 5).take 2)
eval_pruned_ext! armS2PrunedExt armS2Callees armExtPrefix5

/-- Shifted Arm64 prefix (`+ 8` on every uncalled `[0, 5)` entry). -/
def shiftedArmExt5 : List (SigEntry × Nat) :=
  armExtPrefix5.map fun p =>
    if armS2Callees.any (SigEntry.beq p.1) then p else (p.1, p.2 + 8)

/-- Unpruned `checkLinkList` fails on the shifted Arm64 prefix. -/
theorem arm_unpruned_shifted_rejected :
    checkLinkList armLayout shiftedArmExt5 cert2.chunks = false := by
  t_kernel_rfl

private theorem arm_s2_raw_chk :
    checkRawCallsCover armLegalTarget ((armM7Fns.drop 5).take 2) armS2Callees = true := by
  t_kernel_rfl

noncomputable def armS2Bundle :
    CalleesCoverBundle armLegalTarget ((armM7Fns.drop 5).take 2) :=
  CalleesCoverBundle.ofCheckRaw armS2Callees
    (wf_of_take_drop 5 2 armM7Fns_wf) arm_s2_raw_chk

noncomputable def armS2TargetMod : Module := { fns := (armM7Fns.drop 5).take 2 }

private theorem arm_s2_eq : armS2TargetMod.fns = armSlice2Mod.fns :=
  rfl

private theorem arm_s2_cov :
    CalleesCover armLegalTarget (chunksFns cert2.chunks) armS2Callees := by
  rw [← cert2.fns_eq]
  exact arm_s2_eq ▸ armS2Bundle.cover

private theorem arm_s2_agree :
    checkChunksExtAgreeOn armS2Callees cert2.chunks armS2PrunedExt = true := by
  t_kernel_rfl

private theorem arm_s2_relink_chk :
    checkChunksExt shiftedArmExt5
      (relinkChunkListCover cert2.chunks armS2PrunedExt armS2Callees
        arm_s2_cov arm_s2_agree) = true := by
  t_kernel_rfl

/-- Relinked Arm64 `LinkedCert` under `shiftedArmExt5`, preserving code and stack bounds. -/
noncomputable def ax_arm_s2 :
    LinkedCert armTarget armLayout armLegalTarget armLabelClean
      armS2TargetMod shiftedArmExt5 [] 0 2048 :=
  relinkLinkedCertCover cert2 arm_s2_eq armS2PrunedExt armS2Callees
    arm_s2_cov arm_s2_agree arm_s2_relink_chk

theorem arm_s2_reuses_code_bounds :
    ax_arm_s2.code = cert2.code ∧ ax_arm_s2.bounds = cert2.bounds :=
  ⟨relinkLinkedCertCover_code _ _ _ _ _ _ _, relinkLinkedCertCover_bounds _ _ _ _ _ _ _⟩

#assert_std3 ax_arm_s2

end LeanQbeTest.T.MainLinkReuseM7Arm64Test
