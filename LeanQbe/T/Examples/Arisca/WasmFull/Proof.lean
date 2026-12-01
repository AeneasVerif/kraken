/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanQbe.T.Examples.Arisca.WasmFull.ProofAig
public import LeanQbe.T.Examples.Arisca.Proofs.Module.arisca_full_solve_and_check_bytes
public import LeanQbe.T.Examples.Arisca.Proofs.Module.Basic
public import LeanQbe.T.Examples.Arisca.Proofs.BitblastBridge
/-! # Legacy Compatibility Shell for `Arisca.WasmFull.Proof` (Retired in Wave 3) -/
set_option autoImplicit false
public section
namespace LeanQbe.T.Examples.Arisca.WasmFull
open LeanQbe.T LeanQbe.T.Examples.Arisca Src.Module List
open LeanQbe.T.Examples.Arisca.Spec Spec.Parse Proofs.Full Proofs.BitblastBridge
export LeanQbe.T.Examples.Arisca.Proofs.Module (ariscaCircuitProp_two_outs_unsat)
theorem arisca_full_solve_and_check_bytes_wp (Γ : T.Env)
    (hParse : Γ.Has "ar_parse_aig" arParseAigSpec)
    (hSolveAig : Γ.Has "arisca_full_solve_and_check_aig" ariscaFullSolveAndCheckAigSpec) :
    ∀ xs m Q X, ariscaFullSolveAndCheckBytesSpec xs m Q X →
      Func.wp Γ arisca_full_solve_and_check_bytes_body xs m Q X :=
  Proofs.Module.arisca_full_solve_and_check_bytes_wp Γ hParse hSolveAig
theorem hostAriscaFullMod_ok : ModuleOk fullEnv hostAriscaFullMod :=
  Proofs.Module.moduleOk_append2 hostAriscaFullMod_checkAcyclic hostAriscaFullMod_wf rfl
    ariscaModule_ok rfl rfl fullSpecTable_nodup
    (by rw [(rfl : ariscaSpecTable.map SpecEntry.name = ariscaModule.fns.map Fn.name)]; decide)
    (by rw [(rfl : ariscaSpecTable.map SpecEntry.name = ariscaModule.fns.map Fn.name)]; decide)
    (by decide)
    (arisca_full_solve_and_check_aig_wp fullEnv (fullEnv_row_at 0 _) (fullEnv_row_at 42 _)
      (fullEnv_row_at 47 _))
    (arisca_full_solve_and_check_bytes_wp fullEnv (fullEnv_row_at 13 _) (fullEnv_row_at 45 _))
theorem bitblast_to_arisca_full_solve_and_check_sound {g : Bitblast.Ref.Aig} (hwf : g.Wf)
    {w : Nat} (_hw1 : 1 ≤ w) (_hw128 : w ≤ 128) {lsA lsB : List UInt32}
    {specA specB : (Nat → Bool) → BitVec w}
    (hA : ∀ σ, Bitblast.Ref.SliceDenotes g σ lsA (specA σ))
    (hB : ∀ σ, Bitblast.Ref.SliceDenotes g σ lsB (specB σ))
    (hprop : ariscaCircuitProp 2#32 (ariscaAigOfBitblast g (lsA ++ lsB))) :
    ∀ σ, specA σ = specB σ := fun σ => Proofs.Module.ariscaCircuitProp_two_slices_eq _ _
    (by simp [ariscaAigOfBitblast, (hA σ).1, (hB σ).1]; omega) hprop
    (fun k hk => by
      have ho : (ariscaAigOfBitblast g (lsA ++ lsB)).outs.getD k 0 = (lsA.getD k 0).toNat := by
        simp [ariscaAigOfBitblast, getD_eq_getElem?_getD, getElem?_append_left, (hA σ).1, hk]
      rw [ho, bitblast_to_arisca_evalLit g (lsA ++ lsB) hwf σ (lsA.getD k 0), (hA σ).2 k hk])
    (fun k hk => by
      have ho : (ariscaAigOfBitblast g (lsA ++ lsB)).outs.getD (w + k) 0 =
          (lsB.getD k 0).toNat := by
        simp [ariscaAigOfBitblast, getD_eq_getElem?_getD, (hA σ).1, (hB σ).1, hk]
      rw [ho, bitblast_to_arisca_evalLit g (lsA ++ lsB) hwf σ (lsB.getD k 0), (hB σ).2 k hk])
end LeanQbe.T.Examples.Arisca.WasmFull
end
