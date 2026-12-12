/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Det.RelocLockstep
public import LeanQbe.T.Examples.Bitblast.Src.Split
public import LeanQbe.T.Examples.Bitblast.DetReloc.Cfg
import LeanQbe.T.FlatLemmas

/-!
# Bitblast Phase Relocation Certificates (`Bitblast.DetReloc.Check`)

Certifies `61/62` relocatable phase functions of `bbCoreModule` via sharded `t_kernel_rfl`
(`0` extra proofs per C0 function):
- Shard 1 (`bvPreMarkCfg`, `54` fns): `Validate` (`4`), `Aig` (`11`), `OpsCore` (`13`),
  `OpsShiftMul` (`12`), `OpsDivCpop` (`9`), and `Driver` evaluators (`5`).
- Shard 2 (`bvPostMarkCfg`, `7` `Tseitin` helpers): `bv_coi_mark`, `bv_dec_len`, `bv_lit_bytes`,
  `bv_write_dec`, `bv_write_lit`, `bv_write_dimacs_hdr`, `bv_write_clause_end`.

(`bv_dimacs_write` stores `start = h->work_end - total_bytes` into nullable `h->dimacs_start`,
and `bv_init_workspace` carves `R_DATA`; both are handled directly in
`Bitblast.DetReloc.PreOverlay`.)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.DetReloc

open LeanQbe.T
open LeanQbe.T.Examples.Bitblast.Src
open LeanQbe.T.Examples.Bitblast.Src.Full
open LeanQbe.T.Examples.Bitblast.Src.Split

@[expose] public section

def bbDriverEvalFns : List Fn := Driver.fns.take 5
def bbPreMarkFns : List Fn :=
  Validate.fns ++ Aig.fns ++ OpsCore.fns ++ OpsShiftMul.fns ++ OpsDivCpop.fns ++ bbDriverEvalFns
def bbPostMarkHelpers : List Fn := Tseitin.fns.take 7

def bbEmptyHints (_ : Sym) : BlockHints := .empty

def bbPostMarkHints : Sym → BlockHints
  | "bv_write_dec" => Trie.empty.insert 0 [bvScal, bvDataPtr]
  | "bv_write_lit" => Trie.empty.insert 0 [bvDataPtr]
  | _ => .empty

/-- Restricted `bvPostMarkTbl` covering the `7` `t_kernel_rfl`-checked `Tseitin` helpers. -/
def bbPostMarkHelperTbl : SigTable :=
  bvPostMarkTbl.filter fun (nm, _) => nm != "bv_dimacs_write"

end

private theorem bvPreMarkCfg_fieldRangesScalar : bvPreMarkCfg.fieldRangesScalar = true := rfl
private theorem bvPostMarkCfg_fieldRangesScalar : bvPostMarkCfg.fieldRangesScalar = true := rfl

private theorem pre_validate_aig :
    fnsRelocChecked bvPreMarkCfg bvPreMarkTbl bbEmptyHints (Validate.fns ++ Aig.fns) = true := by
  t_kernel_rfl

private theorem pre_ops_core :
    fnsRelocChecked bvPreMarkCfg bvPreMarkTbl bbEmptyHints OpsCore.fns = true := by
  t_kernel_rfl

private theorem pre_ops_shift_mul :
    fnsRelocChecked bvPreMarkCfg bvPreMarkTbl bbEmptyHints OpsShiftMul.fns = true := by
  t_kernel_rfl

private theorem pre_ops_div_cpop :
    fnsRelocChecked bvPreMarkCfg bvPreMarkTbl bbEmptyHints OpsDivCpop.fns = true := by
  t_kernel_rfl

private theorem pre_driver_eval :
    fnsRelocChecked bvPreMarkCfg bvPreMarkTbl bbEmptyHints bbDriverEvalFns = true := by
  t_kernel_rfl

private theorem bbPreMark_fnsRelocChecked :
    fnsRelocChecked bvPreMarkCfg bvPreMarkTbl bbEmptyHints bbPreMarkFns = true :=
  fnsRelocChecked_append
    (fnsRelocChecked_append
      (fnsRelocChecked_append
        (fnsRelocChecked_append pre_validate_aig pre_ops_core)
        pre_ops_shift_mul)
      pre_ops_div_cpop)
    pre_driver_eval

private theorem bbPostMark_fnsRelocChecked :
    fnsRelocChecked bvPostMarkCfg bbPostMarkHelperTbl bbPostMarkHints bbPostMarkHelpers = true := by
  t_kernel_rfl

private theorem preMark_not_tseitin :
    Tseitin.fns.all (fun fn => !(bvPreMarkTbl.lookup fn.name).isSome) = true := by
  t_kernel_rfl

private theorem preMark_not_driver5 :
    !(bvPreMarkTbl.lookup (Driver.fns[5]).name).isSome = true := by
  t_kernel_rfl

private theorem postHelper_not_nonTseitin :
    (Validate.fns ++ Aig.fns ++ OpsCore.fns ++ OpsShiftMul.fns ++ OpsDivCpop.fns ++ Driver.fns).all
      (fun fn => !(bbPostMarkHelperTbl.lookup fn.name).isSome) = true := by
  t_kernel_rfl

private theorem postHelper_not_dimacs_write :
    !(bbPostMarkHelperTbl.lookup (Tseitin.fns[7]).name).isSome = true := by
  t_kernel_rfl

private theorem bbCoreFns_eq :
    bbCoreModule.fns = Validate.fns ++ Aig.fns ++ Tseitin.fns ++ OpsCore.fns ++
      OpsShiftMul.fns ++ OpsDivCpop.fns ++ (bbDriverEvalFns ++ [Driver.fns[5]]) := by
  change bitblastFns.dropLast = _
  unfold bitblastFns
  rw [List.dropLast_append_of_ne_nil (by simp [Driver.fns, Driver.driver_fns])]
  rfl

private theorem bbPreMark_cover :
    ∀ fn ∈ bbCoreModule.fns, (bvPreMarkTbl.lookup fn.name).isSome = true →
      ∃ s ∈ [bbPreMarkFns], fn ∈ s := by
  intro fn hfn hsome
  refine ⟨bbPreMarkFns, List.mem_cons_self, ?_⟩
  rw [bbCoreFns_eq] at hfn
  simp only [List.mem_append] at hfn
  rcases hfn with (((((hv | ha) | hts) | hoc) | hsm) | hdo) | (hev | h5)
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _ hv))))
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_right _ ha))))
  · have hf := List.all_eq_true.mp preMark_not_tseitin fn hts
    simp [hsome] at hf
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ hoc)))
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hsm))
  · exact List.mem_append_left _ (List.mem_append_right _ hdo)
  · exact List.mem_append_right _ hev
  · simp only [List.mem_singleton] at h5; subst h5
    have hf := preMark_not_driver5; simp [hsome] at hf

private theorem bbPostMark_cover :
    ∀ fn ∈ bbCoreModule.fns, (bbPostMarkHelperTbl.lookup fn.name).isSome = true →
      ∃ s ∈ [bbPostMarkHelpers], fn ∈ s := by
  intro fn hfn hsome
  refine ⟨bbPostMarkHelpers, List.mem_cons_self, ?_⟩
  rw [bbCoreFns_eq] at hfn
  simp only [List.mem_append] at hfn
  have hnon : ∀ g ∈ Validate.fns ++ Aig.fns ++ OpsCore.fns ++ OpsShiftMul.fns ++
      OpsDivCpop.fns ++ Driver.fns, g = fn → False := fun g hg heq => by
    subst heq
    have hf := List.all_eq_true.mp postHelper_not_nonTseitin g hg
    simp [hsome] at hf
  rcases hfn with (((((hv | ha) | hts) | hoc) | hsm) | hdo) | (hev | h5)
  · exact absurd rfl (hnon fn (by simp [hv]))
  · exact absurd rfl (hnon fn (by simp [ha]))
  · have ht8 : Tseitin.fns = bbPostMarkHelpers ++ [Tseitin.fns[7]] := rfl
    rw [ht8] at hts
    rcases List.mem_append.mp hts with h7 | h8
    · exact h7
    · simp only [List.mem_singleton] at h8; subst h8
      have hf := postHelper_not_dimacs_write; simp [hsome] at hf
  · exact absurd rfl (hnon fn (by simp [hoc]))
  · exact absurd rfl (hnon fn (by simp [hsm]))
  · exact absurd rfl (hnon fn (by simp [hdo]))
  · refine absurd rfl (hnon fn (List.mem_append_right _ ?_))
    have hd : Driver.fns = bbDriverEvalFns ++ [Driver.fns[5], Driver.fns[6]] := rfl
    rw [hd]; exact List.mem_append_left _ hev
  · simp only [List.mem_singleton] at h5; subst h5
    exact absurd rfl (hnon _ (List.mem_append_right _ (List.getElem_mem ..)))

/-- Composed module-wide `CalleeRelocChecked` covering all `54` pre-mark phase fns in
`bbCoreModule`. -/
public theorem bbPreMark_calleeRelocChecked :
    CalleeRelocChecked bvPreMarkCfg bvPreMarkTbl.lookup bbCoreModule :=
  CalleeRelocChecked.of_fnSubsets bbPreMark_cover
    (fun s hs => by
      simp only [List.mem_singleton] at hs; subst hs
      exact ⟨bbEmptyHints, bbPreMark_fnsRelocChecked⟩)

/-- Composed module-wide `CalleeRelocChecked` covering the `7` post-mark `Tseitin` helper fns in
`bbCoreModule`. -/
public theorem bbPostMark_calleeRelocChecked :
    CalleeRelocChecked bvPostMarkCfg bbPostMarkHelperTbl.lookup bbCoreModule :=
  CalleeRelocChecked.of_fnSubsets bbPostMark_cover
    (fun s hs => by
      simp only [List.mem_singleton] at hs; subst hs
      exact ⟨bbPostMarkHints, bbPostMark_fnsRelocChecked⟩)

/-- Lockstep relocation for any pre-mark phase function in `bbCoreModule`. -/
public theorem bbPreMark_fnRelocLockstep {fn : Fn} (hfn : fn ∈ bbCoreModule.fns) {sig : RelocSig}
    (hsig : bvPreMarkTbl.lookup fn.name = some sig) :
    FnRelocLockstep bvPreMarkCfg bbCoreModule fn sig := by
  obtain ⟨s, hs, hmem⟩ := bbPreMark_cover fn hfn (by rw [hsig]; rfl)
  simp only [List.mem_singleton] at hs; subst hs
  have hall := List.all_eq_true.mp bbPreMark_fnsRelocChecked fn hmem
  dsimp only [Fn.relocCheckTbl] at hall
  rw [hsig] at hall
  exact Fn.relocCheck_lockstep bbPreMark_calleeRelocChecked hall

/-- Lockstep relocation for any post-mark `Tseitin` helper function in `bbCoreModule`. -/
public theorem bbPostMark_fnRelocLockstep {fn : Fn} (hfn : fn ∈ bbCoreModule.fns) {sig : RelocSig}
    (hsig : bbPostMarkHelperTbl.lookup fn.name = some sig) :
    FnRelocLockstep bvPostMarkCfg bbCoreModule fn sig := by
  obtain ⟨s, hs, hmem⟩ := bbPostMark_cover fn hfn (by rw [hsig]; rfl)
  simp only [List.mem_singleton] at hs; subst hs
  have hall := List.all_eq_true.mp bbPostMark_fnsRelocChecked fn hmem
  dsimp only [Fn.relocCheckTbl] at hall
  rw [hsig] at hall
  exact Fn.relocCheck_lockstep bbPostMark_calleeRelocChecked hall

public theorem bbCoreModule_opsDet : bbCoreModule.opsDet = true := by
  t_kernel_rfl

end LeanQbe.T.Examples.Bitblast.DetReloc
