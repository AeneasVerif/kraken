/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepLockstep
public import LeanQbe.T.Examples.Bitblast.Src.Split
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Zero-Slack Bitblast Relocation Config & 61-Function Certificate
(`UnivNativeBinSlabIndepBitblastCheck`)

Strictly arch-free (`0` ISA imports, `<= std3`, `#assert_std3`, `0` `sorry`, `0` `maxHeartbeats`,
`0` `Bitblast.Spec.*` / `Bitblast.Proof*` imports):
1. Zero-slack 8B-aligned 3-region configs (`bvPreMarkZSCfg`, `bvPostMarkZSCfg`) over `BVHdr` (128
B).
2. Sharded `t_kernel_rfl` certificates (`zsFnsRelocChecked`) for `61/62` functions of
`bbCoreModule`:
   - `54` pre-mark functions (`Validate`, `Aig`, `OpsCore`, `OpsShiftMul`, `OpsDivCpop`, `Driver`
   eval)
   - `7` post-mark `Tseitin` helpers (`bv_coi_mark` through `bv_write_clause_end`).
3. `ZSCalleeSpec` & `ZSFnLockstepGood` exports for `bv_eval_program` (`bvPreMarkZSCfg`) and
   `bv_coi_mark` (`bvPostMarkZSCfg`).
-/

set_option autoImplicit false

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "UnivNativeBinSlabIndepBitblastCheck leaked arch imports: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepBitblastCheck

open LeanQbe.T
open LeanQbe.T.Examples.Bitblast.Src
open LeanQbe.T.Examples.Bitblast.Src.Full
open LeanQbe.T.Examples.Bitblast.Src.Split
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCheck
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepLockstep

@[expose] public section

/-! ## 1. Zero-Slack 8B-Aligned `BVHdr` 3-Region Layout (`128` B) -/

def zsBvHdrPtrCells (marksCell : ZSCellKind) : Trie ZSCellKind :=
  (((((((((Trie.empty
    |>.insert 0 (.ptr 1 true))
    |>.insert 1 (.ptr 2 true))
    |>.insert 2 (.ptr 0 true))
    |>.insert 3 (.ptr 2 true))
    |>.insert 4 (.ptr 2 true))
    |>.insert 5 (.ptr 2 true))
    |>.insert 6 (.ptr 2 true))
    |>.insert 7 (.ptr 2 true))
    |>.insert 8 marksCell)
    |>.insert 9 (.optPtr 2)

def zsBvHdrDesc (marksCell : ZSCellKind) : ZSStructDesc :=
  { size := 128, ptrCells := zsBvHdrPtrCells marksCell, fieldRanges := [] }

def mkBvZSCfg (marksCell : ZSCellKind) : ZSCfg :=
  { regions := [
      { align8 := false, struct? := none },
      { align8 := true, struct? := some (zsBvHdrDesc marksCell) },
      { align8 := true, struct? := none }
    ] }

def bvPreMarkZSCfg : ZSCfg := mkBvZSCfg (.optPtr 2)
def bvPostMarkZSCfg : ZSCfg := mkBvZSCfg (.ptr 2 true)

/-! ## 2. Signature Shorthands & Tables -/

abbrev zsBvProgBase : ZSRKind := .hdr 0 0 0 0
abbrev zsBvProgPtr : ZSRKind := .ptr 0 .unbnd
abbrev zsBvHdrPtr : ZSRKind := .hdr 1 0 0 0
abbrev zsBvDataPtr : ZSRKind := .ptr 2 .unbnd
abbrev zsBvDataPtrBnd : ZSRKind := .ptr 2 (.bnd 0)
abbrev zsBvScal : ZSRKind := .scal .any

def zsBvPureScalSig (nArgs nRets : Nat) : ZSSig :=
  ⟨List.replicate nArgs zsBvScal, List.replicate nRets zsBvScal⟩

def zsBvHdrScalSig (nExtraArgs nRets : Nat) : ZSSig :=
  ⟨zsBvHdrPtr :: List.replicate nExtraArgs zsBvScal, List.replicate nRets zsBvScal⟩

def bvPreMarkZSTbl : ZSSigTable := [
  -- Validate (4)
  ("bv_read_u32", ⟨[zsBvProgPtr, zsBvScal], [zsBvScal]⟩),
  ("bv_count_atoms", ⟨[zsBvProgPtr, zsBvScal], [zsBvScal]⟩),
  ("bv_validate_node", ⟨[zsBvProgPtr, zsBvScal, zsBvScal, zsBvScal, zsBvScal], [zsBvScal]⟩),
  ("bv_validate", ⟨[zsBvProgBase, .scal (.regCap 0 0)], [zsBvScal]⟩),
  -- Aig (11)
  ("bv_hash_pair", zsBvPureScalSig 2 1),
  ("bv_aig_init", ⟨[zsBvHdrPtr, zsBvDataPtrBnd, zsBvScal, zsBvDataPtrBnd, zsBvScal, zsBvScal], []⟩),
  ("bv_mk_and", zsBvHdrScalSig 2 1),
  ("bv_aig_not", zsBvPureScalSig 1 1),
  ("bv_aig_or", zsBvHdrScalSig 2 1),
  ("bv_aig_xor", zsBvHdrScalSig 2 1),
  ("bv_aig_beq", zsBvHdrScalSig 2 1),
  ("bv_aig_ite", zsBvHdrScalSig 3 1),
  ("bv_lits_mark", zsBvHdrScalSig 0 1),
  ("bv_lits_release", zsBvHdrScalSig 1 0),
  ("bv_lits_alloc", zsBvHdrScalSig 1 1),
  -- OpsCore (13)
  ("bv_slice_ok", zsBvHdrScalSig 2 1),
  ("bv_blast_extract", zsBvHdrScalSig 4 1),
  ("bv_blast_append", zsBvHdrScalSig 4 1),
  ("bv_blast_not", zsBvHdrScalSig 2 1),
  ("bv_blast_bin_bitwise", zsBvHdrScalSig 4 1),
  ("bv_blast_and", zsBvHdrScalSig 3 1),
  ("bv_blast_or", zsBvHdrScalSig 3 1),
  ("bv_blast_xor", zsBvHdrScalSig 3 1),
  ("bv_full_adder_carry", zsBvHdrScalSig 3 1),
  ("bv_blast_add", zsBvHdrScalSig 3 1),
  ("bv_blast_eq", zsBvHdrScalSig 3 1),
  ("bv_blast_ult", zsBvHdrScalSig 3 1),
  ("bv_blast_get_lsb_d", zsBvHdrScalSig 3 1),
  -- OpsShiftMul (12)
  ("bv_copy_lits", zsBvHdrScalSig 3 0),
  ("bv_blast_replicate", zsBvHdrScalSig 3 1),
  ("bv_blast_rotl", zsBvHdrScalSig 3 1),
  ("bv_blast_rotr", zsBvHdrScalSig 3 1),
  ("bv_blast_ashrc", zsBvHdrScalSig 3 1),
  ("bv_blast_reverse", zsBvHdrScalSig 2 1),
  ("bv_blast_shift_var", zsBvHdrScalSig 5 1),
  ("bv_blast_shl", zsBvHdrScalSig 4 1),
  ("bv_blast_ushr", zsBvHdrScalSig 4 1),
  ("bv_blast_ashr", zsBvHdrScalSig 4 1),
  ("bv_blast_mul", zsBvHdrScalSig 3 1),
  ("bv_blast_clz", zsBvHdrScalSig 2 1),
  -- OpsDivCpop (9)
  ("bv_blast_ite_into", zsBvHdrScalSig 5 1),
  ("bv_blast_ite_slice", zsBvHdrScalSig 4 1),
  ("bv_blast_sub_with_borrow", zsBvHdrScalSig 4 1),
  ("bv_blast_udiv_umod", zsBvHdrScalSig 4 1),
  ("bv_blast_udiv", zsBvHdrScalSig 3 1),
  ("bv_blast_umod", zsBvHdrScalSig 3 1),
  ("bv_blast_add_into", zsBvHdrScalSig 4 1),
  ("bv_blast_cpop_layer", zsBvHdrScalSig 4 1),
  ("bv_blast_cpop", zsBvHdrScalSig 2 1),
  -- Driver eval (5)
  ("bv_eval_ops_core", zsBvHdrScalSig 1 1),
  ("bv_eval_ops_shift_mul", zsBvHdrScalSig 1 1),
  ("bv_eval_ops_div_cpop", zsBvHdrScalSig 1 1),
  ("bv_eval_node", zsBvHdrScalSig 1 1),
  ("bv_eval_program", zsBvHdrScalSig 0 1)
]

def bvPostMarkHelperZSTbl : ZSSigTable := [
  ("bv_coi_mark", zsBvHdrScalSig 1 0),
  ("bv_dec_len", zsBvPureScalSig 1 1),
  ("bv_lit_bytes", zsBvPureScalSig 1 1),
  ("bv_write_dec", ⟨[zsBvDataPtr, zsBvScal], [zsBvDataPtr]⟩),
  ("bv_write_lit", ⟨[zsBvDataPtr, zsBvScal], [zsBvDataPtr]⟩),
  ("bv_write_dimacs_hdr", ⟨[zsBvDataPtr, zsBvScal, zsBvScal], [zsBvDataPtr]⟩),
  ("bv_write_clause_end", ⟨[zsBvDataPtr], [zsBvDataPtr]⟩)
]

def zsBbDriverEvalFns : List Fn := Driver.fns.take 5
def zsBbPreMarkFns : List Fn :=
  Validate.fns ++ Aig.fns ++ OpsCore.fns ++ OpsShiftMul.fns ++ OpsDivCpop.fns ++ zsBbDriverEvalFns
def zsBbPostMarkHelpers : List Fn := Tseitin.fns.take 7

def zsBbEmptyHints (_ : Sym) : ZSBlockHints := .empty

def zsBbPostMarkHints : Sym → ZSBlockHints
  | "bv_write_dec" => Trie.empty.insert 0 [zsBvScal, zsBvDataPtr]
  | "bv_write_lit" => Trie.empty.insert 0 [zsBvDataPtr]
  | _ => .empty

end

#guard bvPreMarkZSTbl.length == 54
#guard bvPostMarkHelperZSTbl.length == 7

/-! ## 3. Sharded `t_kernel_rfl` Certificates & `ZSFnLockstepGood` Exports -/

private theorem zs_pre_validate_aig :
    zsFnsRelocChecked bvPreMarkZSCfg bvPreMarkZSTbl zsBbEmptyHints
      (Validate.fns ++ Aig.fns) = true := by
  t_kernel_rfl

private theorem zs_pre_ops_core :
    zsFnsRelocChecked bvPreMarkZSCfg bvPreMarkZSTbl zsBbEmptyHints OpsCore.fns = true := by
  t_kernel_rfl

private theorem zs_pre_ops_shift_mul :
    zsFnsRelocChecked bvPreMarkZSCfg bvPreMarkZSTbl zsBbEmptyHints OpsShiftMul.fns = true := by
  t_kernel_rfl

private theorem zs_pre_ops_div_cpop :
    zsFnsRelocChecked bvPreMarkZSCfg bvPreMarkZSTbl zsBbEmptyHints OpsDivCpop.fns = true := by
  t_kernel_rfl

private theorem zs_pre_driver_eval :
    zsFnsRelocChecked bvPreMarkZSCfg bvPreMarkZSTbl zsBbEmptyHints zsBbDriverEvalFns = true := by
  t_kernel_rfl

private theorem zs_post_helpers :
    zsFnsRelocChecked bvPostMarkZSCfg bvPostMarkHelperZSTbl zsBbPostMarkHints
      zsBbPostMarkHelpers = true := by
  t_kernel_rfl

private theorem zs_preMark_not_tseitin :
    Tseitin.fns.all (fun fn => (zsSigTableLookup bvPreMarkZSTbl fn.name).isEmpty) = true := by
  t_kernel_rfl

private theorem zs_preMark_not_driver5 :
    (zsSigTableLookup bvPreMarkZSTbl (Driver.fns[5]).name).isEmpty = true := by
  t_kernel_rfl

private theorem zs_postHelper_not_nonTseitin :
    (Validate.fns ++ Aig.fns ++ OpsCore.fns ++ OpsShiftMul.fns ++ OpsDivCpop.fns ++ Driver.fns).all
      (fun fn => (zsSigTableLookup bvPostMarkHelperZSTbl fn.name).isEmpty) = true := by
  t_kernel_rfl

private theorem zs_postHelper_not_dimacs_write :
    (zsSigTableLookup bvPostMarkHelperZSTbl (Tseitin.fns[7]).name).isEmpty = true := by
  t_kernel_rfl

private theorem zs_bbCoreFns_eq :
    bbCoreModule.fns = Validate.fns ++ Aig.fns ++ Tseitin.fns ++ OpsCore.fns ++
      OpsShiftMul.fns ++ OpsDivCpop.fns ++ (zsBbDriverEvalFns ++ [Driver.fns[5]]) := by
  change bitblastFns.dropLast = _
  unfold bitblastFns
  rw [List.dropLast_append_of_ne_nil (by simp [Driver.fns, Driver.driver_fns])]
  rfl

public section

theorem zs_bbPreMark_calleeSpec :
    ZSCalleeSpec bvPreMarkZSCfg (zsSigTableLookup bvPreMarkZSTbl) bbCoreModule false := by
  have hsubsets : ∀ fn ∈ bbCoreModule.fns,
      (zsSigTableLookup bvPreMarkZSTbl fn.name).isEmpty = false →
      ∃ s ∈ [Validate.fns ++ Aig.fns, OpsCore.fns, OpsShiftMul.fns, OpsDivCpop.fns,
             zsBbDriverEvalFns], fn ∈ s := by
    intro fn hmem hne
    rw [zs_bbCoreFns_eq] at hmem
    simp only [List.mem_append, List.mem_singleton] at hmem
    rcases hmem with ((((((h | h) | h) | h) | h) | h) | (h | rfl))
    · exact ⟨Validate.fns ++ Aig.fns, by simp, List.mem_append_left _ h⟩
    · exact ⟨Validate.fns ++ Aig.fns, by simp, List.mem_append_right _ h⟩
    · have := List.all_eq_true.mp zs_preMark_not_tseitin fn h
      rw [this] at hne; cases hne
    · exact ⟨OpsCore.fns, by simp, h⟩
    · exact ⟨OpsShiftMul.fns, by simp, h⟩
    · exact ⟨OpsDivCpop.fns, by simp, h⟩
    · exact ⟨zsBbDriverEvalFns, by simp, h⟩
    · rw [zs_preMark_not_driver5] at hne; cases hne
  refine ZSCalleeSpec.of_fnSubsets (fun fn hmem hne => hsubsets fn hmem (by
    cases h : zsSigTableLookup bvPreMarkZSTbl fn.name with
    | nil => exact absurd h hne
    | cons _ _ => rfl)) ?_
  intro s hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact ⟨zsBbEmptyHints, zs_pre_validate_aig⟩
  · exact ⟨zsBbEmptyHints, zs_pre_ops_core⟩
  · exact ⟨zsBbEmptyHints, zs_pre_ops_shift_mul⟩
  · exact ⟨zsBbEmptyHints, zs_pre_ops_div_cpop⟩
  · exact ⟨zsBbEmptyHints, zs_pre_driver_eval⟩

theorem zs_bbPostMark_calleeSpec :
    ZSCalleeSpec bvPostMarkZSCfg (zsSigTableLookup bvPostMarkHelperZSTbl) bbCoreModule false := by
  have hsubsets : ∀ fn ∈ bbCoreModule.fns,
      (zsSigTableLookup bvPostMarkHelperZSTbl fn.name).isEmpty = false →
      ∃ s ∈ [zsBbPostMarkHelpers], fn ∈ s := by
    intro fn hmem hne
    rw [zs_bbCoreFns_eq] at hmem
    simp only [List.mem_append, List.mem_singleton] at hmem
    have hnot : ∀ f ∈ Validate.fns ++ Aig.fns ++ OpsCore.fns ++ OpsShiftMul.fns ++
        OpsDivCpop.fns ++ Driver.fns,
        (zsSigTableLookup bvPostMarkHelperZSTbl f.name).isEmpty = true :=
      List.all_eq_true.mp zs_postHelper_not_nonTseitin
    have hts : fn ∈ Tseitin.fns := by
      rcases hmem with ((((((h | h) | h) | h) | h) | h) | (h | rfl))
      · rw [hnot fn (by simp [h])] at hne; cases hne
      · rw [hnot fn (by simp [h])] at hne; cases hne
      · exact h
      · rw [hnot fn (by simp [h])] at hne; cases hne
      · rw [hnot fn (by simp [h])] at hne; cases hne
      · rw [hnot fn (by simp [h])] at hne; cases hne
      · have hd : fn ∈ Driver.fns := List.mem_of_mem_take h
        rw [hnot fn (by simp [hd])] at hne; cases hne
      · have hd : Driver.fns[5] ∈ Driver.fns := List.getElem_mem _
        rw [hnot _ (by simp [hd])] at hne; cases hne
    have hsplit : Tseitin.fns = zsBbPostMarkHelpers ++ [Tseitin.fns[7]] := by rfl
    rw [hsplit] at hts
    rcases List.mem_append.mp hts with h7 | h8
    · exact ⟨zsBbPostMarkHelpers, by simp, h7⟩
    · simp only [List.mem_singleton] at h8; subst h8
      rw [zs_postHelper_not_dimacs_write] at hne; cases hne
  refine ZSCalleeSpec.of_fnSubsets (fun fn hmem hne => hsubsets fn hmem (by
    cases h : zsSigTableLookup bvPostMarkHelperZSTbl fn.name with
    | nil => exact absurd h hne
    | cons _ _ => rfl)) ?_
  intro s hs; simp only [List.mem_singleton] at hs; subst hs
  exact ⟨zsBbPostMarkHints, zs_post_helpers⟩

theorem zs_bvEvalProgram_lockstep :
    ZSFnLockstepGood bvPreMarkZSCfg bbCoreModule
      ⟨"bv_eval_program", [i64], [.bool], Driver.bv_eval_program_body⟩ (zsBvHdrScalSig 0 1) := by
  have hfn : (⟨"bv_eval_program", [i64], [.bool], Driver.bv_eval_program_body⟩ : Fn) ∈
      zsBbDriverEvalFns := List.mem_of_getElem? (i := 4) rfl
  have hall := List.all_eq_true.mp zs_pre_driver_eval _ hfn
  dsimp only [zsFnRelocCheckTbl] at hall
  have hchk := List.all_eq_true.mp hall (zsBvHdrScalSig 0 1) (by decide)
  exact zsFnRelocCheck_lockstep zs_bbPreMark_calleeSpec hchk

theorem zs_bvCoiMark_lockstep :
    ZSFnLockstepGood bvPostMarkZSCfg bbCoreModule
      ⟨"bv_coi_mark", [i64, i32], [], Tseitin.bv_coi_mark_body⟩ (zsBvHdrScalSig 1 0) := by
  have hfn : (⟨"bv_coi_mark", [i64, i32], [], Tseitin.bv_coi_mark_body⟩ : Fn) ∈
      zsBbPostMarkHelpers := List.mem_of_getElem? (i := 0) rfl
  have hall := List.all_eq_true.mp zs_post_helpers _ hfn
  dsimp only [zsFnRelocCheckTbl] at hall
  have hchk := List.all_eq_true.mp hall (zsBvHdrScalSig 1 0) (by decide)
  exact zsFnRelocCheck_lockstep zs_bbPostMark_calleeSpec hchk

end

#assert_std3 zsBvHdrPtrCells
#assert_std3 zsBvHdrDesc
#assert_std3 mkBvZSCfg
#assert_std3 bvPreMarkZSCfg
#assert_std3 bvPostMarkZSCfg
#assert_std3 zsBvProgBase
#assert_std3 zsBvProgPtr
#assert_std3 zsBvHdrPtr
#assert_std3 zsBvDataPtr
#assert_std3 zsBvDataPtrBnd
#assert_std3 zsBvScal
#assert_std3 zsBvPureScalSig
#assert_std3 zsBvHdrScalSig
#assert_std3 bvPreMarkZSTbl
#assert_std3 bvPostMarkHelperZSTbl
#assert_std3 zsBbDriverEvalFns
#assert_std3 zsBbPreMarkFns
#assert_std3 zsBbPostMarkHelpers
#assert_std3 zsBbEmptyHints
#assert_std3 zsBbPostMarkHints
#assert_std3 zs_bbPreMark_calleeSpec
#assert_std3 zs_bbPostMark_calleeSpec
#assert_std3 zs_bvEvalProgram_lockstep
#assert_std3 zs_bvCoiMark_lockstep

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepBitblastCheck
