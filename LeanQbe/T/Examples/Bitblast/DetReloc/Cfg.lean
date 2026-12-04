/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Det.RelocCheck
import LeanQbe.T.FlatLemmas

/-!
# Bitblast 3-Region Relocation Configurations & Signature Tables (`Bitblast.DetReloc.Cfg`)

Static 3-region buffer layout (`R_PROG`, `R_BVHDR`, `R_DATA`) and relocation signature tables for
`bbCoreModule`:
- `bvPreMarkCfg` (slot `8` `marks_ptr` = `.optPtr 2 true`): `54` pre-mark phase fns (`Validate`,
  `Aig`, `OpsCore`, `OpsShiftMul`, `OpsDivCpop`, `bv_eval_*`).
- `bvPostMarkCfg` (slot `8` `marks_ptr` = `.ptr 2 true`): `8` `Tseitin` fns after `marks_ptr`
  assignment (`bv_dimacs_write` checked at `root ≥ 1`).

Strictly zero `Bitblast.Spec.*` or `Bitblast.Proof*` imports.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.DetReloc

open LeanQbe.T

@[expose] public section

/-! ## 1. `BVHdr` 3-Region Layout (`128` B = `10 × u64` pointers + `12 × u32` scalars) -/

/-- Pointer-cell map for `BVHdr` (`16` `u64` slots; slots `10..15` hold `12 × u32` scalars). -/
def bvHdrPtrCells (marksCell : CellKind) : Trie CellKind :=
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
    |>.insert 9 (.optPtr 2 true)

/-- `StructDesc` for Region `1` (`R_BVHDR`, `128` bytes = `2 × 64`). -/
def bvHdrDesc (marksCell : CellKind) : StructDesc :=
  { size := 128, ptrCells := bvHdrPtrCells marksCell, fieldRanges := [] }

/-- Construct a 3-region Bitblast relocation config (`R_PROG`, `R_BVHDR`, `R_DATA`). -/
def mkBvRelocCfg (marksCell : CellKind) : RelocCfg :=
  { regions := [
      { alignLog2 := 0, struct? := none },
      { alignLog2 := 6, struct? := some (bvHdrDesc marksCell) },
      { alignLog2 := 6, struct? := none }
    ] }

/-- Pre-COI-mark config (`marks_ptr = .optPtr 2 true`, `0ULL` until `bv_solve_bytes` sets it). -/
def bvPreMarkCfg : RelocCfg := mkBvRelocCfg (.optPtr 2 true)

/-- Post-COI-mark config (`marks_ptr = .ptr 2 true`, non-null after `h->marks_ptr = ...`). -/
def bvPostMarkCfg : RelocCfg := mkBvRelocCfg (.ptr 2 true)

/-! ## 2. Signature Shorthands -/

abbrev bvProgBase : RKind := .hdr 0 0 0 0
abbrev bvProgPtr : RKind := .ptr 0 .unbnd
abbrev bvHdrPtr : RKind := .hdr 1 0 0 0
abbrev bvDataPtr : RKind := .ptr 2 .unbnd
abbrev bvDataPtrBnd : RKind := .ptr 2 (.bnd 0 0)
abbrev bvScal : RKind := .scal .any

def pureScalSig (nArgs nRets : Nat) : RelocSig :=
  ⟨List.replicate nArgs bvScal, List.replicate nRets bvScal⟩

def bvHdrScalSig (nExtraArgs nRets : Nat) : RelocSig :=
  ⟨bvHdrPtr :: List.replicate nExtraArgs bvScal, List.replicate nRets bvScal⟩

/-! ## 3. `bvPreMarkTbl` (`54` fns) & `bvPostMarkTbl` (`8` fns) -/

/-- `54` pre-mark phase functions (`Validate` 4 + `Aig` 11 + `OpsCore` 13 + `OpsShiftMul` 12 +
`OpsDivCpop` 9 + `Driver` eval 5). -/
def bvPreMarkTbl : SigTable := [
  -- Validate (4)
  ("bv_read_u32", ⟨[bvProgPtr, bvScal], [bvScal]⟩),
  ("bv_count_atoms", ⟨[bvProgPtr, bvScal], [bvScal]⟩),
  ("bv_validate_node", ⟨[bvProgPtr, bvScal, bvScal, bvScal, bvScal], [bvScal]⟩),
  ("bv_validate", ⟨[bvProgBase, .scal (.regCap 0 0)], [bvScal]⟩),
  -- Aig (11)
  ("bv_hash_pair", pureScalSig 2 1),
  ("bv_aig_init", ⟨[bvHdrPtr, bvDataPtrBnd, bvScal, bvDataPtrBnd, bvScal, bvScal], []⟩),
  ("bv_mk_and", bvHdrScalSig 2 1),
  ("bv_aig_not", pureScalSig 1 1),
  ("bv_aig_or", bvHdrScalSig 2 1),
  ("bv_aig_xor", bvHdrScalSig 2 1),
  ("bv_aig_beq", bvHdrScalSig 2 1),
  ("bv_aig_ite", bvHdrScalSig 3 1),
  ("bv_lits_mark", bvHdrScalSig 0 1),
  ("bv_lits_release", bvHdrScalSig 1 0),
  ("bv_lits_alloc", bvHdrScalSig 1 1),
  -- OpsCore (13)
  ("bv_slice_ok", bvHdrScalSig 2 1),
  ("bv_blast_extract", bvHdrScalSig 4 1),
  ("bv_blast_append", bvHdrScalSig 4 1),
  ("bv_blast_not", bvHdrScalSig 2 1),
  ("bv_blast_bin_bitwise", bvHdrScalSig 4 1),
  ("bv_blast_and", bvHdrScalSig 3 1),
  ("bv_blast_or", bvHdrScalSig 3 1),
  ("bv_blast_xor", bvHdrScalSig 3 1),
  ("bv_full_adder_carry", bvHdrScalSig 3 1),
  ("bv_blast_add", bvHdrScalSig 3 1),
  ("bv_blast_eq", bvHdrScalSig 3 1),
  ("bv_blast_ult", bvHdrScalSig 3 1),
  ("bv_blast_get_lsb_d", bvHdrScalSig 3 1),
  -- OpsShiftMul (12)
  ("bv_copy_lits", bvHdrScalSig 3 0),
  ("bv_blast_replicate", bvHdrScalSig 3 1),
  ("bv_blast_rotl", bvHdrScalSig 3 1),
  ("bv_blast_rotr", bvHdrScalSig 3 1),
  ("bv_blast_ashrc", bvHdrScalSig 3 1),
  ("bv_blast_reverse", bvHdrScalSig 2 1),
  ("bv_blast_shift_var", bvHdrScalSig 5 1),
  ("bv_blast_shl", bvHdrScalSig 4 1),
  ("bv_blast_ushr", bvHdrScalSig 4 1),
  ("bv_blast_ashr", bvHdrScalSig 4 1),
  ("bv_blast_mul", bvHdrScalSig 3 1),
  ("bv_blast_clz", bvHdrScalSig 2 1),
  -- OpsDivCpop (9)
  ("bv_blast_ite_into", bvHdrScalSig 5 1),
  ("bv_blast_ite_slice", bvHdrScalSig 4 1),
  ("bv_blast_sub_with_borrow", bvHdrScalSig 4 1),
  ("bv_blast_udiv_umod", bvHdrScalSig 4 1),
  ("bv_blast_udiv", bvHdrScalSig 3 1),
  ("bv_blast_umod", bvHdrScalSig 3 1),
  ("bv_blast_add_into", bvHdrScalSig 4 1),
  ("bv_blast_cpop_layer", bvHdrScalSig 4 1),
  ("bv_blast_cpop", bvHdrScalSig 2 1),
  -- Driver eval (5)
  ("bv_eval_ops_core", bvHdrScalSig 1 1),
  ("bv_eval_ops_shift_mul", bvHdrScalSig 1 1),
  ("bv_eval_ops_div_cpop", bvHdrScalSig 1 1),
  ("bv_eval_node", bvHdrScalSig 1 1),
  ("bv_eval_program", bvHdrScalSig 0 1)
]

/-- `8` post-mark `Tseitin` functions (`bv_dimacs_write` verified with `root ≥ 1`). -/
def bvPostMarkTbl : SigTable := [
  ("bv_coi_mark", bvHdrScalSig 1 0),
  ("bv_dec_len", pureScalSig 1 1),
  ("bv_lit_bytes", pureScalSig 1 1),
  ("bv_write_dec", ⟨[bvDataPtr, bvScal], [bvDataPtr]⟩),
  ("bv_write_lit", ⟨[bvDataPtr, bvScal], [bvDataPtr]⟩),
  ("bv_write_dimacs_hdr", ⟨[bvDataPtr, bvScal, bvScal], [bvDataPtr]⟩),
  ("bv_write_clause_end", ⟨[bvDataPtr], [bvDataPtr]⟩),
  ("bv_dimacs_write", ⟨[bvHdrPtr, .scal (.range 1 4294967295 1)], [bvScal]⟩)
]

end

#guard bvPreMarkTbl.length == 54
#guard bvPostMarkTbl.length == 8
#guard (bvPreMarkTbl.map Prod.fst ++ bvPostMarkTbl.map Prod.fst).eraseDups.length == 62

end LeanQbe.T.Examples.Bitblast.DetReloc
