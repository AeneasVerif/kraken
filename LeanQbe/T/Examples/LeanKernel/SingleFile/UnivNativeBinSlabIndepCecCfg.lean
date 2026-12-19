/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepKissatCfg
public import LeanQbe.T.Examples.Cec.KissatLinkMod
public import LeanQbe.T.Examples.Kissat.Src.Kitten
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Zero-Slack CEC v2 Relocation Configs & Sharded `t_kernel_rfl` Certificates
(`SingleFile/UnivNativeBinSlabIndepCecCfg`)

Strictly arch-free (`0` ISA imports, `<= std3`, `#assert_std3`, `0` `sorry`, `0` `maxHeartbeats`,
`0` `Cec.Spec.*` / `Cec.Proofs.*` / `Kissat.Proofs.*` imports):
- `ZSCecMode`: 3-way workspace capacity partition:
  - `.noKissat`: `sub_avail < 3456` (4 regions, Kitten dead, `kissat_solve_bytes` no-op).
  - `.kissatOnly`: `3456 ≤ sub_avail < 524288` (6 regions, Kitten dead, `R4` uses `.optPtrOff`).
  - `.withKitten`: `524288 ≤ sub_avail` (6 regions, full Kitten + Kissat).
- `zsCecInitCfg (withHints : Bool)` (4 regions, `CecCtx` slots `8..18 = .optPtrOff 3`) and
  `zsCecRunCfg (mode : ZSCecMode) (withHints : Bool)`.
- Sharded `t_kernel_rfl` certificates covering:
  - All `5` init-phase functions (`cec_compute_layout..cec_parse_problem`) for `withHints ∈ {F, T}`,
  - All `7` Bitblast extern callees for all `6` `(mode, withHints)` configs,
  - All `14` Kitten callees (`Kissat.Src.Kitten.fns`) for `.withKitten` × `{F, T}`,
  - All `27` CEC core run-phase functions (including `cec_cone_refute_kitten`,
  `cec_write_cone_dimacs`,
    `cec_exec_hint_op`, `cec_check_empty_hints`, `cec_run_ctx`) for all `6` `(mode, withHints)`
    configs.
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
    throwError "UnivNativeBinSlabIndepCecCfg leaked arch imports: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCecCfg

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Src
open LeanQbe.T.Examples.Bitblast.Src.Split
open LeanQbe.T.Examples.Cec.Src.Module
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCheck
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepKissatCfg

@[expose] public section

/-! ## 1. 3-Mode CEC Zero-Slack Configurations -/

inductive ZSCecMode where
  | noKissat
  | kissatOnly
  | withKitten
  deriving DecidableEq, Inhabited

def zsShiftCellReg (r0 r2 : RegionId) (c : ZSCellKind) : ZSCellKind :=
  match c with
  | .scal => .scal
  | .ptr r b => .ptr (if r == 0 then r0 else if r == 2 then r2 else r) b
  | .optPtr r => .optPtr (if r == 0 then r0 else if r == 2 then r2 else r)
  | .optPtrOff r => .optPtrOff (if r == 0 then r0 else if r == 2 then r2 else r)
  | .shiftedBase r h => .shiftedBase (if r == 0 then r0 else if r == 2 then r2 else r) h
  | .shiftedCap r h => .shiftedCap (if r == 0 then r0 else if r == 2 then r2 else r) h
  | .tailPtr r h hi => .tailPtr (if r == 0 then r0 else if r == 2 then r2 else r) h hi
  | .hdrPtr r off => .hdrPtr (if r == 0 then r0 else if r == 2 then r2 else r) off

def zsShiftCellRegOpt (r0 r2 : RegionId) (c : ZSCellKind) : ZSCellKind :=
  match c with
  | .scal => .scal
  | .ptr r _ | .optPtr r | .optPtrOff r =>
      .optPtrOff (if r == 0 then r0 else if r == 2 then r2 else r)
  | other => zsShiftCellReg r0 r2 other

def zsMapTrie {α : Type _} (f : α → α) : Trie α → Trie α
  | .empty => .empty
  | .node v l r => .node (v.map f) (zsMapTrie f l) (zsMapTrie f r)

theorem zsMapTrie_find? {α : Type} (f : α → α) :
    ∀ (t : Trie α) (k : Nat), (zsMapTrie f t).find? k = (t.find? k).map f
  | .empty, _ => rfl
  | .node _ _ _, 0 => rfl
  | .node _ e o, n + 1 => by
      dsimp only [zsMapTrie, Trie.find?]
      split
      · exact zsMapTrie_find? f e (n / 2)
      · exact zsMapTrie_find? f o (n / 2)

/-- Region-4 Kissat `M6HdrExt + FullHdr` (`3456` B) descriptor shifted into CEC regions `(3, 5)`. -/
def zsCecKissatHdrDesc (opt : Bool) : ZSStructDesc :=
  { size := fullM6HdrDesc.size
    ptrCells := zsMapTrie (if opt then zsShiftCellRegOpt 3 5 else zsShiftCellReg 3 5)
      fullM6HdrDesc.ptrCells
    fieldRanges := [] }

/-- Init-phase `CecCtx` (`240` B): slots `8..18` start at `0#64` and receive `.ptr 3` offsets in
`cec_compute_layout` (modeled uniformly via `.optPtrOff 3`). -/
def zsCecInitCtxDesc (withHints : Bool) : ZSStructDesc :=
  let hCell : ZSCellKind := if withHints then .ptr 1 true else .scal
  let t0 := (((((((Trie.empty
    |>.insert 0 (.shiftedBase 3 240))
    |>.insert 1 (.ptr 3 true))
    |>.insert 2 (.ptr 0 true))
    |>.insert 3 (.ptr 0 true))
    |>.insert 4 (.ptr 0 true))
    |>.insert 5 hCell)
    |>.insert 6 hCell)
    |>.insert 7 hCell
  let t1 := ([8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18] : List Nat).foldl
    (fun t q => t.insert q (.optPtrOff 3)) t0
  { size := 240, ptrCells := t1 }

/-- 4-region init-phase zero-slack config (`prob`, `hints`, `CecCtx`, `cecData`). -/
def zsCecInitCfg (withHints : Bool) : ZSCfg :=
  { regions :=
      [ { align8 := false, struct? := none }
      , { align8 := false, struct? := none }
      , { align8 := true, struct? := some (zsCecInitCtxDesc withHints) }
      , { align8 := true, struct? := none } ] }

/-- Run-phase `CecCtx` (`240` B) parameterized by `(mode, withHints)`. -/
def zsCecRunCtxDesc (mode : ZSCecMode) (withHints : Bool) : ZSStructDesc :=
  let hCell : ZSCellKind := if withHints then .ptr 1 true else .scal
  let endCell : ZSCellKind := match mode with | .noKissat => .ptr 3 true | _ => .ptr 5 true
  let subCell : ZSCellKind := match mode with | .noKissat => .ptr 3 true | _ => .shiftedBase 5 3456
  let khCell : ZSCellKind := match mode with | .withKitten => .hdrPtr 4 2304 | _ => .scal
  let t0 := (((((((Trie.empty
    |>.insert 0 (.ptr 2 true))
    |>.insert 1 endCell)
    |>.insert 2 (.ptr 0 true))
    |>.insert 3 (.ptr 0 true))
    |>.insert 4 (.ptr 0 true))
    |>.insert 5 hCell)
    |>.insert 6 hCell)
    |>.insert 7 hCell
  let t1 := ([8, 9, 10, 11, 12, 13, 14, 15, 16, 17] : List Nat).foldl
    (fun t q => t.insert q (.ptr 3 true)) t0
  let t2 := (t1.insert 18 subCell).insert 19 khCell
  let frs : List ZSFieldRange :=
    [ { off := 220, width := 3, lo := 0, hi := 16777215 }
    , { off := 221, width := 3, lo := 0, hi := 16777215 } ] ++
    (if !withHints then
       [ { off := 40, width := 8, lo := 0, hi := 0 }
       , { off := 48, width := 8, lo := 0, hi := 0 }
       , { off := 56, width := 8, lo := 0, hi := 0 } ]
     else []) ++
    (match mode with
     | .withKitten => []
     | _ => [{ off := 224, width := 4, lo := 0, hi := 0 }])
  { size := 240, ptrCells := t2, fieldRanges := frs }

/-- Run-phase zero-slack config (`4` regions for `.noKissat`, `6` regions for
`.kissatOnly`/`.withKitten`). -/
def zsCecRunCfg (mode : ZSCecMode) (withHints : Bool) : ZSCfg :=
  match mode with
  | .noKissat =>
    { regions :=
        [ { align8 := false, struct? := none }
        , { align8 := false, struct? := none }
        , { align8 := true, struct? := some (zsCecRunCtxDesc mode withHints) }
        , { align8 := true, struct? := none } ] }
  | .kissatOnly =>
    { regions :=
        [ { align8 := false, struct? := none }
        , { align8 := false, struct? := none }
        , { align8 := true, struct? := some (zsCecRunCtxDesc mode withHints) }
        , { align8 := true, struct? := none }
        , { align8 := true, struct? := some (zsCecKissatHdrDesc true) }
        , { align8 := true, struct? := none } ] }
  | .withKitten =>
    { regions :=
        [ { align8 := false, struct? := none }
        , { align8 := false, struct? := none }
        , { align8 := true, struct? := some (zsCecRunCtxDesc mode withHints) }
        , { align8 := true, struct? := none }
        , { align8 := true, struct? := some (zsCecKissatHdrDesc false) }
        , { align8 := true, struct? := none } ] }

/-! ## 2. Signature Table, Block Hints & Function Shards -/

abbrev zsCecCxPtr : ZSRKind := .hdr 2 0 0 0
abbrev zsCecScal : ZSRKind := .scal .any

def zsCecSigs (withHints : Bool) : ZSSigTable :=
  let sc := ZSRKind.scal .any
  let p0 := ZSRKind.ptr 0 (.bnd 0)
  let cx := ZSRKind.hdr 2 0 0 0
  let d3 := ZSRKind.ptr 3 .unbnd
  let kh := ZSRKind.hdr 4 2304 2304 0
  let kd := ZSRKind.ptr 5 .unbnd
  [ ("bv_hash_pair", ⟨[sc, sc], [sc]⟩)
  , ("bv_dec_len", ⟨[sc], [sc]⟩)
  , ("bv_lit_bytes", ⟨[sc], [sc]⟩)
  , ("bv_write_dec", ⟨[d3, sc], [d3]⟩)
  , ("bv_write_lit", ⟨[d3, sc], [d3]⟩)
  , ("bv_write_dimacs_hdr", ⟨[d3, sc, sc], [d3]⟩)
  , ("bv_write_clause_end", ⟨[d3], [d3]⟩)
  , ("kitten_max_vars", ⟨[sc], [sc]⟩)
  , ("kitten_add_ticks", ⟨[kd, sc], []⟩)
  , ("kitten_watch_clause", ⟨[kd, sc, sc, sc], []⟩)
  , ("kitten_record_inconsistent_cid", ⟨[kd, sc], [sc]⟩)
  , ("kitten_assign", ⟨[kd, sc, sc], []⟩)
  , ("kitten_propagate", ⟨[kd], [sc]⟩)
  , ("kitten_analyze", ⟨[kd, sc], [sc]⟩)
  , ("kitten_compute_failing_cid", ⟨[kd, sc], [sc]⟩)
  , ("kitten_analyze_clause", ⟨[kd, sc, sc], []⟩)
  , ("kitten_move_to_front", ⟨[kd, sc], []⟩)
  , ("kitten_backtrack", ⟨[kd, sc], []⟩)
  , ("kitten_init", ⟨[kh, sc], []⟩)
  , ("kitten_add_clause", ⟨[kh, d3, sc], [sc]⟩)
  , ("kitten_solve", ⟨[kh, sc], [sc]⟩)
  , ("cec_rd32", ⟨[.ptr 0 .unbnd], [sc]⟩)
  , ("cec_rd32", ⟨[.ptr 1 .unbnd], [sc]⟩)
  , ("cec_rd32_at", ⟨[p0, p0], [sc, sc]⟩)
  , ("cec_next_u32", ⟨[cx], [sc, sc]⟩)
  , ("cec_hint_u32", ⟨[cx], [sc, sc]⟩)
  , ("cec_subst_lit", ⟨[d3, sc], [sc]⟩)
  , ("cec_read_cone", ⟨[cx, sc], [sc]⟩)
  , ("cec_mk_and", ⟨[cx, sc, sc], [sc]⟩)
  , ("cec_aig_xor", ⟨[cx, sc, sc], [sc]⟩)
  , ("cec_aig_or", ⟨[cx, sc, sc], [sc]⟩)
  , ("cec_strash_step", ⟨[cx, sc], [sc]⟩)
  , ("cec_map_local", ⟨[cx, sc, sc], [sc, sc]⟩)
  , ("cec_clear_local", ⟨[cx, sc], []⟩)
  , ("cec_assign_cone_vars", ⟨[cx, sc, sc, sc], [sc, sc]⟩)
  , ("cec_init_kitten", ⟨[cx], [sc]⟩)
  , ("cec_fill_gate_lits", ⟨[d3, d3, sc, d3], []⟩)
  , ("cec_cone_refute_kitten", ⟨[cx, sc, sc, sc, sc, sc], [sc]⟩)
  , ("cec_cone_dimacs_bytes", ⟨[cx, sc, sc, sc, sc], [sc]⟩)
  , ("cec_write_cone_dimacs", ⟨[cx, sc, sc, sc, sc], [sc]⟩)
  , ("cec_cone_refute_kissat", ⟨[cx, sc, sc, sc, sc], [sc]⟩)
  , ("cec_cone_refute", ⟨[cx, sc, sc, sc, sc], [sc]⟩)
  , ("cec_check_equiv_sat", ⟨[cx, sc, sc, sc, sc], [sc]⟩)
  , ("cec_fold_miter_xor", ⟨[cx], [sc]⟩)
  , ("cec_check_output_sat", ⟨[cx, sc], [sc]⟩)
  , ("cec_sim_cut_word", ⟨[sc, sc], [sc]⟩)
  , ("cec_sim_map_cut_cone", ⟨[cx, sc, sc], [sc, sc]⟩)
  , ("cec_sim_chunk", ⟨[cx, sc, sc, sc, sc, sc], [sc]⟩)
  , ("cec_check_equiv_sim", ⟨[cx, sc, sc, sc, sc, sc], [sc]⟩)
  , ("cec_compute_layout", ⟨[cx], [sc]⟩)
  , ("cec_init_tables", ⟨[cx], []⟩)
  , ("cec_parse_gates", ⟨[cx], [sc]⟩)
  , ("cec_parse_outs", ⟨[cx], [sc]⟩)
  , ("cec_parse_problem", ⟨[cx], [sc]⟩)
  , ("cec_eval_orig_cex", ⟨[cx, sc, .ptr 1 .unbnd], [sc]⟩)
  , ("cec_check_cex_pi", ⟨[cx, sc], [sc]⟩)
  , ("cec_exec_hint_op", ⟨[cx], [sc]⟩)
  , ("cec_check_empty_hints", ⟨[cx], [sc]⟩)
  , ("cec_run_ctx", ⟨[cx], [sc]⟩) ] ++
  (if withHints then
    [ ("cec_rd32_at", ⟨[.ptr 1 (.bnd 0), .ptr 1 (.bnd 0)], [sc, sc]⟩) ]
   else [])

def zsCecHints : Sym → ZSBlockHints
  | "bv_write_dec" => Trie.empty.insert 0 [.scal .any, .ptr 3 .unbnd]
  | "bv_write_lit" => Trie.empty.insert 0 [.ptr 3 .unbnd]
  | "cec_write_cone_dimacs" => Trie.empty.insert 1 [.ptr 3 .unbnd, .scal .any]
  | _ => .empty

def zsCecInitFns : List Fn :=
  cecCoreFns.filter fun f =>
    f.name ∈ ["cec_compute_layout", "cec_init_tables", "cec_parse_gates",
              "cec_parse_outs", "cec_parse_problem"]

def zsCecBb7Fns : List Fn :=
  bbCoreModule.fns.filter fun f =>
    f.name ∈ ["bv_hash_pair", "bv_dec_len", "bv_lit_bytes", "bv_write_dec",
              "bv_write_lit", "bv_write_dimacs_hdr", "bv_write_clause_end"]

def zsCecRunCoreFns : List Fn :=
  cecCoreFns.filter fun f =>
    f.name ∉ ["cec_next_u32", "cec_hint_u32", "cec_check_cex_pi",
              "cec_init_kitten", "cec_cone_refute_kissat",
              "cec_init_ctx", "cec_check_bytes",
              "cec_compute_layout", "cec_init_tables", "cec_parse_gates",
              "cec_parse_outs", "cec_parse_problem"]

def zsCecInitCheckedFns : List Fn :=
  cecCoreFns.filter fun f =>
    f.name ∈ ["cec_rd32", "cec_rd32_at",
              "cec_compute_layout", "cec_init_tables", "cec_parse_gates",
              "cec_parse_outs", "cec_parse_problem"]

/-! ## 3. Sharded `t_kernel_rfl` Certificates -/

theorem zs_cec_init_checked (wh : Bool) :
    zsFnsRelocChecked (zsCecInitCfg wh) (zsCecSigs wh) zsCecHints zsCecInitCheckedFns = true := by
  cases wh <;> t_kernel_rfl

theorem zs_cec_bb7_checked (mode : ZSCecMode) (wh : Bool) :
    zsFnsRelocChecked (zsCecRunCfg mode wh) (zsCecSigs wh) zsCecHints zsCecBb7Fns = true := by
  cases mode <;> cases wh <;> t_kernel_rfl

theorem zs_cec_kitten14_checked (wh : Bool) :
    zsFnsRelocChecked (zsCecRunCfg .withKitten wh) (zsCecSigs wh) zsCecHints Kitten.fns = true := by
  cases wh <;> t_kernel_rfl

theorem zs_cec_run_core_checked (mode : ZSCecMode) (wh : Bool) :
    zsFnsRelocChecked (zsCecRunCfg mode wh) (zsCecSigs wh) zsCecHints zsCecRunCoreFns = true := by
  cases mode <;> cases wh <;> t_kernel_rfl

end

#assert_std3 ZSCecMode
#assert_std3 zsShiftCellReg
#assert_std3 zsShiftCellRegOpt
#assert_std3 zsMapTrie
#assert_std3 zsMapTrie_find?
#assert_std3 zsCecKissatHdrDesc
#assert_std3 zsCecInitCtxDesc
#assert_std3 zsCecInitCfg
#assert_std3 zsCecRunCtxDesc
#assert_std3 zsCecRunCfg
#assert_std3 zsCecCxPtr
#assert_std3 zsCecScal
#assert_std3 zsCecSigs
#assert_std3 zsCecHints
#assert_std3 zsCecInitFns
#assert_std3 zsCecBb7Fns
#assert_std3 zsCecRunCoreFns
#assert_std3 zsCecInitCheckedFns
#assert_std3 zs_cec_init_checked
#assert_std3 zs_cec_bb7_checked
#assert_std3 zs_cec_kitten14_checked
#assert_std3 zs_cec_run_core_checked

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCecCfg
