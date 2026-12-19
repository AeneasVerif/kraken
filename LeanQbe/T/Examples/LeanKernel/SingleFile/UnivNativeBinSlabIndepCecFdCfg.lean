/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepAnyFuel
public import LeanQbe.T.Examples.Cec.FrontDoor.Src.Module
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Zero-Slack CEC Front-Door Reducer Configs & `t_kernel_rfl` Certificates
(`SingleFile/UnivNativeBinSlabIndepCecFdCfg`)

Strictly arch-free (`0` ISA imports, `<= std3`, `#assert_std3`, `0` `sorry`, `0` `maxHeartbeats`,
`0` `Cec.FrontDoor.Spec.*` / `Cec.FrontDoor.Proofs.*` imports):
- 4-region zero-slack 8B-aligned configs (`R0 = pack`, `R1 = CecPairDesc (64B)`,
  `R2 = iw_buf ([iw_ptr, ctx_addr))`, `R3 = FdCtx (200B)`):
  - `zsFdInitCfg` (`noOptPtrOff = true`, `FdCtx` slots `11..16` scalar `0#64` before
    `fd_setup_layout`): certifies `fd_rd32`, `fd_pch`, `fd_pnum`, `fd_parse_aig_hdr`,
    `fd_scan_rmap`.
  - `zsFdRunCfg` (`noOptPtrOff = true`, `FdCtx` slots `11..16 = .ptr 2 false` after
    `fd_setup_layout`): certifies all `16 / 19` reducer functions (leaving only `fd_setup_layout`,
    `fd_init_ctx`, and `cec_build_aiger_step_miter`).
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
    throwError "UnivNativeBinSlabIndepCecFdCfg leaked arch imports: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCecFdCfg

open LeanQbe.T
open LeanQbe.T.Examples.Cec.FrontDoor.Src.Module
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCheck

@[expose] public section

/-! ## 1. 4-Region `CecPairDesc` (`64` B) & `FdCtx` (`200` B) Configs -/

def zsFdDescStruct : ZSStructDesc :=
  { size := 64
    ptrCells := ((((Trie.empty
      |>.insert 0 (.ptr 0 false))
      |>.insert 2 (.ptr 0 false))
      |>.insert 4 (.ptr 0 false))
      |>.insert 6 (.ptr 2 false)) }

/-- Init-phase `FdCtx` (`200` B): slots `0, 3, 6` point into `pack` (`R0`), slot `8` (`work_ptr`)
points into `iw_buf` (`R2`), and slots `11..16` are uninitialized scalar zeroes prior to
`fd_setup_layout`. -/
def zsFdInitCtxStruct : ZSStructDesc :=
  { size := 200
    ptrCells := ((((Trie.empty
      |>.insert 0 (.ptr 0 false))
      |>.insert 3 (.ptr 0 false))
      |>.insert 6 (.ptr 0 false))
      |>.insert 8 (.ptr 2 false)) }

/-- Post-`fd_setup_layout` `FdCtx` (`200` B): slots `11..16` (`pi_val..out1`) are `.ptr 2 false`. -/
def zsFdRunCtxStruct : ZSStructDesc :=
  { size := 200
    ptrCells := ((((((((((Trie.empty
      |>.insert 0 (.ptr 0 false))
      |>.insert 3 (.ptr 0 false))
      |>.insert 6 (.ptr 0 false))
      |>.insert 8 (.ptr 2 false))
      |>.insert 11 (.ptr 2 false))
      |>.insert 12 (.ptr 2 false))
      |>.insert 13 (.ptr 2 false))
      |>.insert 14 (.ptr 2 false))
      |>.insert 15 (.ptr 2 false))
      |>.insert 16 (.ptr 2 false)) }

def zsFdInitCfg : ZSCfg :=
  { regions :=
      [ { align8 := false, struct? := none }
      , { align8 := true, struct? := some zsFdDescStruct }
      , { align8 := true, struct? := none }
      , { align8 := true, struct? := some zsFdInitCtxStruct } ] }

def zsFdRunCfg : ZSCfg :=
  { regions :=
      [ { align8 := false, struct? := none }
      , { align8 := true, struct? := some zsFdDescStruct }
      , { align8 := true, struct? := none }
      , { align8 := true, struct? := some zsFdRunCtxStruct } ] }

/-! ## 2. Signature Table, Block Hints & Sharded `t_kernel_rfl` Certificates -/

abbrev zsFdDescPtr : ZSRKind := .hdr 1 0 0 0
abbrev zsFdCtxPtr : ZSRKind := .hdr 3 0 0 0
abbrev zsFdScal : ZSRKind := .scal .any

def zsFdSigs : ZSSigTable :=
  let sc := ZSRKind.scal .any
  let p0 := ZSRKind.ptr 0 .unbnd
  let p2 := ZSRKind.ptr 2 .unbnd
  let d1 := ZSRKind.hdr 1 0 0 0
  let c3 := ZSRKind.hdr 3 0 0 0
  [ ("fd_rd32", ⟨[p0], [sc]⟩)
  , ("fd_wr32", ⟨[p2, sc], []⟩)
  , ("fd_rd32_at", ⟨[p0, sc, sc], [sc, sc]⟩)
  , ("fd_pch", ⟨[p0, sc, sc, sc], [sc, sc]⟩)
  , ("fd_pnum", ⟨[p0, sc, sc], [sc, sc, sc]⟩)
  , ("fd_pvarint", ⟨[p0, sc, sc], [sc, sc, sc]⟩)
  , ("fd_parse_aig_hdr", ⟨[c3, sc], [sc]⟩)
  , ("fd_remap_gold_lit", ⟨[c3, sc], [sc]⟩)
  , ("fd_remap_impl_lit", ⟨[c3, sc], [sc]⟩)
  , ("fd_parse_latches", ⟨[c3, sc], [sc]⟩)
  , ("fd_parse_outs", ⟨[c3, sc], [sc]⟩)
  , ("fd_emit_ands", ⟨[c3, sc], [sc]⟩)
  , ("fd_scan_rmap", ⟨[c3], [sc]⟩)
  , ("fd_setup_layout", ⟨[c3], [sc]⟩)
  , ("fd_fill_tables", ⟨[c3], []⟩)
  , ("fd_emit_po_pairs", ⟨[c3], []⟩)
  , ("fd_emit_latch_pairs", ⟨[c3], []⟩)
  , ("fd_init_ctx", ⟨[d1], [.optHdr 3 0]⟩)
  , ("cec_build_aiger_step_miter", ⟨[d1], [sc]⟩) ]

def zsFdHints : Sym → ZSBlockHints
  | "fd_parse_aig_hdr" => Trie.empty.insert 0 [.ptr 0 .unbnd]
  | "fd_parse_latches" => (Trie.empty.insert 0 [.ptr 0 .unbnd]).insert 6 [.ptr 2 .unbnd]
  | "fd_parse_outs" => (Trie.empty.insert 0 [.ptr 0 .unbnd]).insert 5 [.ptr 2 .unbnd]
  | "fd_emit_ands" => Trie.empty.insert 0 [.ptr 0 .unbnd]
  | _ => .empty

def zsFdInitCheckedFns : List Fn :=
  cecFrontDoorReducerFns.filter fun f =>
    f.name ∈ ["fd_rd32", "fd_pch", "fd_pnum", "fd_parse_aig_hdr", "fd_scan_rmap"]

def zsFdRunCheckedFns : List Fn :=
  cecFrontDoorReducerFns.filter fun f =>
    f.name ∉ ["fd_setup_layout", "fd_init_ctx", "cec_build_aiger_step_miter"]

theorem zs_fd_init_checked :
    zsFnsRelocChecked zsFdInitCfg zsFdSigs zsFdHints zsFdInitCheckedFns = true := by
  t_kernel_rfl

theorem zs_fd_run_checked :
    zsFnsRelocChecked zsFdRunCfg zsFdSigs zsFdHints zsFdRunCheckedFns = true := by
  t_kernel_rfl

end

#assert_std3 zsFdDescStruct
#assert_std3 zsFdInitCtxStruct
#assert_std3 zsFdRunCtxStruct
#assert_std3 zsFdInitCfg
#assert_std3 zsFdRunCfg
#assert_std3 zsFdDescPtr
#assert_std3 zsFdCtxPtr
#assert_std3 zsFdScal
#assert_std3 zsFdSigs
#assert_std3 zsFdHints
#assert_std3 zsFdInitCheckedFns
#assert_std3 zsFdRunCheckedFns
#assert_std3 zs_fd_init_checked
#assert_std3 zs_fd_run_checked

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCecFdCfg
