/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.IL
import LeanQbe.T.Module
import LeanQbe.T.FlatInterp
import LeanQbe.T.PrintC
import LeanQbe.T.Logic.Mem
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.FastInterp.Compile
import LeanQbe.T.FastInterp.SlotAlloc
import LeanQbe.T.FastInterp.Fuse
import LeanQbe.T.FastInterp.Descr
import LeanQbe.T.FastInterp.Mem
import LeanQbe.T.FastInterp.MemLemmas
import LeanQbe.T.FastInterp.VM
import LeanQbe.T.FastInterp.VMLemmas
import LeanQbe.T.FastInterp.Pack64
import LeanQbe.T.FastInterp.Pack64VM
import LeanQbe.T.FastInterp.Pack64Lemmas
import LeanQbe.T.FastInterp.RB64
import LeanQbe.T.Examples.LeanKernelPrep.Runtime
import LeanQbe.T.Examples.LeanKernelPrep.Ast
import LeanQbe.T.Examples.LeanKernelPrep.Spec
import LeanQbe.T.Examples.LeanKernelPrep.TypeChecker
import LeanQbe.T.Examples.LeanKernelPrep.Proofs
import LeanQbeTest.T.Common.StrUtil
meta import Lean
meta import LeanQbe.T.Module
meta import LeanQbe.T.FlatInterp
meta import LeanQbe.T.PrintC
meta import LeanQbe.T.Logic.Mem
meta import LeanQbe.T.Logic.Bytes
meta import LeanQbe.T.Logic.MemLemmas
meta import LeanQbe.T.FastInterp.Compile
meta import LeanQbe.T.FastInterp.SlotAlloc
meta import LeanQbe.T.FastInterp.Fuse
meta import LeanQbe.T.FastInterp.Descr
meta import LeanQbe.T.FastInterp.Mem
meta import LeanQbe.T.FastInterp.MemLemmas
meta import LeanQbe.T.FastInterp.VM
meta import LeanQbe.T.FastInterp.VMLemmas
meta import LeanQbe.T.FastInterp.Pack64
meta import LeanQbe.T.FastInterp.Pack64VM
meta import LeanQbe.T.FastInterp.Pack64Lemmas
meta import LeanQbe.T.FastInterp.RB64
meta import LeanQbe.T.Examples.LeanKernelPrep.Runtime
meta import LeanQbe.T.Examples.LeanKernelPrep.Ast
meta import LeanQbe.T.Examples.LeanKernelPrep.Spec
meta import LeanQbe.T.Examples.LeanKernelPrep.TypeChecker
meta import LeanQbeTest.T.Common.StrUtil
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Mutually-Recursive C0++ Miniature Lean 4 Kernel Parity & Audit Suite (`LeanKernelPrepTest`)

Strictly arch-free leaf test (`0` `public import`, `0` X64/Arm64 imports) verifying
`Examples/LeanKernelPrep/{Runtime,Ast,Spec,TypeChecker}`:
1. Architecture-isolation guard (`0` `Kraken.X64`, `Kraken.AArch64`, `LeanQbe.T.Amd64`,
   `LeanQbe.T.Arm64` imports).
2. Rich concrete Lean 4 kernel fixture (`sampleConsts`, `sampleNodes`, `sampleLocals`) and
   `c0_record_bytes!`-verified LE byte codecs exercising ALL miniature kernel features:
   `Sort 0`/`Sort 1`, `Const` + `subst_levels`, delta-reduction (`CONST_KIND_DEF`), beta-reduction
   (`APP(LAM, arg)`), type-checked zeta-reduction (`LET`), `App`/`Forall`/`Lam` typing with
   `Level::imax` (`Prop` impredicativity + `Type` max) and verified `Forall` witness, `FVar`
   lookup via `LocalCtx`, structural congruence, proof irrelevance (`p1 == p2` at `Prop`), all
   error codes (`1..8`), and RAII `ScopedDiagnostics` restoration (`enabled == 7`) on both normal
   and error returns.
3. Multi-engine execution parity across `Spec`, `FlatInterp`, `FastInterp` (BOTH legacy
   `compile ≫ slotAlloc ≫ fuse ≫ packProg` AND `QbeToRB64.compileModule ≫ RB64.slotAlloc ≫
   Prog.toFI ≫ packProg` via `AVM.run`, `VM.runSafe`, `runPackedSafe`, plus `RB64.run`), and
   `PrintC` C99 compiled and executed under ASan + UBSan — plus `FastInterp` & `FlatInterp` parity
   on `rt_mod_module` (`lean_rt_slab_alloc_entry`) and `ast_mod_module` (`ast_subst_levels`,
   `ast_instantiate_bvar0`, `ast_abstract_fvar`, `ast_level_imax`).
4. Strict `<= std3` axiom audit via `AxiomAudit.checkAllowedAxioms`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.LeanKernelPrepTest

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FastInterp
open LeanQbe.T.Examples.LeanKernelPrep
open LeanQbeTest.T.Common.StrUtil (strContains)

/-! ## 0. Architecture-Isolation Guard (`0` X64 / Arm64 Imports) -/

#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "Kraken.AArch64" ||
      s.startsWith "LeanQbe.T.Amd64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "LeanKernelPrepTest leaked arch imports: {arch.toList}"

/-! ## 1. Little-Endian Byte Codecs & `c0_record_bytes!` Consistency -/

private def u8ToLE (x : BitVec 8) : List UInt8 :=
  [UInt8.ofNat x.toNat]

private def u16ToLE (x : BitVec 16) : List UInt8 :=
  (List.range 2).map fun i => UInt8.ofNat ((x.toNat >>> (8 * i)) &&& 0xFF)

private def u32ToLE (x : BitVec 32) : List UInt8 :=
  (List.range 4).map fun i => UInt8.ofNat ((x.toNat >>> (8 * i)) &&& 0xFF)

private def u64ToLE (x : BitVec 64) : List UInt8 :=
  (List.range 8).map fun i => UInt8.ofNat ((x.toNat >>> (8 * i)) &&& 0xFF)

private def leToU32 (bs : List UInt8) : BitVec 32 :=
  BitVec.ofNat 32 ((List.range 4).foldl (fun acc i => acc ||| ((bs.getD i 0).toNat <<< (8 * i))) 0)

private def leToU64 (bs : List UInt8) : BitVec 64 :=
  BitVec.ofNat 64 ((List.range 8).foldl (fun acc i => acc ||| ((bs.getD i 0).toNat <<< (8 * i))) 0)

private def diagEq (a b : Runtime.lean__Diagnostics) : Bool :=
  a.enabled == b.enabled && a.checks == b.checks && a.last_err == b.last_err

private def objHdrEq (a b : Runtime.lean__LeanObjHdr) : Bool :=
  a.m_rc == b.m_rc && a.m_cs_sz == b.m_cs_sz && a.m_other == b.m_other && a.m_tag == b.m_tag

private def encodeConstEntryBytes (c : Ast.lean__ConstEntry) : List UInt8 :=
  u32ToLE c.m_rc ++ u16ToLE c.m_cs_sz ++ u8ToLE c.m_other ++ u8ToLE c.m_tag ++
  u64ToLE c.name_raw ++ u64ToLE c.type_raw ++ u64ToLE c.val_raw

private def encodeExprNodeBytes (n : Ast.lean__ExprNode) : List UInt8 :=
  u32ToLE n.m_rc ++ u16ToLE n.m_cs_sz ++ u8ToLE n.m_other ++ u8ToLE n.m_tag ++
  u64ToLE n.a0 ++ u64ToLE n.a1 ++ u64ToLE n.a2

private def encodeLocalEntryBytes (l : Ast.lean__LocalEntry) : List UInt8 :=
  u64ToLE l.fvar_id ++ u64ToLE l.type_raw

private def encodeDiagBytes (d : Runtime.lean__Diagnostics) : List UInt8 :=
  u32ToLE d.enabled ++ u32ToLE d.checks ++ u64ToLE d.last_err

private def encodeEnvBytes (env : Ast.lean__Environment) : List UInt8 :=
  u64ToLE env.m_consts ++ u64ToLE env.m_num_consts ++
  u64ToLE env.m_nodes ++ u64ToLE env.m_num_nodes

private def encodeLocalCtxBytes (lctx : Ast.lean__LocalCtx) : List UInt8 :=
  u64ToLE lctx.m_entries ++ u64ToLE lctx.m_len

private def encodeSlabArenaBytes (a : Runtime.lean__SlabArena) : List UInt8 :=
  u64ToLE a.base ++ u64ToLE a.cur ++ u64ToLE a.lim

private def readDiagFromMem (m : Mem 64) (off : Nat) : Runtime.lean__Diagnostics :=
  let bs := (List.range 16).map fun i => (m.get? (BitVec.ofNat 64 (off + i))).getD 0
  { enabled := leToU32 (bs.take 4)
    checks := leToU32 ((bs.drop 4).take 4)
    last_err := leToU64 (bs.drop 8) }

private def readDiagFromBA (ba : ByteArray) (off : Nat) : Runtime.lean__Diagnostics :=
  let bs := (List.range 16).map fun i => if h : off + i < ba.size then ba[off + i] else 0
  { enabled := leToU32 (bs.take 4)
    checks := leToU32 ((bs.drop 4).take 4)
    last_err := leToU64 (bs.drop 8) }

private def readArenaFromBA (ba : ByteArray) (off : Nat) : Runtime.lean__SlabArena :=
  let bs := (List.range 24).map fun i => if h : off + i < ba.size then ba[off + i] else 0
  { base := leToU64 (bs.take 8)
    cur := leToU64 ((bs.drop 8).take 8)
    lim := leToU64 (bs.drop 16) }

private def readObjHdrFromBA (ba : ByteArray) (off : Nat) : Runtime.lean__LeanObjHdr :=
  let bs := (List.range 8).map fun i => if h : off + i < ba.size then ba[off + i] else 0
  { m_rc := leToU32 (bs.take 4)
    m_cs_sz := BitVec.ofNat 16 ((bs.getD 4 0).toNat ||| ((bs.getD 5 0).toNat <<< 8))
    m_other := BitVec.ofNat 8 (bs.getD 6 0).toNat
    m_tag := BitVec.ofNat 8 (bs.getD 7 0).toNat }

/-! ## 2. Concrete Lean 4 Kernel Fixture (`sampleConsts`, `sampleNodes`, `sampleLocals`) -/

private def lvlZero : BitVec 64 := 0#64
private def lvlNat1 : BitVec 64 := 0x100#64
private def lvlNat2 : BitVec 64 := 0x200#64
private def lvlNat3 : BitVec 64 := 0x300#64
private def lvlParam0 : BitVec 64 := 1#64
private def lvlParam0Plus1 : BitVec 64 := 0x101#64

private def exprProp : BitVec 64 := Ast.mkSort lvlZero
private def exprType0 : BitVec 64 := Ast.mkSort lvlNat1
private def exprType1 : BitVec 64 := Ast.mkSort lvlNat2
private def exprSortU : BitVec 64 := Ast.mkSort lvlParam0
private def exprSortUPlus1 : BitVec 64 := Ast.mkSort lvlParam0Plus1

private def exprBVar0 : BitVec 64 := Ast.mkBVar 0#64
private def exprFVar1 : BitVec 64 := Ast.mkFVar 1#64
private def exprFVarUnknown : BitVec 64 := Ast.mkFVar 99#64
private def exprMVar1 : BitVec 64 := Ast.mkMVar 1#64

-- Constant names
private def nameNat : BitVec 64 := 1#64
private def nameZero : BitVec 64 := 2#64
private def nameIdNat : BitVec 64 := 3#64
private def nameAliasNat : BitVec 64 := 4#64
private def namePolySort : BitVec 64 := 5#64
private def namePropP : BitVec 64 := 6#64
private def nameProof1 : BitVec 64 := 7#64
private def nameProof2 : BitVec 64 := 8#64
private def nameAliasPropP : BitVec 64 := 9#64
private def nameProof3 : BitVec 64 := 10#64
private def nameConstZeroFn : BitVec 64 := 11#64
private def nameCongFn : BitVec 64 := 12#64

-- Arena ExprNode handles (`(idx + 1) <<< 3`)
private def nodeNat : BitVec 64 := Ast.mkNode 0
private def nodeZero : BitVec 64 := Ast.mkNode 1
private def nodePiNatToNat : BitVec 64 := Ast.mkNode 2
private def nodeLamBVarId : BitVec 64 := Ast.mkNode 3
private def nodeIdNat : BitVec 64 := Ast.mkNode 4
private def nodeAppIdZero : BitVec 64 := Ast.mkNode 5
private def nodeLamConstZero : BitVec 64 := Ast.mkNode 6
private def nodeAppLamZero : BitVec 64 := Ast.mkNode 7
private def nodeAliasNat : BitVec 64 := Ast.mkNode 8
private def nodeLetValid : BitVec 64 := Ast.mkNode 9
private def nodePolySort1 : BitVec 64 := Ast.mkNode 10
private def nodePolySort0 : BitVec 64 := Ast.mkNode 11
private def nodePropP : BitVec 64 := Ast.mkNode 12
private def nodeProof1 : BitVec 64 := Ast.mkNode 13
private def nodeProof2 : BitVec 64 := Ast.mkNode 14
private def nodeAliasPropP : BitVec 64 := Ast.mkNode 15
private def nodeProof3 : BitVec 64 := Ast.mkNode 16
private def nodeForallImpred : BitVec 64 := Ast.mkNode 17
private def nodeForallMax : BitVec 64 := Ast.mkNode 18
private def nodeAppFVar : BitVec 64 := Ast.mkNode 19
private def nodeUnknownConst : BitVec 64 := Ast.mkNode 20
private def nodeTypeMismatchApp : BitVec 64 := Ast.mkNode 21
private def nodeTypeMismatchLet : BitVec 64 := Ast.mkNode 22
private def nodeAppFnExpected : BitVec 64 := Ast.mkNode 23
private def nodeSortExpectedForall : BitVec 64 := Ast.mkNode 24
private def nodeLamMismatch : BitVec 64 := Ast.mkNode 25
private def nodeCongFn : BitVec 64 := Ast.mkNode 26
private def nodeAppCongL : BitVec 64 := Ast.mkNode 27
private def nodeAppCongR : BitVec 64 := Ast.mkNode 28

private def mkConstEntry (kind : BitVec 8) (nameRaw typeRaw valRaw : BitVec 64) :
    Ast.lean__ConstEntry :=
  { m_rc := 0#32
    m_cs_sz := 32#16
    m_other := 3#8
    m_tag := kind
    name_raw := nameRaw
    type_raw := typeRaw
    val_raw := valRaw }

private def mkExprNode (tag : BitVec 8) (a0 a1 a2 : BitVec 64 := 0#64) :
    Ast.lean__ExprNode :=
  { m_rc := 0#32
    m_cs_sz := 32#16
    m_other := 3#8
    m_tag := tag
    a0 := a0
    a1 := a1
    a2 := a2 }

private def sampleConsts : List Ast.lean__ConstEntry := [
  mkConstEntry 0#8 nameNat exprType0 0#64,                -- 0: Nat : Type 0 (AXIOM)
  mkConstEntry 0#8 nameZero nodeNat 0#64,                 -- 1: Nat.zero : Nat (AXIOM)
  mkConstEntry 1#8 nameIdNat nodePiNatToNat nodeLamBVarId,-- 2: idNat : Nat -> Nat (DEF)
  mkConstEntry 1#8 nameAliasNat exprType0 nodeNat,        -- 3: AliasNat : Type 0 := Nat (DEF)
  mkConstEntry 1#8 namePolySort exprSortUPlus1 exprSortU, -- 4: PolySort.{u} : Sort (u+1) := Sort u
  mkConstEntry 0#8 namePropP exprProp 0#64,               -- 5: P : Prop (AXIOM)
  mkConstEntry 2#8 nameProof1 nodePropP 0#64,             -- 6: p1 : P (THM)
  mkConstEntry 2#8 nameProof2 nodePropP 0#64,             -- 7: p2 : P (THM)
  mkConstEntry 1#8 nameAliasPropP exprProp nodePropP,     -- 8: AliasP : Prop := P (DEF)
  mkConstEntry 2#8 nameProof3 nodeAliasPropP 0#64,        -- 9: p3 : AliasP (THM)
  mkConstEntry 1#8 nameConstZeroFn nodePiNatToNat nodeLamConstZero, -- 10: constZero : Nat -> Nat
  mkConstEntry 0#8 nameCongFn nodePiNatToNat 0#64         -- 11: congFn : Nat -> Nat (AXIOM)
]

private def sampleNodes : List Ast.lean__ExprNode := [
  mkExprNode 4#8 nameNat lvlZero,                         -- 0: nodeNat
  mkExprNode 4#8 nameZero lvlZero,                        -- 1: nodeZero
  mkExprNode 7#8 nodeNat nodeNat,                         -- 2: nodePiNatToNat (Nat -> Nat)
  mkExprNode 6#8 nodeNat exprBVar0 nodePiNatToNat,        -- 3: nodeLamBVarId (fun _ : Nat => #0)
  mkExprNode 4#8 nameIdNat lvlZero,                       -- 4: nodeIdNat
  mkExprNode 5#8 nodeIdNat nodeZero,                      -- 5: nodeAppIdZero
  mkExprNode 6#8 nodeNat nodeZero nodePiNatToNat,         -- 6: nodeLamConstZero
  mkExprNode 5#8 nodeLamConstZero nodeZero,               -- 7: nodeAppLamZero
  mkExprNode 4#8 nameAliasNat lvlZero,                    -- 8: nodeAliasNat
  mkExprNode 8#8 nodeAliasNat nodeZero exprBVar0,         -- 9: nodeLetValid
  mkExprNode 4#8 namePolySort lvlNat1,                    -- 10: nodePolySort1
  mkExprNode 4#8 namePolySort lvlZero,                    -- 11: nodePolySort0
  mkExprNode 4#8 namePropP lvlZero,                       -- 12: nodePropP
  mkExprNode 4#8 nameProof1 lvlZero,                      -- 13: nodeProof1
  mkExprNode 4#8 nameProof2 lvlZero,                      -- 14: nodeProof2
  mkExprNode 4#8 nameAliasPropP lvlZero,                  -- 15: nodeAliasPropP
  mkExprNode 4#8 nameProof3 lvlZero,                      -- 16: nodeProof3
  mkExprNode 7#8 exprType0 nodePropP,                     -- 17: nodeForallImpred (Type 0 -> P : Prop)
  mkExprNode 7#8 nodeNat exprType0,                       -- 18: nodeForallMax (Nat -> Type 0 : Type 1)
  mkExprNode 5#8 nodeIdNat exprFVar1,                     -- 19: nodeAppFVar
  mkExprNode 4#8 999#64 lvlZero,                          -- 20: nodeUnknownConst
  mkExprNode 5#8 nodeIdNat nodeProof1,                    -- 21: nodeTypeMismatchApp
  mkExprNode 8#8 nodeNat nodeProof1 exprBVar0,            -- 22: nodeTypeMismatchLet
  mkExprNode 5#8 nodeZero nodeZero,                       -- 23: nodeAppFnExpected
  mkExprNode 7#8 nodeZero nodeNat,                        -- 24: nodeSortExpectedForall
  mkExprNode 6#8 nodePropP nodeZero nodePiNatToNat,       -- 25: nodeLamMismatch
  mkExprNode 4#8 nameCongFn lvlZero,                      -- 26: nodeCongFn
  mkExprNode 5#8 nodeCongFn nodeAppIdZero,                -- 27: nodeAppCongL
  mkExprNode 5#8 nodeCongFn nodeZero                      -- 28: nodeAppCongR
]

private def sampleLocals : List Ast.lean__LocalEntry := [
  { fvar_id := 1#64, type_raw := nodeNat },
  { fvar_id := 2#64, type_raw := nodePropP }
]

private def initEnabled : BitVec 32 := 7#32

private def testInitDiag : Runtime.lean__Diagnostics :=
  { enabled := initEnabled, checks := 10#32, last_err := 0#64 }

-- Verify manual LE byte encoders match `c0_record_bytes!` `.toBytes` bit-for-bit (kernel-checked!)
example : sampleConsts.all (fun c => encodeConstEntryBytes c == c.toBytes && c.toBytes.length == 32) = true := by decide
example : sampleNodes.all (fun n => encodeExprNodeBytes n == n.toBytes && n.toBytes.length == 32) = true := by decide
example : sampleLocals.all (fun l => encodeLocalEntryBytes l == l.toBytes && l.toBytes.length == 16) = true := by decide
example : (encodeDiagBytes testInitDiag == testInitDiag.toBytes && testInitDiag.toBytes.length == 16) = true := by decide

/-! ## 3. Scenario Suite & Pure `Spec` Reference Assertions -/

private structure DeclCase where
  label : String
  declName : BitVec 64
  exprRaw : BitVec 64
  fuel : Nat

private structure DefEqCase where
  label : String
  aRaw : BitVec 64
  bRaw : BitVec 64
  fuel : Nat

private structure NativeCase where
  label : String
  declName : BitVec 16
  fuel : BitVec 8
  initEn : BitVec 8
  exprRaw : BitVec 32

private def declCases : List DeclCase := [
  { label := "sort0_prop_ok",          declName := 100#64, exprRaw := exprProp,               fuel := 20 },
  { label := "sort1_type0_ok",         declName := 101#64, exprRaw := exprType0,              fuel := 20 },
  { label := "const_polysort1_ok",     declName := 102#64, exprRaw := nodePolySort1,          fuel := 20 },
  { label := "app_id_zero_ok",         declName := 103#64, exprRaw := nodeAppIdZero,          fuel := 20 },
  { label := "app_lam_zero_ok",        declName := 104#64, exprRaw := nodeAppLamZero,         fuel := 20 },
  { label := "let_zeta_delta_ok",      declName := 105#64, exprRaw := nodeLetValid,           fuel := 20 },
  { label := "forall_imax_impred_ok",  declName := 106#64, exprRaw := nodeForallImpred,       fuel := 20 },
  { label := "forall_imax_max_ok",     declName := 107#64, exprRaw := nodeForallMax,          fuel := 20 },
  { label := "forall_nat_nat_ok",      declName := 108#64, exprRaw := nodePiNatToNat,         fuel := 20 },
  { label := "lam_const_zero_ok",      declName := 109#64, exprRaw := nodeLamConstZero,       fuel := 20 },
  { label := "app_fvar_lctx_ok",       declName := 110#64, exprRaw := nodeAppFVar,            fuel := 20 },
  { label := "err_unknown_const_1",    declName := 111#64, exprRaw := nodeUnknownConst,       fuel := 20 },
  { label := "err_already_declared_2", declName := nameNat,exprRaw := nodeZero,               fuel := 20 },
  { label := "err_has_metavars_3",     declName := 112#64, exprRaw := exprMVar1,              fuel := 20 },
  { label := "err_has_bvar_4",         declName := 113#64, exprRaw := exprBVar0,              fuel := 20 },
  { label := "err_unknown_fvar_4",     declName := 114#64, exprRaw := exprFVarUnknown,        fuel := 20 },
  { label := "err_type_mismatch_app_5",declName := 115#64, exprRaw := nodeTypeMismatchApp,    fuel := 20 },
  { label := "err_type_mismatch_let_5",declName := 116#64, exprRaw := nodeTypeMismatchLet,    fuel := 20 },
  { label := "err_type_mismatch_lam_5",declName := 117#64, exprRaw := nodeLamMismatch,        fuel := 20 },
  { label := "err_app_fn_expected_6",  declName := 118#64, exprRaw := nodeAppFnExpected,      fuel := 20 },
  { label := "err_sort_expected_7",    declName := 119#64, exprRaw := nodeSortExpectedForall, fuel := 20 },
  { label := "err_out_of_fuel_0_8",    declName := 120#64, exprRaw := exprProp,               fuel := 0 },
  { label := "err_out_of_fuel_2_8",    declName := 121#64, exprRaw := nodeAppCongL,           fuel := 2 }
]

private def defEqCases : List DefEqCase := [
  { label := "defeq_delta_alias_nat",    aRaw := nodeAliasNat,   bRaw := nodeNat,    fuel := 20 },
  { label := "defeq_delta_beta_id",      aRaw := nodeAppIdZero,  bRaw := nodeZero,   fuel := 20 },
  { label := "defeq_beta_lam",           aRaw := nodeAppLamZero, bRaw := nodeZero,   fuel := 20 },
  { label := "defeq_zeta_let",           aRaw := nodeLetValid,   bRaw := nodeZero,   fuel := 20 },
  { label := "defeq_polysort1",          aRaw := nodePolySort1,  bRaw := exprType0,  fuel := 20 },
  { label := "defeq_polysort0",          aRaw := nodePolySort0,  bRaw := exprProp,   fuel := 20 },
  { label := "defeq_proof_irrel_same",   aRaw := nodeProof1,     bRaw := nodeProof2, fuel := 20 },
  { label := "defeq_proof_irrel_alias",  aRaw := nodeProof1,     bRaw := nodeProof3, fuel := 20 },
  { label := "defeq_app_congr",          aRaw := nodeAppCongL,   bRaw := nodeAppCongR, fuel := 20 },
  { label := "defeq_fvar_refl",          aRaw := exprFVar1,      bRaw := exprFVar1,  fuel := 20 },
  { label := "defeq_fvar_ne_zero",       aRaw := exprFVar1,      bRaw := nodeZero,   fuel := 20 },
  { label := "defeq_zero_ne_nat",        aRaw := nodeZero,       bRaw := nodeNat,    fuel := 20 },
  { label := "defeq_err_mvar_3",         aRaw := exprMVar1,      bRaw := nodeZero,   fuel := 20 },
  { label := "defeq_err_unknown_const_1",aRaw := nodeUnknownConst, bRaw := nodeZero, fuel := 20 },
  { label := "defeq_err_out_of_fuel_8",  aRaw := nodeAppIdZero,  bRaw := nodeZero,   fuel := 0 }
]

private def nativeCases : List NativeCase := [
  { label := "native_sort0",            declName := 200#16, fuel := 20#8, initEn := 7#8, exprRaw := BitVec.setWidth 32 exprProp },
  { label := "native_app_id_zero",      declName := 201#16, fuel := 20#8, initEn := 7#8, exprRaw := BitVec.setWidth 32 nodeAppIdZero },
  { label := "native_let_zeta",         declName := 202#16, fuel := 20#8, initEn := 7#8, exprRaw := BitVec.setWidth 32 nodeLetValid },
  { label := "native_polysort1",        declName := 203#16, fuel := 20#8, initEn := 7#8, exprRaw := BitVec.setWidth 32 nodePolySort1 },
  { label := "native_forall_impred",    declName := 204#16, fuel := 20#8, initEn := 7#8, exprRaw := BitVec.setWidth 32 nodeForallImpred },
  { label := "native_lam_const_zero",   declName := 205#16, fuel := 20#8, initEn := 7#8, exprRaw := BitVec.setWidth 32 nodeLamConstZero },
  { label := "native_already_decl_2",   declName := 1#16,   fuel := 20#8, initEn := 7#8, exprRaw := BitVec.setWidth 32 nodeZero },
  { label := "native_type_mismatch_5",  declName := 206#16, fuel := 20#8, initEn := 7#8, exprRaw := BitVec.setWidth 32 nodeTypeMismatchApp },
  { label := "native_unknown_const_1",  declName := 207#16, fuel := 20#8, initEn := 7#8, exprRaw := BitVec.setWidth 32 nodeUnknownConst },
  { label := "native_out_of_fuel_8",    declName := 208#16, fuel := 0#8,  initEn := 7#8, exprRaw := BitVec.setWidth 32 exprProp }
]

private def errRet (code : Nat) : BitVec 64 :=
  0xFFFF000000000000#64 ||| BitVec.ofNat 64 code

-- Spot-check `Spec` semantics + RAII `enabled == 7#32` restoration on every feature and error code
#guard let res := Spec.checkDeclEntry sampleConsts sampleNodes sampleLocals 100#64 exprProp testInitDiag 20
  res.1 == exprType0 && diagEq res.2 { testInitDiag with checks := testInitDiag.checks + 3#32 }
#guard (Spec.checkDeclEntry sampleConsts sampleNodes sampleLocals 101#64 exprType0 testInitDiag 20).1 == exprType1
#guard (Spec.checkDeclEntry sampleConsts sampleNodes sampleLocals 102#64 nodePolySort1 testInitDiag 20).1 == exprType1
#guard (Spec.checkDeclEntry sampleConsts sampleNodes sampleLocals 103#64 nodeAppIdZero testInitDiag 20).1 == nodeNat
#guard (Spec.checkDeclEntry sampleConsts sampleNodes sampleLocals 105#64 nodeLetValid testInitDiag 20).1 == nodeNat
#guard (Spec.checkDeclEntry sampleConsts sampleNodes sampleLocals 106#64 nodeForallImpred testInitDiag 20).1 == exprProp
#guard (Spec.checkDeclEntry sampleConsts sampleNodes sampleLocals 107#64 nodeForallMax testInitDiag 20).1 == exprType1
#guard (Spec.checkDeclEntry sampleConsts sampleNodes sampleLocals 109#64 nodeLamConstZero testInitDiag 20).1 == nodePiNatToNat
#guard (Spec.checkDeclEntry sampleConsts sampleNodes sampleLocals 110#64 nodeAppFVar testInitDiag 20).1 == nodeNat
#guard (Spec.checkDeclEntry sampleConsts sampleNodes sampleLocals 111#64 nodeUnknownConst testInitDiag 20).1 == errRet 1
#guard (Spec.checkDeclEntry sampleConsts sampleNodes sampleLocals nameNat nodeZero testInitDiag 20).1 == errRet 2
#guard (Spec.checkDeclEntry sampleConsts sampleNodes sampleLocals 112#64 exprMVar1 testInitDiag 20).1 == errRet 3
#guard (Spec.checkDeclEntry sampleConsts sampleNodes sampleLocals 113#64 exprBVar0 testInitDiag 20).1 == errRet 4
#guard (Spec.checkDeclEntry sampleConsts sampleNodes sampleLocals 114#64 exprFVarUnknown testInitDiag 20).1 == errRet 4
#guard (Spec.checkDeclEntry sampleConsts sampleNodes sampleLocals 115#64 nodeTypeMismatchApp testInitDiag 20).1 == errRet 5
#guard (Spec.checkDeclEntry sampleConsts sampleNodes sampleLocals 116#64 nodeTypeMismatchLet testInitDiag 20).1 == errRet 5
#guard (Spec.checkDeclEntry sampleConsts sampleNodes sampleLocals 117#64 nodeLamMismatch testInitDiag 20).1 == errRet 5
#guard (Spec.checkDeclEntry sampleConsts sampleNodes sampleLocals 118#64 nodeAppFnExpected testInitDiag 20).1 == errRet 6
#guard (Spec.checkDeclEntry sampleConsts sampleNodes sampleLocals 119#64 nodeSortExpectedForall testInitDiag 20).1 == errRet 7
#guard (Spec.checkDeclEntry sampleConsts sampleNodes sampleLocals 120#64 exprProp testInitDiag 0).1 == errRet 8
#guard (Spec.checkDeclEntry sampleConsts sampleNodes sampleLocals 121#64 nodeAppCongL testInitDiag 2).1 == errRet 8

#guard (Spec.isDefEqEntry sampleConsts sampleNodes sampleLocals nodeAliasNat nodeNat testInitDiag 20).1 == 1#64
#guard (Spec.isDefEqEntry sampleConsts sampleNodes sampleLocals nodeAppIdZero nodeZero testInitDiag 20).1 == 1#64
#guard (Spec.isDefEqEntry sampleConsts sampleNodes sampleLocals nodeLetValid nodeZero testInitDiag 20).1 == 1#64
#guard (Spec.isDefEqEntry sampleConsts sampleNodes sampleLocals nodePolySort1 exprType0 testInitDiag 20).1 == 1#64
#guard (Spec.isDefEqEntry sampleConsts sampleNodes sampleLocals nodeProof1 nodeProof2 testInitDiag 20).1 == 1#64
#guard (Spec.isDefEqEntry sampleConsts sampleNodes sampleLocals nodeProof1 nodeProof3 testInitDiag 20).1 == 1#64
#guard (Spec.isDefEqEntry sampleConsts sampleNodes sampleLocals nodeAppCongL nodeAppCongR testInitDiag 20).1 == 1#64
#guard (Spec.isDefEqEntry sampleConsts sampleNodes sampleLocals nodeZero nodeNat testInitDiag 20).1 == 0#64

#guard declCases.all fun c =>
  (Spec.checkDeclEntry sampleConsts sampleNodes sampleLocals c.declName c.exprRaw testInitDiag c.fuel).2.enabled == initEnabled
#guard defEqCases.all fun c =>
  (Spec.isDefEqEntry sampleConsts sampleNodes sampleLocals c.aRaw c.bRaw testInitDiag c.fuel).2.enabled == initEnabled
#guard nativeCases.all fun c =>
  let req := Spec.packNativeReq c.declName c.fuel c.initEn c.exprRaw
  (Spec.checkNative sampleConsts sampleNodes req).2.enabled == BitVec.zeroExtend 32 c.initEn

/-! ## 4. Guest Memory Layouts & `FlatInterp` / `FastInterp` (`Legacy` + `RB64` + `Pack64`) Parity -/

private theorem memRefines_at0 (mem : ByteArray) (hsz : mem.size < USize.size) :
    MemRefines mem (mem.data.toList.At 0#64) := by
  have husz : USize.size ≤ 2 ^ 64 := USize.size_le
  have hlen : mem.data.toList.length = mem.size := Array.length_toList
  intro p b hget
  have hmem : p ∈ mem.data.toList.At 0#64 := by
    rw [ExtHashMap.get?_eq_getElem?] at hget
    exact (ExtHashMap.mem_iff_isSome_getElem?.mpr (by simp [hget]))
  obtain ⟨j, hj, rfl⟩ := (mem_At_iff mem.data.toList 0#64 p).mp hmem
  rw [get?_At_idx mem.data.toList 0#64 j (by omega) (by omega), List.getElem?_eq_getElem hj,
    Option.some.injEq] at hget
  have hp : (0#64 + BitVec.ofNat 64 j).toNat = j := by
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64)]
  refine ⟨by rw [hp]; omega, ?_⟩
  have heq : mem[(0#64 + BitVec.ofNat 64 j).toNat]'(by rw [hp]; omega) =
      mem.data.toList[j]'hj := by simp only [hp]; rfl
  exact heq.trans hget

-- Guest memory layout at base 0 for `check_decl_entry` / `is_def_eq_entry`:
--   [0  .. 32)  : `Environment`
--   [32 .. 48)  : `LocalCtx`
--   [48 .. 64)  : `Diagnostics`
--   [64 .. ...)  : `ConstEntry[]` followed by `ExprNode[]` followed by `LocalEntry[]`
private def buildTcMemBytes : List UInt8 :=
  let constsOff : Nat := 64
  let nodesOff : Nat := constsOff + 32 * sampleConsts.length
  let localsOff : Nat := nodesOff + 32 * sampleNodes.length
  let env : Ast.lean__Environment :=
    { m_consts := BitVec.ofNat 64 constsOff
      m_num_consts := BitVec.ofNat 64 sampleConsts.length
      m_nodes := BitVec.ofNat 64 nodesOff
      m_num_nodes := BitVec.ofNat 64 sampleNodes.length }
  let lctx : Ast.lean__LocalCtx :=
    { m_entries := BitVec.ofNat 64 localsOff
      m_len := BitVec.ofNat 64 sampleLocals.length }
  encodeEnvBytes env ++ encodeLocalCtxBytes lctx ++ encodeDiagBytes testInitDiag ++
    sampleConsts.flatMap encodeConstEntryBytes ++
    sampleNodes.flatMap encodeExprNodeBytes ++
    sampleLocals.flatMap encodeLocalEntryBytes

-- Guest memory layout at base 0 for `lean_kernel_check_native`:
--   [0 .. 32*|cs|)       : `ConstEntry[]`
--   [nodesOff .. +32*|n|): `ExprNode[]`
--   [workOff  .. +64)    : zeroed 64-byte `work` (`Environment` 32B | `LocalCtx` 16B | `Diagnostics` 16B)
private def buildNativeMemBytes : List UInt8 :=
  sampleConsts.flatMap encodeConstEntryBytes ++
  sampleNodes.flatMap encodeExprNodeBytes ++
  List.replicate 64 (0 : UInt8)

private def nativeConstsBytesLen : Nat := 32 * sampleConsts.length
private def nativeNodesOff : Nat := nativeConstsBytesLen
private def nativeNodesBytesLen : Nat := 32 * sampleNodes.length
private def nativeWorkOff : Nat := nativeNodesOff + nativeNodesBytesLen

private structure VerifiedFIProg where
  prog : Prog
  pp : PackedProg
  hwf : prog.wf = true
  hcl : progClosed prog = true
  hchk : checkPacked prog pp = true

private def mkLegacyFIProg? (M : Module) : Option VerifiedFIProg := do
  let p0 ← (FastInterp.compile M).toOption
  let p1 := FastInterp.slotAlloc p0
  let pf := FastInterp.fuse p1
  let pp := packProg pf
  if hwf : pf.wf = true then
    if hcl : progClosed pf = true then
      if hchk : checkPacked pf pp = true then
        some ⟨pf, pp, hwf, hcl, hchk⟩
      else none
    else none
  else none

private def mkRB64FIProg? (M : Module) : Option (RB64.Prog × VerifiedFIProg) := do
  let rb0 ← (QbeToRB64.compileModule M).toOption
  let rb1 := RB64.slotAlloc rb0
  let pf := rb1.toFI
  let pp := packProg pf
  if hwf : pf.wf = true then
    if hcl : progClosed pf = true then
      if hchk : checkPacked pf pp = true then
        some (rb1, ⟨pf, pp, hwf, hcl, hchk⟩)
      else none
    else none
  else none

private def runVerifiedFI (vp : VerifiedFIProg) (fnName : String) (args : List UInt64)
    (mem0 : ByteArray) (fuel : Nat := 100000) : Option (UInt64 × ByteArray) :=
  if hmem : mem0.size < USize.size then
    match hfind : vp.prog.findFn fnName with
    | none => none
    | some idx =>
      match hfn : vp.prog.fns[idx]? with
      | none => none
      | some fn =>
        if hargs : args.length ≤ fn.arity.toNat then
          let m0 := mem0.data.toList.At 0#64
          let a0 := AVM.init vp.prog fnName args m0
          match hrun : AVM.run vp.prog fuel a0 with
          | .done [retVal] _ =>
            have hcl' : vp.prog.closed = true :=
              (progClosed_eq_closed vp.prog).symm.trans vp.hcl
            have hrel : StateRel vp.prog a0 (initVMState fn args mem0) :=
              stateRel_of_init vp.hwf hcl' hfind hfn hargs hmem (memRefines_at0 mem0 hmem)
            have hs : VM.SafeHalts vp.prog (initVMState fn args mem0) :=
              (vm_refines vp.hwf hrel hrun).choose
            let s0 := initVMState fn args mem0
            let (rsPack, memPack) :=
              runPackedSafe vp.prog vp.pp vp.hchk s0.pc () s0.hi s0.mem s0.stk s0.retCount hs
            let (rsVm, memVm) :=
              VM.runSafe vp.prog s0.pc () s0.hi s0.mem s0.stk s0.retCount hs
            if rsPack == [retVal] && rsVm == [retVal] && memPack == memVm then
              some (retVal, memPack)
            else none
          | _ => none
        else none
  else none

private def runRB64Sem (rb : RB64.Prog) (fnName : String) (args : List UInt64)
    (memBytes : List UInt8) (fuel : Nat := 100000) : Option (UInt64 × Mem 64) :=
  let m0 := memBytes.At 0#64
  match RB64.run rb fuel (RB64.init rb fnName args m0) with
  | .done [retVal] m' => some (retVal, m')
  | _ => none

private def tcMemBytes : List UInt8 := buildTcMemBytes
private def tcMemBA : ByteArray := ⟨tcMemBytes.toArray⟩
private def tcMemAt0 : Mem 64 := tcMemBytes.At 0#64

private def nativeMemBytes : List UInt8 := buildNativeMemBytes
private def nativeMemBA : ByteArray := ⟨nativeMemBytes.toArray⟩
private def nativeMemAt0 : Mem 64 := nativeMemBytes.At 0#64

private def tcLegacyFI? : Option VerifiedFIProg := mkLegacyFIProg? TypeChecker.tcCleanMod
private def tcRB64FI? : Option (RB64.Prog × VerifiedFIProg) := mkRB64FIProg? TypeChecker.tcCleanMod

private def checkTc6ArgParity (vpLeg : VerifiedFIProg) (rb : RB64.Prog) (vpRb : VerifiedFIProg)
    (fnName : String) (arg2 arg3 arg4 : BitVec 64)
    (want : BitVec 64 × Runtime.lean__Diagnostics) : Bool :=
  let argsU64 : List UInt64 := [0, 32, arg2.toNat.toUInt64, arg3.toNat.toUInt64, arg4.toNat.toUInt64, 48]
  let flatOk :=
    match interpModule TypeChecker.tcCleanMod 50000 fnName
        [i64, i64, i64, i64, i64, i64] [i64]
        (0#64, 32#64, arg2, arg3, arg4, 48#64, ()) tcMemAt0 with
    | .ok (retBv, ()) mOut =>
      retBv == want.1 && diagEq (readDiagFromMem mOut 48) want.2
    | _ => false
  let legOk :=
    match runVerifiedFI vpLeg fnName argsU64 tcMemBA with
    | some (retVal, memOut) =>
      BitVec.ofNat 64 retVal.toNat == want.1 && diagEq (readDiagFromBA memOut 48) want.2
    | none => false
  let rbFiOk :=
    match runVerifiedFI vpRb fnName argsU64 tcMemBA with
    | some (retVal, memOut) =>
      BitVec.ofNat 64 retVal.toNat == want.1 && diagEq (readDiagFromBA memOut 48) want.2
    | none => false
  let rbSemOk :=
    match runRB64Sem rb fnName argsU64 tcMemBytes with
    | some (retVal, mOut) =>
      BitVec.ofNat 64 retVal.toNat == want.1 && diagEq (readDiagFromMem mOut 48) want.2
    | none => false
  flatOk && legOk && rbFiOk && rbSemOk

private def checkNativeParity (vpLeg : VerifiedFIProg) (rb : RB64.Prog) (vpRb : VerifiedFIProg)
    (c : NativeCase) : Bool :=
  let req := Spec.packNativeReq c.declName c.fuel c.initEn c.exprRaw
  let want := Spec.checkNative sampleConsts sampleNodes req
  let argsU64 : List UInt64 := [
    0,
    nativeConstsBytesLen.toUInt64,
    nativeNodesOff.toUInt64,
    nativeNodesBytesLen.toUInt64,
    nativeWorkOff.toUInt64,
    req.toNat.toUInt64
  ]
  let diagOff := nativeWorkOff + 48
  let flatOk :=
    match interpModule TypeChecker.tcCleanMod 50000 "lean_kernel_check_native"
        [i64, i64, i64, i64, i64, i64] [i64]
        (0#64, BitVec.ofNat 64 nativeConstsBytesLen, BitVec.ofNat 64 nativeNodesOff,
          BitVec.ofNat 64 nativeNodesBytesLen, BitVec.ofNat 64 nativeWorkOff, req, ())
        nativeMemAt0 with
    | .ok (retBv, ()) mOut =>
      retBv == want.1 && diagEq (readDiagFromMem mOut diagOff) want.2
    | _ => false
  let legOk :=
    match runVerifiedFI vpLeg "lean_kernel_check_native" argsU64 nativeMemBA with
    | some (retVal, memOut) =>
      BitVec.ofNat 64 retVal.toNat == want.1 && diagEq (readDiagFromBA memOut diagOff) want.2
    | none => false
  let rbFiOk :=
    match runVerifiedFI vpRb "lean_kernel_check_native" argsU64 nativeMemBA with
    | some (retVal, memOut) =>
      BitVec.ofNat 64 retVal.toNat == want.1 && diagEq (readDiagFromBA memOut diagOff) want.2
    | none => false
  let rbSemOk :=
    match runRB64Sem rb "lean_kernel_check_native" argsU64 nativeMemBytes with
    | some (retVal, mOut) =>
      BitVec.ofNat 64 retVal.toNat == want.1 && diagEq (readDiagFromMem mOut diagOff) want.2
    | none => false
  flatOk && legOk && rbFiOk && rbSemOk

private def testTcFullParity : Bool :=
  match tcLegacyFI?, tcRB64FI? with
  | some vpLeg, some (rb, vpRb) =>
    let declOk := declCases.all fun c =>
      let want := Spec.checkDeclEntry sampleConsts sampleNodes sampleLocals
        c.declName c.exprRaw testInitDiag c.fuel
      checkTc6ArgParity vpLeg rb vpRb "lean_kernel_check_decl_entry"
        c.declName c.exprRaw (BitVec.ofNat 64 c.fuel) want
    let defEqOk := defEqCases.all fun c =>
      let want := Spec.isDefEqEntry sampleConsts sampleNodes sampleLocals
        c.aRaw c.bRaw testInitDiag c.fuel
      checkTc6ArgParity vpLeg rb vpRb "lean_kernel_is_def_eq_entry"
        c.aRaw c.bRaw (BitVec.ofNat 64 c.fuel) want
    let nativeOk := nativeCases.all fun c =>
      checkNativeParity vpLeg rb vpRb c
    declOk && defEqOk && nativeOk
  | _, _ => false

/-- info: true -/
#guard_msgs in
#eval testTcFullParity

/-! ## 5. `Runtime` (`rt_mod_module`) & `Ast` (`ast_mod_module`) `FastInterp` + `FlatInterp` Parity -/

private def testRuntimeAndAstParity : Bool :=
  match mkLegacyFIProg? Runtime.rt_mod_module, mkRB64FIProg? Runtime.rt_mod_module,
        mkLegacyFIProg? Ast.ast_mod_module, mkRB64FIProg? Ast.ast_mod_module with
  | some rtLeg, some (rtRb, rtVPRb), some astLeg, some (astRb, astVPRb) =>
    -- 1. `lean_rt_slab_alloc_entry` on a 96-byte guest buffer: [0..24) SlabArena, [32..96) 64B slab
    let arena0 : Runtime.lean__SlabArena := { base := 32#64, cur := 32#64, lim := 96#64 }
    let rtBytes0 : List UInt8 := encodeSlabArenaBytes arena0 ++ List.replicate 72 (0 : UInt8)
    let rtBA0 : ByteArray := ⟨rtBytes0.toArray⟩
    let rtFlat1Ok :=
      match interpModule Runtime.rt_mod_module 10000 "lean_rt_slab_alloc_entry"
          [i64, i64, i64, i64] [i64] (0#64, 32#64, 3#64, 5#64, ()) (rtBytes0.At 0#64) with
      | .ok (ret1, ()) _ => ret1 == 32#64
      | _ => false
    let rtPipelinesOk :=
      let runSeq (vp : VerifiedFIProg) : Bool :=
        match runVerifiedFI vp "lean_rt_slab_alloc_entry" [0, 32, 3, 5] rtBA0 with
        | some (r1, ba1) =>
          let hdr1 := readObjHdrFromBA ba1 32
          let a1 := readArenaFromBA ba1 0
          let ok1 := r1 == 32 && a1.cur == 64#64 &&
            objHdrEq hdr1 { m_rc := 1#32, m_cs_sz := 32#16, m_other := 3#8, m_tag := 5#8 }
          match runVerifiedFI vp "lean_rt_slab_alloc_entry" [0, 32, 0, 4] ba1 with
          | some (r2, ba2) =>
            let a2 := readArenaFromBA ba2 0
            let ok2 := r2 == 64 && a2.cur == 96#64
            match runVerifiedFI vp "lean_rt_slab_alloc_entry" [0, 32, 0, 4] ba2 with
            | some (r3, ba3) =>
              let a3 := readArenaFromBA ba3 0
              let ok3 := BitVec.ofNat 64 r3.toNat == errRet 10 && a3.cur == 96#64
              match runVerifiedFI vp "lean_rt_slab_alloc_entry" [0, 12, 0, 4] rtBA0 with
              | some (r4, _) => ok1 && ok2 && ok3 && BitVec.ofNat 64 r4.toNat == errRet 10
              | none => false
            | none => false
          | none => false
        | none => false
      let rb1Ok :=
        match runRB64Sem rtRb "lean_rt_slab_alloc_entry" [0, 32, 3, 5] rtBytes0 with
        | some (r1, _) => r1 == 32
        | none => false
      runSeq rtLeg && runSeq rtVPRb && rb1Ok

    -- 2. `ast_mod_module` pure handle primitives (`ast_subst_levels`, `ast_instantiate_bvar0`,
    --    `ast_abstract_fvar`, `ast_level_imax`)
    let astMem0 : List UInt8 := List.replicate 16 (0 : UInt8)
    let astBA0 : ByteArray := ⟨astMem0.toArray⟩
    let checkAst2 (fnName : String) (a0 a1 : BitVec 64) (want : BitVec 64) : Bool :=
      let argsU64 : List UInt64 := [a0.toNat.toUInt64, a1.toNat.toUInt64]
      let fOk :=
        match interpModule Ast.ast_mod_module 10000 fnName [i64, i64] [i64]
            (a0, a1, ()) (astMem0.At 0#64) with
        | .ok (r, ()) _ => r == want
        | _ => false
      let lOk :=
        match runVerifiedFI astLeg fnName argsU64 astBA0 with
        | some (r, _) => BitVec.ofNat 64 r.toNat == want
        | none => false
      let rOk :=
        match runVerifiedFI astVPRb fnName argsU64 astBA0 with
        | some (r, _) => BitVec.ofNat 64 r.toNat == want
        | none => false
      let rbSemOk :=
        match runRB64Sem astRb fnName argsU64 astMem0 with
        | some (r, _) => BitVec.ofNat 64 r.toNat == want
        | none => false
      fOk && lOk && rOk && rbSemOk
    let checkAst3 (fnName : String) (a0 a1 a2 : BitVec 64) (want : BitVec 64) : Bool :=
      let argsU64 : List UInt64 := [a0.toNat.toUInt64, a1.toNat.toUInt64, a2.toNat.toUInt64]
      let fOk :=
        match interpModule Ast.ast_mod_module 10000 fnName [i64, i64, i64] [i64]
            (a0, a1, a2, ()) (astMem0.At 0#64) with
        | .ok (r, ()) _ => r == want
        | _ => false
      let lOk :=
        match runVerifiedFI astLeg fnName argsU64 astBA0 with
        | some (r, _) => BitVec.ofNat 64 r.toNat == want
        | none => false
      let rOk :=
        match runVerifiedFI astVPRb fnName argsU64 astBA0 with
        | some (r, _) => BitVec.ofNat 64 r.toNat == want
        | none => false
      let rbSemOk :=
        match runRB64Sem astRb fnName argsU64 astMem0 with
        | some (r, _) => BitVec.ofNat 64 r.toNat == want
        | none => false
      fOk && lOk && rOk && rbSemOk
    let astOk :=
      checkAst3 "lean__ast_subst_levels" exprSortUPlus1 0#64 lvlNat1
        (Ast.substLevelsSpec exprSortUPlus1 0#64 lvlNat1) &&
      checkAst3 "lean__ast_subst_levels" nodeNat 0#64 lvlNat1
        (Ast.substLevelsSpec nodeNat 0#64 lvlNat1) &&
      checkAst2 "lean__ast_instantiate_bvar0" exprBVar0 nodeZero
        (Ast.instantiateBVar0Spec exprBVar0 nodeZero) &&
      checkAst2 "lean__ast_instantiate_bvar0" exprFVar1 nodeZero
        (Ast.instantiateBVar0Spec exprFVar1 nodeZero) &&
      checkAst2 "lean__ast_abstract_fvar" exprFVar1 1#64
        (Ast.abstractFVarSpec exprFVar1 1#64) &&
      checkAst2 "lean__ast_abstract_fvar" exprFVar1 2#64
        (Ast.abstractFVarSpec exprFVar1 2#64) &&
      checkAst2 "lean__ast_level_imax" lvlNat2 lvlZero (Ast.levelImax lvlNat2 lvlZero) &&
      checkAst2 "lean__ast_level_imax" lvlNat1 lvlNat2 (Ast.levelImax lvlNat1 lvlNat2) &&
      checkAst2 "lean__ast_level_imax" lvlNat3 lvlNat1 (Ast.levelImax lvlNat3 lvlNat1)
    rtFlat1Ok && rtPipelinesOk && astOk
  | _, _, _, _ => false

/-- info: true -/
#guard_msgs in
#eval testRuntimeAndAstParity

/-! ## 6. `PrintC` Emission & C99 ASan + UBSan Execution Parity -/

-- Verify `PrintC.ppTModule` + `PrintC.ppTHeader` succeed and preserve unmangled `extern "C"` names
#guard match PrintC.ppTModule TypeChecker.tcCleanMod with
  | .ok c99 =>
    strContains c99 "lean_kernel_check_decl_entry" &&
    strContains c99 "lean_kernel_is_def_eq_entry" &&
    strContains c99 "lean_kernel_check_native"
  | .error _ => false

#guard match PrintC.ppTHeader TypeChecker.tcCleanMod with
  | .ok hdr =>
    strContains hdr "lean_kernel_check_decl_entry" &&
    strContains hdr "lean_kernel_is_def_eq_entry" &&
    strContains hdr "lean_kernel_check_native"
  | .error _ => false

#guard match PrintC.ppTModule Runtime.rt_mod_module with
  | .ok c99 => strContains c99 "lean_rt_slab_alloc_entry"
  | .error _ => false

#guard match PrintC.ppTModule Ast.ast_mod_module with
  | .ok c99 =>
    strContains c99 "ast_subst_levels" &&
    strContains c99 "ast_instantiate_bvar0" &&
    strContains c99 "ast_abstract_fvar" &&
    strContains c99 "ast_level_imax"
  | .error _ => false

private def fmtHexBytes (bs : List UInt8) : String :=
  String.intercalate ", " (bs.map PrintC.ppHexByte)

private def fmtDeclHarnessRow (c : DeclCase) : String :=
  let (wantRet, d') := Spec.checkDeclEntry sampleConsts sampleNodes sampleLocals
    c.declName c.exprRaw testInitDiag c.fuel
  s!"  \{ {c.declName.toNat}ULL, {c.exprRaw.toNat}ULL, {c.fuel}ULL, " ++
  s!"{wantRet.toNat}ULL, {d'.enabled.toNat}U, {d'.checks.toNat}U, {d'.last_err.toNat}ULL }"

private def fmtDefEqHarnessRow (c : DefEqCase) : String :=
  let (wantRet, d') := Spec.isDefEqEntry sampleConsts sampleNodes sampleLocals
    c.aRaw c.bRaw testInitDiag c.fuel
  s!"  \{ {c.aRaw.toNat}ULL, {c.bRaw.toNat}ULL, {c.fuel}ULL, " ++
  s!"{wantRet.toNat}ULL, {d'.enabled.toNat}U, {d'.checks.toNat}U, {d'.last_err.toNat}ULL }"

private def fmtNativeHarnessRow (c : NativeCase) : String :=
  let req := Spec.packNativeReq c.declName c.fuel c.initEn c.exprRaw
  let (wantRet, d') := Spec.checkNative sampleConsts sampleNodes req
  s!"  \{ {req.toNat}ULL, {wantRet.toNat}ULL, {d'.enabled.toNat}U, " ++
  s!"{d'.checks.toNat}U, {d'.last_err.toNat}ULL }"

#eval show IO Unit from do
  let cSrc ← match PrintC.ppTModule TypeChecker.tcCleanMod,
                   PrintC.ppTHeader TypeChecker.tcCleanMod with
    | .ok c, .ok h =>
      if !strContains h "lean_kernel_check_decl_entry" ||
         !strContains h "lean_kernel_is_def_eq_entry" ||
         !strContains h "lean_kernel_check_native" then
        throw <| IO.userError "PrintC.ppTHeader missing expected extern \"C\" kernel symbols"
      pure c
    | .error e, _ => throw <| IO.userError s!"PrintC.ppTModule failed: {e}"
    | _, .error e => throw <| IO.userError s!"PrintC.ppTHeader failed: {e}"
  let constsBytes := sampleConsts.flatMap encodeConstEntryBytes
  let nodesBytes := sampleNodes.flatMap encodeExprNodeBytes
  let localsBytes := sampleLocals.flatMap encodeLocalEntryBytes
  let declRows := String.intercalate ",\n" (declCases.map fmtDeclHarnessRow)
  let defEqRows := String.intercalate ",\n" (defEqCases.map fmtDefEqHarnessRow)
  let nativeRows := String.intercalate ",\n" (nativeCases.map fmtNativeHarnessRow)
  let harness := cSrc ++ s!"
#include <stdio.h>
#include <string.h>

typedef struct \{
  uint64_t a0;
  uint64_t a1;
  uint64_t fuel;
  uint64_t want_ret;
  uint32_t want_enabled;
  uint32_t want_checks;
  uint64_t want_last_err;
} tc_case_t;

typedef struct \{
  uint64_t req;
  uint64_t want_ret;
  uint32_t want_enabled;
  uint32_t want_checks;
  uint64_t want_last_err;
} tc_native_case_t;

static const uint8_t g_consts_bytes[{constsBytes.length}] = \{
  {fmtHexBytes constsBytes}
};
static const uint8_t g_nodes_bytes[{nodesBytes.length}] = \{
  {fmtHexBytes nodesBytes}
};
static const uint8_t g_locals_bytes[{localsBytes.length}] = \{
  {fmtHexBytes localsBytes}
};

static const tc_case_t g_decl_cases[{declCases.length}] = \{
{declRows}
};

static const tc_case_t g_defeq_cases[{defEqCases.length}] = \{
{defEqRows}
};

static const tc_native_case_t g_native_cases[{nativeCases.length}] = \{
{nativeRows}
};

static void write_u64_le(uint8_t * dst, size_t off, uint64_t v) \{
  memcpy(dst + off, &v, 8U);
}

static void write_u32_le(uint8_t * dst, size_t off, uint32_t v) \{
  memcpy(dst + off, &v, 4U);
}

static uint64_t read_u64_le(const uint8_t * src, size_t off) \{
  uint64_t v = 0ULL;
  memcpy(&v, src + off, 8U);
  return v;
}

static uint32_t read_u32_le(const uint8_t * src, size_t off) \{
  uint32_t v = 0u;
  memcpy(&v, src + off, 4U);
  return v;
}

static int check_diag(const char * tag, size_t idx, const uint8_t * diag_bytes,
                      uint64_t got_ret, uint64_t want_ret,
                      uint32_t want_en, uint32_t want_ch, uint64_t want_le) \{
  uint32_t got_en = read_u32_le(diag_bytes, 0U);
  uint32_t got_ch = read_u32_le(diag_bytes, 4U);
  uint64_t got_le = read_u64_le(diag_bytes, 8U);
  if (got_ret != want_ret || got_en != want_en || got_ch != want_ch || got_le != want_le) \{
    fprintf(stderr,
      \"%s[%zu] mismatch: ret=(%llu vs %llu) en=(%u vs %u) ch=(%u vs %u) le=(%llu vs %llu)\\n\",
      tag, idx,
      (unsigned long long)got_ret, (unsigned long long)want_ret,
      (unsigned)got_en, (unsigned)want_en,
      (unsigned)got_ch, (unsigned)want_ch,
      (unsigned long long)got_le, (unsigned long long)want_le);
    return 1;
  }
  return 0;
}

int main(void) \{
  TQBE_ALIGNED(8) uint8_t consts_buf[{constsBytes.length}];
  TQBE_ALIGNED(8) uint8_t nodes_buf[{nodesBytes.length}];
  TQBE_ALIGNED(8) uint8_t locals_buf[{localsBytes.length}];
  TQBE_ALIGNED(8) uint8_t env_buf[32];
  TQBE_ALIGNED(8) uint8_t lctx_buf[16];
  TQBE_ALIGNED(8) uint8_t diag_buf[16];
  TQBE_ALIGNED(8) uint8_t work_buf[64];

  memcpy(consts_buf, g_consts_bytes, sizeof(consts_buf));
  memcpy(nodes_buf, g_nodes_bytes, sizeof(nodes_buf));
  memcpy(locals_buf, g_locals_bytes, sizeof(locals_buf));

  write_u64_le(env_buf, 0U, (uint64_t)(uintptr_t)consts_buf);
  write_u64_le(env_buf, 8U, {sampleConsts.length}ULL);
  write_u64_le(env_buf, 16U, (uint64_t)(uintptr_t)nodes_buf);
  write_u64_le(env_buf, 24U, {sampleNodes.length}ULL);

  write_u64_le(lctx_buf, 0U, (uint64_t)(uintptr_t)locals_buf);
  write_u64_le(lctx_buf, 8U, {sampleLocals.length}ULL);

  for (size_t i = 0U; i < {declCases.length}U; ++i) \{
    write_u32_le(diag_buf, 0U, 7u);
    write_u32_le(diag_buf, 4U, 10u);
    write_u64_le(diag_buf, 8U, 0ULL);
    uint64_t got = lean_kernel_check_decl_entry(
      (uint64_t)(uintptr_t)env_buf, (uint64_t)(uintptr_t)lctx_buf,
      g_decl_cases[i].a0, g_decl_cases[i].a1, g_decl_cases[i].fuel,
      (uint64_t)(uintptr_t)diag_buf);
    if (check_diag(\"decl\", i, diag_buf, got, g_decl_cases[i].want_ret,
          g_decl_cases[i].want_enabled, g_decl_cases[i].want_checks,
          g_decl_cases[i].want_last_err) != 0) \{
      return 1;
    }
  }

  for (size_t i = 0U; i < {defEqCases.length}U; ++i) \{
    write_u32_le(diag_buf, 0U, 7u);
    write_u32_le(diag_buf, 4U, 10u);
    write_u64_le(diag_buf, 8U, 0ULL);
    uint64_t got = lean_kernel_is_def_eq_entry(
      (uint64_t)(uintptr_t)env_buf, (uint64_t)(uintptr_t)lctx_buf,
      g_defeq_cases[i].a0, g_defeq_cases[i].a1, g_defeq_cases[i].fuel,
      (uint64_t)(uintptr_t)diag_buf);
    if (check_diag(\"defeq\", i, diag_buf, got, g_defeq_cases[i].want_ret,
          g_defeq_cases[i].want_enabled, g_defeq_cases[i].want_checks,
          g_defeq_cases[i].want_last_err) != 0) \{
      return 1;
    }
  }

  for (size_t i = 0U; i < {nativeCases.length}U; ++i) \{
    memset(work_buf, 0, sizeof(work_buf));
    uint64_t got = lean_kernel_check_native(
      (uint64_t)(uintptr_t)consts_buf, (uint64_t)sizeof(consts_buf),
      (uint64_t)(uintptr_t)nodes_buf, (uint64_t)sizeof(nodes_buf),
      (uint64_t)(uintptr_t)work_buf, g_native_cases[i].req);
    if (check_diag(\"native\", i, work_buf + 48U, got, g_native_cases[i].want_ret,
          g_native_cases[i].want_enabled, g_native_cases[i].want_checks,
          g_native_cases[i].want_last_err) != 0) \{
      return 1;
    }
  }

  return 0;
}
"
  IO.FS.withTempDir fun dir => do
    let cPath := dir / "lean_kernel_prep_printc.c"
    let binPath := dir / "lean_kernel_prep_printc.bin"
    IO.FS.writeFile cPath harness
    let sanFlags := #[
      "-std=c99", "-O2", "-Wall", "-Wextra", "-Werror", "-Wno-unused-parameter",
      "-Wno-unused-variable", "-Wno-unused-but-set-variable", "-ILeanQbe/T/Runtime",
      "-fsanitize=address,undefined", "-fno-sanitize-recover=all",
      cPath.toString, "-o", binPath.toString
    ]
    let mut linked := false
    for cc in ["clang", "gcc"] do
      if !linked then
        let comp ← IO.Process.output { cmd := cc, args := sanFlags }
        if comp.exitCode == 0 then linked := true
    if !linked then
      let compGcc ← IO.Process.output { cmd := "gcc", args := sanFlags }
      throw <| IO.userError s!"PrintC C99 ASan+UBSan compile failed:\n{compGcc.stderr}"
    let runOut ← IO.Process.output { cmd := binPath.toString, args := #[] }
    if runOut.exitCode != 0 then
      throw <| IO.userError s!"PrintC sanitized binary failed:\n{runOut.stderr}"

/-! ## 7. Strict `<= std3` Axiom Audit -/

meta section

open Lean LeanQbeTest.T.Common.AxiomAudit

#eval show MetaM Unit from do
  checkAllowedAxioms
    [ -- Runtime.*
      ``Runtime.rt_mod_fns_wf
    , ``Runtime.rt_mod_acyclic
    , ``Runtime.leanObjHdr_len
    , ``Runtime.diag_len
    , ``Runtime.slabArena_len
    , ``Runtime.leanObjHdr_bij
    , ``Runtime.diag_bij
    , ``Runtime.slabArena_bij
    , ``Runtime.slab_init_wp
    , ``Runtime.slab_alloc_obj_wp
    , ``Runtime.scoped_diag_smoke_wp
      -- Ast.*
    , ``Ast.ast_mod_fns_wf
    , ``Ast.ast_mod_acyclic
    , ``Ast.exprNode_len
    , ``Ast.constEntry_len
    , ``Ast.localEntry_len
    , ``Ast.exprNode_bij
    , ``Ast.constEntry_bij
    , ``Ast.localEntry_bij
    , ``Ast.localCtx_bij
    , ``Ast.env_bij
    , ``Ast.constTableAt_split
    , ``Ast.exprDagAt_split
    , ``Ast.localEntriesAt_split
    , ``Ast.findConst_lt
    , ``Ast.ast_env_find_wp
    , ``Ast.ast_lctx_find_type_wp
    , ``Ast.ast_instantiate_bvar0_wp
    , ``Ast.ast_abstract_fvar_wp
      -- Spec.*
    , ``Spec.spec_enabled_shift
    , ``Spec.whnf_enabled_shift
    , ``Spec.isDefEq_enabled_shift
    , ``Spec.inferType_enabled_shift
    , ``Spec.checkDecl_enabled_shift
    , ``Spec.whnf_enabled_eq
    , ``Spec.isDefEq_enabled_eq
    , ``Spec.inferType_enabled_eq
    , ``Spec.checkDecl_enabled_eq
      -- TypeChecker.*
    , ``TypeChecker.tc_mod_fns_wf
    , ``TypeChecker.tc_mod_not_acyclic
    , ``TypeChecker.tc_mod_checkCyclic
    , ``TypeChecker.tcCleanMod_checkCyclic
    , ``TypeChecker.tcBudgetMod_toModule
    , ``TypeChecker.tcBudgetMod_fns_wf
    , ``TypeChecker.kernelNativeAbi_scratchWellFormed
    , ``TypeChecker.kernelNativeAbi_wellFormed_of_dom
      -- ProofsBase / ProofsWhnfDefEq / ProofsInfer / Proofs.*
    , ``Proofs.tc_env_find_wp
    , ``Proofs.tc_lctx_find_type_wp
    , ``Proofs.whnf_step_wp
    , ``Proofs.is_def_eq_step_wp
    , ``Proofs.infer_type_step_wp
    , ``Proofs.tcSccMod_checkCyclic
    , ``Proofs.tcSccMod_moduleRecOk
    , ``Proofs.tcSccMod_sound_rec
    , ``Proofs.tcSccMod_sound_rec_unfold
    , ``Proofs.tcScc_budgetSemScc
    , ``Proofs.check_decl_wp
    , ``Proofs.check_decl_entry_wp
    , ``Proofs.is_def_eq_entry_wp
    , ``Proofs.check_native_wp
    , ``Proofs.tcCert_checkNative_sem
    , ``Proofs.tcCert_checkDeclEntry_sem
    , ``Proofs.tcCert_isDefEqEntry_sem
    ]

end

end LeanQbeTest.T.LeanKernelPrepTest
