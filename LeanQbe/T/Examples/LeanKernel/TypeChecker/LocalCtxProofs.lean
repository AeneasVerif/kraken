/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
public import LeanQbe.T.Examples.LeanKernel.Runtime.Spec
public import LeanQbe.T.Examples.LeanKernel.Core.Spec
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevelCtors
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsExprCtors
public import LeanQbe.T.Examples.LeanKernel.Core.Cert
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtx
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation

/-!
# FrameCalc WP Proofs & Closed `ModuleOk` Certificate for `TypeChecker/LocalCtx`

Architecture-free (`0` ISA imports, `XPost := False`, `<= std3`, `0` `sorry`) WP verification and
closed whole-module soundness certificate for all `23` core `NameGen` / `LocalDecl` / `LocalCtx`
functions (`lkLocalCtxCertMod`, `151` acyclic functions = `128` `lkCoreCertMod` + `23`
`lkLocalCtxCore_fns`, `0` externs, `0` exits):
- `lkNameGenMem` (16 B) & `lkLocalCtxMem` (24 B) spatial layouts.
- Exact `Spec.XFree` CPS contracts and FrameCalc WP proofs for all `23` functions, verifying
  monotonic `UINT_MAX` prefix rotation with zero-leak OOM rollback, `LkLocalDecl` `cdecl`/`ldecl`
  `LkCtor` layout, persistent `LkLocalCtx` O(1) snapshot/restore, and `lean::scoped_obj_ref`
  zero-leak OOM cleanup across `mk_cdecl_fresh` / `mk_ldecl_fresh`.
- Closed `lkLocalCtxCertMod_moduleOk : ModuleOk lkLocalCtxCertEnv lkLocalCtxCertMod` and
  `#assert_std3` axiom audit.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevelCtors
open LeanQbe.T.Examples.LeanKernel.Core.ProofsExprCtors
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgName
open LeanQbe.T.Examples.LeanKernel.Core.Cert
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtx
open scoped LeanQbe.T.FC

-- Architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "TypeChecker.LocalCtxProofs leaked arch imports: {arch.toList}"

public section

/-! ## 1. Spatial Layouts & Exit-Insensitive (`Spec.XFree`) Contracts -/

/-- Exact 16-byte spatial layout of `LkNameGen` (`prefix`, `next_idx`). -/
@[expose] def lkNameGenMem (ng pfx nextIdx : BitVec 64) : Mem 64 → Prop :=
  cell64 ng pfx ⋆ cell64 (ng + 8#64) nextIdx

/-- Exact 24-byte spatial layout of `LkLocalCtx` (`head`, `num_indices`, `pool`). -/
@[expose] def lkLocalCtxMem (lctx head numIdx pool : BitVec 64) : Mem 64 → Prop :=
  cell64 lctx head ⋆ cell64 (lctx + 8#64) numIdx ⋆ cell64 (lctx + 16#64) pool

@[expose] def lkNgenInitSpec : Spec [i64, i64] [] :=
  fun (ng, pfx, ()) m Q _ =>
    lkIncSpec (pfx, ()) m
      (fun () m1 =>
        ∃ R : Mem 64 → Prop,
          (region ng 16 ⋆ R) m1 ∧
          ∀ m2, (lkNameGenMem ng pfx 0#64 ⋆ R) m2 → Q () m2)
      (fun _ _ _ _ => False)

@[expose] def lkNgenDestroySpec : Spec [i64, i64] [] :=
  fun (rt, ng, ()) m Q _ =>
    ∃ (pfx idx : BitVec 64) (R : Mem 64 → Prop),
      (lkNameGenMem ng pfx idx ⋆ R) m ∧
      ∀ m1, (lkNameGenMem ng 1#64 0#64 ⋆ R) m1 →
        lkDecCoreSpec (rt, pfx, ()) m1 (fun _ m2 => Q () m2) (fun _ _ _ _ => False)

@[expose] def lkNgenNextSpec : Spec [i64, i64] [i64] :=
  fun (rt, ng, ()) m Q _ =>
    ∃ (pfx idx : BitVec 64) (R : Mem 64 → Prop),
      (lkNameGenMem ng pfx idx ⋆ R) m ∧
      if idx = 0xFFFFFFFF#64 then
        lkIncSpec (pfx, ()) m
          (fun () m1 =>
            lkNameMkNumSpec (rt, pfx, lkBox 0xFFFFFFFF#64, ()) m1
              (fun (np, ()) m2 =>
                if np = 0#64 then Q (0#64, ()) m2
                else
                  lkIncSpec (np, ()) m2
                    (fun () m3 =>
                      lkNameMkNumSpec (rt, np, lkBox 0#64, ()) m3
                        (fun (r, ()) m4 =>
                          if r = 0#64 then
                            lkDecCoreSpec (rt, np, ()) m4
                              (fun _ m5 => Q (0#64, ()) m5) (fun _ _ _ _ => False)
                          else
                            lkDecCoreSpec (rt, pfx, ()) m4
                              (fun _ m5 =>
                                ∃ (oldP oldI : BitVec 64) (R5 : Mem 64 → Prop),
                                  (lkNameGenMem ng oldP oldI ⋆ R5) m5 ∧
                                  ∀ m6, (lkNameGenMem ng np 1#64 ⋆ R5) m6 → Q (r, ()) m6)
                              (fun _ _ _ _ => False))
                        (fun _ _ _ _ => False))
                    (fun _ _ _ _ => False))
              (fun _ _ _ _ => False))
          (fun _ _ _ _ => False)
      else
        lkIncSpec (pfx, ()) m
          (fun () m1 =>
            lkNameMkNumSpec (rt, pfx, lkBox idx, ()) m1
              (fun (r, ()) m2 =>
                if r = 0#64 then Q (0#64, ()) m2
                else
                  ∃ (oldP oldI : BitVec 64) (R2 : Mem 64 → Prop),
                    (lkNameGenMem ng oldP oldI ⋆ R2) m2 ∧
                    ∀ m3, (lkNameGenMem ng oldP (idx + 1#64) ⋆ R2) m3 → Q (r, ()) m3)
              (fun _ _ _ _ => False))
          (fun _ _ _ _ => False)

@[expose] def lkNgenMkChildSpec : Spec [i64, i64, i64] [i32] :=
  fun (rt, ng, childOut, ()) m Q _ =>
    lkNgenNextSpec (rt, ng, ()) m
      (fun (p, ()) m1 =>
        if p = 0#64 then Q (0#32, ()) m1
        else
          ∃ R : Mem 64 → Prop,
            (region childOut 16 ⋆ R) m1 ∧
            ∀ m2, (lkNameGenMem childOut p 0#64 ⋆ R) m2 → Q (1#32, ()) m2)
      (fun _ _ _ _ => False)

@[expose] def lkLdeclMkCdeclSpec : Spec [i64, i64, i64, i64, i64, i32] [i64] :=
  fun (rt, idx, fid, uname, ty, bi, ()) m Q _ =>
    lkAllocCtorRegionSpec (rt, 0#32, 4#32, 1#32, ()) m
      (fun (o, ()) m1 =>
        if o = 0#64 then
          lkDecCoreSpec (rt, idx, ()) m1
            (fun _ m2 => lkDecCoreSpec (rt, fid, ()) m2
              (fun _ m3 => lkDecCoreSpec (rt, uname, ()) m3
                (fun _ m4 => lkDecCoreSpec (rt, ty, ()) m4
                  (fun _ m5 => Q (0#64, ()) m5) (fun _ _ _ _ => False))
                (fun _ _ _ _ => False))
              (fun _ _ _ _ => False))
            (fun _ _ _ _ => False)
        else
          lkCtorSetSpec (o, 0#32, idx, ()) m1
            (fun () m2 => lkCtorSetSpec (o, 1#32, fid, ()) m2
              (fun () m3 => lkCtorSetSpec (o, 2#32, uname, ()) m3
                (fun () m4 => lkCtorSetSpec (o, 3#32, ty, ()) m4
                  (fun () m5 => lkCtorSetU8Spec (o, 32#32, bi &&& 3#32, ()) m5
                    (fun () m6 => Q (o, ()) m6) (fun _ _ _ _ => False))
                  (fun _ _ _ _ => False))
                (fun _ _ _ _ => False))
              (fun _ _ _ _ => False))
            (fun _ _ _ _ => False))
      (fun _ _ _ _ => False)

@[expose] def lkLdeclMkLdeclSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (rt, idx, fid, uname, ty, val, ()) m Q _ =>
    lkAllocCtorRegionSpec (rt, 1#32, 5#32, 0#32, ()) m
      (fun (o, ()) m1 =>
        if o = 0#64 then
          lkDecCoreSpec (rt, idx, ()) m1
            (fun _ m2 => lkDecCoreSpec (rt, fid, ()) m2
              (fun _ m3 => lkDecCoreSpec (rt, uname, ()) m3
                (fun _ m4 => lkDecCoreSpec (rt, ty, ()) m4
                  (fun _ m5 => lkDecCoreSpec (rt, val, ()) m5
                    (fun _ m6 => Q (0#64, ()) m6) (fun _ _ _ _ => False))
                  (fun _ _ _ _ => False))
                (fun _ _ _ _ => False))
              (fun _ _ _ _ => False))
            (fun _ _ _ _ => False)
        else
          lkCtorSetSpec (o, 0#32, idx, ()) m1
            (fun () m2 => lkCtorSetSpec (o, 1#32, fid, ()) m2
              (fun () m3 => lkCtorSetSpec (o, 2#32, uname, ()) m3
                (fun () m4 => lkCtorSetSpec (o, 3#32, ty, ()) m4
                  (fun () m5 => lkCtorSetSpec (o, 4#32, val, ()) m5
                    (fun () m6 => Q (o, ()) m6) (fun _ _ _ _ => False))
                  (fun _ _ _ _ => False))
                (fun _ _ _ _ => False))
              (fun _ _ _ _ => False))
            (fun _ _ _ _ => False))
      (fun _ _ _ _ => False)

@[expose] def lkLdeclIsLetSpec : Spec [i64] [i32] :=
  fun (d, ()) m Q _ =>
    lkObjTagSpec (d, ()) m (fun (t, ()) m1 => Q (if t = 1#32 then 1#32 else 0#32, ()) m1)
      (fun _ _ _ _ => False)

@[expose] def lkLdeclFieldSpec (idx : BitVec 32) : Spec [i64] [i64] :=
  fun (d, ()) m Q _ => lkCtorGetSpec (d, idx, ()) m Q (fun _ _ _ _ => False)

@[expose] def lkLdeclValueSpec : Spec [i64] [i64] :=
  fun (d, ()) m Q _ =>
    lkObjTagSpec (d, ()) m
      (fun (t, ()) m1 =>
        if t = 1#32 then lkCtorGetSpec (d, 4#32, ()) m1 Q (fun _ _ _ _ => False)
        else Q (0#64, ()) m1)
      (fun _ _ _ _ => False)

@[expose] def lkLdeclBinderInfoSpec : Spec [i64] [i32] :=
  fun (d, ()) m Q _ =>
    lkObjTagSpec (d, ()) m
      (fun (t, ()) m1 =>
        if t = 0#32 then lkCtorGetU8Spec (d, 32#32, ()) m1 Q (fun _ _ _ _ => False)
        else Q (0#32, ()) m1)
      (fun _ _ _ _ => False)

@[expose] def lkLdeclMkRefSpec : Spec [i64, i64] [i64] :=
  fun (rt, d, ()) m Q _ =>
    lkCtorGetSpec (d, 1#32, ()) m
      (fun (fid, ()) m1 =>
        lkIncSpec (fid, ()) m1
          (fun () m2 => lkExprMkFVarSpec (rt, fid, ()) m2 Q (fun _ _ _ _ => False))
          (fun _ _ _ _ => False))
      (fun _ _ _ _ => False)

@[expose] def lkLctxInitSpec : Spec [i64, i64] [] :=
  fun (lctx, pool, ()) m Q _ =>
    ∃ R : Mem 64 → Prop,
      (region lctx 24 ⋆ R) m ∧
      ∀ m1, (lkLocalCtxMem lctx 1#64 0#64 pool ⋆ R) m1 → Q () m1

@[expose] def lkLctxDestroySpec : Spec [i64, i64] [] :=
  fun (rt, lctx, ()) m Q _ =>
    ∃ (head numIdx pool : BitVec 64) (R : Mem 64 → Prop),
      (lkLocalCtxMem lctx head numIdx pool ⋆ R) m ∧
      ∀ m1, (lkLocalCtxMem lctx 1#64 0#64 pool ⋆ R) m1 →
        lkDecCoreSpec (rt, head, ()) m1 (fun _ m2 => Q () m2) (fun _ _ _ _ => False)

@[expose] def lkLctxNumIndicesSpec : Spec [i64] [i64] :=
  fun (lctx, ()) m Q _ =>
    ∃ (numIdx : BitVec 64) (R : Mem 64 → Prop),
      (cell64 (lctx + 8#64) numIdx ⋆ R) m ∧ Q (numIdx, ()) m

@[expose] def lkLctxSnapshotSpec : Spec [i64] [i64] :=
  fun (lctx, ()) m Q _ =>
    ∃ (head : BitVec 64) (R : Mem 64 → Prop),
      (cell64 lctx head ⋆ R) m ∧
      lkIncSpec (head, ()) m (fun () m1 => Q (head, ()) m1) (fun _ _ _ _ => False)

@[expose] def lkLctxRestoreSpec : Spec [i64, i64, i64, i64] [] :=
  fun (rt, lctx, savedHead, savedNum, ()) m Q _ =>
    ∃ (curHead curNum pool : BitVec 64) (R : Mem 64 → Prop),
      (lkLocalCtxMem lctx curHead curNum pool ⋆ R) m ∧
      ∀ m1, (lkLocalCtxMem lctx savedHead savedNum pool ⋆ R) m1 →
        lkDecCoreSpec (rt, curHead, ()) m1 (fun _ m2 => Q () m2) (fun _ _ _ _ => False)

@[expose] def lkLctxMkCdeclSpec : Spec [i64, i64, i64, i64, i64, i32] [i64] :=
  fun (rt, lctx, fid, uname, ty, bi, ()) m Q _ =>
    if lctx = 0#64 ∨ fid = 0#64 ∨ uname = 0#64 ∨ ty = 0#64 then
      Q (0#64, ()) m
    else
      ∃ (idxNum : BitVec 64) (R0 : Mem 64 → Prop),
        (cell64 (lctx + 8#64) idxNum ⋆ R0) m ∧
        if (0x7FFFFFFFFFFFFFFF#64 : BitVec 64).ult idxNum = true then
          Q (0#64, ()) m
        else
          lkIncSpec (fid, ()) m
            (fun () m1 => lkIncSpec (uname, ()) m1
              (fun () m2 => lkIncSpec (ty, ()) m2
                (fun () m3 =>
                  lkLdeclMkCdeclSpec (rt, lkBox idxNum, fid, uname, ty, bi, ()) m3
                    (fun (decl, ()) m4 =>
                      if decl = 0#64 then Q (0#64, ()) m4
                      else
                        lkAllocCtorRegionSpec (rt, 0#32, 2#32, 8#32, ()) m4
                          (fun (node, ()) m5 =>
                            if node = 0#64 then
                              lkDecCoreSpec (rt, decl, ()) m5
                                (fun _ m6 => Q (0#64, ()) m6) (fun _ _ _ _ => False)
                            else
                              lkNameHashSpec (fid, ()) m5
                                (fun (h, ()) m6 =>
                                  lkIncSpec (decl, ()) m6
                                    (fun () m7 =>
                                      lkCtorSetSpec (node, 0#32, decl, ()) m7
                                        (fun () m8 =>
                                          ∃ (head8 : BitVec 64) (R8 : Mem 64 → Prop),
                                            (cell64 lctx head8 ⋆ R8) m8 ∧
                                            lkCtorSetSpec (node, 1#32, head8, ()) m8
                                              (fun () m9 =>
                                                lkCtorSetU64Spec (node, 16#32, h, ()) m9
                                                  (fun () m10 =>
                                                    ∃ (h10 i10 p10 : BitVec 64)
                                                      (R10 : Mem 64 → Prop),
                                                      (lkLocalCtxMem lctx h10 i10 p10 ⋆ R10) m10 ∧
                                                      ∀ m11,
                                                        (lkLocalCtxMem lctx node
                                                          (idxNum + 1#64) p10 ⋆ R10) m11 →
                                                        Q (decl, ()) m11)
                                                  (fun _ _ _ _ => False))
                                              (fun _ _ _ _ => False))
                                        (fun _ _ _ _ => False))
                                    (fun _ _ _ _ => False))
                                (fun _ _ _ _ => False))
                          (fun _ _ _ _ => False))
                    (fun _ _ _ _ => False))
                (fun _ _ _ _ => False))
              (fun _ _ _ _ => False))
            (fun _ _ _ _ => False)

@[expose] def lkLctxMkLdeclSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (rt, lctx, fid, uname, ty, val, ()) m Q _ =>
    if lctx = 0#64 ∨ fid = 0#64 ∨ uname = 0#64 ∨ ty = 0#64 ∨ val = 0#64 then
      Q (0#64, ()) m
    else
      ∃ (idxNum : BitVec 64) (R0 : Mem 64 → Prop),
        (cell64 (lctx + 8#64) idxNum ⋆ R0) m ∧
        if (0x7FFFFFFFFFFFFFFF#64 : BitVec 64).ult idxNum = true then
          Q (0#64, ()) m
        else
          lkIncSpec (fid, ()) m
            (fun () m1 => lkIncSpec (uname, ()) m1
              (fun () m2 => lkIncSpec (ty, ()) m2
                (fun () m3 => lkIncSpec (val, ()) m3
                  (fun () m4 =>
                    lkLdeclMkLdeclSpec (rt, lkBox idxNum, fid, uname, ty, val, ()) m4
                      (fun (decl, ()) m5 =>
                        if decl = 0#64 then Q (0#64, ()) m5
                        else
                          lkAllocCtorRegionSpec (rt, 0#32, 2#32, 8#32, ()) m5
                            (fun (node, ()) m6 =>
                              if node = 0#64 then
                                lkDecCoreSpec (rt, decl, ()) m6
                                  (fun _ m7 => Q (0#64, ()) m7) (fun _ _ _ _ => False)
                              else
                                lkNameHashSpec (fid, ()) m6
                                  (fun (h, ()) m7 =>
                                    lkIncSpec (decl, ()) m7
                                      (fun () m8 =>
                                        lkCtorSetSpec (node, 0#32, decl, ()) m8
                                          (fun () m9 =>
                                            ∃ (head9 : BitVec 64) (R9 : Mem 64 → Prop),
                                              (cell64 lctx head9 ⋆ R9) m9 ∧
                                              lkCtorSetSpec (node, 1#32, head9, ()) m9
                                                (fun () m10 =>
                                                  lkCtorSetU64Spec (node, 16#32, h, ()) m10
                                                    (fun () m11 =>
                                                      ∃ (h11 i11 p11 : BitVec 64)
                                                        (R11 : Mem 64 → Prop),
                                                        (lkLocalCtxMem lctx h11 i11 p11 ⋆
                                                          R11) m11 ∧
                                                        ∀ m12,
                                                          (lkLocalCtxMem lctx node
                                                            (idxNum + 1#64) p11 ⋆ R11) m12 →
                                                          Q (decl, ()) m12)
                                                    (fun _ _ _ _ => False))
                                                (fun _ _ _ _ => False))
                                          (fun _ _ _ _ => False))
                                      (fun _ _ _ _ => False))
                                  (fun _ _ _ _ => False))
                            (fun _ _ _ _ => False))
                      (fun _ _ _ _ => False))
                  (fun _ _ _ _ => False))
                (fun _ _ _ _ => False))
              (fun _ _ _ _ => False))
            (fun _ _ _ _ => False)

@[expose] def lkLctxMkCdeclFreshSpec : Spec [i64, i64, i64, i64, i64, i32] [i64] :=
  fun (rt, lctx, ng, uname, ty, bi, ()) m Q _ =>
    if lctx = 0#64 ∨ ng = 0#64 then
      Q (0#64, ()) m
    else
      lkNgenNextSpec (rt, ng, ()) m
        (fun (fid, ()) m1 =>
          if fid = 0#64 then Q (0#64, ()) m1
          else
            lkIncSpec (fid, ()) m1
              (fun () m2 =>
                lkExprMkFVarSpec (rt, fid, ()) m2
                  (fun (fv, ()) m3 =>
                    if fv = 0#64 then
                      lkDecCoreSpec (rt, fid, ()) m3
                        (fun _ m4 => Q (0#64, ()) m4) (fun _ _ _ _ => False)
                    else
                      lkLctxMkCdeclSpec (rt, lctx, fid, uname, ty, bi, ()) m3
                        (fun (decl, ()) m4 =>
                          if decl = 0#64 then
                            lkDecCoreSpec (rt, fv, ()) m4
                              (fun _ m5 =>
                                lkDecCoreSpec (rt, fid, ()) m5
                                  (fun _ m6 => Q (0#64, ()) m6) (fun _ _ _ _ => False))
                              (fun _ _ _ _ => False)
                          else
                            lkDecCoreSpec (rt, decl, ()) m4
                              (fun _ m5 =>
                                lkDecCoreSpec (rt, fid, ()) m5
                                  (fun _ m6 => Q (fv, ()) m6) (fun _ _ _ _ => False))
                              (fun _ _ _ _ => False))
                        (fun _ _ _ _ => False))
                  (fun _ _ _ _ => False))
              (fun _ _ _ _ => False))
        (fun _ _ _ _ => False)

@[expose] def lkLctxMkLdeclFreshSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (rt, lctx, ng, uname, ty, val, ()) m Q _ =>
    if lctx = 0#64 ∨ ng = 0#64 then
      Q (0#64, ()) m
    else
      lkNgenNextSpec (rt, ng, ()) m
        (fun (fid, ()) m1 =>
          if fid = 0#64 then Q (0#64, ()) m1
          else
            lkIncSpec (fid, ()) m1
              (fun () m2 =>
                lkExprMkFVarSpec (rt, fid, ()) m2
                  (fun (fv, ()) m3 =>
                    if fv = 0#64 then
                      lkDecCoreSpec (rt, fid, ()) m3
                        (fun _ m4 => Q (0#64, ()) m4) (fun _ _ _ _ => False)
                    else
                      lkLctxMkLdeclSpec (rt, lctx, fid, uname, ty, val, ()) m3
                        (fun (decl, ()) m4 =>
                          if decl = 0#64 then
                            lkDecCoreSpec (rt, fv, ()) m4
                              (fun _ m5 =>
                                lkDecCoreSpec (rt, fid, ()) m5
                                  (fun _ m6 => Q (0#64, ()) m6) (fun _ _ _ _ => False))
                              (fun _ _ _ _ => False)
                          else
                            lkDecCoreSpec (rt, decl, ()) m4
                              (fun _ m5 =>
                                lkDecCoreSpec (rt, fid, ()) m5
                                  (fun _ m6 => Q (fv, ()) m6) (fun _ _ _ _ => False))
                              (fun _ _ _ _ => False))
                        (fun _ _ _ _ => False))
                  (fun _ _ _ _ => False))
              (fun _ _ _ _ => False))
        (fun _ _ _ _ => False)

end

/-! ## 2. Monotonicity & Region Helpers -/

private theorem region16_to_cells {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p 16 ⋆ R) m) :
    ∃ w0 w1 : BitVec 64, (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ R) m := by
  have hsp : region p 16 = (region p 8 ⋆ region (p + 8#64) 8) :=
    (region_merge_eq (a := p) (n1 := 8) (n2 := 8) (n := 16) (by decide) (by decide)).symm
  rw [hsp] at hm
  obtain ⟨w0, h1⟩ := sep_ex_l.mp (sep_mono (fun _ hx => region_to_cell_bits (b := 8) hx)
    (sep_cast hm (by ac_rfl) : (region p 8 ⋆ (region (p + 8#64) 8 ⋆ R)) m))
  change (cell64 p w0 ⋆ _) m at h1
  obtain ⟨w1, h2⟩ := sep_ex_l.mp (sep_mono (fun _ hx => region_to_cell_bits (b := 8) hx)
    (sep_cast h1 (by ac_rfl) : (region (p + 8#64) 8 ⋆ (cell64 p w0 ⋆ R)) m))
  change (cell64 (p + 8#64) w1 ⋆ _) m at h2
  exact ⟨w0, w1, sep_cast h2 (by ac_rfl)⟩

private theorem region24_to_cells' {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p 24 ⋆ R) m) :
    ∃ w0 w1 w2 : BitVec 64,
      (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2 ⋆ R) m := by
  have hsp : region p 24 = (region p 8 ⋆ region (p + 8#64) 16) :=
    (region_merge_eq (a := p) (n1 := 8) (n2 := 16) (n := 24) (by decide) (by decide)).symm
  rw [hsp] at hm
  obtain ⟨w0, h1⟩ := sep_ex_l.mp (sep_mono (fun _ hx => region_to_cell_bits (b := 8) hx)
    (sep_cast hm (by ac_rfl) : (region p 8 ⋆ (region (p + 8#64) 16 ⋆ R)) m))
  change (cell64 p w0 ⋆ _) m at h1
  obtain ⟨w1, w2, h2⟩ := region16_to_cells
    (sep_cast h1 (by ac_rfl) : (region (p + 8#64) 16 ⋆ (cell64 p w0 ⋆ R)) m)
  rw [show p + 8#64 + 8#64 = p + 16#64 by rw [BitVec.add_assoc]; rfl] at h2
  exact ⟨w0, w1, w2, sep_cast h2 (by ac_rfl)⟩

private theorem lkIncSpec_mono' {o : BitVec 64} {m : Mem 64} {Q1 Q2 : Post []} {X1 X2 : XPost}
    (h : lkIncSpec (o, ()) m Q1 X1) (himp : ∀ r m', Q1 r m' → Q2 r m') :
    lkIncSpec (o, ()) m Q2 X2 := by
  dsimp only [lkIncSpec] at h ⊢
  by_cases hskip : o = 0#64 ∨ isTaggedScalar o = true
  · rw [ite_eq_left hskip] at h ⊢; exact himp _ _ h
  · rw [ite_eq_right hskip] at h ⊢
    rcases h with ⟨hdr, R, hm, hk⟩
    exact ⟨hdr, R, hm, fun m' hm' => himp _ _ (hk m' hm')⟩

private theorem lkDecCoreSpec_mono' {rt o : BitVec 64} {m : Mem 64}
    {Q1 Q2 : Post [i32]} {X1 X2 : XPost}
    (h : lkDecCoreSpec (rt, o, ()) m Q1 X1) (himp : ∀ r m', Q1 r m' → Q2 r m') :
    lkDecCoreSpec (rt, o, ()) m Q2 X2 := by
  rcases h with (h1 | h2) | h3
  · left; left
    rcases h1 with ⟨Hh, Hp, F, hm, hbr⟩
    refine ⟨Hh, Hp, F, hm, ?_⟩
    rcases hbr with ⟨po, hpo, hq⟩ | ⟨hcond, hk⟩ | ⟨eo, Hh', ms, hH, hlr, hwd, hcap, hk⟩
    · exact Or.inl ⟨po, hpo, himp _ _ hq⟩
    · exact Or.inr (Or.inl ⟨hcond, fun m' hc hm' => himp _ _ (hk m' hc hm')⟩)
    · exact Or.inr (Or.inr ⟨eo, Hh', ms, hH, hlr, hwd, hcap,
        fun m' hc hm' => himp _ _ (hk m' hc hm')⟩)
  · left; right
    rcases h2 with ⟨Hh, Hp, F, hm, hbr⟩
    refine ⟨Hh, Hp, F, hm, ?_⟩
    rcases hbr with ⟨po, hpo, hq⟩ | ⟨hcond, hk⟩ | ⟨eo, st, postH, hH, hlr, hwd, hk⟩
    · exact Or.inl ⟨po, hpo, himp _ _ hq⟩
    · exact Or.inr (Or.inl ⟨hcond, fun m' hm' => himp _ _ (hk m' hm')⟩)
    · exact Or.inr (Or.inr ⟨eo, st, postH, hH, hlr, hwd,
        fun Hh' m' hp hm' => himp _ _ (hk Hh' m' hp hm')⟩)
  · right
    dsimp only [lkDecNonFreeSpec] at h3 ⊢
    by_cases hskip : o = 0#64 ∨ isTaggedScalar o = true
    · rw [ite_eq_left hskip] at h3 ⊢; exact himp _ _ h3
    · rw [ite_eq_right hskip] at h3 ⊢
      rcases h3 with ⟨hdr, R, hnl, hm, hk⟩
      exact ⟨hdr, R, hnl, hm, fun m' hm' => himp _ _ (hk m' hm')⟩

private theorem lkAllocCtorRegionSpec_mono' {rt : BitVec 64} {tag no ss : BitVec 32}
    {m : Mem 64} {Q1 Q2 : Post [i64]} {X1 X2 : XPost}
    (h : lkAllocCtorRegionSpec (rt, tag, no, ss, ()) m Q1 X1)
    (himp : ∀ r m', Q1 r m' → Q2 r m') :
    lkAllocCtorRegionSpec (rt, tag, no, ss, ()) m Q2 X2 := by
  dsimp only [lkAllocCtorRegionSpec] at h ⊢
  by_cases hbad : lkMaxCtorTag < tag.toNat ∨ lkMaxCtorNumObjs < no.toNat ∨
      lkMaxCtorScalarsSize < ss.toNat
  · rw [ite_eq_left hbad] at h ⊢; exact himp _ _ h
  · rw [ite_eq_right hbad] at h ⊢
    rcases h with ⟨regs, live, rm, R, hm, hk⟩
    exact ⟨regs, live, rm, R, hm, fun p m' hp => himp _ _ (hk p m' hp)⟩

private theorem lkCtorSetSpec_mono' {o v : BitVec 64} {i : BitVec 32} {m : Mem 64}
    {Q1 Q2 : Post []} {X1 X2 : XPost}
    (h : lkCtorSetSpec (o, i, v, ()) m Q1 X1) (himp : ∀ r m', Q1 r m' → Q2 r m') :
    lkCtorSetSpec (o, i, v, ()) m Q2 X2 := by
  rcases h with ⟨old, R, hm, hk⟩; exact ⟨old, R, hm, fun m' hm' => himp _ _ (hk m' hm')⟩

private theorem lkCtorSetU8Spec_mono' {o : BitVec 64} {off v : BitVec 32} {m : Mem 64}
    {Q1 Q2 : Post []} {X1 X2 : XPost}
    (h : lkCtorSetU8Spec (o, off, v, ()) m Q1 X1) (himp : ∀ r m', Q1 r m' → Q2 r m') :
    lkCtorSetU8Spec (o, off, v, ()) m Q2 X2 := by
  rcases h with ⟨old, R, hm, hk⟩; exact ⟨old, R, hm, fun m' hm' => himp _ _ (hk m' hm')⟩

private theorem lkCtorSetU64Spec_mono' {o v : BitVec 64} {off : BitVec 32} {m : Mem 64}
    {Q1 Q2 : Post []} {X1 X2 : XPost}
    (h : lkCtorSetU64Spec (o, off, v, ()) m Q1 X1) (himp : ∀ r m', Q1 r m' → Q2 r m') :
    lkCtorSetU64Spec (o, off, v, ()) m Q2 X2 := by
  rcases h with ⟨old, R, hm, hk⟩; exact ⟨old, R, hm, fun m' hm' => himp _ _ (hk m' hm')⟩

private theorem lkNameMkNumSpec_mono' {rt pre num : BitVec 64} {m : Mem 64}
    {Q1 Q2 : Post [i64]} {X1 X2 : XPost}
    (h : lkNameMkNumSpec (rt, pre, num, ()) m Q1 X1) (himp : ∀ r m', Q1 r m' → Q2 r m') :
    lkNameMkNumSpec (rt, pre, num, ()) m Q2 X2 := by
  rcases h with ⟨ph, nh, regs, live, rm, R, h1, h2, hm, hoom, hok⟩
  refine ⟨ph, nh, regs, live, rm, R, h1, h2, hm, ?_, fun p m' hp => himp _ _ (hok p m' hp)⟩
  intro m1 ho hm1
  exact lkDecCoreSpec_mono' (hoom m1 ho hm1) fun _ m2 h2 =>
    lkDecCoreSpec_mono' h2 fun _ m3 h3 => himp _ _ h3

private theorem lkExprMkFVarSpec_mono' {rt fid : BitVec 64} {m : Mem 64}
    {Q1 Q2 : Post [i64]} {X1 X2 : XPost}
    (h : lkExprMkFVarSpec (rt, fid, ()) m Q1 X1) (himp : ∀ r m', Q1 r m' → Q2 r m') :
    lkExprMkFVarSpec (rt, fid, ()) m Q2 X2 := by
  rcases h with ⟨nh, regs, live, rm, R, h1, hm, hoom, hok⟩
  refine ⟨nh, regs, live, rm, R, h1, hm, ?_, fun p m' hp => himp _ _ (hok p m' hp)⟩
  intro m1 ho hm1
  exact lkDecCoreSpec_mono' (hoom m1 ho hm1) fun _ m2 h2 => himp _ _ h2

private theorem lkNgenNextSpec_mono' {rt ng : BitVec 64} {m : Mem 64}
    {Q1 Q2 : Post [i64]} {X1 X2 : XPost}
    (h : lkNgenNextSpec (rt, ng, ()) m Q1 X1) (himp : ∀ r m', Q1 r m' → Q2 r m') :
    lkNgenNextSpec (rt, ng, ()) m Q2 X2 := by
  rcases h with ⟨pfx, idx, R, hm, hbr⟩
  refine ⟨pfx, idx, R, hm, ?_⟩
  by_cases hmax : idx = 0xFFFFFFFF#64
  · rw [ite_eq_left hmax] at hbr ⊢
    refine lkIncSpec_mono' hbr fun () m1 h1 =>
      lkNameMkNumSpec_mono' h1 fun (np, ()) m2 h2 => ?_
    dsimp only at h2 ⊢
    by_cases hnp0 : np = 0#64
    · rw [ite_eq_left hnp0] at h2 ⊢; exact himp _ _ h2
    · rw [ite_eq_right hnp0] at h2 ⊢
      refine lkIncSpec_mono' h2 fun () m3 h3 =>
        lkNameMkNumSpec_mono' h3 fun (r, ()) m4 h4 => ?_
      dsimp only at h4 ⊢
      by_cases hr0 : r = 0#64
      · rw [ite_eq_left hr0] at h4 ⊢; exact lkDecCoreSpec_mono' h4 fun _ m5 h5 => himp _ _ h5
      · rw [ite_eq_right hr0] at h4 ⊢
        refine lkDecCoreSpec_mono' h4 fun _ m5 ⟨op, oi, R5, hm5, hk⟩ =>
          ⟨op, oi, R5, hm5, fun m6 hm6 => himp _ _ (hk m6 hm6)⟩
  · rw [ite_eq_right hmax] at hbr ⊢
    refine lkIncSpec_mono' hbr fun () m1 h1 =>
      lkNameMkNumSpec_mono' h1 fun (r, ()) m2 h2 => ?_
    dsimp only at h2 ⊢
    by_cases hr0 : r = 0#64
    · rw [ite_eq_left hr0] at h2 ⊢; exact himp _ _ h2
    · rw [ite_eq_right hr0] at h2 ⊢
      rcases h2 with ⟨op, oi, R2, hm2, hk⟩
      exact ⟨op, oi, R2, hm2, fun m3 hm3 => himp _ _ (hk m3 hm3)⟩

private theorem lkLdeclMkCdeclSpec_mono' {rt idx fid uname ty : BitVec 64} {bi : BitVec 32}
    {m : Mem 64} {Q1 Q2 : Post [i64]} {X1 X2 : XPost}
    (h : lkLdeclMkCdeclSpec (rt, idx, fid, uname, ty, bi, ()) m Q1 X1)
    (himp : ∀ r m', Q1 r m' → Q2 r m') :
    lkLdeclMkCdeclSpec (rt, idx, fid, uname, ty, bi, ()) m Q2 X2 := by
  dsimp only [lkLdeclMkCdeclSpec] at h ⊢
  refine lkAllocCtorRegionSpec_mono' h fun (o, ()) m1 h1 => ?_
  by_cases ho0 : o = 0#64
  · rw [ite_eq_left ho0] at h1 ⊢
    exact lkDecCoreSpec_mono' h1 fun _ m2 h2 => lkDecCoreSpec_mono' h2 fun _ m3 h3 =>
      lkDecCoreSpec_mono' h3 fun _ m4 h4 => lkDecCoreSpec_mono' h4 fun _ m5 h5 => himp _ _ h5
  · rw [ite_eq_right ho0] at h1 ⊢
    exact lkCtorSetSpec_mono' h1 fun () m2 h2 => lkCtorSetSpec_mono' h2 fun () m3 h3 =>
      lkCtorSetSpec_mono' h3 fun () m4 h4 => lkCtorSetSpec_mono' h4 fun () m5 h5 =>
        lkCtorSetU8Spec_mono' h5 fun () m6 h6 => himp _ _ h6

private theorem lkLdeclMkLdeclSpec_mono' {rt idx fid uname ty val : BitVec 64}
    {m : Mem 64} {Q1 Q2 : Post [i64]} {X1 X2 : XPost}
    (h : lkLdeclMkLdeclSpec (rt, idx, fid, uname, ty, val, ()) m Q1 X1)
    (himp : ∀ r m', Q1 r m' → Q2 r m') :
    lkLdeclMkLdeclSpec (rt, idx, fid, uname, ty, val, ()) m Q2 X2 := by
  dsimp only [lkLdeclMkLdeclSpec] at h ⊢
  refine lkAllocCtorRegionSpec_mono' h fun (o, ()) m1 h1 => ?_
  by_cases ho0 : o = 0#64
  · rw [ite_eq_left ho0] at h1 ⊢
    exact lkDecCoreSpec_mono' h1 fun _ m2 h2 => lkDecCoreSpec_mono' h2 fun _ m3 h3 =>
      lkDecCoreSpec_mono' h3 fun _ m4 h4 => lkDecCoreSpec_mono' h4 fun _ m5 h5 =>
        lkDecCoreSpec_mono' h5 fun _ m6 h6 => himp _ _ h6
  · rw [ite_eq_right ho0] at h1 ⊢
    exact lkCtorSetSpec_mono' h1 fun () m2 h2 => lkCtorSetSpec_mono' h2 fun () m3 h3 =>
      lkCtorSetSpec_mono' h3 fun () m4 h4 => lkCtorSetSpec_mono' h4 fun () m5 h5 =>
        lkCtorSetSpec_mono' h5 fun () m6 h6 => himp _ _ h6

private theorem lkNameHashSpec_mono' {n : BitVec 64} {m : Mem 64}
    {Q1 Q2 : Post [i64]} {X1 X2 : XPost}
    (h : lkNameHashSpec (n, ()) m Q1 X1) (himp : ∀ r m', Q1 r m' → Q2 r m') :
    lkNameHashSpec (n, ()) m Q2 X2 := by
  dsimp only [lkNameHashSpec] at h ⊢
  by_cases hs : isTaggedScalar n = true
  · rw [ite_eq_left hs] at h ⊢; exact himp _ _ h
  · rw [ite_eq_right hs] at h ⊢
    rcases h with ⟨hh, R, hm, hq⟩; exact ⟨hh, R, hm, himp _ _ hq⟩

private theorem lkLctxMkCdeclSpec_mono' {rt lctx fid uname ty : BitVec 64} {bi : BitVec 32}
    {m : Mem 64} {Q1 Q2 : Post [i64]} {X1 X2 : XPost}
    (h : lkLctxMkCdeclSpec (rt, lctx, fid, uname, ty, bi, ()) m Q1 X1)
    (himp : ∀ r m', Q1 r m' → Q2 r m') :
    lkLctxMkCdeclSpec (rt, lctx, fid, uname, ty, bi, ()) m Q2 X2 := by
  dsimp only [lkLctxMkCdeclSpec] at h ⊢
  by_cases hb : lctx = 0#64 ∨ fid = 0#64 ∨ uname = 0#64 ∨ ty = 0#64
  · rw [ite_eq_left hb] at h ⊢; exact himp _ _ h
  · rw [ite_eq_right hb] at h ⊢
    rcases h with ⟨idxNum, R0, hm0, hbr⟩
    refine ⟨idxNum, R0, hm0, ?_⟩
    by_cases hov : (0x7FFFFFFFFFFFFFFF#64 : BitVec 64).ult idxNum = true
    · rw [ite_eq_left hov] at hbr ⊢; exact himp _ _ hbr
    · rw [ite_eq_right hov] at hbr ⊢
      refine lkIncSpec_mono' hbr fun () m1 h1 => lkIncSpec_mono' h1 fun () m2 h2 =>
        lkIncSpec_mono' h2 fun () m3 h3 => lkLdeclMkCdeclSpec_mono' h3 fun (decl, ()) m4 h4 => ?_
      by_cases hd0 : decl = 0#64
      · rw [ite_eq_left hd0] at h4 ⊢; exact himp _ _ h4
      · rw [ite_eq_right hd0] at h4 ⊢
        refine lkAllocCtorRegionSpec_mono' h4 fun (node, ()) m5 h5 => ?_
        by_cases hn0 : node = 0#64
        · rw [ite_eq_left hn0] at h5 ⊢; exact lkDecCoreSpec_mono' h5 fun _ m6 h6 => himp _ _ h6
        · rw [ite_eq_right hn0] at h5 ⊢
          exact lkNameHashSpec_mono' h5 fun (hh, ()) m6 h6 =>
            lkIncSpec_mono' h6 fun () m7 h7 =>
              lkCtorSetSpec_mono' h7 fun () m8 ⟨h8, R8, hm8, hs8⟩ =>
              ⟨h8, R8, hm8, lkCtorSetSpec_mono' hs8 fun () m9 h9 =>
                lkCtorSetU64Spec_mono' h9 fun () m10 ⟨h10, i10, p10, R10, hm10, hk⟩ =>
                  ⟨h10, i10, p10, R10, hm10, fun m11 hm11 => himp _ _ (hk m11 hm11)⟩⟩

private theorem lkLctxMkLdeclSpec_mono' {rt lctx fid uname ty val : BitVec 64}
    {m : Mem 64} {Q1 Q2 : Post [i64]} {X1 X2 : XPost}
    (h : lkLctxMkLdeclSpec (rt, lctx, fid, uname, ty, val, ()) m Q1 X1)
    (himp : ∀ r m', Q1 r m' → Q2 r m') :
    lkLctxMkLdeclSpec (rt, lctx, fid, uname, ty, val, ()) m Q2 X2 := by
  dsimp only [lkLctxMkLdeclSpec] at h ⊢
  by_cases hb : lctx = 0#64 ∨ fid = 0#64 ∨ uname = 0#64 ∨ ty = 0#64 ∨ val = 0#64
  · rw [ite_eq_left hb] at h ⊢; exact himp _ _ h
  · rw [ite_eq_right hb] at h ⊢
    rcases h with ⟨idxNum, R0, hm0, hbr⟩
    refine ⟨idxNum, R0, hm0, ?_⟩
    by_cases hov : (0x7FFFFFFFFFFFFFFF#64 : BitVec 64).ult idxNum = true
    · rw [ite_eq_left hov] at hbr ⊢; exact himp _ _ hbr
    · rw [ite_eq_right hov] at hbr ⊢
      refine lkIncSpec_mono' hbr fun () m1 h1 => lkIncSpec_mono' h1 fun () m2 h2 =>
        lkIncSpec_mono' h2 fun () m3 h3 => lkIncSpec_mono' h3 fun () m4 h4 =>
          lkLdeclMkLdeclSpec_mono' h4 fun (decl, ()) m5 h5 => ?_
      by_cases hd0 : decl = 0#64
      · rw [ite_eq_left hd0] at h5 ⊢; exact himp _ _ h5
      · rw [ite_eq_right hd0] at h5 ⊢
        refine lkAllocCtorRegionSpec_mono' h5 fun (node, ()) m6 h6 => ?_
        by_cases hn0 : node = 0#64
        · rw [ite_eq_left hn0] at h6 ⊢; exact lkDecCoreSpec_mono' h6 fun _ m7 h7 => himp _ _ h7
        · rw [ite_eq_right hn0] at h6 ⊢
          exact lkNameHashSpec_mono' h6 fun (hh, ()) m7 h7 =>
            lkIncSpec_mono' h7 fun () m8 h8 =>
              lkCtorSetSpec_mono' h8 fun () m9 ⟨h9, R9, hm9, hs9⟩ =>
              ⟨h9, R9, hm9, lkCtorSetSpec_mono' hs9 fun () m10 h10 =>
                lkCtorSetU64Spec_mono' h10 fun () m11 ⟨h11, i11, p11, R11, hm11, hk⟩ =>
                  ⟨h11, i11, p11, R11, hm11, fun m12 hm12 => himp _ _ (hk m12 hm12)⟩⟩

private theorem dec_scalar_one (rt : BitVec 64) (m0 : Mem 64) (P : Post [i32]) (E : XPost)
    (hp : P (0#32, ()) m0) : lkDecCoreSpec (rt, 1#64, ()) m0 P E := by
  right; dsimp only [lkDecNonFreeSpec]
  rw [ite_eq_left (Or.inr (by decide : isTaggedScalar 1#64 = true))]; exact hp

/-! ## 3. FrameCalc WP Proofs for All 23 Core Functions -/

public section

theorem lk_ngen_init_wp (Γ : Env) (hInc : Γ.Has "lk_inc" lkIncSpec) :
    ∀ xs m Q X, lkNgenInitSpec xs m Q X → Func.wp Γ lk_ngen_init.body xs m Q X := by
  dsimp [lk_ngen_init]; rintro ⟨ng, pfx, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_ngen_init_body; dsimp only [lkNgenInitSpec] at hspec
  apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
  refine lkIncSpec_mono' hspec fun () m1 ⟨R, hm1, hQ⟩ => ?_
  obtain ⟨w0, w1, hm1c⟩ := region16_to_cells hm1
  sym => fsteps; tactic => rename_i hm2; unfold lkNameGenMem; framecalc using hm2

theorem lk_ngen_destroy_wp (Γ : Env) (hDec : Γ.Has "lk_dec" lkDecCoreSpec) :
    ∀ xs m Q X, lkNgenDestroySpec xs m Q X → Func.wp Γ lk_ngen_destroy.body xs m Q X := by
  dsimp [lk_ngen_destroy]; rintro ⟨rt, ng, ⟨⟩⟩ m Q X ⟨pfx, idx, R, hm, hk⟩
  unfold lkNameGenMem at hm; unfold Func.wp lk_ngen_destroy_body
  sym =>
    fsteps_nogrp
    ftactic =>
      rename_i m1 hm1
      have hm1' : (lkNameGenMem ng 1#64 0#64 ⋆ R) m1 := by unfold lkNameGenMem; framecalc using hm1
      apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
      exact lkDecCoreSpec_mono' (hk m1 hm1') fun _ m2 hQ2 => hQ2

theorem lk_ngen_next_wp (Γ : Env)
    (hBox : Γ.Has "lk_box" lkBoxSpec)
    (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hDec : Γ.Has "lk_dec" lkDecCoreSpec)
    (hMkNum : Γ.Has "lk_name_mk_num" lkNameMkNumSpec) :
    ∀ xs m Q X, lkNgenNextSpec xs m Q X → Func.wp Γ lk_ngen_next.body xs m Q X := by
  dsimp [lk_ngen_next]; rintro ⟨rt, ng, ⟨⟩⟩ m Q X ⟨pfx, idx, R, hm, hbr⟩
  unfold lkNameGenMem at hm; unfold Func.wp lk_ngen_next_body
  by_cases hmax : idx = 0xFFFFFFFF#64
  · rw [ite_eq_left hmax] at hbr; subst hmax
    sym =>
      fsteps_nogrp
      ftactic =>
        apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
        refine lkIncSpec_mono' hbr fun () m1 h1 => ?_
        sym =>
          fsteps_nogrp
          ftactic =>
            apply wp_call_of_spec; apply hBox; dsimp only [vals, Arg.val, lkBoxSpec]
            sym =>
              fsteps_nogrp
              ftactic =>
                apply wp_call_of_spec; apply hMkNum; dsimp only [vals, Arg.val]
                refine lkNameMkNumSpec_mono' h1 fun (np, ()) m2 h2 => ?_
                dsimp only at h2
                by_cases hnp0 : np = 0#64
                · rw [ite_eq_left hnp0] at h2; subst hnp0; sym => fsteps
                · rw [ite_eq_right hnp0] at h2
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
                      refine lkIncSpec_mono' h2 fun () m3 h3 => ?_
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          apply wp_call_of_spec; apply hBox; dsimp only [vals, Arg.val, lkBoxSpec]
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              apply wp_call_of_spec; apply hMkNum; dsimp only [vals, Arg.val]
                              refine lkNameMkNumSpec_mono' h3 fun (r, ()) m4 h4 => ?_
                              dsimp only at h4
                              by_cases hr0 : r = 0#64
                              · rw [ite_eq_left hr0] at h4; subst hr0
                                sym =>
                                  fsteps_nogrp
                                  ftactic =>
                                    apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                                    exact lkDecCoreSpec_mono' h4 fun _ m5 hQ5 => by sym => fsteps
                              · rw [ite_eq_right hr0] at h4
                                sym =>
                                  fsteps_nogrp
                                  ftactic =>
                                    apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                                    refine lkDecCoreSpec_mono' h4
                                      fun _ m5 ⟨oldP, oldI, R5, hm5, hQ5⟩ => ?_
                                    unfold lkNameGenMem at hm5
                                    clear hBox hInc hDec hMkNum hm R
                                    sym =>
                                      fsteps
                                      tactic =>
                                        rename_i hm6; unfold lkNameGenMem; framecalc using hm6
  · rw [ite_eq_right hmax] at hbr
    sym =>
      fsteps_nogrp
      ftactic =>
        apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
        refine lkIncSpec_mono' hbr fun () m1 h1 => ?_
        sym =>
          fsteps_nogrp
          ftactic =>
            apply wp_call_of_spec; apply hBox; dsimp only [vals, Arg.val, lkBoxSpec]
            sym =>
              fsteps_nogrp
              ftactic =>
                apply wp_call_of_spec; apply hMkNum; dsimp only [vals, Arg.val]
                refine lkNameMkNumSpec_mono' h1 fun (r, ()) m2 h2 => ?_
                dsimp only at h2
                by_cases hr0 : r = 0#64
                · rw [ite_eq_left hr0] at h2; subst hr0; sym => fsteps
                · rw [ite_eq_right hr0] at h2
                  rcases h2 with ⟨oldP, oldI, R2, hm2, hQ2⟩
                  unfold lkNameGenMem at hm2
                  clear hBox hInc hDec hMkNum hm R
                  sym =>
                    fsteps
                    tactic =>
                      rename_i hm3; unfold lkNameGenMem; framecalc using hm3

theorem lk_ngen_mk_child_wp (Γ : Env) (hNext : Γ.Has "lk_ngen_next" lkNgenNextSpec) :
    ∀ xs m Q X, lkNgenMkChildSpec xs m Q X → Func.wp Γ lk_ngen_mk_child.body xs m Q X := by
  dsimp [lk_ngen_mk_child]; rintro ⟨rt, ng, childOut, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_ngen_mk_child_body; dsimp only [lkNgenMkChildSpec] at hspec
  apply wp_call_of_spec; apply hNext; dsimp only [vals, Arg.val]
  refine lkNgenNextSpec_mono' hspec fun (p, ()) m1 h1 => ?_
  by_cases hp0 : p = 0#64
  · rw [ite_eq_left hp0] at h1; subst hp0; sym => fsteps
  · rw [ite_eq_right hp0] at h1
    rcases h1 with ⟨R, hm1, hQ⟩
    obtain ⟨w0, w1, hm1c⟩ := region16_to_cells hm1
    sym => fsteps; tactic => rename_i hm2; unfold lkNameGenMem; framecalc using hm2

theorem lk_ldecl_mk_cdecl_wp (Γ : Env)
    (hAlloc : Γ.Has "lk_alloc_ctor" lkAllocCtorRegionSpec)
    (hDec : Γ.Has "lk_dec" lkDecCoreSpec)
    (hSet : Γ.Has "lk_ctor_set" lkCtorSetSpec)
    (hSetU8 : Γ.Has "lk_ctor_set_uint8" lkCtorSetU8Spec) :
    ∀ xs m Q X, lkLdeclMkCdeclSpec xs m Q X → Func.wp Γ lk_ldecl_mk_cdecl.body xs m Q X := by
  dsimp [lk_ldecl_mk_cdecl]; rintro ⟨rt, idx, fid, uname, ty, bi, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_ldecl_mk_cdecl_body; dsimp only [lkLdeclMkCdeclSpec] at hspec
  apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val]
  refine lkAllocCtorRegionSpec_mono' hspec fun (o, ()) m1 h1 => ?_
  by_cases ho0 : o = 0#64
  · rw [ite_eq_left ho0] at h1; subst ho0
    sym =>
      fsteps_nogrp
      ftactic =>
        apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
        refine lkDecCoreSpec_mono' h1 fun _ m2 h2 => ?_
        sym =>
          fsteps_nogrp
          ftactic =>
            apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
            refine lkDecCoreSpec_mono' h2 fun _ m3 h3 => ?_
            sym =>
              fsteps_nogrp
              ftactic =>
                apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                refine lkDecCoreSpec_mono' h3 fun _ m4 h4 => ?_
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                    exact lkDecCoreSpec_mono' h4 fun _ m5 hQ5 => by sym => fsteps
  · rw [ite_eq_right ho0] at h1
    sym =>
      fsteps_nogrp
      ftactic =>
        apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val]
        refine lkCtorSetSpec_mono' h1 fun () m2 h2 => ?_
        sym =>
          fsteps_nogrp
          ftactic =>
            apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val]
            refine lkCtorSetSpec_mono' h2 fun () m3 h3 => ?_
            sym =>
              fsteps_nogrp
              ftactic =>
                apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val]
                refine lkCtorSetSpec_mono' h3 fun () m4 h4 => ?_
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val]
                    refine lkCtorSetSpec_mono' h4 fun () m5 h5 => ?_
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        apply wp_call_of_spec; apply hSetU8; dsimp only [vals, Arg.val]
                        exact lkCtorSetU8Spec_mono' h5 fun () m6 hQ6 => by sym => fsteps

theorem lk_ldecl_mk_ldecl_wp (Γ : Env)
    (hAlloc : Γ.Has "lk_alloc_ctor" lkAllocCtorRegionSpec)
    (hDec : Γ.Has "lk_dec" lkDecCoreSpec)
    (hSet : Γ.Has "lk_ctor_set" lkCtorSetSpec) :
    ∀ xs m Q X, lkLdeclMkLdeclSpec xs m Q X → Func.wp Γ lk_ldecl_mk_ldecl.body xs m Q X := by
  dsimp [lk_ldecl_mk_ldecl]; rintro ⟨rt, idx, fid, uname, ty, val, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_ldecl_mk_ldecl_body; dsimp only [lkLdeclMkLdeclSpec] at hspec
  apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val]
  refine lkAllocCtorRegionSpec_mono' hspec fun (o, ()) m1 h1 => ?_
  by_cases ho0 : o = 0#64
  · rw [ite_eq_left ho0] at h1; subst ho0
    sym =>
      fsteps_nogrp
      ftactic =>
        apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
        refine lkDecCoreSpec_mono' h1 fun _ m2 h2 => ?_
        sym =>
          fsteps_nogrp
          ftactic =>
            apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
            refine lkDecCoreSpec_mono' h2 fun _ m3 h3 => ?_
            sym =>
              fsteps_nogrp
              ftactic =>
                apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                refine lkDecCoreSpec_mono' h3 fun _ m4 h4 => ?_
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                    refine lkDecCoreSpec_mono' h4 fun _ m5 h5 => ?_
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                        exact lkDecCoreSpec_mono' h5 fun _ m6 hQ6 => by sym => fsteps
  · rw [ite_eq_right ho0] at h1
    sym =>
      fsteps_nogrp
      ftactic =>
        apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val]
        refine lkCtorSetSpec_mono' h1 fun () m2 h2 => ?_
        sym =>
          fsteps_nogrp
          ftactic =>
            apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val]
            refine lkCtorSetSpec_mono' h2 fun () m3 h3 => ?_
            sym =>
              fsteps_nogrp
              ftactic =>
                apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val]
                refine lkCtorSetSpec_mono' h3 fun () m4 h4 => ?_
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val]
                    refine lkCtorSetSpec_mono' h4 fun () m5 h5 => ?_
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val]
                        exact lkCtorSetSpec_mono' h5 fun () m6 hQ6 => by sym => fsteps

private theorem lkObjTagSpec_mono' {o : BitVec 64} {m : Mem 64}
    {Q1 Q2 : Post [i32]} {X1 X2 : XPost}
    (h : lkObjTagSpec (o, ()) m Q1 X1) (himp : ∀ r m', Q1 r m' → Q2 r m') :
    lkObjTagSpec (o, ()) m Q2 X2 := by
  dsimp only [lkObjTagSpec] at h ⊢
  by_cases hs : isTaggedScalar o = true
  · rw [ite_eq_left hs] at h ⊢; exact himp _ _ h
  · rw [ite_eq_right hs] at h ⊢
    rcases h with ⟨hdr, R, hm, hq⟩; exact ⟨hdr, R, hm, himp _ _ hq⟩

private theorem lkCtorGetSpec_mono' {o : BitVec 64} {i : BitVec 32} {m : Mem 64}
    {Q1 Q2 : Post [i64]} {X1 X2 : XPost}
    (h : lkCtorGetSpec (o, i, ()) m Q1 X1) (himp : ∀ r m', Q1 r m' → Q2 r m') :
    lkCtorGetSpec (o, i, ()) m Q2 X2 := by
  rcases h with ⟨v, R, hm, hq⟩; exact ⟨v, R, hm, himp _ _ hq⟩

private theorem lkCtorGetU8Spec_mono' {o : BitVec 64} {off : BitVec 32} {m : Mem 64}
    {Q1 Q2 : Post [i32]} {X1 X2 : XPost}
    (h : lkCtorGetU8Spec (o, off, ()) m Q1 X1) (himp : ∀ r m', Q1 r m' → Q2 r m') :
    lkCtorGetU8Spec (o, off, ()) m Q2 X2 := by
  rcases h with ⟨v, R, hm, hq⟩; exact ⟨v, R, hm, himp _ _ hq⟩

theorem lk_ldecl_is_let_wp (Γ : Env) (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec) :
    ∀ xs m Q X, lkLdeclIsLetSpec xs m Q X → Func.wp Γ lk_ldecl_is_let.body xs m Q X := by
  dsimp [lk_ldecl_is_let]; rintro ⟨d, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_ldecl_is_let_body; dsimp only [lkLdeclIsLetSpec] at hspec
  intro Js hJs
  apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
  refine lkObjTagSpec_mono' hspec fun (t, ()) m1 h1 => ?_
  dsimp only at h1
  by_cases ht1 : t = 1#32
  · rw [ite_eq_left ht1] at h1; subst ht1
    sym => fsteps; tactic => exact hJs.1 (1#32, ()) m1 h1
  · rw [ite_eq_right ht1] at h1
    sym => fsteps; tactic => exact hJs.1 (0#32, ()) m1 h1

theorem lk_ldecl_idx_wp (Γ : Env) (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec) :
    ∀ xs m Q X, lkLdeclFieldSpec 0#32 xs m Q X → Func.wp Γ lk_ldecl_idx.body xs m Q X := by
  dsimp [lk_ldecl_idx]; rintro ⟨d, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_ldecl_idx_body; dsimp only [lkLdeclFieldSpec] at hspec
  apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
  exact lkCtorGetSpec_mono' hspec fun _ _ h => h

theorem lk_ldecl_fvar_id_wp (Γ : Env) (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec) :
    ∀ xs m Q X, lkLdeclFieldSpec 1#32 xs m Q X → Func.wp Γ lk_ldecl_fvar_id.body xs m Q X := by
  dsimp [lk_ldecl_fvar_id]; rintro ⟨d, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_ldecl_fvar_id_body; dsimp only [lkLdeclFieldSpec] at hspec
  apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
  exact lkCtorGetSpec_mono' hspec fun _ _ h => h

theorem lk_ldecl_user_name_wp (Γ : Env) (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec) :
    ∀ xs m Q X, lkLdeclFieldSpec 2#32 xs m Q X → Func.wp Γ lk_ldecl_user_name.body xs m Q X := by
  dsimp [lk_ldecl_user_name]; rintro ⟨d, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_ldecl_user_name_body; dsimp only [lkLdeclFieldSpec] at hspec
  apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
  exact lkCtorGetSpec_mono' hspec fun _ _ h => h

theorem lk_ldecl_type_wp (Γ : Env) (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec) :
    ∀ xs m Q X, lkLdeclFieldSpec 3#32 xs m Q X → Func.wp Γ lk_ldecl_type.body xs m Q X := by
  dsimp [lk_ldecl_type]; rintro ⟨d, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_ldecl_type_body; dsimp only [lkLdeclFieldSpec] at hspec
  apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
  exact lkCtorGetSpec_mono' hspec fun _ _ h => h

theorem lk_ldecl_value_wp (Γ : Env)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec) :
    ∀ xs m Q X, lkLdeclValueSpec xs m Q X → Func.wp Γ lk_ldecl_value.body xs m Q X := by
  dsimp [lk_ldecl_value]; rintro ⟨d, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_ldecl_value_body; dsimp only [lkLdeclValueSpec] at hspec
  apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
  refine lkObjTagSpec_mono' hspec fun (t, ()) m1 h1 => ?_
  by_cases ht1 : t = 1#32
  · rw [ite_eq_left ht1] at h1; subst ht1
    sym =>
      fsteps_nogrp
      ftactic =>
        apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
        exact lkCtorGetSpec_mono' h1 fun _ _ h => h
  · rw [ite_eq_right ht1] at h1; sym => fsteps

theorem lk_ldecl_binder_info_wp (Γ : Env)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGetU8 : Γ.Has "lk_ctor_get_uint8" lkCtorGetU8Spec) :
    ∀ xs m Q X, lkLdeclBinderInfoSpec xs m Q X →
      Func.wp Γ lk_ldecl_binder_info.body xs m Q X := by
  dsimp [lk_ldecl_binder_info]; rintro ⟨d, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_ldecl_binder_info_body; dsimp only [lkLdeclBinderInfoSpec] at hspec
  apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
  refine lkObjTagSpec_mono' hspec fun (t, ()) m1 h1 => ?_
  by_cases ht0 : t = 0#32
  · rw [ite_eq_left ht0] at h1; subst ht0
    sym =>
      fsteps_nogrp
      ftactic =>
        apply wp_call_of_spec; apply hGetU8; dsimp only [vals, Arg.val]
        exact lkCtorGetU8Spec_mono' h1 fun _ _ h => h
  · rw [ite_eq_right ht0] at h1; sym => fsteps

theorem lk_ldecl_mk_ref_wp (Γ : Env)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hFVar : Γ.Has "lk_expr_mk_fvar" lkExprMkFVarSpec) :
    ∀ xs m Q X, lkLdeclMkRefSpec xs m Q X → Func.wp Γ lk_ldecl_mk_ref.body xs m Q X := by
  dsimp [lk_ldecl_mk_ref]; rintro ⟨rt, d, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_ldecl_mk_ref_body; dsimp only [lkLdeclMkRefSpec] at hspec
  apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
  refine lkCtorGetSpec_mono' hspec fun (fid, ()) m1 h1 => ?_
  apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
  refine lkIncSpec_mono' h1 fun () m2 h2 => ?_
  apply wp_call_of_spec; apply hFVar; dsimp only [vals, Arg.val]
  exact lkExprMkFVarSpec_mono' h2 fun _ _ h => h

theorem lk_lctx_init_wp (Γ : Env) :
    ∀ xs m Q X, lkLctxInitSpec xs m Q X → Func.wp Γ lk_lctx_init.body xs m Q X := by
  dsimp [lk_lctx_init]; rintro ⟨lctx, pool, ⟨⟩⟩ m Q X ⟨R, hm, hQ⟩
  obtain ⟨w0, w1, w2, hmc⟩ := region24_to_cells' hm
  unfold Func.wp lk_lctx_init_body
  sym => fsteps; tactic => rename_i hm1; unfold lkLocalCtxMem; framecalc using hm1

theorem lk_lctx_destroy_wp (Γ : Env) (hDec : Γ.Has "lk_dec" lkDecCoreSpec) :
    ∀ xs m Q X, lkLctxDestroySpec xs m Q X → Func.wp Γ lk_lctx_destroy.body xs m Q X := by
  dsimp [lk_lctx_destroy]; rintro ⟨rt, lctx, ⟨⟩⟩ m Q X ⟨head, numIdx, pool, R, hm, hk⟩
  unfold lkLocalCtxMem at hm; unfold Func.wp lk_lctx_destroy_body
  sym =>
    fsteps_nogrp
    ftactic =>
      rename_i m1 hm1
      have hm1' : (lkLocalCtxMem lctx 1#64 0#64 pool ⋆ R) m1 := by
        unfold lkLocalCtxMem; framecalc using hm1
      apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
      exact lkDecCoreSpec_mono' (hk m1 hm1') fun _ m2 hQ2 => hQ2

theorem lk_lctx_num_indices_wp (Γ : Env) :
    ∀ xs m Q X, lkLctxNumIndicesSpec xs m Q X → Func.wp Γ lk_lctx_num_indices.body xs m Q X := by
  dsimp [lk_lctx_num_indices]; rintro ⟨lctx, ⟨⟩⟩ m Q X ⟨numIdx, R, hm, hQ⟩
  unfold Func.wp lk_lctx_num_indices_body; sym => fsteps

theorem lk_lctx_snapshot_wp (Γ : Env) (hInc : Γ.Has "lk_inc" lkIncSpec) :
    ∀ xs m Q X, lkLctxSnapshotSpec xs m Q X → Func.wp Γ lk_lctx_snapshot.body xs m Q X := by
  dsimp [lk_lctx_snapshot]; rintro ⟨lctx, ⟨⟩⟩ m Q X ⟨head, R, hm, hinc⟩
  unfold Func.wp lk_lctx_snapshot_body
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
      exact lkIncSpec_mono' hinc fun () m1 hQ1 => by sym => fsteps

theorem lk_lctx_restore_wp (Γ : Env) (hDec : Γ.Has "lk_dec" lkDecCoreSpec) :
    ∀ xs m Q X, lkLctxRestoreSpec xs m Q X → Func.wp Γ lk_lctx_restore.body xs m Q X := by
  dsimp [lk_lctx_restore]; rintro ⟨rt, lctx, savedHead, savedNum, ⟨⟩⟩ m Q X
    ⟨curHead, curNum, pool, R, hm, hk⟩
  unfold lkLocalCtxMem at hm; unfold Func.wp lk_lctx_restore_body
  sym =>
    fsteps_nogrp
    ftactic =>
      rename_i m1 hm1
      have hm1' : (lkLocalCtxMem lctx savedHead savedNum pool ⋆ R) m1 := by
        unfold lkLocalCtxMem; framecalc using hm1
      apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
      exact lkDecCoreSpec_mono' (hk m1 hm1') fun _ m2 hQ2 => hQ2

theorem lk_lctx_mk_cdecl_wp (Γ : Env)
    (hBox : Γ.Has "lk_box" lkBoxSpec)
    (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hDec : Γ.Has "lk_dec" lkDecCoreSpec)
    (hAlloc : Γ.Has "lk_alloc_ctor" lkAllocCtorRegionSpec)
    (hSet : Γ.Has "lk_ctor_set" lkCtorSetSpec)
    (hSetU64 : Γ.Has "lk_ctor_set_uint64" lkCtorSetU64Spec)
    (hNameHash : Γ.Has "lk_name_hash" lkNameHashSpec)
    (hMkCdecl : Γ.Has "lk_ldecl_mk_cdecl" lkLdeclMkCdeclSpec) :
    ∀ xs m Q X, lkLctxMkCdeclSpec xs m Q X → Func.wp Γ lk_lctx_mk_cdecl.body xs m Q X := by
  dsimp [lk_lctx_mk_cdecl]; rintro ⟨rt, lctx, fid, uname, ty, bi, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_lctx_mk_cdecl_body; dsimp only [lkLctxMkCdeclSpec] at hspec
  by_cases hb : lctx = 0#64 ∨ fid = 0#64 ∨ uname = 0#64 ∨ ty = 0#64
  · rw [ite_eq_left hb] at hspec
    rcases hb with rfl | rfl | rfl | rfl
    · sym => fsteps
    · by_cases h1 : lctx = 0#64
      · subst h1; sym => fsteps
      · sym => fsteps
    · by_cases h1 : lctx = 0#64
      · subst h1; sym => fsteps
      · by_cases h2 : fid = 0#64
        · subst h2; sym => fsteps
        · sym => fsteps
    · by_cases h1 : lctx = 0#64
      · subst h1; sym => fsteps
      · by_cases h2 : fid = 0#64
        · subst h2; sym => fsteps
        · by_cases h3 : uname = 0#64
          · subst h3; sym => fsteps
          · sym => fsteps
  · rw [ite_eq_right hb] at hspec
    have hl0 : lctx ≠ 0#64 := fun h => hb (Or.inl h)
    have hf0 : fid ≠ 0#64 := fun h => hb (Or.inr (Or.inl h))
    have hu0 : uname ≠ 0#64 := fun h => hb (Or.inr (Or.inr (Or.inl h)))
    have ht0 : ty ≠ 0#64 := fun h => hb (Or.inr (Or.inr (Or.inr h)))
    rcases hspec with ⟨idxNum, R0, hm0, hbr⟩; clear hb
    by_cases hov : (0x7FFFFFFFFFFFFFFF#64 : BitVec 64).ult idxNum = true
    · rw [ite_eq_left hov] at hbr; sym => fsteps
    · rw [ite_eq_right hov] at hbr
      have hultF : (0x7FFFFFFFFFFFFFFF#64 : BitVec 64).ult idxNum = false :=
        Bool.eq_false_iff.mpr hov
      clear hov
      sym =>
        fsteps_nogrp
        ftactic =>
          apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
          refine lkIncSpec_mono' hbr fun () m1 h1 => ?_
          sym =>
            fsteps_nogrp
            ftactic =>
              apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
              refine lkIncSpec_mono' h1 fun () m2 h2 => ?_
              sym =>
                fsteps_nogrp
                ftactic =>
                  apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
                  refine lkIncSpec_mono' h2 fun () m3 h3 => ?_
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      apply wp_call_of_spec; apply hBox; dsimp only [vals, Arg.val, lkBoxSpec]
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          apply wp_call_of_spec; apply hMkCdecl; dsimp only [vals, Arg.val]
                          refine lkLdeclMkCdeclSpec_mono' h3 fun (decl, ()) m4 h4 => ?_
                          by_cases hd0 : decl = 0#64
                          · rw [ite_eq_left hd0] at h4; subst hd0; sym => fsteps
                          · rw [ite_eq_right hd0] at h4
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val]
                                refine lkAllocCtorRegionSpec_mono' h4 fun (node, ()) m5 h5 => ?_
                                by_cases hn0 : node = 0#64
                                · rw [ite_eq_left hn0] at h5; subst hn0
                                  sym =>
                                    fsteps_nogrp
                                    ftactic =>
                                      apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                                      exact lkDecCoreSpec_mono' h5 fun _ m6 hQ6 => by sym => fsteps
                                · rw [ite_eq_right hn0] at h5
                                  sym =>
                                    fsteps_nogrp
                                    ftactic =>
                                      apply wp_call_of_spec; apply hNameHash
                                      dsimp only [vals, Arg.val]
                                      refine lkNameHashSpec_mono' h5 fun (hh, ()) m6 h6 => ?_
                                      sym =>
                                        fsteps_nogrp
                                        ftactic =>
                                          apply wp_call_of_spec; apply hInc
                                          dsimp only [vals, Arg.val]
                                          refine lkIncSpec_mono' h6 fun () m7 h7 => ?_
                                          sym =>
                                            fsteps_nogrp
                                            ftactic =>
                                              apply wp_call_of_spec; apply hSet
                                              dsimp only [vals, Arg.val]
                                              refine lkCtorSetSpec_mono' h7
                                                fun () m8 ⟨h8, R8, hm8, hs8⟩ => ?_
                                              clear hm0 R0 hl0 hf0 hu0 ht0 hultF hd0 hn0
                                              sym =>
                                                fsteps_nogrp
                                                ftactic =>
                                                  apply wp_call_of_spec; apply hSet
                                                  dsimp only [vals, Arg.val]
                                                  refine lkCtorSetSpec_mono' hs8 fun () m9 h9 => ?_
                                                  sym =>
                                                    fsteps_nogrp
                                                    ftactic =>
                                                      apply wp_call_of_spec; apply hSetU64
                                                      dsimp only [vals, Arg.val]
                                                      refine lkCtorSetU64Spec_mono' h9
                                                        fun () m10 ⟨h10, i10, p10, R10,
                                                          hm10, hQ10⟩ => ?_
                                                      unfold lkLocalCtxMem at hm10
                                                      clear hm8 R8 hBox hInc hDec hAlloc hSet
                                                        hSetU64 hNameHash hMkCdecl
                                                      sym =>
                                                        fsteps
                                                        tactic =>
                                                          rename_i hm11
                                                          unfold lkLocalCtxMem
                                                          framecalc using hm11

theorem lk_lctx_mk_ldecl_wp (Γ : Env)
    (hBox : Γ.Has "lk_box" lkBoxSpec)
    (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hDec : Γ.Has "lk_dec" lkDecCoreSpec)
    (hAlloc : Γ.Has "lk_alloc_ctor" lkAllocCtorRegionSpec)
    (hSet : Γ.Has "lk_ctor_set" lkCtorSetSpec)
    (hSetU64 : Γ.Has "lk_ctor_set_uint64" lkCtorSetU64Spec)
    (hNameHash : Γ.Has "lk_name_hash" lkNameHashSpec)
    (hMkLdecl : Γ.Has "lk_ldecl_mk_ldecl" lkLdeclMkLdeclSpec) :
    ∀ xs m Q X, lkLctxMkLdeclSpec xs m Q X → Func.wp Γ lk_lctx_mk_ldecl.body xs m Q X := by
  dsimp [lk_lctx_mk_ldecl]; rintro ⟨rt, lctx, fid, uname, ty, val, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_lctx_mk_ldecl_body; dsimp only [lkLctxMkLdeclSpec] at hspec
  by_cases hb : lctx = 0#64 ∨ fid = 0#64 ∨ uname = 0#64 ∨ ty = 0#64 ∨ val = 0#64
  · rw [ite_eq_left hb] at hspec
    rcases hb with rfl | rfl | rfl | rfl | rfl
    · sym => fsteps
    · by_cases h1 : lctx = 0#64
      · subst h1; sym => fsteps
      · sym => fsteps
    · by_cases h1 : lctx = 0#64
      · subst h1; sym => fsteps
      · by_cases h2 : fid = 0#64
        · subst h2; sym => fsteps
        · sym => fsteps
    · by_cases h1 : lctx = 0#64
      · subst h1; sym => fsteps
      · by_cases h2 : fid = 0#64
        · subst h2; sym => fsteps
        · by_cases h3 : uname = 0#64
          · subst h3; sym => fsteps
          · sym => fsteps
    · by_cases h1 : lctx = 0#64
      · subst h1; sym => fsteps
      · by_cases h2 : fid = 0#64
        · subst h2; sym => fsteps
        · by_cases h3 : uname = 0#64
          · subst h3; sym => fsteps
          · by_cases h4 : ty = 0#64
            · subst h4; sym => fsteps
            · sym => fsteps
  · rw [ite_eq_right hb] at hspec
    have hl0 : lctx ≠ 0#64 := fun h => hb (Or.inl h)
    have hf0 : fid ≠ 0#64 := fun h => hb (Or.inr (Or.inl h))
    have hu0 : uname ≠ 0#64 := fun h => hb (Or.inr (Or.inr (Or.inl h)))
    have ht0 : ty ≠ 0#64 := fun h => hb (Or.inr (Or.inr (Or.inr (Or.inl h))))
    have hv0 : val ≠ 0#64 := fun h => hb (Or.inr (Or.inr (Or.inr (Or.inr h))))
    rcases hspec with ⟨idxNum, R0, hm0, hbr⟩; clear hb
    by_cases hov : (0x7FFFFFFFFFFFFFFF#64 : BitVec 64).ult idxNum = true
    · rw [ite_eq_left hov] at hbr; sym => fsteps
    · rw [ite_eq_right hov] at hbr
      have hultF : (0x7FFFFFFFFFFFFFFF#64 : BitVec 64).ult idxNum = false :=
        Bool.eq_false_iff.mpr hov
      clear hov
      sym =>
        fsteps_nogrp
        ftactic =>
          apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
          refine lkIncSpec_mono' hbr fun () m1 h1 => ?_
          sym =>
            fsteps_nogrp
            ftactic =>
              apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
              refine lkIncSpec_mono' h1 fun () m2 h2 => ?_
              sym =>
                fsteps_nogrp
                ftactic =>
                  apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
                  refine lkIncSpec_mono' h2 fun () m3 h3 => ?_
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
                      refine lkIncSpec_mono' h3 fun () m4 h4 => ?_
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          apply wp_call_of_spec; apply hBox; dsimp only [vals, Arg.val, lkBoxSpec]
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              apply wp_call_of_spec; apply hMkLdecl; dsimp only [vals, Arg.val]
                              refine lkLdeclMkLdeclSpec_mono' h4 fun (decl, ()) m5 h5 => ?_
                              by_cases hd0 : decl = 0#64
                              · rw [ite_eq_left hd0] at h5; subst hd0; sym => fsteps
                              · rw [ite_eq_right hd0] at h5
                                sym =>
                                  fsteps_nogrp
                                  ftactic =>
                                    apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val]
                                    refine lkAllocCtorRegionSpec_mono' h5 fun (node, ()) m6 h6 => ?_
                                    by_cases hn0 : node = 0#64
                                    · rw [ite_eq_left hn0] at h6; subst hn0
                                      sym =>
                                        fsteps_nogrp
                                        ftactic =>
                                          apply wp_call_of_spec; apply hDec
                                          dsimp only [vals, Arg.val]
                                          exact lkDecCoreSpec_mono' h6 fun _ m7 hQ7 => by
                                            sym => fsteps
                                    · rw [ite_eq_right hn0] at h6
                                      sym =>
                                        fsteps_nogrp
                                        ftactic =>
                                          apply wp_call_of_spec; apply hNameHash
                                          dsimp only [vals, Arg.val]
                                          refine lkNameHashSpec_mono' h6 fun (hh, ()) m7 h7 => ?_
                                          sym =>
                                            fsteps_nogrp
                                            ftactic =>
                                              apply wp_call_of_spec; apply hInc
                                              dsimp only [vals, Arg.val]
                                              refine lkIncSpec_mono' h7 fun () m8 h8 => ?_
                                              sym =>
                                                fsteps_nogrp
                                                ftactic =>
                                                  apply wp_call_of_spec; apply hSet
                                                  dsimp only [vals, Arg.val]
                                                  refine lkCtorSetSpec_mono' h8
                                                    fun () m9 ⟨h9, R9, hm9, hs9⟩ => ?_
                                                  clear hm0 R0 hl0 hf0 hu0 ht0 hv0 hultF hd0 hn0
                                                  sym =>
                                                    fsteps_nogrp
                                                    ftactic =>
                                                      apply wp_call_of_spec; apply hSet
                                                      dsimp only [vals, Arg.val]
                                                      refine lkCtorSetSpec_mono' hs9
                                                        fun () m10 h10 => ?_
                                                      sym =>
                                                        fsteps_nogrp
                                                        ftactic =>
                                                          apply wp_call_of_spec; apply hSetU64
                                                          dsimp only [vals, Arg.val]
                                                          refine lkCtorSetU64Spec_mono' h10
                                                            fun () m11 ⟨h11, i11, p11, R11, hm11,
                                                              hQ11⟩ => ?_
                                                          unfold lkLocalCtxMem at hm11
                                                          clear hm9 R9 hBox hInc hDec hAlloc hSet
                                                            hSetU64 hNameHash hMkLdecl
                                                          sym =>
                                                            fsteps
                                                            tactic =>
                                                              rename_i hm12
                                                              unfold lkLocalCtxMem
                                                              framecalc using hm12

theorem lk_lctx_mk_cdecl_fresh_wp (Γ : Env)
    (hNext : Γ.Has "lk_ngen_next" lkNgenNextSpec)
    (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hDec : Γ.Has "lk_dec" lkDecCoreSpec)
    (hFVar : Γ.Has "lk_expr_mk_fvar" lkExprMkFVarSpec)
    (hMkC : Γ.Has "lk_lctx_mk_cdecl" lkLctxMkCdeclSpec) :
    ∀ xs m Q X, lkLctxMkCdeclFreshSpec xs m Q X →
      Func.wp Γ lk_lctx_mk_cdecl_fresh.body xs m Q X := by
  dsimp [lk_lctx_mk_cdecl_fresh]; rintro ⟨rt, lctx, ng, uname, ty, bi, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_lctx_mk_cdecl_fresh_body; dsimp only [lkLctxMkCdeclFreshSpec] at hspec
  by_cases hb : lctx = 0#64 ∨ ng = 0#64
  · rw [ite_eq_left hb] at hspec
    rcases hb with rfl | rfl
    · sym => fsteps
    · by_cases h1 : lctx = 0#64
      · subst h1; sym => fsteps
      · sym => fsteps
  · rw [ite_eq_right hb] at hspec
    have hl0 : lctx ≠ 0#64 := fun h => hb (Or.inl h)
    have hn0 : ng ≠ 0#64 := fun h => hb (Or.inr h)
    clear hb
    sym =>
      fsteps_nogrp
      ftactic =>
        apply wp_call_of_spec; apply hNext; dsimp only [vals, Arg.val]
        refine lkNgenNextSpec_mono' hspec fun (fid, ()) m1 h1 => ?_
        by_cases hf0 : fid = 0#64
        · rw [ite_eq_left hf0] at h1; subst hf0; sym => fsteps
        · rw [ite_eq_right hf0] at h1
          sym =>
            fsteps_nogrp
            ftactic =>
              apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
              refine lkIncSpec_mono' h1 fun () m2 h2 => ?_
              sym =>
                fsteps_nogrp
                ftactic =>
                  apply wp_call_of_spec; apply hFVar; dsimp only [vals, Arg.val]
                  refine lkExprMkFVarSpec_mono' h2 fun (fv, ()) m3 h3 => ?_
                  by_cases hfv0 : fv = 0#64
                  · rw [ite_eq_left hfv0] at h3; subst hfv0
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                        exact lkDecCoreSpec_mono' h3 fun _ m4 hQ4 => by sym => fsteps
                  · rw [ite_eq_right hfv0] at h3
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        apply wp_call_of_spec; apply hMkC; dsimp only [vals, Arg.val]
                        refine lkLctxMkCdeclSpec_mono' h3 fun (decl, ()) m4 h4 => ?_
                        by_cases hd0 : decl = 0#64
                        · rw [ite_eq_left hd0] at h4; subst hd0
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                              refine lkDecCoreSpec_mono' h4 fun _ m5 h5 => ?_
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                                  exact lkDecCoreSpec_mono' h5 fun _ m6 hQ6 => by sym => fsteps
                        · rw [ite_eq_right hd0] at h4
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                              refine lkDecCoreSpec_mono' h4 fun _ m5 h5 => ?_
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                                  refine dec_scalar_one rt m5 _ _ ?_
                                  sym =>
                                    fsteps_nogrp
                                    ftactic =>
                                      apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                                      exact lkDecCoreSpec_mono' h5 fun _ m6 hQ6 => by sym => fsteps

theorem lk_lctx_mk_ldecl_fresh_wp (Γ : Env)
    (hNext : Γ.Has "lk_ngen_next" lkNgenNextSpec)
    (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hDec : Γ.Has "lk_dec" lkDecCoreSpec)
    (hFVar : Γ.Has "lk_expr_mk_fvar" lkExprMkFVarSpec)
    (hMkL : Γ.Has "lk_lctx_mk_ldecl" lkLctxMkLdeclSpec) :
    ∀ xs m Q X, lkLctxMkLdeclFreshSpec xs m Q X →
      Func.wp Γ lk_lctx_mk_ldecl_fresh.body xs m Q X := by
  dsimp [lk_lctx_mk_ldecl_fresh]; rintro ⟨rt, lctx, ng, uname, ty, val, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_lctx_mk_ldecl_fresh_body; dsimp only [lkLctxMkLdeclFreshSpec] at hspec
  by_cases hb : lctx = 0#64 ∨ ng = 0#64
  · rw [ite_eq_left hb] at hspec
    rcases hb with rfl | rfl
    · sym => fsteps
    · by_cases h1 : lctx = 0#64
      · subst h1; sym => fsteps
      · sym => fsteps
  · rw [ite_eq_right hb] at hspec
    have hl0 : lctx ≠ 0#64 := fun h => hb (Or.inl h)
    have hn0 : ng ≠ 0#64 := fun h => hb (Or.inr h)
    clear hb
    sym =>
      fsteps_nogrp
      ftactic =>
        apply wp_call_of_spec; apply hNext; dsimp only [vals, Arg.val]
        refine lkNgenNextSpec_mono' hspec fun (fid, ()) m1 h1 => ?_
        by_cases hf0 : fid = 0#64
        · rw [ite_eq_left hf0] at h1; subst hf0; sym => fsteps
        · rw [ite_eq_right hf0] at h1
          sym =>
            fsteps_nogrp
            ftactic =>
              apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
              refine lkIncSpec_mono' h1 fun () m2 h2 => ?_
              sym =>
                fsteps_nogrp
                ftactic =>
                  apply wp_call_of_spec; apply hFVar; dsimp only [vals, Arg.val]
                  refine lkExprMkFVarSpec_mono' h2 fun (fv, ()) m3 h3 => ?_
                  by_cases hfv0 : fv = 0#64
                  · rw [ite_eq_left hfv0] at h3; subst hfv0
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                        exact lkDecCoreSpec_mono' h3 fun _ m4 hQ4 => by sym => fsteps
                  · rw [ite_eq_right hfv0] at h3
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        apply wp_call_of_spec; apply hMkL; dsimp only [vals, Arg.val]
                        refine lkLctxMkLdeclSpec_mono' h3 fun (decl, ()) m4 h4 => ?_
                        by_cases hd0 : decl = 0#64
                        · rw [ite_eq_left hd0] at h4; subst hd0
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                              refine lkDecCoreSpec_mono' h4 fun _ m5 h5 => ?_
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                                  exact lkDecCoreSpec_mono' h5 fun _ m6 hQ6 => by sym => fsteps
                        · rw [ite_eq_right hd0] at h4
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                              refine lkDecCoreSpec_mono' h4 fun _ m5 h5 => ?_
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                                  refine dec_scalar_one rt m5 _ _ ?_
                                  sym =>
                                    fsteps_nogrp
                                    ftactic =>
                                      apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                                      exact lkDecCoreSpec_mono' h5 fun _ m6 hQ6 => by sym => fsteps

/-! ## 4. Closed 151-Function Acyclic `ModuleOk` Certificate (`lkLocalCtxCertMod`) -/

@[expose] def lkLocalCtxOwnSpecs : List SpecEntry :=
  [ ⟨"lk_ngen_init", [i64, i64], [], lkNgenInitSpec, false⟩
  , ⟨"lk_ngen_destroy", [i64, i64], [], lkNgenDestroySpec, false⟩
  , ⟨"lk_ngen_next", [i64, i64], [i64], lkNgenNextSpec, false⟩
  , ⟨"lk_ngen_mk_child", [i64, i64, i64], [i32], lkNgenMkChildSpec, false⟩
  , ⟨"lk_ldecl_mk_cdecl", [i64, i64, i64, i64, i64, i32], [i64], lkLdeclMkCdeclSpec, false⟩
  , ⟨"lk_ldecl_mk_ldecl", [i64, i64, i64, i64, i64, i64], [i64], lkLdeclMkLdeclSpec, false⟩
  , ⟨"lk_ldecl_is_let", [i64], [i32], lkLdeclIsLetSpec, false⟩
  , ⟨"lk_ldecl_idx", [i64], [i64], lkLdeclFieldSpec 0#32, false⟩
  , ⟨"lk_ldecl_fvar_id", [i64], [i64], lkLdeclFieldSpec 1#32, false⟩
  , ⟨"lk_ldecl_user_name", [i64], [i64], lkLdeclFieldSpec 2#32, false⟩
  , ⟨"lk_ldecl_type", [i64], [i64], lkLdeclFieldSpec 3#32, false⟩
  , ⟨"lk_ldecl_value", [i64], [i64], lkLdeclValueSpec, false⟩
  , ⟨"lk_ldecl_binder_info", [i64], [i32], lkLdeclBinderInfoSpec, false⟩
  , ⟨"lk_ldecl_mk_ref", [i64, i64], [i64], lkLdeclMkRefSpec, false⟩
  , ⟨"lk_lctx_init", [i64, i64], [], lkLctxInitSpec, false⟩
  , ⟨"lk_lctx_destroy", [i64, i64], [], lkLctxDestroySpec, false⟩
  , ⟨"lk_lctx_num_indices", [i64], [i64], lkLctxNumIndicesSpec, false⟩
  , ⟨"lk_lctx_snapshot", [i64], [i64], lkLctxSnapshotSpec, false⟩
  , ⟨"lk_lctx_restore", [i64, i64, i64, i64], [], lkLctxRestoreSpec, false⟩
  , ⟨"lk_lctx_mk_cdecl", [i64, i64, i64, i64, i64, i32], [i64], lkLctxMkCdeclSpec, false⟩
  , ⟨"lk_lctx_mk_ldecl", [i64, i64, i64, i64, i64, i64], [i64], lkLctxMkLdeclSpec, false⟩
  , ⟨"lk_lctx_mk_cdecl_fresh", [i64, i64, i64, i64, i64, i32], [i64], lkLctxMkCdeclFreshSpec, false⟩
  , ⟨"lk_lctx_mk_ldecl_fresh", [i64, i64, i64, i64, i64, i64], [i64],
      lkLctxMkLdeclFreshSpec, false⟩ ]

@[expose] def lkLocalCtxCertSpecs : List SpecEntry :=
  lkCoreCertSpecs ++ lkLocalCtxOwnSpecs

/-- Closed acyclic `151`-function module (`128` `lkCoreCertMod` + `23` `lkLocalCtxCore_fns`). -/
@[expose] def lkLocalCtxCertMod : LeanQbe.T.Module :=
  { fns := lkCoreCertMod.fns ++ lkLocalCtxCore_fns
    externs := []
    exits := [] }

abbrev lkLocalCtxCertEnv : Env :=
  Env.ofTable lkLocalCtxCertSpecs

end

private theorem tableImpl_append {Γ : Env} {fs1 fs2 : List Fn} {ss1 ss2 : List SpecEntry}
    (hlen : fs1.length = ss1.length)
    (h1 : TableImpl Γ fs1 ss1) (h2 : TableImpl Γ fs2 ss2) :
    TableImpl Γ (fs1 ++ fs2) (ss1 ++ ss2) := by
  induction fs1 generalizing ss1 with
  | nil =>
    cases ss1 with
    | nil => exact h2
    | cons _ _ => simp at hlen
  | cons _ _ ih =>
    cases ss1 with
    | nil => simp at hlen
    | cons _ _ => exact ⟨h1.1, ih (by simpa using hlen) h1.2⟩

private theorem allFns_append {P : Fn → Prop} {fs1 fs2 : List Fn}
    (h1 : AllFns P fs1) (h2 : AllFns P fs2) : AllFns P (fs1 ++ fs2) := by
  induction fs1 with
  | nil => exact h2
  | cons _ _ ih => exact ⟨h1.1, ih h1.2⟩

private theorem sat_append_split {Γ : Env} {s1 s2 : List SpecEntry}
    (h : Γ.Sat (s1 ++ s2)) : Γ.Sat s1 ∧ Γ.Sat s2 :=
  ⟨fun e he => h e (List.mem_append_left s2 he),
   fun e he => h e (List.mem_append_right s1 he)⟩

private theorem has_of_sat_mem {Γ : Env} {tbl : List SpecEntry} (hSat : Γ.Sat tbl)
    {nm : Sym} {as bs : List Ty} {S : Spec as bs}
    (hmem : ⟨nm, as, bs, S, false⟩ ∈ tbl) : Γ.Has nm S :=
  Env.Sat.has_of_noExit_false hSat hmem rfl

public section

theorem lkLocalCtxCertMod_checkAcyclicTrie : lkLocalCtxCertMod.checkAcyclicTrie = true := by
  t_kernel_rfl

theorem lkLocalCtxCertSpecs_sigs :
    lkLocalCtxCertSpecs.map SpecEntry.sig = lkLocalCtxCertMod.fns.map Fn.sig := by
  simp only [lkLocalCtxCertSpecs, lkLocalCtxCertMod, List.map_append]
  rw [lkCoreCertSpecs_sigs]
  rfl

theorem lkLocalCtxCertSpecs_nodup : (lkLocalCtxCertSpecs.map SpecEntry.name).Nodup := by
  have hnames : lkLocalCtxCertSpecs.map SpecEntry.name = lkLocalCtxCertMod.fns.map Fn.name := by
    have h := congrArg (List.map Prod.fst) lkLocalCtxCertSpecs_sigs
    simpa only [List.map_map, Function.comp_def, SpecEntry.sig, Fn.sig] using h
  exact nodup_of_checkAcyclicTrie lkLocalCtxCertMod_checkAcyclicTrie hnames

theorem lkLocalCtxOwnSegCert :
    SegCert lkCoreCertSpecs lkLocalCtxCore_fns lkLocalCtxOwnSpecs := by
  intro Γ hCore hOwn
  have hObj : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs},
      ⟨nm, as, bs, S, false⟩ ∈ lkCoreLeanObjSpecs → Γ.Has nm S := fun hm =>
    has_of_sat_mem hCore (by
      dsimp only [lkCoreCertSpecs]
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_right _ hm))))
  have hNL : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs},
      ⟨nm, as, bs, S, false⟩ ∈ lkCoreNameLevelSpecs → Γ.Has nm S := fun hm =>
    has_of_sat_mem hCore (by
      dsimp only [lkCoreCertSpecs]
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hm)))
  have hER : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs},
      ⟨nm, as, bs, S, false⟩ ∈ lkCoreExprReplaceSpecs → Γ.Has nm S := fun hm =>
    has_of_sat_mem hCore (by
      dsimp only [lkCoreCertSpecs]
      exact List.mem_append_left _ (List.mem_append_right _ hm))
  have hBox : Γ.Has "lk_box" lkBoxSpec := hObj (by
    dsimp only [lkCoreLeanObjSpecs]
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hTag : Γ.Has "lk_obj_tag" lkObjTagSpec := hObj (by
    dsimp only [lkCoreLeanObjSpecs]
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hInc : Γ.Has "lk_inc" lkIncSpec := hObj (by
    dsimp only [lkCoreLeanObjSpecs]
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hDec : Γ.Has "lk_dec" lkDecCoreSpec := hObj (by
    dsimp only [lkCoreLeanObjSpecs]
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hAlloc : Γ.Has "lk_alloc_ctor" lkAllocCtorRegionSpec := hObj (by
    dsimp only [lkCoreLeanObjSpecs]
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec := hObj (by
    dsimp only [lkCoreLeanObjSpecs]
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hSet : Γ.Has "lk_ctor_set" lkCtorSetSpec := hObj (by
    dsimp only [lkCoreLeanObjSpecs]
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hGetU8 : Γ.Has "lk_ctor_get_uint8" lkCtorGetU8Spec := hObj (by
    dsimp only [lkCoreLeanObjSpecs]
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hSetU8 : Γ.Has "lk_ctor_set_uint8" lkCtorSetU8Spec := hObj (by
    dsimp only [lkCoreLeanObjSpecs]
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hSetU64 : Γ.Has "lk_ctor_set_uint64" lkCtorSetU64Spec := hObj (by
    dsimp only [lkCoreLeanObjSpecs]
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hNameHash : Γ.Has "lk_name_hash" lkNameHashSpec := hNL (by
    dsimp only [lkCoreNameLevelSpecs]
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hMkNum : Γ.Has "lk_name_mk_num" lkNameMkNumSpec := hNL (by
    dsimp only [lkCoreNameLevelSpecs]
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hFVar : Γ.Has "lk_expr_mk_fvar" lkExprMkFVarSpec := hER (by
    dsimp only [lkCoreExprReplaceSpecs]
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hNext : Γ.Has "lk_ngen_next" lkNgenNextSpec := has_of_sat_mem hOwn (by
    dsimp only [lkLocalCtxOwnSpecs]
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hMkCdecl : Γ.Has "lk_ldecl_mk_cdecl" lkLdeclMkCdeclSpec := has_of_sat_mem hOwn (by
    dsimp only [lkLocalCtxOwnSpecs]
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hMkLdecl : Γ.Has "lk_ldecl_mk_ldecl" lkLdeclMkLdeclSpec := has_of_sat_mem hOwn (by
    dsimp only [lkLocalCtxOwnSpecs]
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hLctxMkC : Γ.Has "lk_lctx_mk_cdecl" lkLctxMkCdeclSpec := has_of_sat_mem hOwn (by
    dsimp only [lkLocalCtxOwnSpecs]
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hLctxMkL : Γ.Has "lk_lctx_mk_ldecl" lkLctxMkLdeclSpec := has_of_sat_mem hOwn (by
    dsimp only [lkLocalCtxOwnSpecs]
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  simp only [TableImpl, lkLocalCtxCore_fns, lkLocalCtxCoreSrc_fns, lkLocalCtxOwnSpecs]
  exact ⟨⟨⟨rfl, rfl, rfl⟩, lk_ngen_init_wp Γ hInc⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_ngen_destroy_wp Γ hDec⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_ngen_next_wp Γ hBox hInc hDec hMkNum⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_ngen_mk_child_wp Γ hNext⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_ldecl_mk_cdecl_wp Γ hAlloc hDec hSet hSetU8⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_ldecl_mk_ldecl_wp Γ hAlloc hDec hSet⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_ldecl_is_let_wp Γ hTag⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_ldecl_idx_wp Γ hGet⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_ldecl_fvar_id_wp Γ hGet⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_ldecl_user_name_wp Γ hGet⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_ldecl_type_wp Γ hGet⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_ldecl_value_wp Γ hTag hGet⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_ldecl_binder_info_wp Γ hTag hGetU8⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_ldecl_mk_ref_wp Γ hGet hInc hFVar⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_lctx_init_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_lctx_destroy_wp Γ hDec⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_lctx_num_indices_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_lctx_snapshot_wp Γ hInc⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_lctx_restore_wp Γ hDec⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_lctx_mk_cdecl_wp Γ hBox hInc hDec hAlloc hSet hSetU64 hNameHash hMkCdecl⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_lctx_mk_ldecl_wp Γ hBox hInc hDec hAlloc hSet hSetU64 hNameHash hMkLdecl⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_lctx_mk_cdecl_fresh_wp Γ hNext hInc hDec hFVar hLctxMkC⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_lctx_mk_ldecl_fresh_wp Γ hNext hInc hDec hFVar hLctxMkL⟩,
    trivial⟩

theorem lkLocalCtxCert : SegCert [] lkLocalCtxCertMod.fns lkLocalCtxCertSpecs := by
  intro Γ _ hOwn
  obtain ⟨hCore, hLctx⟩ := sat_append_split hOwn
  have hCoreImpl := lkCoreCert Γ (Env.Sat.nil Γ) hCore
  have hLctxImpl := lkLocalCtxOwnSegCert Γ hCore hLctx
  have hlenCore : lkCoreCertMod.fns.length = lkCoreCertSpecs.length := by
    have h := congrArg List.length lkCoreCertSpecs_sigs
    simp only [List.length_map] at h
    exact h.symm
  exact tableImpl_append hlenCore hCoreImpl hLctxImpl

theorem lkLocalCtxCertMod_allFns_wf : AllFns Fn.Wf lkLocalCtxCertMod.fns := by
  have aux : ∀ {fs : List Fn}, (∀ f ∈ fs, f.Wf) → AllFns Fn.Wf fs := by
    intro fs h; induction fs with
    | nil => trivial
    | cons g gs ih => exact ⟨h g List.mem_cons_self, ih fun f hf => h f (List.mem_cons_of_mem _ hf)⟩
  exact allFns_append lkCoreCertMod_allFns_wf (aux lkLocalCtxCore_fns_wf)

/-- **Closed `151`-function whole-module soundness proof for `lkLocalCtxCertMod` (`<= std3`)!** -/
theorem lkLocalCtxCertMod_moduleOk : ModuleOk lkLocalCtxCertEnv lkLocalCtxCertMod :=
  ModuleOk.ofCanonicalTrie lkLocalCtxCertMod_checkAcyclicTrie lkLocalCtxCertMod_allFns_wf
    (by have h := congrArg (List.map Prod.fst) lkLocalCtxCertSpecs_sigs
        simpa only [List.map_map, Function.comp_def, SpecEntry.sig, Fn.sig] using h)
    (fun Γ hOwn => lkLocalCtxCert Γ (Env.Sat.nil Γ) hOwn)

/-- Closed `QbeUnit` for the `151`-function certified `LocalCtx` / `NameGen` + Core/Runtime
module. -/
@[expose] def lkLocalCtxCertUnit : QbeUnit :=
  ⟨lkLocalCtxCertMod, lkLocalCtxCertEnv, lkLocalCtxCertMod_moduleOk⟩

/-! ## 5. Lookup & Unknown-FVar Validation WP Proofs (`P1-9`, `lkLocalCtxValidateCertMod`) -/

/-- Logical record for one persistent cons-node in an `LkLocalCtx` list. -/
structure LkLctxNode where
  declPtr   : BitVec 64
  hashVal   : BitVec 64
  fvarIdPtr : BitVec 64
  fvarName  : LkName

/-- Read-only memory predicate describing the persistent cons-chain of `LkLocalCtx` from `cur`. -/
@[expose] def lkLctxChainAt (NatAt : BitVec 64 → Nat → Prop) (m : Mem 64) :
    List LkLctxNode → BitVec 64 → Prop
  | [], cur => cur = 0#64 ∨ isTaggedScalar cur = true
  | nd :: rest, cur =>
    cur ≠ 0#64 ∧ isTaggedScalar cur = false ∧
    (∃ R1, (cell64 (cur + 24#64) nd.hashVal ⋆ R1) m) ∧
    (∃ R2, (cell64 (cur + 8#64) nd.declPtr ⋆ R2) m) ∧
    (∃ R3, (cell64 (nd.declPtr + 16#64) nd.fvarIdPtr ⋆ R3) m) ∧
    lkNameMemAt NatAt m nd.fvarName nd.fvarIdPtr ∧
    ∃ (nxt : BitVec 64) (R4 : Mem 64 → Prop),
      (cell64 (cur + 16#64) nxt ⋆ R4) m ∧ lkLctxChainAt NatAt m rest nxt

/-- Pure hash-gated linear lookup matching `lk_lctx_find_decl` (`LocalCtx.lean:541-558`). -/
@[expose] def lkLctxChainLookup (h : BitVec 64) (target : LkName) : List LkLctxNode → BitVec 64
  | [] => 0#64
  | nd :: rest =>
    if nd.hashVal = h then
      if nd.fvarName == target then nd.declPtr else lkLctxChainLookup h target rest
    else lkLctxChainLookup h target rest

/-- Semantic bridge: when every node caches `nd.hashVal = nd.fvarName.hash` and has a non-null
declaration pointer, `lkLctxChainLookup target.hash target nodes ≠ 0#64` iff `target` appears in
`nodes`! -/
theorem lkLctxChainLookup_ne_zero_iff (target : LkName) :
    ∀ (nodes : List LkLctxNode),
      (∀ nd ∈ nodes, nd.hashVal = nd.fvarName.hash ∧ nd.declPtr ≠ 0#64) →
      (lkLctxChainLookup target.hash target nodes ≠ 0#64 ↔
        ∃ nd ∈ nodes, nd.fvarName = target)
  | [], _ => by simp [lkLctxChainLookup]
  | nd :: rest, hall => by
    have hnd := hall nd List.mem_cons_self
    have hrest : ∀ x ∈ rest, x.hashVal = x.fvarName.hash ∧ x.declPtr ≠ 0#64 :=
      fun x hx => hall x (List.mem_cons_of_mem _ hx)
    have ih := lkLctxChainLookup_ne_zero_iff target rest hrest
    unfold lkLctxChainLookup
    by_cases hheq : nd.hashVal = target.hash
    · rw [ite_eq_left hheq]
      by_cases hneq : nd.fvarName = target
      · have hbeq : (nd.fvarName == target) = true := beq_iff_eq.mpr hneq
        rw [ite_eq_left hbeq]
        exact ⟨fun _ => ⟨nd, List.mem_cons_self, hneq⟩, fun _ => hnd.2⟩
      · have hbeq : (nd.fvarName == target) = false := beq_false_of_ne hneq
        rw [ite_eq_right (by simp [hbeq]), ih]
        constructor
        · rintro ⟨x, hx, hxn⟩; exact ⟨x, List.mem_cons_of_mem _ hx, hxn⟩
        · rintro ⟨x, hx, hxn⟩
          rcases List.mem_cons.mp hx with rfl | hxt
          · exact absurd hxn hneq
          · exact ⟨x, hxt, hxn⟩
    · rw [ite_eq_right hheq, ih]
      have hneq : nd.fvarName ≠ target := fun heq => hheq (hnd.1.trans (congrArg LkName.hash heq))
      constructor
      · rintro ⟨x, hx, hxn⟩; exact ⟨x, List.mem_cons_of_mem _ hx, hxn⟩
      · rintro ⟨x, hx, hxn⟩
        rcases List.mem_cons.mp hx with rfl | hxt
        · exact absurd hxn hneq
        · exact ⟨x, hxt, hxn⟩

/-- Read-only WP specification of `lk_lctx_find_decl(lctx, fvar_name)`. -/
@[expose] def lkLctxFindDeclSpec : Spec [i64, i64] [i64] :=
  fun (lctx, fvarName, ()) m Q _ =>
    if lctx = 0#64 ∨ fvarName = 0#64 then
      Q (0#64, ()) m
    else
      ∃ (NatAt : BitVec 64 → Nat → Prop) (target : LkName)
        (head numIdx pool : BitVec 64) (nodes : List LkLctxNode) (Rctx : Mem 64 → Prop),
        LkNatPairCompat NatAt m ∧ LkNameMemDet NatAt m ∧
        lkNameMemAt NatAt m target fvarName ∧
        (lkLocalCtxMem lctx head numIdx pool ⋆ Rctx) m ∧
        lkLctxChainAt NatAt m nodes head ∧
        Q (lkLctxChainLookup target.hash target nodes, ()) m

/-- Read-only WP specification of `lk_lctx_find_decl_fvar(lctx, e)`. -/
@[expose] def lkLctxFindDeclFvarSpec : Spec [i64, i64] [i64] :=
  fun (lctx, e, ()) m Q _ =>
    if lctx = 0#64 ∨ e = 0#64 ∨ isTaggedScalar e = true then
      Q (0#64, ()) m
    else
      ∃ (hdr : LeanObjHdr) (Rh : Mem 64 → Prop),
        (LeanObjHdr.bytesRep.atPtr e hdr ⋆ Rh) m ∧
        if hdr.tag ≠ 1#8 then
          Q (0#64, ()) m
        else
          ∃ (fid : BitVec 64) (Rf : Mem 64 → Prop),
            (cell64 (e + 8#64) fid ⋆ Rf) m ∧
            lkLctxFindDeclSpec (lctx, fid, ()) m Q (fun _ _ _ _ => False)

/-- Read-only per-element validation continuation for `lk_lctx_validate_fvars`. -/
@[expose] def lkLctxValidateFvarsList (lctx : BitVec 64) :
    List (BitVec 64) → Mem 64 → Post [i32] → Prop
  | [], m, Q => Q (1#32, ()) m
  | fv :: rest, m, Q =>
    lkLctxFindDeclFvarSpec (lctx, fv, ()) m
      (fun (d, ()) m1 =>
        if d = 0#64 then Q (0#32, ()) m1
        else lkLctxValidateFvarsList lctx rest m1 Q)
      (fun _ _ _ _ => False)

/-- Full read-only WP specification of `lk_lctx_validate_fvars(lctx, num, fvars)` (`P1-9`). -/
@[expose] def lkLctxValidateFvarsSpec : Spec [i64, i64, i64] [i32] :=
  fun (lctx, num, fvars, ()) m Q _ =>
    if lctx = 0#64 then Q (0#32, ()) m
    else if num = 0#64 then Q (1#32, ()) m
    else if fvars = 0#64 then Q (0#32, ()) m
    else
      ∃ (fvPtrs : List (BitVec 64)) (Rf : Mem 64 → Prop),
        fvPtrs.length = num.toNat ∧
        fvPtrs.length * 8 < 2 ^ 64 ∧
        (array64 fvars fvPtrs ⋆ Rf) m ∧
        lkLctxValidateFvarsList lctx fvPtrs m Q

end

private theorem lkNameMemAt_hash_spec {NatAt : BitVec 64 → Nat → Prop} {m : Mem 64}
    {n : LkName} {p : BitVec 64} (h : lkNameMemAt NatAt m n p)
    {Q : Tup Val [i64] → Mem 64 → Prop} {X : XPost}
    (hQ : Q (n.hash, ()) m) :
    lkNameHashSpec (p, ()) m Q X := by
  dsimp only [lkNameHashSpec]
  cases n with
  | anonymous =>
    subst h; rw [ite_eq_left (by decide : isTaggedScalar 1#64 = true)]; exact hQ
  | str pre s =>
    rcases h with ⟨hns, hdr, pp, sp, R, _, hm, _, _⟩
    rw [ite_eq_right (by simp [hns])]
    exact ⟨(LkName.str pre s).hash,
      LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) pp ⋆ cell64 (p + 16#64) sp ⋆ R,
      by fperm hm, hQ⟩
  | num pre k =>
    rcases h with ⟨hns, hdr, pp, np, R, _, hm, _, _⟩
    rw [ite_eq_right (by simp [hns])]
    exact ⟨(LkName.num pre k).hash,
      LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) pp ⋆ cell64 (p + 16#64) np ⋆ R,
      by fperm hm, hQ⟩

private theorem lkLctxFindDeclSpec_mono {lctx fid : BitVec 64} {m : Mem 64}
    {Q1 Q2 : Post [i64]} {X1 X2 : XPost}
    (h : lkLctxFindDeclSpec (lctx, fid, ()) m Q1 X1)
    (himp : ∀ r m', Q1 r m' → Q2 r m') :
    lkLctxFindDeclSpec (lctx, fid, ()) m Q2 X2 := by
  dsimp only [lkLctxFindDeclSpec] at h ⊢
  by_cases h0 : lctx = 0#64 ∨ fid = 0#64
  · rw [ite_eq_left h0] at h ⊢; exact himp _ _ h
  · rw [ite_eq_right h0] at h ⊢
    rcases h with ⟨NatAt, target, head, numIdx, pool, nodes, Rctx, h1, h2, h3, h4, h5, hq⟩
    exact ⟨NatAt, target, head, numIdx, pool, nodes, Rctx, h1, h2, h3, h4, h5, himp _ _ hq⟩

private theorem lkLctxFindDeclFvarSpec_mono {lctx e : BitVec 64} {m : Mem 64}
    {Q1 Q2 : Post [i64]} {X1 X2 : XPost}
    (h : lkLctxFindDeclFvarSpec (lctx, e, ()) m Q1 X1)
    (himp : ∀ r m', Q1 r m' → Q2 r m') :
    lkLctxFindDeclFvarSpec (lctx, e, ()) m Q2 X2 := by
  dsimp only [lkLctxFindDeclFvarSpec] at h ⊢
  by_cases h0 : lctx = 0#64 ∨ e = 0#64 ∨ isTaggedScalar e = true
  · rw [ite_eq_left h0] at h ⊢; exact himp _ _ h
  · rw [ite_eq_right h0] at h ⊢
    rcases h with ⟨hdr, Rh, hm, hbr⟩
    refine ⟨hdr, Rh, hm, ?_⟩
    by_cases ht : hdr.tag ≠ 1#8
    · rw [ite_eq_left ht] at hbr ⊢; exact himp _ _ hbr
    · rw [ite_eq_right ht] at hbr ⊢
      rcases hbr with ⟨fid, Rf, hmf, hfd⟩
      exact ⟨fid, Rf, hmf, lkLctxFindDeclSpec_mono hfd himp⟩

private theorem lkLctxFindDeclFvarSpec_readOnly {lctx e : BitVec 64} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (h : lkLctxFindDeclFvarSpec (lctx, e, ()) m Q X) :
    lkLctxFindDeclFvarSpec (lctx, e, ()) m (fun r m' => m' = m ∧ Q r m') X := by
  dsimp only [lkLctxFindDeclFvarSpec] at h ⊢
  by_cases h0 : lctx = 0#64 ∨ e = 0#64 ∨ isTaggedScalar e = true
  · rw [ite_eq_left h0] at h ⊢; exact ⟨rfl, h⟩
  · rw [ite_eq_right h0] at h ⊢
    rcases h with ⟨hdr, Rh, hm, hbr⟩
    refine ⟨hdr, Rh, hm, ?_⟩
    by_cases ht : hdr.tag ≠ 1#8
    · rw [ite_eq_left ht] at hbr ⊢; exact ⟨rfl, hbr⟩
    · rw [ite_eq_right ht] at hbr ⊢
      rcases hbr with ⟨fid, Rf, hmf, hfd⟩
      refine ⟨fid, Rf, hmf, ?_⟩
      dsimp only [lkLctxFindDeclSpec] at hfd ⊢
      by_cases h1 : lctx = 0#64 ∨ fid = 0#64
      · rw [ite_eq_left h1] at hfd ⊢; exact ⟨rfl, hfd⟩
      · rw [ite_eq_right h1] at hfd ⊢
        rcases hfd with ⟨NatAt, target, head, numIdx, pool, nodes, Rctx, h1', h2, h3, h4, h5, hq⟩
        exact ⟨NatAt, target, head, numIdx, pool, nodes, Rctx, h1', h2, h3, h4, h5, rfl, hq⟩

public section

theorem lk_lctx_find_decl_wp (Γ : Env)
    (hScal : Γ.Has "lk_is_scalar" lkIsScalarSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hGetU64 : Γ.Has "lk_ctor_get_uint64" lkCtorGetU64Spec)
    (hNameHash : Γ.Has "lk_name_hash" lkNameHashSpec)
    (hNameEq : Γ.Has "lk_name_eq" lkNameEqSpec) :
    ∀ xs m Q X, lkLctxFindDeclSpec xs m Q X →
      Func.wp Γ lk_lctx_find_decl.body xs m Q X := by
  dsimp [lk_lctx_find_decl]
  rintro ⟨lctx, fvarName, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_lctx_find_decl_body
  dsimp only [lkLctxFindDeclSpec] at hspec
  by_cases h0 : lctx = 0#64 ∨ fvarName = 0#64
  · rw [ite_eq_left h0] at hspec
    rcases h0 with rfl | rfl
    · sym => fsteps
    · by_cases hl0 : lctx = 0#64
      · subst hl0; sym => fsteps
      · sym => fsteps
  · rw [ite_eq_right h0] at hspec
    have hlNe : lctx ≠ 0#64 := fun h => h0 (Or.inl h)
    have hfNe : fvarName ≠ 0#64 := fun h => h0 (Or.inr h)
    rcases hspec with
      ⟨NatAt, target, head, numIdx, pool, nodes0, Rctx, hCompat, hDet, hTarg, hmCtx, hChain0, hQ0⟩
    sym =>
      fsteps_nogrp
      ftactic =>
        apply wp_call_of_spec; apply hNameHash; dsimp only [vals, Arg.val]
        refine lkNameMemAt_hash_spec hTarg ?_
        unfold lkLocalCtxMem at hmCtx
        sym =>
          fsteps_nogrp
          ftactic =>
            let res0 := lkLctxChainLookup target.hash target nodes0
            refine wp_while_record (ts := [i64]) (α := BitVec 64 × List LkLctxNode)
              (fun st => (st.1, ())) (fun st => st.2.length)
              (fun st => lkLctxChainAt NatAt m st.2 st.1 ∧
                lkLctxChainLookup target.hash target st.2 = res0)
              (fun _ => Eq m) emp
              (fun _L hL => hL (head, nodes0) m ⟨hChain0, rfl⟩ (by rw [sep_emp]))
              fun _L st m1 ⟨hChain, hResEq⟩ hm1 ih => ?_
            rcases st with ⟨cur, nodes⟩
            rw [sep_emp] at hm1; subst hm1
            dsimp only [Blocks.get] at hChain hResEq ⊢
            cases nodes with
            | nil =>
              dsimp only [lkLctxChainLookup] at hResEq
              have hQnil : Q (0#64, ()) m := by rw [hResEq]; exact hQ0
              dsimp only [lkLctxChainAt] at hChain
              clear ih hQ0
              rcases hChain with rfl | hsc
              · sym => fsteps
              · by_cases hc0 : cur = 0#64
                · subst hc0; sym => fsteps
                · sym =>
                    fsteps_nogrp
                    ftactic =>
                      apply wp_call_of_spec; apply hScal
                      dsimp only [vals, Arg.val, lkIsScalarSpec]
                      rw [ite_eq_left hsc]
                      sym => fsteps
            | cons nd rest =>
              rcases hChain with ⟨hcNe, hscF, ⟨R1, hmH⟩, ⟨R2, hmD⟩, ⟨R3, hmFid⟩, hNm,
                nxt, R4, hmNxt, hChainRest⟩
              have hscNe : isTaggedScalar cur ≠ true := by rw [hscF]; decide
              sym =>
                fsteps_nogrp
                ftactic =>
                  apply wp_call_of_spec; apply hScal
                  dsimp only [vals, Arg.val, lkIsScalarSpec]
                  rw [ite_eq_right hscNe]
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      intro Jnext hJnext
                      have hGoNext : lkLctxChainLookup target.hash target rest = res0 →
                          Jnext.1 () m := fun hResRest => by
                        apply hJnext.1 () m
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            apply wp_call_of_spec; apply hGet
                            dsimp only [vals, Arg.val, lkCtorGetSpec]
                            have ha1 : cur + 8#64 + ((1 : BitVec 32).setWidth 64 <<< 3) =
                                cur + 16#64 := by
                              rw [BitVec.add_assoc]; rfl
                            refine ⟨nxt, R4, by rw [ha1]; exact hmNxt, ?_⟩
                            exact ih (nxt, rest) m (by simp) ⟨hChainRest, hResRest⟩
                              (by rw [sep_emp])
                      clear hJnext ih
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          apply wp_call_of_spec; apply hGetU64
                          dsimp only [vals, Arg.val, lkCtorGetU64Spec]
                          have haH : cur + 8#64 + (16 : BitVec 32).setWidth 64 =
                              cur + 24#64 := by
                            rw [BitVec.add_assoc]; rfl
                          refine ⟨nd.hashVal, R1, by rw [haH]; exact hmH, ?_⟩
                          dsimp only [lkLctxChainLookup] at hResEq
                          by_cases hheq : nd.hashVal = target.hash
                          · rw [ite_eq_left hheq] at hResEq
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                apply wp_call_of_spec; apply hGet
                                dsimp only [vals, Arg.val, lkCtorGetSpec]
                                have ha0 : cur + 8#64 + ((0 : BitVec 32).setWidth 64 <<< 3) =
                                    cur + 8#64 := by
                                  rw [show ((0 : BitVec 32).setWidth 64 <<< 3) = 0#64 from rfl,
                                    BitVec.add_zero]
                                refine ⟨nd.declPtr, R2, by rw [ha0]; exact hmD, ?_⟩
                                sym =>
                                  fsteps_nogrp
                                  ftactic =>
                                    apply wp_call_of_spec; apply hGet
                                    dsimp only [vals, Arg.val, lkCtorGetSpec]
                                    have haD1 :
                                        nd.declPtr + 8#64 + ((1 : BitVec 32).setWidth 64 <<< 3) =
                                        nd.declPtr + 16#64 := by
                                      rw [BitVec.add_assoc]; rfl
                                    refine ⟨nd.fvarIdPtr, R3, by rw [haD1]; exact hmFid, ?_⟩
                                    sym =>
                                      fsteps_nogrp
                                      ftactic =>
                                        apply wp_call_of_spec; apply hNameEq
                                        dsimp only [vals, Arg.val, lkNameEqSpec]
                                        refine ⟨NatAt, nd.fvarName, target,
                                          hCompat, hDet, hNm, hTarg, ?_⟩
                                        by_cases hneq : (nd.fvarName == target) = true
                                        · rw [ite_eq_left hneq] at hResEq ⊢
                                          have hQd : Q (nd.declPtr, ()) m := by
                                            rw [hResEq]; exact hQ0
                                          clear hGoNext hQ0
                                          sym => fsteps
                                        · rw [ite_eq_right hneq] at hResEq ⊢
                                          sym => fsteps; tactic => exact hGoNext hResEq
                          · rw [ite_eq_right hheq] at hResEq
                            sym => fsteps; tactic => exact hGoNext hResEq

theorem lk_lctx_find_decl_fvar_wp (Γ : Env)
    (hScal : Γ.Has "lk_is_scalar" lkIsScalarSpec)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hFind : Γ.Has "lk_lctx_find_decl" lkLctxFindDeclSpec) :
    ∀ xs m Q X, lkLctxFindDeclFvarSpec xs m Q X →
      Func.wp Γ lk_lctx_find_decl_fvar.body xs m Q X := by
  dsimp [lk_lctx_find_decl_fvar]
  rintro ⟨lctx, e, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_lctx_find_decl_fvar_body
  dsimp only [lkLctxFindDeclFvarSpec] at hspec
  by_cases hbad : lctx = 0#64 ∨ e = 0#64 ∨ isTaggedScalar e = true
  · rw [ite_eq_left hbad] at hspec
    rcases hbad with rfl | rfl | hsc
    · sym => fsteps
    · by_cases hl0 : lctx = 0#64
      · subst hl0; sym => fsteps
      · sym => fsteps
    · by_cases hl0 : lctx = 0#64
      · subst hl0; sym => fsteps
      · by_cases he0 : e = 0#64
        · subst he0; sym => fsteps
        · sym =>
            fsteps_nogrp
            ftactic =>
              apply wp_call_of_spec; apply hScal; dsimp only [vals, Arg.val, lkIsScalarSpec]
              rw [ite_eq_left hsc]
              sym => fsteps
  · rw [ite_eq_right hbad] at hspec
    have hlNe : lctx ≠ 0#64 := fun h => hbad (Or.inl h)
    have heNe : e ≠ 0#64 := fun h => hbad (Or.inr (Or.inl h))
    have hscNe : isTaggedScalar e ≠ true := fun h => hbad (Or.inr (Or.inr h))
    rcases hspec with ⟨hdr, Rh, hmH, hbr⟩
    sym =>
      fsteps_nogrp
      ftactic =>
        apply wp_call_of_spec; apply hScal; dsimp only [vals, Arg.val, lkIsScalarSpec]
        rw [ite_eq_right hscNe]
        sym =>
          fsteps_nogrp
          ftactic =>
            apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkObjTagSpec]
            rw [ite_eq_right hscNe]
            refine ⟨hdr, Rh, hmH, ?_⟩
            by_cases ht : hdr.tag ≠ 1#8
            · rw [ite_eq_left ht] at hbr
              have ht32 : hdr.tag.setWidth 32 ≠ 1#32 := fun he =>
                ht (BitVec.eq_of_toNat_eq (by
                  have h1 := congrArg BitVec.toNat he
                  have hlt := hdr.tag.isLt
                  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)] at h1
                  exact h1))
              sym => fsteps
            · rw [ite_eq_right ht] at hbr
              have ht1 : hdr.tag = 1#8 := Classical.byContradiction fun h => ht h
              have ht32 : hdr.tag.setWidth 32 = 1#32 := by rw [ht1]; rfl
              rcases hbr with ⟨fid, Rf, hmF, hfd⟩
              sym =>
                fsteps_nogrp
                ftactic =>
                  apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
                  have ha0 : e + 8#64 + ((0 : BitVec 32).setWidth 64 <<< 3) = e + 8#64 := by
                    rw [show ((0 : BitVec 32).setWidth 64 <<< 3) = 0#64 from rfl,
                      BitVec.add_zero]
                  refine ⟨fid, Rf, by rw [ha0]; exact hmF, ?_⟩
                  apply wp_call_of_spec; apply hFind; dsimp only [vals, Arg.val]
                  exact lkLctxFindDeclSpec_mono hfd fun (r, ()) m' hq => hq

theorem lk_lctx_validate_fvars_wp (Γ : Env)
    (hFindFvar : Γ.Has "lk_lctx_find_decl_fvar" lkLctxFindDeclFvarSpec) :
    ∀ xs m Q X, lkLctxValidateFvarsSpec xs m Q X →
      Func.wp Γ lk_lctx_validate_fvars.body xs m Q X := by
  dsimp [lk_lctx_validate_fvars]
  rintro ⟨lctx, num, fvars, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_lctx_validate_fvars_body
  dsimp only [lkLctxValidateFvarsSpec] at hspec
  by_cases hl0 : lctx = 0#64
  · rw [ite_eq_left hl0] at hspec; subst hl0; sym => fsteps
  · rw [ite_eq_right hl0] at hspec
    by_cases hn0 : num = 0#64
    · rw [ite_eq_left hn0] at hspec; subst hn0; sym => fsteps
    · rw [ite_eq_right hn0] at hspec
      by_cases hf0 : fvars = 0#64
      · rw [ite_eq_left hf0] at hspec; subst hf0; sym => fsteps
      · rw [ite_eq_right hf0] at hspec
        rcases hspec with ⟨fvPtrs, Rf, hlen, hmul_lt, hmArr, hlist0⟩
        sym =>
          fsteps_nogrp
          ftactic =>
            refine wp_while_record (ts := [i64]) (α := BitVec 64)
              (fun k => (k, ())) (fun k => fvPtrs.length - k.toNat)
              (fun k => k.toNat ≤ fvPtrs.length ∧
                lkLctxValidateFvarsList lctx (fvPtrs.drop k.toNat) m Q)
              (fun _ => Eq m) emp
              (fun _L hL => hL 0#64 m ⟨Nat.zero_le _, by simpa using hlist0⟩ (by rw [sep_emp]))
              fun _L k m1 ⟨hk_le, hlist⟩ hm1 ih => ?_
            rw [sep_emp] at hm1; subst hm1
            dsimp only [Blocks.get] at hk_le hlist ⊢
            by_cases hk_lt : k.toNat < fvPtrs.length
            · have hult : k.ult num = true := by
                unfold BitVec.ult; rw [← hlen]; simp [hk_lt]
              have hdrop : fvPtrs.drop k.toNat = fvPtrs[k.toNat] :: fvPtrs.drop (k.toNat + 1) :=
                List.drop_eq_getElem_cons hk_lt
              rw [hdrop] at hlist
              dsimp only [lkLctxValidateFvarsList] at hlist
              have hmul : k * 8#64 = BitVec.ofNat 64 (8 * k.toNat) := by
                apply BitVec.eq_of_toNat_eq
                rw [BitVec.toNat_mul, show (8#64 : BitVec 64).toNat = 8 from rfl,
                  BitVec.toNat_ofNat, Nat.mul_comm, Nat.mod_eq_of_lt (by omega)]
              have hcell := hmArr
              rw [array64_focus fvars fvPtrs hk_lt, ← hmul, sep_assoc] at hcell
              clear hmArr
              sym =>
                fsteps_nogrp
                ftactic =>
                  apply wp_call_of_spec; apply hFindFvar; dsimp only [vals, Arg.val]
                  refine lkLctxFindDeclFvarSpec_mono (lkLctxFindDeclFvarSpec_readOnly hlist)
                    fun (d, ()) m2 ⟨hm2eq, hbr⟩ => ?_
                  subst hm2eq
                  by_cases hd0 : d = 0#64
                  · rw [ite_eq_left hd0] at hbr; subst hd0; clear ih; sym => fsteps
                  · rw [ite_eq_right hd0] at hbr
                    have hk1 : (k + 1#64).toNat = k.toNat + 1 := by
                      rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                        Nat.mod_eq_of_lt (by omega)]
                    have hih_next : _L (k + 1#64, ()) m2 :=
                      ih (k + 1#64) m2 (by rw [hk1]; omega)
                        ⟨by rw [hk1]; omega, by rw [hk1]; exact hbr⟩ (by rw [sep_emp])
                    clear ih
                    sym => fsteps
            · have hult : k.ult num = false := by
                unfold BitVec.ult; rw [← hlen]; simp [hk_lt]
              have hdrop_nil : fvPtrs.drop k.toNat = [] :=
                List.drop_eq_nil_iff.mpr (by omega)
              rw [hdrop_nil] at hlist
              dsimp only [lkLctxValidateFvarsList] at hlist
              clear ih
              sym => fsteps

@[expose] def lkLocalCtxValidateOwn_fns : List Fn :=
  [lk_lctx_find_decl, lk_lctx_find_decl_fvar, lk_lctx_validate_fvars]

@[expose] def lkLocalCtxValidateOwnSpecs : List SpecEntry :=
  [ ⟨"lk_lctx_find_decl", [i64, i64], [i64], lkLctxFindDeclSpec, false⟩
  , ⟨"lk_lctx_find_decl_fvar", [i64, i64], [i64], lkLctxFindDeclFvarSpec, false⟩
  , ⟨"lk_lctx_validate_fvars", [i64, i64, i64], [i32], lkLctxValidateFvarsSpec, false⟩ ]

@[expose] def lkLocalCtxValidateCertSpecs : List SpecEntry :=
  lkLocalCtxCertSpecs ++ lkLocalCtxValidateOwnSpecs

/-- Closed acyclic `154`-function module (`151` `lkLocalCtxCertMod` + `lk_lctx_find_decl`,
`lk_lctx_find_decl_fvar`, `lk_lctx_validate_fvars`). -/
@[expose] def lkLocalCtxValidateCertMod : LeanQbe.T.Module :=
  { fns := lkLocalCtxCertMod.fns ++ lkLocalCtxValidateOwn_fns
    externs := []
    exits := [] }

abbrev lkLocalCtxValidateCertEnv : Env :=
  Env.ofTable lkLocalCtxValidateCertSpecs

theorem lkLocalCtxValidateCertMod_checkAcyclicTrie :
    lkLocalCtxValidateCertMod.checkAcyclicTrie = true := by
  t_kernel_rfl

theorem lkLocalCtxValidateCertSpecs_sigs :
    lkLocalCtxValidateCertSpecs.map SpecEntry.sig = lkLocalCtxValidateCertMod.fns.map Fn.sig := by
  simp only [lkLocalCtxValidateCertSpecs, lkLocalCtxValidateCertMod, List.map_append]
  rw [lkLocalCtxCertSpecs_sigs]
  rfl

theorem lkLocalCtxValidateCert :
    SegCert [] lkLocalCtxValidateCertMod.fns lkLocalCtxValidateCertSpecs := by
  intro Γ _ hAll
  obtain ⟨hBase, hVal⟩ := sat_append_split hAll
  have hBaseImpl := lkLocalCtxCert Γ (Env.Sat.nil Γ) hBase
  obtain ⟨hCore, _⟩ := sat_append_split hBase
  have hObj : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs},
      ⟨nm, as, bs, S, false⟩ ∈ lkCoreLeanObjSpecs → Γ.Has nm S := fun hm =>
    has_of_sat_mem hCore (by
      dsimp only [lkCoreCertSpecs]
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_right _ hm))))
  have hNL : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs},
      ⟨nm, as, bs, S, false⟩ ∈ lkCoreNameLevelSpecs → Γ.Has nm S := fun hm =>
    has_of_sat_mem hCore (by
      dsimp only [lkCoreCertSpecs]
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hm)))
  have hAlg : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs},
      ⟨nm, as, bs, S, false⟩ ∈ lkCoreStrUpdatersSpecs → Γ.Has nm S := fun hm =>
    has_of_sat_mem hCore (by
      dsimp only [lkCoreCertSpecs]
      exact List.mem_append_right _ hm)
  have hScal : Γ.Has "lk_is_scalar" lkIsScalarSpec := hObj (by
    dsimp only [lkCoreLeanObjSpecs]
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hTag : Γ.Has "lk_obj_tag" lkObjTagSpec := hObj (by
    dsimp only [lkCoreLeanObjSpecs]
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec := hObj (by
    dsimp only [lkCoreLeanObjSpecs]
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hGetU64 : Γ.Has "lk_ctor_get_uint64" lkCtorGetU64Spec := hObj (by
    dsimp only [lkCoreLeanObjSpecs]
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hNameHash : Γ.Has "lk_name_hash" lkNameHashSpec := hNL (by
    dsimp only [lkCoreNameLevelSpecs]
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hNameEq : Γ.Has "lk_name_eq" lkNameEqSpec := hAlg (by
    dsimp only [lkCoreStrUpdatersSpecs]
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hFind : Γ.Has "lk_lctx_find_decl" lkLctxFindDeclSpec := has_of_sat_mem hVal (by
    dsimp only [lkLocalCtxValidateOwnSpecs]
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hFindFvar : Γ.Has "lk_lctx_find_decl_fvar" lkLctxFindDeclFvarSpec := has_of_sat_mem hVal (by
    dsimp only [lkLocalCtxValidateOwnSpecs]
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hValImpl : TableImpl Γ lkLocalCtxValidateOwn_fns lkLocalCtxValidateOwnSpecs := by
    simp only [TableImpl, lkLocalCtxValidateOwn_fns, lkLocalCtxValidateOwnSpecs]
    exact ⟨⟨⟨rfl, rfl, rfl⟩, lk_lctx_find_decl_wp Γ hScal hGet hGetU64 hNameHash hNameEq⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_lctx_find_decl_fvar_wp Γ hScal hTag hGet hFind⟩,
      ⟨⟨rfl, rfl, rfl⟩, lk_lctx_validate_fvars_wp Γ hFindFvar⟩,
      trivial⟩
  have hlenBase : lkLocalCtxCertMod.fns.length = lkLocalCtxCertSpecs.length := by
    have h := congrArg List.length lkLocalCtxCertSpecs_sigs
    simp only [List.length_map] at h
    exact h.symm
  exact tableImpl_append hlenBase hBaseImpl hValImpl

theorem lkLocalCtxValidateCertMod_allFns_wf : AllFns Fn.Wf lkLocalCtxValidateCertMod.fns := by
  refine allFns_append lkLocalCtxCertMod_allFns_wf ?_
  exact ⟨lk_lctx_find_decl_wf, lk_lctx_find_decl_fvar_wf, lk_lctx_validate_fvars_wf, trivial⟩

/-- **Closed `154`-function whole-module soundness proof covering `lk_lctx_find_decl`,
`lk_lctx_find_decl_fvar`, and `lk_lctx_validate_fvars` (`P1-9`, `<= std3`)!** -/
theorem lkLocalCtxValidateCertMod_moduleOk :
    ModuleOk lkLocalCtxValidateCertEnv lkLocalCtxValidateCertMod :=
  ModuleOk.ofCanonicalTrie lkLocalCtxValidateCertMod_checkAcyclicTrie
    lkLocalCtxValidateCertMod_allFns_wf
    (by have h := congrArg (List.map Prod.fst) lkLocalCtxValidateCertSpecs_sigs
        simpa only [List.map_map, Function.comp_def, SpecEntry.sig, Fn.sig] using h)
    (fun Γ hOwn => lkLocalCtxValidateCert Γ (Env.Sat.nil Γ) hOwn)

end

private theorem lkLocalCtxProofs_std3_bundle : True := by
  let _ := @lkLocalCtxCertMod_checkAcyclicTrie
  let _ := @lkLocalCtxCertMod_moduleOk
  let _ := @lkLocalCtxCertUnit
  let _ := @lkLctxChainLookup_ne_zero_iff
  let _ := @lk_lctx_find_decl_wp
  let _ := @lk_lctx_find_decl_fvar_wp
  let _ := @lk_lctx_validate_fvars_wp
  let _ := @lkLocalCtxValidateCertMod_checkAcyclicTrie
  let _ := @lkLocalCtxValidateCertMod_moduleOk
  trivial

#assert_std3 lkLocalCtxProofs_std3_bundle

end LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs
