/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.CopyWiden
import LeanQbe.T.CopyWidenLemmas
import LeanQbe.T.AddrRangeOpt
import LeanQbe.T.AddrRangeOptLemmas
import LeanQbe.T.Fold
import LeanQbe.T.FoldLemmas
import LeanQbe.T.OptFlatValue
import LeanQbe.T.OptFlatValueLemmas
import LeanQbe.T.Inline
import LeanQbe.T.InlineLemmas
import LeanQbe.T.MainInline
import LeanQbe.T.Opt
import LeanQbe.T.Driver
import LeanQbe.T.FlatInterp
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Amd64.Targ
import LeanQbe.T.Amd64.AsmV2.ElfLower
import LeanQbe.T.Examples.Arisca.Src.Module
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.CopyWiden
meta import LeanQbe.T.AddrRangeOpt
meta import LeanQbe.T.Fold
meta import LeanQbe.T.OptFlatValue
meta import LeanQbe.T.Inline
meta import LeanQbe.T.MainInline
meta import LeanQbe.T.Opt
meta import LeanQbe.T.Driver
meta import LeanQbe.T.FlatInterp
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Amd64.AsmV2.ElfLower
meta import LeanQbe.T.Examples.Arisca.Src.Module

/-!
# Wave-5 Mid-End `CopyWiden`, `AddrRangeOpt`, `Fold`, & `Inline` Tests (`W5MidEndCopyAddrTest`)

M6 private-import leaf regression suite covering PR-W5-2:
1. `CopyWiden`: multi-stream thresholds (`copyMinTrip`: `16` for 2 streams, `32` for `≥ 3`
   streams) and default `useVec16U32 := true`, verifying x86-64 `Amd64.AsmV2` `movups` ELF
   lowering on single-stream `u32` copy and copy+poison loops.
2. `AddrRangeOpt`: `tryAddrSameDispOne` outer-base depth guard (`d2 == 0 ∧ bd < id`) preserves
   loop-invariant `base + disp` for `LICM` hoisting when `foldDisp = true`, while keeping
   same-depth `(base + d1) + (idx <<< sh)` CSE active.
3. `Fold` + `OptFlatValue.foldFlat`: `BitsIdiom.selectConst` collapses `cmp o (select c k1 k2) k3`
   and symmetric `cmp o k3 (select c k1 k2)` directly into constants, `c`, or `!c` (including
   `ar_mcmp`'s `select c (-1) 1` comparisons against `0` and `ofBool` comparisons).
4. `Inline`: tiny 1-loop leaf policy (`clp == 1 && csz ≤ 24 && peakLive ≤ 4`, `k ≤ 8`) inlines all
   5 `ar_dzero` calls into `ar_do_gate` in `ariscaModule`.
5. Standard-axiom (`#assert_std3`) verification across all touched passes.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.W5MidEndCopyAddrTest

open LeanQbe.T

section

/-! ## 1. `CopyWiden` Multi-Stream Thresholds & Verified x64 `movups` ELF Lowering -/

private def dummyAddr : CopyWiden.AddrSpec := { base := .imm 0#64, off? := none, ivIdx := 0 }
private def stU32 : CopyWiden.CopyStream := { is64 := false, src := dummyAddr, dst := dummyAddr }
private def stU64 : CopyWiden.CopyStream := { is64 := true, src := dummyAddr, dst := dummyAddr }

#guard ({} : CopyWidenConfig).useVec16U32 == true
#guard CopyWiden.copyMinTrip [stU32] == 8
#guard CopyWiden.copyMinTrip [stU64] == 4
#guard CopyWiden.copyMinTrip [stU32, stU32] == 16
#guard CopyWiden.copyMinTrip [stU64, stU64] == 16
#guard CopyWiden.copyMinTrip [stU32, stU64, stU64] == 32
#guard CopyWiden.copyMinTrip [stU32, stU64, stU64, stU64] == 32

private def copyU32Loop : Func [i64, i64, i64] [i64] := fun _ _ (dst, src, n, ()) =>
  loop1 (ts := [i64])
    (fun lp (i, ()) =>
      .let_ (op2 (.cmp .ult i64) (.var i) (.var n)) fun (cond, ()) =>
      .jnz (.var cond)
        (.let_ (op2 (.shl i64) (.var i) (.imm 2)) fun (off, ()) =>
         .let_ (op2 (.add i64) (.var src) (.var off)) fun (ps, ()) =>
         .load i32 (.var ps) fun v =>
         .let_ (op2 (.add i64) (.var dst) (.var off)) fun (pd, ()) =>
         .store (t := i32) (.var v) (.var pd)
           (.let_ (op2 (.add i64) (.var i) (.imm 1)) fun (i', ()) =>
            .jump lp (.var i', ())))
        (.ret (.var i, ())))
    (fun lp => .jump lp (.imm 0, ()))

private def copyPoisonU32Loop : Func [i64, i64, i64] [i64] := fun _ _ (dst, src, n, ()) =>
  loop1 (ts := [i64])
    (fun lp (i, ()) =>
      .let_ (op2 (.cmp .ult i64) (.var i) (.var n)) fun (cond, ()) =>
      .jnz (.var cond)
        (.let_ (op2 (.shl i64) (.var i) (.imm 2)) fun (off, ()) =>
         .let_ (op2 (.add i64) (.var src) (.var off)) fun (ps, ()) =>
         .load i32 (.var ps) fun v =>
         .let_ (op2 (.add i64) (.var dst) (.var off)) fun (pd, ()) =>
         .store (t := i32) (.var v) (.var pd)
           (.store (t := i32) (.imm 0xFFFFFFFF#32) (.var ps)
             (.let_ (op2 (.add i64) (.var i) (.imm 1)) fun (i', ()) =>
              .jump lp (.var i', ()))))
        (.ret (.var i, ())))
    (fun lp => .jump lp (.imm 0, ()))

private def fnCopyU32 : Fn := ⟨"w5_copy_u32", _, _, copyU32Loop⟩
private def fnCopyPoisonU32 : Fn := ⟨"w5_copy_poison_u32", _, _, copyPoisonU32Loop⟩

private def isX64Movups : Amd64.x64Isa.Directive → Bool
  | .instr (.avx _ _ (.movups _ _)) | .instr (.avx _ _ (.vmovups _ _)) => true
  | _ => false

-- x86-64 default pipeline emits ≥ 4 `vmovups`/`movups` (2 loads + 2 stores per 32B iter) and ELF!
#guard match Driver.compileFnFlatWith {} Amd64.x64Isa Amd64.x64LegalTarget fnCopyU32 with
  | .ok ds =>
    (ds.filter isX64Movups).length ≥ 4 &&
    (Amd64.AsmV2.assembleDirectivesToElf64 [] ds true true).isOk
  | .error _ => false

#guard match Driver.compileFnFlatWith {} Amd64.x64Isa Amd64.x64LegalTarget
    fnCopyPoisonU32 with
  | .ok ds =>
    (ds.filter isX64Movups).length ≥ 4 &&
    (Amd64.AsmV2.assembleDirectivesToElf64 [] ds true true).isOk
  | .error _ => false

/-! ## 2. `AddrRangeOpt` Outer-Invariant `base + disp` Guard on AArch64 -/

/-- `ar_ttsim` shape: `base + 0x2dc` is depth-0 outer-invariant while `iv` varies in depth-1. -/
private def outerBaseDispLoop : Func [i64, i32] [i32] := fun _ _ (base, n, ()) =>
  loop1 (ts := [i32, i32])
    (fun lp (iv, acc, ()) =>
      .let_ (op2 (.cmp .ult i32) (.var iv) (.var n)) fun (go, ()) =>
      .jnz (.var go)
        (.let_ (op2 (.add i64) (.var base) (.imm 0x2dc)) fun (b1, ()) =>
         .let_ (op1 (.zext 32 64) (.var iv)) fun (iv64, ()) =>
         .let_ (op2 (.shl i64) (.var iv64) (.imm 2)) fun (sc, ()) =>
         .let_ (op2 (.add i64) (.var b1) (.var sc)) fun (ptr, ()) =>
         .load i32 (.var ptr) fun v =>
         .let_ (op2 (.add i32) (.var acc) (.var v)) fun (acc', ()) =>
         .let_ (op2 (.add i32) (.var iv) (.imm 1)) fun (iv', ()) =>
         .jump lp (.var iv', .var acc', ()))
        (.ret (.var acc, ())))
    (fun lp => .jump lp (.imm 0, .imm 0, ()))

private def countOuterLets {rs : List Ty} : TFlat rs → Nat
  | .let_ _ k => 1 + countOuterLets k
  | .roAddr _ k | .fnAddr _ k | .load _ _ k | .store _ _ k | .call _ _ _ k _
  | .callTable _ _ _ _ k | .callInd _ _ _ k =>
      countOuterLets k
  | .jnz _ t e => countOuterLets t + countOuterLets e
  | .jump _ _ | .ret _ | .exit _ _ | .hlt => 0
  | .group _ k => countOuterLets k
  | .stackalloc _ _ _ body k => countOuterLets body + countOuterLets k

-- `addrRangeOptFlatWith true` does NOT destroy outer-invariant `(base + 0x2dc) + (iv <<< 2)`.
theorem outerBaseDispLoop_unchanged :
    let tf := reifyFunc outerBaseDispLoop
    AddrRangeOpt.addrRangeOptFlatWith true [i64, i32] tf = tf := by
  rfl

-- `lateCfgPreWith true false` + `licm` hoists `base + 0x2dc` out of the loop!
#guard countOuterLets (reifyFunc
  (Func.dceP (Func.licm (Func.lateCfgPreWith true false outerBaseDispLoop)))) ≥ 1

-- Same-depth `(base + d1) + (idx <<< 2)` at depth 0 STILL reassociates under `foldDisp = true`!
private def sameDepthDispFn : Func [i64, i64] [i32] := fun _ _ (base, idx, ()) =>
  .let_ (op2 (.add i64) (.var base) (.imm 708)) fun (b1, ()) =>
  .let_ (op2 (.shl i64) (.var idx) (.imm 2)) fun (sc1, ()) =>
  .let_ (op2 (.add i64) (.var b1) (.var sc1)) fun (p1, ()) =>
  .load i32 (.var p1) fun v1 =>
  .ret (.var v1, ())

#guard
  let tf := reifyFunc sameDepthDispFn
  countOuterLets (AddrRangeOpt.addrRangeOptFlatWith true [i64, i64] tf) != countOuterLets tf

/-! ## 3. `Fold` `cmp(select c k1 k2) k3` Collapse (`ar_mcmp` Pattern) -/

private def isCmpCode : {sig ts : List Ty} → OpCode sig ts → Bool
  | _, _, .cmp .. => true
  | _, _, _ => false

private def countCmpOps {rs : List Ty} : TFlat rs → Nat
  | .let_ op k => (if isCmpCode op.code then 1 else 0) + countCmpOps k
  | .roAddr _ k | .fnAddr _ k | .load _ _ k | .store _ _ k | .call _ _ _ k _
  | .callTable _ _ _ _ k | .callInd _ _ _ k =>
      countCmpOps k
  | .jnz _ t e => countCmpOps t + countCmpOps e
  | .jump _ _ | .ret _ | .exit _ _ | .hlt => 0
  | .group _ k => countCmpOps k
  | .stackalloc _ _ _ body k => countCmpOps body + countCmpOps k

private def selectCmpFn (o : CmpOp) (swapSides : Bool) (k1 k2 k3 : BitVec 32) :
    Func [.bool] [.bool] := fun _ _ (c, ()) =>
  .let_ (op3 (.select i32) (.var c) (.imm k1) (.imm k2)) fun (s, ()) =>
  let cmpOp := if swapSides then op2 (.cmp o i32) (.imm k3) (.var s)
               else op2 (.cmp o i32) (.var s) (.imm k3)
  .let_ cmpOp fun (r, ()) =>
  .ret (.var r, ())

private def selectCmpDoubleNegFn : Func [.bool] [.bool] := fun _ _ (c, ()) =>
  .let_ (op3 (.select i32) (.var c) (.imm (0#32 - 1#32)) (.imm 1#32)) fun (s, ()) =>
  .let_ (op2 (.cmp .sgt i32) (.var s) (.imm 0#32)) fun (r1, ()) =>
  .let_ (op1 (.not .bool) (.var r1)) fun (r2, ()) =>
  .ret (.var r2, ())

private def ofBoolCmpFn (o : CmpOp) (k3 : BitVec 32) : Func [.bool] [.bool] := fun _ _ (c, ()) =>
  .let_ (op1 (.ofBool 32) (.var c)) fun (b, ()) =>
  .let_ (op2 (.cmp o i32) (.var b) (.imm k3)) fun (r, ()) =>
  .ret (.var r, ())

private def neg1 : BitVec 32 := 0#32 - 1#32

private def foldCmpCount (f : Func [.bool] [.bool]) : Nat :=
  countCmpOps (OptFlatValue.foldFlat [.bool] (reifyFunc f))

-- All 6 `ar_mcmp` comparisons against 0 eliminate the `.cmp` op completely!
#guard foldCmpCount (selectCmpFn .slt false neg1 1#32 0#32) == 0
#guard foldCmpCount (selectCmpFn .sle false neg1 1#32 0#32) == 0
#guard foldCmpCount (selectCmpFn .sgt false neg1 1#32 0#32) == 0
#guard foldCmpCount (selectCmpFn .sge false neg1 1#32 0#32) == 0
#guard foldCmpCount (selectCmpFn .eq  false neg1 1#32 0#32) == 0
#guard foldCmpCount (selectCmpFn .ne  false neg1 1#32 0#32) == 0
-- Symmetric `cmp o 0 (select c (-1) 1)` also eliminates `.cmp`!
#guard foldCmpCount (selectCmpFn .sgt true neg1 1#32 0#32) == 0
#guard foldCmpCount (selectCmpFn .slt true neg1 1#32 0#32) == 0
-- Double negation `not (cmp .sgt (select c (-1) 1) 0)` collapses back to `c` (0 cmp)!
#guard foldCmpCount selectCmpDoubleNegFn == 0
-- `ofBool 32 c` comparisons against 0 also eliminate `.cmp`!
#guard foldCmpCount (ofBoolCmpFn .ne 0#32) == 0
#guard foldCmpCount (ofBoolCmpFn .eq 0#32) == 0

-- Exact `foldFlat` / `Func.fold` structural parity
theorem foldFlat_selectCmp_slt_parity :
    let f := selectCmpFn .slt false neg1 1#32 0#32
    OptFlatValue.foldFlat [.bool] (reifyFunc f) = reifyFunc (Func.fold f) := by
  rfl

theorem foldFlat_selectCmp_sgt_parity :
    let f := selectCmpFn .sgt false neg1 1#32 0#32
    OptFlatValue.foldFlat [.bool] (reifyFunc f) = reifyFunc (Func.fold f) := by
  rfl

-- Concrete execution parity across `c ∈ {false, true}` for all comparison ops and both orders
private def emptyMod : Module := { fns := [], externs := [] }

private def checkSelectCmpParity (o : CmpOp) (sw : Bool) (k1 k2 k3 : BitVec 32) : Bool :=
  let f := selectCmpFn o sw k1 k2 k3
  let fo := Func.fold f
  [false, true].all fun c =>
    match interpFunc emptyMod 100 f (c, ()) ∅, interpFunc emptyMod 100 fo (c, ()) ∅ with
    | .ok r1 _, .ok r2 _ => decide (r1 = r2)
    | _, _ => false

#guard checkSelectCmpParity .slt false neg1 1#32 0#32
#guard checkSelectCmpParity .sle false neg1 1#32 0#32
#guard checkSelectCmpParity .sgt false neg1 1#32 0#32
#guard checkSelectCmpParity .sge false neg1 1#32 0#32
#guard checkSelectCmpParity .eq  false neg1 1#32 0#32
#guard checkSelectCmpParity .ne  false neg1 1#32 0#32
#guard checkSelectCmpParity .sgt true  neg1 1#32 0#32
#guard checkSelectCmpParity .slt true  neg1 1#32 0#32
#guard checkSelectCmpParity .eq  true  neg1 1#32 0#32
#guard checkSelectCmpParity .ne  true  neg1 1#32 0#32

/-! ## 4. `Inline` Tiny 1-Loop Leaf Policy (`ar_dzero` into `ar_do_gate`) -/

private def cm : InlineCostModel := {}
private def mkCaller (nm : Sym) (fsz flp : Nat) : FnCostSummary := ⟨nm, fsz, flp, 1, 10, []⟩
private def mkCallee (nm : Sym) (csz clp cpk : Nat) : FnCostSummary := ⟨nm, csz, clp, 0, cpk, []⟩
private def mkEdge (nm : Sym) (k d live : Nat) : InlCallEdge := ⟨nm, k, d, live, false⟩

-- Tiny 1-loop leaves (`clp = 1, csz ≤ 24, peakLive ≤ 4`) are allowed up to `k ≤ 8`.
#guard cm.allowEdge 7 (mkCaller "ar_do_gate" 250 3)
  (mkEdge "ar_dzero" 5 0 8) (mkCallee "ar_dzero" 14 1 4) == true
#guard cm.allowEdge 8 (mkCaller "ar_do_gate" 250 3)
  (mkEdge "ar_dzero" 8 0 8) (mkCallee "ar_dzero" 24 1 4) == true
-- Boundary rejections: `k = 9`, `csz = 25`, `peakLive = 5` (at `k = 5 > 4`).
#guard cm.allowEdge 9 (mkCaller "ar_do_gate" 250 3)
  (mkEdge "ar_dzero" 9 0 8) (mkCallee "ar_dzero" 14 1 4) == false
#guard cm.allowEdge 7 (mkCaller "ar_do_gate" 250 3)
  (mkEdge "ar_dzero" 5 0 8) (mkCallee "ar_dzero" 25 1 4) == false
#guard cm.allowEdge 7 (mkCaller "ar_do_gate" 250 3)
  (mkEdge "ar_dzero" 5 0 8) (mkCallee "ar_dzero" 24 1 5) == false

-- Real `Arisca` module: `ar_do_gate` inlines all 5 `ar_dzero` calls (`0` calls remaining)!
private def dummyFn : Fn := ⟨"", [], [], fun _ _ _ => .hlt⟩

private def hasCall (sym : Sym) (fn : Fn) : Bool :=
  lookupCallSite
    (exprCallSites [] (fn.body (fun _ => Unit) (fun _ => Unit) (Tup.units fn.as))) sym > 0

private def findFn (fns : List Fn) (nm : Sym) : Fn :=
  (fns.find? (fun f => f.name == nm)).getD dummyFn

private def ariscaInl : Module :=
  LeanQbe.T.Examples.Arisca.Src.Module.ariscaModule.inlinePolicy InlinePolicy.generic

#guard hasCall "ar_dzero" (findFn ariscaInl.fns "ar_do_gate") == false
#guard hasCall "ar_dzero" (findFn ariscaInl.fns "ar_dlit") == false
#guard hasCall "ar_dzero" (findFn ariscaInl.fns "ar_dmul") == false

/-! ## 5. Standard-Axiom (`<= std3`) Assertions -/

#assert_std3 LeanQbe.T.Func.copyWidenWith_wf
#assert_std3 LeanQbe.T.Func.copyWidenWith_spec
#assert_std3 LeanQbe.T.Module.copyWiden_ok
#assert_std3 LeanQbe.T.Func.addrRangeOptWith_wf
#assert_std3 LeanQbe.T.Func.addrRangeOptWith_spec
#assert_std3 LeanQbe.T.AddrRangeOpt.addrRangeOptFlatWith_eq
#assert_std3 LeanQbe.T.Func.fold_wf
#assert_std3 LeanQbe.T.Func.fold_spec
#assert_std3 LeanQbe.T.OptFlatValue.foldFlat_eq
#assert_std3 LeanQbe.T.OptFlatValue.denoteFunc_foldFlat
#assert_std3 LeanQbe.T.Module.optInlinePolicy_ok

end

end LeanQbeTest.T.W5MidEndCopyAddrTest
