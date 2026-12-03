/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Native.Interp
public import LeanQbe.T.Native.InterpCodec
public import LeanQbe.T.Examples.Native.AriscaWasm

/-!
# Tier-0 Verified `.interp` Scaffolding for `Native.AriscaWasm` (`AriscaInterp`)

Arch-free (`0` `Kissat` imports, `0` `Amd64`/`Arm64` imports, `<= std3`) Tier-0 `.interp`
realization constructors and soundness bridges for any validated Wasm guest package
`pkg : AriscaWasmGuestPkg`:
- `ariscaInterpRealOf pkg`: `InterpRealization (ariscaWasmUnit pkg)` via `InterpRealization.ofUnit`.
- `ariscaInterpRealOfChunks pkg`: sharded `InterpRealization.ofFnChunks` constructor for large
  materialized Wasm guests.
- `ariscaWasm_tier0_interp_returns` & `ariscaWasm_tier0_interpBA_returns`: lift Tier-0
  `interpFlatCallKernel` / `interpFlatCallBA` outcomes (`2 MiB` Wasm mem, `64 KiB` work buffer) to
  `NativeProc.Returns` and `BVProgInit.BVLogicalExpr.Unsat` /
  `Std.Tactic.BVDecide.BVLogicalExpr.Unsat`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Native.AriscaWasm

open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Proofs.AriscaNative

/-- Direct `InterpRealization` constructor for any closed `ariscaWasmUnit pkg` (`0` externs). -/
@[expose] public def ariscaInterpRealOf (pkg : AriscaWasmGuestPkg) :
    InterpRealization (ariscaWasmUnit pkg) :=
  InterpRealization.ofUnit (ariscaWasmUnit pkg) (baClosedMod_externs pkg)

/-- Sharded `InterpRealization.ofFnChunks` constructor for giant materialized Wasm guest +
`baNativeHostMod` function lists. -/
@[expose] public def ariscaInterpRealOfChunks (pkg : AriscaWasmGuestPkg)
    (flatNat : Nat) (chunks : List (List Fn × ByteChunk))
    (hpart : (chunks.map Prod.fst).flatten = (ariscaWasmUnit pkg).mod.fns)
    (hslices : ∀ p ∈ chunks, encodeFnSliceChunk p.1 = p.2)
    (hflat : flatNat = combineFnSliceChunks (ariscaWasmUnit pkg).mod.fns.length
      (chunks.map Prod.snd)) :
    InterpRealization (ariscaWasmUnit pkg) :=
  InterpRealization.ofFnChunks (ariscaWasmUnit pkg) flatNat (baClosedMod_externs pkg)
    chunks hpart hslices hflat

/-- Lift a verified Tier-0 `interpFlatCallKernel` execution of `fm` refining
`(ariscaWasmUnit pkg).mod` into `(ariscaWasmProcTier0 pkg).Returns` and
`BVProgInit.BVLogicalExpr.Unsat`. -/
public theorem ariscaWasm_tier0_interp_returns (pkg : AriscaWasmGuestPkg) (fm : FlatModule)
    (href : fm.Refines (ariscaWasmUnit pkg).mod) (bs : List UInt8) (fuel : Nat)
    (hdom : ariscaWasmDom tier0WmemCap tier0WorkCap #[bs] = true)
    (hrun : interpFlatCallKernel fm "bv_solve_bytes_arisca_native"
      (ariscaWasmAbi tier0WmemCap tier0WorkCap) #[bs] fuel =
      .ok { rc := 20#64, outs := #[] }) :
    (ariscaWasmProcTier0 pkg).Returns #[bs] { rc := 20#64, outs := #[] } ∧
      ∀ prog : BVProgInit.BVLogicalExpr, BVProgInit.parse bs = some prog → prog.Unsat := by
  rw [interpFlatCallKernel_eq_interpFlatCall] at hrun
  have hret : (ariscaWasmProcTier0 pkg).Returns #[bs] { rc := 20#64, outs := #[] } :=
    interpFlatCall_returns (P := ariscaWasmProcTier0 pkg) (baClosedMod_externs pkg) hdom hrun href
  refine ⟨hret, fun prog hp => ?_⟩
  exact NativeProc.post_of_returns hret rfl (by simp) prog hp

/-- Lift a Tier-0 `interpFlatCallBA` execution of `fm` refining `(ariscaWasmUnit pkg).mod`
into `(ariscaWasmProcTier0 pkg).Returns` and `Std.Tactic.BVDecide.BVLogicalExpr.Unsat`. -/
public theorem ariscaWasm_tier0_interpBA_returns (pkg : AriscaWasmGuestPkg) (fm : FlatModule)
    (href : fm.Refines (ariscaWasmUnit pkg).mod) (bs : List UInt8) (fuel : Nat)
    (hdom : ariscaWasmDom tier0WmemCap tier0WorkCap #[bs] = true)
    (hrun : (interpFlatCallBA fm "bv_solve_bytes_arisca_native"
      (ariscaWasmAbi tier0WmemCap tier0WorkCap) (inputsToByteArrays #[bs]) fuel).toCallResult =
      .ok { rc := 20#64, outs := #[] }) :
    (ariscaWasmProcTier0 pkg).Returns #[bs] { rc := 20#64, outs := #[] } ∧
      ∀ prog : Std.Tactic.BVDecide.BVLogicalExpr, BVProg.parse bs = some prog → prog.Unsat := by
  rw [interpFlatCallBA_eq_interpFlatCall] at hrun
  have hret : (ariscaWasmProcTier0 pkg).Returns #[bs] { rc := 20#64, outs := #[] } :=
    interpFlatCall_returns (P := ariscaWasmProcTier0 pkg) (baClosedMod_externs pkg) hdom hrun href
  refine ⟨hret, BVProgInit.unsat_std_of_init (fun prog hp => ?_)⟩
  exact NativeProc.post_of_returns hret rfl (by simp) prog hp

end LeanQbe.T.Examples.Native.AriscaWasm
