/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Main
public import LeanQbe.T.Flat
meta import Lean
meta import LeanQbe.T.MainCertInline
meta import LeanQbe.T.Examples.Arisca.Build.GuestWm

/-! # Materialized `TFlatFn` Data Shard S05 (`topo[60..72)`) -/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.Build.GuestFlatS05

open LeanQbe.T

meta section

open Lean Elab Command

run_cmd do
  let ns ← getCurrNamespace
  let wm := LeanQbe.T.Examples.Arisca.Build.GuestWm.guestWm
  let permIdxs : List Nat := [54, 56, 53, 51, 48, 32, 25, 26, 47, 42, 31, 41]
  let tfs : List TFlatFn := permIdxs.map fun wi =>
    let wf := wm.funcs[wi]!
    let fn := LeanQbe.T.Wasm.lowerFn wm wf
    ⟨fn.name, fn.as, fn.rs, reifyFunc fn.body⟩
  let flatTy := Lean.mkConst ``LeanQbe.T.TFlatFn
  let fnTy := Lean.mkConst ``LeanQbe.T.Fn
  let listFlatTy := mkApp (Lean.mkConst ``List [.zero]) flatTy
  let listFnTy := mkApp (Lean.mkConst ``List [.one]) fnTy
  liftCoreM do
    let (flatConsts, fnConsts) ← InlineMeta.emitMatFnDefs ns tfs false
    addCertDef (ns ++ `flats) listFlatTy
      (InlineMeta.mkListLit .zero flatTy flatConsts) false
    addCertDef (ns ++ `fns) listFnTy
      (InlineMeta.mkListLit .one fnTy fnConsts) false

end

end LeanQbe.T.Examples.Arisca.Build.GuestFlatS05
