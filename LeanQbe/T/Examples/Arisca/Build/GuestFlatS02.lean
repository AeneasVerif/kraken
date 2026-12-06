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

/-! # Materialized `TFlatFn` Data Shard S02 (`topo[24..36)`) -/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.Build.GuestFlatS02

open LeanQbe.T

meta section

open Lean Elab Command

run_cmd do
  let ns ← getCurrNamespace
  let wm := LeanQbe.T.Examples.Arisca.Build.GuestWm.guestWm
  let permIdxs : List Nat := [14, 22, 12, 10, 11, 9, 15, 17, 19, 62, 65, 66]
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

end LeanQbe.T.Examples.Arisca.Build.GuestFlatS02
