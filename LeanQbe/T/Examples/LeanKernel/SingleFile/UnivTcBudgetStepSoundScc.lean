/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel

/-!
# Wave-E6 Layer-2 Tarjan-SCC & Balanced-BST 5-Stage Disjointness Certificate
(`SingleFile/UnivTcBudgetStepSoundScc`)

Lightweight (`0` ISA imports `#eval` guard, `0` `maxHeartbeats`, `<= std3`, `100%` `#assert_std3`,
`0` `sorry`, `0` open structures) kernel certificate exporting pure-`UInt8` balanced `SfStrTree`
(`sfLiveTree`, `sfL2Tree`) plus `sfBudSccCovers_b` verifying completeness, `Nodup`, and 5-stage
pairwise disjointness for `(sccOrder lkSfTcEngine_fns).flatten`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcBudgetStepSoundScc

open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel

#eval show Lean.CoreM Unit from do
  let arch := (← Lean.getEnv).allImportedModuleNames.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcBudgetStepSoundScc leaked arch imports: {arch.toList}"

public section

/-- Pure `Nat`-compared byte-list `<` (`<= std3`, `0` `LinearOrderPackage._proof_*`). -/
@[expose] def sfBytesLt : List UInt8 → List UInt8 → Bool
  | [], _ :: _ => true | _, [] => false
  | a :: as, b :: bs =>
    let x := a.toBitVec.toNat; let y := b.toBitVec.toNat
    if Nat.beq x y then sfBytesLt as bs else Nat.blt x y

/-- Pure byte-list string `<` (`<= std3`). -/
@[expose] def sfStrLt (a b : String) : Bool :=
  sfBytesLt a.toByteArray.data.toList b.toByteArray.data.toList

/-- Kernel-reducible balanced string BST (`<= std3`). -/
inductive SfStrTree where | leaf | node (k : String) (l r : SfStrTree)

/-- Balanced BST membership lookup (`<= std3`). -/
@[expose] def SfStrTree.mem (x : String) : SfStrTree → Bool
  | .leaf => false
  | .node k l r => if x == k then true else if sfStrLt x k then l.mem x else r.mem x

end

public meta partial def mkStrTreeExpr (arr : Array String) (lo hi : Nat) : Lean.Expr :=
  if hi ≤ lo then Lean.mkConst ``SfStrTree.leaf
  else
    let mid := (lo + hi) / 2
    Lean.mkApp3 (Lean.mkConst ``SfStrTree.node) (Lean.toExpr arr[mid]!)
      (mkStrTreeExpr arr lo mid) (mkStrTreeExpr arr (mid + 1) hi)

public meta def sfMetaBytesLt : List UInt8 → List UInt8 → Bool
  | [], _ :: _ => true | _, [] => false
  | x :: xs, y :: ys =>
    let a := x.toBitVec.toNat; let b := y.toBitVec.toNat
    if Nat.beq a b then sfMetaBytesLt xs ys else Nat.blt a b

public meta def sfMetaStrLt (a b : String) : Bool :=
  sfMetaBytesLt a.toByteArray.data.toList b.toByteArray.data.toList

public section

/-- Balanced BST of all `554` `lkSfRtLiveNames`. -/
@[expose] def sfLiveTree : SfStrTree :=
  by_elab
    let a := lkSfRtLiveNames.toArray.qsort sfMetaStrLt; return mkStrTreeExpr a 0 a.size

/-- Balanced BST of all `155` `lkSfTcEngineSccMod.fns` names. -/
@[expose] def sfL2Tree : SfStrTree :=
  by_elab
    let a := (lkSfTcEngineSccMod.fns.map Fn.name).toArray.qsort sfMetaStrLt
    return mkStrTreeExpr a 0 a.size

/-- Evaluate `sccOrder` completeness & `Nodup` with shared `scc` argument (`0` re-evaluation). -/
@[expose] def sfCheckSccOnce (scc l2 : List String) : Bool :=
  l2.all (fun s => scc.contains s) && listNodup scc && listNodup l2

/-- Evaluate 5-stage `Nodup` & pairwise disjointness using `sfLiveTree` (`O(N log M)`). -/
@[expose] def sfCheckDisj5 (l1b l2 l3a l3b t1b t2 : List String) : Bool :=
  lkSfRtLiveNames.all (fun s => sfLiveTree.mem s) &&
  l2.all (fun s => sfL2Tree.mem s) &&
  listNodup l1b && listNodup l3b &&
  l1b.all (fun s => !sfLiveTree.mem s && !t1b.contains s) &&
  l2.all (fun s => !sfLiveTree.mem s && !t2.contains s) &&
  l3a.all (fun s => !sfLiveTree.mem s && !l3b.contains s) &&
  l3b.all (fun s => !sfLiveTree.mem s)

/-- Kernel-checked completeness, `Nodup`, BST completeness, and 5-stage pairwise disjointness for
`(sccOrder lkSfTcEngine_fns).flatten` (`<= std3`). -/
theorem sfBudSccCovers_b :
    let l1b := lkSfAccHookMod.fns.map Fn.name; let l2 := lkSfTcEngine_fns.map Fn.name
    let l3a := lkSfIndLayerMod.fns.map Fn.name; let l3b := lkSfAdLayerMod.fns.map Fn.name
    sfCheckSccOnce ((sccOrder lkSfTcEngine_fns).flatten.map Fn.name) l2 = true ∧
    sfCheckDisj5 l1b l2 l3a l3b (l2 ++ l3a ++ l3b) (l3a ++ l3b) = true :=
  ⟨by t_kernel_rfl, by t_kernel_rfl⟩

end

#assert_std3 sfBytesLt
#assert_std3 sfStrLt
#assert_std3 SfStrTree
#assert_std3 SfStrTree.mem
#assert_std3 sfLiveTree
#assert_std3 sfL2Tree
#assert_std3 sfCheckSccOnce
#assert_std3 sfCheckDisj5
#assert_std3 sfBudSccCovers_b

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcBudgetStepSoundScc
