/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public meta import Lean.Elab.Command
public meta import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio.KahnNetDef

/-!
# Build-Time Literal Certificate Elaborator for `ed25519_3bio` (`Ed25519_3Bio.KahnNetElab`)

Emits pure kernel constructor-literal definitions (`ed3PreSched`, `ed3RepSched`, `ed3PostSched`,
`ed3Sk0`, `ed3Sk1`, `ed3Sk2`, `ed3Cert3`) at elaboration time so `KahnNetCert.lean` verifies all
arbitrary-interleaving Kahn invariants in the kernel with ZERO `unsafe` and ZERO extra axioms.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio

public section

syntax (name := emitEd3KahnCertCmd) "emit_ed3_kahn_cert!" : command

end

meta section

open Lean Elab Command

private def natE (n : Nat) : Lean.Expr := mkNatLit n

private def boolE (b : Bool) : Lean.Expr :=
  if b then mkConst ``Bool.true else mkConst ``Bool.false

private def btreeE {α : Type} (ty : Lean.Expr) (f : α → Lean.Expr) : BTree α → Lean.Expr
  | .leaf v => mkAppN (mkConst ``BTree.leaf) #[ty, f v]
  | .node sz l r => mkAppN (mkConst ``BTree.node) #[ty, natE sz, btreeE ty f l, btreeE ty f r]

private def cntE (c : CoreCounts) : Lean.Expr :=
  mkAppN (mkConst ``CoreCounts.mk) #[
    natE c.pu0, natE c.pu1, natE c.pu2, natE c.pu3,
    natE c.po0, natE c.po1, natE c.po2, natE c.po3,
    natE c.es0, natE c.es1, natE c.es2, natE c.es3, natE c.es4,
    natE c.ec0, natE c.ec1, natE c.ec2, natE c.ec3, natE c.ec4]

private def skelOpE (op : SkelOp) : Lean.Expr :=
  match op with
  | .push f idx a => mkAppN (mkConst ``SkelOp.push) #[toExpr f, natE idx, boolE a]
  | .pop f idx => mkAppN (mkConst ``SkelOp.pop) #[toExpr f, natE idx]
  | .evSet b => mkApp (mkConst ``SkelOp.evSet) (toExpr b)
  | .evClr b => mkApp (mkConst ``SkelOp.evClr) (toExpr b)
  | .evWait b => mkApp (mkConst ``SkelOp.evWait) (toExpr b)
  | .halt => mkConst ``SkelOp.halt

@[command_elab emitEd3KahnCertCmd]
public def elabEmitEd3KahnCert : CommandElab := fun _ => do
  let P := ed3PeriodicSkelRaw
  let s0 := P.fullSk 3 0
  let s1 := P.fullSk 3 1
  let s2 := P.fullSk 3 2
  let sk0 := BTree.ofList SkelOp.halt s0
  let sk1 := BTree.ofList SkelOp.halt s1
  let sk2 := BTree.ofList SkelOp.halt s2
  let C := computeSkelCert3WithSk s0 s1 s2 sk0 sk1 sk2 (P.fullSched 3)
  let ns ← getCurrNamespace
  let addPubDef (n : Name) (ty val : Lean.Expr) : CommandElabM Unit :=
    liftCoreM do
      let decl : Declaration := .defnDecl {
        name := ns ++ n
        levelParams := []
        type := ty
        value := val
        hints := .regular (getMaxHeight (← getEnv) val + 1)
        safety := .safe
      }
      withExporting do
        addDecl decl (forceExpose := true)
  let skTy := mkApp (mkConst ``BTree) (mkConst ``SkelOp)
  let tripTy := toTypeExpr (Nat × Nat × Nat)
  let witTy := toTypeExpr (Option (Fin 3 × Nat))
  let lf3 := toTypeExpr (List (Fin 3))
  addPubDef `ed3Sk0 skTy (btreeE (mkConst ``SkelOp) skelOpE sk0)
  addPubDef `ed3Sk1 skTy (btreeE (mkConst ``SkelOp) skelOpE sk1)
  addPubDef `ed3Sk2 skTy (btreeE (mkConst ``SkelOp) skelOpE sk2)
  let cVal := mkAppN (mkConst ``SkelCert3.mk) #[
    btreeE tripTy toExpr C.n0, btreeE tripTy toExpr C.n1, btreeE tripTy toExpr C.n2,
    btreeE tripTy toExpr C.h0, btreeE tripTy toExpr C.h1, btreeE tripTy toExpr C.h2,
    btreeE (mkConst ``CoreCounts) cntE C.c0, btreeE (mkConst ``CoreCounts) cntE C.c1,
    btreeE (mkConst ``CoreCounts) cntE C.c2,
    btreeE witTy toExpr C.w0, btreeE witTy toExpr C.w1, btreeE witTy toExpr C.w2]
  addPubDef `ed3Cert3 (mkConst ``SkelCert3) cVal
  addPubDef `ed3PreSched lf3 (toExpr P.preSched)
  addPubDef `ed3RepSched lf3 (toExpr P.repSched)
  addPubDef `ed3PostSched lf3 (toExpr P.postSched)

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio
