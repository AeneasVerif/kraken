module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public import LeanQbe.T.Legal
public import LeanQbe.T.Main

/-!
# First-Order `TFlat` Target-Support Check and `Ext` Collector

* `TFlatFn.sig`, `TFlatFn.supportsSource`: signature and target-support helpers over `Flat.TFlatFn`.
* `TFlat.extAux`, `TBlocks.extAux`, `TFlat.ext`: direct `TFlat` extraction of `Rega.Ext`
  (callee signatures and exit symbols, pruning dead `.jnz (.imm b)` arms) matching `Fn.ext`.
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T

/-- Signature entry `(name, as, rs)` matching `Fn.sig`. -/
def TFlatFn.sig (f : TFlatFn) : SigEntry :=
  (f.name, f.as, f.rs)

/-- Direct target-support check on a `TFlatFn`, matching `f.toFn.body.supportsSource lt`. -/
def TFlatFn.supportsSource (lt : LegalTarget) (f : TFlatFn) : Bool :=
  lt.valid && f.as.all lt.supportsTy && f.rs.all lt.supportsTy && f.body.supportsSource lt

mutual
/-- Direct `TFlat` mirror of `Expr.extAux`, collecting callee signatures, exit symbols, and
`hasStackAlloc` matching `Rega.lowerFlatExpr` traversal (pruning dead `.jnz (.imm b)` arms). -/
def TFlat.extAux {rs : List Ty} :
    TFlat rs → List SigEntry → List Sym → Bool → List SigEntry × List Sym × Bool
  | .let_ _ k, cs, xs, hsa => k.extAux cs xs hsa
  | .roAddr _ k, cs, xs, hsa => k.extAux cs xs hsa
  | .fnAddr _ k, cs, xs, hsa => k.extAux cs xs hsa
  | .load _ _ k, cs, xs, hsa => k.extAux cs xs hsa
  | .store _ _ k, cs, xs, hsa => k.extAux cs xs hsa
  | .call g (as := as) bs _ k _, cs, xs, hsa => k.extAux (addCalleeSig g as bs cs) xs hsa
  | .callTable tbl (as := as) bs _ _ k, cs, xs, hsa =>
    let cs₁ := tbl.targets.foldl (fun acc g => addCalleeSig g as bs acc) cs
    k.extAux cs₁ xs hsa
  | .callInd _ _ _ k, cs, xs, hsa => k.extAux cs xs hsa
  | .stackalloc _ _ _ body k, cs, xs, _ =>
    let (cs₁, xs₁, _) := body.extAux cs xs true
    k.extAux cs₁ xs₁ true
  | .jnz (.imm b) t e, cs, xs, hsa =>
    if b then t.extAux cs xs hsa else e.extAux cs xs hsa
  | .jnz (.var _) t e, cs, xs, hsa =>
    let (cs₁, xs₁, hsa₁) := e.extAux cs xs hsa
    t.extAux cs₁ xs₁ hsa₁
  | .jump _ _, cs, xs, hsa | .ret _, cs, xs, hsa | .hlt, cs, xs, hsa => (cs, xs, hsa)
  | .exit g _, cs, xs, hsa => (cs, addExitSym g xs, hsa)
  | .group bodies k, cs, xs, hsa =>
    let (cs₁, xs₁, hsa₁) := k.extAux cs xs hsa
    bodies.extAux cs₁ xs₁ hsa₁

/-- Mutual helper for `TFlat.extAux` over `TBlocks`. -/
def TBlocks.extAux {rs : List Ty} :
    {sig : List (List Ty)} → TBlocks rs sig →
    List SigEntry → List Sym → Bool → List SigEntry × List Sym × Bool
  | _, .nil, cs, xs, hsa => (cs, xs, hsa)
  | _, .cons b bs, cs, xs, hsa =>
    let (cs₁, xs₁, hsa₁) := b.extAux cs xs hsa
    bs.extAux cs₁ xs₁ hsa₁
end

mutual
/-- Direct `TFlat` mirror of `Expr.hasCallInd`. -/
def TFlat.hasCallInd {rs : List Ty} : TFlat rs → Bool
  | .let_ _ k | .roAddr _ k | .fnAddr _ k | .load _ _ k | .store _ _ k
  | .call _ _ _ k _ | .callTable _ _ _ _ k => k.hasCallInd
  | .callInd _ _ _ _ => true
  | .stackalloc _ _ _ body k => body.hasCallInd || k.hasCallInd
  | .jnz (.imm b) t e => if b then t.hasCallInd else e.hasCallInd
  | .jnz (.var _) t e => e.hasCallInd || t.hasCallInd
  | .jump _ _ | .ret _ | .exit _ _ | .hlt => false
  | .group bodies k => k.hasCallInd || bodies.hasCallInd

/-- Mutual helper for `TFlat.hasCallInd` over `TBlocks`. -/
def TBlocks.hasCallInd {rs : List Ty} : {sig : List (List Ty)} → TBlocks rs sig → Bool
  | _, .nil => false
  | _, .cons b bs => b.hasCallInd || bs.hasCallInd
end

/-- Extract `Rega.Ext` (callee signatures, exit targets, `hasStackAlloc`, `hasCallInd`) directly
from `TFlat`. -/
def TFlat.ext {rs : List Ty} (tf : TFlat rs) : Rega.Ext :=
  let (cs, xs, hsa) := tf.extAux [] [] false
  ⟨cs.reverse, xs.reverse, hsa, tf.hasCallInd⟩

end LeanQbe.T
