module

import Kraken.Unique

namespace Kraken.UniqueTests

private structure Cfg where
  n : Nat

private structure SubCfg extends Cfg where
  m : Nat

private structure Box (α : Type) where
  val : α

private structure BitWidth where
  bits : Nat

private def readN (cfg : Cfg := by unique) : Nat := cfg.n
private def unbox {α : Type} (b : Box α := by unique) : α := b.val
private def zeroBits (w : BitWidth := by unique) : BitVec w.bits := 0

#guard
  let : Cfg := ⟨7⟩
  readN == 7

#guard
  let : SubCfg := { n := 9, m := 1 }
  readN == 9

#guard
  let : Box Nat := ⟨42⟩
  let : Box String := ⟨"ok"⟩
  let a : Nat := unbox
  let s : String := unbox
  a == 42 && s == "ok"

example (w : BitWidth) : BitVec w.bits := zeroBits + (0 : BitVec w.bits)

open Lean Meta Kraken.Unique in
#eval show MetaM Unit from do
  let expectError (desc : String) (action : MetaM Expr) (substr : String) : MetaM Unit := do
    let err? ← try discard action; pure none catch e => pure (some (← e.toMessageData.toString))
    match err? with
    | none => throwError "{desc}: expected error containing {repr substr}, but succeeded"
    | some msg =>
      unless msg.contains substr do
        throwError "{desc}: expected error containing {repr substr}, got:\n{msg}"
  expectError "missing" (findUnique (mkConst ``Cfg)) "failed to find a contextual value"
  withLocalDeclD `c1 (mkConst ``Cfg) fun _ =>
  withLocalDeclD `c2 (mkConst ``Cfg) fun _ =>
    expectError "ambiguous direct" (findUnique (mkConst ``Cfg)) "ambiguous contextual value"
  withLocalDeclD `c (mkConst ``Cfg) fun _ =>
  withLocalDeclD `sc (mkConst ``SubCfg) fun _ =>
    expectError "ambiguous extends" (findUnique (mkConst ``Cfg)) "ambiguous contextual value"
  withLocalDeclD `bn (mkApp (mkConst ``Box) (mkConst ``Nat)) fun _ =>
  withLocalDeclD `bs (mkApp (mkConst ``Box) (mkConst ``String)) fun _ => do
    let m ← mkFreshExprMVar (mkSort Level.one)
    expectError "ambiguous poly" (findUnique (mkApp (mkConst ``Box) m)) "ambiguous contextual value"

end Kraken.UniqueTests
