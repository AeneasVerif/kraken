module

public import LeanQbe.T.RegaDefs

/-!
# Narrow/Wide Comparison Normalization and Flag-Reuse Matching (`C-P1.3`)

Extracted from `LeanQbe.T.Rega` to keep every file well under `2,500` LOC:
* `cmpIsSignedOrEq` / `cmpIsUnsignedOrEq`: predicates whose `sext`/`zext` constant-roundtrip
  soundness justifies width-crossing compare reuse.
* `reuseCmpPair?`: matches an in-progress scalar `.bits n` compare `(co, a, b)` against an active
  width-`w` `FlagFact` (`lhs`, `rhs`) across:
  - exact width (`w = n`),
  - narrow flag / wide consumer (`0 < w < n` via consumer `sextVar`/`zextVar` in `defs`), and
  - wide flag / narrow consumer (`0 < n < w` via flag `lhs`/`rhs` `sextVar`/`zextVar` in `defs`).
* `cmpZeroFlagCond?`: deferred zero-compare `jnz` flag reuse routed through `reuseCmpPair?`.
-/

set_option autoImplicit false
set_option compiler.extract_closed false

@[expose] public section

namespace LeanQbe.T
namespace Rega

def cmpIsSignedOrEq (co : CmpOp) : Bool :=
  CmpOp.casesOn co true true false false false false true true true true

def cmpIsUnsignedOrEq (co : CmpOp) : Bool :=
  CmpOp.casesOn co true true true true true true false false false false

def reuseWideSide? (defs : Trie DefFact) (w n : Nat) (co' : CmpOp) (x0 : Nat) (cn : BitVec n)
    (side other : SymArg) : Option (CmpOp × SymArg × SymArg) :=
  let R := Option (CmpOp × SymArg × SymArg)
  SymArg.casesOn (motive := fun _ => R) side
    (fun t =>
      SymArg.casesOn (motive := fun _ => R) other (fun _ => none) (fun _ => none)
        (fun w' cw64 =>
          if !Nat.beq w' w then none
          else
            let cw := cw64.setWidth w
            if (Option.casesOn (motive := fun _ => Bool) (defs.find? t) false fun df =>
                let onSext (m w'' x : Nat) : Bool :=
                  Nat.beq m n && Nat.beq w'' w && Nat.beq x0 x &&
                    cmpIsSignedOrEq co' && cw.truncate n == cn &&
                    (cw.truncate n).signExtend w == cw
                let onZext (m w'' x : Nat) : Bool :=
                  Nat.beq m n && Nat.beq w'' w && Nat.beq x0 x &&
                    cmpIsUnsignedOrEq co' && cw.truncate n == cn &&
                    (cw.truncate n).zeroExtend w == cw
                let f2 : Nat → Nat → Bool := fun _ _ => false
                let f3 : Nat → Nat → Nat → Bool := fun _ _ _ => false
                let fb : Nat → Nat → BitVec 64 → Bool := fun _ _ _ => false
                DefFact.casesOn (motive := fun _ => Bool) df
                  (fun _ _ => false) fb (fun _ _ _ _ => false) (fun _ => false)
                  f3 fb (fun _ _ _ _ => false) (fun _ _ _ _ => false) onSext onZext f3
                  (fun _ _ _ => false) (fun _ _ _ _ => false) f3 (fun _ _ _ _ => false)
                  f2 f3 fb f2 (fun _ _ => false) (fun _ _ _ _ _ => false)) = true then
              some (co', .var t, other)
            else none)
        (fun _ _ => none))
    (fun _ => none) (fun _ _ => none) (fun _ _ => none)

def normZeroCmp (o : CmpOp) : CmpOp :=
  CmpOp.casesOn o .eq .ne .ult .eq .ne .uge .slt .sle .sgt .sge

def normCmpZero1 {n : Nat} (o : CmpOp) (c : BitVec n) : CmpOp × BitVec n :=
  if c == 0#n then (normZeroCmp o, 0#n)
  else if c == 1#n && Nat.ble 1 n then
    CmpOp.casesOn o (o, c) (o, c) (.eq, 0#n) (o, c) (o, c) (.ne, 0#n)
      (if Nat.ble 2 n then (.sle, 0#n) else (o, c)) (o, c) (o, c)
      (if Nat.ble 2 n then (.sgt, 0#n) else (o, c))
  else (o, c)

def normCmpExpr (co : CmpOp) (n : Nat) (a b : Arg VNat (.bits n)) :
    CmpOp × Arg VNat (.bits n) × Arg VNat (.bits n) :=
  Arg.casesOn a
    (fun t =>
      Arg.casesOn b (fun _ => (co, a, b)) fun c =>
        let p := normCmpZero1 co c
        (p.1, .var t, .imm p.2))
    (fun c =>
      Arg.casesOn b
        (fun t =>
          let p := normCmpZero1 co.swap c
          if p.2 == 0#n then (p.1, .var t, .imm 0#n) else (co, a, b))
        (fun _ => (co, a, b)))

def reuseCmpPair? (I : Isa) (defs : Trie DefFact) (w : Nat) (lhs rhs : SymArg)
    (n : Nat) (co : CmpOp) (a b : Arg VNat (.bits n)) : Option (CmpOp × SymArg × SymArg) :=
  let np := normCmpExpr co n a b
  let co := np.1; let a := np.2.1; let b := np.2.2
  if Nat.beq w n then
    (toSymArg I (.bits n) a).bind fun sa =>
      (toSymArg I (.bits n) b).map fun sb => (co, sa, sb)
  else if Nat.blt 0 w && Nat.blt w n then
    let ext? (co' : CmpOp) (t : Nat) (c : BitVec n) :=
      let ok := match defs.find? t with
        | some (.sextVar m n' x) =>
          if Nat.beq m w && Nat.beq n' n && cmpIsSignedOrEq co' &&
             (c.truncate w).signExtend n == c then some x else none
        | some (.zextVar m n' x) =>
          if Nat.beq m w && Nat.beq n' n && cmpIsUnsignedOrEq co' &&
             (c.truncate w).zeroExtend n == c then some x else none
        | _ => none
      ok.map fun x => (co', .var x, .immBits w ((c.truncate w).setWidth 64))
    Arg.casesOn a
      (fun t => Arg.casesOn b (fun _ => none) fun c => ext? co t c)
      (fun c => Arg.casesOn b (fun t => ext? co.swap t c) (fun _ => none))
  else if Nat.blt 0 n && Nat.blt n w then
    Arg.casesOn a
      (fun x => Arg.casesOn b (fun _ => none) fun cn =>
        reuseWideSide? defs w n co x cn lhs rhs <|> reuseWideSide? defs w n co x cn rhs lhs)
      (fun cn => Arg.casesOn b
        (fun x =>
          reuseWideSide? defs w n co.swap x cn lhs rhs <|>
            reuseWideSide? defs w n co.swap x cn rhs lhs)
        (fun _ => none))
  else none

def cmpZeroFlagCond? (I : Isa) (defs : Trie DefFact) (fl : Option FlagFact)
    (co : CmpOp) (w y : Nat) : Option I.Cond :=
  Option.casesOn fl none fun ff =>
    FlagFact.casesOn ff fun w' lhs rhs eqNe =>
      (reuseCmpPair? I defs w' lhs rhs w co (.var y) (.imm 0#w)).bind fun p =>
        let coBase := p.1; let sa := p.2.1; let sb := p.2.2
        let coUsed? :=
          if symArgEq sa lhs && symArgEq sb rhs then some coBase
          else if symArgEq sb lhs && symArgEq sa rhs then some coBase.swap
          else none
        coUsed?.bind fun coU =>
          if !eqNe || coU == .eq || coU == .ne then I.gpr.condOfCmp? coU else none

end Rega
end LeanQbe.T
