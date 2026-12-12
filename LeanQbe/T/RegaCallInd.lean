/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.RegaShuffle

/-!
# Shared ABI Helpers, Symbolic Address Loading, and Indirect Call Lowering (`RegaCallInd`)

Factored out of `LeanQbe.T.Rega` to keep `Rega.lean` comfortably below 2,500 LOC while sharing
symbol-address lowering (`lowerSymAddr`, `lowerRoAddr`, `lowerFnAddr`) and register-indirect call
lowering (`lowerCallIndStep`) cleanly across `Rega` and `RegaFlat`.
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T
namespace Rega

/-! ## ABI Helpers -/

def abiTargets (I : Isa) :
    {ts : List Ty} → Tup (Arg VNat) ts → Tup (AbiReg I.Reg I.VReg) ts →
    Option (List (SymArg × I.Loc))
  | [], (), () => some []
  | t :: _, (a, as), (loc, locs) =>
    match toSymArg I t a, abiTargets I as locs with
    | some sa, some rest =>
      some ((sa, match loc with | .gpr r => .gpr r | .vec v => .vec v) :: rest)
    | _, _ => none

def hasVarGpr (I : Isa) (R : List (SymArg × RegLoc I.Reg I.VReg I.Cond))
    (x : Nat) (rd : I.Reg) : Bool :=
  R.any fun (sa, rl) => symArgEq sa (.var x) && regLocMatchesGpr rl rd

/-- `true` when `R` and `zeroExt` prove GPR `r` already holds the canonical
(zero-extended ABI) form of `sa`: a `.gprZ r` variable, a zero-extended `.bits 32`
variable in `zeroExt`, or an exact 64-bit immediate. -/
def abiHeld (I : Isa) (R : List (SymArg × RegLoc I.Reg I.VReg I.Cond))
    (zeroExt : List I.Reg) (t : Ty) (r : I.Reg) : SymArg → Bool
  | .var x =>
    (tyEq t (.bits 32) && zeroExt.contains r && hasVarGpr I R x r) ||
    R.any fun (sa', rl) => symArgEq sa' (.var x) && regLocEq rl (.gprZ r)
  | .immBits _ c => R.any fun (sa', rl) => symArgEq sa' (.immBits 64 c) && regLocMatchesGpr rl r
  | .immBool b => R.any fun (sa', rl) =>
    symArgEq sa' (.immBits 64 (if b then 1#64 else 0#64)) && regLocMatchesGpr rl r
  | .immVec _ _ => false

/-- Per-position `canonAbi` skip flags of ABI targets `args`/`locs` against
post-shuffle `R` and `zeroExt`. -/
def abiSkips (I : Isa) (R : List (SymArg × RegLoc I.Reg I.VReg I.Cond))
    (zeroExt : List I.Reg) :
    {ts : List Ty} → Tup (Arg VNat) ts → Tup (AbiReg I.Reg I.VReg) ts → List Bool
  | [], (), () => []
  | t :: _, (a, as), (loc, locs) =>
    (match loc, toSymArg I t a with
     | .gpr r, some sa => abiHeld I R zeroExt t r sa
     | _, _ => false) :: abiSkips I R zeroExt as locs

/-- ABI canonicalization code, skipping GPR positions flagged in `sk` (see `abiSkips`). -/
def canonAbiCode (I : Isa) :
    {ts : List Ty} → Tup (AbiReg I.Reg I.VReg) ts → List Bool → List I.Directive
  | [], (), _ => []
  | t :: _, (.gpr r, locs), sk =>
    (if sk.headD false then [] else (I.frame.canonAbi t r).1) ++ canonAbiCode I locs sk.tail
  | _ :: _, (.vec _, locs), sk => canonAbiCode I locs sk.tail

def bindAbiParams (I : Isa) :
    {ts : List Ty} → Tup (AbiReg I.Reg I.VReg) ts → Nat → SymState I → Option (SymState I)
  | [], (), _, st => some st
  | t :: _, (.gpr r, locs), nv, st =>
    if isGprTy I t then
      let zExt := if tyEq t (.bits 32) then r :: killZeroExt [r] st.zeroExt32 else st.zeroExt32
      bindAbiParams I locs (nv + 1)
        { st with regs := (.var nv, .gprZ r) :: st.regs, zeroExt32 := zExt }
    else none
  | t :: _, (.vec v, locs), nv, st => (vecWidth? I t).bind fun w =>
    bindAbiParams I locs (nv + 1)
      { st with regs := (.var nv, .vec v) :: st.regs, vecWidths := st.vecWidths.insert nv w }

def afterCallState (I : Isa) (saved : List I.Reg) (st : SymState I) : SymState I :=
  { st with
    regs := st.regs.filter fun (_, rl) =>
      match rl with | .gpr r | .gprZ r => saved.contains r | _ => false,
    memDefs := .empty,
    zeroExt32 := st.zeroExt32.filter saved.contains,
    flags := none,
    scrConsts := [],
    scrAddr := none }

/-! ## Symbolic Address Materialization (`roAddr` / `fnAddr`) and Indirect Calls (`callInd`) -/

/-- Shared 64-bit symbol-address lowering used by both `lowerRoAddr` and `lowerFnAddr`. -/
def lowerSymAddr (I : Isa) (h : I.Hints) (nv : Nat) (st1 : SymState I)
    (emit? : Option (I.Reg → Sym → List I.Directive)) (sym : Sym) :
    Option (List I.Directive × SymState I) :=
  match emit? with
  | none => none
  | some emit =>
    match h.dest.find? nv with
    | some (.gpr d) =>
      if !(isAllocGpr I h.saved d && isGprTy I i64) then none
      else
        some (emit d sym,
          { st1 with
            regs := (.var nv, .gpr d) :: killRegs I (d :: I.frame.scratch) [] FlagMask.none st1.regs
            zeroExt32 := killZeroExt (d :: I.frame.scratch) st1.zeroExt32
            flags := killFlags I FlagMask.none st1.flags
            scrConsts := []
            scrAddr := none })
    | _ => none

/-- Lower `.roAddr sym` via `I.frame.roAddr?`. -/
def lowerRoAddr (I : Isa) (h : I.Hints) (nv : Nat) (st1 : SymState I) (sym : Sym) :
    Option (List I.Directive × SymState I) :=
  lowerSymAddr I h nv st1 I.frame.roAddr? sym

/-- Lower `.fnAddr sym` via `I.frame.fnAddr?`. -/
def lowerFnAddr (I : Isa) (h : I.Hints) (nv : Nat) (st1 : SymState I) (sym : Sym) :
    Option (List I.Directive × SymState I) :=
  lowerSymAddr I h nv st1 I.frame.fnAddr? sym

/-- Lower the call step of `.callInd fnArg args` via `I.frame.callIndReg?` and `I.frame.callInd?`.
Requires `E.hasCallInd = true` so indirect callers never elide their stack frame. -/
def lowerCallIndStep {as bs : List Ty} (I : Isa) (h : I.Hints) (E : Ext) (nv ip : Nat)
    (st1 : SymState I) (fnArg : Arg VNat i64) (args : Tup (Arg VNat) as) (usesYmm : Bool) :
    Except String (List I.Directive × SymState I) :=
  match I.frame.callIndReg?, I.frame.callInd? with
  | some fnReg, some callFn =>
    if !(E.hasCallInd && I.isLegalTy i64) then .error "callInd: disabled"
    else match I.assignArgs as, I.assignRets bs, toSymArg I i64 fnArg with
      | some argLocs, some retLocs, some fnSa => match abiTargets I args argLocs with
        | none => .error "callInd: imm"
        | some tgts =>
          match shuffle I h.nslots h.saved st1 ((fnSa, .gpr fnReg) :: tgts)
              (h.deadFlags.getD ip false) with
          | none => .error "callInd: shuffle"
          | some (sc, st2) =>
            match bindAbiParams I retLocs nv (afterCallState I h.saved st2) with
            | none => .error "callInd: ret bind"
            | some st4 =>
              .ok (sc ++
                canonAbiCode I argLocs (abiSkips I st2.regs st2.zeroExt32 args argLocs) ++
                I.frame.preCallVzero (usesYmm && abiVecs128Ok as) ++
                callFn fnReg, st4)
      | _, _, _ => .error "callInd: abi"
  | _, _ => .error "callInd: target"

end Rega
end LeanQbe.T
