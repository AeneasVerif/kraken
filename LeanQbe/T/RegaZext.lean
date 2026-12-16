module

public import LeanQbe.T.RegaDefs

/-!
# `.zext 32 64` Index-Extension & Addressing Helpers (`RegaZext`)

Detects `.zext 32 64` index variables inside `DefFact` address trees (`addrSum`, `scaleOff`,
`addImm64`, `zextVar 32 64`) for `Live.elideAddrTreeDeps` and `Rega` (`tryAddrZext`,
`extractLeaZext64`, `tryLeaArithZext`).
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T
namespace Rega

/-- Match `v` as `.zextVar 32 64 idx`, returning `some idx`. -/
def asZext32? (defs : Trie DefFact) (v : Nat) : Option Nat :=
  match defs.find? v with
  | some df =>
    let n3 : Nat → Nat → Nat → Option Nat := fun _ _ _ => none
    let nb : Nat → Nat → BitVec 64 → Option Nat := fun _ _ _ => none
    DefFact.casesOn (motive := fun _ => Option Nat) df (fun _ _ => none) nb (fun _ _ _ _ => none)
      (fun _ => none) n3 nb (fun _ _ _ _ => none) (fun _ _ _ _ => none) n3
      (fun m n idx => if Nat.beq m 32 && Nat.beq n 64 then some idx else none) n3
      (fun _ _ _ => none) (fun _ _ _ _ => none) n3 (fun _ _ _ _ => none) (fun _ _ => none) n3 nb
      (fun _ _ => none) (fun _ _ => none) (fun _ _ _ _ _ => none)
  | _ => none

/-- If `b + (i <<< sh)` uses a `.zextVar 32 64 idx` operand (checking both operand orders when
`sh = 0`), return `(baseVar, idxVar, zextVar)`. -/
def zextAddrSumVar? (defs : Trie DefFact) (b i sh : Nat) : Option (Nat × Nat × Nat) :=
  match asZext32? defs i with
  | some idx => some (b, idx, i)
  | none =>
    if Nat.beq sh 0 then
      (asZext32? defs b).map fun idx => (i, idx, b)
    else none

/-- Address fact of `x`: its `DefFact`, except that an `addImm64 p c` link over an `addrSum p`
(`GprIsa.addrCse` or `sh = 0` in `recordAddVarImm`) is unfolded back to `addrSum b i sh (d + c)`
when `cse || Nat.beq sh 0`. -/
def addrDefOf (cse : Bool) (defs : Trie DefFact) (x : Nat) : Option DefFact :=
  Option.casesOn (defs.find? x) none fun df =>
    let onAddImm (p : Nat) (c : BitVec 64) : Option DefFact :=
      Option.casesOn (defs.find? p) (some (.addImm64 p c)) fun dfp =>
        let onAddr (b i sh : Nat) (d : BitVec 64) : Option DefFact :=
          if cse || Nat.beq sh 0 then some (.addrSum b i sh (d + c)) else some (.addImm64 p c)
        let n3 : Nat → Nat → Nat → Option DefFact := fun _ _ _ => some (.addImm64 p c)
        let nb : Nat → Nat → BitVec 64 → Option DefFact := fun _ _ _ => some (.addImm64 p c)
        DefFact.casesOn (motive := fun _ => Option DefFact) dfp (fun _ _ => some (.addImm64 p c))
          nb onAddr (fun _ => some (.addImm64 p c)) n3 nb (fun _ _ _ _ => some (.addImm64 p c))
          (fun _ _ _ _ => some (.addImm64 p c)) n3 n3 n3 (fun _ _ _ => some (.addImm64 p c))
          (fun _ _ _ _ => some (.addImm64 p c)) n3 (fun _ _ _ _ => some (.addImm64 p c))
          (fun _ _ => some (.addImm64 p c)) n3 nb (fun _ _ => some (.addImm64 p c))
          (fun _ _ => some (.addImm64 p c)) (fun _ _ _ _ _ => some (.addImm64 p c))
    let n3 : Nat → Nat → Nat → Option DefFact := fun _ _ _ => some df
    let nb : Nat → Nat → BitVec 64 → Option DefFact := fun _ _ _ => some df
    DefFact.casesOn (motive := fun _ => Option DefFact) df onAddImm nb (fun _ _ _ _ => some df)
      (fun _ => some df) n3 nb (fun _ _ _ _ => some df) (fun _ _ _ _ => some df) n3 n3 n3
      (fun _ _ _ => some df) (fun _ _ _ _ => some df) n3 (fun _ _ _ _ => some df)
      (fun _ _ => some df) n3 nb (fun _ _ => some df) (fun _ _ => some df)
      (fun _ _ _ _ _ => some df)

/-- Lookup a non-scratch canonical `.gprZ` register holding `.var x`. -/
def findGprZFor (I : Isa) (R : List (SymArg × RegLoc I.Reg I.VReg I.Cond)) (x : Nat) :
    Option I.Reg :=
  R.findSome? fun p =>
    RegLoc.casesOn p.2 (fun _ => none)
      (fun r => if !(I.frame.scratch.contains r) && symArgEq p.1 (.var x) then some r else none)
      (fun _ => none) (fun _ => none)

/-- Resolve `a : Arg VNat i64` to `(baseReg, idxReg, scale, disp)` when `a` is an `addrSum`
whose index operand is a `.zextVar 32 64` variable. -/
def tryAddrZext (I : Isa) (st : SymState I) {α : Type} (a : Arg VNat i64)
    (k : I.Reg → I.Reg → AddrScale → Int64 → Option α) : Option α :=
  Arg.casesOn a (fun x =>
    Option.casesOn (addrDefOf I.gpr.addrCse st.defs x) none fun df =>
      let onAddr (base idx sh : Nat) (d : BitVec 64) : Option α :=
        Option.casesOn (zextAddrSumVar? st.defs base idx sh) none fun p =>
          (AddrScale.ofShift? sh).bind fun sc =>
            (findGprFor I true st.regs (.var p.1)).bind fun rb =>
              (if I.addrZextGprZOnly then findGprZFor I st.regs p.2.1
               else findGprFor I true st.regs (.var p.2.1)).bind fun ri =>
                k rb ri sc (Int64.ofBitVec d)
      let n3 : Nat → Nat → Nat → Option α := fun _ _ _ => none
      let nb : Nat → Nat → BitVec 64 → Option α := fun _ _ _ => none
      DefFact.casesOn (motive := fun _ => Option α) df (fun _ _ => none) nb onAddr (fun _ => none)
        n3 nb (fun _ _ _ _ => none) (fun _ _ _ _ => none) n3 n3 n3 (fun _ _ _ => none)
        (fun _ _ _ _ => none) n3 (fun _ _ _ _ => none) (fun _ _ => none) n3 nb (fun _ _ => none)
        (fun _ _ => none) (fun _ _ _ _ _ => none))
    (fun _ => none)

/-- Match `v` as `((zext 32 64 idx) <<< sh) + d`, returning `(idx, sh, d)`. -/
def zextScalePart? (defs : Trie DefFact) (v : Nat) : Option (Nat × Nat × BitVec 64) :=
  Option.casesOn (defs.find? v) none fun df =>
    let onZ (m n idx : Nat) : Option (Nat × Nat × BitVec 64) :=
      if Nat.beq m 32 && Nat.beq n 64 then some (idx, 0, 0#64) else none
    let onA (z : Nat) (d : BitVec 64) := (asZext32? defs z).map fun idx => (idx, 0, d)
    let onS (z sh : Nat) (d : BitVec 64) := (asZext32? defs z).map fun idx => (idx, sh, d)
    let n3 : Nat → Nat → Nat → Option (Nat × Nat × BitVec 64) := fun _ _ _ => none
    let nb : Nat → Nat → BitVec 64 → Option (Nat × Nat × BitVec 64) := fun _ _ _ => none
    DefFact.casesOn (motive := fun _ => Option (Nat × Nat × BitVec 64)) df onA onS
      (fun _ _ _ _ => none) (fun _ => none) n3 nb (fun _ _ _ _ => none) (fun _ _ _ _ => none) n3
      onZ n3 (fun _ _ _ => none) (fun _ _ _ _ => none) n3 (fun _ _ _ _ => none) (fun _ _ => none)
      n3 nb (fun _ _ => none) (fun _ _ => none) (fun _ _ _ _ _ => none)

/-- Extract `(base, disp)` from `v`, unwrapping `.addImm64`. -/
def baseDispPart (defs : Trie DefFact) (v : Nat) : Nat × BitVec 64 :=
  Option.casesOn (defs.find? v) (v, 0#64) fun df =>
    let n3 : Nat → Nat → Nat → Nat × BitVec 64 := fun _ _ _ => (v, 0#64)
    let nb : Nat → Nat → BitVec 64 → Nat × BitVec 64 := fun _ _ _ => (v, 0#64)
    DefFact.casesOn (motive := fun _ => Nat × BitVec 64) df (fun b d => (b, d)) nb
      (fun _ _ _ _ => (v, 0#64)) (fun _ => (v, 0#64)) n3 nb (fun _ _ _ _ => (v, 0#64))
      (fun _ _ _ _ => (v, 0#64)) n3 n3 n3 (fun _ _ _ => (v, 0#64)) (fun _ _ _ _ => (v, 0#64)) n3
      (fun _ _ _ _ => (v, 0#64)) (fun _ _ => (v, 0#64)) n3 nb (fun _ _ => (v, 0#64))
      (fun _ _ => (v, 0#64)) (fun _ _ _ _ _ => (v, 0#64))

/-- Helper for `x + cc` (`cc` signed 64-bit disp) when `x` is a `.zextVar 32 64` address tree. -/
def extractLeaZextImm (defs : Trie DefFact) (x : Nat) (cc : BitVec 64) :
    Option (Option Nat × Nat × Nat × Int64) :=
  let fb (_ : Unit) := match zextScalePart? defs x with
    | some (idx, sh, d) =>
      if Nat.blt 0 sh then some (none, idx, sh, Int64.ofBitVec (d + cc)) else none
    | none => none
  Option.casesOn (addrDefOf true defs x) (fb ()) fun df =>
    let onAddr (b i sh : Nat) (d : BitVec 64) :=
      (zextAddrSumVar? defs b i sh).map fun p => (some p.1, p.2.1, sh, Int64.ofBitVec (d + cc))
    let n3 : Nat → Nat → Nat → Option (Option Nat × Nat × Nat × Int64) := fun _ _ _ => fb ()
    let nb : Nat → Nat → BitVec 64 → Option (Option Nat × Nat × Nat × Int64) := fun _ _ _ => fb ()
    DefFact.casesOn (motive := fun _ => Option (Option Nat × Nat × Nat × Int64)) df
      (fun _ _ => fb ()) nb onAddr (fun _ => fb ()) n3 nb (fun _ _ _ _ => fb ())
      (fun _ _ _ _ => fb ()) n3 n3 n3 (fun _ _ _ => fb ()) (fun _ _ _ _ => fb ()) n3
      (fun _ _ _ _ => fb ()) (fun _ _ => fb ()) n3 nb (fun _ _ => fb ()) (fun _ _ => fb ())
      (fun _ _ _ _ _ => fb ())

/-- Extract `(base?, idx, shift, disp)` for 64-bit
`rd := base? + ((zext 32 64 idx) <<< shift) + disp`
from a single `Op` whose operands have `.zextVar 32 64` provenance. -/
def extractLeaZext64 (defs : Trie DefFact) :
    {sig ts : List Ty} → OpCode sig ts → Tup (Arg VNat) sig →
    Option (Option Nat × Nat × Nat × Int64)
  | _, _, .shl (.bits 64), (.var x, .imm k, ()) =>
    let kn := k.toNat
    if !Nat.blt kn 64 then none
    else match zextScalePart? defs x with
      | some (idx, sh, d) =>
        if Nat.blt 0 (sh + kn) && Nat.blt (sh + kn) 64 then
          some (none, idx, sh + kn, Int64.ofBitVec (d <<< kn))
        else none
      | none => none
  | _, _, .add (.bits 64), (.var x, .var y, ()) =>
    (match zextScalePart? defs x with
     | some (idx, sh, d1) =>
       let (rb, d2) := baseDispPart defs y
       some (some rb, idx, sh, Int64.ofBitVec (d1 + d2))
     | none => none) <|>
    (match zextScalePart? defs y with
     | some (idx, sh, d1) =>
       let (rb, d2) := baseDispPart defs x
       some (some rb, idx, sh, Int64.ofBitVec (d1 + d2))
     | none => none)
  | _, _, .add (.bits 64), (.var x, .imm c, ())
  | _, _, .add (.bits 64), (.imm c, .var x, ()) =>
    extractLeaZextImm defs x (c.setWidth 64)
  | _, _, .sub (.bits 64), (.var x, .imm c, ()) =>
    extractLeaZextImm defs x (-(c.setWidth 64))
  | _, _, _, _ => none

/-- Lower 64-bit `rd := base? + ((zext 32 64 idx) <<< shift) + disp` via `I.gpr.leaArithZext`. -/
def tryLeaArithZext (I : Isa) (st : SymState I) {sig ts : List Ty}
    (code : OpCode sig ts) (args : Tup (Arg VNat) sig)
    (dsts : Tup (PDst I.Reg I.VReg I.Cond) ts) :
    Option (List I.Directive × FlagMask × Bool × Option (ScrAddr I.Reg)) :=
  match ts, dsts with
  | [.bits 64], (.gpr rd, ()) =>
    (extractLeaZext64 st.defs code args).bind fun (base?, idx, sh, disp) =>
      let rbOpt? : Option (Option I.Reg) := match base? with
        | some b => (findGprFor I true st.regs (.var b)).map some
        | none => some none
      rbOpt?.bind fun rb? =>
        (findGprFor I true st.regs (.var idx)).bind fun ri =>
          match I.gpr.leaArithZextScr? with
          | some fn => (fn st.scrAddr rb? ri sh disp rd).map fun (c, cl, sa) => (c, cl, false, sa)
          | none => (I.gpr.leaArithZext rb? ri sh disp rd).map fun (c, cl) => (c, cl, false, none)
  | _, _ => none

/-! ## Shifted-Register ALU Fusion (`GprIsa.shiftAlu`) -/

/-- Match `add`/`sub`/`and`/`or`/`xor (.bits _)` over two variables as `(op, x, y)`. -/
def rmwVarVar? {sig ts : List Ty} (code : OpCode sig ts) (args : Tup (Arg VNat) sig) :
    Option (RmwOp × Nat × Nat) :=
  let onBin (op : RmwOp) (t : Ty) : Tup (Arg VNat) [t, t] → Option (RmwOp × Nat × Nat) :=
    Ty.casesOn (motive := fun t => Tup (Arg VNat) [t, t] → Option (RmwOp × Nat × Nat)) t
      (fun _ => none)
      (fun _ p => Arg.casesOn p.1
        (fun x => Arg.casesOn p.2.1 (fun y => some (op, x, y)) (fun _ => none)) (fun _ => none))
      (fun _ _ => none) (fun _ _ _ => none)
  let R := Option (RmwOp × Nat × Nat)
  let u1 (t : Ty) : Tup (Arg VNat) [t] → R := fun _ => none
  let u2 (t : Ty) : Tup (Arg VNat) [t, t] → R := fun _ => none
  let b1 (n : Nat) : Tup (Arg VNat) [.bits n] → R := fun _ => none
  let b2 (n : Nat) : Tup (Arg VNat) [.bits n, .bits n] → R := fun _ => none
  let z2 (m _ : Nat) : Tup (Arg VNat) [.bits m] → R := fun _ => none
  let tb2 (t : Ty) (_ : BitVec 8) : Tup (Arg VNat) [t, t] → R := fun _ => none
  let f3 (n : Nat) : Tup (Arg VNat) [.bits n, .bits n, .bits n] → R := fun _ => none
  let c2 (n : Nat) : Tup (Arg VNat) [.bits n, .bits n, .bool] → R := fun _ => none
  let fi (f : Fmt) (_ : Nat) : Tup (Arg VNat) [.float f] → R := fun _ => none
  let if_ (n : Nat) (_ : Fmt) : Tup (Arg VNat) [.bits n] → R := fun _ => none
  let s2 : Tup (Arg VNat) [v4i32, v4i32] → R := fun _ => none
  @OpCode.casesOn (fun sig _ _ => Tup (Arg VNat) sig → R) _ _ code u1 (onBin .add) (onBin .sub) u2
    u1 (onBin .and) (onBin .or) (onBin .xor) u1 (fun _ _ _ => none) u2 u2 u2 u2 u2 f3 f3 u1 b1 b1
    b1 b1 b1 (fun _ _ _ _ _ => none) (fun _ _ => none) (fun _ _ _ _ => none) z2 z2 z2
    (fun _ _ => none) c2 c2 b2 b2 b2 b2 b2 b2 b2 b2 b2 b2 (fun _ _ _ => none) (fun _ _ _ => none)
    (fun _ _ _ _ => none) (fun _ _ _ => none) u2 tb2 tb2 (fun _ => none) s2 s2 (fun _ _ _ => none)
    u1 (fun _ _ _ => none) (fun _ _ _ _ => none) (fun _ _ _ _ => none) tb2 (fun _ _ _ => none) u2
    u2 u2 u2 (fun _ _ => none) u1 u1 u1 (fun _ _ _ _ _ => none) fi fi if_ if_ (fun _ _ _ => none)
    (fun _ _ _ => none) (fun _ _ => none) u1 args

/-- `t` as `(src, sh, k)` with `t = sh.eval src k` at width `w`. -/
def asShiftOf? (defs : Trie DefFact) (w t : Nat) : Option (Nat × AluShift × Nat) :=
  Option.casesOn (defs.find? t) none fun df =>
    let onSc (x k : Nat) (d : BitVec 64) :=
      if Nat.beq w 64 && d == 0#64 then some (x, AluShift.lsl, k) else none
    let onShl (w' x k : Nat) := if Nat.beq w' w then some (x, AluShift.lsl, k) else none
    let onSh (w' : Nat) (sh : AluShift) (x k : Nat) :=
      if Nat.beq w' w then some (x, sh, k) else none
    let n3 : Nat → Nat → Nat → Option (Nat × AluShift × Nat) := fun _ _ _ => none
    let nb : Nat → Nat → BitVec 64 → Option (Nat × AluShift × Nat) := fun _ _ _ => none
    DefFact.casesOn (motive := fun _ => Option (Nat × AluShift × Nat)) df (fun _ _ => none) onSc
      (fun _ _ _ _ => none) (fun _ => none) n3 nb (fun _ _ _ _ => none) (fun _ _ _ _ => none) n3 n3
      n3 (fun _ _ _ => none) (fun _ _ _ _ => none) onShl onSh (fun _ _ => none) n3 nb
      (fun _ _ => none) (fun _ _ => none) (fun _ _ _ _ _ => none)

/-- Lower `rd := a op t` where `t` is an immediate shift of a GPR-resident `src` via
`I.gpr.shiftAlu` (`rd := a op (src sh k)`). -/
def shiftAluGo (I : Isa) (st : SymState I) (w : Nat) (op : RmwOp) (rd : I.Reg) (a t : Nat) :
    Option (List I.Directive × FlagMask × Bool) :=
  (asShiftOf? st.defs w t).bind fun p =>
    (findGprFor I true st.regs (.var a)).bind fun ra =>
      (findGprFor I true st.regs (.var p.1)).bind fun rs =>
        (I.gpr.shiftAlu w (op.toOpCode w) ra rs p.2.1 p.2.2 rd).map fun q =>
          (q.1, q.2, Nat.beq w 32 && I.gpr.zeroUpper32ShiftAlu)

/-- `shiftAluGo` on `a op t`, or on `t op a` for commutative `op`. -/
def tryShiftAlu (I : Isa) (st : SymState I) {sig ts : List Ty} (w : Nat) (code : OpCode sig ts)
    (args : Tup (Arg VNat) sig) (rd : I.Reg) : Option (List I.Directive × FlagMask × Bool) :=
  (rmwVarVar? code args).bind fun p =>
    shiftAluGo I st w p.1 rd p.2.1 p.2.2 <|>
      if p.1.isComm then shiftAluGo I st w p.1 rd p.2.2 p.2.1 else none

/-! ## Shifted-Register Compare Fusion (`GprIsa.shiftCmp`) -/

/-- Lower `x <co> y` via `I.gpr.shiftCmp` when `y` is a shift of `src` (`lhsShift = false`)
or `x` is a shift of `src` (`lhsShift = true`), returning `(code, clob, lhsShift)`. -/
def shiftCmpGo (I : Isa) (st : SymState I) (co : CmpOp) (w x y : Nat)
    (pd : PDst I.Reg I.VReg I.Cond .bool) :
    Option (List I.Directive × FlagMask × Bool) :=
  let run (lhsShift : Bool) (a t : Nat) : Option (List I.Directive × FlagMask × Bool) :=
    (asShiftOf? st.defs w t).bind fun p =>
      (findGprFor I true st.regs (.var a)).bind fun ra =>
        (findGprFor I true st.regs (.var p.1)).bind fun rs =>
          let r0 := if lhsShift then rs else ra
          let r1 := if lhsShift then ra else rs
          (I.gpr.shiftCmp co w r0 r1 p.2.1 p.2.2 lhsShift pd).map fun q => (q.1, q.2, lhsShift)
  run false x y <|> run true y x

/-- `true` when `x` is a scaled (`sh ≠ 0`) `addrSum`. -/
def isScaledAddrSum (defs : Trie DefFact) (x : Nat) : Bool :=
  Option.casesOn (defs.find? x) false fun df =>
    let n3 : Nat → Nat → Nat → Bool := fun _ _ _ => false
    let nb : Nat → Nat → BitVec 64 → Bool := fun _ _ _ => false
    DefFact.casesOn (motive := fun _ => Bool) df (fun _ _ => false) nb
      (fun _ _ sh _ => !Nat.beq sh 0) (fun _ => false) n3 nb (fun _ _ _ _ => false)
      (fun _ _ _ _ => false) n3 n3 n3 (fun _ _ _ => false) (fun _ _ _ _ => false) n3
      (fun _ _ _ _ => false) (fun _ _ => false) n3 nb (fun _ _ => false) (fun _ _ => false)
      (fun _ _ _ _ _ => false)

/-- Return `some x` when `code, args` is `x ± c` (`GprIsa.addrCse`). -/
def addrCseVar? {sig rs : List Ty} (code : OpCode sig rs) (args : Tup (Arg VNat) sig) :
    Option Nat :=
  let onAdd (t : Ty) : Tup (Arg VNat) [t, t] → Option Nat :=
    Ty.casesOn (motive := fun t => Tup (Arg VNat) [t, t] → Option Nat) t
      (fun _ => none)
      (fun _ p => Arg.casesOn p.1
        (fun x => Arg.casesOn p.2.1 (fun _ => none) (fun _ => some x))
        (fun _ => Arg.casesOn p.2.1 (fun x => some x) (fun _ => none)))
      (fun _ _ => none) (fun _ _ _ => none)
  let onSub (t : Ty) : Tup (Arg VNat) [t, t] → Option Nat :=
    Ty.casesOn (motive := fun t => Tup (Arg VNat) [t, t] → Option Nat) t
      (fun _ => none)
      (fun _ p => Arg.casesOn p.1
        (fun x => Arg.casesOn p.2.1 (fun _ => none) (fun _ => some x)) (fun _ => none))
      (fun _ _ => none) (fun _ _ _ => none)
  let R := Option Nat
  let u1 (t : Ty) : Tup (Arg VNat) [t] → R := fun _ => none
  let u2 (t : Ty) : Tup (Arg VNat) [t, t] → R := fun _ => none
  let b1 (n : Nat) : Tup (Arg VNat) [.bits n] → R := fun _ => none
  let b2 (n : Nat) : Tup (Arg VNat) [.bits n, .bits n] → R := fun _ => none
  let z2 (m _ : Nat) : Tup (Arg VNat) [.bits m] → R := fun _ => none
  let tb2 (t : Ty) (_ : BitVec 8) : Tup (Arg VNat) [t, t] → R := fun _ => none
  let f3 (n : Nat) : Tup (Arg VNat) [.bits n, .bits n, .bits n] → R := fun _ => none
  let c2 (n : Nat) : Tup (Arg VNat) [.bits n, .bits n, .bool] → R := fun _ => none
  let fi (f : Fmt) (_ : Nat) : Tup (Arg VNat) [.float f] → R := fun _ => none
  let if_ (n : Nat) (_ : Fmt) : Tup (Arg VNat) [.bits n] → R := fun _ => none
  let s2 : Tup (Arg VNat) [v4i32, v4i32] → R := fun _ => none
  @OpCode.casesOn (fun sig _ _ => Tup (Arg VNat) sig → R) _ _ code u1 onAdd onSub u2 u1 u2 u2 u2 u1
    (fun _ _ _ => none) u2 u2 u2 u2 u2 f3 f3 u1 b1 b1 b1 b1 b1 (fun _ _ _ _ _ => none)
    (fun _ _ => none) (fun _ _ _ _ => none) z2 z2 z2 (fun _ _ => none) c2 c2 b2 b2 b2 b2 b2 b2 b2
    b2 b2 b2 (fun _ _ _ => none) (fun _ _ _ => none) (fun _ _ _ _ => none) (fun _ _ _ => none) u2
    tb2 tb2 (fun _ => none) s2 s2 (fun _ _ _ => none) u1 (fun _ _ _ => none) (fun _ _ _ _ => none)
    (fun _ _ _ _ => none) tb2 (fun _ _ _ => none) u2 u2 u2 u2 (fun _ _ => none) u1 u1 u1
    (fun _ _ _ _ _ => none) fi fi if_ if_ (fun _ _ _ => none) (fun _ _ _ => none) (fun _ _ => none)
    u1 args

/-- `x ± c` over a scaled `addrSum` `x` (see `GprIsa.addrCse`). -/
def addrCseHit (defs : Trie DefFact) {sig rs : List Ty} (code : OpCode sig rs)
    (args : Tup (Arg VNat) sig) : Bool :=
  Option.casesOn (addrCseVar? code args) false (isScaledAddrSum defs)

/-- Lookup a non-scratch canonical `.gprZ` register holding `.var x`. -/
def tryGprZ (I : Isa) (R : List (SymArg × RegLoc I.Reg I.VReg I.Cond)) {α : Type}
    (x : Nat) (k : I.Reg → Option α) : Option α :=
  R.findSome? fun p =>
    RegLoc.casesOn p.2 (fun _ => none)
      (fun r => if !(I.frame.scratch.contains r) && symArgEq p.1 (.var x) then k r else none)
      (fun _ => none) (fun _ => none)

/-- Widen an `n`-bit variable (in `.gprZ`) or immediate operand to a 32-bit `PArg`. -/
def widenZextArg32 (I : Isa) (R : List (SymArg × RegLoc I.Reg I.VReg I.Cond)) {n : Nat} :
    Arg VNat (.bits n) → Option (PArg I.Reg I.VReg I.Cond (.bits 32))
  | .var x => tryGprZ I R x (fun r => some (.gpr r))
  | .imm c => some (.imm (c.setWidth 32))

/-! ## Unary Bitfield (`UBFX`/`SBFX`/`UBFIZ`), `ORN`, & Shifted `TST`/`CMN` Helpers -/

/-- Contiguous low-bit mask width `1 ≤ k ≤ w` with `mask = ((~~~0#w).setWidth k).setWidth w`. -/
def lowMaskWidth? {w : Nat} (mask : BitVec w) : Option Nat :=
  ((List.range w).map (· + 1)).find? fun k => mask == ((~~~0#w).setWidth k).setWidth w

/-- Single-bit index `k < limit` such that `mask = 1#64 <<< k`. -/
def singleBitIdx? (limit : Nat) (mask : BitVec 64) : Option Nat :=
  (List.range limit).find? fun k => mask == (1#64 <<< k)

/-- Match `t` as a left-shift `x <<< shl` (`shl < w`) at width `w ∈ {32, 64}`. -/
def asShlVar? (defs : Trie DefFact) (w t : Nat) : Option (Nat × Nat) :=
  Option.casesOn (defs.find? t) none fun df =>
    let onShl (w' x shl : Nat) := if Nat.beq w' w then some (x, shl) else none
    let onSc (x shl : Nat) (disp : BitVec 64) :=
      if Nat.beq w 64 && disp == 0#64 && Nat.blt shl 64 then some (x, shl) else none
    let n3 : Nat → Nat → Nat → Option (Nat × Nat) := fun _ _ _ => none
    let nb : Nat → Nat → BitVec 64 → Option (Nat × Nat) := fun _ _ _ => none
    DefFact.casesOn (motive := fun _ => Option (Nat × Nat)) df (fun _ _ => none) onSc
      (fun _ _ _ _ => none) (fun _ => none) n3 nb (fun _ _ _ _ => none) (fun _ _ _ _ => none) n3 n3
      n3 (fun _ _ _ => none) (fun _ _ _ _ => none) onShl (fun _ _ _ _ => none) (fun _ _ => none) n3
      nb (fun _ _ => none) (fun _ _ => none) (fun _ _ _ _ _ => none)

/-- Lower `(x >>> lsb) &&& mask` (`UBFX`), `(x <<< shl) >>>a ashr` / `sext (trunc (x >>> lsb))`
(`SBFX`), and `(x &&& mask) <<< lsb` (`UBFIZ`) via `I.gpr.bitfield?`. -/
def tryBitfieldArith (I : Isa) (st : SymState I) {sig : List Ty} (w : Nat)
    (code : OpCode sig [.bits w]) (args : Tup (Arg VNat) sig) (rd : I.Reg) :
    Option (List I.Directive × FlagMask × Bool) :=
  I.gpr.bitfield?.bind fun bfFn =>
    if !(Nat.beq w 32 || Nat.beq w 64) then none
    else
      let z32 := Nat.beq w 32 && I.gpr.zeroUpper32Bitfield
      let ubfxGo (t : Nat) (mask : BitVec w) :=
        match st.defs.find? t with
        | some (.shiftVarImm w' .lsr x lsb) =>
          if Nat.beq w' w && Nat.blt lsb w then
            (lowMaskWidth? mask).bind fun mw =>
              (findGprFor I true st.regs (.var x)).bind fun rx =>
                (bfFn .ubfx w rx lsb (min mw (w - lsb)) rd).map fun (c, cl) => (c, cl, z32)
          else none
        | _ => none
      let fn : Tup (Arg VNat) sig → Option (List I.Directive × FlagMask × Bool) :=
        match code with
        | .and (.bits _) => fun (a, b, ()) =>
          match a, b with
          | .var t, .imm mask | .imm mask, .var t => ubfxGo t mask
          | _, _ => none
        | .ashr (.bits _) => fun (a, b, ()) =>
          match a, b with
          | .var t, .imm ashrBv =>
            let ashr := ashrBv.toNat
            if !Nat.blt ashr w then none
            else (asShlVar? st.defs w t).bind fun (x, shl) =>
              if Nat.ble shl ashr then
                (findGprFor I true st.regs (.var x)).bind fun rx =>
                  (bfFn .sbfx w rx (ashr - shl) (w - ashr) rd).map fun (c, cl) => (c, cl, z32)
              else none
          | _, _ => none
        | .sext srcW _ => fun (a, ()) =>
          match a with
          | .var t =>
            match st.defs.find? t with
            | some (.truncVar w' srcW' u) =>
              if Nat.beq w' w && Nat.beq srcW' srcW && Nat.blt 0 srcW then
                match st.defs.find? u with
                | some (.shiftVarImm w'' .lsr x lsb) =>
                  if Nat.beq w'' w && Nat.ble (lsb + srcW) w then
                    (findGprFor I true st.regs (.var x)).bind fun rx =>
                      (bfFn .sbfx w rx lsb srcW rd).map fun (c, cl) => (c, cl, z32)
                  else none
                | _ => none
              else none
            | _ => none
          | .imm _ => none
        | .shl (.bits _) => fun (a, b, ()) =>
          match a, b with
          | .var t, .imm lsbBv =>
            let lsb := lsbBv.toNat
            if !Nat.blt lsb w then none
            else match st.defs.find? t with
              | some (.andVarImm w' x mask64) =>
                if Nat.beq w' w then
                  (lowMaskWidth? (mask64.setWidth w)).bind fun mw =>
                    (findGprFor I true st.regs (.var x)).bind fun rx =>
                      (bfFn .ubfiz w rx lsb (min mw (w - lsb)) rd).map fun (c, cl) => (c, cl, z32)
                else none
              | _ => none
          | _, _ => none
        | _ => fun _ => none
      fn args

/-- Lower `a <op> ~~~(b <sh> #k)` via `I.gpr.shiftInvAlu?` (e.g. `ORN`). -/
def shiftInvAluGo (I : Isa) (st : SymState I) (w : Nat) (op : RmwOp) (rd : I.Reg)
    (a invT : Nat) : Option (List I.Directive × FlagMask × Bool) :=
  I.gpr.shiftInvAlu?.bind fun invFn =>
    Option.casesOn (st.defs.find? invT) none fun df =>
      let onBin (w' : Nat) (op' : RmwOp) (u : Nat) (c64 : BitVec 64) :
          Option (List I.Directive × FlagMask × Bool) :=
        RmwOp.casesOn op' none none none none
          (if (Nat.beq w 32 || Nat.beq w 64) && Nat.beq w' w && c64.setWidth w == ~~~0#w then
            let p := (asShiftOf? st.defs w u).getD (u, .lsl, 0)
            if !Nat.blt p.2.2 w then none
            else
              (findGprFor I true st.regs (.var a)).bind fun ra =>
                (findGprFor I true st.regs (.var p.1)).bind fun rb =>
                  (invFn w (op.toOpCode w) ra rb p.2.1 p.2.2 rd).map fun q =>
                    (q.1, q.2, Nat.beq w 32 && I.gpr.zeroUpper32ShiftInvAlu)
          else none)
      let n3 : Nat → Nat → Nat → Option (List I.Directive × FlagMask × Bool) := fun _ _ _ => none
      let nb : Nat → Nat → BitVec 64 → Option (List I.Directive × FlagMask × Bool) :=
        fun _ _ _ => none
      DefFact.casesOn (motive := fun _ => Option (List I.Directive × FlagMask × Bool)) df
        (fun _ _ => none) nb (fun _ _ _ _ => none) (fun _ => none) n3 nb (fun _ _ _ _ => none)
        onBin n3 n3 n3 (fun _ _ _ => none) (fun _ _ _ _ => none) n3 (fun _ _ _ _ => none)
        (fun _ _ => none) n3 nb (fun _ _ => none) (fun _ _ => none) (fun _ _ _ _ _ => none)

/-- `shiftInvAluGo` on `a <op> invT`, or `invT <op> a` for commutative `op`. -/
def tryShiftInvAlu (I : Isa) (st : SymState I) {sig ts : List Ty} (w : Nat)
    (code : OpCode sig ts) (args : Tup (Arg VNat) sig) (rd : I.Reg) :
    Option (List I.Directive × FlagMask × Bool) :=
  (rmwVarVar? code args).bind fun p =>
    shiftInvAluGo I st w p.1 rd p.2.1 p.2.2 <|>
      if p.1.isComm then shiftInvAluGo I st w p.1 rd p.2.2 p.2.1 else none

/-- Lower 1-bit `select (.bits sw) (testBit x (1 <<< lsb)) (-1) 0` / `0 (-1)` to `SBFX #lsb, #1`. -/
def trySelectBitMaskSbfx (I : Isa) (st : SymState I) {sig ts : List Ty}
    (code : OpCode sig ts) (args : Tup (Arg VNat) sig)
    (dsts : Tup (PDst I.Reg I.VReg I.Cond) ts) :
    Option (List I.Directive × FlagMask × Bool × List (I.Reg × BitVec 64)) :=
  Option.casesOn I.gpr.bitfield? none fun bfFn =>
    let onSel (t : Ty) : Tup (Arg VNat) [.bool, t, t] → Tup (PDst I.Reg I.VReg I.Cond) [t] →
        Option (List I.Directive × FlagMask × Bool × List (I.Reg × BitVec 64)) :=
      Ty.casesOn (motive := fun t => Tup (Arg VNat) [.bool, t, t] →
          Tup (PDst I.Reg I.VReg I.Cond) [t] →
          Option (List I.Directive × FlagMask × Bool × List (I.Reg × BitVec 64))) t
        (fun _ _ => none)
        (fun sw pa pd =>
          Arg.casesOn pa.1 (fun b =>
            Arg.casesOn pa.2.1 (fun _ => none) fun ca =>
              Arg.casesOn pa.2.2.1 (fun _ => none) fun cb =>
                PDst.casesOn (motive := fun _ _ =>
                    Option (List I.Directive × FlagMask × Bool × List (I.Reg × BitVec 64)))
                  pd.1
                  (fun rd =>
                    if !(Nat.beq sw 32 || Nat.beq sw 64) then none
                    else if st.regs.any (fun p => symArgEq p.1 (.var b)) then none
                    else
                      let neg1 : BitVec sw := ~~~0#sw
                      let caIsNeg1? : Option Bool :=
                        if ca == neg1 && cb == 0#sw then some true
                        else if ca == 0#sw && cb == neg1 then some false
                        else none
                      caIsNeg1?.bind fun caIsNeg1 =>
                        match st.defs.find? b with
                        | some (.testBitVar neg w x mask) =>
                          if !([8, 16, 32, 64].contains w && caIsNeg1 == neg) then none
                          else (singleBitIdx? (min w sw) mask).bind fun lsb =>
                            let z32 := Nat.beq sw 32 && I.gpr.zeroUpper32Bitfield
                            let fold64 :=
                              if Nat.beq sw 64 && Nat.beq w 32 then
                                match st.defs.find? x with
                                | some (.truncVar m' n' u) =>
                                  if Nat.beq m' 64 && Nat.beq n' 32 then
                                    match st.defs.find? u with
                                    | some (.shiftVarImm w'' .lsr g sh) =>
                                      if Nat.beq w'' 64 && Nat.blt (sh + lsb) 64 then
                                        (findGprFor I true st.regs (.var g)).bind fun rg =>
                                          (bfFn .sbfx 64 rg (sh + lsb) 1 rd).map fun (c, cl) =>
                                            (c, cl, false, [])
                                      else none
                                    | _ => none
                                  else none
                                | _ => none
                              else none
                            fold64 <|>
                              (findGprFor I true st.regs (.var x)).bind fun rx =>
                                (bfFn .sbfx sw rx lsb 1 rd).map fun q => (q.1, q.2, z32, [])
                        | _ => none)
                  (fun _ => none) (fun _ => none))
            (fun _ => none))
        (fun _ _ _ => none) (fun _ _ _ _ => none)
    let R := Option (List I.Directive × FlagMask × Bool × List (I.Reg × BitVec 64))
    let A := Arg VNat
    let D := PDst I.Reg I.VReg I.Cond
    let u1 (t : Ty) : Tup A [t] → Tup D [t] → R := fun _ _ => none
    let u2 (t : Ty) : Tup A [t, t] → Tup D [t] → R := fun _ _ => none
    let b1 (n : Nat) : Tup A [.bits n] → Tup D [.bits n] → R := fun _ _ => none
    let b2 (n : Nat) : Tup A [.bits n, .bits n] → Tup D [.bits n] → R := fun _ _ => none
    let w2 (n : Nat) : Tup A [.bits n, .bits n] → Tup D [.bits n, .bits n] → R :=
      fun _ _ => none
    let z2 (m n : Nat) : Tup A [.bits m] → Tup D [.bits n] → R := fun _ _ => none
    let tb2 (t : Ty) (_ : BitVec 8) : Tup A [t, t] → Tup D [t] → R := fun _ _ => none
    let f3 (n : Nat) : Tup A [.bits n, .bits n, .bits n] → Tup D [.bits n] → R :=
      fun _ _ => none
    let c2 (n : Nat) : Tup A [.bits n, .bits n, .bool] → Tup D [.bits n, .bool] → R :=
      fun _ _ => none
    let fi (f : Fmt) (n : Nat) : Tup A [.float f] → Tup D [.bits n] → R := fun _ _ => none
    let if_ (n : Nat) (f : Fmt) : Tup A [.bits n] → Tup D [.float f] → R := fun _ _ => none
    let s2 : Tup A [v4i32, v4i32] → Tup D [v4i32] → R := fun _ _ => none
    @OpCode.casesOn (fun sig ts _ => Tup A sig → Tup D ts → R) _ _ code u1 u2 u2 u2 u1 u2 u2 u2 u1
      (fun _ _ _ _ => none) u2 u2 u2 u2 u2 f3 f3 u1 b1 b1 b1 b1 b1 (fun _ _ _ _ _ _ => none) onSel
      (fun _ _ _ _ _ => none) z2 z2 z2 (fun _ _ _ => none) c2 c2 w2 w2 b2 b2 b2 b2 b2 b2 b2 b2
      (fun _ _ _ _ => none) (fun _ _ _ _ => none) (fun _ _ _ _ _ => none) (fun _ _ _ _ => none) u2
      tb2 tb2 (fun _ _ => none) s2 s2 (fun _ _ _ _ => none) (fun _ _ _ => none)
      (fun _ _ _ _ => none) (fun _ _ _ _ _ => none) (fun _ _ _ _ _ => none) tb2
      (fun _ _ _ _ => none) u2 u2 u2 u2 (fun _ _ _ => none) u1 u1 u1 (fun _ _ _ _ _ _ => none) fi
      fi if_ if_ (fun _ _ _ _ => none) (fun _ _ _ _ => none) (fun _ _ _ => none) u1 args dsts

/-- Shifted `TST` on `u &&& v` where `v` is shifted (`lhsShift = false`: `u` first). -/
def shiftTestRun (I : Isa) (st : SymState I) (isNe : Bool) (w : Nat)
    (pd : PDst I.Reg I.VReg I.Cond .bool) (lhsShift : Bool) (u v : Nat) :
    Option (List I.Directive × FlagMask × Bool) :=
  I.gpr.shiftTest?.bind fun fn =>
    (asShiftOf? st.defs w v).bind fun p =>
      (findGprFor I true st.regs (.var u)).bind fun ru =>
        (findGprFor I true st.regs (.var p.1)).bind fun rs =>
          let r0 := if lhsShift then rs else ru
          let r1 := if lhsShift then ru else rs
          (fn isNe w r0 r1 p.2.1 p.2.2 lhsShift pd).map fun q => (q.1, q.2, I.gpr.zeroExtBoolCmp)

/-- Shifted `TST` fusion for `t == 0` / `t != 0` where `t = x &&& y`. -/
def tryShiftTestCmp (I : Isa) (st : SymState I) (effCo : CmpOp) (w t : Nat)
    (pd : PDst I.Reg I.VReg I.Cond .bool) : Option (List I.Directive × FlagMask × Bool) :=
  if !(effCo == .eq || effCo == .ne) then none
  else Option.casesOn (st.defs.find? t) none fun df =>
    let onAnd (w' x y : Nat) :=
      if !Nat.beq w' w then none
      else
        shiftTestRun I st (effCo == .ne) w pd false x y <|>
          shiftTestRun I st (effCo == .ne) w pd true y x
    let n3 : Nat → Nat → Nat → Option (List I.Directive × FlagMask × Bool) := fun _ _ _ => none
    let nb : Nat → Nat → BitVec 64 → Option (List I.Directive × FlagMask × Bool) :=
      fun _ _ _ => none
    DefFact.casesOn (motive := fun _ => Option (List I.Directive × FlagMask × Bool)) df
      (fun _ _ => none) nb (fun _ _ _ _ => none) (fun _ => none) onAnd nb (fun _ _ _ _ => none)
      (fun _ _ _ _ => none) n3 n3 n3 (fun _ _ _ => none) (fun _ _ _ _ => none) n3
      (fun _ _ _ _ => none) (fun _ _ => none) n3 nb (fun _ _ => none) (fun _ _ => none)
      (fun _ _ _ _ _ => none)

/-- Shifted `CMN` on `u + v` where `v` is shifted (`lhsShift = false`: `u` first). -/
def cmnSumShRun (I : Isa) (st : SymState I) (effCo : CmpOp) (w : Nat)
    (pd : PDst I.Reg I.VReg I.Cond .bool) (lhsShift : Bool) (u v : Nat) :
    Option (List I.Directive × FlagMask × Bool) :=
  I.gpr.shiftCmnZero?.bind fun fn =>
    (asShiftOf? st.defs w v).bind fun p =>
      (findGprFor I true st.regs (.var u)).bind fun ru =>
        (findGprFor I true st.regs (.var p.1)).bind fun rs =>
          let r0 := if lhsShift then rs else ru
          let r1 := if lhsShift then ru else rs
          (fn effCo w r0 r1 p.2.1 p.2.2 lhsShift pd).map fun q => (q.1, q.2, I.gpr.zeroExtBoolCmp)

/-- `CMN` sum-against-zero on `x + (y <<< sh0)`. -/
def cmnSumVarGo (I : Isa) (st : SymState I) (effCo : CmpOp) (w x y sh0 : Nat)
    (pd : PDst I.Reg I.VReg I.Cond .bool) : Option (List I.Directive × FlagMask × Bool) :=
  if !Nat.beq sh0 0 then
    if !Nat.blt sh0 w then none
    else
      I.gpr.shiftCmnZero?.bind fun fn =>
        (findGprFor I true st.regs (.var x)).bind fun rx =>
          (findGprFor I true st.regs (.var y)).bind fun ry =>
            (fn effCo w rx ry .lsl sh0 false pd).map fun (c, cl) => (c, cl, I.gpr.zeroExtBoolCmp)
  else
    cmnSumShRun I st effCo w pd false x y <|>
      cmnSumShRun I st effCo w pd true y x <|>
      (I.gpr.shiftCmnZero?.bind fun fn =>
        (findGprFor I true st.regs (.var x)).bind fun rx =>
          (findGprFor I true st.regs (.var y)).bind fun ry =>
            (fn effCo w rx ry .lsl 0 false pd).map fun (c, cl) => (c, cl, I.gpr.zeroExtBoolCmp))

/-- Immediate `CMN` sum-against-zero on `x + cImm`. -/
def cmnImmGo (I : Isa) (st : SymState I) (effCo : CmpOp) (w x : Nat) (cImm : BitVec w)
    (pd : PDst I.Reg I.VReg I.Cond .bool) : Option (List I.Directive × FlagMask × Bool) :=
  I.gpr.cmnImmZero?.bind fun fn =>
    (findGprFor I true st.regs (.var x)).bind fun rx =>
      (fn effCo w rx cImm pd).map fun q => (q.1, q.2, I.gpr.zeroExtBoolCmp)

/-- `CMN` sum-against-zero fusion for `t <effCo> 0`. -/
def tryCmnZeroCmp (I : Isa) (st : SymState I) (effCo : CmpOp) (w t : Nat)
    (pd : PDst I.Reg I.VReg I.Cond .bool) : Option (List I.Directive × FlagMask × Bool) :=
  Option.casesOn (st.defs.find? t) none fun df =>
    let onBV (w' : Nat) (op : RmwOp) (x y : Nat) :=
      RmwOp.casesOn op
        (if Nat.beq w' w then cmnSumVarGo I st effCo w x y 0 pd else none)
        none none none none
    let onAS (x y sh : Nat) (d : BitVec 64) :=
      if Nat.beq w 64 && d == 0#64 then cmnSumVarGo I st effCo w x y sh pd else none
    let onBI (w' : Nat) (op : RmwOp) (x : Nat) (c64 : BitVec 64) :=
      RmwOp.casesOn op
        (if Nat.beq w' w then cmnImmGo I st effCo w x (c64.setWidth w) pd else none)
        none none none none
    let onAI (x : Nat) (c64 : BitVec 64) :=
      if Nat.beq w 64 then cmnImmGo I st effCo w x (c64.setWidth w) pd else none
    let n3 : Nat → Nat → Nat → Option (List I.Directive × FlagMask × Bool) := fun _ _ _ => none
    let nb : Nat → Nat → BitVec 64 → Option (List I.Directive × FlagMask × Bool) :=
      fun _ _ _ => none
    DefFact.casesOn (motive := fun _ => Option (List I.Directive × FlagMask × Bool)) df onAI nb
      onAS (fun _ => none) n3 nb onBV onBI n3 n3 n3 (fun _ _ _ => none) (fun _ _ _ _ => none) n3
      (fun _ _ _ _ => none) (fun _ _ => none) n3 nb (fun _ _ => none) (fun _ _ => none)
      (fun _ _ _ _ _ => none)

/-- `CMN` negated-operand `eq`/`ne` on `other` vs `negV = -(src <sh> #k)`. -/
def cmnNegRun (I : Isa) (st : SymState I) (co : CmpOp) (w : Nat)
    (pd : PDst I.Reg I.VReg I.Cond .bool) (lhsNeg : Bool) (other negV : Nat) :
    Option (List I.Directive × FlagMask × Bool) :=
  if !(co == .eq || co == .ne) then none
  else
    I.gpr.shiftCmnNegEqNe?.bind fun fn =>
      Option.casesOn (st.defs.find? negV) none fun df =>
        let onNeg (w' u : Nat) :=
          if !Nat.beq w' w then none
          else
            let p := (asShiftOf? st.defs w u).getD (u, .lsl, 0)
            if !Nat.blt p.2.2 w then none
            else
              (findGprFor I true st.regs (.var other)).bind fun ro =>
                (findGprFor I true st.regs (.var p.1)).bind fun rs =>
                  let r0 := if lhsNeg then rs else ro
                  let r1 := if lhsNeg then ro else rs
                  (fn co w r0 r1 p.2.1 p.2.2 lhsNeg pd).map fun q =>
                    (q.1, q.2, I.gpr.zeroExtBoolCmp)
        let n3 : Nat → Nat → Nat → Option (List I.Directive × FlagMask × Bool) := fun _ _ _ => none
        let nb : Nat → Nat → BitVec 64 → Option (List I.Directive × FlagMask × Bool) :=
          fun _ _ _ => none
        DefFact.casesOn (motive := fun _ => Option (List I.Directive × FlagMask × Bool)) df
          (fun _ _ => none) nb (fun _ _ _ _ => none) (fun _ => none) n3 nb (fun _ _ _ _ => none)
          (fun _ _ _ _ => none) n3 n3 n3 (fun _ _ _ => none) (fun _ _ _ _ => none) n3
          (fun _ _ _ _ => none) onNeg n3 nb (fun _ _ => none) (fun _ _ => none)
          (fun _ _ _ _ _ => none)

/-- Lower shifted `TST` (`(x &&& (y <sh> #k)) ==/!= 0`), shifted/immediate `CMN` sum-against-zero
(`(x + y) <co> 0`, `(x + c) <co> 0`), and `CMN` negated equality (`x ==/!= -(y <sh> #k)`). -/
def tryExtFuseCmp (I : Isa) (st : SymState I) (co : CmpOp) (w : Nat)
    (a b : Arg VNat (.bits w)) (pd : PDst I.Reg I.VReg I.Cond .bool) :
    Option (List I.Directive × FlagMask × Bool) :=
  if !(Nat.beq w 32 || Nat.beq w 64) then none
  else Arg.casesOn a
    (fun x => Arg.casesOn b
      (fun y => cmnNegRun I st co w pd false x y <|> cmnNegRun I st co w pd true y x)
      (fun c => if c == 0#w then tryShiftTestCmp I st co w x pd <|> tryCmnZeroCmp I st co w x pd
                else none))
    (fun c => Arg.casesOn b
      (fun t => if c == 0#w then
                  tryShiftTestCmp I st co.swap w t pd <|> tryCmnZeroCmp I st co.swap w t pd
                else none)
      (fun _ => none))

/-- Match `.cmp co (.bits w) .bool _` and check if `shiftCmpGo` or `tryExtFuseCmp` fuses it. -/
def tryShiftCmpFuse (I : Isa) (st : SymState I) {sig ts : List Ty} (code : OpCode sig ts)
    (args : Tup (Arg VNat) sig) (dsts : Tup (PDst I.Reg I.VReg I.Cond) ts) :
    Option (List I.Directive × FlagMask × Bool) :=
  let onCmp (co : CmpOp) (t m : Ty) (_ : m = t.mask) :
      Tup (Arg VNat) [t, t] → Tup (PDst I.Reg I.VReg I.Cond) [m] →
      Option (List I.Directive × FlagMask × Bool) :=
    Ty.casesOn (motive := fun m => Tup (Arg VNat) [t, t] → Tup (PDst I.Reg I.VReg I.Cond) [m] →
        Option (List I.Directive × FlagMask × Bool)) m
      (Ty.casesOn (motive := fun t => Tup (Arg VNat) [t, t] →
          Tup (PDst I.Reg I.VReg I.Cond) [.bool] → Option (List I.Directive × FlagMask × Bool)) t
        (fun _ _ => none)
        (fun w pa pd =>
          if !Nat.ble w 64 then none
          else
            (Arg.casesOn pa.1
              (fun x => Arg.casesOn pa.2.1 (fun y => shiftCmpGo I st co w x y pd.1) (fun _ => none))
              (fun _ => none)) <|>
            tryExtFuseCmp I st co w pa.1 pa.2.1 pd.1)
        (fun _ _ _ => none) (fun _ _ _ _ => none))
      (fun _ _ _ => none) (fun _ _ _ => none) (fun _ _ _ _ => none)
  let R := Option (List I.Directive × FlagMask × Bool)
  let A := Arg VNat
  let D := PDst I.Reg I.VReg I.Cond
  let u1 (t : Ty) : Tup A [t] → Tup D [t] → R := fun _ _ => none
  let u2 (t : Ty) : Tup A [t, t] → Tup D [t] → R := fun _ _ => none
  let b1 (n : Nat) : Tup A [.bits n] → Tup D [.bits n] → R := fun _ _ => none
  let b2 (n : Nat) : Tup A [.bits n, .bits n] → Tup D [.bits n] → R := fun _ _ => none
  let w2 (n : Nat) : Tup A [.bits n, .bits n] → Tup D [.bits n, .bits n] → R :=
    fun _ _ => none
  let z2 (m n : Nat) : Tup A [.bits m] → Tup D [.bits n] → R := fun _ _ => none
  let tb2 (t : Ty) (_ : BitVec 8) : Tup A [t, t] → Tup D [t] → R := fun _ _ => none
  let f3 (n : Nat) : Tup A [.bits n, .bits n, .bits n] → Tup D [.bits n] → R :=
    fun _ _ => none
  let c2 (n : Nat) : Tup A [.bits n, .bits n, .bool] → Tup D [.bits n, .bool] → R :=
    fun _ _ => none
  let fi (f : Fmt) (n : Nat) : Tup A [.float f] → Tup D [.bits n] → R := fun _ _ => none
  let if_ (n : Nat) (f : Fmt) : Tup A [.bits n] → Tup D [.float f] → R := fun _ _ => none
  let s2 : Tup A [v4i32, v4i32] → Tup D [v4i32] → R := fun _ _ => none
  @OpCode.casesOn (fun sig ts _ => Tup A sig → Tup D ts → R) _ _ code u1 u2 u2 u2 u1 u2 u2 u2 u1
    (fun _ _ _ _ => none) u2 u2 u2 u2 u2 f3 f3 u1 b1 b1 b1 b1 b1 onCmp (fun _ _ _ => none)
    (fun _ _ _ _ _ => none) z2 z2 z2 (fun _ _ _ => none) c2 c2 w2 w2 b2 b2 b2 b2 b2 b2 b2 b2
    (fun _ _ _ _ => none) (fun _ _ _ _ => none) (fun _ _ _ _ _ => none) (fun _ _ _ _ => none) u2
    tb2 tb2 (fun _ _ => none) s2 s2 (fun _ _ _ _ => none) (fun _ _ _ => none) (fun _ _ _ _ => none)
    (fun _ _ _ _ _ => none) (fun _ _ _ _ _ => none) tb2 (fun _ _ _ _ => none) u2 u2 u2 u2
    (fun _ _ _ => none) u1 u1 u1 (fun _ _ _ _ _ _ => none) fi fi if_ if_ (fun _ _ _ _ => none)
    (fun _ _ _ _ => none) (fun _ _ _ => none) u1 args dsts

end Rega
end LeanQbe.T
