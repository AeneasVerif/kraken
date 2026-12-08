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
  | some (.zextVar m n idx) => if Nat.beq m 32 && Nat.beq n 64 then some idx else none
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
  match defs.find? x with
  | some (.addImm64 p c) =>
    match defs.find? p with
    | some (.addrSum b i sh d) =>
      if cse || Nat.beq sh 0 then some (.addrSum b i sh (d + c))
      else some (.addImm64 p c)
    | _ => some (.addImm64 p c)
  | df => df

/-- Lookup a non-scratch canonical `.gprZ` register holding `.var x`. -/
def findGprZFor (I : Isa) (R : List (SymArg × RegLoc I.Reg I.VReg I.Cond)) (x : Nat) :
    Option I.Reg :=
  R.findSome? fun (sa', rl) =>
    match rl with
    | .gprZ r => if !(I.frame.scratch.contains r) && symArgEq sa' (.var x) then some r else none
    | _ => none

/-- Resolve `a : Arg VNat i64` to `(baseReg, idxReg, scale, disp)` when `a` is an `addrSum`
whose index operand is a `.zextVar 32 64` variable. -/
def tryAddrZext (I : Isa) (st : SymState I) {α : Type} (a : Arg VNat i64)
    (k : I.Reg → I.Reg → AddrScale → Int64 → Option α) : Option α :=
  match a with
  | .imm _ => none
  | .var x =>
    match addrDefOf I.gpr.addrCse st.defs x with
    | some (.addrSum base idx sh d) =>
      match zextAddrSumVar? st.defs base idx sh with
      | some (rbVar, ridxVar, _) =>
        (AddrScale.ofShift? sh).bind fun sc =>
          (findGprFor I true st.regs (.var rbVar)).bind fun rb =>
            (if I.addrZextGprZOnly then findGprZFor I st.regs ridxVar
             else findGprFor I true st.regs (.var ridxVar)).bind fun ri =>
              k rb ri sc (Int64.ofBitVec d)
      | none => none
    | _ => none

/-- Match `v` as `((zext 32 64 idx) <<< sh) + d`, returning `(idx, sh, d)`. -/
def zextScalePart? (defs : Trie DefFact) (v : Nat) : Option (Nat × Nat × BitVec 64) :=
  match defs.find? v with
  | some (.zextVar m n idx) => if Nat.beq m 32 && Nat.beq n 64 then some (idx, 0, 0#64) else none
  | some (.addImm64 z d) => (asZext32? defs z).map fun idx => (idx, 0, d)
  | some (.scaleOff z sh d) => (asZext32? defs z).map fun idx => (idx, sh, d)
  | _ => none

/-- Extract `(base, disp)` from `v`, unwrapping `.addImm64`. -/
def baseDispPart (defs : Trie DefFact) (v : Nat) : Nat × BitVec 64 :=
  match defs.find? v with
  | some (.addImm64 b d) => (b, d)
  | _ => (v, 0#64)

/-- Helper for `x + cc` (`cc` signed 64-bit disp) when `x` is a `.zextVar 32 64` address tree. -/
def extractLeaZextImm (defs : Trie DefFact) (x : Nat) (cc : BitVec 64) :
    Option (Option Nat × Nat × Nat × Int64) :=
  match addrDefOf true defs x with
  | some (.addrSum b i sh d) =>
    (zextAddrSumVar? defs b i sh).map fun (rb, ridx, _) =>
      (some rb, ridx, sh, Int64.ofBitVec (d + cc))
  | _ =>
    match zextScalePart? defs x with
    | some (idx, sh, d) =>
      if Nat.blt 0 sh then some (none, idx, sh, Int64.ofBitVec (d + cc)) else none
    | none => none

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
def rmwVarVar? : {sig ts : List Ty} → OpCode sig ts → Tup (Arg VNat) sig →
    Option (RmwOp × Nat × Nat)
  | _, _, .add (.bits _), (.var x, .var y, ()) => some (.add, x, y)
  | _, _, .sub (.bits _), (.var x, .var y, ()) => some (.sub, x, y)
  | _, _, .and (.bits _), (.var x, .var y, ()) => some (.and, x, y)
  | _, _, .or (.bits _), (.var x, .var y, ()) => some (.or, x, y)
  | _, _, .xor (.bits _), (.var x, .var y, ()) => some (.xor, x, y)
  | _, _, _, _ => none

/-- `t` as `(src, sh, k)` with `t = sh.eval src k` at width `w`. -/
def asShiftOf? (defs : Trie DefFact) (w t : Nat) : Option (Nat × AluShift × Nat) :=
  match defs.find? t with
  | some (.scaleOff x k d) => if Nat.beq w 64 && d == 0#64 then some (x, .lsl, k) else none
  | some (.shlVarImm w' x k) => if Nat.beq w' w then some (x, .lsl, k) else none
  | some (.shiftVarImm w' sh x k) => if Nat.beq w' w then some (x, sh, k) else none
  | _ => none

/-- Lower `rd := a op t` where `t` is an immediate shift of a GPR-resident `src` via
`I.gpr.shiftAlu` (`rd := a op (src sh k)`). -/
def shiftAluGo (I : Isa) (st : SymState I) (w : Nat) (op : RmwOp) (rd : I.Reg) (a t : Nat) :
    Option (List I.Directive × FlagMask × Bool) :=
  (asShiftOf? st.defs w t).bind fun (src, sh, k) =>
    (findGprFor I true st.regs (.var a)).bind fun ra =>
      (findGprFor I true st.regs (.var src)).bind fun rs =>
        (I.gpr.shiftAlu w (op.toOpCode w) ra rs sh k rd).map fun (c, cl) =>
          (c, cl, Nat.beq w 32 && I.gpr.zeroUpper32ShiftAlu)

/-- `shiftAluGo` on `a op t`, or on `t op a` for commutative `op`. -/
def tryShiftAlu (I : Isa) (st : SymState I) {sig ts : List Ty} (w : Nat) (code : OpCode sig ts)
    (args : Tup (Arg VNat) sig) (rd : I.Reg) : Option (List I.Directive × FlagMask × Bool) :=
  (rmwVarVar? code args).bind fun (op, x, y) =>
    shiftAluGo I st w op rd x y <|> if op.isComm then shiftAluGo I st w op rd y x else none

/-! ## Shifted-Register Compare Fusion (`GprIsa.shiftCmp`) -/

/-- Lower `x <co> y` via `I.gpr.shiftCmp` when `y` is a shift of `src` (`lhsShift = false`)
or `x` is a shift of `src` (`lhsShift = true`), returning `(code, clob, lhsShift)`. -/
def shiftCmpGo (I : Isa) (st : SymState I) (co : CmpOp) (w x y : Nat)
    (pd : PDst I.Reg I.VReg I.Cond .bool) :
    Option (List I.Directive × FlagMask × Bool) :=
  let run (lhsShift : Bool) (a t : Nat) : Option (List I.Directive × FlagMask × Bool) :=
    (asShiftOf? st.defs w t).bind fun (src, sh, k) =>
      (findGprFor I true st.regs (.var a)).bind fun ra =>
        (findGprFor I true st.regs (.var src)).bind fun rs =>
          let (r0, r1) := if lhsShift then (rs, ra) else (ra, rs)
          (I.gpr.shiftCmp co w r0 r1 sh k lhsShift pd).map fun (d, cl) => (d, cl, lhsShift)
  run false x y <|> run true y x

/-- `true` when `x` is a scaled (`sh ≠ 0`) `addrSum`. -/
def isScaledAddrSum (defs : Trie DefFact) (x : Nat) : Bool :=
  match defs.find? x with
  | some (.addrSum _ _ sh _) => !Nat.beq sh 0
  | _ => false

/-- Return `some x` when `code, args` is `x ± c` (`GprIsa.addrCse`). -/
def addrCseVar? : {sig rs : List Ty} → OpCode sig rs → Tup (Arg VNat) sig → Option Nat
  | _, _, .add (.bits _), (.var x, .imm _, ()) => some x
  | _, _, .add (.bits _), (.imm _, .var x, ()) => some x
  | _, _, .sub (.bits _), (.var x, .imm _, ()) => some x
  | _, _, _, _ => none

/-- `x ± c` over a scaled `addrSum` `x` (see `GprIsa.addrCse`). -/
def addrCseHit (defs : Trie DefFact) :
    {sig rs : List Ty} → OpCode sig rs → Tup (Arg VNat) sig → Bool
  | _, _, code, args => match addrCseVar? code args with
    | some x => isScaledAddrSum defs x
    | none => false

/-- Lookup a non-scratch canonical `.gprZ` register holding `.var x`. -/
def tryGprZ (I : Isa) (R : List (SymArg × RegLoc I.Reg I.VReg I.Cond)) {α : Type}
    (x : Nat) (k : I.Reg → Option α) : Option α :=
  R.findSome? fun (sa', rl) =>
    match rl with
    | .gprZ r => if !(I.frame.scratch.contains r) && symArgEq sa' (.var x) then k r else none
    | _ => none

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
  match defs.find? t with
  | some (.shlVarImm w' x shl) => if Nat.beq w' w then some (x, shl) else none
  | some (.scaleOff x shl disp) =>
    if Nat.beq w 64 && disp == 0#64 && Nat.blt shl 64 then some (x, shl) else none
  | _ => none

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
    match st.defs.find? invT with
    | some (.binVarImm w' .xor u c64) =>
      if (Nat.beq w 32 || Nat.beq w 64) && Nat.beq w' w && c64.setWidth w == ~~~0#w then
        let (src, sh, k) := (asShiftOf? st.defs w u).getD (u, .lsl, 0)
        if !Nat.blt k w then none
        else
          (findGprFor I true st.regs (.var a)).bind fun ra =>
            (findGprFor I true st.regs (.var src)).bind fun rb =>
              (invFn w (op.toOpCode w) ra rb sh k rd).map fun (c, cl) =>
                (c, cl, Nat.beq w 32 && I.gpr.zeroUpper32ShiftInvAlu)
      else none
    | _ => none

/-- `shiftInvAluGo` on `a <op> invT`, or `invT <op> a` for commutative `op`. -/
def tryShiftInvAlu (I : Isa) (st : SymState I) {sig ts : List Ty} (w : Nat)
    (code : OpCode sig ts) (args : Tup (Arg VNat) sig) (rd : I.Reg) :
    Option (List I.Directive × FlagMask × Bool) :=
  (rmwVarVar? code args).bind fun (op, x, y) =>
    shiftInvAluGo I st w op rd x y <|>
      if op.isComm then shiftInvAluGo I st w op rd y x else none

/-- Lower 1-bit `select (.bits sw) (testBit x (1 <<< lsb)) (-1) 0` / `0 (-1)` to `SBFX #lsb, #1`. -/
def trySelectBitMaskSbfx (I : Isa) (st : SymState I) {sig ts : List Ty}
    (code : OpCode sig ts) (args : Tup (Arg VNat) sig)
    (dsts : Tup (PDst I.Reg I.VReg I.Cond) ts) :
    Option (List I.Directive × FlagMask × Bool × List (I.Reg × BitVec 64)) :=
  match I.gpr.bitfield?, sig, ts, code, args, dsts with
  | some bfFn, _, _, .select (.bits sw), (.var b, .imm ca, .imm cb, ()), (.gpr rd, ()) =>
    if !(Nat.beq sw 32 || Nat.beq sw 64) then none
    else if st.regs.any (fun (sa, _) => symArgEq sa (.var b)) then none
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
                          (bfFn .sbfx 64 rg (sh + lsb) 1 rd).map fun (c, cl) => (c, cl, false, [])
                      else none
                    | _ => none
                  else none
                | _ => none
              else none
            fold64 <|>
              (findGprFor I true st.regs (.var x)).bind fun rx =>
                (bfFn .sbfx sw rx lsb 1 rd).map fun (c, cl) => (c, cl, z32, [])
        | _ => none
  | _, _, _, _, _, _ => none

/-- Shifted `TST` on `u &&& v` where `v` is shifted (`lhsShift = false`: `u` first). -/
def shiftTestRun (I : Isa) (st : SymState I) (isNe : Bool) (w : Nat)
    (pd : PDst I.Reg I.VReg I.Cond .bool) (lhsShift : Bool) (u v : Nat) :
    Option (List I.Directive × FlagMask × Bool) :=
  I.gpr.shiftTest?.bind fun fn =>
    (asShiftOf? st.defs w v).bind fun (src, sh, k) =>
      (findGprFor I true st.regs (.var u)).bind fun ru =>
        (findGprFor I true st.regs (.var src)).bind fun rs =>
          let r0 := if lhsShift then rs else ru
          let r1 := if lhsShift then ru else rs
          (fn isNe w r0 r1 sh k lhsShift pd).map fun (c, cl) => (c, cl, I.gpr.zeroExtBoolCmp)

/-- Shifted `TST` fusion for `t == 0` / `t != 0` where `t = x &&& y`. -/
def tryShiftTestCmp (I : Isa) (st : SymState I) (effCo : CmpOp) (w t : Nat)
    (pd : PDst I.Reg I.VReg I.Cond .bool) : Option (List I.Directive × FlagMask × Bool) :=
  if !(effCo == .eq || effCo == .ne) then none
  else match st.defs.find? t with
    | some (.andVarVar w' x y) =>
      if !Nat.beq w' w then none
      else
        shiftTestRun I st (effCo == .ne) w pd false x y <|>
          shiftTestRun I st (effCo == .ne) w pd true y x
    | _ => none

/-- Shifted `CMN` on `u + v` where `v` is shifted (`lhsShift = false`: `u` first). -/
def cmnSumShRun (I : Isa) (st : SymState I) (effCo : CmpOp) (w : Nat)
    (pd : PDst I.Reg I.VReg I.Cond .bool) (lhsShift : Bool) (u v : Nat) :
    Option (List I.Directive × FlagMask × Bool) :=
  I.gpr.shiftCmnZero?.bind fun fn =>
    (asShiftOf? st.defs w v).bind fun (src, sh, k) =>
      (findGprFor I true st.regs (.var u)).bind fun ru =>
        (findGprFor I true st.regs (.var src)).bind fun rs =>
          let r0 := if lhsShift then rs else ru
          let r1 := if lhsShift then ru else rs
          (fn effCo w r0 r1 sh k lhsShift pd).map fun (c, cl) => (c, cl, I.gpr.zeroExtBoolCmp)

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
      (fn effCo w rx cImm pd).map fun (c, cl) => (c, cl, I.gpr.zeroExtBoolCmp)

/-- `CMN` sum-against-zero fusion for `t <effCo> 0`. -/
def tryCmnZeroCmp (I : Isa) (st : SymState I) (effCo : CmpOp) (w t : Nat)
    (pd : PDst I.Reg I.VReg I.Cond .bool) : Option (List I.Directive × FlagMask × Bool) :=
  match st.defs.find? t with
  | some (.binVarVar w' .add x y) =>
    if Nat.beq w' w then cmnSumVarGo I st effCo w x y 0 pd else none
  | some (.addrSum x y sh d) =>
    if Nat.beq w 64 && d == 0#64 then cmnSumVarGo I st effCo w x y sh pd else none
  | some (.binVarImm w' .add x c64) =>
    if Nat.beq w' w then cmnImmGo I st effCo w x (c64.setWidth w) pd else none
  | some (.addImm64 x c64) =>
    if Nat.beq w 64 then cmnImmGo I st effCo w x (c64.setWidth w) pd else none
  | _ => none

/-- `CMN` negated-operand `eq`/`ne` on `other` vs `negV = -(src <sh> #k)`. -/
def cmnNegRun (I : Isa) (st : SymState I) (co : CmpOp) (w : Nat)
    (pd : PDst I.Reg I.VReg I.Cond .bool) (lhsNeg : Bool) (other negV : Nat) :
    Option (List I.Directive × FlagMask × Bool) :=
  if !(co == .eq || co == .ne) then none
  else
    I.gpr.shiftCmnNegEqNe?.bind fun fn =>
      match st.defs.find? negV with
      | some (.negVar w' u) =>
        if !Nat.beq w' w then none
        else
          let p := (asShiftOf? st.defs w u).getD (u, .lsl, 0)
          if !Nat.blt p.2.2 w then none
          else
            (findGprFor I true st.regs (.var other)).bind fun ro =>
              (findGprFor I true st.regs (.var p.1)).bind fun rs =>
                let r0 := if lhsNeg then rs else ro
                let r1 := if lhsNeg then ro else rs
                (fn co w r0 r1 p.2.1 p.2.2 lhsNeg pd).map fun (c, cl) =>
                  (c, cl, I.gpr.zeroExtBoolCmp)
      | _ => none

/-- Lower shifted `TST` (`(x &&& (y <sh> #k)) ==/!= 0`), shifted/immediate `CMN` sum-against-zero
(`(x + y) <co> 0`, `(x + c) <co> 0`), and `CMN` negated equality (`x ==/!= -(y <sh> #k)`). -/
def tryExtFuseCmp (I : Isa) (st : SymState I) (co : CmpOp) (w : Nat)
    (a b : Arg VNat (.bits w)) (pd : PDst I.Reg I.VReg I.Cond .bool) :
    Option (List I.Directive × FlagMask × Bool) :=
  if !(Nat.beq w 32 || Nat.beq w 64) then none
  else match a, b with
    | .var t, .imm c =>
      if c == 0#w then tryShiftTestCmp I st co w t pd <|> tryCmnZeroCmp I st co w t pd else none
    | .imm c, .var t =>
      if c == 0#w then
        tryShiftTestCmp I st co.swap w t pd <|> tryCmnZeroCmp I st co.swap w t pd
      else none
    | .var x, .var y =>
      cmnNegRun I st co w pd false x y <|> cmnNegRun I st co w pd true y x
    | _, _ => none

/-- Match `.cmp co (.bits w) .bool _` and check if `shiftCmpGo` or `tryExtFuseCmp` fuses it. -/
def tryShiftCmpFuse (I : Isa) (st : SymState I) {sig ts : List Ty} (code : OpCode sig ts)
    (args : Tup (Arg VNat) sig) (dsts : Tup (PDst I.Reg I.VReg I.Cond) ts) :
    Option (List I.Directive × FlagMask × Bool) :=
  match sig, ts, code, args, dsts with
  | _, _, .cmp co (.bits w) .bool _, (a, b, ()), (pd, ()) =>
    if !Nat.ble w 64 then none
    else
      (match a, b with
       | .var x, .var y => shiftCmpGo I st co w x y pd
       | _, _ => none) <|>
      tryExtFuseCmp I st co w a b pd
  | _, _, _, _, _ => none

end Rega
end LeanQbe.T
