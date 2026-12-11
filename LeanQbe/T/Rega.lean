module

public import LeanQbe.T.RegaDefs
public import LeanQbe.T.RegaLabelClean
public import LeanQbe.T.RegaZero
public import LeanQbe.T.RegaZext
public import LeanQbe.T.RegaCmpReuse
public import LeanQbe.T.RegaRemat
public import LeanQbe.T.RegaW62
public import LeanQbe.T.RegaCcmp
public import LeanQbe.T.RegaShuffle

/-!
# PHOAS-First Checked Register-Allocation Lowering (`Rega`)
Direct structural lowering of `Expr VNat LNat rs` / `Blocks VNat LNat rs sig` (zero
`TFlat`/`denote`) consuming untrusted literal `LeanQbe.T.Trie` `Hints`: bounded `regs`, `O(log N)`
`slots : Trie SlotEntry` with 15-granule overlap clearing, lexical `defs : Trie DefFact` and
`vecWidths : Trie SlotWidth`, sequential `nv` (`h.dest` keyed by `x : Nat`), `entryScopeOk nv`,
read-only flag cache, `PreStep.clearFlags`, `canonAbi` (skipped by `abiSkips`
for canonical `.gprZ`/exact-immediate registers), `loadSext` fusion, `UXTW` `zext 32 64` fusion,
pure `Bool` comparisons, and monotone `nl` label counter.
-/
set_option autoImplicit false
@[expose] public section

namespace LeanQbe.T
namespace Rega

/-! ## ABI Helpers, Lexical Defs, and Operand/Destination Resolution -/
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

def tupDstFlags {I : Isa} : {ts : List Ty} → Tup (PDst I.Reg I.VReg I.Cond) ts → List I.Cond
  | [], () => [] | _ :: _, (.flag c, ds) => c :: tupDstFlags ds | _ :: _, (_, ds) => tupDstFlags ds

def resolveDsts (I : Isa) (h : I.Hints) :
    (ts : List Ty) → Nat → Option (Tup (PDst I.Reg I.VReg I.Cond) ts)
  | [], _ => some ()
  | t :: ts, nv =>
    match h.dest.find? nv, resolveDsts I h ts (nv + 1) with
    | some (.gpr r), some rest =>
      if isAllocGpr I h.saved r && isGprTy I t then some (.gpr r, rest) else none
    | some (.vec v), some rest =>
      if isAllocVec I v && (vecWidth? I t).isSome then some (.vec v, rest) else none
    | some (.flag c), some rest => match t with | .bool => some (.flag c, rest) | _ => none
    | _, _ => none

def bindDsts (I : Isa) :
    {ts : List Ty} → Tup (PDst I.Reg I.VReg I.Cond) ts → Nat →
    List (SymArg × RegLoc I.Reg I.VReg I.Cond) × Trie SlotWidth →
    List (SymArg × RegLoc I.Reg I.VReg I.Cond) × Trie SlotWidth
  | [], (), _, acc => acc
  | t :: _, (d, ds), nv, (regs, vw) =>
    let (rl, vw') := match d with
      | .gpr r => (RegLoc.gpr r, vw)
      | .vec v => (.vec v, match vecWidth? I t with | some w => vw.insert nv w | none => vw)
      | .flag c => (.flag c, vw)
    bindDsts I ds (nv + 1) ((.var nv, rl) :: regs, vw')

def pickPArgs (I : Isa) (st : SymState I) (pref : List I.Cond) {α : Type} :
    {sig : List Ty} → Tup (Arg VNat) sig →
    (Tup (PArg I.Reg I.VReg I.Cond) sig → Option α) → Option α
  | [], (), k => k ()
  | t :: _, (a, as), k =>
    tryArg I st pref t a fun pa => pickPArgs I st pref as fun pas => k (pa, pas)

def hasVarGprZ (I : Isa) (R : List (SymArg × RegLoc I.Reg I.VReg I.Cond))
    (x : Nat) (rd : I.Reg) : Bool :=
  R.any fun (sa, rl) => symArgEq sa (.var x) && regLocEq rl (.gprZ rd)

/-- `true` when an unsigned/equality `w`-bit compare of `.var x` in canonical `.gprZ rd` may be
lowered at width `64` (`GprIsa.widenZextCmp`). -/
def widenZextCmp? (I : Isa) (R : List (SymArg × RegLoc I.Reg I.VReg I.Cond)) (co : CmpOp)
    (w x : Nat) (rd : I.Reg) : Bool :=
  I.gpr.widenZextCmp && Nat.blt w 64 && cmpIsUnsignedOrEq co && hasVarGprZ I R x rd

def testBoolExtra? (I : Isa) (neg : Bool) (cl : FlagMask)
    (pd : PDst I.Reg I.VReg I.Cond .bool) : Option I.Cond :=
  if I.gpr.hasTestFlags && !(cl == FlagMask.none) then
    match pd with | .gpr _ => I.gpr.condOfCmp? (if neg then .ne else .eq) | _ => none
  else none

def cmpMemRes (I : Isa) (st : SymState I) (co : CmpOp) (w : Nat) (lhs rhs : SymArg)
    (pd : PDst I.Reg I.VReg I.Cond .bool) (c : List I.Directive) (cl : FlagMask) :
    List I.Directive × FlagMask × Option FlagFact × Option I.Cond :=
  match I.gpr.cmpMemFlagsOut? co pd with
  | some lf =>
    let fl := some (.cmp w (if lf then lhs else rhs) (if lf then rhs else lhs) false)
    let ex := match pd with
      | .gpr _ => I.gpr.condOfCmp? (if lf then co else co.swap)
      | _ => none
    (c, cl, fl, ex)
  | none => (c, cl, killFlags I cl st.flags, none)

def opProducesZ32 (I : Isa) {sig : List Ty} : {rs : List Ty} → OpCode sig rs →
    Tup (PArg I.Reg I.VReg I.Cond) sig → Tup (PDst I.Reg I.VReg I.Cond) rs → Bool
  | [.bits n], code, pas, dsts =>
    Nat.beq n 32 && match dsts with
    | (.gpr _, ()) =>
      I.gpr.zeroUpper32Op code pas dsts &&
      (usePlainOp I code pas dsts || (I.gpr.opAddrScr?.isNone && I.gpr.opScr?.isNone) ||
        I.gpr.zeroExtOp code pas dsts)
    | _ => false
  | _, _, _, _ => false

/-- Scratch-constant-aware `tryTestMemVar` using `I.gpr.testMemScr?` with fallback. -/
def tryTestMemVarScr (I : Isa) (st : SymState I) (neg : Bool) (n x : Nat)
    (other : Arg VNat (.bits n)) (pd : PDst I.Reg I.VReg I.Cond .bool) :
    Option (List I.Directive × FlagMask × List (I.Reg × BitVec 64)) :=
  let emitMem (m : Nat) (addr : Arg VNat i64) (other' : Arg VNat (.bits m)) :
      Option (List I.Directive × FlagMask × List (I.Reg × BitVec 64)) :=
    tryArg I st [] (.bits m) other' fun pb =>
      (I.gpr.testMemScr?.bind fun fn =>
        tryAddr I st .default addr (fun aa => fn st.scrConsts m neg aa pb pd)) <|>
      ((tryAddr I st .default addr (fun aa => I.gpr.testMem m neg aa pb pd) <|>
        (I.gpr.testMemZextIdx?.bind fun fn =>
          tryAddrZext I st addr (fun rb ri sc d => fn m neg rb ri sc d pb pd))).map
        fun (c, cl) => (c, cl, []))
  let direct := match st.memDefs.find? x with
    | some (.bits m, addr) => if Nat.beq m n then emitMem n addr other else none
    | _ => none
  direct <|>
    match st.defs.find? x with
    | some (.zextVar m n' u) =>
      if Nat.beq n' n && Nat.blt 0 m && Nat.blt m n then
        match st.memDefs.find? u with
        | some (.bits m', addr) =>
          if Nat.beq m' m then emitMem m addr (truncArgBits m other) else none
        | _ => none
      else none
    | some (.sextVar m n' u) =>
      if Nat.beq n' n && Nat.blt 0 m && Nat.blt m n then
        match other with
        | .imm c =>
          if (c.truncate m).zeroExtend n == c then
            match st.memDefs.find? u with
            | some (.bits m', addr) =>
              if Nat.beq m' m then emitMem m addr (.imm (c.truncate m)) else none
            | _ => none
          else none
        | _ => none
      else none
    | _ => none

/-- Scratch-constant-aware `tryTestGprZext` using `I.gpr.testOpScr?` with fallback. -/
def tryTestGprZextScr (I : Isa) (st : SymState I) (neg : Bool) (n x : Nat)
    (other : Arg VNat (.bits n)) (pd : PDst I.Reg I.VReg I.Cond .bool) :
    Option (List I.Directive × FlagMask × List (I.Reg × BitVec 64)) :=
  let emitOp (m : Nat) (pa pb : PArg I.Reg I.VReg I.Cond (.bits m)) :
      Option (List I.Directive × FlagMask × List (I.Reg × BitVec 64)) :=
    (I.gpr.testOpScr?.bind fun fn => fn st.scrConsts m neg pa pb pd) <|>
      (I.gpr.testOp m neg pa pb pd).map fun (c, cl) => (c, cl, [])
  match st.defs.find? x with
  | some (.zextVar m n' u) =>
    if Nat.beq n' n && Nat.blt 0 m && Nat.blt m n && I.supportsTestMem (.bits m) then
      tryArg I st [] (.bits m) (.var u) fun pa =>
        tryArg I st [] (.bits m) (truncArgBits m other) fun pb =>
          emitOp m pa pb
    else none
  | some (.sextVar m n' u) =>
    if Nat.beq n' n && Nat.blt 0 m && Nat.blt m n && I.supportsTestMem (.bits m) then
      match other with
      | .imm c =>
        if (c.truncate m).zeroExtend n == c then
          tryArg I st [] (.bits m) (.var u) fun pa =>
            emitOp m pa (.imm (c.truncate m))
        else none
      | _ => none
    else none
  | _ => none

def tryTestFuse (I : Isa) (st : SymState I) (neg : Bool) (n t : Nat)
    (pd : PDst I.Reg I.VReg I.Cond .bool) :
    Option (List I.Directive × FlagMask × List (I.Reg × BitVec 64)) :=
  let emitOp (pa pb : PArg I.Reg I.VReg I.Cond (.bits n)) :
      Option (List I.Directive × FlagMask × List (I.Reg × BitVec 64)) :=
    (I.gpr.testOpScr?.bind fun fn => fn st.scrConsts n neg pa pb pd) <|>
      (I.gpr.testOp n neg pa pb pd).map fun (c, cl) => (c, cl, [])
  match st.defs.find? t with
  | some (.andVarImm w x c) =>
    if !Nat.beq w n then none
    else
      let ci : Arg VNat (.bits n) := .imm (c.setWidth n)
      tryTestMemVarScr I st neg n x ci pd <|>
        tryTestGprZextScr I st neg n x ci pd <|>
        tryArg I st [] (.bits n) (.var x) fun pa =>
          emitOp pa (.imm (c.setWidth n))
  | some (.andVarVar w x y) =>
    if !Nat.beq w n then none
    else
      tryTestMemVarScr I st neg n x (.var y) pd <|>
        tryTestMemVarScr I st neg n y (.var x) pd <|>
        tryTestGprZextScr I st neg n x (.var y) pd <|>
        tryTestGprZextScr I st neg n y (.var x) pd <|>
        tryArg I st [] (.bits n) (.var x) fun pa =>
          tryArg I st [] (.bits n) (.var y) fun pb =>
            emitOp pa pb
  | _ => none

/-- Scratch-constant-aware compare lowering (using `opScr? scr` when present, else `op`). -/
def cmpOpScr (I : Isa) (scr : List (I.Reg × BitVec 64)) (vh : VariantHint) (co : CmpOp) (w : Nat)
    (pa pb : PArg I.Reg I.VReg I.Cond (.bits w)) (pd : PDst I.Reg I.VReg I.Cond .bool) :
    Option (List I.Directive × FlagMask × List (I.Reg × BitVec 64)) :=
  match I.gpr.opScr? with
  | some fn => fn scr (.cmp co (.bits w)) (pa, pb, ()) (pd, ()) vh
  | none => (I.gpr.op (.cmp co (.bits w)) (pa, pb, ()) (pd, ()) vh).map fun (d, cl) => (d, cl, [])

/-- Lower an unsigned/equality `< 32`-bit compare of `.gprZ` (or range-safe `subZext`)
operands at width `32` (omitting `ubfm #0, #7`/`#15`) when `GprIsa.widenZextCmp` is enabled. -/
def tryWidenZextCmp (I : Isa) (st : SymState I) (vh : VariantHint) (co : CmpOp) (n : Nat)
    (a b : Arg VNat (.bits n)) (pd : PDst I.Reg I.VReg I.Cond .bool) :
    Option (List I.Directive × FlagMask × Option FlagFact × Option I.Cond × Bool ×
      List (I.Reg × BitVec 64)) :=
  if !(I.gpr.widenZextCmp && Nat.blt n 32 && cmpIsUnsignedOrEq co) then none
  else
    let pair? :=
      ((widenZextArg32 I st.regs a).bind fun pa =>
        (widenZextArg32 I st.regs b).map fun pb => (pa, pb)) <|>
      widenSubZextPair I st co n a b
    pair?.bind fun (pa, pb) =>
      (cmpOpScr I st.scrConsts vh co 32 pa pb pd).map fun (d, cl, scr) =>
        let ex := match pd with
          | .gpr _ => (I.gpr.cmpFlagsOut? co 32 pa pb pd).bind fun lf =>
              I.gpr.condOfCmp? (if lf then co else co.swap)
          | _ => none
        (d, cl, killFlags I cl st.flags, ex, zeroExtCmpEff I co 32 pa pb pd, scr)

def tryExtCmp (I : Isa) (st : SymState I) (vh : VariantHint) (co : CmpOp) (n t : Nat)
    (c : BitVec n) (pd : PDst I.Reg I.VReg I.Cond .bool) :
    Option (List I.Directive × FlagMask × Option FlagFact × Option I.Cond × Bool ×
      List (I.Reg × BitVec 64) × Option (ScrAddr I.Reg)) :=
  let run {m : Nat} (x : Nat) (cm : BitVec m) :=
    let memTry := match st.memDefs.find? x with
      | some (.bits m', addr) =>
        if Nat.beq m' m then
          let emit :=
            (I.gpr.cmpMemAddrScr?.bind fun fn =>
              tryAddr I st .default addr
                (fun aa => fn st.scrConsts st.scrAddr co m aa (.imm cm) pd)) <|>
            (I.gpr.cmpMemZextIdxAddrScr?.bind fun fn =>
              tryAddrZext I st addr (fun rb ri sc d =>
                fn st.scrConsts st.scrAddr co m rb ri sc d (.imm cm) pd)) <|>
            ((tryAddr I st .default addr (fun aa => I.gpr.cmpMem co m aa (.imm cm) pd) <|>
              tryAddrZext I st addr (fun rb ri sc d =>
                I.gpr.cmpMemZextIdx co m rb ri sc d (.imm cm) pd)).map fun (c, cl) =>
              (c, cl, [], none))
          emit.map fun (d, cl, scr, sa) =>
            let (d', cl', fl, ex) :=
              cmpMemRes I st co m (.var x) (.immBits m (cm.setWidth 64)) pd d cl
            (d', cl', fl, ex, I.gpr.zeroExtBoolCmp && (I.gpr.cmpMemFlagsOut? co pd).isNone, scr, sa)
        else none
      | _ => none
    memTry <|>
      if I.supportsTestFuse then
        (tryWidenZextCmp I st vh co m (.var x) (.imm cm) pd).map (fun (c, cl, fl, ex, iz, scr) =>
          (c, cl, fl, ex, iz, scr, none)) <|>
        tryGpr I st.regs (.var x) fun rx =>
          (cmpOpScr I st.scrConsts vh co m (.gpr rx) (.imm cm) pd).map fun (d, cl, scr) =>
            let lf? := I.gpr.cmpFlagsOut? co m (.gpr rx) (.imm cm) pd
            let immS : SymArg := .immBits m (cm.setWidth 64)
            let fl := match lf? with
              | some lf =>
                some (.cmp m (if lf then .var x else immS) (if lf then immS else .var x) false)
              | none => killFlags I cl st.flags
            let ex := match pd with
              | .gpr _ => lf?.bind fun lf => I.gpr.condOfCmp? (if lf then co else co.swap)
              | _ => none
            (d, cl, fl, ex, zeroExtCmpEff I co m (.gpr rx) (.imm cm) pd, scr, none)
      else none
  match st.defs.find? t with
  | some (.sextVar m n' x) =>
    if !(Nat.beq n' n && Nat.blt 0 m && Nat.blt m n && cmpIsSignedOrEq co &&
         (c.truncate m).signExtend n == c) then none
    else run x (c.truncate m)
  | some (.zextVar m n' x) =>
    if !(Nat.beq n' n && Nat.blt 0 m && Nat.blt m n && cmpIsUnsignedOrEq co &&
         (c.truncate m).zeroExtend n == c) then none
    else run x (c.truncate m)
  | _ => none

/-- Compare two `sext`/`zext` variables of common source width `m < n` directly at width `m`. -/
def tryExtCmp2 (I : Isa) (st : SymState I) (vh : VariantHint) (co : CmpOp) (n tx ty : Nat)
    (pd : PDst I.Reg I.VReg I.Cond .bool) :
    Option (List I.Directive × FlagMask × Option FlagFact × Option I.Cond × Bool ×
      List (I.Reg × BitVec 64) × Option (ScrAddr I.Reg)) :=
  let run (m x y : Nat) :=
    let cmpGprMem (co' : CmpOp) (a b : Nat) :
        Option (List I.Directive × FlagMask × Option FlagFact × Option I.Cond × Bool ×
          List (I.Reg × BitVec 64) × Option (ScrAddr I.Reg)) :=
      (tryCmpMemVarAddrScr I st co' m a (.var b) pd).map fun (d, cl, scr, sa) =>
        let (d', cl', fl, ex) := cmpMemRes I st co' m (.var a) (.var b) pd d cl
        (d', cl', fl, ex, I.gpr.zeroExtBoolCmp && (I.gpr.cmpMemFlagsOut? co' pd).isNone, scr, sa)
    cmpGprMem co x y <|> cmpGprMem co.swap y x <|>
      (if I.supportsTestFuse then
        (tryWidenZextCmp I st vh co m (.var x) (.var y) pd).map (fun (c, cl, fl, ex, iz, scr) =>
          (c, cl, fl, ex, iz, scr, none)) <|>
        tryGpr I st.regs (.var x) fun rx =>
          tryGpr I st.regs (.var y) fun ry =>
            (cmpOpScr I st.scrConsts vh co m (.gpr rx) (.gpr ry) pd).map fun (d, cl, scr) =>
              let lf? := I.gpr.cmpFlagsOut? co m (.gpr rx) (.gpr ry) pd
              let fl := match lf? with
                | some lf =>
                  some (.cmp m (if lf then .var x else .var y)
                                (if lf then .var y else .var x) false)
                | none => killFlags I cl st.flags
              let ex := match pd with
                | .gpr _ => lf?.bind fun lf => I.gpr.condOfCmp? (if lf then co else co.swap)
                | _ => none
              (d, cl, fl, ex, zeroExtCmpEff I co m (.gpr rx) (.gpr ry) pd, scr, none)
       else none)
  match st.defs.find? tx, st.defs.find? ty with
  | some (.sextVar m nx x), some (.sextVar m' ny y) =>
    if !(Nat.beq nx n && Nat.beq ny n && Nat.beq m m' && Nat.blt 0 m && Nat.blt m n &&
         cmpIsSignedOrEq co) then none
    else run m x y
  | some (.zextVar m nx x), some (.zextVar m' ny y) =>
    if !(Nat.beq nx n && Nat.beq ny n && Nat.beq m m' && Nat.blt 0 m && Nat.blt m n &&
         cmpIsUnsignedOrEq co) then none
    else run m x y
  | _, _ => none

def spAddr (I : Isa) (idx : Nat) : AddrArg I.Reg :=
  .baseDisp I.frame.sp (Int64.ofNat (8 * idx))

def findSlotGprGo (slots : Trie SlotEntry) (x : Nat) : Nat → Nat → Option Nat
  | _, 0 => none
  | i, fuel + 1 =>
    match slots.find? i with
    | some (.gpr sas) =>
      if sas.any (symArgEq · (.var x)) then some i else findSlotGprGo slots x (i + 1) fuel
    | some (.gprZ sas) =>
      if sas.any (fun (sa, _) => symArgEq sa (.var x)) then some i
      else findSlotGprGo slots x (i + 1) fuel
    | _ => findSlotGprGo slots x (i + 1) fuel

def findSlotGpr (nslots : Nat) (slots : Trie SlotEntry) (x : Nat) : Option Nat :=
  findSlotGprGo slots x 0 nslots

def tryTestSlot (I : Isa) (h : I.Hints) (st : SymState I) (neg : Bool) (n t : Nat)
    (pd : PDst I.Reg I.VReg I.Cond .bool) : Option (List I.Directive × FlagMask) :=
  if !isStdBitWidth n then none
  else match st.defs.find? t with
    | some (.andVarImm w x c) =>
      if Nat.beq w n then
        (findSlotGpr h.nslots st.slots x).bind fun idx =>
          I.gpr.testMem n neg (spAddr I idx) (.imm (c.setWidth n)) pd
      else none
    | some (.andVarVar w x y) =>
      if Nat.beq w n then
        ((findSlotGpr h.nslots st.slots x).bind fun idx =>
          tryArg I st [] (.bits n) (.var y) fun pb =>
            I.gpr.testMem n neg (spAddr I idx) pb pd) <|>
        ((findSlotGpr h.nslots st.slots y).bind fun idx =>
          tryArg I st [] (.bits n) (.var x) fun pa =>
            I.gpr.testMem n neg (spAddr I idx) pa pd)
      else none
    | _ => none

def tryExtSlot (I : Isa) (h : I.Hints) (st : SymState I) (co : CmpOp) (n t : Nat) (c : BitVec n)
    (pd : PDst I.Reg I.VReg I.Cond .bool) : Option (List I.Directive × FlagMask) :=
  match st.defs.find? t with
  | some (.sextVar m n' x) =>
    if Nat.beq n' n && Nat.blt 0 m && Nat.blt m n && cmpIsSignedOrEq co &&
        (c.truncate m).signExtend n == c && isStdBitWidth m then
      (findSlotGpr h.nslots st.slots x).bind fun idx =>
        I.gpr.cmpMem co m (spAddr I idx) (.imm (c.truncate m)) pd
    else none
  | some (.zextVar m n' x) =>
    if Nat.beq n' n && Nat.blt 0 m && Nat.blt m n && cmpIsUnsignedOrEq co &&
        (c.truncate m).zeroExtend n == c && isStdBitWidth m then
      (findSlotGpr h.nslots st.slots x).bind fun idx =>
        I.gpr.cmpMem co m (spAddr I idx) (.imm (c.truncate m)) pd
    else none
  | _ => none

def tryAluSlot (I : Isa) (h : I.Hints) (st : SymState I) (n : Nat)
    (code : OpCode [.bits n, .bits n] [.bits n])
    (a b : Arg VNat (.bits n)) (rd : I.Reg) : Option (List I.Directive × FlagMask × Bool) :=
  if !isStdBitWidth n then none
  else
    let res :=
      (match a with
       | .var x => (findSlotGpr h.nslots st.slots x).bind fun idx =>
         tryArg I st [] (.bits n) b fun pb => I.gpr.aluMem n code false (spAddr I idx) pb rd
       | _ => none) <|>
      (match b with
       | .var y => (findSlotGpr h.nslots st.slots y).bind fun idx =>
         tryArg I st [] (.bits n) a fun pa => I.gpr.aluMem n code true (spAddr I idx) pa rd
       | _ => none)
    res.map fun (c, cl) => (c, cl, Nat.beq n 32 && I.gpr.zeroUpper32AluMem)

def trySlotOp (I : Isa) (h : I.Hints) (st : SymState I) {sig ts : List Ty}
    (code : OpCode sig ts) (args : Tup (Arg VNat) sig)
    (dsts : Tup (PDst I.Reg I.VReg I.Cond) ts) :
    Option (List I.Directive × FlagMask × Bool × Bool × Option FlagFact × Option I.Cond) :=
  match sig, ts, code, args, dsts with
  | _, _, .cmp co (.bits n) .bool _, (a, b, ()), (pd, ()) =>
    if !Nat.ble n 64 then none
    else
      let tFuse :=
        if co == .eq || co == .ne then
          let neg := co == .ne
          let res? := match a, b with
            | .var t, .imm c => if c == 0#n then tryTestSlot I h st neg n t pd else none
            | .imm c, .var t => if c == 0#n then tryTestSlot I h st neg n t pd else none
            | _, _ => none
          res?.map fun (c, cl) =>
            let ex := testBoolExtra? I neg cl pd
            (c, cl, killFlags I cl st.flags, ex, I.gpr.zeroExtBoolCmp && ex.isNone)
        else none
      let eFuse := match a, b with
        | .var t, .imm c =>
          (tryExtSlot I h st co n t c pd).map fun (d, cl) =>
            let (d', cl', ex) := extCmpMemRes I co pd d cl
            (d', cl', killFlags I cl' st.flags, ex,
              I.gpr.zeroExtBoolCmp && (I.gpr.cmpMemFlagsOut? co pd).isNone)
        | .imm c, .var t =>
          (tryExtSlot I h st co.swap n t c pd).map fun (d, cl) =>
            let (d', cl', ex) := extCmpMemRes I co.swap pd d cl
            (d', cl', killFlags I cl' st.flags, ex,
              I.gpr.zeroExtBoolCmp && (I.gpr.cmpMemFlagsOut? co.swap pd).isNone)
        | _, _ => none
      let mFuse :=
        if !isStdBitWidth n then none
        else
          (match a with
           | .var x => (findSlotGpr h.nslots st.slots x).bind fun idx =>
             tryArg I st [] (.bits n) b fun pb =>
               (I.gpr.cmpMem co n (spAddr I idx) pb pd).map fun (d, cl) =>
                 let (d', cl', fl, ex) := match toSymArg I (.bits n) b with
                   | some sb => cmpMemRes I st co n (.var x) sb pd d cl
                   | none => (d, cl, killFlags I cl st.flags, none)
                 let noCmpFl := match toSymArg I (.bits n) b with
                   | some _ => (I.gpr.cmpMemFlagsOut? co pd).isNone
                   | none => true
                 (d', cl', fl, ex, I.gpr.zeroExtBoolCmp && noCmpFl)
           | _ => none) <|>
          (match b with
           | .var y => (findSlotGpr h.nslots st.slots y).bind fun idx =>
             tryArg I st [] (.bits n) a fun pa =>
               (I.gpr.cmpMem co.swap n (spAddr I idx) pa pd).map fun (d, cl) =>
                 let (d', cl', fl, ex) := match toSymArg I (.bits n) a with
                   | some sa => cmpMemRes I st co.swap n (.var y) sa pd d cl
                   | none => (d, cl, killFlags I cl st.flags, none)
                 let noCmpFl := match toSymArg I (.bits n) a with
                   | some _ => (I.gpr.cmpMemFlagsOut? co.swap pd).isNone
                   | none => true
                 (d', cl', fl, ex, I.gpr.zeroExtBoolCmp && noCmpFl)
           | _ => none)
      (tFuse <|> eFuse <|> mFuse).map fun (c, cl, fl, ex, isZ) => (c, cl, isZ, false, fl, ex)
  | _, _, .add (.bits n), (a, b, ()), (.gpr rd, ()) =>
    (tryAluSlot I h st n (.add (.bits n)) a b rd).map fun (c, cl, z32) =>
      (c, cl, z32, z32, killFlags I cl st.flags, none)
  | _, _, .sub (.bits n), (a, b, ()), (.gpr rd, ()) =>
    (tryAluSlot I h st n (.sub (.bits n)) a b rd).map fun (c, cl, z32) =>
      (c, cl, z32, z32, killFlags I cl st.flags, none)
  | _, _, .mul (.bits n), (a, b, ()), (.gpr rd, ()) =>
    (tryAluSlot I h st n (.mul (.bits n)) a b rd).map fun (c, cl, z32) =>
      (c, cl, z32, z32, killFlags I cl st.flags, none)
  | _, _, .and (.bits n), (a, b, ()), (.gpr rd, ()) =>
    (tryAluSlot I h st n (.and (.bits n)) a b rd).map fun (c, cl, z32) =>
      (c, cl, z32, z32, killFlags I cl st.flags, none)
  | _, _, .or  (.bits n), (a, b, ()), (.gpr rd, ()) =>
    (tryAluSlot I h st n (.or (.bits n)) a b rd).map fun (c, cl, z32) =>
      (c, cl, z32, z32, killFlags I cl st.flags, none)
  | _, _, .xor (.bits n), (a, b, ()), (.gpr rd, ()) =>
    (tryAluSlot I h st n (.xor (.bits n)) a b rd).map fun (c, cl, z32) =>
      (c, cl, z32, z32, killFlags I cl st.flags, none)
  | _, _, _, _, _ => none

def tryFuseCmp (I : Isa) (st : SymState I) (vh : VariantHint) {sig ts : List Ty}
    (code : OpCode sig ts) (args : Tup (Arg VNat) sig) (dsts : Tup (PDst I.Reg I.VReg I.Cond) ts) :
    Option (List I.Directive × FlagMask × Option FlagFact × Option I.Cond × Bool ×
      List (I.Reg × BitVec 64) × Option (ScrAddr I.Reg)) :=
  match sig, ts, code, args, dsts with
  | _, _, .cmp co (.bits n) .bool _, (a, b, ()), (pd, ()) =>
    if !Nat.ble n 64 then none
    else
      let tFuse :=
        if co == .eq || co == .ne then
          let neg := co == .ne
          let res? := match a, b with
            | .var t, .imm c => if c == 0#n then tryTestFuse I st neg n t pd else none
            | .imm c, .var t => if c == 0#n then tryTestFuse I st neg n t pd else none
            | _, _ => none
          res?.map fun (c, cl, scr) =>
            let ex := testBoolExtra? I neg cl pd
            (c, cl, killFlags I cl st.flags, ex, I.gpr.zeroExtBoolCmp && ex.isNone, scr, none)
        else none
      let eFuse := match a, b with
        | .var t, .imm c => tryExtCmp I st vh co n t c pd
        | .imm c, .var t => tryExtCmp I st vh co.swap n t c pd
        | .var t1, .var t2 => tryExtCmp2 I st vh co n t1 t2 pd
        | _, _ => none
      let mFuse :=
        (match a with
         | .var x => (tryCmpMemVarAddrScr I st co n x b pd).map fun (c, cl, scr, sa) =>
           let (c', cl', fl, ex) := match toSymArg I (.bits n) b with
             | some sb => cmpMemRes I st co n (.var x) sb pd c cl
             | none => (c, cl, killFlags I cl st.flags, none)
           let noCmpFl := match toSymArg I (.bits n) b with
             | some _ => (I.gpr.cmpMemFlagsOut? co pd).isNone
             | none => true
           (c', cl', fl, ex, I.gpr.zeroExtBoolCmp && noCmpFl, scr, sa)
         | _ => none) <|>
        (match b with
         | .var y => (tryCmpMemVarAddrScr I st co.swap n y a pd).map fun (c, cl, scr, sa) =>
           let (c', cl', fl, ex) := match toSymArg I (.bits n) a with
             | some saArg => cmpMemRes I st co.swap n (.var y) saArg pd c cl
             | none => (c, cl, killFlags I cl st.flags, none)
           let noCmpFl := match toSymArg I (.bits n) a with
             | some _ => (I.gpr.cmpMemFlagsOut? co.swap pd).isNone
             | none => true
           (c', cl', fl, ex, I.gpr.zeroExtBoolCmp && noCmpFl, scr, sa)
         | _ => none)
      let sFuse := match a, b with
        | .var x, .var y =>
          (shiftCmpGo I st co n x y pd).map fun (d, cl, lhsShift) =>
            let lf? := I.gpr.shiftCmpFlagsOut? co n lhsShift pd
            let fl := match lf? with
              | some lf =>
                some (.cmp n (if lf then .var x else .var y)
                  (if lf then .var y else .var x) false)
              | none => killFlags I cl st.flags
            let ex := match pd with
              | .gpr _ => lf?.bind fun lf => I.gpr.condOfCmp? (if lf then co else co.swap)
              | _ => none
            (d, cl, fl, ex, I.gpr.zeroExtBoolCmp && lf?.isNone, [], none)
        | _, _ => none
      let wFuse := (tryWidenZextCmp I st vh co n a b pd).map fun (c, cl, fl, ex, iz, scr) =>
        (c, cl, fl, ex, iz, scr, none)
      let xFuse := (tryExtFuseCmp I st co n a b pd).map fun (c, cl, iz) =>
        (c, cl, killFlags I cl st.flags, none, iz, [], none)
      tFuse <|> eFuse <|> mFuse <|> sFuse <|> wFuse <|> xFuse
  | _, _, _, _, _ => none

def recordBoolDef (defs : Trie DefFact) {sig ts : List Ty} (code : OpCode sig ts)
    (args : Tup (Arg VNat) sig) : Option DefFact :=
  match sig, ts, code, args with
  | _, _, .cmp co (.bits n) .bool _, (a, b, ()) =>
    if !Nat.ble n 64 then none
    else
      let pair? := match a, b with
        | .var t, .imm c =>
          let (co0, c0) := normCmpZero1 co c
          if c0 == 0#n then some (co0, t) else none
        | .imm c, .var t =>
          let (co0, c0) := normCmpZero1 co.swap c
          if c0 == 0#n then some (co0, t) else none
        | _, _ => none
      pair?.map fun (co0, t) =>
        match defs.find? t with
        | some (.andVarImm w x mask) =>
          if (co0 == .eq || co0 == .ne) && Nat.beq w n then
            match defs.find? x with
            | some (.zextVar m n' u) =>
              if Nat.beq n' w && Nat.blt 0 m && Nat.blt m w then
                .testBitVar (co0 == .ne) m u mask
              else .testBitVar (co0 == .ne) w x mask
            | _ => .testBitVar (co0 == .ne) w x mask
          else .cmpZeroVar co0 n t
        | some (.shiftVarImm w sk x k) =>
          if (co0 == .eq || co0 == .ne) && sk != .lsl && Nat.beq w n && isStdBitWidth w &&
              Nat.beq (k + 1) w then
            .testBitVar (co0 == .ne) w x (1#64 <<< (w - 1))
          else .cmpZeroVar co0 n t
        | some (.sextVar m n' x) =>
          if Nat.beq n' n && Nat.blt 0 m && Nat.blt m n && cmpIsSignedOrEq co0 then
            .cmpZeroVar co0 m x
          else .cmpZeroVar co0 n t
        | some (.zextVar m n' x) =>
          if Nat.beq n' n && Nat.blt 0 m && Nat.blt m n && cmpIsUnsignedOrEq co0 then
            .cmpZeroVar co0 m x
          else .cmpZeroVar co0 n t
        | _ => .cmpZeroVar co0 n t
  | _, _, _, _ => none

/-- Lower deferred bit-0 bitmask `select (.bits sw) b ca cb -> rd` (`ca, cb ∈ {-1, 0, 1}`)
directly via `and $1; neg/sub $1 [; or $1]` using `I.gpr.opScr?` (x64-only, gated on
`I.gpr.moviDeadFlags?.isSome` so Arm64 is unchanged). -/
def trySelectBitMask (I : Isa) (st : SymState I) {sig ts : List Ty}
    (code : OpCode sig ts) (args : Tup (Arg VNat) sig)
    (dsts : Tup (PDst I.Reg I.VReg I.Cond) ts) :
    Option (List I.Directive × FlagMask × Bool × List (I.Reg × BitVec 64)) :=
  trySelectBitMaskSbfx I st code args dsts <|>
  if I.gpr.moviDeadFlags?.isNone then none
  else match I.gpr.opScr?, sig, ts, code, args, dsts with
    | some opScr, _, _, .select (.bits sw), (.var b, .imm ca, .imm cb, ()), (.gpr rd, ()) =>
      if !isStdBitWidth sw then none
      else if st.regs.any (fun (sa, _) => symArgEq sa (.var b)) then none
      else
        let neg1 : BitVec sw := ~~~0#sw
        let mode? : Option (Bool × Bool) :=
          if ca == neg1 && cb == 0#sw then some (true, false)
          else if ca == 0#sw && cb == neg1 then some (false, false)
          else if ca == neg1 && cb == 1#sw then some (true, true)
          else if ca == 1#sw && cb == neg1 then some (false, true)
          else none
        mode?.bind fun (caIsNeg1, orOne) =>
          match st.defs.find? b with
          | some (.testBitVar neg w x mask) =>
            if !(isStdBitWidth w && mask == 1#64) then none
            else (findGprFor I true st.regs (.var x)).bind fun rx =>
              let wantNeg : Bool := caIsNeg1 == neg
              let wAnd : Nat := if Nat.beq sw 8 then 8 else 32
              let wOp : Nat := if Nat.beq sw 16 then 32 else sw
              if Nat.beq sw 64 &&
                  !I.gpr.zeroExtOp (.and (.bits 32)) (.gpr rx, .imm 1#32, ()) (.gpr rd, ()) then
                none
              else
                (opScr st.scrConsts (.and (.bits wAnd)) (.gpr rx, .imm 1#wAnd, ()) (.gpr rd, ())
                    .default).bind fun (c1, cl1, scr1) =>
                  let step2 :=
                    if wantNeg then
                      opScr scr1 (.neg (.bits wOp)) (.gpr rd, ()) (.gpr rd, ()) .default
                    else
                      opScr scr1 (.sub (.bits wOp)) (.gpr rd, .imm 1#wOp, ()) (.gpr rd, ()) .default
                  step2.bind fun (c2, cl2, scr2) =>
                    if orOne then
                      (opScr scr2 (.or (.bits wOp)) (.gpr rd, .imm 1#wOp, ()) (.gpr rd, ())
                          .default).map fun (c3, cl3, scr3) =>
                        let z32 := Nat.beq sw 32 &&
                          I.gpr.zeroExtOp (.or (.bits 32)) (.gpr rd, .imm 1#32, ()) (.gpr rd, ())
                        (c1 ++ c2 ++ c3, cl1 ||| cl2 ||| cl3, z32, scr3)
                    else
                      let z32 := Nat.beq sw 32 &&
                        (if wantNeg then
                           I.gpr.zeroExtOp (.neg (.bits 32)) (.gpr rd, ()) (.gpr rd, ())
                         else
                           I.gpr.zeroExtOp (.sub (.bits 32)) (.gpr rd, .imm 1#32, ()) (.gpr rd, ()))
                      some (c1 ++ c2, cl1 ||| cl2, z32, scr2)
          | _ => none
    | _, _, _, _, _, _ => none

/-- Lower 64-bit `add/sub x, (ofBool 64 b)` where `b` lives in CF/!CF (`.ult`/`.uge`) directly
via `adcq $0` / `sbbq $0` / `sbbq $-1` / `adcq $-1` (x64-only, gated on `moviDeadFlags?.isSome`). -/
def tryAddCarry (I : Isa) (st : SymState I) {sig ts : List Ty}
    (code : OpCode sig ts) (args : Tup (Arg VNat) sig)
    (dsts : Tup (PDst I.Reg I.VReg I.Cond) ts) :
    Option (List I.Directive × FlagMask) :=
  if I.gpr.moviDeadFlags?.isNone then none
  else
    let run (isSub : Bool) (x u : Nat) (rd : I.Reg) : Option (List I.Directive × FlagMask) :=
      if st.regs.any (fun (sa, _) => symArgEq sa (.var u)) then none
      else match st.defs.find? u with
        | some (.ofBoolVar 64 b) =>
          (findGprFor I true st.regs (.var x)).bind fun rx =>
            (I.gpr.condOfCmp? .ult).bind fun cUlt =>
              (I.gpr.condOfCmp? .uge).bind fun cUge =>
                let cf? : Option (Bool × I.Cond) :=
                  if st.regs.any (fun (sa, rl) => symArgEq sa (.var b) && regLocEq rl (.flag cUlt))
                  then some (true, cUlt)
                  else if st.regs.any
                      (fun (sa, rl) => symArgEq sa (.var b) && regLocEq rl (.flag cUge))
                  then some (false, I.gpr.negCond cUge)
                  else none
                cf?.bind fun (useCarry, cFlag) =>
                  let useSubb : Bool := isSub == useCarry
                  let immVal : BitVec 64 := if useCarry then 0#64 else ~~~0#64
                  if useSubb then
                    I.gpr.op (.subb 64) (.gpr rx, .imm immVal, .flag cFlag, ())
                      (.gpr rd, .flag cFlag, ()) .default
                  else
                    I.gpr.op (.addc 64) (.gpr rx, .imm immVal, .flag cFlag, ())
                      (.gpr rd, .flag cFlag, ()) .default
        | _ => none
    match sig, ts, code, args, dsts with
    | _, _, .add (.bits 64), (.var x, .var u, ()), (.gpr rd, ()) =>
      run false x u rd <|> run false u x rd
    | _, _, .sub (.bits 64), (.var x, .var u, ()), (.gpr rd, ()) =>
      run true x u rd
    | _, _, _, _, _ => none

def extractLea64 (defs : Trie DefFact) :
    {sig ts : List Ty} → OpCode sig ts → Tup (Arg VNat) sig →
    Option (Option Nat × Nat × AddrScale × Int64)
  | _, _, .add (.bits 64), (.var x, .imm c, ())
  | _, _, .add (.bits 64), (.imm c, .var x, ()) =>
    match addrDefOf true defs x with
    | some (.addrSum b idx 0 d) => some (some b, idx, .s1, Int64.ofBitVec (d + c))
    | _ =>
      match recordDef defs (.add (.bits 64)) (.var x, .imm c, ()) with
      | some (.scaleOff idx sh disp) =>
        if Nat.beq sh 0 then none
        else (AddrScale.ofShift? sh).map fun sc => (none, idx, sc, Int64.ofBitVec disp)
      | some (.addrSum b idx sh disp) =>
        if Nat.beq sh 0 && disp == 0#64 then none
        else (AddrScale.ofShift? sh).map fun sc => (some b, idx, sc, Int64.ofBitVec disp)
      | _ => none
  | _, _, .sub (.bits 64), (.var x, .imm c, ()) =>
    match addrDefOf true defs x with
    | some (.addrSum b idx 0 d) => some (some b, idx, .s1, Int64.ofBitVec (d - c))
    | _ =>
      match recordDef defs (.sub (.bits 64)) (.var x, .imm c, ()) with
      | some (.scaleOff idx sh disp) =>
        if Nat.beq sh 0 then none
        else (AddrScale.ofShift? sh).map fun sc => (none, idx, sc, Int64.ofBitVec disp)
      | some (.addrSum b idx sh disp) =>
        if Nat.beq sh 0 && disp == 0#64 then none
        else (AddrScale.ofShift? sh).map fun sc => (some b, idx, sc, Int64.ofBitVec disp)
      | _ => none
  | _, _, .add (.bits 64), (.var x, .var y, ()) =>
    match recordDef defs (.add (.bits 64)) (.var x, .var y, ()) with
    | some (.scaleOff idx sh disp) =>
      if Nat.beq sh 0 then none
      else (AddrScale.ofShift? sh).map fun sc => (none, idx, sc, Int64.ofBitVec disp)
    | some (.addrSum b idx sh disp) =>
      if Nat.beq sh 0 && disp == 0#64 then none
      else (AddrScale.ofShift? sh).map fun sc => (some b, idx, sc, Int64.ofBitVec disp)
    | _ => none
  | _, _, .shl (.bits 64), (.var x, .imm k, ()) =>
    let shlOk := match defs.find? x with
      | some (.addImm64 _ _) | some (.scaleOff _ _ _) => true
      | _ => false
    if !shlOk then none
    else
      match recordDef defs (.shl (.bits 64)) (.var x, .imm k, ()) with
      | some (.scaleOff idx sh disp) =>
        if Nat.beq sh 0 then none
        else (AddrScale.ofShift? sh).map fun sc => (none, idx, sc, Int64.ofBitVec disp)
      | _ => none
  | _, _, _, _ => none

def asScale32 (defs : Trie DefFact) (v : Nat) : Option (Nat × AddrScale × BitVec 32) :=
  let ofShl (idx sh : Nat) (disp : BitVec 32) : Option (Nat × AddrScale × BitVec 32) :=
    if Nat.beq sh 0 then none
    else (AddrScale.ofShift? sh).map (idx, ·, disp)
  match defs.find? v with
  | some (.shlVarImm 32 idx sh) => ofShl idx sh 0#32
  | some (.binVarImm 32 .add x c) =>
    match defs.find? x with
    | some (.shlVarImm 32 idx sh) => ofShl idx sh (c.setWidth 32)
    | _ => none
  | some (.binVarImm 32 .sub x c) =>
    match defs.find? x with
    | some (.shlVarImm 32 idx sh) => ofShl idx sh (-(c.setWidth 32))
    | _ => none
  | _ => none

def asBaseImm32 (defs : Trie DefFact) (v : Nat) : Nat × BitVec 32 :=
  match defs.find? v with
  | some (.binVarImm 32 .add x c) => (x, c.setWidth 32)
  | some (.binVarImm 32 .sub x c) => (x, -(c.setWidth 32))
  | _ => (v, 0#32)

def extractLea32 (defs : Trie DefFact) :
    {sig ts : List Ty} → OpCode sig ts → Tup (Arg VNat) sig →
    Option (Option Nat × Nat × AddrScale × Int64)
  | _, _, .add (.bits 32), (.var x, .imm c, ())
  | _, _, .add (.bits 32), (.imm c, .var x, ()) =>
    match asScale32 defs x with
    | some (idx, sc, d) => some (none, idx, sc, Int64.ofBitVec ((d + c).signExtend 64))
    | none =>
      match defs.find? x with
      | some (.binVarVar 32 .add a b) =>
        match asScale32 defs a with
        | some (idx, sc, d) =>
          let (rb, d2) := asBaseImm32 defs b
          some (some rb, idx, sc, Int64.ofBitVec ((d + d2 + c).signExtend 64))
        | none =>
          match asScale32 defs b with
          | some (idx, sc, d) =>
            let (rb, d2) := asBaseImm32 defs a
            some (some rb, idx, sc, Int64.ofBitVec ((d + d2 + c).signExtend 64))
          | none =>
            let (ra, da) := asBaseImm32 defs a
            let (rb, db) := asBaseImm32 defs b
            some (some ra, rb, .s1, Int64.ofBitVec ((da + db + c).signExtend 64))
      | _ => none
  | _, _, .sub (.bits 32), (.var x, .imm c, ()) =>
    match asScale32 defs x with
    | some (idx, sc, d) => some (none, idx, sc, Int64.ofBitVec ((d - c).signExtend 64))
    | none =>
      match defs.find? x with
      | some (.binVarVar 32 .add a b) =>
        match asScale32 defs a with
        | some (idx, sc, d) =>
          let (rb, d2) := asBaseImm32 defs b
          some (some rb, idx, sc, Int64.ofBitVec ((d + d2 - c).signExtend 64))
        | none =>
          match asScale32 defs b with
          | some (idx, sc, d) =>
            let (rb, d2) := asBaseImm32 defs a
            some (some rb, idx, sc, Int64.ofBitVec ((d + d2 - c).signExtend 64))
          | none =>
            let (ra, da) := asBaseImm32 defs a
            let (rb, db) := asBaseImm32 defs b
            some (some ra, rb, .s1, Int64.ofBitVec ((da + db - c).signExtend 64))
      | _ => none
  | _, _, .add (.bits 32), (.var x, .var y, ()) =>
    match asScale32 defs x with
    | some (idx, sc, d1) =>
      let (rb, d2) := asBaseImm32 defs y
      some (some rb, idx, sc, Int64.ofBitVec ((d1 + d2).signExtend 64))
    | none =>
      match asScale32 defs y with
      | some (idx, sc, d1) =>
        let (rb, d2) := asBaseImm32 defs x
        some (some rb, idx, sc, Int64.ofBitVec ((d1 + d2).signExtend 64))
      | none =>
        let (rx, dx) := asBaseImm32 defs x
        let (ry, dy) := asBaseImm32 defs y
        if dx == 0#32 && dy == 0#32 then none
        else some (some rx, ry, .s1, Int64.ofBitVec ((dx + dy).signExtend 64))
  | _, _, .shl (.bits 32), (.var x, .imm k, ()) =>
    let kn := k.toNat
    if !Nat.blt kn 32 then none
    else
      match defs.find? x with
      | some (.binVarImm 32 .add b d) =>
        if Nat.beq kn 0 then none
        else (AddrScale.ofShift? kn).map fun sc =>
          (none, b, sc, Int64.ofBitVec (((d.setWidth 32) <<< kn).signExtend 64))
      | some (.binVarImm 32 .sub b d) =>
        if Nat.beq kn 0 then none
        else (AddrScale.ofShift? kn).map fun sc =>
          (none, b, sc, Int64.ofBitVec (((-(d.setWidth 32)) <<< kn).signExtend 64))
      | some (.shlVarImm 32 idx sh) =>
        if Nat.beq (sh + kn) 0 then none
        else (AddrScale.ofShift? (sh + kn)).map fun sc => (none, idx, sc, 0)
      | _ => none
  | _, _, _, _ => none

def tryLeaArith (I : Isa) (st : SymState I) {sig ts : List Ty}
    (code : OpCode sig ts) (args : Tup (Arg VNat) sig)
    (dsts : Tup (PDst I.Reg I.VReg I.Cond) ts) :
    Option (List I.Directive × FlagMask × Bool × Option (ScrAddr I.Reg)) :=
  match ts, dsts with
  | [.bits w], (.gpr rd, ()) =>
    let skipCse := Nat.beq w 64 && I.gpr.addrCse &&
      match addrCseVar? code args with
      | some x => isScaledAddrSum st.defs x && (findGprFor I true st.regs (.var x)).isSome
      | none => false
    if skipCse then none
    else
      let ext? :=
        if Nat.beq w 64 then extractLea64 st.defs code args
        else if Nat.beq w 32 then extractLea32 st.defs code args
        else none
      ((ext?.bind (fun (base?, idx, sc, disp) =>
        let rbOpt? : Option (Option I.Reg) := match base? with
          | some b => (findGprFor I true st.regs (.var b)).map some
          | none => some none
        rbOpt?.bind fun rb? =>
          (findGprFor I true st.regs (.var idx)).bind fun ri =>
            let z32 := Nat.beq w 32 && I.gpr.zeroUpper32LeaArith
            match I.gpr.leaArithScr? with
            | some fn => (fn st.scrAddr w rb? ri sc disp rd).map fun (c, cl, sa) => (c, cl, z32, sa)
            | none =>
              (I.gpr.leaArith w rb? ri sc disp rd).map fun (c, cl) => (c, cl, z32, none))) <|>
      tryLeaArithZext I st code args (ts := [.bits w]) (.gpr rd, ())) <|>
      ((tryShiftAlu I st w code args rd).map fun (c, cl, z32) => (c, cl, z32, st.scrAddr)) <|>
      ((tryBitfieldArith I st w code args rd).map fun (c, cl, z32) => (c, cl, z32, none)) <|>
      ((tryShiftInvAlu I st w code args rd).map fun (c, cl, z32) => (c, cl, z32, none))
  | _, _ => none

def normCmpOp {I : Isa} : {ts : List Ty} → Op VNat ts →
    Tup (PDst I.Reg I.VReg I.Cond) ts → Op VNat ts
  | [.bool], op, dsts =>
    let { sig := _, code, args } := op
    match code, args, dsts with
    | .cmp co (.bits n) .bool hpf, (a, b, ()), (pd, ()) =>
      let (co', a', b') := normCmpExpr co n a b
      let ok := match pd with
        | .gpr _ => true
        | .flag cd => I.gpr.condOfCmp? co' == some cd
        | .vec _ => false
      if ok then { code := .cmp co' (.bits n) .bool hpf, args := (a', b', ()) } else op
    | _, _, _ => op
  | _, op, _ => op

def cmpOpFlags? (I : Isa) (st : SymState I) {sig ts : List Ty}
    (code : OpCode sig ts) (args : Tup (Arg VNat) sig)
    (pas : Tup (PArg I.Reg I.VReg I.Cond) sig) (dsts : Tup (PDst I.Reg I.VReg I.Cond) ts)
    (nv : Nat) (cl : FlagMask) : Option FlagFact × Option I.Cond :=
  match ts, dsts, code, args, pas with
  | [.bool], (pd, ()), .cmp co (.bits w) .bool _, (a, b, ()), (pa, pb, ()) =>
    let fl := if Nat.ble w 64 then
      match I.gpr.cmpFlagsOut? co w pa pb pd, toSymArg I (.bits w) a, toSymArg I (.bits w) b with
      | some lf, some sa, some sb =>
        some (.cmp w (if lf then sa else sb) (if lf then sb else sa) false)
      | _, _, _ => killFlags I cl st.flags
      else killFlags I cl st.flags
    let ex := match pd with
      | .gpr _ =>
        if Nat.ble w 64 then
          (I.gpr.cmpFlagsOut? co w pa pb pd).bind fun lf =>
            I.gpr.condOfCmp? (if lf then co else co.swap)
        else none
      | _ => none
    (fl, ex)
  | [.bool], (.gpr rd, ()), c, _, ps =>
    (killFlags I cl st.flags, I.gpr.boolFlagOut? c ps (.gpr rd))
  | [.bits w], (pd, ()), c, _, _ =>
    let fl := if Nat.ble w 64 && !(cl == FlagMask.none) then
      match I.gpr.aluZeroOut? w c pd with
      | some eqNe => some (.cmp w (.var nv) (.immBits w 0#64) eqNe)
      | none => killFlags I cl st.flags
      else killFlags I cl st.flags
    (fl, none)
  | _, _, _, _, _ => (killFlags I cl st.flags, none)

def tryReuseFlagCmp (I : Isa) (st : SymState I) {sig ts : List Ty}
    (code : OpCode sig ts) (args : Tup (Arg VNat) sig)
    (dsts : Tup (PDst I.Reg I.VReg I.Cond) ts) :
    Option (List I.Directive × FlagMask × Option FlagFact × Option I.Cond ×
      Bool × List (I.Reg × BitVec 64) × Option (ScrAddr I.Reg)) :=
  match st.flags, sig, ts, code, args, dsts with
  | some (.cmp w lhs rhs eqNe), _, _, .cmp co (.bits n) .bool _, (a, b, ()), (pd, ()) =>
    (reuseCmpPair? I st.defs w lhs rhs n co a b).bind fun (coBase, sa, sb) =>
      let coUsed? :=
        if symArgEq sa lhs && symArgEq sb rhs then some coBase
        else if symArgEq sa rhs && symArgEq sb lhs then some coBase.swap
        else none
      coUsed?.bind fun coUsed =>
        if !(!eqNe || coUsed == .eq || coUsed == .ne) then none
        else
          (I.gpr.condOfCmp? coUsed).bind fun cc =>
            match pd with
            | .flag cd =>
              if cd == cc then
                some ([], FlagMask.none, some (.cmp w lhs rhs eqNe),
                  none, false, st.scrConsts, st.scrAddr)
              else none
            | .gpr rd =>
              (lowerOpAddrScr I st .default (.copy .bool) (.flag cc, ()) (.gpr rd, ())).map
                fun (c, cl, scr, sa) =>
                let ex? := if FlagMask.disjoint (I.gpr.condReads cc) cl then some cc else none
                let isZ := I.gpr.zeroExtOp (.copy .bool) (.flag cc, ()) (.gpr rd, ()) &&
                  ex?.isNone && (I.gpr.boolFlagOut? (.copy .bool) (.flag cc, ()) (.gpr rd)).isNone
                (c, cl, killFlags I cl (some (.cmp w lhs rhs eqNe)), ex?, isZ, scr, sa)
            | .vec _ => none
  | _, _, _, _, _, _ => none

def lowerOpBody (I : Isa) (h : I.Hints) (nv ip : Nat) (st1 : SymState I) {ts : List Ty}
    (op : Op VNat ts) (dsts : Tup (PDst I.Reg I.VReg I.Cond) ts) :
    Option (List I.Directive × SymState I) :=
  let vh := h.variant.getD ip .default
  let dstGprs := tupDstGprs dsts; let dstVecs := tupDstVecs dsts
  let df? := recordDefC I.gpr.addrCse st1.defs op.code op.args
  let defs1 := match df? with
    | some df => st1.defs.insert nv df
    | none => st1.defs
  let subZext1 := match subGprZFact? I st1 vh op.code op.args dsts with
    | some mc => st1.subZext.insert nv mc
    | none => st1.subZext
  match elideRegOp? I st1 (decide (h.variant.getD ip .default = .noFlags)) op.code op.args dsts with
  | some (rd, isZ, addZ32) =>
    let regs1 := match ts with
      | [_] => (.var nv, if isZ then RegLoc.gprZ rd else .gpr rd) :: st1.regs
      | _ => st1.regs
    let zExt1 := if addZ32 && !st1.zeroExt32.contains rd then rd :: st1.zeroExt32
                 else st1.zeroExt32
    some ([], { st1 with regs := regs1, defs := defs1, zeroExt32 := zExt1 })
  | none =>
    match tryCarryOpZ? I st1 vh op.code op.args dsts with
    | some (c, clob, rl0, rl1, z32?) =>
      let gClob := dstGprs ++ I.frame.scratch
      let killed := killRegs I gClob [] clob st1.regs
      let zExt := killZeroExt gClob st1.zeroExt32
      let zExt1 := match z32? with | some r => r :: zExt | none => zExt
      some (c, { st1 with
        regs := (.var (nv + 1), rl1) :: (.var nv, rl0) :: killed, defs := defs1,
        zeroExt32 := zExt1, flags := killFlags I clob st1.flags,
        scrConsts := [], scrAddr := none, subZext := subZext1 })
    | none =>
    let opN := normCmpOp (I := I) op dsts
    ((((tryReuseFlagCmp I st1 op.code op.args dsts <|>
        tryReuseFlagCmp I st1 opN.code opN.args dsts).map fun (c, cl, fl, ex, isZ, scr, sa) =>
      (c, cl, false, isZ, false, fl, ex, scr, sa)) <|>
    ((tryFuseCmp I st1 vh opN.code opN.args dsts).map fun (c, cl, fl, ex, isZ, scr, sa) =>
      (c, cl, false, isZ, false, fl, ex, scr, sa)) <|>
    ((tryLoadSext I st1 vh opN.code opN.args dsts).map fun (c, cl, scr, sa) =>
      (c, cl, false, false, false, killFlags I cl st1.flags, none, scr, sa)) <|>
    ((tryLoadTrunc I st1 vh opN.code opN.args dsts).map fun (c, cl, isZ, z32, scr, sa) =>
      (c, cl, false, isZ, z32, killFlags I cl st1.flags, none, scr, sa)) <|>
    ((tryLeaArith I st1 opN.code opN.args dsts).map fun (c, cl, z32, sa) =>
      (c, cl, false, z32, z32, killFlags I cl st1.flags, none, [], sa)) <|>
    ((tryMoviZero I h ip st1 opN.code opN.args dsts).map fun (c, cl, z32) =>
      (c, cl, false, z32, z32, killFlags I cl st1.flags, none, [], none)) <|>
    ((trySelectNeg I st1 opN.code opN.args dsts).map fun (c, cl, z32) =>
      (c, cl, false, z32, z32, killFlags I cl st1.flags, none, [], none)) <|>
    ((trySelectBitMask I st1 opN.code opN.args dsts).map fun (c, cl, z32, scr) =>
      (c, cl, false, z32, z32, killFlags I cl st1.flags, none, scr, none)) <|>
    ((tryAddCarry I st1 opN.code opN.args dsts).map fun (c, cl) =>
      (c, cl, false, false, false, killFlags I cl st1.flags, none, [], none)) <|>
    ((tryMulAdd I st1 opN.code opN.args dsts).map fun (c, cl, z32) =>
      (c, cl, false, z32, z32, killFlags I cl st1.flags, none, [], none)) <|>
    ((tryMoveZextOp? I st1 opN.code opN.args dsts).map fun (c, cl, isZ, z32) =>
      (c, cl, false, isZ, z32, killFlags I cl st1.flags, none, [], none)) <|>
    ((tryAluMemVar I st1 opN.code opN.args dsts).map fun (c, cl, z32) =>
      (c, cl, false, z32, z32, killFlags I cl st1.flags, none, [], none)) <|>
    (pickPArgsCode I st1 (tupDstFlags dsts) opN.code 0 opN.args fun pas =>
      if dstVecs.isEmpty && (tupArgVecs pas).isEmpty then
        ((lowerOpAddrScr I st1 vh opN.code pas dsts).map fun (c, cl, scr, sa) =>
          let (fl, ex) := cmpOpFlags? I st1 opN.code opN.args pas dsts nv cl
          let isZ := zeroExtOpEff I opN.code pas dsts
          (c, cl, false, isZ, opProducesZ32 I opN.code pas dsts, fl, ex, scr, sa)) <|>
        ((I.vec.vop opN.code pas dsts vh).map fun (c, cl) =>
          (c, cl, true, false, false, killFlags I cl st1.flags, none, [], none))
      else (I.vec.vop opN.code pas dsts vh).map fun (c, cl) =>
        (c, cl, true, false, false, killFlags I cl st1.flags, none, [], none)) <|>
    ((tryRematDirect I st1 df? dsts).map fun (c, cl) =>
      (c, cl, false, false, false, killFlags I cl st1.flags, none, [], none)) <|>
    ((tryRematCmpEqImm I st1 vh opN.code opN.args dsts).map fun (c, cl) =>
      (c, cl, false, false, false, killFlags I cl st1.flags, none, [], none)) <|>
    ((tryRematAdd64SameDst I st1 opN.code opN.args dsts).map fun (c, cl) =>
      (c, cl, false, false, false, killFlags I cl st1.flags, none, [], none)) <|>
    ((trySlotOp I h st1 opN.code opN.args dsts).map fun (c, cl, isZ, z32, fl, ex) =>
      (c, cl, false, isZ, z32, fl, ex, [], none))) :
      Option (List I.Directive × FlagMask × Bool × Bool × Bool × Option FlagFact ×
        Option I.Cond × List (I.Reg × BitVec 64) × Option (ScrAddr I.Reg))).map
      fun (code, clob, isVec, isZ, z32, flagsPost, extraBool?, scrOut, saOut) =>
      let vClob := if isVec then dstVecs ++ I.vec.vecScratch else []
      let gClob := dstGprs ++ I.frame.scratch
      let killed := killRegs I gClob vClob clob st1.regs
      let zExt := killZeroExt gClob st1.zeroExt32
      let (regsBase, vw1, zExt1) :=
        match ts, dsts with
        | [t0], (.gpr rd, ()) =>
          if isZ || z32 then
            ((SymArg.var nv, RegLoc.gprZ rd) :: killed, st1.vecWidths,
              if z32 && tyEq t0 (.bits 32) then rd :: zExt else zExt)
          else
            let (r, v) := bindDsts I dsts nv (killed, st1.vecWidths)
            (r, v, zExt)
        | _, _ =>
          let (r, v) := bindDsts I dsts nv (killed, st1.vecWidths)
          (r, v, zExt)
      let regs1 := match ts, extraBool? with
        | [.bool], some cc => (SymArg.var nv, RegLoc.flag cc) :: regsBase
        | _, _ => regsBase
      (code, { st1 with
        regs := regs1, defs := defs1, vecWidths := vw1, zeroExt32 := zExt1,
        flags := flagsPost, scrConsts := scrOut, scrAddr := killScrAddr dstGprs saOut,
        subZext := subZext1 })

def flagOnlyCmpDst? (I : Isa) (h : I.Hints) (ip : Nat) :
    {ts : List Ty} → Op VNat ts → Option (Tup (PDst I.Reg I.VReg I.Cond) ts)
  | [.bool], op =>
    if !h.flagOnlyBool.getD ip false then none
    else
      let { sig := _, code, args } := op
      match code with
      | .cmp co t _ _ =>
        match t, args with
        | .bits n, (a, b, ()) =>
          let (co', _, _) := normCmpExpr co n a b
          (I.gpr.condOfCmp? co').map fun cc => (.flag cc, ())
        | _, _ => none
      | _ => none
  | _, _ => none

def extraRematCands (I : Isa) (h : I.Hints) (nv : Nat) : List Ty → List I.Reg
  | [_] => match h.dest.find? nv with
    | some (.gpr rd) => if isAllocGpr I h.saved rd then [rd] else []
    | _ => []
  | _ => []

def lowerOp (I : Isa) (h : I.Hints) (nv ip : Nat) (st1 : SymState I) {ts : List Ty}
    (op : Op VNat ts) (deferFuse : Bool := false) (mulHiOk : Bool := false) :
    Option (List I.Directive × SymState I) :=
  if deferFuse then
    ((recordBoolDef st1.defs op.code op.args).map fun df =>
      ([], { st1 with defs := st1.defs.insert nv df })) <|>
    ((recordDefC I.gpr.addrCse st1.defs op.code op.args).map fun df =>
      ([], { st1 with defs := st1.defs.insert nv df }))
  else if h.elide.getD ip false then
    (match recordDefC I.gpr.addrCse st1.defs op.code op.args with
     | some df => some ([], { st1 with defs := st1.defs.insert nv df })
     | none => none) <|>
    (match recordDefVec I op.code op.args with
     | some (w, c512) =>
       some ([], { st1 with defs := st1.defs.insert nv (.vecConst w c512),
                            vecWidths := st1.vecWidths.insert nv w })
     | none => none)
  else
    (if mulHiOk then
      (tryMulHi I h st1 nv op.code op.args).map fun (c, cl, dhi) =>
        let clob := dhi :: I.frame.scratch
        (c, { st1 with
          regs := (.var (nv + 1), .gpr dhi) :: killRegs I clob [] cl st1.regs
          zeroExt32 := killZeroExt clob st1.zeroExt32
          flags := killFlags I cl st1.flags
          scrConsts := []
          scrAddr := none })
     else none) <|>
    let tryBody (dsts : Tup (PDst I.Reg I.VReg I.Cond) ts) :=
      lowerOpBody I h nv ip st1 op dsts <|>
        (findMissingRematArg I st1 op.args).bind fun (x, _, disp, rb) =>
          (rematTempCands I h.saved st1 dsts ++ extraRematCands I h nv ts).findSome? fun tmp =>
            (rematAddImm64 I rb tmp disp).bind fun cPre =>
              let clob := tmp :: I.frame.scratch
              let stTmp := { st1 with
                regs := (.var x, .gpr tmp) :: killRegs I clob [] FlagMask.none st1.regs
                zeroExt32 := killZeroExt clob st1.zeroExt32
                scrConsts := []
                scrAddr := none }
              (lowerOpBody I h nv ip stTmp op dsts).map fun (cOp, st2) =>
                (cPre ++ cOp, st2)
    ((flagOnlyCmpDst? I h ip op).bind tryBody) <|>
      ((resolveDsts I h ts nv).bind tryBody)

/-! ## Block Entry, Jumps, and Core PHOAS Lowering -/

def buildEntryBase (I : Isa) (nslots : Nat) (vw : Trie SlotWidth) :
    List (SymArg × I.Loc) → SymState I → Option (SymState I)
  | [], st => some st
  | (sa, .gpr r) :: rest, st =>
    if !(I.frame.scratch.contains r) then
      buildEntryBase I nslots vw rest { st with regs := (sa, .gpr r) :: st.regs }
    else none
  | (sa, .vec v) :: rest, st =>
    if !(I.vec.vecScratch.contains v) && (symArgWidth vw sa).isSome then
      buildEntryBase I nslots vw rest { st with regs := (sa, .vec v) :: st.regs } else none
  | (sa, .flag c) :: rest, st =>
    buildEntryBase I nslots vw rest { st with regs := (sa, .flag c) :: st.regs }
  | (sa, .slot i w) :: rest, st =>
    if !Nat.ble (i + w.slots) nslots then none
    else (addSlotEntry vw sa i w st.slots).bind fun slots' =>
      buildEntryBase I nslots vw rest { st with slots := slots' }

def bindBlockParams (I : Isa) (nslots : Nat) :
    (ts : List Ty) → List I.Loc → Nat → SymState I → Option (SymState I)
  | [], [], _, st => some st
  | t :: ts, loc :: locs, nv, st =>
    match loc with
    | .gpr r =>
      if !(I.frame.scratch.contains r) && isGprTy I t then
        bindBlockParams I nslots ts locs (nv + 1) { st with regs := (.var nv, .gpr r) :: st.regs }
      else none
    | .vec v => (vecWidth? I t).bind fun w =>
      if !(I.vec.vecScratch.contains v) then
        bindBlockParams I nslots ts locs (nv + 1)
          { st with regs := (.var nv, .vec v) :: st.regs, vecWidths := st.vecWidths.insert nv w }
      else none
    | .flag c => match t with
      | .bool =>
        bindBlockParams I nslots ts locs (nv + 1) { st with regs := (.var nv, .flag c) :: st.regs }
      | _ => none
    | .slot i w =>
      if !(Nat.ble (i + w.slots) nslots && (isGprTy I t || (vecWidth? I t).isSome)) then none
      else
        let vw' := match vecWidth? I t with
          | some wt => st.vecWidths.insert nv wt | none => st.vecWidths
        (addSlotEntry vw' (.var nv) i w st.slots).bind fun slots' =>
          bindBlockParams I nslots ts locs (nv + 1) { st with slots := slots', vecWidths := vw' }
  | _, _, _, _ => none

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

def jumpTargets (I : Isa) :
    {ts : List Ty} → Tup (Arg VNat) ts → List I.Loc → Option (List (SymArg × I.Loc))
  | [], (), [] => some []
  | t :: _, (a, as), loc :: locs =>
    match toSymArg I t a, jumpTargets I as locs with
    | some sa, some rest => some ((sa, loc) :: rest)
    | _, _ => none
  | _, _, _ => none

def jumpLocOk (I : Isa) (nslots : Nat) : I.Loc → Bool
  | .gpr r => !(I.frame.scratch.contains r) | .vec v => !(I.vec.vecScratch.contains v)
  | .flag _ => true | .slot i w => Nat.ble (i + w.slots) nslots

def afterCallState (I : Isa) (saved : List I.Reg) (st : SymState I) : SymState I :=
  { st with
    regs := st.regs.filter fun (_, rl) =>
      match rl with | .gpr r | .gprZ r => saved.contains r | _ => false,
    memDefs := .empty,
    zeroExt32 := st.zeroExt32.filter saved.contains,
    flags := none,
    scrConsts := [],
    scrAddr := none }
def calleeAllowed (E : Ext) (f : Sym) (as bs : List Ty) : Bool :=
  E.callees.any fun (g, gas, gbs) => g == f && listTyEq gas as && listTyEq gbs bs
def prepend {I : Isa} (pre : List I.Directive) : Res I → Res I
  | .ok (c, nv, nl, ip) => .ok (pre ++ c, nv, nl, ip) | .error e => .error e
/-- Condition representation for `jnz`: flag, GPR, stack slot, or deferred compare/bit-test fusion.
-/
inductive JnzCond (I : Isa) where
  | flag (c : I.Cond)
  | gpr (r : I.Reg)
  | slot (idx : Nat)
  | cmpZero (co : CmpOp) (w : Nat) (r : I.Reg)
  | cmpZeroMem (co : CmpOp) (w x : Nat) (a : AddrArg I.Reg) (cc : I.Cond)
  | cmpZeroMemZext (co : CmpOp) (w x : Nat) (rb ri : I.Reg) (sc : AddrScale) (d : Int64)
      (cc : I.Cond)
  | cmpZeroFlag (co : CmpOp) (w x : Nat) (r : I.Reg) (cc : I.Cond)
  | testImm (neg : Bool) (w : Nat) (r : I.Reg) (mask : BitVec w)

def findJnzCond (I : Isa) (nslots : Nat) (st : SymState I) (x : Nat) : Option (JnzCond I) :=
  (findFlagFor I st.regs (.var x)).map .flag <|>
    (match st.defs.find? x with
     | some (.cmpZeroVar co w y) => (cmpZeroFlagCond? I st.defs st.flags co w y).map .flag
     | _ => none) <|>
    (findGprFor I true st.regs (.var x)).map .gpr <|>
    (match st.defs.find? x with
     | some (.cmpZeroVar co w y) =>
       (match st.memDefs.find? y with
        | some (.bits m, addr) =>
          if Nat.beq m w && isStdBitWidth w then
            (I.gpr.condOfCmp? co).bind fun cc =>
              (tryAddr I st .default addr fun aa =>
                (I.gpr.cmpMem co w aa (.imm 0#w) (.flag cc)).map fun _ =>
                  .cmpZeroMem co w y aa cc) <|>
              (tryAddrZext I st addr fun rb ri sc d =>
                (I.gpr.cmpMemZextIdx co w rb ri sc d (.imm 0#w) (.flag cc)).map fun _ =>
                  .cmpZeroMemZext co w y rb ri sc d cc)
          else none
        | _ => none) <|>
       (findGprFor I true st.regs (.var y)).bind fun r =>
         if widenZextCmp? I st.regs co w y r &&
             (I.gpr.cmpZeroJcc co 64 r (lname "" 0)).isSome then some (.cmpZero co 64 r)
         else if (I.gpr.cmpZeroJcc co w r (lname "" 0)).isSome then some (.cmpZero co w r)
         else if isStdBitWidth w then
           (I.gpr.condOfCmp? co).bind fun cc =>
             (I.gpr.op (.cmp co (.bits w)) (.gpr r, .imm 0#w, ()) (.flag cc, ()) .default).map
               fun _ => .cmpZeroFlag co w y r cc
         else none
     | some (.testBitVar neg w y c) =>
       (findGprFor I true st.regs (.var y)).map fun r => .testImm neg w r (c.setWidth w)
     | _ => none) <|>
    (findSlotGpr nslots st.slots x).map .slot

/-- `true` when `h.pre` at `ip` emits no moves or flag clears. -/
def preEmpty {I : Isa} (h : I.Hints) (ip : Nat) : Bool :=
  match h.pre.find? ip with
  | none => true
  | some ps => !ps.clearFlags && ps.moves.isEmpty

def zeroMoveJump? {rs : List Ty} (I : Isa) (h : I.Hints) (ip : Nat) (st : SymState I) :
    Expr VNat LNat rs → Option Nat
  | .jump j args =>
    if !preEmpty h ip then none
    else (h.entry.find? j).bind fun en => (jumpTargets I args en.ploc).bind fun argTgts =>
      if (en.live ++ argTgts).all
          (fun (sa, loc) => jumpLocOk I h.nslots loc && holdsLoc I st sa loc) &&
          entryZOk I st en argTgts then
        some j
      else none
  | _ => none

def tgtLab (fwd : Trie Nat) (j : Nat) : Nat := fwd.getD j j

def firstNonFwd {rs : List Ty} (fwd : Trie Nat) :
    {sig : List (List Ty)} → Blocks VNat LNat rs sig → Nat → Option Nat → Option Nat
  | _, .nil, _, ft => ft
  | _, .cons _ bs, lid, ft =>
    if (fwd.find? lid).isSome then firstNonFwd fwd bs (lid + 1) ft else some lid

def jnzMode {rs : List Ty} (I : Isa) (h : I.Hints) (ipT ipE : Nat) (st : SymState I)
    (canInv : Bool) (t e : Expr VNat LNat rs) (ft : Option Nat)
    (fwd : Trie Nat := .empty) : Bool × Option Nat :=
  match zeroMoveJump? I h ipT st t, if canInv then zeroMoveJump? I h ipE st e else none with
  | some jt, some je => if ft == some (tgtLab fwd jt) then (true, some je) else (false, some jt)
  | some jt, none => (false, some jt)
  | none, some je => (true, some je)
  | none, none => (canInv && h.invertJnz.getD (ipE - 1) false, none)

def gprThread? {rs : List Ty} (I : Isa) (h : I.Hints) (fn : Sym) (ipT : Nat) (st1 : SymState I)
    (r : I.Reg) (arm : Expr VNat LNat rs) (fwd : Trie Nat := .empty) : Option Nat :=
  match arm with
  | .jump j args =>
    let cl := (I.gpr.jnzGpr r (lname fn (tgtLab fwd j))).2
    let stB := { st1 with
      regs := killRegs I I.frame.scratch [] cl st1.regs
      zeroExt32 := killZeroExt I.frame.scratch st1.zeroExt32
      flags := killFlags I cl st1.flags
      scrConsts := []
      scrAddr := none }
    zeroMoveJump? (rs := rs) I h ipT stB (.jump j args)
  | _ => none

def threadFusedArm {rs : List Ty} (I : Isa) (h : I.Hints) (fn : Sym) (ipA : Nat)
    (st1 : SymState I) (emit : Sym → Option (List I.Directive × FlagMask))
    (arm : Expr VNat LNat rs) (fwd : Trie Nat := .empty) :
    Option (Nat × List I.Directive × SymState I) :=
  match arm with
  | .jump j _ =>
    (emit (lname fn (tgtLab fwd j))).bind fun (br, cl) =>
      let stB := { st1 with
        regs := killRegs I I.frame.scratch [] cl st1.regs
        zeroExt32 := killZeroExt I.frame.scratch st1.zeroExt32
        flags := killFlags I cl st1.flags
        scrConsts := []
        scrAddr := none }
      if zeroMoveJump? I h ipA stB arm == some j then some (j, br, stB) else none
  | _ => none

def fuseJnzChoice {rs : List Ty} (I : Isa) (h : I.Hints) (fn : Sym) (nl ipT ipE : Nat)
    (st1 : SymState I) (t e : Expr VNat LNat rs) (ft : Option Nat)
    (emit : Bool → Sym → Option (List I.Directive × FlagMask))
    (fwd : Trie Nat := .empty) :
    Option (Bool × Option Nat × List I.Directive × SymState I) :=
  let invChoice := h.invertJnz.getD (ipE - 1) false
  (emit invChoice (lname fn nl)).map fun (brNl, clNl) =>
    let stNl := { st1 with
      regs := killRegs I I.frame.scratch [] clNl st1.regs
      zeroExt32 := killZeroExt I.frame.scratch st1.zeroExt32
      flags := killFlags I clNl st1.flags
      scrConsts := []
      scrAddr := none }
    let fwd? := threadFusedArm I h fn ipT st1 (emit false) t fwd
    let inv? := threadFusedArm I h fn ipE st1 (emit true) e fwd
    match fwd?, inv? with
    | some (jt, brF, stF), some (je, brI, stI) =>
      if ft == some (tgtLab fwd jt) then (true, some je, brI, stI) else (false, some jt, brF, stF)
    | some (jt, brF, stF), none => (false, some jt, brF, stF)
    | none, some (je, brI, stI) => (true, some je, brI, stI)
    | none, none => (invChoice, none, brNl, stNl)

def finishCmpJnz {rs : List Ty} (I : Isa) (h : I.Hints) (fn : Sym) (nl ipT ipE : Nat)
    (st1 : SymState I) (t e : Expr VNat LNat rs) (ft : Option Nat) (fwd : Trie Nat)
    (cc : I.Cond) (cmpCode : List I.Directive) (cl : FlagMask) (fl : Option FlagFact) :
    Bool × Option Nat × List I.Directive × SymState I :=
  let stCmp := { st1 with
    regs := killRegs I I.frame.scratch [] cl st1.regs
    zeroExt32 := killZeroExt I.frame.scratch st1.zeroExt32
    flags := fl
    scrConsts := []
    scrAddr := none }
  let stB := { stCmp with
    regs := killRegs I I.frame.scratch [] FlagMask.none stCmp.regs
    zeroExt32 := killZeroExt I.frame.scratch stCmp.zeroExt32
    flags := killFlags I FlagMask.none stCmp.flags
    scrConsts := []
    scrAddr := none }
  let p := jnzMode I h ipT ipE stB true t e ft fwd
  let sym := lname fn (match p.2 with | some j => tgtLab fwd j | none => nl)
  (p.1, p.2, cmpCode ++ I.gpr.jcc (if p.1 then I.gpr.negCond cc else cc) sym, stB)

/-- Branch selection for `jnz`: `(inverted?, threaded target, branch code, state after branch)`. -/
def jnzSetup {rs : List Ty} (I : Isa) (h : I.Hints) (fn : Sym) (nl ipT ipE : Nat)
    (st1 : SymState I) (t e : Expr VNat LNat rs) (ft : Option Nat) (cond : JnzCond I)
    (fwd : Trie Nat := .empty) : Option (Bool × Option Nat × List I.Directive × SymState I) :=
  match cond with
  | .flag cc =>
    let stB := { st1 with
      regs := killRegs I I.frame.scratch [] FlagMask.none st1.regs
      zeroExt32 := killZeroExt I.frame.scratch st1.zeroExt32
      flags := killFlags I FlagMask.none st1.flags
      scrConsts := []
      scrAddr := none }
    let p := jnzMode I h ipT ipE stB true t e ft fwd
    let sym := lname fn (match p.2 with | some j => tgtLab fwd j | none => nl)
    some (p.1, p.2, I.gpr.jcc (if p.1 then I.gpr.negCond cc else cc) sym, stB)
  | .gpr r =>
    match I.gpr.jnzGprInv? with
    | some jnzFn =>
      fuseJnzChoice I h fn nl ipT ipE st1 t e ft (fun inv l => some (jnzFn r inv l)) fwd
    | none =>
      let tg := gprThread? I h fn ipT st1 r t fwd
      let p := I.gpr.jnzGpr r (lname fn (match tg with | some j => tgtLab fwd j | none => nl))
      let stB := { st1 with
        regs := killRegs I I.frame.scratch [] p.2 st1.regs
        zeroExt32 := killZeroExt I.frame.scratch st1.zeroExt32
        flags := killFlags I p.2 st1.flags
        scrConsts := []
        scrAddr := none }
      some (false, tg, p.1, stB)
  | .slot idx =>
    let stB := { st1 with
      regs := killRegs I I.frame.scratch [] FlagMask.all st1.regs
      zeroExt32 := killZeroExt I.frame.scratch st1.zeroExt32
      flags := killFlags I FlagMask.all st1.flags
      scrConsts := []
      scrAddr := none }
    let p := jnzMode I h ipT ipE stB true t e ft fwd
    let sym := lname fn (match p.2 with | some j => tgtLab fwd j | none => nl)
    (I.gpr.jnzMem (spAddr I idx) p.1 sym).bind fun (br, cl) =>
      if cl == FlagMask.all then some (p.1, p.2, br, stB) else none
  | .cmpZero co w r =>
    fuseJnzChoice I h fn nl ipT ipE st1 t e ft (fun inv l =>
      I.gpr.cmpZeroJcc (if inv then co.neg else co) w r l) fwd
  | .cmpZeroMem co w x aa cc =>
    fuseJnzChoice I h fn nl ipT ipE st1 t e ft (fun inv l =>
      I.gpr.cmpZeroMemJcc?.bind fun f => f (if inv then co.neg else co) w aa l) fwd <|>
    (I.gpr.cmpMem co w aa (.imm 0#w) (.flag cc)).map fun (cmpCode, cl) =>
      let fl := (cmpMemRes I st1 co w (.var x) (.immBits w 0#64) (.flag cc) cmpCode cl).2.2.1
      finishCmpJnz I h fn nl ipT ipE st1 t e ft fwd cc cmpCode cl fl
  | .cmpZeroMemZext co w x rb ri sc d cc =>
    fuseJnzChoice I h fn nl ipT ipE st1 t e ft (fun inv l =>
      I.gpr.cmpZeroMemZextIdxJcc?.bind fun f => f (if inv then co.neg else co) w rb ri sc d l)
      fwd <|>
    (I.gpr.cmpMemZextIdx co w rb ri sc d (.imm 0#w) (.flag cc)).map fun (cmpCode, cl) =>
      let fl := (cmpMemRes I st1 co w (.var x) (.immBits w 0#64) (.flag cc) cmpCode cl).2.2.1
      finishCmpJnz I h fn nl ipT ipE st1 t e ft fwd cc cmpCode cl fl
  | .cmpZeroFlag co w x r cc =>
    (I.gpr.op (.cmp co (.bits w)) (.gpr r, .imm 0#w, ()) (.flag cc, ()) .default).map
      fun (cmpCode, cl) =>
        let fl := if Nat.ble w 64 then
          match I.gpr.cmpFlagsOut? co w (.gpr r) (.imm 0#w) (.flag cc) with
          | some lf => some (.cmp w (if lf then .var x else .immBits w 0#64)
                                     (if lf then .immBits w 0#64 else .var x) false)
          | none => killFlags I cl st1.flags
        else killFlags I cl st1.flags
        finishCmpJnz I h fn nl ipT ipE st1 t e ft fwd cc cmpCode cl fl
  | .testImm neg w r mask =>
    fuseJnzChoice I h fn nl ipT ipE st1 t e ft (fun inv l =>
      I.gpr.testJcc (if inv then !neg else neg) w r mask l) fwd

def finishJnzBranch {rs : List Ty} (I : Isa) (fn : Sym) (nl : Nat) (tgt? : Option Nat)
    (b_taken : Expr VNat LNat rs) (br c_ft c_taken : List I.Directive)
    (nv2 nl2 ip2 : Nat) : Res I :=
  match tgt? with
  | some j => match b_taken with
    | .jump j' _ =>
      if Nat.beq j' j && c_taken.isEmpty then .ok (br ++ c_ft, nv2, nl2, ip2)
      else .error "jnz: bad thread"
    | _ => .error "jnz: not jump"
  | none => .ok (br ++ c_ft ++ [I.frame.label (lname fn nl)] ++ c_taken, nv2, nl2, ip2)

def rmwFact (w : Nat) : DefFact → Option (RmwOp × Nat × Arg VNat (.bits w))
  | .addImm64 x d => if Nat.beq w 64 then some (.add, x, .imm (d.setWidth w)) else none
  | .addrSum x y sh d =>
    if Nat.beq w 64 && Nat.beq sh 0 && d == 0#64 then some (.add, x, .var y) else none
  | .binVarVar w' op x y => if Nat.beq w' w then some (op, x, .var y) else none
  | .binVarImm w' op x c => if Nat.beq w' w then some (op, x, .imm (c.setWidth w)) else none
  | .andVarVar w' x y => if Nat.beq w' w then some (.and, x, .var y) else none
  | .andVarImm w' x c => if Nat.beq w' w then some (.and, x, .imm (c.setWidth w)) else none
  | _ => none

def tryRmwHalf (I : Isa) (st1 : SymState I) (vh : VariantHint) (n : Nat)
    (op : RmwOp) (x : Nat) (other : Arg VNat (.bits n)) (addr : Arg VNat i64) :
    Option (List I.Directive × FlagMask) :=
  match st1.memDefs.find? x with
  | some (.bits m, loadAddr) =>
    if Nat.beq m n then
      tryAddr I st1 .default loadAddr fun aa1 =>
        tryAddr I st1 vh addr fun aa2 =>
          if aa1 == aa2 then
            tryArg I st1 [] (.bits n) other fun pb =>
              I.gpr.rmwMem n (op.toOpCode n) aa1 pb
          else none
    else none
  | _ => none

def tryRmwStore (I : Isa) (st1 : SymState I) (vh : VariantHint) :
    (t : Ty) → Arg VNat t → Arg VNat i64 → Option (List I.Directive × FlagMask)
  | .bits n, .var y, addr =>
    if !Nat.ble n 64 then none
    else
      match st1.defs.find? y with
      | some (.truncVar wWide n' a) =>
        if !(Nat.beq n' n && Nat.blt n wWide && Nat.ble wWide 64) then none
        else match st1.defs.find? a with
          | some df =>
            (rmwFact wWide df).bind fun (op, x, rhs) =>
              let tryZ (z : Nat) (other : Arg VNat (.bits wWide)) :=
                match st1.defs.find? z with
                | some (.zextVar m w' u) =>
                  if Nat.beq m n && Nat.beq w' wWide then
                    tryRmwHalf I st1 vh n op u (truncArgBits n other) addr
                  else none
                | _ => none
              tryZ x rhs <|>
                if op.isComm then
                  match rhs with
                  | .var z2 => tryZ z2 (.var x)
                  | .imm _ => none
                else none
          | none => none
      | some df =>
        (rmwFact n df).bind fun (op, x, rhs) =>
          tryRmwHalf I st1 vh n op x rhs addr <|>
            if op.isComm then
              match rhs with
              | .var z => tryRmwHalf I st1 vh n op z (.var x) addr
              | .imm _ => none
            else none
      | none => none
  | _, _, _ => none

def preferStoreImm (I : Isa) : (t : Ty) → Arg VNat t → Bool
  | .bits n, .imm c => I.gpr.preferStoreRegImm n (c.setWidth 64)
  | _, _ => false

def lowerStore (I : Isa) (st1 : SymState I) (vh : VariantHint) :
    (t : Ty) → Arg VNat t → Arg VNat i64 → Option (List I.Directive × SymState I)
  | .pair a b, v, addr =>
    (tryArg I st1 [] (.pair a b) v fun pa =>
      match pa with
      | .vec vs => tryAddr I st1 vh addr (I.vec.vstore (.pair a b) vs)
      | _ => none).map fun (c, clob) =>
      (c, { st1 with
            regs := killRegs I I.frame.scratch I.vec.vecScratch clob st1.regs
            memDefs := .empty
            zeroExt32 := killZeroExt I.frame.scratch st1.zeroExt32
            flags := killFlags I clob st1.flags
            scrConsts := []
            scrAddr := none })
  | .float f, v, addr =>
    (tryArg I st1 [] (.float f) v fun pa =>
      match pa with
      | .vec vs => tryAddr I st1 vh addr (I.vec.vstore (.float f) vs)
      | _ => none).map fun (c, clob) =>
      (c, { st1 with
            regs := killRegs I I.frame.scratch I.vec.vecScratch clob st1.regs
            memDefs := .empty
            zeroExt32 := killZeroExt I.frame.scratch st1.zeroExt32
            flags := killFlags I clob st1.flags
            scrConsts := []
            scrAddr := none })
  | t, v, addr =>
    if !isGprTy I t then none
    else
      let pReg := preferStoreImm I t v
      let st? := tryArgPref I st1 [] pReg t v fun pa => lowerStoreAddrScr I st1 vh t pa addr
      let rmw? := (tryRmwStore I st1 vh t v addr).map fun (c, cl) => (c, cl, [], none)
      (st? <|> rmw?).map fun (c, clob, scr, sa) =>
        (c, { st1 with
              regs := killRegs I I.frame.scratch [] clob st1.regs
              memDefs := .empty
              zeroExt32 := killZeroExt I.frame.scratch st1.zeroExt32
              flags := killFlags I clob st1.flags
              scrConsts := scr
              scrAddr := sa })

/-- `some (m, n, x)` when the operation is `sext m n (.var x)`. -/
def sextVar? : {sig ts : List Ty} → OpCode sig ts → Tup (Arg VNat) sig → Option (Nat × Nat × Nat)
  | _, _, .sext m n, (.var x, ()) => some (m, n, x)
  | _, _, _, _ => none

/-- `some x` when the operation is `cmp co (.var x) (.imm _)` or `cmp co (.imm _) (.var x)`. -/
def cmpVarImm? : {sig ts : List Ty} → OpCode sig ts → Tup (Arg VNat) sig → Option Nat
  | _, _, .cmp _ (.bits _) .bool _, (.var x, .imm _, ()) => some x
  | _, _, .cmp _ (.bits _) .bool _, (.imm _, .var x, ()) => some x
  | _, _, _, _ => none

/-- `true` when `op` (results from `nv'`, at `ip'`, no pre-step, not elided) lowers through a
memory-operand fusion (`tryFuseCmp`/`tryLoadSext`) in state `st`. -/
def fusesLoad {ts : List Ty} (I : Isa) (h : I.Hints) (st : SymState I) (nv' ip' : Nat)
    (op : Op VNat ts) : Bool :=
  (h.pre.find? ip').isNone && !(h.elide.getD ip' false) &&
    match resolveDsts I h ts nv' with
    | some dsts =>
      let vh := h.variant.getD ip' .default
      (tryFuseCmp I st vh op.code op.args dsts).isSome ||
        (tryLoadSext I st vh op.code op.args dsts).isSome
    | none => false

/-- Untrusted lookahead deferring `load t a` (var `nv`, at `ip`) to its memory-operand consumers:
an immediately following `sext m n (.var nv)` into the same register (`tryLoadSext`), or
`cmp (.var nv) imm` into a flag (`tryFuseCmp`) feeding a `jnz` whose one arm is such a `sext` and
whose other arm is a jump never mentioning `nv`. Soundness is checked by the consumers. -/
def loadSextNext {rs : List Ty} (I : Isa) (h : I.Hints) (nv ip : Nat) (st : SymState I) (t : Ty)
    (a : Arg VNat i64) (e : Expr VNat LNat rs) : Bool :=
  let st' := { st with memDefs := st.memDefs.insert nv (t, a) }
  let sextAt : Nat → Nat → Expr VNat LNat rs → Bool := fun ip' nv' e' =>
    match e' with
    | .let_ op _ =>
      match sextVar? op.code op.args with
      | some (_, _, x) =>
        Nat.beq x nv && h.dest.find? nv' == h.dest.find? nv && fusesLoad I h st' nv' ip' op
      | none => false
    | _ => false
  isGprTy I t && (sextAt (ip + 1) (nv + 1) e ||
    match e with
    | .let_ op k =>
      cmpVarImm? op.code op.args == some nv &&
        (match h.dest.find? (nv + 1) with | some (.flag _) => true | _ => false) &&
        fusesLoad I h st' (nv + 1) (ip + 1) op &&
        match k (Tup.levels _ (nv + 1)) with
        | .jnz (.var cx) tt ee =>
          Nat.beq cx (nv + 1) && (h.pre.find? (ip + 2)).isNone &&
            ((jumpAvoids h nv tt && sextAt (ip + 3) (nv + 2) ee) ||
              (jumpAvoids h nv ee && sextAt (ip + 4) (nv + 2) tt))
        | _ => false
    | _ => false)

def lowerLoad (I : Isa) (h : I.Hints) (nv ip : Nat) (st1 : SymState I) (t : Ty) (a : Arg VNat i64)
    (fuse : Bool := false) : Option (List I.Directive × SymState I) :=
  if h.elide.getD ip false || fuse then
    if isGprTy I t then
      some ([], { st1 with memDefs := st1.memDefs.insert nv (t, a) })
    else none
  else
    let vh := h.variant.getD ip .default
    match h.dest.find? nv with
    | some (.gpr d) =>
      if !(isAllocGpr I h.saved d && isGprTy I t) then none
      else
        (lowerLoadAddrScr I st1 vh t d a).map fun (c, clob, scr, sa) =>
        let isZ32 := I.gpr.zeroUpper32Load && tyEq t (.bits 32)
        let rl := if I.gpr.zeroExtLoad || isZ32 then RegLoc.gprZ d else .gpr d
        let zExt := killZeroExt (d :: I.frame.scratch) st1.zeroExt32
        let zExt1 := if isZ32 then d :: zExt else zExt
        (c, { st1 with
              regs := (.var nv, rl) :: killRegs I (d :: I.frame.scratch) [] clob st1.regs
              zeroExt32 := zExt1
              flags := killFlags I clob st1.flags
              scrConsts := scr
              scrAddr := killScrAddr [d] sa })
    | some (.vec vd) => (vecWidth? I t).bind fun w =>
      if !isAllocVec I vd then none
      else (tryAddr I st1 vh a (I.vec.vload t vd)).map fun (c, clob) =>
        (c, { st1 with
              regs := (.var nv, .vec vd) ::
                killRegs I I.frame.scratch (vd :: I.vec.vecScratch) clob st1.regs
              vecWidths := st1.vecWidths.insert nv w
              zeroExt32 := killZeroExt I.frame.scratch st1.zeroExt32
              flags := killFlags I clob st1.flags
              scrConsts := []
              scrAddr := none })
    | _ => none

def lowerRoAddr (I : Isa) (h : I.Hints) (nv : Nat) (st1 : SymState I) (sym : Sym) :
    Option (List I.Directive × SymState I) :=
  match I.frame.roAddr? with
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

/-- `true` when target `I` elides the stack frame completely for a 0-slot leaf function.
Checks `E.callees.isEmpty && tables.isEmpty` so functions with `callTable` (even an empty
target list) never elide their stack frame. -/
def isZeroLeaf (I : Isa) (h : I.Hints) (E : Ext) (tables : List CallTable := []) : Bool :=
  I.frame.leafZeroFrame && Nat.beq h.totalSlots 0 && E.callees.isEmpty && tables.isEmpty &&
    !E.hasStackAlloc

/-- Effective frame byte size (0 for a zero-frame leaf, else `I.frame.frameSize h.totalSlots`). -/
def effFrame (I : Isa) (h : I.Hints) (E : Ext) (tables : List CallTable := []) : Nat :=
  if isZeroLeaf I h E tables then 0 else I.frame.frameSize h.totalSlots

/-- Function prologue directives (`[]` for a zero-frame leaf). -/
def fnPrologue (I : Isa) (h : I.Hints) (E : Ext) (tables : List CallTable := []) :
    List I.Directive :=
  if isZeroLeaf I h E tables then [] else (I.frame.prologue h.totalSlots).1

/-- Function epilogue directives (`[]` for a zero-frame leaf). -/
def fnEpilogue (I : Isa) (h : I.Hints) (E : Ext) (tables : List CallTable := []) :
    List I.Directive :=
  if isZeroLeaf I h E tables then [] else (I.frame.epilogue h.totalSlots).1

/-- Combined prologue + callee-save directives (`[]` for a zero-frame leaf). Uses fused
`enterFn?` when both `enterFn?` and `leaveFn?` are provided by `I.frame` (`E3`). -/
def fnPrologueSave (I : Isa) (h : I.Hints) (E : Ext) (tables : List CallTable := []) :
    List I.Directive :=
  if isZeroLeaf I h E tables then []
  else match I.frame.enterFn?, I.frame.leaveFn? with
    | some pro, some _ => (pro h.frameLocalSlots h.saved).1
    | _, _ => (I.frame.prologue h.totalSlots).1 ++ saveCs I h.frameLocalSlots h.saved

/-- Combined callee-restore + epilogue directives (`[]` for a zero-frame leaf). Uses fused
`leaveFn?` when both `enterFn?` and `leaveFn?` are provided by `I.frame` (`E3`). -/
def fnRestoreEpilogue (I : Isa) (h : I.Hints) (E : Ext) (tables : List CallTable := []) :
    List I.Directive :=
  if isZeroLeaf I h E tables then []
  else match I.frame.enterFn?, I.frame.leaveFn? with
    | some _, some epi => (epi h.frameLocalSlots h.saved).1
    | _, _ => restoreCs I h.frameLocalSlots h.saved ++ (I.frame.epilogue h.totalSlots).1

def lowerTail {ts : List Ty} (I : Isa) (h : I.Hints) (E : Ext) (st1 : SymState I)
    (mc tail : List I.Directive)
    (args : Tup (Arg VNat) ts) (locs : Tup (AbiReg I.Reg I.VReg) ts) (nv nl ip : Nat)
    (tables : List CallTable := []) (usesYmm : Bool := false) : Res I :=
  match abiTargets I args locs with
  | none => .error "tail: imm"
  | some tgts => match shuffle I h.nslots h.saved st1 tgts (h.deadFlags.getD ip false) with
    | none => .error "tail: shuffle"
    | some (sc, st') =>
      .ok (mc ++ sc ++ canonAbiCode I locs (abiSkips I st'.regs st'.zeroExt32 args locs) ++
        I.frame.epilogueVzero (usesYmm && abiVecs128Ok ts) ++
        fnRestoreEpilogue I h E tables ++ tail, nv, nl, ip + 1)

/-- Lookahead deferring `.cmp` against `0`/bit-test feeding a single-use `.jnz` via
`I.gpr.cmpZeroJcc` / `I.gpr.testJcc`. Single-use-ness (the flag is dead in both `jnz` arms) is read
in O(1) from the untrusted `h.deferJnz` hint (computed natively by `deferScan`) instead of
re-walking both arms with `exprFreeOfVar` inside the kernel (O(size²) per function). A wrong hint
can only change the `df` flag passed to `lowerOp`, which the lowering proofs treat as opaque. -/
def deferJnzNext {rs : List Ty} (I : Isa) (h : I.Hints) (fn : Sym) (nv nl ip : Nat)
    (st1 : SymState I) {ts : List Ty} (op : Op VNat ts) (k' : Expr VNat LNat rs) : Bool :=
  match ts, k' with
  | [.bool], .jnz (.var cx) _ _ =>
    Nat.beq cx nv && h.deferJnz.getD ip false &&
      match lowerOp I h nv ip st1 op true with
      | some (_, st2) =>
        match stepPre I h (ip + 1) st2 with
        | some (_, stAfter) =>
          match findJnzCond I h.nslots stAfter nv with
          | some (.flag _) => true
          | some (.cmpZero co w r) => (I.gpr.cmpZeroJcc co w r (lname fn nl)).isSome
          | some (.cmpZeroMem co w _ aa cc) =>
            h.dest.find? nv != some (.flag cc) ||
              (I.gpr.cmpZeroMemJcc?.bind fun f => f co w aa (lname fn nl)).isSome
          | some (.cmpZeroMemZext co w _ rb ri sc d cc) =>
            h.dest.find? nv != some (.flag cc) ||
              (I.gpr.cmpZeroMemZextIdxJcc?.bind fun f => f co w rb ri sc d (lname fn nl)).isSome
          | some (.cmpZeroFlag _ _ _ _ cc) => h.dest.find? nv != some (.flag cc)
          | some (.testImm neg w r mask) => (I.gpr.testJcc neg w r mask (lname fn nl)).isSome
          | _ => false
        | none => false
      | none => false
  | _, _ => false

def isLeaDeferCand {sig ts : List Ty} (shr : Bool) (selNeg : Bool := false)
    (_mulAdd : Bool := false) (code : OpCode sig ts) : Bool :=
  match ts, code with
  | [.bits w], .shl (.bits _) => Nat.beq w 32 || Nat.beq w 64
  | [.bits w], .add (.bits _) | [.bits w], .sub (.bits _) =>
    Nat.beq w 32 || Nat.beq w 64 || (selNeg && [8, 16].contains w)
  | [.bits w], .lshr (.bits _) | [.bits w], .ashr (.bits _) | [.bits w], .and (.bits _) =>
    shr && (Nat.beq w 32 || Nat.beq w 64)
  | [.bits _], .trunc w srcW =>
    shr && (Nat.beq w 32 || Nat.beq w 64) && Nat.blt 0 srcW && Nat.blt srcW w
  | [.bits 64], .zext 32 64 => true
  | [.bits w], .neg (.bits _) | [.bits w], .not (.bits _) | [.bits w], .xor (.bits _) =>
    selNeg && [8, 16, 32, 64].contains w
  | [.bits w], .mul (.bits _) => Nat.beq w 32 || Nat.beq w 64
  | _, _ => false

/-- Lookahead deferring shift/add/sub arithmetic feeding a single-use `tryLeaArith` consumer.
Single-use-ness (`nv` dead in the continuation after the consumer) is read in O(1) from the
untrusted `h.deferLea` hint (computed natively by `deferScan`) instead of an in-kernel
`exprFreeOfVar` walk of the rest of the block. -/
def deferLeaNext {rs : List Ty} (I : Isa) (h : I.Hints) (nv ip : Nat)
    (st1 : SymState I) {ts : List Ty} (op : Op VNat ts) (k' : Expr VNat LNat rs) : Bool :=
  if !isLeaDeferCand I.gpr.deferShiftAlu I.gpr.selectNeg?.isSome I.gpr.mulAdd?.isSome op.code
  then false
  else
    match ts, k' with
    | [_], .let_ (ts := ts2) op2 _k2 =>
      match recordDefC I.gpr.addrCse st1.defs op.code op.args with
      | some df =>
        match stepPre I h (ip + 1) { st1 with defs := st1.defs.insert nv df } with
        | some (_, stAfter) =>
          match resolveDsts I h ts2 (nv + 1) with
          | some dsts2 =>
            ((tryLeaArith I stAfter op2.code op2.args dsts2).isSome ||
              (tryShiftCmpFuse I stAfter op2.code op2.args dsts2).isSome ||
              (trySelectNeg I stAfter op2.code op2.args dsts2).isSome ||
              (tryMulAdd I stAfter op2.code op2.args dsts2).isSome) &&
              h.deferLea.getD ip false
          | none => false
        | none => false
      | none => false
    | _, _ => false

mutual
/-- Label-aware variable-freedom check (mirroring `denote` label levels `nl`). -/
def exprFreeOfVarL {I : Isa} (h : I.Hints) (x : Nat) {rs : List Ty} :
    Expr VNat LNat rs → Nat → Nat → Bool
  | .let_ (ts := ts) op k, nv, nl =>
    !argsHaveVar op.args x && exprFreeOfVarL h x (k (Tup.levels ts nv)) (nv + ts.length) nl
  | .roAddr _ k, nv, nl =>
    exprFreeOfVarL h x (k nv) (nv + 1) nl
  | .load _ a k, nv, nl =>
    !argHasVar a x && exprFreeOfVarL h x (k nv) (nv + 1) nl
  | .store v a k, nv, nl =>
    !argHasVar v x && !argHasVar a x && exprFreeOfVarL h x k nv nl
  | .call (bs := bs) _ args k _, nv, nl =>
    !argsHaveVar args x && exprFreeOfVarL h x (k (Tup.levels bs nv)) (nv + bs.length) nl
  | .callTable (bs := bs) _ idx args k, nv, nl =>
    !argHasVar idx x && !argsHaveVar args x &&
      exprFreeOfVarL h x (k (Tup.levels bs nv)) (nv + bs.length) nl
  | .stackalloc _ _ _ _, _, _ => false
  | .jnz c t e, nv, nl =>
    !argHasVar c x && exprFreeOfVarL h x t nv nl && exprFreeOfVarL h x e nv nl
  | .jump j args, _, _ =>
    !argsHaveVar args x &&
      match h.entry.find? j with
      | some en => en.live.all fun (sa, _) => !symArgEq sa (.var x)
      | none => true
  | .ret vs, _, _ => !argsHaveVar vs x
  | .exit _ args, _, _ => !argsHaveVar args x
  | .hlt, _, _ => true
  | .group (sig := sig) bodies k, nv, nl =>
    let ls := Tup.levels sig nl
    exprFreeOfVarL h x (k ls) nv (nl + sig.length) &&
      blocksFreeOfVarL h x (bodies ls) nv (nl + sig.length)

def blocksFreeOfVarL {I : Isa} (h : I.Hints) (x : Nat) {rs : List Ty} :
    {sig : List (List Ty)} → Blocks VNat LNat rs sig → Nat → Nat → Bool
  | _, .nil, _, _ => true
  | _, .cons (ts := ts) b bs, nv, nl =>
    exprFreeOfVarL h x (b (Tup.levels ts nv)) (nv + ts.length) nl && blocksFreeOfVarL h x bs nv nl
end

/-- Check if `op` is `lshr/ashr (.bits w) (.var x) (.imm (w - 1))` with `w ∈ {32, 64}`. -/
def signShiftVar? {ts : List Ty} (op : Op VNat ts) : Option (Nat × Nat) :=
  let { sig := _, code, args } := op
  match ts, code, args with
  | [.bits w], .lshr (.bits _), (.var x, .imm k, ())
  | [.bits w], .ashr (.bits _), (.var x, .imm k, ()) =>
    if (Nat.beq w 32 || Nat.beq w 64) && Nat.beq (k.toNat + 1) w then some (w, x) else none
  | _, _, _ => none

/-- Extra x64-only single-use deferral for:
1) `cmp (eq/ne) (and x 1) 0` feeding `trySelectBitMask` (`and $1; neg [; or $1]`);
2) `ofBool 64 b` feeding `tryAddCarry` (`adcq/sbbq $0 / $-1`);
3) `lshr/ashr x (w-1)` feeding `cmp (eq/ne) t 0; jnz` (`test %x, %x; js/jns`). -/
def deferExtraNext {rs : List Ty} (I : Isa) (h : I.Hints) (fn : Sym) (nv nl ip : Nat)
    (st1 : SymState I) {ts : List Ty} (op : Op VNat ts) (k' : Expr VNat LNat rs) : Bool :=
  if I.gpr.moviDeadFlags?.isNone && I.gpr.bitfield?.isNone then false
  else
    match ts, k' with
    | [.bool], .let_ (ts := ts2) op2 k2 =>
      match recordBoolDef st1.defs op.code op.args with
      | some df@(.testBitVar _ _ _ mask) =>
        if I.gpr.bitfield?.isNone && mask != 1#64 then false
        else match stepPre I h (ip + 1) { st1 with defs := st1.defs.insert nv df } with
          | some (_, stAfter) =>
            match resolveDsts I h ts2 (nv + 1) with
            | some dsts2 =>
              (trySelectBitMask I stAfter op2.code op2.args dsts2).isSome &&
                exprFreeOfVarL h nv (k2 (Tup.levels ts2 (nv + 1))) (nv + 1 + ts2.length) nl
            | none => false
          | none => false
      | _ => false
    | [.bits w0], .let_ (ts := ts2) op2 k2 =>
      if I.gpr.moviDeadFlags?.isNone then false
      else
      let ofBoolDefer :=
        if !Nat.beq w0 64 then false
        else match recordDefC I.gpr.addrCse st1.defs op.code op.args with
          | some df@(.ofBoolVar 64 _) =>
            match stepPre I h (ip + 1) { st1 with defs := st1.defs.insert nv df } with
            | some (_, stAfter) =>
              match resolveDsts I h ts2 (nv + 1) with
              | some dsts2 =>
                (tryAddCarry I stAfter op2.code op2.args dsts2).isSome &&
                  exprFreeOfVarL h nv (k2 (Tup.levels ts2 (nv + 1))) (nv + 1 + ts2.length) nl
              | none => false
            | none => false
          | _ => false
      let signShiftDefer :=
        match ts2, signShiftVar? op with
        | [.bool], some (w, x) =>
          match k2 (Tup.levels [.bool] (nv + 1)) with
          | .jnz (.var cx) t e =>
            Nat.beq cx (nv + 1) && h.deferJnz.getD (ip + 1) false &&
              preEmpty h (ip + 1) && preEmpty h (ip + 2) &&
              match recordDefC I.gpr.addrCse st1.defs op.code op.args with
              | some df =>
                let defs1 := st1.defs.insert nv df
                match recordBoolDef defs1 op2.code op2.args with
                | some (.testBitVar neg w' x' mask') =>
                  Nat.beq w' w && Nat.beq x' x && mask' == (1#64 <<< (w - 1)) &&
                    match findGprFor I true st1.regs (.var x) with
                    | some rx =>
                      (I.gpr.testJcc neg w rx (1#w <<< (w - 1)) (lname fn nl)).isSome &&
                        exprFreeOfVarL h nv t (nv + 2) (nl + 1) &&
                        exprFreeOfVarL h nv e (nv + 2) (nl + 1)
                    | none => false
                | _ => false
              | none => false
          | _ => false
        | _, _ => false
      ofBoolDefer || signShiftDefer
    | _, _ => false

/-- Accumulator of `deferScan`: `(deferJnz, deferLea)` hint tries. -/
abbrev DeferAcc := Trie Bool × Trie Bool

mutual
/-- Untrusted prepass computing `Hints.deferJnz` / `Hints.deferLea`, i.e. exactly the
`exprFreeOfVar` lookaheads `deferJnzNext` / `deferLeaNext` used to re-walk inside the kernel
(O(size²) per function):
* at every `let [.bool] …; jnz (.var nv) t e` site, whether `nv` is dead in both arms;
* at every `let [_] op …; let op2 k2` site with `isLeaDeferCand op.code`, whether `nv` is dead in
  the continuation `k2`.
Both are keyed by the first `let`'s `ip`; the walk follows `(nv, nl, ip)` exactly like
`exprIpCount` / `lowerExpr`. Returns `(acc, nv', nl', ip')`. -/
def deferScan {I : Isa} (h : I.Hints) {rs : List Ty} :
    Expr VNat LNat rs → Nat → Nat → Nat → DeferAcc → DeferAcc × Nat × Nat × Nat
  | .let_ (ts := ts) op k, nv, nl, ip, acc =>
    let k' := k (Tup.levels ts nv)
    let accJ := match ts, k' with
      | [.bool], .jnz (.var cx) t e =>
        if Nat.beq cx nv && exprFreeOfVar h nv t (nv + 1) && exprFreeOfVar h nv e (nv + 1) then
          acc.1.insert ip true
        else acc.1
      | _, _ => acc.1
    let accL := if !isLeaDeferCand I.gpr.deferShiftAlu I.gpr.selectNeg?.isSome
        I.gpr.mulAdd?.isSome op.code then
      acc.2 else
      match ts, k' with
      | [_], .let_ (ts := ts2) _ k2 =>
        if exprFreeOfVar h nv (k2 (Tup.levels ts2 (nv + 1))) (nv + 1 + ts2.length) then
          acc.2.insert ip true
        else acc.2
      | _, _ => acc.2
    deferScan h k' (nv + ts.length) nl (ip + 1) (accJ, accL)
  | .roAddr _ k, nv, nl, ip, acc => deferScan h (k nv) (nv + 1) nl (ip + 1) acc
  | .load _ _ k, nv, nl, ip, acc => deferScan h (k nv) (nv + 1) nl (ip + 1) acc
  | .store _ _ k, nv, nl, ip, acc => deferScan h k nv nl (ip + 1) acc
  | .call (bs := bs) _ _ k _, nv, nl, ip, acc =>
    deferScan h (k (Tup.levels bs nv)) (nv + bs.length) nl (ip + 1) acc
  | .callTable (bs := bs) _ _ _ k, nv, nl, ip, acc =>
    deferScan h (k (Tup.levels bs nv)) (nv + bs.length) nl (ip + 1) acc
  | .stackalloc _ _ (ts := ts) body k, nv, nl, ip, acc =>
    let (acc1, nv1, nl1, ip1) := deferScan h (body nv nl) (nv + 1) (nl + 1) (ip + 1) acc
    deferScan h (k (Tup.levels ts nv1)) (nv1 + ts.length) nl1 ip1 acc1
  | .jnz (.imm b) t e, nv, nl, ip, acc =>
    if b then deferScan h t nv nl (ip + 1) acc else deferScan h e nv nl (ip + 1) acc
  | .jnz (.var _) t e, nv, nl, ip, acc =>
    let (acc1, nv1, nl1, ip1) := deferScan h e nv (nl + 1) (ip + 1) acc
    deferScan h t nv1 nl1 ip1 acc1
  | .jump _ _, nv, nl, ip, acc | .ret _, nv, nl, ip, acc | .exit _ _, nv, nl, ip, acc
  | .hlt, nv, nl, ip, acc => (acc, nv, nl, ip + 1)
  | .group (sig := sig) bodies k, nv, nl, ip, acc =>
    let ls := Tup.levels sig nl
    let (acc1, nv1, nl1, ip1) := deferScan h (k ls) nv (nl + sig.length) ip acc
    deferScanBlocks h (bodies ls) nv1 nl1 ip1 acc1

def deferScanBlocks {I : Isa} (h : I.Hints) {rs : List Ty} :
    {sig : List (List Ty)} → Blocks VNat LNat rs sig → Nat → Nat → Nat → DeferAcc →
      DeferAcc × Nat × Nat × Nat
  | _, .nil, nv, nl, ip, acc => (acc, nv, nl, ip)
  | _, .cons (ts := ts) b bs, nv, nl, ip, acc =>
    let (acc1, nv1, nl1, ip1) := deferScan h (b (Tup.levels ts nv)) (nv + ts.length) nl ip acc
    deferScanBlocks h bs nv1 nl1 ip1 acc1
end

/-- Fill `h.deferJnz` / `h.deferLea` for `f` (the mid-end function later passed to `lowerFn`). -/
def addDeferHints {I : Isa} (h : I.Hints) (f : Fn) : I.Hints :=
  let r := deferScan h (f.body VNat LNat (Tup.levels f.as 0)) f.as.length 0 0 (.empty, .empty)
  { h with deferJnz := r.1.1, deferLea := r.1.2 }

def blockTrampoline? {rs : List Ty} (I : Isa) (h : I.Hints)
    (defs : Trie DefFact) (vw : Trie SlotWidth)
    (lid nv ip : Nat) {ts : List Ty} (b : Tup VNat ts → Expr VNat LNat rs) : Option Nat :=
  match h.entry.find? lid with
  | none => none
  | some en =>
    if !entryScopeOk nv en then none
    else match buildEntryBaseZ I h.nslots vw en.live en.liveZ
        { regs := [], slots := .empty, defs := defs, vecWidths := vw } with
      | none => none
      | some baseSt =>
        match bindBlockParamsZ I h.nslots ts en.ploc en.plocZ nv baseSt with
        | none => none
        | some initSt =>
          match b (Tup.levels ts nv) with
          | .jump j' args' =>
            match stepPre I h ip initSt, h.entry.find? j' with
            | some ([], st1), some en' =>
              match jumpTargets I args' en'.ploc with
              | none => none
              | some argTgts =>
                let tgts := en'.live ++ argTgts
                if !(tgts.all fun (_, loc) => jumpLocOk I h.nslots loc) then none
                else match shuffle I h.nslots h.saved st1 tgts with
                  | some ([], st2) => if entryZOk I st2 en' argTgts then some j' else none
                  | _ => none
            | _, _ => none
          | _ => none

def collectRawFwds {rs : List Ty} (I : Isa) (h : I.Hints)
    (defs : Trie DefFact) (vw : Trie SlotWidth)
    (fwd : Trie Nat) (fwdTgts : Trie Bool) :
    {sig : List (List Ty)} → Blocks VNat LNat rs sig → Nat → Nat → Nat → Nat →
    Trie Nat → List Nat → Trie Nat × List Nat
  | _, .nil, _, _, _, _, raw, lids => (raw, lids)
  | _, .cons (ts := ts) b bs, lid, nv, nl, ip, raw, lids =>
    let raw1_lids :=
      if (fwd.find? lid).isNone && !(fwdTgts.getD lid false) then
        match blockTrampoline? I h defs vw lid nv ip b with
        | some j' => (raw.insert lid j', lid :: lids)
        | none => (raw, lids)
      else (raw, lids)
    let (nv1, nl1, d) := exprIpCount (b (Tup.levels ts nv)) (nv + ts.length) nl
    collectRawFwds I h defs vw fwd fwdTgts bs (lid + 1) nv1 nl1 (ip + d) raw1_lids.1 raw1_lids.2

def resolveTrampoline (raw fwd : Trie Nat) : Nat → Nat → Option Nat
  | 0, _ => none
  | fuel + 1, cur =>
    match raw.find? cur with
    | none => some (fwd.getD cur cur)
    | some nxt => resolveTrampoline raw fwd fuel nxt

def findGroupFwds {rs : List Ty} (I : Isa) (h : I.Hints) (st : SymState I)
    {sig : List (List Ty)} (bodies : Blocks VNat LNat rs sig)
    (k : Expr VNat LNat rs) (nv nl ip : Nat)
    (fwd : Trie Nat) (fwdTgts : Trie Bool) : Trie Nat × Trie Bool :=
  let (nv1, nl1, d) := exprIpCount k nv (nl + sig.length)
  let (raw, lids) :=
    collectRawFwds I h st.defs st.vecWidths fwd fwdTgts bodies nl nv1 nl1 (ip + d) .empty []
  lids.foldl
    (fun (f, ft) lid =>
      match resolveTrampoline raw fwd (sig.length + 1) lid with
      | some m =>
        if (raw.find? m).isNone && (fwd.find? m).isNone && m != lid then
          (f.insert lid m, ft.insert m true)
        else (f, ft)
      | none => (f, ft))
    (fwd, fwdTgts)

def ccmpKillState (I : Isa) (st : SymState I) (cl : FlagMask) : SymState I :=
  { st with
    regs := killRegs I I.frame.scratch [] cl st.regs
    zeroExt32 := killZeroExt I.frame.scratch st.zeroExt32
    flags := none
    scrConsts := []
    scrAddr := none }

def ccmpStartCond? (I : Isa) (cond : JnzCond I) :
    Option (I.Cond × List I.Directive × FlagMask × Bool) :=
  match cond with
  | .flag cc => some (cc, [], FlagMask.none, false)
  | .cmpZero co w r =>
    (I.gpr.condOfCmp? co).bind fun cc =>
      (I.gpr.op (.cmp co (.bits w)) (.gpr r, .imm 0#w, ()) (.flag cc, ()) .default).map
        fun (c, cl) => (cc, c, cl, true)
  | .cmpZeroFlag co w _ r _ =>
    (I.gpr.condOfCmp? co).bind fun cc =>
      (I.gpr.op (.cmp co (.bits w)) (.gpr r, .imm 0#w, ()) (.flag cc, ()) .default).map
        fun (c, cl) => (cc, c, cl, false)
  | _ => none

def ccmpStepArm? {rs : List Ty} (I : Isa) (h : I.Hints) (ipJump : Nat)
    (st : SymState I) (targetJ : Nat) (brCond : I.Cond) (coStep : CmpOp)
    {w : Nat} (a b : Arg VNat (.bits w)) (jumpArm : Expr VNat LNat rs) :
    Option (List I.Directive × SymState I × I.Cond × Bool) :=
  if !preEmpty h ipJump then none
  else (ccmpPickStep I st brCond coStep a b).bind fun (dstCond, code, cl, isNonCb) =>
    let st1 := ccmpKillState I st cl
    match zeroMoveJump? I h ipJump st1 jumpArm with
    | some j => if Nat.beq j targetJ then some (code, st1, dstCond, isNonCb) else none
    | none => none

def ccmpPickArms? {rs : List Ty} (I : Isa) (h : I.Hints) (nv nl ipJnz : Nat)
    (st : SymState I) (targetJ : Nat) (brCond : I.Cond) (co : CmpOp)
    {w : Nat} (a b : Arg VNat (.bits w)) (t e : Expr VNat LNat rs) :
    Option (List I.Directive × SymState I × I.Cond × Bool × Bool × Nat × Nat) :=
  ((ccmpStepArm? I h (jnzIpT nv nl ipJnz t e) st targetJ brCond co a b t).map
    fun (c, st1, dst, ncb) => (c, st1, dst, ncb, true, ipJnz + 1, 1)) <|>
  ((ccmpStepArm? I h (ipJnz + 1) st targetJ brCond co.neg a b e).map
    fun (c, st1, dst, ncb) => (c, st1, dst, ncb, false, ipJnz + 2, 0))

def ccmpCanStep? {rs : List Ty} (I : Isa) (h : I.Hints) (nv nl ip : Nat)
    (st : SymState I) (targetJ : Nat) (brCond : I.Cond) (reqNonCb : Bool := false) :
    Expr VNat LNat rs → Bool
  | .let_ (ts := [.bool]) op k =>
    match k (Tup.levels [.bool] nv) with
    | .jnz (.var cx) t e =>
      match ccmpAsCmp? op.code op.args with
      | some ⟨_, co, a, b⟩ =>
        Nat.beq cx nv && h.deferJnz.getD ip false && preEmpty h ip && preEmpty h (ip + 1) &&
          match ccmpPickArms? I h (nv + 1) nl (ip + 1) st targetJ brCond co a b t e with
          | some (_, _, _, ncb, _, _, _) => !reqNonCb || ncb
          | none => false
      | none => false
    | _ => false
  | .jnz (.var cx) t e =>
    preEmpty h ip &&
      match st.defs.find? cx with
      | some (.cmpZeroVar co w y) =>
        match ccmpPickArms? I h nv nl ip st targetJ brCond co (.var y) (.imm 0#w) t e with
        | some (_, _, _, ncb, _, _, _) => !reqNonCb || ncb
        | none => false
      | _ => false
  | _ => false

def ccmpStart? {rs : List Ty} (I : Isa) (h : I.Hints) (nv nl ip : Nat)
    (st1 : SymState I) (cond : JnzCond I) (t e : Expr VNat LNat rs) :
    Option (List I.Directive × SymState I × I.Cond × Nat × Bool × Nat × Nat) :=
  if I.gpr.ccmp?.isNone then none
  else (ccmpStartCond? I cond).bind fun (cc0, c0, cl0, reqNonCb) =>
    let st0 := ccmpKillState I st1 cl0
    let tryDir (wantTrue : Bool) (jumpArm restArm : Expr VNat LNat rs)
        (ipJump ipRest ipExtra0 : Nat) :=
      if !preEmpty h ipJump then none
      else match zeroMoveJump? I h ipJump st0 jumpArm with
        | some targetJ =>
          if !ccmpTargetNoFlag I h targetJ then none
          else
            let br0 := if wantTrue then cc0 else I.gpr.negCond cc0
            if ccmpCanStep? I h nv (nl + 1) ipRest st0 targetJ br0 reqNonCb restArm then
              some (c0, st0, br0, targetJ, wantTrue, ipRest, ipExtra0)
            else none
        | none => none
    tryDir true t e (jnzIpT nv nl ip t e) (ip + 1) 1 <|>
      tryDir false e t (ip + 1) (ip + 2) 0

def ccmpTailJcc? {rs : List Ty} (I : Isa) (h : I.Hints) (fn : Sym) (nv nl ip ipEx : Nat)
    (st1 : SymState I) (br1 : I.Cond) (targetJ : Nat) (ft : Option Nat) (fwd : Trie Nat)
    (rest : Expr VNat LNat rs) : Option (List I.Directive × Nat × Nat × Nat) :=
  if ft == some (tgtLab fwd targetJ) then
    (zeroMoveJump? I h ip st1 rest).map fun j' =>
      (I.gpr.jcc (I.gpr.negCond br1) (lname fn (tgtLab fwd j')), nv, nl, ip + 1 + ipEx)
  else none

def finishCcmpTail (I : Isa) (fn : Sym) (brCond : I.Cond) (targetJ : Nat)
    (fwd : Trie Nat) (ipExtra : Nat) : Res I → Res I
  | .error err => .error err
  | .ok (cRest, nv', nl', ip') =>
    .ok (I.gpr.jcc brCond (lname fn (tgtLab fwd targetJ)) ++ cRest, nv', nl', ip' + ipExtra)

mutual
def lowerExpr (I : Isa) (h : I.Hints) (E : Ext) (fn : Sym) {rs : List Ty}
    (expr : Expr VNat LNat rs) (nv nl ip : Nat) (st : SymState I) (ft : Option Nat)
    (fwd : Trie Nat := .empty) (fwdTgts : Trie Bool := .empty)
    (tables : List CallTable := []) (usesYmm : Bool := false) (spCur : Nat := 0) : Res I :=
  match expr with
  | .let_ (ts := ts) op k =>
    match stepPre I h ip st with
    | none => .error "let: pre"
    | some (mc, st1) =>
      let k' := k (Tup.levels ts nv)
      let df := deferJnzNext I h fn nv nl ip st1 op k' || deferLeaNext I h nv ip st1 op k' ||
        deferExtraNext I h fn nv nl ip st1 op k'
      match lowerOp I h nv ip st1 op df (h.mulHiIps.getD ip false) with
      | none => .error "let: op"
      | some (c, st2) =>
        prepend (mc ++ c)
          (lowerExpr I h E fn k' (nv + ts.length) nl (ip + 1) st2 ft fwd fwdTgts tables
            usesYmm spCur)
  | .roAddr sym k =>
    match stepPre I h ip st with
    | none => .error "roAddr: pre"
    | some (mc, st1) =>
      match lowerRoAddr I h nv st1 sym with
      | none => .error "roAddr: target/dst"
      | some (c, st2) =>
        prepend (mc ++ c)
          (lowerExpr I h E fn (k nv) (nv + 1) nl (ip + 1) st2 ft fwd fwdTgts tables
            usesYmm spCur)
  | .load t a k =>
    match stepPre I h ip st with
    | none => .error "load: pre"
    | some (mc, st1) =>
      match lowerLoad I h nv ip st1 t a (loadSextNext I h nv ip st1 t a (k nv)) with
      | none => .error "load: dst/addr"
      | some (c, st2) =>
        prepend (mc ++ c)
          (lowerExpr I h E fn (k nv) (nv + 1) nl (ip + 1) st2 ft fwd fwdTgts tables
            usesYmm spCur)
  | .store (t := t) v a k =>
    match stepPre I h ip st with
    | none => .error "store: pre"
    | some (mc, st1) => match lowerStore I st1 (h.variant.getD ip .default) t v a with
      | none => .error "store: op/addr"
      | some (c, st2) =>
        prepend (mc ++ c)
          (lowerExpr I h E fn k nv nl (ip + 1) st2 ft fwd fwdTgts tables usesYmm spCur)
  | .call f (as := as) (bs := bs) args k _ =>
    match stepPre I h ip st with
    | none => .error "call: pre"
    | some (mc, st1) =>
      if !calleeAllowed E f as bs then .error "call: callee"
      else match I.assignArgs as, I.assignRets bs with
        | some argLocs, some retLocs => match abiTargets I args argLocs with
          | none => .error "call: imm"
          | some tgts => match shuffle I h.nslots h.saved st1 tgts (h.deadFlags.getD ip false) with
            | none => .error "call: shuffle"
            | some (sc, st2) => match bindAbiParams I retLocs nv (afterCallState I h.saved st2) with
              | none => .error "call: ret bind"
              | some st4 =>
                prepend (mc ++ sc ++
                    canonAbiCode I argLocs (abiSkips I st2.regs st2.zeroExt32 args argLocs) ++
                    I.frame.preCallVzero (usesYmm && abiVecs128Ok as) ++
                    I.frame.call f)
                  (lowerExpr I h E fn (k (Tup.levels bs nv)) (nv + bs.length) nl (ip + 1) st4 ft
                    fwd fwdTgts tables usesYmm spCur)
        | _, _ => .error "call: abi"
  | .callTable tbl (as := as) (bs := bs) idx args k =>
    match stepPre I h ip st with
    | none => .error "callTable: pre"
    | some (mc, st1) =>
      match I.frame.callIdxReg? with
      | none => .error "callTable: target"
      | some idxReg =>
        if !(I.isLegalTy i32 && tables.any (CallTable.beq tbl) &&
            tbl.targets.all (fun f => calleeAllowed E f as bs)) then
          .error "callTable: table"
        else match I.assignArgs as, I.assignRets bs, toSymArg I i32 idx with
          | some argLocs, some retLocs, some idxSa => match abiTargets I args argLocs with
            | none => .error "callTable: imm"
            | some tgts =>
              match shuffle I h.nslots h.saved st1 ((idxSa, .gpr idxReg) :: tgts)
                  (h.deadFlags.getD ip false) with
              | none => .error "callTable: shuffle"
              | some (sc, st2) =>
                match bindAbiParams I retLocs nv (afterCallState I h.saved st2) with
                | none => .error "callTable: ret bind"
                | some st4 =>
                  let idxCanon :=
                    if abiHeld I st2.regs st2.zeroExt32 i32 idxReg idxSa then []
                    else (I.frame.canonAbi i32 idxReg).1
                  prepend (mc ++ sc ++
                      canonAbiCode I argLocs (abiSkips I st2.regs st2.zeroExt32 args argLocs) ++
                      idxCanon ++ I.frame.preCallVzero (usesYmm && abiVecs128Ok as) ++
                      I.frame.callTable tbl.name idxReg)
                    (lowerExpr I h E fn (k (Tup.levels bs nv)) (nv + bs.length) nl (ip + 1) st4 ft
                      fwd fwdTgts tables usesYmm spCur)
          | _, _, _ => .error "callTable: abi"
  | .stackalloc size align (ts := ts) body k =>
    match stepPre I h ip st with
    | none => .error "stackalloc: pre"
    | some (mc, st1) =>
      match I.frame.spOff? with
      | none => .error "stackalloc: target"
      | some spOffFn =>
        if !(E.hasStackAlloc && checkStackAllocOk size align && I.isLegalTy i64) then
          .error "stackalloc: ok"
        else
          let relOff := stackAlignUp spCur align
          let spNext := relOff + size
          if !Nat.ble spNext h.allocBytes then .error "stackalloc: bounds"
          else match h.dest.find? nv with
            | some (.gpr rd) =>
              if !(isAllocGpr I h.saved rd && !(I.frame.scratch.contains rd) &&
                  rd != I.frame.sp) then .error "stackalloc: dst"
              else
                let exitLbl := nl
                match h.entry.find? exitLbl with
                | none => .error "stackalloc: entry"
                | some en =>
                  if !entryScopeOk nv en then .error "stackalloc: scope"
                  else
                    let stBody : SymState I :=
                      { st1 with
                        regs := (.var nv, .gpr rd) ::
                          killRegs I (rd :: I.frame.scratch) [] FlagMask.none st1.regs
                        memDefs := .empty
                        zeroExt32 := killZeroExt (rd :: I.frame.scratch) st1.zeroExt32
                        flags := none, scrConsts := [], scrAddr := none }
                    match lowerExpr I h E fn (body nv exitLbl) (nv + 1) (nl + 1) (ip + 1)
                        stBody (some exitLbl) .empty .empty tables usesYmm spNext with
                    | .error err => .error err
                    | .ok (cb, nv1, nl1, ip1) =>
                      match buildEntryBaseZ I h.nslots st1.vecWidths en.live en.liveZ
                          { regs := [], slots := .empty, defs := st1.defs,
                            vecWidths := st1.vecWidths } with
                      | none => .error "stackalloc: live"
                      | some baseSt =>
                        match bindBlockParamsZ I h.nslots ts en.ploc en.plocZ nv1 baseSt with
                        | none => .error "stackalloc: plocs"
                        | some initSt =>
                          let ptrOff := if h.allocBytes == 0 then 0 else 8 * h.slabBaseSlot + relOff
                          prepend (mc ++ spOffFn rd ptrOff ++ cb ++
                              [I.frame.label (lname fn exitLbl)])
                            (lowerExpr I h E fn (k (Tup.levels ts nv1)) (nv1 + ts.length)
                              nl1 ip1 initSt ft fwd fwdTgts tables usesYmm spCur)
            | _ => .error "stackalloc: dst"
  | .jnz (.imm b) t e =>
    match stepPre I h ip st with
    | none => .error "jnz: pre"
    | some (mc, st1) =>
      prepend mc (if b then
        lowerExpr I h E fn t nv nl (ip + 1) st1 ft fwd fwdTgts tables usesYmm spCur
      else
        lowerExpr I h E fn e nv nl (ip + 1) st1 ft fwd fwdTgts tables usesYmm spCur)
  | .jnz (.var cx) t e =>
    match stepPre I h ip st with
    | none => .error "jnz: pre"
    | some (mc, st1) => match findJnzCond I h.nslots st1 cx with
      | none => .error "jnz: cond"
      | some cond =>
        match ccmpStart? I h nv nl ip st1 cond t e with
        | some (c0, st0, br0, targetJ, wantTrue, ipRest, ipEx0) =>
          prepend (mc ++ c0)
            (if wantTrue then
              lowerCcmpChain I h E fn e nv (nl + 1) ipRest st0 br0 targetJ ipEx0 ft fwd fwdTgts
                tables usesYmm spCur
             else
              lowerCcmpChain I h E fn t nv (nl + 1) ipRest st0 br0 targetJ ipEx0 ft fwd fwdTgts
                tables usesYmm spCur)
        | none =>
          match jnzSetup I h fn nl (jnzIpT nv nl ip t e) (ip + 1) st1 t e ft cond fwd with
          | none => .error "jnz: setup"
          | some (inv, tgt?, br, stBr) =>
            let ftT := match tgt? with | some j => some (tgtLab fwd j) | none => ft
            let ftF := match tgt? with | some _ => ft | none => none
            match lowerExpr I h E fn e nv (nl + 1) (ip + 1) stBr
                (if inv then ftT else ftF) fwd fwdTgts tables usesYmm spCur with
            | .error err => .error err
            | .ok (ce, nv1, nl1, ip1) =>
              match lowerExpr I h E fn t nv1 nl1 ip1 stBr
                  (if inv then ftF else ftT) fwd fwdTgts tables usesYmm spCur with
              | .error err => .error err
              | .ok (ct, nv2, nl2, ip2) =>
                prepend mc (if inv then finishJnzBranch I fn nl tgt? e br ct ce nv2 nl2 ip2
                            else finishJnzBranch I fn nl tgt? t br ce ct nv2 nl2 ip2)
  | .jump j args =>
    match stepPre I h ip st, h.entry.find? j with
    | some (mc, st1), some en => match jumpTargets I args en.ploc with
      | none => .error "jump: arity"
      | some argTgts =>
        let tgts := en.live ++ argTgts
        if !(tgts.all fun (_, loc) => jumpLocOk I h.nslots loc) then .error "jump: loc"
        else match shuffle I h.nslots h.saved st1 tgts (h.deadFlags.getD ip false) with
          | none => .error "jump: shuffle"
          | some (sc, st2) =>
            if !entryZOk I st2 en argTgts then .error "jump: zext"
            else
              let jt := tgtLab fwd j
              .ok (mc ++ sc ++ (if ft == some jt then [] else I.gpr.jmp (lname fn jt)),
                   nv, nl, ip + 1)
    | _, _ => .error "jump: pre/entry"
  | .ret vs =>
    match stepPre I h ip st, I.assignRets rs with
    | some (mc, st1), some retLocs =>
      lowerTail I h E st1 mc I.frame.ret vs retLocs nv nl ip tables usesYmm
    | _, _ => .error "ret: pre/abi"
  | .exit f (as := as) args =>
    match stepPre I h ip st, I.assignArgs as with
    | some (mc, st1), some argLocs =>
      if !E.exits.contains f then .error "exit: target"
      else lowerTail I h E st1 mc (I.frame.exitJmp f) args argLocs nv nl ip tables usesYmm
    | _, _ => .error "exit: pre/abi"
  | .hlt => .ok ([], nv, nl, ip + 1)
  | .group (sig := sig) bodies k =>
    let ls := Tup.levels sig nl
    let (fwd', tgts') := findGroupFwds I h st (bodies ls) (k ls) nv nl ip fwd fwdTgts
    let ftK := firstNonFwd fwd' (bodies ls) nl ft
    match lowerExpr I h E fn (k ls) nv (nl + sig.length) ip st ftK fwd' tgts' tables
        usesYmm spCur with
    | .error err => .error err
    | .ok (ck, nv1, nl1, ip1) =>
      prepend ck (lowerBlocks I h E fn (bodies ls) nl nv1 nl1 ip1 st.defs st.vecWidths ft
        fwd' tgts' tables usesYmm spCur)
termination_by structural expr

def lowerBlocks (I : Isa) (h : I.Hints) (E : Ext) (fn : Sym) {rs : List Ty}
    {sig : List (List Ty)} (bs : Blocks VNat LNat rs sig)
    (lid nv nl ip : Nat) (defs : Trie DefFact) (vw : Trie SlotWidth) (ft : Option Nat)
    (fwd : Trie Nat := .empty) (fwdTgts : Trie Bool := .empty)
    (tables : List CallTable := []) (usesYmm : Bool := false) (spCur : Nat := 0) : Res I :=
  match bs with
  | .nil => .ok ([], nv, nl, ip)
  | .cons (ts := ts) b bs =>
    match fwd.find? lid with
    | some fwdTgt =>
      match blockTrampoline? I h defs vw lid nv ip b with
      | some j' =>
        if !(Nat.beq (tgtLab fwd j') fwdTgt && (fwd.find? fwdTgt).isNone) then .error "block: fwd"
        else lowerBlocks I h E fn bs (lid + 1) (nv + ts.length) nl (ip + 1) defs vw ft fwd fwdTgts
          tables usesYmm spCur
      | none => .error "block: fwd"
    | none =>
      match h.entry.find? lid with
      | none => .error "block: entry"
      | some en =>
        if !entryScopeOk nv en then .error "block: scope"
        else match buildEntryBaseZ I h.nslots vw en.live en.liveZ
            { regs := [], slots := .empty, defs := defs, vecWidths := vw } with
          | none => .error "block: live"
          | some baseSt => match bindBlockParamsZ I h.nslots ts en.ploc en.plocZ nv baseSt with
            | none => .error "block: plocs"
            | some initSt =>
              let ftB := firstNonFwd fwd bs (lid + 1) ft
              match lowerExpr I h E fn (b (Tup.levels ts nv)) (nv + ts.length) nl ip initSt ftB
                  fwd fwdTgts tables usesYmm spCur with
              | .error err => .error err
              | .ok (cb, nv1, nl1, ip1) =>
                prepend (I.frame.label (lname fn lid) :: cb)
                  (lowerBlocks I h E fn bs (lid + 1) nv1 nl1 ip1 defs vw ft fwd fwdTgts
                    tables usesYmm spCur)
termination_by structural bs

def lowerCcmpChain (I : Isa) (h : I.Hints) (E : Ext) (fn : Sym) {rs : List Ty}
    (expr : Expr VNat LNat rs) (nv nl ip : Nat) (st : SymState I) (brCond : I.Cond)
    (targetJ ipExtra : Nat) (ft : Option Nat) (fwd : Trie Nat) (fwdTgts : Trie Bool)
    (tables : List CallTable := []) (usesYmm : Bool := false) (spCur : Nat := 0) : Res I :=
  match expr with
  | .let_ (ts := [.bool]) op k =>
    match ccmpAsCmp? op.code op.args with
    | some ⟨_, co, a, b⟩ =>
      if !(h.deferJnz.getD ip false && preEmpty h ip) then .error "ccmp: step"
      else lowerCcmpJnz I h E fn (k (Tup.levels [.bool] nv)) (nv + 1) nl (ip + 1) st
        brCond targetJ ipExtra ft fwd fwdTgts nv co a b tables usesYmm spCur
    | none => .error "ccmp: step"
  | .jnz (.var cx) t eArm =>
    if !preEmpty h ip then .error "ccmp: step"
    else match st.defs.find? cx with
      | some (.cmpZeroVar co w y) =>
        match ccmpPickArms? I h nv nl ip st targetJ brCond co (.var y) (.imm 0#w) t eArm with
        | none => .error "ccmp: step"
        | some (code, st1, br1, _, wantTrue, ipRest, ipEx1) =>
          let nl1 := nl + 1; let ipEx' := ipExtra + ipEx1
          prepend code (if wantTrue then
            if ccmpCanStep? I h nv nl1 ipRest st1 targetJ br1 false eArm then
              lowerCcmpChain I h E fn eArm nv nl1 ipRest st1 br1 targetJ ipEx' ft fwd fwdTgts
                tables usesYmm spCur
            else match ccmpTailJcc? I h fn nv nl1 ipRest ipEx' st1 br1 targetJ ft fwd eArm with
              | some res => .ok res
              | none => finishCcmpTail I fn br1 targetJ fwd ipEx'
                  (lowerExpr I h E fn eArm nv nl1 ipRest st1 ft fwd fwdTgts tables usesYmm spCur)
          else
            if ccmpCanStep? I h nv nl1 ipRest st1 targetJ br1 false t then
              lowerCcmpChain I h E fn t nv nl1 ipRest st1 br1 targetJ ipEx' ft fwd fwdTgts
                tables usesYmm spCur
            else match ccmpTailJcc? I h fn nv nl1 ipRest ipEx' st1 br1 targetJ ft fwd t with
              | some res => .ok res
              | none => finishCcmpTail I fn br1 targetJ fwd ipEx'
                  (lowerExpr I h E fn t nv nl1 ipRest st1 ft fwd fwdTgts tables usesYmm spCur))
      | _ => .error "ccmp: step"
  | _ => .error "ccmp: step"
termination_by structural expr

def lowerCcmpJnz (I : Isa) (h : I.Hints) (E : Ext) (fn : Sym) {rs : List Ty}
    (expr : Expr VNat LNat rs) (nv nl ipJnz : Nat) (st : SymState I) (brCond : I.Cond)
    (targetJ ipExtra : Nat) (ft : Option Nat) (fwd : Trie Nat) (fwdTgts : Trie Bool)
    (reqCx : Nat) (co : CmpOp) {w : Nat} (a b : Arg VNat (.bits w))
    (tables : List CallTable := []) (usesYmm : Bool := false) (spCur : Nat := 0) : Res I :=
  match expr with
  | .jnz (.var cx) t eArm =>
    if !(Nat.beq cx reqCx && preEmpty h ipJnz) then .error "ccmp: step"
    else match ccmpPickArms? I h nv nl ipJnz st targetJ brCond co a b t eArm with
      | none => .error "ccmp: step"
      | some (code, st1, br1, _, wantTrue, ipRest, ipEx1) =>
        let nl1 := nl + 1; let ipEx' := ipExtra + ipEx1
        prepend code (if wantTrue then
          if ccmpCanStep? I h nv nl1 ipRest st1 targetJ br1 false eArm then
            lowerCcmpChain I h E fn eArm nv nl1 ipRest st1 br1 targetJ ipEx' ft fwd fwdTgts
              tables usesYmm spCur
          else match ccmpTailJcc? I h fn nv nl1 ipRest ipEx' st1 br1 targetJ ft fwd eArm with
            | some res => .ok res
            | none => finishCcmpTail I fn br1 targetJ fwd ipEx'
                (lowerExpr I h E fn eArm nv nl1 ipRest st1 ft fwd fwdTgts tables usesYmm spCur)
        else
          if ccmpCanStep? I h nv nl1 ipRest st1 targetJ br1 false t then
            lowerCcmpChain I h E fn t nv nl1 ipRest st1 br1 targetJ ipEx' ft fwd fwdTgts
              tables usesYmm spCur
          else match ccmpTailJcc? I h fn nv nl1 ipRest ipEx' st1 br1 targetJ ft fwd t with
            | some res => .ok res
            | none => finishCcmpTail I fn br1 targetJ fwd ipEx'
                (lowerExpr I h E fn t nv nl1 ipRest st1 ft fwd fwdTgts tables usesYmm spCur))
  | _ => .error "ccmp: step"
termination_by structural expr
end

def lowerFn (I : Isa) (h : I.Hints) (E : Ext) (f : Fn) (tables : List CallTable := []) :
    Except String (List I.Directive) :=
  if !(listNodup h.saved && h.saved.all (I.frame.calleeSaved.contains ·)) then .error "fn: saved"
  else match I.assignArgs f.as, I.assignRets f.rs with
    | some argLocs, some _ =>
      match bindAbiParams I argLocs 0
        { regs := [], slots := .empty, defs := .empty, vecWidths := .empty } with
      | none => .error "fn: abi bind"
      | some st0 =>
        match lowerExpr I h E f.name (f.body VNat LNat (Tup.levels f.as 0))
            f.as.length 0 0 st0 none .empty .empty tables (fnUsesYmm h f) with
        | .ok (c, _, _, _) =>
          .ok (I.frame.label f.name :: (fnPrologueSave I h E tables ++ c))
        | .error e => .error e
    | _, _ => .error "fn: abi"

/-- Frame size in bytes required by `hints` on target `T`. -/
abbrev frame (T : Target) (hints : T.toIsa.Hints) : Nat :=
  T.frame.frameSize hints.totalSlots

end Rega
end LeanQbe.T
