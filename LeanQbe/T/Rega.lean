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
public import LeanQbe.T.RegaCallInd

/-! # PHOAS-First Checked Register-Allocation Lowering (`Rega`)
Direct structural lowering of `Expr VNat LNat rs` / `Blocks VNat LNat rs sig` consuming untrusted
`Trie` `Hints`: bounded `regs`, `slots : Trie SlotEntry`, lexical `defs`/`vecWidths`, sequential
`nv`, `entryScopeOk`, read-only flag cache, `canonAbi`, `loadSext`, `UXTW` `zext`, monotone `nl`. -/
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option genSizeOf false
set_option genSizeOfSpec false
set_option genInjectivity false
set_option genCtorIdx false
@[expose] public section

namespace LeanQbe.T
namespace Rega

/-! ## Destination Resolution & Lexical Defs -/
def tupDstFlags {I : Isa} : {ts : List Ty} → Tup (PDst I.Reg I.VReg I.Cond) ts → List I.Cond
  | [], () => [] | _ :: _, (.flag c, ds) => c :: tupDstFlags ds | _ :: _, (_, ds) => tupDstFlags ds

set_option backward.match.sparseCases true in
def resolveDsts (I : Isa) (h : I.Hints) :
    (ts : List Ty) → Nat → Option (Tup (PDst I.Reg I.VReg I.Cond) ts)
  | [], _ => some () | t :: ts, nv =>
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
  | [], (), _, acc => acc | t :: _, ds, nv, acc =>
    let p := PDst.casesOn (motive := fun _ _ => RegLoc I.Reg I.VReg I.Cond × Trie SlotWidth) ds.1
      (fun r => (RegLoc.gpr r, acc.2))
      (fun v => (.vec v, Option.casesOn (vecWidth? I t) acc.2 fun w => acc.2.insert nv w))
      (fun c => (.flag c, acc.2))
    bindDsts I ds.2 (nv + 1) ((.var nv, p.1) :: acc.1, p.2)
  termination_by structural ts => ts
def pickPArgs (I : Isa) (st : SymState I) (pref : List I.Cond) {α : Type} :
    {sig : List Ty} → Tup (Arg VNat) sig →
    (Tup (PArg I.Reg I.VReg I.Cond) sig → Option α) → Option α
  | [], (), k => k () | t :: _, (a, as), k =>
    tryArg I st pref t a fun pa => pickPArgs I st pref as fun pas => k (pa, pas)
def hasVarGprZ (I : Isa) (R : List (SymArg × RegLoc I.Reg I.VReg I.Cond))
    (x : Nat) (rd : I.Reg) : Bool :=
  R.any fun (sa, rl) => symArgEq sa (.var x) && regLocEq rl (.gprZ rd)
/-- `true` when an unsigned/equality `w`-bit compare of `.var x` in canonical `.gprZ rd` may be
lowered at width `64` (`GprIsa.widenZextCmp`). -/
def widenZextCmp? (I : Isa) (R : List (SymArg × RegLoc I.Reg I.VReg I.Cond)) (co : CmpOp)
    (w x : Nat) (rd : I.Reg) : Bool :=
  I.gpr.widenZextCmp && Nat.blt w 64 && cmpIsUnsignedOrEq co && hasVarGprZ I R x rd
set_option backward.match.sparseCases true in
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
      | .gpr _ => I.gpr.condOfCmp? (if lf then co else co.swap) | _ => none
    (c, cl, fl, ex)
  | none => (c, cl, killFlags I cl st.flags, none)

set_option backward.match.sparseCases true in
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
set_option backward.match.sparseCases true in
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
    | some (.bits m, addr) => if Nat.beq m n then emitMem n addr other else none | _ => none
  direct <|> match st.defs.find? x with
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
        | .imm c => if (c.truncate m).zeroExtend n == c then
            match st.memDefs.find? u with
            | some (.bits m', addr) =>
              if Nat.beq m' m then emitMem m addr (.imm (c.truncate m)) else none
            | _ => none
          else none
        | _ => none
      else none
    | _ => none
set_option backward.match.sparseCases true in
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
        tryArg I st [] (.bits m) (truncArgBits m other) fun pb => emitOp m pa pb
    else none
  | some (.sextVar m n' u) =>
    if Nat.beq n' n && Nat.blt 0 m && Nat.blt m n && I.supportsTestMem (.bits m) then
      match other with
      | .imm c => if (c.truncate m).zeroExtend n == c then
          tryArg I st [] (.bits m) (.var u) fun pa => emitOp m pa (.imm (c.truncate m))
        else none
      | _ => none
    else none
  | _ => none
set_option backward.match.sparseCases true in
def tryTestFuse (I : Isa) (st : SymState I) (neg : Bool) (n t : Nat)
    (pd : PDst I.Reg I.VReg I.Cond .bool) :
    Option (List I.Directive × FlagMask × List (I.Reg × BitVec 64)) :=
  let emitOp (pa pb : PArg I.Reg I.VReg I.Cond (.bits n)) :
      Option (List I.Directive × FlagMask × List (I.Reg × BitVec 64)) :=
    (I.gpr.testOpScr?.bind fun fn => fn st.scrConsts n neg pa pb pd) <|>
      (I.gpr.testOp n neg pa pb pd).map fun (c, cl) => (c, cl, [])
  match st.defs.find? t with
  | some (.andVarImm w x c) =>
    if !Nat.beq w n then none else
      let ci : Arg VNat (.bits n) := .imm (c.setWidth n)
      tryTestMemVarScr I st neg n x ci pd <|> tryTestGprZextScr I st neg n x ci pd <|>
        tryArg I st [] (.bits n) (.var x) fun pa => emitOp pa (.imm (c.setWidth n))
  | some (.andVarVar w x y) =>
    if !Nat.beq w n then none else
      tryTestMemVarScr I st neg n x (.var y) pd <|> tryTestMemVarScr I st neg n y (.var x) pd <|>
      tryTestGprZextScr I st neg n x (.var y) pd <|> tryTestGprZextScr I st neg n y (.var x) pd <|>
      tryArg I st [] (.bits n) (.var x) fun pa => tryArg I st [] (.bits n) (.var y) (emitOp pa)
  | _ => none
/-- Scratch-constant-aware compare lowering (using `opScr? scr` when present, else `op`). -/
def cmpOpScr (I : Isa) (scr : List (I.Reg × BitVec 64)) (vh : VariantHint) (co : CmpOp) (w : Nat)
    (pa pb : PArg I.Reg I.VReg I.Cond (.bits w)) (pd : PDst I.Reg I.VReg I.Cond .bool) :
    Option (List I.Directive × FlagMask × List (I.Reg × BitVec 64)) :=
  Option.casesOn I.gpr.opScr?
    ((I.gpr.op (.cmp co (.bits w)) (pa, pb, ()) (pd, ()) vh).map fun p => (p.1, p.2, []))
    fun fn => fn scr (.cmp co (.bits w)) (pa, pb, ()) (pd, ()) vh
/-- Lower an unsigned/equality `< 32`-bit compare of `.gprZ` (or range-safe `subZext`)
operands at width `32` (omitting `ubfm #0, #7`/`#15`) when `GprIsa.widenZextCmp` is enabled. -/
def tryWidenZextCmp (I : Isa) (st : SymState I) (vh : VariantHint) (co : CmpOp) (n : Nat)
    (a b : Arg VNat (.bits n)) (pd : PDst I.Reg I.VReg I.Cond .bool) :
    Option (List I.Directive × FlagMask × Option FlagFact × Option I.Cond × Bool ×
      List (I.Reg × BitVec 64)) :=
  if !(I.gpr.widenZextCmp && Nat.blt n 32 && cmpIsUnsignedOrEq co) then none
  else
    let pair? := ((widenZextArg32 I st.regs a).bind fun pa =>
      (widenZextArg32 I st.regs b).map fun pb => (pa, pb)) <|> widenSubZextPair I st co n a b
    pair?.bind fun pp => (cmpOpScr I st.scrConsts vh co 32 pp.1 pp.2 pd).map fun p =>
      let ex := PDst.casesOn (motive := fun _ _ => Option I.Cond) pd
        (fun _ => (I.gpr.cmpFlagsOut? co 32 pp.1 pp.2 pd).bind fun lf =>
          I.gpr.condOfCmp? (if lf then co else co.swap)) (fun _ => none) (fun _ => none)
      (p.1, p.2.1, killFlags I p.2.1 st.flags, ex, zeroExtCmpEff I co 32 pp.1 pp.2 pd, p.2.2)
set_option backward.match.sparseCases true in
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
    memTry <|> if I.supportsTestFuse then
      (tryWidenZextCmp I st vh co m (.var x) (.imm cm) pd).map (fun (c, cl, fl, ex, iz, scr) =>
        (c, cl, fl, ex, iz, scr, none)) <|>
      tryGpr I st.regs (.var x) fun rx =>
        (cmpOpScr I st.scrConsts vh co m (.gpr rx) (.imm cm) pd).map fun (d, cl, scr) =>
          let lf? := I.gpr.cmpFlagsOut? co m (.gpr rx) (.imm cm) pd
          let immS : SymArg := .immBits m (cm.setWidth 64)
          let fl := match lf? with
            | some lf => some (.cmp m (if lf then .var x else immS) (if lf then immS else .var x)
                false)
            | none => killFlags I cl st.flags
          let ex := match pd with
            | .gpr _ => lf?.bind fun lf => I.gpr.condOfCmp? (if lf then co else co.swap)
            | _ => none
          (d, cl, fl, ex, zeroExtCmpEff I co m (.gpr rx) (.imm cm) pd, scr, none)
    else none
  match st.defs.find? t with
  | some (.sextVar m n' x) =>
    if !(Nat.beq n' n && Nat.blt 0 m && Nat.blt m n && cmpIsSignedOrEq co &&
      (c.truncate m).signExtend n == c) then none else run x (c.truncate m)
  | some (.zextVar m n' x) =>
    if !(Nat.beq n' n && Nat.blt 0 m && Nat.blt m n && cmpIsUnsignedOrEq co &&
      (c.truncate m).zeroExtend n == c) then none else run x (c.truncate m)
  | _ => none
set_option backward.match.sparseCases true in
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
    cmpGprMem co x y <|> cmpGprMem co.swap y x <|> if I.supportsTestFuse then
      (tryWidenZextCmp I st vh co m (.var x) (.var y) pd).map (fun (c, cl, fl, ex, iz, scr) =>
        (c, cl, fl, ex, iz, scr, none)) <|>
      tryGpr I st.regs (.var x) fun rx => tryGpr I st.regs (.var y) fun ry =>
        (cmpOpScr I st.scrConsts vh co m (.gpr rx) (.gpr ry) pd).map fun (d, cl, scr) =>
          let lf? := I.gpr.cmpFlagsOut? co m (.gpr rx) (.gpr ry) pd
          let fl := match lf? with
            | some lf => some (.cmp m (if lf then .var x else .var y)
                (if lf then .var y else .var x) false)
            | none => killFlags I cl st.flags
          let ex := match pd with
            | .gpr _ => lf?.bind fun lf => I.gpr.condOfCmp? (if lf then co else co.swap)
            | _ => none
          (d, cl, fl, ex, zeroExtCmpEff I co m (.gpr rx) (.gpr ry) pd, scr, none)
    else none
  match st.defs.find? tx, st.defs.find? ty with
  | some (.sextVar m nx x), some (.sextVar m' ny y) =>
    if !(Nat.beq nx n && Nat.beq ny n && Nat.beq m m' && Nat.blt 0 m && Nat.blt m n &&
      cmpIsSignedOrEq co) then none else run m x y
  | some (.zextVar m nx x), some (.zextVar m' ny y) =>
    if !(Nat.beq nx n && Nat.beq ny n && Nat.beq m m' && Nat.blt 0 m && Nat.blt m n &&
      cmpIsUnsignedOrEq co) then none else run m x y
  | _, _ => none
def spAddr (I : Isa) (idx : Nat) : AddrArg I.Reg := .baseDisp I.frame.sp (Int64.ofNat (8 * idx))
def findSlotGprGo (slots : Trie SlotEntry) (x : Nat) : Nat → Nat → Option Nat
  | _, 0 => none | i, fuel + 1 =>
    let next (_ : Unit) := findSlotGprGo slots x (i + 1) fuel
    Option.casesOn (slots.find? i) (next ()) fun se => SlotEntry.casesOn se
      (fun sas => if sas.any (symArgEq · (.var x)) then some i else next ())
      (fun sas => if sas.any (fun p => symArgEq p.1 (.var x)) then some i else next ())
      (fun _ _ => next ())
  termination_by structural _ fuel => fuel
def findSlotGpr (nslots : Nat) (slots : Trie SlotEntry) (x : Nat) : Option Nat :=
  findSlotGprGo slots x 0 nslots
set_option backward.match.sparseCases true in
def tryTestSlot (I : Isa) (h : I.Hints) (st : SymState I) (neg : Bool) (n t : Nat)
    (pd : PDst I.Reg I.VReg I.Cond .bool) : Option (List I.Directive × FlagMask) :=
  if !isStdBitWidth n then none
  else match st.defs.find? t with
    | some (.andVarImm w x c) =>
      if Nat.beq w n then (findSlotGpr h.nslots st.slots x).bind fun idx =>
        I.gpr.testMem n neg (spAddr I idx) (.imm (c.setWidth n)) pd
      else none
    | some (.andVarVar w x y) =>
      if Nat.beq w n then
        ((findSlotGpr h.nslots st.slots x).bind fun idx =>
          tryArg I st [] (.bits n) (.var y) fun pb => I.gpr.testMem n neg (spAddr I idx) pb pd) <|>
        ((findSlotGpr h.nslots st.slots y).bind fun idx =>
          tryArg I st [] (.bits n) (.var x) fun pa => I.gpr.testMem n neg (spAddr I idx) pa pd)
      else none
    | _ => none
set_option backward.match.sparseCases true in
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
    let res : Option (List I.Directive × FlagMask) :=
      (Arg.casesOn a (fun x => (findSlotGpr h.nslots st.slots x).bind fun idx =>
        tryArg I st [] (.bits n) b fun pb => I.gpr.aluMem n code false (spAddr I idx) pb rd)
        (fun _ => none)) <|>
      (Arg.casesOn b (fun y => (findSlotGpr h.nslots st.slots y).bind fun idx =>
        tryArg I st [] (.bits n) a fun pa => I.gpr.aluMem n code true (spAddr I idx) pa rd)
        (fun _ => none))
    res.map fun p => (p.1, p.2, Nat.beq n 32 && I.gpr.zeroUpper32AluMem)
def trySlotOp (I : Isa) (h : I.Hints) (st : SymState I) {sig ts : List Ty}
    (code : OpCode sig ts) (args : Tup (Arg VNat) sig)
    (dsts : Tup (PDst I.Reg I.VReg I.Cond) ts) :
    Option (List I.Directive × FlagMask × Bool × Bool × Option FlagFact × Option I.Cond) :=
  let R := Option (List I.Directive × FlagMask × Bool × Bool × Option FlagFact × Option I.Cond)
  let M (sig ts : List Ty) (_ : OpCode sig ts) :=
    Tup (Arg VNat) sig → Tup (PDst I.Reg I.VReg I.Cond) ts → R
  let A := Arg VNat; let D := PDst I.Reg I.VReg I.Cond
  let t1 : ∀ t, Tup A [t] → Tup D [t] → R := fun _ _ _ => none
  let t2 : ∀ t, Tup A [t, t] → Tup D [t] → R := fun _ _ _ => none
  let b1 : ∀ n, Tup A [.bits n] → Tup D [.bits n] → R := fun _ _ _ => none
  let b2 : ∀ n, Tup A [.bits n, .bits n] → Tup D [.bits n] → R := fun _ _ _ => none
  let bx : ∀ m n, Tup A [.bits m] → Tup D [.bits n] → R := fun _ _ _ _ => none
  let s2 : ∀ t (_ : BitVec 8), Tup A [t, t] → Tup D [t] → R := fun _ _ _ _ => none
  let onAlu (mkC : (w : Nat) → OpCode [.bits w, .bits w] [.bits w]) (t : Ty) :
      Tup (Arg VNat) [t, t] → Tup (PDst I.Reg I.VReg I.Cond) [t] → R :=
    Ty.casesOn (motive := fun t => Tup (Arg VNat) [t, t] → Tup (PDst I.Reg I.VReg I.Cond) [t] → R) t
      (fun _ _ => none)
      (fun n ab ds => PDst.casesOn (motive := fun _ _ => R) ds.1
        (fun rd => (tryAluSlot I h st n (mkC n) ab.1 ab.2.1 rd).map fun p =>
          (p.1, p.2.1, p.2.2, p.2.2, killFlags I p.2.1 st.flags, none))
        (fun _ => none) (fun _ => none))
      (fun _ => (fun _ _ => none)) (fun _ _ => (fun _ _ => none))
  let onCmp (co : CmpOp) (t m : Ty) (hm : m = t.mask) :
      Tup (Arg VNat) [t, t] → Tup (PDst I.Reg I.VReg I.Cond) [m] → R :=
    Ty.casesOn (motive := fun t => (m : Ty) → m = t.mask →
        Tup (Arg VNat) [t, t] → Tup (PDst I.Reg I.VReg I.Cond) [m] → R) t
      (fun _ _ => (fun _ _ => none))
      (fun n m _ ab ds =>
        Ty.casesOn (motive := fun m => Tup (PDst I.Reg I.VReg I.Cond) [m] → R) m
          (fun ds =>
            if !Nat.ble n 64 then none
            else
              let a := ab.1; let b := ab.2.1; let pd := ds.1
          let tFuse :=
            if co == .eq || co == .ne then
              let neg := co == .ne
              let res? : Option (List I.Directive × FlagMask) := Arg.casesOn a
                (fun t => Arg.casesOn b (fun _ => none) fun c =>
                  if c == 0#n then tryTestSlot I h st neg n t pd else none)
                (fun c => Arg.casesOn b
                  (fun t => if c == 0#n then tryTestSlot I h st neg n t pd else none)
                  (fun _ => none))
              res?.map fun p =>
                let ex := testBoolExtra? I neg p.2 pd
                (p.1, p.2, killFlags I p.2 st.flags, ex, I.gpr.zeroExtBoolCmp && ex.isNone)
            else none
          let onExt (co' : CmpOp) (t : Nat) (c : BitVec n) :=
            (tryExtSlot I h st co' n t c pd).map fun p =>
              let r := extCmpMemRes I co' pd p.1 p.2
              (r.1, r.2.1, killFlags I r.2.1 st.flags, r.2.2,
                I.gpr.zeroExtBoolCmp && (I.gpr.cmpMemFlagsOut? co' pd).isNone)
          let eFuse : Option (List I.Directive × FlagMask × Option FlagFact × Option I.Cond × Bool)
            :=
            Arg.casesOn a (fun t => Arg.casesOn b (fun _ => none) (onExt co t))
              (fun c => Arg.casesOn b (fun t => onExt co.swap t c) (fun _ => none))
          let onMem (co' : CmpOp) (x : Nat) (oth : Arg VNat (.bits n)) :=
            (findSlotGpr h.nslots st.slots x).bind fun idx =>
              tryArg I st [] (.bits n) oth fun po =>
                (I.gpr.cmpMem co' n (spAddr I idx) po pd).map fun p =>
                  let sa? := toSymArg I (.bits n) oth
                  let r := match sa? with
                    | some sb => cmpMemRes I st co' n (.var x) sb pd p.1 p.2
                    | none => (p.1, p.2, killFlags I p.2 st.flags, none)
                  let noCmpFl := match sa? with
                    | some _ => (I.gpr.cmpMemFlagsOut? co' pd).isNone | none => true
                  (r.1, r.2.1, r.2.2.1, r.2.2.2, I.gpr.zeroExtBoolCmp && noCmpFl)
          let mFuse := if !isStdBitWidth n then none else
            (Arg.casesOn a (fun x => onMem co x b) (fun _ => none)) <|>
            (Arg.casesOn b (fun y => onMem co.swap y a) (fun _ => none))
          (tFuse <|> eFuse <|> mFuse).map fun p =>
            (p.1, p.2.1, p.2.2.2.2, false, p.2.2.1, p.2.2.2.1))
          (fun _ _ => none) (fun _ _ => none) (fun _ _ _ => none) ds)
      (fun _ _ _ => (fun _ _ => none)) (fun _ _ _ _ => (fun _ _ => none)) m hm
  OpCode.casesOn (motive := M) code
    t1 (onAlu fun w => .add (.bits w)) (onAlu fun w => .sub (.bits w))
    (onAlu fun w => .mul (.bits w)) t1 (onAlu fun w => .and (.bits w))
    (onAlu fun w => .or (.bits w)) (onAlu fun w => .xor (.bits w)) t1 (fun _ _ _ _ => none) t2 t2
    t2 t2 t2 (fun _ _ _ => none) (fun _ _ _ => none) t1 b1 b1 b1 b1 b1 onCmp (fun _ _ _ => none)
    (fun _ _ _ _ _ => none) bx bx bx (fun _ _ _ => none) (fun _ _ _ => none) (fun _ _ _ => none)
    (fun _ _ _ => none) (fun _ _ _ => none) b2 b2 b2 b2 b2 b2 b2 b2 (fun _ _ _ _ => none)
    (fun _ _ _ _ => none) (fun _ _ _ _ _ => none) (fun _ _ _ _ => none) t2 s2 s2 (fun _ _ => none)
    (fun _ _ => none) (fun _ _ => none) (fun _ _ _ _ => none) (fun _ _ _ => none)
    (fun _ _ _ _ => none) (fun _ _ _ _ _ => none) (fun _ _ _ _ _ => none) s2 (fun _ _ _ _ => none)
    t2 t2 t2 t2 (fun _ _ _ => none) t1 t1 t1 (fun _ _ _ _ _ _ => none) (fun _ _ _ _ => none)
    (fun _ _ _ _ => none) (fun _ _ _ _ => none) (fun _ _ _ _ => none) (fun _ _ _ _ => none)
    (fun _ _ _ _ => none) (fun _ _ _ => none) t1 args dsts
def tryFuseCmp (I : Isa) (st : SymState I) (vh : VariantHint) {sig ts : List Ty}
    (code : OpCode sig ts) (args : Tup (Arg VNat) sig) (dsts : Tup (PDst I.Reg I.VReg I.Cond) ts) :
    Option (List I.Directive × FlagMask × Option FlagFact × Option I.Cond × Bool ×
      List (I.Reg × BitVec 64) × Option (ScrAddr I.Reg)) :=
  let R := Option (List I.Directive × FlagMask × Option FlagFact × Option I.Cond × Bool ×
    List (I.Reg × BitVec 64) × Option (ScrAddr I.Reg))
  let M (sig ts : List Ty) (_ : OpCode sig ts) :=
    Tup (Arg VNat) sig → Tup (PDst I.Reg I.VReg I.Cond) ts → R
  let A := Arg VNat; let D := PDst I.Reg I.VReg I.Cond
  let t1 : ∀ t, Tup A [t] → Tup D [t] → R := fun _ _ _ => none
  let t2 : ∀ t, Tup A [t, t] → Tup D [t] → R := fun _ _ _ => none
  let b1 : ∀ n, Tup A [.bits n] → Tup D [.bits n] → R := fun _ _ _ => none
  let b2 : ∀ n, Tup A [.bits n, .bits n] → Tup D [.bits n] → R := fun _ _ _ => none
  let bx : ∀ m n, Tup A [.bits m] → Tup D [.bits n] → R := fun _ _ _ _ => none
  let s2 : ∀ t (_ : BitVec 8), Tup A [t, t] → Tup D [t] → R := fun _ _ _ _ => none
  let onCmp (co : CmpOp) (t m : Ty) (hm : m = t.mask) :
      Tup (Arg VNat) [t, t] → Tup (PDst I.Reg I.VReg I.Cond) [m] → R :=
    Ty.casesOn (motive := fun t => (m : Ty) → m = t.mask →
        Tup (Arg VNat) [t, t] → Tup (PDst I.Reg I.VReg I.Cond) [m] → R) t
      (fun _ _ => (fun _ _ => none))
      (fun n m _ ab ds =>
        Ty.casesOn (motive := fun m => Tup (PDst I.Reg I.VReg I.Cond) [m] → R) m
          (fun ds =>
            if !Nat.ble n 64 then none
            else
              let a := ab.1; let b := ab.2.1; let pd := ds.1
          let tFuse :=
            if co == .eq || co == .ne then
              let neg := co == .ne
              let res? : Option (List I.Directive × FlagMask × List (I.Reg × BitVec 64)) :=
                Arg.casesOn a
                  (fun t => Arg.casesOn b (fun _ => none) fun c =>
                    if c == 0#n then tryTestFuse I st neg n t pd else none)
                  (fun c => Arg.casesOn b
                    (fun t => if c == 0#n then tryTestFuse I st neg n t pd else none)
                    (fun _ => none))
              res?.map fun p =>
                let ex := testBoolExtra? I neg p.2.1 pd
                (p.1, p.2.1, killFlags I p.2.1 st.flags, ex,
                  I.gpr.zeroExtBoolCmp && ex.isNone, p.2.2, none)
            else none
          let eFuse : R := Arg.casesOn a
            (fun t => Arg.casesOn b (fun t2 => tryExtCmp2 I st vh co n t t2 pd)
              (fun c => tryExtCmp I st vh co n t c pd))
            (fun c => Arg.casesOn b (fun t => tryExtCmp I st vh co.swap n t c pd) (fun _ => none))
          let onMem (co' : CmpOp) (x : Nat) (oth : Arg VNat (.bits n)) :=
            (tryCmpMemVarAddrScr I st co' n x oth pd).map fun p =>
              let sa? := toSymArg I (.bits n) oth
              let r := match sa? with
                | some sb => cmpMemRes I st co' n (.var x) sb pd p.1 p.2.1
                | none => (p.1, p.2.1, killFlags I p.2.1 st.flags, none)
              let noCmpFl := match sa? with
                | some _ => (I.gpr.cmpMemFlagsOut? co' pd).isNone | none => true
              (r.1, r.2.1, r.2.2.1, r.2.2.2, I.gpr.zeroExtBoolCmp && noCmpFl, p.2.2.1, p.2.2.2)
          let mFuse := (Arg.casesOn a (fun x => onMem co x b) (fun _ => none)) <|>
            (Arg.casesOn b (fun y => onMem co.swap y a) (fun _ => none))
          let sFuse := Arg.casesOn a
            (fun x => Arg.casesOn b (fun y =>
              (shiftCmpGo I st co n x y pd).map fun p =>
                let lf? := I.gpr.shiftCmpFlagsOut? co n p.2.2 pd
                let fl := match lf? with
                  | some lf => some (.cmp n (if lf then .var x else .var y)
                      (if lf then .var y else .var x) false)
                  | none => killFlags I p.2.1 st.flags
                let ex := match pd with
                  | .gpr _ => lf?.bind fun lf => I.gpr.condOfCmp? (if lf then co else co.swap)
                  | _ => none
                (p.1, p.2.1, fl, ex, I.gpr.zeroExtBoolCmp && lf?.isNone, [], none))
              (fun _ => none))
            (fun _ => none)
          let wFuse := (tryWidenZextCmp I st vh co n a b pd).map fun p =>
            (p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2, none)
          let xFuse := (tryExtFuseCmp I st co n a b pd).map fun p =>
            (p.1, p.2.1, killFlags I p.2.1 st.flags, none, p.2.2, [], none)
          tFuse <|> eFuse <|> mFuse <|> sFuse <|> wFuse <|> xFuse)
          (fun _ _ => none) (fun _ _ => none) (fun _ _ _ => none) ds)
      (fun _ _ _ => (fun _ _ => none)) (fun _ _ _ _ => (fun _ _ => none)) m hm
  OpCode.casesOn (motive := M) code
    t1 t2 t2 t2 t1 t2 t2 t2 t1 (fun _ _ _ _ => none) t2 t2 t2 t2 t2 (fun _ _ _ => none)
    (fun _ _ _ => none) t1 b1 b1 b1 b1 b1 onCmp (fun _ _ _ => none) (fun _ _ _ _ _ => none) bx bx
    bx (fun _ _ _ => none) (fun _ _ _ => none) (fun _ _ _ => none) (fun _ _ _ => none)
    (fun _ _ _ => none) b2 b2 b2 b2 b2 b2 b2 b2 (fun _ _ _ _ => none) (fun _ _ _ _ => none)
    (fun _ _ _ _ _ => none) (fun _ _ _ _ => none) t2 s2 s2 (fun _ _ => none) (fun _ _ => none)
    (fun _ _ => none) (fun _ _ _ _ => none) (fun _ _ _ => none) (fun _ _ _ _ => none)
    (fun _ _ _ _ _ => none) (fun _ _ _ _ _ => none) s2 (fun _ _ _ _ => none) t2 t2 t2 t2
    (fun _ _ _ => none) t1 t1 t1 (fun _ _ _ _ _ _ => none) (fun _ _ _ _ => none)
    (fun _ _ _ _ => none) (fun _ _ _ _ => none) (fun _ _ _ _ => none) (fun _ _ _ _ => none)
    (fun _ _ _ _ => none) (fun _ _ _ => none) t1 args dsts
set_option backward.match.sparseCases true in
def recordBoolDef (defs : Trie DefFact) {sig ts : List Ty} (code : OpCode sig ts)
    (args : Tup (Arg VNat) sig) : Option DefFact :=
  let M (sig _ : List Ty) (_ : OpCode sig _) := Tup (Arg VNat) sig → Option DefFact
  let A := Arg VNat; let t1 : ∀ t, Tup A [t] → Option DefFact := fun _ _ => none
  let t2 : ∀ t, Tup A [t, t] → Option DefFact := fun _ _ => none
  let b1 : ∀ n, Tup A [.bits n] → Option DefFact := fun _ _ => none
  let b2 : ∀ n, Tup A [.bits n, .bits n] → Option DefFact := fun _ _ => none
  let bx : ∀ m (_ : Nat), Tup A [.bits m] → Option DefFact := fun _ _ _ => none
  let s2 : ∀ t (_ : BitVec 8), Tup A [t, t] → Option DefFact := fun _ _ _ => none
  let onCmp (co : CmpOp) (t m : Ty) (_ : m = t.mask) : Tup (Arg VNat) [t, t] → Option DefFact :=
    Ty.casesOn (motive := fun t => Tup (Arg VNat) [t, t] → Option DefFact) t
      (fun _ => none)
      (fun n ab =>
        Ty.casesOn m
          (if !Nat.ble n 64 then none
          else
          let pair? := match ab.1, ab.2.1 with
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
                    DefFact.testBitVar (co0 == .ne) m u mask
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
            | _ => .cmpZeroVar co0 n t)
          (fun _ => none) (fun _ => none) (fun _ _ => none))
      (fun _ => (fun _ => none)) (fun _ _ => (fun _ => none))
  let onFCmp (o : FCmpOp) (t m : Ty) (_ : m = t.mask) : Tup (Arg VNat) [t, t] → Option DefFact :=
    Ty.casesOn (motive := fun t => Tup (Arg VNat) [t, t] → Option DefFact) t
      (fun _ => none) (fun _ => (fun _ => none))
      (fun f ab => Fmt.casesOn (motive := fun f => Tup (Arg VNat) [.float f, .float f] →
          Option DefFact) f (fun _ => none) (fun _ => none)
        (fun ab => Ty.casesOn m (if o == .eq || o == .ne then
          let a := f64ArgToDef ab.1; let b := f64ArgToDef ab.2.1
          some (.fcmpF64 o a.1 a.2 b.1 b.2) else none)
          (fun _ => none) (fun _ => none) (fun _ _ => none)) (fun _ => none) ab)
      (fun _ _ => (fun _ => none))
  OpCode.casesOn (motive := M) code
    t1 t2 t2 t2 t1 t2 t2 t2 t1 (fun _ _ _ => none) t2 t2 t2 t2 t2 (fun _ _ => none)
    (fun _ _ => none) t1 b1 b1 b1 b1 b1 onCmp (fun _ _ => none) (fun _ _ _ _ => none) bx bx bx
    (fun _ _ => none) (fun _ _ => none) (fun _ _ => none) b2 b2 b2 b2 b2 b2 b2 b2 b2 b2
    (fun _ _ _ => none) (fun _ _ _ => none) (fun _ _ _ _ => none) (fun _ _ _ => none) t2 s2 s2
    (fun _ => none) (fun _ => none) (fun _ => none) (fun _ _ _ => none) t1 (fun _ _ _ => none)
    (fun _ _ _ _ => none) (fun _ _ _ _ => none) s2 (fun _ _ _ => none) t2 t2 t2 t2
    (fun _ _ => none) t1 t1 t1 onFCmp (fun _ _ _ => none) (fun _ _ _ => none) (fun _ _ _ => none)
    (fun _ _ _ => none) (fun _ _ _ => none) (fun _ _ _ => none) (fun _ _ => none) t1 args

set_option backward.match.sparseCases true in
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

set_option backward.match.sparseCases true in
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

set_option backward.match.sparseCases true in
def extractLea64 (defs : Trie DefFact) {sig ts : List Ty}
    (code : OpCode sig ts) (args : Tup (Arg VNat) sig) :
    Option (Option Nat × Nat × AddrScale × Int64) :=
  let R := Option (Option Nat × Nat × AddrScale × Int64)
  let A := Arg VNat; let t1 : ∀ t, Tup A [t] → R := fun _ _ => none
  let t2 : ∀ t, Tup A [t, t] → R := fun _ _ => none
  let b1 : ∀ n, Tup A [.bits n] → R := fun _ _ => none
  let b2 : ∀ n, Tup A [.bits n, .bits n] → R := fun _ _ => none
  let bx : ∀ m (_ : Nat), Tup A [.bits m] → R := fun _ _ _ => none
  let s2 : ∀ t (_ : BitVec 8), Tup A [t, t] → R := fun _ _ _ => none
  let onAdd (t : Ty) : Tup (Arg VNat) [t, t] → R :=
    Ty.casesOn (motive := fun t => Tup (Arg VNat) [t, t] → R) t (fun _ => none)
      (fun n ab => dite (n = 64) (h := inferInstance) (fun eq =>
        let a : Arg VNat (.bits 64) := eq ▸ ab.1; let b : Arg VNat (.bits 64) := eq ▸ ab.2.1
        let onVI (x : Nat) (c : BitVec 64) : R :=
          match addrDefOf true defs x with
          | some (.addrSum b idx 0 d) => some (some b, idx, .s1, Int64.ofBitVec (d + c)) | _ =>
            match recordDef defs (.add (.bits 64)) (.var x, .imm c, ()) with
            | some (.scaleOff idx sh disp) =>
              if Nat.beq sh 0 then none
              else (AddrScale.ofShift? sh).map fun sc => (none, idx, sc, Int64.ofBitVec disp)
            | some (.addrSum b idx sh disp) =>
              if Nat.beq sh 0 && disp == 0#64 then none
              else (AddrScale.ofShift? sh).map fun sc => (some b, idx, sc, Int64.ofBitVec disp)
            | _ => none
        Arg.casesOn a
          (fun x => Arg.casesOn b
            (fun y => match recordDef defs (.add (.bits 64)) (.var x, .var y, ()) with
              | some (.scaleOff idx sh disp) =>
                if Nat.beq sh 0 then none
                else (AddrScale.ofShift? sh).map fun sc => (none, idx, sc, Int64.ofBitVec disp)
              | some (.addrSum b idx sh disp) =>
                if Nat.beq sh 0 && disp == 0#64 then none
                else (AddrScale.ofShift? sh).map fun sc => (some b, idx, sc, Int64.ofBitVec disp)
              | _ => none)
            (onVI x))
          (fun c => Arg.casesOn b (fun x => onVI x c) (fun _ => none))) fun _ => none)
      (fun _ _ => none) (fun _ _ _ => none)
  let onSub (t : Ty) : Tup (Arg VNat) [t, t] → R :=
    Ty.casesOn (motive := fun t => Tup (Arg VNat) [t, t] → R) t (fun _ => none)
      (fun n ab => dite (n = 64) (h := inferInstance) (fun eq =>
        let a : Arg VNat (.bits 64) := eq ▸ ab.1; let b : Arg VNat (.bits 64) := eq ▸ ab.2.1
        Arg.casesOn a (fun x => Arg.casesOn b (fun _ => none) fun c =>
          match addrDefOf true defs x with
          | some (.addrSum b idx 0 d) => some (some b, idx, .s1, Int64.ofBitVec (d - c)) | _ =>
            match recordDef defs (.sub (.bits 64)) (.var x, .imm c, ()) with
            | some (.scaleOff idx sh disp) =>
              if Nat.beq sh 0 then none
              else (AddrScale.ofShift? sh).map fun sc => (none, idx, sc, Int64.ofBitVec disp)
            | some (.addrSum b idx sh disp) =>
              if Nat.beq sh 0 && disp == 0#64 then none
              else (AddrScale.ofShift? sh).map fun sc => (some b, idx, sc, Int64.ofBitVec disp)
            | _ => none) (fun _ => none)) fun _ => none)
      (fun _ _ => none) (fun _ _ _ => none)
  let onShl (t : Ty) : Tup (Arg VNat) [t, t] → R :=
    Ty.casesOn (motive := fun t => Tup (Arg VNat) [t, t] → R) t (fun _ => none)
      (fun n ab => dite (n = 64) (h := inferInstance) (fun eq =>
        let a : Arg VNat (.bits 64) := eq ▸ ab.1; let b : Arg VNat (.bits 64) := eq ▸ ab.2.1
        Arg.casesOn a (fun x => Arg.casesOn b (fun _ => none) fun k =>
          let shlOk := match defs.find? x with
            | some (.addImm64 _ _) | some (.scaleOff _ _ _) => true | _ => false
          if !shlOk then none
          else match recordDef defs (.shl (.bits 64)) (.var x, .imm k, ()) with
            | some (.scaleOff idx sh disp) =>
              if Nat.beq sh 0 then none
              else (AddrScale.ofShift? sh).map fun sc => (none, idx, sc, Int64.ofBitVec disp)
            | _ => none) (fun _ => none)) fun _ => none)
      (fun _ _ => none) (fun _ _ _ => none)
  OpCode.casesOn (motive := fun sig _ _ => Tup (Arg VNat) sig → R) code
    t1 onAdd onSub t2 t1 t2 t2 t2 t1 (fun _ _ _ => none) onShl t2 t2 t2 t2 (fun _ _ => none)
    (fun _ _ => none) t1 b1 b1 b1 b1 b1 (fun _ _ _ _ _ => none) (fun _ _ => none)
    (fun _ _ _ _ => none) bx bx bx (fun _ _ => none) (fun _ _ => none) (fun _ _ => none) b2 b2 b2
    b2 b2 b2 b2 b2 b2 b2 (fun _ _ _ => none) (fun _ _ _ => none) (fun _ _ _ _ => none)
    (fun _ _ _ => none) t2 s2 s2 (fun _ => none) (fun _ => none) (fun _ => none)
    (fun _ _ _ => none) t1 (fun _ _ _ => none) (fun _ _ _ _ => none) (fun _ _ _ _ => none) s2
    (fun _ _ _ => none) t2 t2 t2 t2 (fun _ _ => none) t1 t1 t1 (fun _ _ _ _ _ => none)
    (fun _ _ _ => none) (fun _ _ _ => none) (fun _ _ _ => none) (fun _ _ _ => none)
    (fun _ _ _ => none) (fun _ _ _ => none) (fun _ _ => none) t1 args
def asScale32 (defs : Trie DefFact) (v : Nat) : Option (Nat × AddrScale × BitVec 32) :=
  let R := Option (Nat × AddrScale × BitVec 32)
  let ofShl (idx sh : Nat) (disp : BitVec 32) : R :=
    if Nat.beq sh 0 then none else (AddrScale.ofShift? sh).map (idx, ·, disp)
  let d3 : Nat → Nat → Nat → R := fun _ _ _ => none
  let db : Nat → Nat → BitVec 64 → R := fun _ _ _ => none; let d2 : Nat → Nat → R := fun _ _ => none
  let findShl (x : Nat) (disp : BitVec 32) : R :=
    Option.casesOn (defs.find? x) none fun df =>
      DefFact.casesOn (motive := fun _ => R) df (fun _ _ => none) db (fun _ _ _ _ => none)
        (fun _ => none) d3 db (fun _ _ _ _ => none) (fun _ _ _ _ => none) d3 d3 d3
        (fun _ _ _ => none) (fun _ _ _ _ => none)
        (fun w idx sh => if Nat.beq w 32 then ofShl idx sh disp else none)
        (fun _ _ _ _ => none) d2 d3 db d2 (fun _ _ => none) (fun _ _ _ _ _ => none)
  Option.casesOn (defs.find? v) none fun df =>
    DefFact.casesOn (motive := fun _ => R) df (fun _ _ => none) db (fun _ _ _ _ => none)
      (fun _ => none) d3 db (fun _ _ _ _ => none)
      (fun w op x c => if Nat.beq w 32 then RmwOp.casesOn (motive := fun _ => R) op
        (findShl x (c.setWidth 32)) (findShl x (-(c.setWidth 32))) none none none else none)
      d3 d3 d3 (fun _ _ _ => none) (fun _ _ _ _ => none)
      (fun w idx sh => if Nat.beq w 32 then ofShl idx sh 0#32 else none)
      (fun _ _ _ _ => none) d2 d3 db d2 (fun _ _ => none) (fun _ _ _ _ _ => none)

set_option backward.match.sparseCases true in
def asBaseImm32 (defs : Trie DefFact) (v : Nat) : Nat × BitVec 32 :=
  match defs.find? v with
  | some (.binVarImm 32 .add x c) => (x, c.setWidth 32)
  | some (.binVarImm 32 .sub x c) => (x, -(c.setWidth 32)) | _ => (v, 0#32)

set_option backward.match.sparseCases true in
def extractLea32 (defs : Trie DefFact) {sig ts : List Ty}
    (code : OpCode sig ts) (args : Tup (Arg VNat) sig) :
    Option (Option Nat × Nat × AddrScale × Int64) :=
  let R := Option (Option Nat × Nat × AddrScale × Int64)
  let A := Arg VNat; let t1 : ∀ t, Tup A [t] → R := fun _ _ => none
  let t2 : ∀ t, Tup A [t, t] → R := fun _ _ => none
  let b1 : ∀ n, Tup A [.bits n] → R := fun _ _ => none
  let b2 : ∀ n, Tup A [.bits n, .bits n] → R := fun _ _ => none
  let bx : ∀ m (_ : Nat), Tup A [.bits m] → R := fun _ _ _ => none
  let s2 : ∀ t (_ : BitVec 8), Tup A [t, t] → R := fun _ _ _ => none
  let onAddVI (x : Nat) (c : BitVec 32) : R :=
    match asScale32 defs x with
    | some (idx, sc, d) => some (none, idx, sc, Int64.ofBitVec ((d + c).signExtend 64)) | none =>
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
            let (ra, da) := asBaseImm32 defs a; let (rb, db) := asBaseImm32 defs b
            some (some ra, rb, .s1, Int64.ofBitVec ((da + db + c).signExtend 64))
      | _ => none
  let onAdd (t : Ty) : Tup (Arg VNat) [t, t] → R :=
    Ty.casesOn (motive := fun t => Tup (Arg VNat) [t, t] → R) t (fun _ => none)
      (fun n ab => dite (n = 32) (h := inferInstance) (fun eq =>
        let a : Arg VNat (.bits 32) := eq ▸ ab.1; let b : Arg VNat (.bits 32) := eq ▸ ab.2.1
        Arg.casesOn a
          (fun x => Arg.casesOn b
            (fun y => match asScale32 defs x with
              | some (idx, sc, d1) =>
                let (rb, d2) := asBaseImm32 defs y
                some (some rb, idx, sc, Int64.ofBitVec ((d1 + d2).signExtend 64))
              | none =>
                match asScale32 defs y with
                | some (idx, sc, d1) =>
                  let (rb, d2) := asBaseImm32 defs x
                  some (some rb, idx, sc, Int64.ofBitVec ((d1 + d2).signExtend 64))
                | none =>
                  let (rx, dx) := asBaseImm32 defs x; let (ry, dy) := asBaseImm32 defs y
                  if dx == 0#32 && dy == 0#32 then none
                  else some (some rx, ry, .s1, Int64.ofBitVec ((dx + dy).signExtend 64)))
            (onAddVI x))
          (fun c => Arg.casesOn b (fun x => onAddVI x c) (fun _ => none))) fun _ => none)
      (fun _ _ => none) (fun _ _ _ => none)
  let onSub (t : Ty) : Tup (Arg VNat) [t, t] → R :=
    Ty.casesOn (motive := fun t => Tup (Arg VNat) [t, t] → R) t (fun _ => none)
      (fun n ab => dite (n = 32) (h := inferInstance) (fun eq =>
        let a : Arg VNat (.bits 32) := eq ▸ ab.1; let b : Arg VNat (.bits 32) := eq ▸ ab.2.1
        Arg.casesOn a (fun x => Arg.casesOn b (fun _ => none) fun c =>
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
                  let (ra, da) := asBaseImm32 defs a; let (rb, db) := asBaseImm32 defs b
                  some (some ra, rb, .s1, Int64.ofBitVec ((da + db - c).signExtend 64))
            | _ => none) (fun _ => none)) fun _ => none)
      (fun _ _ => none) (fun _ _ _ => none)
  let onShl (t : Ty) : Tup (Arg VNat) [t, t] → R :=
    Ty.casesOn (motive := fun t => Tup (Arg VNat) [t, t] → R) t (fun _ => none)
      (fun n ab => dite (n = 32) (h := inferInstance) (fun eq =>
        let a : Arg VNat (.bits 32) := eq ▸ ab.1; let b : Arg VNat (.bits 32) := eq ▸ ab.2.1
        Arg.casesOn a (fun x => Arg.casesOn b (fun _ => none) fun k =>
          let kn := k.toNat
          if !Nat.blt kn 32 then none
          else match defs.find? x with
            | some (.binVarImm 32 .add b d) =>
              if Nat.beq kn 0 then none else (AddrScale.ofShift? kn).map fun sc =>
                (none, b, sc, Int64.ofBitVec (((d.setWidth 32) <<< kn).signExtend 64))
            | some (.binVarImm 32 .sub b d) =>
              if Nat.beq kn 0 then none else (AddrScale.ofShift? kn).map fun sc =>
                (none, b, sc, Int64.ofBitVec (((-(d.setWidth 32)) <<< kn).signExtend 64))
            | some (.shlVarImm 32 idx sh) =>
              if Nat.beq (sh + kn) 0 then none
              else (AddrScale.ofShift? (sh + kn)).map fun sc => (none, idx, sc, 0)
            | _ => none) (fun _ => none)) fun _ => none)
      (fun _ _ => none) (fun _ _ _ => none)
  OpCode.casesOn (motive := fun sig _ _ => Tup (Arg VNat) sig → R) code
    t1 onAdd onSub t2 t1 t2 t2 t2 t1 (fun _ _ _ => none) onShl t2 t2 t2 t2 (fun _ _ => none)
    (fun _ _ => none) t1 b1 b1 b1 b1 b1 (fun _ _ _ _ _ => none) (fun _ _ => none)
    (fun _ _ _ _ => none) bx bx bx (fun _ _ => none) (fun _ _ => none) (fun _ _ => none) b2 b2 b2
    b2 b2 b2 b2 b2 b2 b2 (fun _ _ _ => none) (fun _ _ _ => none) (fun _ _ _ _ => none)
    (fun _ _ _ => none) t2 s2 s2 (fun _ => none) (fun _ => none) (fun _ => none)
    (fun _ _ _ => none) t1 (fun _ _ _ => none) (fun _ _ _ _ => none) (fun _ _ _ _ => none) s2
    (fun _ _ _ => none) t2 t2 t2 t2 (fun _ _ => none) t1 t1 t1 (fun _ _ _ _ _ => none)
    (fun _ _ _ => none) (fun _ _ _ => none) (fun _ _ _ => none) (fun _ _ _ => none)
    (fun _ _ _ => none) (fun _ _ _ => none) (fun _ _ => none) t1 args
def tryLeaArith (I : Isa) (st : SymState I) {sig ts : List Ty}
    (code : OpCode sig ts) (args : Tup (Arg VNat) sig)
    (dsts : Tup (PDst I.Reg I.VReg I.Cond) ts) :
    Option (List I.Directive × FlagMask × Bool × Option (ScrAddr I.Reg)) :=
  let R := Option (List I.Directive × FlagMask × Bool × Option (ScrAddr I.Reg))
  List.casesOn (motive := fun ts => OpCode sig ts → Tup (PDst I.Reg I.VReg I.Cond) ts → R) ts
    (fun _ _ => none)
    (fun t tl => List.casesOn (motive := fun tl =>
        OpCode sig (t :: tl) → Tup (PDst I.Reg I.VReg I.Cond) (t :: tl) → R) tl
      (Ty.casesOn (motive := fun t => OpCode sig [t] → Tup (PDst I.Reg I.VReg I.Cond) [t] → R) t
        (fun _ _ => none)
        (fun w code ds => PDst.casesOn (motive := fun _ _ => R) ds.1
          (fun rd =>
            let skipCse := Nat.beq w 64 && I.gpr.addrCse &&
              Option.casesOn (addrCseVar? code args) false fun x =>
                isScaledAddrSum st.defs x && (findGprFor I true st.regs (.var x)).isSome
            if skipCse then none
            else
              let ext? := if Nat.beq w 64 then extractLea64 st.defs code args
                else if Nat.beq w 32 then extractLea32 st.defs code args else none
              ((ext?.bind fun p =>
                let rbOpt? : Option (Option I.Reg) := match p.1 with
                  | some b => (findGprFor I true st.regs (.var b)).map some | none => some none
                rbOpt?.bind fun rb? =>
                  (findGprFor I true st.regs (.var p.2.1)).bind fun ri =>
                    let z32 := Nat.beq w 32 && I.gpr.zeroUpper32LeaArith
                    Option.casesOn I.gpr.leaArithScr?
                      ((I.gpr.leaArith w rb? ri p.2.2.1 p.2.2.2 rd).map fun r =>
                        (r.1, r.2, z32, none))
                      fun fn => (fn st.scrAddr w rb? ri p.2.2.1 p.2.2.2 rd).map
                        fun r => (r.1, r.2.1, z32, r.2.2)) <|>
              tryLeaArithZext I st code args (ts := [.bits w]) (.gpr rd, ())) <|>
              ((tryShiftAlu I st w code args rd).map fun r => (r.1, r.2.1, r.2.2, st.scrAddr)) <|>
              ((tryBitfieldArith I st w code args rd).map fun r => (r.1, r.2.1, r.2.2, none)) <|>
              ((tryShiftInvAlu I st w code args rd).map fun r => (r.1, r.2.1, r.2.2, none)))
          (fun _ => none) (fun _ => none))
        (fun _ _ _ => none) (fun _ _ _ _ => none))
      (fun _ _ _ _ => none)) code dsts
def normCmpOp {I : Isa} : {ts : List Ty} → Op VNat ts →
    Tup (PDst I.Reg I.VReg I.Cond) ts → Op VNat ts
  | [.bool], op, dsts =>
  let A := Arg VNat; let D := PDst I.Reg I.VReg I.Cond
  let M (sig ts : List Ty) (_ : OpCode sig ts) := Tup A sig → Tup D ts → Option (Op VNat ts)
  let t1 : ∀ t, Tup A [t] → Tup D [t] → Option (Op VNat [t]) := fun _ _ _ => none
  let t2 : ∀ t, Tup A [t, t] → Tup D [t] → Option (Op VNat [t]) := fun _ _ _ => none
  let b1 : ∀ n, Tup A [.bits n] → Tup D [.bits n] → Option (Op VNat [.bits n]) :=
    fun _ _ _ => none
  let b2 : ∀ n, Tup A [.bits n, .bits n] → Tup D [.bits n] → Option (Op VNat [.bits n]) :=
    fun _ _ _ => none
  let bx : ∀ m n, Tup A [.bits m] → Tup D [.bits n] → Option (Op VNat [.bits n]) :=
    fun _ _ _ _ => none
  let s2 : ∀ t (_ : BitVec 8), Tup A [t, t] → Tup D [t] → Option (Op VNat [t]) :=
    fun _ _ _ _ => none
  let onCmp (co : CmpOp) (t m : Ty) (hm : m = t.mask) :
      Tup A [t, t] → Tup D [m] → Option (Op VNat [m]) :=
    Ty.casesOn (motive := fun t => (m : Ty) → m = t.mask →
        Tup A [t, t] → Tup D [m] → Option (Op VNat [m])) t
      (fun _ _ _ _ => none)
      (fun n m hm ab ds =>
        let (co', a', b') := normCmpExpr co n ab.1 ab.2.1
        let hm' : m = .bool := hm; let pd : D .bool := hm' ▸ ds.1
        let ok := match pd with
          | .gpr _ => true | .flag cd => I.gpr.condOfCmp? co' == some cd | .vec _ => false
        some (if ok then { code := .cmp co' (.bits n) m hm, args := (a', b', ()) }
              else { code := .cmp co (.bits n) m hm, args := ab }))
      (fun _ _ _ _ _ => none) (fun _ _ _ _ _ _ => none) m hm
  Option.casesOn
    (OpCode.casesOn (motive := M) op.code
      t1 t2 t2 t2 t1 t2 t2 t2 t1 (fun _ _ _ _ => none) t2 t2 t2 t2 t2 (fun _ _ _ => none)
      (fun _ _ _ => none) t1 b1 b1 b1 b1 b1 onCmp (fun _ _ _ => none) (fun _ _ _ _ _ => none) bx bx
      bx (fun _ _ _ => none) (fun _ _ _ => none) (fun _ _ _ => none) (fun _ _ _ => none)
      (fun _ _ _ => none) b2 b2 b2 b2 b2 b2 b2 b2 (fun _ _ _ _ => none) (fun _ _ _ _ => none)
      (fun _ _ _ _ _ => none) (fun _ _ _ _ => none) t2 s2 s2 (fun _ _ => none) (fun _ _ => none)
      (fun _ _ => none) (fun _ _ _ _ => none) (fun _ _ _ => none) (fun _ _ _ _ => none)
      (fun _ _ _ _ _ => none) (fun _ _ _ _ _ => none) s2 (fun _ _ _ _ => none) t2 t2 t2 t2
      (fun _ _ _ => none) t1 t1 t1 (fun _ _ _ _ _ _ => none) (fun _ _ _ _ => none)
      (fun _ _ _ _ => none) (fun _ _ _ _ => none) (fun _ _ _ _ => none) (fun _ _ _ _ => none)
      (fun _ _ _ _ => none) (fun _ _ _ => none) t1 op.args dsts) op id
  | _, op, _ => op
set_option backward.match.sparseCases true in
def cmpOpFlags? (I : Isa) (st : SymState I) {sig : List Ty} :
    {ts : List Ty} → OpCode sig ts → Tup (Arg VNat) sig → Tup (PArg I.Reg I.VReg I.Cond) sig →
    Tup (PDst I.Reg I.VReg I.Cond) ts → Nat → FlagMask → Option FlagFact × Option I.Cond
  | [.bool], code, args, pas, (pd, ()), _, cl =>
    let R := Option FlagFact × Option I.Cond
    let M (sig ts : List Ty) (_ : OpCode sig ts) :=
      Tup (Arg VNat) sig → Tup (PArg I.Reg I.VReg I.Cond) sig →
        Tup (PDst I.Reg I.VReg I.Cond) ts → Option R
    let A := Arg VNat; let G := PArg I.Reg I.VReg I.Cond; let D := PDst I.Reg I.VReg I.Cond
    let t1 : ∀ t, Tup A [t] → Tup G [t] → Tup D [t] → Option R := fun _ _ _ _ => none
    let t2 : ∀ t, Tup A [t, t] → Tup G [t, t] → Tup D [t] → Option R := fun _ _ _ _ => none
    let b1 : ∀ n, Tup A [.bits n] → Tup G [.bits n] → Tup D [.bits n] → Option R :=
      fun _ _ _ _ => none
    let b2 : ∀ n, Tup A [.bits n, .bits n] → Tup G [.bits n, .bits n] → Tup D [.bits n] →
        Option R := fun _ _ _ _ => none
    let bx : ∀ m n, Tup A [.bits m] → Tup G [.bits m] → Tup D [.bits n] → Option R :=
      fun _ _ _ _ _ => none
    let s2 : ∀ t (_ : BitVec 8), Tup A [t, t] → Tup G [t, t] → Tup D [t] → Option R :=
      fun _ _ _ _ _ => none
    let onCmp (co : CmpOp) (t m : Ty) (hm : m = t.mask) :
        Tup A [t, t] → Tup G [t, t] → Tup D [m] → Option R :=
      Ty.casesOn (motive := fun t => (m : Ty) → m = t.mask →
          Tup A [t, t] → Tup G [t, t] → Tup D [m] → Option R) t (fun _ _ => (fun _ _ _ => none))
        (fun w m hm ab ps ds =>
          let hm' : m = .bool := hm; let pd : D .bool := hm' ▸ ds.1
          some (if Nat.ble w 64 then
              match I.gpr.cmpFlagsOut? co w ps.1 ps.2.1 pd,
                    toSymArg I (.bits w) ab.1, toSymArg I (.bits w) ab.2.1 with
              | some lf, some sa, some sb =>
                some (.cmp w (if lf then sa else sb) (if lf then sb else sa) false)
              | _, _, _ => killFlags I cl st.flags
            else killFlags I cl st.flags,
            match pd with
            | .gpr _ =>
              if Nat.ble w 64 then
                (I.gpr.cmpFlagsOut? co w ps.1 ps.2.1 pd).bind fun lf =>
                  I.gpr.condOfCmp? (if lf then co else co.swap)
              else none
            | _ => none))
        (fun _ _ _ => (fun _ _ _ => none)) (fun _ _ _ _ => (fun _ _ _ => none)) m hm
    let cmp? : Option R :=
      OpCode.casesOn (motive := M) code
        t1 t2 t2 t2 t1 t2 t2 t2 t1 (fun _ _ _ _ _ => none) t2 t2 t2 t2 t2 (fun _ _ _ _ => none)
        (fun _ _ _ _ => none) t1 b1 b1 b1 b1 b1 onCmp (fun _ _ _ _ => none)
        (fun _ _ _ _ _ _ => none) bx bx bx (fun _ _ _ _ => none) (fun _ _ _ _ => none)
        (fun _ _ _ _ => none) (fun _ _ _ _ => none) (fun _ _ _ _ => none) b2 b2 b2 b2 b2 b2 b2 b2
        (fun _ _ _ _ _ => none) (fun _ _ _ _ _ => none) (fun _ _ _ _ _ _ => none)
        (fun _ _ _ _ _ => none) t2 s2 s2 (fun _ _ _ => none) (fun _ _ _ => none)
        (fun _ _ _ => none) (fun _ _ _ _ _ => none) (fun _ _ _ _ => none) (fun _ _ _ _ _ => none)
        (fun _ _ _ _ _ _ => none) (fun _ _ _ _ _ _ => none) s2 (fun _ _ _ _ _ => none) t2 t2 t2 t2
        (fun _ _ _ _ => none) t1 t1 t1 (fun _ _ _ _ _ _ _ => none) (fun _ _ _ _ _ => none)
        (fun _ _ _ _ _ => none) (fun _ _ _ _ _ => none) (fun _ _ _ _ _ => none)
        (fun _ _ _ _ _ => none) (fun _ _ _ _ _ => none) (fun _ _ _ _ => none) t1 args pas (pd, ())
    Option.casesOn cmp?
      (killFlags I cl st.flags,
        match pd with | .gpr rd => I.gpr.boolFlagOut? code pas (.gpr rd) | _ => none) id
  | [.bits w], code, _, _, (pd, ()), nv, cl =>
    (if Nat.ble w 64 && !(cl == FlagMask.none) then
       match I.gpr.aluZeroOut? w code pd with
       | some eqNe => some (.cmp w (.var nv) (.immBits w 0#64) eqNe)
       | none => killFlags I cl st.flags
     else killFlags I cl st.flags, none)
  | _, _, _, _, _, _, cl => (killFlags I cl st.flags, none)

set_option backward.match.sparseCases true in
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
set_option backward.match.sparseCases true in
def lowerOpBody (I : Isa) (h : I.Hints) (nv ip : Nat) (st1 : SymState I) {ts : List Ty}
    (op : Op VNat ts) (dsts : Tup (PDst I.Reg I.VReg I.Cond) ts) :
    Option (List I.Directive × SymState I) :=
  let vh := h.variant.getD ip .default
  let dstGprs := tupDstGprs dsts; let dstVecs := tupDstVecs dsts
  let df? := recordDefC I.gpr.addrCse st1.defs op.code op.args
  let defs1 := match df? with | some df => st1.defs.insert nv df | none => st1.defs
  let subZext1 := match subGprZFact? I st1 vh op.code op.args dsts with
    | some mc => st1.subZext.insert nv mc | none => st1.subZext
  match elideRegOp? I st1 (decide (h.variant.getD ip .default = .noFlags)) op.code op.args dsts with
  | some (rd, isZ, addZ32) =>
    let regs1 := match ts with
      | [_] => (.var nv, if isZ then RegLoc.gprZ rd else .gpr rd) :: st1.regs | _ => st1.regs
    let zExt1 := if addZ32 && !st1.zeroExt32.contains rd then rd :: st1.zeroExt32
                 else st1.zeroExt32
    some ([], { st1 with regs := regs1, defs := defs1, zeroExt32 := zExt1 })
  | none => match tryCarryOpZ? I st1 vh op.code op.args dsts with
    | some (c, clob, rl0, rl1, z32?) =>
      let gClob := dstGprs ++ I.frame.scratch; let killed := killRegs I gClob [] clob st1.regs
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
      ((tryFuseVecFma I st1 vh opN.code opN.args dsts).map fun (c, cl) =>
        (c, cl, true, false, false, killFlags I cl st1.flags, none, [], none)) <|>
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
        let gClob := dstGprs ++ I.frame.scratch; let killed := killRegs I gClob vClob clob st1.regs
        let zExt := killZeroExt gClob st1.zeroExt32
        let (regsBase, vw1, zExt1) := match ts, dsts with
          | [t0], (.gpr rd, ()) =>
            if isZ || z32 then
              ((SymArg.var nv, RegLoc.gprZ rd) :: killed, st1.vecWidths,
                if z32 && tyEq t0 (.bits 32) then rd :: zExt else zExt)
            else let (r, v) := bindDsts I dsts nv (killed, st1.vecWidths); (r, v, zExt)
          | _, _ => let (r, v) := bindDsts I dsts nv (killed, st1.vecWidths); (r, v, zExt)
        let regs1 := match ts, extraBool? with
          | [.bool], some cc => (SymArg.var nv, RegLoc.flag cc) :: regsBase | _, _ => regsBase
        (code, { st1 with
          regs := regs1, defs := defs1, vecWidths := vw1, zeroExt32 := zExt1,
          flags := flagsPost, scrConsts := scrOut, scrAddr := killScrAddr dstGprs saOut,
          subZext := subZext1 })
def flagOnlyCmpDst? (I : Isa) (h : I.Hints) (ip : Nat) :
    {ts : List Ty} → Op VNat ts → Option (Tup (PDst I.Reg I.VReg I.Cond) ts)
  | [.bool], op =>
    if !h.flagOnlyBool.getD ip false then none
    else
      let M (sig ts : List Ty) (_ : OpCode sig ts) :=
        Tup (Arg VNat) sig → Option (Tup (PDst I.Reg I.VReg I.Cond) ts)
      let A := Arg VNat; let D := PDst I.Reg I.VReg I.Cond
      let t1 : ∀ t, Tup A [t] → Option (Tup D [t]) := fun _ _ => none
      let t2 : ∀ t, Tup A [t, t] → Option (Tup D [t]) := fun _ _ => none
      let b1 : ∀ n, Tup A [.bits n] → Option (Tup D [.bits n]) := fun _ _ => none
      let b2 : ∀ n, Tup A [.bits n, .bits n] → Option (Tup D [.bits n]) := fun _ _ => none
      let bx : ∀ m n, Tup A [.bits m] → Option (Tup D [.bits n]) := fun _ _ _ => none
      let s2 : ∀ t (_ : BitVec 8), Tup A [t, t] → Option (Tup D [t]) := fun _ _ _ => none
      let onCmp (co : CmpOp) (t m : Ty) (hm : m = t.mask) :
          Tup A [t, t] → Option (Tup D [m]) :=
        Ty.casesOn (motive := fun t => (m : Ty) → m = t.mask →
            Tup A [t, t] → Option (Tup D [m])) t
          (fun _ _ => (fun _ => none))
          (fun n m hm ab =>
            let hm' : m = .bool := hm; let r := normCmpExpr co n ab.1 ab.2.1
            (I.gpr.condOfCmp? r.1).map fun cc => (hm'.symm ▸ PDst.flag cc, ()))
          (fun _ _ _ => (fun _ => none)) (fun _ _ _ _ => (fun _ => none)) m hm
      OpCode.casesOn (motive := M) op.code
        t1 t2 t2 t2 t1 t2 t2 t2 t1 (fun _ _ _ => none) t2 t2 t2 t2 t2 (fun _ _ => none)
        (fun _ _ => none) t1 b1 b1 b1 b1 b1 onCmp (fun _ _ => none) (fun _ _ _ _ => none) bx bx bx
        (fun _ _ => none) (fun _ _ => none) (fun _ _ => none) (fun _ _ => none) (fun _ _ => none) b2
        b2 b2 b2 b2 b2 b2 b2 (fun _ _ _ => none) (fun _ _ _ => none) (fun _ _ _ _ => none)
        (fun _ _ _ => none) t2 s2 s2 (fun _ => none) (fun _ => none) (fun _ => none)
        (fun _ _ _ => none) (fun _ _ => none) (fun _ _ _ => none) (fun _ _ _ _ => none)
        (fun _ _ _ _ => none) s2 (fun _ _ _ => none) t2 t2 t2 t2 (fun _ _ => none) t1 t1 t1
        (fun _ _ _ _ _ => none) (fun _ _ _ => none) (fun _ _ _ => none) (fun _ _ _ => none)
        (fun _ _ _ => none) (fun _ _ _ => none) (fun _ _ _ => none) (fun _ _ => none) t1 op.args
  | _, _ => none
def extraRematCands (I : Isa) (h : I.Hints) (nv : Nat) : List Ty → List I.Reg
  | [_] => match h.dest.find? nv with
    | some (.gpr rd) => if isAllocGpr I h.saved rd then [rd] else [] | _ => []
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
    ((recordDefC I.gpr.addrCse st1.defs op.code op.args).map fun df =>
      ([], { st1 with defs := st1.defs.insert nv df })) <|>
    ((recordDefVec I op.code op.args).map fun p =>
      ([], { st1 with defs := st1.defs.insert nv (.vecConst p.1 p.2)
                      vecWidths := st1.vecWidths.insert nv p.1 }))
  else
    (if mulHiOk then (tryMulHi I h st1 nv op.code op.args).map fun p =>
        let clob := p.2.2 :: I.frame.scratch
        (p.1, { st1 with regs := (.var (nv + 1), .gpr p.2.2) :: killRegs I clob [] p.2.1 st1.regs
                         zeroExt32 := killZeroExt clob st1.zeroExt32
                         flags := killFlags I p.2.1 st1.flags, scrConsts := [], scrAddr := none })
     else none) <|>
    let tryBody (dsts : Tup (PDst I.Reg I.VReg I.Cond) ts) :=
      lowerOpBody I h nv ip st1 op dsts <|>
        (findMissingRematArg I st1 op.args).bind fun q =>
          (rematTempCands I h.saved st1 dsts ++ extraRematCands I h nv ts).findSome? fun tmp =>
            (rematAddImm64 I q.2.2.2 tmp q.2.2.1).bind fun cPre =>
              let clob := tmp :: I.frame.scratch
              let stTmp := { st1 with
                regs := (.var q.1, .gpr tmp) :: killRegs I clob [] FlagMask.none st1.regs
                zeroExt32 := killZeroExt clob st1.zeroExt32, scrConsts := [], scrAddr := none }
              (lowerOpBody I h nv ip stTmp op dsts).map fun r => (cPre ++ r.1, r.2)
    ((flagOnlyCmpDst? I h ip op).bind tryBody) <|> ((resolveDsts I h ts nv).bind tryBody)

/-! ## Block Entry, Jumps, and Core PHOAS Lowering -/
def buildEntryBase (I : Isa) (nslots : Nat) (vw : Trie SlotWidth) :
    List (SymArg × I.Loc) → SymState I → Option (SymState I)
  | [], st => some st | p :: rest, st =>
    Loc.casesOn p.2
      (fun r => if !(I.frame.scratch.contains r) then
        buildEntryBase I nslots vw rest { st with regs := (p.1, .gpr r) :: st.regs } else none)
      (fun v => if !(I.vec.vecScratch.contains v) && (symArgWidth vw p.1).isSome then
        buildEntryBase I nslots vw rest { st with regs := (p.1, .vec v) :: st.regs } else none)
      (fun c => buildEntryBase I nslots vw rest { st with regs := (p.1, .flag c) :: st.regs })
      (fun i w => if !Nat.ble (i + w.slots) nslots then none
        else (addSlotEntry vw p.1 i w st.slots).bind fun slots' =>
          buildEntryBase I nslots vw rest { st with slots := slots' })
  termination_by structural xs _ => xs
def bindBlockParams (I : Isa) (nslots : Nat)
    (ts : List Ty) (locs : List I.Loc) (nv : Nat) (st : SymState I) : Option (SymState I) :=
  List.casesOn ts (List.casesOn locs (some st) fun _ _ => none) fun t ts' =>
    List.casesOn locs none fun loc locs' => Loc.casesOn loc
      (fun r => if !(I.frame.scratch.contains r) && isGprTy I t then
        bindBlockParams I nslots ts' locs' (nv + 1) { st with regs := (.var nv, .gpr r) :: st.regs }
        else none)
      (fun v => (vecWidth? I t).bind fun w => if !(I.vec.vecScratch.contains v) then
        bindBlockParams I nslots ts' locs' (nv + 1)
          { st with regs := (.var nv, .vec v) :: st.regs, vecWidths := st.vecWidths.insert nv w }
        else none)
      (fun c => Ty.casesOn t
        (bindBlockParams I nslots ts' locs' (nv + 1)
          { st with regs := (.var nv, .flag c) :: st.regs })
        (fun _ => none) (fun _ => none) (fun _ _ => none))
      (fun i w =>
        if !(Nat.ble (i + w.slots) nslots && (isGprTy I t || (vecWidth? I t).isSome)) then none
        else
          let vw' := Option.casesOn (vecWidth? I t) st.vecWidths fun wt => st.vecWidths.insert nv wt
          (addSlotEntry vw' (.var nv) i w st.slots).bind fun slots' =>
            bindBlockParams I nslots ts' locs' (nv + 1)
              { st with slots := slots', vecWidths := vw' })
  termination_by structural ts
def jumpTargets (I : Isa) :
    {ts : List Ty} → Tup (Arg VNat) ts → List I.Loc → Option (List (SymArg × I.Loc))
  | [], (), locs => List.casesOn locs (some []) fun _ _ => none
  | t :: _, as, locs => List.casesOn locs none fun loc locs' =>
    Option.casesOn (toSymArg I t as.1) none fun sa =>
      (jumpTargets I as.2 locs').map fun rest => (sa, loc) :: rest
  termination_by structural ts => ts
def jumpLocOk (I : Isa) (nslots : Nat) (l : I.Loc) : Bool :=
  Loc.casesOn l (fun r => !(I.frame.scratch.contains r)) (fun v => !(I.vec.vecScratch.contains v))
    (fun _ => true) (fun i w => Nat.ble (i + w.slots) nslots)
def calleeAllowed (E : Ext) (f : Sym) (as bs : List Ty) : Bool :=
  E.callees.any fun (g, gas, gbs) => g == f && listTyEq gas as && listTyEq gbs bs
def prepend {I : Isa} (pre : List I.Directive) : Res I → Res I
  | .ok (c, nv, nl, ip) => .ok (pre ++ c, nv, nl, ip) | .error e => .error e
set_option genInjectivity true in set_option genCtorIdx true in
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
  | fcmpF64 (o : FCmpOp) (pa pb : PArg I.Reg I.VReg I.Cond f64)
def findJnzCond (I : Isa) (nslots : Nat) (st : SymState I) (x : Nat) : Option (JnzCond I) :=
  let R := Option (JnzCond I); let n3 : Nat → Nat → Nat → R := fun _ _ _ => none
  let nb : Nat → Nat → BitVec 64 → R := fun _ _ _ => none; let n2 : Nat → Nat → R := fun _ _ => none
  let defCond : R := Option.casesOn (st.defs.find? x) none fun df =>
    DefFact.casesOn (motive := fun _ => R) df (fun _ _ => none) nb (fun _ _ _ _ => none)
      (fun _ => none) n3 nb (fun _ _ _ _ => none) (fun _ _ _ _ => none) n3 n3 n3
      (fun co w y =>
        (Option.casesOn (st.memDefs.find? y) none fun mp =>
          Ty.casesOn mp.1 none
            (fun m => if Nat.beq m w && isStdBitWidth w then (I.gpr.condOfCmp? co).bind fun cc =>
              (tryAddr I st .default mp.2 fun aa =>
                (I.gpr.cmpMem co w aa (.imm 0#w) (.flag cc)).map fun _ =>
                  .cmpZeroMem co w y aa cc) <|>
              (tryAddrZext I st mp.2 fun rb ri sc d =>
                (I.gpr.cmpMemZextIdx co w rb ri sc d (.imm 0#w) (.flag cc)).map fun _ =>
                  .cmpZeroMemZext co w y rb ri sc d cc) else none)
            (fun _ => none) (fun _ _ => none)) <|>
        (findGprFor I true st.regs (.var y)).bind fun r =>
          if widenZextCmp? I st.regs co w y r &&
              (I.gpr.cmpZeroJcc co 64 r (lname "" 0)).isSome then some (.cmpZero co 64 r)
          else if (I.gpr.cmpZeroJcc co w r (lname "" 0)).isSome then some (.cmpZero co w r)
          else if isStdBitWidth w then (I.gpr.condOfCmp? co).bind fun cc =>
            (I.gpr.op (.cmp co (.bits w)) (.gpr r, .imm 0#w, ()) (.flag cc, ()) .default).map
              fun _ => .cmpZeroFlag co w y r cc else none)
      (fun neg w y c => (findGprFor I true st.regs (.var y)).map fun r =>
        .testImm neg w r (c.setWidth w))
      n3 (fun _ _ _ _ => none) n2 n3 nb n2 (fun _ _ => none)
      (fun o av? ai bv? bi => I.vec.fcmpJcc?.bind fun fn =>
        tryArg I st [] f64 (defToF64Arg av? ai) fun pa =>
          tryArg I st [] f64 (defToF64Arg bv? bi) fun pb =>
            (fn o .d pa pb (o == .eq) (lname "" 0)).map fun _ => .fcmpF64 o pa pb)
  let flagCmp : R := Option.casesOn (st.defs.find? x) none fun df =>
    DefFact.casesOn (motive := fun _ => R) df (fun _ _ => none) nb (fun _ _ _ _ => none)
      (fun _ => none) n3 nb (fun _ _ _ _ => none) (fun _ _ _ _ => none) n3 n3 n3
      (fun co w y => (cmpZeroFlagCond? I st.defs st.flags co w y).map .flag) (fun _ _ _ _ => none)
      n3 (fun _ _ _ _ => none) n2 n3 nb n2 (fun _ _ => none) (fun _ _ _ _ _ => none)
  (findFlagFor I st.regs (.var x)).map .flag <|> flagCmp <|>
    (findGprFor I true st.regs (.var x)).map .gpr <|> defCond <|>
    (findSlotGpr nslots st.slots x).map .slot
/-- `true` when `h.pre` at `ip` emits no moves or flag clears. -/
def preEmpty {I : Isa} (h : I.Hints) (ip : Nat) : Bool :=
  Option.casesOn (h.pre.find? ip) true fun ps => !ps.clearFlags && ps.moves.isEmpty
def zeroMoveJump? {rs : List Ty} (I : Isa) (h : I.Hints) (ip : Nat) (st : SymState I)
    (e : Expr VNat LNat rs) : Option Nat :=
  Expr.casesOn (motive_1 := fun _ => Option Nat) e
    (fun _ _ => none) (fun _ _ => none) (fun _ _ => none) (fun _ _ _ => none) (fun _ _ _ => none)
    (fun _ {_ _} _ _ _ => none) (fun _ {_ _} _ _ _ => none) (fun _ {_ _} _ _ => none)
    (fun _ _ {_} _ _ => none) (fun _ _ _ => none)
    (fun j args => if !preEmpty h ip then none else
      (h.entry.find? j).bind fun en => (jumpTargets I args en.ploc).bind fun argTgts =>
        if (en.live ++ argTgts).all
            (fun p => jumpLocOk I h.nslots p.2 && holdsLoc I st p.1 p.2) &&
            entryZOk I st en argTgts then some j else none)
    (fun _ => none) (fun _ {_} _ => none) none (fun _ _ => none)
def tgtLab (fwd : Trie Nat) (j : Nat) : Nat := fwd.getD j j
def firstNonFwd {rs : List Ty} (fwd : Trie Nat) :
    {sig : List (List Ty)} → Blocks VNat LNat rs sig → Nat → Option Nat → Option Nat
  | _, .nil, _, ft => ft | _, .cons _ bs, lid, ft =>
    if (fwd.find? lid).isSome then firstNonFwd fwd bs (lid + 1) ft else some lid
  termination_by structural _ bs _ _ => bs
def jnzMode {rs : List Ty} (I : Isa) (h : I.Hints) (ipT ipE : Nat) (st : SymState I)
    (canInv : Bool) (t e : Expr VNat LNat rs) (ft : Option Nat)
    (fwd : Trie Nat := .empty) : Bool × Option Nat :=
  match zeroMoveJump? I h ipT st t, if canInv then zeroMoveJump? I h ipE st e else none with
  | some jt, some je => if ft == some (tgtLab fwd jt) then (true, some je) else (false, some jt)
  | some jt, none => (false, some jt) | none, some je => (true, some je)
  | none, none => (canInv && h.invertJnz.getD (ipE - 1) false, none)
def gprThread? {rs : List Ty} (I : Isa) (h : I.Hints) (fn : Sym) (ipT : Nat) (st1 : SymState I)
    (r : I.Reg) (arm : Expr VNat LNat rs) (fwd : Trie Nat := .empty) : Option Nat :=
  Expr.casesOn (motive_1 := fun _ => Option Nat) arm
    (fun _ _ => none) (fun _ _ => none) (fun _ _ => none) (fun _ _ _ => none) (fun _ _ _ => none)
    (fun _ {_ _} _ _ _ => none) (fun _ {_ _} _ _ _ => none) (fun _ {_ _} _ _ => none)
    (fun _ _ {_} _ _ => none) (fun _ _ _ => none)
    (fun j args =>
      let cl := (I.gpr.jnzGpr r (lname fn (tgtLab fwd j))).2
      let stB := { st1 with regs := killRegs I I.frame.scratch [] cl st1.regs
                            zeroExt32 := killZeroExt I.frame.scratch st1.zeroExt32
                            flags := killFlags I cl st1.flags, scrConsts := [], scrAddr := none }
      zeroMoveJump? (rs := rs) I h ipT stB (.jump j args))
    (fun _ => none) (fun _ {_} _ => none) none (fun _ _ => none)
def threadFusedArm {rs : List Ty} (I : Isa) (h : I.Hints) (fn : Sym) (ipA : Nat)
    (st1 : SymState I) (emit : Sym → Option (List I.Directive × FlagMask))
    (arm : Expr VNat LNat rs) (fwd : Trie Nat := .empty) (vClob : List I.VReg := []) :
    Option (Nat × List I.Directive × SymState I) :=
  Expr.casesOn (motive_1 := fun _ => Option (Nat × List I.Directive × SymState I)) arm
    (fun _ _ => none) (fun _ _ => none) (fun _ _ => none) (fun _ _ _ => none) (fun _ _ _ => none)
    (fun _ {_ _} _ _ _ => none) (fun _ {_ _} _ _ _ => none) (fun _ {_ _} _ _ => none)
    (fun _ _ {_} _ _ => none) (fun _ _ _ => none)
    (fun j _ => (emit (lname fn (tgtLab fwd j))).bind fun p =>
      let stB := { st1 with regs := killRegs I I.frame.scratch vClob p.2 st1.regs
                            zeroExt32 := killZeroExt I.frame.scratch st1.zeroExt32
                            flags := killFlags I p.2 st1.flags, scrConsts := [], scrAddr := none }
      if zeroMoveJump? I h ipA stB arm == some j then some (j, p.1, stB) else none)
    (fun _ => none) (fun _ {_} _ => none) none (fun _ _ => none)
def fuseJnzChoice {rs : List Ty} (I : Isa) (h : I.Hints) (fn : Sym) (nl ipT ipE : Nat)
    (st1 : SymState I) (t e : Expr VNat LNat rs) (ft : Option Nat)
    (emit : Bool → Sym → Option (List I.Directive × FlagMask))
    (fwd : Trie Nat := .empty) :
    Option (Bool × Option Nat × List I.Directive × SymState I) :=
  let invChoice := h.invertJnz.getD (ipE - 1) false
  (emit invChoice (lname fn nl)).map fun (brNl, clNl) =>
    let stNl := { st1 with regs := killRegs I I.frame.scratch [] clNl st1.regs
                           zeroExt32 := killZeroExt I.frame.scratch st1.zeroExt32
                           flags := killFlags I clNl st1.flags, scrConsts := [], scrAddr := none }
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
  let stCmp := { st1 with regs := killRegs I I.frame.scratch [] cl st1.regs
                          zeroExt32 := killZeroExt I.frame.scratch st1.zeroExt32
                          flags := fl, scrConsts := [], scrAddr := none }
  let stB := { stCmp with regs := killRegs I I.frame.scratch [] FlagMask.none stCmp.regs
                          zeroExt32 := killZeroExt I.frame.scratch stCmp.zeroExt32
                          flags := killFlags I FlagMask.none stCmp.flags
                          scrConsts := [], scrAddr := none }
  let p := jnzMode I h ipT ipE stB true t e ft fwd
  let sym := lname fn (match p.2 with | some j => tgtLab fwd j | none => nl)
  (p.1, p.2, cmpCode ++ I.gpr.jcc (if p.1 then I.gpr.negCond cc else cc) sym, stB)
/-- Branch selection for `jnz`: `(inverted?, threaded target, branch code, state after branch)`. -/
def jnzSetup {rs : List Ty} (I : Isa) (h : I.Hints) (fn : Sym) (nl ipT ipE : Nat)
    (st1 : SymState I) (t e : Expr VNat LNat rs) (ft : Option Nat) (cond : JnzCond I)
    (fwd : Trie Nat := .empty) : Option (Bool × Option Nat × List I.Directive × SymState I) :=
  match cond with
  | .flag cc =>
    let stB := { st1 with regs := killRegs I I.frame.scratch [] FlagMask.none st1.regs
                          zeroExt32 := killZeroExt I.frame.scratch st1.zeroExt32
                          flags := killFlags I FlagMask.none st1.flags
                          scrConsts := [], scrAddr := none }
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
      let stB := { st1 with regs := killRegs I I.frame.scratch [] p.2 st1.regs
                            zeroExt32 := killZeroExt I.frame.scratch st1.zeroExt32
                            flags := killFlags I p.2 st1.flags, scrConsts := [], scrAddr := none }
      some (false, tg, p.1, stB)
  | .slot idx =>
    let stB := { st1 with regs := killRegs I I.frame.scratch [] FlagMask.all st1.regs
                          zeroExt32 := killZeroExt I.frame.scratch st1.zeroExt32
                          flags := killFlags I FlagMask.all st1.flags
                          scrConsts := [], scrAddr := none }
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
  | .fcmpF64 o pa pb =>
    let inv := o == .eq; let emit (l : Sym) := I.vec.fcmpJcc?.bind fun fn => fn o .d pa pb inv l
    let thread? := if inv then threadFusedArm I h fn ipE st1 emit e fwd I.vec.vecScratch
      else threadFusedArm I h fn ipT st1 emit t fwd I.vec.vecScratch
    match thread? with
    | some (j, br, stB) => some (inv, some j, br, stB)
    | none =>
      (emit (lname fn nl)).map fun (br, cl) =>
        let stB := { st1 with regs := killRegs I I.frame.scratch I.vec.vecScratch cl st1.regs
                              zeroExt32 := killZeroExt I.frame.scratch st1.zeroExt32
                              flags := killFlags I cl st1.flags, scrConsts := [], scrAddr := none }
        (inv, none, br, stB)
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
def rmwFact (w : Nat) (df : DefFact) : Option (RmwOp × Nat × Arg VNat (.bits w)) :=
  let R := Option (RmwOp × Nat × Arg VNat (.bits w))
  let d3 : Nat → Nat → Nat → R := fun _ _ _ => none
  let db : Nat → Nat → BitVec 64 → R := fun _ _ _ => none; let d2 : Nat → Nat → R := fun _ _ => none
  DefFact.casesOn (motive := fun _ => R) df
    (fun x d => if Nat.beq w 64 then some (.add, x, .imm (d.setWidth w)) else none) db
    (fun x y sh d =>
      if Nat.beq w 64 && Nat.beq sh 0 && d == 0#64 then some (.add, x, .var y) else none)
        (fun _ => none)
    (fun w' x y => if Nat.beq w' w then some (.and, x, .var y) else none)
    (fun w' x c => if Nat.beq w' w then some (.and, x, .imm (c.setWidth w)) else none)
    (fun w' op x y => if Nat.beq w' w then some (op, x, .var y) else none)
    (fun w' op x c => if Nat.beq w' w then some (op, x, .imm (c.setWidth w)) else none)
    d3 d3 d3 (fun _ _ _ => none) (fun _ _ _ _ => none) d3 (fun _ _ _ _ => none) d2 d3 db d2
      (fun _ _ => none) (fun _ _ _ _ _ => none)
set_option backward.match.sparseCases true in
def tryRmwHalf (I : Isa) (st1 : SymState I) (vh : VariantHint) (n : Nat)
    (op : RmwOp) (x : Nat) (other : Arg VNat (.bits n)) (addr : Arg VNat i64) :
    Option (List I.Directive × FlagMask) :=
  match st1.memDefs.find? x with
  | some (.bits m, loadAddr) =>
    if Nat.beq m n then
      tryAddr I st1 .default loadAddr fun aa1 => tryAddr I st1 vh addr fun aa2 =>
        if aa1 == aa2 then tryArg I st1 [] (.bits n) other fun pb =>
          I.gpr.rmwMem n (op.toOpCode n) aa1 pb
        else none
    else none
  | _ => none

set_option backward.match.sparseCases true in
def tryRmwStore (I : Isa) (st1 : SymState I) (vh : VariantHint) :
    (t : Ty) → Arg VNat t → Arg VNat i64 → Option (List I.Directive × FlagMask)
  | .bits n, .var y, addr =>
    if !Nat.ble n 64 then none
    else match st1.defs.find? y with
      | some (.truncVar wWide n' a) =>
        if !(Nat.beq n' n && Nat.blt n wWide && Nat.ble wWide 64) then none
        else match st1.defs.find? a with
          | some df => (rmwFact wWide df).bind fun (op, x, rhs) =>
              let tryZ (z : Nat) (other : Arg VNat (.bits wWide)) :=
                match st1.defs.find? z with
                | some (.zextVar m w' u) =>
                  if Nat.beq m n && Nat.beq w' wWide then
                    tryRmwHalf I st1 vh n op u (truncArgBits n other) addr else none
                | _ => none
              tryZ x rhs <|> if op.isComm then match rhs with
                | .var z2 => tryZ z2 (.var x) | .imm _ => none else none
          | none => none
      | some df => (rmwFact n df).bind fun (op, x, rhs) =>
          tryRmwHalf I st1 vh n op x rhs addr <|> if op.isComm then match rhs with
            | .var z => tryRmwHalf I st1 vh n op z (.var x) addr | .imm _ => none else none
      | none => none
  | _, _, _ => none
def preferStoreImm (I : Isa) (t : Ty) (v : Arg VNat t) : Bool :=
  Ty.casesOn (motive := fun t => Arg VNat t → Bool) t (fun _ => false)
    (fun n v => Arg.casesOn v (fun _ => false) fun c => I.gpr.preferStoreRegImm n (c.setWidth 64))
    (fun _ _ => false) (fun _ _ _ => false) v
def lowerStore (I : Isa) (st1 : SymState I) (vh : VariantHint)
    (t : Ty) (v : Arg VNat t) (addr : Arg VNat i64) : Option (List I.Directive × SymState I) :=
  let vecStore (u : Ty) (vu : Arg VNat u) : Option (List I.Directive × SymState I) :=
    (tryArg I st1 [] u vu fun pa =>
      PArg.casesOn (motive := fun _ _ => Option (List I.Directive × FlagMask)) pa
      (fun _ => none) (fun vs => tryAddr I st1 vh addr (I.vec.vstore u vs))
      (fun _ => none) (fun _ => none)).map fun p =>
      (p.1, { st1 with regs := killRegs I I.frame.scratch I.vec.vecScratch p.2 st1.regs
                       memDefs := .empty, zeroExt32 := killZeroExt I.frame.scratch st1.zeroExt32
                       flags := killFlags I p.2 st1.flags, scrConsts := [], scrAddr := none })
  let gprStore (u : Ty) (vu : Arg VNat u) : Option (List I.Directive × SymState I) :=
    if !isGprTy I u then none
    else
      let st? : Option (List I.Directive × FlagMask × List (I.Reg × BitVec 64) ×
          Option (ScrAddr I.Reg)) :=
        tryArgPref I st1 [] (preferStoreImm I u vu) u vu fun pa =>
          lowerStoreAddrScr I st1 vh u pa addr
      let rmw? : Option (List I.Directive × FlagMask × List (I.Reg × BitVec 64) ×
          Option (ScrAddr I.Reg)) :=
        (tryRmwStore I st1 vh u vu addr).map fun p => (p.1, p.2, [], none)
      (st? <|> rmw?).map fun p =>
        (p.1, { st1 with regs := killRegs I I.frame.scratch [] p.2.1 st1.regs, memDefs := .empty
                         zeroExt32 := killZeroExt I.frame.scratch st1.zeroExt32
                         flags := killFlags I p.2.1 st1.flags
                         scrConsts := p.2.2.1, scrAddr := p.2.2.2 })
  Ty.casesOn (motive := fun t => Arg VNat t → Option (List I.Directive × SymState I)) t
    (gprStore .bool) (fun n => gprStore (.bits n)) (fun f => vecStore (.float f))
    (fun a b => vecStore (.pair a b)) v
/-- `some (m, n, x)` when the operation is `sext m n (.var x)`. -/
def sextVar? {sig ts : List Ty} (code : OpCode sig ts) (args : Tup (Arg VNat) sig) :
    Option (Nat × Nat × Nat) :=
  let R := Option (Nat × Nat × Nat)
  let A := Arg VNat; let t1 : ∀ t, Tup A [t] → R := fun _ _ => none
  let t2 : ∀ t, Tup A [t, t] → R := fun _ _ => none
  let b1 : ∀ n, Tup A [.bits n] → R := fun _ _ => none
  let b2 : ∀ n, Tup A [.bits n, .bits n] → R := fun _ _ => none
  let bx : ∀ m (_ : Nat), Tup A [.bits m] → R := fun _ _ _ => none
  let s2 : ∀ t (_ : BitVec 8), Tup A [t, t] → R := fun _ _ _ => none
  OpCode.casesOn (motive := fun sig _ _ => Tup (Arg VNat) sig → R) code
    t1 t2 t2 t2 t1 t2 t2 t2 t1 (fun _ _ _ => none) t2 t2 t2 t2 t2 (fun _ _ => none)
    (fun _ _ => none) t1 b1 b1 b1 b1 b1 (fun _ _ _ _ _ => none) (fun _ _ => none)
    (fun _ _ _ _ => none) bx
    (fun m n a => Arg.casesOn a.1 (fun x => some (m, n, x)) (fun _ => none)) bx (fun _ _ => none)
    (fun _ _ => none) (fun _ _ => none) b2 b2 b2 b2 b2 b2 b2 b2 b2 b2 (fun _ _ _ => none)
    (fun _ _ _ => none) (fun _ _ _ _ => none) (fun _ _ _ => none) t2 s2 s2 (fun _ => none)
    (fun _ => none) (fun _ => none) (fun _ _ _ => none) t1 (fun _ _ _ => none)
    (fun _ _ _ _ => none) (fun _ _ _ _ => none) s2 (fun _ _ _ => none) t2 t2 t2 t2
    (fun _ _ => none) t1 t1 t1 (fun _ _ _ _ _ => none) (fun _ _ _ => none) (fun _ _ _ => none)
    (fun _ _ _ => none) (fun _ _ _ => none) (fun _ _ _ => none) (fun _ _ _ => none)
    (fun _ _ => none) t1 args
/-- `some x` when the operation is `cmp co (.var x) (.imm _)` or `cmp co (.imm _) (.var x)`. -/
def cmpVarImm? {sig ts : List Ty} (code : OpCode sig ts) (args : Tup (Arg VNat) sig) : Option Nat :=
  let A := Arg VNat; let t1 : ∀ t, Tup A [t] → Option Nat := fun _ _ => none
  let t2 : ∀ t, Tup A [t, t] → Option Nat := fun _ _ => none
  let b1 : ∀ n, Tup A [.bits n] → Option Nat := fun _ _ => none
  let b2 : ∀ n, Tup A [.bits n, .bits n] → Option Nat := fun _ _ => none
  let bx : ∀ m (_ : Nat), Tup A [.bits m] → Option Nat := fun _ _ _ => none
  let s2 : ∀ t (_ : BitVec 8), Tup A [t, t] → Option Nat := fun _ _ _ => none
  let onCmp (_ : CmpOp) (t m : Ty) (_ : m = t.mask) : Tup (Arg VNat) [t, t] → Option Nat :=
    Ty.casesOn (motive := fun t => Tup (Arg VNat) [t, t] → Option Nat) t (fun _ => none)
      (fun _ ab => Arg.casesOn ab.1
        (fun x => Arg.casesOn ab.2.1 (fun _ => none) (fun _ => some x))
        (fun _ => Arg.casesOn ab.2.1 (fun x => some x) (fun _ => none)))
      (fun _ => (fun _ => none)) (fun _ _ => (fun _ => none))
  OpCode.casesOn (motive := fun sig _ _ => Tup (Arg VNat) sig → Option Nat) code
    t1 t2 t2 t2 t1 t2 t2 t2 t1 (fun _ _ _ => none) t2 t2 t2 t2 t2 (fun _ _ => none)
    (fun _ _ => none) t1 b1 b1 b1 b1 b1 onCmp (fun _ _ => none) (fun _ _ _ _ => none) bx bx bx
    (fun _ _ => none) (fun _ _ => none) (fun _ _ => none) b2 b2 b2 b2 b2 b2 b2 b2 b2 b2
    (fun _ _ _ => none) (fun _ _ _ => none) (fun _ _ _ _ => none) (fun _ _ _ => none) t2 s2 s2
    (fun _ => none) (fun _ => none) (fun _ => none) (fun _ _ _ => none) t1 (fun _ _ _ => none)
    (fun _ _ _ _ => none) (fun _ _ _ _ => none) s2 (fun _ _ _ => none) t2 t2 t2 t2
    (fun _ _ => none) t1 t1 t1 (fun _ _ _ _ _ => none) (fun _ _ _ => none) (fun _ _ _ => none)
    (fun _ _ _ => none) (fun _ _ _ => none) (fun _ _ _ => none) (fun _ _ _ => none)
    (fun _ _ => none) t1 args
/-- `true` when `op` (results from `nv'`, at `ip'`, no pre-step, not elided) lowers through a
memory-operand fusion (`tryFuseCmp`/`tryLoadSext`) in state `st`. -/
def fusesLoad {ts : List Ty} (I : Isa) (h : I.Hints) (st : SymState I) (nv' ip' : Nat)
    (op : Op VNat ts) : Bool :=
  (h.pre.find? ip').isNone && !(h.elide.getD ip' false) &&
    Option.casesOn (resolveDsts I h ts nv') false fun dsts =>
      let vh := h.variant.getD ip' .default
      (tryFuseCmp I st vh op.code op.args dsts).isSome ||
        (tryLoadSext I st vh op.code op.args dsts).isSome
set_option backward.match.sparseCases true in
/-- Untrusted lookahead deferring `load t a` (var `nv`, at `ip`) to its memory-operand consumers:
an immediately following `sext m n (.var nv)` into the same register (`tryLoadSext`), or
`cmp (.var nv) imm` into a flag (`tryFuseCmp`) feeding a `jnz` whose one arm is such a `sext` and
whose other arm is a jump never mentioning `nv`. Soundness is checked by the consumers. -/
def loadSextNext {rs : List Ty} (I : Isa) (h : I.Hints) (nv ip : Nat) (st : SymState I) (t : Ty)
    (a : Arg VNat i64) (e : Expr VNat LNat rs) : Bool :=
  let st' := { st with memDefs := st.memDefs.insert nv (t, a) }
  let sextAt : Nat → Nat → Expr VNat LNat rs → Bool := fun ip' nv' e' =>
    match e' with
    | .let_ op _ => match sextVar? op.code op.args with
      | some (_, _, x) =>
        Nat.beq x nv && h.dest.find? nv' == h.dest.find? nv && fusesLoad I h st' nv' ip' op
      | none => false
    | _ => false
  (isGprTy I t && (sextAt (ip + 1) (nv + 1) e ||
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
    | _ => false)) ||
  ((vecWidth? I t).isSome && (I.vec.vffmaMem?.isSome || I.vec.vfcvtMem?.isSome) &&
    match e with
    | .let_ (ts := ts) op k =>
      let stv := { st' with vecWidths := match vecWidth? I t with
        | some w => st.vecWidths.insert nv w | none => st.vecWidths }
      ffmaLoadOp? I h stv nv (nv + 1) (ip + 1) op &&
        exprFreeOfVarL h nv (k (Tup.levels ts (nv + 1))) (nv + 1 + ts.length) 0
    | _ => false)
def lowerLoad (I : Isa) (h : I.Hints) (nv ip : Nat) (st1 : SymState I) (t : Ty) (a : Arg VNat i64)
    (fuse : Bool := false) : Option (List I.Directive × SymState I) :=
  if h.elide.getD ip false || fuse then
    if isGprTy I t then some ([], { st1 with memDefs := st1.memDefs.insert nv (t, a) })
    else if (vecWidth? I t).isSome then
      some ([], { st1 with memDefs := st1.memDefs.insert nv (t, a)
                           vecWidths := match vecWidth? I t with
                             | some w => st1.vecWidths.insert nv w | none => st1.vecWidths })
    else none
  else
    let vh := h.variant.getD ip .default
    Option.casesOn (h.dest.find? nv) none fun loc => Loc.casesOn loc
      (fun d => if !(isAllocGpr I h.saved d && isGprTy I t) then none
        else (lowerLoadAddrScr I st1 vh t d a).map fun p =>
          let isZ32 := I.gpr.zeroUpper32Load && tyEq t (.bits 32)
          let rl := if I.gpr.zeroExtLoad || isZ32 then RegLoc.gprZ d else .gpr d
          let zExt := killZeroExt (d :: I.frame.scratch) st1.zeroExt32
          (p.1, { st1 with
            regs := (.var nv, rl) :: killRegs I (d :: I.frame.scratch) [] p.2.1 st1.regs
            zeroExt32 := if isZ32 then d :: zExt else zExt, flags := killFlags I p.2.1 st1.flags
            scrConsts := p.2.2.1, scrAddr := killScrAddr [d] p.2.2.2 }))
      (fun vd => (vecWidth? I t).bind fun w =>
        if !isAllocVec I vd then none
        else (tryAddr I st1 vh a (I.vec.vload t vd)).map fun p =>
          (p.1, { st1 with
            regs := (.var nv, .vec vd) ::
              killRegs I I.frame.scratch (vd :: I.vec.vecScratch) p.2 st1.regs
            vecWidths := st1.vecWidths.insert nv w
            zeroExt32 := killZeroExt I.frame.scratch st1.zeroExt32
            flags := killFlags I p.2 st1.flags, scrConsts := [], scrAddr := none }))
      (fun _ => none) (fun _ _ => none)
/-- `true` when target `I` elides the stack frame completely for a 0-slot leaf function.
Checks `E.callees.isEmpty && tables.isEmpty && !E.hasStackAlloc && !E.hasCallInd` so functions
with `callTable`, `stackalloc`, or `callInd` never elide their stack frame. -/
def isZeroLeaf (I : Isa) (h : I.Hints) (E : Ext) (tables : List CallTable := []) : Bool :=
  I.frame.leafZeroFrame && Nat.beq h.totalSlots 0 && E.callees.isEmpty && tables.isEmpty &&
    !E.hasStackAlloc && !E.hasCallInd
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
    | none => .error "tail: shuffle" | some (sc, st') =>
      .ok (mc ++ sc ++ canonAbiCode I locs (abiSkips I st'.regs st'.zeroExt32 args locs) ++
        I.frame.epilogueVzero (usesYmm && abiVecs128Ok ts) ++
        fnRestoreEpilogue I h E tables ++ tail, nv, nl, ip + 1)
set_option backward.match.sparseCases true in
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
      | some (_, st2) => match stepPre I h (ip + 1) st2 with
        | some (_, stAfter) => match findJnzCond I h.nslots stAfter nv with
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
          | some (.fcmpF64 o pa pb) =>
            (I.vec.fcmpJcc?.bind fun f => f o .d pa pb (o == .eq) (lname fn nl)).isSome
          | _ => false
        | none => false
      | none => false
  | _, _ => false
def isLeaDeferCand {sig ts : List Ty} (shr : Bool) (selNeg : Bool := false)
    (_mulAdd : Bool := false) (code : OpCode sig ts) : Bool :=
  let b3264 (t : Ty) : Bool := Ty.casesOn t false (fun w => Nat.beq w 32 || Nat.beq w 64)
    (fun _ => false) (fun _ _ => false)
  let addSub (t : Ty) : Bool := Ty.casesOn t false
    (fun w => Nat.beq w 32 || Nat.beq w 64 || (selNeg && [8, 16].contains w))
    (fun _ => false) (fun _ _ => false)
  let shrB (t : Ty) : Bool := shr && b3264 t
  let negNotXor (t : Ty) : Bool := Ty.casesOn t false
    (fun w => selNeg && [8, 16, 32, 64].contains w) (fun _ => false) (fun _ _ => false)
  let ft : Ty → Bool := fun _ => false; let fn : Nat → Bool := fun _ => false
  let f2 : Ty → Ty → Bool := fun _ _ => false; let fb : Ty → BitVec 8 → Bool := fun _ _ => false
  OpCode.casesOn (motive := fun _ _ _ => Bool) code
    ft addSub addSub b3264 negNotXor shrB ft negNotXor negNotXor fb b3264 shrB shrB ft ft fn fn ft
    fn fn fn fn fn (fun _ _ _ _ => false) ft (fun _ _ _ => false)
    (fun m n => Nat.beq m 32 && Nat.beq n 64) (fun _ _ => false)
    (fun w srcW => shr && (Nat.beq w 32 || Nat.beq w 64) && Nat.blt 0 srcW && Nat.blt srcW w) fn
    fn fn fn fn fn fn fn fn fn fn fn fn f2 f2 (fun _ _ _ => false) fb ft fb fb false false false
    (fun _ _ => false) ft f2 (fun _ _ _ => false) (fun _ _ _ => false) fb f2 ft ft ft ft ft ft ft
    ft (fun _ _ _ _ => false) (fun _ _ => false) (fun _ _ => false) (fun _ _ => false)
    (fun _ _ => false) (fun _ _ => false) f2 (fun _ => false) ft
/-- Lookahead deferring shift/add/sub arithmetic feeding a single-use `tryLeaArith` consumer.
Single-use-ness (`nv` dead in the continuation after the consumer) is read in O(1) from the
untrusted `h.deferLea` hint (computed natively by `deferScan`) instead of an in-kernel
`exprFreeOfVar` walk of the rest of the block. -/
def deferLeaNext {rs : List Ty} (I : Isa) (h : I.Hints) (nv ip : Nat)
    (st1 : SymState I) {ts : List Ty} (op : Op VNat ts) (k' : Expr VNat LNat rs) : Bool :=
  if !isLeaDeferCand I.gpr.deferShiftAlu I.gpr.selectNeg?.isSome I.gpr.mulAdd?.isSome op.code
  then false
  else match ts, k' with
    | [_], .let_ (ts := ts2) op2 _k2 => match recordDefC I.gpr.addrCse st1.defs op.code op.args with
      | some df => match stepPre I h (ip + 1) { st1 with defs := st1.defs.insert nv df } with
        | some (_, stAfter) => match resolveDsts I h ts2 (nv + 1) with
          | some dsts2 =>
            ((tryLeaArith I stAfter op2.code op2.args dsts2).isSome ||
              (tryShiftCmpFuse I stAfter op2.code op2.args dsts2).isSome ||
              (trySelectNeg I stAfter op2.code op2.args dsts2).isSome ||
              (tryMulAdd I stAfter op2.code op2.args dsts2).isSome) && h.deferLea.getD ip false
          | none => false
        | none => false
      | none => false
    | _, _ => false
/-- Check if `op` is `lshr/ashr (.bits w) (.var x) (.imm (w - 1))` with `w ∈ {32, 64}`. -/
def signShiftVar? {ts : List Ty} (op : Op VNat ts) : Option (Nat × Nat) :=
  let A := Arg VNat; let t1 : ∀ t, Tup A [t] → Option (Nat × Nat) := fun _ _ => none
  let t2 : ∀ t, Tup A [t, t] → Option (Nat × Nat) := fun _ _ => none
  let b1 : ∀ n, Tup A [.bits n] → Option (Nat × Nat) := fun _ _ => none
  let b2 : ∀ n, Tup A [.bits n, .bits n] → Option (Nat × Nat) := fun _ _ => none
  let bx : ∀ m (_ : Nat), Tup A [.bits m] → Option (Nat × Nat) := fun _ _ _ => none
  let s2 : ∀ t (_ : BitVec 8), Tup A [t, t] → Option (Nat × Nat) := fun _ _ _ => none
  let onShr (t : Ty) : Tup (Arg VNat) [t, t] → Option (Nat × Nat) :=
    Ty.casesOn (motive := fun t => Tup (Arg VNat) [t, t] → Option (Nat × Nat)) t (fun _ => none)
      (fun w ab => Arg.casesOn ab.1
        (fun x => Arg.casesOn ab.2.1 (fun _ => none) fun k =>
          if (Nat.beq w 32 || Nat.beq w 64) && Nat.beq (k.toNat + 1) w then some (w, x) else none)
        (fun _ => none)) (fun _ => (fun _ => none)) (fun _ _ => (fun _ => none))
  OpCode.casesOn (motive := fun sig _ _ => Tup (Arg VNat) sig → Option (Nat × Nat)) op.code
    t1 t2 t2 t2 t1 t2 t2 t2 t1 (fun _ _ _ => none) t2 onShr onShr t2 t2 (fun _ _ => none)
    (fun _ _ => none) t1 b1 b1 b1 b1 b1 (fun _ _ _ _ _ => none) (fun _ _ => none)
    (fun _ _ _ _ => none) bx bx bx (fun _ _ => none) (fun _ _ => none) (fun _ _ => none) b2 b2 b2
    b2 b2 b2 b2 b2 b2 b2 (fun _ _ _ => none) (fun _ _ _ => none) (fun _ _ _ _ => none)
    (fun _ _ _ => none) t2 s2 s2 (fun _ => none) (fun _ => none) (fun _ => none)
    (fun _ _ _ => none) t1 (fun _ _ _ => none) (fun _ _ _ _ => none) (fun _ _ _ _ => none) s2
    (fun _ _ _ => none) t2 t2 t2 t2 (fun _ _ => none) t1 t1 t1 (fun _ _ _ _ _ => none)
    (fun _ _ _ => none) (fun _ _ _ => none) (fun _ _ _ => none) (fun _ _ _ => none)
    (fun _ _ _ => none) (fun _ _ _ => none) (fun _ _ => none) t1 op.args
set_option backward.match.sparseCases true in
/-- Extra x64-only single-use deferral for:
1) `cmp (eq/ne) (and x 1) 0` feeding `trySelectBitMask` (`and $1; neg [; or $1]`);
2) `ofBool 64 b` feeding `tryAddCarry` (`adcq/sbbq $0 / $-1`);
3) `lshr/ashr x (w-1)` feeding `cmp (eq/ne) t 0; jnz` (`test %x, %x; js/jns`). -/
def deferExtraNext {rs : List Ty} (I : Isa) (h : I.Hints) (fn : Sym) (nv nl ip : Nat)
    (st1 : SymState I) {ts : List Ty} (op : Op VNat ts) (k' : Expr VNat LNat rs) : Bool :=
  if I.gpr.moviDeadFlags?.isNone && I.gpr.bitfield?.isNone then false
  else match ts, k' with
    | [.bool], .let_ (ts := ts2) op2 k2 => match recordBoolDef st1.defs op.code op.args with
      | some df@(.testBitVar _ _ _ mask) =>
        if I.gpr.bitfield?.isNone && mask != 1#64 then false
        else match stepPre I h (ip + 1) { st1 with defs := st1.defs.insert nv df } with
          | some (_, stAfter) => match resolveDsts I h ts2 (nv + 1) with
            | some dsts2 =>
              (trySelectBitMask I stAfter op2.code op2.args dsts2).isSome &&
                exprFreeOfVarL h nv (k2 (Tup.levels ts2 (nv + 1))) (nv + 1 + ts2.length) nl
            | none => false
          | none => false
      | _ => false
    | [.bits w0], .let_ (ts := ts2) op2 k2 =>
      if I.gpr.moviDeadFlags?.isNone then false else
      let ofBoolDefer := if !Nat.beq w0 64 then false else
        match recordDefC I.gpr.addrCse st1.defs op.code op.args with
        | some df@(.ofBoolVar 64 _) =>
          match stepPre I h (ip + 1) { st1 with defs := st1.defs.insert nv df } with
          | some (_, stAfter) => match resolveDsts I h ts2 (nv + 1) with
            | some dsts2 =>
              (tryAddCarry I stAfter op2.code op2.args dsts2).isSome &&
                exprFreeOfVarL h nv (k2 (Tup.levels ts2 (nv + 1))) (nv + 1 + ts2.length) nl
            | none => false
          | none => false
        | _ => false
      let signShiftDefer := match ts2, signShiftVar? op with
        | [.bool], some (w, x) => match k2 (Tup.levels [.bool] (nv + 1)) with
          | .jnz (.var cx) t e =>
            Nat.beq cx (nv + 1) && h.deferJnz.getD (ip + 1) false &&
              preEmpty h (ip + 1) && preEmpty h (ip + 2) &&
              match recordDefC I.gpr.addrCse st1.defs op.code op.args with
              | some df => match recordBoolDef (st1.defs.insert nv df) op2.code op2.args with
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
def deferScan {I : Isa} (h : I.Hints) {rs : List Ty}
    (e : Expr VNat LNat rs) (nv nl ip : Nat) (acc : DeferAcc) : DeferAcc × Nat × Nat × Nat :=
  let leaf := (acc, nv, nl, ip + 1)
  Expr.casesOn (motive_1 := fun _ => DeferAcc × Nat × Nat × Nat) e
    (fun {ts} op k =>
      let k' := k (Tup.levels ts nv)
      let accJ := List.casesOn ts acc.1 fun t0 tl => List.casesOn tl
        (Ty.casesOn t0 (Expr.casesOn (motive_1 := fun _ => Trie Bool) k' (fun _ _ => acc.1)
          (fun _ _ => acc.1) (fun _ _ => acc.1) (fun _ _ _ => acc.1) (fun _ _ _ => acc.1)
          (fun _ {_ _} _ _ _ => acc.1) (fun _ {_ _} _ _ _ => acc.1) (fun _ {_ _} _ _ => acc.1)
          (fun _ _ {_} _ _ => acc.1)
          (fun c t e' => Arg.casesOn c (fun cx =>
            if Nat.beq cx nv && exprFreeOfVar h nv t (nv + 1) && exprFreeOfVar h nv e' (nv + 1) then
              acc.1.insert ip true else acc.1) (fun _ => acc.1))
          (fun _ _ => acc.1) (fun _ => acc.1) (fun _ {_} _ => acc.1) acc.1 (fun _ _ => acc.1))
          (fun _ => acc.1) (fun _ => acc.1) (fun _ _ => acc.1)) (fun _ _ => acc.1)
      let accL := if !isLeaDeferCand I.gpr.deferShiftAlu I.gpr.selectNeg?.isSome
          I.gpr.mulAdd?.isSome op.code then acc.2
        else List.casesOn ts acc.2 fun _ tl => List.casesOn tl
          (Expr.casesOn (motive_1 := fun _ => Trie Bool) k'
            (fun {ts2} _ k2 => if exprFreeOfVar h nv (k2 (Tup.levels ts2 (nv + 1)))
                (nv + 1 + ts2.length) then acc.2.insert ip true else acc.2)
            (fun _ _ => acc.2) (fun _ _ => acc.2) (fun _ _ _ => acc.2) (fun _ _ _ => acc.2)
            (fun _ {_ _} _ _ _ => acc.2) (fun _ {_ _} _ _ _ => acc.2) (fun _ {_ _} _ _ => acc.2)
            (fun _ _ {_} _ _ => acc.2) (fun _ _ _ => acc.2) (fun _ _ => acc.2) (fun _ => acc.2)
            (fun _ {_} _ => acc.2) acc.2 (fun _ _ => acc.2)) (fun _ _ => acc.2)
      deferScan h k' (nv + ts.length) nl (ip + 1) (accJ, accL))
    (fun _ k => deferScan h (k nv) (nv + 1) nl (ip + 1) acc)
    (fun _ k => deferScan h (k nv) (nv + 1) nl (ip + 1) acc)
    (fun _ _ k => deferScan h (k nv) (nv + 1) nl (ip + 1) acc)
    (fun _ _ k => deferScan h k nv nl (ip + 1) acc)
    (fun _ {_ bs} _ k _ => deferScan h (k (Tup.levels bs nv)) (nv + bs.length) nl (ip + 1) acc)
    (fun _ {_ bs} _ _ k => deferScan h (k (Tup.levels bs nv)) (nv + bs.length) nl (ip + 1) acc)
    (fun _ {_ bs} _ k => deferScan h (k (Tup.levels bs nv)) (nv + bs.length) nl (ip + 1) acc)
    (fun _ _ {ts} body k =>
      let (acc1, nv1, nl1, ip1) := deferScan h (body nv nl) (nv + 1) (nl + 1) (ip + 1) acc
      deferScan h (k (Tup.levels ts nv1)) (nv1 + ts.length) nl1 ip1 acc1)
    (fun c t e' => Arg.casesOn c
      (fun _ =>
        let (acc1, nv1, nl1, ip1) := deferScan h e' nv (nl + 1) (ip + 1) acc
        deferScan h t nv1 nl1 ip1 acc1)
      (fun b => if b then deferScan h t nv nl (ip + 1) acc else deferScan h e' nv nl (ip + 1) acc))
    (fun _ _ => leaf) (fun _ => leaf) (fun _ {_} _ => leaf) leaf
    (fun {sig} bodies k =>
      let ls := Tup.levels sig nl
      let (acc1, nv1, nl1, ip1) := deferScan h (k ls) nv (nl + sig.length) ip acc
      deferScanBlocks h (bodies ls) nv1 nl1 ip1 acc1)
  termination_by structural e
def deferScanBlocks {I : Isa} (h : I.Hints) {rs : List Ty}
    {sig : List (List Ty)} (bs : Blocks VNat LNat rs sig)
    (nv nl ip : Nat) (acc : DeferAcc) : DeferAcc × Nat × Nat × Nat :=
  Blocks.casesOn (motive_2 := fun _ _ => DeferAcc × Nat × Nat × Nat) bs (acc, nv, nl, ip)
    (fun {ts _} b bs' =>
      let (acc1, nv1, nl1, ip1) := deferScan h (b (Tup.levels ts nv)) (nv + ts.length) nl ip acc
      deferScanBlocks h bs' nv1 nl1 ip1 acc1)
  termination_by structural bs
end
/-- Fill `h.deferJnz` / `h.deferLea` for `f` (the mid-end function later passed to `lowerFn`). -/
def addDeferHints {I : Isa} (h : I.Hints) (f : Fn) : I.Hints :=
  let (acc, _, _, _) := deferScan h (f.body VNat LNat (Tup.levels f.as 0)) f.as.length 0 0
    (.empty, .empty)
  { h with deferJnz := acc.1, deferLea := acc.2 }
set_option backward.match.sparseCases true in
def blockTrampoline? {rs : List Ty} (I : Isa) (h : I.Hints)
    (defs : Trie DefFact) (vw : Trie SlotWidth)
    (lid nv ip : Nat) {ts : List Ty} (b : Tup VNat ts → Expr VNat LNat rs) : Option Nat :=
  match h.entry.find? lid with
  | none => none | some en =>
    if !entryScopeOk nv en then none
    else match buildEntryBaseZ I h.nslots vw en.live en.liveZ
        { regs := [], slots := .empty, defs := defs, vecWidths := vw } with
      | none => none | some baseSt =>
        match bindBlockParamsZ I h.nslots ts en.ploc en.plocZ nv baseSt with
        | none => none | some initSt =>
          match b (Tup.levels ts nv) with
          | .jump j' args' =>
            match stepPre I h ip initSt, h.entry.find? j' with
            | some ([], st1), some en' => match jumpTargets I args' en'.ploc with
              | none => none | some argTgts =>
                let tgts := en'.live ++ argTgts
                if !(tgts.all fun (_, loc) => jumpLocOk I h.nslots loc) then none
                else match shuffle I h.nslots h.saved st1 tgts with
                  | some ([], st2) => if entryZOk I st2 en' argTgts then some j' else none
                  | _ => none
            | _, _ => none
          | _ => none
def collectRawFwds {rs : List Ty} (I : Isa) (h : I.Hints)
    (defs : Trie DefFact) (vw : Trie SlotWidth) (fwd : Trie Nat) (fwdTgts : Trie Bool) :
    {sig : List (List Ty)} → Blocks VNat LNat rs sig → Nat → Nat → Nat → Nat →
    Trie Nat → List Nat → Trie Nat × List Nat
  | _, .nil, _, _, _, _, raw, lids => (raw, lids)
  | _, .cons (ts := ts) b bs, lid, nv, nl, ip, raw, lids =>
    let raw1_lids :=
      if (fwd.find? lid).isNone && !(fwdTgts.getD lid false) then
        match blockTrampoline? I h defs vw lid nv ip b with
        | some j' => (raw.insert lid j', lid :: lids) | none => (raw, lids)
      else (raw, lids)
    let (nv1, nl1, d) := exprIpCount (b (Tup.levels ts nv)) (nv + ts.length) nl
    collectRawFwds I h defs vw fwd fwdTgts bs (lid + 1) nv1 nl1 (ip + d) raw1_lids.1 raw1_lids.2
def resolveTrampoline (raw fwd : Trie Nat) : Nat → Nat → Option Nat
  | 0, _ => none
  | fuel + 1, cur => Option.casesOn (raw.find? cur) (some (fwd.getD cur cur))
      (resolveTrampoline raw fwd fuel)
  termination_by structural fuel _ => fuel
def findGroupFwds {rs : List Ty} (I : Isa) (h : I.Hints) (st : SymState I)
    {sig : List (List Ty)} (bodies : Blocks VNat LNat rs sig)
    (k : Expr VNat LNat rs) (nv nl ip : Nat)
    (fwd : Trie Nat) (fwdTgts : Trie Bool) : Trie Nat × Trie Bool :=
  let (nv1, nl1, d) := exprIpCount k nv (nl + sig.length)
  let (raw, lids) :=
    collectRawFwds I h st.defs st.vecWidths fwd fwdTgts bodies nl nv1 nl1 (ip + d) .empty []
  lids.foldl
    (fun (f, ft) lid => match resolveTrampoline raw fwd (sig.length + 1) lid with
      | some m =>
        if (raw.find? m).isNone && (fwd.find? m).isNone && m != lid then
          (f.insert lid m, ft.insert m true) else (f, ft)
      | none => (f, ft))
    (fwd, fwdTgts)
def ccmpKillState (I : Isa) (st : SymState I) (cl : FlagMask) : SymState I :=
  { st with
    regs := killRegs I I.frame.scratch [] cl st.regs
    zeroExt32 := killZeroExt I.frame.scratch st.zeroExt32
    flags := none, scrConsts := [], scrAddr := none }
def ccmpStartCond? (I : Isa) (cond : JnzCond I) :
    Option (I.Cond × List I.Directive × FlagMask × Bool) :=
  match cond with
  | .flag cc => some (cc, [], FlagMask.none, false) | .cmpZero co w r =>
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
set_option backward.match.sparseCases true in
def ccmpCanStep? {rs : List Ty} (I : Isa) (h : I.Hints) (nv nl ip : Nat)
    (st : SymState I) (targetJ : Nat) (brCond : I.Cond) (reqNonCb : Bool := false) :
    Expr VNat LNat rs → Bool
  | .let_ (ts := [.bool]) op k => match k (Tup.levels [.bool] nv) with
    | .jnz (.var cx) t e => match ccmpAsCmp? op.code op.args with
      | some ⟨_, co, a, b⟩ =>
        Nat.beq cx nv && h.deferJnz.getD ip false && preEmpty h ip && preEmpty h (ip + 1) &&
          match ccmpPickArms? I h (nv + 1) nl (ip + 1) st targetJ brCond co a b t e with
          | some (_, _, _, ncb, _, _, _) => !reqNonCb || ncb | none => false
      | none => false
    | _ => false
  | .jnz (.var cx) t e => preEmpty h ip && match st.defs.find? cx with
    | some (.cmpZeroVar co w y) =>
      match ccmpPickArms? I h nv nl ip st targetJ brCond co (.var y) (.imm 0#w) t e with
      | some (_, _, _, ncb, _, _, _) => !reqNonCb || ncb | none => false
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
  | .error err => .error err | .ok (cRest, nv', nl', ip') =>
    .ok (I.gpr.jcc brCond (lname fn (tgtLab fwd targetJ)) ++ cRest, nv', nl', ip' + ipExtra)

set_option backward.match.sparseCases true in
mutual
def lowerExpr (I : Isa) (h : I.Hints) (E : Ext) (fn : Sym) {rs : List Ty}
    (expr : Expr VNat LNat rs) (nv nl ip : Nat) (st : SymState I) (ft : Option Nat)
    (fwd : Trie Nat := .empty) (fwdTgts : Trie Bool := .empty)
    (tables : List CallTable := []) (usesYmm : Bool := false) (spCur : Nat := 0) : Res I :=
  match expr with
  | .let_ (ts := ts) op k =>
    match stepPre I h ip st with
    | none => .error "let: pre" | some (mc, st1) =>
      let k' := k (Tup.levels ts nv)
      let df := deferJnzNext I h fn nv nl ip st1 op k' || deferLeaNext I h nv ip st1 op k' ||
        deferExtraNext I h fn nv nl ip st1 op k'
      match lowerOp I h nv ip st1 op df (h.mulHiIps.getD ip false) with
      | none => .error "let: op" | some (c, st2) =>
        prepend (mc ++ c)
          (lowerExpr I h E fn k' (nv + ts.length) nl (ip + 1) st2 ft fwd fwdTgts tables
            usesYmm spCur)
  | .roAddr sym k =>
    match stepPre I h ip st with
    | none => .error "roAddr: pre" | some (mc, st1) =>
      match lowerRoAddr I h nv st1 sym with
      | none => .error "roAddr: target/dst" | some (c, st2) =>
        prepend (mc ++ c) (lowerExpr I h E fn (k nv) (nv + 1) nl (ip + 1) st2 ft fwd fwdTgts
          tables usesYmm spCur)
  | .fnAddr sym k =>
    match stepPre I h ip st with
    | none => .error "fnAddr: pre" | some (mc, st1) =>
      match lowerFnAddr I h nv st1 sym with
      | none => .error "fnAddr: target/dst" | some (c, st2) =>
        prepend (mc ++ c) (lowerExpr I h E fn (k nv) (nv + 1) nl (ip + 1) st2 ft fwd fwdTgts
          tables usesYmm spCur)
  | .callInd fnArg (bs := bs) args k =>
    match stepPre I h ip st with
    | none => .error "callInd: pre" | some (mc, st1) =>
      match lowerCallIndStep (bs := bs) I h E nv ip st1 fnArg args usesYmm with
      | .error e => .error e | .ok (c, st4) =>
        prepend (mc ++ c) (lowerExpr I h E fn (k (Tup.levels bs nv)) (nv + bs.length) nl (ip + 1)
          st4 ft fwd fwdTgts tables usesYmm spCur)
  | .load t a k =>
    match stepPre I h ip st with
    | none => .error "load: pre" | some (mc, st1) =>
      match lowerLoad I h nv ip st1 t a (loadSextNext I h nv ip st1 t a (k nv)) with
      | none => .error "load: dst/addr" | some (c, st2) =>
        prepend (mc ++ c) (lowerExpr I h E fn (k nv) (nv + 1) nl (ip + 1) st2 ft fwd fwdTgts
          tables usesYmm spCur)
  | .store (t := t) v a k =>
    match stepPre I h ip st with
    | none => .error "store: pre" | some (mc, st1) =>
      match lowerStore I st1 (h.variant.getD ip .default) t v a with
      | none => .error "store: op/addr" | some (c, st2) =>
        prepend (mc ++ c) (lowerExpr I h E fn k nv nl (ip + 1) st2 ft fwd fwdTgts tables usesYmm
          spCur)
  | .call f (as := as) (bs := bs) args k _ =>
    match stepPre I h ip st with
    | none => .error "call: pre" | some (mc, st1) =>
      if !calleeAllowed E f as bs then .error "call: callee"
      else match I.assignArgs as, I.assignRets bs with
        | some argLocs, some retLocs => match abiTargets I args argLocs with
          | none => .error "call: imm" | some tgts =>
            match shuffle I h.nslots h.saved st1 tgts (h.deadFlags.getD ip false) with
            | none => .error "call: shuffle" | some (sc, st2) =>
              match bindAbiParams I retLocs nv (afterCallState I h.saved st2) with
              | none => .error "call: ret bind" | some st4 =>
                prepend (mc ++ sc ++
                    canonAbiCode I argLocs (abiSkips I st2.regs st2.zeroExt32 args argLocs) ++
                    I.frame.preCallVzero (usesYmm && abiVecs128Ok as) ++ I.frame.call f)
                  (lowerExpr I h E fn (k (Tup.levels bs nv)) (nv + bs.length) nl (ip + 1) st4 ft
                    fwd fwdTgts tables usesYmm spCur)
        | _, _ => .error "call: abi"
  | .callTable tbl (as := as) (bs := bs) idx args k =>
    match stepPre I h ip st with
    | none => .error "callTable: pre" | some (mc, st1) =>
      match I.frame.callIdxReg? with
      | none => .error "callTable: target" | some idxReg =>
        if !(I.isLegalTy i32 && tables.any (CallTable.beq tbl) &&
            tbl.targets.all (fun f => calleeAllowed E f as bs)) then .error "callTable: table"
        else match I.assignArgs as, I.assignRets bs, toSymArg I i32 idx with
          | some argLocs, some retLocs, some idxSa => match abiTargets I args argLocs with
            | none => .error "callTable: imm" | some tgts =>
              match shuffle I h.nslots h.saved st1 ((idxSa, .gpr idxReg) :: tgts)
                  (h.deadFlags.getD ip false) with
              | none => .error "callTable: shuffle" | some (sc, st2) =>
                match bindAbiParams I retLocs nv (afterCallState I h.saved st2) with
                | none => .error "callTable: ret bind" | some st4 =>
                  let idxCanon := if abiHeld I st2.regs st2.zeroExt32 i32 idxReg idxSa then []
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
    | none => .error "stackalloc: pre" | some (mc, st1) =>
      match I.frame.spOff? with
      | none => .error "stackalloc: target" | some spOffFn =>
        if !(E.hasStackAlloc && checkStackAllocOk size align && I.isLegalTy i64) then
          .error "stackalloc: ok"
        else
          let relOff := stackAlignUp spCur align; let spNext := relOff + size
          if !Nat.ble spNext h.allocBytes then .error "stackalloc: bounds"
          else match h.dest.find? nv with
            | some (.gpr rd) =>
              if !(isAllocGpr I h.saved rd && !(I.frame.scratch.contains rd) &&
                  rd != I.frame.sp) then .error "stackalloc: dst"
              else
                let exitLbl := nl
                match h.entry.find? exitLbl with
                | none => .error "stackalloc: entry" | some en =>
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
                    | .error err => .error err | .ok (cb, nv1, nl1, ip1) =>
                      match buildEntryBaseZ I h.nslots st1.vecWidths en.live en.liveZ
                          { regs := [], slots := .empty, defs := st1.defs,
                            vecWidths := st1.vecWidths } with
                      | none => .error "stackalloc: live" | some baseSt =>
                        match bindBlockParamsZ I h.nslots ts en.ploc en.plocZ nv1 baseSt with
                        | none => .error "stackalloc: plocs" | some initSt =>
                          let ptrOff := if h.allocBytes == 0 then 0 else 8 * h.slabBaseSlot + relOff
                          prepend (mc ++ spOffFn rd ptrOff ++ cb ++
                              [I.frame.label (lname fn exitLbl)])
                            (lowerExpr I h E fn (k (Tup.levels ts nv1)) (nv1 + ts.length)
                              nl1 ip1 initSt ft fwd fwdTgts tables usesYmm spCur)
            | _ => .error "stackalloc: dst"
  | .jnz (.imm b) t e =>
    match stepPre I h ip st with
    | none => .error "jnz: pre" | some (mc, st1) =>
      prepend mc (if b then lowerExpr I h E fn t nv nl (ip + 1) st1 ft fwd fwdTgts tables usesYmm
        spCur else lowerExpr I h E fn e nv nl (ip + 1) st1 ft fwd fwdTgts tables usesYmm spCur)
  | .jnz (.var cx) t e =>
    match stepPre I h ip st with
    | none => .error "jnz: pre" | some (mc, st1) =>
      match findJnzCond I h.nslots st1 cx with
      | none => .error "jnz: cond" | some cond =>
        match ccmpStart? I h nv nl ip st1 cond t e with
        | some (c0, st0, br0, targetJ, wantTrue, ipRest, ipEx0) =>
          prepend (mc ++ c0) (if wantTrue then
            lowerCcmpChain I h E fn e nv (nl + 1) ipRest st0 br0 targetJ ipEx0 ft fwd fwdTgts
              tables usesYmm spCur
          else lowerCcmpChain I h E fn t nv (nl + 1) ipRest st0 br0 targetJ ipEx0 ft fwd fwdTgts
            tables usesYmm spCur)
        | none =>
          match jnzSetup I h fn nl (jnzIpT nv nl ip t e) (ip + 1) st1 t e ft cond fwd with
          | none => .error "jnz: setup" | some (inv, tgt?, br, stBr) =>
            let ftT := match tgt? with | some j => some (tgtLab fwd j) | none => ft
            let ftF := match tgt? with | some _ => ft | none => none
            match lowerExpr I h E fn e nv (nl + 1) (ip + 1) stBr
                (if inv then ftT else ftF) fwd fwdTgts tables usesYmm spCur with
            | .error err => .error err | .ok (ce, nv1, nl1, ip1) =>
              match lowerExpr I h E fn t nv1 nl1 ip1 stBr
                  (if inv then ftF else ftT) fwd fwdTgts tables usesYmm spCur with
              | .error err => .error err | .ok (ct, nv2, nl2, ip2) =>
                prepend mc (if inv then finishJnzBranch I fn nl tgt? e br ct ce nv2 nl2 ip2
                            else finishJnzBranch I fn nl tgt? t br ce ct nv2 nl2 ip2)
  | .jump j args =>
    match stepPre I h ip st, h.entry.find? j with
    | some (mc, st1), some en => match jumpTargets I args en.ploc with
      | none => .error "jump: arity" | some argTgts =>
        let tgts := en.live ++ argTgts
        if !(tgts.all fun (_, loc) => jumpLocOk I h.nslots loc) then .error "jump: loc"
        else match shuffle I h.nslots h.saved st1 tgts (h.deadFlags.getD ip false) with
          | none => .error "jump: shuffle" | some (sc, st2) =>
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
  | .hlt => .ok ([], nv, nl, ip + 1) | .group (sig := sig) bodies k =>
    let ls := Tup.levels sig nl
    let (fwd', tgts') := findGroupFwds I h st (bodies ls) (k ls) nv nl ip fwd fwdTgts
    let ftK := firstNonFwd fwd' (bodies ls) nl ft
    match lowerExpr I h E fn (k ls) nv (nl + sig.length) ip st ftK fwd' tgts' tables
        usesYmm spCur with
    | .error err => .error err | .ok (ck, nv1, nl1, ip1) =>
      prepend ck (lowerBlocks I h E fn (bodies ls) nl nv1 nl1 ip1 st.defs st.vecWidths ft
        fwd' tgts' tables usesYmm spCur)
termination_by structural expr
def lowerBlocks (I : Isa) (h : I.Hints) (E : Ext) (fn : Sym) {rs : List Ty}
    {sig : List (List Ty)} (bs : Blocks VNat LNat rs sig)
    (lid nv nl ip : Nat) (defs : Trie DefFact) (vw : Trie SlotWidth) (ft : Option Nat)
    (fwd : Trie Nat := .empty) (fwdTgts : Trie Bool := .empty)
    (tables : List CallTable := []) (usesYmm : Bool := false) (spCur : Nat := 0) : Res I :=
  match bs with
  | .nil => .ok ([], nv, nl, ip) | .cons (ts := ts) b bs =>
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
      | none => .error "block: entry" | some en =>
        if !entryScopeOk nv en then .error "block: scope"
        else match buildEntryBaseZ I h.nslots vw en.live en.liveZ
            { regs := [], slots := .empty, defs := defs, vecWidths := vw } with
          | none => .error "block: live" | some baseSt =>
            match bindBlockParamsZ I h.nslots ts en.ploc en.plocZ nv baseSt with
            | none => .error "block: plocs" | some initSt =>
              let ftB := firstNonFwd fwd bs (lid + 1) ft
              match lowerExpr I h E fn (b (Tup.levels ts nv)) (nv + ts.length) nl ip initSt ftB
                  fwd fwdTgts tables usesYmm spCur with
              | .error err => .error err | .ok (cb, nv1, nl1, ip1) =>
                prepend (I.frame.label (lname fn lid) :: cb) (lowerBlocks I h E fn bs (lid + 1)
                  nv1 nl1 ip1 defs vw ft fwd fwdTgts tables usesYmm spCur)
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
      | none => .error "fn: abi bind" | some st0 =>
        match lowerExpr I h E f.name (f.body VNat LNat (Tup.levels f.as 0))
            f.as.length 0 0 st0 none .empty .empty tables (fnUsesYmm h f) with
        | .ok (c, _, _, _) => .ok (I.frame.label f.name :: (fnPrologueSave I h E tables ++ c))
        | .error e => .error e
    | _, _ => .error "fn: abi"
/-- Frame size in bytes required by `hints` on target `T`. -/
abbrev frame (T : Target) (hints : T.toIsa.Hints) : Nat := T.frame.frameSize hints.totalSlots
end Rega
end LeanQbe.T
