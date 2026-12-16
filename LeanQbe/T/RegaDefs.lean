module

public import LeanQbe.T.Target

/-!
# Shared Types, Symbolic State, and Pure Predicates for `Rega`

Factored out of `LeanQbe.T.Rega` so helper modules (`RegaZext`, `Live`) and `Rega` share the exact
`LeanQbe.T.Rega` data definitions (`RegLoc`, `SlotEntry`, `DefFact`, `SymState`, `findGprFor`)
while keeping every module well under 2,500 lines.
-/

set_option autoImplicit false
set_option backward.match.sparseCases false
set_option genSizeOf false
set_option genSizeOfSpec false
set_option genInjectivity false
set_option genCtorIdx false

@[expose] public section

namespace LeanQbe.T
namespace Rega

abbrev VNat : Ty → Type := fun _ => Nat
abbrev LNat : List Ty → Type := fun _ => Nat

set_option genCtorIdx true in
inductive RegLoc (Reg VReg Cond : Type) where
  | gpr (r : Reg) | gprZ (r : Reg) | vec (v : VReg) | flag (c : Cond)

instance {Reg VReg Cond : Type} [BEq Reg] [BEq VReg] [BEq Cond] :
    BEq (RegLoc Reg VReg Cond) where
  beq a b :=
    let f1 {α : Type} : α → Bool := fun _ => false
    RegLoc.casesOn a
      (fun x => RegLoc.casesOn b (fun y => x == y) f1 f1 f1)
      (fun x => RegLoc.casesOn b f1 (fun y => x == y) f1 f1)
      (fun x => RegLoc.casesOn b f1 f1 (fun y => x == y) f1)
      (fun x => RegLoc.casesOn b f1 f1 f1 (fun y => x == y))

set_option genCtorIdx true in
inductive SlotEntry where
  | gpr (sas : List SymArg)
  | gprZ (sas : List (SymArg × Bool))
  | vec (w : SlotWidth) (sas : List SymArg)

instance : DecidableEq SlotEntry := fun a b =>
  let isGpr (s : SlotEntry) : Prop :=
    SlotEntry.casesOn s (fun _ => True) (fun _ => False) (fun _ _ => False)
  let isGprZ (s : SlotEntry) : Prop :=
    SlotEntry.casesOn s (fun _ => False) (fun _ => True) (fun _ _ => False)
  let isVec (s : SlotEntry) : Prop :=
    SlotEntry.casesOn s (fun _ => False) (fun _ => False) (fun _ _ => True)
  SlotEntry.casesOn (motive := fun a => Decidable (a = b)) a
    (fun x => SlotEntry.casesOn (motive := fun b => Decidable (SlotEntry.gpr x = b)) b
      (fun y => if h : x = y then isTrue (h ▸ rfl)
        else isFalse fun e =>
          h (congrArg (fun s => SlotEntry.casesOn (motive := fun _ => List SymArg) s
            id (fun _ => x) (fun _ _ => x)) e))
      (fun _ => isFalse fun e => Eq.mp (congrArg isGpr e) trivial)
      (fun _ _ => isFalse fun e => Eq.mp (congrArg isGpr e) trivial))
    (fun x => SlotEntry.casesOn (motive := fun b => Decidable (SlotEntry.gprZ x = b)) b
      (fun _ => isFalse fun e => Eq.mp (congrArg isGprZ e) trivial)
      (fun y => if h : x = y then isTrue (h ▸ rfl)
        else isFalse fun e =>
          h (congrArg (fun s => SlotEntry.casesOn (motive := fun _ => List (SymArg × Bool)) s
            (fun _ => x) id (fun _ _ => x)) e))
      (fun _ _ => isFalse fun e => Eq.mp (congrArg isGprZ e) trivial))
    (fun w1 x => SlotEntry.casesOn (motive := fun b => Decidable (SlotEntry.vec w1 x = b)) b
      (fun _ => isFalse fun e => Eq.mp (congrArg isVec e) trivial)
      (fun _ => isFalse fun e => Eq.mp (congrArg isVec e) trivial)
      (fun w2 y =>
        if hw : w1 = w2 then
          if hx : x = y then isTrue (hw ▸ hx ▸ rfl)
          else isFalse fun e =>
            hx (congrArg (fun s => SlotEntry.casesOn (motive := fun _ => List SymArg) s
              (fun _ => x) (fun _ => x) (fun _ s => s)) e)
        else isFalse fun e =>
          hw (congrArg (fun s => SlotEntry.casesOn (motive := fun _ => SlotWidth) s
            (fun _ => w1) (fun _ => w1) (fun w _ => w)) e)))

def SlotEntry.slots (e : SlotEntry) : Nat :=
  SlotEntry.casesOn e (fun _ => 1) (fun _ => 1) (fun w _ => w.slots)

set_option genCtorIdx true in
inductive RmwOp where
  | add | sub | and | or | xor

def RmwOp.toOpCode (w : Nat) (op : RmwOp) : OpCode [.bits w, .bits w] [.bits w] :=
  RmwOp.casesOn op
    (.add (.bits w)) (.sub (.bits w)) (.and (.bits w)) (.or (.bits w)) (.xor (.bits w))

def RmwOp.isComm (op : RmwOp) : Bool :=
  RmwOp.casesOn op true false true true true

set_option genInjectivity true in
set_option genCtorIdx true in
inductive DefFact where
  | addImm64 (base : Nat) (disp : BitVec 64)
  | scaleOff (idx : Nat) (sh : Nat) (disp : BitVec 64)
  | addrSum (base idx : Nat) (sh : Nat) (disp : BitVec 64)
  | imm64 (c : BitVec 64)
  | andVarVar (w x y : Nat)
  | andVarImm (w x : Nat) (c : BitVec 64)
  | binVarVar (w : Nat) (op : RmwOp) (x y : Nat)
  | binVarImm (w : Nat) (op : RmwOp) (x : Nat) (c : BitVec 64)
  | sextVar (m n x : Nat)
  | zextVar (m n x : Nat)
  | truncVar (m n x : Nat)
  | cmpZeroVar (co : CmpOp) (w x : Nat)
  | testBitVar (neg : Bool) (w x : Nat) (c : BitVec 64)
  | shlVarImm (w x sh : Nat)
  /-- `x` shifted right (`sk ∈ {lsr, asr}`) by an immediate `k < w` at width `w`. -/
  | shiftVarImm (w : Nat) (sk : AluShift) (x k : Nat)
  | negVar (w x : Nat)
  | mulVarVar (w x y : Nat)
  | mulVarImm (w x : Nat) (c : BitVec 64)
  | ofBoolVar (w b : Nat)
  | vecConst (w : SlotWidth) (c : BitVec 512)
  | fcmpF64 (o : FCmpOp) (aVar? : Option Nat) (aImm : BitVec 64)
      (bVar? : Option Nat) (bImm : BitVec 64)

/-- Encode a scalar `f64` argument `(var? , imm)` into `DefFact.fcmpF64` fields. -/
def f64ArgToDef (a : Arg VNat f64) : Option Nat × BitVec 64 :=
  Arg.casesOn a (fun x => (some x, 0#64)) (fun c => (none, c))

/-- Decode `DefFact.fcmpF64` argument fields back to `Arg VNat f64`. -/
def defToF64Arg (v? : Option Nat) (imm : BitVec 64) : Arg VNat f64 :=
  Option.casesOn v? (.imm imm) fun x => .var x

/-- `recordDef` fact of `lshr`/`ashr (.bits n) (.var x) (.imm k)`. -/
def recordShiftImm (n : Nat) (sk : AluShift) (x : Nat) (k : BitVec n) : Option DefFact :=
  if Nat.ble n 64 && Nat.blt k.toNat n then some (.shiftVarImm n sk x k.toNat) else none

def DefFact.isAddr (d : DefFact) : Bool :=
  let f2 {α β : Type} : α → β → Bool := fun _ _ => false
  let f3 {α β γ : Type} : α → β → γ → Bool := fun _ _ _ => false
  let f4 {α β γ δ : Type} : α → β → γ → δ → Bool := fun _ _ _ _ => false
  DefFact.casesOn d
    (fun _ _ => true) (fun _ _ _ => true) (fun _ _ _ _ => true) (fun _ => true)
    f3 f3 f4 f4 f3 f3 f3 f3 f4 f3 f4 f2 f3 f3 f2 f2 (fun _ _ _ _ _ => false)

inductive FlagFact where
  | cmp (w : Nat) (lhs rhs : SymArg) (eqNeOnly : Bool)

structure SymState (I : Isa) where
  regs : List (SymArg × RegLoc I.Reg I.VReg I.Cond)
  slots : Trie SlotEntry
  defs : Trie DefFact
  vecWidths : Trie SlotWidth
  memDefs : Trie (Ty × Arg VNat i64) := .empty
  zeroExt32 : List I.Reg := []
  flags : Option FlagFact := none
  scrConsts : List (I.Reg × BitVec 64) := []
  scrAddr : Option (ScrAddr I.Reg) := none
  subZext : Trie (Nat × BitVec 64) := .empty

structure Ext where
  callees : List (Sym × List Ty × List Ty) := []
  exits : List Sym := []
  hasStackAlloc : Bool := false
  hasCallInd : Bool := false
  deriving Inhabited

mutual
/-- Maximum simultaneous stack-allocation byte watermark (automatic `max` overlay across
sequential `body`/`k`, `jnz` arms, and group blocks). -/
def exprMaxStackBytes {rs : List Ty} (spCur : Nat)
    (e : Expr (fun _ => Unit) (fun _ => Unit) rs) : Nat :=
  Expr.casesOn (motive_1 := fun _ => Nat) e
    (fun {ts} _ k => exprMaxStackBytes spCur (k (Tup.units ts)))
    (fun _ k => exprMaxStackBytes spCur (k ()))
    (fun _ k => exprMaxStackBytes spCur (k ()))
    (fun _ _ k => exprMaxStackBytes spCur (k ()))
    (fun _ _ k => exprMaxStackBytes spCur k)
    (fun _ _ bs _ k _ => exprMaxStackBytes spCur (k (Tup.units bs)))
    (fun _ _ bs _ _ k => exprMaxStackBytes spCur (k (Tup.units bs)))
    (fun _ _ bs _ k => exprMaxStackBytes spCur (k (Tup.units bs)))
    (fun size align {ts} body k =>
      let spNext := stackAlignUp spCur align + size
      max (max spNext (exprMaxStackBytes spNext (body () ())))
        (exprMaxStackBytes spCur (k (Tup.units ts))))
    (fun _ t e => max (exprMaxStackBytes spCur t) (exprMaxStackBytes spCur e))
    (fun _ _ => spCur) (fun _ => spCur) (fun _ _ _ => spCur) spCur
    (fun {sig} bodies k =>
      max (blocksMaxStackBytes spCur (bodies (Tup.units sig)))
        (exprMaxStackBytes spCur (k (Tup.units sig))))
termination_by structural e

/-- Block-list companion of `exprMaxStackBytes`. -/
def blocksMaxStackBytes {rs : List Ty} (spCur : Nat) {sig : List (List Ty)}
    (bs : Blocks (fun _ => Unit) (fun _ => Unit) rs sig) : Nat :=
  Blocks.casesOn (motive_2 := fun _ _ => Nat) bs spCur fun {ts} {_} b rest =>
    max (exprMaxStackBytes spCur (b (Tup.units ts))) (blocksMaxStackBytes spCur rest)
termination_by structural bs
end

abbrev Res (I : Isa) := Except String (List I.Directive × Nat × Nat × Nat)

/-! ## Pure `Bool` Equalities, Labels, and Bank Predicates -/

def slotWidthEq (a b : SlotWidth) : Bool :=
  SlotWidth.casesOn a
    (SlotWidth.casesOn b true false false false)
    (SlotWidth.casesOn b false true false false)
    (SlotWidth.casesOn b false false true false)
    (SlotWidth.casesOn b false false false true)

def symArgEq (a b : SymArg) : Bool :=
  let f1 {α : Type} : α → Bool := fun _ => false
  let f2 {α β : Type} : α → β → Bool := fun _ _ => false
  SymArg.casesOn a
    (fun x => SymArg.casesOn b (fun y => Nat.beq x y) f1 f2 f2)
    (fun x => SymArg.casesOn b f1 (fun y => Bool.beq x y) f2 f2)
    (fun w1 c1 => SymArg.casesOn b f1 f1 (fun w2 c2 => Nat.beq w1 w2 && c1 == c2) f2)
    (fun w1 c1 => SymArg.casesOn b f1 f1 f2 (fun w2 c2 => slotWidthEq w1 w2 && c1 == c2))

def regLocEq {I : Isa} (a b : RegLoc I.Reg I.VReg I.Cond) : Bool :=
  let f1 {α : Type} : α → Bool := fun _ => false
  RegLoc.casesOn a
    (fun x => RegLoc.casesOn b (fun y => x == y) f1 f1 f1)
    (fun x => RegLoc.casesOn b f1 (fun y => x == y) f1 f1)
    (fun x => RegLoc.casesOn b f1 f1 (fun y => x == y) f1)
    (fun x => RegLoc.casesOn b f1 f1 f1 (fun y => x == y))

def regLocMatchesGpr {I : Isa} (rl : RegLoc I.Reg I.VReg I.Cond) (r : I.Reg) : Bool :=
  RegLoc.casesOn rl (fun r' => r' == r) (fun r' => r' == r) (fun _ => false) (fun _ => false)

def locEq {I : Isa} (a b : I.Loc) : Bool :=
  let f1 {α : Type} : α → Bool := fun _ => false
  let f2 {α β : Type} : α → β → Bool := fun _ _ => false
  Loc.casesOn a
    (fun x => Loc.casesOn b (fun y => x == y) f1 f1 f2)
    (fun x => Loc.casesOn b f1 (fun y => x == y) f1 f2)
    (fun x => Loc.casesOn b f1 f1 (fun y => x == y) f2)
    (fun i w1 => Loc.casesOn b f1 f1 f1 (fun j w2 => Nat.beq i j && slotWidthEq w1 w2))

def tyEq (a b : Ty) : Bool :=
  let f1 {α : Type} : α → Bool := fun _ => false
  let f2 {α β : Type} : α → β → Bool := fun _ _ => false
  Ty.casesOn a
    (Ty.casesOn b true f1 f1 f2)
    (fun m => Ty.casesOn b false (fun n => Nat.beq m n) f1 f2)
    (fun f => Ty.casesOn b false f1 (fun g => f == g) f2)
    (fun a1 b1 => Ty.casesOn b false f1 f1 (fun a2 b2 => tyEq a1 a2 && tyEq b1 b2))
termination_by structural a

def listTyEq (a b : List Ty) : Bool :=
  List.casesOn a
    (List.casesOn b true fun _ _ => false)
    (fun x xs => List.casesOn b false fun y ys => tyEq x y && listTyEq xs ys)
termination_by structural a

def natDigits (fuel n : Nat) (acc : List Char) : List Char :=
  Nat.casesOn fuel acc fun fuel' =>
    let acc := Char.ofNat (48 + n % 10) :: acc
    if Nat.ble 10 n then natDigits fuel' (n / 10) acc else acc
termination_by structural fuel

def lname (fn : Sym) (n : Nat) : Sym :=
  ".L" ++ fn ++ "." ++ String.ofList (natDigits (n + 1) n [])

def isGprTy (I : Isa) (t : Ty) : Bool :=
  Ty.casesOn t true (fun n => I.frame.bitWidths.contains n && Nat.ble n 64)
    (fun _ => false) (fun _ _ => false)

def vecWidth? (I : Isa) (t : Ty) : Option SlotWidth :=
  let chk (ty : Ty) : Option SlotWidth :=
    match I.vec.vecSlotWidth ty with
    | some w => if Nat.ble ty.size w.bits then some w else none
    | none => none
  Ty.casesOn t none (fun _ => none) (fun f => chk (.float f)) (fun a b => chk (.pair a b))

def isAllocGpr (I : Isa) (saved : List I.Reg) (r : I.Reg) : Bool :=
  I.frame.allocatable.contains r || saved.contains r ||
    I.frame.argRegs.contains r || I.frame.retRegs.contains r

def isMoveGpr (I : Isa) (saved : List I.Reg) (r : I.Reg) : Bool :=
  isAllocGpr I saved r || I.frame.scratch.contains r

def isAllocVec (I : Isa) (v : I.VReg) : Bool :=
  I.vec.vecAllocatable.contains v || I.vec.vecArgRegs.contains v || I.vec.vecRetRegs.contains v

def isMoveVec (I : Isa) (v : I.VReg) : Bool := isAllocVec I v || I.vec.vecScratch.contains v

def toSymArg (I : Isa) (t : Ty) (a : Arg VNat t) : Option SymArg :=
  Arg.casesOn a (fun x => some (.var x)) fun c =>
    Ty.casesOn (motive := fun t => Val t → Option SymArg) t
      (fun b => some (.immBool b))
      (fun n c => if Nat.ble n 64 then some (.immBits n (c.setWidth 64)) else none)
      (fun f c =>
        (vecWidth? I (.float f)).map fun w => .immVec w ((toBits (.float f) c).setWidth 512))
      (fun a b c =>
        (vecWidth? I (.pair a b)).map fun w => .immVec w ((toBits (.pair a b) c).setWidth 512))
      c

def symArgWidth (vw : Trie SlotWidth) (sa : SymArg) : Option SlotWidth :=
  SymArg.casesOn sa (fun x => vw.find? x) (fun _ => none) (fun _ _ => none) (fun w _ => some w)

def symArgMatchesGpr (stored target : SymArg) : Bool :=
  if symArgEq stored target then true
  else
    let f1 {α : Type} : α → Bool := fun _ => false
    let f2 {α β : Type} : α → β → Bool := fun _ _ => false
    SymArg.casesOn stored f1 f1
      (fun w' c =>
        SymArg.casesOn target f1
          (fun b => Nat.beq w' 64 && c == (if b then 1#64 else 0#64))
          (fun w k => Nat.beq w' 64 && Nat.ble w 64 && c == k)
          f2)
      f2

def symArgScopeOk (nv : Nat) (sa : SymArg) : Bool :=
  SymArg.casesOn sa (fun x => Nat.ble (x + 1) nv) (fun _ => true) (fun _ _ => true)
    (fun _ _ => true)

def entryScopeOk {I : Isa} (nv : Nat) (en : Entry I.Reg I.VReg I.Cond) : Bool :=
  en.live.all fun p => symArgScopeOk nv p.1

def findGprFor (I : Isa) (noScr : Bool)
    (R : List (SymArg × RegLoc I.Reg I.VReg I.Cond)) (sa : SymArg) : Option I.Reg :=
  R.findSome? fun p =>
    let chk (r : I.Reg) : Option I.Reg :=
      if (!noScr || !(I.frame.scratch.contains r)) && symArgMatchesGpr p.1 sa then some r
      else none
    RegLoc.casesOn p.2 chk chk (fun _ => none) (fun _ => none)

/-! ## `usesYmm` / `vzeroupper` Eligibility Predicates -/

def trieAnyVal {α : Type} (p : α → Bool) (t : Trie α) : Bool :=
  Trie.casesOn t false fun v? e o =>
    Option.casesOn v? (trieAnyVal p e || trieAnyVal p o) fun v =>
      p v || trieAnyVal p e || trieAnyVal p o
termination_by structural t

def slotWidthIsYmm (w : SlotWidth) : Bool :=
  SlotWidth.casesOn w false false true true

def tyIsYmm (t : Ty) : Bool :=
  Ty.casesOn t false (fun _ => false) (fun _ => false) fun a b =>
    Nat.blt 128 (Ty.pair a b).size

def tysHasYmm (ts : List Ty) : Bool :=
  ts.any tyIsYmm

def abiVecs128Ok (ts : List Ty) : Bool :=
  ts.all fun t => Nat.ble t.size 128

def moveIsYmm {R V C : Type} (m : Move R V C) : Bool :=
  let f2 {α β : Type} : α → β → Bool := fun _ _ => false
  let fw {α β : Type} (w : SlotWidth) (_ : α) (_ : β) : Bool := slotWidthIsYmm w
  Move.casesOn m f2 f2 f2 f2 f2 fw fw fw fw

def locIsYmm {R V C : Type} (l : Loc R V C) : Bool :=
  Loc.casesOn l (fun _ => false) (fun _ => false) (fun _ => false) fun _ w => slotWidthIsYmm w

def symArgIsYmm (sa : SymArg) : Bool :=
  SymArg.casesOn sa (fun _ => false) (fun _ => false) (fun _ _ => false) fun w _ =>
    slotWidthIsYmm w

def hintsUsesYmm {R V C : Type} (h : Hints R V C) : Bool :=
  trieAnyVal locIsYmm h.dest ||
    trieAnyVal (fun ps => ps.moves.any moveIsYmm) h.pre ||
    trieAnyVal (fun en =>
      en.live.any (fun p => symArgIsYmm p.1 || locIsYmm p.2) || en.ploc.any locIsYmm) h.entry

mutual
def exprUsesYmm {rs : List Ty} (e : Expr (fun _ => Unit) (fun _ => Unit) rs) : Bool :=
  Expr.casesOn (motive_1 := fun _ => Bool) e
    (fun {ts} op k => tysHasYmm op.sig || tysHasYmm ts || exprUsesYmm (k (Tup.units ts)))
    (fun _ k => exprUsesYmm (k ()))
    (fun _ k => exprUsesYmm (k ()))
    (fun t _ k => tyIsYmm t || exprUsesYmm (k ()))
    (fun {t} _ _ k => tyIsYmm t || exprUsesYmm k)
    (fun _ as bs _ k _ => tysHasYmm as || tysHasYmm bs || exprUsesYmm (k (Tup.units bs)))
    (fun _ as bs _ _ k => tysHasYmm as || tysHasYmm bs || exprUsesYmm (k (Tup.units bs)))
    (fun _ as bs _ k => tysHasYmm as || tysHasYmm bs || exprUsesYmm (k (Tup.units bs)))
    (fun _ _ {ts} body k =>
      tysHasYmm ts || exprUsesYmm (body () ()) || exprUsesYmm (k (Tup.units ts)))
    (fun _ t e => exprUsesYmm t || exprUsesYmm e)
    (fun {ts} _ _ => tysHasYmm ts)
    (fun _ => tysHasYmm rs)
    (fun _ as _ => tysHasYmm as)
    false
    (fun {sig} bodies k =>
      sig.any tysHasYmm || blocksUsesYmm (bodies (Tup.units sig)) ||
        exprUsesYmm (k (Tup.units sig)))
termination_by structural e

def blocksUsesYmm {rs : List Ty} {sig : List (List Ty)}
    (bs : Blocks (fun _ => Unit) (fun _ => Unit) rs sig) : Bool :=
  Blocks.casesOn (motive_2 := fun _ _ => Bool) bs false fun {ts} {_} b rest =>
    tysHasYmm ts || exprUsesYmm (b (Tup.units ts)) || blocksUsesYmm rest
termination_by structural bs
end

def fnUsesYmm {R V C : Type} (h : Hints R V C) (f : Fn) : Bool :=
  hintsUsesYmm h || tysHasYmm f.as || tysHasYmm f.rs ||
    exprUsesYmm (f.body (fun _ => Unit) (fun _ => Unit) (Tup.units f.as))

end Rega
end LeanQbe.T

end

public section

namespace LeanQbe.T.Rega

private def rmwOpBeq (a b : RmwOp) : Bool :=
  RmwOp.casesOn a
    (RmwOp.casesOn b true false false false false)
    (RmwOp.casesOn b false true false false false)
    (RmwOp.casesOn b false false true false false)
    (RmwOp.casesOn b false false false true false)
    (RmwOp.casesOn b false false false false true)

def DefFact.beq (a b : DefFact) : Bool :=
  let f1 {α : Type} : α → Bool := fun _ => false
  let f2 {α β : Type} : α → β → Bool := fun _ _ => false
  let f3 {α β γ : Type} : α → β → γ → Bool := fun _ _ _ => false
  let f4 {α β γ δ : Type} : α → β → γ → δ → Bool := fun _ _ _ _ => false
  let f5 {α β γ δ ε : Type} : α → β → γ → δ → ε → Bool := fun _ _ _ _ _ => false
  DefFact.casesOn a
    (fun x1 x2 => DefFact.casesOn b (fun y1 y2 => x1 == y1 && x2 == y2)
      f3 f4 f1 f3 f3 f4 f4 f3 f3 f3 f3 f4 f3 f4 f2 f3 f3 f2 f2 f5)
    (fun x1 x2 x3 => DefFact.casesOn b f2 (fun y1 y2 y3 => x1 == y1 && x2 == y2 && x3 == y3)
      f4 f1 f3 f3 f4 f4 f3 f3 f3 f3 f4 f3 f4 f2 f3 f3 f2 f2 f5)
    (fun x1 x2 x3 x4 => DefFact.casesOn b f2 f3
      (fun y1 y2 y3 y4 => x1 == y1 && x2 == y2 && x3 == y3 && x4 == y4)
      f1 f3 f3 f4 f4 f3 f3 f3 f3 f4 f3 f4 f2 f3 f3 f2 f2 f5)
    (fun x1 => DefFact.casesOn b f2 f3 f4 (fun y1 => x1 == y1)
      f3 f3 f4 f4 f3 f3 f3 f3 f4 f3 f4 f2 f3 f3 f2 f2 f5)
    (fun x1 x2 x3 => DefFact.casesOn b f2 f3 f4 f1
      (fun y1 y2 y3 => x1 == y1 && x2 == y2 && x3 == y3)
      f3 f4 f4 f3 f3 f3 f3 f4 f3 f4 f2 f3 f3 f2 f2 f5)
    (fun x1 x2 x3 => DefFact.casesOn b f2 f3 f4 f1 f3
      (fun y1 y2 y3 => x1 == y1 && x2 == y2 && x3 == y3)
      f4 f4 f3 f3 f3 f3 f4 f3 f4 f2 f3 f3 f2 f2 f5)
    (fun x1 x2 x3 x4 => DefFact.casesOn b f2 f3 f4 f1 f3 f3
      (fun y1 y2 y3 y4 => x1 == y1 && rmwOpBeq x2 y2 && x3 == y3 && x4 == y4)
      f4 f3 f3 f3 f3 f4 f3 f4 f2 f3 f3 f2 f2 f5)
    (fun x1 x2 x3 x4 => DefFact.casesOn b f2 f3 f4 f1 f3 f3 f4
      (fun y1 y2 y3 y4 => x1 == y1 && rmwOpBeq x2 y2 && x3 == y3 && x4 == y4)
      f3 f3 f3 f3 f4 f3 f4 f2 f3 f3 f2 f2 f5)
    (fun x1 x2 x3 => DefFact.casesOn b f2 f3 f4 f1 f3 f3 f4 f4
      (fun y1 y2 y3 => x1 == y1 && x2 == y2 && x3 == y3)
      f3 f3 f3 f4 f3 f4 f2 f3 f3 f2 f2 f5)
    (fun x1 x2 x3 => DefFact.casesOn b f2 f3 f4 f1 f3 f3 f4 f4 f3
      (fun y1 y2 y3 => x1 == y1 && x2 == y2 && x3 == y3)
      f3 f3 f4 f3 f4 f2 f3 f3 f2 f2 f5)
    (fun x1 x2 x3 => DefFact.casesOn b f2 f3 f4 f1 f3 f3 f4 f4 f3 f3
      (fun y1 y2 y3 => x1 == y1 && x2 == y2 && x3 == y3)
      f3 f4 f3 f4 f2 f3 f3 f2 f2 f5)
    (fun x1 x2 x3 => DefFact.casesOn b f2 f3 f4 f1 f3 f3 f4 f4 f3 f3 f3
      (fun y1 y2 y3 => x1 == y1 && x2 == y2 && x3 == y3)
      f4 f3 f4 f2 f3 f3 f2 f2 f5)
    (fun x1 x2 x3 x4 => DefFact.casesOn b f2 f3 f4 f1 f3 f3 f4 f4 f3 f3 f3 f3
      (fun y1 y2 y3 y4 => x1 == y1 && x2 == y2 && x3 == y3 && x4 == y4)
      f3 f4 f2 f3 f3 f2 f2 f5)
    (fun x1 x2 x3 => DefFact.casesOn b f2 f3 f4 f1 f3 f3 f4 f4 f3 f3 f3 f3 f4
      (fun y1 y2 y3 => x1 == y1 && x2 == y2 && x3 == y3)
      f4 f2 f3 f3 f2 f2 f5)
    (fun x1 x2 x3 x4 => DefFact.casesOn b f2 f3 f4 f1 f3 f3 f4 f4 f3 f3 f3 f3 f4 f3
      (fun y1 y2 y3 y4 => x1 == y1 && x2 == y2 && x3 == y3 && x4 == y4)
      f2 f3 f3 f2 f2 f5)
    (fun x1 x2 => DefFact.casesOn b f2 f3 f4 f1 f3 f3 f4 f4 f3 f3 f3 f3 f4 f3 f4
      (fun y1 y2 => x1 == y1 && x2 == y2)
      f3 f3 f2 f2 f5)
    (fun x1 x2 x3 => DefFact.casesOn b f2 f3 f4 f1 f3 f3 f4 f4 f3 f3 f3 f3 f4 f3 f4 f2
      (fun y1 y2 y3 => x1 == y1 && x2 == y2 && x3 == y3)
      f3 f2 f2 f5)
    (fun x1 x2 x3 => DefFact.casesOn b f2 f3 f4 f1 f3 f3 f4 f4 f3 f3 f3 f3 f4 f3 f4 f2 f3
      (fun y1 y2 y3 => x1 == y1 && x2 == y2 && x3 == y3)
      f2 f2 f5)
    (fun x1 x2 => DefFact.casesOn b f2 f3 f4 f1 f3 f3 f4 f4 f3 f3 f3 f3 f4 f3 f4 f2 f3 f3
      (fun y1 y2 => x1 == y1 && x2 == y2)
      f2 f5)
    (fun x1 x2 => DefFact.casesOn b f2 f3 f4 f1 f3 f3 f4 f4 f3 f3 f3 f3 f4 f3 f4 f2 f3 f3 f2
      (fun y1 y2 => x1 == y1 && x2 == y2) f5)
    (fun x1 x2 x3 x4 x5 => DefFact.casesOn b f2 f3 f4 f1 f3 f3 f4 f4 f3 f3 f3 f3 f4 f3 f4 f2
      f3 f3 f2 f2 (fun y1 y2 y3 y4 y5 =>
        x1 == y1 && x2 == y2 && x3 == y3 && x4 == y4 && x5 == y5))

instance : BEq DefFact := ⟨DefFact.beq⟩

end LeanQbe.T.Rega

end
