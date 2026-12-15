module

public import LeanQbe.T.RegaDefs
public import LeanQbe.T.RegaZero
public import LeanQbe.T.RegaRemat
public import LeanQbe.T.RegaW62

/-!
# Checked Parallel-Move Shuffle, Slot Moves, and `PreStep` (`RegaShuffle`)

Factored out of `LeanQbe.T.Rega` (keeping `Rega.lean` well under 2,500 lines) while preserving
every declaration name and namespace (`LeanQbe.T.Rega`). Includes:
* `keepRegLoc`, `killRegs`, `keepFlagCmp`, `killFlags`
* `execMove`, `execMoves`, `execClearFlags`, `stepPre`
* `holdsLoc`, `execShufMove`, `execShufMoves`, and `shuffle` with full `.slot` / immediate /
  flag / vector / scratch / remat materialization and `.slot`-cycle resolution
-/

set_option autoImplicit false

namespace LeanQbe.T
namespace Rega

@[expose] public section

/-! ## Generic Kill Rule and Multi-Granule Slot Updates -/

def keepRegLoc (I : Isa) (gClob : List I.Reg) (vClob : List I.VReg) (fClob : FlagMask)
    (rl : RegLoc I.Reg I.VReg I.Cond) : Bool :=
  let gk (r : I.Reg) := !(gClob.contains r)
  RegLoc.casesOn rl gk gk (fun v => !(vClob.contains v))
    (fun c => FlagMask.disjoint (I.gpr.condReads c) fClob)

def killRegs (I : Isa) (gClob : List I.Reg) (vClob : List I.VReg) (fClob : FlagMask)
    (R : List (SymArg × RegLoc I.Reg I.VReg I.Cond)) :
    List (SymArg × RegLoc I.Reg I.VReg I.Cond) :=
  R.filter fun p => keepRegLoc I gClob vClob fClob p.2

def keepFlagCmp (I : Isa) (fClob : FlagMask) (eqNeOnly : Bool) : Bool :=
  (if eqNeOnly then [.eq, .ne]
   else [.eq, .ne, .ult, .ule, .ugt, .uge, .slt, .sle, .sgt, .sge]).all fun co =>
    Option.casesOn (I.gpr.condOfCmp? co) true fun cc =>
      FlagMask.disjoint (I.gpr.condReads cc) fClob

def killFlags (I : Isa) (fClob : FlagMask) (fl : Option FlagFact) : Option FlagFact :=
  Option.casesOn fl none fun ff =>
    FlagFact.casesOn ff fun w l r eqNe =>
      if keepFlagCmp I fClob eqNe then some (.cmp w l r eqNe) else none

/-! ## Checked Moves and `PreStep` -/

def gprTaggedEntries {I : Isa} (r : I.Reg)
    (R : List (SymArg × RegLoc I.Reg I.VReg I.Cond)) : List (SymArg × Bool) :=
  R.filterMap fun p =>
    RegLoc.casesOn p.2
      (fun r' => if r' == r then some (p.1, false) else none)
      (fun r' => if r' == r then some (p.1, true) else none)
      (fun _ => none) (fun _ => none)

def vecEntries {I : Isa} (vw : Trie SlotWidth) (w : SlotWidth) (v : I.VReg)
    (R : List (SymArg × RegLoc I.Reg I.VReg I.Cond)) : List SymArg :=
  R.filterMap fun p =>
    RegLoc.casesOn p.2 (fun _ => none) (fun _ => none)
      (fun v' =>
        if v' == v then
          Option.casesOn (symArgWidth vw p.1) none fun wsa =>
            if Nat.ble wsa.bits w.bits then some p.1 else none
        else none)
      (fun _ => none)

def flagEntries {I : Isa} (c : I.Cond)
    (R : List (SymArg × RegLoc I.Reg I.VReg I.Cond)) : List SymArg :=
  R.filterMap fun p =>
    RegLoc.casesOn p.2 (fun _ => none) (fun _ => none) (fun _ => none)
      (fun c' => if c' == c then some p.1 else none)

def execMove (I : Isa) (nslots : Nat) (saved : List I.Reg) (mv : I.Move) (st : SymState I)
    (deadHint : Bool := false) : Option (List I.Directive × SymState I) :=
  let mkSt (regs : List (SymArg × RegLoc I.Reg I.VReg I.Cond)) (slots : Trie SlotEntry)
      (zExt : List I.Reg) (fl : Option FlagFact) (scr : List (I.Reg × BitVec 64))
      (sa : Option (ScrAddr I.Reg)) : SymState I :=
    SymState.mk regs slots st.defs st.vecWidths st.memDefs zExt fl scr sa st.subZext
  Move.casesOn (motive := fun _ => Option (List I.Directive × SymState I)) mv
    (fun d s =>
      if !isMoveGpr I saved d then none
      else if d == s then some (I.gpr.mov d s, st)
      else
        let zExt := if st.zeroExt32.contains s then d :: killZeroExt [d] st.zeroExt32
                    else killZeroExt [d] st.zeroExt32
        some (I.gpr.mov d s,
          mkSt ((gprTaggedEntries s st.regs).map
              (fun p => (p.1, if p.2 then RegLoc.gprZ d else .gpr d)) ++
              killRegs I [d] [] FlagMask.none st.regs)
            st.slots zExt st.flags (moveKeepsScr I mv st.scrConsts)
            (moveKeepsScrAddr I mv st.scrAddr)))
    (fun d c =>
      if !isMoveGpr I saved d then none
      else
        let clob := d :: I.frame.scratch
        let zExt := if (c.setWidth 32).setWidth 64 == c then d :: killZeroExt clob st.zeroExt32
                    else killZeroExt clob st.zeroExt32
        let res := execMovi I st deadHint d c
        let fl := if res.2 == FlagMask.none then st.flags else killFlags I res.2 st.flags
        some (res.1, mkSt ((.immBits 64 c, .gpr d) :: killRegs I clob [] res.2 st.regs)
          st.slots zExt fl [] none))
    (fun d i =>
      if !(isAllocGpr I saved d && Nat.ble (i + 1) nslots) then none
      else
        let copied := Option.casesOn (st.slots.find? i) [] fun se =>
          SlotEntry.casesOn se
            (fun sas => sas.map (·, RegLoc.gpr d))
            (fun sas => sas.map fun p => (p.1, if p.2 then RegLoc.gprZ d else .gpr d))
            (fun _ _ => [])
        some (I.frame.slotLd d i,
          mkSt (copied ++ killRegs I (d :: I.frame.scratch) [] FlagMask.none st.regs)
            st.slots (killZeroExt (d :: I.frame.scratch) st.zeroExt32) st.flags [] none))
    (fun i s =>
      if !(!(I.frame.scratch.contains s) && Nat.ble (i + 1) nslots) then none
      else some (I.frame.slotSt i s,
        mkSt (killRegs I I.frame.scratch [] FlagMask.none st.regs)
          ((clearSlotRange i 1 st.slots).insert i (.gprZ (gprTaggedEntries s st.regs)))
          (killZeroExt I.frame.scratch st.zeroExt32) st.flags [] none))
    (fun d c =>
      if !isAllocGpr I saved d then none
      else
        let rl := if I.gpr.zeroExtSetcc then RegLoc.gprZ d else .gpr d
        some (I.gpr.setcc d c,
          mkSt ((flagEntries c st.regs).map (·, rl) ++
              killRegs I (d :: I.frame.scratch) [] FlagMask.none st.regs)
            st.slots (killZeroExt (d :: I.frame.scratch) st.zeroExt32) st.flags [] none))
    (fun w d s =>
      if !isMoveVec I d then none
      else some (I.vec.vmov w d s,
        mkSt ((vecEntries st.vecWidths w s st.regs).map (·, .vec d) ++
            killRegs I [] [d] FlagMask.none st.regs)
          st.slots st.zeroExt32 st.flags st.scrConsts st.scrAddr))
    (fun w d c =>
      if !isAllocVec I d then none
      else Option.casesOn (I.vec.vmovi w d c) none fun code =>
        some (code,
          mkSt ((.immVec w c, .vec d) ::
              killRegs I I.frame.scratch (d :: I.vec.vecScratch) FlagMask.none st.regs)
            st.slots (killZeroExt I.frame.scratch st.zeroExt32) st.flags [] none))
    (fun w d i =>
      if !(isAllocVec I d && Nat.ble (i + w.slots) nslots) then none
      else
        let copied := match st.slots.find? i with
          | some (.vec w' sas) => if slotWidthEq w' w then sas.map (·, .vec d) else [] | _ => []
        some (I.vec.vslotLd w d i,
          mkSt (copied ++ killRegs I I.frame.scratch (d :: I.vec.vecScratch) FlagMask.none st.regs)
            st.slots (killZeroExt I.frame.scratch st.zeroExt32) st.flags [] none))
    (fun w i s =>
      if !(!(I.vec.vecScratch.contains s) && Nat.ble (i + w.slots) nslots) then none
      else some (I.vec.vslotSt w i s,
        mkSt (killRegs I I.frame.scratch I.vec.vecScratch FlagMask.none st.regs)
          ((clearSlotRange i w.slots st.slots).insert i
            (.vec w (vecEntries st.vecWidths w s st.regs)))
          (killZeroExt I.frame.scratch st.zeroExt32) st.flags [] none))

def execMoves (I : Isa) (nslots : Nat) (saved : List I.Reg) :
    List I.Move → SymState I → (deadHint : Bool := false) → Option (List I.Directive × SymState I)
  | [] => fun st _ => some ([], st)
  | mv :: mvs => fun st deadHint => (execMove I nslots saved mv st deadHint).bind fun p1 =>
      (execMoves I nslots saved mvs p1.2 deadHint).map fun p2 => (p1.1 ++ p2.1, p2.2)

def execClearFlags (I : Isa) (st : SymState I) : List I.Directive × SymState I :=
  (I.gpr.clearFlags, SymState.mk
    (I.gpr.zeroFlags.map (.immBool false, .flag ·) ++
      killRegs I I.frame.scratch [] FlagMask.all st.regs)
    st.slots st.defs st.vecWidths st.memDefs
    (killZeroExt I.frame.scratch st.zeroExt32) none [] none st.subZext)

def stepPre (I : Isa) (h : I.Hints) (ip : Nat) (st : SymState I) :
    Option (List I.Directive × SymState I) :=
  Option.casesOn (h.pre.find? ip) (some ([], st)) fun ps =>
    (execMoves I h.nslots h.saved ps.moves st (h.deadFlags.getD ip false)).map fun p =>
      if ps.clearFlags then let q := execClearFlags I p.2; (p.1 ++ q.1, q.2) else p

/-! ## Target Presence Checking and Untrusted Parallel-Move Shuffle -/

def holdsLoc (I : Isa) (st : SymState I) (sa : SymArg) (loc : I.Loc) : Bool :=
  Loc.casesOn loc
    (fun r => st.regs.any fun p =>
      let chk (r' : I.Reg) := r' == r && symArgMatchesGpr p.1 sa
      RegLoc.casesOn p.2 chk chk (fun _ => false) (fun _ => false))
    (fun v => st.regs.any fun p =>
      RegLoc.casesOn p.2 (fun _ => false) (fun _ => false)
        (fun v' => v' == v && symArgEq p.1 sa) (fun _ => false))
    (fun c => st.regs.any fun p =>
      RegLoc.casesOn p.2 (fun _ => false) (fun _ => false) (fun _ => false)
        (fun c' => c' == c && symArgEq p.1 sa))
    (fun i w =>
      Option.casesOn (symArgWidth st.vecWidths sa)
        (slotWidthEq w .w64 &&
          Option.casesOn (st.slots.find? i) false fun se =>
            SlotEntry.casesOn se
              (fun sas => sas.any (symArgMatchesGpr · sa))
              (fun sas => sas.any fun p => symArgMatchesGpr p.1 sa)
              (fun _ _ => false))
        fun wsa =>
          Nat.ble wsa.bits w.bits &&
          Option.casesOn (st.slots.find? i) false fun se =>
            SlotEntry.casesOn se (fun _ => false) (fun _ => false)
              (fun w' sas => slotWidthEq w' w && sas.any (symArgEq · sa)))

def findFlagFor (I : Isa) (R : List (SymArg × RegLoc I.Reg I.VReg I.Cond))
    (sa : SymArg) : Option I.Cond :=
  R.findSome? fun p =>
    RegLoc.casesOn p.2 (fun _ => none) (fun _ => none) (fun _ => none)
      (fun c => if symArgEq p.1 sa then some c else none)

def execShufMove (I : Isa) (nslots : Nat) (saved : List I.Reg)
    (mv : ShufMove I.Reg I.VReg I.Cond) (st : SymState I)
    (deadHint : Bool := false) : Option (List I.Directive × SymState I) :=
  ShufMove.casesOn (motive := fun _ => Option (List I.Directive × SymState I)) mv
    (fun m => execMove I nslots saved m st deadHint)
    (fun x base disp d =>
      if !isAllocGpr I saved d then none
      else Option.casesOn (st.defs.find? x) none fun df =>
        let onAI (base' : Nat) (disp' : BitVec 64) : Option (List I.Directive × SymState I) :=
          if Nat.beq base' base && disp' == disp then
            (findGprFor I true st.regs (.var base)).bind fun rb =>
              (rematAddImm64 I rb d disp).map fun code =>
                let clob := d :: I.frame.scratch
                (code, SymState.mk
                  ((.var x, .gpr d) :: killRegs I clob [] FlagMask.none st.regs)
                  st.slots st.defs st.vecWidths st.memDefs
                  (killZeroExt clob st.zeroExt32) st.flags [] none st.subZext)
          else none
        let n3 : Nat → Nat → Nat → Option (List I.Directive × SymState I) := fun _ _ _ => none
        let nb : Nat → Nat → BitVec 64 → Option (List I.Directive × SymState I) :=
          fun _ _ _ => none
        DefFact.casesOn (motive := fun _ => Option (List I.Directive × SymState I)) df onAI nb
          (fun _ _ _ _ => none) (fun _ => none) n3 nb (fun _ _ _ _ => none) (fun _ _ _ _ => none)
          n3 n3 n3 (fun _ _ _ => none) (fun _ _ _ _ => none) n3 (fun _ _ _ _ => none)
          (fun _ _ => none) n3 nb (fun _ _ => none) (fun _ _ => none) (fun _ _ _ _ _ => none))

def execShufMoves (I : Isa) (nslots : Nat) (saved : List I.Reg) :
    List (ShufMove I.Reg I.VReg I.Cond) → SymState I → (deadHint : Bool := false) →
    Option (List I.Directive × SymState I)
  | [] => fun st _ => some ([], st)
  | mv :: mvs => fun st deadHint => (execShufMove I nslots saved mv st deadHint).bind fun p1 =>
      (execShufMoves I nslots saved mvs p1.2 deadHint).map fun p2 => (p1.1 ++ p2.1, p2.2)

def rangesOverlap (i1 k1 i2 k2 : Nat) : Bool :=
  Nat.ble (i1 + 1) (i2 + k2) && Nat.ble (i2 + 1) (i1 + k1)

def maxSlotWidth (a b : SlotWidth) : SlotWidth := if Nat.ble a.bits b.bits then b else a

/-! ## Compact Non-Specializing Kernel-Reducible Shuffle Search Core -/

@[noinline]
def shufNatAny (f : Nat → Bool) (i : Nat) : Nat → Bool
  | 0 => false
  | fuel + 1 => if f i then true else shufNatAny f (i + 1) fuel

@[noinline]
def shufNatFind {α : Type} (f : Nat → Option α) (i : Nat) : Nat → Option α
  | 0 => none
  | fuel + 1 => Option.casesOn (f i) (shufNatFind f (i + 1) fuel) some

@[noinline]
def shufAny {α : Type} : List α → (α → Bool) → Bool
  | [] => fun _ => false | x :: xs => fun p => if p x then true else shufAny xs p

@[noinline]
def shufFindSome {α β : Type} : List α → (α → Option β) → Option β
  | [] => fun _ => none | x :: xs => fun f => Option.casesOn (f x) (shufFindSome xs f) some

@[noinline]
def shufFilterMap {α β : Type} : List α → (α → Option β) → List β
  | [] => fun _ => [] | x :: xs => fun f =>
    Option.casesOn (f x) (shufFilterMap xs f) fun y => y :: shufFilterMap xs f

@[noinline]
def insSort {α : Type} (le : α → α → Bool) : List α → List α
  | [] => []
  | x :: xs =>
    let rec ins (x : α) : List α → List α
      | [] => [x]
      | y :: ys => if le x y then x :: y :: ys else y :: ins x ys
    ins x (insSort le xs)

@[noinline]
def shufFindVec (I : Isa) (noScr : Bool)
    (R : List (SymArg × RegLoc I.Reg I.VReg I.Cond)) (sa : SymArg) : Option I.VReg :=
  shufFindSome R fun p =>
    RegLoc.casesOn p.2 (fun _ => none) (fun _ => none)
      (fun v => if (!noScr || !(I.vec.vecScratch.contains v)) && symArgEq p.1 sa
                then some v else none)
      (fun _ => none)

@[noinline]
def shufSlotHolds (vw : Trie SlotWidth) (se : SlotEntry) (sa : SymArg) : Bool :=
  Option.casesOn (symArgWidth vw sa)
    (SlotEntry.casesOn se
      (fun sas => shufAny sas (symArgMatchesGpr · sa))
      (fun sas => shufAny sas fun p => symArgMatchesGpr p.1 sa)
      (fun _ _ => false))
    fun wsa => SlotEntry.casesOn se (fun _ => false) (fun _ => false)
      (fun w sas => Nat.ble wsa.bits w.bits && shufAny sas (symArgEq · sa))

@[noinline]
def shufHasSlotCopy (nslots : Nat) (vw : Trie SlotWidth) (slots : Trie SlotEntry)
    (sa : SymArg) (avoid : Option (Nat × Nat) := none) : Bool :=
  shufNatAny (fun i =>
    Option.casesOn (slots.find? i) false fun se =>
      shufSlotHolds vw se sa &&
      Option.casesOn avoid true fun av => !rangesOverlap av.1 av.2 i se.slots) 0 nslots

@[noinline]
def shufAddImmBase? (defs : Trie DefFact) (x : Nat) : Option Nat :=
  Option.casesOn (defs.find? x) none fun df =>
    let n3 : Nat → Nat → Nat → Option Nat := fun _ _ _ => none
    let nb : Nat → Nat → BitVec 64 → Option Nat := fun _ _ _ => none
    DefFact.casesOn (motive := fun _ => Option Nat) df (fun b _ => some b) nb (fun _ _ _ _ => none)
      (fun _ => none) n3 nb (fun _ _ _ _ => none) (fun _ _ _ _ => none) n3 n3 n3
      (fun _ _ _ => none) (fun _ _ _ _ => none) n3 (fun _ _ _ _ => none) (fun _ _ => none) n3 nb
      (fun _ _ => none) (fun _ _ => none) (fun _ _ _ _ _ => none)

@[noinline]
def shufSlotOverlapBlocked (I : Isa) (nslots : Nat) (st : SymState I) (sa : SymArg)
    (i k : Nat) : Bool :=
  (findGprFor I true st.regs sa).isNone &&
  (shufFindVec I true st.regs sa).isNone &&
  (findFlagFor I st.regs sa).isNone &&
  !shufHasSlotCopy nslots st.vecWidths st.slots sa (some (i, k)) &&
  shufNatAny (fun j =>
    Option.casesOn (st.slots.find? j) false fun se =>
      rangesOverlap i k j se.slots && shufSlotHolds st.vecWidths se sa) (i - 7) (k + 7)

def locBlocked (I : Isa) (nslots : Nat) (st : SymState I) (pend : List (SymArg × I.Loc))
    (d : I.Loc) : Bool :=
  let allR (f : SymArg × RegLoc I.Reg I.VReg I.Cond → Bool) := !(shufAny st.regs fun q => !(f q))
  let onlyNonScrGpr (sa : SymArg) (r : I.Reg) :=
    !(I.frame.scratch.contains r) &&
    allR (fun q => !symArgEq q.1 sa ||
      let ok (r' : I.Reg) := I.frame.scratch.contains r' || r' == r
      RegLoc.casesOn q.2 ok ok (fun _ => true) (fun _ => true)) &&
    shufAny st.regs fun q => symArgEq q.1 sa && regLocMatchesGpr q.2 r
  shufAny pend fun p =>
    !(locEq p.2 d) &&
    SymArg.casesOn p.1 (fun _ => true) (fun _ => false) (fun _ _ => false) (fun _ _ => false) &&
    Loc.casesOn d
      (fun r =>
        !(shufHasSlotCopy nslots st.vecWidths st.slots p.1) &&
        (((findFlagFor I st.regs p.1).isNone &&
            (if I.frame.scratch.contains r then
               allR (fun q => !symArgEq q.1 p.1 || regLocMatchesGpr q.2 r) &&
               shufAny st.regs fun q => symArgEq q.1 p.1 && regLocMatchesGpr q.2 r
             else onlyNonScrGpr p.1 r)) ||
          SymArg.casesOn p.1 (fun x =>
            (findGprFor I false st.regs p.1).isNone && (findFlagFor I st.regs p.1).isNone &&
            Option.casesOn (shufAddImmBase? st.defs x) false fun base =>
              !(shufHasSlotCopy nslots st.vecWidths st.slots (.var base)) &&
              onlyNonScrGpr (.var base) r)
            (fun _ => false) (fun _ _ => false) (fun _ _ => false)))
      (fun v =>
        !(shufHasSlotCopy nslots st.vecWidths st.slots p.1) &&
        (if I.vec.vecScratch.contains v then
           allR (fun q => !symArgEq q.1 p.1 || regLocEq q.2 (.vec v)) &&
           shufAny st.regs fun q => symArgEq q.1 p.1 && regLocEq q.2 (.vec v)
         else
           !(I.vec.vecScratch.contains v) &&
           allR (fun q => !symArgEq q.1 p.1 ||
             RegLoc.casesOn q.2 (fun _ => true) (fun _ => true)
               (fun v' => I.vec.vecScratch.contains v' || v' == v) (fun _ => true)) &&
           shufAny st.regs fun q => symArgEq q.1 p.1 && regLocEq q.2 (.vec v)))
      (fun _ => false)
      (fun i w => shufSlotOverlapBlocked I nslots st p.1 i w.slots)

@[noinline]
def shufMoveFor (I : Isa) (nslots : Nat) (saved : List I.Reg) (st : SymState I)
    (sa : SymArg) (loc : I.Loc) (direct : Bool) : Option (ShufMove I.Reg I.VReg I.Cond) :=
  let orM (a : Option I.Move) (b : Unit → Option I.Move) : Option I.Move :=
    Option.casesOn a (b ()) some
  let findScSlot := shufNatFind (fun i =>
    Option.casesOn (st.slots.find? i) none fun se =>
      SlotEntry.casesOn se
        (fun sas => if shufAny sas (symArgMatchesGpr · sa) then some i else none)
        (fun sas => if shufAny sas fun p => symArgMatchesGpr p.1 sa then some i else none)
        (fun _ _ => none)) 0 nslots
  let findVecSlot := shufNatFind (fun i =>
    Option.casesOn (st.slots.find? i) none fun se =>
      SlotEntry.casesOn se (fun _ => none) (fun _ => none)
        (fun w sas => if shufAny sas (symArgEq · sa) then some (i, w) else none)) 0 nslots
  Loc.casesOn loc
    (fun d =>
      let base : Option I.Move := SymArg.casesOn sa
        (fun _ =>
          orM ((findGprFor I false st.regs sa).map (.mov d)) fun _ =>
            orM ((findFlagFor I st.regs sa).map (.setcc d)) fun _ => findScSlot.map (.ld d))
        (fun b => some (.movi d (if b then 1#64 else 0#64)))
        (fun _ c => some (.movi d c)) (fun _ _ => none)
      Option.casesOn (base.map .base)
        (if !direct then none else SymArg.casesOn sa
          (fun x => if isAllocGpr I saved d then
              (rematBaseOf? I st x).bind fun p =>
                (rematAddImm64 I p.2.2 d p.2.1).map fun _ => .rematAdd x p.1 p.2.1 d
            else none)
          (fun _ => none) (fun _ _ => none) (fun _ _ => none))
        some)
    (fun vd =>
      (SymArg.casesOn (motive := fun _ => Option I.Move) sa
        (fun _ => Option.casesOn (symArgWidth st.vecWidths sa) none fun w =>
          orM ((shufFindVec I false st.regs sa).map (.vmov w vd)) fun _ =>
            findVecSlot.map fun p => .vld p.2 vd p.1)
        (fun _ => none) (fun _ _ => none) (fun w c => some (.vmovi w vd c))).map .base)
    (fun _ => none)
    (fun i w =>
      if direct then none
      else (Option.casesOn (motive := fun _ => Option I.Move) (symArgWidth st.vecWidths sa)
        (if slotWidthEq w .w64 then (findGprFor I true st.regs sa).map (.st i) else none)
        fun wsa =>
          if Nat.ble wsa.bits w.bits then (shufFindVec I true st.regs sa).map (.vst w i) else none
        ).map .base)

@[noinline]
def shufHasSafeSlotCopy (I : Isa) (nslots : Nat) (st : SymState I)
    (pend : List (SymArg × I.Loc)) (sa : SymArg) : Bool :=
  shufNatAny (fun i =>
    Option.casesOn (st.slots.find? i) false fun se =>
      shufSlotHolds st.vecWidths se sa &&
      !(shufAny pend fun p =>
        Loc.casesOn p.2 (fun _ => false) (fun _ => false) (fun _ => false)
          (fun j w => rangesOverlap i se.slots j w.slots))) 0 nslots

@[noinline]
def shufHasSafeBorrowBackup (I : Isa) (nslots : Nat) (st : SymState I)
    (pend : List (SymArg × I.Loc)) (sa : SymArg) : Bool :=
  SymArg.casesOn sa
    (fun x =>
      (findGprFor I true st.regs sa).isSome || (shufFindVec I true st.regs sa).isSome ||
      (findFlagFor I st.regs sa).isSome || (rematBaseOf? I st x).isSome ||
      shufHasSafeSlotCopy I nslots st pend sa)
    (fun _ => true) (fun _ _ => true)
    (fun w c =>
      (shufFindVec I true st.regs sa).isSome ||
      shufAny I.vec.vecAllocatable fun v0 => (I.vec.vmovi w v0 c).isSome)

abbrev ShufSeen (I : Isa) :=
  List (Nat × List (SymArg × RegLoc I.Reg I.VReg I.Cond) × Trie SlotEntry)

@[noinline]
def shufFragileCount (I : Isa) (nslots : Nat) (st : SymState I)
    (pend : List (SymArg × I.Loc)) : Nat :=
  let isVar (sa : SymArg) : Bool :=
    SymArg.casesOn sa (fun _ => true) (fun _ => false) (fun _ _ => false) (fun _ _ => false)
  let onlyG (sa : SymArg) := isVar sa && (findGprFor I false st.regs sa).isSome &&
    (findGprFor I true st.regs sa).isNone && (findFlagFor I st.regs sa).isNone &&
    !shufHasSlotCopy nslots st.vecWidths st.slots sa
  let onlyV (sa : SymArg) := isVar sa && (shufFindVec I false st.regs sa).isSome &&
    (shufFindVec I true st.regs sa).isNone && !shufHasSlotCopy nslots st.vecWidths st.slots sa
  pend.foldl (fun acc p =>
    let rematFrag := SymArg.casesOn p.1 (fun x =>
      (findGprFor I true st.regs p.1).isNone &&
      Option.casesOn (shufAddImmBase? st.defs x) false fun base => onlyG (.var base))
      (fun _ => false) (fun _ _ => false) (fun _ _ => false)
    if onlyG p.1 || onlyV p.1 || rematFrag then acc + 1 else acc) 0

@[noinline]
def shufPostSafe (I : Isa) (nslots : Nat) (allowBorrow : Bool)
    (st st' : SymState I) (targets pend : List (SymArg × I.Loc))
    (allowNewRegBlock : Bool) (seen : ShufSeen I) : Option (SymState I) :=
  let isVar (sa : SymArg) : Bool :=
    SymArg.casesOn sa (fun _ => true) (fun _ => false) (fun _ _ => false) (fun _ _ => false)
  let seVars (se : SlotEntry) :=
    SlotEntry.casesOn se id (fun sas => sas.map Prod.fst) (fun _ sas => sas)
  if st'.regs == st.regs && st'.slots == st.slots then none
  else
    let pend' := shufFilterMap targets fun p => if !holdsLoc I st' p.1 p.2 then some p else none
    if shufAny seen fun p => p.1 == pend'.length && st'.regs == p.2.1 && st'.slots == p.2.2 then
      none
    else if shufAny pend' fun p => !(SymArg.casesOn p.1
        (fun x => (findGprFor I false st'.regs p.1).isSome ||
          (shufFindVec I false st'.regs p.1).isSome || (findFlagFor I st'.regs p.1).isSome ||
          shufHasSlotCopy nslots st'.vecWidths st'.slots p.1 || (rematBaseOf? I st' x).isSome)
        (fun _ => true) (fun _ _ => true)
        (fun w c => (shufFindVec I false st'.regs p.1).isSome ||
          shufHasSlotCopy nslots st'.vecWidths st'.slots p.1 ||
          shufAny I.vec.vecAllocatable fun v0 => (I.vec.vmovi w v0 c).isSome)) then none
    else
      let satBad := shufAny targets fun p =>
        holdsLoc I st p.1 p.2 && !holdsLoc I st' p.1 p.2 &&
        (!allowBorrow ||
          !(Loc.casesOn p.2 (fun _ => true) (fun _ => true) (fun _ => false) (fun _ _ => false) &&
            shufHasSafeBorrowBackup I nslots st' pend' p.1))
      if satBad then none
      else
        let reblocks := shufAny pend fun p =>
          Loc.casesOn p.2 (fun _ => false) (fun _ => false) (fun _ => false) fun i w =>
            !(holdsLoc I st' p.1 (.slot i w)) &&
            shufNatAny (fun j =>
              Option.casesOn (st'.slots.find? j) false fun se =>
                rangesOverlap i w.slots j se.slots &&
                shufAny (seVars se) fun sv =>
                  isVar sv && (shufAny pend' fun q => symArgEq q.1 sv) &&
                  !(shufSlotOverlapBlocked I nslots st sv i w.slots) &&
                  shufSlotOverlapBlocked I nslots st' sv i w.slots)
              (i - min i 7) (w.slots + min i 7)
        let slotBad := reblocks || shufAny pend fun p =>
          Loc.casesOn p.2 (fun _ => false) (fun _ => false) (fun _ => false) fun _ _ =>
            !(holdsLoc I st' p.1 p.2 || locBlocked I nslots st pend p.2 ||
              !(locBlocked I nslots st' pend' p.2))
        if slotBad then none
        else
          let regOk := allowNewRegBlock ||
            !(shufAny pend fun p =>
              !(holdsLoc I st' p.1 p.2 || locBlocked I nslots st pend p.2 ||
                !(locBlocked I nslots st' pend' p.2))) ||
            shufAny pend fun p =>
              Loc.casesOn p.2 (fun _ => false) (fun _ => false) (fun _ => false) fun _ _ =>
                locBlocked I nslots st pend p.2 &&
                  (holdsLoc I st' p.1 p.2 || !(locBlocked I nslots st' pend' p.2))
          if !regOk then none
          else if shufFragileCount I nslots st' pend' > shufFragileCount I nslots st pend then none
          else some st'

@[noinline]
def shufMvSafe (I : Isa) (nslots : Nat) (saved : List I.Reg) (allowBorrow : Bool)
    (st : SymState I) (targets pend : List (SymArg × I.Loc))
    (mv : ShufMove I.Reg I.VReg I.Cond) (allowNewRegBlock : Bool) (seen : ShufSeen I) :
    Option (SymState I) :=
  let noOp : Bool := ShufMove.casesOn (motive := fun _ => Bool) mv
    (fun m => Move.casesOn (motive := fun _ => Bool) m (fun d s => d == s) (fun _ _ => false)
      (fun _ _ => false) (fun _ _ => false) (fun _ _ => false) (fun _ d s => d == s)
      (fun _ _ _ => false) (fun _ _ _ => false) (fun _ _ _ => false))
    (fun _ _ _ _ => false)
  if noOp == true then none
  else Option.casesOn (execShufMove I nslots saved mv st) none fun p =>
    shufPostSafe I nslots allowBorrow st p.2 targets pend allowNewRegBlock seen

@[noinline]
def shufSeqSafe (I : Isa) (nslots : Nat) (saved : List I.Reg) (allowBorrow : Bool)
    (st : SymState I) (targets pend : List (SymArg × I.Loc))
    (mvs : List (ShufMove I.Reg I.VReg I.Cond)) (seen : ShufSeen I) : Option (SymState I) :=
  if mvs.isEmpty then none
  else Option.casesOn (execShufMoves I nslots saved mvs st) none fun p =>
    shufPostSafe I nslots allowBorrow st p.2 targets pend true seen

@[noinline]
def shufCanWriteTmp (I : Isa) (nslots : Nat) (allowBorrow : Bool) (st : SymState I)
    (targets pend : List (SymArg × I.Loc)) (loc : I.Loc)
    (gClob : List I.Reg) (vClob : List I.VReg) : Bool :=
  !(locBlocked I nslots st pend loc) &&
  if !allowBorrow then
    !(shufAny targets fun p => locEq p.2 loc && holdsLoc I st p.1 p.2)
  else
    let stNo := SymState.mk (killRegs I gClob vClob FlagMask.none st.regs) st.slots st.defs
      st.vecWidths st.memDefs st.zeroExt32 st.flags st.scrConsts st.scrAddr st.subZext
    !(shufAny targets fun p =>
      locEq p.2 loc && holdsLoc I st p.1 p.2 && !(shufHasSafeBorrowBackup I nslots stNo pend p.1))

@[noinline]
def shufTrySlotPrep (I : Isa) (nslots : Nat) (saved : List I.Reg) (allowBorrow : Bool)
    (st : SymState I) (targets pend : List (SymArg × I.Loc)) (sa : SymArg)
    (dstSlot : Nat) (w : SlotWidth) (seen : ShufSeen I) :
    Option (List (ShufMove I.Reg I.VReg I.Cond) × SymState I) :=
  let filt {α : Type} (xs : List α) (p : α → Bool) :=
    shufFilterMap xs fun x => if p x then some x else none
  let ord {α : Type} (xs : List α) (mkL : α → I.Loc) :=
    let has (x : α) := shufAny targets fun p => locEq p.2 (mkL x)
    filt xs (fun x => !has x) ++ filt xs has
  let prep {α : Type} (cands : List α) (mkL : α → I.Loc) (mkSt : α → I.Move) (dstLoc : I.Loc) :=
    shufFindSome cands fun tmp =>
      (shufMoveFor I nslots saved st sa (mkL tmp) true).bind fun mv =>
        let seq := [mv, .base (mkSt tmp)]
        (shufSeqSafe I nslots saved allowBorrow st targets pend seq seen).bind fun st' =>
          if holdsLoc I st' sa dstLoc then some (seq, st') else none
  Option.casesOn (symArgWidth st.vecWidths sa)
    (if !slotWidthEq w .w64 || (findGprFor I true st.regs sa).isSome then none
     else
       let gs := filt (I.frame.allocatable ++ saved ++ I.frame.argRegs ++ I.frame.retRegs)
         fun r => !(I.frame.scratch.contains r) &&
           shufCanWriteTmp I nslots allowBorrow st targets pend (.gpr r) [r] []
       prep (ord gs .gpr) .gpr (.st dstSlot) (.slot dstSlot .w64))
    fun wsa =>
      if !Nat.ble wsa.bits w.bits || (shufFindVec I true st.regs sa).isSome then none
      else
        let vs := filt (I.vec.vecAllocatable ++ I.vec.vecArgRegs ++ I.vec.vecRetRegs)
          fun v => !(I.vec.vecScratch.contains v) &&
            shufCanWriteTmp I nslots allowBorrow st targets pend (.vec v) [] [v]
        prep (ord vs .vec) .vec (.vst w dstSlot) (.slot dstSlot w)

@[noinline]
def shufCycleShift {R M : Type} (mkPair : R → R → M) (mkLast : R → M) : List R → List M
  | [] => []
  | a :: rest =>
    List.casesOn rest [mkLast a] fun b _ => mkPair a b :: shufCycleShift mkPair mkLast rest

@[noinline]
def shufFindCycle {R : Type} [BEq R] (edges : List (R × R)) (start : R) : Option (List R) :=
  let rec walk : Nat → R → List R → Option (List R)
    | 0 => fun _ _ => none
    | fuel + 1 => fun cur path =>
      Option.casesOn (edges.find? fun p => p.1 == cur) none fun e =>
        Option.casesOn (path.findIdx? (· == e.2))
          (walk fuel e.2 (path ++ [e.2]))
          fun idx => let cyc := path.drop idx; if cyc.length >= 2 then some cyc else none
  walk (edges.length + 1) start [start]

@[noinline]
def shufVecWidthAt (I : Isa) (st : SymState I) (vd : I.VReg) : SlotWidth :=
  st.regs.foldl (fun w p =>
    RegLoc.casesOn p.2 (fun _ => w) (fun _ => w)
      (fun v => if v == vd then Option.casesOn (symArgWidth st.vecWidths p.1) w (maxSlotWidth w)
       else w)
      (fun _ => w)) .w64

@[noinline]
def shufRotateCycles (I : Isa) (nslots : Nat) (saved : List I.Reg) (st : SymState I)
    (targets pend : List (SymArg × I.Loc)) (seen : ShufSeen I) :
    Option (List (ShufMove I.Reg I.VReg I.Cond) × SymState I) :=
  let isVar (sa : SymArg) : Bool :=
    SymArg.casesOn sa (fun _ => true) (fun _ => false) (fun _ _ => false) (fun _ _ => false)
  let trySeq (seq : List (ShufMove I.Reg I.VReg I.Cond)) :=
    (shufSeqSafe I nslots saved false st targets pend seq seen).bind fun st' =>
      let pend' := shufFilterMap targets fun p => if !holdsLoc I st' p.1 p.2 then some p else none
      if pend'.length < pend.length then some (seq, st') else none
  let gEdges : List (I.Reg × I.Reg) := shufFilterMap pend fun p =>
    if !isVar p.1 then none
    else Loc.casesOn p.2
      (fun d => if locBlocked I nslots st pend (.gpr d) then
          (findGprFor I true st.regs p.1).bind fun s => if s == d then none else some (d, s)
        else none) (fun _ => none) (fun _ => none) (fun _ _ => none)
  let gRot := if gEdges.isEmpty then none else
    shufFindSome I.frame.scratch fun scr => shufFindSome gEdges fun e =>
      (shufFindCycle gEdges e.1).bind fun cyc => List.casesOn cyc none fun c0 _ =>
        trySeq (.base (.mov scr c0) ::
          shufCycleShift (fun a b => .base (.mov a b)) (fun l => .base (.mov l scr)) cyc)
  Option.casesOn gRot
    (let vEdges : List (I.VReg × I.VReg) := shufFilterMap pend fun p =>
      if !isVar p.1 then none
      else Loc.casesOn p.2 (fun _ => none)
        (fun vd => if locBlocked I nslots st pend (.vec vd) then
            (shufFindVec I true st.regs p.1).bind fun s => if s == vd then none else some (vd, s)
          else none) (fun _ => none) (fun _ _ => none)
     if vEdges.isEmpty then none else
       shufFindSome I.vec.vecScratch fun vscr => shufFindSome vEdges fun e =>
         (shufFindCycle vEdges e.1).bind fun cyc => List.casesOn cyc none fun c0 _ =>
           let w0 := shufVecWidthAt I st c0
           trySeq (.base (.vmov w0 vscr c0) ::
             shufCycleShift (fun a b => .base (.vmov (shufVecWidthAt I st b) a b))
               (fun l => .base (.vmov w0 l vscr)) cyc))
    some

@[noinline]
def shufBreakCycles (I : Isa) (nslots : Nat) (saved : List I.Reg) (allowBorrow : Bool)
    (st : SymState I) (targets pend : List (SymArg × I.Loc)) (seen : ShufSeen I) :
    Option (List (ShufMove I.Reg I.VReg I.Cond) × SymState I) :=
  let R0 := Option (List (ShufMove I.Reg I.VReg I.Cond) × SymState I)
  let orS (a : R0) (b : Unit → R0) : R0 := Option.casesOn a (b ()) some
  let isVar (sa : SymArg) : Bool :=
    SymArg.casesOn sa (fun _ => true) (fun _ => false) (fun _ _ => false) (fun _ _ => false)
  let filt {α : Type} (xs : List α) (p : α → Bool) :=
    shufFilterMap xs fun x => if p x then some x else none
  let ord {α : Type} (xs : List α) (mkL : α → I.Loc) :=
    let has (x : α) := shufAny targets fun p => locEq p.2 (mkL x)
    filt xs (fun x => !has x) ++ filt xs has
  let nsGprs := filt (I.frame.allocatable ++ saved ++ I.frame.argRegs ++ I.frame.retRegs)
    fun r => !(I.frame.scratch.contains r)
  let nsVecs := filt (I.vec.vecAllocatable ++ I.vec.vecArgRegs ++ I.vec.vecRetRegs)
    fun v => !(I.vec.vecScratch.contains v)
  let hasIdle (sa : SymArg) := SymArg.casesOn sa
    (fun _ => (findFlagFor I st.regs sa).isSome || shufHasSafeSlotCopy I nslots st pend sa ||
      shufAny st.regs fun p =>
        let chkG (r : I.Reg) := !(I.frame.scratch.contains r) && symArgMatchesGpr p.1 sa &&
          !(shufAny pend fun q => locEq q.2 (.gpr r))
        RegLoc.casesOn p.2 chkG chkG
          (fun v => !(I.vec.vecScratch.contains v) && symArgEq p.1 sa &&
            !(shufAny pend fun q => locEq q.2 (.vec v)))
          (fun _ => false))
    (fun _ => true) (fun _ _ => true)
    (fun w c => shufAny I.vec.vecAllocatable fun v0 => (I.vec.vmovi w v0 c).isSome)
  let tryBreak (sa : SymArg) (loc : I.Loc) (mvs : List (ShufMove I.Reg I.VReg I.Cond)) : R0 :=
    if !allowBorrow then
      shufFindSome mvs fun mv => (shufMvSafe I nslots saved false st targets pend mv false seen).map
        ([mv], ·)
    else
      shufFindSome mvs fun mv1 =>
        Option.casesOn (execShufMove I nslots saved mv1 st) none fun p1 =>
          let atomic := (shufMoveFor I nslots saved p1.2 sa loc true).bind fun mv2 =>
            (shufSeqSafe I nslots saved true st targets pend [mv1, mv2] seen).bind fun st2 =>
              if holdsLoc I st2 sa loc then some ([mv1, mv2], st2) else none
          Option.casesOn atomic
            ((shufMvSafe I nslots saved true st targets pend mv1 false seen).map ([mv1], ·)) some
  let brkGpr : R0 :=
    let gPend : List (SymArg × I.Reg) := shufFilterMap pend fun p =>
      if !isVar p.1 then none
      else Loc.casesOn p.2
        (fun d => if locBlocked I nslots st pend (.gpr d) && (!allowBorrow || !hasIdle p.1)
          then some (p.1, d) else none) (fun _ => none) (fun _ => none) (fun _ _ => none)
    shufFindSome gPend fun q =>
      let es := shufFilterMap st.regs fun p =>
        let chk (r' : I.Reg) := if r' == q.2 then some p.1 else none
        RegLoc.casesOn p.2 chk chk (fun _ => none) (fun _ => none)
      let cs := ord (filt nsGprs fun r =>
        !(r == q.2) && (es.isEmpty || shufAny es fun s0 => !(holdsLoc I st s0 (.gpr r)))) .gpr
      tryBreak q.1 (.gpr q.2) (cs.map fun tmp => .base (.mov tmp q.2))
  let brkVec : R0 :=
    let vPend : List (SymArg × I.VReg) := shufFilterMap pend fun p =>
      if !isVar p.1 then none
      else Loc.casesOn p.2 (fun _ => none)
        (fun vd => if locBlocked I nslots st pend (.vec vd) && (!allowBorrow || !hasIdle p.1)
          then some (p.1, vd) else none) (fun _ => none) (fun _ _ => none)
    shufFindSome vPend fun q =>
      let w := shufVecWidthAt I st q.2
      let es := vecEntries st.vecWidths w q.2 st.regs
      let cs := ord (filt nsVecs fun v =>
        !(v == q.2) && (es.isEmpty || shufAny es fun s0 => !(holdsLoc I st s0 (.vec v)))) .vec
      tryBreak q.1 (.vec q.2) (cs.map fun vtmp => .base (.vmov w vtmp q.2))
  let brkSlot : R0 :=
    let blockedSlots := insSort (fun a b => Nat.ble a.1 b.1) (shufFilterMap pend fun p =>
      Loc.casesOn p.2 (fun _ => none) (fun _ => none) (fun _ => none) fun i w => some (i, w))
    let gs := filt nsGprs fun r =>
      shufCanWriteTmp I nslots allowBorrow st targets pend (.gpr r) [r] []
    let vs := filt nsVecs fun v =>
      shufCanWriteTmp I nslots allowBorrow st targets pend (.vec v) [] [v]
    if gs.isEmpty && vs.isEmpty then none
    else
      let ordG := ord gs .gpr
      let seVars (se : SlotEntry) :=
        SlotEntry.casesOn se id (fun sas => sas.map Prod.fst) (fun _ sas => sas)
      let pick (mvs : List (ShufMove I.Reg I.VReg I.Cond)) :=
        shufFindSome mvs fun mv =>
          (shufMvSafe I nslots saved allowBorrow st targets pend mv false seen).map ([mv], ·)
      shufFindSome blockedSlots fun bw =>
        shufNatFind (fun j =>
          (st.slots.find? j).bind fun se =>
            if !(rangesOverlap bw.1 bw.2.slots j se.slots) then none
            else shufFindSome (seVars se) fun sa =>
              if !isVar sa then none
              else if !(shufAny pend fun q => symArgEq q.1 sa) then none
              else if !shufSlotOverlapBlocked I nslots st sa bw.1 bw.2.slots then none
              else Option.casesOn (symArgWidth st.vecWidths sa)
                (pick (ordG.map fun t => .base (.ld t j)))
                fun _ => SlotEntry.casesOn se (fun _ => none) (fun _ => none) fun sw _ =>
                  pick (vs.map fun vt => .base (.vld sw vt j)))
          (bw.1 - min bw.1 7) (bw.2.slots + min bw.1 7)
  orS brkGpr fun _ => orS brkVec fun _ => brkSlot

@[noinline]
def shufSpillTemp (I : Isa) (nslots : Nat) (saved : List I.Reg) (st : SymState I)
    (targets pend : List (SymArg × I.Loc)) (seen : ShufSeen I) :
    Option (List (ShufMove I.Reg I.VReg I.Cond) × SymState I) :=
  let isVar (sa : SymArg) : Bool :=
    SymArg.casesOn sa (fun _ => true) (fun _ => false) (fun _ _ => false) (fun _ _ => false)
  let filt {α : Type} (xs : List α) (p : α → Bool) :=
    shufFilterMap xs fun x => if p x then some x else none
  let tgtSlotHit (i k : Nat) := shufAny targets fun p =>
    Loc.casesOn p.2 (fun _ => false) (fun _ => false) (fun _ => false)
      (fun j w => rangesOverlap i k j w.slots)
  let findTmp (k : Nat) : Option Nat :=
    let free := shufNatFind (fun i =>
      if Nat.ble (i + k) nslots && !(tgtSlotHit i k || shufNatAny (fun j =>
          Option.casesOn (st.slots.find? j) false fun se => rangesOverlap i k j se.slots)
          (i - 7) (k + 7)) then some i else none) 0 nslots
    Option.casesOn free
      (if !(shufAny targets fun p =>
          Loc.casesOn p.2 (fun _ => false) (fun _ => false) (fun _ => false) fun _ _ => true) then
         none
       else shufNatFind (fun i =>
         if Nat.ble (i + k) nslots && !(tgtSlotHit i k || shufNatAny (fun j =>
             Option.casesOn (st.slots.find? j) false fun se =>
               rangesOverlap i k j se.slots &&
               shufAny targets fun p => isVar p.1 && shufSlotHolds st.vecWidths se p.1)
             (i - 7) (k + 7)) then some i else none) 0 nslots)
      some
  let isNeeded (sa : SymArg) := isVar sa &&
    (shufAny targets (fun q => symArgEq q.1 sa) ||
     shufAny pend fun q => SymArg.casesOn q.1
       (fun x => Option.casesOn (shufAddImmBase? st.defs x) false fun base =>
         symArgEq (.var base) sa)
       (fun _ => false) (fun _ _ => false) (fun _ _ => false))
  let nsGprs := filt (I.frame.allocatable ++ saved ++ I.frame.argRegs ++ I.frame.retRegs)
    fun r => !(I.frame.scratch.contains r)
  let nsVecs := filt (I.vec.vecAllocatable ++ I.vec.vecArgRegs ++ I.vec.vecRetRegs)
    fun v => !(I.vec.vecScratch.contains v)
  let spillGpr := (findTmp 1).bind fun sl =>
    let gs := filt nsGprs fun r =>
      let es := shufFilterMap st.regs fun p =>
        let chk (r' : I.Reg) := if r' == r then some p.1 else none
        RegLoc.casesOn p.2 chk chk (fun _ => none) (fun _ => none)
      !es.isEmpty && shufAny es fun sa => isNeeded sa && !(shufHasSafeSlotCopy I nslots st pend sa)
    let ord := filt gs (fun r => !(locBlocked I nslots st pend (.gpr r))) ++
      filt gs (fun r => locBlocked I nslots st pend (.gpr r))
    shufFindSome ord fun r =>
      (shufMvSafe I nslots saved false st targets pend (.base (.st sl r)) true seen).map
        ([.base (.st sl r)], ·)
  Option.casesOn spillGpr
    (shufFindSome nsVecs fun v =>
      let w := shufVecWidthAt I st v
      let es := vecEntries st.vecWidths w v st.regs
      if es.isEmpty || !(shufAny es fun sa =>
          isNeeded sa && !(shufHasSafeSlotCopy I nslots st pend sa)) then none
      else (findTmp w.slots).bind fun sl =>
        (shufMvSafe I nslots saved false st targets pend (.base (.vst w sl v)) true seen).map
          ([.base (.vst w sl v)], ·))
    some

@[noinline]
def shufStep (I : Isa) (nslots : Nat) (saved : List I.Reg) (st : SymState I)
    (targets : List (SymArg × I.Loc)) (seen : ShufSeen I)
    (acc : List (ShufMove I.Reg I.VReg I.Cond)) :
    Option (SymState I × ShufSeen I × List (ShufMove I.Reg I.VReg I.Cond)) :=
  let pend := shufFilterMap targets fun p => if !holdsLoc I st p.1 p.2 then some p else none
  List.casesOn pend none fun _ _ =>
    let seen' := (pend.length, st.regs, st.slots) :: seen
    let R0 := Option (List (ShufMove I.Reg I.VReg I.Cond) × SymState I)
    let orS (a : R0) (b : Unit → R0) : R0 := Option.casesOn a (b ()) some
    let isVar (sa : SymArg) : Bool :=
      SymArg.casesOn sa (fun _ => true) (fun _ => false) (fun _ _ => false) (fun _ _ => false)
    let filt {α : Type} (xs : List α) (p : α → Bool) :=
      shufFilterMap xs fun x => if p x then some x else none
    let ord {α : Type} (xs : List α) (mkL : α → I.Loc) :=
      let has (x : α) := shufAny targets fun p => locEq p.2 (mkL x)
      filt xs (fun x => !has x) ++ filt xs has
    let onlyG (sa : SymArg) := isVar sa && (findGprFor I false st.regs sa).isSome &&
      (findGprFor I true st.regs sa).isNone && (findFlagFor I st.regs sa).isNone &&
      !shufHasSlotCopy nslots st.vecWidths st.slots sa
    let onlyV (sa : SymArg) := isVar sa && (shufFindVec I false st.regs sa).isSome &&
      (shufFindVec I true st.regs sa).isNone && !shufHasSlotCopy nslots st.vecWidths st.slots sa
    let slotCands := insSort (fun a b =>
        let idx (l : I.Loc) := Loc.casesOn l (fun _ => 0) (fun _ => 0) (fun _ => 0) fun i _ => i
        Nat.ble (idx a.2) (idx b.2))
      (filt pend fun p =>
        Loc.casesOn p.2 (fun _ => false) (fun _ => false) (fun _ => false) fun _ _ => true)
    let mvSlot (m : ShufMove I.Reg I.VReg I.Cond) : Option Nat :=
      ShufMove.casesOn m
        (fun bm => Move.casesOn bm (fun _ _ => none) (fun _ _ => none) (fun _ i => some i)
          (fun _ _ => none) (fun _ _ => none) (fun _ _ _ => none) (fun _ _ _ => none)
          (fun _ _ i => some i) (fun _ _ _ => none))
        (fun _ _ _ _ => none)
    let evacDirect : R0 := shufFindSome pend fun p =>
      let sa := p.1; let loc := p.2
      let og := onlyG sa; let ov := !og && onlyV sa
      if !og && !ov then none
      else Loc.casesOn loc
        (fun _ => if og then (shufMoveFor I nslots saved st sa loc true).bind fun mv =>
            (shufMvSafe I nslots saved false st targets pend mv true seen').map ([mv], ·) else none)
        (fun _ => if ov then (shufMoveFor I nslots saved st sa loc true).bind fun mv =>
            (shufMvSafe I nslots saved false st targets pend mv true seen').map ([mv], ·) else none)
        (fun _ => none)
        (fun i w => if !(locBlocked I nslots st pend (.slot i w)) then
            shufTrySlotPrep I nslots saved false st targets pend sa i w seen' else none)
    let evacToTmp (sa : SymArg) : R0 :=
      let n0 := shufFragileCount I nslots st pend
      let chk (allowB : Bool) (mv : ShufMove I.Reg I.VReg I.Cond) :=
        (shufMvSafe I nslots saved allowB st targets pend mv true seen').bind fun st' =>
          let pend' := shufFilterMap targets fun q =>
            if !holdsLoc I st' q.1 q.2 then some q else none
          if shufFragileCount I nslots st' pend' < n0 then some ([mv], st') else none
      if onlyG sa then
        (findGprFor I false st.regs sa).bind fun scr =>
          let allG := filt (I.frame.allocatable ++ saved ++ I.frame.argRegs ++ I.frame.retRegs)
            fun r => !(I.frame.scratch.contains r)
          let oG := ord (filt allG fun r => !(locBlocked I nslots st pend (.gpr r))) .gpr
          orS (shufFindSome oG fun tmp => chk false (.base (.mov tmp scr))) fun _ =>
            shufFindSome allG fun tmp => chk true (.base (.mov tmp scr))
      else if onlyV sa then
        (shufFindVec I false st.regs sa).bind fun vscr =>
          let w := shufVecWidthAt I st vscr
          let allV := filt (I.vec.vecAllocatable ++ I.vec.vecArgRegs ++ I.vec.vecRetRegs)
            fun v => !(I.vec.vecScratch.contains v)
          let oV := ord (filt allV fun v => !(locBlocked I nslots st pend (.vec v))) .vec
          orS (shufFindSome oV fun vt => chk false (.base (.vmov w vt vscr))) fun _ =>
            shufFindSome allV fun vt => chk true (.base (.vmov w vt vscr))
      else none
    let evacIndirect : R0 := shufFindSome pend fun p =>
      orS (evacToTmp p.1) fun _ =>
        SymArg.casesOn p.1 (fun x =>
          if (findGprFor I true st.regs p.1).isNone then
            Option.casesOn (shufAddImmBase? st.defs x) none fun base => evacToTmp (.var base)
          else none) (fun _ => none) (fun _ _ => none) (fun _ _ => none)
    let directStore : R0 := shufFindSome slotCands fun p =>
      Loc.casesOn p.2 (fun _ => none) (fun _ => none) (fun _ => none) fun i w =>
        if locBlocked I nslots st pend (.slot i w) then none
        else (shufMoveFor I nslots saved st p.1 (.slot i w) false).bind fun mv =>
          (shufMvSafe I nslots saved false st targets pend mv true seen').map ([mv], ·)
    let directVarReg (allowNewBlk : Bool) : R0 :=
      let cands := shufFilterMap pend fun p =>
        if !isVar p.1 || locBlocked I nslots st pend p.2 then none
        else (shufMoveFor I nslots saved st p.1 p.2 true).map fun mv => (p.1, p.2, mv)
      let nonLd := filt cands fun c => (mvSlot c.2.2).isNone
      let lds := insSort (fun a b => Nat.ble ((mvSlot a.2.2).getD 0) ((mvSlot b.2.2).getD 0))
        (filt cands fun c => (mvSlot c.2.2).isSome)
      shufFindSome (nonLd ++ lds) fun c =>
        (shufMvSafe I nslots saved false st targets pend c.2.2 allowNewBlk seen').map ([c.2.2], ·)
    let directImmReg (allowNewBlk : Bool) : R0 := shufFindSome pend fun p =>
      if isVar p.1 || locBlocked I nslots st pend p.2 then none
      else (shufMoveFor I nslots saved st p.1 p.2 true).bind fun mv =>
        (shufMvSafe I nslots saved false st targets pend mv allowNewBlk seen').map ([mv], ·)
    let prepSlot (allowBorrow : Bool) : R0 := shufFindSome slotCands fun p =>
      Loc.casesOn p.2 (fun _ => none) (fun _ => none) (fun _ => none) fun i w =>
        if locBlocked I nslots st pend (.slot i w) then none
        else shufTrySlotPrep I nslots saved allowBorrow st targets pend p.1 i w seen'
    let stepRes : R0 :=
      orS evacDirect fun _ =>
      orS directStore fun _ =>
      orS (directVarReg false) fun _ =>
      orS (directImmReg false) fun _ =>
      orS evacIndirect fun _ =>
      orS (prepSlot false) fun _ =>
      orS (shufRotateCycles I nslots saved st targets pend seen') fun _ =>
      orS (directVarReg true) fun _ =>
      orS (directImmReg true) fun _ =>
      orS (prepSlot true) fun _ =>
      orS (shufBreakCycles I nslots saved false st targets pend seen') fun _ =>
      orS (shufBreakCycles I nslots saved true st targets pend seen') fun _ =>
      shufSpillTemp I nslots saved st targets pend seen'
    stepRes.map fun p => (p.2, seen', p.1.reverse ++ acc)

def pmoveLoop (I : Isa) (nslots : Nat) (saved : List I.Reg) :
    Nat → SymState I → List (SymArg × I.Loc) → ShufSeen I →
    List (ShufMove I.Reg I.VReg I.Cond) → List (ShufMove I.Reg I.VReg I.Cond)
  | 0 => fun _ _ _ acc => acc.reverse
  | fuel + 1 => fun st targets seen acc =>
    Option.casesOn (shufStep I nslots saved st targets seen acc) acc.reverse fun q =>
      pmoveLoop I nslots saved fuel q.1 targets q.2.1 q.2.2

def pmoveAux (I : Isa) (nslots : Nat) (saved : List I.Reg) (fuel : Nat) (st : SymState I)
    (targets : List (SymArg × I.Loc)) (acc : List (ShufMove I.Reg I.VReg I.Cond)) :
    List (ShufMove I.Reg I.VReg I.Cond) :=
  pmoveLoop I nslots saved fuel st targets [] acc

abbrev shuffleFuel (n : Nat) : Nat := 6 * n + 16

def shuffle (I : Isa) (nslots : Nat) (saved : List I.Reg) (st : SymState I)
    (tgts : List (SymArg × I.Loc)) (deadHint : Bool := false) :
    Option (List I.Directive × SymState I) :=
  if tgts.all fun p => holdsLoc I st p.1 p.2 then some ([], st)
  else
    let mvs := pmoveAux I nslots saved (shuffleFuel tgts.length) st tgts []
    Option.casesOn (execShufMoves I nslots saved mvs st deadHint) none fun p =>
      if tgts.all fun q => holdsLoc I p.2 q.1 q.2 then some p else none

end

end Rega
end LeanQbe.T
