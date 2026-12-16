module

public import LeanQbe.T.RegaDefs
public import LeanQbe.T.RegaZero
public import LeanQbe.T.RegaZext

/-!
# Wave 6.2-A Checked Helpers (`RegaW62`)

Pure symbolic-allocator helpers for:
* `OPT-7b` scratch-constant preservation (`killScr`, `moveKeepsScr`);
* `OPT-10a` cross-block `.gprZ` / `.gprZ`-slot verification (`holdsZLoc`, `entryZOk`,
  `buildEntryBaseZ`, `bindBlockParamsZ`);
* `OPT-10b` canonical zero-extension op elision (`elideRegOp?`) and `64->32/16/8` load
  truncation fusion (`tryLoadTrunc`);
* `OPT-7c` GPR-preferred immediate selection (`tryArgPref`, `pickPArgsCode`).
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T
namespace Rega

/-! ## Scratch-Constant Invariant Helpers (`OPT-7b`) -/

/-- Drop any scratch-constant entries whose registers appear in `gClob`. -/
def killScr {Reg : Type} [DecidableEq Reg] (gClob : List Reg)
    (scr : List (Reg × BitVec 64)) : List (Reg × BitVec 64) :=
  scr.filter fun p => !(gClob.contains p.1)

/-- Scratch-address entry surviving `mv` (non-scratch `mov` keeps `sa` unless `d` is base/idx). -/
def moveKeepsScrAddr (I : Isa) (mv : I.Move) (sa : Option (ScrAddr I.Reg)) :
    Option (ScrAddr I.Reg) :=
  Move.casesOn (motive := fun _ => Option (ScrAddr I.Reg)) mv
    (fun d _ => if I.frame.scratch.contains d then none else killScrAddr [d] sa)
    (fun _ _ => none) (fun _ _ => none) (fun _ _ => none) (fun _ _ => none)
    (fun _ _ _ => none) (fun _ _ _ => none) (fun _ _ _ => none) (fun _ _ _ => none)

/-- Scratch-constant map surviving `mv` (`mov` to a non-scratch register keeps all scratch
constants; any other move conservatively drops scratch entries). -/
def moveKeepsScr (I : Isa) (mv : I.Move)
    (scr : List (I.Reg × BitVec 64)) : List (I.Reg × BitVec 64) :=
  Move.casesOn (motive := fun _ => List (I.Reg × BitVec 64)) mv
    (fun d _ => if I.frame.scratch.contains d then [] else killScr [d] scr)
    (fun _ _ => []) (fun _ _ => []) (fun _ _ => []) (fun _ _ => [])
    (fun _ _ _ => []) (fun _ _ _ => []) (fun _ _ _ => []) (fun _ _ _ => [])

/-! ## Cross-Block `.gprZ` Entry Checking (`OPT-10a`) -/

/-- `true` when `R` maps `.var x` to canonical `.gprZ r`. -/
def holdsVarGprZ (I : Isa) (R : List (SymArg × RegLoc I.Reg I.VReg I.Cond))
    (x : Nat) (r : I.Reg) : Bool :=
  R.any fun p => symArgEq p.1 (.var x) && regLocEq p.2 (.gprZ r)

/-- `true` when `st` guarantees `AbiGprHolds` for `sa` placed at `loc` (either `.gpr r` or
64-bit stack slot `.slot i .w64`). -/
def holdsZLoc (I : Isa) (st : SymState I) (sa : SymArg) (loc : I.Loc) : Bool :=
  Loc.casesOn loc
    (fun r => SymArg.casesOn sa
      (fun x => holdsVarGprZ I st.regs x r)
      (fun b => st.regs.any fun p =>
        symArgEq p.1 (.immBits 64 (if b then 1#64 else 0#64)) && regLocMatchesGpr p.2 r)
      (fun _ c => st.regs.any fun p => symArgEq p.1 (.immBits 64 c) && regLocMatchesGpr p.2 r)
      (fun _ _ => false))
    (fun _ => false) (fun _ => false)
    (fun i w =>
      if !slotWidthEq w .w64 then false
      else SymArg.casesOn sa
        (fun x => Option.casesOn (st.slots.find? i) false fun se =>
          SlotEntry.casesOn se (fun _ => false)
            (fun sas => sas.any fun p => p.2 && symArgEq p.1 (.var x))
            (fun _ _ => false))
        (fun _ => false) (fun _ _ => false) (fun _ _ => false))

/-- Check `en.liveZ` and `en.plocZ` against post-shuffle state `st` and incoming `argTgts`. -/
def entryZOk (I : Isa) (st : SymState I) (en : Entry I.Reg I.VReg I.Cond)
    (argTgts : List (SymArg × I.Loc)) : Bool :=
  let rec goLive : List (SymArg × I.Loc) → List Bool → Bool
    | [], _ | _, [] => true
    | (sa, loc) :: rest, z :: zs => (!z || holdsZLoc I st sa loc) && goLive rest zs
  let rec goArg : List (SymArg × I.Loc) → List Bool → Bool
    | [], _ | _, [] => true
    | (sa, loc) :: rest, z :: zs => (!z || holdsZLoc I st sa loc) && goArg rest zs
  goLive en.live en.liveZ && goArg argTgts en.plocZ


def killZeroExt {Reg : Type} [DecidableEq Reg] (gClob : List Reg) (zeroExt : List Reg) :
    List Reg :=
  zeroExt.filter fun r => !(gClob.contains r)

def eraseIfOverlaps (i d : Nat) (slots : Trie SlotEntry) : Trie SlotEntry :=
  if Nat.ble d i then
    Option.casesOn (slots.find? (i - d)) slots fun se =>
      if Nat.ble (d + 1) se.slots then slots.erase (i - d) else slots
  else slots

def eraseSeq (i : Nat) : Nat → Trie SlotEntry → Trie SlotEntry
  | 0, slots => slots | k + 1, slots => eraseSeq (i + 1) k (slots.erase i)

def clearSlotRange (i k : Nat) (slots : Trie SlotEntry) : Trie SlotEntry :=
  eraseSeq i k (eraseIfOverlaps i 1 (eraseIfOverlaps i 2 (eraseIfOverlaps i 3
    (eraseIfOverlaps i 4 (eraseIfOverlaps i 5 (eraseIfOverlaps i 6
      (eraseIfOverlaps i 7 slots)))))))

def addSlotEntry (vw : Trie SlotWidth) (sa : SymArg) (i : Nat) (w : SlotWidth)
    (slots : Trie SlotEntry) : Option (Trie SlotEntry) :=
  Option.casesOn (symArgWidth vw sa)
    (if !slotWidthEq w .w64 then none
     else
       let d := some ((clearSlotRange i 1 slots).insert i (.gpr [sa]))
       Option.casesOn (slots.find? i) d fun se =>
         SlotEntry.casesOn se
           (fun sas => some (slots.insert i (.gpr (sa :: sas))))
           (fun sas => some (slots.insert i (.gprZ ((sa, false) :: sas))))
           (fun _ _ => d))
    fun wsa =>
      if !Nat.ble wsa.bits w.bits then none
      else
        let d := some ((clearSlotRange i w.slots slots).insert i (.vec w [sa]))
        Option.casesOn (slots.find? i) d fun se =>
          SlotEntry.casesOn se (fun _ => d) (fun _ => d)
            (fun w' sas => if slotWidthEq w' w then some (slots.insert i (.vec w (sa :: sas)))
                           else d)

/-- Add a `.gprZ` entry into a 64-bit slot in `slots` (clearing overlaps if overwriting non-GPR). -/
def addSlotZEntry (vw : Trie SlotWidth) (sa : SymArg) (z : Bool) (i : Nat) (w : SlotWidth)
    (slots : Trie SlotEntry) : Option (Trie SlotEntry) :=
  Option.casesOn (symArgWidth vw sa)
    (if !slotWidthEq w .w64 then none
     else
       let d := some ((clearSlotRange i 1 slots).insert i (.gprZ [(sa, z)]))
       Option.casesOn (slots.find? i) d fun se =>
         SlotEntry.casesOn se
           (fun sas => some (slots.insert i (.gprZ ((sa, z) :: sas.map (·, false)))))
           (fun sas => some (slots.insert i (.gprZ ((sa, z) :: sas))))
           (fun _ _ => d))
    (fun _ => none)

/-- Variant of `buildEntryBase` that restores `.gprZ` facts flagged in `liveZ`. -/
def buildEntryBaseZ (I : Isa) (nslots : Nat) (vw : Trie SlotWidth) :
    List (SymArg × I.Loc) → List Bool → SymState I → Option (SymState I)
  | [] => fun _ st => some st
  | (sa, loc) :: rest => fun zs st =>
    let isVar := SymArg.casesOn sa (fun _ => true) (fun _ => false) (fun _ _ => false)
      (fun _ _ => false)
    Loc.casesOn loc
      (fun r =>
        if !(I.frame.scratch.contains r) then
          let rl := if zs.headD false && isVar then RegLoc.gprZ r else .gpr r
          buildEntryBaseZ I nslots vw rest zs.tail { st with regs := (sa, rl) :: st.regs }
        else none)
      (fun v =>
        if !(I.vec.vecScratch.contains v) && (symArgWidth vw sa).isSome then
          buildEntryBaseZ I nslots vw rest zs.tail { st with regs := (sa, .vec v) :: st.regs }
        else none)
      (fun c =>
        buildEntryBaseZ I nslots vw rest zs.tail { st with regs := (sa, .flag c) :: st.regs })
      (fun i w =>
        if !Nat.ble (i + w.slots) nslots then none
        else
          let res :=
            if zs.headD false && isVar && (symArgWidth vw sa).isNone && slotWidthEq w .w64 then
              addSlotZEntry vw sa true i w st.slots
            else addSlotEntry vw sa i w st.slots
          res.bind fun slots' =>
            buildEntryBaseZ I nslots vw rest zs.tail { st with slots := slots' })

/-- Variant of `bindBlockParams` that restores `.gprZ` facts flagged in `plocZ`. -/
def bindBlockParamsZ (I : Isa) (nslots : Nat) :
    (ts : List Ty) → List I.Loc → List Bool → Nat → SymState I → Option (SymState I)
  | [], [], _, _, st => some st
  | t :: ts, loc :: locs, zs, nv, st =>
    let isZ := zs.headD false
    Loc.casesOn loc
      (fun r =>
        if !(I.frame.scratch.contains r) && isGprTy I t then
          let rl := if isZ then RegLoc.gprZ r else .gpr r
          let zExt :=
            if isZ && tyEq t (.bits 32) then r :: killZeroExt [r] st.zeroExt32
            else killZeroExt [r] st.zeroExt32
          bindBlockParamsZ I nslots ts locs zs.tail (nv + 1)
            { st with regs := (.var nv, rl) :: st.regs, zeroExt32 := zExt }
        else none)
      (fun v => (vecWidth? I t).bind fun w =>
        if !(I.vec.vecScratch.contains v) then
          bindBlockParamsZ I nslots ts locs zs.tail (nv + 1)
            { st with regs := (.var nv, .vec v) :: st.regs, vecWidths := st.vecWidths.insert nv w }
        else none)
      (fun c => Ty.casesOn t
        (bindBlockParamsZ I nslots ts locs zs.tail (nv + 1)
          { st with regs := (.var nv, .flag c) :: st.regs })
        (fun _ => none) (fun _ => none) (fun _ _ => none))
      (fun i w =>
        if !(Nat.ble (i + w.slots) nslots && (isGprTy I t || (vecWidth? I t).isSome)) then none
        else
          let vw' := match vecWidth? I t with
            | some wt => st.vecWidths.insert nv wt | none => st.vecWidths
          let res :=
            if isZ && (vecWidth? I t).isNone && slotWidthEq w .w64 then
              addSlotZEntry vw' (.var nv) true i w st.slots
            else addSlotEntry vw' (.var nv) i w st.slots
          res.bind fun slots' =>
            bindBlockParamsZ I nslots ts locs zs.tail (nv + 1)
              { st with slots := slots', vecWidths := vw' })
  | _, _, _, _, _ => none

/-! ## Unified Zero-Cost Same-Register Op Elision (`OPT-10b`) -/

/-- `true` when `R` maps `.var x` to `.gpr rd` or `.gprZ rd`. -/
def hasVarGprW (I : Isa) (R : List (SymArg × RegLoc I.Reg I.VReg I.Cond))
    (x : Nat) (rd : I.Reg) : Bool :=
  R.any fun p => symArgEq p.1 (.var x) && regLocMatchesGpr p.2 rd

/-- Attempt to elide a same-register `.zext`, `.trunc`, `.ofBool`, `.copy`, or `.bitcast` op,
returning `some (rd, isGprZ, addZ32)` where `isGprZ` marks canonical `.gprZ rd` and `addZ32`
adds `rd` to `zeroExt32`. -/
def elideRegOp? (I : Isa) (st : SymState I) (lazyT : Bool := false)
    {sig ts : List Ty} (code : OpCode sig ts) (args : Tup (Arg VNat) sig)
    (dsts : Tup (PDst I.Reg I.VReg I.Cond) ts) : Option (I.Reg × Bool × Bool) :=
  let onZext (m n : Nat) (pa : Tup (Arg VNat) [.bits m])
      (pd : Tup (PDst I.Reg I.VReg I.Cond) [.bits n]) : Option (I.Reg × Bool × Bool) :=
    Arg.casesOn pa.1 (fun x => PDst.casesOn (motive := fun _ _ => Option (I.Reg × Bool × Bool)) pd.1
      (fun rd =>
        if Nat.ble m n && Nat.ble n 64 && I.gpr.elideZext32 &&
            (holdsVarGprZ I st.regs x rd ||
              (Nat.beq m 32 && st.zeroExt32.contains rd && hasVarGprW I st.regs x rd)) then
          some (rd, true, Nat.beq n 32)
        else none) (fun _ => none) (fun _ => none)) (fun _ => none)
  let onTrunc (m n : Nat) (pa : Tup (Arg VNat) [.bits m])
      (pd : Tup (PDst I.Reg I.VReg I.Cond) [.bits n]) : Option (I.Reg × Bool × Bool) :=
    Arg.casesOn pa.1 (fun x => PDst.casesOn (motive := fun _ _ => Option (I.Reg × Bool × Bool)) pd.1
      (fun rd =>
        if !(Nat.ble n m && Nat.ble n 64 && hasVarGprW I st.regs x rd) then none
        else if I.gpr.elideZext32 && Nat.beq n 32 &&
            I.gpr.zeroUpper32Op (.trunc m n) (.gpr rd, ()) (.gpr rd, ()) then
          if st.zeroExt32.contains rd then some (rd, true, true)
          else if lazyT then some (rd, false, false) else none
        else let isZ := Nat.beq n 32 && st.zeroExt32.contains rd; some (rd, isZ, isZ))
      (fun _ => none) (fun _ => none)) (fun _ => none)
  let onOfBool (n : Nat) (pa : Tup (Arg VNat) [.bool])
      (pd : Tup (PDst I.Reg I.VReg I.Cond) [.bits n]) : Option (I.Reg × Bool × Bool) :=
    Arg.casesOn pa.1 (fun x => PDst.casesOn (motive := fun _ _ => Option (I.Reg × Bool × Bool)) pd.1
      (fun rd =>
        if Nat.blt 0 n && Nat.ble n 64 && holdsVarGprZ I st.regs x rd then
          some (rd, true, Nat.beq n 32)
        else none) (fun _ => none) (fun _ => none)) (fun _ => none)
  let onCopy (t : Ty) : Tup (Arg VNat) [t] → Tup (PDst I.Reg I.VReg I.Cond) [t] →
      Option (I.Reg × Bool × Bool) :=
    Ty.casesOn (motive := fun t => Tup (Arg VNat) [t] → Tup (PDst I.Reg I.VReg I.Cond) [t] →
        Option (I.Reg × Bool × Bool)) t
      (fun pa pd => Arg.casesOn pa.1
        (fun x => PDst.casesOn (motive := fun _ _ => Option (I.Reg × Bool × Bool)) pd.1
          (fun rd =>
            if holdsVarGprZ I st.regs x rd then some (rd, true, false)
            else if hasVarGprW I st.regs x rd &&
                !I.gpr.zeroExtOp (.copy .bool) (.gpr rd, ()) (.gpr rd, ()) then
              some (rd, false, false)
            else none) (fun _ => none) (fun _ => none)) (fun _ => none))
      (fun n pa pd => Arg.casesOn pa.1
        (fun x => PDst.casesOn (motive := fun _ _ => Option (I.Reg × Bool × Bool)) pd.1
          (fun rd =>
            if !Nat.ble n 64 then none
            else if holdsVarGprZ I st.regs x rd then some (rd, true, Nat.beq n 32)
            else if !hasVarGprW I st.regs x rd then none
            else if I.gpr.elideZext32 && Nat.beq n 32 &&
                I.gpr.zeroUpper32Op (.copy (.bits 32)) (.gpr rd, ()) (.gpr rd, ()) then
              if st.zeroExt32.contains rd then some (rd, true, true) else none
            else let isZ := Nat.beq n 32 && st.zeroExt32.contains rd; some (rd, isZ, isZ))
          (fun _ => none) (fun _ => none)) (fun _ => none))
      (fun _ _ _ => none) (fun _ _ _ _ => none)
  let onBitcast (t u : Ty) : t.size = u.size → Tup (Arg VNat) [t] →
      Tup (PDst I.Reg I.VReg I.Cond) [u] → Option (I.Reg × Bool × Bool) :=
    Ty.casesOn (motive := fun t => t.size = u.size → Tup (Arg VNat) [t] →
        Tup (PDst I.Reg I.VReg I.Cond) [u] → Option (I.Reg × Bool × Bool)) t
      (fun _ _ _ => none)
      (fun m => Ty.casesOn (motive := fun u => (Ty.bits m).size = u.size →
          Tup (Arg VNat) [.bits m] → Tup (PDst I.Reg I.VReg I.Cond) [u] →
          Option (I.Reg × Bool × Bool)) u
        (fun _ _ _ => none)
        (fun n hsz pa pd => Arg.casesOn pa.1
          (fun x => PDst.casesOn (motive := fun _ _ => Option (I.Reg × Bool × Bool)) pd.1
            (fun rd =>
              if !(Nat.beq m n && Nat.ble n 64) then none
              else if holdsVarGprZ I st.regs x rd then some (rd, true, Nat.beq n 32)
              else if !hasVarGprW I st.regs x rd then none
              else if I.gpr.elideZext32 && Nat.beq n 32 &&
                  I.gpr.zeroUpper32Op (.bitcast (.bits m) (.bits n) hsz) (.gpr rd, ())
                    (.gpr rd, ()) then
                if st.zeroExt32.contains rd then some (rd, true, true) else none
              else let isZ := Nat.beq n 32 && st.zeroExt32.contains rd; some (rd, isZ, isZ))
            (fun _ => none) (fun _ => none)) (fun _ => none))
        (fun _ _ _ _ => none) (fun _ _ _ _ _ => none))
      (fun _ _ _ _ => none) (fun _ _ _ _ _ => none)
  let R := Option (I.Reg × Bool × Bool)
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
  @OpCode.casesOn (fun sig ts _ => Tup A sig → Tup D ts → R) _ _ code onCopy u2 u2 u2 u1 u2 u2 u2
    u1 (fun _ _ _ _ => none) u2 u2 u2 u2 u2 f3 f3 u1 b1 b1 b1 b1 b1 (fun _ _ _ _ _ _ => none)
    (fun _ _ _ => none) (fun _ _ _ _ _ => none) onZext z2 onTrunc onOfBool c2 c2 w2 w2 b2 b2 b2 b2
    b2 b2 b2 b2 (fun _ _ _ _ => none) (fun _ _ _ _ => none) onBitcast (fun _ _ _ _ => none) u2 tb2
    tb2 (fun _ _ => none) s2 s2 (fun _ _ _ _ => none) (fun _ _ _ => none) (fun _ _ _ _ => none)
    (fun _ _ _ _ _ => none) (fun _ _ _ _ _ => none) tb2 (fun _ _ _ _ => none) u2 u2 u2 u2
    (fun _ _ _ => none) u1 u1 u1 (fun _ _ _ _ _ _ => none) fi fi if_ if_ (fun _ _ _ _ => none)
    (fun _ _ _ _ => none) (fun _ _ _ => none) u1 args dsts

/-- Lower cross-register `.zext m n` (`m < 32`), `.ofBool n`, or `.copy .bool` from a canonical
`.gprZ rs` operand into `.gpr rd` via flag-free register move `I.gpr.mov rd rs` (0-cycle rename
on x86-64 / Arm64 instead of `movzbl`/`movzwl`/`uxtb`/`uxth`), preserving `.gprZ rd`. -/
def tryMoveZextOp? (I : Isa) (st : SymState I)
    {sig ts : List Ty} (code : OpCode sig ts) (args : Tup (Arg VNat) sig)
    (dsts : Tup (PDst I.Reg I.VReg I.Cond) ts) :
      Option (List I.Directive × FlagMask × Bool × Bool) :=
  let R0 := Option (List I.Directive × FlagMask × Bool × Bool)
  let onZext (m n : Nat) (pa : Tup (Arg VNat) [.bits m])
      (pd : Tup (PDst I.Reg I.VReg I.Cond) [.bits n]) : R0 :=
    Arg.casesOn pa.1 (fun x => PDst.casesOn (motive := fun _ _ => R0) pd.1
      (fun rd =>
        if Nat.ble m n && Nat.blt m 32 && Nat.ble n 64 && I.gpr.elideZext32 then
          (findGprZFor I st.regs x).map fun rs =>
            (I.gpr.mov rd rs, FlagMask.none, true, Nat.beq n 32)
        else none) (fun _ => none) (fun _ => none)) (fun _ => none)
  let onOfBool (n : Nat) (pa : Tup (Arg VNat) [.bool])
      (pd : Tup (PDst I.Reg I.VReg I.Cond) [.bits n]) : R0 :=
    Arg.casesOn pa.1 (fun x => PDst.casesOn (motive := fun _ _ => R0) pd.1
      (fun rd =>
        if Nat.blt 0 n && Nat.ble n 64 && I.gpr.elideZext32 then
          (findGprZFor I st.regs x).map fun rs =>
            (I.gpr.mov rd rs, FlagMask.none, true, Nat.beq n 32)
        else none) (fun _ => none) (fun _ => none)) (fun _ => none)
  let onCopy (t : Ty) : Tup (Arg VNat) [t] → Tup (PDst I.Reg I.VReg I.Cond) [t] → R0 :=
    Ty.casesOn (motive := fun t => Tup (Arg VNat) [t] → Tup (PDst I.Reg I.VReg I.Cond) [t] → R0) t
      (fun pa pd => Arg.casesOn pa.1 (fun x => PDst.casesOn (motive := fun _ _ => R0) pd.1
        (fun rd =>
          if I.gpr.elideZext32 then
            (findGprZFor I st.regs x).map fun rs => (I.gpr.mov rd rs, FlagMask.none, true, false)
          else none) (fun _ => none) (fun _ => none)) (fun _ => none))
      (fun _ _ _ => none) (fun _ _ _ => none) (fun _ _ _ _ => none)
  let R := R0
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
  @OpCode.casesOn (fun sig ts _ => Tup A sig → Tup D ts → R) _ _ code onCopy u2 u2 u2 u1 u2 u2 u2
    u1 (fun _ _ _ _ => none) u2 u2 u2 u2 u2 f3 f3 u1 b1 b1 b1 b1 b1 (fun _ _ _ _ _ _ => none)
    (fun _ _ _ => none) (fun _ _ _ _ _ => none) onZext z2 z2 onOfBool c2 c2 w2 w2 b2 b2 b2 b2 b2 b2
    b2 b2 (fun _ _ _ _ => none) (fun _ _ _ _ => none) (fun _ _ _ _ _ => none) (fun _ _ _ _ => none)
    u2 tb2 tb2 (fun _ _ => none) s2 s2 (fun _ _ _ _ => none) (fun _ _ _ => none)
    (fun _ _ _ _ => none) (fun _ _ _ _ _ => none) (fun _ _ _ _ _ => none) tb2 (fun _ _ _ _ => none)
    u2 u2 u2 u2 (fun _ _ _ => none) u1 u1 u1 (fun _ _ _ _ _ _ => none) fi fi if_ if_
    (fun _ _ _ _ => none) (fun _ _ _ _ => none) (fun _ _ _ => none) u1 args dsts

/-- Single-`lea` scale for 32-bit `x * {3, 5, 9}` (`1 + 2^sc = c`). -/
def mulLea1Scale32? (c : BitVec 32) : Option AddrScale :=
  if c == 3#32 then some .s2
  else if c == 5#32 then some .s4
  else if c == 9#32 then some .s8
  else none

/-- Two-`lea` scale pair `(sc1, sc2)` for `x * {6, 10, 12}` (`(1 + 2^sc1) * 2^sc2 = c`). -/
def mulLea2Scales? (w : Nat) (c64 : BitVec 64) : Option (AddrScale × AddrScale) :=
  if Nat.beq w 32 then
    let c := c64.setWidth 32
    if c == 6#32 then some (.s2, .s2)
    else if c == 10#32 then some (.s4, .s2)
    else if c == 12#32 then some (.s2, .s4)
    else none
  else if Nat.beq w 64 then
    if c64 == 6#64 then some (.s2, .s2)
    else if c64 == 10#64 then some (.s4, .s2)
    else if c64 == 12#64 then some (.s2, .s4)
    else none
  else none

/-- Extract `(baseVar, disp64)` when `yVar` is a deferred `baseVar ± imm` (`w ∈ {32, 64}`). -/
def asAddImmDisp? (defs : Trie DefFact) (w yVar : Nat) : Option (Nat × Int64) :=
  if Nat.beq w 64 then
    Option.casesOn (defs.find? yVar) none fun df =>
      let n3 : Nat → Nat → Nat → Option (Nat × Int64) := fun _ _ _ => none
      let nb : Nat → Nat → BitVec 64 → Option (Nat × Int64) := fun _ _ _ => none
      DefFact.casesOn (motive := fun _ => Option (Nat × Int64)) df
        (fun b d => some (b, Int64.ofBitVec d)) nb (fun _ _ _ _ => none) (fun _ => none) n3 nb
        (fun _ _ _ _ => none) (fun _ _ _ _ => none) n3 n3 n3 (fun _ _ _ => none)
        (fun _ _ _ _ => none) n3 (fun _ _ _ _ => none) (fun _ _ => none) n3 nb (fun _ _ => none)
        (fun _ _ => none) (fun _ _ _ _ _ => none)
  else if Nat.beq w 32 then
    Option.casesOn (defs.find? yVar) none fun df =>
      let onBI (w' : Nat) (op : RmwOp) (b : Nat) (c : BitVec 64) : Option (Nat × Int64) :=
        if !Nat.beq w' 32 then none
        else RmwOp.casesOn op
          (some (b, Int64.ofBitVec ((c.setWidth 32).signExtend 64)))
          (some (b, Int64.ofBitVec ((-(c.setWidth 32)).signExtend 64)))
          none none none
      let n3 : Nat → Nat → Nat → Option (Nat × Int64) := fun _ _ _ => none
      let nb : Nat → Nat → BitVec 64 → Option (Nat × Int64) := fun _ _ _ => none
      DefFact.casesOn (motive := fun _ => Option (Nat × Int64)) df (fun _ _ => none) nb
        (fun _ _ _ _ => none) (fun _ => none) n3 nb (fun _ _ _ _ => none) onBI n3 n3 n3
        (fun _ _ _ => none) (fun _ _ _ _ => none) n3 (fun _ _ _ _ => none) (fun _ _ => none) n3 nb
        (fun _ _ => none) (fun _ _ => none) (fun _ _ _ _ _ => none)
  else none

/-- Emit two single-instruction `I.gpr.leaArith` steps computing
`rd := (if rb?.isSome then rb else 0) + (rx * c) + disp` when `(sc1, sc2)` decomposes `c`. -/
@[noinline]
def emitLea2Mul (I : Isa) (w : Nat) (rx : I.Reg) (sc1 sc2 : AddrScale)
    (rb? : Option I.Reg) (disp : Int64) (rd : I.Reg) :
    Option (List I.Directive × FlagMask × Bool) :=
  let okAlias := Option.casesOn rb? true fun rb => rd != rb
  if !okAlias then none
  else
    (I.gpr.leaArith w (some rx) rx sc1 0 rd).bind fun p1 =>
      if !Nat.beq p1.1.length 1 then none
      else
        let step2 : Option (List I.Directive × FlagMask) := Option.casesOn rb?
          (if sc2 == AddrScale.s2 then I.gpr.leaArith w (some rd) rd .s1 disp rd
           else I.gpr.leaArith w none rd sc2 disp rd)
          fun rb => I.gpr.leaArith w (some rb) rd sc2 disp rd
        step2.bind fun p2 =>
          if !Nat.beq p2.1.length 1 then none
          else some (p1.1 ++ p2.1, p1.2 ||| p2.2, Nat.beq w 32 && I.gpr.zeroUpper32LeaArith)

/-- Lower `x * {6, 10, 12} + y`, `x * {6, 10, 12} + (y ± d)`, and `x * {6, 10, 12} ± d` at
`32`/`64` bits via two `I.gpr.leaArith` instructions, plus 32-bit `x * {3, 5, 9} ± d` via one. -/
def tryMulLea (I : Isa) (st : SymState I) (w : Nat) {sig : List Ty}
    (code : OpCode sig [.bits w]) (args : Tup (Arg VNat) sig) (rd : I.Reg) :
    Option (List I.Directive × FlagMask × Bool) :=
  let R0 := Option (List I.Directive × FlagMask × Bool)
  let goVarVar (mVar yVar : Nat) : R0 :=
    match st.defs.find? mVar with
    | some (.mulVarImm w' x c64) =>
      if !Nat.beq w' w then none
      else if (findGprFor I true st.regs (.var mVar)).isSome then none
      else
        (mulLea2Scales? w c64).bind fun (sc1, sc2) =>
          (findGprFor I true st.regs (.var x)).bind fun rx =>
            ((findGprFor I true st.regs (.var yVar)).bind fun ry =>
              emitLea2Mul I w rx sc1 sc2 (some ry) 0 rd) <|>
            ((asAddImmDisp? st.defs w yVar).bind fun (bVar, disp) =>
              (findGprFor I true st.regs (.var bVar)).bind fun rb =>
                emitLea2Mul I w rx sc1 sc2 (some rb) disp rd)
    | _ => none
  let goVarImm (mVar : Nat) (disp : Int64) : R0 :=
    match st.defs.find? mVar with
    | some (.mulVarImm w' x c64) =>
      if !Nat.beq w' w then none
      else if (findGprFor I true st.regs (.var mVar)).isSome then none
      else
        (findGprFor I true st.regs (.var x)).bind fun rx =>
          (if Nat.beq w 32 then
            (mulLea1Scale32? (c64.setWidth 32)).bind fun sc =>
              (I.gpr.leaArith 32 (some rx) rx sc disp rd).bind fun (c, cl) =>
                if Nat.beq c.length 1 then some (c, cl, I.gpr.zeroUpper32LeaArith) else none
           else none) <|>
          ((mulLea2Scales? w c64).bind fun (sc1, sc2) =>
            emitLea2Mul I w rx sc1 sc2 none disp rd)
    | _ => none
  let onAdd (t : Ty) : Tup (Arg VNat) [t, t] → R0 :=
    Ty.casesOn (motive := fun t => Tup (Arg VNat) [t, t] → R0) t
      (fun _ => none)
      (fun _ p => Arg.casesOn p.1
        (fun a => Arg.casesOn p.2.1 (fun b => goVarVar a b <|> goVarVar b a)
          (fun cb => goVarImm a (Int64.ofBitVec (cb.signExtend 64))))
        (fun ca => Arg.casesOn p.2.1 (fun b => goVarImm b (Int64.ofBitVec (ca.signExtend 64)))
          (fun _ => none)))
      (fun _ _ => none) (fun _ _ _ => none)
  let onSub (t : Ty) : Tup (Arg VNat) [t, t] → R0 :=
    Ty.casesOn (motive := fun t => Tup (Arg VNat) [t, t] → R0) t
      (fun _ => none)
      (fun _ p => Arg.casesOn p.1
        (fun a => Arg.casesOn p.2.1 (fun _ => none)
          (fun cb => goVarImm a (Int64.ofBitVec ((-cb).signExtend 64))))
        (fun _ => none))
      (fun _ _ => none) (fun _ _ _ => none)
  let R := R0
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

/-- Lower `add (mul x y) z`, `add z (mul x y)`, or `sub z (mul x y)` at width `32`/`64` via
`I.gpr.mulAdd?` (`MADD` / `MSUB`), or constant-multiply `lea` fusion via `tryMulLea`,
returning `(code, clob, zeroUpper32)`. -/
def tryMulAdd (I : Isa) (st : SymState I) {sig ts : List Ty}
    (code : OpCode sig ts) (args : Tup (Arg VNat) sig)
    (dsts : Tup (PDst I.Reg I.VReg I.Cond) ts) :
    Option (List I.Directive × FlagMask × Bool) :=
  let R0 := Option (List I.Directive × FlagMask × Bool)
  let mulGo (mulAddFn : Nat → Bool → I.Reg → I.Reg → I.Reg → I.Reg →
      Option (List I.Directive × FlagMask))
      (sub : Bool) (w mVar accVar : Nat) (rd : I.Reg) : R0 :=
    match st.defs.find? mVar with
    | some (.mulVarVar w' x y) =>
      if Nat.beq w' w then
        (findGprFor I true st.regs (.var x)).bind fun rx =>
          (findGprFor I true st.regs (.var y)).bind fun ry =>
            (findGprFor I true st.regs (.var accVar)).bind fun ra =>
              (mulAddFn w sub rx ry ra rd).map fun (c, cl) =>
                (c, cl, Nat.beq w 32 && I.gpr.zeroUpper32MulAdd)
      else none
    | _ => none
  let onAdd (t : Ty) : Tup (Arg VNat) [t, t] → Tup (PDst I.Reg I.VReg I.Cond) [t] → R0 :=
    Ty.casesOn (motive :=
      fun t => Tup (Arg VNat) [t, t] → Tup (PDst I.Reg I.VReg I.Cond) [t] → R0) t
      (fun _ _ => none)
      (fun w pa pd => PDst.casesOn (motive := fun _ _ => R0) pd.1
        (fun rd =>
          if !(Nat.beq w 32 || Nat.beq w 64) then none
          else
            let regRes := Option.casesOn I.gpr.mulAdd? none fun mulAddFn =>
              Arg.casesOn pa.1
                (fun a => Arg.casesOn pa.2.1
                  (fun b => mulGo mulAddFn false w a b rd <|> mulGo mulAddFn false w b a rd)
                  (fun _ => none))
                (fun _ => none)
            regRes <|> tryMulLea I st w (.add (.bits w)) pa rd)
        (fun _ => none) (fun _ => none))
      (fun _ _ _ => none) (fun _ _ _ _ => none)
  let onSub (t : Ty) : Tup (Arg VNat) [t, t] → Tup (PDst I.Reg I.VReg I.Cond) [t] → R0 :=
    Ty.casesOn (motive :=
      fun t => Tup (Arg VNat) [t, t] → Tup (PDst I.Reg I.VReg I.Cond) [t] → R0) t
      (fun _ _ => none)
      (fun w pa pd => PDst.casesOn (motive := fun _ _ => R0) pd.1
        (fun rd =>
          if !(Nat.beq w 32 || Nat.beq w 64) then none
          else
            let regRes := Option.casesOn I.gpr.mulAdd? none fun mulAddFn =>
              Arg.casesOn pa.1
                (fun a => Arg.casesOn pa.2.1 (fun b => mulGo mulAddFn true w b a rd)
                  (fun _ => none))
                (fun _ => none)
            regRes <|> tryMulLea I st w (.sub (.bits w)) pa rd)
        (fun _ => none) (fun _ => none))
      (fun _ _ _ => none) (fun _ _ _ _ => none)
  let R := R0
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
  @OpCode.casesOn (fun sig ts _ => Tup A sig → Tup D ts → R) _ _ code u1 onAdd onSub u2 u1 u2 u2 u2
    u1 (fun _ _ _ _ => none) u2 u2 u2 u2 u2 f3 f3 u1 b1 b1 b1 b1 b1 (fun _ _ _ _ _ _ => none)
    (fun _ _ _ => none) (fun _ _ _ _ _ => none) z2 z2 z2 (fun _ _ _ => none) c2 c2 w2 w2 b2 b2 b2
    b2 b2 b2 b2 b2 (fun _ _ _ _ => none) (fun _ _ _ _ => none) (fun _ _ _ _ _ => none)
    (fun _ _ _ _ => none) u2 tb2 tb2 (fun _ _ => none) s2 s2 (fun _ _ _ _ => none)
    (fun _ _ _ => none) (fun _ _ _ _ => none) (fun _ _ _ _ _ => none) (fun _ _ _ _ _ => none) tb2
    (fun _ _ _ _ => none) u2 u2 u2 u2 (fun _ _ _ => none) u1 u1 u1 (fun _ _ _ _ _ _ => none) fi fi
    if_ if_ (fun _ _ _ _ => none) (fun _ _ _ _ => none) (fun _ _ _ => none) u1 args dsts

/-! ## GPR-Preferred Immediate Operands (`OPT-7c`) -/

@[noinline]
def tryFlag (I : Isa) (R : List (SymArg × RegLoc I.Reg I.VReg I.Cond)) (pref : List I.Cond)
    {α : Type} (sa : SymArg) (k : I.Cond → Option α) : Option α :=
  (pref.findSome? fun c =>
    if R.any (fun p => symArgEq p.1 sa && regLocEq p.2 (.flag c)) then k c else none) <|>
  (R.findSome? fun p =>
    RegLoc.casesOn p.2 (fun _ => none) (fun _ => none) (fun _ => none)
      (fun c => if symArgEq p.1 sa then k c else none))

@[noinline]
def tryGpr (I : Isa) (R : List (SymArg × RegLoc I.Reg I.VReg I.Cond)) {α : Type}
    (sa : SymArg) (k : I.Reg → Option α) : Option α :=
  R.findSome? fun p =>
    let hit (r : I.Reg) := if !(I.frame.scratch.contains r) && symArgMatchesGpr p.1 sa then k r
      else none
    RegLoc.casesOn p.2 hit hit (fun _ => none) (fun _ => none)

@[noinline]
def tryVec (I : Isa) (R : List (SymArg × RegLoc I.Reg I.VReg I.Cond)) {α : Type}
    (sa : SymArg) (k : I.VReg → Option α) : Option α :=
  R.findSome? fun p =>
    RegLoc.casesOn p.2 (fun _ => none) (fun _ => none)
      (fun v => if !(I.vec.vecScratch.contains v) && symArgEq p.1 sa then k v else none)
      (fun _ => none)

/-- `tryArg`, consulting `preferReg` on `.bits n, .imm c` to try a live GPR before inline imm. -/
@[noinline]
def tryArgPref (I : Isa) (st : SymState I) (pref : List I.Cond) (preferReg : Bool) {α : Type}
    (t : Ty) (a : Arg VNat t) (k : PArg I.Reg I.VReg I.Cond t → Option α) : Option α :=
  match t, a with
  | .bool, .var x =>
    tryFlag I st.regs pref (.var x) (fun c => k (.flag c)) <|>
      tryGpr I st.regs (.var x) (fun r => k (.gpr r))
  | .bool, .imm b =>
    tryFlag I st.regs pref (.immBool b) (fun c => k (.flag c)) <|> k (.imm b) <|>
      tryGpr I st.regs (.immBool b) (fun r => k (.gpr r))
  | .bits _, .var x => tryGpr I st.regs (.var x) (fun r => k (.gpr r))
  | .bits n, .imm c =>
    if Nat.ble n 64 && preferReg then
      tryGpr I st.regs (.immBits n (c.setWidth 64)) (fun r => k (.gpr r)) <|> k (.imm c)
    else
      k (.imm c) <|>
        if Nat.ble n 64 then tryGpr I st.regs (.immBits n (c.setWidth 64)) (fun r => k (.gpr r))
        else none
  | .pair ta tb, .var x =>
    tryVec I st.regs (.var x) (fun v => k (.vec v)) <|>
      Option.casesOn (st.defs.find? x) none fun df =>
        let onVC (w : SlotWidth) (c : BitVec 512) : Option α :=
          Option.casesOn (vecWidth? I (.pair ta tb)) none fun wt =>
            if slotWidthEq w wt then tryVec I st.regs (.immVec w c) (fun v => k (.vec v))
            else none
        let n3 : Nat → Nat → Nat → Option α := fun _ _ _ => none
        let nb : Nat → Nat → BitVec 64 → Option α := fun _ _ _ => none
        DefFact.casesOn (motive := fun _ => Option α) df (fun _ _ => none) nb
          (fun _ _ _ _ => none) (fun _ => none) n3 nb (fun _ _ _ _ => none)
          (fun _ _ _ _ => none) n3 n3 n3 (fun _ _ _ => none) (fun _ _ _ _ => none) n3
          (fun _ _ _ _ => none) (fun _ _ => none) n3 nb (fun _ _ => none) onVC
          (fun _ _ _ _ _ => none)
  | .float _, .var x => tryVec I st.regs (.var x) (fun v => k (.vec v))
  | .pair ta tb, .imm c =>
    k (.imm c) <|> Option.casesOn (vecWidth? I (.pair ta tb)) none fun w =>
      tryVec I st.regs (.immVec w ((toBits (.pair ta tb) c).setWidth 512)) (fun v => k (.vec v))
  | .float f, .imm c =>
    k (.imm c) <|> Option.casesOn (vecWidth? I (.float f)) none fun w =>
      tryVec I st.regs (.immVec w ((toBits (.float f) c).setWidth 512)) (fun v => k (.vec v))

/-- `pickPArgs` variant consulting `I.gpr.prefersRegImm` for argument `idx` (onwards) of `code`. -/
def pickPArgsCode (I : Isa) (st : SymState I) (pref : List I.Cond) {sig₀ rs₀ : List Ty}
    (code : OpCode sig₀ rs₀) {α : Type} (idx : Nat) :
    {sig : List Ty} → Tup (Arg VNat) sig →
    (Tup (PArg I.Reg I.VReg I.Cond) sig → Option α) → Option α
  | [], (), k => k ()
  | t :: _, (a, as), k =>
    let pReg := Ty.casesOn (motive := fun t => Arg VNat t → Bool) t
      (fun _ => false)
      (fun n a => Arg.casesOn a (fun _ => false) fun c =>
        I.gpr.prefersRegImm code idx n (c.setWidth 64))
      (fun _ _ => false) (fun _ _ _ => false) a
    tryArgPref I st pref pReg t a fun pa =>
      pickPArgsCode I st pref code (idx + 1) as fun pas => k (pa, pas)

/-! ## Factored Helpers from `Rega.lean` -/

def saveCsList (I : Isa) (base : Nat) : List I.Reg → List I.Directive
  | [] => [] | r :: rs => I.frame.slotSt base r ++ saveCsList I (base + 1) rs

def restoreCsList (I : Isa) (base : Nat) : List I.Reg → List I.Directive
  | [] => [] | r :: rs => I.frame.slotLd r base ++ restoreCsList I (base + 1) rs

def saveCs (I : Isa) (base : Nat) (rs : List I.Reg) : List I.Directive := saveCsList I base rs
def restoreCs (I : Isa) (base : Nat) (rs : List I.Reg) : List I.Directive := restoreCsList I base rs

def recordAddVarImm (defs : Trie DefFact) (x : Nat) (c : BitVec 64) : DefFact :=
  let d0 := DefFact.addImm64 x c
  Option.casesOn (defs.find? x) d0 fun df =>
    let onAddr (b idx sh : Nat) (d : BitVec 64) : DefFact :=
      if Nat.beq sh 0 then .addImm64 x c else .addrSum b idx sh (d + c)
    let n3 : Nat → Nat → Nat → DefFact := fun _ _ _ => d0
    let nb : Nat → Nat → BitVec 64 → DefFact := fun _ _ _ => d0
    DefFact.casesOn (motive := fun _ => DefFact) df (fun b d => .addImm64 b (d + c))
      (fun idx sh d => .scaleOff idx sh (d + c)) onAddr (fun c0 => .imm64 (c0 + c)) n3 nb
      (fun _ _ _ _ => d0) (fun _ _ _ _ => d0) n3 n3 n3 (fun _ _ _ => d0) (fun _ _ _ _ => d0) n3
      (fun _ _ _ _ => d0) (fun _ _ => d0) n3 nb (fun _ _ => d0) (fun _ _ => d0)
      (fun _ _ _ _ _ => d0)

def recordAddScale (defs : Trie DefFact) (dfx : DefFact) (dfy? : Option DefFact) (y : Nat) :
    Option DefFact :=
  let onSc (idx sh : Nat) (d1 : BitVec 64) : Option DefFact :=
    if Nat.ble sh 3 then
      let d0 := some (DefFact.addrSum y idx sh d1)
      Option.casesOn dfy? d0 fun dfy =>
        let onAI (b : Nat) (d2 : BitVec 64) : Option DefFact :=
          if isScaledAddrSum defs b then some (.addrSum y idx sh d1)
          else some (.addrSum b idx sh (d1 + d2))
        let n3 : Nat → Nat → Nat → Option DefFact := fun _ _ _ => d0
        let nb : Nat → Nat → BitVec 64 → Option DefFact := fun _ _ _ => d0
        DefFact.casesOn (motive := fun _ => Option DefFact) dfy onAI nb (fun _ _ _ _ => d0)
          (fun _ => d0) n3 nb (fun _ _ _ _ => d0) (fun _ _ _ _ => d0) n3 n3 n3 (fun _ _ _ => d0)
          (fun _ _ _ _ => d0) n3 (fun _ _ _ _ => d0) (fun _ _ => d0) n3 nb (fun _ _ => d0)
          (fun _ _ => d0) (fun _ _ _ _ _ => d0)
    else none
  let n3 : Nat → Nat → Nat → Option DefFact := fun _ _ _ => none
  let nb : Nat → Nat → BitVec 64 → Option DefFact := fun _ _ _ => none
  DefFact.casesOn (motive := fun _ => Option DefFact) dfx (fun _ _ => none) onSc
    (fun _ _ _ _ => none) (fun _ => none) n3 nb (fun _ _ _ _ => none) (fun _ _ _ _ => none) n3 n3
    n3 (fun _ _ _ => none) (fun _ _ _ _ => none) n3 (fun _ _ _ _ => none) (fun _ _ => none) n3 nb
    (fun _ _ => none) (fun _ _ => none) (fun _ _ _ _ _ => none)

def recordAddBase (dfx : DefFact) (y : Nat) (dfy? : Option DefFact) : Option DefFact :=
  let onAI (b : Nat) (d1 : BitVec 64) : Option DefFact :=
    let d0 := some (DefFact.addrSum b y 0 d1)
    Option.casesOn dfy? d0 fun dfy =>
      let n3 : Nat → Nat → Nat → Option DefFact := fun _ _ _ => d0
      let nb : Nat → Nat → BitVec 64 → Option DefFact := fun _ _ _ => d0
      DefFact.casesOn (motive := fun _ => Option DefFact) dfy
        (fun b2 d2 => some (.addrSum b b2 0 (d1 + d2))) nb (fun _ _ _ _ => d0) (fun _ => d0) n3 nb
        (fun _ _ _ _ => d0) (fun _ _ _ _ => d0) n3 n3 n3 (fun _ _ _ => d0) (fun _ _ _ _ => d0) n3
        (fun _ _ _ _ => d0) (fun _ _ => d0) n3 nb (fun _ _ => d0) (fun _ _ => d0)
        (fun _ _ _ _ _ => d0)
  let n3 : Nat → Nat → Nat → Option DefFact := fun _ _ _ => none
  let nb : Nat → Nat → BitVec 64 → Option DefFact := fun _ _ _ => none
  DefFact.casesOn (motive := fun _ => Option DefFact) dfx onAI nb (fun _ _ _ _ => none)
    (fun _ => none) n3 nb (fun _ _ _ _ => none) (fun _ _ _ _ => none) n3 n3 n3 (fun _ _ _ => none)
    (fun _ _ _ _ => none) n3 (fun _ _ _ _ => none) (fun _ _ => none) n3 nb (fun _ _ => none)
    (fun _ _ => none) (fun _ _ _ _ _ => none)

def recordAddVarVar (defs : Trie DefFact) (x y : Nat) : DefFact :=
  let dfx? := defs.find? x
  let dfy? := defs.find? y
  let fb (_ : Unit) :=
    ((dfx?.bind (recordAddScale defs · dfy? y)) <|>
     (dfy?.bind (recordAddScale defs · dfx? x)) <|>
     (dfx?.bind (recordAddBase · y dfy?)) <|>
     (dfy?.bind (recordAddBase · x dfx?))).getD (.addrSum x y 0 0)
  let chkY (_ : Unit) := Option.casesOn dfy? (fb ()) fun dfy =>
    let n3 : Nat → Nat → Nat → DefFact := fun _ _ _ => fb ()
    let nb : Nat → Nat → BitVec 64 → DefFact := fun _ _ _ => fb ()
    DefFact.casesOn (motive := fun _ => DefFact) dfy (fun _ _ => fb ()) nb
      (fun _ _ _ _ => fb ()) (fun c => recordAddVarImm defs x c) n3 nb (fun _ _ _ _ => fb ())
      (fun _ _ _ _ => fb ()) n3 n3 n3 (fun _ _ _ => fb ()) (fun _ _ _ _ => fb ()) n3
      (fun _ _ _ _ => fb ()) (fun _ _ => fb ()) n3 nb (fun _ _ => fb ()) (fun _ _ => fb ())
      (fun _ _ _ _ _ => fb ())
  Option.casesOn dfx? (chkY ()) fun dfx =>
    let n3 : Nat → Nat → Nat → DefFact := fun _ _ _ => chkY ()
    let nb : Nat → Nat → BitVec 64 → DefFact := fun _ _ _ => chkY ()
    DefFact.casesOn (motive := fun _ => DefFact) dfx (fun _ _ => chkY ()) nb
      (fun _ _ _ _ => chkY ()) (fun c => recordAddVarImm defs y c) n3 nb (fun _ _ _ _ => chkY ())
      (fun _ _ _ _ => chkY ()) n3 n3 n3 (fun _ _ _ => chkY ()) (fun _ _ _ _ => chkY ()) n3
      (fun _ _ _ _ => chkY ()) (fun _ _ => chkY ()) n3 nb (fun _ _ => chkY ()) (fun _ _ => chkY ())
      (fun _ _ _ _ _ => chkY ())

def recordRmwBin (w : Nat) (op : RmwOp) (a b : Arg VNat (.bits w)) : Option DefFact :=
  if !Nat.ble w 64 then none
  else Arg.casesOn a
    (fun x => Arg.casesOn b (fun y => some (.binVarVar w op x y))
      (fun c => some (.binVarImm w op x (c.setWidth 64))))
    (fun c => Arg.casesOn b
      (fun y => if op.isComm then some (.binVarImm w op y (c.setWidth 64)) else none)
      (fun _ => none))

def recordMulVarImm (n x : Nat) (c : BitVec 64) : Option DefFact :=
  if Nat.beq n 64 then
    if c == 3#64 then some (.addrSum x x 1 0)
    else if c == 5#64 then some (.addrSum x x 2 0)
    else if c == 9#64 then some (.addrSum x x 3 0)
    else if c == 6#64 || c == 10#64 || c == 12#64 then some (.mulVarImm 64 x c)
    else none
  else if Nat.beq n 32 then
    let c32 := c.setWidth 32
    if c32 == 3#32 || c32 == 5#32 || c32 == 9#32 ||
        c32 == 6#32 || c32 == 10#32 || c32 == 12#32 then
      some (.mulVarImm 32 x c)
    else none
  else none

def recordDef (defs : Trie DefFact) {sig rs : List Ty} (code : OpCode sig rs)
    (args : Tup (Arg VNat) sig) : Option DefFact :=
  let onAdd (t : Ty) : Tup (Arg VNat) [t, t] → Option DefFact :=
    Ty.casesOn (motive := fun t => Tup (Arg VNat) [t, t] → Option DefFact) t
      (fun _ => none)
      (fun n p =>
        if !Nat.beq n 64 then recordRmwBin n .add p.1 p.2.1
        else Arg.casesOn p.1
          (fun x => Arg.casesOn p.2.1 (fun y => some (recordAddVarVar defs x y))
            (fun c => some (recordAddVarImm defs x (c.setWidth 64))))
          (fun c => Arg.casesOn p.2.1
            (fun x => some (recordAddVarImm defs x (c.setWidth 64))) (fun _ => none)))
      (fun _ _ => none) (fun _ _ _ => none)
  let onSub (t : Ty) : Tup (Arg VNat) [t, t] → Option DefFact :=
    Ty.casesOn (motive := fun t => Tup (Arg VNat) [t, t] → Option DefFact) t
      (fun _ => none)
      (fun n p => Arg.casesOn p.1
        (fun x => Arg.casesOn p.2.1 (fun y => recordRmwBin n .sub (.var x) (.var y))
          (fun c => if Nat.beq n 64 then some (recordAddVarImm defs x (-(c.setWidth 64)))
                    else recordRmwBin n .sub (.var x) (.imm c)))
        (fun c => recordRmwBin n .sub (.imm c) p.2.1))
      (fun _ _ => none) (fun _ _ _ => none)
  let onRmw (op : RmwOp) (t : Ty) : Tup (Arg VNat) [t, t] → Option DefFact :=
    Ty.casesOn (motive := fun t => Tup (Arg VNat) [t, t] → Option DefFact) t
      (fun _ => none) (fun n p => recordRmwBin n op p.1 p.2.1)
      (fun _ _ => none) (fun _ _ _ => none)
  let onShl (t : Ty) : Tup (Arg VNat) [t, t] → Option DefFact :=
    Ty.casesOn (motive := fun t => Tup (Arg VNat) [t, t] → Option DefFact) t
      (fun _ => none)
      (fun n p => Arg.casesOn p.1
        (fun x => Arg.casesOn p.2.1 (fun _ => none) fun k =>
          let kn := k.toNat
          if Nat.beq n 64 then
            if !Nat.blt kn 64 then none
            else
              match defs.find? x with
              | some (.imm64 c0) => some (.imm64 (c0 <<< kn))
              | some (.addImm64 b d) => some (.scaleOff b kn (d <<< kn))
              | some (.scaleOff idx sh d) =>
                if Nat.blt (sh + kn) 64 then some (.scaleOff idx (sh + kn) (d <<< kn)) else none
              | _ => some (.scaleOff x kn 0)
          else if Nat.ble n 64 && Nat.blt 0 n && Nat.blt kn n then some (.shlVarImm n x kn)
          else none)
        (fun _ => none))
      (fun _ _ => none) (fun _ _ _ => none)
  let onSh (sk : AluShift) (t : Ty) : Tup (Arg VNat) [t, t] → Option DefFact :=
    Ty.casesOn (motive := fun t => Tup (Arg VNat) [t, t] → Option DefFact) t
      (fun _ => none)
      (fun n p => Arg.casesOn p.1
        (fun x => Arg.casesOn p.2.1 (fun _ => none) fun k => recordShiftImm n sk x k)
        (fun _ => none))
      (fun _ _ => none) (fun _ _ _ => none)
  let onCopy (t : Ty) : Tup (Arg VNat) [t] → Option DefFact :=
    Ty.casesOn (motive := fun t => Tup (Arg VNat) [t] → Option DefFact) t
      (fun _ => none)
      (fun n p => Arg.casesOn p.1
        (fun x => if Nat.beq n 64 then
            Option.casesOn (defs.find? x) (some (.addImm64 x 0)) fun d =>
              if d.isAddr then some d else some (.addImm64 x 0)
          else none)
        (fun c => if Nat.beq n 64 then some (.imm64 (c.setWidth 64)) else none))
      (fun _ _ => none) (fun _ _ _ => none)
  let onAnd (t : Ty) : Tup (Arg VNat) [t, t] → Option DefFact :=
    Ty.casesOn (motive := fun t => Tup (Arg VNat) [t, t] → Option DefFact) t
      (fun _ => none)
      (fun n p => if !Nat.ble n 64 then none
        else Arg.casesOn p.1
          (fun x => Arg.casesOn p.2.1 (fun y => some (.andVarVar n x y))
            (fun c => some (.andVarImm n x (c.setWidth 64))))
          (fun c => Arg.casesOn p.2.1 (fun x => some (.andVarImm n x (c.setWidth 64)))
            (fun _ => none)))
      (fun _ _ => none) (fun _ _ _ => none)
  let onMul (t : Ty) : Tup (Arg VNat) [t, t] → Option DefFact :=
    Ty.casesOn (motive := fun t => Tup (Arg VNat) [t, t] → Option DefFact) t
      (fun _ => none)
      (fun n p => Arg.casesOn p.1
        (fun x => Arg.casesOn p.2.1
          (fun y => if Nat.beq n 32 || Nat.beq n 64 then some (.mulVarVar n x y) else none)
          (fun c => recordMulVarImm n x (c.setWidth 64)))
        (fun c => Arg.casesOn p.2.1 (fun x => recordMulVarImm n x (c.setWidth 64))
          (fun _ => none)))
      (fun _ _ => none) (fun _ _ _ => none)
  let onNeg (t : Ty) : Tup (Arg VNat) [t] → Option DefFact :=
    Ty.casesOn (motive := fun t => Tup (Arg VNat) [t] → Option DefFact) t
      (fun _ => none)
      (fun n p => Arg.casesOn p.1 (fun x => if Nat.ble n 64 then some (.negVar n x) else none)
        (fun _ => none))
      (fun _ _ => none) (fun _ _ _ => none)
  let onNot (t : Ty) : Tup (Arg VNat) [t] → Option DefFact :=
    Ty.casesOn (motive := fun t => Tup (Arg VNat) [t] → Option DefFact) t
      (fun _ => none)
      (fun n p => Arg.casesOn p.1
        (fun x => if Nat.ble n 64 then some (.binVarImm n .xor x (~~~0#64)) else none)
        (fun _ => none))
      (fun _ _ => none) (fun _ _ _ => none)
  let onSext (m n : Nat) (p : Tup (Arg VNat) [.bits m]) : Option DefFact :=
    Arg.casesOn p.1 (fun x =>
      if Nat.blt 0 m && Nat.blt m n && Nat.ble n 64 then some (.sextVar m n x) else none)
      (fun _ => none)
  let onZext (m n : Nat) (p : Tup (Arg VNat) [.bits m]) : Option DefFact :=
    Arg.casesOn p.1 (fun x =>
      if Nat.blt 0 m && Nat.blt m n && Nat.ble n 64 then some (.zextVar m n x) else none)
      (fun _ => none)
  let onTrunc (m n : Nat) (p : Tup (Arg VNat) [.bits m]) : Option DefFact :=
    Arg.casesOn p.1 (fun x =>
      if Nat.blt 0 n && Nat.blt n m && Nat.ble m 64 then some (.truncVar m n x) else none)
      (fun _ => none)
  let onOfBool (n : Nat) (p : Tup (Arg VNat) [.bool]) : Option DefFact :=
    Arg.casesOn p.1 (fun b => if Nat.blt 0 n && Nat.ble n 64 then some (.ofBoolVar n b) else none)
      (fun _ => none)
  let R := Option DefFact
  let u1 (t : Ty) : Tup (Arg VNat) [t] → R := fun _ => none
  let u2 (t : Ty) : Tup (Arg VNat) [t, t] → R := fun _ => none
  let b1 (n : Nat) : Tup (Arg VNat) [.bits n] → R := fun _ => none
  let b2 (n : Nat) : Tup (Arg VNat) [.bits n, .bits n] → R := fun _ => none
  let tb2 (t : Ty) (_ : BitVec 8) : Tup (Arg VNat) [t, t] → R := fun _ => none
  let f3 (n : Nat) : Tup (Arg VNat) [.bits n, .bits n, .bits n] → R := fun _ => none
  let c2 (n : Nat) : Tup (Arg VNat) [.bits n, .bits n, .bool] → R := fun _ => none
  let fi (f : Fmt) (_ : Nat) : Tup (Arg VNat) [.float f] → R := fun _ => none
  let if_ (n : Nat) (_ : Fmt) : Tup (Arg VNat) [.bits n] → R := fun _ => none
  let s2 : Tup (Arg VNat) [v4i32, v4i32] → R := fun _ => none
  @OpCode.casesOn (fun sig _ _ => Tup (Arg VNat) sig → R) _ _ code onCopy onAdd onSub onMul onNeg
    onAnd (onRmw .or) (onRmw .xor) onNot (fun _ _ _ => none) onShl (onSh .lsr) (onSh .asr) u2 u2 f3
    f3 u1 b1 b1 b1 b1 b1 (fun _ _ _ _ _ => none) (fun _ _ => none) (fun _ _ _ _ => none) onZext
    onSext onTrunc onOfBool c2 c2 b2 b2 b2 b2 b2 b2 b2 b2 b2 b2 (fun _ _ _ => none)
    (fun _ _ _ => none) (fun _ _ _ _ => none) (fun _ _ _ => none) u2 tb2 tb2 (fun _ => none) s2 s2
    (fun _ _ _ => none) u1 (fun _ _ _ => none) (fun _ _ _ _ => none) (fun _ _ _ _ => none) tb2
    (fun _ _ _ => none) u2 u2 u2 u2 (fun _ _ => none) u1 u1 u1 (fun _ _ _ _ _ => none) fi fi if_
    if_ (fun _ _ _ => none) (fun _ _ _ => none) (fun _ _ => none) u1 args

/-- Under `cse` (AArch64), return a subset `defs'` of `defs` that avoids unwrapping `.addImm64`
bases into non-zero-displacement `addrSum`/`scaleOff` chains, keeping hoisted `base + disp`
registers intact so indexed loads/stores lower to single-instruction `[base, idx, lsl/uxtw #sc]`. -/
def addrCseFilterDefs (defs : Trie DefFact) {sig rs : List Ty} (code : OpCode sig rs)
    (args : Tup (Arg VNat) sig) : Trie DefFact :=
  let onAdd (t : Ty) : Tup (Arg VNat) [t, t] → Trie DefFact :=
    Ty.casesOn (motive := fun t => Tup (Arg VNat) [t, t] → Trie DefFact) t
      (fun _ => defs)
      (fun n p =>
        if !Nat.beq n 64 then defs
        else Arg.casesOn p.1 (fun x => Arg.casesOn p.2.1 (fun y =>
          match defs.find? x, defs.find? y with
          | some (.imm64 _), _ | _, some (.imm64 _) => defs
          | some (.scaleOff idx sh d1), some (.addImm64 _ d2) =>
            if d1 == 0#64 && d2 != 0#64 && !Nat.beq x y then
              Trie.empty.insert x (.scaleOff idx sh d1)
            else defs
          | some (.addImm64 _ d2), some (.scaleOff idx sh d1) =>
            if d1 == 0#64 && d2 != 0#64 && !Nat.beq x y then
              Trie.empty.insert y (.scaleOff idx sh d1)
            else defs
          | some (.addImm64 _ d1), some (.addImm64 _ d2) =>
            if d1 + d2 == 0#64 then defs else .empty
          | some (.addImm64 _ d1), _ => if d1 != 0#64 then .empty else defs
          | _, some (.addImm64 _ d2) => if d2 != 0#64 then .empty else defs
          | _, _ => defs)
          (fun _ => defs)) (fun _ => defs))
      (fun _ _ => defs) (fun _ _ _ => defs)
  let onShl (t : Ty) : Tup (Arg VNat) [t, t] → Trie DefFact :=
    Ty.casesOn (motive := fun t => Tup (Arg VNat) [t, t] → Trie DefFact) t
      (fun _ => defs)
      (fun n p =>
        if !Nat.beq n 64 then defs
        else Arg.casesOn p.1 (fun x => Arg.casesOn p.2.1 (fun _ => defs) fun _ =>
          match defs.find? x with
          | some (.addImm64 _ d) => if d != 0#64 then .empty else defs
          | _ => defs)
          (fun _ => defs))
      (fun _ _ => defs) (fun _ _ _ => defs)
  let R := Trie DefFact
  let u1 (t : Ty) : Tup (Arg VNat) [t] → R := fun _ => defs
  let u2 (t : Ty) : Tup (Arg VNat) [t, t] → R := fun _ => defs
  let b1 (n : Nat) : Tup (Arg VNat) [.bits n] → R := fun _ => defs
  let b2 (n : Nat) : Tup (Arg VNat) [.bits n, .bits n] → R := fun _ => defs
  let z2 (m _ : Nat) : Tup (Arg VNat) [.bits m] → R := fun _ => defs
  let tb2 (t : Ty) (_ : BitVec 8) : Tup (Arg VNat) [t, t] → R := fun _ => defs
  let f3 (n : Nat) : Tup (Arg VNat) [.bits n, .bits n, .bits n] → R := fun _ => defs
  let c2 (n : Nat) : Tup (Arg VNat) [.bits n, .bits n, .bool] → R := fun _ => defs
  let fi (f : Fmt) (_ : Nat) : Tup (Arg VNat) [.float f] → R := fun _ => defs
  let if_ (n : Nat) (_ : Fmt) : Tup (Arg VNat) [.bits n] → R := fun _ => defs
  let s2 : Tup (Arg VNat) [v4i32, v4i32] → R := fun _ => defs
  @OpCode.casesOn (fun sig _ _ => Tup (Arg VNat) sig → R) _ _ code u1 onAdd u2 u2 u1 u2 u2 u2 u1
    (fun _ _ _ => defs) onShl u2 u2 u2 u2 f3 f3 u1 b1 b1 b1 b1 b1 (fun _ _ _ _ _ => defs)
    (fun _ _ => defs) (fun _ _ _ _ => defs) z2 z2 z2 (fun _ _ => defs) c2 c2 b2 b2 b2 b2 b2 b2 b2
    b2 b2 b2 (fun _ _ _ => defs) (fun _ _ _ => defs) (fun _ _ _ _ => defs) (fun _ _ _ => defs) u2
    tb2 tb2 (fun _ => defs) s2 s2 (fun _ _ _ => defs) u1 (fun _ _ _ => defs) (fun _ _ _ _ => defs)
    (fun _ _ _ _ => defs) tb2 (fun _ _ _ => defs) u2 u2 u2 u2 (fun _ _ => defs) u1 u1 u1
    (fun _ _ _ _ _ => defs) fi fi if_ if_ (fun _ _ _ => defs) (fun _ _ _ => defs) (fun _ _ => defs)
    u1 args

/-- `recordDef`, except that under `cse` an `x ± c` over a scaled `addrSum` `x` is recorded as
`addImm64 x (±c)` (`recordDef` over empty facts), and `add`/`shl` over `.addImm64` preserves the
hoisted base register (`addrCseFilterDefs`). -/
def recordDefC (cse : Bool) (defs : Trie DefFact) {sig rs : List Ty} (code : OpCode sig rs)
    (args : Tup (Arg VNat) sig) : Option DefFact :=
  if cse then
    recordDef (if addrCseHit defs code args then .empty else addrCseFilterDefs defs code args)
      code args
  else recordDef defs code args

/-- Record a cheap vector constant definition (`copy`, `declassify`, `splat`) for `vmovi` remat. -/
def recordDefVec (I : Isa) {sig rs : List Ty} (code : OpCode sig rs)
    (args : Tup (Arg VNat) sig) : Option (SlotWidth × BitVec 512) :=
  let onCp (t : Ty) : Tup (Arg VNat) [t] → Option (SlotWidth × BitVec 512) :=
    Ty.casesOn (motive := fun t => Tup (Arg VNat) [t] → Option (SlotWidth × BitVec 512)) t
      (fun _ => none) (fun _ _ => none) (fun _ _ => none)
      (fun a b p => Arg.casesOn p.1 (fun _ => none) fun c =>
        (vecWidth? I (.pair a b)).map (·, (toBits (.pair a b) c).setWidth 512))
  let onSp (s v : Ty) : Tup (Arg VNat) [s] → Option (SlotWidth × BitVec 512) :=
    Ty.casesOn (motive := fun _ => Tup (Arg VNat) [s] → Option (SlotWidth × BitVec 512)) v
      (fun _ => none) (fun _ _ => none) (fun _ _ => none)
      (fun a b p => Arg.casesOn p.1 (fun _ => none) fun cs =>
        (vecWidth? I (.pair a b)).map
          (·, (toBits (.pair a b) (evalSplat s (.pair a b) cs)).setWidth 512))
  let R := Option (SlotWidth × BitVec 512)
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
  @OpCode.casesOn (fun sig _ _ => Tup (Arg VNat) sig → R) _ _ code onCp u2 u2 u2 u1 u2 u2 u2 u1
    (fun _ _ _ => none) u2 u2 u2 u2 u2 f3 f3 u1 b1 b1 b1 b1 b1 (fun _ _ _ _ _ => none)
    (fun _ _ => none) (fun _ _ _ _ => none) z2 z2 z2 (fun _ _ => none) c2 c2 b2 b2 b2 b2 b2 b2 b2
    b2 b2 b2 (fun _ _ _ => none) (fun _ _ _ => none) (fun _ _ _ _ => none) (fun _ _ _ => none) u2
    tb2 tb2 (fun _ => none) s2 s2 (fun _ _ _ => none) u1 onSp (fun _ _ _ _ => none)
    (fun _ _ _ _ => none) tb2 (fun _ _ _ => none) u2 u2 u2 u2 (fun _ _ => none) u1 u1 u1
    (fun _ _ _ _ _ => none) fi fi if_ if_ (fun _ _ _ => none) (fun _ _ _ => none) (fun _ _ => none)
    onCp args

/-! ## Shared `tryArg`, `tryAddr`, and Scratch-Aware / Narrowing Lowering Helpers -/

@[reducible] def tryArg (I : Isa) (st : SymState I) (pref : List I.Cond) {α : Type}
    (t : Ty) (a : Arg VNat t) (k : PArg I.Reg I.VReg I.Cond t → Option α) : Option α :=
  tryArgPref I st pref false t a k

/-- Lookup a non-scratch live GPR holding some `.var p` whose `addrDefOf` is `.addrSum base idx`
with shift `sh` and displacement `d'` matching `d' == d` or `d' == 0` (`I.gpr.addrCse` reuse). -/
@[noinline]
def findAddrCseGpr (I : Isa) (st : SymState I) (base idx sh : Nat) (d : BitVec 64) :
    Option (I.Reg × Int64) :=
  if !I.gpr.addrCse then none
  else
    st.regs.findSome? fun e =>
      SymArg.casesOn e.1 (fun p =>
        let chk (r : I.Reg) : Option (I.Reg × Int64) :=
          if I.frame.scratch.contains r then none
          else match addrDefOf true st.defs p with
            | some (.addrSum b' i' sh' d') =>
              if Nat.beq b' base && Nat.beq i' idx && Nat.beq sh' sh &&
                  (d' == d || d' == 0#64) then
                some (r, Int64.ofBitVec (d - d'))
              else none
            | _ => none
        RegLoc.casesOn e.2 chk chk (fun _ => none) (fun _ => none))
        (fun _ => none) (fun _ _ => none) (fun _ _ => none)

@[noinline]
def tryAddr (I : Isa) (st : SymState I) (vh : VariantHint) {α : Type}
    (a : Arg VNat i64) (k : AddrArg I.Reg → Option α) : Option α :=
  Arg.casesOn a (fun x =>
    let foldDisp := VariantHint.casesOn vh none none none none none
      (fun off => Option.casesOn (st.defs.find? x) none fun df =>
        let onAI (base : Nat) (d : BitVec 64) :=
          if d == off.toBitVec then (findGprFor I true st.regs (.var base)).bind fun rb =>
            k (.baseDisp rb off)
          else none
        let n3 : Nat → Nat → Nat → Option α := fun _ _ _ => none
        let nb : Nat → Nat → BitVec 64 → Option α := fun _ _ _ => none
        DefFact.casesOn (motive := fun _ => Option α) df onAI nb (fun _ _ _ _ => none)
          (fun _ => none) n3 nb (fun _ _ _ _ => none) (fun _ _ _ _ => none) n3 n3 n3
          (fun _ _ _ => none) (fun _ _ _ _ => none) n3 (fun _ _ _ _ => none) (fun _ _ => none) n3
          nb (fun _ _ => none) (fun _ _ => none) (fun _ _ _ _ _ => none)) none
    let directDef := Option.casesOn (st.defs.find? x) none fun df =>
      let onAI (base : Nat) (d : BitVec 64) :=
        (findGprFor I true st.regs (.var base)).bind fun rb => k (.baseDisp rb (Int64.ofBitVec d))
      let onAS (base idx sh : Nat) (d : BitVec 64) :=
        ((findAddrCseGpr I st base idx sh d).bind fun p => k (.baseDisp p.1 p.2)) <|>
        ((AddrScale.ofShift? sh).bind fun sc =>
          (findGprFor I true st.regs (.var base)).bind fun rb =>
            (findGprFor I true st.regs (.var idx)).bind fun ri =>
              k (.baseIdxDisp rb ri sc (Int64.ofBitVec d)))
      let n3 : Nat → Nat → Nat → Option α := fun _ _ _ => none
      let nb : Nat → Nat → BitVec 64 → Option α := fun _ _ _ => none
      DefFact.casesOn (motive := fun _ => Option α) df onAI nb onAS (fun c => k (.imm c)) n3 nb
        (fun _ _ _ _ => none) (fun _ _ _ _ => none) n3 n3 n3 (fun _ _ _ => none)
        (fun _ _ _ _ => none) n3 (fun _ _ _ _ => none) (fun _ _ => none) n3 nb (fun _ _ => none)
        (fun _ _ => none) (fun _ _ _ _ _ => none)
    let addrDef := Option.casesOn (addrDefOf I.gpr.addrCse st.defs x) none fun df =>
      let onAS (base idx sh : Nat) (d : BitVec 64) :=
        ((findAddrCseGpr I st base idx sh d).bind fun p => k (.baseDisp p.1 p.2)) <|>
        ((AddrScale.ofShift? sh).bind fun sc =>
          ((findGprFor I true st.regs (.var base)).bind fun rb =>
            (findGprFor I true st.regs (.var idx)).bind fun ri =>
              k (.baseIdxDisp rb ri sc (Int64.ofBitVec d))) <|>
          (if !I.addrZextGprZOnly then none else
            (zextAddrSumVar? st.defs base idx sh).bind fun p =>
              (findGprFor I true st.regs (.var p.1)).bind fun rb =>
                (findGprZFor I st.regs p.2.1).bind fun ri =>
                  k (.baseIdxDisp rb ri sc (Int64.ofBitVec d))))
      let n3 : Nat → Nat → Nat → Option α := fun _ _ _ => none
      let nb : Nat → Nat → BitVec 64 → Option α := fun _ _ _ => none
      DefFact.casesOn (motive := fun _ => Option α) df (fun _ _ => none) nb onAS (fun _ => none) n3
        nb (fun _ _ _ _ => none) (fun _ _ _ _ => none) n3 n3 n3 (fun _ _ _ => none)
        (fun _ _ _ _ => none) n3 (fun _ _ _ _ => none) (fun _ _ => none) n3 nb (fun _ _ => none)
        (fun _ _ => none) (fun _ _ _ _ _ => none)
    foldDisp <|>
      ((findGprFor I true st.regs (.var x)).bind fun rx => k (.baseDisp rx 0)) <|>
      directDef <|> addrDef)
    (fun c => k (.imm c) <|>
      (findGprFor I true st.regs (.immBits 64 c)).bind fun r => k (.baseDisp r 0))

/-- Scratch-constant + scratch-address aware GPR load lowering. -/
@[noinline]
def lowerLoadAddrScr (I : Isa) (st1 : SymState I) (vh : VariantHint) (t : Ty) (d : I.Reg)
    (a : Arg VNat i64) :
    Option (List I.Directive × FlagMask × List (I.Reg × BitVec 64) × Option (ScrAddr I.Reg)) :=
  let fb : Option (List I.Directive × FlagMask × List (I.Reg × BitVec 64)) :=
    (I.gpr.loadScr?.bind fun fn => tryAddr I st1 vh a (fn st1.scrConsts t d)) <|>
      (I.gpr.loadZextIdxScr?.bind fun fn => tryAddrZext I st1 a (fn st1.scrConsts t d)) <|>
      ((tryAddr I st1 vh a (I.gpr.load t d) <|>
        tryAddrZext I st1 a (I.gpr.loadZextIdx t d)).map fun p => (p.1, p.2, []))
  (I.gpr.loadAddrScr?.bind fun fn => tryAddr I st1 vh a (fn st1.scrConsts st1.scrAddr t d)) <|>
    (I.gpr.loadZextIdxAddrScr?.bind fun fn =>
      tryAddrZext I st1 a (fn st1.scrConsts st1.scrAddr t d)) <|>
    fb.map fun p => (p.1, p.2.1, p.2.2, none)

/-- Scratch-constant + scratch-address aware GPR store lowering. -/
@[noinline]
def lowerStoreAddrScr (I : Isa) (st1 : SymState I) (vh : VariantHint) (t : Ty)
    (pa : PArg I.Reg I.VReg I.Cond t) (a : Arg VNat i64) :
    Option (List I.Directive × FlagMask × List (I.Reg × BitVec 64) × Option (ScrAddr I.Reg)) :=
  let fb : Option (List I.Directive × FlagMask × List (I.Reg × BitVec 64)) :=
    (I.gpr.storeScr?.bind fun fn => tryAddr I st1 vh a (fn st1.scrConsts t pa)) <|>
      (I.gpr.storeZextIdxScr?.bind fun fn => tryAddrZext I st1 a (fn st1.scrConsts t pa)) <|>
      ((tryAddr I st1 vh a (I.gpr.store t pa) <|>
        tryAddrZext I st1 a (I.gpr.storeZextIdx t pa)).map fun p => (p.1, p.2, []))
  (I.gpr.storeAddrScr?.bind fun fn => tryAddr I st1 vh a (fn st1.scrConsts st1.scrAddr t pa)) <|>
    (I.gpr.storeZextIdxAddrScr?.bind fun fn =>
      tryAddrZext I st1 a (fn st1.scrConsts st1.scrAddr t pa)) <|>
    fb.map fun p => (p.1, p.2.1, p.2.2, none)

/-- `true` when `code` is an integer comparison `.cmp` producing `.bool`. -/
def isCmpOp {sig rs : List Ty} (code : OpCode sig rs) : Bool :=
  let onCmp (_ : CmpOp) (t m : Ty) (_ : m = t.mask) : Bool :=
    Ty.casesOn t false
      (fun _ => Ty.casesOn m true (fun _ => false) (fun _ => false) (fun _ _ => false))
      (fun _ => false) (fun _ _ => false)
  let t1 : Ty → Bool := fun _ => false
  let n1 : Nat → Bool := fun _ => false
  let t2 : Ty → Ty → Bool := fun _ _ => false
  let n2 : Nat → Nat → Bool := fun _ _ => false
  let tb : Ty → BitVec 8 → Bool := fun _ _ => false
  @OpCode.casesOn (fun _ _ _ => Bool) _ _ code t1 t1 t1 t1 t1 t1 t1 t1 t1 tb t1 t1 t1 t1 t1 n1 n1
    t1 n1 n1 n1 n1 n1 onCmp t1 (fun _ _ _ => false) n2 n2 n2 n1 n1 n1 n1 n1 n1 n1 n1 n1 n1 n1 n1 n1
    t2 t2 (fun _ _ _ => false) tb t1 tb tb false false false (fun _ _ => false) t1 t2
    (fun _ _ _ => false) (fun _ _ _ => false) tb t2 t1 t1 t1 t1 t1 t1 t1 t1 (fun _ _ _ _ => false)
    (fun _ _ => false) (fun _ _ => false) (fun _ _ => false) (fun _ _ => false) (fun _ _ => false)
    t2 (fun _ => false) t1

/-- Whether scalar `op` must bypass `opScr?` so flag-output specs
(`boolFlagOut?`/`aluZeroOut?`) hold. -/
def usePlainOp (I : Isa) {sig rs : List Ty} (code : OpCode sig rs)
    (pas : Tup (PArg I.Reg I.VReg I.Cond) sig)
    (dsts : Tup (PDst I.Reg I.VReg I.Cond) rs) : Bool :=
  List.casesOn (motive := fun rs => OpCode sig rs → Tup (PDst I.Reg I.VReg I.Cond) rs → Bool) rs
    (fun _ _ => false)
    (fun t ts => List.casesOn
      (motive := fun ts => OpCode sig (t :: ts) → Tup (PDst I.Reg I.VReg I.Cond) (t :: ts) → Bool)
      ts
      (Ty.casesOn (motive := fun t => OpCode sig [t] → Tup (PDst I.Reg I.VReg I.Cond) [t] → Bool) t
        (fun c ds => PDst.casesOn (motive := fun _ _ => Bool) ds.1
          (fun rd => !isCmpOp c && (I.gpr.boolFlagOut? c pas (.gpr rd)).isSome)
          (fun _ => false) (fun _ => false))
        (fun w c ds => I.gpr.opAddrScr?.isNone && Nat.ble w 64 &&
          (I.gpr.aluZeroOut? w c ds.1).isSome)
        (fun _ _ _ => false) (fun _ _ _ _ => false))
      (fun _ _ _ _ => false))
    code dsts

/-- Scratch-constant + scratch-address aware scalar `op` lowering. -/
@[noinline]
def lowerOpAddrScr (I : Isa) (st1 : SymState I) (vh : VariantHint) {sig rs : List Ty}
    (code : OpCode sig rs) (pas : Tup (PArg I.Reg I.VReg I.Cond) sig)
    (dsts : Tup (PDst I.Reg I.VReg I.Cond) rs) :
    Option (List I.Directive × FlagMask × List (I.Reg × BitVec 64) × Option (ScrAddr I.Reg)) :=
  if usePlainOp I code pas dsts then
    (I.gpr.op code pas dsts vh).map fun p => (p.1, p.2, [], none)
  else Option.casesOn I.gpr.opAddrScr?
    (Option.casesOn I.gpr.opScr?
      ((I.gpr.op code pas dsts vh).map fun p => (p.1, p.2, [], none))
      fun fn => (fn st1.scrConsts code pas dsts vh).map fun p => (p.1, p.2.1, p.2.2, none))
    fun fn => fn st1.scrConsts st1.scrAddr code pas dsts vh

/-- Map a scalar `PDst` to its `RegLoc` (`gprZ` when `az = true`, rejecting `.vec`). -/
def carryDstRegLoc? {I : Isa} {t : Ty} (az : Bool) (d : PDst I.Reg I.VReg I.Cond t) :
    Option (RegLoc I.Reg I.VReg I.Cond) :=
  PDst.casesOn (motive := fun _ _ => Option (RegLoc I.Reg I.VReg I.Cond)) d
    (fun r => some (if az then .gprZ r else .gpr r)) (fun _ => none) (fun cc => some (.flag cc))

/-- Core helper for `tryCarryOpZ?` on a fixed `[.bits n, .bits n, .bool] → [.bits n, .bool]` op. -/
def carryOpZGo (I : Isa) (st1 : SymState I) (vh : VariantHint) (n : Nat)
    (code' : OpCode [.bits n, .bits n, .bool] [.bits n, .bool])
    (a b : Arg VNat (.bits n)) (cin : Arg VNat .bool)
    (d0 : PDst I.Reg I.VReg I.Cond (.bits n)) (d1 : PDst I.Reg I.VReg I.Cond .bool) :
    Option (List I.Directive × FlagMask × RegLoc I.Reg I.VReg I.Cond ×
      RegLoc I.Reg I.VReg I.Cond × Option I.Reg) :=
  I.gpr.opZ?.bind fun opZFn =>
    let pref := PDst.casesOn (motive := fun _ _ => List I.Cond) d1 (fun _ => []) (fun _ => [])
      fun cc => [cc]
    pickPArgsCode I st1 pref (sig₀ := [.bits n, .bits n, .bool]) code' 0
        ((a, b, cin, ()) : Tup (Arg VNat) [.bits n, .bits n, .bool])
        fun (pas : Tup (PArg I.Reg I.VReg I.Cond) [.bits n, .bits n, .bool]) =>
      let pa := pas.1; let pb := pas.2.1; let pcin := pas.2.2.1
      if !(tupArgVecs pas).isEmpty then none
      else
        let dsts' : Tup (PDst I.Reg I.VReg I.Cond) [.bits n, .bool] := (d0, d1, ())
        let allZ := I.gpr.zeroExtOpZ code' pas dsts'
        (carryDstRegLoc? allZ d0).bind fun rl0 =>
          (carryDstRegLoc? allZ d1).bind fun rl1 =>
            let zCin? : Option I.Reg := Arg.casesOn cin
              (fun xc => PArg.casesOn (motive := fun _ _ => Option I.Reg) pcin
                (fun rc =>
                  if holdsVarGprZ I st1.regs xc rc &&
                      !(pa.gprs.contains rc) && !(pb.gprs.contains rc) then some rc else none)
                (fun _ => none) (fun _ => none) (fun _ => none))
              (fun _ => none)
            let isZ : I.Reg → Bool := Option.casesOn zCin? (fun _ => false) fun rc => (· == rc)
            let z32? : Option I.Reg := PDst.casesOn (motive := fun _ _ => Option I.Reg) d0
              (fun r => if allZ && Nat.beq n 32 then some r else none)
              (fun _ => none) (fun _ => none)
            (opZFn isZ code' pas dsts' vh).map fun p => (p.1, p.2, rl0, rl1, z32?)

/-- Lower `addc n` / `subb n` via `I.gpr.opZ?` using `.gprZ` carry-in when available, returning
`(code, clob, rl0, rl1, z32Reg?)` where `rl0`/`rl1` are `.gprZ` when `I.gpr.zeroExtOpZ` holds. -/
def tryCarryOpZ? (I : Isa) (st1 : SymState I) (vh : VariantHint)
    {sig ts : List Ty} (code : OpCode sig ts) (args : Tup (Arg VNat) sig)
    (dsts : Tup (PDst I.Reg I.VReg I.Cond) ts) :
    Option (List I.Directive × FlagMask × RegLoc I.Reg I.VReg I.Cond ×
      RegLoc I.Reg I.VReg I.Cond × Option I.Reg) :=
  let R0 := Option (List I.Directive × FlagMask × RegLoc I.Reg I.VReg I.Cond ×
    RegLoc I.Reg I.VReg I.Cond × Option I.Reg)
  let onAddc (n : Nat) (pa : Tup (Arg VNat) [.bits n, .bits n, .bool])
      (pd : Tup (PDst I.Reg I.VReg I.Cond) [.bits n, .bool]) : R0 :=
    carryOpZGo I st1 vh n (.addc n) pa.1 pa.2.1 pa.2.2.1 pd.1 pd.2.1
  let onSubb (n : Nat) (pa : Tup (Arg VNat) [.bits n, .bits n, .bool])
      (pd : Tup (PDst I.Reg I.VReg I.Cond) [.bits n, .bool]) : R0 :=
    carryOpZGo I st1 vh n (.subb n) pa.1 pa.2.1 pa.2.2.1 pd.1 pd.2.1
  let R := R0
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
  let fi (f : Fmt) (n : Nat) : Tup A [.float f] → Tup D [.bits n] → R := fun _ _ => none
  let if_ (n : Nat) (f : Fmt) : Tup A [.bits n] → Tup D [.float f] → R := fun _ _ => none
  let s2 : Tup A [v4i32, v4i32] → Tup D [v4i32] → R := fun _ _ => none
  @OpCode.casesOn (fun sig ts _ => Tup A sig → Tup D ts → R) _ _ code u1 u2 u2 u2 u1 u2 u2 u2 u1
    (fun _ _ _ _ => none) u2 u2 u2 u2 u2 f3 f3 u1 b1 b1 b1 b1 b1 (fun _ _ _ _ _ _ => none)
    (fun _ _ _ => none) (fun _ _ _ _ _ => none) z2 z2 z2 (fun _ _ _ => none) onAddc onSubb w2 w2 b2
    b2 b2 b2 b2 b2 b2 b2 (fun _ _ _ _ => none) (fun _ _ _ _ => none) (fun _ _ _ _ _ => none)
    (fun _ _ _ _ => none) u2 tb2 tb2 (fun _ _ => none) s2 s2 (fun _ _ _ _ => none)
    (fun _ _ _ => none) (fun _ _ _ _ => none) (fun _ _ _ _ _ => none) (fun _ _ _ _ _ => none) tb2
    (fun _ _ _ _ => none) u2 u2 u2 u2 (fun _ _ _ => none) u1 u1 u1 (fun _ _ _ _ _ _ => none) fi fi
    if_ if_ (fun _ _ _ _ => none) (fun _ _ _ _ => none) (fun _ _ _ => none) u1 args dsts

/-- Fuse `.trunc m n` of an elided `.load (.bits m)` (`memDefs`) into a narrow `.bits n` load. -/
def tryLoadTrunc (I : Isa) (st : SymState I) (vh : VariantHint) {sig ts : List Ty}
    (code : OpCode sig ts) (args : Tup (Arg VNat) sig)
    (dsts : Tup (PDst I.Reg I.VReg I.Cond) ts) :
    Option (List I.Directive × FlagMask × Bool × Bool × List (I.Reg × BitVec 64) ×
      Option (ScrAddr I.Reg)) :=
  let R0 := Option (List I.Directive × FlagMask × Bool × Bool × List (I.Reg × BitVec 64) ×
    Option (ScrAddr I.Reg))
  let onTrunc (m n : Nat) (pa : Tup (Arg VNat) [.bits m])
      (pd : Tup (PDst I.Reg I.VReg I.Cond) [.bits n]) : R0 :=
    Arg.casesOn pa.1 (fun x => PDst.casesOn (motive := fun _ _ => R0) pd.1
      (fun rd =>
        if !((Nat.beq m 16 || Nat.beq m 32 || Nat.beq m 64) &&
            (Nat.beq n 8 || Nat.beq n 16 || Nat.beq n 32) &&
            Nat.blt n m && isGprTy I (.bits n)) then none
        else Option.casesOn (st.memDefs.find? x) none fun p =>
          Ty.casesOn p.1 none (fun m' =>
            if Nat.beq m' m then
              (lowerLoadAddrScr I st vh (.bits n) rd p.2).map fun q =>
                let isZ32 := Nat.beq n 32 && I.gpr.zeroUpper32Load
                (q.1, q.2.1, I.gpr.zeroExtLoad || isZ32, isZ32, q.2.2.1, q.2.2.2)
            else none) (fun _ => none) (fun _ _ => none))
      (fun _ => none) (fun _ => none)) (fun _ => none)
  let R := R0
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
    (fun _ _ _ _ => none) u2 u2 u2 u2 u2 f3 f3 u1 b1 b1 b1 b1 b1 (fun _ _ _ _ _ _ => none)
    (fun _ _ _ => none) (fun _ _ _ _ _ => none) z2 z2 onTrunc (fun _ _ _ => none) c2 c2 w2 w2 b2 b2
    b2 b2 b2 b2 b2 b2 (fun _ _ _ _ => none) (fun _ _ _ _ => none) (fun _ _ _ _ _ => none)
    (fun _ _ _ _ => none) u2 tb2 tb2 (fun _ _ => none) s2 s2 (fun _ _ _ _ => none)
    (fun _ _ _ => none) (fun _ _ _ _ => none) (fun _ _ _ _ _ => none) (fun _ _ _ _ _ => none) tb2
    (fun _ _ _ _ => none) u2 u2 u2 u2 (fun _ _ _ => none) u1 u1 u1 (fun _ _ _ _ _ _ => none) fi fi
    if_ if_ (fun _ _ _ _ => none) (fun _ _ _ _ => none) (fun _ _ _ => none) u1 args dsts

/-- Lower dead-low `umulw`/`smulw` via `I.gpr.mulHi?`, targeting `h.dest.find? (nv + 1)`. -/
def tryMulHi (I : Isa) (h : I.Hints) (st1 : SymState I) (nv : Nat)
    {sig ts : List Ty} (code : OpCode sig ts) (args : Tup (Arg VNat) sig) :
    Option (List I.Directive × FlagMask × I.Reg) :=
  Option.casesOn I.gpr.mulHi? none fun fn =>
    let go (signed : Bool) (n : Nat) (pa : Tup (Arg VNat) [.bits n, .bits n]) :
        Option (List I.Directive × FlagMask × I.Reg) :=
      Option.casesOn (h.dest.find? (nv + 1)) none fun loc =>
        Loc.casesOn loc (fun dhi =>
          if isAllocGpr I h.saved dhi && isGprTy I (.bits n) then
            tryArg I st1 [] (.bits n) pa.1 fun pa0 =>
              tryArg I st1 [] (.bits n) pa.2.1 fun pb0 =>
                (fn signed n pa0 pb0 dhi).map fun p => (p.1, p.2, dhi)
          else none) (fun _ => none) (fun _ => none) (fun _ _ => none)
    let R := Option (List I.Directive × FlagMask × I.Reg)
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
    @OpCode.casesOn (fun sig _ _ => Tup (Arg VNat) sig → R) _ _ code u1 u2 u2 u2 u1 u2 u2 u2 u1
      (fun _ _ _ => none) u2 u2 u2 u2 u2 f3 f3 u1 b1 b1 b1 b1 b1 (fun _ _ _ _ _ => none)
      (fun _ _ => none) (fun _ _ _ _ => none) z2 z2 z2 (fun _ _ => none) c2 c2 (go false) (go true)
      b2 b2 b2 b2 b2 b2 b2 b2 (fun _ _ _ => none) (fun _ _ _ => none) (fun _ _ _ _ => none)
      (fun _ _ _ => none) u2 tb2 tb2 (fun _ => none) s2 s2 (fun _ _ _ => none) u1
      (fun _ _ _ => none) (fun _ _ _ _ => none) (fun _ _ _ _ => none) tb2 (fun _ _ _ => none) u2 u2
      u2 u2 (fun _ _ => none) u1 u1 u1 (fun _ _ _ _ _ => none) fi fi if_ if_ (fun _ _ _ => none)
      (fun _ _ _ => none) (fun _ _ => none) u1 args

def truncArgBits {n : Nat} (m : Nat) (a : Arg VNat (.bits n)) : Arg VNat (.bits m) :=
  Arg.casesOn a (fun y => .var y) fun c => .imm (c.truncate m)

/-- Canonical zero-extension flag check for widened/extended compares. -/
def zeroExtCmpEff (I : Isa) (co : CmpOp) (w : Nat)
    (pa pb : PArg I.Reg I.VReg I.Cond (.bits w)) (pd : PDst I.Reg I.VReg I.Cond .bool) : Bool :=
  I.gpr.zeroExtOp (.cmp co (.bits w) .bool rfl) (pa, pb, ()) (pd, ()) &&
    (I.gpr.opScr?.isSome || (I.gpr.cmpFlagsOut? co w pa pb pd).isNone)

/-- Exact zero-extension predicate matching `Rega.zeroExtOpEff` for scalar ops. -/
def zeroExtOpEff (I : Isa) {sig rs : List Ty} (code : OpCode sig rs)
    (pas : Tup (PArg I.Reg I.VReg I.Cond) sig) (dsts : Tup (PDst I.Reg I.VReg I.Cond) rs) : Bool :=
  let onCmp (co : CmpOp) (t m : Ty) (_ : m = t.mask) :
      Tup (PArg I.Reg I.VReg I.Cond) [t, t] → Tup (PDst I.Reg I.VReg I.Cond) [m] → Bool :=
    Ty.casesOn (motive := fun m => Tup (PArg I.Reg I.VReg I.Cond) [t, t] →
        Tup (PDst I.Reg I.VReg I.Cond) [m] → Bool) m
      (Ty.casesOn (motive := fun t => Tup (PArg I.Reg I.VReg I.Cond) [t, t] →
          Tup (PDst I.Reg I.VReg I.Cond) [.bool] → Bool) t
        (fun _ _ => true)
        (fun w ps ds => I.gpr.opScr?.isSome || (I.gpr.cmpFlagsOut? co w ps.1 ps.2.1 ds.1).isNone)
        (fun _ _ _ => true) (fun _ _ _ _ => true))
      (fun _ _ _ => true) (fun _ _ _ => true) (fun _ _ _ _ => true)
  let outOk : Bool :=
    List.casesOn (motive := fun rs => OpCode sig rs → Tup (PDst I.Reg I.VReg I.Cond) rs → Bool) rs
      (fun _ _ => true)
      (fun t ts => List.casesOn
        (motive := fun ts => OpCode sig (t :: ts) → Tup (PDst I.Reg I.VReg I.Cond) (t :: ts) → Bool)
        ts
        (Ty.casesOn (motive :=
          fun t => OpCode sig [t] → Tup (PDst I.Reg I.VReg I.Cond) [t] → Bool) t
          (fun c ds =>
            let cmpOk : Bool :=
              let R := Bool
              let A := PArg I.Reg I.VReg I.Cond
              let D := PDst I.Reg I.VReg I.Cond
              let u1 (t : Ty) : Tup A [t] → Tup D [t] → R := fun _ _ => true
              let u2 (t : Ty) : Tup A [t, t] → Tup D [t] → R := fun _ _ => true
              let b1 (n : Nat) : Tup A [.bits n] → Tup D [.bits n] → R := fun _ _ => true
              let b2 (n : Nat) : Tup A [.bits n, .bits n] → Tup D [.bits n] → R := fun _ _ => true
              let w2 (n : Nat) : Tup A [.bits n, .bits n] → Tup D [.bits n, .bits n] → R :=
                fun _ _ => true
              let z2 (m n : Nat) : Tup A [.bits m] → Tup D [.bits n] → R := fun _ _ => true
              let tb2 (t : Ty) (_ : BitVec 8) : Tup A [t, t] → Tup D [t] → R := fun _ _ => true
              let f3 (n : Nat) : Tup A [.bits n, .bits n, .bits n] → Tup D [.bits n] → R :=
                fun _ _ => true
              let c2 (n : Nat) : Tup A [.bits n, .bits n, .bool] → Tup D [.bits n, .bool] → R :=
                fun _ _ => true
              let fi (f : Fmt) (n : Nat) : Tup A [.float f] → Tup D [.bits n] → R := fun _ _ => true
              let if_ (n : Nat) (f : Fmt) : Tup A [.bits n] → Tup D [.float f] → R :=
                fun _ _ => true
              let s2 : Tup A [v4i32, v4i32] → Tup D [v4i32] → R := fun _ _ => true
              @OpCode.casesOn (fun sig ts _ => Tup A sig → Tup D ts → R) _ _ c u1 u2 u2 u2 u1 u2 u2
                u2 u1 (fun _ _ _ _ => true) u2 u2 u2 u2 u2 f3 f3 u1 b1 b1 b1 b1 b1 onCmp
                (fun _ _ _ => true) (fun _ _ _ _ _ => true) z2 z2 z2 (fun _ _ _ => true) c2 c2 w2
                w2 b2 b2 b2 b2 b2 b2 b2 b2 (fun _ _ _ _ => true) (fun _ _ _ _ => true)
                (fun _ _ _ _ _ => true) (fun _ _ _ _ => true) u2 tb2 tb2 (fun _ _ => true) s2 s2
                (fun _ _ _ _ => true) (fun _ _ _ => true) (fun _ _ _ _ => true)
                (fun _ _ _ _ _ => true) (fun _ _ _ _ _ => true) tb2 (fun _ _ _ _ => true) u2 u2 u2
                u2 (fun _ _ _ => true) u1 u1 u1 (fun _ _ _ _ _ _ => true) fi fi if_ if_
                (fun _ _ _ _ => true) (fun _ _ _ _ => true) (fun _ _ _ => true) u1 pas ds
            cmpOk && PDst.casesOn (motive := fun _ _ => Bool) ds.1
              (fun _ => (I.gpr.boolFlagOut? c pas ds.1).isNone) (fun _ => true) (fun _ => true))
          (fun w c ds => !Nat.ble w 64 || (I.gpr.aluZeroOut? w c ds.1).isNone)
          (fun _ _ _ => true) (fun _ _ _ _ => true))
        (fun _ _ _ _ => true))
      code dsts
  I.gpr.zeroExtOp code pas dsts && outOk

/-- Range guard ensuring `sub x c1` at 32 bits agrees with `m`-bit compare against `c2`. -/
def widenSubZextOk (co : CmpOp) (m : Nat) (c1 : BitVec 64) (c2 : BitVec m) : Bool :=
  let lim := 1 <<< m
  let s := (c1.setWidth m).toNat + c2.toNat
  if co == .ult || co == .uge then Nat.ble s lim
  else Nat.blt s lim

/-- Lower a `< 32`-bit compare involving a `sub x c1` of a `.gprZ` input at 32 bits. -/
def widenSubZextPair (I : Isa) (st : SymState I) (co : CmpOp) (m : Nat)
    (a b : Arg VNat (.bits m)) :
    Option (PArg I.Reg I.VReg I.Cond (.bits 32) × PArg I.Reg I.VReg I.Cond (.bits 32)) :=
  Arg.casesOn a
    (fun y => Arg.casesOn b (fun _ => none) fun c2 =>
      Option.casesOn (st.subZext.find? y) none fun p =>
        if Nat.beq p.1 m && widenSubZextOk co m p.2 c2 then
          tryGpr I st.regs (.var y) fun ry => some (.gpr ry, .imm (c2.setWidth 32))
        else none)
    (fun c2 => Arg.casesOn b (fun y =>
      Option.casesOn (st.subZext.find? y) none fun p =>
        if Nat.beq p.1 m && widenSubZextOk co.swap m p.2 c2 then
          tryGpr I st.regs (.var y) fun ry => some (.imm (c2.setWidth 32), .gpr ry)
        else none) (fun _ => none))

/-- Record `(m, c)` when `sub (.bits m) (.var x) (.imm c)` lowers from canonical `.gprZ` `x`. -/
def subGprZFact? (I : Isa) (st : SymState I) (vh : VariantHint) {sig ts : List Ty}
    (code : OpCode sig ts) (args : Tup (Arg VNat) sig)
    (dsts : Tup (PDst I.Reg I.VReg I.Cond) ts) : Option (Nat × BitVec 64) :=
  if !I.gpr.widenZextCmp then none
  else
    let onSub (t : Ty) : Tup (Arg VNat) [t, t] → Tup (PDst I.Reg I.VReg I.Cond) [t] →
        Option (Nat × BitVec 64) :=
      Ty.casesOn (motive := fun t => Tup (Arg VNat) [t, t] → Tup (PDst I.Reg I.VReg I.Cond) [t] →
          Option (Nat × BitVec 64)) t
        (fun _ _ => none)
        (fun m pa pd => Arg.casesOn pa.1 (fun x => Arg.casesOn pa.2.1 (fun _ => none) fun c =>
          PDst.casesOn (motive := fun _ _ => Option (Nat × BitVec 64)) pd.1 (fun rd =>
            if (Nat.beq m 8 || Nat.beq m 16) && Nat.blt c.toNat 4096 &&
                !I.gpr.prefersRegImm (.sub (.bits m)) 1 m (c.setWidth 64) then
              Option.casesOn (tryGpr I st.regs (.var x) some) none fun rx =>
                if holdsVarGprZ I st.regs x rx &&
                    (I.gpr.aluZeroOut? m (.sub (.bits m)) (.gpr rd)).isNone &&
                    (lowerOpAddrScr I st vh (.sub (.bits m)) (.gpr rx, .imm c, ())
                      (.gpr rd, ())).isSome &&
                    !zeroExtOpEff I (.sub (.bits m)) (.gpr rx, .imm c, ()) (.gpr rd, ()) then
                  some (m, c.setWidth 64)
                else none
            else none) (fun _ => none) (fun _ => none)) (fun _ => none))
        (fun _ _ _ => none) (fun _ _ _ _ => none)
    let R := Option (Nat × BitVec 64)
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
    @OpCode.casesOn (fun sig ts _ => Tup A sig → Tup D ts → R) _ _ code u1 u2 onSub u2 u1 u2 u2 u2
      u1 (fun _ _ _ _ => none) u2 u2 u2 u2 u2 f3 f3 u1 b1 b1 b1 b1 b1 (fun _ _ _ _ _ _ => none)
      (fun _ _ _ => none) (fun _ _ _ _ _ => none) z2 z2 z2 (fun _ _ _ => none) c2 c2 w2 w2 b2 b2 b2
      b2 b2 b2 b2 b2 (fun _ _ _ _ => none) (fun _ _ _ _ => none) (fun _ _ _ _ _ => none)
      (fun _ _ _ _ => none) u2 tb2 tb2 (fun _ _ => none) s2 s2 (fun _ _ _ _ => none)
      (fun _ _ _ => none) (fun _ _ _ _ => none) (fun _ _ _ _ _ => none) (fun _ _ _ _ _ => none) tb2
      (fun _ _ _ _ => none) u2 u2 u2 u2 (fun _ _ _ => none) u1 u1 u1 (fun _ _ _ _ _ _ => none) fi
      fi if_ if_ (fun _ _ _ _ => none) (fun _ _ _ _ => none) (fun _ _ _ => none) u1 args dsts

def tryTestMemVar (I : Isa) (st : SymState I) (neg : Bool) (n x : Nat)
    (other : Arg VNat (.bits n)) (pd : PDst I.Reg I.VReg I.Cond .bool) :
    Option (List I.Directive × FlagMask) :=
  let direct := Option.casesOn (st.memDefs.find? x) none fun p =>
    Ty.casesOn p.1 none (fun m =>
      if Nat.beq m n then
        tryArg I st [] (.bits n) other fun pb =>
          tryAddr I st .default p.2 (fun aa => I.gpr.testMem n neg aa pb pd) <|>
          (I.gpr.testMemZextIdx?.bind fun fn =>
            tryAddrZext I st p.2 (fun rb ri sc d => fn n neg rb ri sc d pb pd))
      else none) (fun _ => none) (fun _ _ => none)
  let onZ (m n' u : Nat) : Option (List I.Directive × FlagMask) :=
    if Nat.beq n' n && Nat.blt 0 m && Nat.blt m n then
      Option.casesOn (st.memDefs.find? u) none fun p =>
        Ty.casesOn p.1 none (fun m' =>
          if Nat.beq m' m then
            tryArg I st [] (.bits m) (truncArgBits m other) fun pb =>
              tryAddr I st .default p.2 (fun aa => I.gpr.testMem m neg aa pb pd) <|>
              (I.gpr.testMemZextIdx?.bind fun fn =>
                tryAddrZext I st p.2 (fun rb ri sc d => fn m neg rb ri sc d pb pd))
          else none) (fun _ => none) (fun _ _ => none)
    else none
  let onS (m n' u : Nat) : Option (List I.Directive × FlagMask) :=
    if Nat.beq n' n && Nat.blt 0 m && Nat.blt m n then
      Arg.casesOn other (fun _ => none) fun c =>
        if (c.truncate m).zeroExtend n == c then
          Option.casesOn (st.memDefs.find? u) none fun p =>
            Ty.casesOn p.1 none (fun m' =>
              if Nat.beq m' m then
                let pb : PArg I.Reg I.VReg I.Cond (.bits m) := .imm (c.truncate m)
                tryAddr I st .default p.2 (fun aa => I.gpr.testMem m neg aa pb pd) <|>
                (I.gpr.testMemZextIdx?.bind fun fn =>
                  tryAddrZext I st p.2 (fun rb ri sc d => fn m neg rb ri sc d pb pd))
              else none) (fun _ => none) (fun _ _ => none)
        else none
    else none
  direct <|> Option.casesOn (st.defs.find? x) none fun df =>
    let n3 : Nat → Nat → Nat → Option (List I.Directive × FlagMask) := fun _ _ _ => none
    let nb : Nat → Nat → BitVec 64 → Option (List I.Directive × FlagMask) := fun _ _ _ => none
    DefFact.casesOn (motive := fun _ => Option (List I.Directive × FlagMask)) df (fun _ _ => none)
      nb (fun _ _ _ _ => none) (fun _ => none) n3 nb (fun _ _ _ _ => none) (fun _ _ _ _ => none)
      onS onZ n3 (fun _ _ _ => none) (fun _ _ _ _ => none) n3 (fun _ _ _ _ => none)
      (fun _ _ => none) n3 nb (fun _ _ => none) (fun _ _ => none) (fun _ _ _ _ _ => none)

def tryTestGprZext (I : Isa) (st : SymState I) (neg : Bool) (n x : Nat)
    (other : Arg VNat (.bits n)) (pd : PDst I.Reg I.VReg I.Cond .bool) :
    Option (List I.Directive × FlagMask) :=
  Option.casesOn (st.defs.find? x) none fun df =>
    let onZ (m n' u : Nat) :=
      if Nat.beq n' n && Nat.blt 0 m && Nat.blt m n && I.supportsTestMem (.bits m) then
        tryArg I st [] (.bits m) (.var u) fun pa =>
          tryArg I st [] (.bits m) (truncArgBits m other) fun pb => I.gpr.testOp m neg pa pb pd
      else none
    let onS (m n' u : Nat) :=
      if Nat.beq n' n && Nat.blt 0 m && Nat.blt m n && I.supportsTestMem (.bits m) then
        Arg.casesOn other (fun _ => none) fun c =>
          if (c.truncate m).zeroExtend n == c then
            tryArg I st [] (.bits m) (.var u) fun pa =>
              I.gpr.testOp m neg pa (.imm (c.truncate m)) pd
          else none
      else none
    let n3 : Nat → Nat → Nat → Option (List I.Directive × FlagMask) := fun _ _ _ => none
    let nb : Nat → Nat → BitVec 64 → Option (List I.Directive × FlagMask) := fun _ _ _ => none
    DefFact.casesOn (motive := fun _ => Option (List I.Directive × FlagMask)) df (fun _ _ => none)
      nb (fun _ _ _ _ => none) (fun _ => none) n3 nb (fun _ _ _ _ => none) (fun _ _ _ _ => none)
      onS onZ n3 (fun _ _ _ => none) (fun _ _ _ _ => none) n3 (fun _ _ _ _ => none)
      (fun _ _ => none) n3 nb (fun _ _ => none) (fun _ _ => none) (fun _ _ _ _ _ => none)

def extCmpMemRes (I : Isa) (co : CmpOp) (pd : PDst I.Reg I.VReg I.Cond .bool)
    (d : List I.Directive) (cl : FlagMask) : List I.Directive × FlagMask × Option I.Cond :=
  let ex := PDst.casesOn (motive := fun _ _ => Option I.Cond) pd
    (fun _ => (I.gpr.cmpMemFlagsOut? co pd).bind fun lf =>
      I.gpr.condOfCmp? (if lf then co else co.swap))
    (fun _ => none) (fun _ => none)
  (d, cl, ex)

/-- Scratch-constant + scratch-address aware `tryCmpMemVar` (`cmpMem*AddrScr?` with fallback). -/
def tryCmpMemVarAddrScr (I : Isa) (st : SymState I) (co : CmpOp) (n x : Nat)
    (other : Arg VNat (.bits n)) (pd : PDst I.Reg I.VReg I.Cond .bool) :
    Option (List I.Directive × FlagMask × List (I.Reg × BitVec 64) × Option (ScrAddr I.Reg)) :=
  match st.memDefs.find? x with
  | some (.bits m, addr) =>
    if Nat.beq m n then
      tryArg I st [] (.bits n) other fun pb =>
        (I.gpr.cmpMemAddrScr?.bind fun fn =>
          tryAddr I st .default addr (fun aa => fn st.scrConsts st.scrAddr co n aa pb pd)) <|>
        (I.gpr.cmpMemZextIdxAddrScr?.bind fun fn =>
          tryAddrZext I st addr (fun rb ri sc d =>
            fn st.scrConsts st.scrAddr co n rb ri sc d pb pd)) <|>
        ((tryAddr I st .default addr (fun aa => I.gpr.cmpMem co n aa pb pd) <|>
          tryAddrZext I st addr (fun rb ri sc d =>
            I.gpr.cmpMemZextIdx co n rb ri sc d pb pd)).map fun (c, cl) => (c, cl, [], none))
    else none
  | _ => none

/-- Fused `sext m n` of an elided `load (.bits m)` (`memDefs`) into one sign-extending load,
preserving scratch constants/address when `loadSext*AddrScr?` is provided. -/
def tryLoadSext (I : Isa) (st : SymState I) (vh : VariantHint) {sig ts : List Ty}
    (code : OpCode sig ts) (args : Tup (Arg VNat) sig) (dsts : Tup (PDst I.Reg I.VReg I.Cond) ts) :
    Option (List I.Directive × FlagMask × List (I.Reg × BitVec 64) × Option (ScrAddr I.Reg)) :=
  let R0 := Option (List I.Directive × FlagMask × List (I.Reg × BitVec 64) × Option (ScrAddr I.Reg))
  let onSext (m n : Nat) (pa : Tup (Arg VNat) [.bits m])
      (pd : Tup (PDst I.Reg I.VReg I.Cond) [.bits n]) : R0 :=
    Arg.casesOn pa.1 (fun x => PDst.casesOn (motive := fun _ _ => R0) pd.1 (fun rd =>
      match st.memDefs.find? x with
      | some (.bits m', addr) =>
        if Nat.beq m' m && Nat.ble m n && Nat.ble n 64 then
          (I.gpr.loadSextAddrScr?.bind fun fn =>
            tryAddr I st vh addr (fn st.scrConsts st.scrAddr m n rd)) <|>
          (I.gpr.loadSextZextIdxAddrScr?.bind fun fn =>
            tryAddrZext I st addr (fn st.scrConsts st.scrAddr m n rd)) <|>
          ((tryAddr I st vh addr (I.gpr.loadSext m n rd) <|>
            tryAddrZext I st addr (I.gpr.loadSextZextIdx m n rd)).map fun (c, cl) =>
              (c, cl, [], none))
        else none
      | _ => none)
      (fun _ => none) (fun _ => none)) (fun _ => none)
  let R := R0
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
    (fun _ _ _ _ => none) u2 u2 u2 u2 u2 f3 f3 u1 b1 b1 b1 b1 b1 (fun _ _ _ _ _ _ => none)
    (fun _ _ _ => none) (fun _ _ _ _ _ => none) z2 onSext z2 (fun _ _ _ => none) c2 c2 w2 w2 b2 b2
    b2 b2 b2 b2 b2 b2 (fun _ _ _ _ => none) (fun _ _ _ _ => none) (fun _ _ _ _ _ => none)
    (fun _ _ _ _ => none) u2 tb2 tb2 (fun _ _ => none) s2 s2 (fun _ _ _ _ => none)
    (fun _ _ _ => none) (fun _ _ _ _ => none) (fun _ _ _ _ _ => none) (fun _ _ _ _ _ => none) tb2
    (fun _ _ _ _ => none) u2 u2 u2 u2 (fun _ _ _ => none) u1 u1 u1 (fun _ _ _ _ _ _ => none) fi fi
    if_ if_ (fun _ _ _ _ => none) (fun _ _ _ _ => none) (fun _ _ _ => none) u1 args dsts

def isStdBitWidth (n : Nat) : Bool :=
  Nat.beq n 8 || Nat.beq n 16 || Nat.beq n 32 || Nat.beq n 64

/-- Try lowering `code` with one elided heap-load operand via `I.gpr.aluMem`. -/
@[noinline]
def tryAluMemSide (I : Isa) (st : SymState I) (allowLhs : Bool) (n : Nat)
    (code : OpCode [.bits n, .bits n] [.bits n]) (a b : Arg VNat (.bits n)) (rd : I.Reg) :
    Option (List I.Directive × FlagMask × Bool) :=
  if !isStdBitWidth n then none
  else
    let trySide (memRhs : Bool) (x : Nat) (other : Arg VNat (.bits n)) :=
      match st.memDefs.find? x with
      | some (.bits m, addr) =>
        if Nat.beq m n then
          tryAddr I st .default addr fun aa =>
            tryArg I st [] (.bits n) other fun pb => I.gpr.aluMem n code memRhs aa pb rd
        else none
      | _ => none
    let res :=
      (if allowLhs then Arg.casesOn a (fun x => trySide false x b) (fun _ => none) else none) <|>
      Arg.casesOn b (fun y => trySide true y a) (fun _ => none)
    res.map fun p => (p.1, p.2, Nat.beq n 32 && I.gpr.zeroUpper32AluMem)

/-- Lower binary arithmetic/logic `op` with one elided heap-load operand via `I.gpr.aluMem`. -/
def tryAluMemVar (I : Isa) (st : SymState I) {sig ts : List Ty}
    (code : OpCode sig ts) (args : Tup (Arg VNat) sig)
    (dsts : Tup (PDst I.Reg I.VReg I.Cond) ts) :
    Option (List I.Directive × FlagMask × Bool) :=
  let R0 := Option (List I.Directive × FlagMask × Bool)
  let onBin (allowLhs : Bool) (mk : (n : Nat) → OpCode [.bits n, .bits n] [.bits n]) (t : Ty) :
      Tup (Arg VNat) [t, t] → Tup (PDst I.Reg I.VReg I.Cond) [t] → R0 :=
    Ty.casesOn (motive :=
      fun t => Tup (Arg VNat) [t, t] → Tup (PDst I.Reg I.VReg I.Cond) [t] → R0) t
      (fun _ _ => none)
      (fun n pa pd => PDst.casesOn (motive := fun _ _ => R0) pd.1
        (fun rd => tryAluMemSide I st allowLhs n (mk n) pa.1 pa.2.1 rd)
        (fun _ => none) (fun _ => none))
      (fun _ _ _ => none) (fun _ _ _ _ => none)
  let R := R0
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
  @OpCode.casesOn (fun sig ts _ => Tup A sig → Tup D ts → R) _ _ code u1
    (onBin true (fun n => .add (.bits n))) (onBin false (fun n => .sub (.bits n)))
    (onBin true (fun n => .mul (.bits n))) u1 (onBin true (fun n => .and (.bits n)))
    (onBin true (fun n => .or (.bits n))) (onBin true (fun n => .xor (.bits n))) u1
    (fun _ _ _ _ => none) u2 u2 u2 u2 u2 f3 f3 u1 b1 b1 b1 b1 b1 (fun _ _ _ _ _ _ => none)
    (fun _ _ _ => none) (fun _ _ _ _ _ => none) z2 z2 z2 (fun _ _ _ => none) c2 c2 w2 w2 b2 b2 b2
    b2 b2 b2 b2 b2 (fun _ _ _ _ => none) (fun _ _ _ _ => none) (fun _ _ _ _ _ => none)
    (fun _ _ _ _ => none) u2 tb2 tb2 (fun _ _ => none) s2 s2 (fun _ _ _ _ => none)
    (fun _ _ _ => none) (fun _ _ _ _ => none) (fun _ _ _ _ _ => none) (fun _ _ _ _ _ => none) tb2
    (fun _ _ _ _ => none) u2 u2 u2 u2 (fun _ _ _ => none) u1 u1 u1 (fun _ _ _ _ _ _ => none) fi fi
    if_ if_ (fun _ _ _ _ => none) (fun _ _ _ _ => none) (fun _ _ _ => none) u1 args dsts

end Rega
end LeanQbe.T
