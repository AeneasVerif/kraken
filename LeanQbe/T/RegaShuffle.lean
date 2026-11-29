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

@[expose] public section

namespace LeanQbe.T
namespace Rega

/-! ## Generic Kill Rule and Multi-Granule Slot Updates -/

def keepRegLoc (I : Isa) (gClob : List I.Reg) (vClob : List I.VReg) (fClob : FlagMask) :
    RegLoc I.Reg I.VReg I.Cond → Bool
  | .gpr r | .gprZ r => !(gClob.contains r)
  | .vec v => !(vClob.contains v)
  | .flag c => FlagMask.disjoint (I.gpr.condReads c) fClob

def killRegs (I : Isa) (gClob : List I.Reg) (vClob : List I.VReg) (fClob : FlagMask)
    (R : List (SymArg × RegLoc I.Reg I.VReg I.Cond)) :
    List (SymArg × RegLoc I.Reg I.VReg I.Cond) :=
  R.filter fun p => keepRegLoc I gClob vClob fClob p.2

def keepFlagCmp (I : Isa) (fClob : FlagMask) (eqNeOnly : Bool) : Bool :=
  (if eqNeOnly then [.eq, .ne]
   else [.eq, .ne, .ult, .ule, .ugt, .uge, .slt, .sle, .sgt, .sge]).all fun co =>
    match I.gpr.condOfCmp? co with
    | some cc => FlagMask.disjoint (I.gpr.condReads cc) fClob
    | none => true

def killFlags (I : Isa) (fClob : FlagMask) : Option FlagFact → Option FlagFact
  | some (.cmp w l r eqNe) => if keepFlagCmp I fClob eqNe then some (.cmp w l r eqNe) else none
  | none => none

/-! ## Checked Moves and `PreStep` -/

def gprEntries {I : Isa} (r : I.Reg)
    (R : List (SymArg × RegLoc I.Reg I.VReg I.Cond)) : List SymArg :=
  R.filterMap fun (sa, rl) =>
    match rl with | .gpr r' | .gprZ r' => if r' == r then some sa else none | _ => none

def gprTaggedEntries {I : Isa} (r : I.Reg)
    (R : List (SymArg × RegLoc I.Reg I.VReg I.Cond)) : List (SymArg × Bool) :=
  R.filterMap fun (sa, rl) =>
    match rl with
    | .gpr r' => if r' == r then some (sa, false) else none
    | .gprZ r' => if r' == r then some (sa, true) else none
    | _ => none

def vecEntries {I : Isa} (vw : Trie SlotWidth) (w : SlotWidth) (v : I.VReg)
    (R : List (SymArg × RegLoc I.Reg I.VReg I.Cond)) : List SymArg :=
  R.filterMap fun (sa, rl) =>
    match rl with
    | .vec v' =>
      if v' == v then
        match symArgWidth vw sa with
        | some wsa => if Nat.ble wsa.bits w.bits then some sa else none
        | none => none
      else none
    | _ => none

def flagEntries {I : Isa} (c : I.Cond)
    (R : List (SymArg × RegLoc I.Reg I.VReg I.Cond)) : List SymArg :=
  R.filterMap fun (sa, rl) =>
    match rl with | .flag c' => if c' == c then some sa else none | _ => none

def execMove (I : Isa) (nslots : Nat) (saved : List I.Reg) (mv : I.Move) (st : SymState I)
    (deadHint : Bool := false) : Option (List I.Directive × SymState I) :=
  match mv with
  | .mov d s =>
    if !isMoveGpr I saved d then none
    else if d == s then some (I.gpr.mov d s, st)
    else
      let zExt := if st.zeroExt32.contains s then d :: killZeroExt [d] st.zeroExt32
                  else killZeroExt [d] st.zeroExt32
      some (I.gpr.mov d s,
        { st with
          regs := (gprTaggedEntries s st.regs).map (fun (sa, z) =>
                    (sa, if z then RegLoc.gprZ d else .gpr d)) ++
                  killRegs I [d] [] FlagMask.none st.regs
          zeroExt32 := zExt
          scrConsts := moveKeepsScr I mv st.scrConsts
          scrAddr := moveKeepsScrAddr I mv st.scrAddr })
  | .movi d c =>
    if !isMoveGpr I saved d then none
    else
      let clob := d :: I.frame.scratch
      let zExt := if (c.setWidth 32).setWidth 64 == c then d :: killZeroExt clob st.zeroExt32
                  else killZeroExt clob st.zeroExt32
      let (code, fClob) := execMovi I st deadHint d c
      some (code,
        { st with
          regs := (.immBits 64 c, .gpr d) :: killRegs I clob [] fClob st.regs
          zeroExt32 := zExt
          flags := if fClob == FlagMask.none then st.flags else killFlags I fClob st.flags
          scrConsts := []
          scrAddr := none })
  | .ld d i =>
    if !(isAllocGpr I saved d && Nat.ble (i + 1) nslots) then none
    else
      let copied := match st.slots.find? i with
        | some (.gpr sas) => sas.map (·, RegLoc.gpr d)
        | some (.gprZ sas) => sas.map fun (sa, z) => (sa, if z then .gprZ d else .gpr d)
        | _ => []
      some (I.frame.slotLd d i,
        { st with
          regs := copied ++ killRegs I (d :: I.frame.scratch) [] FlagMask.none st.regs
          zeroExt32 := killZeroExt (d :: I.frame.scratch) st.zeroExt32
          scrConsts := []
          scrAddr := none })
  | .st i s =>
    if !(!(I.frame.scratch.contains s) && Nat.ble (i + 1) nslots) then none
    else some (I.frame.slotSt i s,
      { st with
        regs := killRegs I I.frame.scratch [] FlagMask.none st.regs
        slots := (clearSlotRange i 1 st.slots).insert i (.gprZ (gprTaggedEntries s st.regs))
        zeroExt32 := killZeroExt I.frame.scratch st.zeroExt32
        scrConsts := []
        scrAddr := none })
  | .setcc d c =>
    if !isAllocGpr I saved d then none
    else
      let rl := if I.gpr.zeroExtSetcc then RegLoc.gprZ d else .gpr d
      some (I.gpr.setcc d c,
        { st with
          regs := (flagEntries c st.regs).map (·, rl) ++
                  killRegs I (d :: I.frame.scratch) [] FlagMask.none st.regs
          zeroExt32 := killZeroExt (d :: I.frame.scratch) st.zeroExt32
          scrConsts := []
          scrAddr := none })
  | .vmov w d s =>
    if !isMoveVec I d then none
    else some (I.vec.vmov w d s,
      { st with regs := (vecEntries st.vecWidths w s st.regs).map (·, .vec d) ++
                        killRegs I [] [d] FlagMask.none st.regs })
  | .vmovi w d c =>
    if !isAllocVec I d then none
    else match I.vec.vmovi w d c with
      | none => none
      | some code => some (code,
          { st with
            regs := (.immVec w c, .vec d) ::
                    killRegs I I.frame.scratch (d :: I.vec.vecScratch) FlagMask.none st.regs
            zeroExt32 := killZeroExt I.frame.scratch st.zeroExt32
            scrConsts := []
            scrAddr := none })
  | .vld w d i =>
    if !(isAllocVec I d && Nat.ble (i + w.slots) nslots) then none
    else
      let copied := match st.slots.find? i with
        | some (.vec w' sas) => if slotWidthEq w' w then sas.map (·, .vec d) else [] | _ => []
      some (I.vec.vslotLd w d i,
        { st with
          regs := copied ++ killRegs I I.frame.scratch (d :: I.vec.vecScratch) FlagMask.none st.regs
          zeroExt32 := killZeroExt I.frame.scratch st.zeroExt32
          scrConsts := []
          scrAddr := none })
  | .vst w i s =>
    if !(!(I.vec.vecScratch.contains s) && Nat.ble (i + w.slots) nslots) then none
    else some (I.vec.vslotSt w i s,
      { st with
        regs := killRegs I I.frame.scratch I.vec.vecScratch FlagMask.none st.regs
        slots := (clearSlotRange i w.slots st.slots).insert i
          (.vec w (vecEntries st.vecWidths w s st.regs))
        zeroExt32 := killZeroExt I.frame.scratch st.zeroExt32
        scrConsts := []
        scrAddr := none })

def execMoves (I : Isa) (nslots : Nat) (saved : List I.Reg) :
    List I.Move → SymState I → (deadHint : Bool := false) → Option (List I.Directive × SymState I)
  | [], st, _ => some ([], st)
  | mv :: mvs, st, deadHint => (execMove I nslots saved mv st deadHint).bind fun (c1, st1) =>
      (execMoves I nslots saved mvs st1 deadHint).map fun (c2, st2) => (c1 ++ c2, st2)

def execClearFlags (I : Isa) (st : SymState I) : List I.Directive × SymState I :=
  (I.gpr.clearFlags, { st with
    regs := I.gpr.zeroFlags.map (.immBool false, .flag ·) ++
            killRegs I I.frame.scratch [] FlagMask.all st.regs
    zeroExt32 := killZeroExt I.frame.scratch st.zeroExt32
    flags := none
    scrConsts := []
    scrAddr := none })

def stepPre (I : Isa) (h : I.Hints) (ip : Nat) (st : SymState I) :
    Option (List I.Directive × SymState I) :=
  match h.pre.find? ip with
  | none => some ([], st)
  | some ps =>
    (execMoves I h.nslots h.saved ps.moves st (h.deadFlags.getD ip false)).map fun (mc, st1) =>
      if ps.clearFlags then let (cc, st2) := execClearFlags I st1; (mc ++ cc, st2) else (mc, st1)

/-! ## Target Presence Checking and Untrusted Parallel-Move Shuffle -/

def holdsLoc (I : Isa) (st : SymState I) (sa : SymArg) : I.Loc → Bool
  | .gpr r => st.regs.any fun (sa', rl) =>
    match rl with | .gpr r' | .gprZ r' => r' == r && symArgMatchesGpr sa' sa | _ => false
  | .vec v => st.regs.any fun (sa', rl) =>
    match rl with | .vec v' => v' == v && symArgEq sa' sa | _ => false
  | .flag c => st.regs.any fun (sa', rl) =>
    match rl with | .flag c' => c' == c && symArgEq sa' sa | _ => false
  | .slot i w =>
    match symArgWidth st.vecWidths sa with
    | some wsa =>
      Nat.ble wsa.bits w.bits &&
      match st.slots.find? i with
      | some (.vec w' sas) => slotWidthEq w' w && sas.any (symArgEq · sa)
      | _ => false
    | none =>
      slotWidthEq w .w64 &&
      match st.slots.find? i with
      | some (.gpr sas) => sas.any (symArgMatchesGpr · sa)
      | some (.gprZ sas) => sas.any fun (sa', _) => symArgMatchesGpr sa' sa
      | _ => false

def findVecFor (I : Isa) (noScr : Bool)
    (R : List (SymArg × RegLoc I.Reg I.VReg I.Cond)) (sa : SymArg) : Option I.VReg :=
  R.findSome? fun (sa', rl) =>
    match rl with
    | .vec v => if (!noScr || !(I.vec.vecScratch.contains v)) && symArgEq sa' sa
                then some v else none
    | _ => none

def findFlagFor (I : Isa) (R : List (SymArg × RegLoc I.Reg I.VReg I.Cond))
    (sa : SymArg) : Option I.Cond :=
  R.findSome? fun (sa', rl) =>
    match rl with | .flag c => if symArgEq sa' sa then some c else none | _ => none

def findSlotFor (nslots : Nat) (slots : Trie SlotEntry) (sa : SymArg) : Option (Nat × SlotWidth) :=
  let rec go (i : Nat) : Nat → Option (Nat × SlotWidth)
    | 0 => none
    | fuel + 1 =>
      match slots.find? i with
      | some (.gpr sas) =>
        if sas.any (symArgMatchesGpr · sa) then some (i, .w64) else go (i + 1) fuel
      | some (.gprZ sas) =>
        if sas.any fun (sa', _) => symArgMatchesGpr sa' sa then some (i, .w64) else go (i + 1) fuel
      | some (.vec w sas) => if sas.any (symArgEq · sa) then some (i, w) else go (i + 1) fuel
      | none => go (i + 1) fuel
  go 0 nslots

def findScalarSlotFor (nslots : Nat) (slots : Trie SlotEntry) (sa : SymArg) : Option Nat :=
  let rec go (i : Nat) : Nat → Option Nat
    | 0 => none
    | fuel + 1 =>
      match slots.find? i with
      | some (.gpr sas) =>
        if sas.any (symArgMatchesGpr · sa) then some i else go (i + 1) fuel
      | some (.gprZ sas) =>
        if sas.any fun (sa', _) => symArgMatchesGpr sa' sa then some i else go (i + 1) fuel
      | _ => go (i + 1) fuel
  go 0 nslots

def findVecSlotFor (nslots : Nat) (slots : Trie SlotEntry) (sa : SymArg) :
    Option (Nat × SlotWidth) :=
  let rec go (i : Nat) : Nat → Option (Nat × SlotWidth)
    | 0 => none
    | fuel + 1 =>
      match slots.find? i with
      | some (.vec w sas) => if sas.any (symArgEq · sa) then some (i, w) else go (i + 1) fuel
      | _ => go (i + 1) fuel
  go 0 nslots

def moveFor (I : Isa) (nslots : Nat) (st : SymState I) (sa : SymArg) : I.Loc → Option I.Move
  | .gpr d =>
    match sa with
    | .immBits _ c => some (.movi d c)
    | .immBool b => some (.movi d (if b then 1#64 else 0#64))
    | .var _ =>
      (findGprFor I false st.regs sa).map (.mov d) <|> (findFlagFor I st.regs sa).map (.setcc d) <|>
      (findScalarSlotFor nslots st.slots sa).map (.ld d)
    | .immVec _ _ => none
  | .vec vd =>
    match sa with
    | .immVec w c => some (.vmovi w vd c)
    | .var _ =>
      match symArgWidth st.vecWidths sa with
      | none => none
      | some w => (findVecFor I false st.regs sa).map (.vmov w vd) <|>
                  (findVecSlotFor nslots st.slots sa).map fun (i, sw) => .vld sw vd i
    | _ => none
  | .slot i w =>
    match symArgWidth st.vecWidths sa with
    | some wsa =>
      if Nat.ble wsa.bits w.bits then (findVecFor I true st.regs sa).map (.vst w i) else none
    | none =>
      if slotWidthEq w .w64 then (findGprFor I true st.regs sa).map (.st i) else none
  | .flag _ => none

def execShufMove (I : Isa) (nslots : Nat) (saved : List I.Reg)
    (mv : ShufMove I.Reg I.VReg I.Cond) (st : SymState I)
    (deadHint : Bool := false) : Option (List I.Directive × SymState I) :=
  match mv with
  | .base m => execMove I nslots saved m st deadHint
  | .rematAdd x base disp d =>
    if !isAllocGpr I saved d then none
    else match st.defs.find? x with
      | some (.addImm64 base' disp') =>
        if Nat.beq base' base && disp' == disp then
          (findGprFor I true st.regs (.var base)).bind fun rb =>
            (rematAddImm64 I rb d disp).map fun code =>
              let clob := d :: I.frame.scratch
              (code, { st with
                regs := (.var x, .gpr d) :: killRegs I clob [] FlagMask.none st.regs
                zeroExt32 := killZeroExt clob st.zeroExt32
                scrConsts := []
                scrAddr := none })
        else none
      | _ => none

def execShufMoves (I : Isa) (nslots : Nat) (saved : List I.Reg) :
    List (ShufMove I.Reg I.VReg I.Cond) → SymState I → (deadHint : Bool := false) →
    Option (List I.Directive × SymState I)
  | [], st, _ => some ([], st)
  | mv :: mvs, st, deadHint => (execShufMove I nslots saved mv st deadHint).bind fun (c1, st1) =>
      (execShufMoves I nslots saved mvs st1 deadHint).map fun (c2, st2) => (c1 ++ c2, st2)

def isVarSymArg : SymArg → Bool | .var _ => true | _ => false

def rangesOverlap (i1 k1 i2 k2 : Nat) : Bool :=
  Nat.ble (i1 + 1) (i2 + k2) && Nat.ble (i2 + 1) (i1 + k1)

def slotEntryHolds (vw : Trie SlotWidth) (se : SlotEntry) (sa : SymArg) : Bool :=
  match symArgWidth vw sa, se with
  | some wsa, .vec w sas => Nat.ble wsa.bits w.bits && sas.any (symArgEq · sa)
  | none, .gpr sas => sas.any (symArgMatchesGpr · sa)
  | none, .gprZ sas => sas.any fun (sa', _) => symArgMatchesGpr sa' sa
  | _, _ => false

def hasSlotCopy (nslots : Nat) (vw : Trie SlotWidth) (slots : Trie SlotEntry)
    (sa : SymArg) (avoid : Option (Nat × Nat) := none) : Bool :=
  let rec go (i : Nat) : Nat → Bool
    | 0 => false
    | fuel + 1 =>
      let okHere := match slots.find? i with
        | some se =>
          slotEntryHolds vw se sa &&
          match avoid with | some (ai, ak) => !rangesOverlap ai ak i se.slots | none => true
        | none => false
      okHere || go (i + 1) fuel
  go 0 nslots

def regOnlyHoldsVar (I : Isa) (R : List (SymArg × RegLoc I.Reg I.VReg I.Cond))
    (sa : SymArg) (r : I.Reg) : Bool :=
  R.all (fun (sa', rl) => !symArgEq sa' sa || regLocMatchesGpr rl r) &&
  R.any (fun (sa', rl) => symArgEq sa' sa && regLocMatchesGpr rl r)

def regOnlyNonScrHoldsVar (I : Isa) (R : List (SymArg × RegLoc I.Reg I.VReg I.Cond))
    (sa : SymArg) (r : I.Reg) : Bool :=
  !(I.frame.scratch.contains r) &&
  R.all (fun (sa', rl) => !symArgEq sa' sa ||
    match rl with
    | .gpr r' | .gprZ r' => I.frame.scratch.contains r' || r' == r
    | _ => true) &&
  R.any (fun (sa', rl) => symArgEq sa' sa && regLocMatchesGpr rl r)

def vecOnlyNonScrHoldsVar (I : Isa) (R : List (SymArg × RegLoc I.Reg I.VReg I.Cond))
    (sa : SymArg) (v : I.VReg) : Bool :=
  !(I.vec.vecScratch.contains v) &&
  R.all (fun (sa', rl) => !symArgEq sa' sa ||
    match rl with
    | .vec v' => I.vec.vecScratch.contains v' || v' == v
    | _ => true) &&
  R.any (fun (sa', rl) => symArgEq sa' sa && regLocEq rl (.vec v))

def locRematBlocked (I : Isa) (st : SymState I) (pend : List (SymArg × I.Loc)) (r : I.Reg) :
    Bool :=
  pend.any fun (sa, d') =>
    !(locEq d' (.gpr r)) &&
    match sa with
    | .var x =>
      (findGprFor I false st.regs sa).isNone && (findFlagFor I st.regs sa).isNone &&
      match st.defs.find? x with
      | some (.addImm64 base _) => regOnlyNonScrHoldsVar I st.regs (.var base) r
      | _ => false
    | _ => false

def slotOverlapBlocked (I : Isa) (nslots : Nat) (st : SymState I) (sa : SymArg)
    (i k : Nat) : Bool :=
  (findGprFor I true st.regs sa).isNone &&
  (findVecFor I true st.regs sa).isNone &&
  (findFlagFor I st.regs sa).isNone &&
  !hasSlotCopy nslots st.vecWidths st.slots sa (some (i, k)) &&
  let rec scan (j : Nat) : Nat → Bool
    | 0 => false
    | fuel + 1 =>
      let hit := match st.slots.find? j with
        | some se => rangesOverlap i k j se.slots && slotEntryHolds st.vecWidths se sa
        | none => false
      hit || scan (j + 1) fuel
  scan (i - 7) (k + 7)

def locBlocked (I : Isa) (nslots : Nat) (st : SymState I) (pend : List (SymArg × I.Loc))
    (d : I.Loc) : Bool :=
  pend.any fun (sa, d') =>
    !(locEq d' d) && isVarSymArg sa &&
    match d with
    | .gpr r =>
      !(hasSlotCopy nslots st.vecWidths st.slots sa) &&
      (((findFlagFor I st.regs sa).isNone && regOnlyHoldsVar I st.regs sa r) ||
        match sa with
        | .var x =>
          (findGprFor I false st.regs sa).isNone && (findFlagFor I st.regs sa).isNone &&
          match st.defs.find? x with
          | some (.addImm64 base _) =>
            !(hasSlotCopy nslots st.vecWidths st.slots (.var base)) &&
            regOnlyNonScrHoldsVar I st.regs (.var base) r
          | _ => false
        | _ => false)
    | .vec v =>
      !(hasSlotCopy nslots st.vecWidths st.slots sa) &&
      st.regs.all (fun (sa', rl) => !symArgEq sa' sa || regLocEq rl (.vec v)) &&
      st.regs.any (fun (sa', rl) => symArgEq sa' sa && regLocEq rl (.vec v))
    | .slot i w => slotOverlapBlocked I nslots st sa i w.slots
    | .flag _ => false

def hasAnySource (I : Isa) (nslots : Nat) (st : SymState I) (sa : SymArg) : Bool :=
  match sa with
  | .immBits _ _ | .immBool _ => true
  | .immVec w c =>
    (findVecFor I false st.regs sa).isSome ||
    hasSlotCopy nslots st.vecWidths st.slots sa ||
    I.vec.vecAllocatable.any fun v0 => (I.vec.vmovi w v0 c).isSome
  | .var x =>
    (findGprFor I false st.regs sa).isSome ||
    (findVecFor I false st.regs sa).isSome ||
    (findFlagFor I st.regs sa).isSome ||
    hasSlotCopy nslots st.vecWidths st.slots sa ||
    (rematBaseOf? I st x).isSome

def onlyInScratchGpr (I : Isa) (nslots : Nat) (st : SymState I) (sa : SymArg) : Bool :=
  isVarSymArg sa && (findGprFor I false st.regs sa).isSome &&
  (findGprFor I true st.regs sa).isNone && (findFlagFor I st.regs sa).isNone &&
  !hasSlotCopy nslots st.vecWidths st.slots sa

def onlyInVecScratch (I : Isa) (nslots : Nat) (st : SymState I) (sa : SymArg) : Bool :=
  isVarSymArg sa && (findVecFor I false st.regs sa).isSome &&
  (findVecFor I true st.regs sa).isNone && !hasSlotCopy nslots st.vecWidths st.slots sa

def nonScrGprCands (I : Isa) (saved : List I.Reg) : List I.Reg :=
  (I.frame.allocatable ++ saved ++ I.frame.argRegs ++ I.frame.retRegs).filter fun r =>
    !(I.frame.scratch.contains r)

def nonScrVecCands (I : Isa) : List I.VReg :=
  (I.vec.vecAllocatable ++ I.vec.vecArgRegs ++ I.vec.vecRetRegs).filter fun v =>
    !(I.vec.vecScratch.contains v)

def moveForDirectGprVec (I : Isa) (nslots : Nat) (saved : List I.Reg) (st : SymState I)
    (sa : SymArg) (loc : I.Loc) : Option (ShufMove I.Reg I.VReg I.Cond) :=
  match loc with
  | .gpr d =>
    (moveFor I nslots st sa (.gpr d)).map .base <|>
      match sa with
      | .var x =>
        if isAllocGpr I saved d then
          (rematBaseOf? I st x).bind fun (base, disp, rb) =>
            (rematAddImm64 I rb d disp).map fun _ => .rematAdd x base disp d
        else none
      | _ => none
  | .vec _ => (moveFor I nslots st sa loc).map .base
  | _ => none

def slotBusy (I : Isa) (st : SymState I) (targets : List (SymArg × I.Loc)) (i k : Nat) : Bool :=
  targets.any (fun (_, loc) =>
    match loc with | .slot j w => rangesOverlap i k j w.slots | _ => false) ||
  let rec scan (j : Nat) : Nat → Bool
    | 0 => false
    | fuel + 1 =>
      (match st.slots.find? j with | some se => rangesOverlap i k j se.slots | none => false) ||
      scan (j + 1) fuel
  scan (i - 7) (k + 7)

def findFreeSlot (I : Isa) (nslots : Nat) (st : SymState I)
    (targets : List (SymArg × I.Loc)) (k : Nat) : Option Nat :=
  let rec go (i : Nat) : Nat → Option Nat
    | 0 => none
    | fuel + 1 =>
      if Nat.ble (i + k) nslots && !(slotBusy I st targets i k) then some i else go (i + 1) fuel
  go 0 nslots

def slotDeadBusy (I : Isa) (st : SymState I) (targets _pend : List (SymArg × I.Loc))
    (i k : Nat) : Bool :=
  targets.any (fun (_, loc) =>
    match loc with | .slot j w => rangesOverlap i k j w.slots | _ => false) ||
  let rec scan (j : Nat) : Nat → Bool
    | 0 => false
    | fuel + 1 =>
      let live := match st.slots.find? j with
        | some se =>
          rangesOverlap i k j se.slots &&
          targets.any fun (sa, _) => isVarSymArg sa && slotEntryHolds st.vecWidths se sa
        | none => false
      live || scan (j + 1) fuel
  scan (i - 7) (k + 7)

def findDeadSlot (I : Isa) (nslots : Nat) (st : SymState I)
    (targets pend : List (SymArg × I.Loc)) (k : Nat) : Option Nat :=
  if !(targets.any fun (_, loc) => match loc with | .slot _ _ => true | _ => false) then none
  else
    let rec go (i : Nat) : Nat → Option Nat
      | 0 => none
      | fuel + 1 =>
        if Nat.ble (i + k) nslots && !(slotDeadBusy I st targets pend i k) then some i
        else go (i + 1) fuel
    go 0 nslots

def findTempSlot (I : Isa) (nslots : Nat) (st : SymState I)
    (targets pend : List (SymArg × I.Loc)) (k : Nat) : Option Nat :=
  findFreeSlot I nslots st targets k <|> findDeadSlot I nslots st targets pend k

def maxSlotWidth (a b : SlotWidth) : SlotWidth := if Nat.ble a.bits b.bits then b else a

def vecWidthAt (I : Isa) (st : SymState I) (vd : I.VReg) : SlotWidth :=
  st.regs.foldl (fun w (sa, rl) => match rl with
    | .vec v =>
      if v == vd then
        match symArgWidth st.vecWidths sa with | some ws => maxSlotWidth w ws | none => w
      else w
    | _ => w) .w64

def hasSafeBorrowBackup (I : Isa) (nslots : Nat) (st : SymState I)
    (pend : List (SymArg × I.Loc)) (sa : SymArg) : Bool :=
  match sa with
  | .immBits _ _ | .immBool _ => true
  | .immVec w c =>
    (findVecFor I true st.regs sa).isSome ||
    I.vec.vecAllocatable.any fun v0 => (I.vec.vmovi w v0 c).isSome
  | .var x =>
    (findGprFor I true st.regs sa).isSome ||
    (findVecFor I true st.regs sa).isSome ||
    (findFlagFor I st.regs sa).isSome ||
    (rematBaseOf? I st x).isSome ||
    let rec go (i : Nat) : Nat → Bool
      | 0 => false
      | fuel + 1 =>
        let ok := match st.slots.find? i with
          | some se =>
            slotEntryHolds st.vecWidths se sa &&
            !(pend.any fun (_, loc) =>
              match loc with | .slot j w => rangesOverlap i se.slots j w.slots | _ => false)
          | none => false
        ok || go (i + 1) fuel
    go 0 nslots

def scratchFragileCount (I : Isa) (nslots : Nat) (st : SymState I)
    (pend : List (SymArg × I.Loc)) : Nat :=
  pend.foldl (fun acc (sa, _) =>
    let selfFrag := onlyInScratchGpr I nslots st sa || onlyInVecScratch I nslots st sa
    let rematFrag := match sa with
      | .var x =>
        (findGprFor I true st.regs sa).isNone &&
        match st.defs.find? x with
        | some (.addImm64 base _) => onlyInScratchGpr I nslots st (.var base)
        | _ => false
      | _ => false
    if selfFrag || rematFrag then acc + 1 else acc) 0

def mvSafe (I : Isa) (nslots : Nat) (saved : List I.Reg) (allowBorrow : Bool)
    (st : SymState I) (targets pend : List (SymArg × I.Loc))
    (mv : ShufMove I.Reg I.VReg I.Cond)
    (allowNewRegBlock : Bool := false) (keepScratchSafe : Bool := false) :
    Option (SymState I) :=
  let noOp := match mv with
    | .base (.mov d s) => d == s
    | .base (.vmov _ d s) => d == s
    | _ => false
  if noOp then none
  else match execShufMove I nslots saved mv st with
    | none => none
    | some (_, st') =>
      if st'.regs == st.regs && st'.slots == st.slots then none
      else
        let pend' := targets.filter fun (sa, loc) => !holdsLoc I st' sa loc
        if !(pend'.all fun (sa, _) => hasAnySource I nslots st' sa) then none
        else
          let satOk := targets.all fun (sa, loc) =>
            if !holdsLoc I st sa loc then true
            else if holdsLoc I st' sa loc then true
            else if !allowBorrow then false
            else
              (match loc with | .gpr _ | .vec _ => true | _ => false) &&
              hasSafeBorrowBackup I nslots st' pend' sa
          if !satOk then none
          else
            let slotUnblockOk := pend.all fun (sa, loc) =>
              match loc with
              | .slot _ _ =>
                holdsLoc I st' sa loc || locBlocked I nslots st pend loc ||
                  !(locBlocked I nslots st' pend' loc)
              | _ => true
            if !slotUnblockOk then none
            else
              let regUnblockOk :=
                allowNewRegBlock ||
                pend.all (fun (sa, loc) =>
                  holdsLoc I st' sa loc || locBlocked I nslots st pend loc ||
                    !(locBlocked I nslots st' pend' loc)) ||
                pend.any (fun (sa, loc) =>
                  match loc with
                  | .slot _ _ =>
                    locBlocked I nslots st pend loc &&
                      (holdsLoc I st' sa loc || !(locBlocked I nslots st' pend' loc))
                  | _ => false)
              if !regUnblockOk then none
              else if keepScratchSafe &&
                  scratchFragileCount I nslots st' pend' > scratchFragileCount I nslots st pend then
                none
              else some st'

def canWriteTmpGpr (I : Isa) (nslots : Nat) (allowBorrow : Bool) (st : SymState I)
    (targets pend : List (SymArg × I.Loc)) (r : I.Reg) : Bool :=
  !(locBlocked I nslots st pend (.gpr r)) &&
  if !allowBorrow then
    !(targets.any fun (sa, loc) => locEq loc (.gpr r) && holdsLoc I st sa loc)
  else
    let stNoR := { st with regs := killRegs I [r] [] FlagMask.none st.regs }
    targets.all fun (sa, loc) =>
      !(locEq loc (.gpr r) && holdsLoc I st sa loc) ||
      hasSafeBorrowBackup I nslots stNoR pend sa

def canWriteTmpVec (I : Isa) (nslots : Nat) (allowBorrow : Bool) (st : SymState I)
    (targets pend : List (SymArg × I.Loc)) (v : I.VReg) : Bool :=
  !(locBlocked I nslots st pend (.vec v)) &&
  if !allowBorrow then
    !(targets.any fun (sa, loc) => locEq loc (.vec v) && holdsLoc I st sa loc)
  else
    let stNoV := { st with regs := killRegs I [] [v] FlagMask.none st.regs }
    targets.all fun (sa, loc) =>
      !(locEq loc (.vec v) && holdsLoc I st sa loc) ||
      hasSafeBorrowBackup I nslots stNoV pend sa

def trySlotPrepGpr (I : Isa) (nslots : Nat) (saved : List I.Reg) (allowBorrow : Bool)
    (st : SymState I) (targets pend : List (SymArg × I.Loc)) (sa : SymArg) :
    Option (ShufMove I.Reg I.VReg I.Cond × SymState I) :=
  let orderedCands :=
    let cs := (nonScrGprCands I saved).filter (canWriteTmpGpr I nslots allowBorrow st targets pend)
    cs.filter (fun r => !(targets.any fun (_, loc) => locEq loc (.gpr r))) ++
    cs.filter (fun r => targets.any fun (_, loc) => locEq loc (.gpr r))
  if orderedCands.isEmpty then none
  else
    let mkMv (tmp : I.Reg) : Option (ShufMove I.Reg I.VReg I.Cond) :=
      match sa with
      | .immBits _ c => some (.base (.movi tmp c))
      | .immBool b => some (.base (.movi tmp (if b then 1#64 else 0#64)))
      | .var x =>
        ((findGprFor I false st.regs sa).map fun rs => .base (.mov tmp rs)) <|>
        ((findFlagFor I st.regs sa).map fun cc => .base (.setcc tmp cc)) <|>
        ((findScalarSlotFor nslots st.slots sa).map fun j => .base (.ld tmp j)) <|>
        ((rematBaseOf? I st x).bind fun (base, disp, rb) =>
          (rematAddImm64 I rb tmp disp).map fun _ => .rematAdd x base disp tmp)
      | .immVec _ _ => none
    orderedCands.findSome? fun tmp =>
      (mkMv tmp).bind fun mv =>
        (mvSafe I nslots saved allowBorrow st targets pend mv false true).bind fun st' =>
          if (findGprFor I true st'.regs sa).isSome then some (mv, st') else none

def trySlotPrepVec (I : Isa) (nslots : Nat) (saved : List I.Reg) (allowBorrow : Bool)
    (st : SymState I) (targets pend : List (SymArg × I.Loc)) (sa : SymArg) :
    Option (ShufMove I.Reg I.VReg I.Cond × SymState I) :=
  let orderedCands :=
    let cs := (nonScrVecCands I).filter (canWriteTmpVec I nslots allowBorrow st targets pend)
    cs.filter (fun v => !(targets.any fun (_, loc) => locEq loc (.vec v))) ++
    cs.filter (fun v => targets.any fun (_, loc) => locEq loc (.vec v))
  if orderedCands.isEmpty then none
  else
    let mkMv (vtmp : I.VReg) : Option (ShufMove I.Reg I.VReg I.Cond) :=
      match sa with
      | .immVec w c => some (.base (.vmovi w vtmp c))
      | .var _ =>
        match symArgWidth st.vecWidths sa with
        | none => none
        | some w =>
          ((findVecFor I false st.regs sa).map fun vs => .base (.vmov w vtmp vs)) <|>
          ((findVecSlotFor nslots st.slots sa).map fun (j, sw) => .base (.vld sw vtmp j))
      | _ => none
    orderedCands.findSome? fun vtmp =>
      (mkMv vtmp).bind fun mv =>
        (mvSafe I nslots saved allowBorrow st targets pend mv false true).bind fun st' =>
          if (findVecFor I true st'.regs sa).isSome then some (mv, st') else none

def trySlotPrep (I : Isa) (nslots : Nat) (saved : List I.Reg) (allowBorrow : Bool)
    (st : SymState I) (targets pend : List (SymArg × I.Loc)) (sa : SymArg) :
    SlotWidth → Option (ShufMove I.Reg I.VReg I.Cond × SymState I)
  | w =>
    match symArgWidth st.vecWidths sa with
    | some wsa =>
      if Nat.ble wsa.bits w.bits then
        trySlotPrepVec I nslots saved allowBorrow st targets pend sa
      else none
    | none =>
      if slotWidthEq w .w64 then
        trySlotPrepGpr I nslots saved allowBorrow st targets pend sa
      else none

def pickSafeMove (I : Isa) (nslots : Nat) (saved : List I.Reg) (allowBorrow : Bool)
    (st : SymState I) (targets pend : List (SymArg × I.Loc))
    (mvs : List (ShufMove I.Reg I.VReg I.Cond)) :
    Option (ShufMove I.Reg I.VReg I.Cond × SymState I) :=
  mvs.findSome? fun mv =>
    (mvSafe I nslots saved allowBorrow st targets pend mv false true).map (mv, ·)

def breakGprCycle (I : Isa) (nslots : Nat) (saved : List I.Reg) (st : SymState I)
    (targets pend : List (SymArg × I.Loc)) :
    Option (ShufMove I.Reg I.VReg I.Cond × SymState I) :=
  let gprPend := pend.filterMap fun (sa, loc) =>
    if isVarSymArg sa then
      match loc with
      | .gpr d => if locBlocked I nslots st pend (.gpr d) then some (sa, d) else none
      | _ => none
    else none
  let inGpr := gprPend.filter fun (sa, d) =>
    (findGprFor I false st.regs sa).isSome && !(locRematBlocked I st pend d)
  let tryMovTmp (allowScr allowBorrow : Bool) (d : I.Reg) :=
    let es := gprEntries d st.regs
    let keepCands (rs : List I.Reg) := rs.filter fun r =>
      !(r == d) && (es.isEmpty || es.any fun sa => !(holdsLoc I st sa (.gpr r)))
    let ns := keepCands (nonScrGprCands I saved)
    let nonScr := ns.filter fun r => !(targets.any fun (_, loc) => locEq loc (.gpr r))
    let nonScrSat := ns.filter fun r => targets.any fun (_, loc) => locEq loc (.gpr r)
    let scr := if allowScr then keepCands I.frame.scratch else []
    let cands := nonScr ++ scr ++ nonScrSat
    pickSafeMove I nslots saved allowBorrow st targets pend
      (cands.map fun tmp => .base (.mov tmp d))
  (inGpr.findSome? fun (_, d) => tryMovTmp true false d) <|>
  (gprPend.findSome? fun (_, d) => tryMovTmp false false d) <|>
  (gprPend.findSome? fun (_, d) => tryMovTmp false true d)

def breakVecCycle (I : Isa) (nslots : Nat) (saved : List I.Reg) (st : SymState I)
    (targets pend : List (SymArg × I.Loc)) :
    Option (ShufMove I.Reg I.VReg I.Cond × SymState I) :=
  let vecPend := pend.filterMap fun (sa, loc) =>
    if isVarSymArg sa then
      match loc with
      | .vec vd => if locBlocked I nslots st pend (.vec vd) then some (sa, vd) else none
      | _ => none
    else none
  let inVec := vecPend.filter fun (sa, _) => (findVecFor I false st.regs sa).isSome
  let tryVmov (allowScr allowBorrow : Bool) (vd : I.VReg) :=
    let w := vecWidthAt I st vd
    let es := vecEntries st.vecWidths w vd st.regs
    let keepCands (vs : List I.VReg) := vs.filter fun v =>
      !(v == vd) && (es.isEmpty || es.any fun sa => !(holdsLoc I st sa (.vec v)))
    let nsAll := keepCands (nonScrVecCands I)
    let ns := nsAll.filter fun v => !(targets.any fun (_, loc) => locEq loc (.vec v))
    let nsSat := nsAll.filter fun v => targets.any fun (_, loc) => locEq loc (.vec v)
    let vscr := if allowScr then keepCands I.vec.vecScratch else []
    let cands := ns ++ vscr ++ nsSat
    pickSafeMove I nslots saved allowBorrow st targets pend
      (cands.map fun vtmp => .base (.vmov w vtmp vd))
  (inVec.findSome? fun (_, vd) => tryVmov true false vd) <|>
  (vecPend.findSome? fun (_, vd) => tryVmov false false vd) <|>
  (vecPend.findSome? fun (_, vd) => tryVmov false true vd)

def slotEntryVars : SlotEntry → List SymArg
  | .gpr sas | .vec _ sas => sas
  | .gprZ sas => sas.map Prod.fst

def breakSlotCycle (I : Isa) (nslots : Nat) (saved : List I.Reg) (st : SymState I)
    (targets pend : List (SymArg × I.Loc)) :
    Option (ShufMove I.Reg I.VReg I.Cond × SymState I) :=
  let blockedSlots := pend.filterMap fun (_, loc) =>
    match loc with | .slot i w => some (i, w) | _ => none
  let tryLoad (allowBorrow : Bool) : Option (ShufMove I.Reg I.VReg I.Cond × SymState I) :=
    let gs := (nonScrGprCands I saved).filter (canWriteTmpGpr I nslots allowBorrow st targets pend)
    let vs := (nonScrVecCands I).filter (canWriteTmpVec I nslots allowBorrow st targets pend)
    if gs.isEmpty && vs.isEmpty then none
    else
      let ordGprs := gs.filter (fun r => !(targets.any fun (_, l) => locEq l (.gpr r))) ++
        gs.filter (fun r => targets.any fun (_, l) => locEq l (.gpr r))
      blockedSlots.findSome? fun (i, w) =>
        let lo := i - min i 7
        let span := w.slots + min i 7
        (List.range span).findSome? fun off =>
          let j := lo + off
          (st.slots.find? j).bind fun se =>
            if !(rangesOverlap i w.slots j se.slots) then none
            else (slotEntryVars se).findSome? fun sa =>
              if !isVarSymArg sa then none
              else if !(pend.any fun (sp, _) => symArgEq sp sa) then none
              else if !slotOverlapBlocked I nslots st sa i w.slots then none
              else match symArgWidth st.vecWidths sa with
                | some _ =>
                  match se with
                  | .vec sw _ =>
                    pickSafeMove I nslots saved allowBorrow st targets pend
                      (vs.map fun vt => .base (.vld sw vt j))
                  | _ => none
                | none =>
                  pickSafeMove I nslots saved allowBorrow st targets pend
                    (ordGprs.map fun t => .base (.ld t j))
  tryLoad false <|> tryLoad true

def spillGprOrVecForTemp (I : Isa) (nslots : Nat) (saved : List I.Reg) (st : SymState I)
    (targets pend : List (SymArg × I.Loc)) :
    Option (ShufMove I.Reg I.VReg I.Cond × SymState I) :=
  let spillGpr :=
    (findTempSlot I nslots st targets pend 1).bind fun sl =>
      let gs := (nonScrGprCands I saved).filter fun r =>
        let es := gprEntries r st.regs
        !es.isEmpty && es.any fun sa => !(hasSlotCopy nslots st.vecWidths st.slots sa)
      let ord := gs.filter (fun r => !(locBlocked I nslots st pend (.gpr r))) ++
        gs.filter (fun r => locBlocked I nslots st pend (.gpr r))
      pickSafeMove I nslots saved false st targets pend (ord.map fun r => .base (.st sl r))
  let spillVec :=
    (nonScrVecCands I).findSome? fun v =>
      let w := vecWidthAt I st v
      let es := vecEntries st.vecWidths w v st.regs
      if es.isEmpty || es.all (hasSlotCopy nslots st.vecWidths st.slots ·) then none
      else (findTempSlot I nslots st targets pend w.slots).bind fun sl =>
        pickSafeMove I nslots saved false st targets pend [.base (.vst w sl v)]
  spillGpr <|> spillVec

def evacScratchToTmp (I : Isa) (nslots : Nat) (saved : List I.Reg) (st : SymState I)
    (targets pend : List (SymArg × I.Loc)) (sa : SymArg) :
    Option (ShufMove I.Reg I.VReg I.Cond × SymState I) :=
  let n0 := scratchFragileCount I nslots st pend
  let checkStrict (allowBorrow : Bool) (mv : ShufMove I.Reg I.VReg I.Cond) :=
    (mvSafe I nslots saved allowBorrow st targets pend mv true).bind fun st' =>
      let pend' := targets.filter fun (sa', loc) => !holdsLoc I st' sa' loc
      if scratchFragileCount I nslots st' pend' < n0 then some (mv, st') else none
  if onlyInScratchGpr I nslots st sa then
    (findGprFor I false st.regs sa).bind fun scr =>
      let cs := (nonScrGprCands I saved).filter fun r => !(locBlocked I nslots st pend (.gpr r))
      let ord := cs.filter (fun r => !(targets.any fun (_, l) => locEq l (.gpr r))) ++
        cs.filter (fun r => targets.any fun (_, l) => locEq l (.gpr r))
      let tryWith (allowBorrow : Bool) (rs : List I.Reg) :=
        rs.findSome? fun tmp => checkStrict allowBorrow (.base (.mov tmp scr))
      tryWith false ord <|> tryWith true (nonScrGprCands I saved)
  else if onlyInVecScratch I nslots st sa then
    (findVecFor I false st.regs sa).bind fun vscr =>
      let w := vecWidthAt I st vscr
      let cs := (nonScrVecCands I).filter fun v => !(locBlocked I nslots st pend (.vec v))
      let ord := cs.filter (fun v => !(targets.any fun (_, l) => locEq l (.vec v))) ++
        cs.filter (fun v => targets.any fun (_, l) => locEq l (.vec v))
      let tryWith (allowBorrow : Bool) (vs : List I.VReg) :=
        vs.findSome? fun vtmp => checkStrict allowBorrow (.base (.vmov w vtmp vscr))
      tryWith false ord <|> tryWith true (nonScrVecCands I)
  else none

def nextShufStep (I : Isa) (nslots : Nat) (saved : List I.Reg) (st : SymState I)
    (targets pend : List (SymArg × I.Loc)) :
    Option (ShufMove I.Reg I.VReg I.Cond × SymState I) :=
  let evacScratchDirect :=
    pend.findSome? fun (sa, loc) =>
      if onlyInScratchGpr I nslots st sa then
        match loc with
        | .gpr _ =>
          (moveForDirectGprVec I nslots saved st sa loc).bind fun mv =>
            (mvSafe I nslots saved false st targets pend mv).map (mv, ·)
        | .slot i w =>
          if !(locBlocked I nslots st pend (.slot i w)) then
            trySlotPrep I nslots saved false st targets pend sa w
          else none
        | _ => none
      else if onlyInVecScratch I nslots st sa then
        match loc with
        | .vec _ =>
          (moveForDirectGprVec I nslots saved st sa loc).bind fun mv =>
            (mvSafe I nslots saved false st targets pend mv).map (mv, ·)
        | .slot i w =>
          if !(locBlocked I nslots st pend (.slot i w)) then
            trySlotPrep I nslots saved false st targets pend sa w
          else none
        | _ => none
      else none
  let evacScratchIndirect :=
    pend.findSome? fun (sa, _) =>
      evacScratchToTmp I nslots saved st targets pend sa <|>
      match sa with
      | .var x =>
        if (findGprFor I true st.regs sa).isNone then
          match st.defs.find? x with
          | some (.addImm64 base _) =>
            evacScratchToTmp I nslots saved st targets pend (.var base)
          | _ => none
        else none
      | _ => none
  let directStore :=
    pend.findSome? fun (sa, loc) =>
      match loc with
      | .slot i w =>
        if locBlocked I nslots st pend (.slot i w) then none
        else (moveFor I nslots st sa (.slot i w)).bind fun mv =>
          (mvSafe I nslots saved false st targets pend (.base mv)).map (.base mv, ·)
      | _ => none
  let directVarReg :=
    pend.findSome? fun (sa, loc) =>
      if !isVarSymArg sa || locBlocked I nslots st pend loc then none
      else (moveForDirectGprVec I nslots saved st sa loc).bind fun mv =>
        (mvSafe I nslots saved false st targets pend mv).map (mv, ·)
  let directImmReg :=
    pend.findSome? fun (sa, loc) =>
      if isVarSymArg sa || locBlocked I nslots st pend loc then none
      else (moveForDirectGprVec I nslots saved st sa loc).bind fun mv =>
        (mvSafe I nslots saved false st targets pend mv).map (mv, ·)
  let prepSlotNoBorrow :=
    pend.findSome? fun (sa, loc) =>
      match loc with
      | .slot i w =>
        if locBlocked I nslots st pend (.slot i w) then none
        else trySlotPrep I nslots saved false st targets pend sa w
      | _ => none
  let prepSlotBorrow :=
    pend.findSome? fun (sa, loc) =>
      match loc with
      | .slot i w =>
        if locBlocked I nslots st pend (.slot i w) then none
        else trySlotPrep I nslots saved true st targets pend sa w
      | _ => none
  evacScratchDirect <|> directStore <|> directVarReg <|> directImmReg <|>
    evacScratchIndirect <|> prepSlotNoBorrow <|>
    breakGprCycle I nslots saved st targets pend <|>
    breakVecCycle I nslots saved st targets pend <|>
    breakSlotCycle I nslots saved st targets pend <|>
    prepSlotBorrow <|> spillGprOrVecForTemp I nslots saved st targets pend

def pmoveAux (I : Isa) (nslots : Nat) (saved : List I.Reg) :
    Nat → SymState I → List (SymArg × I.Loc) → List (ShufMove I.Reg I.VReg I.Cond) →
    List (ShufMove I.Reg I.VReg I.Cond)
  | 0, _, _, acc => acc.reverse
  | fuel + 1, st, targets, acc =>
    match targets.filter fun (sa, loc) => !holdsLoc I st sa loc with
    | [] => acc.reverse
    | pend =>
      match nextShufStep I nslots saved st targets pend with
      | some (mv, st') => pmoveAux I nslots saved fuel st' targets (mv :: acc)
      | none => acc.reverse

abbrev shuffleFuel (n : Nat) : Nat := 6 * n + 16

def shuffle (I : Isa) (nslots : Nat) (saved : List I.Reg) (st : SymState I)
    (tgts : List (SymArg × I.Loc)) (deadHint : Bool := false) :
    Option (List I.Directive × SymState I) :=
  if tgts.all fun (sa, loc) => holdsLoc I st sa loc then some ([], st)
  else
    let mvs := pmoveAux I nslots saved (shuffleFuel tgts.length) st tgts []
    match execShufMoves I nslots saved mvs st deadHint with
    | none => none
    | some (code, st') =>
      if tgts.all fun (sa, loc) => holdsLoc I st' sa loc then some (code, st') else none

end Rega
end LeanQbe.T
