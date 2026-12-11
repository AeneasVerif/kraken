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
  scr.filter fun (r, _) => !(gClob.contains r)

/-- Scratch-address entry surviving `mv` (non-scratch `mov` keeps `sa` unless `d` is base/idx). -/
def moveKeepsScrAddr (I : Isa) (mv : I.Move) (sa : Option (ScrAddr I.Reg)) :
    Option (ScrAddr I.Reg) :=
  match mv with
  | .mov d _ => if I.frame.scratch.contains d then none else killScrAddr [d] sa
  | _ => none

/-- Scratch-constant map surviving `mv` (`mov` to a non-scratch register keeps all scratch
constants; any other move conservatively drops scratch entries). -/
def moveKeepsScr (I : Isa) (mv : I.Move)
    (scr : List (I.Reg × BitVec 64)) : List (I.Reg × BitVec 64) :=
  match mv with
  | .mov d _ => if I.frame.scratch.contains d then [] else killScr [d] scr
  | _ => []

/-! ## Cross-Block `.gprZ` Entry Checking (`OPT-10a`) -/

/-- `true` when `R` maps `.var x` to canonical `.gprZ r`. -/
def holdsVarGprZ (I : Isa) (R : List (SymArg × RegLoc I.Reg I.VReg I.Cond))
    (x : Nat) (r : I.Reg) : Bool :=
  R.any fun (sa', rl) => symArgEq sa' (.var x) && regLocEq rl (.gprZ r)

/-- `true` when `st` guarantees `AbiGprHolds` for `sa` placed at `loc` (either `.gpr r` or
64-bit stack slot `.slot i .w64`). -/
def holdsZLoc (I : Isa) (st : SymState I) (sa : SymArg) : I.Loc → Bool
  | .gpr r =>
    match sa with
    | .var x => holdsVarGprZ I st.regs x r
    | .immBits _ c =>
      st.regs.any fun (sa', rl) =>
        symArgEq sa' (.immBits 64 c) && regLocMatchesGpr rl r
    | .immBool b =>
      st.regs.any fun (sa', rl) =>
        symArgEq sa' (.immBits 64 (if b then 1#64 else 0#64)) && regLocMatchesGpr rl r
    | .immVec _ _ => false
  | .slot i w =>
    if !slotWidthEq w .w64 then false
    else match sa with
      | .var x =>
        match st.slots.find? i with
        | some (.gprZ sas) => sas.any fun (sa', z) => z && symArgEq sa' (.var x)
        | _ => false
      | _ => false
  | .vec _ | .flag _ => false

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

def killZeroExt {Reg : Type} [DecidableEq Reg] (gClob : List Reg) (zeroExt : List Reg) : List Reg :=
  zeroExt.filter fun r => !(gClob.contains r)

def eraseIfOverlaps (i d : Nat) (slots : Trie SlotEntry) : Trie SlotEntry :=
  if Nat.ble d i then
    match slots.find? (i - d) with
    | some se => if Nat.ble (d + 1) se.slots then slots.erase (i - d) else slots
    | none => slots
  else slots

def eraseSeq (i : Nat) : Nat → Trie SlotEntry → Trie SlotEntry
  | 0, slots => slots | k + 1, slots => eraseSeq (i + 1) k (slots.erase i)

def clearSlotRange (i k : Nat) (slots : Trie SlotEntry) : Trie SlotEntry :=
  eraseSeq i k (eraseIfOverlaps i 1 (eraseIfOverlaps i 2 (eraseIfOverlaps i 3
    (eraseIfOverlaps i 4 (eraseIfOverlaps i 5 (eraseIfOverlaps i 6
      (eraseIfOverlaps i 7 slots)))))))

def addSlotEntry (vw : Trie SlotWidth) (sa : SymArg) (i : Nat) (w : SlotWidth)
    (slots : Trie SlotEntry) : Option (Trie SlotEntry) :=
  match symArgWidth vw sa with
  | some wsa =>
    if !Nat.ble wsa.bits w.bits then none
    else match slots.find? i with
      | some (.vec w' sas) =>
        if slotWidthEq w' w then some (slots.insert i (.vec w (sa :: sas)))
        else some ((clearSlotRange i w.slots slots).insert i (.vec w [sa]))
      | _ => some ((clearSlotRange i w.slots slots).insert i (.vec w [sa]))
  | none =>
    if !slotWidthEq w .w64 then none
    else match slots.find? i with
      | some (.gpr sas) => some (slots.insert i (.gpr (sa :: sas)))
      | some (.gprZ sas) => some (slots.insert i (.gprZ ((sa, false) :: sas)))
      | _ => some ((clearSlotRange i 1 slots).insert i (.gpr [sa]))

/-- Add a `.gprZ` entry into a 64-bit slot in `slots` (clearing overlaps if overwriting non-GPR). -/
def addSlotZEntry (vw : Trie SlotWidth) (sa : SymArg) (z : Bool) (i : Nat) (w : SlotWidth)
    (slots : Trie SlotEntry) : Option (Trie SlotEntry) :=
  match symArgWidth vw sa with
  | some _ => none
  | none =>
    if !slotWidthEq w .w64 then none
    else match slots.find? i with
      | some (.gprZ sas) => some (slots.insert i (.gprZ ((sa, z) :: sas)))
      | some (.gpr sas) =>
        some (slots.insert i (.gprZ ((sa, z) :: sas.map (·, false))))
      | _ => some ((clearSlotRange i 1 slots).insert i (.gprZ [(sa, z)]))

/-- Variant of `buildEntryBase` that restores `.gprZ` facts flagged in `liveZ`. -/
def buildEntryBaseZ (I : Isa) (nslots : Nat) (vw : Trie SlotWidth) :
    List (SymArg × I.Loc) → List Bool → SymState I → Option (SymState I)
  | [], _, st => some st
  | (sa, .gpr r) :: rest, zs, st =>
    if !(I.frame.scratch.contains r) then
      let isZ := zs.headD false && match sa with | .var _ => true | _ => false
      let rl := if isZ then RegLoc.gprZ r else .gpr r
      buildEntryBaseZ I nslots vw rest zs.tail { st with regs := (sa, rl) :: st.regs }
    else none
  | (sa, .vec v) :: rest, zs, st =>
    if !(I.vec.vecScratch.contains v) && (symArgWidth vw sa).isSome then
      buildEntryBaseZ I nslots vw rest zs.tail { st with regs := (sa, .vec v) :: st.regs }
    else none
  | (sa, .flag c) :: rest, zs, st =>
    buildEntryBaseZ I nslots vw rest zs.tail { st with regs := (sa, .flag c) :: st.regs }
  | (sa, .slot i w) :: rest, zs, st =>
    if !Nat.ble (i + w.slots) nslots then none
    else
      let isZ := zs.headD false && match sa with | .var _ => true | _ => false
      let res :=
        if isZ && (symArgWidth vw sa).isNone && slotWidthEq w .w64 then
          addSlotZEntry vw sa true i w st.slots
        else addSlotEntry vw sa i w st.slots
      res.bind fun slots' =>
        buildEntryBaseZ I nslots vw rest zs.tail { st with slots := slots' }

/-- Variant of `bindBlockParams` that restores `.gprZ` facts flagged in `plocZ`. -/
def bindBlockParamsZ (I : Isa) (nslots : Nat) :
    (ts : List Ty) → List I.Loc → List Bool → Nat → SymState I → Option (SymState I)
  | [], [], _, _, st => some st
  | t :: ts, loc :: locs, zs, nv, st =>
    let isZ := zs.headD false
    match loc with
    | .gpr r =>
      if !(I.frame.scratch.contains r) && isGprTy I t then
        let rl := if isZ then RegLoc.gprZ r else .gpr r
        let zExt :=
          if isZ && tyEq t (.bits 32) then r :: killZeroExt [r] st.zeroExt32
          else killZeroExt [r] st.zeroExt32
        bindBlockParamsZ I nslots ts locs zs.tail (nv + 1)
          { st with regs := (.var nv, rl) :: st.regs, zeroExt32 := zExt }
      else none
    | .vec v => (vecWidth? I t).bind fun w =>
      if !(I.vec.vecScratch.contains v) then
        bindBlockParamsZ I nslots ts locs zs.tail (nv + 1)
          { st with regs := (.var nv, .vec v) :: st.regs, vecWidths := st.vecWidths.insert nv w }
      else none
    | .flag c => match t with
      | .bool =>
        bindBlockParamsZ I nslots ts locs zs.tail (nv + 1)
          { st with regs := (.var nv, .flag c) :: st.regs }
      | _ => none
    | .slot i w =>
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
            { st with slots := slots', vecWidths := vw' }
  | _, _, _, _, _ => none

/-! ## Unified Zero-Cost Same-Register Op Elision (`OPT-10b`) -/

/-- `true` when `R` maps `.var x` to `.gpr rd` or `.gprZ rd`. -/
def hasVarGprW (I : Isa) (R : List (SymArg × RegLoc I.Reg I.VReg I.Cond))
    (x : Nat) (rd : I.Reg) : Bool :=
  R.any fun (sa, rl) => symArgEq sa (.var x) && regLocMatchesGpr rl rd

/-- Attempt to elide a same-register `.zext`, `.trunc`, `.ofBool`, `.copy`, or `.bitcast` op,
returning `some (rd, isGprZ, addZ32)` where `isGprZ` marks canonical `.gprZ rd` and `addZ32`
adds `rd` to `zeroExt32`. -/
def elideRegOp? (I : Isa) (st : SymState I) (lazyT : Bool := false) :
    {sig ts : List Ty} → OpCode sig ts → Tup (Arg VNat) sig →
    Tup (PDst I.Reg I.VReg I.Cond) ts → Option (I.Reg × Bool × Bool)
  | _, _, .zext m n, (.var x, ()), (.gpr rd, ()) =>
    if Nat.ble m n && Nat.ble n 64 && I.gpr.elideZext32 &&
        (holdsVarGprZ I st.regs x rd ||
          (Nat.beq m 32 && st.zeroExt32.contains rd && hasVarGprW I st.regs x rd)) then
      some (rd, true, Nat.beq n 32)
    else none
  | _, _, .trunc m n, (.var x, ()), (.gpr rd, ()) =>
    if !(Nat.ble n m && Nat.ble n 64 && hasVarGprW I st.regs x rd) then none
    else if I.gpr.elideZext32 && Nat.beq n 32 &&
        I.gpr.zeroUpper32Op (.trunc m n) (.gpr rd, ()) (.gpr rd, ()) then
      if st.zeroExt32.contains rd then some (rd, true, true)
      else if lazyT then some (rd, false, false)
      else none
    else
      let isZ := Nat.beq n 32 && st.zeroExt32.contains rd
      some (rd, isZ, isZ)
  | _, _, .ofBool n, (.var x, ()), (.gpr rd, ()) =>
    if Nat.blt 0 n && Nat.ble n 64 && holdsVarGprZ I st.regs x rd then some (rd, true, Nat.beq n 32)
    else none
  | _, _, .copy (.bits n), (.var x, ()), (.gpr rd, ()) =>
    if !Nat.ble n 64 then none
    else if holdsVarGprZ I st.regs x rd then some (rd, true, Nat.beq n 32)
    else if !hasVarGprW I st.regs x rd then none
    else if I.gpr.elideZext32 && Nat.beq n 32 &&
        I.gpr.zeroUpper32Op (.copy (.bits 32)) (.gpr rd, ()) (.gpr rd, ()) then
      if st.zeroExt32.contains rd then some (rd, true, true) else none
    else
      let isZ := Nat.beq n 32 && st.zeroExt32.contains rd
      some (rd, isZ, isZ)
  | _, _, .copy .bool, (.var x, ()), (.gpr rd, ()) =>
    if holdsVarGprZ I st.regs x rd then some (rd, true, false)
    else if hasVarGprW I st.regs x rd &&
        !I.gpr.zeroExtOp (.copy .bool) (.gpr rd, ()) (.gpr rd, ()) then
      some (rd, false, false)
    else none
  | _, _, .bitcast (.bits m) (.bits n) hsz, (.var x, ()), (.gpr rd, ()) =>
    if !(Nat.beq m n && Nat.ble n 64) then none
    else if holdsVarGprZ I st.regs x rd then some (rd, true, Nat.beq n 32)
    else if !hasVarGprW I st.regs x rd then none
    else if I.gpr.elideZext32 && Nat.beq n 32 &&
        I.gpr.zeroUpper32Op (.bitcast (.bits m) (.bits n) hsz) (.gpr rd, ()) (.gpr rd, ()) then
      if st.zeroExt32.contains rd then some (rd, true, true) else none
    else
      let isZ := Nat.beq n 32 && st.zeroExt32.contains rd
      some (rd, isZ, isZ)
  | _, _, _, _, _ => none

/-- Lower cross-register `.zext m n` (`m < 32`), `.ofBool n`, or `.copy .bool` from a canonical
`.gprZ rs` operand into `.gpr rd` via flag-free register move `I.gpr.mov rd rs` (0-cycle rename
on x86-64 / Arm64 instead of `movzbl`/`movzwl`/`uxtb`/`uxth`), preserving `.gprZ rd`. -/
def tryMoveZextOp? (I : Isa) (st : SymState I) :
    {sig ts : List Ty} → OpCode sig ts → Tup (Arg VNat) sig →
    Tup (PDst I.Reg I.VReg I.Cond) ts → Option (List I.Directive × FlagMask × Bool × Bool)
  | _, _, .zext m n, (.var x, ()), (.gpr rd, ()) =>
    if Nat.ble m n && Nat.blt m 32 && Nat.ble n 64 && I.gpr.elideZext32 then
      (findGprZFor I st.regs x).map fun rs =>
        (I.gpr.mov rd rs, FlagMask.none, true, Nat.beq n 32)
    else none
  | _, _, .ofBool n, (.var x, ()), (.gpr rd, ()) =>
    if Nat.blt 0 n && Nat.ble n 64 && I.gpr.elideZext32 then
      (findGprZFor I st.regs x).map fun rs =>
        (I.gpr.mov rd rs, FlagMask.none, true, Nat.beq n 32)
    else none
  | _, _, .copy .bool, (.var x, ()), (.gpr rd, ()) =>
    if I.gpr.elideZext32 then
      (findGprZFor I st.regs x).map fun rs =>
        (I.gpr.mov rd rs, FlagMask.none, true, false)
    else none
  | _, _, _, _, _ => none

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
    match defs.find? yVar with
    | some (.addImm64 b d) => some (b, Int64.ofBitVec d)
    | _ => none
  else if Nat.beq w 32 then
    match defs.find? yVar with
    | some (.binVarImm 32 .add b c) => some (b, Int64.ofBitVec ((c.setWidth 32).signExtend 64))
    | some (.binVarImm 32 .sub b c) => some (b, Int64.ofBitVec ((-(c.setWidth 32)).signExtend 64))
    | _ => none
  else none

/-- Emit two single-instruction `I.gpr.leaArith` steps computing
`rd := (if rb?.isSome then rb else 0) + (rx * c) + disp` when `(sc1, sc2)` decomposes `c`. -/
def emitLea2Mul (I : Isa) (w : Nat) (rx : I.Reg) (sc1 sc2 : AddrScale)
    (rb? : Option I.Reg) (disp : Int64) (rd : I.Reg) :
    Option (List I.Directive × FlagMask × Bool) :=
  let okAlias := match rb? with | some rb => rd != rb | none => true
  if !okAlias then none
  else
    (I.gpr.leaArith w (some rx) rx sc1 0 rd).bind fun (c1, cl1) =>
      if !Nat.beq c1.length 1 then none
      else
        let step2 := match rb? with
          | some rb => I.gpr.leaArith w (some rb) rd sc2 disp rd
          | none =>
            if sc2 == AddrScale.s2 then I.gpr.leaArith w (some rd) rd .s1 disp rd
            else I.gpr.leaArith w none rd sc2 disp rd
        step2.bind fun (c2, cl2) =>
          if !Nat.beq c2.length 1 then none
          else
            let z32 := Nat.beq w 32 && I.gpr.zeroUpper32LeaArith
            some (c1 ++ c2, cl1 ||| cl2, z32)

/-- Lower `x * {6, 10, 12} + y`, `x * {6, 10, 12} + (y ± d)`, and `x * {6, 10, 12} ± d` at
`32`/`64` bits via two `I.gpr.leaArith` instructions, plus 32-bit `x * {3, 5, 9} ± d` via one. -/
def tryMulLea (I : Isa) (st : SymState I) (w : Nat) {sig : List Ty}
    (code : OpCode sig [.bits w]) (args : Tup (Arg VNat) sig) (rd : I.Reg) :
    Option (List I.Directive × FlagMask × Bool) :=
  let goVarVar (mVar yVar : Nat) : Option (List I.Directive × FlagMask × Bool) :=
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
  let goVarImm (mVar : Nat) (disp : Int64) : Option (List I.Directive × FlagMask × Bool) :=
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
  match code, args with
  | .add (.bits _), (.var a, .var b, ()) => goVarVar a b <|> goVarVar b a
  | .add (.bits _), (.var a, .imm cb, ()) =>
    goVarImm a (Int64.ofBitVec (cb.signExtend 64))
  | .add (.bits _), (.imm ca, .var b, ()) =>
    goVarImm b (Int64.ofBitVec (ca.signExtend 64))
  | .sub (.bits _), (.var a, .imm cb, ()) =>
    goVarImm a (Int64.ofBitVec ((-cb).signExtend 64))
  | _, _ => none

/-- Lower `add (mul x y) z`, `add z (mul x y)`, or `sub z (mul x y)` at width `32`/`64` via
`I.gpr.mulAdd?` (`MADD` / `MSUB`), or constant-multiply `lea` fusion via `tryMulLea`,
returning `(code, clob, zeroUpper32)`. -/
def tryMulAdd (I : Isa) (st : SymState I) {sig ts : List Ty}
    (code : OpCode sig ts) (args : Tup (Arg VNat) sig)
    (dsts : Tup (PDst I.Reg I.VReg I.Cond) ts) :
    Option (List I.Directive × FlagMask × Bool) :=
  match sig, ts, code, dsts with
  | _, _, .add (.bits w), (.gpr rd, ()) =>
    if !(Nat.beq w 32 || Nat.beq w 64) then none
    else
      let regRes := match I.gpr.mulAdd?, args with
        | some mulAddFn, (.var a, .var b, ()) =>
          let go (mVar accVar : Nat) : Option (List I.Directive × FlagMask × Bool) :=
            match st.defs.find? mVar with
            | some (.mulVarVar w' x y) =>
              if Nat.beq w' w then
                (findGprFor I true st.regs (.var x)).bind fun rx =>
                  (findGprFor I true st.regs (.var y)).bind fun ry =>
                    (findGprFor I true st.regs (.var accVar)).bind fun ra =>
                      (mulAddFn w false rx ry ra rd).map fun (c, cl) =>
                        (c, cl, Nat.beq w 32 && I.gpr.zeroUpper32MulAdd)
              else none
            | _ => none
          go a b <|> go b a
        | _, _ => none
      regRes <|> tryMulLea I st w (.add (.bits w)) args rd
  | _, _, .sub (.bits w), (.gpr rd, ()) =>
    if !(Nat.beq w 32 || Nat.beq w 64) then none
    else
      let regRes := match I.gpr.mulAdd?, args with
        | some mulAddFn, (.var a, .var b, ()) =>
          match st.defs.find? b with
          | some (.mulVarVar w' x y) =>
            if Nat.beq w' w then
              (findGprFor I true st.regs (.var x)).bind fun rx =>
                (findGprFor I true st.regs (.var y)).bind fun ry =>
                  (findGprFor I true st.regs (.var a)).bind fun ra =>
                    (mulAddFn w true rx ry ra rd).map fun (c, cl) =>
                      (c, cl, Nat.beq w 32 && I.gpr.zeroUpper32MulAdd)
            else none
          | _ => none
        | _, _ => none
      regRes <|> tryMulLea I st w (.sub (.bits w)) args rd
  | _, _, _, _ => none

/-! ## GPR-Preferred Immediate Operands (`OPT-7c`) -/

def tryFlag (I : Isa) (R : List (SymArg × RegLoc I.Reg I.VReg I.Cond)) (pref : List I.Cond)
    {α : Type} (sa : SymArg) (k : I.Cond → Option α) : Option α :=
  (pref.findSome? fun c =>
    if R.any (fun (sa', rl) => symArgEq sa' sa && regLocEq rl (.flag c)) then k c else none) <|>
  (R.findSome? fun (sa', rl) =>
    match rl with | .flag c => if symArgEq sa' sa then k c else none | _ => none)

def tryGpr (I : Isa) (R : List (SymArg × RegLoc I.Reg I.VReg I.Cond)) {α : Type}
    (sa : SymArg) (k : I.Reg → Option α) : Option α :=
  R.findSome? fun (sa', rl) =>
    match rl with
    | .gpr r | .gprZ r =>
      if !(I.frame.scratch.contains r) && symArgMatchesGpr sa' sa then k r else none
    | _ => none

def tryVec (I : Isa) (R : List (SymArg × RegLoc I.Reg I.VReg I.Cond)) {α : Type}
    (sa : SymArg) (k : I.VReg → Option α) : Option α :=
  R.findSome? fun (sa', rl) =>
    match rl with
    | .vec v => if !(I.vec.vecScratch.contains v) && symArgEq sa' sa then k v else none
    | _ => none

/-- `tryArg`, consulting `preferReg` on `.bits n, .imm c` to try a live GPR before inline imm. -/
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
  | .pair a b, .var x =>
    tryVec I st.regs (.var x) (fun v => k (.vec v)) <|>
      match st.defs.find? x, vecWidth? I (.pair a b) with
      | some (.vecConst w c), some wt =>
        if slotWidthEq w wt then tryVec I st.regs (.immVec w c) (fun v => k (.vec v))
        else none
      | _, _ => none
  | .float _, .var x => tryVec I st.regs (.var x) (fun v => k (.vec v))
  | .pair a b, .imm c =>
    k (.imm c) <|> match vecWidth? I (.pair a b) with
      | none => none
      | some w =>
        tryVec I st.regs (.immVec w ((toBits (.pair a b) c).setWidth 512)) (fun v => k (.vec v))
  | .float f, .imm c =>
    k (.imm c) <|> match vecWidth? I (.float f) with
      | none => none
      | some w =>
        tryVec I st.regs (.immVec w ((toBits (.float f) c).setWidth 512)) (fun v => k (.vec v))

/-- `pickPArgs` variant consulting `I.gpr.prefersRegImm` for argument `idx` (onwards) of `code`. -/
def pickPArgsCode (I : Isa) (st : SymState I) (pref : List I.Cond) {sig₀ rs₀ : List Ty}
    (code : OpCode sig₀ rs₀) {α : Type} (idx : Nat) :
    {sig : List Ty} → Tup (Arg VNat) sig →
    (Tup (PArg I.Reg I.VReg I.Cond) sig → Option α) → Option α
  | [], (), k => k ()
  | t :: _, (a, as), k =>
    let pReg := match t, a with
      | .bits n, .imm c => I.gpr.prefersRegImm code idx n (c.setWidth 64)
      | _, _ => false
    tryArgPref I st pref pReg t a fun pa =>
      pickPArgsCode I st pref code (idx + 1) as fun pas => k (pa, pas)

/-! ## Factored Helpers from `Rega.lean` -/

def saveCsList (I : Isa) (base : Nat) : List I.Reg → List I.Directive
  | [] => [] | r :: rs => I.frame.slotSt base r ++ saveCsList I (base + 1) rs

def restoreCsList (I : Isa) (base : Nat) : List I.Reg → List I.Directive
  | [] => [] | r :: rs => I.frame.slotLd r base ++ restoreCsList I (base + 1) rs

def saveCs (I : Isa) (base : Nat) (rs : List I.Reg) : List I.Directive :=
  saveCsList I base rs

def restoreCs (I : Isa) (base : Nat) (rs : List I.Reg) : List I.Directive :=
  restoreCsList I base rs

def recordAddVarImm (defs : Trie DefFact) (x : Nat) (c : BitVec 64) : DefFact :=
  match defs.find? x with
  | some (.imm64 c0) => .imm64 (c0 + c)
  | some (.addImm64 b d) => .addImm64 b (d + c)
  | some (.scaleOff idx sh d) => .scaleOff idx sh (d + c)
  | some (.addrSum b idx sh d) =>
    if Nat.beq sh 0 then .addImm64 x c
    else .addrSum b idx sh (d + c)
  | _ => .addImm64 x c

def recordAddScale (defs : Trie DefFact) (dfx : DefFact) (dfy? : Option DefFact) (y : Nat) :
    Option DefFact :=
  match dfx with
  | .scaleOff idx sh d1 =>
    if Nat.ble sh 3 then
      match dfy? with
      | some (.addImm64 b d2) =>
        if isScaledAddrSum defs b then some (.addrSum y idx sh d1)
        else some (.addrSum b idx sh (d1 + d2))
      | _ => some (.addrSum y idx sh d1)
    else none
  | _ => none

def recordAddBase (dfx : DefFact) (y : Nat) (dfy? : Option DefFact) : Option DefFact :=
  match dfx with
  | .addImm64 b d1 =>
    match dfy? with
    | some (.addImm64 b2 d2) => some (.addrSum b b2 0 (d1 + d2))
    | _ => some (.addrSum b y 0 d1)
  | _ => none

def recordAddVarVar (defs : Trie DefFact) (x y : Nat) : DefFact :=
  let dfx? := defs.find? x
  let dfy? := defs.find? y
  match dfx?, dfy? with
  | some (.imm64 c), _ => recordAddVarImm defs y c
  | _, some (.imm64 c) => recordAddVarImm defs x c
  | _, _ =>
    let s1 := dfx?.bind (recordAddScale defs · dfy? y)
    let s2 := dfy?.bind (recordAddScale defs · dfx? x)
    let b1 := dfx?.bind (recordAddBase · y dfy?)
    let b2 := dfy?.bind (recordAddBase · x dfx?)
    (s1 <|> s2 <|> b1 <|> b2).getD (.addrSum x y 0 0)

def recordRmwBin (w : Nat) (op : RmwOp) (a b : Arg VNat (.bits w)) : Option DefFact :=
  if !Nat.ble w 64 then none
  else match a, b with
    | .var x, .var y => some (.binVarVar w op x y)
    | .var x, .imm c => some (.binVarImm w op x (c.setWidth 64))
    | .imm c, .var y => if op.isComm then some (.binVarImm w op y (c.setWidth 64)) else none
    | _, _ => none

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

def recordDef (defs : Trie DefFact) :
    {sig rs : List Ty} → OpCode sig rs → Tup (Arg VNat) sig → Option DefFact
  | _, _, .add (.bits n), (a, b, ()) =>
    if !Nat.beq n 64 then recordRmwBin n .add a b
    else match a, b with
      | .var x, .imm c | .imm c, .var x => some (recordAddVarImm defs x (c.setWidth 64))
      | .var x, .var y => some (recordAddVarVar defs x y)
      | _, _ => none
  | _, _, .sub (.bits n), (a, b, ()) =>
    match a, b with
    | .var x, .imm c =>
      if Nat.beq n 64 then some (recordAddVarImm defs x (-(c.setWidth 64)))
      else recordRmwBin n .sub (.var x) (.imm c)
    | _, _ => recordRmwBin n .sub a b
  | _, _, .or  (.bits n), (a, b, ()) => recordRmwBin n .or a b
  | _, _, .xor (.bits n), (a, b, ()) => recordRmwBin n .xor a b
  | _, _, .shl (.bits n), (.var x, .imm k, ()) =>
    let kn := k.toNat
    if Nat.beq n 64 then
      if !Nat.blt kn 64 then none else
        match defs.find? x with
        | some (.imm64 c0) => some (.imm64 (c0 <<< kn))
        | some (.addImm64 b d) => some (.scaleOff b kn (d <<< kn))
        | some (.scaleOff idx sh d) =>
          if Nat.blt (sh + kn) 64 then some (.scaleOff idx (sh + kn) (d <<< kn)) else none
        | _ => some (.scaleOff x kn 0)
    else if Nat.ble n 64 && Nat.blt 0 n && Nat.blt kn n then
      some (.shlVarImm n x kn)
    else none
  | _, _, .lshr (.bits n), (.var x, .imm k, ()) => recordShiftImm n .lsr x k
  | _, _, .ashr (.bits n), (.var x, .imm k, ()) => recordShiftImm n .asr x k
  | _, _, .copy (.bits n), (.imm c, ()) =>
    if Nat.beq n 64 then some (.imm64 (c.setWidth 64)) else none
  | _, _, .copy (.bits n), (.var x, ()) =>
    if Nat.beq n 64 then
      match defs.find? x with
      | some d => if d.isAddr then some d else some (.addImm64 x 0)
      | none => some (.addImm64 x 0)
    else none
  | _, _, .and (.bits n), (a, b, ()) =>
    if !Nat.ble n 64 then none else match a, b with
      | .var x, .var y => some (.andVarVar n x y)
      | .var x, .imm c | .imm c, .var x => some (.andVarImm n x (c.setWidth 64))
      | _, _ => none
  | _, _, .sext m n, (.var x, ()) =>
    if Nat.blt 0 m && Nat.blt m n && Nat.ble n 64 then some (.sextVar m n x) else none
  | _, _, .zext m n, (.var x, ()) =>
    if Nat.blt 0 m && Nat.blt m n && Nat.ble n 64 then some (.zextVar m n x) else none
  | _, _, .trunc m n, (.var x, ()) =>
    if Nat.blt 0 n && Nat.blt n m && Nat.ble m 64 then some (.truncVar m n x) else none
  | _, _, .mul (.bits n), (a, b, ()) =>
    match a, b with
    | .var x, .var y =>
      if Nat.beq n 32 || Nat.beq n 64 then some (.mulVarVar n x y) else none
    | .var x, .imm c | .imm c, .var x =>
      recordMulVarImm n x (c.setWidth 64)
    | _, _ => none
  | _, _, .neg (.bits n), (.var x, ()) =>
    if Nat.ble n 64 then some (.negVar n x) else none
  | _, _, .not (.bits n), (.var x, ()) =>
    if Nat.ble n 64 then some (.binVarImm n .xor x (~~~0#64)) else none
  | _, _, .ofBool n, (.var b, ()) =>
    if Nat.blt 0 n && Nat.ble n 64 then some (.ofBoolVar n b) else none
  | _, _, _, _ => none

/-- Under `cse` (AArch64), return a subset `defs'` of `defs` that avoids unwrapping `.addImm64`
bases into non-zero-displacement `addrSum`/`scaleOff` chains, keeping hoisted `base + disp`
registers intact so indexed loads/stores lower to single-instruction `[base, idx, lsl/uxtw #sc]`. -/
def addrCseFilterDefs (defs : Trie DefFact) :
    {sig rs : List Ty} → OpCode sig rs → Tup (Arg VNat) sig → Trie DefFact
  | _, _, .add (.bits 64), (.var x, .var y, ()) =>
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
    | some (.addImm64 _ d1), _ =>
      if d1 != 0#64 then .empty else defs
    | _, some (.addImm64 _ d2) =>
      if d2 != 0#64 then .empty else defs
    | _, _ => defs
  | _, _, .shl (.bits 64), (.var x, .imm _, ()) =>
    match defs.find? x with
    | some (.addImm64 _ d) => if d != 0#64 then .empty else defs
    | _ => defs
  | _, _, _, _ => defs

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
  match sig, rs, code, args with
  | _, _, .copy (.pair a b), (.imm c, ())
  | _, _, .declassify (.pair a b), (.imm c, ()) =>
    (vecWidth? I (.pair a b)).map (·, (toBits (.pair a b) c).setWidth 512)
  | _, _, .splat s (.pair a b), (.imm cs, ()) =>
    (vecWidth? I (.pair a b)).map
      (·, (toBits (.pair a b) (evalSplat s (.pair a b) cs)).setWidth 512)
  | _, _, _, _ => none

/-! ## Shared `tryArg`, `tryAddr`, and Scratch-Aware / Narrowing Lowering Helpers -/

@[reducible] def tryArg (I : Isa) (st : SymState I) (pref : List I.Cond) {α : Type}
    (t : Ty) (a : Arg VNat t) (k : PArg I.Reg I.VReg I.Cond t → Option α) : Option α :=
  tryArgPref I st pref false t a k

/-- Lookup a non-scratch live GPR holding some `.var p` whose `addrDefOf` is `.addrSum base idx`
with shift `sh` and displacement `d'` matching `d' == d` or `d' == 0` (`I.gpr.addrCse` reuse). -/
def findAddrCseGpr (I : Isa) (st : SymState I) (base idx sh : Nat) (d : BitVec 64) :
    Option (I.Reg × Int64) :=
  if !I.gpr.addrCse then none
  else
    st.regs.findSome? fun (sa', rl) =>
      match sa', rl with
      | .var p, .gpr r | .var p, .gprZ r =>
        if I.frame.scratch.contains r then none
        else match addrDefOf true st.defs p with
          | some (.addrSum b' i' sh' d') =>
            if Nat.beq b' base && Nat.beq i' idx && Nat.beq sh' sh &&
                (d' == d || d' == 0#64) then
              some (r, Int64.ofBitVec (d - d'))
            else none
          | _ => none
      | _, _ => none

def tryAddr (I : Isa) (st : SymState I) (vh : VariantHint) {α : Type}
    (a : Arg VNat i64) (k : AddrArg I.Reg → Option α) : Option α :=
  match a with
  | .imm c =>
    k (.imm c) <|>
      (findGprFor I true st.regs (.immBits 64 c)).bind fun r => k (.baseDisp r 0)
  | .var x =>
    let foldDisp := match vh, st.defs.find? x with
      | .disp off, some (.addImm64 base d) =>
        if d == off.toBitVec then
          (findGprFor I true st.regs (.var base)).bind fun rb => k (.baseDisp rb off)
        else none
      | _, _ => none
    foldDisp <|>
      ((findGprFor I true st.regs (.var x)).bind fun rx => k (.baseDisp rx 0)) <|>
      (match st.defs.find? x with
      | some (.addImm64 base d) =>
        (findGprFor I true st.regs (.var base)).bind fun rb =>
          k (.baseDisp rb (Int64.ofBitVec d))
      | some (.addrSum base idx sh d) =>
        ((findAddrCseGpr I st base idx sh d).bind fun (rp, off) => k (.baseDisp rp off)) <|>
        ((AddrScale.ofShift? sh).bind fun sc =>
          (findGprFor I true st.regs (.var base)).bind fun rb =>
            (findGprFor I true st.regs (.var idx)).bind fun ri =>
              k (.baseIdxDisp rb ri sc (Int64.ofBitVec d)))
      | some (.imm64 c) => k (.imm c)
      | _ => none) <|>
      match addrDefOf I.gpr.addrCse st.defs x with
      | some (.addrSum base idx sh d) =>
        ((findAddrCseGpr I st base idx sh d).bind fun (rp, off) => k (.baseDisp rp off)) <|>
        ((AddrScale.ofShift? sh).bind fun sc =>
          ((findGprFor I true st.regs (.var base)).bind fun rb =>
            (findGprFor I true st.regs (.var idx)).bind fun ri =>
              k (.baseIdxDisp rb ri sc (Int64.ofBitVec d))) <|>
          (if !I.addrZextGprZOnly then none else
            (zextAddrSumVar? st.defs base idx sh).bind fun (rbVar, ridxVar, _) =>
              (findGprFor I true st.regs (.var rbVar)).bind fun rb =>
                (findGprZFor I st.regs ridxVar).bind fun ri =>
                  k (.baseIdxDisp rb ri sc (Int64.ofBitVec d))))
      | _ => none

/-- Scratch-constant + scratch-address aware GPR load lowering. -/
def lowerLoadAddrScr (I : Isa) (st1 : SymState I) (vh : VariantHint) (t : Ty) (d : I.Reg)
    (a : Arg VNat i64) :
    Option (List I.Directive × FlagMask × List (I.Reg × BitVec 64) × Option (ScrAddr I.Reg)) :=
  let fb : Option (List I.Directive × FlagMask × List (I.Reg × BitVec 64)) :=
    (I.gpr.loadScr?.bind fun fn => tryAddr I st1 vh a (fn st1.scrConsts t d)) <|>
      (I.gpr.loadZextIdxScr?.bind fun fn => tryAddrZext I st1 a (fn st1.scrConsts t d)) <|>
      ((tryAddr I st1 vh a (I.gpr.load t d) <|>
        tryAddrZext I st1 a (I.gpr.loadZextIdx t d)).map fun (c, cl) => (c, cl, []))
  (I.gpr.loadAddrScr?.bind fun fn => tryAddr I st1 vh a (fn st1.scrConsts st1.scrAddr t d)) <|>
    (I.gpr.loadZextIdxAddrScr?.bind fun fn =>
      tryAddrZext I st1 a (fn st1.scrConsts st1.scrAddr t d)) <|>
    fb.map fun (c, cl, scr) => (c, cl, scr, none)

/-- Scratch-constant-aware GPR load lowering (`loadScr?`/`loadZextIdxScr?` with fallback). -/
def lowerLoadScr (I : Isa) (st1 : SymState I) (vh : VariantHint) (t : Ty) (d : I.Reg)
    (a : Arg VNat i64) : Option (List I.Directive × FlagMask × List (I.Reg × BitVec 64)) :=
  (lowerLoadAddrScr I st1 vh t d a).map fun (c, cl, scr, _) => (c, cl, scr)

/-- Scratch-constant + scratch-address aware GPR store lowering. -/
def lowerStoreAddrScr (I : Isa) (st1 : SymState I) (vh : VariantHint) (t : Ty)
    (pa : PArg I.Reg I.VReg I.Cond t) (a : Arg VNat i64) :
    Option (List I.Directive × FlagMask × List (I.Reg × BitVec 64) × Option (ScrAddr I.Reg)) :=
  let fb : Option (List I.Directive × FlagMask × List (I.Reg × BitVec 64)) :=
    (I.gpr.storeScr?.bind fun fn => tryAddr I st1 vh a (fn st1.scrConsts t pa)) <|>
      (I.gpr.storeZextIdxScr?.bind fun fn => tryAddrZext I st1 a (fn st1.scrConsts t pa)) <|>
      ((tryAddr I st1 vh a (I.gpr.store t pa) <|>
        tryAddrZext I st1 a (I.gpr.storeZextIdx t pa)).map fun (c, cl) => (c, cl, []))
  (I.gpr.storeAddrScr?.bind fun fn => tryAddr I st1 vh a (fn st1.scrConsts st1.scrAddr t pa)) <|>
    (I.gpr.storeZextIdxAddrScr?.bind fun fn =>
      tryAddrZext I st1 a (fn st1.scrConsts st1.scrAddr t pa)) <|>
    fb.map fun (c, cl, scr) => (c, cl, scr, none)

/-- Scratch-constant-aware GPR store lowering (`storeScr?`/`storeZextIdxScr?` with fallback). -/
def lowerStoreScr (I : Isa) (st1 : SymState I) (vh : VariantHint) (t : Ty)
    (pa : PArg I.Reg I.VReg I.Cond t) (a : Arg VNat i64) :
    Option (List I.Directive × FlagMask × List (I.Reg × BitVec 64)) :=
  (lowerStoreAddrScr I st1 vh t pa a).map fun (c, cl, scr, _) => (c, cl, scr)

/-- `true` when `code` is an integer comparison `.cmp` producing `.bool`. -/
def isCmpOp {sig rs : List Ty} (code : OpCode sig rs) : Bool :=
  match sig, code with
  | [.bits _, .bits _], .cmp _ (.bits _) .bool _ => true
  | _, _ => false

/-- Whether scalar `op` must bypass `opScr?` so flag-output specs
(`boolFlagOut?`/`aluZeroOut?`) hold. -/
def usePlainOp (I : Isa) {sig rs : List Ty} (code : OpCode sig rs)
    (pas : Tup (PArg I.Reg I.VReg I.Cond) sig)
    (dsts : Tup (PDst I.Reg I.VReg I.Cond) rs) : Bool :=
  match rs with
  | [.bool] =>
    match dsts with
    | (.gpr rd, ()) => !isCmpOp code && (I.gpr.boolFlagOut? code pas (.gpr rd)).isSome
    | _ => false
  | [.bits w] =>
    I.gpr.opAddrScr?.isNone && Nat.ble w 64 && (I.gpr.aluZeroOut? w code dsts.1).isSome
  | _ => false

/-- Scratch-constant + scratch-address aware scalar `op` lowering. -/
def lowerOpAddrScr (I : Isa) (st1 : SymState I) (vh : VariantHint) {sig rs : List Ty}
    (code : OpCode sig rs) (pas : Tup (PArg I.Reg I.VReg I.Cond) sig)
    (dsts : Tup (PDst I.Reg I.VReg I.Cond) rs) :
    Option (List I.Directive × FlagMask × List (I.Reg × BitVec 64) × Option (ScrAddr I.Reg)) :=
  if usePlainOp I code pas dsts then
    (I.gpr.op code pas dsts vh).map fun (c, cl) => (c, cl, [], none)
  else match I.gpr.opAddrScr? with
    | some fn => fn st1.scrConsts st1.scrAddr code pas dsts vh
    | none => match I.gpr.opScr? with
      | some fn => (fn st1.scrConsts code pas dsts vh).map fun (c, cl, s) => (c, cl, s, none)
      | none => (I.gpr.op code pas dsts vh).map fun (c, cl) => (c, cl, [], none)

/-- Scratch-constant-aware scalar `op` lowering (`opScr?` when present, else `op`). -/
def lowerOpScr (I : Isa) (st1 : SymState I) (vh : VariantHint) {sig rs : List Ty}
    (code : OpCode sig rs) (pas : Tup (PArg I.Reg I.VReg I.Cond) sig)
    (dsts : Tup (PDst I.Reg I.VReg I.Cond) rs) :
    Option (List I.Directive × FlagMask × List (I.Reg × BitVec 64)) :=
  (lowerOpAddrScr I st1 vh code pas dsts).map fun (c, cl, s, _) => (c, cl, s)

/-- Map a scalar `PDst` to its `RegLoc` (`gprZ` when `az = true`, rejecting `.vec`). -/
def carryDstRegLoc? {I : Isa} {t : Ty} (az : Bool) :
    PDst I.Reg I.VReg I.Cond t → Option (RegLoc I.Reg I.VReg I.Cond)
  | .gpr r => some (if az then .gprZ r else .gpr r)
  | .flag cc => some (.flag cc)
  | .vec _ => none

/-- Core helper for `tryCarryOpZ?` on a fixed `[.bits n, .bits n, .bool] → [.bits n, .bool]` op. -/
def carryOpZGo (I : Isa) (st1 : SymState I) (vh : VariantHint) (n : Nat)
    (code' : OpCode [.bits n, .bits n, .bool] [.bits n, .bool])
    (a b : Arg VNat (.bits n)) (cin : Arg VNat .bool)
    (d0 : PDst I.Reg I.VReg I.Cond (.bits n)) (d1 : PDst I.Reg I.VReg I.Cond .bool) :
    Option (List I.Directive × FlagMask × RegLoc I.Reg I.VReg I.Cond ×
      RegLoc I.Reg I.VReg I.Cond × Option I.Reg) :=
  I.gpr.opZ?.bind fun opZFn =>
    let pref := match d1 with | .flag cc => [cc] | _ => []
    pickPArgsCode I st1 pref (sig₀ := [.bits n, .bits n, .bool]) code' 0
        ((a, b, cin, ()) : Tup (Arg VNat) [.bits n, .bits n, .bool])
        fun (pas : Tup (PArg I.Reg I.VReg I.Cond) [.bits n, .bits n, .bool]) =>
      let (pa, pb, pcin, ()) := pas
      if !(tupArgVecs pas).isEmpty then none
      else
        let dsts' : Tup (PDst I.Reg I.VReg I.Cond) [.bits n, .bool] := (d0, d1, ())
        let allZ := I.gpr.zeroExtOpZ code' pas dsts'
        (carryDstRegLoc? allZ d0).bind fun rl0 =>
          (carryDstRegLoc? allZ d1).bind fun rl1 =>
            let zCin? : Option I.Reg := match cin, pcin with
              | .var xc, .gpr rc =>
                if holdsVarGprZ I st1.regs xc rc &&
                    !(pa.gprs.contains rc) && !(pb.gprs.contains rc) then
                  some rc
                else none
              | _, _ => none
            let isZ : I.Reg → Bool := match zCin? with
              | some rc => (· == rc)
              | none => fun _ => false
            let z32? : Option I.Reg := match d0 with
              | .gpr r => if allZ && Nat.beq n 32 then some r else none
              | _ => none
            (opZFn isZ code' pas dsts' vh).map fun (c, clob) =>
              (c, clob, rl0, rl1, z32?)

/-- Lower `addc n` / `subb n` via `I.gpr.opZ?` using `.gprZ` carry-in when available, returning
`(code, clob, rl0, rl1, z32Reg?)` where `rl0`/`rl1` are `.gprZ` when `I.gpr.zeroExtOpZ` holds. -/
def tryCarryOpZ? (I : Isa) (st1 : SymState I) (vh : VariantHint)
    {sig ts : List Ty} (code : OpCode sig ts) (args : Tup (Arg VNat) sig)
    (dsts : Tup (PDst I.Reg I.VReg I.Cond) ts) :
    Option (List I.Directive × FlagMask × RegLoc I.Reg I.VReg I.Cond ×
      RegLoc I.Reg I.VReg I.Cond × Option I.Reg) :=
  match sig, ts, code, args, dsts with
  | _, _, .addc n, (a, b, cin, ()), (d0, d1, ()) =>
    carryOpZGo I st1 vh n (.addc n) a b cin d0 d1
  | _, _, .subb n, (a, b, bin, ()), (d0, d1, ()) =>
    carryOpZGo I st1 vh n (.subb n) a b bin d0 d1
  | _, _, _, _, _ => none

/-- Fuse `.trunc m n` of an elided `.load (.bits m)` (`memDefs`) into a narrow `.bits n` load. -/
def tryLoadTrunc (I : Isa) (st : SymState I) (vh : VariantHint) {sig ts : List Ty}
    (code : OpCode sig ts) (args : Tup (Arg VNat) sig)
    (dsts : Tup (PDst I.Reg I.VReg I.Cond) ts) :
    Option (List I.Directive × FlagMask × Bool × Bool × List (I.Reg × BitVec 64) ×
      Option (ScrAddr I.Reg)) :=
  match sig, ts, code, args, dsts with
  | _, _, .trunc m n, (.var x, ()), (.gpr rd, ()) =>
    if !((Nat.beq m 16 || Nat.beq m 32 || Nat.beq m 64) &&
        (Nat.beq n 8 || Nat.beq n 16 || Nat.beq n 32) && Nat.blt n m && isGprTy I (.bits n)) then
      none
    else match st.memDefs.find? x with
      | some (.bits m', addr) =>
        if Nat.beq m' m then
          (lowerLoadAddrScr I st vh (.bits n) rd addr).map fun (c, cl, scr, sa) =>
            let isZ32 := Nat.beq n 32 && I.gpr.zeroUpper32Load
            (c, cl, I.gpr.zeroExtLoad || isZ32, isZ32, scr, sa)
        else none
      | _ => none
  | _, _, _, _, _ => none

/-- Lower dead-low `umulw`/`smulw` via `I.gpr.mulHi?`, targeting `h.dest.find? (nv + 1)`. -/
def tryMulHi (I : Isa) (h : I.Hints) (st1 : SymState I) (nv : Nat)
    {sig ts : List Ty} (code : OpCode sig ts) (args : Tup (Arg VNat) sig) :
    Option (List I.Directive × FlagMask × I.Reg) :=
  match I.gpr.mulHi?, sig, ts, code, args with
  | some fn, _, _, .umulw n, (a, b, ()) =>
    match h.dest.find? (nv + 1) with
    | some (.gpr dhi) =>
      if isAllocGpr I h.saved dhi && isGprTy I (.bits n) then
        tryArg I st1 [] (.bits n) a fun pa =>
          tryArg I st1 [] (.bits n) b fun pb =>
            (fn false n pa pb dhi).map fun (c, cl) => (c, cl, dhi)
      else none
    | _ => none
  | some fn, _, _, .smulw n, (a, b, ()) =>
    match h.dest.find? (nv + 1) with
    | some (.gpr dhi) =>
      if isAllocGpr I h.saved dhi && isGprTy I (.bits n) then
        tryArg I st1 [] (.bits n) a fun pa =>
          tryArg I st1 [] (.bits n) b fun pb =>
            (fn true n pa pb dhi).map fun (c, cl) => (c, cl, dhi)
      else none
    | _ => none
  | _, _, _, _, _ => none

def truncArgBits {n : Nat} (m : Nat) : Arg VNat (.bits n) → Arg VNat (.bits m)
  | .var y => .var y
  | .imm c => .imm (c.truncate m)

/-- Empty-scratch compare lowering (using `opScr? []` when present, else `op`). -/
def cmpOpEmptyScr (I : Isa) (vh : VariantHint) (co : CmpOp) (w : Nat)
    (pa pb : PArg I.Reg I.VReg I.Cond (.bits w)) (pd : PDst I.Reg I.VReg I.Cond .bool) :
    Option (List I.Directive × FlagMask) :=
  match I.gpr.opScr? with
  | some fn => (fn [] (.cmp co (.bits w)) (pa, pb, ()) (pd, ()) vh).map fun (d, cl, _) => (d, cl)
  | none => I.gpr.op (.cmp co (.bits w)) (pa, pb, ()) (pd, ()) vh

/-- Canonical zero-extension flag check for widened/extended compares. -/
def zeroExtCmpEff (I : Isa) (co : CmpOp) (w : Nat)
    (pa pb : PArg I.Reg I.VReg I.Cond (.bits w)) (pd : PDst I.Reg I.VReg I.Cond .bool) : Bool :=
  I.gpr.zeroExtOp (.cmp co (.bits w) .bool rfl) (pa, pb, ()) (pd, ()) &&
    (I.gpr.opScr?.isSome || (I.gpr.cmpFlagsOut? co w pa pb pd).isNone)

/-- Exact zero-extension predicate matching `Rega.zeroExtOpEff` for scalar ops. -/
def zeroExtOpEff (I : Isa) {sig rs : List Ty} (code : OpCode sig rs)
    (pas : Tup (PArg I.Reg I.VReg I.Cond) sig) (dsts : Tup (PDst I.Reg I.VReg I.Cond) rs) : Bool :=
  I.gpr.zeroExtOp code pas dsts &&
    match sig, rs, code, pas, dsts with
    | [.bits w, .bits _], [.bool], .cmp co (.bits _) .bool _, (pa, pb, ()), (pd, ()) =>
      (I.gpr.opScr?.isSome || (I.gpr.cmpFlagsOut? co w pa pb pd).isNone) &&
      (match pd with
        | .gpr _ => (I.gpr.boolFlagOut? (.cmp co (.bits w) .bool rfl) (pa, pb, ()) pd).isNone
        | _ => true)
    | _, [.bool], c, ps, (pd, ()) =>
      match pd with
      | .gpr _ => (I.gpr.boolFlagOut? c ps pd).isNone
      | _ => true
    | _, [.bits w], c, _, (pd, ()) =>
      !Nat.ble w 64 || (I.gpr.aluZeroOut? w c pd).isNone
    | _, _, _, _, _ => true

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
  match a, b with
  | .var y, .imm c2 =>
    match st.subZext.find? y with
    | some (m', c1) =>
      if Nat.beq m' m && widenSubZextOk co m c1 c2 then
        tryGpr I st.regs (.var y) fun ry => some (.gpr ry, .imm (c2.setWidth 32))
      else none
    | _ => none
  | .imm c2, .var y =>
    match st.subZext.find? y with
    | some (m', c1) =>
      if Nat.beq m' m && widenSubZextOk co.swap m c1 c2 then
        tryGpr I st.regs (.var y) fun ry => some (.imm (c2.setWidth 32), .gpr ry)
      else none
    | _ => none
  | _, _ => none

/-- Record `(m, c)` when `sub (.bits m) (.var x) (.imm c)` lowers from canonical `.gprZ` `x`. -/
def subGprZFact? (I : Isa) (st : SymState I) (vh : VariantHint) {sig ts : List Ty}
    (code : OpCode sig ts) (args : Tup (Arg VNat) sig)
    (dsts : Tup (PDst I.Reg I.VReg I.Cond) ts) : Option (Nat × BitVec 64) :=
  if !I.gpr.widenZextCmp then none
  else match sig, ts, code with
    | _, _, .sub (.bits m) =>
      match args, dsts with
      | (.var x, .imm c, ()), (.gpr rd, ()) =>
        if (Nat.beq m 8 || Nat.beq m 16) && Nat.blt c.toNat 4096 &&
            !I.gpr.prefersRegImm (.sub (.bits m)) 1 m (c.setWidth 64) then
          match tryGpr I st.regs (.var x) some with
          | some rx =>
            if holdsVarGprZ I st.regs x rx &&
                (I.gpr.aluZeroOut? m (.sub (.bits m)) (.gpr rd)).isNone &&
                (lowerOpAddrScr I st vh (.sub (.bits m)) (.gpr rx, .imm c, ())
                  (.gpr rd, ())).isSome &&
                !zeroExtOpEff I (.sub (.bits m)) (.gpr rx, .imm c, ()) (.gpr rd, ()) then
              some (m, c.setWidth 64)
            else none
          | none => none
        else none
      | _, _ => none
    | _, _, _ => none

def tryTestMemVar (I : Isa) (st : SymState I) (neg : Bool) (n x : Nat)
    (other : Arg VNat (.bits n)) (pd : PDst I.Reg I.VReg I.Cond .bool) :
    Option (List I.Directive × FlagMask) :=
  let direct := match st.memDefs.find? x with
    | some (.bits m, addr) =>
      if Nat.beq m n then
        tryArg I st [] (.bits n) other fun pb =>
          tryAddr I st .default addr (fun aa => I.gpr.testMem n neg aa pb pd) <|>
          (I.gpr.testMemZextIdx?.bind fun fn =>
            tryAddrZext I st addr (fun rb ri sc d => fn n neg rb ri sc d pb pd))
      else none
    | _ => none
  direct <|>
    match st.defs.find? x with
    | some (.zextVar m n' u) =>
      if Nat.beq n' n && Nat.blt 0 m && Nat.blt m n then
        match st.memDefs.find? u with
        | some (.bits m', addr) =>
          if Nat.beq m' m then
            tryArg I st [] (.bits m) (truncArgBits m other) fun pb =>
              tryAddr I st .default addr (fun aa => I.gpr.testMem m neg aa pb pd) <|>
              (I.gpr.testMemZextIdx?.bind fun fn =>
                tryAddrZext I st addr (fun rb ri sc d => fn m neg rb ri sc d pb pd))
          else none
        | _ => none
      else none
    | some (.sextVar m n' u) =>
      if Nat.beq n' n && Nat.blt 0 m && Nat.blt m n then
        match other with
        | .imm c =>
          if (c.truncate m).zeroExtend n == c then
            match st.memDefs.find? u with
            | some (.bits m', addr) =>
              if Nat.beq m' m then
                let pb : PArg I.Reg I.VReg I.Cond (.bits m) := .imm (c.truncate m)
                tryAddr I st .default addr (fun aa => I.gpr.testMem m neg aa pb pd) <|>
                (I.gpr.testMemZextIdx?.bind fun fn =>
                  tryAddrZext I st addr (fun rb ri sc d => fn m neg rb ri sc d pb pd))
              else none
            | _ => none
          else none
        | _ => none
      else none
    | _ => none

def tryTestGprZext (I : Isa) (st : SymState I) (neg : Bool) (n x : Nat)
    (other : Arg VNat (.bits n)) (pd : PDst I.Reg I.VReg I.Cond .bool) :
    Option (List I.Directive × FlagMask) :=
  match st.defs.find? x with
  | some (.zextVar m n' u) =>
    if Nat.beq n' n && Nat.blt 0 m && Nat.blt m n && I.supportsTestMem (.bits m) then
      tryArg I st [] (.bits m) (.var u) fun pa =>
        tryArg I st [] (.bits m) (truncArgBits m other) fun pb =>
          I.gpr.testOp m neg pa pb pd
    else none
  | some (.sextVar m n' u) =>
    if Nat.beq n' n && Nat.blt 0 m && Nat.blt m n && I.supportsTestMem (.bits m) then
      match other with
      | .imm c =>
        if (c.truncate m).zeroExtend n == c then
          tryArg I st [] (.bits m) (.var u) fun pa =>
            I.gpr.testOp m neg pa (.imm (c.truncate m)) pd
        else none
      | _ => none
    else none
  | _ => none

def extCmpMemRes (I : Isa) (co : CmpOp) (pd : PDst I.Reg I.VReg I.Cond .bool)
    (d : List I.Directive) (cl : FlagMask) : List I.Directive × FlagMask × Option I.Cond :=
  let ex := match pd with
    | .gpr _ => (I.gpr.cmpMemFlagsOut? co pd).bind fun lf =>
      I.gpr.condOfCmp? (if lf then co else co.swap)
    | _ => none
  (d, cl, ex)

def tryCmpMemVar (I : Isa) (st : SymState I) (co : CmpOp) (n x : Nat)
    (other : Arg VNat (.bits n)) (pd : PDst I.Reg I.VReg I.Cond .bool) :
    Option (List I.Directive × FlagMask) :=
  match st.memDefs.find? x with
  | some (.bits m, addr) =>
    if Nat.beq m n then
      tryArg I st [] (.bits n) other fun pb =>
        tryAddr I st .default addr (fun aa => I.gpr.cmpMem co n aa pb pd) <|>
        tryAddrZext I st addr (fun rb ri sc d => I.gpr.cmpMemZextIdx co n rb ri sc d pb pd)
    else none
  | _ => none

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
  match sig, ts, code, args, dsts with
  | _, _, .sext m n, (.var x, ()), (.gpr rd, ()) =>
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
    | _ => none
  | _, _, _, _, _ => none

def isStdBitWidth (n : Nat) : Bool :=
  Nat.beq n 8 || Nat.beq n 16 || Nat.beq n 32 || Nat.beq n 64

/-- Try lowering `code` with one elided heap-load operand via `I.gpr.aluMem`. -/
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
            tryArg I st [] (.bits n) other fun pb =>
              I.gpr.aluMem n code memRhs aa pb rd
        else none
      | _ => none
    let res :=
      (if allowLhs then match a with | .var x => trySide false x b | _ => none else none) <|>
      (match b with | .var y => trySide true y a | _ => none)
    res.map fun (c, cl) => (c, cl, Nat.beq n 32 && I.gpr.zeroUpper32AluMem)

/-- Lower binary arithmetic/logic `op` with one elided heap-load operand via `I.gpr.aluMem`. -/
def tryAluMemVar (I : Isa) (st : SymState I) {sig ts : List Ty}
    (code : OpCode sig ts) (args : Tup (Arg VNat) sig)
    (dsts : Tup (PDst I.Reg I.VReg I.Cond) ts) :
    Option (List I.Directive × FlagMask × Bool) :=
  match sig, ts, code, args, dsts with
  | _, _, .add (.bits n), (a, b, ()), (.gpr rd, ()) =>
    tryAluMemSide I st true n (.add (.bits n)) a b rd
  | _, _, .sub (.bits n), (a, b, ()), (.gpr rd, ()) =>
    tryAluMemSide I st false n (.sub (.bits n)) a b rd
  | _, _, .mul (.bits n), (a, b, ()), (.gpr rd, ()) =>
    tryAluMemSide I st true n (.mul (.bits n)) a b rd
  | _, _, .and (.bits n), (a, b, ()), (.gpr rd, ()) =>
    tryAluMemSide I st true n (.and (.bits n)) a b rd
  | _, _, .or  (.bits n), (a, b, ()), (.gpr rd, ()) =>
    tryAluMemSide I st true n (.or  (.bits n)) a b rd
  | _, _, .xor (.bits n), (a, b, ()), (.gpr rd, ()) =>
    tryAluMemSide I st true n (.xor (.bits n)) a b rd
  | _, _, _, _, _ => none
end Rega
end LeanQbe.T
