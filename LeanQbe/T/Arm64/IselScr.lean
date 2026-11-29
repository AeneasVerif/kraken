module

public import LeanQbe.T.Arm64.IselCore

/-!
# AArch64 Wave 6.2-A Scratch-Constant, Zext & `mulHi` Lowering (`Arm64.IselScr`)

Implements the opt-in `GprIsa` hooks for:
* `OPT-7b` intra-block scratch-constant reuse (`armStoreScr`, `armStoreZextIdxScr`,
  `armLoadScr`, `armLoadZextIdxScr`, `armBinOpScr`, `armCmpOpScr`, `armSelectOpScr`);
* `OPT-7c` immediate-to-GPR / loop-constant preference (`armPreferRegImm`,
  `armPreferStoreRegImm`);
* `OPT-10a` canonical 64-bit zero-extension oracle (`armZeroExtOp`);
* `OPT-10c` dead-low `umulw`/`smulw` high-product lowering (`armMulHi`).
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.Arm64

open LeanQbe.T

/-! ## 1. Scratch-Constant Cache Helpers (`OPT-7b`) -/

/-- Drop scratch-constant cache entries whose register appears in `gClob`. -/
def armKillScr (gClob : List Reg) (scr : List (Reg × BitVec 64)) : List (Reg × BitVec 64) :=
  scr.filter fun (r, _) => !gClob.contains r

/-- `true` iff `scr` currently maps `.reg tmp` to exact 64-bit constant `c64`. -/
def armHasScr (scr : List (Reg × BitVec 64)) (tmp : XReg) (c64 : BitVec 64) : Bool :=
  scr.any fun (r, v) => r == .reg tmp && v == c64

/-- Record `.reg tmp ↦ c64` in `scr`, dropping any prior entry for `.reg tmp`. -/
def armSetScr (scr : List (Reg × BitVec 64)) (tmp : XReg) (c64 : BitVec 64) :
    List (Reg × BitVec 64) :=
  (.reg tmp, c64) :: armKillScr [.reg tmp] scr

/-- Materialize `c64` into `tmp`, emitting `[]` when `scr` already holds `.reg tmp ↦ c64`. -/
def armMovImmScr (scr : List (Reg × BitVec 64)) (tmp : XReg) (c64 : BitVec 64) :
    List Instr × List (Reg × BitVec 64) :=
  if armHasScr scr tmp c64 then ([], scr)
  else (armMovImmI tmp c64, armSetScr scr tmp c64)

/-- Scratch-aware `armArgInIns`, reusing `tmp` if already holding `c.setWidth 64`. -/
def armArgInScr (scr : List (Reg × BitVec 64)) (tmp : XReg) {n : Nat} :
    PArg Reg Empty ArmCond (.bits n) → Option (List Instr × XReg × List (Reg × BitVec 64))
  | .gpr (.reg r) => some ([], r, scr)
  | .gpr .SP => none
  | .imm c =>
    let (ins, scr') := armMovImmScr scr tmp (c.setWidth 64)
    some (ins, tmp, scr')

/-- Scratch-aware `armSetupAddrIns` (`setup.isEmpty` keeps `scr`; non-empty address setup via
`.imm` or non-scaled `.baseDisp (.reg _)` reuses `.X16`; `.SP` / idx-disp kills `.X16`). -/
def armSetupAddrScr (scr : List (Reg × BitVec 64)) (scale : Nat) :
    AddrArg Reg → List Instr × AddrExpr × List (Reg × BitVec 64)
  | .imm addr =>
    let (c, scr') := armMovImmScr scr .X16 addr
    (c, atReg .X16, scr')
  | .baseDisp (.reg rb) disp =>
    if disp == 0 then ([], atReg rb, scr)
    else if armFitsScaledOff scale disp then ([], armAtDisp rb disp, scr)
    else
      let (c, scr') := armMovImmScr scr .X16 disp.toBitVec
      (c, armAtIdx rb .X16, scr')
  | a =>
    let (setup, addr) := armSetupAddrIns scale a
    let scr' := if setup.isEmpty then scr else armKillScr [.reg .X16] scr
    (setup, addr, scr')

/-! ## 2. Scratch-Aware Store and Load Builders (`armStoreScr`, `armLoadScr`) -/

/-- Scratch-aware `armStoreValInIns`, reusing `.X17` across consecutive constant stores. -/
def armStoreValInScr (scr : List (Reg × BitVec 64)) :
    (t : Ty) → PArg Reg Empty ArmCond t → Option (List Instr × XRegOrXzr × List (Reg × BitVec 64))
  | .bool, .gpr (.reg r) => some ([], .reg r, scr)
  | .bool, .gpr .SP => some ([armIselMovToXI .X17 .SP], .reg .X17, armKillScr [.reg .X17] scr)
  | .bool, .imm false => some ([], .XZR, scr)
  | .bool, .imm true =>
    let (c, scr') := armMovImmScr scr .X17 1#64
    some (c, .reg .X17, scr')
  | .bool, .flag c => some ([armCset64I .X17 c], .reg .X17, armKillScr [.reg .X17] scr)
  | .bits _, .gpr (.reg r) => some ([], .reg r, scr)
  | .bits _, .gpr .SP => some ([armIselMovToXI .X17 .SP], .reg .X17, armKillScr [.reg .X17] scr)
  | .bits n, .imm c =>
    if c == 0#n then some ([], .XZR, scr)
    else
      let (ci, scr') := armMovImmScr scr .X17 (c.setWidth 64)
      some (ci, .reg .X17, scr')
  | _, _ => none

/-- Scratch-aware `armStore` (`Instr` builder). -/
def armStoreScrIns (scr : List (Reg × BitVec 64)) (t : Ty) (pa : PArg Reg Empty ArmCond t)
    (a : AddrArg Reg) : Option (List Instr × FlagMask × List (Reg × BitVec 64)) := do
  let scale ← armMemScale t
  if !armAddrValid scale a then none
  else
    let (valSetup, rx, scr1) ← armStoreValInScr scr t pa
    let (addrSetup, addr, scr2) := armSetupAddrScr scr1 scale a
    let dir ← armStoreDirI t rx addr
    some (valSetup ++ addrSetup ++ [dir], maskNone, scr2)

/-- Scratch-aware `armStore` returning clean directives, flags, and updated scratch cache. -/
def armStoreScr (scr : List (Reg × BitVec 64)) (t : Ty) (pa : PArg Reg Empty ArmCond t)
    (a : AddrArg Reg) : Option (List Directive × FlagMask × List (Reg × BitVec 64)) :=
  (armStoreScrIns scr t pa a).map fun (c, cl, scr') => (emitClean c, cl, scr')

/-- Scratch-aware `armStoreZextIdx` (`Instr` builder). -/
def armStoreZextIdxScrIns (scr : List (Reg × BitVec 64)) (t : Ty) (pa : PArg Reg Empty ArmCond t)
    (base idx : Reg) (sc : AddrScale) (disp : Int64) :
    Option (List Instr × FlagMask × List (Reg × BitVec 64)) := do
  let scale ← armMemScale t
  let (addrSetup, addr) ← armSetupAddrZextIns scale base idx sc disp
  let scr1 := if addrSetup.isEmpty then scr else armKillScr [.reg .X16] scr
  let (valSetup, rx, scr2) ← armStoreValInScr scr1 t pa
  let dir ← armStoreDirI t rx addr
  some (valSetup ++ addrSetup ++ [dir], maskNone, scr2)

/-- Scratch-aware `armStoreZextIdx`. -/
def armStoreZextIdxScr (scr : List (Reg × BitVec 64)) (t : Ty) (pa : PArg Reg Empty ArmCond t)
    (base idx : Reg) (sc : AddrScale) (disp : Int64) :
    Option (List Directive × FlagMask × List (Reg × BitVec 64)) :=
  (armStoreZextIdxScrIns scr t pa base idx sc disp).map fun (c, cl, scr') => (emitClean c, cl, scr')

/-- Scratch-aware `armLoad` (`Instr` builder). -/
def armLoadScrIns (scr : List (Reg × BitVec 64)) (t : Ty) (rd : Reg) (a : AddrArg Reg) :
    Option (List Instr × FlagMask × List (Reg × BitVec 64)) := do
  let scale ← armMemScale t
  if !armAddrValid scale a then none
  else
    let (setup, addr, scr1) := armSetupAddrScr scr scale a
    let (ci, cl) ← armLoadTailIns t rd setup addr
    let scrOut := match rd with | .reg _ => scr1 | .SP => armKillScr [.reg .X16] scr1
    some (ci, cl, scrOut)

/-- Scratch-aware `armLoad`. -/
def armLoadScr (scr : List (Reg × BitVec 64)) (t : Ty) (rd : Reg) (a : AddrArg Reg) :
    Option (List Directive × FlagMask × List (Reg × BitVec 64)) :=
  (armLoadScrIns scr t rd a).map fun (c, cl, scr') => (emitClean c, cl, scr')

/-- Scratch-aware `armLoadZextIdx` (`Instr` builder). -/
def armLoadZextIdxScrIns (scr : List (Reg × BitVec 64)) (t : Ty) (rd base idx : Reg)
    (sc : AddrScale) (disp : Int64) : Option (List Instr × FlagMask × List (Reg × BitVec 64)) := do
  let scale ← armMemScale t
  let (setup, addr) ← armSetupAddrZextIns scale base idx sc disp
  let scr1 := if setup.isEmpty then scr else armKillScr [.reg .X16] scr
  let (ci, cl) ← armLoadTailIns t rd setup addr
  let scrOut := match rd with | .reg _ => scr1 | .SP => armKillScr [.reg .X16] scr1
  some (ci, cl, scrOut)

/-- Scratch-aware `armLoadZextIdx`. -/
def armLoadZextIdxScr (scr : List (Reg × BitVec 64)) (t : Ty) (rd base idx : Reg)
    (sc : AddrScale) (disp : Int64) :
    Option (List Directive × FlagMask × List (Reg × BitVec 64)) :=
  (armLoadZextIdxScrIns scr t rd base idx sc disp).map fun (c, cl, scr') => (emitClean c, cl, scr')

/-! ## 3. Scratch-Aware Binary ALU, Compare, and Select Builders (`armOpScr`) -/

/-- Scratch-aware `armMulRegImmIns`. -/
def armMulRegImmScrIns (scr : List (Reg × BitVec 64)) {n : Nat} (w : RegWidth) (d r : XReg)
    (imm : BitVec n) : List Instr × List (Reg × BitVec 64) :=
  if imm == 0#n then (armMovImmI d 0#64, scr)
  else if imm == ~~~0#n then ([armIselInsI (.SUB_s (zr d w) (xzr w) (sh r))], scr)
  else match armPow2Shift? imm with
    | some k =>
      let ins := if k == 0 then armIselInsI (.ORR_s (zr d w) (xzr w) (sh r))
        else armIselInsI (.UBFM (zr d w) (zr r w) ((w.bits - k) % w.bits) (w.bits - 1 - k))
      ([ins], scr)
    | none => match armPow2Plus1Shift? imm with
      | some k =>
        ([armIselInsI (.ADD_s (zr d w) (zr r w)
            { reg := zr r w, amount := Int64.ofNat k, shift := .LSL })], scr)
      | none =>
        let (ci, scr') := armMovImmScr scr .X17 (imm.setWidth 64)
        (ci ++ [armBinDirI .mul w d r .X17], scr')

/-- Scratch-aware `armBinOpIns`. -/
def armBinOpScrIns (scr : List (Reg × BitVec 64)) (k : ArmBinK) (n : Nat)
    (pa pb : PArg Reg Empty ArmCond (.bits n)) (d : XReg) :
    Option (List Instr × FlagMask × List (Reg × BitVec 64)) := do
  if ![8, 16, 32, 64].contains n then none
  else
    let w := armWidthOf n
    match k, pa, pb with
    | .add, .gpr (.reg ra), .imm cb =>
      match armAddSubImmI? false w d ra cb with
      | some dir => some ([dir], maskNone, scr)
      | none =>
        let (cb', rb, scr') ← armArgInScr scr .X17 pb
        some (cb' ++ [armBinDirI k w d ra rb], maskNone, scr')
    | .add, .imm ca, .gpr (.reg rb) =>
      match armAddSubImmI? false w d rb ca with
      | some dir => some ([dir], maskNone, scr)
      | none =>
        let (ca', ra, scr') ← armArgInScr scr .X16 pa
        some (ca' ++ [armBinDirI k w d ra rb], maskNone, scr')
    | .sub, .gpr (.reg ra), .imm cb =>
      match armAddSubImmI? true w d ra cb with
      | some dir => some ([dir], maskNone, scr)
      | none =>
        let (cb', rb, scr') ← armArgInScr scr .X17 pb
        some (cb' ++ [armBinDirI k w d ra rb], maskNone, scr')
    | .sub, .imm ca, .gpr (.reg rb) =>
      if ca == 0#n then
        some ([armIselInsI (.SUB_s (zr d w) (xzr w) (sh rb))], maskNone, scr)
      else if ca == ~~~0#n then
        some ([armIselInsI (.ORN_s (zr d w) (xzr w) (sh rb))], maskNone, scr)
      else
        let (ca', ra, scr') ← armArgInScr scr .X16 pa
        some (ca' ++ [armBinDirI k w d ra rb], maskNone, scr')
    | .mul, .gpr (.reg ra), .imm cb =>
      let (ci, scr') := armMulRegImmScrIns scr w d ra cb
      some (ci, maskNone, scr')
    | .mul, .imm ca, .gpr (.reg rb) =>
      let (ci, scr') := armMulRegImmScrIns scr w d rb ca
      some (ci, maskNone, scr')
    | .and, .gpr (.reg ra), .imm cb
    | .or, .gpr (.reg ra), .imm cb
    | .xor, .gpr (.reg ra), .imm cb =>
      let c64 := cb.setWidth 64
      if armIsValidLogicalImm w c64 then
        let dir ← armLogicImmDirI k w d ra (Int64.ofBitVec c64)
        some ([dir], maskNone, scr)
      else if (n == 8 || n == 16) && armIsValidLogicalImm .W32 (cb.signExtend 64) then
        let dir ← armLogicImmDirI k .W32 d ra (Int64.ofBitVec (cb.signExtend 64))
        some ([dir], maskNone, scr)
      else
        let (cb', rb, scr') ← armArgInScr scr .X17 pb
        some (cb' ++ [armBinDirI k w d ra rb], maskNone, scr')
    | .and, .imm ca, .gpr (.reg rb)
    | .or, .imm ca, .gpr (.reg rb)
    | .xor, .imm ca, .gpr (.reg rb) =>
      let c64 := ca.setWidth 64
      if armIsValidLogicalImm w c64 then
        let dir ← armLogicImmDirI k w d rb (Int64.ofBitVec c64)
        some ([dir], maskNone, scr)
      else if (n == 8 || n == 16) && armIsValidLogicalImm .W32 (ca.signExtend 64) then
        let dir ← armLogicImmDirI k .W32 d rb (Int64.ofBitVec (ca.signExtend 64))
        some ([dir], maskNone, scr)
      else
        let (ca', ra, scr') ← armArgInScr scr .X16 pa
        some (ca' ++ [armBinDirI k w d ra rb], maskNone, scr')
    | _, _, _ =>
      let (ca, ra, scr1) ← armArgInScr scr .X16 pa
      let (cb, rb, scr2) ← armArgInScr scr1 .X17 pb
      some (ca ++ cb ++ [armBinDirI k w d ra rb], maskNone, scr2)

/-- Scratch-aware `armSelectCondIns`. -/
def armSelectCondScrIns (scr : List (Reg × BitVec 64)) (n : Nat) (cond : ArmCond)
    (pa pb : PArg Reg Empty ArmCond (.bits n)) (d : XReg) :
    Option (List Instr × List (Reg × BitVec 64)) :=
  let w := armWidthOf n
  let mkSel (ra rb : XRegOrXzr) (op : Nat) (cnd : ArmCond) : Instr :=
    match op with
    | 0 => armIselInsI (.CSEL (zr d w) (.low ra w) (.low rb w) cnd.toKraken)
    | 1 => armIselInsI (.CSINC (zr d w) (.low ra w) (.low rb w) cnd.toKraken)
    | _ => armIselInsI (.CSINV (zr d w) (.low ra w) (.low rb w) cnd.toKraken)
  let mkNeg (rx : XReg) (cnd : ArmCond) : Instr :=
    armIselInsI (.CSNEG (zr d w) (zr rx w) (zr rx w) cnd.toKraken)
  match pa, pb with
  | .imm ca, .imm cb =>
    if ca == cb then some (armMovImmI d (ca.setWidth 64), scr)
    else if ca == 1#n && cb == 0#n then some ([mkSel .XZR .XZR 1 (armNegCond cond)], scr)
    else if ca == 0#n && cb == 1#n then some ([mkSel .XZR .XZR 1 cond], scr)
    else if ca == ~~~0#n && cb == 0#n then some ([mkSel .XZR .XZR 2 (armNegCond cond)], scr)
    else if ca == 0#n && cb == ~~~0#n then some ([mkSel .XZR .XZR 2 cond], scr)
    else if ca == -cb then
      if Nat.ble cb.toNat ca.toNat then do
        let (cb', rb, scr') ← armArgInScr scr .X17 pb
        some (cb' ++ [mkNeg rb (armNegCond cond)], scr')
      else do
        let (ca', ra, scr') ← armArgInScr scr .X16 pa
        some (ca' ++ [mkNeg ra cond], scr')
    else if cb == 0#n then do
      let (ca', ra, scr') ← armArgInScr scr .X16 pa
      some (ca' ++ [mkSel (.reg ra) .XZR 0 cond], scr')
    else if cb == 1#n then do
      let (ca', ra, scr') ← armArgInScr scr .X16 pa
      some (ca' ++ [mkSel (.reg ra) .XZR 1 cond], scr')
    else if cb == ~~~0#n then do
      let (ca', ra, scr') ← armArgInScr scr .X16 pa
      some (ca' ++ [mkSel (.reg ra) .XZR 2 cond], scr')
    else if ca == 0#n then do
      let (cb', rb, scr') ← armArgInScr scr .X17 pb
      some (cb' ++ [mkSel (.reg rb) .XZR 0 (armNegCond cond)], scr')
    else if ca == 1#n then do
      let (cb', rb, scr') ← armArgInScr scr .X17 pb
      some (cb' ++ [mkSel (.reg rb) .XZR 1 (armNegCond cond)], scr')
    else if ca == ~~~0#n then do
      let (cb', rb, scr') ← armArgInScr scr .X17 pb
      some (cb' ++ [mkSel (.reg rb) .XZR 2 (armNegCond cond)], scr')
    else if cb == ca + 1#n then do
      let (ca', ra, scr') ← armArgInScr scr .X16 pa
      some (ca' ++ [mkSel (.reg ra) (.reg ra) 1 cond], scr')
    else if ca == cb + 1#n then do
      let (cb', rb, scr') ← armArgInScr scr .X17 pb
      some (cb' ++ [mkSel (.reg rb) (.reg rb) 1 (armNegCond cond)], scr')
    else if cb == ~~~ca then
      if Nat.ble cb.toNat ca.toNat then do
        let (cb', rb, scr') ← armArgInScr scr .X17 pb
        some (cb' ++ [mkSel (.reg rb) (.reg rb) 2 (armNegCond cond)], scr')
      else do
        let (ca', ra, scr') ← armArgInScr scr .X16 pa
        some (ca' ++ [mkSel (.reg ra) (.reg ra) 2 cond], scr')
    else do
      let (ca', ra, scr1) ← armArgInScr scr .X16 pa
      let (cb', rb, scr2) ← armArgInScr scr1 .X17 pb
      some (ca' ++ cb' ++ [mkSel (.reg ra) (.reg rb) 0 cond], scr2)
  | .gpr (.reg ra), .imm cb =>
    if cb == 0#n then some ([mkSel (.reg ra) .XZR 0 cond], scr)
    else if cb == 1#n then some ([mkSel (.reg ra) .XZR 1 cond], scr)
    else if cb == ~~~0#n then some ([mkSel (.reg ra) .XZR 2 cond], scr)
    else do
      let (cb', rb, scr') ← armArgInScr scr .X17 pb
      some (cb' ++ [mkSel (.reg ra) (.reg rb) 0 cond], scr')
  | .imm ca, .gpr (.reg rb) =>
    if ca == 0#n then some ([mkSel (.reg rb) .XZR 0 (armNegCond cond)], scr)
    else if ca == 1#n then some ([mkSel (.reg rb) .XZR 1 (armNegCond cond)], scr)
    else if ca == ~~~0#n then some ([mkSel (.reg rb) .XZR 2 (armNegCond cond)], scr)
    else do
      let (ca', ra, scr') ← armArgInScr scr .X16 pa
      some (ca' ++ [mkSel (.reg ra) (.reg rb) 0 cond], scr')
  | _, _ => do
    let (ca, ra, scr1) ← armArgInScr scr .X16 pa
    let (cb, rb, scr2) ← armArgInScr scr1 .X17 pb
    some (ca ++ cb ++ [mkSel (.reg ra) (.reg rb) 0 cond], scr2)

/-- Scratch-aware `armSelectOpIns`. -/
def armSelectOpScrIns (scr : List (Reg × BitVec 64)) (n : Nat)
    (pc : PArg Reg Empty ArmCond .bool) (pa pb : PArg Reg Empty ArmCond (.bits n))
    (d : XReg) : Option (List Instr × FlagMask × List (Reg × BitVec 64)) := do
  if ![8, 16, 32, 64].contains n then none
  else match pc with
    | .imm true => (armCopyBitsIns n pa d).map fun (c, cl) => (c, cl, scr)
    | .imm false => (armCopyBitsIns n pb d).map fun (c, cl) => (c, cl, scr)
    | .flag cond =>
      let (sel, scr') ← armSelectCondScrIns scr n cond pa pb d
      some (sel, maskNone, scr')
    | .gpr (.reg rc) =>
      let (sel, scr') ← armSelectCondScrIns scr n .ne pa pb d
      some (armIselInsI (.ANDS_i (xzr .W32) (zr rc .W32) (.int64 1)) :: sel, maskNZCV, scr')
    | .gpr .SP => none

/-- Scratch-aware `armCmpOpIns`. -/
def armCmpOpScrIns (scr : List (Reg × BitVec 64)) (o : CmpOp) (n : Nat)
    (pa pb : PArg Reg Empty ArmCond (.bits n)) (dst : PDst Reg Empty ArmCond .bool) :
    Option (List Instr × FlagMask × List (Reg × BitVec 64)) := do
  if ![8, 16, 32, 64].contains n then none
  else
    let finish (cmpCode : List Instr) (cond : ArmCond) (scrOut : List (Reg × BitVec 64)) :
        Option (List Instr × FlagMask × List (Reg × BitVec 64)) :=
      match dst with
      | .flag c => if c == cond then some (cmpCode, maskNZCV, scrOut) else none
      | .gpr (.reg d) => some (cmpCode ++ [armCset64I d cond], maskNZCV, scrOut)
      | .gpr .SP | .vec _ => none
    match pa, pb with
    | .gpr (.reg ra), .imm cb =>
      if cb == 0#n then
        match armZeroCmpIns? o n ra dst with
        | some (ci, cl) => some (ci, cl, scr)
        | none =>
          if n == 32 || n == 64 then
            match armCmpImmIns? (armWidthOf n) ra cb with
            | some cmp => finish cmp (armCmpCond o) scr
            | none => none
          else
            let ext := armExt32I (armIsSignedCmp o) n .X16 ra
            match armCmpImmIns? .W32 .X16 0#32 with
            | some cmp => finish (ext :: cmp) (armCmpCond o) (armKillScr [.reg .X16] scr)
            | none => none
      else if n == 32 || n == 64 then
        let w := armWidthOf n
        match armCmpImmIns? w ra cb with
        | some cmp => finish cmp (armCmpCond o) scr
        | none =>
          let (cb', rb, scr') ← armArgInScr scr .X17 pb
          finish (cb' ++ [armIselInsI (.SUBS_s (xzr w) (zr ra w) (sh rb))]) (armCmpCond o) scr'
      else
        let sgn := armIsSignedCmp o
        let c32 := if sgn then cb.signExtend 32 else cb.setWidth 32
        let ext := armExt32I sgn n .X16 ra
        let scr1 := armKillScr [.reg .X16] scr
        match armCmpImmIns? .W32 .X16 c32 with
        | some cmp => finish (ext :: cmp) (armCmpCond o) scr1
        | none =>
          let (ci17, scr2) := armMovImmScr scr1 .X17 (c32.setWidth 64)
          finish (ext :: ci17 ++ [armIselInsI (.SUBS_s (xzr .W32) (zr .X16 .W32) (sh .X17))])
            (armCmpCond o) scr2
    | .imm ca, .gpr (.reg rb) =>
      if ca == 0#n then
        match armZeroCmpIns? o.swap n rb dst with
        | some (ci, cl) => some (ci, cl, scr)
        | none =>
          if n == 32 || n == 64 then
            match armCmpImmIns? (armWidthOf n) rb ca with
            | some cmp => finish cmp (armCmpCond o.swap) scr
            | none => none
          else
            let ext := armExt32I (armIsSignedCmp o) n .X16 rb
            match armCmpImmIns? .W32 .X16 0#32 with
            | some cmp => finish (ext :: cmp) (armCmpCond o.swap) (armKillScr [.reg .X16] scr)
            | none => none
      else if n == 32 || n == 64 then
        let w := armWidthOf n
        match armCmpImmIns? w rb ca with
        | some cmp => finish cmp (armCmpCond o.swap) scr
        | none =>
          let (ca', ra, scr') ← armArgInScr scr .X16 pa
          finish (ca' ++ [armIselInsI (.SUBS_s (xzr w) (zr ra w) (sh rb))]) (armCmpCond o) scr'
      else
        let sgn := armIsSignedCmp o
        let c32 := if sgn then ca.signExtend 32 else ca.setWidth 32
        let ext := armExt32I sgn n .X16 rb
        let scr1 := armKillScr [.reg .X16] scr
        match armCmpImmIns? .W32 .X16 c32 with
        | some cmp => finish (ext :: cmp) (armCmpCond o.swap) scr1
        | none =>
          let (ci17, scr2) := armMovImmScr scr1 .X17 (c32.setWidth 64)
          finish (ext :: ci17 ++ [armIselInsI (.SUBS_s (xzr .W32) (zr .X16 .W32) (sh .X17))])
            (armCmpCond o.swap) scr2
    | _, _ =>
      let (ca, ra, scr1) ← armArgInScr scr .X16 pa
      let (cb, rb, scr2) ← armArgInScr scr1 .X17 pb
      if n == 32 || n == 64 then
        let w := armWidthOf n
        finish (ca ++ cb ++ [armIselInsI (.SUBS_s (xzr w) (zr ra w) (sh rb))]) (armCmpCond o) scr2
      else
        let sgn := armIsSignedCmp o
        finish (ca ++ cb ++ [armExt32I sgn n .X16 ra, armExt32I sgn n .X17 rb,
          armIselInsI (.SUBS_s (xzr .W32) (zr .X16 .W32) (sh .X17))])
          (armCmpCond o) (armKillScr [.reg .X16, .reg .X17] scr2)

/-! ## 4. Dead-Low Multiply-High (`armMulHi`, `OPT-10c`) -/

/-- Emit only the high product of `umulw`/`smulw` when `lo` is dead (`Instr` builder). -/
def armMulHiIns (isSigned : Bool) (n : Nat) (pa pb : PArg Reg Empty ArmCond (.bits n))
    (rd : Reg) : Option (List Instr × FlagMask) := do
  if !(n == 32 || n == 64) then none
  else
    let dhi ← match rd with | .reg d => some d | .SP => none
    let (ca, ra) ← armArgInIns .X16 pa
    let (cb, rb) ← armArgInIns .X17 pb
    if n == 32 then
      let mul64 :=
        if isSigned then armIselInsI (.SMADDL (zr .X16 .W64) (zr ra .W32) (zr rb .W32) (xzr .W64))
        else armIselInsI (.UMADDL (zr .X16 .W64) (zr ra .W32) (zr rb .W32) (xzr .W64))
      some (ca ++ cb ++ [mul64, armIselInsI (.UBFM (zr dhi .W64) (zr .X16 .W64) 32 63)], maskNone)
    else
      let mulH :=
        if isSigned then armIselInsI (.SMULH (zr dhi .W64) (zr ra .W64) (zr rb .W64))
        else armIselInsI (.UMULH (zr dhi .W64) (zr ra .W64) (zr rb .W64))
      some (ca ++ cb ++ [mulH], maskNone)

/-- High-half multiply (`umulh`/`smulh`, or `umaddl`/`smaddl .X16` + `lsr #32`). -/
def armMulHi (isSigned : Bool) (n : Nat) (pa pb : PArg Reg Empty ArmCond (.bits n))
    (rd : Reg) : Option (List Directive × FlagMask) :=
  emitCleanPair (armMulHiIns isSigned n pa pb rd)

/-! ## 5. Zero-Extension Oracle (`OPT-10a`) & Immediate-Preference (`OPT-7c`) -/

/-- `true` when `pas` contains no `.gpr _` argument. -/
def armHasNoGprArg : {sig : List Ty} → Tup (PArg Reg Empty ArmCond) sig → Bool
  | [], () => true
  | _ :: _, (.gpr _, _) => false
  | _ :: _, (_, pas) => armHasNoGprArg pas

/-- Canonical 64-bit `AbiGprHolds` guarantee on `armGpr.op` outputs (`OPT-10a`). -/
def armZeroExtOp {sig rs : List Ty} (code : OpCode sig rs)
    (pas : Tup (PArg Reg Empty ArmCond) sig) (dsts : Tup (PDst Reg Empty ArmCond) rs) : Bool :=
  let dstOk : Bool := match rs, dsts with
    | [_], (.gpr (.reg _), ()) => true
    | _, _ => false
  if !dstOk then false
  else match code with
    | .zext _ n => [8, 16, 32, 64].contains n
    | .ofBool n => [8, 16, 32, 64].contains n
    | .cmp _ (.bits _) .bool _ => true
    | .copy .bool | .not .bool | .and .bool | .or .bool | .xor .bool => armHasNoGprArg pas
    | _ => match rs with
      | [.bits n] => n == 32
      | _ => false

/-- `true` when immediate `c64` at width `n` forces scratch literal load in `code` (`OPT-7c`). -/
def armPreferRegImm : {sig rs : List Ty} → OpCode sig rs → Nat → BitVec 64 → Bool
  | _, _, .add (.bits _), n, c64 =>
    if ![8, 16, 32, 64].contains n then false
    else (armAddSubImmI? false (armWidthOf n) .X16 .X16 (c64.setWidth n)).isNone
  | _, _, .sub (.bits _), n, c64 =>
    if ![8, 16, 32, 64].contains n then false
    else
      let cw : BitVec n := c64.setWidth n
      cw != 0#n && cw != ~~~0#n && (armAddSubImmI? true (armWidthOf n) .X16 .X16 cw).isNone
  | _, _, .cmp o (.bits _), n, c64 =>
    if n == 8 || n == 16 then
      let sgn := armIsSignedCmp o
      let cb : BitVec n := c64.setWidth n
      let c32 := if sgn then cb.signExtend 32 else cb.setWidth 32
      c32 != 0#32 && (armCmpImmIns? .W32 .X16 c32).isNone
    else if n == 32 || n == 64 then
      let cw : BitVec n := c64.setWidth n
      cw != 0#n && (armCmpImmIns? (armWidthOf n) .X16 cw).isNone
    else false
  | _, _, .and (.bits _), n, c64
  | _, _, .or (.bits _), n, c64
  | _, _, .xor (.bits _), n, c64 =>
    let w := armWidthOf n
    let cw : BitVec n := c64.setWidth n
    let c64' := cw.setWidth 64
    !armIsValidLogicalImm w c64' &&
      !((n == 8 || n == 16) && armIsValidLogicalImm .W32 (cw.signExtend 64))
  | _, _, .select (.bits _), n, c64 =>
    let cw : BitVec n := c64.setWidth n
    cw != 0#n && cw != 1#n && cw != ~~~0#n
  | _, _, .mul (.bits _), n, c64 =>
    let cw : BitVec n := c64.setWidth n
    cw != 0#n && cw != ~~~0#n && (armPow2Shift? cw).isNone && (armPow2Plus1Shift? cw).isNone
  | _, _, _, _, _ => false

/-- Prefer live GPR over materializing non-zero immediate in `.X17` for stores (`OPT-7c`). -/
def armPreferStoreRegImm (n : Nat) (c64 : BitVec 64) : Bool :=
  c64.setWidth n != 0#n

/-! ## 6. Intra-Block `.X16` Scaled-Address Cache (`OPT-3b`, `ScrAddr`) -/

/-- Scratch-address-aware `armSetupIdxDispIns`: reuses `.X16` when `sa` already holds
`rb + (ri << sc)` (or `rb + disp`), otherwise computes it into `.X16` and caches `sa'`. -/
def armSetupIdxDispAddrScr (scr : List (Reg × BitVec 64)) (sa : Option (ScrAddr Reg))
    (zextIdx : Bool) (scale : Nat) (rb ri : XReg) (sc : AddrScale) (disp : Int64) :
    List Instr × AddrExpr × List (Reg × BitVec 64) × Option (ScrAddr Reg) :=
  match (if disp == 0 then armMemExtendAmount scale sc else none) with
  | some amt => ([], armAtIdxExtScale zextIdx rb ri amt, scr, sa)
  | none =>
    if armFitsScaledOff scale disp then
      let key : ScrAddr Reg := .idxShift zextIdx (.reg rb) (.reg ri) sc
      if sa == some key then ([], armAtDisp .X16 disp, scr, some key)
      else ([armAddIdxShiftI zextIdx .X16 rb ri sc], armAtDisp .X16 disp,
            armKillScr [.reg .X16] scr, some key)
    else
      match armMemExtendAmount scale sc, armAddSubImmI? false .W64 .X16 rb disp.toBitVec with
      | some amt, some addIns =>
        let key : ScrAddr Reg := .baseDisp (.reg rb) disp.toBitVec
        if sa == some key then ([], armAtIdxExtScale zextIdx .X16 ri amt, scr, some key)
        else ([addIns], armAtIdxExtScale zextIdx .X16 ri amt,
              armKillScr [.reg .X16] scr, some key)
      | _, _ => ([], atReg .X16, armKillScr [.reg .X16] scr, none)

/-- Scratch-constant + scratch-address aware `armSetupAddrScr`. -/
def armSetupAddrScr2 (scr : List (Reg × BitVec 64)) (sa : Option (ScrAddr Reg)) (scale : Nat) :
    AddrArg Reg → List Instr × AddrExpr × List (Reg × BitVec 64) × Option (ScrAddr Reg)
  | .imm addr =>
    let (c, scr') := armMovImmScr scr .X16 addr
    (c, atReg .X16, scr', none)
  | .baseDisp (.reg rb) disp =>
    if disp == 0 then ([], atReg rb, scr, sa)
    else if armFitsScaledOff scale disp then ([], armAtDisp rb disp, scr, sa)
    else
      let (c, scr') := armMovImmScr scr .X16 disp.toBitVec
      (c, armAtIdx rb .X16, scr', none)
  | .baseIdxDisp (.reg rb) (.reg ri) sc disp =>
    armSetupIdxDispAddrScr scr sa false scale rb ri sc disp
  | a =>
    let (setup, addr) := armSetupAddrIns scale a
    let scr' := if setup.isEmpty then scr else armKillScr [.reg .X16] scr
    let sa' := if setup.isEmpty then sa else none
    (setup, addr, scr', sa')

def armSetupAddrZextScr2 (scr : List (Reg × BitVec 64)) (sa : Option (ScrAddr Reg)) (scale : Nat)
    (base idx : Reg) (sc : AddrScale) (disp : Int64) :
    Option (List Instr × AddrExpr × List (Reg × BitVec 64) × Option (ScrAddr Reg)) :=
  match base, idx with
  | .reg rb, .reg ri =>
    if armAddrIdxValid scale sc disp then
      some (armSetupIdxDispAddrScr scr sa true scale rb ri sc disp)
    else none
  | _, _ => none

def armLoadAddrScr (scr : List (Reg × BitVec 64)) (sa : Option (ScrAddr Reg)) (t : Ty)
    (rd : Reg) (a : AddrArg Reg) :
    Option (List Directive × FlagMask × List (Reg × BitVec 64) × Option (ScrAddr Reg)) := do
  let scale ← armMemScale t
  if !armAddrValid scale a then none
  else
    let (setup, addr, scr1, sa1) := armSetupAddrScr2 scr sa scale a
    let (ci, cl) ← armLoadTailIns t rd setup addr
    let (scrOut, saOut) := match rd with
      | .reg _ => (scr1, sa1)
      | .SP => (armKillScr [.reg .X16] scr1, none)
    some (emitClean ci, cl, scrOut, saOut)

def armLoadZextIdxAddrScr (scr : List (Reg × BitVec 64)) (sa : Option (ScrAddr Reg)) (t : Ty)
    (rd base idx : Reg) (sc : AddrScale) (disp : Int64) :
    Option (List Directive × FlagMask × List (Reg × BitVec 64) × Option (ScrAddr Reg)) := do
  let scale ← armMemScale t
  let (setup, addr, scr1, sa1) ← armSetupAddrZextScr2 scr sa scale base idx sc disp
  let (ci, cl) ← armLoadTailIns t rd setup addr
  let (scrOut, saOut) := match rd with
    | .reg _ => (scr1, sa1)
    | .SP => (armKillScr [.reg .X16] scr1, none)
  some (emitClean ci, cl, scrOut, saOut)

/-- Scratch-constant + scratch-address aware `armLoadSext`. -/
def armLoadSextAddrScr (scr : List (Reg × BitVec 64)) (sa : Option (ScrAddr Reg))
    (m n : Nat) (rd : Reg) (a : AddrArg Reg) :
    Option (List Directive × FlagMask × List (Reg × BitVec 64) × Option (ScrAddr Reg)) := do
  if !(m == 8 || m == 16 || m == 32) || !Nat.blt m n || !Nat.ble n 64 then none
  else
    let scale ← armMemScale (.bits m)
    if !armAddrValid scale a then none
    else
      let (setup, addr, scr1, sa1) := armSetupAddrScr2 scr sa scale a
      let (ci, cl) ← armLoadSextTailIns m rd setup addr
      let (scrOut, saOut) := match rd with
        | .reg _ => (scr1, sa1)
        | .SP => (armKillScr [.reg .X16] scr1, none)
      some (emitClean ci, cl, scrOut, saOut)

/-- Scratch-constant + scratch-address aware `armLoadSextZextIdx`. -/
def armLoadSextZextIdxAddrScr (scr : List (Reg × BitVec 64)) (sa : Option (ScrAddr Reg))
    (m n : Nat) (rd base idx : Reg) (sc : AddrScale) (disp : Int64) :
    Option (List Directive × FlagMask × List (Reg × BitVec 64) × Option (ScrAddr Reg)) := do
  if !(m == 8 || m == 16 || m == 32) || !Nat.blt m n || !Nat.ble n 64 then none
  else
    let scale ← armMemScale (.bits m)
    let (setup, addr, scr1, sa1) ← armSetupAddrZextScr2 scr sa scale base idx sc disp
    let (ci, cl) ← armLoadSextTailIns m rd setup addr
    let (scrOut, saOut) := match rd with
      | .reg _ => (scr1, sa1)
      | .SP => (armKillScr [.reg .X16] scr1, none)
    some (emitClean ci, cl, scrOut, saOut)

def armStoreAddrScr (scr : List (Reg × BitVec 64)) (sa : Option (ScrAddr Reg)) (t : Ty)
    (pa : PArg Reg Empty ArmCond t) (a : AddrArg Reg) :
    Option (List Directive × FlagMask × List (Reg × BitVec 64) × Option (ScrAddr Reg)) := do
  let scale ← armMemScale t
  if !armAddrValid scale a then none
  else
    let (valSetup, rx, scr1) ← armStoreValInScr scr t pa
    let (addrSetup, addr, scr2, sa2) := armSetupAddrScr2 scr1 sa scale a
    let dir ← armStoreDirI t rx addr
    some (emitClean (valSetup ++ addrSetup ++ [dir]), maskNone, scr2, sa2)

def armStoreZextIdxAddrScr (scr : List (Reg × BitVec 64)) (sa : Option (ScrAddr Reg)) (t : Ty)
    (pa : PArg Reg Empty ArmCond t) (base idx : Reg) (sc : AddrScale) (disp : Int64) :
    Option (List Directive × FlagMask × List (Reg × BitVec 64) × Option (ScrAddr Reg)) := do
  let scale ← armMemScale t
  let (addrSetup, addr, scr1, sa1) ← armSetupAddrZextScr2 scr sa scale base idx sc disp
  let (valSetup, rx, scr2) ← armStoreValInScr scr1 t pa
  let dir ← armStoreDirI t rx addr
  some (emitClean (valSetup ++ addrSetup ++ [dir]), maskNone, scr2, sa1)

def armLeaArithScr (sa : Option (ScrAddr Reg)) (w : Nat) (base? : Option Reg) (idx : Reg)
    (sc : AddrScale) (disp : Int64) (rd : Reg) :
    Option (List Directive × FlagMask × Option (ScrAddr Reg)) := do
  if !(w == 32 || w == 64) then none
  else
    let rw := armWidthOf w
    let dw := disp.toBitVec.setWidth w
    let d ← match rd with | .reg d => some d | .SP => none
    let ri ← match idx with | .reg ri => some ri | .SP => none
    match base? with
    | some (.reg rb) =>
      let mkSft (dst : XReg) : Instr := armIselInsI (.ADD_s (zr dst rw) (zr rb rw)
        { reg := zr ri rw, amount := Int64.ofNat sc.shift, shift := .LSL })
      if dw == 0#w then some (emitClean [mkSft d], maskNone, sa)
      else
        let addDisp ← armAddSubImmI? false rw d .X16 dw
        if w == 64 then
          let key : ScrAddr Reg := .idxShift false (.reg rb) (.reg ri) sc
          if sa == some key then some (emitClean [addDisp], maskNone, some key)
          else some (emitClean [mkSft .X16, addDisp], maskNone, some key)
        else some (emitClean [mkSft .X16, addDisp], maskNone, none)
    | some .SP => none
    | none =>
      if sc.shift == 0 then
        if dw == 0#w then
          some (emitClean [armIselInsI (.ORR_s (zr d rw) (xzr rw) (sh ri))], maskNone, sa)
        else
          let addDisp ← armAddSubImmI? false rw d ri dw
          some (emitClean [addDisp], maskNone, sa)
      else
        let shDir (dst : XReg) : Instr := armIselInsI
          (.UBFM (zr dst rw) (zr ri rw) ((rw.bits - sc.shift) % rw.bits) (rw.bits - 1 - sc.shift))
        if dw == 0#w then some (emitClean [shDir d], maskNone, sa)
        else
          let addDisp ← armAddSubImmI? false rw d .X16 dw
          some (emitClean [shDir .X16, addDisp], maskNone, none)

def armLeaArithZextScr (sa : Option (ScrAddr Reg)) (base? : Option Reg) (idx : Reg)
    (shift : Nat) (disp : Int64) (rd : Reg) :
    Option (List Directive × FlagMask × Option (ScrAddr Reg)) := do
  let d ← match rd with | .reg d => some d | .SP => none
  let ri ← match idx with | .reg ri => some ri | .SP => none
  match base? with
  | some (.reg rb) =>
    let amt ← armExtendAmount? shift
    if disp == 0 then some (emitClean [armAddUxtwI (.reg d) (.reg rb) ri amt], maskNone, sa)
    else
      let addDisp ← armAddSubImmI? false .W64 d .X16 disp.toBitVec
      match AddrScale.ofShift? shift with
      | some sc =>
        let key : ScrAddr Reg := .idxShift true (.reg rb) (.reg ri) sc
        if sa == some key then some (emitClean [addDisp], maskNone, some key)
        else
          some (emitClean [armAddUxtwI (.reg .X16) (.reg rb) ri amt, addDisp], maskNone, some key)
      | none =>
        some (emitClean [armAddUxtwI (.reg .X16) (.reg rb) ri amt, addDisp], maskNone, none)
  | some .SP => none
  | none =>
    if !Nat.ble shift 32 then none
    else
      let mkSh (dst : XReg) : Instr :=
        if shift == 0 then armIselInsI (.ORR_s (zr dst .W32) (xzr .W32) (sh ri))
        else armIselInsI (.UBFM (zr dst .W64) (zr ri .W64) (64 - shift) 31)
      if disp == 0 then some (emitClean [mkSh d], maskNone, sa)
      else
        let addDisp ← armAddSubImmI? false .W64 d .X16 disp.toBitVec
        some (emitClean [mkSh .X16, addDisp], maskNone, none)

end LeanQbe.T.Arm64
