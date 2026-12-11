module

public import LeanQbe.T.Arm64.IselCore
public import LeanQbe.T.Arm64.IselCcmp
public import LeanQbe.T.Arm64.IselBitfield
public import LeanQbe.T.Arm64.IselExtOps

/-!
# AArch64 Scalar Instruction Selection (`GprIsa`)

Wires `LeanQbe.T.Arm64.armGpr : GprIsa Reg Empty ArmCond Directive` over helpers in
`LeanQbe.T.Arm64.IselCore` and `LeanQbe.T.Arm64.IselCcmp`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Arm64

open LeanQbe.T

/-- Flag-setting binary ALU `Instr` (`ADDS_s`/`SUBS_s`/`ANDS_s`). -/
@[expose] def armBinDirFlagsI (k : ArmBinK) (w : RegWidth) (d ra rb : XReg) : Instr :=
  match k with
  | .add => armIselInsI (.ADDS_s (zr d w) (zr ra w) (sh rb))
  | .sub => armIselInsI (.SUBS_s (zr d w) (zr ra w) (sh rb))
  | .and => armIselInsI (.ANDS_s (zr d w) (zr ra w) (sh rb))
  | _ => armBinDirI k w d ra rb

/-- Flag-setting 12-bit immediate add/sub (`ADDS_e`/`SUBS_e`), flipping sign for neg imms. -/
@[expose] def armAddSubImmFlagsI? {n : Nat} (isSub : Bool) (w : RegWidth) (d rx : XReg)
    (c : BitVec n) : Option Instr :=
  match armImm12? c with
  | some ei =>
    some (armIselInsI (if isSub then .SUBS_e (zr d w) (.low (.reg rx) w) ei
      else .ADDS_e (zr d w) (.low (.reg rx) w) ei))
  | none =>
    match armImm12? (-c) with
    | some ei =>
      some (armIselInsI (if isSub then .ADDS_e (zr d w) (.low (.reg rx) w) ei
        else .SUBS_e (zr d w) (.low (.reg rx) w) ei))
    | none => none

/-- Flag-setting logical-immediate `ANDS_i`. -/
@[expose] def armLogicImmFlagsDirI (k : ArmBinK) (w : RegWidth) (d ra : XReg) (imm : Int64) :
    Option Instr :=
  match k with
  | .and => some (armIselInsI (.ANDS_i (zr d w) (zr ra w) (.int64 imm)))
  | _ => none

/-- Scratch-constant-aware flag-setting ALU lowering for `n ∈ {32, 64}` and
`k ∈ {.add, .sub, .and}`. -/
@[expose] def armBinOpFlagsScrCore (scr : List (Reg × BitVec 64)) (k : ArmBinK) (n : Nat)
    (pa pb : PArg Reg Empty ArmCond (.bits n)) (d : XReg) :
    Option (List Instr × FlagMask × List (Reg × BitVec 64)) := do
  let w := armWidthOf n
  match k, pa, pb with
  | .add, .gpr (.reg ra), .imm cb =>
    match armAddSubImmFlagsI? false w d ra cb with
    | some dir => some ([dir], maskNZCV, scr)
    | none =>
      let (cb', rb, scr') ← armArgInScr scr .X17 pb
      some (cb' ++ [armBinDirFlagsI .add w d ra rb], maskNZCV, scr')
  | .add, .imm ca, .gpr (.reg rb) =>
    match armAddSubImmFlagsI? false w d rb ca with
    | some dir => some ([dir], maskNZCV, scr)
    | none =>
      let (ca', ra, scr') ← armArgInScr scr .X16 pa
      some (ca' ++ [armBinDirFlagsI .add w d ra rb], maskNZCV, scr')
  | .sub, .gpr (.reg ra), .imm cb =>
    match armAddSubImmFlagsI? true w d ra cb with
    | some dir => some ([dir], maskNZCV, scr)
    | none =>
      let (cb', rb, scr') ← armArgInScr scr .X17 pb
      some (cb' ++ [armBinDirFlagsI .sub w d ra rb], maskNZCV, scr')
  | .sub, .imm ca, .gpr (.reg rb) =>
    if ca == 0#n then
      some ([armIselInsI (.SUBS_s (zr d w) (xzr w) (sh rb))], maskNZCV, scr)
    else if ca == ~~~0#n then
      some ([armIselInsI (.ORN_s (zr d w) (xzr w) (sh rb))], maskNone, scr)
    else
      let (ca', ra, scr') ← armArgInScr scr .X16 pa
      some (ca' ++ [armBinDirFlagsI .sub w d ra rb], maskNZCV, scr')
  | .and, .gpr (.reg ra), .imm cb =>
    let c64 := cb.setWidth 64
    if cb == 0#n then
      some ([armIselInsI (.ANDS_s (zr d w) (xzr w)
        { reg := xzr w, amount := 0, shift := .LSL })], maskNZCV, scr)
    else if cb == ~~~0#n then
      some ([armIselInsI (.ANDS_s (zr d w) (zr ra w) (sh ra))], maskNZCV, scr)
    else if armIsValidLogicalImm w c64 then
      let dir ← armLogicImmFlagsDirI .and w d ra (Int64.ofBitVec c64)
      some ([dir], maskNZCV, scr)
    else
      let (cb', rb, scr') ← armArgInScr scr .X17 pb
      some (cb' ++ [armBinDirFlagsI .and w d ra rb], maskNZCV, scr')
  | .and, .imm ca, .gpr (.reg rb) =>
    let c64 := ca.setWidth 64
    if ca == 0#n then
      some ([armIselInsI (.ANDS_s (zr d w) (xzr w)
        { reg := xzr w, amount := 0, shift := .LSL })], maskNZCV, scr)
    else if ca == ~~~0#n then
      some ([armIselInsI (.ANDS_s (zr d w) (zr rb w) (sh rb))], maskNZCV, scr)
    else if armIsValidLogicalImm w c64 then
      let dir ← armLogicImmFlagsDirI .and w d rb (Int64.ofBitVec c64)
      some ([dir], maskNZCV, scr)
    else
      let (ca', ra, scr') ← armArgInScr scr .X16 pa
      some (ca' ++ [armBinDirFlagsI .and w d ra rb], maskNZCV, scr')
  | _, _, _ =>
    let (ca, ra, scr1) ← armArgInScr scr .X16 pa
    let (cb, rb, scr2) ← armArgInScr scr1 .X17 pb
    some (ca ++ cb ++ [armBinDirFlagsI k w d ra rb], maskNZCV, scr2)

/-- Whether `vh` forces flag-preserving `armBinOpIns` for add/sub/and (`SpillFlags`). -/
@[expose] def armUsePlainBin {n : Nat} (vh : VariantHint)
    (pa pb : PArg Reg Empty ArmCond (.bits n)) : Bool :=
  match vh with
  | .noFlags => true
  | .disp _ | .decInc =>
    match pa, pb with
    | .gpr _, .imm _ | .imm _, .gpr _ => true
    | _, _ => false
  | _ => false

/-- Scratch-constant-aware flag-aware `armBinOpScrIns` respecting `.noFlags` / `.disp` /
`.decInc`. -/
@[expose] def armBinOpFlagsScrIns (scr : List (Reg × BitVec 64)) (k : ArmBinK) (n : Nat)
    (pa pb : PArg Reg Empty ArmCond (.bits n)) (d : XReg) (vh : VariantHint) :
    Option (List Instr × FlagMask × List (Reg × BitVec 64)) :=
  let isFlagAlu := match k with | .add | .sub | .and => true | _ => false
  if !isFlagAlu || !(n == 32 || n == 64) || armUsePlainBin vh pa pb then
    armBinOpScrIns scr k n pa pb d
  else
    armBinOpFlagsScrCore scr k n pa pb d

/-- Core flag-setting ALU lowering for `n ∈ {32, 64}` and `k ∈ {.add, .sub, .and}`. -/
@[expose] def armBinOpFlagsCore (k : ArmBinK) (n : Nat)
    (pa pb : PArg Reg Empty ArmCond (.bits n)) (d : XReg) : Option (List Instr × FlagMask) :=
  (armBinOpFlagsScrCore [] k n pa pb d).map fun (c, cl, _) => (c, cl)

/-- Flag-aware `armBinOpIns` respecting `.noFlags` / `.disp` / `.decInc`. -/
@[expose] def armBinOpFlagsIns (k : ArmBinK) (n : Nat)
    (pa pb : PArg Reg Empty ArmCond (.bits n)) (d : XReg) (vh : VariantHint) :
    Option (List Instr × FlagMask) :=
  (armBinOpFlagsScrIns [] k n pa pb d vh).map fun (c, cl, _) => (c, cl)

/-- Map IR `PrefetchHint` to Kraken AArch64 `PrefetchOp`. -/
@[expose] def armPrefetchOp : PrefetchHint → PrefetchOp
  | .t0 => .pldl1keep
  | .t1 => .pldl2keep

/-- Scalar `OpCode` lowering for AArch64 (`Instr` builder). -/
@[expose]
def armOpIns {sig rs : List Ty} (code : OpCode sig rs) (pas : Tup (PArg Reg Empty ArmCond) sig)
    (dsts : Tup (PDst Reg Empty ArmCond) rs) (vh : VariantHint) : Option (List Instr × FlagMask) :=
  match sig, rs, code, pas, dsts with
  | _, _, .copy .bool, (pa, ()), (.gpr (.reg d), ())
  | _, _, .declassify .bool, (pa, ()), (.gpr (.reg d), ()) =>
    armBoolOpIns (.copy .bool) (pa, ()) d
  | _, _, .and .bool, (pa, pb, ()), (.gpr (.reg d), ()) =>
    armBoolOpIns (.and .bool) (pa, pb, ()) d
  | _, _, .or .bool, (pa, pb, ()), (.gpr (.reg d), ()) =>
    armBoolOpIns (.or .bool) (pa, pb, ()) d
  | _, _, .xor .bool, (pa, pb, ()), (.gpr (.reg d), ()) =>
    armBoolOpIns (.xor .bool) (pa, pb, ()) d
  | _, _, .not .bool, (pa, ()), (.gpr (.reg d), ()) => armBoolOpIns (.not .bool) (pa, ()) d
  | _, _, .copy (.bits n), (pa, ()), (.gpr (.reg d), ())
  | _, _, .declassify (.bits n), (pa, ()), (.gpr (.reg d), ()) =>
    if [8, 16, 32, 64].contains n then armCopyBitsIns n pa d else none
  | _, _, .bitcast (.bits m) (.bits n) _, (pa, ()), (.gpr (.reg d), ()) =>
    if [8, 16, 32, 64].contains m && [8, 16, 32, 64].contains n then
      armCopyBitsIns m pa d
    else none
  | _, _, .zext m n, (pa, ()), (.gpr (.reg d), ()) => armZextOpIns m n pa d
  | _, _, .sext m n, (pa, ()), (.gpr (.reg d), ()) => armSextOpIns m n pa d
  | _, _, .trunc m n, (pa, ()), (.gpr (.reg d), ()) => armTruncOpIns m n pa d
  | _, _, .ofBool n, (pa, ()), (.gpr (.reg d), ()) => armOfBoolOpIns n pa d
  | _, _, .add (.bits n), (pa, pb, ()), (.gpr (.reg d), ()) =>
    armBinOpFlagsIns .add n pa pb d vh
  | _, _, .sub (.bits n), (pa, pb, ()), (.gpr (.reg d), ()) =>
    armBinOpFlagsIns .sub n pa pb d vh
  | _, _, .mul (.bits n), (pa, pb, ()), (.gpr (.reg d), ()) => armBinOpIns .mul n pa pb d
  | _, _, .and (.bits n), (pa, pb, ()), (.gpr (.reg d), ()) =>
    armBinOpFlagsIns .and n pa pb d vh
  | _, _, .or (.bits n), (pa, pb, ()), (.gpr (.reg d), ()) => armBinOpIns .or n pa pb d
  | _, _, .xor (.bits n), (pa, pb, ()), (.gpr (.reg d), ()) => armBinOpIns .xor n pa pb d
  | _, _, .neg (.bits n), (pa, ()), (.gpr (.reg d), ()) =>
    if ![8, 16, 32, 64].contains n then none
    else match pa with
      | .imm c => some (armMovImmI d ((-c).setWidth 64), maskNone)
      | .gpr (.reg r) =>
        let w := armWidthOf n
        some ([armIselInsI (.SUB_s (zr d w) (xzr w) (sh r))], maskNone)
      | .gpr .SP => none
  | _, _, .not (.bits n), (pa, ()), (.gpr (.reg d), ()) =>
    if ![8, 16, 32, 64].contains n then none
    else match pa with
      | .imm c => some (armMovImmI d ((~~~c).setWidth 64), maskNone)
      | .gpr (.reg r) =>
        let w := armWidthOf n
        some ([armIselInsI (.ORN_s (zr d w) (xzr w) (sh r))], maskNone)
      | .gpr .SP => none
  | _, _, .shl (.bits n), (pa, pb, ()), (.gpr (.reg d), ()) => armShiftOpIns .shl n pa pb d
  | _, _, .lshr (.bits n), (pa, pb, ()), (.gpr (.reg d), ()) => armShiftOpIns .lshr n pa pb d
  | _, _, .ashr (.bits n), (pa, pb, ()), (.gpr (.reg d), ()) => armShiftOpIns .ashr n pa pb d
  | _, _, .rotl (.bits n), (pa, pb, ()), (.gpr (.reg d), ()) => armRotOpIns true n pa pb d
  | _, _, .rotr (.bits n), (pa, pb, ()), (.gpr (.reg d), ()) => armRotOpIns false n pa pb d
  | _, _, .udiv n, (pa, pb, ()), (.gpr (.reg d), ()) => armDivRemOpIns .udiv n pa pb d
  | _, _, .udiv0 n, (pa, pb, ()), (.gpr (.reg d), ()) => armDivRemOpIns .udiv n pa pb d
  | _, _, .sdiv n, (pa, pb, ()), (.gpr (.reg d), ()) => armDivRemOpIns .sdiv n pa pb d
  | _, _, .sdiv0 n, (pa, pb, ()), (.gpr (.reg d), ()) => armDivRemOpIns .sdiv n pa pb d
  | _, _, .urem n, (pa, pb, ()), (.gpr (.reg d), ()) => armDivRemOpIns .urem n pa pb d
  | _, _, .urem0 n, (pa, pb, ()), (.gpr (.reg d), ()) => armDivRemOpIns .urem n pa pb d
  | _, _, .srem n, (pa, pb, ()), (.gpr (.reg d), ()) => armDivRemOpIns .srem n pa pb d
  | _, _, .srem0 n, (pa, pb, ()), (.gpr (.reg d), ()) => armDivRemOpIns .srem n pa pb d
  | _, _, .bswap (.bits n), (pa, ()), (.gpr (.reg d), ()) => do
    if ![16, 32, 64].contains n then none
    else
      let (ca, ra) ← armArgInIns .X16 pa
      let dir := if n == 16 then armIselInsI (.REV16 (zr d .W32) (zr ra .W32))
                 else if n == 32 then armIselInsI (.REV (zr d .W32) (zr ra .W32))
                 else armIselInsI (.REV (zr d .W64) (zr ra .W64))
      some (ca ++ [dir], maskNone)
  | _, _, .clz n, (pa, ()), (.gpr (.reg d), ()) => do
    if !(n == 32 || n == 64) then none
    else
      let (ca, ra) ← armArgInIns .X16 pa
      let w := armWidthOf n
      some (ca ++ [armIselInsI (.CLZ (zr d w) (zr ra w))], maskNone)
  | _, _, .cls n, (pa, ()), (.gpr (.reg d), ()) => do
    if !(n == 32 || n == 64) then none
    else
      let (ca, ra) ← armArgInIns .X16 pa
      let w := armWidthOf n
      some (ca ++ [armIselInsI (.CLS (zr d w) (zr ra w))], maskNone)
  | _, _, .rbit n, (pa, ()), (.gpr (.reg d), ()) => do
    if !(n == 32 || n == 64) then none
    else
      let (ca, ra) ← armArgInIns .X16 pa
      let w := armWidthOf n
      some (ca ++ [armIselInsI (.RBIT (zr d w) (zr ra w))], maskNone)
  | _, _, .ctz n, (pa, ()), (.gpr (.reg d), ()) => do
    if !(n == 32 || n == 64) then none
    else
      let (ca, ra) ← armArgInIns .X16 pa
      let w := armWidthOf n
      some (ca ++ [armIselInsI (.RBIT (zr d w) (zr ra w)),
        armIselInsI (.CLZ (zr d w) (zr d w))], maskNone)
  | _, _, .cmp o (.bits n) _ rfl, (pa, pb, ()), (dst, ()) => armCmpOpIns o n pa pb dst
  | _, _, .select (.bits n), (pc, pa, pb, ()), (.gpr (.reg d), ()) =>
    armSelectOpIns n pc pa pb d
  | _, _, .addc n, (pa, pb, cin, ()), (.gpr (.reg d), cout, ()) =>
    armAddcOpIns n pa pb cin d cout vh
  | _, _, .subb n, (pa, pb, bin, ()), (.gpr (.reg d), bout, ()) =>
    armSubbOpIns n pa pb bin d bout vh
  | _, _, .umulw n, (pa, pb, ()), (.gpr (.reg dlo), .gpr (.reg dhi), ()) =>
    armMulwOpIns false n pa pb dlo dhi
  | _, _, .smulw n, (pa, pb, ()), (.gpr (.reg dlo), .gpr (.reg dhi), ()) =>
    armMulwOpIns true n pa pb dlo dhi
  | _, _, .fshl n, (pa, pb, pc, ()), (.gpr (.reg d), ()) => armFunnelOpIns true n pa pb pc d
  | _, _, .fshr n, (pa, pb, pc, ()), (.gpr (.reg d), ()) => armFunnelOpIns false n pa pb pc d
  | _, _, .prefetch hint, (pa, ()), () => do
    let (ca, ra) ← armArgInIns .X16 pa
    let addr : AddrExpr :=
      { base := .low (.reg ra) .W64, off := .imm { imm := .int64 0, index := none } }
    some (ca ++ [armIselInsI (.PRFM (armPrefetchOp hint) addr)], maskNone)
  | _, _, _, _, _ => none

/-- Scalar `OpCode` lowering for AArch64. -/
@[expose]
def armOp {sig rs : List Ty} (code : OpCode sig rs) (pas : Tup (PArg Reg Empty ArmCond) sig)
    (dsts : Tup (PDst Reg Empty ArmCond) rs) (vh : VariantHint) :
    Option (List Directive × FlagMask) :=
  emitCleanPair (armOpIns code pas dsts vh)

/-- Computable `rfl`-safe scalar opcode support gate for AArch64 (`GprIsa.supportsScalarOp`). -/
@[expose] def armSupportsScalarOp {sig rs : List Ty} (code : OpCode sig rs)
    (_args : Tup (Arg (fun _ => Unit)) sig) : Bool :=
  match sig, rs, code with
  | _, _, .copy (.bits n) | _, _, .declassify (.bits n)
  | _, _, .add (.bits n) | _, _, .sub (.bits n) | _, _, .mul (.bits n)
  | _, _, .neg (.bits n) | _, _, .and (.bits n) | _, _, .or (.bits n) | _, _, .xor (.bits n)
  | _, _, .not (.bits n) | _, _, .shl (.bits n) | _, _, .lshr (.bits n) | _, _, .ashr (.bits n)
  | _, _, .rotl (.bits n) | _, _, .rotr (.bits n) | _, _, .ofBool n
  | _, _, .udiv n | _, _, .sdiv n | _, _, .urem n | _, _, .srem n
  | _, _, .udiv0 n | _, _, .sdiv0 n | _, _, .urem0 n | _, _, .srem0 n
  | _, _, .cmp _ (.bits n) _ _
  | _, _, .select (.bits n) => [8, 16, 32, 64].contains n
  | _, _, .copy .bool | _, _, .declassify .bool | _, _, .and .bool | _, _, .or .bool
  | _, _, .xor .bool | _, _, .not .bool => true
  | _, _, .bswap (.bits n) => [16, 32, 64].contains n
  | _, _, .clz n | _, _, .cls n | _, _, .rbit n | _, _, .ctz n
  | _, _, .fshl n | _, _, .fshr n
  | _, _, .addc n | _, _, .subb n | _, _, .umulw n | _, _, .smulw n => [32, 64].contains n
  | _, _, .zext m n | _, _, .sext m n =>
    [8, 16, 32, 64].contains m && [8, 16, 32, 64].contains n && Nat.ble (m + 1) n
  | _, _, .trunc m n =>
    [8, 16, 32, 64].contains m && [8, 16, 32, 64].contains n && Nat.ble (n + 1) m
  | _, _, .bitcast (.bits m) (.bits n) _ =>
    [8, 16, 32, 64].contains m && [8, 16, 32, 64].contains n
  | _, _, .prefetch _ => true
  | _, _, _ => false

/-- `true` when `armOp` writes `[.bits 32]` to `.gpr (.reg _)` with bits `32..63` zeroed. -/
@[expose] def armZeroUpper32Op : {sig rs : List Ty} → OpCode sig rs →
    Tup (PArg Reg Empty ArmCond) sig → Tup (PDst Reg Empty ArmCond) rs → Bool
  | _, [.bits 32], _, _, (.gpr (.reg _), ()) => true
  | _, _, _, _, _ => false

/-- Scratch-address aware `armLeaArith` (`Instr` builder). -/
@[expose] def armLeaArithScrIns (sa : Option (ScrAddr Reg)) (w : Nat) (base? : Option Reg)
    (idx : Reg) (sc : AddrScale) (disp : Int64) (rd : Reg) :
    Option (List Instr × FlagMask × Option (ScrAddr Reg)) := do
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
      if dw == 0#w then some ([mkSft d], maskNone, sa)
      else
        if w == 64 && sa == some (.idxShift false (.reg rb) (.reg ri) sc) then
          let addDisp ← armAddSubImmI? false rw d .X16 dw
          some ([addDisp], maskNone, sa)
        else
          let addDisp ← armAddSubImmI? false rw d d dw
          some ([mkSft d, addDisp], maskNone, sa)
    | some .SP => none
    | none =>
      if sc.shift == 0 then
        if dw == 0#w then some ([armIselInsI (.ORR_s (zr d rw) (xzr rw) (sh ri))], maskNone, sa)
        else
          let addDisp ← armAddSubImmI? false rw d ri dw
          some ([addDisp], maskNone, sa)
      else
        let shDir (dst : XReg) : Instr := armIselInsI
          (.UBFM (zr dst rw) (zr ri rw) ((rw.bits - sc.shift) % rw.bits) (rw.bits - 1 - sc.shift))
        if dw == 0#w then some ([shDir d], maskNone, sa)
        else
          let addDisp ← armAddSubImmI? false rw d d dw
          some ([shDir d, addDisp], maskNone, sa)

/-- Scratch-address aware `armLeaArith` returning clean directives and updated `ScrAddr`. -/
@[expose] def armLeaArithScr (sa : Option (ScrAddr Reg)) (w : Nat) (base? : Option Reg)
    (idx : Reg) (sc : AddrScale) (disp : Int64) (rd : Reg) :
    Option (List Directive × FlagMask × Option (ScrAddr Reg)) :=
  (armLeaArithScrIns sa w base? idx sc disp rd).map fun (c, cl, sa') => (emitClean c, cl, sa')

/-- Lower `rd := base? + (idx <<< sc.shift) + disp` at `w ∈ {32, 64}` (`Instr` builder). -/
@[expose] def armLeaArithIns (w : Nat) (base? : Option Reg) (idx : Reg) (sc : AddrScale)
    (disp : Int64) (rd : Reg) : Option (List Instr × FlagMask) :=
  (armLeaArithScrIns none w base? idx sc disp rd).map fun (c, cl, _) => (c, cl)

/-- Lower `rd := (base? + (idx <<< sc.shift) + disp)` into AArch64 directives. -/
@[expose] def armLeaArith (w : Nat) (base? : Option Reg) (idx : Reg) (sc : AddrScale)
    (disp : Int64) (rd : Reg) : Option (List Directive × FlagMask) :=
  emitCleanPair (armLeaArithIns w base? idx sc disp rd)

/-- Scratch-address aware `armLeaArithZext` (`Instr` builder). -/
@[expose] def armLeaArithZextScrIns (sa : Option (ScrAddr Reg)) (base? : Option Reg) (idx : Reg)
    (shift : Nat) (disp : Int64) (rd : Reg) :
    Option (List Instr × FlagMask × Option (ScrAddr Reg)) := do
  let d ← match rd with | .reg d => some d | .SP => none
  let ri ← match idx with | .reg ri => some ri | .SP => none
  match base? with
  | some (.reg rb) =>
    let amt ← armExtendAmount? shift
    if disp == 0 then some ([armAddUxtwI (.reg d) (.reg rb) ri amt], maskNone, sa)
    else
      match AddrScale.ofShift? shift with
      | some sc =>
        if sa == some (.idxShift true (.reg rb) (.reg ri) sc) then
          let addDisp ← armAddSubImmI? false .W64 d .X16 disp.toBitVec
          some ([addDisp], maskNone, sa)
        else
          let addDisp ← armAddSubImmI? false .W64 d d disp.toBitVec
          some ([armAddUxtwI (.reg d) (.reg rb) ri amt, addDisp], maskNone, sa)
      | none =>
        let addDisp ← armAddSubImmI? false .W64 d d disp.toBitVec
        some ([armAddUxtwI (.reg d) (.reg rb) ri amt, addDisp], maskNone, sa)
  | some .SP => none
  | none =>
    if !Nat.ble shift 32 then none
    else
      let mkSh (dst : XReg) : Instr :=
        if shift == 0 then armIselInsI (.ORR_s (zr dst .W32) (xzr .W32) (sh ri))
        else armIselInsI (.UBFM (zr dst .W64) (zr ri .W64) (64 - shift) 31)
      if disp == 0 then some ([mkSh d], maskNone, sa)
      else
        let addDisp ← armAddSubImmI? false .W64 d d disp.toBitVec
        some ([mkSh d, addDisp], maskNone, sa)

/-- Scratch-address aware `armLeaArithZext` returning clean directives and updated `ScrAddr`. -/
@[expose] def armLeaArithZextScr (sa : Option (ScrAddr Reg)) (base? : Option Reg) (idx : Reg)
    (shift : Nat) (disp : Int64) (rd : Reg) :
    Option (List Directive × FlagMask × Option (ScrAddr Reg)) :=
  (armLeaArithZextScrIns sa base? idx shift disp rd).map fun (c, cl, sa') =>
    (emitClean c, cl, sa')

/-- Lower 64-bit `rd := (base? + ((zext 32 64 idx) <<< shift) + disp)` (`Instr` builder). -/
@[expose] def armLeaArithZextIns (base? : Option Reg) (idx : Reg) (shift : Nat) (disp : Int64)
    (rd : Reg) : Option (List Instr × FlagMask) :=
  (armLeaArithZextScrIns none base? idx shift disp rd).map fun (c, cl, _) => (c, cl)

/-- Lower 64-bit `rd := (base? + ((zext 32 64 idx) <<< shift) + disp)` into AArch64 directives. -/
@[expose] def armLeaArithZext (base? : Option Reg) (idx : Reg) (shift : Nat) (disp : Int64)
    (rd : Reg) : Option (List Directive × FlagMask) :=
  emitCleanPair (armLeaArithZextIns base? idx shift disp rd)

/-- Finish a list of flag-setting compare instructions for `.flag c` or `.gpr (.reg d)`. -/
@[expose] def armCmpSeqFinish (cmpCode : List Instr) (cond : ArmCond)
    (dst : PDst Reg Empty ArmCond .bool) : Option (List Instr × FlagMask) :=
  match dst with
  | .flag c => if c == cond then some (cmpCode, maskNZCV) else none
  | .gpr (.reg d) => some (cmpCode ++ [armCset64I d cond], maskNZCV)
  | .gpr .SP | .vec _ => none

/-! ## 2. Fused Memory-Operand Compare (`armCmpMem`, `LDRSB`/`LDRSH` + `CMP`) -/

/-- `armCmpMem` targets `.flag cc` with `cc = armCmpCond o.swap ≠ armCmpCond o` (Rega's
`tryFuseCmp` swapped hint): emit the reversed compare `pb - mem`. -/
@[expose] def armCmpMemSwapped (o : CmpOp) : PDst Reg Empty ArmCond .bool → Bool
  | .flag cf => cf != armCmpCond o && cf == armCmpCond o.swap
  | _ => false

/-- Reversed compare `SUBS zr, pb, x17` (`pb` in `rb`/`x16`; `8`/`16`-bit sign/zero-extended to
32 bits per `sgn`) for the swapped-condition form of `armCmpMem`. -/
@[expose] def armCmpMemSwapSeq (sgn : Bool) (n : Nat) (pb : PArg Reg Empty ArmCond (.bits n)) :
    Option (List Instr) :=
  let rw := armWidthOf n
  match pb with
  | .gpr (.reg rb) =>
    if n == 8 || n == 16 then
      some [armExt32I sgn n .X16 rb, armIselInsI (.SUBS_s (xzr .W32) (zr .X16 .W32) (sh .X17))]
    else some [armIselInsI (.SUBS_s (xzr rw) (zr rb rw) (sh .X17))]
  | .imm cb =>
    if n == 8 || n == 16 then
      let c32 := if sgn then cb.signExtend 32 else cb.setWidth 32
      some (armMovImmI .X16 (c32.setWidth 64) ++
        [armIselInsI (.SUBS_s (xzr .W32) (zr .X16 .W32) (sh .X17))])
    else
      some (armMovImmI .X16 (cb.setWidth 64) ++
        [armIselInsI (.SUBS_s (xzr rw) (zr .X16 rw) (sh .X17))])
  | .gpr .SP | .vec _ => none

/-- Shared body of `armCmpMemIns` and `armCmpMemZextIdxIns`. -/
@[expose] def armCmpMemTailIns (o : CmpOp) (n : Nat) (setup : List Instr) (addr : AddrExpr)
    (pb : PArg Reg Empty ArmCond (.bits n)) (dst : PDst Reg Empty ArmCond .bool) :
    Option (List Instr × FlagMask) := do
  let sgn := armIsSignedCmp o
  let ldDir ← if (n == 8 || n == 16) && sgn then armLoadSextDirI n .X17 addr
              else armLoadDirI (.bits n) .X17 addr
  let rw := armWidthOf n
  if armCmpMemSwapped o dst then
    let sq ← armCmpMemSwapSeq sgn n pb
    armCmpSeqFinish (setup ++ [ldDir] ++ sq) (armCmpCond o.swap) dst
  else
    let cmpSeq ← match pb with
      | .gpr (.reg rb) =>
        if n == 8 || n == 16 then
          some [armExtCmpInstrI .W32 .X17 rb (armExtOfNarrow sgn n) .E0]
        else
          some [armIselInsI (.SUBS_s (xzr rw) (zr .X17 rw) (sh rb))]
      | .imm cb =>
        if n == 8 || n == 16 then
          let c32 := if sgn then cb.signExtend 32 else cb.setWidth 32
          match armCmpImmIns? .W32 .X17 c32 with
          | some cmp => some cmp
          | none => some (armMovImmI .X16 (c32.setWidth 64) ++
              [armIselInsI (.SUBS_s (xzr .W32) (zr .X17 .W32) (sh .X16))])
        else
          match armCmpImmIns? rw .X17 cb with
          | some cmp => some cmp
          | none => some (armMovImmI .X16 (cb.setWidth 64) ++
              [armIselInsI (.SUBS_s (xzr rw) (zr .X17 rw) (sh .X16))])
      | .gpr .SP | .vec _ => none
    armCmpSeqFinish (setup ++ [ldDir] ++ cmpSeq) (armCmpCond o) dst

/-- `true` when `armCmpMemTailIns` preserves `.X16`. -/
@[expose] def armCmpMemKeepX16 (o : CmpOp) (n : Nat)
    (pb : PArg Reg Empty ArmCond (.bits n)) (dst : PDst Reg Empty ArmCond .bool) : Bool :=
  if armCmpMemSwapped o dst then
    match pb with | .gpr (.reg _) => n == 32 || n == 64 | _ => false
  else
    match pb with
    | .gpr (.reg _) => true
    | .imm cb =>
      if n == 8 || n == 16 then
        let c32 := if armIsSignedCmp o then cb.signExtend 32 else cb.setWidth 32
        (armCmpImmIns? .W32 .X17 c32).isSome
      else (armCmpImmIns? (armWidthOf n) .X17 cb).isSome
    | _ => false

/-- Scratch-constant + scratch-address aware `armCmpMem` (`Instr` builder). -/
@[expose] def armCmpMemAddrScrIns (scr : List (Reg × BitVec 64)) (sa : Option (ScrAddr Reg))
    (o : CmpOp) (n : Nat) (a : AddrArg Reg) (pb : PArg Reg Empty ArmCond (.bits n))
    (dst : PDst Reg Empty ArmCond .bool) :
    Option (List Instr × FlagMask × List (Reg × BitVec 64) × Option (ScrAddr Reg)) := do
  if ![8, 16, 32, 64].contains n then none
  else
    let scale ← armMemScale (.bits n)
    if !armAddrValid scale a then none
    else
      let (setup, addr, scr1, sa1) := armSetupAddrScr2 scr sa scale a
      let (ci, cl) ← armCmpMemTailIns o n setup addr pb dst
      let keep16 := armCmpMemKeepX16 o n pb dst
      let scrOut := armKillScr (if keep16 then [.reg .X17] else [.reg .X16, .reg .X17]) scr1
      let saOut := if keep16 then sa1 else none
      some (ci, cl, scrOut, saOut)

/-- Scratch-constant + scratch-address aware `armCmpMem`. -/
@[expose] def armCmpMemAddrScr (scr : List (Reg × BitVec 64)) (sa : Option (ScrAddr Reg))
    (o : CmpOp) (n : Nat) (a : AddrArg Reg) (pb : PArg Reg Empty ArmCond (.bits n))
    (dst : PDst Reg Empty ArmCond .bool) :
    Option (List Directive × FlagMask × List (Reg × BitVec 64) × Option (ScrAddr Reg)) :=
  (armCmpMemAddrScrIns scr sa o n a pb dst).map fun (ci, cl, s', sa') =>
    (emitClean ci, cl, s', sa')

/-- Scratch-constant + scratch-address aware `armCmpMemZextIdx` (`Instr` builder). -/
@[expose] def armCmpMemZextIdxAddrScrIns (scr : List (Reg × BitVec 64)) (sa : Option (ScrAddr Reg))
    (o : CmpOp) (n : Nat) (base idx : Reg) (sc : AddrScale) (disp : Int64)
    (pb : PArg Reg Empty ArmCond (.bits n)) (dst : PDst Reg Empty ArmCond .bool) :
    Option (List Instr × FlagMask × List (Reg × BitVec 64) × Option (ScrAddr Reg)) := do
  if ![8, 16, 32, 64].contains n then none
  else
    let scale ← armMemScale (.bits n)
    let (setup, addr, scr1, sa1) ← armSetupAddrZextScr2 scr sa scale base idx sc disp
    let (ci, cl) ← armCmpMemTailIns o n setup addr pb dst
    let keep16 := armCmpMemKeepX16 o n pb dst
    let scrOut := armKillScr (if keep16 then [.reg .X17] else [.reg .X16, .reg .X17]) scr1
    let saOut := if keep16 then sa1 else none
    some (ci, cl, scrOut, saOut)

/-- Scratch-constant + scratch-address aware `armCmpMemZextIdx`. -/
@[expose] def armCmpMemZextIdxAddrScr (scr : List (Reg × BitVec 64)) (sa : Option (ScrAddr Reg))
    (o : CmpOp) (n : Nat) (base idx : Reg) (sc : AddrScale) (disp : Int64)
    (pb : PArg Reg Empty ArmCond (.bits n)) (dst : PDst Reg Empty ArmCond .bool) :
    Option (List Directive × FlagMask × List (Reg × BitVec 64) × Option (ScrAddr Reg)) :=
  (armCmpMemZextIdxAddrScrIns scr sa o n base idx sc disp pb dst).map fun (ci, cl, s', sa') =>
    (emitClean ci, cl, s', sa')

/-- Fused memory-operand compare `co.evalBits (load (.bits n) a) pb` (`Instr` builder). -/
@[expose] def armCmpMemIns (o : CmpOp) (n : Nat) (a : AddrArg Reg)
    (pb : PArg Reg Empty ArmCond (.bits n)) (dst : PDst Reg Empty ArmCond .bool) :
    Option (List Instr × FlagMask) :=
  (armCmpMemAddrScrIns [] none o n a pb dst).map fun (ci, cl, _) => (ci, cl)

/-- Fused `zext 32 64`-indexed memory-operand compare (`ldrsb [b, w, uxtw #k] + cmp`). -/
@[expose] def armCmpMemZextIdxIns (o : CmpOp) (n : Nat) (base idx : Reg) (sc : AddrScale)
    (disp : Int64) (pb : PArg Reg Empty ArmCond (.bits n)) (dst : PDst Reg Empty ArmCond .bool) :
    Option (List Instr × FlagMask) :=
  (armCmpMemZextIdxAddrScrIns [] none o n base idx sc disp pb dst).map fun (ci, cl, _) => (ci, cl)

/-- Fused memory-operand compare `co.evalBits (load (.bits n) a) pb` returning clean directives
and `maskNZCV`. -/
@[expose] def armCmpMem (o : CmpOp) (n : Nat) (a : AddrArg Reg)
    (pb : PArg Reg Empty ArmCond (.bits n)) (dst : PDst Reg Empty ArmCond .bool) :
    Option (List Directive × FlagMask) :=
  emitCleanPair (armCmpMemIns o n a pb dst)

/-- Fused `zext 32 64`-indexed memory-operand compare returning clean directives and `maskNZCV`. -/
@[expose] def armCmpMemZextIdx (o : CmpOp) (n : Nat) (base idx : Reg) (sc : AddrScale)
    (disp : Int64) (pb : PArg Reg Empty ArmCond (.bits n)) (dst : PDst Reg Empty ArmCond .bool) :
    Option (List Directive × FlagMask) :=
  emitCleanPair (armCmpMemZextIdxIns o n base idx sc disp pb dst)

/-! ## 2b. Fused Load + Zero-Compare Branch (`ldrb`/`ldrh` + `CBZ`/`CBNZ`/`TBZ`/`TBNZ`) -/

/-- Compare-against-zero branch lowering with `isZext : Bool` provenance. When `isZext = true`
at `n ∈ {8, 16}` for `.eq`/`.ne`/`.ule`/`.ugt`, emits 1-instruction `CBZ`/`CBNZ w_x, l` instead
of `UBFM` + `CBZ`/`CBNZ`. Falls back to `armCmpZeroJccIns` otherwise. -/
@[expose]
def armCmpZeroZextJccIns (isZext : Bool) (co : CmpOp) (n : Nat) (r : Reg) (l : Sym) :
    Option (List Instr × FlagMask) :=
  if isZext && (n == 8 || n == 16) then
    match r, co with
    | .reg x, .eq | .reg x, .ule =>
      some ([armIselInsI (w := .W32) (.CBZ (zr x .W32) (.label l))], maskNone)
    | .reg x, .ne | .reg x, .ugt =>
      some ([armIselInsI (w := .W32) (.CBNZ (zr x .W32) (.label l))], maskNone)
    | _, _ => armCmpZeroJccIns co n r l
  else armCmpZeroJccIns co n r l

/-- Clean directive lowering for `armCmpZeroZextJccIns`. -/
@[expose]
def armCmpZeroZextJcc (isZext : Bool) (co : CmpOp) (n : Nat) (r : Reg) (l : Sym) :
    Option (List Directive × FlagMask) :=
  emitCleanPair (armCmpZeroZextJccIns isZext co n r l)

/-- Fused `n ∈ {8, 16}` single-instruction zero-extending load `ld` into `.X17` (`ldrb`/`ldrh`, no
address setup) followed by a flag-preserving `co`-against-zero branch on `.X17` (`CBZ`/`CBNZ w17`
or `TBZ`/`TBNZ w17, #(n-1)`). -/
@[expose] def armCmpZeroMemJccTail (co : CmpOp) (n : Nat) (ld : Option (List Instr × FlagMask))
    (l : Sym) : Option (List Instr × FlagMask) := do
  if !(n == 8 || n == 16) then none
  else
    let (lc, _) ← ld
    match lc with
    | [li] =>
      let (bc, cl) ← armCmpZeroZextJccIns true co n (.reg .X17) l
      some (li :: bc, cl)
    | _ => none

/-- Fused `ldrb`/`ldrh [a]` + compare-against-zero branch (`GprIsa.cmpZeroMemJcc?`). -/
@[expose] def armCmpZeroMemJcc (co : CmpOp) (n : Nat) (a : AddrArg Reg) (l : Sym) :
    Option (List Directive × FlagMask) :=
  emitCleanPair (armCmpZeroMemJccTail co n (armLoadIns (.bits n) (.reg .X17) a) l)

/-- `zext 32 64`-indexed form of `armCmpZeroMemJcc` (`GprIsa.cmpZeroMemZextIdxJcc?`). -/
@[expose] def armCmpZeroMemZextIdxJcc (co : CmpOp) (n : Nat) (base idx : Reg) (sc : AddrScale)
    (disp : Int64) (l : Sym) : Option (List Directive × FlagMask) :=
  emitCleanPair
    (armCmpZeroMemJccTail co n (armLoadZextIdxIns (.bits n) (.reg .X17) base idx sc disp) l)

/-- Operand-order flag-reuse oracle (`some true` = `va - vb`) matching `armCmpMem`.
Guarantees full `FlagCmpOk ... false` on `32`/`64`-bit compares and signed `8`/`16`-bit
compares (`LDRSB`/`LDRSH` sign-extended to 32 bits). -/
@[expose] def armCmpMemFlagsOut (o : CmpOp) (n : Nat) (pb : PArg Reg Empty ArmCond (.bits n))
    (dst : PDst Reg Empty ArmCond .bool) : Option Bool :=
  if ![8, 16, 32, 64].contains n then none
  else if (n == 8 || n == 16) && !armIsSignedCmp o then none
  else
    let pbOk := match pb with | .gpr (.reg _) | .imm _ => true | _ => false
    let dstOk := match dst with
      | .gpr (.reg _) => true
      | .flag cf => cf == armCmpCond o
      | _ => false
    if pbOk && dstOk then some true else none

/-- Width-independent `GprIsa.cmpMemFlagsOut?` oracle for `armGpr`.
Returns `some true` (`mem - pb`) for signed comparisons (`LDRSB`/`LDRSH`/`LDR`), where
`FlagCmpOk ... false` holds at every supported width `n ∈ {8, 16, 32, 64}`. -/
@[expose] def armCmpMemFlagsOut? (o : CmpOp) (dst : PDst Reg Empty ArmCond .bool) : Option Bool :=
  if !armIsSignedCmp o then none
  else match dst with
    | .gpr (.reg _) => some true
    | .flag cf => if cf == armCmpCond o then some true else none
    | _ => none

/-- `aluZeroOut?` oracle for `armGpr`: `.add`/`.sub`/`.and` at `32`/`64` bits into `.gpr` leave
`== 0`/`!= 0` flags (`some true`) whenever `clob ≠ FlagMask.none`. -/
@[expose] def armAluZeroOut? {sig : List Ty} (w : Nat) (code : OpCode sig [.bits w])
    (pd : PDst Reg Empty ArmCond (.bits w)) : Option Bool :=
  if !(w == 32 || w == 64) then none
  else match pd with
    | .gpr (.reg _) =>
      match code with
      | .add (.bits _) | .sub (.bits _) | .and (.bits _) => some true
      | _ => none
    | _ => none

/-- `true` when `armCmpOpScrIns` never writes `.X16` (`ScrAddr` cache preserved). -/
@[expose] def armCmpKeepSa (o : CmpOp) (n : Nat)
    (pa pb : PArg Reg Empty ArmCond (.bits n)) (dst : PDst Reg Empty ArmCond .bool) : Bool :=
  match pa, pb with
  | .gpr (.reg ra), .imm cb =>
    (n == 32 || n == 64) || (cb == 0#n && (armZeroCmpIns? o n ra dst).isSome)
  | .gpr (.reg _), .gpr (.reg _) => n == 32 || n == 64
  | .imm ca, .gpr (.reg rb) =>
    if ca == 0#n then (n == 32 || n == 64) || (armZeroCmpIns? o.swap n rb dst).isSome
    else (n == 32 || n == 64) && (armCmpImmIns? (armWidthOf n) rb ca).isSome
  | _, _ => false

/-- Predicate for fallback scalar ops in `armOpScr`/`armOpAddrScr` that preserve `(X16, X17)` and
`.X16` `ScrAddr`. -/
@[expose] def armKeepScr {sig rs : List Ty} (code : OpCode sig rs)
    (pas : Tup (PArg Reg Empty ArmCond) sig) : Bool :=
  match sig, code, pas with
  | _, .copy _, _ | _, .zext _ _, _ | _, .sext _ _, _ | _, .trunc _ _, _
  | _, .bitcast _ _ _, _ | _, .ofBool _, _ | _, .neg _, _ | _, .not _, _ => true
  | _, .shl (.bits n), (.gpr (.reg _), .imm _, ())
  | _, .lshr (.bits n), (.gpr (.reg _), .imm _, ())
  | _, .ashr (.bits n), (.gpr (.reg _), .imm _, ()) => [8, 16, 32, 64].contains n
  | _, _, _ => false

/-- 8-op fast-path (`add`, `sub`, `mul`, `and`, `or`, `xor`, `cmp`, `select`) factored out of
`armOpAddrScr` so proofs split only on the 8 handled opcodes rather than all `OpCode` ctors. -/
@[expose] def armOpAddrScrFast? (scr : List (Reg × BitVec 64)) (sa : Option (ScrAddr Reg))
    {sig rs : List Ty} (code : OpCode sig rs) (pas : Tup (PArg Reg Empty ArmCond) sig)
    (dsts : Tup (PDst Reg Empty ArmCond) rs) (vh : VariantHint) :
    Option (Option (List Directive × FlagMask × List (Reg × BitVec 64) × Option (ScrAddr Reg))) :=
  match sig, rs, code, pas, dsts with
  | _, _, .add (.bits n), (pa, pb, ()), (.gpr (.reg d), ()) =>
    let sa' := match pa with | .gpr (.reg _) => sa | _ => none
    some ((armBinOpFlagsScrIns scr .add n pa pb d vh).map fun (c, cl, s') =>
      (emitClean c, cl, s', sa'))
  | _, _, .sub (.bits n), (pa, pb, ()), (.gpr (.reg d), ()) =>
    let sa' := match pa with | .gpr (.reg _) => sa | _ => none
    some ((armBinOpFlagsScrIns scr .sub n pa pb d vh).map fun (c, cl, s') =>
      (emitClean c, cl, s', sa'))
  | _, _, .mul (.bits n), (pa, pb, ()), (.gpr (.reg d), ()) =>
    let sa' := match pa, pb with | .gpr (.reg _), _ | _, .gpr (.reg _) => sa | _, _ => none
    some ((armBinOpScrIns scr .mul n pa pb d).map fun (c, cl, s') => (emitClean c, cl, s', sa'))
  | _, _, .and (.bits n), (pa, pb, ()), (.gpr (.reg d), ()) =>
    let sa' := match pa with | .gpr (.reg _) => sa | _ => none
    some ((armBinOpFlagsScrIns scr .and n pa pb d vh).map fun (c, cl, s') =>
      (emitClean c, cl, s', sa'))
  | _, _, .or (.bits n), (pa, pb, ()), (.gpr (.reg d), ()) =>
    let sa' := match pa with | .gpr (.reg _) => sa | _ => none
    some ((armBinOpScrIns scr .or n pa pb d).map fun (c, cl, s') => (emitClean c, cl, s', sa'))
  | _, _, .xor (.bits n), (pa, pb, ()), (.gpr (.reg d), ()) =>
    let sa' := match pa with | .gpr (.reg _) => sa | _ => none
    some ((armBinOpScrIns scr .xor n pa pb d).map fun (c, cl, s') => (emitClean c, cl, s', sa'))
  | _, _, .cmp o (.bits n) _ rfl, (pa, pb, ()), (dst, ()) =>
    let sa' := if armCmpKeepSa o n pa pb dst then sa else none
    some ((armCmpOpScrIns scr o n pa pb dst).map fun (c, cl, s') => (emitClean c, cl, s', sa'))
  | _, _, .select (.bits n), (pc, pa, pb, ()), (.gpr (.reg d), ()) =>
    let sa' := match pa with | .gpr (.reg _) => sa | _ => none
    some ((armSelectOpScrIns scr n pc pa pb d).map fun (c, cl, s') => (emitClean c, cl, s', sa'))
  | _, _, _, _, _ => none

/-- Scratch-constant + scratch-address aware `armOp` preserving `.X16` `ScrAddr` across ALU/cmp/
select/copy/shift ops that never write `.X16`. -/
@[expose]
def armOpAddrScr (scr : List (Reg × BitVec 64)) (sa : Option (ScrAddr Reg)) {sig rs : List Ty}
    (code : OpCode sig rs) (pas : Tup (PArg Reg Empty ArmCond) sig)
    (dsts : Tup (PDst Reg Empty ArmCond) rs) (vh : VariantHint) :
    Option (List Directive × FlagMask × List (Reg × BitVec 64) × Option (ScrAddr Reg)) :=
  match armOpAddrScrFast? scr sa code pas dsts vh with
  | some res => res
  | none =>
    (armOp code pas dsts vh).map fun (c, cl) =>
      let keep := armKeepScr code pas
      (c, cl, if keep then scr else [], if keep then sa else none)

/-- Scratch-aware `armOp` preserving `(X16, X17)` constants across ALU/cmp/select and simple
non-scratch scalar ops (`OPT-7b`). -/
@[expose] def armOpScr (scr : List (Reg × BitVec 64)) {sig rs : List Ty} (code : OpCode sig rs)
    (pas : Tup (PArg Reg Empty ArmCond) sig) (dsts : Tup (PDst Reg Empty ArmCond) rs)
    (vh : VariantHint) : Option (List Directive × FlagMask × List (Reg × BitVec 64)) :=
  (armOpAddrScr scr none code pas dsts vh).map fun (c, cl, s, _) => (c, cl, s)

/-- Lower `rd := ra ± rn * rm` at width `32` or `64` via single-instruction `MADD`/`MSUB`
(`Instr` builder). -/
@[expose] def armMulAddIns (w : Nat) (isSub : Bool) (rn rm ra rd : Reg) :
    Option (List Instr × FlagMask) :=
  if !(w == 32 || w == 64) then none
  else
    match rn, rm, ra, rd with
    | .reg n, .reg m, .reg a, .reg d =>
      let rw := armWidthOf w
      let ins := if isSub
        then armIselInsI (.MSUB (zr d rw) (zr n rw) (zr m rw) (zr a rw))
        else armIselInsI (.MADD (zr d rw) (zr n rw) (zr m rw) (zr a rw))
      some ([ins], maskNone)
    | _, _, _, _ => none

/-- Lower `rd := ra ± rn * rm` at width `32` or `64` into clean AArch64 directives. -/
@[expose] def armMulAdd (w : Nat) (isSub : Bool) (rn rm ra rd : Reg) :
    Option (List Directive × FlagMask) :=
  emitCleanPair (armMulAddIns w isSub rn rm ra rd)

/-- `.gprZ`-carry-aware `addc n` (`Instr` builder): elides `and w16, w_rc, #1` when
`isZ (.reg rc) = true` (`rc` already holds `0#64` or `1#64`). -/
@[expose] def armAddcOpZIns (isZ : Reg → Bool) (n : Nat)
    (pa pb : PArg Reg Empty ArmCond (.bits n)) (cin : PArg Reg Empty ArmCond .bool)
    (d : XReg) (cout : PDst Reg Empty ArmCond .bool) (vh : VariantHint) :
    Option (List Instr × FlagMask) :=
  match cin with
  | .gpr (.reg rc) =>
    if !isZ (.reg rc) then armAddcOpIns n pa pb cin d cout vh
    else if !(n == 32 || n == 64) || vh != .default then none
    else do
      let w := armWidthOf n
      let post : Option (List Instr) := match cout with
        | .flag .cs => some []
        | .gpr (.reg dc) => if dc == d then none else some [armCset64I dc .cs]
        | _ => none
      let p ← post
      let main : Option (List Instr) := match pa, pb with
        | .gpr (.reg ra), .imm cb =>
          if cb == 0#n then
            some [armIselInsI (.ADDS_s (zr d w) (zr ra w) (sh rc))]
          else do
            let (cb', rb) ← armArgInZrIns .X17 w pb
            some ([armIselInsI (.SUBS_e (xzr .W32) (.low (.reg rc) .W32)
                    (.imm { imm := .int64 1, shift := .S0 }))] ++
              cb' ++ [armIselInsI (.ADCS (zr d w) (zr ra w) rb)])
        | .imm ca, .gpr (.reg rb) =>
          if ca == 0#n then
            some [armIselInsI (.ADDS_s (zr d w) (zr rb w) (sh rc))]
          else do
            let (ca', ra) ← armArgInZrIns .X16 w pa
            some ([armIselInsI (.SUBS_e (xzr .W32) (.low (.reg rc) .W32)
                    (.imm { imm := .int64 1, shift := .S0 }))] ++
              ca' ++ [armIselInsI (.ADCS (zr d w) ra (zr rb w))])
        | _, _ => do
          let (ca, ra) ← armArgInZrIns .X16 w pa
          let (cb, rb) ← armArgInZrIns .X17 w pb
          some ([armIselInsI (.SUBS_e (xzr .W32) (.low (.reg rc) .W32)
                  (.imm { imm := .int64 1, shift := .S0 }))] ++
            ca ++ cb ++ [armIselInsI (.ADCS (zr d w) ra rb)])
      let m ← main
      some (m ++ p, maskNZCV)
  | _ => armAddcOpIns n pa pb cin d cout vh

/-- `.gprZ`-borrow-aware `subb n` (`Instr` builder): elides `and w16, w_rc, #1` on `pb = 0#n`
when `isZ (.reg rc) = true`. -/
@[expose] def armSubbOpZIns (isZ : Reg → Bool) (n : Nat)
    (pa pb : PArg Reg Empty ArmCond (.bits n)) (bin : PArg Reg Empty ArmCond .bool)
    (d : XReg) (bout : PDst Reg Empty ArmCond .bool) (vh : VariantHint) :
    Option (List Instr × FlagMask) :=
  match bin, pa, pb with
  | .gpr (.reg rc), .gpr (.reg ra), .imm cb =>
    if isZ (.reg rc) && cb == 0#n then
      if !(n == 32 || n == 64) || vh != .default then none
      else do
        let w := armWidthOf n
        let post : Option (List Instr) := match bout with
          | .flag .cc => some []
          | .gpr (.reg dc) => if dc == d then none else some [armCset64I dc .cc]
          | _ => none
        let p ← post
        some ([armIselInsI (.SUBS_s (zr d w) (zr ra w) (sh rc))] ++ p, maskNZCV)
    else armSubbOpIns n pa pb bin d bout vh
  | _, _, _ => armSubbOpIns n pa pb bin d bout vh

/-- `.gprZ`-operand scalar `opZ?` `Instr` dispatcher for `addc`/`subb`. -/
@[expose] def armOpZIns (isZ : Reg → Bool) :
    {sig rs : List Ty} → OpCode sig rs → Tup (PArg Reg Empty ArmCond) sig →
    Tup (PDst Reg Empty ArmCond) rs → VariantHint → Option (List Instr × FlagMask)
  | _, _, .addc n, (pa, pb, cin, ()), (.gpr (.reg d), cout, ()), vh =>
    armAddcOpZIns isZ n pa pb cin d cout vh
  | _, _, .subb n, (pa, pb, bin, ()), (.gpr (.reg d), bout, ()), vh =>
    armSubbOpZIns isZ n pa pb bin d bout vh
  | _, _, _, _, _, _ => none

/-- Clean-directive `.gprZ`-operand scalar `opZ?` hook for `armGpr`. -/
@[expose] def armOpZ (isZ : Reg → Bool) {sig rs : List Ty} (code : OpCode sig rs)
    (pas : Tup (PArg Reg Empty ArmCond) sig) (dsts : Tup (PDst Reg Empty ArmCond) rs)
    (vh : VariantHint) : Option (List Directive × FlagMask) :=
  emitCleanPair (armOpZIns isZ code pas dsts vh)

/-- Both `.gpr` outputs of `addc n` / `subb n` (`n ∈ {32, 64}`) satisfy `AbiGprHolds`
(`PDstHoldsZ`). -/
@[expose] def armZeroExtOpZ : {sig rs : List Ty} → OpCode sig rs →
    Tup (PArg Reg Empty ArmCond) sig → Tup (PDst Reg Empty ArmCond) rs → Bool
  | _, _, .addc n, _, _ => n == 32 || n == 64
  | _, _, .subb n, _, _ => n == 32 || n == 64
  | _, _, _, _, _ => false

/-- Translate generic `BitfieldOp` to `ArmBitfieldOp`. -/
@[expose] def armOfBitfieldOp : BitfieldOp → ArmBitfieldOp
  | .ubfx => .ubfx
  | .sbfx => .sbfx
  | .ubfiz => .ubfiz

/-- `GprIsa.bitfield?` adapter onto `armBitfield?`. -/
@[expose] def armBitfieldHook (op : BitfieldOp) (w : Nat) (rn : Reg) (lsb width : Nat)
    (rd : Reg) : Option (List Directive × FlagMask) :=
  armBitfield? (armOfBitfieldOp op) w rn lsb width rd

/-- `GprIsa.selectExt?` adapter onto `armSelectExt?` (`CSINC`/`CINC`/`CSINV`/`CINV`). -/
@[expose] def armSelectExtHook (isInv : Bool) (n : Nat) (pc : PArg Reg Empty ArmCond .bool)
    (ra rb : Reg) (opFirst : Bool) (rd : Reg) : Option (List Directive × FlagMask) :=
  armSelectExt? (if isInv then .inv else .inc) n pc ra rb opFirst rd

/-- `GprIsa.shiftInvAlu?` adapter onto `armShiftInvBitwise`, restricted to `.or _` (`ORN_s`,
supported by `AsmV2.selectEncoding`). -/
@[expose] def armShiftInvAluHook (w : Nat) (c : OpCode [.bits w, .bits w] [.bits w])
    (ra rb : Reg) (sh : AluShift) (k : Nat) (rd : Reg) : Option (List Directive × FlagMask) :=
  match c with
  | .or _ => armShiftInvBitwise w c ra rb sh k rd
  | _ => none

/-- `GprIsa.shiftCmnNegEqNe?` adapter onto `armShiftedCmnNeg?` (`o ∈ {.eq, .ne}`). -/
@[expose] def armShiftCmnNegEqNeHook (o : CmpOp) (w : Nat) (ra rb : Reg) (sh : AluShift)
    (k : Nat) (lhsShiftNeg : Bool) (dst : PDst Reg Empty ArmCond .bool) :
    Option (List Directive × FlagMask) :=
  if o == .eq || o == .ne then armShiftedCmnNeg? o w ra rb (armAluShift sh) k lhsShiftNeg dst
  else none

/-- AArch64 `GprIsa` instance over `LeanQbe.T.Arm64.Base`. -/
@[expose, reducible] def armGpr : GprIsa Reg Empty ArmCond Directive where
  condReads := armCondReads
  negCond := armNegCond
  zeroFlags := armZeroFlags
  clearFlags := armClearFlags
  mov := armMov
  movi := armMovi
  setcc := armSetcc
  jmp := armJmp
  jcc := armJcc
  jnzGpr := armJnzGpr
  op := armOp
  load := armLoad
  store := armStore
  supportsScalarOp := armSupportsScalarOp
  cmpFlags := [.eq, .ne, .lt, .ge, .le, .gt, .ls, .hi]
  zeroUpper32Load := true
  zeroExtLoad := true
  zeroUpper32Op := armZeroUpper32Op
  elideZext32 := true
  testOp := armTestOp
  loadSext := armLoadSext
  cmpZeroJcc := armCmpZeroJcc
  testJcc := armTestJcc
  leaArith := armLeaArith
  zeroUpper32LeaArith := true
  loadZextIdx := armLoadZextIdx
  loadSextZextIdx := armLoadSextZextIdx
  cmpMemZextIdx := armCmpMemZextIdx
  storeZextIdx := armStoreZextIdx
  leaArithZext := armLeaArithZext
  cmpMem := armCmpMem
  jnzGprInv? := some armJnzGprInv
  condOfCmp? := some ∘ armCmpCond
  boolFlagOut? := armBoolFlagOut
  cmpFlagsOut? := armCmpFlagsOut
  aluZeroOut? := armAluZeroOut?
  hasTestFlags := true
  cmpMemFlagsOut? := armCmpMemFlagsOut?
  addrCse := true
  widenZextCmp := true
  shiftAlu := armShiftAlu
  zeroUpper32ShiftAlu := true
  deferShiftAlu := true
  shiftCmp := armShiftCmp
  shiftCmpFlagsOut? := armShiftedCmpFlagsOut
  zeroExtOp := armZeroExtOp
  zeroExtBoolCmp := true
  zeroExtSetcc := true
  preferRegImm? := some armPreferRegImm
  preferRegImmArg? := some armPreferRegImmArg
  preferStoreRegImm := armPreferStoreRegImm
  mulHi? := some armMulHi
  storeScr? := some armStoreScr
  storeZextIdxScr? := some armStoreZextIdxScr
  loadScr? := some armLoadScr
  loadZextIdxScr? := some armLoadZextIdxScr
  opScr? := some armOpScr
  ccmp? := some armCcmp
  selectNeg? := some armSelectNeg
  zeroUpper32SelectNeg := true
  mulAdd? := some armMulAdd
  zeroUpper32MulAdd := true
  storeAddrScr? := some armStoreAddrScr
  storeZextIdxAddrScr? := some armStoreZextIdxAddrScr
  loadAddrScr? := some armLoadAddrScr
  loadZextIdxAddrScr? := some armLoadZextIdxAddrScr
  opAddrScr? := some armOpAddrScr
  leaArithScr? := some armLeaArithScr
  leaArithZextScr? := some armLeaArithZextScr
  scrAddrReg? := some (.reg .X16)
  cmpMemAddrScr? := some armCmpMemAddrScr
  cmpMemZextIdxAddrScr? := some armCmpMemZextIdxAddrScr
  loadSextAddrScr? := some armLoadSextAddrScr
  loadSextZextIdxAddrScr? := some armLoadSextZextIdxAddrScr
  cmpZeroMemJcc? := some armCmpZeroMemJcc
  cmpZeroMemZextIdxJcc? := some armCmpZeroMemZextIdxJcc
  opZ? := some armOpZ
  zeroExtOpZ := armZeroExtOpZ
  bitfield? := some armBitfieldHook
  zeroUpper32Bitfield := true
  selectExt? := some armSelectExtHook
  zeroUpper32SelectExt := true
  shiftInvAlu? := some armShiftInvAluHook
  zeroUpper32ShiftInvAlu := true
  shiftTest? := some armShiftTest
  shiftCmnZero? := some armShiftCmnZero
  cmnImmZero? := some armCmnImmZero?
  shiftCmnNegEqNe? := some armShiftCmnNegEqNeHook

end LeanQbe.T.Arm64
