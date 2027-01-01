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
set_option compiler.extract_closed false

public section

namespace LeanQbe.T.Arm64

open LeanQbe.T Kraken.AArch64

/-- Flag-setting binary ALU `Instr` (`ADDS_s`/`SUBS_s`/`ANDS_s`). -/
@[expose] def armBinDirFlagsI (k : ArmBinK) (w : RegWidth) (d ra rb : XReg) : Instr :=
  ArmBinK.casesOn k
    (armIselInsI (.ADDS_s (zr d w) (zr ra w) (sh rb)))
    (armIselInsI (.SUBS_s (zr d w) (zr ra w) (sh rb)))
    (armBinDirI .mul w d ra rb)
    (armIselInsI (.ANDS_s (zr d w) (zr ra w) (sh rb)))
    (armBinDirI .or w d ra rb)
    (armBinDirI .xor w d ra rb)

/-- Flag-setting 12-bit immediate add/sub (`ADDS_e`/`SUBS_e`), flipping sign for neg imms. -/
@[expose] def armAddSubImmFlagsI? {n : Nat} (isSub : Bool) (w : RegWidth) (d rx : XReg)
    (c : BitVec n) : Option Instr :=
  Option.casesOn (armImm12? c)
    (Option.casesOn (armImm12? (-c)) none fun ei =>
      some (armIselInsI (if isSub then .ADDS_e (zr d w) (.low (.reg rx) w) ei
        else .SUBS_e (zr d w) (.low (.reg rx) w) ei)))
    fun ei =>
      some (armIselInsI (if isSub then .SUBS_e (zr d w) (.low (.reg rx) w) ei
        else .ADDS_e (zr d w) (.low (.reg rx) w) ei))

/-- Flag-setting logical-immediate `ANDS_i`. -/
@[expose] def armLogicImmFlagsDirI (k : ArmBinK) (w : RegWidth) (d ra : XReg) (imm : Int64) :
    Option Instr :=
  ArmBinK.casesOn k none none none
    (some (armIselInsI (.ANDS_i (zr d w) (zr ra w) (.int64 imm)))) none none

/-- Scratch-constant-aware flag-setting ALU lowering for `n ∈ {32, 64}` and
`k ∈ {.add, .sub, .and}`. -/
@[expose] def armBinOpFlagsScrCore (scr : List (Reg × BitVec 64)) (k : ArmBinK) (n : Nat)
    (pa pb : PArg Reg Empty ArmCond (.bits n)) (d : XReg) :
    Option (List Instr × FlagMask × List (Reg × BitVec 64)) :=
  let R := Option (List Instr × FlagMask × List (Reg × BitVec 64))
  let w := armWidthOf n
  let fb (a b : PArg Reg Empty ArmCond (.bits n)) : R :=
    armArgInScr scr .X16 a >>= fun p1 => armArgInScr p1.2.2 .X17 b >>= fun p2 =>
      some (p1.1 ++ p2.1 ++ [armBinDirFlagsI k w d p1.2.1 p2.2.1], maskNZCV, p2.2.2)
  let onAddSubImm (isSub : Bool) (r : XReg) (c : BitVec n) (fallback : R) : R :=
    match armAddSubImmFlagsI? isSub w d r c with
    | some dir => some ([dir], maskNZCV, scr)
    | none => fallback
  let onAndImm (r : XReg) (c : BitVec n) (isLhs : Bool) : R :=
    let c64 := c.setWidth 64
    if c == 0#n then
      some ([armIselInsI (.ANDS_s (zr d w) (xzr w) { reg := xzr w, amount := 0, shift := .LSL })],
        maskNZCV, scr)
    else if c == ~~~0#n then
      some ([armIselInsI (.ANDS_s (zr d w) (zr r w) (sh r))], maskNZCV, scr)
    else if armIsValidLogicalImm w c64 then
      armLogicImmFlagsDirI .and w d r (Int64.ofBitVec c64) >>= fun dir =>
        some ([dir], maskNZCV, scr)
    else if isLhs then
      armArgInScr scr .X16 (.imm c) >>= fun p =>
        some (p.1 ++ [armBinDirFlagsI .and w d p.2.1 r], maskNZCV, p.2.2)
    else
      armArgInScr scr .X17 (.imm c) >>= fun p =>
        some (p.1 ++ [armBinDirFlagsI .and w d r p.2.1], maskNZCV, p.2.2)
  let onPair (onRI : XReg → BitVec n → R) (onIR : BitVec n → XReg → R) : R :=
    PArg.casesOn (motive := fun t _ => (Val t → R) → R) pa
      (fun r1 _ => XRegOrSp.casesOn r1 (fun ra =>
        PArg.casesOn (motive := fun t _ => (Val t → R) → R) pb
          (fun r2 _ => fb (.gpr (.reg ra)) (.gpr r2)) (fun v _ => Empty.elim v) (fun _ _ => none)
          (fun cb kk => kk cb) (onRI ra)) (fb (.gpr .SP) pb))
      (fun v _ => Empty.elim v) (fun _ _ => none) (fun ca kk => kk ca) fun ca =>
        PArg.casesOn (motive := fun t _ => (Val t → R) → R) pb
          (fun r2 _ => XRegOrSp.casesOn r2 (onIR ca) (fb (.imm ca) (.gpr .SP)))
          (fun v _ => Empty.elim v) (fun _ _ => none) (fun cb kk => kk cb)
          fun cb => fb (.imm ca) (.imm cb)
  ArmBinK.casesOn k
    (onPair
      (fun ra cb => onAddSubImm false ra cb <| armArgInScr scr .X17 (.imm cb) >>= fun p =>
        some (p.1 ++ [armBinDirFlagsI .add w d ra p.2.1], maskNZCV, p.2.2))
      (fun ca rb => onAddSubImm false rb ca <| armArgInScr scr .X16 (.imm ca) >>= fun p =>
        some (p.1 ++ [armBinDirFlagsI .add w d p.2.1 rb], maskNZCV, p.2.2)))
    (onPair
      (fun ra cb => onAddSubImm true ra cb <| armArgInScr scr .X17 (.imm cb) >>= fun p =>
        some (p.1 ++ [armBinDirFlagsI .sub w d ra p.2.1], maskNZCV, p.2.2))
      (fun ca rb =>
        if ca == 0#n then some ([armIselInsI (.SUBS_s (zr d w) (xzr w) (sh rb))], maskNZCV, scr)
        else if ca == ~~~0#n then
          some ([armIselInsI (.ORN_s (zr d w) (xzr w) (sh rb))], maskNone, scr)
        else armArgInScr scr .X16 (.imm ca) >>= fun p =>
          some (p.1 ++ [armBinDirFlagsI .sub w d p.2.1 rb], maskNZCV, p.2.2)))
    (fb pa pb) (onPair (fun ra cb => onAndImm ra cb false) (fun ca rb => onAndImm rb ca true))
    (fb pa pb) (fb pa pb)

/-- Whether `vh` forces flag-preserving `armBinOpIns` for add/sub/and (`SpillFlags`). -/
@[expose] def armUsePlainBin {n : Nat} (vh : VariantHint)
    (pa pb : PArg Reg Empty ArmCond (.bits n)) : Bool :=
  let regImm : Bool :=
    PArg.casesOn (motive := fun _ _ => Bool) pa
      (fun _ => PArg.casesOn (motive := fun _ _ => Bool) pb
        (fun _ => false) (fun _ => false) (fun _ => false) (fun _ => true))
      (fun _ => false) (fun _ => false)
      (fun _ => PArg.casesOn (motive := fun _ _ => Bool) pb
        (fun _ => true) (fun _ => false) (fun _ => false) (fun _ => false))
  VariantHint.casesOn vh false false false false regImm (fun _ => regImm) true

/-- Scratch-constant-aware flag-aware `armBinOpScrIns` respecting `.noFlags` / `.disp` /
`.decInc`. -/
@[expose] def armBinOpFlagsScrIns (scr : List (Reg × BitVec 64)) (k : ArmBinK) (n : Nat)
    (pa pb : PArg Reg Empty ArmCond (.bits n)) (d : XReg) (vh : VariantHint) :
    Option (List Instr × FlagMask × List (Reg × BitVec 64)) :=
  let isFlagAlu : Bool := ArmBinK.casesOn k true true false true false false
  if !isFlagAlu || !(n == 32 || n == 64) || armUsePlainBin vh pa pb then
    armBinOpScrIns scr k n pa pb d
  else
    armBinOpFlagsScrCore scr k n pa pb d

/-- Flag-aware `armBinOpIns` respecting `.noFlags` / `.disp` / `.decInc`. -/
@[expose] def armBinOpFlagsIns (k : ArmBinK) (n : Nat)
    (pa pb : PArg Reg Empty ArmCond (.bits n)) (d : XReg) (vh : VariantHint) :
    Option (List Instr × FlagMask) :=
  (armBinOpFlagsScrIns [] k n pa pb d vh).map fun (c, cl, _) => (c, cl)

/-- Map IR `PrefetchHint` to Kraken AArch64 `PrefetchOp`. -/
@[expose] def armPrefetchOp (h : PrefetchHint) : PrefetchOp :=
  PrefetchHint.casesOn h .pldl1keep .pldl2keep

/-- Scalar `OpCode` lowering for AArch64 (`Instr` builder). -/
@[expose]
def armOpIns {sig rs : List Ty} (code : OpCode sig rs) (pas : Tup (PArg Reg Empty ArmCond) sig)
    (dsts : Tup (PDst Reg Empty ArmCond) rs) (vh : VariantHint) : Option (List Instr × FlagMask) :=
  let R := Option (List Instr × FlagMask)
  let gprD {t : Ty} (pd : PDst Reg Empty ArmCond t) (f : XReg → R) : R :=
    PDst.casesOn (motive := fun _ _ => R) pd (fun r => XRegOrSp.casesOn r f none)
      (fun _ => none) (fun _ => none)
  let onCopy (t : Ty) : Tup (PArg Reg Empty ArmCond) [t] → Tup (PDst Reg Empty ArmCond) [t] → R :=
    Ty.casesOn (motive := fun t => Tup (PArg Reg Empty ArmCond) [t] →
        Tup (PDst Reg Empty ArmCond) [t] → R) t
      (fun pas dsts => gprD dsts.1 fun d => armBoolOpIns (.copy .bool) pas d)
      (fun n pas dsts => gprD dsts.1 fun d =>
        if [8, 16, 32, 64].contains n then armCopyBitsIns n pas.1 d else none)
      (fun _ _ _ => none) (fun _ _ _ _ => none)
  let onBin (fBits : (n : Nat) → PArg Reg Empty ArmCond (.bits n) →
      PArg Reg Empty ArmCond (.bits n) → XReg → R)
      (fBool? : Option (Tup (PArg Reg Empty ArmCond) [.bool, .bool] → XReg → R)) (t : Ty) :
      Tup (PArg Reg Empty ArmCond) [t, t] → Tup (PDst Reg Empty ArmCond) [t] → R :=
    Ty.casesOn (motive := fun t => Tup (PArg Reg Empty ArmCond) [t, t] →
        Tup (PDst Reg Empty ArmCond) [t] → R) t
      (fun pas dsts => Option.casesOn fBool? none fun fb => gprD dsts.1 (fb pas))
      (fun n pas dsts => gprD dsts.1 (fBits n pas.1 pas.2.1))
      (fun _ _ _ => none) (fun _ _ _ _ => none)
  let onBinBits (f : (n : Nat) → PArg Reg Empty ArmCond (.bits n) →
      PArg Reg Empty ArmCond (.bits n) → XReg → R) (n : Nat)
      (pas : Tup (PArg Reg Empty ArmCond) [.bits n, .bits n])
      (dsts : Tup (PDst Reg Empty ArmCond) [.bits n]) := gprD dsts.1 (f n pas.1 pas.2.1)
  let onBitcnt (mk : (w : RegWidth) → XReg → XReg → List Instr) (n : Nat)
      (pas : Tup (PArg Reg Empty ArmCond) [.bits n])
      (dsts : Tup (PDst Reg Empty ArmCond) [.bits n]) :=
    gprD dsts.1 fun d => if !(n == 32 || n == 64) then none else
      armArgInIns .X16 pas.1 >>= fun p => some (p.1 ++ mk (armWidthOf n) d p.2, maskNone)
  let onUnArg (mkImm : {n : Nat} → BitVec n → BitVec n)
      (mkReg : (w : RegWidth) → XReg → XReg → Instr) (n : Nat)
      (pa : PArg Reg Empty ArmCond (.bits n)) (d : XReg) : R :=
    if ![8, 16, 32, 64].contains n then none
    else match pa with
      | .imm c => some (armMovImmI d ((mkImm c).setWidth 64), maskNone)
      | .gpr (.reg rx) => some ([mkReg (armWidthOf n) d rx], maskNone)
      | .gpr .SP => none
  let n0 {γ δ : Type} (_ : γ) (_ : δ) : R := none
  let n1 {α : Type} {γ δ : α → Type} (a : α) (_ : γ a) (_ : δ a) : R := none
  let n2 {α β : Type} {γ δ : α → β → Type} (a : α) (b : β) (_ : γ a b) (_ : δ a b) : R := none
  let n3 {α β ε : Type} {γ δ : α → β → ε → Type} (a : α) (b : β) (c : ε)
      (_ : γ a b c) (_ : δ a b c) : R := none
  @OpCode.casesOn (fun s r _ => Tup (PArg Reg Empty ArmCond) s →
      Tup (PDst Reg Empty ArmCond) r → R) sig rs code
    onCopy (onBin (fun n pa pb d => armBinOpFlagsIns .add n pa pb d vh) none)
    (onBin (fun n pa pb d => armBinOpFlagsIns .sub n pa pb d vh) none)
    (onBin (armBinOpIns .mul) none)
    (fun t => Ty.casesOn (motive := fun t => Tup (PArg Reg Empty ArmCond) [t] →
        Tup (PDst Reg Empty ArmCond) [t] → R) t (fun _ _ => none)
      (fun n pas dsts => gprD dsts.1
        (onUnArg (- ·) (fun w d r => armIselInsI (.SUB_s (zr d w) (xzr w) (sh r))) n pas.1))
      (fun _ _ _ => none) (fun _ _ _ _ => none))
    (onBin (fun n pa pb d => armBinOpFlagsIns .and n pa pb d vh)
      (some fun pas d => armBoolOpIns (.and .bool) pas d))
    (onBin (armBinOpIns .or) (some fun pas d => armBoolOpIns (.or .bool) pas d))
    (onBin (armBinOpIns .xor) (some fun pas d => armBoolOpIns (.xor .bool) pas d))
    (fun t => Ty.casesOn (motive := fun t => Tup (PArg Reg Empty ArmCond) [t] →
        Tup (PDst Reg Empty ArmCond) [t] → R) t
      (fun pas dsts => gprD dsts.1 fun d => armBoolOpIns (.not .bool) pas d)
      (fun n pas dsts => gprD dsts.1
        (onUnArg (~~~ ·) (fun w d r => armIselInsI (.ORN_s (zr d w) (xzr w) (sh r))) n pas.1))
      (fun _ _ _ => none) (fun _ _ _ _ => none))
    n2 (onBin (armShiftOpIns .shl) none) (onBin (armShiftOpIns .lshr) none)
    (onBin (armShiftOpIns .ashr) none) (onBin (armRotOpIns true) none)
    (onBin (armRotOpIns false) none)
    (fun n pas dsts => gprD dsts.1 fun d => armFunnelOpIns true n pas.1 pas.2.1 pas.2.2.1 d)
    (fun n pas dsts => gprD dsts.1 fun d => armFunnelOpIns false n pas.1 pas.2.1 pas.2.2.1 d)
    (fun t => Ty.casesOn (motive := fun t => Tup (PArg Reg Empty ArmCond) [t] →
        Tup (PDst Reg Empty ArmCond) [t] → R) t (fun _ _ => none)
      (fun n pas dsts => gprD dsts.1 fun d => if ![16, 32, 64].contains n then none else
        armArgInIns .X16 pas.1 >>= fun p =>
          let dir := if n == 16 then armIselInsI (.REV16 (zr d .W32) (zr p.2 .W32))
                     else if n == 32 then armIselInsI (.REV (zr d .W32) (zr p.2 .W32))
                     else armIselInsI (.REV (zr d .W64) (zr p.2 .W64))
          some (p.1 ++ [dir], maskNone))
      (fun _ _ _ => none) (fun _ _ _ _ => none))
    (onBitcnt fun w d ra => [armIselInsI (.CLZ (zr d w) (zr ra w))])
    (onBitcnt fun w d ra => [armIselInsI (.CLS (zr d w) (zr ra w))])
    (onBitcnt fun w d ra => [armIselInsI (.RBIT (zr d w) (zr ra w))])
    (onBitcnt fun w d ra =>
      [armIselInsI (.RBIT (zr d w) (zr ra w)), armIselInsI (.CLZ (zr d w) (zr d w))])
    n1
    (fun o t m h => Ty.casesOn (motive := fun t => (h : m = t.mask) →
        Tup (PArg Reg Empty ArmCond) [t, t] → Tup (PDst Reg Empty ArmCond) [m] → R) t
      (fun _ _ _ => none)
      (fun n h pas dsts => armCmpOpIns o n pas.1 pas.2.1
        (cast (congrArg (PDst Reg Empty ArmCond) h) dsts.1))
      (fun _ _ _ _ => none) (fun _ _ _ _ _ => none) h)
    (fun t => Ty.casesOn (motive := fun t => Tup (PArg Reg Empty ArmCond) [.bool, t, t] →
        Tup (PDst Reg Empty ArmCond) [t] → R) t (fun _ _ => none)
      (fun n pas dsts => gprD dsts.1 fun d => armSelectOpIns n pas.1 pas.2.1 pas.2.2.1 d)
      (fun _ _ _ => none) (fun _ _ _ _ => none))
    (fun _ _ _ => n0)
    (fun m n pas dsts => gprD dsts.1 (armZextOpIns m n pas.1))
    (fun m n pas dsts => gprD dsts.1 (armSextOpIns m n pas.1))
    (fun m n pas dsts => gprD dsts.1 (armTruncOpIns m n pas.1))
    (fun n pas dsts => gprD dsts.1 (armOfBoolOpIns n pas.1))
    (fun n pas dsts => gprD dsts.1 fun d => armAddcOpIns n pas.1 pas.2.1 pas.2.2.1 d dsts.2.1 vh)
    (fun n pas dsts => gprD dsts.1 fun d => armSubbOpIns n pas.1 pas.2.1 pas.2.2.1 d dsts.2.1 vh)
    (fun n pas dsts => gprD dsts.1 fun dlo => gprD dsts.2.1 fun dhi =>
      armMulwOpIns false n pas.1 pas.2.1 dlo dhi)
    (fun n pas dsts => gprD dsts.1 fun dlo => gprD dsts.2.1 fun dhi =>
      armMulwOpIns true n pas.1 pas.2.1 dlo dhi)
    (onBinBits (armDivRemOpIns .udiv)) (onBinBits (armDivRemOpIns .sdiv))
    (onBinBits (armDivRemOpIns .urem)) (onBinBits (armDivRemOpIns .srem))
    (onBinBits (armDivRemOpIns .udiv)) (onBinBits (armDivRemOpIns .sdiv))
    (onBinBits (armDivRemOpIns .urem)) (onBinBits (armDivRemOpIns .srem)) n2 n2
    (fun t u _ => Ty.casesOn (motive := fun t => Tup (PArg Reg Empty ArmCond) [t] →
        Tup (PDst Reg Empty ArmCond) [u] → R) t (fun _ _ => none)
      (fun m pas dsts => Ty.casesOn (motive := fun u => Tup (PDst Reg Empty ArmCond) [u] → R) u
        (fun _ => none)
        (fun n dsts => gprD dsts.1 fun d =>
          if [8, 16, 32, 64].contains m && [8, 16, 32, 64].contains n then
            armCopyBitsIns m pas.1 d else none)
        (fun _ _ => none) (fun _ _ _ => none) dsts)
      (fun _ _ _ => none) (fun _ _ _ _ => none))
    n2 n1 n2 n2 n0 n0 n0 n2 n1 n2 n3 n3 n2 n2 n1 n1 n1 n1 n1 n1 n1 n1 (fun _ _ _ _ => n0)
    n2 n2 n2 n2 n2 n2
    (fun hint pas _ => armArgInIns .X16 pas.1 >>= fun p =>
      some (p.1 ++ [armIselInsI (.PRFM (armPrefetchOp hint)
        { base := .low (.reg p.2) .W64, off := .imm { imm := .int64 0, index := none } })],
        maskNone))
    onCopy pas dsts

/-- Scalar `OpCode` lowering for AArch64. -/
@[expose]
def armOp {sig rs : List Ty} (code : OpCode sig rs) (pas : Tup (PArg Reg Empty ArmCond) sig)
    (dsts : Tup (PDst Reg Empty ArmCond) rs) (vh : VariantHint) :
    Option (List Directive × FlagMask) :=
  emitCleanPair (armOpIns code pas dsts vh)

/-- Computable `rfl`-safe scalar opcode support gate for AArch64 (`GprIsa.supportsScalarOp`). -/
@[expose] def armSupportsScalarOp {sig rs : List Ty} (code : OpCode sig rs)
    (_args : Tup (Arg (fun _ => Unit)) sig) : Bool :=
  let bw (n : Nat) := [8, 16, 32, 64].contains n
  let ww (n : Nat) := [32, 64].contains n
  let bitsOk (t : Ty) := Ty.casesOn t false bw (fun _ => false) (fun _ _ => false)
  let boolOrBits (t : Ty) := Ty.casesOn t true bw (fun _ => false) (fun _ _ => false)
  let f1 {α : Type} (_ : α) := false
  let f2 {α β : Type} (_ : α) (_ : β) := false
  let f3 {α β γ : Type} (_ : α) (_ : β) (_ : γ) := false
  @OpCode.casesOn (fun _ _ _ => Bool) sig rs code
    boolOrBits bitsOk bitsOk bitsOk bitsOk boolOrBits boolOrBits boolOrBits boolOrBits f2
    bitsOk bitsOk bitsOk bitsOk bitsOk ww ww
    (fun t => Ty.casesOn t false (fun n => [16, 32, 64].contains n)
      (fun _ => false) (fun _ _ => false))
    ww ww ww ww f1
    (fun _ t _ _ => bitsOk t) bitsOk (fun _ _ _ => false)
    (fun m n => bw m && bw n && Nat.ble (m + 1) n)
    (fun m n => bw m && bw n && Nat.ble (m + 1) n)
    (fun m n => bw m && bw n && Nat.ble (n + 1) m)
    bw ww ww ww ww bw bw bw bw bw bw bw bw f2 f2
    (fun t u _ => bitsOk t && bitsOk u)
    f2 f1 f2 f2 false false false f2 f1 f2 f3 f3 f2 f2
    f1 f1 f1 f1 f1 f1 f1 f1 (fun _ _ _ _ => false) f2 f2 f2 f2 f2 f2
    (fun _ => true) boolOrBits

/-- `true` when `armOp` writes `[.bits 32]` to `.gpr (.reg _)` with bits `32..63` zeroed. -/
@[expose] def armZeroUpper32Op {sig rs : List Ty} (_code : OpCode sig rs)
    (_pas : Tup (PArg Reg Empty ArmCond) sig) (dsts : Tup (PDst Reg Empty ArmCond) rs) : Bool :=
  List.casesOn (motive := fun r => Tup (PDst Reg Empty ArmCond) r → Bool) rs (fun _ => false)
    (fun t tl => List.casesOn (motive := fun tl => Tup (PDst Reg Empty ArmCond) (t :: tl) → Bool) tl
      (fun dsts => Ty.casesOn (motive := fun t => PDst Reg Empty ArmCond t → Bool) t
        (fun _ => false)
        (fun n d => if n == 32 then
          PDst.casesOn (motive := fun _ _ => Bool) d
            (fun r => XRegOrSp.casesOn r (fun _ => true) false) (fun _ => false) (fun _ => false)
          else false)
        (fun _ _ => false) (fun _ _ _ => false) dsts.1)
      (fun _ _ _ => false)) dsts

/-- Scratch-address aware `armLeaArith` (`Instr` builder). -/
@[expose] def armLeaArithScrIns (sa : Option (ScrAddr Reg)) (w : Nat) (base? : Option Reg)
    (idx : Reg) (sc : AddrScale) (disp : Int64) (rd : Reg) :
    Option (List Instr × FlagMask × Option (ScrAddr Reg)) :=
  if !(w == 32 || w == 64) then none
  else
    let rw := armWidthOf w
    let dw := disp.toBitVec.setWidth w
    XRegOrSp.casesOn rd some none >>= fun d => XRegOrSp.casesOn idx some none >>= fun ri =>
      Option.casesOn base?
        (if sc.shift == 0 then
          if dw == 0#w then some ([armIselInsI (.ORR_s (zr d rw) (xzr rw) (sh ri))], maskNone, sa)
          else armAddSubImmI? false rw d ri dw >>= fun a => some ([a], maskNone, sa)
        else
          let shDir : Instr := armIselInsI
            (.UBFM (zr d rw) (zr ri rw) ((rw.bits - sc.shift) % rw.bits) (rw.bits - 1 - sc.shift))
          if dw == 0#w then some ([shDir], maskNone, sa)
          else armAddSubImmI? false rw d d dw >>= fun a => some ([shDir, a], maskNone, sa))
        fun b => XRegOrSp.casesOn b (fun rb =>
          let mkSft : Instr := armIselInsI (.ADD_s (zr d rw) (zr rb rw)
            { reg := zr ri rw, amount := Int64.ofNat sc.shift, shift := .LSL })
          if dw == 0#w then some ([mkSft], maskNone, sa)
          else if w == 64 && sa == some (.idxShift false (.reg rb) (.reg ri) sc) then
            armAddSubImmI? false rw d .X16 dw >>= fun a => some ([a], maskNone, sa)
          else armAddSubImmI? false rw d d dw >>= fun a => some ([mkSft, a], maskNone, sa)) none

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
    Option (List Instr × FlagMask × Option (ScrAddr Reg)) :=
  XRegOrSp.casesOn rd some none >>= fun d => XRegOrSp.casesOn idx some none >>= fun ri =>
    Option.casesOn base?
      (if !Nat.ble shift 32 then none
      else
        let mkSh : Instr :=
          if shift == 0 then armIselInsI (.ORR_s (zr d .W32) (xzr .W32) (sh ri))
          else armIselInsI (.UBFM (zr d .W64) (zr ri .W64) (64 - shift) 31)
        if disp == 0 then some ([mkSh], maskNone, sa)
        else armAddSubImmI? false .W64 d d disp.toBitVec >>= fun a =>
          some ([mkSh, a], maskNone, sa))
      fun b => XRegOrSp.casesOn b (fun rb =>
        (armExtendAmount? shift) >>= fun amt =>
          if disp == 0 then some ([armAddUxtwI (.reg d) (.reg rb) ri amt], maskNone, sa)
          else
            let fb := armAddSubImmI? false .W64 d d disp.toBitVec >>= fun a =>
              some ([armAddUxtwI (.reg d) (.reg rb) ri amt, a], maskNone, sa)
            Option.casesOn (AddrScale.ofShift? shift) fb fun sc =>
              if sa == some (.idxShift true (.reg rb) (.reg ri) sc) then
                armAddSubImmI? false .W64 d .X16 disp.toBitVec >>= fun a => some ([a], maskNone, sa)
              else fb) none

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
  PDst.casesOn (motive := fun _ _ => Option (List Instr × FlagMask)) dst
    (fun r => XRegOrSp.casesOn r (fun d => some (cmpCode ++ [armCset64I d cond], maskNZCV)) none)
    (fun _ => none)
    (fun c => if c == cond then some (cmpCode, maskNZCV) else none)

/-! ## 2. Fused Memory-Operand Compare (`armCmpMem`, `LDRSB`/`LDRSH` + `CMP`) -/

/-- `armCmpMem` targets `.flag cc` with `cc = armCmpCond o.swap ≠ armCmpCond o` (Rega's
`tryFuseCmp` swapped hint): emit the reversed compare `pb - mem`. -/
@[expose] def armCmpMemSwapped (o : CmpOp) (dst : PDst Reg Empty ArmCond .bool) : Bool :=
  PDst.casesOn (motive := fun _ _ => Bool) dst (fun _ => false) (fun _ => false)
    fun cf => cf != armCmpCond o && cf == armCmpCond o.swap

/-- Reversed compare `SUBS zr, pb, x17` (`pb` in `rb`/`x16`; `8`/`16`-bit sign/zero-extended to
32 bits per `sgn`) for the swapped-condition form of `armCmpMem`. -/
@[expose] def armCmpMemSwapSeq (sgn : Bool) (n : Nat) (pb : PArg Reg Empty ArmCond (.bits n)) :
    Option (List Instr) :=
  let rw := armWidthOf n
  PArg.casesOn (motive := fun t _ => (Val t → Option (List Instr)) → Option (List Instr)) pb
    (fun r _ => XRegOrSp.casesOn r (fun rb =>
      if n == 8 || n == 16 then
        some [armExt32I sgn n .X16 rb, armIselInsI (.SUBS_s (xzr .W32) (zr .X16 .W32) (sh .X17))]
      else some [armIselInsI (.SUBS_s (xzr rw) (zr rb rw) (sh .X17))]) none)
    (fun _ _ => none) (fun _ _ => none) (fun cb kk => kk cb) fun cb =>
      if n == 8 || n == 16 then
        let c32 := if sgn then cb.signExtend 32 else cb.setWidth 32
        some (armMovImmI .X16 (c32.setWidth 64) ++
          [armIselInsI (.SUBS_s (xzr .W32) (zr .X16 .W32) (sh .X17))])
      else
        some (armMovImmI .X16 (cb.setWidth 64) ++
          [armIselInsI (.SUBS_s (xzr rw) (zr .X16 rw) (sh .X17))])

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
    let cmpSeq ← PArg.casesOn
        (motive := fun t _ => (Val t → Option (List Instr)) → Option (List Instr)) pb
      (fun r _ => XRegOrSp.casesOn r (fun rb =>
        if n == 8 || n == 16 then
          some [armExtCmpInstrI .W32 .X17 rb (armExtOfNarrow sgn n) .E0]
        else some [armIselInsI (.SUBS_s (xzr rw) (zr .X17 rw) (sh rb))]) none)
      (fun _ _ => none) (fun _ _ => none) (fun cb kk => kk cb) fun cb =>
        if n == 8 || n == 16 then
          let c32 := if sgn then cb.signExtend 32 else cb.setWidth 32
          Option.casesOn (armCmpImmIns? .W32 .X17 c32)
            (some (armMovImmI .X16 (c32.setWidth 64) ++
              [armIselInsI (.SUBS_s (xzr .W32) (zr .X17 .W32) (sh .X16))])) some
        else
          Option.casesOn (armCmpImmIns? rw .X17 cb)
            (some (armMovImmI .X16 (cb.setWidth 64) ++
              [armIselInsI (.SUBS_s (xzr rw) (zr .X17 rw) (sh .X16))])) some
    armCmpSeqFinish (setup ++ [ldDir] ++ cmpSeq) (armCmpCond o) dst

/-- `true` when `armCmpMemTailIns` preserves `.X16`. -/
@[expose] def armCmpMemKeepX16 (o : CmpOp) (n : Nat)
    (pb : PArg Reg Empty ArmCond (.bits n)) (dst : PDst Reg Empty ArmCond .bool) : Bool :=
  if armCmpMemSwapped o dst then
    PArg.casesOn (motive := fun _ _ => Bool) pb
      (fun r => XRegOrSp.casesOn r (fun _ => n == 32 || n == 64) false)
      (fun _ => false) (fun _ => false) (fun _ => false)
  else
    PArg.casesOn (motive := fun t _ => (Val t → Bool) → Bool) pb
      (fun r _ => XRegOrSp.casesOn r (fun _ => true) false)
      (fun _ _ => false) (fun _ _ => false) (fun cb kk => kk cb) fun cb =>
        if n == 8 || n == 16 then
          let c32 := if armIsSignedCmp o then cb.signExtend 32 else cb.setWidth 32
          (armCmpImmIns? .W32 .X17 c32).isSome
        else (armCmpImmIns? (armWidthOf n) .X17 cb).isSome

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
  let fb := armCmpZeroJccIns co n r l
  if isZext && (n == 8 || n == 16) then
    XRegOrSp.casesOn r (fun x =>
      let cbz := some ([armIselInsI (w := .W32) (.CBZ (zr x .W32) (.label l))], maskNone)
      let cbnz := some ([armIselInsI (w := .W32) (.CBNZ (zr x .W32) (.label l))], maskNone)
      CmpOp.casesOn co cbz cbnz fb cbz cbnz fb fb fb fb fb) fb
  else fb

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
    let pbOk : Bool := PArg.casesOn (motive := fun _ _ => Bool) pb
      (fun r => XRegOrSp.casesOn r (fun _ => true) false)
      (fun _ => false) (fun _ => false) (fun _ => true)
    let dstOk : Bool := PDst.casesOn (motive := fun _ _ => Bool) dst
      (fun r => XRegOrSp.casesOn r (fun _ => true) false)
      (fun _ => false) (fun cf => cf == armCmpCond o)
    if pbOk && dstOk then some true else none

/-- Width-independent `GprIsa.cmpMemFlagsOut?` oracle for `armGpr`.
Returns `some true` (`mem - pb`) for signed comparisons (`LDRSB`/`LDRSH`/`LDR`), where
`FlagCmpOk ... false` holds at every supported width `n ∈ {8, 16, 32, 64}`. -/
@[expose] def armCmpMemFlagsOut? (o : CmpOp) (dst : PDst Reg Empty ArmCond .bool) : Option Bool :=
  if !armIsSignedCmp o then none
  else PDst.casesOn (motive := fun _ _ => Option Bool) dst
    (fun r => XRegOrSp.casesOn r (fun _ => some true) none)
    (fun _ => none) (fun cf => if cf == armCmpCond o then some true else none)

/-- `aluZeroOut?` oracle for `armGpr`: `.add`/`.sub`/`.and` at `32`/`64` bits into `.gpr` leave
`== 0`/`!= 0` flags (`some true`) whenever `clob ≠ FlagMask.none`. -/
@[expose] def armAluZeroOut? {sig : List Ty} (w : Nat) (code : OpCode sig [.bits w])
    (pd : PDst Reg Empty ArmCond (.bits w)) : Option Bool :=
  if !(w == 32 || w == 64) then none
  else PDst.casesOn (motive := fun _ _ => Option Bool) pd
    (fun r => XRegOrSp.casesOn r (fun _ =>
      let onBits (t : Ty) :=
        Ty.casesOn t none (fun _ => some true) (fun _ => none) (fun _ _ => none)
      let n1 {α : Type} (_ : α) : Option Bool := none
      let n2 {α β : Type} (_ : α) (_ : β) : Option Bool := none
      let n3 {α β γ : Type} (_ : α) (_ : β) (_ : γ) : Option Bool := none
      @OpCode.casesOn (fun _ _ _ => Option Bool) sig [.bits w] code
        n1 onBits onBits n1 n1 onBits n1 n1 n1 n2 n1 n1 n1 n1 n1 n1 n1 n1 n1 n1 n1 n1 n1
        (fun _ _ _ _ => none) n1 (fun _ _ _ => none) n2 n2 n2 n1 n1 n1 n1 n1 n1 n1 n1 n1
        n1 n1 n1 n1 n2 n2 (fun _ _ _ => none) n2 n1 n2 n2 none none none n2 n1 n2 n3 n3 n2 n2
        n1 n1 n1 n1 n1 n1 n1 n1 (fun _ _ _ _ => none) n2 n2 n2 n2 n2 n2 n1 n1) none)
    (fun _ => none) (fun _ => none)

/-- `true` when `armCmpOpScrIns` never writes `.X16` (`ScrAddr` cache preserved). -/
@[expose] def armCmpKeepSa (o : CmpOp) (n : Nat)
    (pa pb : PArg Reg Empty ArmCond (.bits n)) (dst : PDst Reg Empty ArmCond .bool) : Bool :=
  PArg.casesOn (motive := fun t _ => (Val t → Bool) → Bool) pa
    (fun r _ => XRegOrSp.casesOn r (fun ra =>
      PArg.casesOn (motive := fun t _ => (Val t → Bool) → Bool) pb
        (fun r2 _ => XRegOrSp.casesOn r2 (fun _ => n == 32 || n == 64) false)
        (fun _ _ => false) (fun _ _ => false) (fun cb kk => kk cb) fun cb =>
          (n == 32 || n == 64) || (cb == 0#n && (armZeroCmpIns? o n ra dst).isSome)) false)
    (fun _ _ => false) (fun _ _ => false) (fun ca kk => kk ca) fun ca =>
      PArg.casesOn (motive := fun _ _ => Bool) pb
        (fun r2 => XRegOrSp.casesOn r2 (fun rb =>
          if ca == 0#n then (n == 32 || n == 64) || (armZeroCmpIns? o.swap n rb dst).isSome
          else (n == 32 || n == 64) && (armCmpImmIns? (armWidthOf n) rb ca).isSome) false)
        (fun _ => false) (fun _ => false) (fun _ => false)

/-- Predicate for fallback scalar ops in `armOpScr`/`armOpAddrScr` that preserve `(X16, X17)` and
`.X16` `ScrAddr`. -/
@[expose] def armKeepScr {sig rs : List Ty} (code : OpCode sig rs)
    (pas : Tup (PArg Reg Empty ArmCond) sig) : Bool :=
  let t0 {γ : Type} (_ : γ) := true
  let t1 {α : Type} {γ : α → Type} (a : α) (_ : γ a) := true
  let t2 {α β : Type} {γ : α → β → Type} (a : α) (b : β) (_ : γ a b) := true
  let f0 {γ : Type} (_ : γ) := false
  let f1 {α : Type} {γ : α → Type} (a : α) (_ : γ a) := false
  let f2 {α β : Type} {γ : α → β → Type} (a : α) (b : β) (_ : γ a b) := false
  let f3 {α β δ : Type} {γ : α → β → δ → Type} (a : α) (b : β) (c : δ) (_ : γ a b c) := false
  let onSh (t : Ty) : Tup (PArg Reg Empty ArmCond) [t, t] → Bool :=
    Ty.casesOn (motive := fun t => Tup (PArg Reg Empty ArmCond) [t, t] → Bool) t
      (fun _ => false)
      (fun n pas =>
        PArg.casesOn (motive := fun _ _ => Bool) pas.1
          (fun r => XRegOrSp.casesOn r (fun _ =>
            PArg.casesOn (motive := fun _ _ => Bool) pas.2.1
              (fun _ => false) (fun _ => false) (fun _ => false)
              (fun _ => [8, 16, 32, 64].contains n)) false)
          (fun _ => false) (fun _ => false) (fun _ => false))
      (fun _ _ => false) (fun _ _ _ => false)
  @OpCode.casesOn (fun s _ _ => Tup (PArg Reg Empty ArmCond) s → Bool) sig rs code
    t1 f1 f1 f1 t1 f1 f1 f1 t1 f2 onSh onSh onSh f1 f1 f1 f1 f1 f1 f1 f1 f1 f1
    (fun _ _ _ _ => f0) f1 (fun _ _ _ => f0) t2 t2 t2 t1
    f1 f1 f1 f1 f1 f1 f1 f1 f1 f1 f1 f1 f2 f2 (fun _ _ _ => t0) f2 f1 f2 f2 f0 f0 f0
    f2 f1 f2 f3 f3 f2 f2 f1 f1 f1 f1 f1 f1 f1 f1 (fun _ _ _ _ => f0) f2 f2 f2 f2 f2 f2 f1 f1 pas

/-- 8-op fast-path (`add`, `sub`, `mul`, `and`, `or`, `xor`, `cmp`, `select`) factored out of
`armOpAddrScr` so proofs split only on the 8 handled opcodes rather than all `OpCode` ctors. -/
@[expose] def armOpAddrScrFast? (scr : List (Reg × BitVec 64)) (sa : Option (ScrAddr Reg))
    {sig rs : List Ty} (code : OpCode sig rs) (pas : Tup (PArg Reg Empty ArmCond) sig)
    (dsts : Tup (PDst Reg Empty ArmCond) rs) (vh : VariantHint) :
    Option (Option (List Directive × FlagMask × List (Reg × BitVec 64) × Option (ScrAddr Reg))) :=
  let R := Option (Option (List Directive × FlagMask × List (Reg × BitVec 64) ×
    Option (ScrAddr Reg)))
  let gprD {t : Ty} (pd : PDst Reg Empty ArmCond t) (f : XReg → R) : R :=
    PDst.casesOn (motive := fun _ _ => R) pd (fun r => XRegOrSp.casesOn r f none)
      (fun _ => none) (fun _ => none)
  let onBin (f : (n : Nat) → PArg Reg Empty ArmCond (.bits n) → PArg Reg Empty ArmCond (.bits n) →
      XReg → Option (List Instr × FlagMask × List (Reg × BitVec 64)))
      (saOf : {n : Nat} → PArg Reg Empty ArmCond (.bits n) → PArg Reg Empty ArmCond (.bits n) →
        Option (ScrAddr Reg)) (t : Ty) :
      Tup (PArg Reg Empty ArmCond) [t, t] → Tup (PDst Reg Empty ArmCond) [t] → R :=
    Ty.casesOn (motive := fun t => Tup (PArg Reg Empty ArmCond) [t, t] →
        Tup (PDst Reg Empty ArmCond) [t] → R) t (fun _ _ => none)
      (fun n pas dsts => gprD dsts.1 fun d =>
        some ((f n pas.1 pas.2.1 d).map fun x => (emitClean x.1, x.2.1, x.2.2, saOf pas.1 pas.2.1)))
      (fun _ _ _ => none) (fun _ _ _ _ => none)
  let sa1 {n : Nat} (pa _ : PArg Reg Empty ArmCond (.bits n)) :=
    match pa with | .gpr (.reg _) => sa | _ => none
  let sa2 {n : Nat} (pa pb : PArg Reg Empty ArmCond (.bits n)) :=
    match pa, pb with | .gpr (.reg _), _ | _, .gpr (.reg _) => sa | _, _ => none
  let n0 {γ δ : Type} (_ : γ) (_ : δ) : R := none
  let n1 {α : Type} {γ δ : α → Type} (a : α) (_ : γ a) (_ : δ a) : R := none
  let n2 {α β : Type} {γ δ : α → β → Type} (a : α) (b : β) (_ : γ a b) (_ : δ a b) : R := none
  let n3 {α β ε : Type} {γ δ : α → β → ε → Type} (a : α) (b : β) (c : ε)
      (_ : γ a b c) (_ : δ a b c) : R := none
  @OpCode.casesOn (fun s r _ => Tup (PArg Reg Empty ArmCond) s → Tup (PDst Reg Empty ArmCond) r → R)
    sig rs code n1
    (onBin (fun n pa pb d => armBinOpFlagsScrIns scr .add n pa pb d vh) sa1)
    (onBin (fun n pa pb d => armBinOpFlagsScrIns scr .sub n pa pb d vh) sa1)
    (onBin (armBinOpScrIns scr .mul) sa2) n1
    (onBin (fun n pa pb d => armBinOpFlagsScrIns scr .and n pa pb d vh) sa1)
    (onBin (armBinOpScrIns scr .or) sa1) (onBin (armBinOpScrIns scr .xor) sa1)
    n1 n2 n1 n1 n1 n1 n1 n1 n1 n1 n1 n1 n1 n1 n1
    (fun o t m h => Ty.casesOn (motive := fun t => (h : m = t.mask) →
        Tup (PArg Reg Empty ArmCond) [t, t] → Tup (PDst Reg Empty ArmCond) [m] → R) t
      (fun _ _ _ => none)
      (fun n h pas dsts =>
        let dst := cast (congrArg (PDst Reg Empty ArmCond) h) dsts.1
        some ((armCmpOpScrIns scr o n pas.1 pas.2.1 dst).map fun x =>
          (emitClean x.1, x.2.1, x.2.2, if armCmpKeepSa o n pas.1 pas.2.1 dst then sa else none)))
      (fun _ _ _ _ => none) (fun _ _ _ _ _ => none) h)
    (fun t => Ty.casesOn (motive := fun t => Tup (PArg Reg Empty ArmCond) [.bool, t, t] →
        Tup (PDst Reg Empty ArmCond) [t] → R) t (fun _ _ => none)
      (fun n pas dsts => gprD dsts.1 fun d =>
        some ((armSelectOpScrIns scr n pas.1 pas.2.1 pas.2.2.1 d).map fun x =>
          (emitClean x.1, x.2.1, x.2.2, match pas.2.1 with | .gpr (.reg _) => sa | _ => none)))
      (fun _ _ _ => none) (fun _ _ _ _ => none))
    (fun _ _ _ => n0) n2 n2 n2 n1 n1 n1 n1 n1 n1 n1 n1 n1 n1 n1 n1 n1 n2 n2 (fun _ _ _ => n0)
    n2 n1 n2 n2 n0 n0 n0 n2 n1 n2 n3 n3 n2 n2 n1 n1 n1 n1 n1 n1 n1 n1 (fun _ _ _ _ => n0)
    n2 n2 n2 n2 n2 n2 n1 n1 pas dsts

/-- Scratch-constant + scratch-address aware `armOp` preserving `.X16` `ScrAddr` across ALU/cmp/
select/copy/shift ops that never write `.X16`. -/
@[expose]
def armOpAddrScr (scr : List (Reg × BitVec 64)) (sa : Option (ScrAddr Reg)) {sig rs : List Ty}
    (code : OpCode sig rs) (pas : Tup (PArg Reg Empty ArmCond) sig)
    (dsts : Tup (PDst Reg Empty ArmCond) rs) (vh : VariantHint) :
    Option (List Directive × FlagMask × List (Reg × BitVec 64) × Option (ScrAddr Reg)) :=
  Option.casesOn (armOpAddrScrFast? scr sa code pas dsts vh)
    ((armOp code pas dsts vh).map fun (c, cl) =>
      let keep := armKeepScr code pas
      (c, cl, if keep then scr else [], if keep then sa else none))
    id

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
    XRegOrSp.casesOn rn (fun n => XRegOrSp.casesOn rm (fun m =>
      XRegOrSp.casesOn ra (fun a => XRegOrSp.casesOn rd (fun d =>
        let rw := armWidthOf w
        let ins := if isSub
          then armIselInsI (.MSUB (zr d rw) (zr n rw) (zr m rw) (zr a rw))
          else armIselInsI (.MADD (zr d rw) (zr n rw) (zr m rw) (zr a rw))
        some ([ins], maskNone)) none) none) none) none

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
  let fb (_ : Unit) := armAddcOpIns n pa pb cin d cout vh
  let rc? : Option XReg := PArg.casesOn (motive := fun _ _ => Option XReg) cin
    (fun r => XRegOrSp.casesOn r some none) (fun _ => none) (fun _ => none) (fun _ => none)
  Option.casesOn rc? (fb ()) fun rc =>
    if !isZ (.reg rc) then fb ()
    else if !(n == 32 || n == 64) || vh != .default then none
    else
      let w := armWidthOf n
      let post : Option (List Instr) := match cout with
        | .flag .cs => some []
        | .gpr (.reg dc) => if dc == d then none else some [armCset64I dc .cs]
        | _ => none
      post >>= fun p =>
        let sub1 := armIselInsI (.SUBS_e (xzr .W32) (.low (.reg rc) .W32)
          (.imm { imm := .int64 1, shift := .S0 }))
        let mainFb (a b : PArg Reg Empty ArmCond (.bits n)) : Option (List Instr) :=
          armArgInZrIns .X16 w a >>= fun p1 => armArgInZrIns .X17 w b >>= fun p2 =>
            some ([sub1] ++ p1.1 ++ p2.1 ++ [armIselInsI (.ADCS (zr d w) p1.2 p2.2)])
        let main : Option (List Instr) :=
          PArg.casesOn (motive := fun t _ => (Val t → Option (List Instr)) → Option (List Instr)) pa
            (fun r1 _ => XRegOrSp.casesOn r1 (fun ra =>
              PArg.casesOn (motive := fun t _ => (Val t → Option (List Instr)) →
                  Option (List Instr)) pb
                (fun r2 _ => mainFb (.gpr (.reg ra)) (.gpr r2)) (fun v _ => Empty.elim v)
                (fun _ _ => none) (fun cb kk => kk cb) fun cb =>
                  if cb == 0#n then some [armIselInsI (.ADDS_s (zr d w) (zr ra w) (sh rc))]
                  else armArgInZrIns .X17 w (.imm cb) >>= fun p2 =>
                    some ([sub1] ++ p2.1 ++ [armIselInsI (.ADCS (zr d w) (zr ra w) p2.2)]))
              (mainFb (.gpr .SP) pb))
            (fun v _ => Empty.elim v) (fun _ _ => none) (fun ca kk => kk ca) fun ca =>
              PArg.casesOn (motive := fun t _ => (Val t → Option (List Instr)) →
                  Option (List Instr)) pb
                (fun r2 _ => XRegOrSp.casesOn r2 (fun rb =>
                  if ca == 0#n then some [armIselInsI (.ADDS_s (zr d w) (zr rb w) (sh rc))]
                  else armArgInZrIns .X16 w (.imm ca) >>= fun p1 =>
                    some ([sub1] ++ p1.1 ++ [armIselInsI (.ADCS (zr d w) p1.2 (zr rb w))]))
                  (mainFb (.imm ca) (.gpr .SP)))
                (fun v _ => Empty.elim v) (fun _ _ => none) (fun cb kk => kk cb)
                fun cb => mainFb (.imm ca) (.imm cb)
        main >>= fun m => some (m ++ p, maskNZCV)

/-- `.gprZ`-borrow-aware `subb n` (`Instr` builder): elides `and w16, w_rc, #1` on `pb = 0#n`
when `isZ (.reg rc) = true`. -/
@[expose] def armSubbOpZIns (isZ : Reg → Bool) (n : Nat)
    (pa pb : PArg Reg Empty ArmCond (.bits n)) (bin : PArg Reg Empty ArmCond .bool)
    (d : XReg) (bout : PDst Reg Empty ArmCond .bool) (vh : VariantHint) :
    Option (List Instr × FlagMask) :=
  let fb (_ : Unit) := armSubbOpIns n pa pb bin d bout vh
  let rc? : Option XReg := PArg.casesOn (motive := fun _ _ => Option XReg) bin
    (fun r => XRegOrSp.casesOn r some none) (fun _ => none) (fun _ => none) (fun _ => none)
  let ra? : Option XReg := PArg.casesOn (motive := fun _ _ => Option XReg) pa
    (fun r => XRegOrSp.casesOn r some none) (fun _ => none) (fun _ => none) (fun _ => none)
  let cb? : Option (BitVec n) := PArg.casesOn (motive := fun t _ => (Val t → Option (BitVec n)) →
      Option (BitVec n)) pb (fun _ _ => none) (fun _ _ => none) (fun _ _ => none)
    (fun cb kk => kk cb) some
  Option.casesOn rc? (fb ()) fun rc =>
    Option.casesOn ra? (fb ()) fun ra =>
      Option.casesOn cb? (fb ()) fun cb =>
        if isZ (.reg rc) && cb == 0#n then
          if !(n == 32 || n == 64) || vh != .default then none
          else
            let w := armWidthOf n
            let post : Option (List Instr) := match bout with
              | .flag .cc => some []
              | .gpr (.reg dc) => if dc == d then none else some [armCset64I dc .cc]
              | _ => none
            post >>= fun p =>
              some ([armIselInsI (.SUBS_s (zr d w) (zr ra w) (sh rc))] ++ p, maskNZCV)
        else fb ()

/-- `.gprZ`-operand scalar `opZ?` `Instr` dispatcher for `addc`/`subb`. -/
@[expose] def armOpZIns (isZ : Reg → Bool) {sig rs : List Ty} (code : OpCode sig rs)
    (pas : Tup (PArg Reg Empty ArmCond) sig) (dsts : Tup (PDst Reg Empty ArmCond) rs)
    (vh : VariantHint) : Option (List Instr × FlagMask) :=
  let gprD {t : Ty} (pd : PDst Reg Empty ArmCond t) (f : XReg → Option (List Instr × FlagMask)) :=
    PDst.casesOn (motive := fun _ _ => Option (List Instr × FlagMask)) pd
      (fun r => XRegOrSp.casesOn r f none) (fun _ => none) (fun _ => none)
  let n0 {γ δ : Type} (_ : γ) (_ : δ) : Option (List Instr × FlagMask) := none
  let n1 {α : Type} {γ δ : α → Type} (a : α) (_ : γ a) (_ : δ a) :
      Option (List Instr × FlagMask) := none
  let n2 {α β : Type} {γ δ : α → β → Type} (a : α) (b : β) (_ : γ a b) (_ : δ a b) :
      Option (List Instr × FlagMask) := none
  let n3 {α β ε : Type} {γ δ : α → β → ε → Type} (a : α) (b : β) (c : ε)
      (_ : γ a b c) (_ : δ a b c) : Option (List Instr × FlagMask) := none
  @OpCode.casesOn (fun s r _ => Tup (PArg Reg Empty ArmCond) s →
      Tup (PDst Reg Empty ArmCond) r → Option (List Instr × FlagMask)) sig rs code
    n1 n1 n1 n1 n1 n1 n1 n1 n1 n2 n1 n1 n1 n1 n1 n1 n1 n1 n1 n1 n1 n1 n1
    (fun _ _ _ _ => n0) n1 (fun _ _ _ => n0) n2 n2 n2 n1
    (fun n pas dsts => gprD dsts.1 fun d =>
      armAddcOpZIns isZ n pas.1 pas.2.1 pas.2.2.1 d dsts.2.1 vh)
    (fun n pas dsts => gprD dsts.1 fun d =>
      armSubbOpZIns isZ n pas.1 pas.2.1 pas.2.2.1 d dsts.2.1 vh)
    n1 n1 n1 n1 n1 n1 n1 n1 n1 n1 n2 n2 (fun _ _ _ => n0) n2 n1 n2 n2 n0 n0 n0
    n2 n1 n2 n3 n3 n2 n2 n1 n1 n1 n1 n1 n1 n1 n1 (fun _ _ _ _ => n0)
    n2 n2 n2 n2 n2 n2 n1 n1 pas dsts

/-- Clean-directive `.gprZ`-operand scalar `opZ?` hook for `armGpr`. -/
@[expose] def armOpZ (isZ : Reg → Bool) {sig rs : List Ty} (code : OpCode sig rs)
    (pas : Tup (PArg Reg Empty ArmCond) sig) (dsts : Tup (PDst Reg Empty ArmCond) rs)
    (vh : VariantHint) : Option (List Directive × FlagMask) :=
  emitCleanPair (armOpZIns isZ code pas dsts vh)

/-- Both `.gpr` outputs of `addc n` / `subb n` (`n ∈ {32, 64}`) satisfy `AbiGprHolds`
(`PDstHoldsZ`). -/
@[expose] def armZeroExtOpZ {sig rs : List Ty} (code : OpCode sig rs)
    (_pas : Tup (PArg Reg Empty ArmCond) sig) (_dsts : Tup (PDst Reg Empty ArmCond) rs) : Bool :=
  let f1 {α : Type} (_ : α) := false
  let f2 {α β : Type} (_ : α) (_ : β) := false
  let f3 {α β γ : Type} (_ : α) (_ : β) (_ : γ) := false
  let ww (n : Nat) := n == 32 || n == 64
  @OpCode.casesOn (fun _ _ _ => Bool) sig rs code
    f1 f1 f1 f1 f1 f1 f1 f1 f1 f2 f1 f1 f1 f1 f1 f1 f1 f1 f1 f1 f1 f1 f1
    (fun _ _ _ _ => false) f1 (fun _ _ _ => false) f2 f2 f2 f1 ww ww f1 f1 f1 f1 f1 f1
    f1 f1 f1 f1 f2 f2 (fun _ _ _ => false) f2 f1 f2 f2 false false false f2 f1 f2 f3 f3 f2 f2
    f1 f1 f1 f1 f1 f1 f1 f1 (fun _ _ _ _ => false) f2 f2 f2 f2 f2 f2 f1 f1

/-- Translate generic `BitfieldOp` to `ArmBitfieldOp`. -/
@[expose] def armOfBitfieldOp (op : BitfieldOp) : ArmBitfieldOp :=
  BitfieldOp.casesOn op .ubfx .sbfx .ubfiz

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
  Option.casesOn (armInvBitwiseOfOpCode? c) none fun op =>
    ArmInvBitwiseOp.casesOn op none (armShiftInvBitwise w c ra rb sh k rd) none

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
