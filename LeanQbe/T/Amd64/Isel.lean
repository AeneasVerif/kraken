module

public import LeanQbe.T.Amd64.IselCore

/-!
# Typed x64 Scalar Instruction Selection (Scratch-Constant Tracking & `x64Gpr`)

Scratch-constant-tracking definitions (`x64ScrKill`, `x64LoadScr`, `x64StoreScr`, `x64OpScr`,
`x64OpAddrScr`, `x64CmpMemAddrScr`, `x64TestOpScr`, `x64TestMemScr`) and `x64Gpr`
(re-exporting core stateless x64 instruction selection from `LeanQbe.T.Amd64.IselCore`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64

/-- Remove scratch entries whose register is in `killed`. -/
@[expose] def x64ScrKill (killed : List Reg64) (scr : List (Reg64 × BitVec 64)) :
    List (Reg64 × BitVec 64) :=
  scr.filter fun (r, _) => !killed.contains r

/-- Find cached scratch register currently holding 64-bit constant `c`. -/
@[expose] def x64ScrFind? (c : BitVec 64) (scr : List (Reg64 × BitVec 64)) : Option Reg64 :=
  (scr.find? fun (_, v) => v == c).map (·.1)

/-- Insert/refresh `(reg, c)` at front of 2-slot LRU scratch cache `scr`. -/
@[expose] def x64ScrPut (reg : Reg64) (c : BitVec 64) (scr : List (Reg64 × BitVec 64)) :
    List (Reg64 × BitVec 64) :=
  (reg, c) :: (scr.filter fun (r, _) => r != reg).take 1

/-- Pick scratch register to overwrite (2-entry LRU over `.r10` and `.r11`). -/
@[expose] def x64ScrPick (scr : List (Reg64 × BitVec 64)) : Reg64 :=
  match scr with
  | (r, _) :: _ => if r == .r10 then .r11 else .r10
  | [] => .r10

/-- Materialize 64-bit immediate `c` into a scratch GPR (`.r10`/`.r11`), hitting `scr` in `0`
instructions when already present. -/
@[expose] def x64MovImmScr (scr : List (Reg64 × BitVec 64)) (c : BitVec 64) :
    List Instr × Reg64 × List (Reg64 × BitVec 64) :=
  match x64ScrFind? c scr with
  | some r => ([], r, x64ScrPut r c scr)
  | none =>
    let r := x64ScrPick scr
    ([moviI r c], r, x64ScrPut r c scr)

/-- Scratch-constant-aware scalar load: preserves `scr` unless address setup clobbers `.r10`. -/
@[expose] def x64LoadScr (scr : List (Reg64 × BitVec 64)) (t : Ty) (rd : Reg64)
    (a : AddrArg Reg64) : Option (List Directive × FlagMask × List (Reg64 × BitVec 64)) :=
  (x64LoadIns t rd a).map fun (ci, cl) =>
    let scr' := if (addrToExprIns a).1.isEmpty then scr else x64ScrKill [.r10] scr
    (emitClean ci, cl, scr')

/-- Scratch-constant-aware scalar store: reuses cached `.r10`/`.r11` for 64-bit non-imm32
store constants and preserves untouched scratch registers across loads/stores. -/
@[expose] def x64StoreScr (scr : List (Reg64 × BitVec 64)) (t : Ty)
    (pa : PArg Reg64 RegMm CondCode t) (a : AddrArg Reg64) :
    Option (List Directive × FlagMask × List (Reg64 × BitVec 64)) :=
  if !x64AddrValid a then none else
  let pre := (addrToExprIns a).1
  let addr := (addrToExprIns a).2.1
  let clob := (addrToExprIns a).2.2
  let scr1 := if pre.isEmpty then scr else x64ScrKill [.r10] scr
  match t, pa with
  | .bool, .flag cc =>
    some (emitClean (x64InsI .W8 (.setcc cc (.reg (b8 .r11))) ::
            pre ++ [x64InsI .W8 (.mov (.mem addr) (.reg (b8 .r11)))]),
          clob, x64ScrKill [.r11] scr1)
  | .bits 64, .imm c =>
    if fitsImm32 c then
      some (emitClean (pre ++ [x64InsI .W64 (.mov (.mem addr) (immBitsOp .W64 c))]), clob, scr1)
    else
      let (mv, rx, scr2) :=
        if pre.isEmpty then x64MovImmScr scr1 c
        else if scr1.any (fun p => p.1 == .r11 && p.2 == c) then ([], .r11, scr1)
        else ([moviI .r11 c], .r11, x64ScrPut .r11 c scr1)
      some (emitClean (pre ++ mv ++ [x64InsI .W64 (.mov (.mem addr) (.reg (q rx)))]), clob, scr2)
  | _, _ =>
    (x64StoreIns t pa a).map fun (ci, cl) => (emitClean ci, cl, scr1)

/-- Scratch-constant-aware binary ALU lowering (`regImm` non-imm32 caches `.r10`/`.r11`). -/
@[expose] def opBinScrIns (scr : List (Reg64 × BitVec 64)) (w : Width) (k : AluBinKind)
    (pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)) (rd : Reg64) (vh : VariantHint) :
    Option (List Instr × FlagMask × List (Reg64 × BitVec 64)) :=
  let fallback := (opBinIns w k pa pb rd vh).map fun (ci, cl) =>
    let scr' := match k, pa, pb with
      | _, .gpr ra, .gpr rb =>
        if !(ra == rd || (k.isComm && rb == rd) || (k == .sub && rb == rd)) &&
           (opBinLeaReg? w k ra rb rd).isNone && rb == rd then
          x64ScrKill [.r11] scr
        else scr
      | .sub, .imm ca, .gpr rb =>
        if ca != 0#w.bits && ca != ~~~0#w.bits && rb == rd then x64ScrKill [.r11] scr else scr
      | _, _, _ => scr
    (ci, cl, scr')
  let tryDispNone : Bool := match vh with
    | .disp off =>
      (w == .W32 || w == .W64) && fitsImm32 off.toBitVec &&
        match k, pa, pb with
        | .add, .gpr _, .imm cb => off.toBitVec.setWidth w.bits == cb
        | .add, .imm ca, .gpr _ => off.toBitVec.setWidth w.bits == ca
        | .sub, .gpr _, .imm cb => (-off.toBitVec).setWidth w.bits == cb
        | _, _, _ => false
    | .decInc =>
      match k, pa, pb with
      | .sub, .gpr _, .imm cb | .add, .gpr _, .imm cb => cb == 1#w.bits || cb == -1#w.bits
      | .add, .imm ca, .gpr _ => ca == 1#w.bits
      | _, _, _ => false
    | _ => false
  if tryDispNone || w != .W64 then fallback
  else match pa, pb with
    | .gpr ra, .imm cb =>
      match opBinLeaImm? w k ra cb rd <|> opBinLeaMul? w k ra cb rd <|>
            opBinAndMask? w k ra cb rd with
      | some _ => fallback
      | none =>
        if fitsImm32 (cb.setWidth 64) then fallback
        else
          let (mv, rx, scr') := x64MovImmScr scr (cb.setWidth 64)
          let pre := if ra == rd then [] else [movWI w rd ra]
          some (mv ++ pre ++ [aluBinI w k rd (.reg (regW w rx))], maskAll, scr')
    | .imm ca, .gpr rb =>
      if k.isComm then
        match opBinLeaImm? w k rb ca rd <|> opBinLeaMul? w k rb ca rd <|>
              opBinAndMask? w k rb ca rd with
        | some _ => fallback
        | none =>
          if fitsImm32 (ca.setWidth 64) then fallback
          else
            let (mv, rx, scr') := x64MovImmScr scr (ca.setWidth 64)
            let pre := if rb == rd then [] else [movWI w rd rb]
            some (mv ++ pre ++ [aluBinI w k rd (.reg (regW w rx))], maskAll, scr')
      else fallback
    | _, _ => fallback

/-- Scratch-constant-aware `cmpDirectIns`. -/
@[expose] def cmpDirectScrIns (scr : List (Reg64 × BitVec 64)) (w : Width)
    (pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)) :
    Option (List Instr × List (Reg64 × BitVec 64)) :=
  match pa, pb with
  | .gpr rx, .gpr ry => some ([x64InsI w (.cmp (.reg (regW w rx)) (.reg (regW w ry)))], scr)
  | .gpr rx, .imm cy =>
    if cy == 0#w.bits then
      some ([x64InsI w (.test (.reg (regW w rx)) (.reg (regW w rx)))], scr)
    else if w != .W64 || fitsImm32 (cy.setWidth 64) then
      some ([x64InsI w (.cmp (.reg (regW w rx)) (immBitsOp w cy))], scr)
    else
      let (mv, r1, scr1) := x64MovImmScr scr (cy.setWidth 64)
      some (mv ++ [x64InsI w (.cmp (.reg (regW w rx)) (.reg (regW w r1)))], scr1)
  | .imm cx, .gpr ry =>
    let (mv, r1, scr1) := x64MovImmScr scr (cx.setWidth 64)
    some (mv ++ [x64InsI w (.cmp (.reg (regW w r1)) (.reg (regW w ry)))], scr1)
  | .imm cx, .imm cy =>
    let (mv1, r1, scr1) := x64MovImmScr scr (cx.setWidth 64)
    let (mv2, r2, scr2) := x64MovImmScr scr1 (cy.setWidth 64)
    some (mv1 ++ mv2 ++ [x64InsI w (.cmp (.reg (regW w r1)) (.reg (regW w r2)))], scr2)
  | _, _ => none

/-- Scratch-constant-aware `opCmpIns`. -/
@[expose] def opCmpScrIns (scr : List (Reg64 × BitVec 64)) (w : Width) (co : CmpOp)
    (pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)) (pd : PDst Reg64 RegMm CondCode .bool) :
    Option (List Instr × FlagMask × List (Reg64 × BitVec 64)) :=
  match pd with
  | .gpr rd =>
    match pa, pb with
    | .imm cx, .imm cy =>
      some ([moviI rd (BitVec.ofNat 64 (co.evalBits cx cy).toNat)], maskNone, scr)
    | .imm cx, .gpr ry =>
      if w != .W64 || fitsImm32 (cx.setWidth 64) then
        some (cmpRegImmIns w ry cx ++ setccOnlyIns rd (condOf co.swap), maskAll, scr)
      else
        let (mv, r1, scr1) := x64MovImmScr scr (cx.setWidth 64)
        some (mv ++ [x64InsI w (.cmp (.reg (regW w r1)) (.reg (regW w ry)))] ++
              setccOnlyIns rd (condOf co), maskAll, scr1)
    | _, _ => do
      let (c, scr1) ← cmpDirectScrIns scr w pa pb
      some (c ++ setccOnlyIns rd (condOf co), maskAll, scr1)
  | .flag cc =>
    match pa, pb with
    | .imm cx, .gpr ry =>
      if cc == condOf co.swap && (w != .W64 || fitsImm32 (cx.setWidth 64)) then
        some (cmpRegImmIns w ry cx, maskAll, scr)
      else if cc == condOf co then
        let (mv, r1, scr1) := x64MovImmScr scr (cx.setWidth 64)
        some (mv ++ [x64InsI w (.cmp (.reg (regW w r1)) (.reg (regW w ry)))], maskAll, scr1)
      else if cc == condOf co.swap then
        let (mv, r1, scr1) := x64MovImmScr scr (cx.setWidth 64)
        some (mv ++ [x64InsI w (.cmp (.reg (regW w ry)) (.reg (regW w r1)))], maskAll, scr1)
      else none
    | _, _ =>
      if cc == condOf co then do
        let (c, scr1) ← cmpDirectScrIns scr w pa pb
        some (c, maskAll, scr1)
      else if cc == condOf co.swap then do
        let (c, scr1) ← cmpDirectScrIns scr w pb pa
        some (c, maskAll, scr1)
      else none
  | .vec _ => none

/-- Scratch-constant-aware `selectFlagSeqIns`. -/
@[expose] def selectFlagSeqScrIns (scr : List (Reg64 × BitVec 64)) (w : Width) (cc : CondCode)
    (pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)) (rd : Reg64) :
    Option (List Instr × FlagMask × List (Reg64 × BitVec 64)) :=
  let cw : Width := if w == .W64 then .W64 else .W32
  let cmov (cond : CondCode) (src : Reg64) : Instr :=
    x64InsI cw (.cmovcc cond (regW cw rd) (.reg (regW cw src)))
  match pa, pb with
  | .gpr ra, .gpr rb =>
    (selectFlagSeqIns w cc (.gpr ra) (.gpr rb) rd).map fun (c, cl) => (c, cl, scr)
  | .gpr ra, .imm cb =>
    if rd == ra then
      let (mv, rx, scr1) := x64MovImmScr scr (cb.setWidth 64)
      some (mv ++ [cmov (x64NegCond cc) rx], maskNone, scr1)
    else
      some ([moviI rd (cb.setWidth 64), cmov cc ra], maskNone, scr)
  | .imm ca, .gpr rb =>
    if rd == rb then
      let (mv, rx, scr1) := x64MovImmScr scr (ca.setWidth 64)
      some (mv ++ [cmov cc rx], maskNone, scr1)
    else
      some ([moviI rd (ca.setWidth 64), cmov (x64NegCond cc) rb], maskNone, scr)
  | .imm ca, .imm cb =>
    if ca == cb then some ([moviI rd (ca.setWidth 64)], maskNone, scr)
    else if ca == 1#w.bits && cb == 0#w.bits then some (setccMoveIns rd cc, maskNone, scr)
    else if ca == 0#w.bits && cb == 1#w.bits then
      some (setccMoveIns rd (x64NegCond cc), maskNone, scr)
    else match selectFlagMaskIns w cc ca cb rd with
      | some (c, cl) => some (c, cl, scr)
      | none =>
        let (mv, rx, scr1) := x64MovImmScr scr (ca.setWidth 64)
        some ([moviI rd (cb.setWidth 64)] ++ mv ++ [cmov cc rx], maskNone, scr1)
  | _, _ => none

/-- Scratch-constant-aware shift helper (`shl`/`lshr`/`ashr`). -/
@[expose] def opShiftScrIns (scr : List (Reg64 × BitVec 64)) (w : Width) (sk : ShiftKind)
    (pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)) (rd : Reg64) :
    Option (List Instr × FlagMask × List (Reg64 × BitVec 64)) :=
  let keep : Bool := match pb, pa with
    | .imm _, _ => true
    | .gpr _, .gpr _ => w == .W32 || w == .W64
    | _, _ => false
  match (w == .W32 || w == .W64), sk.toBmi2Op?, pa, pb with
  | true, some bmiOp, .imm ca, .gpr rb =>
    let (mv, rx, scr1) := x64MovImmScr scr (ca.setWidth 64)
    some (mv ++ [x64InsI w (bmiOp (regW w rd) (.reg (regW w rx)) (regW w rb))], maskNone, scr1)
  | _, _, _, _ => (opShiftIns w sk pa pb rd).map fun (c, cl) => (c, cl, if keep then scr else [])

/-- Scratch registers preserved across immediate-count `opFunnelIns` (`X4`). -/
@[expose] def x64FunnelImmScr {n : Nat} (isRight : Bool)
    (pa pb pc : PArg Reg64 RegMm CondCode (.bits n)) (rd : Reg64)
    (scr : List (Reg64 × BitVec 64)) : List (Reg64 × BitVec 64) :=
  match pc with
  | .imm c =>
    if c.toNat % n == 0 then scr
    else
      let dstArg := if isRight then pb else pa
      let srcArg := if isRight then pa else pb
      match dstArg, srcArg with
      | .gpr rDst, .gpr rSrc =>
        if rDst == rd || rSrc != rd then scr else x64ScrKill [.r11] scr
      | .imm _, .gpr rSrc =>
        if rSrc != rd then scr else x64ScrKill [.r11] scr
      | .gpr _, .imm _ => x64ScrKill [.r10] scr
      | _, _ => []
  | _ => []

/-- Scratch-constant-aware `x64Op` (`OPT-7b`) caching `[.r10, .r11]` across scalar ops. -/
@[expose] def x64OpScr (scr : List (Reg64 × BitVec 64)) {sig rs : List Ty} (code : OpCode sig rs)
    (pas : Tup (PArg Reg64 RegMm CondCode) sig) (dsts : Tup (PDst Reg64 RegMm CondCode) rs)
    (vh : VariantHint) : Option (List Directive × FlagMask × List (Reg64 × BitVec 64)) :=
  let fromIns (opt : Option (List Instr × FlagMask × List (Reg64 × BitVec 64))) :=
    opt.map fun (ci, cl, s') => (emitClean ci, cl, s')
  match code, pas, dsts with
  | .add (.bits n), (pa, pb, ()), (.gpr rd, ()) =>
    fromIns (withWidth (F := fun k => PArg Reg64 RegMm CondCode (.bits k) ×
      PArg Reg64 RegMm CondCode (.bits k)) n (pa, pb) fun w (p, q) =>
      opBinScrIns scr w .add p q rd vh)
  | .sub (.bits n), (pa, pb, ()), (.gpr rd, ()) =>
    fromIns (withWidth (F := fun k => PArg Reg64 RegMm CondCode (.bits k) ×
      PArg Reg64 RegMm CondCode (.bits k)) n (pa, pb) fun w (p, q) =>
      opBinScrIns scr w .sub p q rd vh)
  | .mul (.bits n), (pa, pb, ()), (.gpr rd, ()) =>
    fromIns (withWidth (F := fun k => PArg Reg64 RegMm CondCode (.bits k) ×
      PArg Reg64 RegMm CondCode (.bits k)) n (pa, pb) fun w (p, q) =>
      opBinScrIns scr w .mul p q rd vh)
  | .and (.bits n), (pa, pb, ()), (.gpr rd, ()) =>
    fromIns (withWidth (F := fun k => PArg Reg64 RegMm CondCode (.bits k) ×
      PArg Reg64 RegMm CondCode (.bits k)) n (pa, pb) fun w (p, q) =>
      opBinScrIns scr w .and p q rd vh)
  | .or (.bits n), (pa, pb, ()), (.gpr rd, ()) =>
    fromIns (withWidth (F := fun k => PArg Reg64 RegMm CondCode (.bits k) ×
      PArg Reg64 RegMm CondCode (.bits k)) n (pa, pb) fun w (p, q) =>
      opBinScrIns scr w .or p q rd vh)
  | .xor (.bits n), (pa, pb, ()), (.gpr rd, ()) =>
    fromIns (withWidth (F := fun k => PArg Reg64 RegMm CondCode (.bits k) ×
      PArg Reg64 RegMm CondCode (.bits k)) n (pa, pb) fun w (p, q) =>
      opBinScrIns scr w .xor p q rd vh)
  | .cmp co (.bits n) _ h, (pa, pb, ()), (pd, ()) =>
    fromIns (withWidth (F := fun k => PArg Reg64 RegMm CondCode (.bits k) ×
      PArg Reg64 RegMm CondCode (.bits k)) n (pa, pb) fun w (p, q) =>
      opCmpScrIns scr w co p q (cast (congrArg (PDst Reg64 RegMm CondCode) h) pd))
  | .select (.bits n), (pc, pa, pb, ()), (.gpr rd, ()) =>
    fromIns (withWidth (F := fun k => PArg Reg64 RegMm CondCode (.bits k) ×
      PArg Reg64 RegMm CondCode (.bits k)) n (pa, pb) fun w (p, q) =>
      match pc with
      | .imm b => (opCopyBitsIns w (if b then p else q) rd).map fun (c, cl) => (c, cl, scr)
      | .flag cc => selectFlagSeqScrIns scr w cc p q rd
      | .gpr rc =>
        let fast? : Option (List Instr × FlagMask × List (Reg64 × BitVec 64)) :=
          match p, q with
          | .imm ca, .imm cb => (selectGprMaskIns w rc ca cb rd).map fun (c, cl) => (c, cl, scr)
          | _, _ => none
        match fast? with
        | some res => some res
        | none =>
          (selectFlagSeqScrIns scr w .nz p q rd).map fun (c, _, scr1) =>
            (x64InsI .W8 (.test (.reg (b8 rc)) (.reg (b8 rc))) :: c, maskAll, scr1)
      | .vec _ => none)
  | .shl (.bits n), (pa, pb, ()), (.gpr rd, ()) =>
    fromIns (withWidth (F := fun k => PArg Reg64 RegMm CondCode (.bits k) ×
      PArg Reg64 RegMm CondCode (.bits k)) n (pa, pb) fun w (p, q) =>
      opShiftScrIns scr w .shl p q rd)
  | .lshr (.bits n), (pa, pb, ()), (.gpr rd, ()) =>
    fromIns (withWidth (F := fun k => PArg Reg64 RegMm CondCode (.bits k) ×
      PArg Reg64 RegMm CondCode (.bits k)) n (pa, pb) fun w (p, q) =>
      opShiftScrIns scr w .lshr p q rd)
  | .ashr (.bits n), (pa, pb, ()), (.gpr rd, ()) =>
    fromIns (withWidth (F := fun k => PArg Reg64 RegMm CondCode (.bits k) ×
      PArg Reg64 RegMm CondCode (.bits k)) n (pa, pb) fun w (p, q) =>
      opShiftScrIns scr w .ashr p q rd)
  | _, _, _ =>
    (x64Op code pas dsts vh).map fun (c, cl) =>
      let scr' := match code, pas, dsts with
        | .copy _, _, _ | .declassify _, _, _ | .neg _, _, _ | .not (.bits _), _, _
        | .not .bool, _, _
        | .zext _ _, _, _ | .sext _ _, _, _ | .trunc _ _, _, _ | .ofBool _, _, _
        | .bitcast _ _ _, _, _ | .bswap _, _, _ | .clz _, _, _ | .ctz _, _, _ | .popcnt _, _, _ =>
          scr
        | .rotl _, (_, .imm _, _), _ | .rotr _, (_, .imm _, _), _ => scr
        | .fshl _, (pa, pb, pc, ()), (.gpr rd, ()) => x64FunnelImmScr false pa pb pc rd scr
        | .fshr _, (pa, pb, pc, ()), (.gpr rd, ()) => x64FunnelImmScr true pa pb pc rd scr
        | .and .bool, (.gpr _, .gpr _, ()), _ | .or .bool, (.gpr _, .gpr _, ()), _
        | .xor .bool, (.gpr _, .gpr _, ()), _
        | .and .bool, (.imm _, .imm _, ()), _ | .or .bool, (.imm _, .imm _, ()), _
        | .xor .bool, (.imm _, .imm _, ()), _ => scr
        | .cls _, _, _ => x64ScrKill [.r11] scr
        | _, _, _ => []
      (c, cl, scr')

/-- Scratch-constant-aware `opAddrScr?` (with `scrAddrReg? := none` so `saOut = none`);
enables `OPT-7b` scratch caching across flag-setting ALU ops
(`add`/`sub`/`and`/`or`/`xor`/`neg`). -/
@[expose] def x64OpAddrScr (scr : List (Reg64 × BitVec 64)) (_sa : Option (ScrAddr Reg64))
    {sig rs : List Ty} (code : OpCode sig rs) (pas : Tup (PArg Reg64 RegMm CondCode) sig)
    (dsts : Tup (PDst Reg64 RegMm CondCode) rs) (vh : VariantHint) :
    Option (List Directive × FlagMask × List (Reg64 × BitVec 64) × Option (ScrAddr Reg64)) :=
  (x64OpScr scr code pas dsts vh).map fun (c, cl, s') => (c, cl, s', none)

/-- Scratch-constant-aware `x64CmpMem`: preserves `scr` across memory compares and reuses
cached constants in `.r10`/`.r11` for 64-bit / swapped immediate compares. -/
@[expose] def cmpMemCoreScrIns (scr : List (Reg64 × BitVec 64)) (preEmpty : Bool) (w : Width)
    (addr : AddrExpr) (swapped : Bool) (pb : PArg Reg64 RegMm CondCode (.bits w.bits)) :
    Option (List Instr × List (Reg64 × BitVec 64)) :=
  match pb with
  | .gpr ry =>
    let ins := if swapped then x64InsI w (.cmp (.reg (regW w ry)) (.regOrMem (.mem addr)))
               else x64InsI w (.cmp (.mem addr) (.reg (regW w ry)))
    some ([ins], scr)
  | .imm cy =>
    let c64 := cy.setWidth 64
    let loadConst (scr0 : List (Reg64 × BitVec 64)) :=
      if preEmpty then x64MovImmScr scr0 c64
      else if scr0.any (fun p => p.1 == .r11 && p.2 == c64) then ([], .r11, scr0)
      else ([moviI .r11 c64], .r11, x64ScrPut .r11 c64 scr0)
    if swapped then
      let (mv, rx, scr1) := loadConst scr
      some (mv ++ [x64InsI w (.cmp (.reg (regW w rx)) (.regOrMem (.mem addr)))], scr1)
    else if w != .W64 || fitsImm32 c64 then
      some ([x64InsI w (.cmp (.mem addr) (immBitsOp w cy))], scr)
    else
      let (mv, rx, scr1) := loadConst scr
      some (mv ++ [x64InsI w (.cmp (.mem addr) (.reg (regW w rx)))], scr1)
  | .vec _ => none

/-- Scratch-constant-aware `cmpMemAddrScr?` (`saOut = none`). -/
@[expose] def x64CmpMemAddrScr (scr : List (Reg64 × BitVec 64)) (_sa : Option (ScrAddr Reg64))
    (co : CmpOp) (n : Nat) (a : AddrArg Reg64) (pb : PArg Reg64 RegMm CondCode (.bits n))
    (pd : PDst Reg64 RegMm CondCode .bool) :
    Option (List Directive × FlagMask × List (Reg64 × BitVec 64) × Option (ScrAddr Reg64)) :=
  if !x64AddrValid a then none else
  (withWidth (F := fun k => PArg Reg64 RegMm CondCode (.bits k)) n pb fun w pb' =>
    let pre := (addrToExprIns a).1
    let addr := (addrToExprIns a).2.1
    let scr0 := if pre.isEmpty then scr else x64ScrKill [.r10] scr
    match pd with
    | .gpr rd => do
      let (core, scr1) ← cmpMemCoreScrIns scr0 pre.isEmpty w addr false pb'
      some (pre ++ core ++ setccOnlyIns rd (condOf co), maskAll, scr1)
    | .flag cc =>
      if cc == condOf co then do
        let (core, scr1) ← cmpMemCoreScrIns scr0 pre.isEmpty w addr false pb'
        some (pre ++ core, maskAll, scr1)
      else if cc == condOf co.swap then do
        let (core, scr1) ← cmpMemCoreScrIns scr0 pre.isEmpty w addr true pb'
        some (pre ++ core, maskAll, scr1)
      else none
    | .vec _ => none).map fun (ci, cl, s') => (emitClean ci, cl, s', none)

/-- Scratch-constant-aware `testDirectIns`: preserves `scr` across register/small-immediate
bit-tests and reuses cached `.r10`/`.r11` for 64-bit non-imm32/uimm32 masks. -/
@[expose] def testDirectScrIns (scr : List (Reg64 × BitVec 64)) (w : Width)
    (pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)) :
    Option (List Instr × List (Reg64 × BitVec 64)) :=
  let regImm (rx : Reg64) (cy : BitVec w.bits) : List Instr × List (Reg64 × BitVec 64) :=
    if (w == .W32 || w == .W64) && fitsUImm8 (cy.setWidth 64) then
      ([x64InsI .W8 (.test (.reg (b8 rx)) (immBitsOp .W8 (cy.setWidth 8)))], scr)
    else if w != .W64 || fitsImm32 (cy.setWidth 64) then
      ([x64InsI w (.test (.reg (regW w rx)) (immBitsOp w cy))], scr)
    else if fitsUImm32 (cy.setWidth 64) then
      ([x64InsI .W32 (.test (.reg (d rx)) (immBitsOp .W32 (cy.setWidth 32)))], scr)
    else
      let (mv, r1, scr1) := x64MovImmScr scr (cy.setWidth 64)
      (mv ++ [x64InsI w (.test (.reg (regW w rx)) (.reg (regW w r1)))], scr1)
  match pa, pb with
  | .gpr rx, .gpr ry => some ([x64InsI w (.test (.reg (regW w rx)) (.reg (regW w ry)))], scr)
  | .gpr rx, .imm cy => some (regImm rx cy)
  | .imm cx, .gpr ry => some (regImm ry cx)
  | .imm cx, .imm cy =>
    let (mv1, r1, scr1) := x64MovImmScr scr (cx.setWidth 64)
    let (mv2, r2, scr2) := x64MovImmScr scr1 (cy.setWidth 64)
    some (mv1 ++ mv2 ++ [x64InsI w (.test (.reg (regW w r1)) (.reg (regW w r2)))], scr2)
  | _, _ => none

/-- Scratch-constant-aware `x64TestOpIns`. -/
@[expose] def x64TestOpScrIns (scr : List (Reg64 × BitVec 64)) (n : Nat) (neg : Bool)
    (pa pb : PArg Reg64 RegMm CondCode (.bits n)) (pd : PDst Reg64 RegMm CondCode .bool) :
    Option (List Instr × FlagMask × List (Reg64 × BitVec 64)) :=
  withWidth (F := fun k => PArg Reg64 RegMm CondCode (.bits k) ×
                          PArg Reg64 RegMm CondCode (.bits k)) n (pa, pb) fun w (pa', pb') =>
    let wantCc : CondCode := if neg then .nz else .z
    match pd with
    | .gpr rd =>
      match pa', pb' with
      | .imm cx, .imm cy =>
        let res := (if neg then CmpOp.ne else CmpOp.eq).evalBits (cx &&& cy) 0#w.bits
        some ([moviI rd (BitVec.ofNat 64 res.toNat)], maskNone, scr)
      | _, _ => do
        let (t, scr1) ← testDirectScrIns scr w pa' pb'
        some (t ++ setccOnlyIns rd wantCc, maskAll, scr1)
    | .flag cc =>
      if cc == wantCc then do
        let (t, scr1) ← testDirectScrIns scr w pa' pb'
        some (t, maskAll, scr1)
      else none
    | .vec _ => none

/-- Scratch-constant-aware `x64TestOp` (`testOpScr?`). -/
@[expose] def x64TestOpScr (scr : List (Reg64 × BitVec 64)) (n : Nat) (neg : Bool)
    (pa pb : PArg Reg64 RegMm CondCode (.bits n)) (pd : PDst Reg64 RegMm CondCode .bool) :
    Option (List Directive × FlagMask × List (Reg64 × BitVec 64)) :=
  (x64TestOpScrIns scr n neg pa pb pd).map fun (ci, cl, s') => (emitClean ci, cl, s')

/-- Scratch-constant-aware `x64TestMemIns`: preserves untouched scratch constants across
memory bit-tests and reuses cached `.r10`/`.r11` for 64-bit masks. -/
@[expose] def x64TestMemScrIns (scr : List (Reg64 × BitVec 64)) (n : Nat) (neg : Bool)
    (a : AddrArg Reg64) (pb : PArg Reg64 RegMm CondCode (.bits n))
    (pd : PDst Reg64 RegMm CondCode .bool) :
    Option (List Instr × FlagMask × List (Reg64 × BitVec 64)) :=
  if !x64AddrValid a then none else
  withWidth (F := fun k => PArg Reg64 RegMm CondCode (.bits k)) n pb fun w pb' =>
    let narrow? : Option (List Instr × List (Reg64 × BitVec 64)) :=
      match pb' with
      | .imm cy =>
        (singleNonZeroByte? w (cy.setWidth 64)).bind fun (k, b8) =>
          (addAddrByteOff? a k).bind fun a' =>
            if x64AddrValid a' then
              let pre' := (addrToExprIns a').1
              let addr' := (addrToExprIns a').2.1
              let scr' := if pre'.isEmpty then scr else x64ScrKill [.r10] scr
              some (pre' ++ [x64InsI .W8 (.test (.mem addr') (immBitsOp .W8 b8))], scr')
            else none
      | _ => none
    let emitted? : Option (List Instr × List (Reg64 × BitVec 64)) :=
      narrow? <|>
        let pre := (addrToExprIns a).1
        let addr := (addrToExprIns a).2.1
        let scr0 := if pre.isEmpty then scr else x64ScrKill [.r10] scr
        let core? : Option (List Instr × List (Reg64 × BitVec 64)) :=
          match pb' with
          | .gpr ry => some ([x64InsI w (.test (.mem addr) (.reg (regW w ry)))], scr0)
          | .imm cy =>
            if w != .W64 || fitsImm32 (cy.setWidth 64) then
              some ([x64InsI w (.test (.mem addr) (immBitsOp w cy))], scr0)
            else if fitsUImm32 (cy.setWidth 64) then
              some ([x64InsI .W32 (.test (.mem addr) (immBitsOp .W32 (cy.setWidth 32)))], scr0)
            else
              let c64 := cy.setWidth 64
              let (mv, rx, scr1) :=
                if pre.isEmpty then x64MovImmScr scr0 c64
                else if scr0.any (fun p => p.1 == .r11 && p.2 == c64) then ([], .r11, scr0)
                else ([moviI .r11 c64], .r11, x64ScrPut .r11 c64 scr0)
              some (mv ++ [x64InsI w (.test (.mem addr) (.reg (regW w rx)))], scr1)
          | .vec _ => none
        core?.map fun (c, s') => (pre ++ c, s')
    let wantCc : CondCode := if neg then .nz else .z
    match pd with
    | .gpr rd => do
      let (ins, s') ← emitted?
      some (ins ++ setccOnlyIns rd wantCc, maskAll, s')
    | .flag cc =>
      if cc == wantCc then do
        let (ins, s') ← emitted?
        some (ins, maskAll, s')
      else none
    | .vec _ => none

/-- Scratch-constant-aware `x64TestMem` (`testMemScr?`). -/
@[expose] def x64TestMemScr (scr : List (Reg64 × BitVec 64)) (n : Nat) (neg : Bool)
    (a : AddrArg Reg64) (pb : PArg Reg64 RegMm CondCode (.bits n))
    (pd : PDst Reg64 RegMm CondCode .bool) :
    Option (List Directive × FlagMask × List (Reg64 × BitVec 64)) :=
  (x64TestMemScrIns scr n neg a pb pd).map fun (ci, cl, s') => (emitClean ci, cl, s')

/-- Typed x64 scalar `GprIsa` instance. -/
@[expose] def x64Gpr : GprIsa Reg64 RegMm CondCode Directive where
  condReads := x64CondReads
  negCond := x64NegCond
  zeroFlags := [.c, .o]
  clearFlags := emitClean [x64InsI .W32 (.xor (.reg (d .r10)) (.reg (d .r10)))]
  mov rd rs := emitClean [movI rd rs]
  movi rd c := emitClean [moviI rd c]
  setcc := setccOnly
  jmp l := emitClean [x64InsI .W64 (.jmp (.rel (.sub (.label l) .after_current_instruction)))]
  jcc cc l := emitClean [x64InsI .W64 (.jcc cc l)]
  jnzGpr r l := x64JnzGpr r false l
  op := x64Op
  load := x64Load
  store := x64Store
  supportsScalarOp := x64SupportsScalarOp
  cmpFlags := [.z, .nz, .l, .ge, .le, .g, .be, .a]
  zeroUpper32Load := true
  zeroExtLoad := true
  zeroUpper32Op := x64ZeroUpper32Op
  elideZext32 := true
  testOp := x64TestOp
  cmpMem := x64CmpMem
  testMem := x64TestMem
  loadSext := x64LoadSext
  testJcc := x64TestJcc
  aluMem := x64AluMem
  zeroUpper32AluMem := true
  jnzMem := x64JnzMem
  rmwMem := x64RmwMem
  leaArith := x64LeaArith
  zeroUpper32LeaArith := true
  jnzGprInv? := some x64JnzGpr
  condOfCmp? := some ∘ condOf
  boolFlagOut? := x64BoolFlagOut
  cmpFlagsOut? := x64CmpFlagsOut
  aluZeroOut? := x64AluZeroOut
  hasTestFlags := true
  cmpMemFlagsOut? := x64CmpMemFlagsOut
  moviDeadFlags? := some x64MoviDeadFlags
  zeroExtOp := x64ZeroExtOp
  preferRegImm? := some x64PreferRegImm
  preferStoreRegImm := x64PreferStoreRegImm
  storeScr? := some x64StoreScr
  loadScr? := some x64LoadScr
  opScr? := some x64OpScr
  opAddrScr? := some x64OpAddrScr
  cmpMemAddrScr? := some x64CmpMemAddrScr
  testMemZextIdx? := some x64TestMemZextIdx
  testOpScr? := some x64TestOpScr
  testMemScr? := some x64TestMemScr

end LeanQbe.T.Amd64
