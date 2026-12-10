/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.RB64.Isa
public import LeanQbe.T.FastInterp.RB64.Sem
public import LeanQbe.T.FastInterp.FrontendCommon

/-!
# Verified QBE IR → RB64 Operation Emission (`LeanQbe.T.FastInterp.RB64.Emit`)

Lowers scalar `LeanQbe.T.Op`, `load`, `store`, `ret`, and parallel `jump` moves directly into
`RB64.Instr` sequences obeying the analysis-free lowering conventions:
* Single-result expansions are strictly in-place on destination slot `depth`.
* All temporaries (`emitCmpRR` signed sub-64, `smulw`, `addc`, `rotl`, `rotr`, exotic signed div,
  `materializeArg`) live in ordinary SSA temp slots (`depth + 1`, ...).
* Division/remainder ops map standard widths `{8, 16, 32, 64}` 1:1 onto RB64's 6 FI-aligned
  division intrinsics (`udivt`, `uremt`, `sdivt`, `sremt`, `udivz`, `sdivz`) using `RB64.Width`,
  and sign-extend exotic widths `n ∉ {8, 16, 32, 64}` via `.w64` + `andi`.
* `.load .bool` emits `.lbu` (zero cold-escape penalty; sound for forward simulation because
  source `loadVal .bool` traps on byte `≥ 2`).
* `opReqSlots` computes a pure `Nat` upper bound on all slots used by `emitOp`, checked `< 65536`
  prior to any `UInt16.ofNat`.
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.FastInterp.QbeToRB64

open LeanQbe.T
open LeanQbe.T.FastInterp
open LeanQbe.T.FastInterp.RB64

/-- Supported `OpCode` predicate for QBE → RB64 compilation (`⊇ opCodeFiSupported`). -/
def opRB64Supported {as rs : List Ty} (c : OpCode as rs) : Bool :=
  opCodeFiSupported c

/-- Emit one single-move RB64 instruction (`mov` or `movi`). -/
def emitSrcMove (dst : Slot) : JumpSrc → RB64.Instr
  | .slot s => .mov dst s
  | .imm v => .movi dst v

/-- Emit parallel moves + `jmp` for `TFlat.jump`. -/
def emitJumpMoves (depth dstBase tgtPc : Nat) {ts : List Ty}
    (args : Tup (Arg K) ts) : List RB64.Instr :=
  let moves := collectJumpMoves depth dstBase args
  if noOverwrite [] moves then
    moves.map (fun (d, src) => emitSrcMove d src) ++ [.jmp (UInt32.ofNat tgtPc)]
  else
    let scratchBase := max depth (dstBase + ts.length)
    let phase1 := moves.mapIdx fun i (_, src) =>
      emitSrcMove (UInt16.ofNat (scratchBase + i)) src
    let phase2 := moves.mapIdx fun i (d, _) =>
      .mov d (UInt16.ofNat (scratchBase + i))
    phase1 ++ phase2 ++ [.jmp (UInt32.ofNat tgtPc)]

/-- Ensure `a` resides in a `Slot`: returns `(preInstrs, slot, nextScratch)`. -/
def materializeArg (depth scratch : Nat) {t : Ty} :
    Arg K t → List RB64.Instr × Slot × Nat
  | .var i => ([], slotOf depth i, scratch)
  | .imm c =>
    let s := UInt16.ofNat scratch
    ([.movi s (encVal c)], s, scratch + 1)

/-- Copy a tuple of `Arg K`s sequentially into `[dstBase, dstBase + ts.length)`. -/
def emitArgsTo (depth dstBase : Nat) : {ts : List Ty} → Tup (Arg K) ts → List RB64.Instr
  | [], () => []
  | _ :: _, (a, as) =>
    emitSrcMove (UInt16.ofNat dstBase) (jumpSrcOfArg depth a) ::
      emitArgsTo depth (dstBase + 1) as

/-- Emit a 1-instruction move (`mov` or `movi`) of `a` into `depth`. -/
def emitMoveArg (depth : Nat) {t : Ty} (a : Arg K t) : List RB64.Instr :=
  [emitSrcMove (UInt16.ofNat depth) (jumpSrcOfArg depth a)]

/-- Emit a unary RB64 instruction on `a`, writing in-place to `depth`. -/
def emitUnary (depth : Nat) {t : Ty} (a : Arg K t)
    (mk : Slot → Slot → RB64.Instr) : List RB64.Instr :=
  let d := UInt16.ofNat depth
  let (pre, sa, _) := materializeArg depth depth a
  pre ++ [mk d sa]

/-- Emit a commutative binary RB64 instruction with immediate RHS specialization. -/
def emitBinComm (depth : Nat) {t : Ty} (a b : Arg K t)
    (mkRR : Slot → Slot → Slot → RB64.Instr)
    (mkRI : Slot → Slot → UInt64 → RB64.Instr) : List RB64.Instr :=
  let d := UInt16.ofNat depth
  match a, b with
  | .var i, .imm c => [mkRI d (slotOf depth i) (encVal c)]
  | .imm c, .var i => [mkRI d (slotOf depth i) (encVal c)]
  | .imm c1, .imm c2 => [.movi d (encVal c1), mkRI d d (encVal c2)]
  | .var i, .var j => [mkRR d (slotOf depth i) (slotOf depth j)]

/-- Emit 64-bit add-immediate, canonicalizing small negative immediates to `.opt (.subi ..)`. -/
def mkAddI64 (d a : Slot) (imm : UInt64) : RB64.Instr :=
  if imm ≤ mask32 then .addi d a imm
  else if (0 - imm) ≤ mask32 then .opt (.subi d a (0 - imm))
  else .addi d a imm

/-- Emit 64-bit xor-immediate, canonicalizing `mask64` to `.core (.not ..)`. -/
def mkXorI (d a : Slot) (imm : UInt64) : RB64.Instr :=
  if imm == mask64 then .not d a
  else .xori d a imm

/-- Emit 64-bit or zero-extended 32-bit subtraction, folding `- imm` into `mkAddI64`/`addizw`. -/
def emitSubW (depth : Nat) {t : Ty} (a b : Arg K t) (is32 : Bool) : List RB64.Instr :=
  let d := UInt16.ofNat depth
  let mkSub := if is32 then RB64.Instr.subzw else RB64.Instr.sub
  let mkAddI := fun dst src imm =>
    if is32 then RB64.Instr.addizw dst src ((0 - imm) &&& mask32)
    else mkAddI64 dst src (0 - imm)
  match a, b with
  | .var i, .imm c => [mkAddI d (slotOf depth i) (encVal c)]
  | .imm c1, .imm c2 => [.movi d (encVal c1), mkAddI d d (encVal c2)]
  | .imm c, .var j =>
    let v := encVal c
    if !is32 && v == 0 then [.neg d (slotOf depth j)]
    else [.movi d v, mkSub d d (slotOf depth j)]
  | .var i, .var j => [mkSub d (slotOf depth i) (slotOf depth j)]

/-- Emit a 32-bit or 64-bit shift with immediate count specialization. -/
def emitShiftFixed (depth n : Nat) (a b : Arg K (.bits n))
    (mkRR : Slot → Slot → Slot → RB64.Instr)
    (mkRI : Slot → Slot → UInt8 → RB64.Instr) : List RB64.Instr :=
  let d := UInt16.ofNat depth
  match a, b with
  | .var i, .imm c => [mkRI d (slotOf depth i) (UInt8.ofNat (c.toNat % n))]
  | .imm c1, .imm c2 => [.movi d (encVal c1), mkRI d d (UInt8.ofNat (c2.toNat % n))]
  | .imm c, .var j => [.movi d (encVal c), mkRR d d (slotOf depth j)]
  | .var i, .var j => [mkRR d (slotOf depth i) (slotOf depth j)]

/-- Emit a binary instruction without immediate specialization. -/
def emitBinNoImm (depth : Nat) {t1 t2 : Ty} (a : Arg K t1) (b : Arg K t2)
    (mkRR : Slot → Slot → Slot → RB64.Instr) : List RB64.Instr :=
  let d := UInt16.ofNat depth
  let (pre1, sa, sc1) := materializeArg depth depth a
  let (pre2, sb, _) := materializeArg depth sc1 b
  pre1 ++ pre2 ++ [mkRR d sa sb]

/-- Emit a 2-result binary instruction writing `(depth, depth + 1)`. -/
def emitBin2 (depth : Nat) {t : Ty} (a b : Arg K t)
    (mk : Slot → Slot → Slot → Slot → RB64.Instr) : List RB64.Instr :=
  let d0 := UInt16.ofNat depth
  let d1 := UInt16.ofNat (depth + 1)
  let (pre1, sa, sc1) := materializeArg depth depth a
  let (pre2, sb, _) := materializeArg depth sc1 b
  pre1 ++ pre2 ++ [mk d0 d1 sa sb]

/-- Emit a 3-input, 1-result instruction writing `depth`. -/
def emitTern (depth : Nat) {t0 t1 t2 : Ty} (a0 : Arg K t0) (a1 : Arg K t1) (a2 : Arg K t2)
    (mk : Slot → Slot → Slot → Slot → RB64.Instr) : List RB64.Instr :=
  let d := UInt16.ofNat depth
  let (pre0, s0, sc1) := materializeArg depth depth a0
  let (pre1, s1, sc2) := materializeArg depth sc1 a1
  let (pre2, s2, _) := materializeArg depth sc2 a2
  pre0 ++ pre1 ++ pre2 ++ [mk d s0 s1 s2]

/-- Emit a 3-input, 2-result instruction writing `(depth, depth + 1)`. -/
def emitTern2 (depth : Nat) {t0 t1 t2 : Ty} (a0 : Arg K t0) (a1 : Arg K t1) (a2 : Arg K t2)
    (mk : Slot → Slot → Slot → Slot → Slot → RB64.Instr) : List RB64.Instr :=
  let d0 := UInt16.ofNat depth
  let d1 := UInt16.ofNat (depth + 1)
  let (pre0, s0, sc1) := materializeArg depth depth a0
  let (pre1, s1, sc2) := materializeArg depth sc1 a1
  let (pre2, s2, _) := materializeArg depth sc2 a2
  pre0 ++ pre1 ++ pre2 ++ [mk d0 d1 s0 s1 s2]

/-- Emit sign-extension of `src` from `w` bits (`1 ≤ w ≤ 64`) into `tmp`. -/
def emitSextFixed (tmp src : Slot) (w : Nat) : List RB64.Instr × Slot :=
  if w == 64 then ([], src)
  else if w == 32 then ([.sextw tmp src], tmp)
  else if w == 16 then ([.sexth tmp src], tmp)
  else if w == 8 then ([.sextb tmp src], tmp)
  else
    let sh := UInt8.ofNat (64 - w)
    ([.slli tmp src sh, .srai tmp tmp sh], tmp)

/-- Map standard bit widths `{8, 16, 32, 64}` to `RB64.Width`. -/
def widthOfNat? : Nat → Option RB64.Width
  | 8 => some .w8
  | 16 => some .w16
  | 32 => some .w32
  | 64 => some .w64
  | _ => none

/-- True iff `o` is a signed integer comparison predicate. -/
def isSignedCmp : CmpOp → Bool
  | .slt | .sle | .sgt | .sge => true
  | _ => false

/-- Emit register-immediate comparison writing in-place to `depth`.
Directly emits `OptOp.cmpi` / `OptOp.cmp` (zero `W2`/`W3` post-pass needed). -/
def emitCmpRI (depth : Nat) (o : CmpOp) (w : Nat) (sa : Slot) (rawImm : UInt64) :
    List RB64.Instr :=
  let d := UInt16.ofNat depth
  if !(isSignedCmp o) then
    match o with
    | .eq => [.opt (.cmpi 0 d sa rawImm .w64)]
    | .ne =>
      if rawImm == 0 then [.opt (.cmpi 1 d sa 0 .w64)]
      else [.movi d rawImm, .opt (.cmp 1 d sa d .w64)]
    | .ult =>
      if rawImm == 1 then [.opt (.cmpi 0 d sa 0 .w64)]
      else [.opt (.cmpi 2 d sa rawImm .w64)]
    | .uge =>
      if rawImm == 0 then [.movi d 1]
      else if rawImm == 1 then [.opt (.cmpi 1 d sa 0 .w64)]
      else [.opt (.cmpi 5 d sa rawImm .w64)]
    | .ule =>
      if rawImm == mask64 then [.movi d 1]
      else if rawImm == 0 then [.opt (.cmpi 0 d sa 0 .w64)]
      else [.opt (.cmpi 2 d sa (rawImm + 1) .w64)]
    | .ugt =>
      if rawImm == mask64 then [.movi d 0]
      else if rawImm == 0 then [.opt (.cmpi 1 d sa 0 .w64)]
      else [.opt (.cmpi 5 d sa (rawImm + 1) .w64)]
    | _ => [.trap]
  else if w == 0 then
    let v : UInt64 := match o with | .sle | .sge => 1 | _ => 0
    [.movi d v]
  else
    let sh := UInt8.ofNat (64 - w)
    let simm := (sext64 sh rawImm).toUInt64
    let maxS : UInt64 := ((1 : UInt64) <<< (w - 1).toUInt64) - 1
    match widthOfNat? w with
    | some bw =>
      match o with
      | .slt => [.opt (.cmpi 6 d sa (simm &&& bw.mask) bw)]
      | .sge =>
        if simm == 0x8000000000000000 && w == 64 then [.movi d 1]
        else [.opt (.cmpi 9 d sa (simm &&& bw.mask) bw)]
      | .sle =>
        if simm == maxS then [.movi d 1]
        else [.opt (.cmpi 6 d sa ((simm + 1) &&& bw.mask) bw)]
      | .sgt =>
        if simm == maxS then [.movi d 0]
        else [.opt (.cmpi 9 d sa ((simm + 1) &&& bw.mask) bw)]
      | _ => [.trap]
    | none =>
      let (pre, ta) := emitSextFixed d sa w
      match o with
      | .slt => pre ++ [.opt (.cmpi 6 d ta simm .w64)]
      | .sge => pre ++ [.opt (.cmpi 9 d ta simm .w64)]
      | .sle =>
        if simm == maxS then [.movi d 1]
        else pre ++ [.opt (.cmpi 6 d ta (simm + 1) .w64)]
      | .sgt =>
        if simm == maxS then [.movi d 0]
        else pre ++ [.opt (.cmpi 9 d ta (simm + 1) .w64)]
      | _ => [.trap]

/-- Emit register-register comparison writing to `depth`.
Directly emits `OptOp.cmp` (zero `W3` post-pass needed); uses ordinary temporary slot `depth + 1`
for the second sign-extended operand on every signed width. -/
def emitCmpRR (depth : Nat) (o : CmpOp) (w : Nat) (sa sb : Slot) : List RB64.Instr :=
  let d := UInt16.ofNat depth
  if !(isSignedCmp o) then
    match o with
    | .eq => [.opt (.cmp 0 d sa sb .w64)]
    | .ne => [.opt (.cmp 1 d sa sb .w64)]
    | .ult => [.opt (.cmp 2 d sa sb .w64)]
    | .ugt => [.opt (.cmp 2 d sb sa .w64)]
    | .uge => [.opt (.cmp 5 d sa sb .w64)]
    | .ule => [.opt (.cmp 5 d sb sa .w64)]
    | _ => [.trap]
  else if w == 0 then
    let v : UInt64 := match o with | .sle | .sge => 1 | _ => 0
    [.movi d v]
  else
    let t1 := UInt16.ofNat (depth + 1)
    let (p1, ta) := emitSextFixed d sa w
    let (p2, tb) := emitSextFixed t1 sb w
    let body : List RB64.Instr := match o with
      | .slt => [.opt (.cmp 6 d ta tb .w64)]
      | .sgt => [.opt (.cmp 6 d tb ta .w64)]
      | .sge => [.opt (.cmp 9 d ta tb .w64)]
      | .sle => [.opt (.cmp 9 d tb ta .w64)]
      | _ => [.trap]
    p1 ++ p2 ++ body

/-- Emit integer comparison of width `w` (`1` for `.bool`, `n` for `.bits n`). -/
def emitCmp (depth : Nat) (o : CmpOp) (w : Nat) {t : Ty}
    (a b : Arg K t) : List RB64.Instr :=
  let d := UInt16.ofNat depth
  let sh : UInt8 := if w == 0 then 0 else UInt8.ofNat (64 - w)
  match a, b with
  | .var i, .imm c => emitCmpRI depth o w (slotOf depth i) (encVal c)
  | .imm c, .var j => emitCmpRI depth o.swap w (slotOf depth j) (encVal c)
  | .imm c1, .imm c2 => [.movi d (evalCmp (cmpCode o) sh (encVal c1) (encVal c2))]
  | .var i, .var j => emitCmpRR depth o w (slotOf depth i) (slotOf depth j)

/-- Emit in-place masking of `d` to width `n` (`n ≤ 64`). -/
def emitMaskTo (d : Slot) (n : Nat) : List RB64.Instr :=
  if n == 64 then []
  else if n == 32 then [.zextw d d]
  else [.andi d d (widthMask n)]

/-- Emit signed division/remainder/total-division for width `1 ≤ n ≤ 64`.
Standard widths `{8, 16, 32, 64}` emit a single `RB64` op with `RB64.Width`; exotic widths
sign-extend to 64 bits, execute `.w64`, and mask back to `widthMask n`. -/
def emitSignedDiv (depth n : Nat) (a b : Arg K (.bits n))
    (mk : Slot → Slot → Slot → RB64.Width → RB64.Instr) : List RB64.Instr :=
  match widthOfNat? n with
  | some w => emitBinNoImm depth a b (fun d sa sb => mk d sa sb w)
  | none =>
    let d := UInt16.ofNat depth
    let sh := UInt8.ofNat (64 - n)
    let (pre1, sa0, sc1) := materializeArg depth (depth + 1) a
    let (pre2, sb0, sc2) := materializeArg depth sc1 b
    let tsa := UInt16.ofNat sc2
    let tsb := UInt16.ofNat (sc2 + 1)
    pre1 ++ pre2 ++ [
      .slli tsa sa0 sh, .srai tsa tsa sh,
      .slli tsb sb0 sh, .srai tsb tsb sh,
      mk d tsa tsb .w64,
      .andi d d (widthMask n)
    ]

/-- Lower one supported `Op K ts` at value depth `depth`. -/
def emitOp (depth : Nat) : {ts : List Ty} → Op K ts → List RB64.Instr
  | _, ⟨.copy _, (a, ())⟩ | _, ⟨.declassify _, (a, ())⟩ => emitMoveArg depth a
  | _, ⟨.add .bool, (a, b, ())⟩ => emitBinComm depth a b .xor .xori
  | _, ⟨.add (.bits n), (a, b, ())⟩ =>
    let d := UInt16.ofNat depth
    if n == 0 then [.movi d 0]
    else if n == 64 then emitBinComm depth a b .add mkAddI64
    else if n == 32 then emitBinComm depth a b .addzw .addizw
    else emitBinComm depth a b .add mkAddI64 ++ [.andi d d (widthMask n)]
  | _, ⟨.sub .bool, (a, b, ())⟩ => emitBinComm depth a b .xor .xori
  | _, ⟨.sub (.bits n), (a, b, ())⟩ =>
    let d := UInt16.ofNat depth
    if n == 0 then [.movi d 0]
    else if n == 64 then emitSubW depth a b false
    else if n == 32 then emitSubW depth a b true
    else emitSubW depth a b false ++ [.andi d d (widthMask n)]
  | _, ⟨.mul .bool, (a, b, ())⟩ => emitBinComm depth a b .and .andi
  | _, ⟨.mul (.bits n), (a, b, ())⟩ =>
    let d := UInt16.ofNat depth
    if n == 0 then [.movi d 0]
    else if n == 64 then emitBinNoImm depth a b .mul
    else if n == 32 then emitBinNoImm depth a b .mulzw
    else emitBinNoImm depth a b .mul ++ [.andi d d (widthMask n)]
  | _, ⟨.neg .bool, (a, ())⟩ => emitMoveArg depth a
  | _, ⟨.neg (.bits n), (a, ())⟩ =>
    let d := UInt16.ofNat depth
    if n == 0 then [.movi d 0]
    else emitUnary depth a .neg ++ emitMaskTo d n
  | _, ⟨.and .bool, (a, b, ())⟩ | _, ⟨.and (.bits _), (a, b, ())⟩ =>
    emitBinComm depth a b .and .andi
  | _, ⟨.or .bool, (a, b, ())⟩ | _, ⟨.or (.bits _), (a, b, ())⟩ =>
    emitBinComm depth a b .or .ori
  | _, ⟨.xor .bool, (a, b, ())⟩ | _, ⟨.xor (.bits _), (a, b, ())⟩ =>
    emitBinComm depth a b .xor mkXorI
  | _, ⟨.not .bool, (a, ())⟩ => emitUnary depth a (fun d sa => .xori d sa 1)
  | _, ⟨.not (.bits n), (a, ())⟩ =>
    let d := UInt16.ofNat depth
    if n == 0 then [.movi d 0]
    else if n == 64 then emitUnary depth a .not
    else emitUnary depth a (fun d sa => .xori d sa (widthMask n))
  | _, ⟨.shl .bool, (a, _, ())⟩ => emitMoveArg depth a
  | _, ⟨.shl (.bits n), (a, b, ())⟩ =>
    let d := UInt16.ofNat depth
    if n == 0 then [.movi d 0]
    else if n == 64 then emitShiftFixed depth n a b .sll .slli
    else if n == 32 then emitShiftFixed depth n a b .sllzw .sllizw
    else
      match b with
      | .imm c =>
        let (pre, sa, _) := materializeArg depth depth a
        pre ++ [.slli d sa (UInt8.ofNat (c.toNat % n)), .andi d d (widthMask n)]
      | .var _ =>
        let (pre1, sa, sc1) := materializeArg depth (depth + 1) a
        let (pre2, sb, sc2) := materializeArg depth sc1 b
        let tn := UInt16.ofNat sc2
        pre1 ++ pre2 ++ [
          .movi tn n.toUInt64, .uremt tn sb tn, .sll d sa tn, .andi d d (widthMask n)
        ]
  | _, ⟨.lshr .bool, (a, _, ())⟩ => emitMoveArg depth a
  | _, ⟨.lshr (.bits n), (a, b, ())⟩ =>
    let d := UInt16.ofNat depth
    if n == 0 then [.movi d 0]
    else if n == 64 then emitShiftFixed depth n a b .srl .srli
    else if n == 32 then emitShiftFixed depth n a b .srlzw .srli
    else
      match b with
      | .imm c =>
        let (pre, sa, _) := materializeArg depth depth a
        pre ++ [.srli d sa (UInt8.ofNat (c.toNat % n))]
      | .var _ =>
        let (pre1, sa, sc1) := materializeArg depth (depth + 1) a
        let (pre2, sb, sc2) := materializeArg depth sc1 b
        let tn := UInt16.ofNat sc2
        pre1 ++ pre2 ++ [.movi tn n.toUInt64, .uremt tn sb tn, .srl d sa tn]
  | _, ⟨.ashr .bool, (a, _, ())⟩ => emitMoveArg depth a
  | _, ⟨.ashr (.bits n), (a, b, ())⟩ =>
    let d := UInt16.ofNat depth
    if n == 0 then [.movi d 0]
    else if n == 64 then emitShiftFixed depth n a b .sra .srai
    else if n == 32 then
      match a, b with
      | .var i, .imm c =>
        [.sraiw d (slotOf depth i) (UInt8.ofNat (c.toNat % 32)), .zextw d d]
      | .imm c1, .imm c2 =>
        [.movi d (encVal c1), .sraiw d d (UInt8.ofNat (c2.toNat % 32)), .zextw d d]
      | .imm c, .var j => [.movi d (encVal c), .srazw d d (slotOf depth j)]
      | .var i, .var j => [.srazw d (slotOf depth i) (slotOf depth j)]
    else
      let sh := UInt8.ofNat (64 - n)
      match b with
      | .imm c =>
        let amt := UInt8.ofNat (c.toNat % n)
        let (pre, sa, _) := materializeArg depth depth a
        pre ++ [.slli d sa sh, .srai d d (sh + amt), .andi d d (widthMask n)]
      | .var _ =>
        let (pre1, sa, sc1) := materializeArg depth (depth + 1) a
        let (pre2, sb, sc2) := materializeArg depth sc1 b
        let tn := UInt16.ofNat sc2
        pre1 ++ pre2 ++ [
          .slli d sa sh, .srai d d sh,
          .movi tn n.toUInt64, .uremt tn sb tn,
          .sra d d tn, .andi d d (widthMask n)
        ]
  | _, ⟨.rotl .bool, (a, _, ())⟩ => emitMoveArg depth a
  | _, ⟨.rotl (.bits n), (a, b, ())⟩ =>
    let d := UInt16.ofNat depth
    if n == 0 then [.movi d 0]
    else if n == 64 then
      match a, b with
      | .imm c1, .imm c2 => [.movi d (evalRotl 64 mask64 (encVal c1) (encVal c2))]
      | .var i, .imm c =>
        let amt := c.toNat % 64
        let sa := slotOf depth i
        if amt == 0 then [.mov d sa]
        else [.rori d sa (UInt8.ofNat (64 - amt))]
      | _, _ => emitBinNoImm depth a b .rol
    else
      match b with
      | .imm c =>
        let amt := c.toNat % n
        if amt == 0 then emitMoveArg depth a
        else
          let (pre, sa, sc1) := materializeArg depth (depth + 1) a
          let tlo := UInt16.ofNat sc1
          pre ++ [
            .slli tlo sa (UInt8.ofNat amt),
            .srli d sa (UInt8.ofNat (n - amt)),
            .or d tlo d,
            .andi d d (widthMask n)
          ]
      | .var _ =>
        let (pre1, sa, sc1) := materializeArg depth (depth + 1) a
        let (pre2, sb, sc2) := materializeArg depth sc1 b
        let tn := UInt16.ofNat sc2
        let tamt := UInt16.ofNat (sc2 + 1)
        let trsh := UInt16.ofNat (sc2 + 2)
        let tlo := UInt16.ofNat (sc2 + 3)
        pre1 ++ pre2 ++ [
          .movi tn n.toUInt64, .uremt tamt sb tn, .sub trsh tn tamt,
          .sll tlo sa tamt, .srl d sa trsh, .or d tlo d, .andi d d (widthMask n)
        ]
  | _, ⟨.rotr .bool, (a, _, ())⟩ => emitMoveArg depth a
  | _, ⟨.rotr (.bits n), (a, b, ())⟩ =>
    let d := UInt16.ofNat depth
    if n == 0 then [.movi d 0]
    else if n == 64 then
      match a, b with
      | .imm c1, .imm c2 => [.movi d (evalRotr 64 mask64 (encVal c1) (encVal c2))]
      | .var i, .imm c =>
        let amt := c.toNat % 64
        let sa := slotOf depth i
        if amt == 0 then [.mov d sa]
        else [.rori d sa (UInt8.ofNat amt)]
      | _, _ => emitBinNoImm depth a b .ror
    else
      match b with
      | .imm c =>
        let amt := c.toNat % n
        if amt == 0 then emitMoveArg depth a
        else
          let (pre, sa, sc1) := materializeArg depth (depth + 1) a
          let tlo := UInt16.ofNat sc1
          pre ++ [
            .srli tlo sa (UInt8.ofNat amt),
            .slli d sa (UInt8.ofNat (n - amt)),
            .or d tlo d,
            .andi d d (widthMask n)
          ]
      | .var _ =>
        let (pre1, sa, sc1) := materializeArg depth (depth + 1) a
        let (pre2, sb, sc2) := materializeArg depth sc1 b
        let tn := UInt16.ofNat sc2
        let tamt := UInt16.ofNat (sc2 + 1)
        let trsh := UInt16.ofNat (sc2 + 2)
        let tlo := UInt16.ofNat (sc2 + 3)
        pre1 ++ pre2 ++ [
          .movi tn n.toUInt64, .uremt tamt sb tn, .sub trsh tn tamt,
          .srl tlo sa tamt, .sll d sa trsh, .or d tlo d, .andi d d (widthMask n)
        ]
  | _, ⟨.bswap .bool, (a, ())⟩ => emitMoveArg depth a
  | _, ⟨.bswap (.bits n), (a, ())⟩ =>
    let d := UInt16.ofNat depth
    let nb := 8 * (n / 8)
    if nb == 0 then [.movi d 0]
    else if nb == 64 then emitUnary depth a .rev8
    else emitUnary depth a (fun dst sa => .opt (.bswapw dst sa (UInt8.ofNat (64 - nb))))
  | _, ⟨.bswap _, _⟩ => [.trap]
  | _, ⟨.clz n, (a, ())⟩ =>
    let d := UInt16.ofNat depth
    if n == 0 then [.movi d 0]
    else if n == 64 then emitUnary depth a .clz
    else emitUnary depth a (fun dst sa => .opt (.clzw dst sa (UInt8.ofNat (64 - n))))
  | _, ⟨.ctz n, (a, ())⟩ =>
    let d := UInt16.ofNat depth
    if n == 0 then [.movi d 0]
    else if n == 64 then emitUnary depth a .ctz
    else emitUnary depth a (fun dst sa => .opt (.ctzw dst sa (UInt8.ofNat n)))
  | _, ⟨.popcnt n, (a, ())⟩ =>
    if n == 0 then [.movi (UInt16.ofNat depth) 0]
    else emitUnary depth a .cpop
  | _, ⟨.cmp o .bool _ _, (a, b, ())⟩ => emitCmp depth o 1 a b
  | _, ⟨.cmp o (.bits n) _ _, (a, b, ())⟩ => emitCmp depth o n a b
  | _, ⟨.select _, (c, a, b, ())⟩ => emitTern depth c a b .select
  | _, ⟨.zext m n, (a, ())⟩ =>
    let d := UInt16.ofNat depth
    if m ≤ n then emitMoveArg depth a
    else if n == 0 then [.movi d 0]
    else if n == 32 then emitUnary depth a .zextw
    else emitUnary depth a (fun dst sa => .andi dst sa (widthMask n))
  | _, ⟨.sext m n, (a, ())⟩ =>
    let d := UInt16.ofNat depth
    if !(m ≤ n) then
      if n == 0 then [.movi d 0]
      else if n == 32 then emitUnary depth a .zextw
      else emitUnary depth a (fun dst sa => .andi dst sa (widthMask n))
    else if m == 0 then [.movi d 0]
    else if m == n then emitMoveArg depth a
    else
      let (pre, sa, _) := materializeArg depth depth a
      let (ext, _) := emitSextFixed d sa m
      pre ++ ext ++ emitMaskTo d n
  | _, ⟨.trunc m n, (a, ())⟩ =>
    let d := UInt16.ofNat depth
    if !(n ≤ m) then emitMoveArg depth a
    else if n == 0 then [.movi d 0]
    else if n == m || n == 64 then emitMoveArg depth a
    else if n == 32 then emitUnary depth a .zextw
    else emitUnary depth a (fun dst sa => .andi dst sa (widthMask n))
  | _, ⟨.ofBool n, (c, ())⟩ =>
    if n == 0 then [.movi (UInt16.ofNat depth) 0]
    else emitMoveArg depth c
  | _, ⟨.addc n, (a, b, c, ())⟩ =>
    let d0 := UInt16.ofNat depth
    let d1 := UInt16.ofNat (depth + 1)
    if n == 64 then emitTern2 depth a b c .addc
    else if n == 0 then
      let (pre, sc, _) := materializeArg depth (depth + 2) c
      pre ++ [.movi d0 0, .opt (.cmpi 1 d1 sc 0 .w64)]
    else
      let (pre0, sa, sc1) := materializeArg depth (depth + 2) a
      let (pre1, sb, sc2) := materializeArg depth sc1 b
      let (pre2, sc, _) := materializeArg depth sc2 c
      pre0 ++ pre1 ++ pre2 ++ [
        .opt (.cmpi 1 d1 sc 0 .w64),
        .add d0 sa sb, .add d0 d0 d1,
        .srli d1 d0 (UInt8.ofNat n),
        .andi d0 d0 (widthMask n)
      ]
  | _, ⟨.subb n, (a, b, c, ())⟩ =>
    let d0 := UInt16.ofNat depth
    let d1 := UInt16.ofNat (depth + 1)
    if n == 64 then emitTern2 depth a b c .subb
    else if n == 0 then
      let (pre, sc, _) := materializeArg depth (depth + 2) c
      pre ++ [.movi d0 0, .opt (.cmpi 1 d1 sc 0 .w64)]
    else
      emitTern2 depth a b c .subb ++ [.andi d0 d0 (widthMask n)]
  | _, ⟨.umulw n, (a, b, ())⟩ =>
    let d0 := UInt16.ofNat depth
    let d1 := UInt16.ofNat (depth + 1)
    if n == 0 then [.movi d0 0, .movi d1 0]
    else if n == 64 then emitBin2 depth a b .umulw
    else if n == 32 then
      let (pre1, sa, sc1) := materializeArg depth (depth + 2) a
      let (pre2, sb, _) := materializeArg depth sc1 b
      pre1 ++ pre2 ++ [.mul d0 sa sb, .srli d1 d0 32, .zextw d0 d0]
    else if n < 32 then
      let (pre1, sa, sc1) := materializeArg depth (depth + 2) a
      let (pre2, sb, _) := materializeArg depth sc1 b
      pre1 ++ pre2 ++ [.mul d0 sa sb, .srli d1 d0 (UInt8.ofNat n), .andi d0 d0 (widthMask n)]
    else
      let (pre1, sa, sc1) := materializeArg depth (depth + 2) a
      let (pre2, sb, sc2) := materializeArg depth sc1 b
      let t := UInt16.ofNat sc2
      let m := widthMask n
      pre1 ++ pre2 ++ [
        .umulw d0 d1 sa sb,
        .slli d1 d1 (UInt8.ofNat (64 - n)),
        .srli t d0 (UInt8.ofNat n),
        .or d1 d1 t,
        .andi d1 d1 m,
        .andi d0 d0 m
      ]
  | _, ⟨.smulw n, (a, b, ())⟩ =>
    let d0 := UInt16.ofNat depth
    let d1 := UInt16.ofNat (depth + 1)
    if n == 0 then [.movi d0 0, .movi d1 0]
    else
      let (pre1, sa0, sc1) := materializeArg depth (depth + 2) a
      let (pre2, sb0, sc2) := materializeArg depth sc1 b
      let tsa := UInt16.ofNat sc2
      let tsb := UInt16.ofNat (sc2 + 1)
      let tm := UInt16.ofNat (sc2 + 2)
      let (pA, sa) := emitSextFixed tsa sa0 n
      let (pB, sb) := emitSextFixed tsb sb0 n
      let core : List RB64.Instr := [
        .umulw d0 d1 sa sb,
        .srai tm sa 63, .and tm sb tm, .sub d1 d1 tm,
        .srai tm sb 63, .and tm sa tm, .sub d1 d1 tm
      ]
      let tail : List RB64.Instr :=
        if n == 64 then []
        else
          let m := widthMask n
          [ .slli d1 d1 (UInt8.ofNat (64 - n))
          , .srli tm d0 (UInt8.ofNat n)
          , .or d1 d1 tm
          , .andi d1 d1 m
          , .andi d0 d0 m ]
      pre1 ++ pre2 ++ pA ++ pB ++ core ++ tail
  | _, ⟨.udiv n, (a, b, ())⟩ =>
    if n == 0 then [.trap] else emitBinNoImm depth a b .udivt
  | _, ⟨.urem n, (a, b, ())⟩ =>
    if n == 0 then [.trap] else emitBinNoImm depth a b .uremt
  | _, ⟨.sdiv n, (a, b, ())⟩ =>
    if n == 0 then [.trap] else emitSignedDiv depth n a b .sdivt
  | _, ⟨.srem n, (a, b, ())⟩ =>
    if n == 0 then [.trap] else emitSignedDiv depth n a b .sremt
  | _, ⟨.udiv0 n, (a, b, ())⟩ =>
    if n == 0 then [.movi (UInt16.ofNat depth) 0] else emitBinNoImm depth a b .udivz
  | _, ⟨.sdiv0 n, (a, b, ())⟩ =>
    if n == 0 then [.movi (UInt16.ofNat depth) 0] else emitSignedDiv depth n a b .sdivz
  | _, ⟨.bitcast _ _ _, (a, ())⟩ => emitMoveArg depth a
  | _, ⟨.prefetch _, _⟩ => []
  | _, _ => [.trap]

/-- Number of instructions emitted by `emitOp depth op` (independent of `depth`). -/
def sizeOp {ts : List Ty} (op : Op K ts) : Nat :=
  (emitOp 0 op).length

/-- Pure `Nat` upper bound on all slots touched by `emitOp depth op`.
Checked `< 65536` prior to any `UInt16.ofNat` call in `compileModule`. -/
def opReqSlots (depth : Nat) : {ts : List Ty} → Op K ts → Nat
  | _, ⟨.prefetch _, _⟩ => depth
  | _, ⟨.select _, _⟩ => depth + 3
  | _, ⟨.addc n, _⟩ => if n == 64 then depth + 3 else depth + 5
  | _, ⟨.subb _, _⟩ => depth + 3
  | _, ⟨.umulw n, _⟩ => if n == 0 || n == 64 then depth + 2 else depth + 5
  | _, ⟨.smulw n, _⟩ => if n == 0 then depth + 2 else depth + 7
  | _, ⟨.shl (.bits n), _⟩ | _, ⟨.lshr (.bits n), _⟩ | _, ⟨.ashr (.bits n), _⟩ =>
    if n == 0 || n == 32 || n == 64 then depth + 1 else depth + 3
  | _, ⟨.rotl (.bits n), _⟩ | _, ⟨.rotr (.bits n), _⟩ =>
    if n == 0 then depth + 1 else if n == 64 then depth + 2 else depth + 6
  | _, ⟨.sdiv n, _⟩ | _, ⟨.srem n, _⟩ | _, ⟨.sdiv0 n, _⟩ =>
    if n == 0 || (widthOfNat? n).isSome then depth + 2 else depth + 5
  | _, ⟨.mul _, _⟩ | _, ⟨.udiv _, _⟩ | _, ⟨.urem _, _⟩
  | _, ⟨.udiv0 _, _⟩ | _, ⟨.cmp _ _ _ _, _⟩ =>
    depth + 2
  | _, _ => depth + 1

/-- Lower `TFlat.load t a` at `depth`.
Note: `.bool` lowers to `.lbu` (not cold `ldBool`). This is sound for forward simulation because
source `LeanQbe.T.loadVal .bool` traps whenever the byte in memory is `≥ 2`. -/
def emitLoad (depth : Nat) (t : Ty) (a : Arg K i64) : List RB64.Instr :=
  let d := UInt16.ofNat depth
  let (pre, sa, _) := materializeArg depth depth a
  let body : List RB64.Instr := match t with
    | .bool => [.lbu d sa 0]
    | .bits n =>
      let tail : List RB64.Instr :=
        if n == 8 || n == 16 || n == 32 || n == 64 then []
        else [.andi d d (widthMask n)]
      match (n + 7) / 8 with
      | 1 => .lbu d sa 0 :: tail
      | 2 => .lhu d sa 0 :: tail
      | 4 => .lwu d sa 0 :: tail
      | 8 => .ld d sa 0 :: tail
      | _ => [.trap]
    | _ => [.trap]
  pre ++ body

/-- Number of instructions emitted by `emitLoad depth t a`. -/
def sizeLoad (t : Ty) (a : Arg K i64) : Nat :=
  (emitLoad 0 t a).length

/-- Lower `TFlat.store v a` at `depth`. -/
def emitStore (depth : Nat) {t : Ty} (v : Arg K t) (a : Arg K i64) : List RB64.Instr :=
  let (pre1, sv, sc1) := materializeArg depth depth v
  let (pre2, sa, _) := materializeArg depth sc1 a
  let ins : RB64.Instr := match t with
    | .bool => .sb sv sa 0
    | .bits n =>
      match (n + 7) / 8 with
      | 1 => .sb sv sa 0
      | 2 => .sh sv sa 0
      | 4 => .sw sv sa 0
      | 8 => .sd sv sa 0
      | _ => .trap
    | _ => .trap
  pre1 ++ pre2 ++ [ins]

/-- Number of instructions emitted by `emitStore depth v a`. -/
def sizeStore {t : Ty} (v : Arg K t) (a : Arg K i64) : Nat :=
  (emitStore 0 v a).length

/-- Lower `TFlat.ret vs` at `depth`. -/
def emitRet (depth : Nat) : {rs : List Ty} → Tup (Arg K) rs → List RB64.Instr
  | [], () => [.bret 0]
  | [_], (.var i, ()) => [.bret (slotOf depth i)]
  | _ :: _, vs => emitArgsTo depth depth vs ++ [.bret (UInt16.ofNat depth)]

end LeanQbe.T.FastInterp.QbeToRB64
