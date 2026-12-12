/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Rega
public import LeanQbe.T.TargetStack

/-!
# Stack-Argument Lowering Pass (`LeanQbe.T.RegaStack`)

Strictly additive (`0` diff on `LeanQbe/Claims/*`, `CoreHub`) register/stack-slot lowering pass
extending `LeanQbe.T.Rega` to native `>6`-arg (x86-64 SysV) / `>8`-arg (AArch64 AAPCS64)
stack-passed arguments:

* Unified static-SP frame geometry:
  - Outgoing stack args sit at physical slots `[0 .. h.outSlots)` (`[sp' + 8*j]`).
  - Local spill slots sit at physical slots `[h.outSlots .. h.outSlots + h.nslots)`.
  - `stackalloc` slab sits at `[8 * h.slabBaseSlot .. 8 * h.frameLocalSlots)` (16B-aligned).
  - Incoming stack arg `j` (`0 ≤ j < k_in`) sits at caller slot `inArgSlot j = (F + raBytes)/8 + j`
    and is unpacked on entry via `slotLd tmp (inArgSlot j); slotSt (h.outSlots + j) tmp`.
* `isZeroLeafStack` strictly requires `h.outSlots == 0 && k_in == 0`.
* `.call` and `.callTable` support arbitrary outgoing stack arguments (`k_out ≤ h.outSlots`) via
  `RegaShuffle.shuffle` on `h.toLocalHints`.
* `.exit` tail-calls remain restricted to `k_exit = 0` (`assignArgs`).
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T
namespace Rega

/-! ## 1. Stack-Argument Frame Helpers -/

/-- Zero-frame leaf predicate extended to require `h.outSlots == 0 && k_in == 0`, guaranteeing
`spOk sp'` whenever incoming or outgoing stack argument slots are accessed. -/
def isZeroLeafStack (I : Isa) (h : I.Hints) (E : Ext) (tables : List CallTable := [])
    (k_in : Nat := 0) : Bool :=
  isZeroLeaf I h E tables && Nat.beq h.outSlots 0 && Nat.beq k_in 0

/-- Effective frame byte size for stack-argument-capable lowering (`0` iff `isZeroLeafStack`). -/
def effFrameStack (I : Isa) (h : I.Hints) (E : Ext) (tables : List CallTable := [])
    (k_in : Nat := 0) : Nat :=
  if isZeroLeafStack I h E tables k_in then 0 else I.frame.frameSize h.totalSlots

/-- Function entry prologue + callee-saved register save under `isZeroLeafStack`. -/
def fnPrologueSaveStack (I : Isa) (h : I.Hints) (E : Ext) (tables : List CallTable := [])
    (k_in : Nat := 0) : List I.Directive :=
  if isZeroLeafStack I h E tables k_in then []
  else match I.frame.enterFn?, I.frame.leaveFn? with
    | some pro, some _ => (pro h.frameLocalSlots h.saved).1
    | _, _ => (I.frame.prologue h.totalSlots).1 ++ saveCs I h.frameLocalSlots h.saved

/-- Function exit callee-saved register restore + epilogue under `isZeroLeafStack`. -/
def fnRestoreEpilogueStack (I : Isa) (h : I.Hints) (E : Ext) (tables : List CallTable := [])
    (k_in : Nat := 0) : List I.Directive :=
  if isZeroLeafStack I h E tables k_in then []
  else match I.frame.enterFn?, I.frame.leaveFn? with
    | some _, some epi => (epi h.frameLocalSlots h.saved).1
    | _, _ => restoreCs I h.frameLocalSlots h.saved ++ (I.frame.epilogue h.totalSlots).1

/-! ## 2. Incoming Stack-Arg Entry Unpack & ABI Binding -/

/-- Emit `[slotLd tmp (inArgSlot j), slotSt (outSlots + j) tmp]` for `j = idx .. idx + count - 1`.
Emits `[]` when `count = 0`. -/
def loadInStackArgsGo (I : Isa) (h : I.Hints) (tmp : I.Reg) : Nat → Nat → List I.Directive
  | _, 0 => []
  | j, count + 1 =>
    I.frame.slotLd tmp (I.inArgSlot h j) ++ I.frame.slotSt (h.outSlots + j) tmp ++
      loadInStackArgsGo I h tmp (j + 1) count

/-- Unpack `k_in` incoming stack arguments from caller slots `[inArgSlot 0 .. inArgSlot (k_in-1)]`
into local spill slots `[h.outSlots .. h.outSlots + k_in)` via non-arg non-scratch register `tmp`.
-/
def loadInStackArgs (I : Isa) (h : I.Hints) (tmp : I.Reg) (k_in : Nat) : List I.Directive :=
  loadInStackArgsGo I h tmp 0 k_in

/-- Bind incoming `AbiLoc` parameters into `SymState`: `.gpr r` -> `.gprZ r`, `.vec v` -> `.vec v`,
and `.stack j` -> local spill slot `outSlots + j` as non-zero-extended `.gpr [.var nv]`. -/
def bindAbiParamsStack (I : Isa) (outSlots nslots : Nat) :
    {ts : List Ty} → Tup (AbiLoc I.Reg I.VReg) ts → Nat → SymState I → Option (SymState I)
  | [], (), _, st => some st
  | t :: _, (.gpr r, locs), nv, st =>
    if isGprTy I t then
      let zExt := if tyEq t (.bits 32) then r :: killZeroExt [r] st.zeroExt32 else st.zeroExt32
      bindAbiParamsStack I outSlots nslots locs (nv + 1)
        { st with regs := (.var nv, .gprZ r) :: st.regs, zeroExt32 := zExt }
    else none
  | t :: _, (.vec v, locs), nv, st => (vecWidth? I t).bind fun w =>
    bindAbiParamsStack I outSlots nslots locs (nv + 1)
      { st with regs := (.var nv, .vec v) :: st.regs, vecWidths := st.vecWidths.insert nv w }
  | t :: _, (.stack j, locs), nv, st =>
    if isGprTy I t && Nat.blt j nslots then
      bindAbiParamsStack I outSlots nslots locs (nv + 1)
        { st with slots := st.slots.insert (outSlots + j) (.gpr [.var nv]) }
    else none

/-! ## 3. Outgoing Call / CallTable ABI Targets & Post-Call State -/

/-- Build `RegaShuffle` targets for `(args, locs)`: `.gpr r` -> `.gpr r`, `.vec v` -> `.vec v`,
`.stack j` -> physical outgoing slot `.slot j .w64`. -/
def abiTargetsStack (I : Isa) :
    {ts : List Ty} → Tup (Arg VNat) ts → Tup (AbiLoc I.Reg I.VReg) ts →
    Option (List (SymArg × I.Loc))
  | [], (), () => some []
  | t :: _, (a, args), (l, ls) =>
    (toSymArg I t a).bind fun sa =>
      (abiTargetsStack I args ls).map fun rest =>
        let loc : I.Loc := match l with
          | .gpr r => .gpr r
          | .vec v => .vec v
          | .stack j => .slot j .w64
        (sa, loc) :: rest

/-- `abiSkips` lifted to `AbiLoc`: `.vec` and `.stack` arguments require no `canonAbi` (upper bits
of `< 8`-byte stack args are unspecified per SysV §3.2.3 & AAPCS64 §6.8.2). -/
def abiSkipsStack (I : Isa) (R : List (SymArg × RegLoc I.Reg I.VReg I.Cond))
    (z32 : List I.Reg) : {ts : List Ty} → Tup (Arg VNat) ts → Tup (AbiLoc I.Reg I.VReg) ts →
    List Bool
  | [], (), () => []
  | t :: _, (a, args), (.gpr r, ls) =>
    let skip := match toSymArg I t a with
      | some sa => abiHeld I R z32 t r sa | none => false
    skip :: abiSkipsStack I R z32 args ls
  | _ :: _, (_, args), (.vec _, ls) | _ :: _, (_, args), (.stack _, ls) =>
    true :: abiSkipsStack I R z32 args ls

/-- Emit `I.frame.canonAbi t r` for every unskipped `.gpr r` location in `AbiLoc` tuple. -/
def canonAbiCodeStack (I : Isa) :
    {ts : List Ty} → Tup (AbiLoc I.Reg I.VReg) ts → List Bool → List I.Directive
  | [], (), _ => []
  | t :: _, (.gpr r, ls), skips =>
    (if skips.headD false then [] else (I.frame.canonAbi t r).1) ++
      canonAbiCodeStack I ls skips.tail
  | _ :: _, (.vec _, ls), skips | _ :: _, (.stack _, ls), skips =>
    canonAbiCodeStack I ls skips.tail

/-- Post-call symbolic state clearing caller-saved registers AND clobbered outgoing stack argument
slots `[0 .. k_out)` (`clearSlotRange 0 k_out`, `subZext := .empty`). -/
def afterCallStateStack (I : Isa) (saved : List I.Reg) (k_out : Nat)
    (st : SymState I) : SymState I :=
  let st0 := afterCallState I saved st
  if k_out == 0 then st0
  else { st0 with slots := clearSlotRange 0 k_out st0.slots, subZext := .empty }

/-- Tail lowering for `.ret` and `k_exit = 0` `.exit` under `isZeroLeafStack`. -/
def lowerTailStack {ts : List Ty} (I : Isa) (h : I.Hints) (E : Ext) (st1 : SymState I)
    (mc tail : List I.Directive)
    (args : Tup (Arg VNat) ts) (locs : Tup (AbiReg I.Reg I.VReg) ts) (nv nl ip : Nat)
    (tables : List CallTable := []) (usesYmm : Bool := false) (k_in : Nat := 0) : Res I :=
  let h' := h.toLocalHints
  match abiTargets I args locs with
  | none => .error "tail: imm"
  | some tgts => match shuffle I h'.nslots h'.saved st1 tgts (h'.deadFlags.getD ip false) with
    | none => .error "tail: shuffle"
    | some (sc, st') =>
      .ok (mc ++ sc ++ canonAbiCode I locs (abiSkips I st'.regs st'.zeroExt32 args locs) ++
        I.frame.epilogueVzero (usesYmm && abiVecs128Ok ts) ++
        fnRestoreEpilogueStack I h E tables k_in ++ tail, nv, nl, ip + 1)

/-! ## 4. Stack-Argument-Aware Expression & Function Lowering -/

mutual
/-- Stack-argument-aware `lowerExpr`: operates over local slot space `h' := h.toLocalHints`
(`[0 .. h.outSlots)` outgoing call args, `[h.outSlots .. h.outSlots + h.nslots)` spill slots,
`[8 * h.slabBaseSlot ..)` stackalloc slab), supporting full `.call` / `.callTable` stack arguments
and `k_exit = 0` `.exit`. -/
def lowerExprStack (I : Isa) (h : I.Hints) (E : Ext) (fn : Sym) {rs : List Ty}
    (expr : Expr VNat LNat rs) (nv nl ip : Nat) (st : SymState I) (ft : Option Nat)
    (fwd : Trie Nat := .empty) (fwdTgts : Trie Bool := .empty)
    (tables : List CallTable := []) (usesYmm : Bool := false) (spCur : Nat := 0)
    (k_in : Nat := 0) : Res I :=
  let h' := h.toLocalHints
  match expr with
  | .let_ (ts := ts) op k =>
    match stepPre I h' ip st with
    | none => .error "let: pre"
    | some (mc, st1) =>
      let k' := k (Tup.levels ts nv)
      let df := deferJnzNext I h' fn nv nl ip st1 op k' || deferLeaNext I h' nv ip st1 op k' ||
        deferExtraNext I h' fn nv nl ip st1 op k'
      match lowerOp I h' nv ip st1 op df (h'.mulHiIps.getD ip false) with
      | none => .error "let: op"
      | some (c, st2) =>
        prepend (mc ++ c)
          (lowerExprStack I h E fn k' (nv + ts.length) nl (ip + 1) st2 ft fwd fwdTgts tables
            usesYmm spCur k_in)
  | .roAddr sym k =>
    match stepPre I h' ip st with
    | none => .error "roAddr: pre"
    | some (mc, st1) =>
      match lowerRoAddr I h' nv st1 sym with
      | none => .error "roAddr: target/dst"
      | some (c, st2) =>
        prepend (mc ++ c)
          (lowerExprStack I h E fn (k nv) (nv + 1) nl (ip + 1) st2 ft fwd fwdTgts tables
            usesYmm spCur k_in)
  | .fnAddr _ _ => .error "fnAddr: unsupported"
  | .callInd _ _ _ => .error "callInd: unsupported"
  | .load t a k =>
    match stepPre I h' ip st with
    | none => .error "load: pre"
    | some (mc, st1) =>
      match lowerLoad I h' nv ip st1 t a (loadSextNext I h' nv ip st1 t a (k nv)) with
      | none => .error "load: dst/addr"
      | some (c, st2) =>
        prepend (mc ++ c)
          (lowerExprStack I h E fn (k nv) (nv + 1) nl (ip + 1) st2 ft fwd fwdTgts tables
            usesYmm spCur k_in)
  | .store (t := t) v a k =>
    match stepPre I h' ip st with
    | none => .error "store: pre"
    | some (mc, st1) => match lowerStore I st1 (h'.variant.getD ip .default) t v a with
      | none => .error "store: op/addr"
      | some (c, st2) =>
        prepend (mc ++ c)
          (lowerExprStack I h E fn k nv nl (ip + 1) st2 ft fwd fwdTgts tables usesYmm spCur k_in)
  | .call f (as := as) (bs := bs) args k _ =>
    match stepPre I h' ip st with
    | none => .error "call: pre"
    | some (mc, st1) =>
      let kOut := I.stackArgCount as
      if !(calleeAllowed E f as bs && Nat.ble kOut h.outSlots) then .error "call: callee/outSlots"
      else match I.assignArgsStack as, I.assignRets bs with
        | some argLocs, some retLocs => match abiTargetsStack I args argLocs with
          | none => .error "call: imm"
          | some tgts =>
            match shuffle I h'.nslots h'.saved st1 tgts (h'.deadFlags.getD ip false) with
            | none => .error "call: shuffle"
            | some (sc, st2) =>
              match bindAbiParams I retLocs nv (afterCallStateStack I h.saved kOut st2) with
              | none => .error "call: ret bind"
              | some st4 =>
                prepend (mc ++ sc ++
                    canonAbiCodeStack I argLocs
                      (abiSkipsStack I st2.regs st2.zeroExt32 args argLocs) ++
                    I.frame.preCallVzero (usesYmm && abiVecs128Ok as) ++
                    I.frame.call f)
                  (lowerExprStack I h E fn (k (Tup.levels bs nv)) (nv + bs.length) nl (ip + 1) st4
                    ft fwd fwdTgts tables usesYmm spCur k_in)
        | _, _ => .error "call: abi"
  | .callTable tbl (as := as) (bs := bs) idx args k =>
    match stepPre I h' ip st with
    | none => .error "callTable: pre"
    | some (mc, st1) =>
      match I.frame.callIdxReg? with
      | none => .error "callTable: target"
      | some idxReg =>
        let kOut := I.stackArgCount as
        if !(I.isLegalTy i32 && tables.any (CallTable.beq tbl) &&
            tbl.targets.all (fun f => calleeAllowed E f as bs) &&
            Nat.ble kOut h.outSlots) then
          .error "callTable: table/outSlots"
        else match I.assignArgsStack as, I.assignRets bs, toSymArg I i32 idx with
          | some argLocs, some retLocs, some idxSa => match abiTargetsStack I args argLocs with
            | none => .error "callTable: imm"
            | some tgts =>
              match shuffle I h'.nslots h'.saved st1 ((idxSa, .gpr idxReg) :: tgts)
                  (h'.deadFlags.getD ip false) with
              | none => .error "callTable: shuffle"
              | some (sc, st2) =>
                match bindAbiParams I retLocs nv (afterCallStateStack I h.saved kOut st2) with
                | none => .error "callTable: ret bind"
                | some st4 =>
                  let idxCanon :=
                    if abiHeld I st2.regs st2.zeroExt32 i32 idxReg idxSa then []
                    else (I.frame.canonAbi i32 idxReg).1
                  prepend (mc ++ sc ++
                      canonAbiCodeStack I argLocs
                        (abiSkipsStack I st2.regs st2.zeroExt32 args argLocs) ++
                      idxCanon ++ I.frame.preCallVzero (usesYmm && abiVecs128Ok as) ++
                      I.frame.callTable tbl.name idxReg)
                    (lowerExprStack I h E fn (k (Tup.levels bs nv)) (nv + bs.length) nl (ip + 1)
                      st4 ft fwd fwdTgts tables usesYmm spCur k_in)
          | _, _, _ => .error "callTable: abi"
  | .stackalloc size align (ts := ts) body k =>
    match stepPre I h' ip st with
    | none => .error "stackalloc: pre"
    | some (mc, st1) =>
      match I.frame.spOff? with
      | none => .error "stackalloc: target"
      | some spOffFn =>
        if !(E.hasStackAlloc && checkStackAllocOk size align && I.isLegalTy i64) then
          .error "stackalloc: ok"
        else
          let relOff := stackAlignUp spCur align
          let spNext := relOff + size
          if !Nat.ble spNext h'.allocBytes then .error "stackalloc: bounds"
          else match h'.dest.find? nv with
            | some (.gpr rd) =>
              if !(isAllocGpr I h'.saved rd && !(I.frame.scratch.contains rd) &&
                  rd != I.frame.sp) then .error "stackalloc: dst"
              else
                let exitLbl := nl
                match h'.entry.find? exitLbl with
                | none => .error "stackalloc: entry"
                | some en =>
                  if !entryScopeOk nv en then .error "stackalloc: scope"
                  else
                    let stBody : SymState I :=
                      { st1 with
                        regs := (.var nv, .gpr rd) ::
                          killRegs I (rd :: I.frame.scratch) [] FlagMask.none st1.regs
                        memDefs := .empty
                        zeroExt32 := killZeroExt (rd :: I.frame.scratch) st1.zeroExt32
                        flags := none, scrConsts := [], scrAddr := none }
                    match lowerExprStack I h E fn (body nv exitLbl) (nv + 1) (nl + 1) (ip + 1)
                        stBody (some exitLbl) .empty .empty tables usesYmm spNext k_in with
                    | .error err => .error err
                    | .ok (cb, nv1, nl1, ip1) =>
                      match buildEntryBaseZ I h'.nslots st1.vecWidths en.live en.liveZ
                          { regs := [], slots := .empty, defs := st1.defs,
                            vecWidths := st1.vecWidths } with
                      | none => .error "stackalloc: live"
                      | some baseSt =>
                        match bindBlockParamsZ I h'.nslots ts en.ploc en.plocZ nv1 baseSt with
                        | none => .error "stackalloc: plocs"
                        | some initSt =>
                          let ptrOff :=
                            if h'.allocBytes == 0 then 0 else 8 * h'.slabBaseSlot + relOff
                          prepend (mc ++ spOffFn rd ptrOff ++ cb ++
                              [I.frame.label (lname fn exitLbl)])
                            (lowerExprStack I h E fn (k (Tup.levels ts nv1)) (nv1 + ts.length)
                              nl1 ip1 initSt ft fwd fwdTgts tables usesYmm spCur k_in)
            | _ => .error "stackalloc: dst"
  | .jnz (.imm b) t e =>
    match stepPre I h' ip st with
    | none => .error "jnz: pre"
    | some (mc, st1) =>
      prepend mc (if b then
        lowerExprStack I h E fn t nv nl (ip + 1) st1 ft fwd fwdTgts tables usesYmm spCur k_in
      else
        lowerExprStack I h E fn e nv nl (ip + 1) st1 ft fwd fwdTgts tables usesYmm spCur k_in)
  | .jnz (.var cx) t e =>
    match stepPre I h' ip st with
    | none => .error "jnz: pre"
    | some (mc, st1) => match findJnzCond I h'.nslots st1 cx with
      | none => .error "jnz: cond"
      | some cond =>
        match jnzSetup I h' fn nl (jnzIpT nv nl ip t e) (ip + 1) st1 t e ft cond fwd with
        | none => .error "jnz: setup"
        | some (inv, tgt?, br, stBr) =>
          let ftT := match tgt? with | some j => some (tgtLab fwd j) | none => ft
          let ftF := match tgt? with | some _ => ft | none => none
          match lowerExprStack I h E fn e nv (nl + 1) (ip + 1) stBr
              (if inv then ftT else ftF) fwd fwdTgts tables usesYmm spCur k_in with
          | .error err => .error err
          | .ok (ce, nv1, nl1, ip1) =>
            match lowerExprStack I h E fn t nv1 nl1 ip1 stBr
                (if inv then ftF else ftT) fwd fwdTgts tables usesYmm spCur k_in with
            | .error err => .error err
            | .ok (ct, nv2, nl2, ip2) =>
              prepend mc (if inv then finishJnzBranch I fn nl tgt? e br ct ce nv2 nl2 ip2
                          else finishJnzBranch I fn nl tgt? t br ce ct nv2 nl2 ip2)
  | .jump j args =>
    match stepPre I h' ip st, h'.entry.find? j with
    | some (mc, st1), some en => match jumpTargets I args en.ploc with
      | none => .error "jump: arity"
      | some argTgts =>
        let tgts := en.live ++ argTgts
        if !(tgts.all fun (_, loc) => jumpLocOk I h'.nslots loc) then .error "jump: loc"
        else match shuffle I h'.nslots h'.saved st1 tgts (h'.deadFlags.getD ip false) with
          | none => .error "jump: shuffle"
          | some (sc, st2) =>
            if !entryZOk I st2 en argTgts then .error "jump: zext"
            else
              let jt := tgtLab fwd j
              .ok (mc ++ sc ++ (if ft == some jt then [] else I.gpr.jmp (lname fn jt)),
                   nv, nl, ip + 1)
    | _, _ => .error "jump: pre/entry"
  | .ret vs =>
    match stepPre I h' ip st, I.assignRets rs with
    | some (mc, st1), some retLocs =>
      lowerTailStack I h E st1 mc I.frame.ret vs retLocs nv nl ip tables usesYmm k_in
    | _, _ => .error "ret: pre/abi"
  | .exit f (as := as) args =>
    match stepPre I h' ip st, I.assignArgs as with
    | some (mc, st1), some argLocs =>
      if !E.exits.contains f then .error "exit: target"
      else lowerTailStack I h E st1 mc (I.frame.exitJmp f) args argLocs nv nl ip tables usesYmm k_in
    | _, _ => .error "exit: pre/abi"
  | .hlt => .ok ([], nv, nl, ip + 1)
  | .group (sig := sig) bodies k =>
    let ls := Tup.levels sig nl
    let (fwd', tgts') := findGroupFwds I h' st (bodies ls) (k ls) nv nl ip fwd fwdTgts
    let ftK := firstNonFwd fwd' (bodies ls) nl ft
    match lowerExprStack I h E fn (k ls) nv (nl + sig.length) ip st ftK fwd' tgts' tables
        usesYmm spCur k_in with
    | .error err => .error err
    | .ok (ck, nv1, nl1, ip1) =>
      prepend ck (lowerBlocksStack I h E fn (bodies ls) nl nv1 nl1 ip1 st.defs st.vecWidths ft
        fwd' tgts' tables usesYmm spCur k_in)
termination_by structural expr

/-- Block-list companion of `lowerExprStack`. -/
def lowerBlocksStack (I : Isa) (h : I.Hints) (E : Ext) (fn : Sym) {rs : List Ty}
    {sig : List (List Ty)} (bs : Blocks VNat LNat rs sig)
    (lid nv nl ip : Nat) (defs : Trie DefFact) (vw : Trie SlotWidth) (ft : Option Nat)
    (fwd : Trie Nat := .empty) (fwdTgts : Trie Bool := .empty)
    (tables : List CallTable := []) (usesYmm : Bool := false) (spCur : Nat := 0)
    (k_in : Nat := 0) : Res I :=
  let h' := h.toLocalHints
  match bs with
  | .nil => .ok ([], nv, nl, ip)
  | .cons (ts := ts) b bs =>
    match fwd.find? lid with
    | some fwdTgt =>
      match blockTrampoline? I h' defs vw lid nv ip b with
      | some j' =>
        if !(Nat.beq (tgtLab fwd j') fwdTgt && (fwd.find? fwdTgt).isNone) then .error "block: fwd"
        else lowerBlocksStack I h E fn bs (lid + 1) (nv + ts.length) nl (ip + 1) defs vw ft fwd
          fwdTgts tables usesYmm spCur k_in
      | none => .error "block: fwd"
    | none =>
      match h'.entry.find? lid with
      | none => .error "block: entry"
      | some en =>
        if !entryScopeOk nv en then .error "block: scope"
        else match buildEntryBaseZ I h'.nslots vw en.live en.liveZ
            { regs := [], slots := .empty, defs := defs, vecWidths := vw } with
          | none => .error "block: live"
          | some baseSt => match bindBlockParamsZ I h'.nslots ts en.ploc en.plocZ nv baseSt with
            | none => .error "block: plocs"
            | some initSt =>
              let ftB := firstNonFwd fwd bs (lid + 1) ft
              match lowerExprStack I h E fn (b (Tup.levels ts nv)) (nv + ts.length) nl ip initSt
                  ftB fwd fwdTgts tables usesYmm spCur k_in with
              | .error err => .error err
              | .ok (cb, nv1, nl1, ip1) =>
                prepend (I.frame.label (lname fn lid) :: cb)
                  (lowerBlocksStack I h E fn bs (lid + 1) nv1 nl1 ip1 defs vw ft fwd fwdTgts
                    tables usesYmm spCur k_in)
termination_by structural bs
end

/-- Stack-argument-capable function lowering (`lowerFnStack`).
When `k_in = I.stackArgCount f.as = 0`, emits no stack-arg unpack sequence (`[]`).
When `k_in > 0`, requires `I.frame.callIdxReg? = some tmp` and `k_in ≤ h.nslots`, unpacking
incoming stack args `[sp0 + raBytes + 8*j]` into local spill slots `[h.outSlots .. h.outSlots+k_in)`
right after `fnPrologueSaveStack`. -/
def lowerFnStack (I : Isa) (h : I.Hints) (E : Ext) (f : Fn) (tables : List CallTable := []) :
    Except String (List I.Directive) :=
  let k_in := I.stackArgCount f.as
  if !(listNodup h.saved && h.saved.all (I.frame.calleeSaved.contains ·)) then .error "fn: saved"
  else match I.assignArgsStack f.as, I.assignRets f.rs with
    | some argLocs, some _ =>
      let unpackRes : Except String (List I.Directive) :=
        if k_in == 0 then .ok []
        else if !Nat.ble k_in h.nslots then .error "fn: stack arg slots"
        else match I.frame.callIdxReg? with
          | none => .error "fn: stack arg tmp"
          | some tmp => .ok (loadInStackArgs I h tmp k_in)
      match unpackRes with
      | .error e => .error e
      | .ok unpackCode =>
        match bindAbiParamsStack I h.outSlots h.nslots argLocs 0
            { regs := [], slots := .empty, defs := .empty, vecWidths := .empty } with
        | none => .error "fn: abi bind"
        | some st0 =>
          match lowerExprStack I h E f.name (f.body VNat LNat (Tup.levels f.as 0))
              f.as.length 0 0 st0 none .empty .empty tables (fnUsesYmm h.toLocalHints f) 0 k_in with
          | .ok (c, _, _, _) =>
            .ok (I.frame.label f.name ::
              (fnPrologueSaveStack I h E tables k_in ++ unpackCode ++ c))
          | .error e => .error e
    | _, _ => .error "fn: abi"

end Rega
end LeanQbe.T
