/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.RB64.BlockOptSym

/-!
# Unified Symbolic Block Translation Validator (`LeanQbe.T.FastInterp.RB64.BlockOptCheck`)

M1-clean, A7-clean (`0` `FastInterp.Instr`/`CallBank` imports, `0` proof imports) symbolic block
translation validator `checkBlockOpt` / `checkFnOpt` / `checkProgOpt` for the L3 unified mid-tier
optimizer (`FuseCore ≫ CleanJmp ≫ FuseAmode`, incl. `FUSEAMODE-TRUNC-ST4` zero-opcode peepholes):

* Steps straight-line instructions via strict 2-level 4-family dispatch (`stepSymCore`,
  `stepSymOpt`, `stepSymAmode`, `stepSymBranch`), recording non-fusable ops as O(1) events.
* Validates arbitrary untrusted `RB64.Prog → RB64.Prog` transforms in ONE pass given untrusted
  per-function `(sync, liveBits)` certificates; soundness relies strictly on `checkProgOpt = true`.
-/

set_option autoImplicit false

namespace LeanQbe.T.FastInterp.RB64

open LeanQbe.T.FastInterp

@[expose] public section

/-! ## 4. Straight-Line Symbolic Evaluator (Strict 2-Level 4-Family Dispatch) -/

/-- Symbolic state accumulated while scanning one straight-line block. -/
structure SymState where
  env : Array SymVal
  events : Array SymEvent
  numLoads : Nat
  numDivs : Nat
  numPures : Nat

/-- Initial identity symbolic state for a function with `ns` slots. -/
def SymState.init (ns : Nat) : SymState :=
  { env := Array.ofFn (n := ns) fun i => .slot (UInt16.ofNat i.1)
    events := #[]
    numLoads := 0
    numDivs := 0
    numPures := 0 }

/-- Read slot `r` from symbolic state `st`. -/
@[inline] def SymState.get (st : SymState) (r : Slot) : SymVal :=
  st.env.getD r.toNat (.imm 0)

/-- Write slot `d` in symbolic state `st`. -/
@[inline] def SymState.set1 (st : SymState) (d : Slot) (v : SymVal) : SymState :=
  { st with env := st.env.setIfInBounds d.toNat v }

/-- Append a memory load event and bind destination `d` to its fresh `loadRes` handle. -/
@[inline] def SymState.doLoad (st : SymState) (bytes : Nat) (d : Slot) (addr : SymVal) : SymState :=
  let id := st.numLoads
  { st with
    env := st.env.setIfInBounds d.toNat (.loadRes id bytes)
    events := st.events.push (.load bytes addr)
    numLoads := id + 1 }

/-- Append a width-normalized memory store event. -/
@[inline] def SymState.doStore (st : SymState) (bytes : Nat) (addr val : SymVal) : SymState :=
  { st with events := st.events.push (.store bytes addr (storeValNorm bytes val)) }

/-- Append a trapping division/remainder event and bind destination `d` to its `divRes` handle. -/
@[inline] def SymState.doDiv (st : SymState) (kind : DivKind) (d : Slot)
    (a b : SymVal) : SymState :=
  let id := st.numDivs
  { st with
    env := st.env.setIfInBounds d.toNat (.divRes id)
    events := st.events.push (.div kind a b)
    numDivs := id + 1 }

/-- Append a 1-result non-fusable pure event with guaranteed byte-width bound `bytes` (`1|2|4|8`)
and bind `d` to its O(1) `.pureRes id bytes` handle. -/
@[inline] def SymState.doPure1W (st : SymState) (bytes : Nat) (d : Slot) (ev : SymEvent) :
    SymState :=
  let id := st.numPures
  { st with
    env := st.env.setIfInBounds d.toNat (.pureRes id bytes)
    events := st.events.push ev
    numPures := id + 1 }

/-- Append a 1-result 64-bit non-fusable pure event and bind `d` to `.pureRes id 8`. -/
@[inline] def SymState.doPure1 (st : SymState) (d : Slot) (ev : SymEvent) : SymState :=
  st.doPure1W 8 d ev

/-- Append a 2-result pure event and bind `(d0, d1)` sequentially (`d1` wins if `d0 == d1`). -/
@[inline] def SymState.doPure2 (st : SymState) (d0 d1 : Slot) (ev : SymEvent) : SymState :=
  let id := st.numPures
  let e1 := st.env.setIfInBounds d0.toNat (.pureRes id 8)
  { st with
    env := e1.setIfInBounds d1.toNat (.pureRes (id + 1) 8)
    events := st.events.push ev
    numPures := id + 2 }

/-- Guaranteed zero-extended byte-width bound (`1`, `2`, `4`, or `8`) of `x >>> (amt &&& 63)`. -/
@[inline] def srliWidthBytes (amt : UInt8) : Nat :=
  let sh := amt &&& 63
  if 56 ≤ sh then 1
  else if 48 ≤ sh then 2
  else if 32 ≤ sh then 4
  else 8

/-- Symbolically execute one non-control `CoreOp` (returns `none` on control/branch/call/ret). -/
def stepSymCore (ins : CoreOp) (st : SymState) : Option SymState :=
  let g := st.get
  match ins with
  | .add d a b => some (st.set1 d (mkAdd (g a) (g b)))
  | .sub d a b => some (st.doPure1 d (.pure2 .sub (g a) (g b)))
  | .and d a b => some (st.doPure1 d (.pure2 .and (g a) (g b)))
  | .or d a b => some (st.doPure1 d (.pure2 .or (g a) (g b)))
  | .xor d a b => some (st.doPure1 d (.pure2 .xor (g a) (g b)))
  | .sll d a b => some (st.doPure1 d (.pure2 .sll (g a) (g b)))
  | .srl d a b => some (st.doPure1 d (.pure2 .srl (g a) (g b)))
  | .sra d a b => some (st.doPure1 d (.pure2 .sra (g a) (g b)))
  | .mul d a b => some (st.doPure1 d (.pure2 .mul (g a) (g b)))
  | .rol d a b => some (st.doPure1 d (.pure2 .rol (g a) (g b)))
  | .ror d a b => some (st.doPure1 d (.pure2 .ror (g a) (g b)))
  | .addzw d a b => some (st.set1 d (.elim2 (g a) (g b)))
  | .subzw d a b => some (st.doPure1W 4 d (.pure2 .subzw (g a) (g b)))
  | .mulzw d a b =>
    let st1 := st.doPure1 d (.pure2 .mul (g a) (g b))
    some (st1.set1 d (mkAndI (st1.get d) 0xffffffff))
  | .sllzw d a b => some (st.doPure1W 4 d (.pure2 .sllzw (g a) (g b)))
  | .srazw d a b => some (st.doPure1W 4 d (.pure2 .srazw (g a) (g b)))
  | .srlzw d a b => some (st.doPure1 d (.pure2 .srlzw (g a) (g b)))
  | .addi d a imm => some (st.set1 d (mkAdd (g a) (.imm imm)))
  | .andi d a imm => some (st.set1 d (mkAndI (g a) imm))
  | .ori d a imm =>
    if imm == 0 then some (st.set1 d (g a))
    else some (st.doPure1 d (.pure1 (.ori imm) (g a)))
  | .xori d a imm =>
    if imm == 0 then some (st.set1 d (g a))
    else if imm == 0xffffffffffffffff then some (st.doPure1 d (.pure1 .not (g a)))
    else some (st.doPure1 d (.pure1 (.xori imm) (g a)))
  | .addizw d a imm => some (st.set1 d (mkAddizw (g a) imm))
  | .sllizw d a amt => some (st.set1 d (.elim1 (.sllizw amt) (g a)))
  | .sraiw d a amt => some (st.doPure1 d (.pure1 (.sraiw amt) (g a)))
  | .slli d a amt => some (st.set1 d (mkShlI (g a) amt))
  | .srli d a amt => some (st.doPure1W (srliWidthBytes amt) d (.pure1 (.srli amt) (g a)))
  | .srai d a amt => some (st.doPure1 d (.pure1 (.srai amt) (g a)))
  | .rori d a amt => some (st.doPure1 d (.pure1 (.rori amt) (g a)))
  | .mov d a => some (st.set1 d (g a))
  | .movi d imm => some (st.set1 d (.imm imm))
  | .stackAddr d off => some (st.set1 d (mkAdd .sp (.imm off.toUInt64)))
  | .roAddr d off => some (st.doPure1 d (.roAddr off))
  | .neg d a => some (st.doPure1 d (.pure1 .neg (g a)))
  | .not d a => some (st.doPure1 d (.pure1 .not (g a)))
  | .sextb d a => some (st.doPure1 d (.pure1 .sextb (g a)))
  | .sexth d a => some (st.doPure1 d (.pure1 .sexth (g a)))
  | .sextw d a => some (st.doPure1 d (.pure1 .sextw (g a)))
  | .zextw d a => some (st.set1 d (mkAndI (g a) 0xffffffff))
  | .clz d a => some (st.doPure1 d (.pure1 .clz (g a)))
  | .ctz d a => some (st.doPure1 d (.pure1 .ctz (g a)))
  | .cpop d a => some (st.doPure1 d (.pure1 .cpop (g a)))
  | .rev8 d a => some (st.doPure1 d (.pure1 .rev8 (g a)))
  | .udivt d a b => some (st.doDiv .udiv d (g a) (g b))
  | .uremt d a b => some (st.doDiv .urem d (g a) (g b))
  | .sdivt d a b w => some (st.doDiv (.sdiv w) d (g a) (g b))
  | .sremt d a b w => some (st.doDiv (.srem w) d (g a) (g b))
  | .udivz d a b => some (st.doPure1 d (.pure2 .udivz (g a) (g b)))
  | .sdivz d a b w => some (st.doPure1 d (.pure2 (.sdivz w) (g a) (g b)))
  | .lbu d b disp => some (st.doLoad 1 d (mkAdd (g b) (.imm disp)))
  | .lhu d b disp => some (st.doLoad 2 d (mkAdd (g b) (.imm disp)))
  | .lwu d b disp => some (st.doLoad 4 d (mkAdd (g b) (.imm disp)))
  | .ld d b disp => some (st.doLoad 8 d (mkAdd (g b) (.imm disp)))
  | .sb v b disp => some (st.doStore 1 (mkAdd (g b) (.imm disp)) (g v))
  | .sh v b disp => some (st.doStore 2 (mkAdd (g b) (.imm disp)) (g v))
  | .sw v b disp => some (st.doStore 4 (mkAdd (g b) (.imm disp)) (g v))
  | .sd v b disp => some (st.doStore 8 (mkAdd (g b) (.imm disp)) (g v))
  | .select d c a b => some (st.doPure1 d (.select (g c) (g a) (g b)))
  | .addc d0 d1 a b c => some (st.doPure2 d0 d1 (.addc (g a) (g b) (g c)))
  | .subb d0 d1 a b c => some (st.doPure2 d0 d1 (.subb (g a) (g b) (g c)))
  | .umulw d0 d1 a b => some (st.doPure2 d0 d1 (.umulw (g a) (g b)))
  | .jmp _ | .beqz _ _ | .bnez _ _ | .beq _ _ _ | .bne _ _ _
  | .bltu _ _ _ | .bgeu _ _ _ | .bcall _ _ _ | .bcallt _ _ _ _ _ _ | .bcalli _ _ _ _ _
  | .bret _ | .trap => none

/-- Symbolically execute one `OptOp`. -/
def stepSymOpt (ins : OptOp) (st : SymState) : SymState :=
  let g := st.get
  match ins with
  | .cmp o d a b w => st.set1 d (.cmp o w (g a) (g b))
  | .cmpi o d a imm w => st.set1 d (mkCmpI o w (g a) imm)
  | .muli d a imm => st.doPure1 d (.pure1 (.muli imm) (g a))
  | .mulizw d a imm => st.doPure1W 4 d (.pure1 (.mulizw imm) (g a))
  | .subi d a imm => st.doPure1 d (.pure1 (.subi imm) (g a))
  | .subizw d a imm => st.doPure1W 4 d (.pure1 (.subizw imm) (g a))
  | .negzw d a =>
    let st1 := st.doPure1 d (.pure1 .neg (g a))
    st1.set1 d (mkAndI (st1.get d) 0xffffffff)
  | .clzw d a sh => st.doPure1 d (.pure1 (.clzw sh) (g a))
  | .ctzw d a n => st.doPure1 d (.pure1 (.ctzw n) (g a))
  | .bswapw d a sh => st.doPure1 d (.pure1 (.bswapw sh) (g a))

/-- Symbolically execute one `AmodeOp`. -/
def stepSymAmode (ins : AmodeOp) (st : SymState) : SymState :=
  let g := st.get
  let mkAddr (b i : Slot) (sh : UInt8) (disp : UInt64) : SymVal :=
    mkAdd (mkAdd (g b) (mkShlI (g i) sh)) (.imm disp)
  match ins with
  | .ld1x d b i disp => st.doLoad 1 d (mkAddr b i 0 disp)
  | .st1x v b i disp => st.doStore 1 (mkAddr b i 0 disp) (g v)
  | .ld4x d b i disp => st.doLoad 4 d (mkAddr b i 2 disp)
  | .st4x v b i disp => st.doStore 4 (mkAddr b i 2 disp) (g v)
  | .ld8x d b i disp => st.doLoad 8 d (mkAddr b i 3 disp)
  | .st8x v b i disp => st.doStore 8 (mkAddr b i 3 disp) (g v)

/-- Symbolically execute one non-control `RB64.Instr` (strict 4-arm outer dispatch). -/
def stepSym (ins : Instr) (st : SymState) : Option SymState :=
  match ins with
  | .core i => stepSymCore i st
  | .opt i => some (stepSymOpt i st)
  | .amode i => some (stepSymAmode i st)
  | .fbr _ => none

/-- Symbolically evaluate a conditional branch instruction, returning
`(updatedState, branchCond, rawTrueLocalOffset)` (handling `jvgt`/`jvge` load & `incjlt` update). -/
def stepSymBranch (ins : Instr) (st : SymState) : Option (SymState × SymCond × Nat) :=
  let g := st.get
  match ins with
  | .core (.beqz c tgt) => some (st, (mkCondOfNonZero (g c)).neg, tgt.toNat)
  | .core (.bnez c tgt) => some (st, mkCondOfNonZero (g c), tgt.toNat)
  | .core (.beq a b tgt) => some (st, mkEq (g a) (g b), tgt.toNat)
  | .core (.bne a b tgt) => some (st, mkNe (g a) (g b), tgt.toNat)
  | .core (.bltu a b tgt) => some (st, mkUlt (g a) (g b), tgt.toNat)
  | .core (.bgeu a b tgt) => some (st, mkUge (g a) (g b), tgt.toNat)
  | .fbr (.jeqi a imm tgt) =>
    if imm == 0 then some (st, (mkCondOfNonZero (g a)).neg, tgt.toNat)
    else some (st, mkEq (g a) (.imm imm), tgt.toNat)
  | .fbr (.jnei a imm tgt) =>
    if imm == 0 then some (st, mkCondOfNonZero (g a), tgt.toNat)
    else some (st, mkNe (g a) (.imm imm), tgt.toNat)
  | .fbr (.jtst a imm tgt) => some (st, mkNe (mkAndI (g a) imm) (.imm 0), tgt.toNat)
  | .fbr (.jntst a imm tgt) => some (st, mkEq (mkAndI (g a) imm) (.imm 0), tgt.toNat)
  | .fbr (.jvgt b i tgt) =>
    let id := st.numLoads
    let st' : SymState :=
      { st with
        events := st.events.push (.load 1 (mkAdd (g b) (g i)))
        numLoads := id + 1 }
    some (st', .sgt8 (.loadRes id 1), tgt.toNat)
  | .fbr (.jvge b i tgt) =>
    let id := st.numLoads
    let st' : SymState :=
      { st with
        events := st.events.push (.load 1 (mkAdd (g b) (g i)))
        numLoads := id + 1 }
    some (st', .sge8 (.loadRes id 1), tgt.toNat)
  | .fbr (.jsgt8 a tgt) => some (st, .sgt8 (g a), tgt.toNat)
  | .fbr (.jslt8 a tgt) => some (st, .slt8 (g a), tgt.toNat)
  | .fbr (.incjlt i lim tgt) =>
    let vi := mkAdd (g i) (.imm 1)
    let st' := st.set1 i vi
    let vlim := st'.get lim
    some (st', mkUlt vi vlim, tgt.toNat)
  | _ => none

/-! ## 5. Block-Level Symbolic Runners (`runSymSrc`, `runSymDst`, `chaseToSync`) -/

/-- Outcome of symbolically executing one basic block from a sync point. -/
inductive SymExit where
  | syncPt (endOff : Nat) (st : SymState)
  | branch (brOff : Nat) (st : SymState) (cond : SymCond) (trueRaw falseRaw : Nat)
  | call (callOff : Nat) (st : SymState) (fnIdx : UInt32) (argBase retBase : Slot)
  | callTable (callOff : Nat) (st : SymState) (tblIdx : UInt32)
      (idxSlot argBase retBase : Slot) (arity retCount : UInt16)
  | callInd (callOff : Nat) (st : SymState)
      (ptrSlot argBase retBase : Slot) (arity retCount : UInt16)
  | ret (retOff : Nat) (st : SymState) (resBase : Slot)
  | trap

/-- Follow up to `fuel` unconditional `.jmp` hops in `0`-based `src` until landing on a sync point
whose mapped destination offset equals `dstTgt`. -/
def chaseToSync (src : Array Instr) (sync : Array (Option Nat)) (dstTgt : Nat) :
    Nat → Nat → Option Nat
  | 0, cur => if sync.getD cur none == some dstTgt then some cur else none
  | fuel + 1, cur =>
    if sync.getD cur none == some dstTgt then some cur
    else
      match src[cur]? with
      | some (.core (.jmp tgt)) =>
        if tgt.toNat < src.size then chaseToSync src sync dstTgt fuel tgt.toNat else none
      | _ => none

/-- Execute one `0`-based source segment starting at `cur` (taking `≥ 1` step before stopping at
any sync point, following interior unconditional `.jmp`s). -/
def runSymSrcAux (src : Array Instr) (sync : Array (Option Nat)) :
    Nat → Nat → Bool → SymState → Option SymExit
  | 0, _, _, _ => none
  | fuel + 1, cur, stepped, st =>
    if stepped && (sync.getD cur none).isSome then
      some (.syncPt cur st)
    else
      match src[cur]? with
      | none => none
      | some ins =>
        match stepSym ins st with
        | some st' =>
          if cur + 1 < src.size then runSymSrcAux src sync fuel (cur + 1) true st'
          else none
        | none =>
          match ins with
          | .core (.jmp tgt) =>
            if tgt.toNat < src.size then runSymSrcAux src sync fuel tgt.toNat true st
            else none
          | .core (.bcall fnIdx argBase retBase) =>
            some (.call cur st fnIdx argBase retBase)
          | .core (.bcallt tblIdx idxSlot argBase retBase arity retCount) =>
            some (.callTable cur st tblIdx idxSlot argBase retBase arity retCount)
          | .core (.bcalli ptrSlot argBase retBase arity retCount) =>
            some (.callInd cur st ptrSlot argBase retBase arity retCount)
          | .core (.bret resBase) =>
            some (.ret cur st resBase)
          | .core .trap =>
            some .trap
          | _ =>
            match stepSymBranch ins st with
            | some (st', cond, trueRaw) =>
              if cur + 1 < src.size then
                some (.branch cur st' cond trueRaw (cur + 1))
              else none
            | none => none

end -- close `@[expose] public section` so `computeDstLeaders` is public-opaque

public section
/-- Mark all basic-block leaders in a `0`-based destination slice (`j == 0`, jump/branch targets,
instructions immediately following a terminator, conditional branch, or `bcall`, and any explicit
destination sync target `some j` in `sync`). -/
def computeDstLeaders (dst : Array Instr) (sync : Array (Option Nat) := #[]) : Array Bool :=
  let rec go (k : Nat) (ld : Array Bool) : Array Bool :=
    if hk : k < dst.size then
      let ins := dst[k]
      let ld1 :=
        match ins.tgt? with
        | some tgt => ld.setIfInBounds tgt.toNat true
        | none => ld
      let endsBlk := ins.isTerminator || ins.tgt?.isSome ||
        (instrCallInfo? ins).isSome || (instrCallTableInfo? ins).isSome ||
        (instrCallIndInfo? ins).isSome
      let ld2 := if endsBlk && k + 1 < dst.size then ld1.setIfInBounds (k + 1) true else ld1
      go (k + 1) ld2
    else ld
    termination_by dst.size - k
  let ld0 := go 0 ((Array.replicate dst.size false).setIfInBounds 0 true)
  sync.foldl (fun acc o => match o with | some j => acc.setIfInBounds j true | none => acc) ld0
end

@[expose] public section

/-- Execute one `0`-based destination block starting at `cur` (stopping at the next `dst` leader
after `≥ 1` step, or at a `.jmp`/branch/`bcall`/`bret`/`trap`). -/
def runSymDstAux (dst : Array Instr) (dstLeaders : Array Bool) :
    Nat → Nat → Bool → SymState → Option SymExit
  | 0, _, _, _ => none
  | fuel + 1, cur, stepped, st =>
    if stepped && dstLeaders.getD cur false then
      some (.syncPt cur st)
    else
      match dst[cur]? with
      | none => none
      | some ins =>
        match stepSym ins st with
        | some st' =>
          if cur + 1 < dst.size then runSymDstAux dst dstLeaders fuel (cur + 1) true st'
          else none
        | none =>
          match ins with
          | .core (.jmp tgt) =>
            if tgt.toNat < dst.size then some (.syncPt tgt.toNat st) else none
          | .core (.bcall fnIdx argBase retBase) =>
            some (.call cur st fnIdx argBase retBase)
          | .core (.bcallt tblIdx idxSlot argBase retBase arity retCount) =>
            some (.callTable cur st tblIdx idxSlot argBase retBase arity retCount)
          | .core (.bcalli ptrSlot argBase retBase arity retCount) =>
            some (.callInd cur st ptrSlot argBase retBase arity retCount)
          | .core (.bret resBase) =>
            some (.ret cur st resBase)
          | .core .trap =>
            some .trap
          | _ =>
            match stepSymBranch ins st with
            | some (st', cond, trueRaw) =>
              if cur + 1 < dst.size then
                some (.branch cur st' cond trueRaw (cur + 1))
              else none
            | none => none

/-! ## 6. Trusted Validators (`checkBlockAt`, `checkFnOpt`, `checkProgOpt`) -/

/-- Check that `stSrc` emitted no memory store events (used when a terminating source block is
elided to `0` destination steps). -/
def checkNoStoreEvents (stSrc : SymState) : Bool :=
  allBelow stSrc.events.size fun i =>
    (stSrc.events.getD i (.load 0 (.imm 0))).isNoStore

/-- Check that `stSrc` and `stDst` emitted identical side-effect/pure events and every event uses
only slots live in `entryLive`. -/
def checkEventsEq (entryLive : Array UInt64) (stSrc stDst : SymState) : Bool :=
  stSrc.events.size == stDst.events.size &&
  allBelow stSrc.events.size fun i =>
    let evS := stSrc.events.getD i (.load 0 (.imm 0))
    let evD := stDst.events.getD i (.load 0 (.imm 0))
    evS == evD && evS.allSlotsLive entryLive

/-- Check that for every slot `v < ns` with `exitLive` bit set, `stSrc.env[v] == stDst.env[v]`
and every slot read by `stSrc.env[v]` is live in `entryLive`. -/
def checkLiveSlotsEq (ns : Nat) (entryLive exitLive : Array UInt64)
    (stSrc stDst : SymState) : Bool :=
  allBelow ns fun v =>
    if liveBitGet exitLive v then
      let es := stSrc.env.getD v (.imm 0)
      let ed := stDst.env.getD v (.imm 0)
      es == ed && es.allSlotsLive entryLive
    else true

/-- Check that for every slot `v < ns` with either `exitLive1` or `exitLive2` bit set,
`stSrc.env[v] == stDst.env[v]` and all slots read by `stSrc.env[v]` are live in `entryLive`. -/
def checkLiveSlotsEq2 (ns : Nat) (entryLive exitLive1 exitLive2 : Array UInt64)
    (stSrc stDst : SymState) : Bool :=
  allBelow ns fun v =>
    if liveBitGet exitLive1 v || liveBitGet exitLive2 v then
      let es := stSrc.env.getD v (.imm 0)
      let ed := stDst.env.getD v (.imm 0)
      es == ed && es.allSlotsLive entryLive
    else true

/-- Check that `count` consecutive slots starting at `baseSrc` in `stSrc` equal those starting at
`baseDst` in `stDst` and read only slots live in `entryLive`. -/
def checkSliceSlotsEq (entryLive : Array UInt64) (baseSrc baseDst count : Nat)
    (stSrc stDst : SymState) : Bool :=
  allBelow count fun i =>
    let es := stSrc.env.getD (baseSrc + i) (.imm 0)
    let ed := stDst.env.getD (baseDst + i) (.imm 0)
    es == ed && es.allSlotsLive entryLive

/-- Check caller-saved live slots across a `bcall` (excluding `[retBase, retBase + retCount)`). -/
def checkCallSavedEq (ns : Nat) (entryLive retLive : Array UInt64)
    (retBase retCount : Nat) (stSrc stDst : SymState) : Bool :=
  allBelow ns fun v =>
    if liveBitGet retLive v && !(inRange retBase retCount v) then
      let es := stSrc.env.getD v (.imm 0)
      let ed := stDst.env.getD v (.imm 0)
      es == ed && es.allSlotsLive entryLive
    else true

/-- Validate one sync-point pair `(k, j)` for `0`-based `(src, dst)`. -/
def checkBlockAt (fns : Array FnInfo) (fn : FnInfo) (src dst : Array Instr)
    (dstLeaders : Array Bool) (sync : Array (Option Nat))
    (liveBits : Array (Array UInt64)) (k j : Nat) : Bool :=
  let ns := fn.numSlots.toNat
  let initSt := SymState.init ns
  let entryLive := liveBits.getD k #[]
  let srcFuel := src.size + 65
  let dstFuel := dst.size + 2
  match runSymSrcAux src sync srcFuel k false initSt with
  | none => false
  | some .trap => true
  | some (.syncPt kEnd stSrc) =>
    match sync.getD kEnd none with
    | none => false
    | some jTgt =>
      let exitLive := liveBits.getD kEnd #[]
      let zeroStepOk :=
        jTgt == j &&
        checkNoStoreEvents stSrc &&
        checkLiveSlotsEq ns entryLive exitLive stSrc initSt
      if zeroStepOk then true
      else
        match runSymDstAux dst dstLeaders dstFuel j false initSt with
        | some (.syncPt jEnd stDst) =>
          jEnd == jTgt &&
          checkEventsEq entryLive stSrc stDst &&
          checkLiveSlotsEq ns entryLive exitLive stSrc stDst
        | _ => false
  | some (.branch _ stSrc condSrc trueRaw falseRaw) =>
    let zeroBranchOk :=
      checkNoStoreEvents stSrc &&
      match chaseToSync src sync j 64 trueRaw,
            chaseToSync src sync j 64 falseRaw with
      | some kT, some kF =>
        checkLiveSlotsEq2 ns entryLive (liveBits.getD kT #[]) (liveBits.getD kF #[])
          stSrc initSt
      | _, _ => false
    if zeroBranchOk then true
    else
      match runSymDstAux dst dstLeaders dstFuel j false initSt with
      | some (.syncPt jEnd stDst) =>
        checkEventsEq entryLive stSrc stDst &&
        match chaseToSync src sync jEnd 64 trueRaw,
              chaseToSync src sync jEnd 64 falseRaw with
        | some kT, some kF =>
          checkLiveSlotsEq2 ns entryLive (liveBits.getD kT #[]) (liveBits.getD kF #[])
            stSrc stDst
        | _, _ => false
      | some (.branch _ stDst condDst jTrue jFalse) =>
        if !(checkEventsEq entryLive stSrc stDst && condSrc.allSlotsLive entryLive) then false
        else
          let samePol :=
            if condSrc == condDst then
              match chaseToSync src sync jTrue 64 trueRaw,
                    chaseToSync src sync jFalse 64 falseRaw with
              | some kT, some kF =>
                checkLiveSlotsEq2 ns entryLive (liveBits.getD kT #[]) (liveBits.getD kF #[])
                  stSrc stDst
              | _, _ => false
            else false
          if samePol then true
          else if condDst == condSrc.neg then
            match chaseToSync src sync jFalse 64 trueRaw,
                  chaseToSync src sync jTrue 64 falseRaw with
            | some kT, some kF =>
              checkLiveSlotsEq2 ns entryLive (liveBits.getD kT #[]) (liveBits.getD kF #[])
                stSrc stDst
            | _, _ => false
          else false
      | _ => false
  | some (.call kCall stSrc fnIdx argBase retBase) =>
    match runSymDstAux dst dstLeaders dstFuel j false initSt with
    | some (.call jCall stDst fnIdx' argBase' retBase') =>
      match fns[fnIdx.toNat]? with
      | none => false
      | some callee =>
        fnIdx == fnIdx' && argBase == argBase' && retBase == retBase' &&
        kCall + 1 < src.size && jCall + 1 < dst.size &&
        sync.getD (kCall + 1) none == some (jCall + 1) &&
        checkEventsEq entryLive stSrc stDst &&
        checkSliceSlotsEq entryLive argBase.toNat argBase'.toNat callee.arity.toNat stSrc stDst &&
        checkCallSavedEq ns entryLive (liveBits.getD (kCall + 1) #[])
          retBase.toNat callee.retCount.toNat stSrc stDst
    | _ => false
  | some (.callTable kCall stSrc tblIdx idxSlot argBase retBase arity retCount) =>
    match runSymDstAux dst dstLeaders dstFuel j false initSt with
    | some (.callTable jCall stDst tblIdx' idxSlot' argBase' retBase' arity' retCount') =>
      let eIdxS := stSrc.get idxSlot
      let eIdxD := stDst.get idxSlot'
      tblIdx == tblIdx' && argBase == argBase' && retBase == retBase' &&
      arity == arity' && retCount == retCount' &&
      kCall + 1 < src.size && jCall + 1 < dst.size &&
      sync.getD (kCall + 1) none == some (jCall + 1) &&
      checkEventsEq entryLive stSrc stDst &&
      eIdxS == eIdxD && eIdxS.allSlotsLive entryLive &&
      checkSliceSlotsEq entryLive argBase.toNat argBase'.toNat arity.toNat stSrc stDst &&
      checkCallSavedEq ns entryLive (liveBits.getD (kCall + 1) #[])
        retBase.toNat retCount.toNat stSrc stDst
    | _ => false
  | some (.callInd kCall stSrc ptrSlot argBase retBase arity retCount) =>
    match runSymDstAux dst dstLeaders dstFuel j false initSt with
    | some (.callInd jCall stDst ptrSlot' argBase' retBase' arity' retCount') =>
      let ePtrS := stSrc.get ptrSlot
      let ePtrD := stDst.get ptrSlot'
      argBase == argBase' && retBase == retBase' &&
      arity == arity' && retCount == retCount' &&
      kCall + 1 < src.size && jCall + 1 < dst.size &&
      sync.getD (kCall + 1) none == some (jCall + 1) &&
      checkEventsEq entryLive stSrc stDst &&
      ePtrS == ePtrD && ePtrS.allSlotsLive entryLive &&
      checkSliceSlotsEq entryLive argBase.toNat argBase'.toNat arity.toNat stSrc stDst &&
      checkCallSavedEq ns entryLive (liveBits.getD (kCall + 1) #[])
        retBase.toNat retCount.toNat stSrc stDst
    | _ => false
  | some (.ret _ stSrc resBase) =>
    match runSymDstAux dst dstLeaders dstFuel j false initSt with
    | some (.ret _ stDst resBase') =>
      checkEventsEq entryLive stSrc stDst &&
      checkSliceSlotsEq entryLive resBase.toNat resBase'.toNat fn.retCount.toNat stSrc stDst
    | _ => false

/-- Per-function untrusted certificate consumed by `checkFnOpt` / `checkProgOpt`. -/
structure FnOptCert where
  sync : Array (Option Nat)
  liveBits : Array (Array UInt64)
  deriving Inhabited

/-- Rebase a function slice's local branch/jump targets from `oldEntry` to `0`. -/
def rebaseSlice0 (oldEntry len : Nat) (slice : Array Instr) : Array Instr :=
  if oldEntry == 0 then slice
  else
    let mapTgt (tgt : UInt32) : UInt32 :=
      if oldEntry ≤ tgt.toNat && tgt.toNat - oldEntry < len then
        UInt32.ofNat (tgt.toNat - oldEntry)
      else tgt
    slice.map fun ins =>
      match ins with
      | .core i => .core (i.remapTgt mapTgt)
      | .opt i => .opt i
      | .amode i => .amode i
      | .fbr i => .fbr (i.remapTgt mapTgt)

/-- Trusted per-function validator checking `0`-based `src` against `0`-based `dst` under `cert`. -/
def checkFnOpt (fns : Array FnInfo) (fn : FnInfo) (src dst : Array Instr)
    (cert : FnOptCert) : Bool :=
  let n := src.size
  let m := dst.size
  let dstLeaders := computeDstLeaders dst cert.sync
  0 < n && 0 < m &&
  cert.sync.size == n &&
  cert.liveBits.size == n &&
  cert.sync.getD 0 none == some 0 &&
  allBelow n fun k =>
    match cert.sync.getD k none with
    | none => true
    | some j =>
      j < m && checkBlockAt fns fn src dst dstLeaders cert.sync cert.liveBits k j

/-- Decidable check that `P` and `P'` have equivalent stack-slab metadata (`SameStackMeta`). -/
def checkSameStackMeta (P P' : Prog) : Bool :=
  (!P.stackActive && !P'.stackActive) ||
  (P.stackActive && P'.stackActive &&
    P'.fnStackBytes == P.fnStackBytes && P'.spInit == P.spInit)

/-- Trusted whole-program validator checking `P → P'` across all functions in one pass. -/
def checkProgOpt (P P' : Prog) (certs : Array FnOptCert) : Bool :=
  P'.wf && P'.closed &&
  P'.fnNames == P.fnNames &&
  P'.callTables == P.callTables &&
  P'.roBase == P.roBase &&
  checkSameStackMeta P P' &&
  P'.fns.size == P.fns.size &&
  certs.size == P.fns.size &&
  allBelow P.fns.size fun idx =>
    match P.fns[idx]?, P'.fns[idx]?, certs[idx]? with
    | some fn, some fn', some cert =>
      fn'.arity == fn.arity &&
      fn'.retCount == fn.retCount &&
      fn'.numSlots == fn.numSlots &&
      let src0 := rebaseSlice0 fn.entry.toNat fn.codeLen.toNat (extractSlice P.code fn)
      let dst0 := rebaseSlice0 fn'.entry.toNat fn'.codeLen.toNat (extractSlice P'.code fn')
      checkFnOpt P.fns fn src0 dst0 cert
    | _, _, _ => false

end

end LeanQbe.T.FastInterp.RB64
