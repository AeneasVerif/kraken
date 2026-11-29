/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Driver
public import LeanQbe.T.MainFlat
public import LeanQbe.T.MainFlatLemmas
public import LeanQbe.T.RegaShuffle
public import LeanQbe.T.Spill

/-!
# Shared Slot-Shuffle Regression Fixtures (`RegaSlotShuffleFixtures`)

Target-neutral unit helpers and multi-block high-pressure `.jump` loop generators (`> 16` and
`> 28` block parameters with `imm -> .slot`, `.slot -> .slot`, and backedge permutation cycles)
shared between x86-64 (`RegaSlotShuffleTest`) and AArch64 (`RegaSlotShuffleArm64Test`).
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbeTest.T.RegaSlotShuffleFixtures

open LeanQbe.T

def emptySt (I : Isa) : Rega.SymState I :=
  { regs := [], slots := .empty, defs := .empty, vecWidths := .empty }

def mkSlots (xs : List (Nat × SymArg)) : Trie Rega.SlotEntry :=
  xs.foldl (fun s (i, sa) => s.insert i (.gpr [sa])) .empty

def mkZSlots (xs : List (Nat × SymArg × Bool)) : Trie Rega.SlotEntry :=
  xs.foldl (fun s (i, sa, z) => s.insert i (.gprZ [(sa, z)])) .empty

def runShuffleOk (I : Isa) (nslots : Nat) (saved : List I.Reg) (st : Rega.SymState I)
    (tgts : List (SymArg × I.Loc)) : Bool :=
  match Rega.shuffle I nslots saved st tgts true with
  | some (_, st') => tgts.all fun (sa, loc) => Rega.holdsLoc I st' sa loc
  | none => false

/-- `imm -> .slot`: direct `immBits`/`immBool`, tight all-GPRs-busy with free slot spill, and
zero-spare-slot borrow of an already backed-up GPR. -/
def immToSlotOk (I : Isa) : Bool :=
  let empty := emptySt I
  let simpleOk := runShuffleOk I 3 [] empty
    [(.immBits 64 0x123456789abcdef0#64, .slot 0 .w64),
     (.immBool true, .slot 1 .w64),
     (.immBool false, .slot 2 .w64)]
  let rs := I.frame.allocatable
  let regsAll := rs.zipIdx.map fun (r, i) => ((.var i : SymArg), Rega.RegLoc.gpr r)
  let tgtsAll := rs.zipIdx.map fun (r, i) => ((.var i : SymArg), Loc.gpr r)
  let stTight : Rega.SymState I := { empty with regs := regsAll }
  let spillBorrowOk := runShuffleOk I 2 [] stTight
    ((.immBits 64 99#64, .slot 0 .w64) :: tgtsAll)
  let stBackup : Rega.SymState I := { stTight with slots := mkSlots [(1, .var 0)] }
  let directBorrowOk := runShuffleOk I 2 [] stBackup
    ((.immBits 64 77#64, .slot 0 .w64) :: tgtsAll)
  simpleOk && spillBorrowOk && directBorrowOk

/-- `.slot -> .slot`: simple slot copy, 3-slot non-cyclic shift chain, and tight 1-free-GPR
shift. -/
def slotToSlotOk (I : Isa) : Bool :=
  let st1 : Rega.SymState I := { emptySt I with slots := mkSlots [(0, .var 0)] }
  let ok1 := runShuffleOk I 2 [] st1 [(.var 0, .slot 1 .w64)]
  let st2 : Rega.SymState I := { emptySt I with slots := mkSlots [(0, .var 0), (1, .var 1)] }
  let ok2 := runShuffleOk I 3 [] st2 [(.var 0, .slot 1 .w64), (.var 1, .slot 2 .w64)]
  let rsTail := I.frame.allocatable.drop 1
  let regsTight := rsTail.zipIdx.map fun (r, i) => ((.var (i + 10) : SymArg), Rega.RegLoc.gpr r)
  let tgtsTight := rsTail.zipIdx.map fun (r, i) => ((.var (i + 10) : SymArg), Loc.gpr r)
  let st3 : Rega.SymState I :=
    { emptySt I with regs := regsTight, slots := mkSlots [(0, .var 0)] }
  let ok3 := runShuffleOk I 2 [] st3 ((.var 0, .slot 1 .w64) :: tgtsTight)
  ok1 && ok2 && ok3

/-- `.slot` cycles: 2-slot swap (`slot0 <-> slot1` with 2 free GPRs and with 1 free GPR + 1 free
slot), 3-slot rotation cycle, and `gpr <-> slot` cycle. -/
def slotCycleOk (I : Isa) : Bool :=
  match I.frame.allocatable with
  | [] => false
  | r0 :: rsTail =>
    let st2 : Rega.SymState I :=
      { emptySt I with slots := mkSlots [(0, .var 0), (1, .var 1)] }
    let swap2Ok := runShuffleOk I 2 [] st2 [(.var 0, .slot 1 .w64), (.var 1, .slot 0 .w64)]
    let regs1Free := rsTail.zipIdx.map fun (r, i) => ((.var (i + 10) : SymArg), Rega.RegLoc.gpr r)
    let tgts1Free := rsTail.zipIdx.map fun (r, i) => ((.var (i + 10) : SymArg), Loc.gpr r)
    let st2Tight : Rega.SymState I :=
      { emptySt I with regs := regs1Free, slots := mkSlots [(0, .var 0), (1, .var 1)] }
    let swap2TightOk := runShuffleOk I 3 [] st2Tight
      ([(.var 0, .slot 1 .w64), (.var 1, .slot 0 .w64)] ++ tgts1Free)
    let st3 : Rega.SymState I :=
      { emptySt I with slots := mkSlots [(0, .var 0), (1, .var 1), (2, .var 2)] }
    let rot3Ok := runShuffleOk I 3 [] st3
      [(.var 0, .slot 1 .w64), (.var 1, .slot 2 .w64), (.var 2, .slot 0 .w64)]
    let stGprSlot : Rega.SymState I :=
      { emptySt I with
        regs := (.var 0, .gpr r0) :: regs1Free
        slots := mkSlots [(0, .var 1)] }
    let gprSlotOk := runShuffleOk I 2 [] stGprSlot
      ([(.var 0, .slot 0 .w64), (.var 1, .gpr r0)] ++ tgts1Free)
    swap2Ok && swap2TightOk && rot3Ok && gprSlotOk

/-- `flag -> .slot`, `scratch -> .slot` with scratch protection, `remat -> .slot` with tight
GPRs, and `.gprZ` preservation across a 2-slot swap cycle. -/
def flagScratchRematZextOk (I : Isa) : Bool :=
  match I.gpr.zeroFlags, I.frame.allocatable, I.frame.scratch with
  | cc :: _, r0 :: _, scr :: _ =>
    let stFlag : Rega.SymState I :=
      { emptySt I with regs := [(.var 0, .flag cc)], slots := mkSlots [(0, .var 1)] }
    let flagOk := runShuffleOk I 1 [] stFlag [(.var 0, .slot 0 .w64), (.var 1, .gpr r0)]
    let stScr : Rega.SymState I := { emptySt I with regs := [(.var 0, .gpr scr)] }
    let scrOk := runShuffleOk I 2 [] stScr
      [(.var 0, .slot 0 .w64), (.immBits 64 55#64, .slot 1 .w64)]
    let rs := I.frame.allocatable
    let regsAll := rs.zipIdx.map fun (r, i) => ((.var i : SymArg), Rega.RegLoc.gpr r)
    let tgtsAll := rs.zipIdx.map fun (r, i) => ((.var i : SymArg), Loc.gpr r)
    let stRemat : Rega.SymState I :=
      { regs := regsAll, slots := mkSlots [(1, .var 0)],
        defs := Trie.empty.insert 100 (.addImm64 0 24#64), vecWidths := .empty }
    let rematOk := runShuffleOk I 2 [] stRemat ((.var 100, .slot 0 .w64) :: tgtsAll)
    let stZ : Rega.SymState I :=
      { emptySt I with slots := mkZSlots [(0, .var 0, true), (1, .var 1, true)] }
    let zOk :=
      match Rega.shuffle I 2 [] stZ [(.var 0, .slot 1 .w64), (.var 1, .slot 0 .w64)] true with
      | some (_, st') =>
        Rega.holdsLoc I st' (.var 0) (.slot 1 .w64) &&
        Rega.holdsLoc I st' (.var 1) (.slot 0 .w64) &&
        Rega.holdsZLoc I st' (.var 0) (.slot 1 .w64) &&
        Rega.holdsZLoc I st' (.var 1) (.slot 0 .w64)
      | none => false
    flagOk && scrOk && rematOk && zOk
  | _, _, _ => false

def buildInitArgs {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (k : Nat) (x0 x1 : V i64)
    (cont : Tup (Arg V) (List.replicate (k + 2) i64) → Expr V L rs) : Expr V L rs :=
  let rec go : (m : Nat) → (Tup (Arg V) (List.replicate (m + 2) i64) → Expr V L rs) → Expr V L rs
    | 0, f => f (.imm 0, (.var x1, ()))
    | m + 1, f =>
      if m % 2 == 0 then
        go m fun (idx, rest) => f (idx, (.imm (BitVec.ofNat 64 (m + 10)), rest))
      else
        .let_ (op2 (.add i64) (.var x0) (.imm (BitVec.ofNat 64 (m + 1)))) fun (v, ()) =>
          go m fun (idx, rest) => f (idx, (.var v, rest))
  go k cont

def varTupToArgs {V : Ty → Type} :
    {n : Nat} → Tup V (List.replicate n i64) → Arg V i64 →
    Tup (Arg V) (List.replicate (n + 1) i64)
  | 0, (), tail => (tail, ())
  | _ + 1, (v, vs), tail => (.var v, varTupToArgs vs tail)

def sumVars {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} :
    {n : Nat} → Tup V (List.replicate n i64) → V i64 → (V i64 → Expr V L rs) → Expr V L rs
  | 0, (), acc, k => k acc
  | _ + 1, (v, vs), acc, k =>
    .let_ (op2 (.add i64) (.var acc) (.var v)) fun (a', ()) => sumVars vs a' k

/-- Build an `(k + 2)`-parameter single-block `.jump` loop initializing params from both `.var`
and `.imm` and rotating the payload parameters around the backedge, forcing `imm -> .slot`,
`.slot -> .slot`, and multi-slot swap cycles when `k + 2` exceeds the target GPR count. -/
def mkSpilledParamLoop (name : Sym) (k : Nat) : Fn :=
  ⟨name, [i64, i64, i64], [i64], fun _ _ (x0, x1, n, ()) =>
    .group (sig := [List.replicate (k + 2) i64])
      (fun (loopL, ()) =>
        .cons (ts := List.replicate (k + 2) i64)
          (fun ps =>
            let (idx, (p1, rest)) := ps
            .let_ (op2 (.cmp .ult i64) (.var idx) (.var n)) fun (cond, ()) =>
            .jnz (.var cond)
              (.let_ (op2 (.add i64) (.var idx) (.imm 1)) fun (idx', ()) =>
               .let_ (op2 (.xor i64) (.var p1) (.imm 3)) fun (p1', ()) =>
               .jump loopL (.var idx', varTupToArgs rest (.var p1')))
              (sumVars rest p1 fun s => .ret (.var s, ())))
          .nil)
      (fun (loopL, ()) => buildInitArgs k x0 x1 (.jump loopL))⟩

def vecSlotOk (I : Isa) : Bool :=
  match I.vec.vecAllocatable, I.vec.vecScratch with
  | v0 :: _, vscr :: _ =>
    let vw : Trie SlotWidth := (Trie.empty.insert 0 .w128).insert 1 .w128
    let stImm : Rega.SymState I := emptySt I
    let immOk := runShuffleOk I 2 [] stImm [(.immVec .w128 0x12345678#512, .slot 0 .w128)]
    let stSwap : Rega.SymState I :=
      { regs := [],
        slots := ((emptySt I).slots.insert 0 (.vec .w128 [.var 0])).insert 2
          (.vec .w128 [.var 1]),
        defs := .empty, vecWidths := vw }
    let swapOk := runShuffleOk I 4 [] stSwap
      [(.var 0, .slot 2 .w128), (.var 1, .slot 0 .w128)]
    let stScr : Rega.SymState I :=
      { regs := [(.var 0, .vec vscr)], slots := .empty, defs := .empty, vecWidths := vw }
    let scrOk := runShuffleOk I 2 [] stScr [(.var 0, .slot 0 .w128)]
    let vs := I.vec.vecAllocatable
    let stTight : Rega.SymState I :=
      { regs := vs.zipIdx.map fun (v, i) => (.var (i + 10), .vec v),
        slots := (emptySt I).slots.insert 2 (.vec .w128 [.var 10]),
        defs := .empty, vecWidths := (List.range 32).foldl (fun t i => t.insert i .w128) vw }
    let tightTgts := vs.zipIdx.map fun (v, i) => ((.var (i + 10) : SymArg), Loc.vec v)
    let borrowOk := runShuffleOk I 6 [] stTight
      ((.immVec .w128 0#512, .slot 0 .w128) :: tightTgts)
    let stDir : Rega.SymState I :=
      { regs := [(.var 0, .vec v0)], slots := .empty, defs := .empty, vecWidths := vw }
    let okDirect :=
      match Rega.shuffle I 2 [] stDir [(.var 0, .slot 0 .w128)] true with
      | some (_, st') => Rega.holdsLoc I st' (.var 0) (.slot 0 .w128)
      | none => false
    immOk && swapOk && scrOk && borrowOk && okDirect
  | _, _ => false

def hasSpilledPloc (I : Isa) (lt : LegalTarget) (f : Fn) : Bool :=
  let ff := Driver.toFlatFn f
  let mf := midStageFlat lt (earlyOptFlat ff)
  let h := Spill.hints I mf.toFn
  (List.range 8).any fun lid =>
    match h.entry.find? lid with
    | some en => en.ploc.any fun | .slot _ _ => true | _ => false
    | none => false

/-- Replace duplicate GPRs across `en.live ++ en.ploc` with fresh non-overlapping stack slots
strictly above `h.nslots` so `h.pre` cannot clobber them, yielding valid spilled `Hints`
independently of `Spill.lean`'s legacy `scanSlotPlocBad`. -/
def dedupPlocHints (I : Isa) (h : I.Hints) (maxLbl : Nat := 128) : I.Hints := Id.run do
  let mut entry := h.entry
  let mut nextSlot := h.nslots
  for l in List.range maxLbl do
    if let some en := entry.find? l then
      let mut usedGpr : List I.Reg := en.live.filterMap fun | (_, .gpr r) => some r | _ => none
      let mut sCur := h.nslots
      let mut newPloc : List I.Loc := []
      let mut changed := false
      for loc in en.ploc do
        match loc with
        | .gpr r =>
          if usedGpr.contains r then
            newPloc := newPloc ++ [.slot sCur .w64]
            sCur := sCur + 1
            if sCur > nextSlot then nextSlot := sCur
            changed := true
          else
            usedGpr := r :: usedGpr
            newPloc := newPloc ++ [.gpr r]
        | other => newPloc := newPloc ++ [other]
      if changed then
        entry := entry.insert l { en with ploc := newPloc }
  return { h with nslots := nextSlot, entry := entry }

def hasValidSpilledPloc (I : Isa) (h : I.Hints) (maxLbl : Nat := 128) : Bool :=
  let entries := (List.range maxLbl).filterMap h.entry.find?
  let anySlot := entries.any fun en => en.ploc.any fun | .slot _ _ => true | _ => false
  let noDupGpr := entries.all fun en =>
    let gs := (en.live.filterMap fun | (_, .gpr r) => some r | _ => none) ++
      (en.ploc.filterMap fun | .gpr r => some r | _ => none)
    gs.eraseDups.length == gs.length
  anySlot && noDupGpr

end LeanQbeTest.T.RegaSlotShuffleFixtures
