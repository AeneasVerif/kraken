module

public import LeanQbe.T.Live

/-!
# Register Allocation Emission, Parallel Moves, and `Spill` Context (`SpillEmit`, untrusted)

Split from `LeanQbe.T.Spill`: defines `Home`, `Cfg`, `ArmInfo`, `Ctx`, `EmitSt`, `Pend`,
operand-affinity / `VariantHint.disp` helpers, `emitParMoves`, `buildPre`, `allocDefs`,
`pickPlocs`, `pendFromArrivals`, `jumpSlotMoves`, `slotOpNoLoad`, and `emitAlloc`/`emitAllocB`.

Untrusted: `Rega.lowerFn` verifies every hint.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T
namespace Spill

open Live Rega

@[noinline] private partial def _root_.List.lfoldl {α β : Type} (f : β → α → β) :
    β → List α → β
  | a, [] => a | a, x :: xs => List.lfoldl f (f a x) xs
@[noinline] private partial def _root_.List.lfoldr {α β : Type} (f : α → β → β) (b : β)
    (xs : List α) : β := xs.reverse.lfoldl (fun a x => f x a) b
@[noinline] private partial def _root_.List.lmap {α β : Type} (f : α → β) (xs : List α) : List β :=
  (xs.lfoldl (fun a x => f x :: a) []).reverse
@[noinline] private partial def _root_.List.lfilter {α : Type} (p : α → Bool) (xs : List α) :
    List α := (xs.lfoldl (fun a x => if p x then x :: a else a) []).reverse
@[noinline] private partial def _root_.List.lfilterMap {α β : Type} (f : α → Option β)
    (xs : List α) : List β :=
  (xs.lfoldl (fun a x => match f x with | some y => y :: a | none => a) []).reverse
@[noinline] private partial def _root_.List.lany {α : Type} (p : α → Bool) : List α → Bool
  | [] => false | x :: xs => if p x then true else List.lany p xs
@[noinline] private partial def _root_.List.lall {α : Type} (p : α → Bool) : List α → Bool
  | [] => true | x :: xs => if p x then List.lall p xs else false
@[noinline] private partial def _root_.List.lfind? {α : Type} (p : α → Bool) : List α → Option α
  | [] => none | x :: xs => if p x then some x else List.lfind? p xs
@[noinline] private partial def _root_.List.lfindSome? {α β : Type} (f : α → Option β) :
    List α → Option β
  | [] => none | x :: xs => match f x with | some y => some y | none => List.lfindSome? f xs
@[noinline] private partial def _root_.List.lflatMap {α β : Type} (f : α → List β) (xs : List α) :
    List β := (xs.lfoldl (fun a x => (f x).lfoldl (fun r y => y :: r) a) []).reverse
@[noinline] private partial def foldTB {α : Type} (f : α → Nat → List (Nat × Ty) → Tree → α) :
    α → TreeBlocks → α
  | a, .nil => a | a, .cons l ps b bs => foldTB f (f a l ps b) bs

inductive Home (Cond : Type) where
  | none | gpr (r : Nat) | vec (v : Nat) | flag (c : Cond) | slot (s : Nat) (w : SlotWidth)
  deriving Inhabited

/-- Root execution-frequency weight (scaled so branch discounting preserves precision). -/
def baseMult : Nat := 16

def regWeight (ps : List (Nat × Nat)) (r : Nat) : Nat :=
  ps.lfoldl (fun s (r', w) => if Nat.beq r r' then s + w else s) 0

def bestRegPref (xPrefs : List (Nat × Nat)) (xAvoid : List (Nat × Nat) := []) :
    List Nat → Option Nat
  | [] => none
  | r0 :: rs =>
    some (rs.lfoldl (fun (bestR, bestP, bestA) r =>
      let p := regWeight xPrefs r
      let a := regWeight xAvoid r
      let better := Nat.ble (bestP + 1) p || (Nat.beq p bestP && Nat.ble (a + 1) bestA)
      if better then (r, p, a) else (bestR, bestP, bestA))
      (r0, regWeight xPrefs r0, regWeight xAvoid r0)).1

partial def abiIdList {I : Isa} (allGpr : List I.Reg) (allVec : List I.VReg) :
    {ts : List Ty} → Tup (AbiReg I.Reg I.VReg) ts → List (Option (Sum Nat Nat))
  | [], () => []
  | _ :: _, (.gpr r, locs) => some (.inl (allGpr.idxOf r)) :: abiIdList allGpr allVec locs
  | _ :: _, (.vec v, locs) => some (.inr (allVec.idxOf v)) :: abiIdList allGpr allVec locs

partial def tupArgsToList : {ts : List Ty} → Tup (Arg VNat) ts → List (Option Nat)
  | [], () => []
  | _ :: _, (.var x, as) => some x :: tupArgsToList as
  | _ :: _, (.imm _, as) => none :: tupArgsToList as

partial def tupSymArgs (I : Isa) : {ts : List Ty} → Tup (Arg VNat) ts → List (Option SymArg)
  | [], () => []
  | t :: _, (a, as) => toSymArg I t a :: tupSymArgs I as

/-! ## Operand Affinity & `VariantHint.disp` Probing -/

/-- Whether an `OpCode` is an integer bitvector comparison yielding `bool`. -/
def isCmpBitsCode {sig ts : List Ty} : OpCode sig ts → Bool
  | .cmp _ (.bits _) .bool _ => true
  | _ => false

/-- Whether `op.code` is a comparison whose operand `I` may fold from a stack slot. -/
def isFoldCmpCode (I : Isa) {sig ts : List Ty} : OpCode sig ts → Bool
  | .cmp _ (.bits n) .bool _ => I.supportsCmpMem (.bits n)
  | _ => false

def isDirectSlotWidth : SlotWidth → Bool
  | .w64 | .w128 | .w256 => true
  | .w512 => false

private partial def tupArgVarAt : {sig : List Ty} → Nat → Tup (Arg VNat) sig → Option Nat
  | [], _, () => none
  | _ :: _, 0, (.var x, _) => some x
  | _ :: _, 0, (.imm _, _) => none
  | _ :: _, k + 1, (_, as) => tupArgVarAt k as

private def opAffClass {sig ts : List Ty} : OpCode sig ts → UInt8
  | .copy _ | .declassify _ | .zext _ _ | .sext _ _ | .trunc _ _ | .bitcast _ _ _ => 1
  | .neg _ | .not _ | .bswap _ => 2
  | .shufd _ _ | .fneg _ | .fabs _ | .fsqrt _
  | .sub _ | .shl _ | .lshr _ | .ashr _ | .rotl _ | .rotr _ | .fsub _ | .fdiv _
  | .shufb _ | .alignr _ _ | .blendw _ _ | .insertLane _ _ _ | .perm128 _ _ | .permd _ _
  | .sha256msg1 | .sha256msg2 | .subb _ | .sha256rnds2 => 3
  | .add _ | .mul _ | .and _ | .or _ | .xor _ | .fadd _ | .fmul _ | .addc _ => 4
  | .pcmpMask co _ => if co == .eq || co == .ne then 4 else 3
  | .ternlog _ _ => 5
  | .ffma _ => 6
  | .blend _ _ _ => 7
  | .select _ => 8
  | _ => 0

def firstOpVar {ts : List Ty} (op : Op VNat ts) : Option Nat × Bool :=
  match opAffClass op.code with
  | 1 => match tupArgVarAt 0 op.args with | some a => (some a, true) | none => (none, false)
  | 3 | 4 | 5 | 6 => (tupArgVarAt 0 op.args, false)
  | 7 => (tupArgVarAt 1 op.args, false)
  | _ => (none, false)

/-- Affinity candidates `(srcVar, weightFactor)` for `op`'s primary output `d0`, giving priority
to dying first operands on 2-address ops and dying commutative/`select` operands. -/
def opAffVars {ts : List Ty} (op : Op VNat ts) (la : List Nat) : List (Nat × Nat) :=
  let addDead (ao : Option Nat) (w : Nat) (acc : List (Nat × Nat)) :=
    match ao with | some x => if !natMem x la then (x, w) :: acc else acc | none => acc
  match opAffClass op.code with
  | 1 => match tupArgVarAt 0 op.args with
    | some a => if !natMem a la then [(a, 12)] else [(a, 6)]
    | none => []
  | 2 | 3 => addDead (tupArgVarAt 0 op.args) 8 []
  | 4 => addDead (tupArgVarAt 0 op.args) 8 (addDead (tupArgVarAt 1 op.args) 6 [])
  | 5 => addDead (tupArgVarAt 0 op.args) 8
    (addDead (tupArgVarAt 1 op.args) 6 (addDead (tupArgVarAt 2 op.args) 6 []))
  | 6 => addDead (tupArgVarAt 2 op.args) 12 []
  | 7 => addDead (tupArgVarAt 1 op.args) 8 (addDead (tupArgVarAt 2 op.args) 6 [])
  | 8 => addDead (tupArgVarAt 1 op.args) 6 (addDead (tupArgVarAt 2 op.args) 6 [])
  | _ => []

/-- Preferred source var for `allocDefs` (first dead operand in `opAffVars`, or `firstOpVar`). -/
def prefOpVar {ts : List Ty} (op : Op VNat ts) (la : List Nat) : Option Nat :=
  (opAffVars op la).head?.map Prod.fst <|> (firstOpVar op).1

/-- Variant of `prefOpVar` skipping slot operands kept directly in memory (`noLoadOps`). -/
def prefOpVarSkip {ts : List Ty} (op : Op VNat ts) (la skip : List Nat) : Option Nat :=
  let vs := (opAffVars op la).lfilterMap fun (x, _) => if natMem x skip then none else some x
  vs.head? <|> ((firstOpVar op).1.filter (!natMem · skip))

/-- Probe whether `VariantHint.disp` produces strictly fewer directives than `.default` for an
`add`/`sub` immediate with distinct src/dst registers (e.g. x64 `lea` vs `mov; add`). -/
def tryDispHint (I : Isa) (r0 r1 : I.Reg) {ts : List Ty} (op : Op VNat ts)
    (rd : I.Reg) (ra? : Option I.Reg) : Option VariantHint :=
  if ra? == some rd then none
  else
    let { sig := _, code, args } := op
    let probe {w : Nat} (c : OpCode [.bits w, .bits w] [.bits w])
        (pas : Tup (PArg I.Reg I.VReg I.Cond) [.bits w, .bits w]) (off : Int64) :
        Option VariantHint :=
      match I.gpr.op c pas (.gpr r1, ()) (.disp off), I.gpr.op c pas (.gpr r1, ()) .default with
      | some (c1, _), some (c0, _) => if Nat.blt c1.length c0.length then some (.disp off) else none
      | _, _ => none
    match code, args with
    | .add (.bits w), (.var _, .imm cb, ()) =>
      if Nat.beq w 64 || Nat.beq w 32 then
        probe (.add (.bits w)) (.gpr r0, .imm cb, ()) (Int64.ofBitVec (cb.signExtend 64))
      else none
    | .add (.bits w), (.imm ca, .var _, ()) =>
      if Nat.beq w 64 || Nat.beq w 32 then
        probe (.add (.bits w)) (.imm ca, .gpr r0, ()) (Int64.ofBitVec (ca.signExtend 64))
      else none
    | .sub (.bits w), (.var _, .imm cb, ()) =>
      if Nat.beq w 64 || Nat.beq w 32 then
        probe (.sub (.bits w)) (.gpr r0, .imm cb, ()) (Int64.ofBitVec (-(cb.signExtend 64)))
      else none
    | _, _ => none

def opImmSrcVar {ts : List Ty} (op : Op VNat ts) : Option Nat :=
  let { sig := _, code, args } := op
  match code, args with
  | .add (.bits _), (.var a, .imm _, ()) | .add (.bits _), (.imm _, .var a, ())
  | .sub (.bits _), (.var a, .imm _, ()) => some a
  | _, _ => none

/-! ## Spill Configuration and Allocation Context -/

/-- `Spill.Cfg` heuristic switches (untrusted: `Rega.lowerFn` re-checks every hint). `sink` defers
slot-home spill stores past straight-line code and into `jnz` arms; `joinGuard` keeps hot join
parameters out of slot-direct `Entry.ploc`; `cacheHint` gives a spilled variable a soft register
that later-colored interfering variables avoid; `regEntry` lets a block take a spilled live-in
in the register its predecessors hold it in; `armEvict` lets a variable that would be spilled keep
a register outside `jnz` arms (and, with `armLoops`, loops) where it is unused, evicting it on
entry (`armX`, on by default, extends this to call-crossing variables, which are then also split
around their calls). -/
structure Cfg where
  (sink joinGuard cacheHint regEntry : Bool := true)
  (armEvict armLoops : Bool := true)
  (armX : Bool := true)
  (backEdgeCoal immMoviDedup : Bool := true)
  (loopRegIn : Bool := true) (coldNest : Bool := false)
  (costPrio : Bool := false) (dfKeep : Bool := false) (joinCoal : Bool := true)

/-- Baseline configuration (all `Spill.Cfg` switches off), for ablation and regression tests. -/
def Cfg.legacy : Cfg :=
  { sink := false, joinGuard := false, cacheHint := false, regEntry := false, armEvict := false,
    backEdgeCoal := false, immMoviDedup := false, loopRegIn := false, coldNest := false,
    costPrio := false, dfKeep := false, joinCoal := false }

/-- A non-trivial `jnz` arm (`key = 2 * ip + 1` for the then-arm, `2 * ip` for the else-arm):
its ip interval `[lo, hi)` (arms are contiguous in `Tree.ofFn` numbering), entry weight `w`,
live-in variables, labels declared inside it, and the jumps leaving it as
`(ip, target, weight, args)`. -/
structure ArmInfo where
  (key lo hi w : Nat)
  (liveIn blocks : List Nat)
  (exits : List (Nat × Nat × Nat × List Nat))
  deriving Inhabited

/-- Allocation context. Besides the target and liveness tables: `brW` maps a `jnz` to its
`(mult, multThen, multElse)` weights, `jmpW` a jump to its weight and `inW` a label to the summed
weight of its incoming jumps (all from `gather`); `hintT` maps a slot-homed variable to its
`(cache register, weight)` hint (from coloring); `regIn` lists, per label, the slot-homed
live-ins taken in a register as `(var, reg, alsoInSlot)`; `opt` selects the optimistic emission
pass that only gathers the predecessor statistics for `regIn`. -/
structure Ctx (I : Isa) where
  (allGpr : List I.Reg) (allVec : List I.VReg) (gReg : Trie I.Reg) (vReg : Trie I.VReg)
  (nGpr nVec : Nat) (gAlloc csIds vAlloc : List Nat) (gScr vScr : Option Nat)
  (cross loops : Trie Bool) (loopReach : Trie (List Nat)) (banks : Trie Bank)
  (flagHome : Trie I.Cond) (bparams lTrie : Trie (List Nat))
  (addrDeps : Trie (List Nat) := .empty)
  (isLeaf : Bool := false)
  (rmwDeps : Trie (List Nat) := .empty)
  (regionReused : Trie (List Nat) := .empty)
  (cfg : Cfg := {})
  (csCost : Nat := 2 * baseMult)
  (brW : Trie (Nat × Nat × Nat) := .empty)
  (hintT : Trie (Nat × Nat) := .empty)
  (jmpW inW : Trie Nat := .empty)
  (regIn : Trie (List (Nat × Nat × Bool)) := .empty)
  (evIn : Trie (List Nat) := .empty)
  (opt : Bool := false)
  (r0? : Option I.Reg := none)
  (zextElide : Trie Nat := .empty)
  (blkUses varBlks forceEv : Trie (List Nat) := .empty)
  (blkEdges : List (Nat × Nat × Nat × List Nat) := [])
  (armList : List ArmInfo := [])
  (armT : Trie ArmInfo := .empty)
  (varExt : Trie (Nat × Nat) := .empty)
  (useIps armEvAt : Trie (List Nat) := .empty)
  (ipW : Trie Nat := .empty)
  (foldIps : Trie Unit := .empty)
  (latchIps : Trie Bool := .empty)
  (latchPrefs : Trie (List (Nat × Nat)) := .empty)
  (blkLoops : Trie (List Nat) := .empty)
  (blkZ32 : Trie (Trie Bool) := .empty)
  (distinctOps : Trie (Nat × List Nat) := .empty)
  (mulxReg? : Option Nat := none)
  (mulxVariant : Trie VariantHint := .empty)

def isEagerBk (bk : Trie (Nat × SlotWidth × Bool)) (x : Nat) : Bool :=
  match bk.find? x with | some (_, _, e) => e | none => false


@[noinline] def isSelectOpCode {sig ts : List Ty} : OpCode sig ts → Bool
  | .select _ => true
  | _ => false

@[noinline] def addSegUseW (mult : Nat) (isSel : Bool) (uses seen : List Nat)
    (ws : List (Nat × List Nat)) : List (Nat × List Nat) × List Nat :=
  if uses.isEmpty then (ws, seen)
  else if !isSel then
    let fresh := uses.lfilter (!natMem · seen)
    ((mult, uses) :: ws, fresh ++ seen)
  else
    let (fresh, rep) := uses.partition (!natMem · seen)
    let ws1 := if fresh.isEmpty then ws else (mult, fresh) :: ws
    let ws2 := if rep.isEmpty then ws1 else (max 1 (mult / 4), rep) :: ws1
    (ws2, fresh ++ seen)

/-- Boost weights of foldable compare operands live into deeply nested (`>= 3`) non-subloop
headers so they prefer callee-saved GPRs over stack-slot memory compares on x86-64. -/
@[noinline] def hdrUseMult {I : Isa} (c : Ctx I) (hotVars? : Option (Std.HashSet Nat))
    (lps : List Nat) (mult : Nat) (xs : List Nat) : Nat :=
  match hotVars? with
  | none => mult
  | some hs =>
    if I.supportsCmpMem i64 && Nat.ble 3 lps.length && c.cfg.loopRegIn &&
        c.cfg.backEdgeCoal && xs.lany hs.contains then
      min (mult + mult / 2) 160000
    else mult

partial def emitParMovesAux {α β : Type} (mkMov : α → α → β) (toR : Nat → α) (scrOpt : Option Nat) :
    Nat → List (Nat × Nat) → List β → List β
  | 0, _, acc | _, [], acc => acc.reverse
  | fuel + 1, pend, acc =>
    match pend.find? fun (d, _) => pend.lall fun (_, s) => !Nat.beq s d with
    | some (d, s) =>
      let pend' := pend.lfilter fun p => !(Nat.beq p.1 d && Nat.beq p.2 s)
      emitParMovesAux mkMov toR scrOpt fuel pend'
        (if Nat.beq d s then acc else mkMov (toR d) (toR s) :: acc)
    | none =>
      match pend, scrOpt with
      | (d, s) :: rest, some tmp =>
        if Nat.beq d s then emitParMovesAux mkMov toR scrOpt fuel rest acc
        else
          let rest' := rest.lmap fun (d', s') => (d', if Nat.beq s' d then tmp else s')
          emitParMovesAux mkMov toR scrOpt fuel ((d, s) :: rest') (mkMov (toR tmp) (toR d) :: acc)
      | pend, none => acc.reverseAux (pend.lmap fun (d, s) => mkMov (toR d) (toR s))
      | [], _ => acc.reverse

def emitParMoves {α β : Type} (mkMov : α → α → β) (toR : Nat → α) (scrOpt : Option Nat)
    (pend : List (Nat × Nat)) : List β :=
  let pend := pend.lfilter fun (d, s) => !Nat.beq d s
  emitParMovesAux mkMov toR scrOpt (2 * pend.length + 2) pend []

def gprHomes {C : Type} (home : Trie (Home C)) (xs : List Nat) : List Nat :=
  xs.lfilterMap fun x => match home.getD x .none with | .gpr r => some r | _ => none
def vecHomes {C : Type} (home : Trie (Home C)) (xs : List Nat) : List Nat :=
  xs.lfilterMap fun x => match home.getD x .none with | .vec v => some v | _ => none
def freshReg (cands busy : List Nat) : Option Nat := cands.lfind? (!natMem · busy)

/-- Pick a free register, preferring registers not currently caching a spilled variable, then
registers not holding a deferred spill store (`keep`). -/
def freshRegAvoid (cands busy cached : List Nat) (keep : List Nat := []) : Option Nat :=
  freshReg (cands.lfilter (!natMem · cached)) busy <|>
    freshReg (cands.lfilter (!natMem · keep)) busy <|> freshReg cands busy

/-- Emitted hints; `cin` collects, in an optimistic pass, one `(label, var, reg, deferred,
weight)` record per jump and slot-homed variable that reaches the target cached in `reg`. -/
structure EmitSt (I : Isa) where
  (dest : Trie I.Loc := .empty) (entry : Trie (Entry I.Reg I.VReg I.Cond) := .empty)
  (pre : Trie (PreStep I.Reg I.VReg I.Cond) := .empty)
  (variant : Trie VariantHint := .empty) (usedCs : List Nat := [])
  (cin : List (Nat × Nat × Nat × Bool × Nat) := [])
  (evArr : List (Nat × Nat × Bool × Bool × Nat) := [])
  (latchArr : List (Nat × Nat × Nat) := [])

/-- Moves pending from the previous node: stores of slot-homed or eager-split arrivals
`(x, slot, reg)` and register-to-register arrival moves `(x, home, arrival)`, per bank; `gDf`
holds deferred slot-home stores `(x, slot, reg)` whose value still sits unclobbered in `reg`. -/
structure Pend where
  gSt : List (Nat × Nat × Nat) := []
  gDf : List (Nat × Nat × Nat) := []
  vSt : List (Nat × Nat × SlotWidth × Nat) := []
  vDf : List (Nat × Nat × SlotWidth × Nat) := []
  gRg : List (Nat × Nat × Nat) := []
  vRg : List (Nat × Nat × Nat) := []

/-- Sort maximal contiguous runs of pairwise non-overlapping scalar stack stores (`.st s r`)
and pairwise distinct-destination scalar stack loads (`.ld d s`) by ascending slot index `s`.
Unlocks adjacent `[sp, #8*k]` `STP`/`LDP` pairing on AArch64 with zero instruction-count or
byte-size impact on x86-64. -/
partial def sortParSlotMoves {I : Isa} (mvs : List I.Move) : List I.Move :=
  let flushSt (sts : List (Nat × I.Reg)) : List I.Move :=
    (sts.reverse.mergeSort fun a b => Nat.ble a.1 b.1).lmap fun (s, r) => .st s r
  let flushLd (lds : List (I.Reg × Nat)) : List I.Move :=
    (lds.reverse.mergeSort fun a b => Nat.ble a.2 b.2).lmap fun (d, s) => .ld d s
  let rec go : List I.Move → List (Nat × I.Reg) → List (I.Reg × Nat) → List I.Move → List I.Move
    | [], sts, lds, acc =>
      acc.reverse ++ flushSt sts ++ flushLd lds
    | .st s r :: rest, sts, lds, acc =>
      if lds.isEmpty && !(sts.lany fun (s', _) => Nat.beq s' s) then
        go rest ((s, r) :: sts) [] acc
      else
        go rest [(s, r)] [] ((flushLd lds).reverse ++ (flushSt sts).reverse ++ acc)
    | .ld d s :: rest, sts, lds, acc =>
      if sts.isEmpty && !(lds.lany fun (d', _) => d' == d) then
        go rest [] ((d, s) :: lds) acc
      else
        go rest [] [(d, s)] ((flushLd lds).reverse ++ (flushSt sts).reverse ++ acc)
    | mv :: rest, sts, lds, acc =>
      go rest [] [] (mv :: ((flushLd lds).reverse ++ (flushSt sts).reverse ++ acc))
  go mvs [] [] []

def recordPre {I : Isa} (ip : Nat) (clr : Bool) (mvs : List I.Move)
    (pre : Trie (PreStep I.Reg I.VReg I.Cond)) : Trie (PreStep I.Reg I.VReg I.Cond) :=
  if !clr && mvs.isEmpty then pre else pre.insert ip ⟨clr, sortParSlotMoves mvs⟩

/-- Split-variable moves: backup stores (`save`) or reloads of `xs` between home and backup. -/
def splitMoves {I : Isa} (c : Ctx I) (home : Trie (Home I.Cond))
    (bk : Trie (Nat × SlotWidth × Bool)) (save : Bool) (xs : List Nat) : List I.Move :=
  xs.lfilterMap fun x => (bk.find? x).bind fun (b, w, _) =>
    match home.getD x .none with
    | .gpr r => let g := c.gReg.getD r I.frame.sp; some (if save then .st b g else .ld g b)
    | .vec v => (c.vReg.find? v).map fun vr => if save then .vst w b vr else .vld w vr b
    | _ => none

/-- Registers overwritten by `splitMoves ... false xs` (reloads). -/
def splitReloadRegs {C : Type} (home : Trie (Home C)) (xs : List Nat) : List Nat × List Nat :=
  xs.lfoldl (fun (gs, vs) x =>
    match home.getD x .none with
    | .gpr r => (r :: gs, vs)
    | .vec v => (gs, v :: vs)
    | _ => (gs, vs)) ([], [])

/-- Estimated weighted cost (spill stores plus edge-block jumps) of deferring the slot store of
`x` into a tree of execution weight `w`; `arm` marks a direct `jnz` arm. Register clobbers are
ignored: a clobber only moves the store, it never adds one. -/
partial def sinkCost {I : Isa} (c : Ctx I) (x : Nat) : Nat → Bool → Tree → Nat
  | w, _, .let_ _ _ _ _ _ k | w, _, .load _ _ _ _ _ k | w, _, .store _ _ _ _ _ k
  | w, _, .skip _ _ k => if natMem x k.lv then sinkCost c x w false k else 0
  | w, _, .call _ _ _ _ _ _ _ k => if natMem x k.lv then w else 0
  | w, _, .jnz _ ip _ _ t e =>
    let (m, mT, mE) := c.brW.getD ip (w, w, w)
    let cT := if natMem x t.lv then sinkCost c x mT true t else 0
    let cE := if natMem x e.lv then sinkCost c x mE true e else 0
    min m (cT + cE)
  | w, arm, .jump _ _ j _ _ =>
    if natMem x (c.lTrie.getD j []) &&
        !((c.regIn.getD j []).lany fun (y, _, inS) => Nat.beq y x && !inS) then
      if arm then 2 * w else w
    else 0
  | w, arm, .group _ _ k => sinkCost c x w arm k
  | _, _, .ret .. | _, _, .exit .. | _, _, .stop _ => 0

/-- True when `t` is a direct `.jump` terminator. -/
partial def isJumpTerm : Tree → Bool
  | .jump .. => true
  | _ => false

/-- Sink the deferred store of `x` into the arms of `jnz ip` iff that is estimated strictly
cheaper than storing before the branch. -/
private def sinkOk {I : Isa} (c : Ctx I) (ip : Nat) (t e : Tree) (x : Nat) : Bool :=
  c.opt || match c.brW.find? ip with
  | some (m, mT, mE) =>
    let inT := natMem x t.lv
    let inE := natMem x e.lv
    let rawT := if inT then sinkCost c x mT true t else 0
    let rawE := if inE then sinkCost c x mE true e else 0
    let oneSide := !inT || !inE
    let bothJmp := oneSide && isJumpTerm t && isJumpTerm e
    let cT := if bothJmp then min mT rawT else rawT
    let cE := if bothJmp then min mE rawE else rawE
    let pen :=
      if oneSide && (isJumpTerm t || Nat.blt mE mT) then 0
      else match e with | .jump .. => if Nat.ble 1 cE then mT else 0 | _ => 0
    Nat.blt (cT + cE + pen) m
  | none => false

/-- Emit (prepend) the deferred stores selected by `p`; return the moves and the rest. All
deferred registers are intact at `PreStep` entry, so prepending is always sound. -/
private def flushDf {I : Isa} (c : Ctx I) (p : Nat × Nat × Nat → Bool) (mvs : List I.Move)
    (df : List (Nat × Nat × Nat)) : List I.Move × List (Nat × Nat × Nat) :=
  match df.lfilter p with
  | [] => (mvs, df)
  | fl =>
    let srEq (a b : Nat × Nat × Nat) := Nat.beq a.2.1 b.2.1 && Nat.beq a.2.2 b.2.2
    let uniq := fl.lfoldl (fun acc e => if acc.lany (srEq e) then acc else e :: acc) []
    ((uniq.reverse.lmap fun (_, s, r) => .st s (c.gReg.getD r I.frame.sp)) ++ mvs,
     df.lfilter fun e => !fl.lany (srEq e))

private def flushVDf {I : Isa} (c : Ctx I) (p : Nat × Nat × SlotWidth × Nat → Bool)
    (mvs : List I.Move) (vdf : List (Nat × Nat × SlotWidth × Nat)) :
    List I.Move × List (Nat × Nat × SlotWidth × Nat) :=
  match vdf.lfilter p with
  | [] => (mvs, vdf)
  | fl =>
    let swvEq (a b : Nat × Nat × SlotWidth × Nat) :=
      Nat.beq a.2.1 b.2.1 && slotWidthEq a.2.2.1 b.2.2.1 && Nat.beq a.2.2.2 b.2.2.2
    let uniq := fl.lfoldl (fun acc e => if acc.lany (swvEq e) then acc else e :: acc) []
    ((uniq.reverse.lfilterMap fun (_, s, w, v) => (c.vReg.find? v).map (.vst w s)) ++ mvs,
     vdf.lfilter fun e => !fl.lany (swvEq e))

/-- `PreStep` moves + updated straight-line spilled-operand register caches `(gCache', vCache')`
+ deferred slot-home stores (`gDf'`, `vDf'`). -/
def buildPre {I : Isa} (c : Ctx I) (home : Trie (Home I.Cond)) (usedCs : List Nat)
    (ipLive liveAfter ops : List Nat) (pd : Pend) (extra : List I.Move)
    (extraWG extraWV : List Nat) (gCache vCache : List (Nat × Nat))
    (noLoadOps : List Nat := []) (evAfter : List Nat := []) :
    List I.Move × List (Nat × Nat) × List (Nat × Nat) ×
      List (Nat × Nat × Nat) × List (Nat × Nat × SlotWidth × Nat) :=
  let gOf (r : Nat) := c.gReg.getD r I.frame.sp
  let wG := pd.gRg.lmap fun (_, d, _) => d
  let wV := pd.vRg.lmap fun (_, d, _) => d
  let clobG := wG ++ extraWG
  let clobV := wV ++ extraWV
  let isSlotHome (x : Nat) : Bool :=
    match home.getD x .none with | .slot _ _ => true | _ => false
  let cand := if c.cfg.sink then (pd.gSt.lfilter fun (x, _, _) => isSlotHome x) ++ pd.gDf else []
  let pdG := if c.cfg.sink then pd.gSt.lfilter fun (x, _, _) => !isSlotHome x else pd.gSt
  let candDf := cand.lfilter fun (x, _, r) => natMem x liveAfter && !natMem r clobG
  let keepGSt := (pdG.lfilter fun (x, _, r) => natMem x liveAfter || natMem r clobG) ++
    cand.lfilter fun (x, _, r) => natMem x ipLive && natMem r clobG
  let inCache (gc : List (Nat × Nat)) (e : Nat × Nat × Nat) : Bool :=
    gc.lany fun (y, r') => Nat.beq y e.1 && Nat.beq r' e.2.2
  let candV :=
    if c.cfg.sink then (pd.vSt.lfilter fun (x, _, _, _) => isSlotHome x) ++ pd.vDf else []
  let pdV := if c.cfg.sink then pd.vSt.lfilter fun (x, _, _, _) => !isSlotHome x else pd.vSt
  let candVDf := candV.lfilter fun (x, _, _, v) => natMem x liveAfter && !natMem v clobV
  let keepVSt := (pdV.lfilter fun (x, _, _, v) => natMem x liveAfter || natMem v clobV) ++
    candV.lfilter fun (x, _, _, v) => natMem x ipLive && natMem v clobV
  let inVCache (vc : List (Nat × Nat)) (e : Nat × Nat × SlotWidth × Nat) : Bool :=
    vc.lany fun (y, v') => Nat.beq y e.1 && Nat.beq v' e.2.2.2
  let gStMvs : List I.Move := keepGSt.lmap fun (_, s, r) => .st s (gOf r)
  let vStMvs : List I.Move :=
    keepVSt.lfilterMap fun (_, s, w, v) => (c.vReg.find? v).map (.vst w s)
  let gRegMvs : List I.Move :=
    emitParMoves Move.mov gOf c.gScr (pd.gRg.lmap fun (_, d, s) => (d, s))
  let vW := pd.vRg.lfoldl (fun w (x, _, _) => maxSlotWidth w (c.banks.getD x .gpr).slotWidth) .w64
  let vRegMvs : List I.Move := match c.vReg.find? 0 with
    | none => []
    | some v0 =>
      emitParMoves (Move.vmov vW) (fun i => c.vReg.getD i v0) c.vScr
        (pd.vRg.lmap fun (_, d, s) => (d, s))
  let baseMvs := gStMvs ++ vStMvs ++ gRegMvs ++ vRegMvs ++ extra
  let gCache0 := gCache.lfilter fun (x, r) => natMem x ipLive && !natMem r clobG
  let vCache0 := vCache.lfilter fun (x, v) => natMem x ipLive && !natMem v clobV
  let gCache1 := pd.gSt.lfoldl (fun gc (x, _, r) =>
    if isSlotHome x && natMem x ipLive && !natMem r clobG then
      (x, r) :: gc.lfilter fun (_, r') => !Nat.beq r' r
    else gc) gCache0
  let vCache1 := pd.vSt.lfoldl (fun vc (x, _, _, v) =>
    if isSlotHome x && natMem x ipLive && !natMem v clobV then
      (x, v) :: vc.lfilter fun (_, v') => !Nat.beq v' v
    else vc) vCache0
  let needOps := ops.lfilter (!natMem · noLoadOps)
  if !(needOps.lany isSlotHome) then
    let (mvs1, keptG) := flushDf c (!inCache gCache1 ·) baseMvs candDf
    let (mvs, keptV) := flushVDf c (!inVCache vCache1 ·) mvs1 candVDf
    (mvs, gCache1, vCache1, keptG, keptV)
  else
    let ipNotEv := if evAfter.isEmpty then ipLive else ipLive.lfilter (!natMem · evAfter)
    let initGB := gprHomes home ipNotEv ++
      gCache1.lfilterMap fun (x, r) => if natMem x ops then some r else none
    let initVB := vecHomes home ipNotEv ++
      vCache1.lfilterMap fun (x, v) => if natMem x ops then some v else none
    let (_, _, gc', vc', ldRev) := ops.lfoldl (fun (gb, vb, gc, vc, mvs) x =>
      match home.getD x .none with
      | .slot s w =>
        if (c.banks.getD x .gpr).isVec then
          if vc.lany (fun (y, _) => Nat.beq y x) then (gb, vb, gc, vc, mvs)
          else
            let cachedV := vc.lmap Prod.snd
            match (freshRegAvoid c.vAlloc vb cachedV (candVDf.lmap (·.2.2.2))).bind fun v =>
                (c.vReg.find? v).map (v, ·) with
            | some (v, vr) =>
              let vc1 := (x, v) :: vc.lfilter fun (_, v') => !Nat.beq v' v
              (gb, v :: vb, gc, vc1, .vld w vr s :: mvs)
            | none => (gb, vb, gc, vc, mvs)
        else
          if gc.lany (fun (y, _) => Nat.beq y x) then (gb, vb, gc, vc, mvs)
          else if natMem x noLoadOps then (gb, vb, gc, vc, mvs)
          else
            let cachedG := gc.lmap Prod.snd
            let hReg? := (c.hintT.find? x).bind fun (rh, _) =>
              if (Nat.ble (rh + 1) c.nGpr || natMem rh usedCs) &&
                  !natMem rh gb && !natMem rh cachedG then some rh else none
            let rCand := hReg? <|>
              freshRegAvoid (c.gAlloc ++ usedCs) gb cachedG (candDf.lmap (·.2.2))
            match rCand with
            | some r =>
              let gc1 := (x, r) :: gc.lfilter fun (_, r') => !Nat.beq r' r
              (r :: gb, vb, gc1, vc, .ld (gOf r) s :: mvs)
            | none => (gb, vb, gc, vc, mvs)
      | _ => (gb, vb, gc, vc, mvs)) (initGB, initVB, gCache1, vCache1, [])
    let (mvs1, keptG) := flushDf c (!inCache gc' ·) (baseMvs ++ ldRev.reverse) candDf
    let (mvs, keptV) := flushVDf c (!inVCache vc' ·) mvs1 candVDf
    (mvs, gc', vc', keptG, keptV)

def allocDefs {I : Isa} (c : Ctx I) (home : Trie (Home I.Cond))
    (bk : Trie (Nat × SlotWidth × Bool)) (usedCs : List Nat) (defs la : List Nat)
    (prefVar? : Option Nat) (cachedGPairs : List (Nat × Nat)) (cachedV : List Nat)
    (dest : Trie I.Loc) (evAfter : List Nat := []) (dfRegs : List Nat := []) :
    Trie I.Loc × List (Nat × Nat × Nat) × List (Nat × Nat × SlotWidth × Nat) ×
      List Nat × List Nat :=
  let gOf (r : Nat) := c.gReg.getD r I.frame.sp
  let cachedG := cachedGPairs.lfilterMap fun (y, r) => if natMem y la then some r else none
  let keepG := if c.cfg.dfKeep then dfRegs else []
  let pickG (gb sibG : List Nat) (pref : Option Nat) :=
    pref.filter (!natMem · sibG) <|> freshRegAvoid (c.gAlloc ++ usedCs) gb cachedG keepG <|>
      c.gAlloc.lfind? (!natMem · sibG) <|> c.gAlloc.head?
  let pickV (vb sibV : List Nat) (pref : Option Nat) :=
    pref.filter (!natMem · sibV) <|> freshRegAvoid c.vAlloc vb cachedV <|>
      c.vAlloc.lfind? (!natMem · sibV) <|> c.vAlloc.head?
  let laNotEv := if evAfter.isEmpty then la else la.lfilter (!natMem · evAfter)
  let initGb := gprHomes home (union defs laNotEv)
  let initVb := vecHomes home (union defs laNotEv)
  let initSibG := gprHomes home defs
  let initSibV := vecHomes home defs
  let (dest', _, _, _, _, gSt, vSt, wG, wV) := defs.lfoldl
    (fun (dT, gb, vb, sibG, sibV, gS, vS, wg, wv) x => match home.getD x .none with
      | .flag cc => (dT.insert x (.flag cc), gb, vb, sibG, sibV, gS, vS, wg, wv)
      | .gpr r =>
        let gS' := match bk.find? x with
          | some (b, _, true) => (x, b, r) :: gS | _ => gS
        (dT.insert x (.gpr (gOf r)), r :: gb, vb, r :: sibG, sibV, gS', vS, r :: wg, wv)
      | .vec v =>
        match c.vReg.find? v with
        | some vr =>
          let vS' := match bk.find? x with
            | some (b, w, true) => (x, b, w, v) :: vS | _ => vS
          (dT.insert x (.vec vr), gb, v :: vb, sibG, v :: sibV, gS, vS', wg, v :: wv)
        | none => (dT, gb, vb, sibG, sibV, gS, vS, wg, wv)
      | h =>
        let spill? := match h with | .slot s w => some (s, w) | _ => none
        if (c.banks.getD x .gpr).isVec then
          let pref :=
            if spill?.isSome then prefVar?.bind fun a => match home.getD a .none with
              | .vec va => if Nat.ble (va + 1) c.nVec && !natMem va vb then some va else none
              | _ => none
            else none
          match (pickV vb sibV pref).bind fun v => (c.vReg.find? v).map (v, ·) with
          | some (v, vr) =>
            let vS' := match spill? with | some (s, w) => (x, s, w, v) :: vS | none => vS
            (dT.insert x (.vec vr), gb, v :: vb, sibG, v :: sibV, gS, vS', wg, v :: wv)
          | none => (dT, gb, vb, sibG, sibV, gS, vS, wg, wv)
        else
          let pref :=
            if spill?.isSome then prefVar?.bind fun a =>
              let ra? : Option Nat := match home.getD a .none with
                | .gpr ra => some ra
                | _ =>
                  if natMem a la then none
                  else (cachedGPairs.lfind? fun (y, _) => Nat.beq y a).map Prod.snd
              ra?.filter fun ra =>
                (Nat.ble (ra + 1) c.nGpr || natMem ra usedCs) && !natMem ra gb &&
                  !(cachedGPairs.lany fun (y, r) => Nat.beq r ra && natMem y la)
            else none
          let hintR :=
            if spill?.isSome then (c.hintT.find? x).bind fun (rh, _) =>
              if (Nat.ble (rh + 1) c.nGpr || natMem rh usedCs) && !natMem rh gb &&
                  !(cachedGPairs.lany fun (y, r) => Nat.beq r rh && natMem y la) then some rh
              else none
            else none
          match pickG gb sibG (pref <|> hintR) with
          | some r =>
            let gS' := match spill? with | some (s, _) => (x, s, r) :: gS | none => gS
            (dT.insert x (.gpr (gOf r)), r :: gb, vb, r :: sibG, sibV, gS', vS, r :: wg, wv)
          | none => (dT, gb, vb, sibG, sibV, gS, vS, wg, wv))
    (dest, initGb, initVb, initSibG, initSibV, [], [], [], [])
  (dest', gSt, vSt, wG, wV)

partial def firstFreeSlotMin (k minS : Nat) (forb : List (Nat × Nat)) : Nat :=
  let rec go : Nat → Nat → Nat
    | 0, s => s
    | f + 1, s => if forb.lany fun (s', k') => rangesOverlap s k s' k' then go f (s + 1) else s
  go (forb.length * 8 + 2) minS

def pickPlocs {I : Isa} (c : Ctx I) (home : Trie (Home I.Cond)) (slotOk : Trie Bool)
    (liveL ps usedCs : List Nat) (inRegs : List Nat := [])
    (bk : Trie (Nat × SlotWidth × Bool) := .empty) (minSlot : Nat := 0) :
    List I.Loc × List (Option (Sum Nat Nat)) × List Nat :=
  let gOf (r : Nat) := c.gReg.getD r I.frame.sp
  let slotRange (x : Nat) : Option (Nat × Nat) :=
    match home.getD x .none with
    | .slot s w => some (s, w.slots)
    | _ => (bk.find? x).map fun (s, w, _) => (s, w.slots)
  let initSb := liveL.lfilterMap slotRange ++ ps.lfilterMap fun p =>
    if slotOk.getD p false then match home.getD p .none with
      | .slot s w => if isDirectSlotWidth w then some (s, w.slots) else none | _ => none
    else none
  let (locsRev, idsRev, _, _, _, cs') := ps.lfoldl (fun (ls, ids, gb, vb, sb, cs) p =>
    let pickSlot (w : SlotWidth) :=
      let s := firstFreeSlotMin w.slots minSlot sb
      (.slot s w :: ls, none :: ids, gb, vb, (s, w.slots) :: sb, cs)
    let pickGpr (hr : Option Nat) :=
      let lp := c.latchPrefs.getD p []
      let lr := if lp.isEmpty then none
        else bestRegPref lp [] ((c.gAlloc ++ cs).lfilter (!natMem · gb))
      match lr <|> hr <|> freshReg (c.gAlloc ++ cs) gb with
      | some r => (.gpr (gOf r) :: ls, some (.inl r) :: ids, r :: gb, vb, sb, cs)
      | none => match c.csIds.lfind? (fun r => !natMem r gb && !natMem r cs) with
        | some r => (.gpr (gOf r) :: ls, some (.inl r) :: ids, r :: gb, vb, sb, cs ++ [r])
        | none => pickSlot .w64
    let pickVec :=
      match (freshReg c.vAlloc vb).bind fun v => (c.vReg.find? v).map (v, ·) with
      | some (v, vr) => (.vec vr :: ls, some (.inr v) :: ids, gb, v :: vb, sb, cs)
      | none => pickSlot (c.banks.getD p .gpr).slotWidth
    match home.getD p .none with
    | .flag cc => (.flag cc :: ls, none :: ids, gb, vb, sb, cs)
    | .gpr r => (.gpr (gOf r) :: ls, some (.inl r) :: ids, r :: gb, vb, sb, cs)
    | .vec v => match c.vReg.find? v with
      | some vr => (.vec vr :: ls, some (.inr v) :: ids, gb, v :: vb, sb, cs)
      | none => pickSlot (c.banks.getD p .gpr).slotWidth
    | .slot s w =>
      if (c.banks.getD p .gpr).isVec then
        if isDirectSlotWidth w && slotOk.getD p false then
          (.slot s w :: ls, none :: ids, gb, vb, sb, cs)
        else pickVec
      else if slotWidthEq w .w64 && slotOk.getD p false then
        (.slot s .w64 :: ls, none :: ids, gb, vb, sb, cs)
      else
        let hr := (c.hintT.find? p).bind fun (rh, _) =>
          if (Nat.ble (rh + 1) c.nGpr || natMem rh cs) && !natMem rh gb then some rh else none
        pickGpr hr
    | _ =>
      if (c.banks.getD p .gpr).isVec then pickVec else pickGpr none)
    ([], [], inRegs ++ gprHomes home liveL ++ gprHomes home ps,
      vecHomes home liveL ++ vecHomes home ps, initSb, usedCs)
  (locsRev.reverse, idsRev.reverse, cs')

def pendFromArrivals {C : Type} (home : Trie (Home C)) (bk : Trie (Nat × SlotWidth × Bool))
    (ps : List Nat) (arr : List (Option (Sum Nat Nat))) : Pend :=
  (ps.zip arr).lfoldl (fun pd (x, ao) =>
    match ao, home.getD x .none with
    | some (.inl rA), .gpr rH =>
      let pd := match bk.find? x with
        | some (b, _, true) => { pd with gSt := (x, b, rA) :: pd.gSt }
        | _ => pd
      if Nat.beq rH rA then pd else { pd with gRg := (x, rH, rA) :: pd.gRg }
    | some (.inl rA), .slot s _ => { pd with gSt := (x, s, rA) :: pd.gSt }
    | some (.inr vA), .vec vH =>
      let pd := match bk.find? x with
        | some (b, w, true) => { pd with vSt := (x, b, w, vA) :: pd.vSt }
        | _ => pd
      if Nat.beq vH vA then pd else { pd with vRg := (x, vH, vA) :: pd.vRg }
    | some (.inr vA), .slot s w => { pd with vSt := (x, s, w, vA) :: pd.vSt }
    | _, _ => pd) {}

/-- Emit `PreStep` moves for jump arguments targeting slot-direct block parameters (`.slot s .w64`).
Identity/coalesced slot args emit zero moves; GPR/cached args emit `.st s r`; immediates and
other-slot args materialize through one free non-scratch GPR. -/
def jumpSlotMoves {I : Isa} (c : Ctx I) (home : Trie (Home I.Cond)) (slotOk : Trie Bool)
    (usedCs : List Nat) (lv : List Nat) (j : Nat) {ts : List Ty} (args : Tup (Arg VNat) ts)
    (gCache : List (Nat × Nat)) (bk : Trie (Nat × SlotWidth × Bool) := .empty)
    (vCache : List (Nat × Nat) := []) :
    List I.Move :=
  let ps := c.bparams.getD j []
  let sas := tupSymArgs I args
  let gOf (r : Nat) := c.gReg.getD r I.frame.sp
  let busy := gprHomes home lv ++ gCache.lmap Prod.snd
  let vBusy := vecHomes home lv ++ vCache.lmap Prod.snd
  let cands := c.gAlloc ++ usedCs
  let tmp? := freshReg cands busy
  let vTmp? := (freshReg c.vAlloc vBusy).bind (c.vReg.find? ·)
  let readSlots := (sas.zip ps).lfoldl (fun (acc : List (Nat × Nat)) (sao, p) =>
    match sao with
    | some (.var x) =>
      let isSelfSlot := slotOk.getD p false &&
        match home.getD p .none, home.getD x .none with
        | .slot s w, .slot s' w' => isDirectSlotWidth w && Nat.beq s s' && slotWidthEq w w'
        | _, _ => false
      let inRegOrCache :=
        (match home.getD x .none with | .gpr _ | .vec _ => true | _ => false) ||
        gCache.lany (fun (y, _) => Nat.beq y x) || vCache.lany (fun (y, _) => Nat.beq y x)
      if !isSelfSlot && !inRegOrCache then
        let sr? := match home.getD x .none with
          | .slot s w => some (s, w.slots)
          | _ => (bk.find? x).map fun (s, w, _) => (s, w.slots)
        match sr? with | some r => r :: acc | none => acc
      else acc
    | _ => acc) []
  let slotBlocked (s k : Nat) : Bool :=
    readSlots.lany fun (sx, kx) => rangesOverlap s k sx kx
  let emitImm (mvs : List I.Move) (immRegs : List (BitVec 64 × Nat))
      (s : Nat) (k64 : BitVec 64) : List I.Move × List (BitVec 64 × Nat) :=
    if c.cfg.immMoviDedup then
      match immRegs.lfind? fun (k', _) => k' == k64 with
      | some (_, r) => (mvs ++ [.st s (gOf r)], immRegs)
      | none =>
        let r? := freshReg cands (busy ++ immRegs.lmap Prod.snd) <|> tmp?
        match r? with
        | some tmp =>
          let ir' := (k64, tmp) :: immRegs.lfilter fun (_, r) => !Nat.beq r tmp
          (mvs ++ [.movi (gOf tmp) k64, .st s (gOf tmp)], ir')
        | none => (mvs, immRegs)
    else
      match tmp? with
      | some tmp => (mvs ++ [.movi (gOf tmp) k64, .st s (gOf tmp)], immRegs)
      | none => (mvs, immRegs)
  let (directSts, otherMvs, _) := (sas.zip ps).lfoldl (fun (dsts, mvs, immRegs) (sao, p) =>
    if !slotOk.getD p false then (dsts, mvs, immRegs)
    else match home.getD p .none with
      | .slot s w =>
        if (c.banks.getD p .gpr).isVec then
          if !isDirectSlotWidth w || slotBlocked s w.slots then (dsts, mvs, immRegs)
          else match sao with
          | some (.var x) =>
            match home.getD x .none with
            | .slot s' w' =>
              if Nat.beq s s' && slotWidthEq w w' then (dsts, mvs, immRegs)
              else match (vCache.lfind? fun (y, _) => Nat.beq y x).bind (c.vReg.find? ·.2) with
                | some vr => (dsts ++ [.vst w s vr], mvs, immRegs)
                | none => match vTmp? with
                  | some vt => (dsts, mvs ++ [.vld w' vt s', .vst w s vt], immRegs)
                  | none => (dsts, mvs, immRegs)
            | .vec vx => match c.vReg.find? vx with
              | some vr => (dsts ++ [.vst w s vr], mvs, immRegs)
              | none => (dsts, mvs, immRegs)
            | _ => (dsts, mvs, immRegs)
          | some (.immVec _ c512) =>
            match vTmp? with
            | some vt =>
              if (I.vec.vmovi w vt c512).isSome then
                (dsts, mvs ++ [.vmovi w vt c512, .vst w s vt], immRegs)
              else (dsts, mvs, immRegs)
            | none => (dsts, mvs, immRegs)
          | _ => (dsts, mvs, immRegs)
        else if !slotWidthEq w .w64 || slotBlocked s 1 then (dsts, mvs, immRegs)
        else match sao with
        | some (.var x) =>
          match home.getD x .none with
          | .slot s' .w64 =>
            if Nat.beq s s' then (dsts, mvs, immRegs)
            else match gCache.lfind? (fun (y, _) => Nat.beq y x) with
              | some (_, r) => (dsts ++ [.st s (gOf r)], mvs, immRegs)
              | none => match tmp? with
                | some tmp =>
                  (dsts, mvs ++ [.ld (gOf tmp) s', .st s (gOf tmp)],
                    immRegs.lfilter fun (_, r) => !Nat.beq r tmp)
                | none => (dsts, mvs, immRegs)
          | .gpr r => (dsts ++ [.st s (gOf r)], mvs, immRegs)
          | .flag cc =>
            match tmp? with
            | some tmp =>
              (dsts, mvs ++ [.setcc (gOf tmp) cc, .st s (gOf tmp)],
                immRegs.lfilter fun (_, r) => !Nat.beq r tmp)
            | none => (dsts, mvs, immRegs)
          | _ => (dsts, mvs, immRegs)
        | some (.immBits _ k) =>
          let (mvs', ir') := emitImm mvs immRegs s (k.setWidth 64)
          (dsts, mvs', ir')
        | some (.immBool b) =>
          let (mvs', ir') := emitImm mvs immRegs s (if b then 1#64 else 0#64)
          (dsts, mvs', ir')
        | _ => (dsts, mvs, immRegs)
      | _ => (dsts, mvs, immRegs)) ([], [], [])
  directSts ++ otherMvs

/-- Slot-homed uncached operands that `Rega.trySlotOp` can keep in `[%rsp+off]` directly. -/
private def slotOpNoLoad {I : Isa} (c : Ctx I) (home : Trie (Home I.Cond)) (r0? : Option I.Reg)
    (lv _la : List Nat) (pd : Pend) (rl : List Nat) (gC : List (Nat × Nat))
    (ip nv0 : Nat) {ts : List Ty} (op : Op VNat ts) (reused : List Nat := []) : List Nat :=
  let hasLiveFlag : Bool := lv.lany fun x =>
    match home.getD x .none with | .flag _ => true | _ => false
  if hasLiveFlag || (c.addrDeps.find? ip).isSome || (c.distinctOps.find? ip).isSome then []
  else
    let (rlWG, _) := splitReloadRegs home rl
    let clobG := (pd.gRg.lmap fun (_, d, _) => d) ++ rlWG
    let isSlot (x : Nat) : Bool :=
      match home.getD x .none with | .slot _ .w64 => true | _ => false
    let inCache (x : Nat) : Bool :=
      gC.lany (fun (y, r) => Nat.beq y x && natMem x lv && !natMem r clobG) ||
      pd.gSt.lany fun (y, _, r) => Nat.beq y x && isSlot y && natMem x lv && !natMem r clobG
    let isUncachedSlot (x : Nat) : Bool := isSlot x && !inCache x
    let canFoldCmp (x : Nat) : Bool := isUncachedSlot x && !natMem x reused
    let hasGprAt (x : Nat) : Bool :=
      (match home.getD x .none with | .gpr _ => true | _ => false) || inCache x
    let tryAlu {n : Nat} (isAddSub : Bool) (code : OpCode [.bits n, .bits n] [.bits n])
        (a b : Arg VNat (.bits n)) : List Nat :=
      let aluOk (memRhs : Bool) : Bool := isStdBitWidth n &&
        (r0?.map fun r => (I.gpr.aluMem n code memRhs (.baseDisp I.frame.sp 0) (.gpr r) r).isSome
          ).getD false
      let sameReg (src : Nat) : Bool :=
        match home.getD nv0 .none, home.getD src .none with
        | .gpr rd, .gpr rs => Nat.beq rd rs
        | _, _ => false
      match a, b with
      | .var x, .var y =>
        if isUncachedSlot y && hasGprAt x && aluOk true && (!natMem x _la || sameReg x) then [y]
        else if isUncachedSlot x && hasGprAt y && aluOk false && (!natMem y _la || sameReg y)
          then [x]
        else []
      | .var x, .imm _ =>
        if isUncachedSlot x && aluOk false && (!isAddSub || !natMem x _la) then [x] else []
      | .imm _, .var y =>
        if isUncachedSlot y && aluOk true && (!isAddSub || !natMem y _la) then [y] else []
      | _, _ => []
    let { sig := _, code, args } := op
    match code, args with
    | .cmp co (.bits n) .bool _, (a, b, ()) =>
      let pdProbe? (r : I.Reg) : PDst I.Reg I.VReg I.Cond .bool :=
        match home.getD nv0 .none with | .flag cc => .flag cc | _ => .gpr r
      let cmpOk (co' : CmpOp) : Bool := I.supportsCmpMem (.bits n) && isStdBitWidth n &&
        (r0?.map fun r => (I.gpr.cmpMem co' n (.baseDisp I.frame.sp 0) (.imm 0#n)
          (pdProbe? r)).isSome).getD false
      match a, b with
      | .var x, .var y =>
        if Nat.beq x y then []
        else if canFoldCmp x && cmpOk co && (!natMem x _la || !canFoldCmp y) then [x]
        else if canFoldCmp y && cmpOk co.swap then [y]
        else []
      | .var x, .imm _ => if canFoldCmp x && cmpOk co then [x] else []
      | .imm _, .var y => if canFoldCmp y && cmpOk co.swap then [y] else []
      | _, _ => []
    | .add (.bits n), (a, b, ()) => tryAlu true (.add (.bits n)) a b
    | .sub (.bits n), (a, b, ()) => tryAlu true (.sub (.bits n)) a b
    | .mul (.bits n), (a, b, ()) => tryAlu false (.mul (.bits n)) a b
    | .and (.bits n), (a, b, ()) => tryAlu false (.and (.bits n)) a b
    | .or  (.bits n), (a, b, ()) => tryAlu false (.or  (.bits n)) a b
    | .xor (.bits n), (a, b, ()) => tryAlu false (.xor (.bits n)) a b
    | _, _ => []

/-! Hint emission. Besides pending arrival moves, each path threads `ev` (split variables currently
only in their backup slot), `sv` (split variables whose backup slot holds their value), and
`(gCache, vCache)` (spilled variables whose values remain untouched in registers). -/
@[noinline] private def emitAllocOne {I : Isa} (c : Ctx I) (home : Trie (Home I.Cond))
    (bk : Trie (Nat × SlotWidth × Bool)) (slotOk : Trie Bool) (minSlot : Nat)
    (go : Tree → Pend → List Nat → List Nat → List (Nat × Nat) → List (Nat × Nat) →
      EmitSt I → EmitSt I)
    (l : Nat) (ps : List (Nat × Ty)) (b : Tree) (st : EmitSt I) : EmitSt I :=
    let lv := c.lTrie.getD l []
    let pvars := ps.lmap Prod.fst
    let rin := c.regIn.getD l []
    let evL := c.evIn.getD l []
    let lvNotEv := if evL.isEmpty then lv else lv.lfilter (!natMem · evL)
    let (plocs, pids, cs') :=
      pickPlocs c home slotOk lvNotEv pvars st.usedCs (rin.lmap (·.2.1)) bk minSlot
    let liveL : List (SymArg × I.Loc) := lv.lfoldr (fun x acc =>
      match home.getD x .none with
      | .gpr r =>
        if natMem x evL then
          match bk.find? x with
          | some (sb, sw, _) => (.var x, .slot sb sw) :: acc
          | none => (.var x, .gpr (c.gReg.getD r I.frame.sp)) :: acc
        else
          let acc := match bk.find? x with
            | some (sb, sw, true) => (.var x, .slot sb sw) :: acc | _ => acc
          (.var x, .gpr (c.gReg.getD r I.frame.sp)) :: acc
      | .vec v =>
        match c.vReg.find? v with
        | some vr =>
          let acc := match bk.find? x with
            | some (sb, sw, true) => (.var x, .slot sb sw) :: acc | _ => acc
          (.var x, .vec vr) :: acc
        | none => acc
      | .flag cc => (.var x, .flag cc) :: acc
      | .slot s w =>
        match rin.lfind? fun (y, _, _) => Nat.beq y x with
        | some (_, r, inS) =>
          let acc := if inS then (.var x, .slot s w) :: acc else acc
          (.var x, .gpr (c.gReg.getD r I.frame.sp)) :: acc
        | none => (.var x, .slot s w) :: acc
      | .none => acc) []
    let initSv := union (lv.lfilter (isEagerBk bk)) evL
    let inDf := rin.lfilterMap fun (x, r, inS) =>
      match inS, home.getD x .none with
      | false, .slot s _ => some (x, s, r)
      | _, _ => none
    go b { pendFromArrivals home bk pvars pids with gDf := inDf }
      evL initSv (rin.lmap fun (x, r, _) => (x, r)) []
      { st with entry := st.entry.insert l { live := liveL, ploc := plocs }, usedCs := cs' }

partial def emitAlloc {I : Isa} (c : Ctx I) (home : Trie (Home I.Cond))
    (bk : Trie (Nat × SlotWidth × Bool)) (slotOk clrAt : Trie Bool) (r0 r1 : Option I.Reg)
    (minSlot : Nat := 0) :
    Tree → Pend → List Nat → List Nat → List (Nat × Nat) → List (Nat × Nat) →
    EmitSt I → EmitSt I
  | .let_ lv ip nv0 ts op k, pd, ev, sv, gC, vC, st =>
    let ops := c.addrDeps.getD ip (opVarIds op)
    let rl := ops.lfilter (natMem · ev)
    let evAfter := eraseMany rl ev
    let (rlWG, rlWV) := splitReloadRegs home rl
    let defs := (List.range ts.length).lmap (nv0 + ·)
    let laAfter := eraseMany defs k.lv
    let (mvs0, gC1, vC1, df1, vDf1) := buildPre c home st.usedCs lv laAfter ops pd
      (splitMoves c home bk false rl) rlWG rlWV gC vC [] evAfter
    let zextShare? : Option (Nat × Option Nat) :=
      (c.zextElide.find? ip).bind fun zx =>
        match home.getD zx .none, home.getD nv0 .none with
        | .gpr rx, .gpr ry =>
          if Nat.beq rx ry && (bk.find? zx).isNone && (bk.find? nv0).isNone then some (rx, none)
          else none
        | .slot sx .w64, .slot sy .w64 =>
          if Nat.beq sx sy then
            (gC1.lfind? fun (u, _) => Nat.beq u zx).map fun (_, rx) => (rx, some sy)
          else none
        | _, _ => none
    match zextShare? with
    | some (rx, slotOpt) =>
      let dest := st.dest.insert nv0 (.gpr (c.gReg.getD rx I.frame.sp))
      let { sig := _, code, args := _ } := op
      let isTrunc : Bool := match code with | .trunc _ _ => true | _ => false
      let var' := if isTrunc then st.variant.insert ip .noFlags else st.variant
      let (gSt', df2, gC2) :
          List (Nat × Nat × Nat) × List (Nat × Nat × Nat) × List (Nat × Nat) :=
        match slotOpt with
        | none => ([], df1, gC1.lfilter fun (x, _) => natMem x k.lv)
        | some sy =>
          if c.cfg.sink then
            let df' := if natMem nv0 k.lv then (nv0, sy, rx) :: df1 else df1
            let gc' := (if natMem nv0 k.lv then [(nv0, rx)] else []) ++
              gC1.lfilter fun (x, _) => natMem x k.lv
            ([], df', gc')
          else
            let gS := if natMem nv0 k.lv then [(nv0, sy, rx)] else []
            (gS, df1, gC1.lfilter fun (x, _) => natMem x k.lv)
      let vC2 := vC1.lfilter fun (x, _) => natMem x k.lv
      emitAlloc c home bk slotOk clrAt r0 r1 minSlot k { gSt := gSt', gDf := df2, vDf := vDf1 }
        evAfter sv gC2 vC2
        { st with dest := dest, pre := recordPre ip (clrAt.getD ip false) mvs0 st.pre,
                  variant := var' }
    | none =>
      let noLoad := (slotOpNoLoad c home r0 lv laAfter pd rl gC ip nv0 op
        (c.regionReused.getD ip [])).lfilter (!natMem · (c.regionReused.getD ip []))
      let (mvs0, gC1, vC1, df1, vDf1) :=
        if noLoad.isEmpty then (mvs0, gC1, vC1, df1, vDf1)
        else buildPre c home st.usedCs lv laAfter ops pd
          (splitMoves c home bk false rl) rlWG rlWV gC vC noLoad evAfter
      let prefVar := if (c.distinctOps.find? ip).isSome then none else prefOpVarSkip op k.lv noLoad
      let (dest, gSt', vSt', wG, wV) := allocDefs c home bk st.usedCs defs k.lv
        prefVar gC1 (vC1.lmap Prod.snd) st.dest evAfter (df1.lmap (·.2.2))
      let (mvs1, df2) := flushDf c (natMem ·.2.2 wG) mvs0 df1
      let (mvs, vDf2) := flushVDf c (natMem ·.2.2.2 wV) mvs1 vDf1
      let var' := match r0, r1, st.variant.find? ip, dest.find? nv0 with
        | some a0, some a1, none, some (.gpr rd) =>
          let ra? := (opImmSrcVar op).bind fun a =>
            match home.getD a .none with
            | .gpr ra => some (c.gReg.getD ra I.frame.sp)
            | _ =>
              (gC1.lfind? (fun (y, _) => Nat.beq y a)).map fun (_, ra) => c.gReg.getD ra I.frame.sp
          match tryDispHint I a0 a1 op rd ra? with
          | some vh => st.variant.insert ip vh
          | none => st.variant
        | _, _, _, _ => st.variant
      let gC2 := gC1.lfilter fun (x, r) => natMem x k.lv && !natMem r wG
      let vC2 := vC1.lfilter fun (x, v) => natMem x k.lv && !natMem v wV
      let sv' := union sv (defs.lfilter (isEagerBk bk))
      emitAlloc c home bk slotOk clrAt r0 r1 minSlot k
        { gSt := gSt', vSt := vSt', gDf := df2, vDf := vDf2 }
        evAfter sv' gC2 vC2
        { st with dest := dest, pre := recordPre ip (clrAt.getD ip false) mvs st.pre,
                  variant := var' }
  | .load lv ip x _ a k, pd, ev, sv, gC, vC, st =>
    let ops := c.addrDeps.getD ip (argVarIds a)
    let rl := ops.lfilter (natMem · ev)
    let evAfter := eraseMany rl ev
    let (rlWG, rlWV) := splitReloadRegs home rl
    let laAfter := erase x k.lv
    let (mvs0, gC1, vC1, df1, vDf1) := buildPre c home st.usedCs lv laAfter ops pd
      (splitMoves c home bk false rl) rlWG rlWV gC vC [] evAfter
    let (dest, gSt', vSt', wG, wV) := allocDefs c home bk st.usedCs [x] k.lv none
      gC1 (vC1.lmap Prod.snd) st.dest evAfter (df1.lmap (·.2.2))
    let (mvs1, df2) := flushDf c (natMem ·.2.2 wG) mvs0 df1
    let (mvs, vDf2) := flushVDf c (natMem ·.2.2.2 wV) mvs1 vDf1
    let gC2 := gC1.lfilter fun (y, r) => natMem y k.lv && !natMem r wG
    let vC2 := vC1.lfilter fun (y, v) => natMem y k.lv && !natMem v wV
    let sv' := if isEagerBk bk x then union sv [x] else sv
    emitAlloc c home bk slotOk clrAt r0 r1 minSlot k
      { gSt := gSt', vSt := vSt', gDf := df2, vDf := vDf2 }
      evAfter sv' gC2 vC2
      { st with dest := dest, pre := recordPre ip (clrAt.getD ip false) mvs st.pre }
  | .store lv ip ty v a k, pd, ev, sv, gC, vC, st =>
    let ops := storeVarIds c.addrDeps c.rmwDeps ip v a
    let rl := ops.lfilter (natMem · ev)
    let evAfter := eraseMany rl ev
    let (rlWG, rlWV) := splitReloadRegs home rl
    let (mvs, gC1, vC1, df1, vDf1) := buildPre c home st.usedCs lv k.lv ops pd
      (splitMoves c home bk false rl) rlWG rlWV gC vC [] evAfter
    let (mvs, vC1, vDf2) := match v, vecWidth? I ty with
      | .imm cVal, some w =>
        let lvNotEv := if evAfter.isEmpty then lv else lv.lfilter (!natMem · evAfter)
        let vb := vecHomes home lvNotEv
        let cachedV := vC1.lmap Prod.snd
        match (freshRegAvoid c.vAlloc vb cachedV).bind fun vi =>
            (c.vReg.find? vi).map (vi, ·) with
        | some (vi, vr) =>
          let (mvsF, vDf2) := flushVDf c (Nat.beq ·.2.2.2 vi) mvs vDf1
          (mvsF ++ [Move.vmovi w vr ((toBits ty cVal).setWidth 512)],
            vC1.lfilter fun (p : Nat × Nat) => !Nat.beq p.2 vi, vDf2)
        | none => (mvs, vC1, vDf1)
      | _, _ => (mvs, vC1, vDf1)
    emitAlloc c home bk slotOk clrAt r0 r1 minSlot k { gDf := df1, vDf := vDf2 } evAfter sv
      (gC1.lfilter fun (y, _) => natMem y k.lv) (vC1.lfilter fun (y, _) => natMem y k.lv)
      { st with pre := recordPre ip (clrAt.getD ip false) mvs st.pre }
  | .call lv ip nv0 _ _ bs _ k, pd, ev, sv, gC, vC, st =>
    let defs := (List.range bs.length).lmap (nv0 + ·)
    let laAfter := eraseMany defs k.lv
    -- Callee-saved GPRs in `st.usedCs` survive `.call` without backup save/eviction.
    let isCallClob (x : Nat) : Bool :=
      match home.getD x .none with
      | .gpr r => Nat.blt r c.nGpr || !natMem r st.usedCs
      | .vec _ => true
      | _ => false
    let la := laAfter.lfilter fun x => (bk.find? x).isSome && isCallClob x
    let sav := la.lfilter fun x => !natMem x ev && !natMem x sv
    let (mvs0, gC1, _, df1, vDf1) := buildPre c home st.usedCs lv laAfter [] pd
      (splitMoves c home bk true sav) [] [] gC vC
    let (mvs1, _) := flushDf c (fun _ => true) mvs0 df1
    let (mvs, _) := flushVDf c (fun _ => true) mvs1 vDf1
    let arr := match I.assignRets bs with
      | some locs => abiIdList c.allGpr c.allVec locs | none => []
    let sv' := union (union sv sav) (defs.lfilter (isEagerBk bk))
    let defG := gprHomes home defs
    let gC' := gC1.lfilter fun (y, r) =>
      natMem y laAfter && natMem r st.usedCs && !natMem r defG
    emitAlloc c home bk slotOk clrAt r0 r1 minSlot k (pendFromArrivals home bk defs arr)
      (union ev la) sv' gC' []
      { st with pre := recordPre ip (clrAt.getD ip false) mvs st.pre }
  | .jnz lv ip cx _ t e, pd, ev, sv, gC, vC, st =>
    let rl := if natMem cx ev then [cx] else []
    let ev' := eraseMany rl ev
    let (rlWG, rlWV) := splitReloadRegs home rl
    let laAfter := union t.lv e.lv
    let noLoad := match home.getD cx .none with
      | .slot _ .w64 =>
        if (I.gpr.jnzMem (.baseDisp I.frame.sp 0) false "").isSome then [cx] else []
      | _ => []
    let (mvs0, gC1, vC1, df1, vDf1) := buildPre c home st.usedCs lv laAfter [cx] pd
      (splitMoves c home bk false rl) rlWG rlWV gC vC noLoad ev'
    let (mvs1, df2) := flushDf c (fun d => !sinkOk c ip t e d.1) mvs0 df1
    let (mvs, vDf2) := flushVDf c (fun d => !sinkOk c ip t e d.1) mvs1 vDf1
    -- Arm-scoped eviction: `x` leaves its register on arm entry (stored unless already saved).
    let armEvict (key : Nat) (a : Tree) : List Nat × List (Nat × Nat × Nat) :=
      let xs := (c.armEvAt.getD key []).lfilter fun x => natMem x a.lv && !natMem x ev'
      (xs, xs.lfilterMap fun x =>
        if natMem x sv then none
        else match home.getD x .none, bk.find? x with
          | .gpr r, some (b, _, _) => some (x, b, r)
          | _, _ => none)
    let (xsE, stE) := armEvict (2 * ip) e
    let (xsT, stT) := armEvict (2 * ip + 1) t
    let st1 := emitAlloc c home bk slotOk clrAt r0 r1 minSlot e
      { gDf := df2.lfilter fun (y, _, _) => natMem y e.lv,
        vDf := vDf2.lfilter fun (y, _, _, _) => natMem y e.lv, gSt := stE } (union ev' xsE)
      (union sv xsE)
      (gC1.lfilter fun (y, _) => natMem y e.lv) (vC1.lfilter fun (y, _) => natMem y e.lv)
      { st with pre := recordPre ip (clrAt.getD ip false) mvs st.pre }
    emitAlloc c home bk slotOk clrAt r0 r1 minSlot t
      { gDf := df2.lfilter fun (y, _, _) => natMem y t.lv,
        vDf := vDf2.lfilter fun (y, _, _, _) => natMem y t.lv, gSt := stT } (union ev' xsT)
      (union sv xsT)
      (gC1.lfilter fun (y, _) => natMem y t.lv) (vC1.lfilter fun (y, _) => natMem y t.lv) st1
  | .skip lv ip k, pd, ev, sv, gC, vC, st =>
    let (mvs, gC1, vC1, df1, vDf1) := buildPre c home st.usedCs lv k.lv [] pd [] [] [] gC vC
    emitAlloc c home bk slotOk clrAt r0 r1 minSlot k { gDf := df1, vDf := vDf1 } ev sv gC1 vC1
      { st with pre := recordPre ip (clrAt.getD ip false) mvs st.pre }
  | .jump lv ip j _ args, pd, ev, sv, gC, vC, st =>
    let evJ := c.evIn.getD j []
    let lvJ := c.lTrie.getD j []
    let argIds := tupVarIds args
    let rl := lv.lfilter fun x =>
      natMem x ev && (natMem x argIds || !natMem x evJ)
    let evAfter := eraseMany rl ev
    let lvNotEv := if evAfter.isEmpty then lv else lv.lfilter (!natMem · evAfter)
    let savJ := lvJ.lfilter fun x =>
      (bk.find? x).isSome && natMem x evJ && !natMem x ev && !natMem x sv
    let (rlWG, rlWV) := splitReloadRegs home rl
    let extraMvs := splitMoves c home bk true savJ ++ splitMoves c home bk false rl
    let ps := c.bparams.getD j []
    let as := tupArgsToList args
    let needSlotSt := (as.zip ps).lfilterMap fun (ao, p) =>
      if !slotOk.getD p false then none
      else match ao, home.getD p .none with
        | some x, .slot s w =>
          match home.getD x .none with
          | .slot s' w' =>
            if isDirectSlotWidth w && Nat.beq s s' && slotWidthEq w w' then some x else none
          | _ => none
        | _, _ => none
    let laAfter := union lvJ needSlotSt
    let (mvs1, gC1, vC1, df1, vDf1) := buildPre c home st.usedCs lv laAfter [] pd
      extraMvs rlWG rlWV gC vC [] evAfter
    -- A deferred store survives the jump iff the target takes the variable in a register and
    -- no slot-direct argument move can steal that register as its temporary.
    let tmpSafe := !(ps.lany (slotOk.getD · false)) ||
      (freshReg (c.gAlloc ++ st.usedCs) (gprHomes home lvNotEv ++ gC1.lmap Prod.snd)).isSome
    let rin := c.regIn.getD j []
    let keep (d : Nat × Nat × Nat) : Bool :=
      tmpSafe && !natMem d.1 needSlotSt &&
        rin.lany fun (y, _, inS) => Nat.beq y d.1 && !inS
    let (mvs2, _) := flushDf c (fun d => !keep d) mvs1 df1
    let (mvs0, _) := flushVDf c (fun _ => true) mvs2 vDf1
    let smvs := jumpSlotMoves c home slotOk st.usedCs lvNotEv j args gC1 bk vC1
    let cin := if c.opt then gC1.lfoldl (fun a (y, r) =>
        match home.getD y .none with
        | .slot _ .w64 =>
          if !(c.banks.getD y .gpr).isVec && natMem y lvJ then
            (j, y, r, df1.lany (fun d => Nat.beq d.1 y), c.jmpW.getD ip 0) :: a
          else a
        | _ => a) st.cin else st.cin
    let jw := c.jmpW.getD ip 0
    let evArr := if c.opt then lv.lfoldl (fun a x =>
        if (bk.find? x).isSome && natMem x lvJ then
          (j, x, natMem x ev, !natMem x ev && !natMem x sv, jw) :: a
        else a) st.evArr else st.evArr
    let latchArr := if !c.opt then st.latchArr else
      let lw := (if c.latchIps.getD ip false then 8 else 1) * jw
      (as.zip ps).lfoldl (fun a (ao, p) => match ao with
        | some x =>
          if Nat.beq x p then a
          else
            let r? := match home.getD x .none with
              | .gpr r => some r
              | .slot _ _ => (gC1.lfind? fun (y, _) => Nat.beq y x).map Prod.snd
              | _ => none
            match r? with | some r => (p, r, lw) :: a | none => a
        | none => a) st.latchArr
    { st with
      pre := recordPre ip (clrAt.getD ip false) (mvs0 ++ smvs) st.pre,
      cin := cin, evArr := evArr, latchArr := latchArr }
  | .ret lv ip _ _, pd, _, _, gC, vC, st | .exit lv ip _ _ _, pd, _, _, gC, vC, st =>
    let (mvs, _, _, _, _) := buildPre c home st.usedCs lv [] [] pd [] [] [] gC vC
    { st with pre := recordPre ip (clrAt.getD ip false) mvs st.pre }
  | .stop _, _, _, _, _, _, st => st
  | .group _ bs k, pd, ev, sv, gC, vC, st =>
    foldTB (fun s l ps b =>
        emitAllocOne c home bk slotOk minSlot
          (emitAlloc c home bk slotOk clrAt r0 r1 minSlot) l ps b s)
      (emitAlloc c home bk slotOk clrAt r0 r1 minSlot k pd ev sv gC vC st) bs

def emitAllocB {I : Isa} (c : Ctx I) (home : Trie (Home I.Cond))
    (bk : Trie (Nat × SlotWidth × Bool)) (slotOk clrAt : Trie Bool) (r0 r1 : Option I.Reg)
    (minSlot : Nat := 0) (bs : TreeBlocks) (st : EmitSt I) : EmitSt I :=
  foldTB (fun s l ps b =>
    emitAllocOne c home bk slotOk minSlot
      (emitAlloc c home bk slotOk clrAt r0 r1 minSlot) l ps b s) st bs

/-- Weighted uses of `x` in block body `t` (excluding nested `.group` block defs), including
compare/ALU uses that `slotOpNoLoad` would otherwise fold from the stack on every iteration. -/
private partial def blkUseWeight {I : Isa} (c : Ctx I) (x : Nat) : Tree → Nat
  | .let_ _ ip _ _ op k =>
    let w := if natMem x (c.addrDeps.getD ip (opVarIds op)) then c.ipW.getD ip 0 else 0
    w + blkUseWeight c x k
  | .load _ ip _ _ a k =>
    let w := if natMem x (c.addrDeps.getD ip (argVarIds a)) then c.ipW.getD ip 0 else 0
    w + blkUseWeight c x k
  | .store _ ip _ v a k =>
    let w := if natMem x (storeVarIds c.addrDeps c.rmwDeps ip v a) then c.ipW.getD ip 0 else 0
    w + blkUseWeight c x k
  | .call _ ip _ _ _ _ args k =>
    let w := if natMem x (tupVarIds args) then c.ipW.getD ip 0 else 0
    w + blkUseWeight c x k
  | .jnz _ ip cx _ t e =>
    let w := if Nat.beq cx x then (c.brW.getD ip (0, 0, 0)).1 else 0
    w + blkUseWeight c x t + blkUseWeight c x e
  | .skip _ _ k | .group _ _ k => blkUseWeight c x k
  | .jump _ ip _ _ args => if natMem x (tupVarIds args) then c.jmpW.getD ip 0 else 0
  | .ret _ ip _ vs => if natMem x (tupVarIds vs) then c.ipW.getD ip 0 else 0
  | .exit _ ip _ _ args => if natMem x (tupVarIds args) then c.ipW.getD ip 0 else 0
  | .stop _ => 0

partial def blkHasCall : Tree → Bool
  | .call .. => true
  | .let_ _ _ _ _ _ k | .load _ _ _ _ _ k | .store _ _ _ _ _ k
  | .skip _ _ k | .group _ _ k => blkHasCall k
  | .jnz _ _ _ _ t e => blkHasCall t || blkHasCall e
  | .jump .. | .ret .. | .exit .. | .stop _ => false

partial def blkCallCount : Tree → Nat
  | .call _ _ _ _ _ _ _ k => 1 + blkCallCount k
  | .let_ _ _ _ _ _ k | .load _ _ _ _ _ k | .store _ _ _ _ _ k
  | .skip _ _ k | .group _ _ k => blkCallCount k
  | .jnz _ _ _ _ t e => blkCallCount t + blkCallCount e
  | .jump .. | .ret .. | .exit .. | .stop _ => 0

partial def blkVarUseSitesWith (addrDepsOf rmwDepsOf : Nat → Option (List Nat)) (x : Nat) :
    Tree → Nat
  | .let_ _ ip _ _ op k =>
    let ops := (addrDepsOf ip).getD (opVarIds op)
    (if natMem x ops then 1 else 0) + blkVarUseSitesWith addrDepsOf rmwDepsOf x k
  | .load _ ip _ _ a k =>
    let ops := (addrDepsOf ip).getD (argVarIds a)
    (if natMem x ops then 1 else 0) + blkVarUseSitesWith addrDepsOf rmwDepsOf x k
  | .store _ ip _ v a k =>
    let ops := (rmwDepsOf ip).getD (dedup (argVarIds v ++ (addrDepsOf ip).getD (argVarIds a)))
    (if natMem x ops then 1 else 0) + blkVarUseSitesWith addrDepsOf rmwDepsOf x k
  | .call _ _ _ _ _ _ args k =>
    (if natMem x (tupVarIds args) then 1 else 0) + blkVarUseSitesWith addrDepsOf rmwDepsOf x k
  | .jnz _ _ cx _ t e =>
    let c0 := if Nat.beq x cx then 1 else 0
    let ct := blkVarUseSitesWith addrDepsOf rmwDepsOf x t
    let ce := blkVarUseSitesWith addrDepsOf rmwDepsOf x e
    c0 + (if ct > 0 && ce > 0 then max ct ce else ct + ce)
  | .skip _ _ k | .group _ _ k => blkVarUseSitesWith addrDepsOf rmwDepsOf x k
  | .jump _ _ _ _ args | .ret _ _ _ args | .exit _ _ _ _ args =>
    if natMem x (tupVarIds args) then 1 else 0
  | .stop _ => 0

partial def blkCallWeightWith (ipWOf : Nat → Nat) : Tree → Nat
  | .call _ ip _ _ _ _ _ k => ipWOf ip + blkCallWeightWith ipWOf k
  | .let_ _ _ _ _ _ k | .load _ _ _ _ _ k | .store _ _ _ _ _ k
  | .skip _ _ k | .group _ _ k => blkCallWeightWith ipWOf k
  | .jnz _ _ _ _ t e => blkCallWeightWith ipWOf t + blkCallWeightWith ipWOf e
  | .jump .. | .ret .. | .exit .. | .stop _ => 0

/-- Loop-scoped register residency (`cfg.loopRegIn`, `D1`): for each loop header `l` (innermost
first), give slot-homed loop invariants `x ∈ lTrie[l]` a free GPR unused across the whole loop
and attach `(x, r, inS := true)` to `l` and every loop block where `x` is live. -/
def addLoopRegIn {I : Isa} (c : Ctx I) (home : Trie (Home I.Cond)) (usedCs : List Nat)
    (needPlocOf : Nat → Nat) (blocks : List (Nat × List (Nat × Ty) × Tree))
    (rin0 : Trie (List (Nat × Nat × Bool))) : Trie (List (Nat × Nat × Bool)) :=
  if !c.cfg.loopRegIn then rin0
  else
    let gprBudget := c.nGpr + usedCs.length
    let isWide := Nat.ble 12 c.nGpr
    let blkMap : Std.HashMap Nat (List (Nat × Ty) × Tree) :=
      blocks.lfoldl (fun m (l, ps, body) => m.insert l (ps, body)) {}
    let isSlot64 (x : Nat) : Bool :=
      !(c.banks.getD x .gpr).isVec &&
        match home.getD x .none with | .slot _ .w64 => true | _ => false
    let loopHdrs0 := blocks.lfilterMap fun (l, _, _) =>
      if c.loops.getD l false then
        let lbs := union [l] (c.loopReach.getD l [])
        some (lbs.length, l, lbs)
      else none
    let loopHdrs := loopHdrs0.mergeSort fun a b => Nat.ble a.1 b.1
    loopHdrs.lfoldl (fun rin (_, l, loopBlks) =>
      let loopSet := hashSetOfList loopBlks
      let hasCall := loopBlks.lany fun b =>
        match blkMap.get? b with | some (_, body) => blkHasCall body | none => false
      let inLoopCallW :=
        if !hasCall then 0
        else loopBlks.lfoldl (fun s b =>
          match blkMap.get? b with
          | some (_, body) => s + blkCallWeightWith (c.ipW.getD · 0) body
          | none => s) 0
      let pool :=
        if !hasCall then c.gAlloc ++ usedCs
        else if isWide then usedCs ++ c.gAlloc.reverse
        else usedCs
      let entryWOf (x : Nat) : Nat :=
        c.blkEdges.lfoldl (fun s (src, dst, w, _) =>
          if !loopSet.contains src && loopSet.contains dst &&
              natMem x (c.lTrie.getD dst []) then s + w
          else s) 0
      let useWOf (x : Nat) : Nat :=
        loopBlks.lfoldl (fun s b =>
          if natMem x (c.blkUses.getD b []) then
            match blkMap.get? b with
            | some (_, body) => s + blkUseWeight c x body
            | none => s
          else s) 0
      let regProfitOk (r useW ew : Nat) : Bool :=
        if hasCall && Nat.blt r c.nGpr then Nat.blt (4 * inLoopCallW + 2 * ew) useW
        else Nat.blt (ew + ew / 2) useW
      let busyAt (rT : Trie (List (Nat × Nat × Bool))) (b : Nat) : List Nat :=
        let ps := c.bparams.getD b []
        dedup (gprHomes home (c.lTrie.getD b [] ++ ps) ++ (rT.getD b []).lmap (·.2.1))
      let usedInLoop (rT : Trie (List (Nat × Nat × Bool))) : List Nat :=
        dedup (loopBlks.lflatMap fun b =>
          gprHomes home (c.lTrie.getD b [] ++ c.bparams.getD b [] ++ c.blkUses.getD b []) ++
            (rT.getD b []).lmap (·.2.1))
      let isParamInLoop (x : Nat) : Bool :=
        loopBlks.lany fun b => natMem x (c.bparams.getD b [])
      let liveBlksOf (x : Nat) : List Nat :=
        loopBlks.lfilter fun b => natMem x (c.lTrie.getD b [])
      -- First propagate any `regIn` entry already chosen at header `l` to other loop blocks.
      let rin1 := (rin.getD l []).lfoldl (fun rT (x, r, _) =>
        if !isSlot64 x || isParamInLoop x || !natMem r pool then rT
        else if hasCall && Nat.blt r c.nGpr && !regProfitOk r (useWOf x) (entryWOf x) then rT
        else
          let lbs := liveBlksOf x
          let ok := lbs.lall fun b =>
            (rT.getD b []).lany (fun (y, r', _) => Nat.beq y x && Nat.beq r' r) ||
              (let bz := busyAt rT b
               !natMem r bz && Nat.blt (bz.length + needPlocOf b) gprBudget)
          if !ok then rT
          else lbs.lfoldl (fun t b =>
            if (t.getD b []).lany (fun (y, _, _) => Nat.beq y x) then t
            else t.insert b ((x, r, true) :: t.getD b [])) rT) rin
      let free1 := pool.lfilter (!natMem · (usedInLoop rin1))
      let rin2 :=
        if free1.isEmpty then rin1
        else
          let slotVarsUsed := dedup (loopBlks.lflatMap fun b =>
            (c.blkUses.getD b []).lfilter isSlot64)
          let cands0 := (c.lTrie.getD l []).lfilterMap fun x =>
            if !isSlot64 x || isParamInLoop x then none
            else if loopBlks.lany (fun b => (rin1.getD b []).lany fun (y, _, _) => Nat.beq y x) then
              none
            else
              let useW := useWOf x
              if Nat.beq useW 0 then none
              else
                let ew := entryWOf x
                if Nat.blt (ew + ew / 2) useW then some (useW, ew, x) else none
          let cands := cands0.mergeSort fun a b => Nat.ble b.1 a.1
          (cands.lfoldl (fun (rT, fr, prom) (useW, ew, x) =>
            match fr with
            | [] => (rT, [], prom)
            | r :: frRest =>
              let hasOtherSlot := slotVarsUsed.lany fun u =>
                !Nat.beq u x && !natMem u prom &&
                  !(rin1.getD l []).lany fun (y, _, _) => Nat.beq y u
              if !regProfitOk r useW ew || (frRest.isEmpty && hasOtherSlot) then (rT, fr, prom)
              else
                let lbs := liveBlksOf x
                let ok := lbs.lall fun b =>
                  let bz := busyAt rT b
                  !natMem r bz && Nat.blt (bz.length + needPlocOf b) gprBudget
                if !ok then (rT, fr, prom)
                else
                  let rT' := lbs.lfoldl (fun t b =>
                    t.insert b ((x, r, true) :: t.getD b [])) rT
                  (rT', frRest, x :: prom)) (rin1, free1, [])).1
      if !isWide || loopBlks.length ≤ 2 then rin2
      else
        let freeInBlk (rT : Trie (List (Nat × Nat × Bool))) (b r : Nat) : Bool :=
          let bz := busyAt rT b
          let allRegs := dedup (bz ++ gprHomes home (c.blkUses.getD b []))
          !natMem r allRegs && Nat.blt (bz.length + needPlocOf b) gprBudget
        let hdrFree := pool.lfilter (freeInBlk rin2 l)
        let regOrder := hdrFree ++ pool.lfilter (!natMem · hdrFree)
        if regOrder.isEmpty then rin2
        else
          let subCands0 := (c.lTrie.getD l []).lfilterMap fun x =>
            if !isSlot64 x || isParamInLoop x then none
            else if loopBlks.lany (fun b => (rin2.getD b []).lany fun (y, _, _) => Nat.beq y x) then
              none
            else
              let uW := useWOf x
              if Nat.beq uW 0 then none else some (uW, x)
          let subCands := subCands0.mergeSort fun a b => Nat.ble b.1 a.1
          subCands.lfoldl (fun rT (uW, x) =>
            let useBlksX := loopBlks.lfilter fun b => natMem x (c.blkUses.getD b [])
            let lbsX := liveBlksOf x
            match regOrder.lfind? (fun r => useBlksX.lall (freeInBlk rT · r)) with
            | none => rT
            | some r =>
              let actBlks := lbsX.lfilter (freeInBlk rT · r)
              let actSet := hashSetOfList actBlks
              if actBlks.isEmpty || !(useBlksX.lall (actSet.contains ·)) then rT
              else
                let (totEnW, nEn) := c.blkEdges.lfoldl (fun (ew, ne) (src, dst, w, _) =>
                  if !actSet.contains src && actSet.contains dst &&
                      natMem x (c.lTrie.getD dst []) then
                    (ew + w, ne + 1)
                  else (ew, ne)) (0, 0)
                let (actCallW, nActCalls) :=
                  if !hasCall || !Nat.blt r c.nGpr then (0, 0)
                  else actBlks.lfoldl (fun (cw, cc) b =>
                    match blkMap.get? b with
                    | some (_, body) =>
                      (cw + blkCallWeightWith (c.ipW.getD · 0) body, cc + blkCallCount body)
                    | none => (cw, cc)) (0, 0)
                let nLoads := useBlksX.lfoldl (fun s b =>
                  match blkMap.get? b with
                  | some (_, body) =>
                    s + blkVarUseSitesWith c.addrDeps.find? c.rmwDeps.find? x body
                  | none => s) 0
                let okW :=
                  if hasCall && Nat.blt r c.nGpr then
                    Nat.blt (4 * actCallW + 2 * totEnW) uW
                  else Nat.blt (totEnW + totEnW / 2) uW
                if !okW || !Nat.blt (nEn + nActCalls) nLoads then rT
                else
                  actBlks.lfoldl
                    (fun t b => t.insert b ((x, r, true) :: t.getD b [])) rT) rin2) rin0

def triePush {α : Type} (t : Trie (List α)) (k : Nat) (v : α) : Trie (List α) :=
  t.insert k (v :: t.getD k [])

/-- Coloring state: homes, used callee-saved ids, slot count, pressure budgets, and the backup
`(slot, width, eager)` of every split (call-crossing, caller-saved-homed) variable. -/
structure ColorSt (C : Type) where
  hT : Trie (Home C)
  usedCs : List Nat := []
  nslots : Nat := 0
  gPb : Trie Nat := .empty
  vPb : Trie Nat := .empty
  bk : Trie (Nat × SlotWidth × Bool) := .empty
  hint : Trie (Nat × Nat) := .empty
  forceEv : Trie (List Nat) := .empty
  armEv : Trie (List Nat) := .empty

partial def hasCallTree : Tree → Bool
  | .call .. => true
  | .let_ _ _ _ _ _ k | .load _ _ _ _ _ k | .store _ _ _ _ _ k | .skip _ _ k => hasCallTree k
  | .jnz _ _ _ _ t e => hasCallTree t || hasCallTree e
  | .group _ bs k => hasCallTree k || foldTB (fun a _ _ b => a || hasCallTree b) false bs
  | .jump .. | .ret .. | .exit .. | .stop _ => false

def hasCallTreeB (bs : TreeBlocks) : Bool := foldTB (fun a _ _ b => a || hasCallTree b) false bs

/-- Block parameters that receive, on some incoming jump, an argument already homed in the
parameter's own slot (a zero-move slot-direct edge). -/
partial def scanSlotIdent {C : Type} (bparams : Trie (List Nat)) (home : Trie (Home C))
    (acc : Trie Bool) : Tree → Trie Bool
  | .let_ _ _ _ _ _ k | .load _ _ _ _ _ k | .store _ _ _ _ _ k
  | .call _ _ _ _ _ _ _ k | .skip _ _ k => scanSlotIdent bparams home acc k
  | .jnz _ _ _ _ t1 t2 => scanSlotIdent bparams home (scanSlotIdent bparams home acc t1) t2
  | .group _ bs k =>
    foldTB (fun a _ _ b => scanSlotIdent bparams home a b) (scanSlotIdent bparams home acc k) bs
  | .jump _ _ j _ args =>
    ((tupArgsToList args).zip (bparams.getD j [])).lfoldl (fun a (ao, p) =>
      match ao.map (home.getD · .none), home.getD p .none with
      | some (.slot s' _), .slot s _ => if Nat.beq s s' then a.insert p true else a
      | _, _ => a) acc
  | _ => acc

def scanSlotIdentB {C : Type} (bparams : Trie (List Nat)) (home : Trie (Home C))
    (acc : Trie Bool) (bs : TreeBlocks) : Trie Bool :=
  foldTB (fun a _ _ b => scanSlotIdent bparams home a b) acc bs

partial def scanSlotPlocBad {I : Isa} (c : Ctx I) (home : Trie (Home I.Cond))
    (bk : Trie (Nat × SlotWidth × Bool)) (usedCs : List Nat) (bad : Trie Bool) :
    Tree → Trie Bool
  | .let_ _ _ _ _ _ k | .load _ _ _ _ _ k | .store _ _ _ _ _ k
  | .call _ _ _ _ _ _ _ k | .skip _ _ k => scanSlotPlocBad c home bk usedCs bad k
  | .jnz _ _ _ _ t1 t2 =>
    scanSlotPlocBad c home bk usedCs (scanSlotPlocBad c home bk usedCs bad t1) t2
  | .group _ bs k =>
    foldTB (fun a _ _ b => scanSlotPlocBad c home bk usedCs a b)
      (scanSlotPlocBad c home bk usedCs bad k) bs
  | .jump _ _ j _ _ =>
    let varSlot (x : Nat) : Option (Nat × Nat) :=
      match home.getD x .none with
      | .slot s w => some (s, w.slots)
      | _ => match bk.find? x with | some (s, w, _) => some (s, w.slots) | none => none
    let ps := c.bparams.getD j []
    let liveSlots := (c.lTrie.getD j []).lfilterMap varSlot
    let paramSlots := ps.lmap fun p => match home.getD p .none with
      | .slot s w => some (s, w.slots) | _ => none
    (ps.zip (List.range ps.length)).lfoldl (fun b (p, idx) =>
      match home.getD p .none with
      | .slot s w =>
        if !isDirectSlotWidth w then b
        else
          let paramConf := (paramSlots.zip (List.range paramSlots.length)).lany fun (so, idx') =>
            !Nat.beq idx idx' && match so with
              | some (s', k') => rangesOverlap s w.slots s' k' | none => false
          let liveConf := liveSlots.lany fun (s', k') => rangesOverlap s w.slots s' k'
          if paramConf || liveConf then b.insert p true else b
      | _ => b) bad
  | _ => bad

def scanSlotPlocBadB {I : Isa} (c : Ctx I) (home : Trie (Home I.Cond))
    (bk : Trie (Nat × SlotWidth × Bool)) (usedCs : List Nat) (bad : Trie Bool)
    (bs : TreeBlocks) : Trie Bool :=
  foldTB (fun a _ _ b => scanSlotPlocBad c home bk usedCs a b) bad bs

/-- Execution weight with which `p` is first read in a tree of weight `w` before any call or
block boundary, i.e. while a register arrival of `p` would still serve the read. -/
partial def firstUseWArr {I : Isa} (c : Ctx I) (p : Nat)
    (brWArr : Array (Option (Nat × Nat × Nat))) : Nat → Tree → Nat
  | w, .let_ _ ip _ _ op k =>
    if natMem p (c.addrDeps.getD ip (opVarIds op)) then w
    else firstUseWArr c p brWArr w k
  | w, .load _ ip _ _ a k =>
    if natMem p (c.addrDeps.getD ip (argVarIds a)) then w
    else firstUseWArr c p brWArr w k
  | w, .store _ ip _ v a k =>
    if natMem p (argVarIds v ++ c.addrDeps.getD ip (argVarIds a)) then w
    else firstUseWArr c p brWArr w k
  | w, .call _ _ _ _ _ _ args _ => if natMem p (tupVarIds args) then w else 0
  | w, .jnz _ ip cx _ t e =>
    if Nat.beq cx p then w
    else
      let (_, mT, mE) :=
        if brWArr.isEmpty then c.brW.getD ip (w, w, w)
        else (brWArr.getD ip none).getD (w, w, w)
      firstUseWArr c p brWArr mT t + firstUseWArr c p brWArr mE e
  | w, .skip _ _ k | w, .group _ _ k => firstUseWArr c p brWArr w k
  | w, .jump _ _ _ _ args => if natMem p (tupVarIds args) then w else 0
  | w, .ret _ _ _ vs => if natMem p (tupVarIds vs) then w else 0
  | w, .exit _ _ _ _ args => if natMem p (tupVarIds args) then w else 0
  | _, .stop _ => 0

def firstUseW {I : Isa} (c : Ctx I) (p w : Nat) (t : Tree) : Nat :=
  firstUseWArr c p #[] w t

def maxSlotInMoves {I : Isa} (mvs : List I.Move) (acc : Nat) : Nat :=
  mvs.lfoldl (fun m mv => match mv with
    | .ld _ i | .st i _ => max m (i + 1)
    | .vld w _ i | .vst w i _ => max m (i + w.slots)
    | _ => m) acc

def maxSlotInLocs {I : Isa} (locs : List I.Loc) (acc : Nat) : Nat :=
  locs.lfoldl (fun m loc => match loc with | .slot i w => max m (i + w.slots) | _ => m) acc

def usedSlotCount {I : Isa} (nip nl : Nat) (st : EmitSt I) : Nat :=
  let m1 := (List.range nip).lfoldl (fun m ip =>
    match st.pre.find? ip with | some ps => maxSlotInMoves ps.moves m | none => m) 0
  (List.range nl).lfoldl (fun m l =>
    match st.entry.find? l with
    | some en => maxSlotInLocs (en.live.lmap Prod.snd) (maxSlotInLocs en.ploc m)
    | none => m) m1

/-! ## Same-Block Redundant Stack-Slot Reload CSE & Lookahead Retargeting -/

set_option genSizeOf false in set_option genSizeOfSpec false in
set_option genInjectivity false in
private structure CseSt (I : Isa) where
  regs : List (SymArg × I.Reg) := []
  slotSas : Std.HashMap Nat (List SymArg) := {}
  /-- Non-scratch GPRs currently holding a superset of every `(SymArg, isZ)` in slot `i`. -/
  slotRegs : Std.HashMap Nat (List I.Reg) := {}
  /-- Non-scratch GPRs holding an untracked live value (`.setcc` or untracked `.ld`). -/
  opaqueRegs : List I.Reg := []

private def abiGprBindings {I : Isa} :
    {ts : List Ty} → Nat → Tup (AbiReg I.Reg I.VReg) ts → List (SymArg × I.Reg)
  | [], _, () => []
  | _ :: _, nv, (.gpr r, locs) => (.var nv, r) :: abiGprBindings (nv + 1) locs
  | _ :: _, nv, (.vec _, locs) => abiGprBindings (nv + 1) locs

private def cseKillRegs {I : Isa} (clob : List I.Reg) (st : CseSt I) : CseSt I :=
  if clob.isEmpty then st
  else
    let regs' := st.regs.lfilter fun (_, r) => !(clob.contains r)
    let sr' := st.slotRegs.fold (fun m s rs =>
      let rs1 := rs.lfilter fun r => !(clob.contains r)
      if rs1.isEmpty then m else m.insert s rs1) {}
    let opq' := if st.opaqueRegs.isEmpty then []
      else st.opaqueRegs.lfilter fun r => !(clob.contains r)
    { st with regs := regs', slotRegs := sr', opaqueRegs := opq' }

private def cseClearSlots {I : Isa} (s k : Nat) (st : CseSt I) : CseSt I :=
  let (ss', sr') := (List.range k).lfoldl (fun (ss, sr) off =>
    (ss.erase (s + off), sr.erase (s + off))) (st.slotSas, st.slotRegs)
  { st with slotSas := ss', slotRegs := sr' }

private def cseStepMove {I : Isa} (mv : I.Move) (st : CseSt I) : CseSt I :=
  match mv with
  | .mov d s =>
    if d == s then st
    else
      let copied := st.regs.lfilterMap fun (sa, r) => if r == s then some (sa, d) else none
      let srcOpq := st.opaqueRegs.contains s
      let st1 := cseKillRegs [d] st
      let sr' :=
        if I.frame.scratch.contains d then st1.slotRegs
        else st1.slotRegs.fold (fun m sl rs =>
          if rs.contains s then m.insert sl (d :: rs) else m.insert sl rs) {}
      let opq' := if srcOpq then d :: st1.opaqueRegs else st1.opaqueRegs
      { st1 with regs := copied ++ st1.regs, slotRegs := sr', opaqueRegs := opq' }
  | .movi d c =>
    let st1 := cseKillRegs (d :: I.frame.scratch) st
    { st1 with regs := (.immBits 64 c, d) :: st1.regs }
  | .ld d s =>
    let copied := (st.slotSas.getD s []).lmap (·, d)
    let st1 := cseKillRegs (d :: I.frame.scratch) st
    let sr' :=
      if I.frame.scratch.contains d then st1.slotRegs
      else st1.slotRegs.insert s (d :: st1.slotRegs.getD s [])
    let opq' := if copied.isEmpty then d :: st1.opaqueRegs else st1.opaqueRegs
    { st1 with regs := copied ++ st1.regs, slotRegs := sr', opaqueRegs := opq' }
  | .st s r =>
    let sas := st.regs.lfilterMap fun (sa, r') => if r' == r then some sa else none
    let st1 := cseClearSlots s 1 (cseKillRegs I.frame.scratch st)
    let sr' :=
      if I.frame.scratch.contains r then st1.slotRegs else st1.slotRegs.insert s [r]
    { st1 with slotSas := st1.slotSas.insert s sas, slotRegs := sr' }
  | .setcc d _ =>
    let st1 := cseKillRegs (d :: I.frame.scratch) st
    { st1 with opaqueRegs := d :: st1.opaqueRegs }
  | .vmov _ _ _ => st
  | .vmovi _ _ _ | .vld _ _ _ => cseKillRegs I.frame.scratch st
  | .vst w s _ => cseClearSlots s w.slots (cseKillRegs I.frame.scratch st)

private def moveReadsReg {I : Isa} (r : I.Reg) : I.Move → Bool
  | .mov _ s => s == r
  | .st _ s => s == r
  | _ => false

private def moveWritesReg {I : Isa} (r : I.Reg) : I.Move → Bool
  | .mov d _ | .movi d _ | .ld d _ | .setcc d _ => d == r
  | _ => false

private def moveWritesSlot {I : Isa} (s : Nat) : I.Move → Bool
  | .st i _ => Nat.beq i s
  | .vst w i _ => rangesOverlap s 1 i w.slots
  | _ => false

private def dstGprsOf {I : Isa} (dest : Trie I.Loc) (nv0 len : Nat) : List I.Reg :=
  (List.range len).lfilterMap fun k =>
    match dest.find? (nv0 + k) with | some (.gpr r) => some r | _ => none

private def checkPreReg {I : Isa} (pre : Trie (PreStep I.Reg I.VReg I.Cond))
    (r : I.Reg) (ip : Nat) : Option Bool :=
  match pre.find? ip with
  | none => none
  | some ps =>
    ps.moves.lfoldl (fun (acc : Option Bool) mv =>
      match acc with
      | some b => some b
      | none =>
        if moveReadsReg r mv then some true
        else if moveWritesReg r mv then some false
        else none) none

/-- Conservative check: true if `r` might be read by any `PreStep` move in `t` before being
overwritten. -/
private partial def treeReadsPreReg {I : Isa} (dest : Trie I.Loc)
    (pre : Trie (PreStep I.Reg I.VReg I.Cond)) (r : I.Reg) : Tree → Bool
  | .let_ _ ip nv0 ts _ k =>
    match checkPreReg pre r ip with
    | some b => b
    | none =>
      if (dstGprsOf dest nv0 ts.length).contains r then false
      else treeReadsPreReg dest pre r k
  | .load _ ip x _ _ k =>
    match checkPreReg pre r ip with
    | some b => b
    | none =>
      if (dstGprsOf dest x 1).contains r then false
      else treeReadsPreReg dest pre r k
  | .store _ ip _ _ _ k | .skip _ ip k =>
    match checkPreReg pre r ip with | some b => b | none => treeReadsPreReg dest pre r k
  | .jnz _ ip _ _ t1 t2 =>
    match checkPreReg pre r ip with
    | some b => b
    | none => treeReadsPreReg dest pre r t1 || treeReadsPreReg dest pre r t2
  | .call _ ip _ _ _ _ _ _ | .jump _ ip _ _ _ | .ret _ ip _ _ | .exit _ ip _ _ _ =>
    match checkPreReg pre r ip with | some b => b | none => false
  | .group _ _ k => treeReadsPreReg dest pre r k
  | .stop _ => false

/-- Check if `r` is completely dead (holds no live-in var in `lv` and no hoisted imm) in `st`. -/
private def cseRegDeadAt {I : Isa} (st : CseSt I) (lv : List Nat) (r : I.Reg) : Bool :=
  !(I.frame.scratch.contains r) &&
  !(st.opaqueRegs.contains r) &&
  st.regs.lall fun (sa, r') =>
    r' != r || match sa with | .var x => !natMem x lv | _ => false

private def preMoveRegs {I : Isa} (ps : PreStep I.Reg I.VReg I.Cond) : List I.Reg :=
  ps.moves.lflatMap fun
    | .mov d s => [d, s]
    | .movi d _ | .ld d _ | .setcc d _ => [d]
    | .st _ s => [s]
    | _ => []

/-- Look ahead up to `fuel` straight-line nodes past `ip1` (where `pre[ip1]` loads slot `s` into
`r1`) to find a later reload `.ld r2 s` after `r1` is clobbered, when `r2` is free across
`[ip1 .. ip2)` so we can retarget `.ld r1 s` -> `.ld r2 s` and delete `.ld r2 s`. Returns
`(ip2, r2, optDispUpdate)` on success. -/
private partial def findReloadRetarget {I : Isa} (r0? r1? : Option I.Reg)
    (elide : Trie Bool) (dest : Trie I.Loc) (variant : Trie VariantHint)
    (distinctOps : Trie (Nat × List Nat)) (pre : Trie (PreStep I.Reg I.VReg I.Cond))
    (stAt1 : CseSt I) (lv1 : List Nat) (r1 : I.Reg) (s : Nat) (usedAt1 : List I.Reg) :
    Nat → Bool → List I.Reg → List (Nat × VariantHint) → Tree →
    Option (Nat × I.Reg × List (Nat × VariantHint))
  | 0, _, _, _, _ => none
  | fuel + 1, clobR1, touched, dispAcc, t =>
    let stepNode (ip : Nat) (dsts : List I.Reg) (isElided : Bool) (k : Tree)
        (dispUpd? : Option (Nat × VariantHint)) (okMid : Bool) :=
      let ps := pre.getD ip {}
      let preReadsR1 := ps.moves.lany (moveReadsReg r1)
      let preWritesS := ps.moves.lany (moveWritesSlot s)
      if preReadsR1 || preWritesS || (distinctOps.find? ip).isSome then none
      else
        -- Check if `ps.moves` contains `.ld r2 s` with `r2` clean across `[ip1 .. ip)`.
        let hit? : Option I.Reg :=
          if !clobR1 then none
          else
            let rec scan (prevMvs : List I.Move) : List I.Move → Option I.Reg
              | [] => none
              | .ld r2 s' :: rest =>
                if Nat.beq s' s && r2 != r1 && !(I.frame.scratch.contains r2) &&
                    !(touched.contains r2) && !(usedAt1.contains r2) &&
                    cseRegDeadAt stAt1 lv1 r2 &&
                    !(prevMvs.lany (moveWritesReg r2)) &&
                    !(prevMvs.lany (moveReadsReg r2)) &&
                    !(rest.lany (moveWritesReg r2)) &&
                    !treeReadsPreReg dest pre r2 k then
                  some r2
                else scan (.ld r2 s' :: prevMvs) rest
              | mv :: rest => scan (mv :: prevMvs) rest
            scan [] ps.moves
        match hit? with
        | some r2 =>
          let vOk := match variant.find? ip with
            | none | some .noFlags | some (.disp _) => true
            | _ => false
          if vOk then some (ip, r2, dispAcc) else none
        | none =>
          if !okMid then none
          else
            let preClobR1 := ps.moves.lany (moveWritesReg r1)
            let dstClobR1 := !isElided && dsts.contains r1
            let clob' := clobR1 || preClobR1 || dstClobR1
            let touched' := (if isElided then [] else dsts) ++ preMoveRegs ps ++ touched
            let dispAcc' := match dispUpd? with | some p => p :: dispAcc | none => dispAcc
            findReloadRetarget r0? r1? elide dest variant distinctOps pre stAt1 lv1 r1 s usedAt1
              fuel clob' touched' dispAcc' k
    match t with
    | .let_ _ ip nv0 ts op k =>
      let isEl := elide.getD ip false
      let dsts := dstGprsOf dest nv0 ts.length
      let { sig := _, code, args := _ } := op
      let isZextOrTrunc : Bool := match code with
        | .zext _ _ | .trunc _ _ | .copy _ => true | _ => false
      let vCur := variant.find? ip
      let vAllowed : Bool := match vCur with
        | none | some .noFlags | some (.disp _) => true
        | _ => false
      let okMid := isEl ||
        (vAllowed && !(isZextOrTrunc && dsts.contains r1))
      -- If `op` is `add`/`sub` imm writing `r1`, we may need `.disp` once `r1` becomes `r2`.
      let dispUpd? : Option (Nat × VariantHint) :=
        if isEl || vCur.isSome || !(dsts.contains r1) then none
        else match r0?, r1?, dest.find? nv0 with
          | some a0, some a1, some (.gpr rd) =>
            if rd == r1 then
              (tryDispHint I a0 a1 op rd (some a0)).map (ip, ·)
            else none
          | _, _, _ => none
      stepNode ip dsts isEl k dispUpd? okMid
    | .load _ ip x _ _ k =>
      let isEl := elide.getD ip false
      stepNode ip (dstGprsOf dest x 1) isEl k none true
    | .store _ ip _ _ _ k =>
      stepNode ip [] false k none true
    | .skip _ ip k =>
      stepNode ip [] false k none true
    | .group _ _ k =>
      findReloadRetarget r0? r1? elide dest variant distinctOps pre stAt1 lv1 r1 s usedAt1
        fuel clobR1 touched dispAcc k
    | _ => none

/-- Rewrite one `PreStep` at `ip` using current `CseSt`, eliminating or converting redundant
same-slot reloads `.ld d s` when slot `s` is already held in a non-scratch GPR `r`. -/
private partial def cseRewritePre {I : Isa} (dest : Trie I.Loc) (variant : Trie VariantHint)
    (distinctOps : Trie (Nat × List Nat)) (pre : Trie (PreStep I.Reg I.VReg I.Cond))
    (ip : Nat) (isJump : Bool) (dsts : List I.Reg) (k : Tree) (st0 : CseSt I) :
    List I.Move → CseSt I × List I.Move × Bool
  | mvs =>
    let rec go (st : CseSt I) (acc : List I.Move) (changed : Bool) :
        List I.Move → CseSt I × List I.Move × Bool
      | [] => (st, acc.reverse, changed)
      | mv :: rest =>
        match mv with
        | .ld d s =>
          let hit? := (st.slotRegs.getD s []).find? fun r => !(I.frame.scratch.contains r)
          match hit? with
          | some r =>
            if r == d then
              go st acc true rest
            else
              let canDel := !isJump &&
                !(rest.lany (moveReadsReg d)) &&
                !(rest.lany (moveWritesReg r)) &&
                (variant.find? ip).isNone &&
                (distinctOps.find? ip).isNone &&
                !(dsts.contains d) &&
                !treeReadsPreReg dest pre d k
              if canDel then
                go st acc true rest
              else
                let mv' : I.Move := .mov d r
                go (cseStepMove mv' st) (mv' :: acc) true rest
          | none =>
            go (cseStepMove mv st) (mv :: acc) changed rest
        | _ =>
          go (cseStepMove mv st) (mv :: acc) changed rest
    go st0 [] false mvs

/-- Build initial `CseSt` at block entry from `en : Entry` and `ps : List (Nat × Ty)`. -/
private def initCseEntry {I : Isa} (ps : List (Nat × Ty))
    (en : Entry I.Reg I.VReg I.Cond) : CseSt I :=
  let regs0 : List (SymArg × I.Reg) :=
    en.live.lfilterMap (fun (sa, loc) => match loc with | .gpr r => some (sa, r) | _ => none) ++
    (ps.zip en.ploc).lfilterMap fun ((p, _), loc) =>
      match loc with | .gpr r => some (.var p, r) | _ => none
  let lz := if en.liveZ.length == en.live.length then en.liveZ
            else List.replicate en.live.length false
  let pz := if en.plocZ.length == en.ploc.length then en.plocZ
            else List.replicate en.ploc.length false
  let gprTagged : List (SymArg × I.Reg × Bool) :=
    (en.live.zip lz).lfilterMap (fun ((sa, loc), z) =>
      match loc with
      | .gpr r => if I.frame.scratch.contains r then none else some (sa, r, z)
      | _ => none) ++
    ((ps.zip en.ploc).zip pz).lfilterMap fun (((p, _), loc), z) =>
      match loc with
      | .gpr r => if I.frame.scratch.contains r then none else some (.var p, r, z)
      | _ => none
  let slotTagged : Std.HashMap Nat (List (SymArg × Bool)) :=
    let m1 := (en.live.zip lz).lfoldl (fun m ((sa, loc), z) =>
      match loc with
      | .slot i w =>
        if slotWidthEq w .w64 then m.insert i ((sa, z) :: m.getD i []) else m
      | _ => m) ({} : Std.HashMap Nat (List (SymArg × Bool)))
    ((ps.zip en.ploc).zip pz).lfoldl (fun m (((p, _), loc), z) =>
      match loc with
      | .slot i w =>
        if slotWidthEq w .w64 then m.insert i ((.var p, z) :: m.getD i []) else m
      | _ => m) m1
  let slotSas : Std.HashMap Nat (List SymArg) :=
    slotTagged.fold (fun m i xs => m.insert i (xs.lmap Prod.fst)) {}
  let slotRegs : Std.HashMap Nat (List I.Reg) :=
    slotTagged.fold (fun m i xs =>
      if xs.isEmpty then m
      else
        let candRegs : List I.Reg := gprTagged.lfoldl (fun acc (_, r, _) =>
          if acc.contains r then acc else r :: acc) []
        let good := candRegs.lfilter fun r =>
          xs.lall fun (sa, z) =>
            gprTagged.lany fun (sa', r', z') =>
              r' == r && symArgEq sa' sa && (!z || z')
        if good.isEmpty then m else m.insert i good) {}
  { regs := regs0, slotSas := slotSas, slotRegs := slotRegs }

/-- Process one node's `PreStep` for `cseTree` (direct redundant-reload CSE + retargeting). -/
private def cseDoNode {I : Isa} (r0? r1? : Option I.Reg) (elide : Trie Bool) (dest : Trie I.Loc)
    (distinctOps : Trie (Nat × List Nat)) (st : CseSt I) (pre : Trie (PreStep I.Reg I.VReg I.Cond))
    (varT : Trie VariantHint) (lv : List Nat) (ip : Nat) (isJump isEl : Bool) (dsts : List I.Reg)
    (k : Tree) (canRetarget : Bool) :
    CseSt I × Trie (PreStep I.Reg I.VReg I.Cond) × Trie VariantHint :=
  match pre.find? ip with
  | none => (st, pre, varT)
  | some ps =>
    let (st1, mvs1, ch1) :=
      cseRewritePre dest varT distinctOps pre ip isJump dsts k st ps.moves
    let pre1 := if ch1 then
        if !ps.clearFlags && mvs1.isEmpty then pre.erase ip
        else pre.insert ip { ps with moves := sortParSlotMoves mvs1 }
      else pre
    -- Lookahead retargeting when `mvs1` has `.ld r1 s` clobbered before a 2nd `.ld r2 s`.
    if !canRetarget || (distinctOps.find? ip).isSome || (varT.find? ip).isSome then
      (st1, pre1, varT)
    else
      let ldHit? : Option (I.Reg × Nat) := mvs1.lfindSome? fun
        | .ld r1 s =>
          if !(I.frame.scratch.contains r1) &&
              !(mvs1.lany (moveReadsReg r1)) &&
              (mvs1.lfilter (moveWritesReg r1)).length == 1 &&
              !(dsts.contains r1) then
            some (r1, s)
          else none
        | _ => none
      match ldHit? with
      | none => (st1, pre1, varT)
      | some (r1, s) =>
        let usedAt1 := preMoveRegs { ps with moves := mvs1 } ++
          (if isEl then [] else dsts)
        match findReloadRetarget r0? r1? elide dest varT distinctOps pre1 st lv r1 s
            usedAt1 6 false [] [] k with
        | none => (st1, pre1, varT)
        | some (ip2, r2, dispUpds) =>
          let mvs1' := mvs1.lmap fun
            | .ld d s' => if d == r1 && Nat.beq s' s then .ld r2 s' else .ld d s'
            | mv => mv
          let pre2 := pre1.insert ip { ps with moves := sortParSlotMoves mvs1' }
          let pre3 := match pre2.find? ip2 with
            | none => pre2
            | some ps2 =>
              let mvs2' := ps2.moves.lfilter fun
                | .ld d s' => !(d == r2 && Nat.beq s' s)
                | _ => true
              if !ps2.clearFlags && mvs2'.isEmpty then pre2.erase ip2
              else pre2.insert ip2 { ps2 with moves := mvs2' }
          let varT' := dispUpds.lfoldl (fun vt (ipM, vh) => vt.insert ipM vh) varT
          let st1' := mvs1'.lfoldl (fun sA mv => cseStepMove mv sA) st
          (st1', pre3, varT')

/-- Walk one block tree, applying direct redundant-reload CSE and lookahead reload retargeting. -/
private partial def cseTree {I : Isa} (saved : List I.Reg) (r0? r1? : Option I.Reg)
    (elide : Trie Bool) (dest : Trie I.Loc) (distinctOps : Trie (Nat × List Nat)) :
    Tree → CseSt I → Trie (PreStep I.Reg I.VReg I.Cond) × Trie VariantHint →
    Trie (PreStep I.Reg I.VReg I.Cond) × Trie VariantHint
  | .let_ lv ip nv0 ts _ k, st, (pre, varT) =>
    let isEl := elide.getD ip false
    let dsts := dstGprsOf dest nv0 ts.length
    let (st1, pre1, var1) :=
      cseDoNode r0? r1? elide dest distinctOps st pre varT lv ip false isEl dsts k (!isEl)
    let st2 :=
      if isEl then st1
      else
        let stK := cseKillRegs (dsts ++ I.frame.scratch) st1
        let addR := (List.range ts.length).lfilterMap fun j =>
          match dest.find? (nv0 + j) with
          | some (.gpr rd) => some (.var (nv0 + j), rd)
          | _ => none
        { stK with regs := addR ++ stK.regs }
    cseTree saved r0? r1? elide dest distinctOps k st2 (pre1, var1)
  | .load lv ip x _ _ k, st, (pre, varT) =>
    let isEl := elide.getD ip false
    let dsts := dstGprsOf dest x 1
    let (st1, pre1, var1) :=
      cseDoNode r0? r1? elide dest distinctOps st pre varT lv ip false isEl dsts k (!isEl)
    let st2 :=
      if isEl then st1
      else
        let stK := cseKillRegs (dsts ++ I.frame.scratch) st1
        let addR := match dest.find? x with | some (.gpr rd) => [(.var x, rd)] | _ => []
        { stK with regs := addR ++ stK.regs }
    cseTree saved r0? r1? elide dest distinctOps k st2 (pre1, var1)
  | .store lv ip _ _ _ k, st, (pre, varT) =>
    let (st1, pre1, var1) :=
      cseDoNode r0? r1? elide dest distinctOps st pre varT lv ip false false [] k true
    let st2 := cseKillRegs I.frame.scratch st1
    cseTree saved r0? r1? elide dest distinctOps k st2 (pre1, var1)
  | .call lv ip nv0 _ _ bs _ k, st, (pre, varT) =>
    let (st1, pre1, var1) :=
      cseDoNode r0? r1? elide dest distinctOps st pre varT lv ip false false [] k false
    let retBinds : List (SymArg × I.Reg) := match I.assignRets bs with
      | some locs => abiGprBindings nv0 locs
      | none => []
    let retRegs := retBinds.lmap Prod.snd
    let regsKeep := st1.regs.lfilter fun (_, r) => saved.contains r && !(retRegs.contains r)
    let srKeep := st1.slotRegs.fold (fun m s rs =>
      let rs1 := rs.lfilter fun r => saved.contains r && !(retRegs.contains r)
      if rs1.isEmpty then m else m.insert s rs1) {}
    let opqKeep := if st1.opaqueRegs.isEmpty then []
      else st1.opaqueRegs.lfilter fun r => saved.contains r && !(retRegs.contains r)
    let st2 : CseSt I :=
      { st1 with regs := retBinds ++ regsKeep, slotRegs := srKeep, opaqueRegs := opqKeep }
    cseTree saved r0? r1? elide dest distinctOps k st2 (pre1, var1)
  | .jnz lv ip _ _ t1 t2, st, (pre, varT) =>
    let (st1, pre1, var1) :=
      cseDoNode r0? r1? elide dest distinctOps st pre varT lv ip false false [] (.stop 0) false
    let stBr := cseKillRegs I.frame.scratch st1
    let acc1 := cseTree saved r0? r1? elide dest distinctOps t1 stBr (pre1, var1)
    cseTree saved r0? r1? elide dest distinctOps t2 stBr acc1
  | .skip lv ip k, st, (pre, varT) =>
    let (st1, pre1, var1) :=
      cseDoNode r0? r1? elide dest distinctOps st pre varT lv ip false false [] k false
    cseTree saved r0? r1? elide dest distinctOps k st1 (pre1, var1)
  | .group _ _ k, st, (pre, varT) =>
    cseTree saved r0? r1? elide dest distinctOps k st (pre, varT)
  | .jump lv ip _ _ _, st, (pre, varT) =>
    let (_, pre1, var1) :=
      cseDoNode r0? r1? elide dest distinctOps st pre varT lv ip true false [] (.stop 0) false
    (pre1, var1)
  | .ret lv ip _ _, st, (pre, varT) | .exit lv ip _ _ _, st, (pre, varT) =>
    let (_, pre1, var1) :=
      cseDoNode r0? r1? elide dest distinctOps st pre varT lv ip false false [] (.stop 0) false
    (pre1, var1)
  | .stop _, _, acc => acc

/-- Eliminate same-block redundant stack-slot reloads (`.ld d s` when slot `s` is already held in
an unmodified non-scratch GPR) and retarget short-distance clobbered reloads to a free GPR. -/
def csePreReloads (I : Isa) (saved : List I.Reg) (elide : Trie Bool) (dest : Trie I.Loc)
    (distinctOps : Trie (Nat × List Nat)) (entry : Trie (Entry I.Reg I.VReg I.Cond))
    (pre0 : Trie (PreStep I.Reg I.VReg I.Cond)) (var0 : Trie VariantHint)
    (tRoot : Tree) (tBlocks : List (Nat × List (Nat × Ty) × Tree))
    (fnAs : List Ty := []) :
    Trie (PreStep I.Reg I.VReg I.Cond) × Trie VariantHint :=
  let r0? := I.frame.allocatable.head?
  let r1? := I.frame.allocatable[1]? <|> r0?
  let stRoot : CseSt I := match I.assignArgs fnAs with
    | some locs => { regs := abiGprBindings 0 locs }
    | none => {}
  let acc0 := cseTree saved r0? r1? elide dest distinctOps tRoot stRoot (pre0, var0)
  tBlocks.lfoldl (fun acc (l, ps, body) =>
    match entry.find? l with
    | none => acc
    | some en => cseTree saved r0? r1? elide dest distinctOps body (initCseEntry ps en) acc) acc0

end Spill
end LeanQbe.T
end
