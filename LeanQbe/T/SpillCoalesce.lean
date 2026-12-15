module

public import LeanQbe.T.SpillEmit
public import LeanQbe.T.BlockLayout

/-!
# Back-Edge Coalescing & Iterative Recoloring (`SpillCoalesce`)

Untrusted register-allocation oracle helpers (`0` proof LOC; every hint is re-verified by
`Rega.lowerFn`):
1. `pow8` / `addJumpAffAnti`: loop-latch affinity boost (`8^depth`) and back-edge parallel-move
   pair anti-affinity `(src_i, dst_j)` (`i ≠ j`) to eliminate 2/3-cycle `mov` chains.
2. `bestRegNet`: net affinity-minus-anti scoring (`p1 + an2 > p2 + an1`) with soft avoid tie-break.
3. `refineColors`: bounded 2-pass iterative recoloring preserving register class and `gPb` budgets.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T
namespace Spill

open Live Rega

@[noinline] private partial def _root_.List.lfoldl {α β : Type} (f : β → α → β) :
    β → List α → β
  | a, [] => a | a, x :: xs => List.lfoldl f (f a x) xs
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
@[noinline] private partial def _root_.List.lflatMap {α β : Type} (f : α → List β) (xs : List α) :
    List β := (xs.lfoldl (fun a x => (f x).lfoldl (fun r y => y :: r) a) []).reverse
@[noinline] private partial def foldTB {α : Type} (f : α → Nat → List (Nat × Ty) → Tree → α) :
    α → TreeBlocks → α
  | a, .nil => a | a, .cons l ps b bs => foldTB f (f a l ps b) bs
@[noinline] private partial def collectTB {α : Type} (f : Nat → List (Nat × Ty) → Tree → List α) :
    TreeBlocks → List α
  | .nil => [] | .cons l ps b bs => f l ps b ++ collectTB f bs
@[noinline] private partial def arrIdxFold {α β : Type} [Inhabited β] (arr : Array α) (init : β)
    (f : β → Nat → α → β) : β := go 0 init where
  go (i : Nat) (acc : β) : β :=
    if h : i < arr.size then go (i + 1) (f acc i arr[i]) else acc

/-- `8 ^ min d 4`, used to scale loop-latch coalescing and anti-affinity weights. -/
def pow8 : Nat → Nat
  | 0 => 1 | 1 => 8 | 2 => 64 | 3 => 512 | _ => 4096

/-- Add block-edge coalescing affinities and parallel-move anti-affinities, boosting true loop
latches (`isLatch = true`) by `8^depth` and weighting simultaneous `(src_i, dst_j)` (`i ≠ j`)
anti-affinity to avoid 2/3-cycle register swaps. -/
def addJumpAffAnti (isLatch : Bool) (depth : Nat) (as : List (Option Nat)) (ps : List Nat)
    (mult : Nat) (affEdges antiEdges : List (Nat × Nat × Nat)) (joinCoal : Bool := false) :
    List (Nat × Nat × Nat) × List (Nat × Nat × Nat) :=
  let boost :=
    if isLatch then min (pow8 depth) 512
    else if joinCoal then 2
    else 1
  let antiMul :=
    if isLatch then 4 * boost
    else 2
  let affW := min (8 * mult * boost) 100000000
  let antiW := min (antiMul * mult) 100000000
  let aff' := (as.zip ps).lfoldl (fun a (ao, p) =>
    match ao with | some x => (x, p, affW) :: a | none => a) affEdges
  let anti' := (as.zip ps).lfoldl (fun a (ao, p) =>
    match ao with
    | some x =>
      ps.lfoldl (fun a p' =>
        if Nat.beq p' p || Nat.beq x p' then a else (x, p', antiW) :: a) a
    | none => a) antiEdges
  (aff', anti')

/-- Affinity-only half of `addJumpAffAnti` plus `(antiW)` for Rank-1 jump anti-affinity. -/
def addJumpAffOnly (isLatch : Bool) (depth : Nat) (as : List (Option Nat)) (ps : List Nat)
    (mult : Nat) (affEdges : List (Nat × Nat × Nat)) (joinCoal : Bool := false) :
    List (Nat × Nat × Nat) × Nat :=
  let boost :=
    if isLatch then min (pow8 depth) 512
    else if joinCoal then 2
    else 1
  let antiMul :=
    if isLatch then 4 * boost
    else 2
  let affW := min (8 * mult * boost) 100000000
  let antiW := min (antiMul * mult) 100000000
  let aff' := (as.zip ps).lfoldl (fun a (ao, p) =>
    match ao with | some x => (x, p, affW) :: a | none => a) affEdges
  (aff', antiW)

/-- Choose the candidate register maximizing net affinity minus anti-affinity (`p - anti`),
breaking ties by lower anti-affinity and then lower soft avoidance (`xAvoid`). -/
def bestRegNet (xPrefs xAnti xAvoid : List (Nat × Nat)) : List Nat → Option Nat
  | [] => none
  | r0 :: rs =>
    let score (r : Nat) := (regWeight xPrefs r, regWeight xAnti r, regWeight xAvoid r)
    some (rs.lfoldl (fun (bestR, bestP, bestAn, bestAv) r =>
      let (p, an, av) := score r
      let lhs := p + bestAn
      let rhs := bestP + an
      let better := Nat.ble (rhs + 1) lhs ||
        (Nat.beq lhs rhs && (Nat.ble (an + 1) bestAn ||
          (Nat.beq an bestAn && Nat.ble (av + 1) bestAv)))
      if better then (r, p, an, av) else (bestR, bestP, bestAn, bestAv))
      (r0, score r0)).1


/-- Bounded 2-pass iterative coalescing / anti-affinity recoloring over GPR-homed variables.
Preserves register class (`caller` vs `usedCs`), `bk`/call-crossing `zextPeers` constraints, and
never moves `armEv` or `forceEv` variables, so all pressure budgets (`gPb`) remain valid. -/
def refineColors {I : Isa} (c : Ctx I) (order : List (Nat × Nat))
    (interf : Trie (List Nat)) (affT antiT abiGT : Trie (List (Nat × Nat)))
    (zextPeers : Trie (List Nat)) (bk : Trie (Nat × SlotWidth × Bool))
    (armEv forceEv : Trie (List Nat)) (usedCs : List Nat)
    (armShareFn : Trie (List Nat) → Nat → Nat → Bool)
    (hT0 : Trie (Home I.Cond)) (abiVT : Trie (List (Nat × Nat)) := .empty) : Trie (Home I.Cond) :=
  let isForced (x : Nat) : Bool :=
    (c.varBlks.getD x []).lany fun b => natMem x (forceEv.getD b [])
  let stepOne (hT : Trie (Home I.Cond)) (x : Nat) : Trie (Home I.Cond) :=
    if (armEv.find? x).isSome || isForced x then hT
    else match hT.getD x .none with
      | .gpr rx =>
        let isCaller := Nat.blt rx c.nGpr
        let cands0 := if isCaller then c.gAlloc else usedCs
        let xI := interf.getD x []
        let peers := zextPeers.getD x []
        let isX := c.cross.getD x false
        let xSplit := isX || (bk.find? x).isSome
        let forb0 := xI.lfoldl (fun rs y => match hT.getD y .none with
          | .gpr ry => if natMem ry rs || armShareFn armEv y x then rs else ry :: rs
          | _ => rs) []
        let forb := if !isCaller then forb0 else
          peers.lfoldl (fun rs z => match hT.getD z .none with
            | .gpr rz =>
              if (xSplit || (bk.find? z).isSome || c.cross.getD z false) &&
                  Nat.blt rz c.nGpr && !natMem rz rs then rz :: rs
              else rs
            | _ => rs) forb0
        let cands := cands0.lfilter (!natMem · forb)
        let prefs := (affT.getD x []).lfoldl (fun ps (y, w) =>
          match hT.getD y .none with | .gpr ry => (ry, w) :: ps | _ => ps) (abiGT.getD x [])
        let anti := (antiT.getD x []).lfoldl (fun ps (y, w) =>
          match hT.getD y .none with | .gpr ry => (ry, w) :: ps | _ => ps) []
        match bestRegNet prefs anti [] (rx :: cands.lfilter (!Nat.beq · rx)) with
        | some r =>
          if Nat.beq r rx then hT
          else
            let pNew := regWeight prefs r; let anNew := regWeight anti r
            let pOld := regWeight prefs rx; let anOld := regWeight anti rx
            let better := Nat.ble (pOld + anNew + 1) (pNew + anOld) ||
              (Nat.beq (pNew + anOld) (pOld + anNew) && Nat.ble (anNew + 1) anOld)
            if better then hT.insert x (.gpr r) else hT
        | none => hT
      | .vec vx =>
        let xI := interf.getD x []
        let forb := xI.lfoldl (fun vs y => match hT.getD y .none with
          | .vec vy => if natMem vy vs || armShareFn armEv y x then vs else vy :: vs
          | _ => vs) []
        let cands := c.vAlloc.lfilter (!natMem · forb)
        let prefs := (affT.getD x []).lfoldl (fun ps (y, w) =>
          match hT.getD y .none with | .vec vy => (vy, w) :: ps | _ => ps) (abiVT.getD x [])
        let anti := (antiT.getD x []).lfoldl (fun ps (y, w) =>
          match hT.getD y .none with | .vec vy => (vy, w) :: ps | _ => ps) []
        match bestRegNet prefs anti [] (vx :: cands.lfilter (!Nat.beq · vx)) with
        | some v =>
          if Nat.beq v vx then hT
          else
            let pNew := regWeight prefs v; let anNew := regWeight anti v
            let pOld := regWeight prefs vx; let anOld := regWeight anti vx
            let better := Nat.ble (pOld + anNew + 1) (pNew + anOld) ||
              (Nat.beq (pNew + anOld) (pOld + anNew) && Nat.ble (anNew + 1) anOld)
            if better then hT.insert x (.vec v) else hT
        | none => hT
      | _ => hT
  let pass (hT : Trie (Home I.Cond)) := order.lfoldl (fun h (_, x) => stepOne h x) hT
  pass (pass hT0)

/-- Pairwise color-swap pass (`cfg.joinCoal`, `D5`): when `x` (in `rx`) wants same-class `ry`
that is blocked by exactly one interfering same-class variable `y`, swap `x ↔ y` iff legal and
strictly improving total `Σ affinity - Σ anti-affinity`. Preserves register classes, `gPb`,
`usedCs`, `zextPeers`, and `armEv`/`forceEv` invariants. -/
partial def markForceArr (nv : Nat) (forceEv : Trie (List Nat)) : Array Bool := Id.run do
  let mut f := Array.replicate nv false
  let rec go : Trie (List Nat) → Array Bool → Array Bool
    | .empty, a => a
    | .node val even odd, a =>
      let a1 := match val with
        | none => a
        | some xs => xs.lfoldl (fun acc x => if x < acc.size then acc.set! x true else acc) a
      go odd (go even a1)
  f := go forceEv f
  f

def dedupKeysFast (nv : Nat) (xs : List (Nat × List Nat)) : List Nat := Id.run do
  let mut seen := Array.replicate nv false
  let mut out : List Nat := []
  for (x, _) in xs do
    if x < nv && !seen[x]! then
      seen := seen.set! x true
      out := x :: accOut out
  out
where
  @[inline] accOut (l : List Nat) : List Nat := l

/-- Compact per-variable entry for one jump in Rank-1 anti-affinity representation. -/
structure AntiVarJump where
  jmpIdx : Nat
  w : Nat
  cA : Nat
  cP : Nat
  exclP : List (Nat × Nat)
  exclA : List (Nat × Nat)

@[inline] private partial def bumpAssoc (m : Std.HashMap Nat (List (Nat × Nat))) (k v : Nat) :
    Std.HashMap Nat (List (Nat × Nat)) :=
  let cur := m.getD k []
  let rec inc : List (Nat × Nat) → Option (List (Nat × Nat))
    | [] => none
    | (x, c) :: xs => if Nat.beq x v then some ((x, c + 1) :: xs)
      else (inc xs).map ((x, c) :: ·)
  m.insert k ((inc cur).getD ((v, 1) :: cur))

/-- Compact per-variable jump anti-affinity table (`O(|as| + |ps|)` per jump, zero `|ps|^2`). -/
def buildAntiJumpArr (nv : Nat) (jmps : List (Nat × List (Option Nat) × List Nat)) :
    Array (List AntiVarJump) × Nat := Id.run do
  let mut varArr : Array (List AntiVarJump) := Array.replicate nv []
  let mut k : Nat := 0
  for (w, as, ps) in jmps do
    if w > 0 && !ps.isEmpty && !as.isEmpty then
      let mut psCnt : Std.HashMap Nat Nat := Std.HashMap.emptyWithCapacity (ps.length * 2)
      for p in ps do psCnt := psCnt.insert p (psCnt.getD p 0 + 1)
      let mut asCnt : Std.HashMap Nat Nat := Std.HashMap.emptyWithCapacity (ps.length * 2)
      let mut psByX : Std.HashMap Nat (List (Nat × Nat)) := {}
      let mut xsByP : Std.HashMap Nat (List (Nat × Nat)) := {}
      let mut vars : Std.HashSet Nat := Std.HashSet.emptyWithCapacity (ps.length * 3)
      for p in ps do if p < nv then vars := vars.insert p
      for (ao, p) in as.zip ps do
        if let some x := ao then
          if x < nv then
            vars := vars.insert x
            asCnt := asCnt.insert x (asCnt.getD x 0 + 1)
            if !Nat.beq x p && p < nv then
              psByX := bumpAssoc psByX x p
              xsByP := bumpAssoc xsByP p x
      for u in vars do
        let cA := asCnt.getD u 0
        let cP := psCnt.getD u 0
        let ep := (psByX.getD u []).lmap fun (p, cnt) => (p, cnt * psCnt.getD p 0)
        let ea := (xsByP.getD u []).lmap fun (x, cnt) => (x, cnt * cP)
        let e : AntiVarJump := { jmpIdx := k, w, cA, cP, exclP := ep, exclA := ea }
        varArr := varArr.set! u (e :: varArr[u]!)
      k := k + 1
  (varArr, k)

/-- Increment jump anti-affinity register sums when `u` is assigned `.gpr r`. -/
def addAntiHome (numG : Nat) (entries : List AntiVarJump) (r : Nat)
    (aSum pSum : Array Nat) : Array Nat × Array Nat :=
  if r ≥ numG then (aSum, pSum)
  else
    entries.lfoldl (fun (aS, pS) e =>
      let idx := e.jmpIdx * numG + r
      let aS1 := if e.cA > 0 && idx < aS.size then aS.set! idx (aS[idx]! + e.cA * e.w) else aS
      let pS1 := if e.cP > 0 && idx < pS.size then pS.set! idx (pS[idx]! + e.cP * e.w) else pS
      (aS1, pS1)) (aSum, pSum)

/-- Update jump anti-affinity register sums when `u` moves `.gpr rOld -> .gpr rNew`. -/
def moveAntiHome (numG : Nat) (entries : List AntiVarJump) (rOld rNew : Nat)
    (aSum pSum : Array Nat) : Array Nat × Array Nat :=
  entries.lfoldl (fun (aS, pS) e =>
    let base := e.jmpIdx * numG
    let aS1 := if e.cA > 0 && rOld < numG && rNew < numG then
        let i0 := base + rOld; let i1 := base + rNew
        let d := e.cA * e.w
        let a0 := if i0 < aS.size then aS.set! i0 (aS[i0]! - d) else aS
        if i1 < a0.size then a0.set! i1 (a0[i1]! + d) else a0
      else aS
    let pS1 := if e.cP > 0 && rOld < numG && rNew < numG then
        let i0 := base + rOld; let i1 := base + rNew
        let d := e.cP * e.w
        let p0 := if i0 < pS.size then pS.set! i0 (pS[i0]! - d) else pS
        if i1 < p0.size then p0.set! i1 (p0[i1]! + d) else pS
      else pS
    (aS1, pS1)) (aSum, pSum)

private partial def addScaledRow (base scale r : Nat) (src an : Array Nat) : Array Nat :=
  if hr : r < an.size then
    let v := an[r] + scale * src.getD (base + r) 0
    addScaledRow base scale (r + 1) src (an.set r v)
  else an

private partial def subExclList {C : Type} (w : Nat) (hArr : Array (Home C)) :
    List (Nat × Nat) → Array Nat → Array Nat
  | [], an => an
  | (v, m) :: rest, an =>
    if let .gpr rv := hArr.getD v .none then
      let an1 := if hr : rv < an.size then an.set rv (an[rv] - m * w) else an
      subExclList w hArr rest an1
    else subExclList w hArr rest an

/-- Add Rank-1 jump anti-affinity weights for `u` across registers `0..numG-1`. -/
def addAntiFromJumps {C : Type} (numG u : Nat) (entries : List AntiVarJump)
    (aSum pSum : Array Nat) (hArr : Array (Home C)) (an : Array Nat) : Array Nat :=
  let uReg? : Option Nat := match hArr.getD u .none with | .gpr ru => some ru | _ => none
  entries.lfoldl (fun acc e =>
    let base := e.jmpIdx * numG
    let acc1 := if e.cA > 0 then
        let a1 := addScaledRow base e.cA 0 pSum acc
        let a2 := match uReg? with
          | some ru => if hr : ru < a1.size then a1.set ru (a1[ru] - e.cA * e.cP * e.w) else a1
          | none => a1
        subExclList e.w hArr e.exclP a2
      else acc
    if e.cP > 0 then
      let a1 := addScaledRow base e.cP 0 aSum acc1
      let a2 := match uReg? with
        | some ru => if hr : ru < a1.size then a1.set ru (a1[ru] - e.cP * e.cA * e.w) else a1
        | none => a1
      subExclList e.w hArr e.exclA a2
    else acc1) an

/-- Compute Rank-1 jump anti-affinity weight for `u` at a single register `r`. -/
def antiVarAtReg {C : Type} (numG u r : Nat) (entries : List AntiVarJump)
    (aSum pSum : Array Nat) (hArr : Array (Home C)) : Nat :=
  let isUR := match hArr.getD u .none with | .gpr ru => Nat.beq ru r | _ => false
  entries.lfoldl (fun acc e =>
    let idx := e.jmpIdx * numG + r
    let sA := if e.cA > 0 then
        let tot := e.cA * pSum.getD idx 0
        let selfSub := if isUR then e.cA * e.cP * e.w else 0
        let exSub := e.exclP.lfoldl (fun s (p, m) =>
          match hArr.getD p .none with
          | .gpr rp => if Nat.beq rp r then s + m * e.w else s
          | _ => s) 0
        tot - (selfSub + exSub)
      else 0
    let sP := if e.cP > 0 then
        let tot := e.cP * aSum.getD idx 0
        let selfSub := if isUR then e.cP * e.cA * e.w else 0
        let exSub := e.exclA.lfoldl (fun s (x, m) =>
          match hArr.getD x .none with
          | .gpr rx => if Nat.beq rx r then s + m * e.w else s
          | _ => s) 0
        tot - (selfSub + exSub)
      else 0
    acc + sA + sP) 0

private def assocCount (xs : List (Nat × Nat)) (v : Nat) : Nat :=
  xs.lfoldl (fun s (u, c) => if Nat.beq u v then s + c else s) 0

/-- Exact symmetric anti-affinity edge weight `(u, v)` (`u ≠ v`) from Rank-1 jump entries. -/
def antiPairFromJumps (v : Nat) (uEntries vEntries : List AntiVarJump) : Nat :=
  uEntries.lfoldl (fun acc eu =>
    match vEntries.lfind? (fun ev => Nat.beq ev.jmpIdx eu.jmpIdx) with
    | none => acc
    | some ev =>
      let fwd := if eu.cA > 0 && ev.cP > 0 then
          eu.w * (eu.cA * ev.cP - assocCount eu.exclP v) else 0
      let rev := if eu.cP > 0 && ev.cA > 0 then
          eu.w * (eu.cP * ev.cA - assocCount eu.exclA v) else 0
      acc + fwd + rev) 0

def swapColorsArrCore {I : Isa} (c : Ctx I) (order : List (Nat × Nat))
    (interf : Array (List Nat)) (affArr antiArr abiGArr : Array (List (Nat × Nat)))
    (zextArr armEvArr _varBlksArr : Array (List Nat)) (forceEv : Trie (List Nat))
    (usedCs : List Nat) (armShareFn : Nat → Nat → Bool)
    (useJumps : Bool) (numG : Nat) (varAnti : Array (List AntiVarJump))
    (hArr0 : Array (Home I.Cond)) (aSum0 pSum0 : Array Nat)
    (abiVArr : Array (List (Nat × Nat)) := #[]) :
    Array (Home I.Cond) × Array Nat × Array Nat :=
  let forceArr := markForceArr hArr0.size forceEv
  let canMoveArr : Array Bool := Id.run do
    let nv := hArr0.size
    let mut a := Array.replicate nv false
    for x in [0:nv] do
      a := a.set! x ((armEvArr.getD x []).isEmpty && !forceArr[x]! && (zextArr.getD x []).isEmpty)
    a
  let canMove (x : Nat) : Bool := canMoveArr.getD x false
  let edgeSum (arr : Array (List (Nat × Nat))) (u v : Nat) : Nat :=
    (arr.getD u []).lfoldl (fun s (z, w) => if Nat.beq z v then s + w else s) 0
  let scoreExclBothVec (hArr : Array (Home I.Cond))
      (u excl r1 r2 : Nat) : Nat × Nat × Nat × Nat :=
    let (p1_0, p2_0) := (abiVArr.getD u []).lfoldl (fun (s1, s2) (r', w) =>
      (if Nat.beq r1 r' then s1 + w else s1, if Nat.beq r2 r' then s2 + w else s2)) (0, 0)
    let (p1, p2) := (affArr.getD u []).lfoldl (fun (s1, s2) (v, w) =>
      if Nat.beq v excl then (s1, s2)
      else match hArr.getD v .none with
        | .vec rv =>
          (if Nat.beq r1 rv then s1 + w else s1, if Nat.beq r2 rv then s2 + w else s2)
        | _ => (s1, s2)) (p1_0, p2_0)
    let (a1, a2) := (antiArr.getD u []).lfoldl (fun (s1, s2) (v, w) =>
      if Nat.beq v excl then (s1, s2)
      else match hArr.getD v .none with
        | .vec rv =>
          (if Nat.beq r1 rv then s1 + w else s1, if Nat.beq r2 rv then s2 + w else s2)
        | _ => (s1, s2)) (0, 0)
    (p1, a1, p2, a2)
  let scoreExclBoth (hArr : Array (Home I.Cond)) (aS pS : Array Nat)
      (u excl r1 r2 : Nat) : Nat × Nat × Nat × Nat :=
    let (p1_0, p2_0) := (abiGArr.getD u []).lfoldl (fun (s1, s2) (r', w) =>
      (if Nat.beq r1 r' then s1 + w else s1, if Nat.beq r2 r' then s2 + w else s2)) (0, 0)
    let (p1, p2) := (affArr.getD u []).lfoldl (fun (s1, s2) (v, w) =>
      if Nat.beq v excl then (s1, s2)
      else match hArr.getD v .none with
        | .gpr rv =>
          (if Nat.beq r1 rv then s1 + w else s1, if Nat.beq r2 rv then s2 + w else s2)
        | _ => (s1, s2)) (p1_0, p2_0)
    let (a1, a2) :=
      if useJumps then
        let uE := varAnti.getD u []
        if uE.isEmpty then (0, 0)
        else
          let s1 := antiVarAtReg numG u r1 uE aS pS hArr
          let s2 := antiVarAtReg numG u r2 uE aS pS hArr
          let subW := match hArr.getD excl .none with
            | .gpr re =>
              if Nat.beq re r1 || Nat.beq re r2 then
                antiPairFromJumps excl uE (varAnti.getD excl [])
              else 0
            | _ => 0
          let s1' := if let .gpr re := hArr.getD excl .none then
              if Nat.beq re r1 then s1 - subW else s1 else s1
          let s2' := if let .gpr re := hArr.getD excl .none then
              if Nat.beq re r2 then s2 - subW else s2 else s2
          (s1', s2')
      else
        (antiArr.getD u []).lfoldl (fun (s1, s2) (v, w) =>
          if Nat.beq v excl then (s1, s2)
          else match hArr.getD v .none with
            | .gpr rv =>
              (if Nat.beq r1 rv then s1 + w else s1, if Nat.beq r2 rv then s2 + w else s2)
            | _ => (s1, s2)) (0, 0)
    (p1, a1, p2, a2)
  let stepSwap (st : Array (Home I.Cond) × Array Nat × Array Nat) (x : Nat) :
      Array (Home I.Cond) × Array Nat × Array Nat :=
    let (hArr, aS, pS) := st
    if !canMove x then (hArr, aS, pS)
    else match hArr.getD x .none with
      | .gpr rx =>
        let isCaller := Nat.blt rx c.nGpr
        let cands0 := if isCaller then c.gAlloc else usedCs
        let ng := cands0.lfoldl max rx + 1
        let xI := interf.getD x []
        let (blkCnt, blkVar) := xI.lfoldl (fun (cnt, bv) y =>
          match hArr.getD y .none with
          | .gpr ry =>
            if ry < cnt.size then
              let c0 := cnt[ry]!
              if Nat.ble 2 c0 || armShareFn y x then (cnt, bv)
              else
                let bv' := if c0 == 0 then bv.set! ry y else bv
                (cnt.set! ry (c0 + 1), bv')
            else (cnt, bv)
          | _ => (cnt, bv)) (Array.replicate ng 0, Array.replicate ng 0)
        let eligible := cands0.lfilterMap fun ry =>
          if Nat.beq ry rx || blkCnt.getD ry 0 != 1 then none
          else
            let y := blkVar.getD ry 0
            if !canMove y then none
            else
              let yBlocked := (interf.getD y []).lany fun z =>
                match hArr.getD z .none with
                | .gpr rz => Nat.beq rz rx && !Nat.beq z x && !armShareFn z y
                | _ => false
              if yBlocked then none else some (y, ry)
        if eligible.isEmpty then (hArr, aS, pS)
        else
          let prefX0 := (abiGArr.getD x []).lfoldl (fun a (r, w) =>
            if r < a.size then a.set! r (a[r]! + w) else a) (Array.replicate ng 0)
          let prefX := (affArr.getD x []).lfoldl (fun a (v, w) =>
            match hArr.getD v .none with
            | .gpr rv => if rv < a.size then a.set! rv (a[rv]! + w) else a
            | _ => a) prefX0
          let xE := if useJumps then varAnti.getD x [] else []
          let antiX :=
            if useJumps then
              if xE.isEmpty then Array.replicate ng 0
              else addAntiFromJumps numG x xE aS pS hArr (Array.replicate ng 0)
            else
              (antiArr.getD x []).lfoldl (fun a (v, w) =>
                match hArr.getD v .none with
                | .gpr rv => if rv < a.size then a.set! rv (a[rv]! + w) else a
                | _ => a) (Array.replicate ng 0)
          let best := eligible.lfoldl (fun (b : Option (Nat × Nat × Nat × Nat)) (y, ry) =>
            let pxO := prefX.getD rx 0
            let axO := antiX.getD rx 0
            let pxN := prefX.getD ry 0 - edgeSum affArr x y
            let antiXY := if useJumps then
                if xE.isEmpty then 0 else antiPairFromJumps y xE (varAnti.getD y [])
              else edgeSum antiArr x y
            let axN := antiX.getD ry 0 - antiXY
            let (pyO, ayO, pyN, ayN) := scoreExclBoth hArr aS pS y x ry rx
            let pOld := pxO + pyO; let anOld := axO + ayO
            let pNew := pxN + pyN; let anNew := axN + ayN
            let lhs := pNew + anOld; let rhs := pOld + anNew
            let ok := Nat.ble (rhs + 1) lhs ||
              (Nat.beq lhs rhs && Nat.ble (anNew + 1) anOld)
            if !ok then b
            else
              let gain := lhs - rhs
              let anDrop := anOld - anNew
              match b with
              | none => some (y, ry, gain, anDrop)
              | some (_, _, bg, ba) =>
                if Nat.blt bg gain || (Nat.beq gain bg && Nat.blt ba anDrop) then
                  some (y, ry, gain, anDrop)
                else b) none
          match best with
          | some (y, ry, _, _) =>
            let h1 := (hArr.set! x (.gpr ry)).set! y (.gpr rx)
            if useJumps then
              let (a1, p1) := moveAntiHome numG xE rx ry aS pS
              let (a2, p2) := moveAntiHome numG (varAnti.getD y []) ry rx a1 p1
              (h1, a2, p2)
            else (h1, aS, pS)
          | none => (hArr, aS, pS)
      | .vec vx =>
        let nvR := c.vAlloc.lfoldl max vx + 1
        let xI := interf.getD x []
        let (blkCnt, blkVar) := xI.lfoldl (fun (cnt, bv) y =>
          match hArr.getD y .none with
          | .vec vy =>
            if vy < cnt.size then
              let c0 := cnt[vy]!
              if Nat.ble 2 c0 || armShareFn y x then (cnt, bv)
              else
                let bv' := if c0 == 0 then bv.set! vy y else bv
                (cnt.set! vy (c0 + 1), bv')
            else (cnt, bv)
          | _ => (cnt, bv)) (Array.replicate nvR 0, Array.replicate nvR 0)
        let eligible := c.vAlloc.lfilterMap fun vy =>
          if Nat.beq vy vx || blkCnt.getD vy 0 != 1 then none
          else
            let y := blkVar.getD vy 0
            if !canMove y then none
            else
              let yBlocked := (interf.getD y []).lany fun z =>
                match hArr.getD z .none with
                | .vec vz => Nat.beq vz vx && !Nat.beq z x && !armShareFn z y
                | _ => false
              if yBlocked then none else some (y, vy)
        if eligible.isEmpty then (hArr, aS, pS)
        else
          let prefX0 := (abiVArr.getD x []).lfoldl (fun a (r, w) =>
            if r < a.size then a.set! r (a[r]! + w) else a) (Array.replicate nvR 0)
          let prefX := (affArr.getD x []).lfoldl (fun a (v, w) =>
            match hArr.getD v .none with
            | .vec rv => if rv < a.size then a.set! rv (a[rv]! + w) else a
            | _ => a) prefX0
          let antiX := (antiArr.getD x []).lfoldl (fun a (v, w) =>
            match hArr.getD v .none with
            | .vec rv => if rv < a.size then a.set! rv (a[rv]! + w) else a
            | _ => a) (Array.replicate nvR 0)
          let best := eligible.lfoldl (fun (b : Option (Nat × Nat × Nat × Nat)) (y, vy) =>
            let pxO := prefX.getD vx 0; let axO := antiX.getD vx 0
            let pxN := prefX.getD vy 0 - edgeSum affArr x y
            let axN := antiX.getD vy 0 - edgeSum antiArr x y
            let (pyO, ayO, pyN, ayN) := scoreExclBothVec hArr y x vy vx
            let pOld := pxO + pyO; let anOld := axO + ayO
            let pNew := pxN + pyN; let anNew := axN + ayN
            let lhs := pNew + anOld; let rhs := pOld + anNew
            let ok := Nat.ble (rhs + 1) lhs ||
              (Nat.beq lhs rhs && Nat.ble (anNew + 1) anOld)
            if !ok then b
            else
              let gain := lhs - rhs; let anDrop := anOld - anNew
              match b with
              | none => some (y, vy, gain, anDrop)
              | some (_, _, bg, ba) =>
                if Nat.blt bg gain || (Nat.beq gain bg && Nat.blt ba anDrop) then
                  some (y, vy, gain, anDrop)
                else b) none
          match best with
          | some (y, vy, _, _) => ((hArr.set! x (.vec vy)).set! y (.vec vx), aS, pS)
          | none => (hArr, aS, pS)
      | _ => (hArr, aS, pS)
  order.lfoldl (fun st (_, x) => stepSwap st x) (hArr0, aSum0, pSum0)

def swapColorsArr {I : Isa} (c : Ctx I) (order : List (Nat × Nat))
    (interf : Array (List Nat)) (affArr antiArr abiGArr : Array (List (Nat × Nat)))
    (zextArr armEvArr varBlksArr : Array (List Nat)) (forceEv : Trie (List Nat))
    (usedCs : List Nat) (armShareFn : Nat → Nat → Bool)
    (hArr0 : Array (Home I.Cond)) : Array (Home I.Cond) :=
  (swapColorsArrCore c order interf affArr antiArr abiGArr zextArr armEvArr varBlksArr forceEv
    usedCs armShareFn false 0 #[] hArr0 #[] #[]).1

private partial def markInterfList (x nv tag : Nat) :
    List Nat → Array Nat → Array Nat → List Nat → Array Nat × Array Nat × List Nat
  | [], stamp, cnt, ordRev => (stamp, cnt, ordRev)
  | y :: ys, stamp, cnt, ordRev =>
    if !Nat.beq y x && y < nv then
      if hy : y < stamp.size then
        if stamp[y] == tag then
          let cnt1 := if hc : y < cnt.size then cnt.set y (cnt[y] + 1) else cnt
          markInterfList x nv tag ys stamp cnt1 ordRev
        else
          let cnt1 := if hc : y < cnt.size then cnt.set y 1 else cnt
          markInterfList x nv tag ys (stamp.set y tag) cnt1 (y :: ordRev)
      else markInterfList x nv tag ys stamp cnt ordRev
    else markInterfList x nv tag ys stamp cnt ordRev

private partial def markInterfChunks (x nv tag : Nat) :
    List (List Nat) → Array Nat → Array Nat → List Nat → Array Nat × Array Nat × List Nat
  | [], stamp, cnt, ordRev => (stamp, cnt, ordRev)
  | ys :: rest, stamp, cnt, ordRev =>
    let (s1, c1, o1) := markInterfList x nv tag ys stamp cnt ordRev
    markInterfChunks x nv tag rest s1 c1 o1

private partial def revBuildInterf (keepMult : Array Bool) (cnt : Array Nat) (ord : List Nat)
    (ma : List (Nat × Nat)) : List Nat → List Nat × List (Nat × Nat)
  | [] => (ord, ma)
  | y :: ys =>
    let ma1 := if keepMult.isEmpty || keepMult.getD y false then
        (y, cnt.getD y 1) :: ma
      else ma
    revBuildInterf keepMult cnt (y :: ord) ma1 ys

private partial def extractInterfFastGo (nv x : Nat) (keepMult : Array Bool)
    (fwd : Array (List (List Nat))) (rev : Array (List Nat)) (stamp cnt : Array Nat)
    (da : Array (List Nat)) (ma : Array (List (Nat × Nat))) :
    Array (List Nat) × Array (List (Nat × Nat)) :=
  if x < nv then
    let fxs := fwd[x]!
    let rxs := rev[x]!
    if fxs.isEmpty && rxs.isEmpty then
      extractInterfFastGo nv (x + 1) keepMult fwd rev stamp cnt (da.push []) (ma.push [])
    else match fxs, rxs with
      | [[y]], [] =>
        if !Nat.beq y x && y < nv then
          let p := if keepMult.isEmpty || keepMult.getD y false then [(y, 1)] else []
          extractInterfFastGo nv (x + 1) keepMult fwd rev stamp cnt (da.push [y]) (ma.push p)
        else
          extractInterfFastGo nv (x + 1) keepMult fwd rev stamp cnt (da.push []) (ma.push [])
      | [], [y] =>
        let p := if keepMult.isEmpty || keepMult.getD y false then [(y, 1)] else []
        extractInterfFastGo nv (x + 1) keepMult fwd rev stamp cnt (da.push [y]) (ma.push p)
      | _, _ =>
        let tag := x + 1
        let (s1, c1, o1) := markInterfChunks x nv tag fxs stamp cnt []
        let (s2, c2, o2) := markInterfList x nv tag rxs s1 c1 o1
        let (ord, pairs) := revBuildInterf keepMult c2 [] [] o2
        extractInterfFastGo nv (x + 1) keepMult fwd rev s2 c2 (da.push ord) (ma.push pairs)
  else (da, ma)

/-- Single-pass push + linear-stamp `O(E + nv)` interference dedup/multiplicity builder. -/
def buildInterfCSR (nv : Nat) (di0 : List (Nat × List Nat))
    (keepMult : Array Bool := #[]) : Array (List Nat) × Array (List (Nat × Nat)) :=
  let fwd := di0.lfoldl (fun (a : Array (List (List Nat))) (z, ys) =>
    if hz : z < a.size then
      if ys.isEmpty then a else a.set z (ys :: a[z])
    else a) (Array.replicate nv [])
  let rev := di0.lfoldl (fun (a : Array (List Nat)) (z, ys) =>
    if z < nv then
      ys.lfoldl (fun (a : Array (List Nat)) y =>
        if hy : y < a.size then
          if !Nat.beq y z then a.set y (z :: a[y]) else a
        else a) a
    else a) (Array.replicate nv [])
  extractInterfFastGo nv 0 keepMult fwd rev (Array.replicate nv 0) (Array.replicate nv 0)
    (Array.mkEmpty nv) (Array.mkEmpty nv)

private partial def accumAntiList (tag : Nat) :
    List (Nat × Nat) → Array Nat → Array Nat → List Nat → Array Nat × Array Nat × List Nat
  | [], stamp, wsum, keys => (stamp, wsum, keys)
  | (y, w) :: rest, stamp, wsum, keys =>
    if hy : y < stamp.size then
      if stamp[y] == tag then
        let ws1 := if hw : y < wsum.size then wsum.set y (wsum[y] + w) else wsum
        accumAntiList tag rest stamp ws1 keys
      else
        let ws1 := if hw : y < wsum.size then wsum.set y w else wsum
        accumAntiList tag rest (stamp.set y tag) ws1 (y :: keys)
    else accumAntiList tag rest stamp wsum keys

private partial def buildAntiPairs (wsum : Array Nat) (acc : List (Nat × Nat)) :
    List Nat → List (Nat × Nat)
  | [] => acc
  | y :: ys => buildAntiPairs wsum ((y, wsum.getD y 0) :: acc) ys

private partial def extractAntiFastGo (nv x : Nat) (adj : Array (List (Nat × Nat)))
    (stamp wsum : Array Nat) (out : Array (List (Nat × Nat))) :
    Array (List (Nat × Nat)) :=
  if x < nv then
    match adj[x]! with
    | [] => extractAntiFastGo nv (x + 1) adj stamp wsum (out.push [])
    | [(y, w)] => extractAntiFastGo nv (x + 1) adj stamp wsum (out.push [(y, w)])
    | ys =>
      let (s1, ws1, keys) := accumAntiList (x + 1) ys stamp wsum []
      extractAntiFastGo nv (x + 1) adj s1 ws1 (out.push (buildAntiPairs ws1 [] keys))
  else out

/-- Single-pass push + linear-stamp `O(E + nv)` symmetric anti-affinity aggregator. -/
def aggregateAntiCSR (nv : Nat) (edges : List (Nat × Nat × Nat)) :
    Array (List (Nat × Nat)) :=
  let adj := edges.lfoldl (fun (a : Array (List (Nat × Nat))) (u, v, w) =>
    if !Nat.beq u v && u < nv && v < nv then
      let a1 := if hu : u < a.size then a.set u ((v, w) :: a[u]) else a
      if hv : v < a1.size then a1.set v ((u, w) :: a1[v]) else a1
    else a) (Array.replicate nv [])
  extractAntiFastGo nv 0 adj (Array.replicate nv 0) (Array.replicate nv 0) (Array.mkEmpty nv)

/-- Compute `(forbSlots, forbBkSlots)` for variable `x` only when needed (spill or backup). -/
def calcForbSlotsFast {C : Type} (hArr : Array (Home C))
    (bkArr : Array (Option (Nat × SlotWidth × Bool))) (xI peers : List Nat) :
    List (Nat × Nat) × List (Nat × Nat) :=
  let fs0 := xI.lfoldl (fun ss y =>
    let ss := match hArr.getD y .none with | .slot b w => (b, w.slots) :: ss | _ => ss
    match bkArr.getD y none with | some (b, w, _) => (b, w.slots) :: ss | none => ss) []
  let fs := peers.lfoldl (fun ss y =>
    match bkArr.getD y none with | some (b, w, _) => (b, w.slots) :: ss | none => ss) fs0
  let fbk := peers.lfoldl (fun ss y =>
    match hArr.getD y .none with | .slot b w => (b, w.slots) :: ss | _ => ss) fs
  (fs, fbk)

/-- 64-bit population count (exact for `0..64` register/slot bitmasks). -/
def popcount64 (x : UInt64) : Nat :=
  let m1 : UInt64 := 0x5555555555555555
  let m2 : UInt64 := 0x3333333333333333
  let m4 : UInt64 := 0x0f0f0f0f0f0f0f0f
  let h01 : UInt64 := 0x0101010101010101
  let x := x - ((x >>> 1) &&& m1)
  let x := (x &&& m2) + ((x >>> 2) &&& m2)
  let x := (x + (x >>> 4)) &&& m4
  (((x * h01) >>> 56) &&& (0x7f : UInt64)).toNat

@[inline] private def bitPos64 (p : UInt64) : Nat :=
  (if (p &&& (0xffffffff00000000 : UInt64)) != 0 then 32 else 0) +
  (if (p &&& (0xffff0000ffff0000 : UInt64)) != 0 then 16 else 0) +
  (if (p &&& (0xff00ff00ff00ff00 : UInt64)) != 0 then 8 else 0) +
  (if (p &&& (0xf0f0f0f0f0f0f0f0 : UInt64)) != 0 then 4 else 0) +
  (if (p &&& (0xcccccccccccccccc : UInt64)) != 0 then 2 else 0) +
  (if (p &&& (0xaaaaaaaaaaaaaaaa : UInt64)) != 0 then 1 else 0)

@[inline] private def addSlotMaskPair (m : UInt64) (ov : List (Nat × Nat)) (b k : Nat) :
    UInt64 × List (Nat × Nat) :=
  if b + k ≤ 64 then
    let bits : UInt64 := if k == 1 then (1 : UInt64) <<< b.toUInt64
      else if k == 2 then (3 : UInt64) <<< b.toUInt64
      else (((1 : UInt64) <<< k.toUInt64) - 1) <<< b.toUInt64
    (m ||| bits, ov)
  else (m, (b, k) :: ov)

private partial def collectSlotMasksXI {C : Type} (hArr : Array (Home C))
    (bkArr : Array (Option (Nat × SlotWidth × Bool))) :
    List Nat → UInt64 → List (Nat × Nat) → UInt64 × List (Nat × Nat)
  | [], m, ov => (m, ov)
  | y :: ys, m, ov =>
    let (m1, ov1) := match hArr.getD y .none with
      | .slot b w => addSlotMaskPair m ov b w.slots
      | _ => (m, ov)
    let (m2, ov2) := match bkArr.getD y none with
      | some (b, w, _) => addSlotMaskPair m1 ov1 b w.slots
      | none => (m1, ov1)
    collectSlotMasksXI hArr bkArr ys m2 ov2

private partial def collectBkSlotMasks (bkArr : Array (Option (Nat × SlotWidth × Bool))) :
    List Nat → UInt64 → List (Nat × Nat) → UInt64 × List (Nat × Nat)
  | [], m, ov => (m, ov)
  | y :: ys, m, ov =>
    match bkArr.getD y none with
    | some (b, w, _) =>
      let (m1, ov1) := addSlotMaskPair m ov b w.slots
      collectBkSlotMasks bkArr ys m1 ov1
    | none => collectBkSlotMasks bkArr ys m ov

private partial def collectHomeSlotMasks {C : Type} (hArr : Array (Home C)) :
    List Nat → UInt64 → List (Nat × Nat) → UInt64 × List (Nat × Nat)
  | [], m, ov => (m, ov)
  | y :: ys, m, ov =>
    match hArr.getD y .none with
    | .slot b w =>
      let (m1, ov1) := addSlotMaskPair m ov b w.slots
      collectHomeSlotMasks hArr ys m1 ov1
    | _ => collectHomeSlotMasks hArr ys m ov

@[inline] def slotRangeFreeMask (b k : Nat) (m : UInt64) (ov : List (Nat × Nat)) : Bool :=
  let okMask :=
    if b + k ≤ 64 then
      let bits : UInt64 := if k == 1 then (1 : UInt64) <<< b.toUInt64
        else if k == 2 then (3 : UInt64) <<< b.toUInt64
        else (((1 : UInt64) <<< k.toUInt64) - 1) <<< b.toUInt64
      (m &&& bits) == 0
    else true
  okMask && (ov.isEmpty || !(ov.lany fun (bi, ki) => rangesOverlap b k bi ki))

/-- Fast `UInt64`-bitmask `firstFreeSlotRange` over slots `0..63`, with exact `ov` fallback. -/
partial def firstFreeSlotMaskFast (k : Nat) (m : UInt64) (ov : List (Nat × Nat)) : Nat :=
  if k == 1 && ov.isEmpty && m != 0xffffffffffffffff then
    bitPos64 ((~~~m) &&& (m + 1))
  else
    let rec fallback (fuel s : Nat) : Nat :=
      match fuel with
      | 0 => s
      | f + 1 => if slotRangeFreeMask s k m ov then s else fallback f (s + 1)
    fallback (65 + ov.lfoldl (fun a (b, l) => max a (b + l)) 0) 0

/-- Bitmask of distinct GPRs (< 64) homed for variables in `xs`. -/
def gprHomeMask {C : Type} (homeArr : Array (Home C)) (xs : List Nat) (init : UInt64 := 0) :
    UInt64 :=
  xs.lfoldl (fun m x =>
    match homeArr.getD x .none with
    | .gpr r => if r < 64 then m ||| ((1 : UInt64) <<< r.toUInt64) else m
    | _ => m) init

/-- Bitmask `(mFs, ovFs)` for `calcForbSlotsFast.1` without allocating a `List (Nat × Nat)`. -/
def calcForbFsMaskFast {C : Type} (hArr : Array (Home C))
    (bkArr : Array (Option (Nat × SlotWidth × Bool))) (xI peers : List Nat) :
    UInt64 × List (Nat × Nat) :=
  let (m0, ov0) := collectSlotMasksXI hArr bkArr xI 0 []
  collectBkSlotMasks bkArr peers m0 ov0

/-- Bitmask `(mFbk, ovFbk)` for `calcForbSlotsFast.2` without allocating a `List (Nat × Nat)`. -/
def calcForbFbkMaskFast {C : Type} (hArr : Array (Home C))
    (bkArr : Array (Option (Nat × SlotWidth × Bool))) (xI peers : List Nat) :
    UInt64 × List (Nat × Nat) :=
  let (m0, ov0) := collectSlotMasksXI hArr bkArr xI 0 []
  let (m1, ov1) := collectBkSlotMasks bkArr peers m0 ov0
  collectHomeSlotMasks hArr peers m1 ov1

/-- Bitmask of `.w64` stack slots already homed to affinity partners of uncolored interfering
neighbors of `x`, so spilling `x` does not steal a slot that an uncolored loop-phi update
could coalesce into. -/
def calcAvoidSlotMaskFast {C : Type} (x : Nat) (hArr : Array (Home C))
    (affArr : Array (List (Nat × Nat))) (xI : List Nat) : UInt64 :=
  xI.lfoldl (fun m z =>
    match hArr.getD z .none with
    | .none =>
      (affArr.getD z []).lfoldl (fun m2 (u, _) =>
        if Nat.beq u x then m2
        else match hArr.getD u .none with
          | .slot b .w64 => if b < 64 then m2 ||| ((1 : UInt64) <<< b.toUInt64) else m2
          | _ => m2) m
    | _ => m) 0

/-- Bitmask-backed `pickSlot` matching `Spill.pickSlotFast` over slots `< 64`, avoiding slots
desired by uncolored interfering neighbors when `avoidMask` is non-zero. -/
def pickSlotMaskFast {C : Type} (affs : List (Nat × Nat)) (hArr : Array (Home C))
    (bkArr : Array (Option (Nat × SlotWidth × Bool))) (xI peers : List Nat) (w : SlotWidth)
    (avoidMask : UInt64 := 0) : Nat :=
  let (mFs, ovFs) := calcForbFsMaskFast hArr bkArr xI peers
  let prefB := affs.lfoldl (fun (best : Option (Nat × Nat)) (y, wy) =>
    if let .slot b0 w0 := hArr.getD y .none then
      if slotWidthEq w0 w && slotRangeFreeMask b0 w.slots mFs ovFs then
        match best with
        | some (_, bw) => if Nat.blt bw wy then some (b0, wy) else best
        | none => some (b0, wy)
      else best
    else best) none
  match prefB with
  | some (bp, _) => bp
  | none =>
    let mTry := mFs ||| avoidMask
    if w.slots == 1 && ovFs.isEmpty && avoidMask != 0 && mTry != 0xffffffffffffffff then
      firstFreeSlotMaskFast 1 mTry []
    else firstFreeSlotMaskFast w.slots mFs ovFs

private partial def addAbiPairsArr (pa : Array Nat) (prs : List Nat) :
    List (Nat × Nat) → Array Nat × List Nat
  | [] => (pa, prs)
  | (r, w) :: rest =>
    let pa1 := if hr : r < pa.size then pa.set r (pa[r] + w) else pa
    addAbiPairsArr pa1 prs rest

private partial def addAbiMinPref (wCap div : Nat) (pa : Array Nat) (prs : List Nat) :
    List (Nat × Nat) → Array Nat × List Nat
  | [] => (pa, prs)
  | (r, wy) :: rest =>
    let pa1 := if hr : r < pa.size then pa.set r (pa[r] + min wCap wy / div) else pa
    addAbiMinPref wCap div pa1 (r :: prs) rest

private partial def addAff2PrefGo {C : Type} (x : Nat) (inXI : Nat → Bool) (w : Nat)
    (hArr : Array (Home C)) (abiGArr : Array (List (Nat × Nat)))
    (pa : Array Nat) (prs : List Nat) : List (Nat × Nat) → Array Nat × List Nat
  | [] => (pa, prs)
  | (z, wz) :: rest =>
    if !Nat.beq z x then
      match hArr.getD z .none with
      | .gpr ru =>
        let pa1 := if hr : ru < pa.size then pa.set ru (pa[ru] + min w wz / 4) else pa
        addAff2PrefGo x inXI w hArr abiGArr pa1 (ru :: prs) rest
      | .none =>
        let abis := abiGArr.getD z []
        let (pa1, prs1) := if abis.isEmpty || inXI z then (pa, prs)
          else addAbiMinPref (min w wz) 4 pa prs abis
        addAff2PrefGo x inXI w hArr abiGArr pa1 prs1 rest
      | _ => addAff2PrefGo x inXI w hArr abiGArr pa prs rest
    else addAff2PrefGo x inXI w hArr abiGArr pa prs rest

private partial def addAffPrefGo {C : Type} (x : Nat) (inXI : Nat → Bool) (hArr : Array (Home C))
    (abiGArr affArr : Array (List (Nat × Nat))) (pa : Array Nat) (prs : List Nat) :
    List (Nat × Nat) → Array Nat × List Nat
  | [] => (pa, prs)
  | (y, w) :: rest =>
    match hArr.getD y .none with
    | .gpr ry =>
      let pa1 := if hr : ry < pa.size then pa.set ry (pa[ry] + w) else pa
      addAffPrefGo x inXI hArr abiGArr affArr pa1 (ry :: prs) rest
    | .none =>
      if inXI y then addAffPrefGo x inXI hArr abiGArr affArr pa prs rest
      else
        let abis := abiGArr.getD y []
        let (pa1, prs1) := if abis.isEmpty then (pa, prs) else addAbiMinPref w 2 pa prs abis
        let affs := affArr.getD y []
        let (pa2, prs2) := if affs.isEmpty then (pa1, prs1)
          else addAff2PrefGo x inXI w hArr abiGArr pa1 prs1 affs
        addAffPrefGo x inXI hArr abiGArr affArr pa2 prs2 rest
    | _ => addAffPrefGo x inXI hArr abiGArr affArr pa prs rest

private partial def addAntiArrGo {C : Type} (hArr : Array (Home C)) (an : Array Nat) :
    List (Nat × Nat) → Array Nat
  | [] => an
  | (y, w) :: rest =>
    if let .gpr ry := hArr.getD y .none then
      let an1 := if hr : ry < an.size then an.set ry (an[ry] + w) else an
      addAntiArrGo hArr an1 rest
    else addAntiArrGo hArr an rest

private partial def addAbiMultGo (mult : Nat) (av : Array Nat) : List (Nat × Nat) → Array Nat
  | [] => av
  | (r, w) :: rest =>
    let av1 := if hr : r < av.size then av.set r (av[r] + mult * w) else av
    addAbiMultGo mult av1 rest

private partial def addAbiMultMinGo (mult wu : Nat) (av : Array Nat) : List (Nat × Nat) → Array Nat
  | [] => av
  | (r, w_u) :: rest =>
    let av1 := if hr : r < av.size then av.set r (av[r] + mult * (min wu w_u / 2)) else av
    addAbiMultMinGo mult wu av1 rest

private partial def addAvoidAffGo {C : Type} (x mult : Nat) (hArr : Array (Home C))
    (abiGArr : Array (List (Nat × Nat))) (av : Array Nat) : List (Nat × Nat) → Array Nat
  | [] => av
  | (u, wu) :: rest =>
    if !Nat.beq u x then
      match hArr.getD u .none with
      | .gpr ru =>
        let av1 := if hr : ru < av.size then av.set ru (av[ru] + mult * (wu / 2)) else av
        addAvoidAffGo x mult hArr abiGArr av1 rest
      | .none =>
        let av1 := addAbiMultMinGo mult wu av (abiGArr.getD u [])
        addAvoidAffGo x mult hArr abiGArr av1 rest
      | _ => addAvoidAffGo x mult hArr abiGArr av rest
    else addAvoidAffGo x mult hArr abiGArr av rest

private partial def addAvoidInterfGo {C : Type} (x : Nat) (hArr : Array (Home C))
    (hintArr : Array (Option (Nat × Nat))) (abiGArr affArr : Array (List (Nat × Nat)))
    (hasAffOrAbi : Array Bool) (av : Array Nat) : List (Nat × Nat) → Array Nat
  | [] => av
  | (z, mult) :: rest =>
    match hArr.getD z .none with
    | .none =>
      if hasAffOrAbi.getD z false then
        let abis := abiGArr.getD z []
        let av1 := if abis.isEmpty then av else addAbiMultGo mult av abis
        let affs := affArr.getD z []
        let av2 := if affs.isEmpty then av1 else addAvoidAffGo x mult hArr abiGArr av1 affs
        addAvoidInterfGo x hArr hintArr abiGArr affArr hasAffOrAbi av2 rest
      else addAvoidInterfGo x hArr hintArr abiGArr affArr hasAffOrAbi av rest
    | .slot _ _ =>
      if let some (rh, wh) := hintArr.getD z none then
        let av1 := if hr : rh < av.size then av.set rh (av[rh] + mult * wh) else av
        addAvoidInterfGo x hArr hintArr abiGArr affArr hasAffOrAbi av1 rest
      else addAvoidInterfGo x hArr hintArr abiGArr affArr hasAffOrAbi av rest
    | _ => addAvoidInterfGo x hArr hintArr abiGArr affArr hasAffOrAbi av rest

/-- Pre-weighted GPR register preference accumulator + touched registers (zero tuple boxing). -/
def calcPrefFast {C : Type} (numG x : Nat) (hArr : Array (Home C))
    (abiGArr affArr : Array (List (Nat × Nat))) (xI : List Nat := []) : Array Nat × List Nat :=
  let abiX := abiGArr.getD x []
  let (pa, prs) := addAbiPairsArr (Array.replicate numG 0) (abiX.lmap Prod.fst) abiX
  let inXI : Nat → Bool :=
    if xI.isEmpty then fun _ => false
    else if xI.length ≤ 8 then (natMem · xI)
    else let s := hashSetOfList xI; s.contains
  addAffPrefGo x inXI hArr abiGArr affArr pa prs (affArr.getD x [])

/-- True iff `interfMult[x]` has a `.none` (`hasAffOrAbi`) or hinted `.slot` neighbor. -/
partial def hasActiveAvoidFast {C : Type} (hArr : Array (Home C))
    (hintArr : Array (Option (Nat × Nat))) (hasAffOrAbi : Array Bool) :
    List (Nat × Nat) → Bool
  | [] => false
  | (z, _) :: rest =>
    match hArr.getD z .none with
    | .none =>
      if hasAffOrAbi.getD z false then true
      else hasActiveAvoidFast hArr hintArr hasAffOrAbi rest
    | .slot _ _ =>
      if (hintArr.getD z none).isSome then true
      else hasActiveAvoidFast hArr hintArr hasAffOrAbi rest
    | _ => hasActiveAvoidFast hArr hintArr hasAffOrAbi rest

/-- Avoid-only score array when variable `x` has zero direct `abi`, `aff`, and `anti` edges. -/
def calcAvoidOnlyFast {C : Type} (numG x : Nat) (hArr : Array (Home C))
    (hintArr : Array (Option (Nat × Nat))) (abiGArr affArr : Array (List (Nat × Nat)))
    (interfMult : Array (List (Nat × Nat))) (hasAffOrAbi : Array Bool) : Array Nat :=
  addAvoidInterfGo x hArr hintArr abiGArr affArr hasAffOrAbi (Array.replicate numG 0)
    (interfMult.getD x [])

/-- Pre-weighted GPR register `(antiArr, avoidArr)` accumulator (zero tuple boxing). -/
def calcScoresFast {C : Type} (numG x : Nat) (backEdgeCoal : Bool) (hArr : Array (Home C))
    (hintArr : Array (Option (Nat × Nat)))
    (abiGArr affArr antiArr : Array (List (Nat × Nat)))
    (interfMult : Array (List (Nat × Nat))) (hasAffOrAbi : Array Bool)
    (useJumps : Bool := false) (varAnti : Array (List AntiVarJump) := #[])
    (aSum pSum : Array Nat := #[]) (xI : List Nat := [])
    (affAvoidArr : Array (List (Nat × Nat)) := affArr) :
    Array Nat × List Nat × Array Nat × Array Nat :=
  let (pa, prs) := calcPrefFast numG x hArr abiGArr affArr xI
  let (an, av0) :=
    if useJumps then
      let uE := varAnti.getD x []
      if uE.isEmpty then
        let z := Array.replicate numG 0
        (z, z)
      else
        let an1 := addAntiFromJumps numG x uE aSum pSum hArr (Array.replicate numG 0)
        (an1, if backEdgeCoal then Array.replicate numG 0 else an1.map id)
    else
      let antiX := antiArr.getD x []
      if antiX.isEmpty then
        let z := Array.replicate numG 0
        (z, z)
      else
        let an1 := addAntiArrGo hArr (Array.replicate numG 0) antiX
        (an1, if backEdgeCoal then Array.replicate numG 0 else an1.map id)
  let av := addAvoidInterfGo x hArr hintArr abiGArr affAvoidArr hasAffOrAbi av0
    (interfMult.getD x [])
  (pa, prs, an, av)

/-- Simple direct preference + anti-affinity score arrays for `refineColorsArr`. -/
partial def calcRefineScoresFast {C : Type} (numG x : Nat) (hArr : Array (Home C))
    (abiGArr affArr antiArr : Array (List (Nat × Nat)))
    (useJumps : Bool := false) (varAnti : Array (List AntiVarJump) := #[])
    (aSum pSum : Array Nat := #[]) : Array Nat × Array Nat :=
  let (pa0, _) := addAbiPairsArr (Array.replicate numG 0) [] (abiGArr.getD x [])
  let rec goAff (pa : Array Nat) : List (Nat × Nat) → Array Nat
    | [] => pa
    | (y, w) :: rest =>
      if let .gpr ry := hArr.getD y .none then
        goAff (if hr : ry < pa.size then pa.set ry (pa[ry] + w) else pa) rest
      else goAff pa rest
  let pa := goAff pa0 (affArr.getD x [])
  let an :=
    if useJumps then
      let uE := varAnti.getD x []
      if uE.isEmpty then Array.replicate numG 0
      else addAntiFromJumps numG x uE aSum pSum hArr (Array.replicate numG 0)
    else
      let antiX := antiArr.getD x []
      if antiX.isEmpty then Array.replicate numG 0
      else addAntiArrGo hArr (Array.replicate numG 0) antiX
  (pa, an)

/-- Sum duplicate `(neighbor, weight)` entries in `O(E)`. -/
def aggregateWeightedFast (nv : Nat) (arr : Array (List (Nat × Nat))) :
    Array (List (Nat × Nat)) :=
  extractAntiFastGo nv 0 arr (Array.replicate nv 0) (Array.replicate nv 0) (Array.mkEmpty nv)

/-- Sum duplicate `(neighbor, weight)` entries when adjacency list length exceeds 4. -/
def aggregateWeightedArr (arr : Array (List (Nat × Nat))) : Array (List (Nat × Nat)) :=
  aggregateWeightedFast arr.size arr

def pushArr {α : Type} (arr : Array (List α)) (k : Nat) (v : α) : Array (List α) :=
  if k < arr.size then arr.modify k (v :: ·) else arr

def addRegW (arr : Array Nat) (r w : Nat) : Array Nat :=
  if r < arr.size then arr.modify r (· + w) else arr

def decPtsArr (pids : List Nat) (pb : Array Nat) : Array Nat :=
  pids.lfoldl (fun a p => if p < a.size then a.modify p (· - 1) else a) pb

def incPtsArr (pids : List Nat) (pb : Array Nat) : Array Nat :=
  pids.lfoldl (fun a p => if p < a.size then a.modify p (· + 1) else a) pb

def bestRegPrefArr (prefArr avoidArr : Array Nat) : List Nat → Option Nat
  | [] => none
  | r0 :: rs =>
    some (rs.lfoldl (fun (bestR, bestP, bestA) r =>
      let p := prefArr.getD r 0
      let a := avoidArr.getD r 0
      let better := Nat.ble (bestP + 1) p || (Nat.beq p bestP && Nat.ble (a + 1) bestA)
      if better then (r, p, a) else (bestR, bestP, bestA))
      (r0, prefArr.getD r0 0, avoidArr.getD r0 0)).1

def bestRegNetArr (prefArr antiArr avoidArr : Array Nat) : List Nat → Option Nat
  | [] => none
  | r0 :: rs =>
    let score (r : Nat) := (prefArr.getD r 0, antiArr.getD r 0, avoidArr.getD r 0)
    some (rs.lfoldl (fun (bestR, bestP, bestAn, bestAv) r =>
      let (p, an, av) := score r
      let lhs := p + bestAn
      let rhs := bestP + an
      let better := Nat.ble (rhs + 1) lhs ||
        (Nat.beq lhs rhs && (Nat.ble (an + 1) bestAn ||
          (Nat.beq an bestAn && Nat.ble (av + 1) bestAv)))
      if better then (r, p, an, av) else (bestR, bestP, bestAn, bestAv))
      (r0, score r0)).1

def dedupWithCount (xs : List Nat) : List Nat × List (Nat × Nat) :=
  match xs with
  | [] => ([], [])
  | [x] => ([x], [(x, 1)])
  | _ =>
    let (ordRev, cnts) := xs.lfoldl (fun (ord, m) y =>
      match m.get? y with
      | some c => (ord, m.insert y (c + 1))
      | none => (y :: ord, m.insert y 1))
      ([], (Std.HashMap.emptyWithCapacity xs.length : Std.HashMap Nat Nat))
    let ded := ordRev.reverse
    (ded, ded.lmap fun y => (y, cnts.getD y 1))

/-- Fold over populated `(key, val)` entries of a `Trie` in O(|entries|). -/
private partial def foldTrieGo {α β : Type} [Inhabited β] (f : β → Nat → α → β) :
    Trie α → Nat → Nat → β → β
  | .empty, _, _, acc => acc
  | .node vo e o, key, step, acc =>
    let acc1 := match vo with | some v => f acc key v | none => acc
    foldTrieGo f o (key + 2 * step) (step * 2) (foldTrieGo f e (key + step) (step * 2) acc1)

def foldTrie {α β : Type} (t : Trie α) (key step : Nat) (acc : β) (f : β → Nat → α → β) : β :=
  letI : Inhabited β := ⟨acc⟩
  foldTrieGo f t key step acc

def trieToOptArr {α : Type} (n : Nat) (t : Trie α) : Array (Option α) :=
  foldTrie t 0 1 (Array.replicate n none) fun a i v =>
    if h : i < a.size then a.set i (some v) else a

def trieToArrD {α : Type} (n : Nat) (d : α) (t : Trie α) : Array α :=
  foldTrie t 0 1 (Array.replicate n d) fun a i v =>
    if h : i < a.size then a.set i v else a

@[inline] def setArr {α : Type} (arr : Array α) (i : Nat) (v : α) : Array α :=
  if h : i < arr.size then arr.set i v else arr

def optArrToTrie {α : Type} (arr : Array (Option α)) : Trie α :=
  arrIdxFold arr .empty fun t i v? => match v? with | some v => t.insert i v | none => t
def listArrToTrie {α : Type} (arr : Array (List α)) : Trie (List α) :=
  arrIdxFold arr .empty fun t i xs => if xs.isEmpty then t else t.insert i xs
def boolArrToTrie (arr : Array Bool) : Trie Bool :=
  arrIdxFold arr .empty fun t i b => if b then t.insert i true else t
def homeArrToTrie {C : Type} (arr : Array (Home C)) : Trie (Home C) :=
  arrIdxFold arr .empty fun t i h => match h with | .none => t | _ => t.insert i h

@[inline] def regBit (r : Nat) : UInt64 :=
  (1 : UInt64) <<< r.toUInt64

@[inline] def hasBit (m : UInt64) (r : Nat) : Bool :=
  (m &&& regBit r) != 0

def freshMask (cands : List Nat) (busy : UInt64) : Option Nat :=
  cands.lfind? fun r => !hasBit busy r

def freshMaskAvoid (cands : List Nat) (busy avoid : UInt64) (keep : UInt64 := 0) :
    Option Nat :=
  (cands.lfind? fun r => !hasBit busy r && !hasBit avoid r) <|>
    (if keep == 0 then none else cands.lfind? fun r => !hasBit busy r && !hasBit keep r) <|>
    freshMask cands busy

def homeMasks {C : Type} (homeArr : Array (Home C)) (xs excl1 excl2 : List Nat) :
    UInt64 × UInt64 :=
  xs.lfoldl (fun (gm, vm) x =>
    if !excl1.isEmpty && natMem x excl1 then (gm, vm)
    else if !excl2.isEmpty && natMem x excl2 then (gm, vm)
    else match homeArr.getD x .none with
      | .gpr r => (gm ||| regBit r, vm)
      | .vec v => (gm, vm ||| regBit v)
      | _ => (gm, vm)) (0, 0)

def addAbiArgs (as : List (Option Nat)) (ids : List (Option (Sum Nat Nat))) (mult : Nat)
    (gAcc vAcc : List (Nat × Nat × Nat)) : List (Nat × Nat × Nat) × List (Nat × Nat × Nat) :=
  (as.zip ids).lfoldl (fun (ga, va) (ao, ido) =>
    match ao, ido with
    | some x, some (.inl r) => ((x, r, mult) :: ga, va)
    | some x, some (.inr v) => (ga, (x, v, mult) :: va)
    | _, _ => (ga, va)) (gAcc, vAcc)

def addAffZip (as : List (Option Nat)) (ps : List Nat) (mult : Nat)
    (acc : List (Nat × Nat × Nat)) : List (Nat × Nat × Nat) :=
  (as.zip ps).lfoldl (fun a (ao, p) => match ao with | some x => (x, p, mult) :: a | none => a) acc

def addAntiZip (as : List (Option Nat)) (ps : List Nat) (mult : Nat)
    (acc : List (Nat × Nat × Nat)) : List (Nat × Nat × Nat) :=
  (as.zip ps).lfoldl (fun a (ao, p) =>
    match ao with
    | some x =>
      ps.lfoldl (fun a p' =>
        if Nat.beq p' p || Nat.beq x p' then a else (x, p', mult) :: a) a
    | none => a) acc

/-- Extract `(m, n, srcVar)` when `op` is `.zext m n (.var x)`. -/
def zextVarSrc? {ts : List Ty} (op : Op VNat ts) : Option (Nat × Nat × Nat) :=
  let { sig := _, code, args } := op
  match code, args with
  | .zext m n, (.var x, ()) => some (m, n, x)
  | _, _ => none

partial def blocksWithMin : Tree → List (Nat × Nat × Tree)
  | .let_ _ _ _ _ _ k | .load _ _ _ _ _ k | .store _ _ _ _ _ k
  | .call _ _ _ _ _ _ _ k | .skip _ _ k => blocksWithMin k
  | .jnz _ _ _ _ t e => blocksWithMin t ++ blocksWithMin e
  | .group _ bs k =>
    let gMin := match bs with | .cons l _ _ _ => l | .nil => 0
    collectTB (fun l _ b => (l, gMin, b) :: blocksWithMin b) bs ++ blocksWithMin k
  | .jump .. | .ret .. | .exit .. | .stop _ => []

def blocksWithMinB (gMin : Nat) : TreeBlocks → List (Nat × Nat × Tree) :=
  collectTB (fun l _ b => (l, gMin, b) :: blocksWithMin b)

/-- Identify true loop headers and their scoped loop-body reachability sets (`x ≥ gMin` reaching
header `l`) in a single reverse DFS per block, avoiding false loops on inner `if`/`else` joins. -/
partial def loopBlocksScoped (bs : List (Nat × Nat × Tree)) : Trie Bool × Trie (List Nat) :=
  let rev : Std.HashMap Nat (List Nat) := bs.lfoldl (fun r (l, _, tb) =>
    (allJumps tb).lfoldl (fun r dst => r.insert dst (l :: r.getD dst [])) r) {}
  let maxFuel := bs.length * bs.length + bs.length + 1
  let revReach (target gMin : Nat) : List Nat × Std.HashSet Nat :=
    let rec dfs : Nat → List Nat → Std.HashSet Nat → List Nat → List Nat × Std.HashSet Nat
      | 0, _, vis, acc | _, [], vis, acc => (acc, vis)
      | fuel + 1, x :: xs, vis, acc =>
        if !Nat.ble gMin x || vis.contains x then dfs fuel xs vis acc
        else dfs fuel (rev.getD x [] ++ xs) (vis.insert x) (x :: acc)
    dfs maxFuel (rev.getD target []) {} []
  bs.lfoldl (fun (lps, rch) (l, gMin, _) =>
    let (reach, vis) := revReach l gMin
    if vis.contains l then (lps.insert l true, rch.insert l reach) else (lps, rch))
    (.empty, .empty)

def sortByWeight (_nv : Nat) (xs : List (Nat × Nat)) : List (Nat × Nat) :=
  BlockLayout.mergeSort
    (fun x y => Nat.ble (y.1 + 1) x.1 || (Nat.beq x.1 y.1 && Nat.ble (x.2 + 1) y.2)) xs

partial def firstFreeSlotRange (k : Nat) (forb : List (Nat × Nat)) : Nat :=
  let rec go : Nat → Nat → Nat
    | 0, s => s
    | f + 1, s => if forb.lany fun (s', k') => rangesOverlap s k s' k' then go f (s + 1) else s
  go (forb.length * 8 + 2) 0

partial def firstIp : Tree → Nat
  | .let_ _ ip _ _ _ _ | .load _ ip _ _ _ _ | .store _ ip _ _ _ _ | .call _ ip _ _ _ _ _ _
  | .jnz _ ip _ _ _ _ | .skip _ ip _ | .jump _ ip _ _ _ | .ret _ ip _ _ | .exit _ ip _ _ _
  | .stop ip => ip
  | .group _ _ k => firstIp k

private partial def subInfoTB (go : Tree → Nat × List Nat × List (Nat × Nat × List Nat)) :
    TreeBlocks → Nat × List Nat × List (Nat × Nat × List Nat)
  | .nil => (0, [], [])
  | .cons l _ b bs =>
    let (m1, l1, j1) := go b
    let (m2, l2, j2) := subInfoTB go bs
    (max m1 m2, l :: (l1 ++ l2), j1 ++ j2)

/-- `(max ip, labels declared, jumps (ip, target, args))` of a subtree. -/
partial def subInfo : Tree → Nat × List Nat × List (Nat × Nat × List Nat)
  | .let_ _ ip _ _ _ k | .load _ ip _ _ _ k | .store _ ip _ _ _ k
  | .call _ ip _ _ _ _ _ k | .skip _ ip k =>
    let (m, ls, js) := subInfo k
    (max ip m, ls, js)
  | .jnz _ ip _ _ t e =>
    let (m1, l1, j1) := subInfo t
    let (m2, l2, j2) := subInfo e
    (max ip (max m1 m2), l1 ++ l2, j1 ++ j2)
  | .group _ bs k =>
    let (m1, l1, j1) := subInfo k
    let (m2, l2, j2) := subInfoTB subInfo bs
    (max m1 m2, l1 ++ l2, j1 ++ j2)
  | .jump _ ip j _ args => (ip, [], [(ip, j, tupVarIds args)])
  | .ret _ ip _ _ | .exit _ ip _ _ _ | .stop ip => (ip, [], [])

def subInfoB : TreeBlocks → Nat × List Nat × List (Nat × Nat × List Nat) :=
  subInfoTB subInfo

/-- Region key of block `l` (disjoint from the `jnz` arm keys `2 * ip + {0, 1}`). -/
def blockArmKey (l : Nat) : Nat := 2 ^ 40 + l

def sliceArr {α : Type} [Inhabited α] (arr : Array α) (lo hi : Nat) : List α := Id.run do
  let mut out : List α := []
  let mut i := min hi arr.size
  while lo < i do
    i := i - 1
    out := arr[i]! :: out
  out

def sliceExits (ls : Array Nat) (js : Array (Nat × Nat × Nat × List Nat))
    (extraLbl? : Option Nat) (lLo lHi jLo jHi : Nat) :
    List (Nat × Nat × Nat × List Nat) := Id.run do
  let jEnd := min jHi js.size
  if jEnd ≤ jLo then return []
  let lEnd := min lHi ls.size
  let hasLbls := lLo < lEnd || extraLbl?.isSome
  let mut lsSet : Std.HashSet Nat := {}
  if hasLbls then
    if let some el := extraLbl? then lsSet := lsSet.insert el
    for i in [lLo:lEnd] do lsSet := lsSet.insert ls[i]!
  let mut ex : List (Nat × Nat × Nat × List Nat) := []
  let mut i := jEnd
  while jLo < i do
    i := i - 1
    let e@(_, j, _, _) := js[i]!
    if !(hasLbls && lsSet.contains j) then ex := e :: ex
  ex

def varSlotFast {C : Type} (homeArr : Array (Home C))
    (bkArr : Array (Option (Nat × SlotWidth × Bool))) (x : Nat) : Option (Nat × Nat) :=
  match homeArr.getD x .none with
  | .slot s w => some (s, w.slots)
  | _ => match bkArr.getD x none with
    | some (s, w, _) => some (s, w.slots)
    | none => none

def gprHomesArr {C : Type} (homeArr : Array (Home C)) (xs : List Nat) : List Nat :=
  xs.lfilterMap fun x => match homeArr.getD x .none with | .gpr r => some r | _ => none

def vecHomesArr {C : Type} (homeArr : Array (Home C)) (xs : List Nat) : List Nat :=
  xs.lfilterMap fun x => match homeArr.getD x .none with | .vec v => some v | _ => none

partial def scanSlotPlocBadFastGo {I : Isa} (c : Ctx I) (homeArr : Array (Home I.Cond))
    (bkArr : Array (Option (Nat × SlotWidth × Bool))) (lTrieArr bparamsArr : Array (List Nat))
    (usedCs : List Nat) (bad : Array Bool) : Tree → Array Bool
  | .let_ _ _ _ _ _ k | .load _ _ _ _ _ k | .store _ _ _ _ _ k
  | .call _ _ _ _ _ _ _ k | .skip _ _ k =>
    scanSlotPlocBadFastGo c homeArr bkArr lTrieArr bparamsArr usedCs bad k
  | .jnz _ _ _ _ t1 t2 =>
    scanSlotPlocBadFastGo c homeArr bkArr lTrieArr bparamsArr usedCs
      (scanSlotPlocBadFastGo c homeArr bkArr lTrieArr bparamsArr usedCs bad t1) t2
  | .group _ bs k =>
    foldTB (fun a _ _ b => scanSlotPlocBadFastGo c homeArr bkArr lTrieArr bparamsArr usedCs a b)
      (scanSlotPlocBadFastGo c homeArr bkArr lTrieArr bparamsArr usedCs bad k) bs
  | .jump _ _ j _ _ => Id.run do
    let ps := bparamsArr.getD j []
    if ps.isEmpty then return bad
    let mut liveSlotSet : Std.HashSet Nat := Std.HashSet.emptyWithCapacity 16
    for x in lTrieArr.getD j [] do
      if let some (s', k') := varSlotFast homeArr bkArr x then
        for off in [0:k'] do liveSlotSet := liveSlotSet.insert (s' + off)
    let mut paramSlotCnt : Std.HashMap Nat Nat := Std.HashMap.emptyWithCapacity (ps.length * 2)
    for p in ps do
      if let .slot s' w' := homeArr.getD p .none then
        for off in [0:w'.slots] do
          paramSlotCnt := paramSlotCnt.insert (s' + off) (paramSlotCnt.getD (s' + off) 0 + 1)
    let mut b := bad
    for p in ps do
      if let .slot s w := homeArr.getD p .none then
        if isDirectSlotWidth w then
          let conflict := (List.range w.slots).lany fun off =>
            paramSlotCnt.getD (s + off) 0 > 1 || liveSlotSet.contains (s + off)
          if conflict then
            b := setArr b p true
    b
  | _ => bad

def scanSlotPlocBadFastGoB {I : Isa} (c : Ctx I) (homeArr : Array (Home I.Cond))
    (bkArr : Array (Option (Nat × SlotWidth × Bool))) (lTrieArr bparamsArr : Array (List Nat))
    (usedCs : List Nat) (bad : Array Bool) (bs : TreeBlocks) : Array Bool :=
  foldTB (fun a _ _ b => scanSlotPlocBadFastGo c homeArr bkArr lTrieArr bparamsArr usedCs a b)
    bad bs

def countPlocGprsArr {I : Isa} (banksArr : Array Bank) (homeArr : Array (Home I.Cond))
    (useSlot : Nat → Bool) (ps : List (Nat × Ty)) : Nat :=
  ps.lfoldl (fun n (p, _) =>
    if (banksArr.getD p .gpr).isVec then n
    else match homeArr.getD p .none with
      | .flag _ | .gpr _ | .vec _ => n
      | .slot _ .w64 => if useSlot p then n else n + 1
      | _ => n + 1) 0

def countPlocVecsArr {I : Isa} (banksArr : Array Bank) (homeArr : Array (Home I.Cond))
    (useSlot : Nat → Bool) (ps : List (Nat × Ty)) : Nat :=
  ps.lfoldl (fun n (p, _) =>
    if !(banksArr.getD p .gpr).isVec then n
    else match homeArr.getD p .none with
      | .vec _ | .flag _ | .gpr _ => n
      | .slot _ w => if isDirectSlotWidth w && useSlot p then n else n + 1
      | _ => n + 1) 0

structure FastEmitOut (I : Isa) where
  destArr : Array (Option I.Loc)
  entArr : Array (Option (Entry I.Reg I.VReg I.Cond))
  preArr : Array (Option (PreStep I.Reg I.VReg I.Cond))
  variantArr : Array (Option VariantHint)
  usedCs : List Nat
  finalSlots : Nat
  regInA : Array (List (Nat × Nat × Bool))
  evInA : Array (List Nat)
  lpA : Array (List (Nat × Nat))
  vecElideIps : List Nat := []

/-- One pass of cross-class (`caller ↔ usedCs`) iterative GPR & `.vec` recoloring, preserving `gPb`
pressure budgets, `usedCs`, `zextPeers`, and `armEv`/`forceEv` invariants. -/
partial def refinePassArrCore {I : Isa} (c : Ctx I) (order : List (Nat × Nat))
    (interf gVpArr gCpArr : Array (List Nat)) (affArr antiArr abiGArr : Array (List (Nat × Nat)))
    (zextArr armEvArr : Array (List Nat)) (crossArr : Array Bool)
    (bkArr : Array (Option (Nat × SlotWidth × Bool))) (forceArr : Array Bool)
    (usedCs : List Nat) (armShareFn : Nat → Nat → Bool)
    (useJumps : Bool) (numG : Nat) (varAnti : Array (List AntiVarJump))
    (st0 : Array (Home I.Cond) × Array Nat × Array Nat × Array Nat)
    (numV : Nat := 0) (abiVArr : Array (List (Nat × Nat)) := #[]) :
    Array (Home I.Cond) × Array Nat × Array Nat × Array Nat :=
  let emptyAv : Array Nat := Array.replicate numG 0
  let stepOne (st : Array (Home I.Cond) × Array Nat × Array Nat × Array Nat) (x : Nat) :
      Array (Home I.Cond) × Array Nat × Array Nat × Array Nat :=
    let (hArr, aS, pS, gPb) := st
    if !(armEvArr.getD x []).isEmpty || forceArr.getD x false then (hArr, aS, pS, gPb)
    else match hArr.getD x .none with
      | .gpr rx =>
        let noAnti :=
          if useJumps then (varAnti.getD x []).isEmpty else (antiArr.getD x []).isEmpty
        if (abiGArr.getD x []).isEmpty && (affArr.getD x []).isEmpty && noAnti then
          (hArr, aS, pS, gPb)
        else
        let isCaller := Nat.blt rx c.nGpr
        let xI := interf.getD x []
        let peers := zextArr.getD x []
        let isX := crossArr.getD x false
        let xSplit := isX || (bkArr.getD x none).isSome
        let canCsToCaller :=
          !isCaller && !xSplit && peers.isEmpty && !gPb.isEmpty &&
            (gVpArr.getD x []).lall (fun pid => Nat.ble 1 (gPb.getD pid 0)) &&
            (gCpArr.getD x []).lall (fun pid => Nat.ble 1 (gPb.getD pid 0))
        let cands0 :=
          if isCaller then (if !xSplit then c.gAlloc ++ usedCs else c.gAlloc)
          else (if canCsToCaller then usedCs ++ c.gAlloc else usedCs)
        let rec collectForb (fb : UInt64) : List Nat → UInt64
          | [] => fb
          | y :: rest =>
            let fb' := match hArr.getD y .none with
              | .gpr ry =>
                if !hasBit fb ry && ((armEvArr.getD y []).isEmpty || !armShareFn y x) then
                  fb ||| regBit ry
                else fb
              | _ => fb
            collectForb fb' rest
        let forb0 : UInt64 := collectForb 0 xI
        let forb : UInt64 :=
          if !isCaller || peers.isEmpty then forb0
          else peers.lfoldl (fun fb z =>
            match hArr.getD z .none with
            | .gpr rz =>
              if (xSplit || (bkArr.getD z none).isSome || crossArr.getD z false) &&
                  Nat.ble (rz + 1) c.nGpr then
                fb ||| regBit rz
              else fb
            | _ => fb) forb0
        let cands := cands0.lfilter fun r => !Nat.beq r rx && !hasBit forb r
        if cands.isEmpty then (hArr, aS, pS, gPb)
        else
          let (prefArr, antiArr') :=
            calcRefineScoresFast numG x hArr abiGArr affArr antiArr useJumps varAnti aS pS
          match bestRegNetArr prefArr antiArr' emptyAv (rx :: cands) with
          | some r =>
            if Nat.beq r rx then (hArr, aS, pS, gPb)
            else
              let pNew := prefArr.getD r 0; let anNew := antiArr'.getD r 0
              let pOld := prefArr.getD rx 0; let anOld := antiArr'.getD rx 0
              let better := Nat.ble (pOld + anNew + 1) (pNew + anOld) ||
                (Nat.beq (pNew + anOld) (pOld + anNew) && Nat.ble (anNew + 1) anOld)
              if better then
                let h1 := hArr.set! x (.gpr r)
                let rCaller := Nat.blt r c.nGpr
                let gPb1 :=
                  if gPb.isEmpty || isCaller == rCaller then gPb
                  else if isCaller && !rCaller then
                    if peers.isEmpty then
                      incPtsArr (gCpArr.getD x []) (incPtsArr (gVpArr.getD x []) gPb)
                    else gPb
                  else
                    decPtsArr (gCpArr.getD x []) (decPtsArr (gVpArr.getD x []) gPb)
                if useJumps then
                  let xE := varAnti.getD x []
                  let (a1, p1) := if xE.isEmpty then (aS, pS)
                    else moveAntiHome numG xE rx r aS pS
                  (h1, a1, p1, gPb1)
                else (h1, aS, pS, gPb1)
              else (hArr, aS, pS, gPb)
          | none => (hArr, aS, pS, gPb)
      | .vec vx =>
        if (abiVArr.getD x []).isEmpty && (affArr.getD x []).isEmpty &&
            (antiArr.getD x []).isEmpty then
          (hArr, aS, pS, gPb)
        else
          let xI := interf.getD x []
          let forb : UInt64 := xI.lfoldl (fun fb y =>
            match hArr.getD y .none with
            | .vec vy =>
              if !hasBit fb vy && ((armEvArr.getD y []).isEmpty || !armShareFn y x) then
                fb ||| regBit vy
              else fb
            | _ => fb) 0
          let cands := c.vAlloc.lfilter fun v => !Nat.beq v vx && !hasBit forb v
          if cands.isEmpty then (hArr, aS, pS, gPb)
          else
            let nvR := max numV (c.vAlloc.lfoldl max vx + 1)
            let pref0 := (abiVArr.getD x []).lfoldl (fun a (v, w) =>
              if v < a.size then a.set! v (a[v]! + w) else a) (Array.replicate nvR 0)
            let prefArr := (affArr.getD x []).lfoldl (fun a (y, w) =>
              match hArr.getD y .none with
              | .vec vy => if vy < a.size then a.set! vy (a[vy]! + w) else a
              | _ => a) pref0
            let antiArr' := (antiArr.getD x []).lfoldl (fun a (y, w) =>
              match hArr.getD y .none with
              | .vec vy => if vy < a.size then a.set! vy (a[vy]! + w) else a
              | _ => a) (Array.replicate nvR 0)
            match bestRegNetArr prefArr antiArr' (Array.replicate nvR 0) (vx :: cands) with
            | some v =>
              if Nat.beq v vx then (hArr, aS, pS, gPb)
              else
                let pNew := prefArr.getD v 0; let anNew := antiArr'.getD v 0
                let pOld := prefArr.getD vx 0; let anOld := antiArr'.getD vx 0
                let better := Nat.ble (pOld + anNew + 1) (pNew + anOld) ||
                  (Nat.beq (pNew + anOld) (pOld + anNew) && Nat.ble (anNew + 1) anOld)
                if better then (hArr.set! x (.vec v), aS, pS, gPb) else (hArr, aS, pS, gPb)
            | none => (hArr, aS, pS, gPb)
      | _ => (hArr, aS, pS, gPb)
  order.lfoldl (fun s (_, x) => stepOne s x) st0

/-- Cluster recoloring pass: moves small same-color affinity components `{x, z, ...}` together
from `rx -> ry` to break multi-node local minima (e.g., `{p, p_fast}` in caller-saved `rx` while
call-crossing `p_slow` is pinned in `ry ∈ usedCs`). -/
def clusterColorsArrCore {I : Isa} (c : Ctx I) (order : List (Nat × Nat))
    (interf gVpArr gCpArr : Array (List Nat)) (affArr antiArr abiGArr : Array (List (Nat × Nat)))
    (zextArr armEvArr : Array (List Nat)) (crossArr : Array Bool)
    (bkArr : Array (Option (Nat × SlotWidth × Bool))) (forceArr : Array Bool)
    (usedCs : List Nat) (armShareFn : Nat → Nat → Bool)
    (useJumps : Bool) (numG : Nat) (varAnti : Array (List AntiVarJump))
    (st0 : Array (Home I.Cond) × Array Nat × Array Nat × Array Nat) :
    Array (Home I.Cond) × Array Nat × Array Nat × Array Nat :=
  let canClusterMove (z : Nat) : Bool :=
    (armEvArr.getD z []).isEmpty && !forceArr.getD z false && (zextArr.getD z []).isEmpty &&
      !crossArr.getD z false && (bkArr.getD z none).isNone
  let stepCluster (st : Array (Home I.Cond) × Array Nat × Array Nat × Array Nat) (x : Nat) :
      Array (Home I.Cond) × Array Nat × Array Nat × Array Nat :=
    let (hArr, aS, pS, gPb) := st
    if !canClusterMove x then st
    else match hArr.getD x .none with
      | .gpr rx =>
        let sameNbs := dedup ((affArr.getD x []).lfilterMap fun (z, _) =>
          if !Nat.beq z x && canClusterMove z then
            match hArr.getD z .none with
            | .gpr rz => if Nat.beq rz rx then some z else none
            | _ => none
          else none)
        if sameNbs.isEmpty || Nat.blt 6 sameNbs.length then st
        else
          let grp := x :: sameNbs
          let candRegs := dedup (grp.lflatMap fun z =>
            (affArr.getD z []).lfilterMap fun (y, _) =>
              match hArr.getD y .none with
              | .gpr ry =>
                if !Nat.beq ry rx && (Nat.blt ry c.nGpr || natMem ry usedCs) then some ry else none
              | _ => none)
          if candRegs.isEmpty then st
          else
            let isCaller := Nat.blt rx c.nGpr
            let scoreGrp (h : Array (Home I.Cond)) (aQ pQ : Array Nat) : Nat × Nat :=
              grp.lfoldl (fun (sp, sa) z =>
                match h.getD z .none with
                | .gpr rz =>
                  let (pa, an) := calcRefineScoresFast numG z h abiGArr affArr antiArr
                    useJumps varAnti aQ pQ
                  (sp + pa.getD rz 0, sa + an.getD rz 0)
                | _ => (sp, sa)) (0, 0)
            let (pOld, anOld) := scoreGrp hArr aS pS
            let tryTarget (best : Option (Nat × Nat × Nat × Array (Home I.Cond) × Array Nat ×
                Array Nat × Array Nat)) (ry : Nat) :=
              let rCaller := Nat.blt ry c.nGpr
              let gPbNext? : Option (Array Nat) :=
                if gPb.isEmpty || isCaller == rCaller then some gPb
                else if isCaller && !rCaller then
                  some (grp.lfoldl (fun gp z =>
                    incPtsArr (gCpArr.getD z []) (incPtsArr (gVpArr.getD z []) gp)) gPb)
                else
                  let (ok, gp') := grp.lfoldl (fun (ok, gp) z =>
                    if !ok then (false, gp)
                    else
                      let ps1 := gVpArr.getD z []; let ps2 := gCpArr.getD z []
                      if ps1.lall (fun pid => Nat.ble 1 (gp.getD pid 0)) &&
                          ps2.lall (fun pid => Nat.ble 1 (gp.getD pid 0)) then
                        (true, decPtsArr ps2 (decPtsArr ps1 gp))
                      else (false, gp)) (true, gPb)
                  if ok then some gp' else none
              match gPbNext? with
              | none => best
              | some gPbN =>
                let freeOk := grp.lall fun z =>
                  (interf.getD z []).lall fun y =>
                    match hArr.getD y .none with
                    | .gpr r' => !Nat.beq r' ry ||
                        (!(armEvArr.getD y []).isEmpty && armShareFn y z)
                    | _ => true
                if !freeOk then best
                else
                  let (hN, aN, pN) := grp.lfoldl (fun (h, aQ, pQ) z =>
                    let h1 := h.set! z (.gpr ry)
                    if useJumps then
                      let zE := varAnti.getD z []
                      let (a1, p1) := if zE.isEmpty then (aQ, pQ)
                        else moveAntiHome numG zE rx ry aQ pQ
                      (h1, a1, p1)
                    else (h1, aQ, pQ)) (hArr, aS, pS)
                  let (pNew, anNew) := scoreGrp hN aN pN
                  let lhs := pNew + anOld; let rhs := pOld + anNew
                  let ok := Nat.ble (rhs + 1) lhs ||
                    (Nat.beq lhs rhs && Nat.ble (anNew + 1) anOld)
                  if !ok then best
                  else
                    let gain := lhs - rhs; let anDrop := anOld - anNew
                    match best with
                    | none => some (gain, anDrop, ry, hN, aN, pN, gPbN)
                    | some (bg, ba, _, _, _, _, _) =>
                      if Nat.blt bg gain || (Nat.beq gain bg && Nat.blt ba anDrop) then
                        some (gain, anDrop, ry, hN, aN, pN, gPbN)
                      else best
            match candRegs.lfoldl tryTarget none with
            | some (_, _, _, hN, aN, pN, gPbN) => (hN, aN, pN, gPbN)
            | none => st
      | _ => st
  order.lfoldl (fun s (_, x) => stepCluster s x) st0

/-- Drop impossible coalescing affinity edges `(x, y)` where `x` and `y` interfere (`O(E)`). -/
def pruneInterfAff (nv : Nat) (interf : Array (List Nat))
    (affArr0 : Array (List (Nat × Nat))) : Array (List (Nat × Nat)) := Id.run do
  let mut stamp : Array Nat := Array.replicate nv 0
  let mut out : Array (List (Nat × Nat)) := Array.mkEmpty nv
  for x in [0:nv] do
    let affs := affArr0.getD x []
    if affs.isEmpty then
      out := out.push []
    else
      let xI := interf.getD x []
      if xI.isEmpty then
        out := out.push affs
      else
        let tag := x + 1
        for y in xI do
          if hy : y < stamp.size then stamp := stamp.set y tag
        out := out.push (affs.lfilter fun (u, _) =>
          if hu : u < stamp.size then stamp[u] != tag else true)
  out

/-- Mark all variable IDs in `xs` as `true` in `arr`. -/
def markVarsBool (xs : List Nat) (arr : Array Bool) : Array Bool :=
  if arr.isEmpty then arr
  else xs.lfoldl (fun a x => if hx : x < a.size then a.set x true else a) arr

/-- Coalesce pure jump-forwarding block parameters (`isBp && !opUse[x]`, zero non-jump reads)
from `.gpr` into an interference-free `.slot s0 .w64` when all colored affinity partners reside in
stack slots, eliminating redundant outer-header slot->GPR->slot reload/store round-trips. -/
def coalescePassThroughSlotBPs {C : Type} (nv : Nat) (isBPArr opUseArr : Array Bool)
    (interf zextArr armEvArr : Array (List Nat))
    (affArr abiGArr : Array (List (Nat × Nat)))
    (bkArr : Array (Option (Nat × SlotWidth × Bool))) (forceEv : Trie (List Nat))
    (hArr0 : Array (Home C)) (nslots0 : Nat) : Array (Home C) × Nat :=
  if opUseArr.isEmpty then (hArr0, nslots0)
  else
    let forceArr := markForceArr nv forceEv
    let pass (st : Array (Home C) × Nat) : Array (Home C) × Nat := Id.run do
      let (mutH, mutNs) := st
      let mut hArr := mutH
      let mut ns := mutNs
      for x in [0:nv] do
        if isBPArr.getD x false && !opUseArr.getD x false && !forceArr.getD x false &&
            (bkArr.getD x none).isNone && (armEvArr.getD x []).isEmpty &&
            (zextArr.getD x []).isEmpty && (abiGArr.getD x []).isEmpty then
          if let .gpr _ := hArr.getD x .none then
            let xs := affArr.getD x []
            let hasGprAff := xs.lany fun (y, wy) =>
              Nat.blt 0 wy && match hArr.getD y .none with | .gpr _ => true | _ => false
            if !hasGprAff then
              let xI := interf.getD x []
              let (mFs, ovFs) := calcForbFsMaskFast hArr bkArr xI []
              let mut slotWMap : Std.HashMap Nat Nat := {}
              for (y, wy) in xs do
                if let .slot s0 .w64 := hArr.getD y .none then
                  if Nat.blt 0 wy && slotRangeFreeMask s0 1 mFs ovFs then
                    slotWMap := slotWMap.insert s0 (slotWMap.getD s0 0 + wy)
              let best := slotWMap.fold (fun (b : Option (Nat × Nat)) s0 w0 =>
                match b with
                | some (_, bw) => if Nat.blt bw w0 then some (s0, w0) else b
                | none => some (s0, w0)) none
              if let some (s0, _) := best then
                hArr := hArr.set! x (.slot s0 .w64)
                ns := max ns (s0 + 1)
      (hArr, ns)
    pass (pass (hArr0, nslots0))

end Spill
end LeanQbe.T
end
