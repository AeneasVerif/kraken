import RegexSpec.Basic
open RegexSpec

/-! Random membership cases evaluated by the spec (`RE.matchesCodes`), printed as
`R t a b ... L c1 ... cL expected` lines for `c/cli_match`. -/

structure G where s : UInt64

def G.next (g : G) : G × Nat :=
  let s := g.s * 6364136223846793005 + 1442695040888963407
  (⟨s⟩, (s >>> 33).toNat)

def G.below (g : G) (n : Nat) : G × Nat := let (g, x) := g.next; (g, x % n)

partial def genRE (g : G) (d : Nat) : G × RE :=
  let (g, k) := g.below 100
  if d == 0 || k < 25 then
    let (g, k2) := g.below 20
    if k2 == 0 then (g, .empty) else if k2 == 1 then (g, .eps) else
    let (g, lo) := g.below 3
    let (g, w) := g.below 2
    (g, .range (97 + lo) (97 + lo + w))
  else
    let (g, op) := g.below 8
    match op with
    | 0 | 1 => let (g, a) := genRE g (d-1); let (g, b) := genRE g (d-1); (g, .cat a b)
    | 2 | 3 => let (g, a) := genRE g (d-1); let (g, b) := genRE g (d-1); (g, .alt a b)
    | 4 => let (g, a) := genRE g (d-1); let (g, b) := genRE g (d-1); (g, .inter a b)
    | 5 => let (g, a) := genRE g (d-1); (g, .compl a)
    | _ => let (g, a) := genRE g (d-1); (g, .star a)

/-- Post-order records; returns the index of `r`. -/
partial def enc (r : RE) (acc : Array (Nat × Nat × Nat)) : Array (Nat × Nat × Nat) × Nat :=
  let push (acc : Array _) (x : Nat × Nat × Nat) := (acc.push x, acc.size)
  match r with
  | .empty => push acc (0, 0, 0)
  | .eps => push acc (1, 0, 0)
  | .range lo hi => push acc (2, lo, hi)
  | .cat a b | .alt a b | .inter a b =>
    let (acc, i) := enc a acc
    let (acc, j) := enc b acc
    let t := match r with | .cat .. => 3 | .alt .. => 4 | _ => 5
    push acc (t, i, j)
  | .compl a => let (acc, i) := enc a acc; push acc (6, i, 0)
  | .star a => let (acc, i) := enc a acc; push acc (7, i, 0)

def main (args : List String) : IO Unit := do
  let n := (args.head? >>= String.toNat?).getD 1000
  let d := (args[1]? >>= String.toNat?).getD 4
  let mut g : G := ⟨(args[2]? >>= String.toNat?).getD 1 |>.toUInt64⟩
  for _ in [0:n] do
    let (g1, r) := genRE g d
    let (g2, len) := g1.below 7
    let mut g3 := g2
    let mut w : List Nat := []
    for _ in [0:len] do
      let (g4, c) := g3.below 3
      g3 := g4
      w := w ++ [97 + c]
    g := g3
    let (recs, _) := enc r #[]
    let recStr := " ".intercalate (recs.toList.map fun (t, a, b) => s!"{t} {a} {b}")
    let wStr := " ".intercalate (w.map toString)
    let e := if r.matchesCodes w then 1 else 0
    IO.println s!"{recs.size} {recStr} {w.length} {wStr} {e}"
