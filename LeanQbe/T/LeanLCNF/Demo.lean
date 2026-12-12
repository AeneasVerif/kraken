module

public import LeanQbe.T.LeanLCNF.Basic
meta import Lean
meta import LeanQbe.T.LeanLCNF.BasicElab

/-!
# Idiomatic Lean 4 demo programs compiled through impure `LCNF` → `LeanQbe.T`

Four functional programs, spliced from the Lean compiler's real impure LCNF via `lcnf_of_lean!`:

1. `RBNode`: an Okasaki red-black tree map (`insert`, `find?`, `fold`, `mapValues`) with shared
   `balance` join points, `sproj`/`sset` colour fields, and FBIP in-place node reuse
   (`isShared` → `oset`/`setTag`) on linear trees vs path copying on persistent snapshots.
2. `mergeSort` with the higher-order combinators `lmap`/`lfilter`/`lfoldl`/`lzipWith`, exercising
   `pap` closures with exact, under- (`lpartial`) and over-application (`konst`).
3. `dpll`: a purely functional DPLL SAT solver (unit propagation, branching, backtracking) on
   pigeonhole `PHP(n, m)` and random 3-SAT instances.
4. `ExprVM`: an expression compiler to a stack bytecode with unboxed `UInt64` fields
   (`sproj`/`sset`) and a 6-parameter tail-recursive VM loop (`extra_args` spilling).

The text between the `BEGIN`/`END LCNF DEMO` markers is extracted verbatim by `test/lcnf/run.sh`
into the native `lean -c` reference oracle, so all backends run the *same* source.
-/

set_option autoImplicit false

namespace LeanQbe.T.LeanLCNF.Demo

public section

-- BEGIN LCNF DEMO
/-! ### 1. Okasaki red-black tree map (`Nat ↦ Nat`) -/

inductive RBColor where
  | red | black

inductive RBNode where
  | leaf
  | node (c : RBColor) (l : RBNode) (k : Nat) (v : Nat) (r : RBNode)

namespace RBNode
open RBColor

def balance : RBColor → RBNode → Nat → Nat → RBNode → RBNode
  | black, node red (node red a xk xv b) yk yv c, zk, zv, d
  | black, node red a xk xv (node red b yk yv c), zk, zv, d
  | black, a, xk, xv, node red (node red b yk yv c) zk zv d
  | black, a, xk, xv, node red b yk yv (node red c zk zv d) =>
    node red (node black a xk xv b) yk yv (node black c zk zv d)
  | c, a, k, v, b => node c a k v b

def ins : RBNode → Nat → Nat → RBNode
  | leaf, k, v => node red leaf k v leaf
  | node c l k' v' r, k, v =>
    if k < k' then balance c (ins l k v) k' v' r
    else if k' < k then balance c l k' v' (ins r k v)
    else node c l k v r

def setBlack : RBNode → RBNode
  | node _ l k v r => node black l k v r
  | leaf => leaf

def insert (t : RBNode) (k v : Nat) : RBNode := setBlack (ins t k v)

def find? : RBNode → Nat → Option Nat
  | leaf, _ => none
  | node _ l k' v r, k =>
    if k < k' then find? l k else if k' < k then find? r k else some v

def fold (f : Nat → Nat → Nat → Nat) : Nat → RBNode → Nat
  | acc, leaf => acc
  | acc, node _ l k v r => fold f (f (fold f acc l) k v) r

def mapValues (f : Nat → Nat) : RBNode → RBNode
  | leaf => leaf
  | node c l k v r => node c (mapValues f l) k (f v) (mapValues f r)

/-- Black height if the red-black invariants hold, else `0` (`leaf` has height `1`). -/
def blackHeight : RBNode → Nat
  | leaf => 1
  | node c l _ _ r =>
    let hl := blackHeight l
    let hr := blackHeight r
    let redOk := match c, l, r with
      | red, node red .., _ => false
      | red, _, node red .. => false
      | _, _, _ => true
    if hl == 0 || hl != hr || !redOk then 0
    else match c with
      | black => hl + 1
      | red => hl

end RBNode

def modP : Nat := 1000000007

def rbBuild : Nat → Nat → RBNode → RBNode
  | 0, _, t => t
  | i + 1, n, t => rbBuild i n (t.insert ((i * 7919) % n) (i * i % 1000))

def rbHits (t : RBNode) : Nat → Nat → Nat
  | 0, acc => acc
  | i + 1, acc =>
    match t.find? i with
    | some v => rbHits t i ((acc + v + 1) % modP)
    | none => rbHits t i acc

def rbSum (t : RBNode) : Nat := t.fold (fun acc k v => (acc * 31 + k * 7 + v) % modP) 0

/-- Build `n` keys (linear: every insert mutates nodes in place), query, `mapValues` in place. -/
def rbBench (n : Nat) : Nat :=
  let t := rbBuild n n .leaf
  let bh := t.blackHeight
  let s1 := rbSum t
  let h := rbHits t (n + 10) 0
  let t2 := t.mapValues (fun v => v * 3 + 1)
  let s2 := rbSum t2
  ((s1 * 1009 + s2) % modP * 1013 + h) % modP * 64 + bh

/-- Persistent snapshots: `t1` stays live while `t2 := t1.insert ..` path-copies. -/
def rbPersist (n : Nat) : Nat :=
  let t1 := rbBuild n n .leaf
  let t2 := t1.insert n 4242
  let t3 := t1.mapValues (· + 5)
  let a := match t1.find? n with | some _ => 1 | none => 0
  let b := match t2.find? n with | some v => v | none => 0
  let c := match t3.find? 0 with | some v => v | none => 0
  ((rbSum t1 * 31 + rbSum t2) % modP * 31 + rbSum t3) % modP * 8 + a + 2 * b + 3 * c

/-- `reps` passes of `mapValues` over a *linear* tree: every pass updates the nodes in place
(FBIP: `isShared` is false, so `oset` reuses each cell and nothing is allocated). -/
def rbMapIter : Nat → RBNode → RBNode
  | 0, t => t
  | r + 1, t => rbMapIter r (t.mapValues (· + 1))

def rbLinear (n reps : Nat) : Nat := rbSum (rbMapIter reps (rbBuild n n .leaf))

/-- The same passes while every old version stays live: each pass path-copies all nodes. -/
def rbSharedIter : Nat → RBNode → Nat → Nat
  | 0, t, acc => (acc * 7 + rbSum t) % modP
  | r + 1, t, acc =>
    let t' := t.mapValues (· + 1)
    rbSharedIter r t' ((acc * 7 + rbSum t) % modP)

def rbShared (n reps : Nat) : Nat := rbSharedIter reps (rbBuild n n .leaf) 0

/-! ### 2. `mergeSort` and higher-order combinators -/

def msplit : List Nat → List Nat × List Nat
  | [] => ([], [])
  | [x] => ([x], [])
  | x :: y :: rest =>
    match msplit rest with
    | (a, b) => (x :: a, y :: b)

def mmerge : List Nat → List Nat → List Nat
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys =>
    if x ≤ y then x :: mmerge xs (y :: ys) else y :: mmerge (x :: xs) ys
termination_by xs ys => xs.length + ys.length

partial def mergeSort (xs : List Nat) : List Nat :=
  match xs with
  | [] => []
  | [x] => [x]
  | _ =>
    match msplit xs with
    | (a, b) => mmerge (mergeSort a) (mergeSort b)

def lmap (f : Nat → Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => f x :: lmap f xs

def lfilter (p : Nat → Bool) : List Nat → List Nat
  | [] => []
  | x :: xs => if p x then x :: lfilter p xs else lfilter p xs

def lfoldl (f : Nat → Nat → Nat) : Nat → List Nat → Nat
  | acc, [] => acc
  | acc, x :: xs => lfoldl f (f acc x) xs

def lzipWith (f : Nat → Nat → Nat) : List Nat → List Nat → List Nat
  | x :: xs, y :: ys => f x y :: lzipWith f xs ys
  | _, _ => []

/-- `[f x | x ∈ xs]` for a binary `f`: each `f x` is an *under*-application. -/
def lpartial (f : Nat → Nat → Nat) : List Nat → List (Nat → Nat)
  | [] => []
  | x :: xs => f x :: lpartial f xs

def lapplyAll (k : Nat) : List (Nat → Nat) → Nat → Nat
  | [], acc => acc
  | g :: gs, acc => lapplyAll k gs ((acc * 7 + g k) % modP)

def lcgNext (s : Nat) : Nat := (s * 1103515245 + 12345) % 2147483648

def lcgList : Nat → Nat → List Nat → List Nat
  | 0, _, acc => acc
  | n + 1, s, acc => lcgList n (lcgNext s) ((s / 65536) % 10000 :: acc)

def isSorted : List Nat → Bool
  | x :: y :: rest => x ≤ y && isSorted (y :: rest)
  | _ => true

def llength : List Nat → Nat → Nat
  | [], n => n
  | _ :: xs, n => llength xs (n + 1)

@[noinline] def weight (a b c : Nat) : Nat := a + 2 * b + 3 * c

/-- Returns its first argument: `konst g` is a closure with one missing argument whose result is
again a function, so `lfoldl (konst g)` *over*-applies it. -/
@[noinline] def konst {α : Type} (a : α) (_ : Nat) : α := a

@[noinline] def stage (a : Nat) : Nat → Nat → Nat :=
  let t := weight a a 1
  fun b c => (t * b + c) % modP

def sortBench (n seed : Nat) : Nat :=
  let xs := lcgList n seed []
  let ys := mergeSort xs
  let sorted := if isSorted ys then 1 else 0
  let scale := seed % 5 + 2
  let zs := lmap (fun x => x * scale + seed % 7) ys
  let ws := lfilter (fun x => x % 3 != 0) zs
  let s := lfoldl (fun acc x => (acc * 31 + x) % modP) 0 ws
  let ps := lzipWith (weight seed) ys ws
  let p := lfoldl (fun acc x => (acc + x) % modP) 0 ps
  let gs := lpartial (weight n) (lmap (· % 100) ys)
  let g := lapplyAll 3 gs 0
  let st := lfoldl (stage scale) 1 (lmap (· % 10) ys)
  let ov := lfoldl (konst (fun y => y * 2 + scale)) 0 ys
  ((((s * 31 + p) % modP * 31 + g) % modP * 31 + st % modP) % modP * 4096
    + (llength ws 0 + ov) % 2048) * 2 + sorted

/-! ### 3. `LcnfDpll`: a purely functional DPLL SAT solver -/

def litNeg (l : Nat) : Nat := if l % 2 == 0 then l + 1 else l - 1

def clauseHas : List Nat → Nat → Bool
  | [], _ => false
  | x :: xs, l => x == l || clauseHas xs l

def clauseDrop (l : Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => if x == l then clauseDrop l xs else x :: clauseDrop l xs

def assign (l : Nat) : List (List Nat) → List (List Nat)
  | [] => []
  | c :: cs => if clauseHas c l then assign l cs else clauseDrop (litNeg l) c :: assign l cs

def findUnit : List (List Nat) → Option Nat
  | [] => none
  | [l] :: _ => some l
  | _ :: cs => findUnit cs

def hasEmpty : List (List Nat) → Bool
  | [] => false
  | [] :: _ => true
  | _ :: cs => hasEmpty cs

/-- Returns `2 * nodes + sat`. -/
def dpll : Nat → List (List Nat) → Nat
  | 0, _ => 0
  | fuel + 1, cnf =>
    match cnf with
    | [] => 3
    | (l :: _) :: _ =>
      if hasEmpty cnf then 2
      else match findUnit cnf with
        | some u => dpll fuel (assign u cnf) + 2
        | none =>
          let r1 := dpll fuel (assign l cnf)
          if r1 % 2 == 1 then r1 + 2 else r1 + dpll fuel (assign (litNeg l) cnf) + 2
    | [] :: _ => 2

def phpRow (i m : Nat) : Nat → List Nat → List Nat
  | 0, acc => acc
  | j + 1, acc => phpRow i m j (2 * (i * m + j) :: acc)

def phpAtLeast (m : Nat) : Nat → List (List Nat) → List (List Nat)
  | 0, acc => acc
  | i + 1, acc => phpAtLeast m i (phpRow i m m [] :: acc)

def phpPairs (m j i : Nat) : Nat → List (List Nat) → List (List Nat)
  | 0, acc => acc
  | i' + 1, acc => phpPairs m j i i' ([2 * (i * m + j) + 1, 2 * (i' * m + j) + 1] :: acc)

def phpAtMostI (m j : Nat) : Nat → List (List Nat) → List (List Nat)
  | 0, acc => acc
  | i + 1, acc => phpAtMostI m j i (phpPairs m j i i acc)

def phpAtMost (n m : Nat) : Nat → List (List Nat) → List (List Nat)
  | 0, acc => acc
  | j + 1, acc => phpAtMost n m j (phpAtMostI m j n acc)

/-- Pigeonhole `PHP(n, m)`: `n` pigeons into `m` holes (UNSAT iff `n > m`). -/
def php (n m : Nat) : List (List Nat) := phpAtLeast m n (phpAtMost n m m [])

def rand3 (nv : Nat) : Nat → Nat → List (List Nat) → List (List Nat)
  | 0, _, acc => acc
  | c + 1, s, acc =>
    let s1 := lcgNext s
    let s2 := lcgNext s1
    let s3 := lcgNext s2
    let lit (x : Nat) := 2 * ((x / 65536) % nv) + (x / 8) % 2
    rand3 nv c s3 ([lit s1, lit s2, lit s3] :: acc)

/-- `kind = 0`: `PHP(a, b)`; `kind = 1`: random 3-SAT with `a` vars, `b` clauses, `seed`. -/
def satSolve (kind a b seed : Nat) : Nat :=
  let cnf := if kind == 0 then php a b else rand3 a b seed []
  dpll 10000 cnf

/-! ### 4. `ExprVM`: expression compiler and tail-recursive `UInt64` stack VM -/

inductive VExpr where
  | lit (v : UInt64)
  | var (i : Nat)
  | add (a b : VExpr)
  | mul (a b : VExpr)
  | xor (a b : VExpr)

inductive Instr where
  | push (v : UInt64)
  | load (i : Nat)
  | add
  | mul
  | xor

inductive Stk where
  | nil
  | cons (v : UInt64) (s : Stk)

def vcompile : VExpr → List Instr → List Instr
  | .lit v, k => .push v :: k
  | .var i, k => .load i :: k
  | .add a b, k => vcompile a (vcompile b (.add :: k))
  | .mul a b, k => vcompile a (vcompile b (.mul :: k))
  | .xor a b, k => vcompile a (vcompile b (.xor :: k))

def sel (i : Nat) (a b c d : UInt64) : UInt64 :=
  if i == 0 then a else if i == 1 then b else if i == 2 then c else d

def veval (r0 r1 r2 r3 : UInt64) : VExpr → UInt64
  | .lit v => v
  | .var i => sel i r0 r1 r2 r3
  | .add a b => veval r0 r1 r2 r3 a + veval r0 r1 r2 r3 b
  | .mul a b => veval r0 r1 r2 r3 a * veval r0 r1 r2 r3 b
  | .xor a b => veval r0 r1 r2 r3 a ^^^ veval r0 r1 r2 r3 b

/-- Tail-recursive stack machine (6 parameters: exercises `extra_args` spilling). -/
def run : List Instr → Stk → UInt64 → UInt64 → UInt64 → UInt64 → UInt64
  | [], .cons v _, _, _, _, _ => v
  | [], .nil, _, _, _, _ => 0
  | .push v :: rest, s, a, b, c, d => run rest (.cons v s) a b c d
  | .load i :: rest, s, a, b, c, d => run rest (.cons (sel i a b c d) s) a b c d
  | .add :: rest, .cons y (.cons x s), a, b, c, d => run rest (.cons (x + y) s) a b c d
  | .mul :: rest, .cons y (.cons x s), a, b, c, d => run rest (.cons (x * y) s) a b c d
  | .xor :: rest, .cons y (.cons x s), a, b, c, d => run rest (.cons (x ^^^ y) s) a b c d
  | _ :: _, _, _, _, _, _ => 0

def genExpr : Nat → Nat → VExpr
  | 0, s => if s % 3 == 0 then .lit (UInt64.ofNat (s % 1000)) else .var (s % 4)
  | d + 1, s =>
    let s1 := lcgNext s
    let s2 := lcgNext s1
    match (s / 65536) % 3 with
    | 0 => .add (genExpr d s1) (genExpr d s2)
    | 1 => .mul (genExpr d s1) (genExpr d s2)
    | _ => .xor (genExpr d s1) (genExpr d s2)

def vmLoop (code : List Instr) (e : VExpr) : Nat → UInt64 → Nat → UInt64 × Nat
  | 0, acc, ok => (acc, ok)
  | i + 1, acc, ok =>
    let x := UInt64.ofNat i
    let r := run code .nil x (acc >>> 7) (x * 3) (acc ^^^ x)
    let ok' := if i % 64 == 0 then
        (if r == veval x (acc >>> 7) (x * 3) (acc ^^^ x) e then ok + 1 else ok) else ok
    vmLoop code e i (acc * 1000003 + r) ok'

def vmBench (n depth seed : Nat) : UInt64 :=
  let e := genExpr depth seed
  let code := vcompile e []
  match vmLoop code e n 7 0 with
  | (acc, ok) => acc + UInt64.ofNat ok

/-! ### 5. Boxed `USize` closures (`USize.add._boxed` receives heap-boxed arguments) -/

def usFold (f : USize → USize → USize) : USize → List USize → USize
  | acc, [] => acc
  | acc, x :: xs => usFold f (f acc x) xs

def usList : Nat → List USize → List USize
  | 0, acc => acc
  | n + 1, acc => usList n (USize.ofNat (n * 3) :: acc)

def usizeSum (n : Nat) : Nat := (usFold (· + ·) 7 (usList n [])).toNat
-- END LCNF DEMO

end

/-! Compact private codec + blob-backed `demoMod` to avoid `_closed_*` `.olean.private` bloat. -/

private def unescStr (s : String) : String :=
  (s.foldl (init := (false, "")) fun (esc, acc) c =>
    if esc then
      let c' := match c with | 'p' => '|' | 'n' => '\n' | 'r' => '\r' | _ => c
      (false, acc.push c')
    else if c == '\\' then (true, acc)
    else (false, acc.push c)).2

private def decRaw (toks : Array String) (pos : Nat) : String × Nat :=
  (toks.getD pos "", pos + 1)

private def decStr (toks : Array String) (pos : Nat) : String × Nat :=
  let (s, p) := decRaw toks pos; (unescStr s, p)

private def decNat (toks : Array String) (pos : Nat) : Nat × Nat :=
  let (s, p) := decRaw toks pos; (s.toNat?.getD 0, p)

private def decBool (toks : Array String) (pos : Nat) : Bool × Nat :=
  let (s, p) := decRaw toks pos; (s == "1", p)

private def decListN {α : Type} (f : Array String → Nat → α × Nat)
    (toks : Array String) : Nat → Nat → Array α → List α × Nat
  | 0, pos, acc => (acc.toList, pos)
  | n + 1, pos, acc =>
    let (x, pos) := f toks pos
    decListN f toks n pos (acc.push x)

private def decList {α : Type} (f : Array String → Nat → α × Nat)
    (toks : Array String) (pos : Nat) : List α × Nat :=
  let (n, pos) := decNat toks pos
  decListN f toks n pos #[]

private def decTy (toks : Array String) (pos : Nat) : LcTy × Nat :=
  let (t, p) := decRaw toks pos
  let ty := match t with
    | "o" => .object | "t" => .tobject | "g" => .tagged | "e" => .erased | "v" => .void
    | "1" => .uint8 | "2" => .uint16 | "4" => .uint32 | "8" => .uint64 | "u" => .usize
    | _ => .float
  (ty, p)

private def decArg (toks : Array String) (pos : Nat) : LcArg × Nat :=
  let (t, p) := decRaw toks pos
  if t == "e" then (.erased, p)
  else let (id, p) := decNat toks p; (.var id, p)

private def decLit (toks : Array String) (pos : Nat) : LcLit × Nat :=
  let (t, p) := decRaw toks pos
  match t with
  | "n" => let (n, p) := decNat toks p; (.nat n, p)
  | "s" => let (s, p) := decStr toks p; (.str s, p)
  | _ => let (n, p) := decNat toks p; (.scalar n, p)

private def decCtor (toks : Array String) (pos : Nat) : LcCtor × Nat :=
  let (name, p) := decStr toks pos
  let (cidx, p) := decNat toks p
  let (size, p) := decNat toks p
  let (usize, p) := decNat toks p
  let (ssize, p) := decNat toks p
  ({ name, cidx, size, usize, ssize }, p)

private def decParam (toks : Array String) (pos : Nat) : LcParam × Nat :=
  let (id, p) := decNat toks pos
  let (ty, p) := decTy toks p
  let (borrow, p) := decBool toks p
  ({ id, ty, borrow }, p)

private def decPat (toks : Array String) (pos : Nat) : LcPat × Nat :=
  let (t, p) := decRaw toks pos
  if t == "c" then
    let (cidx, p) := decNat toks p
    let (name, p) := decStr toks p
    (.ctor cidx name, p)
  else (.dflt, p)

private def decVal (toks : Array String) (pos : Nat) : LcVal × Nat :=
  let (t, p) := decRaw toks pos
  match t with
  | "l" => let (l, p) := decLit toks p; (.lit l, p)
  | "e" => (.erased, p)
  | "ap" => let (f, p) := decNat toks p; let (a, p) := decList decArg toks p; (.ap f a, p)
  | "ct" => let (c, p) := decCtor toks p; let (a, p) := decList decArg toks p; (.ctor c a, p)
  | "op" => let (i, p) := decNat toks p; let (x, p) := decNat toks p; (.oproj i x, p)
  | "up" => let (i, p) := decNat toks p; let (x, p) := decNat toks p; (.uproj i x, p)
  | "sp" =>
    let (n, p) := decNat toks p; let (o, p) := decNat toks p; let (x, p) := decNat toks p
    (.sproj n o x, p)
  | "fa" => let (f, p) := decStr toks p; let (a, p) := decList decArg toks p; (.fap f a, p)
  | "pa" => let (f, p) := decStr toks p; let (a, p) := decList decArg toks p; (.pap f a, p)
  | "rs" => let (n, p) := decNat toks p; let (x, p) := decNat toks p; (.reset n x, p)
  | "ru" =>
    let (x, p) := decNat toks p; let (c, p) := decCtor toks p
    let (u, p) := decBool toks p; let (a, p) := decList decArg toks p
    (.reuse x c u a, p)
  | "bx" => let (ty, p) := decTy toks p; let (x, p) := decNat toks p; (.box ty x, p)
  | "ub" => let (x, p) := decNat toks p; (.unbox x, p)
  | _ => let (x, p) := decNat toks p; (.isShared x, p)

mutual
private def decCodeChain (toks : Array String) (pos : Nat) :
    Nat → Array (LcCode → LcCode) → LcCode × Nat
  | 0, acc => (acc.foldr (· ·) .unreach, pos)
  | fuel + 1, acc =>
    let (t, p) := decRaw toks pos
    match t with
    | "ret" => let (a, p) := decArg toks p; (acc.foldr (· ·) (.ret a), p)
    | "un" => (acc.foldr (· ·) .unreach, p)
    | "jmp" =>
      let (j, p) := decNat toks p; let (a, p) := decList decArg toks p
      (acc.foldr (· ·) (.jmp j a), p)
    | "cs" =>
      let (x, p) := decNat toks p; let (n, p) := decNat toks p
      let (alts, p) := decAlts toks p n fuel #[]
      (acc.foldr (· ·) (.cases x alts), p)
    | "let" =>
      let (x, p) := decNat toks p; let (ty, p) := decTy toks p
      let (v, p) := decVal toks p
      decCodeChain toks p fuel (acc.push (.let_ x ty v))
    | "jp" =>
      let (j, p) := decNat toks p; let (ps, p) := decList decParam toks p
      let (b, p) := decCodeChain toks p fuel #[]
      decCodeChain toks p fuel (acc.push (.jp j ps b))
    | "os" =>
      let (x, p) := decNat toks p; let (i, p) := decNat toks p; let (y, p) := decArg toks p
      decCodeChain toks p fuel (acc.push (.oset x i y))
    | "us" =>
      let (x, p) := decNat toks p; let (i, p) := decNat toks p; let (y, p) := decNat toks p
      decCodeChain toks p fuel (acc.push (.uset x i y))
    | "ss" =>
      let (x, p) := decNat toks p; let (n, p) := decNat toks p; let (o, p) := decNat toks p
      let (y, p) := decNat toks p; let (ty, p) := decTy toks p
      decCodeChain toks p fuel (acc.push (.sset x n o y ty))
    | "st" =>
      let (x, p) := decNat toks p; let (c, p) := decNat toks p
      decCodeChain toks p fuel (acc.push (.setTag x c))
    | "in" =>
      let (x, p) := decNat toks p; let (n, p) := decNat toks p; let (c, p) := decBool toks p
      decCodeChain toks p fuel (acc.push (.inc x n c))
    | "dc" =>
      let (x, p) := decNat toks p; let (n, p) := decNat toks p; let (c, p) := decBool toks p
      decCodeChain toks p fuel (acc.push (.dec x n c))
    | "dl" =>
      let (x, p) := decNat toks p
      decCodeChain toks p fuel (acc.push (.del x))
    | _ => (acc.foldr (· ·) .unreach, p)
termination_by fuel _ => (fuel, 0)

private def decAlts (toks : Array String) (pos : Nat) :
    Nat → Nat → Array (LcPat × LcCode) → List (LcPat × LcCode) × Nat
  | 0, _, acc => (acc.toList, pos)
  | cnt + 1, fuel, acc =>
    let (pat, p) := decPat toks pos
    let (code, p) := decCodeChain toks p fuel #[]
    decAlts toks p cnt fuel (acc.push (pat, code))
termination_by cnt fuel _ => (fuel, cnt + 1)
end

private def decDecl (toks : Array String) (pos : Nat) : LcDecl × Nat :=
  let (name, p) := decStr toks pos
  let (params, p) := decList decParam toks p
  let (retTy, p) := decTy toks p
  let (body, p) := decCodeChain toks p (toks.size + 1) #[]
  ({ name, params, retTy, body }, p)

private def decExtern (toks : Array String) (pos : Nat) : LcExtern × Nat :=
  let (name, p) := decStr toks pos
  let (params, p) := decList decTy toks p
  let (retTy, p) := decTy toks p
  ({ name, params, retTy }, p)

private def decSnap (toks : Array String) (pos : Nat) : LcSnap × Nat :=
  let (name, p) := decStr toks pos
  let (mono, p) := decStr toks p
  let (impure, p) := decStr toks p
  ({ name, mono, impure }, p)

private def decLcModule (blob : String) : LcModule :=
  let toks := (blob.splitOn "|").toArray
  let (name, p) := decStr toks 0
  let (roots, p) := decList decStr toks p
  let (decls, p) := decList decDecl toks p
  let (externs, p) := decList decExtern toks p
  let (snaps, _) := decList decSnap toks p
  { name, roots, decls, externs, snaps }

meta section CodecElab
open Lean Elab Command

private abbrev EncM := StateM (Array String) Unit
private def emitTok (s : String) : EncM := modify (·.push s)
private def encNat (n : Nat) : EncM := emitTok (toString n)
private def encBool (b : Bool) : EncM := emitTok (if b then "1" else "0")

private def encStr (s : String) : EncM :=
  emitTok <| s.foldl (init := "") fun acc c => match c with
    | '\\' => acc ++ "\\\\" | '|' => acc ++ "\\p" | '\n' => acc ++ "\\n" | '\r' => acc ++ "\\r"
    | _ => acc.push c

private def encList {α : Type} (f : α → EncM) (xs : List α) : EncM := do
  encNat xs.length; xs.forM f

private def encTy : LcTy → EncM
  | .object => emitTok "o" | .tobject => emitTok "t" | .tagged => emitTok "g"
  | .erased => emitTok "e" | .void => emitTok "v" | .uint8 => emitTok "1"
  | .uint16 => emitTok "2" | .uint32 => emitTok "4" | .uint64 => emitTok "8"
  | .usize => emitTok "u" | .float => emitTok "f"

private def encArg : LcArg → EncM
  | .erased => emitTok "e"
  | .var id => do emitTok "v"; encNat id

private def encLit : LcLit → EncM
  | .nat n => do emitTok "n"; encNat n
  | .str s => do emitTok "s"; encStr s
  | .scalar n => do emitTok "c"; encNat n

private def encCtor (c : LcCtor) : EncM := do
  encStr c.name; encNat c.cidx; encNat c.size; encNat c.usize; encNat c.ssize

private def encParam (p : LcParam) : EncM := do encNat p.id; encTy p.ty; encBool p.borrow

private def encPat : LcPat → EncM
  | .ctor cidx nm => do emitTok "c"; encNat cidx; encStr nm
  | .dflt => emitTok "d"

private def encVal : LcVal → EncM
  | .lit l => do emitTok "l"; encLit l
  | .erased => emitTok "e"
  | .ap f a => do emitTok "ap"; encNat f; encList encArg a
  | .ctor c a => do emitTok "ct"; encCtor c; encList encArg a
  | .oproj i x => do emitTok "op"; encNat i; encNat x
  | .uproj i x => do emitTok "up"; encNat i; encNat x
  | .sproj n o x => do emitTok "sp"; encNat n; encNat o; encNat x
  | .fap f a => do emitTok "fa"; encStr f; encList encArg a
  | .pap f a => do emitTok "pa"; encStr f; encList encArg a
  | .reset n x => do emitTok "rs"; encNat n; encNat x
  | .reuse x c u a => do emitTok "ru"; encNat x; encCtor c; encBool u; encList encArg a
  | .box ty x => do emitTok "bx"; encTy ty; encNat x
  | .unbox x => do emitTok "ub"; encNat x
  | .isShared x => do emitTok "is"; encNat x

private partial def encCode : LcCode → EncM
  | .ret a => do emitTok "ret"; encArg a
  | .unreach => emitTok "un"
  | .jmp j a => do emitTok "jmp"; encNat j; encList encArg a
  | .cases x alts => do
    emitTok "cs"; encNat x; encNat alts.length
    for (p, c) in alts do encPat p; encCode c
  | .let_ x ty v k => do emitTok "let"; encNat x; encTy ty; encVal v; encCode k
  | .jp j ps b k => do emitTok "jp"; encNat j; encList encParam ps; encCode b; encCode k
  | .oset x i y k => do emitTok "os"; encNat x; encNat i; encArg y; encCode k
  | .uset x i y k => do emitTok "us"; encNat x; encNat i; encNat y; encCode k
  | .sset x n o y ty k => do
    emitTok "ss"; encNat x; encNat n; encNat o; encNat y; encTy ty; encCode k
  | .setTag x c k => do emitTok "st"; encNat x; encNat c; encCode k
  | .inc x n c k => do emitTok "in"; encNat x; encNat n; encBool c; encCode k
  | .dec x n c k => do emitTok "dc"; encNat x; encNat n; encBool c; encCode k
  | .del x k => do emitTok "dl"; encNat x; encCode k

private def encDecl (d : LcDecl) : EncM := do
  encStr d.name; encList encParam d.params; encTy d.retTy; encCode d.body

private def encExtern (e : LcExtern) : EncM := do
  encStr e.name; encList encTy e.params; encTy e.retTy

private def encSnap (s : LcSnap) : EncM := do
  encStr s.name; encStr s.mono; encStr s.impure

private def encLcModule (m : LcModule) : String :=
  let (_, toks) := (do
    encStr m.name; encList encStr m.roots; encList encDecl m.decls
    encList encExtern m.externs; encList encSnap m.snaps).run #[]
  String.intercalate "|" toks.toList

private def elabLcnfBlob (blobId : Ident) (modName : String) (roots : List Ident) :
    CommandElabM Unit := do
  let ns ← getCurrNamespace
  let rs ← liftTermElabM <| roots.mapM fun r =>
    Lean.resolveGlobalConstNoOverload r.raw
  let m ← liftCoreM <| readLcModule modName rs
  let decl : Declaration := .defnDecl {
    name := ns ++ blobId.getId
    levelParams := []
    type := mkConst ``String
    value := mkStrLit (encLcModule m)
    hints := .regular 0
    safety := .safe
  }
  liftCoreM do addDecl decl; compileDecl decl

local syntax "lcnf_blob_of_lean! " ident str "[" ident,* "]" : command
local elab_rules : command
  | `(command| lcnf_blob_of_lean! $blobId:ident $modName:str [$roots:ident,*]) =>
    elabLcnfBlob blobId modName.getString roots.getElems.toList

/-! The demo program: real impure LCNF of the entry points and their transitive callees. -/
lcnf_blob_of_lean! demoModBlob "demoMod"
  [rbBench, rbPersist, rbLinear, rbShared, sortBench, satSolve, vmBench, usizeSum]

end CodecElab

public def demoMod : LcModule := decLcModule demoModBlob

/-- Hand-built impure LCNF for paths the compiler rarely emits: `reset` whose token is `dec`'d
instead of reused (`Probe.resetDec n`: the child must survive, result `n`) and `reset`/`reuse`
with a tag update (`Probe.reuse n`: result `n` iff the reused cell carries the new tag). -/
public def probeDecls : List LcDecl :=
  let c0 : LcCtor := { name := "Probe.box", cidx := 0, size := 1, usize := 0, ssize := 0 }
  let c1 : LcCtor := { name := "Probe.alt", cidx := 1, size := 1, usize := 0, ssize := 0 }
  [ { name := "LeanQbe.T.LeanLCNF.Probe.resetDec", params := [{ id := 1, ty := .tobject }]
      retTy := .tobject
      body := .let_ 2 .object (.ctor c0 [.var 1]) <| .let_ 3 .object (.ctor c0 [.var 2]) <|
        .inc 2 1 false <| .let_ 4 .tobject (.reset 1 3) <| .dec 4 1 true <|
        .let_ 5 .tobject (.oproj 0 2) <| .inc 5 1 true <| .dec 2 1 false <| .ret (.var 5) }
  , { name := "LeanQbe.T.LeanLCNF.Probe.reuse", params := [{ id := 1, ty := .tobject }]
      retTy := .tobject
      body := .let_ 2 .object (.ctor c0 [.var 1]) <| .inc 1 1 true <|
        .let_ 3 .tobject (.reset 1 2) <| .let_ 4 .object (.reuse 3 c1 true [.var 1]) <|
        .cases 4 [ (.ctor 1 "Probe.alt", .dec 4 1 false (.ret (.var 1)))
                 , (.dflt, .dec 4 1 false (.dec 1 1 true (.ret .erased))) ] } ]

/-- The program lowered and tested by `test/lcnf/run.sh`: the demo module plus `probeDecls`. -/
public def lcnfProgram : LcModule := { demoMod with decls := demoMod.decls ++ probeDecls }

end LeanQbe.T.LeanLCNF.Demo
