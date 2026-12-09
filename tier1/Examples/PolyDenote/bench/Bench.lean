import Lean
import PolyDenote.Wire

/-!
# Kernel benchmark: ways to write `denote` for a polynomial given as bytes

Every row asks the Lean kernel (`Environment.addDeclCore`, nothing else) to check

    theorem _ {α} [CommRing α] (x₀ … : α) : T = denote ctx data := Eq.refl T

for a pseudo-random polynomial with `N` terms over `V` atoms, where `T` is the term
`Poly.denote` produces and `data` is the same polynomial in one representation. The rows differ
only in `data` and `denote`. `#bench N V rows…` prints, per row: wall-clock milliseconds (best
of 5), kernel heartbeats (deterministic), and the number of distinct expression nodes of the
statement. `#micro bytes rows…` does the same for closed byte sums, to isolate the cost of
reaching a byte. `#emit row N V` adds the theorem to the environment so that `bench.sh` can
measure `.olean` sizes.

All W16 rows decode the same bytes (`PolyDenote.Wire`); `compact*` rows use a byte-oriented
variable-length code for the same polynomial.
-/

open Lean Meta Elab Command

namespace PolyBench

section Denoters
open Lean.Grind Lean.Grind.CommRing

attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast

/-! ## The target shape (`Poly.denote`) -/

def shAdd {α : Type} [Ring α] (k : Int) (m rest : α) : α := k • m + rest
def shNum {α : Type} [Ring α] (k : Int) : α := Int.cast k
def shMul {α : Type} [Semiring α] (a b : α) : α := a * b
def shOne {α : Type} [Semiring α] : α := 1
def shPow {α : Type} [Semiring α] (a : α) (k : Nat) : α := a ^ k

/-! ## Structured baselines -/

noncomputable def powerDenK {α : Type} [Semiring α] (ctx : Context α) (x k : Nat) : α :=
  Bool.rec (ctx.get x ^ k) (ctx.get x) (Nat.beq k 1)

noncomputable def monDenK {α : Type} [Semiring α] (ctx : Context α) (m : Mon) : α :=
  Mon.rec 1 (fun p _ ih => powerDenK ctx p.x p.k * ih) m

/-- `Poly.denote`, written with recursors. -/
noncomputable def polyDenK {α : Type} [Ring α] (ctx : Context α) (p : Poly) : α :=
  Poly.rec (fun k => Int.cast k) (fun k m _ ih => k • monDenK ctx m + ih) p

/-! ## Dual view: a structured `Poly` plus the closed check `encPolyK p = n` -/

noncomputable def encCoefK (k : Int) : Nat :=
  Int.rec (fun n => n) (fun n => Nat.sub 18446744073709551615 n) k

noncomputable def encMonK (m : Mon) : Nat :=
  Mon.rec 0 (fun p _ ih => Nat.add (Nat.add p.x (Nat.mul 256 p.k)) (Nat.mul 65536 ih)) m

/-- The W16 stream of a structured polynomial. -/
noncomputable def encPolyK (p : Poly) : Nat :=
  Poly.rec (fun k => Nat.mul 18446744073709551616 (encCoefK k))
    (fun k m _ ih =>
      Nat.add (Nat.add (encMonK m) (Nat.mul 18446744073709551616 (encCoefK k)))
        (Nat.mul 340282366920938463463374607431768211456 ih)) p

/-! ## W16 decoders written the obvious way (`if`, `%`, pattern matching) -/

def coefOf (w : Nat) : Int :=
  if w < 2 ^ 63 then Int.ofNat w else Int.negSucc (2 ^ 64 - 1 - w)

def pwOf {α : Type} [Semiring α] (ctx : Context α) (v p : Nat) : α :=
  if p == 1 then ctx.get v else ctx.get v ^ p

def monOf {α : Type} [Semiring α] (ctx : Context α) : Nat → Nat → α
  | 0, _ => 1
  | f + 1, w =>
    if (w / 256) % 256 == 0 then 1
    else pwOf ctx (w % 256) ((w / 256) % 256) * monOf ctx f (w / 65536)

/-- The bytes as one `Nat`, decoded with `%`, `>>>` and `if`. -/
def denNatNaive {α : Type} [Ring α] (ctx : Context α) : Nat → Nat → α
  | 0, _ => Int.cast (0 : Int)
  | fuel + 1, r =>
    if (r / 256) % 256 == 0 then Int.cast (coefOf ((r >>> 64) % 2 ^ 64))
    else coefOf ((r >>> 64) % 2 ^ 64) • monOf ctx 4 (r % 2 ^ 64)
      + denNatNaive ctx fuel (r >>> 128)

def rdU64 (bs : ByteArray) (off : Nat) : Nat :=
  (bs.get! off).toNat + 256 * ((bs.get! (off + 1)).toNat + 256 * ((bs.get! (off + 2)).toNat +
  256 * ((bs.get! (off + 3)).toNat + 256 * ((bs.get! (off + 4)).toNat +
  256 * ((bs.get! (off + 5)).toNat + 256 * ((bs.get! (off + 6)).toNat +
  256 * (bs.get! (off + 7)).toNat))))))

/-- A `ByteArray`, read with `get!`; recursion on fuel. -/
def denGet {α : Type} [Ring α] (ctx : Context α) (bs : ByteArray) : Nat → Nat → α
  | 0, _ => Int.cast (0 : Int)
  | fuel + 1, off =>
    if (rdU64 bs off / 256) % 256 == 0 then Int.cast (coefOf (rdU64 bs (off + 8)))
    else coefOf (rdU64 bs (off + 8)) • monOf ctx 4 (rdU64 bs off)
      + denGet ctx bs fuel (off + 16)

/-- A `ByteArray`, read with `get!`; well-founded recursion on the offset. -/
def denGetWF {α : Type} [Ring α] (ctx : Context α) (bs : ByteArray) (off : Nat) : α :=
  if _h : off + 16 ≤ bs.size then
    if (rdU64 bs off / 256) % 256 == 0 then Int.cast (coefOf (rdU64 bs (off + 8)))
    else coefOf (rdU64 bs (off + 8)) • monOf ctx 4 (rdU64 bs off)
      + denGetWF ctx bs (off + 16)
  else Int.cast (0 : Int)
termination_by bs.size - off

def rd8 {β : Type} (dflt : β) (l : List UInt8) (k : Nat → List UInt8 → β) : β :=
  match l with
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest =>
    k (b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * (b3.toNat + 256 * (b4.toNat +
       256 * (b5.toNat + 256 * (b6.toNat + 256 * b7.toNat))))))) rest
  | _ => dflt

/-- A `List UInt8`, read 8 bytes at a time with `match`. -/
def denListMatch {α : Type} [Ring α] (ctx : Context α) : Nat → List UInt8 → α
  | 0, _ => Int.cast (0 : Int)
  | fuel + 1, l =>
    rd8 (Int.cast (0 : Int)) l fun wm l1 => rd8 (Int.cast (0 : Int)) l1 fun wk l2 =>
      if (wm / 256) % 256 == 0 then Int.cast (coefOf wk)
      else coefOf wk • monOf ctx 4 wm + denListMatch ctx fuel l2

/-! ## W16 decoders written for the kernel (`.rec`, `Bool.rec`, raw `Nat` operations) -/

noncomputable def rd8K {β : Type} (dflt : β) (l : List UInt8) (k : Nat → List UInt8 → β) : β :=
  List.rec dflt (fun b0 l _ => List.rec dflt (fun b1 l _ => List.rec dflt (fun b2 l _ =>
  List.rec dflt (fun b3 l _ => List.rec dflt (fun b4 l _ => List.rec dflt (fun b5 l _ =>
  List.rec dflt (fun b6 l _ => List.rec dflt (fun b7 l _ =>
    k (Nat.add b0.toNat (Nat.mul 256 (Nat.add b1.toNat (Nat.mul 256 (Nat.add b2.toNat
      (Nat.mul 256 (Nat.add b3.toNat (Nat.mul 256 (Nat.add b4.toNat (Nat.mul 256
      (Nat.add b5.toNat (Nat.mul 256 (Nat.add b6.toNat (Nat.mul 256 b7.toNat))))))))))))))
      l)
  l) l) l) l) l) l) l) l

/-- A `List UInt8`, read with `List.rec`, decoded with the kernel-style helpers of `Wire`. -/
noncomputable def denListRec {α : Type} [Ring α] (ctx : Context α) (fuel : Nat) :
    List UInt8 → α :=
  Nat.rec (fun _ => Int.cast (0 : Int))
    (fun _ ih l =>
      rd8K (Int.cast (0 : Int)) l fun wm l1 => rd8K (Int.cast (0 : Int)) l1 fun wk l2 =>
        Bool.rec (PolyDenote.coefK wk • PolyDenote.monK ctx 4 wm + ih l2)
          (Int.cast (PolyDenote.coefK wk)) (Nat.beq (PolyDenote.slotPow wm) 0))
    fuel

/-- One record `t` given as its own `Nat`, coefficient in the low word. -/
noncomputable def recCoefLow {α : Type} [Ring α] (ctx : Context α) (t : Nat) (rest : α) : α :=
  Bool.rec
    (PolyDenote.coefK (Nat.land t 18446744073709551615) •
      PolyDenote.monK ctx 4 (Nat.shiftRight t 64) + rest)
    (Int.cast (PolyDenote.coefK (Nat.land t 18446744073709551615)))
    (Nat.beq (Nat.land (Nat.shiftRight t 72) 255) 0)

/-- One record `t` given as its own `Nat`, monomial in the low word (the W16 order). -/
noncomputable def recMonLow {α : Type} [Ring α] (ctx : Context α) (t : Nat) (rest : α) : α :=
  Bool.rec
    (PolyDenote.coefK (Nat.shiftRight t 64) •
      PolyDenote.monK ctx 4 (Nat.land t 18446744073709551615) + rest)
    (Int.cast (PolyDenote.coefK (Nat.shiftRight t 64)))
    (Nat.beq (PolyDenote.slotPow t) 0)

/-- A `List Nat` with one 128-bit literal per record. -/
noncomputable def denRecs {α : Type} [Ring α] (step : Nat → α → α) (ts : List Nat) : α :=
  List.rec (Int.cast (0 : Int)) (fun t _ ih => step t ih) ts

/-! ## A compact byte code, as a per-byte state machine

`coef` is one byte `k + 127` (`-126 ≤ k ≤ 127`) or `255` and 8 little-endian bytes; then
`(var + 1, pow)` byte pairs; then `0`. -/

inductive St (α : Type) where
  | coef
  | esc (i : Nat) (acc : Nat)
  | var (k : Int) (any : Bool) (mk : α → α)
  | pow (k : Int) (mk : α → α) (v : Nat)

noncomputable def smallCoefK (b : Nat) : Int :=
  Bool.rec (Int.negSucc (Nat.sub (Nat.sub 127 b) 1)) (Int.ofNat (Nat.sub b 127)) (Nat.ble 127 b)

noncomputable def compactStep {α : Type} [Ring α] (ctx : Context α) (b : Nat) (ih : St α → α)
    (st : St α) : α :=
  St.rec (motive := fun _ => α)
    (Bool.rec (ih (.var (smallCoefK b) false (fun x => x))) (ih (.esc 0 0)) (Nat.beq b 255))
    (fun i acc =>
      Bool.rec (ih (.esc (Nat.add i 1) (Nat.add acc (Nat.shiftLeft b (Nat.mul 8 i)))))
        (ih (.var (PolyDenote.coefK (Nat.add acc (Nat.shiftLeft b 56))) false (fun x => x)))
        (Nat.beq i 7))
    (fun k any mk =>
      Bool.rec (ih (.pow k mk (Nat.sub b 1)))
        (Bool.rec (Int.cast k) (k • mk 1 + ih .coef) any)
        (Nat.beq b 0))
    (fun k mk v => ih (.var k true (fun m' => mk (PolyDenote.powK ctx v b * m'))))
    st

/-- The compact code as a `List UInt8`. -/
noncomputable def denCompactList {α : Type} [Ring α] (ctx : Context α) (l : List UInt8) : α :=
  List.rec (motive := fun _ => St α → α) (fun _ => Int.cast (0 : Int))
    (fun b _ ih st => compactStep ctx b.toNat ih st) l .coef

/-- The compact code as one `Nat`, a byte at a time. -/
noncomputable def denCompactNat {α : Type} [Ring α] (ctx : Context α) (fuel r : Nat) : α :=
  Nat.rec (motive := fun _ => Nat → St α → α) (fun _ _ => Int.cast (0 : Int))
    (fun _ ih r st => compactStep ctx (Nat.land r 255) (ih (Nat.shiftRight r 8)) st) fuel r
    .coef

/-! ## Closed byte sums -/

def sumGet (bs : ByteArray) : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, i => (bs.get! i).toNat + sumGet bs fuel (i + 1)

def sumFoldl (l : List UInt8) : Nat := l.foldl (fun acc b => acc + b.toNat) 0

noncomputable def sumRec (l : List UInt8) : Nat :=
  List.rec 0 (fun b _ ih => Nat.add b.toNat ih) l

noncomputable def sumNat (fuel : Nat) : Nat → Nat :=
  Nat.rec (fun _ => 0) (fun _ ih r => Nat.add (Nat.land r 255) (ih (Nat.shiftRight r 8))) fuel

end Denoters

/-! ## Workload -/

structure Term where
  k : Int
  vars : Array (Nat × Nat)
  deriving Inhabited

/-- `terms` and a final constant. -/
structure Work where
  terms : Array Term
  c : Int

def lcg (s : Nat) : Nat := (s * 6364136223846793005 + 1442695040888963407) % 2 ^ 64

/-- `N` terms over `V` atoms: 1 to 3 factors of power 1 to 5; three quarters of the
coefficients in `±[1, 20]`, the rest up to 40 bits. -/
def gen (N V : Nat) (seed : Nat := 42) : Work := Id.run do
  let mut s := seed
  let mut terms := #[]
  for _ in [0:N] do
    s := lcg s
    let nv := 1 + (s >>> 33) % 3
    let mut vars := #[]
    for _ in [0:nv] do
      s := lcg s
      let v := (s >>> 33) % (min V 256)
      s := lcg s
      let p := if (s >>> 33) % 2 == 0 then 1 else 2 + (s >>> 40) % 4
      vars := vars.push (v, p)
    s := lcg s
    let small := (s >>> 33) % 4 != 0
    s := lcg s
    let mag : Nat := if small then 1 + (s >>> 33) % 20 else 1 + (s >>> 20) % (2 ^ 40)
    s := lcg s
    let k : Int := if (s >>> 33) % 2 == 0 then Int.ofNat mag else - Int.ofNat mag
    terms := terms.push { k, vars }
  s := lcg s
  return { terms, c := Int.ofNat ((s >>> 33) % 100) }

def u64OfInt (k : Int) : Nat := (k % (2 ^ 64 : Int)).toNat

/-- The W16 records: `(monomial word, coefficient word)`, the constant last. -/
def Work.recs (w : Work) : Array (Nat × Nat) := Id.run do
  let mut out := #[]
  for t in w.terms do
    let mut m := 0
    let mut sh := 0
    for (v, p) in t.vars do
      m := m + ((v + 256 * p) <<< sh)
      sh := sh + 16
    out := out.push (m, u64OfInt t.k)
  return out.push (0, u64OfInt w.c)

/-- The W16 bytes as the kernel's `Nat`. -/
def Work.stream (w : Work) : Nat := Id.run do
  let rs := w.recs
  let mut n := 0
  for i in [0:rs.size] do
    n := n + ((rs[i]!.1 + (rs[i]!.2 <<< 64)) <<< (128 * i))
  return n

def leBytes (x : Nat) (k : Nat) : Array UInt8 :=
  (Array.range k).map fun i => UInt8.ofNat ((x >>> (8 * i)) % 256)

def Work.bytes (w : Work) : Array UInt8 :=
  w.recs.foldl (fun acc (m, k) => acc ++ leBytes m 8 ++ leBytes k 8) #[]

def Work.compactBytes (w : Work) : Array UInt8 := Id.run do
  let coef (k : Int) : Array UInt8 :=
    if -126 ≤ k ∧ k ≤ 127 then #[(k + 127).toNat.toUInt8] else #[255] ++ leBytes (u64OfInt k) 8
  let mut out := #[]
  for t in w.terms do
    out := out ++ coef t.k
    for (v, p) in t.vars do
      out := out.push (UInt8.ofNat (v + 1)) |>.push (UInt8.ofNat p)
    out := out.push 0
  return (out ++ coef w.c).push 0

def packLE (bs : Array UInt8) : Nat := Id.run do
  let mut n := 0
  for i in [0:bs.size] do
    n := n + (bs[i]!.toNat <<< (8 * i))
  return n

/-! ## Expression builders -/

def unfold1 (c : Name) (args : Array Expr) : MetaM Expr := do
  return ((← getConstInfo c).instantiateValueLevelParams! []).beta args

def listLit (ty : Expr) (xs : Array Expr) : Expr :=
  xs.foldr (fun x r => mkApp3 (mkConst ``List.cons [.zero]) ty x r)
    (mkApp (mkConst ``List.nil [.zero]) ty)

/-- `(b : UInt8)` as the elaborator writes it, one shared expression per value. -/
def u8Lit : UInt8 → Expr :=
  let tbl := (Array.range 256).map fun i =>
    mkApp3 (mkConst ``OfNat.ofNat [.zero]) (mkConst ``UInt8) (mkRawNatLit i)
      (mkApp (mkConst ``UInt8.instOfNat) (mkRawNatLit i))
  fun b => tbl[b.toNat]!

def byteListLit (bs : Array UInt8) : Expr := listLit (mkConst ``UInt8) (bs.map u8Lit)

def byteArrayLit (bs : Array UInt8) : Expr :=
  mkApp (mkConst ``ByteArray.mk)
    (mkApp2 (mkConst ``Array.mk [.zero]) (mkConst ``UInt8) (byteListLit bs))

def polyLit (w : Work) : Expr := Id.run do
  let mut r := mkApp (mkConst ``Lean.Grind.CommRing.Poly.num) (toExpr w.c)
  for t in w.terms.reverse do
    let mut m := mkConst ``Lean.Grind.CommRing.Mon.unit
    for (v, p) in t.vars.reverse do
      m := mkApp2 (mkConst ``Lean.Grind.CommRing.Mon.mult)
        (mkApp2 (mkConst ``Lean.Grind.CommRing.Power.mk) (mkNatLit v) (mkNatLit p)) m
    r := mkApp3 (mkConst ``Lean.Grind.CommRing.Poly.add) (toExpr t.k) m r
  return r

/-- The user-facing term `T` over the atoms `xs`, in the shape of `Poly.denote`. -/
def target (α ring : Expr) (xs : Array Expr) (w : Work) : MetaM Expr := do
  let semi := mkApp2 (mkConst ``Lean.Grind.Ring.toSemiring [.zero]) α ring
  let mut r ← unfold1 ``shNum #[α, ring, toExpr w.c]
  for t in w.terms.reverse do
    let mut m ← unfold1 ``shOne #[α, semi]
    for (v, p) in t.vars.reverse do
      let x := xs[v]!
      let pw ← if p == 1 then pure x else unfold1 ``shPow #[α, semi, x, mkNatLit p]
      m ← unfold1 ``shMul #[α, semi, pw, m]
    r ← unfold1 ``shAdd #[α, ring, toExpr t.k, m, r]
  return r

/-! ## Kernel timing -/

structure Meas where
  ms : Float
  hb : Nat
  ok : Bool

/-- Type-check `decl` in the kernel: wall-clock time and heartbeats of the best of `reps`
checks (a check that takes more than half a second is not repeated). -/
def kCheck (decl : Declaration) (reps : Nat) : MetaM Meas := do
  let env ← getEnv
  let mut best : Meas := { ms := 1e18, hb := 0, ok := false }
  for _ in [0:reps] do
    let hb0 ← IO.getNumHeartbeats
    let t0 ← IO.monoNanosNow
    let ok := (env.addDeclCore 4000000000 0 decl none) matches .ok _
    let t1 ← IO.monoNanosNow
    let hb1 ← IO.getNumHeartbeats
    let ms := (t1 - t0).toFloat / 1e6
    if !ok then return { ms, hb := hb1 - hb0, ok }
    if ms < best.ms then best := { ms, hb := hb1 - hb0, ok }
    if ms > 500 then break
  return best

/-- Number of distinct subexpressions. -/
def dagSize (e : Expr) : Nat :=
  ((go e).run {}).2.size
where
  go (e : Expr) : StateM (Std.HashSet Expr) Unit := do
    if (← get).contains e then return
    modify (·.insert e)
    match e with
    | .app f a => go f; go a
    | .lam _ t b _ | .forallE _ t b _ => go t; go b
    | .letE _ t v b _ => go t; go v; go b
    | .mdata _ b | .proj _ _ b => go b
    | _ => pure ()

/-- `theorem nm : ∀ α [CommRing α] x₀ … x_{V-1}, T = lhs ctx := fun … => Eq.refl T`. -/
def openDecl (nm : Name) (V : Nat) (w : Work)
    (mkLhs : (α ring ctx : Expr) → MetaM Expr) : MetaM Declaration := do
  let u1 := Level.succ .zero
  let (ty, val) ← withLocalDeclD `α (mkSort u1) fun a => do
    withLocalDecl `inst .instImplicit (mkApp (mkConst ``Lean.Grind.CommRing [.zero]) a)
      fun i => do
        let ring := mkApp2 (mkConst ``Lean.Grind.CommRing.toRing [.zero]) a i
        let rec loop (k : Nat) (xs : Array Expr) : MetaM (Expr × Expr) := do
          if k < V then
            withLocalDeclD ((`x).appendIndexAfter k) a fun x => loop (k + 1) (xs.push x)
          else if h : 0 < xs.size then
            let ctx ← (RArray.ofArray xs h).toExpr a id
            let t ← target a ring xs w
            let eq := mkApp3 (mkConst ``Eq [u1]) a t (← mkLhs a ring ctx)
            let fv := #[a, i] ++ xs
            let prf := mkApp2 (mkConst ``Eq.refl [u1]) a t
            return (← mkForallFVars fv eq, ← mkLambdaFVars fv prf)
          else throwError "V = 0"
        loop 0 #[]
  let thm : TheoremVal := { name := nm, levelParams := [], type := ty, value := val }
  return .thmDecl thm

def closedDecl (nm : Name) (lhs : Expr) (expected : Nat) : Declaration :=
  let u1 := Level.succ .zero
  let ty := mkApp3 (mkConst ``Eq [u1]) (mkConst ``Nat) (mkRawNatLit expected) lhs
  let val := mkApp2 (mkConst ``Eq.refl [u1]) (mkConst ``Nat) (mkRawNatLit expected)
  let thm : TheoremVal := { name := nm, levelParams := [], type := ty, value := val }
  .thmDecl thm

def declType : Declaration → Expr
  | .thmDecl v => v.type
  | .defnDecl v => v.value
  | _ => default

/-- The rows of `#bench`: name, description, and the left-hand side for a workload. -/
def rows (N : Nat) (w : Work) : List (String × String × ((α ring ctx : Expr) → MetaM Expr)) :=
  let bytes := w.bytes
  let n := w.stream
  let cnt := mkRawNatLit (N + 1)
  let cb := w.compactBytes
  let nat := mkConst ``Nat
  [("base", "type-check T only", fun a ring _ => do
      let xs := (← getLCtx).foldl (fun xs d => if d.type == a then xs.push d.toExpr else xs) #[]
      target a ring xs w),
   ("poly", "Poly literal, Poly.denote", fun a ring ctx =>
      pure <| mkAppN (mkConst ``Lean.Grind.CommRing.Poly.denote [.zero])
        #[a, ring, ctx, polyLit w]),
   ("polyrec", "Poly literal, Poly.rec", fun a ring ctx =>
      pure <| mkAppN (mkConst ``polyDenK) #[a, ring, ctx, polyLit w]),
   ("denoteK", "one Nat, PolyDenote.denoteK", fun a ring ctx =>
      pure <| mkAppN (mkConst ``PolyDenote.denoteK) #[a, ring, ctx, cnt, mkRawNatLit n]),
   ("natNaive", "one Nat, if/%/match", fun a ring ctx =>
      pure <| mkAppN (mkConst ``denNatNaive) #[a, ring, ctx, cnt, mkRawNatLit n]),
   ("listRec", "List UInt8, List.rec", fun a ring ctx =>
      pure <| mkAppN (mkConst ``denListRec) #[a, ring, ctx, cnt, byteListLit bytes]),
   ("listMatch", "List UInt8, match", fun a ring ctx =>
      pure <| mkAppN (mkConst ``denListMatch) #[a, ring, ctx, cnt, byteListLit bytes]),
   ("getFuel", "ByteArray, get!, fuel", fun a ring ctx =>
      pure <| mkAppN (mkConst ``denGet) #[a, ring, ctx, byteArrayLit bytes, cnt, mkRawNatLit 0]),
   ("getWF", "ByteArray, get!, well-founded", fun a ring ctx =>
      pure <| mkAppN (mkConst ``denGetWF) #[a, ring, ctx, byteArrayLit bytes, mkRawNatLit 0]),
   ("compactList", "compact code, List UInt8", fun a ring ctx =>
      pure <| mkAppN (mkConst ``denCompactList) #[a, ring, ctx, byteListLit cb]),
   ("compactNat", "compact code, one Nat", fun a ring ctx =>
      pure <| mkAppN (mkConst ``denCompactNat)
        #[a, ring, ctx, mkRawNatLit cb.size, mkRawNatLit (packLE cb)]),
   ("recsCoefLow", "List Nat of records, coefficient low", fun a ring ctx =>
      pure <| mkAppN (mkConst ``denRecs) #[a, ring, mkAppN (mkConst ``recCoefLow) #[a, ring, ctx],
        listLit nat (w.recs.map fun (m, k) => mkRawNatLit (k + (m <<< 64)))]),
   ("recsMonLow", "List Nat of records, monomial low", fun a ring ctx =>
      pure <| mkAppN (mkConst ``denRecs) #[a, ring, mkAppN (mkConst ``recMonLow) #[a, ring, ctx],
        listLit nat (w.recs.map fun (m, k) => mkRawNatLit (m + (k <<< 64)))])]

def fmtMs (f : Float) : String := toString (Float.round (f * 100) / 100)

def report (name desc : String) (m : Meas) (dag : Nat) : MetaM Unit :=
  IO.println s!"{name}\t{fmtMs m.ms}\t{m.hb}\t{dag}\t{if m.ok then "ok" else "FAIL"}\t{desc}"

def runBench (N V : Nat) (which : Array String) : MetaM Unit := do
  let w := gen N V
  IO.println s!"# N={N} V={V} bytes={w.bytes.size} compactBytes={w.compactBytes.size}"
  IO.println "# row\tms\theartbeats\tnodes\tkernel\tdata, denote"
  for (name, desc, mk) in rows N w do
    if which.contains name then
      let decl ← openDecl (.mkSimple name) V w mk
      report name desc (← kCheck decl 5) (dagSize (declType decl))
  if which.contains "dual" then
    let decl := closedDecl `dual (mkApp (mkConst ``encPolyK) (polyLit w)) w.stream
    report "dual" "closed check encPolyK p = n (add to polyrec)" (← kCheck decl 5)
      (dagSize (declType decl))

def runMicro (nb : Nat) (which : Array String) : MetaM Unit := do
  let mut s := 7
  let mut bytes : Array UInt8 := #[]
  for _ in [0:nb] do
    s := lcg s
    bytes := bytes.push (UInt8.ofNat (1 + (s >>> 33) % 126))
  let sum := bytes.foldl (fun acc b => acc + b.toNat) 0
  let dataList := mkApp2 (mkConst ``Array.toList [.zero]) (mkConst ``UInt8)
  let str := mkApp (mkConst ``ByteArray.data)
    (mkApp (mkConst ``String.toUTF8) (mkStrLit (String.fromUTF8! ⟨bytes⟩)))
  IO.println s!"# bytes={nb}"
  for (name, desc, lhs) in [
      ("get", "ByteArray, get! in a loop", mkApp3 (mkConst ``sumGet) (byteArrayLit bytes)
        (mkRawNatLit nb) (mkRawNatLit 0)),
      ("foldl", "List UInt8, List.foldl", mkApp (mkConst ``sumFoldl) (byteListLit bytes)),
      ("rec", "List UInt8, List.rec", mkApp (mkConst ``sumRec) (byteListLit bytes)),
      ("str", "String literal, toUTF8, List.rec", mkApp (mkConst ``sumRec) (dataList str)),
      ("nat", "one Nat, land/shiftRight", mkApp2 (mkConst ``sumNat) (mkRawNatLit nb)
        (mkRawNatLit (packLE bytes)))] do
    if which.contains name then
      let decl := closedDecl (.mkSimple name) lhs sum
      report name desc (← kCheck decl 3) (dagSize (declType decl))

/-- `#bench N V rows…`: kernel-check `T = denote ctx data` for the listed rows. -/
elab "#bench " n:num v:num ws:ident* : command =>
  liftTermElabM <| runBench n.getNat v.getNat (ws.map (·.getId.toString))

/-- `#micro bytes rows…`: kernel-check a closed sum over `bytes` bytes. -/
elab "#micro " n:num ws:ident* : command =>
  liftTermElabM <| runMicro n.getNat (ws.map (·.getId.toString))

/-- `#emit row N V`: add the theorem of `row` to the environment (for `.olean` sizes). -/
elab "#emit " r:ident n:num v:num : command => do
  let w := gen n.getNat v.getNat
  let some (name, _, mk) := (rows n.getNat w).find? (·.1 == r.getId.toString)
    | throwError "unknown row {r.getId}"
  let decl ← liftTermElabM <| openDecl (.mkSimple name) v.getNat w mk
  liftCoreM <| addDecl decl

end PolyBench
