/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/-!
# Unified 4-Way `grind` C0 Checker Benchmark Harness (`Examples.GrindCheckers.BenchHarness`)

Reusable, arch-free, `M3`-clean (`0` `Lean` meta imports, `0` `LeanQbeNative` imports, `<= std3`)
harness comparing **4 execution paths** across scaling problem sizes:

1. **`grind` in-kernel**: `grind` tactic elaboration + pure C++ kernel `addDeclCore` checking.
2. **`FastInterp` (`Pack64`)**: `FastInterpRealization` (`EXEC-PR2`) execution + linear `denoteK`.
3. **`LeanQbeNative` JIT**: verified machine code loaded & executed via `LeanQbe.Native.Code`.
4. **`clang -O3`**: C99 reference compilation baseline on identical byte buffers.

Provides:
* Shared data types (`BenchProblem`, `FourWayRow`) and Markdown/speedup table renderers (geomeans,
  `grind/FastInterp`, `grind/JIT`, `FastInterp/clang`, `JIT/clang`).
* Scaling `grind` problem generators matching all 5 checker domains (`G1` Linarith/Order, `G2`
  CommRing Geo/Ideal/Prod, `G3` AC, `G4` Cutsat/LIA, `G5` Field exact rational).
* Deterministic synthetic `LratBytes` baseline payload generators (`lratBaselineSizes`,
  `lratBaselineProblem`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.GrindCheckers

/-! ## 1. Benchmark Data Model & Timing Results -/

/-- Single encoded problem instance shared across all 4 engines. -/
public structure BenchProblem where
  name : String
  sizeParam : Nat
  bs1 : ByteArray
  bs2 : ByteArray := ByteArray.empty
  workLen : Nat := 4096
  expectedRc : UInt64 := 1
  expectedOut? : Option ByteArray := none
  grindGoal : String := ""
  deriving Inhabited

/-- Combined 4-way row rendered into Markdown comparison tables. -/
public structure FourWayRow where
  suite : String
  label : String
  sizeParam : Nat
  grindTacMs? : Option Float := none
  grindKernelMs? : Option Float := none
  grindDagNodes? : Option Nat := none
  grindNote : String := ""
  fiRunMs? : Option Float := none
  fiKernelMs? : Option Float := none
  fiTotalMs? : Option Float := none
  jitRunMs? : Option Float := none
  jitKernelMs? : Option Float := none
  jitTotalMs? : Option Float := none
  clangMs? : Option Float := none
  rcMatch : Bool := true
  deriving Repr, Inhabited

/-! ## 2. Float / Speedup / Markdown Formatting Helpers -/

/-- Convert nanoseconds to floating-point milliseconds. -/
@[expose] public def nsToMs (ns : Nat) : Float :=
  Float.ofNat ns / 1000000.0

/-- Format a floating-point number with `decimals` digits (`0`..`3`). -/
public def fmtFloatFixed (x : Float) (decimals : Nat := 2) : String :=
  if x.isNaN || x.isInf then "NaN"
  else
    let scale := match decimals with
      | 0 => 1.0
      | 1 => 10.0
      | 2 => 100.0
      | _ => 1000.0
    let scaled := Float.toUInt64 (Float.round (x * scale))
    let factor := match decimals with
      | 0 => 1
      | 1 => 10
      | 2 => 100
      | _ => 1000
    let n := scaled.toNat
    let whole := n / factor
    if decimals == 0 then toString whole
    else
      let frac := n % factor
      let width := min decimals 3
      let sFrac := toString frac
      let pad := String.ofList (List.replicate (width - sFrac.length) '0')
      s!"{whole}.{pad}{sFrac}"

private def fmtOptMs : Option Float → String → String
  | some ms, _ => s!"{fmtFloatFixed ms 3} ms"
  | none, fallback => fallback

private def fmtOptRatio : Option Float → Option Float → String
  | some num, some den =>
    if den > 0.0 then s!"{fmtFloatFixed (num / den) 1}x" else "-"
  | _, _ => "-"

/-- Compute geometric mean over positive `Float` samples (`none` if empty). -/
public def geomean? (xs : Array Float) : Option Float :=
  let pos := xs.filter (· > 0.0)
  if pos.isEmpty then none
  else
    let sumLog := pos.foldl (fun acc x => acc + Float.log x) 0.0
    some (Float.exp (sumLog / Float.ofNat pos.size))

/-- Render a clean Markdown comparison table for 4-way benchmark rows. -/
public def renderMarkdownTable (title : String) (rows : Array FourWayRow) : String := Id.run do
  let mut lines : Array String := #[
    s!"### {title}",
    "",
    "| Case | N | `grind` Tac | `grind` Kernel | DAG Nodes | `FastInterp` Run+K | " ++
      "`LeanQbeNative` JIT+K | `clang -O3` | `grind` / FI | `grind` / JIT | FI / `clang` |",
    "| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |"
  ]
  let mut rGrindFi : Array Float := #[]
  let mut rGrindJit : Array Float := #[]
  let mut rFiClang : Array Float := #[]
  for r in rows do
    let gTac := fmtOptMs r.grindTacMs? (if r.grindNote.isEmpty then "-" else r.grindNote)
    let gKer := fmtOptMs r.grindKernelMs? (if r.grindNote.isEmpty then "-" else r.grindNote)
    let gDag := match r.grindDagNodes? with | some d => toString d | none => "-"
    let fiTot := match r.fiRunMs?, r.fiTotalMs? with
      | some run, some tot =>
        let k := tot - run
        s!"{fmtFloatFixed run 3} + {fmtFloatFixed k 3} ({fmtFloatFixed tot 3} ms)"
      | none, some tot => s!"{fmtFloatFixed tot 3} ms"
      | some run, none => s!"{fmtFloatFixed run 3} ms"
      | none, none => "-"
    let jitTot := match r.jitRunMs?, r.jitTotalMs? with
      | some run, some tot =>
        let k := tot - run
        s!"{fmtFloatFixed run 3} + {fmtFloatFixed k 3} ({fmtFloatFixed tot 3} ms)"
      | none, some tot => s!"{fmtFloatFixed tot 3} ms"
      | some run, none => s!"{fmtFloatFixed run 3} ms"
      | none, none => "-"
    let cStr := fmtOptMs r.clangMs? "-"
    let spGF := fmtOptRatio r.grindKernelMs? r.fiTotalMs?
    let spGJ := fmtOptRatio r.grindKernelMs? r.jitTotalMs?
    let spFC := fmtOptRatio r.fiRunMs? r.clangMs?
    if let (some g, some fi) := (r.grindKernelMs?, r.fiTotalMs?) then
      if fi > 0.0 then rGrindFi := rGrindFi.push (g / fi)
    if let (some g, some j) := (r.grindKernelMs?, r.jitTotalMs?) then
      if j > 0.0 then rGrindJit := rGrindJit.push (g / j)
    if let (some fi, some c) := (r.fiRunMs?, r.clangMs?) then
      if c > 0.0 then rFiClang := rFiClang.push (fi / c)
    let tag := if r.rcMatch then r.label else s!"{r.label} (MISMATCH)"
    lines := lines.push <|
      s!"| {tag} | {r.sizeParam} | {gTac} | {gKer} | {gDag} | {fiTot} | " ++
      s!"{jitTot} | {cStr} | {spGF} | {spGJ} | {spFC} |"
  let gmGF := match geomean? rGrindFi with | some v => s!"{fmtFloatFixed v 1}x" | none => "-"
  let gmGJ := match geomean? rGrindJit with | some v => s!"{fmtFloatFixed v 1}x" | none => "-"
  let gmFC := match geomean? rFiClang with | some v => s!"{fmtFloatFixed v 1}x" | none => "-"
  lines := lines.push
    s!"| **Geomean** | - | - | - | - | - | - | - | **{gmGF}** | **{gmGJ}** | **{gmFC}** |"
  String.intercalate "\n" lines.toList

/-! ## 3. Scaling `grind` Problem Generators (`G1`..`G5`) -/

/-- **`G1a` Linarith**: generic `[IntModule α] [OrderedAdd α] [IsLinearOrder α]` weighted cycle
`(3 : Int) • x_i ≤ (2 : Int) • x_{i+1} + x_{(i+2)%n}` closed by `<`, forcing Farkas combination. -/
public def genLinarithGoal (n : Nat) : String := Id.run do
  let n' := max n 3
  let mut binders := "(α : Type) [Lean.Grind.IntModule α] [LE α] [LT α] " ++
    "[Std.LawfulOrderLT α] [Std.IsLinearOrder α] [Lean.Grind.OrderedAdd α] "
  for i in [:n'] do
    binders := binders ++ s!"(x{i} : α) "
  let mut hyps := ""
  for i in [:n' - 1] do
    hyps := hyps ++ s!"(h{i} : (3 : Int) • x{i} ≤ (2 : Int) • x{i + 1} + x{(i + 2) % n'}) "
  hyps := hyps ++ s!"(hEnd : (3 : Int) • x{n' - 1} < (2 : Int) • x0 + x1)"
  s!"∀ {binders}{hyps}, False"

/-- **`G1b` Order / Difference Logic**: pure offset cycle `x_i ≤ x_{i+1} + 1` closed with a
negative-weight edge `x_{n-1} ≤ x_0 - (n + 1)` over `Int`. -/
public def genOrderNegCycleGoal (n : Nat) : String := Id.run do
  let n' := max n 3
  let mut binders := ""
  for i in [:n'] do
    binders := binders ++ s!"(x{i} : Int) "
  let mut hyps := ""
  for i in [:n' - 1] do
    hyps := hyps ++ s!"(h{i} : x{i} ≤ x{i + 1} + 1) "
  hyps := hyps ++ s!"(hEnd : x{n' - 1} ≤ x0 - {n' + 2})"
  s!"∀ {binders}{hyps}, False"

/-- **`G2a` CommRing Geometric Series**: `(a - b) * (∑_{k=0}^{d-1} a^{d-1-k} b^k) = a^d - b^d`
over `a = x_0 + ... + x_{nHalf-1}`, `b = y_0 + ... + y_{nHalf-1}` (`α` or `BitVec 64`). -/
public def genGeoSeriesCommRing (nHalf deg : Nat) (tyStr : String := "α") : String := Id.run do
  let mut binders := if tyStr == "α" then "(α : Type) [Lean.Grind.CommRing α] " else ""
  for i in [:nHalf] do
    binders := binders ++ s!"(x{i} : {tyStr}) (y{i} : {tyStr}) "
  let mut xs := #[]
  let mut ys := #[]
  for i in [:nHalf] do
    xs := xs.push s!"x{i}"
    ys := ys.push s!"y{i}"
  let a := "(" ++ String.intercalate " + " xs.toList ++ ")"
  let b := "(" ++ String.intercalate " + " ys.toList ++ ")"
  let mut terms := #[]
  for k in [:deg] do
    terms := terms.push s!"({a} ^ {deg - 1 - k} * {b} ^ {k})"
  let geo := String.intercalate " + " terms.toList
  s!"∀ {binders}, ({a} - {b}) * ({geo}) = {a} ^ {deg} - {b} ^ {deg}"

/-- **`G2b` CommRing Gröbner Ideal Chain**: telescoping chain
`x_i(x_i+1) - x_{i+1}(x_{i+1}+1) = 1` contradicting `x_0(x_0+1) = x_m(x_m+1)`. -/
public def genGroebnerIdealGoal (m : Nat) (tyStr : String := "BitVec 64") : String := Id.run do
  let m' := max m 1
  let mut binders :=
    if tyStr == "α" then "(α : Type) [Lean.Grind.CommRing α] [Lean.Grind.IsCharP α 0] " else ""
  for i in [:m' + 1] do
    binders := binders ++ s!"(x{i} : {tyStr}) "
  let mut hyps := ""
  for i in [:m'] do
    hyps := hyps ++ s!"(h{i} : x{i} * (x{i} + 1) - x{i + 1} * (x{i + 1} + 1) = 1) "
  hyps := hyps ++ s!"(hEnd : x0 * (x0 + 1) = x{m'} * (x{m'} + 1))"
  s!"∀ {binders}{hyps}, False"

/-- **`G2c` CommRing Product Expansion**: `p * q = ∑` reassociated/expanded identity. -/
public def genCommRingProdGoal (nVars : Nat) (tyStr : String := "Int") : String := Id.run do
  let n' := max nVars 2
  let mut binders :=
    if tyStr == "α" then "(α : Type) [Lean.Grind.CommRing α] " else ""
  for i in [:n'] do
    binders := binders ++ s!"(x{i} : {tyStr}) "
  let mut p := #[]
  let mut q := #[]
  for i in [:n'] do
    p := p.push s!"(x{i} + {i + 1})"
    q := q.push s!"(x{n' - 1 - i} + {i + 2})"
  let s1 := String.intercalate " + " p.toList
  let s2 := String.intercalate " + " q.toList
  s!"∀ {binders}, ({s1}) * ({s2}) = ({s2}) * ({s1}) + 0"

/-- **`G3` AC Normalization**: `[Std.Associative op] [Std.Commutative op]` full list reversal
across `n` variables, stressing `grind`'s quadratic `Seq.sort_k` in kernel. -/
public def genACGoal (n : Nat) : String := Id.run do
  let n' := max n 2
  let mut binders := "(α : Type) (op : α → α → α) [Std.Associative op] [Std.Commutative op] "
  for i in [:n'] do
    binders := binders ++ s!"(x{i} : α) "
  let mut fwd := "x0"
  let mut rev := s!"x{n' - 1}"
  for i in [1:n'] do
    fwd := s!"op ({fwd}) x{i}"
    rev := s!"op x{n' - 1 - i} ({rev})"
  s!"∀ {binders}, {fwd} = {rev}"

/-- **`G4` Cutsat / Linear Integer Arithmetic**: weighted cyclic integer inequality system on
`Int` stressing `grind`'s kernel linear arithmetic checker. -/
public def genCutsatWeightedGoal (n : Nat) : String := Id.run do
  let n' := max n 3
  let mut binders := ""
  for i in [:n'] do
    binders := binders ++ s!"(x{i} : Int) "
  let mut hyps := ""
  for i in [:n' - 1] do
    hyps := hyps ++ s!"(h{i} : 3 * x{i} ≤ 2 * x{i + 1} + x{(i + 2) % n'} + 1) "
  hyps := hyps ++ s!"(hEnd : 3 * x{n' - 1} ≤ 2 * x0 + x1 - {n' + 5})"
  s!"∀ {binders}{hyps}, False"

/-- **`G5` Field Rational Telescoping / Sum Equality**: exact rational identity over
`[Lean.Grind.Field α] [Lean.Grind.IsCharP α 0]` with dense fractions `(1 / ((k+1)*(k+2)))`. -/
public def genFieldTelescopingGoal (n : Nat) : String := Id.run do
  let n' := max n 2
  let mut terms := #[]
  for k in [1:n' + 1] do
    terms := terms.push s!"((1 : Rat) / {k * (k + 1)})"
  let sumStr := String.intercalate " + " terms.toList
  s!"∀ (α : Type) [Lean.Grind.Field α] [Lean.Grind.IsCharP α 0], " ++
    s!"({sumStr} : Rat) = ({n'} : Rat) / {n' + 1}"

/-! ## 4. Synthetic Built-In `LratBytes` Baseline Payloads -/

private def strToBytes (s : String) : ByteArray := s.toUTF8

private def lratSynthDimacs (clauses : Nat) : ByteArray := Id.run do
  -- `p cnf nVars (nVars+1)` with `nVars` unit clauses `[1..nVars]` plus `-1 0`.
  let nVars := max clauses 2
  let mut s := s!"p cnf {nVars} {nVars + 1}\n"
  for v in [1:nVars + 1] do
    s := s ++ s!"{v} 0\n"
  s := s ++ "-1 0\n"
  return strToBytes s

private def encodeLeb128Arr (val : Nat) : Array UInt8 := Id.run do
  let mut x := val
  let mut out : Array UInt8 := #[]
  for _ in [:12] do
    if x < 128 then
      return out.push x.toUInt8
    out := out.push (UInt8.ofNat (x % 128 + 128))
    x := x / 128
  return out

private def lratSynthProof (clauses : Nat) : ByteArray :=
  let nVars := max clauses 2
  let nextId := nVars + 2
  let bytes :=
    #[(97 : UInt8)] ++ encodeLeb128Arr (2 * nextId) ++ #[0] ++
      encodeLeb128Arr (2 * 1) ++ encodeLeb128Arr (2 * (nVars + 1)) ++ #[0]
  ⟨bytes⟩

/-- Clause counts exercised by the built-in `LratBytes` baseline (`16`, `64`, `192`). -/
public def lratBaselineSizes : Array Nat := #[16, 64, 192]

/-- Generate a synthetic verified `LratBytes` benchmark instance at `clauses` (`workLen = 8192`). -/
public def lratBaselineProblem (clauses : Nat) : BenchProblem :=
  { name := s!"lrat_{clauses}", sizeParam := clauses,
    bs1 := lratSynthDimacs clauses, bs2 := lratSynthProof clauses,
    workLen := 8192, expectedRc := 1, grindGoal := "" }

end LeanQbe.T.Examples.GrindCheckers
