module

import LeanQbe.T.Amd64.Targ
import LeanQbe.T.Amd64.PrintATTAlign
import LeanQbe.T.Driver
import LeanQbe.T.Examples.Kissat.Plain
import LeanQbe.T.MainInline
import LeanQbe.T.Spill
import LeanQbe.T.SpillCoalesce
meta import LeanQbe.T.Amd64.Targ
meta import LeanQbe.T.Amd64.PrintATTAlign
meta import LeanQbe.T.Driver
meta import LeanQbe.T.Examples.Kissat.Plain
meta import LeanQbe.T.MainInline
meta import LeanQbe.T.Spill
meta import LeanQbe.T.SpillCoalesce

/-!
# Wave 6.1-B (`OPT-2`): `W6-D` Spill / Coalescing Oracle Activation & Regression Guards

Tests the untrusted `Spill.Cfg` extensions and `SpillCoalesce` passes on x86-64 (`0` proof LOC):
- `D1` (`loopRegIn := true`): promotes slot-homed loop invariants into free loop GPRs
  (`addLoopRegIn`), eliminating `cmp (%rsp)` in compact byte-scan replacement loops
  (`replScanLoopFn`, `loopRegInFn`).
- `D2` (`coldNest := false` default; unit-tested with `true`): scales nested cold loops cleanly
  without throttling hot inner loops under default config (`coldNestFn`).
- `D3` (`costPrio := false` default; unit-tested with `true`): boosts in-loop definition spill
  cost cleanly under opt-in (`costPrioFn`).
- `D4` (`dfKeep := false` default; unit-tested with `true`): avoids clobbering deferred-store
  cache registers in `allocDefs` under opt-in (`dfKeepFn`).
- `D5` (`joinCoal := true`): unit-tests `addJumpAffAnti` (both non-latch and latch paths),
  `swapColorsArr` pairwise recoloring (respecting `armEv`/`zext` invariants), and `Kissat.Plain`
  non-regression / byte-scan replacement elimination.
-/

set_option autoImplicit false

section

namespace LeanQbeTest.T.OptW61SpillOracleTest

open LeanQbe.T LeanQbe.T.Amd64

/-! ## Helpers -/

meta def baseOracleCfg : Spill.Cfg :=
  { loopRegIn := false, coldNest := false, costPrio := false,
    dfKeep := false, joinCoal := false }

meta def hintsOf (cfg : Spill.Cfg) (f : Fn) : x64Target.toIsa.Hints :=
  Spill.hints x64Target.toIsa f (cfg := cfg)

meta def lowerAsm? (cfg : Spill.Cfg) (f : Fn) : Option String :=
  match Rega.lowerFn x64Target.toIsa (hintsOf cfg f) f.ext f with
  | .ok ds => some (toATTAligned ds)
  | .error _ => none

meta def lowers (cfg : Spill.Cfg) (f : Fn) : Bool :=
  (lowerAsm? cfg f).isSome

meta def insnLines (asm : String) : List String :=
  (asm.splitOn "\n").filterMap fun ln =>
    let s := ln.trimAscii.toString
    if s.isEmpty || s.startsWith "." || s.endsWith ":" then none else some s

meta def isRspSt (s : String) : Bool :=
  s.startsWith "mov" && ((s.splitOn ", ").drop 1).any (·.contains "(%rsp)")

meta def foldRspCmps (asm : String) : Nat :=
  ((insnLines asm).filter fun s => s.startsWith "cmp" && s.contains "(%rsp)").length

meta def stRspCount (asm : String) : Nat :=
  ((insnLines asm).filter isRspSt).length

meta def adds {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} (a : V i64) :
    Nat → (List (V i64) → Expr V L rs) → Expr V L rs
  | 0, body => body []
  | n + 1, body =>
    .let_ (op2 (.add i64) (.var a) (.imm (BitVec.ofNat 64 (n + 1)))) fun (x, ()) =>
      adds a n fun xs => body (x :: xs)

meta def mix {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} :
    List (V i64) → V i64 → (V i64 → Expr V L rs) → Expr V L rs
  | [], acc, k => k acc
  | x :: xs, acc, k =>
    .let_ (op2 (.xor i64) (.var acc) (.var x)) fun (y, ()) =>
      .let_ (op2 (.add i64) (.var y) (.var x)) fun (z, ()) =>
        .let_ (op2 (.xor i64) (.var z) (.var x)) fun (w, ()) => mix xs w k

meta def heavyMix {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (xs : List (V i64)) (acc : V i64) : Nat → (V i64 → Expr V L rs) → Expr V L rs
  | 0, k => k acc
  | n + 1, k => mix xs acc fun acc' => heavyMix xs acc' n k

/-! ## Default `Spill.Cfg` Policy Guards -/

#guard ({} : Spill.Cfg).loopRegIn == true
#guard ({} : Spill.Cfg).coldNest == false
#guard ({} : Spill.Cfg).costPrio == false
#guard ({} : Spill.Cfg).dfKeep == false
#guard ({} : Spill.Cfg).joinCoal == true

/-! ## `D1` (`loopRegIn`): Loop-Scoped Register Promotion of Spilled Invariants -/

/-- `lim = *n` is forced into a stack slot by pre-loop live pressure `hs`, then read inside an
unconstrained counting loop: `loopRegIn` promotes `lim` into a loop GPR, removing `cmp (%rsp)`. -/
meta def loopRegInFn : Fn :=
  ⟨"loopRegInW61", [i64, i64], [i64], fun _ _ (p, n, ()) =>
    .load i64 (.var n) fun lim =>
    adds p 14 fun hs =>
    heavyMix hs n 5 fun dead =>
    .let_ (op2 (.add i64) (.var dead) (.var n)) fun (s0, ()) =>
    loop1 (ts := [i64, i64])
      (fun L (i, acc, ()) =>
        .let_ (op2 (.cmp .ult i64) (.var i) (.var lim)) fun (c0, ()) =>
        .jnz (.var c0)
          (.let_ (op2 (.add i64) (.var p) (.var i)) fun (addr, ()) =>
           .load i64 (.var addr) fun v =>
           .let_ (op2 (.add i64) (.var acc) (.var v)) fun (acc', ()) =>
           .let_ (op2 (.add i64) (.var i) (.imm 8)) fun (i', ()) =>
           .jump L (.var i', .var acc', ()))
          (.ret (.var acc, ())))
      (fun L => .jump L (.imm 0, .var s0, ()))⟩

#guard lowers baseOracleCfg loopRegInFn
#guard lowers {} loopRegInFn
#guard (lowerAsm? baseOracleCfg loopRegInFn).map foldRspCmps == some 1
#guard (lowerAsm? {} loopRegInFn).map foldRspCmps == some 0

/-! ## `D2` (`coldNest`) & `D3` (`costPrio`) & `D4` (`dfKeep`) Opt-In Unit Guards -/

/-- Outer loop with an inner loop nested three `jnz` levels deep (`8 * mult ≤ loopMult`):
opt-in `{ coldNest := true }` lowers cleanly and shifts slot/register decisions vs default. -/
meta def coldNestFn : Fn :=
  ⟨"coldNestW61", [i64, i64, i64], [i64], fun _ _ (p, m, fl, ()) =>
    adds p 11 fun hot =>
    loop1 (ts := [i64, i64])
      (fun L (i, acc, ()) =>
        .let_ (op2 (.cmp .ult i64) (.var i) (.var m)) fun (c0, ()) =>
        .jnz (.var c0)
          (.let_ (op2 (.cmp .ne i64) (.var fl) (.imm 0)) fun (c1, ()) =>
           .jnz (.var c1)
             (.let_ (op2 (.cmp .ne i64) (.var fl) (.imm 1)) fun (c2, ()) =>
              .jnz (.var c2)
                (.let_ (op2 (.cmp .ne i64) (.var fl) (.imm 2)) fun (c3, ()) =>
                 .jnz (.var c3)
                   (loop1 (ts := [i64, i64])
                     (fun L2 (j, inner, ()) =>
                       .let_ (op2 (.cmp .ult i64) (.var j) (.var m)) fun (cj, ()) =>
                       .jnz (.var cj)
                         (adds m 8 fun cs =>
                          mix cs inner fun z =>
                          .let_ (op2 (.add i64) (.var j) (.imm 1)) fun (j', ()) =>
                          .jump L2 (.var j', .var z, ()))
                         (.let_ (op2 (.add i64) (.var i) (.imm 1)) fun (i', ()) =>
                          .jump L (.var i', .var inner, ())))
                     (fun L2 => .jump L2 (.imm 0, .var acc, ())))
                   (.let_ (op2 (.add i64) (.var i) (.imm 1)) fun (i', ()) =>
                    .jump L (.var i', .var acc, ())))
                (.let_ (op2 (.add i64) (.var i) (.imm 1)) fun (i', ()) =>
                 .jump L (.var i', .var acc, ())))
             (mix hot acc fun hsum =>
              .let_ (op2 (.add i64) (.var i) (.imm 1)) fun (i', ()) =>
              .jump L (.var i', .var hsum, ())))
          (mix hot acc fun res => .ret (.var res, ())))
      (fun L => .jump L (.imm 0, .imm 0, ()))⟩

#guard lowers {} coldNestFn
#guard lowers { coldNest := true } coldNestFn
#guard (lowerAsm? {} coldNestFn) != (lowerAsm? { coldNest := true } coldNestFn)

/-- Loop-body definitions competing for GPRs with spilled/live values under `{ costPrio := true }`
vs `{}`: lowers cleanly under both settings and activates `defW`. -/
meta def costPrioFn : Fn :=
  ⟨"costPrioW61", [i64, i64, i64], [i64], fun _ _ (p, m, q, ()) =>
    .let_ (op2 (.add i64) (.var q) (.imm 11)) fun (inv, ()) =>
    loop1 (ts := [i64, i64])
      (fun L (i, acc, ()) =>
        .let_ (op2 (.cmp .ult i64) (.var i) (.var m)) fun (c0, ()) =>
        .jnz (.var c0)
          (.let_ (op2 (.add i64) (.var p) (.var i)) fun (a, ()) =>
           .load i64 (.var a) fun v =>
           adds q 12 fun ds =>
           .let_ (op2 (.cmp .eq i64) (.var v) (.imm 0)) fun (c1, ()) =>
           .jnz (.var c1)
             (.let_ (op2 (.add i64) (.var acc) (.var inv)) fun (acc1, ()) =>
              .let_ (op2 (.add i64) (.var i) (.imm 1)) fun (i', ()) =>
              .jump L (.var i', .var acc1, ()))
             (mix ds v fun z =>
              .let_ (op2 (.xor i64) (.var z) (.var inv)) fun (z2, ()) =>
              .let_ (op2 (.add i64) (.var acc) (.var z2)) fun (acc2, ()) =>
              .let_ (op2 (.add i64) (.var i) (.imm 1)) fun (i', ()) =>
              .jump L (.var i', .var acc2, ())))
          (.ret (.var acc, ())))
      (fun L => .jump L (.imm 0, .imm 0, ()))⟩

#guard lowers {} costPrioFn
#guard lowers { costPrio := true } costPrioFn

/-- Deferred store `x` followed by a fresh definition under `{ dfKeep := true }` vs `{}`
lowers cleanly under both settings. -/
meta def dfKeepFn : Fn :=
  ⟨"dfKeepW61", [i64, i64], [i64], fun _ _ (p, m, ()) =>
    .let_ (op2 (.add i64) (.var p) (.imm 3)) fun (x, ()) =>
    adds m 12 fun hs =>
    .let_ (op2 (.add i64) (.var m) (.imm 5)) fun (y, ()) =>
    mix hs y fun z =>
    .let_ (op2 (.add i64) (.var x) (.var z)) fun (r, ()) =>
    .ret (.var r, ())⟩

#guard lowers {} dfKeepFn
#guard lowers { dfKeep := true } dfKeepFn

/-! ## `D5` (`joinCoal`): `SpillCoalesce.addJumpAffAnti` & `swapColorsArr` -/

-- `addJumpAffAnti`: non-latch join gets `boost = 2` when `joinCoal = true`, `1` when `false`,
-- while latches keep `min (pow8 depth) 512`.
#guard
  let rOff := Spill.addJumpAffAnti false 0 [some 0, some 2] [1, 3] 10 [] [] false
  let rOn  := Spill.addJumpAffAnti false 0 [some 0, some 2] [1, 3] 10 [] [] true
  let rLat := Spill.addJumpAffAnti true  2 [some 0, some 2] [1, 3] 10 [] [] true
  rOff == ([(2, 3, 80), (0, 1, 80)], [(2, 1, 20), (0, 3, 20)]) &&
  rOn  == ([(2, 3, 160), (0, 1, 160)], [(2, 1, 20), (0, 3, 20)]) &&
  rLat == ([(2, 3, 5120), (0, 1, 5120)], [(2, 1, 2560), (0, 3, 2560)])

-- `swapColorsArr`: swaps two interfering variables (`0 ↔ 1`) when their net affinity strictly
-- improves, and refuses to move `armEv`-pinned or `zextPeers`-tied variables.
#guard
  let ctx : Spill.Ctx x64Target.toIsa :=
    { allGpr := [], allVec := [], gReg := .empty, vReg := .empty,
      nGpr := 2, nVec := 0, gAlloc := [0, 1], csIds := [], vAlloc := [],
      gScr := none, vScr := none, cross := .empty, loops := .empty,
      loopReach := .empty, banks := .empty, flagHome := .empty,
      bparams := .empty, lTrie := .empty }
  let order := [(10, 0), (10, 1)]
  let interf := #[[1], [0], [], []]
  let affArr := #[[(2, 10)], [(3, 10)], [(0, 10)], [(1, 10)]]
  let antiArr := Array.replicate 4 []
  let abiGArr := Array.replicate 4 []
  let emptyA := Array.replicate 4 ([] : List Nat)
  let h0 : Array (Spill.Home x64Target.Cond) := #[.gpr 0, .gpr 1, .gpr 1, .gpr 0]
  let hSwapped := Spill.swapColorsArr ctx order interf affArr antiArr abiGArr
    emptyA emptyA emptyA .empty [] (fun _ _ => false) h0
  let armPinned := emptyA.set! 0 [99]
  let hPinned := Spill.swapColorsArr ctx order interf affArr antiArr abiGArr
    emptyA armPinned emptyA .empty [] (fun _ _ => false) h0
  let gprOf : Spill.Home x64Target.Cond → Option Nat | .gpr r => some r | _ => none
  gprOf (hSwapped.getD 0 .none) == some 1 && gprOf (hSwapped.getD 1 .none) == some 0 &&
  gprOf (hPinned.getD 0 .none) == some 0 && gprOf (hPinned.getD 1 .none) == some 1

/-! ## Replacement-Scan & `Kissat.Plain` Real-Benchmark Guards -/

/-- Self-contained byte replacement-scan loop (`cmpb $0, ...; jb`) whose limit is spilled before
the loop under `baseOracleCfg`, exercising `replLoopCmpRspCount` (`1 -> 0` under `loopRegIn`). -/
meta def replScanLoopFn : Fn :=
  ⟨"replScanLoopW61", [i64, i64], [i64], fun _ _ (vals, nptr, ()) =>
    .load i64 (.var nptr) fun lim =>
    adds vals 14 fun hs =>
    heavyMix hs nptr 5 fun dead =>
    .let_ (op2 (.add i64) (.var dead) (.var nptr)) fun (s0, ()) =>
    .group (sig := [[i64]])
      (fun _ => .cons (fun (r, ()) => .ret (.var r, ())) .nil)
      (fun (doneL, ()) =>
        loop1 (ts := [i64, i64])
          (fun L (i, acc, ()) =>
            .let_ (op2 (.add i64) (.var vals) (.var i)) fun (addr, ()) =>
            .load (.bits 8) (.var addr) fun b =>
            .let_ (op2 (.cmp .slt (.bits 8)) (.var b) (.imm 0#8)) fun (neg, ()) =>
            .jnz (.var neg)
              (.let_ (op2 (.add i64) (.var i) (.imm 1)) fun (i', ()) =>
               .let_ (op2 (.cmp .ult i64) (.var i') (.var lim)) fun (c0, ()) =>
               .jnz (.var c0)
                 (.jump L (.var i', .var acc, ()))
                 (.jump doneL (.var acc, ())))
              (.jump doneL (.var i, ())))
          (fun L => .jump L (.imm 0, .var s0, ())))⟩

/-- Check replacement-scan inner loop blocks (`cmpb $0 ... jb`, `≤ 10` insns)
for folded `cmp (%rsp)` instructions. -/
meta def replLoopCmpRspCount (asm : String) : Nat :=
  let lines := asm.splitOn "\n"
  let step (acc : List (String × List String) × Option (String × List String)) (raw : String) :=
    let s := raw.trimAscii.toString
    if s.startsWith ".L" && s.endsWith ":" then
      let nm := (s.dropEnd 1).toString
      let acc' := match acc.2 with | some b => b :: acc.1 | none => acc.1
      (acc', some (nm, []))
    else if s.isEmpty || s.startsWith "." then acc
    else match acc.2 with
      | some (nm, bs) => (acc.1, some (nm, s :: bs))
      | none => acc
  let (blks, last) := lines.foldl step ([], none)
  let allBlks := match last with | some b => b :: blks | none => blks
  allBlks.foldl (fun n (lbl, revIns) =>
    let ins := revIns.reverse
    let hasCmpb0 := ins.any (·.startsWith "cmpb $0,")
    let hasBackJb := ins.any (· == s!"jb {lbl}")
    if hasCmpb0 && hasBackJb && Nat.ble ins.length 10 then
      n + (ins.filter fun s => s.startsWith "cmp" && s.contains "(%rsp)").length
    else n) 0

meta def plainPolMidFn? (nm : String) : Option Fn :=
  let raw? := ((Examples.Kissat.Plain.plainModule).optInlinePolicy {}).fns.find? (·.name == nm)
  raw?.map fun raw => Fn.midFromEarly x64LegalTarget (Driver.matFn raw.earlyOpt)

#guard
  match lowerAsm? baseOracleCfg replScanLoopFn, lowerAsm? {} replScanLoopFn with
  | some asmBase, some asmDef =>
    replLoopCmpRspCount asmBase == 1 &&
    replLoopCmpRspCount asmDef == 0
  | _, _ => false

#guard
  ["plain_backtrack", "plain_zero_tables", "plain_prop_lit", "plain_sweep",
   "plain_reduce"].all fun nm =>
    match plainPolMidFn? nm with
    | none => false
    | some fm =>
      match lowerAsm? baseOracleCfg fm, lowerAsm? {} fm with
      | some asmBase, some asmDef =>
        stRspCount asmDef ≤ stRspCount asmBase &&
        foldRspCmps asmDef ≤ foldRspCmps asmBase
      | _, _ => false

/-! ## `F4d`: Lazy `trunc` Store-Only Elision & Dead `ubfiz` (`Live.elideAddrTreeDeps`) -/

meta def selfMov32Count (asm : String) : Nat :=
  ((insnLines asm).filter fun s =>
    s.startsWith "movl " &&
    match (s.drop 5).toString.splitOn ", " with
    | [a, b] => a == b
    | _ => false).length

meta def countNoFlagsHints (f : Fn) : Nat :=
  let vs := (hintsOf {} f).variant
  (List.range 16).foldl (fun n i => if vs.getD i .default == .noFlags then n + 1 else n) 0

/-- Store-only `trunc 64 32` of a non-canonical 64-bit `add`: `Spill` shares the `add` peer and
marks the `trunc` with `.noFlags`, so `Rega` emits `0` `movl %r, %r`. -/
meta def lazyTruncStoreFn : Fn :=
  ⟨"lazyTruncStoreF4d", [i64, i64, i64], [i64], fun _ _ (p, a, b, ()) =>
    .let_ (op2 (.add i64) (.var a) (.var b)) fun (x, ()) =>
    .let_ (op1 (.trunc 64 32) (.var x)) fun (t, ()) =>
    .store (t := i32) (.var t) (.var p) (.ret (.var p, ()))⟩

/-- `trunc 64 32` passed as a `.jump` arg MUST NOT get `.noFlags` and keeps `movl %r, %r`. -/
meta def lazyTruncJumpFn : Fn :=
  ⟨"lazyTruncJumpF4d", [i64, i64], [i32], fun _ _ (a, b, ()) =>
    .let_ (op2 (.add i64) (.var a) (.var b)) fun (x, ()) =>
    .let_ (op1 (.trunc 64 32) (.var x)) fun (t, ()) =>
    .group (sig := [[i32]])
      (fun _ => .cons (fun (r, ()) => .ret (.var r, ())) .nil)
      (fun (j, ()) => .jump j (.var t, ()))⟩

/-- `trunc 64 32` feeding `.zext 32 64` MUST NOT get `.noFlags` and keeps `movl %r, %r`. -/
meta def lazyTruncZextFn : Fn :=
  ⟨"lazyTruncZextF4d", [i64, i64], [i64], fun _ _ (a, b, ()) =>
    .let_ (op2 (.add i64) (.var a) (.var b)) fun (x, ()) =>
    .let_ (op1 (.trunc 64 32) (.var x)) fun (t, ()) =>
    .let_ (op1 (.zext 32 64) (.var t)) fun (z, ()) =>
    .ret (.var z, ())⟩

/-- `trunc 64 32` feeding an address computation MUST NOT get `.noFlags`. -/
meta def lazyTruncAddrFn : Fn :=
  ⟨"lazyTruncAddrF4d", [i64, i64, i64], [i32], fun _ _ (p, a, b, ()) =>
    .let_ (op2 (.add i64) (.var a) (.var b)) fun (x, ()) =>
    .let_ (op1 (.trunc 64 32) (.var x)) fun (t, ()) =>
    .let_ (op1 (.zext 32 64) (.var t)) fun (idx, ()) =>
    .let_ (op2 (.add i64) (.var p) (.var idx)) fun (addr, ()) =>
    .load i32 (.var addr) fun v => .ret (.var v, ())⟩

/-- Store-only `trunc 64 32` defined before a `jnz` and used only in `.store i32` inside the
branch: gets `.noFlags` while NEVER marking `t` statically zero-extended in `entry.liveZ`. -/
meta def lazyTruncJnzStoreFn : Fn :=
  ⟨"lazyTruncJnzStoreF4d", [i64, i64, i64, i64], [i64], fun _ _ (p, a, b, c, ()) =>
    .let_ (op2 (.add i64) (.var a) (.var b)) fun (x, ()) =>
    .let_ (op1 (.trunc 64 32) (.var x)) fun (t, ()) =>
    .let_ (op2 (.cmp .ne i64) (.var c) (.imm 0#64)) fun (cond, ()) =>
    .jnz (.var cond)
      (.store (t := i32) (.var t) (.var p) (.ret (.var p, ())))
      (.ret (.var a, ()))⟩

#guard lowers {} lazyTruncStoreFn
#guard countNoFlagsHints lazyTruncStoreFn == 1
#guard (lowerAsm? {} lazyTruncStoreFn).map selfMov32Count == some 0
#guard countNoFlagsHints lazyTruncJumpFn == 0
#guard (lowerAsm? {} lazyTruncJumpFn).map (fun s => Nat.ble 1 (selfMov32Count s)) == some true
#guard countNoFlagsHints lazyTruncZextFn == 0
#guard (lowerAsm? {} lazyTruncZextFn).map (fun s => Nat.ble 1 (selfMov32Count s)) == some true
#guard countNoFlagsHints lazyTruncAddrFn == 0
#guard lowers {} lazyTruncJnzStoreFn
#guard countNoFlagsHints lazyTruncJnzStoreFn == 1
#guard
  let h := hintsOf {} lazyTruncJnzStoreFn
  -- Variable id of `t` is `5` (params 0..3, `x` = 4, `t` = 5): must not have `liveZ = true`
  (List.range 16).all fun l =>
    match h.entry.find? l with
    | none => true
    | some en =>
      (en.live.zip en.liveZ).all fun ((sa, _), z) =>
        match sa with
        | .var 5 => !z
        | _ => true

/-- Kept 64-bit `add` (`addr` used twice) over `(zext idx) << 2`:
- on x64 (`addrZextGprZOnly = true`), `elideAddrTreeDeps` elides `shl` (`v`) and keeps `zext` (`z`);
- with `addrZextGprZOnly = false` (Arm64 `leaArithZext` model), both `shl` and `zext` are elided. -/
meta def keptAddScaleZextFn : Fn :=
  ⟨"keptAddScaleZextF4d", [i64, i32], [i64], fun _ _ (base, idx, ()) =>
    .let_ (op1 (.zext 32 64) (.var idx)) fun (z, ()) =>
    .let_ (op2 (.shl i64) (.var z) (.imm 2#64)) fun (v, ()) =>
    .let_ (op2 (.add i64) (.var base) (.var v)) fun (addr, ()) =>
    .load i32 (.var addr) fun w1 =>
    .let_ (op1 (.zext 32 64) (.var w1)) fun (w1x, ()) =>
    .let_ (op2 (.add i64) (.var addr) (.var w1x)) fun (res, ()) =>
    .ret (.var res, ())⟩

meta def armLikeZextIsa : Isa :=
  { x64Target.toIsa with
    addrZextGprZOnly := false
    gpr := { x64Target.toIsa.gpr with
      leaArithZext := fun base? idx sh disp rd =>
        (AddrScale.ofShift? sh).bind fun sc =>
          x64Target.toIsa.gpr.leaArith 64 base? idx sc disp rd } }

meta def lowersWith (I : Isa) (cfg : Spill.Cfg) (f : Fn) : Bool :=
  let h := Spill.hints I f (cfg := cfg)
  (Rega.lowerFn I h f.ext f).isOk

#guard
  let (tree, _) := Live.toTreeExpr
    (keptAddScaleZextFn.body (fun _ => Nat) (fun _ => Nat) (Tup.levels keptAddScaleZextFn.as 0))
    keptAddScaleZextFn.as.length 0 0 .empty
  let (_, eipX64, _) := Live.elideAddrTreeDeps x64Target.toIsa tree
  let (_, eipArm, _) := Live.elideAddrTreeDeps armLikeZextIsa tree
  -- `ip = 0` is `zext`, `ip = 1` is `shl`
  !eipX64.getD 0 false && eipX64.getD 1 false &&
  eipArm.getD 0 false && eipArm.getD 1 false

/-- Regression (`F4d` Part 2): `other = copy b` across a call (so `b` is dead/clobbered while
`other` survives) must NOT elide `v = z << 2` into `[b, z]` (`ERR: let: op`). -/
meta def deadBaseCopyCallFn : Fn :=
  ⟨"deadBaseCopyCallF4d", [i64, i32], [i64], fun _ _ (p, idx, ()) =>
    .load i64 (.var p) fun b =>
    .let_ (op1 (.copy i64) (.var b)) fun (other, ()) =>
    .let_ (op1 (.zext 32 64) (.var idx)) fun (z, ()) =>
    .let_ (op2 (.shl i64) (.var z) (.imm 2#64)) fun (v, ()) =>
    .call "sink" (as := []) (bs := [i64]) () fun (c0, ()) =>
    .let_ (op2 (.add i64) (.var other) (.var v)) fun (addr, ()) =>
    .load i32 (.var addr) fun w1 =>
    .let_ (op1 (.zext 32 64) (.var w1)) fun (w1x, ()) =>
    .let_ (op2 (.add i64) (.var addr) (.var w1x)) fun (res, ()) =>
    .let_ (op2 (.add i64) (.var res) (.var c0)) fun (tot, ()) =>
    .ret (.var tot, ())⟩

/-- Regression (`F4d` Part 2): `other = add b 0` across a call must NOT elide `v = z << 2` into
`[b, z]` (`ERR: let: op`). -/
meta def deadBaseAddZeroFn : Fn :=
  ⟨"deadBaseAddZeroF4d", [i64, i32], [i64], fun _ _ (p, idx, ()) =>
    .load i64 (.var p) fun b =>
    .let_ (op2 (.add i64) (.var b) (.imm 0#64)) fun (other, ()) =>
    .let_ (op1 (.zext 32 64) (.var idx)) fun (z, ()) =>
    .let_ (op2 (.shl i64) (.var z) (.imm 2#64)) fun (v, ()) =>
    .call "sink" (as := []) (bs := [i64]) () fun (c0, ()) =>
    .let_ (op2 (.add i64) (.var other) (.var v)) fun (addr, ()) =>
    .load i32 (.var addr) fun w1 =>
    .let_ (op1 (.zext 32 64) (.var w1)) fun (w1x, ()) =>
    .let_ (op2 (.add i64) (.var addr) (.var w1x)) fun (res, ()) =>
    .let_ (op2 (.add i64) (.var res) (.var c0)) fun (tot, ()) =>
    .ret (.var tot, ())⟩

/-- Regression (`F4d` Part 2): kept `add (zext idx2) ((zext idx) <<< 2)` on an Arm64-like `Isa`
must NOT elide `v`/`z` (`extractLeaZext64` tries LHS `other` first and would reference `v`). -/
meta def zextOtherFirstFn : Fn :=
  ⟨"zextOtherFirstF4d", [i32, i32], [i64], fun _ _ (idx2, idx, ()) =>
    .let_ (op1 (.zext 32 64) (.var idx2)) fun (other, ()) =>
    .let_ (op1 (.zext 32 64) (.var idx)) fun (z, ()) =>
    .let_ (op2 (.shl i64) (.var z) (.imm 2#64)) fun (v, ()) =>
    .let_ (op2 (.add i64) (.var other) (.var v)) fun (addr, ()) =>
    .load i32 (.var addr) fun w1 =>
    .let_ (op1 (.zext 32 64) (.var w1)) fun (w1x, ()) =>
    .let_ (op2 (.add i64) (.var addr) (.var w1x)) fun (res, ()) =>
    .ret (.var res, ())⟩

#guard lowers {} deadBaseCopyCallFn
#guard lowersWith armLikeZextIsa {} deadBaseCopyCallFn
#guard lowers {} deadBaseAddZeroFn
#guard lowersWith armLikeZextIsa {} deadBaseAddZeroFn
#guard lowers {} zextOtherFirstFn
#guard lowersWith armLikeZextIsa {} zextOtherFirstFn

/-! ## `X2` (`backEdgeCoal` + `loopRegIn`): Nested Header Memory-Compare Elimination -/

private meta def loads64 {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} (a : V i64) :
    Nat → (List (V i64) → Expr V L rs) → Expr V L rs
  | 0, body => body []
  | n + 1, body =>
    .let_ (op2 (.add i64) (.var a) (.imm (BitVec.ofNat 64 (8 * (n + 1))))) fun (ad, ()) =>
    .load i64 (.var ad) fun x => loads64 a n fun xs => body (x :: xs)

private meta def sumOnce64 {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} :
    List (V i64) → V i64 → (V i64 → Expr V L rs) → Expr V L rs
  | [], acc, k => k acc
  | x :: xs, acc, k =>
    .let_ (op2 (.add i64) (.var acc) (.var x)) fun (a', ()) => sumOnce64 xs a' k

/-- Three-deep nested loop where inner-header bound `lim` ties outer invariants without X2
(`{ backEdgeCoal := false }`), causing a folded `cmp (%rsp)` in the innermost loop; default
`{}` promotes `lim` into a GPR and drops `foldRspCmps` (`3 -> 2`) cleanly. -/
meta def x2NestedHdrCmpFn : Fn :=
  ⟨"x2NestedHdrCmpW62", [i64, i64, i64], [i64], fun _ _ (p, m, n, ()) =>
    .load i64 (.var n) fun lim =>
    loads64 p 12 fun outer =>
    loop1 (ts := [i64, i64])
      (fun L1 (i1, a1, ()) =>
        .let_ (op2 (.cmp .ult i64) (.var i1) (.var m)) fun (c1, ()) =>
        .jnz (.var c1)
          (loop1 (ts := [i64, i64])
            (fun L2 (i2, a2, ()) =>
              sumOnce64 outer a2 fun a2m =>
              .let_ (op2 (.cmp .ult i64) (.var i2) (.var m)) fun (c2, ()) =>
              .jnz (.var c2)
                (loop1 (ts := [i64, i64])
                  (fun L3 (i3, a3, ()) =>
                    sumOnce64 outer a3 fun aF =>
                    .let_ (op2 (.cmp .ult i64) (.var i3) (.var lim)) fun (c3, ()) =>
                    .jnz (.var c3)
                      (.let_ (op2 (.add i64) (.var p) (.var i3)) fun (addr, ()) =>
                       .load i64 (.var addr) fun v =>
                       .let_ (op2 (.cmp .eq i64) (.var v) (.imm 0)) fun (cz, ()) =>
                       .jnz (.var cz)
                         (.let_ (op2 (.add i64) (.var i3) (.imm 8)) fun (i3', ()) =>
                          .jump L3 (.var i3', .var aF, ()))
                         (.let_ (op2 (.add i64) (.var aF) (.var v)) fun (a3', ()) =>
                          .let_ (op2 (.add i64) (.var i3) (.imm 8)) fun (i3', ()) =>
                          .jump L3 (.var i3', .var a3', ())))
                      (.let_ (op2 (.add i64) (.var i2) (.imm 1)) fun (i2', ()) =>
                       .jump L2 (.var i2', .var aF, ())))
                  (fun L3 => .jump L3 (.imm 0, .var a2m, ())))
                (.let_ (op2 (.add i64) (.var i1) (.imm 1)) fun (i1', ()) =>
                 .jump L1 (.var i1', .var a2m, ())))
            (fun L2 => .jump L2 (.imm 0, .var a1, ())))
          (.ret (.var a1, ())))
      (fun L1 => .jump L1 (.imm 0, .imm 0, ()))⟩

#guard lowers { backEdgeCoal := false } x2NestedHdrCmpFn
#guard lowers {} x2NestedHdrCmpFn
#guard
  match lowerAsm? { backEdgeCoal := false } x2NestedHdrCmpFn, lowerAsm? {} x2NestedHdrCmpFn with
  | some asmOff, some asmOn => foldRspCmps asmOff == 3 && foldRspCmps asmOn == 2
  | _, _ => false

end LeanQbeTest.T.OptW61SpillOracleTest
