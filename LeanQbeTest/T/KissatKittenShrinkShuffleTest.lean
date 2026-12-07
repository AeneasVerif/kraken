module

import LeanQbe.T.FlatInterp
import LeanQbe.T.Examples.Kissat.Src.Kitten
import LeanQbe.T.Examples.Kissat.Proofs.Kitten
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.kitten_shrink_to_clausal_core
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.kitten_shuffle_clauses
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.FlatInterp
meta import LeanQbe.T.Examples.Kissat.Src.Kitten
meta import LeanQbe.T.Examples.Kissat.Proofs.Kitten
meta import LeanQbe.T.Examples.Kissat.Proofs.Kitten.kitten_shrink_to_clausal_core
meta import LeanQbe.T.Examples.Kissat.Proofs.Kitten.kitten_shuffle_clauses

/-!
# Verification, Axiom Audit, and C0 Tests for Kitten Shrink & Shuffle (`KIS-3`)

1. Static module/table checks (`k3Specs_sigs`, `k3Specs_nodup`, `k3Specs_noExit`, `checkAcyclic`).
2. `#print axioms` audit (`<= std3`) for `_wf`, `_wp`, and `k3Cert`.
3. Executable C0-direct tests (`FlatInterp` on `Src.Kitten.fns ++ Src.Kitten.k3_fns`):
   - `mv_cap = 0` and `nv = 0` early-return edge cases;
   - End-to-end UNSAT core workflow (`kitten_init` -> `kitten_add_clause` with non-core, unit,
     binary, and 3-literal clauses -> `kitten_solve == 20` -> `kitten_shrink_to_clausal_core` ->
     `kitten_shuffle_clauses` -> `kitten_solve == 20` -> drop core clause -> `kitten_solve == 10`).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.KissatKittenShrinkShuffleTest

open LeanQbe.T
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Src
open LeanQbe.T.Examples.Kissat.Src.Kitten
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Kitten
open LeanQbe.T.Examples.Kissat.Proofs.Kitten

/-! ## 1. Static Checks & Axiom Audit (`<= std3`) -/

private def k3CombinedModule : Module :=
  { fns := Src.Kitten.fns ++ Src.Kitten.k3_fns }

#guard k3_fns.length == 2
#guard k3CombinedModule.checkAcyclic == true
#guard k3CombinedModule.exits.isEmpty && k3CombinedModule.externs.isEmpty
#guard k3Specs.map SpecEntry.sig == k3_fns.map Fn.sig
#guard (k3Specs.map SpecEntry.name).Nodup
#guard k3Specs.all SpecEntry.noExit == true

#assert_std3 LeanQbe.T.Examples.Kissat.Src.Kitten.kitten_shrink_to_clausal_core_wf
#assert_std3 LeanQbe.T.Examples.Kissat.Src.Kitten.kitten_shuffle_clauses_wf
#assert_std3 LeanQbe.T.Examples.Kissat.Src.Kitten.k3_fns_wf
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Kitten.kitten_shrink_to_clausal_core_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Kitten.kitten_shuffle_clauses_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Kitten.k3Cert
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Kitten.k3Specs_sigs
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Kitten.k3Specs_nodup
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Kitten.k3Specs_noExit

/-! ## 2. C0-Direct Memory Helpers -/

private def hp : BitVec 64 := 0x10000#64
private def guPtr : BitVec 64 := 0x20000#64
private def litsPtr : BitVec 64 := 0x30000#64
private def scrPtr : BitVec 64 := 0x40000#64

private def writeBytes (m : Mem 64) (addr : BitVec 64) (bs : List UInt8) : Mem 64 :=
  Id.run do
    let mut acc := m
    let mut i := 0
    for b in bs do
      acc := acc.insert (addr + BitVec.ofNat 64 i) b
      i := i + 1
    return acc

private def writeU32 (m : Mem 64) (addr : BitVec 64) (v : BitVec 32) : Mem 64 :=
  let b0 : UInt8 := UInt8.ofNat (v.toNat % 256)
  let b1 : UInt8 := UInt8.ofNat ((v.toNat >>> 8) % 256)
  let b2 : UInt8 := UInt8.ofNat ((v.toNat >>> 16) % 256)
  let b3 : UInt8 := UInt8.ofNat ((v.toNat >>> 24) % 256)
  writeBytes m addr [b0, b1, b2, b3]

private def writeU32s (m : Mem 64) (addr : BitVec 64) (vs : List (BitVec 32)) : Mem 64 :=
  Id.run do
    let mut acc := m
    let mut i := 0
    for v in vs do
      acc := writeU32 acc (addr + BitVec.ofNat 64 (4 * i)) v
      i := i + 1
    return acc

private def zeroBytes (m : Mem 64) (addr : BitVec 64) (nbytes : Nat) : Mem 64 :=
  Id.run do
    let mut acc := m
    for i in [:nbytes] do
      acc := acc.insert (addr + BitVec.ofNat 64 i) 0
    return acc

private def readU32 (m : Mem 64) (addr : BitVec 64) : BitVec 32 :=
  let b (k : Nat) : Nat := (m.getD (addr + BitVec.ofNat 64 k) 0).toNat
  BitVec.ofNat 32 (b 0 + (b 1 <<< 8) + (b 2 <<< 16) + (b 3 <<< 24))

private def writeU64 (m : Mem 64) (addr : BitVec 64) (v : BitVec 64) : Mem 64 :=
  let lo : BitVec 32 := v.setWidth 32
  let hi : BitVec 32 := (v >>> 32).setWidth 32
  writeU32 (writeU32 m addr lo) (addr + 4#64) hi

/-- Base C0 test memory covering `FullHdr` (`1152` B), `glue_used[0..34]`, and the scratch
subranges touched by `nv ≤ 8`, `mv = 256`, `mc = 2048` inside `cap = 24576`. -/
private def baseMem (cap : BitVec 64) : Mem 64 :=
  let mv := 256
  let mc := 2048
  let kOff := 1280 + 2 * 512
  let kPtr := scrPtr + BitVec.ofNat 64 (4 * kOff)
  let mHdr := zeroBytes (zeroBytes default guPtr 256) hp 1152
  let m0 := writeU64 (writeU64 (writeU64 (writeU64 mHdr (hp + 168#64) 1000#64)
    (hp + 432#64) guPtr) (hp + 920#64) scrPtr) (hp + 928#64) cap
  let m1 := zeroBytes m0 kPtr (4 * 32)
  -- lvl..assump, vals..whead..wlink..cl_off..cl_sz..wtail..units..arena small working slices
  let offs : List Nat :=
    [ 32, 32 + mv, 32 + 2 * mv, 32 + 3 * mv, 32 + 4 * mv, 32 + 5 * mv,
      32 + 6 * mv, 32 + 7 * mv, 32 + 8 * mv, 32 + 9 * mv, 32 + 10 * mv,
      32 + 10 * mv + mv / 2, 32 + 12 * mv + mv / 2 ]
  let m2 := offs.foldl (fun acc o => zeroBytes acc (kPtr + BitVec.ofNat 64 (4 * o)) 256) m1
  let oClOff := 32 + 12 * mv + mv / 2 + 4 * mc
  let oClSz := oClOff + mc
  let oWTail := oClSz + mc
  let oUnits := oWTail + 2 * mv
  let oArena := oClSz + mc + 3 * mv
  let m3 := zeroBytes m2 (kPtr + BitVec.ofNat 64 (4 * oClOff)) 128
  let m4 := zeroBytes m3 (kPtr + BitVec.ofNat 64 (4 * oClSz)) 128
  let m5 := zeroBytes m4 (kPtr + BitVec.ofNat 64 (4 * oWTail)) 128
  let m6 := zeroBytes m5 (kPtr + BitVec.ofNat 64 (4 * oUnits)) 128
  zeroBytes m6 (kPtr + BitVec.ofNat 64 (4 * oArena)) 512

private def kBasePtr : BitVec 64 :=
  scrPtr + BitVec.ofNat 64 (4 * (1280 + 2 * 512))

private def kArenaPtr : BitVec 64 :=
  let oArena := 32 + 15 * 256 + 128 + 6 * 2048
  kBasePtr + BitVec.ofNat 64 (4 * oArena)

private def runInit (m : Mem 64) (nv : BitVec 32) : Option (Mem 64) :=
  match interpModule k3CombinedModule 50000 "kitten_init" [i64, i32] [] (hp, nv, ()) m with
  | .ok () m' => some m'
  | _ => none

private def runAddClause (m : Mem 64) (lits : List (BitVec 32)) : Option (Bool × Mem 64) :=
  let m1 := writeU32s m litsPtr lits
  match interpModule k3CombinedModule 50000 "kitten_add_clause"
      [i64, i64, i32] [.bool] (hp, litsPtr, BitVec.ofNat 32 lits.length, ()) m1 with
  | .ok (ok, ()) m' => some (ok, m')
  | _ => none

private def runSolve (m : Mem 64) : Option (BitVec 64 × Mem 64) :=
  match interpModule k3CombinedModule 200000 "kitten_solve"
      [i64, i64] [i64] (hp, 1000#64, ()) m with
  | .ok (res, ()) m' => some (res, m')
  | _ => none

private def runShrink (m : Mem 64) (nOrig topOff coreCnt : BitVec 32) :
    Option (BitVec 32 × Mem 64) :=
  match interpModule k3CombinedModule 100000 "kitten_shrink_to_clausal_core"
      [i64, i32, i32, i32] [i32] (hp, nOrig, topOff, coreCnt, ()) m with
  | .ok (res, ()) m' => some (res, m')
  | _ => none

private def runSaveCore (m : Mem 64) (topEnd : BitVec 32) : Option (BitVec 32 × Mem 64) :=
  match interpModule k3CombinedModule 100000 "kitten_save_core_to_top"
      [i64, i32] [i32] (hp, topEnd, ()) m with
  | .ok (cnt, ()) m' => some (cnt, m')
  | _ => none

private def runShuffle (m : Mem 64) (seed : BitVec 64) : Option (Mem 64) :=
  match interpModule k3CombinedModule 100000 "kitten_shuffle_clauses"
      [i64, i64] [] (hp, seed, ()) m with
  | .ok () m' => some m'
  | _ => none

/-! ## 3. Edge-Case Tests (`mv_cap = 0` & `nv = 0`) -/

#guard match runShrink (baseMem 0#64) 5#32 0#32 0#32 with
  | some (r, _) => r == 0#32
  | none => false

#guard (runShuffle (baseMem 0#64) 42#64).isSome

#guard match runInit (baseMem 24576#64) 0#32 with
  | some m1 => (runShuffle m1 42#64).isSome
  | none => false

/-! ## 4. End-to-End Shrink + Shuffle + Re-solve Fidelity Test -/

/-- Construct an UNSAT instance over `4` variables containing:
* cid 0 (non-core 2-lit): `(x2 ∨ x3)` = `[4, 6]`
* cid 1 (core unit): `(x0)` = `[0]`
* cid 2 (core 2-lit): `(¬x0 ∨ x1)` = `[1, 2]`
* cid 3 (core 3-lit): `(¬x0 ∨ ¬x1 ∨ x2)` = `[1, 3, 4]`
* cid 4 (core 3-lit): `(¬x0 ∨ ¬x1 ∨ ¬x2)` = `[1, 3, 5]`

Check: initial `kitten_solve == 20`, compact core `{1, 2, 3, 4}` -> `new_nc == 4`, `k[K6H_NC] == 4`,
`kitten_shuffle_clauses` leaves UNSAT `20`, and shrinking away cid 3 leaves SAT `10`. -/
private def testShrinkShuffleWorkflow : String := Id.run do
  let some m0 := runInit (baseMem 24576#64) 4#32 | return "init"
  let some (true, m1) := runAddClause m0 [4#32, 6#32] | return "add0"
  let some (true, m2) := runAddClause m1 [0#32] | return "add1"
  let some (true, m3) := runAddClause m2 [1#32, 2#32] | return "add2"
  let some (true, m4) := runAddClause m3 [1#32, 3#32, 4#32] | return "add3"
  let some (true, m5) := runAddClause m4 [1#32, 3#32, 5#32] | return "add4"
  let some (r6, m6) := runSolve m5 | return "solve1"
  if r6 != 20#64 then return s!"solve1={r6.toNat}"
  let m7 := writeU32s m6 (kArenaPtr + BitVec.ofNat 64 (4 * 32)) [1#32, 2#32, 3#32, 4#32]
  let some (newNc, m8) := runShrink m7 5#32 32#32 4#32 | return "shrink1"
  if newNc != 4#32 then return s!"newNc={newNc.toNat}"
  if readU32 m8 (kBasePtr + BitVec.ofNat 64 4) != 4#32 then return "hdr_nc"
  let some m9 := runShuffle m8 0x123456789ABCDEF0#64 | return "shuffle1"
  let some (r10, m10) := runSolve m9 | return "solve2"
  if r10 != 20#64 then return s!"solve2={r10.toNat}"
  let m11 := writeU32s m10 (kArenaPtr + BitVec.ofNat 64 (4 * 32)) [0#32, 1#32, 2#32]
  let some (newNc2, m12) := runShrink m11 4#32 32#32 3#32 | return "shrink2"
  if newNc2 != 3#32 then return s!"newNc2={newNc2.toNat}"
  let some m13 := runShuffle m12 7#64 | return "shuffle2"
  let some (r14, _) := runSolve m13 | return "solve3"
  if r14 != 10#64 then return s!"solve3={r14.toNat}"
  return "ok"

#guard testShrinkShuffleWorkflow == "ok"

/-- Construct a unit-free UNSAT instance with `cnt >= 2` watches per literal and a redundant
clause, exercise `kitten_solve` -> `kitten_save_core_to_top` -> `kitten_shrink_to_clausal_core` ->
`kitten_shuffle_clauses` (triggering Fisher-Yates queue and watch-list shuffles), and verify
re-solving preserves UNSAT (`20`). -/
private def testMultiWatchShuffleWorkflow : String := Id.run do
  let some m0 := runInit (baseMem 24576#64) 4#32 | return "init"
  let some (true, m1) := runAddClause m0 [6#32, 7#32] | return "add0"
  let some (true, m2) := runAddClause m1 [0#32, 2#32] | return "add1"
  let some (true, m3) := runAddClause m2 [0#32, 3#32] | return "add2"
  let some (true, m4) := runAddClause m3 [1#32, 2#32] | return "add3"
  let some (true, m5) := runAddClause m4 [1#32, 3#32] | return "add4"
  let some (true, m6) := runAddClause m5 [4#32, 6#32] | return "add5"
  let some (r7, m7) := runSolve m6 | return "solve1"
  if r7 != 20#64 then return s!"solve1={r7.toNat}"
  let topEnd := 64#32
  let some (coreCnt, m8) := runSaveCore m7 topEnd | return "save_core"
  if coreCnt.toNat == 0 then return s!"coreCnt={coreCnt.toNat}"
  let topOff := topEnd - coreCnt
  let some (newNc, m9) := runShrink m8 6#32 topOff coreCnt | return "shrink"
  if newNc.toNat == 0 || newNc.toNat > 4 then return s!"newNc={newNc.toNat}"
  let some m10 := runShuffle m9 0xCAFEBABE12345678#64 | return "shuffle"
  let some (r11, _) := runSolve m10 | return "solve2"
  if r11 != 20#64 then return s!"solve2={r11.toNat}"
  return "ok"

#guard testMultiWatchShuffleWorkflow == "ok"

end LeanQbeTest.T.KissatKittenShrinkShuffleTest
