module

import LeanQbeTest.T.AsmLiftCommon
meta import LeanQbeTest.T.AsmLiftCommon

/-!
# Arch-Free Unit Tests for `AsmLiftCommon` (`AsmRoundtripMvpTest`)

Validates target-neutral level-indexed SSA construction, constant-folding smart constructors,
straight-line & multi-block `TFlat.group` CFG lowering (`wfCheck && noHltOk`), and JSON
serialization helpers (`0` x86-64 / AArch64 imports, `<= std3`).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.AsmRoundtripMvpTest

open LeanQbe.T LeanQbeTest.T.AsmLift

/-- Straight-line SSA builder + constant-folding smart constructors (`(x + 0) ^ 0 == x`, etc.). -/
private def testSmartBuilder : Bool :=
  let b0 : BlockBuilder := { nv := 2 }
  let x : SsaVal 64 := .var 0
  let y : SsaVal 64 := .var 1
  -- Identity & constant folds emit 0 redundant statements.
  let (b1, x1) := b0.mkAdd x (.imm 0#64)
  let (b2, x2) := b1.mkXor x1 (.imm 0#64)
  let (b3, z0) := b2.mkXor y y
  let (b4, x3) := b3.mkOr x2 z0
  let (b5, c12) := b4.mkAdd (.imm 5#64) (.imm 7#64)
  let (b6, sum) := b5.mkAdd x3 c12 (some "rax")
  let (b7, prod) := b6.mkMul sum y (some "rax")
  let tf := stmtsToTFlat 2 0 b7.stmts.toList (.ret (prod, ()))
  let res := mkStraightLineResult "smart_fn" [i64, i64] [i64] tf
    { origRegs := b7.origRegs.toList } 4 4
  res.wfOk && res.noHltOk && b5.stmts.size == 0 && b7.stmts.size == 2

#guard testSmartBuilder

/-- Width conversions, boolean folding, and `select` folding produce well-formed `TFlatFn`. -/
private def testWidthAndSelect : Bool :=
  let b0 : BlockBuilder := { nv := 2 }
  let a : SsaVal 64 := .var 0
  let b : SsaVal 64 := .var 1
  let (b1, a32) := b0.mkTrunc 64 32 a
  let (b2, a64) := b1.mkZext 32 64 a32
  let (b3, c) := b2.mkCmp .ult a64 b
  let (b4, selTrue) := b3.mkSelect (.imm true) a64 b
  let (b5, selDyn) := b4.mkSelect c selTrue b
  let tf := stmtsToTFlat 2 0 b5.stmts.toList (.ret (selDyn, ()))
  let res := mkStraightLineResult "width_sel" [i64, i64] [i64] tf {} 5 5
  res.wfOk && res.noHltOk && selTrue == a64

#guard testWidthAndSelect

/-- Multi-block `TFlat.group` CFG builder (`entry -> header <-> body -> exit`) passes `wfCheck`. -/
private def testMultiBlockCfg : Bool :=
  let nBlocks := 3
  let entryTerm : LvlTerm [i64] := .jump 0 (mkI64Tup [.var 0, .imm 0#64])
  let entryTf := stmtsToTFlat 1 nBlocks [] entryTerm
  let bHdr0 : BlockBuilder := { nv := 3 }
  let (bHdr1, cond) := bHdr0.mkCmp .ne (w := 64) (.var 1) (.imm 0#64)
  let hdrTerm : LvlTerm [i64] :=
    .jnz cond (.jump 1 (mkI64Tup [.var 1, .var 2])) (.jump 2 (mkI64Tup [.var 1, .var 2]))
  let hdrTf := stmtsToTFlat 3 nBlocks bHdr1.stmts.toList hdrTerm
  let bLat0 : BlockBuilder := { nv := 3 }
  let (bLat1, nextI) := bLat0.mkSub (w := 64) (.var 1) (.imm 1#64)
  let (bLat2, nextAcc) := bLat1.mkAdd (w := 64) (.var 2) (.var 1)
  let latTerm : LvlTerm [i64] := .jump 0 (mkI64Tup [nextI, nextAcc])
  let latTf := stmtsToTFlat 3 nBlocks bLat2.stmts.toList latTerm
  let exitTf := stmtsToTFlat 3 nBlocks [] (.ret (.var 2, ()))
  let res := mkCfgResult "sum_loop" [i64] [i64]
    [(2, hdrTf), (2, latTf), (2, exitTf)] entryTf {} 6 6
  res.wfOk && res.noHltOk && res.blocks == 4

#guard testMultiBlockCfg

/-- Multi-result `.addc 64` + `.umulw 64` level indexing passes `TFlatFn.wfCheck`. -/
private def testMultiResultCarryMul : Bool :=
  let b0 : BlockBuilder := { nv := 2 }
  let a : SsaVal 64 := .var 0
  let b : SsaVal 64 := .var 1
  let (b1, lo, hi) := b0.emit2 (.umulw 64) (a, b, ()) (some "rax") (some "rdx")
  let (b2, s0, c0) := b1.emit2 (.addc 64) (lo, a, .imm false, ()) (some "rax") (some "CF")
  let (b3, s1, _) := b2.emit2 (.addc 64) (hi, b, c0, ()) (some "rdx") (some "CF")
  let (b4, out) := b3.mkXor s0 s1
  let tf := stmtsToTFlat 2 0 b4.stmts.toList (.ret (out, ()))
  let res := mkStraightLineResult "carry_mul" [i64, i64] [i64] tf {} 4 4
  res.wfOk && res.noHltOk

#guard testMultiResultCarryMul

/-- JSON escaping and object formatting sanity check. -/
private def testJsonFmt : Bool :=
  jsonObj [("fn", jsonStr "a\"b"), ("ok", "true")] == "{\"fn\": \"a\\\"b\", \"ok\": true}"

#guard testJsonFmt

end LeanQbeTest.T.AsmRoundtripMvpTest
