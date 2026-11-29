module

import LeanQbe.T.Arm64.Isa
import LeanQbe.T.Arm64.PrintAlign
import LeanQbe.T.Driver
import LeanQbe.T.Examples.Programs
import LeanQbe.T.Notation
import Kraken.AArch64.Parser
import Kraken.AArch64.Print
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Arm64.PrintAlign
meta import LeanQbe.T.Driver
meta import LeanQbe.T.Examples.Programs
meta import LeanQbe.T.Notation
meta import Kraken.AArch64.Parser
meta import Kraken.AArch64.Print

/-!
# AArch64 Printer/Parser Round-Trip Tests (`KrakenIsaRoundTripArm64Test`)

Verifies `Kraken.AArch64.Parser.Meta.parse (print p) == p` and aligned-printer round-trips
(after dropping `.p2align 4`) directly on compiled `LeanQbe.T` programs: all 17 distinct
built-in programs from `LeanQbe.T.programs` (`Litmus`, `UnionFind`, `LratTrim`, `LratBytes`,
`Bignum`, `ChaCha`) plus a scalar/bitcnt/ccmp/csneg/div/load-store coverage fixture.
-/

set_option autoImplicit false

section

namespace LeanQbeTest.T.KrakenIsaRoundTripArm64Test

open Lean Meta
open Kraken.AArch64 Kraken.AArch64.Parser
open LeanQbe.T LeanQbe.T.Arm64

private meta def scalarBitArmFn : Fn :=
  ⟨"rt_arm64_forms", [i8, i16, i32, i64, i64], [i64],
    fun _ _ (a8, a16, a32, a64, ptr, ()) =>
    .load i8 (.var ptr) fun m8 =>
    .load i16 (.var ptr) fun m16 =>
    .load i32 (.var ptr) fun m32 =>
    .let_ (op1 (.sext 8 64) (.var m8)) fun (sm8, ()) =>
    .let_ (op1 (.sext 16 64) (.var m16)) fun (sm16, ()) =>
    .let_ (op1 (.sext 32 64) (.var m32)) fun (sm32, ()) =>
    .let_ (op2 (.udiv0 8) (.var a8) (.imm 3#8)) fun (ud8, ()) =>
    .let_ (op2 (.sdiv0 16) (.var a16) (.imm 5#16)) fun (sd16, ()) =>
    .let_ (op2 (.udiv 32) (.var a32) (.imm 7#32)) fun (ud32, ()) =>
    .let_ (op2 (.sdiv 64) (.var a64) (.imm 9#64)) fun (sd64, ()) =>
    .let_ (op1 (.clz 32) (.var ud32)) fun (lz, ()) =>
    .let_ (op1 (.cls 64) (.var sd64)) fun (ls, ()) =>
    .let_ (op1 (.rbit 64) (.var ls)) fun (rb, ()) =>
    .let_ (op1 (.bswap i16) (.var sd16)) fun (b16, ()) =>
    .let_ (op1 (.bswap i32) (.var lz)) fun (b32, ()) =>
    .let_ (op1 (.bswap i64) (.var rb)) fun (b64, ()) =>
    .let_ (op2 (.lshr i64) (.var b64) (.var a64)) fun (lsr64, ()) =>
    .let_ (op2 (.ashr i64) (.var lsr64) (.var a64)) fun (asr64, ()) =>
    .let_ (op2 (.rotr i64) (.var asr64) (.var a64)) fun (ror64, ()) =>
    .let_ (op3 (.addc 32) (.var b32) (.var a32) (.imm false)) fun (ac, cy, ()) =>
    .let_ (op3 (.subb 64) (.var ror64) (.var a64) (.var cy)) fun (sb, _, ()) =>
    .let_ (op2 (.smulw 64) (.var sb) (.var a64)) fun (slo, shi, ()) =>
    .let_ (op2 (.cmp .slt i32 .bool rfl) (.var ac) (.imm 10#32)) fun (c0, ()) =>
    .let_ (op2 (.cmp .sge i64 .bool rfl) (.var slo) (.imm (-1#64))) fun (c1, ()) =>
    .let_ (op2 (.and .bool) (.var c0) (.var c1)) fun (cc, ()) =>
    .let_ (op2 (.cmp .slt i8 .bool rfl) (.var m8) (.imm 5#8)) fun (cb8, ()) =>
    .let_ (op2 (.and .bool) (.var cb8) (.var cc)) fun (cc2, ()) =>
    .let_ (op1 (.neg i64) (.var sm32)) fun (nsm32, ()) =>
    .let_ (op3 (.select i64) (.var cc2) (.var sm32) (.var nsm32)) fun (selNeg, ()) =>
    .let_ (op3 (.select i64) (.var cc) (.var sm8) (.var sm16)) fun (sel, ()) =>
    .let_ (op1 (.zext 8 64) (.var ud8)) fun (z8, ()) =>
    .let_ (op1 (.sext 16 64) (.var b16)) fun (s16, ()) =>
    .let_ (op2 (.add i64) (.var sel) (.var selNeg)) fun (t0, ()) =>
    .let_ (op2 (.add i64) (.var t0) (.var shi)) fun (t1, ()) =>
    .let_ (op2 (.add i64) (.var t1) (.var z8)) fun (t2, ()) =>
    .let_ (op2 (.add i64) (.var t2) (.var s16)) fun (out64, ()) =>
    .jnz (.var cc2) (.ret (.var out64, ())) (.ret (.var selNeg, ()))⟩

private meta def stripAlignLines (asm : String) : String :=
  "\n".intercalate <| (asm.splitOn "\n").filter fun ln =>
    ln.trimAscii.toString != loopAlignDirective

private meta def dedupProgs : List (String × List Fn) → List String → List (String × List Fn)
  | [], _ => []
  | (nm, fs) :: rest, seen =>
    let key := String.intercalate "," (fs.map (·.name))
    if seen.contains key then dedupProgs rest seen
    else (nm, fs) :: dedupProgs rest (key :: seen)

private meta def checkOneSuite (name : String) (fs : List Fn) : MetaM Nat := do
  let inl := (Module.optInline { fns := fs }).fns
  let ds ← match Driver.compileFns armIsa armLegalTarget inl with
    | .ok d => pure d
    | .error e => throwError "compile failed for {name}: {e}"
  let plainAsm := Kraken.AArch64.print ds
  let alignedAsm := toAsmAligned ds
  if stripAlignLines alignedAsm != plainAsm then
    throwError "stripAlignLines(toAsmAligned) != print for {name}"
  let pPlain ← Meta.parse plainAsm
  if pPlain != ds then
    throwError "arm64 plain round-trip mismatch in {name}"
  let pAligned ← Meta.parse (stripAlignLines alignedAsm)
  if pAligned != ds then
    throwError "arm64 aligned round-trip mismatch in {name}"
  return ds.length

run_meta do
  let suites := dedupProgs LeanQbe.T.programs [] ++ [("rt_arm64_forms", [scalarBitArmFn])]
  let mut totalDirs := 0
  for (name, fs) in suites do
    totalDirs := totalDirs + (← checkOneSuite name fs)
  IO.println (s!"OK (KrakenIsaRoundTripArm64Test): {suites.length} suites, " ++
    s!"{totalDirs} dirs round-tripped")

end LeanQbeTest.T.KrakenIsaRoundTripArm64Test
