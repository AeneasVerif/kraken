module

public import LeanQbe.T.Examples.Bitblast.Ref.BVProg
public import LeanQbe.T.Examples.BvDecideBridge

/-!
# Bitblast `BVP1` Decoder & `BVLogicalExpr` Reflection TCB (`LeanQbe/Claims/Core/Bitblast.lean`)

## Plain-English Claim
Arch-neutral `KeyDefinitions` and generic reflection bridges for the verified bitblaster
(`Claims/{X64,Arm64}/Bitblast.lean`) and `Std.Tactic.BVDecide`:
1. **Inline `BVP1` decoder TCB**: Restates `BVProg.u32OfBytesLE`, `BVProg.bytesToWordsLE`,
   `BVProg.wordsToBytesLE`, `BVProg.parseWords`, and `BVProg.parse` via kernel-checked `rfl`.
2. **Standard bitvector semantics (`BVLogicalExpr.Unsat`)**: Restates `Std.Tactic.BVDecide`
   unsatisfiability (`∀ assign, e.eval assign = false`) via `Iff.rfl` — zero private BV semantics.
3. **Word-to-byte parser refinement (`parse_wordsToBytesLE`)**: Any `List Nat` accepted by
   `BVProg.parseWords` parses identically after little-endian serialization via `BVProg.parse`.
4. **Solver-parametric reflection bridge (`unsat_of_verifyBVExprWith`)**: Given any byte-level
   DIMACS UNSAT solver `solve` whose status-`20` verdict implies `parseDimacs` UNSAT,
   `verifyBVExprWith solve bv fuel = true` proves `bv.Unsat` under `≤ std3` axioms.
5. **In-kernel non-vacuity**: Concrete `BVP1` word stream parsed by `BVProg.parse` into a
   `BVLogicalExpr` plus rejection of non-4-byte-aligned input.

## Trusted Definitions (TCB)
* `Std.Tactic.BVDecide.BVLogicalExpr`, `BVLogicalExpr.eval`, `BVLogicalExpr.Unsat`.
* `BVProg.parse`, `BVProg.parseWords`, `BVProg.bytesToWordsLE`, `BVProg.wordsToBytesLE`,
  `BvDecideBridge.verifyBVExprWith` (restated inline below).

## Explicit Non-Claims / Known Gaps
* **Tactic integration**: `bv_decide_qbe` native execution and observation-axiom gating are
  separate from this pure `≤ std3` reflection bridge.
* **Encoding outside TCB**: `BVProg.encode` is untrusted; soundness rests solely on
  `BVProg.parse` / `BVProg.parseWords` and `Std` `BVLogicalExpr.Unsat`.
* Standard Lean kernel axioms (`propext`, `Classical.choice`, `Quot.sound`) only.
-/

set_option autoImplicit false

namespace LeanQbe.Claims.Core.Bitblast

open Std.Internal.Sat Std.Tactic.BVDecide
open LeanQbe.T.Examples
open LeanQbe.T.Examples.Bitblast.Ref

public section

section KeyDefinitions

/-- Decode 4 little-endian bytes into a 32-bit unsigned `Nat`. -/
theorem u32OfBytesLE_def (b0 b1 b2 b3 : UInt8) :
    BVProg.u32OfBytesLE b0 b1 b2 b3 =
      b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat)) := rfl

/-- Decode a byte stream into 32-bit little-endian words (rejects lengths not divisible by 4). -/
theorem bytesToWordsLE_nil_def : BVProg.bytesToWordsLE [] = some [] := rfl

theorem bytesToWordsLE_cons4_def (b0 b1 b2 b3 : UInt8) (rest : List UInt8) :
    BVProg.bytesToWordsLE (b0 :: b1 :: b2 :: b3 :: rest) =
      (match BVProg.bytesToWordsLE rest with
      | some ws => some (BVProg.u32OfBytesLE b0 b1 b2 b3 :: ws)
      | none => none) := rfl

/-- Encode a list of 32-bit words as a canonical little-endian byte stream (4 bytes per word). -/
theorem wordsToBytesLE_cons_def (w : Nat) (ws : List Nat) :
    BVProg.wordsToBytesLE (w :: ws) =
      (w % 256).toUInt8 :: ((w / 256) % 256).toUInt8 ::
      ((w / 65536) % 256).toUInt8 :: ((w / 16777216) % 256).toUInt8 ::
      BVProg.wordsToBytesLE ws := rfl

/-- Word-level `BVP1` header + table + DAG parser (`BVProg.parseWords`): validates 8 header words
(`magic = "BVP1"`, `ver = 1`, `0 < nNodes`, `root < nNodes`), parses `nVars` variable descriptors,
`nCwords` constant words, and `nNodes` 5-word nodes with zero trailing words, returning the root
Boolean `BVLogicalExpr`. -/
theorem parseWords_hdr_def (magic ver nVars nNodes nCwords root r0 r1 : Nat) (rest : List Nat) :
    BVProg.parseWords (magic :: ver :: nVars :: nNodes :: nCwords :: root :: r0 :: r1 :: rest) =
      (match BVProg.isU32 magic && BVProg.isU32 ver && BVProg.isU32 nVars &&
             BVProg.isU32 nNodes && BVProg.isU32 nCwords && BVProg.isU32 root &&
             BVProg.isU32 r0 && BVProg.isU32 r1 &&
             Nat.beq magic BVProg.bvpMagic && Nat.beq ver BVProg.bvpVersion &&
             Nat.blt 0 nNodes && Nat.blt root nNodes with
      | true =>
        match BVProg.parseVars nVars 0 .empty rest with
        | some (vars, rest1) =>
          match BVProg.parseCwords nCwords 0 .empty rest1 with
          | some (cwords, rest2) =>
            match BVProg.parseNodes vars cwords nNodes 0 .empty rest2 with
            | some (nodes, []) =>
              match nodes.get? root with
              | some (.bool e) => some e
              | _ => none
            | _ => none
          | none => none
        | none => none
      | false => none) := rfl

/-- Canonical byte-level `BVP1` parser (`BVProg.parse`): unpack 4-byte little-endian words and
run `BVProg.parseWords`. -/
theorem parse_def (bs : List UInt8) :
    BVProg.parse bs =
      (match BVProg.bytesToWordsLE bs with
      | some ws => BVProg.parseWords ws
      | none => none) := rfl

/-- Standard Lean `Std.Tactic.BVDecide.BVLogicalExpr.Unsat` semantics: `e` evaluates to `false`
under every bitvector variable assignment `assign`. -/
theorem BVLogicalExpr.Unsat_def (e : BVLogicalExpr) :
    e.Unsat ↔ ∀ assign : BVExpr.Assignment, e.eval assign = false := Iff.rfl

/-- Solver-parametric `BVLogicalExpr` checker: bitblast via `Std`, relabel to 1-based DIMACS,
check `validDimacsB`, and run `solve` expecting UNSAT status `20`. -/
theorem verifyBVExprWith_def (solve : ByteArray → UInt64 → UInt64)
    (bv : BVLogicalExpr) (fuel : UInt64) :
    BvDecideBridge.verifyBVExprWith solve bv fuel =
      (let cnf := (Std.Internal.Sat.AIG.toCNF bv.bitblast.relabelNat).relabel (· + 1)
       BvDecideBridge.validDimacsB cnf && solve (BvDecideBridge.encodeDimacsBA cnf) fuel == 20) :=
  rfl

end KeyDefinitions

/-! ## Core Bitblast Reflection Bridges -/

/-- Zero-axiom word-to-byte parser bridge: `parseWords ws = some e` implies
`parse (wordsToBytesLE ws) = some e`. -/
theorem parse_wordsToBytesLE {ws : List Nat} {e : BVLogicalExpr}
    (h : BVProg.parseWords ws = some e) :
    BVProg.parse (BVProg.wordsToBytesLE ws) = some e :=
  BVProg.parse_wordsToBytesLE h

/-- Solver-parametric `BVLogicalExpr.Unsat` reflection bridge (`BvDecideBridge.lean:138`): any
sound byte-level DIMACS UNSAT solver returning `20` certifies `bv.Unsat` under `≤ std3`. -/
theorem unsat_of_verifyBVExprWith (solve : ByteArray → UInt64 → UInt64)
    (hsound : ∀ (ba : ByteArray) (fuel : UInt64),
      solve ba fuel = 20 →
        ∃ cnf, LratBytes.parseDimacs ba.data.toList = some cnf ∧ cnf.Unsat)
    (bv : BVLogicalExpr) (fuel : UInt64)
    (h : BvDecideBridge.verifyBVExprWith solve bv fuel = true) :
    bv.Unsat :=
  BvDecideBridge.unsat_of_verifyBVExprWith solve hsound bv fuel h

/-! ## Concrete Non-Vacuity Witnesses -/

/-- Minimal valid `BVP1` word stream encoding `BVLogicalExpr.const false` (`opBConst = 25`). -/
@[expose] def sampleFalseWords : List Nat :=
  [BVProg.bvpMagic, BVProg.bvpVersion, 0, 1, 0, 0, 0, 0, BVProg.opBConst, 1, 0, 0, 0]

/-- `BVProg.parse` accepts serialized `sampleFalseWords` as `BVLogicalExpr.const false`. -/
theorem parse_sampleFalse_accept :
    BVProg.parse (BVProg.wordsToBytesLE sampleFalseWords) = some (.const false) := rfl

/-- `BVProg.parse` rejects truncated byte streams whose length is not a multiple of 4. -/
theorem parse_truncated_reject :
    BVProg.parse [0x42, 0x56, 0x50] = none := rfl

end

/-! ## Axiom Audit (`#guard_msgs`) -/

/--
info: 'LeanQbe.Claims.Core.Bitblast.parse_def' depends on axioms: [propext, Classical.choice]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Core.Bitblast.parse_def

/--
info: 'LeanQbe.Claims.Core.Bitblast.BVLogicalExpr.Unsat_def' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Core.Bitblast.BVLogicalExpr.Unsat_def

/--
info: 'LeanQbe.Claims.Core.Bitblast.parse_wordsToBytesLE' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Core.Bitblast.parse_wordsToBytesLE

/--
info: 'LeanQbe.Claims.Core.Bitblast.unsat_of_verifyBVExprWith' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Core.Bitblast.unsat_of_verifyBVExprWith

/--
info: 'LeanQbe.Claims.Core.Bitblast.parse_sampleFalse_accept' depends on axioms:
[propext, Classical.choice]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Core.Bitblast.parse_sampleFalse_accept

/--
info: 'LeanQbe.Claims.Core.Bitblast.parse_truncated_reject' depends on axioms:
[propext, Classical.choice]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Core.Bitblast.parse_truncated_reject

end LeanQbe.Claims.Core.Bitblast
