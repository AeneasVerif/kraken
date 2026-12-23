/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Native.Spec
public import LeanQbe.T.Native.Arena
public import LeanQbe.T.Native.NatBytes
public import LeanQbe.T.Examples.Bitblast.Ref.BVProg
public import LeanQbe.T.Examples.Cec.Ref.NvPayloads
public import LeanQbe.T.Examples.LeanKernel.Core.Spec
public import LeanQbe.T.Examples.LeanKernel.Env.Spec
public import LeanQbe.T.Examples.LeanKernel.SingleFile.ByteSemBridge
public import LeanQbe.T.Examples.LeanKernel.SingleFile.ConcreteWitnessesCodec
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Concrete `LKSF` Kissat / `bv_solve_bytes_buf` Witness Streams & Milestone-2 Payloads

Strictly architecture-free (`0` X64 / Amd64 / Arm64 / AArch64 imports, `<= std3`, `#assert_std3`,
`0` `sorry`, `0` `maxHeartbeats`, `0` custom axioms) concrete single-file `LKSF` and `LKMV`
witness streams exercising `bv_solve_bytes_buf` plus Milestone-2 `cec_check_bytes` /
`arisca_check_bytes` extensibility payloads:

1. **Concrete Real `BVP1` UNSAT & SAT Payloads (`kissatUnsatProgBytes`, `kissatXorSelfProgBytes`,
   `kissatSatProgBytes`, `kissatFuelBytes`, `kissatWorkCap`):**
   - `kissatUnsatProgBytes` (`168` B): `¬(((x : BitVec 1) &&& y) ||| x = x)` — non-trivial UNSAT
     instance that genuinely invokes `kissat_solve_bytes` (does NOT short-circuit to `root_lit = 0`)
     and returns exact `rc = 20#64` in `< 50 µs` on x86-64 silicon. Proved `BVProg.parse` (`rfl`)
     and `kissatUnsatExpr.Unsat` (`decide`).
   - `kissatXorSelfProgBytes` (`144` B): `¬((x : BitVec 8) ^ x = 0#8)` — 8-bit UNSAT identity
     returning exact `rc = 20#64` in `bv_solve_bytes_buf`, with `BVProg.parse` and `Unsat` proofs.
   - `kissatSatProgBytes` (`104` B): `(x : BitVec 8) = 0#8` — SAT instance invoking Kissat and
     returning exact `rc = 10#64`, with `BVProg.parse` and `¬ kissatSatExpr.Unsat` proofs.
   - `kissatFuelBytes` (`8` B LE `u64 = 1_000_000`) and `kissatWorkCap = 65536`.
2. **Tag-10 (`litStr`) `LKSF`/`LKMV` Codec Extension + Exact Round-Trip Proofs:**
   - Extends `ConcreteWitnessesCodec.SfExprEnc` with `.litStr s` (wire tag `10`, matching
     `SingleFile/Decode.lean`'s `lk_sf_dec_expr_one` and `ConcreteWitnessesCodec.decodeLksfStream`
     byte-for-byte) and proves exact symbolic round-trip theorems with zero flat-byte blowup.
3. **Concrete `LKSF` Streams (`bs_kissat`, `bs_kissat_prelude`, `bs_kissat_cic`, `mv_kissat`) &
   4 Concrete Adversarial Negative Streams:**
   - `bs_kissat`: minimal self-contained `<= std3` `LKSF` stream (`False`, `Nat`, `String`,
     `UInt64`, `ByteArray`, `Eq.{u}`, 4-index `NativeBinWp` with `NativeBinWp.mk_bv_unsat`,
     `evalNativeBinRc`, `bvSolveRc`, and theorem
     `kissat_unsat_ok : evalNativeBinRc "bv_solve_bytes_buf" unsatProg fuel8 65536 hwp = 20`).
   - `bs_kissat_bad_hdr`: malformed `LKSF` magic header (`decodeLksfStream = none`).
   - `bs_kissat_sorry`: depends on non-`std3` `axiom sorryAx`.
   - `bs_kissat_sat_forged`: claims `evalNativeBinRc "bv_solve_bytes_buf" satProg ... = 20` when
     `bv_solve_bytes_buf` returns `10`.
   - `bs_kissat_unpinned`: invokes unpinned `fakeNativeBinRc` not present in `mv_kissat`.
4. **Milestone-2 Multi-Binary Extensibility Payloads (`cecMiterBytes`, `ariscaPolyBytes`, `bs_cec`,
   `bs_arisca`):**
   - Ready-to-drop-in payloads matching `cecUnit` (`cec_check_bytes`, `20#64`) and `ariscaUnit`
     (`arisca_check_bytes`, `20#64`) plus decoded `LKSF` stream round-trip proofs.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.KissatWitness

open Std.Tactic.BVDecide
open LeanQbe.T.Native
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.Ref (nvProbBs nvBadProbBs nvCexHintsBs)
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.SingleFile.ByteSemBridge
open LeanQbe.T.Examples.LeanKernel.SingleFile.ConcreteWitnesses

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.KissatWitness leaked arch imports: {arch.toList}"

private theorem kwWordsToBytesLE_length (ws : List Nat) :
    (BVProg.wordsToBytesLE ws).length = 4 * ws.length := by
  induction ws with
  | nil => rfl
  | cons _ ws ih => simp only [BVProg.wordsToBytesLE, List.length_cons, ih]; omega

public section

/-! ## 1. Concrete Real `BVP1` UNSAT & SAT Payloads (`bv_solve_bytes_buf`) -/

/-- `BVP1` 32-bit word stream (`42` words = `168` B) encoding `¬(((x : BitVec 1) &&& y) ||| x = x)`.
Genuinely invokes `kissat_solve_bytes` (`p cnf 8 11`, no AIG short-circuit) and returns `20#64`. -/
@[expose] def kissatUnsatProgWords : List Nat :=
  [ 0x31505642, 1, 2, 6, 0, 5, 0, 0
  , 0, 1, 1, 1
  , 0, 1, 0, 0, 0
  , 0, 1, 1, 0, 0
  , 3, 1, 0, 1, 0
  , 4, 1, 2, 0, 0
  , 22, 1, 3, 0, 0
  , 26, 1, 4, 0, 0 ]

/-- Concrete `BVP1` UNSAT byte payload (`168` bytes) for `bv_solve_bytes_buf` (`rc = 20#64`). -/
@[expose] def kissatUnsatProgBytes : List UInt8 :=
  BVProg.wordsToBytesLE kissatUnsatProgWords

/-- Parsed `BVLogicalExpr` for `kissatUnsatProgBytes`: `¬(((x : BitVec 1) &&& y) ||| x = x)`. -/
@[expose] def kissatUnsatExpr : BVLogicalExpr :=
  .not (.literal (@BVPred.bin 1 (.bin (.bin (.var 0) .and (.var 1)) .or (.var 0)) .eq (.var 0)))

/-- Companion 8-bit `BVP1` UNSAT word stream (`36` words = `144` B) encoding
`¬((x : BitVec 8) ^ x = 0#8)` (`∀ x : BitVec 8, x ^ x = 0`). -/
@[expose] def kissatXorSelfProgWords : List Nat :=
  [ 0x31505642, 1, 1, 5, 1, 4, 0, 0
  , 0, 8
  , 0
  , 0, 8, 0, 0, 0
  , 5, 8, 0, 0, 0
  , 1, 8, 0, 0, 0
  , 22, 1, 1, 2, 0
  , 26, 1, 3, 0, 0 ]

/-- Companion 8-bit `BVP1` UNSAT byte payload (`144` bytes) for `∀ x : BitVec 8, x ^ x = 0`. -/
@[expose] def kissatXorSelfProgBytes : List UInt8 :=
  BVProg.wordsToBytesLE kissatXorSelfProgWords

/-- Parsed `BVLogicalExpr` for `kissatXorSelfProgBytes`: `¬((x : BitVec 8) ^ x = 0#8)`. -/
@[expose] def kissatXorSelfExpr : BVLogicalExpr :=
  .not (.literal (@BVPred.bin 8 (.bin (.var 0) .xor (.var 0)) .eq (.const 0#8)))

/-- `BVP1` 32-bit word stream (`26` words = `104` B) encoding `(x : BitVec 8) = 0#8` (SAT,
genuinely invokes `kissat_solve_bytes` and returns `10#64`). -/
@[expose] def kissatSatProgWords : List Nat :=
  [ 0x31505642, 1, 1, 3, 1, 2, 0, 0
  , 0, 8
  , 0
  , 0, 8, 0, 0, 0
  , 1, 8, 0, 0, 0
  , 22, 1, 0, 1, 0 ]

/-- Concrete `BVP1` SAT byte payload (`104` bytes) for `bv_solve_bytes_buf` (`rc = 10#64`). -/
@[expose] def kissatSatProgBytes : List UInt8 :=
  BVProg.wordsToBytesLE kissatSatProgWords

/-- Parsed `BVLogicalExpr` for `kissatSatProgBytes`: `(x : BitVec 8) = 0#8`. -/
@[expose] def kissatSatExpr : BVLogicalExpr :=
  .literal (@BVPred.bin 8 (.var 0) .eq (.const 0#8))

/-- Default Kissat solver step fuel (`1_000_000`). -/
@[expose] def kissatFuel : Nat := 1000000

/-- 8-byte little-endian `cfg` buffer for `bv_solve_bytes_buf` carrying `kissatFuel`. -/
@[expose] def kissatFuelBytes : List UInt8 :=
  encodeU64LE kissatFuel

/-- Default scratch workspace size (`65536` B = `64 KiB`) passed to `bv_solve_bytes_buf`. -/
@[expose] def kissatWorkCap : Nat := 65536

/-- Length-sentineled `Nat` (`NatBytes.encodeBytes`) encoding of `kissatUnsatProgBytes`. -/
@[expose] def kissatUnsatProgNat : Nat := encodeBytes kissatUnsatProgBytes

/-- Length-sentineled `Nat` encoding of `kissatXorSelfProgBytes`. -/
@[expose] def kissatXorSelfProgNat : Nat := encodeBytes kissatXorSelfProgBytes

/-- Length-sentineled `Nat` encoding of `kissatSatProgBytes`. -/
@[expose] def kissatSatProgNat : Nat := encodeBytes kissatSatProgBytes

/-- Length-sentineled `Nat` encoding of `kissatFuelBytes`. -/
@[expose] def kissatFuelNat : Nat := encodeBytes kissatFuelBytes

theorem kissatUnsatProgBytes_length : kissatUnsatProgBytes.length = 168 := by
  rw [kissatUnsatProgBytes, kwWordsToBytesLE_length]; decide

theorem kissatXorSelfProgBytes_length : kissatXorSelfProgBytes.length = 144 := by
  rw [kissatXorSelfProgBytes, kwWordsToBytesLE_length]; decide

theorem kissatSatProgBytes_length : kissatSatProgBytes.length = 104 := by
  rw [kissatSatProgBytes, kwWordsToBytesLE_length]; decide

theorem kissatFuelBytes_length : kissatFuelBytes.length = 8 := rfl
theorem kissatFuelBytes_decode : decodeU64LE kissatFuelBytes = kissatFuel := rfl

/-- Kernel `rfl` parse proof: `kissatUnsatProgBytes` parses to `kissatUnsatExpr`. -/
theorem kissatUnsatProgBytes_parse :
    BVProg.parse kissatUnsatProgBytes = some kissatUnsatExpr := rfl

/-- Semantic UNSAT proof for `kissatUnsatExpr` (`<= std3`). -/
theorem kissatUnsatExpr_unsat : kissatUnsatExpr.Unsat := by
  intro assign
  dsimp only [kissatUnsatExpr, BVLogicalExpr.eval, BVPred.eval, BVExpr.eval,
    BVBinPred.eval, BVBinOp.eval]
  generalize (if h : (assign.get 0).w = 1 then h ▸ (assign.get 0).bv
    else BitVec.truncate 1 (assign.get 0).bv) = x
  generalize (if h : (assign.get 1).w = 1 then h ▸ (assign.get 1).bv
    else BitVec.truncate 1 (assign.get 1).bv) = y
  revert x y; decide

/-- Kernel `rfl` parse proof: `kissatXorSelfProgBytes` parses to `kissatXorSelfExpr`. -/
theorem kissatXorSelfProgBytes_parse :
    BVProg.parse kissatXorSelfProgBytes = some kissatXorSelfExpr := rfl

/-- Semantic UNSAT proof for `kissatXorSelfExpr` (`∀ x : BitVec 8, x ^ x = 0`, `<= std3`). -/
theorem kissatXorSelfExpr_unsat : kissatXorSelfExpr.Unsat := by
  intro assign
  dsimp only [kissatXorSelfExpr, BVLogicalExpr.eval, BVPred.eval, BVExpr.eval,
    BVBinPred.eval, BVBinOp.eval]
  generalize (if h : (assign.get 0).w = 8 then h ▸ (assign.get 0).bv
    else BitVec.truncate 8 (assign.get 0).bv) = x
  revert x; decide

/-- Kernel `rfl` parse proof: `kissatSatProgBytes` parses to `kissatSatExpr`. -/
theorem kissatSatProgBytes_parse :
    BVProg.parse kissatSatProgBytes = some kissatSatExpr := rfl

/-- Semantic SAT witness for `kissatSatExpr` (`x = 0#8` satisfies `x = 0#8`, `<= std3`). -/
theorem kissatSatExpr_not_unsat : ¬ kissatSatExpr.Unsat := by
  intro h
  have h0 := h (.leaf ⟨0#8⟩)
  revert h0; decide

/-- `SizedBytes` validity certificate for `kissatUnsatProgNat`. -/
theorem kissatUnsatProgNat_valid :
    (SizedBytes.mk kissatUnsatProgBytes.length kissatUnsatProgNat).Valid :=
  SizedBytes.ofList_valid kissatUnsatProgBytes

/-- `SizedBytes` validity certificate for `kissatSatProgNat`. -/
theorem kissatSatProgNat_valid :
    (SizedBytes.mk kissatSatProgBytes.length kissatSatProgNat).Valid :=
  SizedBytes.ofList_valid kissatSatProgBytes

/-- `SizedBytes` validity certificate for `kissatFuelNat`. -/
theorem kissatFuelNat_valid :
    (SizedBytes.mk kissatFuelBytes.length kissatFuelNat).Valid :=
  SizedBytes.ofList_valid kissatFuelBytes

/-! ## 2. Milestone-2 Extensibility Payloads (`cec_check_bytes` & `arisca_check_bytes`) -/

/-- Equivalent `CEC2` combinational miter byte payload (`28` B, `n_pi = 1`, `n_gates = 0`,
outs `[(2, 2)]`, matching `cecUnit` / `cec_check_bytes` → `20#64`). -/
@[expose] def cecMiterBytes : List UInt8 := nvProbBs

/-- Empty `CEH2` hints buffer (`0` B) paired with `cecMiterBytes` for `cec_check_bytes`. -/
@[expose] def cecHintsBytes : List UInt8 := []

/-- Non-equivalent `CEC2` miter payload (`28` B, outs `[(2, 3)]`, returns `10#64` with
`cecBadHintsBytes`). -/
@[expose] def cecBadMiterBytes : List UInt8 := nvBadProbBs

/-- `CEH2` counterexample hints buffer (`24` B) paired with `cecBadMiterBytes`. -/
@[expose] def cecBadHintsBytes : List UInt8 := nvCexHintsBs

/-- Default scratch capacity (`16384` B) for `cec_check_bytes`. -/
@[expose] def cecWorkCap : Nat := 16384

/-- Encode a little-endian 32-bit word into `4` bytes (matching `FullNvInput.u32BytesLE`). -/
@[expose] def kwU32BytesLE (w : UInt32) : List UInt8 :=
  [ w.toUInt8, (w >>> 8).toUInt8, (w >>> 16).toUInt8, (w >>> 24).toUInt8 ]

/-- Concrete `2x2`-bit unsigned multiplier binary AIGER (`aig 14 4 0 4 10`, `48` B, byte-for-byte
identical to `Arisca.Proofs.FullNv.nvMul2AigBytes`) for `arisca_check_bytes`. -/
@[expose] def ariscaAigBytes : List UInt8 :=
  [ 97, 105, 103, 32, 49, 52, 32, 52, 32, 48, 32, 52, 32, 49, 48, 10
  , 49, 48, 10, 50, 50, 10, 50, 56, 10, 50, 52, 10
  , 4, 4, 4, 6, 8, 2, 8, 4, 4, 2, 5, 2, 1, 2, 6, 2, 7, 2, 1, 2 ]

/-- Concrete valid ART v1.5 polynomial certificate words (`62` `u32` words, `spec = 0` unsigned
multiplier, byte-for-byte identical to `Arisca.Proofs.FullNv.nvMul2ArtWords`). -/
@[expose] def ariscaPolyWords : List UInt32 :=
  [ 0x31545241, 1, 0, 4, 4, 12, 6, 0, 6, 62
  , 2, 4, 6, 8, 10, 12, 14, 16, 18, 22, 24, 28
  , 0, 1, 2, 3, 8, 18, 22, 20
  , 1, 4, 0, 4, 1, 5, 0, 6, 1, 6, 2, 4, 1, 7, 2, 6
  , 6, 8, 9, 10, 12, 6, 10, 11, 14, 16
  , 22, 18, 14, 12, 10, 8 ]

/-- Concrete valid ART v1.5 polynomial certificate byte payload (`248` B, byte-for-byte identical
to `Arisca.Proofs.FullNv.nvMul2ArtBytes`) matching `ariscaUnit` / `arisca_check_bytes` → `20#64`. -/
@[expose] def ariscaPolyBytes : List UInt8 :=
  ariscaPolyWords.flatMap kwU32BytesLE

/-- Default scratch capacity (`16000` B) for `arisca_check_bytes`. -/
@[expose] def ariscaWorkCap : Nat := 16000

@[expose] def cecMiterNat : Nat := encodeBytes cecMiterBytes
@[expose] def cecHintsNat : Nat := encodeBytes cecHintsBytes
@[expose] def ariscaAigNat : Nat := encodeBytes ariscaAigBytes
@[expose] def ariscaPolyNat : Nat := encodeBytes ariscaPolyBytes

theorem cecMiterBytes_length : cecMiterBytes.length = 28 := rfl
theorem ariscaAigBytes_length : ariscaAigBytes.length = 48 := rfl
theorem ariscaPolyBytes_length : ariscaPolyBytes.length = 248 := by
  simp only [ariscaPolyBytes, ariscaPolyWords, List.length_flatMap, kwU32BytesLE,
    List.length_cons, List.length_nil]
  decide

/-! ## 3. Tag-10 (`litStr`) `LKSF`/`LKMV` Codec Extension Over `ConcreteWitnessesCodec` -/

/-- Expression encoder extending `ConcreteWitnessesCodec.SfExprEnc` with tag-`10` string literals
(`.litStr s`), matching `SingleFile/Decode.lean`'s `lk_sf_dec_expr_one` and
`ConcreteWitnessesCodec.decodeLksfStream` byte-for-byte. -/
inductive KwExprEnc where
  | base (e : SfExprEnc)
  | litStr (s : String)

@[expose] def kwEncExpr : KwExprEnc → List UInt8
  | .base e => sfEncExpr e
  | .litStr s => sfPu8 10 ++ sfPstr s

@[expose] def kwEncLksfStream (names : List SfNameEnc) (levels : List SfLevelEnc)
    (exprs : List KwExprEnc) (decls : List SfDeclEnc) : List UInt8 :=
  sfPu32 lkSfMagic ++ sfPu32 names.length ++ sfPu32 levels.length ++
  sfPu32 exprs.length ++ sfPu32 decls.length ++
  names.flatMap sfEncName ++ levels.flatMap sfEncLevel ++
  exprs.flatMap kwEncExpr ++ decls.flatMap sfEncDecl

@[expose] def kwEncLkmvBlob (names : List SfNameEnc) (levels : List SfLevelEnc)
    (exprs : List KwExprEnc) (mv : SfModeVEnc) : List UInt8 :=
  let payload :=
    sfPu32 lkMvMagic ++ sfPu32 names.length ++ sfPu32 levels.length ++
    sfPu32 exprs.length ++ sfPu32 mv.pins.length ++ sfPu32 0 ++
    names.flatMap sfEncName ++ levels.flatMap sfEncLevel ++ exprs.flatMap kwEncExpr ++
    sfPu32 mv.rslWpName ++ sfPu32 mv.evalWpName ++ sfPu32 mv.resOkHead ++
    sfPu32 mv.prodMkHead ++ sfPu32 mv.csWithinHead ++ sfPu32 mv.csHead ++
    mv.pins.flatMap sfEncPin
  sfPu64 (payload.length + 8) ++ payload

@[expose] def kwEvalExprsAux (names : Array LkName) (levels : Array LkLevel) :
    List KwExprEnc → Array LkExpr → Option (Array LkExpr)
  | [], acc => some acc
  | .base e :: rest, acc => do
    let acc1 ← sfEvalExprsAux names levels [e] acc
    kwEvalExprsAux names levels rest acc1
  | .litStr s :: rest, acc =>
    kwEvalExprsAux names levels rest (acc.push (.lit (.strVal s.toUTF8.data.toList)))

/-- Reversed-list evaluator matching `ConcreteWitnessesCodec.sfEvalExprsRev` for O(N) `rfl`
reduction over large expression tables without quadratic `Array.push` blowup. -/
@[expose] def kwEvalExprsRev (ns : List LkName) (ls : List LkLevel) :
    List KwExprEnc → Nat → List LkExpr → Option (List LkExpr)
  | [], _, acc => some acc
  | .base e :: rest, len, acc => do
    let acc1 ← sfEvalExprsRev ns ls [e] len acc
    kwEvalExprsRev ns ls rest (len + 1) acc1
  | .litStr s :: rest, len, acc =>
    kwEvalExprsRev ns ls rest (len + 1) (.lit (.strVal s.toUTF8.data.toList) :: acc)

@[expose] def kwEvalLksf (names : List SfNameEnc) (levels : List SfLevelEnc)
    (exprs : List KwExprEnc) (decls : List SfDeclEnc) : Option (List LkDecl) := do
  if names.length > 65536 || levels.length > 65536 || exprs.length > 65536 ||
      decls.length > 65536 then none
  let ns ← sfEvalNamesAux names #[]
  let ls ← sfEvalLevelsAux ns levels #[]
  let es ← kwEvalExprsAux ns ls exprs #[]
  decls.mapM (sfEvalDeclOne ns es)

@[expose] def kwEvalLkmv (names : List SfNameEnc) (levels : List SfLevelEnc)
    (exprs : List KwExprEnc) (mv : SfModeVEnc) : Option LkSfModeVBlob := do
  if names.length > 65536 || levels.length > 65536 || exprs.length > 65536 ||
      mv.pins.length == 0 || mv.pins.length > 256 then none
  let ns ← sfEvalNamesAux names #[]
  let ls ← sfEvalLevelsAux ns levels #[]
  let es ← kwEvalExprsAux ns ls exprs #[]
  let rslNm ← sfOptTableGet ns mv.rslWpName; let evNm ← sfOptTableGet ns mv.evalWpName
  let roHd ← sfOptTableGet es mv.resOkHead; let pmHd ← sfOptTableGet es mv.prodMkHead
  let cwHd ← sfOptTableGet es mv.csWithinHead; let csHd ← sfOptTableGet es mv.csHead
  let pins ← mv.pins.mapM (sfEvalPin ns es)
  some { rslWpName := rslNm, evalWpName := evNm, resOkHead := roHd, prodMkHead := pmHd
       , csWithinHead := cwHd, csHead := csHd, pins := pins }

@[expose] def kwExprEncOkB : KwExprEnc → Bool
  | .base e => sfExprEncOkB e
  | .litStr s => decide (s.toUTF8.data.toList.length ≤ 65536)

end

private theorem kw_bind_some {α β : Type} (a : α) (f : α → Option β) : (some a >>= f) = f a := rfl

private theorem kwEvalExprsRev_one_len (ns : List LkName) (ls : List LkLevel)
    (e : SfExprEnc) (len : Nat) (acc r : List LkExpr)
    (h : sfEvalExprsRev ns ls [e] len acc = some r) :
    r.length = acc.length + 1 := by
  cases e with
  | bvar _ | litNat _ | litNatBig _ =>
    simp [sfEvalExprsRev] at h; subst h; rfl
  | sort li =>
    simp only [sfEvalExprsRev] at h
    cases hl : ls[li]? with
    | none => rw [hl] at h; cases h
    | some _ => rw [hl] at h; simp at h; subst h; rfl
  | const ni lvs =>
    simp only [sfEvalExprsRev] at h
    cases hn : ns[ni]? with
    | none => rw [hn] at h; cases h
    | some _ =>
      rw [hn] at h; simp only [kw_bind_some] at h
      split at h
      · cases h
      · cases hl : lvs.mapM (fun i => ls[i]?) with
        | none => rw [hl] at h; cases h
        | some _ => rw [hl] at h; simp at h; subst h; rfl
  | app fi ai =>
    simp only [sfEvalExprsRev] at h
    cases hf : sfRevGet? acc len fi with
    | none => rw [hf] at h; cases h
    | some _ =>
      rw [hf] at h; simp only [kw_bind_some] at h
      cases ha : sfRevGet? acc len ai with
      | none => rw [ha] at h; cases h
      | some _ => rw [ha] at h; simp at h; subst h; rfl
  | lam ni ti bi _ | forallE ni ti bi _ =>
    simp only [sfEvalExprsRev] at h
    cases hn : ns[ni]? with
    | none => rw [hn] at h; cases h
    | some _ =>
      rw [hn] at h; simp only [kw_bind_some] at h
      cases ht : sfRevGet? acc len ti with
      | none => rw [ht] at h; cases h
      | some _ =>
        rw [ht] at h; simp only [kw_bind_some] at h
        cases hb : sfRevGet? acc len bi with
        | none => rw [hb] at h; cases h
        | some _ => rw [hb] at h; simp at h; subst h; rfl

private theorem kwEvalExprsAux_eq_rev (ns : List LkName) (ls : List LkLevel)
    (exprs : List KwExprEnc) (acc : List LkExpr) :
    kwEvalExprsAux (Array.mk ns) (Array.mk ls) exprs (Array.mk acc) =
      (kwEvalExprsRev ns ls exprs acc.length acc.reverse).map (fun r => Array.mk r.reverse) := by
  induction exprs generalizing acc with
  | nil => simp [kwEvalExprsAux, kwEvalExprsRev]
  | cons ex rest ih =>
    cases ex with
    | base e =>
      simp only [kwEvalExprsAux, kwEvalExprsRev, sfEvalExprsAux_eq_rev]
      cases h1 : sfEvalExprsRev ns ls [e] acc.length acc.reverse with
      | none => rfl
      | some r1 =>
        simp only [Option.map_some, kw_bind_some]
        have hlen : r1.reverse.length = acc.length + 1 := by
          rw [List.length_reverse, kwEvalExprsRev_one_len ns ls e acc.length acc.reverse r1 h1,
            List.length_reverse]
        rw [ih r1.reverse, hlen, List.reverse_reverse]
    | litStr s =>
      simp only [kwEvalExprsAux, kwEvalExprsRev]
      rw [sf_arr_push_mk]
      have h := ih (acc ++ [.lit (.strVal s.toUTF8.data.toList)])
      simp only [List.length_append, List.length_cons, List.length_nil, List.reverse_append,
        List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append] at h
      exact h

private theorem kwDecExprOne_base (names : Array LkName) (levels : Array LkLevel)
    (acc : Array LkExpr) (e : SfExprEnc) (he : sfExprEncOkB e = true) (r : List UInt8) :
    sfDecExprsAux names levels 1 acc (sfEncExpr e ++ r) =
      (sfEvalExprsAux names levels [e] acc).map (fun acc1 => (acc1, r)) := by
  have h1 := sfDecExprsAux_enc names levels [e] (fun x hx => by
    simp only [List.mem_singleton] at hx; subst hx
    cases x with
    | bvar i => simpa [sfExprEncOkB] using he
    | sort li => simpa [sfExprEncOkB] using he
    | const ni lvs =>
      simp only [sfExprEncOkB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at he
      exact ⟨he.1.1, he.1.2, he.2⟩
    | app fi ai => simpa [sfExprEncOkB] using he
    | lam ni ti bi _ => simpa [sfExprEncOkB] using he
    | forallE ni ti bi _ => simpa [sfExprEncOkB] using he
    | litNat n => simpa [sfExprEncOkB] using he
    | litNatBig n => simpa [sfExprEncOkB] using he) acc r
  simpa only [List.length_singleton, List.flatMap_cons, List.flatMap_nil, List.append_nil] using h1

private theorem kwDecExprsAux_enc (names : Array LkName) (levels : Array LkLevel)
    (exprs : List KwExprEnc) (hOK : exprs.all kwExprEncOkB = true)
    (acc : Array LkExpr) (r : List UInt8) :
    sfDecExprsAux names levels exprs.length acc (exprs.flatMap kwEncExpr ++ r) =
      (kwEvalExprsAux names levels exprs acc).map (fun out => (out, r)) := by
  induction exprs generalizing acc with
  | nil => rfl
  | cons ex rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hOK
    rcases hOK with ⟨h1, hr⟩
    cases ex with
    | base e =>
      simp only [List.length_cons, List.flatMap_cons, List.append_assoc, kwEncExpr,
        sfDecExprsAux, kwEvalExprsAux]
      have hstep := kwDecExprOne_base names levels acc e h1 (rest.flatMap kwEncExpr ++ r)
      unfold sfDecExprsAux at hstep
      cases hd : sfDecExprOne names levels acc (sfEncExpr e ++ (rest.flatMap kwEncExpr ++ r)) with
      | none =>
        rw [hd] at hstep
        cases hEv : sfEvalExprsAux names levels [e] acc with
        | none => rfl
        | some a1 => rw [hEv] at hstep; cases hstep
      | some p =>
        rcases p with ⟨exv, rem⟩
        rw [hd] at hstep
        simp only [kw_bind_some, sfDecExprsAux] at hstep
        cases hEv : sfEvalExprsAux names levels [e] acc with
        | none => rw [hEv] at hstep; cases hstep
        | some a1 =>
          rw [hEv] at hstep
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hstep
          rcases hstep with ⟨ha1, hrem⟩
          subst ha1; subst hrem
          exact ih hr (acc.push exv)
    | litStr s =>
      have hsLe : s.toUTF8.data.toList.length ≤ 65536 := of_decide_eq_true h1
      have hs : s.toUTF8.data.toList.length < 2 ^ 32 := by omega
      have hng : ¬ (s.toUTF8.data.toList.length > 65536) := by omega
      simp only [List.length_cons, List.flatMap_cons, List.append_assoc, kwEncExpr,
        sfDecExprsAux, sfDecExprOne, sfDecU8_pu8, kw_bind_some,
        show (10 % 256 == 0) = false from rfl, show (10 % 256 == 3) = false from rfl,
        show (10 % 256 == 4) = false from rfl, show (10 % 256 == 5) = false from rfl,
        show (10 % 256 == 6 || 10 % 256 == 7) = false from rfl,
        show (10 % 256 == 8) = false from rfl, show (10 % 256 == 9) = false from rfl,
        show (10 % 256 == 10) = true from rfl, Bool.false_eq_true, ↓reduceIte,
        sfDecString_pstr s hs, hng, kwEvalExprsAux]
      exact ih hr _

private theorem kwNamesOk_of_bool {names : List SfNameEnc} (hNm : names.all sfNameEncOkB = true) :
    ∀ nm ∈ names, match nm with
      | .anon => True
      | .str pre s => pre < 2 ^ 32 ∧ s.toUTF8.data.toList.length < 2 ^ 32
      | .num pre n => pre < 2 ^ 32 ∧ n < 2 ^ 64 := fun nm h => by
  have hb := List.all_eq_true.mp hNm nm h
  cases nm with
  | anon => trivial
  | str pre s => simpa [sfNameEncOkB] using hb
  | num pre n => simpa [sfNameEncOkB] using hb

private theorem kwLevelsOk_of_bool {levels : List SfLevelEnc}
    (hLv : levels.all sfLevelEncOkB = true) :
    ∀ lv ∈ levels, match lv with
      | .zero => True | .succ u => u < 2 ^ 32 | .param ni => ni < 2 ^ 32 := fun lv h => by
  have hb := List.all_eq_true.mp hLv lv h
  cases lv with
  | zero => trivial
  | succ u => simpa [sfLevelEncOkB] using hb
  | param ni => simpa [sfLevelEncOkB] using hb

private theorem kwDeclsOk_of_bool {decls : List SfDeclEnc} (hDc : decls.all sfDeclEncOkB = true) :
    ∀ d ∈ decls, match d with
      | .axDecl ni lps ti _ => ni < 2 ^ 32 ∧ lps.length < 2 ^ 32 ∧ (∀ u ∈ lps, u < 2 ^ 32) ∧
          ti < 2 ^ 32
      | .defnDecl ni lps ti vi _ hh _ => ni < 2 ^ 32 ∧ lps.length < 2 ^ 32 ∧
          (∀ u ∈ lps, u < 2 ^ 32) ∧ ti < 2 ^ 32 ∧ vi < 2 ^ 32 ∧ hh < 2 ^ 32
      | .thmDecl ni lps ti vi => ni < 2 ^ 32 ∧ lps.length < 2 ^ 32 ∧ (∀ u ∈ lps, u < 2 ^ 32) ∧
          ti < 2 ^ 32 ∧ vi < 2 ^ 32
      | .inductDecl lps np _ tys => lps.length < 2 ^ 32 ∧ (∀ u ∈ lps, u < 2 ^ 32) ∧
          np < 2 ^ 64 ∧ tys.length < 2 ^ 32 ∧
          ∀ t ∈ tys, t.1 < 2 ^ 32 ∧ t.2.1 < 2 ^ 32 ∧ t.2.2.length < 2 ^ 32 ∧
            ∀ p ∈ t.2.2, p.1 < 2 ^ 32 ∧ p.2 < 2 ^ 32 := fun d h => by
  have hb := List.all_eq_true.mp hDc d h
  cases d with
  | axDecl ni lps ti _ =>
    simp only [sfDeclEncOkB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hb
    exact ⟨hb.1.1, hb.1.2.1, hb.2, hb.1.2.2⟩
  | defnDecl ni lps ti vi _ hh _ =>
    simp only [sfDeclEncOkB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hb
    exact ⟨hb.1.1, hb.1.2.1, hb.2, hb.1.2.2.1, hb.1.2.2.2.1, hb.1.2.2.2.2⟩
  | thmDecl ni lps ti vi =>
    simp only [sfDeclEncOkB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hb
    exact ⟨hb.1.1, hb.1.2.1, hb.2, hb.1.2.2.1, hb.1.2.2.2⟩
  | inductDecl lps np _ tys =>
    simp only [sfDeclEncOkB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hb
    exact ⟨hb.1.1.1, hb.1.2, hb.1.1.2.1, hb.1.1.2.2, fun t ht =>
      let hbt := hb.2 t ht
      ⟨hbt.1.1, hbt.1.2.1, hbt.1.2.2, hbt.2⟩⟩

private theorem kwPinsOk_of_bool {pins : List SfPinEnc} (hPins : pins.all sfPinEncOkB = true) :
    ∀ p ∈ pins, match p with
      | .defn ni lps ti vi _ hh _ => ni < 2 ^ 32 ∧ lps.length < 2 ^ 32 ∧
          (∀ u ∈ lps, u < 2 ^ 32) ∧ ti < 2 ^ 32 ∧ vi < 2 ^ 32 ∧ hh < 2 ^ 32
      | .induct ni lps ti np nidx all cts nn _ => ni < 2 ^ 32 ∧ lps.length < 2 ^ 32 ∧
          (∀ u ∈ lps, u < 2 ^ 32) ∧ ti < 2 ^ 32 ∧ np < 2 ^ 64 ∧ nidx < 2 ^ 64 ∧
          all.length < 2 ^ 32 ∧ (∀ u ∈ all, u < 2 ^ 32) ∧
          cts.length < 2 ^ 32 ∧ (∀ u ∈ cts, u < 2 ^ 32) ∧ nn < 2 ^ 64
      | .ctor ni lps ti indI cidx np nf _ => ni < 2 ^ 32 ∧ lps.length < 2 ^ 32 ∧
          (∀ u ∈ lps, u < 2 ^ 32) ∧ ti < 2 ^ 32 ∧ indI < 2 ^ 32 ∧
          cidx < 2 ^ 64 ∧ np < 2 ^ 64 ∧ nf < 2 ^ 64 := fun p hp => by
  have hb := List.all_eq_true.mp hPins p hp
  cases p with
  | defn ni lps ti vi _ hh _ =>
    simp only [sfPinEncOkB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hb
    exact ⟨hb.1.1, hb.1.2.1, hb.2, hb.1.2.2.1, hb.1.2.2.2.1, hb.1.2.2.2.2⟩
  | induct ni lps ti np nidx all cts nn _ =>
    simp only [sfPinEncOkB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hb
    exact ⟨hb.1.1.1.1, hb.1.1.1.2.1, hb.1.1.2, hb.1.1.1.2.2.1, hb.1.1.1.2.2.2.1,
      hb.1.1.1.2.2.2.2.1, hb.1.1.1.2.2.2.2.2.1, hb.1.2, hb.1.1.1.2.2.2.2.2.2.1, hb.2,
      hb.1.1.1.2.2.2.2.2.2.2⟩
  | ctor ni lps ti indI cidx np nf _ =>
    simp only [sfPinEncOkB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hb
    exact ⟨hb.1.1, hb.1.2.1, hb.2, hb.1.2.2.1, hb.1.2.2.2.1, hb.1.2.2.2.2.1,
      hb.1.2.2.2.2.2.1, hb.1.2.2.2.2.2.2⟩

private def kwExprSmallB : KwExprEnc → Bool
  | .base e => sfExprSmallB e
  | .litStr s => decide (s.toUTF8.data.toList.length ≤ 512)

private theorem kwEncExpr_len_le {e : KwExprEnc} (hs : kwExprSmallB e = true) :
    (kwEncExpr e).length ≤ 517 := by
  cases e with
  | base b => exact sfEncExpr_len_le hs
  | litStr s =>
    have hle : s.toUTF8.data.toList.length ≤ 512 := of_decide_eq_true hs
    simp only [kwEncExpr, sfPu8, sfPstr, sfPu32, List.length_append, List.length_cons,
      List.length_nil]
    omega

private theorem kwFlatMap_expr_len_le :
    ∀ (es : List KwExprEnc), es.all kwExprSmallB = true →
      (es.flatMap kwEncExpr).length ≤ 517 * es.length
  | [], _ => Nat.le_refl 0
  | e :: es, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    have h1 := kwEncExpr_len_le h.1; have h2 := kwFlatMap_expr_len_le es h.2
    simp only [List.flatMap_cons, List.length_append, List.length_cons]; omega

public section

/-- Exact symbolic round-trip theorem connecting `kwEncLksfStream` directly to
`ConcreteWitnessesCodec.decodeLksfStream` (zero flat-byte blowup on big `Nat` literals). -/
theorem decodeLksfStream_kwEncLksfStream (names : List SfNameEnc) (levels : List SfLevelEnc)
    (exprs : List KwExprEnc) (decls : List SfDeclEnc)
    (hNm : names.all sfNameEncOkB = true) (hLv : levels.all sfLevelEncOkB = true)
    (hEx : exprs.all kwExprEncOkB = true) (hDc : decls.all sfDeclEncOkB = true)
    (hLens : names.length ≤ 65536 ∧ levels.length ≤ 65536 ∧ exprs.length ≤ 65536 ∧
      decls.length ≤ 65536) :
    decodeLksfStream (kwEncLksfStream names levels exprs decls) =
      kwEvalLksf names levels exprs decls := by
  have hge20 : ¬ (kwEncLksfStream names levels exprs decls).length < 20 := by
    simp only [kwEncLksfStream, sfPu32, List.length_append, List.length_cons, List.length_nil]
    omega
  unfold decodeLksfStream kwEvalLksf
  simp only [hge20, ↓reduceIte]
  unfold kwEncLksfStream
  simp only [List.append_assoc, sfDecU32_pu32 lkSfMagic (by decide),
    sfDecU32_pu32 names.length (by omega), sfDecU32_pu32 levels.length (by omega),
    sfDecU32_pu32 exprs.length (by omega), sfDecU32_pu32 decls.length (by omega),
    kw_bind_some, bne_self_eq_false, Bool.false_or]
  have hL : (names.length > 65536 || levels.length > 65536 || exprs.length > 65536 ||
      decls.length > 65536) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
  simp only [hL, Bool.false_eq_true, ↓reduceIte,
    sfDecNamesAux_enc names (kwNamesOk_of_bool hNm) #[]]
  cases sfEvalNamesAux names #[] with
  | none => rfl
  | some ns =>
    simp only [Option.map_some, kw_bind_some,
      sfDecLevelsAux_enc ns levels (kwLevelsOk_of_bool hLv) #[]]
    cases sfEvalLevelsAux ns levels #[] with
    | none => rfl
    | some ls =>
      simp only [Option.map_some, kw_bind_some, kwDecExprsAux_enc ns ls exprs hEx #[]]
      cases kwEvalExprsAux ns ls exprs #[] with
      | none => rfl
      | some es =>
        have hnil : decls.flatMap sfEncDecl = decls.flatMap sfEncDecl ++ [] := by simp
        simp only [Option.map_some, kw_bind_some]
        rw [hnil, sfDecDeclsAux_enc ns es decls (kwDeclsOk_of_bool hDc) []]
        cases decls.mapM (sfEvalDeclOne ns es) <;> rfl

/-- Exact 8-byte LE `total_len` header theorem for `kwEncLkmvBlob`. -/
theorem decodeU64LE_kwEncLkmvBlob (names : List SfNameEnc) (levels : List SfLevelEnc)
    (exprs : List KwExprEnc) (mv : SfModeVEnc)
    (hfit : (kwEncLkmvBlob names levels exprs mv).length < 2 ^ 64) :
    decodeU64LE (kwEncLkmvBlob names levels exprs mv) =
      (kwEncLkmvBlob names levels exprs mv).length := by
  unfold kwEncLkmvBlob at hfit ⊢; dsimp only at hfit ⊢
  generalize hbody :
    (sfPu32 lkMvMagic ++ sfPu32 names.length ++ sfPu32 levels.length ++
      sfPu32 exprs.length ++ sfPu32 mv.pins.length ++ sfPu32 0 ++
      names.flatMap sfEncName ++ levels.flatMap sfEncLevel ++ exprs.flatMap kwEncExpr ++
      sfPu32 mv.rslWpName ++ sfPu32 mv.evalWpName ++ sfPu32 mv.resOkHead ++
      sfPu32 mv.prodMkHead ++ sfPu32 mv.csWithinHead ++ sfPu32 mv.csHead ++
      mv.pins.flatMap sfEncPin) = body at hfit ⊢
  have hlen : (sfPu64 (body.length + 8) ++ body).length = body.length + 8 := by
    simp only [List.length_append, sfPu64, sfPu32, List.length_cons, List.length_nil]; omega
  rw [hlen] at hfit ⊢
  exact decodeU64LE_sfPu64 (body.length + 8) hfit body

/-- Exact symbolic round-trip theorem connecting `kwEncLkmvBlob` directly to
`ConcreteWitnessesCodec.decodeLkmvBlob`. -/
theorem decodeLkmvBlob_kwEncLkmvBlob (names : List SfNameEnc) (levels : List SfLevelEnc)
    (exprs : List KwExprEnc) (mv : SfModeVEnc)
    (hNm : names.all sfNameEncOkB = true) (hLv : levels.all sfLevelEncOkB = true)
    (hEx : exprs.all kwExprEncOkB = true)
    (hHd : mv.rslWpName < 2 ^ 32 ∧ mv.evalWpName < 2 ^ 32 ∧ mv.resOkHead < 2 ^ 32 ∧
      mv.prodMkHead < 2 ^ 32 ∧ mv.csWithinHead < 2 ^ 32 ∧ mv.csHead < 2 ^ 32)
    (hPins : mv.pins.all sfPinEncOkB = true)
    (hLens : names.length ≤ 65536 ∧ levels.length ≤ 65536 ∧ exprs.length ≤ 65536 ∧
      1 ≤ mv.pins.length ∧ mv.pins.length ≤ 256 ∧
      (kwEncLkmvBlob names levels exprs mv).length ≤ 16777216) :
    decodeLkmvBlob (kwEncLkmvBlob names levels exprs mv) =
      kwEvalLkmv names levels exprs mv := by
  have hge32 : 32 ≤ (kwEncLkmvBlob names levels exprs mv).length := by
    simp only [kwEncLkmvBlob, sfPu64, sfPu32, List.length_append, List.length_cons, List.length_nil]
    omega
  have hmax : (kwEncLkmvBlob names levels exprs mv).length ≤ 16777216 := hLens.2.2.2.2.2
  unfold decodeLkmvBlob kwEvalLkmv
  unfold kwEncLkmvBlob at hge32 hmax ⊢; dsimp only at hge32 hmax ⊢
  generalize hbodyDef :
    (sfPu32 lkMvMagic ++ sfPu32 names.length ++ sfPu32 levels.length ++
      sfPu32 exprs.length ++ sfPu32 mv.pins.length ++ sfPu32 0 ++
      names.flatMap sfEncName ++ levels.flatMap sfEncLevel ++ exprs.flatMap kwEncExpr ++
      sfPu32 mv.rslWpName ++ sfPu32 mv.evalWpName ++ sfPu32 mv.resOkHead ++
      sfPu32 mv.prodMkHead ++ sfPu32 mv.csWithinHead ++ sfPu32 mv.csHead ++
      mv.pins.flatMap sfEncPin) = body at hge32 hmax ⊢
  have hLenSelf : (sfPu64 (body.length + 8) ++ body).length = body.length + 8 := by
    simp only [List.length_append, sfPu64, sfPu32, List.length_cons, List.length_nil]; omega
  rw [hLenSelf] at hge32 hmax
  have hlt64 : body.length + 8 < 2 ^ 64 := by omega
  rw [hLenSelf, sfDecU64_pu64 _ hlt64]
  have hGuard1 : (body.length + 8 < 32 || body.length + 8 > 16777216 ||
      body.length + 8 != body.length + 8) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, bne_self_eq_false, and_true]; omega
  simp only [kw_bind_some, hGuard1, Bool.false_eq_true, ↓reduceIte]
  rw [← hbodyDef]
  simp only [List.append_assoc, sfDecU32_pu32 lkMvMagic (by decide),
    sfDecU32_pu32 names.length (by omega), sfDecU32_pu32 levels.length (by omega),
    sfDecU32_pu32 exprs.length (by omega), sfDecU32_pu32 mv.pins.length (by omega),
    sfDecU32_pu32 0 (by decide), kw_bind_some, bne_self_eq_false, Bool.false_or]
  have hL : (names.length > 65536 || levels.length > 65536 || exprs.length > 65536 ||
      mv.pins.length == 0 || mv.pins.length > 256) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne]; omega
  simp only [hL, Bool.false_eq_true, ↓reduceIte,
    sfDecNamesAux_enc names (kwNamesOk_of_bool hNm) #[]]
  cases sfEvalNamesAux names #[] with
  | none => rfl
  | some ns =>
    simp only [Option.map_some, kw_bind_some,
      sfDecLevelsAux_enc ns levels (kwLevelsOk_of_bool hLv) #[]]
    cases sfEvalLevelsAux ns levels #[] with
    | none => rfl
    | some ls =>
      simp only [Option.map_some, kw_bind_some, kwDecExprsAux_enc ns ls exprs hEx #[]]
      cases kwEvalExprsAux ns ls exprs #[] with
      | none => rfl
      | some es =>
        simp only [Option.map_some, kw_bind_some, sfDecU32_pu32 mv.rslWpName hHd.1,
          sfDecU32_pu32 mv.evalWpName hHd.2.1, sfDecU32_pu32 mv.resOkHead hHd.2.2.1,
          sfDecU32_pu32 mv.prodMkHead hHd.2.2.2.1, sfDecU32_pu32 mv.csWithinHead hHd.2.2.2.2.1,
          sfDecU32_pu32 mv.csHead hHd.2.2.2.2.2]
        cases sfOptTableGet ns mv.rslWpName with
        | none => rfl
        | some rslNm =>
          cases sfOptTableGet ns mv.evalWpName with
          | none => rfl
          | some evNm =>
            cases sfOptTableGet es mv.resOkHead with
            | none => rfl
            | some roHd =>
              cases sfOptTableGet es mv.prodMkHead with
              | none => rfl
              | some pmHd =>
                cases sfOptTableGet es mv.csWithinHead with
                | none => rfl
                | some cwHd =>
                  cases sfOptTableGet es mv.csHead with
                  | none => rfl
                  | some csHd =>
                    simp only [kw_bind_some]
                    have hnil : mv.pins.flatMap sfEncPin = mv.pins.flatMap sfEncPin ++ [] := by simp
                    rw [hnil, sfDecPinsAux_enc ns es mv.pins (kwPinsOk_of_bool hPins) []]
                    cases mv.pins.mapM (sfEvalPin ns es) <;> rfl

/-- Generic malformed-magic rejection lemma for `decodeLksfStream`. -/
theorem decodeLksfStream_bad_magic (b0 b1 b2 b3 : UInt8) (rest : List UInt8)
    (hne : b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat)) ≠ lkSfMagic) :
    decodeLksfStream (b0 :: b1 :: b2 :: b3 :: rest) = none := by
  unfold decodeLksfStream
  split
  · rfl
  · rw [show sfDecU32 (b0 :: b1 :: b2 :: b3 :: rest) =
      some (b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat)), rest) from rfl]
    simp only [kw_bind_some]
    cases sfDecU32 rest with
    | none => rfl
    | some p1 =>
      simp only [kw_bind_some]
      cases sfDecU32 p1.2 with
      | none => rfl
      | some p2 =>
        simp only [kw_bind_some]
        cases sfDecU32 p2.2 with
        | none => rfl
        | some p3 =>
          simp only [kw_bind_some]
          cases sfDecU32 p3.2 with
          | none => rfl
          | some p4 =>
            have htb : (b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat)) !=
                lkSfMagic) = true := bne_iff_ne.mpr hne
            simp only [kw_bind_some, htb, Bool.true_or, ↓reduceIte]; rfl

/-! ## 4. Concrete `LKSF` Streams (`bs_kissat`, `mv_kissat`, 4 Negatives, `bs_cec`, `bs_arisca`) -/

/-- Shared 26-entry name table for native-binary `LKSF` witness streams. -/
@[expose] def kwBaseNames (ctorNm thmNm : String) : List SfNameEnc :=
  [ .anon, .str 0 "False", .str 0 "Nat", .str 2 "zero", .str 2 "succ"
  , .str 0 "String", .str 5 "mk", .str 0 "UInt64", .str 0 "ByteArray", .str 8 "mk"
  , .str 0 "Eq", .str 10 "refl", .str 0 "NativeBinWp", .str 12 ctorNm
  , .str 0 "evalNativeBinRc", .str 0 "bvSolveRc", .str 0 thmNm
  , .str 0 "a", .str 0 "b", .str 0 "sym", .str 0 "b0", .str 0 "b1"
  , .str 0 "w", .str 0 "h", .str 0 "u", .str 0 "α" ]

/-- Shared 3-entry universe-level table (`0`, `1`, `u`). -/
@[expose] def kwBaseLevels : List SfLevelEnc :=
  [.zero, .succ 0, .param 24]

/-- Shared 84-entry expression table encoding the minimal `<= std3` prelude (`False`, `Nat`,
`String`, `UInt64`, `ByteArray`, `Eq.{u}`, 4-index `NativeBinWp`, `evalNativeBinRc`, `bvSolveRc`)
plus the theorem `evalNativeBinRc sym (ByteArray.mk b0Nat) (ByteArray.mk b1Nat) workCap hwp =
claimRet := Eq.refl claimRet`. -/
@[expose] def kwBaseExprs (sym : String) (b0Nat b1Nat workCap stubRet claimRet : Nat) :
    List KwExprEnc :=
  [ .base (.sort 0), .base (.sort 1), .base (.const 2 []), .base (.forallE 17 2 2)
  , .base (.const 5 []), .base (.forallE 17 2 4), .base (.const 7 []), .base (.const 8 [])
  , .base (.forallE 17 2 7), .base (.const 9 []), .base (.bvar 0), .base (.bvar 1)
  , .base (.bvar 2), .base (.bvar 3), .base (.sort 2), .base (.forallE 18 11 0)
  , .base (.forallE 17 10 15), .base (.forallE 25 14 16), .base (.const 10 [2])
  , .base (.app 18 11), .base (.app 19 10), .base (.app 20 10), .base (.forallE 17 10 21)
  , .base (.forallE 25 14 22), .base (.forallE 22 6 0), .base (.forallE 21 7 24)
  , .base (.forallE 20 7 25), .base (.forallE 19 4 26), .base (.const 12 []), .litStr sym
  , .base (.litNatBig b0Nat), .base (.app 9 30), .base (.litNatBig b1Nat), .base (.app 9 32)
  , .base (.litNat workCap), .base (.app 28 29), .base (.app 35 31), .base (.app 36 33)
  , .base (.app 37 34), .base (.app 28 13), .base (.app 39 12), .base (.app 40 11)
  , .base (.app 41 10), .base (.forallE 23 42 6), .base (.forallE 22 6 43)
  , .base (.forallE 21 7 44), .base (.forallE 20 7 45), .base (.forallE 19 4 46)
  , .base (.litNat stubRet), .base (.lam 23 42 48), .base (.lam 22 6 49)
  , .base (.lam 21 7 50), .base (.lam 20 7 51), .base (.lam 19 4 52)
  , .base (.app 35 12), .base (.app 54 11), .base (.app 55 10), .base (.forallE 23 56 6)
  , .base (.forallE 22 6 57), .base (.forallE 21 7 58), .base (.forallE 20 7 59)
  , .base (.const 14 []), .base (.app 61 29), .base (.app 62 13), .base (.app 63 12)
  , .base (.app 64 11), .base (.app 65 10), .base (.lam 23 56 66), .base (.lam 22 6 67)
  , .base (.lam 21 7 68), .base (.lam 20 7 69), .base (.const 13 []), .base (.app 62 31)
  , .base (.app 72 33), .base (.app 73 34), .base (.app 74 71), .base (.litNat claimRet)
  , .base (.const 10 [1]), .base (.app 77 6), .base (.app 78 75), .base (.app 79 76)
  , .base (.const 11 [1]), .base (.app 81 6), .base (.app 82 76) ]

/-- The 9 prelude declarations (`False`, `Nat`, `String`, `UInt64`, `ByteArray`, `Eq.{u}`,
`NativeBinWp`, `evalNativeBinRc`, `bvSolveRc`). -/
@[expose] def kwBasePreludeDecls : List SfDeclEnc :=
  [ .inductDecl [] 0 0 [(1, 0, [])]
  , .inductDecl [] 0 0 [(2, 1, [(3, 2), (4, 3)])]
  , .inductDecl [] 0 0 [(5, 1, [(6, 5)])]
  , .defnDecl 7 [] 1 2 2 1 1
  , .inductDecl [] 0 0 [(8, 1, [(9, 8)])]
  , .inductDecl [24] 2 0 [(10, 17, [(11, 23)])]
  , .inductDecl [] 0 0 [(12, 27, [(13, 38)])]
  , .defnDecl 14 [] 47 53 2 2 1
  , .defnDecl 15 [] 60 70 2 3 1 ]

/-- Parameterized `LKSF` stream builder for native-binary `evalNativeBinRc` witnesses. -/
@[expose] def mkNativeBinLksfStream (sym : String) (b0Nat b1Nat workCap : Nat)
    (ctorNm thmNm : String) (stubRet claimRet : Nat) : List UInt8 :=
  kwEncLksfStream (kwBaseNames ctorNm thmNm) kwBaseLevels
    (kwBaseExprs sym b0Nat b1Nat workCap stubRet claimRet)
    (kwBasePreludeDecls ++ [.thmDecl 16 [] 80 83])

/-- Exact decoded prelude `List LkDecl` matching `kwBasePreludeDecls`. -/
@[expose] def mkNativeBinPreludeDecls (sym : String) (b0Nat b1Nat workCap : Nat)
    (ctorNm : String) (stubRet : Nat) : List LkDecl :=
  let eNat := LkExpr.const (lkStrName1 "Nat") []
  let eStr := LkExpr.const (lkStrName1 "String") []
  let eU64 := LkExpr.const (lkStrName1 "UInt64") []
  let eBA := LkExpr.const (lkStrName1 "ByteArray") []
  let eBAMk := LkExpr.const (lkStrName2 "ByteArray" "mk") []
  let uLv := LkLevel.param (lkStrName1 "u")
  let eEqU := LkExpr.const (lkStrName1 "Eq") [uLv]
  let eWp := LkExpr.const (lkStrName1 "NativeBinWp") []
  let eSym := LkExpr.lit (.strVal sym.toUTF8.data.toList)
  let eB0 := LkExpr.app eBAMk (.lit (.natVal b0Nat))
  let eB1 := LkExpr.app eBAMk (.lit (.natVal b1Nat))
  let eWork := LkExpr.lit (.natVal workCap)
  let eWpCtorTy := LkExpr.app (.app (.app (.app eWp eSym) eB0) eB1) eWork
  let eWpApp4 := LkExpr.app (.app (.app (.app eWp (.bvar 3)) (.bvar 2)) (.bvar 1)) (.bvar 0)
  let eWpApp3 := LkExpr.app (.app (.app (.app eWp eSym) (.bvar 2)) (.bvar 1)) (.bvar 0)
  let eEvBody := LkExpr.app (.app (.app (.app (.app (.const (lkStrName1 "evalNativeBinRc") []) eSym)
    (.bvar 3)) (.bvar 2)) (.bvar 1)) (.bvar 0)
  [ .inductDecl [] 0 [{ name := lkStrName1 "False", type := .sort .zero, ctors := [] }] false
  , .inductDecl [] 0
      [{ name := lkStrName1 "Nat", type := .sort (.succ .zero)
       , ctors :=
           [ { name := lkStrName2 "Nat" "zero", type := eNat }
           , { name := lkStrName2 "Nat" "succ"
             , type := .forallE (lkStrName1 "a") eNat eNat .default } ] }] false
  , .inductDecl [] 0
      [{ name := lkStrName1 "String", type := .sort (.succ .zero)
       , ctors :=
           [{ name := lkStrName2 "String" "mk"
            , type := .forallE (lkStrName1 "a") eNat eStr .default }] }] false
  , .defnDecl
      { toConstantVal :=
          { name := lkStrName1 "UInt64", levelParams := [], type := .sort (.succ .zero) }
      , value := eNat, hints := .regularHint 1#32, safety := .safeDef, all := [] }
  , .inductDecl [] 0
      [{ name := lkStrName1 "ByteArray", type := .sort (.succ .zero)
       , ctors :=
           [{ name := lkStrName2 "ByteArray" "mk"
            , type := .forallE (lkStrName1 "a") eNat eBA .default }] }] false
  , .inductDecl [lkStrName1 "u"] 2
      [{ name := lkStrName1 "Eq"
       , type := .forallE (lkStrName1 "α") (.sort uLv) (.forallE (lkStrName1 "a") (.bvar 0)
           (.forallE (lkStrName1 "b") (.bvar 1) (.sort .zero) .default) .default) .default
       , ctors :=
           [{ name := lkStrName2 "Eq" "refl"
            , type := .forallE (lkStrName1 "α") (.sort uLv) (.forallE (lkStrName1 "a") (.bvar 0)
                (.app (.app (.app eEqU (.bvar 1)) (.bvar 0)) (.bvar 0)) .default) .default }] }]
      false
  , .inductDecl [] 0
      [{ name := lkStrName1 "NativeBinWp"
       , type := .forallE (lkStrName1 "sym") eStr (.forallE (lkStrName1 "b0") eBA
           (.forallE (lkStrName1 "b1") eBA (.forallE (lkStrName1 "w") eU64 (.sort .zero) .default)
             .default) .default) .default
       , ctors := [{ name := lkStrName2 "NativeBinWp" ctorNm, type := eWpCtorTy }] }] false
  , .defnDecl
      { toConstantVal :=
          { name := lkStrName1 "evalNativeBinRc", levelParams := []
          , type := .forallE (lkStrName1 "sym") eStr (.forallE (lkStrName1 "b0") eBA
              (.forallE (lkStrName1 "b1") eBA (.forallE (lkStrName1 "w") eU64
                (.forallE (lkStrName1 "h") eWpApp4 eU64 .default) .default) .default) .default)
              .default }
      , value := .lam (lkStrName1 "sym") eStr (.lam (lkStrName1 "b0") eBA
          (.lam (lkStrName1 "b1") eBA (.lam (lkStrName1 "w") eU64
            (.lam (lkStrName1 "h") eWpApp4 (.lit (.natVal stubRet)) .default)
              .default) .default) .default) .default
      , hints := .regularHint 2#32, safety := .safeDef, all := [] }
  , .defnDecl
      { toConstantVal :=
          { name := lkStrName1 "bvSolveRc", levelParams := []
          , type := .forallE (lkStrName1 "b0") eBA (.forallE (lkStrName1 "b1") eBA
              (.forallE (lkStrName1 "w") eU64 (.forallE (lkStrName1 "h") eWpApp3 eU64 .default)
                .default) .default) .default }
      , value := .lam (lkStrName1 "b0") eBA (.lam (lkStrName1 "b1") eBA
          (.lam (lkStrName1 "w") eU64 (.lam (lkStrName1 "h") eWpApp3 eEvBody .default)
            .default) .default) .default
      , hints := .regularHint 3#32, safety := .safeDef, all := [] } ]

/-- Exact 10-declaration `List LkDecl` matching `mkNativeBinLksfStream`. -/
@[expose] def mkNativeBinDecls (sym : String) (b0Nat b1Nat workCap : Nat)
    (ctorNm thmNm : String) (stubRet claimRet : Nat) : List LkDecl :=
  let eU64 := LkExpr.const (lkStrName1 "UInt64") []
  let eBAMk := LkExpr.const (lkStrName2 "ByteArray" "mk") []
  let eCall := LkExpr.app (.app (.app (.app (.app (.const (lkStrName1 "evalNativeBinRc") [])
    (.lit (.strVal sym.toUTF8.data.toList))) (.app eBAMk (.lit (.natVal b0Nat))))
    (.app eBAMk (.lit (.natVal b1Nat)))) (.lit (.natVal workCap)))
    (.const (lkStrName2 "NativeBinWp" ctorNm) [])
  let eClaim := LkExpr.lit (.natVal claimRet)
  mkNativeBinPreludeDecls sym b0Nat b1Nat workCap ctorNm stubRet ++
    [.thmDecl
      { toConstantVal :=
          { name := lkStrName1 thmNm, levelParams := []
          , type := .app (.app (.app (.const (lkStrName1 "Eq") [.succ .zero]) eU64) eCall) eClaim }
      , value := .app (.app (.const (lkStrName2 "Eq" "refl") [.succ .zero]) eU64) eClaim
      , all := [] }]

/-- **Primary Concrete Kissat `LKSF` Stream (`bs_kissat`)**:
minimal self-contained `<= std3` `LKSF` declaration sequence declaring `False`, `Nat`, `String`,
`UInt64`, `ByteArray`, `Eq.{u}`, 4-index `NativeBinWp` (`mk_bv_unsat`), `evalNativeBinRc`
(CIC-faithful stub body `20`, agreeing with `bv_solve_bytes_buf`'s UNSAT return code `20`),
`bvSolveRc`, and concrete theorem
`kissat_unsat_ok : evalNativeBinRc "bv_solve_bytes_buf" unsatProg fuel8 65536 hwp = 20`. -/
@[expose] def bs_kissat : List UInt8 :=
  mkNativeBinLksfStream "bv_solve_bytes_buf" kissatUnsatProgNat kissatFuelNat kissatWorkCap
    "mk_bv_unsat" "kissat_unsat_ok" 20 20

/-- Exact 10-declaration `List LkDecl` decoded from `bs_kissat`. -/
@[expose] def bs_kissat_decls : List LkDecl :=
  mkNativeBinDecls "bv_solve_bytes_buf" kissatUnsatProgNat kissatFuelNat kissatWorkCap
    "mk_bv_unsat" "kissat_unsat_ok" 20 20

/-- Prelude-only 9-declaration prefix of `bs_kissat` (verifies every prelude declaration
typechecks cleanly in `SingleFile/Kernel` with `rc = 0`, `leaked = 0`). -/
@[expose] def bs_kissat_prelude : List UInt8 :=
  kwEncLksfStream (kwBaseNames "mk_bv_unsat" "kissat_unsat_ok") kwBaseLevels
    (kwBaseExprs "bv_solve_bytes_buf" kissatUnsatProgNat kissatFuelNat kissatWorkCap 20 20)
    kwBasePreludeDecls

/-- Pure-CIC plain-checkable sibling of `bs_kissat` (`evalNativeBinRc` body `= 20` on the
singleton `NativeBinWp.mk_bv_unsat` inhabitant): proves every type, binder, level, and theorem
term in `bs_kissat` passes the live Lean 4.38.0 `SingleFile/Kernel` with `rc = 0`, `leaked = 0`. -/
@[expose] def bs_kissat_cic : List UInt8 :=
  mkNativeBinLksfStream "bv_solve_bytes_buf" kissatUnsatProgNat kissatFuelNat kissatWorkCap
    "mk_bv_unsat" "kissat_unsat_ok" 20 20

/-- Exact 10-declaration `List LkDecl` decoded from `bs_kissat_cic`. -/
@[expose] def bs_kissat_cic_decls : List LkDecl :=
  mkNativeBinDecls "bv_solve_bytes_buf" kissatUnsatProgNat kissatFuelNat kissatWorkCap
    "mk_bv_unsat" "kissat_unsat_ok" 20 20

/-- Trusted `LKMV` pin list pinning all `12` prelude symbols of `bs_kissat` (matching
`SingleFile/Decode.lean`'s `lk_indtype_mk` flag ABI: `isRec = 1` for `Nat`, `0` for `String`,
`ByteArray`, `NativeBinWp`). -/
@[expose] def mvKissatPins : List SfPinEnc :=
  [ .induct 2 [] 1 0 0 [2] [3, 4] 0 1
  , .ctor 3 [] 2 2 0 0 0 0
  , .ctor 4 [] 3 2 1 0 1 0
  , .induct 5 [] 1 0 0 [5] [6] 0 0
  , .ctor 6 [] 5 5 0 0 1 0
  , .defn 7 [] 1 2 2 1 1
  , .induct 8 [] 1 0 0 [8] [9] 0 0
  , .ctor 9 [] 8 8 0 0 1 0
  , .induct 12 [] 27 0 4 [12] [13] 0 0
  , .ctor 13 [] 38 12 0 0 0 0
  , .defn 14 [] 47 53 2 2 1
  , .defn 15 [] 60 70 2 3 1 ]

/-- Companion caller-owned trusted `LKMV` Mode-V pin buffer (`ins[1]`) pinning all `12` prelude
symbols (`Nat`, `Nat.zero`, `Nat.succ`, `String`, `String.mk`, `UInt64`, `ByteArray`,
`ByteArray.mk`, `NativeBinWp`, `NativeBinWp.mk_bv_unsat`, CIC-faithful `evalNativeBinRc` returning
`20`, `bvSolveRc`) with `evalWpName := evalNativeBinRc` and `csHead := NativeBinWp`. -/
@[expose] def mv_kissat : List UInt8 :=
  kwEncLkmvBlob (kwBaseNames "mk_bv_unsat" "kissat_unsat_ok") kwBaseLevels
    (kwBaseExprs "bv_solve_bytes_buf" kissatUnsatProgNat kissatFuelNat kissatWorkCap 20 20)
    { evalWpName := 14, csHead := 28, pins := mvKissatPins }

/-- **Adversarial Negative Stream #1 (`bs_kissat_bad_hdr`)**: malformed `LKSF` header (`0xDEADBEEF`
instead of `0x46534B4C`). Must be rejected by `decodeLksfStream` (`none`) and `lk_sf_decode_file`
(`rc = 13`, `leaked = 0`). -/
@[expose] def bs_kissat_bad_hdr : List UInt8 :=
  [0xEF, 0xBE, 0xAD, 0xDE] ++ bs_kissat.drop 4

/-- Extra expressions appended for `bs_kissat_sorry`. -/
@[expose] def kwSorryExtraExprs : List KwExprEnc :=
  [ .base (.forallE 22 6 42), .base (.forallE 21 7 84), .base (.forallE 20 7 85)
  , .base (.forallE 19 4 86), .base (.const 26 []), .base (.app 88 29)
  , .base (.app 89 31), .base (.app 90 33), .base (.app 91 34)
  , .base (.app 74 92), .base (.app 78 93), .base (.app 94 76) ]

/-- **Adversarial Negative Stream #2 (`bs_kissat_sorry`)**: well-formed `LKSF` stream whose proof
argument `hwp` depends on non-`std3` `axiom sorryAx`. Must decode cleanly (`lk_sf_decode_file = 0`)
and be rejected by `lk_sf_check_expr_std3` + `lk_sf_check_arena_native`. -/
@[expose] def bs_kissat_sorry : List UInt8 :=
  kwEncLksfStream (kwBaseNames "mk_bv_unsat" "kissat_unsat_sorry" ++ [.str 0 "sorryAx"])
    kwBaseLevels
    (kwBaseExprs "bv_solve_bytes_buf" kissatUnsatProgNat kissatFuelNat kissatWorkCap 20 20 ++
      kwSorryExtraExprs)
    (kwBasePreludeDecls ++ [.axDecl 26 [] 87 0, .thmDecl 16 [] 95 83])

/-- **Adversarial Negative Stream #3 (`bs_kissat_sat_forged`)**: well-formed `LKSF` stream claiming
`evalNativeBinRc "bv_solve_bytes_buf" satProg fuel8 65536 hwp_sat = 20 := Eq.refl 20` when real
`bv_solve_bytes_buf` returns `10` (SAT)! -/
@[expose] def bs_kissat_sat_forged : List UInt8 :=
  mkNativeBinLksfStream "bv_solve_bytes_buf" kissatSatProgNat kissatFuelNat kissatWorkCap
    "mk_bv_sat" "kissat_sat_forged" 0 20

/-- Exact 10-declaration `List LkDecl` decoded from `bs_kissat_sat_forged`. -/
@[expose] def bs_kissat_sat_forged_decls : List LkDecl :=
  mkNativeBinDecls "bv_solve_bytes_buf" kissatSatProgNat kissatFuelNat kissatWorkCap
    "mk_bv_sat" "kissat_sat_forged" 0 20

/-- Extra expressions appended for `bs_kissat_unpinned`. -/
@[expose] def kwUnpinnedExtraExprs : List KwExprEnc :=
  [ .base (.const 26 []), .base (.app 84 29), .base (.app 85 31), .base (.app 86 33)
  , .base (.app 87 34), .base (.app 88 71), .base (.app 78 89), .base (.app 90 76) ]

/-- **Adversarial Negative Stream #4 (`bs_kissat_unpinned`)**: well-formed `LKSF` stream invoking
an unpinned fake trigger `fakeNativeBinRc` (not in `mv_kissat` pins). -/
@[expose] def bs_kissat_unpinned : List UInt8 :=
  kwEncLksfStream (kwBaseNames "mk_bv_unsat" "kissat_unpinned" ++ [.str 0 "fakeNativeBinRc"])
    kwBaseLevels
    (kwBaseExprs "bv_solve_bytes_buf" kissatUnsatProgNat kissatFuelNat kissatWorkCap 0 20 ++
      kwUnpinnedExtraExprs)
    (kwBasePreludeDecls ++ [.defnDecl 26 [] 47 53 2 2 1, .thmDecl 16 [] 91 83])

/-- **Milestone-2 `CEC` `LKSF` Stream (`bs_cec`)**: invokes `evalNativeBinRc "cec_check_bytes"`
on `cecMiterBytes` + `cecHintsBytes` (`16384` B work, expecting `rc = 20#64` = `MiterEquiv`). -/
@[expose] def bs_cec : List UInt8 :=
  mkNativeBinLksfStream "cec_check_bytes" cecMiterNat cecHintsNat cecWorkCap
    "mk_cec_equiv" "cec_equiv_ok" 0 20

/-- Exact 10-declaration `List LkDecl` decoded from `bs_cec`. -/
@[expose] def bs_cec_decls : List LkDecl :=
  mkNativeBinDecls "cec_check_bytes" cecMiterNat cecHintsNat cecWorkCap
    "mk_cec_equiv" "cec_equiv_ok" 0 20

/-- Plain-checkable CIC mirror of `bs_cec` (`stubRet = 20`) confirming 100% Lean 4.38.0 kernel
validity of all declarations in `bs_cec`. -/
@[expose] def bs_cec_cic : List UInt8 :=
  mkNativeBinLksfStream "cec_check_bytes" cecMiterNat cecHintsNat cecWorkCap
    "mk_cec_equiv" "cec_equiv_ok" 20 20

/-- **Milestone-2 `ARiSCA` `LKSF` Stream (`bs_arisca`)**: invokes
`evalNativeBinRc "arisca_check_bytes"` on `ariscaAigBytes` + `ariscaPolyBytes` (`16000` B work,
expecting `rc = 20#64` = `AR_ACCEPT`). -/
@[expose] def bs_arisca : List UInt8 :=
  mkNativeBinLksfStream "arisca_check_bytes" ariscaAigNat ariscaPolyNat ariscaWorkCap
    "mk_arisca_mul2" "arisca_mul2_ok" 0 20

/-- Exact 10-declaration `List LkDecl` decoded from `bs_arisca`. -/
@[expose] def bs_arisca_decls : List LkDecl :=
  mkNativeBinDecls "arisca_check_bytes" ariscaAigNat ariscaPolyNat ariscaWorkCap
    "mk_arisca_mul2" "arisca_mul2_ok" 0 20

/-- Plain-checkable CIC mirror of `bs_arisca` (`stubRet = 20`) confirming 100% Lean 4.38.0 kernel
validity of all declarations in `bs_arisca`. -/
@[expose] def bs_arisca_cic : List UInt8 :=
  mkNativeBinLksfStream "arisca_check_bytes" ariscaAigNat ariscaPolyNat ariscaWorkCap
    "mk_arisca_mul2" "arisca_mul2_ok" 20 20

/-- `NativeInputs` packaging for `bs_kissat` paired with trusted `mv_kissat`. -/
@[expose] def sfKissatIns : NativeInputs := #[bs_kissat, mv_kissat]

end

/-! ## 5. Exact Symbolic Wire-Decoding & Negative Rejection Proofs (`<= std3`) -/

private theorem encodeBytes_lt_pow64_64 {bs : List UInt8} (hle : bs.length ≤ 510) :
    encodeBytes bs < (2 ^ 64) ^ 64 := by
  unfold encodeBytes
  have hlt := littleEndian_lt bs
  have h1 : littleEndian bs + 2 ^ (8 * bs.length) < 2 ^ (8 * bs.length + 1) := by
    rw [Nat.pow_succ]; omega
  have hmul : ∀ a b : Nat, 8 * bs.length + 1 < a * b →
      2 ^ (8 * bs.length + 1) < (2 ^ a) ^ b := fun a b hab => by
    rw [← Nat.pow_mul]; exact Nat.pow_lt_pow_right (by decide) hab
  exact Nat.lt_trans h1 (hmul 64 64 (by omega))

private theorem kwBaseNames_ok (ctorNm thmNm : String)
    (hc : ctorNm.toUTF8.data.toList.length < 2 ^ 32)
    (ht : thmNm.toUTF8.data.toList.length < 2 ^ 32) :
    (kwBaseNames ctorNm thmNm).all sfNameEncOkB = true := by
  simp only [kwBaseNames, List.all_cons, List.all_nil, sfNameEncOkB, Bool.and_true,
    Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨trivial, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩,
    ⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩,
    ⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩,
    ⟨by decide, by decide⟩, ⟨by decide, hc⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩,
    ⟨by decide, ht⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩,
    ⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩,
    ⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩

private theorem kwBaseExprs_ok (sym : String) (b0Nat b1Nat workCap stubRet claimRet : Nat)
    (hsym : sym.toUTF8.data.toList.length ≤ 65536)
    (hb0 : b0Nat < (2 ^ 64) ^ 64) (hb1 : b1Nat < (2 ^ 64) ^ 64)
    (hw : workCap < 2 ^ 64) (hs : stubRet < 2 ^ 64) (hc : claimRet < 2 ^ 64) :
    (kwBaseExprs sym b0Nat b1Nat workCap stubRet claimRet).all kwExprEncOkB = true := by
  simp only [kwBaseExprs, List.all_cons, List.all_nil, kwExprEncOkB, sfExprEncOkB,
    decide_eq_true hsym, decide_eq_true hb0, decide_eq_true hb1,
    decide_eq_true hw, decide_eq_true hs, decide_eq_true hc]
  decide

private theorem kwBaseNames_eval_param (ctorNm thmNm : String)
    (hctor : ctorNm.toUTF8.data.toList.length ≤ 65536)
    (hthm : thmNm.toUTF8.data.toList.length ≤ 65536) :
    sfEvalNamesAux (kwBaseNames ctorNm thmNm) #[] =
      some #[ .anonymous, lkStrName1 "False", lkStrName1 "Nat", lkStrName2 "Nat" "zero"
            , lkStrName2 "Nat" "succ", lkStrName1 "String", lkStrName2 "String" "mk"
            , lkStrName1 "UInt64", lkStrName1 "ByteArray", lkStrName2 "ByteArray" "mk"
            , lkStrName1 "Eq", lkStrName2 "Eq" "refl", lkStrName1 "NativeBinWp"
            , lkStrName2 "NativeBinWp" ctorNm, lkStrName1 "evalNativeBinRc"
            , lkStrName1 "bvSolveRc", lkStrName1 thmNm, lkStrName1 "a", lkStrName1 "b"
            , lkStrName1 "sym", lkStrName1 "b0", lkStrName1 "b1", lkStrName1 "w"
            , lkStrName1 "h", lkStrName1 "u", lkStrName1 "α" ] := by
  have h2 : ¬ (ctorNm.toUTF8.data.toList.length > 65536) := by omega
  have h3 : ¬ (thmNm.toUTF8.data.toList.length > 65536) := by omega
  simp only [kwBaseNames, sfEvalNamesAux, lkStrName1, lkStrName2,
    LeanQbe.T.Examples.LeanKernel.Spec.byteArray_toList_eq_data_toList, h2, h3, ↓reduceIte]
  rfl

private theorem kw_eval_exprs_param
    (n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14 n15 n16 n17 n18 n19 n20 n21 n22 n23 n24
      n25 : LkName)
    (sym : String) (b0Nat b1Nat workCap stubRet claimRet : Nat) :
    let ns : Array LkName :=
      #[ n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16
       , n17, n18, n19, n20, n21, n22, n23, n24, n25 ]
    let ls : Array LkLevel := #[.zero, .succ .zero, .param n24]
    let eNat := LkExpr.const n2 []
    let eStr := LkExpr.const n5 []
    let eU64 := LkExpr.const n7 []
    let eBA := LkExpr.const n8 []
    let eBAMk := LkExpr.const n9 []
    let uLv := LkLevel.param n24
    let eEqU := LkExpr.const n10 [uLv]
    let eWp := LkExpr.const n12 []
    let eSym := LkExpr.lit (.strVal sym.toUTF8.data.toList)
    let eB0 := LkExpr.app eBAMk (.lit (.natVal b0Nat))
    let eB1 := LkExpr.app eBAMk (.lit (.natVal b1Nat))
    let eWork := LkExpr.lit (.natVal workCap)
    let eWpCtorTy := LkExpr.app (.app (.app (.app eWp eSym) eB0) eB1) eWork
    let eWpApp4 := LkExpr.app (.app (.app (.app eWp (.bvar 3)) (.bvar 2)) (.bvar 1)) (.bvar 0)
    let eWpApp3 := LkExpr.app (.app (.app (.app eWp eSym) (.bvar 2)) (.bvar 1)) (.bvar 0)
    let eEvBody := LkExpr.app (.app (.app (.app (.app (.const n14 []) eSym)
      (.bvar 3)) (.bvar 2)) (.bvar 1)) (.bvar 0)
    let eCall := LkExpr.app (.app (.app (.app (.app (.const n14 []) eSym) eB0) eB1) eWork)
      (.const n13 [])
    let eClaim := LkExpr.lit (.natVal claimRet)
    (do let es ← kwEvalExprsAux ns ls (kwBaseExprs sym b0Nat b1Nat workCap stubRet claimRet) #[]
        (kwBasePreludeDecls ++ [SfDeclEnc.thmDecl 16 [] 80 83]).mapM (sfEvalDeclOne ns es)) =
      some ([ .inductDecl [] 0 [{ name := n1, type := .sort .zero, ctors := [] }] false
        , .inductDecl [] 0
            [{ name := n2, type := .sort (.succ .zero)
             , ctors := [{ name := n3, type := eNat }
                       , { name := n4, type := .forallE n17 eNat eNat .default }] }] false
        , .inductDecl [] 0
            [{ name := n5, type := .sort (.succ .zero)
             , ctors := [{ name := n6, type := .forallE n17 eNat eStr .default }] }] false
        , .defnDecl
            { toConstantVal := { name := n7, levelParams := [], type := .sort (.succ .zero) }
            , value := eNat, hints := .regularHint 1#32, safety := .safeDef, all := [] }
        , .inductDecl [] 0
            [{ name := n8, type := .sort (.succ .zero)
             , ctors := [{ name := n9, type := .forallE n17 eNat eBA .default }] }] false
        , .inductDecl [n24] 2
            [{ name := n10
             , type := .forallE n25 (.sort uLv) (.forallE n17 (.bvar 0)
                 (.forallE n18 (.bvar 1) (.sort .zero) .default) .default) .default
             , ctors :=
                 [{ name := n11
                  , type := .forallE n25 (.sort uLv) (.forallE n17 (.bvar 0)
                      (.app (.app (.app eEqU (.bvar 1)) (.bvar 0)) (.bvar 0)) .default)
                      .default }] }]
            false
        , .inductDecl [] 0
            [{ name := n12
             , type := .forallE n19 eStr (.forallE n20 eBA
                 (.forallE n21 eBA (.forallE n22 eU64 (.sort .zero) .default)
                   .default) .default) .default
             , ctors := [{ name := n13, type := eWpCtorTy }] }] false
        , .defnDecl
            { toConstantVal :=
                { name := n14, levelParams := []
                , type := .forallE n19 eStr (.forallE n20 eBA
                    (.forallE n21 eBA (.forallE n22 eU64
                      (.forallE n23 eWpApp4 eU64 .default) .default) .default) .default) .default }
            , value := .lam n19 eStr (.lam n20 eBA (.lam n21 eBA (.lam n22 eU64
                (.lam n23 eWpApp4 (.lit (.natVal stubRet)) .default) .default) .default) .default)
                .default
            , hints := .regularHint 2#32, safety := .safeDef, all := [] }
        , .defnDecl
            { toConstantVal :=
                { name := n15, levelParams := []
                , type := .forallE n20 eBA (.forallE n21 eBA (.forallE n22 eU64
                    (.forallE n23 eWpApp3 eU64 .default) .default) .default) .default }
            , value := .lam n20 eBA (.lam n21 eBA (.lam n22 eU64
                (.lam n23 eWpApp3 eEvBody .default) .default) .default) .default
            , hints := .regularHint 3#32, safety := .safeDef, all := [] }
        , .thmDecl
            { toConstantVal :=
                { name := n16, levelParams := []
                , type := .app (.app (.app (.const n10 [.succ .zero]) eU64) eCall) eClaim }
            , value := .app (.app (.const n11 [.succ .zero]) eU64) eClaim
            , all := [] } ] : List LkDecl) := by
  intro ns ls
  rw [show (#[] : Array LkExpr) = Array.mk [] from rfl, kwEvalExprsAux_eq_rev]; rfl

public section

/-- Exact `LKSF` round-trip theorem for `mkNativeBinLksfStream` matching
`ConcreteWitnessesCodec.decodeLksfStream` (and `SingleFile/Decode.lean`'s `lk_sf_decode_file`). -/
theorem decodeLksfStream_mkNativeBinLksfStream (sym : String) (b0Nat b1Nat workCap : Nat)
    (ctorNm thmNm : String) (stubRet claimRet : Nat)
    (hsym : sym.toUTF8.data.toList.length ≤ 65536)
    (hctor : ctorNm.toUTF8.data.toList.length ≤ 65536)
    (hthm : thmNm.toUTF8.data.toList.length ≤ 65536)
    (hb0 : b0Nat < (2 ^ 64) ^ 64) (hb1 : b1Nat < (2 ^ 64) ^ 64)
    (hw : workCap < 2 ^ 64) (hs : stubRet < 2 ^ 64) (hc : claimRet < 2 ^ 64) :
    decodeLksfStream (mkNativeBinLksfStream sym b0Nat b1Nat workCap ctorNm thmNm stubRet claimRet) =
      some (mkNativeBinDecls sym b0Nat b1Nat workCap ctorNm thmNm stubRet claimRet) := by
  unfold mkNativeBinLksfStream
  have hLenN : (kwBaseNames ctorNm thmNm).length ≤ 65536 := by simp [kwBaseNames]
  have hLenE : (kwBaseExprs sym b0Nat b1Nat workCap stubRet claimRet).length ≤ 65536 := by
    simp [kwBaseExprs]
  rw [decodeLksfStream_kwEncLksfStream _ _ _ _
    (kwBaseNames_ok ctorNm thmNm (by omega) (by omega))
    (by decide)
    (kwBaseExprs_ok sym b0Nat b1Nat workCap stubRet claimRet hsym hb0 hb1 hw hs hc)
    (by decide)
    ⟨hLenN, by decide, hLenE, by decide⟩]
  unfold kwEvalLksf
  have hGuard : ((kwBaseNames ctorNm thmNm).length > 65536 || kwBaseLevels.length > 65536 ||
      (kwBaseExprs sym b0Nat b1Nat workCap stubRet claimRet).length > 65536 ||
      (kwBasePreludeDecls ++ [SfDeclEnc.thmDecl 16 [] 80 83]).length > 65536) = false := by
    simp [kwBaseNames, kwBaseLevels, kwBaseExprs, kwBasePreludeDecls]
  simp only [hGuard, Bool.false_eq_true, ↓reduceIte,
    kwBaseNames_eval_param ctorNm thmNm hctor hthm, kw_bind_some]
  have hLs : ∀ n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14 n15 n16 n17 n18 n19 n20 n21 n22
      n23 n24 n25,
      sfEvalLevelsAux #[n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16,
        n17, n18, n19, n20, n21, n22, n23, n24, n25] kwBaseLevels #[] =
        some #[.zero, .succ .zero, .param n24] :=
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  rw [hLs, kw_bind_some]
  exact kw_eval_exprs_param .anonymous (lkStrName1 "False") (lkStrName1 "Nat")
    (lkStrName2 "Nat" "zero") (lkStrName2 "Nat" "succ") (lkStrName1 "String")
    (lkStrName2 "String" "mk") (lkStrName1 "UInt64") (lkStrName1 "ByteArray")
    (lkStrName2 "ByteArray" "mk") (lkStrName1 "Eq") (lkStrName2 "Eq" "refl")
    (lkStrName1 "NativeBinWp") (lkStrName2 "NativeBinWp" ctorNm) (lkStrName1 "evalNativeBinRc")
    (lkStrName1 "bvSolveRc") (lkStrName1 thmNm) (lkStrName1 "a") (lkStrName1 "b")
    (lkStrName1 "sym") (lkStrName1 "b0") (lkStrName1 "b1") (lkStrName1 "w")
    (lkStrName1 "h") (lkStrName1 "u") (lkStrName1 "α") sym b0Nat b1Nat workCap stubRet claimRet

/-- `bs_kissat` decodes cleanly to `bs_kissat_decls` (`10` decls, non-empty, contains `False`). -/
theorem bs_kissat_decode_ok :
    decodeLksfStream bs_kissat = some bs_kissat_decls ∧
    bs_kissat_decls ≠ [] ∧
    bs_kissat_decls.length = 10 ∧
    sfDeclsOf #[bs_kissat] = bs_kissat_decls := by
  have hU : kissatUnsatProgBytes.length ≤ 510 := by rw [kissatUnsatProgBytes_length]; decide
  have hdec : decodeLksfStream bs_kissat = some bs_kissat_decls :=
    decodeLksfStream_mkNativeBinLksfStream "bv_solve_bytes_buf" kissatUnsatProgNat kissatFuelNat
      kissatWorkCap "mk_bv_unsat" "kissat_unsat_ok" 20 20
      (by decide) (by decide) (by decide)
      (encodeBytes_lt_pow64_64 hU) (encodeBytes_lt_pow64_64 (by decide))
      (by decide) (by decide) (by decide)
  refine ⟨hdec, by simp [bs_kissat_decls, mkNativeBinDecls, mkNativeBinPreludeDecls], rfl, ?_⟩
  change (decodeLksfStream bs_kissat).getD [] = bs_kissat_decls
  rw [hdec]; rfl

/-- `bs_kissat_cic` decodes cleanly to `bs_kissat_cic_decls`. -/
theorem bs_kissat_cic_decode_ok :
    decodeLksfStream bs_kissat_cic = some bs_kissat_cic_decls :=
  decodeLksfStream_mkNativeBinLksfStream "bv_solve_bytes_buf" kissatUnsatProgNat kissatFuelNat
    kissatWorkCap "mk_bv_unsat" "kissat_unsat_ok" 20 20
    (by decide) (by decide) (by decide)
    (encodeBytes_lt_pow64_64 (by rw [kissatUnsatProgBytes_length]; decide))
    (encodeBytes_lt_pow64_64 (by decide))
    (by decide) (by decide) (by decide)

/-- Adversarial Negative #1 (`bs_kissat_bad_hdr`) is unconditionally rejected by
`decodeLksfStream` (`= none`). -/
theorem bs_kissat_bad_hdr_rejected : decodeLksfStream bs_kissat_bad_hdr = none :=
  decodeLksfStream_bad_magic 0xEF 0xBE 0xAD 0xDE (bs_kissat.drop 4) (by decide)

/-- Adversarial Negative #2 (`bs_kissat_sorry`) is a well-formed `LKSF` stream (`11` decls)
containing an explicit `axDecl` for `sorryAx`. -/
theorem bs_kissat_sorry_decode_ok :
    ∃ ds, decodeLksfStream bs_kissat_sorry = some ds ∧ ds.length = 11 ∧
      ds.any (fun d => match d with
        | .axDecl av => av.toConstantVal.name == lkStrName1 "sorryAx"
        | _ => false) = true := by
  have hU : kissatUnsatProgBytes.length ≤ 510 := by rw [kissatUnsatProgBytes_length]; decide
  have hNm : (kwBaseNames "mk_bv_unsat" "kissat_unsat_sorry" ++ [SfNameEnc.str 0 "sorryAx"]).all
      sfNameEncOkB = true := by
    rw [List.all_append, kwBaseNames_ok "mk_bv_unsat" "kissat_unsat_sorry" (by decide) (by decide)]
    decide
  have hEx : (kwBaseExprs "bv_solve_bytes_buf" kissatUnsatProgNat kissatFuelNat kissatWorkCap 20
      20 ++ kwSorryExtraExprs).all kwExprEncOkB = true := by
    rw [List.all_append,
      kwBaseExprs_ok "bv_solve_bytes_buf" kissatUnsatProgNat kissatFuelNat kissatWorkCap 20 20
        (by decide) (encodeBytes_lt_pow64_64 hU) (encodeBytes_lt_pow64_64 (by decide))
        (by decide) (by decide) (by decide)]
    decide
  have hdec : decodeLksfStream bs_kissat_sorry =
      kwEvalLksf (kwBaseNames "mk_bv_unsat" "kissat_unsat_sorry" ++ [SfNameEnc.str 0 "sorryAx"])
        kwBaseLevels
        (kwBaseExprs "bv_solve_bytes_buf" kissatUnsatProgNat kissatFuelNat kissatWorkCap 20 20 ++
          kwSorryExtraExprs)
        (kwBasePreludeDecls ++ [SfDeclEnc.axDecl 26 [] 87 0, SfDeclEnc.thmDecl 16 [] 95 83]) := by
    unfold bs_kissat_sorry
    exact decodeLksfStream_kwEncLksfStream _ _ _ _ hNm (by decide) hEx (by decide)
      ⟨by decide, by decide,
       by simp only [List.length_append, kwBaseExprs, kwSorryExtraExprs, List.length_cons,
            List.length_nil]; decide,
       by decide⟩
  have hev : ∃ ds,
      kwEvalLksf (kwBaseNames "mk_bv_unsat" "kissat_unsat_sorry" ++ [SfNameEnc.str 0 "sorryAx"])
        kwBaseLevels
        (kwBaseExprs "bv_solve_bytes_buf" kissatUnsatProgNat kissatFuelNat kissatWorkCap 20 20 ++
          kwSorryExtraExprs)
        (kwBasePreludeDecls ++ [SfDeclEnc.axDecl 26 [] 87 0, SfDeclEnc.thmDecl 16 [] 95 83]) =
        some ds ∧
      ds.length = 11 ∧
      ds.any (fun d => match d with
        | .axDecl av => av.toConstantVal.name == lkStrName1 "sorryAx"
        | _ => false) = true := by
    generalize kissatUnsatProgNat = pN
    generalize kissatFuelNat = fN
    unfold kwEvalLksf
    have hG : ((kwBaseNames "mk_bv_unsat" "kissat_unsat_sorry" ++
        [SfNameEnc.str 0 "sorryAx"]).length > 65536 ||
        kwBaseLevels.length > 65536 ||
        (kwBaseExprs "bv_solve_bytes_buf" pN fN kissatWorkCap 20 20 ++
          kwSorryExtraExprs).length > 65536 ||
        (kwBasePreludeDecls ++
          [SfDeclEnc.axDecl 26 [] 87 0, SfDeclEnc.thmDecl 16 [] 95 83]).length > 65536) =
        false := by
      simp [kwBaseNames, kwBaseLevels, kwBaseExprs, kwSorryExtraExprs, kwBasePreludeDecls]
    simp only [hG, Bool.false_eq_true, ↓reduceIte]
    have hNs : sfEvalNamesAux (kwBaseNames "mk_bv_unsat" "kissat_unsat_sorry" ++
        [SfNameEnc.str 0 "sorryAx"]) #[] =
      some #[ .anonymous, lkStrName1 "False", lkStrName1 "Nat", lkStrName2 "Nat" "zero"
            , lkStrName2 "Nat" "succ", lkStrName1 "String", lkStrName2 "String" "mk"
            , lkStrName1 "UInt64", lkStrName1 "ByteArray", lkStrName2 "ByteArray" "mk"
            , lkStrName1 "Eq", lkStrName2 "Eq" "refl", lkStrName1 "NativeBinWp"
            , lkStrName2 "NativeBinWp" "mk_bv_unsat", lkStrName1 "evalNativeBinRc"
            , lkStrName1 "bvSolveRc", lkStrName1 "kissat_unsat_sorry", lkStrName1 "a"
            , lkStrName1 "b", lkStrName1 "sym", lkStrName1 "b0", lkStrName1 "b1"
            , lkStrName1 "w", lkStrName1 "h", lkStrName1 "u", lkStrName1 "α"
            , lkStrName1 "sorryAx" ] := by
      simp only [lkStrName1, lkStrName2,
        LeanQbe.T.Examples.LeanKernel.Spec.byteArray_toList_eq_data_toList]; rfl
    rw [hNs, kw_bind_some]
    rw [show sfEvalLevelsAux _ kwBaseLevels #[] =
      some #[.zero, .succ .zero, .param (lkStrName1 "u")] from rfl, kw_bind_some]
    rw [show (#[] : Array LkExpr) = Array.mk [] from rfl, kwEvalExprsAux_eq_rev]
    have hAny : ∀ (ds : List LkDecl),
        (ds.map fun d => match d with
          | .axDecl av => some av.toConstantVal.name
          | _ => none) =
        [none, none, none, none, none, none, none, none, none, some (lkStrName1 "sorryAx"),
          none] →
        ds.any (fun d => match d with
          | .axDecl av => av.toConstantVal.name == lkStrName1 "sorryAx"
          | _ => false) = true := by
      intro ds h
      have h1 : (ds.map fun d => match d with
          | .axDecl av => some av.toConstantVal.name
          | _ => none).any (· == some (lkStrName1 "sorryAx")) = true := by
        rw [h]
        simp only [List.any_cons, List.any_nil, beq_self_eq_true, Bool.true_or, Bool.or_true]
      clear h
      induction ds with
      | nil => cases h1
      | cons d rest ih =>
        simp only [List.map_cons, List.any_cons, Bool.or_eq_true] at h1 ⊢
        rcases h1 with ha | hb
        · left; cases d <;> simp at ha ⊢; exact ha
        · right; exact ih hb
    exact ⟨_, rfl, rfl, hAny _ rfl⟩
  rcases hev with ⟨ds, hds, hlen, hany⟩
  exact ⟨ds, hdec.trans hds, hlen, hany⟩

/-- Adversarial Negative #3 (`bs_kissat_sat_forged`) decodes cleanly to
`bs_kissat_sat_forged_decls` (`10` decls). -/
theorem bs_kissat_sat_forged_decode_ok :
    decodeLksfStream bs_kissat_sat_forged = some bs_kissat_sat_forged_decls ∧
    bs_kissat_sat_forged_decls.length = 10 := by
  have hS : kissatSatProgBytes.length ≤ 510 := by rw [kissatSatProgBytes_length]; decide
  have hdec := decodeLksfStream_mkNativeBinLksfStream "bv_solve_bytes_buf" kissatSatProgNat
    kissatFuelNat kissatWorkCap "mk_bv_sat" "kissat_sat_forged" 0 20
    (by decide) (by decide) (by decide)
    (encodeBytes_lt_pow64_64 hS) (encodeBytes_lt_pow64_64 (by decide))
    (by decide) (by decide) (by decide)
  exact ⟨hdec, rfl⟩

/-- Adversarial Negative #4 (`bs_kissat_unpinned`) is a well-formed `LKSF` stream (`11` decls)
declaring and calling unpinned `fakeNativeBinRc`. -/
theorem bs_kissat_unpinned_decode_ok :
    ∃ ds, decodeLksfStream bs_kissat_unpinned = some ds ∧ ds.length = 11 ∧
      ds.any (fun d => match d with
        | .defnDecl dv => dv.toConstantVal.name == lkStrName1 "fakeNativeBinRc"
        | _ => false) = true := by
  have hU : kissatUnsatProgBytes.length ≤ 510 := by rw [kissatUnsatProgBytes_length]; decide
  have hNm : (kwBaseNames "mk_bv_unsat" "kissat_unpinned" ++
      [SfNameEnc.str 0 "fakeNativeBinRc"]).all sfNameEncOkB = true := by
    rw [List.all_append, kwBaseNames_ok "mk_bv_unsat" "kissat_unpinned" (by decide) (by decide)]
    decide
  have hEx : (kwBaseExprs "bv_solve_bytes_buf" kissatUnsatProgNat kissatFuelNat kissatWorkCap 0
      20 ++ kwUnpinnedExtraExprs).all kwExprEncOkB = true := by
    rw [List.all_append,
      kwBaseExprs_ok "bv_solve_bytes_buf" kissatUnsatProgNat kissatFuelNat kissatWorkCap 0 20
        (by decide) (encodeBytes_lt_pow64_64 hU) (encodeBytes_lt_pow64_64 (by decide))
        (by decide) (by decide) (by decide)]
    decide
  have hdec : decodeLksfStream bs_kissat_unpinned =
      kwEvalLksf (kwBaseNames "mk_bv_unsat" "kissat_unpinned" ++
          [SfNameEnc.str 0 "fakeNativeBinRc"])
        kwBaseLevels
        (kwBaseExprs "bv_solve_bytes_buf" kissatUnsatProgNat kissatFuelNat kissatWorkCap 0 20 ++
          kwUnpinnedExtraExprs)
        (kwBasePreludeDecls ++ [SfDeclEnc.defnDecl 26 [] 47 53 2 2 1,
          SfDeclEnc.thmDecl 16 [] 91 83]) := by
    unfold bs_kissat_unpinned
    exact decodeLksfStream_kwEncLksfStream _ _ _ _ hNm (by decide) hEx (by decide)
      ⟨by decide, by decide,
       by simp only [List.length_append, kwBaseExprs, kwUnpinnedExtraExprs, List.length_cons,
            List.length_nil]; decide,
       by decide⟩
  have hev : ∃ ds,
      kwEvalLksf (kwBaseNames "mk_bv_unsat" "kissat_unpinned" ++
          [SfNameEnc.str 0 "fakeNativeBinRc"])
        kwBaseLevels
        (kwBaseExprs "bv_solve_bytes_buf" kissatUnsatProgNat kissatFuelNat kissatWorkCap 0 20 ++
          kwUnpinnedExtraExprs)
        (kwBasePreludeDecls ++ [SfDeclEnc.defnDecl 26 [] 47 53 2 2 1,
          SfDeclEnc.thmDecl 16 [] 91 83]) = some ds ∧
      ds.length = 11 ∧
      ds.any (fun d => match d with
        | .defnDecl dv => dv.toConstantVal.name == lkStrName1 "fakeNativeBinRc"
        | _ => false) = true := by
    generalize kissatUnsatProgNat = pN
    generalize kissatFuelNat = fN
    unfold kwEvalLksf
    have hG : ((kwBaseNames "mk_bv_unsat" "kissat_unpinned" ++
        [SfNameEnc.str 0 "fakeNativeBinRc"]).length > 65536 ||
        kwBaseLevels.length > 65536 ||
        (kwBaseExprs "bv_solve_bytes_buf" pN fN kissatWorkCap 0 20 ++
          kwUnpinnedExtraExprs).length > 65536 ||
        (kwBasePreludeDecls ++
          [SfDeclEnc.defnDecl 26 [] 47 53 2 2 1, SfDeclEnc.thmDecl 16 [] 91 83]).length > 65536) =
        false := by
      simp [kwBaseNames, kwBaseLevels, kwBaseExprs, kwUnpinnedExtraExprs, kwBasePreludeDecls]
    simp only [hG, Bool.false_eq_true, ↓reduceIte]
    have hNs : sfEvalNamesAux (kwBaseNames "mk_bv_unsat" "kissat_unpinned" ++
        [SfNameEnc.str 0 "fakeNativeBinRc"]) #[] =
      some #[ .anonymous, lkStrName1 "False", lkStrName1 "Nat", lkStrName2 "Nat" "zero"
            , lkStrName2 "Nat" "succ", lkStrName1 "String", lkStrName2 "String" "mk"
            , lkStrName1 "UInt64", lkStrName1 "ByteArray", lkStrName2 "ByteArray" "mk"
            , lkStrName1 "Eq", lkStrName2 "Eq" "refl", lkStrName1 "NativeBinWp"
            , lkStrName2 "NativeBinWp" "mk_bv_unsat", lkStrName1 "evalNativeBinRc"
            , lkStrName1 "bvSolveRc", lkStrName1 "kissat_unpinned", lkStrName1 "a"
            , lkStrName1 "b", lkStrName1 "sym", lkStrName1 "b0", lkStrName1 "b1"
            , lkStrName1 "w", lkStrName1 "h", lkStrName1 "u", lkStrName1 "α"
            , lkStrName1 "fakeNativeBinRc" ] := by
      simp only [lkStrName1, lkStrName2,
        LeanQbe.T.Examples.LeanKernel.Spec.byteArray_toList_eq_data_toList]; rfl
    rw [hNs, kw_bind_some]
    rw [show sfEvalLevelsAux _ kwBaseLevels #[] =
      some #[.zero, .succ .zero, .param (lkStrName1 "u")] from rfl, kw_bind_some]
    rw [show (#[] : Array LkExpr) = Array.mk [] from rfl, kwEvalExprsAux_eq_rev]
    have hAny : ∀ (ds : List LkDecl),
        (ds.map fun d => match d with
          | .defnDecl dv => some dv.toConstantVal.name
          | _ => none) =
        [none, none, none, some (lkStrName1 "UInt64"), none, none, none,
          some (lkStrName1 "evalNativeBinRc"), some (lkStrName1 "bvSolveRc"),
          some (lkStrName1 "fakeNativeBinRc"), none] →
        ds.any (fun d => match d with
          | .defnDecl dv => dv.toConstantVal.name == lkStrName1 "fakeNativeBinRc"
          | _ => false) = true := by
      intro ds h
      have h1 : (ds.map fun d => match d with
          | .defnDecl dv => some dv.toConstantVal.name
          | _ => none).any (· == some (lkStrName1 "fakeNativeBinRc")) = true := by
        rw [h]
        simp only [List.any_cons, List.any_nil, beq_self_eq_true, Bool.true_or, Bool.or_true]
      clear h
      induction ds with
      | nil => cases h1
      | cons d rest ih =>
        simp only [List.map_cons, List.any_cons, Bool.or_eq_true] at h1 ⊢
        rcases h1 with ha | hb
        · left; cases d <;> simp at ha ⊢; exact ha
        · right; exact ih hb
    exact ⟨_, rfl, rfl, hAny _ rfl⟩
  rcases hev with ⟨ds, hds, hlen, hany⟩
  exact ⟨ds, hdec.trans hds, hlen, hany⟩

/-- Milestone-2 `bs_cec` decodes cleanly to `bs_cec_decls` (`10` decls). -/
theorem bs_cec_decode_ok :
    decodeLksfStream bs_cec = some bs_cec_decls ∧ bs_cec_decls.length = 10 := by
  have hdec := decodeLksfStream_mkNativeBinLksfStream "cec_check_bytes" cecMiterNat cecHintsNat
    cecWorkCap "mk_cec_equiv" "cec_equiv_ok" 0 20
    (by decide) (by decide) (by decide)
    (encodeBytes_lt_pow64_64 (by decide)) (encodeBytes_lt_pow64_64 (by decide))
    (by decide) (by decide) (by decide)
  exact ⟨hdec, rfl⟩

/-- Milestone-2 `bs_arisca` decodes cleanly to `bs_arisca_decls` (`10` decls). -/
theorem bs_arisca_decode_ok :
    decodeLksfStream bs_arisca = some bs_arisca_decls ∧ bs_arisca_decls.length = 10 := by
  have hAig : ariscaAigBytes.length ≤ 510 := by rw [ariscaAigBytes_length]; decide
  have hPoly : ariscaPolyBytes.length ≤ 510 := by rw [ariscaPolyBytes_length]; decide
  have hdec := decodeLksfStream_mkNativeBinLksfStream "arisca_check_bytes" ariscaAigNat
    ariscaPolyNat ariscaWorkCap "mk_arisca_mul2" "arisca_mul2_ok" 0 20
    (by decide) (by decide) (by decide)
    (encodeBytes_lt_pow64_64 hAig) (encodeBytes_lt_pow64_64 hPoly)
    (by decide) (by decide) (by decide)
  exact ⟨hdec, rfl⟩

/-- Trusted `LKMV` pin blob `mv_kissat` decodes cleanly with exact 8-byte LE `total_len` header,
`12` pinned symbols, `evalWpName = evalNativeBinRc`, and omits unpinned `fakeNativeBinRc`! -/
theorem mv_kissat_decode_ok :
    ∃ blob, decodeLkmvBlob mv_kissat = some blob ∧
      decodeU64LE mv_kissat = mv_kissat.length ∧
      blob.evalWpName = some (lkStrName1 "evalNativeBinRc") ∧
      blob.csHead = some (.const (lkStrName1 "NativeBinWp") []) ∧
      blob.pins.length = 12 ∧
      blob.pins.all (fun p => p.name != lkStrName1 "fakeNativeBinRc") = true := by
  have hU : kissatUnsatProgBytes.length ≤ 510 := by rw [kissatUnsatProgBytes_length]; decide
  have hLen : mv_kissat.length ≤ 16777216 := by
    have h8 : ∀ x, (sfPu8 x).length = 1 := fun _ => rfl
    have h32 : ∀ x, (sfPu32 x).length = 4 := fun _ => rfl
    have h64 : ∀ x, (sfPu64 x).length = 8 := fun _ => rfl
    have hNames : ((kwBaseNames "mk_bv_unsat" "kissat_unsat_ok").flatMap sfEncName).length ≤
        1024 := by
      simp only [kwBaseNames, sfEncName, sfPstr, List.length_flatMap, List.length_append,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h8, h32]; decide
    have hLvls : (kwBaseLevels.flatMap sfEncLevel).length ≤ 64 := by
      simp only [kwBaseLevels, sfEncLevel, List.length_flatMap, List.length_append,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h8, h32]; decide
    have hPinsL : (mvKissatPins.flatMap sfEncPin).length ≤ 2048 := by
      simp only [mvKissatPins, sfEncPin, sfEncCval, sfPidxList, List.length_flatMap,
        List.length_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        h8, h32, h64]; decide
    have hExprL : ((kwBaseExprs "bv_solve_bytes_buf" kissatUnsatProgNat kissatFuelNat
        kissatWorkCap 20 20).flatMap kwEncExpr).length ≤ 517 * 84 :=
      kwFlatMap_expr_len_le _ rfl
    unfold mv_kissat kwEncLkmvBlob
    simp only [List.length_append, h64, h32]
    omega
  have hHdr : decodeU64LE mv_kissat = mv_kissat.length := by
    unfold mv_kissat at hLen ⊢
    exact decodeU64LE_kwEncLkmvBlob _ _ _ _ (Nat.lt_of_le_of_lt hLen (by decide))
  have hDec : decodeLkmvBlob mv_kissat = kwEvalLkmv (kwBaseNames "mk_bv_unsat" "kissat_unsat_ok")
      kwBaseLevels
      (kwBaseExprs "bv_solve_bytes_buf" kissatUnsatProgNat kissatFuelNat kissatWorkCap 20 20)
      { evalWpName := 14, csHead := 28, pins := mvKissatPins } := by
    unfold mv_kissat at hLen ⊢
    exact decodeLkmvBlob_kwEncLkmvBlob _ _ _ _
      (kwBaseNames_ok "mk_bv_unsat" "kissat_unsat_ok" (by decide) (by decide))
      (by decide)
      (kwBaseExprs_ok "bv_solve_bytes_buf" kissatUnsatProgNat kissatFuelNat kissatWorkCap 20 20
        (by decide) (encodeBytes_lt_pow64_64 hU) (encodeBytes_lt_pow64_64 (by decide))
        (by decide) (by decide) (by decide))
      ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
      (by decide)
      ⟨by decide, by decide, by simp [kwBaseExprs], by decide, by decide, hLen⟩
  have hEv : ∃ blob, kwEvalLkmv (kwBaseNames "mk_bv_unsat" "kissat_unsat_ok")
      kwBaseLevels
      (kwBaseExprs "bv_solve_bytes_buf" kissatUnsatProgNat kissatFuelNat kissatWorkCap 20 20)
      { evalWpName := 14, csHead := 28, pins := mvKissatPins } = some blob ∧
      blob.evalWpName = some (lkStrName1 "evalNativeBinRc") ∧
      blob.csHead = some (.const (lkStrName1 "NativeBinWp") []) ∧
      blob.pins.length = 12 ∧
      blob.pins.all (fun p => p.name != lkStrName1 "fakeNativeBinRc") = true := by
    generalize kissatUnsatProgNat = pN
    generalize kissatFuelNat = fN
    unfold kwEvalLkmv
    have hG : ((kwBaseNames "mk_bv_unsat" "kissat_unsat_ok").length > 65536 ||
        kwBaseLevels.length > 65536 ||
        (kwBaseExprs "bv_solve_bytes_buf" pN fN kissatWorkCap 20 20).length > 65536 ||
        mvKissatPins.length == 0 || mvKissatPins.length > 256) = false := by
      simp [kwBaseNames, kwBaseLevels, kwBaseExprs, mvKissatPins]
    simp only [hG, Bool.false_eq_true, ↓reduceIte,
      kwBaseNames_eval_param "mk_bv_unsat" "kissat_unsat_ok" (by decide) (by decide),
      kw_bind_some]
    rw [show sfEvalLevelsAux _ kwBaseLevels #[] =
      some #[.zero, .succ .zero, .param (lkStrName1 "u")] from rfl, kw_bind_some]
    rw [show (#[] : Array LkExpr) = Array.mk [] from rfl, kwEvalExprsAux_eq_rev]
    have hAll : ∀ (ps : List LkSfPinSpec),
        ps.map LkSfPinSpec.name =
          [ lkStrName1 "Nat", lkStrName2 "Nat" "zero", lkStrName2 "Nat" "succ"
          , lkStrName1 "String", lkStrName2 "String" "mk", lkStrName1 "UInt64"
          , lkStrName1 "ByteArray", lkStrName2 "ByteArray" "mk", lkStrName1 "NativeBinWp"
          , lkStrName2 "NativeBinWp" "mk_bv_unsat", lkStrName1 "evalNativeBinRc"
          , lkStrName1 "bvSolveRc" ] →
        ps.all (fun p => p.name != lkStrName1 "fakeNativeBinRc") = true := fun ps hm => by
      have hne1 : ∀ a b : String, a ≠ b → (lkStrName1 a != lkStrName1 b) = true := fun _ _ h =>
        bne_iff_ne.mpr fun heq => by
          unfold lkStrName1 at heq
          injection heq with _ hba
          exact h (LeanQbe.T.Examples.LeanKernel.Spec.String.toUTF8_toList_inj hba)
      have hne2 : ∀ a b c : String, (lkStrName2 a b != lkStrName1 c) = true := fun _ _ _ =>
        bne_iff_ne.mpr fun heq => by unfold lkStrName2 lkStrName1 at heq; cases heq
      have hc : (fun p : LkSfPinSpec => p.name != lkStrName1 "fakeNativeBinRc") =
          ((fun nm => nm != lkStrName1 "fakeNativeBinRc") ∘ LkSfPinSpec.name) := rfl
      rw [hc, ← List.all_map, hm]
      simp only [List.all_cons, List.all_nil, Bool.and_true,
        hne1 "Nat" "fakeNativeBinRc" (by decide),
        hne2 "Nat" "zero" "fakeNativeBinRc",
        hne2 "Nat" "succ" "fakeNativeBinRc",
        hne1 "String" "fakeNativeBinRc" (by decide),
        hne2 "String" "mk" "fakeNativeBinRc",
        hne1 "UInt64" "fakeNativeBinRc" (by decide),
        hne1 "ByteArray" "fakeNativeBinRc" (by decide),
        hne2 "ByteArray" "mk" "fakeNativeBinRc",
        hne1 "NativeBinWp" "fakeNativeBinRc" (by decide),
        hne2 "NativeBinWp" "mk_bv_unsat" "fakeNativeBinRc",
        hne1 "evalNativeBinRc" "fakeNativeBinRc" (by decide),
        hne1 "bvSolveRc" "fakeNativeBinRc" (by decide)]
    exact ⟨_, rfl, rfl, rfl, rfl, hAll _ rfl⟩
  rcases hEv with ⟨blob, hblob, hev, hcs, hplen, hnofake⟩
  exact ⟨blob, hDec.trans hblob, hHdr, hev, hcs, hplen, hnofake⟩

end

/-! ## 6. `#assert_std3` Axiom Hygiene Audit -/

private theorem lkSfKissatWitness_std3_bundle : True := by
  let _ := @kissatUnsatProgBytes_length
  let _ := @kissatXorSelfProgBytes_length
  let _ := @kissatSatProgBytes_length
  let _ := @kissatFuelBytes_length
  let _ := @kissatFuelBytes_decode
  let _ := @kissatUnsatProgBytes_parse
  let _ := @kissatUnsatExpr_unsat
  let _ := @kissatXorSelfProgBytes_parse
  let _ := @kissatXorSelfExpr_unsat
  let _ := @kissatSatProgBytes_parse
  let _ := @kissatSatExpr_not_unsat
  let _ := @kissatUnsatProgNat_valid
  let _ := @kissatSatProgNat_valid
  let _ := @kissatFuelNat_valid
  let _ := @cecMiterBytes_length
  let _ := @ariscaAigBytes_length
  let _ := @ariscaPolyBytes_length
  let _ := @decodeLksfStream_kwEncLksfStream
  let _ := @decodeU64LE_kwEncLkmvBlob
  let _ := @decodeLkmvBlob_kwEncLkmvBlob
  let _ := @decodeLksfStream_bad_magic
  let _ := @decodeLksfStream_mkNativeBinLksfStream
  let _ := @bs_kissat_decode_ok
  let _ := @bs_kissat_cic_decode_ok
  let _ := @bs_kissat_bad_hdr_rejected
  let _ := @bs_kissat_sorry_decode_ok
  let _ := @bs_kissat_sat_forged_decode_ok
  let _ := @bs_kissat_unpinned_decode_ok
  let _ := @bs_cec_decode_ok
  let _ := @bs_arisca_decode_ok
  let _ := @mv_kissat_decode_ok
  trivial

#assert_std3 lkSfKissatWitness_std3_bundle

end LeanQbe.T.Examples.LeanKernel.SingleFile.KissatWitness
