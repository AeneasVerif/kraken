module

public import LeanQbe.T.Examples.Kissat.Dimacs
public import LeanQbe.T.Examples.Kissat.Ref.Base
public import LeanQbe.T.Examples.Kissat.Proofs.Lib.RefLemmas
public import LeanQbe.T.Examples.LratBytes.Ref.Format
public import LeanQbe.T.Examples.Dimacs.RoundTrip
public import LeanQbe.T.Logic.Bytes
public import LeanQbe.T.Logic.FrameCalc.Std.BytesBase
public import LeanQbe.T.Logic.Rules
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalcExt.BitVecBridge
meta import LeanQbe.T.Logic.FrameCalc.Tactic
import Kraken.Mem
import Kraken.Separation

/-!
# Soundness Proofs for the Kissat C0 DIMACS Scanner (Part 1)

Defines:
1. `dimacsState` memory predicate (`KissatDimacs { mv; nc; cur; val }`), field load/store helpers,
   and `BitVec`/cursor arithmetic helpers.
2. Pure mirrors (`nextLitPure`, `evalLitVals`, `checkClauseValsAux`, `checkClausesVals`,
   `runKissatCheckModel`, `modelOfVals`) and pure soundness bridging `parseDimacs` to
   `Ref.Base.checkModel_sound` via `Dimacs.RoundTrip`.
3. `Spec` contracts for all 8 functions in `dimacs_fns`, plus `mkDimacsEnv`, `dimacsExactEnv`,
   and `dimacsEnv`.
4. `Func.wp` proofs for the 5 low-level scanner primitives: `kissat_is_ws`, `kissat_is_digit`,
   `kissat_skip_ws_comments`, `kissat_skip_ws1`, and `kissat_read_nat`.
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.Examples.Kissat

open Std Std.Internal.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.ProofUtil
open LeanQbe.T.Examples.LratBytes
open Kraken.Bedrock2.Test

export LeanQbe.T.Examples.Kissat.Ref
  ( litVar litSign litNeg mkLit litToLiteral cnfClause resolveOn evalVar
    checkModel checkModel_iff_sat checkModel_sound litNeg_eq litVar_litNeg
    litSign_litNeg litNeg_litNeg litNeg_ne_self litVar_eq_iff
    clause_sat_cnfClause_iff sat_cnfClause_singleton sat_cnfClause_litNeg_iff
    unsat_of_entails_nil entails_resolve )

/-! ## 1. `KissatDimacs` memory predicate, pure mirrors, and specifications -/

/-- Memory footprint of `KissatDimacs { mv; nc; cur; val }` at address `d` (32 bytes = 4 `u64`s). -/
def dimacsState (d mv nc cur val : BitVec 64) : Mem 64 → Prop :=
  array64 d [mv, nc, cur, val]

/-- Word-level predicate computed by `kissat_is_ws`. -/
def isWsWord (b : BitVec 64) : Bool :=
  (b == 32) || (BitVec.ule 9 b && BitVec.ule b 13)

/-- Word-level predicate computed by `kissat_is_digit`. -/
def isDigitWord (b : BitVec 64) : Bool :=
  BitVec.ule 48 b && BitVec.ule b 57

/-- Signed `i8` byte is strictly positive (`1..127`). -/
@[inline] def i8BytePos (b : UInt8) : Bool :=
  0 < b.toNat && b.toNat < 128

/-- Signed `i8` byte is strictly negative (`128..255`). -/
@[inline] def i8ByteNeg (b : UInt8) : Bool :=
  128 ≤ b.toNat

/-- Convert a 0-based Kissat internal literal (`2*(v-1)` / `2*(v-1)+1`) into the 1-based
`Std.Sat.Literal Nat` used by `LratBytes.parseDimacs`. -/
@[inline] def kissatLitToDimacsLiteral (l : Nat) : Literal Nat :=
  (litVar l + 1, !(litSign l))

/-- Outcome of parsing a single DIMACS literal token (`kissat_next_lit`). -/
inductive NextLitRes where
  | err
  | endClause (rest : List UInt8)
  | lit (l : Nat) (rest : List UInt8)
  deriving Repr, DecidableEq

/-- Pure executable specification of `kissat_next_lit` with max variable `mv`. -/
def nextLitPure (mv : Nat) (bs : List UInt8) : NextLitRes :=
  match skipWsComments bs with
  | [] => .err
  | b :: rest =>
    if b == 45 then
      match parseNat rest with
      | none => .err
      | some (v, rest') =>
        if 1 ≤ v && v ≤ mv then .lit (mkLit (v - 1) false) rest' else .err
    else
      match parseNat (b :: rest) with
      | none => .err
      | some (0, rest') => .endClause rest'
      | some (v, rest') =>
        if v ≤ mv then .lit (mkLit (v - 1) true) rest' else .err

/-- Evaluate a 0-based Kissat literal `l` against `valsBytes` (at byte `2 * litVar l`). -/
def evalLitVals (valsBytes : List UInt8) (l : Nat) : Bool :=
  let b := valsBytes.getD (2 * litVar l) 0
  if litSign l then i8ByteNeg b else i8BytePos b

/-- Pure mirror of the inner clause loop in `kissat_check_model`. -/
def checkClauseValsAux : Nat → Nat → List UInt8 → Bool → List UInt8 → Option (Bool × List UInt8)
  | 0, _, _, _, _ => none
  | fuel + 1, mv, valsBytes, sat, bs =>
    match nextLitPure mv bs with
    | .err => none
    | .endClause rest => some (sat, rest)
    | .lit l rest => checkClauseValsAux fuel mv valsBytes (sat || evalLitVals valsBytes l) rest

/-- Pure mirror of the outer clause loop in `kissat_check_model`. -/
def checkClausesVals (mv : Nat) (valsBytes : List UInt8) : Nat → List UInt8 → Bool
  | 0, bs => (skipWsComments bs).isEmpty
  | k + 1, bs =>
    match checkClauseValsAux (bs.length + 1) mv valsBytes false bs with
    | some (true, rest) => checkClausesVals mv valsBytes k rest
    | _ => false

/-- Total executable mirror of `kissat_check_model(cnfBytes, valsBytes, mv_max)`. -/
def runKissatCheckModel (cnfBytes valsBytes : List UInt8) (mv_max : Nat) : Bool :=
  match parseHeader cnfBytes with
  | none => false
  | some (mv, nc, rest) =>
    if mv > mv_max then false
    else checkClausesVals mv valsBytes nc rest

/-- Extract a 1-based `Bool` model array of size `mv + 1` from `valsBytes`, matching the
1-based variable indexing of `LratBytes.parseDimacs`. -/
def modelOfVals (mv : Nat) (valsBytes : List UInt8) : Array Bool :=
  Array.ofFn (n := mv + 1) fun i =>
    if i.1 == 0 then false else i8BytePos (valsBytes.getD (2 * (i.1 - 1)) 0)

/-- Specification of `kissat_is_ws(b)`. -/
noncomputable def kissatIsWsSpec : Spec [i64] [.bool] := fun (b, ()) m Q _ =>
  Q (isWsWord b, ()) m

/-- Specification of `kissat_is_digit(b)`. -/
noncomputable def kissatIsDigitSpec : Spec [i64] [.bool] := fun (b, ()) m Q _ =>
  Q (isDigitWord b, ()) m

/-- Specification of `kissat_skip_ws_comments(p, end)`. -/
noncomputable def kissatSkipWsCommentsSpec : Spec [i64, i64] [i64] := fun (p, cend, ()) m Q _ =>
  ∃ (cnf_ptr : BitVec 64) (cnfBytes : List UInt8) (i0 : Nat) (R : Mem 64 → Prop),
    p = cnf_ptr + BitVec.ofNat 64 i0 ∧
    cend = cnf_ptr + BitVec.ofNat 64 cnfBytes.length ∧
    cnf_ptr.toNat + cnfBytes.length < 2 ^ 64 ∧
    i0 ≤ cnfBytes.length ∧
    (bytes cnf_ptr cnfBytes ⋆ R) m ∧
    ∀ j, i0 ≤ j → j ≤ cnfBytes.length →
      cnfBytes.drop j = skipWsComments (cnfBytes.drop i0) →
      Q (cnf_ptr + BitVec.ofNat 64 j, ()) m

/-- Specification of `kissat_skip_ws1(end, d)`. -/
noncomputable def kissatSkipWs1Spec : Spec [i64, i64] [.bool] := fun (cend, d, ()) m Q _ =>
  ∃ (cnf_ptr mv nc val : BitVec 64) (cnfBytes : List UInt8) (i0 : Nat) (R : Mem 64 → Prop),
    cend = cnf_ptr + BitVec.ofNat 64 cnfBytes.length ∧
    cnf_ptr.toNat + cnfBytes.length < 2 ^ 64 ∧
    i0 ≤ cnfBytes.length ∧
    (bytes cnf_ptr cnfBytes ⋆ dimacsState d mv nc (cnf_ptr + BitVec.ofNat 64 i0) val ⋆ R) m ∧
    match skipWs1 (cnfBytes.drop i0) with
    | none => Q (false, ()) m
    | some rest =>
      ∀ j m', i0 < j → j ≤ cnfBytes.length → cnfBytes.drop j = rest →
        (bytes cnf_ptr cnfBytes ⋆ dimacsState d mv nc (cnf_ptr + BitVec.ofNat 64 j) val ⋆ R) m' →
        Q (true, ()) m'

/-- Specification of `kissat_read_nat(end, d)`. -/
noncomputable def kissatReadNatSpec : Spec [i64, i64] [.bool] := fun (cend, d, ()) m Q _ =>
  ∃ (cnf_ptr mv nc val : BitVec 64) (cnfBytes : List UInt8) (i0 : Nat) (R : Mem 64 → Prop),
    cend = cnf_ptr + BitVec.ofNat 64 cnfBytes.length ∧
    cnf_ptr.toNat + cnfBytes.length < 2 ^ 64 ∧
    i0 ≤ cnfBytes.length ∧
    (bytes cnf_ptr cnfBytes ⋆ dimacsState d mv nc (cnf_ptr + BitVec.ofNat 64 i0) val ⋆ R) m ∧
    match parseNat (cnfBytes.drop i0) with
    | none => Q (false, ()) m
    | some (v, rest) =>
      ∀ j m', v < dimacsBound → i0 < j → j ≤ cnfBytes.length → cnfBytes.drop j = rest →
        (bytes cnf_ptr cnfBytes ⋆
          dimacsState d mv nc (cnf_ptr + BitVec.ofNat 64 j) (BitVec.ofNat 64 v) ⋆ R) m' →
        Q (true, ()) m'

/-- Specification of `kissat_parse_header(cnf_ptr, cnf_end, d)`. -/
noncomputable def kissatParseHeaderSpec : Spec [i64, i64, i64] [.bool] :=
  fun (cnf_ptr, cend, d, ()) m Q _ =>
    ∃ (mv0 nc0 cur0 val0 : BitVec 64) (cnfBytes : List UInt8) (R : Mem 64 → Prop),
      cend = cnf_ptr + BitVec.ofNat 64 cnfBytes.length ∧
      cnf_ptr.toNat + cnfBytes.length < 2 ^ 64 ∧
      (bytes cnf_ptr cnfBytes ⋆ dimacsState d mv0 nc0 cur0 val0 ⋆ R) m ∧
      match parseHeader cnfBytes with
      | none =>
        ∀ mv' nc' cur' val' m',
          (bytes cnf_ptr cnfBytes ⋆ dimacsState d mv' nc' cur' val' ⋆ R) m' →
          Q (false, ()) m'
      | some (mv, nc, rest) =>
        ∀ j m', mv < dimacsBound → nc < dimacsBound →
          j ≤ cnfBytes.length → cnfBytes.drop j = rest →
          (bytes cnf_ptr cnfBytes ⋆
            dimacsState d (BitVec.ofNat 64 mv) (BitVec.ofNat 64 nc)
              (cnf_ptr + BitVec.ofNat 64 j) (BitVec.ofNat 64 nc) ⋆ R) m' →
          Q (true, ()) m'

/-- Specification of `kissat_next_lit(cnf_end, d)` returning status `0` (err), `1` (end of
clause), or `2` (0-based encoded literal in `d->val`). -/
noncomputable def kissatNextLitSpec : Spec [i64, i64] [i64] := fun (cend, d, ()) m Q _ =>
  ∃ (cnf_ptr nc val0 : BitVec 64) (mv : Nat) (cnfBytes : List UInt8) (i0 : Nat)
    (R : Mem 64 → Prop),
    cend = cnf_ptr + BitVec.ofNat 64 cnfBytes.length ∧
    cnf_ptr.toNat + cnfBytes.length < 2 ^ 64 ∧
    mv < 2 ^ 64 ∧
    i0 ≤ cnfBytes.length ∧
    (bytes cnf_ptr cnfBytes ⋆
      dimacsState d (BitVec.ofNat 64 mv) nc (cnf_ptr + BitVec.ofNat 64 i0) val0 ⋆ R) m ∧
    match nextLitPure mv (cnfBytes.drop i0) with
    | .err =>
      ∀ cur' val' m',
        (bytes cnf_ptr cnfBytes ⋆
          dimacsState d (BitVec.ofNat 64 mv) nc cur' val' ⋆ R) m' →
        Q (0#64, ()) m'
    | .endClause rest =>
      ∀ j m', i0 < j → j ≤ cnfBytes.length → cnfBytes.drop j = rest →
        (bytes cnf_ptr cnfBytes ⋆
          dimacsState d (BitVec.ofNat 64 mv) nc (cnf_ptr + BitVec.ofNat 64 j) 0#64 ⋆ R) m' →
        Q (1#64, ()) m'
    | .lit l rest =>
      ∀ j m', l < 2 * mv → l < 2 * dimacsBound →
        i0 < j → j ≤ cnfBytes.length → cnfBytes.drop j = rest →
        (bytes cnf_ptr cnfBytes ⋆
          dimacsState d (BitVec.ofNat 64 mv) nc
            (cnf_ptr + BitVec.ofNat 64 j) (BitVec.ofNat 64 l) ⋆ R) m' →
        Q (2#64, ()) m'

/-- Exact decision specification of `kissat_check_model(cnf_ptr, cnf_end, d, vals, mv_max)`. -/
noncomputable def kissatCheckModelExactSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (cnf_ptr, cend, d, vals_ptr, mv_max_v, ()) m Q _ =>
    ∃ (mv0 nc0 cur0 val0 : BitVec 64) (cnfBytes valsBytes : List UInt8) (mv_max : Nat)
      (R : Mem 64 → Prop),
      cend = cnf_ptr + BitVec.ofNat 64 cnfBytes.length ∧
      mv_max_v = BitVec.ofNat 64 mv_max ∧
      cnf_ptr.toNat + cnfBytes.length < 2 ^ 64 ∧
      mv_max < 2 ^ 64 ∧
      2 * mv_max ≤ valsBytes.length ∧
      valsBytes.length ≤ 2 ^ 64 ∧
      (bytes cnf_ptr cnfBytes ⋆ dimacsState d mv0 nc0 cur0 val0 ⋆
        bytes vals_ptr valsBytes ⋆ R) m ∧
      ∀ (r mv' nc' cur' val' : BitVec 64) (m' : Mem 64),
        r = (if runKissatCheckModel cnfBytes valsBytes mv_max then 1#64 else 0#64) →
        (bytes cnf_ptr cnfBytes ⋆ dimacsState d mv' nc' cur' val' ⋆
          bytes vals_ptr valsBytes ⋆ R) m' →
        Q (r, ()) m'

/-- High-level soundness specification of `kissat_check_model`: returns `0` or `1`, and `1`
certifies `∃ cnf, LratBytes.parseDimacs cnfBytes = some cnf ∧ ¬ cnf.Unsat ∧ ∃ α, cnf.Sat α`. -/
noncomputable def kissatCheckModelSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (cnf_ptr, cend, d, vals_ptr, mv_max_v, ()) m Q _ =>
    ∃ (mv0 nc0 cur0 val0 : BitVec 64) (cnfBytes valsBytes : List UInt8) (mv_max : Nat)
      (R : Mem 64 → Prop),
      cend = cnf_ptr + BitVec.ofNat 64 cnfBytes.length ∧
      mv_max_v = BitVec.ofNat 64 mv_max ∧
      cnf_ptr.toNat + cnfBytes.length < 2 ^ 64 ∧
      mv_max < 2 ^ 64 ∧
      2 * mv_max ≤ valsBytes.length ∧
      valsBytes.length ≤ 2 ^ 64 ∧
      (bytes cnf_ptr cnfBytes ⋆ dimacsState d mv0 nc0 cur0 val0 ⋆
        bytes vals_ptr valsBytes ⋆ R) m ∧
      ∀ (r mv' nc' cur' val' : BitVec 64) (m' : Mem 64),
        (r = 0#64 ∨ r = 1#64) →
        (r = 1#64 → ∃ cnf, parseDimacs cnfBytes = some cnf ∧ ¬ cnf.Unsat ∧ ∃ α, cnf.Sat α) →
        (bytes cnf_ptr cnfBytes ⋆ dimacsState d mv' nc' cur' val' ⋆
          bytes vals_ptr valsBytes ⋆ R) m' →
        Q (r, ()) m'

/-- Arity-first dispatch table for `mkDimacsEnv` (avoids 8-arm string × `List Ty` matcher). -/
noncomputable def dimacsDisp (checkSpec : Spec [i64, i64, i64, i64, i64] [i64])
    (name : Sym) (m : Mem 64) (X : XPost) :
    (as : List Ty) → (r : Ty) → Tup Val as → Post [r] → Prop
  | [.bits 64], .bool, args, Q =>
      cond (name == "kissat_is_ws") (kissatIsWsSpec args m Q X)
        (cond (name == "kissat_is_digit") (kissatIsDigitSpec args m Q X) False)
  | [.bits 64, .bits 64], .bits 64, args, Q =>
      cond (name == "kissat_skip_ws_comments") (kissatSkipWsCommentsSpec args m Q X)
        (cond (name == "kissat_next_lit") (kissatNextLitSpec args m Q X) False)
  | [.bits 64, .bits 64], .bool, args, Q =>
      cond (name == "kissat_skip_ws1") (kissatSkipWs1Spec args m Q X)
        (cond (name == "kissat_read_nat") (kissatReadNatSpec args m Q X) False)
  | [.bits 64, .bits 64, .bits 64], .bool, args, Q =>
      cond (name == "kissat_parse_header") (kissatParseHeaderSpec args m Q X) False
  | [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], .bits 64, args, Q =>
      cond (name == "kissat_check_model") (checkSpec args m Q X) False
  | _, _, _, _ => False

/-- Parameterized specification environment for all 8 functions in `dimacs_fns`. -/
noncomputable def mkDimacsEnv (checkSpec : Spec [i64, i64, i64, i64, i64] [i64]) : Env
  | name, as, [r] => fun args m Q X => dimacsDisp checkSpec name m X as r args Q
  | _, _, _ => fun _ _ _ _ => False

/-- Exact decision environment for `dimacsModule`. -/
noncomputable def dimacsExactEnv : Env := mkDimacsEnv kissatCheckModelExactSpec

/-- Top-level soundness environment for `dimacsModule`. -/
noncomputable def dimacsEnv : Env := mkDimacsEnv kissatCheckModelSpec

end LeanQbe.T.Examples.Kissat

end

public section

namespace LeanQbe.T.Examples.Kissat

open Std Std.Internal.Sat Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext
open scoped LeanQbe.T.FC
open LeanQbe.T.ProofUtil
open LeanQbe.T.Examples.LratBytes
open Kraken.Bedrock2.Test

/-! ## 2. Memory, arithmetic, and pure DIMACS soundness lemmas -/

theorem dimacsState_to_region {d mv nc cur val : BitVec 64} {f : Mem 64}
    (h : dimacsState d mv nc cur val f) : region d 32 f := by
  simpa [dimacsState] using array64_to_region (by simp) h

theorem dimacsState_bytes (d mv nc cur val : BitVec 64) :
    dimacsState d mv nc cur val ((bytes64 [mv, nc, cur, val]).At d) :=
  array64_bytes d [mv, nc, cur, val] (by simp)

theorem load_dimacs_mv {d mv nc cur val : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (dimacsState d mv nc cur val ⋆ R) m) : loadVal m i64 d = some mv := by
  simpa [dimacsState] using loadVal_array64 (i := 0) (by simp) hm
theorem load_dimacs_nc {d mv nc cur val : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (dimacsState d mv nc cur val ⋆ R) m) : loadVal m i64 (d + 8) = some nc := by
  simpa [dimacsState] using loadVal_array64 (i := 1) (by simp) hm
theorem load_dimacs_cur {d mv nc cur val : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (dimacsState d mv nc cur val ⋆ R) m) : loadVal m i64 (d + 16) = some cur := by
  simpa [dimacsState] using loadVal_array64 (i := 2) (by simp) hm
theorem load_dimacs_val {d mv nc cur val : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (dimacsState d mv nc cur val ⋆ R) m) : loadVal m i64 (d + 24) = some val := by
  simpa [dimacsState] using loadVal_array64 (i := 3) (by simp) hm
theorem store_dimacs_mv {d mv nc cur val : BitVec 64} (mv' : BitVec 64) {R : Mem 64 → Prop}
    {m : Mem 64} (hm : (dimacsState d mv nc cur val ⋆ R) m) :
    storeOk m i64 d ∧ (dimacsState d mv' nc cur val ⋆ R) (storeMem m i64 d mv') := by
  simpa [dimacsState] using store_array64 (i := 0) mv' (by simp) hm
theorem store_dimacs_nc {d mv nc cur val : BitVec 64} (nc' : BitVec 64) {R : Mem 64 → Prop}
    {m : Mem 64} (hm : (dimacsState d mv nc cur val ⋆ R) m) :
    storeOk m i64 (d + 8) ∧ (dimacsState d mv nc' cur val ⋆ R) (storeMem m i64 (d + 8) nc') := by
  simpa [dimacsState] using store_array64 (i := 1) nc' (by simp) hm
theorem store_dimacs_cur {d mv nc cur val : BitVec 64} (cur' : BitVec 64) {R : Mem 64 → Prop}
    {m : Mem 64} (hm : (dimacsState d mv nc cur val ⋆ R) m) :
    storeOk m i64 (d + 16) ∧
      (dimacsState d mv nc cur' val ⋆ R) (storeMem m i64 (d + 16) cur') := by
  simpa [dimacsState] using store_array64 (i := 2) cur' (by simp) hm
theorem store_dimacs_val {d mv nc cur val : BitVec 64} (val' : BitVec 64) {R : Mem 64 → Prop}
    {m : Mem 64} (hm : (dimacsState d mv nc cur val ⋆ R) m) :
    storeOk m i64 (d + 24) ∧
      (dimacsState d mv nc cur val' ⋆ R) (storeMem m i64 (d + 24) val') := by
  simpa [dimacsState] using store_array64 (i := 3) val' (by simp) hm

abbrev hdrMem (cnf_ptr d : BitVec 64) (bs : List UInt8) (R : Mem 64 → Prop)
    (mv nc cur val : BitVec 64) : Mem 64 → Prop :=
  bytes cnf_ptr bs ⋆ dimacsState d mv nc cur val ⋆ R

theorem load_cnf_byte {cnf_ptr d mv nc cur val : BitVec 64} {bs : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64} {i : Nat}
    (hi : i < bs.length) (hlen : bs.length ≤ 2 ^ 64)
    (hm : hdrMem cnf_ptr d bs R mv nc cur val m) :
    loadVal m i8 (cnf_ptr + BitVec.ofNat 64 i) = some (BitVec.ofNat 8 bs[i].toNat) :=
  load_bytes_at hi hlen (by fperm [hdrMem] hm)

theorem load_d_mv {cnf_ptr d mv nc cur val : BitVec 64} {bs : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : hdrMem cnf_ptr d bs R mv nc cur val m) :
    loadVal m i64 d = some mv :=
  load_dimacs_mv (by fperm [hdrMem] hm)
theorem load_d_nc {cnf_ptr d mv nc cur val : BitVec 64} {bs : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : hdrMem cnf_ptr d bs R mv nc cur val m) :
    loadVal m i64 (d + 8) = some nc :=
  load_dimacs_nc (by fperm [hdrMem] hm)
theorem load_d_cur {cnf_ptr d mv nc cur val : BitVec 64} {bs : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : hdrMem cnf_ptr d bs R mv nc cur val m) :
    loadVal m i64 (d + 16) = some cur :=
  load_dimacs_cur (by fperm [hdrMem] hm)
theorem load_d_val {cnf_ptr d mv nc cur val : BitVec 64} {bs : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : hdrMem cnf_ptr d bs R mv nc cur val m) :
    loadVal m i64 (d + 24) = some val :=
  load_dimacs_val (by fperm [hdrMem] hm)

theorem store_d_mv {cnf_ptr d mv nc cur val : BitVec 64} {bs : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64} (mv' : BitVec 64)
    (hm : hdrMem cnf_ptr d bs R mv nc cur val m) :
    storeOk m i64 d ∧ hdrMem cnf_ptr d bs R mv' nc cur val (storeMem m i64 d mv') :=
  let h := store_dimacs_mv mv' (R := bytes cnf_ptr bs ⋆ R) (by fperm [hdrMem] hm)
  ⟨h.1, by fperm [hdrMem] h.2⟩
theorem store_d_nc {cnf_ptr d mv nc cur val : BitVec 64} {bs : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64} (nc' : BitVec 64)
    (hm : hdrMem cnf_ptr d bs R mv nc cur val m) :
    storeOk m i64 (d + 8) ∧ hdrMem cnf_ptr d bs R mv nc' cur val (storeMem m i64 (d + 8) nc') :=
  let h := store_dimacs_nc nc' (R := bytes cnf_ptr bs ⋆ R) (by fperm [hdrMem] hm)
  ⟨h.1, by fperm [hdrMem] h.2⟩
theorem store_d_cur {cnf_ptr d mv nc cur val : BitVec 64} {bs : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64} (cur' : BitVec 64)
    (hm : hdrMem cnf_ptr d bs R mv nc cur val m) :
    storeOk m i64 (d + 16) ∧
      hdrMem cnf_ptr d bs R mv nc cur' val (storeMem m i64 (d + 16) cur') :=
  let h := store_dimacs_cur cur' (R := bytes cnf_ptr bs ⋆ R) (by fperm [hdrMem] hm)
  ⟨h.1, by fperm [hdrMem] h.2⟩
theorem store_d_val {cnf_ptr d mv nc cur val : BitVec 64} {bs : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64} (val' : BitVec 64)
    (hm : hdrMem cnf_ptr d bs R mv nc cur val m) :
    storeOk m i64 (d + 24) ∧
      hdrMem cnf_ptr d bs R mv nc cur val' (storeMem m i64 (d + 24) val') :=
  let h := store_dimacs_val val' (R := bytes cnf_ptr bs ⋆ R) (by fperm [hdrMem] hm)
  ⟨h.1, by fperm [hdrMem] h.2⟩

theorem wp_load_step {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {t : Ty} {a : Arg Val i64} {v : Val t} {k : Val t → Expr Val Cont rs}
    (hld : loadVal m t a.val = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.load t a k) m := by
  rw [wp_load]; exact ⟨v, hld, hk⟩

theorem wp_store_step {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {t : Ty} {v : Arg Val t} {a : Arg Val i64} {k : Expr Val Cont rs} {P : Prop}
    (hst : storeOk m t a.val ∧ P)
    (hk : P → wp Γ Q X k (storeMem m t a.val v.val)) :
    wp Γ Q X (.store v a k) m := by
  rw [wp_store]; exact ⟨hst.1, hk hst.2⟩

theorem two_mul_or_one (k : Nat) : (2 * k) ||| 1 = 2 * k + 1 := by
  apply Nat.eq_of_testBit_eq; intro i; rw [Nat.testBit_or]
  cases i with
  | zero => simp [Nat.testBit_zero]
  | succ j =>
    simp only [Nat.testBit_succ, Nat.div_eq_of_lt (by decide : 1 < 2),
      Nat.zero_testBit, Bool.or_false]
    rw [Nat.mul_div_cancel_left k (by decide : 0 < 2),
      Nat.mul_add_div (by decide : 0 < 2), Nat.div_eq_of_lt (by decide : 1 < 2), Nat.add_zero]

theorem toNat_ofNat64 {n : Nat} (hn : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hn

theorem isWsWord_ofUInt8 (b : UInt8) :
    isWsWord (BitVec.ofNat 64 b.toNat) = isDimacsWs b := by
  have hb := Nat.lt_trans b.toNat_lt (by decide : 256 < 2 ^ 64)
  apply Bool.eq_iff_iff.mpr; rw [Dimacs.isDimacsWs_iff_toNat]; unfold isWsWord
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, BitVec.ule, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hb, show (9 : BitVec 64).toNat = 9 from rfl,
    show (13 : BitVec 64).toNat = 13 from rfl, decide_eq_true_eq]
  exact ⟨fun | .inl h => .inl (by simpa [Nat.mod_eq_of_lt hb] using congrArg BitVec.toNat h)
             | .inr h => .inr h,
         fun | .inl h => .inl (by rw [h]; rfl) | .inr h => .inr h⟩

theorem isDigitWord_ofUInt8 (b : UInt8) :
    isDigitWord (BitVec.ofNat 64 b.toNat) = isDimacsDigit b := by
  have hb := Nat.lt_trans b.toNat_lt (by decide : 256 < 2 ^ 64)
  apply Bool.eq_iff_iff.mpr
  rw [Dimacs.isDimacsDigit_iff_toNat]
  unfold isDigitWord
  simp only [Bool.and_eq_true, BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb,
    show (48 : BitVec 64).toNat = 48 from rfl, show (57 : BitVec 64).toNat = 57 from rfl,
    decide_eq_true_eq]

theorem cursor_lt_iff {base : BitVec 64} {i n : Nat}
    (hfit : base.toNat + n < 2 ^ 64) (hi : i ≤ n) :
    (base + BitVec.ofNat 64 i).toNat < (base + BitVec.ofNat 64 n).toNat ↔ i < n := by
  rw [bv_add_ofNat_toNat (Nat.lt_of_le_of_lt (Nat.add_le_add_left hi _) hfit),
    bv_add_ofNat_toNat hfit]
  exact Nat.add_lt_add_iff_left

theorem cursor_le_rev_iff {base : BitVec 64} {i n : Nat}
    (hfit : base.toNat + n < 2 ^ 64) (hi : i ≤ n) :
    (base + BitVec.ofNat 64 n).toNat ≤ (base + BitVec.ofNat 64 i).toNat ↔ i = n := by
  rw [bv_add_ofNat_toNat (Nat.lt_of_le_of_lt (Nat.add_le_add_left hi _) hfit),
    bv_add_ofNat_toNat hfit, Nat.add_le_add_iff_left]
  exact ⟨fun h => Nat.le_antisymm hi h, fun h => h ▸ Nat.le_refl _⟩

theorem cursor_sub_eq {base : BitVec 64} {i n : Nat}
    (hfit : base.toNat + n < 2 ^ 64) (hi : i ≤ n) :
    (base + BitVec.ofNat 64 n) - (base + BitVec.ofNat 64 i) = BitVec.ofNat 64 (n - i) := by
  have hi_fit := Nat.lt_of_le_of_lt (Nat.add_le_add_left hi _) hfit
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le (by
      rw [BitVec.le_def, bv_add_ofNat_toNat hi_fit, bv_add_ofNat_toNat hfit]
      exact Nat.add_le_add_left hi _),
    bv_add_ofNat_toNat hfit, bv_add_ofNat_toNat hi_fit,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _)
      (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hfit))]
  exact Nat.add_sub_add_left _ _ _

theorem bv32_u8_eq {b k : UInt8} :
    (BitVec.ofNat 8 b.toNat).setWidth 32 = (BitVec.ofNat 8 k.toNat).setWidth 32 ↔ b = k := by
  constructor
  · intro h
    have ht := congrArg BitVec.toNat h
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt b.toNat_lt, Nat.mod_eq_of_lt k.toNat_lt,
      Nat.mod_eq_of_lt (Nat.lt_trans b.toNat_lt (by decide : 256 < 2 ^ 32)),
      Nat.mod_eq_of_lt (Nat.lt_trans k.toNat_lt (by decide : 256 < 2 ^ 32))] at ht
    exact UInt8.toNat_inj.mp ht
  · rintro rfl; rfl

private theorem u8_sext32_toInt (b : UInt8) :
    ((BitVec.ofNat 8 b.toNat).signExtend 32).toInt =
      if b.toNat < 128 then (b.toNat : Int) else (b.toNat : Int) - 256 := by
  have hmul : (2 * b.toNat < 256) ↔ b.toNat < 128 :=
    Nat.mul_lt_mul_left (a := 2) (b := b.toNat) (c := 128) (by decide)
  rw [BitVec.toInt_signExtend_of_le (by decide : 8 ≤ 32)]
  unfold BitVec.toInt
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt b.toNat_lt, show (2 ^ 8 : Nat) = 256 from rfl,
    hmul]
  rfl

private theorem u8_sub256_neg (b : UInt8) : (b.toNat : Int) - 256 < 0 :=
  Int.lt_of_add_lt_add_right (show (b.toNat : Int) - 256 + 256 < 0 + 256 by
    rw [Int.sub_add_cancel, Int.zero_add]; exact Int.ofNat_lt.mpr b.toNat_lt)

theorem i8_sext32_sgt_zero (b : UInt8) :
    (0#32).slt ((BitVec.ofNat 8 b.toNat).signExtend 32) = i8BytePos b := by
  unfold BitVec.slt i8BytePos
  rw [u8_sext32_toInt b, show (0#32).toInt = 0 from rfl]
  by_cases h128 : b.toNat < 128
  · simp only [h128, ↓reduceIte, decide_true, Bool.and_true,
      show (0 : Int) < (b.toNat : Int) ↔ 0 < b.toNat from Int.ofNat_lt (n := 0)]
  · simp only [h128, ↓reduceIte, decide_false, Bool.and_false,
      decide_eq_false (Int.not_lt.mpr (Int.le_of_lt (u8_sub256_neg b)))]

theorem i8_sext32_slt_zero (b : UInt8) :
    ((BitVec.ofNat 8 b.toNat).signExtend 32).slt 0#32 = i8ByteNeg b := by
  unfold BitVec.slt i8ByteNeg
  rw [u8_sext32_toInt b, show (0#32).toInt = 0 from rfl]
  by_cases h128 : b.toNat < 128
  · simp only [h128, ↓reduceIte,
      decide_eq_false (Int.not_lt.mpr (Int.natCast_nonneg b.toNat)),
      decide_eq_false (Nat.not_le_of_lt h128)]
  · simp only [h128, ↓reduceIte, decide_eq_true (u8_sub256_neg b),
      decide_eq_true (Nat.le_of_not_lt h128)]

theorem mkLit_lt_two_mul (sgn : Bool) {v m : Nat} (h1 : 1 ≤ v) (hm : v ≤ m) :
    mkLit (v - 1) sgn < 2 * m := by
  cases v with
  | zero => cases h1
  | succ k =>
    cases sgn <;> simp only [mkLit, Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel]
    · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self (2 * k + 1)) (Nat.mul_le_mul_left 2 hm)
    · exact Nat.lt_of_lt_of_le (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_succ_self _))
        (Nat.mul_le_mul_left 2 hm)

theorem nextLitPure_endClause_length_lt {mv : Nat} {bs rest : List UInt8}
    (h : nextLitPure mv bs = .endClause rest) : rest.length < bs.length := by
  unfold nextLitPure at h; have hsw_len := Dimacs.skipWsComments_length_le bs
  cases hsw : skipWsComments bs with
  | nil => rw [hsw] at h; cases h
  | cons b tail =>
    rw [hsw] at h hsw_len
    by_cases hb : b = 45
    · simp only [hb, beq_self_eq_true, ↓reduceIte] at h
      rcases hpn : parseNat tail with _ | ⟨v, rest'⟩ <;> rw [hpn] at h; · cases h
      dsimp only at h; split at h <;> cases h
    · simp only [beq_eq_false_iff_ne.mpr hb, Bool.false_eq_true, ↓reduceIte] at h
      rcases hpn : parseNat (b :: tail) with _ | ⟨_ | k, rest'⟩ <;> rw [hpn] at h
      · cases h
      · cases NextLitRes.endClause.inj h
        exact Nat.lt_of_lt_of_le (Dimacs.parseNat_length_lt hpn) hsw_len
      · by_cases hle : k + 1 ≤ mv <;> simp [hle] at h

theorem nextLitPure_lit_bounds {mv l : Nat} {bs rest : List UInt8}
    (h : nextLitPure mv bs = .lit l rest) :
    l < 2 * mv ∧ l < 2 * dimacsBound ∧ rest.length < bs.length := by
  unfold nextLitPure at h; have hsw_len := Dimacs.skipWsComments_length_le bs
  cases hsw : skipWsComments bs with
  | nil => rw [hsw] at h; cases h
  | cons b tail =>
    rw [hsw] at h hsw_len
    by_cases hb : b = 45
    · simp only [hb, beq_self_eq_true, ↓reduceIte] at h
      rcases hpn : parseNat tail with _ | ⟨v, rest'⟩ <;> rw [hpn] at h; · cases h
      dsimp only at h; split at h <;> rename_i hc
      · rcases NextLitRes.lit.inj h with ⟨rfl, rfl⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        exact ⟨mkLit_lt_two_mul false hc.1 hc.2,
          mkLit_lt_two_mul false hc.1 (Nat.le_of_lt (Dimacs.parseNat_lt_bound hpn)),
          Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt (Dimacs.parseNat_length_lt hpn)) hsw_len⟩
      · cases h
    · simp only [beq_eq_false_iff_ne.mpr hb, Bool.false_eq_true, ↓reduceIte] at h
      rcases hpn : parseNat (b :: tail) with _ | ⟨_ | k, rest'⟩ <;> rw [hpn] at h
      · cases h
      · cases h
      · by_cases hle : k + 1 ≤ mv
        · simp only [hle, ↓reduceIte, NextLitRes.lit.injEq] at h; rcases h with ⟨rfl, rfl⟩
          exact ⟨mkLit_lt_two_mul true (Nat.succ_pos k) hle,
            mkLit_lt_two_mul true (Nat.succ_pos k) (Nat.le_of_lt (Dimacs.parseNat_lt_bound hpn)),
            Nat.lt_of_lt_of_le (Dimacs.parseNat_length_lt hpn) hsw_len⟩
        · simp [hle] at h

/-- Exact one-step equivalence between `LratBytes.parseClauseAux` and `nextLitPure`. -/
theorem parseClauseAux_eq_nextLitPure (fuel mv : Nat) (acc : List (Literal Nat))
    (bs : List UInt8) :
    parseClauseAux (fuel + 1) mv acc bs =
      match nextLitPure mv bs with
      | .err => none
      | .endClause rest' => some (CNF.Clause.ofLiterals acc.reverse, rest')
      | .lit l rest' => parseClauseAux fuel mv (kissatLitToDimacsLiteral l :: acc) rest' := by
  cases hsw : skipWsComments bs with
  | nil => rw [Dimacs.parseClauseAux_succ_nil hsw]; simp only [nextLitPure, hsw]
  | cons b tail =>
    by_cases hb : b = 45
    · subst hb; rw [Dimacs.parseClauseAux_succ_45 hsw]
      simp only [nextLitPure, hsw, beq_self_eq_true, ↓reduceIte]
      rcases hpn : parseNat tail with _ | ⟨v, rest'⟩; · rfl
      change (if 1 ≤ v && v ≤ mv then _ else none) = _
      by_cases hcond : (1 ≤ v && v ≤ mv) = true
      · simp only [hcond, ↓reduceIte]; simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        cases v with
        | zero => cases hcond.1
        | succ k => simp [kissatLitToDimacsLiteral]
      · simp only [Bool.eq_false_iff.mpr hcond, Bool.false_eq_true, ↓reduceIte]
    · rw [Dimacs.parseClauseAux_succ_pos hsw hb]
      simp only [nextLitPure, hsw, beq_eq_false_iff_ne.mpr hb, Bool.false_eq_true, ↓reduceIte]
      rcases hpn : parseNat (b :: tail) with _ | ⟨_ | k, rest'⟩
      · rfl
      · rfl
      · change (if 1 ≤ k + 1 && k + 1 ≤ mv then _ else none) = _
        by_cases hle : k + 1 ≤ mv
        · simp only [hle, Nat.succ_le_succ_iff, Nat.zero_le, Bool.true_and,
            Nat.add_sub_cancel, decide_true, ↓reduceIte,
            show kissatLitToDimacsLiteral (mkLit k true) = (k + 1, true) by
              simp [kissatLitToDimacsLiteral]]
        · simp only [hle, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]

theorem evalLitVals_implies_model {mv l : Nat} {valsBytes : List UInt8}
    (hlt : l < 2 * mv) (h : evalLitVals valsBytes l = true) :
    evalVar (modelOfVals mv valsBytes) (kissatLitToDimacsLiteral l).1 =
      (kissatLitToDimacsLiteral l).2 := by
  have hvlt : litVar l < mv := Nat.div_lt_of_lt_mul (Nat.mul_comm 2 mv ▸ hlt)
  have hev : evalVar (modelOfVals mv valsBytes) (litVar l + 1) =
      i8BytePos (valsBytes.getD (2 * litVar l) 0) := by simp [evalVar, modelOfVals, hvlt]
  unfold evalLitVals at h; simp only [kissatLitToDimacsLiteral, hev]
  cases hs : litSign l
  · rw [hs] at h; simpa using h
  · rw [hs] at h; dsimp only [↓reduceIte, Bool.not_true] at h ⊢
    apply Bool.eq_false_iff.mpr; intro hp; unfold i8BytePos at hp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    exact Nat.not_lt_of_ge (of_decide_eq_true h) hp.2

theorem checkClauseValsAux_fuel_irrel {f1 f2 mv : Nat} {valsBytes : List UInt8} {sat : Bool}
    {bs : List UInt8} (h1 : bs.length < f1) (h2 : bs.length < f2) :
    checkClauseValsAux f1 mv valsBytes sat bs = checkClauseValsAux f2 mv valsBytes sat bs := by
  induction f1 generalizing f2 sat bs with
  | zero => exact absurd h1 (Nat.not_lt_zero _)
  | succ f1 ih =>
    cases f2 with
    | zero => exact absurd h2 (Nat.not_lt_zero _)
    | succ f2 =>
      unfold checkClauseValsAux
      cases hn : nextLitPure mv bs with
      | err | endClause _ => rfl
      | lit l rest =>
        have ⟨_, _, hlt⟩ := nextLitPure_lit_bounds hn
        exact ih (Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ h1))
          (Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ h2))

theorem nextLitPure_of_skip_nil {mv : Nat} {bs : List UInt8} (h : skipWsComments bs = []) :
    nextLitPure mv bs = .err := by unfold nextLitPure; rw [h]
theorem nextLitPure_of_skip_45 {mv : Nat} {bs tail : List UInt8}
    (h : skipWsComments bs = 45 :: tail) :
    nextLitPure mv bs = match parseNat tail with
      | none => .err
      | some (v, r) => if 1 ≤ v && v ≤ mv then .lit (mkLit (v - 1) false) r else .err := by
  unfold nextLitPure; rw [h]; rfl
theorem nextLitPure_of_skip_pos {mv : Nat} {bs tail : List UInt8} {b : UInt8}
    (h : skipWsComments bs = b :: tail) (hb : b ≠ 45) :
    nextLitPure mv bs = match parseNat (b :: tail) with
      | none => .err | some (0, r) => .endClause r
      | some (v, r) => if v ≤ mv then .lit (mkLit (v - 1) true) r else .err := by
  unfold nextLitPure; rw [h]; simp only [beq_eq_false_iff_ne.mpr hb, Bool.false_eq_true, ↓reduceIte]
theorem checkClauseValsAux_succ (fuel mv : Nat) (vb : List UInt8) (sat : Bool) (bs : List UInt8) :
    checkClauseValsAux (fuel + 1) mv vb sat bs = match nextLitPure mv bs with
      | .err => none | .endClause r => some (sat, r)
      | .lit l r => checkClauseValsAux fuel mv vb (sat || evalLitVals vb l) r := rfl
theorem checkClausesVals_zero (mv : Nat) (vb bs : List UInt8) :
    checkClausesVals mv vb 0 bs = (skipWsComments bs).isEmpty := rfl
theorem checkClausesVals_succ (mv : Nat) (vb : List UInt8) (k : Nat) (bs : List UInt8) :
    checkClausesVals mv vb (k + 1) bs = match checkClauseValsAux (bs.length + 1) mv vb false bs with
      | some (true, r) => checkClausesVals mv vb k r | _ => false := rfl
theorem runKissatCheckModel_none {cnfBytes valsBytes : List UInt8} {mv_max : Nat}
    (h : parseHeader cnfBytes = none) :
    runKissatCheckModel cnfBytes valsBytes mv_max = false := by unfold runKissatCheckModel; rw [h]
theorem runKissatCheckModel_some {cnfBytes valsBytes rest : List UInt8} {mv nc mv_max : Nat}
    (h : parseHeader cnfBytes = some (mv, nc, rest)) :
    runKissatCheckModel cnfBytes valsBytes mv_max =
      if mv > mv_max then false else checkClausesVals mv valsBytes nc rest := by
  unfold runKissatCheckModel; rw [h]

private theorem checkClauseValsAux_sound {fuel mv : Nat} {valsBytes : List UInt8} {sat sat' : Bool}
    {acc : List (Literal Nat)} {bs rest : List UInt8}
    (hsat : sat = true → ∃ lit ∈ acc, evalVar (modelOfVals mv valsBytes) lit.1 = lit.2)
    (h : checkClauseValsAux fuel mv valsBytes sat bs = some (sat', rest)) :
    ∃ cl, parseClauseAux fuel mv acc bs = some (cl, rest) ∧
      (sat' = true → cl.Sat (evalVar (modelOfVals mv valsBytes))) := by
  induction fuel generalizing sat acc bs with
  | zero => nomatch h
  | succ fuel ih =>
    rw [checkClauseValsAux_succ] at h; rw [parseClauseAux_eq_nextLitPure]
    cases hn : nextLitPure mv bs with
    | err => rw [hn] at h; cases h
    | endClause rest' =>
      rw [hn] at h; rcases Prod.mk.inj (Option.some.inj h) with ⟨rfl, rfl⟩
      refine ⟨CNF.Clause.ofLiterals acc.reverse, rfl, fun ht => ?_⟩
      obtain ⟨lit, hmem, heq⟩ := hsat ht
      rw [CNF.Clause.sat_iff_exists_mem_eq]
      exact ⟨lit, by rw [← CNF.Clause.mem_literals_iff]; simp [hmem], heq⟩
    | lit l rest' =>
      rw [hn] at h; have ⟨hlt, _, _⟩ := nextLitPure_lit_bounds hn
      refine ih (fun ht => ?_) h
      rcases Bool.or_eq_true _ _ |>.mp ht with h1 | h2
      · obtain ⟨lit, hmem, heq⟩ := hsat h1; exact ⟨lit, List.mem_cons_of_mem _ hmem, heq⟩
      · exact ⟨kissatLitToDimacsLiteral l, List.mem_cons_self, evalLitVals_implies_model hlt h2⟩

private theorem checkClausesVals_sound {mv k : Nat} {valsBytes bs : List UInt8}
    {accCnf : CNF Nat}
    (hacc : accCnf.Sat (evalVar (modelOfVals mv valsBytes)))
    (h : checkClausesVals mv valsBytes k bs = true) :
    ∃ cnf, parseClauses mv k accCnf bs = some cnf ∧
      cnf.Sat (evalVar (modelOfVals mv valsBytes)) := by
  induction k generalizing accCnf bs with
  | zero =>
    rw [checkClausesVals_zero] at h; refine ⟨accCnf, ?_, hacc⟩
    rw [Dimacs.parseClauses_zero]
    simp only [show (Dimacs.skipWsComments bs).isEmpty = true from h, ↓reduceIte]
  | succ k ih =>
    rw [checkClausesVals_succ] at h
    cases hc : checkClauseValsAux (bs.length + 1) mv valsBytes false bs with
    | none => rw [hc] at h; cases h
    | some p =>
      rcases p with ⟨_ | _, rest⟩
      · rw [hc] at h; cases h
      · rw [hc] at h
        obtain ⟨cl, hcl, hcl_sat⟩ := checkClauseValsAux_sound (acc := []) (by simp) hc
        obtain ⟨cnf, hpc', hsat'⟩ := ih (CNF.sat_add.mpr ⟨hcl_sat rfl, hacc⟩) h
        exact ⟨cnf,
          by rw [Dimacs.parseClauses_succ, show Dimacs.parseClause mv bs = _ from hcl]; exact hpc',
          hsat'⟩

/-- Pure soundness of `runKissatCheckModel`, bridging `LratBytes.parseDimacs` directly to
`Ref.Base.checkModel_sound`. -/
theorem runKissatCheckModel_sound {cnfBytes valsBytes : List UInt8} {mv_max : Nat}
    (h : runKissatCheckModel cnfBytes valsBytes mv_max = true) :
    ∃ cnf mv, parseDimacs cnfBytes = some cnf ∧
      checkModel cnf (modelOfVals mv valsBytes) = true ∧
      ¬ cnf.Unsat ∧ ∃ α, cnf.Sat α := by
  rcases hh : parseHeader cnfBytes with _ | ⟨mv, nc, rest⟩
  · rw [runKissatCheckModel_none hh] at h; cases h
  · rw [runKissatCheckModel_some hh] at h; split at h
    · cases h
    · obtain ⟨cnf, hcls, hsat⟩ := checkClausesVals_sound (accCnf := CNF.empty) (by simp) h
      have hcm := (checkModel_iff_sat cnf (modelOfVals mv valsBytes)).mpr hsat
      have hsound := checkModel_sound hcm
      exact ⟨cnf, mv, by unfold parseDimacs; rw [hh]; exact hcls, hcm, hsound.1, hsound.2⟩

/-! ## 3. `Func.wp` proofs for scanner primitives (`is_ws`, `is_digit`, `skip_*`, `read_nat`) -/

local fc_recipe! d_load_ws (hld hWs hT hF) := "
  refine wp_load_step $hld ?_
  c0_hsteps_nogrp; rw [setWidth64_ofNat8]
  c0_hcall $hWs; dsimp only [kissatIsWsSpec]; rw [isWsWord_ofUInt8]
  fbranch $hT $hF
"

local fc_recipe! d_load_dig (hld hDig hT hF) := "
  refine wp_load_step $hld ?_
  c0_hsteps_nogrp; rw [setWidth64_ofNat8]
  c0_hcall $hDig; dsimp only [kissatIsDigitSpec]; rw [isDigitWord_ofUInt8]
  fbranch $hT $hF
"

private theorem acc10_lt_pow64 {acc d : Nat} (hacc : acc < dimacsBound) (hd : d < 10) :
    acc * 10 + d < 2 ^ 64 :=
  Nat.lt_trans (Nat.add_lt_add (Nat.mul_lt_mul_of_pos_right hacc (by decide)) hd) (by decide)

theorem kissat_is_ws_wp (Γ : Env) :
    ∀ args m Q X, kissatIsWsSpec args m Q X → Func.wp Γ kissat_is_ws_body args m Q X := by
  rintro ⟨b, ⟨⟩⟩ m Q X hQ
  unfold Func.wp kissat_is_ws_body; dsimp only [kissatIsWsSpec] at hQ
  sym =>
    fsteps
    · tactic =>
        have hw : isWsWord b = true := by
          unfold isWsWord; simp only [Bool.or_eq_true, beq_iff_eq]; exact Or.inl ‹_›
        rwa [hw] at hQ
    · tactic =>
        have hw : isWsWord b = true := by
          unfold isWsWord BitVec.ule
          simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
          exact Or.inr ⟨‹_›, ‹_›⟩
        rwa [hw] at hQ
    all_goals tactic =>
      have hw : isWsWord b = false := by
        unfold isWsWord BitVec.ule
        simp only [Bool.or_eq_false_iff, Bool.and_eq_false_imp, beq_eq_false_iff_ne,
          decide_eq_true_eq, decide_eq_false_iff_not]
        exact ⟨‹_›, fun h => by first | assumption | exact absurd h ‹_›⟩
      rwa [hw] at hQ

theorem kissat_is_digit_wp (Γ : Env) :
    ∀ args m Q X, kissatIsDigitSpec args m Q X → Func.wp Γ kissat_is_digit_body args m Q X := by
  rintro ⟨b, ⟨⟩⟩ m Q X hQ
  unfold Func.wp kissat_is_digit_body; dsimp only [kissatIsDigitSpec] at hQ
  sym =>
    fsteps
    · tactic =>
        have hd : isDigitWord b = true := by
          unfold isDigitWord BitVec.ule
          simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨‹_›, ‹_›⟩
        rwa [hd] at hQ
    all_goals tactic =>
      have hd : isDigitWord b = false := by
        unfold isDigitWord BitVec.ule
        simp only [Bool.and_eq_false_imp, decide_eq_true_eq, decide_eq_false_iff_not]
        exact fun h => by first | assumption | exact absurd h ‹_›
      rwa [hd] at hQ

theorem kissat_skip_ws_comments_wp (Γ : Env)
    (hWs : ∀ args m Q X, kissatIsWsSpec args m Q X → Γ "kissat_is_ws" [i64] [.bool] args m Q X) :
    ∀ args m Q X, kissatSkipWsCommentsSpec args m Q X →
      Func.wp Γ kissat_skip_ws_comments_body args m Q X := by
  rintro ⟨p, cend, ⟨⟩⟩ m Q X ⟨cnf_ptr, bs, i0, R, rfl, rfl, hfit, hi0, hm, hQ⟩
  unfold Func.wp kissat_skip_ws_comments_body
  have hb64 : bs.length ≤ 2 ^ 64 := Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hfit)
  have hld_at : ∀ {i : Nat} (hlt : i < bs.length),
      loadVal m i8 (cnf_ptr + BitVec.ofNat 64 i) = some (BitVec.ofNat 8 bs[i].toNat) :=
    fun hlt => load_bytes_at hlt hb64 hm
  clear hm
  refine wp_loop_break_group
    (fun (res_v, ()) m' => ∃ j, i0 ≤ j ∧ j ≤ bs.length ∧
      bs.drop j = skipWsComments (bs.drop i0) ∧ res_v = cnf_ptr + BitVec.ofNat 64 j ∧ m' = m)
    (fun r (p_v, ()) m' => ∃ i, i0 ≤ i ∧ i ≤ bs.length ∧ r = bs.length - i ∧
      skipWsCommentsAux false (bs.drop i) = skipWsComments (bs.drop i0) ∧
      p_v = cnf_ptr + BitVec.ofNat 64 i ∧ m' = m) ?_ ?_ ?_
  · rintro _ ⟨res_v, ⟨⟩⟩ _ ⟨j, hj1, hj2, hdrop, rfl, rfl⟩
    c0_hsteps_nogrp; exact hQ j hj1 hj2 hdrop
  · rintro B L r ⟨p_v, ⟨⟩⟩ m' hB ih ⟨i, hi1, hi2, rfl, hinv, rfl, hm'⟩
    subst m'; c0_hstep; fbranch hlt_bv hnlt_bv
    · have hlt : i < bs.length := (cursor_lt_iff hfit hi2).mp hlt_bv
      have hd_i := List.drop_eq_getElem_cons hlt
      refine wp_load_step (hld_at hlt) ?_; c0_hsteps_nogrp; rw [setWidth64_ofNat8]
      refine wp_join_group
        (fun (p_next, ()) m2 => ∃ i', i < i' ∧ i' ≤ bs.length ∧
          skipWsCommentsAux false (bs.drop i') = skipWsComments (bs.drop i0) ∧
          p_next = cnf_ptr + BitVec.ofNat 64 i' ∧ m2 = m) ?_ ?_
      · rintro _ ⟨p_next, ⟨⟩⟩ m2 ⟨i', hi'1, hi'2, hinv', rfl, hm2⟩
        subst m2; c0_hsteps_nogrp
        exact ih (bs.length - i') _ m (Nat.sub_lt_sub_left hlt hi'1)
          ⟨i', Nat.le_of_lt (Nat.lt_of_le_of_lt hi1 hi'1), hi'2, rfl, hinv', rfl, rfl⟩
      · intro Jif hJif
        c0_hcall hWs; dsimp only [kissatIsWsSpec]; rw [isWsWord_ofUInt8]; fbranch hws hnws
        · c0_hsteps_nogrp; rw [ptr_step_1]
          exact hJif _ m ⟨i + 1, Nat.lt_succ_self i, hlt,
            by rw [hd_i, Dimacs.skipWsCommentsAux_false_cons] at hinv
               simpa [show Dimacs.isDimacsWs bs[i] = true from hws] using hinv, rfl, rfl⟩
        · fbranch h99 hn99
          · have hb99 : bs[i] = 99 := (bv64_u8_eq (k := 99)).mp h99
            have hinv_c : skipWsCommentsAux true (bs.drop (i + 1)) =
                skipWsComments (bs.drop i0) := by
              rw [hd_i, Dimacs.skipWsCommentsAux_false_cons, hb99] at hinv
              simpa [show Dimacs.isDimacsWs 99 = false by decide] using hinv
            c0_hsteps_nogrp; rw [ptr_step_1]
            refine wp_loop_break_group
              (fun (q_v, ()) m2 => ∃ i', i < i' ∧ i' ≤ bs.length ∧
                skipWsCommentsAux false (bs.drop i') = skipWsComments (bs.drop i0) ∧
                q_v = cnf_ptr + BitVec.ofNat 64 i' ∧ m2 = m)
              (fun r2 (q_v, ()) m2 => ∃ k, i + 1 ≤ k ∧ k ≤ bs.length ∧ r2 = bs.length - k ∧
                skipWsCommentsAux true (bs.drop k) = skipWsComments (bs.drop i0) ∧
                q_v = cnf_ptr + BitVec.ofNat 64 k ∧ m2 = m) ?_ ?_ ?_
            · rintro _ ⟨q_v, ⟨⟩⟩ _ hpost; c0_hsteps_nogrp; exact hJif _ _ hpost
            · rintro B2 L2 r2 ⟨q_v, ⟨⟩⟩ m2 hB2 ih2 ⟨k, hk1, hk2, rfl, hinv2, rfl, hm2⟩
              subst m2; c0_hstep; fbranch hklt_bv hnklt_bv
              · have hklt : k < bs.length := (cursor_lt_iff hfit hk2).mp hklt_bv
                have hd_k := List.drop_eq_getElem_cons hklt
                refine wp_load_step (hld_at hklt) ?_
                c0_hstep; c0_hstep; rw [setWidth64_ofNat8, ptr_step_1]; fbranch h10 hn10
                · have hc10 : bs[k] = 10 := (bv64_u8_eq (k := 10)).mp h10
                  c0_hsteps_nogrp
                  exact hB2 _ m ⟨k + 1, Nat.lt_succ_of_le (Nat.le_of_lt hk1), hklt,
                    by rw [hd_k, Dimacs.skipWsCommentsAux_true_cons] at hinv2
                       simpa [hc10] using hinv2, rfl, rfl⟩
                · have hc10 : bs[k] ≠ 10 := fun h => hn10 ((bv64_u8_eq (k := 10)).mpr h)
                  c0_hsteps_nogrp
                  exact ih2 (bs.length - (k + 1)) _ m (Nat.sub_succ_lt_self _ _ hklt)
                    ⟨k + 1, Nat.le_succ_of_le hk1, hklt, rfl,
                      by rw [hd_k, Dimacs.skipWsCommentsAux_true_cons] at hinv2
                         simpa [hc10] using hinv2, rfl, rfl⟩
              · cases (cursor_le_rev_iff hfit hk2).mp hnklt_bv
                rw [List.drop_length, Dimacs.skipWsCommentsAux_true_nil] at hinv2; c0_hsteps_nogrp
                exact hB2 _ m ⟨bs.length, hk1, Nat.le_refl _, by rw [List.drop_length]; exact hinv2,
                  rfl, rfl⟩
            · intro B2 L2 _ hL2; c0_hsteps_nogrp
              exact hL2 (bs.length - (i + 1)) _ m ⟨i + 1, Nat.le_refl _, hlt, rfl, hinv_c, rfl, rfl⟩
          · have hb99 : (bs[i] == 99) = false :=
              beq_eq_false_iff_ne.mpr (fun h => hn99 ((bv64_u8_eq (k := 99)).mpr h))
            c0_hsteps_nogrp
            exact hB _ m ⟨i, hi1, hi2,
              by rw [hd_i, Dimacs.skipWsCommentsAux_false_cons,
                   show Dimacs.isDimacsWs bs[i] = false from hnws, hb99] at hinv
                 simpa [← hd_i] using hinv, rfl, rfl⟩
    · cases (cursor_le_rev_iff hfit hi2).mp hnlt_bv
      rw [List.drop_length, Dimacs.skipWsCommentsAux_false_nil] at hinv; c0_hsteps_nogrp
      exact hB _ m ⟨bs.length, hi1, Nat.le_refl _, by rw [List.drop_length]; exact hinv, rfl, rfl⟩
  · intro B L _ hL; c0_hsteps_nogrp
    exact hL (bs.length - i0) _ m ⟨i0, Nat.le_refl _, hi0, rfl, rfl, rfl, rfl⟩

theorem kissat_skip_ws1_wp (Γ : Env)
    (hWs : ∀ args m Q X, kissatIsWsSpec args m Q X → Γ "kissat_is_ws" [i64] [.bool] args m Q X) :
    ∀ args m Q X, kissatSkipWs1Spec args m Q X →
      Func.wp Γ kissat_skip_ws1_body args m Q X := by
  rintro ⟨cend, d, ⟨⟩⟩ m Q X ⟨cnf_ptr, mv, nc, val, bs, i0, R, rfl, hfit, hi0, hm, hQ⟩
  have hb64 : bs.length ≤ 2 ^ 64 := Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hfit)
  change hdrMem cnf_ptr d bs R mv nc (cnf_ptr + BitVec.ofNat 64 i0) val m at hm
  have hret_none : skipWs1 (bs.drop i0) = none → Q (false, ()) m := fun hn => by
    rw [hn] at hQ; exact hQ
  c0_hsteps_nogrp; refine wp_load_step (load_d_cur hm) ?_; fbranch hge hlt_bv
  · cases (cursor_le_rev_iff hfit hi0).mp hge
    c0_hsteps_nogrp; exact hret_none (by rw [List.drop_length, Dimacs.skipWs1_nil])
  · have hlt0 : i0 < bs.length := (cursor_lt_iff hfit hi0).mp hlt_bv
    have hd0 := List.drop_eq_getElem_cons hlt0
    frecipe d_load_ws (load_cnf_byte hlt0 hb64 hm) hWs hws0 hnws0
    · have hsw1 : skipWs1 (bs.drop i0) = some (skipWs (bs.drop (i0 + 1))) := by
        rw [hd0, Dimacs.skipWs1_cons]; simp only [hws0, ↓reduceIte]
      rw [hsw1] at hQ; dsimp only at hQ; c0_hsteps_nogrp; rw [ptr_step_1]
      refine wp_loop_break_group
        (fun (res_v, ()) m' => ∃ j, i0 < j ∧ j ≤ bs.length ∧
          bs.drop j = skipWs (bs.drop (i0 + 1)) ∧ res_v = cnf_ptr + BitVec.ofNat 64 j ∧ m' = m)
        (fun r (p_v, ()) m' => ∃ i, i0 < i ∧ i ≤ bs.length ∧ r = bs.length - i ∧
          skipWs (bs.drop i) = skipWs (bs.drop (i0 + 1)) ∧
          p_v = cnf_ptr + BitVec.ofNat 64 i ∧ m' = m) ?_ ?_ ?_
      · rintro _ ⟨res_v, ⟨⟩⟩ m' ⟨j, hj1, hj2, hdrop, rfl, hm'⟩
        subst m'; c0_hsteps_nogrp
        refine wp_store_step (store_d_cur (cnf_ptr + BitVec.ofNat 64 j) hm) fun hm1 => ?_
        c0_hsteps_nogrp; exact hQ j _ hj1 hj2 hdrop hm1
      · rintro B L r ⟨p_v, ⟨⟩⟩ m' hB ih ⟨i, hi1, hi2, rfl, hinv, rfl, hm'⟩
        subst m'; c0_hstep; fbranch hlt_i hnlt_i
        · have hlt : i < bs.length := (cursor_lt_iff hfit hi2).mp hlt_i
          have hd_i := List.drop_eq_getElem_cons hlt
          frecipe d_load_ws (load_cnf_byte hlt hb64 hm) hWs hws hnws
          · c0_hsteps_nogrp; rw [ptr_step_1]
            exact ih (bs.length - (i + 1)) _ m (Nat.sub_succ_lt_self _ _ hlt)
              ⟨i + 1, Nat.lt_succ_of_lt hi1, hlt, rfl,
                by rw [hd_i, Dimacs.skipWs_cons] at hinv
                   simpa [show Dimacs.isDimacsWs bs[i] = true from hws] using hinv, rfl, rfl⟩
          · c0_hsteps_nogrp
            exact hB _ m ⟨i, hi1, hi2,
              by rw [hd_i, Dimacs.skipWs_cons,
                   show Dimacs.isDimacsWs bs[i] = false from hnws] at hinv
                 simpa [← hd_i] using hinv, rfl, rfl⟩
        · cases (cursor_le_rev_iff hfit hi2).mp hnlt_i
          rw [List.drop_length, Dimacs.skipWs_nil] at hinv; c0_hsteps_nogrp
          exact hB _ m ⟨bs.length, hi1, Nat.le_refl _,
            by rw [List.drop_length]; exact hinv, rfl, rfl⟩
      · intro B L _ hL; c0_hsteps_nogrp
        exact hL (bs.length - (i0 + 1)) _ m ⟨i0 + 1, Nat.lt_succ_self i0, hlt0, rfl, rfl, rfl, rfl⟩
    · c0_hsteps_nogrp
      exact hret_none (by
        rw [hd0, Dimacs.skipWs1_cons]; simp only [hnws0, Bool.false_eq_true, ↓reduceIte])

theorem kissat_read_nat_wp (Γ : Env)
    (hDig : ∀ args m Q X, kissatIsDigitSpec args m Q X →
      Γ "kissat_is_digit" [i64] [.bool] args m Q X)
    (hWs : ∀ args m Q X, kissatIsWsSpec args m Q X →
      Γ "kissat_is_ws" [i64] [.bool] args m Q X) :
    ∀ args m Q X, kissatReadNatSpec args m Q X →
      Func.wp Γ kissat_read_nat_body args m Q X := by
  rintro ⟨cend, d, ⟨⟩⟩ m Q X ⟨cnf_ptr, mv, nc, val, bs, i0, R, rfl, hfit, hi0, hm, hQ⟩
  have hb64 : bs.length ≤ 2 ^ 64 := Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hfit)
  change hdrMem cnf_ptr d bs R mv nc (cnf_ptr + BitVec.ofNat 64 i0) val m at hm
  have hret_none : parseNat (bs.drop i0) = none → Q (false, ()) m := fun hn => by
    rw [hn] at hQ; exact hQ
  c0_hsteps_nogrp; refine wp_load_step (load_d_cur hm) ?_; fbranch hge hlt_bv
  · cases (cursor_le_rev_iff hfit hi0).mp hge
    c0_hsteps_nogrp; exact hret_none (by rw [List.drop_length, Dimacs.parseNat_nil])
  · have hlt0 : i0 < bs.length := (cursor_lt_iff hfit hi0).mp hlt_bv
    have hd0 := List.drop_eq_getElem_cons hlt0
    frecipe d_load_dig (load_cnf_byte hlt0 hb64 hm) hDig hdig0 hndig0
    · obtain ⟨_, hdig0_lt, hd0_bv⟩ := Dimacs.digit_bounds hdig0
      have hp0 : parseNat (bs.drop i0) = parseDigitsAux (bs[i0].toNat - 48) (bs.drop (i0 + 1)) := by
        rw [hd0, Dimacs.parseNat_cons]; simp only [hdig0, ↓reduceIte]
      c0_hsteps_nogrp; rw [hd0_bv, ptr_step_1]
      refine wp_loop_break_group
        (fun (p_v, acc_v, ()) m' => ∃ v j rest,
          parseNat (bs.drop i0) = some (v, rest) ∧ v < dimacsBound ∧
          i0 < j ∧ j ≤ bs.length ∧ bs.drop j = rest ∧
          p_v = cnf_ptr + BitVec.ofNat 64 j ∧ acc_v = BitVec.ofNat 64 v ∧ m' = m)
        (fun r (p_v, acc_v, ()) m' => ∃ i acc,
          i0 < i ∧ i ≤ bs.length ∧ r = bs.length - i ∧ acc < dimacsBound ∧
          parseDigitsAux acc (bs.drop i) = parseNat (bs.drop i0) ∧
          p_v = cnf_ptr + BitVec.ofNat 64 i ∧ acc_v = BitVec.ofNat 64 acc ∧ m' = m) ?_ ?_ ?_
      · rintro _ ⟨p_v, acc_v, ⟨⟩⟩ m' ⟨v, j, rest, hpn, hv, hj1, hj2, hdrop, rfl, rfl, hm'⟩
        subst m'; c0_hsteps_nogrp
        refine wp_store_step (store_d_cur (cnf_ptr + BitVec.ofNat 64 j) hm) fun hm1 => ?_
        c0_hsteps_nogrp
        refine wp_store_step (store_d_val (BitVec.ofNat 64 v) hm1) fun hm2 => ?_
        rw [hpn] at hQ; dsimp only at hQ; c0_hsteps_nogrp; exact hQ j _ hv hj1 hj2 hdrop hm2
      · rintro B L r ⟨p_v, acc_v, ⟨⟩⟩ m' hB ih ⟨i, acc, hi1, hi2, rfl, hacc, hinv, rfl, rfl, hm'⟩
        subst m'; c0_hstep; fbranch hlt_i hnlt_i
        · have hlt : i < bs.length := (cursor_lt_iff hfit hi2).mp hlt_i
          have hd_i := List.drop_eq_getElem_cons hlt
          frecipe d_load_dig (load_cnf_byte hlt hb64 hm) hDig hdig hndig
          · obtain ⟨_, hdig_lt, hdbv⟩ := Dimacs.digit_bounds hdig
            let acc2 := acc * 10 + (bs[i].toNat - 48)
            have hacc2_64 : acc2 < 2 ^ 64 := acc10_lt_pow64 hacc hdig_lt
            fbranch hge hlt28
            · rw [hdbv, Dimacs.bv64_acc10_add_digit, toNat_ofNat64 hacc2_64,
                show (268435456 : BitVec 64).toNat = 268435456 from rfl] at hge
              c0_hsteps_nogrp
              exact hret_none (by
                have hnb : ¬ acc2 < Dimacs.dimacsBound := Nat.not_lt_of_ge hge
                rw [← hinv, hd_i, Dimacs.parseDigitsAux_cons]
                simp only [show Dimacs.isDimacsDigit bs[i] = true from hdig, hnb, acc2, ↓reduceIte])
            · rw [hdbv, Dimacs.bv64_acc10_add_digit] at hlt28 ⊢
              rw [toNat_ofNat64 hacc2_64,
                show (268435456 : BitVec 64).toNat = 268435456 from rfl] at hlt28
              c0_hsteps_nogrp; rw [ptr_step_1]
              exact ih (bs.length - (i + 1)) _ m (Nat.sub_succ_lt_self _ _ hlt)
                ⟨i + 1, acc2, Nat.lt_succ_of_lt hi1, hlt, rfl, hlt28,
                  by rw [hd_i, Dimacs.parseDigitsAux_cons] at hinv
                     simpa only [show Dimacs.isDimacsDigit bs[i] = true from hdig,
                       show acc2 < Dimacs.dimacsBound from hlt28, acc2, ↓reduceIte] using hinv,
                  rfl, rfl, rfl⟩
          · c0_hcall hWs; dsimp only [kissatIsWsSpec]; rw [isWsWord_ofUInt8]; fbranch hws hnws
            · c0_hsteps_nogrp
              exact hB _ m ⟨acc, i, bs.drop i,
                by rw [← hinv, hd_i, Dimacs.parseDigitsAux_cons]
                   simp only [show Dimacs.isDimacsDigit bs[i] = false from hndig,
                     show Dimacs.isDimacsWs bs[i] = true from hws, Bool.false_eq_true, ↓reduceIte],
                hacc, hi1, hi2, rfl, rfl, rfl, rfl⟩
            · c0_hsteps_nogrp
              exact hret_none (by
                rw [← hinv, hd_i, Dimacs.parseDigitsAux_cons]
                simp only [show Dimacs.isDimacsDigit bs[i] = false from hndig,
                  show Dimacs.isDimacsWs bs[i] = false from hnws, Bool.false_eq_true, ↓reduceIte])
        · cases (cursor_le_rev_iff hfit hi2).mp hnlt_i
          rw [List.drop_length, Dimacs.parseDigitsAux_nil] at hinv; c0_hsteps_nogrp
          exact hB _ m ⟨acc, bs.length, [], hinv.symm, hacc, hi1, Nat.le_refl _,
            List.drop_length, rfl, rfl, rfl⟩
      · intro B L _ hL; c0_hsteps_nogrp
        exact hL (bs.length - (i0 + 1)) _ m
          ⟨i0 + 1, bs[i0].toNat - 48, Nat.lt_succ_self i0, hlt0, rfl,
            Nat.lt_trans hdig0_lt (by decide), hp0.symm, rfl, rfl, rfl⟩
    · c0_hsteps_nogrp
      exact hret_none (by
        rw [hd0, Dimacs.parseNat_cons]; simp only [hndig0, Bool.false_eq_true, ↓reduceIte])

end LeanQbe.T.Examples.Kissat

end
