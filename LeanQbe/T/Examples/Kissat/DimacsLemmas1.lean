module

public import LeanQbe.T.Examples.Kissat.Dimacs
public import LeanQbe.T.Examples.Kissat.Ref.Base
public import LeanQbe.T.Examples.Kissat.Spec.Ref.Base
public import LeanQbe.T.Examples.LratBytes.Ref.Format
public import LeanQbe.T.Examples.Dimacs.RoundTrip
public import LeanQbe.T.Logic.Bytes
public import LeanQbe.T.Logic.FrameCalc.Std.BytesBase
public import LeanQbe.T.Logic.Rules
import LeanQbe.T.Frontend.C0.RecordBytesElab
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

public section

namespace LeanQbe.T.Examples.Kissat

c0_record_bytes! [DimacsRec] "
typedef struct { u64 mv; u64 nc; u64 cur; u64 val; } DimacsRec;
"

end LeanQbe.T.Examples.Kissat

end

@[expose] public section

namespace LeanQbe.T.Examples.Kissat

open Std Std.Sat Std.ExtHashMap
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

open Std Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.ProofUtil
open LeanQbe.T.Examples.LratBytes
open Kraken.Bedrock2.Test

/-! ## 2. Memory, arithmetic, and pure DIMACS soundness lemmas -/

private theorem dimacsState_eq_bytes (d mv nc cur val : BitVec 64) :
    dimacsState d mv nc cur val = bytes d (DimacsRec.mk mv nc cur val).toBytes := by
  have hc : ∀ (a v : BitVec 64), cell64 a v = bytes a (Int.toBytes 8 v.toInt) := fun _ _ => rfl
  have hb : ∀ (a : BitVec 64) (xs ys : List UInt8), xs.length + ys.length ≤ 2 ^ 64 →
      bytes a (xs ++ ys) = (bytes a xs ⋆ bytes (a + BitVec.ofNat 64 xs.length) ys) :=
    fun a xs ys h => Mem.At_append_sep xs ys a h
  unfold dimacsState DimacsRec.toBytes
  rw [array64_cons, array64_cons, array64_cons, array64_cons, array64_nil, sep_emp]
  simp only [hc]
  rw [hb _ _ _ (by simp [Int.toBytes_length]), hb _ _ _ (by simp [Int.toBytes_length]),
    hb _ _ _ (by simp [Int.toBytes_length])]
  simp only [List.length_append, Int.toBytes_length, BitVec.add_assoc, ← BitVec.ofNat_add]
  ac_rfl

theorem dimacsState_to_region {d mv nc cur val : BitVec 64} {f : Mem 64}
    (h : dimacsState d mv nc cur val f) : region d 32 f := by
  rw [dimacsState_eq_bytes] at h
  have hr := bytes_to_region h
  rwa [DimacsRec.toBytes_length] at hr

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

theorem isWsWord_ofUInt8 (b : UInt8) :
    isWsWord (BitVec.ofNat 64 b.toNat) = isDimacsWs b := by
  have hb := Nat.lt_trans b.toNat_lt (by decide : 256 < 2 ^ 64)
  apply Bool.eq_iff_iff.mpr
  rw [Dimacs.isDimacsWs_iff_toNat]
  unfold isWsWord
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, BitVec.ule, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hb, show (9 : BitVec 64).toNat = 9 from rfl,
    show (13 : BitVec 64).toNat = 13 from rfl, decide_eq_true_eq]
  constructor
  · rintro (h | h)
    · exact Or.inl (by simpa [Nat.mod_eq_of_lt hb] using congrArg BitVec.toNat h)
    · exact Or.inr h
  · rintro (h | h)
    · exact Or.inl (by rw [h]; rfl)
    · exact Or.inr h

theorem isDigitWord_ofUInt8 (b : UInt8) :
    isDigitWord (BitVec.ofNat 64 b.toNat) = isDimacsDigit b := by
  have hb := Nat.lt_trans b.toNat_lt (by decide : 256 < 2 ^ 64)
  apply Bool.eq_iff_iff.mpr
  rw [Dimacs.isDimacsDigit_iff_toNat]
  unfold isDigitWord
  simp only [Bool.and_eq_true, BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb,
    show (48 : BitVec 64).toNat = 48 from rfl, show (57 : BitVec 64).toNat = 57 from rfl,
    decide_eq_true_eq]

theorem cursor_ult_eq {base : BitVec 64} {i n : Nat}
    (hfit : base.toNat + n < 2 ^ 64) (hi : i ≤ n) :
    (base + BitVec.ofNat 64 i).ult (base + BitVec.ofNat 64 n) = decide (i < n) := by
  simp only [BitVec.ult, bv_add_ofNat_toNat (Nat.lt_of_le_of_lt (Nat.add_le_add_left hi _) hfit),
    bv_add_ofNat_toNat hfit]
  by_cases h : i < n <;> simp [h] <;> omega

theorem cursor_ule_rev_eq {base : BitVec 64} {i n : Nat}
    (hfit : base.toNat + n < 2 ^ 64) (hi : i ≤ n) :
    (base + BitVec.ofNat 64 n).ule (base + BitVec.ofNat 64 i) = decide (i = n) := by
  simp only [BitVec.ule, bv_add_ofNat_toNat (Nat.lt_of_le_of_lt (Nat.add_le_add_left hi _) hfit),
    bv_add_ofNat_toNat hfit]
  by_cases h : i = n <;> simp [h] <;> omega

theorem cursor_ult_rev_false {base : BitVec 64} {i n : Nat}
    (hfit : base.toNat + n < 2 ^ 64) (hi : i ≤ n) :
    (base + BitVec.ofNat 64 n).ult (base + BitVec.ofNat 64 i) = false := by
  simp only [BitVec.ult, bv_add_ofNat_toNat (Nat.lt_of_le_of_lt (Nat.add_le_add_left hi _) hfit),
    bv_add_ofNat_toNat hfit, decide_eq_false_iff_not]
  omega

theorem cursor_sub_eq {base : BitVec 64} {i n : Nat}
    (hfit : base.toNat + n < 2 ^ 64) (hi : i ≤ n) :
    (base + BitVec.ofNat 64 n) - (base + BitVec.ofNat 64 i) = BitVec.ofNat 64 (n - i) := by
  have hi_fit := Nat.lt_of_le_of_lt (Nat.add_le_add_left hi _) hfit
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le (by
      rw [BitVec.le_def, bv_add_ofNat_toNat hi_fit, bv_add_ofNat_toNat hfit]; omega),
    bv_add_ofNat_toNat hfit, bv_add_ofNat_toNat hi_fit,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _)
      (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hfit))]
  omega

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
  have hb := b.toNat_lt
  rw [BitVec.toInt_signExtend_of_le (by decide : 8 ≤ 32)]
  unfold BitVec.toInt
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb, show (2 ^ 8 : Nat) = 256 from rfl]
  by_cases h128 : b.toNat < 128
  · have h2 : 2 * b.toNat < 256 := by omega
    simp only [h2, h128, ↓reduceIte]
  · have h2 : ¬ (2 * b.toNat < 256) := by omega
    simp only [h2, h128, ↓reduceIte]; omega

theorem i8_sext32_sgt_zero (b : UInt8) :
    (0#32).slt ((BitVec.ofNat 8 b.toNat).signExtend 32) = i8BytePos b := by
  have hb := b.toNat_lt
  unfold BitVec.slt i8BytePos
  rw [u8_sext32_toInt b, show (0#32).toInt = 0 from rfl]
  by_cases h128 : b.toNat < 128 <;> by_cases h0 : 0 < b.toNat <;> simp [h128, h0] <;> omega

theorem i8_sext32_slt_zero (b : UInt8) :
    ((BitVec.ofNat 8 b.toNat).signExtend 32).slt 0#32 = i8ByteNeg b := by
  have hb := b.toNat_lt
  unfold BitVec.slt i8ByteNeg
  rw [u8_sext32_toInt b, show (0#32).toInt = 0 from rfl]
  by_cases h128 : b.toNat < 128 <;>
    simp [h128, show (128 ≤ b.toNat) ↔ ¬ (b.toNat < 128) by omega] <;> omega

theorem nextLitPure_endClause_length_lt {mv : Nat} {bs rest : List UInt8}
    (h : nextLitPure mv bs = .endClause rest) : rest.length < bs.length := by
  unfold nextLitPure at h
  have hsw_len := Dimacs.skipWsComments_length_le bs
  cases hsw : skipWsComments bs with
  | nil => rw [hsw] at h; cases h
  | cons b tail =>
    rw [hsw] at h hsw_len
    by_cases hb : b = 45
    · simp only [hb, beq_self_eq_true, ↓reduceIte] at h
      rcases hpn : parseNat tail with _ | ⟨v, rest'⟩ <;> rw [hpn] at h
      · cases h
      · dsimp only at h; split at h <;> cases h
    · simp only [beq_eq_false_iff_ne.mpr hb, Bool.false_eq_true, ↓reduceIte] at h
      rcases hpn : parseNat (b :: tail) with _ | ⟨_ | k, rest'⟩ <;> rw [hpn] at h
      · cases h
      · cases NextLitRes.endClause.inj h
        have hlt := Dimacs.parseNat_length_lt hpn
        simp only [List.length_cons] at hsw_len hlt; omega
      · by_cases hle : k + 1 ≤ mv <;> simp [hle] at h

theorem nextLitPure_lit_bounds {mv l : Nat} {bs rest : List UInt8}
    (h : nextLitPure mv bs = .lit l rest) :
    l < 2 * mv ∧ l < 2 * dimacsBound ∧ rest.length < bs.length := by
  unfold nextLitPure at h
  have hsw_len := Dimacs.skipWsComments_length_le bs
  cases hsw : skipWsComments bs with
  | nil => rw [hsw] at h; cases h
  | cons b tail =>
    rw [hsw] at h hsw_len
    by_cases hb : b = 45
    · simp only [hb, beq_self_eq_true, ↓reduceIte] at h
      rcases hpn : parseNat tail with _ | ⟨v, rest'⟩ <;> rw [hpn] at h; · cases h
      dsimp only at h
      split at h <;> rename_i hc
      · rcases NextLitRes.lit.inj h with ⟨rfl, rfl⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        have hvlt : v < dimacsBound := Dimacs.parseNat_lt_bound (hpn : Dimacs.parseNat _ = _)
        have hlen := Dimacs.parseNat_length_lt (hpn : Dimacs.parseNat _ = _)
        simp only [mkLit, Bool.false_eq_true, ↓reduceIte, List.length_cons] at hsw_len ⊢
        omega
      · cases h
    · simp only [beq_eq_false_iff_ne.mpr hb, Bool.false_eq_true, ↓reduceIte] at h
      rcases hpn : parseNat (b :: tail) with _ | ⟨_ | k, rest'⟩ <;> rw [hpn] at h
      · cases h
      · cases h
      · by_cases hle : k + 1 ≤ mv
        · simp only [hle, ↓reduceIte, NextLitRes.lit.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          have hvlt : k + 1 < dimacsBound := Dimacs.parseNat_lt_bound hpn
          have hlen := Dimacs.parseNat_length_lt hpn
          simp only [mkLit, ↓reduceIte, List.length_cons] at hsw_len hlen ⊢
          omega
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
  | nil =>
    rw [Dimacs.parseClauseAux_succ_nil hsw]; simp only [nextLitPure, hsw]
  | cons b tail =>
    by_cases hb : b = 45
    · subst hb
      rw [Dimacs.parseClauseAux_succ_45 hsw]
      simp only [nextLitPure, hsw, beq_self_eq_true, ↓reduceIte]
      rcases hpn : parseNat tail with _ | ⟨v, rest'⟩
      · rfl
      · change (if 1 ≤ v && v ≤ mv then _ else none) = _
        by_cases hcond : (1 ≤ v && v ≤ mv) = true
        · simp only [hcond, ↓reduceIte]
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
          have hlit : kissatLitToDimacsLiteral (mkLit (v - 1) false) = (v, false) := by
            simp [kissatLitToDimacsLiteral]; omega
          rw [hlit]
        · simp only [Bool.eq_false_iff.mpr hcond, Bool.false_eq_true, ↓reduceIte]
    · rw [Dimacs.parseClauseAux_succ_pos hsw hb]
      simp only [nextLitPure, hsw, beq_eq_false_iff_ne.mpr hb, Bool.false_eq_true, ↓reduceIte]
      rcases hpn : parseNat (b :: tail) with _ | ⟨_ | k, rest'⟩
      · rfl
      · rfl
      · change (if 1 ≤ k + 1 && k + 1 ≤ mv then _ else none) = _
        by_cases hle : k + 1 ≤ mv
        · have hlit : kissatLitToDimacsLiteral (mkLit k true) = (k + 1, true) := by
            simp [kissatLitToDimacsLiteral]
          simp only [hle, Nat.succ_le_succ_iff, Nat.zero_le, Bool.true_and,
            Nat.add_sub_cancel, decide_true, ↓reduceIte, hlit]
        · simp only [hle, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]

theorem evalLitVals_implies_model {mv l : Nat} {valsBytes : List UInt8}
    (hlt : l < 2 * mv) (h : evalLitVals valsBytes l = true) :
    evalVar (modelOfVals mv valsBytes) (kissatLitToDimacsLiteral l).1 =
      (kissatLitToDimacsLiteral l).2 := by
  have hvlt : litVar l < mv := by unfold litVar; omega
  have hev : evalVar (modelOfVals mv valsBytes) (litVar l + 1) =
      i8BytePos (valsBytes.getD (2 * litVar l) 0) := by
    simp [evalVar, modelOfVals, hvlt]
  unfold evalLitVals at h
  simp only [kissatLitToDimacsLiteral, hev]
  cases hs : litSign l
  · rw [hs] at h; simpa using h
  · rw [hs] at h; dsimp only [↓reduceIte, Bool.not_true] at h ⊢
    have h128 : 128 ≤ (valsBytes.getD (2 * litVar l) 0).toNat := of_decide_eq_true h
    apply Bool.eq_false_iff.mpr
    intro hp
    unfold i8BytePos at hp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    omega

theorem checkClauseValsAux_fuel_irrel {f1 f2 mv : Nat} {valsBytes : List UInt8} {sat : Bool}
    {bs : List UInt8} (h1 : bs.length < f1) (h2 : bs.length < f2) :
    checkClauseValsAux f1 mv valsBytes sat bs = checkClauseValsAux f2 mv valsBytes sat bs := by
  induction f1 generalizing f2 sat bs with
  | zero => omega
  | succ f1 ih =>
    cases f2 with
    | zero => omega
    | succ f2 =>
      unfold checkClauseValsAux
      cases hn : nextLitPure mv bs with
      | err => rfl
      | endClause rest => rfl
      | lit l rest =>
        have ⟨_, _, hlt⟩ := nextLitPure_lit_bounds hn
        exact ih (by omega) (by omega)

private theorem checkClauseValsAux_sound {fuel mv : Nat} {valsBytes : List UInt8} {sat sat' : Bool}
    {acc : List (Literal Nat)} {bs rest : List UInt8}
    (hsat : sat = true → ∃ lit ∈ acc, evalVar (modelOfVals mv valsBytes) lit.1 = lit.2)
    (h : checkClauseValsAux fuel mv valsBytes sat bs = some (sat', rest)) :
    ∃ cl, parseClauseAux fuel mv acc bs = some (cl, rest) ∧
      (sat' = true → cl.Sat (evalVar (modelOfVals mv valsBytes))) := by
  induction fuel generalizing sat acc bs with
  | zero => nomatch h
  | succ fuel ih =>
    unfold checkClauseValsAux at h
    rw [parseClauseAux_eq_nextLitPure]
    cases hn : nextLitPure mv bs with
    | err => rw [hn] at h; cases h
    | endClause rest' =>
      rw [hn] at h; rcases Prod.mk.inj (Option.some.inj h) with ⟨rfl, rfl⟩
      refine ⟨CNF.Clause.ofLiterals acc.reverse, rfl, fun ht => ?_⟩
      obtain ⟨lit, hmem, heq⟩ := hsat ht
      rw [CNF.Clause.sat_iff_exists_mem_eq]
      exact ⟨lit, by rw [← CNF.Clause.mem_literals_iff]; simp [hmem], heq⟩
    | lit l rest' =>
      rw [hn] at h
      have ⟨hlt, _, _⟩ := nextLitPure_lit_bounds hn
      refine ih (fun ht => ?_) h
      simp only [Bool.or_eq_true] at ht
      rcases ht with h1 | h2
      · obtain ⟨lit, hmem, heq⟩ := hsat h1
        exact ⟨lit, List.mem_cons_of_mem _ hmem, heq⟩
      · exact ⟨kissatLitToDimacsLiteral l, List.mem_cons_self,
          evalLitVals_implies_model hlt h2⟩

private theorem checkClausesVals_sound {mv k : Nat} {valsBytes bs : List UInt8}
    {accCnf : CNF Nat}
    (hacc : accCnf.Sat (evalVar (modelOfVals mv valsBytes)))
    (h : checkClausesVals mv valsBytes k bs = true) :
    ∃ cnf, parseClauses mv k accCnf bs = some cnf ∧
      cnf.Sat (evalVar (modelOfVals mv valsBytes)) := by
  induction k generalizing accCnf bs with
  | zero =>
    unfold checkClausesVals at h
    refine ⟨accCnf, ?_, hacc⟩
    rw [Dimacs.parseClauses_zero]
    simp only [show (Dimacs.skipWsComments bs).isEmpty = true from h, ↓reduceIte]
  | succ k ih =>
    unfold checkClausesVals at h
    rcases hc : checkClauseValsAux (bs.length + 1) mv valsBytes false bs with _ | ⟨_ | _, rest⟩
    · rw [hc] at h; cases h
    · rw [hc] at h; cases h
    · rw [hc] at h
      obtain ⟨cl, hcl, hcl_sat⟩ := checkClauseValsAux_sound (acc := []) (by simp) hc
      have hpc : Dimacs.parseClause mv bs = some (cl, rest) := hcl
      have hadd_sat : (accCnf.add cl).Sat (evalVar (modelOfVals mv valsBytes)) :=
        CNF.sat_add.mpr ⟨hcl_sat rfl, hacc⟩
      obtain ⟨cnf, hpc', hsat'⟩ := ih hadd_sat h
      exact ⟨cnf, by rw [Dimacs.parseClauses_succ, hpc]; exact hpc', hsat'⟩

/-- Pure soundness of `runKissatCheckModel`, bridging `LratBytes.parseDimacs` directly to
`Ref.Base.checkModel_sound`. -/
theorem runKissatCheckModel_sound {cnfBytes valsBytes : List UInt8} {mv_max : Nat}
    (h : runKissatCheckModel cnfBytes valsBytes mv_max = true) :
    ∃ cnf mv, parseDimacs cnfBytes = some cnf ∧
      checkModel cnf (modelOfVals mv valsBytes) = true ∧
      ¬ cnf.Unsat ∧ ∃ α, cnf.Sat α := by
  unfold runKissatCheckModel at h
  rcases hh : parseHeader cnfBytes with _ | ⟨mv, nc, rest⟩
  · rw [hh] at h; cases h
  · rw [hh] at h; dsimp only at h
    split at h
    · cases h
    · obtain ⟨cnf, hcls, hsat⟩ := checkClausesVals_sound (accCnf := CNF.empty) (by simp) h
      have hcm : checkModel cnf (modelOfVals mv valsBytes) = true :=
        (checkModel_iff_sat cnf (modelOfVals mv valsBytes)).mpr hsat
      have hsound := checkModel_sound hcm
      exact ⟨cnf, mv, by unfold parseDimacs; rw [hh]; exact hcls, hcm, hsound.1, hsound.2⟩

/-! ## 3. `Func.wp` proofs for scanner primitives (`is_ws`, `is_digit`, `skip_*`, `read_nat`) -/

theorem kissat_is_ws_wp (Γ : Env) :
    ∀ args m Q X, kissatIsWsSpec args m Q X → Func.wp Γ kissat_is_ws_body args m Q X := by
  rintro ⟨b, ⟨⟩⟩ m Q X hQ
  unfold Func.wp kissat_is_ws_body
  refine wp_join_group (fun (res, ()) m' => res = isWsWord b ∧ m' = m) ?_ ?_
  · rintro _ ⟨res, ⟨⟩⟩ _ ⟨rfl, rfl⟩; wp_unfold; exact hQ
  · intro J hJ; wp_unfold
    refine ⟨fun h32 => hJ (true, ()) m ⟨by rw [isWsWord, beq_iff_eq.mpr h32]; rfl, rfl⟩,
      fun hn32 => ⟨fun h9 => ⟨fun h13 => hJ (true, ()) m
          ⟨by rw [isWsWord, h9, h13]; simp, rfl⟩,
        fun hn13 => hJ (false, ()) m
          ⟨by rw [isWsWord, beq_eq_false_iff_ne.mpr hn32, hn13]; simp, rfl⟩⟩,
      fun hn9 => hJ (false, ()) m
        ⟨by rw [isWsWord, beq_eq_false_iff_ne.mpr hn32, hn9]; simp, rfl⟩⟩⟩

theorem kissat_is_digit_wp (Γ : Env) :
    ∀ args m Q X, kissatIsDigitSpec args m Q X → Func.wp Γ kissat_is_digit_body args m Q X := by
  rintro ⟨b, ⟨⟩⟩ m Q X hQ
  unfold Func.wp kissat_is_digit_body
  refine wp_join_group (fun (res, ()) m' => res = isDigitWord b ∧ m' = m) ?_ ?_
  · rintro _ ⟨res, ⟨⟩⟩ _ ⟨rfl, rfl⟩; wp_unfold; exact hQ
  · intro J hJ; wp_unfold
    refine ⟨fun h48 => ⟨fun h57 => hJ (true, ()) m ⟨by rw [isDigitWord, h48, h57]; rfl, rfl⟩,
        fun hn57 => hJ (false, ()) m ⟨by rw [isDigitWord, hn57]; simp, rfl⟩⟩,
      fun hn48 => hJ (false, ()) m ⟨by rw [isDigitWord, hn48]; rfl, rfl⟩⟩

theorem kissat_skip_ws_comments_wp (Γ : Env)
    (hWs : ∀ args m Q X, kissatIsWsSpec args m Q X → Γ "kissat_is_ws" [i64] [.bool] args m Q X) :
    ∀ args m Q X, kissatSkipWsCommentsSpec args m Q X →
      Func.wp Γ kissat_skip_ws_comments_body args m Q X := by
  rintro ⟨p, cend, ⟨⟩⟩ m Q X ⟨cnf_ptr, bs, i0, R, rfl, rfl, hfit, hi0, hm, hQ⟩
  unfold Func.wp kissat_skip_ws_comments_body
  have hb64 : bs.length ≤ 2 ^ 64 := Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hfit)
  refine wp_loop_break_group
    (fun (res_v, ()) m' => ∃ j, i0 ≤ j ∧ j ≤ bs.length ∧
      bs.drop j = skipWsComments (bs.drop i0) ∧ res_v = cnf_ptr + BitVec.ofNat 64 j ∧ m' = m)
    (fun r (p_v, ()) m' => ∃ i, i0 ≤ i ∧ i ≤ bs.length ∧ r = bs.length - i ∧
      skipWsCommentsAux false (bs.drop i) = skipWsComments (bs.drop i0) ∧
      p_v = cnf_ptr + BitVec.ofNat 64 i ∧ m' = m)
    ?_ ?_ ?_
  · rintro _ ⟨res_v, ⟨⟩⟩ _ ⟨j, hj1, hj2, hdrop, rfl, rfl⟩
    wp_unfold; exact hQ j hj1 hj2 hdrop
  · rintro B L r ⟨p_v, ⟨⟩⟩ m' hB ih ⟨i, hi1, hi2, rfl, hinv, rfl, hm'⟩
    subst m'; wp_unfold
    rw [cursor_ult_eq hfit hi2]
    simp only [decide_eq_true_eq, decide_eq_false_iff_not]
    refine ⟨fun hlt => ?_, fun hnlt => ?_⟩
    · have hd_i := List.drop_eq_getElem_cons hlt
      refine ⟨_, load_bytes_at hlt hb64 hm, ?_⟩
      rw [setWidth64_ofNat8]
      refine wp_join_group
        (fun (p_next, ()) m2 => ∃ i', i < i' ∧ i' ≤ bs.length ∧
          skipWsCommentsAux false (bs.drop i') = skipWsComments (bs.drop i0) ∧
          p_next = cnf_ptr + BitVec.ofNat 64 i' ∧ m2 = m) ?_ ?_
      · rintro _ ⟨p_next, ⟨⟩⟩ m2 ⟨i', hi'1, hi'2, hinv', rfl, hm2⟩
        subst m2; wp_unfold
        exact ih (bs.length - i') _ m (by omega) ⟨i', by omega, hi'2, rfl, hinv', rfl, rfl⟩
      · intro Jif hJif
        apply wp_call_of_spec; apply hWs
        wp_unfold; dsimp only [kissatIsWsSpec]; rw [isWsWord_ofUInt8]
        refine ⟨fun hws => ?_, fun hnws => ?_⟩
        · rw [ptr_step_1]
          exact hJif _ m ⟨i + 1, by omega, hlt,
            by rw [hd_i, Dimacs.skipWsCommentsAux_false_cons] at hinv
               simpa [show Dimacs.isDimacsWs bs[i] = true from hws] using hinv, rfl, rfl⟩
        · refine ⟨fun h99 => ?_, fun hn99 => ?_⟩
          · have hb99 : bs[i] = 99 := (bv64_u8_eq (k := 99)).mp h99
            have hinv_c : skipWsCommentsAux true (bs.drop (i + 1)) =
                skipWsComments (bs.drop i0) := by
              rw [hd_i, Dimacs.skipWsCommentsAux_false_cons, hb99] at hinv
              simpa [show Dimacs.isDimacsWs 99 = false by decide] using hinv
            rw [ptr_step_1]
            refine wp_loop_break_group
              (fun (q_v, ()) m2 => ∃ i', i < i' ∧ i' ≤ bs.length ∧
                skipWsCommentsAux false (bs.drop i') = skipWsComments (bs.drop i0) ∧
                q_v = cnf_ptr + BitVec.ofNat 64 i' ∧ m2 = m)
              (fun r2 (q_v, ()) m2 => ∃ k, i + 1 ≤ k ∧ k ≤ bs.length ∧ r2 = bs.length - k ∧
                skipWsCommentsAux true (bs.drop k) = skipWsComments (bs.drop i0) ∧
                q_v = cnf_ptr + BitVec.ofNat 64 k ∧ m2 = m)
              ?_ ?_ ?_
            · rintro _ ⟨q_v, ⟨⟩⟩ _ hpost
              wp_unfold; exact hJif _ _ hpost
            · rintro B2 L2 r2 ⟨q_v, ⟨⟩⟩ m2 hB2 ih2 ⟨k, hk1, hk2, rfl, hinv2, rfl, hm2⟩
              subst m2; wp_unfold; rw [cursor_ult_eq hfit hk2]
              simp only [decide_eq_true_eq, decide_eq_false_iff_not]
              refine ⟨fun hklt => ?_, fun hnklt => ?_⟩
              · have hd_k := List.drop_eq_getElem_cons hklt
                refine ⟨_, load_bytes_at hklt hb64 hm, ?_⟩
                rw [setWidth64_ofNat8, ptr_step_1]
                refine ⟨fun h10 => ?_, fun hn10 => ?_⟩
                · have hc10 : bs[k] = 10 := (bv64_u8_eq (k := 10)).mp h10
                  exact hB2 _ m ⟨k + 1, by omega, hklt,
                    by rw [hd_k, Dimacs.skipWsCommentsAux_true_cons] at hinv2
                       simpa [hc10] using hinv2,
                    rfl, rfl⟩
                · have hc10 : bs[k] ≠ 10 := fun h => hn10 ((bv64_u8_eq (k := 10)).mpr h)
                  exact ih2 (bs.length - (k + 1)) _ m (by omega)
                    ⟨k + 1, by omega, hklt, rfl,
                      by rw [hd_k, Dimacs.skipWsCommentsAux_true_cons] at hinv2
                         simpa [hc10] using hinv2,
                      rfl, rfl⟩
              · obtain rfl : k = bs.length := by omega
                rw [List.drop_length, Dimacs.skipWsCommentsAux_true_nil] at hinv2
                exact hB2 _ m ⟨bs.length, by omega, Nat.le_refl _,
                  by rw [List.drop_length]; exact hinv2, rfl, rfl⟩
            · intro B2 L2 _ hL2; wp_unfold
              exact hL2 (bs.length - (i + 1)) _ m
                ⟨i + 1, Nat.le_refl _, hlt, rfl, hinv_c, rfl, rfl⟩
          · have hb99 : (bs[i] == 99) = false :=
              beq_eq_false_iff_ne.mpr (fun h => hn99 ((bv64_u8_eq (k := 99)).mpr h))
            exact hB _ m ⟨i, hi1, hi2,
              by rw [hd_i, Dimacs.skipWsCommentsAux_false_cons,
                   show Dimacs.isDimacsWs bs[i] = false from hnws, hb99] at hinv
                 simpa [← hd_i] using hinv,
              rfl, rfl⟩
    · obtain rfl : i = bs.length := by omega
      rw [List.drop_length, Dimacs.skipWsCommentsAux_false_nil] at hinv
      exact hB _ m ⟨bs.length, hi1, Nat.le_refl _,
        by rw [List.drop_length]; exact hinv, rfl, rfl⟩
  · intro B L _ hL; wp_unfold
    exact hL (bs.length - i0) _ m ⟨i0, Nat.le_refl _, hi0, rfl, rfl, rfl, rfl⟩

theorem kissat_skip_ws1_wp (Γ : Env)
    (hWs : ∀ args m Q X, kissatIsWsSpec args m Q X → Γ "kissat_is_ws" [i64] [.bool] args m Q X) :
    ∀ args m Q X, kissatSkipWs1Spec args m Q X →
      Func.wp Γ kissat_skip_ws1_body args m Q X := by
  rintro ⟨cend, d, ⟨⟩⟩ m Q X ⟨cnf_ptr, mv, nc, val, bs, i0, R, rfl, hfit, hi0, hm, hQ⟩
  unfold Func.wp kissat_skip_ws1_body; wp_unfold
  have hb64 : bs.length ≤ 2 ^ 64 := Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hfit)
  have hm_bs : (bytes cnf_ptr bs ⋆
      (dimacsState d mv nc (cnf_ptr + BitVec.ofNat 64 i0) val ⋆ R)) m := sep_ac hm
  have hm_d : (dimacsState d mv nc (cnf_ptr + BitVec.ofNat 64 i0) val ⋆
      (bytes cnf_ptr bs ⋆ R)) m := sep_ac hm
  refine ⟨_, load_dimacs_cur hm_d, ?_⟩
  rw [cursor_ule_rev_eq hfit hi0]
  simp only [decide_eq_true_eq, decide_eq_false_iff_not]
  refine ⟨fun heq => by
      subst heq; rw [List.drop_length, Dimacs.skipWs1_nil] at hQ; exact hQ,
    fun hne => ?_⟩
  have hlt0 : i0 < bs.length := by omega
  have hd0 := List.drop_eq_getElem_cons hlt0
  refine ⟨_, load_bytes_at hlt0 hb64 hm_bs, ?_⟩
  rw [setWidth64_ofNat8]
  apply wp_call_of_spec; apply hWs
  wp_unfold; dsimp only [kissatIsWsSpec]; rw [isWsWord_ofUInt8]
  refine ⟨fun hws0 => ?_, fun hnws0 => by
      have hnone : skipWs1 (bs.drop i0) = none := by
        rw [hd0, Dimacs.skipWs1_cons]; simp only [hnws0, Bool.false_eq_true, ↓reduceIte]
      rw [hnone] at hQ; exact hQ⟩
  have hsw1 : skipWs1 (bs.drop i0) = some (skipWs (bs.drop (i0 + 1))) := by
    rw [hd0, Dimacs.skipWs1_cons]; simp only [hws0, ↓reduceIte]
  rw [hsw1] at hQ
  rw [ptr_step_1]
  refine wp_loop_break_group
    (fun (res_v, ()) m' => ∃ j, i0 < j ∧ j ≤ bs.length ∧
      bs.drop j = skipWs (bs.drop (i0 + 1)) ∧ res_v = cnf_ptr + BitVec.ofNat 64 j ∧ m' = m)
    (fun r (p_v, ()) m' => ∃ i, i0 < i ∧ i ≤ bs.length ∧ r = bs.length - i ∧
      skipWs (bs.drop i) = skipWs (bs.drop (i0 + 1)) ∧
      p_v = cnf_ptr + BitVec.ofNat 64 i ∧ m' = m)
    ?_ ?_ ?_
  · rintro _ ⟨res_v, ⟨⟩⟩ m' ⟨j, hj1, hj2, hdrop, rfl, hm'⟩
    subst m'; wp_unfold
    obtain ⟨hok, hm1⟩ := store_dimacs_cur (cnf_ptr + BitVec.ofNat 64 j) hm_d
    exact ⟨hok, hQ j _ hj1 hj2 hdrop (sep_ac hm1)⟩
  · rintro B L r ⟨p_v, ⟨⟩⟩ m' hB ih ⟨i, hi1, hi2, rfl, hinv, rfl, hm'⟩
    subst m'; wp_unfold; rw [cursor_ult_eq hfit hi2]
    simp only [decide_eq_true_eq, decide_eq_false_iff_not]
    refine ⟨fun hlt => ?_, fun hnlt => ?_⟩
    · have hd_i := List.drop_eq_getElem_cons hlt
      refine ⟨_, load_bytes_at hlt hb64 hm_bs, ?_⟩
      rw [setWidth64_ofNat8]
      apply wp_call_of_spec; apply hWs
      wp_unfold; dsimp only [kissatIsWsSpec]; rw [isWsWord_ofUInt8]
      refine ⟨fun hws => by
          rw [ptr_step_1]
          exact ih (bs.length - (i + 1)) _ m (by omega) ⟨i + 1, by omega, hlt, rfl,
            by rw [hd_i, Dimacs.skipWs_cons] at hinv
               simpa [show Dimacs.isDimacsWs bs[i] = true from hws] using hinv, rfl, rfl⟩,
        fun hnws => hB _ m ⟨i, hi1, hi2,
          by rw [hd_i, Dimacs.skipWs_cons, show Dimacs.isDimacsWs bs[i] = false from hnws] at hinv
             simpa [← hd_i] using hinv, rfl, rfl⟩⟩
    · obtain rfl : i = bs.length := by omega
      rw [List.drop_length, Dimacs.skipWs_nil] at hinv
      exact hB _ m ⟨bs.length, hi1, Nat.le_refl _, by rw [List.drop_length]; exact hinv, rfl, rfl⟩
  · intro B L _ hL; wp_unfold
    exact hL (bs.length - (i0 + 1)) _ m ⟨i0 + 1, by omega, hlt0, rfl, rfl, rfl, rfl⟩

theorem kissat_read_nat_wp (Γ : Env)
    (hDig : ∀ args m Q X, kissatIsDigitSpec args m Q X →
      Γ "kissat_is_digit" [i64] [.bool] args m Q X)
    (hWs : ∀ args m Q X, kissatIsWsSpec args m Q X →
      Γ "kissat_is_ws" [i64] [.bool] args m Q X) :
    ∀ args m Q X, kissatReadNatSpec args m Q X →
      Func.wp Γ kissat_read_nat_body args m Q X := by
  rintro ⟨cend, d, ⟨⟩⟩ m Q X ⟨cnf_ptr, mv, nc, val, bs, i0, R, rfl, hfit, hi0, hm, hQ⟩
  unfold Func.wp kissat_read_nat_body; wp_unfold
  have hb64 : bs.length ≤ 2 ^ 64 := Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hfit)
  have hm_bs : (bytes cnf_ptr bs ⋆
      (dimacsState d mv nc (cnf_ptr + BitVec.ofNat 64 i0) val ⋆ R)) m := sep_ac hm
  have hm_d : (dimacsState d mv nc (cnf_ptr + BitVec.ofNat 64 i0) val ⋆
      (bytes cnf_ptr bs ⋆ R)) m := sep_ac hm
  refine ⟨_, load_dimacs_cur hm_d, ?_⟩
  rw [cursor_ule_rev_eq hfit hi0]
  simp only [decide_eq_true_eq, decide_eq_false_iff_not]
  refine ⟨fun heq => by
      subst heq; rw [List.drop_length, Dimacs.parseNat_nil] at hQ; exact hQ,
    fun hne => ?_⟩
  have hlt0 : i0 < bs.length := by omega
  have hd0 := List.drop_eq_getElem_cons hlt0
  refine ⟨_, load_bytes_at hlt0 hb64 hm_bs, ?_⟩
  rw [setWidth64_ofNat8]
  apply wp_call_of_spec; apply hDig
  wp_unfold; dsimp only [kissatIsDigitSpec]; rw [isDigitWord_ofUInt8]
  refine ⟨fun hdig0 => ?_, fun hndig0 => by
      have hnone : parseNat (bs.drop i0) = none := by
        rw [hd0, Dimacs.parseNat_cons]; simp only [hndig0, Bool.false_eq_true, ↓reduceIte]
      rw [hnone] at hQ; exact hQ⟩
  obtain ⟨_, hdig0_lt, hd0_bv⟩ := Dimacs.digit_bounds hdig0
  have hp0 : parseNat (bs.drop i0) = parseDigitsAux (bs[i0].toNat - 48) (bs.drop (i0 + 1)) := by
    rw [hd0, Dimacs.parseNat_cons]; simp only [hdig0, ↓reduceIte]
  rw [hd0_bv, ptr_step_1]
  refine wp_loop_break_group
    (fun (p_v, acc_v, ()) m' => ∃ v j rest,
      parseNat (bs.drop i0) = some (v, rest) ∧ v < dimacsBound ∧
      i0 < j ∧ j ≤ bs.length ∧ bs.drop j = rest ∧
      p_v = cnf_ptr + BitVec.ofNat 64 j ∧ acc_v = BitVec.ofNat 64 v ∧ m' = m)
    (fun r (p_v, acc_v, ()) m' => ∃ i acc,
      i0 < i ∧ i ≤ bs.length ∧ r = bs.length - i ∧ acc < dimacsBound ∧
      parseDigitsAux acc (bs.drop i) = parseNat (bs.drop i0) ∧
      p_v = cnf_ptr + BitVec.ofNat 64 i ∧ acc_v = BitVec.ofNat 64 acc ∧ m' = m)
    ?_ ?_ ?_
  · rintro _ ⟨p_v, acc_v, ⟨⟩⟩ m' ⟨v, j, rest, hpn, hv, hj1, hj2, hdrop, rfl, rfl, hm'⟩
    subst m'; wp_unfold
    obtain ⟨ok1, hm1⟩ := store_dimacs_cur (cnf_ptr + BitVec.ofNat 64 j) hm_d
    obtain ⟨ok2, hm2⟩ := store_dimacs_val (BitVec.ofNat 64 v) hm1
    rw [hpn] at hQ
    exact ⟨ok1, ok2, hQ j _ hv hj1 hj2 hdrop (sep_ac hm2)⟩
  · rintro B L r ⟨p_v, acc_v, ⟨⟩⟩ m' hB ih ⟨i, acc, hi1, hi2, rfl, hacc, hinv, rfl, rfl, hm'⟩
    subst m'; wp_unfold; rw [cursor_ult_eq hfit hi2]
    simp only [decide_eq_true_eq, decide_eq_false_iff_not]
    refine ⟨fun hlt => ?_, fun hnlt => ?_⟩
    · have hd_i := List.drop_eq_getElem_cons hlt
      refine ⟨_, load_bytes_at hlt hb64 hm_bs, ?_⟩
      rw [setWidth64_ofNat8]
      apply wp_call_of_spec; apply hDig
      wp_unfold; dsimp only [kissatIsDigitSpec]; rw [isDigitWord_ofUInt8]
      refine ⟨fun hdig => ?_, fun hndig => ?_⟩
      · obtain ⟨_, hdig_lt, hdbv⟩ := Dimacs.digit_bounds hdig
        rw [hdbv, Dimacs.bv64_acc10_add_digit]
        let acc2 := acc * 10 + (bs[i].toNat - 48)
        have hacc2_64 : acc2 < 2 ^ 64 := by
          unfold dimacsBound at hacc
          exact Nat.lt_trans (by dsimp [acc2]; omega : acc2 < 2 ^ 32) (by decide : 2 ^ 32 < 2 ^ 64)
        have huge : (268435456 : BitVec 64).ule (BitVec.ofNat 64 acc2) =
            decide (268435456 ≤ acc2) := by
          simp only [BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hacc2_64]; rfl
        rw [huge]
        simp only [decide_eq_true_eq, decide_eq_false_iff_not]
        refine ⟨fun hge => ?_, fun hlt28 => ?_⟩
        · have hnone : parseNat (bs.drop i0) = none := by
            have hnb : ¬ acc2 < Dimacs.dimacsBound := by unfold Dimacs.dimacsBound; omega
            rw [← hinv, hd_i, Dimacs.parseDigitsAux_cons]
            simp only [show Dimacs.isDimacsDigit bs[i] = true from hdig, hnb, acc2, ↓reduceIte]
          rw [hnone] at hQ; exact hQ
        · rw [ptr_step_1]
          have hok : acc2 < dimacsBound := by unfold dimacsBound; omega
          exact ih (bs.length - (i + 1)) _ m (by omega)
            ⟨i + 1, acc2, by omega, hlt, rfl, hok,
              by rw [hd_i, Dimacs.parseDigitsAux_cons] at hinv
                 simpa only [show Dimacs.isDimacsDigit bs[i] = true from hdig,
                   show acc2 < Dimacs.dimacsBound from hok, acc2, ↓reduceIte] using hinv,
              rfl, rfl, rfl⟩
      · apply wp_call_of_spec; apply hWs
        wp_unfold; dsimp only [kissatIsWsSpec]; rw [isWsWord_ofUInt8]
        refine ⟨fun hws => hB _ m ⟨acc, i, bs.drop i,
            by rw [← hinv, hd_i, Dimacs.parseDigitsAux_cons]
               simp only [show Dimacs.isDimacsDigit bs[i] = false from hndig,
                 show Dimacs.isDimacsWs bs[i] = true from hws, Bool.false_eq_true, ↓reduceIte],
            hacc, hi1, hi2, rfl, rfl, rfl, rfl⟩,
          fun hnws => by
            have hnone : parseNat (bs.drop i0) = none := by
              rw [← hinv, hd_i, Dimacs.parseDigitsAux_cons]
              simp only [show Dimacs.isDimacsDigit bs[i] = false from hndig,
                show Dimacs.isDimacsWs bs[i] = false from hnws, Bool.false_eq_true, ↓reduceIte]
            rw [hnone] at hQ; exact hQ⟩
    · obtain rfl : i = bs.length := by omega
      rw [List.drop_length, Dimacs.parseDigitsAux_nil] at hinv
      exact hB _ m ⟨acc, bs.length, [], hinv.symm, hacc, hi1, Nat.le_refl _,
        List.drop_length, rfl, rfl, rfl⟩
  · intro B L _ hL; wp_unfold
    exact hL (bs.length - (i0 + 1)) _ m ⟨i0 + 1, bs[i0].toNat - 48, by omega, hlt0, rfl,
      by unfold dimacsBound; omega, hp0.symm, rfl, rfl, rfl⟩

end LeanQbe.T.Examples.Kissat

end
