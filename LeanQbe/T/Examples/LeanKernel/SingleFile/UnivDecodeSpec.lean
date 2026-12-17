/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Core.Spec
public import LeanQbe.T.Examples.LeanKernel.Env.Spec
import LeanQbe.T.Examples.LeanKernel.Spec.VName
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Pure Mathematical `LKSF` Binary Stream Decoder (`SingleFile/UnivDecodeSpec`)

Architecture-free (`0` ISA imports, `0` C0/WP imports, `<= std3`, `#assert_std3`, `0` `sorry`)
pure mathematical specification of `SingleFile/Decode.lean`'s flat position-independent `LKSF`
wire format (`0x46534B4C`, `LK_SF_HDR_SIZE = 20`, table caps `≤ 65536`, `slen ≤ 65536`,
`listLen ≤ 256`, `limbs ≤ 4096`, `1 ≤ n_indTypes ≤ 64`):

1. **Cursor & Primitive Decoders (`sfDecU8`, `sfDecU32`, `sfDecU64`, `sfDecString`,
   `sfDecIdxList`, `sfDecHints`, `sfDecCVal`, `sfDecIndType`)**:
   Exact byte-for-byte pure mirror of `lk_sf_cur_{u8,u32,u64}`, `lk_sf_dec_string`,
   `lk_sf_dec_idx_list`, `lk_sf_dec_hints`, `lk_sf_dec_cval`, and `lk_sf_dec_indtype`.
2. **Table & Item Decoders (`sfDecodeNamePure`, `sfDecodeLevelPure`, `sfDecodeExprPure`,
   `sfDecodeCInfoPure`, `sfDecodeDeclPure`, `sfDecodeFilePure`)**:
   - `sfDecodeNamePure`: tags `0` (`.anonymous`), `1` (`.str`), `2` (`.num`).
   - `sfDecodeLevelPure`: tags `0..4` (`.zero`, `.succ`, `.max`, `.imax`, `.param`), enforcing
     `LK_LEVEL_MAX_DEPTH = 0xFFFFFF` matching `lk_level_mk_{succ,max_raw,imax_raw}`.
   - `sfDecodeExprPure`: tags `0, 3..13` (`.bvar` with `< lkExprMaxBvr`, `.sort`, `.const`,
     `.app`, `.lam`, `.forallE`, `.letE`, `.lit (.natVal)` u64 & multi-limb, `.lit (.strVal)`,
     `.proj`, `.mdata []`), rejecting `1` (`.fvar`), `2` (`.mvar`), and `≥ 14`.
   - `sfDecodeCInfoPure`: pin-entry `ConstantInfo` decoder (`pk ∈ {0, 1, 2, 3, 5}`) matching
     `lk_sf_dec_pin_one` (incl. Lean `4.38.0` 7-flag `InductiveVal`).
   - `sfDecodeDeclPure`: exact 5 wire-supported declaration tags (`0 = AXIOM`, `1 = DEFN`,
     `2 = THM`, `4 = QUOT`, `6 = INDUCT`), failing closed on unsupported `3 = OPAQUE`,
     `5 = MUTUAL_DEFN`, and `≥ 7` just as `lk_sf_dec_decl_one` does!
   - `sfDecodeFilePure (bs : List UInt8) : Option (List LkDecl)`: full stream decoder with
     exact header validation and trailing-byte exhaustion check.
3. **Structural Soundness & Concrete Sanity Checks**:
   - `sfDecodeLevelPure_depthBounded`, `sfDecodeExprPure_bvarRangeBounded`.
   - `sfDecodeFilePure_defP0 : sfDecodeFilePure sfStreamDefP0 = some [defP0Decl]` (`rfl`!).
   - `sfDecodeFilePure_badSort : sfDecodeFilePure sfStreamBadSort = some [badSortDecl]` (`rfl`!).
   - `sfDecodeFilePure_badHeader_none : sfIsBadLksfHeader bs = true → sfDecodeFilePure bs = none`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeSpec

open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Spec

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivDecodeSpec leaked arch imports: {arch.toList}"

public section

/-! ## 1. Wire Constants & Pure Cursor Primitives -/

/-- Little-endian `"LKSF"` magic constant (`LK_SF_MAGIC = 0x46534B4C`). -/
@[expose] def sfMagic : Nat := 0x46534B4C

/-- Fixed `LKSF` header byte size (`LK_SF_HDR_SIZE = 20`: 5 × `u32`). -/
@[expose] def sfHdrSize : Nat := 20

/-- Maximum items per name/level/expr/decl table (`LK_SF_MAX_TABLE_ITEMS = 65536`). -/
@[expose] def sfMaxTableItems : Nat := 65536

/-- Maximum UTF-8 string byte length (`LK_SF_MAX_STR_LEN = 65536`). -/
@[expose] def sfMaxStrLen : Nat := 65536

/-- Maximum index-list or constructor-list length (`LK_SF_MAX_LIST_LEN = 256`). -/
@[expose] def sfMaxListLen : Nat := 256

/-- Maximum multi-limb `Nat` literal word count (`LK_SF_MAX_LIMBS = 4096`). -/
@[expose] def sfMaxLimbs : Nat := 4096

/-- Maximum mutual inductive types in one `LK_DECL_INDUCT` (`Decode.lean:1555`). -/
@[expose] def sfMaxIndTypes : Nat := 64

/-- Read 1 unsigned byte (`lk_sf_cur_u8`). -/
@[expose] def sfDecU8 : List UInt8 → Option (Nat × List UInt8)
  | b :: r => some (b.toNat, r)
  | [] => none

/-- Read a 32-bit little-endian unsigned integer (`lk_sf_cur_u32`). -/
@[expose] def sfDecU32 : List UInt8 → Option (Nat × List UInt8)
  | b0 :: b1 :: b2 :: b3 :: r =>
    some (b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat)), r)
  | _ => none

/-- Read a 64-bit little-endian unsigned integer (`lk_sf_cur_u64`). -/
@[expose] def sfDecU64 : List UInt8 → Option (Nat × List UInt8)
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: r =>
    let lo := b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat))
    let hi := b4.toNat + 256 * (b5.toNat + 256 * (b6.toNat + 256 * b7.toNat))
    some (lo + 4294967296 * hi, r)
  | _ => none

/-- Read exactly `n` raw bytes from the cursor. -/
@[expose] def sfDecBytesExact : Nat → List UInt8 → Option (List UInt8 × List UInt8)
  | 0, bs => some ([], bs)
  | k + 1, b :: r => (sfDecBytesExact k r).map fun (xs, rem) => (b :: xs, rem)
  | _ + 1, [] => none

/-- Read a length-prefixed UTF-8 byte string (`slen ≤ 65536`, `lk_sf_dec_string`). -/
@[expose] def sfDecString (bs : List UInt8) : Option (List UInt8 × List UInt8) :=
  (sfDecU32 bs).bind fun (slen, bs1) =>
    if slen > sfMaxStrLen then none else sfDecBytesExact slen bs1

/-- Read `cnt` `u32` indices from `tbl` into a `List α`. -/
@[expose] def sfDecIdxListAux {α : Type} (tbl : Array α) :
    Nat → List UInt8 → Option (List α × List UInt8)
  | 0, bs => some ([], bs)
  | k + 1, bs =>
    (sfDecU32 bs).bind fun (idx, bs1) =>
      (tbl[idx]?).bind fun x =>
        (sfDecIdxListAux tbl k bs1).map fun (xs, bs2) => (x :: xs, bs2)

/-- Read a length-prefixed index list (`cnt ≤ 256`, `lk_sf_dec_idx_list`). -/
@[expose] def sfDecIdxList {α : Type} (tbl : Array α) (bs : List UInt8) :
    Option (List α × List UInt8) :=
  (sfDecU32 bs).bind fun (cnt, bs1) =>
    if cnt > sfMaxListLen then none else sfDecIdxListAux tbl cnt bs1

/-- Decode `BinderInfo` from low 2 bits (`lk_expr_mk_{lam,forall}` masks `bi &&& 3`). -/
@[expose] def sfDecBinderInfo : Nat → LkBinderInfo
  | 0 => .default
  | 1 => .implicit
  | 2 => .strictImplicit
  | _ => .instImplicit

/-- Decode `DefinitionSafety` matching `lk_defn_val_mk` (`(safety <= 2) ? safety : 0`). -/
@[expose] def sfDecSafetyClamp : Nat → LkDefSafety
  | 1 => .safeDef
  | 2 => .partialDef
  | _ => .unsafeDef

/-- Decode `QuotKind` matching `lk_quot_val_mk` (`(kind <= 3) ? kind : 0`). -/
@[expose] def sfDecQuotKindClamp : Nat → LkQuotKind
  | 1 => .ctor
  | 2 => .lift
  | 3 => .ind
  | _ => .type

/-- Read `k` little-endian 64-bit limbs. -/
@[expose] def sfDecLimbsAux : Nat → List UInt8 → Option (List Nat × List UInt8)
  | 0, bs => some ([], bs)
  | k + 1, bs =>
    (sfDecU64 bs).bind fun (w, bs1) =>
      (sfDecLimbsAux k bs1).map fun (ws, bs2) => (w :: ws, bs2)

/-- Reconstruct a `Nat` from little-endian 64-bit limbs. -/
@[expose] def sfLimbsToNat : List Nat → Nat
  | [] => 0
  | w :: ws => w + (2 ^ 64) * sfLimbsToNat ws

/-! ## 2. Pure Item & Table Decoders (`Name`, `Level`, `Expr`, `CInfo`, `Decl`, `File`) -/

/-- Decode one `LkName` entry referencing prior `names` (`lk_sf_dec_names` loop body). -/
@[expose] def sfDecodeNamePure (names : Array LkName) (bs : List UInt8) :
    Option (LkName × List UInt8) :=
  (sfDecU8 bs).bind fun (tag, bs1) =>
    if tag == 0 then some (.anonymous, bs1)
    else if tag == 1 then
      (sfDecU32 bs1).bind fun (pre, bs2) =>
        (names[pre]?).bind fun pnm =>
          (sfDecString bs2).map fun (s, bs3) => (.str pnm s, bs3)
    else if tag == 2 then
      (sfDecU32 bs1).bind fun (pre, bs2) =>
        (sfDecU64 bs2).bind fun (numV, bs3) =>
          (names[pre]?).map fun pnm => (.num pnm numV, bs3)
    else none

/-- Decode `k` sequential `LkName` entries into `acc`. -/
@[expose] def sfDecodeNamesPure :
    Nat → Array LkName → List UInt8 → Option (Array LkName × List UInt8)
  | 0, acc, bs => some (acc, bs)
  | k + 1, acc, bs =>
    (sfDecodeNamePure acc bs).bind fun (nm, bs1) =>
      sfDecodeNamesPure k (acc.push nm) bs1

/-- Decode one `LkLevel` entry referencing `names` and prior `levels` (`lk_sf_dec_levels` loop
body, enforcing `LK_LEVEL_MAX_DEPTH = 0xFFFFFF` matching `lk_level_mk_{succ,max_raw,imax_raw}`). -/
@[expose] def sfDecodeLevelPure (names : Array LkName) (levels : Array LkLevel)
    (bs : List UInt8) : Option (LkLevel × List UInt8) :=
  (sfDecU8 bs).bind fun (tag, bs1) =>
    if tag == 0 then some (.zero, bs1)
    else if tag == 1 then
      (sfDecU32 bs1).bind fun (u, bs2) =>
        (levels[u]?).bind fun lu =>
          if lu.structDepth + 1 > lkLevelMaxDepth then none else some (.succ lu, bs2)
    else if tag == 2 || tag == 3 then
      (sfDecU32 bs1).bind fun (u, bs2) =>
        (sfDecU32 bs2).bind fun (v, bs3) =>
          (levels[u]?).bind fun lu =>
            (levels[v]?).bind fun lv =>
              if Nat.max lu.structDepth lv.structDepth + 1 > lkLevelMaxDepth then none
              else some (if tag == 2 then .max lu lv else .imax lu lv, bs3)
    else if tag == 4 then
      (sfDecU32 bs1).bind fun (ni, bs2) =>
        (names[ni]?).map fun nm => (.param nm, bs2)
    else none

/-- Decode `k` sequential `LkLevel` entries into `acc`. -/
@[expose] def sfDecodeLevelsPure (names : Array LkName) :
    Nat → Array LkLevel → List UInt8 → Option (Array LkLevel × List UInt8)
  | 0, acc, bs => some (acc, bs)
  | k + 1, acc, bs =>
    (sfDecodeLevelPure names acc bs).bind fun (lv, bs1) =>
      sfDecodeLevelsPure names k (acc.push lv) bs1

/-- Decode one `LkExpr` entry referencing `names`, `levels`, and prior `exprs`
(`lk_sf_dec_expr_one`, enforcing `bv < lkExprMaxBvr` on `.bvar` matching `lk_expr_mk_bvar`). -/
@[expose] def sfDecodeExprPure (names : Array LkName) (levels : Array LkLevel)
    (exprs : Array LkExpr) (bs : List UInt8) : Option (LkExpr × List UInt8) :=
  (sfDecU8 bs).bind fun (tag, bs1) =>
    if tag == 0 then
      (sfDecU64 bs1).bind fun (bv, bs2) =>
        if bv < lkExprMaxBvr then some (.bvar bv, bs2) else none
    else if tag == 3 then
      (sfDecU32 bs1).bind fun (li, bs2) =>
        (levels[li]?).map fun lv => (.sort lv, bs2)
    else if tag == 4 then
      (sfDecU32 bs1).bind fun (ni, bs2) =>
        (names[ni]?).bind fun nm =>
          (sfDecIdxList levels bs2).map fun (lvs, bs3) => (.const nm lvs, bs3)
    else if tag == 5 then
      (sfDecU32 bs1).bind fun (fi, bs2) =>
        (sfDecU32 bs2).bind fun (ai, bs3) =>
          (exprs[fi]?).bind fun fe =>
            (exprs[ai]?).map fun ae => (.app fe ae, bs3)
    else if tag == 6 || tag == 7 then
      (sfDecU32 bs1).bind fun (ni, bs2) =>
        (sfDecU32 bs2).bind fun (ti, bs3) =>
          (sfDecU32 bs3).bind fun (biE, bs4) =>
            (sfDecU8 bs4).bind fun (binfo, bs5) =>
              (names[ni]?).bind fun nm =>
                (exprs[ti]?).bind fun te =>
                  (exprs[biE]?).map fun be =>
                    let bi := sfDecBinderInfo (binfo % 4)
                    (if tag == 6 then .lam nm te be bi else .forallE nm te be bi, bs5)
    else if tag == 8 then
      (sfDecU32 bs1).bind fun (ni, bs2) =>
        (sfDecU32 bs2).bind fun (ti, bs3) =>
          (sfDecU32 bs3).bind fun (vi, bs4) =>
            (sfDecU32 bs4).bind fun (bdi, bs5) =>
              (sfDecU8 bs5).bind fun (nd, bs6) =>
                (names[ni]?).bind fun nm =>
                  (exprs[ti]?).bind fun te =>
                    (exprs[vi]?).bind fun ve =>
                      (exprs[bdi]?).map fun bde => (.letE nm te ve bde (nd != 0), bs6)
    else if tag == 9 then
      (sfDecU64 bs1).map fun (v, bs2) => (.lit (.natVal v), bs2)
    else if tag == 10 then
      (sfDecString bs1).map fun (s, bs2) => (.lit (.strVal s), bs2)
    else if tag == 11 then
      (sfDecU32 bs1).bind fun (ni, bs2) =>
        (sfDecU64 bs2).bind fun (fidx, bs3) =>
          (sfDecU32 bs3).bind fun (si, bs4) =>
            (names[ni]?).bind fun nm =>
              (exprs[si]?).map fun se => (.proj nm fidx se, bs4)
    else if tag == 12 then
      (sfDecU32 bs1).bind fun (nl, bs2) =>
        if nl > sfMaxLimbs then none
        else (sfDecLimbsAux nl bs2).map fun (ls, bs3) => (.lit (.natVal (sfLimbsToNat ls)), bs3)
    else if tag == 13 then
      (sfDecU32 bs1).bind fun (ei, bs2) =>
        (exprs[ei]?).map fun ee => (.mdata [] ee, bs2)
    else none

/-- Decode `k` sequential `LkExpr` entries into `acc`. -/
@[expose] def sfDecodeExprsPure (names : Array LkName) (levels : Array LkLevel) :
    Nat → Array LkExpr → List UInt8 → Option (Array LkExpr × List UInt8)
  | 0, acc, bs => some (acc, bs)
  | k + 1, acc, bs =>
    (sfDecodeExprPure names levels acc bs).bind fun (ex, bs1) =>
      sfDecodeExprsPure names levels k (acc.push ex) bs1

/-- Decode `ReducibilityHints` (`lk_sf_dec_hints`: `u8 kind`, `u32 height`). -/
@[expose] def sfDecHints (bs : List UInt8) : Option (LkReducibilityHints × List UInt8) :=
  (sfDecU8 bs).bind fun (hk, bs1) =>
    (sfDecU32 bs1).bind fun (hh, bs2) =>
      if hk == 0 then some (.opaqueHint, bs2)
      else if hk == 1 then some (.abbrevHint, bs2)
      else if hk == 2 then some (.regularHint (BitVec.ofNat 32 hh), bs2)
      else none

/-- Decode `LkConstantVal` (`lk_sf_dec_cval`: `ni`, `lparams`, `ti`). -/
@[expose] def sfDecCVal (names : Array LkName) (exprs : Array LkExpr) (bs : List UInt8) :
    Option (LkConstantVal × List UInt8) :=
  (sfDecU32 bs).bind fun (ni, bs1) =>
    (names[ni]?).bind fun nm =>
      (sfDecIdxList names bs1).bind fun (lps, bs2) =>
        (sfDecU32 bs2).bind fun (ti, bs3) =>
          (exprs[ti]?).map fun ty => ({ name := nm, levelParams := lps, type := ty }, bs3)

/-- Decode `k` inductive constructors `(cni, cti)` (`lk_sf_dec_indtype` loop). -/
@[expose] def sfDecCtorsPure (names : Array LkName) (exprs : Array LkExpr) :
    Nat → List UInt8 → Option (List LkConstructor × List UInt8)
  | 0, bs => some ([], bs)
  | k + 1, bs =>
    (sfDecU32 bs).bind fun (cni, bs1) =>
      (sfDecU32 bs1).bind fun (cti, bs2) =>
        (names[cni]?).bind fun cnm =>
          (exprs[cti]?).bind fun cty =>
            (sfDecCtorsPure names exprs k bs2).map fun (rest, bs3) =>
              ({ name := cnm, type := cty } :: rest, bs3)

/-- Decode one `LkInductiveType` (`lk_sf_dec_indtype`). -/
@[expose] def sfDecIndType (names : Array LkName) (exprs : Array LkExpr) (bs : List UInt8) :
    Option (LkInductiveType × List UInt8) :=
  (sfDecU32 bs).bind fun (ni, bs1) =>
    (sfDecU32 bs1).bind fun (ti, bs2) =>
      (sfDecU32 bs2).bind fun (nc, bs3) =>
        if nc > sfMaxListLen then none
        else
          (names[ni]?).bind fun nm =>
            (exprs[ti]?).bind fun ty =>
              (sfDecCtorsPure names exprs nc bs3).map fun (ctors, bs4) =>
                ({ name := nm, type := ty, ctors := ctors }, bs4)

/-- Decode `k` sequential `LkInductiveType` entries. -/
@[expose] def sfDecIndTypesPure (names : Array LkName) (exprs : Array LkExpr) :
    Nat → List UInt8 → Option (List LkInductiveType × List UInt8)
  | 0, bs => some ([], bs)
  | k + 1, bs =>
    (sfDecIndType names exprs bs).bind fun (it, bs1) =>
      (sfDecIndTypesPure names exprs k bs1).map fun (rest, bs2) => (it :: rest, bs2)

/-- Decode one pinned `LkConstInfo` entry matching `lk_sf_dec_pin_one` (`Decode.lean:1740-1847`),
returning `((name, cinfo, pinKind), rest)` across all 5 supported pin kinds (`0 = thm`,
`1 = defn`, `2 = induct` with Lean `4.38.0` 7-flag byte, `3 = ctor`, `5 = quot`). -/
@[expose] def sfDecodeCInfoPure (names : Array LkName) (exprs : Array LkExpr) (bs : List UInt8) :
    Option ((LkName × LkConstInfo × Nat) × List UInt8) :=
  (sfDecU8 bs).bind fun (pk, bs1) =>
    (sfDecCVal names exprs bs1).bind fun (cv, bs2) =>
      if pk == 0 then
        (sfDecU32 bs2).bind fun (vi, bs3) =>
          (exprs[vi]?).map fun val =>
            ((cv.name, .thmInfo { toConstantVal := cv, value := val, all := [] }, pk), bs3)
      else if pk == 1 then
        (sfDecU32 bs2).bind fun (vi, bs3) =>
          (exprs[vi]?).bind fun val =>
            (sfDecHints bs3).bind fun (hints, bs4) =>
              (sfDecU8 bs4).map fun (saf, bs5) =>
                let dv : LkDefinitionVal :=
                  { toConstantVal := cv, value := val, hints := hints
                  , safety := sfDecSafetyClamp saf, all := [] }
                ((cv.name, .defnInfo dv, pk), bs5)
      else if pk == 2 then
        (sfDecU64 bs2).bind fun (np, bs3) =>
          (sfDecU64 bs3).bind fun (nidx, bs4) =>
            (sfDecIdxList names bs4).bind fun (all, bs5) =>
              (sfDecIdxList names bs5).bind fun (cts, bs6) =>
                (sfDecU64 bs6).bind fun (nn, bs7) =>
                  (sfDecU8 bs7).map fun (fl, bs8) =>
                    let iv : LkInductiveVal :=
                      { toConstantVal := cv, numParams := np, numIndices := nidx
                      , all := all, ctors := cts, numNested := nn
                      , isRec := (fl &&& 1) != 0, isUnsafe := (fl &&& 2) != 0
                      , isImpredicative := (fl &&& 4) != 0, isK := (fl &&& 8) != 0
                      , hasProjections := (fl &&& 16) != 0, hasEta := (fl &&& 32) != 0
                      , hasLargeElim := (fl &&& 64) != 0, isReflexive := false }
                    ((cv.name, .inductInfo iv, pk), bs8)
      else if pk == 3 then
        (sfDecU32 bs2).bind fun (indI, bs3) =>
          (names[indI]?).bind fun indNm =>
            (sfDecU64 bs3).bind fun (cidx, bs4) =>
              (sfDecU64 bs4).bind fun (np, bs5) =>
                (sfDecU64 bs5).bind fun (nf, bs6) =>
                  (sfDecU8 bs6).map fun (iu, bs7) =>
                    let ct : LkConstructorVal :=
                      { toConstantVal := cv, induct := indNm, cidx := cidx
                      , numParams := np, numFields := nf, isUnsafe := iu != 0 }
                    ((cv.name, .ctorInfo ct, pk), bs7)
      else if pk == 5 then
        (sfDecU8 bs2).map fun (qk, bs3) =>
          let qv : LkQuotVal := { toConstantVal := cv, kind := sfDecQuotKindClamp qk }
          ((cv.name, .quotInfo qv, pk), bs3)
      else none

/-- Decode one `LkDecl` entry matching `lk_sf_dec_decl_one` (`Decode.lean:1502-1596`):
supports `0 = AXIOM`, `1 = DEFN`, `2 = THM`, `4 = QUOT`, and `6 = INDUCT`, and fails closed
(`none`) on unsupported `3 = OPAQUE`, `5 = MUTUAL_DEFN`, and tags `≥ 7`. -/
@[expose] def sfDecodeDeclPure (names : Array LkName) (exprs : Array LkExpr) (bs : List UInt8) :
    Option (LkDecl × List UInt8) :=
  (sfDecU8 bs).bind fun (tag, bs1) =>
    if tag == 4 then some (.quotDecl, bs1)
    else if tag == 0 then
      (sfDecCVal names exprs bs1).bind fun (cv, bs2) =>
        (sfDecU8 bs2).map fun (iu, bs3) =>
          (.axDecl { toConstantVal := cv, isUnsafe := iu != 0 }, bs3)
    else if tag == 1 then
      (sfDecCVal names exprs bs1).bind fun (cv, bs2) =>
        (sfDecU32 bs2).bind fun (vi, bs3) =>
          (exprs[vi]?).bind fun val =>
            (sfDecHints bs3).bind fun (hints, bs4) =>
              (sfDecU8 bs4).map fun (saf, bs5) =>
                let dv : LkDefinitionVal :=
                  { toConstantVal := cv, value := val, hints := hints
                  , safety := sfDecSafetyClamp saf, all := [] }
                (.defnDecl dv, bs5)
    else if tag == 2 then
      (sfDecCVal names exprs bs1).bind fun (cv, bs2) =>
        (sfDecU32 bs2).bind fun (vi, bs3) =>
          (exprs[vi]?).map fun val =>
            (.thmDecl { toConstantVal := cv, value := val, all := [] }, bs3)
    else if tag == 6 then
      (sfDecIdxList names bs1).bind fun (lps, bs2) =>
        (sfDecU64 bs2).bind fun (np, bs3) =>
          (sfDecU8 bs3).bind fun (iu, bs4) =>
            (sfDecU32 bs4).bind fun (nt, bs5) =>
              if nt == 0 || nt > sfMaxIndTypes then none
              else (sfDecIndTypesPure names exprs nt bs5).map fun (tys, bs6) =>
                (.inductDecl lps np tys (iu != 0), bs6)
    else none

/-- Decode `k` sequential `LkDecl` entries. -/
@[expose] def sfDecodeDeclsPure (names : Array LkName) (exprs : Array LkExpr) :
    Nat → List UInt8 → Option (List LkDecl × List UInt8)
  | 0, bs => some ([], bs)
  | k + 1, bs =>
    (sfDecodeDeclPure names exprs bs).bind fun (d, bs1) =>
      (sfDecodeDeclsPure names exprs k bs1).map fun (ds, bs2) => (d :: ds, bs2)

/-- **Pure Mathematical `LKSF` File Decoder (`sfDecodeFilePure`)**:
exact byte-for-byte mathematical mirror of `SingleFile/Decode.lean:lk_sf_decode_file`
(`LKSF` magic `0x46534B4C`, 20-byte header, `≤ 65536` per-table caps, bottom-up
`names`/`levels`/`exprs`/`decls` tables, and exact trailing-byte exhaustion). -/
@[expose] def sfDecodeFilePure (bs : List UInt8) : Option (List LkDecl) :=
  if bs.length < sfHdrSize then none
  else
    (sfDecU32 bs).bind fun (magic, bs1) =>
    (sfDecU32 bs1).bind fun (nNames, bs2) =>
    (sfDecU32 bs2).bind fun (nLevels, bs3) =>
    (sfDecU32 bs3).bind fun (nExprs, bs4) =>
    (sfDecU32 bs4).bind fun (nDecls, bs5) =>
      if magic != sfMagic || nNames > sfMaxTableItems || nLevels > sfMaxTableItems ||
          nExprs > sfMaxTableItems || nDecls > sfMaxTableItems then none
      else
        (sfDecodeNamesPure nNames #[] bs5).bind fun (names, bs6) =>
        (sfDecodeLevelsPure names nLevels #[] bs6).bind fun (levels, bs7) =>
        (sfDecodeExprsPure names levels nExprs #[] bs7).bind fun (exprs, bs8) =>
        (sfDecodeDeclsPure names exprs nDecls bs8).bind fun (decls, bs9) =>
          if bs9.isEmpty then some decls else none

/-! ## 3. Structural Invariants & Concrete Sanity Checks (`<= std3`) -/

private theorem sfDecIdxListAux_mem {α : Type} {tbl : Array α} {k : Nat}
    {bs rem : List UInt8} {xs : List α}
    (h : sfDecIdxListAux tbl k bs = some (xs, rem)) :
    ∀ x ∈ xs, ∃ i : Fin tbl.size, tbl[i] = x := by
  induction k generalizing bs xs with
  | zero =>
    simp only [sfDecIdxListAux, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, _⟩; intro _ hm; cases hm
  | succ k ih =>
    unfold sfDecIdxListAux at h
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    rcases h with ⟨⟨idx, bs1⟩, _, x0, hget, ⟨xs0, bs2⟩, hrest, hEq⟩
    cases hEq
    intro x hm
    rcases List.mem_cons.mp hm with rfl | hm'
    · obtain ⟨hlt, hg⟩ := Array.getElem?_eq_some_iff.mp hget
      exact ⟨⟨idx, hlt⟩, hg⟩
    · exact ih hrest x hm'

private theorem sfDecIdxList_mem {α : Type} {tbl : Array α} {bs rem : List UInt8} {xs : List α}
    (h : sfDecIdxList tbl bs = some (xs, rem)) :
    ∀ x ∈ xs, ∃ i : Fin tbl.size, tbl[i] = x := by
  unfold sfDecIdxList at h
  simp only [Option.bind_eq_some_iff] at h
  rcases h with ⟨⟨cnt, bs1⟩, _, h2⟩
  split at h2
  · cases h2
  · exact sfDecIdxListAux_mem h2

/-- Every level decoded by `sfDecodeLevelPure` satisfies `LkLevel.DepthBounded`! -/
theorem sfDecodeLevelPure_depthBounded {names : Array LkName} {levels : Array LkLevel}
    {bs rem : List UInt8} {lv : LkLevel}
    (h : sfDecodeLevelPure names levels bs = some (lv, rem)) :
    lv.DepthBounded := by
  unfold sfDecodeLevelPure at h
  simp only [Option.bind_eq_some_iff] at h
  rcases h with ⟨⟨tag, bs1⟩, _, h1⟩
  split at h1
  · cases h1; show 0 ≤ lkLevelMaxDepth; decide
  · split at h1
    · simp only [Option.bind_eq_some_iff] at h1
      rcases h1 with ⟨⟨u, bs2⟩, _, lu, _, h2⟩
      split at h2
      · cases h2
      · cases h2; unfold LkLevel.DepthBounded LkLevel.structDepth; omega
    · split at h1
      · simp only [Option.bind_eq_some_iff] at h1
        rcases h1 with ⟨⟨u, bs2⟩, _, ⟨v, bs3⟩, _, lu, _, lv0, _, h2⟩
        split at h2
        · cases h2
        · cases h2; split <;> (unfold LkLevel.DepthBounded LkLevel.structDepth; omega)
      · split at h1
        · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h1
          rcases h1 with ⟨⟨ni, bs2⟩, _, nm, _, h2⟩
          cases h2; show 0 ≤ lkLevelMaxDepth; decide
        · cases h1

/-- Every expression decoded by `sfDecodeExprPure` from `DepthBounded` levels and
`BVarRangeBounded` prior expressions is itself `BVarRangeBounded`! -/
theorem sfDecodeExprPure_bvarRangeBounded {names : Array LkName} {levels : Array LkLevel}
    {exprs : Array LkExpr} {bs rem : List UInt8} {ex : LkExpr}
    (hLvs : ∀ (i : Fin levels.size), levels[i].DepthBounded)
    (hExs : ∀ (i : Fin exprs.size), exprs[i].BVarRangeBounded)
    (h : sfDecodeExprPure names levels exprs bs = some (ex, rem)) :
    ex.BVarRangeBounded := by
  unfold sfDecodeExprPure at h
  simp only [Option.bind_eq_some_iff] at h
  rcases h with ⟨⟨tag, bs1⟩, _, h1⟩
  split at h1
  · simp only [Option.bind_eq_some_iff] at h1
    rcases h1 with ⟨⟨bv, bs2⟩, _, h2⟩
    split at h2
    · cases h2; assumption
    · cases h2
  · split at h1
    · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h1
      rcases h1 with ⟨⟨li, bs2⟩, _, lv, hget, h2⟩
      cases h2; obtain ⟨hlt, hg⟩ := Array.getElem?_eq_some_iff.mp hget
      exact hg ▸ hLvs ⟨li, hlt⟩
    · split at h1
      · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h1
        rcases h1 with ⟨⟨ni, bs2⟩, _, nm, _, ⟨lvs, bs3⟩, hidx, h2⟩
        cases h2; intro u hu; obtain ⟨i, hi⟩ := sfDecIdxList_mem hidx u hu; exact hi ▸ hLvs i
      · split at h1
        · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h1
          rcases h1 with ⟨⟨fi, bs2⟩, _, ⟨ai, bs3⟩, _, fe, hf, ae, ha, h2⟩
          cases h2
          obtain ⟨hfl, hfg⟩ := Array.getElem?_eq_some_iff.mp hf
          obtain ⟨hal, hag⟩ := Array.getElem?_eq_some_iff.mp ha
          exact ⟨hfg ▸ hExs ⟨fi, hfl⟩, hag ▸ hExs ⟨ai, hal⟩⟩
        · split at h1
          · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h1
            rcases h1 with ⟨⟨ni, bs2⟩, _, ⟨ti, bs3⟩, _, ⟨biE, bs4⟩, _, ⟨_, bs5⟩, _,
              _, _, te, ht, be, hb, h2⟩
            cases h2
            obtain ⟨htl, htg⟩ := Array.getElem?_eq_some_iff.mp ht
            obtain ⟨hbl, hbg⟩ := Array.getElem?_eq_some_iff.mp hb
            split <;> exact ⟨htg ▸ hExs ⟨ti, htl⟩, hbg ▸ hExs ⟨biE, hbl⟩⟩
          · split at h1
            · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h1
              rcases h1 with ⟨⟨ni, bs2⟩, _, ⟨ti, bs3⟩, _, ⟨vi, bs4⟩, _, ⟨bdi, bs5⟩, _,
                ⟨_, bs6⟩, _, _, _, te, ht, ve, hv, bde, hb, h2⟩
              cases h2
              obtain ⟨htl, htg⟩ := Array.getElem?_eq_some_iff.mp ht
              obtain ⟨hvl, hvg⟩ := Array.getElem?_eq_some_iff.mp hv
              obtain ⟨hbl, hbg⟩ := Array.getElem?_eq_some_iff.mp hb
              exact ⟨htg ▸ hExs ⟨ti, htl⟩, hvg ▸ hExs ⟨vi, hvl⟩, hbg ▸ hExs ⟨bdi, hbl⟩⟩
            · split at h1
              · simp only [Option.map_eq_some_iff] at h1
                rcases h1 with ⟨_, _, h2⟩; cases h2; trivial
              · split at h1
                · simp only [Option.map_eq_some_iff] at h1
                  rcases h1 with ⟨_, _, h2⟩; cases h2; trivial
                · split at h1
                  · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h1
                    rcases h1 with ⟨⟨ni, bs2⟩, _, ⟨_, bs3⟩, _, ⟨si, bs4⟩, _, _, _, se, hs, h2⟩
                    cases h2
                    obtain ⟨hsl, hsg⟩ := Array.getElem?_eq_some_iff.mp hs
                    exact hsg ▸ hExs ⟨si, hsl⟩
                  · split at h1
                    · simp only [Option.bind_eq_some_iff] at h1
                      rcases h1 with ⟨⟨nl, bs2⟩, _, h2⟩
                      split at h2
                      · cases h2
                      · simp only [Option.map_eq_some_iff] at h2
                        rcases h2 with ⟨_, _, h3⟩; cases h3; trivial
                    · split at h1
                      · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h1
                        rcases h1 with ⟨⟨ei, bs2⟩, _, ee, he, h2⟩
                        cases h2
                        obtain ⟨hel, heg⟩ := Array.getElem?_eq_some_iff.mp he
                        exact heg ▸ hExs ⟨ei, hel⟩
                      · cases h1

/-- Little-endian 4-byte `u32` encoder (matches `FullWpPlain.sfU32LE`). -/
@[expose] def sfEncU32LE (n : Nat) : List UInt8 :=
  [ UInt8.ofNat (n % 256), UInt8.ofNat ((n / 256) % 256)
  , UInt8.ofNat ((n / 65536) % 256), UInt8.ofNat ((n / 16777216) % 256) ]

/-- Little-endian 4-byte `u32` reader at byte offset `off` (matches `FullWpPlain.sfReadU32LE`). -/
@[expose] def sfPeekU32LE (bs : List UInt8) (off : Nat) : Nat :=
  let b0 := (bs.getD off 0).toNat
  let b1 := (bs.getD (off + 1) 0).toNat
  let b2 := (bs.getD (off + 2) 0).toNat
  let b3 := (bs.getD (off + 3) 0).toNat
  b0 + 256 * b1 + 65536 * b2 + 16777216 * b3

/-- Encode a 1-declaration safe opaque `def <name> : Sort <tyIdx> := Sort 0` flat `LKSF` stream
(byte-for-byte identical to `FullWpPlain.sfEncodeOneSortDefStream`). -/
@[expose] def sfEncOneSortDefStream (nmBytes : List UInt8) (tyIdx : Nat) : List UInt8 :=
  sfEncU32LE 0x46534B4C ++ sfEncU32LE 2 ++ sfEncU32LE 2 ++ sfEncU32LE 2 ++ sfEncU32LE 1 ++
  [0] ++ ([1] ++ sfEncU32LE 0 ++ sfEncU32LE nmBytes.length ++ nmBytes) ++
  [0] ++ ([1] ++ sfEncU32LE 0) ++
  ([3] ++ sfEncU32LE 0) ++ ([3] ++ sfEncU32LE 1) ++
  ([1] ++ sfEncU32LE 1 ++ sfEncU32LE 0 ++ sfEncU32LE tyIdx ++ sfEncU32LE 0 ++
    [0] ++ sfEncU32LE 0 ++ [1])

/-- Concrete 71-byte `LKSF` stream for `def P0 : Sort 1 := Sort 0`
(definitionally equal to `FullWpPlain.sfStreamDefP0`). -/
@[expose] def sfStreamDefP0 : List UInt8 :=
  sfEncOneSortDefStream [0x50, 0x30] 1

/-- Concrete 77-byte `LKSF` stream for `def bad_sort : Sort 0 := Sort 0`
(definitionally equal to `FullWpPlain.sfStreamBadSort`). -/
@[expose] def sfStreamBadSort : List UInt8 :=
  sfEncOneSortDefStream [0x62, 0x61, 0x64, 0x5F, 0x73, 0x6F, 0x72, 0x74] 0

/-- Decidable malformed-header family (definitionally equal to `FullWpPlain.sfIsBadLksfHeader`). -/
@[expose] def sfIsBadLksfHeader (bs : List UInt8) : Bool :=
  bs.length < 20 ||
  sfPeekU32LE bs 0 != 0x46534B4C ||
  sfPeekU32LE bs 4 > 65536 ||
  sfPeekU32LE bs 8 > 65536 ||
  sfPeekU32LE bs 12 > 65536 ||
  sfPeekU32LE bs 16 > 65536

/-- Declarative `LkDecl` for Plain Witness #1 (`def P0 : Sort 1 := Sort 0`, definitionally equal
to `FullWpPlain.sfDeclDefP0`). -/
@[expose] def defP0Decl : LkDecl :=
  .defnDecl
    { toConstantVal := { name := lkStrName1 "P0", levelParams := [], type := .sort (.succ .zero) }
      value := .sort .zero
      hints := .opaqueHint
      safety := .safeDef
      all := [] }

/-- Declarative `LkDecl` for Negative Witness (`def bad_sort : Sort 0 := Sort 0`, definitionally
equal to `FullWpPlain.sfDeclBadSort`). -/
@[expose] def badSortDecl : LkDecl :=
  .defnDecl
    { toConstantVal := { name := lkStrName1 "bad_sort", levelParams := [], type := .sort .zero }
      value := .sort .zero
      hints := .opaqueHint
      safety := .safeDef
      all := [] }

/-- Concrete sanity check: `sfDecodeFilePure` decodes `sfStreamDefP0` (`71` B) to
`some [defP0Decl]`! -/
theorem sfDecodeFilePure_defP0 : sfDecodeFilePure sfStreamDefP0 = some [defP0Decl] := by
  simp only [defP0Decl, lkStrName1,
    LeanQbe.T.Examples.LeanKernel.Spec.byteArray_toList_eq_data_toList]
  rfl

/-- Concrete sanity check: `sfDecodeFilePure` decodes `sfStreamBadSort` (`77` B) to
`some [badSortDecl]`! -/
theorem sfDecodeFilePure_badSort : sfDecodeFilePure sfStreamBadSort = some [badSortDecl] := by
  simp only [badSortDecl, lkStrName1,
    LeanQbe.T.Examples.LeanKernel.Spec.byteArray_toList_eq_data_toList]
  rfl

/-- Every malformed header stream in `sfIsBadLksfHeader` decodes to `none`. -/
theorem sfDecodeFilePure_badHeader_none {bs : List UInt8}
    (h : sfIsBadLksfHeader bs = true) : sfDecodeFilePure bs = none := by
  unfold sfDecodeFilePure
  by_cases hlt : bs.length < sfHdrSize
  · simp [hlt]
  simp only [hlt, ↓reduceIte]
  match bs with
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: b8 :: b9 :: b10 :: b11 ::
    b12 :: b13 :: b14 :: b15 :: b16 :: b17 :: b18 :: b19 :: rest =>
    have hnotLen : ¬ (rest.length + 20 < 20) := by omega
    unfold sfIsBadLksfHeader sfPeekU32LE at h
    have h1 :
        (b0.toNat + 256 * b1.toNat + 65536 * b2.toNat + 16777216 * b3.toNat != 0x46534B4C ||
         b4.toNat + 256 * b5.toNat + 65536 * b6.toNat + 16777216 * b7.toNat > 65536 ||
         b8.toNat + 256 * b9.toNat + 65536 * b10.toNat + 16777216 * b11.toNat > 65536 ||
         b12.toNat + 256 * b13.toNat + 65536 * b14.toNat + 16777216 * b15.toNat > 65536 ||
         b16.toNat + 256 * b17.toNat + 65536 * b18.toNat + 16777216 * b19.toNat > 65536) =
        true := by
      simpa [hnotLen] using h
    dsimp only [sfDecU32, Option.bind]
    have hbad :
        (b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat)) != sfMagic ||
         b4.toNat + 256 * (b5.toNat + 256 * (b6.toNat + 256 * b7.toNat)) > sfMaxTableItems ||
         b8.toNat + 256 * (b9.toNat + 256 * (b10.toNat + 256 * b11.toNat)) > sfMaxTableItems ||
         b12.toNat + 256 * (b13.toNat + 256 * (b14.toNat + 256 * b15.toNat)) > sfMaxTableItems ||
         b16.toNat + 256 * (b17.toNat + 256 * (b18.toNat + 256 * b19.toNat)) > sfMaxTableItems) =
        true := by
      simp only [Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq, sfMagic, sfMaxTableItems] at h1 ⊢
      rcases h1 with (((h1 | h2) | h3) | h4) | h5
      · left; left; left; left; omega
      · left; left; left; right; exact decide_eq_true (by omega)
      · left; left; right; exact decide_eq_true (by omega)
      · left; right; exact decide_eq_true (by omega)
      · right; exact decide_eq_true (by omega)
    simp [hbad]
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | [_, _, _, _, _, _]
  | [_, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _, _]
  | [_, _, _, _, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _, _, _, _]
  | [_, _, _, _, _, _, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _, _, _, _, _, _]
  | [_, _, _, _, _, _, _, _, _, _, _, _, _, _]
  | [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _]
  | [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _]
  | [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _]
  | [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _]
  | [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] =>
    simp [sfHdrSize] at hlt

end

/-! ## 4. `#assert_std3` Axiom Hygiene Guards -/

#assert_std3 sfMagic
#assert_std3 sfHdrSize
#assert_std3 sfMaxTableItems
#assert_std3 sfMaxStrLen
#assert_std3 sfMaxListLen
#assert_std3 sfMaxLimbs
#assert_std3 sfMaxIndTypes
#assert_std3 sfDecU8
#assert_std3 sfDecU32
#assert_std3 sfDecU64
#assert_std3 sfDecBytesExact
#assert_std3 sfDecString
#assert_std3 sfDecIdxListAux
#assert_std3 sfDecIdxList
#assert_std3 sfDecBinderInfo
#assert_std3 sfDecSafetyClamp
#assert_std3 sfDecQuotKindClamp
#assert_std3 sfDecLimbsAux
#assert_std3 sfLimbsToNat
#assert_std3 sfDecHints
#assert_std3 sfDecCVal
#assert_std3 sfDecCtorsPure
#assert_std3 sfDecIndType
#assert_std3 sfDecIndTypesPure
#assert_std3 sfDecodeNamePure
#assert_std3 sfDecodeNamesPure
#assert_std3 sfDecodeLevelPure
#assert_std3 sfDecodeLevelsPure
#assert_std3 sfDecodeExprPure
#assert_std3 sfDecodeExprsPure
#assert_std3 sfDecodeCInfoPure
#assert_std3 sfDecodeDeclPure
#assert_std3 sfDecodeDeclsPure
#assert_std3 sfDecodeFilePure
#assert_std3 sfDecodeLevelPure_depthBounded
#assert_std3 sfDecodeExprPure_bvarRangeBounded
#assert_std3 sfEncU32LE
#assert_std3 sfPeekU32LE
#assert_std3 sfEncOneSortDefStream
#assert_std3 sfStreamDefP0
#assert_std3 sfStreamBadSort
#assert_std3 sfIsBadLksfHeader
#assert_std3 defP0Decl
#assert_std3 badSortDecl
#assert_std3 sfDecodeFilePure_defP0
#assert_std3 sfDecodeFilePure_badSort
#assert_std3 sfDecodeFilePure_badHeader_none

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeSpec
