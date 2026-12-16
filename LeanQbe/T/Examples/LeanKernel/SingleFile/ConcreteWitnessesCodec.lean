/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Native.Spec
public import LeanQbe.T.Native.Arena
public import LeanQbe.T.Native.RoSpec
public import LeanQbe.T.Examples.LeanKernel.Core.Spec
public import LeanQbe.T.Examples.LeanKernel.Env.Spec
public import LeanQbe.T.Examples.LeanKernel.Env.QuotProofs
public import LeanQbe.T.Examples.LeanKernel.Spec.VEnv
public import LeanQbe.T.Examples.LeanKernel.Spec.VDecl
public import LeanQbe.T.Examples.LeanKernel.Spec.Typing
public import LeanQbe.T.Examples.LeanKernel.Spec.Inductive
public import LeanQbe.T.Examples.LeanKernel.Spec.TrExpr
public import LeanQbe.T.Examples.LeanKernel.Spec.TrEnv
public import LeanQbe.T.Examples.LeanKernel.Spec.ModelEnv
public import LeanQbe.T.Examples.LeanKernel.Spec.Cert
public import LeanQbe.T.Examples.LeanKernel.Spec.Consistency
public import LeanQbe.T.Examples.LeanKernel.Spec.CallSafeAdequacy
public import LeanQbe.T.Examples.LeanKernel.Spec.FaithfulLqb0Recs
public import LeanQbe.T.Examples.LeanKernel.Spec.FaithfulLqb0Witness
public import LeanQbe.T.Examples.LeanKernel.Accel.Cert
public import LeanQbe.T.Examples.LeanKernel.Accel.JitWp.Cert
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
public import LeanQbe.T.Examples.LeanKernel.SingleFile.Wp
public import LeanQbe.T.Examples.LeanKernel.SingleFile.ByteSemBridge
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Pure-Lean `LKSF` & `LKMV` Wire Codecs & Declarative-CIC Step Builders

Pure-Lean (`<= std3`, `#assert_std3`, `0` ISA imports, `0` `sorry`, `0` `maxHeartbeats`, `0`
custom axioms) wire codecs, symbolic round-trip proofs, and declarative-CIC step builders backing
`LeanQbe.T.Examples.LeanKernel.SingleFile.ConcreteWitnesses`:

1. **Exact Pure-Lean Wire Decoders (`decodeLksfStream`, `decodeLkmvBlob`, `sfDeclsOf`)**:
   - Byte-for-byte mirror of `SingleFile/Decode.lean`'s `lk_sf_decode_file` (`LKSF`, `0x46534B4C`)
     and `lk_sf_decode_mode_v_blob` (`LKMV`, `u64 total_len` + `0x564D4B4C`), including the active
     Lean `4.38.0` 7-flag `InductiveVal` pin (`pk == 2`) and `ConstructorVal` pin (`pk == 3`) ABIs.
2. **Symbolic Encoders & Exact Round-Trip Theorems (`encLksfStream`, `encLkmvBlob`)**:
   - Supports arbitrary large `Nat` literals (e.g. `encodeMod0 progCopyXor`) without unfolding them
     in `decide`, plus `defn` (`pk == 1`), `induct` (`pk == 2`), and `ctor` (`pk == 3`) pins.
3. **Declarative-CIC Step Builders & `trNatLit` Helpers**:
   - Reusable `sf_addInduct1_step`, `sf_addDefn_step`, `sf_addThm_step`, `sf_const0`, `sf_constB0`,
     and `trNatLit_{wf,hasConst,instL,liftN,inst}` lemmas targeting both `LkSingleFileStepB (≤ 8)`
     and `LkSingleFileStepStd3`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.ConcreteWitnesses

open LeanQbe.T.Native
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.QuotProofs
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.Cert
open LeanQbe.T.Examples.LeanKernel.Spec.Consistency
open LeanQbe.T.Examples.LeanKernel.Spec.CallSafeAdequacy
open LeanQbe.T.Examples.LeanKernel.Spec.FaithfulLqb0Recs
open LeanQbe.T.Examples.LeanKernel.Spec.FaithfulLqb0Witness
open LeanQbe.T.Examples.LeanKernel.Accel
open LeanQbe.T.Examples.LeanKernel.Accel.Cert
open LeanQbe.T.Examples.LeanKernel.Accel.JitWp
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.SingleFile.Wp
open LeanQbe.T.Examples.LeanKernel.SingleFile.ByteSemBridge

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.ConcreteWitnessesCodec leaked arch imports: {arch.toList}"

public section

/-! ## 1. Pure-Lean `LKSF` & `LKMV` Binary Wire Decoders & Encoders -/

/-- Exact magic constant matching `LK_SF_MAGIC` (`"LKSF"` LE) in `SingleFile/Decode.lean`. -/
@[expose] def lkSfMagic : Nat := 0x46534B4C

/-- Exact magic constant matching `LK_MV_MAGIC` (`"LKMV"` LE) in `SingleFile/Decode.lean`. -/
@[expose] def lkMvMagic : Nat := 0x564D4B4C

/-- Sentinel table index matching `LK_SF_NO_IDX` in `SingleFile/Decode.lean`. -/
@[expose] def lkSfNoIdx : Nat := 0xFFFFFFFF

/-- Default concrete arena slab size (`1` MiB = `1048576` B, well above `4096` B). -/
@[expose] def lkSfDefaultSlabLen : Nat := 1048576

/-- Decoded trusted Mode-V pin entry matching `LkSfPinEntry` in `SingleFile/Decode.lean`. -/
structure LkSfPinSpec where
  name     : LkName
  expected : LkConstInfo
  pinKind  : Nat
  deriving DecidableEq, Repr

/-- Decoded caller-owned trusted `LKMV` Mode-V configuration matching `LkSfModeVSpec` in
`SingleFile/Decode.lean`. -/
structure LkSfModeVBlob where
  rslWpName    : Option LkName
  evalWpName   : Option LkName
  resOkHead    : Option LkExpr
  prodMkHead   : Option LkExpr
  csWithinHead : Option LkExpr
  csHead       : Option LkExpr
  pins         : List LkSfPinSpec
  deriving DecidableEq, Repr

/-! ### Pure List-Cursor Binary Decoder Matching `SingleFile/Decode.lean` -/

@[expose] def sfDecU8 : List UInt8 → Option (Nat × List UInt8)
  | b :: r => some (b.toNat, r) | [] => none
@[expose] def sfDecU32 : List UInt8 → Option (Nat × List UInt8)
  | b0 :: b1 :: b2 :: b3 :: r =>
    some (b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat)), r)
  | _ => none
@[expose] def sfDecU64 : List UInt8 → Option (Nat × List UInt8)
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: r =>
    let lo := b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat))
    let hi := b4.toNat + 256 * (b5.toNat + 256 * (b6.toNat + 256 * b7.toNat))
    some (lo + 4294967296 * hi, r)
  | _ => none
@[expose] def sfDecBytesExact : Nat → List UInt8 → Option (List UInt8 × List UInt8)
  | 0, bs => some ([], bs)
  | k + 1, b :: r => (sfDecBytesExact k r).map fun (xs, rem) => (b :: xs, rem)
  | _ + 1, [] => none
@[expose] def sfDecString (bs : List UInt8) : Option (List UInt8 × List UInt8) := do
  let (slen, bs1) ← sfDecU32 bs; if slen > 65536 then none else sfDecBytesExact slen bs1
@[expose] def sfDecIdxListAux {α : Type} (tbl : Array α) :
    Nat → List UInt8 → Option (List α × List UInt8)
  | 0, bs => some ([], bs)
  | k + 1, bs => do
    let (idx, bs1) ← sfDecU32 bs; let x ← tbl[idx]?
    let (xs, bs2) ← sfDecIdxListAux tbl k bs1; some (x :: xs, bs2)
@[expose] def sfDecIdxList {α : Type} (tbl : Array α) (bs : List UInt8) :
    Option (List α × List UInt8) := do
  let (cnt, bs1) ← sfDecU32 bs; if cnt > 256 then none else sfDecIdxListAux tbl cnt bs1
@[expose] def sfDecNamesAux : Nat → Array LkName → List UInt8 → Option (Array LkName × List UInt8)
  | 0, acc, bs => some (acc, bs)
  | k + 1, acc, bs => do
    let (tag, bs1) ← sfDecU8 bs
    if tag == 0 then sfDecNamesAux k (acc.push .anonymous) bs1
    else if tag == 1 then
      let (pre, bs2) ← sfDecU32 bs1; let pnm ← acc[pre]?; let (s, bs3) ← sfDecString bs2
      sfDecNamesAux k (acc.push (.str pnm s)) bs3
    else if tag == 2 then
      let (pre, bs2) ← sfDecU32 bs1; let (numV, bs3) ← sfDecU64 bs2; let pnm ← acc[pre]?
      sfDecNamesAux k (acc.push (.num pnm numV)) bs3
    else none
@[expose] def sfDecLevelsAux (names : Array LkName) :
    Nat → Array LkLevel → List UInt8 → Option (Array LkLevel × List UInt8)
  | 0, acc, bs => some (acc, bs)
  | k + 1, acc, bs => do
    let (tag, bs1) ← sfDecU8 bs
    if tag == 0 then sfDecLevelsAux names k (acc.push .zero) bs1
    else if tag == 1 then
      let (u, bs2) ← sfDecU32 bs1; let lu ← acc[u]?
      sfDecLevelsAux names k (acc.push (.succ lu)) bs2
    else if tag == 2 || tag == 3 then
      let (u, bs2) ← sfDecU32 bs1; let (v, bs3) ← sfDecU32 bs2
      let lu ← acc[u]?; let lv ← acc[v]?
      sfDecLevelsAux names k (acc.push (if tag == 2 then .max lu lv else .imax lu lv)) bs3
    else if tag == 4 then
      let (ni, bs2) ← sfDecU32 bs1; let nm ← names[ni]?
      sfDecLevelsAux names k (acc.push (.param nm)) bs2
    else none
@[expose] def sfDecBinderInfo : Nat → LkBinderInfo
  | 0 => .default | 1 => .implicit | 2 => .strictImplicit | _ => .instImplicit
@[expose] def sfDecLimbsAux : Nat → List UInt8 → Option (List Nat × List UInt8)
  | 0, bs => some ([], bs)
  | k + 1, bs => do
    let (w, bs1) ← sfDecU64 bs; let (ws, bs2) ← sfDecLimbsAux k bs1; some (w :: ws, bs2)
@[expose] def sfLimbsToNat : List Nat → Nat
  | [] => 0 | w :: ws => w + (2 ^ 64) * sfLimbsToNat ws
@[expose] def sfDecExprOne (names : Array LkName) (levels : Array LkLevel)
    (exprs : Array LkExpr) (bs : List UInt8) : Option (LkExpr × List UInt8) := do
  let (tag, bs1) ← sfDecU8 bs
  if tag == 0 then let (bv, bs2) ← sfDecU64 bs1; some (.bvar bv, bs2)
  else if tag == 3 then let (li, bs2) ← sfDecU32 bs1; let lv ← levels[li]?; some (.sort lv, bs2)
  else if tag == 4 then
    let (ni, bs2) ← sfDecU32 bs1; let nm ← names[ni]?
    let (lvs, bs3) ← sfDecIdxList levels bs2; some (.const nm lvs, bs3)
  else if tag == 5 then
    let (fi, bs2) ← sfDecU32 bs1; let (ai, bs3) ← sfDecU32 bs2
    let fe ← exprs[fi]?; let ae ← exprs[ai]?; some (.app fe ae, bs3)
  else if tag == 6 || tag == 7 then
    let (ni, bs2) ← sfDecU32 bs1; let (ti, bs3) ← sfDecU32 bs2
    let (biE, bs4) ← sfDecU32 bs3; let (binfo, bs5) ← sfDecU8 bs4
    let nm ← names[ni]?; let te ← exprs[ti]?; let be ← exprs[biE]?
    let bi := sfDecBinderInfo (binfo % 4)
    some (if tag == 6 then .lam nm te be bi else .forallE nm te be bi, bs5)
  else if tag == 8 then
    let (ni, bs2) ← sfDecU32 bs1; let (ti, bs3) ← sfDecU32 bs2
    let (vi, bs4) ← sfDecU32 bs3; let (bdi, bs5) ← sfDecU32 bs4; let (nd, bs6) ← sfDecU8 bs5
    let nm ← names[ni]?; let te ← exprs[ti]?; let ve ← exprs[vi]?; let bde ← exprs[bdi]?
    some (.letE nm te ve bde (nd != 0), bs6)
  else if tag == 9 then let (v, bs2) ← sfDecU64 bs1; some (.lit (.natVal v), bs2)
  else if tag == 10 then let (s, bs2) ← sfDecString bs1; some (.lit (.strVal s), bs2)
  else if tag == 11 then
    let (ni, bs2) ← sfDecU32 bs1; let (fidx, bs3) ← sfDecU64 bs2; let (si, bs4) ← sfDecU32 bs3
    let nm ← names[ni]?; let se ← exprs[si]?; some (.proj nm fidx se, bs4)
  else if tag == 12 then
    let (nl, bs2) ← sfDecU32 bs1
    if nl > 4096 then none
    else let (ls, bs3) ← sfDecLimbsAux nl bs2; some (.lit (.natVal (sfLimbsToNat ls)), bs3)
  else if tag == 13 then let (ei, bs2) ← sfDecU32 bs1; let ee ← exprs[ei]?; some (.mdata [] ee, bs2)
  else none
@[expose] def sfDecExprsAux (names : Array LkName) (levels : Array LkLevel) :
    Nat → Array LkExpr → List UInt8 → Option (Array LkExpr × List UInt8)
  | 0, acc, bs => some (acc, bs)
  | k + 1, acc, bs => do
    let (ex, bs1) ← sfDecExprOne names levels acc bs; sfDecExprsAux names levels k (acc.push ex) bs1
@[expose] def sfDecHints (bs : List UInt8) : Option (LkReducibilityHints × List UInt8) := do
  let (hk, bs1) ← sfDecU8 bs; let (hh, bs2) ← sfDecU32 bs1
  if hk == 0 then some (.opaqueHint, bs2) else if hk == 1 then some (.abbrevHint, bs2)
  else if hk == 2 then some (.regularHint (BitVec.ofNat 32 hh), bs2) else none
-- Strict fail-closed tag decoding (`> 2` / `> 3` -> `none`), matching `SingleFile/Decode.lean`.
@[expose] def sfDecSafety : Nat → Option LkDefSafety
  | 0 => some .unsafeDef | 1 => some .safeDef | 2 => some .partialDef | _ => none
@[expose] def sfDecQuotKind : Nat → Option LkQuotKind
  | 0 => some .type | 1 => some .ctor | 2 => some .lift | 3 => some .ind | _ => none
@[expose] def sfDecCval (names : Array LkName) (exprs : Array LkExpr) (bs : List UInt8) :
    Option (LkConstantVal × List UInt8) := do
  let (ni, bs1) ← sfDecU32 bs; let nm ← names[ni]?
  let (lps, bs2) ← sfDecIdxList names bs1; let (ti, bs3) ← sfDecU32 bs2; let ty ← exprs[ti]?
  some ({ name := nm, levelParams := lps, type := ty }, bs3)
@[expose] def sfDecCtorsAux (names : Array LkName) (exprs : Array LkExpr) :
    Nat → List UInt8 → Option (List LkConstructor × List UInt8)
  | 0, bs => some ([], bs)
  | k + 1, bs => do
    let (cni, bs1) ← sfDecU32 bs; let (cti, bs2) ← sfDecU32 bs1
    let cnm ← names[cni]?; let cty ← exprs[cti]?
    let (rest, bs3) ← sfDecCtorsAux names exprs k bs2
    some ({ name := cnm, type := cty } :: rest, bs3)
@[expose] def sfDecIndType (names : Array LkName) (exprs : Array LkExpr) (bs : List UInt8) :
    Option (LkInductiveType × List UInt8) := do
  let (ni, bs1) ← sfDecU32 bs; let (ti, bs2) ← sfDecU32 bs1; let (nc, bs3) ← sfDecU32 bs2
  if nc > 256 then none
  else
    let nm ← names[ni]?; let ty ← exprs[ti]?
    let (ctors, bs4) ← sfDecCtorsAux names exprs nc bs3
    some ({ name := nm, type := ty, ctors := ctors }, bs4)
@[expose] def sfDecIndTypesAux (names : Array LkName) (exprs : Array LkExpr) :
    Nat → List UInt8 → Option (List LkInductiveType × List UInt8)
  | 0, bs => some ([], bs)
  | k + 1, bs => do
    let (it, bs1) ← sfDecIndType names exprs bs
    let (rest, bs2) ← sfDecIndTypesAux names exprs k bs1; some (it :: rest, bs2)
@[expose] def sfDecDeclOne (names : Array LkName) (exprs : Array LkExpr) (bs : List UInt8) :
    Option (LkDecl × List UInt8) := do
  let (tag, bs1) ← sfDecU8 bs
  if tag == 4 then some (.quotDecl, bs1)
  else if tag == 0 then
    let (cv, bs2) ← sfDecCval names exprs bs1; let (iu, bs3) ← sfDecU8 bs2
    some (.axDecl { toConstantVal := cv, isUnsafe := iu != 0 }, bs3)
  else if tag == 1 then
    let (cv, bs2) ← sfDecCval names exprs bs1; let (vi, bs3) ← sfDecU32 bs2; let val ← exprs[vi]?
    let (hints, bs4) ← sfDecHints bs3; let (saf, bs5) ← sfDecU8 bs4; let safety ← sfDecSafety saf
    let dv : LkDefinitionVal :=
      { toConstantVal := cv, value := val, hints := hints, safety := safety, all := [] }
    some (.defnDecl dv, bs5)
  else if tag == 2 then
    let (cv, bs2) ← sfDecCval names exprs bs1; let (vi, bs3) ← sfDecU32 bs2; let val ← exprs[vi]?
    some (.thmDecl { toConstantVal := cv, value := val, all := [] }, bs3)
  else if tag == 6 then
    let (lps, bs2) ← sfDecIdxList names bs1; let (np, bs3) ← sfDecU64 bs2
    let (iu, bs4) ← sfDecU8 bs3; let (nt, bs5) ← sfDecU32 bs4
    if nt == 0 || nt > 64 then none
    else let (tys, bs6) ← sfDecIndTypesAux names exprs nt bs5
         some (.inductDecl lps np tys (iu != 0), bs6)
  else none
@[expose] def sfDecDeclsAux (names : Array LkName) (exprs : Array LkExpr) :
    Nat → List UInt8 → Option (List LkDecl × List UInt8)
  | 0, bs => some ([], bs)
  | k + 1, bs => do
    let (d, bs1) ← sfDecDeclOne names exprs bs; let (ds, bs2) ← sfDecDeclsAux names exprs k bs1
    some (d :: ds, bs2)

/-- Exact pure-Lean flat `LKSF` declaration stream decoder mirroring
`SingleFile.Decode.lk_sf_decode_file` (`0` host pointers, `0` Mode-V fields, exact trailing-byte
exhaustion check). -/
@[expose] def decodeLksfStream (bs : List UInt8) : Option (List LkDecl) := do
  if bs.length < 20 then none
  let (magic, bs1) ← sfDecU32 bs; let (nNames, bs2) ← sfDecU32 bs1
  let (nLevels, bs3) ← sfDecU32 bs2; let (nExprs, bs4) ← sfDecU32 bs3
  let (nDecls, bs5) ← sfDecU32 bs4
  if magic != lkSfMagic || nNames > 65536 || nLevels > 65536 ||
      nExprs > 65536 || nDecls > 65536 then none
  let (names, bs6) ← sfDecNamesAux nNames #[] bs5
  let (levels, bs7) ← sfDecLevelsAux names nLevels #[] bs6
  let (exprs, bs8) ← sfDecExprsAux names levels nExprs #[] bs7
  let (decls, bs9) ← sfDecDeclsAux names exprs nDecls bs8
  if bs9.isEmpty then some decls else none

/-- Canonical `NativeInputs → List LkDecl` stream decoder (`ins[0]` untrusted `LKSF` stream)
directly pluggable into `LkSingleFileNativePost{B8,Std3,ModeV}` and
`LkSingleFileDualWitnessCertRoAt`! -/
@[expose] def sfDeclsOf (ins : NativeInputs) : List LkDecl :=
  match ins[0]? with | some bs => (decodeLksfStream bs).getD [] | none => []

@[expose] def sfOptTableGet {α : Type} (tbl : Array α) (idx : Nat) : Option (Option α) :=
  if idx == lkSfNoIdx then some none else (tbl[idx]?).map some

@[expose] def sfDecPinOne (names : Array LkName) (exprs : Array LkExpr) (bs : List UInt8) :
    Option (LkSfPinSpec × List UInt8) := do
  let (pk, bs1) ← sfDecU8 bs; let (ni, bs2) ← sfDecU32 bs1; let nm ← names[ni]?
  let (lps, bs3) ← sfDecIdxList names bs2; let (ti, bs4) ← sfDecU32 bs3; let ty ← exprs[ti]?
  let cv : LkConstantVal := { name := nm, levelParams := lps, type := ty }
  if pk == 0 then
    let (vi, bs5) ← sfDecU32 bs4; let val ← exprs[vi]?
    let tv : LkTheoremVal := { toConstantVal := cv, value := val, all := [] }
    some ({ name := nm, expected := .thmInfo tv, pinKind := pk }, bs5)
  else if pk == 1 then
    let (vi, bs5) ← sfDecU32 bs4; let val ← exprs[vi]?
    let (hints, bs6) ← sfDecHints bs5; let (saf, bs7) ← sfDecU8 bs6; let safety ← sfDecSafety saf
    let dv : LkDefinitionVal :=
      { toConstantVal := cv, value := val, hints := hints, safety := safety, all := [] }
    some ({ name := nm, expected := .defnInfo dv, pinKind := pk }, bs7)
  else if pk == 2 then
    let (np, bs5) ← sfDecU64 bs4; let (nidx, bs6) ← sfDecU64 bs5
    let (all, bs7) ← sfDecIdxList names bs6; let (cts, bs8) ← sfDecIdxList names bs7
    let (nn, bs9) ← sfDecU64 bs8; let (fl, bs10) ← sfDecU8 bs9
    let iv : LkInductiveVal :=
      { toConstantVal := cv, numParams := np, numIndices := nidx, all := all, ctors := cts
      , numNested := nn
      , isRec := (fl &&& 1) != 0, isUnsafe := (fl &&& 2) != 0
      , isImpredicative := (fl &&& 4) != 0, isK := (fl &&& 8) != 0
      , hasProjections := (fl &&& 16) != 0, hasEta := (fl &&& 32) != 0
      , hasLargeElim := (fl &&& 64) != 0, isReflexive := false }
    some ({ name := nm, pinKind := pk, expected := .inductInfo iv }, bs10)
  else if pk == 3 then
    let (indI, bs5) ← sfDecU32 bs4; let indNm ← names[indI]?
    let (cidx, bs6) ← sfDecU64 bs5; let (np, bs7) ← sfDecU64 bs6
    let (nf, bs8) ← sfDecU64 bs7; let (iu, bs9) ← sfDecU8 bs8
    let cv' : LkConstructorVal :=
      { toConstantVal := cv, induct := indNm, cidx := cidx, numParams := np, numFields := nf,
        isUnsafe := iu != 0 }
    some ({ name := nm, pinKind := pk, expected := .ctorInfo cv' }, bs9)
  else if pk == 5 then
    let (qk, bs5) ← sfDecU8 bs4; let qkind ← sfDecQuotKind qk
    let qv : LkQuotVal := { toConstantVal := cv, kind := qkind }
    some ({ name := nm, pinKind := pk, expected := .quotInfo qv }, bs5)
  else none

@[expose] def sfDecPinsAux (names : Array LkName) (exprs : Array LkExpr) :
    Nat → List UInt8 → Option (List LkSfPinSpec × List UInt8)
  | 0, bs => some ([], bs)
  | k + 1, bs => do
    let (p, bs1) ← sfDecPinOne names exprs bs; let (ps, bs2) ← sfDecPinsAux names exprs k bs1
    some (p :: ps, bs2)

/-- Exact pure-Lean caller-owned trusted `LKMV` Mode-V blob decoder mirroring
`SingleFile.Decode.lk_sf_decode_mode_v_blob` (`u64 total_len` header + `LKMV` magic + `reserved = 0`
+ `1 ≤ n_pins ≤ 256` + exact trailing-byte exhaustion check). -/
@[expose] def decodeLkmvBlob (bs : List UInt8) : Option LkSfModeVBlob := do
  let (totalLen, bs1) ← sfDecU64 bs
  if totalLen < 32 || totalLen > 16777216 || totalLen != bs.length then none
  let (magic, bs2) ← sfDecU32 bs1; let (nNames, bs3) ← sfDecU32 bs2
  let (nLevels, bs4) ← sfDecU32 bs3; let (nExprs, bs5) ← sfDecU32 bs4
  let (nPins, bs6) ← sfDecU32 bs5; let (reserved, bs7) ← sfDecU32 bs6
  if magic != lkMvMagic || reserved != 0 || nNames > 65536 || nLevels > 65536 ||
      nExprs > 65536 || nPins == 0 || nPins > 256 then none
  let (names, bs8) ← sfDecNamesAux nNames #[] bs7
  let (levels, bs9) ← sfDecLevelsAux names nLevels #[] bs8
  let (exprs, bs10) ← sfDecExprsAux names levels nExprs #[] bs9
  let (rslI, bs11) ← sfDecU32 bs10; let (evI, bs12) ← sfDecU32 bs11
  let (roI, bs13) ← sfDecU32 bs12; let (pmI, bs14) ← sfDecU32 bs13
  let (cwI, bs15) ← sfDecU32 bs14; let (csI, bs16) ← sfDecU32 bs15
  let rslNm ← sfOptTableGet names rslI; let evNm ← sfOptTableGet names evI
  let roHd ← sfOptTableGet exprs roI; let pmHd ← sfOptTableGet exprs pmI
  let cwHd ← sfOptTableGet exprs cwI; let csHd ← sfOptTableGet exprs csI
  let (pins, bs17) ← sfDecPinsAux names exprs nPins bs16
  if bs17.isEmpty then
    let blob : LkSfModeVBlob :=
      { rslWpName := rslNm, evalWpName := evNm, resOkHead := roHd
      , prodMkHead := pmHd, csWithinHead := cwHd, csHead := csHd, pins := pins }
    some blob
  else none

/-! ### Pure `LKSF` & `LKMV` Binary Wire Encoders -/

@[expose] def sfPu8 (b : Nat) : List UInt8 := [UInt8.ofNat (b % 256)]
@[expose] def sfPu32 (n : Nat) : List UInt8 :=
  [UInt8.ofNat (n % 256), UInt8.ofNat ((n / 256) % 256),
   UInt8.ofNat ((n / 65536) % 256), UInt8.ofNat ((n / 16777216) % 256)]
@[expose] def sfPu64 (n : Nat) : List UInt8 :=
  sfPu32 (n % 4294967296) ++ sfPu32 (n / 4294967296)
@[expose] def sfPstr (s : String) : List UInt8 :=
  let bs := s.toUTF8.data.toList; sfPu32 bs.length ++ bs
@[expose] def sfPidxList (xs : List Nat) : List UInt8 := sfPu32 xs.length ++ xs.flatMap sfPu32
@[expose] def sfNatLimbsAux : Nat → Nat → List Nat
  | 0, _ => []
  | fuel + 1, n => if n == 0 then [] else (n % (2 ^ 64)) :: sfNatLimbsAux fuel (n / (2 ^ 64))

inductive SfNameEnc where
  | anon | str (pre : Nat) (s : String) | num (pre : Nat) (n : Nat)
@[expose] def sfEncName : SfNameEnc → List UInt8
  | .anon => sfPu8 0
  | .str pre s => sfPu8 1 ++ sfPu32 pre ++ sfPstr s
  | .num pre n => sfPu8 2 ++ sfPu32 pre ++ sfPu64 n

inductive SfLevelEnc where
  | zero | succ (u : Nat) | param (ni : Nat)
@[expose] def sfEncLevel : SfLevelEnc → List UInt8
  | .zero => sfPu8 0 | .succ u => sfPu8 1 ++ sfPu32 u | .param ni => sfPu8 4 ++ sfPu32 ni

inductive SfExprEnc where
  | bvar (i : Nat) | sort (li : Nat) | const (ni : Nat) (lvs : List Nat) | app (fi ai : Nat)
  | lam (ni ti bi : Nat) (binfo : Nat := 0) | forallE (ni ti bi : Nat) (binfo : Nat := 0)
  | litNat (n : Nat) | litNatBig (n : Nat)
@[expose] def sfEncExpr : SfExprEnc → List UInt8
  | .bvar i => sfPu8 0 ++ sfPu64 i
  | .sort li => sfPu8 3 ++ sfPu32 li
  | .const ni lvs => sfPu8 4 ++ sfPu32 ni ++ sfPidxList lvs
  | .app fi ai => sfPu8 5 ++ sfPu32 fi ++ sfPu32 ai
  | .lam ni ti bi binfo => sfPu8 6 ++ sfPu32 ni ++ sfPu32 ti ++ sfPu32 bi ++ sfPu8 binfo
  | .forallE ni ti bi binfo => sfPu8 7 ++ sfPu32 ni ++ sfPu32 ti ++ sfPu32 bi ++ sfPu8 binfo
  | .litNat n => sfPu8 9 ++ sfPu64 n
  | .litNatBig n =>
    let ls := sfNatLimbsAux 64 n; sfPu8 12 ++ sfPu32 ls.length ++ ls.flatMap sfPu64

inductive SfDeclEnc where
  | axDecl (ni : Nat) (lps : List Nat) (ti : Nat) (isUnsafe : Nat := 0)
  | defnDecl (ni : Nat) (lps : List Nat) (ti vi hk hh safety : Nat)
  | thmDecl (ni : Nat) (lps : List Nat) (ti vi : Nat)
  | inductDecl (lps : List Nat) (nparams isUnsafe : Nat)
      (tys : List (Nat × Nat × List (Nat × Nat)))
@[expose] def sfEncCval (ni : Nat) (lps : List Nat) (ti : Nat) : List UInt8 :=
  sfPu32 ni ++ sfPidxList lps ++ sfPu32 ti
@[expose] def sfEncDecl : SfDeclEnc → List UInt8
  | .axDecl ni lps ti iu => sfPu8 0 ++ sfEncCval ni lps ti ++ sfPu8 iu
  | .defnDecl ni lps ti vi hk hh saf =>
    sfPu8 1 ++ sfEncCval ni lps ti ++ sfPu32 vi ++ sfPu8 hk ++ sfPu32 hh ++ sfPu8 saf
  | .thmDecl ni lps ti vi => sfPu8 2 ++ sfEncCval ni lps ti ++ sfPu32 vi
  | .inductDecl lps np iu tys =>
    sfPu8 6 ++ sfPidxList lps ++ sfPu64 np ++ sfPu8 iu ++ sfPu32 tys.length ++
    tys.flatMap fun (ni, ti, ctors) =>
      sfPu32 ni ++ sfPu32 ti ++ sfPu32 ctors.length ++
      ctors.flatMap fun (cni, cti) => sfPu32 cni ++ sfPu32 cti

inductive SfPinEnc where
  | defn (ni : Nat) (lps : List Nat) (ti vi hk hh saf : Nat)
  | induct (ni : Nat) (lps : List Nat) (ti np nidx : Nat) (all cts : List Nat) (nn fl : Nat)
  | ctor (ni : Nat) (lps : List Nat) (ti indI cidx np nf iu : Nat)
@[expose] def sfEncPin : SfPinEnc → List UInt8
  | .defn ni lps ti vi hk hh saf =>
    sfPu8 1 ++ sfEncCval ni lps ti ++ sfPu32 vi ++ sfPu8 hk ++ sfPu32 hh ++ sfPu8 saf
  | .induct ni lps ti np nidx all cts nn fl =>
    sfPu8 2 ++ sfEncCval ni lps ti ++ sfPu64 np ++ sfPu64 nidx ++
    sfPidxList all ++ sfPidxList cts ++ sfPu64 nn ++ sfPu8 fl
  | .ctor ni lps ti indI cidx np nf iu =>
    sfPu8 3 ++ sfEncCval ni lps ti ++ sfPu32 indI ++ sfPu64 cidx ++ sfPu64 np ++ sfPu64 nf ++
    sfPu8 iu

structure SfModeVEnc where
  rslWpName    : Nat := lkSfNoIdx
  evalWpName   : Nat := lkSfNoIdx
  resOkHead    : Nat := lkSfNoIdx
  prodMkHead   : Nat := lkSfNoIdx
  csWithinHead : Nat := lkSfNoIdx
  csHead       : Nat := lkSfNoIdx
  pins         : List SfPinEnc := []

/-- Encode an untrusted flat `LKSF` declaration stream (`ins[0]`, ZERO Mode-V fields). -/
@[expose] def encLksfStream (names : List SfNameEnc) (levels : List SfLevelEnc)
    (exprs : List SfExprEnc) (decls : List SfDeclEnc) : List UInt8 :=
  sfPu32 lkSfMagic ++ sfPu32 names.length ++ sfPu32 levels.length ++
  sfPu32 exprs.length ++ sfPu32 decls.length ++
  names.flatMap sfEncName ++ levels.flatMap sfEncLevel ++
  exprs.flatMap sfEncExpr ++ decls.flatMap sfEncDecl

/-- Encode a separate caller-owned trusted `LKMV` Mode-V config/pins buffer (`ins[1]`), prefixed
by exact 8-byte LE `total_len` + `LKMV` magic + self-contained object tables + heads + pins. -/
@[expose] def encLkmvBlob (names : List SfNameEnc) (levels : List SfLevelEnc)
    (exprs : List SfExprEnc) (mv : SfModeVEnc) : List UInt8 :=
  let payload :=
    sfPu32 lkMvMagic ++ sfPu32 names.length ++ sfPu32 levels.length ++
    sfPu32 exprs.length ++ sfPu32 mv.pins.length ++ sfPu32 0 ++
    names.flatMap sfEncName ++ levels.flatMap sfEncLevel ++ exprs.flatMap sfEncExpr ++
    sfPu32 mv.rslWpName ++ sfPu32 mv.evalWpName ++ sfPu32 mv.resOkHead ++
    sfPu32 mv.prodMkHead ++ sfPu32 mv.csWithinHead ++ sfPu32 mv.csHead ++
    mv.pins.flatMap sfEncPin
  sfPu64 (payload.length + 8) ++ payload

end

/-! ## 2. Private Reusable `<= std3` Declarative-CIC Witness Construction Helpers -/

private def vLevelToLkLevel (lps : List LkName) : VLevel → LkLevel
  | .zero => .zero
  | .succ u => .succ (vLevelToLkLevel lps u)
  | .max u v => .max (vLevelToLkLevel lps u) (vLevelToLkLevel lps v)
  | .imax u v => .imax (vLevelToLkLevel lps u) (vLevelToLkLevel lps v)
  | .param i => .param (lps.getD i .anonymous)

private def vExprToLkExpr (lps : List LkName) : VExpr → LkExpr
  | .bvar i => .bvar i
  | .sort l => .sort (vLevelToLkLevel lps l)
  | .const nm ls => .const (vNameToLkName nm) (ls.map (vLevelToLkLevel lps))
  | .app f a => .app (vExprToLkExpr lps f) (vExprToLkExpr lps a)
  | .lam dom body => .lam .anonymous (vExprToLkExpr lps dom) (vExprToLkExpr lps body) .default
  | .forallE dom body =>
    .forallE .anonymous (vExprToLkExpr lps dom) (vExprToLkExpr lps body) .default

private theorem lkLookupParamIdx_getD {lps : List LkName} (hnd : lps.Nodup) :
    ∀ {i : Nat}, i < lps.length → lkLookupParamIdx lps (lps.getD i .anonymous) = some i := by
  induction lps with
  | nil => intro _ hi; cases hi
  | cons p ps ih =>
    intro i hi
    obtain ⟨hpNot, hndPs⟩ := List.nodup_cons.mp hnd
    cases i with
    | zero => simp [lkLookupParamIdx, List.getD]
    | succ j =>
      have hj : j < ps.length := Nat.lt_of_succ_lt_succ hi
      have hget : (p :: ps).getD (j + 1) .anonymous = ps.getD j .anonymous := rfl
      have hmem : ps.getD j .anonymous ∈ ps := by
        simp only [List.getD, List.getElem?_eq_getElem hj, Option.getD_some]
        exact List.getElem_mem hj
      have hne : p ≠ ps.getD j .anonymous := fun heq => hpNot (heq ▸ hmem)
      rw [hget]
      simp only [lkLookupParamIdx, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte,
        ih hndPs hj, Option.map_some]

private theorem lkLevelToVLevel_vLevelToLkLevel {lps : List LkName} (hnd : lps.Nodup) :
    ∀ {l : VLevel}, l.WF lps.length → lkLevelToVLevel lps (vLevelToLkLevel lps l) = some l := by
  intro l
  induction l with
  | zero => intro _; rfl
  | succ u ih => intro hu; simp [vLevelToLkLevel, lkLevelToVLevel, ih hu]
  | max u v ihu ihv => intro ⟨hu, hv⟩; simp [vLevelToLkLevel, lkLevelToVLevel, ihu hu, ihv hv]
  | imax u v ihu ihv => intro ⟨hu, hv⟩; simp [vLevelToLkLevel, lkLevelToVLevel, ihu hu, ihv hv]
  | param i => intro hi; rw [vLevelToLkLevel, lkLevelToVLevel, lkLookupParamIdx_getD hnd hi]; rfl

private theorem lkLevelsToVLevels_map {lps : List LkName} (hnd : lps.Nodup) :
    ∀ {ls : List VLevel}, (∀ l ∈ ls, l.WF lps.length) →
      lkLevelsToVLevels lps (ls.map (vLevelToLkLevel lps)) = some ls
  | [], _ => rfl
  | l :: ls, h => by
    have hl := h l List.mem_cons_self
    have hls := fun x hx => h x (List.mem_cons_of_mem l hx)
    simp only [List.map_cons, lkLevelsToVLevels, lkLevelToVLevel_vLevelToLkLevel hnd hl,
      lkLevelsToVLevels_map hnd hls]

private def PureLamCtx (k : Nat) (Δ : VLCtx) : Prop :=
  ∀ i < k, Δ.lookupBVar i = some (.bvar i)

private theorem pureLamCtx_empty : PureLamCtx 0 .empty := fun _ hi => nomatch hi

private theorem pureLamCtx_pushLam {k : Nat} {Δ : VLCtx} (h : PureLamCtx k Δ) (ty : VExpr) :
    PureLamCtx (k + 1) (Δ.pushLam none ty) := by
  intro i hi
  cases i with
  | zero => rfl
  | succ j =>
    have hj := h j (Nat.lt_of_succ_lt_succ hi)
    simp only [VLCtx.lookupBVar, VLCtx.pushLam, vLCtxLookupBVar] at hj ⊢
    rw [hj]; rfl

private theorem vExprToLkExpr_trExprS {env : SpecVEnv} {lkenv : LkEnv} {lps : List LkName}
    (hnd : lps.Nodup) :
    ∀ {e : VExpr} {k : Nat} {Δ : VLCtx}, PureLamCtx k Δ → e.WF lps.length k →
      TrExprS env lkenv lps Δ (vExprToLkExpr lps e) e
  | .bvar i, _, _, hΔ, hwf => .bvar (hΔ i hwf.2)
  | .sort l, _, _, _, hwf => .sort (lkLevelToVLevel_vLevelToLkLevel hnd hwf.1)
  | .const nm ls, _, Δ, _, hwf => by
    have h := TrExprS.const (env := env) (lkenv := lkenv) (Δ := Δ) (nm := vNameToLkName nm)
      (lkLevelsToVLevels_map hnd hwf.1)
    rwa [lkNameToVName_vNameToLkName] at h
  | .app f a, _, _, hΔ, hwf =>
    .app (vExprToLkExpr_trExprS hnd hΔ ⟨hwf.1.1, hwf.2.1⟩)
      (vExprToLkExpr_trExprS hnd hΔ ⟨hwf.1.2, hwf.2.2⟩)
  | .lam dom body, _, _, hΔ, hwf =>
    .lam (vExprToLkExpr_trExprS hnd hΔ ⟨hwf.1.1, hwf.2.1⟩)
      (vExprToLkExpr_trExprS hnd (pureLamCtx_pushLam hΔ dom) ⟨hwf.1.2, hwf.2.2⟩)
  | .forallE dom body, _, _, hΔ, hwf =>
    .forallE (vExprToLkExpr_trExprS hnd hΔ ⟨hwf.1.1, hwf.2.1⟩)
      (vExprToLkExpr_trExprS hnd (pureLamCtx_pushLam hΔ dom) ⟨hwf.1.2, hwf.2.2⟩)

public theorem sf_const0 {env : SpecVEnv} {U : Nat} {Γ : List VExpr} {c : VName} {ty : VExpr}
    (hc : env.constants c = some ⟨0, ty⟩) (hty : ty.instL [] = ty := by rfl) :
    env.HasType U Γ (.const c []) ty :=
  hty ▸ .constDF hc rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil

public theorem sf_constB0 {bud : VBudget} {env : SpecVEnv} {U : Nat} {v : Nat → Nat}
    {Γ : List VExpr} {c : VName} {ty : VExpr} (hc : env.constants c = some ⟨0, ty⟩)
    (hok : bud.okConst c []) (hty : ty.instL [] = ty := by rfl) :
    HasTypeB (fun k => k ≤ 8) bud env U v Γ (.const c []) ty :=
  hty ▸ .constDF hc rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hok

public theorem trNatLit_wf (U k : Nat) : ∀ n : Nat, (trNatLit n).WF U k
  | 0 => by simp [trNatLit, vNatZero, VExpr.WF, VExpr.LevelWF, VExpr.ClosedN]
  | n + 1 => by
    have ih := trNatLit_wf U k n
    exact ⟨⟨(fun _ h => nomatch h), ih.1⟩, ⟨trivial, ih.2⟩⟩

public theorem trNatLit_hasConst (p : VName → Bool) (h0 : p vNameNatZero = false)
    (hs : p vNameNatSucc = false) : ∀ n : Nat, (trNatLit n).hasConst p = false
  | 0 => h0
  | n + 1 => by simp [trNatLit, vNatSucc, VExpr.hasConst, hs, trNatLit_hasConst p h0 hs n]

public theorem trNatLit_instL (ls : List VLevel) : ∀ n : Nat, (trNatLit n).instL ls = trNatLit n
  | 0 => rfl
  | n + 1 => by simp [trNatLit, vNatSucc, VExpr.instL, trNatLit_instL ls n]

public theorem trNatLit_liftN (d k : Nat) : ∀ n : Nat, (trNatLit n).liftN d k = trNatLit n
  | 0 => rfl
  | n + 1 => by simp [trNatLit, vNatSucc, VExpr.liftN, trNatLit_liftN d k n]

public theorem trNatLit_inst (a : VExpr) (k : Nat) : ∀ n : Nat, (trNatLit n).inst a k = trNatLit n
  | 0 => rfl
  | n + 1 => by simp [trNatLit, vNatSucc, VExpr.inst, trNatLit_inst a k n]

public theorem hTrNatLit_of_nat {env : SpecVEnv} {U : Nat} {Γ : List VExpr}
    (hZero : env.constants vNameNatZero = some ⟨0, .const vNameNat []⟩)
    (hSucc : env.constants vNameNatSucc =
      some ⟨0, .forallE (.const vNameNat []) (.const vNameNat [])⟩) :
    ∀ n : Nat, env.HasType U Γ (trNatLit n) (.const vNameNat [])
  | 0 => sf_const0 hZero
  | n + 1 => .appDF (sf_const0 hSucc) (hTrNatLit_of_nat hZero hSucc n)

public theorem hTrNatLitB_of_nat {bud : VBudget} {env : SpecVEnv} {Γ : List VExpr}
    (hZero : env.constants vNameNatZero = some ⟨0, .const vNameNat []⟩)
    (hSucc : env.constants vNameNatSucc =
      some ⟨0, .forallE (.const vNameNat []) (.const vNameNat [])⟩)
    (hOkZero : bud.okConst vNameNatZero []) (hOkSucc : bud.okConst vNameNatSucc []) :
    ∀ n : Nat, HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) Γ (trNatLit n) (.const vNameNat [])
  | 0 => sf_constB0 hZero hOkZero
  | n + 1 => .appDF (sf_constB0 hSucc hOkSucc) (hTrNatLitB_of_nat hZero hSucc hOkZero hOkSucc n)

private theorem trEnv'_find_none_of_fresh {lkenv : LkEnv} {env : SpecVEnv}
    (htr : TrEnv' lkenv env) {nm : LkName} (hfresh : env.constants (lkNameToVName nm) = none) :
    lkenv.find? nm = none := by
  cases h : lkenv.find? nm with
  | none => rfl
  | some ci =>
    obtain ⟨vc, hvc, _⟩ := htr.consts_tr nm ci h
    rw [hfresh] at hvc; cases hvc

private theorem lkEnv_find?_cons_of_ne {es : List (LkName × LkConstInfo)} {k nm : LkName}
    {ci : LkConstInfo} (hne : k ≠ nm) :
    (LkEnv.find? { constants := (k, ci) :: es } nm) = LkEnv.find? { constants := es } nm := by
  simp [LkEnv.find?, beq_false_of_ne hne]

private theorem list_find?_append_left_some {α : Type} {p : α → Bool} {xs ys : List α} {x : α}
    (h : xs.find? p = some x) : (xs ++ ys).find? p = some x := by
  induction xs with
  | nil => cases h
  | cons a rest ih =>
    simp only [List.find?_cons] at h
    cases hpa : p a with
    | true => simp [hpa] at h; subst h; simp [List.cons_append, hpa]
    | false => rw [hpa] at h; simp [List.cons_append, hpa, ih h]

private theorem list_find?_append_right_of_none {α : Type} {p : α → Bool} {xs ys : List α}
    (h : xs.find? p = none) : (xs ++ ys).find? p = ys.find? p := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.find?_cons] at h
    cases hpa : p a with
    | true => simp [hpa] at h
    | false => rw [hpa] at h; simp [List.cons_append, hpa, ih h]

private theorem list_find?_none_of_all_false {α : Type} {p : α → Bool} {xs : List α}
    (h : ∀ x ∈ xs, p x = false) : xs.find? p = none := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.find?_cons, h a List.mem_cons_self]
    exact ih (fun x hx => h x (List.mem_cons_of_mem a hx))

private theorem list_find?_nodup_fst {α β : Type} [DecidableEq α] :
    ∀ {xs : List (α × β)}, (xs.map Prod.fst).Nodup →
      ∀ {k : α} {v : β}, (k, v) ∈ xs → xs.find? (fun p => p.1 == k) = some (k, v)
  | [], _, _, _, hm => nomatch hm
  | (a, b) :: rest, hnd, k, v, hm => by
    obtain ⟨haNot, hndR⟩ := List.nodup_cons.mp hnd
    rcases List.mem_cons.mp hm with heq | hm'
    · injection heq with h1 h2; subst h1; subst h2; simp
    · have hne : a ≠ k := fun h => haNot (List.mem_map.mpr ⟨(k, v), hm', h.symm⟩)
      simp only [List.find?_cons, beq_false_of_ne hne]
      exact list_find?_nodup_fst hndR hm'

private theorem iotaDefEq_mem_of_single {vd : VInductDecl} {vIt : VInductType}
    (htys : vd.types = [vIt]) {ci : Nat} {vC : VInductCtor} (hvC : vIt.ctors[ci]? = some vC) :
    vd.mkIotaDefEq 0 ci vIt vC ∈ vd.allDefEqs ∧
    (vd.mkIotaDefEq 0 ci vIt vC).rhs = (vd.mkRecRule ci vC).rhs ∧
    vd.minorIdxOf 0 ci = ci := by
  have hmi : vd.minorIdxOf 0 ci = ci := by simp [VInductDecl.minorIdxOf]
  have hmemGo : ∀ (base : Nat) (cs : List VInductCtor) (k : Nat),
      cs[k]? = some vC →
      vd.mkIotaDefEq 0 (base + k) vIt vC ∈
        VInductDecl.iotaDefEqs.go vd base (cs.map (fun c => (0, c))) := by
    intro base cs
    induction cs generalizing base with
    | nil => intro _ h; cases h
    | cons c rest ih =>
      intro k hk
      cases k with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
        subst hk
        simp only [List.map_cons, VInductDecl.iotaDefEqs.go, htys, List.getElem?_cons_zero,
          Nat.add_zero]
        exact List.mem_cons_self
      | succ j =>
        simp only [List.getElem?_cons_succ] at hk
        simp only [List.map_cons, VInductDecl.iotaDefEqs.go, htys, List.getElem?_cons_zero]
        apply List.mem_cons_of_mem
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih (base + 1) j hk
  have hallC : vd.allCtors = vIt.ctors.map (fun c => (0, c)) := by
    simp [VInductDecl.allCtors, VInductDecl.allCtors.go, htys]
  have hiota : vd.mkIotaDefEq 0 ci vIt vC ∈ vd.iotaDefEqs := by
    unfold VInductDecl.iotaDefEqs
    rw [hallC]
    simpa using hmemGo 0 vIt.ctors ci hvC
  refine ⟨?_, rfl, hmi⟩
  simp only [VInductDecl.allDefEqs, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl hiota)))

/-- Generic single-type inductive step builder yielding `LkSingleFileStepB (≤ 8)`,
`LkSingleFileStepStd3`, `TrEnv'`, `WFStd3B`, and `VEnv.LE` in one shot! -/
public theorem sf_addInduct1_step
    {bud : VBudget} {lkenv : LkEnv} {env : SpecVEnv}
    {vd : VInductDecl} {vIt : VInductType} {okInd : List Nat → Prop}
    {lps recLps : List LkName} {lkIt : LkInductiveType}
    (htr : TrEnv' lkenv env)
    (htys : vd.types = [vIt])
    (hwf : vd.WF env)
    (hwfb : InductWFB (fun k => k ≤ 8) bud env vd okInd)
    (hhooks : RespectsStdHooks (.induct vd))
    (hnd : lps.Nodup) (huv : vd.uvars = lps.length)
    (hndRec : recLps.Nodup) (huvRec : vd.recUvars = recLps.length)
    (hname : lkNameToVName lkIt.name = vIt.name)
    (hctLen : lkIt.ctors.length = vIt.ctors.length)
    (htrInd : TrExprS env lkenv lps .empty lkIt.type (vd.indTypeExpr vIt))
    (hIndIsTyEnv : env.IsType vd.uvars [] (vd.indTypeExpr vIt))
    (hctors : ∀ (ci : Nat) (lkC : LkConstructor) (vC : VInductCtor),
      lkIt.ctors[ci]? = some lkC → vIt.ctors[ci]? = some vC →
      lkNameToVName lkC.name = vC.name ∧
      TrExprS (vd.addIndTypes env) lkenv lps .empty lkC.type (vd.ctorTypeExpr vIt vC) ∧
      (vd.addIndTypes env).IsType vd.uvars [] (vd.ctorTypeExpr vIt vC) ∧
      (vd.addInduct env).IsType vd.uvars [] (vd.ctorTypeExpr vIt vC))
    (hRecIsTy : (vd.addInduct env).IsType vd.recUvars [] (vd.recTypeExpr 0 vIt)) :
    ∃ lkenv' : LkEnv,
      let bud' := addInductBudget (InBound := fun k => k ≤ 8) bud vd okInd
      let env' := vd.addInduct env
      LkSingleFileStepB (fun k => k ≤ 8) bud lkenv env
        (.inductDecl lps vd.numParams [lkIt] false) bud' lkenv' env' ∧
      LkSingleFileStepStd3 lkenv env
        (.inductDecl lps vd.numParams [lkIt] false) lkenv' env' ∧
      (∀ nm ci, lkenv.find? nm = some ci → lkenv'.find? nm = some ci) ∧
      lkenv'.find? lkIt.name = some (.inductInfo
        { toConstantVal := { name := lkIt.name, levelParams := lps, type := lkIt.type }
        , numParams := vd.numParams, numIndices := vIt.indices.length
        , all := [lkIt.name], ctors := lkIt.ctors.map LkConstructor.name
        , numNested := 0, isRec := vd.isRec, isUnsafe := false, isReflexive := vd.isReflexive }) ∧
      (∀ (ci : Nat) (lkC : LkConstructor) (vC : VInductCtor),
        lkIt.ctors[ci]? = some lkC → vIt.ctors[ci]? = some vC →
        lkenv'.find? lkC.name = some (.ctorInfo
          { toConstantVal := { name := lkC.name, levelParams := lps, type := lkC.type }
          , induct := lkIt.name, cidx := ci, numParams := vd.numParams
          , numFields := vC.fields.length, isUnsafe := false })) ∧
      TrEnv' lkenv' env' ∧
      env.LE env' := by
  let env' := vd.addInduct env
  have hwf' : env'.WF := .decl htr.env_wf (.induct hwf)
  have hle : env.LE env' := VInductDecl.le_addInduct hwf
  have hIndLookup : env'.constants vIt.name = some ⟨vd.uvars, vd.indTypeExpr vIt⟩ := by
    have h0 := (addInduct_const_lookup hwf).1 0 (by simp [htys])
    simpa [htys] using h0
  have hRecLookup : env'.constants vIt.name.mkRec = some ⟨vd.recUvars, vd.recTypeExpr 0 vIt⟩ := by
    have h0 := (addInduct_const_lookup hwf).2.2 0 (by simp [htys])
    simpa [htys] using h0
  have hCtorLookup : ∀ (ci : Nat) (vC : VInductCtor), vIt.ctors[ci]? = some vC →
      env'.constants vC.name = some ⟨vd.uvars, vd.ctorTypeExpr vIt vC⟩ := by
    intro ci vC hvC
    have hciLt : ci < vIt.ctors.length := (List.getElem?_eq_some_iff.mp hvC).1
    have hciLt' : ci < (vd.types[0]'(by simp [htys])).ctors.length := by simpa [htys] using hciLt
    have h0 := (addInduct_const_lookup hwf).2.1 0 (by simp [htys]) ci hciLt'
    have hEq : vIt.ctors[ci]'hciLt = vC := by
      rw [List.getElem?_eq_getElem hciLt] at hvC; exact Option.some.inj hvC
    rw [← hEq]; simpa [htys] using h0
  let iv : LkInductiveVal :=
    { toConstantVal := { name := lkIt.name, levelParams := lps, type := lkIt.type }
    , numParams := vd.numParams, numIndices := vIt.indices.length
    , all := [lkIt.name], ctors := lkIt.ctors.map LkConstructor.name
    , numNested := 0, isRec := vd.isRec, isUnsafe := false, isReflexive := vd.isReflexive }
  let mkCtorEntry : Nat → LkConstructor → VInductCtor → LkName × LkConstInfo :=
    fun ci lkC vC =>
      (lkC.name, .ctorInfo
        { toConstantVal := { name := lkC.name, levelParams := lps, type := lkC.type }
        , induct := lkIt.name, cidx := ci, numParams := vd.numParams
        , numFields := vC.fields.length, isUnsafe := false })
  let dLkC : LkConstructor := { name := .anonymous, type := .sort .zero }
  let dVC : VInductCtor := { name := .anonymous, fields := [], fieldSorts := [], indices := [] }
  let ctorPairs : List (LkName × LkConstInfo) :=
    (List.range vIt.ctors.length).map fun ci =>
      mkCtorEntry ci (lkIt.ctors.getD ci dLkC) (vIt.ctors.getD ci dVC)
  let recRules : List LkRecursorRule :=
    (List.range vIt.ctors.length).map fun ci =>
      let lkC := lkIt.ctors.getD ci dLkC; let vC := vIt.ctors.getD ci dVC
      let vr := vd.mkRecRule (vd.minorIdxOf 0 ci) vC
      { ctor := lkC.name, nfields := vr.nfields, rhs := vExprToLkExpr recLps vr.rhs }
  let recNm : LkName := vNameToLkName vIt.name.mkRec
  let rv : LkRecursorVal :=
    { toConstantVal :=
        { name := recNm, levelParams := recLps
        , type := vExprToLkExpr recLps (vd.recTypeExpr 0 vIt) }
    , all := [lkIt.name], numParams := vd.numParams, numIndices := vIt.indices.length
    , numMotives := 1, numMinors := vd.allCtors.length
    , rules := recRules, k := vd.isK, isUnsafe := false }
  let newPairs : List (LkName × LkConstInfo) :=
    (lkIt.name, .inductInfo iv) :: ctorPairs ++ [(recNm, .recInfo rv)]
  let lkenv' : LkEnv := { lkenv with constants := newPairs ++ lkenv.constants }
  have hCtorPairsMap : ctorPairs.map Prod.fst = vIt.ctors.map (fun c => vNameToLkName c.name) := by
    apply List.ext_getElem (by simp [ctorPairs])
    intro m hm1 hm2
    have hmLt : m < vIt.ctors.length := by simpa [ctorPairs] using hm1
    have hlkE : lkIt.ctors[m]? = some (lkIt.ctors[m]'(hctLen ▸ hmLt)) := List.getElem?_eq_getElem _
    have hvE : vIt.ctors[m]? = some vIt.ctors[m] := List.getElem?_eq_getElem hmLt
    have hnmE := (hctors m _ _ hlkE hvE).1
    simp only [ctorPairs, List.map_map, List.getElem_map, List.getElem_range, Function.comp,
      mkCtorEntry, List.getD, hlkE, Option.getD_some]
    rw [← hnmE, vNameToLkName_lkNameToVName]
  have hNewFst : newPairs.map Prod.fst = vd.allDeclaredNames.map vNameToLkName := by
    have hIndNm : lkIt.name = vNameToLkName vIt.name := by rw [← hname, vNameToLkName_lkNameToVName]
    simp [newPairs, VInductDecl.allDeclaredNames, htys, hIndNm, hCtorPairsMap, recNm]
  have hNewNodup : (newPairs.map Prod.fst).Nodup := by
    rw [hNewFst]
    exact hwf.names_nodup.map (f := vNameToLkName) fun _ _ h h' =>
      h (by have h'' := congrArg lkNameToVName h'; simpa [lkNameToVName_vNameToLkName] using h'')
  have hPres : ∀ nm ci, lkenv.find? nm = some ci → lkenv'.find? nm = some ci := by
    intro nm ci hfind
    have hNotNew : newPairs.find? (fun p => p.1 == nm) = none :=
      list_find?_none_of_all_false fun p hp => beq_false_of_ne fun heq => by
        have hmem : p.1 ∈ newPairs.map Prod.fst := List.mem_map_of_mem hp
        rw [hNewFst, heq] at hmem
        obtain ⟨vnm, hvmem, hveq⟩ := List.mem_map.mp hmem
        obtain ⟨vc, hvc, _⟩ := htr.consts_tr nm ci hfind
        rw [← hveq, lkNameToVName_vNameToLkName, hwf.names_fresh vnm hvmem] at hvc; cases hvc
    unfold LkEnv.find? at hfind ⊢; dsimp only [lkenv']
    rw [list_find?_append_right_of_none hNotNew]; exact hfind
  have hFindInd : lkenv'.find? lkIt.name = some (.inductInfo iv) := by
    unfold LkEnv.find?; dsimp only [lkenv']
    rw [list_find?_append_left_some (list_find?_nodup_fst hNewNodup List.mem_cons_self)]; rfl
  have hFindRec : lkenv'.find? recNm = some (.recInfo rv) := by
    unfold LkEnv.find?; dsimp only [lkenv']
    have hmem : (recNm, .recInfo rv) ∈ newPairs := by simp [newPairs]
    rw [list_find?_append_left_some (list_find?_nodup_fst hNewNodup hmem)]; rfl
  have hFindCtor : ∀ (ci : Nat) (lkC : LkConstructor) (vC : VInductCtor),
      lkIt.ctors[ci]? = some lkC → vIt.ctors[ci]? = some vC →
      lkenv'.find? lkC.name = some (mkCtorEntry ci lkC vC).2 := by
    intro ci lkC vC hlkC hvC
    have hciLt : ci < vIt.ctors.length := (List.getElem?_eq_some_iff.mp hvC).1
    have hmemC : mkCtorEntry ci lkC vC ∈ ctorPairs :=
      List.mem_map.mpr ⟨ci, List.mem_range.mpr hciLt, by simp [List.getD, hlkC, hvC]⟩
    unfold LkEnv.find?; dsimp only [lkenv']
    rw [list_find?_append_left_some
      (list_find?_nodup_fst hNewNodup (by simp [newPairs]; exact Or.inr (Or.inl hmemC)))]; rfl
  have hRecRulesLen : recRules.length = vIt.ctors.length := by simp [recRules]
  have hRecRulesGet : ∀ (ci : Nat) (lkC : LkConstructor) (vC : VInductCtor),
      lkIt.ctors[ci]? = some lkC → vIt.ctors[ci]? = some vC →
      recRules[ci]? = some
        { ctor := lkC.name, nfields := (vd.mkRecRule (vd.minorIdxOf 0 ci) vC).nfields
        , rhs := vExprToLkExpr recLps (vd.mkRecRule (vd.minorIdxOf 0 ci) vC).rhs } := by
    intro ci lkC vC hlkC hvC
    have hciLt : ci < vIt.ctors.length := (List.getElem?_eq_some_iff.mp hvC).1
    have hEqV : vIt.ctors[ci]'hciLt = vC := by
      rw [List.getElem?_eq_getElem hciLt] at hvC; exact Option.some.inj hvC
    have hEqL : lkIt.ctors[ci]'(hctLen ▸ hciLt) = lkC := by
      rw [List.getElem?_eq_getElem (hctLen ▸ hciLt)] at hlkC; exact Option.some.inj hlkC
    simp only [recRules, List.getElem?_map, List.getElem?_range hciLt, Option.map_some, List.getD,
      List.getElem?_eq_getElem (hctLen ▸ hciLt), List.getElem?_eq_getElem hciLt, Option.getD_some,
      hEqV, hEqL]
  have hRecWf : (vd.recTypeExpr 0 vIt).WF recLps.length 0 := by
    rw [← huvRec]
    have h0 := hwf.synth_closed.2.2.1 0 (by simp [htys])
    simpa [htys] using h0
  have hIndIsTy : env'.IsType vd.uvars [] (vd.indTypeExpr vIt) := by
    obtain ⟨u, hu⟩ := hIndIsTyEnv; exact ⟨u, hu.mono_env hle⟩
  have hAddIndTypesLe : (vd.addIndTypes env).LE env' := by
    refine ⟨fun nm ci h => ?_, fun df h =>
      hle.2 df (by simpa [VInductDecl.addIndTypes, htys, VEnv.addConstRaw] using h)⟩
    have h1 : (vd.addIndTypes env).constants nm =
        if nm = vIt.name then some ⟨vd.uvars, vd.indTypeExpr vIt⟩ else env.constants nm := by
      simp [VInductDecl.addIndTypes, htys, VEnv.addConstRaw]
    rw [h1] at h
    split at h
    · next heq => subst heq; injection h with hci; subst hci; exact hIndLookup
    · exact hle.1 nm ci h
  have hTrIndVal : TrConstVal env' lkenv' iv.toConstantVal ⟨vd.uvars, vd.indTypeExpr vIt⟩ :=
    ⟨hnd, huv, trExprS_mono_env hle hPres htrInd, hIndIsTy⟩
  have hTrRecVal : TrConstVal env' lkenv' rv.toConstantVal ⟨vd.recUvars, vd.recTypeExpr 0 vIt⟩ :=
    ⟨hndRec, huvRec, vExprToLkExpr_trExprS hndRec pureLamCtx_empty hRecWf, hRecIsTy⟩
  have hAddInd : AddInduct lkenv env lps vd.numParams [lkIt] false lkenv' env' := by
    refine ⟨rfl, hnd, vd, huv, rfl, by simp [htys], .induct hwf, rfl, rfl, hPres, ?_⟩
    intro d lkIt0 vIt0 hlk0 hv0
    cases d with
    | succ _ => cases hlk0
    | zero =>
      simp only [htys, List.getElem?_cons_zero, Option.some.injEq] at hlk0 hv0
      subst hlk0; subst hv0
      obtain ⟨uInd, hIndTy⟩ := hIndIsTyEnv
      refine ⟨hname, hctLen,
        ⟨vd.indTypeExpr vIt, uInd, htrInd, hIndTy⟩,
        ⟨iv, hFindInd, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hTrIndVal⟩,
        ?_,
        ⟨rv, hFindRec, rfl, rfl, rfl, by simp [rv, htys], rfl, rfl, rfl, hRecRulesLen, ?_,
          hTrRecVal⟩⟩
      · intro ci lkC vC hlkC hvC
        obtain ⟨hcNm, hcTr, ⟨uC, hcTyInd⟩, hcTy'⟩ := hctors ci lkC vC hlkC hvC
        refine ⟨hcNm, ⟨vd.ctorTypeExpr vIt vC, uC,
          trExprS_mono_env (VEnv.le_refl _) hPres hcTr, hcTyInd⟩,
          ⟨{ toConstantVal := { name := lkC.name, levelParams := lps, type := lkC.type }
           , induct := lkIt.name, cidx := ci, numParams := vd.numParams
           , numFields := vC.fields.length, isUnsafe := false },
           hFindCtor ci lkC vC hlkC hvC, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
           ⟨hnd, huv, trExprS_mono_env hAddIndTypesLe hPres hcTr, hcTy'⟩⟩⟩
      · intro ci lkRule lkC vC hrl hlkC hvC
        rw [hRecRulesGet ci lkC vC hlkC hvC] at hrl
        injection hrl with hrlEq; subst hrlEq
        obtain ⟨hIotaMem, hRhsEq, hMiEq⟩ := iotaDefEq_mem_of_single htys hvC
        have hIotaWf := hwf.synth_closed.2.2.2 _ hIotaMem
        have hRhsWf : (vd.mkRecRule (vd.minorIdxOf 0 ci) vC).rhs.WF recLps.length 0 := by
          rw [← huvRec, hMiEq, ← hRhsEq]; exact hIotaWf.2.1
        have hExtra := VEnv.IsDefEq.extra (env := env') (U := vd.recUvars) (Γ := [])
          (df := vd.mkIotaDefEq 0 ci vIt vC) (ls := VLevel.params vd.recUvars)
          (Or.inr hIotaMem) (VLevel.params_length _) (VLevel.params_wf _)
        have hRhsRefl : env'.IsDefEq vd.recUvars []
            (vd.mkRecRule (vd.minorIdxOf 0 ci) vC).rhs
            (vd.mkRecRule (vd.minorIdxOf 0 ci) vC).rhs
            (vd.mkIotaDefEq 0 ci vIt vC).type := by
          rw [hMiEq, ← hRhsEq]
          have hrr := hExtra.refl_r
          have h1 : (vd.mkIotaDefEq 0 ci vIt vC).rhs.instL (VLevel.params vd.recUvars) =
              (vd.mkIotaDefEq 0 ci vIt vC).rhs := VExpr.instL_id (U := vd.recUvars) hIotaWf.2.1.1
          have h2 : (vd.mkIotaDefEq 0 ci vIt vC).type.instL (VLevel.params vd.recUvars) =
              (vd.mkIotaDefEq 0 ci vIt vC).type := VExpr.instL_id (U := vd.recUvars) hIotaWf.2.2.1
          rwa [h1, h2] at hrr
        exact ⟨rfl, rfl, _, _, vExprToLkExpr_trExprS hndRec pureLamCtx_empty hRhsWf, hRhsRefl⟩
  have hTr' : TrEnv' lkenv' env' := by
    refine ⟨hwf', ?_, fun hq => ?_, ?_⟩
    · intro nm ci hfind
      unfold LkEnv.find? at hfind; dsimp only [lkenv'] at hfind
      cases hnp : newPairs.find? (fun p => p.1 == nm) with
      | none =>
        rw [list_find?_append_right_of_none hnp] at hfind
        obtain ⟨vc, hvc, hnd0, huv0, htr0, u0, hu0⟩ := htr.consts_tr nm ci hfind
        exact ⟨vc, hle.1 _ _ hvc, hnd0, huv0, trExprS_mono_env hle hPres htr0, u0, hu0.mono_env hle⟩
      | some p =>
        rw [list_find?_append_left_some hnp] at hfind
        simp only [Option.map_some, Option.some.injEq] at hfind
        have hmem := List.mem_of_find?_eq_some hnp
        have hpEq : p.1 = nm := beq_iff_eq.mp (by simpa using List.find?_some hnp)
        subst hfind
        rcases List.mem_cons.mp hmem with rfl | hrest
        · dsimp only at hpEq; subst hpEq
          exact ⟨_, hname ▸ hIndLookup, hTrIndVal⟩
        · rcases List.mem_append.mp hrest with hcm | hrm
          · simp only [ctorPairs, List.mem_map, List.mem_range] at hcm
            obtain ⟨ciIdx, hciLt, rfl⟩ := hcm
            have hlkC : lkIt.ctors[ciIdx]? = some (lkIt.ctors[ciIdx]'(hctLen ▸ hciLt)) :=
              List.getElem?_eq_getElem _
            have hvC : vIt.ctors[ciIdx]? = some vIt.ctors[ciIdx] := List.getElem?_eq_getElem hciLt
            simp only [mkCtorEntry, List.getD, hlkC, hvC, Option.getD_some] at hpEq ⊢; subst hpEq
            obtain ⟨hcNm, hcTr, _, hcTy'⟩ := hctors ciIdx _ _ hlkC hvC
            exact ⟨⟨vd.uvars, vd.ctorTypeExpr vIt vIt.ctors[ciIdx]⟩,
              hcNm ▸ hCtorLookup ciIdx _ hvC,
              ⟨hnd, huv, trExprS_mono_env hAddIndTypesLe hPres hcTr, hcTy'⟩⟩
          · simp only [List.mem_singleton] at hrm; subst hrm; dsimp only at hpEq; subst hpEq
            exact ⟨_, (lkNameToVName_vNameToLkName _).symm ▸ hRecLookup, hTrRecVal⟩
    · have hq0 := htr.quot_tr hq
      exact ⟨hle.1 _ _ hq0.1, hle.1 _ _ hq0.2.1, hle.1 _ _ hq0.2.2.1, hle.1 _ _ hq0.2.2.2.1,
        hle.2 _ hq0.2.2.2.2.1, hle.2 _ hq0.2.2.2.2.2⟩
    · intro nm dv hfd hs
      unfold LkEnv.findDefn? LkEnv.find? at hfd; dsimp only [lkenv'] at hfd
      cases hnp : newPairs.find? (fun p => p.1 == nm) with
      | none =>
        rw [list_find?_append_right_of_none hnp] at hfd
        have hfd0 : lkenv.findDefn? nm = some dv := hfd
        obtain ⟨vc, val', hvc, htrV, hdeq⟩ := htr.defns_tr nm dv hfd0 hs
        exact ⟨vc, val', hle.1 _ _ hvc, trExprS_mono_env hle hPres htrV, hdeq.mono_env hle⟩
      | some p =>
        rw [list_find?_append_left_some hnp] at hfd
        rcases List.mem_cons.mp (List.mem_of_find?_eq_some hnp) with rfl | hrest
        · simp at hfd
        · rcases List.mem_append.mp hrest with hcm | hrm
          · simp only [ctorPairs, List.mem_map] at hcm
            obtain ⟨_, _, rfl⟩ := hcm; simp [mkCtorEntry] at hfd
          · simp only [List.mem_singleton] at hrm; subst hrm; simp at hfd
  exact ⟨lkenv',
    ⟨hAddInd, hTr', Or.inr ⟨.induct vd, .induct hwfb hhooks⟩⟩,
    ⟨hAddInd, hTr', Or.inr ⟨.induct vd, trivial, hhooks, .induct hwf⟩⟩,
    hPres, hFindInd, hFindCtor, hTr', hle⟩

/-- Generic 0-uvar safe `defn` step builder yielding `LkSingleFileStepB (≤ 8)`,
`LkSingleFileStepStd3`, `TrEnv'`, `bud.LE`, and `env.LE`. -/
public theorem sf_addDefn0_step
    {bud : VBudget} {lkenv : LkEnv} {env : SpecVEnv} {dv : LkDefinitionVal} {ty' val' : VExpr}
    (htr : TrEnv' lkenv env)
    (hlps : dv.toConstantVal.levelParams = [])
    (hsafe : dv.safety = .safeDef)
    (hfresh : env.constants (lkNameToVName dv.toConstantVal.name) = none)
    (hhooks : RespectsStdHooks (.defn (lkNameToVName dv.toConstantVal.name) 0 ty' val'))
    (htrTy : TrExprS env lkenv [] .empty dv.toConstantVal.type ty')
    (htrVal : TrExprS env lkenv [] .empty dv.value val')
    (hTyWf : ty'.WF 0 0) (hValWf : val'.WF 0 0)
    (hTyHC : ty'.hasConst (fun n => (env.constants n).isNone) = false)
    (hValHC : val'.hasConst (fun n => (env.constants n).isNone) = false)
    (hTySort : env.IsType 0 [] ty')
    (hValTyB : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) [] val' ty') :
    let nmV := lkNameToVName dv.toConstantVal.name
    let df : VDefEq := ⟨0, .const nmV [], val', ty'⟩
    let env' := (env.addConstRaw nmV ⟨0, ty'⟩).addDefEq df
    let bud' : VBudget :=
      { okConst := fun c us => if c = nmV then True else bud.okConst c us
      , okDefEq := fun d us => if d = df then True else bud.okDefEq d us }
    let lkenv' : LkEnv := { lkenv with constants := (dv.toConstantVal.name, .defnInfo dv) ::
        lkenv.constants }
    LkSingleFileStepB (fun k => k ≤ 8) bud lkenv env (.defnDecl dv) bud' lkenv' env' ∧
    LkSingleFileStepStd3 lkenv env (.defnDecl dv) lkenv' env' ∧
    lkenv'.find? dv.toConstantVal.name = some (.defnInfo dv) ∧
    (∀ nm ci, lkenv.find? nm = some ci → lkenv'.find? nm = some ci) ∧
    TrEnv' lkenv' env' ∧ env.LE env' ∧ bud.LE bud' := by
  intro nmV df env' bud' lkenv'
  have hLkFresh : lkenv.find? dv.toConstantVal.name = none :=
    trEnv'_find_none_of_fresh htr hfresh
  have hAddLk : lkenv.addConst (.defnInfo dv) = some lkenv' := by
    unfold LkEnv.addConst LkEnv.contains LkConstInfo.name LkConstInfo.toConstantVal
    simp [hLkFresh, lkenv']
  obtain ⟨uTy, huTy⟩ := hTySort
  have hAddV : VEnv.AddDecl env (.defn nmV 0 ty' val') env' :=
    .defn hfresh huTy hValTyB.toIsDefEq hTyWf hValWf
  have hwf' : env'.WF := .decl htr.env_wf hAddV
  have hle : env.LE env' := hAddV.le
  have hAddDefn : AddDefn lkenv env dv lkenv' env' := by
    refine ⟨hsafe, by rw [hlps]; exact List.nodup_nil, hAddLk, ty', val', ?_, ?_, ?_⟩
    · rw [hlps]; exact htrTy
    · rw [hlps]; exact htrVal
    · simpa [hlps] using hAddV
  have hPres : ∀ nm ci, lkenv.find? nm = some ci → lkenv'.find? nm = some ci := by
    intro nm ci hf
    have hne : dv.toConstantVal.name ≠ nm := fun heq => by
      subst heq; rw [hLkFresh] at hf; cases hf
    unfold LkEnv.find? at hf ⊢; dsimp only [lkenv']
    simp [beq_false_of_ne hne, hf]
  have hFindSelf : lkenv'.find? dv.toConstantVal.name = some (.defnInfo dv) := by
    simp [lkenv', LkEnv.find?]
  have hCIn' : env'.constants nmV = some ⟨0, ty'⟩ := by
    simp [env', VEnv.addDefEq, VEnv.addConstRaw]
  have hTr' : TrEnv' lkenv' env' := by
    refine ⟨hwf', ?_, fun hq => ?_, ?_⟩
    · intro nm ci hf; unfold LkEnv.find? at hf; dsimp only [lkenv'] at hf
      by_cases heq : dv.toConstantVal.name = nm
      · subst heq; simp at hf; subst hf
        exact ⟨⟨0, ty'⟩, hCIn',
          by dsimp [LkConstInfo.toConstantVal]; rw [hlps]; exact List.nodup_nil,
          by simp [LkConstInfo.toConstantVal, hlps],
          by dsimp [LkConstInfo.toConstantVal]; rw [hlps]; exact trExprS_mono_env hle hPres htrTy,
          uTy, huTy.mono_env hle⟩
      · simp only [List.find?_cons, beq_false_of_ne heq] at hf
        obtain ⟨vc, hvc, hnd0, huv0, htr0, u0, hu0⟩ := htr.consts_tr nm ci hf
        exact ⟨vc, hle.1 _ _ hvc, hnd0, huv0, trExprS_mono_env hle hPres htr0, u0, hu0.mono_env hle⟩
    · have hq0 := htr.quot_tr hq
      exact ⟨hle.1 _ _ hq0.1, hle.1 _ _ hq0.2.1, hle.1 _ _ hq0.2.2.1, hle.1 _ _ hq0.2.2.2.1,
        hle.2 _ hq0.2.2.2.2.1, hle.2 _ hq0.2.2.2.2.2⟩
    · intro nm dv0 hfd hs; unfold LkEnv.findDefn? LkEnv.find? at hfd; dsimp only [lkenv'] at hfd
      by_cases heq : dv.toConstantVal.name = nm
      · subst heq; simp at hfd; subst hfd
        have hEx := VEnv.IsDefEq.extra (env := env') (U := 0) (Γ := []) (df := df) (ls := [])
          (Or.inr rfl) rfl (fun _ h => nomatch h)
        have hCId : (VExpr.const nmV []).instL [] = .const nmV [] := rfl
        have hVId : val'.instL [] = val' := VExpr.instL_id (U := 0) hValWf.1
        have hTId : ty'.instL [] = ty' := VExpr.instL_id (U := 0) hTyWf.1
        dsimp only [df] at hEx
        rw [hCId, hVId, hTId] at hEx
        exact ⟨⟨0, ty'⟩, val', hCIn', by rw [hlps]; exact trExprS_mono_env hle hPres htrVal,
          by simpa [VLevel.params] using hEx⟩
      · simp only [List.find?_cons, beq_false_of_ne heq] at hfd
        obtain ⟨vc, v0, hvc, htrV, hdeq⟩ := htr.defns_tr nm dv0 hfd hs
        exact ⟨vc, v0, hle.1 _ _ hvc, trExprS_mono_env hle hPres htrV, hdeq.mono_env hle⟩
  have hAddB : AddDeclB (fun k => k ≤ 8) bud env (.defn nmV 0 ty' val') bud' env' :=
    .defn hfresh hhooks hTyWf hValWf hTyHC hValHC
      (fun c us hne hok => by simp only [bud', hne, ↓reduceIte] at hok; exact hok)
      (fun d us hne hok => by
        have hne' : d ≠ df := hne
        simp only [bud', hne', ↓reduceIte] at hok; exact hok)
      (fun us hlen _ => by
        have hnil : us = [] := List.eq_nil_of_length_eq_zero hlen; subst hnil
        have hv0 : (fun i => ([] : List Nat).getD i 0) = (fun _ => 0) := by funext i; rfl
        rw [hv0]; exact hValTyB)
  have hBudLe : bud.LE bud' :=
    ⟨fun c us h => by dsimp only [bud']; split <;> first | trivial | exact h,
     fun d us h => by dsimp only [bud']; split <;> first | trivial | exact h⟩
  exact ⟨⟨hAddDefn, hTr', Or.inr ⟨.defn nmV 0 ty' val', hAddB⟩⟩,
    ⟨hAddDefn, hTr', Or.inr ⟨.defn nmV 0 ty' val', trivial, hhooks, hAddV⟩⟩,
    hFindSelf, hPres, hTr', hle, hBudLe⟩

/-- Generic 0-uvar `thm` step builder yielding `LkSingleFileStepB (≤ 8)`, `LkSingleFileStepStd3`,
`TrEnv'`, `bud.LE`, and `env.LE`. -/
public theorem sf_addThm0_step
    {bud : VBudget} {lkenv : LkEnv} {env : SpecVEnv} {tv : LkTheoremVal} {ty' val' : VExpr}
    (htr : TrEnv' lkenv env)
    (hlps : tv.toConstantVal.levelParams = [])
    (hfresh : env.constants (lkNameToVName tv.toConstantVal.name) = none)
    (hhooks : RespectsStdHooks (.thm (lkNameToVName tv.toConstantVal.name) 0 ty' val'))
    (htrTy : TrExprS env lkenv [] .empty tv.toConstantVal.type ty')
    (htrVal : TrExprS env lkenv [] .empty tv.value val')
    (hTyWf : ty'.WF 0 0) (hValWf : val'.WF 0 0)
    (hTyHC : ty'.hasConst (fun n => (env.constants n).isNone) = false)
    (hValHC : val'.hasConst (fun n => (env.constants n).isNone) = false)
    (hTyProp : env.HasType 0 [] ty' (.sort .zero))
    (hValTyB : HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) [] val' ty') :
    let nmV := lkNameToVName tv.toConstantVal.name
    let env' := env.addConstRaw nmV ⟨0, ty'⟩
    let bud' : VBudget :=
      { okConst := fun c us => if c = nmV then True else bud.okConst c us
      , okDefEq := bud.okDefEq }
    let lkenv' : LkEnv := { lkenv with constants := (tv.toConstantVal.name, .thmInfo tv) ::
        lkenv.constants }
    LkSingleFileStepB (fun k => k ≤ 8) bud lkenv env (.thmDecl tv) bud' lkenv' env' ∧
    LkSingleFileStepStd3 lkenv env (.thmDecl tv) lkenv' env' ∧
    (∀ nm ci, lkenv.find? nm = some ci → lkenv'.find? nm = some ci) ∧
    TrEnv' lkenv' env' ∧ env.LE env' ∧ bud.LE bud' := by
  intro nmV env' bud' lkenv'
  have hLkFresh : lkenv.find? tv.toConstantVal.name = none :=
    trEnv'_find_none_of_fresh htr hfresh
  have hAddLk : lkenv.addConst (.thmInfo tv) = some lkenv' := by
    unfold LkEnv.addConst LkEnv.contains LkConstInfo.name LkConstInfo.toConstantVal
    simp [hLkFresh, lkenv']
  have hAddV : VEnv.AddDecl env (.thm nmV 0 ty' val') env' :=
    .thm hfresh hTyProp hValTyB.toIsDefEq hTyWf hValWf
  have hwf' : env'.WF := .decl htr.env_wf hAddV
  have hle : env.LE env' := hAddV.le
  have hAddThm : AddThm lkenv env tv lkenv' env' := by
    refine ⟨by rw [hlps]; exact List.nodup_nil, hAddLk, ty', val', ?_, ?_, ?_⟩
    · rw [hlps]; exact htrTy
    · rw [hlps]; exact htrVal
    · simpa [hlps] using hAddV
  have hPres : ∀ nm ci, lkenv.find? nm = some ci → lkenv'.find? nm = some ci := by
    intro nm ci hf
    have hne : tv.toConstantVal.name ≠ nm := fun heq => by
      subst heq; rw [hLkFresh] at hf; cases hf
    unfold LkEnv.find? at hf ⊢; dsimp only [lkenv']
    simp [beq_false_of_ne hne, hf]
  have hCIn' : env'.constants nmV = some ⟨0, ty'⟩ := by simp [env', VEnv.addConstRaw]
  have hTr' : TrEnv' lkenv' env' := by
    refine ⟨hwf', ?_, fun hq => ?_, ?_⟩
    · intro nm ci hf; unfold LkEnv.find? at hf; dsimp only [lkenv'] at hf
      by_cases heq : tv.toConstantVal.name = nm
      · subst heq; simp at hf; subst hf
        exact ⟨⟨0, ty'⟩, hCIn',
          by dsimp [LkConstInfo.toConstantVal]; rw [hlps]; exact List.nodup_nil,
          by simp [LkConstInfo.toConstantVal, hlps],
          by dsimp [LkConstInfo.toConstantVal]; rw [hlps]; exact trExprS_mono_env hle hPres htrTy,
          .zero, hTyProp.mono_env hle⟩
      · simp only [List.find?_cons, beq_false_of_ne heq] at hf
        obtain ⟨vc, hvc, hnd0, huv0, htr0, u0, hu0⟩ := htr.consts_tr nm ci hf
        exact ⟨vc, hle.1 _ _ hvc, hnd0, huv0, trExprS_mono_env hle hPres htr0, u0, hu0.mono_env hle⟩
    · have hq0 := htr.quot_tr hq
      exact ⟨hle.1 _ _ hq0.1, hle.1 _ _ hq0.2.1, hle.1 _ _ hq0.2.2.1, hle.1 _ _ hq0.2.2.2.1,
        hle.2 _ hq0.2.2.2.2.1, hle.2 _ hq0.2.2.2.2.2⟩
    · intro nm dv0 hfd hs; unfold LkEnv.findDefn? LkEnv.find? at hfd; dsimp only [lkenv'] at hfd
      by_cases heq : tv.toConstantVal.name = nm
      · subst heq; simp at hfd
      · simp only [List.find?_cons, beq_false_of_ne heq] at hfd
        obtain ⟨vc, v0, hvc, htrV, hdeq⟩ := htr.defns_tr nm dv0 hfd hs
        exact ⟨vc, v0, hle.1 _ _ hvc, trExprS_mono_env hle hPres htrV, hdeq.mono_env hle⟩
  have hAddB : AddDeclB (fun k => k ≤ 8) bud env (.thm nmV 0 ty' val') bud' env' :=
    .thm hfresh hhooks hTyWf hValWf hTyHC hValHC
      (fun c us hne hok => by simp only [bud', hne, ↓reduceIte] at hok; exact hok)
      (fun _ _ hok => hok)
      (fun us hlen _ => by
        have hnil : us = [] := List.eq_nil_of_length_eq_zero hlen; subst hnil
        have hv0 : (fun i => ([] : List Nat).getD i 0) = (fun _ => 0) := by funext i; rfl
        rw [hv0]; exact hValTyB)
  have hBudLe : bud.LE bud' :=
    ⟨fun c us h => by dsimp only [bud']; split <;> first | trivial | exact h, fun _ _ h => h⟩
  exact ⟨⟨hAddThm, hTr', Or.inr ⟨.thm nmV 0 ty' val', hAddB⟩⟩,
    ⟨hAddThm, hTr', Or.inr ⟨.thm nmV 0 ty' val', trivial, hhooks, hAddV⟩⟩,
    hPres, hTr', hle, hBudLe⟩

public theorem addInductBudget_okConst_old {InBound : Nat → Prop} {bud : VBudget}
    {vd : VInductDecl} {okInd : List Nat → Prop} {c : VName} {us : List Nat}
    (hnot : c ∉ vd.allDeclaredNames) (hok : bud.okConst c us) :
    (addInductBudget (InBound := InBound) bud vd okInd).okConst c us := by
  have h1 : vd.indNames.contains c = false := by
    cases h : vd.indNames.contains c with
    | false => rfl
    | true => exact False.elim (hnot (List.mem_append_left _ (List.mem_append_left _
        (List.elem_iff.mp h))))
  have h2 : (vd.types.flatMap fun it => it.ctors.map VInductCtor.name).contains c = false := by
    cases h : (vd.types.flatMap fun it => it.ctors.map VInductCtor.name).contains c with
    | false => rfl
    | true => exact False.elim (hnot (List.mem_append_left _ (List.mem_append_right _
        (List.elem_iff.mp h))))
  have h3 : (vd.types.map fun it => it.name.mkRec).contains c = false := by
    cases h : (vd.types.map fun it => it.name.mkRec).contains c with
    | false => rfl
    | true => exact False.elim (hnot (List.mem_append_right _ (List.elem_iff.mp h)))
  dsimp only [addInductBudget]; rw [h1, h2, h3]; exact hok

public theorem not_mem_of_root_ne {xs : List VName} {c : VName} {rc rd : String}
    (hc : vNameRoot c = some rc.toUTF8.toList)
    (hxs : ∀ nm ∈ xs, vNameRoot nm = some rd.toUTF8.toList) (hne : rc ≠ rd) : c ∉ xs :=
  fun hm => by
    have h0 := hxs c hm; rw [hc] at h0; injection h0 with heq
    exact hne (String.toUTF8_toList_inj heq)

public theorem vFalseDecl_roots_cw :
    ∀ nm ∈ canonFalseDecl.allDeclaredNames, vNameRoot nm = some "False".toUTF8.toList :=
  allDeclNames_root_of fun it hit => by
    simp only [canonFalseDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
    exact ⟨rfl, fun _ h => nomatch h⟩

public theorem vTrueDecl_roots_cw :
    ∀ nm ∈ vTrueDecl.allDeclaredNames, vNameRoot nm = some "True".toUTF8.toList :=
  allDeclNames_root_of fun it hit => by
    simp only [vTrueDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
    exact ⟨rfl, fun c hc => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; rfl⟩

public theorem vBoolDecl_roots_cw :
    ∀ nm ∈ vBoolDecl.allDeclaredNames, vNameRoot nm = some "Bool".toUTF8.toList :=
  allDeclNames_root_of fun it hit => by
    simp only [vBoolDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
    exact ⟨rfl, fun c hc => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;> rfl⟩

public theorem vNatDecl_roots_cw :
    ∀ nm ∈ vNatDecl.allDeclaredNames, vNameRoot nm = some "Nat".toUTF8.toList :=
  allDeclNames_root_of fun it hit => by
    simp only [vNatDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
    exact ⟨rfl, fun c hc => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;> rfl⟩

public theorem vEqDecl_roots_cw :
    ∀ nm ∈ canonEqDecl.allDeclaredNames, vNameRoot nm = some "Eq".toUTF8.toList :=
  allDeclNames_root_of fun it hit => by
    simp only [canonEqDecl, List.mem_cons, List.not_mem_nil, or_false] at hit; subst hit
    exact ⟨rfl, fun c hc => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; rfl⟩

public theorem respectsStdHooks_false_cw : RespectsStdHooks (.induct canonFalseDecl) :=
  ⟨fun h => False.elim (not_mem_of_root_ne (rc := "Eq") rfl vFalseDecl_roots_cw (by decide) h),
   fun h => False.elim (not_mem_of_root_ne (rc := "Iff") rfl vFalseDecl_roots_cw (by decide) h),
   fun h => False.elim
     (not_mem_of_root_ne (rc := "Nonempty") rfl vFalseDecl_roots_cw (by decide) h),
   fun h => False.elim (not_mem_of_root_ne (rc := "Quot") rfl vFalseDecl_roots_cw (by decide) h),
   fun h => False.elim (not_mem_of_root_ne (rc := "Quot") rfl vFalseDecl_roots_cw (by decide) h),
   fun _ => rfl⟩

public theorem respectsStdHooks_eq_cw : RespectsStdHooks (.induct canonEqDecl) :=
  ⟨fun _ => rfl,
   fun h => False.elim (not_mem_of_root_ne (rc := "Iff") rfl vEqDecl_roots_cw (by decide) h),
   fun h => False.elim (not_mem_of_root_ne (rc := "Nonempty") rfl vEqDecl_roots_cw (by decide) h),
   fun h => False.elim (not_mem_of_root_ne (rc := "Quot") rfl vEqDecl_roots_cw (by decide) h),
   fun h => False.elim (not_mem_of_root_ne (rc := "Quot") rfl vEqDecl_roots_cw (by decide) h),
   fun h => False.elim (not_mem_of_root_ne (rc := "False") rfl vEqDecl_roots_cw (by decide) h)⟩



/-! ## 2b. Symbolic Wire-Codec Round-Trip Lemmas (Zero Flat-Byte Blowup!) -/

public section

@[expose] def sfEvalNamesAux : List SfNameEnc → Array LkName → Option (Array LkName)
  | [], acc => some acc
  | .anon :: rest, acc => sfEvalNamesAux rest (acc.push .anonymous)
  | .str pre s :: rest, acc => do
    let pnm ← acc[pre]?
    if s.toUTF8.data.toList.length > 65536 then none
    else sfEvalNamesAux rest (acc.push (.str pnm s.toUTF8.data.toList))
  | .num pre n :: rest, acc => do
    let pnm ← acc[pre]?
    sfEvalNamesAux rest (acc.push (.num pnm n))

@[expose] def sfEvalLevelsAux (names : Array LkName) :
    List SfLevelEnc → Array LkLevel → Option (Array LkLevel)
  | [], acc => some acc
  | .zero :: rest, acc => sfEvalLevelsAux names rest (acc.push .zero)
  | .succ u :: rest, acc => do let lu ← acc[u]?; sfEvalLevelsAux names rest (acc.push (.succ lu))
  | .param ni :: rest, acc => do
    let nm ← names[ni]?; sfEvalLevelsAux names rest (acc.push (.param nm))

@[expose] def sfEvalIdxList {α : Type} (tbl : Array α) (xs : List Nat) : Option (List α) :=
  if xs.length > 256 then none else xs.mapM fun i => tbl[i]?

@[expose] def sfEvalExprsAux (names : Array LkName) (levels : Array LkLevel) :
    List SfExprEnc → Array LkExpr → Option (Array LkExpr)
  | [], acc => some acc
  | .bvar i :: rest, acc => sfEvalExprsAux names levels rest (acc.push (.bvar i))
  | .sort li :: rest, acc => do
    let lv ← levels[li]?; sfEvalExprsAux names levels rest (acc.push (.sort lv))
  | .const ni lvs :: rest, acc => do
    let nm ← names[ni]?; let ls ← sfEvalIdxList levels lvs
    sfEvalExprsAux names levels rest (acc.push (.const nm ls))
  | .app fi ai :: rest, acc => do
    let fe ← acc[fi]?; let ae ← acc[ai]?; sfEvalExprsAux names levels rest (acc.push (.app fe ae))
  | .lam ni ti bi binfo :: rest, acc => do
    let nm ← names[ni]?; let te ← acc[ti]?; let be ← acc[bi]?
    sfEvalExprsAux names levels rest (acc.push (.lam nm te be (sfDecBinderInfo (binfo % 4))))
  | .forallE ni ti bi binfo :: rest, acc => do
    let nm ← names[ni]?; let te ← acc[ti]?; let be ← acc[bi]?
    sfEvalExprsAux names levels rest (acc.push (.forallE nm te be (sfDecBinderInfo (binfo % 4))))
  | .litNat n :: rest, acc => sfEvalExprsAux names levels rest (acc.push (.lit (.natVal n)))
  | .litNatBig n :: rest, acc => sfEvalExprsAux names levels rest (acc.push (.lit (.natVal n)))

@[expose] def sfEvalHints (hk hh : Nat) : Option LkReducibilityHints :=
  if hk == 0 then some .opaqueHint else if hk == 1 then some .abbrevHint
  else if hk == 2 then some (.regularHint (BitVec.ofNat 32 hh)) else none

@[expose] def sfEvalCval (names : Array LkName) (exprs : Array LkExpr)
    (ni : Nat) (lps : List Nat) (ti : Nat) : Option LkConstantVal := do
  let nm ← names[ni]?; let ls ← sfEvalIdxList names lps; let ty ← exprs[ti]?
  some { name := nm, levelParams := ls, type := ty }

@[expose] def sfEvalCtor (names : Array LkName) (exprs : Array LkExpr)
    (p : Nat × Nat) : Option LkConstructor := do
  let cnm ← names[p.1]?; let cty ← exprs[p.2]?; some { name := cnm, type := cty }

@[expose] def sfEvalIndType (names : Array LkName) (exprs : Array LkExpr)
    (t : Nat × Nat × List (Nat × Nat)) : Option LkInductiveType := do
  let (ni, ti, ctors) := t
  if ctors.length > 256 then none
  else
    let nm ← names[ni]?; let ty ← exprs[ti]?
    let cs ← ctors.mapM (sfEvalCtor names exprs)
    some { name := nm, type := ty, ctors := cs }

@[expose] def sfEvalDeclOne (names : Array LkName) (exprs : Array LkExpr) :
    SfDeclEnc → Option LkDecl
  | .axDecl ni lps ti iu => do
    let cv ← sfEvalCval names exprs ni lps ti
    some (.axDecl { toConstantVal := cv, isUnsafe := (iu % 256) != 0 })
  | .defnDecl ni lps ti vi hk hh saf => do
    let cv ← sfEvalCval names exprs ni lps ti; let val ← exprs[vi]?
    let hints ← sfEvalHints (hk % 256) hh; let safety ← sfDecSafety (saf % 256)
    let dv : LkDefinitionVal :=
      { toConstantVal := cv, value := val, hints := hints, safety := safety, all := [] }
    some (.defnDecl dv)
  | .thmDecl ni lps ti vi => do
    let cv ← sfEvalCval names exprs ni lps ti; let val ← exprs[vi]?
    some (.thmDecl { toConstantVal := cv, value := val, all := [] })
  | .inductDecl lps np iu tys => do
    let ls ← sfEvalIdxList names lps
    if tys.length == 0 || tys.length > 64 then none
    else
      let its ← tys.mapM (sfEvalIndType names exprs)
      some (.inductDecl ls np its ((iu % 256) != 0))

@[expose] def sfEvalLksf (names : List SfNameEnc) (levels : List SfLevelEnc)
    (exprs : List SfExprEnc) (decls : List SfDeclEnc) : Option (List LkDecl) := do
  if names.length > 65536 || levels.length > 65536 || exprs.length > 65536 ||
      decls.length > 65536 then none
  let ns ← sfEvalNamesAux names #[]
  let ls ← sfEvalLevelsAux ns levels #[]
  let es ← sfEvalExprsAux ns ls exprs #[]
  decls.mapM (sfEvalDeclOne ns es)

@[expose] def sfEvalPin (names : Array LkName) (exprs : Array LkExpr) :
    SfPinEnc → Option LkSfPinSpec
  | .defn ni lps ti vi hk hh saf => do
    let cv ← sfEvalCval names exprs ni lps ti; let val ← exprs[vi]?
    let hints ← sfEvalHints (hk % 256) hh; let safety ← sfDecSafety (saf % 256)
    let dv : LkDefinitionVal :=
      { toConstantVal := cv, value := val, hints := hints, safety := safety, all := [] }
    some { name := cv.name, expected := .defnInfo dv, pinKind := 1 }
  | .induct ni lps ti np nidx all cts nn fl => do
    let cv ← sfEvalCval names exprs ni lps ti
    let allNm ← sfEvalIdxList names all; let ctsNm ← sfEvalIdxList names cts
    let fl8 := fl % 256
    let iv : LkInductiveVal :=
      { toConstantVal := cv, numParams := np, numIndices := nidx, all := allNm, ctors := ctsNm
      , numNested := nn
      , isRec := (fl8 &&& 1) != 0, isUnsafe := (fl8 &&& 2) != 0
      , isImpredicative := (fl8 &&& 4) != 0, isK := (fl8 &&& 8) != 0
      , hasProjections := (fl8 &&& 16) != 0, hasEta := (fl8 &&& 32) != 0
      , hasLargeElim := (fl8 &&& 64) != 0, isReflexive := false }
    some { name := cv.name, expected := .inductInfo iv, pinKind := 2 }
  | .ctor ni lps ti indI cidx np nf iu => do
    let cv ← sfEvalCval names exprs ni lps ti; let indNm ← names[indI]?
    let cv' : LkConstructorVal :=
      { toConstantVal := cv, induct := indNm, cidx := cidx, numParams := np, numFields := nf
      , isUnsafe := (iu % 256) != 0 }
    some { name := cv.name, expected := .ctorInfo cv', pinKind := 3 }

@[expose] def sfEvalLkmv (names : List SfNameEnc) (levels : List SfLevelEnc)
    (exprs : List SfExprEnc) (mv : SfModeVEnc) : Option LkSfModeVBlob := do
  if names.length > 65536 || levels.length > 65536 || exprs.length > 65536 ||
      mv.pins.length == 0 || mv.pins.length > 256 then none
  let ns ← sfEvalNamesAux names #[]
  let ls ← sfEvalLevelsAux ns levels #[]
  let es ← sfEvalExprsAux ns ls exprs #[]
  let rslNm ← sfOptTableGet ns mv.rslWpName; let evNm ← sfOptTableGet ns mv.evalWpName
  let roHd ← sfOptTableGet es mv.resOkHead; let pmHd ← sfOptTableGet es mv.prodMkHead
  let cwHd ← sfOptTableGet es mv.csWithinHead; let csHd ← sfOptTableGet es mv.csHead
  let pins ← mv.pins.mapM (sfEvalPin ns es)
  some { rslWpName := rslNm, evalWpName := evNm, resOkHead := roHd, prodMkHead := pmHd
       , csWithinHead := cwHd, csHead := csHd, pins := pins }

private theorem sf_u8_toNat (n : Nat) : (UInt8.ofNat n).toNat = n % 256 := by simp

private theorem sf_bind_some {α β : Type} (a : α) (f : α → Option β) : (some a >>= f) = f a := rfl

private theorem sf_bind_none {α β : Type} (f : α → Option β) : (none >>= f) = none := rfl

private theorem sf_pure {α : Type} (a : α) : (pure a : Option α) = some a := rfl

theorem sfDecU8_pu8 (b : Nat) (r : List UInt8) : sfDecU8 (sfPu8 b ++ r) = some (b % 256, r) := by
  simp [sfDecU8, sfPu8]

theorem sfDecU32_pu32 (n : Nat) (hn : n < 2 ^ 32) (r : List UInt8) :
    sfDecU32 (sfPu32 n ++ r) = some (n, r) := by
  simp only [sfDecU32, sfPu32, List.cons_append, List.nil_append, sf_u8_toNat,
    Option.some.injEq, Prod.mk.injEq, and_true]
  omega

theorem sfDecU64_pu64 (n : Nat) (hn : n < 2 ^ 64) (r : List UInt8) :
    sfDecU64 (sfPu64 n ++ r) = some (n, r) := by
  simp only [sfDecU64, sfPu64, sfPu32, List.cons_append, List.nil_append, sf_u8_toNat,
    Option.some.injEq, Prod.mk.injEq, and_true]
  omega

theorem decodeU64LE_sfPu64 (n : Nat) (hn : n < 2 ^ 64) (r : List UInt8) :
    decodeU64LE (sfPu64 n ++ r) = n := by
  simp only [decodeU64LE, sfPu64, sfPu32, List.cons_append, List.nil_append, List.take_succ_cons,
    List.take_zero, List.foldr_cons, List.foldr_nil, sf_u8_toNat]
  omega

theorem sfDecBytesExact_append (bs r : List UInt8) :
    sfDecBytesExact bs.length (bs ++ r) = some (bs, r) := by
  induction bs with
  | nil => rfl
  | cons b rest ih => simp [sfDecBytesExact, ih]

theorem sfDecString_pstr (s : String) (hs : s.toUTF8.data.toList.length < 2 ^ 32) (r : List UInt8) :
    sfDecString (sfPstr s ++ r) =
      if s.toUTF8.data.toList.length > 65536 then none else some (s.toUTF8.data.toList, r) := by
  unfold sfDecString sfPstr
  rw [List.append_assoc, sfDecU32_pu32 _ hs]
  simp only [sf_bind_some]
  split
  · rfl
  · exact sfDecBytesExact_append _ r

theorem sfDecIdxListAux_flatMap {α : Type} (tbl : Array α) (xs : List Nat)
    (hxs : ∀ x ∈ xs, x < 2 ^ 32) (r : List UInt8) :
    sfDecIdxListAux tbl xs.length (xs.flatMap sfPu32 ++ r) =
      (xs.mapM fun i => tbl[i]?).map (fun ys => (ys, r)) := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.length_cons, List.flatMap_cons, List.append_assoc, sfDecIdxListAux,
      sfDecU32_pu32 x (hxs x List.mem_cons_self), sf_bind_some, List.mapM_cons]
    cases tbl[x]? with
    | none => rfl
    | some v =>
      simp only [sf_bind_some, sf_pure, ih (fun y hy => hxs y (List.mem_cons_of_mem x hy))]
      cases (rest.mapM fun i => tbl[i]?) <;> rfl

theorem sfDecIdxList_pidxList {α : Type} (tbl : Array α) (xs : List Nat)
    (hlen : xs.length < 2 ^ 32) (hxs : ∀ x ∈ xs, x < 2 ^ 32) (r : List UInt8) :
    sfDecIdxList tbl (sfPidxList xs ++ r) = (sfEvalIdxList tbl xs).map (fun ys => (ys, r)) := by
  unfold sfDecIdxList sfPidxList sfEvalIdxList
  rw [List.append_assoc, sfDecU32_pu32 _ hlen]
  simp only [sf_bind_some]
  split
  · rfl
  · exact sfDecIdxListAux_flatMap tbl xs hxs r

theorem sfDecLimbsAux_flatMap (ls : List Nat) (hls : ∀ w ∈ ls, w < 2 ^ 64) (r : List UInt8) :
    sfDecLimbsAux ls.length (ls.flatMap sfPu64 ++ r) = some (ls, r) := by
  induction ls with
  | nil => rfl
  | cons w rest ih =>
    simp only [List.length_cons, List.flatMap_cons, List.append_assoc, sfDecLimbsAux,
      sfDecU64_pu64 w (hls w List.mem_cons_self), sf_bind_some,
      ih (fun x hx => hls x (List.mem_cons_of_mem w hx))]

theorem sfNatLimbsAux_length_le (fuel n : Nat) : (sfNatLimbsAux fuel n).length ≤ fuel := by
  induction fuel generalizing n with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    unfold sfNatLimbsAux
    split
    · exact Nat.zero_le _
    · exact Nat.succ_le_succ (ih _)

theorem sfLimbsToNat_sfNatLimbsAux (fuel n : Nat) (h : n < (2 ^ 64) ^ fuel) :
    sfLimbsToNat (sfNatLimbsAux fuel n) = n := by
  induction fuel generalizing n with
  | zero =>
    simp only [Nat.pow_zero] at h
    have hz : n = 0 := by omega
    subst hz; rfl
  | succ k ih =>
    unfold sfNatLimbsAux
    split
    · next hz => have h0 : n = 0 := beq_iff_eq.mp hz; subst h0; rfl
    · simp only [sfLimbsToNat]
      have hdiv : n / 2 ^ 64 < (2 ^ 64) ^ k :=
        Nat.div_lt_of_lt_mul (by rw [Nat.pow_succ, Nat.mul_comm] at h; exact h)
      rw [ih (n / 2 ^ 64) hdiv, Nat.mod_add_div]

theorem sfNatLimbsAux_lt (fuel n : Nat) : ∀ w ∈ sfNatLimbsAux fuel n, w < 2 ^ 64 := by
  induction fuel generalizing n with
  | zero => intro _ h; cases h
  | succ k ih =>
    intro w hw; unfold sfNatLimbsAux at hw
    split at hw
    · cases hw
    · rcases List.mem_cons.mp hw with rfl | hw'
      · exact Nat.mod_lt _ (by decide)
      · exact ih _ w hw'

theorem sfDecNamesAux_enc (names : List SfNameEnc)
    (hOK : ∀ nm ∈ names, match nm with
      | .anon => True
      | .str pre s => pre < 2 ^ 32 ∧ s.toUTF8.data.toList.length < 2 ^ 32
      | .num pre n => pre < 2 ^ 32 ∧ n < 2 ^ 64)
    (acc : Array LkName) (r : List UInt8) :
    sfDecNamesAux names.length acc (names.flatMap sfEncName ++ r) =
      (sfEvalNamesAux names acc).map (fun out => (out, r)) := by
  induction names generalizing acc with
  | nil => rfl
  | cons nm rest ih =>
    have h1 := hOK nm List.mem_cons_self
    have hr := fun x hx => hOK x (List.mem_cons_of_mem nm hx)
    cases nm with
    | anon =>
      simp only [List.length_cons, List.flatMap_cons, List.append_assoc, sfEncName, sfDecNamesAux,
        sfDecU8_pu8, sf_bind_some, sfEvalNamesAux]
      exact ih hr _
    | str pre s =>
      simp only [List.length_cons, List.flatMap_cons, List.append_assoc, sfEncName, sfDecNamesAux,
        sfDecU8_pu8, sf_bind_some, show (1 % 256 == 0) = false from rfl,
        show (1 % 256 == 1) = true from rfl, Bool.false_eq_true, ↓reduceIte,
        sfDecU32_pu32 pre h1.1, sfEvalNamesAux]
      cases acc[pre]? with
      | none => rfl
      | some pnm =>
        simp only [sf_bind_some, sfDecString_pstr s h1.2]
        split
        · rfl
        · simp only [sf_bind_some]; exact ih hr _
    | num pre n =>
      simp only [List.length_cons, List.flatMap_cons, List.append_assoc, sfEncName, sfDecNamesAux,
        sfDecU8_pu8, sfDecU32_pu32 pre h1.1, sfDecU64_pu64 n h1.2, sf_bind_some, sfEvalNamesAux]
      cases acc[pre]? with
      | none => rfl
      | some pnm => simp only [sf_bind_some]; exact ih hr _

theorem sfDecLevelsAux_enc (names : Array LkName) (levels : List SfLevelEnc)
    (hOK : ∀ lv ∈ levels, match lv with
      | .zero => True | .succ u => u < 2 ^ 32 | .param ni => ni < 2 ^ 32)
    (acc : Array LkLevel) (r : List UInt8) :
    sfDecLevelsAux names levels.length acc (levels.flatMap sfEncLevel ++ r) =
      (sfEvalLevelsAux names levels acc).map (fun out => (out, r)) := by
  induction levels generalizing acc with
  | nil => rfl
  | cons lv rest ih =>
    have h1 := hOK lv List.mem_cons_self
    have hr := fun x hx => hOK x (List.mem_cons_of_mem lv hx)
    cases lv with
    | zero =>
      simp only [List.length_cons, List.flatMap_cons, List.append_assoc, sfEncLevel, sfDecLevelsAux,
        sfDecU8_pu8, sf_bind_some, sfEvalLevelsAux]
      exact ih hr _
    | succ u =>
      simp only [List.length_cons, List.flatMap_cons, List.append_assoc, sfEncLevel, sfDecLevelsAux,
        sfDecU8_pu8, sfDecU32_pu32 u h1, sf_bind_some, sfEvalLevelsAux]
      cases acc[u]? with
      | none => rfl
      | some lu => simp only [sf_bind_some]; exact ih hr _
    | param ni =>
      simp only [List.length_cons, List.flatMap_cons, List.append_assoc, sfEncLevel, sfDecLevelsAux,
        sfDecU8_pu8, sfDecU32_pu32 ni h1, sf_bind_some, sfEvalLevelsAux]
      cases names[ni]? with
      | none => rfl
      | some nm => simp only [sf_bind_some]; exact ih hr _

theorem sfDecExprsAux_enc (names : Array LkName) (levels : Array LkLevel) (exprs : List SfExprEnc)
    (hOK : ∀ ex ∈ exprs, match ex with
      | .bvar i => i < 2 ^ 64 | .sort li => li < 2 ^ 32
      | .const ni lvs => ni < 2 ^ 32 ∧ lvs.length < 2 ^ 32 ∧ ∀ u ∈ lvs, u < 2 ^ 32
      | .app fi ai => fi < 2 ^ 32 ∧ ai < 2 ^ 32
      | .lam ni ti bi _ | .forallE ni ti bi _ => ni < 2 ^ 32 ∧ ti < 2 ^ 32 ∧ bi < 2 ^ 32
      | .litNat n => n < 2 ^ 64 | .litNatBig n => n < (2 ^ 64) ^ 64)
    (acc : Array LkExpr) (r : List UInt8) :
    sfDecExprsAux names levels exprs.length acc (exprs.flatMap sfEncExpr ++ r) =
      (sfEvalExprsAux names levels exprs acc).map (fun out => (out, r)) := by
  induction exprs generalizing acc with
  | nil => rfl
  | cons ex rest ih =>
    have h1 := hOK ex List.mem_cons_self
    have hr := fun x hx => hOK x (List.mem_cons_of_mem ex hx)
    cases ex with
    | bvar i =>
      simp only [List.length_cons, List.flatMap_cons, List.append_assoc, sfEncExpr, sfDecExprsAux,
        sfDecExprOne, sfDecU8_pu8, sfDecU64_pu64 i h1, sf_bind_some, sfEvalExprsAux]
      exact ih hr _
    | sort li =>
      simp only [List.length_cons, List.flatMap_cons, List.append_assoc, sfEncExpr, sfDecExprsAux,
        sfDecExprOne, sfDecU8_pu8, sfDecU32_pu32 li h1, sf_bind_some, sfEvalExprsAux]
      cases levels[li]? with
      | none => rfl
      | some lv => simp only [sf_bind_some]; exact ih hr _
    | const ni lvs =>
      simp only [List.length_cons, List.flatMap_cons, List.append_assoc, sfEncExpr, sfDecExprsAux,
        sfDecExprOne, sfDecU8_pu8, sfDecU32_pu32 ni h1.1, sf_bind_some, sfEvalExprsAux]
      cases names[ni]? with
      | none => rfl
      | some nm =>
        simp only [sf_bind_some, sfDecIdxList_pidxList levels lvs h1.2.1 h1.2.2]
        cases sfEvalIdxList levels lvs with
        | none => rfl
        | some ls => simp only [Option.map_some, sf_bind_some]; exact ih hr _
    | app fi ai =>
      simp only [List.length_cons, List.flatMap_cons, List.append_assoc, sfEncExpr, sfDecExprsAux,
        sfDecExprOne, sfDecU8_pu8, sfDecU32_pu32 fi h1.1, sfDecU32_pu32 ai h1.2, sf_bind_some,
        sfEvalExprsAux]
      cases acc[fi]? with
      | none => rfl
      | some fe =>
        cases acc[ai]? with
        | none => rfl
        | some ae => simp only [sf_bind_some]; exact ih hr _
    | lam ni ti bi binfo =>
      simp only [List.length_cons, List.flatMap_cons, List.append_assoc, sfEncExpr, sfDecExprsAux,
        sfDecExprOne, sfDecU8_pu8, sfDecU32_pu32 ni h1.1, sfDecU32_pu32 ti h1.2.1,
        sfDecU32_pu32 bi h1.2.2, sf_bind_some, sfEvalExprsAux]
      cases names[ni]? with
      | none => rfl
      | some nm =>
        cases acc[ti]? with
        | none => rfl
        | some te =>
          cases acc[bi]? with
          | none => rfl
          | some be =>
            have hm : (binfo % 256) % 4 = binfo % 4 := by omega
            simp only [sf_bind_some, hm]; exact ih hr _
    | forallE ni ti bi binfo =>
      simp only [List.length_cons, List.flatMap_cons, List.append_assoc, sfEncExpr, sfDecExprsAux,
        sfDecExprOne, sfDecU8_pu8, sfDecU32_pu32 ni h1.1, sfDecU32_pu32 ti h1.2.1,
        sfDecU32_pu32 bi h1.2.2, sf_bind_some, sfEvalExprsAux]
      cases names[ni]? with
      | none => rfl
      | some nm =>
        cases acc[ti]? with
        | none => rfl
        | some te =>
          cases acc[bi]? with
          | none => rfl
          | some be =>
            have hm : (binfo % 256) % 4 = binfo % 4 := by omega
            simp only [sf_bind_some, hm]; exact ih hr _
    | litNat n =>
      simp only [List.length_cons, List.flatMap_cons, List.append_assoc, sfEncExpr, sfDecExprsAux,
        sfDecExprOne, sfDecU8_pu8, sfDecU64_pu64 n h1, sf_bind_some, sfEvalExprsAux]
      exact ih hr _
    | litNatBig n =>
      have hle := sfNatLimbsAux_length_le 64 n
      have hlenL : (sfNatLimbsAux 64 n).length < 2 ^ 32 := by omega
      have hng : ¬ ((sfNatLimbsAux 64 n).length > 4096) := by omega
      simp only [List.length_cons, List.flatMap_cons, List.append_assoc, sfEncExpr, sfDecExprsAux,
        sfDecExprOne, sfDecU8_pu8, sf_bind_some,
        show (12 % 256 == 0) = false from rfl, show (12 % 256 == 3) = false from rfl,
        show (12 % 256 == 4) = false from rfl, show (12 % 256 == 5) = false from rfl,
        show (12 % 256 == 6 || 12 % 256 == 7) = false from rfl,
        show (12 % 256 == 8) = false from rfl, show (12 % 256 == 9) = false from rfl,
        show (12 % 256 == 10) = false from rfl, show (12 % 256 == 11) = false from rfl,
        show (12 % 256 == 12) = true from rfl, Bool.false_eq_true, ↓reduceIte,
        sfDecU32_pu32 _ hlenL, hng, sfDecLimbsAux_flatMap _ (sfNatLimbsAux_lt 64 n),
        sfLimbsToNat_sfNatLimbsAux 64 n h1, sfEvalExprsAux]
      exact ih hr _

theorem sfDecCval_enc (names : Array LkName) (exprs : Array LkExpr)
    (ni : Nat) (lps : List Nat) (ti : Nat)
    (hni : ni < 2 ^ 32) (hlpL : lps.length < 2 ^ 32) (hlps : ∀ u ∈ lps, u < 2 ^ 32)
    (hti : ti < 2 ^ 32) (r : List UInt8) :
    sfDecCval names exprs (sfEncCval ni lps ti ++ r) =
      (sfEvalCval names exprs ni lps ti).map (fun cv => (cv, r)) := by
  unfold sfDecCval sfEncCval sfEvalCval
  rw [List.append_assoc, List.append_assoc, sfDecU32_pu32 ni hni]
  simp only [sf_bind_some]
  cases names[ni]? with
  | none => rfl
  | some nm =>
    rw [sfDecIdxList_pidxList names lps hlpL hlps]
    cases sfEvalIdxList names lps with
    | none => rfl
    | some ls =>
      simp only [Option.map_some, sf_bind_some, sfDecU32_pu32 ti hti]
      cases exprs[ti]? <;> rfl

theorem sfDecCtorsAux_enc (names : Array LkName) (exprs : Array LkExpr)
    (cs : List (Nat × Nat)) (hcs : ∀ p ∈ cs, p.1 < 2 ^ 32 ∧ p.2 < 2 ^ 32) (r : List UInt8) :
    sfDecCtorsAux names exprs cs.length
        ((cs.flatMap fun (cni, cti) => sfPu32 cni ++ sfPu32 cti) ++ r) =
      (cs.mapM (sfEvalCtor names exprs)).map (fun out => (out, r)) := by
  induction cs with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨cni, cti⟩
    have h1 := hcs (cni, cti) List.mem_cons_self
    have hr := fun q hq => hcs q (List.mem_cons_of_mem _ hq)
    simp only [List.length_cons, List.flatMap_cons, List.append_assoc, sfDecCtorsAux,
      sfDecU32_pu32 cni h1.1, sfDecU32_pu32 cti h1.2, sf_bind_some, List.mapM_cons, sfEvalCtor]
    cases names[cni]? with
    | none => rfl
    | some cnm =>
      cases exprs[cti]? with
      | none => rfl
      | some cty =>
        simp only [sf_bind_some, sf_pure, ih hr]
        cases rest.mapM (sfEvalCtor names exprs) <;> rfl

theorem sfDecIndTypesAux_enc (names : Array LkName) (exprs : Array LkExpr)
    (tys : List (Nat × Nat × List (Nat × Nat)))
    (htys : ∀ t ∈ tys, t.1 < 2 ^ 32 ∧ t.2.1 < 2 ^ 32 ∧ t.2.2.length < 2 ^ 32 ∧
      ∀ p ∈ t.2.2, p.1 < 2 ^ 32 ∧ p.2 < 2 ^ 32) (r : List UInt8) :
    sfDecIndTypesAux names exprs tys.length
        ((tys.flatMap fun (ni, ti, ctors) =>
          sfPu32 ni ++ (sfPu32 ti ++ (sfPu32 ctors.length ++
            ctors.flatMap fun (cni, cti) => sfPu32 cni ++ sfPu32 cti))) ++ r) =
      (tys.mapM (sfEvalIndType names exprs)).map (fun out => (out, r)) := by
  induction tys with
  | nil => rfl
  | cons t rest ih =>
    rcases t with ⟨ni, ti, ctors⟩
    have h1 := htys (ni, ti, ctors) List.mem_cons_self
    have hr := fun x hx => htys x (List.mem_cons_of_mem _ hx)
    simp only [List.length_cons, List.flatMap_cons, List.append_assoc, sfDecIndTypesAux,
      sfDecIndType, sfDecU32_pu32 ni h1.1, sfDecU32_pu32 ti h1.2.1,
      sfDecU32_pu32 ctors.length h1.2.2.1, sf_bind_some, List.mapM_cons, sfEvalIndType]
    split
    · rfl
    · cases names[ni]? with
      | none => rfl
      | some nm =>
        cases exprs[ti]? with
        | none => rfl
        | some ty =>
          simp only [sf_bind_some, sfDecCtorsAux_enc names exprs ctors h1.2.2.2]
          cases ctors.mapM (sfEvalCtor names exprs) with
          | none => rfl
          | some cs =>
            simp only [Option.map_some, sf_bind_some, sf_pure, ih hr]
            cases rest.mapM (sfEvalIndType names exprs) <;> rfl

private theorem sfDecHints_enc (hk hh : Nat) (hhh : hh < 2 ^ 32) (r : List UInt8) :
    sfDecHints (sfPu8 hk ++ (sfPu32 hh ++ r)) =
      (sfEvalHints (hk % 256) hh).map (fun h => (h, r)) := by
  unfold sfDecHints sfEvalHints
  simp only [sfDecU8_pu8, sf_bind_some, sfDecU32_pu32 hh hhh]
  by_cases h0 : (hk % 256 == 0) = true
  · simp only [h0, ↓reduceIte, Option.map_some]
  · by_cases h1 : (hk % 256 == 1) = true
    · simp only [h0, h1, Bool.false_eq_true, ↓reduceIte, Option.map_some]
    · by_cases h2 : (hk % 256 == 2) = true
      · simp only [h0, h1, h2, Bool.false_eq_true, ↓reduceIte, Option.map_some]
      · simp only [h0, h1, h2, Bool.false_eq_true, ↓reduceIte, Option.map_none]

theorem sfDecDeclsAux_enc (names : Array LkName) (exprs : Array LkExpr)
    (decls : List SfDeclEnc)
    (hOK : ∀ d ∈ decls, match d with
      | .axDecl ni lps ti _ => ni < 2 ^ 32 ∧ lps.length < 2 ^ 32 ∧ (∀ u ∈ lps, u < 2 ^ 32) ∧
          ti < 2 ^ 32
      | .defnDecl ni lps ti vi _ hh _ => ni < 2 ^ 32 ∧ lps.length < 2 ^ 32 ∧
          (∀ u ∈ lps, u < 2 ^ 32) ∧ ti < 2 ^ 32 ∧ vi < 2 ^ 32 ∧ hh < 2 ^ 32
      | .thmDecl ni lps ti vi => ni < 2 ^ 32 ∧ lps.length < 2 ^ 32 ∧ (∀ u ∈ lps, u < 2 ^ 32) ∧
          ti < 2 ^ 32 ∧ vi < 2 ^ 32
      | .inductDecl lps np _ tys => lps.length < 2 ^ 32 ∧ (∀ u ∈ lps, u < 2 ^ 32) ∧
          np < 2 ^ 64 ∧ tys.length < 2 ^ 32 ∧
          ∀ t ∈ tys, t.1 < 2 ^ 32 ∧ t.2.1 < 2 ^ 32 ∧ t.2.2.length < 2 ^ 32 ∧
            ∀ p ∈ t.2.2, p.1 < 2 ^ 32 ∧ p.2 < 2 ^ 32) (r : List UInt8) :
    sfDecDeclsAux names exprs decls.length (decls.flatMap sfEncDecl ++ r) =
      (decls.mapM (sfEvalDeclOne names exprs)).map (fun out => (out, r)) := by
  induction decls with
  | nil => rfl
  | cons d rest ih =>
    have h1 := hOK d List.mem_cons_self
    have hr := fun x hx => hOK x (List.mem_cons_of_mem d hx)
    cases d with
    | axDecl ni lps ti iu =>
      simp only [List.length_cons, List.flatMap_cons, List.append_assoc, sfEncDecl, sfDecDeclsAux,
        sfDecDeclOne, sfDecU8_pu8, sf_bind_some, show (0 % 256 == 4) = false from rfl,
        show (0 % 256 == 0) = true from rfl, Bool.false_eq_true, ↓reduceIte,
        sfDecCval_enc names exprs ni lps ti h1.1 h1.2.1 h1.2.2.1 h1.2.2.2, List.mapM_cons,
        sfEvalDeclOne]
      cases sfEvalCval names exprs ni lps ti with
      | none => rfl
      | some cv =>
        simp only [Option.map_some, sf_bind_some, sf_pure, sfDecU8_pu8, ih hr]
        cases rest.mapM (sfEvalDeclOne names exprs) <;> rfl
    | defnDecl ni lps ti vi hk hh saf =>
      simp only [List.length_cons, List.flatMap_cons, List.append_assoc, sfEncDecl, sfDecDeclsAux,
        sfDecDeclOne, sfDecU8_pu8, sf_bind_some, show (1 % 256 == 4) = false from rfl,
        show (1 % 256 == 0) = false from rfl, show (1 % 256 == 1) = true from rfl,
        Bool.false_eq_true, ↓reduceIte,
        sfDecCval_enc names exprs ni lps ti h1.1 h1.2.1 h1.2.2.1 h1.2.2.2.1, List.mapM_cons,
        sfEvalDeclOne]
      cases sfEvalCval names exprs ni lps ti with
      | none => rfl
      | some cv =>
        simp only [Option.map_some, sf_bind_some, sfDecU32_pu32 vi h1.2.2.2.2.1]
        cases exprs[vi]? with
        | none => rfl
        | some val =>
          simp only [sf_bind_some, sfDecHints_enc hk hh h1.2.2.2.2.2]
          cases sfEvalHints (hk % 256) hh with
          | none => rfl
          | some hints =>
            simp only [Option.map_some, sf_bind_some, sfDecU8_pu8]
            cases sfDecSafety (saf % 256) with
            | none => rfl
            | some safety =>
              simp only [sf_bind_some, sf_pure, ih hr]
              cases rest.mapM (sfEvalDeclOne names exprs) <;> rfl
    | thmDecl ni lps ti vi =>
      simp only [List.length_cons, List.flatMap_cons, List.append_assoc, sfEncDecl, sfDecDeclsAux,
        sfDecDeclOne, sfDecU8_pu8, sf_bind_some, show (2 % 256 == 4) = false from rfl,
        show (2 % 256 == 0) = false from rfl, show (2 % 256 == 1) = false from rfl,
        show (2 % 256 == 2) = true from rfl, Bool.false_eq_true, ↓reduceIte,
        sfDecCval_enc names exprs ni lps ti h1.1 h1.2.1 h1.2.2.1 h1.2.2.2.1, List.mapM_cons,
        sfEvalDeclOne]
      cases sfEvalCval names exprs ni lps ti with
      | none => rfl
      | some cv =>
        simp only [Option.map_some, sf_bind_some, sfDecU32_pu32 vi h1.2.2.2.2]
        cases exprs[vi]? with
        | none => rfl
        | some val =>
          simp only [sf_bind_some, sf_pure, ih hr]
          cases rest.mapM (sfEvalDeclOne names exprs) <;> rfl
    | inductDecl lps np iu tys =>
      simp only [List.length_cons, List.flatMap_cons, List.append_assoc, sfEncDecl, sfDecDeclsAux,
        sfDecDeclOne, sfDecU8_pu8, sf_bind_some, show (6 % 256 == 4) = false from rfl,
        show (6 % 256 == 0) = false from rfl, show (6 % 256 == 1) = false from rfl,
        show (6 % 256 == 2) = false from rfl, show (6 % 256 == 6) = true from rfl,
        Bool.false_eq_true, ↓reduceIte, sfDecIdxList_pidxList names lps h1.1 h1.2.1,
        List.mapM_cons, sfEvalDeclOne]
      cases sfEvalIdxList names lps with
      | none => rfl
      | some ls =>
        simp only [Option.map_some, sf_bind_some, sfDecU64_pu64 np h1.2.2.1, sfDecU8_pu8,
          sfDecU32_pu32 tys.length h1.2.2.2.1]
        split
        · rfl
        · simp only [sfDecIndTypesAux_enc names exprs tys h1.2.2.2.2]
          cases tys.mapM (sfEvalIndType names exprs) with
          | none => rfl
          | some its =>
            simp only [Option.map_some, sf_bind_some, sf_pure, ih hr]
            cases rest.mapM (sfEvalDeclOne names exprs) <;> rfl

theorem decodeLksfStream_encLksfStream (names : List SfNameEnc) (levels : List SfLevelEnc)
    (exprs : List SfExprEnc) (decls : List SfDeclEnc)
    (hNm : ∀ nm ∈ names, match nm with
      | .anon => True
      | .str pre s => pre < 2 ^ 32 ∧ s.toUTF8.data.toList.length < 2 ^ 32
      | .num pre n => pre < 2 ^ 32 ∧ n < 2 ^ 64)
    (hLv : ∀ lv ∈ levels, match lv with
      | .zero => True | .succ u => u < 2 ^ 32 | .param ni => ni < 2 ^ 32)
    (hEx : ∀ ex ∈ exprs, match ex with
      | .bvar i => i < 2 ^ 64 | .sort li => li < 2 ^ 32
      | .const ni lvs => ni < 2 ^ 32 ∧ lvs.length < 2 ^ 32 ∧ ∀ u ∈ lvs, u < 2 ^ 32
      | .app fi ai => fi < 2 ^ 32 ∧ ai < 2 ^ 32
      | .lam ni ti bi _ | .forallE ni ti bi _ => ni < 2 ^ 32 ∧ ti < 2 ^ 32 ∧ bi < 2 ^ 32
      | .litNat n => n < 2 ^ 64 | .litNatBig n => n < (2 ^ 64) ^ 64)
    (hDc : ∀ d ∈ decls, match d with
      | .axDecl ni lps ti _ => ni < 2 ^ 32 ∧ lps.length < 2 ^ 32 ∧ (∀ u ∈ lps, u < 2 ^ 32) ∧
          ti < 2 ^ 32
      | .defnDecl ni lps ti vi _ hh _ => ni < 2 ^ 32 ∧ lps.length < 2 ^ 32 ∧
          (∀ u ∈ lps, u < 2 ^ 32) ∧ ti < 2 ^ 32 ∧ vi < 2 ^ 32 ∧ hh < 2 ^ 32
      | .thmDecl ni lps ti vi => ni < 2 ^ 32 ∧ lps.length < 2 ^ 32 ∧ (∀ u ∈ lps, u < 2 ^ 32) ∧
          ti < 2 ^ 32 ∧ vi < 2 ^ 32
      | .inductDecl lps np _ tys => lps.length < 2 ^ 32 ∧ (∀ u ∈ lps, u < 2 ^ 32) ∧
          np < 2 ^ 64 ∧ tys.length < 2 ^ 32 ∧
          ∀ t ∈ tys, t.1 < 2 ^ 32 ∧ t.2.1 < 2 ^ 32 ∧ t.2.2.length < 2 ^ 32 ∧
            ∀ p ∈ t.2.2, p.1 < 2 ^ 32 ∧ p.2 < 2 ^ 32)
    (hLens : names.length ≤ 65536 ∧ levels.length ≤ 65536 ∧ exprs.length ≤ 65536 ∧
      decls.length ≤ 65536) :
    decodeLksfStream (encLksfStream names levels exprs decls) =
      sfEvalLksf names levels exprs decls := by
  have hge20 : ¬ (encLksfStream names levels exprs decls).length < 20 := by
    simp only [encLksfStream, sfPu32, List.length_append, List.length_cons, List.length_nil]
    omega
  unfold decodeLksfStream sfEvalLksf
  simp only [hge20, ↓reduceIte]
  unfold encLksfStream
  simp only [List.append_assoc, sfDecU32_pu32 lkSfMagic (by decide),
    sfDecU32_pu32 names.length (by omega), sfDecU32_pu32 levels.length (by omega),
    sfDecU32_pu32 exprs.length (by omega), sfDecU32_pu32 decls.length (by omega),
    sf_bind_some, bne_self_eq_false, Bool.false_or]
  have hL : (names.length > 65536 || levels.length > 65536 || exprs.length > 65536 ||
      decls.length > 65536) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
  simp only [hL, Bool.false_eq_true, ↓reduceIte, sfDecNamesAux_enc names hNm #[]]
  cases sfEvalNamesAux names #[] with
  | none => rfl
  | some ns =>
    simp only [Option.map_some, sf_bind_some, sfDecLevelsAux_enc ns levels hLv #[]]
    cases sfEvalLevelsAux ns levels #[] with
    | none => rfl
    | some ls =>
      simp only [Option.map_some, sf_bind_some, sfDecExprsAux_enc ns ls exprs hEx #[]]
      cases sfEvalExprsAux ns ls exprs #[] with
      | none => rfl
      | some es =>
        have hnil : decls.flatMap sfEncDecl = decls.flatMap sfEncDecl ++ [] := by simp
        simp only [Option.map_some, sf_bind_some]
        rw [hnil, sfDecDeclsAux_enc ns es decls hDc []]
        cases decls.mapM (sfEvalDeclOne ns es) <;> rfl

theorem sfDecPinsAux_enc (names : Array LkName) (exprs : Array LkExpr)
    (pins : List SfPinEnc)
    (hOK : ∀ p ∈ pins, match p with
      | .defn ni lps ti vi _ hh _ => ni < 2 ^ 32 ∧ lps.length < 2 ^ 32 ∧
          (∀ u ∈ lps, u < 2 ^ 32) ∧ ti < 2 ^ 32 ∧ vi < 2 ^ 32 ∧ hh < 2 ^ 32
      | .induct ni lps ti np nidx all cts nn _ => ni < 2 ^ 32 ∧ lps.length < 2 ^ 32 ∧
          (∀ u ∈ lps, u < 2 ^ 32) ∧ ti < 2 ^ 32 ∧ np < 2 ^ 64 ∧ nidx < 2 ^ 64 ∧
          all.length < 2 ^ 32 ∧ (∀ u ∈ all, u < 2 ^ 32) ∧
          cts.length < 2 ^ 32 ∧ (∀ u ∈ cts, u < 2 ^ 32) ∧ nn < 2 ^ 64
      | .ctor ni lps ti indI cidx np nf _ => ni < 2 ^ 32 ∧ lps.length < 2 ^ 32 ∧
          (∀ u ∈ lps, u < 2 ^ 32) ∧ ti < 2 ^ 32 ∧ indI < 2 ^ 32 ∧
          cidx < 2 ^ 64 ∧ np < 2 ^ 64 ∧ nf < 2 ^ 64) (r : List UInt8) :
    sfDecPinsAux names exprs pins.length (pins.flatMap sfEncPin ++ r) =
      (pins.mapM (sfEvalPin names exprs)).map (fun out => (out, r)) := by
  induction pins with
  | nil => rfl
  | cons p rest ih =>
    have h1 := hOK p List.mem_cons_self
    have hr := fun x hx => hOK x (List.mem_cons_of_mem p hx)
    cases p with
    | defn ni lps ti vi hk hh saf =>
      simp only [List.length_cons, List.flatMap_cons, sfEncPin, sfEncCval, List.append_assoc,
        sfDecPinsAux, sfDecPinOne, sfDecU8_pu8, sf_bind_some, sfDecU32_pu32 ni h1.1,
        show (1 % 256 == 0) = false from rfl, show (1 % 256 == 1) = true from rfl,
        Bool.false_eq_true, ↓reduceIte, List.mapM_cons, sfEvalPin, sfEvalCval]
      cases names[ni]? with
      | none => rfl
      | some nm =>
        simp only [sf_bind_some, sfDecIdxList_pidxList names lps h1.2.1 h1.2.2.1]
        cases sfEvalIdxList names lps with
        | none => rfl
        | some ls =>
          simp only [Option.map_some, sf_bind_some, sfDecU32_pu32 ti h1.2.2.2.1]
          cases exprs[ti]? with
          | none => rfl
          | some ty =>
            simp only [sf_bind_some, sfDecU32_pu32 vi h1.2.2.2.2.1]
            cases exprs[vi]? with
            | none => rfl
            | some val =>
              simp only [sf_bind_some, sfDecHints_enc hk hh h1.2.2.2.2.2]
              cases sfEvalHints (hk % 256) hh with
              | none => rfl
              | some hints =>
                simp only [Option.map_some, sf_bind_some, sfDecU8_pu8]
                cases sfDecSafety (saf % 256) with
                | none => rfl
                | some safety =>
                  simp only [sf_bind_some, sf_pure, ih hr]
                  cases rest.mapM (sfEvalPin names exprs) <;> rfl
    | induct ni lps ti np nidx all cts nn fl =>
      simp only [List.length_cons, List.flatMap_cons, sfEncPin, sfEncCval, List.append_assoc,
        sfDecPinsAux, sfDecPinOne, sfDecU8_pu8, sf_bind_some, sfDecU32_pu32 ni h1.1,
        show (2 % 256 == 0) = false from rfl, show (2 % 256 == 1) = false from rfl,
        show (2 % 256 == 2) = true from rfl, Bool.false_eq_true, ↓reduceIte, List.mapM_cons,
        sfEvalPin, sfEvalCval]
      cases names[ni]? with
      | none => rfl
      | some nm =>
        simp only [sf_bind_some, sfDecIdxList_pidxList names lps h1.2.1 h1.2.2.1]
        cases sfEvalIdxList names lps with
        | none => rfl
        | some ls =>
          simp only [Option.map_some, sf_bind_some, sfDecU32_pu32 ti h1.2.2.2.1]
          cases exprs[ti]? with
          | none => rfl
          | some ty =>
            simp only [sf_bind_some, sfDecU64_pu64 np h1.2.2.2.2.1,
              sfDecU64_pu64 nidx h1.2.2.2.2.2.1,
              sfDecIdxList_pidxList names all h1.2.2.2.2.2.2.1 h1.2.2.2.2.2.2.2.1]
            cases sfEvalIdxList names all with
            | none => rfl
            | some allNm =>
              simp only [Option.map_some, sf_bind_some,
                sfDecIdxList_pidxList names cts h1.2.2.2.2.2.2.2.2.1 h1.2.2.2.2.2.2.2.2.2.1]
              cases sfEvalIdxList names cts with
              | none => rfl
              | some ctsNm =>
                simp only [Option.map_some, sf_bind_some,
                  sfDecU64_pu64 nn h1.2.2.2.2.2.2.2.2.2.2, sfDecU8_pu8, sf_pure, ih hr]
                cases rest.mapM (sfEvalPin names exprs) <;> rfl
    | ctor ni lps ti indI cidx np nf iu =>
      simp only [List.length_cons, List.flatMap_cons, sfEncPin, sfEncCval, List.append_assoc,
        sfDecPinsAux, sfDecPinOne, sfDecU8_pu8, sf_bind_some, sfDecU32_pu32 ni h1.1,
        show (3 % 256 == 0) = false from rfl, show (3 % 256 == 1) = false from rfl,
        show (3 % 256 == 2) = false from rfl, show (3 % 256 == 3) = true from rfl,
        Bool.false_eq_true, ↓reduceIte, List.mapM_cons, sfEvalPin, sfEvalCval]
      cases names[ni]? with
      | none => rfl
      | some nm =>
        simp only [sf_bind_some, sfDecIdxList_pidxList names lps h1.2.1 h1.2.2.1]
        cases sfEvalIdxList names lps with
        | none => rfl
        | some ls =>
          simp only [Option.map_some, sf_bind_some, sfDecU32_pu32 ti h1.2.2.2.1]
          cases exprs[ti]? with
          | none => rfl
          | some ty =>
            simp only [sf_bind_some, sfDecU32_pu32 indI h1.2.2.2.2.1]
            cases names[indI]? with
            | none => rfl
            | some indNm =>
              simp only [sf_bind_some, sfDecU64_pu64 cidx h1.2.2.2.2.2.1,
                sfDecU64_pu64 np h1.2.2.2.2.2.2.1, sfDecU64_pu64 nf h1.2.2.2.2.2.2.2,
                sfDecU8_pu8, sf_pure, ih hr]
              cases rest.mapM (sfEvalPin names exprs) <;> rfl

theorem decodeU64LE_encLkmvBlob (names : List SfNameEnc) (levels : List SfLevelEnc)
    (exprs : List SfExprEnc) (mv : SfModeVEnc)
    (hfit : (encLkmvBlob names levels exprs mv).length < 2 ^ 64) :
    decodeU64LE (encLkmvBlob names levels exprs mv) =
      (encLkmvBlob names levels exprs mv).length := by
  unfold encLkmvBlob at hfit ⊢
  dsimp only at hfit ⊢
  generalize hbody :
    (sfPu32 lkMvMagic ++ sfPu32 names.length ++ sfPu32 levels.length ++
      sfPu32 exprs.length ++ sfPu32 mv.pins.length ++ sfPu32 0 ++
      names.flatMap sfEncName ++ levels.flatMap sfEncLevel ++ exprs.flatMap sfEncExpr ++
      sfPu32 mv.rslWpName ++ sfPu32 mv.evalWpName ++ sfPu32 mv.resOkHead ++
      sfPu32 mv.prodMkHead ++ sfPu32 mv.csWithinHead ++ sfPu32 mv.csHead ++
      mv.pins.flatMap sfEncPin) = body at hfit ⊢
  have hlen : (sfPu64 (body.length + 8) ++ body).length = body.length + 8 := by
    simp only [List.length_append, sfPu64, sfPu32, List.length_cons, List.length_nil]; omega
  rw [hlen] at hfit ⊢
  exact decodeU64LE_sfPu64 (body.length + 8) hfit body

theorem decodeLkmvBlob_encLkmvBlob (names : List SfNameEnc) (levels : List SfLevelEnc)
    (exprs : List SfExprEnc) (mv : SfModeVEnc)
    (hNm : ∀ nm ∈ names, match nm with
      | .anon => True
      | .str pre s => pre < 2 ^ 32 ∧ s.toUTF8.data.toList.length < 2 ^ 32
      | .num pre n => pre < 2 ^ 32 ∧ n < 2 ^ 64)
    (hLv : ∀ lv ∈ levels, match lv with
      | .zero => True | .succ u => u < 2 ^ 32 | .param ni => ni < 2 ^ 32)
    (hEx : ∀ ex ∈ exprs, match ex with
      | .bvar i => i < 2 ^ 64 | .sort li => li < 2 ^ 32
      | .const ni lvs => ni < 2 ^ 32 ∧ lvs.length < 2 ^ 32 ∧ ∀ u ∈ lvs, u < 2 ^ 32
      | .app fi ai => fi < 2 ^ 32 ∧ ai < 2 ^ 32
      | .lam ni ti bi _ | .forallE ni ti bi _ => ni < 2 ^ 32 ∧ ti < 2 ^ 32 ∧ bi < 2 ^ 32
      | .litNat n => n < 2 ^ 64 | .litNatBig n => n < (2 ^ 64) ^ 64)
    (hMv : mv.rslWpName < 2 ^ 32 ∧ mv.evalWpName < 2 ^ 32 ∧ mv.resOkHead < 2 ^ 32 ∧
      mv.prodMkHead < 2 ^ 32 ∧ mv.csWithinHead < 2 ^ 32 ∧ mv.csHead < 2 ^ 32 ∧
      ∀ p ∈ mv.pins, match p with
        | .defn ni lps ti vi _ hh _ => ni < 2 ^ 32 ∧ lps.length < 2 ^ 32 ∧
            (∀ u ∈ lps, u < 2 ^ 32) ∧ ti < 2 ^ 32 ∧ vi < 2 ^ 32 ∧ hh < 2 ^ 32
        | .induct ni lps ti np nidx all cts nn _ => ni < 2 ^ 32 ∧ lps.length < 2 ^ 32 ∧
            (∀ u ∈ lps, u < 2 ^ 32) ∧ ti < 2 ^ 32 ∧ np < 2 ^ 64 ∧ nidx < 2 ^ 64 ∧
            all.length < 2 ^ 32 ∧ (∀ u ∈ all, u < 2 ^ 32) ∧
            cts.length < 2 ^ 32 ∧ (∀ u ∈ cts, u < 2 ^ 32) ∧ nn < 2 ^ 64
        | .ctor ni lps ti indI cidx np nf _ => ni < 2 ^ 32 ∧ lps.length < 2 ^ 32 ∧
            (∀ u ∈ lps, u < 2 ^ 32) ∧ ti < 2 ^ 32 ∧ indI < 2 ^ 32 ∧
            cidx < 2 ^ 64 ∧ np < 2 ^ 64 ∧ nf < 2 ^ 64)
    (hLens : names.length ≤ 65536 ∧ levels.length ≤ 65536 ∧ exprs.length ≤ 65536 ∧
      1 ≤ mv.pins.length ∧ mv.pins.length ≤ 256 ∧
      (encLkmvBlob names levels exprs mv).length ≤ 16777216) :
    decodeLkmvBlob (encLkmvBlob names levels exprs mv) =
      sfEvalLkmv names levels exprs mv := by
  have hge32 : 32 ≤ (encLkmvBlob names levels exprs mv).length := by
    simp only [encLkmvBlob, sfPu64, sfPu32, List.length_append, List.length_cons, List.length_nil]
    omega
  have hmax : (encLkmvBlob names levels exprs mv).length ≤ 16777216 := hLens.2.2.2.2.2
  unfold decodeLkmvBlob sfEvalLkmv
  unfold encLkmvBlob at hge32 hmax ⊢
  dsimp only at hge32 hmax ⊢
  generalize hbodyDef :
    (sfPu32 lkMvMagic ++ sfPu32 names.length ++ sfPu32 levels.length ++
      sfPu32 exprs.length ++ sfPu32 mv.pins.length ++ sfPu32 0 ++
      names.flatMap sfEncName ++ levels.flatMap sfEncLevel ++ exprs.flatMap sfEncExpr ++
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
  simp only [sf_bind_some, hGuard1, Bool.false_eq_true, ↓reduceIte]
  rw [← hbodyDef]
  simp only [List.append_assoc, sfDecU32_pu32 lkMvMagic (by decide),
    sfDecU32_pu32 names.length (by omega), sfDecU32_pu32 levels.length (by omega),
    sfDecU32_pu32 exprs.length (by omega), sfDecU32_pu32 mv.pins.length (by omega),
    sfDecU32_pu32 0 (by decide), sf_bind_some, bne_self_eq_false, Bool.false_or]
  have hL : (names.length > 65536 || levels.length > 65536 || exprs.length > 65536 ||
      mv.pins.length == 0 || mv.pins.length > 256) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne]; omega
  simp only [hL, Bool.false_eq_true, ↓reduceIte, sfDecNamesAux_enc names hNm #[]]
  cases sfEvalNamesAux names #[] with
  | none => rfl
  | some ns =>
    simp only [Option.map_some, sf_bind_some, sfDecLevelsAux_enc ns levels hLv #[]]
    cases sfEvalLevelsAux ns levels #[] with
    | none => rfl
    | some ls =>
      simp only [Option.map_some, sf_bind_some, sfDecExprsAux_enc ns ls exprs hEx #[]]
      cases sfEvalExprsAux ns ls exprs #[] with
      | none => rfl
      | some es =>
        simp only [Option.map_some, sf_bind_some, sfDecU32_pu32 mv.rslWpName hMv.1,
          sfDecU32_pu32 mv.evalWpName hMv.2.1, sfDecU32_pu32 mv.resOkHead hMv.2.2.1,
          sfDecU32_pu32 mv.prodMkHead hMv.2.2.2.1, sfDecU32_pu32 mv.csWithinHead hMv.2.2.2.2.1,
          sfDecU32_pu32 mv.csHead hMv.2.2.2.2.2.1]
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
                    simp only [sf_bind_some]
                    have hnil : mv.pins.flatMap sfEncPin = mv.pins.flatMap sfEncPin ++ [] := by simp
                    rw [hnil, sfDecPinsAux_enc ns es mv.pins hMv.2.2.2.2.2.2 []]
                    cases mv.pins.mapM (sfEvalPin ns es) <;> rfl

@[expose] def sfNameEncOkB : SfNameEnc → Bool
  | .anon => true
  | .str pre s => decide (pre < 2 ^ 32 ∧ s.toUTF8.data.toList.length < 2 ^ 32)
  | .num pre n => decide (pre < 2 ^ 32 ∧ n < 2 ^ 64)

@[expose] def sfLevelEncOkB : SfLevelEnc → Bool
  | .zero => true
  | .succ u => decide (u < 2 ^ 32)
  | .param ni => decide (ni < 2 ^ 32)

@[expose] def sfExprEncOkB : SfExprEnc → Bool
  | .bvar i => decide (i < 2 ^ 64)
  | .sort li => decide (li < 2 ^ 32)
  | .const ni lvs =>
    decide (ni < 2 ^ 32 ∧ lvs.length < 2 ^ 32) && lvs.all (fun u => decide (u < 2 ^ 32))
  | .app fi ai => decide (fi < 2 ^ 32 ∧ ai < 2 ^ 32)
  | .lam ni ti bi _ | .forallE ni ti bi _ => decide (ni < 2 ^ 32 ∧ ti < 2 ^ 32 ∧ bi < 2 ^ 32)
  | .litNat n => decide (n < 2 ^ 64)
  | .litNatBig n => decide (n < (2 ^ 64) ^ 64)

@[expose] def sfDeclEncOkB : SfDeclEnc → Bool
  | .axDecl ni lps ti _ =>
    decide (ni < 2 ^ 32 ∧ lps.length < 2 ^ 32 ∧ ti < 2 ^ 32) &&
    lps.all (fun u => decide (u < 2 ^ 32))
  | .defnDecl ni lps ti vi _ hh _ =>
    decide (ni < 2 ^ 32 ∧ lps.length < 2 ^ 32 ∧ ti < 2 ^ 32 ∧ vi < 2 ^ 32 ∧ hh < 2 ^ 32) &&
    lps.all (fun u => decide (u < 2 ^ 32))
  | .thmDecl ni lps ti vi =>
    decide (ni < 2 ^ 32 ∧ lps.length < 2 ^ 32 ∧ ti < 2 ^ 32 ∧ vi < 2 ^ 32) &&
    lps.all (fun u => decide (u < 2 ^ 32))
  | .inductDecl lps np _ tys =>
    decide (lps.length < 2 ^ 32 ∧ np < 2 ^ 64 ∧ tys.length < 2 ^ 32) &&
    lps.all (fun u => decide (u < 2 ^ 32)) &&
    tys.all fun t =>
      decide (t.1 < 2 ^ 32 ∧ t.2.1 < 2 ^ 32 ∧ t.2.2.length < 2 ^ 32) &&
      t.2.2.all (fun p => decide (p.1 < 2 ^ 32 ∧ p.2 < 2 ^ 32))

@[expose] def sfPinEncOkB : SfPinEnc → Bool
  | .defn ni lps ti vi _ hh _ =>
    decide (ni < 2 ^ 32 ∧ lps.length < 2 ^ 32 ∧ ti < 2 ^ 32 ∧ vi < 2 ^ 32 ∧ hh < 2 ^ 32) &&
    lps.all (fun u => decide (u < 2 ^ 32))
  | .induct ni lps ti np nidx all cts nn _ =>
    decide (ni < 2 ^ 32 ∧ lps.length < 2 ^ 32 ∧ ti < 2 ^ 32 ∧ np < 2 ^ 64 ∧ nidx < 2 ^ 64 ∧
      all.length < 2 ^ 32 ∧ cts.length < 2 ^ 32 ∧ nn < 2 ^ 64) &&
    lps.all (fun u => decide (u < 2 ^ 32)) &&
    all.all (fun u => decide (u < 2 ^ 32)) &&
    cts.all (fun u => decide (u < 2 ^ 32))
  | .ctor ni lps ti indI cidx np nf _ =>
    decide (ni < 2 ^ 32 ∧ lps.length < 2 ^ 32 ∧ ti < 2 ^ 32 ∧ indI < 2 ^ 32 ∧
      cidx < 2 ^ 64 ∧ np < 2 ^ 64 ∧ nf < 2 ^ 64) &&
    lps.all (fun u => decide (u < 2 ^ 32))

private theorem sfNamesOk_of_bool {names : List SfNameEnc} (hNm : names.all sfNameEncOkB = true) :
    ∀ nm ∈ names, match nm with
      | .anon => True
      | .str pre s => pre < 2 ^ 32 ∧ s.toUTF8.data.toList.length < 2 ^ 32
      | .num pre n => pre < 2 ^ 32 ∧ n < 2 ^ 64 := fun nm h => by
  have hb := List.all_eq_true.mp hNm nm h
  cases nm with
  | anon => trivial
  | str pre s => simpa [sfNameEncOkB] using hb
  | num pre n => simpa [sfNameEncOkB] using hb

private theorem sfLevelsOk_of_bool {levels : List SfLevelEnc}
    (hLv : levels.all sfLevelEncOkB = true) :
    ∀ lv ∈ levels, match lv with
      | .zero => True | .succ u => u < 2 ^ 32 | .param ni => ni < 2 ^ 32 := fun lv h => by
  have hb := List.all_eq_true.mp hLv lv h
  cases lv with
  | zero => trivial
  | succ u => simpa [sfLevelEncOkB] using hb
  | param ni => simpa [sfLevelEncOkB] using hb

private theorem sfExprsOk_of_bool {exprs : List SfExprEnc} (hEx : exprs.all sfExprEncOkB = true) :
    ∀ ex ∈ exprs, match ex with
      | .bvar i => i < 2 ^ 64 | .sort li => li < 2 ^ 32
      | .const ni lvs => ni < 2 ^ 32 ∧ lvs.length < 2 ^ 32 ∧ ∀ u ∈ lvs, u < 2 ^ 32
      | .app fi ai => fi < 2 ^ 32 ∧ ai < 2 ^ 32
      | .lam ni ti bi _ | .forallE ni ti bi _ => ni < 2 ^ 32 ∧ ti < 2 ^ 32 ∧ bi < 2 ^ 32
      | .litNat n => n < 2 ^ 64 | .litNatBig n => n < (2 ^ 64) ^ 64 := fun ex h => by
  have hb := List.all_eq_true.mp hEx ex h
  cases ex with
  | bvar i => simpa [sfExprEncOkB] using hb
  | sort li => simpa [sfExprEncOkB] using hb
  | const ni lvs =>
    simp only [sfExprEncOkB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hb
    exact ⟨hb.1.1, hb.1.2, hb.2⟩
  | app fi ai => simpa [sfExprEncOkB] using hb
  | lam ni ti bi _ => simpa [sfExprEncOkB] using hb
  | forallE ni ti bi _ => simpa [sfExprEncOkB] using hb
  | litNat n => simpa [sfExprEncOkB] using hb
  | litNatBig n => simpa [sfExprEncOkB] using hb

theorem decodeLksfStream_encLksfStream_of_bool (names : List SfNameEnc) (levels : List SfLevelEnc)
    (exprs : List SfExprEnc) (decls : List SfDeclEnc)
    (hNm : names.all sfNameEncOkB = true) (hLv : levels.all sfLevelEncOkB = true)
    (hEx : exprs.all sfExprEncOkB = true) (hDc : decls.all sfDeclEncOkB = true)
    (hLens : names.length ≤ 65536 ∧ levels.length ≤ 65536 ∧ exprs.length ≤ 65536 ∧
      decls.length ≤ 65536) :
    decodeLksfStream (encLksfStream names levels exprs decls) =
      sfEvalLksf names levels exprs decls :=
  decodeLksfStream_encLksfStream names levels exprs decls
    (sfNamesOk_of_bool hNm) (sfLevelsOk_of_bool hLv) (sfExprsOk_of_bool hEx)
    (fun d h => by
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
          ⟨hbt.1.1, hbt.1.2.1, hbt.1.2.2, hbt.2⟩⟩)
    hLens

theorem decodeLkmvBlob_encLkmvBlob_of_bool (names : List SfNameEnc) (levels : List SfLevelEnc)
    (exprs : List SfExprEnc) (mv : SfModeVEnc)
    (hNm : names.all sfNameEncOkB = true) (hLv : levels.all sfLevelEncOkB = true)
    (hEx : exprs.all sfExprEncOkB = true)
    (hHd : mv.rslWpName < 2 ^ 32 ∧ mv.evalWpName < 2 ^ 32 ∧ mv.resOkHead < 2 ^ 32 ∧
      mv.prodMkHead < 2 ^ 32 ∧ mv.csWithinHead < 2 ^ 32 ∧ mv.csHead < 2 ^ 32)
    (hPins : mv.pins.all sfPinEncOkB = true)
    (hLens : names.length ≤ 65536 ∧ levels.length ≤ 65536 ∧ exprs.length ≤ 65536 ∧
      1 ≤ mv.pins.length ∧ mv.pins.length ≤ 256 ∧
      (encLkmvBlob names levels exprs mv).length ≤ 16777216) :
    decodeLkmvBlob (encLkmvBlob names levels exprs mv) =
      sfEvalLkmv names levels exprs mv :=
  decodeLkmvBlob_encLkmvBlob names levels exprs mv
    (sfNamesOk_of_bool hNm) (sfLevelsOk_of_bool hLv) (sfExprsOk_of_bool hEx)
    ⟨hHd.1, hHd.2.1, hHd.2.2.1, hHd.2.2.2.1, hHd.2.2.2.2.1, hHd.2.2.2.2.2, fun p hp => by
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
          hb.1.2.2.2.2.2.1, hb.1.2.2.2.2.2.2⟩⟩
    hLens

theorem sfMap_const8_sum :
    ∀ xs : List Nat, (xs.map fun _ => 0 + 1 + 1 + 1 + 1 + (0 + 1 + 1 + 1 + 1)).sum = 8 * xs.length
  | [] => rfl
  | _ :: rest => by
    simp only [List.map_cons, List.sum_cons, List.length_cons, sfMap_const8_sum rest]; omega

@[expose] def sfRevGet? {α : Type} (xs : List α) (len i : Nat) : Option α :=
  if i < len then xs[len - 1 - i]? else none

theorem sf_arr_getElem?_mk {α : Type} (xs : List α) (i : Nat) :
    (Array.mk xs)[i]? = xs[i]? := by simp

theorem sfRevGet?_eq {α : Type} (xs : List α) (i : Nat) :
    sfRevGet? xs.reverse xs.length i = (Array.mk xs)[i]? := by
  unfold sfRevGet?
  rw [sf_arr_getElem?_mk]
  by_cases h : i < xs.length
  · simp only [h, ↓reduceIte, List.getElem?_eq_getElem h]
    have hr : xs.length - 1 - i < xs.reverse.length := by simp; omega
    rw [List.getElem?_eq_getElem hr, List.getElem_reverse]; congr 2; omega
  · simp only [h, ↓reduceIte, List.getElem?_eq_none (Nat.le_of_not_lt h)]

theorem sf_arr_push_mk {α : Type} (xs : List α) (v : α) :
    (Array.mk xs).push v = Array.mk (xs ++ [v]) := Array.ext_iff.mpr (by simp)

theorem sf_evalIdxList_mk {α : Type} (xs : List α) (is : List Nat) :
    sfEvalIdxList (Array.mk xs) is =
      if is.length > 256 then none else is.mapM (fun i => xs[i]?) := by
  unfold sfEvalIdxList; simp only [sf_arr_getElem?_mk]

@[expose] def sfEvalExprsRev (ns : List LkName) (ls : List LkLevel) :
    List SfExprEnc → Nat → List LkExpr → Option (List LkExpr)
  | [], _, acc => some acc
  | .bvar i :: rest, len, acc => sfEvalExprsRev ns ls rest (len + 1) (.bvar i :: acc)
  | .sort li :: rest, len, acc => do
    let lv ← ls[li]?; sfEvalExprsRev ns ls rest (len + 1) (.sort lv :: acc)
  | .const ni lvs :: rest, len, acc => do
    let nm ← ns[ni]?
    let l ← if lvs.length > 256 then none else lvs.mapM (fun i => ls[i]?)
    sfEvalExprsRev ns ls rest (len + 1) (.const nm l :: acc)
  | .app fi ai :: rest, len, acc => do
    let fe ← sfRevGet? acc len fi; let ae ← sfRevGet? acc len ai
    sfEvalExprsRev ns ls rest (len + 1) (.app fe ae :: acc)
  | .lam ni ti bi binfo :: rest, len, acc => do
    let nm ← ns[ni]?; let te ← sfRevGet? acc len ti; let be ← sfRevGet? acc len bi
    sfEvalExprsRev ns ls rest (len + 1) (.lam nm te be (sfDecBinderInfo (binfo % 4)) :: acc)
  | .forallE ni ti bi binfo :: rest, len, acc => do
    let nm ← ns[ni]?; let te ← sfRevGet? acc len ti; let be ← sfRevGet? acc len bi
    sfEvalExprsRev ns ls rest (len + 1) (.forallE nm te be (sfDecBinderInfo (binfo % 4)) :: acc)
  | .litNat n :: rest, len, acc => sfEvalExprsRev ns ls rest (len + 1) (.lit (.natVal n) :: acc)
  | .litNatBig n :: rest, len, acc => sfEvalExprsRev ns ls rest (len + 1) (.lit (.natVal n) :: acc)

theorem sf_opt_bind_some {α β : Type} (a : α) (f : α → Option β) :
    (some a >>= f) = f a := rfl

theorem sfEvalExprsAux_eq_rev (ns : List LkName) (ls : List LkLevel)
    (exprs : List SfExprEnc) (acc : List LkExpr) :
    sfEvalExprsAux (Array.mk ns) (Array.mk ls) exprs (Array.mk acc) =
      (sfEvalExprsRev ns ls exprs acc.length acc.reverse).map (fun r => Array.mk r.reverse) := by
  induction exprs generalizing acc with
  | nil => simp [sfEvalExprsAux, sfEvalExprsRev]
  | cons ex rest ih =>
    have hstep : ∀ v : LkExpr,
        sfEvalExprsAux (Array.mk ns) (Array.mk ls) rest ((Array.mk acc).push v) =
          (sfEvalExprsRev ns ls rest (acc.length + 1) (v :: acc.reverse)).map
            (fun r => Array.mk r.reverse) := fun v => by
      rw [sf_arr_push_mk, ih (acc ++ [v])]; simp [List.length_append, List.reverse_append]
    cases ex with
    | bvar i => exact hstep _
    | litNat n => exact hstep _
    | litNatBig n => exact hstep _
    | sort li =>
      simp only [sfEvalExprsAux, sfEvalExprsRev, sf_arr_getElem?_mk]
      cases ls[li]? with | none => rfl | some lv => exact hstep _
    | const ni lvs =>
      simp only [sfEvalExprsAux, sfEvalExprsRev, sf_arr_getElem?_mk, sf_evalIdxList_mk]
      cases ns[ni]? with
      | none => rfl
      | some nm =>
        split
        · rfl
        · cases lvs.mapM (fun i => ls[i]?) with | none => rfl | some l => exact hstep _
    | app fi ai =>
      simp only [sfEvalExprsAux, sfEvalExprsRev, ← sfRevGet?_eq acc]
      cases sfRevGet? acc.reverse acc.length fi with
      | none => rfl
      | some fe =>
        cases sfRevGet? acc.reverse acc.length ai with | none => rfl | some ae => exact hstep _
    | lam ni ti bi binfo =>
      simp only [sfEvalExprsAux, sfEvalExprsRev, sf_arr_getElem?_mk ns, ← sfRevGet?_eq acc]
      cases ns[ni]? with
      | none => rfl
      | some nm =>
        cases sfRevGet? acc.reverse acc.length ti with
        | none => rfl
        | some te =>
          cases sfRevGet? acc.reverse acc.length bi with | none => rfl | some be => exact hstep _
    | forallE ni ti bi binfo =>
      simp only [sfEvalExprsAux, sfEvalExprsRev, sf_arr_getElem?_mk ns, ← sfRevGet?_eq acc]
      cases ns[ni]? with
      | none => rfl
      | some nm =>
        cases sfRevGet? acc.reverse acc.length ti with
        | none => rfl
        | some te =>
          cases sfRevGet? acc.reverse acc.length bi with | none => rfl | some be => exact hstep _

@[expose] def sfExprSmallB : SfExprEnc → Bool
  | .const _ lvs => lvs.length ≤ 1 | _ => true

theorem sfEncExpr_len_le {e : SfExprEnc} (hs : sfExprSmallB e = true) :
    (sfEncExpr e).length ≤ 517 := by
  have h8 : ∀ x, (sfPu8 x).length = 1 := fun _ => rfl
  have h32 : ∀ x, (sfPu32 x).length = 4 := fun _ => rfl
  have h64 : ∀ x, (sfPu64 x).length = 8 := fun _ => rfl
  cases e with
  | litNatBig n =>
    have hEq : (sfEncExpr (.litNatBig n)).length = 5 + 8 * (sfNatLimbsAux 64 n).length := by
      simp only [sfEncExpr, List.length_append, List.length_flatMap, h8, h32, h64, sfMap_const8_sum]
    rw [hEq]; exact Nat.add_le_add_left (Nat.mul_le_mul_left 8 (sfNatLimbsAux_length_le 64 n)) 5
  | const ni lvs =>
    have hl : lvs.length ≤ 1 := of_decide_eq_true hs
    have h4m : ∀ xs : List Nat, (xs.map (fun _ => 4)).sum = 4 * xs.length := by
      intro xs; induction xs with | nil => rfl | cons _ _ ih => simp [ih]; omega
    simp only [sfEncExpr, sfPidxList, List.length_append, List.length_flatMap, h8, h32, h4m]; omega
  | bvar _ | litNat _ => simp only [sfEncExpr, List.length_append, h8, h64]; decide
  | sort _ | app _ _ | lam _ _ _ _ | forallE _ _ _ _ =>
    simp only [sfEncExpr, List.length_append, h8, h32]; decide

theorem sfFlatMap_expr_len_le :
    ∀ (es : List SfExprEnc), es.all sfExprSmallB = true →
      (es.flatMap sfEncExpr).length ≤ 517 * es.length
  | [], _ => Nat.le_refl 0
  | e :: es, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    have h1 := sfEncExpr_len_le h.1; have h2 := sfFlatMap_expr_len_le es h.2
    simp only [List.flatMap_cons, List.length_append, List.length_cons]; omega

end

private theorem lkSfConcreteWitnessesCodec_std3_bundle : True := by
  let _ := @sf_const0
  let _ := @sf_constB0
  let _ := @trNatLit_wf
  let _ := @trNatLit_hasConst
  let _ := @hTrNatLitB_of_nat
  let _ := @sf_addInduct1_step
  let _ := @sf_addDefn0_step
  let _ := @sf_addThm0_step
  let _ := @addInductBudget_okConst_old
  let _ := @not_mem_of_root_ne
  let _ := @vFalseDecl_roots_cw
  let _ := @vTrueDecl_roots_cw
  let _ := @vBoolDecl_roots_cw
  let _ := @vNatDecl_roots_cw
  let _ := @vEqDecl_roots_cw
  let _ := @respectsStdHooks_false_cw
  let _ := @respectsStdHooks_eq_cw
  let _ := @decodeU64LE_encLkmvBlob
  let _ := @decodeLksfStream_encLksfStream
  let _ := @decodeLkmvBlob_encLkmvBlob
  let _ := @decodeLksfStream_encLksfStream_of_bool
  let _ := @decodeLkmvBlob_encLkmvBlob_of_bool
  let _ := @sfMap_const8_sum
  let _ := @sfEvalExprsAux_eq_rev
  let _ := @sfFlatMap_expr_len_le
  trivial

#assert_std3 lkSfConcreteWitnessesCodec_std3_bundle

end LeanQbe.T.Examples.LeanKernel.SingleFile.ConcreteWitnesses
