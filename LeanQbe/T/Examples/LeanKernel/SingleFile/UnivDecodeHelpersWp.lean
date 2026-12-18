/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Core.Spec
public import LeanQbe.T.Examples.LeanKernel.Env.Spec
public import LeanQbe.T.Examples.LeanKernel.SingleFile.Decode
public import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpDecode
public import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Examples.LeanKernel.SingleFile.WpDecode
import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpDecode2
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation

/-!
# Universal `∀ bs : List UInt8` SingleFile Binary Decoder WPs — Part 1
(`SingleFile/UnivDecodeHelpersWp`)

Architecture-free (`0` ISA imports, `XPost := False`, `set_option framecalc.check true`,
`<= std3`, `#assert_std3`, `0` `sorry`, `0` `maxHeartbeats`) universal input-parametric
(`∀ bs : List UInt8`) FrameCalc WPs for `SingleFile/Decode.lean`:

1. **Exact Pure Byte Decoders (`univDecodeFilePure`, `univDecodeModeVBlobPure`)** matching
   `SingleFile/Decode.lean` byte-for-byte on every `bs : List UInt8`.
2. **Abstract Heap/Denotation Interface (`Bag`, `LkDecVal`, `DecodeModel`, `DecodeBaseSpecs`,
   `DecodeModeVSpecs`)** with soundness-only OOM expediter (`extra : Bag` on error/OOM paths
   leaving `M.inv rt st' _` intact, and exact `M.den` invariants on every success path).
3. **Universal `∀ bs : List UInt8` Cursor WPs (Part 1):**
   - `univ_cur_u8_wp`, `univ_cur_u32_wp`, `univ_cur_u64_wp` (reusing `WpDecode.lk_sf_cur_*_wp`)
   - Remaining 19 binary decoder WPs live in `UnivDecodeHelpersWp2`–`UnivDecodeHelpersWp9`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeHelpersWp

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.SingleFile.Decode
open LeanQbe.T.Examples.LeanKernel.SingleFile.WpDecode
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpDecode
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpDecode2
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivDecodeHelpersWp leaked arch imports: {arch.toList}"

public section

/-! ## 1. Exact Pure `∀ bs : List UInt8` Binary Decoders -/

@[expose] def univMagicLksf : Nat := 0x46534B4C
@[expose] def univMagicLkmv : Nat := 0x564D4B4C
@[expose] def univNoIdx : Nat := 0xFFFFFFFF

@[expose] def univDecU8 : List UInt8 → Option (Nat × List UInt8)
  | b :: r => some (b.toNat, r)
  | [] => none

@[expose] def univDecU32 : List UInt8 → Option (Nat × List UInt8)
  | b0 :: b1 :: b2 :: b3 :: r =>
    some (b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat)), r)
  | _ => none

@[expose] def univDecU64 : List UInt8 → Option (Nat × List UInt8)
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: r =>
    let lo := b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat))
    let hi := b4.toNat + 256 * (b5.toNat + 256 * (b6.toNat + 256 * b7.toNat))
    some (lo + 4294967296 * hi, r)
  | _ => none

@[expose] def univDecBytesExact : Nat → List UInt8 → Option (List UInt8 × List UInt8)
  | 0, bs => some ([], bs)
  | k + 1, b :: r => (univDecBytesExact k r).map fun (xs, rem) => (b :: xs, rem)
  | _ + 1, [] => none

@[expose] def univDecString (bs : List UInt8) : Option (List UInt8 × List UInt8) := do
  let (slen, bs1) ← univDecU32 bs
  if slen > 65536 then none else univDecBytesExact slen bs1

@[expose] def univDecIdxListAux {α : Type} (tbl : Array α) :
    Nat → List UInt8 → Option (List α × List UInt8)
  | 0, bs => some ([], bs)
  | k + 1, bs => do
    let (idx, bs1) ← univDecU32 bs
    let x ← tbl[idx]?
    let (xs, bs2) ← univDecIdxListAux tbl k bs1
    some (x :: xs, bs2)

@[expose] def univDecIdxList {α : Type} (tbl : Array α) (bs : List UInt8) :
    Option (List α × List UInt8) := do
  let (cnt, bs1) ← univDecU32 bs
  if cnt > 256 then none else univDecIdxListAux tbl cnt bs1

@[expose] def univDecNamesAux :
    Nat → Array LkName → List UInt8 → Option (Array LkName × List UInt8)
  | 0, acc, bs => some (acc, bs)
  | k + 1, acc, bs => do
    let (tag, bs1) ← univDecU8 bs
    if tag == 0 then univDecNamesAux k (acc.push .anonymous) bs1
    else if tag == 1 then
      let (pre, bs2) ← univDecU32 bs1
      let pnm ← acc[pre]?
      let (s, bs3) ← univDecString bs2
      univDecNamesAux k (acc.push (.str pnm s)) bs3
    else if tag == 2 then
      let (pre, bs2) ← univDecU32 bs1
      let (numV, bs3) ← univDecU64 bs2
      let pnm ← acc[pre]?
      univDecNamesAux k (acc.push (.num pnm numV)) bs3
    else none

@[expose] def univDecLevelsAux (names : Array LkName) :
    Nat → Array LkLevel → List UInt8 → Option (Array LkLevel × List UInt8)
  | 0, acc, bs => some (acc, bs)
  | k + 1, acc, bs => do
    let (tag, bs1) ← univDecU8 bs
    if tag == 0 then univDecLevelsAux names k (acc.push .zero) bs1
    else if tag == 1 then
      let (u, bs2) ← univDecU32 bs1
      let lu ← acc[u]?
      if lu.structDepth + 1 > lkLevelMaxDepth then none
      else univDecLevelsAux names k (acc.push (.succ lu)) bs2
    else if tag == 2 || tag == 3 then
      let (u, bs2) ← univDecU32 bs1
      let (v, bs3) ← univDecU32 bs2
      let lu ← acc[u]?
      let lv ← acc[v]?
      if Nat.max lu.structDepth lv.structDepth + 1 > lkLevelMaxDepth then none
      else univDecLevelsAux names k (acc.push (if tag == 2 then .max lu lv else .imax lu lv)) bs3
    else if tag == 4 then
      let (ni, bs2) ← univDecU32 bs1
      let nm ← names[ni]?
      univDecLevelsAux names k (acc.push (.param nm)) bs2
    else none

@[expose] def univDecBinderInfo : Nat → LkBinderInfo
  | 0 => .default
  | 1 => .implicit
  | 2 => .strictImplicit
  | _ => .instImplicit

@[expose] def univDecLimbsAux : Nat → List UInt8 → Option (List Nat × List UInt8)
  | 0, bs => some ([], bs)
  | k + 1, bs => do
    let (w, bs1) ← univDecU64 bs
    let (ws, bs2) ← univDecLimbsAux k bs1
    some (w :: ws, bs2)

@[expose] def univLimbsToNat : List Nat → Nat
  | [] => 0
  | w :: ws => w + (2 ^ 64) * univLimbsToNat ws

@[expose] def univDecExprOne (names : Array LkName) (levels : Array LkLevel)
    (exprs : Array LkExpr) (bs : List UInt8) : Option (LkExpr × List UInt8) := do
  let (tag, bs1) ← univDecU8 bs
  if tag == 0 then
    let (bv, bs2) ← univDecU64 bs1
    if bv < lkExprMaxBvr then some (.bvar bv, bs2) else none
  else if tag == 3 then
    let (li, bs2) ← univDecU32 bs1
    let lv ← levels[li]?
    some (.sort lv, bs2)
  else if tag == 4 then
    let (ni, bs2) ← univDecU32 bs1
    let nm ← names[ni]?
    let (lvs, bs3) ← univDecIdxList levels bs2
    some (.const nm lvs, bs3)
  else if tag == 5 then
    let (fi, bs2) ← univDecU32 bs1
    let (ai, bs3) ← univDecU32 bs2
    let fe ← exprs[fi]?
    let ae ← exprs[ai]?
    some (.app fe ae, bs3)
  else if tag == 6 || tag == 7 then
    let (ni, bs2) ← univDecU32 bs1
    let (ti, bs3) ← univDecU32 bs2
    let (biE, bs4) ← univDecU32 bs3
    let (binfo, bs5) ← univDecU8 bs4
    let nm ← names[ni]?
    let te ← exprs[ti]?
    let be ← exprs[biE]?
    let bi := univDecBinderInfo (binfo % 4)
    some (if tag == 6 then .lam nm te be bi else .forallE nm te be bi, bs5)
  else if tag == 8 then
    let (ni, bs2) ← univDecU32 bs1
    let (ti, bs3) ← univDecU32 bs2
    let (vi, bs4) ← univDecU32 bs3
    let (bdi, bs5) ← univDecU32 bs4
    let (nd, bs6) ← univDecU8 bs5
    let nm ← names[ni]?
    let te ← exprs[ti]?
    let ve ← exprs[vi]?
    let bde ← exprs[bdi]?
    some (.letE nm te ve bde (nd != 0), bs6)
  else if tag == 9 then
    let (v, bs2) ← univDecU64 bs1
    some (.lit (.natVal v), bs2)
  else if tag == 10 then
    let (s, bs2) ← univDecString bs1
    some (.lit (.strVal s), bs2)
  else if tag == 11 then
    let (ni, bs2) ← univDecU32 bs1
    let (fidx, bs3) ← univDecU64 bs2
    let (si, bs4) ← univDecU32 bs3
    let nm ← names[ni]?
    let se ← exprs[si]?
    some (.proj nm fidx se, bs4)
  else if tag == 12 then
    let (nl, bs2) ← univDecU32 bs1
    if nl > 4096 then none
    else
      let (ls, bs3) ← univDecLimbsAux nl bs2
      some (.lit (.natVal (univLimbsToNat ls)), bs3)
  else if tag == 13 then
    let (ei, bs2) ← univDecU32 bs1
    let ee ← exprs[ei]?
    some (.mdata [] ee, bs2)
  else none

@[expose] def univDecExprsAux (names : Array LkName) (levels : Array LkLevel) :
    Nat → Array LkExpr → List UInt8 → Option (Array LkExpr × List UInt8)
  | 0, acc, bs => some (acc, bs)
  | k + 1, acc, bs => do
    let (ex, bs1) ← univDecExprOne names levels acc bs
    univDecExprsAux names levels k (acc.push ex) bs1

@[expose] def univDecHints (bs : List UInt8) : Option (LkReducibilityHints × List UInt8) := do
  let (hk, bs1) ← univDecU8 bs
  let (hh, bs2) ← univDecU32 bs1
  if hk == 0 then some (.opaqueHint, bs2)
  else if hk == 1 then some (.abbrevHint, bs2)
  else if hk == 2 then some (.regularHint (BitVec.ofNat 32 hh), bs2)
  else none

/-- Exact C0 clamping in `lk_defn_val_mk`: `(safety <= 2) ? safety : 0`. -/
@[expose] def univDecSafetyClamp : Nat → LkDefSafety
  | 0 => .unsafeDef
  | 1 => .safeDef
  | 2 => .partialDef
  | _ => .unsafeDef

/-- Exact C0 clamping in `lk_quot_val_mk`: `(kind <= 3) ? kind : 0`. -/
@[expose] def univDecQuotKindClamp : Nat → LkQuotKind
  | 0 => .type
  | 1 => .ctor
  | 2 => .lift
  | 3 => .ind
  | _ => .type

@[expose] def univDecCval (names : Array LkName) (exprs : Array LkExpr) (bs : List UInt8) :
    Option (LkConstantVal × List UInt8) := do
  let (ni, bs1) ← univDecU32 bs
  let nm ← names[ni]?
  let (lps, bs2) ← univDecIdxList names bs1
  let (ti, bs3) ← univDecU32 bs2
  let ty ← exprs[ti]?
  some ({ name := nm, levelParams := lps, type := ty }, bs3)

@[expose] def univDecCtorsAux (names : Array LkName) (exprs : Array LkExpr) :
    Nat → List UInt8 → Option (List LkConstructor × List UInt8)
  | 0, bs => some ([], bs)
  | k + 1, bs => do
    let (cni, bs1) ← univDecU32 bs
    let (cti, bs2) ← univDecU32 bs1
    let cnm ← names[cni]?
    let cty ← exprs[cti]?
    let (rest, bs3) ← univDecCtorsAux names exprs k bs2
    some ({ name := cnm, type := cty } :: rest, bs3)

@[expose] def univDecIndType (names : Array LkName) (exprs : Array LkExpr) (bs : List UInt8) :
    Option (LkInductiveType × List UInt8) := do
  let (ni, bs1) ← univDecU32 bs
  let (ti, bs2) ← univDecU32 bs1
  let (nc, bs3) ← univDecU32 bs2
  if nc > 256 then none
  else
    let nm ← names[ni]?
    let ty ← exprs[ti]?
    let (ctors, bs4) ← univDecCtorsAux names exprs nc bs3
    some ({ name := nm, type := ty, ctors := ctors }, bs4)

@[expose] def univDecIndTypesAux (names : Array LkName) (exprs : Array LkExpr) :
    Nat → List UInt8 → Option (List LkInductiveType × List UInt8)
  | 0, bs => some ([], bs)
  | k + 1, bs => do
    let (it, bs1) ← univDecIndType names exprs bs
    let (rest, bs2) ← univDecIndTypesAux names exprs k bs1
    some (it :: rest, bs2)

@[expose] def univDecDeclOne (names : Array LkName) (exprs : Array LkExpr) (bs : List UInt8) :
    Option (LkDecl × List UInt8) := do
  let (tag, bs1) ← univDecU8 bs
  if tag == 4 then some (.quotDecl, bs1)
  else if tag == 0 then
    let (cv, bs2) ← univDecCval names exprs bs1
    let (iu, bs3) ← univDecU8 bs2
    some (.axDecl { toConstantVal := cv, isUnsafe := iu != 0 }, bs3)
  else if tag == 1 then
    let (cv, bs2) ← univDecCval names exprs bs1
    let (vi, bs3) ← univDecU32 bs2
    let val ← exprs[vi]?
    let (hints, bs4) ← univDecHints bs3
    let (saf, bs5) ← univDecU8 bs4
    let dv : LkDefinitionVal :=
      { toConstantVal := cv, value := val, hints := hints
      , safety := univDecSafetyClamp saf, all := [] }
    some (.defnDecl dv, bs5)
  else if tag == 2 then
    let (cv, bs2) ← univDecCval names exprs bs1
    let (vi, bs3) ← univDecU32 bs2
    let val ← exprs[vi]?
    some (.thmDecl { toConstantVal := cv, value := val, all := [] }, bs3)
  else if tag == 6 then
    let (lps, bs2) ← univDecIdxList names bs1
    let (np, bs3) ← univDecU64 bs2
    let (iu, bs4) ← univDecU8 bs3
    let (nt, bs5) ← univDecU32 bs4
    if nt == 0 || nt > 64 then none
    else
      let (tys, bs6) ← univDecIndTypesAux names exprs nt bs5
      some (.inductDecl lps np tys (iu != 0), bs6)
  else none

@[expose] def univDecDeclsAux (names : Array LkName) (exprs : Array LkExpr) :
    Nat → List UInt8 → Option (List LkDecl × List UInt8)
  | 0, bs => some ([], bs)
  | k + 1, bs => do
    let (d, bs1) ← univDecDeclOne names exprs bs
    let (ds, bs2) ← univDecDeclsAux names exprs k bs1
    some (d :: ds, bs2)

/-- Exact pure-Lean `LKSF` binary file parser mirroring `lk_sf_decode_file` byte-for-byte. -/
@[expose] def univDecodeFilePure (bs : List UInt8) : Option (List LkDecl) := do
  if bs.length < 20 then none
  let (magic, bs1) ← univDecU32 bs
  let (nNames, bs2) ← univDecU32 bs1
  let (nLevels, bs3) ← univDecU32 bs2
  let (nExprs, bs4) ← univDecU32 bs3
  let (nDecls, bs5) ← univDecU32 bs4
  if magic != univMagicLksf || nNames > 65536 || nLevels > 65536 ||
      nExprs > 65536 || nDecls > 65536 then none
  let (names, bs6) ← univDecNamesAux nNames #[] bs5
  let (levels, bs7) ← univDecLevelsAux names nLevels #[] bs6
  let (exprs, bs8) ← univDecExprsAux names levels nExprs #[] bs7
  let (decls, bs9) ← univDecDeclsAux names exprs nDecls bs8
  if bs9.isEmpty then some decls else none

@[expose] def univOptTableGet {α : Type} (tbl : Array α) (idx : Nat) : Option (Option α) :=
  if idx == univNoIdx then some none else (tbl[idx]?).map some

structure UnivPinSpec where
  name     : LkName
  expected : LkConstInfo
  pinKind  : Nat
  deriving DecidableEq, Repr

structure UnivModeVBlob where
  rslWpName    : Option LkName
  evalWpName   : Option LkName
  resOkHead    : Option LkExpr
  prodMkHead   : Option LkExpr
  csWithinHead : Option LkExpr
  csHead       : Option LkExpr
  pins         : List UnivPinSpec
  deriving DecidableEq, Repr

@[expose] def univDecPinOne (names : Array LkName) (exprs : Array LkExpr) (bs : List UInt8) :
    Option (UnivPinSpec × List UInt8) := do
  let (pk, bs1) ← univDecU8 bs
  let (ni, bs2) ← univDecU32 bs1
  let nm ← names[ni]?
  let (lps, bs3) ← univDecIdxList names bs2
  let (ti, bs4) ← univDecU32 bs3
  let ty ← exprs[ti]?
  let cv : LkConstantVal := { name := nm, levelParams := lps, type := ty }
  if pk == 0 then
    let (vi, bs5) ← univDecU32 bs4
    let val ← exprs[vi]?
    some ({ name := nm, expected := .thmInfo ⟨cv, val, []⟩, pinKind := pk }, bs5)
  else if pk == 1 then
    let (vi, bs5) ← univDecU32 bs4
    let val ← exprs[vi]?
    let (hints, bs6) ← univDecHints bs5
    let (saf, bs7) ← univDecU8 bs6
    let dv : LkDefinitionVal := ⟨cv, val, hints, univDecSafetyClamp saf, []⟩
    some ({ name := nm, expected := .defnInfo dv, pinKind := pk }, bs7)
  else if pk == 2 then
    let (np, bs5) ← univDecU64 bs4
    let (nidx, bs6) ← univDecU64 bs5
    let (all, bs7) ← univDecIdxList names bs6
    let (cts, bs8) ← univDecIdxList names bs7
    let (nn, bs9) ← univDecU64 bs8
    let (fl, bs10) ← univDecU8 bs9
    let iv : LkInductiveVal :=
      { toConstantVal := cv, numParams := np, numIndices := nidx, all := all, ctors := cts
      , numNested := nn
      , isRec := (fl &&& 1) != 0, isUnsafe := (fl &&& 2) != 0
      , isImpredicative := (fl &&& 4) != 0, isK := (fl &&& 8) != 0
      , hasProjections := (fl &&& 16) != 0, hasEta := (fl &&& 32) != 0
      , hasLargeElim := (fl &&& 64) != 0, isReflexive := false }
    some ({ name := nm, expected := .inductInfo iv, pinKind := pk }, bs10)
  else if pk == 3 then
    let (indI, bs5) ← univDecU32 bs4
    let (cidx, bs6) ← univDecU64 bs5
    let (np, bs7) ← univDecU64 bs6
    let (nf, bs8) ← univDecU64 bs7
    let (iu, bs9) ← univDecU8 bs8
    let indNm ← names[indI]?
    let cv' : LkConstructorVal := ⟨cv, indNm, cidx, np, nf, iu != 0⟩
    some ({ name := nm, expected := .ctorInfo cv', pinKind := pk }, bs9)
  else if pk == 5 then
    let (qk, bs5) ← univDecU8 bs4
    some ({ name := nm, expected := .quotInfo ⟨cv, univDecQuotKindClamp qk⟩, pinKind := pk }, bs5)
  else none

@[expose] def univDecPinsAux (names : Array LkName) (exprs : Array LkExpr) :
    Nat → List UInt8 → Option (List UnivPinSpec × List UInt8)
  | 0, bs => some ([], bs)
  | k + 1, bs => do
    let (p, bs1) ← univDecPinOne names exprs bs
    let (ps, bs2) ← univDecPinsAux names exprs k bs1
    some (p :: ps, bs2)

@[expose] def univDecModeVSpec (names : Array LkName) (exprs : Array LkExpr)
    (numPins : Nat) (bs : List UInt8) : Option (UnivModeVBlob × List UInt8) := do
  if numPins == 0 || numPins > 256 then none
  let (rslI, bs1) ← univDecU32 bs
  let (evI, bs2) ← univDecU32 bs1
  let (roI, bs3) ← univDecU32 bs2
  let (pmI, bs4) ← univDecU32 bs3
  let (cwI, bs5) ← univDecU32 bs4
  let (csI, bs6) ← univDecU32 bs5
  let rsl ← univOptTableGet names rslI
  let ev ← univOptTableGet names evI
  let ro ← univOptTableGet exprs roI
  let pm ← univOptTableGet exprs pmI
  let cw ← univOptTableGet exprs cwI
  let cs ← univOptTableGet exprs csI
  let (pins, bs7) ← univDecPinsAux names exprs numPins bs6
  some ({ rslWpName := rsl, evalWpName := ev, resOkHead := ro, prodMkHead := pm
        , csWithinHead := cw, csHead := cs, pins := pins }, bs7)

@[expose] def univDecodeModeVBlobPure (bs : List UInt8) : Option UnivModeVBlob := do
  let (totalLen, _bs1) ← univDecU64 bs
  if totalLen < 32 || totalLen > 16777216 || bs.length < totalLen then none
  let body := (bs.take totalLen).drop 8
  let (magic, bs2) ← univDecU32 body
  let (nNames, bs3) ← univDecU32 bs2
  let (nLevels, bs4) ← univDecU32 bs3
  let (nExprs, bs5) ← univDecU32 bs4
  let (nPins, bs6) ← univDecU32 bs5
  let (reserved, bs7) ← univDecU32 bs6
  if magic != univMagicLkmv || reserved != 0 || nNames > 65536 || nLevels > 65536 ||
      nExprs > 65536 || nPins == 0 || nPins > 256 then none
  let (names, bs8) ← univDecNamesAux nNames #[] bs7
  let (levels, bs9) ← univDecLevelsAux names nLevels #[] bs8
  let (exprs, bs10) ← univDecExprsAux names levels nExprs #[] bs9
  let (mv, bs11) ← univDecModeVSpec names exprs nPins bs10
  if bs11.isEmpty then some mv else none

/-! ## 2. Pure Byte-Drop & LE-Assembly Lemmas -/

theorem univDecU8_of_drop {bs : List UInt8} {pos : Nat} (hlt : pos < bs.length) :
    univDecU8 (bs.drop pos) =
      some (((bs[pos]'hlt).toBitVec.setWidth 32).toNat, bs.drop (pos + 1)) := by
  rw [List.drop_eq_getElem_cons hlt]; dsimp only [univDecU8]
  refine congrArg (fun n => some (n, bs.drop (pos + 1))) ?_
  rw [BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (Nat.lt_trans (bs[pos]'hlt).toBitVec.isLt (by decide))]
  rfl

private theorem nat_or_two_mul (a b : Nat) : (a ||| (2 * b)) = a % 2 + 2 * ((a / 2) ||| b) := by
  apply Nat.eq_of_testBit_eq; intro i
  cases i with
  | zero => simp [Nat.testBit_zero]
  | succ j =>
    have h1 : (a % 2 + 2 * ((a / 2) ||| b)).testBit (j + 1) =
        (((a % 2 + 2 * ((a / 2) ||| b)) / 2)).testBit j := Nat.testBit_succ _ j
    have h2 : (a % 2 + 2 * ((a / 2) ||| b)) / 2 = (a / 2) ||| b := by omega
    rw [Nat.testBit_or, Nat.testBit_succ, Nat.testBit_succ, Nat.mul_div_right _ (by decide),
      h1, h2, Nat.testBit_or]

private theorem nat_or_mul_pow2 : ∀ (k a b : Nat), a < 2 ^ k → (a ||| (b * 2 ^ k)) = a + b * 2 ^ k
  | 0, a, b, ha => by have ha0 : a = 0 := by omega
                      subst ha0; simp
  | k + 1, a, b, ha => by
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
    have hdiv : a / 2 < 2 ^ k := by rw [hpow] at ha; omega
    have ih := nat_or_mul_pow2 k (a / 2) b hdiv
    rw [hpow, show b * (2 * 2 ^ k) = 2 * (b * 2 ^ k) by rw [Nat.mul_left_comm], nat_or_two_mul, ih]
    omega

private theorem bv32_le4_toNat (b0 b1 b2 b3 : UInt8) :
    (b0.toBitVec.setWidth 32 ||| (b1.toBitVec.setWidth 32 <<< 8#32) |||
     (b2.toBitVec.setWidth 32 <<< 16#32) ||| (b3.toBitVec.setWidth 32 <<< 24#32)).toNat =
    b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat)) := by
  have hsh : ∀ (b : UInt8) (k : Nat), k ≤ 24 →
      (b.toBitVec.setWidth 32 <<< BitVec.ofNat 32 k).toNat = b.toNat * 2 ^ k := by
    intro b k hk
    have hb : b.toNat < 256 := b.toBitVec.isLt
    have hpow : 2 ^ k ≤ 2 ^ 24 := Nat.pow_le_pow_right (by decide) hk
    rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : k < 2 ^ 32), BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (by omega : b.toBitVec.toNat < 2 ^ 32), Nat.shiftLeft_eq]
    change (b.toNat * 2 ^ k) % 2 ^ 32 = b.toNat * 2 ^ k
    exact Nat.mod_eq_of_lt (by have := Nat.mul_lt_mul_of_pos_right hb (Nat.two_pow_pos k); omega)
  have h0 : b0.toNat < 256 := b0.toBitVec.isLt
  have h1 : b1.toNat < 256 := b1.toBitVec.isLt
  have h2 : b2.toNat < 256 := b2.toBitVec.isLt
  have h3 : b3.toNat < 256 := b3.toBitVec.isLt
  have hv0 : (b0.toBitVec.setWidth 32).toNat = b0.toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]; rfl
  simp only [BitVec.toNat_or]
  rw [hv0, hsh b1 8 (by decide), hsh b2 16 (by decide), hsh b3 24 (by decide)]
  rw [nat_or_mul_pow2 8 _ _ (by omega), nat_or_mul_pow2 16 _ _ (by omega),
    nat_or_mul_pow2 24 _ _ (by omega)]
  omega

theorem univDecU32_of_drop {bs : List UInt8} {pos : Nat} (hb : pos + 4 ≤ bs.length) :
    univDecU32 (bs.drop pos) =
      some (((bs[pos]'(by omega)).toBitVec.setWidth 32 |||
             ((bs[pos + 1]'(by omega)).toBitVec.setWidth 32 <<< 8#32) |||
             ((bs[pos + 2]'(by omega)).toBitVec.setWidth 32 <<< 16#32) |||
             ((bs[pos + 3]'(by omega)).toBitVec.setWidth 32 <<< 24#32)).toNat,
            bs.drop (pos + 4)) := by
  rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega),
    List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega)]
  dsimp only [univDecU32]
  rw [bv32_le4_toNat]

private theorem bv64_le8_toNat (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    (b0.toBitVec.setWidth 64 ||| (b1.toBitVec.setWidth 64 <<< 8#64) |||
     (b2.toBitVec.setWidth 64 <<< 16#64) ||| (b3.toBitVec.setWidth 64 <<< 24#64) |||
     (b4.toBitVec.setWidth 64 <<< 32#64) ||| (b5.toBitVec.setWidth 64 <<< 40#64) |||
     (b6.toBitVec.setWidth 64 <<< 48#64) ||| (b7.toBitVec.setWidth 64 <<< 56#64)).toNat =
    (b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat))) +
    4294967296 * (b4.toNat + 256 * (b5.toNat + 256 * (b6.toNat + 256 * b7.toNat))) := by
  have hsh : ∀ (b : UInt8) (k : Nat), k ≤ 56 →
      (b.toBitVec.setWidth 64 <<< BitVec.ofNat 64 k).toNat = b.toNat * 2 ^ k := by
    intro b k hk
    have hb : b.toNat < 256 := b.toBitVec.isLt
    have hpow : 2 ^ k ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) hk
    rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (by omega : b.toBitVec.toNat < 2 ^ 64), Nat.shiftLeft_eq]
    change (b.toNat * 2 ^ k) % 2 ^ 64 = b.toNat * 2 ^ k
    exact Nat.mod_eq_of_lt (by have := Nat.mul_lt_mul_of_pos_right hb (Nat.two_pow_pos k); omega)
  have h0 : b0.toNat < 256 := b0.toBitVec.isLt
  have h1 : b1.toNat < 256 := b1.toBitVec.isLt
  have h2 : b2.toNat < 256 := b2.toBitVec.isLt
  have h3 : b3.toNat < 256 := b3.toBitVec.isLt
  have h4 : b4.toNat < 256 := b4.toBitVec.isLt
  have h5 : b5.toNat < 256 := b5.toBitVec.isLt
  have h6 : b6.toNat < 256 := b6.toBitVec.isLt
  have h7 : b7.toNat < 256 := b7.toBitVec.isLt
  have hv0 : (b0.toBitVec.setWidth 64).toNat = b0.toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]; rfl
  simp only [BitVec.toNat_or]
  rw [hv0, hsh b1 8 (by decide), hsh b2 16 (by decide), hsh b3 24 (by decide),
    hsh b4 32 (by decide), hsh b5 40 (by decide), hsh b6 48 (by decide), hsh b7 56 (by decide)]
  rw [nat_or_mul_pow2 8 _ _ (by omega), nat_or_mul_pow2 16 _ _ (by omega),
    nat_or_mul_pow2 24 _ _ (by omega), nat_or_mul_pow2 32 _ _ (by omega),
    nat_or_mul_pow2 40 _ _ (by omega), nat_or_mul_pow2 48 _ _ (by omega),
    nat_or_mul_pow2 56 _ _ (by omega)]
  omega

theorem univDecU64_of_drop {bs : List UInt8} {pos : Nat} (hb : pos + 8 ≤ bs.length) :
    univDecU64 (bs.drop pos) =
      some (((bs[pos]'(by omega)).toBitVec.setWidth 64 |||
             ((bs[pos + 1]'(by omega)).toBitVec.setWidth 64 <<< 8#64) |||
             ((bs[pos + 2]'(by omega)).toBitVec.setWidth 64 <<< 16#64) |||
             ((bs[pos + 3]'(by omega)).toBitVec.setWidth 64 <<< 24#64) |||
             ((bs[pos + 4]'(by omega)).toBitVec.setWidth 64 <<< 32#64) |||
             ((bs[pos + 5]'(by omega)).toBitVec.setWidth 64 <<< 40#64) |||
             ((bs[pos + 6]'(by omega)).toBitVec.setWidth 64 <<< 48#64) |||
             ((bs[pos + 7]'(by omega)).toBitVec.setWidth 64 <<< 56#64)).toNat,
            bs.drop (pos + 8)) := by
  rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega),
    List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega),
    List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega),
    List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega)]
  dsimp only [univDecU64]
  rw [bv64_le8_toNat]

theorem univDecBytesExact_of_drop :
    ∀ (n : Nat) (bs : List UInt8) (pos : Nat), pos + n ≤ bs.length →
      univDecBytesExact n (bs.drop pos) = some ((bs.drop pos).take n, bs.drop (pos + n))
  | 0, bs, pos, _ => by simp [univDecBytesExact]
  | n + 1, bs, pos, hb => by
    rw [List.drop_eq_getElem_cons (by omega), List.take_succ_cons]
    dsimp only [univDecBytesExact]
    rw [univDecBytesExact_of_drop n bs (pos + 1) (by omega), Option.map_some]
    simp [Nat.add_assoc, Nat.add_comm 1 n]

theorem univDecIdxListAux_step_back {α : Type} {tbl : Array α} {bs : List UInt8}
    {base cnt k idx : Nat} {x : α} {tl : List α}
    (hk : k < cnt)
    (hu : univDecU32 (bs.drop (base + k * 4)) = some (idx, bs.drop (base + (k + 1) * 4)))
    (hx : tbl[idx]? = some x)
    (htl : univDecIdxListAux tbl (cnt - (k + 1)) (bs.drop (base + (k + 1) * 4)) =
      some (tl, bs.drop (base + cnt * 4))) :
    univDecIdxListAux tbl (cnt - k) (bs.drop (base + k * 4)) =
      some (x :: tl, bs.drop (base + cnt * 4)) := by
  have heq : cnt - k = (cnt - (k + 1)) + 1 := by omega
  rw [heq]; dsimp only [univDecIdxListAux, bind, Option.bind]
  rw [hu]; dsimp only; rw [hx]; dsimp only; rw [htl]

/-! ## 3. Ownership Multiset (`Bag`), `LkDecVal`, `DecodeModel`, & `DecodeBaseSpecs` -/

/-- Root-handle multiplicity bag over Lean object pointers/scalars. -/
abbrev Bag := BitVec 64 → Nat

@[expose] def bagEmpty : Bag := fun _ => 0

@[expose] def bagSingle (p : BitVec 64) : Bag := fun q => if q = p then 1 else 0

@[expose] def bagAdd (a b : Bag) : Bag := fun q => a q + b q

/-- Root bag of all non-zero (`≠ 0#64`) entries in a `u64` object-pointer list. -/
@[expose] def bagOfNzList : List (BitVec 64) → Bag
  | [] => bagEmpty
  | p :: ps => if p = 0#64 then bagOfNzList ps else bagAdd (bagSingle p) (bagOfNzList ps)

theorem bagAdd_comm (a b : Bag) : bagAdd a b = bagAdd b a := by
  funext q; exact Nat.add_comm (a q) (b q)

theorem bagAdd_assoc (a b c : Bag) : bagAdd (bagAdd a b) c = bagAdd a (bagAdd b c) := by
  funext q; exact Nat.add_assoc (a q) (b q) (c q)

theorem bagAdd_empty_left (a : Bag) : bagAdd bagEmpty a = a := by
  funext q; exact Nat.zero_add (a q)

theorem bagAdd_empty_right (a : Bag) : bagAdd a bagEmpty = a := by
  funext q; exact Nat.add_zero (a q)

theorem bagSingle_pos (p : BitVec 64) : 0 < bagSingle p p := by
  simp [bagSingle]

theorem bagAdd_pos_left {a b : Bag} {p : BitVec 64} (h : 0 < a p) : 0 < bagAdd a b p := by
  dsimp only [bagAdd]; omega

theorem bagAdd_pos_right {a b : Bag} {p : BitVec 64} (h : 0 < b p) : 0 < bagAdd a b p := by
  dsimp only [bagAdd]; omega

theorem bagOfNzList_replicate_zero : ∀ n : Nat, bagOfNzList (List.replicate n 0#64) = bagEmpty
  | 0 => rfl
  | n + 1 => by simp [List.replicate_succ, bagOfNzList, bagOfNzList_replicate_zero n]

theorem bagOfNzList_pos_of_getElem :
    ∀ {xs : List (BitVec 64)} {i : Nat} (hi : i < xs.length),
      xs[i] ≠ 0#64 → 0 < bagOfNzList xs xs[i]
  | [], _, hi, _ => by cases hi
  | p :: ps, 0, _, hne => by
    dsimp only [List.getElem_cons_zero] at hne ⊢
    dsimp only [bagOfNzList]; rw [ite_eq_right hne]
    exact bagAdd_pos_left (bagSingle_pos p)
  | p :: ps, i + 1, hi, hne => by
    dsimp only [List.getElem_cons_succ] at hne ⊢
    dsimp only [bagOfNzList]
    have ih := bagOfNzList_pos_of_getElem (xs := ps) (i := i) (by simp at hi; omega) hne
    by_cases hp : p = 0#64
    · rw [ite_eq_left hp]; exact ih
    · rw [ite_eq_right hp]; exact bagAdd_pos_right ih

theorem bagOfNzList_set_zero :
    ∀ {xs : List (BitVec 64)} {i : Nat} {v : BitVec 64} (hi : i < xs.length),
      xs[i] = 0#64 → v ≠ 0#64 →
      bagOfNzList (xs.set i v) = bagAdd (bagSingle v) (bagOfNzList xs)
  | [], _, _, hi, _, _ => by cases hi
  | p :: ps, 0, v, _, hz, hv => by
    dsimp only [List.getElem_cons_zero] at hz; subst hz
    simp only [List.set_cons_zero, bagOfNzList, ite_true, ite_eq_right hv]
  | p :: ps, i + 1, v, hi, hz, hv => by
    dsimp only [List.getElem_cons_succ] at hz
    have ih := bagOfNzList_set_zero (xs := ps) (i := i) (v := v) (by simp at hi; omega) hz hv
    simp only [List.set_cons_succ, bagOfNzList]
    by_cases hp : p = 0#64
    · rw [ite_eq_left hp, ite_eq_left hp, ih]
    · rw [ite_eq_right hp, ite_eq_right hp, ih]
      funext q; simp only [bagAdd]; omega

theorem bagOfNzList_clear_nz :
    ∀ {xs : List (BitVec 64)} {i : Nat} (hi : i < xs.length),
      xs[i] ≠ 0#64 →
      bagOfNzList xs = bagAdd (bagSingle xs[i]) (bagOfNzList (xs.set i 0#64))
  | [], _, hi, _ => by cases hi
  | p :: ps, 0, _, hne => by
    dsimp only [List.getElem_cons_zero] at hne ⊢
    simp only [List.set_cons_zero, bagOfNzList, ite_true, ite_eq_right hne]
  | p :: ps, i + 1, hi, hne => by
    dsimp only [List.getElem_cons_succ] at hne ⊢
    have ih := bagOfNzList_clear_nz (xs := ps) (i := i) (by simp at hi; omega) hne
    simp only [List.set_cons_succ, bagOfNzList]
    by_cases hp : p = 0#64
    · rw [ite_eq_left hp, ite_eq_left hp]; exact ih
    · rw [ite_eq_right hp, ite_eq_right hp, ih]
      funext q; simp only [bagAdd]; omega

/-- Unified semantic value universe for every Lean object allocated/decoded in `Decode.lean`. -/
inductive LkDecVal where
  | str (bs : List UInt8)
  | nat (n : Nat)
  | name (nm : LkName)
  | level (lv : LkLevel)
  | lit (l : LkLiteral)
  | expr (e : LkExpr)
  | hints (h : LkReducibilityHints)
  | cval (cv : LkConstantVal)
  | axVal (v : LkAxiomVal)
  | defnVal (v : LkDefinitionVal)
  | thmVal (v : LkTheoremVal)
  | ctorDecl (c : LkConstructor)
  | indType (it : LkInductiveType)
  | decl (d : LkDecl)
  | nameList (ns : List LkName)
  | levelList (ls : List LkLevel)
  | ctorList (cs : List LkConstructor)
  | indTypeList (its : List LkInductiveType)
  | mdataNil
  | quotVal (v : LkQuotVal)
  | inductValPartial (cv : LkConstantVal) (np nidx : Nat) (all ctors : List LkName)
  | inductVal (v : LkInductiveVal)
  | ctorValPartial (cv : LkConstantVal) (ind : LkName) (cidx np nf : Nat)
  | ctorVal (v : LkConstructorVal)
  | cinfo (ci : LkConstInfo)

/-- Pure tagged scalar values (`1#64`, `3#64`, `9#64`) needing zero heap allocation. -/
inductive LkDecScalarVal : BitVec 64 → LkDecVal → Prop where
  | natZero : LkDecScalarVal 1#64 (.nat 0)
  | nameAnon : LkDecScalarVal 1#64 (.name .anonymous)
  | levelZero : LkDecScalarVal 1#64 (.level .zero)
  | nameListNil : LkDecScalarVal 1#64 (.nameList [])
  | levelListNil : LkDecScalarVal 1#64 (.levelList [])
  | ctorListNil : LkDecScalarVal 1#64 (.ctorList [])
  | indTypeListNil : LkDecScalarVal 1#64 (.indTypeList [])
  | mdataNil : LkDecScalarVal 1#64 .mdataNil
  | rhOpaque : LkDecScalarVal 1#64 (.hints .opaqueHint)
  | rhAbbrev : LkDecScalarVal 3#64 (.hints .abbrevHint)
  | declQuot : LkDecScalarVal 9#64 (.decl .quotDecl)

/-- Polymorphic `lk_list_cons` step relation over all 4 decoded list kinds. -/
inductive LkDecListConsStep : LkDecVal → LkDecVal → LkDecVal → Prop where
  | name (nm : LkName) (ns : List LkName) :
      LkDecListConsStep (.name nm) (.nameList ns) (.nameList (nm :: ns))
  | level (lv : LkLevel) (ls : List LkLevel) :
      LkDecListConsStep (.level lv) (.levelList ls) (.levelList (lv :: ls))
  | ctor (c : LkConstructor) (cs : List LkConstructor) :
      LkDecListConsStep (.ctorDecl c) (.ctorList cs) (.ctorList (c :: cs))
  | indType (it : LkInductiveType) (its : List LkInductiveType) :
      LkDecListConsStep (.indType it) (.indTypeList its) (.indTypeList (it :: its))

/-- Abstract heap & denotation model parameterized by `SF-0b`'s concrete `LkConcreteHeapDen`. -/
structure DecodeModel where
  St : Type
  RawTok : Type
  inv : BitVec 64 → St → Bag → Mem 64 → Prop
  rawLive : St → BitVec 64 → Nat → RawTok → Prop
  rawSlack : BitVec 64 → Nat → RawTok → Mem 64 → Prop
  den : St → BitVec 64 → LkDecVal → Prop
  den_ne_zero : ∀ st p v, den st p v → p ≠ 0#64
  den_bvar_lt : ∀ st p n, den st p (.expr (.bvar n)) → n < lkExprMaxBvr
  den_level_depth : ∀ st p u, den st p (.level u) → u.DepthBounded
  scalar_intro : ∀ rt st roots p v R m,
    LkDecScalarVal p v → (inv rt st roots ⋆ R) m →
    ∃ st',
      ((∀ q w, 0 < roots q → den st q w → den st' q w) ∧
       (∀ ptr sz tok, rawLive st ptr sz tok → rawLive st' ptr sz tok)) ∧
      den st' p v ∧ (inv rt st' (bagAdd (bagSingle p) roots) ⋆ R) m

@[expose] def DecodeModel.PreservesRoots (M : DecodeModel) (st st' : M.St) (roots : Bag) : Prop :=
  (∀ q v, 0 < roots q → M.den st q v → M.den st' q v) ∧
  (∀ ptr sz tok, M.rawLive st ptr sz tok → M.rawLive st' ptr sz tok)

@[expose] def DecodeModel.PreservesRootsExcept (M : DecodeModel) (st st' : M.St)
    (roots : Bag) (freed : BitVec 64) : Prop :=
  (∀ q v, 0 < roots q → M.den st q v → M.den st' q v) ∧
  (∀ ptr sz tok, ptr ≠ freed → M.rawLive st ptr sz tok → M.rawLive st' ptr sz tok)

theorem DecodeModel.PreservesRoots.refl {M : DecodeModel} (st : M.St) (roots : Bag) :
    M.PreservesRoots st st roots :=
  ⟨fun _ _ _ h => h, fun _ _ _ h => h⟩

theorem DecodeModel.PreservesRoots.trans {M : DecodeModel} {st1 st2 st3 : M.St} {roots : Bag}
    (h12 : M.PreservesRoots st1 st2 roots) (h23 : M.PreservesRoots st2 st3 roots) :
    M.PreservesRoots st1 st3 roots :=
  ⟨fun q v hq hd => h23.1 q v hq (h12.1 q v hq hd), fun p sz t hl => h23.2 p sz t (h12.2 p sz t hl)⟩

theorem DecodeModel.PreservesRoots.mono {M : DecodeModel} {st st' : M.St} {r1 r2 : Bag}
    (h : M.PreservesRoots st st' r2) (hsub : ∀ q, 0 < r1 q → 0 < r2 q) :
    M.PreservesRoots st st' r1 :=
  ⟨fun q v hq hd => h.1 q v (hsub q hq) hd, h.2⟩

theorem DecodeModel.PreservesRoots.of_add_left {M : DecodeModel} {st st' : M.St} {a b : Bag}
    (h : M.PreservesRoots st st' (bagAdd a b)) : M.PreservesRoots st st' a :=
  h.mono fun _ hq => bagAdd_pos_left hq

theorem DecodeModel.PreservesRoots.of_add_right {M : DecodeModel} {st st' : M.St} {a b : Bag}
    (h : M.PreservesRoots st st' (bagAdd a b)) : M.PreservesRoots st st' b :=
  h.mono fun _ hq => bagAdd_pos_right hq

theorem DecodeModel.PreservesRootsExcept.mono {M : DecodeModel} {st st' : M.St} {r1 r2 : Bag}
    {freed : BitVec 64} (h : M.PreservesRootsExcept st st' r2 freed)
    (hsub : ∀ q, 0 < r1 q → 0 < r2 q) : M.PreservesRootsExcept st st' r1 freed :=
  ⟨fun q v hq hd => h.1 q v (hsub q hq) hd, h.2⟩

/-- Convenient semantic denotation abbreviations. -/
abbrev DecodeModel.denStr (M : DecodeModel) (st : M.St) (p : BitVec 64) (bs : List UInt8) : Prop :=
  M.den st p (.str bs)
abbrev DecodeModel.denNat (M : DecodeModel) (st : M.St) (p : BitVec 64) (n : Nat) : Prop :=
  M.den st p (.nat n)
abbrev DecodeModel.denName (M : DecodeModel) (st : M.St) (p : BitVec 64) (nm : LkName) : Prop :=
  M.den st p (.name nm)
abbrev DecodeModel.denLevel (M : DecodeModel) (st : M.St) (p : BitVec 64) (lv : LkLevel) : Prop :=
  M.den st p (.level lv)
abbrev DecodeModel.denExpr (M : DecodeModel) (st : M.St) (p : BitVec 64) (e : LkExpr) : Prop :=
  M.den st p (.expr e)
abbrev DecodeModel.denDecl (M : DecodeModel) (st : M.St) (p : BitVec 64) (d : LkDecl) : Prop :=
  M.den st p (.decl d)
abbrev DecodeModel.denCinfo (M : DecodeModel) (st : M.St) (p : BitVec 64) (ci : LkConstInfo) :
    Prop := M.den st p (.cinfo ci)

/-- Partially or completely populated bottom-up table invariant:
`vals.size ≤ ptrs.length`, slots `0..vals.size-1` denote `vals`, slots `vals.size..` are `0#64`. -/
@[expose] def TableDen {α : Type} (M : DecodeModel) (st : M.St)
    (ptrs : List (BitVec 64)) (vals : Array α) (toVal : α → LkDecVal) : Prop :=
  vals.size ≤ ptrs.length ∧
  (∀ (i : Nat) (hi : i < vals.size) (hp : i < ptrs.length),
    M.den st (ptrs[i]'hp) (toVal (vals[i]'hi))) ∧
  (∀ (i : Nat) (hi : i < ptrs.length), vals.size ≤ i → ptrs[i] = 0#64)

theorem TableDen.init {α : Type} (M : DecodeModel) (st : M.St) (n : Nat) (toVal : α → LkDecVal) :
    TableDen M st (List.replicate n 0#64) #[] toVal := by
  refine ⟨by simp, fun i hi _ => by simp at hi, fun i hi _ => ?_⟩
  simp

theorem TableDen.preserve {α : Type} {M : DecodeModel} {st st' : M.St}
    {ptrs : List (BitVec 64)} {vals : Array α} {toVal : α → LkDecVal} {roots : Bag}
    (ht : TableDen M st ptrs vals toVal)
    (hsub : ∀ q, 0 < bagOfNzList ptrs q → 0 < roots q)
    (hp : ∀ q v, 0 < roots q → M.den st q v → M.den st' q v) :
    TableDen M st' ptrs vals toVal := by
  refine ⟨ht.1, fun i hi hp' => ?_, ht.2.2⟩
  have hden := ht.2.1 i hi hp'
  have hne := M.den_ne_zero st _ _ hden
  have hpos := bagOfNzList_pos_of_getElem hp' hne
  exact hp _ _ (hsub _ hpos) hden

theorem TableDen.push {α : Type} {M : DecodeModel} {st : M.St}
    {ptrs : List (BitVec 64)} {vals : Array α} {toVal : α → LkDecVal}
    {p : BitVec 64} {v : α}
    (ht : TableDen M st ptrs vals toVal) (hlt : vals.size < ptrs.length)
    (hp : M.den st p (toVal v)) :
    TableDen M st (ptrs.set vals.size p) (vals.push v) toVal := by
  refine ⟨by simp; omega, fun i hi hp' => ?_, fun i hi hge => ?_⟩
  · simp only [Array.size_push] at hi
    by_cases heq : i = vals.size
    · subst heq; simp [Array.getElem_push_eq, hp]
    · have hlt' : i < vals.size := by omega
      simp [List.getElem_set_ne (by omega : vals.size ≠ i), Array.getElem_push_lt hlt',
        ht.2.1 i hlt' (by omega)]
  · simp only [List.length_set] at hi
    simp only [Array.size_push] at hge
    simp [List.getElem_set_ne (by omega : vals.size ≠ i), ht.2.2 i hi (by omega)]

/-- Optional raw `u64` array ownership: `ptr = 0#64` iff `xs = []`, else `array64 ⋆ rawSlack`. -/
@[expose] def optRawArray64 (M : DecodeModel) (st : M.St) (ptr : BitVec 64)
    (xs : List (BitVec 64)) (tok : Option M.RawTok) : Mem 64 → Prop :=
  if xs.length = 0 then fun m => ptr = 0#64 ∧ emp m
  else match tok with
    | some t => fun m => ptr ≠ 0#64 ∧ M.rawLive st ptr (xs.length * 8) t ∧
        (array64 ptr xs ⋆ M.rawSlack ptr (xs.length * 8) t) m
    | none => fun _ => False

theorem optRawArray64_preserve {M : DecodeModel} {st st' : M.St} {ptr : BitVec 64}
    {xs : List (BitVec 64)} {tok : Option M.RawTok} {R : Mem 64 → Prop} {m : Mem 64}
    (hraw : ∀ t, M.rawLive st ptr (xs.length * 8) t → M.rawLive st' ptr (xs.length * 8) t)
    (hm : (optRawArray64 M st ptr xs tok ⋆ R) m) :
    (optRawArray64 M st' ptr xs tok ⋆ R) m := by
  refine sep_mono (fun m1 h1 => ?_) hm
  unfold optRawArray64 at h1 ⊢
  by_cases h0 : xs.length = 0
  · rw [ite_eq_left h0] at h1 ⊢; exact h1
  · rw [ite_eq_right h0] at h1 ⊢
    cases tok with
    | none => exact h1
    | some t => exact ⟨h1.1, hraw t h1.2.1, h1.2.2⟩

/-! ### Abstract Callee Spec Combinators (`DecodeBaseSpecs` & `DecodeModeVSpecs`) -/

@[expose] def mheapMallocObjSpec (M : DecodeModel) : Spec [i64, i64] [i64] :=
  fun (rt, sz, ()) m Q _ =>
    0 < sz.toNat ∧
    ∃ (st : M.St) (roots : Bag) (R : Mem 64 → Prop),
      (M.inv rt st roots ⋆ R) m ∧
      (∀ (st' : M.St) (m' : Mem 64),
        M.PreservesRoots st st' roots → (M.inv rt st' roots ⋆ R) m' → Q (0#64, ()) m') ∧
      (∀ (p : BitVec 64) (st' : M.St) (tok : M.RawTok) (m' : Mem 64),
        p ≠ 0#64 → M.PreservesRoots st st' roots →
        M.rawLive st' p sz.toNat tok →
        (∀ q szq tokq, M.rawLive st q szq tokq → q ≠ p) →
        (M.inv rt st' roots ⋆ region p sz.toNat ⋆ M.rawSlack p sz.toNat tok ⋆ R) m' →
        Q (p, ()) m')

@[expose] def mheapFreeObjSpec (M : DecodeModel) : Spec [i64, i64] [] :=
  fun (rt, p, ()) m Q _ =>
    ∃ (st : M.St) (roots : Bag) (sz : Nat) (tok : M.RawTok) (R : Mem 64 → Prop),
      M.rawLive st p sz tok ∧
      (M.inv rt st roots ⋆ region p sz ⋆ M.rawSlack p sz tok ⋆ R) m ∧
      ∀ (st' : M.St) (m' : Mem 64),
        M.PreservesRootsExcept st st' roots p → (M.inv rt st' roots ⋆ R) m' → Q () m'

@[expose] def lkIncObjSpec (M : DecodeModel) : Spec [i64] [] :=
  fun (o, ()) m Q _ =>
    ∃ (rt : BitVec 64) (st : M.St) (roots : Bag) (R : Mem 64 → Prop),
      0 < roots o ∧ (M.inv rt st roots ⋆ R) m ∧
      ∀ (st' : M.St) (m' : Mem 64),
        M.PreservesRoots st st' roots →
        (M.inv rt st' (bagAdd (bagSingle o) roots) ⋆ R) m' → Q () m'

@[expose] def lkDecObjSpec (M : DecodeModel) : Spec [i64, i64] [i32] :=
  fun (rt, o, ()) m Q _ =>
    ∃ (st : M.St) (rest : Bag) (R : Mem 64 → Prop),
      (M.inv rt st (bagAdd (bagSingle o) rest) ⋆ R) m ∧
      ∀ (rc : BitVec 32) (st' : M.St) (extra : Bag) (m' : Mem 64),
        M.PreservesRoots st st' rest →
        (M.inv rt st' (bagAdd extra rest) ⋆ R) m' → Q (rc, ()) m'

/-- Pure UTF-8 non-continuation byte count (definitionally equal to `FullWpDecode2.sfUtf8Len`). -/
@[expose] def univUtf8Len : List UInt8 → Nat
  | [] => 0
  | b :: bs =>
    (if (b.toBitVec.setWidth 32 &&& 0xC0#32) ≠ 0x80#32 then 1 else 0) + univUtf8Len bs

@[expose] def lkAllocStringObjSpec (M : DecodeModel) : Spec [i64, i64, i64, i64] [i64] :=
  fun (rt, sz, cap, utf8Len, ()) m Q _ =>
    ∃ (strBs : List UInt8) (st : M.St) (roots : Bag) (R : Mem 64 → Prop),
      sz = BitVec.ofNat 64 (strBs.length + 1) ∧ cap = BitVec.ofNat 64 (strBs.length + 1) ∧
      utf8Len = BitVec.ofNat 64 (univUtf8Len strBs) ∧ strBs.length ≤ 65536 ∧
      (M.inv rt st roots ⋆ R) m ∧
      (∀ (st' : M.St) (extra : Bag) (m' : Mem 64),
        M.PreservesRoots st st' roots →
        (M.inv rt st' (bagAdd extra roots) ⋆ R) m' → Q (0#64, ()) m') ∧
      (∀ (s : BitVec 64) (P : Mem 64 → Prop) (m' : Mem 64),
        s ≠ 0#64 → (region (s + 32#64) (strBs.length + 1) ⋆ P ⋆ R) m' →
        (∀ (R2 : Mem 64 → Prop) (m'' : Mem 64),
          (bytes (s + 32#64) (strBs ++ [0]) ⋆ P ⋆ R2) m'' →
          ∃ st', M.PreservesRoots st st' roots ∧ M.denStr st' s strBs ∧
            (M.inv rt st' (bagAdd (bagSingle s) roots) ⋆ R2) m'') →
        Q (s, ()) m')

@[expose] def lkNatFromU64ObjSpec (M : DecodeModel) : Spec [i64, i64] [i64] :=
  fun (rt, n, ()) m Q _ =>
    ∃ (st : M.St) (roots : Bag) (R : Mem 64 → Prop),
      (M.inv rt st roots ⋆ R) m ∧
      (∀ (st' : M.St) (extra : Bag) (m' : Mem 64),
        M.PreservesRoots st st' roots →
        (M.inv rt st' (bagAdd extra roots) ⋆ R) m' → Q (0#64, ()) m') ∧
      (∀ (res : BitVec 64) (st' : M.St) (m' : Mem 64),
        res ≠ 0#64 → M.PreservesRoots st st' roots → M.denNat st' res n.toNat →
        (M.inv rt st' (bagAdd (bagSingle res) roots) ⋆ R) m' → Q (res, ()) m')

@[expose] def lkAllocMpzLimbsObjSpec (M : DecodeModel) : Spec [i64, i64, i64] [i64] :=
  fun (rt, src, nl, ()) m Q _ =>
    ∃ (ws : List (BitVec 64)) (st : M.St) (roots : Bag) (R : Mem 64 → Prop),
      ws.length = nl.toNat ∧ 0 < ws.length ∧ ws.length ≤ 4096 ∧
      (M.inv rt st roots ⋆ array64 src ws ⋆ R) m ∧
      (∀ (st' : M.St) (extra : Bag) (m' : Mem 64),
        M.PreservesRoots st st' roots →
        (M.inv rt st' (bagAdd extra roots) ⋆ array64 src ws ⋆ R) m' → Q (0#64, ()) m') ∧
      (∀ (res : BitVec 64) (st' : M.St) (m' : Mem 64),
        res ≠ 0#64 → M.PreservesRoots st st' roots →
        M.denNat st' res (univLimbsToNat (ws.map BitVec.toNat)) →
        (M.inv rt st' (bagAdd (bagSingle res) roots) ⋆ array64 src ws ⋆ R) m' → Q (res, ()) m')

@[expose] def lkRhRegularObjSpec (M : DecodeModel) : Spec [i64, i32] [i64] :=
  fun (rt, hh, ()) m Q _ =>
    ∃ (st : M.St) (roots : Bag) (R : Mem 64 → Prop),
      (M.inv rt st roots ⋆ R) m ∧
      (∀ (st' : M.St) (extra : Bag) (m' : Mem 64),
        M.PreservesRoots st st' roots →
        (M.inv rt st' (bagAdd extra roots) ⋆ R) m' → Q (0#64, ()) m') ∧
      (∀ (res : BitVec 64) (st' : M.St) (m' : Mem 64),
        res ≠ 0#64 → M.PreservesRoots st st' roots → M.den st' res (.hints (.regularHint hh)) →
        (M.inv rt st' (bagAdd (bagSingle res) roots) ⋆ R) m' → Q (res, ()) m')

@[expose] def lkConstScalarSpec (v : BitVec 64) : Spec [] [i64] :=
  fun () m Q _ => Q (v, ()) m

@[expose] def lkCtor1ObjSpec (M : DecodeModel) (Rel : LkDecVal → LkDecVal → Prop) :
    Spec [i64, i64] [i64] :=
  fun (rt, a, ()) m Q _ =>
    ∃ (st : M.St) (rest : Bag) (inV outV : LkDecVal) (R : Mem 64 → Prop),
      Rel inV outV ∧ M.den st a inV ∧
      (M.inv rt st (bagAdd (bagSingle a) rest) ⋆ R) m ∧
      (∀ (st' : M.St) (extra : Bag) (m' : Mem 64),
        M.PreservesRoots st st' rest →
        (M.inv rt st' (bagAdd extra rest) ⋆ R) m' → Q (0#64, ()) m') ∧
      (∀ (res : BitVec 64) (st' : M.St) (m' : Mem 64),
        res ≠ 0#64 → M.PreservesRoots st st' rest → M.den st' res outV →
        (M.inv rt st' (bagAdd (bagSingle res) rest) ⋆ R) m' → Q (res, ()) m')

@[expose] def lkCtor2ObjSpec (M : DecodeModel) (Rel : LkDecVal → LkDecVal → LkDecVal → Prop) :
    Spec [i64, i64, i64] [i64] :=
  fun (rt, a, b, ()) m Q _ =>
    ∃ (st : M.St) (rest : Bag) (v1 v2 outV : LkDecVal) (R : Mem 64 → Prop),
      Rel v1 v2 outV ∧ M.den st a v1 ∧ M.den st b v2 ∧
      (M.inv rt st (bagAdd (bagSingle a) (bagAdd (bagSingle b) rest)) ⋆ R) m ∧
      (∀ (st' : M.St) (extra : Bag) (m' : Mem 64),
        M.PreservesRoots st st' rest →
        (M.inv rt st' (bagAdd extra rest) ⋆ R) m' → Q (0#64, ()) m') ∧
      (∀ (res : BitVec 64) (st' : M.St) (m' : Mem 64),
        res ≠ 0#64 → M.PreservesRoots st st' rest → M.den st' res outV →
        (M.inv rt st' (bagAdd (bagSingle res) rest) ⋆ R) m' → Q (res, ()) m')

@[expose] def lkCtor3ObjSpec (M : DecodeModel)
    (Rel : LkDecVal → LkDecVal → LkDecVal → LkDecVal → Prop) :
    Spec [i64, i64, i64, i64] [i64] :=
  fun (rt, a, b, c, ()) m Q _ =>
    ∃ (st : M.St) (rest : Bag) (v1 v2 v3 outV : LkDecVal) (R : Mem 64 → Prop),
      Rel v1 v2 v3 outV ∧ M.den st a v1 ∧ M.den st b v2 ∧ M.den st c v3 ∧
      (M.inv rt st (bagAdd (bagSingle a)
        (bagAdd (bagSingle b) (bagAdd (bagSingle c) rest))) ⋆ R) m ∧
      (∀ (st' : M.St) (extra : Bag) (m' : Mem 64),
        M.PreservesRoots st st' rest →
        (M.inv rt st' (bagAdd extra rest) ⋆ R) m' → Q (0#64, ()) m') ∧
      (∀ (res : BitVec 64) (st' : M.St) (m' : Mem 64),
        res ≠ 0#64 → M.PreservesRoots st st' rest → M.den st' res outV →
        (M.inv rt st' (bagAdd (bagSingle res) rest) ⋆ R) m' → Q (res, ()) m')

@[expose] def lkCtor1U32ObjSpec (M : DecodeModel) (Rel : LkDecVal → BitVec 32 → LkDecVal → Prop) :
    Spec [i64, i64, i32] [i64] :=
  fun (rt, a, fl, ()) m Q _ =>
    ∃ (st : M.St) (rest : Bag) (inV outV : LkDecVal) (R : Mem 64 → Prop),
      Rel inV fl outV ∧ M.den st a inV ∧
      (M.inv rt st (bagAdd (bagSingle a) rest) ⋆ R) m ∧
      (∀ (st' : M.St) (extra : Bag) (m' : Mem 64),
        M.PreservesRoots st st' rest →
        (M.inv rt st' (bagAdd extra rest) ⋆ R) m' → Q (0#64, ()) m') ∧
      (∀ (res : BitVec 64) (st' : M.St) (m' : Mem 64),
        res ≠ 0#64 → M.PreservesRoots st st' rest → M.den st' res outV →
        (M.inv rt st' (bagAdd (bagSingle res) rest) ⋆ R) m' → Q (res, ()) m')

@[expose] def lkCtor3U32ObjSpec (M : DecodeModel)
    (Rel : LkDecVal → LkDecVal → LkDecVal → BitVec 32 → LkDecVal → Prop) :
    Spec [i64, i64, i64, i64, i32] [i64] :=
  fun (rt, a, b, c, fl, ()) m Q _ =>
    ∃ (st : M.St) (rest : Bag) (v1 v2 v3 outV : LkDecVal) (R : Mem 64 → Prop),
      Rel v1 v2 v3 fl outV ∧ M.den st a v1 ∧ M.den st b v2 ∧ M.den st c v3 ∧
      (M.inv rt st (bagAdd (bagSingle a)
        (bagAdd (bagSingle b) (bagAdd (bagSingle c) rest))) ⋆ R) m ∧
      (∀ (st' : M.St) (extra : Bag) (m' : Mem 64),
        M.PreservesRoots st st' rest →
        (M.inv rt st' (bagAdd extra rest) ⋆ R) m' → Q (0#64, ()) m') ∧
      (∀ (res : BitVec 64) (st' : M.St) (m' : Mem 64),
        res ≠ 0#64 → M.PreservesRoots st st' rest → M.den st' res outV →
        (M.inv rt st' (bagAdd (bagSingle res) rest) ⋆ R) m' → Q (res, ()) m')

@[expose] def lkCtor4U32ObjSpec (M : DecodeModel)
    (Rel : LkDecVal → LkDecVal → LkDecVal → LkDecVal → BitVec 32 → LkDecVal → Prop) :
    Spec [i64, i64, i64, i64, i64, i32] [i64] :=
  fun (rt, a, b, c, d, fl, ()) m Q _ =>
    ∃ (st : M.St) (rest : Bag) (v1 v2 v3 v4 outV : LkDecVal) (R : Mem 64 → Prop),
      Rel v1 v2 v3 v4 fl outV ∧ M.den st a v1 ∧ M.den st b v2 ∧ M.den st c v3 ∧ M.den st d v4 ∧
      (M.inv rt st (bagAdd (bagSingle a) (bagAdd (bagSingle b)
        (bagAdd (bagSingle c) (bagAdd (bagSingle d) rest)))) ⋆ R) m ∧
      (∀ (st' : M.St) (extra : Bag) (m' : Mem 64),
        M.PreservesRoots st st' rest →
        (M.inv rt st' (bagAdd extra rest) ⋆ R) m' → Q (0#64, ()) m') ∧
      (∀ (res : BitVec 64) (st' : M.St) (m' : Mem 64),
        res ≠ 0#64 → M.PreservesRoots st st' rest → M.den st' res outV →
        (M.inv rt st' (bagAdd (bagSingle res) rest) ⋆ R) m' → Q (res, ()) m')

@[expose] def lkDefnValMkObjSpec (M : DecodeModel) :
    Spec [i64, i64, i64, i64, i32, i64] [i64] :=
  fun (rt, cv, val, hints, saf, all, ()) m Q _ =>
    ∃ (st : M.St) (rest : Bag) (cvM : LkConstantVal) (valM : LkExpr)
      (hM : LkReducibilityHints) (allM : List LkName) (R : Mem 64 → Prop),
      M.den st cv (.cval cvM) ∧ M.den st val (.expr valM) ∧
      M.den st hints (.hints hM) ∧ M.den st all (.nameList allM) ∧
      (M.inv rt st (bagAdd (bagSingle cv) (bagAdd (bagSingle val)
        (bagAdd (bagSingle hints) (bagAdd (bagSingle all) rest)))) ⋆ R) m ∧
      (∀ (st' : M.St) (extra : Bag) (m' : Mem 64),
        M.PreservesRoots st st' rest →
        (M.inv rt st' (bagAdd extra rest) ⋆ R) m' → Q (0#64, ()) m') ∧
      (∀ (res : BitVec 64) (st' : M.St) (m' : Mem 64),
        res ≠ 0#64 → M.PreservesRoots st st' rest →
        M.den st' res (.defnVal ⟨cvM, valM, hM, univDecSafetyClamp saf.toNat, allM⟩) →
        (M.inv rt st' (bagAdd (bagSingle res) rest) ⋆ R) m' → Q (res, ()) m')

@[expose] def lkCtor5ObjSpec (M : DecodeModel)
    (Rel : LkDecVal → LkDecVal → LkDecVal → LkDecVal → LkDecVal → LkDecVal → Prop) :
    Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (rt, a, b, c, d, e, ()) m Q _ =>
    ∃ (st : M.St) (rest : Bag) (v1 v2 v3 v4 v5 outV : LkDecVal) (R : Mem 64 → Prop),
      Rel v1 v2 v3 v4 v5 outV ∧ M.den st a v1 ∧ M.den st b v2 ∧ M.den st c v3 ∧
      M.den st d v4 ∧ M.den st e v5 ∧
      (M.inv rt st (bagAdd (bagSingle a) (bagAdd (bagSingle b) (bagAdd (bagSingle c)
        (bagAdd (bagSingle d) (bagAdd (bagSingle e) rest))))) ⋆ R) m ∧
      (∀ (st' : M.St) (extra : Bag) (m' : Mem 64),
        M.PreservesRoots st st' rest →
        (M.inv rt st' (bagAdd extra rest) ⋆ R) m' → Q (0#64, ()) m') ∧
      (∀ (res : BitVec 64) (st' : M.St) (m' : Mem 64),
        res ≠ 0#64 → M.PreservesRoots st st' rest → M.den st' res outV →
        (M.inv rt st' (bagAdd (bagSingle res) rest) ⋆ R) m' → Q (res, ()) m')

@[expose] def lkInductValFinishObjSpec (M : DecodeModel) :
    Spec [i64, i64, i64, i32] [i64] :=
  fun (rt, o, nn, fl, ()) m Q _ =>
    if o = 0#64 then
      ∃ (st : M.St) (rest : Bag) (R : Mem 64 → Prop),
        (M.inv rt st (bagAdd (bagSingle nn) rest) ⋆ R) m ∧
        ∀ (st' : M.St) (extra : Bag) (m' : Mem 64),
          M.PreservesRoots st st' rest →
          (M.inv rt st' (bagAdd extra rest) ⋆ R) m' → Q (0#64, ()) m'
    else
      ∃ (st : M.St) (rest : Bag) (cv : LkConstantVal) (np nidx nnM : Nat)
        (all ctors : List LkName) (R : Mem 64 → Prop),
        M.den st o (.inductValPartial cv np nidx all ctors) ∧ M.denNat st nn nnM ∧
        (M.inv rt st (bagAdd (bagSingle o) (bagAdd (bagSingle nn) rest)) ⋆ R) m ∧
        ∀ (st' : M.St) (m' : Mem 64),
          M.PreservesRoots st st' rest →
          let f := fl.toNat
          let iv : LkInductiveVal :=
            { toConstantVal := cv, numParams := np, numIndices := nidx, all := all, ctors := ctors
            , numNested := nnM
            , isRec := (f &&& 1) != 0, isUnsafe := (f &&& 2) != 0
            , isImpredicative := (f &&& 4) != 0, isK := (f &&& 8) != 0
            , hasProjections := (f &&& 16) != 0, hasEta := (f &&& 32) != 0
            , hasLargeElim := (f &&& 64) != 0, isReflexive := false }
          M.den st' o (.inductVal iv) →
          (M.inv rt st' (bagAdd (bagSingle o) rest) ⋆ R) m' → Q (o, ()) m'

@[expose] def lkCtorValSetUnsafeObjSpec (M : DecodeModel) : Spec [i64, i32] [i64] :=
  fun (o, iu, ()) m Q _ =>
    if o = 0#64 then Q (0#64, ()) m
    else
      ∃ (rt : BitVec 64) (st : M.St) (rest : Bag) (cv : LkConstantVal) (ind : LkName)
        (cidx np nf : Nat) (R : Mem 64 → Prop),
        M.den st o (.ctorValPartial cv ind cidx np nf) ∧
        (M.inv rt st (bagAdd (bagSingle o) rest) ⋆ R) m ∧
        ∀ (st' : M.St) (m' : Mem 64),
          M.PreservesRoots st st' rest →
          M.den st' o (.ctorVal ⟨cv, ind, cidx, np, nf, iu ≠ 0#32⟩) →
          (M.inv rt st' (bagAdd (bagSingle o) rest) ⋆ R) m' → Q (o, ()) m'

/-- Clean abstract Runtime/Core/Env allocator & constructor witness record for `lk_sf_decode_file`.
Instantiates directly onto `SF-0b`'s `LkConcreteHeapDen`! -/
structure DecodeBaseSpecs (M : DecodeModel) (Γ : Env) where
  hMal : Γ.Has "c0_mheap_malloc" (mheapMallocObjSpec M)
  hFree : Γ.Has "c0_mheap_free" (mheapFreeObjSpec M)
  hInc : Γ.Has "lk_inc" (lkIncObjSpec M)
  hDec : Γ.Has "lk_dec" (lkDecObjSpec M)
  hAllocStr : Γ.Has "lk_alloc_string" (lkAllocStringObjSpec M)
  hNatU64 : Γ.Has "lk_nat_from_u64" (lkNatFromU64ObjSpec M)
  hMpzLimbs : Γ.Has "lk_alloc_mpz_limbs" (lkAllocMpzLimbsObjSpec M)
  hListNil : Γ.Has "lk_list_nil" (lkConstScalarSpec 1#64)
  hListCons : Γ.Has "lk_list_cons" (lkCtor2ObjSpec M LkDecListConsStep)
  hNameAnon : Γ.Has "lk_name_anon" (lkConstScalarSpec 1#64)
  hNameStr : Γ.Has "lk_name_mk_str" (lkCtor2ObjSpec M fun a b c =>
    ∃ nm s, a = .name nm ∧ b = .str s ∧ c = .name (.str nm s))
  hNameNum : Γ.Has "lk_name_mk_num" (lkCtor2ObjSpec M fun a b c =>
    ∃ nm n, a = .name nm ∧ b = .nat n ∧ c = .name (.num nm n))
  hLvlZero : Γ.Has "lk_level_zero" (lkConstScalarSpec 1#64)
  hLvlSucc : Γ.Has "lk_level_mk_succ" (lkCtor1ObjSpec M fun a b =>
    ∃ u, a = .level u ∧ b = .level (.succ u))
  hLvlMax : Γ.Has "lk_level_mk_max_raw" (lkCtor2ObjSpec M fun a b c =>
    ∃ u v, a = .level u ∧ b = .level v ∧ c = .level (.max u v))
  hLvlImax : Γ.Has "lk_level_mk_imax_raw" (lkCtor2ObjSpec M fun a b c =>
    ∃ u v, a = .level u ∧ b = .level v ∧ c = .level (.imax u v))
  hLvlParam : Γ.Has "lk_level_mk_param" (lkCtor1ObjSpec M fun a b =>
    ∃ nm, a = .name nm ∧ b = .level (.param nm))
  hLitNat : Γ.Has "lk_lit_mk_nat" (lkCtor1ObjSpec M fun a b =>
    ∃ n, a = .nat n ∧ b = .lit (.natVal n))
  hLitStr : Γ.Has "lk_lit_mk_str" (lkCtor1ObjSpec M fun a b =>
    ∃ s, a = .str s ∧ b = .lit (.strVal s))
  hExprBvar : Γ.Has "lk_expr_mk_bvar" (lkCtor1ObjSpec M fun a b =>
    ∃ n, a = .nat n ∧ b = .expr (.bvar n))
  hExprSort : Γ.Has "lk_expr_mk_sort" (lkCtor1ObjSpec M fun a b =>
    ∃ u, a = .level u ∧ b = .expr (.sort u))
  hExprConst : Γ.Has "lk_expr_mk_const" (lkCtor2ObjSpec M fun a b c =>
    ∃ nm ls, a = .name nm ∧ b = .levelList ls ∧ c = .expr (.const nm ls))
  hExprApp : Γ.Has "lk_expr_mk_app" (lkCtor2ObjSpec M fun a b c =>
    ∃ f e, a = .expr f ∧ b = .expr e ∧ c = .expr (.app f e))
  hExprLam : Γ.Has "lk_expr_mk_lam" (lkCtor3U32ObjSpec M fun a b c bi out =>
    ∃ nm ty bd, a = .name nm ∧ b = .expr ty ∧ c = .expr bd ∧
      out = .expr (.lam nm ty bd (univDecBinderInfo (bi.toNat % 4))))
  hExprForall : Γ.Has "lk_expr_mk_forall" (lkCtor3U32ObjSpec M fun a b c bi out =>
    ∃ nm ty bd, a = .name nm ∧ b = .expr ty ∧ c = .expr bd ∧
      out = .expr (.forallE nm ty bd (univDecBinderInfo (bi.toNat % 4))))
  hExprLet : Γ.Has "lk_expr_mk_let" (lkCtor4U32ObjSpec M fun a b c d nd out =>
    ∃ nm ty val bd, a = .name nm ∧ b = .expr ty ∧ c = .expr val ∧ d = .expr bd ∧
      out = .expr (.letE nm ty val bd (nd ≠ 0#32)))
  hExprLit : Γ.Has "lk_expr_mk_lit" (lkCtor1ObjSpec M fun a b =>
    ∃ l, a = .lit l ∧ b = .expr (.lit l))
  hExprMdata : Γ.Has "lk_expr_mk_mdata" (lkCtor2ObjSpec M fun a b c =>
    ∃ e, a = .mdataNil ∧ b = .expr e ∧ c = .expr (.mdata [] e))
  hExprProj : Γ.Has "lk_expr_mk_proj" (lkCtor3ObjSpec M fun a b c out =>
    ∃ sn idx e, a = .name sn ∧ b = .nat idx ∧ c = .expr e ∧ out = .expr (.proj sn idx e))
  hRhOpaque : Γ.Has "lk_rh_opaque" (lkConstScalarSpec 1#64)
  hRhAbbrev : Γ.Has "lk_rh_abbrev" (lkConstScalarSpec 3#64)
  hRhRegular : Γ.Has "lk_rh_mk_regular" (lkRhRegularObjSpec M)
  hCvalMk : Γ.Has "lk_cval_mk" (lkCtor3ObjSpec M fun a b c out =>
    ∃ nm lps ty, a = .name nm ∧ b = .nameList lps ∧ c = .expr ty ∧ out = .cval ⟨nm, lps, ty⟩)
  hAxValMk : Γ.Has "lk_ax_val_mk" (lkCtor1U32ObjSpec M fun a iu out =>
    ∃ cv, a = .cval cv ∧ out = .axVal ⟨cv, iu ≠ 0#32⟩)
  hDefnValMk : Γ.Has "lk_defn_val_mk" (lkDefnValMkObjSpec M)
  hThmValMk : Γ.Has "lk_thm_val_mk" (lkCtor3ObjSpec M fun a b c out =>
    ∃ cv val all, a = .cval cv ∧ b = .expr val ∧ c = .nameList all ∧
      out = .thmVal ⟨cv, val, all⟩)
  hCtorDeclMk : Γ.Has "lk_ctor_decl_mk" (lkCtor2ObjSpec M fun a b out =>
    ∃ nm ty, a = .name nm ∧ b = .expr ty ∧ out = .ctorDecl ⟨nm, ty⟩)
  hIndtypeMk : Γ.Has "lk_indtype_mk" (lkCtor3ObjSpec M fun a b c out =>
    ∃ nm ty cs, a = .name nm ∧ b = .expr ty ∧ c = .ctorList cs ∧
      out = .indType { name := nm, type := ty, ctors := cs })
  hDeclAx : Γ.Has "lk_decl_mk_ax" (lkCtor1ObjSpec M fun a out =>
    ∃ v, a = .axVal v ∧ out = .decl (.axDecl v))
  hDeclDefn : Γ.Has "lk_decl_mk_defn" (lkCtor1ObjSpec M fun a out =>
    ∃ v, a = .defnVal v ∧ out = .decl (.defnDecl v))
  hDeclThm : Γ.Has "lk_decl_mk_thm" (lkCtor1ObjSpec M fun a out =>
    ∃ v, a = .thmVal v ∧ out = .decl (.thmDecl v))
  hDeclQuot : Γ.Has "lk_decl_quot" (lkConstScalarSpec 9#64)
  hDeclInduct : Γ.Has "lk_decl_mk_induct" (lkCtor3U32ObjSpec M fun a b c iu out =>
    ∃ lps np tys, a = .nameList lps ∧ b = .nat np ∧ c = .indTypeList tys ∧
      out = .decl (.inductDecl lps np tys (iu ≠ 0#32)))

/-- Extension of `DecodeBaseSpecs` with Mode-V `ConstantInfo` constructors (`lk_sf_dec_pin_one`). -/
structure DecodeModeVSpecs (M : DecodeModel) (Γ : Env) extends DecodeBaseSpecs M Γ where
  hQuotValMk : Γ.Has "lk_quot_val_mk" (lkCtor1U32ObjSpec M fun a qk out =>
    ∃ cv, a = .cval cv ∧ out = .quotVal ⟨cv, univDecQuotKindClamp qk.toNat⟩)
  hInductValMk : Γ.Has "lk_induct_val_mk" (lkCtor5ObjSpec M fun a b c d e out =>
    ∃ cv np nidx all cts, a = .cval cv ∧ b = .nat np ∧ c = .nat nidx ∧
      d = .nameList all ∧ e = .nameList cts ∧ out = .inductValPartial cv np nidx all cts)
  hInductValFinish : Γ.Has "lk_induct_val_finish" (lkInductValFinishObjSpec M)
  hCtorValMk : Γ.Has "lk_ctor_val_mk" (lkCtor5ObjSpec M fun a b c d e out =>
    ∃ cv ind cidx np nf, a = .cval cv ∧ b = .name ind ∧ c = .nat cidx ∧
      d = .nat np ∧ e = .nat nf ∧ out = .ctorValPartial cv ind cidx np nf)
  hCtorValSetUnsafe : Γ.Has "lk_ctor_val_set_unsafe" (lkCtorValSetUnsafeObjSpec M)
  hCinfoDefn : Γ.Has "lk_cinfo_mk_defn" (lkCtor1ObjSpec M fun a out =>
    ∃ v, a = .defnVal v ∧ out = .cinfo (.defnInfo v))
  hCinfoThm : Γ.Has "lk_cinfo_mk_thm" (lkCtor1ObjSpec M fun a out =>
    ∃ v, a = .thmVal v ∧ out = .cinfo (.thmInfo v))
  hCinfoQuot : Γ.Has "lk_cinfo_mk_quot" (lkCtor1ObjSpec M fun a out =>
    ∃ v, a = .quotVal v ∧ out = .cinfo (.quotInfo v))
  hCinfoInduct : Γ.Has "lk_cinfo_mk_induct" (lkCtor1ObjSpec M fun a out =>
    ∃ v, a = .inductVal v ∧ out = .cinfo (.inductInfo v))
  hCinfoCtor : Γ.Has "lk_cinfo_mk_ctor" (lkCtor1ObjSpec M fun a out =>
    ∃ v, a = .ctorVal v ∧ out = .cinfo (.ctorInfo v))

/-! ### `SfSpecMono` & Spatial Array/Bytes Helpers -/

theorem mheapMallocObjSpec_mono (M : DecodeModel) : SfSpecMono (mheapMallocObjSpec M) := by
  rintro ⟨rt, sz, ⟨⟩⟩ m Q1 Q2 _ _ ⟨hpos, st, roots, R, hm, hoom, hok⟩ imp
  exact ⟨hpos, st, roots, R, hm,
    fun st' m' hp hm' => imp _ _ (hoom st' m' hp hm'),
    fun p st' tok m' hp hpr hl hne hm' => imp _ _ (hok p st' tok m' hp hpr hl hne hm')⟩

theorem mheapFreeObjSpec_mono (M : DecodeModel) : SfSpecMono (mheapFreeObjSpec M) := by
  rintro ⟨rt, p, ⟨⟩⟩ m Q1 Q2 _ _ ⟨st, roots, sz, tok, R, hl, hm, hk⟩ imp
  exact ⟨st, roots, sz, tok, R, hl, hm, fun st' m' hp hm' => imp _ _ (hk st' m' hp hm')⟩

theorem lkIncObjSpec_mono (M : DecodeModel) : SfSpecMono (lkIncObjSpec M) := by
  rintro ⟨o, ⟨⟩⟩ m Q1 Q2 _ _ ⟨rt, st, roots, R, hpos, hm, hk⟩ imp
  exact ⟨rt, st, roots, R, hpos, hm, fun st' m' hp hm' => imp _ _ (hk st' m' hp hm')⟩

theorem lkDecObjSpec_mono (M : DecodeModel) : SfSpecMono (lkDecObjSpec M) := by
  rintro ⟨rt, o, ⟨⟩⟩ m Q1 Q2 _ _ ⟨st, rest, R, hm, hk⟩ imp
  exact ⟨st, rest, R, hm, fun rc st' ex m' hp hm' => imp _ _ (hk rc st' ex m' hp hm')⟩

theorem lkAllocStringObjSpec_mono (M : DecodeModel) : SfSpecMono (lkAllocStringObjSpec M) := by
  rintro ⟨rt, sz, cap, ul, ⟨⟩⟩ m Q1 Q2 _ _ ⟨sbs, st, roots, R, h1, h2, h3, h4, hm, hoom, hok⟩ imp
  exact ⟨sbs, st, roots, R, h1, h2, h3, h4, hm,
    fun st' ex m' hp hm' => imp _ _ (hoom st' ex m' hp hm'),
    fun s P m' hs hm' hfin => imp _ _ (hok s P m' hs hm' hfin)⟩

theorem lkNatFromU64ObjSpec_mono (M : DecodeModel) : SfSpecMono (lkNatFromU64ObjSpec M) := by
  rintro ⟨rt, n, ⟨⟩⟩ m Q1 Q2 _ _ ⟨st, roots, R, hm, hoom, hok⟩ imp
  exact ⟨st, roots, R, hm,
    fun st' ex m' hp hm' => imp _ _ (hoom st' ex m' hp hm'),
    fun res st' m' hr hp hd hm' => imp _ _ (hok res st' m' hr hp hd hm')⟩

theorem lkAllocMpzLimbsObjSpec_mono (M : DecodeModel) : SfSpecMono (lkAllocMpzLimbsObjSpec M) := by
  rintro ⟨rt, src, nl, ⟨⟩⟩ m Q1 Q2 _ _ ⟨ws, st, roots, R, h1, h2, h3, hm, hoom, hok⟩ imp
  exact ⟨ws, st, roots, R, h1, h2, h3, hm,
    fun st' ex m' hp hm' => imp _ _ (hoom st' ex m' hp hm'),
    fun res st' m' hr hp hd hm' => imp _ _ (hok res st' m' hr hp hd hm')⟩

theorem lkRhRegularObjSpec_mono (M : DecodeModel) : SfSpecMono (lkRhRegularObjSpec M) := by
  rintro ⟨rt, hh, ⟨⟩⟩ m Q1 Q2 _ _ ⟨st, roots, R, hm, hoom, hok⟩ imp
  exact ⟨st, roots, R, hm,
    fun st' ex m' hp hm' => imp _ _ (hoom st' ex m' hp hm'),
    fun res st' m' hr hp hd hm' => imp _ _ (hok res st' m' hr hp hd hm')⟩

theorem lkConstScalarSpec_mono (v : BitVec 64) : SfSpecMono (lkConstScalarSpec v) :=
  fun _ _ _ _ _ _ h imp => imp _ _ h

theorem sf_wp_call_scalar {Γ : Env} {rs : List Ty} {hint : InlineHint} {f : Sym} {v : BitVec 64}
    (hS : Γ.Has f (lkConstScalarSpec v)) {k : Tup Val [i64] → Expr Val Cont rs}
    {m : Mem 64} {Q : Post rs} {X : XPost} (hcont : wp Γ Q X (k (v, ())) m) :
    wp Γ Q X (.call f (as := []) (bs := [i64]) (hint := hint) PUnit.unit k) m :=
  sf_wp_call_m hS (lkConstScalarSpec_mono v) (Q' := fun r m' => r = (v, ()) ∧ m' = m)
    ⟨rfl, rfl⟩ fun _ _ ⟨hr, hm⟩ => by rw [hr, hm]; exact hcont

theorem univ_wp_load_cell64 {Γ : Env} {rs : List Ty} {a : Arg Val i64} {addr v : BitVec 64}
    {k : Val i64 → Expr Val Cont rs} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post rs} {X : XPost}
    (ha : a.val = addr) (hc : (cell64 addr v ⋆ R) m) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.load i64 a k) m :=
  FC.Head.head_wp_load ha (loadVal_cell (by decide) hc) hk

theorem lkCtor1ObjSpec_mono (M : DecodeModel) (Rel : LkDecVal → LkDecVal → Prop) :
    SfSpecMono (lkCtor1ObjSpec M Rel) := by
  rintro ⟨rt, a, ⟨⟩⟩ m Q1 Q2 _ _ ⟨st, rest, v1, ov, R, hr, hd, hm, hoom, hok⟩ imp
  exact ⟨st, rest, v1, ov, R, hr, hd, hm,
    fun st' ex m' hp hm' => imp _ _ (hoom st' ex m' hp hm'),
    fun res st' m' hne hp hdo hm' => imp _ _ (hok res st' m' hne hp hdo hm')⟩

theorem lkCtor2ObjSpec_mono (M : DecodeModel) (Rel : LkDecVal → LkDecVal → LkDecVal → Prop) :
    SfSpecMono (lkCtor2ObjSpec M Rel) := by
  rintro ⟨rt, a, b, ⟨⟩⟩ m Q1 Q2 _ _ ⟨st, rest, v1, v2, ov, R, hr, hd1, hd2, hm, hoom, hok⟩ imp
  exact ⟨st, rest, v1, v2, ov, R, hr, hd1, hd2, hm,
    fun st' ex m' hp hm' => imp _ _ (hoom st' ex m' hp hm'),
    fun res st' m' hne hp hdo hm' => imp _ _ (hok res st' m' hne hp hdo hm')⟩

theorem lkCtor3ObjSpec_mono (M : DecodeModel)
    (Rel : LkDecVal → LkDecVal → LkDecVal → LkDecVal → Prop) :
    SfSpecMono (lkCtor3ObjSpec M Rel) := by
  rintro ⟨rt, a, b, c, ⟨⟩⟩ m Q1 Q2 _ _
    ⟨st, rest, v1, v2, v3, ov, R, hr, hd1, hd2, hd3, hm, hoom, hok⟩ imp
  exact ⟨st, rest, v1, v2, v3, ov, R, hr, hd1, hd2, hd3, hm,
    fun st' ex m' hp hm' => imp _ _ (hoom st' ex m' hp hm'),
    fun res st' m' hne hp hdo hm' => imp _ _ (hok res st' m' hne hp hdo hm')⟩

theorem lkCtor1U32ObjSpec_mono (M : DecodeModel)
    (Rel : LkDecVal → BitVec 32 → LkDecVal → Prop) : SfSpecMono (lkCtor1U32ObjSpec M Rel) := by
  rintro ⟨rt, a, fl, ⟨⟩⟩ m Q1 Q2 _ _ ⟨st, rest, v1, ov, R, hr, hd, hm, hoom, hok⟩ imp
  exact ⟨st, rest, v1, ov, R, hr, hd, hm,
    fun st' ex m' hp hm' => imp _ _ (hoom st' ex m' hp hm'),
    fun res st' m' hne hp hdo hm' => imp _ _ (hok res st' m' hne hp hdo hm')⟩

theorem lkCtor3U32ObjSpec_mono (M : DecodeModel)
    (Rel : LkDecVal → LkDecVal → LkDecVal → BitVec 32 → LkDecVal → Prop) :
    SfSpecMono (lkCtor3U32ObjSpec M Rel) := by
  rintro ⟨rt, a, b, c, fl, ⟨⟩⟩ m Q1 Q2 _ _
    ⟨st, rest, v1, v2, v3, ov, R, hr, hd1, hd2, hd3, hm, hoom, hok⟩ imp
  exact ⟨st, rest, v1, v2, v3, ov, R, hr, hd1, hd2, hd3, hm,
    fun st' ex m' hp hm' => imp _ _ (hoom st' ex m' hp hm'),
    fun res st' m' hne hp hdo hm' => imp _ _ (hok res st' m' hne hp hdo hm')⟩

theorem lkCtor4U32ObjSpec_mono (M : DecodeModel)
    (Rel : LkDecVal → LkDecVal → LkDecVal → LkDecVal → BitVec 32 → LkDecVal → Prop) :
    SfSpecMono (lkCtor4U32ObjSpec M Rel) := by
  rintro ⟨rt, a, b, c, d, fl, ⟨⟩⟩ m Q1 Q2 _ _
    ⟨st, rest, v1, v2, v3, v4, ov, R, hr, hd1, hd2, hd3, hd4, hm, hoom, hok⟩ imp
  exact ⟨st, rest, v1, v2, v3, v4, ov, R, hr, hd1, hd2, hd3, hd4, hm,
    fun st' ex m' hp hm' => imp _ _ (hoom st' ex m' hp hm'),
    fun res st' m' hne hp hdo hm' => imp _ _ (hok res st' m' hne hp hdo hm')⟩

theorem lkDefnValMkObjSpec_mono (M : DecodeModel) : SfSpecMono (lkDefnValMkObjSpec M) := by
  rintro ⟨rt, cv, val, hints, saf, all, ⟨⟩⟩ m Q1 Q2 _ _
    ⟨st, rest, cvM, valM, hM, allM, R, h1, h2, h3, h4, hm, hoom, hok⟩ imp
  exact ⟨st, rest, cvM, valM, hM, allM, R, h1, h2, h3, h4, hm,
    fun st' ex m' hp hm' => imp _ _ (hoom st' ex m' hp hm'),
    fun res st' m' hne hp hdo hm' => imp _ _ (hok res st' m' hne hp hdo hm')⟩

theorem lkCtor5ObjSpec_mono (M : DecodeModel)
    (Rel : LkDecVal → LkDecVal → LkDecVal → LkDecVal → LkDecVal → LkDecVal → Prop) :
    SfSpecMono (lkCtor5ObjSpec M Rel) := by
  rintro ⟨rt, a, b, c, d, e, ⟨⟩⟩ m Q1 Q2 _ _
    ⟨st, rest, v1, v2, v3, v4, v5, ov, R, hr, hd1, hd2, hd3, hd4, hd5, hm, hoom, hok⟩ imp
  exact ⟨st, rest, v1, v2, v3, v4, v5, ov, R, hr, hd1, hd2, hd3, hd4, hd5, hm,
    fun st' ex m' hp hm' => imp _ _ (hoom st' ex m' hp hm'),
    fun res st' m' hne hp hdo hm' => imp _ _ (hok res st' m' hne hp hdo hm')⟩

theorem lkInductValFinishObjSpec_mono (M : DecodeModel) :
    SfSpecMono (lkInductValFinishObjSpec M) := by
  rintro ⟨rt, o, nn, fl, ⟨⟩⟩ m Q1 Q2 _ _ h imp
  dsimp only [lkInductValFinishObjSpec] at h ⊢
  by_cases ho : o = 0#64
  · rw [ite_eq_left ho] at h ⊢
    rcases h with ⟨st, rest, R, hm, hk⟩
    exact ⟨st, rest, R, hm, fun st' ex m' hp hm' => imp _ _ (hk st' ex m' hp hm')⟩
  · rw [ite_eq_right ho] at h ⊢
    rcases h with ⟨st, rest, cv, np, nidx, nnM, all, cts, R, h1, h2, hm, hk⟩
    exact ⟨st, rest, cv, np, nidx, nnM, all, cts, R, h1, h2, hm,
      fun st' m' hp hd hm' => imp _ _ (hk st' m' hp hd hm')⟩

theorem lkCtorValSetUnsafeObjSpec_mono (M : DecodeModel) :
    SfSpecMono (lkCtorValSetUnsafeObjSpec M) := by
  rintro ⟨o, iu, ⟨⟩⟩ m Q1 Q2 _ _ h imp
  dsimp only [lkCtorValSetUnsafeObjSpec] at h ⊢
  by_cases ho : o = 0#64
  · rw [ite_eq_left ho] at h ⊢; exact imp _ _ h
  · rw [ite_eq_right ho] at h ⊢
    rcases h with ⟨rt, st, rest, cv, ind, cidx, np, nf, R, hd, hm, hk⟩
    exact ⟨rt, st, rest, cv, ind, cidx, np, nf, R, hd, hm,
      fun st' m' hp hd' hm' => imp _ _ (hk st' m' hp hd' hm')⟩

theorem univ_bytes_singleton_eq_cell (a : BitVec 64) (b : UInt8) :
    bytes a [b] = cell (t := i8) a b.toBitVec := by
  rw [LeanQbe.T.FC.cell_i8_eq_bytes]
  congr 1; dsimp only [Int.toBytes]
  have h : (b.toBitVec.toInt.take 8).toNat.toUInt8 = b := by
    cases b with
    | ofBitVec bv =>
      show UInt8.ofNat (bv.toInt.take 8).toNat = UInt8.ofBitVec bv
      rw [UInt8.ofNat]; congr 1; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat]; unfold Int.take; rw [BitVec.toInt_eq_toNat_cond]
      have := bv.isLt; split <;> omega
  rw [h]

theorem univ_bytes_split_at (base : BitVec 64) (bs : List UInt8) (k : Nat)
    (hk : k ≤ bs.length) (hfit : bs.length ≤ 2 ^ 64) :
    bytes base bs = (bytes base (bs.take k) ⋆ bytes (base + BitVec.ofNat 64 k) (bs.drop k)) := by
  have e := Mem.At_append_sep (bs.take k) (bs.drop k) base (by simp; omega)
  rw [List.take_append_drop, List.length_take_of_le hk] at e
  exact e

theorem univ_bytes_slice_of_bytes {base : BitVec 64} {bs : List UInt8} {pos n : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hbound : pos + n ≤ bs.length) (hfit : bs.length ≤ 2 ^ 64)
    (hm : (bytes base bs ⋆ R) m) :
    (bytes (base + BitVec.ofNat 64 pos) ((bs.drop pos).take n) ⋆
     (bytes base (bs.take pos) ⋆
      bytes (base + BitVec.ofNat 64 (pos + n)) (bs.drop (pos + n)) ⋆ R)) m := by
  rw [univ_bytes_split_at base bs pos (by omega) hfit] at hm
  have h2 := univ_bytes_split_at (base + BitVec.ofNat 64 pos) (bs.drop pos) n
    (by rw [List.length_drop]; omega) (by rw [List.length_drop]; omega)
  rw [List.drop_drop, BitVec.add_assoc, ← BitVec.ofNat_add] at h2
  rw [h2] at hm
  framecalc using hm

theorem univ_bytes_cell8_at {base : BitVec 64} {bs : List UInt8} {pos : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hlt : pos < bs.length) (hfit : bs.length ≤ 2 ^ 64)
    (hm : (bytes base bs ⋆ R) m) :
    ∃ Rb : Mem 64 → Prop,
      (cell (t := i8) (base + BitVec.ofNat 64 pos) (bs[pos]'hlt).toBitVec ⋆ Rb) m := by
  have hsp := univ_bytes_slice_of_bytes (pos := pos) (n := 1) (by omega) hfit hm
  have h1 : (bs.drop pos).take 1 = [bs[pos]'hlt] := by
    rw [List.drop_eq_getElem_cons hlt]; rfl
  rw [h1, univ_bytes_singleton_eq_cell] at hsp
  exact ⟨_, hsp⟩

theorem univ_array64_split_idx {base : BitVec 64} {xs : List (BitVec 64)} {i : Nat}
    (hi : i < xs.length) (hfit : xs.length * 8 ≤ 2 ^ 64) :
    array64 base xs =
      (array64 base (xs.take i) ⋆ cell64 (base + BitVec.ofNat 64 (i * 8)) (xs[i]'hi) ⋆
       array64 (base + BitVec.ofNat 64 ((i + 1) * 8)) (xs.drop (i + 1))) := by
  induction xs generalizing base i with
  | nil => cases hi
  | cons hd tl ih =>
    cases i with
    | zero =>
      simp only [List.take_zero, List.drop_succ_cons, List.drop_zero, Nat.zero_mul,
        BitVec.add_zero, Nat.zero_add, Nat.one_mul, List.getElem_cons_zero, array64, emp_sep]
      rfl
    | succ j =>
      have hj : j < tl.length := Nat.lt_of_succ_lt_succ hi
      have htl := ih (base := base + 8) (i := j) hj (by simp at hfit; omega)
      have ha1 : base + 8 + BitVec.ofNat 64 (j * 8) = base + BitVec.ofNat 64 ((j + 1) * 8) := by
        rw [BitVec.add_assoc, show (8 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
          ← BitVec.ofNat_add]; congr 2; omega
      have ha2 : base + 8 + BitVec.ofNat 64 ((j + 1) * 8) =
          base + BitVec.ofNat 64 ((j + 2) * 8) := by
        rw [BitVec.add_assoc, show (8 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
          ← BitVec.ofNat_add]; congr 2; omega
      simp only [List.take_succ_cons, List.drop_succ_cons, List.getElem_cons_succ, array64]
      rw [htl, ha1, ha2]; ac_rfl

theorem univ_array64_cell_at {base : BitVec 64} {xs : List (BitVec 64)} {i : Nat}
    (hi : i < xs.length) (hfit : xs.length * 8 ≤ 2 ^ 64) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (array64 base xs ⋆ R) m) :
    (cell64 (base + BitVec.ofNat 64 (i * 8)) (xs[i]'hi) ⋆
     (array64 base (xs.take i) ⋆
      array64 (base + BitVec.ofNat 64 ((i + 1) * 8)) (xs.drop (i + 1)) ⋆ R)) m := by
  rw [univ_array64_split_idx hi hfit] at hm; framecalc using hm

theorem univ_array64_set_at {base : BitVec 64} {xs : List (BitVec 64)} {i : Nat} {v : BitVec 64}
    (hi : i < xs.length) (hfit : xs.length * 8 ≤ 2 ^ 64) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell64 (base + BitVec.ofNat 64 (i * 8)) v ⋆
           (array64 base (xs.take i) ⋆
            array64 (base + BitVec.ofNat 64 ((i + 1) * 8)) (xs.drop (i + 1)) ⋆ R)) m) :
    (array64 base (xs.set i v) ⋆ R) m := by
  have hlen : (xs.set i v).length = xs.length := List.length_set
  rw [univ_array64_split_idx (i := i) (by rw [hlen]; exact hi) (by rw [hlen]; exact hfit)]
  have htk : (xs.set i v).take i = xs.take i := by
    apply List.ext_getElem (by simp)
    intro j hj1 _; simp [List.getElem_set_ne (by simp at hj1; omega : i ≠ j)]
  have hdr : (xs.set i v).drop (i + 1) = xs.drop (i + 1) := by
    apply List.ext_getElem (by simp)
    intro j hj1 _; simp [List.getElem_set_ne (by omega : i ≠ i + 1 + j)]
  rw [htk, hdr, List.getElem_set_self]
  framecalc using hm

private theorem univ_cell64_to_region8 {a v : BitVec 64} {m : Mem 64} (h : cell64 a v m) :
    region a 8 m :=
  ⟨Int.toBytes 8 v.toInt, Int.toBytes_length 8 v.toInt, h.symm⟩

theorem univ_region_to_array64 :
    ∀ {base : BitVec 64} {n : Nat} (_hfit : n * 8 ≤ 2 ^ 64) {R : Mem 64 → Prop} {m : Mem 64},
      (region base (n * 8) ⋆ R) m →
      ∃ xs : List (BitVec 64), xs.length = n ∧ (array64 base xs ⋆ R) m
  | base, 0, _, R, m, hm =>
    ⟨[], rfl, by simp only [Nat.zero_mul, region_zero, array64] at hm ⊢; exact hm⟩
  | base, n + 1, hfit, R, m, hm => by
    have hsp : region base ((n + 1) * 8) = (region base 8 ⋆ region (base + 8#64) (n * 8)) := by
      rw [← region_merge_eq (a := base) (n1 := 8) (n2 := n * 8) (n := (n + 1) * 8)
        (by omega) hfit]
    rw [hsp] at hm
    have h1 : (region base 8 ⋆ (region (base + 8#64) (n * 8) ⋆ R)) m := by framecalc using hm
    obtain ⟨v, hv⟩ := sep_ex_l.mp (sep_mono (fun _ h => region_to_cell_bits (b := 8) h) h1)
    have h2 : (region (base + 8#64) (n * 8) ⋆ (cell64 base v ⋆ R)) m := by
      change (cell64 base v ⋆ (region (base + 8#64) (n * 8) ⋆ R)) m at hv
      framecalc using hv
    obtain ⟨xs, hlen, hxs⟩ := univ_region_to_array64 (base := base + 8#64) (n := n) (by omega) h2
    refine ⟨v :: xs, by simp [hlen], ?_⟩
    dsimp only [array64]; framecalc using hxs

theorem univ_array64_to_region :
    ∀ {base : BitVec 64} {xs : List (BitVec 64)} (_hfit : xs.length * 8 ≤ 2 ^ 64)
      {R : Mem 64 → Prop} {m : Mem 64},
      (array64 base xs ⋆ R) m → (region base (xs.length * 8) ⋆ R) m
  | base, [], _, R, m, hm => by
    simp only [List.length_nil, Nat.zero_mul, region_zero, array64] at hm ⊢; exact hm
  | base, v :: xs, hfit, R, m, hm => by
    dsimp only [array64] at hm
    have h1 : (region base 8 ⋆ (array64 (base + 8#64) xs ⋆ R)) m :=
      sep_mono (P := cell64 base v) (fun _ h => univ_cell64_to_region8 h) (by framecalc using hm)
    have h2 : (array64 (base + 8#64) xs ⋆ (region base 8 ⋆ R)) m := by framecalc using h1
    have h3 := univ_array64_to_region (base := base + 8#64) (xs := xs) (by simp at hfit; omega) h2
    have hmrg := region_merge_eq (a := base) (n1 := 8) (n2 := xs.length * 8)
      (n := (xs.length + 1) * 8) (by omega) (by simp at hfit; omega)
    simp only [List.length_cons]
    rw [← hmrg]
    framecalc using h3

/-! ## 4. Universal `∀ bs : List UInt8` Cursor WPs (Reusing `WpDecode.lk_sf_cur_*_wp`) -/

/-- Exact `∀ bs : List UInt8` cursor spec for `lk_sf_cur_u8`. -/
@[expose] def univCurU8Spec : Spec [i64] [i32] :=
  fun (c, ()) m Q _ =>
    ∃ (buf : BitVec 64) (bs : List UInt8) (pos : Nat) (err pad : BitVec 32)
      (R : Mem 64 → Prop),
      pos ≤ bs.length ∧ bs.length < 2 ^ 64 ∧
      (sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 pos) err pad ⋆
        bytes buf bs ⋆ R) m ∧
      ∀ (v : BitVec 32) (pos' : Nat) (err' : BitVec 32) (m' : Mem 64),
        pos' ≤ bs.length →
        (sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 pos') err' pad ⋆
          bytes buf bs ⋆ R) m' →
        (err' = 0#32 ↔ err = 0#32 ∧ pos + 1 ≤ bs.length) →
        (err' = 0#32 → pos' = pos + 1 ∧ univDecU8 (bs.drop pos) = some (v.toNat, bs.drop pos')) →
        Q (v, ()) m'

theorem univCurU8Spec_mono : SfSpecMono univCurU8Spec := by
  rintro ⟨c, ⟨⟩⟩ m Q1 Q2 _ _ ⟨buf, bs, pos, err, pad, R, hp, hf, hm, hk⟩ imp
  exact ⟨buf, bs, pos, err, pad, R, hp, hf, hm,
    fun v pos' err' m' h1 h2 h3 h4 => imp _ _ (hk v pos' err' m' h1 h2 h3 h4)⟩

theorem univ_cur_u8_wp (Γ : Env) :
    ∀ xs m Q X, univCurU8Spec xs m Q X → Func.wp Γ lk_sf_cur_u8.body xs m Q X := by
  rintro ⟨c, ⟨⟩⟩ m Q X ⟨buf, bs, pos, err, pad, R, hpos, hfit, hm, hk⟩
  refine lk_sf_cur_u8_wp Γ (c, ()) m Q X ⟨buf, BitVec.ofNat 64 bs.length, BitVec.ofNat 64 pos,
    err, pad, bytes buf bs ⋆ R,
    by unfold lkSfCursorMem; unfold sfCursorMem at hm; framecalc using hm,
    ?_⟩
  have huleIff : (BitVec.ofNat 64 bs.length).ule (BitVec.ofNat 64 pos) = true ↔
      bs.length ≤ pos := by
    unfold BitVec.ule; simp only [BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hfit, Nat.mod_eq_of_lt (by omega : pos < 2 ^ 64), decide_eq_true_eq]
  by_cases hbad : err ≠ 0#32 ∨ (BitVec.ofNat 64 bs.length).ule (BitVec.ofNat 64 pos) = true
  · rw [ite_eq_left hbad]
    intro m' hm'
    refine hk 0#32 pos 1#32 m' hpos
      (by unfold sfCursorMem; unfold lkSfCursorMem at hm'; framecalc using hm')
      ⟨fun h => absurd h (by decide), fun ⟨he, hlt⟩ => ?_⟩ (fun h => absurd h (by decide))
    rcases hbad with hne | hle
    · exact absurd he hne
    · have := huleIff.mp hle; omega
  · rw [ite_eq_right hbad]
    have ⟨hen, hln⟩ := not_or.mp hbad
    have he0 : err = 0#32 := Classical.not_not.mp hen
    have hlt : pos < bs.length := by
      have : ¬ bs.length ≤ pos := fun h => hln (huleIff.mpr h); omega
    obtain ⟨Rb, hmb⟩ := univ_bytes_cell8_at hlt (by omega) (m := m) (by framecalc using hm)
    refine ⟨(bs[pos]'hlt).toBitVec, Rb, hmb, fun m' hm' => ?_⟩
    have hadd : BitVec.ofNat 64 pos + 1#64 = BitVec.ofNat 64 (pos + 1) := by
      rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
    rw [hadd] at hm'
    refine hk ((bs[pos]'hlt).toBitVec.setWidth 32) (pos + 1) err m' (by omega)
      (by unfold sfCursorMem; unfold lkSfCursorMem at hm'; framecalc using hm')
      ⟨fun _ => ⟨he0, by omega⟩, fun _ => he0⟩ (fun _ => ⟨rfl, univDecU8_of_drop hlt⟩)

/-- Exact `∀ bs : List UInt8` cursor spec for `lk_sf_cur_u32`. -/
@[expose] def univCurU32Spec : Spec [i64] [i32] :=
  fun (c, ()) m Q _ =>
    ∃ (buf : BitVec 64) (bs : List UInt8) (pos : Nat) (err pad : BitVec 32)
      (R : Mem 64 → Prop),
      pos ≤ bs.length ∧ bs.length < 2 ^ 64 ∧
      (sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 pos) err pad ⋆
        bytes buf bs ⋆ R) m ∧
      ∀ (v : BitVec 32) (pos' : Nat) (err' : BitVec 32) (m' : Mem 64),
        pos' ≤ bs.length →
        (sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 pos') err' pad ⋆
          bytes buf bs ⋆ R) m' →
        (err' = 0#32 ↔ err = 0#32 ∧ pos + 4 ≤ bs.length) →
        (err' = 0#32 → pos' = pos + 4 ∧ univDecU32 (bs.drop pos) = some (v.toNat, bs.drop pos')) →
        Q (v, ()) m'

theorem univCurU32Spec_mono : SfSpecMono univCurU32Spec := by
  rintro ⟨c, ⟨⟩⟩ m Q1 Q2 _ _ ⟨buf, bs, pos, err, pad, R, hp, hf, hm, hk⟩ imp
  exact ⟨buf, bs, pos, err, pad, R, hp, hf, hm,
    fun v pos' err' m' h1 h2 h3 h4 => imp _ _ (hk v pos' err' m' h1 h2 h3 h4)⟩

theorem univ_bytes_cells4_at {base : BitVec 64} {bs : List UInt8} {pos : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hb : pos + 4 ≤ bs.length) (hfit : bs.length < 2 ^ 64)
    (hm : (bytes base bs ⋆ R) m) :
    ∃ Rb : Mem 64 → Prop,
      (cell (t := i8) (base + BitVec.ofNat 64 pos) (bs[pos]'(by omega)).toBitVec ⋆
       cell (t := i8) (base + (BitVec.ofNat 64 pos + 1#64)) (bs[pos + 1]'(by omega)).toBitVec ⋆
       cell (t := i8) (base + (BitVec.ofNat 64 pos + 2#64)) (bs[pos + 2]'(by omega)).toBitVec ⋆
       cell (t := i8) (base + (BitVec.ofNat 64 pos + 3#64)) (bs[pos + 3]'(by omega)).toBitVec ⋆
       Rb) m := by
  have hsp := univ_bytes_slice_of_bytes (pos := pos) (n := 4) hb (by omega) hm
  have h4 : (bs.drop pos).take 4 =
      [bs[pos]'(by omega), bs[pos + 1]'(by omega),
       bs[pos + 2]'(by omega), bs[pos + 3]'(by omega)] := by
    rw [List.drop_eq_getElem_cons (by omega), List.take_succ_cons,
      List.drop_eq_getElem_cons (by omega), List.take_succ_cons,
      List.drop_eq_getElem_cons (by omega), List.take_succ_cons,
      List.drop_eq_getElem_cons (by omega), List.take_succ_cons, List.take_zero]
  rw [h4] at hsp
  have s1 := univ_bytes_split_at (base + BitVec.ofNat 64 pos)
    [bs[pos]'(by omega), bs[pos + 1]'(by omega),
     bs[pos + 2]'(by omega), bs[pos + 3]'(by omega)] 1 (by simp) (by simp)
  have s2 := univ_bytes_split_at (base + BitVec.ofNat 64 pos + 1#64)
    [bs[pos + 1]'(by omega), bs[pos + 2]'(by omega), bs[pos + 3]'(by omega)] 1 (by simp) (by simp)
  have s3 := univ_bytes_split_at (base + BitVec.ofNat 64 pos + 1#64 + 1#64)
    [bs[pos + 2]'(by omega), bs[pos + 3]'(by omega)] 1 (by simp) (by simp)
  dsimp only [List.take, List.drop] at s1 s2 s3
  rw [s1, s2, s3] at hsp
  simp only [univ_bytes_singleton_eq_cell] at hsp
  have ha1 : base + BitVec.ofNat 64 pos + 1#64 = base + (BitVec.ofNat 64 pos + 1#64) :=
    BitVec.add_assoc _ _ _
  have ha2 : base + BitVec.ofNat 64 pos + 1#64 + 1#64 = base + (BitVec.ofNat 64 pos + 2#64) := by
    rw [BitVec.add_assoc, BitVec.add_assoc]; rfl
  have ha3 : base + BitVec.ofNat 64 pos + 1#64 + 1#64 + 1#64 =
      base + (BitVec.ofNat 64 pos + 3#64) := by
    rw [BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc]; rfl
  rw [ha3, ha2, ha1] at hsp
  exact ⟨_, by framecalc using hsp⟩

theorem univ_cur_u32_wp (Γ : Env) :
    ∀ xs m Q X, univCurU32Spec xs m Q X → Func.wp Γ lk_sf_cur_u32.body xs m Q X := by
  rintro ⟨c, ⟨⟩⟩ m Q X ⟨buf, bs, pos, err, pad, R, hpos, hfit, hm, hk⟩
  refine lk_sf_cur_u32_wp Γ (c, ()) m Q X ⟨buf, BitVec.ofNat 64 bs.length, BitVec.ofNat 64 pos,
    err, pad, bytes buf bs ⋆ R,
    by unfold lkSfCursorMem; unfold sfCursorMem at hm; framecalc using hm,
    ?_⟩
  have hult1 : (BitVec.ofNat 64 bs.length).ult (BitVec.ofNat 64 pos) = false := by
    unfold BitVec.ult; simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfit,
      Nat.mod_eq_of_lt (by omega : pos < 2 ^ 64), decide_eq_false_iff_not]; omega
  have hsub : BitVec.ofNat 64 bs.length - BitVec.ofNat 64 pos =
      BitVec.ofNat 64 (bs.length - pos) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp only [BitVec.toNat_ofNat]; omega)]
    simp only [BitVec.toNat_ofNat]; omega
  have hult2Iff : (BitVec.ofNat 64 bs.length - BitVec.ofNat 64 pos).ult 4#64 = true ↔
      bs.length - pos < 4 := by
    rw [hsub]; unfold BitVec.ult; simp only [BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : bs.length - pos < 2 ^ 64),
      show (4#64 : BitVec 64).toNat = 4 from rfl, decide_eq_true_eq]
  by_cases hbad : err ≠ 0#32 ∨ (BitVec.ofNat 64 bs.length).ult (BitVec.ofNat 64 pos) = true ∨
      (BitVec.ofNat 64 bs.length - BitVec.ofNat 64 pos).ult 4#64 = true
  · rw [ite_eq_left hbad]
    intro m' hm'
    refine hk 0#32 pos 1#32 m' hpos
      (by unfold sfCursorMem; unfold lkSfCursorMem at hm'; framecalc using hm')
      ⟨fun h => absurd h (by decide), fun ⟨he, h4⟩ => ?_⟩ (fun h => absurd h (by decide))
    rcases hbad with hne | h1 | h2
    · exact absurd he hne
    · rw [hult1] at h1; cases h1
    · have := hult2Iff.mp h2; omega
  · rw [ite_eq_right hbad]
    have ⟨hen, hrest⟩ := not_or.mp hbad
    have ⟨_, h2n⟩ := not_or.mp hrest
    have he0 : err = 0#32 := Classical.not_not.mp hen
    have hb4 : pos + 4 ≤ bs.length := by
      have : ¬ bs.length - pos < 4 := fun h => h2n (hult2Iff.mpr h); omega
    obtain ⟨Rb, hmb⟩ := univ_bytes_cells4_at hb4 hfit (m := m) (by framecalc using hm)
    refine ⟨_, _, _, _, Rb, hmb, fun m' hm' => ?_⟩
    have hadd : BitVec.ofNat 64 pos + 4#64 = BitVec.ofNat 64 (pos + 4) := by
      rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_add]
    rw [hadd] at hm'
    refine hk _ (pos + 4) err m' (by omega)
      (by unfold sfCursorMem; unfold lkSfCursorMem at hm'; framecalc using hm')
      ⟨fun _ => ⟨he0, hb4⟩, fun _ => he0⟩ (fun _ => ⟨rfl, univDecU32_of_drop hb4⟩)

/-- Exact `∀ bs : List UInt8` cursor spec for `lk_sf_cur_u64`. -/
@[expose] def univCurU64Spec : Spec [i64] [i64] :=
  fun (c, ()) m Q _ =>
    ∃ (buf : BitVec 64) (bs : List UInt8) (pos : Nat) (err pad : BitVec 32)
      (R : Mem 64 → Prop),
      pos ≤ bs.length ∧ bs.length < 2 ^ 64 ∧
      (sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 pos) err pad ⋆
        bytes buf bs ⋆ R) m ∧
      ∀ (v : BitVec 64) (pos' : Nat) (err' : BitVec 32) (m' : Mem 64),
        pos' ≤ bs.length →
        (sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 pos') err' pad ⋆
          bytes buf bs ⋆ R) m' →
        (err' = 0#32 ↔ err = 0#32 ∧ pos + 8 ≤ bs.length) →
        (err' = 0#32 → pos' = pos + 8 ∧ univDecU64 (bs.drop pos) = some (v.toNat, bs.drop pos')) →
        Q (v, ()) m'

theorem univCurU64Spec_mono : SfSpecMono univCurU64Spec := by
  rintro ⟨c, ⟨⟩⟩ m Q1 Q2 _ _ ⟨buf, bs, pos, err, pad, R, hp, hf, hm, hk⟩ imp
  exact ⟨buf, bs, pos, err, pad, R, hp, hf, hm,
    fun v pos' err' m' h1 h2 h3 h4 => imp _ _ (hk v pos' err' m' h1 h2 h3 h4)⟩

theorem univ_bytes_cells8_at {base : BitVec 64} {bs : List UInt8} {pos : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hb : pos + 8 ≤ bs.length) (hfit : bs.length < 2 ^ 64)
    (hm : (bytes base bs ⋆ R) m) :
    ∃ Rb : Mem 64 → Prop,
      (cell (t := i8) (base + BitVec.ofNat 64 pos) (bs[pos]'(by omega)).toBitVec ⋆
       cell (t := i8) (base + (BitVec.ofNat 64 pos + 1#64)) (bs[pos + 1]'(by omega)).toBitVec ⋆
       cell (t := i8) (base + (BitVec.ofNat 64 pos + 2#64)) (bs[pos + 2]'(by omega)).toBitVec ⋆
       cell (t := i8) (base + (BitVec.ofNat 64 pos + 3#64)) (bs[pos + 3]'(by omega)).toBitVec ⋆
       cell (t := i8) (base + (BitVec.ofNat 64 pos + 4#64)) (bs[pos + 4]'(by omega)).toBitVec ⋆
       cell (t := i8) (base + (BitVec.ofNat 64 pos + 5#64)) (bs[pos + 5]'(by omega)).toBitVec ⋆
       cell (t := i8) (base + (BitVec.ofNat 64 pos + 6#64)) (bs[pos + 6]'(by omega)).toBitVec ⋆
       cell (t := i8) (base + (BitVec.ofNat 64 pos + 7#64)) (bs[pos + 7]'(by omega)).toBitVec ⋆
       Rb) m := by
  have hsp := univ_bytes_slice_of_bytes (pos := pos) (n := 8) hb (by omega) hm
  have h8 : (bs.drop pos).take 8 =
      [bs[pos]'(by omega), bs[pos + 1]'(by omega), bs[pos + 2]'(by omega), bs[pos + 3]'(by omega),
       bs[pos + 4]'(by omega), bs[pos + 5]'(by omega), bs[pos + 6]'(by omega),
       bs[pos + 7]'(by omega)] := by
    rw [List.drop_eq_getElem_cons (by omega), List.take_succ_cons,
      List.drop_eq_getElem_cons (by omega), List.take_succ_cons,
      List.drop_eq_getElem_cons (by omega), List.take_succ_cons,
      List.drop_eq_getElem_cons (by omega), List.take_succ_cons,
      List.drop_eq_getElem_cons (by omega), List.take_succ_cons,
      List.drop_eq_getElem_cons (by omega), List.take_succ_cons,
      List.drop_eq_getElem_cons (by omega), List.take_succ_cons,
      List.drop_eq_getElem_cons (by omega), List.take_succ_cons, List.take_zero]
  rw [h8] at hsp
  have hsplit1 : ∀ (a : BitVec 64) (b : UInt8) (rs : List UInt8),
      rs.length + 1 ≤ 2 ^ 64 →
      bytes a (b :: rs) = (cell (t := i8) a b.toBitVec ⋆ bytes (a + 1#64) rs) := by
    intro a b rs hf
    have e := univ_bytes_split_at a (b :: rs) 1 (by simp) (by simp; omega)
    dsimp only [List.take, List.drop] at e
    rw [univ_bytes_singleton_eq_cell] at e; exact e
  rw [hsplit1 _ _ _ (by simp), hsplit1 _ _ _ (by simp), hsplit1 _ _ _ (by simp),
    hsplit1 _ _ _ (by simp), hsplit1 _ _ _ (by simp), hsplit1 _ _ _ (by simp),
    hsplit1 _ _ _ (by simp), univ_bytes_singleton_eq_cell] at hsp
  have ha1 : base + BitVec.ofNat 64 pos + 1#64 = base + (BitVec.ofNat 64 pos + 1#64) :=
    BitVec.add_assoc _ _ _
  have ha2 : base + (BitVec.ofNat 64 pos + 1#64) + 1#64 = base + (BitVec.ofNat 64 pos + 2#64) := by
    rw [BitVec.add_assoc, BitVec.add_assoc]; rfl
  have ha3 : base + (BitVec.ofNat 64 pos + 2#64) + 1#64 = base + (BitVec.ofNat 64 pos + 3#64) := by
    rw [BitVec.add_assoc, BitVec.add_assoc]; rfl
  have ha4 : base + (BitVec.ofNat 64 pos + 3#64) + 1#64 = base + (BitVec.ofNat 64 pos + 4#64) := by
    rw [BitVec.add_assoc, BitVec.add_assoc]; rfl
  have ha5 : base + (BitVec.ofNat 64 pos + 4#64) + 1#64 = base + (BitVec.ofNat 64 pos + 5#64) := by
    rw [BitVec.add_assoc, BitVec.add_assoc]; rfl
  have ha6 : base + (BitVec.ofNat 64 pos + 5#64) + 1#64 = base + (BitVec.ofNat 64 pos + 6#64) := by
    rw [BitVec.add_assoc, BitVec.add_assoc]; rfl
  have ha7 : base + (BitVec.ofNat 64 pos + 6#64) + 1#64 = base + (BitVec.ofNat 64 pos + 7#64) := by
    rw [BitVec.add_assoc, BitVec.add_assoc]; rfl
  rw [ha1, ha2, ha3, ha4, ha5, ha6, ha7] at hsp
  exact ⟨_, by framecalc using hsp⟩

theorem univ_cur_u64_wp (Γ : Env) :
    ∀ xs m Q X, univCurU64Spec xs m Q X → Func.wp Γ lk_sf_cur_u64.body xs m Q X := by
  rintro ⟨c, ⟨⟩⟩ m Q X ⟨buf, bs, pos, err, pad, R, hpos, hfit, hm, hk⟩
  refine lk_sf_cur_u64_wp Γ (c, ()) m Q X ⟨buf, BitVec.ofNat 64 bs.length, BitVec.ofNat 64 pos,
    err, pad, bytes buf bs ⋆ R,
    by unfold lkSfCursorMem; unfold sfCursorMem at hm; framecalc using hm,
    ?_⟩
  have hult1 : (BitVec.ofNat 64 bs.length).ult (BitVec.ofNat 64 pos) = false := by
    unfold BitVec.ult; simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfit,
      Nat.mod_eq_of_lt (by omega : pos < 2 ^ 64), decide_eq_false_iff_not]; omega
  have hsub : BitVec.ofNat 64 bs.length - BitVec.ofNat 64 pos =
      BitVec.ofNat 64 (bs.length - pos) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp only [BitVec.toNat_ofNat]; omega)]
    simp only [BitVec.toNat_ofNat]; omega
  have hult2Iff : (BitVec.ofNat 64 bs.length - BitVec.ofNat 64 pos).ult 8#64 = true ↔
      bs.length - pos < 8 := by
    rw [hsub]; unfold BitVec.ult; simp only [BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : bs.length - pos < 2 ^ 64),
      show (8#64 : BitVec 64).toNat = 8 from rfl, decide_eq_true_eq]
  by_cases hbad : err ≠ 0#32 ∨ (BitVec.ofNat 64 bs.length).ult (BitVec.ofNat 64 pos) = true ∨
      (BitVec.ofNat 64 bs.length - BitVec.ofNat 64 pos).ult 8#64 = true
  · rw [ite_eq_left hbad]
    intro m' hm'
    refine hk 0#64 pos 1#32 m' hpos
      (by unfold sfCursorMem; unfold lkSfCursorMem at hm'; framecalc using hm')
      ⟨fun h => absurd h (by decide), fun ⟨he, h8⟩ => ?_⟩ (fun h => absurd h (by decide))
    rcases hbad with hne | h1 | h2
    · exact absurd he hne
    · rw [hult1] at h1; cases h1
    · have := hult2Iff.mp h2; omega
  · rw [ite_eq_right hbad]
    have ⟨hen, hrest⟩ := not_or.mp hbad
    have ⟨_, h2n⟩ := not_or.mp hrest
    have he0 : err = 0#32 := Classical.not_not.mp hen
    have hb8 : pos + 8 ≤ bs.length := by
      have : ¬ bs.length - pos < 8 := fun h => h2n (hult2Iff.mpr h); omega
    obtain ⟨Rb, hmb⟩ := univ_bytes_cells8_at hb8 hfit (m := m) (by framecalc using hm)
    refine ⟨_, _, _, _, _, _, _, _, Rb, hmb, fun m' hm' => ?_⟩
    have hadd : BitVec.ofNat 64 pos + 8#64 = BitVec.ofNat 64 (pos + 8) := by
      rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]
    rw [hadd] at hm'
    refine hk _ (pos + 8) err m' (by omega)
      (by unfold sfCursorMem; unfold lkSfCursorMem at hm'; framecalc using hm')
      ⟨fun _ => ⟨he0, hb8⟩, fun _ => he0⟩ (fun _ => ⟨rfl, univDecU64_of_drop hb8⟩)


theorem optRawArray64_unpack_pos {M : DecodeModel} {st : M.St} {ptr : BitVec 64}
    {xs : List (BitVec 64)} {tok : Option M.RawTok} {R : Mem 64 → Prop} {m : Mem 64}
    (hpos : 0 < xs.length) (hm : (optRawArray64 M st ptr xs tok ⋆ R) m) :
    ∃ t, tok = some t ∧ ptr ≠ 0#64 ∧ M.rawLive st ptr (xs.length * 8) t ∧
      (array64 ptr xs ⋆ M.rawSlack ptr (xs.length * 8) t ⋆ R) m := by
  unfold optRawArray64 at hm
  rw [ite_eq_right (by omega : ¬ xs.length = 0)] at hm
  cases tok with
  | none =>
    rcases sep_iff.mp hm with ⟨_, _, _, _, hf, _⟩; exact False.elim hf
  | some t =>
    rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, ⟨hne, hlive, hsp⟩, hR⟩
    exact ⟨t, rfl, hne, hlive, by
      have hcomb : ((array64 ptr xs ⋆ M.rawSlack ptr (xs.length * 8) t) ⋆ R) m :=
        sep_iff.mpr ⟨m1, m2, hu, hd, hsp, hR⟩
      framecalc using hcomb⟩

theorem optRawArray64_pack_pos {M : DecodeModel} {st : M.St} {ptr : BitVec 64}
    {xs : List (BitVec 64)} {t : M.RawTok} {R : Mem 64 → Prop} {m : Mem 64}
    (hpos : 0 < xs.length) (hne : ptr ≠ 0#64) (hlive : M.rawLive st ptr (xs.length * 8) t)
    (hm : (array64 ptr xs ⋆ M.rawSlack ptr (xs.length * 8) t ⋆ R) m) :
    (optRawArray64 M st ptr xs (some t) ⋆ R) m := by
  unfold optRawArray64
  rw [ite_eq_right (by omega : ¬ xs.length = 0)]
  have hsep : ((array64 ptr xs ⋆ M.rawSlack ptr (xs.length * 8) t) ⋆ R) m := by framecalc using hm
  exact sep_mono (fun _ h => ⟨hne, hlive, h⟩) hsep

end

#assert_std3 univMagicLksf
#assert_std3 univMagicLkmv
#assert_std3 univNoIdx
#assert_std3 univDecU8
#assert_std3 univDecU32
#assert_std3 univDecU64
#assert_std3 univDecBytesExact
#assert_std3 univDecString
#assert_std3 univDecIdxListAux
#assert_std3 univDecIdxList
#assert_std3 univDecNamesAux
#assert_std3 univDecLevelsAux
#assert_std3 univDecBinderInfo
#assert_std3 univDecLimbsAux
#assert_std3 univLimbsToNat
#assert_std3 univDecExprOne
#assert_std3 univDecExprsAux
#assert_std3 univDecHints
#assert_std3 univDecSafetyClamp
#assert_std3 univDecQuotKindClamp
#assert_std3 univDecCval
#assert_std3 univDecCtorsAux
#assert_std3 univDecIndType
#assert_std3 univDecIndTypesAux
#assert_std3 univDecDeclOne
#assert_std3 univDecDeclsAux
#assert_std3 univDecodeFilePure
#assert_std3 univOptTableGet
#assert_std3 UnivPinSpec
#assert_std3 UnivModeVBlob
#assert_std3 univDecPinOne
#assert_std3 univDecPinsAux
#assert_std3 univDecModeVSpec
#assert_std3 univDecodeModeVBlobPure
#assert_std3 univDecU8_of_drop
#assert_std3 univDecU32_of_drop
#assert_std3 univDecU64_of_drop
#assert_std3 univDecBytesExact_of_drop
#assert_std3 univDecIdxListAux_step_back
#assert_std3 Bag
#assert_std3 bagEmpty
#assert_std3 bagSingle
#assert_std3 bagAdd
#assert_std3 bagOfNzList
#assert_std3 bagAdd_comm
#assert_std3 bagAdd_assoc
#assert_std3 bagAdd_empty_left
#assert_std3 bagAdd_empty_right
#assert_std3 bagSingle_pos
#assert_std3 bagAdd_pos_left
#assert_std3 bagAdd_pos_right
#assert_std3 bagOfNzList_replicate_zero
#assert_std3 bagOfNzList_pos_of_getElem
#assert_std3 bagOfNzList_set_zero
#assert_std3 bagOfNzList_clear_nz
#assert_std3 LkDecVal
#assert_std3 LkDecScalarVal
#assert_std3 LkDecListConsStep
#assert_std3 DecodeModel
#assert_std3 DecodeModel.PreservesRoots
#assert_std3 DecodeModel.PreservesRootsExcept
#assert_std3 DecodeModel.PreservesRoots.refl
#assert_std3 DecodeModel.PreservesRoots.trans
#assert_std3 DecodeModel.PreservesRoots.mono
#assert_std3 DecodeModel.PreservesRoots.of_add_left
#assert_std3 DecodeModel.PreservesRoots.of_add_right
#assert_std3 DecodeModel.PreservesRootsExcept.mono
#assert_std3 DecodeModel.denStr
#assert_std3 DecodeModel.denNat
#assert_std3 DecodeModel.denName
#assert_std3 DecodeModel.denLevel
#assert_std3 DecodeModel.denExpr
#assert_std3 DecodeModel.denDecl
#assert_std3 DecodeModel.denCinfo
#assert_std3 TableDen
#assert_std3 TableDen.init
#assert_std3 TableDen.preserve
#assert_std3 TableDen.push
#assert_std3 optRawArray64
#assert_std3 optRawArray64_preserve
#assert_std3 mheapMallocObjSpec
#assert_std3 mheapFreeObjSpec
#assert_std3 lkIncObjSpec
#assert_std3 lkDecObjSpec
#assert_std3 univUtf8Len
#assert_std3 lkAllocStringObjSpec
#assert_std3 lkNatFromU64ObjSpec
#assert_std3 lkAllocMpzLimbsObjSpec
#assert_std3 lkRhRegularObjSpec
#assert_std3 lkConstScalarSpec
#assert_std3 lkCtor1ObjSpec
#assert_std3 lkCtor2ObjSpec
#assert_std3 lkCtor3ObjSpec
#assert_std3 lkCtor1U32ObjSpec
#assert_std3 lkCtor3U32ObjSpec
#assert_std3 lkCtor4U32ObjSpec
#assert_std3 lkDefnValMkObjSpec
#assert_std3 lkCtor5ObjSpec
#assert_std3 lkInductValFinishObjSpec
#assert_std3 lkCtorValSetUnsafeObjSpec
#assert_std3 DecodeBaseSpecs
#assert_std3 DecodeModeVSpecs
#assert_std3 mheapMallocObjSpec_mono
#assert_std3 mheapFreeObjSpec_mono
#assert_std3 lkIncObjSpec_mono
#assert_std3 lkDecObjSpec_mono
#assert_std3 lkAllocStringObjSpec_mono
#assert_std3 lkNatFromU64ObjSpec_mono
#assert_std3 lkAllocMpzLimbsObjSpec_mono
#assert_std3 lkRhRegularObjSpec_mono
#assert_std3 lkConstScalarSpec_mono
#assert_std3 sf_wp_call_scalar
#assert_std3 univ_wp_load_cell64
#assert_std3 lkCtor1ObjSpec_mono
#assert_std3 lkCtor2ObjSpec_mono
#assert_std3 lkCtor3ObjSpec_mono
#assert_std3 lkCtor1U32ObjSpec_mono
#assert_std3 lkCtor3U32ObjSpec_mono
#assert_std3 lkCtor4U32ObjSpec_mono
#assert_std3 lkDefnValMkObjSpec_mono
#assert_std3 lkCtor5ObjSpec_mono
#assert_std3 lkInductValFinishObjSpec_mono
#assert_std3 lkCtorValSetUnsafeObjSpec_mono
#assert_std3 univ_bytes_singleton_eq_cell
#assert_std3 univ_bytes_split_at
#assert_std3 univ_bytes_slice_of_bytes
#assert_std3 univ_bytes_cell8_at
#assert_std3 univ_array64_split_idx
#assert_std3 univ_array64_cell_at
#assert_std3 univ_array64_set_at
#assert_std3 univ_region_to_array64
#assert_std3 univ_array64_to_region
#assert_std3 univCurU8Spec
#assert_std3 univCurU8Spec_mono
#assert_std3 univ_cur_u8_wp
#assert_std3 univCurU32Spec
#assert_std3 univCurU32Spec_mono
#assert_std3 univ_bytes_cells4_at
#assert_std3 univ_cur_u32_wp
#assert_std3 univCurU64Spec
#assert_std3 univCurU64Spec_mono
#assert_std3 univ_bytes_cells8_at
#assert_std3 univ_cur_u64_wp
#assert_std3 optRawArray64_unpack_pos
#assert_std3 optRawArray64_pack_pos

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeHelpersWp
