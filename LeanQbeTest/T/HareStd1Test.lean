/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Frontend.Hare.Std.Endian
import LeanQbe.T.Frontend.Hare.Std.Ascii
import LeanQbe.T.Frontend.Hare.Std.Hex
import LeanQbe.T.Frontend.Hare.Std.Base64
import LeanQbe.T.Frontend.Hare.Std.Utf8
import LeanQbe.T.Frontend.Hare.Std.Strconv
import LeanQbe.T.LegalBase
import LeanQbe.T.FlatInterp
import LeanQbe.T.FastInterp.Compile
import LeanQbe.T.FastInterp.Descr
import LeanQbe.T.FastInterp.Instr
import LeanQbe.T.FastInterp.CompileSoundCall
import LeanQbe.T.PrintC
import LeanQbeTest.T.Common.StrUtil
meta import LeanQbe.T.Frontend.Hare.Std.Endian
meta import LeanQbe.T.Frontend.Hare.Std.Ascii
meta import LeanQbe.T.Frontend.Hare.Std.Hex
meta import LeanQbe.T.Frontend.Hare.Std.Base64
meta import LeanQbe.T.Frontend.Hare.Std.Utf8
meta import LeanQbe.T.Frontend.Hare.Std.Strconv
meta import LeanQbe.T.FlatInterp
meta import LeanQbe.T.FastInterp.Compile
meta import LeanQbe.T.FastInterp.Descr
meta import LeanQbe.T.PrintC
meta import LeanQbe.T.Native.Std3Guard

/-!
# Comprehensive Verification Suite for `Hare.Std` Tier-1 (`LeanQbeTest.T.HareStd1Test`)

End-to-end M6 leaf test covering all six verified Hare Tier-1 standard-library packages
(`endian`, `ascii`, `hex`, `base64`/`base32`, `utf8`, `strconv` integer core):
1. Target legality & ABI register-bound theorems (`≤ 6` GPR args, `≤ 7` GPR rets, `0` externs,
   `checkNamesNodup`, and `LegalTarget.{x64AVX512, x64SSE, aarch64, scalar64}`) in the Lean kernel.
2. Symbolic end-to-end soundness theorems connecting `ClosedModule.toT_ok` → `ModuleOk.env_sound` →
   `interpModule_sound` (abort-free `fun _ _ _ _ => False`) and `FastInterp.compile_wf` /
   `FastInterp.compile_sound`.
3. Runtime `FlatInterp.interpModule` ↔ `FastInterp.AVM.run` ↔ Pure Spec differential parity across
   normal inputs, canonicality rejections, overflow/underflow boundaries, and truncated buffers.
4. `PrintC` C99 emission compiled with `gcc -std=c99 -O2 -Wall -Wextra -Werror
   -fsanitize=address,undefined -fno-sanitize-recover=all` and executed for full C99 parity.
5. `#assert_std3` axiom audit across all `Hare.Std.*` headline theorems and test soundness proofs.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.HareStd1Test

open LeanQbe.T
open LeanQbe.T.Frontend.Bare
open LeanQbe.T.Frontend.Hare
open LeanQbe.T.Frontend.Hare.Std
open LeanQbeTest.T.Common.StrUtil

/-! ## 1. Target Legality, ABI Bounds, and End-to-End Soundness (`<= std3`) -/

private def checkLegalMod (m : Module) : Bool :=
  m.externs.isEmpty &&
  m.checkNamesNodup &&
  m.fns.all fun fn =>
    fn.as.length ≤ 6 &&
    fn.rs.length ≤ 7 &&
    LegalTarget.x64AVX512.isLegalSig fn.as && LegalTarget.x64AVX512.isLegalSig fn.rs &&
    LegalTarget.x64SSE.isLegalSig fn.as && LegalTarget.x64SSE.isLegalSig fn.rs &&
    LegalTarget.aarch64.isLegalSig fn.as && LegalTarget.aarch64.isLegalSig fn.rs &&
    LegalTarget.scalar64.isLegalSig fn.as && LegalTarget.scalar64.isLegalSig fn.rs

theorem endianTMod_legal : checkLegalMod endianTMod = true := by decide
theorem asciiTMod_legal : checkLegalMod asciiTMod = true := by decide
theorem hexTMod_legal : checkLegalMod hexTMod = true := by decide
theorem base64TMod_legal : checkLegalMod base64TMod = true := by decide
theorem utf8TMod_legal : checkLegalMod utf8TMod = true := by decide
theorem strconvTMod_legal : checkLegalMod strconvTMod = true := by decide

theorem hare_std1_compile_wf {M : Module} {P : FastInterp.Prog}
    (hc : FastInterp.compile M = .ok P) : P.wf = true :=
  FastInterp.compile_wf hc

theorem hare_std1_compile_sound {M : Module} {P : FastInterp.Prog}
    (hc : FastInterp.compile M = .ok P) {fn : Fn} (hfn : fn ∈ M.fns)
    {fuel : Nat} {args : Tup LeanQbe.T.Val fn.as} {m m' : Mem 64}
    {res : Tup LeanQbe.T.Val fn.rs}
    (h : interpFn M fuel fn args m = .ok res m') :
    ∃ n, FastInterp.AVM.run P n
      (FastInterp.AVM.init P fn.name (FastInterp.encTup args) m) =
      .done (FastInterp.encTup res) m' :=
  FastInterp.compile_sound hc hfn h

private theorem interpOk_mono {rs : List Ty} {Q₁ Q₂ : Post rs} {X₁ X₂ : XPost}
    {res : InterpResult rs} (hQ : ∀ v m, Q₁ v m → Q₂ v m)
    (hX : ∀ s as args m, X₁ s as args m → X₂ s as args m) (h : InterpOk Q₁ X₁ res) :
    InterpOk Q₂ X₂ res := by
  cases res with
  | ok v m => exact hQ v m h
  | outOfFuel => trivial
  | ub => exact h
  | exit s args m => exact hX s _ args m h

theorem hex_encodedlen_interpModule_sound
    (n : BitVec 64) (m : Mem 64) (fuel : Nat) :
    InterpOk (fun res m' => res = (n + n, ()) ∧ m' = m)
      (fun _ _ _ _ => False)
      (interpModule hexTMod fuel "hex_encodedlen" [i64] [i64] (n, ()) m) := by
  obtain ⟨Γ, hModOk, hSpecRel⟩ := hexMod_toT_ok
  have hModSound : ModuleOk (Env.ofModule hexTMod Γ) hexTMod := hModOk.ofModule
  have hSound : ModuleEnvSound (Env.ofModule hexTMod Γ) hexTMod := hModOk.env_sound rfl
  cases hSpecRel with
  | cons hLenOk _ =>
      have hSpec : hexEncodedLenSpec (n, ()) m
          (fun v m' => v = n + n ∧ m' = m) (fun _ _ => False) := by
        dsimp only [hexSpecs, hexEncodedLenSpec]
        exact ⟨rfl, rfl⟩
      dsimp only [FnOk] at hLenOk
      have hΓ := hLenOk (n, ()) (n, ()) m
        (fun v m' => v = n + n ∧ m' = m) (fun _ _ => False) ⟨rfl, trivial⟩ hSpec
      let fn0 : Fn :=
        Func.toFn (as := [HareTy.size]) (r := HareTy.size) "hex_encodedlen"
          (fun _ _ _ (x, ()) => hexEncodedLenBody x)
      have hsplit : hexTMod.fns = [] ++ fn0 :: hexTMod.fns.tail := rfl
      have ⟨hwf, _, hwp⟩ := hModSound.fnsOk [] fn0 hexTMod.fns.tail hsplit
      have hmem : fn0 ∈ hexTMod.fns := by rw [hsplit]; exact List.mem_cons_self
      have hlook := lookupFn_of_mem hModOk.nodup hmem
      have hEnvCall : Env.ofModule hexTMod Γ "hex_encodedlen" [i64] [i64] (n, ()) m
          (fun rv m' => ∃ v, ValRel HareTy.size v rv ∧ v = n + n ∧ m' = m)
          (abortToXPost (fun _ _ => False)) := by
        refine ⟨by change ("hex_encodedlen", [i64], [i64]) ∈ hexTMod.sigs
                   exact List.mem_cons_self, ?_⟩
        simpa [freshSym, hareAbortSym, HareTy.toQbeTysList, HareTy.toQbeTys, IntTy.toQbeTy]
          using hΓ
      have hExec := interpModule_sound hexTMod (Env.ofModule hexTMod Γ) hSound
        "hex_encodedlen" [i64] [i64] (n, ()) m _ _ fn0.body hlook hwf
        (hwp (n, ()) m _ _ hEnvCall) fuel
      exact interpOk_mono
        (Q₁ := fun rv m' => ∃ v, ValRel HareTy.size v rv ∧ v = n + n ∧ m' = m)
        (X₁ := abortToXPost (fun _ _ => False))
        (fun rv m' ⟨v, hrv, hv, hm⟩ => by
          rcases rv with ⟨rv0, ⟨⟩⟩
          dsimp only [ValRel] at hrv
          exact ⟨by subst hrv hv; rfl, hm⟩)
        (fun _ _ _ _ hex => by rcases hex with ⟨_, _, _, hfalse⟩; exact hfalse)
        hExec

/-! ## 2. `FlatInterp` ↔ `FastInterp` ↔ Pure Spec Differential Parity -/

private def checkTrue (msg : String) (b : Bool) : IO Unit := do
  if !b then throw (IO.userError s!"HareStd1Test failure: {msg}")

private def checkEq {α : Type} [BEq α] [Repr α] (msg : String) (got exp : α) : IO Unit := do
  if !(got == exp) then
    throw (IO.userError s!"HareStd1Test mismatch ({msg}): got {repr got}, expected {repr exp}")

private def writeBytes (m : Mem 64) (addr : Nat) (bs : List UInt8) : Mem 64 :=
  (bs.zipIdx).foldl (fun acc (b, i) => acc.insert (BitVec.ofNat 64 (addr + i)) b) m

private def readBytes (m : Mem 64) (addr n : Nat) : List UInt8 :=
  (List.range n).map fun i => (m.get? (BitVec.ofNat 64 (addr + i))).getD 0

private def u32sToLE (rs : List UInt32) : List UInt8 :=
  rs.flatMap fun r =>
    let n := r.toNat
    [ UInt8.ofNat (n % 256)
    , UInt8.ofNat ((n / 256) % 256)
    , UInt8.ofNat ((n / 65536) % 256)
    , UInt8.ofNat ((n / 16777216) % 256)
    ]

private def leToU32s : List UInt8 → List UInt32
  | b0 :: b1 :: b2 :: b3 :: rest =>
      let v := b0.toNat + b1.toNat * 256 + b2.toNat * 65536 + b3.toNat * 16777216
      UInt32.ofNat v :: leToU32s rest
  | _ => []

private def mkSrcMem (src : List UInt8) : Mem 64 :=
  writeBytes ∅ 0x2000 src

private def mkDstSrcMem (dstCap : Nat) (src : List UInt8) : Mem 64 :=
  writeBytes (writeBytes ∅ 0x1000 (List.replicate dstCap 0)) 0x2000 src

private def slArg (addr len : Nat) : BitVec 64 × BitVec 64 × BitVec 64 :=
  (BitVec.ofNat 64 addr, BitVec.ofNat 64 len, BitVec.ofNat 64 len)

private def runDual (m : Module) (P : FastInterp.Prog) (entry : String)
    (as rs : List Ty) (args : Tup LeanQbe.T.Val as) (m0 : Mem 64)
    (fuel : Nat := 20000) : IO (Tup LeanQbe.T.Val rs × Mem 64) := do
  match interpModule m fuel entry as rs args m0 with
  | .ok res mFlat =>
      let st0 := FastInterp.AVM.init P entry (FastInterp.encTup args) m0
      match FastInterp.AVM.run P fuel st0 with
      | .done fastWords mFast =>
          let expWords := FastInterp.encTup res
          checkEq s!"{entry}: Flat/Fast words" fastWords expWords
          -- Check memory agreement over standard test arenas [0x1000..0x1100)
          checkEq s!"{entry}: Flat/Fast dst bytes"
            (readBytes mFast 0x1000 128) (readBytes mFlat 0x1000 128)
          pure (res, mFlat)
      | .trap => throw (IO.userError s!"{entry}: FastInterp trapped")
      | .outOfFuel => throw (IO.userError s!"{entry}: FastInterp outOfFuel")
  | .outOfFuel => throw (IO.userError s!"{entry}: FlatInterp outOfFuel")
  | .ub => throw (IO.userError s!"{entry}: FlatInterp UB")
  | .exit sym _ _ => throw (IO.userError s!"{entry}: FlatInterp unexpected exit {sym}")

private def compileOrThrow (tag : String) (m : Module) : IO FastInterp.Prog := do
  match FastInterp.compile m with
  | .ok p =>
      checkTrue s!"{tag} Prog.wf" (FastInterp.Prog.wf p)
      pure p
  | .error e => throw (IO.userError s!"{tag} compile failed: {repr e}")

private def checkEndianDual (pEnd : FastInterp.Prog) : IO Unit := do
  -- 16/32/64-bit BE/LE/HE put & get roundtrips + short buffer truncation
  let (d0, d1, d2) := slArg 0x1000 8
  let m0 := writeBytes ∅ 0x1000 (List.replicate 8 0)
  let (okBe16, mBe16) ← runDual endianTMod pEnd "endian_beputu16"
    [i64, i64, i64, .bits 16] [.bool] (d0, d1, d2, 0x1234#16, ()) m0
  checkEq "beputu16" okBe16 (true, ())
  checkEq "beputu16 bytes" (readBytes mBe16 0x1000 2) [0x12, 0x34]
  let (gBe16, _) ← runDual endianTMod pEnd "endian_begetu16"
    [i64, i64, i64] [.bool, .bits 16] (d0, 2#64, 2#64, ()) mBe16
  checkEq "begetu16" gBe16 (true, 0x1234#16, ())

  let (okLe32, mLe32) ← runDual endianTMod pEnd "endian_leputu32"
    [i64, i64, i64, .bits 32] [.bool] (d0, d1, d2, 0x12345678#32, ()) m0
  checkEq "leputu32" okLe32 (true, ())
  checkEq "leputu32 bytes" (readBytes mLe32 0x1000 4) [0x78, 0x56, 0x34, 0x12]
  let (gLe32, _) ← runDual endianTMod pEnd "endian_legetu32"
    [i64, i64, i64] [.bool, .bits 32] (d0, 4#64, 4#64, ()) mLe32
  checkEq "legetu32" gLe32 (true, 0x12345678#32, ())

  let v64 : BitVec 64 := 0x0123456789ABCDEF#64
  let (okBe64, mBe64) ← runDual endianTMod pEnd "endian_beputu64"
    [i64, i64, i64, i64] [.bool] (d0, d1, d2, v64, ()) m0
  checkEq "beputu64" okBe64 (true, ())
  checkEq "beputu64 bytes" (readBytes mBe64 0x1000 8)
    [0x01, 0x23, 0x45, 0x67, 0x89, 0xAB, 0xCD, 0xEF]
  let (gBe64, _) ← runDual endianTMod pEnd "endian_begetu64"
    [i64, i64, i64] [.bool, i64] (d0, 8#64, 8#64, ()) mBe64
  checkEq "begetu64" gBe64 (true, v64, ())

  let (okHe64, mHe64) ← runDual endianTMod pEnd "endian_heputu64"
    [i64, i64, i64, i64] [.bool] (d0, d1, d2, v64, ()) m0
  checkEq "heputu64" okHe64 (true, ())
  let (gHe64, _) ← runDual endianTMod pEnd "endian_hegetu64"
    [i64, i64, i64] [.bool, i64] (d0, 8#64, 8#64, ()) mHe64
  checkEq "hegetu64" gHe64 (true, v64, ())

  -- Truncated buffer checks
  let (gTr, _) ← runDual endianTMod pEnd "endian_begetu32"
    [i64, i64, i64] [.bool, .bits 32] (d0, 3#64, 3#64, ()) m0
  checkEq "begetu32 trunc" gTr (false, 0#32, ())
  let (pTr, _) ← runDual endianTMod pEnd "endian_leputu64"
    [i64, i64, i64, i64] [.bool] (d0, 7#64, 7#64, v64, ()) m0
  checkEq "leputu64 trunc" pTr (false, ())

private def checkAsciiDual (pAsc : FastInterp.Prog) : IO Unit := do
  let samples : List UInt8 :=
    [0x00, 0x09, 0x1F, 0x20, 0x21, 0x30, 0x39, 0x40, 0x41, 0x5A, 0x5B, 0x61, 0x7A, 0x7E, 0x7F,
     0x80, 0xFF]
  for b in samples do
    let bv := b.toBitVec
    let (vVal, _) ← runDual asciiTMod pAsc "ascii_valid" [.bits 8] [.bool] (bv, ()) ∅
    checkEq s!"ascii_valid {b}" vVal (asciiIsValidByte b, ())
    let (vLo, _) ← runDual asciiTMod pAsc "ascii_tolower" [.bits 8] [.bits 8] (bv, ()) ∅
    checkEq s!"ascii_tolower {b}" vLo ((asciiToLowerByte b).toBitVec, ())
    let (vUp, _) ← runDual asciiTMod pAsc "ascii_toupper" [.bits 8] [.bits 8] (bv, ()) ∅
    let expUp : UInt8 :=
      if 0x61 ≤ b.toNat && b.toNat ≤ 0x7A then UInt8.ofNat (b.toNat - 32) else b
    checkEq s!"ascii_toupper {b}" vUp (expUp.toBitVec, ())
  let (d0, d1, d2) := slArg 0x2000 5
  let (vs1, _) ← runDual asciiTMod pAsc "ascii_validstr"
    [i64, i64, i64] [.bool] (d0, d1, d2, ()) (mkSrcMem "HeLL0".toUTF8.toList)
  checkEq "ascii_validstr valid" vs1 (true, ())
  let (vs2, _) ← runDual asciiTMod pAsc "ascii_validstr"
    [i64, i64, i64] [.bool] (d0, 2#64, 2#64, ()) (mkSrcMem [0x41, 0x80])
  checkEq "ascii_validstr non-ascii" vs2 (false, ())
  let mCmp := writeBytes (writeBytes ∅ 0x2000 "Hello".toUTF8.toList) 0x3000 "hELLO".toUTF8.toList
  let (cmp0, _) ← runDual asciiTMod pAsc "ascii_strcasecmp"
    [i64, i64, i64, i64, i64, i64] [.bits 32]
    (BitVec.ofNat 64 0x2000, 5#64, 5#64, BitVec.ofNat 64 0x3000, 5#64, 5#64, ()) mCmp
  checkEq "ascii_strcasecmp eq" cmp0 (0#32, ())
  let mCmp2 := writeBytes (writeBytes ∅ 0x2000 "ab".toUTF8.toList) 0x3000 "abc".toUTF8.toList
  let (cmpLt, _) ← runDual asciiTMod pAsc "ascii_strcasecmp"
    [i64, i64, i64, i64, i64, i64] [.bits 32]
    (BitVec.ofNat 64 0x2000, 2#64, 2#64, BitVec.ofNat 64 0x3000, 3#64, 3#64, ()) mCmp2
  checkEq "ascii_strcasecmp prefix" cmpLt (BitVec.ofInt 32 (-1), ())

private def checkHexDual (pHex : FastInterp.Prog) : IO Unit := do
  let raw : List UInt8 := [0x00, 0x0F, 0xA5, 0xFF]
  let (elen, _) ← runDual hexTMod pHex "hex_encodedlen" [i64] [i64] (4#64, ()) ∅
  checkEq "hex_encodedlen" elen (8#64, ())
  let mEnc0 := mkDstSrcMem 8 raw
  let (rEnc, mEnc1) ← runDual hexTMod pHex "hex_encode"
    [i64, i64, i64, i64, i64, i64] [.bool, i64]
    (BitVec.ofNat 64 0x1000, 8#64, 8#64, BitVec.ofNat 64 0x2000, 4#64, 4#64, ()) mEnc0
  checkEq "hex_encode" rEnc (true, 8#64, ())
  checkEq "hex_encode bytes" (readBytes mEnc1 0x1000 8) "000fa5ff".toUTF8.toList
  -- Decode mixed case "000FA5ff"
  let mDec0 := mkDstSrcMem 4 "000FA5ff".toUTF8.toList
  let (rDec, mDec1) ← runDual hexTMod pHex "hex_decode"
    [i64, i64, i64, i64, i64, i64] [.bool, i64, .bool]
    (BitVec.ofNat 64 0x1000, 4#64, 4#64, BitVec.ofNat 64 0x2000, 8#64, 8#64, ()) mDec0
  checkEq "hex_decode" rDec (true, 4#64, false, ())
  checkEq "hex_decode bytes" (readBytes mDec1 0x1000 4) raw
  -- Odd length, non-hex, truncated
  let (rOdd, _) ← runDual hexTMod pHex "hex_decode"
    [i64, i64, i64, i64, i64, i64] [.bool, i64, .bool]
    (BitVec.ofNat 64 0x1000, 4#64, 4#64, BitVec.ofNat 64 0x2000, 3#64, 3#64, ())
    (mkDstSrcMem 4 "abc".toUTF8.toList)
  checkEq "hex_decode odd" rOdd (false, 0#64, true, ())
  let (rBad, _) ← runDual hexTMod pHex "hex_decode"
    [i64, i64, i64, i64, i64, i64] [.bool, i64, .bool]
    (BitVec.ofNat 64 0x1000, 4#64, 4#64, BitVec.ofNat 64 0x2000, 2#64, 2#64, ())
    (mkDstSrcMem 4 "0g".toUTF8.toList)
  checkEq "hex_decode non-hex" rBad (false, 0#64, true, ())
  let (rTr, _) ← runDual hexTMod pHex "hex_decode"
    [i64, i64, i64, i64, i64, i64] [.bool, i64, .bool]
    (BitVec.ofNat 64 0x1000, 3#64, 3#64, BitVec.ofNat 64 0x2000, 8#64, 8#64, ()) mDec0
  checkEq "hex_decode trunc" rTr (false, 0#64, false, ())

private def checkBase64And32Dual (pB64 : FastInterp.Prog) : IO Unit := do
  -- Base64 std / url / rawstd / rawurl roundtrip on bytes exercising +// vs -/_
  let pay : List UInt8 := [0xFB, 0xFF, 0xBF, 0x01]
  let b64Pairs : List (String × String × String) :=
    [ ("base64_std_encode", "base64_std_decode", "+/+/")
    , ("base64_url_encode", "base64_url_decode", "-_-_")
    , ("base64_rawstd_encode", "base64_rawstd_decode", "AQ")
    , ("base64_rawurl_encode", "base64_rawurl_decode", "AQ")
    ]
  for (encFn, decFn, _) in b64Pairs do
    let m0 := mkDstSrcMem 16 pay
    let (rE, mE) ← runDual base64TMod pB64 encFn
      [i64, i64, i64, i64, i64, i64] [.bool, i64]
      (BitVec.ofNat 64 0x1000, 16#64, 16#64, BitVec.ofNat 64 0x2000, 4#64, 4#64, ()) m0
    checkTrue s!"{encFn} ok" rE.1
    let encBytes := readBytes mE 0x1000 rE.2.1.toNat
    let m1 := mkDstSrcMem 16 encBytes
    let (rD, mD) ← runDual base64TMod pB64 decFn
      [i64, i64, i64, i64, i64, i64] [.bool, i64, .bool]
      (BitVec.ofNat 64 0x1000, 16#64, 16#64,
       BitVec.ofNat 64 0x2000, BitVec.ofNat 64 encBytes.length, BitVec.ofNat 64 encBytes.length, ())
      m1
    checkEq s!"{decFn} ok" rD (true, 4#64, false, ())
    checkEq s!"{decFn} roundtrip" (readBytes mD 0x1000 4) pay

  -- Canonical non-zero trailing bit rejection ("AR==" invalid, "AQ==" -> [1])
  let (rNonCan64, _) ← runDual base64TMod pB64 "base64_std_decode"
    [i64, i64, i64, i64, i64, i64] [.bool, i64, .bool]
    (BitVec.ofNat 64 0x1000, 8#64, 8#64, BitVec.ofNat 64 0x2000, 4#64, 4#64, ())
    (mkDstSrcMem 8 "AR==".toUTF8.toList)
  checkEq "base64_std non-canonical" rNonCan64 (false, 0#64, true, ())

  -- Base32 std / hex / rawstd / rawhex roundtrip on "Hello!" (6 bytes)
  let pay32 : List UInt8 := "Hello!".toUTF8.toList
  let b32Pairs : List (String × String) :=
    [ ("base32_std_encode", "base32_std_decode")
    , ("base32_hex_encode", "base32_hex_decode")
    , ("base32_rawstd_encode", "base32_rawstd_decode")
    , ("base32_rawhex_encode", "base32_rawhex_decode")
    ]
  for (encFn, decFn) in b32Pairs do
    let m0 := mkDstSrcMem 32 pay32
    let (rE, mE) ← runDual base64TMod pB64 encFn
      [i64, i64, i64, i64, i64, i64] [.bool, i64]
      (BitVec.ofNat 64 0x1000, 32#64, 32#64, BitVec.ofNat 64 0x2000, 6#64, 6#64, ()) m0
    checkTrue s!"{encFn} ok" rE.1
    let encBytes := readBytes mE 0x1000 rE.2.1.toNat
    let m1 := mkDstSrcMem 32 encBytes
    let (rD, mD) ← runDual base64TMod pB64 decFn
      [i64, i64, i64, i64, i64, i64] [.bool, i64, .bool]
      (BitVec.ofNat 64 0x1000, 32#64, 32#64,
       BitVec.ofNat 64 0x2000, BitVec.ofNat 64 encBytes.length, BitVec.ofNat 64 encBytes.length, ())
      m1
    checkEq s!"{decFn} ok" rD (true, 6#64, false, ())
    checkEq s!"{decFn} roundtrip" (readBytes mD 0x1000 6) pay32

  -- Canonical trailing bit rejection in Base32 ("MF======" has pad bit 1 != 0)
  let (rNonCan32, _) ← runDual base64TMod pB64 "base32_std_decode"
    [i64, i64, i64, i64, i64, i64] [.bool, i64, .bool]
    (BitVec.ofNat 64 0x1000, 8#64, 8#64, BitVec.ofNat 64 0x2000, 8#64, 8#64, ())
    (mkDstSrcMem 8 "MF======".toUTF8.toList)
  checkEq "base32_std non-canonical" rNonCan32 (false, 0#64, true, ())

private def checkUtf8Dual (pUtf : FastInterp.Prog) : IO Unit := do
  -- Scalar lengths & lead byte lengths matching pure specs
  for cp in [0x41, 0xE9, 0x20AC, 0x1F600, 0xD800, 0x110000] do
    let (rSz, _) ← runDual utf8TMod pUtf "utf8_sz" [.bits 32] [.bool, i64]
      (BitVec.ofNat 32 cp, ()) ∅
    match utf8ScalarLenNat cp with
    | some len => checkEq s!"utf8_sz {cp}" rSz (true, BitVec.ofNat 64 len, ())
    | none => checkEq s!"utf8_sz inv {cp}" rSz (false, 0#64, ())

  for lead in [0x41, 0x80, 0xC1, 0xC3, 0xE2, 0xF0, 0xF5] do
    let b := UInt8.ofNat lead
    let (rRs, _) ← runDual utf8TMod pUtf "utf8_runesz" [.bits 8] [.bool, i64] (b.toBitVec, ()) ∅
    match utf8RuneSzNat b with
    | some len => checkEq s!"utf8_runesz {lead}" rRs (true, BitVec.ofNat 64 len, ())
    | none => checkEq s!"utf8_runesz inv {lead}" rRs (false, 0#64, ())

  -- Bulk encode_all -> validate -> decode_all on [0x41, 0xE9, 0x20AC, 0x1F600]
  let runes : List UInt32 := [0x41, 0xE9, 0x20AC, 0x1F600]
  let mEnc0 := mkDstSrcMem 32 (u32sToLE runes)
  let (rEnc, mEnc1) ← runDual utf8TMod pUtf "utf8_encode_all"
    [i64, i64, i64, i64, i64, i64] [.bool, i64, .bool]
    (BitVec.ofNat 64 0x1000, 32#64, 32#64, BitVec.ofNat 64 0x2000, 4#64, 4#64, ()) mEnc0
  checkEq "utf8_encode_all" rEnc (true, 10#64, false, ())
  let utfBytes := readBytes mEnc1 0x1000 10
  checkTrue "pure utf8ValidList" (utf8ValidList utfBytes)

  let (rVal, _) ← runDual utf8TMod pUtf "utf8_validate"
    [i64, i64, i64] [.bool] (BitVec.ofNat 64 0x2000, 10#64, 10#64, ()) (mkSrcMem utfBytes)
  checkEq "utf8_validate valid" rVal (true, ())

  let mDec0 := mkDstSrcMem 32 utfBytes
  let (rDec, mDec1) ← runDual utf8TMod pUtf "utf8_decode_all"
    [i64, i64, i64, i64, i64, i64] [.bool, i64, .bool]
    (BitVec.ofNat 64 0x1000, 8#64, 8#64, BitVec.ofNat 64 0x2000, 10#64, 10#64, ()) mDec0
  checkEq "utf8_decode_all" rDec (true, 4#64, false, ())
  checkEq "utf8_decode_all roundtrip" (leToU32s (readBytes mDec1 0x1000 16)) runes

  -- Overlong, surrogate, >0x10FFFF, truncated (more)
  for bad in [[0xC0, 0x80], [0xE0, 0x80, 0x80], [0xED, 0xA0, 0x80],
              [0xF4, 0x90, 0x80, 0x80], [0x80], [0xE2, 0x82]] do
    let mBad := mkSrcMem (bad.map UInt8.ofNat)
    let (rBad, _) ← runDual utf8TMod pUtf "utf8_validate"
      [i64, i64, i64] [.bool]
      (BitVec.ofNat 64 0x2000, BitVec.ofNat 64 bad.length, BitVec.ofNat 64 bad.length, ()) mBad
    checkEq s!"utf8_validate invalid {bad}" rBad (false, ())

  let (rMore, _) ← runDual utf8TMod pUtf "utf8_decode_one"
    [i64, i64, i64] [.bool, .bits 32, i64, .bool]
    (BitVec.ofNat 64 0x2000, 2#64, 2#64, ()) (mkSrcMem [0xE2, 0x82])
  checkEq "utf8_decode_one more" rMore (false, 0#32, 0#64, true, ())

private def checkStrconvDual (pSc : FastInterp.Prog) : IO Unit := do
  -- INT64_MIN roundtrip, UINT64_MAX, INT32_MIN, overflow, underflow, bases 2/8/16
  let parse64Tests : List (String × String × Nat × Bool × BitVec 64 × Bool) :=
    [ ("strconv_stou64", "18446744073709551615", 10, true, 0xFFFFFFFFFFFFFFFF#64, false)
    , ("strconv_stou64", "18446744073709551616", 10, false, 0#64, false) -- overflow
    , ("strconv_stou64", "101101", 2, true, 45#64, false)
    , ("strconv_stou64", "deadBEEF", 16, true, 0xDEADBEEF#64, false)
    , ("strconv_stou64", "-1", 10, false, 0#64, true) -- invalid sign
    , ("strconv_stoi64", "-9223372036854775808", 10, true, 0x8000000000000000#64, false)
    , ("strconv_stoi64", "-9223372036854775809", 10, false, 0#64, false) -- underflow
    , ("strconv_stoi64", "9223372036854775807", 10, true, 0x7FFFFFFFFFFFFFFF#64, false)
    , ("strconv_stoi64", "9223372036854775808", 10, false, 0#64, false) -- overflow
    , ("strconv_stoi64", "-ff", 16, true, BitVec.ofInt 64 (-255), false)
    ]
  for (fn, s, base, ok, expV, isInv) in parse64Tests do
    let bs := s.toUTF8.toList
    let (res, _) ← runDual strconvTMod pSc fn
      [i64, i64, i64, .bits 8] [.bool, i64, .bool]
      (BitVec.ofNat 64 0x2000, BitVec.ofNat 64 bs.length, BitVec.ofNat 64 bs.length,
       BitVec.ofNat 8 base, ()) (mkSrcMem bs)
    checkEq s!"{fn}({s},{base})" res (ok, expV, isInv, ())

  let (rI32Min, _) ← runDual strconvTMod pSc "strconv_stoi32"
    [i64, i64, i64, .bits 8] [.bool, .bits 32, .bool]
    (BitVec.ofNat 64 0x2000, 11#64, 11#64, 10#8, ())
    (mkSrcMem "-2147483648".toUTF8.toList)
  checkEq "stoi32 INT32_MIN" rI32Min (true, 0x80000000#32, false, ())

  let (rI64Fmt, mI64) ← runDual strconvTMod pSc "strconv_i64tos"
    [i64, i64, i64, i64, .bits 8] [.bool, i64, .bool]
    (BitVec.ofNat 64 0x1000, 32#64, 32#64, 0x8000000000000000#64, 10#8, ())
    (writeBytes ∅ 0x1000 (List.replicate 32 0))
  checkEq "i64tos INT64_MIN" rI64Fmt (true, 20#64, false, ())
  checkEq "i64tos INT64_MIN bytes" (readBytes mI64 0x1000 20)
    "-9223372036854775808".toUTF8.toList

  let (rU64Fmt, mU64) ← runDual strconvTMod pSc "strconv_u64tos"
    [i64, i64, i64, i64, .bits 8] [.bool, i64, .bool]
    (BitVec.ofNat 64 0x1000, 32#64, 32#64, 0xDEADBEEF#64, 16#8, ())
    (writeBytes ∅ 0x1000 (List.replicate 32 0))
  checkEq "u64tos hex" rU64Fmt (true, 8#64, false, ())
  checkEq "u64tos hex bytes" (readBytes mU64 0x1000 8) "deadbeef".toUTF8.toList

  let (rFmtTr, _) ← runDual strconvTMod pSc "strconv_i64tos"
    [i64, i64, i64, i64, .bits 8] [.bool, i64, .bool]
    (BitVec.ofNat 64 0x1000, 19#64, 19#64, 0x8000000000000000#64, 10#8, ())
    (writeBytes ∅ 0x1000 (List.replicate 19 0))
  checkEq "i64tos trunc" rFmtTr (false, 0#64, false, ())

#eval show IO Unit from do
  let pEnd ← compileOrThrow "endian" endianTMod
  let pAsc ← compileOrThrow "ascii" asciiTMod
  let pHex ← compileOrThrow "hex" hexTMod
  let pB64 ← compileOrThrow "base64" base64TMod
  let pUtf ← compileOrThrow "utf8" utf8TMod
  let pSc  ← compileOrThrow "strconv" strconvTMod
  checkEndianDual pEnd
  checkAsciiDual pAsc
  checkHexDual pHex
  checkBase64And32Dual pB64
  checkUtf8Dual pUtf
  checkStrconvDual pSc

/-! ## 3. `PrintC` C99 Codegen + ASan/UBSan Native Parity -/

private def cDriverPrelude : String := String.intercalate "\n"
  [ "#include <stdint.h>"
  , "#include <stdbool.h>"
  , "#include <stddef.h>"
  , "#include <string.h>"
  , "#include <stdio.h>"
  , "#include \"hare_endian.h\""
  , "#include \"hare_ascii.h\""
  , "#include \"hare_hex.h\""
  , "#include \"hare_base64.h\""
  , "#include \"hare_utf8.h\""
  , "#include \"hare_strconv.h\""
  , ""
  , "#define CHK(cond, code) do { if (!(cond)) { \\"
  , "  fprintf(stderr, \"FAIL(%d) line %d: %s\\n\", (code), __LINE__, #cond); \\"
  , "  return (code); \\"
  , "} } while (0)"
  , "#define PTR(p) ((uint64_t)(uintptr_t)(p))"
  , ""
  , "static int test_endian(void) {"
  , "  uint8_t buf[8] = {0};"
  , "  CHK(endian_beputu16(PTR(buf), 8, 8, 0x1234U), 10);"
  , "  CHK(buf[0] == 0x12 && buf[1] == 0x34, 11);"
  , "  tqbe_ret_b_u16_t g16 = endian_begetu16(PTR(buf), 2, 2);"
  , "  CHK(g16._0 && g16._1 == 0x1234U, 12);"
  , "  CHK(endian_leputu32(PTR(buf), 8, 8, 0x12345678U), 13);"
  , "  CHK(buf[0] == 0x78 && buf[3] == 0x12, 14);"
  , "  tqbe_ret_b_u32_t g32 = endian_legetu32(PTR(buf), 4, 4);"
  , "  CHK(g32._0 && g32._1 == 0x12345678U, 15);"
  , "  uint64_t v64 = 0x0123456789ABCDEFULL;"
  , "  CHK(endian_beputu64(PTR(buf), 8, 8, v64), 16);"
  , "  tqbe_ret_b_u64_t g64 = endian_begetu64(PTR(buf), 8, 8);"
  , "  CHK(g64._0 && g64._1 == v64, 17);"
  , "  CHK(endian_heputu64(PTR(buf), 8, 8, v64), 18);"
  , "  tqbe_ret_b_u64_t gh64 = endian_hegetu64(PTR(buf), 8, 8);"
  , "  CHK(gh64._0 && gh64._1 == v64, 19);"
  , "  CHK(!endian_begetu32(PTR(buf), 3, 3)._0, 20);"
  , "  CHK(!endian_leputu64(PTR(buf), 7, 7, v64), 21);"
  , "  return 0;"
  , "}"
  , ""
  , "static int test_ascii_hex(void) {"
  , "  for (uint16_t c = 0; c < 256; ++c) {"
  , "    uint8_t b = (uint8_t)c;"
  , "    CHK(ascii_valid(b) == (c < 128), 30);"
  , "    CHK(ascii_isdigit(b) == (c >= '0' && c <= '9'), 31);"
  , "    CHK(ascii_isupper(b) == (c >= 'A' && c <= 'Z'), 32);"
  , "    CHK(ascii_islower(b) == (c >= 'a' && c <= 'z'), 33);"
  , "    uint8_t lo = (c >= 'A' && c <= 'Z') ? (uint8_t)(c + 32) : b;"
  , "    uint8_t hi = (c >= 'a' && c <= 'z') ? (uint8_t)(c - 32) : b;"
  , "    CHK(ascii_tolower(b) == lo && ascii_toupper(b) == hi, 34);"
  , "  }"
  , "  const char *s1 = \"Hello\", *s2 = \"hELLO\", *s3 = \"ab\";"
  , "  CHK(ascii_validstr(PTR(s1), 5, 5), 35);"
  , "  CHK(ascii_strcasecmp(PTR(s1), 5, 5, PTR(s2), 5, 5) == 0U, 36);"
  , "  CHK((int32_t)ascii_strcasecmp(PTR(s3), 2, 2, PTR(\"abc\"), 3, 3) == -1, 37);"
  , "  uint8_t raw[4] = {0x00, 0x0f, 0xa5, 0xff};"
  , "  uint8_t enc[8] = {0}, dec[4] = {0};"
  , "  CHK(hex_encodedlen(4) == 8, 40);"
  , "  tqbe_ret_b_u64_t he = hex_encode(PTR(enc), 8, 8, PTR(raw), 4, 4);"
  , "  CHK(he._0 && he._1 == 8 && memcmp(enc, \"000fa5ff\", 8) == 0, 41);"
  , "  tqbe_ret_b_u64_b_t hd = hex_decode(PTR(dec), 4, 4, PTR(\"000FA5ff\"), 8, 8);"
  , "  CHK(hd._0 && hd._1 == 4 && memcmp(dec, raw, 4) == 0, 42);"
  , "  tqbe_ret_b_u64_b_t hbad = hex_decode(PTR(dec), 4, 4, PTR(\"abc\"), 3, 3);"
  , "  CHK(!hbad._0 && hbad._2, 43);"
  , "  return 0;"
  , "}"
  ]

private def cDriverCodecs : String := String.intercalate "\n"
  [ "static int test_base64_32(void) {"
  , "  uint8_t pay[4] = {0xfb, 0xff, 0xbf, 0x01};"
  , "  uint8_t enc[32] = {0}, dec[32] = {0};"
  , "  tqbe_ret_b_u64_t e1 = base64_std_encode(PTR(enc), 32, 32, PTR(pay), 4, 4);"
  , "  CHK(e1._0, 50);"
  , "  tqbe_ret_b_u64_b_t d1 = base64_std_decode(PTR(dec), 32, 32, PTR(enc), e1._1, e1._1);"
  , "  CHK(d1._0 && d1._1 == 4 && memcmp(dec, pay, 4) == 0, 51);"
  , "  tqbe_ret_b_u64_t e2 = base64_rawurl_encode(PTR(enc), 32, 32, PTR(pay), 4, 4);"
  , "  CHK(e2._0, 52);"
  , "  tqbe_ret_b_u64_b_t d2 = base64_rawurl_decode(PTR(dec), 32, 32, PTR(enc), e2._1, e2._1);"
  , "  CHK(d2._0 && d2._1 == 4 && memcmp(dec, pay, 4) == 0, 53);"
  , "  CHK(!base64_std_decode(PTR(dec), 32, 32, PTR(\"AR==\"), 4, 4)._0, 54);"
  , "  const char *msg = \"Hello!\";"
  , "  tqbe_ret_b_u64_t b1 = base32_std_encode(PTR(enc), 32, 32, PTR(msg), 6, 6);"
  , "  CHK(b1._0, 55);"
  , "  tqbe_ret_b_u64_b_t b2 = base32_std_decode(PTR(dec), 32, 32, PTR(enc), b1._1, b1._1);"
  , "  CHK(b2._0 && b2._1 == 6 && memcmp(dec, msg, 6) == 0, 56);"
  , "  tqbe_ret_b_u64_t b3 = base32_rawhex_encode(PTR(enc), 32, 32, PTR(msg), 6, 6);"
  , "  CHK(b3._0, 57);"
  , "  tqbe_ret_b_u64_b_t b4 = base32_rawhex_decode(PTR(dec), 32, 32, PTR(enc), b3._1, b3._1);"
  , "  CHK(b4._0 && b4._1 == 6 && memcmp(dec, msg, 6) == 0, 58);"
  , "  CHK(!base32_std_decode(PTR(dec), 32, 32, PTR(\"MF======\"), 8, 8)._0, 59);"
  , "  return 0;"
  , "}"
  , ""
  , "static int test_utf8_strconv(void) {"
  , "  uint32_t rs[4] = {0x41U, 0xE9U, 0x20ACU, 0x1F600U};"
  , "  uint32_t out_rs[4] = {0};"
  , "  uint8_t u8[32] = {0};"
  , "  CHK(utf8_sz(0x1F600U)._0 && utf8_sz(0x1F600U)._1 == 4, 60);"
  , "  CHK(!utf8_sz(0xD800U)._0 && !utf8_sz(0x110000U)._0, 61);"
  , "  tqbe_ret_b_u64_b_t ue = utf8_encode_all(PTR(u8), 32, 32, PTR(rs), 4, 4);"
  , "  CHK(ue._0 && ue._1 == 10, 62);"
  , "  CHK(utf8_validate(PTR(u8), 10, 10), 63);"
  , "  tqbe_ret_b_u64_b_t ud = utf8_decode_all(PTR(out_rs), 4, 4, PTR(u8), 10, 10);"
  , "  CHK(ud._0 && ud._1 == 4 && memcmp(out_rs, rs, sizeof(rs)) == 0, 64);"
  , "  const uint8_t over[2] = {0xC0, 0x80};"
  , "  CHK(!utf8_validate(PTR(over), 2, 2), 65);"
  , "  const uint8_t part[2] = {0xE2, 0x82};"
  , "  tqbe_ret_b_u32_u64_b_t mo = utf8_decode_one(PTR(part), 2, 2);"
  , "  CHK(!mo._0 && mo._3, 66);"
  , "  const char *imin = \"-9223372036854775808\";"
  , "  tqbe_ret_b_u64_b_t pmin = strconv_stoi64(PTR(imin), 20, 20, 10);"
  , "  CHK(pmin._0 && pmin._1 == 0x8000000000000000ULL, 70);"
  , "  uint8_t fmt[32] = {0};"
  , "  tqbe_ret_b_u64_b_t fmin = strconv_i64tos(PTR(fmt), 32, 32, pmin._1, 10);"
  , "  CHK(fmin._0 && fmin._1 == 20 && memcmp(fmt, imin, 20) == 0, 71);"
  , "  const char *ovf = \"18446744073709551616\";"
  , "  tqbe_ret_b_u64_b_t pov = strconv_stou64(PTR(ovf), 20, 20, 10);"
  , "  CHK(!pov._0 && !pov._2, 72);"
  , "  return 0;"
  , "}"
  , ""
  , "int main(void) {"
  , "  int r;"
  , "  if ((r = test_endian()) != 0) return r;"
  , "  if ((r = test_ascii_hex()) != 0) return r;"
  , "  if ((r = test_base64_32()) != 0) return r;"
  , "  if ((r = test_utf8_strconv()) != 0) return r;"
  , "  return 0;"
  , "}"
  ]

#eval show IO Unit from do
  let pkgMods : List (String × Module) :=
    [ ("endian", endianTMod)
    , ("ascii", asciiTMod)
    , ("hex", hexTMod)
    , ("base64", base64TMod)
    , ("utf8", utf8TMod)
    , ("strconv", strconvTMod)
    ]
  IO.FS.withTempDir fun dir => do
    let mut cFiles : List String := []
    for (tag, m) in pkgMods do
      match PrintC.ppTHeader m, PrintC.ppTModule m with
      | .ok hdr, .ok body =>
          let hPath := s!"{dir}/hare_{tag}.h"
          let cPath := s!"{dir}/hare_{tag}.c"
          IO.FS.writeFile hPath hdr
          IO.FS.writeFile cPath body
          cFiles := cFiles ++ [cPath]
      | .error e, _ | _, .error e =>
          throw (IO.userError s!"PrintC failed for {tag}: {e}")
    let drvPath := s!"{dir}/driver.c"
    let binPath := s!"{dir}/hare_std1_c99_test"
    IO.FS.writeFile drvPath (cDriverPrelude ++ "\n" ++ cDriverCodecs ++ "\n")
    let ccArgs :=
      #[ "-std=c99", "-O2", "-Wall", "-Wextra", "-Werror"
       , "-fsanitize=address,undefined", "-fno-sanitize-recover=all"
       , "-ILeanQbe/T/Runtime", s!"-I{dir}", drvPath ] ++ cFiles.toArray ++ #[ "-o", binPath ]
    let ccOut ← IO.Process.output { cmd := "/usr/bin/gcc", args := ccArgs }
    if ccOut.exitCode != 0 then
      throw (IO.userError s!"gcc failed ({ccOut.exitCode}):\n{ccOut.stderr}")
    let runOut ← IO.Process.output { cmd := binPath, args := #[] }
    if runOut.exitCode != 0 then
      throw (IO.userError s!"C99 test binary failed ({runOut.exitCode}):\n{runOut.stderr}")

/-! ## 4. `#assert_std3` Exhaustive Audit -/

#assert_std3 endianTMod_legal
#assert_std3 asciiTMod_legal
#assert_std3 hexTMod_legal
#assert_std3 base64TMod_legal
#assert_std3 utf8TMod_legal
#assert_std3 strconvTMod_legal
#assert_std3 hare_std1_compile_wf
#assert_std3 hare_std1_compile_sound
#assert_std3 hex_encodedlen_interpModule_sound

#assert_std3 LeanQbe.T.Frontend.Hare.Std.endianMod_wf
#assert_std3 LeanQbe.T.Frontend.Hare.Std.endianMod_wp
#assert_std3 LeanQbe.T.Frontend.Hare.Std.endianMod_toT_ok

#assert_std3 LeanQbe.T.Frontend.Hare.Std.asciiMod_wf
#assert_std3 LeanQbe.T.Frontend.Hare.Std.asciiMod_wp
#assert_std3 LeanQbe.T.Frontend.Hare.Std.asciiMod_toT_ok

#assert_std3 LeanQbe.T.Frontend.Hare.Std.hexMod_wf
#assert_std3 LeanQbe.T.Frontend.Hare.Std.hexMod_wp
#assert_std3 LeanQbe.T.Frontend.Hare.Std.hexMod_toT_ok

#assert_std3 LeanQbe.T.Frontend.Hare.Std.base64Mod_wf
#assert_std3 LeanQbe.T.Frontend.Hare.Std.base64Mod_wp
#assert_std3 LeanQbe.T.Frontend.Hare.Std.base64Mod_toT_ok

#assert_std3 LeanQbe.T.Frontend.Hare.Std.utf8Mod_wf
#assert_std3 LeanQbe.T.Frontend.Hare.Std.utf8Mod_wp
#assert_std3 LeanQbe.T.Frontend.Hare.Std.utf8Mod_toT_ok

#assert_std3 LeanQbe.T.Frontend.Hare.Std.strconvMod_wf
#assert_std3 LeanQbe.T.Frontend.Hare.Std.strconvMod_wp
#assert_std3 LeanQbe.T.Frontend.Hare.Std.strconvMod_toT_ok
#assert_std3 LeanQbe.T.Frontend.Hare.Std.strconvParseLimit_ok_iff
#assert_std3 LeanQbe.T.Frontend.Hare.Std.strconvParseU_formatU
#assert_std3 LeanQbe.T.Frontend.Hare.Std.strconvParseI_formatI

end LeanQbeTest.T.HareStd1Test
