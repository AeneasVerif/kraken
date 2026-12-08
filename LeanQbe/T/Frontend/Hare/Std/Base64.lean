/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.Hare.Std.Base64.Decode

import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.OpsLemmas

/-!
# Verified Hare `encoding::base64` & `encoding::base32` Module (`Hare.Std.Base64`)

Implements Hare's RFC 4648 `encoding::base64` (`std` and `url`, padded and raw unpadded) and
`encoding::base32` (`std` and `hex`, padded and raw unpadded) packages in verified Hare Core PHOAS
with branchless constant-time arithmetic, zero `.rodata` lookup tables, parameterized shared core
`.letFn` helpers (`≤ 6` GPR ABI limits), zero `.rodata` LUTs, and zero aborts
(`A := fun _ _ => False`),
compiled via `ClosedModule.toT_ok <= std3`.

Proves exact round-trip and strict RFC 4648 canonicality (rejecting non-canonical trailing pad
bits, invalid lengths `% 4 == 1` / `% 8 ∈ {1, 3, 6}`, and misplaced `'='` padding).
-/

set_option autoImplicit false

namespace LeanQbe.T.Frontend.Hare.Std

open LeanQbe.T (Member Tup TRel ModuleOk)
open LeanQbe.T.Frontend.Hare
open LeanQbe.T.Frontend.Hare.Builders
open scoped LeanQbe.T.Frontend.Hare.Notation

local macro "hare_mem" : tactic =>
  `(tactic| (repeat (first | exact .head _ | assumption | apply List.Mem.tail)))

/-! ### Section 5: Closed Module, Helper & Export Specs, and End-to-End `toT_ok` Proof -/

private noncomputable def b64EncCharSpec : FnSpec [.u8, .u8] .u8 :=
  fun (flags, d, ()) m Q _ =>
    Q (b64EncodeChar ((flags &&& 1#8) != 0#8) d.toNat).toBitVec m

private noncomputable def b32EncCharSpec : FnSpec [.u8, .u8] .u8 :=
  fun (flags, d, ()) m Q _ =>
    Q (b32EncodeChar ((flags &&& 1#8) != 0#8) d.toNat).toBitVec m

private noncomputable def b64DecCharSpec : FnSpec [.u8, .u8] .u16 :=
  fun (flags, c, ()) m Q _ =>
    Q (b64DecCharPackedBV (flags.setWidth 16 &&& 1#16) (c.setWidth 16)) m

private noncomputable def b32DecCharSpec : FnSpec [.u8, .u8] .u16 :=
  fun (flags, c, ()) m Q _ =>
    Q (b32DecCharPackedBV (flags.setWidth 16 &&& 1#16) (c.setWidth 16)) m

private noncomputable def b64ValSpec : FnSpec [.slice .u8, .u8] .size :=
  fun (src, flags, ()) m Q _ =>
    ∃ sbs R, (sliceBytes src sbs ⋆ R) m ∧
      (b64DecodeBytes ((flags &&& 1#8) != 0#8) ((flags &&& 2#8) != 0#8) sbs = none →
        Q 0xffffffffffffffff#64 m) ∧
      (∀ out,
        b64DecodeBytes ((flags &&& 1#8) != 0#8) ((flags &&& 2#8) != 0#8) sbs = some out →
        out.length ≤ sbs.length → Q (BitVec.ofNat 64 out.length) m)

private noncomputable def b32ValSpec : FnSpec [.slice .u8, .u8] .size :=
  fun (src, flags, ()) m Q _ =>
    ∃ sbs R, (sliceBytes src sbs ⋆ R) m ∧
      (b32DecodeBytes ((flags &&& 1#8) != 0#8) ((flags &&& 2#8) != 0#8) sbs = none →
        Q 0xffffffffffffffff#64 m) ∧
      (∀ out,
        b32DecodeBytes ((flags &&& 1#8) != 0#8) ((flags &&& 2#8) != 0#8) sbs = some out →
        out.length ≤ sbs.length → Q (BitVec.ofNat 64 out.length) m)

@[expose] public section

def b64EncodedLenBody {V L F retTy} (usePad : Bool) (n : V .size) : Expr V L F retTy .size :=
  letₕ p := .const usePad;
  b64EncodedLenCore p n

def b32EncodedLenBody {V L F retTy} (usePad : Bool) (n : V .size) : Expr V L F retTy .size :=
  letₕ p := .const usePad;
  b32EncodedLenCore p n

def b64EncodeVariantBody {V L F retTy} (flagsBV : BitVec 8)
    (fEnc : F [.u8, .u8] .u8) (dst src : V (.slice .u8)) :
    Expr V L F retTy HexEncodeRetTy :=
  letₕ flags := u8 flagsBV;
  b64EncodeCore fEnc dst src flags

def b32EncodeVariantBody {V L F retTy} (flagsBV : BitVec 8)
    (fEnc : F [.u8, .u8] .u8) (dst src : V (.slice .u8)) :
    Expr V L F retTy HexEncodeRetTy :=
  letₕ flags := u8 flagsBV;
  b32EncodeCore fEnc dst src flags

def b64DecodeVariantBody {V L F retTy} (flagsBV : BitVec 8)
    (fDec : F [.u8, .u8] .u16) (fVal : F [.slice .u8, .u8] .size)
    (dst src : V (.slice .u8)) : Expr V L F retTy HexDecodeRetTy :=
  letₕ flags := u8 flagsBV;
  b64DecodeCore fDec fVal dst src flags

def b32DecodeVariantBody {V L F retTy} (flagsBV : BitVec 8)
    (fDec : F [.u8, .u8] .u16) (fVal : F [.slice .u8, .u8] .size)
    (dst src : V (.slice .u8)) : Expr V L F retTy HexDecodeRetTy :=
  letₕ flags := u8 flagsBV;
  b32DecodeCore fDec fVal dst src flags

/-- Exported signatures of `base64Mod` (Base64 and Base32 codecs; all `≤ 6` GPR args). -/
abbrev base64Exports : List FnSig :=
  [ ([.size], .size)                                -- base64_std_encodedlen
  , ([.size], .size)                                -- base64_raw_encodedlen
  , ([.slice .u8, .slice .u8], HexEncodeRetTy)      -- base64_std_encode
  , ([.slice .u8, .slice .u8], HexEncodeRetTy)      -- base64_url_encode
  , ([.slice .u8, .slice .u8], HexEncodeRetTy)      -- base64_rawstd_encode
  , ([.slice .u8, .slice .u8], HexEncodeRetTy)      -- base64_rawurl_encode
  , ([.slice .u8, .slice .u8], HexDecodeRetTy)      -- base64_std_decode
  , ([.slice .u8, .slice .u8], HexDecodeRetTy)      -- base64_url_decode
  , ([.slice .u8, .slice .u8], HexDecodeRetTy)      -- base64_rawstd_decode
  , ([.slice .u8, .slice .u8], HexDecodeRetTy)      -- base64_rawurl_decode
  , ([.size], .size)                                -- base32_std_encodedlen
  , ([.size], .size)                                -- base32_raw_encodedlen
  , ([.slice .u8, .slice .u8], HexEncodeRetTy)      -- base32_std_encode
  , ([.slice .u8, .slice .u8], HexEncodeRetTy)      -- base32_hex_encode
  , ([.slice .u8, .slice .u8], HexEncodeRetTy)      -- base32_rawstd_encode
  , ([.slice .u8, .slice .u8], HexEncodeRetTy)      -- base32_rawhex_encode
  , ([.slice .u8, .slice .u8], HexDecodeRetTy)      -- base32_std_decode
  , ([.slice .u8, .slice .u8], HexDecodeRetTy)      -- base32_hex_decode
  , ([.slice .u8, .slice .u8], HexDecodeRetTy)      -- base32_rawstd_decode
  , ([.slice .u8, .slice .u8], HexDecodeRetTy)      -- base32_rawhex_decode
  ]

/-- Verified Hare `base64` / `base32` module with zero `.rodata` LUTs and `≤ 6` GPR args. -/
def base64Mod : ClosedModule base64Exports :=
  fun _ _ _ =>
    .letFn (as := [.u8, .u8]) (r := .u8) "b64_enc_char"
      (fun (flags, d, ()) => b64EncCharBody flags d) fun fB64EncChar =>
    .letFn (as := [.u8, .u8]) (r := .u16) "b64_dec_char"
      (fun (flags, c, ()) => b64DecCharBody flags c) fun fB64DecChar =>
    .letFn (as := [.slice .u8, .u8]) (r := .size) "b64_validate"
      (fun (src, flags, ()) => b64ValidateCountBody fB64DecChar src flags) fun fB64Val =>
    .letFn (as := [.u8, .u8]) (r := .u8) "b32_enc_char"
      (fun (flags, d, ()) => b32EncCharBody flags d) fun fB32EncChar =>
    .letFn (as := [.u8, .u8]) (r := .u16) "b32_dec_char"
      (fun (flags, c, ()) => b32DecCharBody flags c) fun fB32DecChar =>
    .letFn (as := [.slice .u8, .u8]) (r := .size) "b32_validate"
      (fun (src, flags, ()) => b32ValidateCountBody fB32DecChar src flags) fun fB32Val =>
    .letFn (as := [.size]) (r := .size) "base64_std_encodedlen"
      (fun (n, ()) => b64EncodedLenBody true n) fun fB64StdLen =>
    .letFn (as := [.size]) (r := .size) "base64_raw_encodedlen"
      (fun (n, ()) => b64EncodedLenBody false n) fun fB64RawLen =>
    .letFn (as := [.slice .u8, .slice .u8]) (r := HexEncodeRetTy) "base64_std_encode"
      (fun (dst, src, ()) => b64EncodeVariantBody 2#8 fB64EncChar dst src) fun fB64StdEnc =>
    .letFn (as := [.slice .u8, .slice .u8]) (r := HexEncodeRetTy) "base64_url_encode"
      (fun (dst, src, ()) => b64EncodeVariantBody 3#8 fB64EncChar dst src) fun fB64UrlEnc =>
    .letFn (as := [.slice .u8, .slice .u8]) (r := HexEncodeRetTy) "base64_rawstd_encode"
      (fun (dst, src, ()) => b64EncodeVariantBody 0#8 fB64EncChar dst src) fun fB64RawStdEnc =>
    .letFn (as := [.slice .u8, .slice .u8]) (r := HexEncodeRetTy) "base64_rawurl_encode"
      (fun (dst, src, ()) => b64EncodeVariantBody 1#8 fB64EncChar dst src) fun fB64RawUrlEnc =>
    .letFn (as := [.slice .u8, .slice .u8]) (r := HexDecodeRetTy) "base64_std_decode"
      (fun (dst, src, ()) =>
        b64DecodeVariantBody 2#8 fB64DecChar fB64Val dst src) fun fB64StdDec =>
    .letFn (as := [.slice .u8, .slice .u8]) (r := HexDecodeRetTy) "base64_url_decode"
      (fun (dst, src, ()) =>
        b64DecodeVariantBody 3#8 fB64DecChar fB64Val dst src) fun fB64UrlDec =>
    .letFn (as := [.slice .u8, .slice .u8]) (r := HexDecodeRetTy) "base64_rawstd_decode"
      (fun (dst, src, ()) =>
        b64DecodeVariantBody 0#8 fB64DecChar fB64Val dst src) fun fB64RawStdDec =>
    .letFn (as := [.slice .u8, .slice .u8]) (r := HexDecodeRetTy) "base64_rawurl_decode"
      (fun (dst, src, ()) =>
        b64DecodeVariantBody 1#8 fB64DecChar fB64Val dst src) fun fB64RawUrlDec =>
    .letFn (as := [.size]) (r := .size) "base32_std_encodedlen"
      (fun (n, ()) => b32EncodedLenBody true n) fun fB32StdLen =>
    .letFn (as := [.size]) (r := .size) "base32_raw_encodedlen"
      (fun (n, ()) => b32EncodedLenBody false n) fun fB32RawLen =>
    .letFn (as := [.slice .u8, .slice .u8]) (r := HexEncodeRetTy) "base32_std_encode"
      (fun (dst, src, ()) => b32EncodeVariantBody 2#8 fB32EncChar dst src) fun fB32StdEnc =>
    .letFn (as := [.slice .u8, .slice .u8]) (r := HexEncodeRetTy) "base32_hex_encode"
      (fun (dst, src, ()) => b32EncodeVariantBody 3#8 fB32EncChar dst src) fun fB32HexEnc =>
    .letFn (as := [.slice .u8, .slice .u8]) (r := HexEncodeRetTy) "base32_rawstd_encode"
      (fun (dst, src, ()) => b32EncodeVariantBody 0#8 fB32EncChar dst src) fun fB32RawStdEnc =>
    .letFn (as := [.slice .u8, .slice .u8]) (r := HexEncodeRetTy) "base32_rawhex_encode"
      (fun (dst, src, ()) => b32EncodeVariantBody 1#8 fB32EncChar dst src) fun fB32RawHexEnc =>
    .letFn (as := [.slice .u8, .slice .u8]) (r := HexDecodeRetTy) "base32_std_decode"
      (fun (dst, src, ()) =>
        b32DecodeVariantBody 2#8 fB32DecChar fB32Val dst src) fun fB32StdDec =>
    .letFn (as := [.slice .u8, .slice .u8]) (r := HexDecodeRetTy) "base32_hex_decode"
      (fun (dst, src, ()) =>
        b32DecodeVariantBody 3#8 fB32DecChar fB32Val dst src) fun fB32HexDec =>
    .letFn (as := [.slice .u8, .slice .u8]) (r := HexDecodeRetTy) "base32_rawstd_decode"
      (fun (dst, src, ()) =>
        b32DecodeVariantBody 0#8 fB32DecChar fB32Val dst src) fun fB32RawStdDec =>
    .letFn (as := [.slice .u8, .slice .u8]) (r := HexDecodeRetTy) "base32_rawhex_decode"
      (fun (dst, src, ()) =>
        b32DecodeVariantBody 1#8 fB32DecChar fB32Val dst src) fun fB32RawHexDec =>
    .export_
      ( fB64StdLen, fB64RawLen
      , fB64StdEnc, fB64UrlEnc, fB64RawStdEnc, fB64RawUrlEnc
      , fB64StdDec, fB64UrlDec, fB64RawStdDec, fB64RawUrlDec
      , fB32StdLen, fB32RawLen
      , fB32StdEnc, fB32HexEnc, fB32RawStdEnc, fB32RawHexEnc
      , fB32StdDec, fB32HexDec, fB32RawStdDec, fB32RawHexDec
      , () )

/-- Compiled QBE `LeanQbe.T.Module` for `base64Mod`. -/
def base64TMod : LeanQbe.T.Module := base64Mod.toT

/-- `base64_{std,raw}_encodedlen` specification (`A := False`). -/
def b64EncodedLenSpec (usePad : Bool) : FnSpec [.size] .size :=
  fun (n, ()) m Q _ => Q (BitVec.ofNat 64 (b64EncodedLenNat usePad n.toNat)) m

/-- `base32_{std,raw}_encodedlen` specification (`A := False`). -/
def b32EncodedLenSpec (usePad : Bool) : FnSpec [.size] .size :=
  fun (n, ()) m Q _ => Q (BitVec.ofNat 64 (b32EncodedLenNat usePad n.toNat)) m

/-- `base64_{std,url,rawstd,rawurl}_encode` specification (`A := False`). -/
def b64EncodeSpec (isUrl usePad : Bool) : FnSpec [.slice .u8, .slice .u8] HexEncodeRetTy :=
  fun (dst, src, ()) m Q _ =>
    ∃ dbs sbs R, (sliceBytes dst dbs ⋆ (sliceBytes src sbs ⋆ R)) m ∧
      match b64EncodePureSpec isUrl usePad dbs.length sbs with
      | .invalid => True
      | .truncated => Q (ValTagged.inj Member.here.there ()) m
      | .ok out =>
          ∀ m', (sliceBytes dst (out ++ dbs.drop out.length) ⋆ (sliceBytes src sbs ⋆ R)) m' →
            Q (ValTagged.inj Member.here (BitVec.ofNat 64 out.length)) m'

/-- `base64_{std,url,rawstd,rawurl}_decode` specification (`A := False`). -/
def b64DecodeSpec (isUrl usePad : Bool) : FnSpec [.slice .u8, .slice .u8] HexDecodeRetTy :=
  fun (dst, src, ()) m Q _ =>
    ∃ dbs sbs R, (sliceBytes dst dbs ⋆ (sliceBytes src sbs ⋆ R)) m ∧
      match b64DecodePureSpec isUrl usePad dbs.length sbs with
      | .invalid => Q (ValTagged.inj Member.here.there ()) m
      | .truncated => Q (ValTagged.inj Member.here.there.there ()) m
      | .ok out =>
          ∀ m', (sliceBytes dst (out ++ dbs.drop out.length) ⋆ (sliceBytes src sbs ⋆ R)) m' →
            Q (ValTagged.inj Member.here (BitVec.ofNat 64 out.length)) m'

/-- `base32_{std,hex,rawstd,rawhex}_encode` specification (`A := False`). -/
def b32EncodeSpec (isHex usePad : Bool) : FnSpec [.slice .u8, .slice .u8] HexEncodeRetTy :=
  fun (dst, src, ()) m Q _ =>
    ∃ dbs sbs R, (sliceBytes dst dbs ⋆ (sliceBytes src sbs ⋆ R)) m ∧
      match b32EncodePureSpec isHex usePad dbs.length sbs with
      | .invalid => True
      | .truncated => Q (ValTagged.inj Member.here.there ()) m
      | .ok out =>
          ∀ m', (sliceBytes dst (out ++ dbs.drop out.length) ⋆ (sliceBytes src sbs ⋆ R)) m' →
            Q (ValTagged.inj Member.here (BitVec.ofNat 64 out.length)) m'

/-- `base32_{std,hex,rawstd,rawhex}_decode` specification (`A := False`). -/
def b32DecodeSpec (isHex usePad : Bool) : FnSpec [.slice .u8, .slice .u8] HexDecodeRetTy :=
  fun (dst, src, ()) m Q _ =>
    ∃ dbs sbs R, (sliceBytes dst dbs ⋆ (sliceBytes src sbs ⋆ R)) m ∧
      match b32DecodePureSpec isHex usePad dbs.length sbs with
      | .invalid => Q (ValTagged.inj Member.here.there ()) m
      | .truncated => Q (ValTagged.inj Member.here.there.there ()) m
      | .ok out =>
          ∀ m', (sliceBytes dst (out ++ dbs.drop out.length) ⋆ (sliceBytes src sbs ⋆ R)) m' →
            Q (ValTagged.inj Member.here (BitVec.ofNat 64 out.length)) m'

/-- Tuple of exported `base64Mod` specifications. -/
abbrev base64Specs : Tup (fun sig : FnSig => FnSpec sig.1 sig.2) base64Exports :=
  ( b64EncodedLenSpec true
  , b64EncodedLenSpec false
  , b64EncodeSpec false true
  , b64EncodeSpec true true
  , b64EncodeSpec false false
  , b64EncodeSpec true false
  , b64DecodeSpec false true
  , b64DecodeSpec true true
  , b64DecodeSpec false false
  , b64DecodeSpec true false
  , b32EncodedLenSpec true
  , b32EncodedLenSpec false
  , b32EncodeSpec false true
  , b32EncodeSpec true true
  , b32EncodeSpec false false
  , b32EncodeSpec true false
  , b32DecodeSpec false true
  , b32DecodeSpec true true
  , b32DecodeSpec false false
  , b32DecodeSpec true false
  , () )

end

private theorem b64EncodedLenBody_wf {V₁ V₂ L₁ L₂ : HareTy → Type}
    {F₁ F₂ : List HareTy → HareTy → Type} {retTy : HareTy}
    {Gv : VarCtx V₁ V₂} {Gl : LblCtx L₁ L₂} {Gf : FnCtx F₁ F₂}
    (usePad : Bool) {n₁ : V₁ .size} {n₂ : V₂ .size}
    (hn : ⟨.size, n₁, n₂⟩ ∈ Gv) :
    Expr.Wf (retTy := retTy) Gv Gl Gf
      (b64EncodedLenBody usePad n₁) (b64EncodedLenBody usePad n₂) :=
  .let_ (.const _) fun _ _ => b64EncodedLenCore_wf (.head _) (.tail _ hn)

private theorem b32EncodedLenBody_wf {V₁ V₂ L₁ L₂ : HareTy → Type}
    {F₁ F₂ : List HareTy → HareTy → Type} {retTy : HareTy}
    {Gv : VarCtx V₁ V₂} {Gl : LblCtx L₁ L₂} {Gf : FnCtx F₁ F₂}
    (usePad : Bool) {n₁ : V₁ .size} {n₂ : V₂ .size}
    (hn : ⟨.size, n₁, n₂⟩ ∈ Gv) :
    Expr.Wf (retTy := retTy) Gv Gl Gf
      (b32EncodedLenBody usePad n₁) (b32EncodedLenBody usePad n₂) :=
  .let_ (.const _) fun _ _ => b32EncodedLenCore_wf (.head _) (.tail _ hn)

private theorem b64EncodeVariantBody_wf {V₁ V₂ L₁ L₂ : HareTy → Type}
    {F₁ F₂ : List HareTy → HareTy → Type} {retTy : HareTy}
    {Gv : VarCtx V₁ V₂} {Gl : LblCtx L₁ L₂} {Gf : FnCtx F₁ F₂}
    (flagsBV : BitVec 8) {fE₁ : F₁ [.u8, .u8] .u8} {fE₂ : F₂ [.u8, .u8] .u8}
    (hf : ⟨([.u8, .u8], .u8), fE₁, fE₂⟩ ∈ Gf)
    {d₁ : V₁ (.slice .u8)} {d₂ : V₂ (.slice .u8)}
    {s₁ : V₁ (.slice .u8)} {s₂ : V₂ (.slice .u8)}
    (hd : ⟨.slice .u8, d₁, d₂⟩ ∈ Gv) (hs : ⟨.slice .u8, s₁, s₂⟩ ∈ Gv) :
    Expr.Wf (retTy := retTy) Gv Gl Gf
      (b64EncodeVariantBody flagsBV fE₁ d₁ s₁) (b64EncodeVariantBody flagsBV fE₂ d₂ s₂) :=
  .let_ (.const _) fun _ _ => b64EncodeCore_wf hf (.tail _ hd) (.tail _ hs) (.head _)

private theorem b32EncodeVariantBody_wf {V₁ V₂ L₁ L₂ : HareTy → Type}
    {F₁ F₂ : List HareTy → HareTy → Type} {retTy : HareTy}
    {Gv : VarCtx V₁ V₂} {Gl : LblCtx L₁ L₂} {Gf : FnCtx F₁ F₂}
    (flagsBV : BitVec 8) {fE₁ : F₁ [.u8, .u8] .u8} {fE₂ : F₂ [.u8, .u8] .u8}
    (hf : ⟨([.u8, .u8], .u8), fE₁, fE₂⟩ ∈ Gf)
    {d₁ : V₁ (.slice .u8)} {d₂ : V₂ (.slice .u8)}
    {s₁ : V₁ (.slice .u8)} {s₂ : V₂ (.slice .u8)}
    (hd : ⟨.slice .u8, d₁, d₂⟩ ∈ Gv) (hs : ⟨.slice .u8, s₁, s₂⟩ ∈ Gv) :
    Expr.Wf (retTy := retTy) Gv Gl Gf
      (b32EncodeVariantBody flagsBV fE₁ d₁ s₁) (b32EncodeVariantBody flagsBV fE₂ d₂ s₂) :=
  .let_ (.const _) fun _ _ => b32EncodeCore_wf hf (.tail _ hd) (.tail _ hs) (.head _)

private theorem b64DecodeVariantBody_wf {V₁ V₂ L₁ L₂ : HareTy → Type}
    {F₁ F₂ : List HareTy → HareTy → Type} {retTy : HareTy}
    {Gv : VarCtx V₁ V₂} {Gl : LblCtx L₁ L₂} {Gf : FnCtx F₁ F₂}
    (flagsBV : BitVec 8)
    {fD₁ : F₁ [.u8, .u8] .u16} {fD₂ : F₂ [.u8, .u8] .u16}
    {fV₁ : F₁ [.slice .u8, .u8] .size} {fV₂ : F₂ [.slice .u8, .u8] .size}
    (hfD : ⟨([.u8, .u8], .u16), fD₁, fD₂⟩ ∈ Gf)
    (hfV : ⟨([.slice .u8, .u8], .size), fV₁, fV₂⟩ ∈ Gf)
    {d₁ : V₁ (.slice .u8)} {d₂ : V₂ (.slice .u8)}
    {s₁ : V₁ (.slice .u8)} {s₂ : V₂ (.slice .u8)}
    (hd : ⟨.slice .u8, d₁, d₂⟩ ∈ Gv) (hs : ⟨.slice .u8, s₁, s₂⟩ ∈ Gv) :
    Expr.Wf (retTy := retTy) Gv Gl Gf
      (b64DecodeVariantBody flagsBV fD₁ fV₁ d₁ s₁)
      (b64DecodeVariantBody flagsBV fD₂ fV₂ d₂ s₂) :=
  .let_ (.const _) fun _ _ => b64DecodeCore_wf hfD hfV (.tail _ hd) (.tail _ hs) (.head _)

private theorem b32DecodeVariantBody_wf {V₁ V₂ L₁ L₂ : HareTy → Type}
    {F₁ F₂ : List HareTy → HareTy → Type} {retTy : HareTy}
    {Gv : VarCtx V₁ V₂} {Gl : LblCtx L₁ L₂} {Gf : FnCtx F₁ F₂}
    (flagsBV : BitVec 8)
    {fD₁ : F₁ [.u8, .u8] .u16} {fD₂ : F₂ [.u8, .u8] .u16}
    {fV₁ : F₁ [.slice .u8, .u8] .size} {fV₂ : F₂ [.slice .u8, .u8] .size}
    (hfD : ⟨([.u8, .u8], .u16), fD₁, fD₂⟩ ∈ Gf)
    (hfV : ⟨([.slice .u8, .u8], .size), fV₁, fV₂⟩ ∈ Gf)
    {d₁ : V₁ (.slice .u8)} {d₂ : V₂ (.slice .u8)}
    {s₁ : V₁ (.slice .u8)} {s₂ : V₂ (.slice .u8)}
    (hd : ⟨.slice .u8, d₁, d₂⟩ ∈ Gv) (hs : ⟨.slice .u8, s₁, s₂⟩ ∈ Gv) :
    Expr.Wf (retTy := retTy) Gv Gl Gf
      (b32DecodeVariantBody flagsBV fD₁ fV₁ d₁ s₁)
      (b32DecodeVariantBody flagsBV fD₂ fV₂ d₂ s₂) :=
  .let_ (.const _) fun _ _ => b32DecodeCore_wf hfD hfV (.tail _ hd) (.tail _ hs) (.head _)

/-- Well-formedness of `base64Mod`. -/
public theorem base64Mod_wf : base64Mod.Wf := by
  intro V₁ V₂ L₁ L₂ F₁ F₂
  unfold base64Mod
  refine .letFn _ (fun _ _ => b64EncCharBody_wf (.head _) (.tail _ (.head _))) fun _ _ => ?_
  refine .letFn _ (fun _ _ => b64DecCharBody_wf (.head _) (.tail _ (.head _))) fun _ _ => ?_
  refine .letFn _ (fun _ _ => b64ValidateCountBody_wf (.head _) (.head _)
    (.tail _ (.head _))) fun _ _ => ?_
  refine .letFn _ (fun _ _ => b32EncCharBody_wf (.head _) (.tail _ (.head _))) fun _ _ => ?_
  refine .letFn _ (fun _ _ => b32DecCharBody_wf (.head _) (.tail _ (.head _))) fun _ _ => ?_
  refine .letFn _ (fun _ _ => b32ValidateCountBody_wf (.head _) (.head _)
    (.tail _ (.head _))) fun _ _ => ?_
  refine .letFn _ (fun _ _ => b64EncodedLenBody_wf true (.head _)) fun _ _ => ?_
  refine .letFn _ (fun _ _ => b64EncodedLenBody_wf false (.head _)) fun _ _ => ?_
  refine .letFn _ (fun _ _ => b64EncodeVariantBody_wf 2#8 (by hare_mem)
    (.head _) (.tail _ (.head _))) fun _ _ => ?_
  refine .letFn _ (fun _ _ => b64EncodeVariantBody_wf 3#8 (by hare_mem)
    (.head _) (.tail _ (.head _))) fun _ _ => ?_
  refine .letFn _ (fun _ _ => b64EncodeVariantBody_wf 0#8 (by hare_mem)
    (.head _) (.tail _ (.head _))) fun _ _ => ?_
  refine .letFn _ (fun _ _ => b64EncodeVariantBody_wf 1#8 (by hare_mem)
    (.head _) (.tail _ (.head _))) fun _ _ => ?_
  refine .letFn _ (fun _ _ => b64DecodeVariantBody_wf 2#8 (by hare_mem) (by hare_mem)
    (.head _) (.tail _ (.head _))) fun _ _ => ?_
  refine .letFn _ (fun _ _ => b64DecodeVariantBody_wf 3#8 (by hare_mem) (by hare_mem)
    (.head _) (.tail _ (.head _))) fun _ _ => ?_
  refine .letFn _ (fun _ _ => b64DecodeVariantBody_wf 0#8 (by hare_mem) (by hare_mem)
    (.head _) (.tail _ (.head _))) fun _ _ => ?_
  refine .letFn _ (fun _ _ => b64DecodeVariantBody_wf 1#8 (by hare_mem) (by hare_mem)
    (.head _) (.tail _ (.head _))) fun _ _ => ?_
  refine .letFn _ (fun _ _ => b32EncodedLenBody_wf true (.head _)) fun _ _ => ?_
  refine .letFn _ (fun _ _ => b32EncodedLenBody_wf false (.head _)) fun _ _ => ?_
  refine .letFn _ (fun _ _ => b32EncodeVariantBody_wf 2#8 (by hare_mem)
    (.head _) (.tail _ (.head _))) fun _ _ => ?_
  refine .letFn _ (fun _ _ => b32EncodeVariantBody_wf 3#8 (by hare_mem)
    (.head _) (.tail _ (.head _))) fun _ _ => ?_
  refine .letFn _ (fun _ _ => b32EncodeVariantBody_wf 0#8 (by hare_mem)
    (.head _) (.tail _ (.head _))) fun _ _ => ?_
  refine .letFn _ (fun _ _ => b32EncodeVariantBody_wf 1#8 (by hare_mem)
    (.head _) (.tail _ (.head _))) fun _ _ => ?_
  refine .letFn _ (fun _ _ => b32DecodeVariantBody_wf 2#8 (by hare_mem) (by hare_mem)
    (.head _) (.tail _ (.head _))) fun _ _ => ?_
  refine .letFn _ (fun _ _ => b32DecodeVariantBody_wf 3#8 (by hare_mem) (by hare_mem)
    (.head _) (.tail _ (.head _))) fun _ _ => ?_
  refine .letFn _ (fun _ _ => b32DecodeVariantBody_wf 0#8 (by hare_mem) (by hare_mem)
    (.head _) (.tail _ (.head _))) fun _ _ => ?_
  refine .letFn _ (fun _ _ => b32DecodeVariantBody_wf 1#8 (by hare_mem) (by hare_mem)
    (.head _) (.tail _ (.head _))) fun _ _ => ?_
  refine .export_ ?_
  repeat (first
    | exact LeanQbe.T.Frontend.Hare.TRel.nil_wf
    | apply LeanQbe.T.Frontend.Hare.TRel.cons_wf
    | exact .head _
    | apply List.Mem.tail)

private theorem b64EncodedLenBody_wp (usePad : Bool) {n : BitVec 64} {m : _root_.Mem 64}
    {Q : Post .size} {A : AbortPost} (h : b64EncodedLenSpec usePad (n, ()) m Q A) :
    Expr.Wp [] Q Q A (b64EncodedLenBody (V := Val) usePad n) m := by
  unfold b64EncodedLenBody
  refine wp_const (t := .bool) usePad m ?_
  exact b64EncodedLenCore_wp usePad n m Q Q A h

private theorem b32EncodedLenBody_wp (usePad : Bool) {n : BitVec 64} {m : _root_.Mem 64}
    {Q : Post .size} {A : AbortPost} (h : b32EncodedLenSpec usePad (n, ()) m Q A) :
    Expr.Wp [] Q Q A (b32EncodedLenBody (V := Val) usePad n) m := by
  unfold b32EncodedLenBody
  refine wp_const (t := .bool) usePad m ?_
  exact b32EncodedLenCore_wp usePad n m Q Q A h

private theorem b64EncodeVariantBody_wp (flagsBV : BitVec 8) {dst src : SliceVal}
    {m : _root_.Mem 64} {Q : Post HexEncodeRetTy} {A : AbortPost}
    (h : b64EncodeSpec ((flagsBV &&& 1#8) != 0#8) ((flagsBV &&& 2#8) != 0#8)
      (dst, src, ()) m Q A) :
    Expr.Wp [] Q Q A (b64EncodeVariantBody (V := Val) flagsBV b64EncCharSpec dst src) m := by
  unfold b64EncodeVariantBody
  refine wp_const (t := .u8) flagsBV m ?_
  rcases h with ⟨dbs, sbs, R, hm, hQ⟩
  refine b64EncodeCore_wp flagsBV (fun _ _ _ _ hQ' => hQ') hm ?_
  by_cases hlt : dbs.length < b64EncodedLenNat ((flagsBV &&& 2#8) != 0#8) sbs.length
  · simp only [hlt, ↓reduceIte]
    simpa only [b64EncodePureSpec, hlt, ↓reduceIte] using hQ
  · simp only [hlt, ↓reduceIte]
    simpa only [b64EncodePureSpec, hlt, ↓reduceIte, b64EncodeBytes_length] using hQ

private theorem b32EncodeVariantBody_wp (flagsBV : BitVec 8) {dst src : SliceVal}
    {m : _root_.Mem 64} {Q : Post HexEncodeRetTy} {A : AbortPost}
    (h : b32EncodeSpec ((flagsBV &&& 1#8) != 0#8) ((flagsBV &&& 2#8) != 0#8)
      (dst, src, ()) m Q A) :
    Expr.Wp [] Q Q A (b32EncodeVariantBody (V := Val) flagsBV b32EncCharSpec dst src) m := by
  unfold b32EncodeVariantBody
  refine wp_const (t := .u8) flagsBV m ?_
  rcases h with ⟨dbs, sbs, R, hm, hQ⟩
  refine b32EncodeCore_wp flagsBV (fun _ _ _ _ hQ' => hQ') hm ?_
  by_cases hlt : dbs.length < b32EncodedLenNat ((flagsBV &&& 2#8) != 0#8) sbs.length
  · simp only [hlt, ↓reduceIte]
    simpa only [b32EncodePureSpec, hlt, ↓reduceIte] using hQ
  · simp only [hlt, ↓reduceIte]
    simpa only [b32EncodePureSpec, hlt, ↓reduceIte, b32EncodeBytes_length] using hQ

private theorem b64DecodeVariantBody_wp (flagsBV : BitVec 8) {dst src : SliceVal}
    {m : _root_.Mem 64} {Q : Post HexDecodeRetTy} {A : AbortPost}
    (h : b64DecodeSpec ((flagsBV &&& 1#8) != 0#8) ((flagsBV &&& 2#8) != 0#8)
      (dst, src, ()) m Q A) :
    Expr.Wp [] Q Q A (b64DecodeVariantBody (V := Val) flagsBV
      b64DecCharSpec b64ValSpec dst src) m := by
  unfold b64DecodeVariantBody
  refine wp_const (t := .u8) flagsBV m ?_
  rcases h with ⟨dbs, sbs, R, hm, hQ⟩
  refine b64DecodeCore_wp flagsBV ?_ ?_ hm hQ
  · intro c Q' A' m' hP
    dsimp only [b64DecCharSpec]
    have hEq := b64DecCharPackedBV_eq flagsBV c.toBitVec
    exact hP _ hEq.1 fun d hd => ⟨hEq.2 d hd, (b64EncodeChar_decodeChar _ c d hd).2⟩
  · intro src' Q' A' m' sbs' R' hm' hNone hSome
    exact ⟨sbs', R', hm', hNone, hSome⟩

private theorem b32DecodeVariantBody_wp (flagsBV : BitVec 8) {dst src : SliceVal}
    {m : _root_.Mem 64} {Q : Post HexDecodeRetTy} {A : AbortPost}
    (h : b32DecodeSpec ((flagsBV &&& 1#8) != 0#8) ((flagsBV &&& 2#8) != 0#8)
      (dst, src, ()) m Q A) :
    Expr.Wp [] Q Q A (b32DecodeVariantBody (V := Val) flagsBV
      b32DecCharSpec b32ValSpec dst src) m := by
  unfold b32DecodeVariantBody
  refine wp_const (t := .u8) flagsBV m ?_
  rcases h with ⟨dbs, sbs, R, hm, hQ⟩
  refine b32DecodeCore_wp flagsBV ?_ ?_ hm hQ
  · intro c Q' A' m' hP
    dsimp only [b32DecCharSpec]
    have hEq := b32DecCharPackedBV_eq flagsBV c.toBitVec
    exact hP _ hEq.1 fun d hd => b32DecCharPackedBV_mask63 flagsBV c.toBitVec d hd
  · intro src' Q' A' m' sbs' R' hm' hNone hSome
    exact ⟨sbs', R', hm', hNone, hSome⟩

/-- Total abort-free WP correctness of `base64Mod` (`A := False`, `<= std3`). -/
public theorem base64Mod_wp : base64Mod.Wp base64Specs := by
  unfold ClosedModule.Wp base64Mod
  dsimp only [Module.Wp]
  refine ⟨b64EncCharSpec, fun ⟨flags, d, ()⟩ m Q A h =>
    (b64EncCharBody_wp flags d m Q Q A).mpr h, ?_⟩
  refine ⟨b64DecCharSpec, fun ⟨flags, c, ()⟩ m Q A h =>
    (b64DecCharBody_wp flags c m Q Q A).mpr h, ?_⟩
  refine ⟨b64ValSpec, fun ⟨src, flags, ()⟩ m Q A ⟨sbs, R, hm, hNone, hSome⟩ => ?_, ?_⟩
  · refine b64ValidateCountBody_wp flags ?_ hm hNone hSome
    intro c Q' A' m' hP
    have hEq := b64DecCharPackedBV_eq flags c.toBitVec
    exact hP _ hEq.1 fun d hd => ⟨hEq.2 d hd, (b64EncodeChar_decodeChar _ c d hd).2⟩
  refine ⟨b32EncCharSpec, fun ⟨flags, d, ()⟩ m Q A h =>
    (b32EncCharBody_wp flags d m Q Q A).mpr h, ?_⟩
  refine ⟨b32DecCharSpec, fun ⟨flags, c, ()⟩ m Q A h =>
    (b32DecCharBody_wp flags c m Q Q A).mpr h, ?_⟩
  refine ⟨b32ValSpec, fun ⟨src, flags, ()⟩ m Q A ⟨sbs, R, hm, hNone, hSome⟩ => ?_, ?_⟩
  · refine b32ValidateCountBody_wp flags ?_ hm hNone hSome
    intro c Q' A' m' hP
    have hEq := b32DecCharPackedBV_eq flags c.toBitVec
    exact hP _ hEq.1 fun d hd => b32DecCharPackedBV_mask63 flags c.toBitVec d hd
  refine ⟨b64EncodedLenSpec true, fun ⟨n, ()⟩ m Q A h => b64EncodedLenBody_wp true h, ?_⟩
  refine ⟨b64EncodedLenSpec false, fun ⟨n, ()⟩ m Q A h => b64EncodedLenBody_wp false h, ?_⟩
  refine ⟨b64EncodeSpec false true,
    fun ⟨dst, src, ()⟩ m Q A h => b64EncodeVariantBody_wp 2#8 h, ?_⟩
  refine ⟨b64EncodeSpec true true,
    fun ⟨dst, src, ()⟩ m Q A h => b64EncodeVariantBody_wp 3#8 h, ?_⟩
  refine ⟨b64EncodeSpec false false,
    fun ⟨dst, src, ()⟩ m Q A h => b64EncodeVariantBody_wp 0#8 h, ?_⟩
  refine ⟨b64EncodeSpec true false,
    fun ⟨dst, src, ()⟩ m Q A h => b64EncodeVariantBody_wp 1#8 h, ?_⟩
  refine ⟨b64DecodeSpec false true,
    fun ⟨dst, src, ()⟩ m Q A h => b64DecodeVariantBody_wp 2#8 h, ?_⟩
  refine ⟨b64DecodeSpec true true,
    fun ⟨dst, src, ()⟩ m Q A h => b64DecodeVariantBody_wp 3#8 h, ?_⟩
  refine ⟨b64DecodeSpec false false,
    fun ⟨dst, src, ()⟩ m Q A h => b64DecodeVariantBody_wp 0#8 h, ?_⟩
  refine ⟨b64DecodeSpec true false,
    fun ⟨dst, src, ()⟩ m Q A h => b64DecodeVariantBody_wp 1#8 h, ?_⟩
  refine ⟨b32EncodedLenSpec true, fun ⟨n, ()⟩ m Q A h => b32EncodedLenBody_wp true h, ?_⟩
  refine ⟨b32EncodedLenSpec false, fun ⟨n, ()⟩ m Q A h => b32EncodedLenBody_wp false h, ?_⟩
  refine ⟨b32EncodeSpec false true,
    fun ⟨dst, src, ()⟩ m Q A h => b32EncodeVariantBody_wp 2#8 h, ?_⟩
  refine ⟨b32EncodeSpec true true,
    fun ⟨dst, src, ()⟩ m Q A h => b32EncodeVariantBody_wp 3#8 h, ?_⟩
  refine ⟨b32EncodeSpec false false,
    fun ⟨dst, src, ()⟩ m Q A h => b32EncodeVariantBody_wp 0#8 h, ?_⟩
  refine ⟨b32EncodeSpec true false,
    fun ⟨dst, src, ()⟩ m Q A h => b32EncodeVariantBody_wp 1#8 h, ?_⟩
  refine ⟨b32DecodeSpec false true,
    fun ⟨dst, src, ()⟩ m Q A h => b32DecodeVariantBody_wp 2#8 h, ?_⟩
  refine ⟨b32DecodeSpec true true,
    fun ⟨dst, src, ()⟩ m Q A h => b32DecodeVariantBody_wp 3#8 h, ?_⟩
  refine ⟨b32DecodeSpec false false,
    fun ⟨dst, src, ()⟩ m Q A h => b32DecodeVariantBody_wp 0#8 h, ?_⟩
  refine ⟨b32DecodeSpec true false,
    fun ⟨dst, src, ()⟩ m Q A h => b32DecodeVariantBody_wp 1#8 h, ?_⟩
  repeat (first
    | exact LeanQbe.T.Frontend.Hare.TRel.nil_wf
    | apply LeanQbe.T.Frontend.Hare.TRel.cons_wf
    | exact (fun _ _ _ _ h => h))

/-- End-to-end verified compilation of `base64Mod` via `ClosedModule.toT_ok` (`<= std3`). -/
public theorem base64Mod_toT_ok :
    ∃ Γ : LeanQbe.T.Env,
      ModuleOk Γ base64TMod ∧
      TRel (fun sig spec sym => FnOk Γ sig.1 sig.2 spec sym)
        base64Specs base64Mod.exportSyms :=
  base64Mod.toT_ok base64Mod_wf base64Mod_wp

end LeanQbe.T.Frontend.Hare.Std
