/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.TargetStack
public import LeanQbe.T.RegaStack
public import LeanQbe.T.Main
public import LeanQbe.T.Rodata
import LeanQbe.T.WPLemmas
import LeanQbe.T.Logic.MemLemmas

/-!
# Arch-Free BoringSSL Stack-Args & CallTable Fixtures (`IC-5a`)

Shared, strictly arch-free (`0` Amd64/Arm64/Kraken.X64/Kraken.AArch64 imports, `<= std3`,
`0` `sorry`, `0` `unsafe`) fixtures, specs, kernel `Fn.Wf` / `Func.wpRo` / `Func.wp` proofs,
and an arch-generic linear stack-arg hint builder for three unmodified-arity BoringSSL
function families:

1. 13-arg `EVP_AEAD::seal_scatter` (`bssl_aead_seal_scatter_{aes,chacha,dispatch}`)
2. 10-arg `EVP_AEAD::open_gather` (`bssl_aead_open_gather_{aes,chacha,dispatch}`)
3. 7-arg virtual `EC_METHOD::mul` (`bssl_ec_method_mul_{p256,p384,dispatch}`)
-/

set_option autoImplicit false

open Std Std.ExtHashMap
open LeanQbe.T

namespace LeanQbeTest.T.Ic5StackArgs

/-! ## 1. `.rodata` Descriptor & Signatures / CallTables -/

/-- 8-byte aligned BoringSSL-style method descriptor in `.rodata` (16 bytes). -/
@[expose] public def ic5MethodDescDef : RodataDef :=
  RodataDef.ofU64s "bssl_ic5_method_desc" [0x4253534C5F494335, 0x000D000A00070001] (align := 8)

@[expose] public def ic5Rodata : List RodataDef := [ic5MethodDescDef]

@[expose] public def sealScatterSig : List Ty := List.replicate 13 i64
@[expose] public def openGatherSig : List Ty := List.replicate 10 i64
@[expose] public def ecMethodMulSig : List Ty := List.replicate 7 i64

@[expose] public def evp_aead_seal_scatter_tbl : CallTable :=
  ⟨"evp_aead_seal_scatter_tbl",
    ["bssl_aead_seal_scatter_aes", "bssl_aead_seal_scatter_chacha"]⟩

@[expose] public def evp_aead_open_gather_tbl : CallTable :=
  ⟨"evp_aead_open_gather_tbl",
    ["bssl_aead_open_gather_aes", "bssl_aead_open_gather_chacha"]⟩

@[expose] public def ec_method_mul_tbl : CallTable :=
  ⟨"ec_method_mul_tbl",
    ["bssl_ec_method_mul_p256", "bssl_ec_method_mul_p384"]⟩

@[expose] public def ic5Tables : List CallTable :=
  [evp_aead_seal_scatter_tbl, evp_aead_open_gather_tbl, ec_method_mul_tbl]

/-! ## 2. Pure Functional Reference Specifications -/

@[expose] public def sealScatterCt
    (wNonce wIn wExtra inLen extraInLen : BitVec 64) : BitVec 64 :=
  (((wNonce ^^^ wIn) ^^^ wExtra) ^^^ inLen) ^^^ extraInLen

@[expose] public def sealScatterTag (isChacha : Bool)
    (wNonce wIn wExtra inLen extraInLen wAd adLen nonceLen maxOutTagLen ctx : BitVec 64) :
    BitVec 64 :=
  let ct := sealScatterCt wNonce wIn wExtra inLen extraInLen
  let base := ((((ct ^^^ wAd) ^^^ adLen) ^^^ nonceLen) ^^^ maxOutTagLen) ^^^ ctx
  if isChacha then base ^^^ 0x5A#64 else base

@[expose] public def openGatherPt
    (wNonce wIn inLen nonceLen : BitVec 64) : BitVec 64 :=
  ((wNonce ^^^ wIn) ^^^ inLen) ^^^ nonceLen

@[expose] public def openGatherTag (isChacha : Bool)
    (wIn wAd adLen inTagLen ctx : BitVec 64) : BitVec 64 :=
  let base := (((wIn ^^^ wAd) ^^^ adLen) ^^^ inTagLen) ^^^ ctx
  if isChacha then base ^^^ 0x5A#64 else base

@[expose] public def ecMethodMulRes (isP384 : Bool)
    (wp pScalar gScalar group ctx thisVtable : BitVec 64) : BitVec 64 :=
  let base := (wp * pScalar + gScalar) ^^^ ((group + ctx) + thisVtable)
  if isP384 then base + 0x384#64 else base

/-! ## 3. BoringSSL IR Function Families (13-Arg, 10-Arg, 7-Arg) -/

/-- Shared 13-arg `EVP_AEAD::seal_scatter` body parameterized by `isChacha`. -/
@[expose] public def bsslAeadSealScatterBody (isChacha : Bool) : Func sealScatterSig [i64] :=
  fun V _ (ctx, out, outTag, outTagLen, maxOutTagLen, nonce, nonceLen,
           inBuf, inLen, extraIn, extraInLen, ad, adLen, ()) =>
    .load i64 (.var nonce) fun wNonce =>
    .load i64 (.var inBuf) fun wIn =>
    .load i64 (.var extraIn) fun wExtra =>
    .load i64 (.var ad) fun wAd =>
    .let_ ⟨.xor i64, (.var wNonce, .var wIn, ())⟩ fun (c0, ()) =>
    .let_ ⟨.xor i64, (.var c0, .var wExtra, ())⟩ fun (c1, ()) =>
    .let_ ⟨.xor i64, (.var c1, .var inLen, ())⟩ fun (c2, ()) =>
    .let_ ⟨.xor i64, (.var c2, .var extraInLen, ())⟩ fun (ct, ()) =>
    .let_ ⟨.xor i64, (.var ct, .var wAd, ())⟩ fun (t0, ()) =>
    .let_ ⟨.xor i64, (.var t0, .var adLen, ())⟩ fun (t1, ()) =>
    .let_ ⟨.xor i64, (.var t1, .var nonceLen, ())⟩ fun (t2, ()) =>
    .let_ ⟨.xor i64, (.var t2, .var maxOutTagLen, ())⟩ fun (t3, ()) =>
    .let_ ⟨.xor i64, (.var t3, .var ctx, ())⟩ fun (t4, ()) =>
    let finishStore (tag : V i64) :=
      .store (t := i64) (.var ct) (.var out)
      (.store (t := i64) (.var tag) (.var outTag)
        (.store (t := i64) (.imm 16#64) (.var outTagLen)
          (.ret (.imm 1#64, ()))))
    if isChacha then
      .let_ ⟨.xor i64, (.var t4, .imm 0x5A#64, ())⟩ fun (tag, ()) => finishStore tag
    else
      finishStore t4

/-- Shared 10-arg `EVP_AEAD::open_gather` body parameterized by `isChacha`. -/
@[expose] public def bsslAeadOpenGatherBody (isChacha : Bool) : Func openGatherSig [i64] :=
  fun V _ (ctx, out, nonce, nonceLen, inBuf, inLen, inTag, inTagLen, ad, adLen, ()) =>
    .load i64 (.var nonce) fun wNonce =>
    .load i64 (.var inBuf) fun wIn =>
    .load i64 (.var inTag) fun wTag =>
    .load i64 (.var ad) fun wAd =>
    .let_ ⟨.xor i64, (.var wNonce, .var wIn, ())⟩ fun (p0, ()) =>
    .let_ ⟨.xor i64, (.var p0, .var inLen, ())⟩ fun (p1, ()) =>
    .let_ ⟨.xor i64, (.var p1, .var nonceLen, ())⟩ fun (pt, ()) =>
    .let_ ⟨.xor i64, (.var wIn, .var wAd, ())⟩ fun (e0, ()) =>
    .let_ ⟨.xor i64, (.var e0, .var adLen, ())⟩ fun (e1, ()) =>
    .let_ ⟨.xor i64, (.var e1, .var inTagLen, ())⟩ fun (e2, ()) =>
    .let_ ⟨.xor i64, (.var e2, .var ctx, ())⟩ fun (e3, ()) =>
    let finishVerify (expectedTag : V i64) :=
      .store (t := i64) (.var pt) (.var out)
      (.let_ ⟨.xor i64, (.var wTag, .var expectedTag, ())⟩ fun (diff, ()) =>
        .ret (.var diff, ()))
    if isChacha then
      .let_ ⟨.xor i64, (.var e3, .imm 0x5A#64, ())⟩ fun (e4, ()) => finishVerify e4
    else
      finishVerify e3

/-- Shared 7-arg virtual `EC_METHOD::mul` body parameterized by `isP384`. -/
@[expose] public def bsslEcMethodMulBody (isP384 : Bool) : Func ecMethodMulSig [i64] :=
  fun V _ (thisVtable, group, r, gScalar, p, pScalar, ctx, ()) =>
    .load i64 (.var p) fun wp =>
    .let_ ⟨.mul i64, (.var wp, .var pScalar, ())⟩ fun (prod, ()) =>
    .let_ ⟨.add i64, (.var prod, .var gScalar, ())⟩ fun (sum, ()) =>
    .let_ ⟨.add i64, (.var group, .var ctx, ())⟩ fun (gc, ()) =>
    .let_ ⟨.add i64, (.var gc, .var thisVtable, ())⟩ fun (gcv, ()) =>
    .let_ ⟨.xor i64, (.var sum, .var gcv, ())⟩ fun (res0, ()) =>
    let finishMul (res : V i64) :=
      .store (t := i64) (.var res) (.var r) (.ret (.var res, ()))
    if isP384 then
      .let_ ⟨.add i64, (.var res0, .imm 0x384#64, ())⟩ fun (res, ()) => finishMul res
    else
      finishMul res0

/-- Generic `callTable` dispatcher truncating the leading `i64` parameter to `i32` table index
and forwarding all `i64 :: rest` arguments unchanged. -/
@[expose] public def mkIdxDispatchBody (tbl : CallTable) (rest : List Ty) :
    Func (i64 :: rest) [i64] :=
  fun _ _ args =>
    .let_ ⟨.trunc 64 32, (.var args.1, ())⟩ fun (idx, ()) =>
    .callTable tbl (as := i64 :: rest) (bs := [i64]) (.var idx)
      (args.map fun _ v => .var v)
      fun (res, ()) => .ret (.var res, ())

@[expose] public def bsslAeadSealScatterAes : Func sealScatterSig [i64] :=
  bsslAeadSealScatterBody false
@[expose] public def bsslAeadSealScatterChacha : Func sealScatterSig [i64] :=
  bsslAeadSealScatterBody true
@[expose] public def bsslAeadSealScatterDispatch : Func sealScatterSig [i64] :=
  mkIdxDispatchBody evp_aead_seal_scatter_tbl (List.replicate 12 i64)

@[expose] public def bsslAeadOpenGatherAes : Func openGatherSig [i64] :=
  bsslAeadOpenGatherBody false
@[expose] public def bsslAeadOpenGatherChacha : Func openGatherSig [i64] :=
  bsslAeadOpenGatherBody true
@[expose] public def bsslAeadOpenGatherDispatch : Func openGatherSig [i64] :=
  mkIdxDispatchBody evp_aead_open_gather_tbl (List.replicate 9 i64)

@[expose] public def bsslEcMethodMulP256 : Func ecMethodMulSig [i64] :=
  bsslEcMethodMulBody false
@[expose] public def bsslEcMethodMulP384 : Func ecMethodMulSig [i64] :=
  bsslEcMethodMulBody true
@[expose] public def bsslEcMethodMulDispatch : Func ecMethodMulSig [i64] :=
  mkIdxDispatchBody ec_method_mul_tbl (List.replicate 6 i64)

@[expose] public def bsslAeadSealScatterAesFn : Fn :=
  ⟨"bssl_aead_seal_scatter_aes", sealScatterSig, [i64], bsslAeadSealScatterAes⟩
@[expose] public def bsslAeadSealScatterChachaFn : Fn :=
  ⟨"bssl_aead_seal_scatter_chacha", sealScatterSig, [i64], bsslAeadSealScatterChacha⟩
@[expose] public def bsslAeadSealScatterDispatchFn : Fn :=
  ⟨"bssl_aead_seal_scatter_dispatch", sealScatterSig, [i64], bsslAeadSealScatterDispatch⟩

@[expose] public def bsslAeadOpenGatherAesFn : Fn :=
  ⟨"bssl_aead_open_gather_aes", openGatherSig, [i64], bsslAeadOpenGatherAes⟩
@[expose] public def bsslAeadOpenGatherChachaFn : Fn :=
  ⟨"bssl_aead_open_gather_chacha", openGatherSig, [i64], bsslAeadOpenGatherChacha⟩
@[expose] public def bsslAeadOpenGatherDispatchFn : Fn :=
  ⟨"bssl_aead_open_gather_dispatch", openGatherSig, [i64], bsslAeadOpenGatherDispatch⟩

@[expose] public def bsslEcMethodMulP256Fn : Fn :=
  ⟨"bssl_ec_method_mul_p256", ecMethodMulSig, [i64], bsslEcMethodMulP256⟩
@[expose] public def bsslEcMethodMulP384Fn : Fn :=
  ⟨"bssl_ec_method_mul_p384", ecMethodMulSig, [i64], bsslEcMethodMulP384⟩
@[expose] public def bsslEcMethodMulDispatchFn : Fn :=
  ⟨"bssl_ec_method_mul_dispatch", ecMethodMulSig, [i64], bsslEcMethodMulDispatch⟩

@[expose] public def ic5Module : Module :=
  { fns :=
      [ bsslAeadSealScatterAesFn
      , bsslAeadSealScatterChachaFn
      , bsslAeadSealScatterDispatchFn
      , bsslAeadOpenGatherAesFn
      , bsslAeadOpenGatherChachaFn
      , bsslAeadOpenGatherDispatchFn
      , bsslEcMethodMulP256Fn
      , bsslEcMethodMulP384Fn
      , bsslEcMethodMulDispatchFn
      ]
    rodata := ic5Rodata }

/-! ## 4. Closed-Form Specifications & `ic5Env` -/

@[expose] public def sealScatterSpec (isChacha : Bool) : Spec sealScatterSig [i64] :=
  fun (ctx, out, outTag, outTagLen, maxOutTagLen, nonce, nonceLen,
       inBuf, inLen, extraIn, extraInLen, ad, adLen, ()) m Q _ =>
    ∃ vOut vTag vLen wNonce wIn wExtra wAd F,
      (cell64 out vOut ⋆ cell64 outTag vTag ⋆ cell64 outTagLen vLen ⋆
       cell64 nonce wNonce ⋆ cell64 inBuf wIn ⋆ cell64 extraIn wExtra ⋆
       cell64 ad wAd ⋆ F) m ∧
      ∀ m',
        let ct := sealScatterCt wNonce wIn wExtra inLen extraInLen
        let tag := sealScatterTag isChacha wNonce wIn wExtra inLen extraInLen
          wAd adLen nonceLen maxOutTagLen ctx
        (cell64 out ct ⋆ cell64 outTag tag ⋆ cell64 outTagLen 16#64 ⋆
         cell64 nonce wNonce ⋆ cell64 inBuf wIn ⋆ cell64 extraIn wExtra ⋆
         cell64 ad wAd ⋆ F) m' →
        Q (1#64, ()) m'

@[expose] public def sealScatterDispatchSpec : Spec sealScatterSig [i64] :=
  fun xs m Q X =>
    (xs.1.setWidth 32 = 0#32 ∧ sealScatterSpec false xs m Q X) ∨
    (xs.1.setWidth 32 = 1#32 ∧ sealScatterSpec true xs m Q X)

@[expose] public def openGatherSpec (isChacha : Bool) : Spec openGatherSig [i64] :=
  fun (ctx, out, nonce, nonceLen, inBuf, inLen, inTag, inTagLen, ad, adLen, ()) m Q _ =>
    ∃ vOut wNonce wIn wTag wAd F,
      (cell64 out vOut ⋆ cell64 nonce wNonce ⋆ cell64 inBuf wIn ⋆
       cell64 inTag wTag ⋆ cell64 ad wAd ⋆ F) m ∧
      ∀ m',
        let pt := openGatherPt wNonce wIn inLen nonceLen
        let expectedTag := openGatherTag isChacha wIn wAd adLen inTagLen ctx
        (cell64 out pt ⋆ cell64 nonce wNonce ⋆ cell64 inBuf wIn ⋆
         cell64 inTag wTag ⋆ cell64 ad wAd ⋆ F) m' →
        Q (wTag ^^^ expectedTag, ()) m'

@[expose] public def openGatherDispatchSpec : Spec openGatherSig [i64] :=
  fun xs m Q X =>
    (xs.1.setWidth 32 = 0#32 ∧ openGatherSpec false xs m Q X) ∨
    (xs.1.setWidth 32 = 1#32 ∧ openGatherSpec true xs m Q X)

@[expose] public def ecMethodMulSpec (isP384 : Bool) : Spec ecMethodMulSig [i64] :=
  fun (thisVtable, group, r, gScalar, p, pScalar, ctx, ()) m Q _ =>
    ∃ vR wp F,
      (cell64 r vR ⋆ cell64 p wp ⋆ F) m ∧
      ∀ m',
        let res := ecMethodMulRes isP384 wp pScalar gScalar group ctx thisVtable
        (cell64 r res ⋆ cell64 p wp ⋆ F) m' →
        Q (res, ()) m'

@[expose] public def ecMethodMulDispatchSpec : Spec ecMethodMulSig [i64] :=
  fun xs m Q X =>
    (xs.1.setWidth 32 = 0#32 ∧ ecMethodMulSpec false xs m Q X) ∨
    (xs.1.setWidth 32 = 1#32 ∧ ecMethodMulSpec true xs m Q X)

@[expose] public def ic5Env : Env
  | "bssl_aead_seal_scatter_aes",
      [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64,
       .bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64],
      [.bits 64] => sealScatterSpec false
  | "bssl_aead_seal_scatter_chacha",
      [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64,
       .bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64],
      [.bits 64] => sealScatterSpec true
  | "bssl_aead_seal_scatter_dispatch",
      [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64,
       .bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64],
      [.bits 64] => sealScatterDispatchSpec
  | "bssl_aead_open_gather_aes",
      [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64,
       .bits 64, .bits 64, .bits 64, .bits 64, .bits 64],
      [.bits 64] => openGatherSpec false
  | "bssl_aead_open_gather_chacha",
      [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64,
       .bits 64, .bits 64, .bits 64, .bits 64, .bits 64],
      [.bits 64] => openGatherSpec true
  | "bssl_aead_open_gather_dispatch",
      [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64,
       .bits 64, .bits 64, .bits 64, .bits 64, .bits 64],
      [.bits 64] => openGatherDispatchSpec
  | "bssl_ec_method_mul_p256",
      [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64],
      [.bits 64] => ecMethodMulSpec false
  | "bssl_ec_method_mul_p384",
      [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64],
      [.bits 64] => ecMethodMulSpec true
  | "bssl_ec_method_mul_dispatch",
      [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64],
      [.bits 64] => ecMethodMulDispatchSpec
  | _, _, _ => fun _ _ _ _ => False

/-! ## 5. Acyclicity, Well-Formedness (`Fn.Wf`), and `Func.wpRo` / `Func.wp` Proofs -/

public theorem ic5Module_acyclic : ic5Module.checkAcyclic = true := by
  decide

public theorem ic5Module_acyclicRo : ic5Module.checkAcyclicRo = true := by
  decide

private theorem trel_argRel_map_var {V₁ V₂ : Ty → Type} :
    ∀ {ts : List Ty} (G : Ctx V₁ V₂) (xs₁ : Tup V₁ ts) (xs₂ : Tup V₂ ts),
      (∀ {t} {v₁ : V₁ t} {v₂ : V₂ t}, ⟨t, v₁, v₂⟩ ∈ Tup.zip xs₁ xs₂ → ⟨t, v₁, v₂⟩ ∈ G) →
      TRel (ArgRel G) (xs₁.map fun _ v => .var v) (xs₂.map fun _ v => .var v)
  | [], _, (), (), _ => .nil
  | _ :: _, G, (_, _), (_, _), hsub =>
    .cons (.var (hsub List.mem_cons_self))
      (trel_argRel_map_var G _ _ fun h => hsub (List.mem_cons_of_mem _ h))

private theorem bsslAeadSealScatterBody_wf (isChacha : Bool) :
    Func.Wf (bsslAeadSealScatterBody isChacha) := by
  cases isChacha <;>
    (dsimp only [Func.Wf, bsslAeadSealScatterBody, sealScatterSig, List.replicate]; t_wf_tac)

private theorem bsslAeadOpenGatherBody_wf (isChacha : Bool) :
    Func.Wf (bsslAeadOpenGatherBody isChacha) := by
  cases isChacha <;>
    (dsimp only [Func.Wf, bsslAeadOpenGatherBody, openGatherSig, List.replicate]; t_wf_tac)

private theorem bsslEcMethodMulBody_wf (isP384 : Bool) :
    Func.Wf (bsslEcMethodMulBody isP384) := by
  cases isP384 <;>
    (dsimp only [Func.Wf, bsslEcMethodMulBody, ecMethodMulSig, List.replicate]; t_wf_tac)

private theorem mkIdxDispatchBody_wf (tbl : CallTable) (rest : List Ty) :
    Func.Wf (mkIdxDispatchBody tbl rest) := by
  intro V₁ V₂ L₁ L₂ xs₁ xs₂
  dsimp only [mkIdxDispatchBody]
  refine .let_ (.mk (.trunc 64 32) (.cons (.var List.mem_cons_self) .nil)) fun idx₁ idx₂ => ?_
  refine .callTable tbl (.var (List.mem_append_left _ List.mem_cons_self))
    (trel_argRel_map_var _ xs₁ xs₂ fun h => List.mem_append_right _ h) fun res₁ res₂ => ?_
  refine .ret (.cons (.var ?_) .nil)
  simp [Tup.zip]

public theorem bsslAeadSealScatterAesFn_wf : bsslAeadSealScatterAesFn.Wf :=
  bsslAeadSealScatterBody_wf false
public theorem bsslAeadSealScatterChachaFn_wf : bsslAeadSealScatterChachaFn.Wf :=
  bsslAeadSealScatterBody_wf true
public theorem bsslAeadSealScatterDispatchFn_wf : bsslAeadSealScatterDispatchFn.Wf :=
  mkIdxDispatchBody_wf evp_aead_seal_scatter_tbl _

public theorem bsslAeadOpenGatherAesFn_wf : bsslAeadOpenGatherAesFn.Wf :=
  bsslAeadOpenGatherBody_wf false
public theorem bsslAeadOpenGatherChachaFn_wf : bsslAeadOpenGatherChachaFn.Wf :=
  bsslAeadOpenGatherBody_wf true
public theorem bsslAeadOpenGatherDispatchFn_wf : bsslAeadOpenGatherDispatchFn.Wf :=
  mkIdxDispatchBody_wf evp_aead_open_gather_tbl _

public theorem bsslEcMethodMulP256Fn_wf : bsslEcMethodMulP256Fn.Wf :=
  bsslEcMethodMulBody_wf false
public theorem bsslEcMethodMulP384Fn_wf : bsslEcMethodMulP384Fn.Wf :=
  bsslEcMethodMulBody_wf true
public theorem bsslEcMethodMulDispatchFn_wf : bsslEcMethodMulDispatchFn.Wf :=
  mkIdxDispatchBody_wf ec_method_mul_tbl _

public theorem ic5Module_wf : ∀ f ∈ ic5Module.fns, f.Wf := by
  intro f hf
  simp only [ic5Module, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact bsslAeadSealScatterAesFn_wf
  · exact bsslAeadSealScatterChachaFn_wf
  · exact bsslAeadSealScatterDispatchFn_wf
  · exact bsslAeadOpenGatherAesFn_wf
  · exact bsslAeadOpenGatherChachaFn_wf
  · exact bsslAeadOpenGatherDispatchFn_wf
  · exact bsslEcMethodMulP256Fn_wf
  · exact bsslEcMethodMulP384Fn_wf
  · exact bsslEcMethodMulDispatchFn_wf

private theorem mapM_id_eq_some_mono {α : Type} :
    ∀ {xs ys : List (Option α)} {vs : List α} (hlen : xs.length = ys.length),
      (∀ i (hi : i < xs.length) v, xs[i] = some v → ys[i]'(hlen ▸ hi) = some v) →
      xs.mapM id = some vs → ys.mapM id = some vs
  | [], [], _, _, _, h => h
  | x :: xs, y :: ys, vs, hlen, hsub, h => by
    have hlen' : xs.length = ys.length := by simpa using hlen
    cases hx : x with
    | none => simp [List.mapM_cons, hx] at h
    | some v =>
      have hy : y = some v := hsub 0 (by simp) v (by simpa using hx)
      rw [hx] at h
      simp only [List.mapM_cons, id_eq, Option.bind_eq_bind, Option.bind_some,
        Option.pure_def, hy] at h ⊢
      cases hxs : List.mapM id xs with
      | none => simp [hxs] at h
      | some rs =>
        rw [hxs] at h
        have hys : List.mapM id ys = some rs :=
          mapM_id_eq_some_mono hlen'
            (fun i hi w hw => hsub (i + 1) (Nat.succ_lt_succ hi) w hw) hxs
        simpa [hys] using h
  | [], _ :: _, _, hlen, _, _ => by simp at hlen
  | _ :: _, [], _, hlen, _, _ => by simp at hlen

private theorem loadVal_roLoadMem_of_mem {ro m : Mem 64} {t : Ty} {a : BitVec 64} {v : Val t}
    (h : loadVal m t a = some v) : loadVal (roLoadMem ro m) t a = some v := by
  unfold loadVal at h ⊢
  simp only [Option.bind_eq_some_iff] at h ⊢
  rcases h with ⟨i, hi, hv⟩
  refine ⟨i, ?_, hv⟩
  rw [mem_loadInt_def] at hi ⊢
  simp only [Option.map_eq_some_iff] at hi ⊢
  rcases hi with ⟨bs, hbs, rfl⟩
  refine ⟨bs, ?_, rfl⟩
  rw [mem_loadBytes_def] at hbs ⊢
  refine mapM_id_eq_some_mono (by simp) (fun j hj b hb => ?_) hbs
  simp only [List.length_map, List.length_range] at hj
  simp only [List.getElem_map, List.getElem_range] at hb ⊢
  rw [ExtHashMap.get?_eq_getElem?] at hb ⊢
  simp [roLoadMem, ExtHashMap.union_eq, ExtHashMap.getElem?_union, hb]

private theorem loadVal_ro_cell64 {ro : RoState} {a v : BitVec 64} {R : Mem 64 → Prop}
    {m : Mem 64} (h : (cell64 a v ⋆ R) m) :
    loadVal (roLoadMem ro.mem m) i64 a = some v :=
  loadVal_roLoadMem_of_mem (loadVal_cell64 h)

private theorem roLoadMem_empty (m : Mem 64) : roLoadMem (∅ : Mem 64) m = m := by
  apply ExtHashMap.ext_getElem?
  intro k
  simp [roLoadMem, ExtHashMap.union_eq, ExtHashMap.getElem?_union]

private theorem wp_iff_wpRo_empty_aux {Γ : Env} {rs : List Ty} (e : Expr Val Cont rs) :
    ∀ {Q : Post rs} {X : XPost} (m : Mem 64),
      wp Γ Q X e m ↔ wpRo RoState.empty Γ Q X e m := by
  induction e using Expr.induct with
  | let_ op k ih =>
    intro Q X m; dsimp only [wp, wpRo]
    exact ⟨Op.wp_mono (fun r => (ih r m).mp), Op.wp_mono (fun r => (ih r m).mpr)⟩
  | roAddr _ _ _ => intro Q X m; simp [wp, wpRo, RoState.empty]
  | fnAddr _ _ _ => intro Q X m; simp [wp, wpRo]
  | load t a k ih =>
    intro Q X m; dsimp only [wp, wpRo, RoState.empty]; rw [roLoadMem_empty]
    exact exists_congr fun v => and_congr_right fun _ => ih v m
  | store v a k ih =>
    intro Q X m; dsimp only [wp, wpRo]; exact and_congr_right fun _ => ih _
  | call f args k ih =>
    intro Q X m; dsimp only [wp, wpRo]
    exact exists_congr fun P => exists_congr fun E =>
      and_congr_right fun _ => and_congr_left fun _ =>
        forall₂_congr fun r m' => imp_congr_right fun _ => ih r m'
  | callTable tbl idx args k ih =>
    intro Q X m; dsimp only [wp, wpRo]
    exact exists_congr fun f => and_congr_right fun _ =>
      exists_congr fun P => exists_congr fun E =>
        and_congr_right fun _ => and_congr_left fun _ =>
          forall₂_congr fun r m' => imp_congr_right fun _ => ih r m'
  | callInd _ _ _ _ => intro Q X m; simp [wp, wpRo]
  | stackalloc size align body k ihb ihk =>
    intro Q X m; dsimp only [wp, wpRo]
    refine and_congr_right fun _ => forall_congr' fun p => forall_congr' fun bs =>
      imp_congr_right fun _ => imp_congr_right fun _ => ?_
    have hempty : (bs.At p).inter RoState.empty.mem = ∅ := by
      apply ExtHashMap.ext_getElem?; intro k
      simp [RoState.empty, ExtHashMap.inter_eq]
    rw [imp_iff_right hempty]
    refine forall_congr' fun m_all =>
      imp_congr_right fun _ => forall_congr' fun done => imp_congr ?_ (ihb p done m_all)
    exact forall₂_congr fun res m_out => imp_congr_left
      (exists_congr fun m' => and_congr_right fun _ => ihk res m')
  | jnz c t e iht ihe =>
    intro Q X m; dsimp only [wp, wpRo]
    exact and_congr (imp_congr_right fun _ => iht m) (imp_congr_right fun _ => ihe m)
  | jump _ _ | ret _ | exit _ _ | hlt => intro _ _ _; rfl
  | group bodies k ihb ihk =>
    intro Q X m; dsimp only [wp, wpRo]
    refine forall_congr' fun Js => ?_
    have hcl : Closed Γ Q X (bodies Js) Js ↔ ClosedRo RoState.empty Γ Q X (bodies Js) Js := by
      rw [closed_iff, closedRo_iff]
      exact forall₃_congr fun _ i xs => forall_congr' fun m' => imp_congr_left (ihb Js i xs m')
    exact imp_congr hcl (ihk Js m)

private theorem vals_tupMap_var :
    ∀ {ts : List Ty} (xs : Tup Val ts), vals (xs.map fun _ v => .var v) = xs
  | [], () => rfl
  | _ :: _, (_, xs) => by simp [Tup.map, vals, Arg.val, vals_tupMap_var xs]

private theorem mkIdxDispatchBody_wpRo {ro : RoState} {Γ : Env} {tbl : CallTable}
    {rest : List Ty} {xs : Tup Val (i64 :: rest)} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    {f : Sym} (hget : tbl.targets[(xs.1.setWidth 32).toNat]? = some f)
    (hspec : Γ f (i64 :: rest) [i64] xs m Q X) :
    Func.wpRo ro Γ (mkIdxDispatchBody tbl rest) xs m Q X := by
  dsimp only [Func.wpRo, mkIdxDispatchBody, wpRo, Op.wp, OpCode.wp, Arg.val]
  refine ⟨f, hget, Q, X, ?_, ?_, fun _ _ _ _ h => h⟩
  · simpa only [vals_tupMap_var] using hspec
  · rintro ⟨r, ⟨⟩⟩ m' hQ
    exact hQ

private theorem load_from_4 {m : Mem 64} {ro : RoState} {a b c d : BitVec 64}
    {va vb vc vd : BitVec 64} {R : Mem 64 → Prop}
    (hm : ((cell64 a va ⋆ cell64 b vb ⋆ cell64 c vc ⋆ cell64 d vd) ⋆ R) m) :
    loadVal (roLoadMem ro.mem m) i64 a = some va ∧
    loadVal (roLoadMem ro.mem m) i64 b = some vb ∧
    loadVal (roLoadMem ro.mem m) i64 c = some vc ∧
    loadVal (roLoadMem ro.mem m) i64 d = some vd := by
  have h1 : (cell64 a va ⋆ ((cell64 b vb ⋆ cell64 c vc ⋆ cell64 d vd) ⋆ R)) m := by sep_ac hm
  have h2 : (cell64 b vb ⋆ ((cell64 a va ⋆ cell64 c vc ⋆ cell64 d vd) ⋆ R)) m := by sep_ac hm
  have h3 : (cell64 c vc ⋆ ((cell64 a va ⋆ cell64 b vb ⋆ cell64 d vd) ⋆ R)) m := by sep_ac hm
  have h4 : (cell64 d vd ⋆ ((cell64 a va ⋆ cell64 b vb ⋆ cell64 c vc) ⋆ R)) m := by sep_ac hm
  exact ⟨loadVal_ro_cell64 h1, loadVal_ro_cell64 h2, loadVal_ro_cell64 h3, loadVal_ro_cell64 h4⟩

private theorem store3_cell64 {m : Mem 64} {a b c : BitVec 64}
    {v1 v2 v3 w1 w2 w3 : BitVec 64} {R : Mem 64 → Prop}
    (hm : ((cell64 a v1 ⋆ cell64 b v2 ⋆ cell64 c v3) ⋆ R) m) :
    storeOk m i64 a ∧
    storeOk (storeMem m i64 a w1) i64 b ∧
    storeOk (storeMem (storeMem m i64 a w1) i64 b w2) i64 c ∧
    ((cell64 a w1 ⋆ cell64 b w2 ⋆ cell64 c w3) ⋆ R)
      (storeMem (storeMem (storeMem m i64 a w1) i64 b w2) i64 c w3) := by
  have h1 : (cell64 a v1 ⋆ (cell64 b v2 ⋆ cell64 c v3 ⋆ R)) m := by sep_ac hm
  obtain ⟨hs1, hm1⟩ := store_cell64 w1 h1
  have h2 : (cell64 b v2 ⋆ (cell64 a w1 ⋆ cell64 c v3 ⋆ R)) (storeMem m i64 a w1) := by sep_ac hm1
  obtain ⟨hs2, hm2⟩ := store_cell64 w2 h2
  have h3 : (cell64 c v3 ⋆ (cell64 a w1 ⋆ cell64 b w2 ⋆ R))
      (storeMem (storeMem m i64 a w1) i64 b w2) := by sep_ac hm2
  obtain ⟨hs3, hm3⟩ := store_cell64 w3 h3
  exact ⟨hs1, hs2, hs3, by sep_ac hm3⟩

private theorem sep_group7 (a b c d e f g F : Mem 64 → Prop) :
    (a ⋆ b ⋆ c ⋆ d ⋆ e ⋆ f ⋆ g ⋆ F) = (((a ⋆ b ⋆ c) ⋆ (d ⋆ e ⋆ f ⋆ g)) ⋆ F) := by
  simp only [sep_assoc]

private theorem sep_group5 (a b c d e F : Mem 64 → Prop) :
    (a ⋆ b ⋆ c ⋆ d ⋆ e ⋆ F) = ((a ⋆ (b ⋆ c ⋆ d ⋆ e)) ⋆ F) := by
  simp only [sep_assoc]

private theorem wpRo_load64 {ro : RoState} {Γ : Env} {rs : List Ty} {a v : BitVec 64}
    {k : Val i64 → Expr Val Cont rs} {m : Mem 64} {Q : Post rs} {X : XPost}
    (hl : loadVal (roLoadMem ro.mem m) i64 a = some v) (hk : wpRo ro Γ Q X (k v) m) :
    wpRo ro Γ Q X (.load i64 (.var a) k) m := ⟨v, hl, hk⟩

private theorem wpRo_xor64 {ro : RoState} {Γ : Env} {rs : List Ty} {a b : Arg Val i64}
    {k : Tup Val [i64] → Expr Val Cont rs} {m : Mem 64} {Q : Post rs} {X : XPost}
    (hk : wpRo ro Γ Q X (k (a.val ^^^ b.val, ())) m) :
    wpRo ro Γ Q X (.let_ ⟨.xor i64, (a, b, ())⟩ k) m := hk

private theorem wpRo_store64 {ro : RoState} {Γ : Env} {rs : List Ty} {v a : Arg Val i64}
    {k : Expr Val Cont rs} {m : Mem 64} {Q : Post rs} {X : XPost}
    (hs : storeOk m i64 a.val) (hk : wpRo ro Γ Q X k (storeMem m i64 a.val v.val)) :
    wpRo ro Γ Q X (.store (t := i64) v a k) m := ⟨hs, hk⟩

private theorem bsslAeadSealScatterBody_wpRo (isChacha : Bool) (ro : RoState) (Γ : Env) :
    ∀ xs m Q X, sealScatterSpec isChacha xs m Q X →
      Func.wpRo ro Γ (bsslAeadSealScatterBody isChacha) xs m Q X := by
  rintro ⟨ctx, out, outTag, outTagLen, maxOutTagLen, nonce, nonceLen,
          inBuf, inLen, extraIn, extraInLen, ad, adLen, ⟨⟩⟩ m Q X
    ⟨vOut, vTag, vLen, wNonce, wIn, wExtra, wAd, F, hm, hQ⟩
  let pOut := cell64 out vOut ⋆ cell64 outTag vTag ⋆ cell64 outTagLen vLen
  let pIn := cell64 nonce wNonce ⋆ cell64 inBuf wIn ⋆ cell64 extraIn wExtra ⋆ cell64 ad wAd
  have hmGrp : ((pOut ⋆ pIn) ⋆ F) m := by
    dsimp only [pOut, pIn]; rwa [sep_group7] at hm
  have hmIn : (pIn ⋆ (pOut ⋆ F)) m := by sep_ac hmGrp
  have hmOut : (pOut ⋆ (pIn ⋆ F)) m := by sep_ac hmGrp
  obtain ⟨hN, hI, hE, hA⟩ := load_from_4 (ro := ro) hmIn
  let ct := sealScatterCt wNonce wIn wExtra inLen extraInLen
  dsimp only [Func.wpRo, bsslAeadSealScatterBody]
  refine wpRo_load64 hN (wpRo_load64 hI (wpRo_load64 hE (wpRo_load64 hA ?_)))
  refine wpRo_xor64 (wpRo_xor64 (wpRo_xor64 (wpRo_xor64 ?_)))
  refine wpRo_xor64 (wpRo_xor64 (wpRo_xor64 (wpRo_xor64 (wpRo_xor64 ?_))))
  cases isChacha
  · dsimp only [Bool.false_eq_true, ↓reduceIte]
    let tag := sealScatterTag false wNonce wIn wExtra inLen extraInLen
      wAd adLen nonceLen maxOutTagLen ctx
    obtain ⟨hs1, hs2, hs3, hm3⟩ := store3_cell64 (w1 := ct) (w2 := tag) (w3 := 16#64) hmOut
    refine wpRo_store64 hs1 (wpRo_store64 hs2 (wpRo_store64 hs3 ?_))
    exact hQ _ (by rw [sep_group7]; exact sep_cast hm3 (sep_assoc _ _ _).symm)
  · dsimp only [↓reduceIte]
    refine wpRo_xor64 ?_
    let tag := sealScatterTag true wNonce wIn wExtra inLen extraInLen
      wAd adLen nonceLen maxOutTagLen ctx
    obtain ⟨hs1, hs2, hs3, hm3⟩ := store3_cell64 (w1 := ct) (w2 := tag) (w3 := 16#64) hmOut
    refine wpRo_store64 hs1 (wpRo_store64 hs2 (wpRo_store64 hs3 ?_))
    exact hQ _ (by rw [sep_group7]; exact sep_cast hm3 (sep_assoc _ _ _).symm)

private theorem bsslAeadOpenGatherBody_wpRo (isChacha : Bool) (ro : RoState) (Γ : Env) :
    ∀ xs m Q X, openGatherSpec isChacha xs m Q X →
      Func.wpRo ro Γ (bsslAeadOpenGatherBody isChacha) xs m Q X := by
  rintro ⟨ctx, out, nonce, nonceLen, inBuf, inLen, inTag, inTagLen, ad, adLen, ⟨⟩⟩ m Q X
    ⟨vOut, wNonce, wIn, wTag, wAd, F, hm, hQ⟩
  let pIn := cell64 nonce wNonce ⋆ cell64 inBuf wIn ⋆ cell64 inTag wTag ⋆ cell64 ad wAd
  have hmGrp : ((cell64 out vOut ⋆ pIn) ⋆ F) m := by
    dsimp only [pIn]; rwa [sep_group5] at hm
  have hmIn : (pIn ⋆ (cell64 out vOut ⋆ F)) m := by sep_ac hmGrp
  have hmOut : (cell64 out vOut ⋆ (pIn ⋆ F)) m := by sep_ac hmGrp
  obtain ⟨hN, hI, hT, hA⟩ := load_from_4 (ro := ro) hmIn
  let pt := openGatherPt wNonce wIn inLen nonceLen
  obtain ⟨hs1, hm1⟩ := store_cell64 pt hmOut
  dsimp only [Func.wpRo, bsslAeadOpenGatherBody]
  refine wpRo_load64 hN (wpRo_load64 hI (wpRo_load64 hT (wpRo_load64 hA ?_)))
  refine wpRo_xor64 (wpRo_xor64 (wpRo_xor64 (wpRo_xor64 (wpRo_xor64 (wpRo_xor64 (wpRo_xor64 ?_))))))
  cases isChacha
  · dsimp only [Bool.false_eq_true, ↓reduceIte]
    refine wpRo_store64 hs1 (wpRo_xor64 ?_)
    exact hQ _ (by rw [sep_group5]; exact sep_cast hm1 (sep_assoc _ _ _).symm)
  · dsimp only [↓reduceIte]
    refine wpRo_xor64 (wpRo_store64 hs1 (wpRo_xor64 ?_))
    exact hQ _ (by rw [sep_group5]; exact sep_cast hm1 (sep_assoc _ _ _).symm)

private theorem bsslEcMethodMulBody_wpRo (isP384 : Bool) (ro : RoState) (Γ : Env) :
    ∀ xs m Q X, ecMethodMulSpec isP384 xs m Q X →
      Func.wpRo ro Γ (bsslEcMethodMulBody isP384) xs m Q X := by
  rintro ⟨thisVtable, group, r, gScalar, p, pScalar, ctx, ⟨⟩⟩ m Q X ⟨vR, wp, F, hm, hQ⟩
  have hP : (cell64 p wp ⋆ (cell64 r vR ⋆ F)) m := by sep_ac hm
  have hm0 : (cell64 r vR ⋆ (cell64 p wp ⋆ F)) m := by sep_ac hm
  cases isP384 <;>
    dsimp only [Func.wpRo, bsslEcMethodMulBody, wpRo, Op.wp, OpCode.wp, vals, Arg.val, lift2]
  · refine ⟨wp, loadVal_ro_cell64 hP, ?_⟩
    obtain ⟨hs1, hm1⟩ := store_cell64
      (ecMethodMulRes false wp pScalar gScalar group ctx thisVtable) hm0
    exact ⟨hs1, hQ _ (by sep_ac hm1)⟩
  · refine ⟨wp, loadVal_ro_cell64 hP, ?_⟩
    obtain ⟨hs1, hm1⟩ := store_cell64
      (ecMethodMulRes true wp pScalar gScalar group ctx thisVtable) hm0
    exact ⟨hs1, hQ _ (by sep_ac hm1)⟩

public theorem bsslAeadSealScatterDispatch_wpRo (ro : RoState) :
    ∀ xs m Q X, ic5Env "bssl_aead_seal_scatter_dispatch" sealScatterSig [i64] xs m Q X →
      Func.wpRo ro ic5Env bsslAeadSealScatterDispatch xs m Q X := by
  rintro xs m Q X (⟨h0, hs⟩ | ⟨h1, hs⟩)
  · exact mkIdxDispatchBody_wpRo (f := "bssl_aead_seal_scatter_aes")
      (by rw [h0]; rfl) hs
  · exact mkIdxDispatchBody_wpRo (f := "bssl_aead_seal_scatter_chacha")
      (by rw [h1]; rfl) hs

public theorem bsslAeadOpenGatherDispatch_wpRo (ro : RoState) :
    ∀ xs m Q X, ic5Env "bssl_aead_open_gather_dispatch" openGatherSig [i64] xs m Q X →
      Func.wpRo ro ic5Env bsslAeadOpenGatherDispatch xs m Q X := by
  rintro xs m Q X (⟨h0, hs⟩ | ⟨h1, hs⟩)
  · exact mkIdxDispatchBody_wpRo (f := "bssl_aead_open_gather_aes")
      (by rw [h0]; rfl) hs
  · exact mkIdxDispatchBody_wpRo (f := "bssl_aead_open_gather_chacha")
      (by rw [h1]; rfl) hs

public theorem bsslEcMethodMulDispatch_wpRo (ro : RoState) :
    ∀ xs m Q X, ic5Env "bssl_ec_method_mul_dispatch" ecMethodMulSig [i64] xs m Q X →
      Func.wpRo ro ic5Env bsslEcMethodMulDispatch xs m Q X := by
  rintro xs m Q X (⟨h0, hs⟩ | ⟨h1, hs⟩)
  · exact mkIdxDispatchBody_wpRo (f := "bssl_ec_method_mul_p256")
      (by rw [h0]; rfl) hs
  · exact mkIdxDispatchBody_wpRo (f := "bssl_ec_method_mul_p384")
      (by rw [h1]; rfl) hs

public theorem ic5Module_wpRo (ro : RoState) : ∀ f ∈ ic5Module.fns, ∀ xs m Q X,
    ic5Env f.name f.as f.rs xs m Q X → Func.wpRo ro ic5Env f.body xs m Q X := by
  intro f hf xs m Q X hspec
  simp only [ic5Module, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact bsslAeadSealScatterBody_wpRo false ro ic5Env xs m Q X hspec
  · exact bsslAeadSealScatterBody_wpRo true ro ic5Env xs m Q X hspec
  · exact bsslAeadSealScatterDispatch_wpRo ro xs m Q X hspec
  · exact bsslAeadOpenGatherBody_wpRo false ro ic5Env xs m Q X hspec
  · exact bsslAeadOpenGatherBody_wpRo true ro ic5Env xs m Q X hspec
  · exact bsslAeadOpenGatherDispatch_wpRo ro xs m Q X hspec
  · exact bsslEcMethodMulBody_wpRo false ro ic5Env xs m Q X hspec
  · exact bsslEcMethodMulBody_wpRo true ro ic5Env xs m Q X hspec
  · exact bsslEcMethodMulDispatch_wpRo ro xs m Q X hspec

public theorem ic5Module_wp : ∀ f ∈ ic5Module.fns, ∀ xs m Q X,
    ic5Env f.name f.as f.rs xs m Q X → Func.wp ic5Env f.body xs m Q X := by
  intro f hf xs m Q X hspec
  exact (wp_iff_wpRo_empty_aux (f.body Val Cont xs) m).mpr
    (ic5Module_wpRo RoState.empty f hf xs m Q X hspec)

public theorem ic5Module_ok : ModuleOk ic5Env ic5Module :=
  Module.moduleOk_of_checkAcyclic ic5Module_acyclic ic5Module_wf ic5Module_wp

/-! ## 6. Arch-Generic Linear Stack-Arg Hint Builder (`buildLinearStackHints`) -/

@[expose] public section LinearHints

structure LinearAllocState (I : Isa) where
  regVars : List (I.Reg × Nat) := []
  varSlot : List (Nat × Nat) := []
  nextSlot : Nat := 0
  dest : Trie I.Loc := .empty
  pre : Trie (PreStep I.Reg I.VReg I.Cond) := .empty

def dedupNats : List Nat → List Nat
  | [] => []
  | x :: xs => if xs.contains x then dedupNats xs else x :: dedupNats xs

def initArgLocs (I : Isa) (outSlots : Nat) :
    {ts : List Ty} → Tup (AbiLoc I.Reg I.VReg) ts → Nat →
    List (I.Reg × Nat) → List (Nat × Nat) → List (I.Reg × Nat) × List (Nat × Nat)
  | [], (), _, regs, slots => (regs, slots)
  | _ :: _, (.gpr r, locs), nv, regs, slots =>
    initArgLocs I outSlots locs (nv + 1) ((r, nv) :: regs) slots
  | _ :: _, (.vec _, locs), nv, regs, slots =>
    initArgLocs I outSlots locs (nv + 1) regs slots
  | _ :: _, (.stack j, locs), nv, regs, slots =>
    initArgLocs I outSlots locs (nv + 1) regs ((nv, outSlots + j) :: slots)

def bindRetRegLocs (I : Isa) :
    {ts : List Ty} → Tup (AbiReg I.Reg I.VReg) ts → Nat →
    List (I.Reg × Nat) → List (I.Reg × Nat)
  | [], (), _, regs => regs
  | _ :: _, (.gpr r, locs), nv, regs =>
    bindRetRegLocs I locs (nv + 1) ((r, nv) :: regs.filter (fun p => p.1 != r))
  | _ :: _, (.vec _, locs), nv, regs => bindRetRegLocs I locs (nv + 1) regs

def findRegForVar {I : Isa} (regVars : List (I.Reg × Nat)) (x : Nat) : Option I.Reg :=
  (regVars.find? (fun p => p.2 == x)).map Prod.fst

def findSlotForVar (varSlot : List (Nat × Nat)) (x : Nat) : Option Nat :=
  (varSlot.find? (fun p => p.1 == x)).map Prod.snd

def evictReg {I : Isa} (r : I.Reg) (st : LinearAllocState I)
    (moves : List I.Move) : LinearAllocState I × List I.Move :=
  match st.regVars.find? (fun p => p.1 == r) with
  | none => (st, moves)
  | some (_, y) =>
    let regs' := st.regVars.filter (fun p => p.1 != r)
    match findSlotForVar st.varSlot y with
    | some _ => ({ st with regVars := regs' }, moves)
    | none =>
      let sl := st.nextSlot
      ({ st with
          regVars := regs'
          varSlot := (y, sl) :: st.varSlot
          nextSlot := sl + 1 }, moves ++ [.st sl r])

def pickLinearReg {I : Isa} (pool pinned : List I.Reg) (st : LinearAllocState I) :
    I.Reg :=
  let cands := pool.filter fun r => !(pinned.contains r)
  match cands.find? (fun r => !(st.regVars.any (fun p => p.1 == r))) with
  | some r => r
  | none => cands.headD I.frame.sp

def ensureOperandReg {I : Isa} (pool : List I.Reg) (x : Nat)
    (pinned : List I.Reg) (st : LinearAllocState I) (moves : List I.Move) :
    LinearAllocState I × List I.Move × List I.Reg :=
  match findRegForVar st.regVars x with
  | some r => (st, moves, if pinned.contains r then pinned else r :: pinned)
  | none =>
    let sl := (findSlotForVar st.varSlot x).getD 0
    let rd := pickLinearReg pool pinned st
    let (st1, moves1) := evictReg rd st moves
    let moves2 := moves1 ++ [.ld rd sl]
    let st2 := { st1 with regVars := (rd, x) :: st1.regVars }
    (st2, moves2, rd :: pinned)

def ensureOperandList {I : Isa} (pool : List I.Reg) (xs : List Nat)
    (st : LinearAllocState I) : LinearAllocState I × List I.Move × List I.Reg :=
  let prePinned := xs.foldl (fun acc x =>
    match findRegForVar st.regVars x with
    | some r => if acc.contains r then acc else r :: acc
    | none => acc) []
  xs.foldl (fun (curSt, curMvs, curPin) x =>
    ensureOperandReg pool x curPin curSt curMvs) (st, [], prePinned)

def allocDestGprs {I : Isa} (pool : List I.Reg) (nv count : Nat)
    (pinned : List I.Reg) (st : LinearAllocState I) (moves : List I.Move) :
    LinearAllocState I × List I.Move :=
  let res := (List.range count).foldl (fun (curSt, curMvs, curPin) i =>
    let v := nv + i
    let rd := pickLinearReg pool curPin curSt
    let (st1, mvs1) := evictReg rd curSt curMvs
    let st2 := { st1 with
      regVars := (rd, v) :: st1.regVars
      dest := st1.dest.insert v (.gpr rd) }
    (st2, mvs1, rd :: curPin)) (st, moves, pinned)
  (res.1, res.2.1)

def recordPreMoves {I : Isa} (ip : Nat) (moves : List I.Move)
    (st : LinearAllocState I) : LinearAllocState I :=
  if moves.isEmpty then st
  else { st with pre := st.pre.insert ip { clearFlags := false, moves } }

mutual
def exprMentionsVar {rs : List Ty} (x : Nat) (e : Expr Rega.VNat Rega.LNat rs) :
    Bool :=
  match e with
  | .let_ (ts := ts) op k =>
    op.vars.any (fun p => p.2 == x) || exprMentionsVar x (k (Tup.levels ts (x + 1)))
  | .roAddr _ k => exprMentionsVar x (k (x + 1))
  | .fnAddr _ k => exprMentionsVar x (k (x + 1))
  | .load _ a k => a.vars.any (fun p => p.2 == x) || exprMentionsVar x (k (x + 1))
  | .store v a k =>
    v.vars.any (fun p => p.2 == x) || a.vars.any (fun p => p.2 == x) || exprMentionsVar x k
  | .call _ (bs := bs) args k _ =>
    (tupVars args).any (fun p => p.2 == x) || exprMentionsVar x (k (Tup.levels bs (x + 1)))
  | .callTable _ (bs := bs) idx args k =>
    idx.vars.any (fun p => p.2 == x) || (tupVars args).any (fun p => p.2 == x) ||
      exprMentionsVar x (k (Tup.levels bs (x + 1)))
  | .callInd fn (bs := bs) args k =>
    fn.vars.any (fun p => p.2 == x) || (tupVars args).any (fun p => p.2 == x) ||
      exprMentionsVar x (k (Tup.levels bs (x + 1)))
  | .stackalloc _ _ (ts := ts) body k =>
    exprMentionsVar x (body (x + 1) 0) || exprMentionsVar x (k (Tup.levels ts (x + 1)))
  | .jnz c t e =>
    c.vars.any (fun p => p.2 == x) || exprMentionsVar x t || exprMentionsVar x e
  | .jump _ args => (tupVars args).any (fun p => p.2 == x)
  | .ret vs => (tupVars vs).any (fun p => p.2 == x)
  | .exit _ args => (tupVars args).any (fun p => p.2 == x)
  | .hlt => false
  | .group (sig := sig) bodies k =>
    let ls := Tup.levels sig 0
    blocksMentionsVar x (bodies ls) || exprMentionsVar x (k ls)
termination_by structural e

def blocksMentionsVar {rs : List Ty} (x : Nat) {sig : List (List Ty)}
    (bs : Blocks Rega.VNat Rega.LNat rs sig) : Bool :=
  match bs with
  | .nil => false
  | .cons (ts := ts) b rest =>
    exprMentionsVar x (b (Tup.levels ts (x + 1))) || blocksMentionsVar x rest
termination_by structural bs
end

def spillLiveAcrossCall {I : Isa} {rs : List Ty} (saved : List I.Reg)
    (cont : Expr Rega.VNat Rega.LNat rs) (st : LinearAllocState I) :
    LinearAllocState I × List I.Move :=
  st.regVars.foldl (fun (curSt, curMvs) (r, v) =>
    if saved.contains r then (curSt, curMvs)
    else if (findSlotForVar curSt.varSlot v).isSome then (curSt, curMvs)
    else if exprMentionsVar v cont then evictReg r curSt curMvs
    else (curSt, curMvs)) (st, [])

def stepLinearCall {I : Isa} {rs : List Ty} (bs : List Ty)
    (k' : Expr Rega.VNat Rega.LNat rs) (saved : List I.Reg) (nv ip : Nat)
    (st : LinearAllocState I) : LinearAllocState I :=
  let (st1, mvs1) := spillLiveAcrossCall saved k' st
  let st2 := recordPreMoves ip mvs1 st1
  let regsAfter := st2.regVars.filter fun (r, _) => saved.contains r
  let regsBound := match I.assignRets bs with
    | some retLocs => bindRetRegLocs I retLocs nv regsAfter
    | none => regsAfter
  { st2 with regVars := regsBound }

def walkLinearExpr (I : Isa) (pool saved : List I.Reg) {rs : List Ty}
    (e : Expr Rega.VNat Rega.LNat rs) (nv nl ip : Nat) (st : LinearAllocState I) :
    LinearAllocState I :=
  match e with
  | .let_ (ts := ts) op k =>
    let ops := dedupNats (op.vars.map (·.2))
    let (st1, mvs1, pin1) := ensureOperandList pool ops st
    let (st2, mvs2) := allocDestGprs pool nv ts.length pin1 st1 mvs1
    let st3 := recordPreMoves ip mvs2 st2
    walkLinearExpr I pool saved (k (Tup.levels ts nv)) (nv + ts.length) nl (ip + 1) st3
  | .roAddr _ k =>
    let (st1, mvs1) := allocDestGprs pool nv 1 [] st []
    let st2 := recordPreMoves ip mvs1 st1
    walkLinearExpr I pool saved (k nv) (nv + 1) nl (ip + 1) st2
  | .fnAddr _ k =>
    let (st1, mvs1) := allocDestGprs pool nv 1 [] st []
    let st2 := recordPreMoves ip mvs1 st1
    walkLinearExpr I pool saved (k nv) (nv + 1) nl (ip + 1) st2
  | .load _ a k =>
    let ops := dedupNats (a.vars.map (·.2))
    let (st1, mvs1, pin1) := ensureOperandList pool ops st
    let (st2, mvs2) := allocDestGprs pool nv 1 pin1 st1 mvs1
    let st3 := recordPreMoves ip mvs2 st2
    walkLinearExpr I pool saved (k nv) (nv + 1) nl (ip + 1) st3
  | .store v a k =>
    let ops := dedupNats (v.vars.map (·.2) ++ a.vars.map (·.2))
    let (st1, mvs1, _) := ensureOperandList pool ops st
    let st2 := recordPreMoves ip mvs1 st1
    walkLinearExpr I pool saved k nv nl (ip + 1) st2
  | .call _ (bs := bs) _ k _ =>
    let k' := k (Tup.levels bs nv)
    let st3 := stepLinearCall bs k' saved nv ip st
    walkLinearExpr I pool saved k' (nv + bs.length) nl (ip + 1) st3
  | .callTable _ (bs := bs) _ _ k =>
    let k' := k (Tup.levels bs nv)
    let st3 := stepLinearCall bs k' saved nv ip st
    walkLinearExpr I pool saved k' (nv + bs.length) nl (ip + 1) st3
  | .callInd _ (bs := bs) _ k =>
    let k' := k (Tup.levels bs nv)
    let st3 := stepLinearCall bs k' saved nv ip st
    walkLinearExpr I pool saved k' (nv + bs.length) nl (ip + 1) st3
  | .jnz (.imm b) t eArm =>
    if b then walkLinearExpr I pool saved t nv nl (ip + 1) st
    else walkLinearExpr I pool saved eArm nv nl (ip + 1) st
  | .jnz (.var cx) t eArm =>
    let (st1, mvs1, _) := ensureOperandList pool [cx] st
    let st2 := recordPreMoves ip mvs1 st1
    let stE := walkLinearExpr I pool saved eArm nv (nl + 1) (ip + 1) st2
    walkLinearExpr I pool saved t nv nl (ip + 1) stE
  | .stackalloc _ _ (ts := ts) body k =>
    let (st1, mvs1) := allocDestGprs pool nv 1 [] st []
    let st2 := recordPreMoves ip mvs1 st1
    let stB := walkLinearExpr I pool saved (body nv nl) (nv + 1) (nl + 1) (ip + 1) st2
    walkLinearExpr I pool saved (k (Tup.levels ts (nv + 1))) (nv + 1 + ts.length) nl (ip + 1) stB
  | .jump _ _ | .ret _ | .exit _ _ | .hlt => st
  | .group (sig := sig) _ k =>
    walkLinearExpr I pool saved (k (Tup.levels sig nl)) nv (nl + sig.length) ip st
termination_by structural e

/-- Arch-generic untrusted linear register/slot hint builder supporting `>6`-arg (x64) and
`>8`-arg (Arm64) stack arguments and `.callTable` dispatch without importing `Spill`. -/
def buildLinearStackHints (I : Isa) (f : Fn) : I.Hints :=
  let outSlots := f.inferOutSlots I
  let kIn := I.stackArgCount f.as
  let saved := I.frame.calleeSaved.take 4
  let pool := (I.frame.allocatable ++ saved).filter fun r =>
    !(I.frame.scratch.contains r) && r != I.frame.sp
  let initSt : LinearAllocState I :=
    match I.assignArgsStack f.as with
    | some locs =>
      let (regs0, slots0) := initArgLocs I outSlots locs 0 [] []
      { regVars := regs0, varSlot := slots0, nextSlot := outSlots + kIn }
    | none => { nextSlot := outSlots + kIn }
  let finalSt := walkLinearExpr I pool saved (f.body Rega.VNat Rega.LNat (Tup.levels f.as 0))
    f.as.length 0 0 initSt
  let nslots := (finalSt.nextSlot - outSlots) + 2
  { dest := finalSt.dest
    pre := finalSt.pre
    nslots := nslots
    saved := saved
    outSlots := outSlots }

abbrev mkSimpleStackHints (I : Isa) (f : Fn) : I.Hints :=
  buildLinearStackHints I f

end LinearHints

end LeanQbeTest.T.Ic5StackArgs
