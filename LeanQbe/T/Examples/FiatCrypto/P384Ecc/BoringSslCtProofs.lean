module

public import LeanQbe.T.Examples.FiatCrypto.P384Ecc.BoringSslProofs
public import LeanQbe.T.Examples.FiatCrypto.P384Ecc.Cert
public import LeanQbe.T.Examples.Crypto.CtKit
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.FlatLemmas
import LeanQbe.T.WPGenLemmas
import LeanQbe.T.WPGenConjLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Native.Std3Guard

/-!
# BoringSSL-Fidelity NIST P-384 ECC DOIT Constant-Time Proofs (`P384Ecc.BoringSslCtProofs`)

Semantic DOIT constant-time (`ObsSem.ct`), `Func.IsCT`, 2-run `Func.ct_noninterference`, and closed
23-function `p384BsslMod_ct_ok : ModuleOkG ObsSem.ct p384BsslCtEnv p384BsslMod` extending
`p384EccCtEnv` across all 10 hardened BoringSSL-fidelity NIST P-384 functions:
- `p384_point_on_curve`, `p384_scalar_valid` (0 branches on secret scalar), `p384_be48_swap`
  (0 branches, disjoint & in-place), `p384_memzero` (public length), `p384_scalarmult_checked`
  (0 branches on secret scalar AND output `Z == 0`), `p384_scalarmult_bytes_checked` (valid public
  peer point, 0 branches on secret scalar & `Z == 0`), `p384_ecdh_sec1_ws` (valid public SEC1 peer
  point, 0 branches on secret scalar), `p384_keygen_sec1_ws` (0 branches on secret scalar), and
  stack-parametric `ObsSem.ct` for `p384_ecdh_sec1` and `p384_keygen_sec1` (`1344`-byte stack).
-/

set_option autoImplicit false
set_option exponentiation.threshold 512

namespace LeanQbe.T.Examples.FiatCrypto.P384Ecc

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.ProofUtil LeanQbe.T.SemExt LeanQbe.T.Native
open LeanQbe.T.Examples.Bignum
open LeanQbe.T.Examples.FiatCrypto.Kit
open LeanQbe.T.Examples.FiatCrypto.P384Curve448
open LeanQbe.T.Examples.Crypto
open LeanQbe.T.Examples.Crypto.CtKit
open scoped LeanQbe.T.FC

/-! ## 1. Public/Secret Input Types & Exposed DOIT Leakage Traces -/

public structure P384PointOnCurvePub where
  ppt : BitVec 64
  ws : BitVec 64

public structure P384PointOnCurveSec where
  R : Mem 64 → Prop
  m : Mem 64

public structure P384ScalarValidPub where
  pscalar : BitVec 64

public structure P384ScalarValidSec where
  ds : List (BitVec 64)
  R : Mem 64 → Prop
  m : Mem 64

public structure P384Be48SwapPub where
  dst : BitVec 64
  src : BitVec 64

public structure P384Be48SwapSec where
  R : Mem 64 → Prop
  m : Mem 64

@[expose] public def p384Be48SwapValid (pub : P384Be48SwapPub) (sec : P384Be48SwapSec) : Prop :=
  (feAny pub.dst ⋆ feAny pub.src ⋆ sec.R) sec.m ∨
  (pub.dst = pub.src ∧ (feAny pub.src ⋆ sec.R) sec.m)

public structure P384BytesCheckedPub where
  pscalar : BitVec 64
  ppt : BitVec 64
  pout : BitVec 64
  ptBs : List UInt8

public structure P384BytesCheckedSec where
  sBs : List UInt8
  out0 : List UInt8
  R : Mem 64 → Prop
  m : Mem 64

@[expose] public def p384BytesCheckedValid
    (pub : P384BytesCheckedPub) (sec : P384BytesCheckedSec) : Prop :=
  sec.sBs.length = 48 ∧ pub.ptBs.length = 96 ∧ sec.out0.length = 1152 ∧
  p384OnCurveB (littleEndian (pub.ptBs.take 48)) (littleEndian (pub.ptBs.drop 48)) = true ∧
  (Eq (sec.sBs.At pub.pscalar) ⋆ Eq (pub.ptBs.At pub.ppt) ⋆
    Eq (sec.out0.At pub.pout) ⋆ sec.R) sec.m

public structure P384EcdhSec1WsPub where
  pout : BitVec 64
  pscalar : BitVec 64
  ppeer : BitVec 64
  ws : BitVec 64
  peerBs : List UInt8

public structure P384EcdhSec1WsSec where
  sBs : List UInt8
  R : Mem 64 → Prop
  m : Mem 64

@[expose] public def p384EcdhSec1WsValid
    (pub : P384EcdhSec1WsPub) (sec : P384EcdhSec1WsSec) : Prop :=
  sec.sBs.length = 48 ∧ (sec1DecodeUncompressed pub.peerBs).isSome = true ∧
  (feAny pub.pout ⋆ Eq (sec.sBs.At pub.pscalar) ⋆ Eq (pub.peerBs.At pub.ppeer) ⋆
    region pub.ws 1344 ⋆ sec.R) sec.m

public structure P384KeygenSec1WsPub where
  pout : BitVec 64
  pscalar : BitVec 64
  ws : BitVec 64

public structure P384KeygenSec1WsSec where
  sBs : List UInt8
  R : Mem 64 → Prop
  m : Mem 64

@[expose] public def p384KeygenSec1WsValid
    (pub : P384KeygenSec1WsPub) (sec : P384KeygenSec1WsSec) : Prop :=
  sec.sBs.length = 48 ∧
  (region pub.pout 97 ⋆ Eq (sec.sBs.At pub.pscalar) ⋆ region pub.ws 1344 ⋆ sec.R) sec.m

@[expose] public def p384PointOnCurveBodyLeak (ppt ws : BitVec 64) : LeakTrace :=
  let pptY := ppt + 48#64; let s1 := ws + 48#64; let s2 := ws + 96#64
  let s3 := ws + 144#64; let s4 := ws + 192#64; let s5 := ws + 240#64
  eccStore6Leak s5 ++
  eccCall3Leak "p384_mul" ws ppt s5 ++ eccCall3Leak "p384_mul" s1 pptY s5 ++
  eccCallSqrLeak s2 s1 ++ eccStore6Leak s5 ++
  eccCall3Leak "p384_add" s3 s5 s5 ++ eccCall3Leak "p384_add" s3 s3 s5 ++
  eccCallSqrLeak s4 ws ++ eccCall3Leak "p384_sub" s4 s4 s3 ++
  eccCall3Leak "p384_mul" s4 s4 ws ++ eccStore6Leak s5 ++
  eccCall3Leak "p384_add" s4 s4 s5 ++ eccCall3Leak "p384_sub" s2 s2 s4 ++
  eccLoad6Leak s2

@[expose] public def p384ScalarValidBodyLeak (pscalar : BitVec 64) : LeakTrace :=
  eccLoad6Leak pscalar

@[expose] public def p384Be48SwapBodyLeak (dst src : BitVec 64) : LeakTrace :=
  eccUnLeak dst src

@[expose] public def p384MemzeroBodyLeak (buf : BitVec 64) (n : Nat) : LeakTrace :=
  if n == 0 then [.branch true]
  else [.branch false] ++
    CtKit.doWhileLeak 0 n (fun i => [.store i8 (buf + BitVec.ofNat 64 i)])

@[expose] public def p384ScalarmultCheckedBodyLeak (out pscalar ppt ws : BitVec 64) : LeakTrace :=
  let pP := ws + 576#64; let pAcc := ws + 720#64; let pTmp := ws + 864#64; let pCst := ws + 1008#64
  eccLoad6Leak pscalar ++ eccStore6Leak pCst ++
  eccCall3Leak "p384_mul" pP ppt pCst ++
  eccCall3Leak "p384_mul" (pP + 48#64) (ppt + 48#64) pCst ++
  eccLoad6Leak ppt ++ eccLoad6Leak (ppt + 48#64) ++ eccStore6Leak pCst ++ eccStore6Leak ws ++
  eccCallSelLeak (pP + 96#64) pCst ws ++
  eccStore6Leak pAcc ++ eccStore6Leak (pAcc + 48#64) ++ eccStore6Leak (pAcc + 96#64) ++
  scalarmultLoopLeak ws 384 ++
  eccLoad6Leak (pAcc + 96#64) ++
  feInvCallLeak pTmp (pAcc + 96#64) ws ++
  eccCallSqrLeak (pTmp + 48#64) pTmp ++
  eccCall3Leak "p384_mul" (pTmp + 96#64) (pTmp + 48#64) pTmp ++
  eccCall3Leak "p384_mul" (pTmp + 48#64) pAcc (pTmp + 48#64) ++
  eccCall3Leak "p384_mul" (pTmp + 96#64) (pAcc + 48#64) (pTmp + 96#64) ++
  eccStore6Leak pCst ++
  eccCall3Leak "p384_mul" ws (pTmp + 48#64) pCst ++
  eccCall3Leak "p384_mul" (ws + 48#64) (pTmp + 96#64) pCst ++
  eccStore6Leak (ws + 96#64) ++
  eccCallSelLeak out (ws + 96#64) ws ++
  eccCallSelLeak (out + 48#64) (ws + 96#64) (ws + 48#64)

@[expose] public def p384ScalarmultBytesCheckedBodyLeak
    (pscalar ppt pout : BitVec 64) : LeakTrace :=
  let pws := pout + 96#64
  [.branch true, .branch true] ++
  eccLoad6Leak ppt ++ eccLoad6Leak (ppt + 48#64) ++ [.branch true] ++
  (.call "p384_point_on_curve" :: p384PointOnCurveBodyLeak ppt pws) ++ [.branch true] ++
  (.call "p384_scalar_valid" :: p384ScalarValidBodyLeak pscalar) ++
  (.call "p384_scalarmult_checked" :: p384ScalarmultCheckedBodyLeak pout pscalar ppt pws) ++
  eccStore6Leak pws ++
  eccCallSelLeak pout pws pout ++
  eccCallSelLeak (pout + 48#64) pws (pout + 48#64) ++
  (.call "p384_memzero" :: p384MemzeroBodyLeak pws 1056)

@[expose] public def p384EcdhSec1WsBodyLeak (pout pscalar ppeer ws : BitVec 64) : LeakTrace :=
  [.load i8 ppeer, .branch true] ++
  (.call "p384_be48_swap" :: p384Be48SwapBodyLeak (ws + 1056#64) (ppeer + 1#64)) ++
  (.call "p384_be48_swap" :: p384Be48SwapBodyLeak (ws + 1104#64) (ppeer + 49#64)) ++
  eccLoad6Leak (ws + 1056#64) ++ eccLoad6Leak (ws + 1104#64) ++ [.branch true] ++
  (.call "p384_point_on_curve" :: p384PointOnCurveBodyLeak (ws + 1056#64) ws) ++ [.branch true] ++
  (.call "p384_be48_swap" :: p384Be48SwapBodyLeak (ws + 1152#64) pscalar) ++
  (.call "p384_scalar_valid" :: p384ScalarValidBodyLeak (ws + 1152#64)) ++
  (.call "p384_scalarmult_checked" ::
    p384ScalarmultCheckedBodyLeak (ws + 1200#64) (ws + 1152#64) (ws + 1056#64) ws) ++
  (.call "p384_be48_swap" :: p384Be48SwapBodyLeak (ws + 1248#64) (ws + 1200#64)) ++
  eccStore6Leak (ws + 1296#64) ++
  eccCallSelLeak pout (ws + 1296#64) (ws + 1248#64)

@[expose] public def p384EcdhSec1Leak (pout pscalar ppeer pws : BitVec 64) : LeakTrace :=
  [.branch true, .branch true] ++
  (.call "p384_ecdh_sec1_ws" :: p384EcdhSec1WsBodyLeak pout pscalar ppeer pws) ++
  (.call "p384_memzero" :: p384MemzeroBodyLeak pws 1344)

@[expose] public def p384KeygenSec1WsBodyLeak (pout pscalar ws : BitVec 64) : LeakTrace :=
  eccStore6Leak (ws + 1056#64) ++ eccStore6Leak (ws + 1104#64) ++
  (.call "p384_be48_swap" :: p384Be48SwapBodyLeak (ws + 1152#64) pscalar) ++
  (.call "p384_scalar_valid" :: p384ScalarValidBodyLeak (ws + 1152#64)) ++
  (.call "p384_scalarmult_checked" ::
    p384ScalarmultCheckedBodyLeak (ws + 1200#64) (ws + 1152#64) (ws + 1056#64) ws) ++
  (.call "p384_be48_swap" :: p384Be48SwapBodyLeak ws (ws + 1200#64)) ++
  (.call "p384_be48_swap" :: p384Be48SwapBodyLeak (ws + 48#64) (ws + 1248#64)) ++
  eccStore6Leak (ws + 1296#64) ++ [.store i8 pout] ++
  eccCallSelLeak (pout + 1#64) (ws + 1296#64) ws ++
  eccCallSelLeak (pout + 49#64) (ws + 1296#64) (ws + 48#64)

@[expose] public def p384KeygenSec1Leak (pout pscalar pws : BitVec 64) : LeakTrace :=
  [.branch true, .branch true] ++
  (.call "p384_keygen_sec1_ws" :: p384KeygenSec1WsBodyLeak pout pscalar pws) ++
  (.call "p384_memzero" :: p384MemzeroBodyLeak pws 1344)

/-! ## 2. Conjoined Functional+CT Combinator & 23-Function `p384BsslCtEnv` -/

@[expose] public def specFnCt {as bs : List Ty} (spFn : Spec as bs)
    (spCt : SpecG LeakTrace as bs) : SpecG LeakTrace as bs :=
  fun args m tr Q X =>
    ∃ (P₁ : Post bs) (P₂ : PostG LeakTrace bs) (E₁ : XPost) (E₂ : XPostG LeakTrace),
      spFn args m P₁ E₁ ∧ spCt args m tr P₂ E₂ ∧
      (∀ r m' tr', P₁ r m' → P₂ r m' tr' → Q r m' tr') ∧
      (∀ g cs xs m' tr', E₁ g cs xs m' → E₂ g cs xs m' tr' → X g cs xs m' tr')

@[expose] public def p384PointOnCurveCtSpec : SpecG LeakTrace [i64, i64] [i64] :=
  fun (ppt, ws, ()) m tr Q _ =>
    ∃ R : Mem 64 → Prop, (affAny ppt ⋆ wsMem 6 ws ⋆ R) m ∧
      ∀ rc m', (affAny ppt ⋆ wsMem 6 ws ⋆ R) m' →
        Q (rc, ()) m' (tr ++ p384PointOnCurveBodyLeak ppt ws)

@[expose] public def p384ScalarValidCtSpec : SpecG LeakTrace [i64] [i64] :=
  fun (pscalar, ()) m tr Q _ =>
    ∃ R : Mem 64 → Prop, (feAny pscalar ⋆ R) m ∧
      ∀ rc, Q (rc, ()) m (tr ++ p384ScalarValidBodyLeak pscalar)

@[expose] public def p384Be48SwapCtSpec : SpecG LeakTrace [i64, i64] [] :=
  feUn6CtSpec (fun p => p384Be48SwapBodyLeak p.1 p.2)

@[expose] public def p384MemzeroCtSpec : SpecG LeakTrace [i64, i64] [] :=
  fun (buf, len, ()) m tr Q _ =>
    ∃ (n : Nat) (R : Mem 64 → Prop),
      n < 2 ^ 64 ∧ len = BitVec.ofNat 64 n ∧ (region buf n ⋆ R) m ∧
      ∀ m', (region buf n ⋆ R) m' → Q () m' (tr ++ p384MemzeroBodyLeak buf n)

@[expose] public def p384ScalarmultCheckedCtSpec : SpecG LeakTrace [i64, i64, i64, i64] [i64] :=
  fun (out, pscalar, ppt, ws, ()) m tr Q _ =>
    ∃ R : Mem 64 → Prop, (affAny out ⋆ feAny pscalar ⋆ affAny ppt ⋆ wsMem 22 ws ⋆ R) m ∧
      ∀ rc m', (affAny out ⋆ feAny pscalar ⋆ affAny ppt ⋆ wsMem 22 ws ⋆ R) m' →
        Q (rc, ()) m' (tr ++ p384ScalarmultCheckedBodyLeak out pscalar ppt ws)

@[expose] public def p384ScalarmultBytesCheckedCtSpec :
    SpecG LeakTrace [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (pscalar, slen, ppt, plen, pout, olen, ()) m tr Q _ =>
    slen = 48#64 ∧ plen = 96#64 ∧ olen = 1152#64 ∧
    ∃ (x y : Nat) (R : Mem 64 → Prop),
      p384OnCurveB x y = true ∧
      (feAny pscalar ⋆ affMem ppt x y ⋆ wsMem 24 pout ⋆ R) m ∧
      ∀ rc m', (feAny pscalar ⋆ affAny ppt ⋆ region pout 1152 ⋆ R) m' →
        Q (rc, ()) m' (tr ++ p384ScalarmultBytesCheckedBodyLeak pscalar ppt pout)

@[expose] public def p384EcdhSec1WsCtSpec : SpecG LeakTrace [i64, i64, i64, i64] [i64] :=
  fun (pout, pscalar, ppeer, ws, ()) m tr Q _ =>
    ∃ (peerBs : List UInt8) (R : Mem 64 → Prop),
      (sec1DecodeUncompressed peerBs).isSome = true ∧
      (feAny pout ⋆ feAny pscalar ⋆ Eq (peerBs.At ppeer) ⋆ region ws 1344 ⋆ R) m ∧
      ∀ rc m', (feAny pout ⋆ feAny pscalar ⋆ Eq (peerBs.At ppeer) ⋆ region ws 1344 ⋆ R) m' →
        Q (rc, ()) m' (tr ++ p384EcdhSec1WsBodyLeak pout pscalar ppeer ws)

@[expose] public def p384EcdhSec1CtSpec :
    SpecG LeakTrace [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (pscalar, slen, ppeer, plen, pout, olen, ()) m tr Q _ =>
    slen = 48#64 ∧ plen = 97#64 ∧ olen = 48#64 ∧
    ∃ (peerBs : List UInt8) (R : Mem 64 → Prop),
      (sec1DecodeUncompressed peerBs).isSome = true ∧
      (feAny pscalar ⋆ Eq (peerBs.At ppeer) ⋆ feAny pout ⋆ R) m ∧
      ∀ rc m' (pws : BitVec 64), (feAny pscalar ⋆ Eq (peerBs.At ppeer) ⋆ feAny pout ⋆ R) m' →
        Q (rc, ()) m' (tr ++ p384EcdhSec1Leak pout pscalar ppeer pws)

@[expose] public def p384KeygenSec1WsCtSpec : SpecG LeakTrace [i64, i64, i64] [i64] :=
  fun (pout, pscalar, ws, ()) m tr Q _ =>
    ∃ R : Mem 64 → Prop, (region pout 97 ⋆ feAny pscalar ⋆ region ws 1344 ⋆ R) m ∧
      ∀ rc m', (region pout 97 ⋆ feAny pscalar ⋆ region ws 1344 ⋆ R) m' →
        Q (rc, ()) m' (tr ++ p384KeygenSec1WsBodyLeak pout pscalar ws)

@[expose] public def p384KeygenSec1CtSpec : SpecG LeakTrace [i64, i64, i64, i64] [i64] :=
  fun (pscalar, slen, pout, olen, ()) m tr Q _ =>
    slen = 48#64 ∧ olen = 97#64 ∧
    ∃ R : Mem 64 → Prop, (feAny pscalar ⋆ region pout 97 ⋆ R) m ∧
      ∀ rc m' (pws : BitVec 64), (feAny pscalar ⋆ region pout 97 ⋆ R) m' →
        Q (rc, ()) m' (tr ++ p384KeygenSec1Leak pout pscalar pws)

/-- Complete 23-function DOIT constant-time environment extending `p384EccCtEnv` across all
functions of `p384BsslMod`. -/
@[expose] public noncomputable def p384BsslCtEnv : WpEnvG LeakTrace where
  call
    | "p384_mul", [.bits 64, .bits 64, .bits 64], [] =>
        fun args m tr Q X =>
          p384EccCtEnv.call "p384_mul" [i64, i64, i64] [] args m tr Q X ∨
          feBinCtSpec args m tr Q X ∨
          specFnCt p384MulSpec feBinCtSpec args m tr Q X
    | "p384_sqr", [.bits 64, .bits 64], [] =>
        fun args m tr Q X =>
          p384EccCtEnv.call "p384_sqr" [i64, i64] [] args m tr Q X ∨
          feSqrCtSpec args m tr Q X ∨
          specFnCt p384SqrSpec feSqrCtSpec args m tr Q X
    | "p384_add", [.bits 64, .bits 64, .bits 64], [] =>
        fun args m tr Q X =>
          p384EccCtEnv.call "p384_add" [i64, i64, i64] [] args m tr Q X ∨
          feBinCtSpec args m tr Q X ∨
          specFnCt p384AddEccSpec feBinCtSpec args m tr Q X
    | "p384_sub", [.bits 64, .bits 64, .bits 64], [] =>
        fun args m tr Q X =>
          p384EccCtEnv.call "p384_sub" [i64, i64, i64] [] args m tr Q X ∨
          feBinCtSpec args m tr Q X ∨
          specFnCt p384SubSpec feBinCtSpec args m tr Q X
    | "p384_selectznz", [.bits 64, .bits 64, .bits 64, .bits 64], [] =>
        fun args m tr Q X =>
          p384EccCtEnv.call "p384_selectznz" [i64, i64, i64, i64] [] args m tr Q X ∨
          feSelCtSpec args m tr Q X
    | "p384_point_on_curve", [.bits 64, .bits 64], [.bits 64] =>
        fun args m tr Q X =>
          p384PointOnCurveCtSpec args m tr Q X ∨
          specFnCt p384PointOnCurveSpec p384PointOnCurveCtSpec args m tr Q X
    | "p384_scalar_valid", [.bits 64], [.bits 64] => p384ScalarValidCtSpec
    | "p384_be48_swap", [.bits 64, .bits 64], [] =>
        fun args m tr Q X =>
          p384Be48SwapCtSpec args m tr Q X ∨
          specFnCt p384Be48SwapSpec p384Be48SwapCtSpec args m tr Q X
    | "p384_memzero", [.bits 64, .bits 64], [] => p384MemzeroCtSpec
    | "p384_scalarmult_checked", [.bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
        p384ScalarmultCheckedCtSpec
    | "p384_scalarmult_bytes_checked",
        [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
        p384ScalarmultBytesCheckedCtSpec
    | "p384_ecdh_sec1_ws", [.bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
        p384EcdhSec1WsCtSpec
    | "p384_ecdh_sec1",
        [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
        p384EcdhSec1CtSpec
    | "p384_keygen_sec1_ws", [.bits 64, .bits 64, .bits 64], [.bits 64] =>
        p384KeygenSec1WsCtSpec
    | "p384_keygen_sec1", [.bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
        p384KeygenSec1CtSpec
    | f, as, rs => p384EccCtEnv.call f as rs

/-! ## 3. Refinement, `plain.prod` Projection, & CT Stepping Helpers -/

private theorem p384EccCtEnv_refines_bssl : p384EccCtEnv.Refines p384BsslCtEnv := by
  intro f as bs args m tr Q X h
  have hsig := p384EccCtEnv_only_mod_sigs f as bs args m tr Q X h
  simp only [p384EccMod, Module.sigs, List.append_nil, List.map_cons, List.map_nil, Fn.sig,
    p384MulFn, p384SqrFn, p384AddFn, p384SubFn, p384OppFn, p384SelectznzFn,
    p384FeSqrNFn, p384FeInvFn, p384PointNegFn, p384PointDoubleFn, p384PointAddFn,
    p384ScalarmultFn, p384ScalarmultBytesFn, List.mem_cons, List.not_mem_nil, or_false,
    Prod.mk.injEq] at hsig
  rcases hsig with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    first | exact Or.inl h | exact h

private def tupLiftUnit {W : Type} : {sig : List (List Ty)} →
    Tup (ContG W) sig → Tup (ContG (Unit × W)) sig
  | [], () => ()
  | _ :: _, (j, js) => (fun xs m w => j xs m w.2, tupLiftUnit js)

private theorem tupLiftUnit_get {W : Type} : {sig : List (List Ty)} → (Js : Tup (ContG W) sig) →
    {ts : List Ty} → (i : Member ts sig) →
    (tupLiftUnit Js).get i = fun xs m w => (Js.get i) xs m w.2
  | _ :: _, (_, _), _, .here => rfl
  | _ :: _, (_, js), _, .there i => tupLiftUnit_get js i

private theorem prodProjD_zip {W : Type} : {sig : List (List Ty)} → (Js : Tup (ContG W) sig) →
    ∀ p ∈ Tup.zip (tupLiftUnit Js) Js, ∀ xs m w, p.2.1 xs m ((), w) → p.2.2 xs m w
  | [], () => fun _ h => nomatch h
  | _ :: _, (_, js) => fun p hp => by
    cases hp with
    | head => exact fun _ _ _ h => h
    | tail _ hp => exact prodProjD_zip js p hp

private theorem wpGen_plain_prod_proj_aux {W : Type} {S : ObsSem W} (hS : S.Mono)
    {Γ₁ : WpEnvG (Unit × W)} {Γ₂ : WpEnvG W}
    (hΓ : ∀ f as bs args m w (P : PostG (Unit × W) bs) (E : XPostG (Unit × W)),
      Γ₁.call f as bs args m ((), w) P E →
      Γ₂.call f as bs args m w (fun r m' w' => P r m' ((), w'))
        (fun g cs xs m' w' => E g cs xs m' ((), w')))
    {rs : List Ty} {G : Ctx Val Val} {D : Ctx (ContG (Unit × W)) (ContG W)}
    {e₁ : Expr Val (ContG (Unit × W)) rs} {e₂ : Expr Val (ContG W) rs} (hwf : Wf G D e₁ e₂) :
    ∀ {Q : PostG (Unit × W) rs} {X : XPostG (Unit × W)},
      DiagV G → (∀ p ∈ D, ∀ xs m w, p.2.1 xs m ((), w) → p.2.2 xs m w) →
      ∀ m w, wpGen (ObsSem.plain.prod S) Γ₁ Q X e₁ m ((), w) →
        wpGen S Γ₂ (fun r m' w' => Q r m' ((), w'))
          (fun g cs xs m' w' => X g cs xs m' ((), w')) e₂ m w := by
  induction hwf using Wf.induct with
  | let_ hop _ ih =>
    intro Q X hG hD m w hw
    cases hop with | mk code hargs =>
    simp only [wpGen, Op.wp, ObsSem.prod, ObsSem.plain] at hw ⊢
    rw [← trel_vals hG hargs]
    exact OpCode.wp_mono code _
      (fun vs hs => hS.let_mono code _ w _ _ (fun _ => ih vs vs (hG.append vs) hD m _) hs) hw
  | roAddr _ _ _ => intro _ _ _ _ _ _ hw; exact hw.2
  | fnAddr _ _ _ => intro _ _ _ _ _ _ hw; exact hw.2
  | callInd _ _ _ _ => intro _ _ _ _ _ _ hw; exact hw.2
  | load t ha _ ih =>
    intro Q X hG hD m w ⟨v, hv, hs⟩
    simp only [wpGen, ObsSem.prod, ObsSem.plain] at hs ⊢
    rw [← argRel_val hG ha]
    exact ⟨v, hv, hS.load_mono t _ w _ _ (fun _ => ih v v (hG.cons v) hD m _) hs⟩
  | store hv ha _ ih =>
    intro Q X hG hD m w ⟨hok, hs⟩
    simp only [wpGen, ObsSem.prod, ObsSem.plain] at hs ⊢
    rw [← argRel_val hG hv, ← argRel_val hG ha]
    exact ⟨hok, hS.store_mono _ _ w _ _ (fun _ => ih hG hD _ _) hs⟩
  | call f hargs _ ih =>
    intro Q X hG hD m w hw
    simp only [wpGen, ObsSem.prod, ObsSem.plain] at hw ⊢
    refine hS.call_mono f w _ _ (fun w' ⟨P, E, hcall, hk, hex⟩ => ?_) hw
    exact ⟨fun r m' w'' => P r m' ((), w''), fun g cs xs m' w'' => E g cs xs m' ((), w''),
      hΓ f _ _ _ m w' P E (by rwa [← trel_vals hG hargs]),
      fun r m' w'' hp => ih r r (hG.append r) hD m' w'' (hk r m' ((), w'') hp),
      fun g cs xs m' w'' he => hex g cs xs m' ((), w'') he⟩
  | callTable tbl hidx hargs _ ih =>
    intro Q X hG hD m w ⟨f, hf, hw⟩
    simp only [wpGen, ObsSem.prod, ObsSem.plain] at hw ⊢
    rw [← argRel_val hG hidx]
    refine ⟨f, hf, hS.callTable_mono tbl _ f w _ _ (fun w' ⟨P, E, hcall, hk, hex⟩ => ?_) hw⟩
    exact ⟨fun r m' w'' => P r m' ((), w''), fun g cs xs m' w'' => E g cs xs m' ((), w''),
      hΓ f _ _ _ m w' P E (by rwa [← trel_vals hG hargs]),
      fun r m' w'' hp => ih r r (hG.append r) hD m' w'' (hk r m' ((), w'') hp),
      fun g cs xs m' w'' he => hex g cs xs m' ((), w'') he⟩
  | @stackalloc _ _ size align ts _ _ k₁ _ _ _ ihb ihk =>
    intro Q X hG hD m w ⟨hok, hw⟩
    refine ⟨hok, fun p bs hal hlen m_all hm => ?_⟩
    simp only [ObsSem.prod, ObsSem.plain] at hw
    refine hS.stackalloc_mono size align p w _ _ (fun w' hb done₂ hdone₂ => ?_)
      (hw p bs hal hlen m_all hm)
    let done₁ : ContG (Unit × W) ts := fun res m_out w'' => done₂ res m_out w''.2
    have hdone₁ : ∀ res m_out w'',
        (∃ m', (Eq m' ⋆ region p size) m_out ∧
          wpGen (ObsSem.plain.prod S) Γ₁ Q X (k₁ res) m' w'') → done₁ res m_out w'' := by
      rintro res m_out ⟨⟨⟩, w''⟩ ⟨m', hm', hkr⟩
      exact hdone₂ res m_out w'' ⟨m', hm', ihk res res (hG.append res) hD m' w'' hkr⟩
    have hD' : ∀ q ∈ ([⟨ts, done₁, done₂⟩] :
        List ((ts : List Ty) × ContG (Unit × W) ts × ContG W ts)),
        ∀ xs m' w'', q.2.1 xs m' ((), w'') → q.2.2 xs m' w'' := by
      intro q hq _ _ _ h1; rcases List.mem_singleton.1 hq with rfl; exact h1
    exact ihb p p done₁ done₂ (hG.cons (t := i64) p) hD' m_all w' (hb done₁ hdone₁)
  | jnz hc _ _ iht ihe =>
    intro Q X hG hD m w hw
    simp only [wpGen, ObsSem.prod, ObsSem.plain] at hw ⊢
    rw [← argRel_val hG hc]
    exact hS.jnz_mono _ w _ _ (fun w' ⟨ht, he⟩ =>
      ⟨fun h1 => iht hG hD m w' (ht h1), fun h0 => ihe hG hD m w' (he h0)⟩) hw
  | jump hj hargs =>
    intro Q X hG hD m w hw
    simp only [wpGen, ObsSem.prod, ObsSem.plain] at hw ⊢
    refine hS.jump_mono w _ _ (fun w' h => ?_) hw
    rw [← trel_vals hG hargs]; exact hD _ hj _ m w' h
  | ret hvs =>
    intro Q X hG _ m w hw
    simp only [wpGen, ObsSem.prod, ObsSem.plain] at hw ⊢
    refine hS.ret_mono w _ _ (fun w' h => ?_) hw
    rwa [← trel_vals hG hvs]
  | exit f hargs =>
    intro Q X hG _ m w hw
    simp only [wpGen, ObsSem.prod, ObsSem.plain] at hw ⊢
    refine hS.exit_mono f w _ _ (fun w' h => ?_) hw
    rwa [← trel_vals hG hargs]
  | hlt => intro _ _ _ _ _ _ hw; exact hw.2
  | group _ _ ihb ihk =>
    intro Q X hG hD m w hw Js₂ hCl2
    simp only [wpGen] at hw
    let hD' := fun p hp => match List.mem_append.mp hp with
      | Or.inl h1 => prodProjD_zip Js₂ p h1
      | Or.inr h2 => hD p h2
    refine ihk (tupLiftUnit Js₂) Js₂ hG hD' m w (hw (tupLiftUnit Js₂) ?_)
    rw [closedG_iff] at hCl2 ⊢
    rintro ts i xs m' ⟨⟨⟩, w'⟩ h1
    rw [tupLiftUnit_get]
    exact hCl2 ts i xs m' w' (ihb (tupLiftUnit Js₂) Js₂ i xs xs (hG.append xs) hD' m' w' h1)

private theorem func_wpGen_plain_prod_proj {W : Type} {S : ObsSem W} (hS : S.Mono)
    {Γ₁ : WpEnvG (Unit × W)} {Γ₂ : WpEnvG W}
    (hΓ : ∀ f as bs args m w (P : PostG (Unit × W) bs) (E : XPostG (Unit × W)),
      Γ₁.call f as bs args m ((), w) P E →
      Γ₂.call f as bs args m w (fun r m' w' => P r m' ((), w'))
        (fun g cs xs m' w' => E g cs xs m' ((), w')))
    {as rs : List Ty} {f : Func as rs} (hwf : f.Wf)
    {args : Tup Val as} {m : Mem 64} {w : W}
    {Q : PostG (Unit × W) rs} {X : XPostG (Unit × W)}
    (hw : f.wpGen (ObsSem.plain.prod S) Γ₁ args m ((), w) Q X) :
    f.wpGen S Γ₂ args m w (fun r m' w' => Q r m' ((), w'))
      (fun g cs xs m' w' => X g cs xs m' ((), w')) :=
  wpGen_plain_prod_proj_aux hS hΓ (hwf Val Val (ContG (Unit × W)) (ContG W) args args)
    (diag_zip args) (fun _ h => nomatch h) m w hw

private def emptyFnEnv : Env := fun _ _ _ _ _ _ _ => False
private def emptyCtEnv : WpEnvG LeakTrace := ⟨fun _ _ _ _ _ _ _ _ => False⟩

private theorem leaf_specFnCt_ok {as rs : List Ty} {f : Func as rs} {spFn : Spec as rs}
    {spCt : SpecG LeakTrace as rs} (hwf : f.Wf)
    (hFn : ∀ args m Q X, spFn args m Q X → f.wp emptyFnEnv args m Q X)
    (hCt : ∀ args m tr Q X, spCt args m tr Q X → f.wpGen ObsSem.ct emptyCtEnv args m tr Q X)
    (Γ : WpEnvG LeakTrace) :
    ∀ args m tr Q X, specFnCt spFn spCt args m tr Q X → f.wpGen ObsSem.ct Γ args m tr Q X := by
  rintro args m tr Q X ⟨P₁, P₂, E₁, E₂, hf, hc, hQ, hX⟩
  have hconj := Func.wp_and_ct_conj hwf (hFn args m P₁ E₁ hf) (hCt args m tr P₂ E₂ hc)
  have hproj := func_wpGen_plain_prod_proj ObsSem.ct_mono
    (Γ₁ := (WpEnvG.ofEnv emptyFnEnv).Prod emptyCtEnv) (Γ₂ := Γ)
    (fun _ _ _ _ _ _ _ _ ⟨_, _, _, _, h0, _⟩ => False.elim h0) hwf hconj
  exact Func.wpGen_conseq ObsSem.ct_mono (fun _ _ _ _ _ _ _ _ h => h) hwf
    (fun r m' tr' ⟨h1, h2⟩ => hQ r m' tr' h1 h2)
    (fun g cs xs m' tr' ⟨h1, h2⟩ => hX g cs xs m' tr' h1 h2) hproj

private theorem bssl_region_reclaim {p : BitVec 64} {n : Nat} {P : Mem 64 → Prop} {m_out : Mem 64}
    (hm : (region p n ⋆ P) m_out) : ∃ m', (Eq m' ⋆ region p n) m_out ∧ P m' := by
  have hm' : (P ⋆ region p n) m_out := fperm% hm
  obtain ⟨m1, m2, hu, hd, hP, hR⟩ := sep_iff.mp hm'
  exact ⟨m1, sep_iff.mpr ⟨m1, m2, hu, hd, rfl, hR⟩, hP⟩

private theorem bssl_wsMem_to_region {n : Nat} {p : BitVec 64} {m : Mem 64}
    (hlt : 48 * n < 2 ^ 64) (hm : wsMem n p m) : region p (48 * n) m := by
  induction n generalizing p m with
  | zero => rw [Nat.mul_zero, region_zero]; exact hm
  | succ k ih =>
    obtain ⟨m1, m2, hu, hd, ⟨xs, hlen, hxs⟩, h2⟩ := sep_iff.mp hm
    have hr1 : region p 48 m1 := by
      have h := array64_to_region (by rw [hlen]; decide) hxs; rwa [hlen] at h
    have hr2 : region (p + 48#64) (48 * k) m2 :=
      ih (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 48 (Nat.le_succ k)) hlt) h2
    have hm' : (region p 48 ⋆ region (p + BitVec.ofNat 64 48) (48 * k)) m :=
      sep_iff.mpr ⟨m1, m2, hu, hd, hr1, hr2⟩
    rwa [region_merge_eq (n := 48 * (k + 1)) (by rw [Nat.mul_succ, Nat.add_comm])
      (Nat.le_of_lt hlt)] at hm'

private theorem bssl_region_to_wsMem {n : Nat} {p : BitVec 64} {m : Mem 64}
    (hlt : 48 * n < 2 ^ 64) (hm : region p (48 * n) m) : wsMem n p m := by
  obtain ⟨bs, hlen, rfl⟩ := hm; exact eq_At_to_wsMem n p bs hlen hlt rfl

private theorem bssl_wsMem_22_split6_ct (ws : BitVec 64) :
    wsMem 22 ws = (wsMem 6 ws ⋆ wsMem 16 (ws + 288#64)) :=
  wsMem_add 6 16 ws

private theorem bssl_wsMem_22_split2_ct (ws : BitVec 64) :
    wsMem 22 ws = (feAny ws ⋆ feAny (ws + 48#64) ⋆ wsMem 20 (ws + 96#64)) := by
  rw [wsMem_add 2 20 ws, show BitVec.ofNat 64 (48 * 2) = 96#64 from rfl]
  simp only [wsMem, sep_emp, sep_assoc]

private theorem bssl_wsMem_24_split22_ct (p : BitVec 64) :
    wsMem 24 p = (affAny p ⋆ wsMem 22 (p + 96#64)) := by
  rw [wsMem_add 2 22 p, show BitVec.ofNat 64 (48 * 2) = 96#64 from rfl]
  simp only [wsMem, affAny, sep_emp, sep_assoc]

private theorem bssl_wsMem_28_eq_ct (ws : BitVec 64) :
    wsMem 28 ws =
      (wsMem 22 ws ⋆ feAny (ws + 1056#64) ⋆ feAny (ws + 1104#64) ⋆
       feAny (ws + 1152#64) ⋆ feAny (ws + 1200#64) ⋆ feAny (ws + 1248#64) ⋆
       feAny (ws + 1296#64)) := by
  rw [wsMem_add 22 6 ws, show BitVec.ofNat 64 (48 * 22) = 1056#64 from rfl,
    wsMem_6_eq (ws + 1056#64)]
  simp only [BitVec.add_assoc, sep_assoc,
    show (1056#64 : BitVec 64) + 48#64 = 1104#64 from rfl,
    show (1056#64 : BitVec 64) + 96#64 = 1152#64 from rfl,
    show (1056#64 : BitVec 64) + 144#64 = 1200#64 from rfl,
    show (1056#64 : BitVec 64) + 192#64 = 1248#64 from rfl,
    show (1056#64 : BitVec 64) + 240#64 = 1296#64 from rfl]

private theorem bssl_region_97_split (p : BitVec 64) :
    region p 97 = (region p 1 ⋆ feAny (p + 1#64) ⋆ feAny (p + 49#64)) := by
  funext m; apply propext
  have hsp : region p 97 = (region p 1 ⋆ region (p + 1#64) 48 ⋆ region (p + 49#64) 48) := by
    have h1 := region_split (a := p) (n1 := 1) (n2 := 96) (by decide)
    have h2 := region_split (a := p + 1#64) (n1 := 48) (n2 := 48) (by decide)
    rw [BitVec.add_assoc, show (1#64 : BitVec 64) + 48#64 = 49#64 from rfl] at h2
    rw [h1, h2, sep_assoc]
  rw [hsp]
  have hfe : ∀ q, region q 48 = feAny q := fun q => by
    funext m'; apply propext
    constructor
    · rintro ⟨bs, hlen, rfl⟩; exact eq_At_to_feAny hlen rfl
    · rintro ⟨xs, hlen, hxs⟩
      have h := array64_to_region (by rw [hlen]; decide) hxs; rwa [hlen] at h
  rw [hfe (p + 1#64), hfe (p + 49#64)]

private theorem bssl_affMem_to_affAny {p : BitVec 64} {x y : Nat} {m : Mem 64}
    (h : affMem p x y m) : affAny p m :=
  Std.ExtHashMap.sep_mono (fun _ => feMem_to_feAny) (fun _ => feMem_to_feAny) h

local macro "ct_branch_true" : tactic => `(tactic|
  simp only [BitVec.ofNat_eq_ofNat, evalBits_eq_beq, beq_self_eq_true,
    Bool.and_self, Bool.true_eq_false, eq_self, true_implies, false_implies, and_true])

section CtPrimitives
variable {Γ : WpEnvG LeakTrace} {rs : List Ty} {Q : PostG LeakTrace rs}
  {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}

private theorem ct_load6K {p : BitVec 64} {H R : Mem 64 → Prop} [MemSplit (feAny p) H R]
    {k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 →
      Expr Val (ContG LeakTrace) rs} (hm : H m)
    (hk : ∀ x0 x1 x2 x3 x4 x5,
      wpGen ObsSem.ct Γ Q X (k x0 x1 x2 x3 x4 x5) m (tr ++ eccLoad6Leak p)) :
    wpGen ObsSem.ct Γ Q X (load6K p k) m tr := by
  obtain ⟨xs, hxs, hm'⟩ := feAny_elim (split1_fwd (A := feAny p) hm)
  obtain ⟨x0, x1, x2, x3, x4, x5, rfl⟩ := list6_bv_eq hxs
  exact load6K_ct hm' (hk x0 x1 x2 x3 x4 x5)

private theorem ct_load6K_feMem {p : BitVec 64} {v : Nat} {H R : Mem 64 → Prop}
    [MemSplit (feMem p v) H R]
    {k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 →
      Expr Val (ContG LeakTrace) rs} (hm : H m)
    (hk : ∀ x0 x1 x2 x3 x4 x5, limbsVal [x0, x1, x2, x3, x4, x5] = v → v < p384 →
      wpGen ObsSem.ct Γ Q X (k x0 x1 x2 x3 x4 x5) m (tr ++ eccLoad6Leak p)) :
    wpGen ObsSem.ct Γ Q X (load6K p k) m tr := by
  obtain ⟨xs, hxs, hv, hlt, hm'⟩ := feMem_elim (split1_fwd (A := feMem p v) hm)
  obtain ⟨x0, x1, x2, x3, x4, x5, rfl⟩ := list6_bv_eq hxs
  exact load6K_ct hm' (hk x0 x1 x2 x3 x4 x5 hv hlt)

private theorem ct_storeConst6K {p c0 c1 c2 c3 c4 c5 : BitVec 64} {H R : Mem 64 → Prop}
    [MemSplit (feAny p) H R] {k : Expr Val (ContG LeakTrace) rs} (hm : H m)
    (hk : ∀ m', H m' → wpGen ObsSem.ct Γ Q X k m' (tr ++ eccStore6Leak p)) :
    wpGen ObsSem.ct Γ Q X (storeConst6K p c0 c1 c2 c3 c4 c5 k) m tr := by
  obtain ⟨old, hold, hm'⟩ := feAny_elim (split1_fwd (A := feAny p) hm)
  unfold storeConst6K storeArgsK
  refine storeArgsFromK_ct_mem 0 old [.imm c0, .imm c1, .imm c2, .imm c3, .imm c4, .imm c5]
    (by simp [hold]) (by simpa using hm') fun m' hm' => ?_
  rw [show p + BitVec.ofNat 64 (8 * 0) = p by simp] at hm'
  have h := hk m' (split1_bwd_of hm (feAny_intro rfl hm'))
  simpa [storeArgsLeak_6_eq] using h

private theorem ct_isZero6K {p : BitVec 64} {H R : Mem 64 → Prop} [MemSplit (feAny p) H R]
    {k : BitVec 64 → Expr Val (ContG LeakTrace) rs} (hm : H m)
    (hk : ∀ v, wpGen ObsSem.ct Γ Q X (k v) m (tr ++ eccLoad6Leak p)) :
    wpGen ObsSem.ct Γ Q X (isZero6K p k) m tr := by
  unfold isZero6K; refine ct_load6K hm fun _ _ _ _ _ _ => ?_; t_ct_unfold; exact hk _

private theorem ct_offsetK (base off : BitVec 64)
    (k : BitVec 64 → Expr Val (ContG LeakTrace) rs)
    (hk : wpGen ObsSem.ct Γ Q X (k (base + off)) m tr) :
    wpGen ObsSem.ct Γ Q X (offsetK base off k) m tr := by
  unfold offsetK
  by_cases h0 : (off == 0#64) = true
  · have heq : off = 0#64 := beq_iff_eq.mp h0; rw [ite_eq_left h0]; simpa [heq] using hk
  · rw [ite_eq_right h0]; t_ct_unfold; exact hk

private theorem ct_isZero12K {p : BitVec 64} {H R₁ R₂ : Mem 64 → Prop}
    [MemSplit (feAny p) H R₁] [MemSplit (feAny (p + 48#64)) R₁ R₂]
    {k : BitVec 64 → Expr Val (ContG LeakTrace) rs} (hm : H m)
    (hk : ∀ v, wpGen ObsSem.ct Γ Q X (k v) m (tr ++ eccLoad6Leak p ++ eccLoad6Leak (p + 48#64))) :
    wpGen ObsSem.ct Γ Q X (isZero12K p k) m tr := by
  unfold isZero12K
  have h2 : (feAny p ⋆ feAny (p + 48#64) ⋆ R₂) m := split2_fwd hm
  refine ct_load6K h2 fun _ _ _ _ _ _ => ct_offsetK p 48#64 _ <| ct_load6K h2 fun _ _ _ _ _ _ => ?_
  t_ct_unfold; exact hk _

private theorem ct_extractBit6K (k0 k1 k2 k3 k4 k5 bitIdx : BitVec 64)
    {k : BitVec 64 → Expr Val (ContG LeakTrace) rs}
    (hk : ∀ b, wpGen ObsSem.ct Γ Q X (k b) m tr) :
    wpGen ObsSem.ct Γ Q X (extractBit6K k0 k1 k2 k3 k4 k5 bitIdx k) m tr := by
  unfold extractBit6K; t_ct_unfold; exact hk _

private theorem ct_subb_step (a b : Arg Val i64) (c : Arg Val .bool)
    (k : Tup Val [i64, .bool] → Expr Val (ContG LeakTrace) rs)
    (hk : ∀ (d : BitVec 64) (bo : Bool),
      d.toNat + b.val.toNat + c.val.toNat = a.val.toNat + bo.toNat * 2 ^ 64 →
      wpGen ObsSem.ct Γ Q X (k (d, bo, ())) m tr) :
    wpGen ObsSem.ct Γ Q X (.let_ (Op.mk (.subb 64) (a, b, c, ())) k) m tr :=
  ⟨rfl, hk _ _ (subb_toNat _ _ _)⟩

private theorem ct_ltP384K_true {x0 x1 x2 x3 x4 x5 : BitVec 64}
    (hlt : limbsVal [x0, x1, x2, x3, x4, x5] < p384)
    {k : Bool → Expr Val (ContG LeakTrace) rs} (hk : wpGen ObsSem.ct Γ Q X (k true) m tr) :
    wpGen ObsSem.ct Γ Q X (ltP384EccK x0 x1 x2 x3 x4 x5 k) m tr := by
  unfold ltP384EccK ltLimbs6K
  refine ct_subb_step _ _ _ _ fun _ _ h0 => ct_subb_step _ _ _ _ fun _ _ h1 =>
    ct_subb_step _ _ _ _ fun _ _ h2 => ct_subb_step _ _ _ _ fun _ _ h3 =>
    ct_subb_step _ _ _ _ fun _ _ h4 => ct_subb_step _ _ _ _ fun _ w5 h5 => ?_
  simp only [Arg.val, Bool.toNat_false, Nat.add_zero] at h0 h1 h2 h3 h4 h5
  have hw5 : w5 = true := (ltP384Ecc_borrow_iff h0 h1 h2 h3 h4 h5).mpr hlt
  rwa [hw5]

private theorem ct_store_u8_region0 {p : BitVec 64} {v : BitVec 8} {H R : Mem 64 → Prop}
    [MemSplit (region p 1) H R] {P : Mem 64 → Prop} (hm : H m) (hk : ∀ m', H m' → P m') :
    storeOk m i8 p ∧ P (storeMem m i8 p v) := by
  have hst := CtKit.store_region_bits (b := 1) (base := p) (len := 1) (off := 0) v
    (by decide) (by decide) (by decide) (split1_fwd hm)
  rw [show p + BitVec.ofNat 64 0 = p by simp] at hst
  exact ⟨hst.1, hk _ (split1_bwd_of hm hst.2)⟩

private theorem ct_void_call {as : List Ty} {l : LeakTrace} {f : Sym} {args : Tup (Arg Val) as}
    {P : Mem 64 → Prop} {k : Expr Val (ContG LeakTrace) rs}
    (hc : Γ.call f as [] (vals args) m (tr ++ [.call f])
      (fun _ m' tr' => P m' ∧ tr' = tr ++ (.call f :: l)) (fun _ _ _ _ _ => False))
    (hk : ∀ m', P m' → wpGen ObsSem.ct Γ Q X k m' (tr ++ (.call f :: l))) :
    wpGen ObsSem.ct Γ Q X (.call (bs := []) f args fun _ => k) m tr :=
  ⟨fun _ m' tr' => P m' ∧ tr' = tr ++ (.call f :: l), fun _ _ _ _ _ => False, hc,
    fun _ m' _ ⟨hm', htr⟩ => htr ▸ hk m' hm', fun _ _ _ _ _ hx => nomatch hx⟩

private theorem ct_ret1_call {as : List Ty} {l : LeakTrace} {f : Sym} {args : Tup (Arg Val) as}
    {P : BitVec 64 → Mem 64 → Prop} {k : Tup Val [i64] → Expr Val (ContG LeakTrace) rs}
    (hc : Γ.call f as [i64] (vals args) m (tr ++ [.call f])
      (fun r m' tr' => P r.1 m' ∧ tr' = tr ++ (.call f :: l)) (fun _ _ _ _ _ => False))
    (hk : ∀ r m', P r m' → wpGen ObsSem.ct Γ Q X (k (r, ())) m' (tr ++ (.call f :: l))) :
    wpGen ObsSem.ct Γ Q X (.call (bs := [i64]) f args k) m tr :=
  ⟨fun r m' tr' => P r.1 m' ∧ tr' = tr ++ (.call f :: l), fun _ _ _ _ _ => False, hc,
    fun ⟨r, ⟨⟩⟩ m' _ ⟨hm', htr⟩ => htr ▸ hk r m' hm', fun _ _ _ _ _ hx => nomatch hx⟩

private theorem ct_callBinDisj {f : Sym} {out pa pb : BitVec 64} {H R₁ R₂ R₃ : Mem 64 → Prop}
    [MemSplit (feAny out) H R₁] [MemSplit (feAny pa) R₁ R₂] [MemSplit (feAny pb) R₂ R₃]
    {k : Expr Val (ContG LeakTrace) rs}
    (hf : ∀ args m tr Q X, feBinCtSpec args m tr Q X →
      Γ.call f [i64, i64, i64] [] args m tr Q X) (hm : H m)
    (hk : ∀ m', H m' → wpGen ObsSem.ct Γ Q X k m' (tr ++ eccCall3Leak f out pa pb)) :
    wpGen ObsSem.ct Γ Q X (callVoid3K f out pa pb k) m tr := by
  have hm1 : (feAny out ⋆ feAny pa ⋆ feAny pb ⋆ R₃) m := split3_fwd hm
  exact ct_void_call (P := fun m' => (feAny out ⋆ feAny pa ⋆ feAny pb ⋆ R₃) m')
    (hf (out, pa, pb, ()) m _ _ _ (Or.inl ⟨R₃, hm1, fun _ h =>
      ⟨h, by dsimp only [vals, Arg.val]; rw [List.append_assoc, List.singleton_append]⟩⟩))
    fun m' hm' => hk m' (split3_bwd_of hm hm')

private theorem ct_callBinAliasA {f : Sym} {pa pb : BitVec 64} {H R₁ R₂ : Mem 64 → Prop}
    [MemSplit (feAny pa) H R₁] [MemSplit (feAny pb) R₁ R₂] {k : Expr Val (ContG LeakTrace) rs}
    (hf : ∀ args m tr Q X, feBinCtSpec args m tr Q X →
      Γ.call f [i64, i64, i64] [] args m tr Q X) (hm : H m)
    (hk : ∀ m', H m' → wpGen ObsSem.ct Γ Q X k m' (tr ++ eccCall3Leak f pa pa pb)) :
    wpGen ObsSem.ct Γ Q X (callVoid3K f pa pa pb k) m tr := by
  have hm1 : (feAny pa ⋆ feAny pb ⋆ R₂) m := split2_fwd hm
  exact ct_void_call (P := fun m' => (feAny pa ⋆ feAny pb ⋆ R₂) m')
    (hf (pa, pa, pb, ()) m _ _ _ (Or.inr <| Or.inl ⟨rfl, R₂, hm1, fun _ h =>
      ⟨h, by dsimp only [vals, Arg.val]; rw [List.append_assoc, List.singleton_append]⟩⟩))
    fun m' hm' => hk m' (split2_bwd_of hm hm')

private theorem ct_callBinAliasB {f : Sym} {pa pb : BitVec 64} {H R₁ R₂ : Mem 64 → Prop}
    [MemSplit (feAny pa) H R₁] [MemSplit (feAny pb) R₁ R₂] {k : Expr Val (ContG LeakTrace) rs}
    (hf : ∀ args m tr Q X, feBinCtSpec args m tr Q X →
      Γ.call f [i64, i64, i64] [] args m tr Q X) (hm : H m)
    (hk : ∀ m', H m' → wpGen ObsSem.ct Γ Q X k m' (tr ++ eccCall3Leak f pb pa pb)) :
    wpGen ObsSem.ct Γ Q X (callVoid3K f pb pa pb k) m tr := by
  have hm1 : (feAny pa ⋆ feAny pb ⋆ R₂) m := split2_fwd hm
  exact ct_void_call (P := fun m' => (feAny pa ⋆ feAny pb ⋆ R₂) m')
    (hf (pb, pa, pb, ()) m _ _ _ (Or.inr <| Or.inr <| Or.inl ⟨rfl, R₂, hm1, fun _ h =>
      ⟨h, by dsimp only [vals, Arg.val]; rw [List.append_assoc, List.singleton_append]⟩⟩))
    fun m' hm' => hk m' (split2_bwd_of hm hm')

private theorem ct_callBinSameIn {f : Sym} {out pa : BitVec 64} {H R₁ R₂ : Mem 64 → Prop}
    [MemSplit (feAny out) H R₁] [MemSplit (feAny pa) R₁ R₂] {k : Expr Val (ContG LeakTrace) rs}
    (hf : ∀ args m tr Q X, feBinCtSpec args m tr Q X →
      Γ.call f [i64, i64, i64] [] args m tr Q X) (hm : H m)
    (hk : ∀ m', H m' → wpGen ObsSem.ct Γ Q X k m' (tr ++ eccCall3Leak f out pa pa)) :
    wpGen ObsSem.ct Γ Q X (callVoid3K f out pa pa k) m tr := by
  have hm1 : (feAny out ⋆ feAny pa ⋆ R₂) m := split2_fwd hm
  exact ct_void_call (P := fun m' => (feAny out ⋆ feAny pa ⋆ R₂) m')
    (hf (out, pa, pa, ()) m _ _ _ (Or.inr <| Or.inr <| Or.inr <| Or.inr ⟨rfl, R₂, hm1,
      fun _ h => ⟨h, by rw [List.append_assoc, List.singleton_append]⟩⟩))
    fun m' hm' => hk m' (split2_bwd_of hm hm')

private theorem ct_callSqrDisj {out pa : BitVec 64} {H R₁ R₂ : Mem 64 → Prop}
    [MemSplit (feAny out) H R₁] [MemSplit (feAny pa) R₁ R₂] {k : Expr Val (ContG LeakTrace) rs}
    (hf : ∀ args m tr Q X, feSqrCtSpec args m tr Q X →
      Γ.call "p384_sqr" [i64, i64] [] args m tr Q X) (hm : H m)
    (hk : ∀ m', H m' → wpGen ObsSem.ct Γ Q X k m' (tr ++ eccCallSqrLeak out pa)) :
    wpGen ObsSem.ct Γ Q X (callVoid2K "p384_sqr" out pa k) m tr := by
  have hm1 : (feAny out ⋆ feAny pa ⋆ R₂) m := split2_fwd hm
  exact ct_void_call (P := fun m' => (feAny out ⋆ feAny pa ⋆ R₂) m')
    (hf (out, pa, ()) m _ _ _ (Or.inl ⟨R₂, hm1, fun _ h =>
      ⟨h, by dsimp only [vals, Arg.val]; rw [List.append_assoc, List.singleton_append]⟩⟩))
    fun m' hm' => hk m' (split2_bwd_of hm hm')

private theorem ct_callSelDisj
    (hSel : ∀ args m tr Q X, feSelCtSpec args m tr Q X →
      Γ.call "p384_selectznz" [i64, i64, i64, i64] [] args m tr Q X)
    {out cond pa pb : BitVec 64} {H R₁ R₂ R₃ : Mem 64 → Prop}
    [MemSplit (feAny out) H R₁] [MemSplit (feAny pa) R₁ R₂] [MemSplit (feAny pb) R₂ R₃]
    {k : Expr Val (ContG LeakTrace) rs} (hm : H m)
    (hk : ∀ m', H m' → wpGen ObsSem.ct Γ Q X k m' (tr ++ eccCallSelLeak out pa pb)) :
    wpGen ObsSem.ct Γ Q X (callVoid4K "p384_selectznz" out cond pa pb k) m tr := by
  have hm1 : (feAny out ⋆ feAny pa ⋆ feAny pb ⋆ R₃) m := split3_fwd hm
  exact ct_void_call (P := fun m' => (feAny out ⋆ feAny pa ⋆ feAny pb ⋆ R₃) m')
    (hSel (out, cond, pa, pb, ()) m _ _ _ (Or.inl ⟨R₃, hm1, fun _ h =>
      ⟨h, by rw [List.append_assoc, List.singleton_append]⟩⟩))
    fun m' hm' => hk m' (split3_bwd_of hm hm')

private theorem ct_callSelAliasA
    (hSel : ∀ args m tr Q X, feSelCtSpec args m tr Q X →
      Γ.call "p384_selectznz" [i64, i64, i64, i64] [] args m tr Q X)
    {cond pa pb : BitVec 64} {H R₁ R₂ : Mem 64 → Prop}
    [MemSplit (feAny pa) H R₁] [MemSplit (feAny pb) R₁ R₂]
    {k : Expr Val (ContG LeakTrace) rs} (hm : H m)
    (hk : ∀ m', H m' → wpGen ObsSem.ct Γ Q X k m' (tr ++ eccCallSelLeak pa pa pb)) :
    wpGen ObsSem.ct Γ Q X (callVoid4K "p384_selectznz" pa cond pa pb k) m tr := by
  have hm1 : (feAny pa ⋆ feAny pb ⋆ R₂) m := split2_fwd hm
  exact ct_void_call (P := fun m' => (feAny pa ⋆ feAny pb ⋆ R₂) m')
    (hSel (pa, cond, pa, pb, ()) m _ _ _ (Or.inr <| Or.inl ⟨rfl, R₂, hm1, fun _ h =>
      ⟨h, by rw [List.append_assoc, List.singleton_append]⟩⟩))
    fun m' hm' => hk m' (split2_bwd_of hm hm')

private theorem ct_callSelAliasB
    (hSel : ∀ args m tr Q X, feSelCtSpec args m tr Q X →
      Γ.call "p384_selectznz" [i64, i64, i64, i64] [] args m tr Q X)
    {cond pa pb : BitVec 64} {H R₁ R₂ : Mem 64 → Prop}
    [MemSplit (feAny pa) H R₁] [MemSplit (feAny pb) R₁ R₂]
    {k : Expr Val (ContG LeakTrace) rs} (hm : H m)
    (hk : ∀ m', H m' → wpGen ObsSem.ct Γ Q X k m' (tr ++ eccCallSelLeak pb pa pb)) :
    wpGen ObsSem.ct Γ Q X (callVoid4K "p384_selectznz" pb cond pa pb k) m tr := by
  have hm1 : (feAny pa ⋆ feAny pb ⋆ R₂) m := split2_fwd hm
  exact ct_void_call (P := fun m' => (feAny pa ⋆ feAny pb ⋆ R₂) m')
    (hSel (pb, cond, pa, pb, ()) m _ _ _ (Or.inr <| Or.inr <| Or.inl ⟨rfl, R₂, hm1, fun _ h =>
      ⟨h, by rw [List.append_assoc, List.singleton_append]⟩⟩))
    fun m' hm' => hk m' (split2_bwd_of hm hm')

private theorem ct_pointSelectK_aliasA
    (hSel : ∀ args m tr Q X, feSelCtSpec args m tr Q X →
      Γ.call "p384_selectznz" [i64, i64, i64, i64] [] args m tr Q X)
    {cond pa pb : BitVec 64} {H R₁ R₂ : Mem 64 → Prop}
    [MemSplit (jacAny pa) H R₁] [MemSplit (jacAny pb) R₁ R₂]
    {k : Expr Val (ContG LeakTrace) rs} (hm : H m)
    (hk : ∀ m', H m' → wpGen ObsSem.ct Γ Q X k m' (tr ++ eccPointSelLeak pa pa pb)) :
    wpGen ObsSem.ct Γ Q X (pointSelectK pa cond pa pb k) m tr := by
  unfold pointSelectK
  have h2 : (jacAny pa ⋆ jacAny pb ⋆ R₂) m := split2_fwd hm
  rw [jacAny_eq pa, jacAny_eq pb] at h2
  refine ct_callSelAliasA hSel h2 fun _ h2 =>
    ct_offsetK pa 48#64 _ <| ct_offsetK pa 48#64 _ <| ct_offsetK pb 48#64 _ <|
    ct_callSelAliasA hSel h2 fun _ h2 =>
    ct_offsetK pa 96#64 _ <| ct_offsetK pa 96#64 _ <| ct_offsetK pb 96#64 _ <|
    ct_callSelAliasA hSel h2 fun m' h2 => ?_
  rw [← jacAny_eq pa, ← jacAny_eq pb] at h2
  have h := hk m' (split2_bwd_of hm h2)
  dsimp only [eccPointSelLeak] at h; simpa only [List.append_assoc] using h

end CtPrimitives

private theorem bssl_hMul : ∀ args m tr Q X, feBinCtSpec args m tr Q X →
    p384BsslCtEnv.call "p384_mul" [i64, i64, i64] [] args m tr Q X :=
  fun _ _ _ _ _ h => Or.inr (Or.inl h)

private theorem bssl_hSqr : ∀ args m tr Q X, feSqrCtSpec args m tr Q X →
    p384BsslCtEnv.call "p384_sqr" [i64, i64] [] args m tr Q X :=
  fun _ _ _ _ _ h => Or.inr (Or.inl h)

private theorem bssl_hAdd : ∀ args m tr Q X, feBinCtSpec args m tr Q X →
    p384BsslCtEnv.call "p384_add" [i64, i64, i64] [] args m tr Q X :=
  fun _ _ _ _ _ h => Or.inr (Or.inl h)

private theorem bssl_hSub : ∀ args m tr Q X, feBinCtSpec args m tr Q X →
    p384BsslCtEnv.call "p384_sub" [i64, i64, i64] [] args m tr Q X :=
  fun _ _ _ _ _ h => Or.inr (Or.inl h)

private theorem bssl_hSel : ∀ args m tr Q X, feSelCtSpec args m tr Q X →
    p384BsslCtEnv.call "p384_selectznz" [i64, i64, i64, i64] [] args m tr Q X :=
  fun _ _ _ _ _ h => Or.inr h

section BsslCtCalls
variable {rs : List Ty} {Q : PostG LeakTrace rs} {X : XPostG LeakTrace}
  {m : Mem 64} {tr : LeakTrace}

private theorem ct_callFeInvDisj {out pa ws : BitVec 64} {H R₁ R₂ R₃ : Mem 64 → Prop}
    [MemSplit (feAny out) H R₁] [MemSplit (feAny pa) R₁ R₂] [MemSplit (wsMem 6 ws) R₂ R₃]
    {k : Expr Val (ContG LeakTrace) rs} (hm : H m)
    (hk : ∀ m', H m' → wpGen ObsSem.ct p384BsslCtEnv Q X k m' (tr ++ feInvCallLeak out pa ws)) :
    wpGen ObsSem.ct p384BsslCtEnv Q X (callVoid3K "p384_fe_inv" out pa ws k) m tr := by
  have hm1 : (feAny out ⋆ feAny pa ⋆ wsMem 6 ws ⋆ R₃) m := split3_fwd hm
  exact ct_void_call (P := fun m' => (feAny out ⋆ feAny pa ⋆ wsMem 6 ws ⋆ R₃) m')
    (p384EccCtEnv_base4.2.1.symm ▸ (Or.inl ⟨R₃, hm1, fun _ h =>
      ⟨h, by rw [List.append_assoc, List.singleton_append]⟩⟩ :
      feInvCtSpec (out, pa, ws, ()) m (tr ++ [.call "p384_fe_inv"]) _ _))
    fun m' hm' => hk m' (split3_bwd_of hm hm')

private theorem ct_callPointDoubleAlias {pp ws : BitVec 64} {H R₁ R₂ : Mem 64 → Prop}
    [MemSplit (jacAny pp) H R₁] [MemSplit (wsMem 6 ws) R₁ R₂] {k : Expr Val (ContG LeakTrace) rs}
    (hm : H m)
    (hk : ∀ m', H m' →
      wpGen ObsSem.ct p384BsslCtEnv Q X k m' (tr ++ pointDoubleCallLeak pp pp ws)) :
    wpGen ObsSem.ct p384BsslCtEnv Q X (callVoid3K "p384_point_double" pp pp ws k) m tr := by
  have hm1 : (jacAny pp ⋆ wsMem 6 ws ⋆ R₂) m := split2_fwd hm
  exact ct_void_call (P := fun m' => (jacAny pp ⋆ wsMem 6 ws ⋆ R₂) m')
    (p384EccCtEnv_base4.2.2.1.symm ▸ (Or.inr ⟨rfl, R₂, hm1, fun _ h =>
      ⟨h, by rw [List.append_assoc, List.singleton_append]⟩⟩ :
      pointDoubleCtSpec (pp, pp, ws, ()) m (tr ++ [.call "p384_point_double"]) _ _))
    fun m' hm' => hk m' (split2_bwd_of hm hm')

private theorem ct_callPointAddDisj {out pp pq ws : BitVec 64} {H R₁ R₂ R₃ R₄ : Mem 64 → Prop}
    [MemSplit (jacAny out) H R₁] [MemSplit (jacAny pp) R₁ R₂]
    [MemSplit (jacAny pq) R₂ R₃] [MemSplit (wsMem 12 ws) R₃ R₄]
    {k : Expr Val (ContG LeakTrace) rs} (hm : H m)
    (hk : ∀ m', H m' →
      wpGen ObsSem.ct p384BsslCtEnv Q X k m' (tr ++ pointAddCallLeak out pp pq ws)) :
    wpGen ObsSem.ct p384BsslCtEnv Q X (callVoid4K "p384_point_add" out pp pq ws k) m tr :=
  ct_void_call (P := fun m' => (jacAny out ⋆ jacAny pp ⋆ jacAny pq ⋆ wsMem 12 ws ⋆ R₄) m')
    (by rw [show p384BsslCtEnv.call "p384_point_add" [i64, i64, i64, i64] [] = pointAddCtSpec
              from p384EccCtEnv_base4.2.2.2]
        dsimp only [vals, Arg.val]
        exact ⟨R₄, split4_fwd hm, fun _ h =>
          ⟨h, by rw [List.append_assoc, List.singleton_append]⟩⟩)
    fun m' hm' => hk m' (split4_bwd_of hm hm')

private theorem ct_callBe48SwapDisj {dst src : BitVec 64} {H R₁ R₂ : Mem 64 → Prop}
    [MemSplit (feAny dst) H R₁] [MemSplit (feAny src) R₁ R₂] {k : Expr Val (ContG LeakTrace) rs}
    (hm : H m)
    (hk : ∀ m', H m' →
      wpGen ObsSem.ct p384BsslCtEnv Q X k m'
        (tr ++ (.call "p384_be48_swap" :: p384Be48SwapBodyLeak dst src))) :
    wpGen ObsSem.ct p384BsslCtEnv Q X (callVoid2K "p384_be48_swap" dst src k) m tr := by
  have hm1 : (feAny dst ⋆ feAny src ⋆ R₂) m := split2_fwd hm
  exact ct_void_call (P := fun m' => (feAny dst ⋆ feAny src ⋆ R₂) m')
    (Or.inl <| Or.inl ⟨R₂, hm1, fun _ h =>
      ⟨h, by dsimp only [vals, Arg.val]; rw [List.append_assoc, List.singleton_append]⟩⟩)
    fun m' hm' => hk m' (split2_bwd_of hm hm')

private theorem ct_callBe48SwapFnCt {dst src : BitVec 64} {srcBs : List UInt8}
    {H R₁ R₂ : Mem 64 → Prop}
    [MemSplit (feAny dst) H R₁] [MemSplit (Eq (srcBs.At src)) R₁ R₂]
    {k : Expr Val (ContG LeakTrace) rs} (hs : srcBs.length = 48) (hm : H m)
    (hk : ∀ m', (Eq (srcBs.reverse.At dst) ⋆ Eq (srcBs.At src) ⋆ R₂) m' →
      wpGen ObsSem.ct p384BsslCtEnv Q X k m'
        (tr ++ (.call "p384_be48_swap" :: p384Be48SwapBodyLeak dst src))) :
    wpGen ObsSem.ct p384BsslCtEnv Q X (callVoid2K "p384_be48_swap" dst src k) m tr := by
  have h2 : (feAny dst ⋆ (Eq (srcBs.At src) ⋆ R₂)) m :=
    fperm% (split2_fwd (A := feAny dst) (B := Eq (srcBs.At src)) hm)
  obtain ⟨old, hold, hm1⟩ := feAny_elim h2
  rw [array64_eq_bytes64_At dst old (by rw [hold]; decide)] at hm1
  have ho : (bytes64 old).length = 48 := by rw [bytes64_length, hold]
  have hmCt : (feAny dst ⋆ feAny src ⋆ R₂) m := by
    have ha := sep_mono_left (P' := feAny dst) (fun _ => eq_At_to_feAny ho) hm1
    have hb : (feAny dst ⋆ (feAny src ⋆ R₂)) m :=
      sep_mono_r (fun _ => sep_mono_left (P' := feAny src) (fun _ => eq_At_to_feAny hs)) ha
    exact fperm% hb
  exact ct_void_call (Or.inr ⟨fun _ m' => (Eq (srcBs.reverse.At dst) ⋆ Eq (srcBs.At src) ⋆ R₂) m',
    fun _ _ tr' => tr' = (tr ++ [.call "p384_be48_swap"]) ++ p384Be48SwapBodyLeak dst src,
    fun _ _ _ _ => False, fun _ _ _ _ _ => False,
    Or.inl ⟨bytes64 old, srcBs, R₂, ho, hs, fperm% hm1, fun _ h => h⟩,
    Or.inl ⟨R₂, hmCt, fun _ _ => rfl⟩,
    fun _ m' tr' hm' htr => ⟨hm', by rw [htr, List.append_assoc, List.singleton_append]⟩,
    fun _ _ _ _ _ hf _ => False.elim hf⟩) hk

private theorem ct_callPointOnCurve_true {ppt ws : BitVec 64} {x y : Nat}
    {H R₁ R₂ : Mem 64 → Prop}
    [MemSplit (affMem ppt x y) H R₁] [MemSplit (wsMem 6 ws) R₁ R₂]
    {k : Tup Val [i64] → Expr Val (ContG LeakTrace) rs}
    (honC : p384OnCurveB x y = true) (hm : H m)
    (hk : ∀ m', H m' →
      wpGen ObsSem.ct p384BsslCtEnv Q X (k (1#64, ())) m'
        (tr ++ (.call "p384_point_on_curve" :: p384PointOnCurveBodyLeak ppt ws))) :
    wpGen ObsSem.ct p384BsslCtEnv Q X
      (.call (as := [i64, i64]) (bs := [i64]) "p384_point_on_curve" (.var ppt, .var ws, ()) k)
      m tr := by
  have hm2 : (affMem ppt x y ⋆ wsMem 6 ws ⋆ R₂) m := split2_fwd hm
  have hm2Any : (affAny ppt ⋆ wsMem 6 ws ⋆ R₂) m :=
    fperm% (sep_mono_left (P' := affAny ppt) (fun _ => bssl_affMem_to_affAny)
      (fperm% hm2 : (affMem ppt x y ⋆ (wsMem 6 ws ⋆ R₂)) m))
  refine ct_ret1_call (l := p384PointOnCurveBodyLeak ppt ws)
    (P := fun rc m' => rc = 1#64 ∧ (affMem ppt x y ⋆ wsMem 6 ws ⋆ R₂) m')
    (Or.inr ⟨fun r m' => r = (1#64, ()) ∧ (affMem ppt x y ⋆ wsMem 6 ws ⋆ R₂) m',
      fun _ _ tr' => tr' = (tr ++ [.call "p384_point_on_curve"]) ++ p384PointOnCurveBodyLeak ppt ws,
      fun _ _ _ _ => False, fun _ _ _ _ _ => False,
      ⟨x, y, R₂, hm2, fun m' hm' => ⟨by simp [honC], hm'⟩⟩,
      ⟨R₂, hm2Any, fun _ _ _ => rfl⟩,
      fun ⟨rc, ⟨⟩⟩ m' tr' ⟨hrc, hm'⟩ htr =>
        ⟨⟨by simpa using hrc, hm'⟩, by rw [htr, List.append_assoc, List.singleton_append]⟩,
      fun _ _ _ _ _ hf _ => False.elim hf⟩)
    fun rc m' ⟨hrc, hm'⟩ => by subst hrc; exact hk m' (split2_bwd_of hm hm')

private theorem ct_callScalarValid {pscalar : BitVec 64} {H R : Mem 64 → Prop}
    [MemSplit (feAny pscalar) H R] {k : Tup Val [i64] → Expr Val (ContG LeakTrace) rs} (hm : H m)
    (hk : ∀ rc, wpGen ObsSem.ct p384BsslCtEnv Q X (k (rc, ())) m
      (tr ++ (.call "p384_scalar_valid" :: p384ScalarValidBodyLeak pscalar))) :
    wpGen ObsSem.ct p384BsslCtEnv Q X
      (.call (as := [i64]) (bs := [i64]) "p384_scalar_valid" (.var pscalar, ()) k) m tr := by
  have hm1 : (feAny pscalar ⋆ R) m := split1_fwd hm
  exact ct_ret1_call (l := p384ScalarValidBodyLeak pscalar) (P := fun _ m' => m' = m)
    ⟨R, hm1, fun _ =>
      ⟨rfl, by dsimp only [vals, Arg.val]; rw [List.append_assoc, List.singleton_append]⟩⟩
    fun rc m' hm' => by subst hm'; exact hk rc

private theorem ct_callScalarmultChecked {out pscalar ppt ws : BitVec 64}
    {H R₁ R₂ R₃ R₄ : Mem 64 → Prop}
    [MemSplit (affAny out) H R₁] [MemSplit (feAny pscalar) R₁ R₂]
    [MemSplit (affAny ppt) R₂ R₃] [MemSplit (wsMem 22 ws) R₃ R₄]
    {k : Tup Val [i64] → Expr Val (ContG LeakTrace) rs} (hm : H m)
    (hk : ∀ rc m', H m' → wpGen ObsSem.ct p384BsslCtEnv Q X (k (rc, ())) m'
      (tr ++
        (.call "p384_scalarmult_checked" :: p384ScalarmultCheckedBodyLeak out pscalar ppt ws))) :
    wpGen ObsSem.ct p384BsslCtEnv Q X
      (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "p384_scalarmult_checked"
        (.var out, .var pscalar, .var ppt, .var ws, ()) k) m tr := by
  have hm1 : (affAny out ⋆ feAny pscalar ⋆ affAny ppt ⋆ wsMem 22 ws ⋆ R₄) m := split4_fwd hm
  exact ct_ret1_call (l := p384ScalarmultCheckedBodyLeak out pscalar ppt ws)
    (P := fun _ m' => (affAny out ⋆ feAny pscalar ⋆ affAny ppt ⋆ wsMem 22 ws ⋆ R₄) m')
    ⟨R₄, hm1, fun _ _ h =>
      ⟨h, by dsimp only [vals, Arg.val]; rw [List.append_assoc, List.singleton_append]⟩⟩
    fun rc m' hm' => hk rc m' (split4_bwd_of hm hm')

private theorem ct_callMemzeroImm {buf : BitVec 64} {n : Nat} {H R : Mem 64 → Prop}
    [MemSplit (region buf n) H R] {k : Expr Val (ContG LeakTrace) rs}
    (hlt : n < 2 ^ 64) (hm : H m)
    (hk : ∀ m', H m' → wpGen ObsSem.ct p384BsslCtEnv Q X k m'
      (tr ++ (.call "p384_memzero" :: p384MemzeroBodyLeak buf n))) :
    wpGen ObsSem.ct p384BsslCtEnv Q X
      (.call (as := [i64, i64]) (bs := []) "p384_memzero"
        (.var buf, .imm (BitVec.ofNat 64 n), ()) fun _ => k) m tr := by
  have hm1 : (region buf n ⋆ R) m := split1_fwd hm
  exact ct_void_call (l := p384MemzeroBodyLeak buf n) (P := fun m' => (region buf n ⋆ R) m')
    ⟨n, R, hlt, rfl, hm1, fun _ h =>
      ⟨h, by dsimp only [vals, Arg.val]; rw [List.append_assoc, List.singleton_append]⟩⟩
    fun m' hm' => hk m' (split1_bwd_of hm hm')

end BsslCtCalls

/-! ## 4. DOIT Constant-Time Proofs for All 10 New Hardened Functions -/

private theorem p384PointOnCurve_ct_poly (Γ : WpEnvG LeakTrace)
    (hMul : ∀ args m tr Q X, feBinCtSpec args m tr Q X →
      Γ.call "p384_mul" [i64, i64, i64] [] args m tr Q X)
    (hSqr : ∀ args m tr Q X, feSqrCtSpec args m tr Q X →
      Γ.call "p384_sqr" [i64, i64] [] args m tr Q X)
    (hAdd : ∀ args m tr Q X, feBinCtSpec args m tr Q X →
      Γ.call "p384_add" [i64, i64, i64] [] args m tr Q X)
    (hSub : ∀ args m tr Q X, feBinCtSpec args m tr Q X →
      Γ.call "p384_sub" [i64, i64, i64] [] args m tr Q X) :
    ∀ args m tr Q X, p384PointOnCurveCtSpec args m tr Q X →
      p384PointOnCurveBody.wpGen ObsSem.ct Γ args m tr Q X := by
  rintro ⟨ppt, ws, ⟨⟩⟩ m tr Q X ⟨R, hm, hk⟩
  rw [affAny_eq ppt, wsMem_6_eq ws] at hm
  dsimp only [Func.wpGen, p384PointOnCurveBody]
  t_ct_unfold
  refine ct_storeConst6K hm fun _ hm => ct_callBinDisj hMul hm fun _ hm =>
    ct_callBinDisj hMul hm fun _ hm => ct_callSqrDisj hSqr hm fun _ hm =>
    ct_storeConst6K hm fun _ hm => ct_callBinSameIn hAdd hm fun _ hm =>
    ct_callBinAliasA hAdd hm fun _ hm => ct_callSqrDisj hSqr hm fun _ hm =>
    ct_callBinAliasA hSub hm fun _ hm => ct_callBinAliasA hMul hm fun _ hm =>
    ct_storeConst6K hm fun _ hm => ct_callBinAliasA hAdd hm fun _ hm =>
    ct_callBinAliasA hSub hm fun m' hm => ct_isZero6K hm fun rc => ?_
  dsimp only [wpGen, vals, Arg.val]
  refine Eq.ndrec (motive := fun t => Q (rc, ()) m' t)
    (hk rc m' (by rw [affAny_eq ppt, wsMem_6_eq ws]; exact hm)) ?_
  dsimp only [p384PointOnCurveBodyLeak]; simp only [List.append_assoc]

private theorem p384PointOnCurve_ct_ok :
    ∀ args m tr Q X, p384PointOnCurveCtSpec args m tr Q X →
      p384PointOnCurveBody.wpGen ObsSem.ct p384BsslCtEnv args m tr Q X :=
  p384PointOnCurve_ct_poly p384BsslCtEnv bssl_hMul bssl_hSqr bssl_hAdd bssl_hSub

private def field4FnEnv : Env
  | "p384_mul", [.bits 64, .bits 64, .bits 64], [] => p384MulSpec
  | "p384_sqr", [.bits 64, .bits 64], [] => p384SqrSpec
  | "p384_add", [.bits 64, .bits 64, .bits 64], [] => p384AddEccSpec
  | "p384_sub", [.bits 64, .bits 64, .bits 64], [] => p384SubSpec
  | _, _, _ => fun _ _ _ _ => False

private def field4CtEnv : WpEnvG LeakTrace where
  call
    | "p384_mul", [.bits 64, .bits 64, .bits 64], [] => feBinCtSpec
    | "p384_sqr", [.bits 64, .bits 64], [] => feSqrCtSpec
    | "p384_add", [.bits 64, .bits 64, .bits 64], [] => feBinCtSpec
    | "p384_sub", [.bits 64, .bits 64, .bits 64], [] => feBinCtSpec
    | _, _, _ => fun _ _ _ _ _ => False

private theorem field4_prod_to_bssl :
    ∀ f as bs a m' tr' (P : PostG (Unit × LeakTrace) bs) (E : XPostG (Unit × LeakTrace)),
      ((WpEnvG.ofEnv field4FnEnv).Prod field4CtEnv).call f as bs a m' ((), tr') P E →
      p384BsslCtEnv.call f as bs a m' tr' (fun r m'' tr'' => P r m'' ((), tr''))
        (fun g cs xs m'' tr'' => E g cs xs m'' ((), tr'')) := by
  intro f as bs a m' tr' P E ⟨P1, P2, E1, E2, h1, h2, hP, hE⟩
  dsimp only [WpEnvG.ofEnv, Spec.toG] at h1
  unfold field4FnEnv at h1
  split at h1
  · exact Or.inr <| Or.inr ⟨P1.toPlain, P2, E1.toPlain, E2, h1, h2,
      fun r m'' tr'' x y => hP r m'' () tr'' x y,
      fun g cs xs m'' tr'' x y => hE g cs xs m'' () tr'' x y⟩
  · exact Or.inr <| Or.inr ⟨P1.toPlain, P2, E1.toPlain, E2, h1, h2,
      fun r m'' tr'' x y => hP r m'' () tr'' x y,
      fun g cs xs m'' tr'' x y => hE g cs xs m'' () tr'' x y⟩
  · exact Or.inr <| Or.inr ⟨P1.toPlain, P2, E1.toPlain, E2, h1, h2,
      fun r m'' tr'' x y => hP r m'' () tr'' x y,
      fun g cs xs m'' tr'' x y => hE g cs xs m'' () tr'' x y⟩
  · exact Or.inr <| Or.inr ⟨P1.toPlain, P2, E1.toPlain, E2, h1, h2,
      fun r m'' tr'' x y => hP r m'' () tr'' x y,
      fun g cs xs m'' tr'' x y => hE g cs xs m'' () tr'' x y⟩
  · exact False.elim h1

private theorem p384Sqr_fnCt_ok :
    ∀ args m tr Q X, specFnCt p384SqrSpec feSqrCtSpec args m tr Q X →
      p384Sqr.wpGen ObsSem.ct p384BsslCtEnv args m tr Q X := by
  rintro args m tr Q X ⟨P₁, P₂, E₁, E₂, hf, hc, hQ, hX⟩
  have hwp := p384_sqr_correct field4FnEnv (fun _ _ _ _ h => h) args m P₁ E₁ hf
  have hct := p384Sqr_ct_ok field4CtEnv (fun _ _ _ _ _ h => h) args m tr P₂ E₂ hc
  have hconj := Func.wp_and_ct_conj p384Sqr_wf hwp hct
  have hproj := func_wpGen_plain_prod_proj ObsSem.ct_mono field4_prod_to_bssl p384Sqr_wf hconj
  exact Func.wpGen_conseq ObsSem.ct_mono (fun _ _ _ _ _ _ _ _ h => h) p384Sqr_wf
    (fun r m' tr' ⟨x, y⟩ => hQ r m' tr' x y) (fun g cs xs m' tr' ⟨x, y⟩ => hX g cs xs m' tr' x y)
    hproj

private theorem p384PointOnCurve_fnCt_ok :
    ∀ args m tr Q X, specFnCt p384PointOnCurveSpec p384PointOnCurveCtSpec args m tr Q X →
      p384PointOnCurveBody.wpGen ObsSem.ct p384BsslCtEnv args m tr Q X := by
  rintro args m tr Q X ⟨P₁, P₂, E₁, E₂, hf, hc, hQ, hX⟩
  have hwp := p384PointOnCurve_correct field4FnEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
    (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) args m P₁ E₁ hf
  have hct := p384PointOnCurve_ct_poly field4CtEnv (fun _ _ _ _ _ h => h) (fun _ _ _ _ _ h => h)
    (fun _ _ _ _ _ h => h) (fun _ _ _ _ _ h => h) args m tr P₂ E₂ hc
  have hconj := Func.wp_and_ct_conj p384PointOnCurveFn_wf hwp hct
  have hproj := func_wpGen_plain_prod_proj ObsSem.ct_mono field4_prod_to_bssl
    p384PointOnCurveFn_wf hconj
  exact Func.wpGen_conseq ObsSem.ct_mono (fun _ _ _ _ _ _ _ _ h => h) p384PointOnCurveFn_wf
    (fun r m' tr' ⟨x, y⟩ => hQ r m' tr' x y) (fun g cs xs m' tr' ⟨x, y⟩ => hX g cs xs m' tr' x y)
    hproj

public theorem p384PointOnCurve_isCT :
    Func.IsCT (Pub := P384PointOnCurvePub) (Sec := P384PointOnCurveSec)
      p384BsslCtEnv p384PointOnCurveBody
      (fun pub _ => (pub.ppt, pub.ws, ())) (fun _ sec => sec.m)
      (fun pub sec => (affAny pub.ppt ⋆ wsMem 6 pub.ws ⋆ sec.R) sec.m)
      (fun pub => p384PointOnCurveBodyLeak pub.ppt pub.ws) := by
  rintro ⟨ppt, ws⟩ ⟨R, m⟩ tr₀ hm
  exact p384PointOnCurve_ct_ok _ m tr₀ _ _ ⟨R, hm, fun _ _ _ => rfl⟩

private theorem p384ScalarValid_ct_ok (Γ : WpEnvG LeakTrace) :
    ∀ args m tr Q X, p384ScalarValidCtSpec args m tr Q X →
      p384ScalarValidBody.wpGen ObsSem.ct Γ args m tr Q X := by
  rintro ⟨pscalar, ⟨⟩⟩ m tr Q X ⟨R, hm, hk⟩
  dsimp only [Func.wpGen, p384ScalarValidBody, ltLimbs6K]
  refine ct_load6K hm fun _ _ _ _ _ _ => ?_; t_ct_unfold; exact hk _

public theorem p384ScalarValid_isCT :
    Func.IsCT (Pub := P384ScalarValidPub) (Sec := P384ScalarValidSec)
      p384BsslCtEnv p384ScalarValidBody
      (fun pub _ => (pub.pscalar, ())) (fun _ sec => sec.m)
      (fun pub sec => sec.ds.length = 6 ∧ (array64 pub.pscalar sec.ds ⋆ sec.R) sec.m)
      (fun pub => p384ScalarValidBodyLeak pub.pscalar) := by
  rintro ⟨pscalar⟩ ⟨ds, R, m⟩ tr₀ ⟨hds, hm⟩
  exact p384ScalarValid_ct_ok p384BsslCtEnv _ m tr₀ _ _ ⟨R, feAny_intro hds hm, fun _ => rfl⟩

private theorem p384Be48Swap_ct_ok (Γ : WpEnvG LeakTrace) :
    ∀ args m tr Q X, p384Be48SwapCtSpec args m tr Q X →
      p384Be48SwapBody.wpGen ObsSem.ct Γ args m tr Q X := by
  rintro ⟨dst, src, ⟨⟩⟩ m tr Q X hspec
  refine feUn6Layouts_ct
    (G := fun d s => p384Be48SwapBody.wpGen ObsSem.ct Γ (d, s, ()) m tr Q X)
    (fun d s as out0 _ _ has hout hma hmo hk => ?_) hspec
  obtain ⟨w0, w1, w2, w3, w4, w5, rfl⟩ := list6_bv_eq has
  dsimp only [Func.wpGen, p384Be48SwapBody]
  refine load6K_ct hma ?_
  t_ct_unfold
  refine store6K_ct hout hmo fun m' hm' => ?_
  have hk' := hk _ m' rfl hm'
  dsimp only [wpGen, p384Be48SwapBodyLeak, eccUnLeak] at hk' ⊢
  simpa only [List.append_assoc] using hk'

public theorem p384Be48Swap_isCT :
    Func.IsCT (Pub := P384Be48SwapPub) (Sec := P384Be48SwapSec)
      p384BsslCtEnv p384Be48SwapBody
      (fun pub _ => (pub.dst, pub.src, ())) (fun _ sec => sec.m)
      p384Be48SwapValid (fun pub => p384Be48SwapBodyLeak pub.dst pub.src) := by
  rintro ⟨dst, src⟩ ⟨R, m⟩ tr₀ (hm | ⟨heq, hm⟩)
  · exact p384Be48Swap_ct_ok p384BsslCtEnv _ m tr₀ _ _ (Or.inl ⟨R, hm, fun _ _ => rfl⟩)
  · dsimp only at heq hm
    exact p384Be48Swap_ct_ok p384BsslCtEnv _ m tr₀ _ _ (Or.inr ⟨heq, R, hm, fun _ _ => rfl⟩)

private theorem p384Memzero_ct_ok (Γ : WpEnvG LeakTrace) :
    ∀ args m tr Q X, p384MemzeroCtSpec args m tr Q X →
      p384MemzeroBody.wpGen ObsSem.ct Γ args m tr Q X := by
  rintro ⟨buf, len, ⟨⟩⟩ m tr Q X ⟨n, R, hlt, rfl, hm, hk⟩
  dsimp only [Func.wpGen, p384MemzeroBody]
  t_ct_unfold; rw [evalBits_eq_beq]
  have hbeq : (BitVec.ofNat 64 n == 0#64) = (n == 0) := by
    apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]
    refine ⟨fun h => ?_, fun h => by subst h; rfl⟩
    have ht := congrArg BitVec.toNat h
    simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] using ht
  rw [hbeq]
  refine ⟨fun h0 => ?_, fun hne => ?_⟩
  · have hn0 : n = 0 := beq_iff_eq.mp h0
    subst hn0; rw [h0]; simpa [p384MemzeroBodyLeak] using hk m hm
  · have hn0 : n ≠ 0 := by intro h; subst h; cases hne
    have hbvNe : BitVec.ofNat 64 n ≠ 0#64 := fun h => by
      have ht := congrArg BitVec.toNat h
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at ht; exact hn0 ht
    rw [hne]
    have htoNat : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    refine CtKit.wpGen_ct_doWhile_u64 (Inv := fun m' => (region buf n ⋆ R) m')
      (len := BitVec.ofNat 64 n) (ts := []) (stAt := fun _ => ())
      (body := fun i => [.store i8 (buf + BitVec.ofNat 64 i)]) hbvNe hm
      (fun _ mEnd hmEnd => by
        rw [Blocks.get]; t_ct_unfold
        have htr : (tr ++ [.branch false]) ++
            CtKit.doWhileLeak 0 (BitVec.ofNat 64 n).toNat
              (fun i => [.store i8 (buf + BitVec.ofNat 64 i)]) =
            tr ++ p384MemzeroBodyLeak buf n := by
          rw [htoNat]; simp [p384MemzeroBodyLeak, hn0, List.append_assoc]
        rw [htr]; exact hk mEnd hmEnd)
      (fun _ _ hL => by t_ct_unfold; exact hL)
      (fun B L i mL trL hi hmL hcont => by
        rw [Blocks.get]; t_ct_unfold; rw [htoNat] at hi
        obtain ⟨hok, hm'⟩ := CtKit.store_region_bits (b := 1) (base := buf) (len := n) (off := i)
          (0#8 : BitVec 8) (by decide) hi (Nat.le_of_lt hlt) hmL
        refine ⟨hok, ?_⟩
        exact hcont _ _ hm' rfl)

private theorem p384ScalarmultChecked_ct_ok :
    ∀ args m tr Q X, p384ScalarmultCheckedCtSpec args m tr Q X →
      p384ScalarmultCheckedBody.wpGen ObsSem.ct p384BsslCtEnv args m tr Q X := by
  rintro ⟨out, pscalar, ppt, ws, ⟨⟩⟩ m tr₀ Q X ⟨R, hm, hk⟩
  rw [wsMem_22_eq, wsMem_12_eq, wsMem_6_eq, affAny_eq ppt,
    jacAny_eq (ws + 576#64), jacAny_eq (ws + 720#64)] at hm
  dsimp only [Func.wpGen, p384ScalarmultCheckedBody]
  refine ct_load6K hm fun k0 k1 k2 k3 k4 k5 => ?_
  t_ct_unfold
  refine ct_storeConst6K hm fun _ hm => ct_callBinDisj bssl_hMul hm fun _ hm => ?_
  t_ct_unfold
  refine ct_callBinDisj bssl_hMul hm fun _ hm => ct_isZero12K hm fun _ =>
    ct_storeConst6K hm fun _ hm => ct_storeConst6K hm fun _ hm => ?_
  t_ct_unfold
  refine ct_callSelDisj bssl_hSel hm fun _ hm => ct_storeConst6K hm fun _ hm => ?_
  t_ct_unfold
  refine ct_storeConst6K hm fun _ hm => ?_
  t_ct_unfold
  refine ct_storeConst6K hm fun mInit hmInit => ?_
  let FrameCt : Mem 64 → Prop :=
    feAny (ws + 1008#64) ⋆ feAny pscalar ⋆ affAny out ⋆ affAny ppt ⋆ R
  let trPre := tr₀ ++ eccLoad6Leak pscalar ++ eccStore6Leak (ws + 1008#64) ++
    eccCall3Leak "p384_mul" (ws + 576#64) ppt (ws + 1008#64) ++
    eccCall3Leak "p384_mul" (ws + 576#64 + 48#64) (ppt + 48#64) (ws + 1008#64) ++
    eccLoad6Leak ppt ++ eccLoad6Leak (ppt + 48#64) ++ eccStore6Leak (ws + 1008#64) ++
    eccStore6Leak ws ++ eccCallSelLeak (ws + 576#64 + 96#64) (ws + 1008#64) ws ++
    eccStore6Leak (ws + 720#64) ++ eccStore6Leak (ws + 720#64 + 48#64) ++
    eccStore6Leak (ws + 720#64 + 96#64)
  obtain ⟨loopL384, hLoop384⟩ : ∃ l : LeakTrace, l = scalarmultLoopLeak ws 384 := ⟨_, rfl⟩
  refine CtKit.wpGen_ct_loop_break_group
    (fun _ m' tr' =>
      (jacAny (ws + 720#64) ⋆ jacAny (ws + 576#64) ⋆ jacAny (ws + 864#64) ⋆
        wsMem 12 ws ⋆ FrameCt) m' ∧ tr' = trPre ++ loopL384)
    (fun r (rem, ()) m' tr' =>
      r = rem.toNat ∧ 1 ≤ rem.toNat ∧ rem.toNat ≤ 384 ∧
      (jacAny (ws + 720#64) ⋆ jacAny (ws + 576#64) ⋆ jacAny (ws + 864#64) ⋆
        wsMem 12 ws ⋆ FrameCt) m' ∧
      tr' ++ scalarmultLoopLeak ws rem.toNat = trPre ++ loopL384)
    ?_ ?_ ?_
  · rintro _ ⟨⟩ mEpi _ ⟨hm, rfl⟩
    rw [Blocks.get]
    rw [wsMem_12_split6, jacAny_eq (ws + 720#64), jacAny_eq (ws + 864#64)] at hm
    dsimp only [FrameCt] at hm; rw [affAny_eq out] at hm
    refine ct_isZero6K hm fun _ => ?_
    t_ct_unfold
    refine ct_callFeInvDisj hm fun _ hm => ?_
    t_ct_unfold
    refine ct_callSqrDisj bssl_hSqr hm fun _ hm => ct_callBinDisj bssl_hMul hm fun _ hm =>
      ct_callBinAliasB bssl_hMul hm fun _ hm => ct_callBinAliasB bssl_hMul hm fun _ hm =>
      ct_storeConst6K hm fun _ hm => ?_
    rw [wsMem_6_eq ws] at hm
    refine ct_callBinDisj bssl_hMul hm fun _ hm => ?_
    t_ct_unfold
    refine ct_callBinDisj bssl_hMul hm fun _ hm => ?_
    t_ct_unfold
    refine ct_storeConst6K hm fun _ hm => ct_callSelDisj bssl_hSel hm fun _ hm => ?_
    t_ct_unfold
    refine ct_callSelDisj bssl_hSel hm fun mEnd hmEnd => ?_
    dsimp only [wpGen, vals, Arg.val]
    have hmPost : (affAny out ⋆ feAny pscalar ⋆ affAny ppt ⋆ wsMem 22 ws ⋆ R) mEnd := by
      rw [wsMem_22_eq, wsMem_12_split6, wsMem_6_eq, affAny_eq out,
        jacAny_eq (ws + 720#64), jacAny_eq (ws + 864#64)]
      exact fperm% hmEnd
    refine Eq.ndrec (motive := fun t => Q (_, ()) mEnd t) (hk _ mEnd hmPost) ?_
    dsimp only [p384ScalarmultCheckedBodyLeak, trPre]
    rw [← hLoop384]
    generalize feInvCallLeak (ws + 864#64) (ws + 720#64 + 96#64) ws = invL
    simp only [List.append_assoc]
  · rintro B L _ ⟨rem, ⟨⟩⟩ mCur trCur hB hL ⟨rfl, hrem1, hrem384, hmCur, htr⟩
    rw [Blocks.get, CtKit.wpGen_ct_let]
    dsimp only [Op.wp, OpCode.wp, vals, Arg.val, lift2]
    refine ⟨rfl, ?_⟩
    refine ct_extractBit6K k0 k1 k2 k3 k4 k5 (rem - 1#64) fun _ => ?_
    rw [wsMem_12_split6] at hmCur
    refine ct_callPointDoubleAlias hmCur fun m1 hm1 => ?_
    rw [← wsMem_12_split6] at hm1
    refine ct_callPointAddDisj hm1 fun m2 hm2 =>
      ct_pointSelectK_aliasA bssl_hSel hm2 fun m3 hm3 => ?_
    t_ct_unfold; rw [evalBits_ne_bne]
    refine ⟨fun hne => ?_, fun hze => ?_⟩
    · have ⟨hpos, hge2⟩ := bv_sub1_pos hrem1 (bne_iff_ne.mp hne)
      have hcnt1 := bv_sub1_toNat hrem1
      have hstep : scalarmultLoopLeak ws rem.toNat =
          pointDoubleCallLeak (ws + 720#64) (ws + 720#64) ws ++
          pointAddCallLeak (ws + 864#64) (ws + 720#64) (ws + 576#64) ws ++
          eccPointSelLeak (ws + 720#64) (ws + 720#64) (ws + 864#64) ++ [.branch true] ++
          scalarmultLoopLeak ws (rem.toNat - 1) := by
        obtain ⟨k, hkEq⟩ : ∃ k, rem.toNat = k + 2 := ⟨rem.toNat - 2, (Nat.sub_add_cancel hge2).symm⟩
        rw [hkEq]; rfl
      rw [hne]
      have htrNext :
          (trCur ++ pointDoubleCallLeak (ws + 720#64) (ws + 720#64) ws ++
            pointAddCallLeak (ws + 864#64) (ws + 720#64) (ws + 576#64) ws ++
            eccPointSelLeak (ws + 720#64) (ws + 720#64) (ws + 864#64) ++ [.branch true]) ++
          scalarmultLoopLeak ws (rem - 1#64).toNat = trPre ++ loopL384 := by
        rw [hcnt1, ← htr, hstep]; simp only [List.append_assoc]
      exact hL (rem - 1#64).toNat (rem - 1#64, ()) m3 _
        (hcnt1 ▸ Nat.sub_lt hrem1 (by decide))
        ⟨rfl, hpos, hcnt1 ▸ Nat.le_trans (Nat.sub_le _ _) hrem384, hm3, htrNext⟩
    · have hcnt1 := bv_sub1_eq_one hrem1 (bne_eq_false_iff_eq.mp hze)
      have hstep : scalarmultLoopLeak ws rem.toNat =
          pointDoubleCallLeak (ws + 720#64) (ws + 720#64) ws ++
          pointAddCallLeak (ws + 864#64) (ws + 720#64) (ws + 576#64) ws ++
          eccPointSelLeak (ws + 720#64) (ws + 720#64) (ws + 864#64) ++ [.branch false] := by
        rw [hcnt1]; rfl
      rw [hze]
      have htrDone :
          trCur ++ pointDoubleCallLeak (ws + 720#64) (ws + 720#64) ws ++
            pointAddCallLeak (ws + 864#64) (ws + 720#64) (ws + 576#64) ws ++
            eccPointSelLeak (ws + 720#64) (ws + 720#64) (ws + 864#64) ++ [.branch false] =
          trPre ++ loopL384 := by
        rw [← htr, hstep]; simp only [List.append_assoc]
      exact hB () m3 _ ⟨hm3, htrDone⟩
  · intro _ L _ hL; t_ct_unfold
    refine hL 384 (384#64, ()) mInit _ ⟨rfl, by decide, by decide, ?_, ?_⟩
    · dsimp only [FrameCt]
      rw [wsMem_12_eq, wsMem_6_eq, affAny_eq ppt,
        jacAny_eq (ws + 576#64), jacAny_eq (ws + 720#64)]
      exact fperm% hmInit
    · rw [hLoop384]
      congr 1

public theorem p384ScalarmultChecked_isCT :
    Func.IsCT (Pub := P384ScalarmultPub) (Sec := P384ScalarmultSec)
      p384BsslCtEnv p384ScalarmultCheckedBody
      (fun pub _ => (pub.out, pub.pscalar, pub.ppt, pub.ws, ()))
      (fun _ sec => sec.m)
      (fun pub sec =>
        sec.ks.length = 6 ∧
        (affAny pub.out ⋆ array64 pub.pscalar sec.ks ⋆ affAny pub.ppt ⋆
          wsMem 22 pub.ws ⋆ sec.R) sec.m)
      (fun pub => p384ScalarmultCheckedBodyLeak pub.out pub.pscalar pub.ppt pub.ws) := by
  rintro ⟨out, pscalar, ppt, ws⟩ ⟨ks, R, m⟩ tr₀ ⟨hks, hm⟩
  have hm1 : (affAny out ⋆ feAny pscalar ⋆ affAny ppt ⋆ wsMem 22 ws ⋆ R) m :=
    fperm% (feAny_intro hks (split1_fwd (A := array64 pscalar ks) hm))
  exact p384ScalarmultChecked_ct_ok _ m tr₀ _ _ ⟨R, hm1, fun _ _ _ => rfl⟩

private theorem p384ScalarmultBytesChecked_ct_ok :
    ∀ args m tr Q X, p384ScalarmultBytesCheckedCtSpec args m tr Q X →
      p384ScalarmultBytesCheckedBody.wpGen ObsSem.ct p384BsslCtEnv args m tr Q X := by
  rintro ⟨pscalar, slen, ppt, plen, pout, olen, ⟨⟩⟩ m tr Q X ⟨rfl, rfl, rfl, x, y, R, honC, hm, hk⟩
  dsimp only [Func.wpGen, p384ScalarmultBytesCheckedBody]
  t_ct_unfold; ct_branch_true
  rw [affMem_eq ppt] at hm
  refine ct_load6K_feMem (v := x) hm fun x0 x1 x2 x3 x4 x5 hvx hltx =>
    ct_ltP384K_true (hvx.symm ▸ hltx) ?_
  t_ct_unfold
  refine ct_load6K_feMem (v := y) hm fun y0 y1 y2 y3 y4 y5 hvy hlty =>
    ct_ltP384K_true (hvy.symm ▸ hlty) ?_
  t_ct_unfold; ct_branch_true
  rw [← affMem_eq ppt, bssl_wsMem_24_split22_ct, bssl_wsMem_22_split6_ct (pout + 96#64)] at hm
  refine ct_callPointOnCurve_true honC hm fun m1 hm1 => ?_
  t_ct_unfold; ct_branch_true
  rw [← bssl_wsMem_22_split6_ct (pout + 96#64)] at hm1
  have hm1A : (affAny ppt ⋆ feAny pscalar ⋆ affAny pout ⋆ wsMem 22 (pout + 96#64) ⋆ R) m1 :=
    fperm% (sep_mono_left (P' := affAny ppt) (fun _ => bssl_affMem_to_affAny)
      (split1_fwd (A := affMem ppt x y) hm1))
  refine ct_callScalarValid hm1A fun _ => ct_callScalarmultChecked hm1A fun _ m2 hm2 => ?_
  t_ct_unfold
  rw [wsMem, affAny_eq pout] at hm2
  refine ct_storeConst6K hm2 fun _ hm => ct_callSelAliasB bssl_hSel hm fun _ hm => ?_
  t_ct_unfold
  refine ct_callSelAliasB bssl_hSel hm fun m3 hm3 => ?_
  rw [← affAny_eq pout, ← wsMem] at hm3
  have hm3Ws : (region (pout + 96#64) 1056 ⋆ affAny pout ⋆ feAny pscalar ⋆ affAny ppt ⋆ R) m3 :=
    fperm% (sep_mono_left (P' := region (pout + 96#64) 1056)
      (fun _ h => bssl_wsMem_to_region (n := 22) (by decide) h)
      (split1_fwd (A := wsMem 22 (pout + 96#64)) hm3))
  refine ct_callMemzeroImm (n := 1056) (by decide) hm3Ws fun m4 hm4 => ?_
  dsimp only [wpGen, vals, Arg.val]
  have hm4Post : (feAny pscalar ⋆ affAny ppt ⋆ region pout 1152 ⋆ R) m4 := by
    have h96 : (region pout 96 ⋆ region (pout + 96#64) 1056 ⋆
        feAny pscalar ⋆ affAny ppt ⋆ R) m4 := by
      have h2 : (wsMem 2 pout ⋆
          (region (pout + 96#64) 1056 ⋆ feAny pscalar ⋆ affAny ppt ⋆ R)) m4 := by
        simp only [wsMem, sep_emp, ← affAny_eq]; exact fperm% hm4
      exact fperm% (sep_mono_left (P' := region pout 96)
        (fun _ h => bssl_wsMem_to_region (n := 2) (by decide) h) h2)
    have h1152 : ((region pout 96 ⋆ region (pout + BitVec.ofNat 64 96) 1056) ⋆
        (feAny pscalar ⋆ affAny ppt ⋆ R)) m4 := fperm% h96
    rw [region_merge_eq (n := 1152) rfl (by decide)] at h1152; exact fperm% h1152
  refine Eq.ndrec (motive := fun t => Q (_, ()) m4 t) (hk _ m4 hm4Post) ?_
  dsimp only [p384ScalarmultBytesCheckedBodyLeak]
  generalize p384ScalarmultCheckedBodyLeak pout pscalar ppt (pout + 96#64) = smL
  generalize p384MemzeroBodyLeak (pout + 96#64) 1056 = mzL
  simp only [List.append_assoc, List.cons_append, List.nil_append]

public theorem p384ScalarmultBytesChecked_isCT :
    Func.IsCT (Pub := P384BytesCheckedPub) (Sec := P384BytesCheckedSec)
      p384BsslCtEnv p384ScalarmultBytesCheckedBody
      (fun pub _ => (pub.pscalar, 48#64, pub.ppt, 96#64, pub.pout, 1152#64, ()))
      (fun _ sec => sec.m) p384BytesCheckedValid
      (fun pub => p384ScalarmultBytesCheckedBodyLeak pub.pscalar pub.ppt pub.pout) := by
  rintro ⟨pscalar, ppt, pout, ptBs⟩ ⟨sBs, out0, R, m⟩ tr₀ ⟨hs48, hp96, ho1152, honC, hm⟩
  dsimp only at hs48 hp96 ho1152 honC hm
  have ⟨hxLt, hyLt, _⟩ := (p384OnCurveB_iff_onCurve _ _).mp honC
  have hm0 : (Eq (sBs.At pscalar) ⋆ (Eq (ptBs.At ppt) ⋆ Eq (out0.At pout) ⋆ R)) m := fperm% hm
  have h1 : (feAny pscalar ⋆ (Eq (ptBs.At ppt) ⋆ Eq (out0.At pout) ⋆ R)) m :=
    sep_mono_left (P' := feAny pscalar) (fun _ => eq_At_to_feAny hs48) hm0
  have h1' : (Eq (out0.At pout) ⋆ (feAny pscalar ⋆ Eq (ptBs.At ppt) ⋆ R)) m := fperm% h1
  have h2 : (wsMem 24 pout ⋆ (feAny pscalar ⋆ Eq (ptBs.At ppt) ⋆ R)) m :=
    sep_mono_left (P' := wsMem 24 pout)
      (fun _ => eq_At_to_wsMem 24 pout out0 ho1152 (by decide)) h1'
  have hptSplit := eq_At_96_split (p := ppt) hp96
  have hxVal := limbsVal_decodeLimbs64_48 (bs := ptBs.take 48)
    (List.length_take_of_le (hp96.symm ▸ by decide))
  have hyVal := limbsVal_decodeLimbs64_48 (bs := ptBs.drop 48) (by rw [List.length_drop, hp96])
  rw [hptSplit] at h2
  have h3 : (feAny pscalar ⋆ affMem ppt (littleEndian (ptBs.take 48))
      (littleEndian (ptBs.drop 48)) ⋆ wsMem 24 pout ⋆ R) m :=
    fperm% (sep_mono_left
      (P' := affMem ppt (littleEndian (ptBs.take 48)) (littleEndian (ptBs.drop 48)))
      (fun _ => Std.ExtHashMap.sep_mono
        (P' := feMem ppt (littleEndian (ptBs.take 48)))
        (Q' := feMem (ppt + 48#64) (littleEndian (ptBs.drop 48)))
        (fun _ hx => ⟨_, decodeLimbs64_length 6 _, hxVal, hxLt, hx⟩)
        (fun _ hy => ⟨_, decodeLimbs64_length 6 _, hyVal, hyLt, hy⟩))
      (fperm% h2 : ((array64 ppt _ ⋆ array64 (ppt + 48#64) _) ⋆
        (wsMem 24 pout ⋆ feAny pscalar ⋆ R)) m))
  exact p384ScalarmultBytesChecked_ct_ok _ m tr₀ _ _
    ⟨rfl, rfl, rfl, _, _, R, honC, h3, fun _ _ _ => rfl⟩

private theorem bssl_sec1_unpack_some {peerBs : List UInt8}
    (h : (sec1DecodeUncompressed peerBs).isSome = true) :
    peerBs.length = 97 ∧ peerBs[0]? = some 0x04 ∧
    p384OnCurveB (bigEndian48 ((peerBs.drop 1).take 48)) (bigEndian48 (peerBs.drop 49)) = true := by
  unfold sec1DecodeUncompressed at h
  by_cases h1 : (peerBs.length == 97 && peerBs[0]? == some 0x04) = true
  · simp only [h1, ↓reduceIte] at h
    have ⟨h97, h04⟩ := Bool.and_eq_true _ _ |>.mp h1
    refine ⟨beq_iff_eq.mp h97, beq_iff_eq.mp h04, ?_⟩
    by_cases hc : p384OnCurveB (bigEndian48 ((peerBs.drop 1).take 48))
        (bigEndian48 (peerBs.drop 49)) = true
    · exact hc
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h; cases h
  · simp [h1] at h

private theorem p384EcdhSec1Ws_ct_ok :
    ∀ args m tr Q X, p384EcdhSec1WsCtSpec args m tr Q X →
      p384EcdhSec1WsBody.wpGen ObsSem.ct p384BsslCtEnv args m tr Q X := by
  rintro ⟨pout, pscalar, ppeer, ws, ⟨⟩⟩ m tr Q X ⟨peerBs, R, hdec, hm, hk⟩
  obtain ⟨hp97, htagOpt, honC⟩ := bssl_sec1_unpack_some hdec
  have ⟨hxLt, hyLt, _⟩ := (p384OnCurveB_iff_onCurve _ _).mp honC
  have hpPos : 0 < peerBs.length := hp97.symm ▸ by decide
  have htag04 : peerBs[0]'hpPos = 0x04 := by
    rw [List.getElem?_eq_getElem hpPos] at htagOpt; exact Option.some.inj htagOpt
  dsimp only [Func.wpGen, p384EcdhSec1WsBody]
  t_ct_unfold
  have hloadTag : loadVal m i8 ppeer = some 4#8 := by
    have h := loadu8_At (i := 0) (base := ppeer) (bs := peerBs) hpPos (hp97.symm ▸ by decide)
      (split1_fwd (A := Eq (peerBs.At ppeer)) hm)
    simpa [htag04] using h
  refine ⟨4#8, hloadTag, ?_⟩
  ct_branch_true
  have h1104 : (ws + 1056#64) + 48#64 = ws + 1104#64 := by rw [BitVec.add_assoc]; rfl
  have h1248 : (ws + 1200#64) + 48#64 = ws + 1248#64 := by rw [BitVec.add_assoc]; rfl
  let pxBE := (peerBs.drop 1).take 48
  let pyBE := peerBs.drop 49
  have hpxLen : pxBE.length = 48 := by simp [pxBE, hp97]
  have hpyLen : pyBE.length = 48 := by simp [pyBE, hp97]
  have hPeerSplit : Eq (peerBs.At ppeer) =
      (Eq ([peerBs[0]'hpPos].At ppeer) ⋆ Eq (pxBE.At (ppeer + 1#64)) ⋆
        Eq (pyBE.At (ppeer + 49#64))) := by
    have hdecomp : peerBs = [peerBs[0]'hpPos] ++ (pxBE ++ pyBE) := by
      have ht1 : peerBs.take 1 = [peerBs[0]'hpPos] := by
        rcases peerBs with _ | ⟨b0, rest⟩
        · simp at hp97
        · rfl
      conv => lhs; rw [← List.take_append_drop 1 peerBs, ht1,
        ← List.take_append_drop 48 (peerBs.drop 1), List.drop_drop]
    conv => lhs; rw [hdecomp]
    rw [Mem.At_append_sep _ _ ppeer (by simp [hpxLen, hpyLen]), List.length_singleton,
      Mem.At_append_sep _ _ (ppeer + BitVec.ofNat 64 1) (by rw [hpxLen, hpyLen]; decide), hpxLen,
      BitVec.add_assoc, show (BitVec.ofNat 64 1 : BitVec 64) = 1#64 from rfl,
      show (1#64 : BitVec 64) + BitVec.ofNat 64 48 = 49#64 from rfl, sep_assoc]
  have hmWs : (wsMem 22 ws ⋆ feAny (ws + 1056#64) ⋆ feAny (ws + 1104#64) ⋆
      feAny (ws + 1152#64) ⋆ feAny (ws + 1200#64) ⋆ feAny (ws + 1248#64) ⋆
      feAny (ws + 1296#64) ⋆ feAny pout ⋆ feAny pscalar ⋆ Eq (peerBs.At ppeer) ⋆ R) m := by
    have h1 := sep_mono_left (P' := wsMem 28 ws)
      (fun _ => bssl_region_to_wsMem (n := 28) (by decide))
      (split1_fwd (A := region ws 1344) hm)
    rw [bssl_wsMem_28_eq_ct] at h1; exact fperm% h1
  rw [hPeerSplit] at hmWs
  refine ct_callBe48SwapFnCt hpxLen hmWs fun m1 hm1 =>
    ct_callBe48SwapFnCt hpyLen hm1 fun m2 hm2 => ?_
  have hm2Back : (feMem (ws + 1056#64) (bigEndian48 pxBE) ⋆
      feMem (ws + 1104#64) (bigEndian48 pyBE) ⋆ Eq (peerBs.At ppeer) ⋆
      wsMem 22 ws ⋆ feAny (ws + 1152#64) ⋆ feAny (ws + 1200#64) ⋆
      feAny (ws + 1248#64) ⋆ feAny (ws + 1296#64) ⋆ feAny pout ⋆ feAny pscalar ⋆ R) m2 := by
    have hP : ((Eq ([peerBs[0]'hpPos].At ppeer) ⋆ Eq (pxBE.At (ppeer + 1#64)) ⋆
        Eq (pyBE.At (ppeer + 49#64))) ⋆
        (Eq (pxBE.reverse.At (ws + 1056#64)) ⋆ Eq (pyBE.reverse.At (ws + 1104#64)) ⋆
          wsMem 22 ws ⋆ feAny (ws + 1152#64) ⋆ feAny (ws + 1200#64) ⋆ feAny (ws + 1248#64) ⋆
          feAny (ws + 1296#64) ⋆ feAny pout ⋆ feAny pscalar ⋆ R)) m2 := fperm% hm2
    rw [← hPeerSplit] at hP
    have h1 := sep_mono_left (P' := feMem (ws + 1056#64) (bigEndian48 pxBE)) (fun _ h => by
      rw [eq_At_to_array64_n 6 (by decide) (by simp [hpxLen] : pxBE.reverse.length = 48)] at h
      exact ⟨decodeLimbs64 6 pxBE.reverse, decodeLimbs64_length 6 _,
        limbsVal_decodeLimbs64_48 (by simp [hpxLen]), hxLt, h⟩)
      (split1_fwd (A := Eq (pxBE.reverse.At (ws + 1056#64))) hP)
    have h2 := sep_mono_left (P' := feMem (ws + 1104#64) (bigEndian48 pyBE)) (fun _ h => by
      rw [eq_At_to_array64_n 6 (by decide) (by simp [hpyLen] : pyBE.reverse.length = 48)] at h
      exact ⟨decodeLimbs64 6 pyBE.reverse, decodeLimbs64_length 6 _,
        limbsVal_decodeLimbs64_48 (by simp [hpyLen]), hyLt, h⟩)
      (split1_fwd (A := Eq (pyBE.reverse.At (ws + 1104#64))) h1)
    exact fperm% h2
  refine ct_load6K_feMem (v := bigEndian48 pxBE) hm2Back fun x0 x1 x2 x3 x4 x5 hvx hltx =>
    ct_ltP384K_true (hvx.symm ▸ hltx) <|
    ct_load6K_feMem (v := bigEndian48 pyBE) hm2Back fun y0 y1 y2 y3 y4 y5 hvy hlty =>
    ct_ltP384K_true (hvy.symm ▸ hlty) ?_
  t_ct_unfold; ct_branch_true
  have hmOnC : (affMem (ws + 1056#64) (bigEndian48 pxBE) (bigEndian48 pyBE) ⋆ wsMem 6 ws ⋆
      wsMem 16 (ws + 288#64) ⋆ feAny (ws + 1152#64) ⋆ feAny (ws + 1200#64) ⋆
      feAny (ws + 1248#64) ⋆ feAny (ws + 1296#64) ⋆ feAny pout ⋆ feAny pscalar ⋆
      Eq (peerBs.At ppeer) ⋆ R) m2 := by
    rw [affMem_eq, h1104]; rw [bssl_wsMem_22_split6_ct ws] at hm2Back; exact fperm% hm2Back
  refine ct_callPointOnCurve_true honC hmOnC fun m3 hm3 => ?_
  t_ct_unfold; ct_branch_true
  have hm3W : (affAny (ws + 1056#64) ⋆ wsMem 22 ws ⋆ feAny (ws + 1152#64) ⋆
      affAny (ws + 1200#64) ⋆ feAny (ws + 1296#64) ⋆ feAny pout ⋆ feAny pscalar ⋆
      Eq (peerBs.At ppeer) ⋆ R) m3 := by
    have hA := sep_mono_left (P' := affAny (ws + 1056#64)) (fun _ => bssl_affMem_to_affAny)
      (split1_fwd (A := affMem (ws + 1056#64) (bigEndian48 pxBE) (bigEndian48 pyBE)) hm3)
    rw [bssl_wsMem_22_split6_ct ws, affAny_eq (ws + 1200#64), h1248]; exact fperm% hA
  refine ct_callBe48SwapDisj hm3W fun m4 hm4 =>
    ct_callScalarValid hm4 fun _ =>
    ct_callScalarmultChecked hm4 fun _ m5 hm5 => ?_
  t_ct_unfold
  rw [affAny_eq (ws + 1200#64), h1248] at hm5
  refine ct_callBe48SwapDisj hm5 fun m6 hm6 =>
    ct_storeConst6K hm6 fun _ hm =>
    ct_callSelDisj bssl_hSel hm fun m7 hm7 => ?_
  dsimp only [wpGen, vals, Arg.val]
  have hm7Post : (feAny pout ⋆ feAny pscalar ⋆ Eq (peerBs.At ppeer) ⋆ region ws 1344 ⋆ R) m7 := by
    have h28 : (wsMem 28 ws ⋆ (feAny pout ⋆ feAny pscalar ⋆ Eq (peerBs.At ppeer) ⋆ R)) m7 := by
      rw [bssl_wsMem_28_eq_ct]; rw [affAny_eq (ws + 1056#64), h1104] at hm7; exact fperm% hm7
    exact fperm% (sep_mono_left (P' := region ws 1344)
      (fun _ => bssl_wsMem_to_region (n := 28) (by decide)) h28)
  refine Eq.ndrec (motive := fun t => Q (_, ()) m7 t) (hk _ m7 hm7Post) ?_
  dsimp only [p384EcdhSec1WsBodyLeak]
  generalize p384ScalarmultCheckedBodyLeak (ws + 1200#64) (ws + 1152#64) (ws + 1056#64) ws = smL
  simp only [List.append_assoc, List.cons_append, List.nil_append]

public theorem p384EcdhSec1Ws_isCT :
    Func.IsCT (Pub := P384EcdhSec1WsPub) (Sec := P384EcdhSec1WsSec)
      p384BsslCtEnv p384EcdhSec1WsBody
      (fun pub _ => (pub.pout, pub.pscalar, pub.ppeer, pub.ws, ()))
      (fun _ sec => sec.m) p384EcdhSec1WsValid
      (fun pub => p384EcdhSec1WsBodyLeak pub.pout pub.pscalar pub.ppeer pub.ws) := by
  rintro ⟨pout, pscalar, ppeer, ws, peerBs⟩ ⟨sBs, R, m⟩ tr₀ ⟨hs48, hdec, hm⟩
  dsimp only at hs48 hdec hm
  have hm' : (feAny pout ⋆ feAny pscalar ⋆ Eq (peerBs.At ppeer) ⋆ region ws 1344 ⋆ R) m :=
    fperm% (sep_mono_left (P' := feAny pscalar) (fun _ => eq_At_to_feAny hs48)
      (split1_fwd (A := Eq (sBs.At pscalar)) hm))
  exact p384EcdhSec1Ws_ct_ok _ m tr₀ _ _ ⟨peerBs, R, hdec, hm', fun _ _ _ => rfl⟩

public theorem p384EcdhSec1Ws_ct_noninterference
    (pub : P384EcdhSec1WsPub) (s₁ s₂ : P384EcdhSec1WsSec)
    (h₁ : p384EcdhSec1WsValid pub s₁) (h₂ : p384EcdhSec1WsValid pub s₂) :
    ∃ L : LeakTrace,
      p384EcdhSec1WsBody.wpGen ObsSem.ct p384BsslCtEnv
        (pub.pout, pub.pscalar, pub.ppeer, pub.ws, ())
        s₁.m [] (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) ∧
      p384EcdhSec1WsBody.wpGen ObsSem.ct p384BsslCtEnv
        (pub.pout, pub.pscalar, pub.ppeer, pub.ws, ())
        s₂.m [] (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) :=
  Func.ct_noninterference p384EcdhSec1Ws_isCT h₁ h₂

public theorem p384EcdhSec1_ct_ok :
    ∀ args m tr Q X, p384EcdhSec1CtSpec args m tr Q X →
      p384EcdhSec1Body.wpGen ObsSem.ct p384BsslCtEnv args m tr Q X := by
  rintro ⟨pscalar, slen, ppeer, plen, pout, olen, ⟨⟩⟩ m tr Q X
    ⟨rfl, rfl, rfl, peerBs, R, hdec, hm, hk⟩
  dsimp only [Func.wpGen, p384EcdhSec1Body]
  t_ct_unfold; ct_branch_true
  dsimp only [ecdhStackAlloc1344K]
  refine ⟨⟨by decide, by decide, by decide⟩,
    fun pws ws0 _ hws1344 m_all hm_all done hdone => ?_⟩
  have hmAll : (feAny pout ⋆ feAny pscalar ⋆ Eq (peerBs.At ppeer) ⋆
      region pws 1344 ⋆ R) m_all := by
    have h1 := sep_mono (fun _ heq => heq ▸ hm) hm_all
    have h2 := sep_mono_r (fun _ hb => hws1344 ▸ bytes_to_region (a := pws) (bs := ws0) hb) h1
    exact fperm% h2
  refine ct_ret1_call (l := p384EcdhSec1WsBodyLeak pout pscalar ppeer pws)
    (P := fun _ m1 => (feAny pout ⋆ feAny pscalar ⋆ Eq (peerBs.At ppeer) ⋆
      region pws 1344 ⋆ R) m1)
    ?_ fun rc m1 hm1 => ?_
  · exact ⟨peerBs, R, hdec, hmAll, fun _ _ hm1 =>
      ⟨hm1, by dsimp only [vals, Arg.val]; rw [List.append_assoc, List.singleton_append]⟩⟩
  refine ct_callMemzeroImm (n := 1344) (by decide) hm1 fun m2 hm2 => ?_
  dsimp only [wpGen, ObsSem.ct, vals, Arg.val]
  obtain ⟨m', hsep, hm'⟩ := bssl_region_reclaim
    (fperm% hm2 : (region pws 1344 ⋆ (feAny pscalar ⋆ Eq (peerBs.At ppeer) ⋆ feAny pout ⋆ R)) m2)
  refine hdone (rc, ()) m2 _ ⟨m', hsep, ?_⟩
  dsimp only [wpGen, ObsSem.ct, vals, Arg.val]
  refine Eq.ndrec (motive := fun t => Q (rc, ()) m' t) (hk rc m' pws hm') ?_
  dsimp only [p384EcdhSec1Leak]
  generalize p384EcdhSec1WsBodyLeak pout pscalar ppeer pws = wsL
  generalize p384MemzeroBodyLeak pws 1344 = mzL
  simp only [List.append_assoc, List.cons_append, List.nil_append]

private theorem p384KeygenSec1Ws_ct_ok :
    ∀ args m tr Q X, p384KeygenSec1WsCtSpec args m tr Q X →
      p384KeygenSec1WsBody.wpGen ObsSem.ct p384BsslCtEnv args m tr Q X := by
  rintro ⟨pout, pscalar, ws, ⟨⟩⟩ m tr Q X ⟨R, hm, hk⟩
  have h1104 : (ws + 1056#64) + 48#64 = ws + 1104#64 := by rw [BitVec.add_assoc]; rfl
  have h1248 : (ws + 1200#64) + 48#64 = ws + 1248#64 := by rw [BitVec.add_assoc]; rfl
  dsimp only [Func.wpGen, p384KeygenSec1WsBody]
  t_ct_unfold
  have hmWs : (wsMem 22 ws ⋆ feAny (ws + 1056#64) ⋆ feAny (ws + 1104#64) ⋆
      feAny (ws + 1152#64) ⋆ feAny (ws + 1200#64) ⋆ feAny (ws + 1248#64) ⋆
      feAny (ws + 1296#64) ⋆ region pout 97 ⋆ feAny pscalar ⋆ R) m := by
    have h1 := sep_mono_left (P' := wsMem 28 ws)
      (fun _ => bssl_region_to_wsMem (n := 28) (by decide))
      (split1_fwd (A := region ws 1344) hm)
    rw [bssl_wsMem_28_eq_ct] at h1; exact fperm% h1
  refine ct_storeConst6K hmWs fun _ hm => ct_storeConst6K hm fun _ hm =>
    ct_callBe48SwapDisj hm fun m1 hm1 => ct_callScalarValid hm1 fun _ => ?_
  have hmSM : (affAny (ws + 1200#64) ⋆ feAny (ws + 1152#64) ⋆ affAny (ws + 1056#64) ⋆
      wsMem 22 ws ⋆ feAny (ws + 1296#64) ⋆ region pout 97 ⋆ feAny pscalar ⋆ R) m1 := by
    rw [affAny_eq (ws + 1200#64), affAny_eq (ws + 1056#64), h1104, h1248]; exact fperm% hm1
  refine ct_callScalarmultChecked hmSM fun _ m2 hm2 => ?_
  t_ct_unfold
  rw [bssl_wsMem_22_split2_ct ws, affAny_eq (ws + 1200#64), h1248] at hm2
  refine ct_callBe48SwapDisj hm2 fun m3 hm3 => ?_
  t_ct_unfold
  refine ct_callBe48SwapDisj hm3 fun m4 hm4 => ct_storeConst6K hm4 fun m5 hm5 => ?_
  t_ct_unfold
  rw [bssl_region_97_split pout] at hm5
  refine ct_store_u8_region0 hm5 fun m6 hm6 =>
    ct_callSelDisj bssl_hSel hm6 fun _ hm =>
    ct_callSelDisj bssl_hSel hm fun m7 hm7 => ?_
  dsimp only [wpGen, vals, Arg.val]
  have hm7Post : (region pout 97 ⋆ feAny pscalar ⋆ region ws 1344 ⋆ R) m7 := by
    have h28 : (wsMem 28 ws ⋆ (region pout 97 ⋆ feAny pscalar ⋆ R)) m7 := by
      rw [bssl_wsMem_28_eq_ct, bssl_wsMem_22_split2_ct ws, bssl_region_97_split pout]
      rw [affAny_eq (ws + 1056#64), h1104] at hm7; exact fperm% hm7
    exact fperm% (sep_mono_left (P' := region ws 1344)
      (fun _ => bssl_wsMem_to_region (n := 28) (by decide)) h28)
  refine Eq.ndrec (motive := fun t => Q (_, ()) m7 t) (hk _ m7 hm7Post) ?_
  dsimp only [p384KeygenSec1WsBodyLeak]
  generalize p384ScalarmultCheckedBodyLeak (ws + 1200#64) (ws + 1152#64) (ws + 1056#64) ws = smL
  simp only [List.append_assoc, List.cons_append, List.nil_append]

public theorem p384KeygenSec1Ws_isCT :
    Func.IsCT (Pub := P384KeygenSec1WsPub) (Sec := P384KeygenSec1WsSec)
      p384BsslCtEnv p384KeygenSec1WsBody
      (fun pub _ => (pub.pout, pub.pscalar, pub.ws, ()))
      (fun _ sec => sec.m) p384KeygenSec1WsValid
      (fun pub => p384KeygenSec1WsBodyLeak pub.pout pub.pscalar pub.ws) := by
  rintro ⟨pout, pscalar, ws⟩ ⟨sBs, R, m⟩ tr₀ ⟨hs48, hm⟩
  dsimp only at hs48 hm
  have hm' : (region pout 97 ⋆ feAny pscalar ⋆ region ws 1344 ⋆ R) m :=
    fperm% (sep_mono_left (P' := feAny pscalar) (fun _ => eq_At_to_feAny hs48)
      (split1_fwd (A := Eq (sBs.At pscalar)) hm))
  exact p384KeygenSec1Ws_ct_ok _ m tr₀ _ _ ⟨R, hm', fun _ _ _ => rfl⟩

public theorem p384KeygenSec1Ws_ct_noninterference
    (pub : P384KeygenSec1WsPub) (s₁ s₂ : P384KeygenSec1WsSec)
    (h₁ : p384KeygenSec1WsValid pub s₁) (h₂ : p384KeygenSec1WsValid pub s₂) :
    ∃ L : LeakTrace,
      p384KeygenSec1WsBody.wpGen ObsSem.ct p384BsslCtEnv (pub.pout, pub.pscalar, pub.ws, ())
        s₁.m [] (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) ∧
      p384KeygenSec1WsBody.wpGen ObsSem.ct p384BsslCtEnv (pub.pout, pub.pscalar, pub.ws, ())
        s₂.m [] (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) :=
  Func.ct_noninterference p384KeygenSec1Ws_isCT h₁ h₂

public theorem p384KeygenSec1_ct_ok :
    ∀ args m tr Q X, p384KeygenSec1CtSpec args m tr Q X →
      p384KeygenSec1Body.wpGen ObsSem.ct p384BsslCtEnv args m tr Q X := by
  rintro ⟨pscalar, slen, pout, olen, ⟨⟩⟩ m tr Q X ⟨rfl, rfl, R, hm, hk⟩
  dsimp only [Func.wpGen, p384KeygenSec1Body]
  t_ct_unfold; ct_branch_true
  dsimp only [keygenStackAlloc1344K]
  refine ⟨⟨by decide, by decide, by decide⟩,
    fun pws ws0 _ hws1344 m_all hm_all done hdone => ?_⟩
  have hmAll : (region pout 97 ⋆ feAny pscalar ⋆ region pws 1344 ⋆ R) m_all := by
    have h1 := sep_mono (fun _ heq => heq ▸ hm) hm_all
    have h2 := sep_mono_r (fun _ hb => hws1344 ▸ bytes_to_region (a := pws) (bs := ws0) hb) h1
    exact fperm% h2
  refine ct_ret1_call (l := p384KeygenSec1WsBodyLeak pout pscalar pws)
    (P := fun _ m1 => (region pout 97 ⋆ feAny pscalar ⋆ region pws 1344 ⋆ R) m1)
    ?_ fun rc m1 hm1 => ?_
  · exact ⟨R, hmAll, fun _ _ hm1 =>
      ⟨hm1, by dsimp only [vals, Arg.val]; rw [List.append_assoc, List.singleton_append]⟩⟩
  refine ct_callMemzeroImm (n := 1344) (by decide) hm1 fun m2 hm2 => ?_
  dsimp only [wpGen, ObsSem.ct, vals, Arg.val]
  obtain ⟨m', hsep, hm'⟩ := bssl_region_reclaim
    (fperm% hm2 : (region pws 1344 ⋆ (feAny pscalar ⋆ region pout 97 ⋆ R)) m2)
  refine hdone (rc, ()) m2 _ ⟨m', hsep, ?_⟩
  dsimp only [wpGen, ObsSem.ct, vals, Arg.val]
  refine Eq.ndrec (motive := fun t => Q (rc, ()) m' t) (hk rc m' pws hm') ?_
  dsimp only [p384KeygenSec1Leak]
  generalize p384KeygenSec1WsBodyLeak pout pscalar pws = wsL
  generalize p384MemzeroBodyLeak pws 1344 = mzL
  simp only [List.append_assoc, List.cons_append, List.nil_append]

/-! ## 5. Closed 23-Function `ModuleOkG ObsSem.ct p384BsslCtEnv p384BsslMod` -/

private theorem bssl_lift_ecc (fn : Fn) (hfn : fn ∈ p384EccMod.fns) (hwf : fn.Wf)
    {xs : Tup Val fn.as} {m : Mem 64} {tr : LeakTrace}
    {Q : PostG LeakTrace fn.rs} {X : XPostG LeakTrace}
    (hc : p384EccCtEnv.call fn.name fn.as fn.rs xs m tr Q X) :
    fn.body.wpGen ObsSem.ct p384BsslCtEnv xs m tr Q X :=
  Func.wpGen_env_mono ObsSem.ct_mono p384EccCtEnv_refines_bssl hwf
    (p384EccMod_ct_ok.wpGen_mem hfn xs m tr Q X hc)

/-- Closed 23-function `ModuleOkG ObsSem.ct p384BsslCtEnv p384BsslMod` certificate discharging
every function in `p384BsslMod` (`p384_mul` through `p384_keygen_sec1`, `<= std3`). -/
public theorem p384BsslMod_ct_ok : ModuleOkG ObsSem.ct p384BsslCtEnv p384BsslMod :=
  moduleOkG_of_checkAcyclic p384BsslMod_checkAcyclic
    (by
      simp only [p384BsslMod, p384BsslFns, p384EccMod, List.cons_append, List.nil_append,
        List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨p384Mul_wf, p384Sqr_wf, p384Add_wf, p384Sub_wf, p384Opp_wf, p384Selectznz_wf,
        p384FeSqrN_wf, p384FeInv_wf, p384PointNeg_wf, p384PointDouble_wf, p384PointAdd_wf,
        p384Scalarmult_wf, p384ScalarmultBytes_wf, p384PointOnCurveFn_wf, p384ScalarValidFn_wf,
        p384Be48SwapFn_wf, p384MemzeroFn_wf, p384ScalarmultCheckedFn_wf,
        p384ScalarmultBytesCheckedFn_wf, p384EcdhSec1WsFn_wf, p384EcdhSec1Fn_wf,
        p384KeygenSec1WsFn_wf, p384KeygenSec1Fn_wf⟩)
    (by
      simp only [p384BsslMod, p384BsslFns, p384EccMod, List.cons_append, List.nil_append,
        List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      refine ⟨fun xs m tr Q X hc => hc.elim (bssl_lift_ecc p384MulFn (by simp [p384EccMod])
          p384Mul_wf) (fun h => h.elim (p384Mul_ct_ok p384BsslCtEnv xs m tr Q X)
            (leaf_specFnCt_ok p384Mul_wf (p384_mul_correct emptyFnEnv) (p384Mul_ct_ok emptyCtEnv)
              p384BsslCtEnv xs m tr Q X)),
        fun xs m tr Q X hc => hc.elim (bssl_lift_ecc p384SqrFn (by simp [p384EccMod]) p384Sqr_wf)
          (fun h => h.elim (p384Sqr_ct_ok p384BsslCtEnv bssl_hMul xs m tr Q X)
            (p384Sqr_fnCt_ok xs m tr Q X)),
        fun xs m tr Q X hc => hc.elim (bssl_lift_ecc p384AddFn (by simp [p384EccMod]) p384Add_wf)
          (fun h => h.elim (p384Add_ct_ok p384BsslCtEnv xs m tr Q X)
            (leaf_specFnCt_ok p384Add_wf (p384_add_ecc_correct emptyFnEnv)
              (p384Add_ct_ok emptyCtEnv) p384BsslCtEnv xs m tr Q X)),
        fun xs m tr Q X hc => hc.elim (bssl_lift_ecc p384SubFn (by simp [p384EccMod]) p384Sub_wf)
          (fun h => h.elim (p384Sub_ct_ok p384BsslCtEnv xs m tr Q X)
            (leaf_specFnCt_ok p384Sub_wf (p384_sub_correct emptyFnEnv) (p384Sub_ct_ok emptyCtEnv)
              p384BsslCtEnv xs m tr Q X)),
        fun _ _ _ _ _ => bssl_lift_ecc p384OppFn (by simp [p384EccMod]) p384Opp_wf,
        fun xs m tr Q X hc => hc.elim (bssl_lift_ecc p384SelectznzFn (by simp [p384EccMod])
          p384Selectznz_wf) (p384Selectznz_ct_ok p384BsslCtEnv xs m tr Q X),
        fun _ _ _ _ _ => bssl_lift_ecc p384FeSqrNFn (by simp [p384EccMod]) p384FeSqrN_wf,
        fun _ _ _ _ _ => bssl_lift_ecc p384FeInvFn (by simp [p384EccMod]) p384FeInv_wf,
        fun _ _ _ _ _ => bssl_lift_ecc p384PointNegFn (by simp [p384EccMod]) p384PointNeg_wf,
        fun _ _ _ _ _ => bssl_lift_ecc p384PointDoubleFn (by simp [p384EccMod]) p384PointDouble_wf,
        fun _ _ _ _ _ => bssl_lift_ecc p384PointAddFn (by simp [p384EccMod]) p384PointAdd_wf,
        fun _ _ _ _ _ => bssl_lift_ecc p384ScalarmultFn (by simp [p384EccMod]) p384Scalarmult_wf,
        fun _ _ _ _ _ => bssl_lift_ecc p384ScalarmultBytesFn (by simp [p384EccMod])
          p384ScalarmultBytes_wf,
        fun xs m tr Q X hc => hc.elim (p384PointOnCurve_ct_ok xs m tr Q X)
          (p384PointOnCurve_fnCt_ok xs m tr Q X),
        p384ScalarValid_ct_ok p384BsslCtEnv,
        fun xs m tr Q X hc => hc.elim (p384Be48Swap_ct_ok p384BsslCtEnv xs m tr Q X)
          (leaf_specFnCt_ok p384Be48SwapFn_wf (p384Be48Swap_correct emptyFnEnv)
            (p384Be48Swap_ct_ok emptyCtEnv) p384BsslCtEnv xs m tr Q X),
        p384Memzero_ct_ok p384BsslCtEnv, p384ScalarmultChecked_ct_ok,
        p384ScalarmultBytesChecked_ct_ok, p384EcdhSec1Ws_ct_ok, p384EcdhSec1_ct_ok,
        p384KeygenSec1Ws_ct_ok, p384KeygenSec1_ct_ok⟩)

#assert_std3 p384PointOnCurve_isCT
#assert_std3 p384ScalarValid_isCT
#assert_std3 p384Be48Swap_isCT
#assert_std3 p384ScalarmultChecked_isCT
#assert_std3 p384ScalarmultBytesChecked_isCT
#assert_std3 p384EcdhSec1Ws_isCT
#assert_std3 p384EcdhSec1_ct_ok
#assert_std3 p384KeygenSec1Ws_isCT
#assert_std3 p384KeygenSec1_ct_ok
#assert_std3 p384BsslMod_ct_ok

end LeanQbe.T.Examples.FiatCrypto.P384Ecc
