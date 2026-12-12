module

public import LeanQbe.T.Examples.FiatCrypto.P256Ecc.BoringSslProofs
public import LeanQbe.T.Examples.FiatCrypto.P256Ecc.Cert
public import LeanQbe.T.Examples.Crypto.CtKit
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.FlatLemmas
import LeanQbe.T.WPGenLemmas
import LeanQbe.T.WPGenConjLemmas

/-!
# BoringSSL-Fidelity NIST P-256 ECC DOIT Constant-Time Proofs (`P256Ecc.BoringSslCtProofs`)

Semantic DOIT constant-time (`ObsSem.ct`), `Func.IsCT`, 2-run `Func.ct_noninterference`, and closed
23-function `p256BsslMod_ct_ok : ModuleOkG ObsSem.ct p256BsslCtEnv p256BsslMod` extending
`p256EccCtEnv` across all 10 hardened BoringSSL-fidelity NIST P-256 functions:
- `p256_point_on_curve`, `p256_scalar_valid` (0 branches on secret scalar), `p256_be32_swap`
  (0 branches, disjoint & in-place), `p256_memzero` (public length), `p256_scalarmult_checked`
  (0 branches on secret scalar AND output `Z == 0`), `p256_scalarmult_bytes_checked` (valid public
  peer point, 0 branches on secret scalar & `Z == 0`), `p256_ecdh_sec1_ws` (valid public SEC1 peer
  point, 0 branches on secret scalar), `p256_keygen_sec1_ws` (0 branches on secret scalar), and
  stack-parametric `ObsSem.ct` for `p256_ecdh_sec1` and `p256_keygen_sec1`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 512

namespace LeanQbe.T.Examples.FiatCrypto.P256Ecc

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.ProofUtil LeanQbe.T.SemExt LeanQbe.T.Native
open LeanQbe.T.Examples.Bignum
open LeanQbe.T.Examples.FiatCrypto.Kit
open LeanQbe.T.Examples.FiatCrypto.P256
open LeanQbe.T.Examples.Crypto
open LeanQbe.T.Examples.Crypto.CtKit
open scoped LeanQbe.T.FC

/-! ## 1. Public/Secret Input Types & Exposed DOIT Leakage Traces -/

/-- Public inputs `(ppt, ws)` for `p256_point_on_curve`. -/
public structure P256PointOnCurvePub where
  ppt : BitVec 64
  ws : BitVec 64

/-- Secret state for `p256_point_on_curve`. -/
public structure P256PointOnCurveSec where
  R : Mem 64 → Prop
  m : Mem 64

/-- Public input `pscalar` for `p256_scalar_valid`. -/
public structure P256ScalarValidPub where
  pscalar : BitVec 64

/-- Secret scalar witness for `p256_scalar_valid`. -/
public structure P256ScalarValidSec where
  ds : List (BitVec 64)
  R : Mem 64 → Prop
  m : Mem 64

/-- Public pointers `(dst, src)` for `p256_be32_swap`. -/
public structure P256Be32SwapPub where
  dst : BitVec 64
  src : BitVec 64

/-- Secret witness for `p256_be32_swap` (supports disjoint and `dst = src`). -/
public structure P256Be32SwapSec where
  R : Mem 64 → Prop
  m : Mem 64

/-- Two-layout memory validity (`disjoint ∨ dst = src`) for `p256_be32_swap`. -/
@[expose] public def p256Be32SwapValid (pub : P256Be32SwapPub) (sec : P256Be32SwapSec) : Prop :=
  (feAny pub.dst ⋆ feAny pub.src ⋆ sec.R) sec.m ∨
  (pub.dst = pub.src ∧ (feAny pub.src ⋆ sec.R) sec.m)

/-- Public buffer pointers + public peer point for `p256_scalarmult_bytes_checked`. -/
public structure P256BytesCheckedPub where
  pscalar : BitVec 64
  ppt : BitVec 64
  pout : BitVec 64
  ptBs : List UInt8

/-- Secret scalar + output scratch witness for `p256_scalarmult_bytes_checked`. -/
public structure P256BytesCheckedSec where
  sBs : List UInt8
  out0 : List UInt8
  R : Mem 64 → Prop
  m : Mem 64

/-- Validity predicate for `p256_scalarmult_bytes_checked` on valid public peer points:
peer point is public and on P-256; scalar `sBs` (valid or invalid!) is 100% secret. -/
@[expose] public def p256BytesCheckedValid
    (pub : P256BytesCheckedPub) (sec : P256BytesCheckedSec) : Prop :=
  sec.sBs.length = 32 ∧ pub.ptBs.length = 64 ∧ sec.out0.length = 768 ∧
  p256OnCurveB (littleEndian (pub.ptBs.take 32)) (littleEndian (pub.ptBs.drop 32)) = true ∧
  (Eq (sec.sBs.At pub.pscalar) ⋆ Eq (pub.ptBs.At pub.ppt) ⋆
    Eq (sec.out0.At pub.pout) ⋆ sec.R) sec.m

/-- Public buffer pointers + public SEC1 peer key for `p256_ecdh_sec1_ws`. -/
public structure P256EcdhSec1WsPub where
  pout : BitVec 64
  pscalar : BitVec 64
  ppeer : BitVec 64
  ws : BitVec 64
  peerBs : List UInt8

/-- Secret scalar + output/workspace witness for `p256_ecdh_sec1_ws`. -/
public structure P256EcdhSec1WsSec where
  sBs : List UInt8
  R : Mem 64 → Prop
  m : Mem 64

/-- Validity predicate for `p256_ecdh_sec1_ws` on valid public SEC1 peer keys:
scalar `sBs` (valid or invalid!) is 100% secret. -/
@[expose] public def p256EcdhSec1WsValid
    (pub : P256EcdhSec1WsPub) (sec : P256EcdhSec1WsSec) : Prop :=
  sec.sBs.length = 32 ∧ (sec1DecodeUncompressed pub.peerBs).isSome = true ∧
  (feAny pub.pout ⋆ Eq (sec.sBs.At pub.pscalar) ⋆ Eq (pub.peerBs.At pub.ppeer) ⋆
    region pub.ws 896 ⋆ sec.R) sec.m

/-- Public pointers `(pout, pscalar, ws)` for `p256_keygen_sec1_ws`. -/
public structure P256KeygenSec1WsPub where
  pout : BitVec 64
  pscalar : BitVec 64
  ws : BitVec 64

/-- Secret scalar witness for `p256_keygen_sec1_ws`. -/
public structure P256KeygenSec1WsSec where
  sBs : List UInt8
  R : Mem 64 → Prop
  m : Mem 64

/-- Validity predicate for `p256_keygen_sec1_ws`: arbitrary 32-byte secret scalar `sBs`. -/
@[expose] public def p256KeygenSec1WsValid
    (pub : P256KeygenSec1WsPub) (sec : P256KeygenSec1WsSec) : Prop :=
  sec.sBs.length = 32 ∧
  (region pub.pout 65 ⋆ Eq (sec.sBs.At pub.pscalar) ⋆ region pub.ws 896 ⋆ sec.R) sec.m

@[expose] public def bsslLoad4Leak (p : BitVec 64) : LeakTrace := Kit.load4Leak p
@[expose] public def bsslStore4Leak (p : BitVec 64) : LeakTrace := Kit.store4Leak p
@[expose] public def bsslCopy4Leak (dst src : BitVec 64) : LeakTrace :=
  bsslLoad4Leak src ++ bsslStore4Leak dst
@[expose] public def bsslBinLeak (out pa pb : BitVec 64) : LeakTrace :=
  bsslLoad4Leak pa ++ bsslLoad4Leak pb ++ bsslStore4Leak out
@[expose] public def bsslUnLeak (out pa : BitVec 64) : LeakTrace :=
  bsslLoad4Leak pa ++ bsslStore4Leak out
@[expose] public def bsslCall2Leak (f : Sym) (out pa : BitVec 64) : LeakTrace :=
  .call f :: bsslUnLeak out pa
@[expose] public def bsslCall3Leak (f : Sym) (out pa pb : BitVec 64) : LeakTrace :=
  .call f :: bsslBinLeak out pa pb
@[expose] public def bsslCallSelLeak (out pa pb : BitVec 64) : LeakTrace :=
  .call "p256_selectznz" :: bsslBinLeak out pa pb
@[expose] public def bsslPointSelLeak (out pa pb : BitVec 64) : LeakTrace :=
  bsslCallSelLeak out pa pb ++ bsslCallSelLeak (out + 32#64) (pa + 32#64) (pb + 32#64) ++
  bsslCallSelLeak (out + 64#64) (pa + 64#64) (pb + 64#64)

@[expose] public def bsslFeSqrNBodyLeak (px : BitVec 64) : Nat → LeakTrace
  | 0 => []
  | 1 => bsslCall2Leak "p256_sqr" px px ++ [.branch false]
  | k + 2 => bsslCall2Leak "p256_sqr" px px ++ [.branch true] ++ bsslFeSqrNBodyLeak px (k + 1)

@[expose] public def bsslFeSqrNCallLeak (px : BitVec 64) (n : Nat) : LeakTrace :=
  .call "p256_fe_sqr_n" :: bsslFeSqrNBodyLeak px n

@[expose] public def bsslFeInvCoreLeak (pa ws : BitVec 64) : LeakTrace :=
  let e2 := ws; let e4 := ws + 32#64; let e8 := ws + 64#64
  let e16 := ws + 96#64; let e32 := ws + 128#64; let r := ws + 160#64
  bsslCall2Leak "p256_sqr" r pa ++ bsslCall3Leak "p256_mul" e2 r pa ++
  bsslCopy4Leak r e2 ++ bsslFeSqrNCallLeak r 2 ++ bsslCall3Leak "p256_mul" e4 r e2 ++
  bsslCopy4Leak r e4 ++ bsslFeSqrNCallLeak r 4 ++ bsslCall3Leak "p256_mul" e8 r e4 ++
  bsslCopy4Leak r e8 ++ bsslFeSqrNCallLeak r 8 ++ bsslCall3Leak "p256_mul" e16 r e8 ++
  bsslCopy4Leak r e16 ++ bsslFeSqrNCallLeak r 16 ++ bsslCall3Leak "p256_mul" e32 r e16 ++
  bsslCopy4Leak r e32 ++ bsslFeSqrNCallLeak r 32 ++ bsslCall3Leak "p256_mul" r r pa ++
  bsslFeSqrNCallLeak r 96 ++ bsslFeSqrNCallLeak r 32 ++ bsslCall3Leak "p256_mul" r r e32 ++
  bsslFeSqrNCallLeak r 32 ++ bsslCall3Leak "p256_mul" r r e32 ++
  bsslFeSqrNCallLeak r 16 ++ bsslCall3Leak "p256_mul" r r e16 ++
  bsslFeSqrNCallLeak r 8 ++ bsslCall3Leak "p256_mul" r r e8 ++
  bsslFeSqrNCallLeak r 4 ++ bsslCall3Leak "p256_mul" r r e4 ++
  bsslFeSqrNCallLeak r 2 ++ bsslCall3Leak "p256_mul" r r e2 ++ bsslFeSqrNCallLeak r 2

@[expose] public def bsslFeInvBodyLeak (out pa ws : BitVec 64) : LeakTrace :=
  bsslFeInvCoreLeak pa ws ++ bsslCall3Leak "p256_mul" out (ws + 160#64) pa

@[expose] public def bsslFeInvCallLeak (out pa ws : BitVec 64) : LeakTrace :=
  .call "p256_fe_inv" :: bsslFeInvBodyLeak out pa ws

@[expose] public def bsslPointDoubleCoreLeak (pp ws : BitVec 64) : LeakTrace :=
  let x1 := pp; let y1 := pp + 32#64; let z1 := pp + 64#64
  let s0 := ws; let s1 := ws + 32#64; let s2 := ws + 64#64
  let s3 := ws + 96#64; let s4 := ws + 128#64; let s5 := ws + 160#64
  bsslCall2Leak "p256_sqr" s0 z1 ++ bsslCall2Leak "p256_sqr" s1 y1 ++
  bsslCall3Leak "p256_mul" s2 x1 s1 ++ bsslCall3Leak "p256_sub" s3 x1 s0 ++
  bsslCall3Leak "p256_add" s4 x1 s0 ++ bsslCall3Leak "p256_mul" s5 s3 s4 ++
  bsslCall3Leak "p256_add" s3 s5 s5 ++ bsslCall3Leak "p256_add" s3 s3 s5 ++
  bsslCall3Leak "p256_add" s4 s2 s2 ++ bsslCall3Leak "p256_add" s4 s4 s4 ++
  bsslCall3Leak "p256_add" s5 s4 s4 ++ bsslCall2Leak "p256_sqr" s2 s3 ++
  bsslCall3Leak "p256_sub" s2 s2 s5 ++ bsslCall3Leak "p256_add" s5 y1 z1 ++
  bsslCall2Leak "p256_sqr" s5 s5 ++ bsslCall3Leak "p256_sub" s5 s5 s1 ++
  bsslCall3Leak "p256_sub" s5 s5 s0 ++ bsslCall2Leak "p256_sqr" s0 s1 ++
  bsslCall3Leak "p256_add" s0 s0 s0 ++ bsslCall3Leak "p256_add" s0 s0 s0 ++
  bsslCall3Leak "p256_add" s0 s0 s0 ++ bsslCall3Leak "p256_sub" s4 s4 s2 ++
  bsslCall3Leak "p256_mul" s4 s3 s4 ++ bsslCall3Leak "p256_sub" s4 s4 s0

@[expose] public def bsslPointDoubleBodyLeak (out pp ws : BitVec 64) : LeakTrace :=
  bsslPointDoubleCoreLeak pp ws ++
  bsslCopy4Leak out (ws + 64#64) ++ bsslCopy4Leak (out + 32#64) (ws + 128#64) ++
  bsslCopy4Leak (out + 64#64) (ws + 160#64)

@[expose] public def bsslPointDoubleCallLeak (out pp ws : BitVec 64) : LeakTrace :=
  .call "p256_point_double" :: bsslPointDoubleBodyLeak out pp ws

@[expose] public def bsslPointAddBodyLeak (out pp pq ws : BitVec 64) : LeakTrace :=
  let dblOut := ws + 288#64; let x1 := pp; let y1 := pp + 32#64; let z1 := pp + 64#64
  let x2 := pq; let y2 := pq + 32#64; let z2 := pq + 64#64
  let s0 := ws; let s1 := ws + 32#64; let s2 := ws + 64#64; let s3 := ws + 96#64
  let s4 := ws + 128#64; let s5 := ws + 160#64
  let s6 := ws + 192#64; let s7 := ws + 224#64; let s8 := ws + 256#64
  bsslPointDoubleCallLeak dblOut pp ws ++
  bsslCall2Leak "p256_sqr" s0 z1 ++ bsslCall2Leak "p256_sqr" s1 z2 ++
  bsslCall3Leak "p256_mul" s2 x1 s1 ++ bsslCall3Leak "p256_mul" s3 x2 s0 ++
  bsslCall3Leak "p256_mul" s1 s1 z2 ++ bsslCall3Leak "p256_mul" s4 y1 s1 ++
  bsslCall3Leak "p256_mul" s0 s0 z1 ++ bsslCall3Leak "p256_mul" s5 y2 s0 ++
  bsslCall3Leak "p256_sub" s0 s3 s2 ++ bsslCall3Leak "p256_sub" s1 s5 s4 ++
  bsslLoad4Leak s0 ++ bsslLoad4Leak s1 ++ bsslLoad4Leak z2 ++ bsslLoad4Leak z1 ++
  bsslCall2Leak "p256_sqr" s3 s0 ++ bsslCall3Leak "p256_mul" s5 s0 s3 ++
  bsslCall3Leak "p256_mul" s2 s2 s3 ++ bsslCall2Leak "p256_sqr" s3 s1 ++
  bsslCall3Leak "p256_sub" s6 s3 s5 ++ bsslCall3Leak "p256_sub" s6 s6 s2 ++
  bsslCall3Leak "p256_sub" s6 s6 s2 ++ bsslCall3Leak "p256_sub" s2 s2 s6 ++
  bsslCall3Leak "p256_mul" s2 s1 s2 ++ bsslCall3Leak "p256_mul" s4 s4 s5 ++
  bsslCall3Leak "p256_sub" s7 s2 s4 ++ bsslCall3Leak "p256_mul" s8 z1 z2 ++
  bsslCall3Leak "p256_mul" s8 s8 s0 ++
  bsslPointSelLeak s6 s6 dblOut ++ bsslPointSelLeak s6 s6 pp ++ bsslPointSelLeak out s6 pq

@[expose] public def bsslPointAddCallLeak (out pp pq ws : BitVec 64) : LeakTrace :=
  .call "p256_point_add" :: bsslPointAddBodyLeak out pp pq ws

@[expose] public def bsslScalarmultLoopLeak (ws : BitVec 64) : Nat → LeakTrace
  | 0 => []
  | 1 =>
      bsslPointDoubleCallLeak (ws + 480#64) (ws + 480#64) ws ++
      bsslPointAddCallLeak (ws + 576#64) (ws + 480#64) (ws + 384#64) ws ++
      bsslPointSelLeak (ws + 480#64) (ws + 480#64) (ws + 576#64) ++ [.branch false]
  | k + 2 =>
      bsslPointDoubleCallLeak (ws + 480#64) (ws + 480#64) ws ++
      bsslPointAddCallLeak (ws + 576#64) (ws + 480#64) (ws + 384#64) ws ++
      bsslPointSelLeak (ws + 480#64) (ws + 480#64) (ws + 576#64) ++ [.branch true] ++
      bsslScalarmultLoopLeak ws (k + 1)

/-- Public leakage trace of `p256_point_on_curve(ppt, ws)` (`0` branches). -/
@[expose] public def p256PointOnCurveBodyLeak (ppt ws : BitVec 64) : LeakTrace :=
  let pptY := ppt + 32#64; let s1 := ws + 32#64; let s2 := ws + 64#64
  let s3 := ws + 96#64; let s4 := ws + 128#64; let s5 := ws + 160#64
  bsslStore4Leak s5 ++
  bsslCall3Leak "p256_mul" ws ppt s5 ++ bsslCall3Leak "p256_mul" s1 pptY s5 ++
  bsslCall2Leak "p256_sqr" s2 s1 ++ bsslStore4Leak s5 ++
  bsslCall3Leak "p256_add" s3 s5 s5 ++ bsslCall3Leak "p256_add" s3 s3 s5 ++
  bsslCall2Leak "p256_sqr" s4 ws ++ bsslCall3Leak "p256_sub" s4 s4 s3 ++
  bsslCall3Leak "p256_mul" s4 s4 ws ++ bsslStore4Leak s5 ++
  bsslCall3Leak "p256_add" s4 s4 s5 ++ bsslCall3Leak "p256_sub" s2 s2 s4 ++
  bsslLoad4Leak s2

/-- Public leakage trace of `p256_scalar_valid(pscalar)` (`0` branches on secret scalar). -/
@[expose] public def p256ScalarValidBodyLeak (pscalar : BitVec 64) : LeakTrace :=
  bsslLoad4Leak pscalar

/-- Public leakage trace of `p256_be32_swap(dst, src)` (`0` branches). -/
@[expose] public def p256Be32SwapBodyLeak (dst src : BitVec 64) : LeakTrace :=
  bsslUnLeak dst src

/-- Public leakage trace of `p256_memzero(buf, n)` (public byte length `n`). -/
@[expose] public def p256MemzeroBodyLeak (buf : BitVec 64) (n : Nat) : LeakTrace :=
  if n == 0 then [.branch true]
  else [.branch false] ++
    CtKit.doWhileLeak 0 n (fun i => [.store i8 (buf + BitVec.ofNat 64 i)])

/-- Public leakage trace of `p256_scalarmult_checked(out, pscalar, ppt, ws)` (`0` branches on
secret scalar `d` and output `Z == 0`!). -/
@[expose] public def p256ScalarmultCheckedBodyLeak (out pscalar ppt ws : BitVec 64) : LeakTrace :=
  let pP := ws + 384#64; let pAcc := ws + 480#64; let pTmp := ws + 576#64; let pCst := ws + 672#64
  bsslLoad4Leak pscalar ++ bsslStore4Leak pCst ++
  bsslCall3Leak "p256_mul" pP ppt pCst ++
  bsslCall3Leak "p256_mul" (pP + 32#64) (ppt + 32#64) pCst ++
  bsslLoad4Leak ppt ++ bsslLoad4Leak (ppt + 32#64) ++ bsslStore4Leak pCst ++ bsslStore4Leak ws ++
  bsslCallSelLeak (pP + 64#64) pCst ws ++
  bsslStore4Leak pAcc ++ bsslStore4Leak (pAcc + 32#64) ++ bsslStore4Leak (pAcc + 64#64) ++
  bsslScalarmultLoopLeak ws 256 ++
  bsslLoad4Leak (pAcc + 64#64) ++
  bsslFeInvCallLeak pTmp (pAcc + 64#64) ws ++
  bsslCall2Leak "p256_sqr" (pTmp + 32#64) pTmp ++
  bsslCall3Leak "p256_mul" (pTmp + 64#64) (pTmp + 32#64) pTmp ++
  bsslCall3Leak "p256_mul" (pTmp + 32#64) pAcc (pTmp + 32#64) ++
  bsslCall3Leak "p256_mul" (pTmp + 64#64) (pAcc + 32#64) (pTmp + 64#64) ++
  bsslStore4Leak pCst ++
  bsslCall3Leak "p256_mul" ws (pTmp + 32#64) pCst ++
  bsslCall3Leak "p256_mul" (ws + 32#64) (pTmp + 64#64) pCst ++
  bsslStore4Leak (ws + 64#64) ++
  bsslCallSelLeak out (ws + 64#64) ws ++
  bsslCallSelLeak (out + 32#64) (ws + 64#64) (ws + 32#64)

/-- Public leakage trace of `p256_scalarmult_bytes_checked` on valid public peer points —
0 branches on secret scalar `d` and output `Z == 0`! -/
@[expose] public def p256ScalarmultBytesCheckedBodyLeak
    (pscalar ppt pout : BitVec 64) : LeakTrace :=
  let pws := pout + 64#64
  [.branch true, .branch true] ++
  bsslLoad4Leak ppt ++ bsslLoad4Leak (ppt + 32#64) ++ [.branch true] ++
  (.call "p256_point_on_curve" :: p256PointOnCurveBodyLeak ppt pws) ++ [.branch true] ++
  (.call "p256_scalar_valid" :: p256ScalarValidBodyLeak pscalar) ++
  (.call "p256_scalarmult_checked" :: p256ScalarmultCheckedBodyLeak pout pscalar ppt pws) ++
  bsslStore4Leak pws ++
  bsslCallSelLeak pout pws pout ++
  bsslCallSelLeak (pout + 32#64) pws (pout + 32#64) ++
  (.call "p256_memzero" :: p256MemzeroBodyLeak pws 704)

/-- Public leakage trace of `p256_ecdh_sec1_ws` on valid public SEC1 peer keys —
0 branches on secret scalar `d` and output `Z == 0`! -/
@[expose] public def p256EcdhSec1WsBodyLeak (pout pscalar ppeer ws : BitVec 64) : LeakTrace :=
  [.load i8 ppeer, .branch true] ++
  (.call "p256_be32_swap" :: p256Be32SwapBodyLeak (ws + 704#64) (ppeer + 1#64)) ++
  (.call "p256_be32_swap" :: p256Be32SwapBodyLeak (ws + 736#64) (ppeer + 33#64)) ++
  bsslLoad4Leak (ws + 704#64) ++ bsslLoad4Leak (ws + 736#64) ++ [.branch true] ++
  (.call "p256_point_on_curve" :: p256PointOnCurveBodyLeak (ws + 704#64) ws) ++ [.branch true] ++
  (.call "p256_be32_swap" :: p256Be32SwapBodyLeak (ws + 768#64) pscalar) ++
  (.call "p256_scalar_valid" :: p256ScalarValidBodyLeak (ws + 768#64)) ++
  (.call "p256_scalarmult_checked" ::
    p256ScalarmultCheckedBodyLeak (ws + 800#64) (ws + 768#64) (ws + 704#64) ws) ++
  (.call "p256_be32_swap" :: p256Be32SwapBodyLeak (ws + 832#64) (ws + 800#64)) ++
  bsslStore4Leak (ws + 864#64) ++
  bsslCallSelLeak pout (ws + 864#64) (ws + 832#64)

/-- Stack-parametric public leakage trace of exported `p256_ecdh_sec1` for allocated stack
workspace `pws` (100% independent of secret scalar!). -/
@[expose] public def p256EcdhSec1Leak (pout pscalar ppeer pws : BitVec 64) : LeakTrace :=
  [.branch true, .branch true] ++
  (.call "p256_ecdh_sec1_ws" :: p256EcdhSec1WsBodyLeak pout pscalar ppeer pws) ++
  (.call "p256_memzero" :: p256MemzeroBodyLeak pws 896)

/-- Public leakage trace of `p256_keygen_sec1_ws(pout, pscalar, ws)` (`0` branches on secret
scalar `d`!). -/
@[expose] public def p256KeygenSec1WsBodyLeak (pout pscalar ws : BitVec 64) : LeakTrace :=
  bsslStore4Leak (ws + 704#64) ++ bsslStore4Leak (ws + 736#64) ++
  (.call "p256_be32_swap" :: p256Be32SwapBodyLeak (ws + 768#64) pscalar) ++
  (.call "p256_scalar_valid" :: p256ScalarValidBodyLeak (ws + 768#64)) ++
  (.call "p256_scalarmult_checked" ::
    p256ScalarmultCheckedBodyLeak (ws + 800#64) (ws + 768#64) (ws + 704#64) ws) ++
  (.call "p256_be32_swap" :: p256Be32SwapBodyLeak ws (ws + 800#64)) ++
  (.call "p256_be32_swap" :: p256Be32SwapBodyLeak (ws + 32#64) (ws + 832#64)) ++
  bsslStore4Leak (ws + 864#64) ++ [.store i8 pout] ++
  bsslCallSelLeak (pout + 1#64) (ws + 864#64) ws ++
  bsslCallSelLeak (pout + 33#64) (ws + 864#64) (ws + 32#64)

/-- Stack-parametric public leakage trace of exported `p256_keygen_sec1` for allocated stack
workspace `pws` (100% independent of secret scalar!). -/
@[expose] public def p256KeygenSec1Leak (pout pscalar pws : BitVec 64) : LeakTrace :=
  [.branch true, .branch true] ++
  (.call "p256_keygen_sec1_ws" :: p256KeygenSec1WsBodyLeak pout pscalar pws) ++
  (.call "p256_memzero" :: p256MemzeroBodyLeak pws 896)

/-! ## 2. Conjoined Functional+CT Combinator & 23-Function `p256BsslCtEnv` -/

/-- Conjoin a functional `Spec` with a `SpecG LeakTrace` inside `LeakTrace` world. -/
@[expose] public def specFnCt {as bs : List Ty} (spFn : Spec as bs)
    (spCt : SpecG LeakTrace as bs) : SpecG LeakTrace as bs :=
  fun args m tr Q X =>
    ∃ (P₁ : Post bs) (P₂ : PostG LeakTrace bs) (E₁ : XPost) (E₂ : XPostG LeakTrace),
      spFn args m P₁ E₁ ∧ spCt args m tr P₂ E₂ ∧
      (∀ r m' tr', P₁ r m' → P₂ r m' tr' → Q r m' tr') ∧
      (∀ g cs xs m' tr', E₁ g cs xs m' → E₂ g cs xs m' tr' → X g cs xs m' tr')

@[expose] public def bsslFeSqrNCtSpec : SpecG LeakTrace [i64, i64] [] := fun (px, n, ()) m tr Q _ =>
  1 ≤ n.toNat ∧ kitCtPres (feAny px) (bsslFeSqrNBodyLeak px n.toNat) m tr Q

@[expose] public def bsslFeInvCtSpec : SpecG LeakTrace [i64, i64, i64] [] :=
  fun (out, pa, ws, ()) m tr Q _ =>
    let l := bsslFeInvBodyLeak out pa ws
    kitCtPres (feAny out ⋆ feAny pa ⋆ wsMem 6 ws) l m tr Q ∨
    (out = pa ∧ kitCtPres (feAny pa ⋆ wsMem 6 ws) l m tr Q)

@[expose] public def bsslPointDoubleCtSpec : SpecG LeakTrace [i64, i64, i64] [] :=
  fun (out, pp, ws, ()) m tr Q _ =>
    let l := bsslPointDoubleBodyLeak out pp ws
    kitCtPres (jacAny out ⋆ jacAny pp ⋆ wsMem 6 ws) l m tr Q ∨
    (out = pp ∧ kitCtPres (jacAny pp ⋆ wsMem 6 ws) l m tr Q)

@[expose] public def bsslPointAddCtSpec : SpecG LeakTrace [i64, i64, i64, i64] [] :=
  fun (out, pp, pq, ws, ()) m tr Q _ =>
    kitCtPres (jacAny out ⋆ jacAny pp ⋆ jacAny pq ⋆ wsMem 12 ws)
      (bsslPointAddBodyLeak out pp pq ws) m tr Q

@[expose] public def p256PointOnCurveCtSpec : SpecG LeakTrace [i64, i64] [i64] :=
  fun (ppt, ws, ()) m tr Q _ =>
    ∃ R : Mem 64 → Prop, (affAny ppt ⋆ wsMem 6 ws ⋆ R) m ∧
      ∀ rc m', (affAny ppt ⋆ wsMem 6 ws ⋆ R) m' →
        Q (rc, ()) m' (tr ++ p256PointOnCurveBodyLeak ppt ws)

@[expose] public def p256ScalarValidCtSpec : SpecG LeakTrace [i64] [i64] :=
  fun (pscalar, ()) m tr Q _ =>
    ∃ R : Mem 64 → Prop, (feAny pscalar ⋆ R) m ∧
      ∀ rc, Q (rc, ()) m (tr ++ p256ScalarValidBodyLeak pscalar)

@[expose] public def p256Be32SwapCtSpec : SpecG LeakTrace [i64, i64] [] :=
  Kit.kitUn2CtSpec (fun p => p256Be32SwapBodyLeak p.1 p.2)

@[expose] public def p256MemzeroCtSpec : SpecG LeakTrace [i64, i64] [] :=
  fun (buf, len, ()) m tr Q _ =>
    ∃ (n : Nat) (R : Mem 64 → Prop),
      n < 2 ^ 64 ∧ len = BitVec.ofNat 64 n ∧ (region buf n ⋆ R) m ∧
      ∀ m', (region buf n ⋆ R) m' → Q () m' (tr ++ p256MemzeroBodyLeak buf n)

@[expose] public def p256ScalarmultCheckedCtSpec : SpecG LeakTrace [i64, i64, i64, i64] [i64] :=
  fun (out, pscalar, ppt, ws, ()) m tr Q _ =>
    ∃ R : Mem 64 → Prop, (affAny out ⋆ feAny pscalar ⋆ affAny ppt ⋆ wsMem 22 ws ⋆ R) m ∧
      ∀ rc m', (affAny out ⋆ feAny pscalar ⋆ affAny ppt ⋆ wsMem 22 ws ⋆ R) m' →
        Q (rc, ()) m' (tr ++ p256ScalarmultCheckedBodyLeak out pscalar ppt ws)

@[expose] public def p256ScalarmultBytesCheckedCtSpec :
    SpecG LeakTrace [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (pscalar, slen, ppt, plen, pout, olen, ()) m tr Q _ =>
    slen = 32#64 ∧ plen = 64#64 ∧ olen = 768#64 ∧
    ∃ (x y : Nat) (R : Mem 64 → Prop),
      p256OnCurveB x y = true ∧
      (feAny pscalar ⋆ affMem ppt x y ⋆ wsMem 24 pout ⋆ R) m ∧
      ∀ rc m', (feAny pscalar ⋆ affAny ppt ⋆ region pout 768 ⋆ R) m' →
        Q (rc, ()) m' (tr ++ p256ScalarmultBytesCheckedBodyLeak pscalar ppt pout)

@[expose] public def p256EcdhSec1WsCtSpec : SpecG LeakTrace [i64, i64, i64, i64] [i64] :=
  fun (pout, pscalar, ppeer, ws, ()) m tr Q _ =>
    ∃ (peerBs : List UInt8) (R : Mem 64 → Prop),
      (sec1DecodeUncompressed peerBs).isSome = true ∧
      (feAny pout ⋆ feAny pscalar ⋆ Eq (peerBs.At ppeer) ⋆ region ws 896 ⋆ R) m ∧
      ∀ rc m', (feAny pout ⋆ feAny pscalar ⋆ Eq (peerBs.At ppeer) ⋆ region ws 896 ⋆ R) m' →
        Q (rc, ()) m' (tr ++ p256EcdhSec1WsBodyLeak pout pscalar ppeer ws)

@[expose] public def p256EcdhSec1CtSpec :
    SpecG LeakTrace [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (pscalar, slen, ppeer, plen, pout, olen, ()) m tr Q _ =>
    slen = 32#64 ∧ plen = 65#64 ∧ olen = 32#64 ∧
    ∃ (peerBs : List UInt8) (R : Mem 64 → Prop),
      (sec1DecodeUncompressed peerBs).isSome = true ∧
      (feAny pscalar ⋆ Eq (peerBs.At ppeer) ⋆ feAny pout ⋆ R) m ∧
      ∀ rc m' (pws : BitVec 64), (feAny pscalar ⋆ Eq (peerBs.At ppeer) ⋆ feAny pout ⋆ R) m' →
        Q (rc, ()) m' (tr ++ p256EcdhSec1Leak pout pscalar ppeer pws)

@[expose] public def p256KeygenSec1WsCtSpec : SpecG LeakTrace [i64, i64, i64] [i64] :=
  fun (pout, pscalar, ws, ()) m tr Q _ =>
    ∃ R : Mem 64 → Prop, (region pout 65 ⋆ feAny pscalar ⋆ region ws 896 ⋆ R) m ∧
      ∀ rc m', (region pout 65 ⋆ feAny pscalar ⋆ region ws 896 ⋆ R) m' →
        Q (rc, ()) m' (tr ++ p256KeygenSec1WsBodyLeak pout pscalar ws)

@[expose] public def p256KeygenSec1CtSpec : SpecG LeakTrace [i64, i64, i64, i64] [i64] :=
  fun (pscalar, slen, pout, olen, ()) m tr Q _ =>
    slen = 32#64 ∧ olen = 65#64 ∧
    ∃ R : Mem 64 → Prop, (feAny pscalar ⋆ region pout 65 ⋆ R) m ∧
      ∀ rc m' (pws : BitVec 64), (feAny pscalar ⋆ region pout 65 ⋆ R) m' →
        Q (rc, ()) m' (tr ++ p256KeygenSec1Leak pout pscalar pws)

/-- Complete 23-function DOIT constant-time environment extending `p256EccCtEnv` across all
functions of `p256BsslMod`. -/
@[expose] public noncomputable def p256BsslCtEnv : WpEnvG LeakTrace where
  call
    | "p256_mul", [.bits 64, .bits 64, .bits 64], [] =>
        fun args m tr Q X =>
          p256EccCtEnv.call "p256_mul" [i64, i64, i64] [] args m tr Q X ∨
          p256BinCtSpec args m tr Q X ∨
          specFnCt p256MulSpec p256BinCtSpec args m tr Q X
    | "p256_sqr", [.bits 64, .bits 64], [] =>
        fun args m tr Q X =>
          p256EccCtEnv.call "p256_sqr" [i64, i64] [] args m tr Q X ∨
          p256UnCtSpec args m tr Q X ∨
          specFnCt p256SqrSpec p256UnCtSpec args m tr Q X
    | "p256_add", [.bits 64, .bits 64, .bits 64], [] =>
        fun args m tr Q X =>
          p256EccCtEnv.call "p256_add" [i64, i64, i64] [] args m tr Q X ∨
          p256ASBinCtSpec args m tr Q X ∨
          specFnCt p256AddEccSpec p256ASBinCtSpec args m tr Q X
    | "p256_sub", [.bits 64, .bits 64, .bits 64], [] =>
        fun args m tr Q X =>
          p256EccCtEnv.call "p256_sub" [i64, i64, i64] [] args m tr Q X ∨
          p256ASBinCtSpec args m tr Q X ∨
          specFnCt p256SubSpec p256ASBinCtSpec args m tr Q X
    | "p256_selectznz", [.bits 64, .bits 64, .bits 64, .bits 64], [] =>
        fun args m tr Q X =>
          p256EccCtEnv.call "p256_selectznz" [i64, i64, i64, i64] [] args m tr Q X ∨
          p256ASSelCtSpec args m tr Q X
    | "p256_fe_sqr_n", [.bits 64, .bits 64], [] =>
        fun args m tr Q X =>
          p256EccCtEnv.call "p256_fe_sqr_n" [i64, i64] [] args m tr Q X ∨
          bsslFeSqrNCtSpec args m tr Q X
    | "p256_fe_inv", [.bits 64, .bits 64, .bits 64], [] =>
        fun args m tr Q X =>
          p256EccCtEnv.call "p256_fe_inv" [i64, i64, i64] [] args m tr Q X ∨
          bsslFeInvCtSpec args m tr Q X
    | "p256_point_double", [.bits 64, .bits 64, .bits 64], [] =>
        fun args m tr Q X =>
          p256EccCtEnv.call "p256_point_double" [i64, i64, i64] [] args m tr Q X ∨
          bsslPointDoubleCtSpec args m tr Q X
    | "p256_point_add", [.bits 64, .bits 64, .bits 64, .bits 64], [] =>
        fun args m tr Q X =>
          p256EccCtEnv.call "p256_point_add" [i64, i64, i64, i64] [] args m tr Q X ∨
          bsslPointAddCtSpec args m tr Q X
    | "p256_point_on_curve", [.bits 64, .bits 64], [.bits 64] =>
        fun args m tr Q X =>
          p256PointOnCurveCtSpec args m tr Q X ∨
          specFnCt p256PointOnCurveSpec p256PointOnCurveCtSpec args m tr Q X
    | "p256_scalar_valid", [.bits 64], [.bits 64] => p256ScalarValidCtSpec
    | "p256_be32_swap", [.bits 64, .bits 64], [] =>
        fun args m tr Q X =>
          p256Be32SwapCtSpec args m tr Q X ∨
          specFnCt p256Be32SwapSpec p256Be32SwapCtSpec args m tr Q X
    | "p256_memzero", [.bits 64, .bits 64], [] => p256MemzeroCtSpec
    | "p256_scalarmult_checked", [.bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
        p256ScalarmultCheckedCtSpec
    | "p256_scalarmult_bytes_checked",
        [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
        p256ScalarmultBytesCheckedCtSpec
    | "p256_ecdh_sec1_ws", [.bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
        p256EcdhSec1WsCtSpec
    | "p256_ecdh_sec1",
        [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
        p256EcdhSec1CtSpec
    | "p256_keygen_sec1_ws", [.bits 64, .bits 64, .bits 64], [.bits 64] =>
        p256KeygenSec1WsCtSpec
    | "p256_keygen_sec1", [.bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
        p256KeygenSec1CtSpec
    | f, as, rs => p256EccCtEnv.call f as rs

/-! ## 3. Refinement, `plain.prod` Projection, `MemSplit`, & CT Stepping Helpers -/

private theorem p256EccCtEnv_refines_bssl : p256EccCtEnv.Refines p256BsslCtEnv := by
  intro f as bs args m tr Q X h
  have hsig := p256EccCtEnv_only_mod_sigs f as bs args m tr Q X h
  simp only [p256EccMod, Module.sigs, List.append_nil, List.map_cons, List.map_nil, Fn.sig,
    p256MulFn, p256SqrFn, p256AddFn, p256SubFn, p256OppFn, p256SelectznzFn,
    p256FeSqrNFn, p256FeInvFn, p256PointNegFn, p256PointDoubleFn, p256PointAddFn,
    p256ScalarmultFn, p256ScalarmultBytesFn, List.mem_cons, List.not_mem_nil, or_false,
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

private class MemSplit (P H : Mem 64 → Prop) (R : outParam (Mem 64 → Prop)) : Prop where
  fwd : ∀ m, H m → (P ⋆ R) m
  bwd : ∀ m, (P ⋆ R) m → H m

private instance (priority := high) instMemSplitHead (P R : Mem 64 → Prop) :
    MemSplit P (P ⋆ R) R where
  fwd _ h := h; bwd _ h := h

private instance (priority := high) instMemSplitTail (P A : Mem 64 → Prop) :
    MemSplit P (A ⋆ P) A where
  fwd _ h := sep_ac h; bwd _ h := sep_ac h

private instance (priority := low) instMemSplitSelf (P : Mem 64 → Prop) :
    MemSplit P P emp where
  fwd _ h := by rw [sep_emp]; exact h
  bwd _ h := by rw [sep_emp] at h; exact h

private instance (priority := mid) instMemSplitRight (P A B R : Mem 64 → Prop)
    [h : MemSplit P B R] : MemSplit P (A ⋆ B) (A ⋆ R) where
  fwd _ hm := sep_ac (sep_mono_r h.fwd hm)
  bwd _ hm := sep_mono_r h.bwd (sep_ac hm)

private instance (priority := low) instMemSplitLeft (P A B R : Mem 64 → Prop)
    [h : MemSplit P A R] : MemSplit P (A ⋆ B) (R ⋆ B) where
  fwd _ hm := sep_ac (sep_mono h.fwd hm)
  bwd _ hm := sep_mono h.bwd (sep_ac hm)

private theorem split1_fwd {A H R : Mem 64 → Prop} [s : MemSplit A H R] {m : Mem 64}
    (hm : H m) : (A ⋆ R) m := s.fwd m hm

private theorem split1_bwd_of {A H R : Mem 64 → Prop} [s : MemSplit A H R] {m m' : Mem 64}
    (_ : H m) (hm' : (A ⋆ R) m') : H m' := s.bwd m' hm'

private theorem split2_fwd {A B H R₁ R₂ : Mem 64 → Prop}
    [s1 : MemSplit A H R₁] [s2 : MemSplit B R₁ R₂] {m : Mem 64}
    (hm : H m) : (A ⋆ B ⋆ R₂) m := by
  rw [sep_assoc]; exact sep_mono_r s2.fwd (s1.fwd m hm)

private theorem split2_bwd_of {A B H R₁ R₂ : Mem 64 → Prop}
    [s1 : MemSplit A H R₁] [s2 : MemSplit B R₁ R₂] {m m' : Mem 64}
    (_ : H m) (hm' : (A ⋆ B ⋆ R₂) m') : H m' := by
  rw [sep_assoc] at hm'; exact s1.bwd m' (sep_mono_r s2.bwd hm')

private theorem split3_fwd {A B C H R₁ R₂ R₃ : Mem 64 → Prop}
    [s1 : MemSplit A H R₁] [s2 : MemSplit B R₁ R₂] [s3 : MemSplit C R₂ R₃] {m : Mem 64}
    (hm : H m) : (A ⋆ B ⋆ C ⋆ R₃) m := by
  rw [sep_assoc, sep_assoc]
  exact sep_mono_r (fun m' h' => sep_mono_r s3.fwd (s2.fwd m' h')) (s1.fwd m hm)

private theorem split3_bwd_of {A B C H R₁ R₂ R₃ : Mem 64 → Prop}
    [s1 : MemSplit A H R₁] [s2 : MemSplit B R₁ R₂] [s3 : MemSplit C R₂ R₃] {m m' : Mem 64}
    (_ : H m) (hm' : (A ⋆ B ⋆ C ⋆ R₃) m') : H m' := by
  rw [sep_assoc, sep_assoc] at hm'
  exact s1.bwd m' (sep_mono_r (fun m'' h'' => s2.bwd m'' (sep_mono_r s3.bwd h'')) hm')

private theorem split4_fwd {A B C D H R₁ R₂ R₃ R₄ : Mem 64 → Prop}
    [s1 : MemSplit A H R₁] [s2 : MemSplit B R₁ R₂]
    [s3 : MemSplit C R₂ R₃] [s4 : MemSplit D R₃ R₄] {m : Mem 64}
    (hm : H m) : (A ⋆ B ⋆ C ⋆ D ⋆ R₄) m := by
  rw [sep_assoc, sep_assoc, sep_assoc]
  exact sep_mono_r (fun m₁ h₁ => sep_mono_r (fun m₂ h₂ =>
    sep_mono_r s4.fwd (s3.fwd m₂ h₂)) (s2.fwd m₁ h₁)) (s1.fwd m hm)

private theorem split4_bwd_of {A B C D H R₁ R₂ R₃ R₄ : Mem 64 → Prop}
    [s1 : MemSplit A H R₁] [s2 : MemSplit B R₁ R₂]
    [s3 : MemSplit C R₂ R₃] [s4 : MemSplit D R₃ R₄] {m m' : Mem 64}
    (_ : H m) (hm' : (A ⋆ B ⋆ C ⋆ D ⋆ R₄) m') : H m' := by
  rw [sep_assoc, sep_assoc, sep_assoc] at hm'
  exact s1.bwd m' (sep_mono_r (fun m₁ h₁ => s2.bwd m₁ (sep_mono_r (fun m₂ h₂ =>
    s3.bwd m₂ (sep_mono_r s4.bwd h₂)) h₁)) hm')

private theorem bssl_region_reclaim {p : BitVec 64} {n : Nat} {P : Mem 64 → Prop} {m_out : Mem 64}
    (hm : (region p n ⋆ P) m_out) : ∃ m', (Eq m' ⋆ region p n) m_out ∧ P m' := by
  have hm' : (P ⋆ region p n) m_out := sep_ac hm
  obtain ⟨m1, m2, hu, hd, hP, hR⟩ := sep_iff.mp hm'
  exact ⟨m1, sep_iff.mpr ⟨m1, m2, hu, hd, rfl, hR⟩, hP⟩

private theorem bssl_wsMem_to_region {n : Nat} {p : BitVec 64} {m : Mem 64}
    (hlt : 32 * n < 2 ^ 64) (hm : wsMem n p m) : region p (32 * n) m := by
  induction n generalizing p m with
  | zero => rw [Nat.mul_zero, region_zero]; exact hm
  | succ k ih =>
    obtain ⟨m1, m2, hu, hd, ⟨xs, hlen, hxs⟩, h2⟩ := sep_iff.mp hm
    have hr1 : region p 32 m1 := by
      have h := array64_to_region (by rw [hlen]; decide) hxs; rwa [hlen] at h
    have hr2 : region (p + 32#64) (32 * k) m2 := ih (by omega) h2
    have hm' : (region p 32 ⋆ region (p + BitVec.ofNat 64 32) (32 * k)) m :=
      sep_iff.mpr ⟨m1, m2, hu, hd, hr1, hr2⟩
    rwa [region_merge_eq (n := 32 * (k + 1)) (by omega) (by omega)] at hm'

private theorem bssl_region_to_wsMem {n : Nat} {p : BitVec 64} {m : Mem 64}
    (hlt : 32 * n < 2 ^ 64) (hm : region p (32 * n) m) : wsMem n p m := by
  obtain ⟨bs, hlen, rfl⟩ := hm; exact eq_At_to_wsMem n p bs hlen hlt rfl

private theorem bssl_wsMem_22_split6_ct (ws : BitVec 64) :
    wsMem 22 ws = (wsMem 6 ws ⋆ wsMem 16 (ws + 192#64)) :=
  wsMem_add 6 16 ws

private theorem bssl_wsMem_22_split2_ct (ws : BitVec 64) :
    wsMem 22 ws = (feAny ws ⋆ feAny (ws + 32#64) ⋆ wsMem 20 (ws + 64#64)) := by
  rw [wsMem_add 2 20 ws, show BitVec.ofNat 64 (32 * 2) = 64#64 from rfl]
  simp only [wsMem, sep_emp, sep_assoc]

private theorem bssl_wsMem_24_split22_ct (p : BitVec 64) :
    wsMem 24 p = (affAny p ⋆ wsMem 22 (p + 64#64)) := by
  rw [wsMem_add 2 22 p, show BitVec.ofNat 64 (32 * 2) = 64#64 from rfl]
  simp only [wsMem, affAny, sep_emp, sep_assoc]

private theorem bssl_wsMem_28_eq_ct (ws : BitVec 64) :
    wsMem 28 ws =
      (wsMem 22 ws ⋆ feAny (ws + 704#64) ⋆ feAny (ws + 736#64) ⋆
       feAny (ws + 768#64) ⋆ feAny (ws + 800#64) ⋆ feAny (ws + 832#64) ⋆
       feAny (ws + 864#64)) := by
  rw [wsMem_add 22 6 ws, show BitVec.ofNat 64 (32 * 22) = 704#64 from rfl,
    wsMem_6_eq (ws + 704#64)]
  simp only [BitVec.add_assoc, sep_assoc,
    show (704#64 : BitVec 64) + 32#64 = 736#64 from rfl,
    show (704#64 : BitVec 64) + 64#64 = 768#64 from rfl,
    show (704#64 : BitVec 64) + 96#64 = 800#64 from rfl,
    show (704#64 : BitVec 64) + 128#64 = 832#64 from rfl,
    show (704#64 : BitVec 64) + 160#64 = 864#64 from rfl]

private theorem bssl_region_65_split (p : BitVec 64) :
    region p 65 = (region p 1 ⋆ feAny (p + 1#64) ⋆ feAny (p + 33#64)) := by
  funext m; apply propext
  have hsp : region p 65 = (region p 1 ⋆ region (p + 1#64) 32 ⋆ region (p + 33#64) 32) := by
    have h1 := region_split (a := p) (n1 := 1) (n2 := 64) (by decide)
    have h2 := region_split (a := p + 1#64) (n1 := 32) (n2 := 32) (by decide)
    rw [BitVec.add_assoc, show (1#64 : BitVec 64) + 32#64 = 33#64 from rfl] at h2
    rw [h1, h2, sep_assoc]
  rw [hsp]
  have hfe : ∀ q, region q 32 = feAny q := fun q => by
    funext m'; apply propext
    constructor
    · rintro ⟨bs, hlen, rfl⟩; exact eq_At_to_feAny hlen rfl
    · rintro ⟨xs, hlen, hxs⟩
      have h := array64_to_region (by rw [hlen]; decide) hxs; rwa [hlen] at h
  rw [hfe (p + 1#64), hfe (p + 33#64)]

private theorem bssl_affMem_to_affAny {p : BitVec 64} {x y : Nat} {m : Mem 64}
    (h : affMem p x y m) : affAny p m :=
  Std.ExtHashMap.sep_mono (fun _ => feMem_to_feAny) (fun _ => feMem_to_feAny) h

local macro "ct_branch_true" : tactic => `(tactic|
  simp only [BitVec.ofNat_eq_ofNat, evalBits_eq_beq, beq_self_eq_true,
    Bool.and_self, Bool.true_eq_false, eq_self, true_implies, false_implies, and_true])

section CtPrimitives
variable {Γ : WpEnvG LeakTrace} {rs : List Ty} {Q : PostG LeakTrace rs}
  {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}

private theorem ct_load4K {p : BitVec 64} {H R : Mem 64 → Prop} [MemSplit (feAny p) H R]
    {k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Expr Val (ContG LeakTrace) rs} (hm : H m)
    (hk : ∀ x0 x1 x2 x3, wpGen ObsSem.ct Γ Q X (k x0 x1 x2 x3) m (tr ++ bsslLoad4Leak p)) :
    wpGen ObsSem.ct Γ Q X (load4K p k) m tr := by
  obtain ⟨xs, hxs, hm'⟩ := feAny_elim (split1_fwd (A := feAny p) hm)
  obtain ⟨x0, x1, x2, x3, rfl⟩ := list4_bv_eq hxs
  exact Kit.load4K_ct hm' (hk x0 x1 x2 x3)

private theorem ct_load4K_feMem {p : BitVec 64} {v : Nat} {H R : Mem 64 → Prop}
    [MemSplit (feMem p v) H R]
    {k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Expr Val (ContG LeakTrace) rs} (hm : H m)
    (hk : ∀ x0 x1 x2 x3, limbsVal [x0, x1, x2, x3] = v → v < p256 →
      wpGen ObsSem.ct Γ Q X (k x0 x1 x2 x3) m (tr ++ bsslLoad4Leak p)) :
    wpGen ObsSem.ct Γ Q X (load4K p k) m tr := by
  obtain ⟨xs, hxs, hv, hlt, hm'⟩ := feMem_elim (split1_fwd (A := feMem p v) hm)
  obtain ⟨x0, x1, x2, x3, rfl⟩ := list4_bv_eq hxs
  exact Kit.load4K_ct hm' (hk x0 x1 x2 x3 hv hlt)

private theorem ct_store4K {p x0 x1 x2 x3 : BitVec 64} {H R : Mem 64 → Prop}
    [MemSplit (feAny p) H R] {k : Expr Val (ContG LeakTrace) rs} (hm : H m)
    (hk : ∀ m', H m' → wpGen ObsSem.ct Γ Q X k m' (tr ++ bsslStore4Leak p)) :
    wpGen ObsSem.ct Γ Q X (store4K p x0 x1 x2 x3 k) m tr := by
  obtain ⟨old, hold, hm'⟩ := feAny_elim (split1_fwd (A := feAny p) hm)
  exact Kit.store4K_ct hold hm' fun m' h => hk m' (split1_bwd_of hm (feAny_intro rfl h))

private theorem ct_storeConst4K {p c0 c1 c2 c3 : BitVec 64} {H R : Mem 64 → Prop}
    [MemSplit (feAny p) H R] {k : Expr Val (ContG LeakTrace) rs} (hm : H m)
    (hk : ∀ m', H m' → wpGen ObsSem.ct Γ Q X k m' (tr ++ bsslStore4Leak p)) :
    wpGen ObsSem.ct Γ Q X (storeConst4K p c0 c1 c2 c3 k) m tr := by
  obtain ⟨old, hold, hm'⟩ := feAny_elim (split1_fwd (A := feAny p) hm)
  obtain ⟨o0, o1, o2, o3, rfl⟩ := list4_bv_eq hold
  obtain ⟨h0, hm'⟩ := store_array64 c0 (i := 0) (by simp) hm'
  rw [show p + BitVec.ofNat 64 (8 * 0) = p by simp] at h0 hm'
  obtain ⟨h1, hm'⟩ := store_array64 c1 (i := 1) (by simp) hm'
  obtain ⟨h2, hm'⟩ := store_array64 c2 (i := 2) (by simp) hm'
  obtain ⟨h3, hm'⟩ := store_array64 c3 (i := 3) (by simp) hm'
  simp only [List.set, show BitVec.ofNat 64 (8 * 1) = 8#64 from rfl,
    show BitVec.ofNat 64 (8 * 2) = 16#64 from rfl,
    show BitVec.ofNat 64 (8 * 3) = 24#64 from rfl] at h1 h2 h3 hm'
  unfold storeConst4K; t_ct_unfold
  refine ⟨h0, h1, h2, h3, ?_⟩
  have h := hk _ (split1_bwd_of hm (feAny_intro rfl hm'))
  dsimp only [bsslStore4Leak, Kit.store4Leak] at h
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using h

private theorem ct_copy4K {dst src : BitVec 64} {H R₁ R₂ : Mem 64 → Prop}
    [MemSplit (feAny dst) H R₁] [MemSplit (feAny src) R₁ R₂]
    {k : Expr Val (ContG LeakTrace) rs} (hm : H m)
    (hk : ∀ m', H m' → wpGen ObsSem.ct Γ Q X k m' (tr ++ bsslCopy4Leak dst src)) :
    wpGen ObsSem.ct Γ Q X (copy4K dst src k) m tr := by
  unfold copy4K
  have h2 : (feAny dst ⋆ feAny src ⋆ R₂) m := split2_fwd hm
  refine ct_load4K h2 fun _ _ _ _ => ct_store4K h2 fun m' hm' => ?_
  have h := hk m' (split2_bwd_of hm hm')
  dsimp only [bsslCopy4Leak] at h; simpa only [List.append_assoc] using h

private theorem ct_isZero4K {p : BitVec 64} {H R : Mem 64 → Prop} [MemSplit (feAny p) H R]
    {k : BitVec 64 → Expr Val (ContG LeakTrace) rs} (hm : H m)
    (hk : ∀ v, wpGen ObsSem.ct Γ Q X (k v) m (tr ++ bsslLoad4Leak p)) :
    wpGen ObsSem.ct Γ Q X (isZero4K p k) m tr := by
  unfold isZero4K; refine ct_load4K hm fun _ _ _ _ => ?_; t_ct_unfold; exact hk _

private theorem ct_offsetK (base off : BitVec 64)
    (k : BitVec 64 → Expr Val (ContG LeakTrace) rs)
    (hk : wpGen ObsSem.ct Γ Q X (k (base + off)) m tr) :
    wpGen ObsSem.ct Γ Q X (offsetK base off k) m tr := by
  unfold offsetK
  by_cases h0 : (off == 0#64) = true
  · have heq : off = 0#64 := beq_iff_eq.mp h0; rw [ite_eq_left h0]; simpa [heq] using hk
  · rw [ite_eq_right h0]; t_ct_unfold; exact hk

private theorem ct_isZero8K {p : BitVec 64} {H R₁ R₂ : Mem 64 → Prop}
    [MemSplit (feAny p) H R₁] [MemSplit (feAny (p + 32#64)) R₁ R₂]
    {k : BitVec 64 → Expr Val (ContG LeakTrace) rs} (hm : H m)
    (hk : ∀ v, wpGen ObsSem.ct Γ Q X (k v) m (tr ++ bsslLoad4Leak p ++ bsslLoad4Leak (p + 32#64))) :
    wpGen ObsSem.ct Γ Q X (isZero8K p k) m tr := by
  unfold isZero8K
  have h2 : (feAny p ⋆ feAny (p + 32#64) ⋆ R₂) m := split2_fwd hm
  refine ct_load4K h2 fun _ _ _ _ => ct_offsetK p 32#64 _ <| ct_load4K h2 fun _ _ _ _ => ?_
  t_ct_unfold; exact hk _

private theorem ct_extractBit4K (k0 k1 k2 k3 bitIdx : BitVec 64)
    {k : BitVec 64 → Expr Val (ContG LeakTrace) rs}
    (hk : ∀ b, wpGen ObsSem.ct Γ Q X (k b) m tr) :
    wpGen ObsSem.ct Γ Q X (extractBit4K k0 k1 k2 k3 bitIdx k) m tr := by
  unfold extractBit4K; t_ct_unfold; exact hk _

private theorem ct_subb_step (a b : Arg Val i64) (c : Arg Val .bool)
    (k : Tup Val [i64, .bool] → Expr Val (ContG LeakTrace) rs)
    (hk : ∀ (d : BitVec 64) (bo : Bool),
      d.toNat + b.val.toNat + c.val.toNat = a.val.toNat + bo.toNat * 2 ^ 64 →
      wpGen ObsSem.ct Γ Q X (k (d, bo, ())) m tr) :
    wpGen ObsSem.ct Γ Q X (.let_ (Op.mk (.subb 64) (a, b, c, ())) k) m tr :=
  ⟨rfl, hk _ _ (subb_toNat _ _ _)⟩

private theorem ct_ltP256K_true {x0 x1 x2 x3 : BitVec 64} (hlt : limbsVal [x0, x1, x2, x3] < p256)
    {k : Bool → Expr Val (ContG LeakTrace) rs} (hk : wpGen ObsSem.ct Γ Q X (k true) m tr) :
    wpGen ObsSem.ct Γ Q X (ltP256EccK x0 x1 x2 x3 k) m tr := by
  unfold ltP256EccK
  refine ct_subb_step _ _ _ _ fun _ _ h0 => ct_subb_step _ _ _ _ fun _ _ h1 =>
    ct_subb_step _ _ _ _ fun _ _ h2 => ct_subb_step _ _ _ _ fun _ w3 h3 => ?_
  simp only [Arg.val, Bool.toNat_false, Nat.add_zero] at h0 h1 h2 h3
  have hw3 : w3 = true := (ltP256Ecc_borrow_iff h0 h1 h2 h3).mpr hlt
  rwa [hw3]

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
    (hf : ∀ args m tr Q X, kitBin5CtSpec (fun p => bsslBinLeak p.1 p.2.1 p.2.2) args m tr Q X →
      Γ.call f [i64, i64, i64] [] args m tr Q X) (hm : H m)
    (hk : ∀ m', H m' → wpGen ObsSem.ct Γ Q X k m' (tr ++ bsslCall3Leak f out pa pb)) :
    wpGen ObsSem.ct Γ Q X (callVoid3K f out pa pb k) m tr := by
  have hm1 : (feAny out ⋆ feAny pa ⋆ feAny pb ⋆ R₃) m := split3_fwd hm
  exact ct_void_call (P := fun m' => (feAny out ⋆ feAny pa ⋆ feAny pb ⋆ R₃) m')
    (hf (out, pa, pb, ()) m _ _ _ (Or.inl ⟨R₃, hm1, fun _ h =>
      ⟨h, by dsimp only [vals, Arg.val]; rw [List.append_assoc, List.singleton_append]⟩⟩))
    fun m' hm' => hk m' (split3_bwd_of hm hm')

private theorem ct_callBinAliasA {f : Sym} {pa pb : BitVec 64} {H R₁ R₂ : Mem 64 → Prop}
    [MemSplit (feAny pa) H R₁] [MemSplit (feAny pb) R₁ R₂] {k : Expr Val (ContG LeakTrace) rs}
    (hf : ∀ args m tr Q X, kitBin5CtSpec (fun p => bsslBinLeak p.1 p.2.1 p.2.2) args m tr Q X →
      Γ.call f [i64, i64, i64] [] args m tr Q X) (hm : H m)
    (hk : ∀ m', H m' → wpGen ObsSem.ct Γ Q X k m' (tr ++ bsslCall3Leak f pa pa pb)) :
    wpGen ObsSem.ct Γ Q X (callVoid3K f pa pa pb k) m tr := by
  have hm1 : (feAny pa ⋆ feAny pb ⋆ R₂) m := split2_fwd hm
  exact ct_void_call (P := fun m' => (feAny pa ⋆ feAny pb ⋆ R₂) m')
    (hf (pa, pa, pb, ()) m _ _ _ (Or.inr <| Or.inl ⟨rfl, R₂, hm1, fun _ h =>
      ⟨h, by dsimp only [vals, Arg.val]; rw [List.append_assoc, List.singleton_append]⟩⟩))
    fun m' hm' => hk m' (split2_bwd_of hm hm')

private theorem ct_callBinAliasB {f : Sym} {pa pb : BitVec 64} {H R₁ R₂ : Mem 64 → Prop}
    [MemSplit (feAny pa) H R₁] [MemSplit (feAny pb) R₁ R₂] {k : Expr Val (ContG LeakTrace) rs}
    (hf : ∀ args m tr Q X, kitBin5CtSpec (fun p => bsslBinLeak p.1 p.2.1 p.2.2) args m tr Q X →
      Γ.call f [i64, i64, i64] [] args m tr Q X) (hm : H m)
    (hk : ∀ m', H m' → wpGen ObsSem.ct Γ Q X k m' (tr ++ bsslCall3Leak f pb pa pb)) :
    wpGen ObsSem.ct Γ Q X (callVoid3K f pb pa pb k) m tr := by
  have hm1 : (feAny pa ⋆ feAny pb ⋆ R₂) m := split2_fwd hm
  exact ct_void_call (P := fun m' => (feAny pa ⋆ feAny pb ⋆ R₂) m')
    (hf (pb, pa, pb, ()) m _ _ _ (Or.inr <| Or.inr <| Or.inl ⟨rfl, R₂, hm1, fun _ h =>
      ⟨h, by dsimp only [vals, Arg.val]; rw [List.append_assoc, List.singleton_append]⟩⟩))
    fun m' hm' => hk m' (split2_bwd_of hm hm')

private theorem ct_callBinAliasAB {f : Sym} {pa : BitVec 64} {H R : Mem 64 → Prop}
    [MemSplit (feAny pa) H R] {k : Expr Val (ContG LeakTrace) rs}
    (hf : ∀ args m tr Q X, kitBin5CtSpec (fun p => bsslBinLeak p.1 p.2.1 p.2.2) args m tr Q X →
      Γ.call f [i64, i64, i64] [] args m tr Q X) (hm : H m)
    (hk : ∀ m', H m' → wpGen ObsSem.ct Γ Q X k m' (tr ++ bsslCall3Leak f pa pa pa)) :
    wpGen ObsSem.ct Γ Q X (callVoid3K f pa pa pa k) m tr := by
  have hm1 : (feAny pa ⋆ R) m := split1_fwd hm
  exact ct_void_call (P := fun m' => (feAny pa ⋆ R) m')
    (hf (pa, pa, pa, ()) m _ _ _ (Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨rfl, rfl, R, hm1,
      fun _ h => ⟨h, by rw [List.append_assoc, List.singleton_append]⟩⟩))
    fun m' hm' => hk m' (split1_bwd_of hm hm')

private theorem ct_callBinSameIn {f : Sym} {out pa : BitVec 64} {H R₁ R₂ : Mem 64 → Prop}
    [MemSplit (feAny out) H R₁] [MemSplit (feAny pa) R₁ R₂] {k : Expr Val (ContG LeakTrace) rs}
    (hf : ∀ args m tr Q X, kitBin5CtSpec (fun p => bsslBinLeak p.1 p.2.1 p.2.2) args m tr Q X →
      Γ.call f [i64, i64, i64] [] args m tr Q X) (hm : H m)
    (hk : ∀ m', H m' → wpGen ObsSem.ct Γ Q X k m' (tr ++ bsslCall3Leak f out pa pa)) :
    wpGen ObsSem.ct Γ Q X (callVoid3K f out pa pa k) m tr := by
  have hm1 : (feAny out ⋆ feAny pa ⋆ R₂) m := split2_fwd hm
  exact ct_void_call (P := fun m' => (feAny out ⋆ feAny pa ⋆ R₂) m')
    (hf (out, pa, pa, ()) m _ _ _ (Or.inr <| Or.inr <| Or.inr <| Or.inr ⟨rfl, R₂, hm1,
      fun _ h => ⟨h, by rw [List.append_assoc, List.singleton_append]⟩⟩))
    fun m' hm' => hk m' (split2_bwd_of hm hm')

private theorem ct_callUnDisj {f : Sym} {out pa : BitVec 64} {H R₁ R₂ : Mem 64 → Prop}
    [MemSplit (feAny out) H R₁] [MemSplit (feAny pa) R₁ R₂] {k : Expr Val (ContG LeakTrace) rs}
    (hf : ∀ args m tr Q X, kitUn2CtSpec (fun p => bsslUnLeak p.1 p.2) args m tr Q X →
      Γ.call f [i64, i64] [] args m tr Q X) (hm : H m)
    (hk : ∀ m', H m' → wpGen ObsSem.ct Γ Q X k m' (tr ++ bsslCall2Leak f out pa)) :
    wpGen ObsSem.ct Γ Q X (callVoid2K f out pa k) m tr := by
  have hm1 : (feAny out ⋆ feAny pa ⋆ R₂) m := split2_fwd hm
  exact ct_void_call (P := fun m' => (feAny out ⋆ feAny pa ⋆ R₂) m')
    (hf (out, pa, ()) m _ _ _ (Or.inl ⟨R₂, hm1, fun _ h =>
      ⟨h, by dsimp only [vals, Arg.val]; rw [List.append_assoc, List.singleton_append]⟩⟩))
    fun m' hm' => hk m' (split2_bwd_of hm hm')

private theorem ct_callUnAlias {f : Sym} {pa : BitVec 64} {H R : Mem 64 → Prop}
    [MemSplit (feAny pa) H R] {k : Expr Val (ContG LeakTrace) rs}
    (hf : ∀ args m tr Q X, kitUn2CtSpec (fun p => bsslUnLeak p.1 p.2) args m tr Q X →
      Γ.call f [i64, i64] [] args m tr Q X) (hm : H m)
    (hk : ∀ m', H m' → wpGen ObsSem.ct Γ Q X k m' (tr ++ bsslCall2Leak f pa pa)) :
    wpGen ObsSem.ct Γ Q X (callVoid2K f pa pa k) m tr := by
  have hm1 : (feAny pa ⋆ R) m := split1_fwd hm
  exact ct_void_call (P := fun m' => (feAny pa ⋆ R) m')
    (hf (pa, pa, ()) m _ _ _ (Or.inr ⟨rfl, R, hm1, fun _ h =>
      ⟨h, by dsimp only [vals, Arg.val]; rw [List.append_assoc, List.singleton_append]⟩⟩))
    fun m' hm' => hk m' (split1_bwd_of hm hm')

private theorem ct_callSelDisj
    (hSel : ∀ args m tr Q X, p256ASSelCtSpec args m tr Q X →
      Γ.call "p256_selectznz" [i64, i64, i64, i64] [] args m tr Q X)
    {out cond pa pb : BitVec 64} {H R₁ R₂ R₃ : Mem 64 → Prop}
    [MemSplit (feAny out) H R₁] [MemSplit (feAny pa) R₁ R₂] [MemSplit (feAny pb) R₂ R₃]
    {k : Expr Val (ContG LeakTrace) rs} (hm : H m)
    (hk : ∀ m', H m' → wpGen ObsSem.ct Γ Q X k m' (tr ++ bsslCallSelLeak out pa pb)) :
    wpGen ObsSem.ct Γ Q X (callVoid4K "p256_selectznz" out cond pa pb k) m tr := by
  have hm1 : (feAny out ⋆ feAny pa ⋆ feAny pb ⋆ R₃) m := split3_fwd hm
  exact ct_void_call (P := fun m' => (feAny out ⋆ feAny pa ⋆ feAny pb ⋆ R₃) m')
    (hSel (out, cond, pa, pb, ()) m _ _ _ (Or.inl ⟨R₃, hm1, fun _ h =>
      ⟨h, by rw [List.append_assoc, List.singleton_append]; rfl⟩⟩))
    fun m' hm' => hk m' (split3_bwd_of hm hm')

private theorem ct_callSelAliasA
    (hSel : ∀ args m tr Q X, p256ASSelCtSpec args m tr Q X →
      Γ.call "p256_selectznz" [i64, i64, i64, i64] [] args m tr Q X)
    {cond pa pb : BitVec 64} {H R₁ R₂ : Mem 64 → Prop}
    [MemSplit (feAny pa) H R₁] [MemSplit (feAny pb) R₁ R₂]
    {k : Expr Val (ContG LeakTrace) rs} (hm : H m)
    (hk : ∀ m', H m' → wpGen ObsSem.ct Γ Q X k m' (tr ++ bsslCallSelLeak pa pa pb)) :
    wpGen ObsSem.ct Γ Q X (callVoid4K "p256_selectznz" pa cond pa pb k) m tr := by
  have hm1 : (feAny pa ⋆ feAny pb ⋆ R₂) m := split2_fwd hm
  exact ct_void_call (P := fun m' => (feAny pa ⋆ feAny pb ⋆ R₂) m')
    (hSel (pa, cond, pa, pb, ()) m _ _ _ (Or.inr <| Or.inl ⟨rfl, R₂, hm1, fun _ h =>
      ⟨h, by rw [List.append_assoc, List.singleton_append]; rfl⟩⟩))
    fun m' hm' => hk m' (split2_bwd_of hm hm')

private theorem ct_callSelAliasB
    (hSel : ∀ args m tr Q X, p256ASSelCtSpec args m tr Q X →
      Γ.call "p256_selectznz" [i64, i64, i64, i64] [] args m tr Q X)
    {cond pa pb : BitVec 64} {H R₁ R₂ : Mem 64 → Prop}
    [MemSplit (feAny pa) H R₁] [MemSplit (feAny pb) R₁ R₂]
    {k : Expr Val (ContG LeakTrace) rs} (hm : H m)
    (hk : ∀ m', H m' → wpGen ObsSem.ct Γ Q X k m' (tr ++ bsslCallSelLeak pb pa pb)) :
    wpGen ObsSem.ct Γ Q X (callVoid4K "p256_selectznz" pb cond pa pb k) m tr := by
  have hm1 : (feAny pa ⋆ feAny pb ⋆ R₂) m := split2_fwd hm
  exact ct_void_call (P := fun m' => (feAny pa ⋆ feAny pb ⋆ R₂) m')
    (hSel (pb, cond, pa, pb, ()) m _ _ _ (Or.inr <| Or.inr <| Or.inl ⟨rfl, R₂, hm1, fun _ h =>
      ⟨h, by rw [List.append_assoc, List.singleton_append]; rfl⟩⟩))
    fun m' hm' => hk m' (split2_bwd_of hm hm')

private theorem ct_pointSelectK_disj
    (hSel : ∀ args m tr Q X, p256ASSelCtSpec args m tr Q X →
      Γ.call "p256_selectznz" [i64, i64, i64, i64] [] args m tr Q X)
    {out cond pa pb : BitVec 64} {H R₁ R₂ R₃ : Mem 64 → Prop}
    [MemSplit (jacAny out) H R₁] [MemSplit (jacAny pa) R₁ R₂] [MemSplit (jacAny pb) R₂ R₃]
    {k : Expr Val (ContG LeakTrace) rs} (hm : H m)
    (hk : ∀ m', H m' → wpGen ObsSem.ct Γ Q X k m' (tr ++ bsslPointSelLeak out pa pb)) :
    wpGen ObsSem.ct Γ Q X (pointSelectK out cond pa pb k) m tr := by
  unfold pointSelectK
  have h3 : (jacAny out ⋆ jacAny pa ⋆ jacAny pb ⋆ R₃) m := split3_fwd hm
  rw [jacAny_eq out, jacAny_eq pa, jacAny_eq pb] at h3
  refine ct_callSelDisj hSel h3 fun _ h3 =>
    ct_offsetK out 32#64 _ <| ct_offsetK pa 32#64 _ <| ct_offsetK pb 32#64 _ <|
    ct_callSelDisj hSel h3 fun _ h3 =>
    ct_offsetK out 64#64 _ <| ct_offsetK pa 64#64 _ <| ct_offsetK pb 64#64 _ <|
    ct_callSelDisj hSel h3 fun m' h3 => ?_
  rw [← jacAny_eq out, ← jacAny_eq pa, ← jacAny_eq pb] at h3
  have h := hk m' (split3_bwd_of hm h3)
  dsimp only [bsslPointSelLeak] at h; simpa only [List.append_assoc] using h

private theorem ct_pointSelectK_aliasA
    (hSel : ∀ args m tr Q X, p256ASSelCtSpec args m tr Q X →
      Γ.call "p256_selectznz" [i64, i64, i64, i64] [] args m tr Q X)
    {cond pa pb : BitVec 64} {H R₁ R₂ : Mem 64 → Prop}
    [MemSplit (jacAny pa) H R₁] [MemSplit (jacAny pb) R₁ R₂]
    {k : Expr Val (ContG LeakTrace) rs} (hm : H m)
    (hk : ∀ m', H m' → wpGen ObsSem.ct Γ Q X k m' (tr ++ bsslPointSelLeak pa pa pb)) :
    wpGen ObsSem.ct Γ Q X (pointSelectK pa cond pa pb k) m tr := by
  unfold pointSelectK
  have h2 : (jacAny pa ⋆ jacAny pb ⋆ R₂) m := split2_fwd hm
  rw [jacAny_eq pa, jacAny_eq pb] at h2
  refine ct_callSelAliasA hSel h2 fun _ h2 =>
    ct_offsetK pa 32#64 _ <| ct_offsetK pa 32#64 _ <| ct_offsetK pb 32#64 _ <|
    ct_callSelAliasA hSel h2 fun _ h2 =>
    ct_offsetK pa 64#64 _ <| ct_offsetK pa 64#64 _ <| ct_offsetK pb 64#64 _ <|
    ct_callSelAliasA hSel h2 fun m' h2 => ?_
  rw [← jacAny_eq pa, ← jacAny_eq pb] at h2
  have h := hk m' (split2_bwd_of hm h2)
  dsimp only [bsslPointSelLeak] at h; simpa only [List.append_assoc] using h

end CtPrimitives

private theorem bssl_hMul : ∀ args m tr Q X,
    kitBin5CtSpec (fun p => bsslBinLeak p.1 p.2.1 p.2.2) args m tr Q X →
    p256BsslCtEnv.call "p256_mul" [i64, i64, i64] [] args m tr Q X :=
  fun _ _ _ _ _ h => Or.inr (Or.inl h)

private theorem bssl_hSqr : ∀ args m tr Q X,
    kitUn2CtSpec (fun p => bsslUnLeak p.1 p.2) args m tr Q X →
    p256BsslCtEnv.call "p256_sqr" [i64, i64] [] args m tr Q X :=
  fun _ _ _ _ _ h => Or.inr (Or.inl h)

private theorem bssl_hAdd : ∀ args m tr Q X,
    kitBin5CtSpec (fun p => bsslBinLeak p.1 p.2.1 p.2.2) args m tr Q X →
    p256BsslCtEnv.call "p256_add" [i64, i64, i64] [] args m tr Q X :=
  fun _ _ _ _ _ h => Or.inr (Or.inl h)

private theorem bssl_hSub : ∀ args m tr Q X,
    kitBin5CtSpec (fun p => bsslBinLeak p.1 p.2.1 p.2.2) args m tr Q X →
    p256BsslCtEnv.call "p256_sub" [i64, i64, i64] [] args m tr Q X :=
  fun _ _ _ _ _ h => Or.inr (Or.inl h)

private theorem bssl_hSel : ∀ args m tr Q X, p256ASSelCtSpec args m tr Q X →
    p256BsslCtEnv.call "p256_selectznz" [i64, i64, i64, i64] [] args m tr Q X :=
  fun _ _ _ _ _ h => Or.inr h

section BsslCtCalls
variable {rs : List Ty} {Q : PostG LeakTrace rs} {X : XPostG LeakTrace}
  {m : Mem 64} {tr : LeakTrace}

private theorem ct_callFeSqrN {px n : BitVec 64} {H R : Mem 64 → Prop} [MemSplit (feAny px) H R]
    {k : Expr Val (ContG LeakTrace) rs} (hm : H m)
    (hk : ∀ m', H m' → wpGen ObsSem.ct p256BsslCtEnv Q X k m' (tr ++ bsslFeSqrNCallLeak px n.toNat))
    (hn : 1 ≤ n.toNat := by decide) :
    wpGen ObsSem.ct p256BsslCtEnv Q X (callVoid2ImmK "p256_fe_sqr_n" px n k) m tr := by
  have hm1 : (feAny px ⋆ R) m := split1_fwd hm
  exact ct_void_call (P := fun m' => (feAny px ⋆ R) m')
    (Or.inr ⟨hn, R, hm1, fun _ h =>
      ⟨h, by dsimp only [vals, Arg.val]; rw [List.append_assoc, List.singleton_append]⟩⟩)
    fun m' hm' => hk m' (split1_bwd_of hm hm')

private theorem ct_callFeInvDisj {out pa ws : BitVec 64} {H R₁ R₂ R₃ : Mem 64 → Prop}
    [MemSplit (feAny out) H R₁] [MemSplit (feAny pa) R₁ R₂] [MemSplit (wsMem 6 ws) R₂ R₃]
    {k : Expr Val (ContG LeakTrace) rs} (hm : H m)
    (hk : ∀ m', H m' → wpGen ObsSem.ct p256BsslCtEnv Q X k m' (tr ++ bsslFeInvCallLeak out pa ws)) :
    wpGen ObsSem.ct p256BsslCtEnv Q X (callVoid3K "p256_fe_inv" out pa ws k) m tr := by
  have hm1 : (feAny out ⋆ feAny pa ⋆ wsMem 6 ws ⋆ R₃) m := split3_fwd hm
  exact ct_void_call (P := fun m' => (feAny out ⋆ feAny pa ⋆ wsMem 6 ws ⋆ R₃) m')
    (Or.inr <| Or.inl ⟨R₃, hm1, fun _ h =>
      ⟨h, by dsimp only [vals, Arg.val]; rw [List.append_assoc, List.singleton_append]⟩⟩)
    fun m' hm' => hk m' (split3_bwd_of hm hm')

private theorem ct_callPointDoubleDisj {out pp ws : BitVec 64} {H R₁ R₂ R₃ : Mem 64 → Prop}
    [MemSplit (jacAny out) H R₁] [MemSplit (jacAny pp) R₁ R₂] [MemSplit (wsMem 6 ws) R₂ R₃]
    {k : Expr Val (ContG LeakTrace) rs} (hm : H m)
    (hk : ∀ m', H m' →
      wpGen ObsSem.ct p256BsslCtEnv Q X k m' (tr ++ bsslPointDoubleCallLeak out pp ws)) :
    wpGen ObsSem.ct p256BsslCtEnv Q X (callVoid3K "p256_point_double" out pp ws k) m tr := by
  have hm1 : (jacAny out ⋆ jacAny pp ⋆ wsMem 6 ws ⋆ R₃) m := split3_fwd hm
  exact ct_void_call (P := fun m' => (jacAny out ⋆ jacAny pp ⋆ wsMem 6 ws ⋆ R₃) m')
    (Or.inr <| Or.inl ⟨R₃, hm1, fun _ h =>
      ⟨h, by dsimp only [vals, Arg.val]; rw [List.append_assoc, List.singleton_append]⟩⟩)
    fun m' hm' => hk m' (split3_bwd_of hm hm')

private theorem ct_callPointDoubleAlias {pp ws : BitVec 64} {H R₁ R₂ : Mem 64 → Prop}
    [MemSplit (jacAny pp) H R₁] [MemSplit (wsMem 6 ws) R₁ R₂] {k : Expr Val (ContG LeakTrace) rs}
    (hm : H m)
    (hk : ∀ m', H m' →
      wpGen ObsSem.ct p256BsslCtEnv Q X k m' (tr ++ bsslPointDoubleCallLeak pp pp ws)) :
    wpGen ObsSem.ct p256BsslCtEnv Q X (callVoid3K "p256_point_double" pp pp ws k) m tr := by
  have hm1 : (jacAny pp ⋆ wsMem 6 ws ⋆ R₂) m := split2_fwd hm
  exact ct_void_call (P := fun m' => (jacAny pp ⋆ wsMem 6 ws ⋆ R₂) m')
    (Or.inr <| Or.inr ⟨rfl, R₂, hm1, fun _ h =>
      ⟨h, by dsimp only [vals, Arg.val]; rw [List.append_assoc, List.singleton_append]⟩⟩)
    fun m' hm' => hk m' (split2_bwd_of hm hm')

private theorem ct_callPointAddDisj {out pp pq ws : BitVec 64} {H R₁ R₂ R₃ R₄ : Mem 64 → Prop}
    [MemSplit (jacAny out) H R₁] [MemSplit (jacAny pp) R₁ R₂]
    [MemSplit (jacAny pq) R₂ R₃] [MemSplit (wsMem 12 ws) R₃ R₄]
    {k : Expr Val (ContG LeakTrace) rs} (hm : H m)
    (hk : ∀ m', H m' →
      wpGen ObsSem.ct p256BsslCtEnv Q X k m' (tr ++ bsslPointAddCallLeak out pp pq ws)) :
    wpGen ObsSem.ct p256BsslCtEnv Q X (callVoid4K "p256_point_add" out pp pq ws k) m tr := by
  have hm1 : (jacAny out ⋆ jacAny pp ⋆ jacAny pq ⋆ wsMem 12 ws ⋆ R₄) m := split4_fwd hm
  exact ct_void_call (P := fun m' => (jacAny out ⋆ jacAny pp ⋆ jacAny pq ⋆ wsMem 12 ws ⋆ R₄) m')
    (Or.inr ⟨R₄, hm1, fun _ h =>
      ⟨h, by dsimp only [vals, Arg.val]; rw [List.append_assoc, List.singleton_append]⟩⟩)
    fun m' hm' => hk m' (split4_bwd_of hm hm')

private theorem ct_callBe32SwapDisj {dst src : BitVec 64} {H R₁ R₂ : Mem 64 → Prop}
    [MemSplit (feAny dst) H R₁] [MemSplit (feAny src) R₁ R₂] {k : Expr Val (ContG LeakTrace) rs}
    (hm : H m)
    (hk : ∀ m', H m' →
      wpGen ObsSem.ct p256BsslCtEnv Q X k m'
        (tr ++ (.call "p256_be32_swap" :: p256Be32SwapBodyLeak dst src))) :
    wpGen ObsSem.ct p256BsslCtEnv Q X (callVoid2K "p256_be32_swap" dst src k) m tr := by
  have hm1 : (feAny dst ⋆ feAny src ⋆ R₂) m := split2_fwd hm
  exact ct_void_call (P := fun m' => (feAny dst ⋆ feAny src ⋆ R₂) m')
    (Or.inl <| Or.inl ⟨R₂, hm1, fun _ h =>
      ⟨h, by dsimp only [vals, Arg.val]; rw [List.append_assoc, List.singleton_append]⟩⟩)
    fun m' hm' => hk m' (split2_bwd_of hm hm')

private theorem ct_callBe32SwapFnCt {dst src : BitVec 64} {srcBs : List UInt8}
    {H R₁ R₂ : Mem 64 → Prop}
    [MemSplit (feAny dst) H R₁] [MemSplit (Eq (srcBs.At src)) R₁ R₂]
    {k : Expr Val (ContG LeakTrace) rs} (hs : srcBs.length = 32) (hm : H m)
    (hk : ∀ m', (Eq (srcBs.reverse.At dst) ⋆ Eq (srcBs.At src) ⋆ R₂) m' →
      wpGen ObsSem.ct p256BsslCtEnv Q X k m'
        (tr ++ (.call "p256_be32_swap" :: p256Be32SwapBodyLeak dst src))) :
    wpGen ObsSem.ct p256BsslCtEnv Q X (callVoid2K "p256_be32_swap" dst src k) m tr := by
  have h2 : (feAny dst ⋆ (Eq (srcBs.At src) ⋆ R₂)) m :=
    sep_ac (split2_fwd (A := feAny dst) (B := Eq (srcBs.At src)) hm)
  obtain ⟨old, hold, hm1⟩ := feAny_elim h2
  rw [array64_eq_bytes64_At dst old (by rw [hold]; decide)] at hm1
  have ho : (bytes64 old).length = 32 := by rw [bytes64_length, hold]
  have hmCt : (feAny dst ⋆ feAny src ⋆ R₂) m := by
    have ha := sep_mono_left (P' := feAny dst) (fun _ => eq_At_to_feAny ho) hm1
    have hb : (feAny dst ⋆ (feAny src ⋆ R₂)) m :=
      sep_mono_r (fun _ => sep_mono_left (P' := feAny src) (fun _ => eq_At_to_feAny hs)) ha
    exact sep_ac hb
  exact ct_void_call (Or.inr ⟨fun _ m' => (Eq (srcBs.reverse.At dst) ⋆ Eq (srcBs.At src) ⋆ R₂) m',
    fun _ _ tr' => tr' = (tr ++ [.call "p256_be32_swap"]) ++ p256Be32SwapBodyLeak dst src,
    fun _ _ _ _ => False, fun _ _ _ _ _ => False,
    Or.inl ⟨bytes64 old, srcBs, R₂, ho, hs, sep_ac hm1, fun _ h => h⟩,
    Or.inl ⟨R₂, hmCt, fun _ _ => rfl⟩,
    fun _ m' tr' hm' htr => ⟨hm', by rw [htr, List.append_assoc, List.singleton_append]⟩,
    fun _ _ _ _ _ hf _ => False.elim hf⟩) hk

private theorem ct_callPointOnCurve_true {ppt ws : BitVec 64} {x y : Nat}
    {H R₁ R₂ : Mem 64 → Prop}
    [MemSplit (affMem ppt x y) H R₁] [MemSplit (wsMem 6 ws) R₁ R₂]
    {k : Tup Val [i64] → Expr Val (ContG LeakTrace) rs}
    (honC : p256OnCurveB x y = true) (hm : H m)
    (hk : ∀ m', H m' →
      wpGen ObsSem.ct p256BsslCtEnv Q X (k (1#64, ())) m'
        (tr ++ (.call "p256_point_on_curve" :: p256PointOnCurveBodyLeak ppt ws))) :
    wpGen ObsSem.ct p256BsslCtEnv Q X
      (.call (as := [i64, i64]) (bs := [i64]) "p256_point_on_curve" (.var ppt, .var ws, ()) k)
      m tr := by
  have hm2 : (affMem ppt x y ⋆ wsMem 6 ws ⋆ R₂) m := split2_fwd hm
  have hm2Any : (affAny ppt ⋆ wsMem 6 ws ⋆ R₂) m :=
    sep_ac (sep_mono_left (P' := affAny ppt) (fun _ => bssl_affMem_to_affAny)
      (sep_ac hm2 : (affMem ppt x y ⋆ (wsMem 6 ws ⋆ R₂)) m))
  refine ct_ret1_call (l := p256PointOnCurveBodyLeak ppt ws)
    (P := fun rc m' => rc = 1#64 ∧ (affMem ppt x y ⋆ wsMem 6 ws ⋆ R₂) m')
    (Or.inr ⟨fun r m' => r = (1#64, ()) ∧ (affMem ppt x y ⋆ wsMem 6 ws ⋆ R₂) m',
      fun _ _ tr' => tr' = (tr ++ [.call "p256_point_on_curve"]) ++ p256PointOnCurveBodyLeak ppt ws,
      fun _ _ _ _ => False, fun _ _ _ _ _ => False,
      ⟨x, y, R₂, hm2, fun m' hm' => ⟨by simp [honC], hm'⟩⟩,
      ⟨R₂, hm2Any, fun _ _ _ => rfl⟩,
      fun ⟨rc, ⟨⟩⟩ m' tr' ⟨hrc, hm'⟩ htr =>
        ⟨⟨by simpa using hrc, hm'⟩, by rw [htr, List.append_assoc, List.singleton_append]⟩,
      fun _ _ _ _ _ hf _ => False.elim hf⟩)
    fun rc m' ⟨hrc, hm'⟩ => by subst hrc; exact hk m' (split2_bwd_of hm hm')

private theorem ct_callScalarValid {pscalar : BitVec 64} {H R : Mem 64 → Prop}
    [MemSplit (feAny pscalar) H R] {k : Tup Val [i64] → Expr Val (ContG LeakTrace) rs} (hm : H m)
    (hk : ∀ rc, wpGen ObsSem.ct p256BsslCtEnv Q X (k (rc, ())) m
      (tr ++ (.call "p256_scalar_valid" :: p256ScalarValidBodyLeak pscalar))) :
    wpGen ObsSem.ct p256BsslCtEnv Q X
      (.call (as := [i64]) (bs := [i64]) "p256_scalar_valid" (.var pscalar, ()) k) m tr := by
  have hm1 : (feAny pscalar ⋆ R) m := split1_fwd hm
  exact ct_ret1_call (l := p256ScalarValidBodyLeak pscalar) (P := fun _ m' => m' = m)
    ⟨R, hm1, fun _ =>
      ⟨rfl, by dsimp only [vals, Arg.val]; rw [List.append_assoc, List.singleton_append]⟩⟩
    fun rc m' hm' => by subst hm'; exact hk rc

private theorem ct_callScalarmultChecked {out pscalar ppt ws : BitVec 64}
    {H R₁ R₂ R₃ R₄ : Mem 64 → Prop}
    [MemSplit (affAny out) H R₁] [MemSplit (feAny pscalar) R₁ R₂]
    [MemSplit (affAny ppt) R₂ R₃] [MemSplit (wsMem 22 ws) R₃ R₄]
    {k : Tup Val [i64] → Expr Val (ContG LeakTrace) rs} (hm : H m)
    (hk : ∀ rc m', H m' → wpGen ObsSem.ct p256BsslCtEnv Q X (k (rc, ())) m'
      (tr ++
        (.call "p256_scalarmult_checked" :: p256ScalarmultCheckedBodyLeak out pscalar ppt ws))) :
    wpGen ObsSem.ct p256BsslCtEnv Q X
      (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "p256_scalarmult_checked"
        (.var out, .var pscalar, .var ppt, .var ws, ()) k) m tr := by
  have hm1 : (affAny out ⋆ feAny pscalar ⋆ affAny ppt ⋆ wsMem 22 ws ⋆ R₄) m := split4_fwd hm
  exact ct_ret1_call (l := p256ScalarmultCheckedBodyLeak out pscalar ppt ws)
    (P := fun _ m' => (affAny out ⋆ feAny pscalar ⋆ affAny ppt ⋆ wsMem 22 ws ⋆ R₄) m')
    ⟨R₄, hm1, fun _ _ h =>
      ⟨h, by dsimp only [vals, Arg.val]; rw [List.append_assoc, List.singleton_append]⟩⟩
    fun rc m' hm' => hk rc m' (split4_bwd_of hm hm')

private theorem ct_callMemzeroImm {buf : BitVec 64} {n : Nat} {H R : Mem 64 → Prop}
    [MemSplit (region buf n) H R] {k : Expr Val (ContG LeakTrace) rs}
    (hlt : n < 2 ^ 64) (hm : H m)
    (hk : ∀ m', H m' → wpGen ObsSem.ct p256BsslCtEnv Q X k m'
      (tr ++ (.call "p256_memzero" :: p256MemzeroBodyLeak buf n))) :
    wpGen ObsSem.ct p256BsslCtEnv Q X
      (.call (as := [i64, i64]) (bs := []) "p256_memzero"
        (.var buf, .imm (BitVec.ofNat 64 n), ()) fun _ => k) m tr := by
  have hm1 : (region buf n ⋆ R) m := split1_fwd hm
  exact ct_void_call (l := p256MemzeroBodyLeak buf n) (P := fun m' => (region buf n ⋆ R) m')
    ⟨n, R, hlt, rfl, hm1, fun _ h =>
      ⟨h, by dsimp only [vals, Arg.val]; rw [List.append_assoc, List.singleton_append]⟩⟩
    fun m' hm' => hk m' (split1_bwd_of hm hm')

end BsslCtCalls

/-! ## 4. Exposed Base ECC CT Proofs Under `p256BsslCtEnv` -/

private theorem bsslFeSqrN_ct_ok :
    ∀ args m tr Q X, bsslFeSqrNCtSpec args m tr Q X →
      p256FeSqrN.wpGen ObsSem.ct p256BsslCtEnv args m tr Q X := by
  rintro ⟨px, n, ⟨⟩⟩ m tr Q X ⟨hn, R, hm, hk⟩
  dsimp only [Func.wpGen, p256FeSqrN]
  refine CtKit.wpGen_ct_loop_break_group
    (fun _ m' tr' => (feAny px ⋆ R) m' ∧ tr' = tr ++ bsslFeSqrNBodyLeak px n.toNat)
    (fun r (cnt, ()) m' tr' =>
      r = cnt.toNat ∧ 1 ≤ cnt.toNat ∧ (feAny px ⋆ R) m' ∧
      tr' ++ bsslFeSqrNBodyLeak px cnt.toNat = tr ++ bsslFeSqrNBodyLeak px n.toNat)
    ?_ ?_ ?_
  · rintro _ ⟨⟩ m' tr' ⟨hm', rfl⟩; t_ct_unfold; exact hk m' hm'
  · rintro B L _ ⟨cnt, ⟨⟩⟩ m' tr' hB hL ⟨rfl, hcnt, hm', htr⟩
    dsimp only [Blocks.get]
    refine ct_callUnAlias bssl_hSqr hm' fun m1 hm1 => ?_
    t_ct_unfold; rw [evalBits_ne_bne]
    refine ⟨fun hne => ?_, fun hze => ?_⟩
    · have ⟨hpos, _⟩ := bv_sub1_pos hcnt (bne_iff_ne.mp hne)
      have hstep : bsslFeSqrNBodyLeak px cnt.toNat =
          bsslCall2Leak "p256_sqr" px px ++ [.branch true] ++
          bsslFeSqrNBodyLeak px (cnt.toNat - 1) := by
        obtain ⟨k, hkEq⟩ : ∃ k, cnt.toNat = k + 2 := ⟨cnt.toNat - 2, by omega⟩; rw [hkEq]; rfl
      rw [hne]
      exact hL (cnt - 1#64).toNat (cnt - 1#64, ()) m1 _ (by have := bv_sub1_toNat hcnt; omega)
        ⟨rfl, hpos, hm1, by rw [bv_sub1_toNat hcnt, ← htr, hstep]; simp only [List.append_assoc]⟩
    · have hcnt1 := bv_sub1_eq_one hcnt (bne_eq_false_iff_eq.mp hze)
      have hstep : bsslFeSqrNBodyLeak px cnt.toNat =
          bsslCall2Leak "p256_sqr" px px ++ [.branch false] := by rw [hcnt1]; rfl
      rw [hze]; exact hB () m1 _ ⟨hm1, by rw [← htr, hstep]; simp only [List.append_assoc]⟩
  · intro _ L _ hL; t_ct_unfold; exact hL n.toNat (n, ()) m tr ⟨rfl, hn, hm, rfl⟩

private theorem bsslFeInv_ct_gen {m : Mem 64} {tr : LeakTrace} {Q : PostG LeakTrace []}
    {X : XPostG LeakTrace} {out pa ws : BitVec 64} {R : Mem 64 → Prop}
    (hm : (feAny pa ⋆ wsMem 6 ws ⋆ R) m)
    (hk : ∀ m', (feAny pa ⋆ wsMem 6 ws ⋆ R) m' →
      wpGen ObsSem.ct p256BsslCtEnv Q X (callVoid3K "p256_mul" out (ws + 160#64) pa (.ret ())) m'
        (tr ++ bsslFeInvCoreLeak pa ws)) :
    p256FeInv.wpGen ObsSem.ct p256BsslCtEnv (out, pa, ws, ()) m tr Q X := by
  rw [wsMem_6_eq] at hm
  dsimp only [Func.wpGen, p256FeInv]
  refine ct_offsetK ws 0#64 _ <| ct_offsetK ws 32#64 _ <| ct_offsetK ws 64#64 _ <|
    ct_offsetK ws 96#64 _ <| ct_offsetK ws 128#64 _ <| ct_offsetK ws 160#64 _ ?_
  rw [BitVec.add_zero]
  refine ct_callUnDisj bssl_hSqr hm fun _ hm => ct_callBinDisj bssl_hMul hm fun _ hm =>
    ct_copy4K hm fun _ hm => ct_callFeSqrN hm fun _ hm => ct_callBinDisj bssl_hMul hm fun _ hm =>
    ct_copy4K hm fun _ hm => ct_callFeSqrN hm fun _ hm => ct_callBinDisj bssl_hMul hm fun _ hm =>
    ct_copy4K hm fun _ hm => ct_callFeSqrN hm fun _ hm => ct_callBinDisj bssl_hMul hm fun _ hm =>
    ct_copy4K hm fun _ hm => ct_callFeSqrN hm fun _ hm => ct_callBinDisj bssl_hMul hm fun _ hm =>
    ct_copy4K hm fun _ hm => ct_callFeSqrN hm fun _ hm => ct_callBinAliasA bssl_hMul hm fun _ hm =>
    ct_callFeSqrN hm fun _ hm => ct_callFeSqrN hm fun _ hm =>
    ct_callBinAliasA bssl_hMul hm fun _ hm => ct_callFeSqrN hm fun _ hm =>
    ct_callBinAliasA bssl_hMul hm fun _ hm => ct_callFeSqrN hm fun _ hm =>
    ct_callBinAliasA bssl_hMul hm fun _ hm => ct_callFeSqrN hm fun _ hm =>
    ct_callBinAliasA bssl_hMul hm fun _ hm => ct_callFeSqrN hm fun _ hm =>
    ct_callBinAliasA bssl_hMul hm fun _ hm => ct_callFeSqrN hm fun _ hm =>
    ct_callBinAliasA bssl_hMul hm fun _ hm => ct_callFeSqrN hm fun _ hm => ?_
  refine Eq.ndrec (motive := fun t => wpGen ObsSem.ct p256BsslCtEnv Q X _ _ t)
    (hk _ (by rw [wsMem_6_eq]; exact hm)) ?_
  dsimp only [bsslFeInvCoreLeak]
  simp only [List.append_assoc,
    show (2#64 : BitVec 64).toNat = 2 from rfl, show (4#64 : BitVec 64).toNat = 4 from rfl,
    show (8#64 : BitVec 64).toNat = 8 from rfl, show (16#64 : BitVec 64).toNat = 16 from rfl,
    show (32#64 : BitVec 64).toNat = 32 from rfl, show (96#64 : BitVec 64).toNat = 96 from rfl]

private theorem bsslFeInv_ct_ok :
    ∀ args m tr Q X, bsslFeInvCtSpec args m tr Q X →
      p256FeInv.wpGen ObsSem.ct p256BsslCtEnv args m tr Q X := by
  rintro ⟨out, pa, ws, ⟨⟩⟩ m tr Q X (⟨R, hm, hk⟩ | ⟨rfl, R, hm, hk⟩)
  · refine bsslFeInv_ct_gen (R := feAny out ⋆ R) (sep_ac hm) fun _ hm => ?_
    rw [wsMem_6_eq] at hm
    refine ct_callBinDisj bssl_hMul hm fun _ hm => ?_
    dsimp only [wpGen]
    refine Eq.ndrec (motive := fun t => Q () _ t)
      (hk _ (by rw [wsMem_6_eq]; exact sep_ac hm)) ?_
    dsimp only [bsslFeInvBodyLeak]; simp only [List.append_assoc]
  · refine bsslFeInv_ct_gen hm fun _ hm => ?_
    rw [wsMem_6_eq] at hm
    refine ct_callBinAliasB bssl_hMul hm fun _ hm => ?_
    dsimp only [wpGen]
    refine Eq.ndrec (motive := fun t => Q () _ t) (hk _ (by rw [wsMem_6_eq]; exact hm)) ?_
    dsimp only [bsslFeInvBodyLeak]; simp only [List.append_assoc]

private theorem bsslPointDouble_ct_gen {m : Mem 64} {tr : LeakTrace} {Q : PostG LeakTrace []}
    {X : XPostG LeakTrace} {out pp ws : BitVec 64} {R : Mem 64 → Prop}
    (hm : (jacAny pp ⋆ wsMem 6 ws ⋆ R) m)
    (hk : ∀ m', (jacAny pp ⋆ wsMem 6 ws ⋆ R) m' →
      wpGen ObsSem.ct p256BsslCtEnv Q X
        (copy4K out (ws + 64#64) <| offsetK out 32#64 fun outY =>
          copy4K outY (ws + 128#64) <| offsetK out 64#64 fun outZ =>
            copy4K outZ (ws + 160#64) (.ret ())) m'
        (tr ++ bsslPointDoubleCoreLeak pp ws)) :
    p256PointDouble.wpGen ObsSem.ct p256BsslCtEnv (out, pp, ws, ()) m tr Q X := by
  rw [jacAny_eq pp, wsMem_6_eq] at hm
  dsimp only [Func.wpGen, p256PointDouble]
  refine ct_offsetK pp 0#64 _ <| ct_offsetK pp 32#64 _ <| ct_offsetK pp 64#64 _ <|
    ct_offsetK ws 0#64 _ <| ct_offsetK ws 32#64 _ <| ct_offsetK ws 64#64 _ <|
    ct_offsetK ws 96#64 _ <| ct_offsetK ws 128#64 _ <| ct_offsetK ws 160#64 _ ?_
  rw [BitVec.add_zero, BitVec.add_zero]
  refine ct_callUnDisj bssl_hSqr hm fun _ hm => ct_callUnDisj bssl_hSqr hm fun _ hm =>
    ct_callBinDisj bssl_hMul hm fun _ hm => ct_callBinDisj bssl_hSub hm fun _ hm =>
    ct_callBinDisj bssl_hAdd hm fun _ hm => ct_callBinDisj bssl_hMul hm fun _ hm =>
    ct_callBinSameIn bssl_hAdd hm fun _ hm => ct_callBinAliasA bssl_hAdd hm fun _ hm =>
    ct_callBinSameIn bssl_hAdd hm fun _ hm => ct_callBinAliasAB bssl_hAdd hm fun _ hm =>
    ct_callBinSameIn bssl_hAdd hm fun _ hm => ct_callUnDisj bssl_hSqr hm fun _ hm =>
    ct_callBinAliasA bssl_hSub hm fun _ hm => ct_callBinDisj bssl_hAdd hm fun _ hm =>
    ct_callUnAlias bssl_hSqr hm fun _ hm => ct_callBinAliasA bssl_hSub hm fun _ hm =>
    ct_callBinAliasA bssl_hSub hm fun _ hm => ct_callUnDisj bssl_hSqr hm fun _ hm =>
    ct_callBinAliasAB bssl_hAdd hm fun _ hm => ct_callBinAliasAB bssl_hAdd hm fun _ hm =>
    ct_callBinAliasAB bssl_hAdd hm fun _ hm => ct_callBinAliasA bssl_hSub hm fun _ hm =>
    ct_callBinAliasB bssl_hMul hm fun _ hm => ct_callBinAliasA bssl_hSub hm fun _ hm => ?_
  refine Eq.ndrec (motive := fun t => wpGen ObsSem.ct p256BsslCtEnv Q X _ _ t)
    (hk _ (by rw [jacAny_eq pp, wsMem_6_eq]; exact hm)) ?_
  dsimp only [bsslPointDoubleCoreLeak]; simp only [List.append_assoc]

private theorem bsslPointDouble_ct_ok :
    ∀ args m tr Q X, bsslPointDoubleCtSpec args m tr Q X →
      p256PointDouble.wpGen ObsSem.ct p256BsslCtEnv args m tr Q X := by
  have hcopy : ∀ {m : Mem 64} {tr : LeakTrace} {Q : PostG LeakTrace []} {X : XPostG LeakTrace}
      {out pp ws : BitVec 64} {R : Mem 64 → Prop},
      (jacAny out ⋆ wsMem 6 ws ⋆ R) m →
      (∀ m', (jacAny out ⋆ wsMem 6 ws ⋆ R) m' →
        Q () m' (tr ++ bsslPointDoubleBodyLeak out pp ws)) →
      wpGen ObsSem.ct p256BsslCtEnv Q X
        (copy4K out (ws + 64#64) <| offsetK out 32#64 fun outY =>
          copy4K outY (ws + 128#64) <| offsetK out 64#64 fun outZ =>
            copy4K outZ (ws + 160#64) (.ret ())) m (tr ++ bsslPointDoubleCoreLeak pp ws) := by
    intro m tr Q X out pp ws R hm hk
    rw [jacAny_eq out, wsMem_6_eq] at hm
    refine ct_copy4K hm fun _ hm => ct_offsetK out 32#64 _ <|
      ct_copy4K hm fun _ hm => ct_offsetK out 64#64 _ <| ct_copy4K hm fun _ hm => ?_
    dsimp only [wpGen]
    refine Eq.ndrec (motive := fun t => Q () _ t)
      (hk _ (by rw [jacAny_eq out, wsMem_6_eq]; exact hm)) ?_
    dsimp only [bsslPointDoubleBodyLeak]; simp only [List.append_assoc]
  rintro ⟨out, pp, ws, ⟨⟩⟩ m tr Q X (⟨R, hm, hk⟩ | ⟨rfl, R, hm, hk⟩)
  · exact bsslPointDouble_ct_gen (R := jacAny out ⋆ R) (sep_ac hm) fun _ hm =>
      hcopy (R := jacAny pp ⋆ R) (sep_ac hm) fun m' hm' => hk m' (sep_ac hm')
  · exact bsslPointDouble_ct_gen hm fun _ hm => hcopy hm hk

private theorem bsslPointAdd_ct_ok :
    ∀ args m tr Q X, bsslPointAddCtSpec args m tr Q X →
      p256PointAdd.wpGen ObsSem.ct p256BsslCtEnv args m tr Q X := by
  rintro ⟨out, pp, pq, ws, ⟨⟩⟩ m tr Q X ⟨R, hm, hk⟩
  dsimp only [Func.wpGen, p256PointAdd]
  refine ct_offsetK ws 288#64 _ ?_
  rw [wsMem_12_eq] at hm
  refine ct_callPointDoubleDisj hm fun _ hm => ?_
  rw [jacAny_eq pp, jacAny_eq pq, wsMem_6_eq, jacAny_eq (ws + 192#64)] at hm
  have h224 : (ws + 192#64) + 32#64 = ws + 224#64 := by rw [BitVec.add_assoc]; rfl
  have h256 : (ws + 192#64) + 64#64 = ws + 256#64 := by rw [BitVec.add_assoc]; rfl
  rw [h224, h256] at hm
  refine ct_offsetK pp 0#64 _ <| ct_offsetK pp 32#64 _ <| ct_offsetK pp 64#64 _ <|
    ct_offsetK pq 0#64 _ <| ct_offsetK pq 32#64 _ <| ct_offsetK pq 64#64 _ <|
    ct_offsetK ws 0#64 _ <| ct_offsetK ws 32#64 _ <| ct_offsetK ws 64#64 _ <|
    ct_offsetK ws 96#64 _ <| ct_offsetK ws 128#64 _ <| ct_offsetK ws 160#64 _ <|
    ct_offsetK ws 192#64 _ <| ct_offsetK ws 224#64 _ <| ct_offsetK ws 256#64 _ ?_
  rw [BitVec.add_zero, BitVec.add_zero, BitVec.add_zero]
  refine ct_callUnDisj bssl_hSqr hm fun _ hm => ct_callUnDisj bssl_hSqr hm fun _ hm =>
    ct_callBinDisj bssl_hMul hm fun _ hm => ct_callBinDisj bssl_hMul hm fun _ hm =>
    ct_callBinAliasA bssl_hMul hm fun _ hm => ct_callBinDisj bssl_hMul hm fun _ hm =>
    ct_callBinAliasA bssl_hMul hm fun _ hm => ct_callBinDisj bssl_hMul hm fun _ hm =>
    ct_callBinDisj bssl_hSub hm fun _ hm => ct_callBinDisj bssl_hSub hm fun _ hm => ?_
  refine ct_isZero4K hm fun _ => ct_isZero4K hm fun _ => ?_
  t_ct_unfold
  refine ct_isZero4K hm fun _ => ct_isZero4K hm fun _ => ?_
  refine ct_callUnDisj bssl_hSqr hm fun _ hm => ct_callBinDisj bssl_hMul hm fun _ hm =>
    ct_callBinAliasA bssl_hMul hm fun _ hm => ct_callUnDisj bssl_hSqr hm fun _ hm =>
    ct_callBinDisj bssl_hSub hm fun _ hm => ct_callBinAliasA bssl_hSub hm fun _ hm =>
    ct_callBinAliasA bssl_hSub hm fun _ hm => ct_callBinAliasA bssl_hSub hm fun _ hm =>
    ct_callBinAliasB bssl_hMul hm fun _ hm => ct_callBinAliasA bssl_hMul hm fun _ hm =>
    ct_callBinDisj bssl_hSub hm fun _ hm => ct_callBinDisj bssl_hMul hm fun _ hm =>
    ct_callBinAliasA bssl_hMul hm fun _ hm => ?_
  rw [← h224, ← h256, ← jacAny_eq (ws + 192#64), ← wsMem_6_eq,
    ← jacAny_eq pq, ← jacAny_eq pp] at hm
  refine ct_pointSelectK_aliasA bssl_hSel hm fun _ hm =>
    ct_pointSelectK_aliasA bssl_hSel hm fun _ hm =>
    ct_pointSelectK_disj bssl_hSel hm fun m' hm => ?_
  dsimp only [wpGen]
  refine Eq.ndrec (motive := fun t => Q () m' t) (hk m' (by rw [wsMem_12_eq]; exact hm)) ?_
  dsimp only [bsslPointAddBodyLeak]; simp only [List.append_assoc]

/-! ## 5. DOIT Constant-Time Proofs for All 10 New Hardened Functions -/

private theorem p256PointOnCurve_ct_poly (Γ : WpEnvG LeakTrace)
    (hMul : ∀ args m tr Q X, kitBin5CtSpec (fun p => bsslBinLeak p.1 p.2.1 p.2.2) args m tr Q X →
      Γ.call "p256_mul" [i64, i64, i64] [] args m tr Q X)
    (hSqr : ∀ args m tr Q X, kitUn2CtSpec (fun p => bsslUnLeak p.1 p.2) args m tr Q X →
      Γ.call "p256_sqr" [i64, i64] [] args m tr Q X)
    (hAdd : ∀ args m tr Q X, kitBin5CtSpec (fun p => bsslBinLeak p.1 p.2.1 p.2.2) args m tr Q X →
      Γ.call "p256_add" [i64, i64, i64] [] args m tr Q X)
    (hSub : ∀ args m tr Q X, kitBin5CtSpec (fun p => bsslBinLeak p.1 p.2.1 p.2.2) args m tr Q X →
      Γ.call "p256_sub" [i64, i64, i64] [] args m tr Q X) :
    ∀ args m tr Q X, p256PointOnCurveCtSpec args m tr Q X →
      p256PointOnCurveBody.wpGen ObsSem.ct Γ args m tr Q X := by
  rintro ⟨ppt, ws, ⟨⟩⟩ m tr Q X ⟨R, hm, hk⟩
  rw [affAny_eq ppt, wsMem_6_eq ws] at hm
  dsimp only [Func.wpGen, p256PointOnCurveBody]
  t_ct_unfold
  refine ct_storeConst4K hm fun _ hm => ct_callBinDisj hMul hm fun _ hm =>
    ct_callBinDisj hMul hm fun _ hm => ct_callUnDisj hSqr hm fun _ hm =>
    ct_storeConst4K hm fun _ hm => ct_callBinSameIn hAdd hm fun _ hm =>
    ct_callBinAliasA hAdd hm fun _ hm => ct_callUnDisj hSqr hm fun _ hm =>
    ct_callBinAliasA hSub hm fun _ hm => ct_callBinAliasA hMul hm fun _ hm =>
    ct_storeConst4K hm fun _ hm => ct_callBinAliasA hAdd hm fun _ hm =>
    ct_callBinAliasA hSub hm fun m' hm => ct_isZero4K hm fun rc => ?_
  dsimp only [wpGen, vals, Arg.val]
  refine Eq.ndrec (motive := fun t => Q (rc, ()) m' t)
    (hk rc m' (by rw [affAny_eq ppt, wsMem_6_eq ws]; exact hm)) ?_
  dsimp only [p256PointOnCurveBodyLeak]; simp only [List.append_assoc]

/-- `ObsSem.ct` contract for `p256_point_on_curve(ppt, ws)` (`0` branches). -/
public theorem p256PointOnCurve_ct_ok :
    ∀ args m tr Q X, p256PointOnCurveCtSpec args m tr Q X →
      p256PointOnCurveBody.wpGen ObsSem.ct p256BsslCtEnv args m tr Q X :=
  p256PointOnCurve_ct_poly p256BsslCtEnv bssl_hMul bssl_hSqr bssl_hAdd bssl_hSub

private def field4FnEnv : Env
  | "p256_mul", [.bits 64, .bits 64, .bits 64], [] => p256MulSpec
  | "p256_sqr", [.bits 64, .bits 64], [] => p256SqrSpec
  | "p256_add", [.bits 64, .bits 64, .bits 64], [] => p256AddEccSpec
  | "p256_sub", [.bits 64, .bits 64, .bits 64], [] => p256SubSpec
  | _, _, _ => fun _ _ _ _ => False

private def field4CtEnv : WpEnvG LeakTrace where
  call
    | "p256_mul", [.bits 64, .bits 64, .bits 64], [] => p256BinCtSpec
    | "p256_sqr", [.bits 64, .bits 64], [] => p256UnCtSpec
    | "p256_add", [.bits 64, .bits 64, .bits 64], [] => p256ASBinCtSpec
    | "p256_sub", [.bits 64, .bits 64, .bits 64], [] => p256ASBinCtSpec
    | _, _, _ => fun _ _ _ _ _ => False

private theorem p256PointOnCurve_fnCt_ok :
    ∀ args m tr Q X, specFnCt p256PointOnCurveSpec p256PointOnCurveCtSpec args m tr Q X →
      p256PointOnCurveBody.wpGen ObsSem.ct p256BsslCtEnv args m tr Q X := by
  rintro args m tr Q X ⟨P₁, P₂, E₁, E₂, hf, hc, hQ, hX⟩
  have hwp := p256PointOnCurve_correct field4FnEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
    (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) args m P₁ E₁ hf
  have hct := p256PointOnCurve_ct_poly field4CtEnv (fun _ _ _ _ _ h => h) (fun _ _ _ _ _ h => h)
    (fun _ _ _ _ _ h => h) (fun _ _ _ _ _ h => h) args m tr P₂ E₂ hc
  have hconj := Func.wp_and_ct_conj p256PointOnCurveFn_wf hwp hct
  have hΓ : ∀ f as bs a m' tr' (P : PostG (Unit × LeakTrace) bs) (E : XPostG (Unit × LeakTrace)),
      ((WpEnvG.ofEnv field4FnEnv).Prod field4CtEnv).call f as bs a m' ((), tr') P E →
      p256BsslCtEnv.call f as bs a m' tr' (fun r m'' tr'' => P r m'' ((), tr''))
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
  have hproj := func_wpGen_plain_prod_proj ObsSem.ct_mono hΓ p256PointOnCurveFn_wf hconj
  exact Func.wpGen_conseq ObsSem.ct_mono (fun _ _ _ _ _ _ _ _ h => h) p256PointOnCurveFn_wf
    (fun r m' tr' ⟨x, y⟩ => hQ r m' tr' x y) (fun g cs xs m' tr' ⟨x, y⟩ => hX g cs xs m' tr' x y)
    hproj

/-- SmoothCT `Func.IsCT` contract for `p256_point_on_curve`. -/
public theorem p256PointOnCurve_isCT :
    Func.IsCT (Pub := P256PointOnCurvePub) (Sec := P256PointOnCurveSec)
      p256BsslCtEnv p256PointOnCurveBody
      (fun pub _ => (pub.ppt, pub.ws, ())) (fun _ sec => sec.m)
      (fun pub sec => (affAny pub.ppt ⋆ wsMem 6 pub.ws ⋆ sec.R) sec.m)
      (fun pub => p256PointOnCurveBodyLeak pub.ppt pub.ws) := by
  rintro ⟨ppt, ws⟩ ⟨R, m⟩ tr₀ hm
  exact p256PointOnCurve_ct_ok _ m tr₀ _ _ ⟨R, hm, fun _ _ _ => rfl⟩

/-- Two-run DOIT constant-time noninterference for `p256_point_on_curve`. -/
public theorem p256PointOnCurve_ct_noninterference
    (pub : P256PointOnCurvePub) (s₁ s₂ : P256PointOnCurveSec)
    (h₁ : (affAny pub.ppt ⋆ wsMem 6 pub.ws ⋆ s₁.R) s₁.m)
    (h₂ : (affAny pub.ppt ⋆ wsMem 6 pub.ws ⋆ s₂.R) s₂.m) :
    ∃ L : LeakTrace,
      p256PointOnCurveBody.wpGen ObsSem.ct p256BsslCtEnv (pub.ppt, pub.ws, ())
        s₁.m [] (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) ∧
      p256PointOnCurveBody.wpGen ObsSem.ct p256BsslCtEnv (pub.ppt, pub.ws, ())
        s₂.m [] (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) :=
  Func.ct_noninterference p256PointOnCurve_isCT h₁ h₂

/-- `ObsSem.ct` contract for `p256_scalar_valid(pscalar)` (`0` branches on secret scalar!). -/
public theorem p256ScalarValid_ct_ok (Γ : WpEnvG LeakTrace) :
    ∀ args m tr Q X, p256ScalarValidCtSpec args m tr Q X →
      p256ScalarValidBody.wpGen ObsSem.ct Γ args m tr Q X := by
  rintro ⟨pscalar, ⟨⟩⟩ m tr Q X ⟨R, hm, hk⟩
  dsimp only [Func.wpGen, p256ScalarValidBody]
  refine ct_load4K hm fun _ _ _ _ => ?_; t_ct_unfold; exact hk _

/-- SmoothCT `Func.IsCT` contract for `p256_scalar_valid` (`0` branches on secret scalar `d`!). -/
public theorem p256ScalarValid_isCT :
    Func.IsCT (Pub := P256ScalarValidPub) (Sec := P256ScalarValidSec)
      p256BsslCtEnv p256ScalarValidBody
      (fun pub _ => (pub.pscalar, ())) (fun _ sec => sec.m)
      (fun pub sec => sec.ds.length = 4 ∧ (array64 pub.pscalar sec.ds ⋆ sec.R) sec.m)
      (fun pub => p256ScalarValidBodyLeak pub.pscalar) := by
  rintro ⟨pscalar⟩ ⟨ds, R, m⟩ tr₀ ⟨hds, hm⟩
  exact p256ScalarValid_ct_ok p256BsslCtEnv _ m tr₀ _ _ ⟨R, feAny_intro hds hm, fun _ => rfl⟩

/-- Two-run DOIT constant-time noninterference for `p256_scalar_valid`. -/
public theorem p256ScalarValid_ct_noninterference
    (pub : P256ScalarValidPub) (s₁ s₂ : P256ScalarValidSec)
    (h₁ : s₁.ds.length = 4 ∧ (array64 pub.pscalar s₁.ds ⋆ s₁.R) s₁.m)
    (h₂ : s₂.ds.length = 4 ∧ (array64 pub.pscalar s₂.ds ⋆ s₂.R) s₂.m) :
    ∃ L : LeakTrace,
      p256ScalarValidBody.wpGen ObsSem.ct p256BsslCtEnv (pub.pscalar, ())
        s₁.m [] (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) ∧
      p256ScalarValidBody.wpGen ObsSem.ct p256BsslCtEnv (pub.pscalar, ())
        s₂.m [] (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) :=
  Func.ct_noninterference p256ScalarValid_isCT h₁ h₂

/-- Two-layout `ObsSem.ct` contract (`disjoint ∨ dst = src`) for `p256_be32_swap`. -/
public theorem p256Be32Swap_ct_ok (Γ : WpEnvG LeakTrace) :
    ∀ args m tr Q X, p256Be32SwapCtSpec args m tr Q X →
      p256Be32SwapBody.wpGen ObsSem.ct Γ args m tr Q X := by
  rintro ⟨dst, src, ⟨⟩⟩ m tr Q X hspec
  refine kitUn2Layouts_ct
    (G := fun d s => p256Be32SwapBody.wpGen ObsSem.ct Γ (d, s, ()) m tr Q X)
    (fun d s as out0 _ _ has hout hma hmo hk => ?_) hspec
  obtain ⟨w0, w1, w2, w3, rfl⟩ := list4_bv_eq has
  dsimp only [Func.wpGen, p256Be32SwapBody]
  refine Kit.load4K_ct hma ?_
  t_ct_unfold
  refine Kit.store4K_ct hout hmo fun m' hm' => ?_
  have hk' := hk _ m' rfl hm'
  dsimp only [wpGen, p256Be32SwapBodyLeak, bsslUnLeak, bsslLoad4Leak, bsslStore4Leak] at hk' ⊢
  simpa only [List.append_assoc] using hk'

/-- SmoothCT `Func.IsCT` contract for `p256_be32_swap` (`0` branches, disjoint & in-place). -/
public theorem p256Be32Swap_isCT :
    Func.IsCT (Pub := P256Be32SwapPub) (Sec := P256Be32SwapSec)
      p256BsslCtEnv p256Be32SwapBody
      (fun pub _ => (pub.dst, pub.src, ())) (fun _ sec => sec.m)
      p256Be32SwapValid (fun pub => p256Be32SwapBodyLeak pub.dst pub.src) := by
  rintro ⟨dst, src⟩ ⟨R, m⟩ tr₀ (hm | ⟨heq, hm⟩)
  · exact p256Be32Swap_ct_ok p256BsslCtEnv _ m tr₀ _ _ (Or.inl ⟨R, hm, fun _ _ => rfl⟩)
  · dsimp only at heq hm
    exact p256Be32Swap_ct_ok p256BsslCtEnv _ m tr₀ _ _ (Or.inr ⟨heq, R, hm, fun _ _ => rfl⟩)

/-- Two-run DOIT constant-time noninterference for `p256_be32_swap`. -/
public theorem p256Be32Swap_ct_noninterference
    (pub : P256Be32SwapPub) (s₁ s₂ : P256Be32SwapSec)
    (h₁ : p256Be32SwapValid pub s₁) (h₂ : p256Be32SwapValid pub s₂) :
    ∃ L : LeakTrace,
      p256Be32SwapBody.wpGen ObsSem.ct p256BsslCtEnv (pub.dst, pub.src, ())
        s₁.m [] (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) ∧
      p256Be32SwapBody.wpGen ObsSem.ct p256BsslCtEnv (pub.dst, pub.src, ())
        s₂.m [] (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) :=
  Func.ct_noninterference p256Be32Swap_isCT h₁ h₂

/-- `ObsSem.ct` contract for `p256_memzero(buf, len)` (public length `n`). -/
public theorem p256Memzero_ct_ok (Γ : WpEnvG LeakTrace) :
    ∀ args m tr Q X, p256MemzeroCtSpec args m tr Q X →
      p256MemzeroBody.wpGen ObsSem.ct Γ args m tr Q X := by
  rintro ⟨buf, len, ⟨⟩⟩ m tr Q X ⟨n, R, hlt, rfl, hm, hk⟩
  dsimp only [Func.wpGen, p256MemzeroBody]
  t_ct_unfold; rw [evalBits_eq_beq]
  have hbeq : (BitVec.ofNat 64 n == 0#64) = (n == 0) := by
    apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]
    refine ⟨fun h => ?_, fun h => by subst h; rfl⟩
    have ht := congrArg BitVec.toNat h
    simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] using ht
  rw [hbeq]
  refine ⟨fun h0 => ?_, fun hne => ?_⟩
  · have hn0 : n = 0 := beq_iff_eq.mp h0
    subst hn0; rw [h0]; simpa [p256MemzeroBodyLeak] using hk m hm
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
            tr ++ p256MemzeroBodyLeak buf n := by
          rw [htoNat]; simp [p256MemzeroBodyLeak, hn0, List.append_assoc]
        rw [htr]; exact hk mEnd hmEnd)
      (fun _ _ hL => by t_ct_unfold; exact hL)
      (fun B L i mL trL hi hmL hcont => by
        rw [Blocks.get]; t_ct_unfold; rw [htoNat] at hi
        obtain ⟨hok, hm'⟩ := CtKit.store_region_bits (b := 1) (base := buf) (len := n) (off := i)
          (0#8 : BitVec 8) (by decide) (by omega) (by omega) hmL
        refine ⟨hok, ?_⟩
        exact hcont _ _ hm' rfl)

/-- `ObsSem.ct` contract for `p256_scalarmult_checked(out, pscalar, ppt, ws)` (`0` branches on
secret scalar `d` and output `Z == 0`!). -/
public theorem p256ScalarmultChecked_ct_ok :
    ∀ args m tr Q X, p256ScalarmultCheckedCtSpec args m tr Q X →
      p256ScalarmultCheckedBody.wpGen ObsSem.ct p256BsslCtEnv args m tr Q X := by
  rintro ⟨out, pscalar, ppt, ws, ⟨⟩⟩ m tr₀ Q X ⟨R, hm, hk⟩
  rw [wsMem_22_eq, wsMem_12_eq, wsMem_6_eq, affAny_eq ppt,
    jacAny_eq (ws + 384#64), jacAny_eq (ws + 480#64)] at hm
  dsimp only [Func.wpGen, p256ScalarmultCheckedBody]
  refine ct_load4K hm fun k0 k1 k2 k3 => ?_
  t_ct_unfold
  refine ct_storeConst4K hm fun _ hm => ct_callBinDisj bssl_hMul hm fun _ hm => ?_
  t_ct_unfold
  refine ct_callBinDisj bssl_hMul hm fun _ hm => ct_isZero8K hm fun _ =>
    ct_storeConst4K hm fun _ hm => ct_storeConst4K hm fun _ hm => ?_
  t_ct_unfold
  refine ct_callSelDisj bssl_hSel hm fun _ hm => ct_storeConst4K hm fun _ hm => ?_
  t_ct_unfold
  refine ct_storeConst4K hm fun _ hm => ?_
  t_ct_unfold
  refine ct_storeConst4K hm fun mInit hmInit => ?_
  let FrameCt : Mem 64 → Prop :=
    feAny (ws + 672#64) ⋆ feAny pscalar ⋆ affAny out ⋆ affAny ppt ⋆ R
  let trPre := tr₀ ++ bsslLoad4Leak pscalar ++ bsslStore4Leak (ws + 672#64) ++
    bsslCall3Leak "p256_mul" (ws + 384#64) ppt (ws + 672#64) ++
    bsslCall3Leak "p256_mul" (ws + 384#64 + 32#64) (ppt + 32#64) (ws + 672#64) ++
    bsslLoad4Leak ppt ++ bsslLoad4Leak (ppt + 32#64) ++ bsslStore4Leak (ws + 672#64) ++
    bsslStore4Leak ws ++ bsslCallSelLeak (ws + 384#64 + 64#64) (ws + 672#64) ws ++
    bsslStore4Leak (ws + 480#64) ++ bsslStore4Leak (ws + 480#64 + 32#64) ++
    bsslStore4Leak (ws + 480#64 + 64#64)
  obtain ⟨loopL256, hLoop256⟩ : ∃ l : LeakTrace, l = bsslScalarmultLoopLeak ws 256 := ⟨_, rfl⟩
  refine CtKit.wpGen_ct_loop_break_group
    (fun _ m' tr' =>
      (jacAny (ws + 480#64) ⋆ jacAny (ws + 384#64) ⋆ jacAny (ws + 576#64) ⋆
        wsMem 12 ws ⋆ FrameCt) m' ∧ tr' = trPre ++ loopL256)
    (fun r (rem, ()) m' tr' =>
      r = rem.toNat ∧ 1 ≤ rem.toNat ∧ rem.toNat ≤ 256 ∧
      (jacAny (ws + 480#64) ⋆ jacAny (ws + 384#64) ⋆ jacAny (ws + 576#64) ⋆
        wsMem 12 ws ⋆ FrameCt) m' ∧
      tr' ++ bsslScalarmultLoopLeak ws rem.toNat = trPre ++ loopL256)
    ?_ ?_ ?_
  · rintro _ ⟨⟩ mEpi _ ⟨hm, rfl⟩
    rw [Blocks.get]
    rw [wsMem_12_split6, jacAny_eq (ws + 480#64), jacAny_eq (ws + 576#64)] at hm
    dsimp only [FrameCt] at hm; rw [affAny_eq out] at hm
    refine ct_isZero4K hm fun _ => ?_
    t_ct_unfold
    refine ct_callFeInvDisj hm fun _ hm => ?_
    t_ct_unfold
    refine ct_callUnDisj bssl_hSqr hm fun _ hm => ct_callBinDisj bssl_hMul hm fun _ hm =>
      ct_callBinAliasB bssl_hMul hm fun _ hm => ct_callBinAliasB bssl_hMul hm fun _ hm =>
      ct_storeConst4K hm fun _ hm => ?_
    rw [wsMem_6_eq ws] at hm
    refine ct_callBinDisj bssl_hMul hm fun _ hm => ?_
    t_ct_unfold
    refine ct_callBinDisj bssl_hMul hm fun _ hm => ?_
    t_ct_unfold
    refine ct_storeConst4K hm fun _ hm => ct_callSelDisj bssl_hSel hm fun _ hm => ?_
    t_ct_unfold
    refine ct_callSelDisj bssl_hSel hm fun mEnd hmEnd => ?_
    dsimp only [wpGen, vals, Arg.val]
    have hmPost : (affAny out ⋆ feAny pscalar ⋆ affAny ppt ⋆ wsMem 22 ws ⋆ R) mEnd := by
      rw [wsMem_22_eq, wsMem_12_split6, wsMem_6_eq, affAny_eq out,
        jacAny_eq (ws + 480#64), jacAny_eq (ws + 576#64)]
      framecalc using hmEnd
    refine Eq.ndrec (motive := fun t => Q (_, ()) mEnd t) (hk _ mEnd hmPost) ?_
    dsimp only [p256ScalarmultCheckedBodyLeak, trPre]
    rw [← hLoop256]
    generalize bsslFeInvCallLeak (ws + 576#64) (ws + 480#64 + 64#64) ws = invL
    simp only [List.append_assoc]
  · rintro B L _ ⟨rem, ⟨⟩⟩ mCur trCur hB hL ⟨rfl, hrem1, hrem256, hmCur, htr⟩
    rw [Blocks.get, CtKit.wpGen_ct_let]
    dsimp only [Op.wp, OpCode.wp, vals, Arg.val, lift2]
    refine ⟨rfl, ?_⟩
    refine ct_extractBit4K k0 k1 k2 k3 (rem - 1#64) fun _ => ?_
    rw [wsMem_12_split6] at hmCur
    refine ct_callPointDoubleAlias hmCur fun m1 hm1 => ?_
    rw [← wsMem_12_split6] at hm1
    refine ct_callPointAddDisj hm1 fun m2 hm2 =>
      ct_pointSelectK_aliasA bssl_hSel hm2 fun m3 hm3 => ?_
    t_ct_unfold; rw [evalBits_ne_bne]
    refine ⟨fun hne => ?_, fun hze => ?_⟩
    · have ⟨hpos, _⟩ := bv_sub1_pos hrem1 (bne_iff_ne.mp hne)
      have hcnt1 := bv_sub1_toNat hrem1
      have hstep : bsslScalarmultLoopLeak ws rem.toNat =
          bsslPointDoubleCallLeak (ws + 480#64) (ws + 480#64) ws ++
          bsslPointAddCallLeak (ws + 576#64) (ws + 480#64) (ws + 384#64) ws ++
          bsslPointSelLeak (ws + 480#64) (ws + 480#64) (ws + 576#64) ++ [.branch true] ++
          bsslScalarmultLoopLeak ws (rem.toNat - 1) := by
        obtain ⟨k, hkEq⟩ : ∃ k, rem.toNat = k + 2 := ⟨rem.toNat - 2, by omega⟩; rw [hkEq]; rfl
      rw [hne]
      have htrNext :
          (trCur ++ bsslPointDoubleCallLeak (ws + 480#64) (ws + 480#64) ws ++
            bsslPointAddCallLeak (ws + 576#64) (ws + 480#64) (ws + 384#64) ws ++
            bsslPointSelLeak (ws + 480#64) (ws + 480#64) (ws + 576#64) ++ [.branch true]) ++
          bsslScalarmultLoopLeak ws (rem - 1#64).toNat = trPre ++ loopL256 := by
        rw [hcnt1, ← htr, hstep]; simp only [List.append_assoc]
      exact hL (rem - 1#64).toNat (rem - 1#64, ()) m3 _ (by omega)
        ⟨rfl, hpos, by omega, hm3, htrNext⟩
    · have hcnt1 := bv_sub1_eq_one hrem1 (bne_eq_false_iff_eq.mp hze)
      have hstep : bsslScalarmultLoopLeak ws rem.toNat =
          bsslPointDoubleCallLeak (ws + 480#64) (ws + 480#64) ws ++
          bsslPointAddCallLeak (ws + 576#64) (ws + 480#64) (ws + 384#64) ws ++
          bsslPointSelLeak (ws + 480#64) (ws + 480#64) (ws + 576#64) ++ [.branch false] := by
        rw [hcnt1]; rfl
      rw [hze]
      have htrDone :
          trCur ++ bsslPointDoubleCallLeak (ws + 480#64) (ws + 480#64) ws ++
            bsslPointAddCallLeak (ws + 576#64) (ws + 480#64) (ws + 384#64) ws ++
            bsslPointSelLeak (ws + 480#64) (ws + 480#64) (ws + 576#64) ++ [.branch false] =
          trPre ++ loopL256 := by
        rw [← htr, hstep]; simp only [List.append_assoc]
      exact hB () m3 _ ⟨hm3, htrDone⟩
  · intro _ L _ hL; t_ct_unfold
    refine hL 256 (256#64, ()) mInit _ ⟨rfl, by decide, by decide, ?_, ?_⟩
    · dsimp only [FrameCt]
      rw [wsMem_12_eq, wsMem_6_eq, affAny_eq ppt,
        jacAny_eq (ws + 384#64), jacAny_eq (ws + 480#64)]
      framecalc using hmInit
    · rw [hLoop256]
      congr 1

/-- SmoothCT `Func.IsCT` contract for `p256_scalarmult_checked` (`0` branches on secret scalar
`d` AND output `Z == 0`!). -/
public theorem p256ScalarmultChecked_isCT :
    Func.IsCT (Pub := P256ScalarmultPub) (Sec := P256ScalarmultSec)
      p256BsslCtEnv p256ScalarmultCheckedBody
      (fun pub _ => (pub.out, pub.pscalar, pub.ppt, pub.ws, ()))
      (fun _ sec => sec.m)
      (fun pub sec =>
        sec.ks.length = 4 ∧
        (affAny pub.out ⋆ array64 pub.pscalar sec.ks ⋆ affAny pub.ppt ⋆
          wsMem 22 pub.ws ⋆ sec.R) sec.m)
      (fun pub => p256ScalarmultCheckedBodyLeak pub.out pub.pscalar pub.ppt pub.ws) := by
  rintro ⟨out, pscalar, ppt, ws⟩ ⟨ks, R, m⟩ tr₀ ⟨hks, hm⟩
  have hm1 : (affAny out ⋆ feAny pscalar ⋆ affAny ppt ⋆ wsMem 22 ws ⋆ R) m :=
    sep_ac (feAny_intro hks (split1_fwd (A := array64 pscalar ks) hm))
  exact p256ScalarmultChecked_ct_ok _ m tr₀ _ _ ⟨R, hm1, fun _ _ _ => rfl⟩

/-- Two-run DOIT constant-time noninterference for `p256_scalarmult_checked`. -/
public theorem p256ScalarmultChecked_ct_noninterference
    (pub : P256ScalarmultPub) (s₁ s₂ : P256ScalarmultSec)
    (h₁ : s₁.ks.length = 4 ∧
      (affAny pub.out ⋆ array64 pub.pscalar s₁.ks ⋆ affAny pub.ppt ⋆
        wsMem 22 pub.ws ⋆ s₁.R) s₁.m)
    (h₂ : s₂.ks.length = 4 ∧
      (affAny pub.out ⋆ array64 pub.pscalar s₂.ks ⋆ affAny pub.ppt ⋆
        wsMem 22 pub.ws ⋆ s₂.R) s₂.m) :
    ∃ L : LeakTrace,
      p256ScalarmultCheckedBody.wpGen ObsSem.ct p256BsslCtEnv
        (pub.out, pub.pscalar, pub.ppt, pub.ws, ())
        s₁.m [] (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) ∧
      p256ScalarmultCheckedBody.wpGen ObsSem.ct p256BsslCtEnv
        (pub.out, pub.pscalar, pub.ppt, pub.ws, ())
        s₂.m [] (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) :=
  Func.ct_noninterference p256ScalarmultChecked_isCT h₁ h₂

/-- `ObsSem.ct` contract for `p256_scalarmult_bytes_checked` on valid public peer points. -/
public theorem p256ScalarmultBytesChecked_ct_ok :
    ∀ args m tr Q X, p256ScalarmultBytesCheckedCtSpec args m tr Q X →
      p256ScalarmultBytesCheckedBody.wpGen ObsSem.ct p256BsslCtEnv args m tr Q X := by
  rintro ⟨pscalar, slen, ppt, plen, pout, olen, ⟨⟩⟩ m tr Q X ⟨rfl, rfl, rfl, x, y, R, honC, hm, hk⟩
  dsimp only [Func.wpGen, p256ScalarmultBytesCheckedBody]
  t_ct_unfold; ct_branch_true
  rw [affMem_eq ppt] at hm
  refine ct_load4K_feMem (v := x) hm fun x0 x1 x2 x3 hvx hltx =>
    ct_ltP256K_true (hvx.symm ▸ hltx) ?_
  t_ct_unfold
  refine ct_load4K_feMem (v := y) hm fun y0 y1 y2 y3 hvy hlty =>
    ct_ltP256K_true (hvy.symm ▸ hlty) ?_
  t_ct_unfold; ct_branch_true
  rw [← affMem_eq ppt, bssl_wsMem_24_split22_ct, bssl_wsMem_22_split6_ct (pout + 64#64)] at hm
  refine ct_callPointOnCurve_true honC hm fun m1 hm1 => ?_
  t_ct_unfold; ct_branch_true
  rw [← bssl_wsMem_22_split6_ct (pout + 64#64)] at hm1
  have hm1A : (affAny ppt ⋆ feAny pscalar ⋆ affAny pout ⋆ wsMem 22 (pout + 64#64) ⋆ R) m1 :=
    sep_ac (sep_mono_left (P' := affAny ppt) (fun _ => bssl_affMem_to_affAny)
      (split1_fwd (A := affMem ppt x y) hm1))
  refine ct_callScalarValid hm1A fun _ => ct_callScalarmultChecked hm1A fun _ m2 hm2 => ?_
  t_ct_unfold
  rw [wsMem, affAny_eq pout] at hm2
  refine ct_storeConst4K hm2 fun _ hm => ct_callSelAliasB bssl_hSel hm fun _ hm => ?_
  t_ct_unfold
  refine ct_callSelAliasB bssl_hSel hm fun m3 hm3 => ?_
  rw [← affAny_eq pout, ← wsMem] at hm3
  have hm3Ws : (region (pout + 64#64) 704 ⋆ affAny pout ⋆ feAny pscalar ⋆ affAny ppt ⋆ R) m3 :=
    sep_ac (sep_mono_left (P' := region (pout + 64#64) 704)
      (fun _ h => bssl_wsMem_to_region (n := 22) (by decide) h)
      (split1_fwd (A := wsMem 22 (pout + 64#64)) hm3))
  refine ct_callMemzeroImm (n := 704) (by decide) hm3Ws fun m4 hm4 => ?_
  dsimp only [wpGen, vals, Arg.val]
  have hm4Post : (feAny pscalar ⋆ affAny ppt ⋆ region pout 768 ⋆ R) m4 := by
    have h64 : (region pout 64 ⋆ region (pout + 64#64) 704 ⋆
        feAny pscalar ⋆ affAny ppt ⋆ R) m4 := by
      have h2 : (wsMem 2 pout ⋆
          (region (pout + 64#64) 704 ⋆ feAny pscalar ⋆ affAny ppt ⋆ R)) m4 := by
        simp only [wsMem, sep_emp, ← affAny_eq]; exact sep_ac hm4
      exact sep_ac (sep_mono_left (P' := region pout 64)
        (fun _ h => bssl_wsMem_to_region (n := 2) (by decide) h) h2)
    have h768 : ((region pout 64 ⋆ region (pout + BitVec.ofNat 64 64) 704) ⋆
        (feAny pscalar ⋆ affAny ppt ⋆ R)) m4 := sep_ac h64
    rw [region_merge_eq (n := 768) rfl (by decide)] at h768; exact sep_ac h768
  refine Eq.ndrec (motive := fun t => Q (_, ()) m4 t) (hk _ m4 hm4Post) ?_
  dsimp only [p256ScalarmultBytesCheckedBodyLeak]
  generalize p256ScalarmultCheckedBodyLeak pout pscalar ppt (pout + 64#64) = smL
  generalize p256MemzeroBodyLeak (pout + 64#64) 704 = mzL
  simp only [List.append_assoc, List.cons_append, List.nil_append]

/-- SmoothCT `Func.IsCT` contract for `p256_scalarmult_bytes_checked` on valid public peer points:
observable leakage trace is 100% independent of secret scalar `sBs` (valid or invalid!) and
whether output is infinity! -/
public theorem p256ScalarmultBytesChecked_isCT :
    Func.IsCT (Pub := P256BytesCheckedPub) (Sec := P256BytesCheckedSec)
      p256BsslCtEnv p256ScalarmultBytesCheckedBody
      (fun pub _ => (pub.pscalar, 32#64, pub.ppt, 64#64, pub.pout, 768#64, ()))
      (fun _ sec => sec.m) p256BytesCheckedValid
      (fun pub => p256ScalarmultBytesCheckedBodyLeak pub.pscalar pub.ppt pub.pout) := by
  rintro ⟨pscalar, ppt, pout, ptBs⟩ ⟨sBs, out0, R, m⟩ tr₀ ⟨hs32, hp64, ho768, honC, hm⟩
  dsimp only at hs32 hp64 ho768 honC hm
  have ⟨hxLt, hyLt, _⟩ := (p256OnCurveB_iff_onCurve _ _).mp honC
  have hm0 : (Eq (sBs.At pscalar) ⋆ (Eq (ptBs.At ppt) ⋆ Eq (out0.At pout) ⋆ R)) m := sep_ac hm
  have h1 : (feAny pscalar ⋆ (Eq (ptBs.At ppt) ⋆ Eq (out0.At pout) ⋆ R)) m :=
    sep_mono_left (P' := feAny pscalar) (fun _ => eq_At_to_feAny hs32) hm0
  have h1' : (Eq (out0.At pout) ⋆ (feAny pscalar ⋆ Eq (ptBs.At ppt) ⋆ R)) m := sep_ac h1
  have h2 : (wsMem 24 pout ⋆ (feAny pscalar ⋆ Eq (ptBs.At ppt) ⋆ R)) m :=
    sep_mono_left (P' := wsMem 24 pout)
      (fun _ => eq_At_to_wsMem 24 pout out0 (by omega) (by decide))
      h1'
  have hptSplit := eq_At_64_split (p := ppt) hp64
  have hxVal := limbsVal_decodeLimbs64_32 (bs := ptBs.take 32) (List.length_take_of_le (by omega))
  have hyVal := limbsVal_decodeLimbs64_32 (bs := ptBs.drop 32) (by rw [List.length_drop, hp64])
  rw [hptSplit] at h2
  have h3 : (feAny pscalar ⋆ affMem ppt (littleEndian (ptBs.take 32))
      (littleEndian (ptBs.drop 32)) ⋆ wsMem 24 pout ⋆ R) m :=
    sep_ac (sep_mono_left (fun _ => Std.ExtHashMap.sep_mono
      (P' := feMem ppt (littleEndian (ptBs.take 32)))
      (Q' := feMem (ppt + 32#64) (littleEndian (ptBs.drop 32)))
      (fun _ hx => ⟨_, decodeLimbs64_length 4 _, hxVal, hxLt, hx⟩)
      (fun _ hy => ⟨_, decodeLimbs64_length 4 _, hyVal, hyLt, hy⟩))
      (sep_ac h2 : ((array64 ppt _ ⋆ array64 (ppt + 32#64) _) ⋆
        (wsMem 24 pout ⋆ feAny pscalar ⋆ R)) m))
  exact p256ScalarmultBytesChecked_ct_ok _ m tr₀ _ _
    ⟨rfl, rfl, rfl, _, _, R, honC, h3, fun _ _ _ => rfl⟩

/-- Two-run DOIT constant-time noninterference for `p256_scalarmult_bytes_checked`. -/
public theorem p256ScalarmultBytesChecked_ct_noninterference
    (pub : P256BytesCheckedPub) (s₁ s₂ : P256BytesCheckedSec)
    (h₁ : p256BytesCheckedValid pub s₁) (h₂ : p256BytesCheckedValid pub s₂) :
    ∃ L : LeakTrace,
      p256ScalarmultBytesCheckedBody.wpGen ObsSem.ct p256BsslCtEnv
        (pub.pscalar, 32#64, pub.ppt, 64#64, pub.pout, 768#64, ())
        s₁.m [] (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) ∧
      p256ScalarmultBytesCheckedBody.wpGen ObsSem.ct p256BsslCtEnv
        (pub.pscalar, 32#64, pub.ppt, 64#64, pub.pout, 768#64, ())
        s₂.m [] (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) :=
  Func.ct_noninterference p256ScalarmultBytesChecked_isCT h₁ h₂

private theorem bssl_sec1_unpack_some {peerBs : List UInt8}
    (h : (sec1DecodeUncompressed peerBs).isSome = true) :
    peerBs.length = 65 ∧ peerBs[0]? = some 0x04 ∧
    p256OnCurveB (bigEndian32 ((peerBs.drop 1).take 32)) (bigEndian32 (peerBs.drop 33)) = true := by
  unfold sec1DecodeUncompressed at h
  by_cases h1 : (peerBs.length == 65 && peerBs[0]? == some 0x04) = true
  · simp only [h1, ↓reduceIte] at h
    have ⟨h65, h04⟩ := Bool.and_eq_true _ _ |>.mp h1
    refine ⟨beq_iff_eq.mp h65, beq_iff_eq.mp h04, ?_⟩
    by_cases hc : p256OnCurveB (bigEndian32 ((peerBs.drop 1).take 32))
        (bigEndian32 (peerBs.drop 33)) = true
    · exact hc
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h; cases h
  · simp [h1] at h

/-- `ObsSem.ct` contract for `p256_ecdh_sec1_ws` on valid public SEC1 peer keys (`0` branches on
secret scalar `d` and output `Z == 0`!). -/
public theorem p256EcdhSec1Ws_ct_ok :
    ∀ args m tr Q X, p256EcdhSec1WsCtSpec args m tr Q X →
      p256EcdhSec1WsBody.wpGen ObsSem.ct p256BsslCtEnv args m tr Q X := by
  rintro ⟨pout, pscalar, ppeer, ws, ⟨⟩⟩ m tr Q X ⟨peerBs, R, hdec, hm, hk⟩
  obtain ⟨hp65, htagOpt, honC⟩ := bssl_sec1_unpack_some hdec
  have ⟨hxLt, hyLt, _⟩ := (p256OnCurveB_iff_onCurve _ _).mp honC
  have htag04 : peerBs[0]'(by omega) = 0x04 := by
    rw [List.getElem?_eq_getElem (by omega)] at htagOpt; exact Option.some.inj htagOpt
  dsimp only [Func.wpGen, p256EcdhSec1WsBody]
  t_ct_unfold
  have hloadTag : loadVal m i8 ppeer = some 4#8 := by
    have h := loadu8_At (i := 0) (base := ppeer) (bs := peerBs) (by omega) (by omega)
      (split1_fwd (A := Eq (peerBs.At ppeer)) hm)
    simpa [htag04] using h
  refine ⟨4#8, hloadTag, ?_⟩
  ct_branch_true
  have h736 : (ws + 704#64) + 32#64 = ws + 736#64 := by rw [BitVec.add_assoc]; rfl
  have h832 : (ws + 800#64) + 32#64 = ws + 832#64 := by rw [BitVec.add_assoc]; rfl
  let pxBE := (peerBs.drop 1).take 32
  let pyBE := peerBs.drop 33
  have hpxLen : pxBE.length = 32 := by simp [pxBE, hp65]
  have hpyLen : pyBE.length = 32 := by simp [pyBE, hp65]
  have hPeerSplit : Eq (peerBs.At ppeer) =
      (Eq ([peerBs[0]'(by omega)].At ppeer) ⋆ Eq (pxBE.At (ppeer + 1#64)) ⋆
        Eq (pyBE.At (ppeer + 33#64))) := by
    have hdecomp : peerBs = [peerBs[0]'(by omega)] ++ (pxBE ++ pyBE) := by
      have ht1 : peerBs.take 1 = [peerBs[0]'(by omega)] := by
        rcases peerBs with _ | ⟨b0, rest⟩
        · simp at hp65
        · rfl
      conv => lhs; rw [← List.take_append_drop 1 peerBs, ht1,
        ← List.take_append_drop 32 (peerBs.drop 1), List.drop_drop]
    conv => lhs; rw [hdecomp]
    rw [Mem.At_append_sep _ _ ppeer (by simp [hpxLen, hpyLen]), List.length_singleton,
      Mem.At_append_sep _ _ (ppeer + BitVec.ofNat 64 1) (by rw [hpxLen, hpyLen]; decide), hpxLen,
      BitVec.add_assoc, show (BitVec.ofNat 64 1 : BitVec 64) = 1#64 from rfl,
      show (1#64 : BitVec 64) + BitVec.ofNat 64 32 = 33#64 from rfl, sep_assoc]
  have hmWs : (wsMem 22 ws ⋆ feAny (ws + 704#64) ⋆ feAny (ws + 736#64) ⋆
      feAny (ws + 768#64) ⋆ feAny (ws + 800#64) ⋆ feAny (ws + 832#64) ⋆
      feAny (ws + 864#64) ⋆ feAny pout ⋆ feAny pscalar ⋆ Eq (peerBs.At ppeer) ⋆ R) m := by
    have h1 := sep_mono_left (P' := wsMem 28 ws)
      (fun _ => bssl_region_to_wsMem (n := 28) (by decide))
      (split1_fwd (A := region ws 896) hm)
    rw [bssl_wsMem_28_eq_ct] at h1; exact sep_ac h1
  rw [hPeerSplit] at hmWs
  refine ct_callBe32SwapFnCt hpxLen hmWs fun m1 hm1 =>
    ct_callBe32SwapFnCt hpyLen hm1 fun m2 hm2 => ?_
  have hm2Back : (feMem (ws + 704#64) (bigEndian32 pxBE) ⋆
      feMem (ws + 736#64) (bigEndian32 pyBE) ⋆ Eq (peerBs.At ppeer) ⋆
      wsMem 22 ws ⋆ feAny (ws + 768#64) ⋆ feAny (ws + 800#64) ⋆
      feAny (ws + 832#64) ⋆ feAny (ws + 864#64) ⋆ feAny pout ⋆ feAny pscalar ⋆ R) m2 := by
    have hP : ((Eq ([peerBs[0]'(by omega)].At ppeer) ⋆ Eq (pxBE.At (ppeer + 1#64)) ⋆
        Eq (pyBE.At (ppeer + 33#64))) ⋆
        (Eq (pxBE.reverse.At (ws + 704#64)) ⋆ Eq (pyBE.reverse.At (ws + 736#64)) ⋆
          wsMem 22 ws ⋆ feAny (ws + 768#64) ⋆ feAny (ws + 800#64) ⋆ feAny (ws + 832#64) ⋆
          feAny (ws + 864#64) ⋆ feAny pout ⋆ feAny pscalar ⋆ R)) m2 := sep_ac hm2
    rw [← hPeerSplit] at hP
    have h1 := sep_mono_left (P' := feMem (ws + 704#64) (bigEndian32 pxBE)) (fun _ h => by
      rw [eq_At_to_array64_n 4 (by decide) (by simp [hpxLen] : pxBE.reverse.length = 32)] at h
      exact ⟨decodeLimbs64 4 pxBE.reverse, decodeLimbs64_length 4 _,
        limbsVal_decodeLimbs64_32 (by simp [hpxLen]), hxLt, h⟩)
      (split1_fwd (A := Eq (pxBE.reverse.At (ws + 704#64))) hP)
    have h2 := sep_mono_left (P' := feMem (ws + 736#64) (bigEndian32 pyBE)) (fun _ h => by
      rw [eq_At_to_array64_n 4 (by decide) (by simp [hpyLen] : pyBE.reverse.length = 32)] at h
      exact ⟨decodeLimbs64 4 pyBE.reverse, decodeLimbs64_length 4 _,
        limbsVal_decodeLimbs64_32 (by simp [hpyLen]), hyLt, h⟩)
      (split1_fwd (A := Eq (pyBE.reverse.At (ws + 736#64))) h1)
    exact sep_ac h2
  refine ct_load4K_feMem (v := bigEndian32 pxBE) hm2Back fun x0 x1 x2 x3 hvx hltx =>
    ct_ltP256K_true (hvx.symm ▸ hltx) <|
    ct_load4K_feMem (v := bigEndian32 pyBE) hm2Back fun y0 y1 y2 y3 hvy hlty =>
    ct_ltP256K_true (hvy.symm ▸ hlty) ?_
  t_ct_unfold; ct_branch_true
  have hmOnC : (affMem (ws + 704#64) (bigEndian32 pxBE) (bigEndian32 pyBE) ⋆ wsMem 6 ws ⋆
      wsMem 16 (ws + 192#64) ⋆ feAny (ws + 768#64) ⋆ feAny (ws + 800#64) ⋆
      feAny (ws + 832#64) ⋆ feAny (ws + 864#64) ⋆ feAny pout ⋆ feAny pscalar ⋆
      Eq (peerBs.At ppeer) ⋆ R) m2 := by
    rw [affMem_eq, h736]; rw [bssl_wsMem_22_split6_ct ws] at hm2Back; exact sep_ac hm2Back
  refine ct_callPointOnCurve_true honC hmOnC fun m3 hm3 => ?_
  t_ct_unfold; ct_branch_true
  have hm3W : (affAny (ws + 704#64) ⋆ wsMem 22 ws ⋆ feAny (ws + 768#64) ⋆ affAny (ws + 800#64) ⋆
      feAny (ws + 864#64) ⋆ feAny pout ⋆ feAny pscalar ⋆ Eq (peerBs.At ppeer) ⋆ R) m3 := by
    have hA := sep_mono_left (P' := affAny (ws + 704#64)) (fun _ => bssl_affMem_to_affAny)
      (split1_fwd (A := affMem (ws + 704#64) (bigEndian32 pxBE) (bigEndian32 pyBE)) hm3)
    rw [bssl_wsMem_22_split6_ct ws, affAny_eq (ws + 800#64), h832]; exact sep_ac hA
  refine ct_callBe32SwapDisj hm3W fun m4 hm4 =>
    ct_callScalarValid hm4 fun _ =>
    ct_callScalarmultChecked hm4 fun _ m5 hm5 => ?_
  t_ct_unfold
  rw [affAny_eq (ws + 800#64), h832] at hm5
  refine ct_callBe32SwapDisj hm5 fun m6 hm6 =>
    ct_storeConst4K hm6 fun _ hm =>
    ct_callSelDisj bssl_hSel hm fun m7 hm7 => ?_
  dsimp only [wpGen, vals, Arg.val]
  have hm7Post : (feAny pout ⋆ feAny pscalar ⋆ Eq (peerBs.At ppeer) ⋆ region ws 896 ⋆ R) m7 := by
    have h28 : (wsMem 28 ws ⋆ (feAny pout ⋆ feAny pscalar ⋆ Eq (peerBs.At ppeer) ⋆ R)) m7 := by
      rw [bssl_wsMem_28_eq_ct]; rw [affAny_eq (ws + 704#64), h736] at hm7; exact sep_ac hm7
    exact sep_ac (sep_mono_left (P' := region ws 896)
      (fun _ => bssl_wsMem_to_region (n := 28) (by decide)) h28)
  refine Eq.ndrec (motive := fun t => Q (_, ()) m7 t) (hk _ m7 hm7Post) ?_
  dsimp only [p256EcdhSec1WsBodyLeak]
  generalize p256ScalarmultCheckedBodyLeak (ws + 800#64) (ws + 768#64) (ws + 704#64) ws = smL
  simp only [List.append_assoc, List.cons_append, List.nil_append]

/-- SmoothCT `Func.IsCT` contract for `p256_ecdh_sec1_ws` on valid public SEC1 peer keys. -/
public theorem p256EcdhSec1Ws_isCT :
    Func.IsCT (Pub := P256EcdhSec1WsPub) (Sec := P256EcdhSec1WsSec)
      p256BsslCtEnv p256EcdhSec1WsBody
      (fun pub _ => (pub.pout, pub.pscalar, pub.ppeer, pub.ws, ()))
      (fun _ sec => sec.m) p256EcdhSec1WsValid
      (fun pub => p256EcdhSec1WsBodyLeak pub.pout pub.pscalar pub.ppeer pub.ws) := by
  rintro ⟨pout, pscalar, ppeer, ws, peerBs⟩ ⟨sBs, R, m⟩ tr₀ ⟨hs32, hdec, hm⟩
  dsimp only at hs32 hdec hm
  have hm' : (feAny pout ⋆ feAny pscalar ⋆ Eq (peerBs.At ppeer) ⋆ region ws 896 ⋆ R) m :=
    sep_ac (sep_mono_left (P' := feAny pscalar) (fun _ => eq_At_to_feAny hs32)
      (split1_fwd (A := Eq (sBs.At pscalar)) hm))
  exact p256EcdhSec1Ws_ct_ok _ m tr₀ _ _ ⟨peerBs, R, hdec, hm', fun _ _ _ => rfl⟩

/-- Two-run DOIT constant-time noninterference for `p256_ecdh_sec1_ws`. -/
public theorem p256EcdhSec1Ws_ct_noninterference
    (pub : P256EcdhSec1WsPub) (s₁ s₂ : P256EcdhSec1WsSec)
    (h₁ : p256EcdhSec1WsValid pub s₁) (h₂ : p256EcdhSec1WsValid pub s₂) :
    ∃ L : LeakTrace,
      p256EcdhSec1WsBody.wpGen ObsSem.ct p256BsslCtEnv
        (pub.pout, pub.pscalar, pub.ppeer, pub.ws, ())
        s₁.m [] (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) ∧
      p256EcdhSec1WsBody.wpGen ObsSem.ct p256BsslCtEnv
        (pub.pout, pub.pscalar, pub.ppeer, pub.ws, ())
        s₂.m [] (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) :=
  Func.ct_noninterference p256EcdhSec1Ws_isCT h₁ h₂

/-- Stack-parametric `ObsSem.ct` contract for exported `p256_ecdh_sec1`
(`Expr.stackalloc 896 16`). -/
public theorem p256EcdhSec1_ct_ok :
    ∀ args m tr Q X, p256EcdhSec1CtSpec args m tr Q X →
      p256EcdhSec1Body.wpGen ObsSem.ct p256BsslCtEnv args m tr Q X := by
  rintro ⟨pscalar, slen, ppeer, plen, pout, olen, ⟨⟩⟩ m tr Q X
    ⟨rfl, rfl, rfl, peerBs, R, hdec, hm, hk⟩
  dsimp only [Func.wpGen, p256EcdhSec1Body]
  t_ct_unfold; ct_branch_true
  dsimp only [ecdhStackAlloc896K]
  refine ⟨⟨by decide, by decide, by decide⟩,
    fun pws ws0 _ hws896 m_all hm_all done hdone => ?_⟩
  have hmAll : (feAny pout ⋆ feAny pscalar ⋆ Eq (peerBs.At ppeer) ⋆ region pws 896 ⋆ R) m_all := by
    have h1 := sep_mono (fun _ heq => heq ▸ hm) hm_all
    have h2 := sep_mono_r (fun _ hb => hws896 ▸ bytes_to_region (a := pws) (bs := ws0) hb) h1
    exact sep_ac h2
  refine ct_ret1_call (l := p256EcdhSec1WsBodyLeak pout pscalar ppeer pws)
    (P := fun _ m1 => (feAny pout ⋆ feAny pscalar ⋆ Eq (peerBs.At ppeer) ⋆
      region pws 896 ⋆ R) m1)
    ?_ fun rc m1 hm1 => ?_
  · exact ⟨peerBs, R, hdec, hmAll, fun _ _ hm1 =>
      ⟨hm1, by dsimp only [vals, Arg.val]; rw [List.append_assoc, List.singleton_append]⟩⟩
  refine ct_callMemzeroImm (n := 896) (by decide) hm1 fun m2 hm2 => ?_
  dsimp only [wpGen, ObsSem.ct, vals, Arg.val]
  obtain ⟨m', hsep, hm'⟩ := bssl_region_reclaim
    (sep_ac hm2 : (region pws 896 ⋆ (feAny pscalar ⋆ Eq (peerBs.At ppeer) ⋆ feAny pout ⋆ R)) m2)
  refine hdone (rc, ()) m2 _ ⟨m', hsep, ?_⟩
  dsimp only [wpGen, ObsSem.ct, vals, Arg.val]
  refine Eq.ndrec (motive := fun t => Q (rc, ()) m' t) (hk rc m' pws hm') ?_
  dsimp only [p256EcdhSec1Leak]
  generalize p256EcdhSec1WsBodyLeak pout pscalar ppeer pws = wsL
  generalize p256MemzeroBodyLeak pws 896 = mzL
  simp only [List.append_assoc, List.cons_append, List.nil_append]

/-- `ObsSem.ct` contract for `p256_keygen_sec1_ws` (`0` branches on secret scalar `d`!). -/
public theorem p256KeygenSec1Ws_ct_ok :
    ∀ args m tr Q X, p256KeygenSec1WsCtSpec args m tr Q X →
      p256KeygenSec1WsBody.wpGen ObsSem.ct p256BsslCtEnv args m tr Q X := by
  rintro ⟨pout, pscalar, ws, ⟨⟩⟩ m tr Q X ⟨R, hm, hk⟩
  have h736 : (ws + 704#64) + 32#64 = ws + 736#64 := by rw [BitVec.add_assoc]; rfl
  have h832 : (ws + 800#64) + 32#64 = ws + 832#64 := by rw [BitVec.add_assoc]; rfl
  dsimp only [Func.wpGen, p256KeygenSec1WsBody]
  t_ct_unfold
  have hmWs : (wsMem 22 ws ⋆ feAny (ws + 704#64) ⋆ feAny (ws + 736#64) ⋆
      feAny (ws + 768#64) ⋆ feAny (ws + 800#64) ⋆ feAny (ws + 832#64) ⋆
      feAny (ws + 864#64) ⋆ region pout 65 ⋆ feAny pscalar ⋆ R) m := by
    have h1 := sep_mono_left (P' := wsMem 28 ws)
      (fun _ => bssl_region_to_wsMem (n := 28) (by decide))
      (split1_fwd (A := region ws 896) hm)
    rw [bssl_wsMem_28_eq_ct] at h1; exact sep_ac h1
  refine ct_storeConst4K hmWs fun _ hm => ct_storeConst4K hm fun _ hm =>
    ct_callBe32SwapDisj hm fun m1 hm1 => ct_callScalarValid hm1 fun _ => ?_
  have hmSM : (affAny (ws + 800#64) ⋆ feAny (ws + 768#64) ⋆ affAny (ws + 704#64) ⋆ wsMem 22 ws ⋆
      feAny (ws + 864#64) ⋆ region pout 65 ⋆ feAny pscalar ⋆ R) m1 := by
    rw [affAny_eq (ws + 800#64), affAny_eq (ws + 704#64), h736, h832]; exact sep_ac hm1
  refine ct_callScalarmultChecked hmSM fun _ m2 hm2 => ?_
  t_ct_unfold
  rw [bssl_wsMem_22_split2_ct ws, affAny_eq (ws + 800#64), h832] at hm2
  refine ct_callBe32SwapDisj hm2 fun m3 hm3 => ?_
  t_ct_unfold
  refine ct_callBe32SwapDisj hm3 fun m4 hm4 => ct_storeConst4K hm4 fun m5 hm5 => ?_
  t_ct_unfold
  rw [bssl_region_65_split pout] at hm5
  refine ct_store_u8_region0 hm5 fun m6 hm6 =>
    ct_callSelDisj bssl_hSel hm6 fun _ hm =>
    ct_callSelDisj bssl_hSel hm fun m7 hm7 => ?_
  dsimp only [wpGen, vals, Arg.val]
  have hm7Post : (region pout 65 ⋆ feAny pscalar ⋆ region ws 896 ⋆ R) m7 := by
    have h28 : (wsMem 28 ws ⋆ (region pout 65 ⋆ feAny pscalar ⋆ R)) m7 := by
      rw [bssl_wsMem_28_eq_ct, bssl_wsMem_22_split2_ct ws, bssl_region_65_split pout]
      rw [affAny_eq (ws + 704#64), h736] at hm7; exact sep_ac hm7
    exact sep_ac (sep_mono_left (P' := region ws 896)
      (fun _ => bssl_wsMem_to_region (n := 28) (by decide)) h28)
  refine Eq.ndrec (motive := fun t => Q (_, ()) m7 t) (hk _ m7 hm7Post) ?_
  dsimp only [p256KeygenSec1WsBodyLeak]
  generalize p256ScalarmultCheckedBodyLeak (ws + 800#64) (ws + 768#64) (ws + 704#64) ws = smL
  simp only [List.append_assoc, List.cons_append, List.nil_append]

/-- SmoothCT `Func.IsCT` contract for `p256_keygen_sec1_ws` (`0` branches on secret scalar!). -/
public theorem p256KeygenSec1Ws_isCT :
    Func.IsCT (Pub := P256KeygenSec1WsPub) (Sec := P256KeygenSec1WsSec)
      p256BsslCtEnv p256KeygenSec1WsBody
      (fun pub _ => (pub.pout, pub.pscalar, pub.ws, ()))
      (fun _ sec => sec.m) p256KeygenSec1WsValid
      (fun pub => p256KeygenSec1WsBodyLeak pub.pout pub.pscalar pub.ws) := by
  rintro ⟨pout, pscalar, ws⟩ ⟨sBs, R, m⟩ tr₀ ⟨hs32, hm⟩
  dsimp only at hs32 hm
  have hm' : (region pout 65 ⋆ feAny pscalar ⋆ region ws 896 ⋆ R) m :=
    sep_ac (sep_mono_left (P' := feAny pscalar) (fun _ => eq_At_to_feAny hs32)
      (split1_fwd (A := Eq (sBs.At pscalar)) hm))
  exact p256KeygenSec1Ws_ct_ok _ m tr₀ _ _ ⟨R, hm', fun _ _ _ => rfl⟩

/-- Two-run DOIT constant-time noninterference for `p256_keygen_sec1_ws`. -/
public theorem p256KeygenSec1Ws_ct_noninterference
    (pub : P256KeygenSec1WsPub) (s₁ s₂ : P256KeygenSec1WsSec)
    (h₁ : p256KeygenSec1WsValid pub s₁) (h₂ : p256KeygenSec1WsValid pub s₂) :
    ∃ L : LeakTrace,
      p256KeygenSec1WsBody.wpGen ObsSem.ct p256BsslCtEnv (pub.pout, pub.pscalar, pub.ws, ())
        s₁.m [] (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) ∧
      p256KeygenSec1WsBody.wpGen ObsSem.ct p256BsslCtEnv (pub.pout, pub.pscalar, pub.ws, ())
        s₂.m [] (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) :=
  Func.ct_noninterference p256KeygenSec1Ws_isCT h₁ h₂

/-- Stack-parametric `ObsSem.ct` contract for exported `p256_keygen_sec1`
(`Expr.stackalloc 896 16`). -/
public theorem p256KeygenSec1_ct_ok :
    ∀ args m tr Q X, p256KeygenSec1CtSpec args m tr Q X →
      p256KeygenSec1Body.wpGen ObsSem.ct p256BsslCtEnv args m tr Q X := by
  rintro ⟨pscalar, slen, pout, olen, ⟨⟩⟩ m tr Q X ⟨rfl, rfl, R, hm, hk⟩
  dsimp only [Func.wpGen, p256KeygenSec1Body]
  t_ct_unfold; ct_branch_true
  dsimp only [keygenStackAlloc896K]
  refine ⟨⟨by decide, by decide, by decide⟩,
    fun pws ws0 _ hws896 m_all hm_all done hdone => ?_⟩
  have hmAll : (region pout 65 ⋆ feAny pscalar ⋆ region pws 896 ⋆ R) m_all := by
    have h1 := sep_mono (fun _ heq => heq ▸ hm) hm_all
    have h2 := sep_mono_r (fun _ hb => hws896 ▸ bytes_to_region (a := pws) (bs := ws0) hb) h1
    exact sep_ac h2
  refine ct_ret1_call (l := p256KeygenSec1WsBodyLeak pout pscalar pws)
    (P := fun _ m1 => (region pout 65 ⋆ feAny pscalar ⋆ region pws 896 ⋆ R) m1)
    ?_ fun rc m1 hm1 => ?_
  · exact ⟨R, hmAll, fun _ _ hm1 =>
      ⟨hm1, by dsimp only [vals, Arg.val]; rw [List.append_assoc, List.singleton_append]⟩⟩
  refine ct_callMemzeroImm (n := 896) (by decide) hm1 fun m2 hm2 => ?_
  dsimp only [wpGen, ObsSem.ct, vals, Arg.val]
  obtain ⟨m', hsep, hm'⟩ := bssl_region_reclaim
    (sep_ac hm2 : (region pws 896 ⋆ (feAny pscalar ⋆ region pout 65 ⋆ R)) m2)
  refine hdone (rc, ()) m2 _ ⟨m', hsep, ?_⟩
  dsimp only [wpGen, ObsSem.ct, vals, Arg.val]
  refine Eq.ndrec (motive := fun t => Q (rc, ()) m' t) (hk rc m' pws hm') ?_
  dsimp only [p256KeygenSec1Leak]
  generalize p256KeygenSec1WsBodyLeak pout pscalar pws = wsL
  generalize p256MemzeroBodyLeak pws 896 = mzL
  simp only [List.append_assoc, List.cons_append, List.nil_append]

/-! ## 6. Closed 23-Function `ModuleOkG ObsSem.ct p256BsslCtEnv p256BsslMod` -/

private theorem bssl_lift_ecc (fn : Fn) (hfn : fn ∈ p256EccMod.fns) (hwf : fn.Wf)
    {xs : Tup Val fn.as} {m : Mem 64} {tr : LeakTrace}
    {Q : PostG LeakTrace fn.rs} {X : XPostG LeakTrace}
    (hc : p256EccCtEnv.call fn.name fn.as fn.rs xs m tr Q X) :
    fn.body.wpGen ObsSem.ct p256BsslCtEnv xs m tr Q X :=
  Func.wpGen_env_mono ObsSem.ct_mono p256EccCtEnv_refines_bssl hwf
    (p256EccMod_ct_ok.wpGen_mem hfn xs m tr Q X hc)

/-- Closed 23-function `ModuleOkG ObsSem.ct p256BsslCtEnv p256BsslMod` certificate discharging
every function in `p256BsslMod` (`p256_mul` through `p256_keygen_sec1`, `<= std3`). -/
public theorem p256BsslMod_ct_ok : ModuleOkG ObsSem.ct p256BsslCtEnv p256BsslMod := by
  refine moduleOkG_of_checkAcyclic p256BsslMod_checkAcyclic ?_ ?_
  · intro fn hmem
    simp only [p256BsslMod, p256BsslFns, p256EccMod,
      List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p256Mul_wf
    · exact p256Sqr_wf
    · exact p256Add_wf
    · exact p256Sub_wf
    · exact p256Opp_wf
    · exact p256Selectznz_wf
    · exact p256FeSqrN_wf
    · exact p256FeInv_wf
    · exact p256PointNeg_wf
    · exact p256PointDouble_wf
    · exact p256PointAdd_wf
    · exact p256Scalarmult_wf
    · exact p256ScalarmultBytes_wf
    · exact p256PointOnCurveFn_wf
    · exact p256ScalarValidFn_wf
    · exact p256Be32SwapFn_wf
    · exact p256MemzeroFn_wf
    · exact p256ScalarmultCheckedFn_wf
    · exact p256ScalarmultBytesCheckedFn_wf
    · exact p256EcdhSec1WsFn_wf
    · exact p256EcdhSec1Fn_wf
    · exact p256KeygenSec1WsFn_wf
    · exact p256KeygenSec1Fn_wf
  · intro fn hmem xs m tr Q X hc
    simp only [p256BsslMod, p256BsslFns, p256EccMod,
      List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rcases hc with h1 | h2 | h3
      · exact bssl_lift_ecc p256MulFn (by simp [p256EccMod]) p256Mul_wf h1
      · exact p256Mul_ct_ok p256BsslCtEnv xs m tr Q X h2
      · exact leaf_specFnCt_ok p256Mul_wf (p256_mul_correct emptyFnEnv)
          (p256Mul_ct_ok emptyCtEnv) p256BsslCtEnv xs m tr Q X h3
    · rcases hc with h1 | h2 | h3
      · exact bssl_lift_ecc p256SqrFn (by simp [p256EccMod]) p256Sqr_wf h1
      · exact p256Sqr_ct_ok p256BsslCtEnv xs m tr Q X h2
      · exact leaf_specFnCt_ok p256Sqr_wf (p256_sqr_correct emptyFnEnv)
          (p256Sqr_ct_ok emptyCtEnv) p256BsslCtEnv xs m tr Q X h3
    · rcases hc with h1 | h2 | h3
      · exact bssl_lift_ecc p256AddFn (by simp [p256EccMod]) p256Add_wf h1
      · exact p256Add_ct_ok p256BsslCtEnv xs m tr Q X h2
      · exact leaf_specFnCt_ok p256Add_wf (p256_add_ecc_correct emptyFnEnv)
          (p256Add_ct_ok emptyCtEnv) p256BsslCtEnv xs m tr Q X h3
    · rcases hc with h1 | h2 | h3
      · exact bssl_lift_ecc p256SubFn (by simp [p256EccMod]) p256Sub_wf h1
      · exact p256Sub_ct_ok p256BsslCtEnv xs m tr Q X h2
      · exact leaf_specFnCt_ok p256Sub_wf (p256_sub_correct emptyFnEnv)
          (p256Sub_ct_ok emptyCtEnv) p256BsslCtEnv xs m tr Q X h3
    · exact bssl_lift_ecc p256OppFn (by simp [p256EccMod]) p256Opp_wf hc
    · rcases hc with h1 | h2
      · exact bssl_lift_ecc p256SelectznzFn (by simp [p256EccMod]) p256Selectznz_wf h1
      · exact p256Selectznz_ct_ok p256BsslCtEnv xs m tr Q X h2
    · rcases hc with h1 | h2
      · exact bssl_lift_ecc p256FeSqrNFn (by simp [p256EccMod]) p256FeSqrN_wf h1
      · exact bsslFeSqrN_ct_ok xs m tr Q X h2
    · rcases hc with h1 | h2
      · exact bssl_lift_ecc p256FeInvFn (by simp [p256EccMod]) p256FeInv_wf h1
      · exact bsslFeInv_ct_ok xs m tr Q X h2
    · exact bssl_lift_ecc p256PointNegFn (by simp [p256EccMod]) p256PointNeg_wf hc
    · rcases hc with h1 | h2
      · exact bssl_lift_ecc p256PointDoubleFn (by simp [p256EccMod]) p256PointDouble_wf h1
      · exact bsslPointDouble_ct_ok xs m tr Q X h2
    · rcases hc with h1 | h2
      · exact bssl_lift_ecc p256PointAddFn (by simp [p256EccMod]) p256PointAdd_wf h1
      · exact bsslPointAdd_ct_ok xs m tr Q X h2
    · exact bssl_lift_ecc p256ScalarmultFn (by simp [p256EccMod]) p256Scalarmult_wf hc
    · exact bssl_lift_ecc p256ScalarmultBytesFn (by simp [p256EccMod]) p256ScalarmultBytes_wf hc
    · rcases hc with h1 | h2
      · exact p256PointOnCurve_ct_ok xs m tr Q X h1
      · exact p256PointOnCurve_fnCt_ok xs m tr Q X h2
    · exact p256ScalarValid_ct_ok p256BsslCtEnv xs m tr Q X hc
    · rcases hc with h1 | h2
      · exact p256Be32Swap_ct_ok p256BsslCtEnv xs m tr Q X h1
      · exact leaf_specFnCt_ok p256Be32SwapFn_wf (p256Be32Swap_correct emptyFnEnv)
          (p256Be32Swap_ct_ok emptyCtEnv) p256BsslCtEnv xs m tr Q X h2
    · exact p256Memzero_ct_ok p256BsslCtEnv xs m tr Q X hc
    · exact p256ScalarmultChecked_ct_ok xs m tr Q X hc
    · exact p256ScalarmultBytesChecked_ct_ok xs m tr Q X hc
    · exact p256EcdhSec1Ws_ct_ok xs m tr Q X hc
    · exact p256EcdhSec1_ct_ok xs m tr Q X hc
    · exact p256KeygenSec1Ws_ct_ok xs m tr Q X hc
    · exact p256KeygenSec1_ct_ok xs m tr Q X hc

end LeanQbe.T.Examples.FiatCrypto.P256Ecc
