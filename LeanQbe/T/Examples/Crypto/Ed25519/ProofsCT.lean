/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Crypto.Ed25519.Proofs
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPGenLemmas
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# RFC 8032 Ed25519 Static DOIT Audit & Dynamic `ObsSem.ct` / `Func.IsCT` Proofs
(`LeanQbe.T.Examples.Crypto.Ed25519.ProofsCT`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Crypto.Ed25519

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.SemExt

/-! ## 6. Static DOIT Audit & Dynamic `ObsSem.ct` / `Func.IsCT` Proofs -/

section Sec6

open LeanQbe.T.Examples.Bignum
open LeanQbe.T.Examples.Crypto.X25519 (fePure4CtSpec fePure5CtSpec feSqrNCtSpec
  feReadPtCtSpec feInvCtSpec x25519CtEnv feReduce5_ct feSqr_ct feSqrN_ct feMulPt_ct
  feAddPt_ct feSubPt_ct feInv_ct load4Leak store4Leak feSqrBodyLeak feSqrNBodyLeak
  feSqrCallLeak feSqrNCallLeak feMulPtBodyLeak callFeMulLeak callFeAddLeak callFeSubLeak
  feInvBodyLeak feInvCallLeak callFeBinPtK callFeAddK callFeSubK callFeMulK clampScalar4K
  extractBit4K)

@[expose] public section

/-- Generalized `ModuleOk` over an arbitrary observable semantics `S : ObsSem W` and
specification environment `Γ : WpEnvG W`. -/
structure ModuleOkG {W : Type} (S : ObsSem W) (Γ : WpEnvG W) (M : Module) : Prop where
  nodup : M.namesNodup
  fnsOk : ∀ pre fn post, M.fns = pre ++ fn :: post →
    fn.Wf ∧ fn.callsOk (pre.map Fn.sig ++ M.externs.map Extern.sig) M.exits ∧
      ∀ xs m w Q X, Γ.call fn.name fn.as fn.rs xs m w Q X →
        Func.wpGen S Γ fn.body xs m w Q X

/-- Leakage trace of `load128K(p)` (4 × 4 sequential 64-bit loads). -/
def load128Leak (p : BitVec 64) : LeakTrace :=
  load4Leak p ++ load4Leak (p + 32#64) ++ load4Leak (p + 64#64) ++ load4Leak (p + 96#64)

/-- Leakage trace of `store128K(p, ...)` (4 × 4 sequential 64-bit stores). -/
def store128Leak (p : BitVec 64) : LeakTrace :=
  store4Leak p ++ store4Leak (p + 32#64) ++ store4Leak (p + 64#64) ++ store4Leak (p + 96#64)

/-- Public leakage trace of `fe_pow252m3(tmp, a0..a3)`. -/
def fePow252m3BodyLeak (tmp : BitVec 64) : LeakTrace :=
  feSqrCallLeak ++ feSqrNCallLeak 2 ++ callFeMulLeak tmp ++ callFeMulLeak tmp ++
  feSqrCallLeak ++ callFeMulLeak tmp ++ feSqrNCallLeak 5 ++ callFeMulLeak tmp ++
  feSqrNCallLeak 10 ++ callFeMulLeak tmp ++ feSqrNCallLeak 20 ++ callFeMulLeak tmp ++
  feSqrNCallLeak 10 ++ callFeMulLeak tmp ++ feSqrNCallLeak 50 ++ callFeMulLeak tmp ++
  feSqrNCallLeak 100 ++ callFeMulLeak tmp ++ feSqrNCallLeak 50 ++ callFeMulLeak tmp ++
  feSqrNCallLeak 2 ++ callFeMulLeak tmp

def fePow252m3CallLeak (tmp : BitVec 64) : LeakTrace :=
  .call "fe_pow252m3" :: fePow252m3BodyLeak tmp

/-- Public leakage trace of `edPointAddK(tmp, ...)`. -/
def edPointAddCoreLeak (tmp : BitVec 64) : LeakTrace :=
  callFeSubLeak tmp ++ callFeSubLeak tmp ++ callFeMulLeak tmp ++
  callFeAddLeak tmp ++ callFeAddLeak tmp ++ callFeMulLeak tmp ++
  callFeMulLeak tmp ++ callFeMulLeak tmp ++ callFeMulLeak tmp ++ callFeAddLeak tmp ++
  callFeSubLeak tmp ++ callFeSubLeak tmp ++ callFeAddLeak tmp ++ callFeAddLeak tmp ++
  callFeMulLeak tmp ++ callFeMulLeak tmp ++ callFeMulLeak tmp ++ callFeMulLeak tmp

def edPointAddBodyLeak (out p1 p2 : BitVec 64) : LeakTrace :=
  load128Leak p1 ++ load128Leak p2 ++ edPointAddCoreLeak out ++ store128Leak out

/-- Public leakage trace of `edPointDoubleK(tmp, ...)`. -/
def edPointDoubleCoreLeak (tmp : BitVec 64) : LeakTrace :=
  feSqrCallLeak ++ feSqrCallLeak ++ feSqrCallLeak ++
  callFeAddLeak tmp ++ callFeAddLeak tmp ++ callFeAddLeak tmp ++ feSqrCallLeak ++
  callFeSubLeak tmp ++ callFeSubLeak tmp ++ callFeSubLeak tmp ++ callFeSubLeak tmp ++
  callFeMulLeak tmp ++ callFeMulLeak tmp ++ callFeMulLeak tmp ++ callFeMulLeak tmp

def edPointDoubleBodyLeak (out p1 : BitVec 64) : LeakTrace :=
  load4Leak p1 ++ load4Leak (p1 + 32#64) ++ load4Leak (p1 + 64#64) ++
  edPointDoubleCoreLeak out ++ store128Leak out

def edEncodePointCoreLeak (out32 : BitVec 64) : LeakTrace :=
  feInvCallLeak out32 ++ callFeMulLeak out32 ++ callFeMulLeak out32 ++ store4Leak out32

def edEncodePointBodyLeak (out32 p1 : BitVec 64) : LeakTrace :=
  load4Leak p1 ++ load4Leak (p1 + 32#64) ++ load4Leak (p1 + 64#64) ++
  edEncodePointCoreLeak out32

def edDecodeXCoreLeak (tmp : BitVec 64) : LeakTrace :=
  feSqrCallLeak ++ callFeSubLeak tmp ++ callFeMulLeak tmp ++ callFeAddLeak tmp ++
  feSqrCallLeak ++ callFeMulLeak tmp ++ feSqrCallLeak ++ callFeMulLeak tmp ++
  callFeMulLeak tmp ++ callFeMulLeak tmp ++ fePow252m3CallLeak tmp ++
  callFeMulLeak tmp ++ feSqrCallLeak ++ callFeMulLeak tmp ++
  callFeSubLeak tmp ++ callFeMulLeak tmp

def edPointDecodeBodyLeak (out128 pin : BitVec 64) : LeakTrace :=
  load4Leak pin ++ edDecodeXCoreLeak out128 ++ callFeSubLeak out128 ++
  callFeMulLeak out128 ++ store128Leak out128

def edScalarmultStepLeak (out pt : BitVec 64) : LeakTrace :=
  store128Leak out ++ [.call "ed25519_point_double"] ++ edPointDoubleBodyLeak out out ++
  load128Leak out ++ [.call "ed25519_point_add"] ++ edPointAddBodyLeak out out pt ++
  load128Leak out

def edScalarmultLoopLeak (out pt : BitVec 64) : Nat → LeakTrace
  | 0 => []
  | 1 => edScalarmultStepLeak out pt ++ [.branch false]
  | k + 2 =>
    edScalarmultStepLeak out pt ++ [.branch true] ++ edScalarmultLoopLeak out pt (k + 1)

def edScalarmultBodyLeak (out pscalar pt : BitVec 64) : LeakTrace :=
  load4Leak pscalar ++ edScalarmultLoopLeak out pt 256 ++ store128Leak out

def edScalarmultBaseRawStepLeak (out : BitVec 64) : LeakTrace :=
  edPointDoubleCoreLeak out ++ edPointAddCoreLeak out

def edScalarmultBaseRawLoopLeak (out : BitVec 64) : Nat → LeakTrace
  | 0 => []
  | 1 => edScalarmultBaseRawStepLeak out ++ [.branch false]
  | k + 2 =>
    edScalarmultBaseRawStepLeak out ++ [.branch true] ++ edScalarmultBaseRawLoopLeak out (k + 1)

def edScalarmultBaseRawBodyLeak (out32 : BitVec 64) : LeakTrace :=
  edScalarmultBaseRawLoopLeak out32 256 ++ edEncodePointCoreLeak out32

def edScalarmultBaseBodyLeak (out32 pscalar : BitVec 64) : LeakTrace :=
  load4Leak pscalar ++ [.call "ed25519_scalarmult_base_raw"] ++
  edScalarmultBaseRawBodyLeak out32

def edScalarReduceBodyLeak (out32 pin : BitVec 64) : LeakTrace :=
  load4Leak pin ++ load4Leak (pin + 32#64) ++ store4Leak out32

def edScalarMuladdBodyLeak (out32 pa pb pc : BitVec 64) : LeakTrace :=
  load4Leak pa ++ load4Leak pb ++ load4Leak pc ++ store4Leak out32

def bytes2CheckLeak (callee : Sym) (req0 reqOut : Nat) (l0 lOut : BitVec 64)
    (callLeak : LeakTrace) : LeakTrace :=
  if l0 == BitVec.ofNat 64 req0 then
    if lOut == BitVec.ofNat 64 reqOut then
      [.branch true, .branch true, .call callee] ++ callLeak
    else [.branch true, .branch false]
  else [.branch false]

def bytes3CheckLeak (callee : Sym) (req0 req1 reqOut : Nat) (l0 l1 lOut : BitVec 64)
    (callLeak : LeakTrace) : LeakTrace :=
  if l0 == BitVec.ofNat 64 req0 then
    if l1 == BitVec.ofNat 64 req1 then
      if lOut == BitVec.ofNat 64 reqOut then
        [.branch true, .branch true, .branch true, .call callee] ++ callLeak
      else [.branch true, .branch true, .branch false]
    else [.branch true, .branch false]
  else [.branch false]

def fePow252m3CtSpec :
    SpecG LeakTrace [i64, i64, i64, i64, i64] [i64, i64, i64, i64] :=
  fun (tmp, _, _, _, _, ()) m tr Q _ =>
    ∃ (tmp0 : List (BitVec 64)) (R : Mem 64 → Prop),
      tmp0.length = 4 ∧ (array64 tmp tmp0 ⋆ R) m ∧
      ∀ (r0 r1 r2 r3 : BitVec 64) (tmp1 : List (BitVec 64)) m',
        tmp1.length = 4 → (array64 tmp tmp1 ⋆ R) m' →
        Q (r0, r1, r2, r3, ()) m' (tr ++ fePow252m3BodyLeak tmp)

def edPointAddCtSpec : SpecG LeakTrace [i64, i64, i64] [] :=
  fun (out, p1, p2, ()) m tr Q _ =>
    ∃ (out0 p1ws p2ws : List (BitVec 64)) (R R1 R2 : Mem 64 → Prop),
      out0.length = 16 ∧ p1ws.length = 16 ∧ p2ws.length = 16 ∧
      (array64 out out0 ⋆ R) m ∧ (array64 p1 p1ws ⋆ R1) m ∧ (array64 p2 p2ws ⋆ R2) m ∧
      ∀ (out1 : List (BitVec 64)) m', out1.length = 16 → (array64 out out1 ⋆ R) m' →
        Q () m' (tr ++ edPointAddBodyLeak out p1 p2)

def edPointDoubleCtSpec : SpecG LeakTrace [i64, i64] [] :=
  fun (out, p1, ()) m tr Q _ =>
    ∃ (out0 p1ws : List (BitVec 64)) (R R1 : Mem 64 → Prop),
      out0.length = 16 ∧ p1ws.length = 16 ∧
      (array64 out out0 ⋆ R) m ∧ (array64 p1 p1ws ⋆ R1) m ∧
      ∀ (out1 : List (BitVec 64)) m', out1.length = 16 → (array64 out out1 ⋆ R) m' →
        Q () m' (tr ++ edPointDoubleBodyLeak out p1)

def edEncodePointCtSpec : SpecG LeakTrace [i64, i64] [] :=
  fun (out32, p1, ()) m tr Q _ =>
    ∃ (out0 p1ws : List (BitVec 64)) (R R1 : Mem 64 → Prop),
      out0.length = 4 ∧ p1ws.length = 16 ∧
      (array64 out32 out0 ⋆ R) m ∧ (array64 p1 p1ws ⋆ R1) m ∧
      ∀ (out1 : List (BitVec 64)) m', out1.length = 4 → (array64 out32 out1 ⋆ R) m' →
        Q () m' (tr ++ edEncodePointBodyLeak out32 p1)

def edPointDecodeCtSpec : SpecG LeakTrace [i64, i64] [i64] :=
  fun (out128, pin, ()) m tr Q _ =>
    ∃ (out0 inWs : List (BitVec 64)) (R R1 : Mem 64 → Prop),
      out0.length = 16 ∧ inWs.length = 4 ∧
      (array64 out128 out0 ⋆ R) m ∧ (array64 pin inWs ⋆ R1) m ∧
      ∀ rc (out1 : List (BitVec 64)) m', out1.length = 16 → (array64 out128 out1 ⋆ R) m' →
        Q (rc, ()) m' (tr ++ edPointDecodeBodyLeak out128 pin)

def edScalarmultBaseRawCtSpec : SpecG LeakTrace [i64, i64, i64, i64, i64] [] :=
  fun (out32, _, _, _, _, ()) m tr Q _ =>
    ∃ (out0 : List (BitVec 64)) (R : Mem 64 → Prop),
      out0.length = 4 ∧ (array64 out32 out0 ⋆ R) m ∧
      ∀ (out1 : List (BitVec 64)) m', out1.length = 4 → (array64 out32 out1 ⋆ R) m' →
        Q () m' (tr ++ edScalarmultBaseRawBodyLeak out32)

def edScalarmultCtSpec : SpecG LeakTrace [i64, i64, i64] [] :=
  fun (out128, pscalar, pt, ()) m tr Q _ =>
    ∃ (out0 ks pt0 : List (BitVec 64)) (R Rps : Mem 64 → Prop),
      out0.length = 16 ∧ ks.length = 4 ∧ pt0.length = 16 ∧
      (array64 out128 out0 ⋆ array64 pt pt0 ⋆ R) m ∧ (array64 pscalar ks ⋆ Rps) m ∧
      ∀ (out1 : List (BitVec 64)) m',
        out1.length = 16 → (array64 out128 out1 ⋆ array64 pt pt0 ⋆ R) m' →
        Q () m' (tr ++ edScalarmultBodyLeak out128 pscalar pt)

def edScalarmultBaseCtSpec : SpecG LeakTrace [i64, i64] [] :=
  fun (out32, pscalar, ()) m tr Q _ =>
    ∃ (out0 ks : List (BitVec 64)) (R Rps : Mem 64 → Prop),
      out0.length = 4 ∧ ks.length = 4 ∧
      (array64 out32 out0 ⋆ R) m ∧ (array64 pscalar ks ⋆ Rps) m ∧
      ∀ (out1 : List (BitVec 64)) m', out1.length = 4 → (array64 out32 out1 ⋆ R) m' →
        Q () m' (tr ++ edScalarmultBaseBodyLeak out32 pscalar)

def edScalarReduceCtSpec : SpecG LeakTrace [i64, i64] [] :=
  fun (out32, pin, ()) m tr Q _ =>
    ∃ (out0 ins : List (BitVec 64)) (R R1 : Mem 64 → Prop),
      out0.length = 4 ∧ ins.length = 8 ∧
      (array64 out32 out0 ⋆ R) m ∧ (array64 pin ins ⋆ R1) m ∧
      ∀ (out1 : List (BitVec 64)) m', out1.length = 4 → (array64 out32 out1 ⋆ R) m' →
        Q () m' (tr ++ edScalarReduceBodyLeak out32 pin)

def edScalarMuladdCtSpec : SpecG LeakTrace [i64, i64, i64, i64] [] :=
  fun (out32, pa, pb, pc, ()) m tr Q _ =>
    ∃ (out0 as bs cs : List (BitVec 64)) (R Ra Rb Rc : Mem 64 → Prop),
      out0.length = 4 ∧ as.length = 4 ∧ bs.length = 4 ∧ cs.length = 4 ∧
      (array64 out32 out0 ⋆ R) m ∧ (array64 pa as ⋆ Ra) m ∧
      (array64 pb bs ⋆ Rb) m ∧ (array64 pc cs ⋆ Rc) m ∧
      ∀ (out1 : List (BitVec 64)) m', out1.length = 4 → (array64 out32 out1 ⋆ R) m' →
        Q () m' (tr ++ edScalarMuladdBodyLeak out32 pa pb pc)

def edBytes2CtSpec (callee : Sym) (req0 reqOut : Nat)
    (bodyLeak : BitVec 64 → BitVec 64 → LeakTrace) :
    SpecG LeakTrace [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (p0, l0, _, _, pout, lOut, ()) m tr Q _ =>
    ∃ (in0Bs out0Bs : List UInt8) (R : Mem 64 → Prop),
      in0Bs.length = req0 ∧ out0Bs.length = reqOut ∧
      l0 = BitVec.ofNat 64 req0 ∧ lOut = BitVec.ofNat 64 reqOut ∧
      (Eq (in0Bs.At p0) ⋆ Eq (out0Bs.At pout) ⋆ R) m ∧
      ∀ rc m', Q (rc, ()) m'
        (tr ++ bytes2CheckLeak callee req0 reqOut l0 lOut (bodyLeak pout p0))

def edBytes3CtSpec (callee : Sym) (req0 req1 reqOut : Nat)
    (bodyLeak : BitVec 64 → BitVec 64 → BitVec 64 → LeakTrace) :
    SpecG LeakTrace [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (p0, l0, p1, l1, pout, lOut, ()) m tr Q _ =>
    ∃ (in0Bs in1Bs out0Bs : List UInt8) (R : Mem 64 → Prop),
      in0Bs.length = req0 ∧ in1Bs.length = req1 ∧ out0Bs.length = reqOut ∧
      l0 = BitVec.ofNat 64 req0 ∧ l1 = BitVec.ofNat 64 req1 ∧
      lOut = BitVec.ofNat 64 reqOut ∧
      (Eq (in0Bs.At p0) ⋆ Eq (in1Bs.At p1) ⋆ Eq (out0Bs.At pout) ⋆ R) m ∧
      ∀ rc m', Q (rc, ()) m'
        (tr ++ bytes3CheckLeak callee req0 req1 reqOut l0 l1 lOut (bodyLeak pout p0 p1))

/-- Closed 27-function DOIT constant-time contract environment `WpEnvG LeakTrace` for
`ed25519Mod` (`0` external or dead `X25519`-only entries). -/
def ed25519CtEnv : WpEnvG LeakTrace where
  call f as bs :=
    match as, bs with
    | [.bits 64, .bits 64, .bits 64, .bits 64],
        [.bits 64, .bits 64, .bits 64, .bits 64] =>
      match f with
      | "fe_sqr" => fePure4CtSpec feSqrBodyLeak
      | _ => fun _ _ _ _ _ => False
    | [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64],
        [.bits 64, .bits 64, .bits 64, .bits 64] =>
      match f with
      | "fe_reduce5" => fePure5CtSpec []
      | "fe_sqr_n" => feSqrNCtSpec
      | "fe_mul_pt" => feReadPtCtSpec feMulPtBodyLeak
      | "fe_add_pt" => feReadPtCtSpec load4Leak
      | "fe_sub_pt" => feReadPtCtSpec load4Leak
      | "fe_inv" => feInvCtSpec
      | "fe_pow252m3" => fePow252m3CtSpec
      | _ => fun _ _ _ _ _ => False
    | [.bits 64, .bits 64, .bits 64], [] =>
      match f with
      | "ed25519_point_add" => edPointAddCtSpec
      | "ed25519_scalarmult" => edScalarmultCtSpec
      | _ => fun _ _ _ _ _ => False
    | [.bits 64, .bits 64], [] =>
      match f with
      | "ed25519_point_double" => edPointDoubleCtSpec
      | "ed25519_encode_point" => edEncodePointCtSpec
      | "ed25519_scalarmult_base" => edScalarmultBaseCtSpec
      | "ed25519_derive_pubkey" => edScalarmultBaseCtSpec
      | "ed25519_scalar_reduce" => edScalarReduceCtSpec
      | _ => fun _ _ _ _ _ => False
    | [.bits 64, .bits 64], [.bits 64] =>
      match f with
      | "ed25519_point_decode" => edPointDecodeCtSpec
      | _ => fun _ _ _ _ _ => False
    | [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [] =>
      match f with
      | "ed25519_scalarmult_base_raw" => edScalarmultBaseRawCtSpec
      | _ => fun _ _ _ _ _ => False
    | [.bits 64, .bits 64, .bits 64, .bits 64], [] =>
      match f with
      | "ed25519_scalar_muladd" => edScalarMuladdCtSpec
      | _ => fun _ _ _ _ _ => False
    | [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
      match f with
      | "ed25519_scalarmult_base_bytes" =>
        edBytes2CtSpec "ed25519_scalarmult_base" 32 32 edScalarmultBaseBodyLeak
      | "ed25519_derive_pubkey_bytes" =>
        edBytes2CtSpec "ed25519_derive_pubkey" 32 32 edScalarmultBaseBodyLeak
      | "ed25519_point_double_bytes" =>
        edBytes2CtSpec "ed25519_point_double" 128 128 edPointDoubleBodyLeak
      | "ed25519_encode_point_bytes" =>
        edBytes2CtSpec "ed25519_encode_point" 128 32 edEncodePointBodyLeak
      | "ed25519_scalar_reduce_bytes" =>
        edBytes2CtSpec "ed25519_scalar_reduce" 64 32 edScalarReduceBodyLeak
      | "ed25519_point_add_bytes" =>
        edBytes3CtSpec "ed25519_point_add" 128 128 128 edPointAddBodyLeak
      | "ed25519_scalarmult_bytes" =>
        edBytes3CtSpec "ed25519_scalarmult" 32 128 128 edScalarmultBodyLeak
      | "ed25519_point_decode_bytes" =>
        edBytes2CtSpec "ed25519_point_decode" 32 128 edPointDecodeBodyLeak
      | "ed25519_scalar_muladd_bytes" =>
        edBytes3CtSpec "ed25519_scalar_muladd" 32 64 32
          (fun pout p0 p1 => edScalarMuladdBodyLeak pout p0 p1 (p1 + 32#64))
      | _ => fun _ _ _ _ _ => False
    | _, _ => fun _ _ _ _ _ => False

/-- Public pointer tuple for `ed25519_scalarmult`. -/
structure EdScalarmultPub where
  out : BitVec 64
  pscalar : BitVec 64
  pt : BitVec 64

/-- Secret inputs and heap for `ed25519_scalarmult`. -/
structure EdScalarmultSec where
  ks : List (BitVec 64)
  pt : ExtPoint
  out0 : List (BitVec 64)
  R : Mem 64 → Prop
  m : Mem 64

def edScalarmultValid (pub : EdScalarmultPub) (sec : EdScalarmultSec) : Prop :=
  sec.ks.length = 4 ∧ pointBounds sec.pt ∧ sec.out0.length = 16 ∧
  (array64 pub.out sec.out0 ⋆ pointMemAt pub.pt sec.pt ⋆
    array64 pub.pscalar sec.ks ⋆ sec.R) sec.m

/-- Public pointer tuple for 2-pointer base-scalar entry points
(`ed25519_scalarmult_base`, `ed25519_derive_pubkey`). -/
structure EdBasePub where
  out : BitVec 64
  pscalar : BitVec 64

/-- Secret inputs and heap for 2-pointer base-scalar entry points. -/
structure EdBaseSec where
  ks : List (BitVec 64)
  out0 : List (BitVec 64)
  R : Mem 64 → Prop
  m : Mem 64

def edBaseValid (pub : EdBasePub) (sec : EdBaseSec) : Prop :=
  sec.ks.length = 4 ∧ sec.out0.length = 4 ∧
  (array64 pub.out sec.out0 ⋆ array64 pub.pscalar sec.ks ⋆ sec.R) sec.m

end

public section

/-- Static DOIT audit: all 27 functions in `ed25519Mod` contain zero variable-latency
divisions/modulos or floating-point instructions. -/
theorem ed25519Mod_doitSafe : ed25519Mod.fns.all fnIsDoitSafe = true := by
  t_kernel_rfl

private theorem moduleOkG_of_checkAcyclic {W : Type} {S : ObsSem W} {Γ : WpEnvG W} {M : Module}
    (hcheck : M.checkAcyclic = true)
    (hwf : ∀ fn ∈ M.fns, fn.Wf)
    (hwp : ∀ fn ∈ M.fns, ∀ xs m w Q X,
      Γ.call fn.name fn.as fn.rs xs m w Q X → Func.wpGen S Γ fn.body xs m w Q X) :
    ModuleOkG S Γ M := by
  simp only [Module.checkAcyclic, Bool.and_eq_true] at hcheck
  refine ⟨Module.namesNodup_of_checkNamesNodup hcheck.1, fun pre fn post hsplit => ?_⟩
  have hmem : fn ∈ M.fns := hsplit ▸ by simp
  refine ⟨hwf fn hmem, ?_, hwp fn hmem⟩
  simpa using Module.checkFnsCallsOk_ok M.exits (M.externs.map Extern.sig)
    [] M.fns pre fn post hcheck.2 hsplit

mutual
private theorem wpGen_env_agree_of_callsOk {W : Type} {S : ObsSem W} (hS : S.Mono)
    {Γ Γ' : WpEnvG W} {allowed : List SigEntry} {exits : List Sym}
    {rs : List Ty} {Q : PostG W rs} {X : XPostG W}
    {G : Ctx Val (fun _ => Unit)} {D : Ctx (ContG W) (fun _ => Unit)}
    {e₁ : Expr Val (ContG W) rs} {e₂ : Expr (fun _ => Unit) (fun _ => Unit) rs}
    (hwf : Wf G D e₁ e₂) (hcalls : e₂.callsOk allowed exits)
    (hΓ : ∀ f as bs, (f, as, bs) ∈ allowed →
      ∀ xs m w P E, Γ.call f as bs xs m w P E → Γ'.call f as bs xs m w P E) :
    ∀ m w, wpGen S Γ Q X e₁ m w → wpGen S Γ' Q X e₁ m w := by
  cases hwf with
  | let_ hop hk =>
    cases hop with | mk code _ =>
    intro m w h
    refine OpCode.wp_mono code _ (fun r => ?_) h
    exact hS.let_mono code _ w _ _
      (fun w' => wpGen_env_agree_of_callsOk hS (hk r (Tup.units _)) hcalls hΓ m w')
  | load t _ hk =>
    intro m w ⟨v, hv, h⟩
    exact ⟨v, hv, hS.load_mono t _ w _ _
      (fun w' => wpGen_env_agree_of_callsOk hS (hk v ()) hcalls hΓ m w') h⟩
  | store _ _ hk =>
    intro m w ⟨hok, h⟩
    exact ⟨hok, hS.store_mono _ _ w _ _
      (fun w' => wpGen_env_agree_of_callsOk hS hk hcalls hΓ _ w') h⟩
  | call f _ hk =>
    intro m w h
    refine hS.call_mono f w _ _ (fun w' ⟨P, E, hG, hP, hE⟩ => ?_) h
    exact ⟨P, E, hΓ f _ _ hcalls.1 _ m w' P E hG,
      fun r m' w'' hr =>
        wpGen_env_agree_of_callsOk hS (hk r (Tup.units _)) hcalls.2 hΓ m' w'' (hP r m' w'' hr),
      hE⟩
  | jnz _ ht he =>
    intro m w h
    exact hS.jnz_mono _ w _ _ (fun w' ⟨h1, h0⟩ =>
      ⟨fun hc => wpGen_env_agree_of_callsOk hS ht hcalls.1 hΓ m w' (h1 hc),
       fun hc => wpGen_env_agree_of_callsOk hS he hcalls.2 hΓ m w' (h0 hc)⟩) h
  | jump _ _ | ret _ | exit _ _ | hlt => intro _ _ h; exact h
  | group hb hk =>
    intro m w h Js hc
    exact wpGen_env_agree_of_callsOk hS (hk Js (Tup.units _)) hcalls.2 hΓ m w
      (h Js (closedG_env_agree_of_callsOk hS (hb Js (Tup.units _)) hcalls.1 hΓ hc))

private theorem closedG_env_agree_of_callsOk {W : Type} {S : ObsSem W} (hS : S.Mono)
    {Γ Γ' : WpEnvG W} {allowed : List SigEntry} {exits : List Sym}
    {rs : List Ty} {Q : PostG W rs} {X : XPostG W}
    {G : Ctx Val (fun _ => Unit)} {D : Ctx (ContG W) (fun _ => Unit)}
    {sig : List (List Ty)} {bs₁ : Blocks Val (ContG W) rs sig}
    {bs₂ : Blocks (fun _ => Unit) (fun _ => Unit) rs sig}
    (hwfb : WfB G D bs₁ bs₂) (hcalls : bs₂.callsOk allowed exits)
    (hΓ : ∀ f as bs, (f, as, bs) ∈ allowed →
      ∀ xs m w P E, Γ.call f as bs xs m w P E → Γ'.call f as bs xs m w P E)
    {Js : Tup (ContG W) sig} (hc : ClosedG S Γ' Q X bs₁ Js) :
    ClosedG S Γ Q X bs₁ Js := by
  cases hwfb with
  | nil => trivial
  | cons hbh hbs =>
    exact ⟨fun xs m w hwp =>
        hc.1 xs m w (wpGen_env_agree_of_callsOk hS (hbh xs (Tup.units _)) hcalls.1 hΓ m w hwp),
      closedG_env_agree_of_callsOk hS hbs hcalls.2 hΓ hc.2⟩
end

private def x25519Ed7Sigs : List SigEntry :=
  [X25519.feReduce5Fn, X25519.feSqrFn, X25519.feSqrNFn, X25519.feMulPtFn,
    X25519.feAddPtFn, X25519.feSubPtFn, X25519.feInvFn].map Fn.sig

private theorem x25519CtEnv_agree_ed7 :
    ∀ f as bs, (f, as, bs) ∈ x25519Ed7Sigs →
      ∀ xs m tr Q X, x25519CtEnv.call f as bs xs m tr Q X →
        ed25519CtEnv.call f as bs xs m tr Q X := by
  intro f as bs hmem xs m tr Q X h
  simp only [x25519Ed7Sigs, Fn.sig, X25519.feReduce5Fn, X25519.feSqrFn, X25519.feSqrNFn,
    X25519.feMulPtFn, X25519.feAddPtFn, X25519.feSubPtFn, X25519.feInvFn, List.map_cons,
    List.map_nil, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> exact h

private theorem lift_x25519_ed_ct (fn : Fn) (hwf : fn.Wf)
    (hchk : fn.checkCallsOk x25519Ed7Sigs [] = true)
    (hct : ∀ args m tr Q X, ed25519CtEnv.call fn.name fn.as fn.rs args m tr Q X →
      fn.body.wpGen ObsSem.ct x25519CtEnv args m tr Q X) :
    ∀ args m tr Q X, ed25519CtEnv.call fn.name fn.as fn.rs args m tr Q X →
      fn.body.wpGen ObsSem.ct ed25519CtEnv args m tr Q X :=
  fun args m tr Q X h =>
    wpGen_env_agree_of_callsOk ObsSem.ct_mono
      (hwf Val (fun _ => Unit) (ContG LeakTrace) (fun _ => Unit) args (Tup.units fn.as))
      (Fn.callsOk_of_checkCallsOk hchk) x25519CtEnv_agree_ed7 m tr (hct args m tr Q X h)

private theorem ct_onLoad (t : Ty) (a : BitVec 64) (tr : LeakTrace) (k : LeakTrace → Prop) :
    ObsSem.ct.onLoad t a tr k = k (tr ++ [.load t a]) := rfl
private theorem ct_onStore {t : Ty} (a : BitVec 64) (v : Val t) (tr : LeakTrace)
    (k : LeakTrace → Prop) :
    ObsSem.ct.onStore a v tr k = k (tr ++ [.store t a]) := rfl
private theorem ct_onCall (f : Sym) (tr : LeakTrace) (k : LeakTrace → Prop) :
    ObsSem.ct.onCall f tr k = k (tr ++ [.call f]) := rfl
private theorem ct_onJnz (b : Bool) (tr : LeakTrace) (k : LeakTrace → Prop) :
    ObsSem.ct.onJnz b tr k = k (tr ++ [.branch b]) := rfl
private theorem ct_onJump (tr : LeakTrace) (k : LeakTrace → Prop) :
    ObsSem.ct.onJump tr k = k tr := rfl

private theorem wpGen_load_eq {W : Type} (S : ObsSem W) (Γ : WpEnvG W) {rs : List Ty}
    (Q : PostG W rs) (X : XPostG W) (t : Ty) (a : Arg Val i64)
    (k : Val t → Expr Val (ContG W) rs) (m : Mem 64) (w : W) :
    wpGen S Γ Q X (.load t a k) m w =
      (∃ v, loadVal m t a.val = some v ∧ S.onLoad t a.val w fun w' => wpGen S Γ Q X (k v) m w') :=
  rfl

private theorem wpGen_store_eq {W : Type} (S : ObsSem W) (Γ : WpEnvG W) {rs : List Ty} {t : Ty}
    (Q : PostG W rs) (X : XPostG W) (v : Arg Val t) (a : Arg Val i64)
    (k : Expr Val (ContG W) rs) (m : Mem 64) (w : W) :
    wpGen S Γ Q X (.store v a k) m w =
      (storeOk m t a.val ∧
        S.onStore a.val v.val w fun w' => wpGen S Γ Q X k (storeMem m t a.val v.val) w') :=
  rfl

private theorem wpGen_ct_loop_group {Γ : WpEnvG LeakTrace} {rs ts : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    {bodies : Tup (ContG LeakTrace) [ts] → Blocks Val (ContG LeakTrace) rs [ts]}
    {entry : Tup (ContG LeakTrace) [ts] → Expr Val (ContG LeakTrace) rs}
    (Inv : Nat → Tup Val ts → Mem 64 → LeakTrace → Prop)
    (hbody : ∀ (J : ContG LeakTrace ts) n xs m tr,
      (∀ n' ys m' tr', n' < n → Inv n' ys m' tr' → J ys m' tr') →
      Inv n xs m tr →
      wpGen ObsSem.ct Γ Q X (Blocks.get (bodies (J, ())) .here xs) m tr)
    (hentry : ∀ (J : ContG LeakTrace ts),
      (∀ n xs m tr, Inv n xs m tr → J xs m tr) →
      wpGen ObsSem.ct Γ Q X (entry (J, ())) m tr) :
    wpGen ObsSem.ct Γ Q X (.group (sig := [ts]) bodies entry) m tr := by
  simp only [wpGen]
  intro Js hc
  rcases Js with ⟨J, ⟨⟩⟩
  cases hcons : bodies (J, ()) with
  | cons b bs =>
    have hc' : ∀ xs m tr, wpGen ObsSem.ct Γ Q X (b xs) m tr → J xs m tr := by
      rw [hcons] at hc; exact hc.1
    apply hentry J
    intro n
    induction n using Nat.strongRecOn with
    | _ n ih =>
      intro xs m' tr' hinv
      refine hc' xs m' tr' ?_
      have hb := hbody J n xs m' tr' (fun n' ys m'' tr'' h => ih n' h ys m'' tr'') hinv
      simpa [hcons] using hb

private theorem wpGen_ct_join_group {Γ : WpEnvG LeakTrace} {rs ts : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    {bodies : Tup (ContG LeakTrace) [ts] → Blocks Val (ContG LeakTrace) rs [ts]}
    {entry : Tup (ContG LeakTrace) [ts] → Expr Val (ContG LeakTrace) rs}
    (P : Tup Val ts → Mem 64 → LeakTrace → Prop)
    (hbody : ∀ (J : ContG LeakTrace ts) xs m tr, P xs m tr →
      wpGen ObsSem.ct Γ Q X (Blocks.get (bodies (J, ())) .here xs) m tr)
    (hentry : ∀ (J : ContG LeakTrace ts), (∀ xs m tr, P xs m tr → J xs m tr) →
      wpGen ObsSem.ct Γ Q X (entry (J, ())) m tr) :
    wpGen ObsSem.ct Γ Q X (.group (sig := [ts]) bodies entry) m tr :=
  wpGen_ct_loop_group (fun _ => P) (fun J _ xs m tr _ h => hbody J xs m tr h)
    fun J hJ => hentry J (hJ 0)

private theorem wpGen_ct_loop_break_group {Γ : WpEnvG LeakTrace}
    {rs brkTs lpTs : List Ty} {Q : PostG LeakTrace rs} {X : XPostG LeakTrace}
    {m : Mem 64} {tr : LeakTrace}
    {outerBodies : Tup (ContG LeakTrace) [brkTs] → Blocks Val (ContG LeakTrace) rs [brkTs]}
    {innerBodies : Tup (ContG LeakTrace) [brkTs] → Tup (ContG LeakTrace) [lpTs] →
      Blocks Val (ContG LeakTrace) rs [lpTs]}
    {innerEntry : Tup (ContG LeakTrace) [brkTs] → Tup (ContG LeakTrace) [lpTs] →
      Expr Val (ContG LeakTrace) rs}
    (BrkPost : Tup Val brkTs → Mem 64 → LeakTrace → Prop)
    (Inv : Nat → Tup Val lpTs → Mem 64 → LeakTrace → Prop)
    (hafter : ∀ (B : ContG LeakTrace brkTs) xs m tr, BrkPost xs m tr →
      wpGen ObsSem.ct Γ Q X (Blocks.get (outerBodies (B, ())) .here xs) m tr)
    (hbody : ∀ (B : ContG LeakTrace brkTs) (L : ContG LeakTrace lpTs) n xs m tr,
      (∀ r m' tr', BrkPost r m' tr' → B r m' tr') →
      (∀ n' ys m' tr', n' < n → Inv n' ys m' tr' → L ys m' tr') →
      Inv n xs m tr →
      wpGen ObsSem.ct Γ Q X (Blocks.get (innerBodies (B, ()) (L, ())) .here xs) m tr)
    (hentry : ∀ (B : ContG LeakTrace brkTs) (L : ContG LeakTrace lpTs),
      (∀ r m' tr', BrkPost r m' tr' → B r m' tr') →
      (∀ n xs m' tr', Inv n xs m' tr' → L xs m' tr') →
      wpGen ObsSem.ct Γ Q X (innerEntry (B, ()) (L, ())) m tr) :
    wpGen ObsSem.ct Γ Q X (.group (sig := [brkTs]) outerBodies
      (fun oJs => .group (sig := [lpTs]) (innerBodies oJs) (innerEntry oJs))) m tr :=
  wpGen_ct_join_group BrkPost hafter fun B hB =>
    wpGen_ct_loop_group Inv (fun L n xs m tr hL hinv => hbody B L n xs m tr hB hL hinv)
      fun L hL => hentry B L hB hL

private theorem wpGen_ct_copy {Γ rs Q X m tr} (a : Arg Val i64)
    (k : (BitVec 64 × Unit) → Expr Val (ContG LeakTrace) rs)
    (hk : ∀ v, wpGen ObsSem.ct Γ Q X (k (v, ())) m tr) :
    wpGen ObsSem.ct Γ Q X (.let_ ⟨.copy i64, (a, ())⟩ k) m tr := ⟨rfl, hk _⟩

private theorem wpGen_ct_select {Γ rs Q X m tr} (c : Arg Val .bool) (x y : Arg Val i64)
    (k : (BitVec 64 × Unit) → Expr Val (ContG LeakTrace) rs)
    (hk : ∀ v, wpGen ObsSem.ct Γ Q X (k (v, ())) m tr) :
    wpGen ObsSem.ct Γ Q X (.let_ ⟨.select i64, (c, x, y, ())⟩ k) m tr := ⟨rfl, hk _⟩

private theorem wpGen_ct_umulw {Γ rs Q X m tr} (a b : Arg Val i64)
    (k : (BitVec 64 × BitVec 64 × Unit) → Expr Val (ContG LeakTrace) rs)
    (hk : ∀ lo hi, wpGen ObsSem.ct Γ Q X (k (lo, hi, ())) m tr) :
    wpGen ObsSem.ct Γ Q X (.let_ ⟨.umulw 64, (a, b, ())⟩ k) m tr := ⟨rfl, hk _ _⟩

private theorem wpGen_ct_addc {Γ rs Q X m tr} (a b : Arg Val i64) (c : Arg Val .bool)
    (k : (BitVec 64 × Bool × Unit) → Expr Val (ContG LeakTrace) rs)
    (hk : ∀ s cout, wpGen ObsSem.ct Γ Q X (k (s, cout, ())) m tr) :
    wpGen ObsSem.ct Γ Q X (.let_ ⟨.addc 64, (a, b, c, ())⟩ k) m tr := ⟨rfl, hk _ _⟩

private theorem wpGen_ct_subb {Γ rs Q X m tr} (a b : Arg Val i64) (c : Arg Val .bool)
    (k : (BitVec 64 × Bool × Unit) → Expr Val (ContG LeakTrace) rs)
    (hk : ∀ d bout, wpGen ObsSem.ct Γ Q X (k (d, bout, ())) m tr) :
    wpGen ObsSem.ct Γ Q X (.let_ ⟨.subb 64, (a, b, c, ())⟩ k) m tr := ⟨rfl, hk _ _⟩

private theorem wpGen_ct_bin {Γ : WpEnvG LeakTrace} {rs : List Ty}
    (c : OpCode [i64, i64] [i64]) (hdoit : OpCode.isDoitSafe c = true)
    (hwp : ∀ (a b : BitVec 64) (K : BitVec 64 × Unit → Prop),
      (∀ v, K (v, ())) → OpCode.wp c (a, b, ()) K)
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    (x y : Arg Val i64) (k : (BitVec 64 × Unit) → Expr Val (ContG LeakTrace) rs)
    (hk : ∀ v, wpGen ObsSem.ct Γ Q X (k (v, ())) m tr) :
    wpGen ObsSem.ct Γ Q X (.let_ ⟨c, (x, y, ())⟩ k) m tr := by
  dsimp only [wpGen, ObsSem.ct, Op.wp, vals]
  exact hwp _ _ _ fun v => ⟨hdoit, hk v⟩

private theorem wpGen_ct_add {Γ rs Q X m tr} (x y : Arg Val i64)
    (k : (BitVec 64 × Unit) → Expr Val (ContG LeakTrace) rs)
    (hk : wpGen ObsSem.ct Γ Q X (k (x.val + y.val, ())) m tr) :
    wpGen ObsSem.ct Γ Q X (.let_ ⟨.add i64, (x, y, ())⟩ k) m tr := by
  dsimp only [wpGen, ObsSem.ct, Op.wp, OpCode.wp, Ty.hasFloat, vals, Arg.val, lift2]
  exact ⟨rfl, hk⟩

private theorem wpGen_ct_sub {Γ rs Q X m tr} (x y : Arg Val i64)
    (k : (BitVec 64 × Unit) → Expr Val (ContG LeakTrace) rs)
    (hk : wpGen ObsSem.ct Γ Q X (k (x.val - y.val, ())) m tr) :
    wpGen ObsSem.ct Γ Q X (.let_ ⟨.sub i64, (x, y, ())⟩ k) m tr := by
  dsimp only [wpGen, ObsSem.ct, Op.wp, OpCode.wp, Ty.hasFloat, vals, Arg.val, lift2]
  exact ⟨rfl, hk⟩

private theorem wpGen_ct_and {Γ rs Q X m tr} (x y : Arg Val i64)
    (k : (BitVec 64 × Unit) → Expr Val (ContG LeakTrace) rs)
    (hk : ∀ v, wpGen ObsSem.ct Γ Q X (k (v, ())) m tr) :
    wpGen ObsSem.ct Γ Q X (.let_ ⟨.and i64, (x, y, ())⟩ k) m tr :=
  wpGen_ct_bin (.and i64) rfl (fun _ _ _ h => h _) x y k hk

private theorem wpGen_ct_or {Γ rs Q X m tr} (x y : Arg Val i64)
    (k : (BitVec 64 × Unit) → Expr Val (ContG LeakTrace) rs)
    (hk : ∀ v, wpGen ObsSem.ct Γ Q X (k (v, ())) m tr) :
    wpGen ObsSem.ct Γ Q X (.let_ ⟨.or i64, (x, y, ())⟩ k) m tr :=
  wpGen_ct_bin (.or i64) rfl (fun _ _ _ h => h _) x y k hk

private theorem wpGen_ct_xor {Γ rs Q X m tr} (x y : Arg Val i64)
    (k : (BitVec 64 × Unit) → Expr Val (ContG LeakTrace) rs)
    (hk : ∀ v, wpGen ObsSem.ct Γ Q X (k (v, ())) m tr) :
    wpGen ObsSem.ct Γ Q X (.let_ ⟨.xor i64, (x, y, ())⟩ k) m tr :=
  wpGen_ct_bin (.xor i64) rfl (fun _ _ _ h => h _) x y k hk

private theorem wpGen_ct_shl {Γ rs Q X m tr} (x y : Arg Val i64)
    (k : (BitVec 64 × Unit) → Expr Val (ContG LeakTrace) rs)
    (hk : ∀ v, wpGen ObsSem.ct Γ Q X (k (v, ())) m tr) :
    wpGen ObsSem.ct Γ Q X (.let_ ⟨.shl i64, (x, y, ())⟩ k) m tr :=
  wpGen_ct_bin (.shl i64) rfl (fun _ _ _ h => by dsimp only [OpCode.wp, Ty.hasFloat]; exact h _)
    x y k hk

private theorem wpGen_ct_lshr {Γ rs Q X m tr} (x y : Arg Val i64)
    (k : (BitVec 64 × Unit) → Expr Val (ContG LeakTrace) rs)
    (hk : ∀ v, wpGen ObsSem.ct Γ Q X (k (v, ())) m tr) :
    wpGen ObsSem.ct Γ Q X (.let_ ⟨.lshr i64, (x, y, ())⟩ k) m tr :=
  wpGen_ct_bin (.lshr i64) rfl (fun _ _ _ h => by dsimp only [OpCode.wp, Ty.hasFloat]; exact h _)
    x y k hk

private theorem wpGen_ct_add_off {Γ rs Q X m tr} {x c : BitVec 64} (c' : BitVec 64)
    {k : (BitVec 64 × Unit) → Expr Val (ContG LeakTrace) rs}
    (hk : wpGen ObsSem.ct Γ Q X (k (x + c', ())) m tr) (hc : c = c' := by rfl) :
    wpGen ObsSem.ct Γ Q X (.let_ ⟨.add i64, (Arg.var x, Arg.imm c, ())⟩ k) m tr := by
  subst hc
  dsimp only [wpGen, ObsSem.ct, Op.wp, OpCode.wp, Ty.hasFloat, vals, Arg.val, lift2]
  exact ⟨rfl, hk⟩

private theorem wpGen_ct_add_imm_off {Γ rs Q X m tr} {c x : BitVec 64} (c' : BitVec 64)
    {k : (BitVec 64 × Unit) → Expr Val (ContG LeakTrace) rs}
    (hk : wpGen ObsSem.ct Γ Q X (k (x + c', ())) m tr) (hc : c = c' := by rfl) :
    wpGen ObsSem.ct Γ Q X (.let_ ⟨.add i64, (Arg.imm c, Arg.var x, ())⟩ k) m tr := by
  subst hc
  dsimp only [wpGen, ObsSem.ct, Op.wp, OpCode.wp, Ty.hasFloat, vals, Arg.val, lift2]
  rw [BitVec.add_comm x c] at hk
  exact ⟨rfl, hk⟩

private theorem wpGen_ct_sub_one {Γ rs Q X m tr} (n : Nat) (hn : 1 ≤ n) {c : BitVec 64}
    {k : (BitVec 64 × Unit) → Expr Val (ContG LeakTrace) rs}
    (hk : wpGen ObsSem.ct Γ Q X (k (BitVec.ofNat 64 (n - 1), ())) m tr)
    (hc : c = (1 : BitVec 64) := by rfl) :
    wpGen ObsSem.ct Γ Q X
      (.let_ ⟨.sub i64, (Arg.var (BitVec.ofNat 64 n), Arg.imm c, ())⟩ k) m tr := by
  subst hc
  have hsub : BitVec.ofNat 64 n - (1 : BitVec 64) = BitVec.ofNat 64 (n - 1) := by
    cases n with
    | zero => omega
    | succ n' => rw [Nat.succ_sub_one, BitVec.ofNat_add]; exact BitVec.add_sub_cancel _ _
  dsimp only [wpGen, ObsSem.ct, Op.wp, OpCode.wp, Ty.hasFloat, vals, Arg.val, lift2]
  rw [← hsub] at hk
  exact ⟨rfl, hk⟩

private theorem wpGen_ct_jnz {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    (c : Arg Val .bool) (t e : Expr Val (ContG LeakTrace) rs)
    (ht : c.val = true → wpGen ObsSem.ct Γ Q X t m (tr ++ [.branch true]))
    (he : c.val = false → wpGen ObsSem.ct Γ Q X e m (tr ++ [.branch false])) :
    wpGen ObsSem.ct Γ Q X (.jnz c t e) m tr := by
  dsimp only [wpGen]; rw [ct_onJnz]
  cases hc : c.val
  · exact ⟨fun h => absurd h Bool.false_ne_true, fun _ => he hc⟩
  · exact ⟨fun _ => ht hc, fun h => Bool.noConfusion h⟩

private theorem wpGen_ct_cmp {Γ rs Q X m tr} (o : CmpOp) (h : Ty.bool = i64.mask)
    (x y : Arg Val i64) (k : (Bool × Unit) → Expr Val (ContG LeakTrace) rs)
    (hk : wpGen ObsSem.ct Γ Q X (k (o.evalBits x.val y.val, ())) m tr) :
    wpGen ObsSem.ct Γ Q X (.let_ ⟨.cmp o i64 .bool h, (x, y, ())⟩ k) m tr := by
  dsimp only [wpGen, ObsSem.ct, Op.wp, OpCode.wp, Ty.hasFloat, vals, Arg.val, liftCmp]
  refine ⟨?_, hk⟩
  cases o <;> rfl

private theorem list4_bv_eq {xs : List (BitVec 64)} (h : xs.length = 4) :
    ∃ x0 x1 x2 x3, xs = [x0, x1, x2, x3] := by
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | _⟩⟩⟩⟩ <;> simp at h
  exact ⟨x0, x1, x2, x3, rfl⟩

local macro "step_limbs_ct" : tactic => `(tactic|
  repeat (first
    | refine wpGen_ct_umulw _ _ _ fun _ _ => ?_
    | refine wpGen_ct_addc _ _ _ _ fun _ _ => ?_
    | refine wpGen_ct_subb _ _ _ _ fun _ _ => ?_
    | refine wpGen_ct_copy _ _ fun _ => ?_))

private theorem load4K_ct {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    {p : BitVec 64} {xs : List (BitVec 64)} {R : Mem 64 → Prop}
    {k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Expr Val (ContG LeakTrace) rs}
    (hxs : xs.length = 4) (hm : (array64 p xs ⋆ R) m)
    (hk : ∀ x0 x1 x2 x3, wpGen ObsSem.ct Γ Q X (k x0 x1 x2 x3) m (tr ++ load4Leak p)) :
    wpGen ObsSem.ct Γ Q X (load4K p k) m tr := by
  obtain ⟨x0, x1, x2, x3, rfl⟩ := list4_bv_eq hxs
  unfold load4K
  rw [wpGen_load_eq]
  refine ⟨x0, by simpa using loadVal_array64 (i := 0) (by simp) hm, ?_⟩; rw [ct_onLoad]
  refine wpGen_ct_add _ _ _ ?_
  rw [wpGen_load_eq]
  refine ⟨x1, by simpa using loadVal_array64 (i := 1) (by simp) hm, ?_⟩; rw [ct_onLoad]
  refine wpGen_ct_add _ _ _ ?_
  rw [wpGen_load_eq]
  refine ⟨x2, by simpa using loadVal_array64 (i := 2) (by simp) hm, ?_⟩; rw [ct_onLoad]
  refine wpGen_ct_add _ _ _ ?_
  rw [wpGen_load_eq]
  refine ⟨x3, by simpa using loadVal_array64 (i := 3) (by simp) hm, ?_⟩; rw [ct_onLoad]
  simpa only [load4Leak, Arg.val, List.append_assoc, List.cons_append, List.nil_append]
    using hk x0 x1 x2 x3

private theorem store4K_ct {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    {p : BitVec 64} {old : List (BitVec 64)} {x0 x1 x2 x3 : BitVec 64} {R : Mem 64 → Prop}
    {k : Expr Val (ContG LeakTrace) rs}
    (hlen : old.length = 4) (hm : (array64 p old ⋆ R) m)
    (hk : ∀ m', (array64 p [x0, x1, x2, x3] ⋆ R) m' →
      wpGen ObsSem.ct Γ Q X k m' (tr ++ store4Leak p)) :
    wpGen ObsSem.ct Γ Q X (store4K p x0 x1 x2 x3 k) m tr := by
  obtain ⟨o0, o1, o2, o3, rfl⟩ := list4_bv_eq hlen
  unfold store4K
  obtain ⟨h0, hm⟩ := store_array64 x0 (i := 0) (by simp) hm
  rw [show p + BitVec.ofNat 64 (8 * 0) = p by simp] at h0 hm
  obtain ⟨h1, hm⟩ := store_array64 x1 (i := 1) (by simp) hm
  obtain ⟨h2, hm⟩ := store_array64 x2 (i := 2) (by simp) hm
  obtain ⟨h3, hm⟩ := store_array64 x3 (i := 3) (by simp) hm
  rw [wpGen_store_eq]; refine ⟨h0, ?_⟩; rw [ct_onStore]
  refine wpGen_ct_add _ _ _ ?_
  rw [wpGen_store_eq]; refine ⟨h1, ?_⟩; rw [ct_onStore]
  refine wpGen_ct_add _ _ _ ?_
  rw [wpGen_store_eq]; refine ⟨h2, ?_⟩; rw [ct_onStore]
  refine wpGen_ct_add _ _ _ ?_
  rw [wpGen_store_eq]; refine ⟨h3, ?_⟩; rw [ct_onStore]
  simpa only [store4Leak, Arg.val, List.append_assoc, List.cons_append, List.nil_append]
    using hk _ (by simpa using hm)

private theorem array64_split16 {p : BitVec 64} {xs : List (BitVec 64)} (h : xs.length = 16) :
    ∃ x0s x1s x2s x3s : List (BitVec 64),
      x0s.length = 4 ∧ x1s.length = 4 ∧ x2s.length = 4 ∧ x3s.length = 4 ∧
      xs = x0s ++ x1s ++ x2s ++ x3s ∧
      array64 p xs = array64 p x0s ⋆ array64 (p + 32#64) x1s ⋆
        array64 (p + 64#64) x2s ⋆ array64 (p + 96#64) x3s := by
  let x0s := xs.take 4
  let r1 := xs.drop 4
  let x1s := r1.take 4
  let r2 := r1.drop 4
  let x2s := r2.take 4
  let x3s := r2.drop 4
  have h0 : x0s.length = 4 := by simp [x0s, h]
  have hr1 : r1.length = 12 := by simp [r1, h]
  have h1 : x1s.length = 4 := by simp [x1s, hr1]
  have hr2 : r2.length = 8 := by simp [r2, hr1]
  have h2 : x2s.length = 4 := by simp [x2s, hr2]
  have h3 : x3s.length = 4 := by simp [x3s, hr2]
  have hcat : xs = (x0s ++ x1s ++ x2s) ++ x3s := by
    dsimp only [x3s, x2s, r2, x1s, r1, x0s]
    rw [List.append_assoc, List.take_append_drop, List.append_assoc,
      List.take_append_drop, List.take_append_drop]
  refine ⟨x0s, x1s, x2s, x3s, h0, h1, h2, h3, by simp [hcat, List.append_assoc], ?_⟩
  have heq1 := array64_append p (x0s ++ x1s ++ x2s) x3s
  have heq2 := array64_append p (x0s ++ x1s) x2s
  have heq3 := array64_append p x0s x1s
  rw [← hcat] at heq1
  rw [heq2, heq3] at heq1
  simpa only [List.length_append, h0, h1, h2, h3] using heq1

private theorem array64_reassemble16 {p : BitVec 64} {a0 a1 a2 a3 : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} (h0 : a0.length = 4) (h1 : a1.length = 4)
    (h2 : a2.length = 4) (h3 : a3.length = 4)
    (hm : (array64 p a0 ⋆ array64 (p + 32#64) a1 ⋆
      array64 (p + 64#64) a2 ⋆ array64 (p + 96#64) a3 ⋆ R) m) :
    (a0 ++ a1 ++ a2 ++ a3).length = 16 ∧ (array64 p (a0 ++ a1 ++ a2 ++ a3) ⋆ R) m := by
  refine ⟨by simp [h0, h1, h2, h3], ?_⟩
  have ha := array64_append p (a0 ++ a1 ++ a2) a3
  have hb := array64_append p (a0 ++ a1) a2
  have hc := array64_append p a0 a1
  simp only [List.length_append, h0, h1, h2] at ha hb hc
  rw [ha, hb, hc]
  exact sep_ac (by ac_rfl) hm

private theorem load128K_ct {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    {p : BitVec 64} {xs : List (BitVec 64)} {R : Mem 64 → Prop}
    {k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 →
      BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 →
      BitVec 64 → BitVec 64 → Expr Val (ContG LeakTrace) rs}
    (hxs : xs.length = 16) (hm : (array64 p xs ⋆ R) m)
    (hk : ∀ x0 x1 x2 x3 y0 y1 y2 y3 z0 z1 z2 z3 t0 t1 t2 t3,
      wpGen ObsSem.ct Γ Q X
        (k x0 x1 x2 x3 y0 y1 y2 y3 z0 z1 z2 z3 t0 t1 t2 t3) m (tr ++ load128Leak p)) :
    wpGen ObsSem.ct Γ Q X (load128K p k) m tr := by
  obtain ⟨x0s, x1s, x2s, x3s, h0, h1, h2, h3, _, hsplit⟩ := array64_split16 hxs
  rw [hsplit] at hm
  unfold load128K
  have hm0 : (array64 p x0s ⋆
      (array64 (p + 32#64) x1s ⋆ array64 (p + 64#64) x2s ⋆ array64 (p + 96#64) x3s ⋆ R)) m :=
    sep_ac (by ac_rfl) hm
  have hm1 : (array64 (p + 32#64) x1s ⋆
      (array64 p x0s ⋆ array64 (p + 64#64) x2s ⋆ array64 (p + 96#64) x3s ⋆ R)) m :=
    sep_ac (by ac_rfl) hm
  have hm2 : (array64 (p + 64#64) x2s ⋆
      (array64 p x0s ⋆ array64 (p + 32#64) x1s ⋆ array64 (p + 96#64) x3s ⋆ R)) m :=
    sep_ac (by ac_rfl) hm
  have hm3 : (array64 (p + 96#64) x3s ⋆
      (array64 p x0s ⋆ array64 (p + 32#64) x1s ⋆ array64 (p + 64#64) x2s ⋆ R)) m :=
    sep_ac (by ac_rfl) hm
  refine load4K_ct h0 hm0 fun x0 x1 x2 x3 => ?_
  refine wpGen_ct_add_off 32#64 ?_; dsimp only
  refine load4K_ct h1 hm1 fun y0 y1 y2 y3 => ?_
  refine wpGen_ct_add_off 64#64 ?_; dsimp only
  refine load4K_ct h2 hm2 fun z0 z1 z2 z3 => ?_
  refine wpGen_ct_add_off 96#64 ?_; dsimp only
  refine load4K_ct h3 hm3 fun t0 t1 t2 t3 => ?_
  simpa only [load128Leak, List.append_assoc] using
    hk x0 x1 x2 x3 y0 y1 y2 y3 z0 z1 z2 z3 t0 t1 t2 t3

private theorem store128K_ct {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    {p : BitVec 64} {old : List (BitVec 64)}
    (x0 x1 x2 x3 y0 y1 y2 y3 z0 z1 z2 z3 t0 t1 t2 t3 : BitVec 64)
    {R : Mem 64 → Prop} {k : Expr Val (ContG LeakTrace) rs}
    (hlen : old.length = 16) (hm : (array64 p old ⋆ R) m)
    (hk : ∀ out1 : List (BitVec 64), ∀ m', out1.length = 16 → (array64 p out1 ⋆ R) m' →
      wpGen ObsSem.ct Γ Q X k m' (tr ++ store128Leak p)) :
    wpGen ObsSem.ct Γ Q X
      (store128K p x0 x1 x2 x3 y0 y1 y2 y3 z0 z1 z2 z3 t0 t1 t2 t3 k) m tr := by
  obtain ⟨o0, o1, o2, o3, h0, h1, h2, h3, _, hsplit⟩ := array64_split16 hlen
  rw [hsplit] at hm
  unfold store128K
  refine store4K_ct h0 (R := array64 (p + 32#64) o1 ⋆ array64 (p + 64#64) o2 ⋆
      array64 (p + 96#64) o3 ⋆ R) (sep_ac (by ac_rfl) hm) fun m1 hm1 => ?_
  refine wpGen_ct_add_off 32#64 ?_; dsimp only
  refine store4K_ct h1 (R := array64 p [x0, x1, x2, x3] ⋆ array64 (p + 64#64) o2 ⋆
      array64 (p + 96#64) o3 ⋆ R) (sep_ac (by ac_rfl) hm1) fun m2 hm2 => ?_
  refine wpGen_ct_add_off 64#64 ?_; dsimp only
  refine store4K_ct h2 (R := array64 p [x0, x1, x2, x3] ⋆
      array64 (p + 32#64) [y0, y1, y2, y3] ⋆ array64 (p + 96#64) o3 ⋆ R)
      (sep_ac (by ac_rfl) hm2) fun m3 hm3 => ?_
  refine wpGen_ct_add_off 96#64 ?_; dsimp only
  refine store4K_ct h3 (R := array64 p [x0, x1, x2, x3] ⋆
      array64 (p + 32#64) [y0, y1, y2, y3] ⋆ array64 (p + 64#64) [z0, z1, z2, z3] ⋆ R)
      (sep_ac (by ac_rfl) hm3) fun m4 hm4 => ?_
  obtain ⟨houtLen, hmOut⟩ := array64_reassemble16 (p := p) (a0 := [x0, x1, x2, x3])
    (a1 := [y0, y1, y2, y3]) (a2 := [z0, z1, z2, z3]) (a3 := [t0, t1, t2, t3]) (R := R)
    rfl rfl rfl rfl (sep_ac (by ac_rfl) hm4)
  simpa only [store128Leak, List.append_assoc] using hk _ m4 houtLen hmOut

private theorem select4K_ct {Γ rs Q X m tr} (c : Bool) (x0 x1 x2 x3 y0 y1 y2 y3 : BitVec 64)
    (k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Expr Val (ContG LeakTrace) rs)
    (hk : ∀ r0 r1 r2 r3, wpGen ObsSem.ct Γ Q X (k r0 r1 r2 r3) m tr) :
    wpGen ObsSem.ct Γ Q X (select4K c x0 x1 x2 x3 y0 y1 y2 y3 k) m tr := by
  unfold select4K
  refine wpGen_ct_select _ _ _ _ fun _ => wpGen_ct_select _ _ _ _ fun _ =>
    wpGen_ct_select _ _ _ _ fun _ => wpGen_ct_select _ _ _ _ fun _ => hk _ _ _ _

private theorem const4K_ct {Γ rs Q X m tr} (c0 c1 c2 c3 : BitVec 64)
    (k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Expr Val (ContG LeakTrace) rs)
    (hk : ∀ r0 r1 r2 r3, wpGen ObsSem.ct Γ Q X (k r0 r1 r2 r3) m tr) :
    wpGen ObsSem.ct Γ Q X (const4K c0 c1 c2 c3 k) m tr := by
  unfold const4K; step_limbs_ct; exact hk _ _ _ _

private theorem condSubLK_ct {Γ rs Q X m tr} (x0 x1 x2 x3 : BitVec 64)
    (k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Expr Val (ContG LeakTrace) rs)
    (hk : ∀ r0 r1 r2 r3, wpGen ObsSem.ct Γ Q X (k r0 r1 r2 r3) m tr) :
    wpGen ObsSem.ct Γ Q X (condSubLK x0 x1 x2 x3 k) m tr := by
  unfold condSubLK; step_limbs_ct; exact select4K_ct _ _ _ _ _ _ _ _ _ _ hk

private theorem add4K_ct {Γ rs Q X m tr} (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64)
    (k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Bool → Expr Val (ContG LeakTrace) rs)
    (hk : ∀ s0 s1 s2 s3 c3, wpGen ObsSem.ct Γ Q X (k s0 s1 s2 s3 c3) m tr) :
    wpGen ObsSem.ct Γ Q X (add4K a0 a1 a2 a3 b0 b1 b2 b3 k) m tr := by
  unfold add4K; step_limbs_ct; exact hk _ _ _ _ _

private theorem sub4K_ct {Γ rs Q X m tr} (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64)
    (k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Bool → Expr Val (ContG LeakTrace) rs)
    (hk : ∀ d0 d1 d2 d3 w3, wpGen ObsSem.ct Γ Q X (k d0 d1 d2 d3 w3) m tr) :
    wpGen ObsSem.ct Γ Q X (sub4K a0 a1 a2 a3 b0 b1 b2 b3 k) m tr := by
  unfold sub4K; step_limbs_ct; exact hk _ _ _ _ _

private theorem mulRow0K_ct {Γ rs Q X m tr} (a0 a1 a2 a3 b0 : BitVec 64)
    (k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Expr Val (ContG LeakTrace) rs)
    (hk : ∀ r0 r1 r2 r3 r4, wpGen ObsSem.ct Γ Q X (k r0 r1 r2 r3 r4) m tr) :
    wpGen ObsSem.ct Γ Q X (mulRow0K a0 a1 a2 a3 b0 k) m tr := by
  unfold mulRow0K; step_limbs_ct; exact hk _ _ _ _ _

private theorem mulRowAccK_ct {Γ rs Q X m tr}
    (a0 a1 a2 a3 bj acc0 acc1 acc2 acc3 : BitVec 64)
    (k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Expr Val (ContG LeakTrace) rs)
    (hk : ∀ o0 o1 o2 o3 o4, wpGen ObsSem.ct Γ Q X (k o0 o1 o2 o3 o4) m tr) :
    wpGen ObsSem.ct Γ Q X (mulRowAccK a0 a1 a2 a3 bj acc0 acc1 acc2 acc3 k) m tr := by
  unfold mulRowAccK; step_limbs_ct; exact hk _ _ _ _ _

private theorem mul4x4RegK_ct {Γ rs Q X m tr} (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64)
    (k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 →
      BitVec 64 → Expr Val (ContG LeakTrace) rs)
    (hk : ∀ r0 r1 r2 r3 r4 r5 r6 r7, wpGen ObsSem.ct Γ Q X (k r0 r1 r2 r3 r4 r5 r6 r7) m tr) :
    wpGen ObsSem.ct Γ Q X (X25519.mul4x4RegK a0 a1 a2 a3 b0 b1 b2 b3 k) m tr := by
  unfold X25519.mul4x4RegK
  refine mulRow0K_ct a0 a1 a2 a3 b0 _ fun _ _ _ _ _ =>
    mulRowAccK_ct _ _ _ _ _ _ _ _ _ _ fun _ _ _ _ _ =>
    mulRowAccK_ct _ _ _ _ _ _ _ _ _ _ fun _ _ _ _ _ =>
    mulRowAccK_ct _ _ _ _ _ _ _ _ _ _ fun r3 r4 r5 r6 r7 => hk _ _ _ r3 r4 r5 r6 r7

private theorem shr252To3K_ct {Γ rs Q X m tr} (w3 w4 w5 w6 : BitVec 64)
    (k : BitVec 64 → BitVec 64 → BitVec 64 → Expr Val (ContG LeakTrace) rs)
    (hk : ∀ a0 a1 a2, wpGen ObsSem.ct Γ Q X (k a0 a1 a2) m tr) :
    wpGen ObsSem.ct Γ Q X (shr252To3K w3 w4 w5 w6 k) m tr := by
  unfold shr252To3K
  refine wpGen_ct_lshr _ _ _ fun _ => wpGen_ct_shl _ _ _ fun _ => wpGen_ct_or _ _ _ fun _ =>
    wpGen_ct_lshr _ _ _ fun _ => wpGen_ct_shl _ _ _ fun _ => wpGen_ct_or _ _ _ fun _ =>
    wpGen_ct_lshr _ _ _ fun _ => wpGen_ct_shl _ _ _ fun _ => wpGen_ct_or _ _ _ fun _ =>
    hk _ _ _

private theorem edScalarReduce8K_ct {Γ rs Q X m tr} (x0 x1 x2 x3 x4 x5 x6 x7 : BitVec 64)
    (k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Expr Val (ContG LeakTrace) rs)
    (hk : ∀ r0 r1 r2 r3, wpGen ObsSem.ct Γ Q X (k r0 r1 r2 r3) m tr) :
    wpGen ObsSem.ct Γ Q X (edScalarReduce8K x0 x1 x2 x3 x4 x5 x6 x7 k) m tr := by
  unfold edScalarReduce8K
  refine const4K_ct _ _ _ _ _ fun _ _ _ _ => mulRow0K_ct _ _ _ _ _ _ fun _ _ _ _ _ =>
    mulRowAccK_ct _ _ _ _ _ _ _ _ _ _ fun _ _ _ _ _ =>
    add4K_ct _ _ _ _ _ _ _ _ _ fun _ _ _ _ _ =>
    wpGen_ct_addc _ _ _ _ fun _ _ => wpGen_ct_addc _ _ _ _ fun _ _ =>
    wpGen_ct_select _ _ _ _ fun _ => shr252To3K_ct _ _ _ _ _ fun _ _ _ =>
    const4K_ct _ _ _ _ _ fun _ _ _ _ => mulRow0K_ct _ _ _ _ _ _ fun _ _ _ _ _ =>
    mulRowAccK_ct _ _ _ _ _ _ _ _ _ _ fun _ _ _ _ _ =>
    mulRowAccK_ct _ _ _ _ _ _ _ _ _ _ fun _ _ _ _ _ =>
    shr252To3K_ct _ _ _ _ _ fun _ _ _ => const4K_ct _ _ _ _ _ fun _ _ _ _ =>
    mulRow0K_ct _ _ _ _ _ _ fun _ _ _ _ _ =>
    mulRowAccK_ct _ _ _ _ _ _ _ _ _ _ fun _ _ _ _ _ =>
    mulRowAccK_ct _ _ _ _ _ _ _ _ _ _ fun _ _ _ _ _ =>
    sub4K_ct _ _ _ _ _ _ _ _ _ fun _ _ _ _ _ =>
    condSubLK_ct _ _ _ _ _ fun _ _ _ _ => condSubLK_ct _ _ _ _ _ hk

private theorem feEq4K_ct {Γ rs Q X m tr} (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64)
    (k : Bool → Expr Val (ContG LeakTrace) rs)
    (hk : ∀ b, wpGen ObsSem.ct Γ Q X (k b) m tr) :
    wpGen ObsSem.ct Γ Q X (feEq4K a0 a1 a2 a3 b0 b1 b2 b3 k) m tr := by
  unfold feEq4K
  refine wpGen_ct_xor _ _ _ fun _ => wpGen_ct_xor _ _ _ fun _ => wpGen_ct_xor _ _ _ fun _ =>
    wpGen_ct_xor _ _ _ fun _ => wpGen_ct_or _ _ _ fun _ => wpGen_ct_or _ _ _ fun _ =>
    wpGen_ct_or _ _ _ fun _ => wpGen_ct_cmp _ _ _ _ _ (hk _)

private theorem decodeOkK_ct {Γ rs Q X m tr} (inR eqP eqN x0Z : Bool) (sb : BitVec 64)
    (k : BitVec 64 → Expr Val (ContG LeakTrace) rs)
    (hk : ∀ okB, wpGen ObsSem.ct Γ Q X (k okB) m tr) :
    wpGen ObsSem.ct Γ Q X (decodeOkK inR eqP eqN x0Z sb k) m tr := by
  unfold decodeOkK
  refine wpGen_ct_select _ _ _ _ fun _ => wpGen_ct_select _ _ _ _ fun _ =>
    wpGen_ct_select _ _ _ _ fun _ => wpGen_ct_or _ _ _ fun _ =>
    wpGen_ct_select _ _ _ _ fun _ => wpGen_ct_and _ _ _ fun _ =>
    wpGen_ct_xor _ _ _ fun _ => wpGen_ct_and _ _ _ fun _ =>
    wpGen_ct_and _ _ _ fun _ => hk _

private theorem clampScalar4K_ct {Γ rs Q X m tr} (s0 s1 s2 s3 : BitVec 64)
    (k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Expr Val (ContG LeakTrace) rs)
    (hk : ∀ k0 k1 k2 k3, wpGen ObsSem.ct Γ Q X (k k0 k1 k2 k3) m tr) :
    wpGen ObsSem.ct Γ Q X (clampScalar4K s0 s1 s2 s3 k) m tr := by
  unfold clampScalar4K
  refine wpGen_ct_and _ _ _ fun _ => wpGen_ct_and _ _ _ fun _ =>
    wpGen_ct_or _ _ _ fun _ => hk _ _ _ _

private theorem extractBit4K_ct {Γ rs Q X m tr} (k0 k1 k2 k3 bitIdx : BitVec 64)
    (k : BitVec 64 → Expr Val (ContG LeakTrace) rs)
    (hk : ∀ kt, wpGen ObsSem.ct Γ Q X (k kt) m tr) :
    wpGen ObsSem.ct Γ Q X (extractBit4K k0 k1 k2 k3 bitIdx k) m tr := by
  unfold extractBit4K
  refine wpGen_ct_lshr _ _ _ fun _ => wpGen_ct_and _ _ _ fun _ =>
    wpGen_ct_cmp _ _ _ _ _ (wpGen_ct_cmp _ _ _ _ _ (wpGen_ct_cmp _ _ _ _ _ (
    wpGen_ct_select _ _ _ _ fun _ => wpGen_ct_select _ _ _ _ fun _ =>
    wpGen_ct_select _ _ _ _ fun _ => wpGen_ct_lshr _ _ _ fun _ =>
    wpGen_ct_and _ _ _ fun _ => hk _)))

private theorem callFeBinPtK_ct {rs : List Ty} {Q : PostG LeakTrace rs} {X : XPostG LeakTrace}
    {m : Mem 64} {tr : LeakTrace} (callee : Sym) (bodyLeak : BitVec 64 → LeakTrace)
    (hEnv : ∀ args m tr Q X, feReadPtCtSpec bodyLeak args m tr Q X →
      ed25519CtEnv.call callee [i64, i64, i64, i64, i64] [i64, i64, i64, i64] args m tr Q X)
    {tmp : BitVec 64} {tmp0 : List (BitVec 64)} {R : Mem 64 → Prop}
    (htmp0 : tmp0.length = 4) (hm : (array64 tmp tmp0 ⋆ R) m)
    (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64)
    (k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Expr Val (ContG LeakTrace) rs)
    (hk : ∀ r0 r1 r2 r3 m', (array64 tmp [a0, a1, a2, a3] ⋆ R) m' →
      wpGen ObsSem.ct ed25519CtEnv Q X (k r0 r1 r2 r3) m'
        (tr ++ (store4Leak tmp ++ [.call callee] ++ bodyLeak tmp))) :
    wpGen ObsSem.ct ed25519CtEnv Q X
      (callFeBinPtK callee tmp a0 a1 a2 a3 b0 b1 b2 b3 k) m tr := by
  unfold callFeBinPtK
  refine store4K_ct htmp0 hm fun m' hm' => ?_
  dsimp only [wpGen, vals, Arg.val]; rw [ct_onCall]
  let P : PostG LeakTrace [i64, i64, i64, i64] := fun _ m'' tr' =>
    m'' = m' ∧ tr' = ((tr ++ store4Leak tmp) ++ [.call callee]) ++ bodyLeak tmp
  exact ⟨P, fun _ _ _ _ _ => False,
    hEnv (tmp, b0, b1, b2, b3, ()) m' _ P _ ⟨[a0, a1, a2, a3], R, rfl, hm',
      fun _ _ _ _ => ⟨rfl, rfl⟩⟩,
    fun ⟨r0, r1, r2, r3, ⟨⟩⟩ _ _ hP => by
      rw [hP.1, hP.2]
      simpa only [List.append_assoc] using hk r0 r1 r2 r3 m' hm',
    fun _ _ _ _ _ hx => nomatch hx⟩

private theorem callFeAddK_ct {rs Q X m tr tmp tmp0 R}
    (h : tmp0.length = 4) (hm : (array64 tmp tmp0 ⋆ R) m) (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64)
    (k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Expr Val (ContG LeakTrace) rs)
    (hk : ∀ r0 r1 r2 r3 m', (array64 tmp [a0, a1, a2, a3] ⋆ R) m' →
      wpGen ObsSem.ct ed25519CtEnv Q X (k r0 r1 r2 r3) m' (tr ++ callFeAddLeak tmp)) :
    wpGen ObsSem.ct ed25519CtEnv Q X
      (callFeAddK tmp a0 a1 a2 a3 b0 b1 b2 b3 k) m tr := by
  unfold callFeAddK
  refine callFeBinPtK_ct "fe_add_pt" load4Leak (fun _ _ _ _ _ hspec => hspec)
    h hm a0 a1 a2 a3 b0 b1 b2 b3 _ fun r0 r1 r2 r3 m' hm' => ?_
  simpa only [callFeAddLeak, X25519.feBinCallLeak, List.append_assoc] using hk r0 r1 r2 r3 m' hm'

private theorem callFeSubK_ct {rs Q X m tr tmp tmp0 R}
    (h : tmp0.length = 4) (hm : (array64 tmp tmp0 ⋆ R) m) (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64)
    (k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Expr Val (ContG LeakTrace) rs)
    (hk : ∀ r0 r1 r2 r3 m', (array64 tmp [a0, a1, a2, a3] ⋆ R) m' →
      wpGen ObsSem.ct ed25519CtEnv Q X (k r0 r1 r2 r3) m' (tr ++ callFeSubLeak tmp)) :
    wpGen ObsSem.ct ed25519CtEnv Q X
      (callFeSubK tmp a0 a1 a2 a3 b0 b1 b2 b3 k) m tr := by
  unfold callFeSubK
  refine callFeBinPtK_ct "fe_sub_pt" load4Leak (fun _ _ _ _ _ hspec => hspec)
    h hm a0 a1 a2 a3 b0 b1 b2 b3 _ fun r0 r1 r2 r3 m' hm' => ?_
  simpa only [callFeSubLeak, X25519.feBinCallLeak, List.append_assoc] using hk r0 r1 r2 r3 m' hm'

private theorem callFeMulK_ct {rs Q X m tr tmp tmp0 R}
    (h : tmp0.length = 4) (hm : (array64 tmp tmp0 ⋆ R) m) (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64)
    (k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Expr Val (ContG LeakTrace) rs)
    (hk : ∀ r0 r1 r2 r3 m', (array64 tmp [a0, a1, a2, a3] ⋆ R) m' →
      wpGen ObsSem.ct ed25519CtEnv Q X (k r0 r1 r2 r3) m' (tr ++ callFeMulLeak tmp)) :
    wpGen ObsSem.ct ed25519CtEnv Q X
      (callFeMulK tmp a0 a1 a2 a3 b0 b1 b2 b3 k) m tr := by
  unfold callFeMulK
  refine callFeBinPtK_ct "fe_mul_pt" feMulPtBodyLeak (fun _ _ _ _ _ hspec => hspec)
    h hm a0 a1 a2 a3 b0 b1 b2 b3 _ fun r0 r1 r2 r3 m' hm' => ?_
  simpa only [callFeMulLeak, X25519.feBinCallLeak, List.append_assoc] using hk r0 r1 r2 r3 m' hm'

private theorem callFeSqr_ct {rs Q X m tr} (a0 a1 a2 a3 : Arg Val i64)
    (k : (BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × Unit) → Expr Val (ContG LeakTrace) rs)
    (hk : ∀ r0 r1 r2 r3, wpGen ObsSem.ct ed25519CtEnv Q X (k (r0, r1, r2, r3, ())) m
      (tr ++ feSqrCallLeak)) :
    wpGen ObsSem.ct ed25519CtEnv Q X
      (.call "fe_sqr" (as := [i64, i64, i64, i64]) (bs := [i64, i64, i64, i64])
        (a0, a1, a2, a3, ()) k) m tr := by
  dsimp only [wpGen, vals]; rw [ct_onCall]
  let P : PostG LeakTrace [i64, i64, i64, i64] := fun _ m' tr' =>
    m' = m ∧ tr' = (tr ++ [.call "fe_sqr"]) ++ feSqrBodyLeak
  exact ⟨P, fun _ _ _ _ _ => False,
    fun _ _ _ _ => ⟨rfl, rfl⟩,
    fun ⟨r0, r1, r2, r3, ⟨⟩⟩ _ _ hP => by
      rw [hP.1, hP.2]
      simpa only [feSqrCallLeak, List.append_assoc, List.cons_append, List.nil_append] using
        hk r0 r1 r2 r3,
    fun _ _ _ _ _ hx => nomatch hx⟩

private theorem callFeSqrN_ct {rs Q X m tr} (a0 a1 a2 a3 : Arg Val i64) (n : BitVec 64)
    (hn : 1 ≤ n.toNat)
    (k : (BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × Unit) → Expr Val (ContG LeakTrace) rs)
    (hk : ∀ r0 r1 r2 r3, wpGen ObsSem.ct ed25519CtEnv Q X (k (r0, r1, r2, r3, ())) m
      (tr ++ feSqrNCallLeak n.toNat)) :
    wpGen ObsSem.ct ed25519CtEnv Q X
      (.call "fe_sqr_n" (as := [i64, i64, i64, i64, i64]) (bs := [i64, i64, i64, i64])
        (a0, a1, a2, a3, Arg.imm n, ()) k) m tr := by
  dsimp only [wpGen, vals]; rw [ct_onCall]
  let P : PostG LeakTrace [i64, i64, i64, i64] := fun _ m' tr' =>
    m' = m ∧ tr' = (tr ++ [.call "fe_sqr_n"]) ++ feSqrNBodyLeak n.toNat
  exact ⟨P, fun _ _ _ _ _ => False,
    ⟨hn, fun _ _ _ _ => ⟨rfl, rfl⟩⟩,
    fun ⟨r0, r1, r2, r3, ⟨⟩⟩ _ _ hP => by
      rw [hP.1, hP.2]
      simpa only [feSqrNCallLeak, List.append_assoc, List.cons_append, List.nil_append] using
        hk r0 r1 r2 r3,
    fun _ _ _ _ _ hx => nomatch hx⟩

private theorem callFeTmp4_ct {rs Q X m tr} (callee : Sym) (bodyLeak : BitVec 64 → LeakTrace)
    {tmp : BitVec 64} {R : Mem 64 → Prop} (z0 z1 z2 z3 : BitVec 64)
    (hEnv : ed25519CtEnv.call callee [i64, i64, i64, i64, i64] [i64, i64, i64, i64]
      (tmp, z0, z1, z2, z3, ()) m (tr ++ [.call callee])
      (fun _ m' tr' => (∃ tmp1 : List (BitVec 64), tmp1.length = 4 ∧ (array64 tmp tmp1 ⋆ R) m')
        ∧ tr' = (tr ++ [.call callee]) ++ bodyLeak tmp)
      (fun _ _ _ _ _ => False))
    (k : (BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × Unit) → Expr Val (ContG LeakTrace) rs)
    (hk : ∀ (r0 r1 r2 r3 : BitVec 64) (tmp1 : List (BitVec 64)) m',
      tmp1.length = 4 → (array64 tmp tmp1 ⋆ R) m' →
      wpGen ObsSem.ct ed25519CtEnv Q X (k (r0, r1, r2, r3, ())) m'
        (tr ++ (.call callee :: bodyLeak tmp))) :
    wpGen ObsSem.ct ed25519CtEnv Q X
      (.call callee (as := [i64, i64, i64, i64, i64]) (bs := [i64, i64, i64, i64])
        (Arg.var tmp, Arg.var z0, Arg.var z1, Arg.var z2, Arg.var z3, ()) k) m tr := by
  dsimp only [wpGen, vals, Arg.val]; rw [ct_onCall]
  exact ⟨_, fun _ _ _ _ _ => False, hEnv,
    fun ⟨r0, r1, r2, r3, ⟨⟩⟩ m' _ ⟨⟨tmp1, hl, hm'⟩, htr⟩ => by
      rw [htr]
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using
        hk r0 r1 r2 r3 tmp1 m' hl hm',
    fun _ _ _ _ _ hx => nomatch hx⟩

/-- Lifting the 7 reused `X25519` field helpers (`fe_reduce5`..`fe_inv`) into `ed25519CtEnv`. -/
theorem feReduce5_ed_ct : ∀ args m tr Q X, fePure5CtSpec [] args m tr Q X →
    X25519.feReduce5Prog.wpGen ObsSem.ct ed25519CtEnv args m tr Q X :=
  lift_x25519_ed_ct X25519.feReduce5Fn X25519.feReduce5_wf rfl feReduce5_ct
theorem feSqr_ed_ct : ∀ args m tr Q X, fePure4CtSpec feSqrBodyLeak args m tr Q X →
    X25519.feSqrProg.wpGen ObsSem.ct ed25519CtEnv args m tr Q X :=
  lift_x25519_ed_ct X25519.feSqrFn X25519.feSqr_wf rfl feSqr_ct
theorem feSqrN_ed_ct : ∀ args m tr Q X, feSqrNCtSpec args m tr Q X →
    X25519.feSqrNProg.wpGen ObsSem.ct ed25519CtEnv args m tr Q X :=
  lift_x25519_ed_ct X25519.feSqrNFn X25519.feSqrN_wf rfl feSqrN_ct
theorem feMulPt_ed_ct : ∀ args m tr Q X, feReadPtCtSpec feMulPtBodyLeak args m tr Q X →
    X25519.feMulPtProg.wpGen ObsSem.ct ed25519CtEnv args m tr Q X :=
  lift_x25519_ed_ct X25519.feMulPtFn X25519.feMulPt_wf rfl feMulPt_ct
theorem feAddPt_ed_ct : ∀ args m tr Q X, feReadPtCtSpec load4Leak args m tr Q X →
    X25519.feAddPtProg.wpGen ObsSem.ct ed25519CtEnv args m tr Q X :=
  lift_x25519_ed_ct X25519.feAddPtFn X25519.feAddPt_wf rfl feAddPt_ct
theorem feSubPt_ed_ct : ∀ args m tr Q X, feReadPtCtSpec load4Leak args m tr Q X →
    X25519.feSubPtProg.wpGen ObsSem.ct ed25519CtEnv args m tr Q X :=
  lift_x25519_ed_ct X25519.feSubPtFn X25519.feSubPt_wf rfl feSubPt_ct
theorem feInv_ed_ct : ∀ args m tr Q X, feInvCtSpec args m tr Q X →
    X25519.feInvProg.wpGen ObsSem.ct ed25519CtEnv args m tr Q X :=
  lift_x25519_ed_ct X25519.feInvFn X25519.feInv_wf rfl feInv_ct

/-- Constant-time trace soundness of `fe_pow252m3`. -/
theorem fePow252m3_ct :
    ∀ args m tr Q X, fePow252m3CtSpec args m tr Q X →
      fePow252m3Prog.wpGen ObsSem.ct ed25519CtEnv args m tr Q X := by
  rintro ⟨tmp, x0, x1, x2, x3, ⟨⟩⟩ m tr Q X ⟨tmp0, R, htmp0, hm, hQ⟩
  dsimp only [Func.wpGen, fePow252m3Prog]
  refine callFeSqr_ct _ _ _ _ _ fun _ _ _ _ => ?_
  refine callFeSqrN_ct _ _ _ _ 2#64 (by decide) _ fun _ _ _ _ => ?_
  refine callFeMulK_ct htmp0 hm _ _ _ _ _ _ _ _ _ fun _ _ _ _ m1 hm1 => ?_
  refine callFeMulK_ct rfl hm1 _ _ _ _ _ _ _ _ _ fun _ _ _ _ m2 hm2 => ?_
  refine callFeSqr_ct _ _ _ _ _ fun _ _ _ _ => ?_
  refine callFeMulK_ct rfl hm2 _ _ _ _ _ _ _ _ _ fun _ _ _ _ m3 hm3 => ?_
  refine callFeSqrN_ct _ _ _ _ 5#64 (by decide) _ fun _ _ _ _ => ?_
  refine callFeMulK_ct rfl hm3 _ _ _ _ _ _ _ _ _ fun _ _ _ _ m4 hm4 => ?_
  refine callFeSqrN_ct _ _ _ _ 10#64 (by decide) _ fun _ _ _ _ => ?_
  refine callFeMulK_ct rfl hm4 _ _ _ _ _ _ _ _ _ fun _ _ _ _ m5 hm5 => ?_
  refine callFeSqrN_ct _ _ _ _ 20#64 (by decide) _ fun _ _ _ _ => ?_
  refine callFeMulK_ct rfl hm5 _ _ _ _ _ _ _ _ _ fun _ _ _ _ m6 hm6 => ?_
  refine callFeSqrN_ct _ _ _ _ 10#64 (by decide) _ fun _ _ _ _ => ?_
  refine callFeMulK_ct rfl hm6 _ _ _ _ _ _ _ _ _ fun _ _ _ _ m7 hm7 => ?_
  refine callFeSqrN_ct _ _ _ _ 50#64 (by decide) _ fun _ _ _ _ => ?_
  refine callFeMulK_ct rfl hm7 _ _ _ _ _ _ _ _ _ fun _ _ _ _ m8 hm8 => ?_
  refine callFeSqrN_ct _ _ _ _ 100#64 (by decide) _ fun _ _ _ _ => ?_
  refine callFeMulK_ct rfl hm8 _ _ _ _ _ _ _ _ _ fun _ _ _ _ m9 hm9 => ?_
  refine callFeSqrN_ct _ _ _ _ 50#64 (by decide) _ fun _ _ _ _ => ?_
  refine callFeMulK_ct rfl hm9 _ _ _ _ _ _ _ _ _ fun _ _ _ _ m10 hm10 => ?_
  refine callFeSqrN_ct _ _ _ _ 2#64 (by decide) _ fun _ _ _ _ => ?_
  refine callFeMulK_ct rfl hm10 _ _ _ _ _ _ _ _ _ fun r0 r1 r2 r3 m11 hm11 => ?_
  dsimp only [wpGen, vals, Arg.val]
  have hg := hQ r0 r1 r2 r3 [_, _, _, _] m11 rfl hm11
  dsimp only [fePow252m3BodyLeak] at hg
  simpa only [show (2#64 : BitVec 64).toNat = 2 from rfl,
    show (5#64 : BitVec 64).toNat = 5 from rfl, show (10#64 : BitVec 64).toNat = 10 from rfl,
    show (20#64 : BitVec 64).toNat = 20 from rfl, show (50#64 : BitVec 64).toNat = 50 from rfl,
    show (100#64 : BitVec 64).toNat = 100 from rfl, List.append_assoc] using hg

private theorem edPointAddK_ct {rs Q X tmp tmp0 R m tr}
    (htmp0 : tmp0.length = 4) (hm : (array64 tmp tmp0 ⋆ R) m)
    (x1_0 x1_1 x1_2 x1_3 y1_0 y1_1 y1_2 y1_3 z1_0 z1_1 z1_2 z1_3 t1_0 t1_1 t1_2 t1_3
      x2_0 x2_1 x2_2 x2_3 y2_0 y2_1 y2_2 y2_3 z2_0 z2_1 z2_2 z2_3 t2_0 t2_1 t2_2 t2_3 : BitVec 64)
    (k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 →
      BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 →
      BitVec 64 → BitVec 64 → Expr Val (ContG LeakTrace) rs)
    (hk : ∀ rx0 rx1 rx2 rx3 ry0 ry1 ry2 ry3 rz0 rz1 rz2 rz3 rt0 rt1 rt2 rt3
      (tmp1 : List (BitVec 64)) m', tmp1.length = 4 → (array64 tmp tmp1 ⋆ R) m' →
      wpGen ObsSem.ct ed25519CtEnv Q X
        (k rx0 rx1 rx2 rx3 ry0 ry1 ry2 ry3 rz0 rz1 rz2 rz3 rt0 rt1 rt2 rt3)
        m' (tr ++ edPointAddCoreLeak tmp)) :
    wpGen ObsSem.ct ed25519CtEnv Q X
      (edPointAddK tmp x1_0 x1_1 x1_2 x1_3 y1_0 y1_1 y1_2 y1_3 z1_0 z1_1 z1_2 z1_3
        t1_0 t1_1 t1_2 t1_3 x2_0 x2_1 x2_2 x2_3 y2_0 y2_1 y2_2 y2_3 z2_0 z2_1 z2_2 z2_3
        t2_0 t2_1 t2_2 t2_3 k) m tr := by
  unfold edPointAddK
  refine callFeSubK_ct htmp0 hm _ _ _ _ _ _ _ _ _ fun _ _ _ _ m1 hm1 => ?_
  refine callFeSubK_ct rfl hm1 _ _ _ _ _ _ _ _ _ fun _ _ _ _ m2 hm2 => ?_
  refine callFeMulK_ct rfl hm2 _ _ _ _ _ _ _ _ _ fun _ _ _ _ m3 hm3 => ?_
  refine callFeAddK_ct rfl hm3 _ _ _ _ _ _ _ _ _ fun _ _ _ _ m4 hm4 => ?_
  refine callFeAddK_ct rfl hm4 _ _ _ _ _ _ _ _ _ fun _ _ _ _ m5 hm5 => ?_
  refine callFeMulK_ct rfl hm5 _ _ _ _ _ _ _ _ _ fun _ _ _ _ m6 hm6 => ?_
  refine const4K_ct _ _ _ _ _ fun _ _ _ _ => ?_
  refine callFeMulK_ct rfl hm6 _ _ _ _ _ _ _ _ _ fun _ _ _ _ m7 hm7 => ?_
  refine callFeMulK_ct rfl hm7 _ _ _ _ _ _ _ _ _ fun _ _ _ _ m8 hm8 => ?_
  refine callFeMulK_ct rfl hm8 _ _ _ _ _ _ _ _ _ fun _ _ _ _ m9 hm9 => ?_
  refine callFeAddK_ct rfl hm9 _ _ _ _ _ _ _ _ _ fun _ _ _ _ m10 hm10 => ?_
  refine callFeSubK_ct rfl hm10 _ _ _ _ _ _ _ _ _ fun _ _ _ _ m11 hm11 => ?_
  refine callFeSubK_ct rfl hm11 _ _ _ _ _ _ _ _ _ fun _ _ _ _ m12 hm12 => ?_
  refine callFeAddK_ct rfl hm12 _ _ _ _ _ _ _ _ _ fun _ _ _ _ m13 hm13 => ?_
  refine callFeAddK_ct rfl hm13 _ _ _ _ _ _ _ _ _ fun _ _ _ _ m14 hm14 => ?_
  refine callFeMulK_ct rfl hm14 _ _ _ _ _ _ _ _ _ fun _ _ _ _ m15 hm15 => ?_
  refine callFeMulK_ct rfl hm15 _ _ _ _ _ _ _ _ _ fun _ _ _ _ m16 hm16 => ?_
  refine callFeMulK_ct rfl hm16 _ _ _ _ _ _ _ _ _ fun _ _ _ _ m17 hm17 => ?_
  refine callFeMulK_ct rfl hm17 _ _ _ _ _ _ _ _ _ fun _ _ _ _ m18 hm18 => ?_
  simpa only [edPointAddCoreLeak, List.append_assoc] using
    hk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m18 rfl hm18

private theorem edPointDoubleK_ct {rs Q X tmp tmp0 R m tr}
    (htmp0 : tmp0.length = 4) (hm : (array64 tmp tmp0 ⋆ R) m)
    (x0 x1 x2 x3 y0 y1 y2 y3 z0 z1 z2 z3 : BitVec 64)
    (k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 →
      BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 →
      BitVec 64 → BitVec 64 → Expr Val (ContG LeakTrace) rs)
    (hk : ∀ rx0 rx1 rx2 rx3 ry0 ry1 ry2 ry3 rz0 rz1 rz2 rz3 rt0 rt1 rt2 rt3
      (tmp1 : List (BitVec 64)) m', tmp1.length = 4 → (array64 tmp tmp1 ⋆ R) m' →
      wpGen ObsSem.ct ed25519CtEnv Q X
        (k rx0 rx1 rx2 rx3 ry0 ry1 ry2 ry3 rz0 rz1 rz2 rz3 rt0 rt1 rt2 rt3)
        m' (tr ++ edPointDoubleCoreLeak tmp)) :
    wpGen ObsSem.ct ed25519CtEnv Q X
      (edPointDoubleK tmp x0 x1 x2 x3 y0 y1 y2 y3 z0 z1 z2 z3 k) m tr := by
  unfold edPointDoubleK
  refine callFeSqr_ct _ _ _ _ _ fun _ _ _ _ => callFeSqr_ct _ _ _ _ _ fun _ _ _ _ =>
    callFeSqr_ct _ _ _ _ _ fun _ _ _ _ => ?_
  refine callFeAddK_ct htmp0 hm _ _ _ _ _ _ _ _ _ fun _ _ _ _ m1 hm1 => ?_
  refine callFeAddK_ct rfl hm1 _ _ _ _ _ _ _ _ _ fun _ _ _ _ m2 hm2 => ?_
  refine callFeAddK_ct rfl hm2 _ _ _ _ _ _ _ _ _ fun _ _ _ _ m3 hm3 => ?_
  refine callFeSqr_ct _ _ _ _ _ fun _ _ _ _ => ?_
  refine callFeSubK_ct rfl hm3 _ _ _ _ _ _ _ _ _ fun _ _ _ _ m4 hm4 => ?_
  refine callFeSubK_ct rfl hm4 _ _ _ _ _ _ _ _ _ fun _ _ _ _ m5 hm5 => ?_
  refine callFeSubK_ct rfl hm5 _ _ _ _ _ _ _ _ _ fun _ _ _ _ m6 hm6 => ?_
  refine wpGen_ct_copy _ _ fun _ => ?_
  refine callFeSubK_ct rfl hm6 _ _ _ _ _ _ _ _ _ fun _ _ _ _ m7 hm7 => ?_
  refine callFeMulK_ct rfl hm7 _ _ _ _ _ _ _ _ _ fun _ _ _ _ m8 hm8 => ?_
  refine callFeMulK_ct rfl hm8 _ _ _ _ _ _ _ _ _ fun _ _ _ _ m9 hm9 => ?_
  refine callFeMulK_ct rfl hm9 _ _ _ _ _ _ _ _ _ fun _ _ _ _ m10 hm10 => ?_
  refine callFeMulK_ct rfl hm10 _ _ _ _ _ _ _ _ _ fun _ _ _ _ m11 hm11 => ?_
  simpa only [edPointDoubleCoreLeak, List.append_assoc] using
    hk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m11 rfl hm11

private theorem edEncodePointK_ct {rs Q X out32 tmp0 R m tr}
    (htmp0 : tmp0.length = 4) (hm : (array64 out32 tmp0 ⋆ R) m)
    (px0 px1 px2 px3 py0 py1 py2 py3 pz0 pz1 pz2 pz3 : BitVec 64)
    (k : Expr Val (ContG LeakTrace) rs)
    (hk : ∀ out1 : List (BitVec 64), ∀ m', out1.length = 4 → (array64 out32 out1 ⋆ R) m' →
      wpGen ObsSem.ct ed25519CtEnv Q X k m' (tr ++ edEncodePointCoreLeak out32)) :
    wpGen ObsSem.ct ed25519CtEnv Q X
      (edEncodePointK out32 px0 px1 px2 px3 py0 py1 py2 py3 pz0 pz1 pz2 pz3 k) m tr := by
  unfold edEncodePointK
  refine callFeTmp4_ct "fe_inv" feInvBodyLeak pz0 pz1 pz2 pz3
    ⟨tmp0, R, htmp0, hm, fun _ _ _ _ tmp1 m' hl hm' => ⟨⟨tmp1, hl, hm'⟩, rfl⟩⟩ _
    fun zi0 zi1 zi2 zi3 tmp1 m1 hl1 hm1 => ?_
  refine callFeMulK_ct hl1 hm1 _ _ _ _ _ _ _ _ _ fun _ _ _ _ m2 hm2 => ?_
  refine callFeMulK_ct rfl hm2 _ _ _ _ _ _ _ _ _ fun y0 y1 y2 y3 m3 hm3 => ?_
  refine wpGen_ct_and _ _ _ fun _ => wpGen_ct_shl _ _ _ fun _ => wpGen_ct_or _ _ _ fun _ => ?_
  refine store4K_ct rfl hm3 fun m4 hm4 => ?_
  simpa only [edEncodePointCoreLeak, feInvCallLeak, List.append_assoc] using hk _ m4 rfl hm4

/-- Constant-time trace soundness of `ed25519_point_add`. -/
theorem ed25519PointAdd_ct :
    ∀ args m tr Q X, edPointAddCtSpec args m tr Q X →
      ed25519PointAddProg.wpGen ObsSem.ct ed25519CtEnv args m tr Q X := by
  rintro ⟨out, p1, p2, ⟨⟩⟩ m tr Q X ⟨out0, p1ws, p2ws, R, R1, R2, ho, h1, h2, hm, hm1, hm2, hQ⟩
  dsimp only [Func.wpGen, ed25519PointAddProg]
  refine load128K_ct h1 hm1 fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ?_
  refine load128K_ct h2 hm2 fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ?_
  obtain ⟨o0, o1, o2, o3, ho0, ho1, ho2, ho3, _, hsplit⟩ := array64_split16 ho
  rw [hsplit] at hm
  refine edPointAddK_ct ho0 (R := array64 (out + 32#64) o1 ⋆ array64 (out + 64#64) o2 ⋆
      array64 (out + 96#64) o3 ⋆ R) (sep_ac (by ac_rfl) hm)
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    fun rx0 rx1 rx2 rx3 ry0 ry1 ry2 ry3 rz0 rz1 rz2 rz3 rt0 rt1 rt2 rt3 tmp1 m' ht1 hm' => ?_
  obtain ⟨h16, hmRest⟩ := array64_reassemble16 (p := out) (R := R) ht1 ho1 ho2 ho3
    (sep_ac (by ac_rfl) hm')
  refine store128K_ct rx0 rx1 rx2 rx3 ry0 ry1 ry2 ry3 rz0 rz1 rz2 rz3 rt0 rt1 rt2 rt3 (R := R)
    h16 hmRest fun out1 m'' hoOut hm'' => ?_
  dsimp only [wpGen, vals, Arg.val]
  simpa only [edPointAddBodyLeak, List.append_assoc] using hQ out1 m'' hoOut hm''

/-- Constant-time trace soundness of `ed25519_point_double`. -/
theorem ed25519PointDouble_ct :
    ∀ args m tr Q X, edPointDoubleCtSpec args m tr Q X →
      ed25519PointDoubleProg.wpGen ObsSem.ct ed25519CtEnv args m tr Q X := by
  rintro ⟨out, p1, ⟨⟩⟩ m tr Q X ⟨out0, p1ws, R, R1, ho, h1, hm, hm1, hQ⟩
  dsimp only [Func.wpGen, ed25519PointDoubleProg]
  obtain ⟨a0, a1, a2, a3, ha0, ha1, ha2, _, _, hsp1⟩ := array64_split16 h1
  rw [hsp1] at hm1
  have hm_a0 : (array64 p1 a0 ⋆ (array64 (p1 + 32#64) a1 ⋆ array64 (p1 + 64#64) a2 ⋆
      array64 (p1 + 96#64) a3 ⋆ R1)) m := sep_ac (by ac_rfl) hm1
  have hm_a1 : (array64 (p1 + 32#64) a1 ⋆ (array64 p1 a0 ⋆ array64 (p1 + 64#64) a2 ⋆
      array64 (p1 + 96#64) a3 ⋆ R1)) m := sep_ac (by ac_rfl) hm1
  have hm_a2 : (array64 (p1 + 64#64) a2 ⋆ (array64 p1 a0 ⋆ array64 (p1 + 32#64) a1 ⋆
      array64 (p1 + 96#64) a3 ⋆ R1)) m := sep_ac (by ac_rfl) hm1
  refine load4K_ct ha0 hm_a0 fun _ _ _ _ => ?_
  refine wpGen_ct_add_off 32#64 ?_; dsimp only
  refine load4K_ct ha1 hm_a1 fun _ _ _ _ => ?_
  refine wpGen_ct_add_off 64#64 ?_; dsimp only
  refine load4K_ct ha2 hm_a2 fun _ _ _ _ => ?_
  obtain ⟨o0, o1, o2, o3, ho0, ho1, ho2, ho3, _, hsplit⟩ := array64_split16 ho
  rw [hsplit] at hm
  refine edPointDoubleK_ct ho0 (R := array64 (out + 32#64) o1 ⋆ array64 (out + 64#64) o2 ⋆
      array64 (out + 96#64) o3 ⋆ R) (sep_ac (by ac_rfl) hm) _ _ _ _ _ _ _ _ _ _ _ _ _
    fun rx0 rx1 rx2 rx3 ry0 ry1 ry2 ry3 rz0 rz1 rz2 rz3 rt0 rt1 rt2 rt3 tmp1 m' ht1 hm' => ?_
  obtain ⟨h16, hmRest⟩ := array64_reassemble16 (p := out) (R := R) ht1 ho1 ho2 ho3
    (sep_ac (by ac_rfl) hm')
  refine store128K_ct rx0 rx1 rx2 rx3 ry0 ry1 ry2 ry3 rz0 rz1 rz2 rz3 rt0 rt1 rt2 rt3 (R := R)
    h16 hmRest fun out1 m'' hoOut hm'' => ?_
  dsimp only [wpGen, vals, Arg.val]
  simpa only [edPointDoubleBodyLeak, List.append_assoc] using hQ out1 m'' hoOut hm''

/-- Constant-time trace soundness of `ed25519_encode_point`. -/
theorem ed25519EncodePoint_ct :
    ∀ args m tr Q X, edEncodePointCtSpec args m tr Q X →
      ed25519EncodePointProg.wpGen ObsSem.ct ed25519CtEnv args m tr Q X := by
  rintro ⟨out32, p1, ⟨⟩⟩ m tr Q X ⟨out0, p1ws, R, R1, ho, h1, hm, hm1, hQ⟩
  dsimp only [Func.wpGen, ed25519EncodePointProg]
  obtain ⟨a0, a1, a2, a3, ha0, ha1, ha2, _, _, hsp1⟩ := array64_split16 h1
  rw [hsp1] at hm1
  have hm_a0 : (array64 p1 a0 ⋆ (array64 (p1 + 32#64) a1 ⋆ array64 (p1 + 64#64) a2 ⋆
      array64 (p1 + 96#64) a3 ⋆ R1)) m := sep_ac (by ac_rfl) hm1
  have hm_a1 : (array64 (p1 + 32#64) a1 ⋆ (array64 p1 a0 ⋆ array64 (p1 + 64#64) a2 ⋆
      array64 (p1 + 96#64) a3 ⋆ R1)) m := sep_ac (by ac_rfl) hm1
  have hm_a2 : (array64 (p1 + 64#64) a2 ⋆ (array64 p1 a0 ⋆ array64 (p1 + 32#64) a1 ⋆
      array64 (p1 + 96#64) a3 ⋆ R1)) m := sep_ac (by ac_rfl) hm1
  refine load4K_ct ha0 hm_a0 fun _ _ _ _ => ?_
  refine wpGen_ct_add_off 32#64 ?_; dsimp only
  refine load4K_ct ha1 hm_a1 fun _ _ _ _ => ?_
  refine wpGen_ct_add_off 64#64 ?_; dsimp only
  refine load4K_ct ha2 hm_a2 fun _ _ _ _ => ?_
  refine edEncodePointK_ct ho hm _ _ _ _ _ _ _ _ _ _ _ _ _ fun out1 m' ho1 hm' => ?_
  dsimp only [wpGen, vals, Arg.val]
  simpa only [edEncodePointBodyLeak, List.append_assoc] using hQ out1 m' ho1 hm'

/-- Constant-time trace soundness of `ed25519_point_decode`. -/
theorem ed25519PointDecode_ct :
    ∀ args m tr Q X, edPointDecodeCtSpec args m tr Q X →
      ed25519PointDecodeProg.wpGen ObsSem.ct ed25519CtEnv args m tr Q X := by
  rintro ⟨out128, pin, ⟨⟩⟩ m tr Q X ⟨out0, inWs, R, R1, ho, hin, hm, hm1, hQ⟩
  dsimp only [Func.wpGen, ed25519PointDecodeProg]
  refine load4K_ct hin hm1 fun _ _ _ _ => ?_
  refine wpGen_ct_lshr _ _ _ fun _ => wpGen_ct_and _ _ _ fun _ => ?_
  refine wpGen_ct_subb _ _ _ _ fun _ _ => wpGen_ct_subb _ _ _ _ fun _ _ =>
    wpGen_ct_subb _ _ _ _ fun _ _ => wpGen_ct_subb _ _ _ _ fun _ _ => ?_
  refine select4K_ct _ _ _ _ _ _ _ _ _ _ fun _ _ _ _ => ?_
  refine const4K_ct _ _ _ _ _ fun _ _ _ _ => const4K_ct _ _ _ _ _ fun _ _ _ _ => ?_
  obtain ⟨o0, o1, o2, o3, ho0, ho1, ho2, ho3, _, hsplit⟩ := array64_split16 ho
  rw [hsplit] at hm
  unfold edDecodeXCoreK
  refine callFeSqr_ct _ _ _ _ _ fun _ _ _ _ => ?_
  refine callFeSubK_ct ho0 (R := array64 (out128 + 32#64) o1 ⋆ array64 (out128 + 64#64) o2 ⋆
      array64 (out128 + 96#64) o3 ⋆ R) (sep_ac (by ac_rfl) hm)
      _ _ _ _ _ _ _ _ _ fun _ _ _ _ m1 hm1 => ?_
  refine const4K_ct _ _ _ _ _ fun _ _ _ _ => ?_
  refine callFeMulK_ct rfl hm1 _ _ _ _ _ _ _ _ _ fun _ _ _ _ m2 hm2 => ?_
  refine callFeAddK_ct rfl hm2 _ _ _ _ _ _ _ _ _ fun _ _ _ _ m3 hm3 => ?_
  refine callFeSqr_ct _ _ _ _ _ fun _ _ _ _ => ?_
  refine callFeMulK_ct rfl hm3 _ _ _ _ _ _ _ _ _ fun _ _ _ _ m4 hm4 => ?_
  refine callFeSqr_ct _ _ _ _ _ fun _ _ _ _ => ?_
  refine callFeMulK_ct rfl hm4 _ _ _ _ _ _ _ _ _ fun _ _ _ _ m5 hm5 => ?_
  refine callFeMulK_ct rfl hm5 _ _ _ _ _ _ _ _ _ fun _ _ _ _ m6 hm6 => ?_
  refine callFeMulK_ct rfl hm6 _ _ _ _ _ _ _ _ _ fun _ _ _ _ m7 hm7 => ?_
  refine callFeTmp4_ct "fe_pow252m3" fePow252m3BodyLeak _ _ _ _
    ⟨[_, _, _, _], _, rfl, hm7, fun _ _ _ _ tmp1 m' hl hm' => ⟨⟨tmp1, hl, hm'⟩, rfl⟩⟩ _
    fun _ _ _ _ tmp8 m8 hl8 hm8 => ?_
  refine callFeMulK_ct hl8 hm8 _ _ _ _ _ _ _ _ _ fun _ _ _ _ m9 hm9 => ?_
  refine callFeSqr_ct _ _ _ _ _ fun _ _ _ _ => ?_
  refine callFeMulK_ct rfl hm9 _ _ _ _ _ _ _ _ _ fun _ _ _ _ m10 hm10 => ?_
  refine callFeSubK_ct rfl hm10 _ _ _ _ _ _ _ _ _ fun _ _ _ _ m11 hm11 => ?_
  refine feEq4K_ct _ _ _ _ _ _ _ _ _ fun _ => feEq4K_ct _ _ _ _ _ _ _ _ _ fun _ => ?_
  refine const4K_ct _ _ _ _ _ fun _ _ _ _ => ?_
  refine callFeMulK_ct rfl hm11 _ _ _ _ _ _ _ _ _ fun _ _ _ _ m12 hm12 => ?_
  refine select4K_ct _ _ _ _ _ _ _ _ _ _ fun _ _ _ _ => feEq4K_ct _ _ _ _ _ _ _ _ _ fun _ => ?_
  refine callFeSubK_ct rfl hm12 _ _ _ _ _ _ _ _ _ fun _ _ _ _ m13 hm13 => ?_
  refine wpGen_ct_and _ _ _ fun _ => wpGen_ct_cmp _ _ _ _ _
    (select4K_ct _ _ _ _ _ _ _ _ _ _ fun _ _ _ _ => ?_)
  refine callFeMulK_ct rfl hm13 _ _ _ _ _ _ _ _ _ fun _ _ _ _ m14 hm14 => ?_
  refine decodeOkK_ct _ _ _ _ _ _ fun okAll => ?_
  refine wpGen_ct_cmp _ _ _ _ _
    (select4K_ct _ _ _ _ _ _ _ _ _ _ fun fx0 fx1 fx2 fx3 =>
    select4K_ct _ _ _ _ _ _ _ _ _ _ fun fy0 fy1 fy2 fy3 =>
    select4K_ct _ _ _ _ _ _ _ _ _ _ fun ft0 ft1 ft2 ft3 => ?_)
  obtain ⟨h16, hmRest⟩ := array64_reassemble16 (p := out128) (R := R) (a0 := [_, _, _, _])
    rfl ho1 ho2 ho3 (sep_ac (by ac_rfl) hm14)
  refine store128K_ct fx0 fx1 fx2 fx3 fy0 fy1 fy2 fy3 _ _ _ _ ft0 ft1 ft2 ft3 (R := R)
    h16 hmRest fun out1 m' hoOut hm' => ?_
  dsimp only [wpGen, vals, Arg.val]
  simpa only [edPointDecodeBodyLeak, edDecodeXCoreLeak, fePow252m3CallLeak,
    List.append_assoc, List.cons_append, List.nil_append] using hQ okAll out1 m' hoOut hm'

private theorem edScalarmultLoopLeak_one (out pt : BitVec 64) :
    edScalarmultLoopLeak out pt 1 = edScalarmultStepLeak out pt ++ [.branch false] := rfl
private theorem edScalarmultLoopLeak_add2 (out pt : BitVec 64) (k : Nat) :
    edScalarmultLoopLeak out pt (k + 2) =
      edScalarmultStepLeak out pt ++ [.branch true] ++ edScalarmultLoopLeak out pt (k + 1) := rfl
private theorem edScalarmultBaseRawLoopLeak_one (out : BitVec 64) :
    edScalarmultBaseRawLoopLeak out 1 = edScalarmultBaseRawStepLeak out ++ [.branch false] := rfl
private theorem edScalarmultBaseRawLoopLeak_add2 (out : BitVec 64) (k : Nat) :
    edScalarmultBaseRawLoopLeak out (k + 2) =
      edScalarmultBaseRawStepLeak out ++ [.branch true] ++
        edScalarmultBaseRawLoopLeak out (k + 1) := rfl

/-- Constant-time trace soundness of `ed25519_scalarmult`. -/
theorem ed25519Scalarmult_ct :
    ∀ args m tr Q X, edScalarmultCtSpec args m tr Q X →
      ed25519ScalarmultProg.wpGen ObsSem.ct ed25519CtEnv args m tr Q X := by
  rintro ⟨out, pscalar, pt, ⟨⟩⟩ m tr₀ Q X ⟨out0, ks, pt0, R, Rps, ho, hks, hpt, hm, hmps, hQ⟩
  dsimp only [Func.wpGen, ed25519ScalarmultProg]
  refine load4K_ct hks hmps fun k0 k1 k2 k3 => ?_
  let trInit := tr₀ ++ load4Leak pscalar
  let targetTr := trInit ++ edScalarmultLoopLeak out pt 256
  refine wpGen_ct_loop_break_group
    (fun _ m1 tr1 =>
      (∃ outL : List (BitVec 64), outL.length = 16 ∧ (array64 out outL ⋆ (array64 pt pt0 ⋆ R)) m1) ∧
      tr1 = targetTr)
    (fun n (_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rem, ()) m1 tr1 =>
      1 ≤ n ∧ n ≤ 256 ∧ rem = BitVec.ofNat 64 n ∧
      (∃ outL : List (BitVec 64), outL.length = 16 ∧ (array64 out outL ⋆ (array64 pt pt0 ⋆ R)) m1) ∧
      tr1 ++ edScalarmultLoopLeak out pt n = targetTr)
    ?_ ?_ ?_
  · intro _ ⟨rx0, rx1, rx2, rx3, ry0, ry1, ry2, ry3, rz0, rz1, rz2, rz3, rt0, rt1, rt2, rt3, ⟨⟩⟩
      m1 tr1 ⟨⟨outL, hoL, hm1⟩, htr1⟩
    subst htr1
    dsimp only [Blocks.get_here]
    refine store128K_ct rx0 rx1 rx2 rx3 ry0 ry1 ry2 ry3 rz0 rz1 rz2 rz3 rt0 rt1 rt2 rt3
      (R := array64 pt pt0 ⋆ R) hoL hm1 fun out1 m2 ho1 hm2 => ?_
    dsimp only [wpGen, vals, Arg.val]
    simpa only [targetTr, trInit, edScalarmultBodyLeak, List.append_assoc] using
      hQ out1 m2 ho1 (sep_ac (by ac_rfl) hm2)
  · intro B L n ⟨x0, x1, x2, x3, y0, y1, y2, y3, z0, z1, z2, z3, t0, t1, t2, t3, rem, ⟨⟩⟩
      m1 tr1 hB hL ⟨hn1, hn256, hrem, ⟨outL, hoL, hm1⟩, htr1⟩
    subst hrem
    dsimp only [Blocks.get_here]
    refine wpGen_ct_sub_one n hn1 ?_
    refine store128K_ct x0 x1 x2 x3 y0 y1 y2 y3 z0 z1 z2 z3 t0 t1 t2 t3
      (R := array64 pt pt0 ⋆ R) hoL hm1 fun outA m2 hoA hm2 => ?_
    dsimp only [wpGen, vals, Arg.val]; rw [ct_onCall]
    let Pd : PostG LeakTrace [] := fun _ md td =>
      (∃ outD : List (BitVec 64), outD.length = 16 ∧
        (array64 out outD ⋆ (array64 pt pt0 ⋆ R)) md) ∧
      td = ((tr1 ++ store128Leak out) ++ [.call "ed25519_point_double"]) ++
        edPointDoubleBodyLeak out out
    refine ⟨Pd, fun _ _ _ _ _ => False,
      ⟨outA, outA, array64 pt pt0 ⋆ R, array64 pt pt0 ⋆ R, hoA, hoA, hm2, hm2,
        fun out1 m' ho1 hm' => ⟨⟨out1, ho1, hm'⟩, rfl⟩⟩,
      fun ⟨⟩ m3 _ ⟨⟨outD, hoD, hm3⟩, htr3⟩ => ?_, fun _ _ _ _ _ hx => nomatch hx⟩
    rw [htr3]
    refine load128K_ct hoD hm3 fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ?_
    dsimp only [wpGen, vals, Arg.val]; rw [ct_onCall]
    let Pa : PostG LeakTrace [] := fun _ ma ta =>
      (∃ outP : List (BitVec 64), outP.length = 16 ∧
        (array64 out outP ⋆ (array64 pt pt0 ⋆ R)) ma) ∧
      ta = (((((tr1 ++ store128Leak out) ++ [.call "ed25519_point_double"]) ++
        edPointDoubleBodyLeak out out) ++ load128Leak out) ++ [.call "ed25519_point_add"]) ++
        edPointAddBodyLeak out out pt
    refine ⟨Pa, fun _ _ _ _ _ => False,
      ⟨outD, outD, pt0, array64 pt pt0 ⋆ R, array64 pt pt0 ⋆ R, array64 out outD ⋆ R,
        hoD, hoD, hpt, hm3, hm3, sep_ac (by ac_rfl) hm3,
        fun out1 m' ho1 hm' => ⟨⟨out1, ho1, hm'⟩, rfl⟩⟩,
      fun ⟨⟩ m4 _ ⟨⟨outP, hoP, hm4⟩, htr4⟩ => ?_, fun _ _ _ _ _ hx => nomatch hx⟩
    rw [htr4]
    refine load128K_ct hoP hm4 fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ?_
    refine extractBit4K_ct _ _ _ _ _ _ fun _ => ?_
    refine wpGen_ct_cmp _ _ _ _ _
      (select4K_ct _ _ _ _ _ _ _ _ _ _ fun _ _ _ _ =>
      select4K_ct _ _ _ _ _ _ _ _ _ _ fun _ _ _ _ =>
      select4K_ct _ _ _ _ _ _ _ _ _ _ fun _ _ _ _ =>
      select4K_ct _ _ _ _ _ _ _ _ _ _ fun _ _ _ _ =>
      wpGen_ct_cmp _ _ _ _ _ ?_)
    refine wpGen_ct_jnz _ _ _ (fun hcond => ?_) (fun hcond => ?_)
    · dsimp only [Arg.val, CmpOp.evalBits] at hcond
      obtain ⟨k', rfl⟩ : ∃ k', n = k' + 2 := by
        by_cases hn1_eq : n = 1
        · subst hn1_eq; simp at hcond
        · exact ⟨n - 2, by omega⟩
      dsimp only [wpGen, vals, Arg.val]; rw [ct_onJump]
      rw [show k' + 2 - 1 = k' + 1 by omega]
      refine hL (k' + 1) _ m4 _ (by omega) ⟨by omega, by omega, rfl, ⟨outP, hoP, hm4⟩, ?_⟩
      rw [edScalarmultLoopLeak_add2] at htr1
      simpa only [edScalarmultStepLeak, List.append_assoc, List.cons_append, List.nil_append]
        using htr1
    · dsimp only [Arg.val, CmpOp.evalBits] at hcond
      have hn1_eq : n = 1 := by
        by_cases hn1 : n = 1
        · exact hn1
        · exfalso
          obtain ⟨k', hk'⟩ : ∃ k', n = k' + 2 := ⟨n - 2, by omega⟩
          subst hk'
          simp at hcond
          have hv := congrArg BitVec.toNat hcond
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k' + 1 < 2 ^ 64)] at hv
          simp at hv
      subst hn1_eq
      dsimp only [wpGen, vals, Arg.val]; rw [ct_onJump]
      refine hB _ m4 _ ⟨⟨outP, hoP, hm4⟩, ?_⟩
      rw [edScalarmultLoopLeak_one] at htr1
      simpa only [edScalarmultStepLeak, List.append_assoc, List.cons_append, List.nil_append]
        using htr1
  · intro _ L _ hL
    dsimp only [wpGen, vals, Arg.val]; rw [ct_onJump]
    exact hL 256 _ m trInit ⟨by decide, by decide, rfl, ⟨out0, ho, sep_ac (by ac_rfl) hm⟩, rfl⟩

/-- Constant-time trace soundness of `ed25519_scalarmult_base_raw`. -/
theorem ed25519ScalarmultBaseRaw_ct :
    ∀ args m tr Q X, edScalarmultBaseRawCtSpec args m tr Q X →
      ed25519ScalarmultBaseRawProg.wpGen ObsSem.ct ed25519CtEnv args m tr Q X := by
  rintro ⟨out32, _, _, _, _, ⟨⟩⟩ m tr₀ Q X ⟨out0, R, ho, hm, hQ⟩
  dsimp only [Func.wpGen, ed25519ScalarmultBaseRawProg]
  let targetTr := tr₀ ++ edScalarmultBaseRawLoopLeak out32 256
  refine wpGen_ct_loop_break_group
    (fun _ m1 tr1 =>
      (∃ outL : List (BitVec 64), outL.length = 4 ∧ (array64 out32 outL ⋆ R) m1) ∧ tr1 = targetTr)
    (fun n (_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rem, ()) m1 tr1 =>
      1 ≤ n ∧ n ≤ 256 ∧ rem = BitVec.ofNat 64 n ∧
      (∃ outL : List (BitVec 64), outL.length = 4 ∧ (array64 out32 outL ⋆ R) m1) ∧
      tr1 ++ edScalarmultBaseRawLoopLeak out32 n = targetTr)
    ?_ ?_ ?_
  · intro _ ⟨rx0, rx1, rx2, rx3, ry0, ry1, ry2, ry3, rz0, rz1, rz2, rz3, _, _, _, _, ⟨⟩⟩
      m1 tr1 ⟨⟨outL, hoL, hm1⟩, htr1⟩
    subst htr1
    dsimp only [Blocks.get_here]
    refine edEncodePointK_ct hoL hm1 rx0 rx1 rx2 rx3 ry0 ry1 ry2 ry3 rz0 rz1 rz2 rz3 _
      fun out1 m2 ho1 hm2 => ?_
    dsimp only [wpGen, vals, Arg.val]
    simpa only [targetTr, edScalarmultBaseRawBodyLeak, List.append_assoc] using hQ out1 m2 ho1 hm2
  · intro B L n ⟨x0, x1, x2, x3, y0, y1, y2, y3, z0, z1, z2, z3, _, _, _, _, rem, ⟨⟩⟩
      m1 tr1 hB hL ⟨hn1, hn256, hrem, ⟨outL, hoL, hm1⟩, htr1⟩
    subst hrem
    dsimp only [Blocks.get_here]
    refine wpGen_ct_sub_one n hn1 ?_
    refine edPointDoubleK_ct hoL hm1 x0 x1 x2 x3 y0 y1 y2 y3 z0 z1 z2 z3 _
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ tmp2 m2 htmp2 hm2 => ?_
    refine const4K_ct _ _ _ _ _ fun _ _ _ _ => const4K_ct _ _ _ _ _ fun _ _ _ _ =>
      const4K_ct _ _ _ _ _ fun _ _ _ _ => const4K_ct _ _ _ _ _ fun _ _ _ _ => ?_
    refine edPointAddK_ct htmp2 hm2
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ tmp3 m3 htmp3 hm3 => ?_
    refine extractBit4K_ct _ _ _ _ _ _ fun _ => wpGen_ct_cmp _ _ _ _ _
      (select4K_ct _ _ _ _ _ _ _ _ _ _ fun _ _ _ _ =>
      select4K_ct _ _ _ _ _ _ _ _ _ _ fun _ _ _ _ =>
      select4K_ct _ _ _ _ _ _ _ _ _ _ fun _ _ _ _ =>
      select4K_ct _ _ _ _ _ _ _ _ _ _ fun _ _ _ _ =>
      wpGen_ct_cmp _ _ _ _ _ ?_)
    refine wpGen_ct_jnz _ _ _ (fun hcond => ?_) (fun hcond => ?_)
    · dsimp only [Arg.val, CmpOp.evalBits] at hcond
      obtain ⟨k', rfl⟩ : ∃ k', n = k' + 2 := by
        by_cases hn1_eq : n = 1
        · subst hn1_eq; simp at hcond
        · exact ⟨n - 2, by omega⟩
      dsimp only [wpGen, vals, Arg.val]; rw [ct_onJump]
      rw [show k' + 2 - 1 = k' + 1 by omega]
      refine hL (k' + 1) _ m3 _ (by omega) ⟨by omega, by omega, rfl, ⟨tmp3, htmp3, hm3⟩, ?_⟩
      rw [edScalarmultBaseRawLoopLeak_add2] at htr1
      simpa only [edScalarmultBaseRawStepLeak, List.append_assoc, List.cons_append,
        List.nil_append] using htr1
    · dsimp only [Arg.val, CmpOp.evalBits] at hcond
      have hn1_eq : n = 1 := by
        by_cases hn1 : n = 1
        · exact hn1
        · exfalso
          obtain ⟨k', hk'⟩ : ∃ k', n = k' + 2 := ⟨n - 2, by omega⟩
          subst hk'
          simp at hcond
          have hv := congrArg BitVec.toNat hcond
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k' + 1 < 2 ^ 64)] at hv
          simp at hv
      subst hn1_eq
      dsimp only [wpGen, vals, Arg.val]; rw [ct_onJump]
      refine hB _ m3 _ ⟨⟨tmp3, htmp3, hm3⟩, ?_⟩
      rw [edScalarmultBaseRawLoopLeak_one] at htr1
      simpa only [edScalarmultBaseRawStepLeak, List.append_assoc, List.cons_append,
        List.nil_append] using htr1
  · intro _ L _ hL
    dsimp only [wpGen, vals, Arg.val]; rw [ct_onJump]
    exact hL 256 _ m tr₀ ⟨by decide, by decide, rfl, ⟨out0, ho, hm⟩, rfl⟩

/-- Constant-time trace soundness of `ed25519_scalarmult_base` and `ed25519_derive_pubkey`. -/
theorem ed25519ScalarmultBase_ct :
    ∀ args m tr Q X, edScalarmultBaseCtSpec args m tr Q X →
      ed25519ScalarmultBaseProg.wpGen ObsSem.ct ed25519CtEnv args m tr Q X := by
  rintro ⟨out32, pscalar, ⟨⟩⟩ m tr Q X ⟨out0, ks, R, Rps, ho, hks, hm, hmps, hQ⟩
  dsimp only [Func.wpGen, ed25519ScalarmultBaseProg]
  refine load4K_ct hks hmps fun _ _ _ _ => ?_
  dsimp only [wpGen, vals, Arg.val]; rw [ct_onCall]
  let P : PostG LeakTrace [] := fun _ m' tr' =>
    (∃ out1 : List (BitVec 64), out1.length = 4 ∧ (array64 out32 out1 ⋆ R) m') ∧
    tr' = ((tr ++ load4Leak pscalar) ++ [.call "ed25519_scalarmult_base_raw"]) ++
      edScalarmultBaseRawBodyLeak out32
  exact ⟨P, fun _ _ _ _ _ => False,
    ⟨out0, R, ho, hm, fun out1 m' ho1 hm' => ⟨⟨out1, ho1, hm'⟩, rfl⟩⟩,
    fun ⟨⟩ m' _ ⟨⟨out1, ho1, hm'⟩, htr⟩ => by
      rw [htr]
      simpa only [edScalarmultBaseBodyLeak, List.append_assoc, List.cons_append, List.nil_append]
        using hQ out1 m' ho1 hm',
    fun _ _ _ _ _ hx => nomatch hx⟩

theorem ed25519DerivePubkey_ct :
    ∀ args m tr Q X, edScalarmultBaseCtSpec args m tr Q X →
      ed25519DerivePubkeyProg.wpGen ObsSem.ct ed25519CtEnv args m tr Q X := by
  rintro ⟨out32, pscalar, ⟨⟩⟩ m tr Q X ⟨out0, ks, R, Rps, ho, hks, hm, hmps, hQ⟩
  dsimp only [Func.wpGen, ed25519DerivePubkeyProg]
  refine load4K_ct hks hmps fun s0 s1 s2 s3 => clampScalar4K_ct s0 s1 s2 s3 _ fun _ _ _ _ => ?_
  dsimp only [wpGen, vals, Arg.val]; rw [ct_onCall]
  let P : PostG LeakTrace [] := fun _ m' tr' =>
    (∃ out1 : List (BitVec 64), out1.length = 4 ∧ (array64 out32 out1 ⋆ R) m') ∧
    tr' = ((tr ++ load4Leak pscalar) ++ [.call "ed25519_scalarmult_base_raw"]) ++
      edScalarmultBaseRawBodyLeak out32
  exact ⟨P, fun _ _ _ _ _ => False,
    ⟨out0, R, ho, hm, fun out1 m' ho1 hm' => ⟨⟨out1, ho1, hm'⟩, rfl⟩⟩,
    fun ⟨⟩ m' _ ⟨⟨out1, ho1, hm'⟩, htr⟩ => by
      rw [htr]
      simpa only [edScalarmultBaseBodyLeak, List.append_assoc, List.cons_append, List.nil_append]
        using hQ out1 m' ho1 hm',
    fun _ _ _ _ _ hx => nomatch hx⟩

/-- Constant-time trace soundness of `ed25519_scalar_reduce` and `ed25519_scalar_muladd`. -/
theorem ed25519ScalarReduce_ct :
    ∀ args m tr Q X, edScalarReduceCtSpec args m tr Q X →
      ed25519ScalarReduceProg.wpGen ObsSem.ct ed25519CtEnv args m tr Q X := by
  rintro ⟨out32, pin, ⟨⟩⟩ m tr Q X ⟨out0, ins, R, R1, ho, hin, hm, hmin, hQ⟩
  dsimp only [Func.wpGen, ed25519ScalarReduceProg]
  let lo := ins.take 4
  let hi := ins.drop 4
  have hlo : lo.length = 4 := by simp [lo, hin]
  have hhi : hi.length = 4 := by simp [hi, hin]
  have hcat : ins = lo ++ hi := (List.take_append_drop 4 ins).symm
  have hsp := array64_append pin lo hi
  rw [← hcat, hlo] at hsp
  rw [hsp] at hmin
  refine load4K_ct hlo (R := array64 (pin + 32#64) hi ⋆ R1) (sep_ac (by ac_rfl) hmin)
    fun _ _ _ _ => ?_
  refine wpGen_ct_add_off (BitVec.ofNat 64 (4 * 8)) ?_
  refine load4K_ct hhi (R := array64 pin lo ⋆ R1) (sep_ac (by ac_rfl) hmin) fun _ _ _ _ => ?_
  refine edScalarReduce8K_ct _ _ _ _ _ _ _ _ _ fun r0 r1 r2 r3 => ?_
  refine store4K_ct ho hm fun m' hm' => ?_
  dsimp only [wpGen, vals, Arg.val]
  simpa only [edScalarReduceBodyLeak, List.append_assoc] using hQ [r0, r1, r2, r3] m' rfl hm'

theorem ed25519ScalarMuladd_ct :
    ∀ args m tr Q X, edScalarMuladdCtSpec args m tr Q X →
      ed25519ScalarMuladdProg.wpGen ObsSem.ct ed25519CtEnv args m tr Q X := by
  rintro ⟨out32, pa, pb, pc, ⟨⟩⟩ m tr Q X ⟨out0, as, bs, cs, R, Ra, Rb, Rc,
    ho, ha, hb, hc, hm, hma, hmb, hmc, hQ⟩
  dsimp only [Func.wpGen, ed25519ScalarMuladdProg]
  refine load4K_ct ha hma fun _ _ _ _ => load4K_ct hb hmb fun _ _ _ _ =>
    load4K_ct hc hmc fun _ _ _ _ => ?_
  refine mul4x4RegK_ct _ _ _ _ _ _ _ _ _ fun _ _ _ _ _ _ _ _ => ?_
  refine add4K_ct _ _ _ _ _ _ _ _ _ fun _ _ _ _ _ => ?_
  refine wpGen_ct_addc _ _ _ _ fun _ _ => wpGen_ct_addc _ _ _ _ fun _ _ =>
    wpGen_ct_addc _ _ _ _ fun _ _ => wpGen_ct_addc _ _ _ _ fun _ _ => ?_
  refine edScalarReduce8K_ct _ _ _ _ _ _ _ _ _ fun r0 r1 r2 r3 => ?_
  refine store4K_ct ho hm fun m' hm' => ?_
  dsimp only [wpGen, vals, Arg.val]
  simpa only [edScalarMuladdBodyLeak, List.append_assoc] using hQ [r0, r1, r2, r3] m' rfl hm'

/-- Full DOIT `Func.IsCT`, two-run `ct_noninterference`, and conjoined `wp_and_ct` for
`ed25519_scalarmult`, `ed25519_scalarmult_base`, and `ed25519_derive_pubkey`. -/
theorem ed25519Scalarmult_isCT :
    Func.IsCT ed25519CtEnv ed25519ScalarmultProg
      (fun pub _ => (pub.out, pub.pscalar, pub.pt, ()))
      (fun _ sec => sec.m) edScalarmultValid
      (fun pub => edScalarmultBodyLeak pub.out pub.pscalar pub.pt) := by
  rintro ⟨out, pscalar, pt⟩ ⟨ks, P, out0, R, m⟩ tr₀ hv
  dsimp only [edScalarmultValid] at hv
  rcases hv with ⟨hks, hbP, hout0, hm⟩
  obtain ⟨ptWs, hptLen, _, hptAt⟩ := eq_At_to_array64_16 (p := pt)
    (extPointBytes_length P)
  rw [extPointBytes_to_pointMemAt hbP] at hptAt
  rw [hptAt] at hm
  have hmA : (array64 out out0 ⋆ array64 pt ptWs ⋆ (array64 pscalar ks ⋆ R)) m :=
    sep_ac (by ac_rfl) hm
  have hmB : (array64 pscalar ks ⋆ (array64 out out0 ⋆ array64 pt ptWs ⋆ R)) m :=
    sep_ac (by ac_rfl) hm
  exact ed25519Scalarmult_ct _ m tr₀ _ _
    ⟨out0, ks, ptWs, array64 pscalar ks ⋆ R, array64 out out0 ⋆ array64 pt ptWs ⋆ R,
      hout0, hks, hptLen, hmA, hmB, fun _ _ _ _ => rfl⟩

theorem ed25519Scalarmult_ct_noninterference
    (pub : EdScalarmultPub) (sec₁ sec₂ : EdScalarmultSec)
    (hv₁ : edScalarmultValid pub sec₁) (hv₂ : edScalarmultValid pub sec₂) :
    ∃ L : LeakTrace,
      ed25519ScalarmultProg.wpGen ObsSem.ct ed25519CtEnv
        (pub.out, pub.pscalar, pub.pt, ()) sec₁.m [] (fun _ _ tr => tr = L)
        (fun _ _ _ _ _ => False) ∧
      ed25519ScalarmultProg.wpGen ObsSem.ct ed25519CtEnv
        (pub.out, pub.pscalar, pub.pt, ()) sec₂.m [] (fun _ _ tr => tr = L)
        (fun _ _ _ _ _ => False) :=
  Func.ct_noninterference ed25519Scalarmult_isCT hv₁ hv₂

theorem ed25519Scalarmult_wp_and_ct
    (pub : EdScalarmultPub) (sec : EdScalarmultSec) (tr₀ : LeakTrace)
    (hv : edScalarmultValid pub sec) :
    ed25519ScalarmultProg.wpGen (ObsSem.plain.prod ObsSem.ct)
      ((WpEnvG.ofEnv ed25519Env).Prod ed25519CtEnv)
      (pub.out, pub.pscalar, pub.pt, ()) sec.m ((), tr₀)
      (fun _ m' w =>
        (pointMemAt pub.out (edScalarmult (limbsVal sec.ks) sec.pt) ⋆
          pointMemAt pub.pt sec.pt ⋆ array64 pub.pscalar sec.ks ⋆ sec.R) m' ∧
        w.2 = tr₀ ++ edScalarmultBodyLeak pub.out pub.pscalar pub.pt)
      (fun _ _ _ _ _ => False) := by
  rcases hv with ⟨hks, hbP, hout0, hm⟩
  have hmW : (array64 pub.out sec.out0 ⋆ pointMemAt pub.pt sec.pt ⋆
      (array64 pub.pscalar sec.ks ⋆ sec.R)) sec.m := sep_ac (by ac_rfl) hm
  have hmS : (array64 pub.pscalar sec.ks ⋆
      (array64 pub.out sec.out0 ⋆ pointMemAt pub.pt sec.pt ⋆ sec.R)) sec.m :=
    sep_ac (by ac_rfl) hm
  have hwp := ed25519Scalarmult_correct ed25519Env (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
    (pub.out, pub.pscalar, pub.pt, ()) sec.m
    (fun _ m' => (pointMemAt pub.out (edScalarmult (limbsVal sec.ks) sec.pt) ⋆
      pointMemAt pub.pt sec.pt ⋆ array64 pub.pscalar sec.ks ⋆ sec.R) m')
    (fun _ _ _ _ => False)
    ⟨sec.pt, sec.ks, sec.out0, array64 pub.pscalar sec.ks ⋆ sec.R, hbP, hks, hout0, hmW,
      ⟨hks, ⟨array64 pub.out sec.out0 ⋆ pointMemAt pub.pt sec.pt ⋆ sec.R, hmS⟩⟩,
      fun m' hm' => sep_ac (by ac_rfl) hm'⟩
  have hct := ed25519Scalarmult_isCT pub sec tr₀ ⟨hks, hbP, hout0, hm⟩
  have hconj := Func.wp_and_ct_conj ed25519Scalarmult_wf hwp hct
  exact Func.wpGen_conseq (ObsSem.prod_mono ObsSem.plain_mono ObsSem.ct_mono)
    (fun _ _ _ _ _ _ _ _ h => h) ed25519Scalarmult_wf
    (fun _ _ _ h => h) (fun _ _ _ _ _ h => h.1) hconj

theorem ed25519ScalarmultBase_isCT :
    Func.IsCT ed25519CtEnv ed25519ScalarmultBaseProg
      (fun pub _ => (pub.out, pub.pscalar, ())) (fun _ sec => sec.m)
      edBaseValid (fun pub => edScalarmultBaseBodyLeak pub.out pub.pscalar) := by
  intro pub sec tr₀ hv
  rcases pub with ⟨out, pscalar⟩
  rcases sec with ⟨ks, out0, R, m⟩
  dsimp only [edBaseValid] at hv
  dsimp only
  rcases hv with ⟨hks, hout0, hm⟩
  have hmA : (array64 out out0 ⋆ (array64 pscalar ks ⋆ R)) m := sep_ac (by ac_rfl) hm
  have hmB : (array64 pscalar ks ⋆ (array64 out out0 ⋆ R)) m := sep_ac (by ac_rfl) hm
  exact ed25519ScalarmultBase_ct (out, pscalar, ()) m tr₀ _ _
    ⟨out0, ks, array64 pscalar ks ⋆ R, array64 out out0 ⋆ R, hout0, hks,
      hmA, hmB, fun _ _ _ _ => rfl⟩

theorem ed25519DerivePubkey_isCT :
    Func.IsCT ed25519CtEnv ed25519DerivePubkeyProg
      (fun pub _ => (pub.out, pub.pscalar, ())) (fun _ sec => sec.m)
      edBaseValid (fun pub => edScalarmultBaseBodyLeak pub.out pub.pscalar) := by
  intro pub sec tr₀ hv
  rcases pub with ⟨out, pscalar⟩
  rcases sec with ⟨ks, out0, R, m⟩
  dsimp only [edBaseValid] at hv
  dsimp only
  rcases hv with ⟨hks, hout0, hm⟩
  have hmA : (array64 out out0 ⋆ (array64 pscalar ks ⋆ R)) m := sep_ac (by ac_rfl) hm
  have hmB : (array64 pscalar ks ⋆ (array64 out out0 ⋆ R)) m := sep_ac (by ac_rfl) hm
  exact ed25519DerivePubkey_ct (out, pscalar, ()) m tr₀ _ _
    ⟨out0, ks, array64 pscalar ks ⋆ R, array64 out out0 ⋆ R, hout0, hks,
      hmA, hmB, fun _ _ _ _ => rfl⟩

theorem ed25519ScalarmultBase_ct_noninterference (pub : EdBasePub) (s₁ s₂ : EdBaseSec)
    (h1 : edBaseValid pub s₁) (h2 : edBaseValid pub s₂) :
    ∃ L : LeakTrace,
      ed25519ScalarmultBaseProg.wpGen ObsSem.ct ed25519CtEnv (pub.out, pub.pscalar, ()) s₁.m
        [] (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) ∧
      ed25519ScalarmultBaseProg.wpGen ObsSem.ct ed25519CtEnv (pub.out, pub.pscalar, ()) s₂.m
        [] (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) :=
  Func.ct_noninterference ed25519ScalarmultBase_isCT h1 h2

theorem ed25519DerivePubkey_ct_noninterference (pub : EdBasePub) (s₁ s₂ : EdBaseSec)
    (h1 : edBaseValid pub s₁) (h2 : edBaseValid pub s₂) :
    ∃ L : LeakTrace,
      ed25519DerivePubkeyProg.wpGen ObsSem.ct ed25519CtEnv (pub.out, pub.pscalar, ()) s₁.m
        [] (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) ∧
      ed25519DerivePubkeyProg.wpGen ObsSem.ct ed25519CtEnv (pub.out, pub.pscalar, ()) s₂.m
        [] (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) :=
  Func.ct_noninterference ed25519DerivePubkey_isCT h1 h2

private theorem wrap2BufCheckK_ct (req0 reqOut : Nat) (callee : Sym)
    (bodyLeak : BitVec 64 → BitVec 64 → LeakTrace)
    (p0 p1 pout l0 l1 lOut : BitVec 64) (m : Mem 64) (tr₀ : LeakTrace)
    (hcall : l0 = BitVec.ofNat 64 req0 → lOut = BitVec.ofNat 64 reqOut →
      ed25519CtEnv.call callee [i64, i64] [] (pout, p0, ()) m
        ((tr₀ ++ [.branch true, .branch true]) ++ [.call callee])
        (fun _ _ tr => tr = tr₀ ++ bytes2CheckLeak callee req0 reqOut l0 lOut (bodyLeak pout p0))
        (fun _ _ _ _ _ => False)) :
    (wrap2BufCheckK req0 reqOut callee).wpGen ObsSem.ct ed25519CtEnv
      (p0, l0, p1, l1, pout, lOut, ()) m tr₀
      (fun _ _ tr => tr = tr₀ ++ bytes2CheckLeak callee req0 reqOut l0 lOut (bodyLeak pout p0))
      (fun _ _ _ _ _ => False) := by
  dsimp only [Func.wpGen, wrap2BufCheckK]
  refine wpGen_ct_cmp _ _ _ _ _ ?_
  refine wpGen_ct_jnz _ _ _ (fun hc => ?_) (fun hc => ?_)
  · dsimp only [Arg.val, CmpOp.evalBits] at hc
    have hc0 : l0 = BitVec.ofNat 64 req0 := by simpa using hc
    refine wpGen_ct_cmp _ _ _ _ _ ?_
    refine wpGen_ct_jnz _ _ _ (fun ho => ?_) (fun ho => ?_)
    · dsimp only [Arg.val, CmpOp.evalBits] at ho
      have hco : lOut = BitVec.ofNat 64 reqOut := by simpa using ho
      dsimp only [wpGen, vals, Arg.val]; rw [ct_onCall]
      refine ⟨fun _ _ tr => tr = tr₀ ++ bytes2CheckLeak callee req0 reqOut l0 lOut
        (bodyLeak pout p0), fun _ _ _ _ _ => False,
        by simpa only [List.append_assoc, List.cons_append, List.nil_append] using hcall hc0 hco,
        fun ⟨⟩ _ _ htr => htr, fun _ _ _ _ _ hx => nomatch hx⟩
    · dsimp only [Arg.val, CmpOp.evalBits] at ho
      have hco : lOut ≠ BitVec.ofNat 64 reqOut := by simpa using ho
      dsimp only [wpGen, vals, Arg.val, bytes2CheckLeak]
      simp [hc0, hco]
  · dsimp only [Arg.val, CmpOp.evalBits] at hc
    have hc0 : l0 ≠ BitVec.ofNat 64 req0 := by simpa using hc
    dsimp only [wpGen, vals, Arg.val, bytes2CheckLeak]
    simp [hc0]

private theorem wrap3BufCheckK_ct (req0 req1 reqOut : Nat) (callee : Sym)
    (bodyLeak : BitVec 64 → BitVec 64 → BitVec 64 → LeakTrace)
    (p0 p1 pout l0 l1 lOut : BitVec 64) (m : Mem 64) (tr₀ : LeakTrace)
    (hcall : l0 = BitVec.ofNat 64 req0 → l1 = BitVec.ofNat 64 req1 →
      lOut = BitVec.ofNat 64 reqOut →
      ed25519CtEnv.call callee [i64, i64, i64] [] (pout, p0, p1, ()) m
        ((tr₀ ++ [.branch true, .branch true, .branch true]) ++ [.call callee])
        (fun _ _ tr =>
          tr = tr₀ ++ bytes3CheckLeak callee req0 req1 reqOut l0 l1 lOut (bodyLeak pout p0 p1))
        (fun _ _ _ _ _ => False)) :
    (wrap3BufCheckK req0 req1 reqOut callee).wpGen ObsSem.ct ed25519CtEnv
      (p0, l0, p1, l1, pout, lOut, ()) m tr₀
      (fun _ _ tr =>
        tr = tr₀ ++ bytes3CheckLeak callee req0 req1 reqOut l0 l1 lOut (bodyLeak pout p0 p1))
      (fun _ _ _ _ _ => False) := by
  dsimp only [Func.wpGen, wrap3BufCheckK]
  refine wpGen_ct_cmp _ _ _ _ _ ?_
  refine wpGen_ct_jnz _ _ _ (fun hc0b => ?_) (fun hc0b => ?_)
  · dsimp only [Arg.val, CmpOp.evalBits] at hc0b
    have hc0 : l0 = BitVec.ofNat 64 req0 := by simpa using hc0b
    refine wpGen_ct_cmp _ _ _ _ _ ?_
    refine wpGen_ct_jnz _ _ _ (fun hc1b => ?_) (fun hc1b => ?_)
    · dsimp only [Arg.val, CmpOp.evalBits] at hc1b
      have hc1 : l1 = BitVec.ofNat 64 req1 := by simpa using hc1b
      refine wpGen_ct_cmp _ _ _ _ _ ?_
      refine wpGen_ct_jnz _ _ _ (fun hcob => ?_) (fun hcob => ?_)
      · dsimp only [Arg.val, CmpOp.evalBits] at hcob
        have hco : lOut = BitVec.ofNat 64 reqOut := by simpa using hcob
        dsimp only [wpGen, vals, Arg.val]; rw [ct_onCall]
        refine ⟨fun _ _ tr => tr = tr₀ ++ bytes3CheckLeak callee req0 req1 reqOut l0 l1 lOut
          (bodyLeak pout p0 p1), fun _ _ _ _ _ => False,
          by simpa only [List.append_assoc, List.cons_append, List.nil_append] using
            hcall hc0 hc1 hco,
          fun ⟨⟩ _ _ htr => htr, fun _ _ _ _ _ hx => nomatch hx⟩
      · dsimp only [Arg.val, CmpOp.evalBits] at hcob
        have hco : lOut ≠ BitVec.ofNat 64 reqOut := by simpa using hcob
        dsimp only [wpGen, vals, Arg.val, bytes3CheckLeak]
        simp [hc0, hc1, hco]
    · dsimp only [Arg.val, CmpOp.evalBits] at hc1b
      have hc1 : l1 ≠ BitVec.ofNat 64 req1 := by simpa using hc1b
      dsimp only [wpGen, vals, Arg.val, bytes3CheckLeak]
      simp [hc0, hc1]
  · dsimp only [Arg.val, CmpOp.evalBits] at hc0b
    have hc0 : l0 ≠ BitVec.ofNat 64 req0 := by simpa using hc0b
    dsimp only [wpGen, vals, Arg.val, bytes3CheckLeak]
    simp [hc0]

/-- Constant-time trace determinism of all 9 6-arg C ABI `*_bytes` entry points
(`ObsSem.ct`, trace depends only on public buffer pointers & public lengths). -/
theorem ed25519ScalarmultBaseBytes_ct {in0Bs out0Bs : List UInt8}
    (h0 : in0Bs.length = 32) (hOut : out0Bs.length = 32) {R : Mem 64 → Prop}
    {p0 p1 pout : BitVec 64} {m : Mem 64}
    (hm : (Eq (in0Bs.At p0) ⋆ Eq (out0Bs.At pout) ⋆ R) m) (l1 : BitVec 64)
    (tr₀ : LeakTrace) :
    ed25519ScalarmultBaseBytesProg.wpGen ObsSem.ct ed25519CtEnv
      (p0, BitVec.ofNat 64 in0Bs.length, p1, l1, pout, BitVec.ofNat 64 out0Bs.length, ())
      m tr₀
      (fun _ _ tr => tr = tr₀ ++ bytes2CheckLeak "ed25519_scalarmult_base" 32 32
        (BitVec.ofNat 64 in0Bs.length) (BitVec.ofNat 64 out0Bs.length)
        (edScalarmultBaseBodyLeak pout p0))
      (fun _ _ _ _ _ => False) := by
  refine wrap2BufCheckK_ct 32 32 "ed25519_scalarmult_base" edScalarmultBaseBodyLeak
    p0 p1 pout _ l1 _ m tr₀ fun _ _ => ?_
  obtain ⟨ks, hks, _, _, hksAt⟩ := bytes32_4words_of_At (p := p0) h0
  obtain ⟨out0, hout, _, _, houtAt⟩ := bytes32_4words_of_At (p := pout) hOut
  rw [hksAt, houtAt] at hm
  exact ⟨out0, ks, array64 p0 ks ⋆ R, array64 pout out0 ⋆ R, hout, hks,
    sep_ac (by ac_rfl) hm, sep_ac (by ac_rfl) hm, fun _ _ _ _ => by
      simp [bytes2CheckLeak, h0, hOut, List.append_assoc]⟩

theorem ed25519DerivePubkeyBytes_ct {in0Bs out0Bs : List UInt8}
    (h0 : in0Bs.length = 32) (hOut : out0Bs.length = 32) {R : Mem 64 → Prop}
    {p0 p1 pout : BitVec 64} {m : Mem 64}
    (hm : (Eq (in0Bs.At p0) ⋆ Eq (out0Bs.At pout) ⋆ R) m) (l1 : BitVec 64)
    (tr₀ : LeakTrace) :
    ed25519DerivePubkeyBytesProg.wpGen ObsSem.ct ed25519CtEnv
      (p0, BitVec.ofNat 64 in0Bs.length, p1, l1, pout, BitVec.ofNat 64 out0Bs.length, ())
      m tr₀
      (fun _ _ tr => tr = tr₀ ++ bytes2CheckLeak "ed25519_derive_pubkey" 32 32
        (BitVec.ofNat 64 in0Bs.length) (BitVec.ofNat 64 out0Bs.length)
        (edScalarmultBaseBodyLeak pout p0))
      (fun _ _ _ _ _ => False) := by
  refine wrap2BufCheckK_ct 32 32 "ed25519_derive_pubkey" edScalarmultBaseBodyLeak
    p0 p1 pout _ l1 _ m tr₀ fun _ _ => ?_
  obtain ⟨ks, hks, _, _, hksAt⟩ := bytes32_4words_of_At (p := p0) h0
  obtain ⟨out0, hout, _, _, houtAt⟩ := bytes32_4words_of_At (p := pout) hOut
  rw [hksAt, houtAt] at hm
  exact ⟨out0, ks, array64 p0 ks ⋆ R, array64 pout out0 ⋆ R, hout, hks,
    sep_ac (by ac_rfl) hm, sep_ac (by ac_rfl) hm, fun _ _ _ _ => by
      simp [bytes2CheckLeak, h0, hOut, List.append_assoc]⟩

theorem ed25519ScalarReduceBytes_ct {in0Bs out0Bs : List UInt8}
    (h0 : in0Bs.length = 64) (hOut : out0Bs.length = 32) {R : Mem 64 → Prop}
    {p0 p1 pout : BitVec 64} {m : Mem 64}
    (hm : (Eq (in0Bs.At p0) ⋆ Eq (out0Bs.At pout) ⋆ R) m) (l1 : BitVec 64)
    (tr₀ : LeakTrace) :
    ed25519ScalarReduceBytesProg.wpGen ObsSem.ct ed25519CtEnv
      (p0, BitVec.ofNat 64 in0Bs.length, p1, l1, pout, BitVec.ofNat 64 out0Bs.length, ())
      m tr₀
      (fun _ _ tr => tr = tr₀ ++ bytes2CheckLeak "ed25519_scalar_reduce" 64 32
        (BitVec.ofNat 64 in0Bs.length) (BitVec.ofNat 64 out0Bs.length)
        (edScalarReduceBodyLeak pout p0))
      (fun _ _ _ _ _ => False) := by
  refine wrap2BufCheckK_ct 64 32 "ed25519_scalar_reduce" edScalarReduceBodyLeak
    p0 p1 pout _ l1 _ m tr₀ fun _ _ => ?_
  obtain ⟨ins, hins, _, hinsAt⟩ := eq_At_to_array64_8 (p := p0) h0
  obtain ⟨out0, hout, _, _, houtAt⟩ := bytes32_4words_of_At (p := pout) hOut
  rw [hinsAt, houtAt] at hm
  exact ⟨out0, ins, array64 p0 ins ⋆ R, array64 pout out0 ⋆ R, hout, hins,
    sep_ac (by ac_rfl) hm, sep_ac (by ac_rfl) hm, fun _ _ _ _ => by
      simp [bytes2CheckLeak, h0, hOut, List.append_assoc]⟩

theorem ed25519PointDoubleBytes_ct {in0Bs out0Bs : List UInt8}
    (h0 : in0Bs.length = 128) (hOut : out0Bs.length = 128) {R : Mem 64 → Prop}
    {p0 p1 pout : BitVec 64} {m : Mem 64}
    (hm : (Eq (in0Bs.At p0) ⋆ Eq (out0Bs.At pout) ⋆ R) m) (l1 : BitVec 64) (tr₀ : LeakTrace) :
    ed25519PointDoubleBytesProg.wpGen ObsSem.ct ed25519CtEnv
      (p0, BitVec.ofNat 64 in0Bs.length, p1, l1, pout, BitVec.ofNat 64 out0Bs.length, ())
      m tr₀
      (fun _ _ tr => tr = tr₀ ++ bytes2CheckLeak "ed25519_point_double" 128 128
        (BitVec.ofNat 64 in0Bs.length) (BitVec.ofNat 64 out0Bs.length)
        (edPointDoubleBodyLeak pout p0))
      (fun _ _ _ _ _ => False) := by
  refine wrap2BufCheckK_ct 128 128 "ed25519_point_double" edPointDoubleBodyLeak
    p0 p1 pout _ l1 _ m tr₀ fun _ _ => ?_
  obtain ⟨inWs, hin, _, hinAt⟩ := eq_At_to_array64_16 (p := p0) h0
  obtain ⟨out0, hout, _, houtAt⟩ := eq_At_to_array64_16 (p := pout) hOut
  rw [hinAt, houtAt] at hm
  exact ⟨out0, inWs, array64 p0 inWs ⋆ R, array64 pout out0 ⋆ R, hout, hin,
    sep_ac (by ac_rfl) hm, sep_ac (by ac_rfl) hm, fun _ _ _ _ => by
      simp [bytes2CheckLeak, h0, hOut, List.append_assoc]⟩

theorem ed25519EncodePointBytes_ct {in0Bs out0Bs : List UInt8}
    (h0 : in0Bs.length = 128) (hOut : out0Bs.length = 32) {R : Mem 64 → Prop}
    {p0 p1 pout : BitVec 64} {m : Mem 64}
    (hm : (Eq (in0Bs.At p0) ⋆ Eq (out0Bs.At pout) ⋆ R) m) (l1 : BitVec 64) (tr₀ : LeakTrace) :
    ed25519EncodePointBytesProg.wpGen ObsSem.ct ed25519CtEnv
      (p0, BitVec.ofNat 64 in0Bs.length, p1, l1, pout, BitVec.ofNat 64 out0Bs.length, ())
      m tr₀
      (fun _ _ tr => tr = tr₀ ++ bytes2CheckLeak "ed25519_encode_point" 128 32
        (BitVec.ofNat 64 in0Bs.length) (BitVec.ofNat 64 out0Bs.length)
        (edEncodePointBodyLeak pout p0))
      (fun _ _ _ _ _ => False) := by
  refine wrap2BufCheckK_ct 128 32 "ed25519_encode_point" edEncodePointBodyLeak
    p0 p1 pout _ l1 _ m tr₀ fun _ _ => ?_
  obtain ⟨inWs, hin, _, hinAt⟩ := eq_At_to_array64_16 (p := p0) h0
  obtain ⟨out0, hout, _, _, houtAt⟩ := bytes32_4words_of_At (p := pout) hOut
  rw [hinAt, houtAt] at hm
  exact ⟨out0, inWs, array64 p0 inWs ⋆ R, array64 pout out0 ⋆ R, hout, hin,
    sep_ac (by ac_rfl) hm, sep_ac (by ac_rfl) hm, fun _ _ _ _ => by
      simp [bytes2CheckLeak, h0, hOut, List.append_assoc]⟩

theorem ed25519PointAddBytes_ct {in0Bs in1Bs out0Bs : List UInt8}
    (h0 : in0Bs.length = 128) (h1 : in1Bs.length = 128) (hOut : out0Bs.length = 128)
    {R : Mem 64 → Prop} {p0 p1 pout : BitVec 64} {m : Mem 64}
    (hm : (Eq (in0Bs.At p0) ⋆ Eq (in1Bs.At p1) ⋆ Eq (out0Bs.At pout) ⋆ R) m) (tr₀ : LeakTrace) :
    ed25519PointAddBytesProg.wpGen ObsSem.ct ed25519CtEnv
      (p0, BitVec.ofNat 64 in0Bs.length, p1, BitVec.ofNat 64 in1Bs.length,
        pout, BitVec.ofNat 64 out0Bs.length, ()) m tr₀
      (fun _ _ tr => tr = tr₀ ++ bytes3CheckLeak "ed25519_point_add" 128 128 128
        (BitVec.ofNat 64 in0Bs.length) (BitVec.ofNat 64 in1Bs.length)
        (BitVec.ofNat 64 out0Bs.length) (edPointAddBodyLeak pout p0 p1))
      (fun _ _ _ _ _ => False) := by
  refine wrap3BufCheckK_ct 128 128 128 "ed25519_point_add" edPointAddBodyLeak
    p0 p1 pout _ _ _ m tr₀ fun _ _ _ => ?_
  obtain ⟨w0, hw0, _, hAt0⟩ := eq_At_to_array64_16 (p := p0) h0
  obtain ⟨w1, hw1, _, hAt1⟩ := eq_At_to_array64_16 (p := p1) h1
  obtain ⟨out0, hout, _, houtAt⟩ := eq_At_to_array64_16 (p := pout) hOut
  rw [hAt0, hAt1, houtAt] at hm
  exact ⟨out0, w0, w1, array64 p0 w0 ⋆ array64 p1 w1 ⋆ R, array64 p1 w1 ⋆ array64 pout out0 ⋆ R,
    array64 p0 w0 ⋆ array64 pout out0 ⋆ R, hout, hw0, hw1,
    sep_ac (by ac_rfl) hm, sep_ac (by ac_rfl) hm, sep_ac (by ac_rfl) hm, fun _ _ _ _ => by
      simp [bytes3CheckLeak, h0, h1, hOut, List.append_assoc]⟩

theorem ed25519ScalarmultBytes_ct {in0Bs in1Bs out0Bs : List UInt8}
    (h0 : in0Bs.length = 32) (h1 : in1Bs.length = 128) (hOut : out0Bs.length = 128)
    {R : Mem 64 → Prop} {p0 p1 pout : BitVec 64} {m : Mem 64}
    (hm : (Eq (in0Bs.At p0) ⋆ Eq (in1Bs.At p1) ⋆ Eq (out0Bs.At pout) ⋆ R) m) (tr₀ : LeakTrace) :
    ed25519ScalarmultBytesProg.wpGen ObsSem.ct ed25519CtEnv
      (p0, BitVec.ofNat 64 in0Bs.length, p1, BitVec.ofNat 64 in1Bs.length,
        pout, BitVec.ofNat 64 out0Bs.length, ()) m tr₀
      (fun _ _ tr => tr = tr₀ ++ bytes3CheckLeak "ed25519_scalarmult" 32 128 128
        (BitVec.ofNat 64 in0Bs.length) (BitVec.ofNat 64 in1Bs.length)
        (BitVec.ofNat 64 out0Bs.length) (edScalarmultBodyLeak pout p0 p1))
      (fun _ _ _ _ _ => False) := by
  refine wrap3BufCheckK_ct 32 128 128 "ed25519_scalarmult" edScalarmultBodyLeak
    p0 p1 pout _ _ _ m tr₀ fun _ _ _ => ?_
  obtain ⟨ks, hks, _, _, hksAt⟩ := bytes32_4words_of_At (p := p0) h0
  obtain ⟨pt0, hpt, _, hptAt⟩ := eq_At_to_array64_16 (p := p1) h1
  obtain ⟨out0, hout, _, houtAt⟩ := eq_At_to_array64_16 (p := pout) hOut
  rw [hksAt, hptAt, houtAt] at hm
  exact ⟨out0, ks, pt0, array64 p0 ks ⋆ R, array64 p1 pt0 ⋆ array64 pout out0 ⋆ R,
    hout, hks, hpt, sep_ac (by ac_rfl) hm, sep_ac (by ac_rfl) hm, fun _ _ _ _ => by
      simp [bytes3CheckLeak, h0, h1, hOut, List.append_assoc]⟩

theorem ed25519PointDecodeBytes_ct {in0Bs out0Bs : List UInt8}
    (h0 : in0Bs.length = 32) (hOut : out0Bs.length = 128) {R : Mem 64 → Prop}
    {p0 p1 pout : BitVec 64} {m : Mem 64}
    (hm : (Eq (in0Bs.At p0) ⋆ Eq (out0Bs.At pout) ⋆ R) m) (l1 : BitVec 64) (tr₀ : LeakTrace) :
    ed25519PointDecodeBytesProg.wpGen ObsSem.ct ed25519CtEnv
      (p0, BitVec.ofNat 64 in0Bs.length, p1, l1, pout, BitVec.ofNat 64 out0Bs.length, ())
      m tr₀
      (fun _ _ tr => tr = tr₀ ++ bytes2CheckLeak "ed25519_point_decode" 32 128
        (BitVec.ofNat 64 in0Bs.length) (BitVec.ofNat 64 out0Bs.length)
        (edPointDecodeBodyLeak pout p0))
      (fun _ _ _ _ _ => False) := by
  dsimp only [Func.wpGen, ed25519PointDecodeBytesProg]
  refine wpGen_ct_cmp _ _ _ _ _ ?_
  refine wpGen_ct_jnz _ _ _ (fun hc0b => ?_) (fun hc0b => by
    dsimp only [Arg.val, CmpOp.evalBits] at hc0b
    have : BitVec.ofNat 64 in0Bs.length = 32#64 := by rw [h0]
    simp [this] at hc0b)
  refine wpGen_ct_cmp _ _ _ _ _ ?_
  refine wpGen_ct_jnz _ _ _ (fun hcob => ?_) (fun hcob => by
    dsimp only [Arg.val, CmpOp.evalBits] at hcob
    have : BitVec.ofNat 64 out0Bs.length = 128#64 := by rw [hOut]
    simp [this] at hcob)
  dsimp only [wpGen, vals, Arg.val]; rw [ct_onCall]
  obtain ⟨inWs, hin, _, _, hinAt⟩ := bytes32_4words_of_At (p := p0) h0
  obtain ⟨out0, hout, _, houtAt⟩ := eq_At_to_array64_16 (p := pout) hOut
  rw [hinAt, houtAt] at hm
  refine ⟨fun _ _ tr => tr = tr₀ ++ bytes2CheckLeak "ed25519_point_decode" 32 128
      (BitVec.ofNat 64 in0Bs.length) (BitVec.ofNat 64 out0Bs.length)
      (edPointDecodeBodyLeak pout p0), fun _ _ _ _ _ => False, ?_,
    fun ⟨_, _⟩ _ _ htr => htr, fun _ _ _ _ _ hx => nomatch hx⟩
  exact ⟨out0, inWs, array64 p0 inWs ⋆ R, array64 pout out0 ⋆ R, hout, hin,
    sep_ac (by ac_rfl) hm, sep_ac (by ac_rfl) hm, fun _ _ _ _ => by
      simp [bytes2CheckLeak, h0, hOut, List.append_assoc]⟩

theorem ed25519ScalarMuladdBytes_ct {in0Bs in1Bs out0Bs : List UInt8}
    (h0 : in0Bs.length = 32) (h1 : in1Bs.length = 64) (hOut : out0Bs.length = 32)
    {R : Mem 64 → Prop} {p0 p1 pout : BitVec 64} {m : Mem 64}
    (hm : (Eq (in0Bs.At p0) ⋆ Eq (in1Bs.At p1) ⋆ Eq (out0Bs.At pout) ⋆ R) m) (tr₀ : LeakTrace) :
    ed25519ScalarMuladdBytesProg.wpGen ObsSem.ct ed25519CtEnv
      (p0, BitVec.ofNat 64 in0Bs.length, p1, BitVec.ofNat 64 in1Bs.length,
        pout, BitVec.ofNat 64 out0Bs.length, ()) m tr₀
      (fun _ _ tr => tr = tr₀ ++ bytes3CheckLeak "ed25519_scalar_muladd" 32 64 32
        (BitVec.ofNat 64 in0Bs.length) (BitVec.ofNat 64 in1Bs.length)
        (BitVec.ofNat 64 out0Bs.length) (edScalarMuladdBodyLeak pout p0 p1 (p1 + 32#64)))
      (fun _ _ _ _ _ => False) := by
  dsimp only [Func.wpGen, ed25519ScalarMuladdBytesProg]
  refine wpGen_ct_cmp _ _ _ _ _ ?_
  refine wpGen_ct_jnz _ _ _ (fun hc0b => ?_) (fun hc0b => by
    dsimp only [Arg.val, CmpOp.evalBits] at hc0b
    have : BitVec.ofNat 64 in0Bs.length = 32#64 := by rw [h0]
    simp [this] at hc0b)
  refine wpGen_ct_cmp _ _ _ _ _ ?_
  refine wpGen_ct_jnz _ _ _ (fun hc1b => ?_) (fun hc1b => by
    dsimp only [Arg.val, CmpOp.evalBits] at hc1b
    have : BitVec.ofNat 64 in1Bs.length = 64#64 := by rw [h1]
    simp [this] at hc1b)
  refine wpGen_ct_cmp _ _ _ _ _ ?_
  refine wpGen_ct_jnz _ _ _ (fun hcob => ?_) (fun hcob => by
    dsimp only [Arg.val, CmpOp.evalBits] at hcob
    have : BitVec.ofNat 64 out0Bs.length = 32#64 := by rw [hOut]
    simp [this] at hcob)
  refine wpGen_ct_add_off 32#64 ?_
  dsimp only [wpGen, vals, Arg.val]; rw [ct_onCall]
  let bBs := in1Bs.take 32
  let cBs := in1Bs.drop 32
  have hbLen : bBs.length = 32 := by simp [bBs, List.length_take, h1]
  have hcLen : cBs.length = 32 := by simp [cBs, List.length_drop, h1]
  have hsplitIn1 : Eq (in1Bs.At p1) = Eq (bBs.At p1) ⋆ Eq (cBs.At (p1 + 32#64)) := by
    have hcat : in1Bs = bBs ++ cBs := (List.take_append_drop 32 in1Bs).symm
    have heq := eq_append_At p1 bBs cBs (by rw [hbLen, hcLen]; decide)
    rw [← hcat, hbLen] at heq; exact heq
  obtain ⟨as, hasLen, _, _, hasAt⟩ := bytes32_4words_of_At (p := p0) h0
  obtain ⟨bs, hbsLen, _, _, hbsAt⟩ := bytes32_4words_of_At (p := p1) hbLen
  obtain ⟨cs, hcsLen, _, _, hcsAt⟩ := bytes32_4words_of_At (p := p1 + 32#64) hcLen
  obtain ⟨out0, houtLen, _, _, houtAt⟩ := bytes32_4words_of_At (p := pout) hOut
  rw [hsplitIn1, hasAt, hbsAt, hcsAt, houtAt] at hm
  refine ⟨fun _ _ tr => tr = tr₀ ++ bytes3CheckLeak "ed25519_scalar_muladd" 32 64 32
      (BitVec.ofNat 64 in0Bs.length) (BitVec.ofNat 64 in1Bs.length)
      (BitVec.ofNat 64 out0Bs.length) (edScalarMuladdBodyLeak pout p0 p1 (p1 + 32#64)),
    fun _ _ _ _ _ => False, ?_, fun ⟨⟩ _ _ htr => htr, fun _ _ _ _ _ hx => nomatch hx⟩
  exact ⟨out0, as, bs, cs, array64 p0 as ⋆ array64 p1 bs ⋆ array64 (p1 + 32#64) cs ⋆ R,
    array64 p1 bs ⋆ array64 (p1 + 32#64) cs ⋆ array64 pout out0 ⋆ R,
    array64 p0 as ⋆ array64 (p1 + 32#64) cs ⋆ array64 pout out0 ⋆ R,
    array64 p0 as ⋆ array64 p1 bs ⋆ array64 pout out0 ⋆ R,
    houtLen, hasLen, hbsLen, hcsLen,
    sep_ac (by ac_rfl) hm, sep_ac (by ac_rfl) hm, sep_ac (by ac_rfl) hm, sep_ac (by ac_rfl) hm,
    fun _ _ _ _ => by simp [bytes3CheckLeak, h0, h1, hOut, List.append_assoc]⟩

private theorem edBytes2_ct_ok {f : Func [i64, i64, i64, i64, i64, i64] [i64]}
    (hwf : f.Wf) (callee : Sym) (req0 reqOut : Nat)
    (bodyLeak : BitVec 64 → BitVec 64 → LeakTrace)
    (hct : ∀ {in0Bs out0Bs : List UInt8},
      in0Bs.length = req0 → out0Bs.length = reqOut →
      ∀ {R : Mem 64 → Prop} {p0 p1 pout : BitVec 64} {m : Mem 64},
        (Eq (in0Bs.At p0) ⋆ Eq (out0Bs.At pout) ⋆ R) m →
        ∀ (l1 : BitVec 64) (tr₀ : LeakTrace),
          f.wpGen ObsSem.ct ed25519CtEnv
            (p0, BitVec.ofNat 64 in0Bs.length, p1, l1, pout, BitVec.ofNat 64 out0Bs.length, ())
            m tr₀
            (fun _ _ tr => tr = tr₀ ++ bytes2CheckLeak callee req0 reqOut
              (BitVec.ofNat 64 in0Bs.length) (BitVec.ofNat 64 out0Bs.length)
              (bodyLeak pout p0))
            (fun _ _ _ _ _ => False)) :
    ∀ args m tr Q X, edBytes2CtSpec callee req0 reqOut bodyLeak args m tr Q X →
      f.wpGen ObsSem.ct ed25519CtEnv args m tr Q X := by
  rintro ⟨p0, l0, p1, l1, pout, lOut, ⟨⟩⟩ m tr Q X
    ⟨in0Bs, out0Bs, R, h0, hOut, rfl, rfl, hm, hQ⟩
  have hwp := hct h0 hOut (p1 := p1) hm l1 tr
  rw [h0, hOut] at hwp
  exact Func.wpGen_conseq ObsSem.ct_mono (fun _ _ _ _ _ _ _ _ h => h) hwf
    (fun ⟨rc, ⟨⟩⟩ m' _ htr => htr ▸ hQ rc m') (fun _ _ _ _ _ hx => nomatch hx) hwp

private theorem edBytes3_ct_ok {f : Func [i64, i64, i64, i64, i64, i64] [i64]}
    (hwf : f.Wf) (callee : Sym) (req0 req1 reqOut : Nat)
    (bodyLeak : BitVec 64 → BitVec 64 → BitVec 64 → LeakTrace)
    (hct : ∀ {in0Bs in1Bs out0Bs : List UInt8},
      in0Bs.length = req0 → in1Bs.length = req1 → out0Bs.length = reqOut →
      ∀ {R : Mem 64 → Prop} {p0 p1 pout : BitVec 64} {m : Mem 64},
        (Eq (in0Bs.At p0) ⋆ Eq (in1Bs.At p1) ⋆ Eq (out0Bs.At pout) ⋆ R) m →
        ∀ (tr₀ : LeakTrace),
          f.wpGen ObsSem.ct ed25519CtEnv
            (p0, BitVec.ofNat 64 in0Bs.length, p1, BitVec.ofNat 64 in1Bs.length,
              pout, BitVec.ofNat 64 out0Bs.length, ()) m tr₀
            (fun _ _ tr => tr = tr₀ ++ bytes3CheckLeak callee req0 req1 reqOut
              (BitVec.ofNat 64 in0Bs.length) (BitVec.ofNat 64 in1Bs.length)
              (BitVec.ofNat 64 out0Bs.length) (bodyLeak pout p0 p1))
            (fun _ _ _ _ _ => False)) :
    ∀ args m tr Q X, edBytes3CtSpec callee req0 req1 reqOut bodyLeak args m tr Q X →
      f.wpGen ObsSem.ct ed25519CtEnv args m tr Q X := by
  rintro ⟨p0, l0, p1, l1, pout, lOut, ⟨⟩⟩ m tr Q X
    ⟨in0Bs, in1Bs, out0Bs, R, h0, h1, hOut, rfl, rfl, rfl, hm, hQ⟩
  have hwp := hct h0 h1 hOut hm tr
  rw [h0, h1, hOut] at hwp
  exact Func.wpGen_conseq ObsSem.ct_mono (fun _ _ _ _ _ _ _ _ h => h) hwf
    (fun ⟨rc, ⟨⟩⟩ m' _ htr => htr ▸ hQ rc m') (fun _ _ _ _ _ hx => nomatch hx) hwp

private theorem ed25519Mod_sigs_eq :
    ed25519Mod.sigs =
      [ ("fe_reduce5", [i64, i64, i64, i64, i64], [i64, i64, i64, i64])
      , ("fe_sqr", [i64, i64, i64, i64], [i64, i64, i64, i64])
      , ("fe_sqr_n", [i64, i64, i64, i64, i64], [i64, i64, i64, i64])
      , ("fe_mul_pt", [i64, i64, i64, i64, i64], [i64, i64, i64, i64])
      , ("fe_add_pt", [i64, i64, i64, i64, i64], [i64, i64, i64, i64])
      , ("fe_sub_pt", [i64, i64, i64, i64, i64], [i64, i64, i64, i64])
      , ("fe_inv", [i64, i64, i64, i64, i64], [i64, i64, i64, i64])
      , ("fe_pow252m3", [i64, i64, i64, i64, i64], [i64, i64, i64, i64])
      , ("ed25519_point_add", [i64, i64, i64], [])
      , ("ed25519_point_double", [i64, i64], [])
      , ("ed25519_encode_point", [i64, i64], [])
      , ("ed25519_point_decode", [i64, i64], [i64])
      , ("ed25519_scalarmult", [i64, i64, i64], [])
      , ("ed25519_scalarmult_base_raw", [i64, i64, i64, i64, i64], [])
      , ("ed25519_scalarmult_base", [i64, i64], [])
      , ("ed25519_derive_pubkey", [i64, i64], [])
      , ("ed25519_scalar_reduce", [i64, i64], [])
      , ("ed25519_scalar_muladd", [i64, i64, i64, i64], [])
      , ("ed25519_scalarmult_base_bytes", [i64, i64, i64, i64, i64, i64], [i64])
      , ("ed25519_derive_pubkey_bytes", [i64, i64, i64, i64, i64, i64], [i64])
      , ("ed25519_point_double_bytes", [i64, i64, i64, i64, i64, i64], [i64])
      , ("ed25519_encode_point_bytes", [i64, i64, i64, i64, i64, i64], [i64])
      , ("ed25519_scalar_reduce_bytes", [i64, i64, i64, i64, i64, i64], [i64])
      , ("ed25519_point_add_bytes", [i64, i64, i64, i64, i64, i64], [i64])
      , ("ed25519_scalarmult_bytes", [i64, i64, i64, i64, i64, i64], [i64])
      , ("ed25519_point_decode_bytes", [i64, i64, i64, i64, i64, i64], [i64])
      , ("ed25519_scalar_muladd_bytes", [i64, i64, i64, i64, i64, i64], [i64])
      ] := rfl

/-- Every specification in `ed25519CtEnv` belongs to one of the 27 declared functions of
`ed25519Mod` (`0` unproved external or dead `X25519`-only environment assumptions). -/
theorem ed25519CtEnv_only_mod_sigs :
    ∀ f as rs xs m tr Q X, ed25519CtEnv.call f as rs xs m tr Q X →
      (f, as, rs) ∈ ed25519Mod.sigs := by
  intro f as rs xs m tr Q X hc
  rw [ed25519Mod_sigs_eq]
  unfold ed25519CtEnv at hc; dsimp only at hc
  split at hc <;> first
    | exact False.elim hc
    | (split at hc <;> first
        | exact False.elim hc
        | simp only [i64, List.mem_cons, true_or, or_true])

/-- Closed 27-function `ModuleOkG ObsSem.ct ed25519CtEnv ed25519Mod` certificate:
discharges every function in `ed25519Mod` (`fe_reduce5` through `ed25519_scalar_muladd_bytes`) in
strict topological call order with zero unclosed `ed25519CtEnv` hypotheses (`<= std3`). -/
theorem ed25519Mod_ct_ok : ModuleOkG ObsSem.ct ed25519CtEnv ed25519Mod := by
  refine moduleOkG_of_checkAcyclic (by decide) ?_ ?_
  · intro fn hmem
    simp only [ed25519Mod, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact X25519.feReduce5_wf
    · exact X25519.feSqr_wf
    · exact X25519.feSqrN_wf
    · exact X25519.feMulPt_wf
    · exact X25519.feAddPt_wf
    · exact X25519.feSubPt_wf
    · exact X25519.feInv_wf
    · exact fePow252m3_wf
    · exact ed25519PointAdd_wf
    · exact ed25519PointDouble_wf
    · exact ed25519EncodePoint_wf
    · exact ed25519PointDecode_wf
    · exact ed25519Scalarmult_wf
    · exact ed25519ScalarmultBaseRaw_wf
    · exact ed25519ScalarmultBase_wf
    · exact ed25519DerivePubkey_wf
    · exact ed25519ScalarReduce_wf
    · exact ed25519ScalarMuladd_wf
    · exact ed25519ScalarmultBaseBytes_wf
    · exact ed25519DerivePubkeyBytes_wf
    · exact ed25519PointDoubleBytes_wf
    · exact ed25519EncodePointBytes_wf
    · exact ed25519ScalarReduceBytes_wf
    · exact ed25519PointAddBytes_wf
    · exact ed25519ScalarmultBytes_wf
    · exact ed25519PointDecodeBytes_wf
    · exact ed25519ScalarMuladdBytes_wf
  · intro fn hmem
    simp only [ed25519Mod, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact feReduce5_ed_ct
    · exact feSqr_ed_ct
    · exact feSqrN_ed_ct
    · exact feMulPt_ed_ct
    · exact feAddPt_ed_ct
    · exact feSubPt_ed_ct
    · exact feInv_ed_ct
    · exact fePow252m3_ct
    · exact ed25519PointAdd_ct
    · exact ed25519PointDouble_ct
    · exact ed25519EncodePoint_ct
    · exact ed25519PointDecode_ct
    · exact ed25519Scalarmult_ct
    · exact ed25519ScalarmultBaseRaw_ct
    · exact ed25519ScalarmultBase_ct
    · exact ed25519DerivePubkey_ct
    · exact ed25519ScalarReduce_ct
    · exact ed25519ScalarMuladd_ct
    · exact edBytes2_ct_ok ed25519ScalarmultBaseBytes_wf "ed25519_scalarmult_base" 32 32
        edScalarmultBaseBodyLeak ed25519ScalarmultBaseBytes_ct
    · exact edBytes2_ct_ok ed25519DerivePubkeyBytes_wf "ed25519_derive_pubkey" 32 32
        edScalarmultBaseBodyLeak ed25519DerivePubkeyBytes_ct
    · exact edBytes2_ct_ok ed25519PointDoubleBytes_wf "ed25519_point_double" 128 128
        edPointDoubleBodyLeak ed25519PointDoubleBytes_ct
    · exact edBytes2_ct_ok ed25519EncodePointBytes_wf "ed25519_encode_point" 128 32
        edEncodePointBodyLeak ed25519EncodePointBytes_ct
    · exact edBytes2_ct_ok ed25519ScalarReduceBytes_wf "ed25519_scalar_reduce" 64 32
        edScalarReduceBodyLeak ed25519ScalarReduceBytes_ct
    · exact edBytes3_ct_ok ed25519PointAddBytes_wf "ed25519_point_add" 128 128 128
        edPointAddBodyLeak ed25519PointAddBytes_ct
    · exact edBytes3_ct_ok ed25519ScalarmultBytes_wf "ed25519_scalarmult" 32 128 128
        edScalarmultBodyLeak ed25519ScalarmultBytes_ct
    · exact edBytes2_ct_ok ed25519PointDecodeBytes_wf "ed25519_point_decode" 32 128
        edPointDecodeBodyLeak ed25519PointDecodeBytes_ct
    · exact edBytes3_ct_ok ed25519ScalarMuladdBytes_wf "ed25519_scalar_muladd" 32 64 32
        (fun pout p0 p1 => edScalarMuladdBodyLeak pout p0 p1 (p1 + 32#64))
        ed25519ScalarMuladdBytes_ct

#assert_std3 ed25519Mod_doitSafe
#assert_std3 ed25519CtEnv_only_mod_sigs
#assert_std3 ed25519Mod_ct_ok
#assert_std3 feReduce5_ed_ct
#assert_std3 feSqr_ed_ct
#assert_std3 feSqrN_ed_ct
#assert_std3 feMulPt_ed_ct
#assert_std3 feAddPt_ed_ct
#assert_std3 feSubPt_ed_ct
#assert_std3 feInv_ed_ct
#assert_std3 fePow252m3_ct
#assert_std3 ed25519PointAdd_ct
#assert_std3 ed25519PointDouble_ct
#assert_std3 ed25519EncodePoint_ct
#assert_std3 ed25519PointDecode_ct
#assert_std3 ed25519Scalarmult_ct
#assert_std3 ed25519ScalarmultBaseRaw_ct
#assert_std3 ed25519ScalarmultBase_ct
#assert_std3 ed25519DerivePubkey_ct
#assert_std3 ed25519ScalarReduce_ct
#assert_std3 ed25519ScalarMuladd_ct
#assert_std3 ed25519Scalarmult_isCT
#assert_std3 ed25519Scalarmult_ct_noninterference
#assert_std3 ed25519Scalarmult_wp_and_ct
#assert_std3 ed25519ScalarmultBase_isCT
#assert_std3 ed25519DerivePubkey_isCT
#assert_std3 ed25519ScalarmultBase_ct_noninterference
#assert_std3 ed25519DerivePubkey_ct_noninterference
#assert_std3 ed25519ScalarmultBaseBytes_ct
#assert_std3 ed25519DerivePubkeyBytes_ct
#assert_std3 ed25519ScalarReduceBytes_ct
#assert_std3 ed25519PointDoubleBytes_ct
#assert_std3 ed25519EncodePointBytes_ct
#assert_std3 ed25519PointAddBytes_ct
#assert_std3 ed25519ScalarmultBytes_ct
#assert_std3 ed25519PointDecodeBytes_ct
#assert_std3 ed25519ScalarMuladdBytes_ct

end

end Sec6

end LeanQbe.T.Examples.Crypto.Ed25519
