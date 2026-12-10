/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Crypto.Ed25519.Proofs
public import LeanQbe.T.Examples.FiatCrypto.Kit.LimbMem
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.LimbGrind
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
open LeanQbe.T.Examples.FiatCrypto.Kit (store4K_ct)
open LeanQbe.T.Examples.Crypto.X25519 (callFeBinPtK callFeAddK callFeSubK callFeMulK
  clampScalar4K extractBit4K feReduce5Prog feSqrProg feSqrNProg feMulPtProg
  feAddPtProg feSubPtProg feInvProg)

@[expose] public section

/-- Generalized `ModuleOk` over an arbitrary observable semantics `S : ObsSem W` and
specification environment `Γ : WpEnvG W`. -/
structure ModuleOkG {W : Type} (S : ObsSem W) (Γ : WpEnvG W) (M : Module) : Prop where
  nodup : M.namesNodup
  fnsOk : ∀ pre fn post, M.fns = pre ++ fn :: post →
    fn.Wf ∧ fn.callsOk (pre.map Fn.sig ++ M.externs.map Extern.sig) M.exits ∧
      ∀ xs m w Q X, Γ.call fn.name fn.as fn.rs xs m w Q X →
        Func.wpGen S Γ fn.body xs m w Q X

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

abbrev load4Leak := FiatCrypto.Kit.load4Leak
abbrev store4Leak := FiatCrypto.Kit.store4Leak

def feSqrBodyLeak : LeakTrace := [.call "fe_reduce5"]
def feSqrCallLeak : LeakTrace := .call "fe_sqr" :: feSqrBodyLeak

def feSqrNBodyLeak : Nat → LeakTrace
  | 0 => []
  | 1 => feSqrCallLeak ++ [.branch false]
  | k + 2 => feSqrCallLeak ++ [.branch true] ++ feSqrNBodyLeak (k + 1)

def feSqrNCallLeak (n : Nat) : LeakTrace := .call "fe_sqr_n" :: feSqrNBodyLeak n
def feMulPtBodyLeak (pa : BitVec 64) : LeakTrace := load4Leak pa ++ [.call "fe_reduce5"]

def feBinCallLeak (callee : Sym) (tmp : BitVec 64) (bodyLeak : BitVec 64 → LeakTrace) :
    LeakTrace :=
  store4Leak tmp ++ [.call callee] ++ bodyLeak tmp

def callFeMulLeak (tmp : BitVec 64) : LeakTrace := feBinCallLeak "fe_mul_pt" tmp feMulPtBodyLeak
def callFeAddLeak (tmp : BitVec 64) : LeakTrace := feBinCallLeak "fe_add_pt" tmp load4Leak
def callFeSubLeak (tmp : BitVec 64) : LeakTrace := feBinCallLeak "fe_sub_pt" tmp load4Leak

def feInvBodyLeak (tmp : BitVec 64) : LeakTrace :=
  feSqrCallLeak ++ feSqrNCallLeak 2 ++ callFeMulLeak tmp ++ callFeMulLeak tmp ++
  feSqrCallLeak ++ callFeMulLeak tmp ++ feSqrNCallLeak 5 ++ callFeMulLeak tmp ++
  feSqrNCallLeak 10 ++ callFeMulLeak tmp ++ feSqrNCallLeak 20 ++ callFeMulLeak tmp ++
  feSqrNCallLeak 10 ++ callFeMulLeak tmp ++ feSqrNCallLeak 50 ++ callFeMulLeak tmp ++
  feSqrNCallLeak 100 ++ callFeMulLeak tmp ++ feSqrNCallLeak 50 ++ callFeMulLeak tmp ++
  feSqrNCallLeak 5 ++ callFeMulLeak tmp

def feInvCallLeak (tmp : BitVec 64) : LeakTrace := .call "fe_inv" :: feInvBodyLeak tmp

def fePure4CtSpec (leak : LeakTrace) : SpecG LeakTrace [i64, i64, i64, i64] [i64, i64, i64, i64] :=
  fun _ m tr Q _ => ∀ r0 r1 r2 r3, Q (r0, r1, r2, r3, ()) m (tr ++ leak)

def fePure5CtSpec (leak : LeakTrace) :
    SpecG LeakTrace [i64, i64, i64, i64, i64] [i64, i64, i64, i64] :=
  fun _ m tr Q _ => ∀ r0 r1 r2 r3, Q (r0, r1, r2, r3, ()) m (tr ++ leak)

def feSqrNCtSpec : SpecG LeakTrace [i64, i64, i64, i64, i64] [i64, i64, i64, i64] :=
  fun args m tr Q _ =>
    let n := args.2.2.2.2.1
    1 ≤ n.toNat ∧ ∀ r0 r1 r2 r3, Q (r0, r1, r2, r3, ()) m (tr ++ feSqrNBodyLeak n.toNat)

def feReadPtCtSpec (leak : BitVec 64 → LeakTrace) :
    SpecG LeakTrace [i64, i64, i64, i64, i64] [i64, i64, i64, i64] :=
  fun args m tr Q _ =>
    let pa := args.1
    ∃ (as : List (BitVec 64)) (R : Mem 64 → Prop),
      as.length = 4 ∧ (array64 pa as ⋆ R) m ∧
      ∀ r0 r1 r2 r3, Q (r0, r1, r2, r3, ()) m (tr ++ leak pa)

def feInvCtSpec : SpecG LeakTrace [i64, i64, i64, i64, i64] [i64, i64, i64, i64] :=
  fun args m tr Q _ =>
    let tmp := args.1
    ∃ (tmp0 : List (BitVec 64)) (R : Mem 64 → Prop),
      tmp0.length = 4 ∧ (array64 tmp tmp0 ⋆ R) m ∧
      ∀ (r0 r1 r2 r3 : BitVec 64) (tmp1 : List (BitVec 64)) m',
        tmp1.length = 4 → (array64 tmp tmp1 ⋆ R) m' →
        Q (r0, r1, r2, r3, ()) m' (tr ++ feInvBodyLeak tmp)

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
  fun args m tr Q _ =>
    let tmp := args.1
    ∃ (tmp0 : List (BitVec 64)) (R : Mem 64 → Prop),
      tmp0.length = 4 ∧ (array64 tmp tmp0 ⋆ R) m ∧
      ∀ (r0 r1 r2 r3 : BitVec 64) (tmp1 : List (BitVec 64)) m',
        tmp1.length = 4 → (array64 tmp tmp1 ⋆ R) m' →
        Q (r0, r1, r2, r3, ()) m' (tr ++ fePow252m3BodyLeak tmp)

def edPointAddCtSpec : SpecG LeakTrace [i64, i64, i64] [] :=
  fun args m tr Q _ =>
    let out := args.1; let p1 := args.2.1; let p2 := args.2.2.1
    ∃ (out0 p1ws p2ws : List (BitVec 64)) (R R1 R2 : Mem 64 → Prop),
      out0.length = 16 ∧ p1ws.length = 16 ∧ p2ws.length = 16 ∧
      (array64 out out0 ⋆ R) m ∧ (array64 p1 p1ws ⋆ R1) m ∧ (array64 p2 p2ws ⋆ R2) m ∧
      ∀ (out1 : List (BitVec 64)) m', out1.length = 16 → (array64 out out1 ⋆ R) m' →
        Q () m' (tr ++ edPointAddBodyLeak out p1 p2)

def edPointDoubleCtSpec : SpecG LeakTrace [i64, i64] [] :=
  fun args m tr Q _ =>
    let out := args.1; let p1 := args.2.1
    ∃ (out0 p1ws : List (BitVec 64)) (R R1 : Mem 64 → Prop),
      out0.length = 16 ∧ p1ws.length = 16 ∧
      (array64 out out0 ⋆ R) m ∧ (array64 p1 p1ws ⋆ R1) m ∧
      ∀ (out1 : List (BitVec 64)) m', out1.length = 16 → (array64 out out1 ⋆ R) m' →
        Q () m' (tr ++ edPointDoubleBodyLeak out p1)

def edEncodePointCtSpec : SpecG LeakTrace [i64, i64] [] :=
  fun args m tr Q _ =>
    let out32 := args.1; let p1 := args.2.1
    ∃ (out0 p1ws : List (BitVec 64)) (R R1 : Mem 64 → Prop),
      out0.length = 4 ∧ p1ws.length = 16 ∧
      (array64 out32 out0 ⋆ R) m ∧ (array64 p1 p1ws ⋆ R1) m ∧
      ∀ (out1 : List (BitVec 64)) m', out1.length = 4 → (array64 out32 out1 ⋆ R) m' →
        Q () m' (tr ++ edEncodePointBodyLeak out32 p1)

def edPointDecodeCtSpec : SpecG LeakTrace [i64, i64] [i64] :=
  fun args m tr Q _ =>
    let out128 := args.1; let pin := args.2.1
    ∃ (out0 inWs : List (BitVec 64)) (R R1 : Mem 64 → Prop),
      out0.length = 16 ∧ inWs.length = 4 ∧
      (array64 out128 out0 ⋆ R) m ∧ (array64 pin inWs ⋆ R1) m ∧
      ∀ rc (out1 : List (BitVec 64)) m', out1.length = 16 → (array64 out128 out1 ⋆ R) m' →
        Q (rc, ()) m' (tr ++ edPointDecodeBodyLeak out128 pin)

def edScalarmultBaseRawCtSpec : SpecG LeakTrace [i64, i64, i64, i64, i64] [] :=
  fun args m tr Q _ =>
    let out32 := args.1
    ∃ (out0 : List (BitVec 64)) (R : Mem 64 → Prop),
      out0.length = 4 ∧ (array64 out32 out0 ⋆ R) m ∧
      ∀ (out1 : List (BitVec 64)) m', out1.length = 4 → (array64 out32 out1 ⋆ R) m' →
        Q () m' (tr ++ edScalarmultBaseRawBodyLeak out32)

def edScalarmultCtSpec : SpecG LeakTrace [i64, i64, i64] [] :=
  fun args m tr Q _ =>
    let out128 := args.1; let pscalar := args.2.1; let pt := args.2.2.1
    ∃ (out0 ks pt0 : List (BitVec 64)) (R Rps : Mem 64 → Prop),
      out0.length = 16 ∧ ks.length = 4 ∧ pt0.length = 16 ∧
      (array64 out128 out0 ⋆ array64 pt pt0 ⋆ R) m ∧ (array64 pscalar ks ⋆ Rps) m ∧
      ∀ (out1 : List (BitVec 64)) m',
        out1.length = 16 → (array64 out128 out1 ⋆ array64 pt pt0 ⋆ R) m' →
        Q () m' (tr ++ edScalarmultBodyLeak out128 pscalar pt)

def edScalarmultBaseCtSpec : SpecG LeakTrace [i64, i64] [] :=
  fun args m tr Q _ =>
    let out32 := args.1; let pscalar := args.2.1
    ∃ (out0 ks : List (BitVec 64)) (R Rps : Mem 64 → Prop),
      out0.length = 4 ∧ ks.length = 4 ∧
      (array64 out32 out0 ⋆ R) m ∧ (array64 pscalar ks ⋆ Rps) m ∧
      ∀ (out1 : List (BitVec 64)) m', out1.length = 4 → (array64 out32 out1 ⋆ R) m' →
        Q () m' (tr ++ edScalarmultBaseBodyLeak out32 pscalar)

def edScalarReduceCtSpec : SpecG LeakTrace [i64, i64] [] :=
  fun args m tr Q _ =>
    let out32 := args.1; let pin := args.2.1
    ∃ (out0 ins : List (BitVec 64)) (R R1 : Mem 64 → Prop),
      out0.length = 4 ∧ ins.length = 8 ∧
      (array64 out32 out0 ⋆ R) m ∧ (array64 pin ins ⋆ R1) m ∧
      ∀ (out1 : List (BitVec 64)) m', out1.length = 4 → (array64 out32 out1 ⋆ R) m' →
        Q () m' (tr ++ edScalarReduceBodyLeak out32 pin)

def edScalarMuladdCtSpec : SpecG LeakTrace [i64, i64, i64, i64] [] :=
  fun args m tr Q _ =>
    let out32 := args.1; let pa := args.2.1; let pb := args.2.2.1; let pc := args.2.2.2.1
    ∃ (out0 as bs cs : List (BitVec 64)) (R Ra Rb Rc : Mem 64 → Prop),
      out0.length = 4 ∧ as.length = 4 ∧ bs.length = 4 ∧ cs.length = 4 ∧
      (array64 out32 out0 ⋆ R) m ∧ (array64 pa as ⋆ Ra) m ∧
      (array64 pb bs ⋆ Rb) m ∧ (array64 pc cs ⋆ Rc) m ∧
      ∀ (out1 : List (BitVec 64)) m', out1.length = 4 → (array64 out32 out1 ⋆ R) m' →
        Q () m' (tr ++ edScalarMuladdBodyLeak out32 pa pb pc)

def edBytes2CtSpec (callee : Sym) (req0 reqOut : Nat)
    (bodyLeak : BitVec 64 → BitVec 64 → LeakTrace) :
    SpecG LeakTrace [i64, i64, i64, i64, i64, i64] [i64] :=
  fun args m tr Q _ =>
    let p0 := args.1; let l0 := args.2.1
    let pout := args.2.2.2.2.1; let lOut := args.2.2.2.2.2.1
    ∃ (in0Bs out0Bs : List UInt8) (R : Mem 64 → Prop),
      in0Bs.length = req0 ∧ out0Bs.length = reqOut ∧
      l0 = BitVec.ofNat 64 req0 ∧ lOut = BitVec.ofNat 64 reqOut ∧
      (Eq (in0Bs.At p0) ⋆ Eq (out0Bs.At pout) ⋆ R) m ∧
      ∀ rc m', Q (rc, ()) m'
        (tr ++ bytes2CheckLeak callee req0 reqOut l0 lOut (bodyLeak pout p0))

def edBytes3CtSpec (callee : Sym) (req0 req1 reqOut : Nat)
    (bodyLeak : BitVec 64 → BitVec 64 → BitVec 64 → LeakTrace) :
    SpecG LeakTrace [i64, i64, i64, i64, i64, i64] [i64] :=
  fun args m tr Q _ =>
    let p0 := args.1; let l0 := args.2.1
    let p1 := args.2.2.1; let l1 := args.2.2.2.1
    let pout := args.2.2.2.2.1; let lOut := args.2.2.2.2.2.1
    ∃ (in0Bs in1Bs out0Bs : List UInt8) (R : Mem 64 → Prop),
      in0Bs.length = req0 ∧ in1Bs.length = req1 ∧ out0Bs.length = reqOut ∧
      l0 = BitVec.ofNat 64 req0 ∧ l1 = BitVec.ofNat 64 req1 ∧
      lOut = BitVec.ofNat 64 reqOut ∧
      (Eq (in0Bs.At p0) ⋆ Eq (in1Bs.At p1) ⋆ Eq (out0Bs.At pout) ⋆ R) m ∧
      ∀ rc m', Q (rc, ()) m'
        (tr ++ bytes3CheckLeak callee req0 req1 reqOut l0 l1 lOut (bodyLeak pout p0 p1))

end

/-- Declarative list-backed `WpEnvG LeakTrace` lookup replacing nested string `if`/`dite` chains. -/
private noncomputable def ctEnvOfEntries
    (entries : List (Σ as rs, Sym × SpecG LeakTrace as rs)) : WpEnvG LeakTrace where
  call f as rs :=
    entries.foldr (fun e rest =>
      if f = e.2.2.1 then
        if has : e.1 = as then
          if hrs : e.2.1 = rs then has ▸ hrs ▸ e.2.2.2 else rest
        else rest
      else rest) (fun _ _ _ _ _ => False)

/-- Declarative 27-entry DOIT contract table for `ed25519Mod` (in module declaration order). -/
private noncomputable def ed25519CtEntries : List (Σ as rs, Sym × SpecG LeakTrace as rs) :=
  [ ⟨[i64, i64, i64, i64, i64], [i64, i64, i64, i64], "fe_reduce5", fePure5CtSpec []⟩
  , ⟨[i64, i64, i64, i64], [i64, i64, i64, i64], "fe_sqr", fePure4CtSpec feSqrBodyLeak⟩
  , ⟨[i64, i64, i64, i64, i64], [i64, i64, i64, i64], "fe_sqr_n", feSqrNCtSpec⟩
  , ⟨[i64, i64, i64, i64, i64], [i64, i64, i64, i64], "fe_mul_pt", feReadPtCtSpec feMulPtBodyLeak⟩
  , ⟨[i64, i64, i64, i64, i64], [i64, i64, i64, i64], "fe_add_pt", feReadPtCtSpec load4Leak⟩
  , ⟨[i64, i64, i64, i64, i64], [i64, i64, i64, i64], "fe_sub_pt", feReadPtCtSpec load4Leak⟩
  , ⟨[i64, i64, i64, i64, i64], [i64, i64, i64, i64], "fe_inv", feInvCtSpec⟩
  , ⟨[i64, i64, i64, i64, i64], [i64, i64, i64, i64], "fe_pow252m3", fePow252m3CtSpec⟩
  , ⟨[i64, i64, i64], [], "ed25519_point_add", edPointAddCtSpec⟩
  , ⟨[i64, i64], [], "ed25519_point_double", edPointDoubleCtSpec⟩
  , ⟨[i64, i64], [], "ed25519_encode_point", edEncodePointCtSpec⟩
  , ⟨[i64, i64], [i64], "ed25519_point_decode", edPointDecodeCtSpec⟩
  , ⟨[i64, i64, i64], [], "ed25519_scalarmult", edScalarmultCtSpec⟩
  , ⟨[i64, i64, i64, i64, i64], [], "ed25519_scalarmult_base_raw", edScalarmultBaseRawCtSpec⟩
  , ⟨[i64, i64], [], "ed25519_scalarmult_base", edScalarmultBaseCtSpec⟩
  , ⟨[i64, i64], [], "ed25519_derive_pubkey", edScalarmultBaseCtSpec⟩
  , ⟨[i64, i64], [], "ed25519_scalar_reduce", edScalarReduceCtSpec⟩
  , ⟨[i64, i64, i64, i64], [], "ed25519_scalar_muladd", edScalarMuladdCtSpec⟩
  , ⟨[i64, i64, i64, i64, i64, i64], [i64], "ed25519_scalarmult_base_bytes",
      edBytes2CtSpec "ed25519_scalarmult_base" 32 32 edScalarmultBaseBodyLeak⟩
  , ⟨[i64, i64, i64, i64, i64, i64], [i64], "ed25519_derive_pubkey_bytes",
      edBytes2CtSpec "ed25519_derive_pubkey" 32 32 edScalarmultBaseBodyLeak⟩
  , ⟨[i64, i64, i64, i64, i64, i64], [i64], "ed25519_point_double_bytes",
      edBytes2CtSpec "ed25519_point_double" 128 128 edPointDoubleBodyLeak⟩
  , ⟨[i64, i64, i64, i64, i64, i64], [i64], "ed25519_encode_point_bytes",
      edBytes2CtSpec "ed25519_encode_point" 128 32 edEncodePointBodyLeak⟩
  , ⟨[i64, i64, i64, i64, i64, i64], [i64], "ed25519_scalar_reduce_bytes",
      edBytes2CtSpec "ed25519_scalar_reduce" 64 32 edScalarReduceBodyLeak⟩
  , ⟨[i64, i64, i64, i64, i64, i64], [i64], "ed25519_point_add_bytes",
      edBytes3CtSpec "ed25519_point_add" 128 128 128 edPointAddBodyLeak⟩
  , ⟨[i64, i64, i64, i64, i64, i64], [i64], "ed25519_scalarmult_bytes",
      edBytes3CtSpec "ed25519_scalarmult" 32 128 128 edScalarmultBodyLeak⟩
  , ⟨[i64, i64, i64, i64, i64, i64], [i64], "ed25519_point_decode_bytes",
      edBytes2CtSpec "ed25519_point_decode" 32 128 edPointDecodeBodyLeak⟩
  , ⟨[i64, i64, i64, i64, i64, i64], [i64], "ed25519_scalar_muladd_bytes",
      edBytes3CtSpec "ed25519_scalar_muladd" 32 64 32
        (fun pout p0 p1 => edScalarMuladdBodyLeak pout p0 p1 (p1 + 32#64))⟩ ]

/-- Closed 27-function DOIT constant-time contract environment `WpEnvG LeakTrace` for
`ed25519Mod` (`0` external or dead `X25519`-only entries). -/
public noncomputable def ed25519CtEnv : WpEnvG LeakTrace :=
  ctEnvOfEntries ed25519CtEntries

/-- Static DOIT audit: all 27 functions in `ed25519Mod` contain zero variable-latency
divisions/modulos or floating-point instructions. -/
public theorem ed25519Mod_doitSafe : ed25519Mod.fns.all fnIsDoitSafe = true := by
  t_kernel_rfl

private theorem moduleOkG_of_moduleOk {W : Type} {S : ObsSem W} {Γ₀ : Env} {Γ : WpEnvG W}
    {M : Module} (hM : ModuleOk Γ₀ M)
    (hwp : ∀ fn ∈ M.fns, ∀ xs m w Q X,
      Γ.call fn.name fn.as fn.rs xs m w Q X → Func.wpGen S Γ fn.body xs m w Q X) :
    ModuleOkG S Γ M where
  nodup := hM.nodup
  fnsOk pre fn post hsplit :=
    have hok := hM.fnsOk pre fn post hsplit
    ⟨hok.1, hok.2.1, hwp fn (hsplit ▸ List.mem_append_right _ (List.Mem.head _))⟩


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
  simp only [wpGen]; intro Js hc; rcases Js with ⟨J, ⟨⟩⟩
  cases hcons : bodies (J, ()) with
  | cons b bs =>
    have hc' : ∀ xs m tr, wpGen ObsSem.ct Γ Q X (b xs) m tr → J xs m tr := by
      rw [hcons] at hc; exact hc.1
    apply hentry J; intro n
    induction n using Nat.strongRecOn with
    | _ n ih =>
      intro xs m' tr' hinv; refine hc' xs m' tr' ?_
      simpa [hcons] using hbody J n xs m' tr' (fun n' ys m'' tr'' h => ih n' h ys m'' tr'') hinv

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

private theorem wpGen_ct_eq {Γ rs Q X m tr} (a b : Arg Val i64)
    (k : (Bool × Unit) → Expr Val (ContG LeakTrace) rs)
    (hk : wpGen ObsSem.ct Γ Q X (k (decide (a.val = b.val), ())) m tr) :
    wpGen ObsSem.ct Γ Q X (.let_ ⟨OpCode.eq i64, (a, b, ())⟩ k) m tr := by
  refine ⟨rfl, ?_⟩
  have hev : CmpOp.evalBits CmpOp.eq a.val b.val = decide (a.val = b.val) := by
    by_cases h : a.val = b.val <;> simp [CmpOp.evalBits, h]
  change wpGen ObsSem.ct Γ Q X (k (CmpOp.evalBits CmpOp.eq a.val b.val, ())) m tr
  rwa [hev]

private theorem wpGen_ct_ne {Γ rs Q X m tr} (a b : Arg Val i64)
    (k : (Bool × Unit) → Expr Val (ContG LeakTrace) rs)
    (hk : wpGen ObsSem.ct Γ Q X (k (decide (a.val ≠ b.val), ())) m tr) :
    wpGen ObsSem.ct Γ Q X (.let_ ⟨OpCode.ne i64, (a, b, ())⟩ k) m tr := by
  refine ⟨rfl, ?_⟩
  have hev : CmpOp.evalBits CmpOp.ne a.val b.val = decide (a.val ≠ b.val) := by
    by_cases h : a.val = b.val <;> simp [CmpOp.evalBits, h]
  change wpGen ObsSem.ct Γ Q X (k (CmpOp.evalBits CmpOp.ne a.val b.val, ())) m tr
  rwa [hev]

private class CtPureStep {Γ : WpEnvG LeakTrace} {rs : List Ty}
    (Q : PostG LeakTrace rs) (X : XPostG LeakTrace)
    (e : Expr Val (ContG LeakTrace) rs) (m : Mem 64) (tr : LeakTrace)
    (goal : outParam Prop) : Prop where
  step : goal → wpGen ObsSem.ct Γ Q X e m tr

private instance {Γ rs Q X m tr} {a b : Arg Val i64} {k} :
    CtPureStep (Γ := Γ) (rs := rs) Q X (.let_ ⟨.add i64, (a, b, ())⟩ k) m tr
      (wpGen ObsSem.ct Γ Q X (k (a.val + b.val, ())) m tr) := ⟨fun h => ⟨rfl, h⟩⟩

private instance {Γ rs Q X m tr} {a b : Arg Val i64} {k} :
    CtPureStep (Γ := Γ) (rs := rs) Q X (.let_ ⟨.sub i64, (a, b, ())⟩ k) m tr
      (wpGen ObsSem.ct Γ Q X (k (a.val - b.val, ())) m tr) := ⟨fun h => ⟨rfl, h⟩⟩

private instance {Γ rs Q X m tr} {a b : Arg Val i64} {k} :
    CtPureStep (Γ := Γ) (rs := rs) Q X (.let_ ⟨.mul i64, (a, b, ())⟩ k) m tr
      (wpGen ObsSem.ct Γ Q X (k (a.val * b.val, ())) m tr) := ⟨fun h => ⟨rfl, h⟩⟩

private instance {Γ rs Q X m tr} {a b : Arg Val i64} {k} :
    CtPureStep (Γ := Γ) (rs := rs) Q X (.let_ ⟨.and i64, (a, b, ())⟩ k) m tr
      (wpGen ObsSem.ct Γ Q X (k (a.val &&& b.val, ())) m tr) := ⟨fun h => ⟨rfl, h⟩⟩

private instance {Γ rs Q X m tr} {a b : Arg Val i64} {k} :
    CtPureStep (Γ := Γ) (rs := rs) Q X (.let_ ⟨.or i64, (a, b, ())⟩ k) m tr
      (wpGen ObsSem.ct Γ Q X (k (a.val ||| b.val, ())) m tr) := ⟨fun h => ⟨rfl, h⟩⟩

private instance {Γ rs Q X m tr} {a b : Arg Val i64} {k} :
    CtPureStep (Γ := Γ) (rs := rs) Q X (.let_ ⟨.xor i64, (a, b, ())⟩ k) m tr
      (wpGen ObsSem.ct Γ Q X (k (a.val ^^^ b.val, ())) m tr) := ⟨fun h => ⟨rfl, h⟩⟩

private instance {Γ rs Q X m tr} {a : Arg Val i64} {k} :
    CtPureStep (Γ := Γ) (rs := rs) Q X (.let_ ⟨.not i64, (a, ())⟩ k) m tr
      (wpGen ObsSem.ct Γ Q X (k (~~~a.val, ())) m tr) := ⟨fun h => ⟨rfl, h⟩⟩

private instance {Γ rs Q X m tr} {a b : Arg Val i64} {k} :
    CtPureStep (Γ := Γ) (rs := rs) Q X (.let_ ⟨.shl i64, (a, b, ())⟩ k) m tr
      (wpGen ObsSem.ct Γ Q X (k (a.val <<< (b.val.toNat % 64), ())) m tr) := ⟨fun h => ⟨rfl, h⟩⟩

private instance {Γ rs Q X m tr} {a b : Arg Val i64} {k} :
    CtPureStep (Γ := Γ) (rs := rs) Q X (.let_ ⟨.lshr i64, (a, b, ())⟩ k) m tr
      (wpGen ObsSem.ct Γ Q X (k (a.val >>> (b.val.toNat % 64), ())) m tr) := ⟨fun h => ⟨rfl, h⟩⟩

private instance {Γ rs Q X m tr} {c : Arg Val .bool} {a b : Arg Val i64} {k} :
    CtPureStep (Γ := Γ) (rs := rs) Q X (.let_ ⟨.select i64, (c, a, b, ())⟩ k) m tr
      (wpGen ObsSem.ct Γ Q X (k (if c.val then a.val else b.val, ())) m tr) := ⟨fun h => ⟨rfl, h⟩⟩

private instance {Γ rs Q X m tr} {a : Arg Val i64} {k} :
    CtPureStep (Γ := Γ) (rs := rs) Q X (.let_ ⟨.copy i64, (a, ())⟩ k) m tr
      (wpGen ObsSem.ct Γ Q X (k (a.val, ())) m tr) := ⟨fun h => ⟨rfl, h⟩⟩

private instance {Γ rs Q X m tr} {a b : Arg Val .bool} {k} :
    CtPureStep (Γ := Γ) (rs := rs) Q X (.let_ ⟨.and .bool, (a, b, ())⟩ k) m tr
      (wpGen ObsSem.ct Γ Q X (k (a.val && b.val, ())) m tr) := ⟨fun h => ⟨rfl, h⟩⟩

private instance {Γ rs Q X m tr} {a b : Arg Val .bool} {k} :
    CtPureStep (Γ := Γ) (rs := rs) Q X (.let_ ⟨.or .bool, (a, b, ())⟩ k) m tr
      (wpGen ObsSem.ct Γ Q X (k (a.val || b.val, ())) m tr) := ⟨fun h => ⟨rfl, h⟩⟩

private instance {Γ rs Q X m tr} {a b : Arg Val .bool} {k} :
    CtPureStep (Γ := Γ) (rs := rs) Q X (.let_ ⟨.xor .bool, (a, b, ())⟩ k) m tr
      (wpGen ObsSem.ct Γ Q X (k (xor a.val b.val, ())) m tr) := ⟨fun h => ⟨rfl, h⟩⟩

private instance {Γ rs Q X m tr} {a : Arg Val .bool} {k} :
    CtPureStep (Γ := Γ) (rs := rs) Q X (.let_ ⟨.not .bool, (a, ())⟩ k) m tr
      (wpGen ObsSem.ct Γ Q X (k (!a.val, ())) m tr) := ⟨fun h => ⟨rfl, h⟩⟩

private instance {Γ rs Q X m tr} {a b : Arg Val i64} {k} :
    CtPureStep (Γ := Γ) (rs := rs) Q X (.let_ ⟨OpCode.eq i64, (a, b, ())⟩ k) m tr
      (wpGen ObsSem.ct Γ Q X (k (decide (a.val = b.val), ())) m tr) := ⟨wpGen_ct_eq a b k⟩

private instance {Γ rs Q X m tr} {a b : Arg Val i64} {k} :
    CtPureStep (Γ := Γ) (rs := rs) Q X (.let_ ⟨OpCode.ne i64, (a, b, ())⟩ k) m tr
      (wpGen ObsSem.ct Γ Q X (k (decide (a.val ≠ b.val), ())) m tr) := ⟨wpGen_ct_ne a b k⟩

private instance {Γ rs Q X m tr} {a b : Arg Val i64} {k} :
    CtPureStep (Γ := Γ) (rs := rs) Q X (.let_ ⟨.umulw 64, (a, b, ())⟩ k) m tr
      (∀ lo hi, wpGen ObsSem.ct Γ Q X (k (lo, hi, ())) m tr) := ⟨wpGen_ct_umulw a b k⟩

private instance {Γ rs Q X m tr} {a b : Arg Val i64} {c : Arg Val .bool} {k} :
    CtPureStep (Γ := Γ) (rs := rs) Q X (.let_ ⟨.addc 64, (a, b, c, ())⟩ k) m tr
      (∀ s cout, wpGen ObsSem.ct Γ Q X (k (s, cout, ())) m tr) := ⟨wpGen_ct_addc a b c k⟩

private instance {Γ rs Q X m tr} {a b : Arg Val i64} {c : Arg Val .bool} {k} :
    CtPureStep (Γ := Γ) (rs := rs) Q X (.let_ ⟨.subb 64, (a, b, c, ())⟩ k) m tr
      (∀ d bout, wpGen ObsSem.ct Γ Q X (k (d, bout, ())) m tr) := ⟨wpGen_ct_subb a b c k⟩

private theorem wpGen_ct_add_off {Γ rs Q X m tr} {x : BitVec 64} (c : BitVec 64)
    {k : (BitVec 64 × Unit) → Expr Val (ContG LeakTrace) rs}
    (hk : wpGen ObsSem.ct Γ Q X (k (x + c, ())) m tr) :
    wpGen ObsSem.ct Γ Q X (.let_ ⟨.add i64, (Arg.var x, Arg.imm c, ())⟩ k) m tr :=
  ⟨rfl, hk⟩

private theorem wpGen_ct_jnz {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    (c : Arg Val .bool) (t e : Expr Val (ContG LeakTrace) rs)
    (ht : c.val = true → wpGen ObsSem.ct Γ Q X t m (tr ++ [.branch true]))
    (he : c.val = false → wpGen ObsSem.ct Γ Q X e m (tr ++ [.branch false])) :
    wpGen ObsSem.ct Γ Q X (.jnz c t e) m tr := by
  dsimp only [wpGen]
  cases hc : c.val
  · exact ⟨fun h => absurd h Bool.false_ne_true, fun _ => he hc⟩
  · exact ⟨fun _ => ht hc, fun h => Bool.noConfusion h⟩

private theorem load4K_ct {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    {p : BitVec 64} {xs : List (BitVec 64)} {R : Mem 64 → Prop}
    {k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Expr Val (ContG LeakTrace) rs}
    (hxs : xs.length = 4) (hm : (array64 p xs ⋆ R) m)
    (hk : ∀ x0 x1 x2 x3, wpGen ObsSem.ct Γ Q X (k x0 x1 x2 x3) m (tr ++ load4Leak p)) :
    wpGen ObsSem.ct Γ Q X (load4K p k) m tr := by
  obtain ⟨x0, x1, x2, x3, rfl⟩ := LimbGrind.list4_bv_eq hxs
  exact FiatCrypto.Kit.load4K_ct hm (hk x0 x1 x2 x3)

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
  obtain ⟨x0s, x1s, x2s, x3s, h0, h1, h2, h3, _, hsplit⟩ := array64_split_16 p xs hxs
  rw [hsplit] at hm; unfold load128K
  refine load4K_ct h0 (R := array64 (p + 32#64) x1s ⋆ array64 (p + 64#64) x2s ⋆
      array64 (p + 96#64) x3s ⋆ R) (sep_ac (by ac_rfl) hm) fun x0 x1 x2 x3 => ?_
  refine wpGen_ct_add_off 32#64 ?_; dsimp only
  refine load4K_ct h1 (R := array64 p x0s ⋆ array64 (p + 64#64) x2s ⋆
      array64 (p + 96#64) x3s ⋆ R) (sep_ac (by ac_rfl) hm) fun y0 y1 y2 y3 => ?_
  refine wpGen_ct_add_off 64#64 ?_; dsimp only
  refine load4K_ct h2 (R := array64 p x0s ⋆ array64 (p + 32#64) x1s ⋆
      array64 (p + 96#64) x3s ⋆ R) (sep_ac (by ac_rfl) hm) fun z0 z1 z2 z3 => ?_
  refine wpGen_ct_add_off 96#64 ?_; dsimp only
  refine load4K_ct h3 (R := array64 p x0s ⋆ array64 (p + 32#64) x1s ⋆
      array64 (p + 64#64) x2s ⋆ R) (sep_ac (by ac_rfl) hm) fun t0 t1 t2 t3 => ?_
  have h := hk x0 x1 x2 x3 y0 y1 y2 y3 z0 z1 z2 z3 t0 t1 t2 t3
  dsimp only [load128Leak] at h
  simpa only [List.append_assoc] using h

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
  obtain ⟨o0, o1, o2, o3, h0, h1, h2, h3, _, hsplit⟩ := array64_split_16 p old hlen
  rw [hsplit] at hm; unfold store128K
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
  have hmOut : (array64 p ([x0, x1, x2, x3] ++ [y0, y1, y2, y3] ++
      [z0, z1, z2, z3] ++ [t0, t1, t2, t3]) ⋆ R) m4 := by
    rw [← array64_join_16 p [x0, x1, x2, x3] [y0, y1, y2, y3] [z0, z1, z2, z3] [t0, t1, t2, t3]
      rfl rfl rfl]
    exact sep_ac (by ac_rfl) hm4
  have h := hk _ m4 rfl hmOut
  dsimp only [store128Leak] at h
  simpa only [List.append_assoc] using h

private theorem select4K_ct {Γ rs Q X m tr} (c : Bool) (x0 x1 x2 x3 y0 y1 y2 y3 : BitVec 64)
    {k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Expr Val (ContG LeakTrace) rs}
    (hk : ∀ r0 r1 r2 r3, wpGen ObsSem.ct Γ Q X (k r0 r1 r2 r3) m tr) :
    wpGen ObsSem.ct Γ Q X (select4K c x0 x1 x2 x3 y0 y1 y2 y3 k) m tr := by
  unfold select4K
  repeat refine CtPureStep.step ?_
  exact hk _ _ _ _

private theorem const4K_ct {Γ rs Q X m tr} (c0 c1 c2 c3 : BitVec 64)
    {k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Expr Val (ContG LeakTrace) rs}
    (hk : ∀ r0 r1 r2 r3, wpGen ObsSem.ct Γ Q X (k r0 r1 r2 r3) m tr) :
    wpGen ObsSem.ct Γ Q X (const4K c0 c1 c2 c3 k) m tr := by
  unfold const4K
  repeat (first | refine CtPureStep.step ?_ | intro)
  exact hk _ _ _ _

private theorem condSubPK_ct {Γ rs Q X m tr} (x0 x1 x2 x3 : BitVec 64)
    {k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Expr Val (ContG LeakTrace) rs}
    (hk : ∀ r0 r1 r2 r3, wpGen ObsSem.ct Γ Q X (k r0 r1 r2 r3) m tr) :
    wpGen ObsSem.ct Γ Q X (X25519.condSubPK x0 x1 x2 x3 k) m tr := by
  unfold X25519.condSubPK
  repeat (first | refine CtPureStep.step ?_ | intro)
  exact select4K_ct _ _ _ _ _ _ _ _ _ hk

private theorem canon256K_ct {Γ rs Q X m tr} (x0 x1 x2 x3 : BitVec 64)
    {k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Expr Val (ContG LeakTrace) rs}
    (hk : ∀ r0 r1 r2 r3, wpGen ObsSem.ct Γ Q X (k r0 r1 r2 r3) m tr) :
    wpGen ObsSem.ct Γ Q X (X25519.canon256K x0 x1 x2 x3 k) m tr :=
  condSubPK_ct x0 x1 x2 x3 fun y0 y1 y2 y3 => condSubPK_ct y0 y1 y2 y3 hk

private theorem condSubLK_ct {Γ rs Q X m tr} (x0 x1 x2 x3 : BitVec 64)
    {k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Expr Val (ContG LeakTrace) rs}
    (hk : ∀ r0 r1 r2 r3, wpGen ObsSem.ct Γ Q X (k r0 r1 r2 r3) m tr) :
    wpGen ObsSem.ct Γ Q X (condSubLK x0 x1 x2 x3 k) m tr := by
  unfold condSubLK
  repeat (first | refine CtPureStep.step ?_ | intro)
  exact select4K_ct _ _ _ _ _ _ _ _ _ hk

private theorem add4K_ct {Γ rs Q X m tr} (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64)
    {k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Bool → Expr Val (ContG LeakTrace) rs}
    (hk : ∀ s0 s1 s2 s3 c3, wpGen ObsSem.ct Γ Q X (k s0 s1 s2 s3 c3) m tr) :
    wpGen ObsSem.ct Γ Q X (add4K a0 a1 a2 a3 b0 b1 b2 b3 k) m tr := by
  unfold add4K
  repeat (first | refine CtPureStep.step ?_ | intro)
  exact hk _ _ _ _ _

private theorem sub4K_ct {Γ rs Q X m tr} (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64)
    {k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Bool → Expr Val (ContG LeakTrace) rs}
    (hk : ∀ d0 d1 d2 d3 w3, wpGen ObsSem.ct Γ Q X (k d0 d1 d2 d3 w3) m tr) :
    wpGen ObsSem.ct Γ Q X (sub4K a0 a1 a2 a3 b0 b1 b2 b3 k) m tr := by
  unfold sub4K
  repeat (first | refine CtPureStep.step ?_ | intro)
  exact hk _ _ _ _ _

private theorem addImm4K_ct {Γ rs Q X m tr} (d0 d1 d2 d3 q0 q1 q2 q3 : BitVec 64)
    {k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Bool → Expr Val (ContG LeakTrace) rs}
    (hk : ∀ s0 s1 s2 s3 c3, wpGen ObsSem.ct Γ Q X (k s0 s1 s2 s3 c3) m tr) :
    wpGen ObsSem.ct Γ Q X (addImm4K d0 d1 d2 d3 q0 q1 q2 q3 k) m tr := by
  unfold addImm4K
  repeat (first | refine CtPureStep.step ?_ | intro)
  exact hk _ _ _ _ _

private theorem mulRow0K_ct {Γ rs Q X m tr} (a0 a1 a2 a3 b0 : BitVec 64)
    {k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Expr Val (ContG LeakTrace) rs}
    (hk : ∀ r0 r1 r2 r3 r4, wpGen ObsSem.ct Γ Q X (k r0 r1 r2 r3 r4) m tr) :
    wpGen ObsSem.ct Γ Q X (mulRow0K a0 a1 a2 a3 b0 k) m tr := by
  unfold mulRow0K
  repeat (first | refine CtPureStep.step ?_ | intro)
  exact hk _ _ _ _ _

private theorem mulRowAccK_ct {Γ rs Q X m tr}
    (a0 a1 a2 a3 bj acc0 acc1 acc2 acc3 : BitVec 64)
    {k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Expr Val (ContG LeakTrace) rs}
    (hk : ∀ o0 o1 o2 o3 o4, wpGen ObsSem.ct Γ Q X (k o0 o1 o2 o3 o4) m tr) :
    wpGen ObsSem.ct Γ Q X (mulRowAccK a0 a1 a2 a3 bj acc0 acc1 acc2 acc3 k) m tr := by
  unfold mulRowAccK
  repeat (first | refine CtPureStep.step ?_ | intro)
  exact hk _ _ _ _ _

private theorem sqr4x4RegK_ct {Γ rs Q X m tr} (a0 a1 a2 a3 : BitVec 64)
    {k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 →
      BitVec 64 → Expr Val (ContG LeakTrace) rs}
    (hk : ∀ r0 r1 r2 r3 r4 r5 r6 r7, wpGen ObsSem.ct Γ Q X (k r0 r1 r2 r3 r4 r5 r6 r7) m tr) :
    wpGen ObsSem.ct Γ Q X (X25519.sqr4x4RegK a0 a1 a2 a3 k) m tr := by
  unfold X25519.sqr4x4RegK
  repeat (first | refine CtPureStep.step ?_ | intro)
  exact hk _ _ _ _ _ _ _ _

private theorem mul4x4RegK_ct {Γ rs Q X m tr} (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64)
    {k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 →
      BitVec 64 → Expr Val (ContG LeakTrace) rs}
    (hk : ∀ r0 r1 r2 r3 r4 r5 r6 r7, wpGen ObsSem.ct Γ Q X (k r0 r1 r2 r3 r4 r5 r6 r7) m tr) :
    wpGen ObsSem.ct Γ Q X (X25519.mul4x4RegK a0 a1 a2 a3 b0 b1 b2 b3 k) m tr := by
  unfold X25519.mul4x4RegK
  exact mulRow0K_ct a0 a1 a2 a3 b0 fun _ _ _ _ _ =>
    mulRowAccK_ct _ _ _ _ _ _ _ _ _ fun _ _ _ _ _ =>
    mulRowAccK_ct _ _ _ _ _ _ _ _ _ fun _ _ _ _ _ =>
    mulRowAccK_ct _ _ _ _ _ _ _ _ _ fun _ _ _ _ _ => hk _ _ _ _ _ _ _ _

private theorem shr252To3K_ct {Γ rs Q X m tr} (w3 w4 w5 w6 : BitVec 64)
    {k : BitVec 64 → BitVec 64 → BitVec 64 → Expr Val (ContG LeakTrace) rs}
    (hk : ∀ a0 a1 a2, wpGen ObsSem.ct Γ Q X (k a0 a1 a2) m tr) :
    wpGen ObsSem.ct Γ Q X (shr252To3K w3 w4 w5 w6 k) m tr := by
  unfold shr252To3K
  repeat refine CtPureStep.step ?_
  exact hk _ _ _

private theorem edScalarReduce8K_ct {Γ rs Q X m tr} (x0 x1 x2 x3 x4 x5 x6 x7 : BitVec 64)
    {k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Expr Val (ContG LeakTrace) rs}
    (hk : ∀ r0 r1 r2 r3, wpGen ObsSem.ct Γ Q X (k r0 r1 r2 r3) m tr) :
    wpGen ObsSem.ct Γ Q X (edScalarReduce8K x0 x1 x2 x3 x4 x5 x6 x7 k) m tr := by
  unfold edScalarReduce8K
  repeat (first
    | refine const4K_ct _ _ _ _ fun _ _ _ _ => ?_
    | refine mulRow0K_ct _ _ _ _ _ fun _ _ _ _ _ => ?_
    | refine mulRowAccK_ct _ _ _ _ _ _ _ _ _ fun _ _ _ _ _ => ?_
    | refine add4K_ct _ _ _ _ _ _ _ _ fun _ _ _ _ _ => ?_
    | refine sub4K_ct _ _ _ _ _ _ _ _ fun _ _ _ _ _ => ?_
    | refine shr252To3K_ct _ _ _ _ fun _ _ _ => ?_
    | refine condSubLK_ct _ _ _ _ fun _ _ _ _ => ?_
    | refine wpGen_ct_addc _ _ _ _ fun _ _ => ?_
    | refine CtPureStep.step ?_)
  exact hk _ _ _ _

private theorem feEq4K_ct {Γ rs Q X m tr} (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64)
    {k : Bool → Expr Val (ContG LeakTrace) rs}
    (hk : ∀ b, wpGen ObsSem.ct Γ Q X (k b) m tr) :
    wpGen ObsSem.ct Γ Q X (feEq4K a0 a1 a2 a3 b0 b1 b2 b3 k) m tr := by
  unfold feEq4K
  repeat refine CtPureStep.step ?_
  exact hk _

private theorem decodeOkK_ct {Γ rs Q X m tr} (inR eqP eqN x0Z : Bool) (sb : BitVec 64)
    {k : BitVec 64 → Expr Val (ContG LeakTrace) rs}
    (hk : ∀ okB, wpGen ObsSem.ct Γ Q X (k okB) m tr) :
    wpGen ObsSem.ct Γ Q X (decodeOkK inR eqP eqN x0Z sb k) m tr := by
  unfold decodeOkK
  repeat refine CtPureStep.step ?_
  exact hk _

private theorem clampScalar4K_ct {Γ rs Q X m tr} (s0 s1 s2 s3 : BitVec 64)
    {k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Expr Val (ContG LeakTrace) rs}
    (hk : ∀ k0 k1 k2 k3, wpGen ObsSem.ct Γ Q X (k k0 k1 k2 k3) m tr) :
    wpGen ObsSem.ct Γ Q X (clampScalar4K s0 s1 s2 s3 k) m tr := by
  unfold clampScalar4K
  repeat refine CtPureStep.step ?_
  exact hk _ _ _ _

private theorem extractBit4K_ct {Γ rs Q X m tr} (k0 k1 k2 k3 bitIdx : BitVec 64)
    {k : BitVec 64 → Expr Val (ContG LeakTrace) rs}
    (hk : ∀ kt, wpGen ObsSem.ct Γ Q X (k kt) m tr) :
    wpGen ObsSem.ct Γ Q X (extractBit4K k0 k1 k2 k3 bitIdx k) m tr := by
  unfold extractBit4K
  repeat refine CtPureStep.step ?_
  exact hk _

private theorem callPure4_ct {rs Q X m tr} (callee : Sym) (bodyLeak : LeakTrace)
    (hEnv : ∀ args m tr Q X, fePure4CtSpec bodyLeak args m tr Q X →
      ed25519CtEnv.call callee [i64, i64, i64, i64] [i64, i64, i64, i64] args m tr Q X)
    (a0 a1 a2 a3 : BitVec 64)
    (k : (BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × Unit) → Expr Val (ContG LeakTrace) rs)
    (hk : ∀ r0 r1 r2 r3, wpGen ObsSem.ct ed25519CtEnv Q X (k (r0, r1, r2, r3, ())) m
      (tr ++ (.call callee :: bodyLeak))) :
    wpGen ObsSem.ct ed25519CtEnv Q X
      (.call callee (as := [i64, i64, i64, i64]) (bs := [i64, i64, i64, i64])
        (Arg.var a0, Arg.var a1, Arg.var a2, Arg.var a3, ()) k) m tr := by
  dsimp only [wpGen, vals, Arg.val]
  let P : PostG LeakTrace [i64, i64, i64, i64] := fun _ m' tr' =>
    m' = m ∧ tr' = (tr ++ [.call callee]) ++ bodyLeak
  exact ⟨P, fun _ _ _ _ _ => False,
    hEnv (a0, a1, a2, a3, ()) m _ P _ (fun _ _ _ _ => ⟨rfl, rfl⟩),
    fun ⟨r0, r1, r2, r3, ⟨⟩⟩ _ _ hP => by rw [hP.1, hP.2, List.append_assoc]; exact hk r0 r1 r2 r3,
    fun _ _ _ _ _ hx => nomatch hx⟩

private theorem callPure5_ct {rs Q X m tr} (callee : Sym)
    (hEnv : ∀ args m tr Q X, fePure5CtSpec [] args m tr Q X →
      ed25519CtEnv.call callee [i64, i64, i64, i64, i64] [i64, i64, i64, i64] args m tr Q X)
    (x0 x1 x2 x3 x4 : BitVec 64)
    (k : (BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × Unit) → Expr Val (ContG LeakTrace) rs)
    (hk : ∀ r0 r1 r2 r3, wpGen ObsSem.ct ed25519CtEnv Q X (k (r0, r1, r2, r3, ())) m
      (tr ++ [.call callee])) :
    wpGen ObsSem.ct ed25519CtEnv Q X
      (.call callee (as := [i64, i64, i64, i64, i64]) (bs := [i64, i64, i64, i64])
        (Arg.var x0, Arg.var x1, Arg.var x2, Arg.var x3, Arg.var x4, ()) k) m tr := by
  dsimp only [wpGen, vals, Arg.val]
  let P : PostG LeakTrace [i64, i64, i64, i64] := fun _ m' tr' =>
    m' = m ∧ tr' = (tr ++ [.call callee]) ++ []
  exact ⟨P, fun _ _ _ _ _ => False,
    hEnv (x0, x1, x2, x3, x4, ()) m _ P _ (fun _ _ _ _ => ⟨rfl, rfl⟩),
    fun ⟨r0, r1, r2, r3, ⟨⟩⟩ _ _ hP => by rw [hP.1, hP.2, List.append_nil]; exact hk r0 r1 r2 r3,
    fun _ _ _ _ _ hx => nomatch hx⟩

private theorem callReduce512K_ct {rs Q X m tr} (r0 r1 r2 r3 r4 r5 r6 r7 : BitVec 64)
    {k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Expr Val (ContG LeakTrace) rs}
    (hk : ∀ z0 z1 z2 z3, wpGen ObsSem.ct ed25519CtEnv Q X (k z0 z1 z2 z3) m
      (tr ++ [.call "fe_reduce5"])) :
    wpGen ObsSem.ct ed25519CtEnv Q X (X25519.callReduce512K r0 r1 r2 r3 r4 r5 r6 r7 k) m tr := by
  unfold X25519.callReduce512K; refine CtPureStep.step ?_
  exact mulRowAccK_ct r4 r5 r6 r7 _ r0 r1 r2 r3 fun u0 u1 u2 u3 u4 =>
    callPure5_ct "fe_reduce5" (fun _ _ _ _ _ h => h) u0 u1 u2 u3 u4 _ hk

private theorem ed25519CtEnv_feSqr :
    ∀ args m tr Q X, fePure4CtSpec feSqrBodyLeak args m tr Q X →
      ed25519CtEnv.call "fe_sqr" [i64, i64, i64, i64] [i64, i64, i64, i64] args m tr Q X :=
  fun _ _ _ _ _ h => h

private theorem ed25519CtEnv_feMulPt :
    ∀ args m tr Q X, feReadPtCtSpec feMulPtBodyLeak args m tr Q X →
      ed25519CtEnv.call "fe_mul_pt" [i64, i64, i64, i64, i64] [i64, i64, i64, i64] args m tr Q X :=
  fun _ _ _ _ _ h => h

private theorem ed25519CtEnv_feAddPt :
    ∀ args m tr Q X, feReadPtCtSpec load4Leak args m tr Q X →
      ed25519CtEnv.call "fe_add_pt" [i64, i64, i64, i64, i64] [i64, i64, i64, i64] args m tr Q X :=
  fun _ _ _ _ _ h => h

private theorem ed25519CtEnv_feSubPt :
    ∀ args m tr Q X, feReadPtCtSpec load4Leak args m tr Q X →
      ed25519CtEnv.call "fe_sub_pt" [i64, i64, i64, i64, i64] [i64, i64, i64, i64] args m tr Q X :=
  fun _ _ _ _ _ h => h

private theorem callFeBinPtK_ct {rs Q X m tr} (callee : Sym) (bodyLeak : BitVec 64 → LeakTrace)
    (hEnv : ∀ args m tr Q X, feReadPtCtSpec bodyLeak args m tr Q X →
      ed25519CtEnv.call callee [i64, i64, i64, i64, i64] [i64, i64, i64, i64] args m tr Q X)
    {tmp : BitVec 64} {tmp0 : List (BitVec 64)} {R : Mem 64 → Prop}
    (htmp0 : tmp0.length = 4) (hm : (array64 tmp tmp0 ⋆ R) m)
    (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64)
    (k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Expr Val (ContG LeakTrace) rs)
    (hk : ∀ r0 r1 r2 r3 m', (array64 tmp [a0, a1, a2, a3] ⋆ R) m' →
      wpGen ObsSem.ct ed25519CtEnv Q X (k r0 r1 r2 r3) m'
        (tr ++ feBinCallLeak callee tmp bodyLeak)) :
    wpGen ObsSem.ct ed25519CtEnv Q X (callFeBinPtK callee tmp a0 a1 a2 a3 b0 b1 b2 b3 k) m tr := by
  unfold callFeBinPtK; refine store4K_ct htmp0 hm fun m' hm' => ?_
  dsimp only [wpGen, vals, Arg.val]
  let P : PostG LeakTrace [i64, i64, i64, i64] := fun _ m'' tr' =>
    m'' = m' ∧ tr' = ((tr ++ store4Leak tmp) ++ [.call callee]) ++ bodyLeak tmp
  exact ⟨P, fun _ _ _ _ _ => False,
    hEnv (tmp, b0, b1, b2, b3, ()) m' _ P _
      ⟨[a0, a1, a2, a3], R, rfl, hm', fun _ _ _ _ => ⟨rfl, rfl⟩⟩,
    fun ⟨r0, r1, r2, r3, ⟨⟩⟩ _ _ hP => by
      rw [hP.1, hP.2]
      have h := hk r0 r1 r2 r3 m' hm'
      dsimp only [feBinCallLeak] at h
      simpa only [List.append_assoc] using h,
    fun _ _ _ _ _ hx => nomatch hx⟩

private theorem callFeAddK_ct {rs Q X m tr tmp tmp0 R}
    (h : tmp0.length = 4) (hm : (array64 tmp tmp0 ⋆ R) m) (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64)
    {k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Expr Val (ContG LeakTrace) rs}
    (hk : ∀ r0 r1 r2 r3 m', (array64 tmp [a0, a1, a2, a3] ⋆ R) m' →
      wpGen ObsSem.ct ed25519CtEnv Q X (k r0 r1 r2 r3) m' (tr ++ callFeAddLeak tmp)) :
    wpGen ObsSem.ct ed25519CtEnv Q X
      (callFeAddK tmp a0 a1 a2 a3 b0 b1 b2 b3 k) m tr :=
  callFeBinPtK_ct "fe_add_pt" load4Leak ed25519CtEnv_feAddPt h hm a0 a1 a2 a3 b0 b1 b2 b3 _ hk

private theorem callFeSubK_ct {rs Q X m tr tmp tmp0 R}
    (h : tmp0.length = 4) (hm : (array64 tmp tmp0 ⋆ R) m) (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64)
    {k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Expr Val (ContG LeakTrace) rs}
    (hk : ∀ r0 r1 r2 r3 m', (array64 tmp [a0, a1, a2, a3] ⋆ R) m' →
      wpGen ObsSem.ct ed25519CtEnv Q X (k r0 r1 r2 r3) m' (tr ++ callFeSubLeak tmp)) :
    wpGen ObsSem.ct ed25519CtEnv Q X
      (callFeSubK tmp a0 a1 a2 a3 b0 b1 b2 b3 k) m tr :=
  callFeBinPtK_ct "fe_sub_pt" load4Leak ed25519CtEnv_feSubPt h hm a0 a1 a2 a3 b0 b1 b2 b3 _ hk

private theorem callFeMulK_ct {rs Q X m tr tmp tmp0 R}
    (h : tmp0.length = 4) (hm : (array64 tmp tmp0 ⋆ R) m) (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64)
    {k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Expr Val (ContG LeakTrace) rs}
    (hk : ∀ r0 r1 r2 r3 m', (array64 tmp [a0, a1, a2, a3] ⋆ R) m' →
      wpGen ObsSem.ct ed25519CtEnv Q X (k r0 r1 r2 r3) m' (tr ++ callFeMulLeak tmp)) :
    wpGen ObsSem.ct ed25519CtEnv Q X
      (callFeMulK tmp a0 a1 a2 a3 b0 b1 b2 b3 k) m tr :=
  callFeBinPtK_ct "fe_mul_pt" feMulPtBodyLeak ed25519CtEnv_feMulPt h hm a0 a1 a2 a3 b0 b1 b2 b3 _ hk

private theorem callFeSqr_ct {rs Q X m tr} (a0 a1 a2 a3 : BitVec 64)
    (k : (BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × Unit) → Expr Val (ContG LeakTrace) rs)
    (hk : ∀ r0 r1 r2 r3, wpGen ObsSem.ct ed25519CtEnv Q X (k (r0, r1, r2, r3, ())) m
      (tr ++ feSqrCallLeak)) :
    wpGen ObsSem.ct ed25519CtEnv Q X
      (.call "fe_sqr" (as := [i64, i64, i64, i64]) (bs := [i64, i64, i64, i64])
        (Arg.var a0, Arg.var a1, Arg.var a2, Arg.var a3, ()) k) m tr :=
  callPure4_ct "fe_sqr" feSqrBodyLeak ed25519CtEnv_feSqr a0 a1 a2 a3 k hk

private theorem callFeSqrN_ct {rs Q X m tr} (a0 a1 a2 a3 n : BitVec 64) (hn : 1 ≤ n.toNat)
    (k : (BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × Unit) → Expr Val (ContG LeakTrace) rs)
    (hk : ∀ r0 r1 r2 r3, wpGen ObsSem.ct ed25519CtEnv Q X (k (r0, r1, r2, r3, ())) m
      (tr ++ feSqrNCallLeak n.toNat)) :
    wpGen ObsSem.ct ed25519CtEnv Q X
      (.call "fe_sqr_n" (as := [i64, i64, i64, i64, i64]) (bs := [i64, i64, i64, i64])
        (Arg.var a0, Arg.var a1, Arg.var a2, Arg.var a3, Arg.imm n, ()) k) m tr := by
  dsimp only [wpGen, vals, Arg.val]
  let P : PostG LeakTrace [i64, i64, i64, i64] := fun _ m' tr' =>
    m' = m ∧ tr' = (tr ++ [.call "fe_sqr_n"]) ++ feSqrNBodyLeak n.toNat
  exact ⟨P, fun _ _ _ _ _ => False, ⟨hn, fun _ _ _ _ => ⟨rfl, rfl⟩⟩,
    fun ⟨r0, r1, r2, r3, ⟨⟩⟩ _ _ hP => by
      rw [hP.1, hP.2, List.append_assoc, List.singleton_append]
      exact hk r0 r1 r2 r3,
    fun _ _ _ _ _ hx => nomatch hx⟩

private theorem callFeTmp4_ct {rs Q X m tr} (callee : Sym) (bodyLeak : BitVec 64 → LeakTrace)
    {tmp : BitVec 64} {R : Mem 64 → Prop} (z0 z1 z2 z3 : BitVec 64)
    (hEnv : ed25519CtEnv.call callee [i64, i64, i64, i64, i64] [i64, i64, i64, i64]
      (tmp, z0, z1, z2, z3, ()) m (tr ++ [.call callee])
      (fun _ m' tr' => (∃ tmp1 : List (BitVec 64), tmp1.length = 4 ∧ (array64 tmp tmp1 ⋆ R) m')
        ∧ tr' = (tr ++ [.call callee]) ++ bodyLeak tmp) (fun _ _ _ _ _ => False))
    (k : (BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × Unit) → Expr Val (ContG LeakTrace) rs)
    (hk : ∀ (r0 r1 r2 r3 : BitVec 64) (tmp1 : List (BitVec 64)) m',
      tmp1.length = 4 → (array64 tmp tmp1 ⋆ R) m' →
      wpGen ObsSem.ct ed25519CtEnv Q X (k (r0, r1, r2, r3, ())) m'
        (tr ++ (.call callee :: bodyLeak tmp))) :
    wpGen ObsSem.ct ed25519CtEnv Q X
      (.call callee (as := [i64, i64, i64, i64, i64]) (bs := [i64, i64, i64, i64])
        (Arg.var tmp, Arg.var z0, Arg.var z1, Arg.var z2, Arg.var z3, ()) k) m tr := by
  dsimp only [wpGen, vals, Arg.val]
  exact ⟨_, fun _ _ _ _ _ => False, hEnv,
    fun ⟨r0, r1, r2, r3, ⟨⟩⟩ m' _ ⟨⟨tmp1, hl, hm'⟩, htr⟩ => by
      rw [htr, List.append_assoc, List.singleton_append]
      exact hk r0 r1 r2 r3 tmp1 m' hl hm',
    fun _ _ _ _ _ hx => nomatch hx⟩

private theorem ct_countdown_jnz {Ptrue Pfalse : LeakTrace → Prop} {tr : LeakTrace} {k : Nat}
    (hk1 : 1 ≤ k) (hk64 : k < 2 ^ 64)
    (hDone : k = 1 → Pfalse (tr ++ [.branch false]))
    (hCont : ∀ k', k = k' + 2 → Ptrue (tr ++ [.branch true])) :
    let cond := decide (¬ BitVec.ofNat 64 k - (1 : BitVec 64) = (0 : BitVec 64))
    ObsSem.ct.onJnz cond tr fun tr' => (cond = true → Ptrue tr') ∧ (cond = false → Pfalse tr') := by
  dsimp only
  have hsub : BitVec.ofNat 64 k - (1 : BitVec 64) = BitVec.ofNat 64 (k - 1) := by
    cases k with
    | zero => omega
    | succ k' => rw [Nat.succ_sub_one, BitVec.ofNat_add]; exact BitVec.add_sub_cancel _ _
  rw [hsub]
  by_cases hk1_eq : k = 1
  · subst hk1_eq
    have hf : decide (¬ BitVec.ofNat 64 (1 - 1) = (0 : BitVec 64)) = false := by decide
    rw [hf]; exact ⟨fun h => absurd h Bool.false_ne_true, fun _ => hDone rfl⟩
  · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
    have ht : decide (¬ BitVec.ofNat 64 (k' + 1) = (0 : BitVec 64)) = true := by
      rw [decide_eq_true_eq]; intro heq; have h := congrArg BitVec.toNat heq
      simp [Nat.mod_eq_of_lt (by omega : k' + 1 < 2 ^ 64)] at h
    rw [show k' + 2 - 1 = k' + 1 by omega, ht]
    exact ⟨fun _ => hCont k' rfl, fun h => Bool.noConfusion h⟩

private class PosBv64 (n : BitVec 64) : Prop where
  pos : 1 ≤ n.toNat

private instance : PosBv64 2 := ⟨by decide⟩
private instance : PosBv64 5 := ⟨by decide⟩
private instance : PosBv64 10 := ⟨by decide⟩
private instance : PosBv64 20 := ⟨by decide⟩
private instance : PosBv64 50 := ⟨by decide⟩
private instance : PosBv64 100 := ⟨by decide⟩

private class CtEdStep {rs : List Ty} (Q : PostG LeakTrace rs) (X : XPostG LeakTrace)
    (e : Expr Val (ContG LeakTrace) rs) (m : Mem 64) (tr : LeakTrace)
    (goal : outParam Prop) : Prop where
  step : goal → wpGen ObsSem.ct ed25519CtEnv Q X e m tr

private instance {rs Q X m tr a0 a1 a2 a3 k} :
    CtEdStep (rs := rs) Q X
      (.call "fe_sqr" (as := [i64, i64, i64, i64]) (bs := [i64, i64, i64, i64])
        (Arg.var a0, Arg.var a1, Arg.var a2, Arg.var a3, ()) k) m tr
      (∀ r0 r1 r2 r3, wpGen ObsSem.ct ed25519CtEnv Q X (k (r0, r1, r2, r3, ())) m
        (tr ++ feSqrCallLeak)) := ⟨callFeSqr_ct a0 a1 a2 a3 k⟩

private instance {rs Q X m tr a0 a1 a2 a3 n k} [hn : PosBv64 n] :
    CtEdStep (rs := rs) Q X
      (.call "fe_sqr_n" (as := [i64, i64, i64, i64, i64]) (bs := [i64, i64, i64, i64])
        (Arg.var a0, Arg.var a1, Arg.var a2, Arg.var a3, Arg.imm n, ()) k) m tr
      (∀ r0 r1 r2 r3, wpGen ObsSem.ct ed25519CtEnv Q X (k (r0, r1, r2, r3, ())) m
        (tr ++ feSqrNCallLeak n.toNat)) := ⟨callFeSqrN_ct a0 a1 a2 a3 n hn.pos k⟩

private instance {rs Q X m tr c0 c1 c2 c3 k} :
    CtEdStep (rs := rs) Q X (const4K c0 c1 c2 c3 k) m tr
      (∀ r0 r1 r2 r3, wpGen ObsSem.ct ed25519CtEnv Q X (k r0 r1 r2 r3) m tr) :=
  ⟨const4K_ct c0 c1 c2 c3⟩

private instance {rs Q X m tr a0 a1 a2 a3 b0 b1 b2 b3 k} :
    CtEdStep (rs := rs) Q X (feEq4K a0 a1 a2 a3 b0 b1 b2 b3 k) m tr
      (∀ b, wpGen ObsSem.ct ed25519CtEnv Q X (k b) m tr) :=
  ⟨feEq4K_ct a0 a1 a2 a3 b0 b1 b2 b3⟩

private instance {rs Q X m tr inR eqP eqN x0Z sb k} :
    CtEdStep (rs := rs) Q X (decodeOkK inR eqP eqN x0Z sb k) m tr
      (∀ okB, wpGen ObsSem.ct ed25519CtEnv Q X (k okB) m tr) :=
  ⟨decodeOkK_ct inR eqP eqN x0Z sb⟩

private instance {rs Q X m tr c x0 x1 x2 x3 y0 y1 y2 y3 k} :
    CtEdStep (rs := rs) Q X (select4K c x0 x1 x2 x3 y0 y1 y2 y3 k) m tr
      (∀ r0 r1 r2 r3, wpGen ObsSem.ct ed25519CtEnv Q X (k r0 r1 r2 r3) m tr) :=
  ⟨select4K_ct c x0 x1 x2 x3 y0 y1 y2 y3⟩

private instance (priority := low) {rs Q X e m tr goal}
    [h : CtPureStep (Γ := ed25519CtEnv) (rs := rs) Q X e m tr goal] :
    CtEdStep Q X e m tr goal := ⟨h.step⟩

private class CtMemStep {rs : List Ty} (Q : PostG LeakTrace rs) (X : XPostG LeakTrace)
    (e : Expr Val (ContG LeakTrace) rs) (m : Mem 64) (tr : LeakTrace)
    (tmp : outParam (BitVec 64)) (body : outParam ((Mem 64 → Prop) → Prop)) : Prop where
  step : ∀ {x0 x1 x2 x3 R}, (array64 tmp [x0, x1, x2, x3] ⋆ R) m → body R →
    wpGen ObsSem.ct ed25519CtEnv Q X e m tr

private instance {rs Q X m tr tmp a0 a1 a2 a3 b0 b1 b2 b3 k} :
    CtMemStep (rs := rs) Q X (callFeMulK tmp a0 a1 a2 a3 b0 b1 b2 b3 k) m tr tmp
      (fun R => ∀ r0 r1 r2 r3 m', (array64 tmp [a0, a1, a2, a3] ⋆ R) m' →
        wpGen ObsSem.ct ed25519CtEnv Q X (k r0 r1 r2 r3) m' (tr ++ callFeMulLeak tmp)) :=
  ⟨fun hm hk => callFeMulK_ct rfl hm a0 a1 a2 a3 b0 b1 b2 b3 hk⟩

private instance {rs Q X m tr tmp a0 a1 a2 a3 b0 b1 b2 b3 k} :
    CtMemStep (rs := rs) Q X (callFeAddK tmp a0 a1 a2 a3 b0 b1 b2 b3 k) m tr tmp
      (fun R => ∀ r0 r1 r2 r3 m', (array64 tmp [a0, a1, a2, a3] ⋆ R) m' →
        wpGen ObsSem.ct ed25519CtEnv Q X (k r0 r1 r2 r3) m' (tr ++ callFeAddLeak tmp)) :=
  ⟨fun hm hk => callFeAddK_ct rfl hm a0 a1 a2 a3 b0 b1 b2 b3 hk⟩

private instance {rs Q X m tr tmp a0 a1 a2 a3 b0 b1 b2 b3 k} :
    CtMemStep (rs := rs) Q X (callFeSubK tmp a0 a1 a2 a3 b0 b1 b2 b3 k) m tr tmp
      (fun R => ∀ r0 r1 r2 r3 m', (array64 tmp [a0, a1, a2, a3] ⋆ R) m' →
        wpGen ObsSem.ct ed25519CtEnv Q X (k r0 r1 r2 r3) m' (tr ++ callFeSubLeak tmp)) :=
  ⟨fun hm hk => callFeSubK_ct rfl hm a0 a1 a2 a3 b0 b1 b2 b3 hk⟩

private instance {rs Q X m tr tmp a0 a1 a2 a3 b0 b1 b2 b3 k} :
    CtMemStep (rs := rs) Q X (callFeBinPtK "fe_mul_pt" tmp a0 a1 a2 a3 b0 b1 b2 b3 k) m tr tmp
      (fun R => ∀ r0 r1 r2 r3 m', (array64 tmp [a0, a1, a2, a3] ⋆ R) m' →
        wpGen ObsSem.ct ed25519CtEnv Q X (k r0 r1 r2 r3) m'
          (tr ++ feBinCallLeak "fe_mul_pt" tmp feMulPtBodyLeak)) :=
  ⟨fun hm hk => callFeBinPtK_ct "fe_mul_pt" feMulPtBodyLeak ed25519CtEnv_feMulPt
    rfl hm a0 a1 a2 a3 b0 b1 b2 b3 k hk⟩

private instance {rs Q X m tr tmp a0 a1 a2 a3 b0 b1 b2 b3 k} :
    CtMemStep (rs := rs) Q X (callFeBinPtK "fe_add_pt" tmp a0 a1 a2 a3 b0 b1 b2 b3 k) m tr tmp
      (fun R => ∀ r0 r1 r2 r3 m', (array64 tmp [a0, a1, a2, a3] ⋆ R) m' →
        wpGen ObsSem.ct ed25519CtEnv Q X (k r0 r1 r2 r3) m'
          (tr ++ feBinCallLeak "fe_add_pt" tmp load4Leak)) :=
  ⟨fun hm hk => callFeBinPtK_ct "fe_add_pt" load4Leak ed25519CtEnv_feAddPt
    rfl hm a0 a1 a2 a3 b0 b1 b2 b3 k hk⟩

private instance {rs Q X m tr tmp a0 a1 a2 a3 b0 b1 b2 b3 k} :
    CtMemStep (rs := rs) Q X (callFeBinPtK "fe_sub_pt" tmp a0 a1 a2 a3 b0 b1 b2 b3 k) m tr tmp
      (fun R => ∀ r0 r1 r2 r3 m', (array64 tmp [a0, a1, a2, a3] ⋆ R) m' →
        wpGen ObsSem.ct ed25519CtEnv Q X (k r0 r1 r2 r3) m'
          (tr ++ feBinCallLeak "fe_sub_pt" tmp load4Leak)) :=
  ⟨fun hm hk => callFeBinPtK_ct "fe_sub_pt" load4Leak ed25519CtEnv_feSubPt
    rfl hm a0 a1 a2 a3 b0 b1 b2 b3 k hk⟩

/-- Direct `ed25519CtEnv` DOIT proofs for the 7 reused `X25519` field helpers. -/
public theorem feReduce5_ed_ct : ∀ args m tr Q X, fePure5CtSpec [] args m tr Q X →
    X25519.feReduce5Prog.wpGen ObsSem.ct ed25519CtEnv args m tr Q X := by
  rintro ⟨u0, u1, u2, u3, u4, ⟨⟩⟩ m tr Q X hQ
  dsimp only [Func.wpGen, X25519.feReduce5Prog]
  refine CtPureStep.step (CtPureStep.step ?_)
  refine add4K_ct u0 u1 u2 u3 _ _ _ _ fun v0 v1 v2 v3 _ => CtPureStep.step ?_
  refine add4K_ct v0 v1 v2 v3 _ _ _ _ fun w0 w1 w2 w3 _ =>
    canon256K_ct w0 w1 w2 w3 fun r0 r1 r2 r3 => by
    dsimp only [wpGen, vals, Arg.val]; simpa using hQ r0 r1 r2 r3

public theorem feSqr_ed_ct : ∀ args m tr Q X, fePure4CtSpec feSqrBodyLeak args m tr Q X →
    X25519.feSqrProg.wpGen ObsSem.ct ed25519CtEnv args m tr Q X := by
  rintro ⟨a0, a1, a2, a3, ⟨⟩⟩ m tr Q X hQ; dsimp only [Func.wpGen, X25519.feSqrProg]
  exact sqr4x4RegK_ct a0 a1 a2 a3 fun p0 p1 p2 p3 p4 p5 p6 p7 =>
    callReduce512K_ct p0 p1 p2 p3 p4 p5 p6 p7 fun r0 r1 r2 r3 => hQ r0 r1 r2 r3

public theorem feSqrN_ed_ct : ∀ args m tr Q X, feSqrNCtSpec args m tr Q X →
    X25519.feSqrNProg.wpGen ObsSem.ct ed25519CtEnv args m tr Q X := by
  rintro ⟨a0, a1, a2, a3, n, ⟨⟩⟩ m tr₀ Q X hspec
  dsimp only [feSqrNCtSpec] at hspec; rcases hspec with ⟨hn1, hQ⟩
  dsimp only [Func.wpGen, X25519.feSqrNProg]
  let targetTr := tr₀ ++ feSqrNBodyLeak n.toNat
  refine wpGen_ct_loop_break_group (fun _ m' tr' => m' = m ∧ tr' = targetTr)
    (fun k (_, _, _, _, cnt, ()) m' tr' =>
      m' = m ∧ 1 ≤ k ∧ k < 2 ^ 64 ∧ cnt = BitVec.ofNat 64 k ∧ tr' ++ feSqrNBodyLeak k = targetTr)
    ?_ ?_ ?_
  · intro _ ⟨r0, r1, r2, r3, ⟨⟩⟩ m' tr' ⟨hm', htr'⟩
    subst hm' htr'; dsimp only [Blocks.get_here, wpGen, vals, Arg.val]; exact hQ r0 r1 r2 r3
  · intro B L k ⟨x0, x1, x2, x3, cnt, ⟨⟩⟩ m' tr' hB hL ⟨hm', hk1, hk64, hcnt, htr⟩
    subst hcnt; dsimp only [Blocks.get_here]
    refine callFeSqr_ct x0 x1 x2 x3 _ fun y0 y1 y2 y3 => ?_
    refine CtPureStep.step (CtPureStep.step ?_); dsimp only [wpGen, Arg.val]
    refine ct_countdown_jnz hk1 hk64 (fun hk => ?_) (fun k' hk => ?_)
    · subst hk; dsimp only [wpGen, vals, Arg.val]
      refine hB _ m' _ ⟨hm', ?_⟩
      dsimp only [feSqrNBodyLeak] at htr
      simpa only [List.append_assoc] using htr
    · subst hk; dsimp only [wpGen, vals, Arg.val]
      refine hL (k' + 1) _ m' _ (by omega) ⟨hm', by omega, by omega,
        by rw [show BitVec.ofNat 64 (k' + 2) - 1 = BitVec.ofNat 64 (k' + 1) by
          rw [show k' + 2 = k' + 1 + 1 by omega, BitVec.ofNat_add]
          exact BitVec.add_sub_cancel _ _],
        ?_⟩
      dsimp only [feSqrNBodyLeak] at htr
      simpa only [List.append_assoc] using htr
  · intro _ L _ hL; dsimp only [wpGen, vals, Arg.val]
    exact hL n.toNat _ m tr₀ ⟨rfl, hn1, n.isLt, (BitVec.eq_of_toNat_eq (by simp)).symm, rfl⟩

public theorem feMulPt_ed_ct : ∀ args m tr Q X, feReadPtCtSpec feMulPtBodyLeak args m tr Q X →
    X25519.feMulPtProg.wpGen ObsSem.ct ed25519CtEnv args m tr Q X := by
  rintro ⟨pa, b0, b1, b2, b3, ⟨⟩⟩ m tr Q X hspec
  dsimp only [feReadPtCtSpec] at hspec; rcases hspec with ⟨as, R, has, hm, hQ⟩
  dsimp only [Func.wpGen, X25519.feMulPtProg]
  exact load4K_ct has hm fun a0 a1 a2 a3 => mul4x4RegK_ct a0 a1 a2 a3 b0 b1 b2 b3
    fun r0 r1 r2 r3 r4 r5 r6 r7 => callReduce512K_ct r0 r1 r2 r3 r4 r5 r6 r7 fun z0 z1 z2 z3 => by
      dsimp only [wpGen, vals, Arg.val]
      have h := hQ z0 z1 z2 z3; dsimp only [feMulPtBodyLeak] at h
      simpa only [List.append_assoc] using h

public theorem feAddPt_ed_ct : ∀ args m tr Q X, feReadPtCtSpec load4Leak args m tr Q X →
    X25519.feAddPtProg.wpGen ObsSem.ct ed25519CtEnv args m tr Q X := by
  rintro ⟨pa, b0, b1, b2, b3, ⟨⟩⟩ m tr Q X hspec
  dsimp only [feReadPtCtSpec] at hspec; rcases hspec with ⟨as, R, has, hm, hQ⟩
  dsimp only [Func.wpGen, X25519.feAddPtProg]
  exact load4K_ct has hm fun a0 a1 a2 a3 => add4K_ct a0 a1 a2 a3 b0 b1 b2 b3 fun s0 s1 s2 s3 _ =>
    condSubPK_ct s0 s1 s2 s3 fun r0 r1 r2 r3 => hQ r0 r1 r2 r3

public theorem feSubPt_ed_ct : ∀ args m tr Q X, feReadPtCtSpec load4Leak args m tr Q X →
    X25519.feSubPtProg.wpGen ObsSem.ct ed25519CtEnv args m tr Q X := by
  rintro ⟨pa, b0, b1, b2, b3, ⟨⟩⟩ m tr Q X hspec
  dsimp only [feReadPtCtSpec] at hspec; rcases hspec with ⟨as, R, has, hm, hQ⟩
  dsimp only [Func.wpGen, X25519.feSubPtProg]
  exact load4K_ct has hm fun a0 a1 a2 a3 => sub4K_ct a0 a1 a2 a3 b0 b1 b2 b3 fun d0 d1 d2 d3 w3 =>
    addImm4K_ct d0 d1 d2 d3 p0 p1 p2 p3 fun s0 s1 s2 s3 _ =>
    select4K_ct w3 s0 s1 s2 s3 d0 d1 d2 d3 fun r0 r1 r2 r3 => hQ r0 r1 r2 r3

public theorem feInv_ed_ct : ∀ args m tr Q X, feInvCtSpec args m tr Q X →
    X25519.feInvProg.wpGen ObsSem.ct ed25519CtEnv args m tr Q X := by
  rintro ⟨tmp, z0, z1, z2, z3, ⟨⟩⟩ m tr Q X hspec
  dsimp only [feInvCtSpec] at hspec; rcases hspec with ⟨tmp0, R, htmp0, hm, hQ⟩
  dsimp only [Func.wpGen, X25519.feInvProg]
  refine callFeSqr_ct _ _ _ _ _ fun _ _ _ _ => ?_
  refine callFeSqrN_ct _ _ _ _ _ (by decide) _ fun _ _ _ _ => ?_
  refine callFeMulK_ct htmp0 hm _ _ _ _ _ _ _ _ fun _ _ _ _ _ _ => ?_
  repeat (first | refine CtMemStep.step (by assumption) ?_ | refine CtEdStep.step ?_ | intro)
  rename_i r0 r1 r2 r3 mF hmF
  dsimp only [wpGen, vals, Arg.val]
  have hgoal := hQ r0 r1 r2 r3 _ mF rfl hmF
  dsimp only [feInvBodyLeak] at hgoal
  simpa only [show (2 : BitVec 64).toNat = 2 from rfl,
    show (5 : BitVec 64).toNat = 5 from rfl, show (10 : BitVec 64).toNat = 10 from rfl,
    show (20 : BitVec 64).toNat = 20 from rfl, show (50 : BitVec 64).toNat = 50 from rfl,
    show (100 : BitVec 64).toNat = 100 from rfl, List.append_assoc] using hgoal

/-- Constant-time trace soundness of `fe_pow252m3`. -/
public theorem fePow252m3_ct :
    ∀ args m tr Q X, fePow252m3CtSpec args m tr Q X →
      fePow252m3Prog.wpGen ObsSem.ct ed25519CtEnv args m tr Q X := by
  rintro ⟨tmp, x0, x1, x2, x3, ⟨⟩⟩ m tr Q X hspec
  dsimp only [fePow252m3CtSpec] at hspec; rcases hspec with ⟨tmp0, R, htmp0, hm, hQ⟩
  dsimp only [Func.wpGen, fePow252m3Prog]
  refine callFeSqr_ct _ _ _ _ _ fun _ _ _ _ => ?_
  refine callFeSqrN_ct _ _ _ _ _ (by decide) _ fun _ _ _ _ => ?_
  refine callFeMulK_ct htmp0 hm _ _ _ _ _ _ _ _ fun _ _ _ _ _ _ => ?_
  repeat (first | refine CtMemStep.step (by assumption) ?_ | refine CtEdStep.step ?_ | intro)
  rename_i r0 r1 r2 r3 mF hmF
  dsimp only [wpGen, vals, Arg.val]
  have hg := hQ r0 r1 r2 r3 [_, _, _, _] mF rfl hmF
  dsimp only [fePow252m3BodyLeak] at hg
  simpa only [show (2 : BitVec 64).toNat = 2 from rfl,
    show (5 : BitVec 64).toNat = 5 from rfl, show (10 : BitVec 64).toNat = 10 from rfl,
    show (20 : BitVec 64).toNat = 20 from rfl, show (50 : BitVec 64).toNat = 50 from rfl,
    show (100 : BitVec 64).toNat = 100 from rfl, List.append_assoc] using hg

private theorem edPointAddK_ct {rs Q X tmp tmp0 R m tr}
    (htmp0 : tmp0.length = 4) (hm : (array64 tmp tmp0 ⋆ R) m)
    (x1_0 x1_1 x1_2 x1_3 y1_0 y1_1 y1_2 y1_3 z1_0 z1_1 z1_2 z1_3 t1_0 t1_1 t1_2 t1_3
      x2_0 x2_1 x2_2 x2_3 y2_0 y2_1 y2_2 y2_3 z2_0 z2_1 z2_2 z2_3 t2_0 t2_1 t2_2 t2_3 : BitVec 64)
    {k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 →
      BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 →
      BitVec 64 → BitVec 64 → Expr Val (ContG LeakTrace) rs}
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
  refine callFeSubK_ct htmp0 hm _ _ _ _ _ _ _ _ fun _ _ _ _ _ _ => ?_
  repeat (first | refine CtMemStep.step (by assumption) ?_ | refine CtEdStep.step ?_ | intro)
  rename_i m18 hm18
  refine (congrArg (wpGen ObsSem.ct ed25519CtEnv Q X _ m18) ?_).mp
    (hk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m18 rfl hm18)
  dsimp only [edPointAddCoreLeak]
  simp only [List.append_assoc]

private theorem edPointDoubleK_ct {rs Q X tmp tmp0 R m tr}
    (htmp0 : tmp0.length = 4) (hm : (array64 tmp tmp0 ⋆ R) m)
    (x0 x1 x2 x3 y0 y1 y2 y3 z0 z1 z2 z3 : BitVec 64)
    {k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 →
      BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 →
      BitVec 64 → BitVec 64 → Expr Val (ContG LeakTrace) rs}
    (hk : ∀ rx0 rx1 rx2 rx3 ry0 ry1 ry2 ry3 rz0 rz1 rz2 rz3 rt0 rt1 rt2 rt3
      (tmp1 : List (BitVec 64)) m', tmp1.length = 4 → (array64 tmp tmp1 ⋆ R) m' →
      wpGen ObsSem.ct ed25519CtEnv Q X
        (k rx0 rx1 rx2 rx3 ry0 ry1 ry2 ry3 rz0 rz1 rz2 rz3 rt0 rt1 rt2 rt3)
        m' (tr ++ edPointDoubleCoreLeak tmp)) :
    wpGen ObsSem.ct ed25519CtEnv Q X
      (edPointDoubleK tmp x0 x1 x2 x3 y0 y1 y2 y3 z0 z1 z2 z3 k) m tr := by
  unfold edPointDoubleK
  refine callFeSqr_ct _ _ _ _ _ fun _ _ _ _ =>
    callFeSqr_ct _ _ _ _ _ fun _ _ _ _ =>
    callFeSqr_ct _ _ _ _ _ fun _ _ _ _ => ?_
  refine callFeAddK_ct htmp0 hm _ _ _ _ _ _ _ _ fun _ _ _ _ _ _ => ?_
  repeat (first | refine CtMemStep.step (by assumption) ?_ | refine CtEdStep.step ?_ | intro)
  rename_i m11 hm11
  refine (congrArg (wpGen ObsSem.ct ed25519CtEnv Q X _ m11) ?_).mp
    (hk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m11 rfl hm11)
  dsimp only [edPointDoubleCoreLeak]
  simp only [List.append_assoc]

private theorem edEncodePointK_ct {rs Q X out32 tmp0 R m tr}
    (htmp0 : tmp0.length = 4) (hm : (array64 out32 tmp0 ⋆ R) m)
    (px0 px1 px2 px3 py0 py1 py2 py3 pz0 pz1 pz2 pz3 : BitVec 64)
    {k : Expr Val (ContG LeakTrace) rs}
    (hk : ∀ out1 : List (BitVec 64), ∀ m', out1.length = 4 → (array64 out32 out1 ⋆ R) m' →
      wpGen ObsSem.ct ed25519CtEnv Q X k m' (tr ++ edEncodePointCoreLeak out32)) :
    wpGen ObsSem.ct ed25519CtEnv Q X
      (edEncodePointK out32 px0 px1 px2 px3 py0 py1 py2 py3 pz0 pz1 pz2 pz3 k) m tr := by
  unfold edEncodePointK
  refine callFeTmp4_ct "fe_inv" feInvBodyLeak pz0 pz1 pz2 pz3
    ⟨tmp0, R, htmp0, hm, fun _ _ _ _ tmp1 m' hl hm' => ⟨⟨tmp1, hl, hm'⟩, rfl⟩⟩ _
    fun zi0 zi1 zi2 zi3 tmp1 m1 hl1 hm1 => ?_
  refine callFeMulK_ct hl1 hm1 _ _ _ _ _ _ _ _ fun _ _ _ _ _ hm2 => ?_
  repeat (first | refine CtMemStep.step (by assumption) ?_ | refine CtEdStep.step ?_ | intro)
  rename_i m3 hm3
  refine store4K_ct rfl hm3 fun m4 hm4 => ?_
  refine (congrArg (wpGen ObsSem.ct ed25519CtEnv Q X _ m4) ?_).mp (hk _ m4 rfl hm4)
  dsimp only [edEncodePointCoreLeak, feInvCallLeak]
  simp only [List.append_assoc]

/-- Constant-time trace soundness of `ed25519_point_add`. -/
public theorem ed25519PointAdd_ct :
    ∀ args m tr Q X, edPointAddCtSpec args m tr Q X →
      ed25519PointAddProg.wpGen ObsSem.ct ed25519CtEnv args m tr Q X := by
  rintro ⟨out, p1, p2, ⟨⟩⟩ m tr Q X hspec
  dsimp only [edPointAddCtSpec] at hspec
  rcases hspec with ⟨out0, p1ws, p2ws, R, R1, R2, ho, h1, h2, hm, hm1, hm2, hQ⟩
  dsimp only [Func.wpGen, ed25519PointAddProg]
  refine load128K_ct h1 hm1 fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ?_
  refine load128K_ct h2 hm2 fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ?_
  obtain ⟨o0, o1, o2, o3, ho0, ho1, ho2, ho3, _, hsplit⟩ := array64_split_16 out out0 ho
  rw [hsplit] at hm
  refine edPointAddK_ct ho0 (R := array64 (out + 32#64) o1 ⋆ array64 (out + 64#64) o2 ⋆
      array64 (out + 96#64) o3 ⋆ R) (sep_ac (by ac_rfl) hm)
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    fun rx0 rx1 rx2 rx3 ry0 ry1 ry2 ry3 rz0 rz1 rz2 rz3 rt0 rt1 rt2 rt3 tmp1 m' ht1 hm' => ?_
  have hmRest : (array64 out (tmp1 ++ o1 ++ o2 ++ o3) ⋆ R) m' := by
    rw [← array64_join_16 out tmp1 o1 o2 o3 ht1 ho1 ho2]; exact sep_ac (by ac_rfl) hm'
  refine store128K_ct rx0 rx1 rx2 rx3 ry0 ry1 ry2 ry3 rz0 rz1 rz2 rz3 rt0 rt1 rt2 rt3 (R := R)
    (by simp [ht1, ho1, ho2, ho3]) hmRest fun out1 m'' hoOut hm'' => ?_
  dsimp only [wpGen, vals, Arg.val]
  have h := hQ out1 m'' hoOut hm''
  dsimp only [edPointAddBodyLeak] at h
  simpa only [List.append_assoc] using h

private theorem load96K_ct {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    {p : BitVec 64} {xs : List (BitVec 64)} {R : Mem 64 → Prop}
    {k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 →
         BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 →
         BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Expr Val (ContG LeakTrace) rs}
    (hxs : xs.length = 16) (hm : (array64 p xs ⋆ R) m)
    (hk : ∀ x0 x1 x2 x3 y0 y1 y2 y3 z0 z1 z2 z3,
      wpGen ObsSem.ct Γ Q X
        (k x0 x1 x2 x3 y0 y1 y2 y3 z0 z1 z2 z3) m
        (tr ++ load4Leak p ++ load4Leak (p + 32#64) ++ load4Leak (p + 64#64))) :
    wpGen ObsSem.ct Γ Q X
      (load4K p fun x0 x1 x2 x3 =>
        Expr.let_ (op2 (OpCode.add i64) (Arg.var p) (Arg.imm 32)) fun py =>
          load4K py.fst fun y0 y1 y2 y3 =>
            Expr.let_ (op2 (OpCode.add i64) (Arg.var p) (Arg.imm 64)) fun pz =>
              load4K pz.fst fun z0 z1 z2 z3 =>
                k x0 x1 x2 x3 y0 y1 y2 y3 z0 z1 z2 z3) m tr := by
  obtain ⟨x0s, x1s, x2s, x3s, h0, h1, h2, _, _, hsplit⟩ := array64_split_16 p xs hxs
  rw [hsplit] at hm
  refine load4K_ct h0 (R := array64 (p + 32#64) x1s ⋆ array64 (p + 64#64) x2s ⋆
      array64 (p + 96#64) x3s ⋆ R) (sep_ac (by ac_rfl) hm) fun x0 x1 x2 x3 => ?_
  refine wpGen_ct_add_off 32#64 ?_; dsimp only
  refine load4K_ct h1 (R := array64 p x0s ⋆ array64 (p + 64#64) x2s ⋆
      array64 (p + 96#64) x3s ⋆ R) (sep_ac (by ac_rfl) hm) fun y0 y1 y2 y3 => ?_
  refine wpGen_ct_add_off 64#64 ?_; dsimp only
  refine load4K_ct h2 (R := array64 p x0s ⋆ array64 (p + 32#64) x1s ⋆
      array64 (p + 96#64) x3s ⋆ R) (sep_ac (by ac_rfl) hm) fun z0 z1 z2 z3 => ?_
  exact hk x0 x1 x2 x3 y0 y1 y2 y3 z0 z1 z2 z3

/-- Constant-time trace soundness of `ed25519_point_double`. -/
public theorem ed25519PointDouble_ct :
    ∀ args m tr Q X, edPointDoubleCtSpec args m tr Q X →
      ed25519PointDoubleProg.wpGen ObsSem.ct ed25519CtEnv args m tr Q X := by
  rintro ⟨out, p1, ⟨⟩⟩ m tr Q X hspec
  dsimp only [edPointDoubleCtSpec] at hspec
  rcases hspec with ⟨out0, p1ws, R, R1, ho, h1, hm, hm1, hQ⟩
  dsimp only [Func.wpGen, ed25519PointDoubleProg]
  refine load96K_ct h1 hm1 fun _ _ _ _ _ _ _ _ _ _ _ _ => ?_
  obtain ⟨o0, o1, o2, o3, ho0, ho1, ho2, ho3, _, hsplit⟩ := array64_split_16 out out0 ho
  rw [hsplit] at hm
  refine edPointDoubleK_ct ho0 (R := array64 (out + 32#64) o1 ⋆ array64 (out + 64#64) o2 ⋆
      array64 (out + 96#64) o3 ⋆ R) (sep_ac (by ac_rfl) hm) _ _ _ _ _ _ _ _ _ _ _ _
    fun rx0 rx1 rx2 rx3 ry0 ry1 ry2 ry3 rz0 rz1 rz2 rz3 rt0 rt1 rt2 rt3 tmp1 m' ht1 hm' => ?_
  have hmRest : (array64 out (tmp1 ++ o1 ++ o2 ++ o3) ⋆ R) m' := by
    rw [← array64_join_16 out tmp1 o1 o2 o3 ht1 ho1 ho2]; exact sep_ac (by ac_rfl) hm'
  refine store128K_ct rx0 rx1 rx2 rx3 ry0 ry1 ry2 ry3 rz0 rz1 rz2 rz3 rt0 rt1 rt2 rt3 (R := R)
    (by simp [ht1, ho1, ho2, ho3]) hmRest fun out1 m'' hoOut hm'' => ?_
  dsimp only [wpGen, vals, Arg.val]
  have h := hQ out1 m'' hoOut hm''
  dsimp only [edPointDoubleBodyLeak] at h
  simpa only [List.append_assoc] using h

/-- Constant-time trace soundness of `ed25519_encode_point`. -/
public theorem ed25519EncodePoint_ct :
    ∀ args m tr Q X, edEncodePointCtSpec args m tr Q X →
      ed25519EncodePointProg.wpGen ObsSem.ct ed25519CtEnv args m tr Q X := by
  rintro ⟨out32, p1, ⟨⟩⟩ m tr Q X hspec
  dsimp only [edEncodePointCtSpec] at hspec
  rcases hspec with ⟨out0, p1ws, R, R1, ho, h1, hm, hm1, hQ⟩
  dsimp only [Func.wpGen, ed25519EncodePointProg]
  refine load96K_ct h1 hm1 fun _ _ _ _ _ _ _ _ _ _ _ _ => ?_
  refine edEncodePointK_ct ho hm _ _ _ _ _ _ _ _ _ _ _ _ fun out1 m' ho1 hm' => ?_
  dsimp only [wpGen, vals, Arg.val]
  have h := hQ out1 m' ho1 hm'
  dsimp only [edEncodePointBodyLeak] at h
  simpa only [List.append_assoc] using h

/-- Constant-time trace soundness of `ed25519_point_decode`. -/
public theorem ed25519PointDecode_ct :
    ∀ args m tr Q X, edPointDecodeCtSpec args m tr Q X →
      ed25519PointDecodeProg.wpGen ObsSem.ct ed25519CtEnv args m tr Q X := by
  rintro ⟨out128, pin, ⟨⟩⟩ m tr Q X hspec
  dsimp only [edPointDecodeCtSpec] at hspec
  rcases hspec with ⟨out0, inWs, R, R1, ho, hin, hm, hm1, hQ⟩
  dsimp only [Func.wpGen, ed25519PointDecodeProg]
  refine load4K_ct hin hm1 fun _ _ _ _ => ?_
  refine CtPureStep.step ?_; refine CtPureStep.step ?_
  repeat (first | refine CtPureStep.step ?_ | intro)
  refine select4K_ct _ _ _ _ _ _ _ _ _ fun _ _ _ _ => ?_
  repeat (first | refine CtMemStep.step (by assumption) ?_ | refine CtEdStep.step ?_ | intro)
  obtain ⟨o0, o1, o2, o3, ho0, ho1, ho2, ho3, _, hsplit⟩ := array64_split_16 out128 out0 ho
  rw [hsplit] at hm
  unfold edDecodeXCoreK
  refine callFeSqr_ct _ _ _ _ _ fun _ _ _ _ => ?_
  refine callFeSubK_ct ho0 (R := array64 (out128 + 32#64) o1 ⋆ array64 (out128 + 64#64) o2 ⋆
      array64 (out128 + 96#64) o3 ⋆ R) (sep_ac (by ac_rfl) hm) _ _ _ _ _ _ _ _ fun _ _ _ _ _ _ => ?_
  repeat (first | refine CtMemStep.step (by assumption) ?_ | refine CtEdStep.step ?_ | intro)
  refine callFeTmp4_ct "fe_pow252m3" fePow252m3BodyLeak _ _ _ _
    ⟨_, _, rfl, (by assumption), fun _ _ _ _ tmp1 m' hl hm' => ⟨⟨tmp1, hl, hm'⟩, rfl⟩⟩ _
    fun _ _ _ _ tmp8 m8 hl8 hm8 => ?_
  refine callFeMulK_ct hl8 hm8 _ _ _ _ _ _ _ _ fun _ _ _ _ _ _ => ?_
  repeat (first | refine CtMemStep.step (by assumption) ?_ | refine CtEdStep.step ?_ | intro)
  rename_i m14 hm14 okAll fx0 fx1 fx2 fx3 fy0 fy1 fy2 fy3 ft0 ft1 ft2 ft3
  have ⟨tmp14, htmp14, hm14'⟩ :
      ∃ tmp14 : List (BitVec 64), tmp14.length = 4 ∧
        (array64 out128 tmp14 ⋆ (array64 (out128 + 32#64) o1 ⋆
          array64 (out128 + 64#64) o2 ⋆ array64 (out128 + 96#64) o3 ⋆ R)) m14 :=
    ⟨_, rfl, hm14⟩
  have hmRest : (array64 out128 (tmp14 ++ o1 ++ o2 ++ o3) ⋆ R) m14 := by
    rw [← array64_join_16 out128 tmp14 o1 o2 o3 htmp14 ho1 ho2]; exact sep_ac (by ac_rfl) hm14'
  refine store128K_ct fx0 fx1 fx2 fx3 fy0 fy1 fy2 fy3 _ _ _ _ ft0 ft1 ft2 ft3 (R := R)
    (by simp [htmp14, ho1, ho2, ho3]) hmRest fun out1 m' hoOut hm' => ?_
  dsimp only [wpGen, vals, Arg.val]
  refine (congrArg (Q (okAll, ()) m') ?_).mpr (hQ okAll out1 m' hoOut hm')
  dsimp only [edPointDecodeBodyLeak, edDecodeXCoreLeak, fePow252m3CallLeak]
  simp only [List.append_assoc]

/-- Constant-time trace soundness of `ed25519_scalarmult`. -/
public theorem ed25519Scalarmult_ct :
    ∀ args m tr Q X, edScalarmultCtSpec args m tr Q X →
      ed25519ScalarmultProg.wpGen ObsSem.ct ed25519CtEnv args m tr Q X := by
  rintro ⟨out, pscalar, pt, ⟨⟩⟩ m tr₀ Q X hspec
  dsimp only [edScalarmultCtSpec] at hspec
  rcases hspec with ⟨out0, ks, pt0, R, Rps, ho, hks, hpt, hm, hmps, hQ⟩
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
    subst htr1; dsimp only [Blocks.get_here]
    refine store128K_ct rx0 rx1 rx2 rx3 ry0 ry1 ry2 ry3 rz0 rz1 rz2 rz3 rt0 rt1 rt2 rt3
      (R := array64 pt pt0 ⋆ R) hoL hm1 fun out1 m2 ho1 hm2 => ?_
    dsimp only [wpGen, vals, Arg.val]
    have h := hQ out1 m2 ho1 (sep_ac (by ac_rfl) hm2)
    dsimp only [targetTr, trInit, edScalarmultBodyLeak] at h ⊢
    simpa only [List.append_assoc] using h
  · intro B L n ⟨x0, x1, x2, x3, y0, y1, y2, y3, z0, z1, z2, z3, t0, t1, t2, t3, rem, ⟨⟩⟩
      m1 tr1 hB hL ⟨hn1, hn256, hrem, ⟨outL, hoL, hm1⟩, htr1⟩
    subst hrem; dsimp only [Blocks.get_here]
    refine CtPureStep.step ?_
    refine store128K_ct x0 x1 x2 x3 y0 y1 y2 y3 z0 z1 z2 z3 t0 t1 t2 t3
      (R := array64 pt pt0 ⋆ R) hoL hm1 fun outA m2 hoA hm2 => ?_
    dsimp only [wpGen, vals, Arg.val]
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
    dsimp only [wpGen, vals, Arg.val]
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
    refine extractBit4K_ct _ _ _ _ _ fun _ => ?_
    repeat (first | refine CtMemStep.step (by assumption) ?_ | refine CtEdStep.step ?_ | intro)
    dsimp only [wpGen, Arg.val]
    refine ct_countdown_jnz hn1 (by omega) (fun hn => ?_) (fun k' hn => ?_)
    · subst hn; dsimp only [wpGen, vals, Arg.val]
      refine hB _ m4 _ ⟨⟨outP, hoP, hm4⟩, ?_⟩
      dsimp only [edScalarmultLoopLeak, edScalarmultStepLeak] at htr1
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using htr1
    · subst hn; dsimp only [wpGen, vals, Arg.val]
      refine hL (k' + 1) _ m4 _ (by omega) ⟨by omega, by omega,
        by rw [show BitVec.ofNat 64 (k' + 2) - 1 = BitVec.ofNat 64 (k' + 1) by
          rw [show k' + 2 = k' + 1 + 1 by omega, BitVec.ofNat_add]
          exact BitVec.add_sub_cancel _ _],
        ⟨outP, hoP, hm4⟩, ?_⟩
      dsimp only [edScalarmultLoopLeak, edScalarmultStepLeak] at htr1
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using htr1
  · intro _ L _ hL; dsimp only [wpGen, vals, Arg.val]
    exact hL 256 _ m trInit ⟨by decide, by decide, rfl, ⟨out0, ho, sep_ac (by ac_rfl) hm⟩, rfl⟩

/-- Constant-time trace soundness of `ed25519_scalarmult_base_raw`. -/
public theorem ed25519ScalarmultBaseRaw_ct :
    ∀ args m tr Q X, edScalarmultBaseRawCtSpec args m tr Q X →
      ed25519ScalarmultBaseRawProg.wpGen ObsSem.ct ed25519CtEnv args m tr Q X := by
  rintro ⟨out32, _, _, _, _, ⟨⟩⟩ m tr₀ Q X hspec
  dsimp only [edScalarmultBaseRawCtSpec] at hspec; rcases hspec with ⟨out0, R, ho, hm, hQ⟩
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
    subst htr1; dsimp only [Blocks.get_here]
    refine edEncodePointK_ct hoL hm1 rx0 rx1 rx2 rx3 ry0 ry1 ry2 ry3 rz0 rz1 rz2 rz3
      fun out1 m2 ho1 hm2 => ?_
    dsimp only [wpGen, vals, Arg.val]
    have h := hQ out1 m2 ho1 hm2
    dsimp only [targetTr, edScalarmultBaseRawBodyLeak] at h ⊢
    simpa only [List.append_assoc] using h
  · intro B L n ⟨x0, x1, x2, x3, y0, y1, y2, y3, z0, z1, z2, z3, _, _, _, _, rem, ⟨⟩⟩
      m1 tr1 hB hL ⟨hn1, hn256, hrem, ⟨outL, hoL, hm1⟩, htr1⟩
    subst hrem; dsimp only [Blocks.get_here]
    refine CtPureStep.step ?_
    refine edPointDoubleK_ct hoL hm1 x0 x1 x2 x3 y0 y1 y2 y3 z0 z1 z2 z3
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ tmp2 m2 htmp2 hm2 => ?_
    repeat (first | refine CtMemStep.step (by assumption) ?_ | refine CtEdStep.step ?_ | intro)
    refine edPointAddK_ct htmp2 hm2
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ tmp3 m3 htmp3 hm3 => ?_
    refine extractBit4K_ct _ _ _ _ _ fun _ => ?_
    repeat (first | refine CtMemStep.step (by assumption) ?_ | refine CtEdStep.step ?_ | intro)
    dsimp only [wpGen, Arg.val]
    refine ct_countdown_jnz hn1 (by omega) (fun hn => ?_) (fun k' hn => ?_)
    · subst hn; dsimp only [wpGen, vals, Arg.val]
      refine hB _ m3 _ ⟨⟨tmp3, htmp3, hm3⟩, ?_⟩
      dsimp only [edScalarmultBaseRawLoopLeak, edScalarmultBaseRawStepLeak] at htr1
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using htr1
    · subst hn; dsimp only [wpGen, vals, Arg.val]
      refine hL (k' + 1) _ m3 _ (by omega) ⟨by omega, by omega,
        by rw [show BitVec.ofNat 64 (k' + 2) - 1 = BitVec.ofNat 64 (k' + 1) by
          rw [show k' + 2 = k' + 1 + 1 by omega, BitVec.ofNat_add]
          exact BitVec.add_sub_cancel _ _],
        ⟨tmp3, htmp3, hm3⟩, ?_⟩
      dsimp only [edScalarmultBaseRawLoopLeak, edScalarmultBaseRawStepLeak] at htr1
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using htr1
  · intro _ L _ hL; dsimp only [wpGen, vals, Arg.val]
    exact hL 256 _ m tr₀ ⟨by decide, by decide, rfl, ⟨out0, ho, hm⟩, rfl⟩

private theorem callScalarmultBaseRaw_ct {Q : PostG LeakTrace []} {X : XPostG LeakTrace}
    {m : Mem 64} {tr : LeakTrace} {out32 pscalar : BitVec 64} {out0 : List (BitVec 64)}
    {R : Mem 64 → Prop}
    (k0 k1 k2 k3 : BitVec 64) (ho : out0.length = 4) (hm : (array64 out32 out0 ⋆ R) m)
    (hQ : ∀ out1 : List (BitVec 64), ∀ m', out1.length = 4 → (array64 out32 out1 ⋆ R) m' →
      Q () m' (tr ++ edScalarmultBaseBodyLeak out32 pscalar)) :
    wpGen ObsSem.ct ed25519CtEnv Q X
      (.call "ed25519_scalarmult_base_raw" (as := [i64, i64, i64, i64, i64]) (bs := [])
        (.var out32, .var k0, .var k1, .var k2, .var k3, ()) fun _ => .ret ())
      m (tr ++ load4Leak pscalar) := by
  dsimp only [wpGen, vals, Arg.val]
  exact ⟨fun _ m' tr' =>
      (∃ out1 : List (BitVec 64), out1.length = 4 ∧ (array64 out32 out1 ⋆ R) m') ∧
      tr' = ((tr ++ load4Leak pscalar) ++ [.call "ed25519_scalarmult_base_raw"]) ++
        edScalarmultBaseRawBodyLeak out32,
    fun _ _ _ _ _ => False,
    ⟨out0, R, ho, hm, fun out1 m' ho1 hm' => ⟨⟨out1, ho1, hm'⟩, rfl⟩⟩,
    fun ⟨⟩ m' _ ⟨⟨out1, ho1, hm'⟩, htr⟩ => by
      rw [htr]
      have h := hQ out1 m' ho1 hm'
      dsimp only [edScalarmultBaseBodyLeak] at h
      simpa only [List.append_assoc] using h,
    fun _ _ _ _ _ hx => nomatch hx⟩

/-- Constant-time trace soundness of `ed25519_scalarmult_base` and `ed25519_derive_pubkey`. -/
public theorem ed25519ScalarmultBase_ct :
    ∀ args m tr Q X, edScalarmultBaseCtSpec args m tr Q X →
      ed25519ScalarmultBaseProg.wpGen ObsSem.ct ed25519CtEnv args m tr Q X := by
  rintro ⟨out32, pscalar, ⟨⟩⟩ m tr Q X hspec
  dsimp only [edScalarmultBaseCtSpec] at hspec
  rcases hspec with ⟨out0, ks, R, Rps, ho, hks, hm, hmps, hQ⟩
  dsimp only [Func.wpGen, ed25519ScalarmultBaseProg]
  exact load4K_ct hks hmps fun k0 k1 k2 k3 => callScalarmultBaseRaw_ct k0 k1 k2 k3 ho hm hQ

public theorem ed25519DerivePubkey_ct :
    ∀ args m tr Q X, edScalarmultBaseCtSpec args m tr Q X →
      ed25519DerivePubkeyProg.wpGen ObsSem.ct ed25519CtEnv args m tr Q X := by
  rintro ⟨out32, pscalar, ⟨⟩⟩ m tr Q X hspec
  dsimp only [edScalarmultBaseCtSpec] at hspec
  rcases hspec with ⟨out0, ks, R, Rps, ho, hks, hm, hmps, hQ⟩
  dsimp only [Func.wpGen, ed25519DerivePubkeyProg]
  exact load4K_ct hks hmps fun s0 s1 s2 s3 => clampScalar4K_ct s0 s1 s2 s3 fun k0 k1 k2 k3 =>
    callScalarmultBaseRaw_ct k0 k1 k2 k3 ho hm hQ

/-- Constant-time trace soundness of `ed25519_scalar_reduce` and `ed25519_scalar_muladd`. -/
public theorem ed25519ScalarReduce_ct :
    ∀ args m tr Q X, edScalarReduceCtSpec args m tr Q X →
      ed25519ScalarReduceProg.wpGen ObsSem.ct ed25519CtEnv args m tr Q X := by
  rintro ⟨out32, pin, ⟨⟩⟩ m tr Q X hspec
  dsimp only [edScalarReduceCtSpec] at hspec
  rcases hspec with ⟨out0, ins, R, R1, ho, hin, hm, hmin, hQ⟩
  dsimp only [Func.wpGen, ed25519ScalarReduceProg]
  obtain ⟨lo, hi, hlo, hhi, hcat, hsp⟩ := array64_split_4_4 pin ins hin
  rw [hsp] at hmin
  refine load4K_ct hlo (R := array64 (pin + 32#64) hi ⋆ R1) (sep_ac (by ac_rfl) hmin)
    fun _ _ _ _ => ?_
  refine wpGen_ct_add_off (BitVec.ofNat 64 (4 * 8)) ?_
  refine load4K_ct hhi (R := array64 pin lo ⋆ R1) (sep_ac (by ac_rfl) hmin) fun _ _ _ _ => ?_
  refine edScalarReduce8K_ct _ _ _ _ _ _ _ _ fun r0 r1 r2 r3 => ?_
  refine store4K_ct ho hm fun m' hm' => ?_
  dsimp only [wpGen, vals, Arg.val]
  have h := hQ [r0, r1, r2, r3] m' rfl hm'
  dsimp only [edScalarReduceBodyLeak] at h
  simpa only [List.append_assoc] using h

public theorem ed25519ScalarMuladd_ct :
    ∀ args m tr Q X, edScalarMuladdCtSpec args m tr Q X →
      ed25519ScalarMuladdProg.wpGen ObsSem.ct ed25519CtEnv args m tr Q X := by
  rintro ⟨out32, pa, pb, pc, ⟨⟩⟩ m tr Q X hspec
  dsimp only [edScalarMuladdCtSpec] at hspec
  rcases hspec with ⟨out0, as, bs, cs, R, Ra, Rb, Rc,
    ho, ha, hb, hc, hm, hma, hmb, hmc, hQ⟩
  dsimp only [Func.wpGen, ed25519ScalarMuladdProg]
  refine load4K_ct ha hma fun _ _ _ _ => load4K_ct hb hmb fun _ _ _ _ =>
    load4K_ct hc hmc fun _ _ _ _ => ?_
  refine mul4x4RegK_ct _ _ _ _ _ _ _ _ fun _ _ _ _ _ _ _ _ =>
    add4K_ct _ _ _ _ _ _ _ _ fun _ _ _ _ _ => ?_
  repeat (first | refine CtPureStep.step ?_ | intro)
  refine edScalarReduce8K_ct _ _ _ _ _ _ _ _ fun r0 r1 r2 r3 => ?_
  refine store4K_ct ho hm fun m' hm' => ?_
  dsimp only [wpGen, vals, Arg.val]
  have h := hQ [r0, r1, r2, r3] m' rfl hm'
  dsimp only [edScalarMuladdBodyLeak] at h
  simpa only [List.append_assoc] using h

/-- Full DOIT `Func.IsCT`, two-run `ct_noninterference`, and conjoined `wp_and_ct` for
`ed25519_scalarmult`, `ed25519_scalarmult_base`, and `ed25519_derive_pubkey`. -/
public theorem ed25519Scalarmult_isCT :
    Func.IsCT ed25519CtEnv ed25519ScalarmultProg
      (fun pub _ => (pub.out, pub.pscalar, pub.pt, ()))
      (fun _ sec => sec.m) edScalarmultValid
      (fun pub => edScalarmultBodyLeak pub.out pub.pscalar pub.pt) := by
  rintro ⟨out, pscalar, pt⟩ ⟨ks, P, out0, R, m⟩ tr₀ hv
  dsimp only [edScalarmultValid] at hv; dsimp only at hv ⊢
  rcases hv with ⟨hks, hbP, hout0, hm⟩
  obtain ⟨ptWs, hptLen, _, hptAt⟩ := eq_At_to_array64_16 (p := pt) (extPointBytes_length P)
  rw [extPointBytes_to_pointMemAt hbP] at hptAt; rw [hptAt] at hm
  have hmA : (array64 out out0 ⋆ array64 pt ptWs ⋆ (array64 pscalar ks ⋆ R)) m :=
    sep_ac (by ac_rfl) hm
  have hmB : (array64 pscalar ks ⋆ (array64 out out0 ⋆ array64 pt ptWs ⋆ R)) m :=
    sep_ac (by ac_rfl) hm
  refine ed25519Scalarmult_ct (out, pscalar, pt, ()) m tr₀ _ _ ?_
  dsimp only [edScalarmultCtSpec]
  exact ⟨out0, ks, ptWs, array64 pscalar ks ⋆ R, array64 out out0 ⋆ array64 pt ptWs ⋆ R,
    hout0, hks, hptLen, hmA, hmB, fun _ _ _ _ => rfl⟩

public theorem ed25519Scalarmult_ct_noninterference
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

public theorem ed25519Scalarmult_wp_and_ct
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

private theorem edBase_isCT_of {f : Func [i64, i64] []}
    (hf : ∀ args m tr Q X, edScalarmultBaseCtSpec args m tr Q X →
      f.wpGen ObsSem.ct ed25519CtEnv args m tr Q X) :
    Func.IsCT ed25519CtEnv f
      (fun pub _ => (pub.out, pub.pscalar, ())) (fun _ sec => sec.m)
      edBaseValid (fun pub => edScalarmultBaseBodyLeak pub.out pub.pscalar) := by
  rintro ⟨out, pscalar⟩ ⟨ks, out0, R, m⟩ tr₀ ⟨hks, hout0, hm⟩
  refine hf (out, pscalar, ()) m tr₀ _ _ ?_
  dsimp only [edScalarmultBaseCtSpec]
  exact ⟨out0, ks, array64 pscalar ks ⋆ R, array64 out out0 ⋆ R, hout0, hks,
    sep_ac (by ac_rfl) hm, sep_ac (by ac_rfl) hm, fun _ _ _ _ => rfl⟩

public theorem ed25519ScalarmultBase_isCT :
    Func.IsCT ed25519CtEnv ed25519ScalarmultBaseProg
      (fun pub _ => (pub.out, pub.pscalar, ())) (fun _ sec => sec.m)
      edBaseValid (fun pub => edScalarmultBaseBodyLeak pub.out pub.pscalar) :=
  edBase_isCT_of ed25519ScalarmultBase_ct

public theorem ed25519DerivePubkey_isCT :
    Func.IsCT ed25519CtEnv ed25519DerivePubkeyProg
      (fun pub _ => (pub.out, pub.pscalar, ())) (fun _ sec => sec.m)
      edBaseValid (fun pub => edScalarmultBaseBodyLeak pub.out pub.pscalar) :=
  edBase_isCT_of ed25519DerivePubkey_ct

public theorem ed25519ScalarmultBase_ct_noninterference (pub : EdBasePub) (s₁ s₂ : EdBaseSec)
    (h1 : edBaseValid pub s₁) (h2 : edBaseValid pub s₂) :
    ∃ L : LeakTrace,
      ed25519ScalarmultBaseProg.wpGen ObsSem.ct ed25519CtEnv (pub.out, pub.pscalar, ()) s₁.m
        [] (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) ∧
      ed25519ScalarmultBaseProg.wpGen ObsSem.ct ed25519CtEnv (pub.out, pub.pscalar, ()) s₂.m
        [] (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) :=
  Func.ct_noninterference ed25519ScalarmultBase_isCT h1 h2

public theorem ed25519DerivePubkey_ct_noninterference (pub : EdBasePub) (s₁ s₂ : EdBaseSec)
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
  dsimp only [Func.wpGen, wrap2BufCheckK]; refine CtPureStep.step ?_
  refine wpGen_ct_jnz _ _ _ (fun hc => ?_) (fun hc => by
    have hc0 : l0 ≠ BitVec.ofNat 64 req0 := of_decide_eq_false hc
    dsimp only [wpGen, vals, Arg.val, bytes2CheckLeak]; simp [hc0])
  have hc0 : l0 = BitVec.ofNat 64 req0 := of_decide_eq_true hc
  refine CtPureStep.step ?_
  refine wpGen_ct_jnz _ _ _ (fun ho => ?_) (fun ho => by
    have hco : lOut ≠ BitVec.ofNat 64 reqOut := of_decide_eq_false ho
    dsimp only [wpGen, vals, Arg.val, bytes2CheckLeak]; simp [hc0, hco])
  have hco : lOut = BitVec.ofNat 64 reqOut := of_decide_eq_true ho
  dsimp only [wpGen, vals, Arg.val]
  refine ⟨fun _ _ tr => tr = tr₀ ++ bytes2CheckLeak callee req0 reqOut l0 lOut (bodyLeak pout p0),
    fun _ _ _ _ _ => False,
    (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using hcall hc0 hco),
    fun ⟨⟩ _ _ htr => htr, fun _ _ _ _ _ hx => nomatch hx⟩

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
  dsimp only [Func.wpGen, wrap3BufCheckK]; refine CtPureStep.step ?_
  refine wpGen_ct_jnz _ _ _ (fun hc0b => ?_) (fun hc0b => by
    have hc0 : l0 ≠ BitVec.ofNat 64 req0 := of_decide_eq_false hc0b
    dsimp only [wpGen, vals, Arg.val, bytes3CheckLeak]; simp [hc0])
  have hc0 : l0 = BitVec.ofNat 64 req0 := of_decide_eq_true hc0b
  refine CtPureStep.step ?_
  refine wpGen_ct_jnz _ _ _ (fun hc1b => ?_) (fun hc1b => by
    have hc1 : l1 ≠ BitVec.ofNat 64 req1 := of_decide_eq_false hc1b
    dsimp only [wpGen, vals, Arg.val, bytes3CheckLeak]; simp [hc0, hc1])
  have hc1 : l1 = BitVec.ofNat 64 req1 := of_decide_eq_true hc1b
  refine CtPureStep.step ?_
  refine wpGen_ct_jnz _ _ _ (fun hcob => ?_) (fun hcob => by
    have hco : lOut ≠ BitVec.ofNat 64 reqOut := of_decide_eq_false hcob
    dsimp only [wpGen, vals, Arg.val, bytes3CheckLeak]; simp [hc0, hc1, hco])
  have hco : lOut = BitVec.ofNat 64 reqOut := of_decide_eq_true hcob
  dsimp only [wpGen, vals, Arg.val]
  refine ⟨fun _ _ tr => tr = tr₀ ++ bytes3CheckLeak callee req0 req1 reqOut l0 l1 lOut
      (bodyLeak pout p0 p1), fun _ _ _ _ _ => False,
    (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using hcall hc0 hc1 hco),
    fun ⟨⟩ _ _ htr => htr, fun _ _ _ _ _ hx => nomatch hx⟩

private theorem edBaseBytes_ct_of (callee : Sym)
    (hEnv : ∀ args m tr Q X, edScalarmultBaseCtSpec args m tr Q X →
      ed25519CtEnv.call callee [i64, i64] [] args m tr Q X)
    {in0Bs out0Bs : List UInt8} (h0 : in0Bs.length = 32) (hOut : out0Bs.length = 32)
    {R : Mem 64 → Prop} {p0 p1 pout : BitVec 64} {m : Mem 64}
    (hm : (Eq (in0Bs.At p0) ⋆ Eq (out0Bs.At pout) ⋆ R) m) (l1 : BitVec 64) (tr₀ : LeakTrace) :
    (wrap2BufCheckK 32 32 callee).wpGen ObsSem.ct ed25519CtEnv
      (p0, BitVec.ofNat 64 in0Bs.length, p1, l1, pout, BitVec.ofNat 64 out0Bs.length, ()) m tr₀
      (fun _ _ tr => tr = tr₀ ++ bytes2CheckLeak callee 32 32
        (BitVec.ofNat 64 in0Bs.length) (BitVec.ofNat 64 out0Bs.length)
        (edScalarmultBaseBodyLeak pout p0))
      (fun _ _ _ _ _ => False) := by
  refine wrap2BufCheckK_ct 32 32 callee edScalarmultBaseBodyLeak p0 p1 pout _ l1 _ m tr₀
    fun _ _ => hEnv _ _ _ _ _ ?_
  obtain ⟨ks, hks, _, _, hksAt⟩ := bytes32_4words_of_At (p := p0) h0
  obtain ⟨out0, hout, _, _, houtAt⟩ := bytes32_4words_of_At (p := pout) hOut
  rw [hksAt, houtAt] at hm
  dsimp only [edScalarmultBaseCtSpec]
  exact ⟨out0, ks, array64 p0 ks ⋆ R, array64 pout out0 ⋆ R, hout, hks,
    sep_ac (by ac_rfl) hm, sep_ac (by ac_rfl) hm, fun _ _ _ _ => by
      dsimp only [bytes2CheckLeak]
      simp [h0, hOut, List.append_assoc]⟩

/-- Constant-time trace determinism of all 9 6-arg C ABI `*_bytes` entry points
(`ObsSem.ct`, trace depends only on public buffer pointers & public lengths). -/
public theorem ed25519ScalarmultBaseBytes_ct {in0Bs out0Bs : List UInt8}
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
      (fun _ _ _ _ _ => False) :=
  edBaseBytes_ct_of "ed25519_scalarmult_base" (fun _ _ _ _ _ h => h) h0 hOut hm l1 tr₀

public theorem ed25519DerivePubkeyBytes_ct {in0Bs out0Bs : List UInt8}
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
      (fun _ _ _ _ _ => False) :=
  edBaseBytes_ct_of "ed25519_derive_pubkey" (fun _ _ _ _ _ h => h) h0 hOut hm l1 tr₀

public theorem ed25519ScalarReduceBytes_ct {in0Bs out0Bs : List UInt8}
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
    (by dsimp only; exact sep_ac (by ac_rfl) hm),
    (by dsimp only; exact sep_ac (by ac_rfl) hm), fun _ _ _ _ => by
      dsimp only [bytes2CheckLeak]
      simp [h0, hOut, List.append_assoc]⟩

public theorem ed25519PointDoubleBytes_ct {in0Bs out0Bs : List UInt8}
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
    (by dsimp only; exact sep_ac (by ac_rfl) hm),
    (by dsimp only; exact sep_ac (by ac_rfl) hm), fun _ _ _ _ => by
      dsimp only [bytes2CheckLeak]
      simp [h0, hOut, List.append_assoc]⟩

public theorem ed25519EncodePointBytes_ct {in0Bs out0Bs : List UInt8}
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
    (by dsimp only; exact sep_ac (by ac_rfl) hm),
    (by dsimp only; exact sep_ac (by ac_rfl) hm), fun _ _ _ _ => by
      dsimp only [bytes2CheckLeak]
      simp [h0, hOut, List.append_assoc]⟩

public theorem ed25519PointAddBytes_ct {in0Bs in1Bs out0Bs : List UInt8}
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
    (by dsimp only; exact sep_ac (by ac_rfl) hm),
    (by dsimp only; exact sep_ac (by ac_rfl) hm),
    (by dsimp only; exact sep_ac (by ac_rfl) hm), fun _ _ _ _ => by
      dsimp only [bytes3CheckLeak]
      simp [h0, h1, hOut, List.append_assoc]⟩

public theorem ed25519ScalarmultBytes_ct {in0Bs in1Bs out0Bs : List UInt8}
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
    hout, hks, hpt, (by dsimp only; exact sep_ac (by ac_rfl) hm),
    (by dsimp only; exact sep_ac (by ac_rfl) hm), fun _ _ _ _ => by
      dsimp only [bytes3CheckLeak]
      simp [h0, h1, hOut, List.append_assoc]⟩

public theorem ed25519PointDecodeBytes_ct {in0Bs out0Bs : List UInt8}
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
  dsimp only [Func.wpGen, ed25519PointDecodeBytesProg]; refine CtPureStep.step ?_
  refine wpGen_ct_jnz _ _ _ (fun hc0b => ?_) (fun hc0b => by simp [h0] at hc0b)
  refine CtPureStep.step ?_
  refine wpGen_ct_jnz _ _ _ (fun hcob => ?_) (fun hcob => by simp [hOut] at hcob)
  dsimp only [wpGen, vals, Arg.val]
  obtain ⟨inWs, hin, _, _, hinAt⟩ := bytes32_4words_of_At (p := p0) h0
  obtain ⟨out0, hout, _, houtAt⟩ := eq_At_to_array64_16 (p := pout) hOut
  rw [hinAt, houtAt] at hm
  refine ⟨fun _ _ tr => tr = tr₀ ++ bytes2CheckLeak "ed25519_point_decode" 32 128
      (BitVec.ofNat 64 in0Bs.length) (BitVec.ofNat 64 out0Bs.length)
      (edPointDecodeBodyLeak pout p0), fun _ _ _ _ _ => False, ?_,
    fun ⟨_, _⟩ _ _ htr => htr, fun _ _ _ _ _ hx => nomatch hx⟩
  exact ⟨out0, inWs, array64 p0 inWs ⋆ R, array64 pout out0 ⋆ R, hout, hin,
    (by dsimp only; exact sep_ac (by ac_rfl) hm),
    (by dsimp only; exact sep_ac (by ac_rfl) hm), fun _ _ _ _ => by
      dsimp only [bytes2CheckLeak]
      simp [h0, hOut, List.append_assoc]⟩

public theorem ed25519ScalarMuladdBytes_ct {in0Bs in1Bs out0Bs : List UInt8}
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
  dsimp only [Func.wpGen, ed25519ScalarMuladdBytesProg]; refine CtPureStep.step ?_
  refine wpGen_ct_jnz _ _ _ (fun hc0b => ?_) (fun hc0b => by simp [h0] at hc0b)
  refine CtPureStep.step ?_
  refine wpGen_ct_jnz _ _ _ (fun hc1b => ?_) (fun hc1b => by simp [h1] at hc1b)
  refine CtPureStep.step ?_
  refine wpGen_ct_jnz _ _ _ (fun hcob => ?_) (fun hcob => by simp [hOut] at hcob)
  refine wpGen_ct_add_off 32#64 ?_; dsimp only [wpGen, vals, Arg.val]
  let bBs := in1Bs.take 32; let cBs := in1Bs.drop 32
  have hbLen : bBs.length = 32 := by simp [bBs, h1]
  have hcLen : cBs.length = 32 := by simp [cBs, h1]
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
    (by dsimp only; exact sep_ac (by ac_rfl) hm),
    (by dsimp only; exact sep_ac (by ac_rfl) hm),
    (by dsimp only; exact sep_ac (by ac_rfl) hm),
    (by dsimp only; exact sep_ac (by ac_rfl) hm),
    fun _ _ _ _ => by dsimp only [bytes3CheckLeak]; simp [h0, h1, hOut, List.append_assoc]⟩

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
  rintro ⟨p0, l0, p1, l1, pout, lOut, ⟨⟩⟩ m tr Q X hspec
  dsimp only [edBytes2CtSpec] at hspec
  rcases hspec with ⟨in0Bs, out0Bs, R, h0, hOut, rfl, rfl, hm, hQ⟩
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
  rintro ⟨p0, l0, p1, l1, pout, lOut, ⟨⟩⟩ m tr Q X hspec
  dsimp only [edBytes3CtSpec] at hspec
  rcases hspec with ⟨in0Bs, in1Bs, out0Bs, R, h0, h1, hOut, rfl, rfl, rfl, hm, hQ⟩
  have hwp := hct h0 h1 hOut hm tr
  rw [h0, h1, hOut] at hwp
  exact Func.wpGen_conseq ObsSem.ct_mono (fun _ _ _ _ _ _ _ _ h => h) hwf
    (fun ⟨rc, ⟨⟩⟩ m' _ htr => htr ▸ hQ rc m') (fun _ _ _ _ _ hx => nomatch hx) hwp

private theorem ctEnvOfEntries_only_sigs
    (entries : List (Σ as rs, Sym × SpecG LeakTrace as rs))
    (f : Sym) (as rs : List Ty) {xs m tr Q X}
    (h : (ctEnvOfEntries entries).call f as rs xs m tr Q X) :
    (f, as, rs) ∈ entries.map (fun e => (e.2.2.1, e.1, e.2.1)) := by
  induction entries with
  | nil => exact False.elim h
  | cons e rest ih =>
    rcases e with ⟨as₀, rs₀, name, spec⟩
    dsimp only [ctEnvOfEntries, List.foldr] at h
    by_cases hf : f = name
    · subst hf; rw [ite_eq_left rfl] at h
      by_cases has : as₀ = as
      · subst has; rw [dite_eq_left rfl] at h
        by_cases hrs : rs₀ = rs
        · subst hrs; exact List.Mem.head _
        · rw [dite_eq_right hrs] at h; exact List.Mem.tail _ (ih h)
      · rw [dite_eq_right has] at h; exact List.Mem.tail _ (ih h)
    · rw [ite_eq_right hf] at h; exact List.Mem.tail _ (ih h)

/-- Every specification in `ed25519CtEnv` belongs to one of the 27 declared functions of
`ed25519Mod` (`0` unproved external or dead `X25519`-only environment assumptions). -/
public theorem ed25519CtEnv_only_mod_sigs :
    ∀ f as rs xs m tr Q X, ed25519CtEnv.call f as rs xs m tr Q X →
      (f, as, rs) ∈ ed25519Mod.sigs :=
  fun f as rs _ _ _ _ _ hc => ctEnvOfEntries_only_sigs ed25519CtEntries f as rs hc

/-- Closed 27-function `ModuleOkG ObsSem.ct ed25519CtEnv ed25519Mod` certificate:
discharges every function in `ed25519Mod` (`fe_reduce5` through `ed25519_scalar_muladd_bytes`) in
strict topological call order with zero unclosed `ed25519CtEnv` hypotheses (`<= std3`). -/
public theorem ed25519Mod_ct_ok : ModuleOkG ObsSem.ct ed25519CtEnv ed25519Mod := by
  refine moduleOkG_of_moduleOk ed25519Mod_ok fun fn hmem => ?_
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

end Sec6

end LeanQbe.T.Examples.Crypto.Ed25519
