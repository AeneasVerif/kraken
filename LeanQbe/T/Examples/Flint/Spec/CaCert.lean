/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Logic.Mem
public import LeanQbe.T.Logic.Bytes
public import LeanQbe.T.Std.BigNum.Spec
public import LeanQbe.T.Examples.Flint.Ref.Ca

/-!
# FrameCalc Contracts & Soundness Predicates for `Flint/Src/CaCert.lean` (`Flint/Spec/CaCert.lean`)

Arch-free, exit-insensitive (`Spec.XFree`) separation-logic contracts for all `17` C0 functions in
`Flint/Src/CaCert.lean`, composing directly with `Std.BigNum.bigNumSpecs` (`44` already-verified
functions) to form the closed `61`-function verified environment `flintCaCertEnv`.
* Pure decoding & mathematical certificate predicates (`decodeBiAt`, `phiPowRef`, `ziPowRef`,
  `machinPiProdRef`, `machinLog2ProdRef`, `zPolyEvalHomogRef`, `CaCertExecValid`)
* Top-level `flintCaCertExecSpec` (`NativeAbi.buf2Out` 6-arg contract) directly witnessing
  exact mathematical truth whenever `flint_ca_cert_exec` returns `1#64`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Flint.Spec

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.LeanLCNF.Runtime.Ref
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Examples.Flint.Ref

@[expose] public section

/-! ## 1. Pure Mathematical Certificate Decoders & Reference Evaluators -/

def flintCaCertOpBinet : Nat := 0
def flintCaCertOpMachinPi : Nat := 1
def flintCaCertOpMachinLog2 : Nat := 2
def flintCaCertOpHilbertIvt : Nat := 3
def flintCaCertOpPolyDiv : Nat := 4
def flintCaCertOpBallNonzero : Nat := 5

/-- Decode one multi-limb signed `Int` from word array `ws` starting at `pos`:
header `hdr = (k << 1) | neg`, followed by `k` unsigned little-endian `u64` limbs. -/
def decodeBiAt (ws : List (BitVec 64)) (pos : Nat) : Option (Int × Nat) :=
  match ws[pos]? with
  | none => none
  | some hdr =>
    let neg := (hdr &&& 1#64) != 0#64
    let k := (hdr >>> 1).toNat
    if k ≥ biMaxLimbs ∨ k > ws.length - pos - 1 then none
    else if k = 0 then some (0, pos + 1)
    else
      let v : Nat := limbsVal ((ws.drop (pos + 1)).take k)
      let z : Int := if neg then -(v : Int) else (v : Int)
      some (z, pos + 1 + k)

/-- Decode `n` consecutive multi-limb `Int`s from `ws` starting at `pos`. -/
def decodeBiList (ws : List (BitVec 64)) (pos : Nat) : Nat → Option (List Int × Nat)
  | 0 => some ([], pos)
  | n + 1 =>
    match decodeBiAt ws pos with
    | none => none
    | some (z, pos1) =>
      match decodeBiList ws pos1 n with
      | none => none
      | some (zs, pos2) => some (z :: zs, pos2)

/-- Exact multiplication in `ℤ[φ] = ℤ[x]/(x^2 - x - 1)`: `(u1 + v1 φ)(u2 + v2 φ)`. -/
def phiMulRef (u1 v1 u2 v2 : Int) : Int × Int :=
  (u1 * u2 + v1 * v2, u1 * v2 + v1 * u2 + v1 * v2)

/-- Exact binary power in `ℤ[φ]`: `(u + v φ)^e`. -/
def phiPowRef (u v : Int) : Nat → Int × Int
  | 0 => (1, 0)
  | e + 1 =>
    let (pu, pv) := phiPowRef u v e
    phiMulRef pu pv u v

/-- Exact Gaussian integer multiplication `(a + b i)(c + d i)`. -/
def ziMulRef (a b c d : Int) : Int × Int :=
  (a * c - b * d, a * d + b * c)

/-- Exact Gaussian integer power `(a + b i)^e`. -/
def ziPowRef (a b : Int) : Nat → Int × Int
  | 0 => (1, 0)
  | e + 1 =>
    let (pr, pi) := ziPowRef a b e
    ziMulRef pr pi a b

/-- Exact Gaussian product `∏_{j<k} (q_j + sgn(c_j) i p_j)^{|c_j|}` from `ws[2..]`. -/
def machinPiProdRef (ws : List (BitVec 64)) : Nat → Option (Int × Int)
  | 0 => some (1, 0)
  | j + 1 =>
    match machinPiProdRef ws j with
    | none => none
    | some (rr, ri) =>
      let c := (ws.getD (2 + 3 * j) 0#64).toInt
      let p := (ws.getD (2 + 3 * j + 1) 0#64).toInt
      let q := (ws.getD (2 + 3 * j + 2) 0#64).toInt
      if q ≤ 0 ∨ c.natAbs > 4096 then none
      else
        let p' := if 0 ≤ c then p else -p
        let (tr, ti) := ziPowRef q p' c.natAbs
        some (ziMulRef rr ri tr ti)

/-- Exact `(N, D)` product for `log(2)` Machin formula from `ws[2..]`. -/
def machinLog2ProdRef (ws : List (BitVec 64)) : Nat → Option (Int × Int)
  | 0 => some (1, 1)
  | j + 1 =>
    match machinLog2ProdRef ws j with
    | none => none
    | some (num, den) =>
      let c := (ws.getD (2 + 3 * j) 0#64).toInt
      let p := (ws.getD (2 + 3 * j + 1) 0#64).toInt
      let q := (ws.getD (2 + 3 * j + 2) 0#64).toInt
      if q ≤ 0 ∨ q + p ≤ 0 ∨ q - p ≤ 0 ∨ c.natAbs > 4096 then none
      else
        let tp : Int := (q + p) ^ c.natAbs
        let tm : Int := (q - p) ^ c.natAbs
        if 0 ≤ c then some (num * tp, den * tm)
        else some (num * tm, den * tp)

/-- Exact homogeneous polynomial evaluation `den^n * P(num / den)` for `P(x) = ∑ cs[i] x^i`. -/
def zPolyEvalHomogRef (cs : List Int) (num den : Int) : Int :=
  match cs with
  | [] => 0
  | c0 :: rest => c0 * (den ^ rest.length) + num * zPolyEvalHomogRef rest num den

/-- Decode `n` rational intervals `(a_num, a_den, b_num, b_den)` from `ws` at `pos`. -/
def decodeIsoIntervals (ws : List (BitVec 64)) (pos : Nat) :
    Nat → Option (List (Int × Int × Int × Int) × Nat)
  | 0 => some ([], pos)
  | n + 1 =>
    match decodeBiList ws pos 4 with
    | some ([an, ad, bn, bd], pos1) =>
      match decodeIsoIntervals ws pos1 n with
      | some (rest, pos2) => some ((an, ad, bn, bd) :: rest, pos2)
      | none => none
    | _ => none

/-- Exact `k`-th coefficient of dense integer polynomial product `B * Q`. -/
def zPolyMulCoeff (bs qs : List Int) (k : Nat) : Int :=
  (List.range bs.length).foldl (fun acc ib =>
    if ib ≤ k ∧ k - ib < qs.length then acc + bs.getD ib 0 * qs.getD (k - ib) 0
    else acc) 0

/-- Whole-input validity predicate certified whenever `flint_ca_cert_exec` returns `1`. -/
def CaCertExecValid (inWs : List (BitVec 64)) : Prop :=
  2 ≤ inWs.length ∧
  let op := (inWs.getD 0 0#64).toNat
  (op = flintCaCertOpBinet ∧
    3 ≤ inWs.length ∧
    ∃ expZ endPos, decodeBiAt inWs 2 = some (expZ, endPos) ∧
      (phiPowRef 0 1 (inWs.getD 1 0#64).toNat).2 = expZ) ∨
  (op = flintCaCertOpMachinPi ∧
    let k := (inWs.getD 1 0#64).toNat
    1 ≤ k ∧ k ≤ 64 ∧ 2 + 3 * k ≤ inWs.length ∧
    ∃ rr ri, machinPiProdRef inWs k = some (rr, ri) ∧ rr = ri ∧ 0 < rr) ∨
  (op = flintCaCertOpMachinLog2 ∧
    let k := (inWs.getD 1 0#64).toNat
    1 ≤ k ∧ k ≤ 64 ∧ 2 + 3 * k ≤ inWs.length ∧
    ∃ num den, machinLog2ProdRef inWs k = some (num, den) ∧ 0 < den ∧ num = 4 * den) ∨
  (op = flintCaCertOpHilbertIvt ∧
    let n := (inWs.getD 1 0#64).toNat
    1 ≤ n ∧ n ≤ 64 ∧
    ∃ cs pos1 ivals pos2,
      decodeBiList inWs 2 (n + 1) = some (cs, pos1) ∧
      decodeIsoIntervals inWs pos1 n = some (ivals, pos2) ∧
      0 < cs.getD n 0 ∧
      (∀ (i : Nat) (hi : i < ivals.length),
        let (an, ad, bn, bd) := ivals[i]'hi
        0 < ad ∧ 0 < bd ∧ an * bd < bn * ad ∧
        let va := zPolyEvalHomogRef cs an ad
        let vb := zPolyEvalHomogRef cs bn bd
        (va < 0 ∧ 0 < vb) ∨ (0 < va ∧ vb < 0)) ∧
      (∀ (i : Nat) (hi : i + 1 < ivals.length),
        let (_, _, bn, bd) := ivals[i]'(Nat.lt_of_succ_lt hi)
        let (an', ad', _, _) := ivals[i + 1]'hi
        bn * ad' < an' * bd)) ∨
  (op = flintCaCertOpPolyDiv ∧
    4 ≤ inWs.length ∧
    let lb := (inWs.getD 1 0#64).toNat
    let lq := (inWs.getD 2 0#64).toNat
    1 ≤ lb ∧ lb ≤ 128 ∧ 1 ≤ lq ∧ lq ≤ 128 ∧
    ∃ bs p1 qs p2 as p3,
      decodeBiList inWs 3 lb = some (bs, p1) ∧
      decodeBiList inWs p1 lq = some (qs, p2) ∧
      decodeBiList inWs p2 (lb + lq - 1) = some (as, p3) ∧
      ∀ k < lb + lq - 1, zPolyMulCoeff bs qs k = as.getD k 0) ∨
  (op = flintCaCertOpBallNonzero ∧
    ∃ mn md rn rd endPos,
      decodeBiList inWs 1 4 = some ([mn, md, rn, rd], endPos) ∧
      0 < md ∧ 0 < rd ∧ 0 ≤ rn ∧ rn * md < (mn.natAbs : Int) * rd)

/-! ## 2. FrameCalc Function Contracts for `Flint/Src/CaCert.lean` (`17` Functions) -/

/-- `ca_bi_can_op(pool, a, b) -> {0, 1}`: runtime guard establishing all `bi_{add,sub,mul}` room. -/
def caBiCanOpSpec : Spec [i64, i64, i64] [i64] := fun (pool, a, b, ()) m Q _ =>
  ∃ (st : PoolState) (za zb : Int) (R : Mem 64 → Prop),
    st.Wf ∧ BigInt.Denotes st a za ∧ BigInt.Denotes st b zb ∧
    (BiPool.At pool st ⋆ R) m ∧
    ∀ rc : BitVec 64,
      (rc = 0#64 ∨ rc = 1#64) →
      (rc = 1#64 →
        biLimbs za ≤ biOpLimbLimit ∧ biLimbs zb ≤ biOpLimbLimit ∧
        biLimbs za + biLimbs zb + 2 ≤ st.freeLimbs ∧
        2 * (biLimbs za + biLimbs zb) + 1 ≤ st.scratch.length) →
      Q (rc, ()) m

/-- `ca_bi_from_i64_safe(pool, x) -> handle | 0`: checked `bi_from_i64`. -/
def caBiFromI64SafeSpec : Spec [i64, i64] [i64] := fun (pool, x, ()) m Q _ =>
  ∃ (st : PoolState) (R : Mem 64 → Prop),
    st.Wf ∧ (BiPool.At pool st ⋆ R) m ∧
    ∀ (res : BitVec 64) (st' : PoolState) (m' : Mem 64),
      st'.Wf → st.Extends st' →
      (res ≠ 0#64 → BigInt.Denotes st' res x.toInt) →
      (BiPool.At pool st' ⋆ R) m' → Q (res, ()) m'

/-- Generic checked binary `BigInt` op (`ca_bi_{add,sub,mul}_safe`). -/
def caBiBinSafeSpec (f : Int → Int → Int) : Spec [i64, i64, i64] [i64] :=
  fun (pool, a, b, ()) m Q _ =>
    ∃ (st : PoolState) (za zb : Int) (R : Mem 64 → Prop),
      st.Wf ∧ BigInt.Denotes st a za ∧ BigInt.Denotes st b zb ∧
      (BiPool.At pool st ⋆ R) m ∧
      ∀ (res : BitVec 64) (st' : PoolState) (m' : Mem 64),
        st'.Wf → st.Extends st' →
        (res ≠ 0#64 → BigInt.Denotes st' res (f za zb)) →
        (BiPool.At pool st' ⋆ R) m' → Q (res, ()) m'

def caBiAddSafeSpec : Spec [i64, i64, i64] [i64] := caBiBinSafeSpec (· + ·)
def caBiSubSafeSpec : Spec [i64, i64, i64] [i64] := caBiBinSafeSpec (· - ·)
def caBiMulSafeSpec : Spec [i64, i64, i64] [i64] := caBiBinSafeSpec (· * ·)

/-- `ca_bi_neg_safe(pool, a) -> handle | 0`: checked `bi_neg`. -/
def caBiNegSafeSpec : Spec [i64, i64] [i64] := fun (pool, a, ()) m Q _ =>
  ∃ (st : PoolState) (za : Int) (R : Mem 64 → Prop),
    st.Wf ∧ BigInt.Denotes st a za ∧ (BiPool.At pool st ⋆ R) m ∧
    ∀ (res : BitVec 64) (st' : PoolState) (m' : Mem 64),
      st'.Wf → st.Extends st' →
      (res ≠ 0#64 → BigInt.Denotes st' res (-za)) →
      (BiPool.At pool st' ⋆ R) m' → Q (res, ()) m'

/-- `ca_cert_read_bi(pool, in_w, in_words, pos) -> (h, next_pos)`. -/
def caCertReadBiSpec : Spec [i64, i64, i64, i64] [i64, i64] :=
  fun (pool, inPtr, inWords, pos, ()) m Q _ =>
    ∃ (st : PoolState) (inWs : List (BitVec 64)) (R : Mem 64 → Prop),
      st.Wf ∧ inWords.toNat = inWs.length ∧ 8 * inWs.length < 2 ^ 60 ∧
      (BiPool.At pool st ⋆ array64 inPtr inWs ⋆ R) m ∧
      ∀ (h nextPos : BitVec 64) (st' : PoolState) (m' : Mem 64),
        st'.Wf → st.Extends st' →
        (h ≠ 0#64 → ∃ z, decodeBiAt inWs pos.toNat = some (z, nextPos.toNat) ∧
          BigInt.Denotes st' h z ∧ nextPos.toNat ≤ inWs.length) →
        (BiPool.At pool st' ⋆ array64 inPtr inWs ⋆ R) m' →
        Q (h, nextPos, ()) m'

/-- `ca_cert_phi_mul(pool, u1, v1, u2, v2) -> (ru, rv)`. -/
def caCertPhiMulSpec : Spec [i64, i64, i64, i64, i64] [i64, i64] :=
  fun (pool, u1, v1, u2, v2, ()) m Q _ =>
    ∃ (st : PoolState) (zu1 zv1 zu2 zv2 : Int) (R : Mem 64 → Prop),
      st.Wf ∧ BigInt.Denotes st u1 zu1 ∧ BigInt.Denotes st v1 zv1 ∧
      BigInt.Denotes st u2 zu2 ∧ BigInt.Denotes st v2 zv2 ∧
      (BiPool.At pool st ⋆ R) m ∧
      ∀ (ru rv : BitVec 64) (st' : PoolState) (m' : Mem 64),
        st'.Wf → st.Extends st' →
        (ru ≠ 0#64 →
          BigInt.Denotes st' ru (phiMulRef zu1 zv1 zu2 zv2).1 ∧
          BigInt.Denotes st' rv (phiMulRef zu1 zv1 zu2 zv2).2) →
        (BiPool.At pool st' ⋆ R) m' → Q (ru, rv, ()) m'

/-- `ca_cert_binet(pool, in_w, in_words) -> {0, 1}`. -/
def caCertBinetSpec : Spec [i64, i64, i64] [i64] := fun (pool, inPtr, inWords, ()) m Q _ =>
  ∃ (st : PoolState) (inWs : List (BitVec 64)) (R : Mem 64 → Prop),
    st.Wf ∧ inWords.toNat = inWs.length ∧ 8 * inWs.length < 2 ^ 60 ∧
    (BiPool.At pool st ⋆ array64 inPtr inWs ⋆ R) m ∧
    ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
      (rc = 1#64 → 3 ≤ inWs.length ∧
        ∃ expZ endPos, decodeBiAt inWs 2 = some (expZ, endPos) ∧
          (phiPowRef 0 1 (inWs.getD 1 0#64).toNat).2 = expZ) →
      (BiPool.At pool st' ⋆ array64 inPtr inWs ⋆ R) m' → Q (rc, ()) m'

/-- `ca_cert_zi_mul(pool, a, b, c, d) -> (re, im)`. -/
def caCertZiMulSpec : Spec [i64, i64, i64, i64, i64] [i64, i64] :=
  fun (pool, a, b, c, d, ()) m Q _ =>
    ∃ (st : PoolState) (za zb zc zd : Int) (R : Mem 64 → Prop),
      st.Wf ∧ BigInt.Denotes st a za ∧ BigInt.Denotes st b zb ∧
      BigInt.Denotes st c zc ∧ BigInt.Denotes st d zd ∧
      (BiPool.At pool st ⋆ R) m ∧
      ∀ (re im : BitVec 64) (st' : PoolState) (m' : Mem 64),
        st'.Wf → st.Extends st' →
        (re ≠ 0#64 →
          BigInt.Denotes st' re (ziMulRef za zb zc zd).1 ∧
          BigInt.Denotes st' im (ziMulRef za zb zc zd).2) →
        (BiPool.At pool st' ⋆ R) m' → Q (re, im, ()) m'

/-- `ca_cert_zi_pow(pool, a, b, e) -> (rr, ri)`. -/
def caCertZiPowSpec : Spec [i64, i64, i64, i64] [i64, i64] :=
  fun (pool, a, b, e, ()) m Q _ =>
    ∃ (st : PoolState) (za zb : Int) (R : Mem 64 → Prop),
      st.Wf ∧ BigInt.Denotes st a za ∧ BigInt.Denotes st b zb ∧
      (BiPool.At pool st ⋆ R) m ∧
      ∀ (rr ri : BitVec 64) (st' : PoolState) (m' : Mem 64),
        st'.Wf → st.Extends st' →
        (rr ≠ 0#64 →
          BigInt.Denotes st' rr (ziPowRef za zb e.toNat).1 ∧
          BigInt.Denotes st' ri (ziPowRef za zb e.toNat).2) →
        (BiPool.At pool st' ⋆ R) m' → Q (rr, ri, ()) m'

/-- `ca_cert_machin_pi(pool, in_w, in_words) -> {0, 1}`. -/
def caCertMachinPiSpec : Spec [i64, i64, i64] [i64] := fun (pool, inPtr, inWords, ()) m Q _ =>
  ∃ (st : PoolState) (inWs : List (BitVec 64)) (R : Mem 64 → Prop),
    st.Wf ∧ inWords.toNat = inWs.length ∧ 8 * inWs.length < 2 ^ 60 ∧
    (BiPool.At pool st ⋆ array64 inPtr inWs ⋆ R) m ∧
    ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
      (rc = 1#64 →
        let k := (inWs.getD 1 0#64).toNat
        1 ≤ k ∧ k ≤ 64 ∧ 2 + 3 * k ≤ inWs.length ∧
        ∃ rr ri, machinPiProdRef inWs k = some (rr, ri) ∧ rr = ri ∧ 0 < rr) →
      (BiPool.At pool st' ⋆ array64 inPtr inWs ⋆ R) m' → Q (rc, ()) m'

/-- `ca_cert_bi_pow(pool, base, e) -> handle | 0`. -/
def caCertBiPowSpec : Spec [i64, i64, i64] [i64] := fun (pool, base, e, ()) m Q _ =>
  ∃ (st : PoolState) (zb : Int) (R : Mem 64 → Prop),
    st.Wf ∧ BigInt.Denotes st base zb ∧ (BiPool.At pool st ⋆ R) m ∧
    ∀ (res : BitVec 64) (st' : PoolState) (m' : Mem 64),
      st'.Wf → st.Extends st' →
      (res ≠ 0#64 → BigInt.Denotes st' res (zb ^ e.toNat)) →
      (BiPool.At pool st' ⋆ R) m' → Q (res, ()) m'

/-- `ca_cert_machin_log2(pool, in_w, in_words) -> {0, 1}`. -/
def caCertMachinLog2Spec : Spec [i64, i64, i64] [i64] := fun (pool, inPtr, inWords, ()) m Q _ =>
  ∃ (st : PoolState) (inWs : List (BitVec 64)) (R : Mem 64 → Prop),
    st.Wf ∧ inWords.toNat = inWs.length ∧ 8 * inWs.length < 2 ^ 60 ∧
    (BiPool.At pool st ⋆ array64 inPtr inWs ⋆ R) m ∧
    ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
      (rc = 1#64 →
        let k := (inWs.getD 1 0#64).toNat
        1 ≤ k ∧ k ≤ 64 ∧ 2 + 3 * k ≤ inWs.length ∧
        ∃ num den, machinLog2ProdRef inWs k = some (num, den) ∧ 0 < den ∧ num = 4 * den) →
      (BiPool.At pool st' ⋆ array64 inPtr inWs ⋆ R) m' → Q (rc, ()) m'

/-- `ca_cert_eval_zpoly_sgn(pool, cs, n, num, den) -> {-1, 0, 1, 2}`. -/
def caCertEvalZPolySgnSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (pool, csPtr, n, num, den, ()) m Q _ =>
    ∃ (st : PoolState) (hs : List (BitVec 64)) (cs : List Int) (znum zden : Int)
      (R : Mem 64 → Prop),
      st.Wf ∧ hs.length = cs.length ∧ n.toNat + 1 ≤ cs.length ∧ 8 * hs.length < 2 ^ 60 ∧
      (∀ (i : Nat) (h1 : i < hs.length) (h2 : i < cs.length),
        BigInt.Denotes st (hs[i]'h1) (cs[i]'h2)) ∧
      BigInt.Denotes st num znum ∧ BigInt.Denotes st den zden ∧
      (BiPool.At pool st ⋆ array64 csPtr hs ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
        st'.Wf → st.Extends st' →
        (rc ≠ 2#64 → rc = cmpInt64 (zPolyEvalHomogRef (cs.take (n.toNat + 1)) znum zden) 0) →
        (BiPool.At pool st' ⋆ array64 csPtr hs ⋆ R) m' → Q (rc, ()) m'

/-- `ca_cert_hilbert_ivt(pool, in_w, in_words, out_w, out_words) -> {0, 1}`. -/
def caCertHilbertIvtSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (pool, inPtr, inWords, outPtr, outWords, ()) m Q _ =>
    ∃ (st : PoolState) (inWs outWs : List (BitVec 64)) (R : Mem 64 → Prop),
      st.Wf ∧ inWords.toNat = inWs.length ∧ outWords.toNat = outWs.length ∧
      8 * inWs.length < 2 ^ 60 ∧ 8 * outWs.length < 2 ^ 60 ∧
      (BiPool.At pool st ⋆ array64 inPtr inWs ⋆ array64 outPtr outWs ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (outWs' : List (BitVec 64)) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
        outWs'.length = outWs.length →
        (rc = 1#64 →
          let n := (inWs.getD 1 0#64).toNat
          1 ≤ n ∧ n ≤ 64 ∧
          ∃ cs pos1 ivals pos2,
            decodeBiList inWs 2 (n + 1) = some (cs, pos1) ∧
            decodeIsoIntervals inWs pos1 n = some (ivals, pos2) ∧
            0 < cs.getD n 0 ∧
            (∀ (i : Nat) (hi : i < ivals.length),
              let (an, ad, bn, bd) := ivals[i]'hi
              0 < ad ∧ 0 < bd ∧ an * bd < bn * ad ∧
              let va := zPolyEvalHomogRef cs an ad
              let vb := zPolyEvalHomogRef cs bn bd
              (va < 0 ∧ 0 < vb) ∨ (0 < va ∧ vb < 0)) ∧
            (∀ (i : Nat) (hi : i + 1 < ivals.length),
              let (_, _, bn, bd) := ivals[i]'(Nat.lt_of_succ_lt hi)
              let (an', ad', _, _) := ivals[i + 1]'hi
              bn * ad' < an' * bd)) →
        (BiPool.At pool st' ⋆ array64 inPtr inWs ⋆ array64 outPtr outWs' ⋆ R) m' →
        Q (rc, ()) m'

/-- `ca_cert_poly_div(pool, in_w, in_words, out_w, out_words) -> {0, 1}`. -/
def caCertPolyDivSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (pool, inPtr, inWords, outPtr, outWords, ()) m Q _ =>
    ∃ (st : PoolState) (inWs outWs : List (BitVec 64)) (R : Mem 64 → Prop),
      st.Wf ∧ inWords.toNat = inWs.length ∧ outWords.toNat = outWs.length ∧
      8 * inWs.length < 2 ^ 60 ∧ 8 * outWs.length < 2 ^ 60 ∧
      (BiPool.At pool st ⋆ array64 inPtr inWs ⋆ array64 outPtr outWs ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (outWs' : List (BitVec 64)) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
        outWs'.length = outWs.length →
        (rc = 1#64 →
          4 ≤ inWs.length ∧
          let lb := (inWs.getD 1 0#64).toNat
          let lq := (inWs.getD 2 0#64).toNat
          1 ≤ lb ∧ lb ≤ 128 ∧ 1 ≤ lq ∧ lq ≤ 128 ∧
          ∃ bs p1 qs p2 as p3,
            decodeBiList inWs 3 lb = some (bs, p1) ∧
            decodeBiList inWs p1 lq = some (qs, p2) ∧
            decodeBiList inWs p2 (lb + lq - 1) = some (as, p3) ∧
            ∀ k < lb + lq - 1, zPolyMulCoeff bs qs k = as.getD k 0) →
        (BiPool.At pool st' ⋆ array64 inPtr inWs ⋆ array64 outPtr outWs' ⋆ R) m' →
        Q (rc, ()) m'

/-- `ca_cert_ball_nonzero(pool, in_w, in_words) -> {0, 1}`. -/
def caCertBallNonzeroSpec : Spec [i64, i64, i64] [i64] :=
  fun (pool, inPtr, inWords, ()) m Q _ =>
    ∃ (st : PoolState) (inWs : List (BitVec 64)) (R : Mem 64 → Prop),
      st.Wf ∧ inWords.toNat = inWs.length ∧ 8 * inWs.length < 2 ^ 60 ∧
      (BiPool.At pool st ⋆ array64 inPtr inWs ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
        (rc = 1#64 →
          ∃ mn md rn rd endPos,
            decodeBiList inWs 1 4 = some ([mn, md, rn, rd], endPos) ∧
            0 < md ∧ 0 < rd ∧ 0 ≤ rn ∧ rn * md < (mn.natAbs : Int) * rd) →
        (BiPool.At pool st' ⋆ array64 inPtr inWs ⋆ R) m' → Q (rc, ()) m'

/-- Top-level `NativeAbi.buf2Out` 6-arg driver contract for `flint_ca_cert_exec`. -/
def flintCaCertExecSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (inPtr, inLen, auxPtr, auxLen, outPtr, outLen, ()) m Q _ =>
    ∃ (inBs auxBs outBs : List UInt8) (R : Mem 64 → Prop),
      inLen.toNat = inBs.length ∧ auxLen.toNat = auxBs.length ∧ outLen.toNat = outBs.length ∧
      inBs.length < 2 ^ 60 ∧ auxBs.length < 2 ^ 60 ∧ outBs.length < 2 ^ 60 ∧
      (bytes inPtr inBs ⋆ bytes auxPtr auxBs ⋆ bytes outPtr outBs ⋆ R) m ∧
      ∀ (rc : BitVec 64) (outBs' : List UInt8) (m' : Mem 64),
        outBs'.length = outBs.length →
        (rc = 0#64 ∨ rc = 1#64) →
        (rc = 1#64 → ∃ inWs : List (BitVec 64),
          inBs = bytesOf (t := i64) inWs ∧ CaCertExecValid inWs) →
        (bytes inPtr inBs ⋆ bytes auxPtr auxBs ⋆ bytes outPtr outBs' ⋆ R) m' →
        Q (rc, ()) m'

/-! ## 3. Canonical `SpecEntry` Table & Closed Environment (`61` Functions) -/

def flintCaCertLocalSpecs : List SpecEntry :=
  [ ⟨"ca_bi_can_op", [i64, i64, i64], [i64], caBiCanOpSpec, false⟩
  , ⟨"ca_bi_from_i64_safe", [i64, i64], [i64], caBiFromI64SafeSpec, false⟩
  , ⟨"ca_bi_add_safe", [i64, i64, i64], [i64], caBiAddSafeSpec, false⟩
  , ⟨"ca_bi_sub_safe", [i64, i64, i64], [i64], caBiSubSafeSpec, false⟩
  , ⟨"ca_bi_mul_safe", [i64, i64, i64], [i64], caBiMulSafeSpec, false⟩
  , ⟨"ca_bi_neg_safe", [i64, i64], [i64], caBiNegSafeSpec, false⟩
  , ⟨"ca_cert_read_bi", [i64, i64, i64, i64], [i64, i64], caCertReadBiSpec, false⟩
  , ⟨"ca_cert_phi_mul", [i64, i64, i64, i64, i64], [i64, i64], caCertPhiMulSpec, false⟩
  , ⟨"ca_cert_binet", [i64, i64, i64], [i64], caCertBinetSpec, false⟩
  , ⟨"ca_cert_zi_mul", [i64, i64, i64, i64, i64], [i64, i64], caCertZiMulSpec, false⟩
  , ⟨"ca_cert_zi_pow", [i64, i64, i64, i64], [i64, i64], caCertZiPowSpec, false⟩
  , ⟨"ca_cert_machin_pi", [i64, i64, i64], [i64], caCertMachinPiSpec, false⟩
  , ⟨"ca_cert_bi_pow", [i64, i64, i64], [i64], caCertBiPowSpec, false⟩
  , ⟨"ca_cert_machin_log2", [i64, i64, i64], [i64], caCertMachinLog2Spec, false⟩
  , ⟨"ca_cert_eval_zpoly_sgn", [i64, i64, i64, i64, i64], [i64], caCertEvalZPolySgnSpec, false⟩
  , ⟨"ca_cert_hilbert_ivt", [i64, i64, i64, i64, i64], [i64], caCertHilbertIvtSpec, false⟩
  , ⟨"ca_cert_poly_div", [i64, i64, i64, i64, i64], [i64], caCertPolyDivSpec, false⟩
  , ⟨"ca_cert_ball_nonzero", [i64, i64, i64], [i64], caCertBallNonzeroSpec, false⟩
  , ⟨"flint_ca_cert_exec", [i64, i64, i64, i64, i64, i64], [i64], flintCaCertExecSpec, false⟩
  ]

def flintCaCertSpecs : List SpecEntry :=
  biSpecs ++ flintCaCertLocalSpecs

def flintCaCertEnv : Env := Env.ofTable flintCaCertSpecs

end

end LeanQbe.T.Examples.Flint.Spec
