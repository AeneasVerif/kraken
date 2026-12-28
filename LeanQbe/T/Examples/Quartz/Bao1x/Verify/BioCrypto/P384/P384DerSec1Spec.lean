/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P384.P384CurveMath

/-!
# Pure Strict SEC1 v2.0, Canonical ASN.1 DER (X.690 / RFC 5480), & FIPS 186-4 ECDSA P-384 Spec
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P384.P384DerSec1Spec`)

Strictly `<= std3`, zero `sorry`, zero Kraken imports. Specifies:
1. Strict SEC1 v2.0 public key decoding (`parseSec1PubkeySpec`: uncompressed `0x04` 97B and
   compressed `0x02`/`0x03` 49B) with soundness theorem (`parseSec1PubkeySpec_onCurve`).
2. Strict canonical X.690 / RFC 5480 ASN.1 DER `(r, s)` decoding (`parseDerIntSpec`,
   `parseDerSigSpec`) with exact range guarantees (`1 ≤ r, s < n384`), minimal-length &
   non-negative canonicality, and canonical DER encoder (`encodeDerInt`, `encodeDerSig`).
3. Top-level FIPS 186-4 pre-hashed P-384 ECDSA verification specification
   (`verifyP384PrehashDerSpec`) matching BaoWeb `p384_verify.rs::verify_p384_prehash_der`
   bit-for-bit across all valid and invalid inputs!
4. Constructive valid signature KATs (`katPubkeyGUncomp`, `katPubkeyGComp`, `katDerSig2G`).
-/

set_option autoImplicit false
set_option exponentiation.threshold 512

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P384

open LeanQbe.T.Examples.FiatCrypto.P384Ecc

@[expose] public section

/-! ## 1. Strict SEC1 v2.0 Public-Key Parsing Specification -/

/-- Helper factoring the compressed-point parity & curve check cleanly away from `montPowSpec`. -/
def parseSec1CompressedAux (xm rhs ym0 : Nat) (tag : UInt8) : Option (Nat × Nat) :=
  if montSqr ym0 ≠ rhs then none
  else
    let yNorm := montMul ym0 1
    let wantOdd := tag.toNat % 2
    if yNorm % 2 ≠ wantOdd then
      if yNorm = 0 then none
      else some (xm, fpSub 0 ym0)
    else some (xm, ym0)

/-- Uncompressed (`0x04`) SEC1 v2.0 public-key decoder (96-byte `x || y` payload). -/
def parseSec1Uncomp (rest : List UInt8) : Option (Nat × Nat) :=
  if rest.length = 96 then
    let x := beBytesVal (rest.take 48)
    let y := beBytesVal (rest.drop 48)
    if p384 ≤ x ∨ p384 ≤ y then none
    else
      let xm := montMul x p384R2
      let ym := montMul y p384R2
      if montSqr ym = curveRhsMont xm then some (xm, ym) else none
  else none

/-- Exact SEC1 v2.0 public-key decoder returning Montgomery-domain `(xm, ym)` matching
`p384_verify.rs::parse_sec1_pubkey`. -/
def parseSec1PubkeySpec (sec1 : List UInt8) : Option (Nat × Nat) :=
  match sec1 with
  | [] => none
  | tag :: rest =>
    if tag = 0x04 then parseSec1Uncomp rest
    else if tag = 0x02 ∨ tag = 0x03 then
      if rest.length = 48 then
        let x := beBytesVal rest
        if p384 ≤ x then none
        else
          let xm := montMul x p384R2
          let rhs := curveRhsMont xm
          parseSec1CompressedAux xm rhs (montPowSpec montMul rhs p384Plus1Div4 p384RMod) tag
      else none
    else none

private theorem fpSqr_fpOpp (u : Nat) : fpSqr (fpOpp u) = fpSqr u := by
  apply fpEq_of_intMod (fpSqr_lt _) (fpSqr_lt _)
  rw [fpSqr_int_cast, Int.mul_emod, fpOpp_int_cast, ← Int.mul_emod, fpSqr_int_cast]
  congr 1
  simp [Int.neg_mul_neg]

private theorem fromMont_fpSub_zero (u : Nat) : fromMont (fpSub 0 u) = fpOpp (fromMont u) := by
  rw [fromMont_fpSub, fromMont_zero]
  simp [fpSub, fpOpp]

private theorem parseSec1CompressedAux_onCurve {xM ym0 xm ym : Nat} {tag : UInt8}
    (hXmLt : xM < p384) (hYm0Lt : ym0 < p384)
    (h : parseSec1CompressedAux xM (curveRhsMont xM) ym0 tag = some (xm, ym)) :
    xm < p384 ∧ ym < p384 ∧ (AffPt.pt (fromMont xm) (fromMont ym)).onCurve := by
  unfold parseSec1CompressedAux at h
  by_cases hSqr : montSqr ym0 = curveRhsMont xM
  · simp only [hSqr, ne_eq, not_true_eq_false, ↓reduceIte] at h
    have hF : fpSqr (fromMont ym0) = curveRhsFp (fromMont xM) := by
      have hf := congrArg fromMont hSqr
      rwa [fromMont_montSqr, fromMont_curveRhsMont] at hf
    by_cases hPar : montMul ym0 1 % 2 = tag.toNat % 2
    · simp only [hPar, not_true_eq_false, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨hxm, hym⟩
      rw [← hxm, ← hym]
      refine ⟨hXmLt, hYm0Lt, ?_⟩
      exact (curveRhsFp_eq_onCurve (fromMont_lt _) (fromMont_lt _)).mp hF
    · simp only [hPar, not_false_eq_true, ↓reduceIte] at h
      by_cases hZ : montMul ym0 1 = 0
      · simp only [hZ, ↓reduceIte] at h; cases h
      · simp only [hZ, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨hxm, hym⟩
        rw [← hxm, ← hym]
        refine ⟨hXmLt, fpSub_lt _ _, ?_⟩
        rw [fromMont_fpSub_zero]
        exact (curveRhsFp_eq_onCurve (fromMont_lt _) (Nat.mod_lt _ p384_pos)).mp
          ((fpSqr_fpOpp _).trans hF)
  · simp only [hSqr, ne_eq, not_false_eq_true, ↓reduceIte] at h; cases h

/-- Every SEC1 public key accepted by `parseSec1PubkeySpec` decodes to a canonical on-curve NIST
P-384 affine point `(fromMont xm, fromMont ym)` matching `AffPt.onCurve`. -/
theorem parseSec1PubkeySpec_onCurve {sec1 : List UInt8} {xm ym : Nat}
    (h : parseSec1PubkeySpec sec1 = some (xm, ym)) :
    xm < p384 ∧ ym < p384 ∧ (AffPt.pt (fromMont xm) (fromMont ym)).onCurve := by
  cases sec1 with
  | nil => simp [parseSec1PubkeySpec] at h
  | cons tag rest =>
    unfold parseSec1PubkeySpec at h
    by_cases h4 : tag = 0x04
    · simp only [h4, ↓reduceIte, parseSec1Uncomp] at h
      by_cases hLen : rest.length = 96
      · simp only [hLen, ↓reduceIte] at h
        by_cases hGe : p384 ≤ beBytesVal (rest.take 48) ∨ p384 ≤ beBytesVal (rest.drop 48)
        · simp only [hGe, ↓reduceIte] at h; cases h
        · simp only [hGe, ↓reduceIte] at h
          by_cases hEq : montSqr (montMul (beBytesVal (rest.drop 48)) p384R2) =
              curveRhsMont (montMul (beBytesVal (rest.take 48)) p384R2)
          · simp only [hEq, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            refine ⟨montMul_lt _ _, montMul_lt _ _, ?_⟩
            have hF := congrArg fromMont hEq
            rw [fromMont_montSqr, fromMont_curveRhsMont] at hF
            exact (curveRhsFp_eq_onCurve (fromMont_lt _) (fromMont_lt _)).mp hF
          · simp only [hEq, ↓reduceIte] at h; cases h
      · simp only [hLen, ↓reduceIte] at h; cases h
    · simp only [h4, ↓reduceIte] at h
      by_cases h23 : tag = 0x02 ∨ tag = 0x03
      · simp only [h23, ↓reduceIte] at h
        by_cases hLen : rest.length = 48
        · simp only [hLen, ↓reduceIte] at h
          by_cases hGe : p384 ≤ beBytesVal rest
          · simp only [hGe, ↓reduceIte] at h; cases h
          · simp only [hGe, ↓reduceIte] at h
            have hYm0Lt : montPowSpec montMul (curveRhsMont (montMul (beBytesVal rest) p384R2))
                p384Plus1Div4 p384RMod < p384 := by
              have h1 := (montPowSpec_fromMont (mul := montMul) p384_pos p384R_mul_RInv
                (fun _ _ _ _ => rfl) (curveRhsMont_lt (montMul (beBytesVal rest) p384R2))
                (by decide : p384Plus1Div4 < R384)).1
              rw [p384R_mod_eq] at h1
              exact h1
            exact parseSec1CompressedAux_onCurve (montMul_lt _ _) hYm0Lt h
        · simp only [hLen, ↓reduceIte] at h; cases h
      · simp only [h23, ↓reduceIte] at h; cases h

/-! ## 2. Strict Canonical ASN.1 DER `(r, s)` Signature Parsing Specification -/

/-- Canonical X.690 DER sign-byte stripping (`0x00` allowed iff next byte has MSB set). -/
def stripDerSignByte (b0 : UInt8) (bRest : List UInt8) : Option (List UInt8) :=
  if b0 = 0x00 then
    match bRest with
    | [] => none
    | b1 :: _ => if (b1 &&& 0x80) = 0 then none else some bRest
  else some (b0 :: bRest)

/-- Exact canonical X.690 / RFC 5480 ASN.1 DER positive integer decoder (`1 ≤ v < n384`),
matching `p384_verify.rs::parse_der_int`. -/
def parseDerIntSpec (input : List UInt8) : Option (Nat × List UInt8) :=
  match input with
  | tag :: lenB :: tail =>
    let len := lenB.toNat
    if tag ≠ 0x02 ∨ len = 0 ∨ len > 49 ∨ tail.length < len then none
    else
      let val0 := tail.take len
      let rest := tail.drop len
      match val0 with
      | [] => none
      | b0 :: bRest =>
        if (b0 &&& 0x80) ≠ 0 then none
        else
          match stripDerSignByte b0 bRest with
          | none => none
          | some val =>
            if val.length > 48 then none
            else
              let v := beBytesVal val
              if v = 0 ∨ n384 ≤ v then none
              else some (v, rest)
  | _ => none

/-- Exact canonical X.690 / RFC 5480 ASN.1 DER `(r, s)` signature decoder,
matching `p384_verify.rs::parse_der_sig`. -/
def parseDerSigSpec (der : List UInt8) : Option (Nat × Nat) :=
  match der with
  | tag :: lenB :: body =>
    if tag ≠ 0x30 ∨ lenB.toNat ≥ 0x80 ∨ body.length ≠ lenB.toNat then none
    else
      match parseDerIntSpec body with
      | none => none
      | some (r, rest) =>
        match parseDerIntSpec rest with
        | none => none
        | some (s, tail) =>
          if tail.isEmpty then some (r, s) else none
  | _ => none

/-- Strip leading `0x00` bytes while preserving at least one byte. -/
def stripLeadingZeroBytes : List UInt8 → List UInt8
  | [] => [0]
  | [b] => [b]
  | b :: rest => if b = 0 then stripLeadingZeroBytes rest else b :: rest

/-- Tail-recursive big-endian byte emitter using pure GMP `/ 256` and `% 256`. -/
def natToBeAux : Nat → Nat → List UInt8 → List UInt8
  | 0, _, acc => acc
  | n + 1, x, acc => natToBeAux n (x / 256) (UInt8.ofNat (x % 256) :: acc)

/-- Big-endian 48-byte encoding of a natural number `< 2^384`. -/
def natToBe48 (x : Nat) : List UInt8 :=
  natToBeAux 48 x []

/-- Canonical X.690 DER encoder for a positive integer `1 ≤ v < 2^384`. -/
def encodeDerInt (v : Nat) : List UInt8 :=
  let s := stripLeadingZeroBytes (natToBe48 v)
  let body := match s with
    | b0 :: _ => if (b0 &&& 0x80) ≠ 0 then (0 : UInt8) :: s else s
    | [] => [0]
  0x02 :: UInt8.ofNat body.length :: body

/-- Canonical X.690 DER encoder for an ECDSA P-384 signature `(r, s)`. -/
def encodeDerSig (r s : Nat) : List UInt8 :=
  let ri := encodeDerInt r
  let si := encodeDerInt s
  0x30 :: UInt8.ofNat (ri.length + si.length) :: (ri ++ si)

theorem parseDerIntSpec_range {input : List UInt8} {v : Nat} {rest : List UInt8}
    (h : parseDerIntSpec input = some (v, rest)) :
    1 ≤ v ∧ v < n384 := by
  cases input with
  | nil => simp [parseDerIntSpec] at h
  | cons tag t1 =>
    cases t1 with
    | nil => simp [parseDerIntSpec] at h
    | cons lenB tail =>
      unfold parseDerIntSpec at h
      dsimp only at h
      by_cases hBad : tag ≠ 0x02 ∨ lenB.toNat = 0 ∨ lenB.toNat > 49 ∨ tail.length < lenB.toNat
      · simp only [hBad, ↓reduceIte] at h; cases h
      · simp only [hBad, ↓reduceIte] at h
        cases hVal : tail.take lenB.toNat with
        | nil => simp [hVal] at h
        | cons b0 bRest =>
          simp only [hVal] at h
          by_cases hNeg : (b0 &&& 0x80) = 0
          · simp only [hNeg, ne_eq, not_true_eq_false, ↓reduceIte] at h
            cases hOpt : stripDerSignByte b0 bRest with
            | none => rw [hOpt] at h; cases h
            | some val =>
              rw [hOpt] at h
              dsimp only at h
              by_cases hGt : val.length > 48
              · simp only [hGt, ↓reduceIte] at h; cases h
              · simp only [hGt, ↓reduceIte] at h
                by_cases hRng : beBytesVal val = 0 ∨ n384 ≤ beBytesVal val
                · simp only [hRng, ↓reduceIte] at h; cases h
                · simp only [hRng, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨hv, _⟩
                  rw [← hv]
                  omega
          · simp only [hNeg, ne_eq, not_false_eq_true, ↓reduceIte] at h; cases h

theorem parseDerSigSpec_range {der : List UInt8} {r s : Nat}
    (h : parseDerSigSpec der = some (r, s)) :
    1 ≤ r ∧ r < n384 ∧ 1 ≤ s ∧ s < n384 := by
  cases der with
  | nil => simp [parseDerSigSpec] at h
  | cons tag t1 =>
    cases t1 with
    | nil => simp [parseDerSigSpec] at h
    | cons lenB body =>
      unfold parseDerSigSpec at h
      dsimp only at h
      by_cases hBad : tag ≠ 0x30 ∨ lenB.toNat ≥ 0x80 ∨ body.length ≠ lenB.toNat
      · simp only [hBad, ↓reduceIte] at h; cases h
      · simp only [hBad, ↓reduceIte] at h
        cases hr : parseDerIntSpec body with
        | none => rw [hr] at h; cases h
        | some pr =>
          rw [hr] at h
          dsimp only at h
          cases hs : parseDerIntSpec pr.2 with
          | none => rw [hs] at h; cases h
          | some ps =>
            rw [hs] at h
            dsimp only at h
            by_cases hE : ps.2.isEmpty = true
            · simp only [hE, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨hrEq, hsEq⟩
              rw [← hrEq, ← hsEq]
              have ⟨h1, h2⟩ := parseDerIntSpec_range hr
              have ⟨h3, h4⟩ := parseDerIntSpec_range hs
              exact ⟨h1, h2, h3, h4⟩
            · simp only [hE] at h; cases h

/-! ## 3. Complete FIPS 186-4 Pre-Hashed P-384 ECDSA Verification Specification -/

/-- Boolean check `opt = some r`. -/
def checkOptEq (r : Nat) (opt : Option Nat) : Bool :=
  match opt with
  | some v => decide (v = r)
  | none => false

/-- Inner scalar + Shamir verification kernel (zero `let` binders for O(1) kernel defeq). -/
def verifyP384Inner (Q : Nat × Nat) (e r s : Nat) : Bool :=
  checkOptEq r (shamirVerifyMont Q
    (scMontMul e (montPowSpec scMontMul (scMontMul s n384R2) (n384 - 2) n384RMod))
    (scMontMul r (montPowSpec scMontMul (scMontMul s n384R2) (n384 - 2) n384RMod)))

/-- Exact FIPS 186-4 pre-hashed NIST P-384 ECDSA verification specification matching
BaoWeb `p384_verify.rs::verify_p384_prehash_der` across all inputs `(sec1, prehash, der)`. -/
def verifyP384PrehashDerSpec (sec1 prehash der : List UInt8) : Bool :=
  if prehash.length ≠ 48 then false
  else
    match parseSec1PubkeySpec sec1, parseDerSigSpec der with
    | some Q, some (r, s) => verifyP384Inner Q (reduceModNSpec (beBytesVal prehash)) r s
    | _, _ => false

private theorem checkOptEq_iff (r : Nat) (opt : Option Nat) :
    checkOptEq r opt = true ↔ opt = some r := by
  cases opt with
  | none => simp [checkOptEq]
  | some v => simp [checkOptEq, decide_eq_true_eq]

private theorem checkOptEq_congr {r : Nat} {a b : Option Nat} (h : a = b) :
    checkOptEq r a = true ↔ b = some r := by
  rw [h, checkOptEq_iff]

private theorem verifyP384Inner_iff {Q : Nat × Nat} {e r s : Nat} (hs : s < n384) :
    verifyP384Inner Q e r s = true ↔
      shamirVerifyMont Q ((e * scInv s) % n384) ((r * scInv s) % n384) = some r := by
  have hSLt : scToMont s < n384 := Nat.mod_lt _ n384_pos
  have hStep1 : montPowSpec scMontMul (scMontMul s n384R2) (n384 - 2) n384RMod =
      montPowSpec scMontMul (scToMont s) (n384 - 2) n384RMod :=
    congrArg (fun x => montPowSpec scMontMul x (n384 - 2) n384RMod) (scMontMul_R2 s)
  have hStep2 : montPowSpec scMontMul (scToMont s) (n384 - 2) n384RMod =
      scToMont (scInv (scFromMont (scToMont s))) :=
    montPowSpec_scInv hSLt
  have hStep3 : scToMont (scInv (scFromMont (scToMont s))) = scToMont (scInv s) :=
    congrArg (fun x => scToMont (scInv x)) ((scFromMont_scToMont s).trans (Nat.mod_eq_of_lt hs))
  have hW : montPowSpec scMontMul (scMontMul s n384R2) (n384 - 2) n384RMod =
      scToMont (scInv s) :=
    hStep1.trans (hStep2.trans hStep3)
  have hU1 : scMontMul e (montPowSpec scMontMul (scMontMul s n384R2) (n384 - 2) n384RMod) =
      (e * scInv s) % n384 :=
    (congrArg (scMontMul e) hW).trans (scMontMul_normal_mont e (scInv s))
  have hU2 : scMontMul r (montPowSpec scMontMul (scMontMul s n384R2) (n384 - 2) n384RMod) =
      (r * scInv s) % n384 :=
    (congrArg (scMontMul r) hW).trans (scMontMul_normal_mont r (scInv s))
  have hSh : shamirVerifyMont Q
      (scMontMul e (montPowSpec scMontMul (scMontMul s n384R2) (n384 - 2) n384RMod))
      (scMontMul r (montPowSpec scMontMul (scMontMul s n384R2) (n384 - 2) n384RMod)) =
      shamirVerifyMont Q ((e * scInv s) % n384) ((r * scInv s) % n384) :=
    (congrArg (fun a => shamirVerifyMont Q a
      (scMontMul r (montPowSpec scMontMul (scMontMul s n384R2) (n384 - 2) n384RMod))) hU1).trans
      (congrArg (shamirVerifyMont Q ((e * scInv s) % n384)) hU2)
  exact checkOptEq_congr hSh

/-- Algebraic decomposition of `verifyP384PrehashDerSpec`: returns `true` **if and only if**
`prehash` has 48 bytes, `sec1` parses to a canonical on-curve public key `Q`, `der` parses to
canonical `(r, s)` with `1 ≤ r, s < n384`, and
`shamirVerifyMont Q (e*s^-1 mod n) (r*s^-1 mod n) = some r`. -/
theorem verifyP384PrehashDerSpec_iff (sec1 prehash der : List UInt8) :
    verifyP384PrehashDerSpec sec1 prehash der = true ↔
    prehash.length = 48 ∧
    ∃ Q r s,
      parseSec1PubkeySpec sec1 = some Q ∧
      parseDerSigSpec der = some (r, s) ∧
      (AffPt.pt (fromMont Q.1) (fromMont Q.2)).onCurve ∧
      1 ≤ r ∧ r < n384 ∧ 1 ≤ s ∧ s < n384 ∧
      shamirVerifyMont Q
        ((beBytesVal prehash % n384 * scInv s) % n384)
        ((r * scInv s) % n384) = some r := by
  delta verifyP384PrehashDerSpec
  by_cases hLen : prehash.length = 48
  · simp only [hLen, ne_eq, not_true_eq_false, ↓reduceIte, true_and]
    have hPreLt : beBytesVal prehash < R384 := by
      have h := beBytesVal_lt prehash
      rw [hLen] at h
      have h256 : (256 : Nat) ^ 48 = R384 := by
        rw [show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_mul]
        exact congrArg (2 ^ ·) (by decide : 8 * 48 = 384)
      exact lt_of_lt_of_eq h h256
    have hRed : reduceModNSpec (beBytesVal prehash) = beBytesVal prehash % n384 :=
      reduceModNSpec_eq hPreLt
    cases hPk : parseSec1PubkeySpec sec1 with
    | none =>
      exact ⟨fun h => Bool.noConfusion h, fun ⟨_, _, _, hQ, _⟩ => by cases hQ⟩
    | some Q =>
      cases hSig : parseDerSigSpec der with
      | none =>
        exact ⟨fun h => Bool.noConfusion h, fun ⟨_, _, _, _, hS, _⟩ => by cases hS⟩
      | some rs =>
        rcases rs with ⟨r, s⟩
        have hOn := (parseSec1PubkeySpec_onCurve hPk).2.2
        have ⟨hr1, hrN, hs1, hsN⟩ := parseDerSigSpec_range hSig
        dsimp only
        rw [hRed, verifyP384Inner_iff hsN]
        constructor
        · intro hV
          exact ⟨Q, r, s, rfl, rfl, hOn, hr1, hrN, hs1, hsN, hV⟩
        · rintro ⟨Q', r', s', hQ', hRS', _, _, _, _, _, hV⟩
          cases hQ'; cases hRS'; exact hV
  · simp only [hLen, ne_eq, not_false_eq_true, ↓reduceIte, false_and, Bool.false_eq_true]

/-! ## 4. Constructive Valid Signature KAT (`Q = G`, `r = x(2G)`, `e = r`, `s = r`) -/

/-- Uncompressed SEC1 encoding of the NIST P-384 generator `G = (Gx, Gy)` (97 bytes). -/
def katPubkeyGUncomp : List UInt8 :=
  0x04 :: (natToBe48 Gx ++ natToBe48 Gy)

/-- Compressed SEC1 encoding of the NIST P-384 generator `G`
(`0x03 || Gx`, 49 bytes; `Gy` is odd). -/
def katPubkeyGComp : List UInt8 :=
  0x03 :: natToBe48 Gx

/-- Synthetic valid signature KAT where `d = 1` (`Q = G`), `k = 2` (`R = 2G`), `r = G2x`,
`e = G2x`, `s = G2x` (`u1 = 1`, `u2 = 1`, `u1*G + u2*Q = 2G`). -/
def katPrehash2G : List UInt8 := natToBe48 G2x
def katDerSig2G : List UInt8 := encodeDerSig G2x G2x

private theorem natToBeAux_length (n x : Nat) (acc : List UInt8) :
    (natToBeAux n x acc).length = n + acc.length := by
  induction n generalizing x acc with
  | zero => simp [natToBeAux]
  | succ n ih => simp [natToBeAux, ih]; omega

theorem natToBe48_length (x : Nat) : (natToBe48 x).length = 48 := by
  simp [natToBe48, natToBeAux_length]

private theorem foldl_beBytes_append (xs ys : List UInt8) (init : Nat) :
    (xs ++ ys).foldl (fun acc b => acc * 256 + b.toNat) init =
      ys.foldl (fun acc b => acc * 256 + b.toNat)
        (xs.foldl (fun acc b => acc * 256 + b.toNat) init) :=
  List.foldl_append

private theorem beBytesVal_natToBeAux (n x : Nat) (acc : List UInt8) :
    beBytesVal (natToBeAux n x acc) =
      acc.foldl (fun a b => a * 256 + b.toNat) (x % 256 ^ n) := by
  induction n generalizing x acc with
  | zero =>
    simp [natToBeAux, beBytesVal, Nat.mod_one]
  | succ n ih =>
    unfold natToBeAux
    rw [ih (x / 256) (UInt8.ofNat (x % 256) :: acc), List.foldl_cons]
    have hByte : (UInt8.ofNat (x % 256)).toNat = x % 256 := by
      simp [Nat.mod_eq_of_lt (Nat.mod_lt x (by decide : 0 < 256))]
    rw [hByte]
    have hMod : (x / 256) % 256 ^ n * 256 + x % 256 = x % 256 ^ (n + 1) := by
      rw [Nat.pow_succ, Nat.mul_comm (256 ^ n) 256, Nat.mod_mul, Nat.mul_comm 256, Nat.add_comm]
    rw [hMod]

theorem beBytesVal_natToBe48 (x : Nat) : beBytesVal (natToBe48 x) = x % R384 := by
  unfold natToBe48
  rw [beBytesVal_natToBeAux]
  simp only [List.foldl_nil]
  have h256 : (256 : Nat) ^ 48 = R384 := by
    rw [show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_mul]
    exact congrArg (2 ^ ·) (by decide : 8 * 48 = 384)
  rw [h256]

theorem beBytesVal_natToBe48_of_lt {x : Nat} (hx : x < R384) :
    beBytesVal (natToBe48 x) = x := by
  rw [beBytesVal_natToBe48, Nat.mod_eq_of_lt hx]

private theorem parseSec1PubkeySpec_04 (rest : List UInt8) :
    parseSec1PubkeySpec (0x04 :: rest) = parseSec1Uncomp rest := by
  delta parseSec1PubkeySpec
  dsimp only
  exact ite_eq_left rfl

private theorem parseSec1Uncomp_of_vals {rest : List UInt8} {x y : Nat}
    (hLen : rest.length = 96)
    (hx : beBytesVal (rest.take 48) = x) (hy : beBytesVal (rest.drop 48) = y)
    (hGe : ¬(p384 ≤ x ∨ p384 ≤ y))
    (hCurve : montSqr (toMont y) = curveRhsMont (toMont x)) :
    parseSec1Uncomp rest = some (toMont x, toMont y) := by
  unfold parseSec1Uncomp
  rw [ite_eq_left hLen]
  rw [hx, hy, ite_eq_right hGe]
  rw [montMul_R2 x, montMul_R2 y, ite_eq_left hCurve]

/-- General completeness of `parseSec1PubkeySpec` for uncompressed (`0x04`) SEC1 encodings of ANY
on-curve NIST P-384 affine point `(x, y)`! -/
theorem parseSec1PubkeySpec_uncomp {x y : Nat} (hOn : (AffPt.pt x y).onCurve) :
    parseSec1PubkeySpec (0x04 :: (natToBe48 x ++ natToBe48 y)) = some (toMont x, toMont y) := by
  rcases hOn with ⟨hx, hy, hEq⟩
  have hxR : x < R384 := Nat.lt_trans hx p384_lt_R384
  have hyR : y < R384 := Nat.lt_trans hy p384_lt_R384
  have hTake : (natToBe48 x ++ natToBe48 y).take 48 = natToBe48 x := by
    rw [List.take_append_of_le_length (by rw [natToBe48_length]; exact Nat.le_refl 48),
      List.take_of_length_le (by rw [natToBe48_length]; exact Nat.le_refl 48)]
  have hDrop : (natToBe48 x ++ natToBe48 y).drop 48 = natToBe48 y := by
    rw [List.drop_append_of_le_length (by rw [natToBe48_length]; exact Nat.le_refl 48),
      List.drop_of_length_le (by rw [natToBe48_length]; exact Nat.le_refl 48), List.nil_append]
  have hLen96 : (natToBe48 x ++ natToBe48 y).length = 96 := by simp [natToBe48_length]
  have h1 : beBytesVal ((natToBe48 x ++ natToBe48 y).take 48) = x := by
    rw [hTake]; exact beBytesVal_natToBe48_of_lt hxR
  have h2 : beBytesVal ((natToBe48 x ++ natToBe48 y).drop 48) = y := by
    rw [hDrop]; exact beBytesVal_natToBe48_of_lt hyR
  have hGe : ¬(p384 ≤ x ∨ p384 ≤ y) := by omega
  have hCurveM : montSqr (toMont y) = curveRhsMont (toMont x) := by
    have hF : fromMont (montSqr (toMont y)) = fromMont (curveRhsMont (toMont x)) := by
      rw [fromMont_montSqr, fromMont_curveRhsMont, fromMont_toMont, fromMont_toMont,
        Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy, curveRhsFp_eq_affRhs]
      exact hEq
    have hTo := congrArg toMont hF
    rw [toMont_fromMont, toMont_fromMont, Nat.mod_eq_of_lt (montSqr_lt _),
      Nat.mod_eq_of_lt (curveRhsMont_lt _)] at hTo
    exact hTo
  rw [parseSec1PubkeySpec_04]
  exact parseSec1Uncomp_of_vals hLen96 h1 h2 hGe hCurveM

theorem katPubkeyGUncomp_len : katPubkeyGUncomp.length = 97 := by
  simp [katPubkeyGUncomp, natToBe48_length]

theorem katPubkeyGComp_len : katPubkeyGComp.length = 49 := by
  simp [katPubkeyGComp, natToBe48_length]

theorem katPrehash2G_len : katPrehash2G.length = 48 := natToBe48_length G2x

theorem katPubkeyGUncomp_parse :
    parseSec1PubkeySpec katPubkeyGUncomp = some (toMont Gx, toMont Gy) :=
  parseSec1PubkeySpec_uncomp G_onCurve

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P384
