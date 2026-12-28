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

private theorem parseSec1CompressedAux_onCurve {xM ym0 xm ym : Nat} {tag : UInt8}
    (hXmLt : xM < p384) (hYm0Lt : ym0 < p384)
    (h : parseSec1CompressedAux xM (curveRhsMont xM) ym0 tag = some (xm, ym)) :
    xm < p384 ∧ ym < p384 ∧ (AffPt.pt (fromMont xm) (fromMont ym)).onCurve := by
  unfold parseSec1CompressedAux at h
  split at h
  · cases h
  · rename_i hSqr
    have hSqr' : montSqr ym0 = curveRhsMont xM := Decidable.of_not_not hSqr
    have hF : fpSqr (fromMont ym0) = curveRhsFp (fromMont xM) := by
      have hf := congrArg fromMont hSqr'
      rwa [fromMont_montSqr, fromMont_curveRhsMont] at hf
    simp only [] at h
    split at h
    · split at h
      · cases h
      · injection h with hEq
        injection hEq with hxm hym
        subst hxm hym
        refine ⟨hXmLt, fpSub_lt _ _, ?_⟩
        rw [show fromMont (fpSub 0 ym0) = fpOpp (fromMont ym0) by
          rw [fromMont_fpSub, fromMont_zero]
          simp [fpSub, fpOpp]]
        exact (curveRhsFp_eq_onCurve (fromMont_lt _) (Nat.mod_lt _ p384_pos)).mp
          ((fpSqr_fpOpp _).trans hF)
    · injection h with hEq
      injection hEq with hxm hym
      subst hxm hym
      exact ⟨hXmLt, hYm0Lt, (curveRhsFp_eq_onCurve (fromMont_lt _) (fromMont_lt _)).mp hF⟩

/-- Every SEC1 public key accepted by `parseSec1PubkeySpec` decodes to a canonical on-curve NIST
P-384 affine point `(fromMont xm, fromMont ym)` matching `AffPt.onCurve`. -/
theorem parseSec1PubkeySpec_onCurve {sec1 : List UInt8} {xm ym : Nat}
    (h : parseSec1PubkeySpec sec1 = some (xm, ym)) :
    xm < p384 ∧ ym < p384 ∧ (AffPt.pt (fromMont xm) (fromMont ym)).onCurve := by
  cases sec1 with
  | nil => simp [parseSec1PubkeySpec] at h
  | cons tag rest =>
    unfold parseSec1PubkeySpec at h
    simp only [] at h
    split at h
    · unfold parseSec1Uncomp at h
      simp only [] at h
      split at h
      · split at h
        · cases h
        · split at h
          · rename_i hEq
            injection h with hP
            injection hP with hxm hym
            subst hxm hym
            have hF := congrArg fromMont hEq
            rw [fromMont_montSqr, fromMont_curveRhsMont] at hF
            exact ⟨montMul_lt _ _, montMul_lt _ _,
              (curveRhsFp_eq_onCurve (fromMont_lt _) (fromMont_lt _)).mp hF⟩
          · cases h
      · cases h
    · split at h
      · split at h
        · split at h
          · cases h
          · have hYm0Lt : montPowSpec montMul (curveRhsMont (montMul (beBytesVal rest) p384R2))
                p384Plus1Div4 p384RMod < p384 := by
              simpa [p384R_mod_eq] using (montPowSpec_fromMont (mul :=
                montMul) p384_pos p384R_mul_RInv
                (fun _ _ _ _ => rfl) (curveRhsMont_lt _) (by decide)).1
            exact parseSec1CompressedAux_onCurve (montMul_lt _ _) hYm0Lt h
        · cases h
      · cases h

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
  unfold parseDerIntSpec at h
  rcases input with _ | ⟨tag, _ | ⟨lenB, tail⟩⟩ <;> try cases h
  simp only [] at h
  split at h
  · cases h
  cases hVal : tail.take lenB.toNat with
  | nil => simp [hVal] at h
  | cons b0 bRest =>
    simp only [hVal] at h
    split at h
    · cases h
    cases hOpt : stripDerSignByte b0 bRest with
    | none => simp [hOpt] at h
    | some val =>
      simp only [hOpt] at h
      split at h
      · cases h
      split at h
      · cases h
      rename_i hRng
      injection h with hP
      injection hP with hv _
      subst hv
      omega

theorem parseDerSigSpec_range {der : List UInt8} {r s : Nat}
    (h : parseDerSigSpec der = some (r, s)) :
    1 ≤ r ∧ r < n384 ∧ 1 ≤ s ∧ s < n384 := by
  unfold parseDerSigSpec at h
  rcases der with _ | ⟨tag, _ | ⟨lenB, body⟩⟩ <;> try cases h
  dsimp only at h
  split at h
  · cases h
  cases hr : parseDerIntSpec body with
  | none => simp [hr] at h
  | some pr =>
    simp only [hr] at h
    cases hs : parseDerIntSpec pr.2 with
    | none => simp [hs] at h
    | some ps =>
      simp only [hs] at h
      split at h
      · injection h with hP
        injection hP with hrEq hsEq
        subst hrEq hsEq
        exact ⟨(parseDerIntSpec_range hr).1, (parseDerIntSpec_range hr).2,
          (parseDerIntSpec_range hs).1, (parseDerIntSpec_range hs).2⟩
      · cases h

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

private theorem verifyP384Inner_iff {Q : Nat × Nat} {e r s : Nat} (hs : s < n384) :
    verifyP384Inner Q e r s = true ↔
      shamirVerifyMont Q ((e * scInv s) % n384) ((r * scInv s) % n384) = some r := by
  have hW : montPowSpec scMontMul (scMontMul s n384R2) (n384 - 2) n384RMod =
      scToMont (scInv s) := by
    have hSLt : scToMont s < n384 := Nat.mod_lt _ n384_pos
    rw [scMontMul_R2, montPowSpec_scInv hSLt, scFromMont_scToMont, Nat.mod_eq_of_lt hs]
  unfold verifyP384Inner
  rw [hW, scMontMul_normal_mont, scMontMul_normal_mont]
  cases shamirVerifyMont Q ((e * scInv s) % n384) ((r * scInv s) % n384) <;>
    simp [checkOptEq, decide_eq_true_eq]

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
    have hPreLt : beBytesVal prehash < R384 :=
      lt_of_lt_of_eq (hLen ▸ beBytesVal_lt prehash) (by
        rw [show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_mul]
        rfl)
    cases hPk : parseSec1PubkeySpec sec1 with
    | none => exact ⟨fun h => Bool.noConfusion h, fun ⟨_, _, _, hQ, _⟩ => by cases hQ⟩
    | some Q =>
      cases hSig : parseDerSigSpec der with
      | none => exact ⟨fun h => Bool.noConfusion h, fun ⟨_, _, _, _, hS, _⟩ => by cases hS⟩
      | some rs =>
        rcases rs with ⟨r, s⟩
        have ⟨hr1, hrN, hs1, hsN⟩ := parseDerSigSpec_range hSig
        dsimp only
        rw [reduceModNSpec_eq hPreLt, verifyP384Inner_iff hsN]
        exact ⟨fun hV => ⟨Q, r, s, rfl, rfl, (parseSec1PubkeySpec_onCurve hPk).2.2,
          hr1, hrN, hs1, hsN, hV⟩,
          fun ⟨_, _, _, hQ', hRS', _, _, _, _, _, hV⟩ => by
            cases hQ'
            cases hRS'
            exact hV⟩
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
  | succ n ih =>
    simp [natToBeAux, ih]
    omega

theorem natToBe48_length (x : Nat) : (natToBe48 x).length = 48 := by
  simp [natToBe48, natToBeAux_length]

private theorem beBytesVal_natToBeAux (n x : Nat) (acc : List UInt8) :
    beBytesVal (natToBeAux n x acc) =
      acc.foldl (fun a b => a * 256 + b.toNat) (x % 256 ^ n) := by
  induction n generalizing x acc with
  | zero => simp [natToBeAux, beBytesVal, Nat.mod_one]
  | succ n ih =>
    unfold natToBeAux
    rw [ih (x / 256) (UInt8.ofNat (x % 256) :: acc), List.foldl_cons,
      show (UInt8.ofNat (x % 256)).toNat = x % 256 by
        simp [Nat.mod_eq_of_lt (Nat.mod_lt x (by decide : 0 < 256))],
      show (x / 256) % 256 ^ n * 256 + x % 256 = x % 256 ^ (n + 1) by
        rw [Nat.pow_succ, Nat.mul_comm (256 ^ n) 256, Nat.mod_mul, Nat.mul_comm 256, Nat.add_comm]]

theorem beBytesVal_natToBe48 (x : Nat) : beBytesVal (natToBe48 x) = x % R384 := by
  unfold natToBe48
  rw [beBytesVal_natToBeAux]
  simp only [List.foldl_nil]
  rw [show (256 : Nat) ^ 48 = R384 by
    rw [show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_mul]
    rfl]

theorem beBytesVal_natToBe48_of_lt {x : Nat} (hx : x < R384) :
    beBytesVal (natToBe48 x) = x := by
  rw [beBytesVal_natToBe48, Nat.mod_eq_of_lt hx]

/-- General completeness of `parseSec1PubkeySpec` for uncompressed (`0x04`) SEC1 encodings of ANY
on-curve NIST P-384 affine point `(x, y)`! -/
theorem parseSec1PubkeySpec_uncomp {x y : Nat} (hOn : (AffPt.pt x y).onCurve) :
    parseSec1PubkeySpec (0x04 :: (natToBe48 x ++ natToBe48 y)) = some (toMont x, toMont y) := by
  rcases hOn with ⟨hx, hy, hEq⟩
  have hTake : (natToBe48 x ++ natToBe48 y).take 48 = natToBe48 x := by
    rw [List.take_append_of_le_length (by
        rw [natToBe48_length]
        exact Nat.le_refl 48),
      List.take_of_length_le (by
          rw [natToBe48_length]
          exact Nat.le_refl 48)]
  have hDrop : (natToBe48 x ++ natToBe48 y).drop 48 = natToBe48 y := by
    rw [List.drop_append_of_le_length (by
        rw [natToBe48_length]
        exact Nat.le_refl 48),
      List.drop_of_length_le (by
          rw [natToBe48_length]
          exact Nat.le_refl 48), List.nil_append]
  have hCurveM : montSqr (toMont y) = curveRhsMont (toMont x) := by
    have hTo := congrArg toMont (by
      rw [fromMont_montSqr, fromMont_curveRhsMont, fromMont_toMont, fromMont_toMont,
        Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy, curveRhsFp_eq_affRhs]
      exact hEq : fromMont (montSqr (toMont y)) = fromMont (curveRhsMont (toMont x)))
    rwa [toMont_fromMont, toMont_fromMont, Nat.mod_eq_of_lt (montSqr_lt _),
      Nat.mod_eq_of_lt (curveRhsMont_lt _)] at hTo
  delta parseSec1PubkeySpec
  dsimp only
  rw [ite_eq_left rfl]
  unfold parseSec1Uncomp
  rw [ite_eq_left (by simp [natToBe48_length]), hTake, hDrop,
    beBytesVal_natToBe48_of_lt (Nat.lt_trans hx p384_lt_R384),
    beBytesVal_natToBe48_of_lt (Nat.lt_trans hy p384_lt_R384),
    ite_eq_right (by omega), montMul_R2, montMul_R2, ite_eq_left hCurveM]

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
