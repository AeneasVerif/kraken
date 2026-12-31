/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Math.MlKemNttMath
import LeanQbe.T.Examples.BoringSsl.Proofs.Ref.MlKem768

/-!
# FIPS 203 ML-KEM-{512, 768, 1024} Parameterized Spec & Firmware Primitives (`MlKemParamMath`)

Pure mathematical foundation (`<= std3`, `0` sorry, `0` Kraken TCB types) building on
`BoringSsl.Ref.MlKem768`, `MlKemPlantardMath`, and `MlKemNttMath`:
1. `MlKemParams` for ML-KEM-{512, 768, 1024} (`k ∈ {2, 3, 4}`) and exact equivalence of
   `mlkem768` with `BoringSsl.Ref.MlKem768`.
2. Pure algebraic (`omega`) exactness proofs for FIPS 203 `Compress_d`/`Decompress_d`
   (`d ∈ {1, 4, 5, 10, 11}`) across all Bao1x suites (`k4_row4`/`k4_split4`/`k4_mlkem3`,
   `k4_1bio`, and `k3_bio_only_turbo` canonical + 0-mod-`q` CBD₂+Comp ranges).
3. Bit-parallel SWAR `CBD_2` (nibble + 32-bit 8-lane word isolation), SWAR `CBD_3`, and
   branchless 32-bit `dec12_chk` sign-bit soundness.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Math

open LeanQbe.T.Examples.BoringSsl.Ref.MlKem768

@[expose] public section

/-! ## 1. FIPS 203 Parameter Sets (`ML-KEM-{512, 768, 1024}`) & `MlKem768` Equivalence -/

/-- FIPS 203 Table 2 parameter set for ML-KEM (`q = 3329`, `n = 256`, `η₂ = 2`). -/
structure MlKemParams where
  k : Nat
  eta1 : Nat
  eta2 : Nat
  du : Nat
  dv : Nat
  deriving DecidableEq, Repr

/-- FIPS 203 ML-KEM-512 (`k = 2, η₁ = 3, η₂ = 2, d_u = 10, d_v = 4`). -/
def mlkem512 : MlKemParams := ⟨2, 3, 2, 10, 4⟩

/-- FIPS 203 ML-KEM-768 (`k = 3, η₁ = 2, η₂ = 2, d_u = 10, d_v = 4`). -/
def mlkem768 : MlKemParams := ⟨3, 2, 2, 10, 4⟩

/-- FIPS 203 ML-KEM-1024 (`k = 4, η₁ = 2, η₂ = 2, d_u = 11, d_v = 5`). -/
def mlkem1024 : MlKemParams := ⟨4, 2, 2, 11, 5⟩

def MlKemParams.ekBytes (p : MlKemParams) : Nat := 384 * p.k + 32
def MlKemParams.dkPkeBytes (p : MlKemParams) : Nat := 384 * p.k
def MlKemParams.dkBytes (p : MlKemParams) : Nat := 768 * p.k + 96
def MlKemParams.ctBytes (p : MlKemParams) : Nat := 32 * (p.du * p.k + p.dv)
def MlKemParams.ssBytes (_p : MlKemParams) : Nat := 32

/-- FIPS 203 §4.1 `PRF_η(s, b) = SHAKE256(s || [b], 64 * η)`. -/
def prfEta (eta : Nat) (seed32 : List UInt8) (ctr : UInt8) : List UInt8 :=
  shake256 (64 * eta) (seed32 ++ [ctr])

/-- FIPS 203 Algorithm 8 (`SamplePolyCBD_η`, `η ∈ {2, 3}`, `64 * η`-byte input). -/
def samplePolyCBD (eta : Nat) (bs : List UInt8) : Poly :=
  let bits := bytesToBits (bs.take (64 * eta))
  (List.range mlkemN).map fun i =>
    let x := (List.range eta).foldl (fun acc j => acc + bits.getD (2 * eta * i + j) 0) 0
    let y := (List.range eta).foldl (fun acc j => acc + bits.getD (2 * eta * i + eta + j) 0) 0
    (x + mlkemQ - y) % mlkemQ

/-- Parameterized module vector addition of rank `k`. -/
def vecAddK (k : Nat) (a b : PolyVec) : PolyVec :=
  (List.range k).map fun i => polyAdd (a.getD i polyZero) (b.getD i polyZero)

/-- Parameterized NTT-domain inner product of rank `k`. -/
def vecInnerProdNTTK (k : Nat) (u v : PolyVec) : Poly :=
  (List.range k).foldl
    (fun acc i => polyAdd acc (multiplyNTTs (u.getD i polyZero) (v.getD i polyZero)))
    polyZero

/-- Parameterized NTT-domain matrix-vector product `A · s` of rank `k`. -/
def matVecMulNTTK (k : Nat) (a : PolyMat) (s : PolyVec) : PolyVec :=
  (List.range k).map fun i => vecInnerProdNTTK k (a.getD i []) s

/-- Parameterized NTT-domain transposed matrix-vector product `Aᵀ · r` of rank `k`. -/
def matTransVecMulNTTK (k : Nat) (a : PolyMat) (r : PolyVec) : PolyVec :=
  (List.range k).map fun i =>
    let col := (List.range k).map fun j => (a.getD j []).getD i polyZero
    vecInnerProdNTTK k col r

/-- Parameterized `ByteEncode_d` for a length-`k` polynomial vector. -/
def vecByteEncodeK (k d : Nat) (v : PolyVec) : List UInt8 :=
  ((List.range k).map fun i => byteEncode d (v.getD i polyZero)).flatten

/-- Parameterized `ByteDecode_d` for a length-`k` polynomial vector. -/
def vecByteDecodeK (k d : Nat) (bs : List UInt8) : PolyVec :=
  let step := 32 * d
  (List.range k).map fun i => byteDecode d ((bs.drop (i * step)).take step)

/-- Parameterized strict 12-bit vector decoding (FIPS 203 §7.2 encapsulation-key check). -/
def vecByteDecode12CheckedK (k : Nat) (bs : List UInt8) : Option PolyVec :=
  if bs.length != k * 384 then none
  else
    ((List.range k).map fun i => byteDecode12Checked ((bs.drop (i * 384)).take 384)).mapM id

/-- Parameterized public matrix expansion `Â[i][j] = SampleNTT(rho || j || i)` for rank `k`. -/
def expandMatrixAK (k : Nat) (rho : List UInt8) : Option PolyMat :=
  ((List.range k).map fun i =>
    ((List.range k).map fun j => sampleNTT rho (UInt8.ofNat j) (UInt8.ofNat i)).mapM id).mapM id

/-- Parameterized FIPS 203 Algorithm 13 (`K-PKE.KeyGen`). -/
def kpkeKeyGenP (p : MlKemParams) (d : List UInt8) : Option (List UInt8 × List UInt8) :=
  if d.length != 32 then none
  else
    let g := sha3_512 (d ++ [UInt8.ofNat p.k])
    let rho := g.take 32
    let sigma := g.drop 32
    match expandMatrixAK p.k rho with
    | none => none
    | some matA =>
      let s := (List.range p.k).map fun i =>
        samplePolyCBD p.eta1 (prfEta p.eta1 sigma (UInt8.ofNat i))
      let e := (List.range p.k).map fun i =>
        samplePolyCBD p.eta1 (prfEta p.eta1 sigma (UInt8.ofNat (p.k + i)))
      let tHat := vecAddK p.k (matVecMulNTTK p.k matA (vecNtt s)) (vecNtt e)
      some (vecByteEncodeK p.k 12 tHat ++ rho, vecByteEncodeK p.k 12 (vecNtt s))

/-- Parameterized FIPS 203 Algorithm 14 (`K-PKE.Encrypt`). -/
def kpkeEncryptP (p : MlKemParams) (ekPke msg32 rand32 : List UInt8) : Option (List UInt8) :=
  if ekPke.length != p.ekBytes || msg32.length != 32 || rand32.length != 32 then none
  else
    match vecByteDecode12CheckedK p.k (ekPke.take p.dkPkeBytes) with
    | none => none
    | some tHat =>
      let rho := ekPke.drop p.dkPkeBytes
      match expandMatrixAK p.k rho with
      | none => none
      | some matA =>
        let r := (List.range p.k).map fun i =>
          samplePolyCBD p.eta1 (prfEta p.eta1 rand32 (UInt8.ofNat i))
        let e1 := (List.range p.k).map fun i =>
          samplePolyCBD p.eta2 (prfEta p.eta2 rand32 (UInt8.ofNat (p.k + i)))
        let e2 := samplePolyCBD p.eta2 (prfEta p.eta2 rand32 (UInt8.ofNat (2 * p.k)))
        let rHat := vecNtt r
        let u := vecAddK p.k (vecInvNtt (matTransVecMulNTTK p.k matA rHat)) e1
        let mu := polyDecompress 1 (byteDecode 1 msg32)
        let v := polyAdd (polyAdd (invNtt (vecInnerProdNTTK p.k tHat rHat)) e2) mu
        let c1 := vecByteEncodeK p.k p.du (vecCompress p.du u)
        let c2 := byteEncode p.dv (polyCompress p.dv v)
        some (c1 ++ c2)

/-- Parameterized FIPS 203 Algorithm 15 (`K-PKE.Decrypt`). -/
def kpkeDecryptP (p : MlKemParams) (dkPke ct : List UInt8) : Option (List UInt8) :=
  if dkPke.length != p.dkPkeBytes || ct.length != p.ctBytes then none
  else
    let c1Len := 32 * p.du * p.k
    let u := vecDecompress p.du (vecByteDecodeK p.k p.du (ct.take c1Len))
    let v := polyDecompress p.dv (byteDecode p.dv (ct.drop c1Len))
    let sHat := vecByteDecodeK p.k 12 dkPke
    let w := polySub v (invNtt (vecInnerProdNTTK p.k sHat (vecNtt u)))
    some (byteEncode 1 (polyCompress 1 w))

/-- Parameterized FIPS 203 Algorithm 16 (`ML-KEM.KeyGen_internal`). -/
def mlkemKeyGenInternalP (p : MlKemParams) (d z : List UInt8) :
    Option (List UInt8 × List UInt8) :=
  if d.length != 32 || z.length != 32 then none
  else
    match kpkeKeyGenP p d with
    | none => none
    | some (ek, dkPke) => some (ek, dkPke ++ ek ++ sha3_256 ek ++ z)

/-- Parameterized FIPS 203 Algorithm 17 (`ML-KEM.Encaps_internal`). -/
def mlkemEncapsInternalP (p : MlKemParams) (ek m : List UInt8) :
    Option (List UInt8 × List UInt8) :=
  if ek.length != p.ekBytes || m.length != 32 then none
  else
    let kr := sha3_512 (m ++ sha3_256 ek)
    match kpkeEncryptP p ek m (kr.drop 32) with
    | none => none
    | some ct => some (ct, kr.take 32)

/-- Parameterized FIPS 203 Algorithm 18 (`ML-KEM.Decaps_internal`). -/
def mlkemDecapsInternalP (p : MlKemParams) (dk ct : List UInt8) : Option (List UInt8) :=
  if dk.length != p.dkBytes || ct.length != p.ctBytes then none
  else
    let dkPke := dk.take p.dkPkeBytes
    let ekPke := (dk.drop p.dkPkeBytes).take p.ekBytes
    let h := (dk.drop (p.dkPkeBytes + p.ekBytes)).take 32
    let z := dk.drop (p.dkPkeBytes + p.ekBytes + 32)
    match kpkeDecryptP p dkPke ct with
    | none => none
    | some m' =>
      let kr' := sha3_512 (m' ++ h)
      let kBar := kdfJ (z ++ ct)
      match kpkeEncryptP p ekPke m' (kr'.drop 32) with
      | none => some kBar
      | some ct' => some (if ct == ct' then kr'.take 32 else kBar)

theorem mlkem512_sizes :
    mlkem512.ekBytes = 800 ∧ mlkem512.dkPkeBytes = 768 ∧
    mlkem512.dkBytes = 1632 ∧ mlkem512.ctBytes = 768 := by decide

theorem mlkem768_sizes :
    mlkem768.ekBytes = mlkem768EkBytes ∧ mlkem768.dkPkeBytes = mlkem768DkPkeBytes ∧
    mlkem768.dkBytes = mlkem768DkBytes ∧ mlkem768.ctBytes = mlkem768CtBytes := by decide

theorem mlkem1024_sizes :
    mlkem1024.ekBytes = 1568 ∧ mlkem1024.dkPkeBytes = 1536 ∧
    mlkem1024.dkBytes = 3168 ∧ mlkem1024.ctBytes = 1568 := by decide

theorem mlkem768_params_eq :
    mlkem768.k = mlkemK ∧ mlkem768.eta1 = mlkemEta1 ∧ mlkem768.eta2 = mlkemEta2 ∧
    mlkem768.du = mlkemDu ∧ mlkem768.dv = mlkemDv := by decide

theorem prfEta_two_eq : prfEta 2 = prfEta2 := rfl

theorem samplePolyCBD_two_eq (bs : List UInt8) :
    samplePolyCBD 2 bs = samplePolyCBD2 bs := by
  unfold samplePolyCBD samplePolyCBD2
  have hr : List.range 2 = [0, 1] := rfl
  simp only [hr, List.foldl_cons, List.foldl_nil, Nat.zero_add, Nat.add_zero]

theorem vecAddK_three_eq : vecAddK 3 = vecAdd := rfl
theorem vecInnerProdNTTK_three_eq : vecInnerProdNTTK 3 = vecInnerProdNTT := rfl
theorem matVecMulNTTK_three_eq : matVecMulNTTK 3 = matVecMulNTT := rfl
theorem matTransVecMulNTTK_three_eq : matTransVecMulNTTK 3 = matTransVecMulNTT := rfl
theorem vecByteEncodeK_three_eq : vecByteEncodeK 3 = vecByteEncode := rfl
theorem vecByteDecodeK_three_eq : vecByteDecodeK 3 = vecByteDecode := rfl

private theorem option_mapM_id_three {α : Type} (a b c : Option α) :
    [a, b, c].mapM id =
      match a, b, c with
      | some x, some y, some z => some [x, y, z]
      | _, _, _ => none := by
  cases a <;> cases b <;> cases c <;> rfl

theorem vecByteDecode12CheckedK_three_eq (bs : List UInt8) :
    vecByteDecode12CheckedK 3 bs = vecByteDecode12Checked bs := by
  unfold vecByteDecode12CheckedK vecByteDecode12Checked mlkemK
  dsimp only
  have hr : List.range 3 = [0, 1, 2] := rfl
  simp only [hr, List.map_cons, List.map_nil, Nat.zero_mul, List.drop_zero,
    Nat.one_mul, show 2 * 384 = 768 from rfl, option_mapM_id_three]
  split
  · rfl
  · cases byteDecode12Checked (bs.take 384) <;>
    cases byteDecode12Checked ((bs.drop 384).take 384) <;>
    cases byteDecode12Checked ((bs.drop 768).take 384) <;> rfl

theorem expandMatrixAK_three_eq (rho : List UInt8) :
    expandMatrixAK 3 rho = expandMatrixA rho := by
  unfold expandMatrixAK expandMatrixA
  have hr : List.range 3 = [0, 1, 2] := rfl
  simp only [hr, List.map_cons, List.map_nil, option_mapM_id_three]
  grind

theorem kpkeKeyGenP_768_eq (d : List UInt8) :
    kpkeKeyGenP mlkem768 d = kpkeKeyGen d := by
  unfold kpkeKeyGenP kpkeKeyGen
  dsimp only [mlkem768, mlkemK]
  simp only [expandMatrixAK_three_eq, vecAddK_three_eq, matVecMulNTTK_three_eq,
    vecByteEncodeK_three_eq, prfEta_two_eq, samplePolyCBD_two_eq]
  split
  · rfl
  · cases expandMatrixA ((sha3_512 (d ++ [UInt8.ofNat 3])).take 32) <;> rfl

theorem kpkeEncryptP_768_eq (ekPke msg32 rand32 : List UInt8) :
    kpkeEncryptP mlkem768 ekPke msg32 rand32 = kpkeEncrypt ekPke msg32 rand32 := by
  unfold kpkeEncryptP kpkeEncrypt
  have hs := mlkem768_sizes
  rw [hs.1, hs.2.1]
  dsimp only [mlkem768, mlkemK, mlkemDu, mlkemDv]
  simp only [vecByteDecode12CheckedK_three_eq, expandMatrixAK_three_eq, vecAddK_three_eq,
    matTransVecMulNTTK_three_eq, vecInnerProdNTTK_three_eq, vecByteEncodeK_three_eq,
    prfEta_two_eq, samplePolyCBD_two_eq]
  split
  · rfl
  · cases vecByteDecode12Checked (ekPke.take mlkem768DkPkeBytes)
    · rfl
    · cases expandMatrixA (ekPke.drop mlkem768DkPkeBytes) <;> rfl

theorem kpkeDecryptP_768_eq (dkPke ct : List UInt8) :
    kpkeDecryptP mlkem768 dkPke ct = kpkeDecrypt dkPke ct := by
  unfold kpkeDecryptP kpkeDecrypt
  have hs := mlkem768_sizes
  rw [hs.2.1, hs.2.2.2]
  dsimp only [mlkem768, mlkemK, mlkemDu, mlkemDv]
  simp only [vecByteDecodeK_three_eq, vecInnerProdNTTK_three_eq]

theorem mlkemKeyGenInternalP_768_eq (d z : List UInt8) :
    mlkemKeyGenInternalP mlkem768 d z = mlkem768KeyGenInternal d z := by
  unfold mlkemKeyGenInternalP mlkem768KeyGenInternal
  dsimp only
  rw [kpkeKeyGenP_768_eq]
  split
  · rfl
  · cases kpkeKeyGen d <;> rfl

theorem mlkemEncapsInternalP_768_eq (ek m : List UInt8) :
    mlkemEncapsInternalP mlkem768 ek m = mlkem768EncapsInternal ek m := by
  unfold mlkemEncapsInternalP mlkem768EncapsInternal
  have hs := mlkem768_sizes
  rw [hs.1]
  dsimp only
  rw [kpkeEncryptP_768_eq]
  split
  · rfl
  · cases kpkeEncrypt ek m ((sha3_512 (m ++ sha3_256 ek)).drop 32) <;> rfl

theorem mlkemDecapsInternalP_768_eq (dk ct : List UInt8) :
    mlkemDecapsInternalP mlkem768 dk ct = mlkem768DecapsInternal dk ct := by
  unfold mlkemDecapsInternalP mlkem768DecapsInternal
  have hs := mlkem768_sizes
  rw [hs.1, hs.2.1, hs.2.2.1, hs.2.2.2]
  dsimp only
  simp only [kpkeDecryptP_768_eq, kpkeEncryptP_768_eq]
  split
  · rfl
  · cases kpkeDecrypt (dk.take mlkem768DkPkeBytes) ct
    · rfl
    · rename_i m'
      cases kpkeEncrypt ((dk.drop mlkem768DkPkeBytes).take mlkem768EkBytes) m'
          ((sha3_512 (m' ++ (dk.drop (mlkem768DkPkeBytes + mlkem768EkBytes)).take 32)).drop 32) <;>
        rfl

/-! ## 2. FIPS 203 `Compress_d` / `Decompress_d` Algebraic Soundness -/

/-- Firmware shift-multiply compression constant `M_COMP = ⌊2^32 / 3329⌋ + 1 = 0x0013afb8`. -/
def mlkemMComp : Nat := 1290168

/-- Exact `k4_row4`/`k4_split4`/`k4_mlkem3` shift-mul `Compress_d`. -/
def compressShiftMul (d x : Nat) : Nat :=
  (((x * 2 ^ d + mlkemHalfQ) * mlkemMComp) / 2 ^ 32) % 2 ^ d

/-- Exact affine shift-mul `Compress_d` (`k4_1bio` & `k3_bio_only_turbo`). -/
def compressAffine32 (d M B x : Nat) : Nat :=
  ((x * M + B) % 2 ^ 32) / 2 ^ (32 - d)

/-- Exact integer-division equivalence between FIPS 203 `compress d x` and the odd-`q`
half-`q` form `((x * 2^d + 1664) / 3329) % 2^d`. -/
theorem compress_eq_halfQ_div (d x : Nat) :
    compress d x = ((x * 2 ^ d + mlkemHalfQ) / mlkemQ) % 2 ^ d := by
  unfold compress mlkemQ mlkemHalfQ
  have hsh : x * 2 ^ (d + 1) = 2 * (x * 2 ^ d) := by
    rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm (x * 2 ^ d) 2]
  rw [hsh]
  congr 1
  omega

private theorem pin_y_mod_d (d inv2d k : Nat) (y r : Nat) (hy : y < mlkemQ)
    (hinv : 2 ^ d * inv2d = 1 + k * 3329) (hr : (y * 2 ^ d + mlkemHalfQ) % mlkemQ = r) :
    y = ((r + 1665) * inv2d) % mlkemQ := by
  unfold mlkemQ mlkemHalfQ at *
  have h4 : (((y * 2 ^ d + 1664) % 3329 + 1665) * inv2d) % 3329 =
      ((y * 2 ^ d + 1664 + 1665) * inv2d) % 3329 := by
    rw [Nat.mul_mod, Nat.add_mod ((y * 2 ^ d + 1664) % 3329), Nat.mod_mod,
      ← Nat.add_mod, ← Nat.mul_mod]
  have h5 : (y * 2 ^ d + 1664 + 1665) * inv2d = y + (y * k + inv2d) * 3329 := by
    have hm : y * (2 ^ d * inv2d) = y + y * k * 3329 := by
      rw [hinv, Nat.mul_add, Nat.mul_one, Nat.mul_assoc]
    calc (y * 2 ^ d + 1664 + 1665) * inv2d = y * (2 ^ d * inv2d) + 3329 * inv2d := by grind
    _ = y + (y * k + inv2d) * 3329 := by
      rw [hm]
      grind
  rw [← hr, h4, h5, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hy]

private theorem pin_y_mod_10 (y r : Nat) (hy : y < mlkemQ)
    (hr : (y * 2 ^ 10 + mlkemHalfQ) % mlkemQ = r) :
    y = ((r + 1665) * 829) % mlkemQ :=
  pin_y_mod_d 10 829 255 y r hy (by decide) hr

private theorem pin_y_mod_11 (y r : Nat) (hy : y < mlkemQ)
    (hr : (y * 2 ^ 11 + mlkemHalfQ) % mlkemQ = r) :
    y = ((r + 1665) * 2079) % mlkemQ :=
  pin_y_mod_d 11 2079 1279 y r hy (by decide) hr

private theorem shiftMul_div_eq (y : Nat)
    (hrem : (y / 3329) * 1976 + (y % 3329) * 1290168 < 2 ^ 32) :
    y * 1290168 / 2 ^ 32 = y / 3329 := by
  have hdm := Nat.div_add_mod y 3329
  have hre : y * 1290168 = 2 ^ 32 * (y / 3329) + ((y / 3329) * 1976 + (y % 3329) * 1290168) := by
    omega
  rw [hre, Nat.mul_add_div (by decide : 0 < 2 ^ 32), Nat.div_eq_of_lt hrem, Nat.add_zero]

/-- Exact `k4_row4`/`k4_split4`/`k4_mlkem3` `Compress_d` equivalence for all
`d ∈ {1, 4, 5, 10, 11}` and all canonical `x < 3329` (pure algebraic `omega`). -/
theorem compressShiftMul_eq (d x : Nat) (hd : d ∈ [1, 4, 5, 10, 11]) (hx : x < mlkemQ) :
    compressShiftMul d x = compress d x := by
  rw [compress_eq_halfQ_div]
  unfold compressShiftMul mlkemMComp mlkemQ mlkemHalfQ at *
  apply congrArg (· % 2 ^ d)
  apply shiftMul_div_eq
  rcases List.mem_cons.mp hd with rfl | hd
  · omega
  rcases List.mem_cons.mp hd with rfl | hd
  · omega
  rcases List.mem_cons.mp hd with rfl | hd
  · omega
  rcases List.mem_cons.mp hd with rfl | hd
  · by_cases hr : (x * 2 ^ 10 + 1664) % 3329 ≤ 3325
    · omega
    · have hc : (x * 2 ^ 10 + 1664) % 3329 = 3326 ∨
          (x * 2 ^ 10 + 1664) % 3329 = 3327 ∨ (x * 2 ^ 10 + 1664) % 3329 = 3328 := by omega
      rcases hc with h | h | h
      all_goals
        have hx_pin := pin_y_mod_10 x _ hx h
        dsimp only [mlkemQ] at hx_pin
        omega
  rcases List.mem_cons.mp hd with rfl | hd
  · by_cases hr : (x * 2 ^ 11 + 1664) % 3329 ≤ 3325
    · omega
    · have hc : (x * 2 ^ 11 + 1664) % 3329 = 3326 ∨
          (x * 2 ^ 11 + 1664) % 3329 = 3327 ∨ (x * 2 ^ 11 + 1664) % 3329 = 3328 := by omega
      rcases hc with h | h | h
      all_goals
        have hx_pin := pin_y_mod_11 x _ hx h
        dsimp only [mlkemQ] at hx_pin
        omega
  cases hd

/-- Master algebraic soundness theorem for 32-bit affine `Compress_d`:
if the exact scaled remainder fits in `[0, 3329 * 2^(32 - d))` modulo `3329 * 2^32`,
then `compressAffine32 d M B x = compress d y`. -/
private theorem compressAffine32_sound (d M B x y : Nat) (m : Int)
    (hd : 0 < d) (hd32 : d ≤ 32)
    (hlo : 0 ≤ (((y * 2 ^ d + mlkemHalfQ) % mlkemQ : Nat) : Int) * ((2 ^ (32 - d) : Nat) : Int) +
      (mlkemQ : Int) * ((x * M + B : Nat) : Int) -
      ((y : Int) * (2 ^ 32 : Int) + (mlkemHalfQ : Int) * ((2 ^ (32 - d) : Nat) : Int)) -
      m * ((mlkemQ : Int) * (2 ^ 32 : Int)))
    (hhi : (((y * 2 ^ d + mlkemHalfQ) % mlkemQ : Nat) : Int) * ((2 ^ (32 - d) : Nat) : Int) +
      (mlkemQ : Int) * ((x * M + B : Nat) : Int) -
      ((y : Int) * (2 ^ 32 : Int) + (mlkemHalfQ : Int) * ((2 ^ (32 - d) : Nat) : Int)) -
      m * ((mlkemQ : Int) * (2 ^ 32 : Int)) < (mlkemQ : Int) * ((2 ^ (32 - d) : Nat) : Int)) :
    compressAffine32 d M B x = compress d y := by
  rw [compress_eq_halfQ_div]
  unfold compressAffine32
  let s : Nat := 2 ^ (32 - d)
  let p : Nat := 2 ^ d
  have hsp : p * s = 2 ^ 32 := by
    dsimp only [p, s]
    rw [← Nat.pow_add, show d + (32 - d) = 32 by omega]
  have hs_pos : 0 < s := Nat.two_pow_pos _
  have hp_pos : 0 < p := Nat.two_pow_pos _
  let q := (y * p + mlkemHalfQ) / mlkemQ
  let r := (y * p + mlkemHalfQ) % mlkemQ
  have hqr : q * mlkemQ + r = y * p + mlkemHalfQ := by
    dsimp only [q, r]
    rw [Nat.mul_comm]
    exact Nat.div_add_mod _ _
  have hqr_i : (q : Int) * (mlkemQ : Int) + (r : Int) =
      (y : Int) * (p : Int) + (mlkemHalfQ : Int) := by
    omega
  have hps_i : (p : Int) * (s : Int) = (2 ^ 32 : Int) := by
    have h1 : ((p * s : Nat) : Int) = ((2 ^ 32 : Nat) : Int) := congrArg Int.ofNat hsp
    simpa [Int.natCast_mul] using h1
  have hmul_s : ((q : Int) * (mlkemQ : Int) + (r : Int)) * (s : Int) =
      (y : Int) * (2 ^ 32 : Int) + (mlkemHalfQ : Int) * (s : Int) := by
    rw [hqr_i, Int.add_mul, Int.mul_assoc, hps_i]
  let z : Nat := x * M + B
  let diff : Int := (z : Int) - ((q : Int) + m * (p : Int)) * (s : Int)
  have hqdiff : (mlkemQ : Int) * diff =
      (r : Int) * (s : Int) + (mlkemQ : Int) * (z : Int) -
        ((y : Int) * (2 ^ 32 : Int) + (mlkemHalfQ : Int) * (s : Int)) -
        m * ((mlkemQ : Int) * (2 ^ 32 : Int)) := by
    dsimp only [diff]
    have h1 : (mlkemQ : Int) * ((q : Int) * (s : Int)) + (r : Int) * (s : Int) =
        (y : Int) * (2 ^ 32 : Int) + (mlkemHalfQ : Int) * (s : Int) := by
      rw [← hmul_s, Int.add_mul]
      grind
    have h2 : (mlkemQ : Int) * (m * (p : Int) * (s : Int)) =
        m * ((mlkemQ : Int) * (2 ^ 32 : Int)) := by
      rw [Int.mul_assoc m (p : Int), hps_i]
      grind
    grind
  have hdiff_lo : 0 ≤ diff := by
    change 0 ≤ (r : Int) * (s : Int) + (mlkemQ : Int) * (z : Int) -
      ((y : Int) * (2 ^ 32 : Int) + (mlkemHalfQ : Int) * (s : Int)) -
      m * ((mlkemQ : Int) * (2 ^ 32 : Int)) at hlo
    dsimp only [mlkemQ] at hqdiff hlo
    omega
  have hdiff_hi : diff < (s : Int) := by
    change (r : Int) * (s : Int) + (mlkemQ : Int) * (z : Int) -
      ((y : Int) * (2 ^ 32 : Int) + (mlkemHalfQ : Int) * (s : Int)) -
      m * ((mlkemQ : Int) * (2 ^ 32 : Int)) < (mlkemQ : Int) * (s : Int) at hhi
    dsimp only [mlkemQ] at hqdiff hhi
    omega
  have hz_eq : (z : Int) = ((q : Int) + m * (p : Int)) * (s : Int) + diff := by omega
  have hmod_i : ((z % 2 ^ 32 : Nat) : Int) = ((q % p : Nat) : Int) * (s : Int) + diff := by
    have hqdiv : (q : Int) = (q / p : Nat) * (p : Int) + (q % p : Nat) := by
      have h := Nat.div_add_mod q p
      rw [Nat.mul_comm] at h
      have hi : (((q / p) * p + q % p : Nat) : Int) = (q : Int) := congrArg Int.ofNat h
      simpa [Int.natCast_add, Int.natCast_mul] using hi.symm
    have hz_re : (z : Int) = ((q % p : Nat) : Int) * (s : Int) + diff +
        (2 ^ 32 : Int) * ((q / p : Nat) + m) := by
      rw [hz_eq, hqdiv]
      grind
    have hrng_lo : 0 ≤ ((q % p : Nat) : Int) * (s : Int) + diff := by
      have : 0 ≤ ((q % p : Nat) : Int) * (s : Int) := Int.mul_nonneg (by omega) (by omega)
      omega
    have hrng_hi : ((q % p : Nat) : Int) * (s : Int) + diff < (2 ^ 32 : Int) := by
      have hqp : (q % p : Nat) + 1 ≤ p := Nat.mod_lt q hp_pos
      have hmul : ((q % p : Nat) + 1 : Int) * (s : Int) ≤ (p : Int) * (s : Int) :=
        Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
      rw [hps_i, Int.add_mul, Int.one_mul] at hmul
      omega
    rw [Int.natCast_emod, hz_re, show ((2 ^ 32 : Nat) : Int) = (2 ^ 32 : Int) from rfl,
      Int.add_mul_emod_self_left, Int.emod_eq_of_lt hrng_lo hrng_hi]
  have hdiv_i : (((z % 2 ^ 32) / s : Nat) : Int) = ((q % p : Nat) : Int) := by
    rw [Int.natCast_ediv, hmod_i, Int.mul_add_ediv_right _ _ (by omega),
      Int.ediv_eq_zero_of_lt hdiff_lo hdiff_hi, Int.add_zero]
  exact Int.ofNat.inj hdiv_i

private theorem compressAffine_of_bounds_du (d inv2d k M B x y : Nat) (m : Int)
    (hd : 0 < d) (hd32 : d ≤ 32) (hinv : 2 ^ d * inv2d = 1 + k * 3329) (hy : y < mlkemQ)
    (hsafe : ∀ r : Nat, 2 ≤ r → r ≤ 3326 →
      0 ≤ (r : Int) * ((2 ^ (32 - d) : Nat) : Int) + 3329 * ((x * M + B : Nat) : Int) -
          ((y : Int) * 4294967296 + 1664 * ((2 ^ (32 - d) : Nat) : Int)) -
          m * (3329 * 4294967296) ∧
      (r : Int) * ((2 ^ (32 - d) : Nat) : Int) + 3329 * ((x * M + B : Nat) : Int) -
          ((y : Int) * 4294967296 + 1664 * ((2 ^ (32 - d) : Nat) : Int)) -
          m * (3329 * 4294967296) < 3329 * ((2 ^ (32 - d) : Nat) : Int))
    (hbnd : ∀ r : Nat, (r = 0 ∨ r = 1 ∨ r = 3327 ∨ r = 3328) →
      y = ((r + 1665) * inv2d) % 3329 →
      0 ≤ (r : Int) * ((2 ^ (32 - d) : Nat) : Int) + 3329 * ((x * M + B : Nat) : Int) -
          ((y : Int) * 4294967296 + 1664 * ((2 ^ (32 - d) : Nat) : Int)) -
          m * (3329 * 4294967296) ∧
      (r : Int) * ((2 ^ (32 - d) : Nat) : Int) + 3329 * ((x * M + B : Nat) : Int) -
          ((y : Int) * 4294967296 + 1664 * ((2 ^ (32 - d) : Nat) : Int)) -
          m * (3329 * 4294967296) < 3329 * ((2 ^ (32 - d) : Nat) : Int)) :
    compressAffine32 d M B x = compress d y := by
  have hrlt : (y * 2 ^ d + mlkemHalfQ) % mlkemQ < 3329 := Nat.mod_lt _ (by decide)
  have hboth :
      0 ≤ (((y * 2 ^ d + mlkemHalfQ) % mlkemQ : Nat) : Int) * ((2 ^ (32 - d) : Nat) : Int) +
          3329 * ((x * M + B : Nat) : Int) -
          ((y : Int) * 4294967296 + 1664 * ((2 ^ (32 - d) : Nat) : Int)) -
          m * (3329 * 4294967296) ∧
      (((y * 2 ^ d + mlkemHalfQ) % mlkemQ : Nat) : Int) * ((2 ^ (32 - d) : Nat) : Int) +
          3329 * ((x * M + B : Nat) : Int) -
          ((y : Int) * 4294967296 + 1664 * ((2 ^ (32 - d) : Nat) : Int)) -
          m * (3329 * 4294967296) < 3329 * ((2 ^ (32 - d) : Nat) : Int) := by
    by_cases hs : 2 ≤ (y * 2 ^ d + mlkemHalfQ) % mlkemQ ∧
        (y * 2 ^ d + mlkemHalfQ) % mlkemQ ≤ 3326
    · exact hsafe _ hs.1 hs.2
    · exact hbnd _ (by omega) (pin_y_mod_d d inv2d k y _ hy hinv rfl)
  exact compressAffine32_sound d M B x y m hd hd32 hboth.1 hboth.2

private theorem compressAffine_of_bounds_dv (d M B x y : Nat) (m : Int)
    (hd : 0 < d) (hd32 : d ≤ 32)
    (h : ∀ r : Nat, r < 3329 →
      0 ≤ (r : Int) * ((2 ^ (32 - d) : Nat) : Int) + 3329 * ((x * M + B : Nat) : Int) -
          ((y : Int) * 4294967296 + 1664 * ((2 ^ (32 - d) : Nat) : Int)) -
          m * (3329 * 4294967296) ∧
      (r : Int) * ((2 ^ (32 - d) : Nat) : Int) + 3329 * ((x * M + B : Nat) : Int) -
          ((y : Int) * 4294967296 + 1664 * ((2 ^ (32 - d) : Nat) : Int)) -
          m * (3329 * 4294967296) < 3329 * ((2 ^ (32 - d) : Nat) : Int)) :
    compressAffine32 d M B x = compress d y := by
  have hb := h ((y * 2 ^ d + mlkemHalfQ) % mlkemQ) (Nat.mod_lt _ (by decide))
  exact compressAffine32_sound d M B x y m hd hd32 hb.1 hb.2

/-- Exact `k4_1bio` `Compress_d` equivalence (`M = 0x0013afb8`, `d ∈ {4, 5, 10, 11}`) over all
canonical `x < 3329` (pure algebraic `omega`). -/
theorem compressAffine_k4_1bio_eq (x : Nat) (hx : x < mlkemQ) :
    compressAffine32 10 mlkemMComp (2 ^ 21 - 989) x = compress 10 x ∧
    compressAffine32 11 mlkemMComp (2 ^ 20 - 989) x = compress 11 x ∧
    compressAffine32 4 mlkemMComp (2 ^ 27) x = compress 4 x ∧
    compressAffine32 5 mlkemMComp (2 ^ 26) x = compress 5 x := by
  dsimp only [mlkemMComp, mlkemQ] at hx ⊢
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact compressAffine_of_bounds_du 10 829 255 _ _ x x 0 (by decide) (by decide) (by decide) hx
      (fun r _ _ => by omega) (fun r hr _ => by rcases hr with rfl | rfl | rfl | rfl <;> omega)
  · exact compressAffine_of_bounds_du 11 2079 1279 _ _ x x 0 (by decide) (by decide) (by decide) hx
      (fun r _ _ => by omega) (fun r hr _ => by rcases hr with rfl | rfl | rfl | rfl <;> omega)
  · exact compressAffine_of_bounds_dv 4 _ _ x x 0 (by decide) (by decide) (fun r _ => by omega)
  · exact compressAffine_of_bounds_dv 5 _ _ x x 0 (by decide) (by decide) (fun r _ => by omega)

private theorem shift2_mod_cases (x : Nat) (hx : x ≤ 4997) :
    (x < 2 ∧ (x + 3327) % mlkemQ = x + 3327) ∨
    (2 ≤ x ∧ x < 3331 ∧ (x + 3327) % mlkemQ = x - 2) ∨
    (3331 ≤ x ∧ (x + 3327) % mlkemQ = x - 3331) := by
  dsimp only [mlkemQ]
  omega

private theorem compressAffine_k3_shift2 (d M B x : Nat) (hx : x ≤ 3332)
    (h0 : x < 2 → x + 3327 < mlkemQ → compressAffine32 d M B x = compress d (x + 3327))
    (h1 : 2 ≤ x → x < 3331 → x - 2 < mlkemQ → compressAffine32 d M B x = compress d (x - 2))
    (h2 : 3331 ≤ x → x - 3331 < mlkemQ → compressAffine32 d M B x = compress d (x - 3331)) :
    compressAffine32 d M B x = compress d ((x + 3327) % mlkemQ) := by
  have hy : (x + 3327) % mlkemQ < mlkemQ := Nat.mod_lt _ (by decide)
  rcases shift2_mod_cases x (by omega) with ⟨h, heq⟩ | ⟨ha, hb, heq⟩ | ⟨h, heq⟩
  · rw [heq] at hy ⊢
    exact h0 h hy
  · rw [heq] at hy ⊢
    exact h1 ha hb hy
  · rw [heq] at hy ⊢
    exact h2 h hy

/-- Exact `k3_bio_only_turbo` `Compress_d` equivalence over BOTH canonical `[0, 3328]` (`B`)
AND unreduced 0-mod-`q` CBD₂+Comp ranges `[0, 3332]` (`d_u`) / `[0, 4997]` (`d_v`) (`B_adj`). -/
theorem compressAffine_k3_eq :
    (∀ x < mlkemQ,
      compressAffine32 10 1290166 0x00200924 x = compress 10 x ∧
      compressAffine32 4 1290163 0x0800394C x = compress 4 x ∧
      compressAffine32 11 1290168 0x000FFC23 x = compress 11 x ∧
      compressAffine32 5 1290163 0x0400394C x = compress 5 x) ∧
    (∀ x ≤ 3332,
      compressAffine32 10 1290166 0xFFF8A9B8 x = compress 10 ((x + 3327) % mlkemQ) ∧
      compressAffine32 11 1290168 0xFFE89CB3 x = compress 11 ((x + 3327) % mlkemQ)) ∧
    (∀ x ≤ 4997,
      compressAffine32 4 1290163 0x07D8D9E6 x = compress 4 ((x + 3327) % mlkemQ) ∧
      compressAffine32 5 1290163 0x03D8D9E6 x = compress 5 ((x + 3327) % mlkemQ)) := by
  refine ⟨fun x hx => ⟨?_, ?_, ?_, ?_⟩, fun x hx => ⟨?_, ?_⟩, fun x hx => ⟨?_, ?_⟩⟩
  · dsimp only [mlkemQ] at hx
    exact compressAffine_of_bounds_du 10 829 255 _ _ x x 0 (by decide) (by decide) (by decide) hx
      (fun r _ _ => by omega) (fun r hr _ => by rcases hr with rfl | rfl | rfl | rfl <;> omega)
  · dsimp only [mlkemQ] at hx
    exact compressAffine_of_bounds_dv 4 _ _ x x 0 (by decide) (by decide) (fun r _ => by omega)
  · dsimp only [mlkemQ] at hx
    exact compressAffine_of_bounds_du 11 2079 1279 _ _ x x 0 (by decide) (by decide) (by decide) hx
      (fun r _ _ => by omega) (fun r hr _ => by rcases hr with rfl | rfl | rfl | rfl <;> omega)
  · dsimp only [mlkemQ] at hx
    exact compressAffine_of_bounds_dv 5 _ _ x x 0 (by decide) (by decide) (fun r _ => by omega)
  · exact compressAffine_k3_shift2 10 _ _ x hx
      (fun h hy => compressAffine_of_bounds_du 10 829 255 _ _ x _ 0 (by decide) (by decide)
        (by decide) hy (fun _ _ _ => by omega)
        (fun _ hr _ => by rcases hr with rfl | rfl | rfl | rfl <;> omega))
      (fun h1 h2 hy => compressAffine_of_bounds_du 10 829 255 _ _ x _ 1 (by decide) (by decide)
        (by decide) hy (fun _ _ _ => by omega)
        (fun _ hr _ => by rcases hr with rfl | rfl | rfl | rfl <;> omega))
      (fun h hy => compressAffine_of_bounds_du 10 829 255 _ _ x _ 2 (by decide) (by decide)
        (by decide) hy (fun _ _ _ => by omega)
        (fun _ hr _ => by rcases hr with rfl | rfl | rfl | rfl <;> omega))
  · exact compressAffine_k3_shift2 11 _ _ x hx
      (fun h hy => compressAffine_of_bounds_du 11 2079 1279 _ _ x _ 0 (by decide) (by decide)
        (by decide) hy (fun _ _ _ => by omega)
        (fun _ hr _ => by rcases hr with rfl | rfl | rfl | rfl <;> omega))
      (fun h1 h2 hy => compressAffine_of_bounds_du 11 2079 1279 _ _ x _ 1 (by decide) (by decide)
        (by decide) hy (fun _ _ _ => by omega)
        (fun _ hr _ => by rcases hr with rfl | rfl | rfl | rfl <;> omega))
      (fun h hy => compressAffine_of_bounds_du 11 2079 1279 _ _ x _ 2 (by decide) (by decide)
        (by decide) hy (fun _ _ _ => by omega)
        (fun _ hr _ => by rcases hr with rfl | rfl | rfl | rfl <;> omega))
  · rcases shift2_mod_cases x hx with ⟨h1, hy⟩ | ⟨h1, h2, hy⟩ | ⟨h1, hy⟩
    · rw [hy]
      exact compressAffine_of_bounds_dv 4 _ _ x (x + 3327) (-1) (by decide) (by decide)
        fun _ _ => by
          dsimp only [mlkemQ] at *
          omega
    · rw [hy]
      exact compressAffine_of_bounds_dv 4 _ _ x (x - 2) 0 (by decide) (by decide)
        fun _ _ => by
          dsimp only [mlkemQ] at *
          omega
    · rw [hy]
      exact compressAffine_of_bounds_dv 4 _ _ x (x - 3331) 1 (by decide) (by decide)
        fun _ _ => by
          dsimp only [mlkemQ] at *
          omega
  · rcases shift2_mod_cases x hx with ⟨h1, hy⟩ | ⟨h1, h2, hy⟩ | ⟨h1, hy⟩
    · rw [hy]
      exact compressAffine_of_bounds_dv 5 _ _ x (x + 3327) (-1) (by decide) (by decide)
        fun _ _ => by
          dsimp only [mlkemQ] at *
          omega
    · rw [hy]
      exact compressAffine_of_bounds_dv 5 _ _ x (x - 2) 0 (by decide) (by decide)
        fun _ _ => by
          dsimp only [mlkemQ] at *
          omega
    · rw [hy]
      exact compressAffine_of_bounds_dv 5 _ _ x (x - 3331) 1 (by decide) (by decide)
        fun _ _ => by
          dsimp only [mlkemQ] at *
          omega

/-- Exact FIPS 203 `Decompress_d` shift-add equivalence and canonical range `< 3329` for all
`d ∈ {1, 4, 5, 10, 11}` and `y < 2^d`. -/
theorem decompress_shift_exact (d y : Nat) (hd : d ∈ [1, 4, 5, 10, 11]) (hy : y < 2 ^ d) :
    (y * mlkemQ + 2 ^ (d - 1)) / 2 ^ d = decompress d y ∧ decompress d y < mlkemQ := by
  have hd_bounds : 0 < d ∧ d ≤ 12 := by
    rcases List.mem_cons.mp hd with rfl | hd
    · decide
    rcases List.mem_cons.mp hd with rfl | hd
    · decide
    rcases List.mem_cons.mp hd with rfl | hd
    · decide
    rcases List.mem_cons.mp hd with rfl | hd
    · decide
    rcases List.mem_cons.mp hd with rfl | hd
    · decide
    cases hd
  exact ⟨rfl,
    LeanQbe.T.Examples.BoringSsl.Proofs.Ref.MlKem768.decompress_lt d y hd_bounds.1 hd_bounds.2 hy⟩

/-! ## 3. SWAR `CBD_2`, SWAR `CBD_3`, & Branchless `dec12_chk` -/

/-- Single-nibble SWAR `CBD_2` formula (`k4_row4`/`k4_split4`). -/
def cbd2SwarNibble (bits : BitVec 4) : Nat :=
  let w := bits ^^^ 0xC#4
  let w1 := w - ((w >>> 1) &&& 0x5#4)
  let nib := (w1 &&& 0x3#4) + ((w1 >>> 2) &&& 0x3#4)
  mlkemQ - 2 + nib.toNat

/-- 32-bit word-wide 8-nibble SWAR `CBD_2` transform (8 parallel 4-bit counts in `[0..4]`). -/
def cbd2SwarWord (w : BitVec 32) : BitVec 32 :=
  let a2 := w ^^^ 0xCCCCCCCC#32
  let a3 := (a2 >>> 1) &&& 0x55555555#32
  let a4 := a2 - a3
  (a4 &&& 0x33333333#32) + ((a4 >>> 2) &&& 0x33333333#32)

/-- Reference `CBD_2` coefficient `(a₀ + a₁ - (b₀ + b₁)) mod 3329` for a 4-bit nibble. -/
def cbd2RefNibble (bits : BitVec 4) : Nat :=
  let a := (bits.toNat % 2) + ((bits.toNat / 2) % 2)
  let b := ((bits.toNat / 4) % 2) + ((bits.toNat / 8) % 2)
  (a + mlkemQ - b) % mlkemQ

private theorem cbd2SwarNibble_fin : ∀ x : Fin 16,
    let b := BitVec.ofNat 4 x.val
    mlkemQ - 2 ≤ cbd2SwarNibble b ∧ cbd2SwarNibble b ≤ mlkemQ + 2 ∧
    cbd2SwarNibble b % mlkemQ = cbd2RefNibble b := by
  decide +kernel

/-- Exhaustive SWAR `CBD_2` soundness: output lies in `[q - 2, q + 2]` and matches `CBD_2`. -/
theorem cbd2SwarNibble_exact (bits : BitVec 4) :
    mlkemQ - 2 ≤ cbd2SwarNibble bits ∧ cbd2SwarNibble bits ≤ mlkemQ + 2 ∧
    cbd2SwarNibble bits % mlkemQ = cbd2RefNibble bits := by
  have h := cbd2SwarNibble_fin ⟨bits.toNat, bits.isLt⟩
  simpa [BitVec.ofNat_toNat] using h

private theorem cbd2Swar_nibble_noborrow (x : Nat) (hx : x < 16) :
    ((x / 2) &&& 5) ≤ x ∧
    (((x - ((x / 2) &&& 5)) &&& 3) + (((x - ((x / 2) &&& 5)) / 4) &&& 3)) < 16 := by
  have hfin : ∀ y : Fin 16,
      ((y.val / 2) &&& 5) ≤ y.val ∧
      (((y.val - ((y.val / 2) &&& 5)) &&& 3) +
        (((y.val - ((y.val / 2) &&& 5)) / 4) &&& 3)) < 16 := by
    decide +kernel
  exact hfin ⟨x, hx⟩

private theorem nibble_sub_exact (a b k : Nat)
    (hle : ∀ t < 8, (b / 2 ^ (4 * t)) % 16 ≤ (a / 2 ^ (4 * t)) % 16)
    (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (hk : k < 8) :
    b ≤ a ∧ ((a - b) / 2 ^ (4 * k)) % 16 = (a / 2 ^ (4 * k)) % 16 - (b / 2 ^ (4 * k)) % 16 := by
  have hsplit : ∀ m ≤ 8, b % 2 ^ (4 * m) ≤ a % 2 ^ (4 * m) := by
    intro m hm
    induction m with
    | zero => simp [Nat.mod_one]
    | succ m ih =>
      have hlo := ih (by omega)
      have hmul := Nat.mul_le_mul_left (2 ^ (4 * m)) (hle m (by omega))
      rw [show 2 ^ (4 * (m + 1)) = 2 ^ (4 * m) * 16 by rw [Nat.mul_add, Nat.mul_one, Nat.pow_add],
        Nat.mod_mul, Nat.mod_mul]
      omega
  have hle_ab : b ≤ a := by
    have h8 := hsplit 8 (Nat.le_refl 8)
    rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h8
  refine ⟨hle_ab, ?_⟩
  have hlo := hsplit k (by omega)
  have hdm_a := Nat.div_add_mod a (2 ^ (4 * k))
  have hdm_b := Nat.div_add_mod b (2 ^ (4 * k))
  have hpos := Nat.two_pow_pos (4 * k)
  have hba := Nat.div_le_div_right (c := 2 ^ (4 * k)) hle_ab
  have hdiv_sub : (a - b) / 2 ^ (4 * k) = a / 2 ^ (4 * k) - b / 2 ^ (4 * k) := by
    have hre : a - b = (a % 2 ^ (4 * k) - b % 2 ^ (4 * k)) +
        (a / 2 ^ (4 * k) - b / 2 ^ (4 * k)) * 2 ^ (4 * k) := by
      have hm := Nat.mul_le_mul_left (2 ^ (4 * k)) hba
      rw [Nat.sub_mul, Nat.mul_comm (a / _), Nat.mul_comm (b / _)]
      omega
    have hmod_lt := Nat.mod_lt a hpos
    rw [hre, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt (by omega), Nat.zero_add]
  have hnib := hle k hk
  rw [hdiv_sub]
  omega

private theorem nibble_add_exact (a b k : Nat)
    (hlt : ∀ t < 8, (a / 2 ^ (4 * t)) % 16 + (b / 2 ^ (4 * t)) % 16 < 16) (hk : k < 8) :
    ((a + b) / 2 ^ (4 * k)) % 16 = (a / 2 ^ (4 * k)) % 16 + (b / 2 ^ (4 * k)) % 16 := by
  have hnoc : ∀ m ≤ 8, a % 2 ^ (4 * m) + b % 2 ^ (4 * m) < 2 ^ (4 * m) := by
    intro m hm
    induction m with
    | zero => simp [Nat.mod_one]
    | succ m ih =>
      have hlo := ih (by omega)
      have hn := hlt m (by omega)
      have hmul : 2 ^ (4 * m) * ((a / 2 ^ (4 * m)) % 16 + (b / 2 ^ (4 * m)) % 16) ≤
          2 ^ (4 * m) * 15 := Nat.mul_le_mul_left _ (by omega)
      rw [Nat.mul_add] at hmul
      rw [show 2 ^ (4 * (m + 1)) = 2 ^ (4 * m) * 16 by rw [Nat.mul_add, Nat.mul_one, Nat.pow_add],
        Nat.mod_mul, Nat.mod_mul]
      omega
  have hlo := hnoc k (by omega)
  have hpos := Nat.two_pow_pos (4 * k)
  have hdm_a := Nat.div_add_mod a (2 ^ (4 * k))
  have hdm_b := Nat.div_add_mod b (2 ^ (4 * k))
  have hdiv_add : (a + b) / 2 ^ (4 * k) = a / 2 ^ (4 * k) + b / 2 ^ (4 * k) := by
    have hre : a + b = (a % 2 ^ (4 * k) + b % 2 ^ (4 * k)) +
        (a / 2 ^ (4 * k) + b / 2 ^ (4 * k)) * 2 ^ (4 * k) := by
      rw [Nat.add_mul, Nat.mul_comm (a / _), Nat.mul_comm (b / _)]
      omega
    rw [hre, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hlo, Nat.zero_add]
  have hn := hlt k hk
  rw [hdiv_add]
  omega

private theorem nibble_shift_mask (a : BitVec 32) (t s msk : Nat)
    (hs : (s = 1 ∧ msk = 5) ∨ (s = 2 ∧ msk = 3)) :
    ((a >>> s).toNat / 2 ^ (4 * t)) % 16 &&& msk =
      ((a.toNat / 2 ^ (4 * t)) % 16 / 2 ^ s) &&& msk := by
  simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul]
  rw [Nat.mul_comm (2 ^ s), ← Nat.div_div_eq_div_mul]
  have hq := Nat.div_add_mod (a.toNat / 2 ^ (4 * t)) 16
  have hr : (a.toNat / 2 ^ (4 * t)) % 16 < 16 := Nat.mod_lt _ (by decide)
  rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hmod : (a.toNat / 2 ^ (4 * t) / 2) % 16 =
        8 * ((a.toNat / 2 ^ (4 * t) / 16) % 2) + (a.toNat / 2 ^ (4 * t)) % 16 / 2 := by omega
    rw [hmod]
    have hfin : ∀ (b : Fin 2) (r : Fin 8), ((8 * b.val + r.val) &&& 5) = (r.val &&& 5) := by
      decide +kernel
    exact hfin ⟨_, Nat.mod_lt _ (by decide)⟩ ⟨_, by omega⟩
  · have hmod : (a.toNat / 2 ^ (4 * t) / 4) % 16 =
        4 * ((a.toNat / 2 ^ (4 * t) / 16) % 4) + (a.toNat / 2 ^ (4 * t)) % 16 / 4 := by omega
    rw [hmod]
    have hfin : ∀ (b : Fin 4) (r : Fin 4), ((4 * b.val + r.val) &&& 3) = (r.val &&& 3) := by
      decide +kernel
    exact hfin ⟨_, Nat.mod_lt _ (by decide)⟩ ⟨_, by omega⟩

/-- 32-bit SWAR `CBD_2` lane-isolation theorem: extracting any nibble `j < 8` of
`cbd2SwarWord w` and adding `q - 2` equals `cbd2SwarNibble` of the corresponding 4-bit slice. -/
theorem cbd2SwarWord_nibble_exact (w : BitVec 32) (j : Nat) (hj : j < 8) :
    mlkemQ - 2 + ((cbd2SwarWord w >>> (4 * j)) &&& 0xF#32).toNat =
      cbd2SwarNibble (BitVec.ofNat 4 ((w.toNat / 2 ^ (4 * j)) % 16)) := by
  have hbit_nib : ∀ (x y : BitVec 32) (t : Nat), t < 8 →
      ((x ^^^ y).toNat / 2 ^ (4 * t)) % 16 =
        ((x.toNat / 2 ^ (4 * t)) % 16) ^^^ ((y.toNat / 2 ^ (4 * t)) % 16) ∧
      ((x &&& y).toNat / 2 ^ (4 * t)) % 16 =
        ((x.toNat / 2 ^ (4 * t)) % 16) &&& ((y.toNat / 2 ^ (4 * t)) % 16) := by
    intro x y t _
    have h16 : (16 : Nat) = 2 ^ 4 := rfl
    constructor
    · rw [BitVec.toNat_xor, ← Nat.shiftRight_eq_div_pow, Nat.shiftRight_xor_distrib,
        h16, ← Nat.and_two_pow_sub_one_eq_mod, Nat.and_xor_distrib_right,
        Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod,
        Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
    · have hand3 : ∀ a b c : Nat, (a &&& b) &&& c = (a &&& c) &&& (b &&& c) := fun a b c =>
        Nat.eq_of_testBit_eq fun i => by simp [Bool.and_assoc, Bool.and_left_comm]
      rw [BitVec.toNat_and, ← Nat.shiftRight_eq_div_pow, Nat.shiftRight_and_distrib,
        h16, ← Nat.and_two_pow_sub_one_eq_mod, hand3,
        Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod,
        Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  have hmask_nib : ∀ t < 8,
      ((0xCCCCCCCC#32).toNat / 2 ^ (4 * t)) % 16 = 0xC ∧
      ((0x55555555#32).toNat / 2 ^ (4 * t)) % 16 = 0x5 ∧
      ((0x33333333#32).toNat / 2 ^ (4 * t)) % 16 = 0x3 := by
    have hfin : ∀ t : Fin 8,
        ((0xCCCCCCCC#32).toNat / 2 ^ (4 * t.val)) % 16 = 0xC ∧
        ((0x55555555#32).toNat / 2 ^ (4 * t.val)) % 16 = 0x5 ∧
        ((0x33333333#32).toNat / 2 ^ (4 * t.val)) % 16 = 0x3 := by
      decide +kernel
    exact fun t ht => hfin ⟨t, ht⟩
  let a2 := w ^^^ 0xCCCCCCCC#32
  let a3 := (a2 >>> 1) &&& 0x55555555#32
  let a4 := a2 - a3
  have ha2_nib : ∀ t < 8, (a2.toNat / 2 ^ (4 * t)) % 16 =
      ((w.toNat / 2 ^ (4 * t)) % 16) ^^^ 0xC := fun t ht => by
    rw [(hbit_nib w 0xCCCCCCCC#32 t ht).1, (hmask_nib t ht).1]
  have ha3_nib : ∀ t < 8, (a3.toNat / 2 ^ (4 * t)) % 16 =
      ((a2.toNat / 2 ^ (4 * t)) % 16 / 2) &&& 0x5 := fun t ht => by
    rw [(hbit_nib (a2 >>> 1) 0x55555555#32 t ht).2, (hmask_nib t ht).2.1]
    exact nibble_shift_mask a2 t 1 5 (Or.inl ⟨rfl, rfl⟩)
  have hle_all : ∀ s < 8, (a3.toNat / 2 ^ (4 * s)) % 16 ≤ (a2.toNat / 2 ^ (4 * s)) % 16 :=
    fun s hs => by
      rw [ha3_nib s hs]
      exact (cbd2Swar_nibble_noborrow _ (Nat.mod_lt _ (by decide))).1
  have ha4_nib : ∀ t < 8, (a4.toNat / 2 ^ (4 * t)) % 16 =
      ((w.toNat / 2 ^ (4 * t)) % 16 ^^^ 0xC) -
        (((w.toNat / 2 ^ (4 * t)) % 16 ^^^ 0xC) / 2 &&& 0x5) := fun t ht => by
    have hns := nibble_sub_exact a2.toNat a3.toNat t hle_all a2.isLt a3.isLt ht
    rw [show a4.toNat = a2.toNat - a3.toNat from BitVec.toNat_sub_of_le (BitVec.le_def.mpr hns.1),
      hns.2, ha3_nib t ht, ha2_nib t ht]
  have hp1_nib : ∀ t < 8, ((a4 &&& 0x33333333#32).toNat / 2 ^ (4 * t)) % 16 =
      ((a4.toNat / 2 ^ (4 * t)) % 16) &&& 3 := fun t ht => by
    rw [(hbit_nib a4 0x33333333#32 t ht).2, (hmask_nib t ht).2.2]
  have hp2_nib : ∀ t < 8, (((a4 >>> 2) &&& 0x33333333#32).toNat / 2 ^ (4 * t)) % 16 =
      ((a4.toNat / 2 ^ (4 * t)) % 16 / 4) &&& 3 := fun t ht => by
    rw [(hbit_nib (a4 >>> 2) 0x33333333#32 t ht).2, (hmask_nib t ht).2.2]
    exact nibble_shift_mask a4 t 2 3 (Or.inr ⟨rfl, rfl⟩)
  have hsum_lt : ∀ t < 8,
      ((a4 &&& 0x33333333#32).toNat / 2 ^ (4 * t)) % 16 +
      (((a4 >>> 2) &&& 0x33333333#32).toNat / 2 ^ (4 * t)) % 16 < 16 := fun t ht => by
    rw [hp1_nib t ht, hp2_nib t ht, ha4_nib t ht]
    have hxlt : (w.toNat / 2 ^ (4 * t)) % 16 ^^^ 0xC < 16 := by
      have hfin : ∀ y : Fin 16, y.val ^^^ 0xC < 16 := by decide +kernel
      exact hfin ⟨(w.toNat / 2 ^ (4 * t)) % 16, Nat.mod_lt _ (by decide)⟩
    exact (cbd2Swar_nibble_noborrow _ hxlt).2
  have hadd_no_ovf : ((a4 &&& 0x33333333#32) + ((a4 >>> 2) &&& 0x33333333#32)).toNat =
      (a4 &&& 0x33333333#32).toNat + ((a4 >>> 2) &&& 0x33333333#32).toNat := by
    rw [BitVec.toNat_add]
    have h1 : (a4 &&& 0x33333333#32).toNat ≤ 0x33333333 := by
      simpa [BitVec.toNat_and] using Nat.and_le_right (n := a4.toNat) (m := (0x33333333#32).toNat)
    have h2 : ((a4 >>> 2) &&& 0x33333333#32).toNat ≤ 0x33333333 := by
      simpa [BitVec.toNat_and] using
        Nat.and_le_right (n := (a4 >>> 2).toNat) (m := (0x33333333#32).toNat)
    exact Nat.mod_eq_of_lt (by omega)
  unfold cbd2SwarWord cbd2SwarNibble
  dsimp only
  congr 1
  change (((((a4 &&& 0x33333333#32) + ((a4 >>> 2) &&& 0x33333333#32)) >>> (4 * j)) &&&
    0xF#32).toNat) = _
  rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  rw [show (15 : Nat) = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    show (2 ^ 4 : Nat) = 16 from rfl, hadd_no_ovf, nibble_add_exact _ _ j hsum_lt hj,
    hp1_nib j hj, hp2_nib j hj, ha4_nib j hj]
  have hfin : ∀ y : Fin 16,
      (((y.val ^^^ 0xC) - ((y.val ^^^ 0xC) / 2 &&& 5)) &&& 3) +
      ((((y.val ^^^ 0xC) - ((y.val ^^^ 0xC) / 2 &&& 5)) / 4) &&& 3) =
      (((BitVec.ofNat 4 y.val ^^^ 0xC#4) -
        ((BitVec.ofNat 4 y.val ^^^ 0xC#4) >>> 1 &&& 0x5#4) &&& 0x3#4) +
       (((BitVec.ofNat 4 y.val ^^^ 0xC#4) -
        ((BitVec.ofNat 4 y.val ^^^ 0xC#4) >>> 1 &&& 0x5#4)) >>> 2 &&& 0x3#4)).toNat := by
    decide +kernel
  exact hfin ⟨(w.toNat / 2 ^ (4 * j)) % 16, Nat.mod_lt _ (by decide)⟩

/-- Single-coefficient 6-bit SWAR `CBD_3` formula. -/
def cbd3Swar6 (bits : BitVec 6) : Nat :=
  let w := bits ^^^ 0x38#6
  let t := (w &&& 0x9#6) + ((w >>> 1) &&& 0x9#6) + ((w >>> 2) &&& 0x9#6)
  (t &&& 0x7#6).toNat + ((t >>> 3) &&& 0x7#6).toNat + mlkemQ - 3

/-- Reference `CBD_3` coefficient `(a₀+a₁+a₂ - (b₀+b₁+b₂)) mod 3329` for a 6-bit chunk. -/
def cbd3Ref6 (bits : BitVec 6) : Nat :=
  let n := bits.toNat
  let a := (n % 2) + ((n / 2) % 2) + ((n / 4) % 2)
  let b := ((n / 8) % 2) + ((n / 16) % 2) + ((n / 32) % 2)
  (a + mlkemQ - b) % mlkemQ

private theorem cbd3Swar6_fin : ∀ x : Fin 64,
    let b := BitVec.ofNat 6 x.val
    mlkemQ - 3 ≤ cbd3Swar6 b ∧ cbd3Swar6 b ≤ mlkemQ + 3 ∧
    cbd3Swar6 b % mlkemQ = cbd3Ref6 b := by
  decide +kernel

/-- Exhaustive SWAR `CBD_3` soundness: output lies in `[q - 3, q + 3]` and matches `CBD_3`. -/
theorem cbd3Swar6_exact (bits : BitVec 6) :
    mlkemQ - 3 ≤ cbd3Swar6 bits ∧ cbd3Swar6 bits ≤ mlkemQ + 3 ∧
    cbd3Swar6 bits % mlkemQ = cbd3Ref6 bits := by
  have h := cbd3Swar6_fin ⟨bits.toNat, bits.isLt⟩
  simpa [BitVec.ofNat_toNat] using h

/-- Branchless 32-bit sign-bit accumulator for FIPS 203 §7.2 `dec12_chk`. -/
def dec12ChkAcc (xs : List Nat) : BitVec 32 :=
  xs.foldl (fun acc x => acc &&& (BitVec.ofNat 32 x - BitVec.ofNat 32 mlkemQ)) 0xFFFFFFFF#32

def dec12ChkInvalid (xs : List Nat) : BitVec 32 :=
  ((dec12ChkAcc xs >>> 31) &&& 1#32) ^^^ 1#32

/-- Single-coefficient branchless `dec12_chk` sign-bit lemma for any 12-bit value `x < 4096`. -/
theorem dec12Chk_bit31_iff (x : Nat) (hx : x < 4096) :
    (BitVec.ofNat 32 x - BitVec.ofNat 32 mlkemQ).getLsbD 31 = decide (x < mlkemQ) := by
  rw [BitVec.getLsbD_eq_getElem (by omega), BitVec.getElem_eq_testBit_toNat, BitVec.toNat_sub,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  dsimp only [mlkemQ]
  rw [Nat.mod_eq_of_lt (by omega : x < 2 ^ 32), Nat.mod_eq_of_lt (by decide : 3329 < 2 ^ 32)]
  by_cases h : x < 3329
  · rw [Nat.mod_eq_of_lt (by omega : 2 ^ 32 - 3329 + x < 2 ^ 32)]
    simp only [h, decide_true, Nat.testBit, Nat.shiftRight_eq_div_pow,
      show (2 ^ 32 - 3329 + x) / 2 ^ 31 = 1 by omega]
    rfl
  · rw [show 2 ^ 32 - 3329 + x = (x - 3329) + 1 * 2 ^ 32 by omega, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt (by omega)]
    simp only [h, decide_false, Nat.testBit, Nat.shiftRight_eq_div_pow,
      show (x - 3329) / 2 ^ 31 = 0 by omega]
    rfl

/-- Full-stream branchless `dec12_chk` soundness: accepts (`0#32`) iff all coeffs `< 3329`. -/
theorem dec12ChkInvalid_eq_zero_iff (xs : List Nat) (hb : ∀ x ∈ xs, x < 4096) :
    dec12ChkInvalid xs = 0#32 ↔ ∀ x ∈ xs, x < mlkemQ := by
  have hfold : ∀ (ys : List Nat) (init : BitVec 32), (∀ x ∈ ys, x < 4096) →
      (ys.foldl (fun acc x => acc &&& (BitVec.ofNat 32 x - BitVec.ofNat 32 mlkemQ))
        init).getLsbD 31 = (init.getLsbD 31 && ys.all (fun x => decide (x < mlkemQ))) := by
    intro ys
    induction ys with
    | nil => exact fun _ _ => by simp
    | cons y rest ih =>
      intro init hy
      simp only [List.foldl_cons, List.all_cons]
      rw [ih _ (fun x hx => hy x (.tail _ hx)), BitVec.getLsbD_and,
        dec12Chk_bit31_iff y (hy y (.head _)), Bool.and_assoc]
  have hacc := hfold xs 0xFFFFFFFF#32 hb
  rw [show (0xFFFFFFFF#32).getLsbD 31 = true by decide, Bool.true_and] at hacc
  unfold dec12ChkInvalid dec12ChkAcc
  have hbit : ∀ v : BitVec 32,
      (((v >>> 31) &&& 1#32) ^^^ 1#32 = 0#32) ↔ v.getLsbD 31 = true := fun v => by
    constructor
    · intro h
      have h0 := congrArg (fun w => w.getLsbD 0) h
      simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight,
        show (1#32).getLsbD 0 = true from rfl, show (0#32).getLsbD 0 = false from rfl,
        Nat.add_zero, Bool.and_true] at h0
      rw [BitVec.getLsbD_eq_getElem (by omega)]
      simpa using h0
    · intro hv
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight,
        BitVec.getLsbD_zero]
      by_cases h0 : i = 0
      · subst h0
        simp [hv]
      · have h1 : (1#32).getLsbD i = false := by
          rw [BitVec.getLsbD_eq_getElem hi, BitVec.getElem_eq_testBit_toNat]
          simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (Nat.one_lt_two_pow h0)]
        simp [h1]
  rw [hbit, hacc, List.all_eq_true]
  simp only [decide_eq_true_eq]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Math
