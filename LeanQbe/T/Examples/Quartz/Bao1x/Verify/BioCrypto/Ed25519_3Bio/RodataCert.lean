/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio.Common
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.CombAndScalarSMath
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_1Bio.Core1EdwardsMath

/-!
# 3-Core `.rodata` Table Certificates & `2×6`-Comb Edwards Algebra (`Ed25519_3Bio.RodataCert`)

Kernel-checked (`<= std3`, zero `native_decide`, zero `sorry`) mathematical certificates for all
three linked `ed25519_3core_c{0,1,2}` `.rodata` sections and the signed `2×6`-comb (`w = 6`,
`d = 22`, `N = 264`) twisted-Edwards scalar multiplication algorithm covering EVERY 256-bit scalar
`0 ≤ r < 2^256`:
1. `const_L` on Core 1 (`off = 512`, `0x0f00`) equals `edL`.
2. `const_inv2_590` on Core 2 (`off = 512`, `0x0f2c`) equals `inv2_590`.
3. All `64` precomputed Niels triples `(tbl_ymx[h, idx], tbl_ypx[h, idx], tbl_2dxy[h, idx])`
   across Cores `0, 1, 2` match the exact `2×6`-comb twisted-Edwards multiples
   `edComb6Point h idx ≡ [combTableVal 6 22 h idx] B`.
4. Full `2×6`-comb Edwards algebra: `j = 21` direct 1-mul init + `madd_lo(21)` followed by
   `21` iterations (`j = 20..0`) of `(DBL, madd_hi(j), madd_lo(j))` produces a valid `ExtPoint`
   projectively equivalent to `edScalarmultBase r` for ALL `r < 2^256`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 600

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio

open LeanQbe.T.Examples.Crypto.Ed25519
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
  (edPointAdd_valid edPointDouble_valid edPointNeg_valid
   extPointEquiv_refl extPointEquiv_symm extPointEquiv_trans extPointEquiv_iff_aff
   edPointAdd_congr edPointNeg_congr aff_edPointAdd edNMul edZMul edNMul_valid edZMul_valid
   aff_edNMul_add edScalarmult_equiv_edNMul)
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency
  (limbs32Val inv2_590)
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
  (oddAdjustL oddAdjustL_odd oddAdjustL_mod_L natBit signedBit combBits combExtractBits
   combDecodeCmd combTableVal combDigit)
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_1Bio
  (edBasePow2 edPointNeg edSignedTooth edDoubleN nielsMatchesPointB
   edBasePow2_valid_equiv edPointNeg_eq_boot0 edZMul_add_pub edZMul_neg_pub edZMul_double_pub
   edScalarmult_edL_equiv_neutral)

@[expose] public section

/-! ## 1. `.rodata` Constants (`const_L` on Core 1, `const_inv2_590` on Core 2) -/

/-- Exact 8-word `const_L` slice at offset `512` (`0x0f00`) of `ed25519_3core_c1.rodataWords`. -/
noncomputable def c1ConstLWords : List (BitVec 32) :=
  (ed25519_3core_c1.rodataWords.drop 512).take 8

/-- Exact 8-word `const_inv2_590` slice at offset `512` (`0x0f2c`) of `ed25519_3core_c2`. -/
noncomputable def c2ConstInv2Words : List (BitVec 32) :=
  (ed25519_3core_c2.rodataWords.drop 512).take 8

theorem c1ConstLWords_eq_edL : limbs32Val c1ConstLWords = edL := by decide +kernel

theorem c2ConstInv2Words_eq_inv2 : limbs32Val c2ConstInv2Words = inv2_590 := by decide +kernel

/-! ## 2. 64-Entry `2×6`-Comb `.rodata` Tables Across Cores `0, 1, 2` -/

/-- Extract entry `(h, idx)` (`k = 32*h + idx`) from `tbl_ymx` in `ed25519_3core_c0.rodata`. -/
noncomputable def rodataYmx (h : Fin 2) (idx : Fin 32) : Nat :=
  limbs32Val ((ed25519_3core_c0.rodataWords.drop (8 * (32 * h.val + idx.val))).take 8)

/-- Extract entry `(h, idx)` (`k = 32*h + idx`) from `tbl_ypx` in `ed25519_3core_c1.rodata`. -/
noncomputable def rodataYpx (h : Fin 2) (idx : Fin 32) : Nat :=
  limbs32Val ((ed25519_3core_c1.rodataWords.drop (8 * (32 * h.val + idx.val))).take 8)

/-- Extract entry `(h, idx)` (`k = 32*h + idx`) from `tbl_2dxy` in `ed25519_3core_c2.rodata`. -/
noncomputable def rodata2Dxy (h : Fin 2) (idx : Fin 32) : Nat :=
  limbs32Val ((ed25519_3core_c2.rodataWords.drop (8 * (32 * h.val + idx.val))).take 8)

/-- Exact twisted-Edwards point for `2×6`-comb half `h ∈ {0, 1}` and index `idx ∈ 0..31`:
`P(h, idx) = +[2^(132*h + 110)]B ± [2^(132*h + 88)]B ± ... ± [2^(132*h)]B`. -/
noncomputable def edComb6Point (h : Fin 2) (idx : Fin 32) : ExtPoint :=
  let sh := 132 * h.val
  let p0 := edSignedTooth sh ((idx.val &&& 1) == 1)
  let p1 := edSignedTooth (22 + sh) (((idx.val >>> 1) &&& 1) == 1)
  let p2 := edSignedTooth (44 + sh) (((idx.val >>> 2) &&& 1) == 1)
  let p3 := edSignedTooth (66 + sh) (((idx.val >>> 3) &&& 1) == 1)
  let p4 := edSignedTooth (88 + sh) (((idx.val >>> 4) &&& 1) == 1)
  let p5 := edBasePow2 (110 + sh)
  edPointAdd (edPointAdd p5 p4) (edPointAdd (edPointAdd p3 p2) (edPointAdd p1 p0))

end

private noncomputable def chunk8Limbs : List (BitVec 32) → List Nat
  | w0 :: w1 :: w2 :: w3 :: w4 :: w5 :: w6 :: w7 :: rest =>
      limbs32Val [w0, w1, w2, w3, w4, w5, w6, w7] :: chunk8Limbs rest
  | _ => []

private theorem chunk8Limbs_getD :
    ∀ (ws : List (BitVec 32)) (k : Nat), 8 * (k + 1) ≤ ws.length →
      (chunk8Limbs ws).getD k 0 = limbs32Val ((ws.drop (8 * k)).take 8) := by
  intro ws k
  induction k generalizing ws with
  | zero =>
    intro hlen
    match ws with
    | w0 :: w1 :: w2 :: w3 :: w4 :: w5 :: w6 :: w7 :: _ => rfl
    | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _]
    | [_, _, _, _, _] | [_, _, _, _, _, _] | [_, _, _, _, _, _, _] =>
      simp only [List.length_cons, List.length_nil] at hlen
      omega
  | succ k ih =>
    intro hlen
    match ws with
    | w0 :: w1 :: w2 :: w3 :: w4 :: w5 :: w6 :: w7 :: rest =>
      simp only [chunk8Limbs, List.getD_cons_succ]
      have hdrop : (w0 :: w1 :: w2 :: w3 :: w4 :: w5 :: w6 :: w7 :: rest).drop (8 * (k + 1)) =
          rest.drop (8 * k) := by
        rw [show 8 * (k + 1) = 8 * k + 8 by omega]
        simp only [List.drop_succ_cons]
      rw [hdrop]
      exact ih rest (by simp only [List.length_cons] at hlen; omega)
    | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _]
    | [_, _, _, _, _] | [_, _, _, _, _, _] | [_, _, _, _, _, _, _] =>
      simp only [List.length_cons, List.length_nil] at hlen
      omega

private noncomputable def edTooth6_0 : ExtPoint := edPointBase
private noncomputable def edTooth6_1 : ExtPoint :=
  ⟨0x545d06c8ac5410b154c3c27a3be21fdac05ca3673977478762fa946300439142,
   0x38bdb3bdece73a44eef0f77954589af1989b4c17da736998c2fad83cb7a50cb4,
   0x5876201b3c83c01112bf7bb5de6a0f3be389e0dbb9a0d17636776baed57756ef,
   0x1fe13eed6c24891b66f1b7bdb930a780cac60cf2907a188da6918c489c83d52b⟩
private noncomputable def edTooth6_2 : ExtPoint :=
  ⟨0x03b79cfb3d1b9bae225ecb5d12a76a59da6b0517cab1703e822a79f37c618caa,
   0x6f38c765e1bbaf622c442aa7afc295b721ddb4864e7448474ae73acba2f73b7b,
   0x0912d9ba997a661e6ab96fcb5d566b846f4b209dc3a8bad54c4e83884556b0b1,
   0x629fe64a266fbb946ff3d04e4028be56ee148c913b6789b3f91559109746823c⟩
private noncomputable def edTooth6_3 : ExtPoint :=
  ⟨0x617d47ab4c58c809f5974bf67864f90687c6b256dff64f9a0b1bbba4788834e7,
   0x6c14dcb2afb2dd07c63bc714023c439418dd577bbe209600f0f8f2c549864a7d,
   0x66a53390ca2975a499c76fc49244e8fa6ad59096f163e7a026d86f3d19e7b3ed,
   0x778f065b23d98be5ce3bfe92750f4b174a48138b931f9134f9283087f265a852⟩
private noncomputable def edTooth6_4 : ExtPoint :=
  ⟨0x0eb4f22528897e58810b8a7b0072dd5ba1d65ba41e5a9c09baa68a750e6f3fe7,
   0x34e5d7fe5c968efb48faf1d63477250ef4d29cc522f24d4ed4eed1511c2429f4,
   0x070b40f0c9a6e5a73199882c4dc5ce434923970e908e39b94f8d43cdae204dec,
   0x7b3af2bda1fc5f39eb4248a5189a9e7ebda1ceb5f41d8ae8850f18ae58e9a808⟩
private noncomputable def edTooth6_5 : ExtPoint :=
  ⟨0x3472361766eefd85790fd9d70bdea6c60a02759c63dd620e71cdde7a3cb3aa54,
   0x753c253c1f02f08bf804f5570bafbe08c5d5be9b174f040843246a85d14ed0d7,
   0x6c135c2216cd3a54c2cb24f7a6beacca7a041a61867983447a95e962b78399b6,
   0x281e6d7f00591cfd0ef21b578944dd768d67bd72cbc0e1625a0a0cd002c94d25⟩
private noncomputable def edTooth6_6 : ExtPoint :=
  ⟨0x5f4e609791ee2e47440f018f95bf8082647999db1df4064ff5063346389ee8f7,
   0x2145f26915b884bc14c622711ef4df62fdbc7c640f3a113e62169d7e13867c2d,
   0x58a3b8d887fa49bb71865180999b58348fc5613fb6af361ccca8593ba9fa0b6e,
   0x4e1a32e86784afc84856107d59af85f4169a09a00b5c997431bef0c3ed356c67⟩
private noncomputable def edTooth6_7 : ExtPoint :=
  ⟨0x0e32adf2d70fb1b77e8ec5734254d61548c11c232b00008ab6a938583b38a052,
   0x487d5521f2d26516e88e647191fd89e58383d6d11f631afd409a2308e1920040,
   0x688be6e0ae9fd21ec548edf5b386b89427e6731768e9022d1fc4f985caf7db52,
   0x573c61405fa660cb4b9e32d3b18cd8c30668dffd4a11e957076e01d6d708935b⟩
private noncomputable def edTooth6_8 : ExtPoint :=
  ⟨0x22e7c90868225b8833e59557030c4eccec0ab67d1d0975c992f078f0c63766b3,
   0x2f92f0fb7f76a0b2c101173dd53b987e548a31a2184f554a58a84428a5e3e23c,
   0x246836b28d19b1d62a15a553f9f0a1c29c591bb11d0610e764b882b3fc4fba4c,
   0x16ecd8993c3f3f3643389631a40b9bb85a14a890f4fc3c68f76c20c7ba950f19⟩
private noncomputable def edTooth6_9 : ExtPoint :=
  ⟨0x383ef0e62b919069f6e85a0d68efba181bbc4108beedca44024a75419c31b0a8,
   0x3cbbe8efc10bddbb28fb18d3ef3a228b020f0d8ff003829f60048bd7205ddbf2,
   0x01a58ca61381dd4797b73321f3bf33b1e849059ded48f9d754863429cc48d5ae,
   0x5310ca03b4ed768fea747e3506c6474d4a5690364a664b6df4d8142f68798a28⟩
private noncomputable def edTooth6_10 : ExtPoint :=
  ⟨0x170e5af42c2c0e16877ebb0ac200f1431819008e2b8b85da5a94a937253ca3ba,
   0x083f4149b746d6cdc8d82392e0accbc5d45920406539a7831bd83b780dd96f92,
   0x580042bfd371dd294eb724dea9285f17070eb51ea69865fb830841f4cd0b95f7,
   0x10d39fb1d9d9176e6d5e26281860515dbf0b3a6a75666afc059402916ce54cdd⟩
private noncomputable def edTooth6_11 : ExtPoint :=
  ⟨0x3fc8fce71f955c70f8d617eb6e0558c56780d06c1e3c977bdc8d48e07b3fde14,
   0x336c982dbcc91d4362fa243e0e739b53448574f341eb416ecc945ce9eabfc85c,
   0x6251182dd7d02428164fccf8f0b5c196ef8ef4631b6ff53b796002fafd90bdd0,
   0x6bd4567f1476f8b0166c170b047d2df3c9a432fa813b8388210ae484a4375132⟩

private theorem edTooth6_1_eq : edDoubleN edTooth6_0 22 = edTooth6_1 := by decide +kernel
private theorem edTooth6_2_eq : edDoubleN edTooth6_1 22 = edTooth6_2 := by decide +kernel
private theorem edTooth6_3_eq : edDoubleN edTooth6_2 22 = edTooth6_3 := by decide +kernel
private theorem edTooth6_4_eq : edDoubleN edTooth6_3 22 = edTooth6_4 := by decide +kernel
private theorem edTooth6_5_eq : edDoubleN edTooth6_4 22 = edTooth6_5 := by decide +kernel
private theorem edTooth6_6_eq : edDoubleN edTooth6_5 22 = edTooth6_6 := by decide +kernel
private theorem edTooth6_7_eq : edDoubleN edTooth6_6 22 = edTooth6_7 := by decide +kernel
private theorem edTooth6_8_eq : edDoubleN edTooth6_7 22 = edTooth6_8 := by decide +kernel
private theorem edTooth6_9_eq : edDoubleN edTooth6_8 22 = edTooth6_9 := by decide +kernel
private theorem edTooth6_10_eq : edDoubleN edTooth6_9 22 = edTooth6_10 := by decide +kernel
private theorem edTooth6_11_eq : edDoubleN edTooth6_10 22 = edTooth6_11 := by decide +kernel

private noncomputable def edTooth6List : List ExtPoint :=
  [edTooth6_0, edTooth6_1, edTooth6_2, edTooth6_3, edTooth6_4, edTooth6_5,
   edTooth6_6, edTooth6_7, edTooth6_8, edTooth6_9, edTooth6_10, edTooth6_11]

private theorem edDoubleN_eq_edBasePow2 (m : Nat) :
    ∀ k, edDoubleN (edBasePow2 m) k = edBasePow2 (m + k) := by
  intro k
  induction k generalizing m with
  | zero => rfl
  | succ k ih =>
    dsimp only [edDoubleN]
    have h1 := ih (m + 1)
    dsimp only [edBasePow2] at h1
    rw [show m + 1 + k = m + (k + 1) by omega] at h1
    exact h1

private theorem edTooth6List_getD (k : Nat) (hk : k < 12) :
    edTooth6List.getD k edPointNeutral = edBasePow2 (22 * k) := by
  have step (m : Nat) (P Q : ExtPoint) (hP : P = edBasePow2 m) (hQ : edDoubleN P 22 = Q) :
      Q = edBasePow2 (m + 22) := by
    rw [← hQ, hP, edDoubleN_eq_edBasePow2]
  have t0 : edTooth6_0 = edBasePow2 0 := rfl
  have t1 : edTooth6_1 = edBasePow2 22 :=
    (step 0 _ _ t0 edTooth6_1_eq).trans (congrArg edBasePow2 (by decide))
  have t2 : edTooth6_2 = edBasePow2 44 :=
    (step 22 _ _ t1 edTooth6_2_eq).trans (congrArg edBasePow2 (by decide))
  have t3 : edTooth6_3 = edBasePow2 66 :=
    (step 44 _ _ t2 edTooth6_3_eq).trans (congrArg edBasePow2 (by decide))
  have t4 : edTooth6_4 = edBasePow2 88 :=
    (step 66 _ _ t3 edTooth6_4_eq).trans (congrArg edBasePow2 (by decide))
  have t5 : edTooth6_5 = edBasePow2 110 :=
    (step 88 _ _ t4 edTooth6_5_eq).trans (congrArg edBasePow2 (by decide))
  have t6 : edTooth6_6 = edBasePow2 132 :=
    (step 110 _ _ t5 edTooth6_6_eq).trans (congrArg edBasePow2 (by decide))
  have t7 : edTooth6_7 = edBasePow2 154 :=
    (step 132 _ _ t6 edTooth6_7_eq).trans (congrArg edBasePow2 (by decide))
  have t8 : edTooth6_8 = edBasePow2 176 :=
    (step 154 _ _ t7 edTooth6_8_eq).trans (congrArg edBasePow2 (by decide))
  have t9 : edTooth6_9 = edBasePow2 198 :=
    (step 176 _ _ t8 edTooth6_9_eq).trans (congrArg edBasePow2 (by decide))
  have t10 : edTooth6_10 = edBasePow2 220 :=
    (step 198 _ _ t9 edTooth6_10_eq).trans (congrArg edBasePow2 (by decide))
  have t11 : edTooth6_11 = edBasePow2 242 :=
    (step 220 _ _ t10 edTooth6_11_eq).trans (congrArg edBasePow2 (by decide))
  match k, hk with
  | 0, _ => exact t0
  | 1, _ => exact t1
  | 2, _ => exact t2
  | 3, _ => exact t3
  | 4, _ => exact t4
  | 5, _ => exact t5
  | 6, _ => exact t6
  | 7, _ => exact t7
  | 8, _ => exact t8
  | 9, _ => exact t9
  | 10, _ => exact t10
  | 11, _ => exact t11

private noncomputable def checkComb6Range (h : Nat) (lo count : Nat) : Bool :=
  let ymx := chunk8Limbs ed25519_3core_c0.rodataWords
  let ypx := chunk8Limbs ed25519_3core_c1.rodataWords
  let dxy := chunk8Limbs ed25519_3core_c2.rodataWords
  let tooth (k : Nat) (b : Bool) : ExtPoint :=
    let P := edTooth6List.getD k edPointNeutral
    if b then P else edPointNeg P
  (List.range count).all fun off =>
    let idx := lo + off
    let p0 := tooth (6 * h + 0) ((idx &&& 1) == 1)
    let p1 := tooth (6 * h + 1) (((idx >>> 1) &&& 1) == 1)
    let p2 := tooth (6 * h + 2) (((idx >>> 2) &&& 1) == 1)
    let p3 := tooth (6 * h + 3) (((idx >>> 3) &&& 1) == 1)
    let p4 := tooth (6 * h + 4) (((idx >>> 4) &&& 1) == 1)
    let p5 := tooth (6 * h + 5) true
    let k := 32 * h + idx
    nielsMatchesPointB
      (ymx.getD k 0, ypx.getD k 0, dxy.getD k 0)
      (edPointAdd (edPointAdd p5 p4) (edPointAdd (edPointAdd p3 p2) (edPointAdd p1 p0)))

private theorem checkComb6_h0_0 : checkComb6Range 0 0 8 = true := by decide +kernel
private theorem checkComb6_h0_1 : checkComb6Range 0 8 8 = true := by decide +kernel
private theorem checkComb6_h0_2 : checkComb6Range 0 16 8 = true := by decide +kernel
private theorem checkComb6_h0_3 : checkComb6Range 0 24 8 = true := by decide +kernel
private theorem checkComb6_h1_0 : checkComb6Range 1 0 8 = true := by decide +kernel
private theorem checkComb6_h1_1 : checkComb6Range 1 8 8 = true := by decide +kernel
private theorem checkComb6_h1_2 : checkComb6Range 1 16 8 = true := by decide +kernel
private theorem checkComb6_h1_3 : checkComb6Range 1 24 8 = true := by decide +kernel

public section

/-- **Headline 3-Core `.rodata` Table Certificate (`ed25519_3core_comb_rodata_cert`):**
Every entry `(h, idx)` (`h ∈ {0, 1}`, `idx ∈ 0..31`) of `(tbl_ymx, tbl_ypx, tbl_2dxy)` across
linked `ed25519_3core_c{0,1,2}` satisfies the exact cleared-denominator Niels equations for
`edComb6Point h idx`. -/
theorem ed25519_3core_comb_rodata_cert (h : Fin 2) (idx : Fin 32) :
    let ymx := rodataYmx h idx
    let ypx := rodataYpx h idx
    let dxy := rodata2Dxy h idx
    let P := edComb6Point h idx
    ymx < p25519 ∧ ypx < p25519 ∧ dxy < p25519 ∧ P.Z ≠ 0 ∧
    (ymx * P.Z) % p25519 = feSub P.Y P.X ∧
    (ypx * P.Z) % p25519 = feAdd P.Y P.X ∧
    (dxy * (P.Z * P.Z)) % p25519 = (ed2D * P.X * P.Y) % p25519 := by
  have hchk :
      let lo := (idx.val / 8) * 8
      checkComb6Range h.val lo 8 = true := by
    rcases h with ⟨hv, hhv⟩
    have hdiv : idx.val / 8 < 4 := by omega
    match hv, hhv, hq : idx.val / 8, hdiv with
    | 0, _, 0, _ => exact checkComb6_h0_0
    | 0, _, 1, _ => exact checkComb6_h0_1
    | 0, _, 2, _ => exact checkComb6_h0_2
    | 0, _, 3, _ => exact checkComb6_h0_3
    | 1, _, 0, _ => exact checkComb6_h1_0
    | 1, _, 1, _ => exact checkComb6_h1_1
    | 1, _, 2, _ => exact checkComb6_h1_2
    | 1, _, 3, _ => exact checkComb6_h1_3
  have h1 := List.all_eq_true.mp hchk (idx.val % 8)
    (List.mem_range.mpr (Nat.mod_lt idx.val (by decide)))
  have hlo : (idx.val / 8) * 8 + idx.val % 8 = idx.val := by omega
  have hlen0 : ed25519_3core_c0.rodataWords.length = 512 := coreRodataLen_exact 0
  have hlen1 : ed25519_3core_c1.rodataWords.length = 520 := coreRodataLen_exact 1
  have hlen2 : ed25519_3core_c2.rodataWords.length = 520 := coreRodataLen_exact 2
  have hkBound : 8 * (32 * h.val + idx.val + 1) ≤ 512 := by omega
  have hymx : (chunk8Limbs ed25519_3core_c0.rodataWords).getD (32 * h.val + idx.val) 0 =
      rodataYmx h idx := chunk8Limbs_getD _ _ (by omega)
  have hypx : (chunk8Limbs ed25519_3core_c1.rodataWords).getD (32 * h.val + idx.val) 0 =
      rodataYpx h idx := chunk8Limbs_getD _ _ (by omega)
  have hdxy : (chunk8Limbs ed25519_3core_c2.rodataWords).getD (32 * h.val + idx.val) 0 =
      rodata2Dxy h idx := chunk8Limbs_getD _ _ (by omega)
  have ht : ∀ m (hm : m < 6),
      edTooth6List.getD (6 * h.val + m) edPointNeutral = edBasePow2 (22 * m + 132 * h.val) :=
    fun m hm => (edTooth6List_getD (6 * h.val + m) (by omega)).trans
      (congrArg edBasePow2 (by omega))
  dsimp only [edComb6Point, edSignedTooth]
  dsimp only [nielsMatchesPointB] at h1
  rw [hlo, hymx, hypx, hdxy,
    ht 0 (by decide), ht 1 (by decide), ht 2 (by decide),
    ht 3 (by decide), ht 4 (by decide), ht 5 (by decide)] at h1
  simp only [Nat.mul_zero, Nat.zero_add, ↓reduceIte, Bool.and_eq_true] at h1
  rcases h1 with ⟨⟨⟨⟨⟨⟨ha, hb⟩, hc⟩, hd⟩, he⟩, hf⟩, hg⟩
  exact ⟨decide_eq_true_eq.mp ha, decide_eq_true_eq.mp hb, decide_eq_true_eq.mp hc,
    bne_iff_ne.mp hd, beq_iff_eq.mp he, beq_iff_eq.mp hf, beq_iff_eq.mp hg⟩

/-! ## 3. Twisted-Edwards Equivalence of `edComb6Point` & Full 256-Bit `oddAdjustL` -/

theorem edComb6Point_valid_equiv (h : Fin 2) (idx : Fin 32) :
    (edComb6Point h idx).Valid ∧
      (edComb6Point h idx).Equiv (edZMul (combTableVal 6 22 h.val idx.val) edPointBase) := by
  have hTooth : ∀ (e : Nat) (b : Bool),
      (edSignedTooth e b).Valid ∧
      (edSignedTooth e b).Equiv
        (edZMul ((if b then (1 : Int) else -1) * (2 : Int) ^ e) edPointBase) := by
    intro e b
    have ⟨hv, heq⟩ := edBasePow2_valid_equiv e
    cases b
    · simp only [edSignedTooth, Bool.false_eq_true, ↓reduceIte, edPointNeg_eq_boot0 hv]
      refine ⟨edPointNeg_valid hv, ?_⟩
      have h1 : ((-1 : Int) * (2 : Int) ^ e) = -((2 ^ e : Nat) : Int) := by
        rw [Int.neg_mul, Int.one_mul]
        simp
      rw [h1]
      exact extPointEquiv_trans (edPointNeg_valid (edNMul_valid edPointBase_valid (2 ^ e)))
        (edPointNeg_congr hv (edNMul_valid edPointBase_valid (2 ^ e)) heq)
        (extPointEquiv_symm (edZMul_neg_pub edPointBase_valid ((2 ^ e : Nat) : Int)))
    · simp only [edSignedTooth, ↓reduceIte, Int.one_mul]
      have h1 : ((2 : Int) ^ e) = ((2 ^ e : Nat) : Int) := by simp
      rw [h1]
      exact ⟨hv, heq⟩
  let sh := 132 * h.val
  have h0 := hTooth sh ((idx.val &&& 1) == 1)
  have h1 := hTooth (22 + sh) (((idx.val >>> 1) &&& 1) == 1)
  have h2 := hTooth (44 + sh) (((idx.val >>> 2) &&& 1) == 1)
  have h3 := hTooth (66 + sh) (((idx.val >>> 3) &&& 1) == 1)
  have h4 := hTooth (88 + sh) (((idx.val >>> 4) &&& 1) == 1)
  have h5 := edBasePow2_valid_equiv (110 + sh)
  have h5z : (edBasePow2 (110 + sh)).Equiv (edZMul ((2 : Int) ^ (110 + sh)) edPointBase) := by
    have : ((2 : Int) ^ (110 + sh)) = ((2 ^ (110 + sh) : Nat) : Int) := by simp
    rw [this]
    exact h5.2
  have combine : ∀ {P Q : ExtPoint} {a b : Int},
      P.Valid → P.Equiv (edZMul a edPointBase) →
      Q.Valid → Q.Equiv (edZMul b edPointBase) →
      (edPointAdd P Q).Valid ∧ (edPointAdd P Q).Equiv (edZMul (a + b) edPointBase) :=
    fun hPV hPE hQV hQE =>
      ⟨edPointAdd_valid hPV hQV,
       extPointEquiv_trans
         (edPointAdd_valid (edZMul_valid edPointBase_valid _) (edZMul_valid edPointBase_valid _))
         (edPointAdd_congr hPV (edZMul_valid edPointBase_valid _)
           hQV (edZMul_valid edPointBase_valid _) hPE hQE)
         (extPointEquiv_symm (edZMul_add_pub edPointBase_valid _ _))⟩
  have h54 := combine h5.1 h5z h4.1 h4.2
  have h32 := combine h3.1 h3.2 h2.1 h2.2
  have h10 := combine h1.1 h1.2 h0.1 h0.2
  have h3210 := combine h32.1 h32.2 h10.1 h10.2
  have hAll := combine h54.1 h54.2 h3210.1 h3210.2
  have hBit : ∀ m : Nat,
      (if ((idx.val >>> m) &&& 1) == 1 then (1 : Int) else -1) = signedBit idx.val m := by
    intro m
    unfold signedBit natBit
    rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
    have hlt2 : (idx.val / 2 ^ m) % 2 < 2 := Nat.mod_lt _ (by decide)
    by_cases hm : (idx.val / 2 ^ m) % 2 = 1
    · simp [hm]
    · have h0 : (idx.val / 2 ^ m) % 2 = 0 := by omega
      simp [h0]
  have hBit0 : (if (idx.val &&& 1) == 1 then (1 : Int) else -1) = signedBit idx.val 0 := by
    simpa using hBit 0
  have hCoeff :
      (2 : Int) ^ (110 + sh) +
        (if ((idx.val >>> 4) &&& 1) == 1 then (1 : Int) else -1) * (2 : Int) ^ (88 + sh) +
      ((if ((idx.val >>> 3) &&& 1) == 1 then (1 : Int) else -1) * (2 : Int) ^ (66 + sh) +
        (if ((idx.val >>> 2) &&& 1) == 1 then (1 : Int) else -1) * (2 : Int) ^ (44 + sh) +
      ((if ((idx.val >>> 1) &&& 1) == 1 then (1 : Int) else -1) * (2 : Int) ^ (22 + sh) +
        (if (idx.val &&& 1) == 1 then (1 : Int) else -1) * (2 : Int) ^ sh)) =
      combTableVal 6 22 h.val idx.val := by
    rw [hBit0, hBit 1, hBit 2, hBit 3, hBit 4]
    unfold combTableVal combTableValAux
    have hp : ∀ a : Nat, (2 : Int) ^ (a + sh) = (2 : Int) ^ sh * (2 : Int) ^ a := fun a => by
      rw [Int.pow_add, Int.mul_comm]
    have hsh : 6 * 22 * h.val = sh := rfl
    rw [hsh, hp 110, hp 88, hp 66, hp 44, hp 22]
    change (2 : Int) ^ sh * (2 : Int) ^ 110 +
      signedBit idx.val 4 * ((2 : Int) ^ sh * (2 : Int) ^ 88) +
      (signedBit idx.val 3 * ((2 : Int) ^ sh * (2 : Int) ^ 66) +
        signedBit idx.val 2 * ((2 : Int) ^ sh * (2 : Int) ^ 44) +
      (signedBit idx.val 1 * ((2 : Int) ^ sh * (2 : Int) ^ 22) +
        signedBit idx.val 0 * (2 : Int) ^ sh)) =
      (2 : Int) ^ sh * ((2 : Int) ^ 110 +
        (0 + signedBit idx.val 0 * (2 : Int) ^ 0 +
          signedBit idx.val 1 * (2 : Int) ^ 22 +
          signedBit idx.val 2 * (2 : Int) ^ 44 +
          signedBit idx.val 3 * (2 : Int) ^ 66 +
          signedBit idx.val 4 * (2 : Int) ^ 88))
    generalize (2 : Int) ^ sh = p
    generalize (2 : Int) ^ 22 = c1
    generalize (2 : Int) ^ 44 = c2
    generalize (2 : Int) ^ 66 = c3
    generalize (2 : Int) ^ 88 = c4
    generalize (2 : Int) ^ 110 = c5
    generalize signedBit idx.val 0 = s0
    generalize signedBit idx.val 1 = s1
    generalize signedBit idx.val 2 = s2
    generalize signedBit idx.val 3 = s3
    generalize signedBit idx.val 4 = s4
    grind
  dsimp only [edComb6Point]
  rw [hCoeff] at hAll
  exact hAll

/-- `[oddAdjustL r] B ≡ edScalarmultBase r` unconditionally for EVERY 256-bit `r < 2^256`! -/
theorem edZMul_oddAdjustL_equiv_edScalarmultBase {r : Nat} (hr : r < 2 ^ 256) :
    (edZMul (oddAdjustL r : Int) edPointBase).Equiv (edScalarmultBase r) := by
  have hLlt : edL < 2 ^ 256 := by decide +kernel
  have hNML : (edNMul edL edPointBase).Equiv edPointNeutral :=
    extPointEquiv_trans (Boot0.edScalarmult_valid edPointBase_valid edL)
      (extPointEquiv_symm (edScalarmult_equiv_edNMul edPointBase_valid hLlt))
      edScalarmult_edL_equiv_neutral
  unfold oddAdjustL edScalarmultBase
  by_cases hodd : r % 2 = 1
  · simp only [hodd, ↓reduceIte]
    exact extPointEquiv_symm (edScalarmult_equiv_edNMul edPointBase_valid hr)
  · simp only [hodd, ↓reduceIte]
    change (edNMul (r + edL) edPointBase).Equiv (edScalarmult r edPointBase)
    have hAdd : (edNMul (r + edL) edPointBase).Equiv
        (edPointAdd (edNMul r edPointBase) (edNMul edL edPointBase)) := by
      rw [extPointEquiv_iff_aff (edNMul_valid edPointBase_valid (r + edL))
        (edPointAdd_valid (edNMul_valid edPointBase_valid r) (edNMul_valid edPointBase_valid edL)),
        aff_edPointAdd (edNMul_valid edPointBase_valid r) (edNMul_valid edPointBase_valid edL)]
      exact aff_edNMul_add edPointBase_valid r edL
    have hStep1 := extPointEquiv_trans
      (edPointAdd_valid (edNMul_valid edPointBase_valid r) (edNMul_valid edPointBase_valid edL))
      hAdd
      (edPointAdd_congr (edNMul_valid edPointBase_valid r) (edNMul_valid edPointBase_valid r)
        (edNMul_valid edPointBase_valid edL) edPointNeutral_valid
        (extPointEquiv_refl _) hNML)
    have hNeut : (edPointAdd (edNMul r edPointBase) edPointNeutral).Equiv
        (edNMul r edPointBase) := by
      have hvr := edNMul_valid edPointBase_valid r
      rw [extPointEquiv_iff_aff (edPointAdd_valid hvr edPointNeutral_valid) hvr,
        aff_edPointAdd hvr edPointNeutral_valid]
      have h0 : edNMul (r + 0) edPointBase = edNMul r edPointBase := rfl
      have ha := aff_edNMul_add edPointBase_valid r 0
      simpa [edNMul, h0] using ha.symm
    have hStep2 := extPointEquiv_trans
      (edPointAdd_valid (edNMul_valid edPointBase_valid r) edPointNeutral_valid)
      hStep1 hNeut
    exact extPointEquiv_trans (edNMul_valid edPointBase_valid r) hStep2
      (extPointEquiv_symm (edScalarmult_equiv_edNMul edPointBase_valid hr))

/-- Unconditional 264-bit bound `oddAdjustL r < 2^264` for every `r < 2^256`. -/
theorem oddAdjustL_lt_pow264 {r : Nat} (hr : r < 2 ^ 256) : oddAdjustL r < 2 ^ 264 := by
  have hL : edL < 2 ^ 256 := by decide +kernel
  unfold oddAdjustL
  split <;> omega

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio
