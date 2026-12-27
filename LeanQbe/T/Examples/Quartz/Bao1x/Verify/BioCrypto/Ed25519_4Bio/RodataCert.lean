/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_4Bio.Common
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_1Bio.RodataCert
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.CombAndScalarSMath
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.SgUpdateDeMath

/-!
# 4-Core `.rodata` Certificates (`Ed25519_4Bio.RodataCert`)

Kernel-checked (`<= std3`, zero `native_decide`, zero `sorry`) certificates for ALL `.rodata`
tables across the 4 finalized `ed25519_4core_c{0,1,2,3}` Phase-A binaries:
1. Core 2 (`ed25519_4core_c2`): `const_L = edL` (`0x0ea4`), `const_inv2_590 = constInv2_590`
   (`0x0ec4`).
2. Cores 0, 1, 3 (`tbl_ymx`, `tbl_ypx`, `tbl_2dxy`, 64 entries = `T_lo[0..31]` ++ `T_hi[0..31]`):
   every entry `(h, idx)` (`h ∈ {0, 1}`, `idx ∈ 0..31`) matches the exact twisted-Edwards
   signed `2×6`-comb (`w = 6, t = 2, d = 22`) point `ed4CombPoint h idx`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 600

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_4Bio

open LeanQbe.T.Examples.Crypto.Ed25519
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_1Bio
  (edBasePow2 edPointNeg edSignedTooth edDoubleN nielsMatchesPointB)
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency (limbs32Val)

@[expose] public section

/-! ## 1. Core 2 `.rodata` Constants (`const_L`, `const_inv2_590`) -/

/-- Exact 8-word `const_L` slice from `ed25519_4core_c2.rodataWords`. -/
def c2ConstLWords : List (BitVec 32) := ed25519_4core_c2.rodataWords.take 8

/-- Exact 8-word `const_inv2_590` slice from `ed25519_4core_c2.rodataWords`. -/
def c2ConstInv2Words : List (BitVec 32) := (ed25519_4core_c2.rodataWords.drop 8).take 8

theorem c2ConstLWords_val : limbs32Val c2ConstLWords = edL := by decide +kernel

theorem c2ConstInv2Words_val : limbs32Val c2ConstInv2Words = constInv2_590 := by decide +kernel

theorem c2ConstLWords_len : c2ConstLWords.length = 8 := by decide

theorem c2ConstInv2Words_len : c2ConstInv2Words.length = 8 := by decide

/-! ## 2. 4-Core `2×6`-Comb (`w=6, t=2, d=22`) Table Words & Spec Points -/

/-- Extract 8-word entry `idx < 64` from core `cid`'s `.rodata` table (`cid ∈ {0, 1, 3}`). -/
def coreTblWords (cid : CoreId) (h : Fin 2) (idx : Fin 32) : List (BitVec 32) :=
  ((imgOfCore cid).rodataWords.drop (8 * (32 * h.val + idx.val))).take 8

theorem coreTblWords_len (cid : CoreId) (h : Fin 2) (idx : Fin 32)
    (h512 : coreRodataLen cid = 512) :
    (coreTblWords cid h idx).length = 8 := by
  simp only [coreTblWords, List.length_take, List.length_drop, coreRodataLen_exact, h512]
  omega

/-- Niels triple `(ymx, ypx, 2dxy)` stored across Cores `0, 1, 3` `.rodata` for `(h, idx)`. -/
def ed4RodataNiels (h : Fin 2) (idx : Fin 32) : Nat × Nat × Nat :=
  (limbs32Val (coreTblWords 0 h idx),
   limbs32Val (coreTblWords 1 h idx),
   limbs32Val (coreTblWords 3 h idx))

/-- Exact twisted-Edwards point for `2×6`-comb half `h ∈ {0, 1}`, index `idx ∈ 0..31`:
`P(h, idx) = +[2^(132h+110)]B ± [2^(132h+88)]B ± [2^(132h+66)]B ± [2^(132h+44)]B ±
 [2^(132h+22)]B ± [2^(132h)]B`. -/
def ed4CombPoint (h : Fin 2) (idx : Fin 32) : ExtPoint :=
  let sh := 132 * h.val
  let p0 := edSignedTooth sh ((idx.val &&& 1) == 1)
  let p1 := edSignedTooth (22 + sh) (((idx.val >>> 1) &&& 1) == 1)
  let p2 := edSignedTooth (44 + sh) (((idx.val >>> 2) &&& 1) == 1)
  let p3 := edSignedTooth (66 + sh) (((idx.val >>> 3) &&& 1) == 1)
  let p4 := edSignedTooth (88 + sh) (((idx.val >>> 4) &&& 1) == 1)
  let p5 := edBasePow2 (110 + sh)
  edPointAdd (edPointAdd (edPointAdd p5 p4) (edPointAdd p3 p2)) (edPointAdd p1 p0)

/-- Signed integer scalar multiple represented by `ed4CombPoint h idx`
(equals `combTableVal 6 22 h.val idx.val`). -/
def ed4CombCoeffInt (h : Fin 2) (idx : Fin 32) : Int :=
  let sh := 132 * h.val
  let s (b : Bool) : Int := if b then 1 else -1
  (2 : Int) ^ (110 + sh) +
  s (((idx.val >>> 4) &&& 1) == 1) * (2 : Int) ^ (88 + sh) +
  s (((idx.val >>> 3) &&& 1) == 1) * (2 : Int) ^ (66 + sh) +
  s (((idx.val >>> 2) &&& 1) == 1) * (2 : Int) ^ (44 + sh) +
  s (((idx.val >>> 1) &&& 1) == 1) * (2 : Int) ^ (22 + sh) +
  s ((idx.val &&& 1) == 1) * (2 : Int) ^ sh

end

/-! ## 3. Fast Precomputed Tooth Certificates & O(N) Table Check -/

private def chunk8Limbs4 : List (BitVec 32) → List Nat
  | w0 :: w1 :: w2 :: w3 :: w4 :: w5 :: w6 :: w7 :: rest =>
      limbs32Val [w0, w1, w2, w3, w4, w5, w6, w7] :: chunk8Limbs4 rest
  | _ => []

private theorem chunk8Limbs4_getD :
    ∀ (ws : List (BitVec 32)) (k : Nat), 8 * (k + 1) ≤ ws.length →
      (chunk8Limbs4 ws).getD k 0 = limbs32Val ((ws.drop (8 * k)).take 8) := by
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
      simp only [chunk8Limbs4, List.getD_cons_succ]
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

private theorem edDoubleN_eq_edBasePow2 (m n : Nat) :
    edDoubleN (edBasePow2 m) n = edBasePow2 (m + n) := by
  induction n generalizing m with
  | zero => rfl
  | succ k ih =>
    simp only [edDoubleN]
    rw [show edPointDouble (edBasePow2 m) = edBasePow2 (m + 1) from rfl, ih]
    congr 1
    omega

private def ed4Tooth0 : ExtPoint := edPointBase
private def ed4Tooth1 : ExtPoint :=
  ⟨0x545d06c8ac5410b154c3c27a3be21fdac05ca3673977478762fa946300439142,
   0x38bdb3bdece73a44eef0f77954589af1989b4c17da736998c2fad83cb7a50cb4,
   0x5876201b3c83c01112bf7bb5de6a0f3be389e0dbb9a0d17636776baed57756ef,
   0x1fe13eed6c24891b66f1b7bdb930a780cac60cf2907a188da6918c489c83d52b⟩
private def ed4Tooth2 : ExtPoint :=
  ⟨0x03b79cfb3d1b9bae225ecb5d12a76a59da6b0517cab1703e822a79f37c618caa,
   0x6f38c765e1bbaf622c442aa7afc295b721ddb4864e7448474ae73acba2f73b7b,
   0x0912d9ba997a661e6ab96fcb5d566b846f4b209dc3a8bad54c4e83884556b0b1,
   0x629fe64a266fbb946ff3d04e4028be56ee148c913b6789b3f91559109746823c⟩
private def ed4Tooth3 : ExtPoint :=
  ⟨0x617d47ab4c58c809f5974bf67864f90687c6b256dff64f9a0b1bbba4788834e7,
   0x6c14dcb2afb2dd07c63bc714023c439418dd577bbe209600f0f8f2c549864a7d,
   0x66a53390ca2975a499c76fc49244e8fa6ad59096f163e7a026d86f3d19e7b3ed,
   0x778f065b23d98be5ce3bfe92750f4b174a48138b931f9134f9283087f265a852⟩
private def ed4Tooth4 : ExtPoint :=
  ⟨0x0eb4f22528897e58810b8a7b0072dd5ba1d65ba41e5a9c09baa68a750e6f3fe7,
   0x34e5d7fe5c968efb48faf1d63477250ef4d29cc522f24d4ed4eed1511c2429f4,
   0x070b40f0c9a6e5a73199882c4dc5ce434923970e908e39b94f8d43cdae204dec,
   0x7b3af2bda1fc5f39eb4248a5189a9e7ebda1ceb5f41d8ae8850f18ae58e9a808⟩
private def ed4Tooth5 : ExtPoint :=
  ⟨0x3472361766eefd85790fd9d70bdea6c60a02759c63dd620e71cdde7a3cb3aa54,
   0x753c253c1f02f08bf804f5570bafbe08c5d5be9b174f040843246a85d14ed0d7,
   0x6c135c2216cd3a54c2cb24f7a6beacca7a041a61867983447a95e962b78399b6,
   0x281e6d7f00591cfd0ef21b578944dd768d67bd72cbc0e1625a0a0cd002c94d25⟩
private def ed4Tooth6 : ExtPoint :=
  ⟨0x5f4e609791ee2e47440f018f95bf8082647999db1df4064ff5063346389ee8f7,
   0x2145f26915b884bc14c622711ef4df62fdbc7c640f3a113e62169d7e13867c2d,
   0x58a3b8d887fa49bb71865180999b58348fc5613fb6af361ccca8593ba9fa0b6e,
   0x4e1a32e86784afc84856107d59af85f4169a09a00b5c997431bef0c3ed356c67⟩
private def ed4Tooth7 : ExtPoint :=
  ⟨0x0e32adf2d70fb1b77e8ec5734254d61548c11c232b00008ab6a938583b38a052,
   0x487d5521f2d26516e88e647191fd89e58383d6d11f631afd409a2308e1920040,
   0x688be6e0ae9fd21ec548edf5b386b89427e6731768e9022d1fc4f985caf7db52,
   0x573c61405fa660cb4b9e32d3b18cd8c30668dffd4a11e957076e01d6d708935b⟩
private def ed4Tooth8 : ExtPoint :=
  ⟨0x22e7c90868225b8833e59557030c4eccec0ab67d1d0975c992f078f0c63766b3,
   0x2f92f0fb7f76a0b2c101173dd53b987e548a31a2184f554a58a84428a5e3e23c,
   0x246836b28d19b1d62a15a553f9f0a1c29c591bb11d0610e764b882b3fc4fba4c,
   0x16ecd8993c3f3f3643389631a40b9bb85a14a890f4fc3c68f76c20c7ba950f19⟩
private def ed4Tooth9 : ExtPoint :=
  ⟨0x383ef0e62b919069f6e85a0d68efba181bbc4108beedca44024a75419c31b0a8,
   0x3cbbe8efc10bddbb28fb18d3ef3a228b020f0d8ff003829f60048bd7205ddbf2,
   0x01a58ca61381dd4797b73321f3bf33b1e849059ded48f9d754863429cc48d5ae,
   0x5310ca03b4ed768fea747e3506c6474d4a5690364a664b6df4d8142f68798a28⟩
private def ed4Tooth10 : ExtPoint :=
  ⟨0x170e5af42c2c0e16877ebb0ac200f1431819008e2b8b85da5a94a937253ca3ba,
   0x083f4149b746d6cdc8d82392e0accbc5d45920406539a7831bd83b780dd96f92,
   0x580042bfd371dd294eb724dea9285f17070eb51ea69865fb830841f4cd0b95f7,
   0x10d39fb1d9d9176e6d5e26281860515dbf0b3a6a75666afc059402916ce54cdd⟩
private def ed4Tooth11 : ExtPoint :=
  ⟨0x3fc8fce71f955c70f8d617eb6e0558c56780d06c1e3c977bdc8d48e07b3fde14,
   0x336c982dbcc91d4362fa243e0e739b53448574f341eb416ecc945ce9eabfc85c,
   0x6251182dd7d02428164fccf8f0b5c196ef8ef4631b6ff53b796002fafd90bdd0,
   0x6bd4567f1476f8b0166c170b047d2df3c9a432fa813b8388210ae484a4375132⟩

private theorem ed4Tooth1_step : edDoubleN ed4Tooth0 22 = ed4Tooth1 := by decide +kernel
private theorem ed4Tooth2_step : edDoubleN ed4Tooth1 22 = ed4Tooth2 := by decide +kernel
private theorem ed4Tooth3_step : edDoubleN ed4Tooth2 22 = ed4Tooth3 := by decide +kernel
private theorem ed4Tooth4_step : edDoubleN ed4Tooth3 22 = ed4Tooth4 := by decide +kernel
private theorem ed4Tooth5_step : edDoubleN ed4Tooth4 22 = ed4Tooth5 := by decide +kernel
private theorem ed4Tooth6_step : edDoubleN ed4Tooth5 22 = ed4Tooth6 := by decide +kernel
private theorem ed4Tooth7_step : edDoubleN ed4Tooth6 22 = ed4Tooth7 := by decide +kernel
private theorem ed4Tooth8_step : edDoubleN ed4Tooth7 22 = ed4Tooth8 := by decide +kernel
private theorem ed4Tooth9_step : edDoubleN ed4Tooth8 22 = ed4Tooth9 := by decide +kernel
private theorem ed4Tooth10_step : edDoubleN ed4Tooth9 22 = ed4Tooth10 := by decide +kernel
private theorem ed4Tooth11_step : edDoubleN ed4Tooth10 22 = ed4Tooth11 := by decide +kernel

private theorem ed4Tooth0_eq : ed4Tooth0 = edBasePow2 0 := rfl
private theorem ed4Tooth1_eq : ed4Tooth1 = edBasePow2 22 := by
  rw [← ed4Tooth1_step, ed4Tooth0_eq, edDoubleN_eq_edBasePow2]
private theorem ed4Tooth2_eq : ed4Tooth2 = edBasePow2 44 := by
  rw [← ed4Tooth2_step, ed4Tooth1_eq, edDoubleN_eq_edBasePow2]
private theorem ed4Tooth3_eq : ed4Tooth3 = edBasePow2 66 := by
  rw [← ed4Tooth3_step, ed4Tooth2_eq, edDoubleN_eq_edBasePow2]
private theorem ed4Tooth4_eq : ed4Tooth4 = edBasePow2 88 := by
  rw [← ed4Tooth4_step, ed4Tooth3_eq, edDoubleN_eq_edBasePow2]
private theorem ed4Tooth5_eq : ed4Tooth5 = edBasePow2 110 := by
  rw [← ed4Tooth5_step, ed4Tooth4_eq, edDoubleN_eq_edBasePow2]
private theorem ed4Tooth6_eq : ed4Tooth6 = edBasePow2 132 := by
  rw [← ed4Tooth6_step, ed4Tooth5_eq, edDoubleN_eq_edBasePow2]
private theorem ed4Tooth7_eq : ed4Tooth7 = edBasePow2 154 := by
  rw [← ed4Tooth7_step, ed4Tooth6_eq, edDoubleN_eq_edBasePow2]
private theorem ed4Tooth8_eq : ed4Tooth8 = edBasePow2 176 := by
  rw [← ed4Tooth8_step, ed4Tooth7_eq, edDoubleN_eq_edBasePow2]
private theorem ed4Tooth9_eq : ed4Tooth9 = edBasePow2 198 := by
  rw [← ed4Tooth9_step, ed4Tooth8_eq, edDoubleN_eq_edBasePow2]
private theorem ed4Tooth10_eq : ed4Tooth10 = edBasePow2 220 := by
  rw [← ed4Tooth10_step, ed4Tooth9_eq, edDoubleN_eq_edBasePow2]
private theorem ed4Tooth11_eq : ed4Tooth11 = edBasePow2 242 := by
  rw [← ed4Tooth11_step, ed4Tooth10_eq, edDoubleN_eq_edBasePow2]

private def ed4SignedFast (P : ExtPoint) (b : Bool) : ExtPoint :=
  if b then P else edPointNeg P

private def ed4CombPointFast (h : Fin 2) (idx : Fin 32) : ExtPoint :=
  let (t0, t1, t2, t3, t4, t5) :=
    if h.val = 0 then (ed4Tooth0, ed4Tooth1, ed4Tooth2, ed4Tooth3, ed4Tooth4, ed4Tooth5)
    else (ed4Tooth6, ed4Tooth7, ed4Tooth8, ed4Tooth9, ed4Tooth10, ed4Tooth11)
  let p0 := ed4SignedFast t0 ((idx.val &&& 1) == 1)
  let p1 := ed4SignedFast t1 (((idx.val >>> 1) &&& 1) == 1)
  let p2 := ed4SignedFast t2 (((idx.val >>> 2) &&& 1) == 1)
  let p3 := ed4SignedFast t3 (((idx.val >>> 3) &&& 1) == 1)
  let p4 := ed4SignedFast t4 (((idx.val >>> 4) &&& 1) == 1)
  edPointAdd (edPointAdd (edPointAdd t5 p4) (edPointAdd p3 p2)) (edPointAdd p1 p0)

private theorem ed4CombPointFast_eq (h : Fin 2) (idx : Fin 32) :
    ed4CombPointFast h idx = ed4CombPoint h idx := by
  rcases h with ⟨hv, hlt⟩
  match hv, hlt with
  | 0, _ =>
    simp [ed4CombPointFast, ed4CombPoint, ed4SignedFast, edSignedTooth,
      ed4Tooth0_eq, ed4Tooth1_eq, ed4Tooth2_eq, ed4Tooth3_eq, ed4Tooth4_eq, ed4Tooth5_eq]
  | 1, _ =>
    simp [ed4CombPointFast, ed4CombPoint, ed4SignedFast, edSignedTooth,
      ed4Tooth6_eq, ed4Tooth7_eq, ed4Tooth8_eq, ed4Tooth9_eq, ed4Tooth10_eq, ed4Tooth11_eq]

private def checkAll64Entries (ymx ypx dxy : List Nat) : Bool :=
  (List.finRange 2).all fun h =>
    (List.finRange 32).all fun idx =>
      let k := 32 * h.val + idx.val
      nielsMatchesPointB (ymx.getD k 0, ypx.getD k 0, dxy.getD k 0) (ed4CombPointFast h idx)

private theorem checkAll64Entries_true :
    checkAll64Entries
      (chunk8Limbs4 ed25519_4core_c0.rodataWords)
      (chunk8Limbs4 ed25519_4core_c1.rodataWords)
      (chunk8Limbs4 ed25519_4core_c3.rodataWords) = true := by
  decide +kernel

public section

/-- **64-Entry `2×6`-Comb `.rodata` Certificate (`ed4_rodata_niels_matches`):**
Every precomputed Niels triple `(tbl_ymx[h,idx], tbl_ypx[h,idx], tbl_2dxy[h,idx])` across
Cores `0, 1, 3` satisfies cleared-denominator equality with `ed4CombPoint h idx` (`< p25519`). -/
theorem ed4_rodata_niels_matches (h : Fin 2) (idx : Fin 32) :
    nielsMatchesPointB (ed4RodataNiels h idx) (ed4CombPoint h idx) = true := by
  have hall := checkAll64Entries_true
  simp only [checkAll64Entries, List.all_eq_true] at hall
  have h1 := hall h (List.mem_finRange h) idx (List.mem_finRange idx)
  have h0 : (chunk8Limbs4 ed25519_4core_c0.rodataWords).getD (32 * h.val + idx.val) 0 =
      limbs32Val (coreTblWords 0 h idx) :=
    chunk8Limbs4_getD ed25519_4core_c0.rodataWords (32 * h.val + idx.val) (by
      have hl : ed25519_4core_c0.rodataWords.length = 512 := coreRodataLen_exact 0
      omega)
  have h1' : (chunk8Limbs4 ed25519_4core_c1.rodataWords).getD (32 * h.val + idx.val) 0 =
      limbs32Val (coreTblWords 1 h idx) :=
    chunk8Limbs4_getD ed25519_4core_c1.rodataWords (32 * h.val + idx.val) (by
      have hl : ed25519_4core_c1.rodataWords.length = 512 := coreRodataLen_exact 1
      omega)
  have h3 : (chunk8Limbs4 ed25519_4core_c3.rodataWords).getD (32 * h.val + idx.val) 0 =
      limbs32Val (coreTblWords 3 h idx) :=
    chunk8Limbs4_getD ed25519_4core_c3.rodataWords (32 * h.val + idx.val) (by
      have hl : ed25519_4core_c3.rodataWords.length = 512 := coreRodataLen_exact 3
      omega)
  rw [h0, h1', h3, ed4CombPointFast_eq] at h1
  exact h1

theorem ed4CombCoeffInt_eq_combTableVal (h : Fin 2) (idx : Fin 32) :
    ed4CombCoeffInt h idx = combTableVal 6 22 h.val idx.val := by
  revert h idx
  decide +kernel

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_4Bio
