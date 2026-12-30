/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio.Common
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify1Bio.VerifySpecMath

/-!
# Linked `.rodata` Certificates & Precomputed `G` Table Proofs (`P256.Verify4Bio.RodataCert`)

Pure `<= std3` (ZERO Kraken imports) certificates binding the exact linked `.rodata`
sections of `p256_verify_mega_c{0..3}` to mathematical NIST P-256 constants:
1. Core 0: `bc_oncurve`, `bc_dblu`, `bc_zaddu`, `bc_bwd_norm` bytecode halfwords, `const_N`.
2. Core 1: `const_P`, `const_R_P`, `const_R2_P`, `const_B_MONT`, `const_INV2_P_R3_20`, `tbl_x_G`.
3. Core 2: `const_P`, `const_R_P`, `tbl_y_G`.
4. Core 3: `const_P`, `const_N`, `const_KN`, `const_N0INV_N`, `const_INV2_N_R2_20`.
5. Exact elliptic curve proof that `(tbl_x_G[i], tbl_y_G[i])` is the Montgomery-domain
   representation of `(2i + 1) · G` on NIST P-256 for all `i : Fin 16`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 768

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio

open LeanQbe.T.Examples.FiatCrypto.P256Ecc
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify1Bio
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
  (readWords readWords_length readWords_getElem)

@[expose] public section

def words32Nat : L32 → Nat
  | [] => 0
  | w :: ws => w.toNat + 2 ^ 32 * words32Nat ws

/-! ## 1. Rodata Word & Halfword Slices from Linked Binaries -/

def rodataSlice (cid : CoreId) (off n : Nat) : L32 :=
  (List.range n).map fun i => (megaImg cid).rodataWords.getD (off + i) 0#32

def c0BcOncurve : List (BitVec 16) :=
  [0x1013#16, 0x1004#16, 0x0044#16, 0x3044#16, 0x3044#16, 0x3044#16, 0x2244#16, 0xf000#16]

def c0BcDblu : List (BitVec 16) :=
  [0x2114#16, 0x1045#16, 0x0506#16, 0x0543#16, 0x0133#16, 0x1005#16, 0x3255#16, 0x2550#16,
   0x2055#16, 0x1050#16, 0x3600#16, 0x3600#16, 0x3061#16, 0x0151#16, 0x3311#16, 0xf000#16]

def c0BcZaddu : List (BitVec 16) :=
  [0x3025#16, 0x0544#16, 0x1056#16, 0x0627#16, 0x0600#16, 0x3136#16, 0x3072#16, 0x0211#16,
   0x1062#16, 0x3022#16, 0x3722#16, 0x3203#16, 0x0363#16, 0x3133#16, 0xf000#16]

def c0BcBwdNorm : List (BitVec 16) :=
  [0x1045#16, 0x0456#16, 0x0502#16, 0x0613#16, 0xf000#16]

def constPWords : L32 :=
  [0xffffffff#32, 0xffffffff#32, 0xffffffff#32, 0x00000000#32,
   0x00000000#32, 0x00000000#32, 0x00000001#32, 0xffffffff#32]

def constNWords : L32 :=
  [0xfc632551#32, 0xf3b9cac2#32, 0xa7179e84#32, 0xbce6faad#32,
   0xffffffff#32, 0xffffffff#32, 0x00000000#32, 0xffffffff#32]

def constKNWords : L32 :=
  [0x039cdaaf#32, 0x0c46353d#32, 0x58e8617b#32, 0x43190552#32]

def constN0InvNWord : W32 := 0xee00bc4f#32

def constRPWords : L32 :=
  [0x00000001#32, 0x00000000#32, 0x00000000#32, 0xffffffff#32,
   0xffffffff#32, 0xffffffff#32, 0xfffffffe#32, 0x00000000#32]

def constR2PWords : L32 :=
  [0x00000003#32, 0x00000000#32, 0xffffffff#32, 0xfffffffb#32,
   0xfffffffe#32, 0xffffffff#32, 0xfffffffd#32, 0x00000004#32]

def constBMontWords : L32 :=
  [0x29c4bddf#32, 0xd89cdf62#32, 0x78843090#32, 0xacf005cd#32,
   0xf7212ed6#32, 0xe5a220ab#32, 0x04874834#32, 0xdc30061d#32]

def constInv2PR3Words : L32 :=
  [0x00000000#32, 0x00000000#32, 0x00000000#32, 0x00000000#32,
   0x00000000#32, 0x00000100#32, 0x00000000#32, 0x00000000#32]

def constInv2NR2Words : L32 :=
  [0x27e83f73#32, 0x1598af7d#32, 0x5a802ab5#32, 0xe21db218#32,
   0xd10c5bed#32, 0xa3c688de#32, 0x5cf5c621#32, 0x74d2e4cc#32]

/-- Core 1 `tbl_x_G[i]` (8 words at `0x08c4 + 32*i`, rodata word index `43 + 8*i`). -/
def tblXGWords (i : Fin 16) : L32 := rodataSlice 1 (43 + 8 * i.val) 8

/-- Core 2 `tbl_y_G[i]` (8 words at `0x0980 + 32*i`, rodata word index `18 + 8*i`). -/
def tblYGWords (i : Fin 16) : L32 := rodataSlice 2 (18 + 8 * i.val) 8

/-- Core 1 `c1_p0_consts[k]` (`k ∈ 0..4`: P, R_P, R2_P, B_MONT, INV2_P_R3_20). -/
def c1P0ConstWords (k : Fin 5) : L32 :=
  match k.val with
  | 0 => constPWords
  | 1 => constRPWords
  | 2 => constR2PWords
  | 3 => constBMontWords
  | _ => constInv2PR3Words

/-! ## 2. Exact Linked `.rodata` Binding Theorems (`by decide`) -/

private theorem readWords_rodata {cid : CoreId} {im : Imem}
    (hld : MegaImemLoaded cid im) (off n : Nat) (hbound : off + n ≤ megaRodataLen cid) :
    readWords im (w32 (4 * (megaRodataWord cid + off))) n = rodataSlice cid off n := by
  have hsw := megaStackWord_le_1024 cid
  unfold megaStackWord at hsw
  apply List.ext_getElem
  · simp [readWords_length, rodataSlice]
  · intro i hi _
    have hlt : i < n := by
      rw [readWords_length] at hi
      exact hi
    rw [readWords_getElem im (w32 (4 * (megaRodataWord cid + off))) n i hlt
      (by simp only [BitVec.toNat_ofNat]; omega)]
    simp only [rodataSlice, List.getElem_map, List.getElem_range]
    have hidx : (w32 (4 * (megaRodataWord cid + off)) + w32 (4 * i)).extractLsb' 2 10 =
        BitVec.ofNat 10 (megaRodataWord cid + (off + i)) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.extractLsb', BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.shiftRight_eq_div_pow]
      omega
    rw [hidx]
    exact hld.2 (off + i) (by omega)

theorem c0_rodata_const_N {im : Imem} (hld : MegaImemLoaded 0 im) :
    readWords im 0x0dd8#32 8 = constNWords := by
  rw [show (0x0dd8#32 : W32) = w32 (4 * (megaRodataWord 0 + 22)) from rfl,
    readWords_rodata hld 22 8 (by decide)]
  decide

private theorem c1_p0_consts_cert :
    ∀ k : Fin 5, rodataSlice 1 (3 + 8 * k.val) 8 = c1P0ConstWords k := by decide

theorem c1_rodata_p0_const {im : Imem} (hld : MegaImemLoaded 1 im) (k : Fin 5) :
    readWords im (w32 (0x0824 + 32 * k.val)) 8 = c1P0ConstWords k := by
  have h1 : w32 (0x0824 + 32 * k.val) = w32 (4 * (megaRodataWord 1 + (3 + 8 * k.val))) := by
    congr 1
    change 0x0824 + 32 * k.val = 4 * (518 + (3 + 8 * k.val))
    omega
  rw [h1, readWords_rodata hld (3 + 8 * k.val) 8 (by change 3 + 8 * k.val + 8 ≤ 171; omega)]
  exact c1_p0_consts_cert k

theorem c1_rodata_tbl_x_G {im : Imem} (hld : MegaImemLoaded 1 im) (i : Fin 16) :
    readWords im (w32 (0x08c4 + 32 * i.val)) 8 = tblXGWords i := by
  have h1 : w32 (0x08c4 + 32 * i.val) = w32 (4 * (megaRodataWord 1 + (43 + 8 * i.val))) := by
    congr 1
    change 0x08c4 + 32 * i.val = 4 * (518 + (43 + 8 * i.val))
    omega
  rw [h1, readWords_rodata hld (43 + 8 * i.val) 8 (by change 43 + 8 * i.val + 8 ≤ 171; omega)]
  rfl

theorem c2_rodata_const_P {im : Imem} (hld : MegaImemLoaded 2 im) :
    readWords im 0x0940#32 8 = constPWords := by
  rw [show (0x0940#32 : W32) = w32 (4 * (megaRodataWord 2 + 2)) from rfl,
    readWords_rodata hld 2 8 (by decide)]
  decide

theorem c2_rodata_const_R_P {im : Imem} (hld : MegaImemLoaded 2 im) :
    readWords im 0x0960#32 8 = constRPWords := by
  rw [show (0x0960#32 : W32) = w32 (4 * (megaRodataWord 2 + 10)) from rfl,
    readWords_rodata hld 10 8 (by decide)]
  decide

theorem c2_rodata_tbl_y_G {im : Imem} (hld : MegaImemLoaded 2 im) (i : Fin 16) :
    readWords im (w32 (0x0980 + 32 * i.val)) 8 = tblYGWords i := by
  have h1 : w32 (0x0980 + 32 * i.val) = w32 (4 * (megaRodataWord 2 + (18 + 8 * i.val))) := by
    congr 1
    change 0x0980 + 32 * i.val = 4 * (590 + (18 + 8 * i.val))
    omega
  rw [h1, readWords_rodata hld (18 + 8 * i.val) 8 (by change 18 + 8 * i.val + 8 ≤ 146; omega)]
  rfl

theorem c3_rodata_const_P {im : Imem} (hld : MegaImemLoaded 3 im) :
    readWords im 0x0a70#32 8 = constPWords := by
  rw [show (0x0a70#32 : W32) = w32 (4 * (megaRodataWord 3 + 1)) from rfl,
    readWords_rodata hld 1 8 (by decide)]
  decide

theorem c3_rodata_const_N {im : Imem} (hld : MegaImemLoaded 3 im) :
    readWords im 0x0a90#32 8 = constNWords := by
  rw [show (0x0a90#32 : W32) = w32 (4 * (megaRodataWord 3 + 9)) from rfl,
    readWords_rodata hld 9 8 (by decide)]
  decide

theorem c3_rodata_const_KN {im : Imem} (hld : MegaImemLoaded 3 im) :
    readWords im 0x0ab0#32 4 = constKNWords := by
  rw [show (0x0ab0#32 : W32) = w32 (4 * (megaRodataWord 3 + 17)) from rfl,
    readWords_rodata hld 17 4 (by decide)]
  decide

theorem c3_rodata_const_N0InvN {im : Imem} (hld : MegaImemLoaded 3 im) :
    im.readWord (BitVec.ofNat 10 688) = constN0InvNWord := by
  have h := hld.2 21 (by decide)
  rw [show megaRodataWord 3 + 21 = 688 from rfl] at h
  rw [h]
  decide

theorem c3_rodata_const_Inv2NR2 {im : Imem} (hld : MegaImemLoaded 3 im) :
    readWords im 0x0ac4#32 8 = constInv2NR2Words := by
  rw [show (0x0ac4#32 : W32) = w32 (4 * (megaRodataWord 3 + 22)) from rfl,
    readWords_rodata hld 22 8 (by decide)]
  decide

/-- Extract the `k`-th 16-bit halfword starting at even byte address `base` inside Core 0's
`.rodata` (`0x0d80..0x0df8`). -/
def rodataHalfAt (cid : CoreId) (byteAddr : Nat) : BitVec 16 :=
  let w := (megaImg cid).rodataWords.getD (byteAddr / 4 - megaRodataWord cid) 0#32
  if (byteAddr / 2) % 2 = 1 then w.extractLsb' 16 16 else w.extractLsb' 0 16

theorem c0_rodata_half_read {im : Imem} (hld : MegaImemLoaded 0 im)
    {addr : Nat} (hlo : 0x0d80 ≤ addr) (hhi : addr < 0x0df8) (heven : addr % 2 = 0) :
    let w := im.readWord ((w32 addr).extractLsb' 2 10)
    (if (w32 addr).getLsbD 1 then w.extractLsb' 16 16 else w.extractLsb' 0 16) =
      rodataHalfAt 0 addr := by
  have hidx : (w32 addr).extractLsb' 2 10 =
      BitVec.ofNat 10 (megaRodataWord 0 + (addr / 4 - 864)) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    change (addr % 2 ^ 32) / 4 % 1024 = (864 + (addr / 4 - 864)) % 1024
    omega
  have hb1 : (w32 addr).getLsbD 1 = decide ((addr / 2) % 2 = 1) := by
    simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.testBit, Nat.shiftRight_eq_div_pow,
      Nat.pow_one, Nat.one_and_eq_mod_two, Nat.mod_eq_of_lt (by omega : addr < 2 ^ 32)]
    by_cases hm : (addr / 2) % 2 = 1 <;> simp [hm]
  dsimp only [rodataHalfAt]
  rw [hidx, hb1, hld.2 (addr / 4 - 864) (by change addr / 4 - 864 < 30; omega)]
  by_cases hm : (addr / 2) % 2 = 1 <;> simp [hm, megaRodataWord]

theorem c0_bc_oncurve_eq :
    (List.range 8).map (fun i => rodataHalfAt 0 (0x0d80 + 2 * i)) = c0BcOncurve := by decide

theorem c0_bc_dblu_eq :
    (List.range 16).map (fun i => rodataHalfAt 0 (0x0d90 + 2 * i)) = c0BcDblu := by decide

theorem c0_bc_zaddu_eq :
    (List.range 15).map (fun i => rodataHalfAt 0 (0x0db0 + 2 * i)) = c0BcZaddu := by decide

theorem c0_bc_bwd_norm_eq :
    (List.range 5).map (fun i => rodataHalfAt 0 (0x0dce + 2 * i)) = c0BcBwdNorm := by decide

/-! ## 3. Mathematical Values of Constants -/

theorem words32Nat_constP : words32Nat constPWords = p256 := by decide
theorem words32Nat_constN : words32Nat constNWords = n256 := by decide
theorem words32Nat_constKN : words32Nat constKNWords = kN % 2 ^ 128 := by decide
theorem words32Nat_constRP : words32Nat constRPWords = p256RMod := by decide
theorem words32Nat_constR2P : words32Nat constR2PWords = p256R2 := by decide
theorem words32Nat_constBMont : words32Nat constBMontWords = toMont b256 := by decide

theorem constInv2PR3_lt : words32Nat constInv2PR3Words < p256 := by decide
theorem constInv2NR2_lt : words32Nat constInv2NR2Words < n256 := by decide

theorem constInv2PR3_spec :
    (2 ^ 600 * words32Nat constInv2PR3Words) % p256 = (2 ^ 768) % p256 := by decide

theorem constInv2NR2_spec :
    (2 ^ 600 * words32Nat constInv2NR2Words) % n256 = (2 ^ 512) % n256 := by decide

theorem constBMont_fromMont : fromMont (words32Nat constBMontWords) = b256 := by decide

/-! ## 4. Exact Precomputed `G` Table Certification (`(2i + 1) · G` for all `i : Fin 16`) -/

def tblGAff (i : Fin 16) : AffPt :=
  .pt (fromMont (words32Nat (tblXGWords i))) (fromMont (words32Nat (tblYGWords i)))

theorem tblXG_lt_p256 : ∀ i : Fin 16, words32Nat (tblXGWords i) < p256 := by decide

theorem tblYG_lt_p256 : ∀ i : Fin 16, words32Nat (tblYGWords i) < p256 := by decide

private theorem fpDiv_eq_of_mul {a b lam : Nat} (hb : b % p256 ≠ 0) (hlam : lam < p256)
    (hmul : (lam * b) % p256 = a % p256) : fpDiv a b = lam := by
  have hf : toFp (fpDiv a b) = toFp lam := by
    apply fp_mul_cancel (c := toFp b) (fun h => hb (congrArg Fin.val h))
    have h1 : toFp b * toFp (fpDiv a b) = toFp a := by
      rw [Fin.mul_comm, ← toFp_mul, fpDiv_mul_cancel hb]
      exact Fin.ext (Nat.mod_mod a p256)
    have h2 : toFp b * toFp lam = toFp a := by
      rw [Fin.mul_comm, ← toFp_mul]
      exact Fin.ext (by simp [toFp, fpMul, hmul])
    exact h1.trans h2.symm
  have hv := congrArg Fin.val hf
  simpa only [toFp_val_of_lt (fpDiv_lt a b), toFp_val_of_lt hlam] using hv

private theorem affAdd_pt_eq_of_slope {x1 y1 x2 y2 lam x3 y3 : Nat}
    (hne : x1 ≠ x2) (hden : fpSub x2 x1 % p256 ≠ 0) (hlam : lam < p256)
    (hslope : (lam * fpSub x2 x1) % p256 = fpSub y2 y1 % p256)
    (hx3 : fpSub (fpSqr lam) (fpAdd x1 x2) = x3)
    (hy3 : fpSub (fpMul lam (fpSub x1 x3)) y1 = y3) :
    affAdd (.pt x1 y1) (.pt x2 y2) = .pt x3 y3 := by
  dsimp only [affAdd, affSlope]
  rw [ite_eq_right (fun h => hne h.1), ite_eq_right hne, fpDiv_eq_of_mul hden hlam hslope, hx3, hy3]

private def G2x : Nat := 0x7cf27b188d034f7e8a52380304b51ac3c08969e277f21b35a60b48fc47669978
private def G2y : Nat := 0x7775510db8ed040293d9ac69f7430dbba7dade63ce982299e04b79d227873d1
private def lam2G : Nat := 0xa249bcb3191802d3cb56fc75a8731f848e7b2caf080f3477a4e4d904a671af9d

private theorem affAdd_G_G : affAdd G_aff G_aff = .pt G2x G2y := by
  dsimp only [affAdd, affSlope, G_aff]
  have h1 : ¬(Gx = Gx ∧ Gy ≠ Gy) := fun h => h.2 rfl
  rw [ite_eq_right h1, ite_eq_left rfl,
    fpDiv_eq_of_mul (lam := lam2G) (by decide) (by decide) (by decide)]
  congr 1 <;> decide

private def tblGSlope (i : Fin 15) : Nat :=
  match i.val with
  | 0 => 0x28cdb0fe6681d140c59fb73f85f16459ca4cee083742bada762de4ca226a8086
  | 1 => 0x63fed8962c05ae08af71e0370a29504a31d75d0224fb0135dedbf2b49db4ec5a
  | 2 => 0x18c1a34f6673f28e46938ebf9b6006dfa555d9d25d6b2f629017ff18d0bdd6d4
  | 3 => 0xf99e2b967d8e0afc87caadb0694609415bcaba785f9c110a24a12fadca6231b6
  | 4 => 0x16dd88585b31ab7ff112ecd9f4f7021e8f490327404d0833e208ccc3b94e18ef
  | 5 => 0xf26e7352f2ca442ca443dc72bb30806740769a5076e020a6932f7e4ecf8e5cf1
  | 6 => 0x5d8068eeb9acd3d7640cc5e58c57a5869561fafb50e6d2a788471eb709ee40cd
  | 7 => 0x94b42c725619edcc2567830734ab89f75527be3cbfa32172a7cd1666e6d8b0c0
  | 8 => 0x7f544ca683248508d902654173b820bd07bf50e35e38368d1787f3cc381a8aca
  | 9 => 0x9963e06db1262bc2da74c1f1212160400a09ba886c4cdd460b7515583b19cb01
  | 10 => 0x38eb2669f352b6467818b12dd7ffac96f141f624eb9e71b16bcaa1fe11dc1889
  | 11 => 0x503b8ee6fb4ec9db19334b46079eb487740d7ab263ed23b87bb6832913f8fb68
  | 12 => 0x9dc9876d60d2b940459648fc2febacac7defd8bc65de1100f5f440c10e0be1a0
  | 13 => 0x572dbd3b9db75523665424d3be660cf644ceec62c58637dd7af9ae82e1708de5
  | _ => 0x60768624a1ae789cd1654e52cc26579e5c75bd5bcc7e299a18a11ee6bd5c40d

private theorem tblGAff_step_conds :
    ∀ i : Fin 15,
      let x1 := fromMont (words32Nat (tblXGWords ⟨i.val, by omega⟩))
      let y1 := fromMont (words32Nat (tblYGWords ⟨i.val, by omega⟩))
      let x3 := fromMont (words32Nat (tblXGWords ⟨i.val + 1, by omega⟩))
      let y3 := fromMont (words32Nat (tblYGWords ⟨i.val + 1, by omega⟩))
      let lam := tblGSlope i
      x1 ≠ G2x ∧
      fpSub G2x x1 % p256 ≠ 0 ∧
      lam < p256 ∧
      (lam * fpSub G2x x1) % p256 = fpSub G2y y1 % p256 ∧
      fpSub (fpSqr lam) (fpAdd x1 G2x) = x3 ∧
      fpSub (fpMul lam (fpSub x1 x3)) y1 = y3 := by decide

private theorem tblGAff_step (i : Fin 15) :
    affAdd (tblGAff ⟨i.val, by omega⟩) (.pt G2x G2y) = tblGAff ⟨i.val + 1, by omega⟩ := by
  unfold tblGAff
  have hc := tblGAff_step_conds i
  exact affAdd_pt_eq_of_slope hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2.1 hc.2.2.2.2.2

/-- **Precomputed `G` Table Exactness (`tblGAff_eq_affNMul`):**
For every `i : Fin 16`, `(tbl_x_G[i], tbl_y_G[i])` in `p256_verify_mega_c{1,2}` decodes from
Montgomery form to the exact affine NIST P-256 curve point `(2i + 1) · G`. -/
theorem tblGAff_eq_affNMul (i : Fin 16) : tblGAff i = affNMul (2 * i.val + 1) G_aff := by
  rcases i with ⟨n, hn⟩
  induction n with
  | zero =>
    change tblGAff ⟨0, by decide⟩ = G_aff
    unfold tblGAff G_aff
    congr 1 <;> decide
  | succ k ih =>
    have hprev := ih (by omega)
    have hstep := tblGAff_step ⟨k, by omega⟩
    rw [← hstep, hprev, ← affAdd_G_G]
    have hG : G_aff.onCurve := ⟨by decide, by decide, by decide⟩
    have hassoc := affAdd_assoc (affNMul_onCurve hG (2 * k + 1)) hG hG
    rw [← hassoc]
    rfl

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio
