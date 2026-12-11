/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Sha512Kit

/-!
# Kernel-Checked FIPS 180-4 SHA-512 Certificate for `v0.10.0` `boot0 code only` (`<= std3`)
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Sha512CodeCert`)

Proves directly in Lean's kernel (`<= std3`, zero `native_decide`, zero custom axioms) that
the `boot0` code-only slice (`bao1xBoot0Bytes[0x300..93296]`, `92,528` B) has the exact
official `v0.10.0` (`5397e1b48`) `baobit` (`441559d7e1984623ec0a52f60f90240c740b6c41`)
SHA-512 digest:
`563802e7f10fd0ca0a1c700c6313eff624aa57d9cd88d3c33af4b720eff548043`
`2e01c116925a324a96e12d92953d7cb6076ea4557a22058e1a61be4c2b4dee2`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0

open LeanQbe.T.Examples.Crypto.Sha512.Spec

public section

private noncomputable def cSt0 : St512N := initState512N
private noncomputable def cSt1 : St512N :=
  ⟨0x25daff980ca6ec5c, 0x87dbaaf90d02c62f, 0x658f4a6cf5ad6098, 0xc3ad3543456d785a,
   0x6fcea90963b7aba6, 0xc74c23036a6b09bd, 0x5feb3853eb30f45f, 0x2fc4dc69b510e5db⟩
private theorem cStep1 : compressBoot0ChunksN 64 6 cSt0 = cSt1 :=
  St512N.eq_of_beq (by decide +kernel)
private noncomputable def cSt2 : St512N :=
  ⟨0x514fdc0bda65e9e9, 0x2ebd269782bb82a9, 0xa951f59a3cb2a957, 0x62eaf9ac6249bb74,
   0xdad7dc8381bea7f9, 0xe8f9f5edd589f419, 0xe82b59bc4f77279d, 0xdfcb944b1045d781⟩
private theorem cStep2 : compressBoot0ChunksN 64 70 cSt1 = cSt2 :=
  St512N.eq_of_beq (by decide +kernel)
private noncomputable def cSt3 : St512N :=
  ⟨0xe5936b82691fe242, 0xdb1514fb60de192f, 0x72744a764352c641, 0x2a144549ef68c8f3,
   0x447401d5e8c977ca, 0x7f7e72f2b6bfbba0, 0x332f490b6949a889, 0x76eec99ec4835191⟩
private theorem cStep3 : compressBoot0ChunksN 64 134 cSt2 = cSt3 :=
  St512N.eq_of_beq (by decide +kernel)
private noncomputable def cSt4 : St512N :=
  ⟨0x6354a09db8303bd5, 0x7b79298aacdf9ff8, 0x214debc5241cbcf3, 0xdf71d7382b4231b5,
   0xc4ea302461b01cd4, 0x516613de48f3d3cd, 0x1ebdc77edcdc05f3, 0x614c3722aa0abfa7⟩
private theorem cStep4 : compressBoot0ChunksN 64 198 cSt3 = cSt4 :=
  St512N.eq_of_beq (by decide +kernel)
private noncomputable def cSt5 : St512N :=
  ⟨0xcb52d204246b4b98, 0x8390928f7855b37b, 0xcababbb01225e1d7, 0x3cf7ac89fc78c998,
   0x837551ab97bd677e, 0x3e8ac417e1dad27b, 0xa930121a635ccd68, 0x1bc344ed085b71e7⟩
private theorem cStep5 : compressBoot0ChunksN 64 262 cSt4 = cSt5 :=
  St512N.eq_of_beq (by decide +kernel)
private noncomputable def cSt6 : St512N :=
  ⟨0x77dbdef9a2b0271b, 0xe97525708f552c84, 0x6177ae522b278d08, 0x53a56a8257386cb8,
   0x12a0486b016a7a9b, 0x7d3d22207e089dab, 0xc1f0768e30528979, 0x66aa8c3951372cf5⟩
private theorem cStep6 : compressBoot0ChunksN 64 326 cSt5 = cSt6 :=
  St512N.eq_of_beq (by decide +kernel)
private noncomputable def cSt7 : St512N :=
  ⟨0x95bd58e8a3efe5e8, 0x24053f59d7b0ee61, 0xc08c8b01b5f28424, 0x6656a9f61a58d3cc,
   0xb0d7f52166e3c8b9, 0x50dea6dd1562f40f, 0x87543bcd4d19afa3, 0x0c89706d9e3484d4⟩
private theorem cStep7 : compressBoot0ChunksN 64 390 cSt6 = cSt7 :=
  St512N.eq_of_beq (by decide +kernel)
private noncomputable def cSt8 : St512N :=
  ⟨0xef67c00e80c49064, 0xa9d11e090fbb44ac, 0x9c244f3be4b36a73, 0x064e9a9ed70105b5,
   0x438c6ca91512f56e, 0xf9a94d3a9e666358, 0xca3fda8ccaf6b15b, 0x63edefa97a6a8af5⟩
private theorem cStep8 : compressBoot0ChunksN 64 454 cSt7 = cSt8 :=
  St512N.eq_of_beq (by decide +kernel)
private noncomputable def cSt9 : St512N :=
  ⟨0x4452794f0ef82e7c, 0x211ada51e75236ce, 0xa1564e09be29223b, 0x2c76ca9720afcc44,
   0x954d115d37c8e16d, 0x1b86c65feff38b7b, 0x169f32de781aa55f, 0x0e5b4c7e5a1b19e0⟩
private theorem cStep9 : compressBoot0ChunksN 64 518 cSt8 = cSt9 :=
  St512N.eq_of_beq (by decide +kernel)
private noncomputable def cSt10 : St512N :=
  ⟨0x012bbdc7cea6df2b, 0xd29d39c8ded083bf, 0x24467497bb549937, 0xa6d2b593c8ae8d8a,
   0x77a54568f0d0b7fa, 0x11c1b7ca6da08569, 0x48a9fc3e22658629, 0xa336e46b4304e91c⟩
private theorem cStep10 : compressBoot0ChunksN 64 582 cSt9 = cSt10 :=
  St512N.eq_of_beq (by decide +kernel)
private noncomputable def cSt11 : St512N :=
  ⟨0x80aae4b1c83b3b04, 0xd1fcd974f926d779, 0xdf48ecf3738f171a, 0xea8a041de28273d2,
   0xb6c96f265063206b, 0xd62af72ed9ed86f9, 0xb7ef7148afeb53a9, 0x03250fb835273908⟩
private theorem cStep11 : compressBoot0ChunksN 64 646 cSt10 = cSt11 :=
  St512N.eq_of_beq (by decide +kernel)
private noncomputable def cSt12 : St512N :=
  ⟨0x5d0d5fee0d8c5b26, 0xe0f72df455b0a1e1, 0x02cdbb760bc5ae41, 0x01e04b978434cc90,
   0xafc7ebdf64f2c14b, 0x90d27d432e0589ff, 0x6e501d1720627ad2, 0x46777a9e4a5e070e⟩
private theorem cStep12 : compressBoot0ChunksN 18 710 cSt11 = cSt12 :=
  St512N.eq_of_beq (by decide +kernel)
private noncomputable def codeBlk722 : Blk512N :=
  ⟨0x605101606e510160, 0x7c51016089510160, 0x935101609f510160, 0xab510160b8510160,
   0xc2510160d1510160, 0xcc4d0160dd510160, 0xea510160f7510160, 0x0952016018520160,
   0x2452016030520160, 0x3b52016045520160, 0x5052016061520160, 0x0b00000007000000,
   0x0d000000be520160, 0xc85b0160dd510160, 0x8000000000000000, 0x0000000000000000⟩
private noncomputable def codeBlk723 : Blk512N :=
  ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x00000000000b4b80⟩
private noncomputable def cSt723 : St512N :=
  ⟨0x8881ed358e8079d3, 0x6a24a7ea09ae609a, 0x6f3f060e77b58fb2, 0xe4f06440b5c5a911,
   0x6ca7a8f2eef2667e, 0xc4b517812df9b61d, 0xf502189f3376402b, 0x29bf3bd7ffc91bb3⟩
private noncomputable def cStFinal : St512N :=
  ⟨0x563802e7f10fd0ca, 0x0a1c700c6313eff6, 0x24aa57d9cd88d3c3, 0x3af4b720eff54804,
   0x32e01c116925a324, 0xa96e12d92953d7cb, 0x6076ea4557a22058, 0xe1a61be4c2b4dee2⟩
private theorem cStep722 : sha512CompressN cSt12 codeBlk722 = cSt723 :=
  St512N.eq_of_beq (by decide +kernel)
private theorem cStep723 : sha512CompressN cSt723 codeBlk723 = cStFinal :=
  St512N.eq_of_beq (by decide +kernel)

private theorem code_rom_722 : compressBoot0ChunksN 722 6 initState512N = cSt12 := by
  have h0 : compressBoot0ChunksN 0 6 initState512N = cSt0 := rfl
  have h1 : compressBoot0ChunksN 64 6 initState512N = cSt1 := by
    rw [show (64 : Nat) = 0 + 64 by rfl, compressBoot0ChunksN_add,
        show 6 + 0 = 6 by rfl, h0, cStep1]
  have h2 : compressBoot0ChunksN 128 6 initState512N = cSt2 := by
    rw [show (128 : Nat) = 64 + 64 by rfl, compressBoot0ChunksN_add,
        show 6 + 64 = 70 by rfl, h1, cStep2]
  have h3 : compressBoot0ChunksN 192 6 initState512N = cSt3 := by
    rw [show (192 : Nat) = 128 + 64 by rfl, compressBoot0ChunksN_add,
        show 6 + 128 = 134 by rfl, h2, cStep3]
  have h4 : compressBoot0ChunksN 256 6 initState512N = cSt4 := by
    rw [show (256 : Nat) = 192 + 64 by rfl, compressBoot0ChunksN_add,
        show 6 + 192 = 198 by rfl, h3, cStep4]
  have h5 : compressBoot0ChunksN 320 6 initState512N = cSt5 := by
    rw [show (320 : Nat) = 256 + 64 by rfl, compressBoot0ChunksN_add,
        show 6 + 256 = 262 by rfl, h4, cStep5]
  have h6 : compressBoot0ChunksN 384 6 initState512N = cSt6 := by
    rw [show (384 : Nat) = 320 + 64 by rfl, compressBoot0ChunksN_add,
        show 6 + 320 = 326 by rfl, h5, cStep6]
  have h7 : compressBoot0ChunksN 448 6 initState512N = cSt7 := by
    rw [show (448 : Nat) = 384 + 64 by rfl, compressBoot0ChunksN_add,
        show 6 + 384 = 390 by rfl, h6, cStep7]
  have h8 : compressBoot0ChunksN 512 6 initState512N = cSt8 := by
    rw [show (512 : Nat) = 448 + 64 by rfl, compressBoot0ChunksN_add,
        show 6 + 448 = 454 by rfl, h7, cStep8]
  have h9 : compressBoot0ChunksN 576 6 initState512N = cSt9 := by
    rw [show (576 : Nat) = 512 + 64 by rfl, compressBoot0ChunksN_add,
        show 6 + 512 = 518 by rfl, h8, cStep9]
  have h10 : compressBoot0ChunksN 640 6 initState512N = cSt10 := by
    rw [show (640 : Nat) = 576 + 64 by rfl, compressBoot0ChunksN_add,
        show 6 + 576 = 582 by rfl, h9, cStep10]
  have h11 : compressBoot0ChunksN 704 6 initState512N = cSt11 := by
    rw [show (704 : Nat) = 640 + 64 by rfl, compressBoot0ChunksN_add,
        show 6 + 640 = 646 by rfl, h10, cStep11]
  have h12 : compressBoot0ChunksN 722 6 initState512N = cSt12 := by
    rw [show (722 : Nat) = 704 + 18 by rfl, compressBoot0ChunksN_add,
        show 6 + 704 = 710 by rfl, h11, cStep12]
  exact h12

private theorem code_blk722_eq :
    codeBlk722.toSpec = Block512.ofBytesBE (sha512Pad bao1xBoot0CodeOnlyBytes) 92416 := by
  have hLen : bao1xBoot0CodeOnlyBytes.length = 92528 := bao1xBoot0CodeOnlyBytes_length
  have hGet : ∀ r < 128, (sha512Pad bao1xBoot0CodeOnlyBytes).getD (92416 + r) 0 =
      if r < 112 then boot0ByteAt (0x300 + (92416 + r))
      else ([0x80] ++ List.replicate 127 0 ++ u128ToBytesBE (8 * 92528)).getD (r - 112) 0 := by
    intro r hr; by_cases hlt : r < 112
    · simp only [hlt, ↓reduceIte]
      rw [sha512Pad_getD_left bao1xBoot0CodeOnlyBytes (92416 + r) (by rw [hLen]; omega)]
      exact bao1xBoot0CodeOnlyBytes_getD (92416 + r) (by omega)
    · simp only [hlt, ↓reduceIte]
      rw [sha512Pad_getD_right bao1xBoot0CodeOnlyBytes 92528 (92416 + r) hLen (by omega),
          show 92416 + r - 92528 = r - 112 by omega]
      rfl
  have hW : ∀ j < 16, readU64BE (sha512Pad bao1xBoot0CodeOnlyBytes) (92416 + 8 * j) =
      let f := fun r => if r < 112 then boot0ByteAt (0x300 + (92416 + r))
        else ([0x80] ++ List.replicate 127 0 ++ u128ToBytesBE (8 * 92528)).getD (r - 112) 0
      bytesToU64BE (f (8 * j)) (f (8 * j + 1)) (f (8 * j + 2)) (f (8 * j + 3))
        (f (8 * j + 4)) (f (8 * j + 5)) (f (8 * j + 6)) (f (8 * j + 7)) := by
    intro j hj; unfold readU64BE
    rw [hGet (8 * j) (by omega),
        Nat.add_assoc, hGet (8 * j + 1) (by omega),
        Nat.add_assoc, hGet (8 * j + 2) (by omega),
        Nat.add_assoc, hGet (8 * j + 3) (by omega),
        Nat.add_assoc, hGet (8 * j + 4) (by omega),
        Nat.add_assoc, hGet (8 * j + 5) (by omega),
        Nat.add_assoc, hGet (8 * j + 6) (by omega),
        Nat.add_assoc, hGet (8 * j + 7) (by omega)]
  dsimp only [Block512.ofBytesBE, Blk512N.toSpec, codeBlk722]
  have hw0 := hW 0 (by decide); have hw1 := hW 1 (by decide)
  have hw2 := hW 2 (by decide); have hw3 := hW 3 (by decide)
  have hw4 := hW 4 (by decide); have hw5 := hW 5 (by decide)
  have hw6 := hW 6 (by decide); have hw7 := hW 7 (by decide)
  have hw8 := hW 8 (by decide); have hw9 := hW 9 (by decide)
  have hw10 := hW 10 (by decide); have hw11 := hW 11 (by decide)
  have hw12 := hW 12 (by decide); have hw13 := hW 13 (by decide)
  have hw14 := hW 14 (by decide); have hw15 := hW 15 (by decide)
  simp only [Nat.mul_zero, Nat.add_zero] at hw0
  rw [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7, hw8, hw9, hw10, hw11, hw12, hw13, hw14, hw15]
  congr 1 <;> decide +kernel

private theorem code_blk723_eq :
    codeBlk723.toSpec = Block512.ofBytesBE (sha512Pad bao1xBoot0CodeOnlyBytes) 92544 := by
  have hGet : ∀ r < 128, (sha512Pad bao1xBoot0CodeOnlyBytes).getD (92544 + r) 0 =
      ([0x80] ++ List.replicate 127 0 ++ u128ToBytesBE (8 * 92528)).getD (16 + r) 0 := by
    intro r _
    rw [sha512Pad_getD_right bao1xBoot0CodeOnlyBytes 92528 (92544 + r)
          bao1xBoot0CodeOnlyBytes_length (by omega),
        show 92544 + r - 92528 = 16 + r by omega]
    rfl
  have hW : ∀ j < 16, readU64BE (sha512Pad bao1xBoot0CodeOnlyBytes) (92544 + 8 * j) =
      readU64BE ([0x80] ++ List.replicate 127 0 ++ u128ToBytesBE (8 * 92528))
        (16 + 8 * j) := by
    intro j hj; unfold readU64BE
    rw [hGet (8 * j) (by omega),
        Nat.add_assoc, hGet (8 * j + 1) (by omega),
        Nat.add_assoc, hGet (8 * j + 2) (by omega),
        Nat.add_assoc, hGet (8 * j + 3) (by omega),
        Nat.add_assoc, hGet (8 * j + 4) (by omega),
        Nat.add_assoc, hGet (8 * j + 5) (by omega),
        Nat.add_assoc, hGet (8 * j + 6) (by omega),
        Nat.add_assoc, hGet (8 * j + 7) (by omega)]
    simp only [Nat.add_assoc]
  dsimp only [Block512.ofBytesBE, Blk512N.toSpec, codeBlk723]
  have hw0 := hW 0 (by decide); have hw1 := hW 1 (by decide)
  have hw2 := hW 2 (by decide); have hw3 := hW 3 (by decide)
  have hw4 := hW 4 (by decide); have hw5 := hW 5 (by decide)
  have hw6 := hW 6 (by decide); have hw7 := hW 7 (by decide)
  have hw8 := hW 8 (by decide); have hw9 := hW 9 (by decide)
  have hw10 := hW 10 (by decide); have hw11 := hW 11 (by decide)
  have hw12 := hW 12 (by decide); have hw13 := hW 13 (by decide)
  have hw14 := hW 14 (by decide); have hw15 := hW 15 (by decide)
  simp only [Nat.mul_zero, Nat.add_zero] at hw0
  rw [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7, hw8, hw9, hw10, hw11, hw12, hw13, hw14, hw15]
  congr 1 <;> decide +kernel

private theorem code_final_toBytesBE :
    cStFinal.toSpec.toBytesBE = hexToBytes64 boot0V0100CodeOnlySha512Hex := by decide +kernel

/-- **Kernel-Checked `v0.10.0` `boot0 code only` SHA-512 Certificate (`<= std3`):**
Proves that `bao1xBoot0Bytes[0x300..93296]` (`92,528` B) has the exact official `v0.10.0`
(`5397e1b48`) `baobit` SHA-512 digest `563802e7...4c2b4dee2`. -/
theorem bao1xBoot0_v0100_codeOnly_sha512_exact :
    sha512 bao1xBoot0CodeOnlyBytes = hexToBytes64 boot0V0100CodeOnlySha512Hex := by
  have hLen : bao1xBoot0CodeOnlyBytes.length = 92528 := bao1xBoot0CodeOnlyBytes_length
  have hPadLen : (sha512Pad bao1xBoot0CodeOnlyBytes).length / 128 = 724 := by
    rw [sha512Pad_length bao1xBoot0CodeOnlyBytes 92528 hLen]; decide
  refine sha512_of_blocks bao1xBoot0CodeOnlyBytes 724 hPadLen cStFinal.toSpec ?_
    (hexToBytes64 boot0V0100CodeOnlySha512Hex) code_final_toBytesBE
  have hSplit1 : (724 : Nat) = 722 + 2 := rfl
  rw [hSplit1, sha512CompressBlocks_add]
  have hPfx : ∀ i < 92416, (sha512Pad bao1xBoot0CodeOnlyBytes).getD i 0 =
      boot0ByteAt (128 * 6 + i) := by
    intro i hi
    rw [sha512Pad_getD_left bao1xBoot0CodeOnlyBytes i (by rw [hLen]; omega)]
    exact bao1xBoot0CodeOnlyBytes_getD i (by omega)
  have h722 := compressBoot0ChunksN_eq_spec (sha512Pad bao1xBoot0CodeOnlyBytes) 722 6 0
    initState512N (by decide) initState512N_valid
    (fun i hi => by simp only [Nat.zero_add]; exact hPfx i (by omega))
  rw [code_rom_722, initState512N_toSpec] at h722
  rw [← h722]
  have hcV : cSt12.Valid := by
    rw [← code_rom_722]
    exact compressBoot0ChunksN_valid 722 6 initState512N initState512N_valid
  have hOff : 0 + 128 * 722 = 92416 := rfl
  rw [hOff]; dsimp only [sha512CompressBlocks]
  have hB722V : codeBlk722.Valid := by unfold Blk512N.Valid codeBlk722 M64N; decide
  have hB723V : codeBlk723.Valid := by unfold Blk512N.Valid codeBlk723 M64N; decide
  rw [← code_blk722_eq, ← sha512CompressN_eq cSt12 codeBlk722 hcV hB722V, cStep722]
  have h723V : cSt723.Valid := by
    rw [← cStep722]; exact sha512CompressN_valid cSt12 codeBlk722
  have hOff2 : 92416 + 128 = 92544 := rfl
  rw [hOff2, ← code_blk723_eq, ← sha512CompressN_eq cSt723 codeBlk723 h723V hB723V, cStep723]

end

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_v0100_codeOnly_sha512_exact'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms bao1xBoot0_v0100_codeOnly_sha512_exact

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
