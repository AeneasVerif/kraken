/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Sha512Kit

/-!
# Kernel-Checked FIPS 180-4 SHA-512 Certificate for `v0.10.0` `boot0 partition` (`<= std3`)
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Sha512PartCert`)

Proves directly in Lean's kernel (`<= std3`, zero `native_decide`, zero custom axioms) that
the 128 KiB (`0x20000` B) zero-padded `bao1xBoot0Bytes` partition has the exact official
`v0.10.0` (`5397e1b48`) `baobit` (`441559d7e1984623ec0a52f60f90240c740b6c41`) SHA-512 digest:
`a0680a73106600c4ece34f9393fc5c8eed4885e844b1b78b58fb3a8a299a885c`
`d794c667a5e787083bce46bf7aff8d3f4affa6a93a38ba7b507bb0d47c70fa01`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0

open LeanQbe.T.Examples.Crypto.Sha512.Spec

public section

private noncomputable def pSt0 : St512N := initState512N
private noncomputable def pSt1 : St512N :=
  ⟨0xa67b3a163f935cee, 0x931ffaf55196412e, 0x4bfbca441f232cd4, 0x0138cf2eb4772543,
   0xf34d3a06423934df, 0xb527cd59abf70bb7, 0xd071cc8e2311d42f, 0x6f90b2201d80d022⟩
private theorem pStep1 : compressBoot0ChunksN 64 0 pSt0 = pSt1 :=
  St512N.eq_of_beq (by decide +kernel)
private noncomputable def pSt2 : St512N :=
  ⟨0xbcf4a19b96b68f41, 0x4a2969a2469f7971, 0x7b0c1f975975c93b, 0x8c16f3d5d7b8a4bc,
   0x9e7cd5ac70c9377c, 0x3e4d11efc995e456, 0xf427f505cfba8da0, 0x36866d3125de2ceb⟩
private theorem pStep2 : compressBoot0ChunksN 64 64 pSt1 = pSt2 :=
  St512N.eq_of_beq (by decide +kernel)
private noncomputable def pSt3 : St512N :=
  ⟨0xbe9e1aedf4ad91be, 0x2d35e955018e4499, 0x6b6d02c6e4c485d7, 0xd405cafce6b6500d,
   0xd07d934a6b8157cb, 0x5e61bdd11cab8b0f, 0x428669993c0d3c21, 0x0a34984ca8cf30d8⟩
private theorem pStep3 : compressBoot0ChunksN 64 128 pSt2 = pSt3 :=
  St512N.eq_of_beq (by decide +kernel)
private noncomputable def pSt4 : St512N :=
  ⟨0x21bcc9cb86bd1afa, 0x31d405a39fed7f7b, 0x9784f78a358b41db, 0x0b7ef1a0b35dced7,
   0x5df87fd7cc57197c, 0xdd5540afbff4f6c3, 0x825526fd46201787, 0x002cda254b65d302⟩
private theorem pStep4 : compressBoot0ChunksN 64 192 pSt3 = pSt4 :=
  St512N.eq_of_beq (by decide +kernel)
private noncomputable def pSt5 : St512N :=
  ⟨0xad66f36894652b0c, 0xc02b336beb2de60e, 0x1b4a12fa677ae791, 0xaa21e79c0be0dcc3,
   0x1ad6ec22878444a0, 0xd6cad7d6c2ff488d, 0x0e0796cbea67a58f, 0x316def311d576f20⟩
private theorem pStep5 : compressBoot0ChunksN 64 256 pSt4 = pSt5 :=
  St512N.eq_of_beq (by decide +kernel)
private noncomputable def pSt6 : St512N :=
  ⟨0xe8cb3315f92ab7d5, 0x012d4fdc5f2f7892, 0xe2237c06e52638d3, 0x5a7b694be0e0b7d9,
   0x7e13d07bb453c568, 0x5faf61a864d231a9, 0xa9abf9c5cf09e61a, 0x3696c2f985ef93ee⟩
private theorem pStep6 : compressBoot0ChunksN 64 320 pSt5 = pSt6 :=
  St512N.eq_of_beq (by decide +kernel)
private noncomputable def pSt7 : St512N :=
  ⟨0x5f7b3f55f78a0594, 0x8cdfa351a5a27bf0, 0x9c49ddbf1b3196a4, 0xa6eb585021f9356e,
   0xa45640b51777b1fd, 0x4928be5f4b704eea, 0x5b0ae414398f80fd, 0x070ee06f6f0acbf5⟩
private theorem pStep7 : compressBoot0ChunksN 64 384 pSt6 = pSt7 :=
  St512N.eq_of_beq (by decide +kernel)
private noncomputable def pSt8 : St512N :=
  ⟨0xa07571f7fef9f628, 0xeac7bc53926775ed, 0x8a469ed61541cc56, 0xb2b9451769e23445,
   0xcc88569cd006bd1c, 0x1df3d9a299cda7d4, 0x4c640f1e02e93908, 0x300f722b8a7797a3⟩
private theorem pStep8 : compressBoot0ChunksN 64 448 pSt7 = pSt8 :=
  St512N.eq_of_beq (by decide +kernel)
private noncomputable def pSt9 : St512N :=
  ⟨0x588116910bcb31ea, 0x848de09b98741e3c, 0x0d84dcf98956de4e, 0x6553710753895f7d,
   0xdb33321e47e1a64b, 0x86da7131695539e3, 0x3762b4314f5c13a0, 0x1289dd99fe0ea532⟩
private theorem pStep9 : compressBoot0ChunksN 64 512 pSt8 = pSt9 :=
  St512N.eq_of_beq (by decide +kernel)
private noncomputable def pSt10 : St512N :=
  ⟨0x66b1e9d28a282d43, 0xd241515afcb59711, 0x285c56a05ff4ac36, 0x7385b1bd5c74e8d2,
   0xec1aef7c5e65242e, 0x8b0717c18e2f2e0e, 0xe97d8417ea7a9395, 0xeb7220d470a3d217⟩
private theorem pStep10 : compressBoot0ChunksN 64 576 pSt9 = pSt10 :=
  St512N.eq_of_beq (by decide +kernel)
private noncomputable def pSt11 : St512N :=
  ⟨0x3ed90cb5d1b99278, 0x96d9913e8cab34d6, 0x14d38fa66a1b9b69, 0xbaab479dea20a16a,
   0xab0ae3a53fe5c6ba, 0x685d276d64ace166, 0x0aa6b8491b776ff5, 0x9d3edc54deb2a83e⟩
private theorem pStep11 : compressBoot0ChunksN 64 640 pSt10 = pSt11 :=
  St512N.eq_of_beq (by decide +kernel)
private noncomputable def pSt12 : St512N :=
  ⟨0x0018ded466ea6dd4, 0x7876fbc324f04233, 0x8b4dae110f3ca8c2, 0xd7772ab05b9d0e8c,
   0x506e485fe0a06e4b, 0xc3b3ba78a6b57e85, 0xdc3ef8ab3c030a1f, 0xa4f7164908ff7d33⟩
private theorem pStep12 : compressBoot0ChunksN 25 704 pSt11 = pSt12 :=
  St512N.eq_of_beq (by decide +kernel)
private noncomputable def pSt13 : St512N :=
  ⟨0xaf6bcf9a862414c7, 0x3d1a3947a45429c5, 0x53136365f7addf19, 0x765847cf7e822233,
   0x0fcd491bc58d3564, 0xc43c3c25f1baa366, 0x9c617b0ba7c3e81d, 0x00a91432bfc8ec23⟩
private theorem pZStep1 : compressZeroBlocksN 64 pSt12 = pSt13 :=
  St512N.eq_of_beq (by decide +kernel)
private noncomputable def pSt14 : St512N :=
  ⟨0x9e36b75c886fb8ba, 0x27bebe97fd7bb8b3, 0xb2cfe43a986b413f, 0x763dd5db51c05fc3,
   0x564eb1e67d198d80, 0x685c96fb9b9354ac, 0xb4b4413ba21a4821, 0xf55132a767558f69⟩
private theorem pZStep2 : compressZeroBlocksN 64 pSt13 = pSt14 :=
  St512N.eq_of_beq (by decide +kernel)
private noncomputable def pSt15 : St512N :=
  ⟨0x89236ab3cf7c7d00, 0x000b25a29ae96e43, 0xbabf88b3b9ef191a, 0xf4b41fb680bb48bd,
   0x685cbf2f12f56907, 0x1ef5675925f63c5a, 0x8218c1c354c88c99, 0x4cc387b08d4c3bad⟩
private theorem pZStep3 : compressZeroBlocksN 64 pSt14 = pSt15 :=
  St512N.eq_of_beq (by decide +kernel)
private noncomputable def pSt16 : St512N :=
  ⟨0x7e095533063b6d08, 0x58442f7d1daa8148, 0x606596d31e4c906b, 0xc7d8ce4ced9ae71f,
   0x280904c47706bd07, 0x4b79f23f5b30bc7e, 0x7c5ef901e4d850fd, 0x71ea8c01c49d213a⟩
private theorem pZStep4 : compressZeroBlocksN 64 pSt15 = pSt16 :=
  St512N.eq_of_beq (by decide +kernel)
private noncomputable def pSt17 : St512N :=
  ⟨0x81b75f263d079776, 0xefc8cbeb009d8bd1, 0xeb7ef1ef17e44609, 0xae779f0bba6e71f9,
   0x94b7051a0f338188, 0xf9183d49e3f439d6, 0x1a3caba6b84359f1, 0x78d4d3f4d0429ba0⟩
private theorem pZStep5 : compressZeroBlocksN 39 pSt16 = pSt17 :=
  St512N.eq_of_beq (by decide +kernel)
private noncomputable def partPadBlk : Blk512N :=
  ⟨0x8000000000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x0000000000100000⟩
private noncomputable def pStFinal : St512N :=
  ⟨0xa0680a73106600c4, 0xece34f9393fc5c8e, 0xed4885e844b1b78b, 0x58fb3a8a299a885c,
   0xd794c667a5e78708, 0x3bce46bf7aff8d3f, 0x4affa6a93a38ba7b, 0x507bb0d47c70fa01⟩
private theorem pStepFinal : sha512CompressN pSt17 partPadBlk = pStFinal :=
  St512N.eq_of_beq (by decide +kernel)

private theorem part_rom_729 : compressBoot0ChunksN 729 0 initState512N = pSt12 := by
  have h0 : compressBoot0ChunksN 0 0 initState512N = pSt0 := rfl
  have h1 : compressBoot0ChunksN 64 0 initState512N = pSt1 := by
    rw [show (64 : Nat) = 0 + 64 by rfl, compressBoot0ChunksN_add,
        Nat.zero_add, h0, pStep1]
  have h2 : compressBoot0ChunksN 128 0 initState512N = pSt2 := by
    rw [show (128 : Nat) = 64 + 64 by rfl, compressBoot0ChunksN_add,
        Nat.zero_add, h1, pStep2]
  have h3 : compressBoot0ChunksN 192 0 initState512N = pSt3 := by
    rw [show (192 : Nat) = 128 + 64 by rfl, compressBoot0ChunksN_add,
        Nat.zero_add, h2, pStep3]
  have h4 : compressBoot0ChunksN 256 0 initState512N = pSt4 := by
    rw [show (256 : Nat) = 192 + 64 by rfl, compressBoot0ChunksN_add,
        Nat.zero_add, h3, pStep4]
  have h5 : compressBoot0ChunksN 320 0 initState512N = pSt5 := by
    rw [show (320 : Nat) = 256 + 64 by rfl, compressBoot0ChunksN_add,
        Nat.zero_add, h4, pStep5]
  have h6 : compressBoot0ChunksN 384 0 initState512N = pSt6 := by
    rw [show (384 : Nat) = 320 + 64 by rfl, compressBoot0ChunksN_add,
        Nat.zero_add, h5, pStep6]
  have h7 : compressBoot0ChunksN 448 0 initState512N = pSt7 := by
    rw [show (448 : Nat) = 384 + 64 by rfl, compressBoot0ChunksN_add,
        Nat.zero_add, h6, pStep7]
  have h8 : compressBoot0ChunksN 512 0 initState512N = pSt8 := by
    rw [show (512 : Nat) = 448 + 64 by rfl, compressBoot0ChunksN_add,
        Nat.zero_add, h7, pStep8]
  have h9 : compressBoot0ChunksN 576 0 initState512N = pSt9 := by
    rw [show (576 : Nat) = 512 + 64 by rfl, compressBoot0ChunksN_add,
        Nat.zero_add, h8, pStep9]
  have h10 : compressBoot0ChunksN 640 0 initState512N = pSt10 := by
    rw [show (640 : Nat) = 576 + 64 by rfl, compressBoot0ChunksN_add,
        Nat.zero_add, h9, pStep10]
  have h11 : compressBoot0ChunksN 704 0 initState512N = pSt11 := by
    rw [show (704 : Nat) = 640 + 64 by rfl, compressBoot0ChunksN_add,
        Nat.zero_add, h10, pStep11]
  have h12 : compressBoot0ChunksN 729 0 initState512N = pSt12 := by
    rw [show (729 : Nat) = 704 + 25 by rfl, compressBoot0ChunksN_add,
        Nat.zero_add, h11, pStep12]
  exact h12

private theorem part_zero_295 : compressZeroBlocksN 295 pSt12 = pSt17 := by
  have h0 : compressZeroBlocksN 0 pSt12 = pSt12 := rfl
  have h1 : compressZeroBlocksN 64 pSt12 = pSt13 := by
    rw [show (64 : Nat) = 0 + 64 by rfl, compressZeroBlocksN_add,
        h0, pZStep1]
  have h2 : compressZeroBlocksN 128 pSt12 = pSt14 := by
    rw [show (128 : Nat) = 64 + 64 by rfl, compressZeroBlocksN_add,
        h1, pZStep2]
  have h3 : compressZeroBlocksN 192 pSt12 = pSt15 := by
    rw [show (192 : Nat) = 128 + 64 by rfl, compressZeroBlocksN_add,
        h2, pZStep3]
  have h4 : compressZeroBlocksN 256 pSt12 = pSt16 := by
    rw [show (256 : Nat) = 192 + 64 by rfl, compressZeroBlocksN_add,
        h3, pZStep4]
  have h5 : compressZeroBlocksN 295 pSt12 = pSt17 := by
    rw [show (295 : Nat) = 256 + 39 by rfl, compressZeroBlocksN_add,
        h4, pZStep5]
  exact h5

private theorem part_padBlk_eq :
    partPadBlk.toSpec = Block512.ofBytesBE (sha512Pad bao1xBoot0PartitionBytes) 131072 := by
  have hGet : ∀ r < 128, (sha512Pad bao1xBoot0PartitionBytes).getD (131072 + r) 0 =
      ([0x80] ++ List.replicate 111 0 ++ u128ToBytesBE (8 * 131072)).getD r 0 := by
    intro r _
    rw [sha512Pad_getD_right bao1xBoot0PartitionBytes 131072 (131072 + r)
          bao1xBoot0PartitionBytes_length (by omega), Nat.add_sub_cancel_left]
    rfl
  have hW : ∀ j < 16, readU64BE (sha512Pad bao1xBoot0PartitionBytes) (131072 + 8 * j) =
      readU64BE ([0x80] ++ List.replicate 111 0 ++ u128ToBytesBE (8 * 131072)) (8 * j) := by
    intro j hj; unfold readU64BE
    rw [hGet (8 * j) (by omega),
        Nat.add_assoc, hGet (8 * j + 1) (by omega),
        Nat.add_assoc, hGet (8 * j + 2) (by omega),
        Nat.add_assoc, hGet (8 * j + 3) (by omega),
        Nat.add_assoc, hGet (8 * j + 4) (by omega),
        Nat.add_assoc, hGet (8 * j + 5) (by omega),
        Nat.add_assoc, hGet (8 * j + 6) (by omega),
        Nat.add_assoc, hGet (8 * j + 7) (by omega)]
  dsimp only [Block512.ofBytesBE, Blk512N.toSpec, partPadBlk]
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

private theorem part_final_toBytesBE :
    pStFinal.toSpec.toBytesBE = hexToBytes64 boot0V0100PartitionSha512Hex := by decide +kernel

/-- **Kernel-Checked `v0.10.0` `boot0 partition` SHA-512 Certificate (`<= std3`):**
Proves that the 128 KiB (`0x20000`) zero-padded `bao1xBoot0Bytes` partition has the exact
official `v0.10.0` (`5397e1b48`) `baobit` SHA-512 digest `a0680a73...47c70fa01`. -/
theorem bao1xBoot0_v0100_partition_sha512_exact :
    sha512 bao1xBoot0PartitionBytes = hexToBytes64 boot0V0100PartitionSha512Hex := by
  have hLen : bao1xBoot0PartitionBytes.length = 131072 := bao1xBoot0PartitionBytes_length
  have hPadLen : (sha512Pad bao1xBoot0PartitionBytes).length / 128 = 1025 := by
    rw [sha512Pad_length bao1xBoot0PartitionBytes 131072 hLen]; decide
  refine sha512_of_blocks bao1xBoot0PartitionBytes 1025 hPadLen pStFinal.toSpec ?_
    (hexToBytes64 boot0V0100PartitionSha512Hex) part_final_toBytesBE
  have hSplit1 : (1025 : Nat) = 729 + 296 := rfl
  have hSplit2 : (296 : Nat) = 295 + 1 := rfl
  rw [hSplit1, sha512CompressBlocks_add, hSplit2, sha512CompressBlocks_add]
  have hPfx : ∀ i < 131072, (sha512Pad bao1xBoot0PartitionBytes).getD i 0 =
      boot0ByteAt i := by
    intro i hi
    rw [sha512Pad_getD_left bao1xBoot0PartitionBytes i (by rw [hLen]; exact hi)]
    exact bao1xBoot0PartitionBytes_getD i hi
  have h729 := compressBoot0ChunksN_eq_spec (sha512Pad bao1xBoot0PartitionBytes) 729 0 0
    initState512N (by decide) initState512N_valid
    (fun i hi => by simp only [Nat.zero_add, Nat.mul_zero]; exact hPfx i (by omega))
  rw [part_rom_729, initState512N_toSpec] at h729
  rw [← h729]
  have hpRomV : pSt12.Valid := by
    rw [← part_rom_729]
    exact compressBoot0ChunksN_valid 729 0 initState512N initState512N_valid
  have h295 := compressZeroBlocksN_eq_spec (sha512Pad bao1xBoot0PartitionBytes) 295
    (0 + 128 * 729) pSt12 hpRomV (fun i hi => by
      rw [hPfx _ (by omega)]; unfold boot0ByteAt bao1xBoot0Size
      simp [show ¬(0 + 128 * 729 + i < 93296) by omega])
  rw [part_zero_295] at h295
  rw [← h295]
  have hpZV : pSt17.Valid := by
    rw [← part_zero_295]; exact compressZeroBlocksN_valid 295 pSt12 hpRomV
  have hOff : 0 + 128 * 729 + 128 * 295 = 131072 := rfl
  rw [hOff]; dsimp only [sha512CompressBlocks]
  have hPadV : partPadBlk.Valid := by unfold Blk512N.Valid partPadBlk M64N; decide
  rw [← part_padBlk_eq, ← sha512CompressN_eq pSt17 partPadBlk hpZV hPadV, pStepFinal]

end

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_v0100_partition_sha512_exact'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms bao1xBoot0_v0100_partition_sha512_exact

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
