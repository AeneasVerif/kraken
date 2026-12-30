/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.StaticCertsCore
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p.ImageData2k1p

/-!
# BaoWeb ML-KEM-768 2K+1P Keccak Firmware Images (`Pqc.BaoWeb2k1p.ImageData`)

Canonical linked binary data for the two live BaoWeb 2K+1P ML-KEM-768 Keccak cores:
- **`baoweb_2k1p_768_c0`** (Core 0 / `K0` / `FIFO0/x16`, `2,776 + 212 = 2,988 B`,
  peak stack `976 B`,
  SHA-256 `23bcabc55590aff536d2eeda66e5b4d477440a832319937c0492938293790433`)
- **`baoweb_2k1p_768_c1`** (Core 1 / `K1` / `FIFO1/x17`, `2,636 + 212 = 2,848 B`,
  peak stack `976 B`,
  SHA-256 `10a2516da08632bd06d9f005d4c88fcda52550609cb7bf833f17eda67de1250f`)

Factored along their byte-for-byte identical shared code/rodata sections (`sharedAuxWords`,
`sharedHaltWords`, `sharedCoreWords`, `sharedRodataWords`) so both binaries share one verified
relocatable Keccak/SampleNTT/halt-scrub core. Zero Kraken types appear in this module.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p

open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc

@[expose] public section

def c0HeadWords : List (BitVec 32) :=
  ([
    0x4715824900f516133ac5f8630075759346198542cc02ce02c301011300001137,
    0x00300793a039472500f5946347854745c83684b200b1242338e5866301155693,
    0x288000ef19c000ef0200059300f596634791c02a857ec23a0150071300f59463,
    0x3cc103933ac1031302010213380000ef0407846300d4d79304f59863478945a2,
    0xf0078793000027b70ff4f513fe7318e30321021142c000ef0043258300032503,
    0x9392038a0201021343922e35a869c3be0057c7b3800002b7479e29018d5d4581,
    0x45814501bfe92131fe7216e3021126d585c28542ff84849300f4cc6300800793,
    0x0067933301f0079301b1c46300200d9301b188634d9147990081218300349313,
    0x000484630100006f0065c5b30008059300f484630008051300f4cc6300400793,
    0x478d45a206f3a0230057c7b3800002b70603a78338c000ef0065453300080513,
    0x4392433222f9c61a02048663010124831cc1031304f58263004007930cf58463,
    0xbfd922c19392038a40f484b3001397930007839300f3c4630017d79300148793,
    0x2c8922a11a4000ef010203931ec1031319c000efa2dd22611ef59663478545a2,
    0xfe7318e303210211300000ef004325830003250320c103931cc1031302010213,
    0x1cc10313150000ef06f222230057c7b3800002b70642278324fd458100600513,
    0x0511c11c0008079395aa03e8aabdc82a4541221500000013158000ef02020393
  ].map (unpackWords32 8)).flatten ++
  unpackWords32 2 0x00008067feb51ce3

def c1HeadWords : List (BitVec 32) :=
  ([
    0x30c58e630040061332c5f2630075759346198546cc02ce02c301011300001137,
    0x00f5946347854745c83684b200b124232ee58c63011556934715824900f51613,
    0x478945a2200000efc02a857e00e122230150071300f5946300300793a0394725,
    0x3cc103933ac1031302010213000000132f8000ef0407866300d4d79304f59a63,
    0xf0078793000027b70ff4f513fe7318e3032102113a0000ef0043258300032503,
    0x9392038a0201021343922c45a069c3be0057c7b3800002b7479e26518d5d4581,
    0x45814501bfe92641fe7216e302112ea185c68546ff84849300f4cc6300800793,
    0x00f4cc63004007930067933301f0079301b1c4634d8947990081218300349313,
    0x0065453300088513000484630100006f0065c5b30008859300f4846300088513,
    0x1cc1031304f58263478d45a206f3a0230057c7b3800002b70603a783308000ef,
    0x0007839300f3c4630017d79300148793439243322a89c61a0204866301012483
  ].map (unpackWords32 8)).flatten ++
  unpackWords32 7 0xa2ad223116f59863478545a2bfd922919392038a40f484b300139793

def sharedAuxWords : List (BitVec 32) :=
  ([
    0x118000ef00c203930f010313110000ef00a128230800051310000493c62a03e8,
    0x00c505130085238300452303000522831dfd6d85d017071367054632022c1988,
    0x00f377930182d6930000001307800d6f01b6f6b300c2d69308400d6f01b2f6b3,
    0x01b6f6b3010356930000001305800d6f01b6f6b30043569306400d6f8edd07a2,
    0x01b6f6b30083d6930000001303800d6f8edd07920ff3f79301c3569304800d6f,
    0x0791189c00c12623f6b51ee30a048c6301c00d6f0046d6930103d69302800d6f,
    0x11ac1008000d006714fd060900d6102300e6f66300048863f4dff06ff4f21ae3,
    0xd2aadb2ac8aad32ac0aac72ad42ac52ad22a557dfeb51ce30045051300052023,
    0x00008067fec59ce305910511c19c411c02058613176c13e88082cbaad8aac5aa,
    0x0642258300022503284dcc06808240e210618193001211b7020102132a6dcc06,
    0x0321021100b3222300a3202322098dbd00f5453340f007b30011d1930011f793
  ].map (unpackWords32 8)).flatten ++
  unpackWords32 2 0x808240e2fc721ce3

def c0FlushCycWords : List (BitVec 32) :=
  unpackWords32 8 0x00b7063303f8058ac80584e345c2ce2e95aa45f2cc2a8109050a8d0d4582857e ++
  unpackWords32 8 0xb9b9877a00070d93010007370000001300000013fec71ce30711883e00072783 ++
  unpackWords32 5 0xbfe9ce02de798836882e882a86fe45f201812503

def c1FlushCycWords : List (BitVec 32) :=
  unpackWords32 8 0x00b7063303f8058ad0058ae345c2ce2e95aa45f2cc2a8109050a8d0d4582857e ++
  unpackWords32 8 0xb1ed877a00070d93040007370000001300000013fec71ce3071188be00072783 ++
  unpackWords32 5 0xbfe9ce02de7988b688ae88aa86fe45f201812503

def sharedHaltWords : List (BitVec 32) :=
  unpackWords32 8 0x46014581450144814401438143014281feb51ce3004505130005202307ec1768 ++
  unpackWords32 2 0x4d01478147014681

def sharedCoreWords : List (BitVec 32) :=
  ([
    0x01059293814183c101051793808247c0479843d40007a6037ac7879300000797,
    0x004557938d3d07a28d3d8fe100a7c7b3008557938d0285168dc905c281c192be,
    0x001557938d3d078a8d3d8ff500a7c7b3002557938d3d07928d3d8ff900a7c7b3,
    0x00050593fb5ffd6f852e82aafbdffd6ffa9ffd6f8d028d3d07868d3d8ff18fa9,
    0x8d3d8ff500a7c7b3002557938d3d07868d3d8ff100a7c7b30015579380828516,
    0x07a28d3d8fe18fa9008557938d3d07928d3d8ff900a7c7b3004557938d3d078a,
    0x00a7c7b300022783f41ffd6f851685aafb9ffd6f852e82aafc1ffd6f8d028d3d,
    0x1a8122231a112023020101130000806706f2222300b7c7b30642278300f22023,
    0x47c68d3d57f28d3d57a28d3d47d24502c7ba09805e470713000007171a912423,
    0x47968e3d57c28e3d47f246228dbd47d68dbd47868dbd57b28dbd47e245928d3d,
    0x57e28f3d579247428ebd47f68ebd47a68ebd57d28ebd578246b28e3d47e68e3d,
    0x57f652a68cbd57da8cbd578a8cbd47ba8cbd57e654968f3d57868f3d47b68f3d,
    0x00f34333425a478a00f2c2b3533657ea0042c2b300f2c2b3521a47ca00f2c2b3,
    0x00f3c3b3523a47ea00f3c3b3479a53c60043433300f34333527a57aa00434333,
    0x00f1c1b3421e57ca0041c1b300f1c1b3427a47aa00f3c3b351d6478e0043c3b3,
    0x01f4d7930cf1242300a3c7b300e34db300d2cd3300c4c0b300b1c2330041c1b3,
    0x01f1d79393be038601f3d793933e030601f3579392be028601f2d79394be0486,
    0x570656ba465a45e245028cb500c1c1b300b3c3b300a3433300e2c2b391be0186,
    0x963e065a00a6579301a6463395be05da0097473300a5d7930065c5b300554533,
    0x00a767b3c41c8fb100e6f7b3973e071e0197579396be06ae0156d79301b6c6b3,
    0xfff64613c01c8fb94318473e00a7c7b300c5e7b3c81c8fb900b577b3c45c8fb5,
    0x953e053a01255793003545338da5577a569a463a55924532c05c8fad00d667b3,
    0x0096d7930016c6b3963e823901065613002617930046463395be05aa0165d793,
    0xcc1c8fad00d677b3c85c8fa900c5e7b3973e077e0017579301a7473396be06de,
    0x45f25526cc5c8fb100e6e7b3fff74713d05c8fb900b577b3d01c8fb500a767b3,
    0x95be058e01d5d7930075c5b3953e050601f55793001545338ea5474646b6466a,
    0x017757930057473396be069201c6d793963e06360037d7930106579301b64633,
    0xfff6c693dc1c8fb900b577b3d45c8fad00d677b3d41c8fa900c5e7b3973e0726,
    0x8d3d47ae477656aa563245d25556d85c00d7c7b300a767b3d81c8fb100e6f7b3,
    0x963e061601b657930066463395be05ca00e5d7930055c5b3953e053a01255793,
    0xdc5c8fa900c5f7b3973e0772004757930037473396be06a20186d79301a6c6b3,
    0x00a777b3c07c8fb100e6e7b3fff6c693c47c8fb900b567b3c03c8fad00d667b3,
    0x953e057e00155793007545338e3d47ae4756568a467a459a4522c43c00d7c7b3,
    0x00b6d7930046c6b3963e06120106161300c6579395be05f20045d79301b5c5b3,
    0xcc7c8fb500a767b3cc3c8fb100e6f7b3973e070601f757930067473396be06d6,
    0x06440413c87c8fad00d667b3c83c8fa900c5f7b3fff5c593d03c8fb900b577b3,
    0x0165d793953e053a0125579301b545338dbd47ae47664686562245aa07012503,
    0x0077473396be06da00a6d7930066c6b3963e060601f657930056463395be05aa,
    0x00a767b3cc1c8fad00d677b3c85c8fa900c5e7b3973e073a0107171300275793,
    0x5652458a4512cc5c00c7c7b300e6e7b3fff74713d05c8fb900b577b3d01c8fb5,
    0x00c617930036463395be058e01d5d79301a5c5b3006545338ebd47ae575a56ca,
    0x00c5e7b3973e0726017757930047473396be069201c6d793963e821101065613,
    0xd81c8fb100e6f7b3fff6c693dc1c8fb900b577b3d45c8fad00d677b3d41c8fa9,
    0x953e05360037d793010557938d25470e4696464a55e64542d85c8fb500a767b3,
    0x0196d7930076c6b3963e061601b657930016463395be05ca00e5d7930045c5b3,
    0xc03c8fad00d667b3dc5c8fa900c5f7b3973e07720047579301b7473396be069e,
    0x55825536c43c8fb500a777b3c07c8fb100e6e7b3fff6c693c47c8fb900b567b3,
    0x95be05ee0055d7930035c5b3953e057e0015579301a545338e25576a56f25662,
    0x0017473396be06920106969300c6d7930056c6b3963e060e0106161300d65793,
    0xd03c8fb900b577b3cc7c8fb500a767b3cc3c8fb100e6f7b3973e070601f75793,
    0x471e46a6564255f65516c87c00b7c7b300d667b3c83c8fa900c5f7b3fff5c593,
    0x963e065600b657930076463395be05da00a5d7930015c5b3004545338f3d47ae,
    0x00a767b3c41c8fb100e6f7b3973e071e0197579396be06aa0166d7930036c6b3,
    0x4308d4380721c01c8fa94348473e8fa900c5e7b3c81c8fb900b577b3c45c8fb5,
    0x1a4124031a012083a2055ee3813e840af9c40793c05c8fad00d667b3fff64613
  ].map (unpackWords32 8)).flatten ++
  unpackWords32 2 0x808211011a812483

def sharedRodataWords : List (BitVec 32) :=
  ([
    0x80008080000000008000008b0000000000000089000000000000000000000001,
    0x8000008200000001800080880000000100008000000000010000008b00000001,
    0x000080030000000000008082000000010000000a000000000000000b00000000,
    0x80000081000000018000008a000000018000000b000000010000808b00000001,
    0x8000800300000000000000830000000080000008000000008000008100000000,
    0x8000808200000000000080000000000180000088000000008000808800000001
  ].map (unpackWords32 8)).flatten ++
  unpackWords32 5 0x0000ff0000f000f00c0c0c0c22222222ffffffff

/-! ## 1. Linked Word Streams & `BioCryptoImage` Records -/

def wordsToHalfwords (ws : List (BitVec 32)) : List (BitVec 16) :=
  (ws.map word32ToHalfwords).flatten

/-- Split a 4-byte-aligned (`0 mis32`) word list into `<= 16`-word chunks (`<= 32` halfwords)
in `N/16` recursion steps so kernel `decide` certificates stay far below default `maxRecDepth`. -/
def splitWords16 : List (BitVec 32) → List (List (BitVec 32))
  | a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 ::
    a8 :: a9 :: a10 :: a11 :: a12 :: a13 :: a14 :: a15 :: rest =>
    [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15] :: splitWords16 rest
  | [] => []
  | rest => [rest]

def wordsToExecChunks (ws : List (BitVec 32)) : List (List (BitVec 16)) :=
  (splitWords16 ws).map wordsToHalfwords

def c0TextWords : List (BitVec 32) :=
  c0HeadWords ++ sharedAuxWords ++ c0FlushCycWords ++ sharedHaltWords ++ [0#32] ++ sharedCoreWords

def c1TextWords : List (BitVec 32) :=
  c1HeadWords ++ sharedAuxWords ++ c1FlushCycWords ++ sharedHaltWords ++ [0#32] ++ sharedCoreWords

def c0ImageWords : List (BitVec 32) := c0TextWords ++ sharedRodataWords
def c1ImageWords : List (BitVec 32) := c1TextWords ++ sharedRodataWords

/-! ## 2. Strict `0 x28`/`x29` Event-Strobe & Full Static Security Certificates -/

/-- Raw 32-bit `x28`/`x29` (event set/clear strobe) isolation check. -/
noncomputable def keccakNoX28X29Word32Nat (v : Nat) : Bool :=
  let op := v % 128
  let rd := (v / 128) % 32
  let rs1 := (v / 32768) % 32
  let rs2 := (v / 1048576) % 32
  let hasRd :=
    op == 0x37 || op == 0x17 || op == 0x6F || op == 0x67 ||
    op == 0x03 || op == 0x13 || op == 0x33
  let hasRs1 :=
    op == 0x67 || op == 0x63 || op == 0x03 || op == 0x23 || op == 0x13 || op == 0x33
  let hasRs2 := op == 0x63 || op == 0x23 || op == 0x33
  let isBad := fun r => r == 28 || r == 29
  !((hasRd && isBad rd) || (hasRs1 && isBad rs1) || (hasRs2 && isBad rs2))

/-- Raw 16-bit RV32C `x28`/`x29` isolation check. -/
noncomputable def keccakNoX28X29Half16Ok (hw : BitVec 16) : Bool :=
  let v := hw.toNat
  let q := v % 4
  let f3 := (v / 8192) % 8
  let rd5 := (v / 128) % 32
  let rs25 := (v / 4) % 32
  let isBad := fun r => r == 28 || r == 29
  let badQ2 :=
    q == 2 &&
    ((f3 == 0 || f3 == 2) && isBad rd5 ||
      f3 == 4 && (isBad rd5 || isBad rs25) ||
      f3 == 6 && isBad rs25)
  let badQ1 := q == 1 && (f3 == 0 || f3 == 2 || f3 == 3) && isBad rd5
  !(badQ2 || badQ1)

/-- Pure halfword-stream `0 x28`/`x29` isolation validator. -/
noncomputable def checkKeccakNoX28X29RawHalfwords : List (BitVec 16) → Bool :=
  checkRawHalfwordsWith keccakNoX28X29Word32Nat keccakNoX28X29Half16Ok

/-- Region-level `0 x28`/`x29` isolation check for BaoWeb Keccak images. -/
noncomputable def checkPqcNoX28X29Image (img : BioCryptoImage) : Bool :=
  img.textRegions.all fun
    | .exec chunks => chunks.all checkKeccakNoX28X29RawHalfwords
    | .haltTrap _ => true
    | .inlinePool _ => false

theorem checkPqcNoX28X29Image_sound (img : BioCryptoImage)
    (h : checkPqcNoX28X29Image img = true) :
    checkKeccakNoX28X29RawHalfwords img.execHalfwords = true := by
  refine checkRawHalfwordsWith_flatten _ ?_
  have go : ∀ rs : List BioTextRegion,
      (rs.all fun
        | .exec chunks => chunks.all checkKeccakNoX28X29RawHalfwords
        | .haltTrap _ => true
        | .inlinePool _ => false) = true →
      (regionsExecChunks rs).all checkKeccakNoX28X29RawHalfwords = true := by
    intro rs hrs
    induction rs with
    | nil => rfl
    | cons r rest ih =>
      simp only [List.all_cons, Bool.and_eq_true] at hrs
      cases r with
      | exec cs =>
        simp only [regionsExecChunks, List.map_cons, List.flatten_cons, List.all_append,
          Bool.and_eq_true]
        exact ⟨hrs.1, ih hrs.2⟩
      | haltTrap _ | inlinePool _ => simpa [regionsExecChunks] using ih hrs.2
  exact go img.textRegions h

/-- Static certificate for `baoweb_2k1p_768_c0` (`PqcImageStaticOk`, `0 x19`, `0 x28`/`x29`). -/
theorem baoweb_2k1p_768_c0_static_ok :
    PqcImageStaticOk baoweb_2k1p_768_c0 ∧
    checkNoX19RawHalfwords baoweb_2k1p_768_c0.execHalfwords = true ∧
    checkKeccakNoX28X29RawHalfwords baoweb_2k1p_768_c0.execHalfwords = true :=
  ⟨checkPqcCryptoImage_sound _ (by decide),
   checkPqcNoX19Image_sound _ (by decide),
   checkPqcNoX28X29Image_sound _ (by decide)⟩

/-- Static certificate for `baoweb_2k1p_768_c1` (`PqcImageStaticOk`, `0 x19`, `0 x28`/`x29`). -/
theorem baoweb_2k1p_768_c1_static_ok :
    PqcImageStaticOk baoweb_2k1p_768_c1 ∧
    checkNoX19RawHalfwords baoweb_2k1p_768_c1.execHalfwords = true ∧
    checkKeccakNoX28X29RawHalfwords baoweb_2k1p_768_c1.execHalfwords = true :=
  ⟨checkPqcCryptoImage_sound _ (by decide),
   checkPqcNoX19Image_sound _ (by decide),
   checkPqcNoX28X29Image_sound _ (by decide)⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p
