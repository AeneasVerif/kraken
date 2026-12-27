/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.StaticCertsCore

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

def c0HeadWords : List (BitVec 32) := [
  0x00001137#32, 0xc3010113#32, 0xcc02ce02#32, 0x46198542#32, 0x00757593#32, 0x3ac5f863#32,
  0x00f51613#32, 0x47158249#32, 0x01155693#32, 0x38e58663#32, 0x00b12423#32, 0xc83684b2#32,
  0x47854745#32, 0x00f59463#32, 0xa0394725#32, 0x00300793#32, 0x00f59463#32, 0x01500713#32,
  0x857ec23a#32, 0x4791c02a#32, 0x00f59663#32, 0x02000593#32, 0x19c000ef#32, 0x288000ef#32,
  0x478945a2#32, 0x04f59863#32, 0x00d4d793#32, 0x04078463#32, 0x380000ef#32, 0x02010213#32,
  0x3ac10313#32, 0x3cc10393#32, 0x00032503#32, 0x00432583#32, 0x42c000ef#32, 0x03210211#32,
  0xfe7318e3#32, 0x0ff4f513#32, 0x000027b7#32, 0xf0078793#32, 0x8d5d4581#32, 0x479e2901#32,
  0x800002b7#32, 0x0057c7b3#32, 0xa869c3be#32, 0x43922e35#32, 0x02010213#32, 0x9392038a#32,
  0x00800793#32, 0x00f4cc63#32, 0xff848493#32, 0x85c28542#32, 0x021126d5#32, 0xfe7216e3#32,
  0xbfe92131#32, 0x45814501#32, 0x00349313#32, 0x00812183#32, 0x4d914799#32, 0x01b18863#32,
  0x00200d93#32, 0x01b1c463#32, 0x01f00793#32, 0x00679333#32, 0x00400793#32, 0x00f4cc63#32,
  0x00080513#32, 0x00f48463#32, 0x00080593#32, 0x0065c5b3#32, 0x0100006f#32, 0x00048463#32,
  0x00080513#32, 0x00654533#32, 0x38c000ef#32, 0x0603a783#32, 0x800002b7#32, 0x0057c7b3#32,
  0x06f3a023#32, 0x478d45a2#32, 0x0cf58463#32, 0x00400793#32, 0x04f58263#32, 0x1cc10313#32,
  0x01012483#32, 0x02048663#32, 0x22f9c61a#32, 0x43924332#32, 0x00148793#32, 0x0017d793#32,
  0x00f3c463#32, 0x00078393#32, 0x00139793#32, 0x40f484b3#32, 0x9392038a#32, 0xbfd922c1#32,
  0x478545a2#32, 0x1ef59663#32, 0xa2dd2261#32, 0x19c000ef#32, 0x1ec10313#32, 0x01020393#32,
  0x1a4000ef#32, 0x2c8922a1#32, 0x02010213#32, 0x1cc10313#32, 0x20c10393#32, 0x00032503#32,
  0x00432583#32, 0x300000ef#32, 0x03210211#32, 0xfe7318e3#32, 0x00600513#32, 0x24fd4581#32,
  0x06422783#32, 0x800002b7#32, 0x0057c7b3#32, 0x06f22223#32, 0x150000ef#32, 0x1cc10313#32,
  0x02020393#32, 0x158000ef#32, 0x00000013#32, 0x45412215#32, 0xaabdc82a#32, 0x95aa03e8#32,
  0x00080793#32, 0x0511c11c#32, 0xfeb51ce3#32, 0x00008067#32
]

def c1HeadWords : List (BitVec 32) := [
  0x00001137#32, 0xc3010113#32, 0xcc02ce02#32, 0x46198546#32, 0x00757593#32, 0x32c5f263#32,
  0x00400613#32, 0x30c58e63#32, 0x00f51613#32, 0x47158249#32, 0x01155693#32, 0x2ee58c63#32,
  0x00b12423#32, 0xc83684b2#32, 0x47854745#32, 0x00f59463#32, 0xa0394725#32, 0x00300793#32,
  0x00f59463#32, 0x01500713#32, 0x00e12223#32, 0xc02a857e#32, 0x200000ef#32, 0x478945a2#32,
  0x04f59a63#32, 0x00d4d793#32, 0x04078663#32, 0x2f8000ef#32, 0x00000013#32, 0x02010213#32,
  0x3ac10313#32, 0x3cc10393#32, 0x00032503#32, 0x00432583#32, 0x3a0000ef#32, 0x03210211#32,
  0xfe7318e3#32, 0x0ff4f513#32, 0x000027b7#32, 0xf0078793#32, 0x8d5d4581#32, 0x479e2651#32,
  0x800002b7#32, 0x0057c7b3#32, 0xa069c3be#32, 0x43922c45#32, 0x02010213#32, 0x9392038a#32,
  0x00800793#32, 0x00f4cc63#32, 0xff848493#32, 0x85c68546#32, 0x02112ea1#32, 0xfe7216e3#32,
  0xbfe92641#32, 0x45814501#32, 0x00349313#32, 0x00812183#32, 0x4d894799#32, 0x01b1c463#32,
  0x01f00793#32, 0x00679333#32, 0x00400793#32, 0x00f4cc63#32, 0x00088513#32, 0x00f48463#32,
  0x00088593#32, 0x0065c5b3#32, 0x0100006f#32, 0x00048463#32, 0x00088513#32, 0x00654533#32,
  0x308000ef#32, 0x0603a783#32, 0x800002b7#32, 0x0057c7b3#32, 0x06f3a023#32, 0x478d45a2#32,
  0x04f58263#32, 0x1cc10313#32, 0x01012483#32, 0x02048663#32, 0x2a89c61a#32, 0x43924332#32,
  0x00148793#32, 0x0017d793#32, 0x00f3c463#32, 0x00078393#32, 0x00139793#32, 0x40f484b3#32,
  0x9392038a#32, 0xbfd92291#32, 0x478545a2#32, 0x16f59863#32, 0xa2ad2231#32
]

def sharedAuxWords : List (BitVec 32) := [
  0xc62a03e8#32, 0x10000493#32, 0x08000513#32, 0x00a12823#32, 0x110000ef#32, 0x0f010313#32,
  0x00c20393#32, 0x118000ef#32, 0x022c1988#32, 0x67054632#32, 0xd0170713#32, 0x1dfd6d85#32,
  0x00052283#32, 0x00452303#32, 0x00852383#32, 0x00c50513#32, 0x01b2f6b3#32, 0x08400d6f#32,
  0x00c2d693#32, 0x01b6f6b3#32, 0x07800d6f#32, 0x00000013#32, 0x0182d693#32, 0x00f37793#32,
  0x8edd07a2#32, 0x06400d6f#32, 0x00435693#32, 0x01b6f6b3#32, 0x05800d6f#32, 0x00000013#32,
  0x01035693#32, 0x01b6f6b3#32, 0x04800d6f#32, 0x01c35693#32, 0x0ff3f793#32, 0x8edd0792#32,
  0x03800d6f#32, 0x00000013#32, 0x0083d693#32, 0x01b6f6b3#32, 0x02800d6f#32, 0x0103d693#32,
  0x0046d693#32, 0x01c00d6f#32, 0x0a048c63#32, 0xf6b51ee3#32, 0x00c12623#32, 0x0791189c#32,
  0xf4f21ae3#32, 0xf4dff06f#32, 0x00048863#32, 0x00e6f663#32, 0x00d61023#32, 0x14fd0609#32,
  0x000d0067#32, 0x11ac1008#32, 0x00052023#32, 0x00450513#32, 0xfeb51ce3#32, 0xd22a557d#32,
  0xd42ac52a#32, 0xc0aac72a#32, 0xc8aad32a#32, 0xd2aadb2a#32, 0xd8aac5aa#32, 0x8082cbaa#32,
  0x176c13e8#32, 0x02058613#32, 0xc19c411c#32, 0x05910511#32, 0xfec59ce3#32, 0x00008067#32,
  0x2a6dcc06#32, 0x02010213#32, 0x001211b7#32, 0x10618193#32, 0x808240e2#32, 0x284dcc06#32,
  0x00022503#32, 0x06422583#32, 0x0011f793#32, 0x0011d193#32, 0x40f007b3#32, 0x00f54533#32,
  0x22098dbd#32, 0x00a32023#32, 0x00b32223#32, 0x03210211#32, 0xfc721ce3#32, 0x808240e2#32
]

def c0FlushCycWords : List (BitVec 32) := [
  0x4582857e#32, 0x050a8d0d#32, 0xcc2a8109#32, 0x95aa45f2#32, 0x45c2ce2e#32, 0xc80584e3#32,
  0x03f8058a#32, 0x00b70633#32, 0x00072783#32, 0x0711883e#32, 0xfec71ce3#32, 0x00000013#32,
  0x00000013#32, 0x01000737#32, 0x00070d93#32, 0xb9b9877a#32, 0x01812503#32, 0x86fe45f2#32,
  0x882e882a#32, 0xde798836#32, 0xbfe9ce02#32
]

def c1FlushCycWords : List (BitVec 32) := [
  0x4582857e#32, 0x050a8d0d#32, 0xcc2a8109#32, 0x95aa45f2#32, 0x45c2ce2e#32, 0xd0058ae3#32,
  0x03f8058a#32, 0x00b70633#32, 0x00072783#32, 0x071188be#32, 0xfec71ce3#32, 0x00000013#32,
  0x00000013#32, 0x04000737#32, 0x00070d93#32, 0xb1ed877a#32, 0x01812503#32, 0x86fe45f2#32,
  0x88ae88aa#32, 0xde7988b6#32, 0xbfe9ce02#32
]

def sharedHaltWords : List (BitVec 32) := [
  0x07ec1768#32, 0x00052023#32, 0x00450513#32, 0xfeb51ce3#32, 0x43014281#32, 0x44014381#32,
  0x45014481#32, 0x46014581#32, 0x47014681#32, 0x4d014781#32
]

def sharedCoreWords : List (BitVec 32) := [
  0x00000797#32, 0x7ac78793#32, 0x0007a603#32, 0x479843d4#32, 0x808247c0#32, 0x01051793#32,
  0x814183c1#32, 0x01059293#32, 0x81c192be#32, 0x8dc905c2#32, 0x8d028516#32, 0x00855793#32,
  0x00a7c7b3#32, 0x8d3d8fe1#32, 0x8d3d07a2#32, 0x00455793#32, 0x00a7c7b3#32, 0x8d3d8ff9#32,
  0x8d3d0792#32, 0x00255793#32, 0x00a7c7b3#32, 0x8d3d8ff5#32, 0x8d3d078a#32, 0x00155793#32,
  0x8ff18fa9#32, 0x07868d3d#32, 0x8d028d3d#32, 0xfa9ffd6f#32, 0xfbdffd6f#32, 0x852e82aa#32,
  0xfb5ffd6f#32, 0x00050593#32, 0x80828516#32, 0x00155793#32, 0x00a7c7b3#32, 0x8d3d8ff1#32,
  0x8d3d0786#32, 0x00255793#32, 0x00a7c7b3#32, 0x8d3d8ff5#32, 0x8d3d078a#32, 0x00455793#32,
  0x00a7c7b3#32, 0x8d3d8ff9#32, 0x8d3d0792#32, 0x00855793#32, 0x8fe18fa9#32, 0x07a28d3d#32,
  0x8d028d3d#32, 0xfc1ffd6f#32, 0x852e82aa#32, 0xfb9ffd6f#32, 0x851685aa#32, 0xf41ffd6f#32,
  0x00022783#32, 0x00a7c7b3#32, 0x00f22023#32, 0x06422783#32, 0x00b7c7b3#32, 0x06f22223#32,
  0x00008067#32, 0x02010113#32, 0x1a112023#32, 0x1a812223#32, 0x1a912423#32, 0x00000717#32,
  0x5e470713#32, 0xc7ba0980#32, 0x47d24502#32, 0x57a28d3d#32, 0x57f28d3d#32, 0x47c68d3d#32,
  0x45928d3d#32, 0x8dbd47e2#32, 0x8dbd57b2#32, 0x8dbd4786#32, 0x8dbd47d6#32, 0x47f24622#32,
  0x57c28e3d#32, 0x47968e3d#32, 0x47e68e3d#32, 0x46b28e3d#32, 0x8ebd5782#32, 0x8ebd57d2#32,
  0x8ebd47a6#32, 0x8ebd47f6#32, 0x57924742#32, 0x57e28f3d#32, 0x47b68f3d#32, 0x57868f3d#32,
  0x54968f3d#32, 0x8cbd57e6#32, 0x8cbd47ba#32, 0x8cbd578a#32, 0x8cbd57da#32, 0x57f652a6#32,
  0x00f2c2b3#32, 0x521a47ca#32, 0x00f2c2b3#32, 0x0042c2b3#32, 0x533657ea#32, 0x00f2c2b3#32,
  0x425a478a#32, 0x00f34333#32, 0x00434333#32, 0x527a57aa#32, 0x00f34333#32, 0x00434333#32,
  0x479a53c6#32, 0x00f3c3b3#32, 0x523a47ea#32, 0x00f3c3b3#32, 0x0043c3b3#32, 0x51d6478e#32,
  0x00f3c3b3#32, 0x427a47aa#32, 0x00f1c1b3#32, 0x0041c1b3#32, 0x421e57ca#32, 0x00f1c1b3#32,
  0x0041c1b3#32, 0x00b1c233#32, 0x00c4c0b3#32, 0x00d2cd33#32, 0x00e34db3#32, 0x00a3c7b3#32,
  0x0cf12423#32, 0x01f4d793#32, 0x94be0486#32, 0x01f2d793#32, 0x92be0286#32, 0x01f35793#32,
  0x933e0306#32, 0x01f3d793#32, 0x93be0386#32, 0x01f1d793#32, 0x91be0186#32, 0x00e2c2b3#32,
  0x00a34333#32, 0x00b3c3b3#32, 0x00c1c1b3#32, 0x45028cb5#32, 0x465a45e2#32, 0x570656ba#32,
  0x00554533#32, 0x0065c5b3#32, 0x00a5d793#32, 0x00974733#32, 0x95be05da#32, 0x01a64633#32,
  0x00a65793#32, 0x963e065a#32, 0x01b6c6b3#32, 0x0156d793#32, 0x96be06ae#32, 0x01975793#32,
  0x973e071e#32, 0x00e6f7b3#32, 0xc41c8fb1#32, 0x00a767b3#32, 0xc45c8fb5#32, 0x00b577b3#32,
  0xc81c8fb9#32, 0x00c5e7b3#32, 0x00a7c7b3#32, 0x4318473e#32, 0xc01c8fb9#32, 0xfff64613#32,
  0x00d667b3#32, 0xc05c8fad#32, 0x55924532#32, 0x569a463a#32, 0x8da5577a#32, 0x00354533#32,
  0x01255793#32, 0x953e053a#32, 0x0165d793#32, 0x95be05aa#32, 0x00464633#32, 0x00261793#32,
  0x01065613#32, 0x963e8239#32, 0x0016c6b3#32, 0x0096d793#32, 0x96be06de#32, 0x01a74733#32,
  0x00175793#32, 0x973e077e#32, 0x00c5e7b3#32, 0xc85c8fa9#32, 0x00d677b3#32, 0xcc1c8fad#32,
  0x00a767b3#32, 0xd01c8fb5#32, 0x00b577b3#32, 0xd05c8fb9#32, 0xfff74713#32, 0x00e6e7b3#32,
  0xcc5c8fb1#32, 0x45f25526#32, 0x46b6466a#32, 0x8ea54746#32, 0x00154533#32, 0x01f55793#32,
  0x953e0506#32, 0x0075c5b3#32, 0x01d5d793#32, 0x95be058e#32, 0x01b64633#32, 0x01065793#32,
  0x0037d793#32, 0x963e0636#32, 0x01c6d793#32, 0x96be0692#32, 0x00574733#32, 0x01775793#32,
  0x973e0726#32, 0x00c5e7b3#32, 0xd41c8fa9#32, 0x00d677b3#32, 0xd45c8fad#32, 0x00b577b3#32,
  0xdc1c8fb9#32, 0xfff6c693#32, 0x00e6f7b3#32, 0xd81c8fb1#32, 0x00a767b3#32, 0x00d7c7b3#32,
  0x5556d85c#32, 0x563245d2#32, 0x477656aa#32, 0x8d3d47ae#32, 0x01255793#32, 0x953e053a#32,
  0x0055c5b3#32, 0x00e5d793#32, 0x95be05ca#32, 0x00664633#32, 0x01b65793#32, 0x963e0616#32,
  0x01a6c6b3#32, 0x0186d793#32, 0x96be06a2#32, 0x00374733#32, 0x00475793#32, 0x973e0772#32,
  0x00c5f7b3#32, 0xdc5c8fa9#32, 0x00d667b3#32, 0xc03c8fad#32, 0x00b567b3#32, 0xc47c8fb9#32,
  0xfff6c693#32, 0x00e6e7b3#32, 0xc07c8fb1#32, 0x00a777b3#32, 0x00d7c7b3#32, 0x4522c43c#32,
  0x467a459a#32, 0x4756568a#32, 0x8e3d47ae#32, 0x00754533#32, 0x00155793#32, 0x953e057e#32,
  0x01b5c5b3#32, 0x0045d793#32, 0x95be05f2#32, 0x00c65793#32, 0x01061613#32, 0x963e0612#32,
  0x0046c6b3#32, 0x00b6d793#32, 0x96be06d6#32, 0x00674733#32, 0x01f75793#32, 0x973e0706#32,
  0x00e6f7b3#32, 0xcc3c8fb1#32, 0x00a767b3#32, 0xcc7c8fb5#32, 0x00b577b3#32, 0xd03c8fb9#32,
  0xfff5c593#32, 0x00c5f7b3#32, 0xc83c8fa9#32, 0x00d667b3#32, 0xc87c8fad#32, 0x06440413#32,
  0x07012503#32, 0x562245aa#32, 0x47664686#32, 0x8dbd47ae#32, 0x01b54533#32, 0x01255793#32,
  0x953e053a#32, 0x0165d793#32, 0x95be05aa#32, 0x00564633#32, 0x01f65793#32, 0x963e0606#32,
  0x0066c6b3#32, 0x00a6d793#32, 0x96be06da#32, 0x00774733#32, 0x00275793#32, 0x01071713#32,
  0x973e073a#32, 0x00c5e7b3#32, 0xc85c8fa9#32, 0x00d677b3#32, 0xcc1c8fad#32, 0x00a767b3#32,
  0xd01c8fb5#32, 0x00b577b3#32, 0xd05c8fb9#32, 0xfff74713#32, 0x00e6e7b3#32, 0x00c7c7b3#32,
  0x4512cc5c#32, 0x5652458a#32, 0x575a56ca#32, 0x8ebd47ae#32, 0x00654533#32, 0x01a5c5b3#32,
  0x01d5d793#32, 0x95be058e#32, 0x00364633#32, 0x00c61793#32, 0x01065613#32, 0x963e8211#32,
  0x01c6d793#32, 0x96be0692#32, 0x00474733#32, 0x01775793#32, 0x973e0726#32, 0x00c5e7b3#32,
  0xd41c8fa9#32, 0x00d677b3#32, 0xd45c8fad#32, 0x00b577b3#32, 0xdc1c8fb9#32, 0xfff6c693#32,
  0x00e6f7b3#32, 0xd81c8fb1#32, 0x00a767b3#32, 0xd85c8fb5#32, 0x55e64542#32, 0x4696464a#32,
  0x8d25470e#32, 0x01055793#32, 0x0037d793#32, 0x953e0536#32, 0x0045c5b3#32, 0x00e5d793#32,
  0x95be05ca#32, 0x00164633#32, 0x01b65793#32, 0x963e0616#32, 0x0076c6b3#32, 0x0196d793#32,
  0x96be069e#32, 0x01b74733#32, 0x00475793#32, 0x973e0772#32, 0x00c5f7b3#32, 0xdc5c8fa9#32,
  0x00d667b3#32, 0xc03c8fad#32, 0x00b567b3#32, 0xc47c8fb9#32, 0xfff6c693#32, 0x00e6e7b3#32,
  0xc07c8fb1#32, 0x00a777b3#32, 0xc43c8fb5#32, 0x55825536#32, 0x56f25662#32, 0x8e25576a#32,
  0x01a54533#32, 0x00155793#32, 0x953e057e#32, 0x0035c5b3#32, 0x0055d793#32, 0x95be05ee#32,
  0x00d65793#32, 0x01061613#32, 0x963e060e#32, 0x0056c6b3#32, 0x00c6d793#32, 0x01069693#32,
  0x96be0692#32, 0x00174733#32, 0x01f75793#32, 0x973e0706#32, 0x00e6f7b3#32, 0xcc3c8fb1#32,
  0x00a767b3#32, 0xcc7c8fb5#32, 0x00b577b3#32, 0xd03c8fb9#32, 0xfff5c593#32, 0x00c5f7b3#32,
  0xc83c8fa9#32, 0x00d667b3#32, 0x00b7c7b3#32, 0x5516c87c#32, 0x564255f6#32, 0x471e46a6#32,
  0x8f3d47ae#32, 0x00454533#32, 0x0015c5b3#32, 0x00a5d793#32, 0x95be05da#32, 0x00764633#32,
  0x00b65793#32, 0x963e0656#32, 0x0036c6b3#32, 0x0166d793#32, 0x96be06aa#32, 0x01975793#32,
  0x973e071e#32, 0x00e6f7b3#32, 0xc41c8fb1#32, 0x00a767b3#32, 0xc45c8fb5#32, 0x00b577b3#32,
  0xc81c8fb9#32, 0x00c5e7b3#32, 0x473e8fa9#32, 0x8fa94348#32, 0x0721c01c#32, 0x4308d438#32,
  0xfff64613#32, 0x00d667b3#32, 0xc05c8fad#32, 0xf9c40793#32, 0x813e840a#32, 0xa2055ee3#32,
  0x1a012083#32, 0x1a412403#32, 0x1a812483#32, 0x80821101#32
]

def sharedRodataWords : List (BitVec 32) := [
  0x00000001#32, 0x00000000#32, 0x00000000#32, 0x00000089#32, 0x00000000#32, 0x8000008b#32,
  0x00000000#32, 0x80008080#32, 0x00000001#32, 0x0000008b#32, 0x00000001#32, 0x00008000#32,
  0x00000001#32, 0x80008088#32, 0x00000001#32, 0x80000082#32, 0x00000000#32, 0x0000000b#32,
  0x00000000#32, 0x0000000a#32, 0x00000001#32, 0x00008082#32, 0x00000000#32, 0x00008003#32,
  0x00000001#32, 0x0000808b#32, 0x00000001#32, 0x8000000b#32, 0x00000001#32, 0x8000008a#32,
  0x00000001#32, 0x80000081#32, 0x00000000#32, 0x80000081#32, 0x00000000#32, 0x80000008#32,
  0x00000000#32, 0x00000083#32, 0x00000000#32, 0x80008003#32, 0x00000001#32, 0x80008088#32,
  0x00000000#32, 0x80000088#32, 0x00000001#32, 0x00008000#32, 0x00000000#32, 0x80008082#32,
  0xffffffff#32, 0x22222222#32, 0x0c0c0c0c#32, 0x00f000f0#32, 0x0000ff00#32
]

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

/-- Canonical `BioCryptoImage` for `baoweb_2k1p_768_c0` (`2,776 + 212 = 2,988 B`, stack `976 B`). -/
def baoweb_2k1p_768_c0 : BioCryptoImage where
  name := "baoweb_2k1p_768_c0"
  textRegions := [
    .exec (
      wordsToExecChunks c0HeadWords ++
      wordsToExecChunks sharedAuxWords ++
      wordsToExecChunks c0FlushCycWords ++
      wordsToExecChunks sharedHaltWords),
    .haltTrap 2,
    .exec (wordsToExecChunks sharedCoreWords)
  ]
  rodataChunks := [sharedRodataWords]
  textBytes := 2776
  padBytes := 0
  rodataBytes := 212
  rodataBase := 2776
  imageBytes := 2988
  peakStackBytes := 976
  binSha256 := "23bcabc55590aff536d2eeda66e5b4d477440a832319937c0492938293790433"
  symbols := [
    ("_start", 0x0000), (".Lcmd_loop", 0x000c), (".Lk_init_state", 0x005c),
    (".Lprf_abs", 0x0080), (".Labs_blk_init", 0x00b4), (".Labs_full", 0x00c0),
    (".Labs_tail", 0x00dc), (".Labs_lt4", 0x011c), (".Labs_pad_xor", 0x0128),
    (".Lsqz_gen_start", 0x014c), (".Lsqz_gen_blk", 0x0154), (".Lsqz_gen_done", 0x0180),
    (".Lh_then_g_sqz", 0x018c), (".Lhg_abs", 0x01ac), (".Lread_outbuf", 0x01f4),
    (".Lsamp_ntt_start", 0x0208), (".Lsamp_ntt_blk", 0x0218), (".Lsamp_ntt_3l", 0x021c),
    (".Lsamp_ntt_scan", 0x0238), (".Lsamp_chk", 0x02d0), (".Lreset_state", 0x02e4),
    (".Lsave_seed_r", 0x0310), (".Lperm_init", 0x0328), (".Lunpack_lanes", 0x033c),
    (".Lfinish_flush", 0x0370), (".Lflush_seg", 0x0390), (".Lwait_fifo_empty", 0x039c),
    (".Lop_get_cyc", 0x03b0), (".L_cmd_halt", 0x03c4), (".Lload_bi_masks", 0x03f0),
    (".Lbi_swap16", 0x0404), (".Lbi_shuf_a0", 0x041c), ("from_bi_fast", 0x045c),
    (".Lbi_unshuf_a0", 0x0474), ("to_bi_xor_tp", 0x04b4), ("keccak_f1600", 0x04e4),
    (".Lk_round", 0x0500), (".Lrc_table", 0x0ad8), (".Lbi_masks", 0x0b9c)
  ]

/-- Canonical `BioCryptoImage` for `baoweb_2k1p_768_c1` (`2,636 + 212 = 2,848 B`, stack `976 B`). -/
def baoweb_2k1p_768_c1 : BioCryptoImage where
  name := "baoweb_2k1p_768_c1"
  textRegions := [
    .exec (
      wordsToExecChunks c1HeadWords ++
      wordsToExecChunks sharedAuxWords ++
      wordsToExecChunks c1FlushCycWords ++
      wordsToExecChunks sharedHaltWords),
    .haltTrap 2,
    .exec (wordsToExecChunks sharedCoreWords)
  ]
  rodataChunks := [sharedRodataWords]
  textBytes := 2636
  padBytes := 0
  rodataBytes := 212
  rodataBase := 2636
  imageBytes := 2848
  peakStackBytes := 976
  binSha256 := "10a2516da08632bd06d9f005d4c88fcda52550609cb7bf833f17eda67de1250f"
  symbols := [
    ("_start", 0x0000), (".Lcmd_loop", 0x000c), (".Lk_init_state", 0x0058),
    (".Lprf_abs", 0x0080), (".Labs_blk_init", 0x00b4), (".Labs_full", 0x00c0),
    (".Labs_tail", 0x00dc), (".Labs_lt4", 0x0114), (".Labs_pad_xor", 0x0120),
    (".Lsqz_gen_start", 0x013c), (".Lsqz_gen_blk", 0x0144), (".Lsqz_gen_done", 0x0170),
    (".Lsamp_ntt_start", 0x017c), (".Lsamp_ntt_blk", 0x018c), (".Lsamp_ntt_3l", 0x0190),
    (".Lsamp_ntt_scan", 0x01ac), (".Lsamp_chk", 0x0244), (".Lreset_state", 0x0258),
    (".Lsave_seed_r", 0x0284), (".Lperm_init", 0x029c), (".Lunpack_lanes", 0x02b0),
    (".Lfinish_flush", 0x02e4), (".Lflush_seg", 0x0304), (".Lwait_fifo_empty", 0x0310),
    (".Lop_get_cyc", 0x0324), (".L_cmd_halt", 0x0338), (".Lload_bi_masks", 0x0364),
    (".Lbi_swap16", 0x0378), (".Lbi_shuf_a0", 0x0390), ("from_bi_fast", 0x03d0),
    (".Lbi_unshuf_a0", 0x03e8), ("to_bi_xor_tp", 0x0428), ("keccak_f1600", 0x0458),
    (".Lk_round", 0x0474), (".Lrc_table", 0x0a4c), (".Lbi_masks", 0x0b10)
  ]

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
