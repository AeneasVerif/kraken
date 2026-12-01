module

public import LeanQbeNative.Run

/-!
# Verified LeanQbe Kernel & `NativeRun` Tests (`Test.VerifiedKernelTest`)

Exercises `LeanQbe.NativeRun` on portable unit cases and on the real LeanQbe-compiled,
formally verified `lrat_check_bytes` binary LRAT UNSAT checker (for both SysV x86-64 and
AAPCS64 AArch64, cross-checked byte-for-byte via FNV-1a-64 hash & entry offset in
`LeanQbeTest/T/NativeBridge{X64,Arm64}Test.lean`):
1. `hexEncode` / `hexDecode?` / `hexDecode` roundtrips and error rejection.
2. `ImageDesc.ofHex` / `ImageDesc.ofHex?` / `checkValid` / `abiWellFormed` / `mkCallBufs`.
3. Error paths on `ImageDesc.load`, `LoadedImage.runEntry`, `ProcDesc.load`, and `LoadedProc.run`.
4. Live hardware execution of LeanQbe-verified `lrat_check_bytes`:
   - Accepting LRAT proof for unsatisfiable CNF (`p cnf 1 2\n1 0\n-1 0\n`) -> `rc == 1`.
   - Rejecting LRAT proof on the same CNF -> `rc == 0`.
   - Malformed DIMACS input -> `rc == 0`.
   - Readback verification that input buffers remain unmodified and `runNative` matches
     `LoadedProc`.
-/

set_option autoImplicit false

public section

namespace Test.VerifiedKernelTest

open LeanQbe.Native
open LeanQbe.NativeRun

private def assertTrue (msg : String) (cond : Bool) : IO Unit := do
  unless cond do
    throw (IO.userError s!"ASSERT FAILED: {msg}")

private def expectIOError {α : Type} (tag : String) (wantSubstr : String)
    (act : IO α) : IO Unit := do
  let err? ←
    try
      let _ ← act
      pure none
    catch e =>
      pure (some e.toString)
  match err? with
  | none => throw (IO.userError s!"{tag}: expected IO error, but succeeded")
  | some msg =>
    unless (msg.splitOn wantSubstr).length > 1 do
      throw (IO.userError s!"{tag}: expected '{wantSubstr}' in error, got: {msg}")

private def fnv1a64 (bs : ByteArray) : UInt64 := Id.run do
  let mut h : UInt64 := 0xcbf29ce484222325
  for i in [:bs.size] do
    h := h ^^^ (bs.get! i).toUInt64
    h := h * 0x100000001b3
  return h

/-- LeanQbe-compiled SysV x86-64 `lrat_check_bytes` `.text` (3068 B, entry offset 2512). -/
private def lratX64Hex : String := String.join
  [ "4839fe74410fb60f488d470180f920410f94c04c8d49f74983f905410f92c24508d0751d80f96375"
  , "134839c6741b488d780180380a74c94889f8ebed4889f8eb084889c7ebba4889f84839c60f843202"
  , "00008038700f8529020000488d48014839ce0f841c0200000fb60980f920400f94c74883e9094883"
  , "f905410f92c24408d70f84fd0100004883c0024839c674240fb60880f920400f94c74883e9094883"
  , "f905410f92c24408d774094883c0014839c675dc4839c60f84c70100008038630f85be010000488d"
  , "48014839ce0f84b101000080396e0f85a8010000488d48024839ce0f849b0100008039660f859201"
  , "0000488d48034839ce0f84850100000fb60980f920400f94c74883e9094883f905410f92c24408d7"
  , "0f84660100004883c0044839c674240fb60880f920400f94c74883e9094883f905410f92c24408d7"
  , "74094883c0014839c675dc4839c60f8430010000440fb6004983e8304983f80a0f831e010000488d"
  , "48014839ce744d0fb639488d47d04883f80a73244f8d04804d01c04e8d4407d04981f8000000100f"
  , "83ef0000004883c1014839ce741eebcf4080ff200f94c04883ef094883ff05410f92c24408d00f84"
  , "c80000004839ce0f84bf0000000fb6013c20400f94c74883e8094883f805410f92c24408d70f84a1"
  , "000000488d41014839c674240fb60880f920400f94c74883e9094883f905410f92c24408d7740948"
  , "83c0014839c675dc4839c6746f440fb6084983e9304983f90a7361488d48014839ce74460fb63948"
  , "8d47d04883f80a73204f8d0c894d01c94e8d4c0fd04981f90000001073364883c1014839ce741beb"
  , "d34080ff20400f94c64883ef094883ff05410f92c24408d674124c89024c894a0848894a48b80100"
  , "0000eb0231c0c3535541544155415641574883ec084889f54c8b65004c8b75084c8b7d30488b5d38"
  , "488b7540488b4d484d85f60f84bc01000048892c244989f5bd010000004c89ee4839cf74410fb611"
  , "488d410180fa20410f94c04c8d4af74983f905410f92c24508d0751d80fa6375134839c7741b488d"
  , "480180380a74c94889c8ebed4889c8eb084889c1ebba4889c84839c70f84b40100004839f30f84ab"
  , "0100000fb60880f92d0f84b00000004c8d41d04983f80a0f83910100004883c0014839c775054889"
  , "c1eb520fb610488d4ad04883f90a73274f8d04804d01c04e8d4402d04981f8000000100f835d0100"
  , "004883c0014839c775d14889c1eb1e80fa200f94c14883ea094883fa05410f92c24408d10f843401"
  , "00004889c14d85c074154d39c40f82230100004489064883c604e911ffffffc706000000004883c6"
  , "044d892cef4883c5014939ee72084989f5e9effeffff488b2c24e996000000488d48014839cf0f84"
  , "e2000000440fb6014983e8304983f80a0f83d00000004883c0024839c775054889c1eb4e0fb61048"
  , "8d4ad04883f90a73274f8d04804d01c04e8d4402d04981f8000000100f839c0000004883c0014839"
  , "c775d14889c1eb1a80fa200f94c14883ea094883fa05410f92c24408d174774889c14d85c0746f4d"
  , "39c4726a4c89c048f7d889064883c604e953feffff4839cf74410fb611488d410180fa20410f94c0"
  , "4c8d4af74983f905410f92c24508d0751d80fa6375134839c7741b488d480180380a74c94889c8eb"
  , "ed4889c8eb084889c1ebba4889c84839c7750b48897540b801000000eb0231c04883c408415f415e"
  , "415d415c5d5bc35355415441554883ec084989fc4889f7498b1c24498b6c24384d8b6c2440498b44"
  , "24484c39ed0f84940000004c89ee4531c94531c04839c70f84820000000fb6084883c0014889ca48"
  , "83e27fc4e2b9f7d24909d184c9785a4d85c9742d4c89c948d1e94885c974584839cb72534983e101"
  , "4c89ca48f7da4831d14829d1890e4883c6044839f57438eba5c70600000000488d4e0449894c2440"
  , "49894424484939f5b80100000041ba02000000490f44c2eb104983c0074983f81c0f8275ffffff31"
  , "c04883c408415d415c5d5bc3535541544155415641574883ec1848897c24084989ce4989f74889fe"
  , "4c8b6618488b5e204c8b6e28488b4630488b6e48448b024585c04889042448895c241074634d63c0"
  , "4c89c048c1f83f4d89c14931c14929c14b0fbe0c0c4831c14829c14883c2044885c97c340f8f7301"
  , "00004c89c048f7d84939dd0f84fe0100004889c148c1f93f4883c90143880c0c89034883c304448b"
  , "024585c075a7eb08448b024585c0759d31c94531c04939ee0f84c90100000fb645004883c5014889"
  , "c24883e27fc4e2b9f7d24809d184c00f88fd0000004885c90f84a101000048f7c1010000000f8594"
  , "01000048d1e94c39f90f8388010000488b0424488b3cc84885ff0f84770100008b3785f6740431c9"
  , "eb0a488b742408e9c90000004863d64889d048c1f83f4989d14931c14929c14f0fbe040c4931c049"
  , "29c04883c7044d85c07c4c4885c974094839d10f852e0100004d85c075344939dd0f842001000048"
  , "83c8014388040c89334883c3048b0785c0750f85f60f852dffffff488b742408eb634889c64889d1"
  , "eb924889d1eb294889d048f7d84839c10f84e10000008b3785f60f8574ffffff4885c90f85f7feff"
  , "ff488b742408eb2d8b3785f60f855affffff4885c90f85ddfeffff488b742408eb134983c0074983"
  , "f81c0f82cdfeffffe99a00000031c94531c04939ee0f848c0000000fb645004883c5014889c24883"
  , "e27fc4e2b9f7d24809d184c078634885c9741e48f7c101000000756348d1e94c39f9735b488b0424"
  , "48833cc80075b6eb4e48395c2410750b48896e48b801000000eb3e488b4424104863084889ca48c1"
  , "fa3f4831d14829d141c6040c004883c0044839c375e248896e48b801000000eb104983c0074983f8"
  , "1c0f826bffffff31c04883c418415f415e415d415c5d5bc3535541544155415641574883ec184889"
  , "f34889fd488b45084c8b6d104c8b65304889442408488b45484839c30f8455010000488d48018038"
  , "610f84910000008038640f853f0100004889c831c94531c94839c30f842e0100000fb6104883c001"
  , "4989d04983e07fc442b1f7c04c09c184d2784e4885c9743748f7c1010000000f850201000048d1e9"
  , "4885c90f84f60000004c39e90f83ed00000049833ccc000f84e200000049c704cc00000000eb9c48"
  , "8945484839c30f84cb000000e971ffffff4983c1074983f91c7285e9b70000004889c831ff31d248"
  , "39c30f84a70000000fb6084883c0014889ce4883e67fc4e2e9f7f64809f784c9787f48f7c7010000"
  , "000f85800000004989fe49d1ee4c3974240873734d39ee736e4b833cf400756748894548488b5540"
  , "488914244889ef4889dee870fbffff4989c74d85ff74484889ef4c89f6488b14244889d9e823fcff"
  , "ff4885c074314983ff027416488b14244b8914f4488b45484839c3741ae9c0feffffb801000000eb"
  , "104883c2074883fa1c0f8250ffffff31c04883c418415f415e415d415c5d5bc35355415441554883"
  , "ec184c89c34989cd4889f54981f9800000000f82ff0100004801fd4a8d342a488974241048895424"
  , "084c890c244889ee4889dae8f0f5ffff4885c00f84d2010000488b3b488b5308488d4f01488d7708"
  , "4883e6f8488d0cbd040000004c8d24bd0b0000004983e4f84a8d4426504c8b0c244939c10f829501"
  , "00004929c14d89c849c1e8044981e5ffffff0f4a8d442a204939c04c0f43c04c39c20f836b010000"
  , "488d5350488d743350488d4cbe0448890c24498d0c344e8d24c5000000004e8d2cc14d29e14983e1"
  , "fc4f8d640d004883ff40730431c0eb5b31c04c8d4c035049c7010000000049c741080000000049c7"
  , "41100000000049c741180000000049c741200000000049c741280000000049c741300000000049c7"
  , "4138000000004883c0404989f94929c14983f94073ac4839c7720ec6440350004883c0014839c773"
  , "f24983f80873094d85c0747331c0eb5e31c048c704c10000000048c744c1080000000048c744c110"
  , "0000000048c744c1180000000048c744c1200000000048c744c1280000000048c744c13000000000"
  , "48c744c138000000004883c0084d89c14929c14983f90873a94c39c0731148c704c1000000004883"
  , "c0014c39c072ef4c8943104889531848897320488b04244889432848894b304c8963384c896b4048"
  , "89ef4889dee8c5f6ffff4885c07418488b542408488953484889df488b742410e85bfcffffeb1231"
  , "c0eb0e31c0eb0a31c0eb0631c0eb0231c04883c418415d415c5d5bc3"
  ]

/-- LeanQbe-compiled AAPCS64 AArch64 `lrat_check_bytes` `.text` (2988 B, entry offset 2436). -/
private def lratArm64Hex : String := String.join
  [ "3f0000eba002005403004039060400b17f800071e4179f9a652400f1bf1400f184249f1a64010037"
  , "7f8c017161010054e00306aa3f0000eb0001005403004039000400b17f280071c0fdff54faffff17"
  , "e00306aaebffff173f0000eb40130054030040397fc00171e1120054030400b13f0003eb80120054"
  , "630040397f800071e4179f9a632400f17f1400f184249f1aa4110036000800b13f0000eb60010054"
  , "030040397f800071e4179f9a632400f17f1400f184249f1a84000036000400b13f0000ebe1feff54"
  , "3f0000ebc00f0054030040397f8c0171610f0054030400b13f0003eb000f0054630040397fb80171"
  , "a10e0054030800b13f0003eb400e0054630040397f980171e10d0054030c00b13f0003eb800d0054"
  , "630040397f800071e4179f9a632400f17f1400f184249f1aa40c0036001000b13f0000eb60010054"
  , "030040397f800071e4179f9a632400f17f1400f184249f1a84000036000400b13f0000ebe1feff54"
  , "3f0000ebc00a005405004039a5c000f1bf2800f1420a0054030400b13f0003ebc002005464004039"
  , "80c000f11f2800f182010054510180d2a57c119b9000058b05c200d11100a2d2bf0011eb82080054"
  , "630400b13f0003eb00010054f2ffff179f800071e0179f9a842400f19f1400f100249f1a40070036"
  , "3f0003eb00070054600040391f800071e4179f9a002400f11f1400f184249f1a24060036600400b1"
  , "3f0000eb60010054030040397f800071e4179f9a632400f17f1400f184249f1a84000036000400b1"
  , "3f0000ebe1feff543f0000eb4004005406004039c6c000f1df2800f1c2030054030400b13f0003eb"
  , "c00200546400403980c000f11f2800f182010054510180d2c67c119b9000068b06c200d11100a2d2"
  , "df0011eb02020054630400b13f0003eb00010054f2ffff179f800071e1179f9a842400f19f1400f1"
  , "21249f1ac1000036450000f9460400f9432400f9200080d202000014000080d2c0035fd62a0040f9"
  , "2c0440f92d1840f9281c40f9272040f9222440f92c0e00b4eb0307aa290080d2e7030baa1f0002eb"
  , "a002005443004039460400b17f800071e4179f9a652400f1bf1400f184249f1a640100377f8c0171"
  , "61010054e20306aa1f0002eb0001005443004039420400b17f280071c0fdff54faffff17e20306aa"
  , "ebffff171f0002eb041147fa000e0054430040397fb400716005005465c000f1bf2800f1420d0054"
  , "420400b11f0002ebc00200544400403983c000f17f2800f182010054510180d2a57c119b9000058b"
  , "05c200d11100a2d2bf0011eb820b0054420400b11f0002eb00010054f2ffff179f800071e3179f9a"
  , "842400f19f1400f163249f1a430a0036e50000b45f0105ebe3090054e503052ae50000b9e71000b1"
  , "c3ffff17ff0000b9e71000b1ab7929f8290500b19f0109eb43050054eb0307aabaffff17430400b1"
  , "1f0003eb0008005465004039a5c000f1bf2800f182070054420800b11f0002ebc002005444004039"
  , "83c000f17f2800f182010054510180d2a57c119b9000058b05c200d11100a2d2bf0011ebc2050054"
  , "420400b11f0002eb00010054f2ffff179f800071e3179f9a842400f19f1400f163249f1a83040036"
  , "bf0000f1401145fa23040054e30305ebe303032ae30000b9e71000b194ffff171f0002eba0020054"
  , "43004039460400b17f800071e4179f9a652400f1bf1400f184249f1a640100377f8c017161010054"
  , "e20306aa1f0002eb0001005443004039420400b17f280071c0fdff54faffff17e20306aaebffff17"
  , "1f0002eb81000054272000f9200080d202000014000080d2c0035fd6080040f9091c40f90a2040f9"
  , "022440f93f010aebc0040054e7030aaa060080d2050080d23f0002eb2004005443004039420400b1"
  , "641840f28420c59ac60004aa03033837e60100b4c3fc41d37f0000f1001143fac3020054c60040f2"
  , "e40306eb630004ca630004ebe303032ae30000b9e71000b13f0107eba0010054e8ffff17ff0000b9"
  , "e11000b1012000f9022400f95f0107eb500080d200069f9a05000014a51c00b1bf7000f1e3fbff54"
  , "000080d2c0035fd6ef0301aa0c0c40f9011040f90d1440f90e1840f90b2440f9450040b9650000b5"
  , "e90301aa1b000014e90301aaa57c4093a4fc7f93a6fc85cac6fc85cb8779a638e7fc85cae7fc85cb"
  , "421000b1e701f8b7ff0000f1cc090054e40305ebbf0109eb000e005485fc7f93a50040b285792638"
  , "e403042a240100b9291100b1450040b965fdffb503000014450040b905fdffb5060080d2050080d2"
  , "7f000beb200c0054620140396b0500b1441840f28420c59ac60004aa42063837460b00b4260b0037"
  , "c6fc41d3ff0106ebc90a0054ca7966f88a0a00b4480140b9a80500b4070080d2047d409382fc7f93"
  , "86fc84cac6fc84cb8579a638a5fc84caa5fc84cb4a1100b18502f8b7ff0000f1e41044faa1080054"
  , "c50100b5bf0109eb40080054420040b282792638280100b9291100b1420140b9620000b5e8faffb5"
  , "15000014e80302aae70304aae7ffff17e70304aa08000014e20304ebff0002eb40060054480140b9"
  , "08fcffb567f9ffb509000014480140b988fbffb5e7f8ffb505000014a51c00b1bf7000f1a3f8ff54"
  , "26000014060080d2050080d27f000beb40040054620140396b0500b1441840f28420c59ac60004aa"
  , "22033837060100b446030037c6fc41d3ff0106ebe9020054c27966f802feffb5140000143f0101eb"
  , "810000540b2400f9200080d210000014220080b943fc7f9342fc82ca420003eb9f792238211000b1"
  , "3f0101eb21ffff540b2400f9200080d205000014a51c00b1bf7000f1c3fbff54000080d2c0035fd6"
  , "ff4301d1fe2300f9f35300a9f55b01a9f76302a9f96b03a9f30301aaf40300aa9a0640f9960a40f9"
  , "951a40f9822640f97f0202ebc009005440004039420400b11f840171e00300541f90017101090054"
  , "070080d2060080d27f0202eb8008005444004039420400b1851840f2a520c69ae70005aae4013837"
  , "470100b487070037e7fc41d3ff0000f1c01247fa09070054a07a67f8c00600b4bf7a27f8edffff17"
  , "822600f97f0202eb20060054e3ffff17c61c00b1df7000f103fdff542c000014e10302aa040080d2"
  , "030080d27f0201ebe004005420004039210400b1021840f24220c39a840002aac003383704040037"
  , "97fc41d35f0744ebc03257fa89030054a07a77f8400300b5812600f9992240f9e00314aae10313aa"
  , "03ffff97f80300aa780200b4e00314aae10317aae20319aae30313aa29ffff97a00100b41f0b00f1"
  , "c0000054b97a37f8822640f97f0202ebe0000054b9ffff17200080d205000014631c00b17f7000f1"
  , "23fbff54000080d2f35340a9f55b41a9f76342a9f96b43a9fe2340f9ff430191c0035fd6ff0301d1"
  , "fe1b00f9f31700f9f30304aabf0002f103100054010001ab440003abe41300f9e20f00f9e10700f9"
  , "e30b00f9e50300f9e20313aa91fdff97800e00b4670240f9690640f9ea0400b1e42000b184f07df2"
  , "f0f47ed30a120091f0f47ed3082e009108f17df29000088b00420191e50340f9bf0000eb630c0054"
  , "a50000eba6fc44d3e30b40f9636c40f23001038b00820091df0000ebc630809a3f0106ebe20a0054"
  , "694201b17002048b044201919008078b0a120091080104abc0f07dd30b0d068ba50c06cba5f47ef2"
  , "600105abff0001f182000054e10740f9030080d213000014e10740f9030080d27002038b05420191"
  , "bf0000f9bf0400f9bf0800f9bf0c00f9bf1000f9bf1400f9bf1800f9bf1c00f9630001b1e50003eb"
  , "bf0001f162feff54ff0003ebc30000547002038b1f420139630400b1ff0003eb82ffff54df2000f1"
  , "82000054460300b4030080d214000014050080d2030d058b7f0000f97f0400f97f0800f97f0c00f9"
  , "7f1000f97f1400f97f1800f97f1c00f9a32000b1c50003ebbf2000f182000054df0003eb88000054"
  , "07000014e50303aaefffff171f7923f8630400b1df0003eba8ffff54660a00f9690e00f9641200f9"
  , "6a1600f9681a00f9601e00f96b2200f9e00301aae10313aaddfdff97e00000b4e20f40f9622600f9"
  , "e00313aae11340f922ffff970a000014000080d208000014000080d206000014000080d204000014"
  , "000080d202000014000080d2f31740f9fe1b40f9ff030191c0035fd6"
  ]

/-- Exact ABI matching `LeanQbe.T.{Amd64,Arm64}.NativeBridge.lratAbi`. -/
def lratAbi : Array Arg :=
  #[.ptr 0, .len 0, .ptr 1, .len 1, .ptr 2, .len 2]

/-- Verified `lrat_check_bytes` image descriptor for the given target architecture. -/
def lratImageDesc : Arch → ImageDesc
  | .x86_64 => ImageDesc.ofHex .x86_64 lratX64Hex [("lrat_check_bytes", 2512)]
  | .aarch64 => ImageDesc.ofHex .aarch64 lratArm64Hex [("lrat_check_bytes", 2436)]

/-- Verified `lrat_check_bytes` procedure descriptor (default 512 B scratch work buffer). -/
def lratProcDesc (arch : Arch) : ProcDesc where
  image := lratImageDesc arch
  entry := "lrat_check_bytes"
  abi := lratAbi
  defaultWork := #[512]

/-- Non-vacuity DIMACS input (`p cnf 1 2\n1 0\n-1 0\n`), matching `nvDimacsBytes`. -/
private def nvDimacs : ByteArray :=
  hexDecode "7020636e66203120320a3120300a2d3120300a"

/-- Accepting binary LRAT proof for `nvDimacs`, matching `nvLratAcceptBytes`. -/
private def nvAccept : ByteArray :=
  hexDecode "610602000200640200610800060400"

/-- Rejecting binary LRAT proof for `nvDimacs`, matching `nvLratRejectBytes`. -/
private def nvReject : ByteArray :=
  hexDecode "6106000200"

private def testHexAndDescriptors : IO Unit := do
  -- Roundtrip across all 256 byte values
  let all256 := ByteArray.mk ((Array.range 256).map fun n => UInt8.ofNat n)
  let enc := hexEncode all256
  assertTrue "hexEncode length == 512" (enc.length == 512)
  assertTrue "hexDecode? roundtrip all 256 bytes" (hexDecode? enc == some all256)
  assertTrue "hexDecode roundtrip all 256 bytes" (hexDecode enc == all256)
  assertTrue "hexDecode? uppercase accepted"
    (hexDecode? "DEADBEEF00ff" == some (ByteArray.mk #[0xde, 0xad, 0xbe, 0xef, 0x00, 0xff]))
  assertTrue "hexDecode? empty" (hexDecode? "" == some ByteArray.empty)
  assertTrue "hexDecode? rejects odd length" ((hexDecode? "abc").isNone)
  assertTrue "hexDecode? rejects non-hex" ((hexDecode? "0g").isNone)
  assertTrue "hexDecode fallback empty" (hexDecode "xyz" == ByteArray.empty)

  -- Check both embedded LeanQbe LRAT images match exact expected size, entry, and FNV-1a-64 hash
  let xImg := lratImageDesc .x86_64
  assertTrue "x64 lrat checkValid" xImg.checkValid
  assertTrue "x64 lrat text.size == 3068" (xImg.text.size == 3068)
  assertTrue "x64 lrat entry? == some 2512" (xImg.entry? "lrat_check_bytes" == some 2512)
  assertTrue "x64 lrat fnv1a64 parity" (fnv1a64 xImg.text == 0x689b5b864829e42e)

  let aImg := lratImageDesc .aarch64
  assertTrue "arm64 lrat checkValid" aImg.checkValid
  assertTrue "arm64 lrat text.size == 2988" (aImg.text.size == 2988)
  assertTrue "arm64 lrat entry? == some 2436" (aImg.entry? "lrat_check_bytes" == some 2436)
  assertTrue "arm64 lrat fnv1a64 parity" (fnv1a64 aImg.text == 0x59142c21877eabc4)

  -- Invalid image descriptors rejected by checkValid / ofHex?
  assertTrue "ofHex? rejects bad hex" ((ImageDesc.ofHex? .x86_64 "zz" []).isNone)
  assertTrue "empty text invalid" (!(ImageDesc.ofHex .x86_64 "" []).checkValid)
  assertTrue "oob entry invalid" (!(ImageDesc.ofHex .x86_64 "c3" [("f", 1)]).checkValid)
  assertTrue "dup entry invalid"
    (!(ImageDesc.ofHex .x86_64 "c3c3" [("f", 0), ("f", 1)]).checkValid)
  assertTrue "abiWellFormed accepts 3 bufs" (abiWellFormed lratAbi 3)
  assertTrue "abiWellFormed rejects 2 bufs" (!abiWellFormed lratAbi 2)
  assertTrue "abiWellFormed rejects 7 args"
    (!abiWellFormed #[.imm 0, .imm 1, .imm 2, .imm 3, .imm 4, .imm 5, .imm 6] 0)
  let bufs := mkCallBufs #[nvDimacs, nvAccept] #[512]
  assertTrue "mkCallBufs count == 3" (bufs.size == 3)
  assertTrue "mkCallBufs work zeros == 512" (bufs[2]!.size == 512 && bufs[2]!.init.isEmpty)

private def testLiveVerifiedLrat (arch : Arch) : IO Unit := do
  -- Error paths on ImageDesc / LoadedImage / LoadedProc
  expectIOError "load_invalid_empty" "invalid code image"
    (ImageDesc.ofHex arch "" []).load
  expectIOError "load_invalid_oob_entry" "invalid code image"
    (ImageDesc.ofHex arch "c3" [("f", 1)]).load
  let li ← (lratImageDesc arch).load
  expectIOError "missing_entry" "not found"
    (li.runEntry "nonexistent" #[] #[])
  expectIOError "proc_missing_entry" "not found"
    ({ image := lratImageDesc arch, entry := "missing", abi := lratAbi } : ProcDesc).load

  -- Load LeanQbe-compiled lrat_check_bytes once and run multiple inputs
  let lp ← (lratProcDesc arch).load
  expectIOError "abi_missing_work_buf" "out-of-range buffer"
    (lp.run #[nvDimacs, nvAccept] #[])

  -- 1. Accepting LRAT proof -> rc == 1, input buffers preserved
  let rAccept ← lp.run #[nvDimacs, nvAccept] #[512]
    #[(0, 0, nvDimacs.size), (1, 0, nvAccept.size)]
  assertTrue s!"lrat_check_bytes accept rc == 1 (got {rAccept.rc})" (rAccept.rc == 1)
  assertTrue "dimacs buffer untouched" (rAccept.outputs[0]! == nvDimacs)
  assertTrue "accept proof buffer untouched" (rAccept.outputs[1]! == nvAccept)

  -- 2. Rejecting LRAT proof -> rc == 0
  let rcReject ← lp.runRc #[nvDimacs, nvReject] #[512]
  assertTrue s!"lrat_check_bytes reject rc == 0 (got {rcReject})" (rcReject == 0)

  -- 3. Malformed DIMACS input -> rc == 0
  let badDimacs := "not a cnf".toUTF8
  let rcBad ← lp.runRc #[badDimacs, nvAccept] #[512]
  assertTrue s!"lrat_check_bytes bad DIMACS rc == 0 (got {rcBad})" (rcBad == 0)

  -- 4. One-shot `runNative` convenience helper matches `LoadedProc`
  let rOnceAccept ← runNative (lratImageDesc arch) "lrat_check_bytes" lratAbi
    #[nvDimacs, nvAccept] #[512]
  assertTrue s!"runNative accept rc == 1 (got {rOnceAccept.rc})" (rOnceAccept.rc == 1)
  let rOnceReject ← runNative (lratImageDesc arch) "lrat_check_bytes" lratAbi
    #[nvDimacs, nvReject] #[512]
  assertTrue s!"runNative reject rc == 0 (got {rOnceReject.rc})" (rOnceReject.rc == 0)

/-- Run all `NativeRun` portable checks and live LeanQbe-compiled `lrat_check_bytes` tests. -/
def runAll : IO Unit := do
  testHexAndDescriptors
  if System.Platform.isOSX then
    IO.println "[VerifiedKernelTest] macOS unsupported host; portable NativeRun unit tests: PASS"
    return
  let some arch := hostArch?
    | throw (IO.userError s!"unsupported host target: {System.Platform.target}")
  testLiveVerifiedLrat arch
  IO.println s!"[VerifiedKernelTest] arch={repr arch} lrat_check_bytes (accept=1, reject=0): PASS"

end Test.VerifiedKernelTest

end
