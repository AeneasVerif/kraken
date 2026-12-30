//! Production `#![no_std]` FIPS 203 ML-KEM-768 Server `Encaps` crate for Baochip-1x
//! (`X25519MLKEM768`, TLS 1.3 NamedGroup `0x11EC`).
//!
//! ## Architecture
//! - [`blobs`]: SHA-256-pinned hardened 3-core `2K+1P` BIO firmware images (`baoweb_2k1p_768_c{0,1,2}.bin`,
//!   0 `x19`/FIFO3 encodings, bounds-checked dispatch, 0 `BLEP-001` errata, 0 BIO DMA, `<= 3,964 / 4,096 B`
//!   SRAM/core; Core 3 completely untouched for persistent GHASH).
//! - `keccak` (gated behind `#[cfg(any(test, feature = "sw-fallback"))]`): Compact 64-bit FIPS 202
//!   Keccak-f[1600] (`SHA3-256`, `SHA3-512`, `SHAKE128`, `SHAKE256`, `PRF_2`) with `Zeroize`.
//! - `sw_encaps` (gated behind `#[cfg(any(test, feature = "sw-fallback"))]`): Zero-allocation,
//!   constant-time pure-SW FIPS 203 ML-KEM-768 `Encaps`, volatile-zeroizing all secret temporaries
//!   via RAII.
//! - [`validate_ek`]: Always-compiled constant-time FIPS 203 §7.2 `ek` modulus validation (`< 3329`).
//! - [`bio3_driver`]: Production 3-core `2K+1P` BIO-BDMA driver (`Bio3Mlkem768Driver`) with ZERO
//!   host Keccak, strictly preserving Core 3 GHASH, enforcing `MLKEM-17-C01` causal split-final-word
//!   bidirectional FIFO turnaround, `BLEP-002`, `BLEP-003`, `NEON29-H01`, `MED-03` PC-stability
//!   halt, and `XAUD-04-04` CDC pacing.

#![no_std]
#![deny(unsafe_op_in_unsafe_fn)]

pub mod bio3_driver;
pub mod blobs;
#[cfg(any(test, feature = "sw-fallback"))]
pub mod keccak;
#[cfg(any(test, feature = "sw-fallback"))]
pub mod sw_encaps;

/// ML-KEM-768 module rank `k = 3`.
pub const MLKEM768_K: usize = 3;
/// ML-KEM polynomial degree `n = 256`.
pub const MLKEM768_N: usize = 256;
/// ML-KEM prime modulus `q = 3329`.
pub const MLKEM768_Q: u16 = 3329;
/// ML-KEM-768 encapsulation key byte length (`384 * 3 + 32 = 1,184 B`).
pub const MLKEM768_EK_LEN: usize = 1184;
/// ML-KEM-768 ciphertext byte length (`32 * (10 * 3 + 4) = 1,088 B`).
pub const MLKEM768_CT_LEN: usize = 1088;
/// ML-KEM-768 shared secret byte length (`32 B`).
pub const MLKEM768_SS_LEN: usize = 32;
/// ML-KEM-768 encapsulation randomness seed `m` byte length (`32 B`).
pub const MLKEM768_SEED_LEN: usize = 32;

/// Error type for ML-KEM-768 encapsulation operations.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum MlkemError {
    /// Encapsulation key `ek` failed FIPS 203 §7.2 length (`!= 1,184 B`) or modulus (`>= 3329`) check.
    InvalidEncapKey,
    /// BIO-BDMA hardware reported an unexpected trap, IMEM readback mismatch, bad `SFR_CFGINFO`, or `BLEP-002` violation.
    HardwareFault,
    /// BIO-BDMA FIFO, barrier, or CDC settle poll exceeded its bounded iteration limit.
    HardwareTimeout,
    /// Unexpected internal invariant failure (e.g., buffer too small).
    InternalError,
}

/// FIPS 203 §7.2 ML-KEM-768 encapsulation key validation (length == 1,184 B AND all 768
/// 12-bit coefficients strictly `< 3329`, checked in constant time without early exit).
pub fn validate_ek(ek: &[u8]) -> Result<(), MlkemError> {
    if ek.len() != MLKEM768_EK_LEN {
        return Err(MlkemError::InvalidEncapKey);
    }
    let mut all_lt = u32::MAX;
    let mut off = 0usize;
    while off < 384 * MLKEM768_K {
        let b0 = ek[off] as u32;
        let b1 = ek[off + 1] as u32;
        let b2 = ek[off + 2] as u32;
        let c0 = b0 | ((b1 & 0x0F) << 8);
        let c1 = (b1 >> 4) | (b2 << 4);
        // For c in 0..4096: (c - 3329) has sign bit 1 iff c < 3329.
        all_lt &= c0.wrapping_sub(MLKEM768_Q as u32);
        all_lt &= c1.wrapping_sub(MLKEM768_Q as u32);
        off += 3;
    }
    if (all_lt >> 31) != 1 {
        return Err(MlkemError::InvalidEncapKey);
    }
    Ok(())
}

pub use bio3_driver::Bio3Mlkem768Driver;
#[cfg(test)]
pub use sw_encaps::encaps_sw;
#[cfg(any(test, feature = "sw-fallback"))]
pub use sw_encaps::mlkem768_encaps_sw;

#[cfg(test)]
mod tests {
    extern crate std;
    use std::fs;
    use std::path::PathBuf;
    use std::process::Command;
    use std::string::String;
    use std::vec::Vec;

    use super::*;

    // Hermetic official FIPS 203 ML-KEM-768 KAT Vector #1 (primary Encaps_internal KAT, `MLKEM-17-L02`).
    const KAT1_EK_HEX: &str = "\
27473750e18c6c81295db9b264a5c3001755f1b957dffb193297be8d8485bac3\
912ca0046d69c41610013c1193a68b755618153d827db3674bd5d814ddcc02ca\
102fd06a15e2a70b1776775c19c935195a460100630c5580723746493e4d1aaf\
ea8b510f9955db51a7710450edb95db8d9c4392277bcf80ded9a293a4cac37cc\
788e07161da67a3070148a1b20c0788ef1645dffb5af82d16295d5776230c14d\
9bb93f07536ee9aa23b64b148815a28941342b24f75a73aa4832330c5ae9333a\
24208e89b9745e2115b0900d924c1ce587b9bb1a264f00969e0b24cae1373b97\
c831b894cb583d047707a39760487300cbdabdbb0cb4363c7916530f125612a8\
0ca80ff7b35e4a1992e1b1f982a8a3178096a8acdd647a6e890af649a9de9cc3\
bcf9ab5eb39a2cb2a2a651a0e8b215f30abe154b7aa81c3d22b82864ac4ffa61\
89993a6dd0733d05996f5610aac7231f6e359856dc340d53cb4747cae1b99034\
425a6f210f3571aff2c38b5fbb16aec191134775d0cb81782cb108c8cbbaf654\
2a8178d4509bed9a2ef4b5c10a704fdbf117fb462c02d9cd85c5c368807bf2a3\
42860a481c0ccd72415172e7161f618f45f3170c980ec8275aabbc9952283a3c\
924bfd94b428bc51f3c06a1a9865f0a7afc414cf5b423896b83be2210ac3bab9\
4f3399dae00788726886a245d7095ee1157af9a7c47f5c3e21f89dda9c807ac8\
b8648b464fdb2b821c01dbd7accb0b47d41311a19b3216684d54c5b67388274e\
719674059863a91701e03aba646ae7731f7b3c3417ba2e36253853d57fe4db3c\
6f976e8bacc8ed70aa5179207cc76aa73513aab8adf2616334111d0a6a971726\
5c50a1a10566523b1747bc6189c7eb64159cc32a79baeeb96caa319f38a48c86\
40b345b28c7dfc292a545b35b4b2fa85901f1b884aa162f8e81e8c718d802a22\
002342bb841bea77821be069d797c698292d010170902ac319d60995f38eb470\
9355ca9babac4180a388c2aba047a083b4508d3c10af70d198ed38b4c3a05815\
179db41438936ab3d44788531c21db663024a4895ea1bf1eb27890064a12b786\
640871d6ba0644630c82da64738860e18c145b579090acc26344a75680cd7ad8\
67a1390761696e9beac80fa048a968691bebb9e121692627a2a2d95cbe89cd29\
37c2f2d6089b476e4673b3f38c06f5092f037910ca142b77d7a741ab3929717b\
961a3a1cd52a72143f9d4256f64551e2ac47c7f5799846cc3045525d4aa28b60\
1e0302ae8541c9cf19ab76bb14146a786fa2be153056e0461ad7218d27126a84\
c794fac64349412b3c4c6fd1fa28ff870445566417b43b20c606984017075b25\
b0e0644e9a80fc8647399322d9e020638cc0d352a380e3b23a6a6b67327dca53\
ba1907596b1ab83cc1372b449613baa3b8397a40a00aa162cd86488744752ce8\
dab2907ac9a4d65f505a607b964b1d73791d0a0f0d47b66a356247801f843923\
8ada3fcd5964e5acaf73178675253cc937224011c449c000e8e10dc0957901b3\
543a693d069b2593eb7daf183123343f785a8d8efa596bfc9b98919f07f29339\
cc693e775311f449e87bcbdb682927aacdf3a1bfe57510542ac05e186aae49c5\
4c3eaf5d57ac57ed2ebd59e2492cd83d2c0939de5b1ca132f78fe12b9638b014";

    const KAT1_M_HEX: &str =
        "a08efe56a38480bcd268183cf81fd40c2bcd29fb538ae812e29410e9da348f4c";

    const KAT1_CT_HEX: &str = "\
d3771779978c58e624750e08f26f3a865f2920b2b35484539a2a7684304fcba2\
9d2c7f6fa48daba9cef17827ca04a599708feca3d81217d22ed6e27867bf8949\
a7c0532ce9cb38bc94954c38ca52b9e2c023e51f335576b471ecefd20c71ffad\
12fc6abdd8e2d0d0deda5c642aeed2a3a537932abc5d23b302451a1febd087b3\
52cf73d5d88d8e13f9410bf16ddc044858a25a800618b2e81e3f77139931c614\
b009f491ff7d54b3cd977c829252c1b7225714d1b5a99ad5504d973a6f13101e\
d5864e450110c8e55368f2fa26d3a5e5dffec20d8ce046605fc72eed417f6c8f\
ff22f775bfdbefd2aca737e78a1b556c47897e5cc545f462d0887b963c49ac21\
ead86c5b65c46010a53e56a6610b21893b1c6db21595f8425e4a74a8302e212a\
f76acfd1a90007f5e720a7e73b818d9ee0274ff5e14a1f5b73befa28a31669e5\
582a3faa4477e3a89ffd932e8a53364e35ecbf8edd026269c8ef4990642c9ff0\
19bee95ed3fa09f2d947742373402f7af19ff6bc2b8aa4a6e19450538f3fe647\
825bf002f1b5dbb2772ef79f264e6248dc179a02d58fb4360778913d2fba8734\
4de5d82b08d338d3a15744fcaad62b9f473cc941bcddf5add629ff3100a739ee\
ace9914c4c5ab784cb0d01b05c6d85a84aefbf93a452d4fdfcc47eb172bc55df\
6a05b33a04eac36087840f07c55ead29ba2e05e9fe35ee7f6f73137680e13205\
8d6a0a4b187922080c8f5c484994a0997c2b843a81276d23085f8b0b73060aca\
7cffb5df5ab5ad543d7fa6015824f3cbdbfc972a393ac0ba7138314652a6ccec\
d44a0404979a3a5be545cde175b428760e74e77bedb2e595f0bf6523bd4e31a8\
c40cce3ec86530b21796e8dcd9d4de57cb8bd19774ce801fa84a4424a075f459\
97d38a6f4a58ca936320ee81c09ec10427338be2f50c11ce63049c7d7a38f310\
c4a0718d2ec69854558cf243c47c85f0dbb8b26bde74910f05f20b90756b1115\
9a897c44d7c4ceb26b2926e72c09f9e3f0af60c81164da0345ef3ac61ec4e14b\
82a97708dbfe33a569592e9ee3aa5a3dc9d380b5bd28758028ca6c3fae6188d3\
d9b9318a197b5ec107860c0dcac9d5f0d7ea50ba0ae748a1e0c53b5ddabd0435\
cb99b423d076e03eb6e6a369f73802db957399e286968737880d5ba03b46a9bd\
63cfae349d5f81d84f6b0758f2a0fbd6aa8e8e54d1be98595cc2318dce6f7439\
2d165b5be5e48e9756575c78e7f55147a8122051afcae79d67cf18c160b800d6\
5bddb70d996d4108fb727582fe336fcae5d31cd594ac0654d7c720493cfd3e78\
0654add4e93838baf0caba8316935e16b95f8917d9ab3680aec4d2fdd6025038\
27000b3e542fa16967929f193bbc9031cf0c97aa8162d9a9ea00a888f972e01c\
73dc9dea3e010b405e0fa1543aa91afa36a5fe7a2b7216de0771c5d0c3f3bc89\
90738d58033fd9bc3871d76141e80f28ee6882f4cf6b82d84db6b46f06ad3fd0\
391a641500b9530db4dfa4329c83df1f94c3fb6e8c63294ce626e3afe4e5aa94";

    const KAT1_SS_HEX: &str =
        "4e6d509c518a41891011983495172b430714a5b26fb0c0f5df05699deaa95150";

    // Hermetic official FIPS 203 ML-KEM-768 KAT Vector #2 (`interop_ossl_to_ref`, `MLKEM-17-L02`).
    const KAT2_EK_HEX: &str = "\
c5a5757b1ab6bf59b909c093c58939ec4cbf9e567fd72a825b630abb59500567\
5375146f43666fb6e4ccaa782dfcf426c93508c348170292a6ca05d09fa81a88\
d21270907c97815729587540b90eefb392a1d0a56858b3864a8c0ac08e84bb53\
14d67dd33bab39903046fcaa48907a5144426078c4a0807a8ce9496ddc70ba86\
91d06355d49b881f7424df677887e79a485157855466aaa169cc535c1e2c0364\
fa43db3c04792c1399d8b7800390f8774222e95fcf2cb50559ade3728d3b150b\
b22c8e27807c9803786a109567d3bd2c8027c3519146e803d9a4b83cd800c1f4\
acc448c963994b3f57240d34aa804b9a40684d9dfc1e2e94438c9655f3192f3f\
b07a263576d7f46f4da483d7076d6899046190b4471ac08e470c65e973040c37\
2d86b9508a351843b6da4b772123059dd533b7db831f40793a92149888171ec9\
81ba32cdf939b542f5c1e3466021363fa5477469731d4292534ce76b7a7c594b\
4624fbe20012a57f90a711fed0a3cefb3a1d2acec068c9634c39a92c9e9a375a\
7c187e92940c7ac7b685327708311b62b81cd6eb13b327671f210dc2179b3c64\
ca66068f481741491bbdb26507b51298d876a67bf4c2b92162ea9a4fa62123c8\
04a821721add9829a4a20876695fd91009dc79425298bcb7e58aa49375a4d746\
4f79050e14549ce1730c1842d8f424b5155b4dc4ccc9104ede0a23c581bcd5a0\
758d69b4550351ddc731468b0a8226217ed06d8d6063d8082aa86b7255b818b4\
599a1271cb50f74d656631ca19aec2152194063062e66d487aa59eda7887f2ab\
c5346d43a6077ae64e96b07adc06527887691ffb28d954238b28403820ad1de1\
8975336f65b43ac9a198e10515dda31edaf48ecc936cf4268035263098f23126\
9a0a6fd926957261c50670ac48cae2cbaeb08620644077aa4b1d6c9b39c39351\
5b2bc8766c147f80126e66b3290c07da9b72c2c510d0e7c7d12a5a12a0b611da\
2b1c20cf8e822b6665ba9fd03f18e769b83b07c2317acccb7df8345e44dbae61\
2ac42ee884e4e34b0f66638a74447226699377c033260807f1bad4898b9b2261\
f35583d1a15a47c65e8feb1fcb54956299179959a49eb212d8e008cdc0c81ea9\
20cc4081b59b092ffb52f8c80a4d7c0694d6b30e94befb0c823f2c5bbbd95c93\
148a6feb0252f868c80a81165880cfd93e2be45950d3a825a48cd5ccc7decb5a\
aecb3f8be34540a87389a2a7ae4877c8087d34d00f5f99c3345109e729a6e55c\
27ca36926689950d430f9dcbc4857c5062fc2c4c71708937989270079e9420ab\
901e5df41d9784ce19d8b75d1b54cf022b8bb25aba7496cc3ca99579ac86ebc5\
7aeb4f9ddaa7e75503e4b72c67b92eb22966a46100cda65c899acce38928a381\
7f13666f67f258808bcaf99b0420872d6b744333237a11bb3200f6ca1c262dfa\
bb03446061697b4306a31b9ef46fcb148fec5526f7b33fbaf6a2bd88b6ef5180\
7ca64eae54bab7a27452a7ac9ea0852ee28acc71518bbc2989c32f1c4b4017c8\
072f312fada2b42d9440ecf158ff4727852bab54b98ab75acf02b9cd45e60c7b\
311c14779eee2835bd22a1987c0c24b299a14752d46c91ae9c12c7812badc10f\
6195c981aea0873dd698c600864ee90894c8bec2b24b0417e753281e930025c6";

    const KAT2_M_HEX: &str =
        "718b7577cc640863d8b3c5b9bd9854082d0174ee1b42bb193780940a3dcfe0eb";

    const KAT2_CT_HEX: &str = "\
34f95bdd55dde6009d25bbd688a18737e36fdc91a34645c3af06671b58e1e430\
1b5cf601f48dc4cd279d9238456833d7188fd7fef23bd5043b11612f2d131388\
bc3106f2f533b41512554ad9e994e6ddd7a22e1a8190893257089f8a4fcc14dc\
0cde2551aabbdfb3e91b5b49732eb713a62bb1e099fc25c17b81f0c1fba30480\
ad430fef59212d27489068fcb938e722e76c36ff7cee5be7dffc5c211f5d7885\
2c80c6645e04febc2f442ed9db4a6610c8830cace5f9aa2db0d913e6368df168\
f7ca830706b13d026482c9ec9aa9f784433b46460d0fbb5ff97e9efe880e0bd5\
6e8d3133b28a1b81de8ad05c00ea2f520664a6abb943f4cc7f9c2e61df0a9c02\
67fd888614649f6b7c01c854affb9e1b11fd81337abf20ba62efab0d90782493\
988174b32c9eeec89848dd7a216e690fb6ee8d20001e35ac431dfd737daa32fe\
f690e7da48d6c1aa8d1b776324f6ad494dedcbda50de59b7f9bf997eb7ba91d8\
69469f73a523970483d771bca278eeffe2a0d425ce58bf9f06c3b52d960323ac\
840a61c397731e7cb5f729fb0146adfb8eb28a22626ed2ca5c4a40633488029d\
2bf36e0813efdc25da2e4dc0ab66e70c76ef39ef6e95a937de4017e9aad1f4df\
a5b8eb570149bc7fbcc0167192e4e8b00c2f3a014fa1c2a0a624343d9340c1fb\
f4980fa5ab3f3cd4ed057a0e0c48c085877c71077451e9b71ca2878b7d42f3f4\
673f09d9525eaa0deaf202a9be707a5b7af29dbcfe96d5b4002bff97fbd27e2e\
4964dce36e55538d669ba387a42582e5ff981f66e04036686a03ca8f9a8b324e\
f9a32a0deded71905ce698d6824ddddc524bcb8a8f3472105c1caa1a37e6458d\
4b6c0997a52cbdde47ce3de5254df5cd97a27a8edd19962589713a44ae706d18\
674372f3d955cd29dc05706bdd3eaa0910580a8a9aa2c2b633366037b4e8a404\
c40506535c68bea3b79d1b3c8446f620086089651f98376d6dda511eb0864a40\
0fa3e23b1edad9ae2f98ae8838ec328de99d4519966fae06b72bbc6401689627\
3112f009dd2a94931d177139f0448b66cf0eb937dc78907ce50c6985bb134472\
76209faed1da9fc0cf46764c54f8beaceb028378d9232657811667e8a1d91cc3\
e33deec3bef44926679baa77ed8d650b2e11c3e25f804eba44d9e3db178164c6\
f24ccb4aaa6dc6dc97fc33816181ae6df9fe3b70c11dd6e1605ec2022be6c67e\
3a61cb266b40474da25a543ea6e5d28751c7027d848cdbf9e640036392d5d182\
3fbfb2c0262488b863647a2f46af16453a734a62644986b79f5e4a07f99ea750\
e347612ad9a88f32a4d20bd600b2ce7c8787a14aaf72fa33d8626c22459f418f\
c9ead52e88bf8d20a832fc3f25ccdcef6bcc70c7a122eaccb936e1bfd442e26b\
8a827963bcb23a3d4e0f8bf39aa50f28b603502157fa0c06284f2528c3c63c26\
b31dd73f9e9f5362605114f81481deac6965aeda79f0d28f893ac86883c286c6\
5087cd048d7b56f49cbee5fe603857ace715328070ae23caf89638f4cc881e43";

    const KAT2_SS_HEX: &str =
        "48085bca6de8e5fa8933a057ce75558f561551684b22e40f4c0aedd997f37720";

    fn hex_decode(s: &str) -> Vec<u8> {
        assert_eq!(s.len() % 2, 0);
        let b = s.as_bytes();
        let mut out = Vec::with_capacity(s.len() / 2);
        for i in 0..(s.len() / 2) {
            let hi = (b[2 * i] as char).to_digit(16).unwrap() as u8;
            let lo = (b[2 * i + 1] as char).to_digit(16).unwrap() as u8;
            out.push((hi << 4) | lo);
        }
        out
    }

    /// Hermetic official FIPS 203 ML-KEM-768 KAT vectors (both primary deterministic vector AND
    /// `interop_ossl_to_ref` vector — bit-exact 1,088 B `ct` & 32 B `ss`, zero external files!).
    #[test]
    fn fips203_mlkem768_official_kat_vectors() {
        // Vector 1: primary FIPS 203 ML-KEM-768 Encaps_internal KAT
        let ek = hex_decode(KAT1_EK_HEX);
        let m: [u8; 32] = hex_decode(KAT1_M_HEX).try_into().unwrap();
        let expected_ct = hex_decode(KAT1_CT_HEX);
        let expected_ss = hex_decode(KAT1_SS_HEX);

        let (ct, ss) = encaps_sw(&ek, &m).expect("KAT #1 encaps_sw");
        assert_eq!(ct.as_slice(), expected_ct.as_slice(), "KAT #1 ct mismatch");
        assert_eq!(ss.as_slice(), expected_ss.as_slice(), "KAT #1 ss mismatch");

        // Vector 2: interop_ossl_to_ref ML-KEM-768 vector
        let ek2 = hex_decode(KAT2_EK_HEX);
        let m2: [u8; 32] = hex_decode(KAT2_M_HEX).try_into().unwrap();
        let expected_ct2 = hex_decode(KAT2_CT_HEX);
        let expected_ss2 = hex_decode(KAT2_SS_HEX);

        let (ct2, ss2) = encaps_sw(&ek2, &m2).expect("KAT #2 encaps_sw");
        assert_eq!(ct2.as_slice(), expected_ct2.as_slice(), "KAT #2 ct mismatch");
        assert_eq!(ss2.as_slice(), expected_ss2.as_slice(), "KAT #2 ss mismatch");
    }

    fn parse_openssl_pub_ek(text: &str) -> Vec<u8> {
        let mut in_pub = false;
        let mut hex_str = String::new();
        for line in text.lines() {
            let trimmed = line.trim();
            if !line.starts_with(' ') {
                in_pub = trimmed == "pub:" || trimmed == "ek:";
            } else if in_pub && line.starts_with("    ") {
                for ch in trimmed.chars() {
                    if ch != ':' && !ch.is_whitespace() {
                        hex_str.push(ch);
                    }
                }
            }
        }
        hex_decode(&hex_str)
    }

    /// Real OpenSSL 3.6.5 live interop test across 5 fresh random ML-KEM-768 keys:
    /// `openssl genpkey -algorithm ML-KEM-768` -> Rust `mlkem768_encaps_sw` -> `openssl pkeyutl -decap`
    /// verifying 100% bit-exact 32-byte shared secret on every key!
    #[test]
    fn openssl_365_live_mlkem768_interop() {
        let ver = Command::new("openssl")
            .arg("version")
            .output()
            .expect("openssl must be installed");
        assert!(ver.status.success());

        let td = std::env::temp_dir().join(std::format!(
            "bao1x_mlkem768_ossl_{}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&td);
        fs::create_dir_all(&td).unwrap();

        for trial in 0u8..5 {
            let priv_pem = td.join(std::format!("priv_{trial}.pem"));
            let pub_pem = td.join(std::format!("pub_{trial}.pem"));
            let ct_bin = td.join(std::format!("ct_{trial}.bin"));
            let dec_bin = td.join(std::format!("dec_{trial}.bin"));

            assert!(
                Command::new("openssl")
                    .args(["genpkey", "-algorithm", "ML-KEM-768", "-out"])
                    .arg(&priv_pem)
                    .status()
                    .unwrap()
                    .success()
            );
            assert!(
                Command::new("openssl")
                    .args(["pkey", "-in"])
                    .arg(&priv_pem)
                    .args(["-pubout", "-out"])
                    .arg(&pub_pem)
                    .status()
                    .unwrap()
                    .success()
            );
            let pub_out = Command::new("openssl")
                .args(["pkey", "-pubin", "-in"])
                .arg(&pub_pem)
                .args(["-text", "-noout"])
                .output()
                .unwrap();
            assert!(pub_out.status.success());
            let ek = parse_openssl_pub_ek(std::str::from_utf8(&pub_out.stdout).unwrap());
            assert_eq!(ek.len(), MLKEM768_EK_LEN);

            // Deterministic per-trial encapsulation seed m
            let mut m_input = [0u8; 32];
            m_input[0] = trial;
            m_input[31] = 0xA5 ^ trial;
            let m = keccak::sha3_256(&m_input);

            let mut ct = [0u8; MLKEM768_CT_LEN];
            let mut ss = [0u8; MLKEM768_SS_LEN];
            mlkem768_encaps_sw(&ek, &m, &mut ct, &mut ss).unwrap();

            fs::write(&ct_bin, &ct).unwrap();
            assert!(
                Command::new("openssl")
                    .args(["pkeyutl", "-decap", "-inkey"])
                    .arg(&priv_pem)
                    .arg("-in")
                    .arg(&ct_bin)
                    .arg("-out")
                    .arg(&dec_bin)
                    .status()
                    .unwrap()
                    .success()
            );
            let ossl_ss = fs::read(&dec_bin).unwrap();
            assert_eq!(
                ossl_ss.as_slice(),
                ss.as_slice(),
                "OpenSSL 3.6.5 decap shared secret mismatch on trial {trial}"
            );
        }

        let _ = fs::remove_dir_all(&td);
    }

    fn locate_bio_sim() -> Option<PathBuf> {
        if let Ok(p) = std::env::var("BAO_BIO_SIM") {
            let pb = PathBuf::from(p);
            if pb.exists() {
                return Some(pb);
            }
        }
        // Fallback: check if `bio_sim` is on PATH.
        if let Ok(path_var) = std::env::var("PATH") {
            for dir in std::env::split_paths(&path_var) {
                let cand = dir.join("bio_sim");
                if cand.is_file() {
                    return Some(cand);
                }
            }
        }
        None
    }

    /// Run TWO back-to-back Neon #31 1-continuous-session 3-core `2K+1P` ML-KEM-768 encapsulations
    /// on live Verilated RTL `bio_sim` (`baoweb_2k1p_768_c{0,1,2}.bin`, ZERO Host Keccak, Core 3 /
    /// `FIFO3` 100% untouched):
    /// - Op 1 (cold): loads `IMEM0..2`, runs full `2K+1P` on `(ek1, m1)`, executes `.L_cmd_halt`.
    /// - Warm transition (ZERO `load` commands!): halts Cores `0..2` (`sfr_ctrl = 0`), scrubs ONLY
    ///   the stack tails `[bin.len()..4096]` on `IMEM0..2`, checks word 0 of `IMEM0..2`, clears
    ///   `FIFO0..2` & `ev[0..5]`, and restarts Cores `0..2` from `PC = 0` (`RESTART[2:0]`).
    /// - Op 2 (warm): runs full `2K+1P` on `(ek2, m2)` directly from warm `IMEM0..2`!
    fn run_verilated_2k1p_cold_then_warm(
        bio_sim: &std::path::Path,
        ek1: &[u8],
        m1: &[u8; 32],
        ek2: &[u8],
        m2: &[u8; 32],
    ) -> (
        ([u8; MLKEM768_CT_LEN], [u8; MLKEM768_SS_LEN]),
        ([u8; MLKEM768_CT_LEN], [u8; MLKEM768_SS_LEN]),
    ) {
        use bio3_driver::opcodes::*;

        validate_ek(ek1).expect("ek1 must pass CT validate_ek");
        validate_ek(ek2).expect("ek2 must pass CT validate_ek");

        let td = std::env::temp_dir().join(std::format!(
            "bao1x_mlkem768_2k1p_biosim_warm_{}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&td);
        fs::create_dir_all(&td).unwrap();

        let mut bin_paths = Vec::new();
        for (c, &bin) in blobs::BAOWEB_2K1P_768_BINS.iter().enumerate() {
            let p = td.join(std::format!("c{c}.bin"));
            fs::write(&p, bin).unwrap();
            bin_paths.push(p);
        }

        let b2w = |bytes: &[u8]| -> Vec<u32> {
            let mut out = Vec::with_capacity((bytes.len() + 3) / 4);
            let mut i = 0;
            while i < bytes.len() {
                let b0 = bytes[i];
                let b1 = if i + 1 < bytes.len() { bytes[i + 1] } else { 0 };
                let b2 = if i + 2 < bytes.len() { bytes[i + 2] } else { 0 };
                let b3 = if i + 3 < bytes.len() { bytes[i + 3] } else { 0 };
                out.push(u32::from_le_bytes([b0, b1, b2, b3]));
                i += 4;
            }
            out
        };

        let run_sim = |cmds: &[String]| -> ([Vec<u32>; 4], String) {
            let cfg = std::format!("{{\"fclk_mhz\":700,\"commands\":[{}]}}", cmds.join(","));
            let cfg_path = td.join("sim.json");
            fs::write(&cfg_path, cfg).unwrap();
            let out = Command::new(bio_sim).arg(&cfg_path).output().expect("run bio_sim");
            assert!(
                out.status.success(),
                "bio_sim failed: {}",
                String::from_utf8_lossy(&out.stderr)
            );
            let stdout = String::from_utf8_lossy(&out.stdout).into_owned();
            let mut reads: [Vec<u32>; 4] = [Vec::new(), Vec::new(), Vec::new(), Vec::new()];
            let mut cur_bank: Option<usize> = None;
            for line in stdout.lines() {
                if let Some(rest) = line.strip_prefix("[fifo_read] bank ") {
                    let b: usize = rest.split_whitespace().next().unwrap().parse().unwrap();
                    cur_bank = if b < 4 { Some(b) } else { None };
                } else if line.starts_with("[fifo_read]") {
                    if let Some(eq_idx) = line.find("= 0x") {
                        if let Some(b) = cur_bank {
                            let hex_part = &line[eq_idx + 4..];
                            let tok = hex_part.split_whitespace().next().unwrap();
                            reads[b].push(u32::from_str_radix(tok, 16).unwrap());
                        }
                    }
                }
            }
            assert!(reads[3].is_empty(), "FIFO3 must have 0 reads!");
            (reads, stdout)
        };

        let init_cmds = || -> Vec<String> {
            let mut cmds = Vec::new();
            cmds.push(String::from("{\"cmd\":\"poke\",\"name\":\"sfr_config\",\"value\":\"0x300\"}"));
            for (c, p) in bin_paths.iter().enumerate() {
                cmds.push(std::format!("{{\"cmd\":\"load\",\"core\":{c},\"bin\":\"{}\"}}", p.display()));
            }
            cmds.push(String::from(
                "{\"cmd\":\"start\",\"cores\":[0,1,2],\"restart\":true,\"clkdiv_restart\":true}",
            ));
            for f in 0..3 {
                cmds.push(std::format!(
                    "{{\"cmd\":\"fifo_event\",\"fifo\":{f},\"slot\":0,\"level\":0,\"equal_to\":true}}"
                ));
            }
            cmds
        };

        // Warm restart transition matching `Bio3Mlkem768Driver`: halt Cores 0..2, peek all 173 gap
        // words `[bin.len() .. 4096 - stack_bytes]` to prove on live RTL they remain untouched (0),
        // scrub ONLY the exact 880 peak-stack words `[4096 - stack_bytes .. 4096]` on IMEM0..2,
        // verify word 0, clear FIFO0..2 & ev[0..5], and restart!
        let push_warm_restart = |cmds: &mut Vec<String>| {
            cmds.push(String::from("{\"cmd\":\"poke\",\"name\":\"sfr_ctrl\",\"value\":0}"));
            cmds.push(String::from("{\"cmd\":\"delay\",\"cycles\":200}"));
            for (c, &bin) in blobs::BAOWEB_2K1P_768_BINS.iter().enumerate() {
                let stack_start = 4096 - blobs::BAOWEB_2K1P_768_STACK_BYTES[c];
                let mut gap_off = bin.len();
                while gap_off < stack_start {
                    cmds.push(std::format!(
                        "{{\"cmd\":\"peek\",\"port\":\"imem{c}\",\"offset\":{gap_off}}}"
                    ));
                    gap_off += 4;
                }
                let mut off = stack_start;
                while off < 4096 {
                    cmds.push(std::format!(
                        "{{\"cmd\":\"poke\",\"port\":\"imem{c}\",\"offset\":{off},\"value\":0}}"
                    ));
                    off += 4;
                }
                cmds.push(std::format!("{{\"cmd\":\"peek\",\"port\":\"imem{c}\",\"offset\":0}}"));
            }
            cmds.push(String::from("{\"cmd\":\"poke\",\"name\":\"sfr_fifo_clr\",\"value\":7}"));
            cmds.push(String::from("{\"cmd\":\"poke\",\"name\":\"sfr_event_clr\",\"value\":63}"));
            cmds.push(String::from("{\"cmd\":\"delay\",\"cycles\":100}"));
            cmds.push(String::from(
                "{\"cmd\":\"start\",\"cores\":[0,1,2],\"restart\":true,\"clkdiv_restart\":true}",
            ));
        };

        let fw = |cmds: &mut Vec<String>, bank: usize, words: &[u32]| {
            let list: Vec<String> = words.iter().map(|x| std::format!("{x}")).collect();
            cmds.push(std::format!("{{\"cmd\":\"fifo_write\",\"bank\":{bank},\"data\":[{}]}}", list.join(",")));
        };
        let fr = |cmds: &mut Vec<String>, bank: usize, count: usize| {
            cmds.push(std::format!("{{\"cmd\":\"fifo_read\",\"bank\":{bank},\"count\":{count}}}"));
        };
        let run_cyc = |cmds: &mut Vec<String>, cyc: u64, stop: bool| {
            cmds.push(std::format!("{{\"cmd\":\"run\",\"cycles\":{cyc},\"stop_on_trap\":{stop}}}"));
        };
        let fw_stream = |cmds: &mut Vec<String>, bank: usize, words: &[u32], cyc_per_8w: u64| {
            for chunk in words.chunks(8) {
                fw(cmds, bank, chunk);
                if cyc_per_8w > 0 {
                    run_cyc(cmds, cyc_per_8w, false);
                }
            }
        };
        let fr_stream = |cmds: &mut Vec<String>, bank: usize, mut count: usize, cyc_per_8w: u64| {
            while count > 0 {
                let n = count.min(8);
                fr(cmds, bank, n);
                count -= n;
                if cyc_per_8w > 0 {
                    run_cyc(cmds, cyc_per_8w, false);
                }
            }
        };

        let push_k0_h_then_g = |cmds: &mut Vec<String>, m_w: &[u32], ek_w: &[u32]| {
            fw(cmds, 0, &[kcmd(KOP_H_THEN_G, 1184, 16)]);
            run_cyc(cmds, 900, false);
            fw(cmds, 0, m_w);
            run_cyc(cmds, 1_200, false);
            let mut pos = 0usize;
            while pos < ek_w.len() {
                let blk_rem = 34 - (pos % 34);
                let n = 8usize.min(blk_rem).min(ek_w.len() - pos);
                fw(cmds, 0, &ek_w[pos..pos + n]);
                pos += n;
                if pos % 34 == 0 {
                    run_cyc(cmds, 68_000, false);
                } else if pos < ek_w.len() {
                    run_cyc(cmds, 1_500, false);
                }
            }
            run_cyc(cmds, 155_000, false);
            fr_stream(cmds, 0, 16, 400);
        };

        let push_sample_ntt = |cmds: &mut Vec<String>,
                               bank: usize,
                               rho_w: &[u32],
                               row: u8,
                               col: u8,
                               read_host: bool| {
            fw(cmds, bank, &[kcmd(KOP_SAMPLE_NTT, 34, 128)]);
            run_cyc(cmds, 900, false);
            fw(cmds, bank, &rho_w[0..8]);
            run_cyc(cmds, 1_500, false);
            fw(cmds, bank, &[(row as u32) | ((col as u32) << 8)]);
            run_cyc(cmds, 310_000, false);
            if read_host {
                fr_stream(cmds, bank, 128, 300);
            }
        };

        let push_k0_explicit_prf = |cmds: &mut Vec<String>, r_seed: &[u32], nonce: u8| {
            fw(cmds, 0, &[kcmd(KOP_SHAKE256, 33, 32)]);
            run_cyc(cmds, 900, false);
            fw(cmds, 0, &r_seed[0..8]);
            run_cyc(cmds, 1_500, false);
            fw(cmds, 0, &[nonce as u32]);
            run_cyc(cmds, 72_000, false);
        };

        let push_probe = |cmds: &mut Vec<String>, ek: &[u8], m: &[u8; 32], check_idle_pcs: bool| {
            let rho_w = b2w(&ek[1152..1184]);
            let m_w = b2w(m);
            let ek_w = b2w(ek);
            push_k0_h_then_g(cmds, &m_w, &ek_w);
            push_sample_ntt(cmds, 1, &rho_w, 0, 0, true);
            push_sample_ntt(cmds, 1, &rho_w, 0, 1, true);
            push_sample_ntt(cmds, 1, &rho_w, 1, 2, true);
            for nonce in [0u32, 1, 2] {
                fw(cmds, 0, &[kcmd(KOP_SHAKE256, K_CACHED_SEED_FLAG | nonce, 32)]);
                run_cyc(cmds, 72_000, false);
                fw(cmds, 2, &[pcmd(PCMD_CBD, 1 | (1 << 2) | (0 << 4))]);
                run_cyc(cmds, 60_000, false);
                fw(cmds, 2, &[pcmd(PCMD_STORE, 1)]);
                run_cyc(cmds, 400, false);
                fr_stream(cmds, 2, 128, 300);
            }
            if check_idle_pcs {
                run_cyc(cmds, 500, false);
                cmds.push(String::from("{\"cmd\":\"peek\",\"name\":\"sfr_dbg0\"}"));
                cmds.push(String::from("{\"cmd\":\"peek\",\"name\":\"sfr_dbg1\"}"));
                cmds.push(String::from("{\"cmd\":\"peek\",\"name\":\"sfr_dbg2\"}"));
            }
            fw(cmds, 0, &[kcmd(KOP_HALT, 0, 0)]);
            fw(cmds, 1, &[kcmd(KOP_HALT, 0, 0)]);
            fw(cmds, 2, &[pcmd(PCMD_HALT, 0)]);
            run_cyc(cmds, 4_000, true);
        };

        // Combined Probe Pass (Op 1 cold -> warm stack-scrub restart -> Op 2 warm).
        let (probe1, probe2) = {
            let mut cmds = init_cmds();
            push_probe(&mut cmds, ek1, m1, true);
            push_warm_restart(&mut cmds);
            push_probe(&mut cmds, ek2, m2, false);
            let (reads, stdout) = run_sim(&cmds);
            assert!(
                stdout.contains("[peek] sfr @0x090 = 0x0000000c"),
                "K0 idle PC mismatch in stdout:\n{stdout}"
            );
            assert!(
                stdout.contains("[peek] sfr @0x094 = 0x0000000c"),
                "K1 idle PC mismatch in stdout:\n{stdout}"
            );
            assert!(
                stdout.contains("[peek] sfr @0x098 = 0x00000020"),
                "P idle PC mismatch in stdout:\n{stdout}"
            );
            for (c, &bin) in blobs::BAOWEB_2K1P_768_BINS.iter().enumerate() {
                let w0 = u32::from_le_bytes([bin[0], bin[1], bin[2], bin[3]]);
                let needle = std::format!("[peek] imem{c} @0x000 = 0x{w0:08x}");
                assert!(
                    stdout.contains(&needle),
                    "Warm IMEM{c} word-0 sanity peek mismatch (expected `{needle}`)"
                );
            }
            assert_eq!(reads[0].len(), 32);
            assert_eq!(reads[1].len(), 6 * 128);
            assert_eq!(reads[2].len(), 6 * 128);
            (
                (
                    reads[0][8..16].to_vec(),
                    reads[0][0..8].to_vec(),
                    reads[1][0..128].to_vec(),
                    reads[1][128..256].to_vec(),
                    reads[1][256..384].to_vec(),
                    reads[2][0..128].to_vec(),
                    reads[2][128..256].to_vec(),
                    reads[2][256..384].to_vec(),
                ),
                (
                    reads[0][24..32].to_vec(),
                    reads[0][16..24].to_vec(),
                    reads[1][384..512].to_vec(),
                    reads[1][512..640].to_vec(),
                    reads[1][640..768].to_vec(),
                    reads[2][384..512].to_vec(),
                    reads[2][512..640].to_vec(),
                    reads[2][640..768].to_vec(),
                ),
            )
        };

        let push_full_session = |cmds: &mut Vec<String>,
                                 ek: &[u8],
                                 m: &[u8; 32],
                                 probe: &(
            Vec<u32>,
            Vec<u32>,
            Vec<u32>,
            Vec<u32>,
            Vec<u32>,
            Vec<u32>,
            Vec<u32>,
            Vec<u32>,
        )| {
            let (r_seed_w, _ss_w, a00, a01, a12, y_hat_0, y_hat_1, y_hat_2) = probe;
            let rho_w = b2w(&ek[1152..1184]);
            let m_w = b2w(m);
            let ek_w = b2w(ek);
            let ek_polys: [Vec<u32>; 3] = [
                b2w(&ek[0..384]),
                b2w(&ek[384..768]),
                b2w(&ek[768..1152]),
            ];

            // Phase 1: K0 H_THEN_G (populates K0's SRAM K_SEED_BUF)
            push_k0_h_then_g(cmds, &m_w, &ek_w);

            // Phase 2: Row 0 (`K0` cached PRFs 0, 1, 2, 3 strictly BEFORE `K0` SampleNTT; `K1` A[0,2])
            fw(cmds, 0, &[kcmd(KOP_SHAKE256, K_CACHED_SEED_FLAG | 0, 32)]);
            run_cyc(cmds, 72_000, false);
            fw(cmds, 2, &[pcmd(PCMD_CBD, 1 | (1 << 2) | (0 << 4))]);
            run_cyc(cmds, 60_000, false);
            fw(cmds, 2, &[pcmd(PCMD_BMAC, 0 | (2 << 2))]);
            run_cyc(cmds, 200, false);
            fw_stream(cmds, 2, a00, 1_100);
            run_cyc(cmds, 2_000, false);
            fw(cmds, 2, &[pcmd(PCMD_STORE, 1)]);
            run_cyc(cmds, 400, false);
            fr_stream(cmds, 2, 128, 300);

            fw(cmds, 0, &[kcmd(KOP_SHAKE256, K_CACHED_SEED_FLAG | 1, 32)]);
            run_cyc(cmds, 72_000, false);
            fw(cmds, 2, &[pcmd(PCMD_CBD, 1 | (1 << 2) | (0 << 4))]);
            run_cyc(cmds, 60_000, false);
            fw(cmds, 2, &[pcmd(PCMD_BMAC, 1 | (2 << 2))]);
            run_cyc(cmds, 200, false);
            fw_stream(cmds, 2, a01, 1_100);
            run_cyc(cmds, 2_000, false);
            fw(cmds, 2, &[pcmd(PCMD_STORE, 1)]);
            run_cyc(cmds, 400, false);
            fr_stream(cmds, 2, 128, 300);

            fw(cmds, 0, &[kcmd(KOP_SHAKE256, K_CACHED_SEED_FLAG | 2, 32)]);
            run_cyc(cmds, 72_000, false);
            fw(cmds, 2, &[pcmd(PCMD_CBD, 1 | (1 << 2) | (0 << 4))]);
            run_cyc(cmds, 60_000, false);
            push_sample_ntt(cmds, 1, &rho_w, 0, 2, false);
            fw(cmds, 2, &[pcmd(PCMD_BMAC, 2 | (1 << 2))]);
            run_cyc(cmds, 40_000, false);
            fw(cmds, 2, &[pcmd(PCMD_INTT, 1)]);
            run_cyc(cmds, 55_000, false);
            fw(cmds, 0, &[kcmd(KOP_SHAKE256, K_CACHED_SEED_FLAG | 3, 32)]);
            run_cyc(cmds, 72_000, false);
            fw(cmds, 2, &[pcmd(PCMD_CBD, 0 | (0 << 4) | 128)]);
            run_cyc(cmds, 15_000, false);
            fw(cmds, 2, &[pcmd(PCMD_ENC_COMP, KIND_DU | (0 << 2) | 128)]);
            run_cyc(cmds, 2_200, false);
            fr_stream(cmds, 2, 80, 1_500);

            // Phase 3a: Row 1 snaked `j = 2, 1, 0` (`POLY1 = y_hat[2]` already!)
            fw(cmds, 2, &[pcmd(PCMD_BMAC, 0 | (2 << 2))]);
            run_cyc(cmds, 200, false);
            fw_stream(cmds, 2, a12, 1_100);
            run_cyc(cmds, 2_000, false);
            fw(cmds, 2, &[pcmd(PCMD_STORE, 1)]);
            run_cyc(cmds, 400, false);
            fr_stream(cmds, 2, 128, 300);

            fw(cmds, 2, &[pcmd(PCMD_LOAD, 1 | (2 << 1))]);
            run_cyc(cmds, 150, false);
            fw_stream(cmds, 2, y_hat_1, 300);
            run_cyc(cmds, 200, false);
            push_sample_ntt(cmds, 1, &rho_w, 1, 1, false);
            fw(cmds, 2, &[pcmd(PCMD_BMAC, 1 | (1 << 2))]);
            run_cyc(cmds, 30_000, false);

            fw(cmds, 2, &[pcmd(PCMD_LOAD, 1 | (2 << 1))]);
            run_cyc(cmds, 150, false);
            fw_stream(cmds, 2, y_hat_0, 300);
            run_cyc(cmds, 200, false);
            // First SampleNTT on K0 -> overwrites K_SEED_BUF; all subsequent K0 PRFs pass explicit r_seed!
            push_sample_ntt(cmds, 0, &rho_w, 1, 0, false);
            fw(cmds, 2, &[pcmd(PCMD_BMAC, 2 | (0 << 2))]);
            run_cyc(cmds, 40_000, false);
            fw(cmds, 2, &[pcmd(PCMD_INTT, 1)]);
            run_cyc(cmds, 55_000, false);
            push_k0_explicit_prf(cmds, r_seed_w, 4);
            fw(cmds, 2, &[pcmd(PCMD_CBD, 0 | (0 << 4) | 128)]);
            run_cyc(cmds, 15_000, false);
            fw(cmds, 2, &[pcmd(PCMD_ENC_COMP, KIND_DU | (0 << 2) | 128)]);
            run_cyc(cmds, 2_200, false);
            fr_stream(cmds, 2, 80, 1_500);

            // Phase 3b: `v -> c2` snaked `j = 0, 1, 2` (`POLY1 = y_hat[0]` already!)
            fw(cmds, 2, &[pcmd(PCMD_BMAC, 0 | (5 << 2))]);
            run_cyc(cmds, 200, false);
            fw_stream(cmds, 2, &ek_polys[0], 2_500);
            run_cyc(cmds, 2_000, false);
            fw(cmds, 2, &[pcmd(PCMD_LOAD, 1 | (2 << 1))]);
            run_cyc(cmds, 150, false);
            fw_stream(cmds, 2, y_hat_1, 300);
            run_cyc(cmds, 200, false);
            fw(cmds, 2, &[pcmd(PCMD_BMAC, 1 | (5 << 2))]);
            run_cyc(cmds, 200, false);
            fw_stream(cmds, 2, &ek_polys[1], 2_500);
            run_cyc(cmds, 2_000, false);
            fw(cmds, 2, &[pcmd(PCMD_LOAD, 1 | (2 << 1))]);
            run_cyc(cmds, 150, false);
            fw_stream(cmds, 2, y_hat_2, 300);
            run_cyc(cmds, 200, false);
            fw(cmds, 2, &[pcmd(PCMD_BMAC, 2 | (5 << 2))]);
            run_cyc(cmds, 200, false);
            fw_stream(cmds, 2, &ek_polys[2], 2_500);
            run_cyc(cmds, 12_000, false);
            fw(cmds, 2, &[pcmd(PCMD_INTT, 1)]);
            run_cyc(cmds, 55_000, false);
            push_k0_explicit_prf(cmds, r_seed_w, 6);
            fw(cmds, 2, &[pcmd(PCMD_CBD, 0 | (0 << 4) | 128)]);
            run_cyc(cmds, 15_000, false);
            fw(cmds, 2, &[pcmd(PCMD_DEC_DECOMP, KIND_D1 | (0 << 2) | 8)]);
            run_cyc(cmds, 200, false);
            fw(cmds, 2, &m_w);
            run_cyc(cmds, 22_000, false);
            fw(cmds, 2, &[pcmd(PCMD_ENC_COMP, KIND_DV | (0 << 2) | 128)]);
            run_cyc(cmds, 5_000, false);
            fr_stream(cmds, 2, 32, 3_800);

            // Phase 3c: Row 2 snaked `j = 2, 1, 0` (`POLY1 = y_hat[2]` already!)
            push_sample_ntt(cmds, 1, &rho_w, 2, 2, false);
            fw(cmds, 2, &[pcmd(PCMD_BMAC, 0 | (1 << 2))]);
            run_cyc(cmds, 30_000, false);
            fw(cmds, 2, &[pcmd(PCMD_LOAD, 1 | (2 << 1))]);
            run_cyc(cmds, 150, false);
            fw_stream(cmds, 2, y_hat_1, 300);
            run_cyc(cmds, 200, false);
            push_sample_ntt(cmds, 0, &rho_w, 2, 1, false);
            fw(cmds, 2, &[pcmd(PCMD_BMAC, 1 | (0 << 2))]);
            run_cyc(cmds, 30_000, false);
            fw(cmds, 2, &[pcmd(PCMD_LOAD, 1 | (2 << 1))]);
            run_cyc(cmds, 150, false);
            fw_stream(cmds, 2, y_hat_0, 300);
            run_cyc(cmds, 200, false);
            push_sample_ntt(cmds, 1, &rho_w, 2, 0, false);
            fw(cmds, 2, &[pcmd(PCMD_BMAC, 2 | (1 << 2))]);
            run_cyc(cmds, 40_000, false);
            fw(cmds, 2, &[pcmd(PCMD_INTT, 1)]);
            run_cyc(cmds, 55_000, false);
            push_k0_explicit_prf(cmds, r_seed_w, 5);
            fw(cmds, 2, &[pcmd(PCMD_CBD, 0 | (0 << 4) | 128)]);
            run_cyc(cmds, 15_000, false);
            fw(cmds, 2, &[pcmd(PCMD_ENC_COMP, KIND_DU | (0 << 2) | 128)]);
            run_cyc(cmds, 2_200, false);
            fr_stream(cmds, 2, 80, 1_500);

            fw(cmds, 0, &[kcmd(KOP_HALT, 0, 0)]);
            fw(cmds, 1, &[kcmd(KOP_HALT, 0, 0)]);
            fw(cmds, 2, &[pcmd(PCMD_HALT, 0)]);
            run_cyc(cmds, 4_000, true);
        };

        // Single continuous Verilated RTL run: Op 1 (cold) -> warm peak-stack-scrub restart -> Op 2 (warm, 0 IMEM reloads!)
        let mut cmds = init_cmds();
        push_full_session(&mut cmds, ek1, m1, &probe1);
        push_warm_restart(&mut cmds);
        push_full_session(&mut cmds, ek2, m2, &probe2);

        let (reads, full_stdout) = run_sim(&cmds);
        // Verify on live Verilated RTL that ALL 173 gap words `[bin.len() .. 4096 - stack_bytes]`
        // remained strictly 0x00000000 after cold Op 1 execution!
        let mut gap_words_checked = 0usize;
        for (c, &bin) in blobs::BAOWEB_2K1P_768_BINS.iter().enumerate() {
            let stack_start = 4096 - blobs::BAOWEB_2K1P_768_STACK_BYTES[c];
            let mut off = bin.len();
            while off < stack_start {
                let needle = std::format!("[peek] imem{c} @0x{off:03x} = 0x00000000");
                assert!(
                    full_stdout.contains(&needle),
                    "Live RTL gap word imem{c} @0x{off:03x} was NOT zero after cold encaps!"
                );
                gap_words_checked += 1;
                off += 4;
            }
        }
        assert_eq!(gap_words_checked, 173);
        let trap_cycles: Vec<u64> = full_stdout
            .lines()
            .filter_map(|l| {
                let rest = l.strip_prefix("[run] core0 trap at ~")?;
                rest.split_whitespace().next()?.parse::<u64>().ok()
            })
            .collect();
        assert_eq!(trap_cycles.len(), 2, "Expected 2 trap cycle timestamps (cold + warm) in bio_sim stdout");
        let cold_cycles = trap_cycles[0];
        let warm_delta_cycles = trap_cycles[1] - trap_cycles[0];
        std::println!(
            "[bio_sim RTL] cold_trap_cyc={cold_cycles}, warm_total_cyc={}, warm_op_cyc={warm_delta_cycles}, gap_words_verified_zero={gap_words_checked}",
            trap_cycles[1]
        );
        assert_eq!(reads[0].len(), 32, "K0 must emit 2 x 16 words (ss || r_seed)");
        assert_eq!(reads[0][0..8], probe1.1[..]);
        assert_eq!(reads[0][16..24], probe2.1[..]);
        // P reads per op: 128 (y0) + 128 (y1) + 80 (c1_0) + 128 (y2) + 80 (c1_1) + 32 (c2) + 80 (c1_2) = 656
        const P_WORDS: usize = 128 + 128 + 80 + 128 + 80 + 32 + 80;
        assert_eq!(reads[2].len(), 2 * P_WORDS);

        let decode = |k0_slice: &[u32], p_slice: &[u32]| -> ([u8; MLKEM768_CT_LEN], [u8; MLKEM768_SS_LEN]) {
            let mut ct = [0u8; MLKEM768_CT_LEN];
            let mut ss = [0u8; MLKEM768_SS_LEN];
            for (i, &w) in k0_slice[0..8].iter().enumerate() {
                ss[4 * i..4 * i + 4].copy_from_slice(&w.to_le_bytes());
            }
            for (i, &w) in p_slice[256..336].iter().enumerate() {
                ct[4 * i..4 * i + 4].copy_from_slice(&w.to_le_bytes());
            }
            for (i, &w) in p_slice[464..544].iter().enumerate() {
                ct[320 + 4 * i..320 + 4 * i + 4].copy_from_slice(&w.to_le_bytes());
            }
            for (i, &w) in p_slice[544..576].iter().enumerate() {
                ct[960 + 4 * i..960 + 4 * i + 4].copy_from_slice(&w.to_le_bytes());
            }
            for (i, &w) in p_slice[576..656].iter().enumerate() {
                ct[640 + 4 * i..640 + 4 * i + 4].copy_from_slice(&w.to_le_bytes());
            }
            (ct, ss)
        };

        let res1 = decode(&reads[0][0..16], &reads[2][0..P_WORDS]);
        let res2 = decode(&reads[0][16..32], &reads[2][P_WORDS..2 * P_WORDS]);
        let _ = fs::remove_dir_all(&td);
        (res1, res2)
    }

    /// Live Verilated 3-core `bio_sim` hardware verification test (enabled when `BAO_BIO_SIM` env
    /// var or `bio_sim` on `PATH` is present): drives the hardened `baoweb_2k1p_768_c{0,1,2}.bin`
    /// blobs on Verilated RTL (`cores = [0, 1, 2]` ONLY, Core 3 OFF, **ZERO Host Keccak!**)
    /// verifying BOTH cold 1st `encaps()` (FIPS 203 KAT #1) AND back-to-back warm 2nd `encaps()`
    /// (boot-time KAT after `.L_cmd_halt` + stack-tail scrub + word-0 check + `RESTART`, ZERO
    /// `IMEM0..2` reload!) produce 100% bit-exact `ct` & `ss`!
    #[test]
    fn verilated_bio_sim_live_3core_mlkem768_encaps() {
        let Some(bio_sim) = locate_bio_sim() else {
            return;
        };

        // 1. Official FIPS 203 KAT #1 (cold load)
        let ek = hex_decode(KAT1_EK_HEX);
        let m: [u8; 32] = hex_decode(KAT1_M_HEX).try_into().unwrap();
        let expected_ct = hex_decode(KAT1_CT_HEX);
        let expected_ss = hex_decode(KAT1_SS_HEX);

        // 2. Compact zero-rodata boot-time KAT (`ek = [0u8; 1184]`, `m = [0x42u8; 32]`, warm restart!)
        let boot_ek = [0u8; MLKEM768_EK_LEN];
        let boot_m = [0x42u8; 32];
        let (sw_ct, sw_ss) = encaps_sw(&boot_ek, &boot_m).unwrap();

        let ((ct, ss), (bio_ct, bio_ss)) =
            run_verilated_2k1p_cold_then_warm(&bio_sim, &ek, &m, &boot_ek, &boot_m);

        assert_eq!(ss.as_slice(), expected_ss.as_slice(), "Verilated 2K+1P KAT #1 ss mismatch!");
        assert_eq!(ct.as_slice(), expected_ct.as_slice(), "Verilated 2K+1P KAT #1 ct mismatch!");
        assert_eq!(bio_ss, sw_ss, "Verilated 2K+1P warm-restarted boot KAT ss mismatch!");
        assert_eq!(bio_ct, sw_ct, "Verilated 2K+1P warm-restarted boot KAT ct mismatch!");

        use sha2::{Digest, Sha256};
        let boot_ct_sha: [u8; 32] = Sha256::digest(&bio_ct).into();
        const EXPECTED_BOOT_KAT_CT_SHA256: [u8; 32] = [
            0xd5, 0x4e, 0xce, 0x1b, 0xdb, 0x6f, 0x3c, 0x4a, 0x18, 0x58, 0x9f, 0xe7, 0xd3, 0x52,
            0xc6, 0x4a, 0x65, 0x8e, 0x07, 0x27, 0xda, 0x90, 0xd6, 0x71, 0x74, 0x97, 0x96, 0xc9,
            0x72, 0x41, 0x37, 0x57,
        ];
        const EXPECTED_BOOT_KAT_SS: [u8; 32] = [
            0xae, 0x7f, 0x84, 0x6c, 0xd1, 0x66, 0x9d, 0xff, 0x30, 0xdd, 0xf1, 0x32, 0xc0, 0x9e,
            0x1e, 0x05, 0x85, 0xf3, 0xbc, 0x58, 0x78, 0x78, 0x1b, 0x0f, 0x95, 0x19, 0xb6, 0x21,
            0xc9, 0xde, 0x56, 0xf8,
        ];
        assert_eq!(boot_ct_sha, EXPECTED_BOOT_KAT_CT_SHA256);
        assert_eq!(bio_ss, EXPECTED_BOOT_KAT_SS);
    }
}
