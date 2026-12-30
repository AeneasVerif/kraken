#!/usr/bin/env bash
# Verify SHA-256 integrity of all frozen Bao1x Concurrency Verification artifacts:
# - 6 frozen Rust sources in bao-httpd
# - 7 canonical BIO `.S` assembly sources in leanqbe (assembled into OUT_DIR at build time
#   with exact binary SHA-256 parity via `tools/build_bio_blobs.py`)
set -euo pipefail

BAO_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$BAO_ROOT"

sha256sum -c - <<'EOF'
0e4ba2c0ca4e255cf9e8b4635aca576015ec987939f5dea5875f3ceeb18a5d56  crates/bao1x-acme-net/src/p384_verify.rs
c0cc462eac14164305446974139310a313666fe1be733e125a253d3039e7bef7  crates/bao1x-acme-net/src/tls_provider.rs
88c3767d2e824fe5fac43a44a145f5a66245260f8353faf4545c81286ec43a3a  crates/bao1x-boot-rt/src/start.rs
f5e0d24f04b9e64c79afde5d0d3648b40ea67dfddcc11516047e3995c08ee417  crates/bao1x-bio-loader/src/regs.rs
70061ce16a69fbd566b3c2b5cd3f0263cfc947a8ba84cfe261b8a5dccbfecfe5  crates/bao1x-bio-loader/src/filter.rs
2ee455e8366c1f7f53c6738b783e16fd6a2b578ee6a5254a0ebf5c5224220d0b  crates/bao1x-bio-loader/src/mailbox.rs
EOF

# Locate leanqbe root for the 7 canonical BIO `.S` sources.
LEANQBE_ROOT="$(cd "$BAO_ROOT/../../../../../../../../.." && pwd)"
FW_DIR="$LEANQBE_ROOT/LeanQbe/T/Examples/Quartz/Bao1x/Bio/Firmware"
if [ -d "$FW_DIR" ]; then
  (
    cd "$FW_DIR"
    sha256sum -c - <<'EOF'
aa92311718ede3fddc317bef8319468fb0156bde5fe49005a3838de26c90fe74  P256/kern_multi_ecdsa/p256_3core_c0.S
526a3499be411bd800c1532b7c40b721fe790de9819933a821d00f7162e404fc  P256/kern_multi_ecdsa/p256_3core_c1.S
554865f30a9911db2ee33a55aec5aa10981697685303aebd94d9d48c811caa0c  P256/kern_multi_ecdsa/p256_3core_c2.S
8bad079d6fbed646801fd3164b47da448cbb03ec6712c3d11a6908ddfe381024  Pqc/mlkem/baoweb_2k1p_prod/baoweb_2k1p_768_c0.S
4d11d2089124b95a10dbb53687c304e8f22f6b0e6983be1a18caf217d4ee523f  Pqc/mlkem/baoweb_2k1p_prod/baoweb_2k1p_768_c1.S
3c166c658cbe4380de1ab50909696522cbda96ec9e7dccce759ad6af0d3915a0  Pqc/mlkem/baoweb_2k1p_prod/baoweb_2k1p_768_c2.S
37a1d804137dc2027adae4f5303510d971cd96123e24c25574e98d37229d4508  Ghash/ghash_shoup22_dma_c3.S
EOF
  )
  echo "PASS: 6/6 frozen Rust + 7/7 canonical leanqbe BIO .S artifacts verified."
else
  echo "PASS: 6/6 frozen Rust artifacts verified (standalone mode)."
fi
