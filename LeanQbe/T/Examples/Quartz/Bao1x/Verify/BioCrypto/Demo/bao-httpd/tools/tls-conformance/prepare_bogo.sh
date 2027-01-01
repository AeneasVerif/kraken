#!/usr/bin/env bash
set -euo pipefail

# Build BoringSSL's BoGo TLS conformance runner from google3 into /tmp/bogo-run/bogo_runner
# with zero modifications to BoringSSL test logic (only import path rewriting for standalone Go module).

OUT_DIR="${1:-/tmp/bogo-run}"
G3="${G3_ROOT:-/google/src/files/head/depot/google3}"

rm -rf "$OUT_DIR"
mkdir -p "$OUT_DIR/runner" "$OUT_DIR/util/testresult" "$OUT_DIR/x/crypto" "$OUT_DIR/x/term" "$OUT_DIR/x/sys"

cp -r "$G3/third_party/openssl/boringssl/src/ssl/test/runner/"* "$OUT_DIR/runner/"
cp "$G3/third_party/openssl/boringssl/src/util/testresult/testresult.go" "$OUT_DIR/util/testresult/"
for pkg in cryptobyte chacha20 chacha20poly1305 curve25519 scrypt poly1305 pbkdf2 salsa20 internal; do
  cp -r "$G3/third_party/golang/go_crypto/$pkg" "$OUT_DIR/x/crypto/"
done
cp "$G3/third_party/golang/go_term/"*.go "$OUT_DIR/x/term/"
cp -r "$G3/third_party/golang/go_sys/unix" "$OUT_DIR/x/sys/" 2>/dev/null || true
cp -r "$G3/third_party/golang/go_sys/cpu" "$OUT_DIR/x/sys/" 2>/dev/null || true

chmod -R u+w "$OUT_DIR"
find "$OUT_DIR" -name '*_test.go' ! -name 'runner_test.go' -delete

printf 'module bogo\n\ngo 1.27\n' > "$OUT_DIR/go.mod"

python3 - "$OUT_DIR" <<'PY'
import glob, sys
out_dir = sys.argv[1]
repls = [
    ('"google3/third_party/openssl/boringssl/src/ssl/test/runner/hpke/hpke"', '"bogo/runner/hpke"'),
    ('"google3/third_party/openssl/boringssl/src/ssl/test/runner/spake2plus/spake2plus"', '"bogo/runner/spake2plus"'),
    ('"google3/third_party/openssl/boringssl/src/util/testresult/testresult"', '"bogo/util/testresult"'),
    ('"google3/third_party/golang/go_crypto/cryptobyte/cryptobyte"', '"bogo/x/crypto/cryptobyte"'),
    ('"google3/third_party/golang/go_crypto/cryptobyte/asn1/asn1"', '"bogo/x/crypto/cryptobyte/asn1"'),
    ('"google3/third_party/golang/go_crypto/chacha20/chacha20"', '"bogo/x/crypto/chacha20"'),
    ('"google3/third_party/golang/go_crypto/chacha20poly1305/chacha20poly1305"', '"bogo/x/crypto/chacha20poly1305"'),
    ('"google3/third_party/golang/go_crypto/curve25519/curve25519"', '"bogo/x/crypto/curve25519"'),
    ('"google3/third_party/golang/go_crypto/scrypt/scrypt"', '"bogo/x/crypto/scrypt"'),
    ('"google3/third_party/golang/go_crypto/salsa20/salsa/salsa"', '"bogo/x/crypto/salsa20/salsa"'),
    ('"google3/third_party/golang/go_crypto/pbkdf2/pbkdf2"', '"bogo/x/crypto/pbkdf2"'),
    ('"google3/third_party/golang/go_crypto/internal/alias/alias"', '"bogo/x/crypto/internal/alias"'),
    ('"google3/third_party/golang/go_crypto/internal/poly1305/poly1305"', '"bogo/x/crypto/internal/poly1305"'),
    ('"google3/third_party/golang/go_term/term"', '"bogo/x/term"'),
    ('"google3/third_party/golang/go_sys/unix/unix"', '"bogo/x/sys/unix"'),
    ('"google3/third_party/golang/go_sys/cpu/cpu"', '"bogo/x/sys/cpu"'),
    ('"google3/go/tools/nogo/allowlist/crypto/subtle"', '"crypto/subtle"'),
    ('"golang.org/x/crypto/', '"bogo/x/crypto/'),
    ('"golang.org/x/sys/', '"bogo/x/sys/'),
]
for p in glob.glob(f"{out_dir}/**/*.go", recursive=True):
    s = open(p).read()
    orig = s
    for a, b in repls:
        s = s.replace(a, b)
    if s != orig:
        open(p, 'w').write(s)
PY

(cd "$OUT_DIR" && go test -c ./runner -o "$OUT_DIR/bogo_runner")
echo "Built $OUT_DIR/bogo_runner successfully."
