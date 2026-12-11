#!/bin/sh
# Regenerates SailX86/ from rems-project/sail-tiny-x86 with Sail 0.20.3, then applies
# sail-output.patch, which holds every change made to Sail's output.
set -eu
rev=229bd8448937042baa51b0a2d14bc437929b0dce
here=$(cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
git clone -q https://github.com/rems-project/sail-tiny-x86 "$tmp/model"
git -C "$tmp/model" checkout -q "$rev"
mkdir "$tmp/out"
(cd "$tmp/model" && sail --lean --strict-var --lean-partial-function decode_prefix_inner \
  --lean-output-dir "$tmp/out" -o sail_x86 $(cat sail_files))
rm -rf "$here/SailX86"
cp -R "$tmp/out/sail_x86/SailX86" "$here/SailX86"
patch -s -d "$here" -p1 < "$here/sail-output.patch"
