#!/usr/bin/env bash
# Compatibility wrapper for `tools/cec/build_cec_cli.sh --kind pair`.
exec bash "$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)/build_cec_cli.sh" --kind pair "$@"
