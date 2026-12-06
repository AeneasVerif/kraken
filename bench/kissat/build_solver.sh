#!/usr/bin/env bash
# Build a native `kissat-leanqbe` binary from the verified LeanQbe Kissat solver.
#
#   bash bench/kissat/build_solver.sh
#     [--module KissatFidelity|Plain]
#     [--arch x64|arm64] [--inline-max <N>] [--allow-uncertified] [--debug|-g]
#     [--keep-asm] [--save-asm <path>] [--emit asm|obj-certified] [-o <output_bin>]
#
# `--emit obj-certified` (KissatFidelity only; refuses `--inline-max`/`--debug`/asm flags) skips
# the `.s` path below: it compiles `Kissat.Build.<Arch>.FEmitData.{fns,hints}` with
# `compileModule` (= `fullCert.code` by `fid_{x64,arm64}_emit_eq`), lowers it to an ELF64 `.o`
# with the `<Arch>/AsmV2` emitter (`loopAlign := true`, `bindDefinedGlobalsLocally := true`),
# asserts `relocs = []` (the premise of `fid_{x64,arm64}_obj_sound_aligned`), links `kissat_cli.c`,
# checks the `.text` bytes occur verbatim in the binary, and writes `<output_bin>.text.sha256`.
#
# 1. `lake build`s the solver module `LeanQbe.T.Examples.Kissat.<Module>` and the code generator
#    (skipped when `STAGE_LEAN_PATH` is set).
# 2. Compiles `<Module>Module` with `Driver.compileFns` (matching `LinkedCert`) for x86-64
#    (`toATTAligned`) or AArch64 (`toAsmAligned`) into a `.s` file. Default
#    `--inline-max 0` emits the exact certified policy/IR (`Src.Full.kissatModule` under
#    `Src.InlPolicy.kissatInlPolicy` for `KissatFidelity`, `inline=0` for `Plain`);
#    `--inline-max <N>` (`N > 0`) and `--debug` apply uncertified transforms outside `LinkedCert`.
# 3. Links that assembly with `bench/kissat/kissat_cli.c` into `<output_bin>`. `Plain` builds
#    with certified `SAT+UNSAT`; `KissatFidelity` builds with certified UNSAT +
#    runtime-checked SAT (`kissat_check_model`) when their certs exist, otherwise requiring
#    `--allow-uncertified`.
#
# Defaults: --module KissatFidelity (falls back to Plain until KissatFidelity.lean lands)
#   --arch x64 --inline-max 0 -o /tmp/kissat-leanqbe-<module>[-arm64].
# Intermediate files live in a temp directory removed on exit; the repository is never written to
# except for Lake's .lake/ build cache. For --arch arm64 on a non-AArch64 host, builds with
# aarch64-linux-gnu-gcc (override with CC=...) and runs under qemu-aarch64, e.g.
#   qemu-aarch64 -L /usr/aarch64-linux-gnu /tmp/kissat-leanqbe-fullm5-arm64 input.cnf
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
CALLER_PWD="$PWD"
MODULE=""
ARCH=x64
INLINE_MAX="${INLINE_MAX:-0}"
OUTPUT=""
DEBUG=0
KEEP_ASM=0
SAVE_ASM=""
ALLOW_UNCERTIFIED=0
EMIT=asm
INLINE_FLAG=0

usage() {
  echo "usage: bash bench/kissat/build_solver.sh" \
    "[--module KissatFidelity|Plain]" \
    "[--arch x64|arm64] [--inline-max <N>] [--allow-uncertified] [--debug|-g]" \
    "[--keep-asm] [--save-asm <path>] [--emit asm|obj-certified] [-o <output_bin>]"
  echo "  aliases: fidelity, fid, srcfull, src-full, plain (case-insensitive)."
  echo "  note: --inline-max > 0 and --debug rewrite IR/directives outside LinkedCert;" \
    "uncertified modules require --allow-uncertified."
}

while [ $# -gt 0 ]; do
  case "$1" in
    --module|--arch|--inline-max|--save-asm|--emit|-o)
      [ $# -ge 2 ] || { echo "ERROR: $1 requires an argument" >&2; usage >&2; exit 2; }
      case "$1" in
        --module) MODULE="$2" ;;
        --arch) ARCH="$2" ;;
        --inline-max) INLINE_MAX="$2"; INLINE_FLAG=1 ;;
        --emit) EMIT="$2" ;;
        --save-asm) SAVE_ASM="$2" ;;
        -o) OUTPUT="$2" ;;
      esac
      shift 2 ;;
    --allow-uncertified|--allow-uncertified-codegen) ALLOW_UNCERTIFIED=1; shift ;;
    --debug|-g) DEBUG=1; shift ;;
    --keep-asm) KEEP_ASM=1; shift ;;
    -h|--help) usage; exit 0 ;;
    *) echo "ERROR: unknown argument '$1'" >&2; usage >&2; exit 2 ;;
  esac
done

case "$INLINE_MAX" in
  ''|*[!0-9]*)
    echo "ERROR: --inline-max expects a non-negative integer, got '$INLINE_MAX'" >&2
    exit 2 ;;
esac

case "${ARCH,,}" in
  x64|amd64|x86_64) ARCH=x64; ARCH_DIR=Amd64; SUFFIX="" ;;
  arm64|aarch64) ARCH=arm64; ARCH_DIR=Arm64; SUFFIX="-arm64" ;;
  *) echo "ERROR: unknown arch '$ARCH' (expected x64 | arm64)" >&2; exit 2 ;;
esac

case "$EMIT" in
  asm) ;;
  obj-certified)
    obj_refuse() {
      echo "ERROR: --emit obj-certified emits only the kernel-linked FEmitData bytes;" \
        "$1 is not allowed in this mode." >&2
      exit 2
    }
    { [ "$INLINE_FLAG" = 1 ] || [ "$INLINE_MAX" != 0 ]; } && obj_refuse "--inline-max"
    [ "$DEBUG" = 1 ] && obj_refuse "--debug"
    [ "$KEEP_ASM" = 1 ] && obj_refuse "--keep-asm"
    [ -n "$SAVE_ASM" ] && obj_refuse "--save-asm"
    [ "$ALLOW_UNCERTIFIED" = 1 ] && obj_refuse "--allow-uncertified"
    case "${MODULE,,}" in
      ''|kissatfidelity|fullfidelity|fidelity|fid|srcfull|src-full) MODULE=KissatFidelity ;;
      *) obj_refuse "--module $MODULE (only KissatFidelity has fid_${ARCH}_obj_sound_aligned)" ;;
    esac
    ;;
  *) echo "ERROR: unknown --emit '$EMIT' (expected asm | obj-certified)" >&2; exit 2 ;;
esac

if [ -z "$MODULE" ]; then
  if [ -f "$ROOT/LeanQbe/T/$ARCH_DIR/KissatFidelity.lean" ] && \
     [ -f "$ROOT/LeanQbe/T/Examples/Kissat/Src/Full.lean" ]; then
    MODULE=KissatFidelity
  else
    MODULE=Plain
  fi
fi

LEAN_MOD=""
case "${MODULE,,}" in
  kissatfidelity|fullfidelity|fidelity|fid|srcfull|src-full)
    MODULE=KissatFidelity; LEAN_MOD=Src.Full
    EXPR=LeanQbe.T.Examples.Kissat.Src.Full.kissatModule ;;
  plain|kissatplain) MODULE=Plain; LEAN_MOD=Plain; EXPR=LeanQbe.T.Examples.Kissat.Plain.plainModule ;;
  *)
    echo "ERROR: unknown module '$MODULE'" \
      "(expected KissatFidelity|Plain)" >&2
    exit 2 ;;
esac
OUTPUT="${OUTPUT:-/tmp/kissat-leanqbe-${MODULE,,}$SUFFIX}"
case "$OUTPUT" in /*) ;; *) OUTPUT="$CALLER_PWD/$OUTPUT" ;; esac

CFLAGS_SAT=()
SAT_MODE="SAT+UNSAT"
case "$MODULE" in
  Plain)
    CFLAGS_SAT=(-DKISSAT_CLI_PLAIN_LAYOUT=1)
    SAT_MODE="SAT+UNSAT"
    ;;
  KissatFidelity)
    CERT_PFX="$MODULE"
    SOUND_LEAN="$ROOT/LeanQbe/T/$ARCH_DIR/${CERT_PFX}Sound.lean"
    CERT_LEAN="$ROOT/LeanQbe/T/$ARCH_DIR/${CERT_PFX}.lean"
    if [ -f "$SOUND_LEAN" ]; then
      SAT_MODE="SAT+UNSAT"
    elif [ -f "$CERT_LEAN" ]; then
      SAT_MODE="certified UNSAT + runtime-checked SAT"
    elif [ "$ALLOW_UNCERTIFIED" = 1 ]; then
      echo "WARNING: --module $MODULE has NO native ${CERT_PFX} LinkedCert for" \
        "$ARCH yet (--allow-uncertified; SAT uses C0 kissat_check_model)." >&2
      SAT_MODE="SAT+UNSAT (uncertified)"
    else
      echo "ERROR: --module $MODULE has no native ${CERT_PFX} LinkedCert for" \
        "$ARCH ($ARCH_DIR) yet; pass --allow-uncertified to build uncertified codegen." >&2
      exit 2
    fi
    ;;
esac

LEAN_MOD_PATH="${LEAN_MOD//.//}"
if [ -z "${STAGE_LEAN_PATH:-}" ] && \
   [ ! -f "$ROOT/LeanQbe/T/Examples/Kissat/$LEAN_MOD_PATH.lean" ]; then
  echo "ERROR: LeanQbe/T/Examples/Kissat/$LEAN_MOD_PATH.lean is not present in $ROOT yet." >&2
  exit 2
fi

if [ "$INLINE_MAX" -gt 0 ]; then
  echo "WARNING: --inline-max $INLINE_MAX applies Module.optInline; emitted assembly" \
    "diverges from the kernel-checked LinkedCert." >&2
fi
if [ "$DEBUG" = 1 ]; then
  echo "WARNING: --debug applies DebugAsm label-scrubbing and CFI directives outside" \
    "the kernel-checked LinkedCert." >&2
fi

CFLAGS_DEBUG=()
if [ "$DEBUG" = 1 ]; then
  CFLAGS_DEBUG=(-g)
fi

if [ "$ARCH" = x64 ]; then
  CC="${CC:-gcc}"
  CFLAGS_ARCH=(-no-pie)
  IMPORTS="import LeanQbe.T.Amd64.Targ
import LeanQbe.T.Amd64.PrintATTAlign"
  OPENS="open LeanQbe.T LeanQbe.T.Amd64"
  TGT=x64Target; LEGAL=x64LegalTarget
  PRINT='fun c => toATTAligned c ++ "\n"'
  LAKE_EXTRA=(LeanQbe.T.Amd64.Targ LeanQbe.T.Amd64.PrintATTAlign)
  if [ "$DEBUG" = 1 ]; then
    IMPORTS="$IMPORTS
import LeanQbe.T.Amd64.DebugAsm"
    EMIT_ASM='emitX64DebugAsm fns dirs (comments := true)'
    LAKE_EXTRA+=(LeanQbe.T.Amd64.DebugAsm)
  else
    EMIT_ASM="Driver.emitAsm ($PRINT) fns dirs"
  fi
else
  if [ "$(uname -m)" = aarch64 ]; then CC="${CC:-gcc}"; else CC="${CC:-aarch64-linux-gnu-gcc}"; fi
  CFLAGS_ARCH=()
  IMPORTS="import LeanQbe.T.Arm64.Targ
import LeanQbe.T.Arm64.PrintAlign"
  OPENS="open LeanQbe.T LeanQbe.T.Arm64"
  TGT=armTarget; LEGAL=armLegalTarget
  PRINT='fun c => ".p2align 2\n" ++ toAsmAligned c ++ "\n"'
  LAKE_EXTRA=(LeanQbe.T.Arm64.Targ LeanQbe.T.Arm64.PrintAlign)
  if [ "$DEBUG" = 1 ]; then
    IMPORTS="$IMPORTS
import LeanQbe.T.Arm64.DebugAsm"
    EMIT_ASM='emitArm64DebugAsm fns dirs (comments := true)'
    LAKE_EXTRA+=(LeanQbe.T.Arm64.DebugAsm)
  else
    EMIT_ASM="Driver.emitAsm ($PRINT) fns dirs"
  fi
fi
command -v "$CC" >/dev/null || {
  echo "ERROR: C compiler '$CC' not found (set CC=...)" >&2
  exit 1
}

if [ "$EMIT" = obj-certified ]; then
  OBJ_THM="fid_${ARCH}_obj_sound_aligned"
  EQ_THM="fid_${ARCH}_emit_eq"
  OBJ_LEAN="LeanQbe/T/$ARCH_DIR/KissatFidelityObj.lean"
  for thm in "$OBJ_THM" "$EQ_THM"; do
    grep -q "^theorem $thm\\b" "$ROOT/$OBJ_LEAN" 2>/dev/null || {
      echo "ERROR: $OBJ_LEAN does not define '$thm'; cannot build obj-certified." >&2
      exit 2
    }
  done
  FEMIT="LeanQbe.T.Examples.Kissat.Build.$ARCH_DIR.FEmitData"
  if [ "$ARCH" = x64 ]; then
    ISA=x64Isa; TEXT_EXPR=lm.bytes
  else
    ISA=armIsa; TEXT_EXPR=lm.blob.bytes
  fi
  TMP="$(mktemp -d "${TMPDIR:-/tmp}/kissat-leanqbe-build.XXXXXX")"
  trap 'rm -rf "$TMP"' EXIT
  cd "$ROOT"
  if [ -z "${STAGE_LEAN_PATH:-}" ]; then
    echo "== [1/3] lake build $FEMIT (+ $ARCH_DIR/AsmV2 ELF emitter)"
    timeout 3600 lake build "$FEMIT" "LeanQbe.T.$ARCH_DIR.Targ" "LeanQbe.T.$ARCH_DIR.AsmV2.ElfLower"
  else
    echo "== [1/3] Using prebuilt STAGE_LEAN_PATH=$STAGE_LEAN_PATH (0 lake build) =="
  fi
  echo "== [2/3] emit $ARCH ELF64 .o for $FEMIT (compileModule; loopAlign=true, relocs=[])"
  cat >"$TMP/EmitObj.lean" <<LEAN
import $FEMIT
import LeanQbe.T.$ARCH_DIR.Targ
import LeanQbe.T.$ARCH_DIR.AsmV2.ElfLower

open LeanQbe.T LeanQbe.T.$ARCH_DIR LeanQbe.T.Examples.Kissat.Build.$ARCH_DIR

def main (args : List String) : IO Unit := do
  let [outObj, outText, outEntry] := args |
    throw (IO.userError "usage: <out.o> <out.text> <out.entry>")
  let fns := FEmitData.fns
  -- Exactly the LHS of \`$EQ_THM\` (= .ok (fullCert.code, fullCert.bounds)).
  let dirs ← match compileModule $ISA $LEGAL $TGT.frame.raBytes [] [] 0 fns FEmitData.hints with
    | .ok (d, _) => pure d
    | .error e => throw (IO.userError s!"compileModule: {e}")
  -- Exactly the premises of \`$OBJ_THM\`: loopAlign = true, bindLocal = true, relocs = [].
  let lm ← match AsmV2.lowerDirectives (fns.map (·.name)) dirs true true with
    | .ok lm => pure lm
    | .error e => throw (IO.userError s!"lowerDirectives: {e}")
  unless lm.relocs.isEmpty do
    throw (IO.userError s!"expected 0 relocations (closed module), got {lm.relocs.length}")
  let entryOff ← match lm.labels.filter (·.name == "kissat_solve_bytes") with
    | [lbl] => pure lbl.offset
    | ls => throw (IO.userError
        s!"expected unique 'kissat_solve_bytes' layout label, got {ls.length}")
  let elf ← match AsmV2.emitElf64 lm (some ["kissat_solve_bytes"]) with
    | .ok b => pure b
    | .error e => throw (IO.userError s!"emitElf64: {e}")
  IO.FS.writeBinFile outObj elf
  IO.FS.writeBinFile outText $TEXT_EXPR
  IO.FS.writeFile outEntry s!"{entryOff}\n"
LEAN
  if [ -n "${STAGE_LEAN_PATH:-}" ]; then
    LEAN_PATH="$STAGE_LEAN_PATH" timeout 900 lean --run "$TMP/EmitObj.lean" \
      "$TMP/solver.o" "$TMP/solver.text" "$TMP/solver.entry"
  else
    timeout 900 lake env lean --run "$TMP/EmitObj.lean" \
      "$TMP/solver.o" "$TMP/solver.text" "$TMP/solver.entry"
  fi
  ENTRY_OFF="$(tr -d ' \n' <"$TMP/solver.entry")"
  NM_OUT="$(nm -P "$TMP/solver.o")" || { echo "ERROR: nm failed on $TMP/solver.o" >&2; exit 1; }
  python3 - "$ENTRY_OFF" "$NM_OUT" <<'PY' || {
import sys
expected = int(sys.argv[1])
matches = []
for line in sys.argv[2].splitlines():
    parts = line.split()
    if parts and parts[0] == "kissat_solve_bytes":
        matches.append(parts)
if len(matches) != 1 or matches[0][1] != "T" or int(matches[0][2], 16) != expected:
    sys.stderr.write(f"entry symbol mismatch: expected T {expected:#x}, nm={matches!r}\n")
    sys.exit(1)
PY
    exit 1
  }
  echo "== [3/3] $CC: kissat_cli.c ($SAT_MODE) + solver.o -> $OUTPUT" \
    "(kissat_solve_bytes entry=0x$(printf '%x' "$ENTRY_OFF"))"
  timeout 300 "$CC" -std=c99 -O2 -Wall -Wextra -Werror "${CFLAGS_ARCH[@]}" "${CFLAGS_SAT[@]}" \
    bench/kissat/kissat_cli.c "$TMP/solver.o" -o "$TMP/kissat-leanqbe" 2>"$TMP/cc.log" || {
      cat "$TMP/cc.log" >&2; exit 1; }
  grep -v -e 'SFrame' "$TMP/cc.log" >&2 || true
  python3 - "$TMP/solver.text" "$TMP/kissat-leanqbe" <<'PY' || {
import sys
text = open(sys.argv[1], "rb").read()
binary = open(sys.argv[2], "rb").read()
sys.exit(0 if text and binary.count(text) == 1 else 1)
PY
    echo "ERROR: certified .text bytes do not occur exactly once in the linked binary" >&2
    exit 1
  }
  TEXT_SHA="$(sha256sum "$TMP/solver.text" | cut -d' ' -f1)"
  TEXT_LEN="$(wc -c <"$TMP/solver.text" | tr -d ' ')"
  mkdir -p "$(dirname "$OUTPUT")"
  mv "$TMP/kissat-leanqbe" "$OUTPUT"
  printf '%s  .text (%s B, %s, %s)\n' "$TEXT_SHA" "$TEXT_LEN" "$FEMIT" "$ARCH" \
    >"$OUTPUT.text.sha256"
  echo "built $OUTPUT ($MODULE, $ARCH, $SAT_MODE, emit=obj-certified)"
  echo "certified bytes: $OBJ_THM (+ $EQ_THM); .text sha256 $TEXT_SHA ($TEXT_LEN B)" \
    "-> $OUTPUT.text.sha256"
  echo "usage: $OUTPUT [--work-mb <MB>] [--fuel <N>] [-n|--no-model] <input.cnf | ->"
  exit 0
fi

if [ "$INLINE_MAX" -gt 0 ]; then
  FNS_EXPR="(($EXPR).optInline $INLINE_MAX).fns"
  INL_DESC="inline-max=$INLINE_MAX"
elif [ "$MODULE" = KissatFidelity ]; then
  if [ -f "$ROOT/LeanQbe/T/Examples/Kissat/Src/InlPolicy.lean" ]; then
    IMPORTS="$IMPORTS
import LeanQbe.T.MainInline
import LeanQbe.T.Examples.Kissat.Src.InlPolicy"
    LAKE_EXTRA+=(LeanQbe.T.MainInline LeanQbe.T.Examples.Kissat.Src.InlPolicy)
    FNS_EXPR="(($EXPR).optInlinePolicy LeanQbe.T.Examples.Kissat.Src.InlPolicy.kissatInlPolicy).fns"
    INL_DESC="inline-policy=kissatInlPolicy"
  else
    FNS_EXPR="($EXPR).fns"
    INL_DESC="inline-max=0"
  fi
else
  FNS_EXPR="($EXPR).fns"
  INL_DESC="inline-max=0"
fi

TMP="$(mktemp -d "${TMPDIR:-/tmp}/kissat-leanqbe-build.XXXXXX")"
trap 'rm -rf "$TMP"' EXIT
cd "$ROOT"

if [ -z "${STAGE_LEAN_PATH:-}" ]; then
  echo "== [1/3] lake build LeanQbe.T.Examples.Kissat.$LEAN_MOD (+ code generator)"
  timeout 3600 lake build "LeanQbe.T.Examples.Kissat.$LEAN_MOD" LeanQbe.T.Opt \
    LeanQbe.T.Driver "${LAKE_EXTRA[@]}"
else
  echo "== [1/3] Using prebuilt STAGE_LEAN_PATH=$STAGE_LEAN_PATH (0 lake build) =="
fi

echo "== [2/3] emit $ARCH assembly for ${EXPR} ($INL_DESC)"
cat >"$TMP/Emit.lean" <<LEAN
import LeanQbe.T.Examples.Kissat.$LEAN_MOD
import LeanQbe.T.Opt
import LeanQbe.T.Driver
$IMPORTS

$OPENS

def main (args : List String) : IO Unit := do
  let [out] := args | throw (IO.userError "usage: <out.s>")
  let fns := $FNS_EXPR
  let dirs ← match Driver.compileFns $TGT.toIsa $LEGAL fns with
    | .ok d => pure d
    | .error e => throw (IO.userError e)
  IO.FS.writeFile out ($EMIT_ASM)
LEAN
if [ -n "${STAGE_LEAN_PATH:-}" ]; then
  LEAN_PATH="$STAGE_LEAN_PATH" timeout 600 lean --run "$TMP/Emit.lean" "$TMP/solver.s"
else
  timeout 600 lake env lean --run "$TMP/Emit.lean" "$TMP/solver.s"
fi

echo "== [3/3] $CC: kissat_cli.c ($SAT_MODE) + solver.s -> $OUTPUT"
ASM_SRC="$TMP/solver.s"
if [ -n "$SAVE_ASM" ] || [ "$KEEP_ASM" = 1 ] || [ "$DEBUG" = 1 ]; then
  if [ -n "$SAVE_ASM" ]; then
    case "$SAVE_ASM" in /*) ASM_SRC="$SAVE_ASM" ;; *) ASM_SRC="$CALLER_PWD/$SAVE_ASM" ;; esac
  elif [ -n "$OUTPUT" ]; then
    case "$OUTPUT" in /*) ASM_SRC="${OUTPUT}.s" ;; *) ASM_SRC="$CALLER_PWD/${OUTPUT}.s" ;; esac
  else
    ASM_SRC="/tmp/kissat-${MODULE}-${ARCH}.s"
  fi
  mkdir -p "$(dirname "$ASM_SRC")"
  cp "$TMP/solver.s" "$ASM_SRC"
  echo "== kept assembly: $ASM_SRC"
fi
timeout 300 "$CC" -std=c99 -O2 -Wall -Wextra -Werror "${CFLAGS_ARCH[@]}" "${CFLAGS_DEBUG[@]}" \
  "${CFLAGS_SAT[@]}" bench/kissat/kissat_cli.c "$ASM_SRC" -o "$TMP/kissat-leanqbe" \
  2>"$TMP/cc.log" || {
    cat "$TMP/cc.log" >&2; exit 1; }
grep -v -e 'SFrame' "$TMP/cc.log" >&2 || true
mkdir -p "$(dirname "$OUTPUT")"
mv "$TMP/kissat-leanqbe" "$OUTPUT"
echo "built $OUTPUT ($MODULE, $ARCH, $SAT_MODE, $INL_DESC)"
echo "usage: $OUTPUT [--work-mb <MB>] [--fuel <N>] [-n|--no-model] <input.cnf | ->"
