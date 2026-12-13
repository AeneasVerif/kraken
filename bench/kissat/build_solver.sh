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
# runs a strict ELF64 verifier (`readelf`/`objdump`: global `PT_LOAD` W^X, NX `GNU_STACK`,
# exact `GLOBAL FUNC kissat_solve_bytes` symbol binding, verbatim `.text` bytes at the mapped
# `R E` `PT_LOAD` file offset, and `main` -> `kissat_solve_bytes` call target), and writes
# `<output_bin>.text.sha256`.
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
VERIFY_ELF=0
VERIFY_BIN=""
VERIFY_TEXT=""
VERIFY_ENTRY=""

verify_certified_elf() {
  local bin="$1" text="$2" entry_off="$3" arch="$4"
  command -v readelf >/dev/null 2>&1 || {
    echo "ERROR: readelf is required to verify certified ELF binary '$bin'" >&2
    return 1
  }
  local hdr phdrs syms
  hdr="$(readelf -hW "$bin")" || { echo "ERROR: readelf -hW failed on $bin" >&2; return 1; }
  phdrs="$(readelf -lW "$bin")" || { echo "ERROR: readelf -lW failed on $bin" >&2; return 1; }
  syms="$(readelf -sW "$bin")" || { echo "ERROR: readelf -sW failed on $bin" >&2; return 1; }

  local host_arch objdump_bin="" disasm="" require_disasm=0
  host_arch="$(uname -m)"
  if { [ "$arch" = x64 ] && [ "$host_arch" = x86_64 ]; } || \
     { [ "$arch" = arm64 ] && [ "$host_arch" = aarch64 ]; }; then
    require_disasm=1
  fi
  if [ -n "${OBJDUMP:-}" ] && command -v "$OBJDUMP" >/dev/null 2>&1; then
    objdump_bin="$OBJDUMP"
  elif [ "$require_disasm" = 1 ] && command -v objdump >/dev/null 2>&1; then
    objdump_bin="objdump"
  elif [ "$arch" = arm64 ] && command -v aarch64-linux-gnu-objdump >/dev/null 2>&1; then
    objdump_bin="aarch64-linux-gnu-objdump"
  elif [ "$arch" = x64 ] && command -v x86_64-linux-gnu-objdump >/dev/null 2>&1; then
    objdump_bin="x86_64-linux-gnu-objdump"
  elif command -v llvm-objdump >/dev/null 2>&1; then
    objdump_bin="llvm-objdump"
  fi
  if [ -n "$objdump_bin" ]; then
    disasm="$("$objdump_bin" -d --disassemble=main "$bin")" || {
      echo "ERROR: $objdump_bin -d --disassemble=main failed on $bin" >&2
      return 1
    }
  elif [ "$require_disasm" = 1 ]; then
    echo "ERROR: objdump is required to verify main -> kissat_solve_bytes call on native $arch" >&2
    return 1
  else
    echo "NOTE: cross-arch objdump not found for $arch on $host_arch; skipping disassembly check" >&2
  fi

  python3 - "$bin" "$text" "$entry_off" "$arch" "$hdr" "$phdrs" "$syms" "$disasm" <<'PY'
import re
import sys

bin_path, text_path, entry_s, arch, hdr, phdrs, syms, disasm = sys.argv[1:9]
entry_off = int(entry_s, 0)
text = open(text_path, "rb").read()
binary = open(bin_path, "rb").read()

def fail(msg: str) -> None:
    sys.stderr.write(f"ERROR: certified ELF verification failed: {msg}\n")
    sys.exit(1)

if not text:
    fail("certified .text byte blob is empty")
if entry_off < 0 or entry_off >= len(text):
    fail(f"entry offset {entry_off:#x} out of range for .text ({len(text)} B)")

# 1. ELF64 little-endian executable/PIE header and machine check.
if not re.search(r"^\s*Class:\s+ELF64\b", hdr, re.M):
    fail("binary is not ELF64")
if not re.search(r"^\s*Data:\s+2's complement, little endian\b", hdr, re.M):
    fail("binary is not little-endian ELF")
if not re.search(r"^\s*Type:\s+(EXEC|DYN)\b", hdr, re.M):
    fail("binary is neither ET_EXEC nor ET_DYN")
want_mach = "X86-64" if arch == "x64" else "AArch64"
if not re.search(rf"^\s*Machine:\s+.*{re.escape(want_mach)}\b", hdr, re.M):
    fail(f"ELF machine does not match expected arch {arch} ({want_mach})")

# 2. Program headers: global PT_LOAD W^X and non-executable GNU_STACK.
ph_re = re.compile(
    r"^\s*(LOAD|GNU_STACK)\s+"
    r"(0x[0-9a-fA-F]+)\s+(0x[0-9a-fA-F]+)\s+(0x[0-9a-fA-F]+)\s+"
    r"(0x[0-9a-fA-F]+)\s+(0x[0-9a-fA-F]+)\s+"
    r"([RWE ]+?)\s+(0x[0-9a-fA-F]+)\s*$"
)
pt_loads = []
for line in phdrs.splitlines():
    m = ph_re.match(line)
    if not m:
        continue
    ptype = m.group(1)
    p_offset = int(m.group(2), 16)
    p_vaddr = int(m.group(3), 16)
    p_filesz = int(m.group(5), 16)
    p_memsz = int(m.group(6), 16)
    flags = "".join(m.group(7).split())
    if ptype == "GNU_STACK":
        if "E" in flags:
            fail(f"GNU_STACK segment is executable (flags={flags!r})")
    elif ptype == "LOAD":
        if "W" in flags and "E" in flags:
            fail(
                f"W^X violation: PT_LOAD at vaddr={p_vaddr:#x} has both W and E "
                f"(flags={flags!r})"
            )
        pt_loads.append((p_offset, p_vaddr, p_filesz, p_memsz, flags))

if not pt_loads:
    fail("no PT_LOAD segments found in readelf -lW output")

# 3. Exact symbol table binding in .symtab.
sym_re = re.compile(
    r"^\s*\d+:\s+([0-9a-fA-F]+)\s+(\d+|0x[0-9a-fA-F]+)\s+"
    r"(\S+)\s+(\S+)\s+(\S+)\s+(\S+)\s+(\S+)\s*$"
)
in_symtab = False
kissat_syms = []
main_syms = []
for line in syms.splitlines():
    if line.startswith("Symbol table "):
        in_symtab = "'.symtab'" in line
        continue
    if not in_symtab:
        continue
    m = sym_re.match(line)
    if not m:
        continue
    val = int(m.group(1), 16)
    stype, sbind, svis, sndx, sname = m.group(3), m.group(4), m.group(5), m.group(6), m.group(7)
    if sname == "kissat_solve_bytes":
        kissat_syms.append((val, stype, sbind, svis, sndx))
    elif sname == "main":
        main_syms.append((val, stype, sbind, svis, sndx))

if len(kissat_syms) != 1:
    fail(f"expected unique 'kissat_solve_bytes' in .symtab, found {kissat_syms!r}")
sym_vaddr, stype, sbind, _svis, sndx = kissat_syms[0]
if stype != "FUNC" or sbind != "GLOBAL" or not sndx.isdigit() or int(sndx) <= 0:
    fail(
        f"invalid kissat_solve_bytes binding: type={stype!r} bind={sbind!r} ndx={sndx!r} "
        f"(expected FUNC GLOBAL defined section)"
    )
if sym_vaddr < entry_off:
    fail(f"kissat_solve_bytes vaddr {sym_vaddr:#x} < entry_off {entry_off:#x}")
if not any(t == "FUNC" and n.isdigit() and int(n) > 0 for _, t, _, _, n in main_syms):
    fail(f"expected defined FUNC 'main' in .symtab, found {main_syms!r}")

# 4. Exact PT_LOAD R+E (non-W) placement and verbatim byte match at mapped file offset.
text_vaddr = sym_vaddr - entry_off
text_end = text_vaddr + len(text)
containing = [
    seg for seg in pt_loads
    if seg[1] <= text_vaddr and text_end <= seg[1] + seg[3]
]
if len(containing) != 1:
    fail(
        f"expected .text [{text_vaddr:#x}, {text_end:#x}) in a unique PT_LOAD segment, "
        f"matched {len(containing)}"
    )
p_offset, p_vaddr, p_filesz, _p_memsz, flags = containing[0]
if "R" not in flags or "E" not in flags or "W" in flags:
    fail(
        f"containing PT_LOAD at vaddr={p_vaddr:#x} has flags={flags!r} "
        f"(expected R+E and non-writable)"
    )
rel_off = text_vaddr - p_vaddr
if rel_off + len(text) > p_filesz:
    fail(
        f".text extends past PT_LOAD p_filesz ({rel_off + len(text):#x} > {p_filesz:#x})"
    )
text_foff = p_offset + rel_off
if text_foff + len(text) > len(binary):
    fail(f"mapped .text file range [{text_foff:#x}, {text_foff + len(text):#x}) exceeds EOF")
if binary[text_foff : text_foff + len(text)] != text:
    fail(
        f"bytes at mapped file offset {text_foff:#x} (vaddr {text_vaddr:#x}) "
        f"do not match certified .text"
    )
if binary.count(text) != 1:
    fail(f"certified .text byte sequence occurs {binary.count(text)} times (expected 1)")

# 5. Disassembly call-target verification: main directly calls kissat_solve_bytes at sym_vaddr.
if disasm:
    if arch == "x64":
        call_re = re.compile(rf"\bcallq?\s+(?:0x)?0*{sym_vaddr:x}\s+<kissat_solve_bytes>")
    else:
        call_re = re.compile(rf"\bbl\s+(?:0x)?0*{sym_vaddr:x}\s+<kissat_solve_bytes>")
    if not call_re.search(disasm):
        fail(
            f"objdump disassembly of main has no direct call to "
            f"{sym_vaddr:#x} <kissat_solve_bytes>"
        )

print(
    f"verified ELF64 ({arch}): PT_LOAD W^X OK ({len(pt_loads)} LOAD segs), "
    f"kissat_solve_bytes={sym_vaddr:#x} (GLOBAL FUNC), "
    f".text [{text_vaddr:#x}, {text_end:#x}) == file@{text_foff:#x} ({len(text)} B, R+E, ¬W)"
    + (", main->kissat_solve_bytes call OK" if disasm else "")
)
PY
}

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
    --verify-elf)
      [ $# -ge 4 ] || {
        echo "ERROR: --verify-elf requires <bin> <text> <entry_off>" >&2
        exit 2
      }
      VERIFY_ELF=1; VERIFY_BIN="$2"; VERIFY_TEXT="$3"; VERIFY_ENTRY="$4"; shift 4 ;;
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

if [ "$VERIFY_ELF" = 1 ]; then
  verify_certified_elf "$VERIFY_BIN" "$VERIFY_TEXT" "$VERIFY_ENTRY" "$ARCH"
  exit $?
fi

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
    MODULE=KissatFidelity; LEAN_MOD=Src.PlainMode
    EXPR=LeanQbe.T.Examples.Kissat.Src.PlainMode.kissatCfgModule ;;
  plain|kissatplain|plainmode|plain-mode)
    MODULE=Plain; LEAN_MOD=Src.PlainMode
    EXPR=LeanQbe.T.Examples.Kissat.Src.PlainMode.kissatCfgModule ;;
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
    CFLAGS_SAT=(-DKISSAT_CLI_DEFAULT_PLAIN=1)
    SAT_MODE="SAT+UNSAT (--plain)"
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
  verify_certified_elf "$TMP/kissat-leanqbe" "$TMP/solver.text" "$ENTRY_OFF" "$ARCH" || exit 1
  TEXT_SHA="$(sha256sum "$TMP/solver.text" | cut -d' ' -f1)"
  TEXT_LEN="$(wc -c <"$TMP/solver.text" | tr -d ' ')"
  mkdir -p "$(dirname "$OUTPUT")"
  mv "$TMP/kissat-leanqbe" "$OUTPUT"
  printf '%s  .text (%s B, %s, %s)\n' "$TEXT_SHA" "$TEXT_LEN" "$FEMIT" "$ARCH" \
    >"$OUTPUT.text.sha256"
  echo "built $OUTPUT ($MODULE, $ARCH, $SAT_MODE, emit=obj-certified)"
  echo "certified bytes: $OBJ_THM (+ $EQ_THM); .text sha256 $TEXT_SHA ($TEXT_LEN B)" \
    "-> $OUTPUT.text.sha256"
  echo "usage: $OUTPUT [--plain|--default] [--work-mb <MB>] [--fuel <N>] [-n|--no-model] <input.cnf | ->"
  exit 0
fi

if [ "$ARCH" = x64 ]; then ISA=x64Isa; else ISA=armIsa; fi
USE_CERT_HINTS=0
if [ "$INLINE_MAX" -gt 0 ]; then
  FNS_EXPR="(($EXPR).optInline $INLINE_MAX).fns"
  INL_DESC="inline-max=$INLINE_MAX"
else
  if [ -f "$ROOT/LeanQbe/T/Examples/Kissat/Build/$ARCH_DIR/FEmitData.lean" ] && \
     [ -f "$ROOT/LeanQbe/T/Examples/Kissat/Build/Oracle/$ARCH_DIR/PlainMode.lean" ]; then
    USE_CERT_HINTS=1
    IMPORTS="$IMPORTS
import LeanQbe.T.Examples.Kissat.Build.$ARCH_DIR.FEmitData
import LeanQbe.T.Examples.Kissat.Build.Oracle.$ARCH_DIR.PlainMode"
    LAKE_EXTRA+=(
      "LeanQbe.T.Examples.Kissat.Build.$ARCH_DIR.FEmitData"
      "LeanQbe.T.Examples.Kissat.Build.Oracle.$ARCH_DIR.PlainMode"
    )
    FNS_EXPR="(LeanQbe.T.Examples.Kissat.Build.$ARCH_DIR.FEmitData.fns ++ ((LeanQbe.T.Examples.Kissat.Src.Config.fns ++ LeanQbe.T.Examples.Kissat.Src.PlainMode.fns).map fun fn => (fn.inline []).renorm))"
    HINTS_EXPR="(LeanQbe.T.Examples.Kissat.Build.$ARCH_DIR.FEmitData.hints ++ LeanQbe.T.Examples.Kissat.Build.Oracle.$ARCH_DIR.PlainMode.hints)"
    INL_DESC="inline-plan=fullPlan+PlainMode-oracle"
  elif [ -f "$ROOT/LeanQbe/T/Examples/Kissat/Src/InlPolicy.lean" ]; then
    IMPORTS="$IMPORTS
import LeanQbe.T.MainInline
import LeanQbe.T.Examples.Kissat.Src.InlPolicy"
    LAKE_EXTRA+=(LeanQbe.T.MainInline LeanQbe.T.Examples.Kissat.Src.InlPolicy)
    FNS_EXPR="((LeanQbe.T.Examples.Kissat.Src.Full.kissatModule.optInlinePolicy LeanQbe.T.Examples.Kissat.Src.InlPolicy.kissatInlPolicy).fns ++ LeanQbe.T.Examples.Kissat.Src.Config.fns ++ LeanQbe.T.Examples.Kissat.Src.PlainMode.fns)"
    INL_DESC="inline-policy=kissatInlPolicy+PlainMode"
  else
    FNS_EXPR="($EXPR).fns"
    INL_DESC="inline-max=0"
  fi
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
if [ "$USE_CERT_HINTS" = 1 ]; then
  COMPILE_STMT="let dirs ← match compileModule $ISA $LEGAL $TGT.frame.raBytes [] [] 0 fns $HINTS_EXPR with
    | .ok (d, _) => pure d
    | .error e => throw (IO.userError s!\"compileModule: {e}\")"
else
  COMPILE_STMT="let dirs ← match Driver.compileFns $TGT.toIsa $LEGAL fns with
    | .ok d => pure d
    | .error e => throw (IO.userError e)"
fi
cat >"$TMP/Emit.lean" <<LEAN
import LeanQbe.T.Examples.Kissat.$LEAN_MOD
import LeanQbe.T.Opt
import LeanQbe.T.Driver
$IMPORTS

$OPENS

def main (args : List String) : IO Unit := do
  let [out] := args | throw (IO.userError "usage: <out.s>")
  let fns := $FNS_EXPR
  $COMPILE_STMT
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
echo "usage: $OUTPUT [--plain|--default] [--work-mb <MB>] [--fuel <N>] [-n|--no-model] <input.cnf | ->"
