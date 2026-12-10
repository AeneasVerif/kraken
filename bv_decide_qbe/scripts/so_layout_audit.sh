#!/usr/bin/env bash
set -euo pipefail

# Test-time / CI live-.so audit for bv_decide_qbe:
#   1. Builds libkissat_qbe, BvDecideQbeNative:shared, BvDecideQbePlugin:shared, and LeanQbe host proofs.
#   2. Verifies libkissat_qbe.so path matches what Lake / BvDecideQbeNative*.so loads.
#   3. Runs binary_layout_x64! on the live .so -> closes kb_x64_unsat_of_host (<= std3 axioms).
#   4. Checks 1:1 instruction count and mnemonic parity between kissat_solver.s and libkissat_qbe.so.
#   5. Cross-emits and cross-compiles Arm64 .so (if aarch64-linux-gnu-gcc is present) and runs
#      binary_layout_arm64! + kb_arm64_unsat_of_host (<= std3) + Arm64 mnemonic parity.
#   6. Supports optional --arisca, --cec, and --strict-clean flags; leaves zero repo artifacts.

BVDQ_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
ROOT="$(cd "$BVDQ_DIR/.." && pwd)"

AUDIT_ARISCA=0
AUDIT_CEC=0
STRICT_CLEAN=0
SKIP_ARM64=0

while [ $# -gt 0 ]; do
  case "$1" in
    --arisca)
      AUDIT_ARISCA=1
      shift
      ;;
    --cec)
      AUDIT_CEC=1
      shift
      ;;
    --strict-clean)
      STRICT_CLEAN=1
      shift
      ;;
    --skip-arm64)
      SKIP_ARM64=1
      shift
      ;;
    -h|--help)
      cat <<'EOF'
Usage: bv_decide_qbe/scripts/so_layout_audit.sh [--arisca] [--cec] [--strict-clean] [--skip-arm64]
EOF
      exit 0
      ;;
    *)
      echo "ERROR: unknown argument: $1" >&2
      exit 2
      ;;
  esac
done

STATUS_BEFORE="$(git -C "$ROOT" status --porcelain --untracked-files=all)"

TMP_DIR="$(mktemp -d "${TMPDIR:-/tmp}/bvdq-so-audit.XXXXXX")"
trap 'rm -rf "$TMP_DIR"' EXIT

# shellcheck source=../../scripts/common.sh
source "$ROOT/scripts/common.sh"

LEAN_SCOPE=()
build_cgroup_cmd LEAN_SCOPE "${BVDQ_MEM_MAX:-16G}" "" leanqbe-builds.slice -- \
  env -u LAKE_CACHE_DIR LAKE_ARTIFACT_CACHE=true LAKE_RESTORE_ARTIFACTS=true "LEAN_NUM_THREADS=${BVDQ_THREADS:-2}"

BVDQ_SCOPE=()
build_cgroup_cmd BVDQ_SCOPE "${BVDQ_MEM_MAX:-16G}" "" leanqbe-builds.slice -- \
  env -u LAKE_CACHE_DIR LAKE_ARTIFACT_CACHE=true LAKE_RESTORE_ARTIFACTS=true "LEAN_NUM_THREADS=${BVDQ_THREADS:-1}"

echo "== [1/6] Build LeanQbe binary_layout + PlanFidelity targets & bv_decide_qbe .so targets =="
cd "$ROOT"
timeout 1200 "${LEAN_SCOPE[@]}" lake build --wfail \
  LeanQbe.T.BinaryLayoutElab \
  LeanQbe.T.Amd64.BinaryLayout \
  LeanQbe.T.Arm64.BinaryLayout \
  LeanQbe.T.MainCertBinaryHost \
  LeanQbe.T.Amd64.BitblastPlanFidelity \
  LeanQbe.T.Arm64.BitblastPlanFidelity \
  LeanQbe.T.Examples.Bitblast.Build.Arm64.KEmitData \
  LeanQbe.T.Arm64.Isa \
  LeanQbe.T.Arm64.AsmV2.ElfLower \
  Kraken.AArch64.Print

cd "$BVDQ_DIR"
timeout 1200 "${BVDQ_SCOPE[@]}" lake build libkissat_qbe bvdq_native_shared BvDecideQbePlugin:shared

echo "== [2/6] Verify live libkissat_qbe.so path, linkage & verbatim .text byte audit =="
SO="$(realpath "$BVDQ_DIR/.lake/build/lib/libkissat_qbe.so")"
AR_X64="$BVDQ_DIR/.lake/build/lib/libkissat_qbe.a"
OBJ_X64="$BVDQ_DIR/.lake/build/c/kissat_solver.o"
test -f "$SO"
test -f "$AR_X64"
test -f "$OBJ_X64"
echo "live libkissat_qbe.so: $SO"

timeout 60 python3 -B "$BVDQ_DIR/scripts/check_obj_text_parity.py" \
  --arch x64 \
  --obj "$OBJ_X64" \
  --export bv_solve_bytes \
  --ar "$AR_X64" --ar-member kissat_solver.o \
  --so "$SO" \
  --so-export bv_solve_bytes

timeout 60 python3 -B - "$BVDQ_DIR" "$SO" <<'PY'
import json
import pathlib
import subprocess
import sys

bvdq_dir = Path = pathlib.Path(sys.argv[1])
expected_so = pathlib.Path(sys.argv[2]).resolve()

# 1. Verify exported symbols on libkissat_qbe.so (zero C shim exports)
nm_so = subprocess.check_output(["nm", "-D", "--defined-only", str(expected_so)], text=True)
so_syms = {ln.split()[-1] for ln in nm_so.splitlines() if ln.strip()}
for req in ("bv_solve_bytes",):
    if req not in so_syms:
        raise SystemExit(f"ERROR: {expected_so} missing expected symbol '{req}'")
for legacy in ("leanqbe_alloc_work_buf", "leanqbe_solve_bv_bytes"):
    if legacy in so_syms:
        raise SystemExit(f"ERROR: {expected_so} still exports legacy C shim '{legacy}'")

# 2. Verify native/plugin .so libraries exist and check readelf -d / ldd + direct bv_solve_bytes import
native_sos = sorted(bvdq_dir.glob(".lake/build/lib/lib*BvDecideQbeNative*.so"))
plugin_sos = sorted(bvdq_dir.glob(".lake/build/lib/lib*BvDecideQbePlugin*.so"))
if not native_sos:
    raise SystemExit("ERROR: no lib*BvDecideQbeNative*.so found under .lake/build/lib")

for nso in native_sos:
    nm_nat = subprocess.check_output(["nm", "-D", "-u", str(nso)], text=True)
    undef = {ln.split()[-1] for ln in nm_nat.splitlines() if ln.strip()}
    for req in ("bv_solve_bytes",):
        if req not in undef:
            raise SystemExit(f"ERROR: {nso} does not reference verified symbol '{req}'")

for so_cand in [*native_sos, *plugin_sos]:
    re_out = subprocess.check_output(["readelf", "-d", str(so_cand)], text=True)
    ldd_out = subprocess.check_output(["ldd", str(so_cand)], text=True)
    if "not found" in ldd_out:
        raise SystemExit(f"ERROR: unresolved dynamic dependency in {so_cand}:\n{ldd_out}")
    if "libkissat_qbe.so" in re_out or "libkissat_qbe.so" in ldd_out:
        matched = False
        for ln in ldd_out.splitlines():
            if "libkissat_qbe.so" in ln and "=>" in ln:
                rhs = ln.split("=>", 1)[1].strip().split()[0]
                if pathlib.Path(rhs).resolve() != expected_so:
                    raise SystemExit(
                        f"ERROR: {so_cand} resolves libkissat_qbe.so to {rhs}, expected {expected_so}"
                    )
                matched = True
        if not matched:
            raise SystemExit(f"ERROR: failed to resolve libkissat_qbe.so in ldd of {so_cand}")

# 3. Verify Lake's dynlib wiring (lake query + lake setup-file) resolves to the exact same realpath
q_out = subprocess.check_output(["lake", "query", "libkissat_qbe"], cwd=bvdq_dir, text=True).strip()
if pathlib.Path(q_out).resolve() != expected_so:
    raise SystemExit(f"ERROR: lake query libkissat_qbe={q_out!r} != {expected_so}")

for probe in ("BvDecideQbe/Tactic.lean", "BvDecideQbeTest/FfiTest.lean"):
    setup_raw = subprocess.check_output(["lake", "setup-file", probe], cwd=bvdq_dir, text=True)
    setup = json.loads(setup_raw)
    dynlibs = [pathlib.Path(p).resolve() for p in setup.get("dynlibs", [])]
    if expected_so not in dynlibs:
        raise SystemExit(
            f"ERROR: lake setup-file {probe} dynlibs {dynlibs} missing {expected_so}"
        )

print(
    f"linkage OK: {expected_so} matches readelf/ldd + Lake dynlibs "
    f"(native={[p.name for p in native_sos]})"
)
PY

echo "== [3/6] Live x64 binary_layout_x64! + kb_x64_unsat_of_host + #print axioms =="
cat > "$TMP_DIR/verify_x64.lean" <<EOF
import LeanQbe.T.BinaryLayoutElab
import LeanQbe.T.Amd64.BinaryLayout
import LeanQbe.T.MainCertBinaryHost
import LeanQbe.T.Amd64.BitblastPlanFidelity

set_option autoImplicit false

open Std.Sat Std.Tactic.BVDecide
open LeanQbe.T LeanQbe.T.Amd64
open LeanQbe.T.Examples.Bitblast.Spec
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Build.Amd64.KLinked
open LeanQbe.T.Amd64.BitblastPlanFidelity

private noncomputable abbrev kbProg : _root_.Program := kbCert.code

binary_layout_x64! kbSo "$SO" for kbProg
  (absorbPadding := true) (interiorPadding := true)
  (labels := false) (compileDefs := false)

theorem kbSo_vma_nonzero : kbSoStart ≠ 0 := by decide

theorem kbSo_labelsUnique : @_root_.Host.LabelsUnique kbSoHost :=
  kbCert.labelsUnique_of_prog kbSoHost kbSoHost_prog

section
attribute [local instance] kbSoLayout kbSoHost

theorem bvdq_live_so_unsat_sound
    (progPtr progLen workPtr workCap fuel : BitVec 64)
    (progBytes : List UInt8) (m : _root_.Mem 64) (Rm R : _root_.Mem 64 → Prop)
    (s : _root_.MachineData) (ra : Int64)
    (hplen : progLen.toNat = progBytes.length)
    (hm : (bytes progPtr progBytes ⋆ region workPtr workCap.toNat ⋆ Rm) m)
    (hrdi : s.regs.get64 .rdi = progPtr)
    (hrsi : s.regs.get64 .rsi = progLen)
    (hrdx : s.regs.get64 .rdx = workPtr)
    (hrcx : s.regs.get64 .rcx = workCap)
    (hr8 : s.regs.get64 .r8 = fuel)
    (hsp : (s.regs.get64 .rsp + 8#64).toNat % 16 = 0)
    (hmem : s.dmem =⋆ Eq m ⋆
      (region (s.regs.get64 .rsp - BitVec.ofNat 64 (kbCert.bound "bv_solve_bytes"))
          (kbCert.bound "bv_solve_bytes") ⋆
        cell64 (s.regs.get64 .rsp) ra.toBitVec) ⋆ R) :
    Eventually (_root_.step1 _root_.Host.exe)
      (fun st => st.pc = ra ∧
        (∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15],
          st.data.regs.get64 r = s.regs.get64 r) ∧
        st.data.regs.get64 .rsp = s.regs.get64 .rsp + 8#64 ∧
        ∃ m',
          (bytes progPtr progBytes ⋆ region workPtr workCap.toNat ⋆ Rm) m' ∧
          (st.data.regs.get64 .rax = 20#64 →
            ∀ prog : BVLogicalExpr, BVProg.parse progBytes = some prog → prog.Unsat) ∧
          (bvSolveTrivialUnsatCond progPtr progBytes workPtr workCap fuel →
            st.data.regs.get64 .rax = 20#64) ∧
          (st.data.dmem =⋆ Eq m' ⋆
            region (s.regs.get64 .rsp - BitVec.ofNat 64 (kbCert.bound "bv_solve_bytes"))
              (kbCert.bound "bv_solve_bytes" + 8) ⋆ R))
      ⟨s, Labels.label! "bv_solve_bytes"⟩ :=
  kb_x64_unsat_of_host (hh := kbSoHost) 0
    (by simp [List.IsInfixAt, kbSoHost_prog]) kbSo_labelsUnique
    progPtr progLen workPtr workCap fuel progBytes m Rm R s ra
    hplen hm hrdi hrsi hrdx hrcx hr8 hsp hmem

end

/-- info: 'bvdq_live_so_unsat_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bvdq_live_so_unsat_sound
EOF

cd "$ROOT"
T_X64_START="$(date +%s%3N)"
timeout 1800 "${LEAN_SCOPE[@]}" lake env lean -DwarningAsError=true "$TMP_DIR/verify_x64.lean"
T_X64_END="$(date +%s%3N)"
echo "x64 live .so audit elapsed: $((T_X64_END - T_X64_START)) ms"

echo "== [4/6] x64 .text byte-exact audit vs llvm-mc + mnemonic parity =="
(cd "$BVDQ_DIR" && timeout 600 "${LEAN_SCOPE[@]}" lake env lean --run "$BVDQ_DIR/c/EmitX64.lean" --target kissat --mode asm "$TMP_DIR/kissat_x64_ref.s")
timeout 60 llvm-mc -triple=x86_64 -filetype=obj -o "$TMP_DIR/kissat_x64_llvm.o" "$TMP_DIR/kissat_x64_ref.s"
timeout 60 python3 -B "$BVDQ_DIR/scripts/check_obj_text_parity.py" \
  --arch x64 --obj "$OBJ_X64" --export bv_solve_bytes --ref-obj "$TMP_DIR/kissat_x64_llvm.o"
timeout 60 python3 -B "$BVDQ_DIR/scripts/check_so_mnemonics.py" \
  --arch x64 --asm "$TMP_DIR/kissat_x64_ref.s" --so "$SO"

if [ "$SKIP_ARM64" -eq 0 ]; then
  echo "== [5/6] Arm64 cross-audit: verified emit_obj + ld.lld + binary_layout_arm64! + .text byte-exact & mnemonic parity =="
  cd "$ROOT"
  LEAN_LLD="$(lean --print-prefix)/bin/ld.lld"
  (cd "$BVDQ_DIR" && timeout 600 "${LEAN_SCOPE[@]}" lake env lean --run "$BVDQ_DIR/c/EmitArm64.lean" --target kissat --mode obj "$TMP_DIR/kissat_arm64.o")
  timeout 60 "$LEAN_LLD" -shared -o "$TMP_DIR/libkb_arm64.so" "$TMP_DIR/kissat_arm64.o"
  (cd "$BVDQ_DIR" && timeout 600 "${LEAN_SCOPE[@]}" lake env lean --run "$BVDQ_DIR/c/EmitArm64.lean" --target kissat --mode asm "$TMP_DIR/kissat_arm64_ref.s")
  ARM_REF_ARGS=()
  if command -v aarch64-linux-gnu-as >/dev/null 2>&1; then
    timeout 60 aarch64-linux-gnu-as -o "$TMP_DIR/kissat_arm64_gas.o" "$TMP_DIR/kissat_arm64_ref.s"
    ARM_REF_ARGS=(--ref-obj "$TMP_DIR/kissat_arm64_gas.o")
  fi
  timeout 60 python3 -B "$BVDQ_DIR/scripts/check_obj_text_parity.py" \
    --arch arm64 --obj "$TMP_DIR/kissat_arm64.o" --export bv_solve_bytes \
    --so "$TMP_DIR/libkb_arm64.so" "${ARM_REF_ARGS[@]}"

  cat > "$TMP_DIR/verify_arm64.lean" <<EOF
import LeanQbe.T.BinaryLayoutElab
import LeanQbe.T.Arm64.BinaryLayout
import LeanQbe.T.MainCertBinaryHost
import LeanQbe.T.Arm64.BitblastPlanFidelity

set_option autoImplicit false

open Std.Sat Std.Tactic.BVDecide
open LeanQbe.T LeanQbe.T.Arm64
open LeanQbe.T.Examples.Bitblast.Spec
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Build.Arm64.KLinked
open LeanQbe.T.Arm64.BitblastPlanFidelity

private noncomputable abbrev kbArmProg : _root_.Program := kbCert.code

binary_layout_arm64! kbArmSo "$TMP_DIR/libkb_arm64.so" for kbArmProg
  (absorbPadding := true) (interiorPadding := true)
  (labels := false) (compileDefs := false)

theorem kbArmSo_vma_nonzero : kbArmSoStart ≠ 0 := by decide

theorem kbArmSo_labelsUnique : @_root_.Host.LabelsUnique kbArmSoHost :=
  kbCert.labelsUnique_of_prog kbArmSoHost kbArmSoHost_prog

section
attribute [local instance] kbArmSoLayout kbArmSoHost

theorem bvdq_live_arm64_so_unsat_sound
    (progPtr progLen workPtr workCap fuel : BitVec 64)
    (progBytes : List UInt8) (m : _root_.Mem 64) (Rm R : _root_.Mem 64 → Prop)
    (s : _root_.MachineData) (ra : Int64)
    (hplen : progLen.toNat = progBytes.length)
    (hm : (bytes progPtr progBytes ⋆ region workPtr workCap.toNat ⋆ Rm) m)
    (hx0 : (s.regs.getXReg .X0).toBitVec = progPtr)
    (hx1 : (s.regs.getXReg .X1).toBitVec = progLen)
    (hx2 : (s.regs.getXReg .X2).toBitVec = workPtr)
    (hx3 : (s.regs.getXReg .X3).toBitVec = workCap)
    (hx4 : (s.regs.getXReg .X4).toBitVec = fuel)
    (hra : s.regs.X30 = ra.toUInt64) (hsp : s.regs.SP.toNat % 16 = 0)
    (hmem : s.dmem =⋆ Eq m ⋆
      region (s.regs.SP.toBitVec - BitVec.ofNat 64 (kbCert.bound "bv_solve_bytes"))
        (kbCert.bound "bv_solve_bytes") ⋆ R) :
    Eventually (_root_.step1 _root_.Host.exe)
      (fun st => st.pc = ra ∧
        (∀ r ∈ [XReg.X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28, .X29],
          st.data.regs.getXReg r = s.regs.getXReg r) ∧
        st.data.regs.SP = s.regs.SP ∧
        ∃ m',
          (bytes progPtr progBytes ⋆ region workPtr workCap.toNat ⋆ Rm) m' ∧
          ((st.data.regs.getXReg .X0).toBitVec = 20#64 →
            ∀ prog : BVLogicalExpr, BVProg.parse progBytes = some prog → prog.Unsat) ∧
          (bvSolveTrivialUnsatCond progPtr progBytes workPtr workCap fuel →
            (st.data.regs.getXReg .X0).toBitVec = 20#64) ∧
          (st.data.dmem =⋆ Eq m' ⋆
            region (s.regs.SP.toBitVec - BitVec.ofNat 64 (kbCert.bound "bv_solve_bytes"))
              (kbCert.bound "bv_solve_bytes") ⋆ R))
      ⟨s, Labels.label! "bv_solve_bytes"⟩ :=
  kb_arm64_unsat_of_host (hh := kbArmSoHost) 0
    (by simp [List.IsInfixAt, kbArmSoHost_prog]) kbArmSo_labelsUnique
    progPtr progLen workPtr workCap fuel progBytes m Rm R s ra
    hplen hm hx0 hx1 hx2 hx3 hx4 hra hsp hmem

end

/-- info: 'bvdq_live_arm64_so_unsat_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bvdq_live_arm64_so_unsat_sound
EOF

  T_ARM_START="$(date +%s%3N)"
  timeout 1800 "${LEAN_SCOPE[@]}" lake env lean -DwarningAsError=true "$TMP_DIR/verify_arm64.lean"
  T_ARM_END="$(date +%s%3N)"
  echo "arm64 live .so audit elapsed: $((T_ARM_END - T_ARM_START)) ms"

  timeout 60 python3 -B "$BVDQ_DIR/scripts/check_so_mnemonics.py" \
    --arch arm64 --asm "$TMP_DIR/kissat_arm64_ref.s" --so "$TMP_DIR/libkb_arm64.so"
else
  echo "== [5/6] Skipping Arm64 cross-audit (--skip-arm64). =="
fi

if [ "$AUDIT_ARISCA" -eq 1 ]; then
  echo "== [--arisca] Auditing bundled libarisca_qbe.so (arisca_host.o + arisca_guest.o) against baCert =="
  if grep -q 'target libarisca_qbe' "$BVDQ_DIR/lakefile.lean" && \
      [ -f "$ROOT/LeanQbe/T/Amd64/BitblastAriscaCert.lean" ]; then
    cd "$ROOT"
    ARISCA_LEAN_MODS=(
      LeanQbe.T.Examples.Arisca.Build.GuestEmit
      LeanQbe.T.Examples.Arisca.Build.Oracle.Amd64.WasmGuestHints
      LeanQbe.T.Examples.Bitblast.Build.Amd64.ALinked
      LeanQbe.T.Amd64.BitblastAriscaCert
    )
    if [ "$SKIP_ARM64" -eq 0 ]; then
      ARISCA_LEAN_MODS+=(
        LeanQbe.T.Examples.Arisca.Build.Oracle.Arm64.WasmGuestHints
        LeanQbe.T.Examples.Bitblast.Build.Arm64.AEmitData
        LeanQbe.T.Examples.Bitblast.Build.Arm64.ALinked
        LeanQbe.T.Arm64.BitblastAriscaCert
        LeanQbe.T.Driver
        LeanQbe.T.TopoSort
        LeanQbe.T.Wasm.Pipeline
      )
    fi
    timeout 1200 "${LEAN_SCOPE[@]}" lake build --wfail "${ARISCA_LEAN_MODS[@]}"
    cd "$BVDQ_DIR"
    timeout 1200 "${BVDQ_SCOPE[@]}" lake build libarisca_qbe bvdq_arisca_shared
    AR_SO="$(realpath "$BVDQ_DIR/.lake/build/lib/libarisca_qbe.so")"
    AR_AR="$BVDQ_DIR/.lake/build/lib/libarisca_qbe.a"
    AR_HOST_OBJ="$BVDQ_DIR/.lake/build/c/arisca_host.o"
    AR_GUEST_OBJ="$BVDQ_DIR/.lake/build/c/arisca_guest.o"
    test -f "$AR_SO"
    test -f "$AR_AR"
    test -f "$AR_HOST_OBJ"
    test -f "$AR_GUEST_OBJ"

    if readelf -d "$AR_SO" | grep -q TEXTREL; then
      echo "ERROR: TEXTREL found in $AR_SO" >&2
      exit 1
    fi
    if objdump -d "$AR_SO" | grep -qE '<(wasm_fn_|arisca_wasm_|arisca_full_|arisca_check_|bv_|ar_).*@plt>'; then
      echo "ERROR: internal @plt call found in $AR_SO" >&2
      objdump -d "$AR_SO" | grep -E '<(wasm_fn_|arisca_wasm_|arisca_full_|arisca_check_|bv_|ar_).*@plt>' | head -n 10 >&2
      exit 1
    fi
    if nm -D --defined-only "$AR_SO" | grep -qE '\b(bv_solve_bytes_art|bv_bitblast_to_amit|arisca_check_amit_bytes)\b'; then
      echo "ERROR: retired legacy .art/AMIT symbol still exported from $AR_SO" >&2
      exit 1
    fi

    cd "$ROOT"
    (cd "$BVDQ_DIR" && timeout 600 "${LEAN_SCOPE[@]}" lake env lean --run "$BVDQ_DIR/c/EmitX64.lean" --target arisca --mode asm "$TMP_DIR/arisca_x64_ref.s")
    timeout 60 llvm-mc -triple=x86_64 -filetype=obj -o "$TMP_DIR/arisca_x64_llvm.o" "$TMP_DIR/arisca_x64_ref.s"
    timeout 60 python3 -B "$BVDQ_DIR/scripts/check_obj_text_parity.py" \
      --arch x64 --obj "$AR_HOST_OBJ" \
      --allow-extern-reloc arisca_wasm_solve_aig \
      --export bv_solve_bytes_arisca --export arisca_full_solve_and_check_aig \
      --export arisca_full_solve_and_check_bytes --export arisca_check_bytes \
      --ar "$AR_AR" --ar-member arisca_host.o \
      --so "$AR_SO" \
      --so-export bv_solve_bytes_arisca --so-export arisca_full_solve_and_check_aig \
      --so-export arisca_full_solve_and_check_bytes --so-export arisca_check_bytes \
      --ref-obj "$TMP_DIR/arisca_x64_llvm.o"
    timeout 60 python3 -B "$BVDQ_DIR/scripts/check_obj_text_parity.py" \
      --arch x64 --obj "$AR_GUEST_OBJ" \
      --export arisca_wasm_solve_aig \
      --ar "$AR_AR" --ar-member arisca_guest.o \
      --so "$AR_SO" \
      --so-export arisca_wasm_solve_aig
    cat > "$TMP_DIR/verify_arisca_x64.lean" <<EOF
import LeanQbe.T.BinaryLayout
import LeanQbe.T.BinaryLayoutElab
import LeanQbe.T.Amd64.BinaryLayout
import LeanQbe.T.MainCertBinaryHost
import LeanQbe.T.Amd64.BitblastAriscaCert

set_option autoImplicit false

open LeanQbe.T LeanQbe.T.Wasm LeanQbe.T.Amd64
open LeanQbe.T.Amd64.AriscaCertWasmFull
open LeanQbe.T.Amd64.BitblastAriscaCert
open LeanQbe.T.Examples.Bitblast.Build.Amd64.ALinked

private noncomputable abbrev baProg : _root_.Program := baCert.code

binary_layout_x64! baSo "$AR_SO" for baProg
  (absorbPadding := true) (interiorPadding := true)
  (labels := false) (compileDefs := false)

theorem baSo_vma_nonzero : baSoStart ≠ 0 := by decide

theorem baSo_labelsUnique : @_root_.Host.LabelsUnique baSoHost :=
  baCert.labelsUnique_of_prog baSoHost baSoHost_prog

theorem baSo_infix : baProg.IsInfixAt (@_root_.Host.prog baSoHost) 0 :=
  baCert.code_infix_of_prog baSoHost baSoHost_prog

section
attribute [local instance] baSoLayout baSoHost

theorem baSo_linked_certScc_fnSpec {maxBG : Nat}
    {cfg : WNormConfig} {bs : ByteArray} {wm : WModule} {qm topoMod : Module}
    (hdec : decodeNormalizeAndLowerWasm cfg bs = Except.ok (wm, qm))
    (haux : wm.auxBytes = 0)
    (hsub : ∀ f ∈ topoMod.fns, f ∈ qm.fns)
    {wf : WFunc} (hwf : wf ∈ wm.funcs)
    (hname : wf.name = "arisca_wasm_solve_aig") (hmem : wm.memory.isSome = true)
    (hft : wm.types[wf.typeIdx]?.getD {} =
      { params := [WValTy.i32, WValTy.i32, WValTy.i32],
        results := [WValTy.i32] })
    (hmemTopo : lowerFn wm wf ∈ topoMod.fns)
    (guestCert : LinkedCertScc x64Target x64Layout x64LegalTarget x64LabelClean
      topoMod [] [] 0 maxBG [])
    (hacyc : ∀ c ∈ guestCert.chunks, ∃ cc, c = Chunk.acyc cc)
    (hbound : guestCert.bound "arisca_wasm_solve_aig" ≤ wasmGuestStackBoundX64)
    (k_g : Nat) (hc_g : guestCert.code.IsInfixAt _root_.Host.prog k_g) :
    x64Target.Defined baSoHost "bv_solve_bytes_arisca" ∧
      x64Target.FnSpec baSoHost "bv_solve_bytes_arisca"
        LeanQbe.T.Examples.Bitblast.Spec.ArtSolver.bvSolveBytesAriscaSpec
        (baCert.bound "bv_solve_bytes_arisca") 0 :=
  ba_x64_linked_certScc_fnSpec hdec haux hsub hwf hname hmem hft hmemTopo guestCert hacyc
    hbound k_g 0 hc_g baSo_infix baSo_labelsUnique

end

/-- info: 'baSo_labelsUnique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms baSo_labelsUnique

/-- info: 'baSo_infix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms baSo_infix

/-- info: 'baSo_linked_certScc_fnSpec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms baSo_linked_certScc_fnSpec
EOF
    cd "$ROOT"
    timeout 1800 "${LEAN_SCOPE[@]}" lake env lean -DwarningAsError=true "$TMP_DIR/verify_arisca_x64.lean"
    timeout 60 python3 -B "$BVDQ_DIR/scripts/check_so_mnemonics.py" \
      --arch x64 --asm "$TMP_DIR/arisca_x64_ref.s" --so "$AR_SO"

    if [ "$SKIP_ARM64" -eq 0 ]; then
      echo "== [--arisca Arm64] Cross-emitting arisca_host/guest Arm64 + ld.lld -Bsymbolic + binary_layout_arm64! =="
      LEAN_LLD="$(lean --print-prefix)/bin/ld.lld"
      (cd "$BVDQ_DIR" && timeout 600 "${LEAN_SCOPE[@]}" lake env lean --run "$BVDQ_DIR/c/EmitArm64.lean" --target arisca --mode obj "$TMP_DIR/arisca_host_arm64.o")
      (cd "$BVDQ_DIR" && timeout 600 "${LEAN_SCOPE[@]}" lake env lean --run "$BVDQ_DIR/c/EmitArm64.lean" --target arisca_guest --mode obj "$TMP_DIR/arisca_guest_arm64.o")
      timeout 60 "$LEAN_LLD" -shared -Bsymbolic -o "$TMP_DIR/libarisca_arm64.so" \
        "$TMP_DIR/arisca_host_arm64.o" "$TMP_DIR/arisca_guest_arm64.o"
      (cd "$BVDQ_DIR" && timeout 600 "${LEAN_SCOPE[@]}" lake env lean --run "$BVDQ_DIR/c/EmitArm64.lean" --target arisca --mode asm "$TMP_DIR/arisca_arm64_ref.s")
      ARM_AR_REF=()
      if command -v aarch64-linux-gnu-as >/dev/null 2>&1; then
        timeout 60 aarch64-linux-gnu-as -o "$TMP_DIR/arisca_arm64_gas.o" "$TMP_DIR/arisca_arm64_ref.s"
        ARM_AR_REF=(--ref-obj "$TMP_DIR/arisca_arm64_gas.o")
      fi
      timeout 60 python3 -B "$BVDQ_DIR/scripts/check_obj_text_parity.py" \
        --arch arm64 --obj "$TMP_DIR/arisca_host_arm64.o" \
        --allow-extern-reloc arisca_wasm_solve_aig \
        --export bv_solve_bytes_arisca --export arisca_full_solve_and_check_aig \
        --export arisca_full_solve_and_check_bytes --export arisca_check_bytes \
        --so "$TMP_DIR/libarisca_arm64.so" "${ARM_AR_REF[@]}"
      timeout 60 python3 -B "$BVDQ_DIR/scripts/check_obj_text_parity.py" \
        --arch arm64 --obj "$TMP_DIR/arisca_guest_arm64.o" \
        --export arisca_wasm_solve_aig \
        --so "$TMP_DIR/libarisca_arm64.so"
      if llvm-objdump -d "$TMP_DIR/libarisca_arm64.so" | grep -qE '<(wasm_fn_|arisca_wasm_|arisca_full_|arisca_check_|bv_|ar_).*@plt>'; then
        echo "ERROR: internal @plt call found in $TMP_DIR/libarisca_arm64.so" >&2
        exit 1
      fi
      cat > "$TMP_DIR/verify_arisca_arm64.lean" <<EOF
import LeanQbe.T.BinaryLayout
import LeanQbe.T.BinaryLayoutElab
import LeanQbe.T.Arm64.BinaryLayout
import LeanQbe.T.MainCertBinaryHost
import LeanQbe.T.Arm64.BitblastAriscaCert

set_option autoImplicit false

open LeanQbe.T LeanQbe.T.Wasm LeanQbe.T.Arm64
open LeanQbe.T.Arm64.AriscaCertWasmFull
open LeanQbe.T.Arm64.BitblastAriscaCert
open LeanQbe.T.Examples.Bitblast.Build.Arm64.ALinked

private noncomputable abbrev baArmProg : _root_.Program := baCert.code

binary_layout_arm64! baArmSo "$TMP_DIR/libarisca_arm64.so" for baArmProg
  (absorbPadding := true) (interiorPadding := true)
  (labels := false) (compileDefs := false)

theorem baArmSo_vma_nonzero : baArmSoStart ≠ 0 := by decide

theorem baArmSo_labelsUnique : @_root_.Host.LabelsUnique baArmSoHost :=
  baCert.labelsUnique_of_prog baArmSoHost baArmSoHost_prog

theorem baArmSo_infix : baArmProg.IsInfixAt (@_root_.Host.prog baArmSoHost) 0 :=
  baCert.code_infix_of_prog baArmSoHost baArmSoHost_prog

section
attribute [local instance] baArmSoLayout baArmSoHost

theorem baArmSo_linked_certScc_fnSpec {maxBG : Nat}
    {cfg : WNormConfig} {bs : ByteArray} {wm : WModule} {qm topoMod : Module}
    (hdec : decodeNormalizeAndLowerWasm cfg bs = Except.ok (wm, qm))
    (haux : wm.auxBytes = 0)
    (hsub : ∀ f ∈ topoMod.fns, f ∈ qm.fns)
    {wf : WFunc} (hwf : wf ∈ wm.funcs)
    (hname : wf.name = "arisca_wasm_solve_aig") (hmem : wm.memory.isSome = true)
    (hft : wm.types[wf.typeIdx]?.getD {} =
      { params := [WValTy.i32, WValTy.i32, WValTy.i32],
        results := [WValTy.i32] })
    (hmemTopo : lowerFn wm wf ∈ topoMod.fns)
    (guestCert : LinkedCertScc armTarget armLayout armLegalTarget armLabelClean
      topoMod [] [] 0 maxBG [])
    (hacyc : ∀ c ∈ guestCert.chunks, ∃ cc, c = Chunk.acyc cc)
    (hbound : guestCert.bound "arisca_wasm_solve_aig" ≤ wasmGuestStackBoundArm64)
    (k_g : Nat) (hc_g : guestCert.code.IsInfixAt _root_.Host.prog k_g) :
    armTarget.Defined baArmSoHost "bv_solve_bytes_arisca" ∧
      armTarget.FnSpec baArmSoHost "bv_solve_bytes_arisca"
        LeanQbe.T.Examples.Bitblast.Spec.ArtSolver.bvSolveBytesAriscaSpec
        (baCert.bound "bv_solve_bytes_arisca") 0 :=
  ba_arm64_linked_certScc_fnSpec hdec haux hsub hwf hname hmem hft hmemTopo guestCert hacyc
    hbound k_g 0 hc_g baArmSo_infix baArmSo_labelsUnique

end

/-- info: 'baArmSo_labelsUnique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms baArmSo_labelsUnique

/-- info: 'baArmSo_linked_certScc_fnSpec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms baArmSo_linked_certScc_fnSpec
EOF
      timeout 1800 "${LEAN_SCOPE[@]}" lake env lean -DwarningAsError=true "$TMP_DIR/verify_arisca_arm64.lean"
      timeout 60 python3 -B "$BVDQ_DIR/scripts/check_so_mnemonics.py" \
        --arch arm64 --asm "$TMP_DIR/arisca_arm64_ref.s" --so "$TMP_DIR/libarisca_arm64.so"
    fi
  else
    echo "NOTE: --arisca requested, but libarisca_qbe / BitblastAriscaCert not present on this branch; skipping."
  fi
fi

if [ "$AUDIT_CEC" -eq 1 ]; then
  echo "== [--cec] Auditing libcec_qbe.so (cec_solver.o) against cecCert =="
  if grep -q 'target libcec_qbe' "$BVDQ_DIR/lakefile.lean" && \
      [ -f "$ROOT/LeanQbe/T/Amd64/CecCert.lean" ]; then
    cd "$ROOT"
    CEC_LEAN_MODS=(
      LeanQbe.T.Examples.Cec.Build.Amd64.Linked
      LeanQbe.T.Amd64.CecCert
    )
    if [ "$SKIP_ARM64" -eq 0 ]; then
      CEC_LEAN_MODS+=(
        LeanQbe.T.Examples.Cec.Build.Arm64.EmitData
        LeanQbe.T.Examples.Cec.Build.Arm64.Linked
        LeanQbe.T.Arm64.CecCert
      )
    fi
    timeout 1200 "${LEAN_SCOPE[@]}" lake build --wfail "${CEC_LEAN_MODS[@]}"
    cd "$BVDQ_DIR"
    timeout 1200 "${BVDQ_SCOPE[@]}" lake build libcec_qbe bvdq_cec_shared
    CEC_SO="$(realpath "$BVDQ_DIR/.lake/build/lib/libcec_qbe.so")"
    CEC_AR="$BVDQ_DIR/.lake/build/lib/libcec_qbe.a"
    CEC_OBJ="$BVDQ_DIR/.lake/build/c/cec_solver.o"
    test -f "$CEC_SO"
    test -f "$CEC_AR"
    test -f "$CEC_OBJ"

    timeout 60 python3 -B - "$BVDQ_DIR" "$CEC_SO" <<'PY'
import json
import pathlib
import subprocess
import sys

bvdq_dir = pathlib.Path(sys.argv[1])
expected_so = pathlib.Path(sys.argv[2]).resolve()

nm_so = subprocess.check_output(["nm", "-D", "--defined-only", str(expected_so)], text=True)
so_syms = {ln.split()[-1] for ln in nm_so.splitlines() if ln.strip()}
for req in (
    "cec_init_ctx",
    "cec_run_ctx",
    "cec_check_bytes",
    "cec_eval_orig_cex",
    "cec_compute_layout",
):
    if req not in so_syms:
        raise SystemExit(f"ERROR: {expected_so} missing expected symbol '{req}'")

cec_sos = sorted(bvdq_dir.glob(".lake/build/lib/lib*BvDecideQbeCec*.so"))
native_sos = sorted(bvdq_dir.glob(".lake/build/lib/lib*BvDecideQbeNative*.so"))
plugin_sos = sorted(bvdq_dir.glob(".lake/build/lib/lib*BvDecideQbePlugin*.so"))
if not cec_sos:
    raise SystemExit("ERROR: no lib*BvDecideQbeCec*.so found under .lake/build/lib")

for cso in cec_sos:
    nm_cec = subprocess.check_output(["nm", "-D", "-u", str(cso)], text=True)
    undef = {ln.split()[-1] for ln in nm_cec.splitlines() if ln.strip()}
    if "cec_check_bytes" not in undef:
        raise SystemExit(f"ERROR: {cso} does not reference verified symbol 'cec_check_bytes'")

for so_cand in [*cec_sos, *native_sos, *plugin_sos]:
    re_out = subprocess.check_output(["readelf", "-d", str(so_cand)], text=True)
    ldd_out = subprocess.check_output(["ldd", str(so_cand)], text=True)
    if "not found" in ldd_out:
        raise SystemExit(f"ERROR: unresolved dynamic dependency in {so_cand}:\n{ldd_out}")
    if "libcec_qbe.so" in re_out or "libcec_qbe.so" in ldd_out:
        matched = False
        for ln in ldd_out.splitlines():
            if "libcec_qbe.so" in ln and "=>" in ln:
                rhs = ln.split("=>", 1)[1].strip().split()[0]
                if pathlib.Path(rhs).resolve() != expected_so:
                    raise SystemExit(
                        f"ERROR: {so_cand} resolves libcec_qbe.so to {rhs}, expected {expected_so}"
                    )
                matched = True
        if not matched:
            raise SystemExit(f"ERROR: failed to resolve libcec_qbe.so in ldd of {so_cand}")

q_out = subprocess.check_output(["lake", "query", "libcec_qbe"], cwd=bvdq_dir, text=True).strip()
if pathlib.Path(q_out).resolve() != expected_so:
    raise SystemExit(f"ERROR: lake query libcec_qbe={q_out!r} != {expected_so}")

for probe in ("BvDecideQbe/Tactic.lean", "BvDecideQbeTest/CecTest.lean"):
    setup_raw = subprocess.check_output(["lake", "setup-file", probe], cwd=bvdq_dir, text=True)
    setup = json.loads(setup_raw)
    dynlibs = [pathlib.Path(p).resolve() for p in setup.get("dynlibs", [])]
    if expected_so not in dynlibs:
        raise SystemExit(
            f"ERROR: lake setup-file {probe} dynlibs {dynlibs} missing {expected_so}"
        )

print(f"cec linkage OK: {expected_so} matches readelf/ldd + Lake dynlibs")
PY

    cd "$ROOT"
    (cd "$BVDQ_DIR" && timeout 600 "${LEAN_SCOPE[@]}" lake env lean --run "$BVDQ_DIR/c/EmitX64.lean" --target cec --mode asm "$TMP_DIR/cec_x64_ref.s")
    timeout 60 llvm-mc -triple=x86_64 -filetype=obj -o "$TMP_DIR/cec_x64_llvm.o" "$TMP_DIR/cec_x64_ref.s"
    timeout 60 python3 -B "$BVDQ_DIR/scripts/check_obj_text_parity.py" \
      --arch x64 --obj "$CEC_OBJ" \
      --export cec_init_ctx --export cec_run_ctx --export cec_check_bytes \
      --export cec_eval_orig_cex --export cec_compute_layout \
      --ar "$CEC_AR" --ar-member cec_solver.o \
      --so "$CEC_SO" \
      --so-export cec_init_ctx --so-export cec_run_ctx --so-export cec_check_bytes \
      --so-export cec_eval_orig_cex --so-export cec_compute_layout \
      --ref-obj "$TMP_DIR/cec_x64_llvm.o"

    cat > "$TMP_DIR/verify_cec_x64.lean" <<EOF
import LeanQbe.T.BinaryLayoutElab
import LeanQbe.T.Amd64.BinaryLayout
import LeanQbe.T.MainCertBinaryHost
import LeanQbe.T.Amd64.CecCert

set_option autoImplicit false

open LeanQbe.T LeanQbe.T.Amd64
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Cec.Build.Amd64
open LeanQbe.T.Examples.Cec.Build.Amd64.Linked
open LeanQbe.T.Amd64.CecCert

#guard EmitData.fns.map (·.name) == Linked.cecMod.fns.map (·.name)

private noncomputable abbrev cecProg : _root_.Program := cecCert.code

binary_layout_x64! cecSo "$CEC_SO" for cecProg
  (absorbPadding := true) (interiorPadding := true)
  (labels := false) (compileDefs := false)

theorem cecSo_vma_nonzero : cecSoStart ≠ 0 := by decide

theorem cecSo_labelsUnique : @_root_.Host.LabelsUnique cecSoHost :=
  cecCert.labelsUnique_of_prog cecSoHost cecSoHost_prog

section
attribute [local instance] cecSoLayout cecSoHost

theorem bvdq_live_cec_so_sound
    (probPtr probLen hintsPtr hintsLen workPtr workCap : BitVec 64)
    (probBs hintsBs workBs : List UInt8) (m : _root_.Mem 64) (Rm R : _root_.Mem 64 → Prop)
    (s : _root_.MachineData) (ra : Int64)
    (hplen : probBs.length = probLen.toNat)
    (hhlen : hintsBs.length = hintsLen.toNat)
    (hwlen : workBs.length = workCap.toNat)
    (hm : (bytesMem probPtr probBs ⋆ bytesMem hintsPtr hintsBs ⋆ bytesMem workPtr workBs ⋆ Rm) m)
    (hrdi : s.regs.get64 .rdi = probPtr)
    (hrsi : s.regs.get64 .rsi = probLen)
    (hrdx : s.regs.get64 .rdx = hintsPtr)
    (hrcx : s.regs.get64 .rcx = hintsLen)
    (hr8 : s.regs.get64 .r8 = workPtr)
    (hr9 : s.regs.get64 .r9 = workCap)
    (hsp : (s.regs.get64 .rsp + 8#64).toNat % 16 = 0)
    (hmem : s.dmem =⋆ Eq m ⋆
      (region (s.regs.get64 .rsp - BitVec.ofNat 64 (cecCert.bound "cec_check_bytes"))
          (cecCert.bound "cec_check_bytes") ⋆
        cell64 (s.regs.get64 .rsp) ra.toBitVec) ⋆ R) :
    Eventually (_root_.step1 _root_.Host.exe)
      (fun st => st.pc = ra ∧
        (∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15],
          st.data.regs.get64 r = s.regs.get64 r) ∧
        st.data.regs.get64 .rsp = s.regs.get64 .rsp + 8#64 ∧
        ∃ (workBs' : List UInt8) (m' : _root_.Mem 64),
          workBs'.length = workCap.toNat ∧
          (st.data.regs.get64 .rax = 20#64 ∨
            st.data.regs.get64 .rax = 10#64 ∨
            st.data.regs.get64 .rax = 0#64) ∧
          (st.data.regs.get64 .rax = 20#64 →
            ∃ p : CecProb, parseCecProb probBs = some p ∧ MiterEquiv p.toMiter) ∧
          (st.data.regs.get64 .rax = 10#64 →
            ∃ p : CecProb, parseCecProb probBs = some p ∧ MiterNonEquiv p.toMiter) ∧
          (bytesMem probPtr probBs ⋆ bytesMem hintsPtr hintsBs ⋆ bytesMem workPtr workBs' ⋆ Rm) m' ∧
          (st.data.dmem =⋆ Eq m' ⋆
            region (s.regs.get64 .rsp - BitVec.ofNat 64 (cecCert.bound "cec_check_bytes"))
              (cecCert.bound "cec_check_bytes" + 8) ⋆ R))
      ⟨s, Labels.label! "cec_check_bytes"⟩ :=
  cec_x64_sound_of_host (hh := cecSoHost) 0
    (by simp [List.IsInfixAt, cecSoHost_prog]) cecSo_labelsUnique
    probPtr probLen hintsPtr hintsLen workPtr workCap probBs hintsBs workBs m Rm R s ra
    hplen hhlen hwlen hm hrdi hrsi hrdx hrcx hr8 hr9 hsp hmem

end

/-- info: 'bvdq_live_cec_so_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bvdq_live_cec_so_sound
EOF
    T_CEC_X64_START="$(date +%s%3N)"
    timeout 1800 "${LEAN_SCOPE[@]}" lake env lean -DwarningAsError=true "$TMP_DIR/verify_cec_x64.lean"
    T_CEC_X64_END="$(date +%s%3N)"
    echo "cec x64 live .so audit elapsed: $((T_CEC_X64_END - T_CEC_X64_START)) ms"

    timeout 60 python3 -B "$BVDQ_DIR/scripts/check_so_mnemonics.py" \
      --arch x64 --asm "$TMP_DIR/cec_x64_ref.s" --so "$CEC_SO"

    if [ "$SKIP_ARM64" -eq 0 ]; then
      echo "== [--cec Arm64] Cross-emitting cec Arm64 + ld.lld -Bsymbolic + binary_layout_arm64! =="
      LEAN_LLD="$(lean --print-prefix)/bin/ld.lld"
      (cd "$BVDQ_DIR" && timeout 600 "${LEAN_SCOPE[@]}" lake env lean --run "$BVDQ_DIR/c/EmitArm64.lean" --target cec --mode obj "$TMP_DIR/cec_arm64.o")
      timeout 60 "$LEAN_LLD" -shared -Bsymbolic -o "$TMP_DIR/libcec_arm64.so" "$TMP_DIR/cec_arm64.o"
      (cd "$BVDQ_DIR" && timeout 600 "${LEAN_SCOPE[@]}" lake env lean --run "$BVDQ_DIR/c/EmitArm64.lean" --target cec --mode asm "$TMP_DIR/cec_arm64_ref.s")
      ARM_CEC_REF=()
      if command -v aarch64-linux-gnu-as >/dev/null 2>&1; then
        timeout 60 aarch64-linux-gnu-as -o "$TMP_DIR/cec_arm64_gas.o" "$TMP_DIR/cec_arm64_ref.s"
        ARM_CEC_REF=(--ref-obj "$TMP_DIR/cec_arm64_gas.o")
      fi
      timeout 60 python3 -B "$BVDQ_DIR/scripts/check_obj_text_parity.py" \
        --arch arm64 --obj "$TMP_DIR/cec_arm64.o" \
        --export cec_init_ctx --export cec_run_ctx --export cec_check_bytes \
        --export cec_eval_orig_cex --export cec_compute_layout \
        --so "$TMP_DIR/libcec_arm64.so" "${ARM_CEC_REF[@]}"

      cat > "$TMP_DIR/verify_cec_arm64.lean" <<EOF
import LeanQbe.T.BinaryLayoutElab
import LeanQbe.T.Arm64.BinaryLayout
import LeanQbe.T.MainCertBinaryHost
import LeanQbe.T.Arm64.CecCert

set_option autoImplicit false

open LeanQbe.T LeanQbe.T.Arm64
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Cec.Build.Arm64
open LeanQbe.T.Examples.Cec.Build.Arm64.Linked
open LeanQbe.T.Arm64.CecCert

#guard EmitData.fns.map (·.name) == Linked.cecMod.fns.map (·.name)

private noncomputable abbrev cecArmProg : _root_.Program := cecCert.code

binary_layout_arm64! cecArmSo "$TMP_DIR/libcec_arm64.so" for cecArmProg
  (absorbPadding := true) (interiorPadding := true)
  (labels := false) (compileDefs := false)

theorem cecArmSo_vma_nonzero : cecArmSoStart ≠ 0 := by decide

theorem cecArmSo_labelsUnique : @_root_.Host.LabelsUnique cecArmSoHost :=
  cecCert.labelsUnique_of_prog cecArmSoHost cecArmSoHost_prog

section
attribute [local instance] cecArmSoLayout cecArmSoHost

theorem bvdq_live_cec_arm64_so_sound
    (probPtr probLen hintsPtr hintsLen workPtr workCap : BitVec 64)
    (probBs hintsBs workBs : List UInt8) (m : _root_.Mem 64) (Rm R : _root_.Mem 64 → Prop)
    (s : _root_.MachineData) (ra : Int64)
    (hplen : probBs.length = probLen.toNat)
    (hhlen : hintsBs.length = hintsLen.toNat)
    (hwlen : workBs.length = workCap.toNat)
    (hm : (bytesMem probPtr probBs ⋆ bytesMem hintsPtr hintsBs ⋆ bytesMem workPtr workBs ⋆ Rm) m)
    (hx0 : (s.regs.getXReg .X0).toBitVec = probPtr)
    (hx1 : (s.regs.getXReg .X1).toBitVec = probLen)
    (hx2 : (s.regs.getXReg .X2).toBitVec = hintsPtr)
    (hx3 : (s.regs.getXReg .X3).toBitVec = hintsLen)
    (hx4 : (s.regs.getXReg .X4).toBitVec = workPtr)
    (hx5 : (s.regs.getXReg .X5).toBitVec = workCap)
    (hra : s.regs.X30 = ra.toUInt64) (hsp : s.regs.SP.toNat % 16 = 0)
    (hmem : s.dmem =⋆ Eq m ⋆
      region (s.regs.SP.toBitVec - BitVec.ofNat 64 (cecCert.bound "cec_check_bytes"))
        (cecCert.bound "cec_check_bytes") ⋆ R) :
    Eventually (_root_.step1 _root_.Host.exe)
      (fun st => st.pc = ra ∧
        (∀ r ∈ [XReg.X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28, .X29],
          st.data.regs.getXReg r = s.regs.getXReg r) ∧
        st.data.regs.SP = s.regs.SP ∧
        ∃ (workBs' : List UInt8) (m' : _root_.Mem 64),
          workBs'.length = workCap.toNat ∧
          ((st.data.regs.getXReg .X0).toBitVec = 20#64 ∨
            (st.data.regs.getXReg .X0).toBitVec = 10#64 ∨
            (st.data.regs.getXReg .X0).toBitVec = 0#64) ∧
          ((st.data.regs.getXReg .X0).toBitVec = 20#64 →
            ∃ p : CecProb, parseCecProb probBs = some p ∧ MiterEquiv p.toMiter) ∧
          ((st.data.regs.getXReg .X0).toBitVec = 10#64 →
            ∃ p : CecProb, parseCecProb probBs = some p ∧ MiterNonEquiv p.toMiter) ∧
          (bytesMem probPtr probBs ⋆ bytesMem hintsPtr hintsBs ⋆ bytesMem workPtr workBs' ⋆ Rm) m' ∧
          (st.data.dmem =⋆ Eq m' ⋆
            region (s.regs.SP.toBitVec - BitVec.ofNat 64 (cecCert.bound "cec_check_bytes"))
              (cecCert.bound "cec_check_bytes") ⋆ R))
      ⟨s, Labels.label! "cec_check_bytes"⟩ :=
  cec_arm64_sound_of_host (hh := cecArmSoHost) 0
    (by simp [List.IsInfixAt, cecArmSoHost_prog]) cecArmSo_labelsUnique
    probPtr probLen hintsPtr hintsLen workPtr workCap probBs hintsBs workBs m Rm R s ra
    hplen hhlen hwlen hm hx0 hx1 hx2 hx3 hx4 hx5 hra hsp hmem

end

/-- info: 'bvdq_live_cec_arm64_so_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bvdq_live_cec_arm64_so_sound
EOF
      T_CEC_ARM_START="$(date +%s%3N)"
      timeout 1800 "${LEAN_SCOPE[@]}" lake env lean -DwarningAsError=true "$TMP_DIR/verify_cec_arm64.lean"
      T_CEC_ARM_END="$(date +%s%3N)"
      echo "cec arm64 live .so audit elapsed: $((T_CEC_ARM_END - T_CEC_ARM_START)) ms"

      timeout 60 python3 -B "$BVDQ_DIR/scripts/check_so_mnemonics.py" \
        --arch arm64 --asm "$TMP_DIR/cec_arm64_ref.s" --so "$TMP_DIR/libcec_arm64.so"
    fi
  else
    echo "NOTE: --cec requested, but libcec_qbe / CecCert not present on this branch; skipping."
  fi
fi

echo "== [6/6] Verify zero repo churn & git cleanliness =="
STATUS_AFTER="$(git -C "$ROOT" status --porcelain --untracked-files=all)"
if [ "$STATUS_BEFORE" != "$STATUS_AFTER" ]; then
  echo "ERROR: so_layout_audit.sh dirtied git working tree!" >&2
  diff -u <(printf '%s\n' "$STATUS_BEFORE") <(printf '%s\n' "$STATUS_AFTER") >&2 || true
  exit 1
fi
if [ "$STRICT_CLEAN" -eq 1 ]; then
  test -z "$STATUS_AFTER"
  echo "git status --porcelain --untracked-files=all: CLEAN"
fi

echo "== bv_decide_qbe/scripts/so_layout_audit.sh: ALL PASSED =="
