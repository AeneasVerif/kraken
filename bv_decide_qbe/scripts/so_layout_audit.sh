#!/usr/bin/env bash
set -euo pipefail

# Test-time / CI live-.so audit for bv_decide_qbe:
#   1. Builds libkissat_qbe, BvDecideQbeNative:shared, BvDecideQbePlugin:shared, and LeanQbe host proofs.
#   2. Verifies libkissat_qbe.so path matches what Lake / BvDecideQbeNative*.so loads.
#   3. Runs binary_layout_x64! on the live .so -> closes kb_x64_unsat_of_host (<= std3 axioms).
#   4. Checks 1:1 instruction count and mnemonic parity between kissat_solver.s and libkissat_qbe.so.
#   5. Cross-emits and cross-compiles Arm64 .so (if aarch64-linux-gnu-gcc is present) and runs
#      binary_layout_arm64! + kb_arm64_unsat_of_host (<= std3) + Arm64 mnemonic parity.
#   6. Supports optional --arisca and --strict-clean flags; leaves zero repo artifacts.

BVDQ_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
ROOT="$(cd "$BVDQ_DIR/.." && pwd)"

AUDIT_ARISCA=0
STRICT_CLEAN=0
SKIP_ARM64=0

while [ $# -gt 0 ]; do
  case "$1" in
    --arisca)
      AUDIT_ARISCA=1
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
Usage: bv_decide_qbe/scripts/so_layout_audit.sh [--arisca] [--strict-clean] [--skip-arm64]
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

LEAN_SCOPE=(
  systemd-run --user --scope --quiet
  --slice=leanqbe-builds.slice
  -p "MemoryMax=${BVDQ_MEM_MAX:-16G}" -p MemorySwapMax=0 -p OOMPolicy=kill
  env -u LAKE_CACHE_DIR LAKE_ARTIFACT_CACHE=true LAKE_RESTORE_ARTIFACTS=true "LEAN_NUM_THREADS=${BVDQ_THREADS:-2}"
)

BVDQ_SCOPE=(
  systemd-run --user --scope --quiet
  --slice=leanqbe-builds.slice
  -p "MemoryMax=${BVDQ_MEM_MAX:-16G}" -p MemorySwapMax=0 -p OOMPolicy=kill
  env -u LAKE_CACHE_DIR LAKE_ARTIFACT_CACHE=true LAKE_RESTORE_ARTIFACTS=true "LEAN_NUM_THREADS=${BVDQ_THREADS:-1}"
)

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
  LeanQbe.T.Arm64.Asm.Lower \
  LeanQbe.T.Arm64.Asm.EmitElf \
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
  --so-export bv_solve_bytes --so-export leanqbe_alloc_work_buf --so-export leanqbe_solve_bv_bytes

timeout 60 python3 -B - "$BVDQ_DIR" "$SO" <<'PY'
import json
import pathlib
import subprocess
import sys

bvdq_dir = Path = pathlib.Path(sys.argv[1])
expected_so = pathlib.Path(sys.argv[2]).resolve()

# 1. Verify exported symbols on libkissat_qbe.so
nm_so = subprocess.check_output(["nm", "-D", "--defined-only", str(expected_so)], text=True)
so_syms = {ln.split()[-1] for ln in nm_so.splitlines() if ln.strip()}
for req in ("bv_solve_bytes", "leanqbe_alloc_work_buf", "leanqbe_solve_bv_bytes"):
    if req not in so_syms:
        raise SystemExit(f"ERROR: {expected_so} missing expected symbol '{req}'")

# 2. Verify native/plugin .so libraries exist and check readelf -d / ldd + undefined FFI imports
native_sos = sorted(bvdq_dir.glob(".lake/build/lib/lib*BvDecideQbeNative*.so"))
plugin_sos = sorted(bvdq_dir.glob(".lake/build/lib/lib*BvDecideQbePlugin*.so"))
if not native_sos:
    raise SystemExit("ERROR: no lib*BvDecideQbeNative*.so found under .lake/build/lib")

for nso in native_sos:
    nm_nat = subprocess.check_output(["nm", "-D", "-u", str(nso)], text=True)
    undef = {ln.split()[-1] for ln in nm_nat.splitlines() if ln.strip()}
    for req in ("leanqbe_alloc_work_buf", "leanqbe_solve_bv_bytes"):
        if req not in undef:
            raise SystemExit(f"ERROR: {nso} does not reference FFI symbol '{req}'")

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
open LeanQbe.T.Examples.Bitblast.Proof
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
      ⟨s, Labels.label "bv_solve_bytes"⟩ :=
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
timeout 600 "${LEAN_SCOPE[@]}" lake env lean --run "$BVDQ_DIR/c/emit_asm_x64.lean" "$TMP_DIR/kissat_x64_ref.s"
timeout 60 llvm-mc -triple=x86_64 -filetype=obj -o "$TMP_DIR/kissat_x64_llvm.o" "$TMP_DIR/kissat_x64_ref.s"
timeout 60 python3 -B "$BVDQ_DIR/scripts/check_obj_text_parity.py" \
  --arch x64 --obj "$OBJ_X64" --export bv_solve_bytes --ref-obj "$TMP_DIR/kissat_x64_llvm.o"
timeout 60 python3 -B "$BVDQ_DIR/scripts/check_so_mnemonics.py" \
  --arch x64 --asm "$TMP_DIR/kissat_x64_ref.s" --so "$SO"

if [ "$SKIP_ARM64" -eq 0 ]; then
  echo "== [5/6] Arm64 cross-audit: verified emit_obj + ld.lld + binary_layout_arm64! + .text byte-exact & mnemonic parity =="
  cd "$ROOT"
  LEAN_LLD="$(lean --print-prefix)/bin/ld.lld"
  timeout 600 "${LEAN_SCOPE[@]}" lake env lean --run "$BVDQ_DIR/c/emit_obj_arm64.lean" "$TMP_DIR/kissat_arm64.o"
  timeout 60 "$LEAN_LLD" -shared -o "$TMP_DIR/libkb_arm64.so" "$TMP_DIR/kissat_arm64.o"
  timeout 600 "${LEAN_SCOPE[@]}" lake env lean --run "$BVDQ_DIR/c/emit_asm_arm64.lean" "$TMP_DIR/kissat_arm64_ref.s"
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
open LeanQbe.T.Examples.Bitblast.Proof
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
      ⟨s, Labels.label "bv_solve_bytes"⟩ :=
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
  echo "== [--arisca] Checking optional libarisca_qbe.so audit =="
  if grep -q 'target libarisca_qbe' "$BVDQ_DIR/lakefile.lean" && \
      [ -f "$ROOT/LeanQbe/T/Amd64/BitblastAriscaCert.lean" ]; then
    cd "$ROOT"
    timeout 1200 "${LEAN_SCOPE[@]}" lake build --wfail \
      LeanQbe.T.Examples.Bitblast.Build.Amd64.ALinked \
      LeanQbe.T.Amd64.BitblastAriscaCert
    cd "$BVDQ_DIR"
    timeout 1200 "${BVDQ_SCOPE[@]}" lake build libarisca_qbe
    AR_SO="$(realpath "$BVDQ_DIR/.lake/build/lib/libarisca_qbe.so")"
    AR_AR="$BVDQ_DIR/.lake/build/lib/libarisca_qbe.a"
    AR_OBJ="$BVDQ_DIR/.lake/build/c/arisca_chk.o"
    test -f "$AR_SO"
    test -f "$AR_AR"
    test -f "$AR_OBJ"
    cd "$ROOT"
    timeout 600 "${LEAN_SCOPE[@]}" lake env lean --run "$BVDQ_DIR/c/emit_arisca_asm_x64.lean" "$TMP_DIR/arisca_x64_ref.s"
    timeout 60 llvm-mc -triple=x86_64 -filetype=obj -o "$TMP_DIR/arisca_x64_llvm.o" "$TMP_DIR/arisca_x64_ref.s"
    timeout 60 python3 -B "$BVDQ_DIR/scripts/check_obj_text_parity.py" \
      --arch x64 --obj "$AR_OBJ" \
      --export bv_solve_bytes_art --export bv_bitblast_to_amit \
      --export arisca_check_bytes --export arisca_check_amit_bytes \
      --ar "$AR_AR" --ar-member arisca_chk.o \
      --so "$AR_SO" \
      --so-export bv_solve_bytes_art --so-export bv_bitblast_to_amit \
      --so-export arisca_check_bytes --so-export arisca_check_amit_bytes \
      --so-export leanqbe_solve_bv_bytes_art --so-export leanqbe_bitblast_to_amit \
      --ref-obj "$TMP_DIR/arisca_x64_llvm.o"
    cat > "$TMP_DIR/verify_arisca_x64.lean" <<EOF
import LeanQbe.T.BinaryLayoutElab
import LeanQbe.T.Amd64.BinaryLayout
import LeanQbe.T.MainCertBinaryHost
import LeanQbe.T.Examples.Bitblast.Build.Amd64.ALinked

set_option autoImplicit false

open LeanQbe.T LeanQbe.T.Amd64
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

/-- info: 'baSo_labelsUnique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms baSo_labelsUnique

/-- info: 'baSo_infix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms baSo_infix
EOF
    cd "$ROOT"
    timeout 1800 "${LEAN_SCOPE[@]}" lake env lean -DwarningAsError=true "$TMP_DIR/verify_arisca_x64.lean"
    timeout 60 python3 -B "$BVDQ_DIR/scripts/check_so_mnemonics.py" \
      --arch x64 --asm "$TMP_DIR/arisca_x64_ref.s" --so "$AR_SO"
  else
    echo "NOTE: --arisca requested, but libarisca_qbe / BitblastAriscaCert not present on this branch; skipping."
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
