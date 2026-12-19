#!/usr/bin/env bash
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
cd "$ROOT"
# shellcheck source=scripts/common.sh
source "$ROOT/scripts/common.sh"

TMP_DIR="$(mktemp -d "${TMPDIR:-/tmp}/leanqbe-binlayout.XXXXXX")"
ARISC_SO="/tmp/libarisca_scale.so"
trap 'rm -rf "$TMP_DIR" "$ARISC_SO"' EXIT

RUN_SCOPE=()
build_cgroup_cmd RUN_SCOPE 24G "" leanqbe-builds.slice -- \
  env LAKE_JOBS=4 LEAN_NUM_THREADS=4 \
  LAKE_ARTIFACT_CACHE=true LAKE_RESTORE_ARTIFACTS=true

echo "[1/6] Building BinaryLayout, MainCertBinaryHost, UnionFind, and AriscaCert..."
if [ "${SKIP_BUILD:-0}" != "1" ]; then
  timeout 300 "${RUN_SCOPE[@]}" lake build --wfail \
    LeanQbe.T.BinaryLayout \
    LeanQbe.T.BinaryLayoutElab \
    LeanQbe.T.Amd64.BinaryLayout \
    LeanQbe.T.Arm64.BinaryLayout \
    LeanQbe.T.MainCertBinaryHost \
    LeanQbe.T.Driver \
    LeanQbe.T.Amd64.UnionFind \
    LeanQbe.T.Arm64.UnionFind \
    LeanQbe.T.Amd64.PrintATTAlign \
    LeanQbe.T.Amd64.Isa \
    LeanQbe.T.Amd64.AriscaCert \
    LeanQbe.T.Examples.Arisca.Src.Module \
    Kraken.X64.PrintATT \
    Kraken.AArch64.Print \
    LeanQbeTest.T.BinaryLayoutTest
else
  echo "SKIP_BUILD=1: skipping lake build BinaryLayout targets"
fi

echo "[2/6] Emitting x86-64 (plain + toATTAligned), AArch64, and ARiSCA assembly..."
cat > "$TMP_DIR/emit.lean" <<EOF
import LeanQbe.T.Driver
import LeanQbe.T.Amd64.UnionFind
import LeanQbe.T.Amd64.PrintATTAlign
import Kraken.X64.PrintATT

def main : IO Unit := do
  let asm := LeanQbe.T.Driver.emitAsm (I := LeanQbe.T.Amd64.x64Isa)
    Kraken.X64.toATT LeanQbe.T.Examples.UnionFind.ufFns
    LeanQbe.T.Amd64.UnionFind.compiled.code
  IO.FS.writeFile "$TMP_DIR/uf_x64.s" (asm ++ "\n")
  let asmAligned := LeanQbe.T.Driver.emitAsm (I := LeanQbe.T.Amd64.x64Isa)
    LeanQbe.T.Amd64.toATTAligned LeanQbe.T.Examples.UnionFind.ufFns
    LeanQbe.T.Amd64.UnionFind.compiled.code
  IO.FS.writeFile "$TMP_DIR/uf_x64_aligned.s" (asmAligned ++ "\n")
EOF
timeout 60 "${RUN_SCOPE[@]}" lake env lean --run "$TMP_DIR/emit.lean" >"$TMP_DIR/emit_x64.log" 2>&1 &
pid_emit_x64=$!

cat > "$TMP_DIR/emit_arm64.lean" <<EOF
import LeanQbe.T.Driver
import LeanQbe.T.Arm64.UnionFind
import Kraken.AArch64.Print

def main : IO Unit := do
  let asm := LeanQbe.T.Driver.emitAsm (I := LeanQbe.T.Arm64.armIsa)
    Kraken.AArch64.print LeanQbe.T.Examples.UnionFind.ufFns
    LeanQbe.T.Arm64.UnionFind.compiled.code
  IO.FS.writeFile "$TMP_DIR/uf_arm64.s" (asm ++ "\n")
EOF
timeout 60 "${RUN_SCOPE[@]}" lake env lean --run "$TMP_DIR/emit_arm64.lean" >"$TMP_DIR/emit_arm64.log" 2>&1 &
pid_emit_arm64=$!

cat > "$TMP_DIR/emit_arisca.lean" <<EOF
import LeanQbe.T.Driver
import LeanQbe.T.Amd64.Isa
import LeanQbe.T.Amd64.PrintATTAlign
import LeanQbe.T.Examples.Arisca.Src.Module

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Examples.Arisca.Src.Module

def main : IO Unit := do
  match Driver.compileFns x64Isa x64LegalTarget ariscaModule.fns with
  | .error e => throw (IO.userError s!"compileFns failed: {e}")
  | .ok dirs =>
    let asm := Driver.emitAsm (I := x64Isa) toATTAligned ariscaModule.fns dirs
    IO.FS.writeFile "$TMP_DIR/arisca_x64_aligned.s" (asm ++ "\n")
EOF
timeout 60 "${RUN_SCOPE[@]}" lake env lean --run "$TMP_DIR/emit_arisca.lean" >"$TMP_DIR/emit_arisca.log" 2>&1 &
pid_emit_arisca=$!

emit_fail=0
for ep in "$pid_emit_x64:$TMP_DIR/emit_x64.log" "$pid_emit_arm64:$TMP_DIR/emit_arm64.log" "$pid_emit_arisca:$TMP_DIR/emit_arisca.log"; do
  epid="${ep%%:*}"
  elog="${ep#*:}"
  erc=0
  wait "$epid" || erc=$?
  [ -s "$elog" ] && cat "$elog"
  [ "$erc" -eq 0 ] || emit_fail=1
done
[ "$emit_fail" -eq 0 ] || exit 1

echo "[3/6] Assembling .o and linking C-FFI + LeanQbe .so binaries..."
cat > "$TMP_DIR/shim_before.c" <<'EOF'
#include <stdint.h>
extern uint64_t find(uint64_t *p, uint64_t x);
extern void uf_union(uint64_t *p, uint64_t x, uint64_t y) __asm__("union");
uint64_t ffi_shim_before(uint64_t *p, uint64_t x, uint64_t y) {
  uf_union(p, x, y);
  return find(p, x);
}
EOF
cat > "$TMP_DIR/shim_after.c" <<'EOF'
#include <stdint.h>
uint64_t ffi_shim_after(uint64_t a, uint64_t b) { return a + b + 17; }
EOF

cc -c -o "$TMP_DIR/uf_x64.o" "$TMP_DIR/uf_x64.s"
cc -shared -fPIC -o "$TMP_DIR/libuf_x64.so" \
  "$TMP_DIR/shim_before.c" "$TMP_DIR/uf_x64.s" "$TMP_DIR/shim_after.c"
cc -shared -fPIC -o "$TMP_DIR/libuf_x64_aligned.so" \
  "$TMP_DIR/shim_before.c" "$TMP_DIR/uf_x64_aligned.s" "$TMP_DIR/shim_after.c"
cc -shared -fPIC -o "$ARISC_SO" "$TMP_DIR/arisca_x64_aligned.s"

cat > "$TMP_DIR/call_pad_neg.s" <<'EOF'
.text
.p2align 4
.globl callee_fn
callee_fn:
  ret
.globl bad_call_fn
bad_call_fn:
  call callee_fn
.p2align 4,,12
.Lloop:
  ret
EOF
cc -shared -fPIC -o "$TMP_DIR/libcall_pad_neg.so" "$TMP_DIR/call_pad_neg.s"

OBJDUMP_BIN="$(command -v llvm-objdump || command -v objdump || true)"
if [ -z "$OBJDUMP_BIN" ]; then
  echo "FAIL: neither llvm-objdump nor objdump found" >&2
  exit 1
fi
if ! "$OBJDUMP_BIN" -d -j .text "$TMP_DIR/libuf_x64_aligned.so" | \
    grep -A 40 '<find>:' | grep -qE 'nop|int3'; then
  echo "FAIL: expected interior padding nop inside toATTAligned UnionFind.find" >&2
  exit 1
fi

cat > "$TMP_DIR/driver.c" <<'EOF'
#include <stdint.h>
#include <stdio.h>
extern uint64_t ffi_shim_before(uint64_t *p, uint64_t x, uint64_t y);
int main(void) {
  uint64_t arr[4] = {0, 1, 2, 3};
  uint64_t r = ffi_shim_before(arr, 1, 2);
  if (r != ffi_shim_before(arr, 2, 2)) return 1;
  printf("runtime x64 .so check ok: rep=%llu\n", (unsigned long long)r);
  return 0;
}
EOF
cc -o "$TMP_DIR/run_so" "$TMP_DIR/driver.c" "$TMP_DIR/libuf_x64.so" -Wl,-rpath,"$TMP_DIR"
timeout 15 "$TMP_DIR/run_so"
cc -o "$TMP_DIR/run_so_aligned" "$TMP_DIR/driver.c" "$TMP_DIR/libuf_x64_aligned.so" \
  -Wl,-rpath,"$TMP_DIR"
timeout 15 "$TMP_DIR/run_so_aligned"

echo "[4/6] Verifying x86-64 binary_layout_x64! (plain + toATTAligned + negative guards)..."
cat > "$TMP_DIR/verify_x64.lean" <<EOF
import LeanQbe.T.BinaryLayout
import LeanQbe.T.BinaryLayoutElab
import LeanQbe.T.Amd64.BinaryLayout
import LeanQbe.T.Amd64.UnionFind
import LeanQbe.T.MainCertBinaryHost

set_option autoImplicit false

private abbrev ufProg : _root_.Program :=
  LeanQbe.T.Amd64.UnionFind.compiled.code

binary_layout_x64! ufObj "$TMP_DIR/uf_x64.o" for ufProg
binary_layout_x64! ufSo "$TMP_DIR/libuf_x64.so" for ufProg
binary_layout_x64! ufRawFind "$TMP_DIR/libuf_x64.so" (symbols := ["find"])
binary_layout_x64! ufAlignedSo "$TMP_DIR/libuf_x64_aligned.so" for ufProg
  (absorbPadding := true) (interiorPadding := true) (labels := false) (compileDefs := false)

theorem uf_so_vma_nonzero : ufSoStart ≠ 0 := by decide

theorem uf_aligned_so_vma_nonzero : ufAlignedSoStart ≠ 0 := by decide

theorem uf_so_matches_obj_sizes : ufSoSizes = ufObjSizes := by decide

theorem uf_aligned_differs_from_plain : ufAlignedSoSizes ≠ ufSoSizes := by decide

theorem uf_so_variable_sizes :
    ∃ i j : Fin ufSoSizes.size, ufSoSizes[i] ≠ ufSoSizes[j] :=
  ⟨⟨1, by decide⟩, ⟨3, by decide⟩, by decide⟩

theorem uf_raw_find_nonempty : ufRawFindSizes.size > 0 := by decide

private def ufMod : LeanQbe.T.Module := LeanQbe.T.Examples.UnionFind.ufModule

private def ufCert :
    LeanQbe.T.LinkedCert LeanQbe.T.Amd64.x64Target LeanQbe.T.Amd64.x64Layout
      LeanQbe.T.Amd64.x64LegalTarget LeanQbe.T.Amd64.x64LabelClean ufMod [] [] 0 2048 where
  chunks := [⟨[], LeanQbe.T.Examples.UnionFind.ufFns, LeanQbe.T.Amd64.UnionFind.ufHints, 2048,
    LeanQbe.T.Amd64.UnionFind.compiled⟩]
  linkCheck := by t_kernel_rfl
  fns_eq := (List.append_nil _).symm
  supportsAll := LeanQbe.T.Amd64.UnionFind.ufFns_supportsSource
  maxBound_le := LeanQbe.T.chunksMaxBound_cons (Nat.le_refl 2048) LeanQbe.T.chunksMaxBound_nil

private theorem ufCert_code_eq : ufCert.code = ufProg :=
  List.append_nil _

theorem ufAlignedSo_labelsUnique : @_root_.Host.LabelsUnique ufAlignedSoHost :=
  ufCert.labelsUnique_of_prog ufAlignedSoHost (ufAlignedSoHost_prog.trans ufCert_code_eq.symm)

theorem ufAlignedSo_infix : ufProg.IsInfixAt (@_root_.Host.prog ufAlignedSoHost) 0 := by
  simpa [ufCert_code_eq] using
    ufCert.code_infix_of_prog ufAlignedSoHost (ufAlignedSoHost_prog.trans ufCert_code_eq.symm)

section
attribute [local instance] ufSoHost

theorem uf_so_find_correct
    (p x : BitVec 64) (n : Nat) (rep : BitVec 64 → BitVec 64) (hx : x.toNat < n)
    (s : _root_.MachineData) (ra : Int64) (R : _root_.Mem 64 → Prop)
    (hrdi : s.regs.get64 Reg64.rdi = p)
    (hrsi : s.regs.get64 Reg64.rsi = x)
    (hal : BitVec.toNat (s.regs.get64 Reg64.rsp + 8#64) % 16 = 0)
    (hmem : (LeanQbe.T.Examples.UnionFind.uf p n rep ⋆
      (LeanQbe.T.region
          (s.regs.get64 Reg64.rsp -
            BitVec.ofNat 64 (LeanQbe.T.Amd64.UnionFind.compiled.bound "find"))
          (LeanQbe.T.Amd64.UnionFind.compiled.bound "find") ⋆
        LeanQbe.T.cell64 (s.regs.get64 Reg64.rsp) ra.toBitVec) ⋆ R) s.dmem) :
    Eventually (_root_.step1 _root_.Host.exe)
      (fun st => st.pc = ra ∧ st.data.regs.get64 Reg64.rax = rep x ∧
        (∀ r : Reg64, r ∈ [Reg64.rbx, Reg64.rbp, Reg64.r12, Reg64.r13, Reg64.r14, Reg64.r15] →
          st.data.regs.get64 r = s.regs.get64 r) ∧
        st.data.regs.get64 Reg64.rsp = s.regs.get64 Reg64.rsp + 8#64 ∧
        (LeanQbe.T.Examples.UnionFind.uf p n rep ⋆
          LeanQbe.T.region
            (s.regs.get64 Reg64.rsp -
              BitVec.ofNat 64 (LeanQbe.T.Amd64.UnionFind.compiled.bound "find"))
            (LeanQbe.T.Amd64.UnionFind.compiled.bound "find" + 8) ⋆ R) st.data.dmem)
      { data := s, pc := Kraken.Labels.label! "find" } :=
  LeanQbe.T.Amd64.UnionFind.find_x64_correct 0
    (by simp [List.IsInfixAt, ufSoHost_prog])
    ufSoHost_labelsUnique p x n rep hx s ra R hrdi hrsi hal hmem

theorem uf_so_union_correct
    (p x y : BitVec 64) (n : Nat) (rep : BitVec 64 → BitVec 64)
    (hx : x.toNat < n) (hy : y.toNat < n)
    (s : _root_.MachineData) (ra : Int64) (R : _root_.Mem 64 → Prop)
    (hrdi : s.regs.get64 Reg64.rdi = p)
    (hrsi : s.regs.get64 Reg64.rsi = x)
    (hrdx : s.regs.get64 Reg64.rdx = y)
    (hal : BitVec.toNat (s.regs.get64 Reg64.rsp + 8#64) % 16 = 0)
    (hmem : (LeanQbe.T.Examples.UnionFind.uf p n rep ⋆
      (LeanQbe.T.region
          (s.regs.get64 Reg64.rsp -
            BitVec.ofNat 64 (LeanQbe.T.Amd64.UnionFind.compiled.bound "union"))
          (LeanQbe.T.Amd64.UnionFind.compiled.bound "union") ⋆
        LeanQbe.T.cell64 (s.regs.get64 Reg64.rsp) ra.toBitVec) ⋆ R) s.dmem) :
    Eventually (_root_.step1 _root_.Host.exe)
      (fun st => st.pc = ra ∧
        (∀ r : Reg64, r ∈ [Reg64.rbx, Reg64.rbp, Reg64.r12, Reg64.r13, Reg64.r14, Reg64.r15] →
          st.data.regs.get64 r = s.regs.get64 r) ∧
        st.data.regs.get64 Reg64.rsp = s.regs.get64 Reg64.rsp + 8#64 ∧
        (LeanQbe.T.Examples.UnionFind.uf p n (LeanQbe.T.Examples.UnionFind.merge rep x y) ⋆
          LeanQbe.T.region
            (s.regs.get64 Reg64.rsp -
              BitVec.ofNat 64 (LeanQbe.T.Amd64.UnionFind.compiled.bound "union"))
            (LeanQbe.T.Amd64.UnionFind.compiled.bound "union" + 8) ⋆ R) st.data.dmem)
      { data := s, pc := Kraken.Labels.label! "union" } :=
  LeanQbe.T.Amd64.UnionFind.union_x64_correct 0
    (by simp [List.IsInfixAt, ufSoHost_prog])
    ufSoHost_labelsUnique p x y n rep hx hy s ra R hrdi hrsi hrdx hal hmem

end

section
attribute [local instance] ufAlignedSoHost

theorem uf_aligned_so_find_correct
    (p x : BitVec 64) (n : Nat) (rep : BitVec 64 → BitVec 64) (hx : x.toNat < n)
    (s : _root_.MachineData) (ra : Int64) (R : _root_.Mem 64 → Prop)
    (hrdi : s.regs.get64 Reg64.rdi = p)
    (hrsi : s.regs.get64 Reg64.rsi = x)
    (hal : BitVec.toNat (s.regs.get64 Reg64.rsp + 8#64) % 16 = 0)
    (hmem : (LeanQbe.T.Examples.UnionFind.uf p n rep ⋆
      (LeanQbe.T.region
          (s.regs.get64 Reg64.rsp -
            BitVec.ofNat 64 (LeanQbe.T.Amd64.UnionFind.compiled.bound "find"))
          (LeanQbe.T.Amd64.UnionFind.compiled.bound "find") ⋆
        LeanQbe.T.cell64 (s.regs.get64 Reg64.rsp) ra.toBitVec) ⋆ R) s.dmem) :
    Eventually (_root_.step1 _root_.Host.exe)
      (fun st => st.pc = ra ∧ st.data.regs.get64 Reg64.rax = rep x ∧
        (∀ r : Reg64, r ∈ [Reg64.rbx, Reg64.rbp, Reg64.r12, Reg64.r13, Reg64.r14, Reg64.r15] →
          st.data.regs.get64 r = s.regs.get64 r) ∧
        st.data.regs.get64 Reg64.rsp = s.regs.get64 Reg64.rsp + 8#64 ∧
        (LeanQbe.T.Examples.UnionFind.uf p n rep ⋆
          LeanQbe.T.region
            (s.regs.get64 Reg64.rsp -
              BitVec.ofNat 64 (LeanQbe.T.Amd64.UnionFind.compiled.bound "find"))
            (LeanQbe.T.Amd64.UnionFind.compiled.bound "find" + 8) ⋆ R) st.data.dmem)
      { data := s, pc := Kraken.Labels.label! "find" } :=
  LeanQbe.T.Amd64.UnionFind.find_x64_correct 0
    ufAlignedSo_infix ufAlignedSo_labelsUnique p x n rep hx s ra R hrdi hrsi hal hmem

theorem uf_aligned_so_union_correct
    (p x y : BitVec 64) (n : Nat) (rep : BitVec 64 → BitVec 64)
    (hx : x.toNat < n) (hy : y.toNat < n)
    (s : _root_.MachineData) (ra : Int64) (R : _root_.Mem 64 → Prop)
    (hrdi : s.regs.get64 Reg64.rdi = p)
    (hrsi : s.regs.get64 Reg64.rsi = x)
    (hrdx : s.regs.get64 Reg64.rdx = y)
    (hal : BitVec.toNat (s.regs.get64 Reg64.rsp + 8#64) % 16 = 0)
    (hmem : (LeanQbe.T.Examples.UnionFind.uf p n rep ⋆
      (LeanQbe.T.region
          (s.regs.get64 Reg64.rsp -
            BitVec.ofNat 64 (LeanQbe.T.Amd64.UnionFind.compiled.bound "union"))
          (LeanQbe.T.Amd64.UnionFind.compiled.bound "union") ⋆
        LeanQbe.T.cell64 (s.regs.get64 Reg64.rsp) ra.toBitVec) ⋆ R) s.dmem) :
    Eventually (_root_.step1 _root_.Host.exe)
      (fun st => st.pc = ra ∧
        (∀ r : Reg64, r ∈ [Reg64.rbx, Reg64.rbp, Reg64.r12, Reg64.r13, Reg64.r14, Reg64.r15] →
          st.data.regs.get64 r = s.regs.get64 r) ∧
        st.data.regs.get64 Reg64.rsp = s.regs.get64 Reg64.rsp + 8#64 ∧
        (LeanQbe.T.Examples.UnionFind.uf p n (LeanQbe.T.Examples.UnionFind.merge rep x y) ⋆
          LeanQbe.T.region
            (s.regs.get64 Reg64.rsp -
              BitVec.ofNat 64 (LeanQbe.T.Amd64.UnionFind.compiled.bound "union"))
            (LeanQbe.T.Amd64.UnionFind.compiled.bound "union" + 8) ⋆ R) st.data.dmem)
      { data := s, pc := Kraken.Labels.label! "union" } :=
  LeanQbe.T.Amd64.UnionFind.union_x64_correct 0
    ufAlignedSo_infix ufAlignedSo_labelsUnique p x y n rep hx hy s ra R hrdi hrsi hrdx hal hmem

end

/-- info: 'uf_so_find_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms uf_so_find_correct

/-- info: 'uf_so_union_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms uf_so_union_correct

/-- info: 'uf_aligned_so_find_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms uf_aligned_so_find_correct

/-- info: 'uf_aligned_so_union_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms uf_aligned_so_union_correct

#eval IO.println s!"x64 .so start={ufSoStart}, directives={ufSoSizes.size}, distinctInstrSizes={((ufSoSizes.toList.zip (ufProg.map LeanQbe.T.dirTag)).filterMap fun (sz, tag) => match tag with | .instr => some sz | _ => none).eraseDups}"
EOF
timeout 120 "${RUN_SCOPE[@]}" lake env lean "$TMP_DIR/verify_x64.lean" >"$TMP_DIR/verify_x64.log" 2>&1 &
pid_vx64=$!

cat > "$TMP_DIR/neg_no_interior.lean" <<EOF
import LeanQbe.T.BinaryLayoutElab
import LeanQbe.T.Amd64.BinaryLayout
import LeanQbe.T.Amd64.UnionFind

private abbrev ufProg : _root_.Program := LeanQbe.T.Amd64.UnionFind.compiled.code
binary_layout_x64! ufFail "$TMP_DIR/libuf_x64_aligned.so" for ufProg
EOF
timeout 60 "${RUN_SCOPE[@]}" lake env lean "$TMP_DIR/neg_no_interior.lean" > "$TMP_DIR/neg1.out" 2>&1 &
pid_neg1=$!

cat > "$TMP_DIR/neg_call_pad.lean" <<EOF
import LeanQbe.T.BinaryLayoutElab
import LeanQbe.T.Amd64.BinaryLayout
import LeanQbe.T.Amd64.Frame

open LeanQbe.T.Amd64

private def callPadProg : _root_.Program :=
  [ .label "callee_fn", x64RetD
  , .label "bad_call_fn", x64CallD "callee_fn", .label ".Lloop", x64RetD ]

binary_layout_x64! badCall "$TMP_DIR/libcall_pad_neg.so" for callPadProg
  (absorbPadding := true) (interiorPadding := true)
EOF
timeout 60 "${RUN_SCOPE[@]}" lake env lean "$TMP_DIR/neg_call_pad.lean" > "$TMP_DIR/neg2.out" 2>&1 &
pid_neg2=$!

pid_varm64=""
HAS_AARCH64_GCC=0
if command -v aarch64-linux-gnu-gcc >/dev/null 2>&1; then
  HAS_AARCH64_GCC=1
  aarch64-linux-gnu-gcc -shared -fPIC -o "$TMP_DIR/libuf_arm64.so" \
    "$TMP_DIR/shim_before.c" "$TMP_DIR/uf_arm64.s" "$TMP_DIR/shim_after.c" 2>&1 | \
    { grep -v -e 'SFrame' || true; } >"$TMP_DIR/arm64_link.log"
  cat > "$TMP_DIR/verify_arm64.lean" <<EOF
import LeanQbe.T.BinaryLayout
import LeanQbe.T.BinaryLayoutElab
import LeanQbe.T.Arm64.BinaryLayout
import LeanQbe.T.Arm64.UnionFind

set_option autoImplicit false

private abbrev ufArmProg : _root_.Program :=
  LeanQbe.T.Arm64.UnionFind.compiled.code

binary_layout_arm64! ufArmSo "$TMP_DIR/libuf_arm64.so" for ufArmProg

theorem uf_arm_so_vma_nonzero : ufArmSoStart ≠ 0 := by decide

section
attribute [local instance] ufArmSoHost

theorem uf_arm_so_find_correct
    (p x : BitVec 64) (n : Nat) (rep : BitVec 64 → BitVec 64) (hx : x.toNat < n)
    (s : _root_.MachineData) (ra : Int64) (R : _root_.Mem 64 → Prop)
    (hx0 : (s.regs.getXReg XReg.X0).toBitVec = p)
    (hx1 : (s.regs.getXReg XReg.X1).toBitVec = x)
    (hx30 : s.regs.X30 = ra.toUInt64)
    (hsp : s.regs.SP.toNat % 16 = 0)
    (hmem : (LeanQbe.T.Examples.UnionFind.uf p n rep ⋆
      LeanQbe.T.region
        (s.regs.SP.toBitVec - BitVec.ofNat 64 (LeanQbe.T.Arm64.UnionFind.compiled.bound "find"))
        (LeanQbe.T.Arm64.UnionFind.compiled.bound "find") ⋆ R) s.dmem) :
    Eventually (_root_.step1 _root_.Host.exe)
      (fun st => st.pc = ra ∧ (st.data.regs.getXReg XReg.X0).toBitVec = rep x ∧
        (∀ r : XReg, r ∈ [XReg.X19, XReg.X20, XReg.X21, XReg.X22, XReg.X23, XReg.X24,
          XReg.X25, XReg.X26, XReg.X27, XReg.X28, XReg.X29] →
          st.data.regs.getXReg r = s.regs.getXReg r) ∧
        st.data.regs.SP = s.regs.SP ∧
        (LeanQbe.T.Examples.UnionFind.uf p n rep ⋆
          LeanQbe.T.region
            (s.regs.SP.toBitVec -
              BitVec.ofNat 64 (LeanQbe.T.Arm64.UnionFind.compiled.bound "find"))
            (LeanQbe.T.Arm64.UnionFind.compiled.bound "find") ⋆ R) st.data.dmem)
      { data := s, pc := Kraken.Labels.label! "find" } :=
  LeanQbe.T.Arm64.UnionFind.find_arm64_correct 0
    (by simp [List.IsInfixAt, ufArmSoHost_prog])
    ufArmSoHost_labelsUnique p x n rep hx s ra R hx0 hx1 hx30 hsp hmem

theorem uf_arm_so_union_correct
    (p x y : BitVec 64) (n : Nat) (rep : BitVec 64 → BitVec 64)
    (hx : x.toNat < n) (hy : y.toNat < n)
    (s : _root_.MachineData) (ra : Int64) (R : _root_.Mem 64 → Prop)
    (hx0 : (s.regs.getXReg XReg.X0).toBitVec = p)
    (hx1 : (s.regs.getXReg XReg.X1).toBitVec = x)
    (hx2 : (s.regs.getXReg XReg.X2).toBitVec = y)
    (hx30 : s.regs.X30 = ra.toUInt64)
    (hsp : s.regs.SP.toNat % 16 = 0)
    (hmem : (LeanQbe.T.Examples.UnionFind.uf p n rep ⋆
      LeanQbe.T.region
        (s.regs.SP.toBitVec - BitVec.ofNat 64 (LeanQbe.T.Arm64.UnionFind.compiled.bound "union"))
        (LeanQbe.T.Arm64.UnionFind.compiled.bound "union") ⋆ R) s.dmem) :
    Eventually (_root_.step1 _root_.Host.exe)
      (fun st => st.pc = ra ∧
        (∀ r : XReg, r ∈ [XReg.X19, XReg.X20, XReg.X21, XReg.X22, XReg.X23, XReg.X24,
          XReg.X25, XReg.X26, XReg.X27, XReg.X28, XReg.X29] →
          st.data.regs.getXReg r = s.regs.getXReg r) ∧
        st.data.regs.SP = s.regs.SP ∧
        (LeanQbe.T.Examples.UnionFind.uf p n (LeanQbe.T.Examples.UnionFind.merge rep x y) ⋆
          LeanQbe.T.region
            (s.regs.SP.toBitVec -
              BitVec.ofNat 64 (LeanQbe.T.Arm64.UnionFind.compiled.bound "union"))
            (LeanQbe.T.Arm64.UnionFind.compiled.bound "union") ⋆ R) st.data.dmem)
      { data := s, pc := Kraken.Labels.label! "union" } :=
  LeanQbe.T.Arm64.UnionFind.union_arm64_correct 0
    (by simp [List.IsInfixAt, ufArmSoHost_prog])
    ufArmSoHost_labelsUnique p x y n rep hx hy s ra R hx0 hx1 hx2 hx30 hsp hmem

end

/-- info: 'uf_arm_so_find_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms uf_arm_so_find_correct

/-- info: 'uf_arm_so_union_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms uf_arm_so_union_correct

#eval IO.println s!"arm64 .so start={ufArmSoStart}, directives={ufArmSoSizes.size}"
EOF
  timeout 120 "${RUN_SCOPE[@]}" lake env lean "$TMP_DIR/verify_arm64.lean" >"$TMP_DIR/verify_arm64.log" 2>&1 &
  pid_varm64=$!
fi

rc_vx64=0; wait "$pid_vx64" || rc_vx64=$?
[ -s "$TMP_DIR/verify_x64.log" ] && cat "$TMP_DIR/verify_x64.log"
[ "$rc_vx64" -eq 0 ] || exit "$rc_vx64"

if wait "$pid_neg1"; then
  echo "FAIL: expected interiorPadding := false to reject toATTAligned binary" >&2
  exit 1
fi

if wait "$pid_neg2"; then
  echo "FAIL: expected interiorPadding := true to reject call followed by padding" >&2
  exit 1
fi
if ! grep -q "follows call instruction" "$TMP_DIR/neg2.out"; then
  echo "FAIL: expected 'follows call instruction' diagnostic in neg2.out:" >&2
  cat "$TMP_DIR/neg2.out" >&2
  exit 1
fi

echo "[5/6] Live scale smoke test on ariscaX64Cert.code (45 fns, noncomputable LinkedCert.code)..."
cat > "$TMP_DIR/verify_arisca_scale.lean" <<EOF
import LeanQbe.T.BinaryLayout
import LeanQbe.T.BinaryLayoutElab
import LeanQbe.T.Amd64.BinaryLayout
import LeanQbe.T.MainCertBinaryHost
import LeanQbe.T.Amd64.AriscaCert

set_option autoImplicit false

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Amd64.AriscaCert
open LeanQbe.T.Examples.Arisca.Src.Module
open Kraken (Labels)

private noncomputable abbrev ariscaProg : _root_.Program :=
  ariscaX64Cert.code

binary_layout_x64! ariscaSo "$ARISC_SO" for ariscaProg
  (absorbPadding := true) (interiorPadding := true)
  (labels := false) (compileDefs := false)

theorem ariscaSo_vma_nonzero : ariscaSoStart ≠ 0 := by decide

theorem ariscaSo_labelsUnique : @Host.LabelsUnique ariscaSoHost :=
  ariscaX64Cert.labelsUnique_of_prog ariscaSoHost ariscaSoHost_prog

theorem ariscaSo_infix : ariscaProg.IsInfixAt (@Host.prog ariscaSoHost) 0 :=
  ariscaX64Cert.code_infix_of_prog ariscaSoHost ariscaSoHost_prog

section
attribute [local instance] ariscaSoHost

theorem ariscaSo_entry_eventually (Γ : Env) (hM : ModuleOk Γ ariscaModule)
    (hnoex : ∀ g ∈ ariscaModule.fns, InlNoExit Γ g)
    (aig_ptr aig_len art_ptr art_len work_ptr work_len : BitVec 64)
    {m : Mem 64} {Q : Post [i64]}
    (hspec : Γ "arisca_check_bytes" [i64, i64, i64, i64, i64, i64] [i64]
      (aig_ptr, aig_len, art_ptr, art_len, work_ptr, work_len, ()) m Q
      (fun _ _ _ _ => False))
    (s : MachineData) (ra : Int64) (R : Mem 64 → Prop)
    (hrdi : s.regs.get64 .rdi = aig_ptr)
    (hrsi : s.regs.get64 .rsi = aig_len)
    (hrdx : s.regs.get64 .rdx = art_ptr)
    (hrcx : s.regs.get64 .rcx = art_len)
    (hr8 : s.regs.get64 .r8 = work_ptr)
    (hr9 : s.regs.get64 .r9 = work_len)
    (hsp : (s.regs.get64 .rsp + 8#64).toNat % 16 = 0)
    (hmem : s.dmem =⋆ Eq m ⋆
      (region (s.regs.get64 .rsp -
          BitVec.ofNat 64 (ariscaX64Cert.bound "arisca_check_bytes"))
          (ariscaX64Cert.bound "arisca_check_bytes") ⋆
        cell64 (s.regs.get64 .rsp) ra.toBitVec) ⋆ R) :
    Eventually (step1 Host.exe)
      (fun st =>
        st.pc = ra ∧
        (∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15],
          st.data.regs.get64 r = s.regs.get64 r) ∧
        st.data.regs.get64 .rsp = s.regs.get64 .rsp + 8#64 ∧
        ∃ m', Q (st.data.regs.get64 .rax, ()) m' ∧
          (st.data.dmem =⋆ Eq m' ⋆
            region (s.regs.get64 .rsp -
                BitVec.ofNat 64 (ariscaX64Cert.bound "arisca_check_bytes"))
              (ariscaX64Cert.bound "arisca_check_bytes" + 8) ⋆ R))
      ⟨s, Labels.label! "arisca_check_bytes"⟩ :=
  ariscaX64_entry_eventually_of_moduleOk Γ hM hnoex 0 ariscaSo_infix ariscaSo_labelsUnique
    aig_ptr aig_len art_ptr art_len work_ptr work_len hspec s ra R
    hrdi hrsi hrdx hrcx hr8 hr9 hsp hmem

end

/-- info: 'ariscaSo_labelsUnique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ariscaSo_labelsUnique

/-- info: 'ariscaSo_entry_eventually' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ariscaSo_entry_eventually
EOF

T_SCALE_START=$(date +%s%3N)
timeout 180 "${RUN_SCOPE[@]}" lake env lean "$TMP_DIR/verify_arisca_scale.lean"
T_SCALE_END=$(date +%s%3N)
echo "ariscaX64Cert.code live .so scale test elapsed: $((T_SCALE_END - T_SCALE_START)) ms"

if [ "$HAS_AARCH64_GCC" -eq 1 ]; then
  echo "[6/6] Verifying AArch64 binary_layout_arm64! on real .so + UnionFind proofs..."
  [ -s "$TMP_DIR/arm64_link.log" ] && cat "$TMP_DIR/arm64_link.log"
  rc_varm64=0; wait "$pid_varm64" || rc_varm64=$?
  [ -s "$TMP_DIR/verify_arm64.log" ] && cat "$TMP_DIR/verify_arm64.log"
  [ "$rc_varm64" -eq 0 ] || exit "$rc_varm64"
else
  echo "[6/6] Skipping AArch64 cross-link check (aarch64-linux-gnu-gcc not present)."
fi

echo "PASS: test/binary_layout/run.sh"
