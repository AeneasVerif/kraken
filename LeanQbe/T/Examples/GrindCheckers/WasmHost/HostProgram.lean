/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.C0
public import LeanQbe.T.Logic.Mem
public import LeanQbe.T.Module
public import LeanQbe.T.Wf
public import LeanQbe.T.Wasm.Contract
public import LeanQbe.T.Wasm.HostGuestLink
import LeanQbe.T.Examples.GrindCheckers.Common.Elab

/-!
# `GrindCheckers.WasmHost.HostProgram`: Generic TOCTOU-Free Wasm-SFI C0 Host Wrapper

Defines ONE reusable, solver-agnostic C0 host wrapper (`grind_wasm_solve_and_check_bytes`) and
symbol-renaming combinator (`mkGrindWasmHostFn` / `mkGrindWasmHostMod`) for Paradigm C
self-certifying `grind` solvers (`Linarith`, `Cutsat`, `CommRing`, `AC`):
1. Takes `canon3BufAbi`-compatible 6-argument ABI `(prob, prob_len, aux, aux_len, work, work_len)`
   where `prob` is denoted linearly once in the Lean kernel and `aux` is an optional 8-byte LE
   `u64` fuel budget (`0` bytes -> default `100_000_000`).
2. Partitions `work` cleanly via `⋆`:
   - `[0 .. 24)`: `vm_ctx = { mem_base, mem_len, mem_cap }`
   - `[24 .. 32)`: alignment padding
   - `[32 .. 32 + wasm_cap)`: sandboxed linear memory `wasm_mem` (`wasm_cap` multiple of `64 KiB`,
     `128 KiB ≤ wasm_cap ≤ 1 GiB`, ~75% of `work_len - 32`).
   - `[32 + wasm_cap .. work_len)`: host `checker_work` (in frame `R`, untouchable by guest!).
3. Resets `Wasm.Normalize` `[1016 .. 1024)` (`initFlagSlot`/`spSlot`), copies `prob_len` to
   `wasm_mem[16384..16392)` and `prob[0..prob_len)` unidirectionally to `wasm_mem[16392..)`.
4. Invokes the `T/Wasm`-lowered acyclic solver guest (`grind_wasm_guest`) with host `prob` and
   `checker_work` mathematically separated (`⋆`) inside `WasmMemInv`'s frame `R`.
5. Bounds-checks `(status, rem_fuel, cert_len)` and invokes the verified `CheckerBytesSpec` C0
   checker (`grind_wasm_checker`) against the **UNTOUCHED** host copy of `prob`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.GrindCheckers.WasmHost

open Std.ExtHashMap LeanQbe.T LeanQbe.T.Frontend.C0
open LeanQbe.T.Wasm LeanQbe.T.Wasm.HostGuestLink

@[expose] public section

grind_c0! grindWasmHost "
typedef C0_RET3(u32, u64, u32) grind_wasm_ret;

extern grind_wasm_ret grind_wasm_guest(u64 vm_ctx, u64 fuel,
                                       u32 prob_off, u32 cert_off, u32 max_cert);
extern u64 grind_wasm_checker(const u8 *prob, u64 prob_len,
                              const u8 *cert, u64 cert_len,
                              u8 *work, u64 work_len);

u64 grind_wasm_solve_and_check_bytes(const u8 *prob, u64 prob_len,
                                     const u8 *aux, u64 aux_len,
                                     u8 *work, u64 work_len) {
  if (work_len < 131104ULL) { return 0ULL; }
  u64 avail = work_len - 32ULL;
  u64 raw_cap = (avail - (avail >> 2ULL)) & 0xFFFFFFFFFFFF0000ULL;
  u64 wasm_cap = (raw_cap > 0x40000000ULL) ? 0x40000000ULL : raw_cap;
  if (wasm_cap < 131072ULL) { return 0ULL; }
  if (prob_len > wasm_cap - 16512ULL) { return 0ULL; }

  u64 in_off = 16384ULL;
  u64 prob_end = 16392ULL + prob_len;
  u64 cert_off = (prob_end + 7ULL) & 0xFFFFFFFFFFFFFFF8ULL;
  if (cert_off >= wasm_cap) { return 0ULL; }
  u64 rem_wasm = wasm_cap - cert_off;
  u64 max_cert = (rem_wasm >> 2ULL) & 0xFFFFFFFFFFFFFFF8ULL;
  if (max_cert < 16ULL) { return 0ULL; }

  u64 fuel = 100000000ULL;
  if (aux_len >= 8ULL) {
    const u64 *aux64 = (const u64 *)aux;
    fuel = aux64[0ULL];
  }

  u64 mem_base = (u64)work + 32ULL;
  u64 *vm = (u64 *)work;
  vm[0ULL] = mem_base;
  vm[1ULL] = wasm_cap;
  vm[2ULL] = wasm_cap;

  u64 *init_slot = (u64 *)(mem_base + 1016ULL);
  init_slot[0ULL] = 0ULL;

  u64 *len_slot = (u64 *)(mem_base + in_off);
  len_slot[0ULL] = prob_len;

  u8 *dst = (u8 *)(mem_base + 16392ULL);
  u64 i = 0ULL;
  while (i < prob_len) {
    dst[i] = prob[i];
    i = i + 1ULL;
  }

  u32 status = 0u;
  u64 rem_fuel = 0ULL;
  u32 cert_len = 0u;
  C0_TIE3(status, rem_fuel, cert_len,
          grind_wasm_guest((u64)work, fuel, (u32)in_off, (u32)cert_off, (u32)max_cert));

  u64 mem_len2 = vm[1ULL];
  if (status != 0u) { return 0ULL; }
  if (mem_len2 > wasm_cap) { return 0ULL; }
  u64 clen64 = (u64)cert_len;
  if (clen64 > max_cert) { return 0ULL; }
  if (cert_off > mem_len2) { return 0ULL; }
  if (clen64 > mem_len2 - cert_off) { return 0ULL; }

  u64 chk_ptr = mem_base + wasm_cap;
  u64 chk_len = avail - wasm_cap;
  return grind_wasm_checker(prob, prob_len, (const u8 *)(mem_base + cert_off), clen64,
                            (u8 *)chk_ptr, chk_len);
}
"

/-! ## Generic `CheckerBytesSpec` & Extern Signatures -/

/-- Polymorphic `canon3BufAbi`-compatible byte-buffer specification shared by all Paradigm C
verified `grind` checkers (`lfk_check_bytes`, `lia_check_bytes`, `crp_ideal_check_bytes`,
`ac_check_bytes`) and preserved identically by `grind_wasm_solve_and_check_bytes`. -/
def CheckerBytesSpec (PostProp : List UInt8 → Prop) :
    Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (probPtr, probLen, certPtr, certLen, workPtr, workLen, ()) m Q _ =>
    ∃ (pb cb wb : List UInt8) (R : Mem 64 → Prop),
      (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wb ⋆ R) m ∧
      probLen.toNat = pb.length ∧ certLen.toNat = cb.length ∧ workLen.toNat = wb.length ∧
      pb.length < 2 ^ 60 ∧ cb.length < 2 ^ 60 ∧ wb.length < 2 ^ 60 ∧
      ∀ (rc : BitVec 64) (wb' : List UInt8) (m' : Mem 64),
        wb'.length = wb.length →
        (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wb' ⋆ R) m' →
        (rc = 1#64 → PostProp pb) →
        Q (rc, ()) m'

/-- Typed C0 extern declaration for any verified 6-argument `CheckerBytesSpec` checker. -/
def checkerBytesExtern (checkerName : Sym) : Extern :=
  ⟨checkerName, [i64, i64, i64, i64, i64, i64], [i64]⟩

/-! ## Pure Structural Call Renaming (`renameCallsExpr` / `mkGrindWasmHostMod`) -/

mutual
/-- Structural call-target renaming on a PHOAS `Expr`. -/
def renameCallsExpr {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (ren : Sym → Sym) : Expr V L rs → Expr V L rs
  | .let_ op k => .let_ op (fun r => renameCallsExpr ren (k r))
  | .roAddr sym k => .roAddr sym (fun p => renameCallsExpr ren (k p))
  | .fnAddr sym k => .fnAddr (ren sym) (fun p => renameCallsExpr ren (k p))
  | .load t a k => .load t a (fun v => renameCallsExpr ren (k v))
  | .store v a k => .store v a (renameCallsExpr ren k)
  | .call f (hint := h) args k =>
    .call (ren f) (hint := h) args (fun r => renameCallsExpr ren (k r))
  | .callTable tbl idx args k =>
    .callTable { tbl with targets := tbl.targets.map ren } idx args
      (fun r => renameCallsExpr ren (k r))
  | .callInd fn args k => .callInd fn args (fun r => renameCallsExpr ren (k r))
  | .stackalloc size align body k =>
    .stackalloc size align (fun p d => renameCallsExpr ren (body p d))
      (fun r => renameCallsExpr ren (k r))
  | .jnz c t e => .jnz c (renameCallsExpr ren t) (renameCallsExpr ren e)
  | .jump j args => .jump j args
  | .ret vs => .ret vs
  | .exit f args => .exit f args
  | .hlt => .hlt
  | .group bodies k =>
    .group (fun Js => renameCallsBlocks ren (bodies Js)) (fun Js => renameCallsExpr ren (k Js))

/-- Structural call-target renaming on PHOAS `Blocks`. -/
def renameCallsBlocks {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (ren : Sym → Sym) : {sig : List (List Ty)} → Blocks V L rs sig → Blocks V L rs sig
  | _, .nil => .nil
  | _, .cons b bs => .cons (fun xs => renameCallsExpr ren (b xs)) (renameCallsBlocks ren bs)
end

/-- Structural call-target renaming on a closed `Func`. -/
def renameCallsFunc {as rs : List Ty} (ren : Sym → Sym) (f : Func as rs) : Func as rs :=
  fun V L xs => renameCallsExpr ren (f V L xs)

/-- Symbol renaming map specializing `grind_wasm_guest` and `grind_wasm_checker`. -/
def grindWasmRename (guestName checkerName : Sym) (s : Sym) : Sym :=
  if s == "grind_wasm_guest" then guestName
  else if s == "grind_wasm_checker" then checkerName
  else s

/-- Instantiate the reusable TOCTOU host wrapper with custom `(entryName, guestName,
checkerName)`. -/
def mkGrindWasmHostFn (entryName guestName checkerName : Sym) : Fn :=
  { name := entryName
    as := [i64, i64, i64, i64, i64, i64]
    rs := [i64]
    body := renameCallsFunc (grindWasmRename guestName checkerName)
      grind_wasm_solve_and_check_bytes_body }

/-- Standalone 1-function host wrapper `Module` declaring `guestName` and `checkerName` externs. -/
def mkGrindWasmHostMod (entryName guestName checkerName : Sym) : Module :=
  { fns := [mkGrindWasmHostFn entryName guestName checkerName]
    externs := [wasmI32x3GuestExtern guestName, checkerBytesExtern checkerName]
    exits := [] }

/-- Contract environment for `mkGrindWasmHostMod entryName guestName checkerName`. -/
def grindWasmHostEnv (entryName guestName checkerName : Sym)
    (PostProp : List UInt8 → Prop) : Env :=
  fun f as bs xs m Q X =>
    if h1 : f = entryName ∧ as = [i64, i64, i64, i64, i64, i64] ∧ bs = [i64] then
      CheckerBytesSpec PostProp (h1.2.1 ▸ xs) m (h1.2.2 ▸ Q) X
    else if h2 : f = guestName ∧ as = [i64, i64, i32, i32, i32] ∧ bs = [i32, i64, i32] then
      wasmI32x3GuestSpec (h2.2.1 ▸ xs) m (h2.2.2 ▸ Q) X
    else if h3 : f = checkerName ∧ as = [i64, i64, i64, i64, i64, i64] ∧ bs = [i64] then
      CheckerBytesSpec PostProp (h3.2.1 ▸ xs) m (h3.2.2 ▸ Q) X
    else False

end

end LeanQbe.T.Examples.GrindCheckers.WasmHost
