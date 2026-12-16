// Compiled PHOAS-to-Native x86-64 JIT Compiler + Assembler C-ABI Bridge.
//
// Exposes a self-contained C-ABI surface for `lk_full_kernel_shim.cpp` (and standalone /
// inside-`bin/lean` callers) implementing the frozen Trigger-1 `Qbe3Wp` contract:
//   1. Lazily loads `libleanqbe_phoas_jit.so` (`RTLD_NOW | RTLD_LOCAL`) and runs ONLY the
//      post-initialization-safe `runtime_initialize_*` + bridge `meta_initialize_*` entrypoints
//      (zero env-extension/attribute registration, zero symbol collisions inside `bin/lean`).
//   2. Gates `mod_const_name : LeanQbe.T.Module` on `<= std3` + `0` user `@[extern]` /
//      `@[implemented_by]` / `@[csimp]` via `Std3GuardElab` (with two-tier in-process caching).
//   3. Evaluates `mod_const_name` in compiled Lean -> compiled `FlatModule.ofModule` (zero
//      kernel `whnf`) -> verified LeanQbe compiler + `Spill.hints` -> verified x86-64 assembler.
//   4. W^X-maps (`mmap(RW) -> memcpy -> mprotect(RX) -> clear_cache -> readback`) the machine
//      code and caches immutable `(Code, entry_off)` handles by `(env_stamp, mod, fn)` +
//      content-addressed code hash.
//   5. Executes the canonical 3-ByteArray Mode-V signature
//      `(b0_ptr, b0_len, b1_ptr, b1_len, b2_ptr, b2_len) -> (rc, b0', b1', b2')` in the exact
//      deterministic fixed-VA private arena (`0x1000000000ULL`, `MAP_FIXED_NOREPLACE`,
//      mutex-guarded `g_qbe3_arena_mtx`, `arenaStride(n) = ((n / 4096) + 1) * 4096`).
//   6. Provides `lk_phoas_jit_eval_qbe3wp_expr` implementing the compact O(1) Kernel `ByteArray`
//      `Expr` input/output protocol (`zeroByteArray`, `paddedByteArray`, `SizedBytes.toByteArray`,
//      `decodeByteArray`, `ByteArray.empty`, `ByteArray.mk`) with `mincore` zero-fault readback.

#pragma once

#include <stddef.h>
#include <stdint.h>
#include <lean/lean.h>

#ifdef __cplusplus
extern "C" {
#endif

#define LK_QBE3_BASE_ADDR 0x1000000000ULL

enum LkPhoasJitStatus {
  LK_PHOAS_JIT_OK        = 0,
  LK_PHOAS_JIT_ERR_INIT  = 1, /* shared lib not found / dlopen / init failed */
  LK_PHOAS_JIT_ERR_ARGS  = 2, /* invalid null pointer / oversized buffer / bad arity */
  LK_PHOAS_JIT_ERR_GATE  = 3, /* Std3Guard / type / eval / compiler / assembler failure */
  LK_PHOAS_JIT_ERR_MMAP  = 4, /* W^X mmap / mprotect(RX) / readback failure */
  LK_PHOAS_JIT_ERR_SIG   = 5, /* entry signature mismatch (e.g. not 3-ByteArray 6-arg) */
  LK_PHOAS_JIT_ERR_ARENA = 6  /* fixed-VA 0x1000000000ULL arena mmap failed */
};

/* Immutable W^X-mapped (`PROT_READ | PROT_EXEC`) x86-64 native code handle. */
typedef struct LkPhoasJitCode {
  void*    code_base;
  size_t   code_size;
  size_t   entry_off;
  uint64_t code_hash64;
  uint8_t  arity;
  uint8_t  is_3bytearray;
  uint8_t  cache_hit;
} LkPhoasJitCode;

/* Result of a 3-ByteArray native execution. */
typedef struct LkPhoasJit3BufResult {
  uint64_t rc;
  uint64_t exec_ns;
} LkPhoasJit3BufResult;

/* Bridge telemetry counters. */
typedef struct LkPhoasJitStats {
  uint64_t compile_calls;
  uint64_t cache_hits;
  uint64_t cache_misses;
  uint64_t compile_errors;
  uint64_t exec_calls;
  uint64_t total_compile_ns;
  uint64_t total_mmap_ns;
  uint64_t total_exec_ns;
} LkPhoasJitStats;

/* Load and initialize `libleanqbe_phoas_jit.so` (if `so_path == NULL`, checks
 * `LK_PHOAS_JIT_SO` env var and falls back to `libleanqbe_phoas_jit.so`). Idempotent. */
int lk_phoas_jit_init(const char* so_path, char* err_buf, size_t err_cap);

/* Gate, compile, assemble, W^X-load, and cache `(mod_const_name, fn_name)`.
 * Both `env` and `mod_const_name` are BORROWED (refcounts preserved).
 * Set `is_kernel_env = 1` for `Lean.Kernel.Environment`, `0` for `Lean.Environment`. */
int lk_phoas_jit_compile_and_load(
    lean_object* env,
    int is_kernel_env,
    lean_object* mod_const_name,
    const char* fn_name,
    LkPhoasJitCode* out_code,
    char* err_buf,
    size_t err_cap);

/* Execute a loaded 3-ByteArray function `(b0_ptr, b0_len, b1_ptr, b1_len, b2_ptr, b2_len)`
 * at the deterministic fixed-VA arena `0x1000000000ULL` (`MAP_FIXED_NOREPLACE`, mutex-guarded).
 * All 3 buffers are writable and copied back into `out_b{0,1,2}` (may alias or be NULL). */
int lk_phoas_jit_call_3ba(
    const LkPhoasJitCode* code,
    const uint8_t* b0, size_t b0_len, uint8_t* out_b0,
    const uint8_t* b1, size_t b1_len, uint8_t* out_b1,
    const uint8_t* b2, size_t b2_len, uint8_t* out_b2,
    LkPhoasJit3BufResult* out_res,
    char* err_buf,
    size_t err_cap);

/* One-shot compile-or-hit + execute for 3-ByteArray Mode-V triggers. */
int lk_phoas_jit_run_3ba(
    lean_object* env,
    int is_kernel_env,
    lean_object* mod_const_name,
    const char* fn_name,
    const uint8_t* b0, size_t b0_len, uint8_t* out_b0,
    const uint8_t* b1, size_t b1_len, uint8_t* out_b1,
    const uint8_t* b2, size_t b2_len, uint8_t* out_b2,
    LkPhoasJit3BufResult* out_res,
    LkPhoasJitCode* out_code,
    char* err_buf,
    size_t err_cap);

/* Trigger-1 `Qbe3Wp` compact O(1) Kernel `Expr` runner:
 *   - `kenv`       : BORROWED `Lean.Kernel.Environment` (`is_kernel_env = 1`) or
 *                    `Lean.Environment` (`is_kernel_env = 0`)
 *   - `mod_expr`   : BORROWED `Expr` (expected `.const modConst []`)
 *   - `fn_expr`    : BORROWED `Expr` (expected `.lit (.strVal fnName)`)
 *   - `b0/1/2_expr`: BORROWED `Expr`s (`zeroByteArray`, `paddedByteArray`,
 *                    `SizedBytes.toByteArray`, `decodeByteArray`, `ByteArray.empty`,
 *                    `ByteArray.mk (Array.mk [...])`)
 *   - Returns an OWNED Lean `Expr` for `Prod.mk (UInt64.ofNat rc) (Prod.mk b0' (Prod.mk b1' b2'))`
 *     using zero-fault `mincore` identity reuse / `zeroByteArray` / `paddedByteArray`,
 *     or NULL on any fail-closed rejection! */
lean_object* lk_phoas_jit_eval_qbe3wp_expr(
    lean_object* env,
    int is_kernel_env,
    lean_object* mod_expr,
    lean_object* fn_expr,
    lean_object* b0_expr,
    lean_object* b1_expr,
    lean_object* b2_expr,
    LkPhoasJitCode* out_code,
    LkPhoasJit3BufResult* out_res,
    char* err_buf,
    size_t err_cap);

/* Direct 6-register `call6` execution helper (for scalar/register-arg modules like `Collatz`). */
int lk_phoas_jit_call6(
    const LkPhoasJitCode* code,
    uint64_t a0, uint64_t a1, uint64_t a2,
    uint64_t a3, uint64_t a4, uint64_t a5,
    uint64_t* out_rc,
    uint64_t* out_exec_ns,
    char* err_buf,
    size_t err_cap);

/* Query bridge telemetry counters. */
void lk_phoas_jit_get_stats(LkPhoasJitStats* out_stats);

/* Clear the Tier-1 lookup cache (keeps immutable W^X `mmap` code pages alive). */
void lk_phoas_jit_clear_lookup_cache(void);

#ifdef __cplusplus
}
#endif
