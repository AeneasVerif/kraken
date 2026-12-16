// Compiled PHOAS-to-Native x86-64 JIT Compiler + Assembler C-ABI Bridge.
//
// Exposes a self-contained C-ABI surface for `lk_full_kernel_shim.cpp` (and standalone /
// inside-`bin/lean` callers) implementing the frozen `Qbe3Wp` contract with full security gates:
//   1. Lazily loads `libleanqbe_phoas_jit.so` (`RTLD_NOW | RTLD_LOCAL`) and runs ONLY the
//      post-initialization-safe `runtime_initialize_*` + bridge `meta_initialize_*` entrypoints.
//   2. Enforces `Quot.init` + `EnvPinned` module-origin & canonical `ConstantInfo` verification
//      plus `Std3GuardElab` gating on both `mod` (including full-closure IR verification on
//      reloaded `isMeta := true` environments) and `hwp` (`arg 5`, rejecting `sorryAx` and any
//      non-std3 axiom).
//   3. Evaluates `mod_const_name` in compiled Lean -> compiled `FlatModule.ofModule` (zero
//      kernel `whnf`) -> verified LeanQbe compiler + `Spill.hints` -> verified x86-64 assembler.
//   4. W^X-maps (`mmap(RW) -> memcpy -> mprotect(RX) -> clear_cache -> readback`) the machine
//      code and caches immutable `(Code, entry_off)` handles by exact 4-pointer env identity +
//      post-gate IR env identity + content-addressed code hash.
//   5. Executes `(b0_ptr, b0_len, b1_ptr, b1_len, b2_ptr, b2_len) -> (rc, b0', b1', b2')` in the
//      exact deterministic fixed-VA private arena (`0x1000000000ULL`, `MAP_FIXED_NOREPLACE`,
//      mutex-guarded `g_qbe3_arena_mtx`, `b0+b1+b2 <= qbe3MaxBytes = 0x1000000000ULL`).
//   6. Provides `lk_phoas_jit_eval_qbe3wp_expr` implementing strict canonical compact O(1) Kernel
//      `ByteArray` `Expr` decoding and `/proc/self/pagemap` (present|swapped, fail-safe full-scan
//      fallback) zero-fault output encoding.

#pragma once

#include <stddef.h>
#include <stdint.h>
#include <lean/lean.h>

#ifdef __cplusplus
extern "C" {
#endif

#define LK_QBE3_BASE_ADDR 0x1000000000ULL
#define LK_QBE3_MAX_BYTES 0x1000000000ULL

enum LkPhoasJitStatus {
  LK_PHOAS_JIT_OK        = 0,
  LK_PHOAS_JIT_ERR_INIT  = 1, /* shared lib not found / dlopen / init failed */
  LK_PHOAS_JIT_ERR_ARGS  = 2, /* invalid null pointer / oversized buffer / bad arity */
  LK_PHOAS_JIT_ERR_GATE  = 3, /* EnvPinned / Std3Guard / hwp / eval / compiler / asm failure */
  LK_PHOAS_JIT_ERR_MMAP  = 4, /* W^X mmap / mprotect(RX) / readback failure */
  LK_PHOAS_JIT_ERR_SIG   = 5, /* entry signature mismatch (e.g. not 3-ByteArray 6-arg) */
  LK_PHOAS_JIT_ERR_ARENA = 6  /* fixed-VA 0x1000000000ULL arena mmap or size cap failed */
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

/* One-shot compile-or-hit + execute for 3-ByteArray calls. */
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

/* Full `Qbe3Wp` Mode-V compact O(1) Kernel `Expr` runner:
 *   - Enforces P0-1 (`hwp` `<= std3` proof gate), P0-2 (`Quot.init` + full `EnvPinned`),
 *     P0-3 (strict canonical `OfNat` decoding), P0-4 (`/proc/self/pagemap` present|swapped),
 *     P0-5 (full-closure IR verification), P1-1 (strict cache keys), and P1-2 (`qbe3MaxBytes`).
 *   - All Lean object arguments are BORROWED.
 *   - `hwp_expr` MUST be non-NULL (proof of `Qbe3WpSingleton mod fn b0 b1 b2`).
 *   - Returns an OWNED Lean `Expr` for `Prod.mk (UInt64.ofNat rc) (Prod.mk b0' (Prod.mk b1' b2'))`
 *     or NULL on any fail-closed rejection! */
lean_object* lk_phoas_jit_eval_qbe3wp_expr(
    lean_object* env,
    int is_kernel_env,
    lean_object* mod_expr,
    lean_object* fn_expr,
    lean_object* b0_expr,
    lean_object* b1_expr,
    lean_object* b2_expr,
    lean_object* hwp_expr,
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

/* Clear the Tier-1 / Tier-1b lookup caches (keeps immutable W^X `mmap` code pages alive). */
void lk_phoas_jit_clear_lookup_cache(void);

/* Encode a `Lean.Name` (BORROWED) into a canonical, provably injective tagged byte key.
 * Returns 1 on success (writing exact byte count to `*out_len`, and bytes to `out_buf`
 * without assuming NUL-termination of interior bytes), or 0 fail-closed on invalid/deep/
 * big-nat `Lean.Name` or insufficient `out_cap`. */
int lk_phoas_jit_encode_name_key(
    lean_object* nm,
    char* out_buf,
    size_t out_cap,
    size_t* out_len);

#ifdef __cplusplus
}
#endif
