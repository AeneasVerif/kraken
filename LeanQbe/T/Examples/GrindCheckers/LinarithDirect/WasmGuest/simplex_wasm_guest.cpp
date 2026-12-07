// Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
// Released under Apache 2.0 license as described in the file LICENSE.
//
// Freestanding 0-WASI wasm32 entrypoint for the LFK1 Dual-Simplex solver guest.
// Exports a single function `simplex_wasm_solve` with 3 i32 params <= maxWasmParams (4)
// and 1 i32 result <= maxWasmResults (2), matching `wasmI32x3GuestSpec`.
#include "simplex_core.hpp"

extern "C" {

__attribute__((noinline)) void* memset(void* dst, int c, size_t n) {
  uint8_t* d = static_cast<uint8_t*>(dst);
  uint8_t v = static_cast<uint8_t>(c);
  for (size_t i = 0; i < n; ++i) d[i] = v;
  return dst;
}

__attribute__((noinline)) void* memcpy(void* dst, const void* src, size_t n) {
  uint8_t* d = static_cast<uint8_t*>(dst);
  const uint8_t* s = static_cast<const uint8_t*>(src);
  for (size_t i = 0; i < n; ++i) d[i] = s[i];
  return dst;
}

__attribute__((noinline)) void* memmove(void* dst, const void* src, size_t n) {
  uint8_t* d = static_cast<uint8_t*>(dst);
  const uint8_t* s = static_cast<const uint8_t*>(src);
  if (d < s) {
    for (size_t i = 0; i < n; ++i) d[i] = s[i];
  } else {
    for (size_t i = n; i > 0; --i) d[i - 1] = s[i - 1];
  }
  return dst;
}

uint32_t simplex_wasm_solve(uint32_t prob_off, uint32_t cert_off, uint32_t max_cert) {
  return lfk_simplex::simplex_solve_core(lfk_simplex::wasm_linear_mem(),
                                         prob_off, cert_off, max_cert);
}

}  // extern "C"
