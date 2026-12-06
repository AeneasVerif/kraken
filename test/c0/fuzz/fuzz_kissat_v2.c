/* Coverage-guided libFuzzer target for 454-fn Kissat V2 C0 solver compiled WITHOUT
 * -fwrapv/-fno-strict-aliasing under strict UBSan/ASan/signed-integer-overflow/shift.
 * Exercises both raw mutated DIMACS byte streams and structured CNF formulas, verifying
 * every SAT (10) model with kissat_verify_dimacs_model. */
#include "kissat_verify.h"

#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

extern uint64_t kissat_solve_bytes(
    const uint8_t *cnf_ptr, uint64_t cnf_len,
    uint8_t *work_ptr, uint64_t work_len, uint64_t fuel);

static void run_kissat_checked(const uint8_t *cnf, size_t cnf_len,
                               size_t work_len, uint64_t fuel) {
  uint8_t *cbuf = (uint8_t *)malloc(cnf_len == 0U ? 1U : cnf_len);
  uint64_t *wbuf64 = NULL;
  size_t wwords = (work_len + 7U) / 8U;
  if (!cbuf) abort();
  if (cnf_len > 0U) memcpy(cbuf, cnf, cnf_len);
  wbuf64 = (uint64_t *)malloc((wwords == 0U ? 1U : wwords) * 8U);
  if (!wbuf64) abort();
  memset(wbuf64, 0xA5, (wwords == 0U ? 1U : wwords) * 8U);

  uint8_t *wptr = (uint8_t *)wbuf64;
  uint64_t got = kissat_solve_bytes(cbuf, (uint64_t)cnf_len, wptr, (uint64_t)work_len, fuel);
  if (got != 0ULL && got != 10ULL && got != 20ULL) {
    fprintf(stderr, "Kissat V2 returned unexpected code %llu\n", (unsigned long long)got);
    abort();
  }
  if (got == 10ULL) {
    const uint64_t *hdr = wbuf64;
    size_t pad = 0U;
    if (work_len >= 8U && hdr[0] == 0x4D36484452455831ULL) {
      if (work_len < 288U * 8U) abort();
      pad = 288U * 8U;
      hdr += 288;
    }
    if (work_len < pad + 72U) abort();
    uint64_t mv = hdr[0];
    uintptr_t vals_ptr = (uintptr_t)hdr[8];
    uintptr_t ws_lo = (uintptr_t)hdr + 72U;
    uintptr_t ws_hi = (uintptr_t)wptr + work_len;
    if (mv > 0ULL &&
        (vals_ptr < ws_lo || vals_ptr > ws_hi || mv > (uint64_t)(ws_hi - vals_ptr) / 2ULL)) {
      fprintf(stderr, "Kissat V2 invalid SAT model pointer\n");
      abort();
    }
    if (!kissat_verify_dimacs_model((const char *)cbuf, (uint64_t)cnf_len,
                                    (const int8_t *)vals_ptr, mv)) {
      fprintf(stderr, "Kissat V2 produced invalid SAT assignment!\n");
      abort();
    }
  }
  free(wbuf64);
  free(cbuf);
}

int LLVMFuzzerTestOneInput(const uint8_t *data, size_t size);
int LLVMFuzzerTestOneInput(const uint8_t *data, size_t size) {
  /* Mode A: raw byte-stream parser + solver fuzzing */
  size_t raw_work = (size > 0U && (data[0] & 1U)) ? 32768U : 4096U;
  uint64_t raw_fuel = (size > 1U) ? (uint64_t)(data[1] * 8U) : 64ULL;
  run_kissat_checked(data, size, raw_work, raw_fuel);

  /* Mode B: structured small-CNF generator driving deep CDCL / 1-UIP / inprocessing */
  if (size >= 4U) {
    char cnf[2048];
    unsigned nvars = 1U + (data[0] % 8U);
    unsigned ncls = 1U + (data[1] % 20U);
    uint64_t fuel = 50ULL + (uint64_t)data[2] * 20ULL;
    size_t pos = (size_t)snprintf(cnf, sizeof(cnf), "p cnf %u %u\n", nvars, ncls);
    size_t idx = 3U;
    for (unsigned c = 0U; c < ncls && pos + 32U < sizeof(cnf); ++c) {
      unsigned k = 1U + (data[idx % size] % 4U);
      ++idx;
      for (unsigned j = 0U; j < k && pos + 16U < sizeof(cnf); ++j) {
        uint8_t b = data[idx % size];
        ++idx;
        int var = 1 + (int)(b % nvars);
        int lit = ((b & 0x80U) != 0U) ? -var : var;
        pos += (size_t)snprintf(cnf + pos, sizeof(cnf) - pos, "%d ", lit);
      }
      pos += (size_t)snprintf(cnf + pos, sizeof(cnf) - pos, "0\n");
    }
    run_kissat_checked((const uint8_t *)cnf, pos, 65536U, fuel);
  }
  return 0;
}
