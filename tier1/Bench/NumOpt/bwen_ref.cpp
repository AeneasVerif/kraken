/*
 * bwen_ref.cpp - Thin C++17 reference CLI driver around bwen_checker.h and
 * bwen_solver.h for bit-exact differential testing and timing against
 * LeanQbe W^X JIT and InterpVM.
 *
 * Compile (default -O3, matches SSE2 scalar RN-even):
 *   g++ -O3 -std=c++17 -Wall -Wextra -Werror \
 *       -I<repo>/LeanQbe/T/Examples/NumOpt/Cpp \
 *       -I<repo>/LeanQbe/T/Frontend/C0 \
 *       bwen_ref.cpp -o bwen_ref
 *
 * Compile (strict no-FMA-contraction parity with LeanQbe scalar f64):
 *   g++ -O3 -ffp-contract=off -std=c++17 -Wall -Wextra -Werror \
 *       -I<repo>/LeanQbe/T/Examples/NumOpt/Cpp \
 *       -I<repo>/LeanQbe/T/Frontend/C0 \
 *       bwen_ref.cpp -o bwen_ref_nofma
 *
 * Usage:
 *   bwen_ref check|solve <prob.bin> <in2.bin> <reps> [out.bin]
 *
 * Stdout (7 space-separated fields):
 *   <rc> <best_ms> <D_lo_bits_hex> <P_hi_bits_hex> <gap_hi_bits_hex>
 *     <iters_or_err> <screened>
 */

#include <algorithm>
#include <chrono>
#include <cinttypes>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <string>
#include <vector>

#include "bwen_solver.h"

namespace {

struct AlignedBuf {
  std::vector<u64> words;
  u64 len = 0ULL;

  u8 *data() { return reinterpret_cast<u8 *>(words.data()); }
  const u8 *data() const { return reinterpret_cast<const u8 *>(words.data()); }

  void alloc_zeros(u64 nbytes) {
    len = nbytes;
    u64 nwords = (nbytes + 7ULL) / 8ULL;
    if (nwords == 0ULL) { nwords = 1ULL; }
    words.assign(static_cast<size_t>(nwords), 0ULL);
  }

  void clear_zeros() {
    std::fill(words.begin(), words.end(), 0ULL);
  }
};

bool read_file_aligned(const char *path, AlignedBuf &out) {
  std::ifstream ifs(path, std::ios::binary | std::ios::ate);
  if (!ifs) { return false; }
  std::streamoff sz = ifs.tellg();
  if (sz < 0) { return false; }
  out.alloc_zeros(static_cast<u64>(sz));
  if (sz > 0) {
    ifs.seekg(0, std::ios::beg);
    ifs.read(reinterpret_cast<char *>(out.data()), sz);
    if (!ifs) { return false; }
  }
  return true;
}

bool write_file_bytes(const char *path, const u8 *ptr, u64 len) {
  std::ofstream ofs(path, std::ios::binary | std::ios::trunc);
  if (!ofs) { return false; }
  if (len > 0ULL) {
    ofs.write(reinterpret_cast<const char *>(ptr), static_cast<std::streamsize>(len));
    if (!ofs) { return false; }
  }
  return true;
}

u64 compute_work_len(bool is_solve, const AlignedBuf &prob, const AlignedBuf &in2) {
  if (prob.len < BWEN_WIRE_HDR_BYTES) {
    return is_solve ? BWEN_OUT_HDR_BYTES : 240ULL;
  }
  u64 n = bwen_rd_u64(prob.data(), 16ULL);
  u64 p = bwen_rd_u64(prob.data(), 24ULL);
  u64 ng = bwen_rd_u64(prob.data(), 32ULL);
  if (!is_solve) {
    if (n == 0ULL || n > BWEN_MAX_DIM) { return 240ULL; }
    return bwen_check_work_bytes(n);
  }
  u32 m = BWEN_AA_MAX_M;
  if (in2.len >= 24ULL) {
    u32 m_req = static_cast<u32>(bwen_rd_u64(in2.data(), 16ULL) & 0xFFULL);
    m = (m_req > BWEN_AA_MAX_M) ? BWEN_AA_MAX_M : m_req;
  }
  u64 wlen = bwen_solver_work_bytes(n, p, ng, m);
  return (wlen >= BWEN_OUT_HDR_BYTES) ? wlen : BWEN_OUT_HDR_BYTES;
}

}  // namespace

int main(int argc, char **argv) {
  if (argc < 5 || argc > 6) {
    std::fprintf(stderr, "Usage: %s check|solve <prob.bin> <in2.bin> <reps> [out.bin]\n",
                 argv[0]);
    return 2;
  }

  std::string mode(argv[1]);
  bool is_solve = false;
  if (mode == "solve") {
    is_solve = true;
  } else if (mode != "check") {
    std::fprintf(stderr, "Unknown mode '%s' (expected 'check' or 'solve')\n", argv[1]);
    return 2;
  }

  char *endp = nullptr;
  long long reps_ll = std::strtoll(argv[4], &endp, 10);
  if (endp == argv[4] || *endp != '\0' || reps_ll <= 0) {
    std::fprintf(stderr, "Invalid reps '%s' (expected positive integer)\n", argv[4]);
    return 2;
  }
  int reps = static_cast<int>(reps_ll);

  AlignedBuf prob, in2, work;
  if (!read_file_aligned(argv[2], prob)) {
    std::fprintf(stderr, "Failed to read prob file '%s'\n", argv[2]);
    return 1;
  }
  if (!read_file_aligned(argv[3], in2)) {
    std::fprintf(stderr, "Failed to read input2 file '%s'\n", argv[3]);
    return 1;
  }

  u64 wlen = compute_work_len(is_solve, prob, in2);
  work.alloc_zeros(wlen);

  volatile u64 sink = 0ULL;
  u64 rc = 0ULL;
  double best_ms = 1e30;

  for (int r = 0; r < reps; ++r) {
    work.clear_zeros();
    auto t0 = std::chrono::steady_clock::now();
    if (is_solve) {
      rc = bwen_solve_and_check_bytes(prob.data(), prob.len,
                                      in2.data(), in2.len,
                                      work.data(), work.len);
    } else {
      rc = bwen_check_bytes(prob.data(), prob.len,
                            in2.data(), in2.len,
                            work.data(), work.len);
    }
    auto t1 = std::chrono::steady_clock::now();
    sink ^= rc ^ bwen_rd_u64(work.data(), 24ULL);
    double ms = std::chrono::duration<double, std::milli>(t1 - t0).count();
    if (ms < best_ms) { best_ms = ms; }
  }
  (void)sink;

  u64 d_lo_bits = bwen_rd_u64(work.data(), 8ULL);
  u64 p_hi_bits = bwen_rd_u64(work.data(), 16ULL);
  u64 gap_hi_bits = bwen_rd_u64(work.data(), 24ULL);
  u64 iters_or_err = bwen_rd_u64(work.data(), 32ULL);
  u64 screened = bwen_rd_u64(work.data(), 40ULL);

  if (argc == 6) {
    u64 out_len = BWEN_OUT_HDR_BYTES;
    if (is_solve) {
      u64 n = bwen_rd_u64(work.data(), 48ULL);
      u64 p = bwen_rd_u64(work.data(), 56ULL);
      u64 want = BWEN_OUT_HDR_BYTES + (p + n) * 8ULL;
      if (want <= work.len) { out_len = want; }
    }
    if (!write_file_bytes(argv[5], work.data(), out_len)) {
      std::fprintf(stderr, "Failed to write output file '%s'\n", argv[5]);
      return 1;
    }
  }

  std::printf("%" PRIu64 " %.6f %016" PRIx64 " %016" PRIx64 " %016" PRIx64 " %" PRIu64 " %" PRIu64
              "\n",
              rc, best_ms, d_lo_bits, p_hi_bits, gap_hi_bits, iters_or_err, screened);
  return 0;
}
