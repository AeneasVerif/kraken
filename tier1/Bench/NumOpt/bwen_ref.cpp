/*
 * bwen_ref.cpp - Thin C++17 reference CLI driver around bwen_checker.h,
 * bwen_solver.h (Stage-1 Celer v2), and bwen_verified_solver.h (Stage-2
 * safeguarded monotone verified solver) for bit-exact differential testing
 * and timing against LeanQbe W^X JIT and InterpVM.
 *
 * Compile (default -O3, matches SSE2 scalar RN-even):
 *   g++ -O3 -std=c++17 -Wall -Wextra -Werror \
 *       -I<repo>/LeanQbe/T/Examples/NumOpt/Interval \
 *       -I<repo>/LeanQbe/T/Examples/NumOpt/Src/c0 \
 *       -I<repo>/LeanQbe/T/Examples/NumOpt/Src/Stage1Untrusted/c0 \
 *       -I<repo>/LeanQbe/T/Frontend/C0 \
 *       bwen_ref.cpp -o /path/to/scratch/bwen_ref_v3
 *
 * Compile (strict no-FMA-contraction parity with LeanQbe scalar f64):
 *   g++ -O3 -ffp-contract=off -std=c++17 -Wall -Wextra -Werror \
 *       -I<repo>/LeanQbe/T/Examples/NumOpt/Interval \
 *       -I<repo>/LeanQbe/T/Examples/NumOpt/Src/c0 \
 *       -I<repo>/LeanQbe/T/Examples/NumOpt/Src/Stage1Untrusted/c0 \
 *       -I<repo>/LeanQbe/T/Frontend/C0 \
 *       bwen_ref.cpp -o /path/to/scratch/bwen_ref_nofma
 *
 * Usage:
 *   bwen_ref check|solve|vsolv|twostage <prob.bin> <in2.bin> <reps> [out.bin]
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
#include "bwen_verified_solver.h"
#include "bwen_csc.h"
#include "bwen_dual_shard.h"

namespace {

enum class RunMode {
  kCheck,
  kSolve,
  kVsolv,
  kTwoStage,
  kCsc,
  kDualShard,
  kTwoStageDs,
};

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

u64 compute_work_len(RunMode mode, const AlignedBuf &prob, const AlignedBuf &in2) {
  if (prob.len < BWEN_WIRE_HDR_BYTES) {
    return (mode == RunMode::kCheck) ? 240ULL : BWEN_OUT_HDR_BYTES;
  }
  u64 n = bwen_rd_u64(prob.data(), 16ULL);
  u64 p = bwen_rd_u64(prob.data(), 24ULL);
  u64 ng = bwen_rd_u64(prob.data(), 32ULL);
  if (mode == RunMode::kCheck) {
    if (n == 0ULL || n > BWEN_MAX_DIM) { return 240ULL; }
    return bwen_check_work_bytes(n);
  }
  if (mode == RunMode::kVsolv) {
    u64 wlen = bwen_vsolv_work_bytes(n, p, ng);
    return (wlen >= BWEN_OUT_HDR_BYTES) ? wlen : BWEN_OUT_HDR_BYTES;
  }
  if (mode == RunMode::kCsc) {
    u64 wlen = bwen2_solver_work_bytes(n, p, ng);
    return (wlen >= BWEN_OUT_HDR_BYTES) ? wlen : BWEN_OUT_HDR_BYTES;
  }
  if (mode == RunMode::kDualShard) {
    if (n == 0ULL || n > BWEN_MAX_DIM || p == 0ULL || p > BWEN_MAX_DIM) { return 400ULL; }
    u64 flags = (in2.len >= 16ULL) ? bwen_rd_u64(in2.data(), 8ULL) : 1ULL;
    return bwen_dual_shard_single_work_bytes(n, p, flags);
  }
  u32 m = BWEN_AA_MAX_M;
  if (in2.len >= 24ULL) {
    u32 m_req = static_cast<u32>(bwen_rd_u64(in2.data(), 16ULL) & 0xFFULL);
    m = (m_req > BWEN_AA_MAX_M) ? BWEN_AA_MAX_M : m_req;
  }
  u64 wlen = bwen_solver_work_bytes(n, p, ng, m);
  return (wlen >= BWEN_OUT_HDR_BYTES) ? wlen : BWEN_OUT_HDR_BYTES;
}

void build_warm_aux_from_stage1(const AlignedBuf &in2, const AlignedBuf &s1_work,
                                u64 n, u64 p, AlignedBuf &s2_aux) {
  u64 aux_len = 24ULL + (p + n) * 8ULL;
  s2_aux.alloc_zeros(aux_len);
  f64 tol = (in2.len >= 8ULL) ? bwen_rd_f64(in2.data(), 0ULL) : 1e-10;
  u64 max_iters = (in2.len >= 16ULL) ? bwen_rd_u64(in2.data(), 8ULL) : 5000ULL;
  u64 flags = (in2.len >= 24ULL)
                  ? (bwen_rd_u64(in2.data(), 16ULL) & ~(0xFFULL | BWEN_FLAG_PROPOSAL_ONLY))
                  : 0ULL;
  bwen_wr_f64(s2_aux.data(), 0ULL, tol);
  bwen_wr_u64(s2_aux.data(), 8ULL, max_iters);
  bwen_wr_u64(s2_aux.data(), 16ULL, flags);
  u64 payload = (p + n) * 8ULL;
  if (s1_work.len >= BWEN_OUT_HDR_BYTES + payload) {
    std::memcpy(s2_aux.data() + 24ULL, s1_work.data() + BWEN_OUT_HDR_BYTES,
                static_cast<size_t>(payload));
  }
}

}  // namespace

int main(int argc, char **argv) {
  if (argc < 5 || argc > 6) {
    std::fprintf(stderr,
                 "Usage: %s check|solve|vsolv|twostage <prob.bin> <in2.bin> <reps> [out.bin]\n",
                 argv[0]);
    return 2;
  }

  std::string mode_str(argv[1]);
  RunMode mode = RunMode::kCheck;
  if (mode_str == "check") {
    mode = RunMode::kCheck;
  } else if (mode_str == "solve") {
    mode = RunMode::kSolve;
  } else if (mode_str == "vsolv") {
    mode = RunMode::kVsolv;
  } else if (mode_str == "twostage") {
    mode = RunMode::kTwoStage;
  } else if (mode_str == "csc") {
    mode = RunMode::kCsc;
  } else if (mode_str == "dualshard") {
    mode = RunMode::kDualShard;
  } else if (mode_str == "twostage-ds") {
    mode = RunMode::kTwoStageDs;
  } else {
    std::fprintf(stderr,
                 "Unknown mode '%s' (expected 'check', 'solve', 'vsolv', "
                 "'twostage', 'csc', 'dualshard', or 'twostage-ds')\n",
                 argv[1]);
    return 2;
  }

  char *endp = nullptr;
  long long reps_ll = std::strtoll(argv[4], &endp, 10);
  if (endp == argv[4] || *endp != '\0' || reps_ll <= 0) {
    std::fprintf(stderr, "Invalid reps '%s' (expected positive integer)\n", argv[4]);
    return 2;
  }
  int reps = static_cast<int>(reps_ll);

  AlignedBuf prob, in2, work, work2, aux2;
  if (!read_file_aligned(argv[2], prob)) {
    std::fprintf(stderr, "Failed to read prob file '%s'\n", argv[2]);
    return 1;
  }
  if (!read_file_aligned(argv[3], in2)) {
    std::fprintf(stderr, "Failed to read input2 file '%s'\n", argv[3]);
    return 1;
  }

  u64 wlen = compute_work_len(mode, prob, in2);
  work.alloc_zeros(wlen);
  u64 prob_n = (prob.len >= BWEN_WIRE_HDR_BYTES) ? bwen_rd_u64(prob.data(), 16ULL) : 0ULL;
  u64 prob_p = (prob.len >= BWEN_WIRE_HDR_BYTES) ? bwen_rd_u64(prob.data(), 24ULL) : 0ULL;
  if (mode == RunMode::kTwoStage) {
    u64 wlen2 = compute_work_len(RunMode::kVsolv, prob, in2);
    work2.alloc_zeros(wlen2);
  } else if (mode == RunMode::kTwoStageDs) {
    u64 wlen2 = bwen_dual_shard_single_work_bytes(prob_n, prob_p, 1ULL);
    work2.alloc_zeros((wlen2 >= 400ULL) ? wlen2 : 400ULL);
  }

  volatile u64 sink = 0ULL;
  u64 rc = 0ULL;
  double best_ms = 1e30;

  for (int r = 0; r < reps; ++r) {
    work.clear_zeros();
    if (mode == RunMode::kTwoStage || mode == RunMode::kTwoStageDs) { work2.clear_zeros(); }
    auto t0 = std::chrono::steady_clock::now();
    if (mode == RunMode::kCheck) {
      rc = bwen_check_bytes(prob.data(), prob.len,
                            in2.data(), in2.len,
                            work.data(), work.len);
    } else if (mode == RunMode::kSolve) {
      rc = bwen_solve_and_check_bytes(prob.data(), prob.len,
                                      in2.data(), in2.len,
                                      work.data(), work.len);
    } else if (mode == RunMode::kVsolv) {
      rc = bwen_vsolv_solve_and_check_bytes(prob.data(), prob.len,
                                            in2.data(), in2.len,
                                            work.data(), work.len);
    } else if (mode == RunMode::kCsc) {
      rc = bwen2_solve_and_check_bytes(prob.data(), prob.len,
                                       in2.data(), in2.len,
                                       work.data(), work.len);
    } else if (mode == RunMode::kDualShard) {
      rc = bwen_dual_shard_check_single_bytes(prob.data(), prob.len,
                                              in2.data(), in2.len,
                                              work.data(), work.len);
    } else if (mode == RunMode::kTwoStageDs) {
      u64 rc1 = bwen_solve_and_check_bytes(prob.data(), prob.len,
                                           in2.data(), in2.len,
                                           work.data(), work.len);
      (void)rc1;
      u64 cert_len = 16ULL + (prob_p + prob_n) * 8ULL;
      aux2.alloc_zeros(cert_len);
      f64 tol = (in2.len >= 8ULL) ? bwen_rd_f64(in2.data(), 0ULL) : 1e-10;
      bwen_wr_f64(aux2.data(), 0ULL, tol);
      bwen_wr_u64(aux2.data(), 8ULL, 1ULL);
      u64 payload = (prob_p + prob_n) * 8ULL;
      if (work.len >= BWEN_OUT_HDR_BYTES + payload) {
        std::memcpy(aux2.data() + 16ULL, work.data() + BWEN_OUT_HDR_BYTES,
                    static_cast<size_t>(payload));
      }
      rc = bwen_dual_shard_check_single_bytes(prob.data(), prob.len,
                                              aux2.data(), aux2.len,
                                              work2.data(), work2.len);
    } else {
      u64 rc1 = bwen_solve_and_check_bytes(prob.data(), prob.len,
                                           in2.data(), in2.len,
                                           work.data(), work.len);
      (void)rc1;
      build_warm_aux_from_stage1(in2, work, prob_n, prob_p, aux2);
      rc = bwen_vsolv_solve_and_check_bytes(prob.data(), prob.len,
                                            aux2.data(), aux2.len,
                                            work2.data(), work2.len);
    }
    auto t1 = std::chrono::steady_clock::now();
    const AlignedBuf &out_buf =
        (mode == RunMode::kTwoStage || mode == RunMode::kTwoStageDs) ? work2 : work;
    sink ^= rc ^ bwen_rd_u64(out_buf.data(), 24ULL);
    double ms = std::chrono::duration<double, std::milli>(t1 - t0).count();
    if (ms < best_ms) { best_ms = ms; }
  }
  (void)sink;

  const AlignedBuf &final_buf =
      (mode == RunMode::kTwoStage || mode == RunMode::kTwoStageDs) ? work2 : work;
  u64 d_lo_bits = bwen_rd_u64(final_buf.data(), 8ULL);
  u64 p_hi_bits = bwen_rd_u64(final_buf.data(), 16ULL);
  u64 gap_hi_bits = bwen_rd_u64(final_buf.data(), 24ULL);
  u64 iters_or_err = bwen_rd_u64(final_buf.data(), 32ULL);
  u64 screened = bwen_rd_u64(final_buf.data(), 40ULL);

  if (argc == 6) {
    u64 out_len = BWEN_OUT_HDR_BYTES;
    if (mode != RunMode::kCheck) {
      u64 n = bwen_rd_u64(final_buf.data(), 48ULL);
      u64 p = bwen_rd_u64(final_buf.data(), 56ULL);
      u64 want = BWEN_OUT_HDR_BYTES + (p + n) * 8ULL;
      if (want <= final_buf.len) { out_len = want; }
    }
    if (!write_file_bytes(argv[5], final_buf.data(), out_len)) {
      std::fprintf(stderr, "Failed to write output file '%s'\n", argv[5]);
      return 1;
    }
  }

  std::printf("%" PRIu64 " %.6f %016" PRIx64 " %016" PRIx64 " %016" PRIx64 " %" PRIu64 " %" PRIu64
              "\n",
              rc, best_ms, d_lo_bits, p_hi_bits, gap_hi_bits, iters_or_err, screened);
  return 0;
}
