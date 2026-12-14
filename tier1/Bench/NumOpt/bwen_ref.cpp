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
 *       bwen_ref.cpp -o /path/to/scratch/bwen_ref_v3 -lm -lpthread
 *
 * Usage:
 *   bwen_ref [--scale-tol] [--shards auto|N] [--no-numa-pin] \
 *       check|solve|vsolv|twostage|csc|dualshard|wireshard|twostage-ds|twostage-ws \
 *       <prob.bin> <in2.bin> <reps> [out.bin]
 *
 * Stdout (7 space-separated fields):
 *   <rc> <best_ms> <D_lo_bits_hex> <P_hi_bits_hex> <gap_hi_bits_hex>
 *     <iters_or_err> <screened>
 */

#include <algorithm>
#include <atomic>
#include <chrono>
#include <cinttypes>
#include <condition_variable>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <functional>
#include <mutex>
#include <set>
#include <sstream>
#include <string>
#include <thread>
#include <utility>
#include <vector>

#ifdef __linux__
#include <pthread.h>
#include <sched.h>
#include <sys/syscall.h>
#include <unistd.h>
#endif
#if defined(__x86_64__) || defined(_M_X64)
#include <immintrin.h>
#endif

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
  kWireShard,
  kTwoStageDs,
  kTwoStageWs,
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

/* Parse Linux cpulist (e.g., "0-31,64-95") into ordered CPU IDs. */
std::vector<int> parse_cpulist(const std::string &raw) {
  std::vector<int> cpus;
  std::stringstream ss(raw);
  std::string tok;
  while (std::getline(ss, tok, ',')) {
    auto dash = tok.find('-');
    if (dash == std::string::npos) {
      if (!tok.empty()) { cpus.push_back(std::atoi(tok.c_str())); }
    } else {
      int lo = std::atoi(tok.substr(0, dash).c_str());
      int hi = std::atoi(tok.substr(dash + 1).c_str());
      for (int c = lo; c <= hi; ++c) { cpus.push_back(c); }
    }
  }
  return cpus;
}

/* Query NUMA node hosting addr via SYS_get_mempolicy(MPOL_F_NODE|MPOL_F_ADDR); fallback 0. */
int detect_buf_numa_node(const void *addr) {
#if defined(__linux__) && defined(SYS_get_mempolicy)
  if (addr != nullptr) {
    int node = -1;
    /* MPOL_F_NODE = 1, MPOL_F_ADDR = 2 (no -lnuma dependency required). */
    long rc = syscall(SYS_get_mempolicy, &node, nullptr, 0UL, const_cast<void *>(addr), 3UL);
    if (rc == 0 && node >= 0) { return node; }
  }
#else
  (void)addr;
#endif
  return 0;
}

/* Detect physical CPUs on NUMA node `node_id` (falling back to node0 / hardware_concurrency). */
std::vector<int> detect_node_phys_cpus(int node_id) {
  std::vector<int> node_cpus;
  {
    std::string path =
        "/sys/devices/system/node/node" + std::to_string(std::max(0, node_id)) + "/cpulist";
    std::ifstream ifs(path);
    std::string line;
    if (ifs && std::getline(ifs, line)) { node_cpus = parse_cpulist(line); }
  }
  if (node_cpus.empty() && node_id != 0) {
    std::ifstream ifs("/sys/devices/system/node/node0/cpulist");
    std::string line;
    if (ifs && std::getline(ifs, line)) { node_cpus = parse_cpulist(line); }
  }
  std::set<int> node_set(node_cpus.begin(), node_cpus.end());
  std::vector<int> phys;
  {
    std::ifstream ifs("/proc/cpuinfo");
    std::string line;
    int cur_cpu = -1, cur_pkg = -1, cur_core = -1;
    std::set<std::pair<int, int>> seen_cores;
    auto flush_rec = [&]() {
      if (cur_cpu >= 0) {
        bool on_node = !node_set.empty() ? (node_set.count(cur_cpu) > 0) : (cur_pkg <= 0);
        if (on_node) {
          std::pair<int, int> key = (cur_core >= 0) ? std::make_pair(cur_pkg, cur_core)
                                                    : std::make_pair(0, cur_cpu);
          if (seen_cores.insert(key).second) { phys.push_back(cur_cpu); }
        }
      }
      cur_cpu = -1;
      cur_pkg = -1;
      cur_core = -1;
    };
    while (ifs && std::getline(ifs, line)) {
      if (line.empty()) {
        flush_rec();
        continue;
      }
      auto colon = line.find(':');
      if (colon == std::string::npos) { continue; }
      std::string key = line.substr(0, colon);
      while (!key.empty() && (key.back() == ' ' || key.back() == '\t')) { key.pop_back(); }
      int val = std::atoi(line.substr(colon + 1).c_str());
      if (key == "processor") { cur_cpu = val; }
      else if (key == "physical id") { cur_pkg = val; }
      else if (key == "core id") { cur_core = val; }
    }
    flush_rec();
  }
  if (!phys.empty()) { return phys; }
  if (!node_cpus.empty()) { return node_cpus; }
  unsigned hw = std::thread::hardware_concurrency();
  int nc = (hw > 0u) ? static_cast<int>(hw) : 1;
  std::vector<int> fallback;
  for (int c = 0; c < nc; ++c) { fallback.push_back(c); }
  return fallback;
}

bool pin_current_thread_cpus(const std::vector<int> &cpus, int single_idx) {
#ifdef __linux__
  if (cpus.empty()) { return false; }
  cpu_set_t mask;
  CPU_ZERO(&mask);
  if (single_idx >= 0) {
    int c = cpus[static_cast<size_t>(single_idx) % cpus.size()];
    if (c >= 0 && c < CPU_SETSIZE) { CPU_SET(c, &mask); }
  } else {
    for (int c : cpus) {
      if (c >= 0 && c < CPU_SETSIZE) { CPU_SET(c, &mask); }
    }
  }
  return pthread_setaffinity_np(pthread_self(), sizeof(cpu_set_t), &mask) == 0;
#else
  (void)cpus;
  (void)single_idx;
  return false;
#endif
}

/* C-NUMA WireShard thread policy T(n*p) pinned to Socket-0 (overflow-safe) */
int wireshard_policy_threads(u64 n, u64 p, u64 ng, int sock0_cores, bool has_pool) {
  u64 units = (ng == 0ULL) ? p : ng;
  if (n == 0ULL || p == 0ULL || units == 0ULL) { return 1; }
  u64 np = (p > (UINT64_MAX / n)) ? UINT64_MAX : (n * p);
  u64 s0 = static_cast<u64>(std::max(1, sock0_cores));
  u64 T = 1ULL;
  if (np < 500000ULL) {
    T = 1ULL;
  } else if (np < 50000000ULL) {
    u64 tier = (has_pool && np >= 10000000ULL) ? 16ULL : 8ULL;
    T = (tier < s0) ? tier : s0;
  } else {
    T = (64ULL < s0) ? 64ULL : s0;
  }
  if (T > units) { T = units; }
  if (T < 1ULL) { T = 1ULL; }
  return static_cast<int>(T);
}

/* Persistent Socket-0 pinned spin-condvar thread pool for low-latency WireShard */
class Socket0Pool {
 public:
  Socket0Pool(int nthreads, std::vector<int> sock0_cpus, bool pin_numa)
      : n_(std::max(1, nthreads)), cpus_(std::move(sock0_cpus)), pin_(pin_numa) {
    if (pin_ && !cpus_.empty()) { (void)pin_current_thread_cpus(cpus_, 0); }
    if (n_ <= 1) { return; }
    workers_.reserve(static_cast<size_t>(n_ - 1));
    for (int t = 1; t < n_; ++t) {
      workers_.emplace_back([this, t]() { worker_loop(t); });
    }
  }

  ~Socket0Pool() {
    if (n_ <= 1) { return; }
    {
      std::lock_guard<std::mutex> lk(mu_);
      stop_ = true;
      ++gen_;
    }
    cv_.notify_all();
    for (auto &w : workers_) { w.join(); }
  }

  void run(int active_t, const std::function<void(int)> &fn) {
    std::lock_guard<std::mutex> run_lk(run_mu_);
    int T = std::max(1, std::min(active_t, n_));
    if (T <= 1) {
      fn(0);
      return;
    }
    {
      std::lock_guard<std::mutex> lk(mu_);
      fn_ = &fn;
      active_ = T;
      done_count_.store(0, std::memory_order_relaxed);
      ++gen_;
    }
    cv_.notify_all();
    fn(0);
    while (done_count_.load(std::memory_order_acquire) < T - 1) {
#if defined(__x86_64__) || defined(_M_X64)
      _mm_pause();
#else
      std::this_thread::yield();
#endif
    }
  }

 private:
  void worker_loop(int tid) {
    if (pin_ && !cpus_.empty()) { (void)pin_current_thread_cpus(cpus_, tid); }
    u64 my_gen = 0ULL;
    for (;;) {
      const std::function<void(int)> *f = nullptr;
      int T = 0;
      {
        std::unique_lock<std::mutex> lk(mu_);
        cv_.wait(lk, [&]() { return gen_ != my_gen; });
        if (stop_) { return; }
        my_gen = gen_;
        f = fn_;
        T = active_;
      }
      if (tid < T && f != nullptr) {
        (*f)(tid);
        done_count_.fetch_add(1, std::memory_order_release);
      }
    }
  }

  int n_ = 1;
  std::vector<int> cpus_;
  bool pin_ = true;
  std::vector<std::thread> workers_;
  std::mutex run_mu_;
  std::mutex mu_;
  std::condition_variable cv_;
  u64 gen_ = 0ULL;
  int active_ = 1;
  bool stop_ = false;
  const std::function<void(int)> *fn_ = nullptr;
  std::atomic<int> done_count_{0};
};

/* Run verified sharded WireShard certification (T==1 single-call or T>1 Socket-0 pool) */
u64 run_wireshard_cert(const AlignedBuf &prob, u64 n, u64 p, u64 ng, f64 tol,
                       const u8 *bt_bytes, int eff_T, Socket0Pool *pool,
                       AlignedBuf &out_work) {
  if (eff_T <= 1 || pool == nullptr) {
    u64 clen = 16ULL + (p + n) * 8ULL;
    AlignedBuf cbuf;
    cbuf.alloc_zeros(clen);
    bwen_wr_f64(cbuf.data(), 0ULL, tol);
    bwen_wr_u64(cbuf.data(), 8ULL, 1ULL);
    std::memcpy(cbuf.data() + 16ULL, bt_bytes, static_cast<size_t>((p + n) * 8ULL));
    u64 wlen = bwen_dual_shard_single_work_bytes(n, p, 1ULL);
    if (out_work.len < wlen) { out_work.alloc_zeros(wlen); }
    else { out_work.clear_zeros(); }
    return bwen_dual_shard_check_single_bytes(prob.data(), prob.len, cbuf.data(), cbuf.len,
                                              out_work.data(), out_work.len);
  }
  u64 mode_flag = (ng == 0ULL) ? BWEN_DS_FLAG_COL_MODE : 0ULL;
  u64 total_units = (mode_flag == BWEN_DS_FLAG_COL_MODE) ? p : ng;
  int T = std::max(1, std::min<int>(eff_T, static_cast<int>(total_units)));
  u64 req_len = BWEN_DS_REQ_HDR_BYTES + (p + n) * 8ULL;
  u64 w_sz = bwen_ds_fixed_work_bytes() + 64ULL;
  std::vector<AlignedBuf> reqs(static_cast<size_t>(T));
  std::vector<AlignedBuf> works(static_cast<size_t>(T));
  std::vector<u64> w_rcs(static_cast<size_t>(T), 0ULL);
  for (int t = 0; t < T; ++t) {
    u64 s0 = (static_cast<u64>(t) * total_units) / static_cast<u64>(T);
    u64 s1 = (static_cast<u64>(t + 1) * total_units) / static_cast<u64>(T);
    auto &rq = reqs[static_cast<size_t>(t)];
    rq.alloc_zeros(req_len);
    bwen_wr_u64(rq.data(), 0ULL, s0);
    bwen_wr_u64(rq.data(), 8ULL, s1);
    bwen_wr_u64(rq.data(), 16ULL, mode_flag);
    bwen_wr_f64(rq.data(), 24ULL, 0.0);
    std::memcpy(rq.data() + BWEN_DS_REQ_HDR_BYTES, bt_bytes, static_cast<size_t>((p + n) * 8ULL));
    works[static_cast<size_t>(t)].alloc_zeros(w_sz);
  }
  pool->run(T, [&](int tid) {
    auto &rq = reqs[static_cast<size_t>(tid)];
    auto &wk = works[static_cast<size_t>(tid)];
    w_rcs[static_cast<size_t>(tid)] = bwen_dual_shard_worker_bytes(
        prob.data(), prob.len, rq.data(), rq.len, wk.data(), wk.len);
  });
  for (int t = 0; t < T; ++t) {
    if (w_rcs[static_cast<size_t>(t)] != 1ULL) {
      std::memcpy(out_work.data(), works[static_cast<size_t>(t)].data(), BWEN_OUT_HDR_BYTES);
      bwen_wr_u64(out_work.data(), 0ULL, 0ULL);
      return 0ULL;
    }
  }
  u64 red_len = BWEN_DS_RED_HDR_BYTES +
                static_cast<u64>(T) * BWEN_DS_SHARD_HDR_BYTES + (p + n) * 8ULL;
  AlignedBuf red_buf;
  red_buf.alloc_zeros(red_len);
  bwen_wr_f64(red_buf.data(), 0ULL, tol);
  bwen_wr_u64(red_buf.data(), 8ULL, static_cast<u64>(T));
  bwen_wr_u64(red_buf.data(), 16ULL, mode_flag);
  for (int t = 0; t < T; ++t) {
    std::memcpy(red_buf.data() + BWEN_DS_RED_HDR_BYTES +
                    static_cast<u64>(t) * BWEN_DS_SHARD_HDR_BYTES,
                works[static_cast<size_t>(t)].data(), BWEN_DS_SHARD_HDR_BYTES);
  }
  u64 vec_off = BWEN_DS_RED_HDR_BYTES + static_cast<u64>(T) * BWEN_DS_SHARD_HDR_BYTES;
  std::memcpy(red_buf.data() + vec_off, bt_bytes, static_cast<size_t>((p + n) * 8ULL));
  u64 rw_len = bwen_ds_fixed_work_bytes() + 2ULL * n * 8ULL + 64ULL;
  if (out_work.len < rw_len) { out_work.alloc_zeros(rw_len); }
  else { out_work.clear_zeros(); }
  return bwen_dual_shard_reduce_bytes(prob.data(), prob.len, red_buf.data(), red_buf.len,
                                      out_work.data(), out_work.len);
}

f64 effective_prob_tol(const AlignedBuf &prob, f64 raw_tol, bool scale_tol) {
  if (!scale_tol || prob.len < BWEN_WIRE_HDR_BYTES) { return raw_tol; }
  u64 magic = bwen_rd_u64(prob.data(), 0ULL);
  if (magic == BWEN_WIRE_MAGIC) {
    BwenProb pr;
    if (bwen_parse_prob_bytes(prob.data(), prob.len, &pr)) {
      return bwen_scale_norm_tol(pr.y, pr.n, raw_tol);
    }
  } else if (magic == BWEN2_WIRE_MAGIC) {
    Bwen2Prob pr2;
    if (bwen2_parse_prob_bytes(prob.data(), prob.len, &pr2)) {
      return bwen_scale_norm_tol(pr2.y, pr2.n, raw_tol);
    }
  }
  return raw_tol;
}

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
  if (mode == RunMode::kDualShard || mode == RunMode::kWireShard) {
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
                                u64 n, u64 p, f64 eff_tol, AlignedBuf &s2_aux) {
  u64 aux_len = 24ULL + (p + n) * 8ULL;
  s2_aux.alloc_zeros(aux_len);
  u64 max_iters = (in2.len >= 16ULL) ? bwen_rd_u64(in2.data(), 8ULL) : 5000ULL;
  u64 flags = (in2.len >= 24ULL)
                  ? (bwen_rd_u64(in2.data(), 16ULL) &
                     ~(0xFFULL | BWEN_FLAG_PROPOSAL_ONLY | BWEN_FLAG_SCALE_TOL))
                  : 0ULL;
  bwen_wr_f64(s2_aux.data(), 0ULL, eff_tol);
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
  bool cli_scale_tol = false;
  bool pin_numa = true;
  int shards_override = 0; /* 0 = auto C-NUMA policy */
  std::vector<const char *> pos;
  for (int i = 1; i < argc; ++i) {
    if (std::strcmp(argv[i], "--scale-tol") == 0) {
      cli_scale_tol = true;
    } else if (std::strcmp(argv[i], "--no-numa-pin") == 0) {
      pin_numa = false;
    } else if (std::strcmp(argv[i], "--shards") == 0 && i + 1 < argc) {
      ++i;
      if (std::strcmp(argv[i], "auto") == 0) {
        shards_override = 0;
      } else {
        shards_override = std::max(1, std::atoi(argv[i]));
      }
    } else {
      pos.push_back(argv[i]);
    }
  }
  if (pos.size() < 4 || pos.size() > 5) {
    std::fprintf(
        stderr,
        "Usage: %s [--scale-tol] [--shards auto|N] [--no-numa-pin] "
        "check|solve|vsolv|twostage|csc|dualshard|wireshard|twostage-ds|twostage-ws "
        "<prob.bin> <in2.bin> <reps> [out.bin]\n",
        argv[0]);
    return 2;
  }

  std::string mode_str(pos[0]);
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
  } else if (mode_str == "wireshard") {
    mode = RunMode::kWireShard;
  } else if (mode_str == "twostage-ds") {
    mode = RunMode::kTwoStageDs;
  } else if (mode_str == "twostage-ws") {
    mode = RunMode::kTwoStageWs;
  } else {
    std::fprintf(stderr, "Unknown mode '%s'\n", pos[0]);
    return 2;
  }

  char *endp = nullptr;
  long long reps_ll = std::strtoll(pos[3], &endp, 10);
  if (endp == pos[3] || *endp != '\0' || reps_ll <= 0) {
    std::fprintf(stderr, "Invalid reps '%s' (expected positive integer)\n", pos[3]);
    return 2;
  }
  int reps = static_cast<int>(reps_ll);

  /* Pin main thread to Socket-0 before reading prob so first-touch lands on Socket-0;
   * then detect the actual NUMA node hosting prob.data() via get_mempolicy. */
  std::vector<int> sock0_cpus = detect_node_phys_cpus(0);
  if (pin_numa && (mode == RunMode::kWireShard || mode == RunMode::kTwoStageWs)) {
    (void)pin_current_thread_cpus(sock0_cpus, -1);
  }

  AlignedBuf prob, in2, work, work2, aux2;
  if (!read_file_aligned(pos[1], prob)) {
    std::fprintf(stderr, "Failed to read prob file '%s'\n", pos[1]);
    return 1;
  }
  if (!read_file_aligned(pos[2], in2)) {
    std::fprintf(stderr, "Failed to read input2 file '%s'\n", pos[2]);
    return 1;
  }
  if (pin_numa && (mode == RunMode::kWireShard || mode == RunMode::kTwoStageWs) &&
      prob.len > 0ULL) {
    int buf_node = detect_buf_numa_node(prob.data());
    if (buf_node != 0) {
      sock0_cpus = detect_node_phys_cpus(buf_node);
      (void)pin_current_thread_cpus(sock0_cpus, -1);
    }
  }

  u64 prob_n = (prob.len >= BWEN_WIRE_HDR_BYTES) ? bwen_rd_u64(prob.data(), 16ULL) : 0ULL;
  u64 prob_p = (prob.len >= BWEN_WIRE_HDR_BYTES) ? bwen_rd_u64(prob.data(), 24ULL) : 0ULL;
  u64 prob_ng = (prob.len >= BWEN_WIRE_HDR_BYTES) ? bwen_rd_u64(prob.data(), 32ULL) : 0ULL;

  bool in2_scale_flag = (in2.len >= 24ULL) &&
                        ((bwen_rd_u64(in2.data(), 16ULL) & BWEN_FLAG_SCALE_TOL) != 0ULL);
  bool apply_scale_tol = cli_scale_tol || in2_scale_flag;
  f64 raw_tol = (in2.len >= 8ULL) ? bwen_rd_f64(in2.data(), 0ULL) : 1e-10;
  f64 eff_tol = effective_prob_tol(prob, raw_tol, apply_scale_tol);
  if (cli_scale_tol && in2.len >= 8ULL) {
    bwen_wr_f64(in2.data(), 0ULL, eff_tol);
    if (in2.len >= 24ULL) {
      u64 fm = bwen_rd_u64(in2.data(), 16ULL) & ~BWEN_FLAG_SCALE_TOL;
      bwen_wr_u64(in2.data(), 16ULL, fm);
    }
  }

  u64 wlen = compute_work_len(mode, prob, in2);
  work.alloc_zeros(wlen);
  bool is_two_stage = (mode == RunMode::kTwoStage || mode == RunMode::kTwoStageDs ||
                       mode == RunMode::kTwoStageWs);
  if (mode == RunMode::kTwoStage) {
    u64 wlen2 = compute_work_len(RunMode::kVsolv, prob, in2);
    work2.alloc_zeros(wlen2);
  } else if (mode == RunMode::kTwoStageDs || mode == RunMode::kTwoStageWs) {
    u64 wlen2 = bwen_dual_shard_single_work_bytes(prob_n, prob_p, 1ULL);
    work2.alloc_zeros((wlen2 >= 400ULL) ? wlen2 : 400ULL);
  }

  int eff_T = 1;
  if (mode == RunMode::kWireShard || mode == RunMode::kTwoStageWs) {
    eff_T = (shards_override > 0)
                ? shards_override
                : wireshard_policy_threads(prob_n, prob_p, prob_ng,
                                           static_cast<int>(sock0_cpus.size()), true);
  }
  Socket0Pool pool((eff_T > 1) ? eff_T : 1, sock0_cpus, pin_numa);

  volatile u64 sink = 0ULL;
  u64 rc = 0ULL;
  double best_ms = 1e30;
  bool logged_s1_fail = false;

  for (int r = 0; r < reps; ++r) {
    work.clear_zeros();
    if (is_two_stage) { work2.clear_zeros(); }
    auto t0 = std::chrono::steady_clock::now();
    if (mode == RunMode::kCheck) {
      rc = bwen_check_bytes(prob.data(), prob.len, in2.data(), in2.len,
                            work.data(), work.len);
    } else if (mode == RunMode::kSolve) {
      rc = bwen_solve_and_check_bytes(prob.data(), prob.len, in2.data(), in2.len,
                                      work.data(), work.len);
    } else if (mode == RunMode::kVsolv) {
      rc = bwen_vsolv_solve_and_check_bytes(prob.data(), prob.len, in2.data(), in2.len,
                                            work.data(), work.len);
    } else if (mode == RunMode::kCsc) {
      rc = bwen2_solve_and_check_bytes(prob.data(), prob.len, in2.data(), in2.len,
                                       work.data(), work.len);
    } else if (mode == RunMode::kDualShard) {
      rc = bwen_dual_shard_check_single_bytes(prob.data(), prob.len, in2.data(), in2.len,
                                              work.data(), work.len);
    } else if (mode == RunMode::kWireShard) {
      if (in2.len < 16ULL + (prob_p + prob_n) * 8ULL) {
        rc = bwen_dual_shard_check_single_bytes(prob.data(), prob.len, in2.data(), in2.len,
                                                work.data(), work.len);
      } else {
        rc = run_wireshard_cert(prob, prob_n, prob_p, prob_ng, eff_tol,
                                in2.data() + 16ULL, eff_T, &pool, work);
      }
    } else if (mode == RunMode::kTwoStageDs || mode == RunMode::kTwoStageWs) {
      u64 rc1 = bwen_solve_and_check_bytes(prob.data(), prob.len, in2.data(), in2.len,
                                           work.data(), work.len);
      if (rc1 != 1ULL) {
        if (!logged_s1_fail) {
          std::fprintf(stderr, "%s: Stage-1 failed (rc1=%" PRIu64 ", iters_or_err=%" PRIu64 ")\n",
                       pos[0], rc1, bwen_rd_u64(work.data(), 32ULL));
          logged_s1_fail = true;
        }
        std::memcpy(work2.data(), work.data(), BWEN_OUT_HDR_BYTES);
        bwen_wr_u64(work2.data(), 0ULL, 0ULL);
        rc = 0ULL;
      } else {
        u64 payload = (prob_p + prob_n) * 8ULL;
        if (work.len < BWEN_OUT_HDR_BYTES + payload) {
          if (!logged_s1_fail) {
            std::fprintf(stderr, "%s: Stage-1 output buffer truncated\n", pos[0]);
            logged_s1_fail = true;
          }
          rc = 0ULL;
        } else if (mode == RunMode::kTwoStageWs) {
          rc = run_wireshard_cert(prob, prob_n, prob_p, prob_ng, eff_tol,
                                  work.data() + BWEN_OUT_HDR_BYTES, eff_T, &pool, work2);
        } else {
          u64 cert_len = 16ULL + payload;
          aux2.alloc_zeros(cert_len);
          bwen_wr_f64(aux2.data(), 0ULL, eff_tol);
          bwen_wr_u64(aux2.data(), 8ULL, 1ULL);
          std::memcpy(aux2.data() + 16ULL, work.data() + BWEN_OUT_HDR_BYTES,
                      static_cast<size_t>(payload));
          rc = bwen_dual_shard_check_single_bytes(prob.data(), prob.len,
                                                  aux2.data(), aux2.len,
                                                  work2.data(), work2.len);
        }
      }
    } else {
      u64 rc1 = bwen_solve_and_check_bytes(prob.data(), prob.len, in2.data(), in2.len,
                                           work.data(), work.len);
      if (rc1 != 1ULL && !logged_s1_fail) {
        std::fprintf(stderr,
                     "twostage: Stage-1 did not certify (rc1=%" PRIu64
                     ", iters_or_err=%" PRIu64 "); running verified Stage-2 fallback\n",
                     rc1, bwen_rd_u64(work.data(), 32ULL));
        logged_s1_fail = true;
      }
      build_warm_aux_from_stage1(in2, work, prob_n, prob_p, eff_tol, aux2);
      rc = bwen_vsolv_solve_and_check_bytes(prob.data(), prob.len, aux2.data(), aux2.len,
                                            work2.data(), work2.len);
    }
    auto t1 = std::chrono::steady_clock::now();
    const AlignedBuf &out_buf = is_two_stage ? work2 : work;
    sink ^= rc ^ bwen_rd_u64(out_buf.data(), 24ULL);
    double ms = std::chrono::duration<double, std::milli>(t1 - t0).count();
    if (ms < best_ms) { best_ms = ms; }
  }
  (void)sink;

  const AlignedBuf &final_buf = is_two_stage ? work2 : work;
  u64 d_lo_bits = bwen_rd_u64(final_buf.data(), 8ULL);
  u64 p_hi_bits = bwen_rd_u64(final_buf.data(), 16ULL);
  u64 gap_hi_bits = bwen_rd_u64(final_buf.data(), 24ULL);
  u64 iters_or_err = bwen_rd_u64(final_buf.data(), 32ULL);
  u64 screened = bwen_rd_u64(final_buf.data(), 40ULL);

  if (pos.size() == 5) {
    u64 out_len = BWEN_OUT_HDR_BYTES;
    if (mode != RunMode::kCheck) {
      u64 n = bwen_rd_u64(final_buf.data(), 48ULL);
      u64 p = bwen_rd_u64(final_buf.data(), 56ULL);
      u64 want = BWEN_OUT_HDR_BYTES + (p + n) * 8ULL;
      if (want <= final_buf.len) { out_len = want; }
    }
    if (!write_file_bytes(pos[4], final_buf.data(), out_len)) {
      std::fprintf(stderr, "Failed to write output file '%s'\n", pos[4]);
      return 1;
    }
  }

  std::printf("%" PRIu64 " %.6f %016" PRIx64 " %016" PRIx64 " %016" PRIx64 " %" PRIu64 " %" PRIu64
              "\n",
              rc, best_ms, d_lo_bits, p_hi_bits, gap_hi_bits, iters_or_err, screened);
  return 0;
}
