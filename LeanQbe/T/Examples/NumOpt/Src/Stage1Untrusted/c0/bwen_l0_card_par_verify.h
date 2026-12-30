#ifndef LEANQBE_NUMOPT_BWEN_L0_CARD_PAR_VERIFY_H
#define LEANQBE_NUMOPT_BWEN_L0_CARD_PAR_VERIFY_H

/*
 * bwen_l0_card_par.h - Production Multi-Core Parallel Stage-1 BnB Solver & 2-Phase Parallel
 * Stage-2 Verified L0C1 Proof-Forest Verifier (C++17 + POSIX pthreads/NUMA sysfs).
 *
 * Emits and verifies the exact formally-verified L0C1 sharded format of bwen_l0_card_checker.h:
 *   - L0C1_FLAG_SHARD_DEFER (0x10) + verbatim L0C1_OP_FRONTIER_DEFER (tag 16)
 *   - L0C1_FLAG_SHARD_INIT  (0x20) + verbatim (init_mm, assign[0..stride-1]) header tail
 *   - Pluggable Stage-2 check_fn callback defaulting to verified bwen_l0_card_check_bytes
 *     (compatible with bwen_l0_card_check_v8_bytes and LeanQbe W^X JIT CodeImages!).
 *   - Per-NUMA-socket first-touch X replication discovered via /sys/devices/system/node/
 *     + pthread_setaffinity_np.
 */

#include <algorithm>
#include <atomic>
#include <chrono>
#include <cmath>
#include <condition_variable>
#include <cstddef>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <deque>
#include <mutex>
#include <queue>
#include <string>
#include <thread>
#include <unordered_map>
#include <vector>

#if defined(__linux__)
#include <pthread.h>
#include <sched.h>
#include <sys/mman.h>
#endif

#include "bwen_l0_card_checker.h"
#include "bwen_l0_card_fast.h"

#define L0_PAR_NODE_KIND_DEFERRED 9u
#define L0_PAR_MAX_NUMA_NODES     8u
#define L0_PAR_MAX_WORKERS        64u

/* Pluggable verified Stage-2 checker callback (matches bwen_l0_card_check_bytes ABI). */
typedef u64 (*BwenL0C1CheckFn)(const u8 *prob_buf, u64 plen, const u8 *cert_buf, u64 clen,
                               u8 *work, u64 wlen);

struct BwenParL0C1Forest {
  std::vector<uint8_t> root_cert;
  std::vector<std::vector<uint8_t>> shard_certs; /* index s-1 holds shard_id == s */
  double claimed_cutoff_P_hi = 0.0;
  bool has_claimed_cutoff = false;

  uint64_t total_bytes() const {
    uint64_t tot = static_cast<uint64_t>(root_cert.size());
    for (const auto &sc : shard_certs) tot += static_cast<uint64_t>(sc.size());
    return tot;
  }
};

struct BwenParL0C1VerifyResult {
  uint64_t certified = 0ULL;
  uint64_t err_code = L0C1_OK;
  double min_D_lo = -1e300;
  double best_P_hi = 1e300;
  double cutoff_P_hi = 1e300;
  double gap_hi = 1e300;
  uint64_t pool_len = 0ULL;
  uint64_t pool_M = 0ULL;
  uint64_t total_leaves_checked = 0ULL;
  uint64_t total_shards_verified = 0ULL;
  uint64_t max_resplit_depth = 0ULL;
  uint64_t shards_needed_resolve = 0ULL;
  double phase1_ms = 0.0;
  double phase2_ms = 0.0;
  double total_ms = 0.0;
  double max_worker_ms = 0.0;
  double mean_worker_ms = 0.0;
};

struct BwenParL0Config {
  uint32_t num_workers = 1u;
  uint64_t frontier_target = 0ULL;   /* 0 => auto: (W==1 ? 0 : min(max(8*W, 32), 512)) */
  uint64_t node_split_thr = 2000ULL; /* straggler re-split threshold */
  bool enable_emit = true;
  bool enable_rins = false;          /* optional root #5 RINS polish */
  bool enable_obbt = false;          /* optional root #4 nonneg OBBT (primal-sphere) */
  bool numa_replicate_X = false;     /* replicate X per NUMA socket via sysfs */
  bool pin_threads = true;           /* pin workers via pthread_setaffinity_np */
  bool force_frontier_1t = false;    /* force sharded frontier even when W == 1 */
};

struct BwenParPoolEntry {
  double P_hi = 0.0;
  std::vector<uint32_t> supp;
  std::vector<double> vals;
};

struct BwenParL0Result {
  uint64_t certified = 0ULL;
  uint64_t err_code = 0ULL;
  double min_D_lo = -1e300;
  double best_P_hi = 1e300;
  double cutoff_P_hi = 1e300;
  double max_gap_hi = 1e300;
  double root_D_lo = -1e300;
  uint64_t root_psurv = 0ULL;
  uint64_t pool_len = 0ULL;
  std::vector<double> beta_best;
  std::vector<BwenParPoolEntry> pool;

  uint64_t total_nodes = 0ULL;
  uint64_t root_nodes = 0ULL;
  uint64_t initial_shards = 0ULL;
  uint64_t total_shards = 0ULL;
  uint64_t resplit_events = 0ULL;
  uint64_t resplit_shards_created = 0ULL;
  uint64_t rins_improvements = 0ULL;
  uint64_t obbt_tightened_cnt = 0ULL;
  uint64_t pool_mutex_acqs = 0ULL;
  uint64_t atomic_cutoff_updates = 0ULL;

  double root_prep_ms = 0.0;
  double frontier_split_ms = 0.0;
  double parallel_solve_ms = 0.0;
  double cert_finalize_ms = 0.0;
  double total_solve_ms = 0.0;
  double max_worker_ms = 0.0;
  double mean_worker_ms = 0.0;
  double load_imbalance = 1.0;

  BwenParL0C1Forest forest;
};

namespace bwen_par_detail {

static inline double now_ms_since(const std::chrono::steady_clock::time_point &t0) {
  return std::chrono::duration<double, std::milli>(std::chrono::steady_clock::now() - t0).count();
}

static inline uint64_t f64_to_u64(double v) {
  uint64_t b = 0ULL;
  std::memcpy(&b, &v, 8);
  return b;
}

static inline double u64_to_f64(uint64_t b) {
  double v = 0.0;
  std::memcpy(&v, &b, 8);
  return v;
}

static inline void pin_thread_cpu(uint32_t cpu_id) {
#if defined(__linux__)
  cpu_set_t cs;
  CPU_ZERO(&cs);
  if (cpu_id < static_cast<uint32_t>(CPU_SETSIZE)) {
    CPU_SET(cpu_id, &cs);
    (void)pthread_setaffinity_np(pthread_self(), sizeof(cpu_set_t), &cs);
  }
#else
  (void)cpu_id;
#endif
}

static inline bool read_sysfs_line(const char *path, std::string &out) {
  out.clear();
  std::FILE *fp = std::fopen(path, "r");
  if (fp == nullptr) return false;
  char buf[512];
  if (std::fgets(buf, sizeof(buf), fp) != nullptr) {
    out.assign(buf);
    while (!out.empty() && (out.back() == '\n' || out.back() == '\r' || out.back() == ' ')) {
      out.pop_back();
    }
  }
  std::fclose(fp);
  return !out.empty();
}

static inline void parse_cpulist(const std::string &s, std::vector<uint32_t> &cpus) {
  cpus.clear();
  size_t pos = 0;
  while (pos < s.size()) {
    size_t comma = s.find(',', pos);
    std::string tok = (comma == std::string::npos) ? s.substr(pos) : s.substr(pos, comma - pos);
    size_t dash = tok.find('-');
    if (dash == std::string::npos) {
      if (!tok.empty()) {
        unsigned long v = std::strtoul(tok.c_str(), nullptr, 10);
        cpus.push_back(static_cast<uint32_t>(v));
      }
    } else {
      unsigned long lo = std::strtoul(tok.substr(0, dash).c_str(), nullptr, 10);
      unsigned long hi = std::strtoul(tok.substr(dash + 1).c_str(), nullptr, 10);
      for (unsigned long c = lo; c <= hi && cpus.size() < 512u; ++c) {
        cpus.push_back(static_cast<uint32_t>(c));
      }
    }
    if (comma == std::string::npos) break;
    pos = comma + 1;
  }
}

struct NumaTopology {
  uint32_t num_nodes = 1u;
  std::vector<uint32_t> node_cpus[L0_PAR_MAX_NUMA_NODES];

  static NumaTopology detect() {
    NumaTopology topo;
#if defined(__linux__)
    std::string online;
    if (read_sysfs_line("/sys/devices/system/node/online", online)) {
      std::vector<uint32_t> nodes;
      parse_cpulist(online, nodes);
      uint32_t cnt = 0u;
      for (uint32_t nd : nodes) {
        if (cnt >= L0_PAR_MAX_NUMA_NODES) break;
        char path[128];
        std::snprintf(path, sizeof(path), "/sys/devices/system/node/node%u/cpulist", nd);
        std::string cl;
        std::vector<uint32_t> cpus;
        if (read_sysfs_line(path, cl)) parse_cpulist(cl, cpus);
        if (!cpus.empty()) {
          topo.node_cpus[cnt] = std::move(cpus);
          ++cnt;
        }
      }
      if (cnt > 0u) {
        topo.num_nodes = cnt;
        return topo;
      }
    }
#endif
    uint32_t hc = std::max<uint32_t>(1u, std::thread::hardware_concurrency());
    topo.num_nodes = 1u;
    topo.node_cpus[0].resize(hc);
    for (uint32_t i = 0u; i < hc; ++i) topo.node_cpus[0][i] = i;
    return topo;
  }

  uint32_t worker_node(uint32_t tid, uint32_t W) const {
    if (num_nodes <= 1u || W <= 1u) return 0u;
    uint32_t per = (W + num_nodes - 1u) / num_nodes;
    return std::min<uint32_t>(tid / std::max<uint32_t>(1u, per), num_nodes - 1u);
  }

  uint32_t worker_cpu(uint32_t tid, uint32_t W) const {
    uint32_t nd = worker_node(tid, W);
    const auto &cs = node_cpus[nd];
    if (cs.empty()) return tid;
    uint32_t per = std::max<uint32_t>(1u, (W + num_nodes - 1u) / num_nodes);
    uint32_t local_idx = tid - nd * per;
    return cs[local_idx % static_cast<uint32_t>(cs.size())];
  }
};

} /* namespace bwen_par_detail */

/* ============================================================================
 * Per-NUMA-Socket First-Touch X Matrix Replication (discovered via sysfs)
 * ============================================================================ */
struct BwenParXReplicas {
  uint64_t n = 0ULL;
  uint64_t p = 0ULL;
  uint32_t num_nodes = 0u;
  double *node_X[L0_PAR_MAX_NUMA_NODES] = {nullptr};
  bwen_par_detail::NumaTopology topo;
  double copy_ms = 0.0;

  BwenParXReplicas() = default;
  ~BwenParXReplicas() { release(); }
  BwenParXReplicas(const BwenParXReplicas &) = delete;
  BwenParXReplicas &operator=(const BwenParXReplicas &) = delete;

  void release() {
    size_t bytes = static_cast<size_t>(n * p * 8ULL);
    for (uint32_t s = 0u; s < L0_PAR_MAX_NUMA_NODES; ++s) {
      if (node_X[s] != nullptr) {
#if defined(__linux__)
        munmap(node_X[s], bytes);
#else
        std::free(node_X[s]);
#endif
        node_X[s] = nullptr;
      }
    }
    n = 0ULL;
    p = 0ULL;
    num_nodes = 0u;
    copy_ms = 0.0;
  }

  bool init(const double *X_src, uint64_t n_in, uint64_t p_in) {
    release();
    if (X_src == nullptr || n_in == 0ULL || p_in == 0ULL) return false;
    auto t0 = std::chrono::steady_clock::now();
    topo = bwen_par_detail::NumaTopology::detect();
    n = n_in;
    p = p_in;
    const uint32_t nn = std::min<uint32_t>(topo.num_nodes, L0_PAR_MAX_NUMA_NODES);
    const size_t bytes = static_cast<size_t>(n * p * 8ULL);
    for (uint32_t s = 0u; s < nn; ++s) {
#if defined(__linux__)
      void *ptr = mmap(nullptr, bytes, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
      if (ptr == MAP_FAILED) {
        release();
        return false;
      }
      node_X[s] = reinterpret_cast<double *>(ptr);
#else
      node_X[s] = reinterpret_cast<double *>(std::malloc(bytes));
      if (node_X[s] == nullptr) {
        release();
        return false;
      }
#endif
    }
    std::vector<std::thread> ths;
    ths.reserve(nn);
    for (uint32_t s = 0u; s < nn; ++s) {
      uint32_t cpu = topo.node_cpus[s].empty() ? s : topo.node_cpus[s][0];
      ths.emplace_back([&, s, cpu]() {
        bwen_par_detail::pin_thread_cpu(cpu);
        std::memcpy(node_X[s], X_src, bytes);
      });
    }
    for (auto &th : ths) th.join();
    num_nodes = nn;
    copy_ms = bwen_par_detail::now_ms_since(t0);
    return true;
  }
};

namespace bwen_par_detail {

/* ============================================================================
 * PART 1: Exact Verbatim L0C1 Stream Defer Extractor & Parallel Forest Verifier
 * ============================================================================ */

struct DeferRecord {
  uint64_t shard_id = 0ULL;
  uint64_t mm = 0ULL;
  uint64_t depth = 0ULL;
  std::vector<uint8_t> assign;
};

/* Walk a verified L0C1 certificate's exact event stream (matching l0c1OpBodyWords in Specs.lean)
 * and extract every verbatim L0C1_OP_FRONTIER_DEFER (tag 16) record. */
static inline bool extract_defers_from_cert(uint64_t n, uint64_t p,
                                            const std::vector<uint8_t> &cert,
                                            std::vector<DeferRecord> &out_defers) {
  out_defers.clear();
  if (cert.size() < L0C1_HDR_WORDS * 8ULL || (cert.size() & 7ULL) != 0ULL) return false;
  const u64 *cw = reinterpret_cast<const u64 *>(cert.data());
  const u64 clen_w = static_cast<u64>(cert.size()) / 8ULL;
  const u64 flags = cw[3ULL];
  const u64 n_events = cw[7ULL];
  const bool comp_d = (flags & L0C1_FLAG_COMP_DISTINCT) != 0ULL;
  const bool is_init = (flags & L0C1_FLAG_SHARD_INIT) != 0ULL;
  const bool can_defer = (flags & L0C1_FLAG_SHARD_DEFER) != 0ULL;
  const bool has_node_psd = (flags & L0C1_FLAG_NODE_PSD) != 0ULL;
  if (has_node_psd && can_defer) return false;
  const u64 stride = l0c1_align8(p);
  const u64 n_aw = stride >> 3ULL;
  u64 pos = L0C1_HDR_WORDS + p + (comp_d ? p : 0ULL);
  const u64 *comp_id = comp_d ? (cw + L0C1_HDR_WORDS + p) : nullptr;
  std::vector<std::vector<uint8_t>> stk;
  u64 psd_m = 0ULL;
  bool psd_active = false;
  size_t psd_owner_sp = 0;
  if (is_init) {
    if (pos + 1ULL + n_aw > clen_w) return false;
    if (has_node_psd) {
      const uint8_t *ab = cert.data() + static_cast<size_t>((pos + 1ULL) * 8ULL);
      stk.emplace_back(ab, ab + p);
    }
    pos += 1ULL + n_aw;
  } else if (has_node_psd) {
    stk.emplace_back(static_cast<size_t>(p), static_cast<uint8_t>(L0C1_UNDEC));
  }
  if (pos > clen_w) return false;

  auto apply_scr_ops = [&](u64 fix_pos, u64 nf) {
    if (!has_node_psd || stk.empty()) return;
    auto &top = stk.back();
    for (u64 r = 0ULL; r < nf; ++r) {
      u64 op_w = cw[fix_pos + r];
      u64 kind = op_w >> 32ULL;
      u64 arg = op_w & 0xFFFFFFFFULL;
      if (kind == L0C1_SCR_KIND_FIX0 && arg < p) {
        top[arg] = L0C1_FIXED0;
      } else if (kind == L0C1_SCR_KIND_FIX1 && arg < p) {
        top[arg] = L0C1_FIXED1;
        if (comp_d && comp_id != nullptr) {
          u64 cid = comp_id[arg];
          for (u64 j = 0ULL; j < p; ++j) {
            if (j != arg && comp_id[j] == cid) top[j] = L0C1_FIXED0;
          }
        }
      } else if (kind == L0C1_SCR_KIND_MP_COMP && comp_d && comp_id != nullptr) {
        u64 cid = arg & 0xFFFFULL;
        u64 g = (arg >> 16ULL) & 0xFFFFULL;
        u8 mtag = static_cast<u8>(L0C1_MP_BASE + g);
        for (u64 j = 0ULL; j < p; ++j) {
          if (comp_id[j] == cid && top[j] == L0C1_UNDEC) top[j] = mtag;
        }
      } else if (kind == L0C1_SCR_KIND_MP_DOM0 && arg < p) {
        top[arg] = L0C1_FIXED0;
      }
    }
  };

  for (u64 ev = 0ULL; ev < n_events; ++ev) {
    if (pos >= clen_w) return false;
    u64 tag = cw[pos++];
    if (tag == L0C1_OP_SPARSE_BETA) {
      if (pos >= clen_w) return false;
      u64 k = cw[pos];
      if (k > p || pos + 1ULL + 2ULL * k > clen_w) return false;
      pos += 1ULL + 2ULL * k;
    } else if (tag == L0C1_OP_BRANCH) {
      if (pos + 1ULL > clen_w) return false;
      u64 bv = cw[pos];
      pos += 1ULL;
      if (has_node_psd) {
        if (stk.empty() || bv >= p) return false;
        std::vector<uint8_t> c1 = stk.back();
        stk.back()[bv] = L0C1_FIXED0;
        c1[bv] = L0C1_FIXED1;
        if (comp_d && comp_id != nullptr) {
          u64 cid = comp_id[bv];
          for (u64 j = 0ULL; j < p; ++j) {
            if (j != bv && comp_id[j] == cid) c1[j] = L0C1_FIXED0;
          }
        }
        stk.push_back(std::move(c1));
      }
    } else if (tag == L0C1_OP_SOS1_BRANCH || tag == L0C1_OP_SOS1_SPLIT) {
      if (pos + 2ULL > clen_w) return false;
      u64 g = cw[pos];
      u64 cnt = cw[pos + 1ULL];
      if (cnt > p || pos + 2ULL + cnt > clen_w) return false;
      if (has_node_psd) {
        if (stk.empty()) return false;
        u8 mtag = static_cast<u8>(L0C1_MP_BASE + g);
        std::vector<uint8_t> c1 = stk.back();
        if (tag == L0C1_OP_SOS1_BRANCH) {
          for (u64 r = 0ULL; r < cnt; ++r) {
            u64 idx = cw[pos + 2ULL + r];
            if (idx >= p) return false;
            stk.back()[idx] = L0C1_FIXED0;
            c1[idx] = mtag;
          }
        } else {
          for (u64 r = 0ULL; r < cnt; ++r) {
            u64 idx = cw[pos + 2ULL + r];
            if (idx >= p) return false;
            stk.back()[idx] = L0C1_FIXED0;
            c1[idx] = 255u;
          }
          u8 repl = comp_d ? static_cast<u8>(L0C1_FIXED0) : static_cast<u8>(L0C1_UNDEC);
          for (u64 j = 0ULL; j < p; ++j) {
            if (c1[j] == mtag) c1[j] = repl;
            else if (c1[j] == 255u) c1[j] = mtag;
          }
        }
        stk.push_back(std::move(c1));
      }
      pos += 2ULL + cnt;
    } else if (tag == L0C1_OP_SOS1_SINGLETON) {
      if (pos + 2ULL > clen_w) return false;
      u64 idx = cw[pos + 1ULL];
      pos += 2ULL;
      if (has_node_psd) {
        if (stk.empty() || idx >= p) return false;
        stk.back()[idx] = L0C1_FIXED1;
      }
    } else if (tag == L0C1_OP_INFEAS) {
      if (has_node_psd) {
        if (stk.empty()) return false;
        stk.pop_back();
      }
    } else if (tag == L0C1_OP_COLLAPSE0) {
      if (has_node_psd && !stk.empty()) {
        for (u64 j = 0ULL; j < p; ++j) {
          if (stk.back()[j] == L0C1_UNDEC) stk.back()[j] = L0C1_FIXED0;
        }
      }
    } else if (tag == L0C1_OP_COLLAPSE1) {
      if (has_node_psd && !stk.empty()) {
        for (u64 j = 0ULL; j < p; ++j) {
          if (stk.back()[j] == L0C1_UNDEC) stk.back()[j] = L0C1_FIXED1;
        }
      }
    } else if (tag == L0C1_OP_DUAL_PRUNE || tag == L0C1_OP_CLOSE_LEAF) {
      if (pos + 1ULL + n > clen_w) return false;
      pos += 1ULL + n;
      if (has_node_psd) {
        if (stk.empty()) return false;
        stk.pop_back();
      }
    } else if (tag == L0C1_OP_SCREEN) {
      if (pos + 2ULL > clen_w) return false;
      u64 nf = cw[pos + 1ULL];
      if (nf > 2ULL * p || pos + 2ULL + nf + n > clen_w) return false;
      apply_scr_ops(pos + 2ULL, nf);
      pos += 2ULL + nf + n;
    } else if (tag == L0C1_OP_RESCREEN_MU) {
      if (pos + 2ULL > clen_w) return false;
      u64 nf = cw[pos + 1ULL];
      if (nf > 2ULL * p || pos + 2ULL + nf > clen_w) return false;
      apply_scr_ops(pos + 2ULL, nf);
      pos += 2ULL + nf;
    } else if (tag == L0C1_OP_MULTICUT_PRUNE) {
      if (pos + 2ULL > clen_w) return false;
      u64 T = cw[pos + 1ULL];
      if (T == 0ULL || T > 16ULL || pos + 2ULL + T + T * n > clen_w) return false;
      pos += 2ULL + T + T * n;
      if (has_node_psd) {
        if (stk.empty()) return false;
        stk.pop_back();
      }
    } else if (tag == L0C1_OP_MULTICUT_SCREEN) {
      if (pos + 3ULL > clen_w) return false;
      u64 T = cw[pos + 1ULL];
      u64 nf = cw[pos + 2ULL];
      if (T == 0ULL || T > 16ULL || nf > 2ULL * p || pos + 3ULL + T + nf + T * n > clen_w) {
        return false;
      }
      apply_scr_ops(pos + 3ULL + T, nf);
      pos += 3ULL + T + nf + T * n;
    } else if (tag == L0C1_OP_OBBT_TIGHTEN) {
      if (pos + 2ULL > clen_w) return false;
      u64 mode = cw[pos];
      u64 body = 0ULL;
      if (mode == L0C1_OBBT_DUAL_KKT) {
        if (pos + 3ULL > clen_w) return false;
        u64 n_kkt = cw[pos + 2ULL];
        if (n_kkt > p) return false;
        body = 3ULL + n + 2ULL * n_kkt;
      } else if (mode == L0C1_OBBT_DUAL_XJ) {
        body = 2ULL + n;
      } else if (mode == L0C1_OBBT_PRIMAL_XJ) {
        body = 2ULL;
      } else {
        return false;
      }
      if (pos + body > clen_w) return false;
      pos += body;
    } else if (tag == L0C1_OP_FRONTIER_DEFER) {
      if (!can_defer || pos + 2ULL + n_aw > clen_w) return false;
      DeferRecord dr;
      dr.shard_id = cw[pos];
      dr.mm = cw[pos + 1ULL];
      if (dr.shard_id == 0ULL) return false;
      const uint8_t *ab = cert.data() + static_cast<size_t>((pos + 2ULL) * 8ULL);
      for (u64 j = p; j < stride; ++j) {
        if (ab[j] != 0u) return false;
      }
      dr.assign.assign(ab, ab + p);
      out_defers.push_back(std::move(dr));
      pos += 2ULL + n_aw;
      if (has_node_psd) {
        if (stk.empty()) return false;
        stk.pop_back();
      }
    } else if (tag == L0C1_OP_NODE_PSD) {
      if (!has_node_psd || psd_active || stk.empty()) return false;
      u64 m = 0ULL;
      for (u64 j = 0ULL; j < p; ++j) {
        if (stk.back()[j] != L0C1_FIXED0) ++m;
      }
      if (m < 2ULL || m > n || m > L0C1_MAX_PSD_M) return false;
      u64 tri = (m * (m + 1ULL)) / 2ULL;
      if (pos + m + tri > clen_w) return false;
      pos += m + tri;
      psd_m = m;
      psd_active = true;
      psd_owner_sp = stk.size();
    } else if (tag == L0C1_OP_PSD_PRUNE) {
      if (!has_node_psd || !psd_active || stk.size() < psd_owner_sp) return false;
      if (pos + 1ULL + psd_m > clen_w) return false;
      pos += 1ULL + psd_m;
      stk.pop_back();
    } else if (tag == L0C1_OP_PSD_MC_PRUNE) {
      if (!has_node_psd || !psd_active || stk.size() < psd_owner_sp) return false;
      if (pos + 2ULL > clen_w) return false;
      u64 T = cw[pos + 1ULL];
      if (T == 0ULL || T > 16ULL || pos + 2ULL + T + T * psd_m > clen_w) return false;
      pos += 2ULL + T + T * psd_m;
      stk.pop_back();
    } else if (tag == L0C1_OP_PSD_SCREEN) {
      if (!has_node_psd || !psd_active || stk.size() < psd_owner_sp) return false;
      if (pos + 3ULL > clen_w) return false;
      u64 T = cw[pos + 1ULL];
      u64 nf = cw[pos + 2ULL];
      if (T == 0ULL || T > 16ULL || nf == 0ULL || nf > 2ULL * p ||
          pos + 3ULL + T + nf + T * psd_m > clen_w) {
        return false;
      }
      apply_scr_ops(pos + 3ULL + T, nf);
      pos += 3ULL + T + nf + T * psd_m;
    } else {
      return false;
    }
    if (psd_active && stk.size() < psd_owner_sp) psd_active = false;
  }
  return pos == clen_w;
}

static inline bool shard_header_matches_root(uint64_t p, const std::vector<uint8_t> &root_cert,
                                             const std::vector<uint8_t> &shard_cert,
                                             const DeferRecord &expected) {
  if (shard_cert.size() < L0C1_HDR_WORDS * 8ULL || (shard_cert.size() & 7ULL) != 0ULL) return false;
  const u64 *rcw = reinterpret_cast<const u64 *>(root_cert.data());
  const u64 *scw = reinterpret_cast<const u64 *>(shard_cert.data());
  const u64 sclen_w = static_cast<u64>(shard_cert.size()) / 8ULL;
  const u64 rflags = rcw[3ULL];
  const u64 sflags = scw[3ULL];
  const u64 core_mask = L0C1_FLAG_EXACT_K | L0C1_FLAG_COMP_DISTINCT | L0C1_FLAG_MIN_EFFECT |
                        (255ULL << 8ULL);
  if (scw[0ULL] != L0C1_MAGIC || scw[1ULL] != L0C1_VERSION) return false;
  if (scw[2ULL] != rcw[2ULL] || scw[4ULL] != rcw[4ULL] ||
      scw[5ULL] != rcw[5ULL] || scw[6ULL] != rcw[6ULL]) {
    return false;
  }
  if ((sflags & L0C1_FLAG_SHARD_INIT) == 0ULL || (sflags & 0xFFFFFFFF00000080ULL) != 0ULL ||
      (sflags & core_mask) != (rflags & core_mask)) {
    return false;
  }
  const bool comp_d = (rflags & L0C1_FLAG_COMP_DISTINCT) != 0ULL;
  const u64 stride = l0c1_align8(p);
  const u64 n_aw = stride >> 3ULL;
  const u64 hdr_tail = L0C1_HDR_WORDS + p + (comp_d ? p : 0ULL);
  if (sclen_w < hdr_tail + 1ULL + n_aw) return false;
  /* Exact lam0 & optional comp_id match against T_root */
  if (std::memcmp(scw + L0C1_HDR_WORDS, rcw + L0C1_HDR_WORDS,
                  static_cast<size_t>((p + (comp_d ? p : 0ULL)) * 8ULL)) != 0) {
    return false;
  }
  /* Exact verbatim (init_mm, init_assign[0..p-1]) match + zero padding */
  if (scw[hdr_tail] != expected.mm) return false;
  const uint8_t *ab = shard_cert.data() + static_cast<size_t>((hdr_tail + 1ULL) * 8ULL);
  if (expected.assign.size() != static_cast<size_t>(p)) return false;
  if (std::memcmp(ab, expected.assign.data(), static_cast<size_t>(p)) != 0) return false;
  for (u64 j = p; j < stride; ++j) {
    if (ab[j] != 0u) return false;
  }
  return true;
}

} /* namespace bwen_par_detail */

/* ============================================================================
 * 2-Phase Parallel Stage-2 Verified Forest Checker (pluggable check_fn!)
 * ============================================================================ */
static inline uint64_t bwen_l0_card_par_verify_forest(
    const uint8_t *prob_buf, uint64_t plen, const BwenParL0C1Forest &forest,
    uint32_t num_threads, BwenParL0C1VerifyResult &res,
    BwenL0C1CheckFn check_fn = &bwen_l0_card_check_bytes,
    bool pin_threads = false) {
  auto t_all0 = std::chrono::steady_clock::now();
  res = BwenParL0C1VerifyResult{};
  res.err_code = L0C1_ERR_BAD_CERT;
  if (check_fn == nullptr) check_fn = &bwen_l0_card_check_bytes;

  if (prob_buf == nullptr || plen < L0C1_BWN1_HDR_BYTES ||
      forest.root_cert.size() < L0C1_HDR_WORDS * 8ULL ||
      (((uint64_t)prob_buf | plen) & 7ULL) != 0ULL ||
      (forest.root_cert.size() & 7ULL) != 0ULL) {
    res.err_code = L0C1_ERR_BAD_BUF;
    return 0ULL;
  }

  /* ---- PHASE 1 (1T): Verify Root Skeleton T_root via verified check_fn ---- */
  const u64 *rcw = reinterpret_cast<const u64 *>(forest.root_cert.data());
  const u64 rflags = rcw[3ULL];
  if ((rflags & L0C1_FLAG_SHARD_INIT) != 0ULL || (rflags & 0xFFFFFFFF00000080ULL) != 0ULL) {
    res.err_code = L0C1_ERR_BAD_CERT;
    return 0ULL;
  }
  const u64 n = l0c1_rd_u64(prob_buf, 16ULL);
  const u64 p = l0c1_rd_u64(prob_buf, 24ULL);
  const u64 pool_M = (rflags >> 8ULL) & 255ULL;
  const u64 r_max_depth = (rflags >> 16ULL) & 65535ULL;
  const bool r_has_obbt = (rflags & L0C1_FLAG_OBBT) != 0ULL;
  u64 r_need = l0c1_work_bytes(n, p, pool_M, r_max_depth);
  if (r_need == 0ULL) {
    res.err_code = L0C1_ERR_BAD_BUF;
    return 0ULL;
  }
  if (r_has_obbt) r_need += p * 8ULL;
  if ((rflags & L0C1_FLAG_NODE_PSD) != 0ULL) r_need += l0c1_psd_extra_bytes(n, p);

  std::vector<uint8_t> rwork(static_cast<size_t>(r_need + 64ULL), 0u);
  u64 rrc = check_fn(prob_buf, plen, forest.root_cert.data(),
                     static_cast<u64>(forest.root_cert.size()), rwork.data(), r_need);
  if (rrc != 1ULL) {
    res.err_code = l0c1_rd_u64(rwork.data(), 32ULL);
    if (res.err_code == L0C1_OK) res.err_code = L0C1_ERR_BAD_CERT;
    return 0ULL;
  }

  const u64 root_pool_len = l0c1_rd_u64(rwork.data(), 48ULL);
  const f64 root_min_D_lo = c0_bits_to_f64(l0c1_rd_u64(rwork.data(), 8ULL));
  const f64 root_best_P = c0_bits_to_f64(l0c1_rd_u64(rwork.data(), 16ULL));
  const u64 root_leaves = l0c1_rd_u64(rwork.data(), 40ULL);
  const f64 *root_pHi = reinterpret_cast<const f64 *>(rwork.data() + L0C1_OUT_HDR_BYTES);
  const f64 verified_cut_P =
      (root_pool_len == pool_M) ? root_pHi[pool_M - 1ULL] : root_best_P;

  if (forest.has_claimed_cutoff) {
    f64 claim_tol = 1e-12 * (1.0 + iv_abs(verified_cut_P));
    if (!iv_is_finite(forest.claimed_cutoff_P_hi) ||
        iv_abs(forest.claimed_cutoff_P_hi - verified_cut_P) > claim_tol) {
      res.err_code = L0C1_ERR_BAD_CERT;
      return 0ULL;
    }
  }

  std::vector<bwen_par_detail::DeferRecord> root_defers;
  if (!bwen_par_detail::extract_defers_from_cert(n, p, forest.root_cert, root_defers)) {
    res.err_code = L0C1_ERR_BAD_CERT;
    return 0ULL;
  }

  auto t_p1 = std::chrono::steady_clock::now();
  res.phase1_ms = bwen_par_detail::now_ms_since(t_all0);

  const uint64_t S = static_cast<uint64_t>(forest.shard_certs.size());
  if (S == 0ULL) {
    if (!root_defers.empty() || (rflags & L0C1_FLAG_SHARD_DEFER) != 0ULL) {
      res.err_code = L0C1_ERR_BAD_CERT;
      return 0ULL;
    }
    res.certified = 1ULL;
    res.err_code = L0C1_OK;
    res.min_D_lo = root_min_D_lo;
    res.best_P_hi = root_best_P;
    res.cutoff_P_hi = verified_cut_P;
    res.gap_hi = c0_bits_to_f64(l0c1_rd_u64(rwork.data(), 24ULL));
    res.pool_len = root_pool_len;
    res.pool_M = pool_M;
    res.total_leaves_checked = root_leaves;
    res.total_shards_verified = 0ULL;
    res.total_ms = res.phase1_ms;
    return 1ULL;
  }

  /* ---- PHASE 2 (W threads): Parallel Wavefront Verification of Shards {T_1..T_S} ---- */
  if (root_defers.empty()) {
    res.err_code = L0C1_ERR_BAD_CERT;
    return 0ULL;
  }

  const size_t pool_slice_bytes = static_cast<size_t>((pool_M + pool_M * p) * 8ULL);
  const uint8_t *root_pool_bytes = rwork.data() + L0C1_OUT_HDR_BYTES;

  std::mutex q_mu;
  std::condition_variable q_cv;
  std::deque<bwen_par_detail::DeferRecord> ready_q;
  std::vector<uint8_t> seen_defer(static_cast<size_t>(S + 1ULL), 0u);
  std::vector<uint8_t> verified_shard(static_cast<size_t>(S + 1ULL), 0u);
  uint64_t in_flight = 0ULL;
  bool any_fail = false;
  uint64_t first_err = L0C1_OK;
  f64 g_min_D_lo = root_min_D_lo;
  uint64_t g_leaves = root_leaves;
  uint64_t g_max_depth = 1ULL;

  for (auto &dr : root_defers) {
    if (dr.shard_id == 0ULL || dr.shard_id > S ||
        seen_defer[static_cast<size_t>(dr.shard_id)] != 0u) {
      res.err_code = L0C1_ERR_BAD_CERT;
      return 0ULL;
    }
    seen_defer[static_cast<size_t>(dr.shard_id)] = 1u;
    dr.depth = 1ULL;
    ready_q.push_back(std::move(dr));
  }

  const uint32_t W = std::max<uint32_t>(
      1u, std::min<uint32_t>(std::min<uint32_t>(num_threads, L0_PAR_MAX_WORKERS),
                             static_cast<uint32_t>(S)));
  const auto topo = bwen_par_detail::NumaTopology::detect();
  std::vector<double> worker_ms(W, 0.0);

  auto worker_fn = [&](uint32_t tid) {
    if (pin_threads && W > 1u) bwen_par_detail::pin_thread_cpu(topo.worker_cpu(tid, W));
    auto wt0 = std::chrono::steady_clock::now();
    std::vector<uint8_t> wbuf;
    std::vector<bwen_par_detail::DeferRecord> child_defers;

    while (true) {
      bwen_par_detail::DeferRecord task;
      {
        std::unique_lock<std::mutex> lk(q_mu);
        q_cv.wait(lk, [&]() { return any_fail || !ready_q.empty() || in_flight == 0ULL; });
        if (any_fail || (ready_q.empty() && in_flight == 0ULL)) break;
        task = std::move(ready_q.front());
        ready_q.pop_front();
        in_flight += 1ULL;
      }

      const auto &sb = forest.shard_certs[static_cast<size_t>(task.shard_id - 1ULL)];
      bool ok = bwen_par_detail::shard_header_matches_root(p, forest.root_cert, sb, task);
      u64 err = ok ? L0C1_OK : L0C1_ERR_BAD_CERT;
      f64 s_min_d = iv_pinf();
      u64 s_leaves = 0ULL;
      child_defers.clear();

      if (ok) {
        const u64 *scw = reinterpret_cast<const u64 *>(sb.data());
        const u64 sflags = scw[3ULL];
        const u64 s_md = (sflags >> 16ULL) & 65535ULL;
        u64 w_need = l0c1_work_bytes(n, p, pool_M, s_md);
        if (w_need == 0ULL) {
          ok = false;
          err = L0C1_ERR_BAD_BUF;
        } else {
          if ((sflags & L0C1_FLAG_OBBT) != 0ULL) w_need += p * 8ULL;
          if ((sflags & L0C1_FLAG_NODE_PSD) != 0ULL) w_need += l0c1_psd_extra_bytes(n, p);
          if (wbuf.size() < static_cast<size_t>(w_need + 64ULL)) {
            wbuf.resize(static_cast<size_t>(w_need + 64ULL), 0u);
          }
          u64 src = check_fn(prob_buf, plen, sb.data(), static_cast<u64>(sb.size()),
                             wbuf.data(), w_need);
          if (src != 1ULL) {
            ok = false;
            err = l0c1_rd_u64(wbuf.data(), 32ULL);
            if (err == L0C1_OK) err = L0C1_ERR_BAD_CERT;
          } else {
            /* Enforce L0C1ShardMatchesRoot on verified output P_final bytes verbatim! */
            if (l0c1_rd_u64(wbuf.data(), 48ULL) != root_pool_len ||
                std::memcmp(wbuf.data() + L0C1_OUT_HDR_BYTES, root_pool_bytes,
                            pool_slice_bytes) != 0) {
              ok = false;
              err = L0C1_ERR_BAD_CERT;
            } else {
              s_min_d = c0_bits_to_f64(l0c1_rd_u64(wbuf.data(), 8ULL));
              s_leaves = l0c1_rd_u64(wbuf.data(), 40ULL);
              if ((sflags & L0C1_FLAG_SHARD_DEFER) != 0ULL) {
                if (!bwen_par_detail::extract_defers_from_cert(n, p, sb, child_defers)) {
                  ok = false;
                  err = L0C1_ERR_BAD_CERT;
                }
              }
            }
          }
        }
      }

      {
        std::lock_guard<std::mutex> lk(q_mu);
        if (!ok) {
          if (!any_fail) {
            any_fail = true;
            first_err = err;
          }
        } else {
          verified_shard[static_cast<size_t>(task.shard_id)] = 1u;
          if (iv_is_finite(s_min_d) && s_min_d < g_min_D_lo) g_min_D_lo = s_min_d;
          g_leaves += s_leaves;
          if (task.depth > g_max_depth) g_max_depth = task.depth;
          for (auto &cdr : child_defers) {
            if (cdr.shard_id == 0ULL || cdr.shard_id > S ||
                seen_defer[static_cast<size_t>(cdr.shard_id)] != 0u) {
              if (!any_fail) {
                any_fail = true;
                first_err = L0C1_ERR_BAD_CERT;
              }
              break;
            }
            seen_defer[static_cast<size_t>(cdr.shard_id)] = 1u;
            cdr.depth = task.depth + 1ULL;
            ready_q.push_back(std::move(cdr));
          }
        }
        in_flight -= 1ULL;
        q_cv.notify_all();
      }
    }
    worker_ms[tid] = bwen_par_detail::now_ms_since(wt0);
  };

  if (W == 1u) {
    worker_fn(0u);
  } else {
    std::vector<std::thread> ths;
    ths.reserve(W);
    for (uint32_t t = 0u; t < W; ++t) ths.emplace_back(worker_fn, t);
    for (auto &th : ths) th.join();
  }

  res.phase2_ms = bwen_par_detail::now_ms_since(t_p1);
  res.total_ms = bwen_par_detail::now_ms_since(t_all0);
  double sum_w = 0.0, max_w = 0.0;
  for (double wm : worker_ms) {
    sum_w += wm;
    if (wm > max_w) max_w = wm;
  }
  res.max_worker_ms = max_w;
  res.mean_worker_ms = sum_w / static_cast<double>(W);

  if (any_fail) {
    res.err_code = first_err;
    return 0ULL;
  }
  uint64_t ver_cnt = 0ULL;
  for (uint64_t s = 1ULL; s <= S; ++s) {
    if (verified_shard[static_cast<size_t>(s)] != 1u ||
        seen_defer[static_cast<size_t>(s)] != 1u) {
      res.err_code = L0C1_ERR_BAD_CERT;
      return 0ULL;
    }
    ++ver_cnt;
  }
  f64 gap_hi = f64_sub_hi(root_best_P, g_min_D_lo);
  if (!iv_is_finite(g_min_D_lo) || !iv_is_finite(gap_hi)) {
    res.err_code = L0C1_ERR_DUAL_NONFIN;
    return 0ULL;
  }
  if (gap_hi < 0.0) gap_hi = 0.0;
  res.certified = 1ULL;
  res.err_code = L0C1_OK;
  res.min_D_lo = g_min_D_lo;
  res.best_P_hi = root_best_P;
  res.cutoff_P_hi = verified_cut_P;
  res.gap_hi = gap_hi;
  res.pool_len = root_pool_len;
  res.pool_M = pool_M;
  res.total_leaves_checked = g_leaves;
  res.total_shards_verified = ver_cnt;
  res.max_resplit_depth = g_max_depth;
  return 1ULL;
}


#endif /* LEANQBE_NUMOPT_BWEN_L0_CARD_PAR_VERIFY_H */
