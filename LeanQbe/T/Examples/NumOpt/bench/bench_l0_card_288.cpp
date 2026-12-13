#include "bwen_l0_card_fast.h"

#include <algorithm>
#include <chrono>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <map>
#include <set>
#include <sstream>
#include <string>
#include <vector>

struct TaskRow {
  std::string tier, ext, ds, tag, bwn1_path;
  u64 n, p, k_true, q_max, m_req;
  std::vector<u32> supp_true;
};

static std::vector<u32> parse_supp(const std::string &s) {
  std::vector<u32> out;
  std::stringstream ss(s);
  std::string item;
  while (std::getline(ss, item, ',')) {
    if (!item.empty()) out.push_back((u32)std::stoul(item));
  }
  return out;
}

static bool load_bwn1_patched(const std::string &path, std::vector<u8> &buf,
                              u64 &n_out, u64 &p_out) {
  std::ifstream f(path, std::ios::binary | std::ios::ate);
  if (!f.is_open()) return false;
  std::streamsize sz = f.tellg();
  if (sz < 64) return false;
  f.seekg(0, std::ios::beg);
  buf.resize((size_t)sz);
  if (!f.read((char *)buf.data(), sz)) return false;
  u64 n = bwen_rd_u64(buf.data(), 16ULL);
  u64 p = bwen_rd_u64(buf.data(), 24ULL);
  u64 expected = bwen_prob_bytes_size(n, p, 0ULL);
  if (buf.size() != expected) return false;
  /* Enforce exact competitor harness rho floor 1e-4 if any entry <= 0 */
  size_t rho_off = BWEN_WIRE_HDR_BYTES + (size_t)n * p * 8ULL +
                   (size_t)n * 8ULL + 2ULL * (size_t)p * 8ULL;
  f64 *rho = (f64 *)(buf.data() + rho_off);
  for (u64 j = 0; j < p; ++j) {
    if (!(rho[j] > 0.0)) rho[j] = 1e-4;
  }
  n_out = n;
  p_out = p;
  return true;
}

static void eval_f1(const std::vector<u32> &pred, const std::vector<u32> &truth,
                    int &tp_out, int &fp_out, f64 &f1_out) {
  std::set<u32> ts(truth.begin(), truth.end()), ps(pred.begin(), pred.end());
  int tp = 0;
  for (u32 v : ps) if (ts.count(v)) tp++;
  int fp = (int)ps.size() - tp;
  f64 prec = ps.empty() ? 0.0 : (f64)tp / (f64)ps.size();
  f64 rec = ts.empty() ? 0.0 : (f64)tp / (f64)ts.size();
  tp_out = tp;
  fp_out = fp;
  f1_out = (prec + rec > 0.0) ? (2.0 * prec * rec / (prec + rec)) : 0.0;
}

static std::vector<u8> make_cfg(f64 tol, u64 max_nodes, u64 flags, u64 k_val,
                                u64 m_val, u64 max_time_us) {
  std::vector<u8> cfg(L0_CARD_FAST_CFG_HDR, 0);
  bwen_wr_f64(cfg.data(), 0ULL, tol);
  bwen_wr_u64(cfg.data(), 8ULL, max_nodes);
  bwen_wr_u64(cfg.data(), 16ULL, flags);
  bwen_wr_u64(cfg.data(), 24ULL, k_val);
  bwen_wr_u64(cfg.data(), 32ULL, m_val);
  bwen_wr_u64(cfg.data(), 40ULL, max_time_us);
  bwen_wr_u64(cfg.data(), 48ULL, 0ULL);
  return cfg;
}

int main(int argc, char **argv) {
  if (argc < 3) {
    std::fprintf(stderr, "Usage: %s <tasks_288.tsv> <out.csv>\n", argv[0]);
    return 2;
  }
  std::ifstream tf(argv[1]);
  std::vector<TaskRow> tasks;
  std::string line;
  while (std::getline(tf, line)) {
    if (line.empty()) continue;
    std::stringstream ss(line);
    std::string f[11];
    for (int i = 0; i < 11; ++i) std::getline(ss, f[i], '\t');
    TaskRow tr;
    tr.tier = f[0]; tr.ext = f[1]; tr.ds = f[2]; tr.tag = f[3];
    tr.n = std::stoull(f[4]); tr.p = std::stoull(f[5]);
    tr.k_true = std::stoull(f[6]); tr.q_max = std::stoull(f[7]);
    tr.m_req = std::stoull(f[8]);
    tr.supp_true = parse_supp(f[9]);
    tr.bwn1_path = f[10];
    tasks.push_back(std::move(tr));
  }

  FILE *out = std::fopen(argv[2], "w");
  if (!out) return 1;
  std::fprintf(out, "suite_tier,ext,solver,dataset_id,tag,n,p,k_true,q_param,"
                    "m_req,m_found,nnz,obj,lb,rel_gap,solve_ms,nodes,tp,fp,f1,"
                    "status,pool_best_f1\n");

  std::map<std::string, std::vector<u8>> cache;
  std::vector<u8> work;
  const u64 timeout_us = 10000000ULL;
  const f64 tol_rel = 1e-4;
  const u64 flags = L0_CARD_FAST_FLAG_SCREEN | L0_CARD_FAST_FLAG_REL_TOL |
                    L0_CARD_FAST_FLAG_GRAM | L0_CARD_FAST_FLAG_STRONG;

  for (size_t ti = 0; ti < tasks.size(); ++ti) {
    const TaskRow &tr = tasks[ti];
    if (!cache.count(tr.bwn1_path)) {
      std::vector<u8> b;
      u64 bn = 0, bp = 0;
      if (!load_bwn1_patched(tr.bwn1_path, b, bn, bp)) {
        std::fprintf(stderr, "Failed load %s\n", tr.bwn1_path.c_str());
        return 1;
      }
      cache[tr.bwn1_path] = std::move(b);
    }
    const std::vector<u8> &pbuf = cache[tr.bwn1_path];

    if (tr.ext == "ext2_path") {
      u64 wb = bwen_l0_card_fast_path_work_bytes(tr.n, tr.p, tr.q_max);
      if (work.size() < wb) work.resize(wb, 0);
      auto cfg = make_cfg(tol_rel, 200000ULL, flags, tr.q_max, 1ULL, timeout_us);
      auto t0 = std::chrono::steady_clock::now();
      (void)bwen_l0_card_fast_path_bytes(pbuf.data(), pbuf.size(), cfg.data(),
                                    cfg.size(), work.data(), wb);
      f64 ms_tot = std::chrono::duration<f64, std::milli>(
                       std::chrono::steady_clock::now() - t0).count();
      u64 base = bwen_l0_card_fast_work_bytes(tr.n, tr.p, tr.q_max, 1ULL);
      u64 stride = L0_CARD_FAST_PATH_REC + tr.p * 8ULL;
      for (u64 q = 1; q <= tr.q_max; ++q) {
        const u8 *rec = work.data() + base + (q - 1ULL) * stride;
        u64 ok_q = bwen_rd_u64(rec, 0ULL);
        f64 lb = bwen_rd_f64(rec, 8ULL);
        f64 obj = bwen_rd_f64(rec, 16ULL);
        u64 nodes = bwen_rd_u64(rec, 40ULL);
        u64 nnz = bwen_rd_u64(rec, 48ULL);
        const f64 *beta = (const f64 *)(rec + L0_CARD_FAST_PATH_REC);
        std::vector<u32> pred;
        for (u64 j = 0; j < tr.p; ++j) if (beta[j] > 1e-12) pred.push_back((u32)j);
        int tp = 0, fp = 0; f64 f1 = 0.0;
        eval_f1(pred, tr.supp_true, tp, fp, f1);
        f64 rel_gap = (iv_is_finite(obj) && iv_is_finite(lb))
                          ? std::max(0.0, obj - lb) / std::max(1.0, std::abs(obj))
                          : 1.0;
        const char *st_s = (ok_q != 0ULL) ? "OPT" : "TIMEOUT";
        std::fprintf(out, "%s,%s,bwen_l0_card,%s,%s,%llu,%llu,%llu,%llu,1,1,"
                          "%llu,%.6f,%.6f,%.3e,%.3f,%llu,%d,%d,%.4f,%s,%.4f\n",
                     tr.tier.c_str(), tr.ext.c_str(), tr.ds.c_str(), tr.tag.c_str(),
                     (unsigned long long)tr.n, (unsigned long long)tr.p,
                     (unsigned long long)tr.k_true, (unsigned long long)q,
                     (unsigned long long)nnz, iv_is_finite(obj) ? obj : -1.0,
                     iv_is_finite(lb) ? lb : -1.0, rel_gap, ms_tot,
                     (unsigned long long)nodes, tp, fp, f1, st_s, f1);
      }
    } else {
      u64 wb = bwen_l0_card_fast_work_bytes(tr.n, tr.p, tr.q_max, tr.m_req);
      if (work.size() < wb) work.resize(wb, 0);
      auto cfg = make_cfg(tol_rel, 200000ULL, flags, tr.q_max, tr.m_req, timeout_us);
      auto t0 = std::chrono::steady_clock::now();
      u64 ok = bwen_l0_card_fast_solve_bytes(pbuf.data(), pbuf.size(), cfg.data(),
                                        cfg.size(), work.data(), wb);
      f64 ms = std::chrono::duration<f64, std::milli>(
                   std::chrono::steady_clock::now() - t0).count();
      f64 lb = bwen_rd_f64(work.data(), 8ULL);
      f64 obj = bwen_rd_f64(work.data(), 16ULL);
      u64 nodes = bwen_rd_u64(work.data(), 40ULL);
      u64 m_found = bwen_rd_u64(work.data(), 48ULL);
      const f64 *beta = (const f64 *)(work.data() + L0_CARD_FAST_OUT_HDR);
      const f64 *pool_P = beta + tr.p;
      const u64 *pool_nnz = (const u64 *)(pool_P + tr.m_req);
      const u32 *pool_supp = (const u32 *)(pool_nnz + tr.m_req);
      std::vector<u32> pred;
      for (u64 j = 0; j < tr.p; ++j) if (beta[j] > 1e-12) pred.push_back((u32)j);
      int tp = 0, fp = 0; f64 f1 = 0.0;
      eval_f1(pred, tr.supp_true, tp, fp, f1);
      f64 best_pool_f1 = f1;
      for (u64 m = 0; m < m_found; ++m) {
        std::vector<u32> ps(pool_supp + m * tr.q_max,
                            pool_supp + m * tr.q_max + pool_nnz[m]);
        int tpm = 0, fpm = 0; f64 f1m = 0.0;
        eval_f1(ps, tr.supp_true, tpm, fpm, f1m);
        if (f1m > best_pool_f1) best_pool_f1 = f1m;
      }
      f64 rel_gap = (iv_is_finite(obj) && iv_is_finite(lb))
                        ? std::max(0.0, obj - lb) / std::max(1.0, std::abs(obj))
                        : 1.0;
      u64 nnz0 = (m_found > 0ULL) ? pool_nnz[0] : (u64)pred.size();
      const char *st_s = (ok != 0ULL) ? "OPT" : "TIMEOUT";
      std::fprintf(out, "%s,%s,bwen_l0_card,%s,%s,%llu,%llu,%llu,%llu,%llu,%llu,"
                        "%llu,%.6f,%.6f,%.3e,%.3f,%llu,%d,%d,%.4f,%s,%.4f\n",
                   tr.tier.c_str(), tr.ext.c_str(), tr.ds.c_str(), tr.tag.c_str(),
                   (unsigned long long)tr.n, (unsigned long long)tr.p,
                   (unsigned long long)tr.k_true, (unsigned long long)tr.q_max,
                   (unsigned long long)tr.m_req, (unsigned long long)m_found,
                   (unsigned long long)nnz0, iv_is_finite(obj) ? obj : -1.0,
                   iv_is_finite(lb) ? lb : -1.0, rel_gap, ms,
                   (unsigned long long)nodes, tp, fp, f1, st_s, best_pool_f1);
    }
    if ((ti + 1) % 30 == 0 || ti + 1 == tasks.size()) {
      std::printf("Progress %zu/%zu: %s %s %s (latest done)\n",
                  ti + 1, tasks.size(), tr.ext.c_str(), tr.ds.c_str(), tr.tag.c_str());
      std::fflush(stdout);
    }
  }
  std::fclose(out);
  return 0;
}
