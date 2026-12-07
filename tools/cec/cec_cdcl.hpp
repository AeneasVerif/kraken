#pragma once
// Self-contained CDCL SAT solver with 2-watched literals, VSIDS, phase saving,
// Luby restarts, and exact resolution-DAG UNSAT-core clause marking.

#include <algorithm>
#include <cstdint>
#include <limits>
#include <vector>

namespace cec_tools {

enum class SatStatus : uint8_t { Unsat = 0, Sat = 1, Unknown = 2 };

class CdclSolver {
 public:
  explicit CdclSolver(uint32_t n_vars = 0) { init(n_vars); }

  void init(uint32_t n_vars) {
    nv_ = n_vars;
    n_orig_clauses_ = 0;
    ok_ = true;
    level0_confl_ = kNoClause;
    qhead_ = 0;
    var_inc_ = 1.0;
    clauses_.clear();
    lit_pool_.clear();
    dep_pool_.clear();
    if (watches_.size() < 2u * n_vars) {
      watches_.resize(2u * n_vars);
    }
    for (uint32_t i = 0; i < 2u * n_vars; ++i) {
      watches_[i].clear();
    }
    val_.assign(n_vars, -1);
    saved_phase_.assign(n_vars, 0);
    level_.assign(n_vars, 0);
    reason_.assign(n_vars, kNoClause);
    seen_.assign(n_vars, 0);
    activity_.assign(n_vars, 0.0);
    heap_pos_.assign(n_vars, -1);
    heap_.clear();
    trail_.clear();
    trail_lim_.clear();
    for (uint32_t v = 0; v < n_vars; ++v) {
      heap_push(v);
    }
  }

  void reserve_clauses(uint32_t n_clauses, uint32_t n_lits) {
    clauses_.reserve(n_clauses);
    lit_pool_.reserve(n_lits);
  }

  void set_orig_clause_boundary() { n_orig_clauses_ = static_cast<uint32_t>(clauses_.size()); }

  bool add_clause(std::vector<uint32_t> lits) {
    if (!ok_) return false;
    std::sort(lits.begin(), lits.end());
    size_t j = 0;
    for (size_t i = 0; i < lits.size(); ++i) {
      const uint32_t x = lits[i];
      if (j > 0 && lits[j - 1] == (x ^ 1u)) {
        return true;  // Tautology.
      }
      if (j == 0 || lits[j - 1] != x) {
        lits[j++] = x;
      }
    }
    lits.resize(j);
    if (lits.empty()) {
      ok_ = false;
      return false;
    }
    if (lits.size() == 1u) {
      const uint32_t l = lits[0];
      const uint32_t cid = add_clause_raw(lits.data(), 1u, false, nullptr, 0u);
      const int lv = lit_val(l);
      if (lv == 0) {
        ok_ = false;
        level0_confl_ = cid;
        return false;
      }
      if (lv < 0) {
        enqueue(l, cid);
      }
      return true;
    }
    const uint32_t l0 = lits[0];
    const uint32_t l1 = lits[1];
    const uint32_t cid =
        add_clause_raw(lits.data(), static_cast<uint32_t>(lits.size()), false, nullptr, 0u);
    watches_[l0].push_back({cid, l1});
    watches_[l1].push_back({cid, l0});
    return true;
  }

  // Fast-path 2-literal and 3-literal clause insertion (caller guarantees distinct vars).
  bool add_clause_2(uint32_t l0, uint32_t l1) {
    if (!ok_) return false;
    const uint32_t arr[2] = {l0, l1};
    const uint32_t cid = add_clause_raw(arr, 2u, false, nullptr, 0u);
    watches_[l0].push_back({cid, l1});
    watches_[l1].push_back({cid, l0});
    return true;
  }

  bool add_clause_3(uint32_t l0, uint32_t l1, uint32_t l2) {
    if (!ok_) return false;
    const uint32_t arr[3] = {l0, l1, l2};
    const uint32_t cid = add_clause_raw(arr, 3u, false, nullptr, 0u);
    watches_[l0].push_back({cid, l1});
    watches_[l1].push_back({cid, l0});
    return true;
  }

  SatStatus solve(uint64_t conflict_budget) {
    if (!ok_) return SatStatus::Unsat;
    set_orig_clause_boundary();

    const uint32_t confl0 = propagate();
    if (confl0 != kNoClause) {
      ok_ = false;
      level0_confl_ = confl0;
      return SatStatus::Unsat;
    }

    uint64_t conflicts = 0;
    uint32_t restart_idx = 0;
    uint64_t next_restart = 100ULL * luby(restart_idx);

    while (true) {
      const uint32_t confl = propagate();
      if (confl != kNoClause) {
        ++conflicts;
        if (decision_level() == 0) {
          ok_ = false;
          level0_confl_ = confl;
          return SatStatus::Unsat;
        }
        if (conflicts >= conflict_budget) {
          cancel_until(0);
          return SatStatus::Unknown;
        }
        uint32_t bt = 0;
        analyze(confl, learnt_, bt, cdeps_);
        cancel_until(bt);
        if (learnt_.size() == 1u) {
          const uint32_t l0 = learnt_[0];
          const uint32_t cid = add_clause_raw(
              learnt_.data(), 1u, true, cdeps_.data(), static_cast<uint32_t>(cdeps_.size()));
          enqueue(l0, cid);
        } else {
          const uint32_t l0 = learnt_[0];
          const uint32_t l1 = learnt_[1];
          const uint32_t cid = add_clause_raw(
              learnt_.data(), static_cast<uint32_t>(learnt_.size()), true,
              cdeps_.data(), static_cast<uint32_t>(cdeps_.size()));
          watches_[l0].push_back({cid, l1});
          watches_[l1].push_back({cid, l0});
          enqueue(l0, cid);
        }
        var_decay();
      } else {
        if (conflicts >= next_restart) {
          cancel_until(0);
          ++restart_idx;
          next_restart = conflicts + 100ULL * luby(restart_idx);
        }
        const uint32_t v = pick_branch_var();
        if (v == kNoVar) {
          return SatStatus::Sat;
        }
        new_decision_level();
        const uint32_t dec_lit = (v << 1) | static_cast<uint32_t>(saved_phase_[v] ? 0u : 1u);
        enqueue(dec_lit, kNoClause);
      }
    }
  }

  int8_t var_value(uint32_t v) const { return val_[v]; }

  // Mark original clauses (0 .. n_orig_clauses_ - 1) reachable in the resolution proof.
  std::vector<uint8_t> extract_unsat_core() const {
    std::vector<uint8_t> orig_used(n_orig_clauses_, 0);
    if (level0_confl_ == kNoClause) {
      std::fill(orig_used.begin(), orig_used.end(), 1);
      return orig_used;
    }
    std::vector<uint8_t> visited(clauses_.size(), 0);
    std::vector<uint32_t> stk;
    auto push_cid = [&](uint32_t cid) {
      if (cid != kNoClause && !visited[cid]) {
        visited[cid] = 1;
        stk.push_back(cid);
      }
    };
    push_cid(level0_confl_);
    while (!stk.empty()) {
      const uint32_t cid = stk.back();
      stk.pop_back();
      const Clause& cl = clauses_[cid];
      if (cid < n_orig_clauses_) {
        orig_used[cid] = 1;
        for (uint32_t i = 0; i < cl.lit_len; ++i) {
          const uint32_t v = lit_pool_[cl.lit_off + i] >> 1;
          if (level_[v] == 0 && reason_[v] != kNoClause) {
            push_cid(reason_[v]);
          }
        }
      } else {
        for (uint32_t i = 0; i < cl.dep_len; ++i) {
          push_cid(dep_pool_[cl.dep_off + i]);
        }
      }
    }
    return orig_used;
  }

 private:
  static constexpr uint32_t kNoClause = 0xFFFFFFFFu;
  static constexpr uint32_t kNoVar = 0xFFFFFFFFu;

  struct Clause {
    uint32_t lit_off = 0;
    uint32_t lit_len = 0;
    uint32_t dep_off = 0;
    uint32_t dep_len = 0;
    bool learnt = false;
  };
  struct Watch {
    uint32_t cref = 0;
    uint32_t blocker = 0;
  };

  uint32_t nv_ = 0;
  uint32_t n_orig_clauses_ = 0;
  bool ok_ = true;
  uint32_t level0_confl_ = kNoClause;
  uint32_t qhead_ = 0;
  double var_inc_ = 1.0;

  std::vector<Clause> clauses_;
  std::vector<uint32_t> lit_pool_;
  std::vector<uint32_t> dep_pool_;
  std::vector<std::vector<Watch>> watches_;
  std::vector<int8_t> val_;
  std::vector<int8_t> saved_phase_;
  std::vector<uint32_t> level_;
  std::vector<uint32_t> reason_;
  std::vector<uint8_t> seen_;
  std::vector<double> activity_;
  std::vector<int32_t> heap_pos_;
  std::vector<uint32_t> heap_;
  std::vector<uint32_t> trail_;
  std::vector<uint32_t> trail_lim_;
  std::vector<uint32_t> learnt_;
  std::vector<uint32_t> cdeps_;
  std::vector<uint32_t> to_clear_;

  uint32_t decision_level() const { return static_cast<uint32_t>(trail_lim_.size()); }

  int lit_val(uint32_t l) const {
    const int8_t v = val_[l >> 1];
    return v < 0 ? -1 : (static_cast<int>(v) ^ static_cast<int>(l & 1u));
  }

  uint32_t add_clause_raw(const uint32_t* lits, uint32_t lit_len, bool learnt,
                          const uint32_t* deps, uint32_t dep_len) {
    const uint32_t cid = static_cast<uint32_t>(clauses_.size());
    const uint32_t loff = static_cast<uint32_t>(lit_pool_.size());
    lit_pool_.insert(lit_pool_.end(), lits, lits + lit_len);
    const uint32_t doff = static_cast<uint32_t>(dep_pool_.size());
    if (dep_len > 0) {
      dep_pool_.insert(dep_pool_.end(), deps, deps + dep_len);
    }
    clauses_.push_back({loff, lit_len, doff, dep_len, learnt});
    return cid;
  }

  void new_decision_level() { trail_lim_.push_back(static_cast<uint32_t>(trail_.size())); }

  void enqueue(uint32_t lit, uint32_t r) {
    const uint32_t v = lit >> 1;
    val_[v] = static_cast<int8_t>((lit & 1u) ^ 1u);
    saved_phase_[v] = val_[v];
    level_[v] = decision_level();
    reason_[v] = r;
    trail_.push_back(lit);
  }

  void cancel_until(uint32_t target_lvl) {
    if (decision_level() <= target_lvl) return;
    const uint32_t cut = trail_lim_[target_lvl];
    for (uint32_t i = static_cast<uint32_t>(trail_.size()); i-- > cut;) {
      const uint32_t v = trail_[i] >> 1;
      val_[v] = -1;
      reason_[v] = kNoClause;
      heap_push(v);
    }
    trail_.resize(cut);
    trail_lim_.resize(target_lvl);
    qhead_ = cut;
  }

  void heap_swap(uint32_t i, uint32_t j) {
    std::swap(heap_[i], heap_[j]);
    heap_pos_[heap_[i]] = static_cast<int32_t>(i);
    heap_pos_[heap_[j]] = static_cast<int32_t>(j);
  }

  void heap_up(uint32_t i) {
    while (i > 0) {
      const uint32_t p = (i - 1u) >> 1;
      if (activity_[heap_[i]] <= activity_[heap_[p]]) break;
      heap_swap(i, p);
      i = p;
    }
  }

  void heap_down(uint32_t i) {
    const uint32_t n = static_cast<uint32_t>(heap_.size());
    while (true) {
      const uint32_t l = (i << 1) + 1u;
      const uint32_t r = l + 1u;
      uint32_t best = i;
      if (l < n && activity_[heap_[l]] > activity_[heap_[best]]) best = l;
      if (r < n && activity_[heap_[r]] > activity_[heap_[best]]) best = r;
      if (best == i) break;
      heap_swap(i, best);
      i = best;
    }
  }

  void heap_push(uint32_t v) {
    if (heap_pos_[v] >= 0) return;
    const uint32_t idx = static_cast<uint32_t>(heap_.size());
    heap_.push_back(v);
    heap_pos_[v] = static_cast<int32_t>(idx);
    heap_up(idx);
  }

  uint32_t pick_branch_var() {
    while (!heap_.empty()) {
      const uint32_t v = heap_[0];
      const uint32_t last = heap_.back();
      heap_.pop_back();
      heap_pos_[v] = -1;
      if (!heap_.empty()) {
        heap_[0] = last;
        heap_pos_[last] = 0;
        heap_down(0);
      }
      if (val_[v] < 0) return v;
    }
    return kNoVar;
  }

  void var_bump(uint32_t v) {
    activity_[v] += var_inc_;
    if (activity_[v] > 1e100) {
      for (double& a : activity_) a *= 1e-100;
      var_inc_ *= 1e-100;
    }
    if (heap_pos_[v] >= 0) {
      heap_up(static_cast<uint32_t>(heap_pos_[v]));
    }
  }

  void var_decay() { var_inc_ *= (1.0 / 0.95); }

  static uint64_t luby(uint32_t x) {
    uint64_t size = 1;
    uint32_t seq = 0;
    while (size < static_cast<uint64_t>(x) + 1ULL) {
      size = 2ULL * size + 1ULL;
      ++seq;
    }
    while (size - 1ULL != x) {
      size = (size - 1ULL) >> 1;
      --seq;
      x = x % static_cast<uint32_t>(size);
    }
    return 1ULL << seq;
  }

  uint32_t propagate() {
    while (qhead_ < trail_.size()) {
      const uint32_t p = trail_[qhead_++];
      const uint32_t fp = p ^ 1u;
      auto& ws = watches_[fp];
      size_t i = 0;
      size_t j = 0;
      while (i < ws.size()) {
        const Watch w = ws[i++];
        if (lit_val(w.blocker) == 1) {
          ws[j++] = w;
          continue;
        }
        const Clause& cl = clauses_[w.cref];
        uint32_t* lits = &lit_pool_[cl.lit_off];
        const uint32_t lit_len = cl.lit_len;
        if (lits[0] == fp) {
          std::swap(lits[0], lits[1]);
        }
        const uint32_t first = lits[0];
        if (lit_val(first) == 1) {
          ws[j++] = {w.cref, first};
          continue;
        }
        bool found = false;
        for (uint32_t k = 2; k < lit_len; ++k) {
          if (lit_val(lits[k]) != 0) {
            lits[1] = lits[k];
            lits[k] = fp;
            watches_[lits[1]].push_back({w.cref, first});
            found = true;
            break;
          }
        }
        if (found) continue;
        ws[j++] = w;
        if (lit_val(first) == 0) {
          while (i < ws.size()) ws[j++] = ws[i++];
          ws.resize(j);
          qhead_ = static_cast<uint32_t>(trail_.size());
          return w.cref;
        }
        enqueue(first, w.cref);
      }
      ws.resize(j);
    }
    return kNoClause;
  }

  void analyze(uint32_t confl_cid, std::vector<uint32_t>& out_learnt,
               uint32_t& out_bt, std::vector<uint32_t>& out_deps) {
    out_learnt.clear();
    out_learnt.push_back(0u);
    out_deps.clear();
    to_clear_.clear();
    int path_c = 0;
    uint32_t p = kNoVar;
    int index = static_cast<int>(trail_.size()) - 1;
    const uint32_t dl = decision_level();

    do {
      out_deps.push_back(confl_cid);
      const Clause& cl = clauses_[confl_cid];
      const uint32_t* lits = &lit_pool_[cl.lit_off];
      const uint32_t lit_len = cl.lit_len;
      const uint32_t start = (p == kNoVar) ? 0u : 1u;
      for (uint32_t i = start; i < lit_len; ++i) {
        const uint32_t q = lits[i];
        const uint32_t v = q >> 1;
        if (!seen_[v]) {
          seen_[v] = 1;
          to_clear_.push_back(v);
          if (level_[v] > 0) {
            var_bump(v);
            if (level_[v] >= dl) {
              ++path_c;
            } else {
              out_learnt.push_back(q);
            }
          } else if (reason_[v] != kNoClause) {
            out_deps.push_back(reason_[v]);
          }
        }
      }
      while (!seen_[trail_[index] >> 1]) {
        --index;
      }
      p = trail_[index--];
      confl_cid = reason_[p >> 1];
      --path_c;
    } while (path_c > 0);

    out_learnt[0] = p ^ 1u;
    for (uint32_t v : to_clear_) seen_[v] = 0;

    if (out_learnt.size() == 1u) {
      out_bt = 0;
    } else {
      size_t max_i = 1;
      for (size_t i = 2; i < out_learnt.size(); ++i) {
        if (level_[out_learnt[i] >> 1] > level_[out_learnt[max_i] >> 1]) {
          max_i = i;
        }
      }
      std::swap(out_learnt[1], out_learnt[max_i]);
      out_bt = level_[out_learnt[1] >> 1];
    }
  }
};

}  // namespace cec_tools
