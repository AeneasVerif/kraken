#include "art_emit.hpp"

#include <algorithm>
#include <array>
#include <cstdint>
#include <limits>
#include <optional>
#include <span>
#include <utility>
#include <vector>

namespace arisca {
namespace {

inline constexpr std::size_t kSimWords = 4;
using Sig = std::array<uint64_t, kSimWords>;

inline constexpr std::array<uint64_t, 6> kMask6 = {
    0xAAAAAAAAAAAAAAAAULL,
    0xCCCCCCCCCCCCCCCCULL,
    0xF0F0F0F0F0F0F0F0ULL,
    0xFF00FF00FF00FF00ULL,
    0xFFFF0000FFFF0000ULL,
    0xFFFFFFFF00000000ULL,
};

[[nodiscard]] constexpr Sig sig_not(const Sig& s) noexcept {
  return {~s[0], ~s[1], ~s[2], ~s[3]};
}

[[nodiscard]] constexpr uint64_t full_mask(std::size_t nl) noexcept {
  if (nl >= 6U) {
    return ~0ULL;
  }
  return (1ULL << (1U << static_cast<unsigned>(nl))) - 1ULL;
}

[[nodiscard]] constexpr std::optional<std::size_t> checked_mul_size(
    std::size_t a,
    std::size_t b) noexcept {
  if (a != 0U && b > std::numeric_limits<std::size_t>::max() / a) {
    return std::nullopt;
  }
  return a * b;
}

struct TtMemo {
  std::span<const LeafVal> leaves;
  std::span<const uint32_t> mn;
  std::span<const uint64_t> mv;
};

[[nodiscard]] std::optional<uint64_t> ttsim_lookup(
    uint32_t target,
    const TtMemo& memo) noexcept {
  for (const LeafVal& lv : memo.leaves) {
    if (lv.node == target) {
      return lv.mask;
    }
  }
  if (target == 0U) {
    return 0ULL;
  }
  for (std::size_t j = 0; j < memo.mn.size(); ++j) {
    if (memo.mn[j] == target) {
      return memo.mv[j];
    }
  }
  return std::nullopt;
}

struct AigCut {
  std::array<uint32_t, 6> ids{};
  uint8_t len{0};

  [[nodiscard]] std::span<const uint32_t> as_span() const noexcept ARISCA_LIFETIMEBOUND {
    return std::span<const uint32_t>{ids}.first(static_cast<std::size_t>(len));
  }

  [[nodiscard]] bool operator==(const AigCut& o) const noexcept {
    if (len != o.len) {
      return false;
    }
    for (std::size_t i = 0; i < static_cast<std::size_t>(len); ++i) {
      if (ids[i] != o.ids[i]) {
        return false;
      }
    }
    return true;
  }

  [[nodiscard]] bool operator<(const AigCut& o) const noexcept {
    if (len != o.len) {
      return len < o.len;
    }
    for (std::size_t i = 0; i < static_cast<std::size_t>(len); ++i) {
      if (ids[i] != o.ids[i]) {
        return ids[i] < o.ids[i];
      }
    }
    return false;
  }
};

class LazyCuts {
 public:
  LazyCuts(std::size_t k, std::size_t limit, std::size_t maxvar)
      : k_(k), limit_(limit), off_(maxvar + 1U, AR_NONE), len_(maxvar + 1U, 0U) {}

  struct MergeNodeReq {
    uint32_t n{0};
    uint32_t a{0};
    uint32_t b{0};
    std::vector<AigCut>& res;
  };

  ARISCA_NOINLINE void merge_node(const MergeNodeReq& mr) {
    mr.res.clear();
    const std::size_t oa = static_cast<std::size_t>(off_[mr.a]);
    const std::size_t la = static_cast<std::size_t>(len_[mr.a]);
    const std::size_t ob = static_cast<std::size_t>(off_[mr.b]);
    const std::size_t lb = static_cast<std::size_t>(len_[mr.b]);
    for (std::size_t ia = 0; ia < la; ++ia) {
      const AigCut& x = pool_[oa + ia];
      for (std::size_t ib = 0; ib < lb; ++ib) {
        const AigCut& y = pool_[ob + ib];
        AigCut m{};
        std::size_t i = 0;
        std::size_t j = 0;
        std::size_t mk = 0;
        bool overflow = false;
        while (i < x.len || j < y.len) {
          uint32_t v = 0;
          if (j >= y.len) {
            v = x.ids[i++];
          } else if (i >= x.len) {
            v = y.ids[j++];
          } else if (x.ids[i] < y.ids[j]) {
            v = x.ids[i++];
          } else if (x.ids[i] > y.ids[j]) {
            v = y.ids[j++];
          } else {
            v = x.ids[i++];
            ++j;
          }
          if (mk >= k_ || mk >= 6U) {
            overflow = true;
            break;
          }
          m.ids[mk++] = v;
        }
        if (!overflow) {
          m.len = static_cast<uint8_t>(mk);
          mr.res.push_back(m);
        }
      }
    }
    std::sort(mr.res.begin(), mr.res.end());
    mr.res.erase(std::unique(mr.res.begin(), mr.res.end()), mr.res.end());
    const std::size_t trunc_lim = limit_ > 0U ? limit_ - 1U : 0U;
    if (mr.res.size() > trunc_lim) {
      mr.res.resize(trunc_lim);
    }
    const uint32_t base = static_cast<uint32_t>(pool_.size());
    AigCut self_cut{};
    self_cut.ids[0] = mr.n;
    self_cut.len = 1U;
    pool_.push_back(self_cut);
    for (const AigCut& c : mr.res) {
      pool_.push_back(c);
    }
    off_[mr.n] = base;
    len_[mr.n] = static_cast<uint32_t>(mr.res.size() + 1U);
  }

  [[nodiscard]] ARISCA_NOINLINE std::span<const AigCut> get(const RawAig& aig, uint32_t root)
      ARISCA_LIFETIMEBOUND {
    struct Frame {
      uint32_t node{0};
      bool expanded{false};
    };
    std::vector<Frame> stack;
    std::vector<AigCut> res;
    stack.push_back(Frame{root, false});

    while (!stack.empty()) {
      const Frame top = stack.back();
      stack.pop_back();
      const uint32_t n = top.node;

      if (off_[n] != AR_NONE) {
        continue;
      }
      if (n == 0U) {
        off_[0U] = static_cast<uint32_t>(pool_.size());
        len_[0U] = 1U;
        pool_.push_back(AigCut{});
        continue;
      }
      if (n <= aig.n_in) {
        off_[n] = static_cast<uint32_t>(pool_.size());
        len_[n] = 1U;
        AigCut c{};
        c.ids[0] = n;
        c.len = 1U;
        pool_.push_back(c);
        continue;
      }
      const std::size_t idx = static_cast<std::size_t>(n - aig.n_in - 1U);
      const AndGate& gate = aig.ands[idx];
      const uint32_t a = gate.rhs0 >> 1U;
      const uint32_t b = gate.rhs1 >> 1U;

      if (!top.expanded) {
        stack.push_back(Frame{n, true});
        stack.push_back(Frame{a, false});
        stack.push_back(Frame{b, false});
        continue;
      }

      merge_node(MergeNodeReq{n, a, b, res});
    }

    return std::span<const AigCut>{pool_}.subspan(
        static_cast<std::size_t>(off_[root]),
        static_cast<std::size_t>(len_[root]));
  }

 private:
  std::size_t k_{6};
  std::size_t limit_{160};
  std::vector<uint32_t> off_;
  std::vector<uint32_t> len_;
  std::vector<AigCut> pool_;
};

struct LazyCutPair {
  LazyCuts c4;
  std::optional<LazyCuts> c6;
};

class SigMap {
 public:
  void init(std::size_t max_entries) {
    std::size_t cap = 64U;
    while (cap < max_entries * 2U) {
      cap <<= 1U;
    }
    buckets_.assign(cap, AR_NONE);
    keys_.clear();
    heads_.clear();
    tails_.clear();
    lits_.clear();
    nexts_.clear();
    keys_.reserve(max_entries);
    heads_.reserve(max_entries);
    tails_.reserve(max_entries);
    lits_.reserve(max_entries);
    nexts_.reserve(max_entries);
  }

  void push(const Sig& key, uint32_t lit) {
    const std::size_t mask = buckets_.size() - 1U;
    std::size_t slot = hash_sig(key) & mask;
    while (buckets_[slot] != AR_NONE) {
      const uint32_t gi = buckets_[slot];
      if (keys_[gi] == key) {
        const uint32_t li = static_cast<uint32_t>(lits_.size());
        lits_.push_back(lit);
        nexts_.push_back(AR_NONE);
        nexts_[tails_[gi]] = li;
        tails_[gi] = li;
        return;
      }
      slot = (slot + 1U) & mask;
    }
    const uint32_t gi = static_cast<uint32_t>(keys_.size());
    const uint32_t li = static_cast<uint32_t>(lits_.size());
    keys_.push_back(key);
    heads_.push_back(li);
    tails_.push_back(li);
    lits_.push_back(lit);
    nexts_.push_back(AR_NONE);
    buckets_[slot] = gi;
  }

  void append_matching(const Sig& key, uint32_t neg, std::vector<uint32_t>& out) const {
    if (buckets_.empty()) {
      return;
    }
    const std::size_t mask = buckets_.size() - 1U;
    std::size_t slot = hash_sig(key) & mask;
    while (buckets_[slot] != AR_NONE) {
      const uint32_t gi = buckets_[slot];
      if (keys_[gi] == key) {
        for (uint32_t cur = heads_[gi]; cur != AR_NONE; cur = nexts_[cur]) {
          out.push_back(lits_[cur] ^ neg);
        }
        return;
      }
      slot = (slot + 1U) & mask;
    }
  }

 private:
  [[nodiscard]] static std::size_t hash_sig(const Sig& s) noexcept {
    uint64_t h = s[0] ^ (s[1] * 0x9E3779B97F4A7C15ULL) ^
                 (s[2] * 0xBF58476D1CE4E5B9ULL) ^ (s[3] * 0x94D049BB133111EBULL);
    h ^= h >> 30U;
    h *= 0xBF58476D1CE4E5B9ULL;
    return static_cast<std::size_t>(h ^ (h >> 31U));
  }

  std::vector<uint32_t> buckets_;
  std::vector<Sig> keys_;
  std::vector<uint32_t> heads_;
  std::vector<uint32_t> tails_;
  std::vector<uint32_t> lits_;
  std::vector<uint32_t> nexts_;
};

struct GateBindResult {
  std::array<uint32_t, 2> chosen{AR_NONE, AR_NONE};
  std::array<uint32_t, 6> expl_lits{};
  uint8_t expl_len{0};
};

struct TryGateReq {
  const RawAig& aig;
  const Node& node;
  std::span<const uint32_t> inb;
  std::array<std::span<const uint32_t>, 2> cands{};
  std::size_t nout{0};
  std::optional<AigCut> hint_cut{std::nullopt};
};

struct ExpectedTtReq {
  Gate gate{Gate::And};
  std::array<bool, 3> negs{};
  std::size_t nout{0};
  std::span<const uint64_t> tin;
  std::size_t npts{0};
};

[[nodiscard]] ARISCA_NOINLINE std::array<uint64_t, 2> eval_expected_tt(
    const ExpectedTtReq& er) {
  std::array<uint64_t, 2> e{0ULL, 0ULL};
  std::array<bool, 3> v{false, false, false};
  for (std::size_t t = 0; t < er.npts; ++t) {
    for (std::size_t j = 0; j < er.tin.size(); ++j) {
      v[j] = (((er.tin[j] >> t) & 1ULL) == 1ULL) ^ er.negs[j];
    }
    const auto outs = gate_eval(er.gate, std::span<const bool>(v).first(er.tin.size()));
    for (std::size_t oi = 0; oi < er.nout; ++oi) {
      if (outs[oi]) {
        e[oi] |= (1ULL << t);
      }
    }
  }
  return e;
}

struct PickReq {
  const RawAig& aig;
  std::array<std::span<const uint32_t>, 2> cands{};
  std::size_t nout{0};
  std::span<const LeafVal> leaves;
  uint64_t full{0};
  std::array<uint64_t, 2> exp{0ULL, 0ULL};
};

[[nodiscard]] ARISCA_NOINLINE bool pick_gate_outputs(
    const PickReq& pr,
    std::array<uint32_t, 2>& out) {
  out = {AR_NONE, AR_NONE};
  for (std::size_t oi = 0; oi < pr.nout; ++oi) {
    for (uint32_t c : pr.cands[oi]) {
      const TtSimReq sreq{pr.aig, c, pr.leaves, pr.full};
      const auto sim = ar_ttsim_exact(sreq);
      if (sim.has_value() && *sim == pr.exp[oi]) {
        out[oi] = c;
        break;
      }
    }
    if (out[oi] == AR_NONE) {
      return false;
    }
  }
  return true;
}

[[nodiscard]] ARISCA_NOINLINE std::optional<GateBindResult> try_gate_default(
    const TryGateReq& req) {
  const Node& node = req.node;
  const auto inb = req.inb;
  const std::size_t k = inb.size();
  const auto node_inputs = node.inputs();
  std::array<bool, 3> negs{};
  for (std::size_t j = 0U; j < node_inputs.size(); ++j) {
    negs[j] = node_inputs[j].negative();
  }
  const uint64_t full = full_mask(k);
  std::array<LeafVal, 3> leaves{};
  for (std::size_t j = 0; j < k; ++j) {
    const uint32_t n = inb[j] >> 1U;
    for (std::size_t prev = 0; prev < j; ++prev) {
      if (leaves[prev].node == n) {
        return std::nullopt;
      }
    }
    const uint64_t m = kMask6[j] & full;
    leaves[j] = LeafVal{n, (inb[j] & 1U) == 1U ? ((~m) & full) : m};
  }
  std::array<uint64_t, 3> tin{};
  for (std::size_t j = 0; j < k; ++j) {
    tin[j] = kMask6[j] & full;
  }
  const ExpectedTtReq er{
      node.gate(),
      negs,
      req.nout,
      std::span<const uint64_t>{tin}.first(k),
      std::size_t{1} << k,
  };
  const auto exp = eval_expected_tt(er);
  const PickReq pr{
      req.aig,
      req.cands,
      req.nout,
      std::span<const LeafVal>{leaves}.first(k),
      full,
      exp,
  };
  GateBindResult res{};
  if (pick_gate_outputs(pr, res.chosen)) {
    return res;
  }
  return std::nullopt;
}

[[nodiscard]] ARISCA_NOINLINE std::vector<AigCut> collect_trial_cuts(
    const TryGateReq& req,
    LazyCuts& lazy) {
  const RawAig& aig = req.aig;
  const auto inb = req.inb;
  std::vector<AigCut> trial_cuts;
  {
    std::array<uint32_t, 3> in_cut{};
    std::size_t in_len = 0U;
    for (uint32_t b : inb) {
      const uint32_t nd = b >> 1U;
      if (nd != 0U) {
        in_cut[in_len++] = nd;
      }
    }
    const auto cut_span = std::span<uint32_t>{in_cut}.first(in_len);
    std::sort(cut_span.begin(), cut_span.end());
    in_len = static_cast<std::size_t>(
        std::unique(cut_span.begin(), cut_span.end()) - cut_span.begin());
    if (in_len > 0U && in_len <= 6U) {
      AigCut c{};
      c.len = static_cast<uint8_t>(in_len);
      for (std::size_t j = 0; j < in_len; ++j) {
        c.ids[j] = in_cut[j];
      }
      trial_cuts.push_back(c);
    } else if (in_len == 0U && aig.maxvar() >= 1U) {
      AigCut c{};
      c.ids[0] = 1U;
      c.len = 1U;
      trial_cuts.push_back(c);
    }
  }
  if (inb.size() == 3U) {
    for (std::size_t j = 0U; j < 3U; ++j) {
      const uint32_t nd_j = inb[j] >> 1U;
      if (nd_j <= aig.n_in) {
        continue;
      }
      for (const AigCut& sc : lazy.get(aig, nd_j)) {
        if (sc.len != 2U) {
          continue;
        }
        std::array<uint32_t, 4> merged{};
        merged[0] = sc.ids[0];
        merged[1] = sc.ids[1];
        std::size_t mlen = 2U;
        for (std::size_t k = 0U; k < 3U; ++k) {
          if (k != j && (inb[k] >> 1U) != 0U) {
            merged[mlen++] = inb[k] >> 1U;
          }
        }
        const auto mspan = std::span<uint32_t>{merged}.first(mlen);
        std::sort(mspan.begin(), mspan.end());
        mlen = static_cast<std::size_t>(
            std::unique(mspan.begin(), mspan.end()) - mspan.begin());
        if (mlen > 0U && mlen <= 6U) {
          AigCut mc{};
          mc.len = static_cast<uint8_t>(mlen);
          for (std::size_t mi = 0U; mi < mlen; ++mi) {
            mc.ids[mi] = merged[mi];
          }
          trial_cuts.push_back(mc);
        }
      }
    }
  }
  for (std::size_t oi = 0; oi < req.nout; ++oi) {
    for (uint32_t c : req.cands[oi]) {
      for (const AigCut& cut : lazy.get(aig, c >> 1U)) {
        if (cut.len != 0U) {
          trial_cuts.push_back(cut);
        }
      }
    }
  }
  std::sort(trial_cuts.begin(), trial_cuts.end());
  trial_cuts.erase(std::unique(trial_cuts.begin(), trial_cuts.end()), trial_cuts.end());
  return trial_cuts;
}

[[nodiscard]] ARISCA_NOINLINE std::optional<GateBindResult> try_explicit_cut(
    const TryGateReq& req,
    const std::array<bool, 3>& negs,
    const AigCut& cut) {
  const RawAig& aig = req.aig;
  const Node& node = req.node;
  const auto inb = req.inb;
  const std::size_t k = inb.size();
  const std::size_t nl = static_cast<std::size_t>(cut.len);
  if (nl == 0U || nl > 6U) {
    return std::nullopt;
  }
  const uint64_t full = full_mask(nl);
  std::array<LeafVal, 6> leaves{};
  for (std::size_t j = 0; j < nl; ++j) {
    leaves[j] = LeafVal{cut.ids[j], kMask6[j] & full};
  }
  const auto leaf_span = std::span<const LeafVal>{leaves}.first(nl);
  std::array<uint64_t, 3> tin{};
  for (std::size_t j = 0; j < k; ++j) {
    const TtSimReq sreq{aig, inb[j], leaf_span, full};
    const auto t = ar_ttsim_exact(sreq);
    if (!t.has_value()) {
      return std::nullopt;
    }
    tin[j] = *t;
  }
  const ExpectedTtReq er{
      node.gate(),
      negs,
      req.nout,
      std::span<const uint64_t>{tin}.first(k),
      std::size_t{1} << nl,
  };
  const auto exp = eval_expected_tt(er);
  const PickReq pr{aig, req.cands, req.nout, leaf_span, full, exp};
  GateBindResult res{};
  if (pick_gate_outputs(pr, res.chosen)) {
    res.expl_len = static_cast<uint8_t>(nl);
    for (std::size_t j = 0; j < nl; ++j) {
      res.expl_lits[j] = 2U * cut.ids[j];
    }
    return res;
  }
  return std::nullopt;
}

[[nodiscard]] ARISCA_NOINLINE std::optional<GateBindResult> try_gate_explicit(
    const TryGateReq& req,
    LazyCuts& lazy) {
  const auto node_inputs = req.node.inputs();
  std::array<bool, 3> negs{};
  for (std::size_t j = 0U; j < node_inputs.size(); ++j) {
    negs[j] = node_inputs[j].negative();
  }
  if (req.hint_cut.has_value()) {
    if (auto res = try_explicit_cut(req, negs, *req.hint_cut); res.has_value()) {
      return res;
    }
  }
  const std::vector<AigCut> trial_cuts = collect_trial_cuts(req, lazy);
  for (const AigCut& cut : trial_cuts) {
    if (auto res = try_explicit_cut(req, negs, cut); res.has_value()) {
      return res;
    }
  }
  return std::nullopt;
}

[[nodiscard]] ARISCA_NOINLINE std::optional<GateBindResult> try_gate(
    const TryGateReq& req,
    LazyCutPair& cuts) {
  if (auto res = try_gate_default(req); res.has_value()) {
    return res;
  }
  if (auto res = try_gate_explicit(req, cuts.c4); res.has_value()) {
    return res;
  }
  if (!cuts.c6.has_value()) {
    cuts.c6.emplace(6U, 160U, static_cast<std::size_t>(req.aig.maxvar()));
  }
  return try_gate_explicit(req, *cuts.c6);
}

[[nodiscard]] Sig lsig(std::span<const Sig> asig, uint32_t l) noexcept {
  const Sig& x = asig[static_cast<std::size_t>(l >> 1U)];
  return (l & 1U) == 1U ? sig_not(x) : x;
}

}  // namespace

std::optional<uint64_t> ar_ttsim_exact(const TtSimReq& req) {
  const RawAig& aig = req.aig;
  const uint32_t lit = req.lit;
  const auto leaves = req.leaves;
  const uint64_t all = req.all;
  std::array<uint32_t, AR_TT_STK> sn{};
  std::array<uint8_t, AR_TT_STK> sph{};
  std::array<uint32_t, AR_TT_MAX_AND> mn{};
  std::array<uint64_t, AR_TT_MAX_AND> mv{};

  std::size_t sp = 1;
  std::size_t nm = 0;
  std::size_t nexp = 0;
  sn[0] = lit >> 1U;
  sph[0] = 0;

  const uint32_t m_max = aig.maxvar();

  while (sp > 0U) {
    const uint32_t nd = sn[sp - 1U];
    bool known = false;
    for (const LeafVal& lv : leaves) {
      if (lv.node == nd) {
        known = true;
        break;
      }
    }
    if (!known && nd == 0U) {
      known = true;
    }
    if (!known) {
      for (std::size_t j = 0; j < nm; ++j) {
        if (mn[j] == nd) {
          known = true;
          break;
        }
      }
    }
    if (known) {
      --sp;
      continue;
    }
    if (nd <= aig.n_in || nd > m_max) {
      return std::nullopt;
    }
    const std::size_t idx = static_cast<std::size_t>(nd - aig.n_in - 1U);
    const uint32_t a = aig.ands[idx].rhs0;
    const uint32_t b = aig.ands[idx].rhs1;
    if (sph[sp - 1U] == 0U) {
      sph[sp - 1U] = 1U;
      ++nexp;
      if (nexp > AR_TT_MAX_AND || sp + 2U > AR_TT_STK) {
        return std::nullopt;
      }
      sn[sp] = a >> 1U;
      sph[sp] = 0U;
      ++sp;
      sn[sp] = b >> 1U;
      sph[sp] = 0U;
      ++sp;
    } else {
      const TtMemo memo{
          leaves,
          std::span<const uint32_t>(mn).first(nm),
          std::span<const uint64_t>(mv).first(nm),
      };
      const auto va_opt = ttsim_lookup(a >> 1U, memo);
      const auto vb_opt = ttsim_lookup(b >> 1U, memo);
      if (!va_opt.has_value() || !vb_opt.has_value()) {
        return std::nullopt;
      }
      uint64_t va = *va_opt;
      uint64_t vb = *vb_opt;
      if ((a & 1U) != 0U) {
        va = (~va) & all;
      }
      if ((b & 1U) != 0U) {
        vb = (~vb) & all;
      }
      if (nm >= AR_TT_MAX_AND) {
        return std::nullopt;
      }
      mn[nm] = nd;
      mv[nm] = va & vb;
      ++nm;
      --sp;
    }
  }

  const TtMemo memo{
      leaves,
      std::span<const uint32_t>(mn).first(nm),
      std::span<const uint64_t>(mv).first(nm),
  };
  const auto v_opt = ttsim_lookup(lit >> 1U, memo);
  if (!v_opt.has_value()) {
    return std::nullopt;
  }
  uint64_t v = *v_opt;
  if ((lit & 1U) != 0U) {
    v = (~v) & all;
  }
  return v;
}

std::vector<uint8_t> emit_trivial_miter_art(const RawAig& aig) {
  const std::size_t n_in = static_cast<std::size_t>(aig.n_in);
  const std::size_t n_out = aig.outs.size();
  std::vector<uint32_t> bind;
  bind.reserve(1U + n_in + n_out);
  bind.push_back(0U);
  std::vector<uint32_t> in_net;
  in_net.reserve(n_in);
  std::vector<uint32_t> node_to_net(static_cast<std::size_t>(aig.maxvar()) + 1U, AR_NONE);

  for (std::size_t i = 0; i < n_in; ++i) {
    const uint32_t net = static_cast<uint32_t>(bind.size());
    const uint32_t nd = static_cast<uint32_t>(i + 1U);
    bind.push_back(2U * nd);
    in_net.push_back(net);
    node_to_net[nd] = net;
  }

  std::vector<uint32_t> out_ref;
  out_ref.reserve(n_out);
  for (uint32_t olit : aig.outs) {
    if (olit <= 1U) {
      out_ref.push_back(AR_NONE);
    } else {
      const uint32_t nd = olit >> 1U;
      uint32_t net = node_to_net[nd];
      if (net == AR_NONE) {
        net = static_cast<uint32_t>(bind.size());
        bind.push_back(2U * nd);
        node_to_net[nd] = net;
      }
      out_ref.push_back((net << 1U) | (olit & 1U));
    }
  }

  std::vector<uint32_t> words = {
      AR_ART_MAGIC,
      1U,
      spec_kind_as_u32(SpecKind::Miter),
      aig.n_in,
      static_cast<uint32_t>(n_out),
      static_cast<uint32_t>(bind.size()),
      0U,
      0U,
      0U,
      0U,
  };
  words.insert(words.end(), bind.begin(), bind.end());
  words.insert(words.end(), in_net.begin(), in_net.end());
  words.insert(words.end(), out_ref.begin(), out_ref.end());
  words[9] = static_cast<uint32_t>(words.size());

  std::vector<uint8_t> bytes;
  if (const auto nbytes = checked_mul_size(words.size(), 4U); nbytes.has_value()) {
    bytes.reserve(*nbytes);
  }
  for (uint32_t w : words) {
    append_u32_le(bytes, w);
  }
  return bytes;
}

struct ExplLeaves {
  std::array<uint32_t, 6> ids{};
  uint8_t len{0};
};

struct ArtSimState {
  SigMap sigmap;
  std::vector<Sig> nsig;
};

[[nodiscard]] ARISCA_NOINLINE ArtSimState simulate_art_sigs(const ArtEmitCtx& ctx) {
  const RawAig& aig = ctx.aig;
  const Circuit& circuit = ctx.circuit;
  SplitMix64 rng(0x9E3779B97F4A7C15ULL);
  const std::size_t maxvar = static_cast<std::size_t>(aig.maxvar());
  std::vector<Sig> asig(maxvar + 1U, Sig{});
  for (std::size_t v = 1; v <= static_cast<std::size_t>(aig.n_in); ++v) {
    for (std::size_t w = 0; w < kSimWords; ++w) {
      asig[v][w] = rng.next_u64();
    }
  }
  for (std::size_t k = 0; k < aig.ands.size(); ++k) {
    const Sig a = lsig(asig, aig.ands[k].rhs0);
    const Sig b = lsig(asig, aig.ands[k].rhs1);
    Sig r{};
    for (std::size_t w = 0; w < kSimWords; ++w) {
      r[w] = a[w] & b[w];
    }
    asig[static_cast<std::size_t>(aig.n_in) + 1U + k] = r;
  }

  ArtSimState st;
  const std::size_t n_in = static_cast<std::size_t>(aig.n_in);
  const std::size_t non_pi = 1U + (maxvar > n_in ? maxvar - n_in : 0U);
  st.sigmap.init(non_pi);
  for (std::size_t v = 0; v <= maxvar; ++v) {
    if (v >= 1U && v <= n_in) {
      continue;
    }
    const Sig& s = asig[v];
    if ((s[0] & 1ULL) == 1ULL) {
      st.sigmap.push(sig_not(s), 2U * static_cast<uint32_t>(v) + 1U);
    } else {
      st.sigmap.push(s, 2U * static_cast<uint32_t>(v));
    }
  }

  const std::size_t nn = circuit.nets().size();
  st.nsig.assign(nn, Sig{});
  const auto c_inputs = circuit.inputs();
  for (std::size_t i = 0; i < c_inputs.size(); ++i) {
    st.nsig[c_inputs[i]] = asig[i + 1U];
  }
  for (const Node& node : circuit.nodes()) {
    std::array<Sig, 3> ins{};
    const auto node_in = node.inputs();
    for (std::size_t idx = 0; idx < node_in.size(); ++idx) {
      const Sig& s = st.nsig[node_in[idx].net()];
      ins[idx] = node_in[idx].negative() ? sig_not(s) : s;
    }
    Sig o0{};
    Sig o1{};
    for (std::size_t w = 0; w < kSimWords; ++w) {
      const uint64_t a = ins[0][w];
      const uint64_t b = ins[1][w];
      const uint64_t c = node_in.size() > 2U ? ins[2][w] : 0ULL;
      switch (node.gate()) {
        case Gate::And:
          o0[w] = a & b;
          break;
        case Gate::Or:
          o0[w] = a | b;
          break;
        case Gate::Xor:
          o0[w] = a ^ b;
          break;
        case Gate::Xor3:
          o0[w] = a ^ b ^ c;
          break;
        case Gate::Maj:
          o0[w] = (a & b) | (a & c) | (b & c);
          break;
        case Gate::HalfAdder:
          o0[w] = a & b;
          o1[w] = a ^ b;
          break;
        case Gate::FullAdder:
          o0[w] = (a & b) | (a & c) | (b & c);
          o1[w] = a ^ b ^ c;
          break;
      }
    }
    const auto node_out = node.outputs();
    st.nsig[node_out[0]] = o0;
    if (node_out.size() > 1U) {
      st.nsig[node_out[1]] = o1;
    }
  }
  return st;
}

struct CandQuery {
  const RawAig& aig;
  const Circuit& circuit;
  const ArtSimState& sim;
  std::span<const uint32_t> pref;
  std::span<const uint32_t> forced;
};

ARISCA_NOINLINE void fill_cand_vec(
    const CandQuery& cq,
    std::size_t onet,
    std::vector<uint32_t>& c) {
  c.clear();
  const Sig& s = cq.sim.nsig[onet];
  const bool flip = (s[0] & 1ULL) == 1ULL;
  const Sig cs = flip ? sig_not(s) : s;
  cq.sim.sigmap.append_matching(cs, flip ? 1U : 0U, c);

  auto vec_lookup = [](std::span<const uint32_t> m,
                       std::size_t key) -> std::optional<uint32_t> {
    if (key < m.size() && m[key] != AR_NONE) {
      return m[key];
    }
    return std::nullopt;
  };
  const std::array<std::optional<uint32_t>, 3> wants = {
      vec_lookup(cq.forced, onet),
      vec_lookup(cq.pref, onet),
      cq.circuit.hint(onet),
  };
  std::size_t front = 0U;
  for (const auto& want : wants) {
    if (!want.has_value()) {
      continue;
    }
    const uint32_t p = *want;
    const auto it = std::find(c.begin(), c.end(), p);
    if (it != c.end()) {
      const std::size_t pos = static_cast<std::size_t>(it - c.begin());
      if (pos >= front) {
        std::swap(c[front], c[pos]);
        ++front;
      }
    } else if (!((p >> 1U) <= cq.aig.n_in && p > 1U) && p <= cq.aig.maxlit()) {
      if (front < c.size()) {
        c.push_back(c[front]);
        c[front] = p;
      } else {
        c.push_back(p);
      }
      ++front;
    }
  }
}

struct ArtBindState {
  std::vector<uint32_t> bind;
  std::vector<ExplLeaves> explicit_leaves;
};

ARISCA_NOINLINE void bind_art_passes(
    const ArtEmitCtx& ctx,
    const ArtSimState& sim,
    std::span<const uint32_t> pref,
    ArtBindState& bst) {
  const RawAig& aig = ctx.aig;
  const Circuit& circuit = ctx.circuit;
  const std::size_t nn = circuit.nets().size();
  const auto c_inputs = circuit.inputs();
  const auto c_nodes = circuit.nodes();

  LazyCutPair cuts{LazyCuts(4U, 32U, static_cast<std::size_t>(aig.maxvar())), std::nullopt};
  std::vector<uint32_t> forced(nn, AR_NONE);
  bst.bind.assign(nn, AR_NONE);
  bst.explicit_leaves.assign(c_nodes.size(), ExplLeaves{});

  std::array<std::vector<uint32_t>, 2> cand_buf;
  std::vector<uint32_t> alt_buf;
  std::vector<std::size_t> root_fails;
  std::vector<uint8_t> in_fails(c_nodes.size(), 0U);
  std::vector<std::pair<std::size_t, uint32_t>> output_repairs;
  std::vector<std::pair<std::size_t, uint32_t>> new_forced;
  const CandQuery cq{aig, circuit, sim, pref, forced};

  std::vector<std::size_t> expl_hint_idx(c_nodes.size(), SIZE_MAX);
  const auto expl_hints = circuit.expl_cuts();
  for (std::size_t hi = 0U; hi < expl_hints.size(); ++hi) {
    if (expl_hints[hi].node < expl_hint_idx.size()) {
      expl_hint_idx[expl_hints[hi].node] = hi;
    }
  }
  const auto build_hint_cut = [&](std::size_t ni) -> std::optional<AigCut> {
    const std::size_t hi = expl_hint_idx[ni];
    if (hi == SIZE_MAX) {
      return std::nullopt;
    }
    const ExplCutHint& eh = expl_hints[hi];
    AigCut c{};
    std::size_t len = 0U;
    for (std::size_t j = 0U; j < eh.len; ++j) {
      const uint32_t b = bst.bind[eh.leaves[j]];
      if (b == AR_NONE) {
        return std::nullopt;
      }
      const uint32_t nd = b >> 1U;
      if (nd != 0U) {
        c.ids[len++] = nd;
      }
    }
    const auto span = std::span<uint32_t>{c.ids}.first(len);
    std::sort(span.begin(), span.end());
    len = static_cast<std::size_t>(std::unique(span.begin(), span.end()) - span.begin());
    if (len == 0U || len > 6U) {
      return std::nullopt;
    }
    c.len = static_cast<uint8_t>(len);
    return c;
  };

  for (int pass = 0; pass < 4; ++pass) {
    std::fill(bst.bind.begin(), bst.bind.end(), AR_NONE);
    if (!bst.bind.empty()) {
      bst.bind[0] = 0U;
    }
    for (std::size_t i = 0; i < c_inputs.size(); ++i) {
      bst.bind[c_inputs[i]] = 2U * static_cast<uint32_t>(i + 1U);
    }
    std::fill(bst.explicit_leaves.begin(), bst.explicit_leaves.end(), ExplLeaves{});
    root_fails.clear();
    std::fill(in_fails.begin(), in_fails.end(), 0U);

    for (std::size_t ni = 0; ni < c_nodes.size(); ++ni) {
      const Node& node = c_nodes[ni];
      std::array<uint32_t, 3> inb_arr{};
      const auto node_in = node.inputs();
      bool all_inputs_bound = true;
      for (std::size_t j = 0; j < node_in.size(); ++j) {
        const uint32_t b = bst.bind[node_in[j].net()];
        if (b == AR_NONE) {
          all_inputs_bound = false;
        }
        inb_arr[j] = b;
      }

      const auto outs = node.outputs();
      std::array<uint32_t, 2> forced_lit{AR_NONE, AR_NONE};
      std::array<std::span<const uint32_t>, 2> cand_spans{};
      for (std::size_t oi = 0; oi < outs.size(); ++oi) {
        const NetId o = outs[oi];
        if (forced[o] != AR_NONE) {
          forced_lit[oi] = forced[o];
          cand_spans[oi] = std::span<const uint32_t>{forced_lit}.subspan(oi, 1U);
        } else {
          fill_cand_vec(cq, o, cand_buf[oi]);
          cand_spans[oi] = cand_buf[oi];
        }
      }

      std::array<uint32_t, 2> chosen{AR_NONE, AR_NONE};
      if (all_inputs_bound) {
        const TryGateReq greq{
            aig,
            node,
            std::span<const uint32_t>{inb_arr}.first(node_in.size()),
            cand_spans,
            outs.size(),
            build_hint_cut(ni),
        };
        if (auto res = try_gate(greq, cuts); res.has_value()) {
          chosen = res->chosen;
          if (res->expl_len > 0U) {
            bst.explicit_leaves[ni] = ExplLeaves{res->expl_lits, res->expl_len};
          }
        } else {
          root_fails.push_back(ni);
          in_fails[ni] = 1U;
        }
      } else {
        root_fails.push_back(ni);
        in_fails[ni] = 1U;
      }

      for (std::size_t oi = 0; oi < outs.size(); ++oi) {
        bst.bind[outs[oi]] = chosen[oi];
      }
    }

    output_repairs.clear();
    for (std::size_t onet = 0; onet < nn; ++onet) {
      const uint32_t want_b = pref[onet];
      if (want_b != AR_NONE && bst.bind[onet] != want_b) {
        if (const auto dni = circuit.nets_at(onet).driver(); dni.has_value()) {
          if (in_fails[*dni] == 0U) {
            root_fails.push_back(*dni);
            in_fails[*dni] = 1U;
          }
          output_repairs.emplace_back(onet, want_b);
        }
      }
    }

    if (root_fails.empty() || pass == 3) {
      break;
    }

    bool progress = !output_repairs.empty();
    for (const auto& [onet, want_b] : output_repairs) {
      forced[onet] = want_b;
    }

    new_forced.clear();
    for (std::size_t ni : root_fails) {
      const Node& node = c_nodes[ni];
      const auto node_in = node.inputs();
      std::array<uint32_t, 3> inb_arr{};
      for (std::size_t j = 0; j < node_in.size(); ++j) {
        inb_arr[j] = bst.bind[node_in[j].net()];
      }
      const auto outs = node.outputs();
      std::array<uint32_t, 2> forced_lit{AR_NONE, AR_NONE};
      std::array<std::span<const uint32_t>, 2> cand_spans{};
      for (std::size_t oi = 0; oi < outs.size(); ++oi) {
        const NetId o = outs[oi];
        if (forced[o] != AR_NONE) {
          forced_lit[oi] = forced[o];
          cand_spans[oi] = std::span<const uint32_t>{forced_lit}.subspan(oi, 1U);
        } else {
          fill_cand_vec(cq, o, cand_buf[oi]);
          cand_spans[oi] = cand_buf[oi];
        }
      }

      bool found_alt = false;
      for (std::size_t j = 0; j < node_in.size() && !found_alt; ++j) {
        const NetId lnet = node_in[j].net();
        if (!circuit.nets_at(lnet).driver().has_value()) {
          continue;
        }
        fill_cand_vec(cq, lnet, alt_buf);
        const uint32_t orig = inb_arr[j];
        for (uint32_t alt : alt_buf) {
          if (alt == orig) {
            continue;
          }
          inb_arr[j] = alt;
          const TryGateReq greq{
              aig,
              node,
              std::span<const uint32_t>{inb_arr}.first(node_in.size()),
              cand_spans,
              outs.size(),
              build_hint_cut(ni),
          };
          if (try_gate(greq, cuts).has_value()) {
            new_forced.emplace_back(lnet, alt);
            progress = true;
            found_alt = true;
            break;
          }
        }
        inb_arr[j] = orig;
      }
    }

    for (const auto& [n, l] : new_forced) {
      forced[n] = l;
    }
    if (!progress) {
      break;
    }
  }
}

ARISCA_NOINLINE std::optional<std::vector<uint8_t>> emit_art(const ArtEmitCtx& ctx) {
  const RawAig& aig = ctx.aig;
  const SpecKind spec = ctx.spec;
  const Circuit& circuit = ctx.circuit;
  if (static_cast<std::size_t>(aig.n_in) != circuit.inputs().size() ||
      aig.outs.size() != circuit.outputs().size()) {
    return std::nullopt;
  }

  const std::size_t nn = circuit.nets().size();
  const auto c_inputs = circuit.inputs();
  const auto c_outputs = circuit.outputs();
  std::vector<uint32_t> pref(nn, AR_NONE);
  for (std::size_t j = 0; j < c_outputs.size(); ++j) {
    const uint32_t raw_out = aig.outs[j];
    if (spec == SpecKind::Miter && raw_out <= 1U) {
      continue;
    }
    pref[c_outputs[j].net()] = raw_out ^ (c_outputs[j].negative() ? 1U : 0U);
  }

  ArtBindState bst;
  {
    const ArtSimState sim = simulate_art_sigs(ctx);
    bind_art_passes(ctx, sim, pref, bst);
  }
  pref.clear();
  pref.shrink_to_fit();
  const auto& bind = bst.bind;
  const auto& explicit_leaves = bst.explicit_leaves;

  // Map VarId -> NetId and filter needed gates
  const std::vector<VarId> vars = init_vars(circuit);
  const VarSpace vs = VarSpace::from_vars(vars);
  std::vector<uint32_t> v2n(vs.size(), AR_NONE);
  for (std::size_t net = 0; net < vars.size(); ++net) {
    v2n[vs.index(vars[net])] = static_cast<uint32_t>(net);
  }

  auto net_of = [&](VarId v) -> std::optional<uint32_t> {
    if (!vs.valid(v)) {
      return std::nullopt;
    }
    const uint32_t n = v2n[vs.index(v)];
    if (n == AR_NONE) {
      return std::nullopt;
    }
    return n;
  };
  auto has_rule = [&](uint32_t net) -> bool {
    return circuit.nets_at(static_cast<std::size_t>(net)).driver().has_value();
  };

  struct EncCone {
    uint32_t root{0};
    std::vector<uint32_t> vs;
  };
  std::vector<EncCone> cones_enc;
  for (const ArtCone& cone : ctx.art_cones) {
    auto rnet_res = net_of(cone.root);
    if (!rnet_res.has_value()) {
      return std::nullopt;
    }
    std::vector<uint32_t> cvs;
    for (VarId v : cone.ops) {
      auto n_res = net_of(v);
      if (!n_res.has_value()) {
        return std::nullopt;
      }
      const uint32_t n = *n_res;
      if (has_rule(n)) {
        cvs.push_back(n);
      }
    }
    if (!cvs.empty()) {
      cones_enc.push_back(EncCone{*rnet_res, std::move(cvs)});
    }
  }

  std::vector<uint32_t> main_ops;
  for (const ArtOp& op : ctx.art_ops) {
    auto n_res = net_of(op.var);
    if (!n_res.has_value()) {
      return std::nullopt;
    }
    const uint32_t n = *n_res;
    if (op.kind == ArtOp::Kind::Subst) {
      if (has_rule(n)) {
        main_ops.push_back(n << 1U);
      }
    } else {
      main_ops.push_back((n << 1U) | 1U);
    }
  }

  std::vector<uint8_t> needed_rule(nn, 0U);
  for (const EncCone& c : cones_enc) {
    needed_rule[static_cast<std::size_t>(c.root)] = 1U;
    for (uint32_t v : c.vs) {
      needed_rule[static_cast<std::size_t>(v)] = 1U;
    }
  }
  for (uint32_t op : main_ops) {
    if ((op & 1U) == 0U) {
      needed_rule[static_cast<std::size_t>(op >> 1U)] = 1U;
    }
  }

  std::vector<uint32_t> out_ref;
  out_ref.reserve(c_outputs.size());
  for (std::size_t j = 0; j < c_outputs.size(); ++j) {
    const uint32_t raw_out = aig.outs[j];
    if (spec == SpecKind::Miter && raw_out <= 1U) {
      out_ref.push_back(AR_NONE);
      continue;
    }
    const NetId net = c_outputs[j].net();
    const uint32_t b = bind[net];
    const uint32_t r = (static_cast<uint32_t>(net) << 1U) | (c_outputs[j].negative() ? 1U : 0U);
    if (b == AR_NONE || (b ^ (r & 1U)) != raw_out) {
      return std::nullopt;
    }
    out_ref.push_back(r);
  }

  std::vector<std::size_t> emitted_nodes;
  const auto c_nodes = circuit.nodes();
  for (std::size_t ni = 0; ni < c_nodes.size(); ++ni) {
    const Node& node = c_nodes[ni];
    bool outs_ok = true;
    bool needed = (node.gate() == Gate::HalfAdder);
    for (NetId o : node.outputs()) {
      if (bind[o] == AR_NONE) {
        outs_ok = false;
      }
      if (needed_rule[o] != 0U) {
        needed = true;
      }
    }
    bool ins_ok = true;
    for (const NetLit& l : node.inputs()) {
      if (bind[l.net()] == AR_NONE) {
        ins_ok = false;
        break;
      }
    }
    if (outs_ok && ins_ok) {
      emitted_nodes.push_back(ni);
    } else if (needed) {
      return std::nullopt;
    }
  }

  const std::size_t est_words = 10U + bind.size() + c_inputs.size() + out_ref.size() +
                                emitted_nodes.size() * 6U + cones_enc.size() * 4U +
                                main_ops.size();
  const auto est_bytes = checked_mul_size(est_words, 4U);
  std::vector<uint8_t> bytes;
  if (est_bytes.has_value()) {
    bytes.reserve(*est_bytes);
  }
  const std::array<uint32_t, 10> hdr = {
      AR_ART_MAGIC,
      1U,
      spec_kind_as_u32(spec),
      aig.n_in,
      static_cast<uint32_t>(aig.outs.size()),
      static_cast<uint32_t>(nn),
      static_cast<uint32_t>(emitted_nodes.size()),
      static_cast<uint32_t>(cones_enc.size()),
      static_cast<uint32_t>(main_ops.size()),
      0U,
  };
  for (uint32_t word : hdr) {
    append_u32_le(bytes, word);
  }
  for (uint32_t b : bind) {
    append_u32_le(bytes, b);
  }
  for (NetId net : c_inputs) {
    append_u32_le(bytes, static_cast<uint32_t>(net));
  }
  for (uint32_t r : out_ref) {
    append_u32_le(bytes, r);
  }

  for (std::size_t ni : emitted_nodes) {
    const Node& node = c_nodes[ni];
    const uint32_t code = gate_code(node.gate());
    const uint8_t elen = explicit_leaves[ni].len;
    append_u32_le(bytes, elen > 0U ? (code | 0x100U) : code);
    for (NetId o : node.outputs()) {
      append_u32_le(bytes, static_cast<uint32_t>(o));
    }
    for (const NetLit& l : node.inputs()) {
      append_u32_le(bytes, (static_cast<uint32_t>(l.net()) << 1U) | (l.negative() ? 1U : 0U));
    }
    if (elen > 0U) {
      append_u32_le(bytes, static_cast<uint32_t>(elen));
      for (std::size_t li = 0; li < static_cast<std::size_t>(elen); ++li) {
        append_u32_le(bytes, explicit_leaves[ni].ids[li]);
      }
    }
  }

  for (const EncCone& c : cones_enc) {
    append_u32_le(bytes, c.root);
    append_u32_le(bytes, static_cast<uint32_t>(c.vs.size()));
    for (uint32_t v : c.vs) {
      append_u32_le(bytes, v);
    }
  }

  for (uint32_t op : main_ops) {
    append_u32_le(bytes, op);
  }

  const uint32_t total_words = static_cast<uint32_t>(bytes.size() / 4U);
  bytes[36U] = static_cast<uint8_t>(total_words & 0xFFU);
  bytes[37U] = static_cast<uint8_t>((total_words >> 8U) & 0xFFU);
  bytes[38U] = static_cast<uint8_t>((total_words >> 16U) & 0xFFU);
  bytes[39U] = static_cast<uint8_t>((total_words >> 24U) & 0xFFU);
  return bytes;
}

}  // namespace arisca
