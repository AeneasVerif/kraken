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
};

class LazyCuts {
 public:
  LazyCuts(std::size_t k, std::size_t limit, std::size_t maxvar)
      : k_(k), limit_(limit), off_(maxvar + 1U, AR_NONE), len_(maxvar + 1U, 0U) {}

  [[nodiscard]] std::span<const AigCut> get(const RawAig& aig, uint32_t root) ARISCA_LIFETIMEBOUND {
    struct Frame {
      uint32_t node{0};
      bool expanded{false};
    };
    std::vector<Frame> stack;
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

      std::vector<AigCut> res;
      const std::size_t oa = static_cast<std::size_t>(off_[a]);
      const std::size_t la = static_cast<std::size_t>(len_[a]);
      const std::size_t ob = static_cast<std::size_t>(off_[b]);
      const std::size_t lb = static_cast<std::size_t>(len_[b]);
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
            if (std::find(res.begin(), res.end(), m) == res.end()) {
              res.push_back(m);
            }
          }
        }
      }
      std::stable_sort(
          res.begin(),
          res.end(),
          [](const AigCut& lhs, const AigCut& rhs) { return lhs.len < rhs.len; });
      const std::size_t trunc_lim = limit_ > 0U ? limit_ - 1U : 0U;
      if (res.size() > trunc_lim) {
        res.resize(trunc_lim);
      }
      const uint32_t base = static_cast<uint32_t>(pool_.size());
      AigCut self_cut{};
      self_cut.ids[0] = n;
      self_cut.len = 1U;
      pool_.push_back(self_cut);
      for (const AigCut& c : res) {
        pool_.push_back(c);
      }
      off_[n] = base;
      len_[n] = static_cast<uint32_t>(res.size() + 1U);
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
  std::vector<uint32_t> chosen;
  std::optional<std::vector<uint32_t>> explicit_leaves;
};

struct TryGateReq {
  const RawAig& aig;
  const Node& node;
  std::span<const uint32_t> inb;
  std::span<const std::vector<uint32_t>> cands;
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
  std::span<const std::vector<uint32_t>> cands;
  std::size_t nout{0};
  std::span<const LeafVal> leaves;
  uint64_t full{0};
  std::array<uint64_t, 2> exp{0ULL, 0ULL};
};

[[nodiscard]] ARISCA_NOINLINE std::optional<std::vector<uint32_t>> pick_gate_outputs(
    const PickReq& pr) {
  std::vector<uint32_t> ch(pr.nout, AR_NONE);
  for (std::size_t oi = 0; oi < pr.nout; ++oi) {
    for (uint32_t c : pr.cands[oi]) {
      const TtSimReq sreq{pr.aig, c, pr.leaves, pr.full};
      const auto sim = ar_ttsim_exact(sreq);
      if (sim.has_value() && *sim == pr.exp[oi]) {
        ch[oi] = c;
        break;
      }
    }
    if (ch[oi] == AR_NONE) {
      return std::nullopt;
    }
  }
  return ch;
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
  const std::size_t nout = node.outputs().size();
  const uint64_t full = full_mask(k);
  std::vector<LeafVal> leaves;
  leaves.reserve(k);
  for (std::size_t j = 0; j < k; ++j) {
    const uint32_t n = inb[j] >> 1U;
    for (const LeafVal& prev : leaves) {
      if (prev.node == n) {
        return std::nullopt;
      }
    }
    const uint64_t m = kMask6[j] & full;
    leaves.push_back(LeafVal{n, (inb[j] & 1U) == 1U ? ((~m) & full) : m});
  }
  std::vector<uint64_t> tin;
  tin.reserve(k);
  for (std::size_t j = 0; j < k; ++j) {
    tin.push_back(kMask6[j] & full);
  }
  const ExpectedTtReq er{node.gate(), negs, nout, tin, std::size_t{1} << k};
  const auto exp = eval_expected_tt(er);
  const PickReq pr{req.aig, req.cands, nout, leaves, full, exp};
  if (auto ch = pick_gate_outputs(pr); ch.has_value()) {
    return GateBindResult{std::move(*ch), std::nullopt};
  }
  return std::nullopt;
}

[[nodiscard]] ARISCA_NOINLINE std::vector<AigCut> collect_trial_cuts(
    const TryGateReq& req,
    LazyCuts& lazy) {
  const RawAig& aig = req.aig;
  const auto inb = req.inb;
  const auto cands = req.cands;
  std::vector<AigCut> trial_cuts;
  {
    std::vector<uint32_t> in_cut;
    in_cut.reserve(inb.size());
    for (uint32_t b : inb) {
      const uint32_t nd = b >> 1U;
      if (nd != 0U) {
        in_cut.push_back(nd);
      }
    }
    std::sort(in_cut.begin(), in_cut.end());
    in_cut.erase(std::unique(in_cut.begin(), in_cut.end()), in_cut.end());
    if (!in_cut.empty() && in_cut.size() <= 6U) {
      AigCut c{};
      c.len = static_cast<uint8_t>(in_cut.size());
      for (std::size_t j = 0; j < in_cut.size(); ++j) {
        c.ids[j] = in_cut[j];
      }
      trial_cuts.push_back(c);
    } else if (in_cut.empty() && aig.maxvar() >= 1U) {
      AigCut c{};
      c.ids[0] = 1U;
      c.len = 1U;
      trial_cuts.push_back(c);
    }
  }
  for (const auto& cs : cands) {
    for (uint32_t c : cs) {
      for (const AigCut& cut : lazy.get(aig, c >> 1U)) {
        if (cut.len != 0U &&
            std::find(trial_cuts.begin(), trial_cuts.end(), cut) == trial_cuts.end()) {
          trial_cuts.push_back(cut);
        }
      }
    }
  }
  std::stable_sort(
      trial_cuts.begin(),
      trial_cuts.end(),
      [](const AigCut& lhs, const AigCut& rhs) { return lhs.len < rhs.len; });
  return trial_cuts;
}

[[nodiscard]] ARISCA_NOINLINE std::optional<GateBindResult> try_gate_explicit(
    const TryGateReq& req,
    LazyCuts& lazy) {
  const RawAig& aig = req.aig;
  const Node& node = req.node;
  const auto inb = req.inb;
  const auto cands = req.cands;
  const std::size_t k = inb.size();
  const auto node_inputs = node.inputs();
  std::array<bool, 3> negs{};
  for (std::size_t j = 0U; j < node_inputs.size(); ++j) {
    negs[j] = node_inputs[j].negative();
  }
  const std::size_t nout = node.outputs().size();
  const std::vector<AigCut> trial_cuts = collect_trial_cuts(req, lazy);

  for (const AigCut& cut : trial_cuts) {
    const std::size_t nl = static_cast<std::size_t>(cut.len);
    if (nl == 0U || nl > 6U) {
      continue;
    }
    const uint64_t full = full_mask(nl);
    std::vector<LeafVal> leaves;
    leaves.reserve(nl);
    for (std::size_t j = 0; j < nl; ++j) {
      leaves.push_back(LeafVal{cut.ids[j], kMask6[j] & full});
    }
    std::vector<uint64_t> tin;
    tin.reserve(k);
    bool ok = true;
    for (std::size_t j = 0; j < k; ++j) {
      const TtSimReq sreq{aig, inb[j], leaves, full};
      const auto t = ar_ttsim_exact(sreq);
      if (!t.has_value()) {
        ok = false;
        break;
      }
      tin.push_back(*t);
    }
    if (!ok) {
      continue;
    }
    const ExpectedTtReq er{node.gate(), negs, nout, tin, std::size_t{1} << nl};
    const auto exp = eval_expected_tt(er);
    const PickReq pr{aig, cands, nout, leaves, full, exp};
    if (auto ch = pick_gate_outputs(pr); ch.has_value()) {
      std::vector<uint32_t> expl_lits;
      expl_lits.reserve(nl);
      for (std::size_t j = 0; j < nl; ++j) {
        expl_lits.push_back(2U * cut.ids[j]);
      }
      return GateBindResult{std::move(*ch), std::move(expl_lits)};
    }
  }
  return std::nullopt;
}

[[nodiscard]] ARISCA_NOINLINE std::optional<GateBindResult> try_gate(
    const TryGateReq& req,
    LazyCuts& lazy) {
  if (auto res = try_gate_default(req); res.has_value()) {
    return res;
  }
  return try_gate_explicit(req, lazy);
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

ARISCA_NOINLINE std::optional<std::vector<uint8_t>> emit_art(const ArtEmitCtx& ctx) {
  const RawAig& aig = ctx.aig;
  const SpecKind spec = ctx.spec;
  const Circuit& circuit = ctx.circuit;
  const auto art_cones = ctx.art_cones;
  const auto art_ops = ctx.art_ops;
  if (static_cast<std::size_t>(aig.n_in) != circuit.inputs().size() ||
      aig.outs.size() != circuit.outputs().size()) {
    return std::nullopt;
  }

  // 1. 256-bit deterministic SplitMix64 simulation of original AIG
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

  // Canonical signature -> AIG literals (preserves exact v = 0..maxvar insertion order)
  SigMap sigmap;
  sigmap.init(maxvar + 1U);
  for (std::size_t v = 0; v <= maxvar; ++v) {
    const Sig& s = asig[v];
    if ((s[0] & 1ULL) == 1ULL) {
      sigmap.push(sig_not(s), 2U * static_cast<uint32_t>(v) + 1U);
    } else {
      sigmap.push(s, 2U * static_cast<uint32_t>(v));
    }
  }

  // 2. Simulate extracted circuit
  const std::size_t nn = circuit.nets().size();
  std::vector<Sig> nsig(nn, Sig{});
  const auto c_inputs = circuit.inputs();
  for (std::size_t i = 0; i < c_inputs.size(); ++i) {
    nsig[c_inputs[i]] = asig[i + 1U];
  }
  for (const Node& node : circuit.nodes()) {
    std::array<Sig, 3> ins{};
    const auto node_in = node.inputs();
    for (std::size_t idx = 0; idx < node_in.size(); ++idx) {
      const Sig& s = nsig[node_in[idx].net()];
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
    nsig[node_out[0]] = o0;
    if (node_out.size() > 1U) {
      nsig[node_out[1]] = o1;
    }
  }

  // 3. Multi-pass binding with forced re-binding repair
  std::vector<uint32_t> pref(nn, AR_NONE);
  const auto c_outputs = circuit.outputs();
  for (std::size_t j = 0; j < c_outputs.size(); ++j) {
    const uint32_t raw_out = aig.outs[j];
    if (spec == SpecKind::Miter && raw_out <= 1U) {
      continue;
    }
    pref[c_outputs[j].net()] = raw_out ^ (c_outputs[j].negative() ? 1U : 0U);
  }

  LazyCuts lazy(6, 160, maxvar);
  std::vector<uint32_t> forced(nn, AR_NONE);
  std::vector<uint32_t> bind(nn, AR_NONE);
  std::vector<std::optional<std::vector<uint32_t>>> explicit_leaves(circuit.nodes().size());

  auto vec_lookup = [](std::span<const uint32_t> m,
                       std::size_t key) -> std::optional<uint32_t> {
    if (key < m.size() && m[key] != AR_NONE) {
      return m[key];
    }
    return std::nullopt;
  };

  auto cand_of = [&](std::size_t onet,
                     std::span<const uint32_t> forced_map) -> std::vector<uint32_t> {
    const Sig& s = nsig[onet];
    const bool flip = (s[0] & 1ULL) == 1ULL;
    const Sig cs = flip ? sig_not(s) : s;
    const uint32_t neg = flip ? 1U : 0U;

    std::vector<uint32_t> c;
    sigmap.append_matching(cs, neg, c);
    c.erase(
        std::remove_if(
            c.begin(),
            c.end(),
            [&](uint32_t l) { return (l >> 1U) <= aig.n_in && l > 1U; }),
        c.end());

    const std::array<std::optional<uint32_t>, 3> wants = {
        circuit.hint(onet),
        vec_lookup(pref, onet),
        vec_lookup(forced_map, onet),
    };
    for (const auto& want : wants) {
      if (!want.has_value()) {
        continue;
      }
      const uint32_t p = *want;
      if (const auto it = std::find(c.begin(), c.end(), p); it != c.end()) {
        const uint32_t x = *it;
        c.erase(it);
        c.insert(c.begin(), x);
      } else if (!((p >> 1U) <= aig.n_in && p > 1U) && p <= aig.maxlit()) {
        c.insert(c.begin(), p);
      }
    }
    return c;
  };

  for (int pass = 0; pass < 4; ++pass) {
    std::fill(bind.begin(), bind.end(), AR_NONE);
    if (!bind.empty()) {
      bind[0] = 0U;
    }
    for (std::size_t i = 0; i < c_inputs.size(); ++i) {
      bind[c_inputs[i]] = 2U * static_cast<uint32_t>(i + 1U);
    }
    explicit_leaves.assign(circuit.nodes().size(), std::nullopt);
    std::vector<std::size_t> root_fails;

    const auto c_nodes = circuit.nodes();
    for (std::size_t ni = 0; ni < c_nodes.size(); ++ni) {
      const Node& node = c_nodes[ni];
      std::vector<uint32_t> inb;
      inb.reserve(node.inputs().size());
      bool all_inputs_bound = true;
      for (const NetLit& l : node.inputs()) {
        const uint32_t b = bind[l.net()];
        if (b == AR_NONE) {
          all_inputs_bound = false;
        }
        inb.push_back(b);
      }

      const auto outs = node.outputs();
      std::vector<std::vector<uint32_t>> cands;
      cands.reserve(outs.size());
      bool any_forced = false;
      for (NetId o : outs) {
        if (forced[o] != AR_NONE) {
          any_forced = true;
        }
        cands.push_back(cand_of(o, forced));
      }

      std::vector<uint32_t> chosen(outs.size(), AR_NONE);
      if (all_inputs_bound) {
        std::optional<GateBindResult> res;
        if (any_forced) {
          std::vector<std::vector<uint32_t>> restricted;
          restricted.reserve(outs.size());
          for (std::size_t oi = 0; oi < outs.size(); ++oi) {
            if (forced[outs[oi]] != AR_NONE) {
              restricted.push_back(std::vector<uint32_t>{forced[outs[oi]]});
            } else {
              restricted.push_back(cands[oi]);
            }
          }
          const TryGateReq greq{aig, node, inb, restricted};
          res = try_gate(greq, lazy);
        } else {
          const TryGateReq greq{aig, node, inb, cands};
          res = try_gate(greq, lazy);
        }

        if (res.has_value()) {
          chosen = std::move(res->chosen);
          explicit_leaves[ni] = std::move(res->explicit_leaves);
        } else {
          root_fails.push_back(ni);
        }
      } else {
        root_fails.push_back(ni);
      }

      for (std::size_t oi = 0; oi < outs.size(); ++oi) {
        bind[outs[oi]] = chosen[oi];
      }
    }

    std::vector<std::pair<std::size_t, uint32_t>> output_repairs;
    for (std::size_t onet = 0; onet < nn; ++onet) {
      const uint32_t want_b = pref[onet];
      if (want_b != AR_NONE && bind[onet] != want_b) {
        if (const auto dni = circuit.nets_at(onet).driver(); dni.has_value()) {
          if (std::find(root_fails.begin(), root_fails.end(), *dni) == root_fails.end()) {
            root_fails.push_back(*dni);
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

    std::vector<std::pair<std::size_t, uint32_t>> new_forced;
    for (std::size_t ni : root_fails) {
      const Node& node = c_nodes[ni];
      std::vector<uint32_t> inb;
      inb.reserve(node.inputs().size());
      for (const NetLit& l : node.inputs()) {
        inb.push_back(bind[l.net()]);
      }
      const auto outs = node.outputs();
      std::vector<std::vector<uint32_t>> restricted_cands;
      restricted_cands.reserve(outs.size());
      for (NetId o : outs) {
        if (forced[o] != AR_NONE) {
          restricted_cands.push_back(std::vector<uint32_t>{forced[o]});
        } else {
          restricted_cands.push_back(cand_of(o, forced));
        }
      }

      const auto node_in = node.inputs();
      bool found_alt = false;
      for (std::size_t j = 0; j < node_in.size() && !found_alt; ++j) {
        const NetId lnet = node_in[j].net();
        if (!circuit.nets_at(lnet).driver().has_value()) {
          continue;
        }
        for (uint32_t alt : cand_of(lnet, forced)) {
          if (alt == inb[j]) {
            continue;
          }
          std::vector<uint32_t> inb2 = inb;
          inb2[j] = alt;
          const TryGateReq greq{aig, node, inb2, restricted_cands};
          if (try_gate(greq, lazy).has_value()) {
            new_forced.emplace_back(lnet, alt);
            progress = true;
            found_alt = true;
            break;
          }
        }
      }
    }

    for (const auto& [n, l] : new_forced) {
      forced[n] = l;
    }
    if (!progress) {
      break;
    }
  }

  // 4. Map VarId -> NetId and filter needed gates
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
  for (const ArtCone& cone : art_cones) {
    auto rnet_res = net_of(cone.root);
    if (!rnet_res.has_value()) {
      return std::nullopt;
    }
    std::vector<uint32_t> vs;
    for (VarId v : cone.ops) {
      auto n_res = net_of(v);
      if (!n_res.has_value()) {
        return std::nullopt;
      }
      const uint32_t n = *n_res;
      if (has_rule(n)) {
        vs.push_back(n);
      }
    }
    if (!vs.empty()) {
      cones_enc.push_back(EncCone{*rnet_res, std::move(vs)});
    }
  }

  std::vector<uint32_t> main_ops;
  for (const ArtOp& op : art_ops) {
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

  // Verify output bindings match `aig.outs`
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

  // Emit bound gates; fail if any needed gate failed to bind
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

  std::vector<uint32_t> w = {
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
  w.insert(w.end(), bind.begin(), bind.end());
  for (NetId net : c_inputs) {
    w.push_back(static_cast<uint32_t>(net));
  }
  w.insert(w.end(), out_ref.begin(), out_ref.end());

  for (std::size_t ni : emitted_nodes) {
    const Node& node = c_nodes[ni];
    const uint32_t code = gate_code(node.gate());
    w.push_back(explicit_leaves[ni].has_value() ? (code | 0x100U) : code);
    for (NetId o : node.outputs()) {
      w.push_back(static_cast<uint32_t>(o));
    }
    for (const NetLit& l : node.inputs()) {
      w.push_back((static_cast<uint32_t>(l.net()) << 1U) | (l.negative() ? 1U : 0U));
    }
    if (explicit_leaves[ni].has_value()) {
      const auto& lv = *explicit_leaves[ni];
      w.push_back(static_cast<uint32_t>(lv.size()));
      w.insert(w.end(), lv.begin(), lv.end());
    }
  }

  for (const EncCone& c : cones_enc) {
    w.push_back(c.root);
    w.push_back(static_cast<uint32_t>(c.vs.size()));
    w.insert(w.end(), c.vs.begin(), c.vs.end());
  }

  w.insert(w.end(), main_ops.begin(), main_ops.end());
  w[9] = static_cast<uint32_t>(w.size());

  std::vector<uint8_t> bytes;
  const auto nbytes = checked_mul_size(w.size(), 4U);
  if (!nbytes.has_value()) {
    return std::nullopt;
  }
  bytes.reserve(*nbytes);
  for (uint32_t word : w) {
    append_u32_le(bytes, word);
  }
  return bytes;
}

}  // namespace arisca
