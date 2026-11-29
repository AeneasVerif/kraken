#include "art_emit.hpp"

#include <algorithm>
#include <array>
#include <cstdint>
#include <limits>
#include <map>
#include <optional>
#include <span>
#include <string>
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

[[nodiscard]] std::string hex_u32(uint32_t v) {
  static constexpr std::array<char, 16> kHex = {
      '0', '1', '2', '3', '4', '5', '6', '7', '8', '9', 'a', 'b', 'c', 'd', 'e', 'f'};
  std::string rev;
  rev.reserve(8U);
  uint32_t x = v;
  do {
    rev.push_back(kHex[static_cast<std::size_t>(x & 0xFU)]);
    x >>= 4U;
  } while (x != 0U);
  std::reverse(rev.begin(), rev.end());
  return rev;
}

[[nodiscard]] constexpr std::optional<std::size_t> checked_mul_size(
    std::size_t a,
    std::size_t b) noexcept {
  if (a != 0U && b > std::numeric_limits<std::size_t>::max() / a) {
    return std::nullopt;
  }
  return a * b;
}

[[nodiscard]] std::optional<uint64_t> ttsim_lookup(
    uint32_t target,
    std::span<const LeafVal> leaves,
    std::span<const uint32_t> mn,
    std::span<const uint64_t> mv) noexcept {
  for (const LeafVal& lv : leaves) {
    if (lv.node == target) {
      return lv.mask;
    }
  }
  if (target == 0U) {
    return 0ULL;
  }
  for (std::size_t j = 0; j < mn.size(); ++j) {
    if (mn[j] == target) {
      return mv[j];
    }
  }
  return std::nullopt;
}

class LazyCuts {
 public:
  LazyCuts(std::size_t k, std::size_t limit) : k_(k), limit_(limit) {}

  [[nodiscard]] std::vector<std::vector<uint32_t>> get(const RawAig& aig, uint32_t root) {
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

      if (memo_.contains(n)) {
        continue;
      }
      if (n == 0U) {
        memo_.emplace(0U, std::vector<std::vector<uint32_t>>{{}});
        continue;
      }
      if (n <= aig.n_in) {
        memo_.emplace(n, std::vector<std::vector<uint32_t>>{{n}});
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

      std::vector<std::vector<uint32_t>> res;
      {
        const auto& ca = memo_.at(a);
        const auto& cb = memo_.at(b);
        for (const auto& x : ca) {
          for (const auto& y : cb) {
            std::vector<uint32_t> m;
            m.reserve(x.size() + y.size());
            m.insert(m.end(), x.begin(), x.end());
            m.insert(m.end(), y.begin(), y.end());
            std::sort(m.begin(), m.end());
            m.erase(std::unique(m.begin(), m.end()), m.end());
            if (m.size() <= k_ && std::find(res.begin(), res.end(), m) == res.end()) {
              res.push_back(std::move(m));
            }
          }
        }
      }
      std::stable_sort(
          res.begin(),
          res.end(),
          [](const std::vector<uint32_t>& lhs, const std::vector<uint32_t>& rhs) {
            return lhs.size() < rhs.size();
          });
      const std::size_t trunc_lim = limit_ > 0U ? limit_ - 1U : 0U;
      if (res.size() > trunc_lim) {
        res.resize(trunc_lim);
      }
      res.insert(res.begin(), std::vector<uint32_t>{n});
      memo_.emplace(n, std::move(res));
    }

    return memo_.at(root);
  }

 private:
  std::size_t k_{6};
  std::size_t limit_{160};
  std::map<uint32_t, std::vector<std::vector<uint32_t>>> memo_;
};

struct GateBindResult {
  std::vector<uint32_t> chosen;
  std::optional<std::vector<uint32_t>> explicit_leaves;
};

[[nodiscard]] std::optional<GateBindResult> try_gate(
    const RawAig& aig,
    const Node& node,
    std::span<const uint32_t> inb,
    std::span<const std::vector<uint32_t>> cands,
    LazyCuts& lazy) {
  const std::size_t k = inb.size();
  const auto node_inputs = node.inputs();
  std::vector<bool> negs;
  negs.reserve(node_inputs.size());
  for (const NetLit& l : node_inputs) {
    negs.push_back(l.negative());
  }
  const std::size_t nout = node.outputs().size();

  auto expected = [&](std::span<const uint64_t> tin, std::size_t npts) -> std::array<uint64_t, 2> {
    std::array<uint64_t, 2> e{0ULL, 0ULL};
    std::array<bool, 3> v{false, false, false};
    for (std::size_t t = 0; t < npts; ++t) {
      for (std::size_t j = 0; j < tin.size(); ++j) {
        v[j] = (((tin[j] >> t) & 1ULL) == 1ULL) ^ negs[j];
      }
      const auto outs = gate_eval(node.gate(), std::span<const bool>(v).first(tin.size()));
      for (std::size_t oi = 0; oi < nout; ++oi) {
        if (outs[oi]) {
          e[oi] |= (1ULL << t);
        }
      }
    }
    return e;
  };

  auto pick = [&](std::span<const LeafVal> leaves,
                  uint64_t full,
                  const std::array<uint64_t, 2>& exp) -> std::optional<std::vector<uint32_t>> {
    std::vector<uint32_t> ch(nout, AR_NONE);
    for (std::size_t oi = 0; oi < nout; ++oi) {
      for (uint32_t c : cands[oi]) {
        const auto sim = ar_ttsim_exact(aig, c, leaves, full);
        if (sim.has_value() && *sim == exp[oi]) {
          ch[oi] = c;
          break;
        }
      }
      if (ch[oi] == AR_NONE) {
        return std::nullopt;
      }
    }
    return ch;
  };

  // 1. Default mode (`expl == 0`)
  {
    const uint64_t full = full_mask(k);
    std::vector<LeafVal> leaves;
    leaves.reserve(k);
    bool distinct = true;
    for (std::size_t j = 0; j < k; ++j) {
      const uint32_t n = inb[j] >> 1U;
      for (const LeafVal& prev : leaves) {
        if (prev.node == n) {
          distinct = false;
          break;
        }
      }
      const uint64_t m = kMask6[j] & full;
      leaves.push_back(LeafVal{n, (inb[j] & 1U) == 1U ? ((~m) & full) : m});
    }
    if (distinct) {
      std::vector<uint64_t> tin;
      tin.reserve(k);
      for (std::size_t j = 0; j < k; ++j) {
        tin.push_back(kMask6[j] & full);
      }
      const auto exp = expected(tin, std::size_t{1} << k);
      if (auto ch = pick(leaves, full, exp); ch.has_value()) {
        return GateBindResult{std::move(*ch), std::nullopt};
      }
    }
  }

  // 2. Explicit-leaf mode (`expl == 1`)
  std::vector<std::vector<uint32_t>> trial_cuts;
  {
    std::vector<uint32_t> in_cut;
    in_cut.reserve(k);
    for (uint32_t b : inb) {
      const uint32_t nd = b >> 1U;
      if (nd != 0U) {
        in_cut.push_back(nd);
      }
    }
    std::sort(in_cut.begin(), in_cut.end());
    in_cut.erase(std::unique(in_cut.begin(), in_cut.end()), in_cut.end());
    if (!in_cut.empty() && in_cut.size() <= 6U) {
      trial_cuts.push_back(std::move(in_cut));
    } else if (in_cut.empty() && aig.maxvar() >= 1U) {
      trial_cuts.push_back(std::vector<uint32_t>{1U});
    }
  }
  for (const auto& cs : cands) {
    for (uint32_t c : cs) {
      for (auto& cut : lazy.get(aig, c >> 1U)) {
        if (!cut.empty() &&
            std::find(trial_cuts.begin(), trial_cuts.end(), cut) == trial_cuts.end()) {
          trial_cuts.push_back(std::move(cut));
        }
      }
    }
  }
  std::stable_sort(
      trial_cuts.begin(),
      trial_cuts.end(),
      [](const std::vector<uint32_t>& lhs, const std::vector<uint32_t>& rhs) {
        return lhs.size() < rhs.size();
      });

  for (const auto& cut : trial_cuts) {
    const std::size_t nl = cut.size();
    if (nl == 0U || nl > 6U) {
      continue;
    }
    const uint64_t full = full_mask(nl);
    std::vector<LeafVal> leaves;
    leaves.reserve(nl);
    for (std::size_t j = 0; j < nl; ++j) {
      leaves.push_back(LeafVal{cut[j], kMask6[j] & full});
    }
    std::vector<uint64_t> tin;
    tin.reserve(k);
    bool ok = true;
    for (std::size_t j = 0; j < k; ++j) {
      const auto t = ar_ttsim_exact(aig, inb[j], leaves, full);
      if (!t.has_value()) {
        ok = false;
        break;
      }
      tin.push_back(*t);
    }
    if (!ok) {
      continue;
    }
    const auto exp = expected(tin, std::size_t{1} << nl);
    if (auto ch = pick(leaves, full, exp); ch.has_value()) {
      std::vector<uint32_t> expl_lits;
      expl_lits.reserve(nl);
      for (uint32_t n : cut) {
        expl_lits.push_back(2U * n);
      }
      return GateBindResult{std::move(*ch), std::move(expl_lits)};
    }
  }
  return std::nullopt;
}

[[nodiscard]] Sig lsig(std::span<const Sig> asig, uint32_t l) noexcept {
  const Sig& x = asig[static_cast<std::size_t>(l >> 1U)];
  return (l & 1U) == 1U ? sig_not(x) : x;
}

}  // namespace

std::optional<uint64_t> ar_ttsim_exact(
    const RawAig& aig,
    uint32_t lit,
    std::span<const LeafVal> leaves,
    uint64_t all) {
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
      const auto mn_span = std::span<const uint32_t>(mn).first(nm);
      const auto mv_span = std::span<const uint64_t>(mv).first(nm);
      const auto va_opt = ttsim_lookup(a >> 1U, leaves, mn_span, mv_span);
      const auto vb_opt = ttsim_lookup(b >> 1U, leaves, mn_span, mv_span);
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

  const auto mn_span = std::span<const uint32_t>(mn).first(nm);
  const auto mv_span = std::span<const uint64_t>(mv).first(nm);
  const auto v_opt = ttsim_lookup(lit >> 1U, leaves, mn_span, mv_span);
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
  std::map<uint32_t, uint32_t> node_to_net;

  for (std::size_t i = 0; i < n_in; ++i) {
    const uint32_t net = static_cast<uint32_t>(bind.size());
    const uint32_t nd = static_cast<uint32_t>(i + 1U);
    bind.push_back(2U * nd);
    in_net.push_back(net);
    node_to_net.emplace(nd, net);
  }

  std::vector<uint32_t> out_ref;
  out_ref.reserve(n_out);
  for (uint32_t olit : aig.outs) {
    if (olit <= 1U) {
      out_ref.push_back(AR_NONE);
    } else {
      const uint32_t nd = olit >> 1U;
      uint32_t net = 0U;
      if (const auto it = node_to_net.find(nd); it != node_to_net.end()) {
        net = it->second;
      } else {
        net = static_cast<uint32_t>(bind.size());
        bind.push_back(2U * nd);
        node_to_net.emplace(nd, net);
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

Expected<std::vector<uint8_t>, std::string> emit_art(
    const RawAig& aig,
    SpecKind spec,
    const Circuit& circuit,
    std::span<const ArtCone> art_cones,
    std::span<const ArtOp> art_ops) {
  if (static_cast<std::size_t>(aig.n_in) != circuit.inputs().size() ||
      aig.outs.size() != circuit.outputs().size()) {
    return make_unexpected(std::string("AIG / Circuit interface mismatch during ART emission"));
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

  // Canonical signature -> AIG literals (deterministic std::map)
  std::map<Sig, std::vector<uint32_t>> sigmap;
  for (std::size_t v = 0; v <= maxvar; ++v) {
    const Sig& s = asig[v];
    if ((s[0] & 1ULL) == 1ULL) {
      sigmap[sig_not(s)].push_back(2U * static_cast<uint32_t>(v) + 1U);
    } else {
      sigmap[s].push_back(2U * static_cast<uint32_t>(v));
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
  std::map<std::size_t, uint32_t> pref;
  const auto c_outputs = circuit.outputs();
  for (std::size_t j = 0; j < c_outputs.size(); ++j) {
    const uint32_t raw_out = aig.outs[j];
    if (spec == SpecKind::Miter && raw_out <= 1U) {
      continue;
    }
    pref.insert_or_assign(
        c_outputs[j].net(), raw_out ^ (c_outputs[j].negative() ? 1U : 0U));
  }

  LazyCuts lazy(6, 160);
  std::map<std::size_t, uint32_t> forced;
  std::vector<uint32_t> bind(nn, AR_NONE);
  std::vector<std::optional<std::vector<uint32_t>>> explicit_leaves(circuit.nodes().size());

  auto map_lookup = [](const std::map<std::size_t, uint32_t>& m,
                       std::size_t key) -> std::optional<uint32_t> {
    if (const auto it = m.find(key); it != m.end()) {
      return it->second;
    }
    return std::nullopt;
  };

  auto cand_of = [&](std::size_t onet,
                     const std::map<std::size_t, uint32_t>& forced_map) -> std::vector<uint32_t> {
    const Sig& s = nsig[onet];
    const bool flip = (s[0] & 1ULL) == 1ULL;
    const Sig cs = flip ? sig_not(s) : s;
    const uint32_t neg = flip ? 1U : 0U;

    std::vector<uint32_t> c;
    if (const auto it = sigmap.find(cs); it != sigmap.end()) {
      c.reserve(it->second.size());
      for (uint32_t l : it->second) {
        c.push_back(l ^ neg);
      }
    }
    c.erase(
        std::remove_if(
            c.begin(),
            c.end(),
            [&](uint32_t l) { return (l >> 1U) <= aig.n_in && l > 1U; }),
        c.end());

    const std::array<std::optional<uint32_t>, 3> wants = {
        circuit.hint(onet),
        map_lookup(pref, onet),
        map_lookup(forced_map, onet),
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
        if (forced.contains(o)) {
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
            if (const auto fit = forced.find(outs[oi]); fit != forced.end()) {
              restricted.push_back(std::vector<uint32_t>{fit->second});
            } else {
              restricted.push_back(cands[oi]);
            }
          }
          res = try_gate(aig, node, inb, restricted, lazy);
        } else {
          res = try_gate(aig, node, inb, cands, lazy);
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
    for (const auto& [onet, want_b] : pref) {
      if (bind[onet] != want_b) {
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
      forced.insert_or_assign(onet, want_b);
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
        if (const auto fit = forced.find(o); fit != forced.end()) {
          restricted_cands.push_back(std::vector<uint32_t>{fit->second});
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
          if (try_gate(aig, node, inb2, restricted_cands, lazy).has_value()) {
            new_forced.emplace_back(lnet, alt);
            progress = true;
            found_alt = true;
            break;
          }
        }
      }
    }

    for (const auto& [n, l] : new_forced) {
      forced.insert_or_assign(n, l);
    }
    if (!progress) {
      break;
    }
  }

  // 4. Map VarId -> NetId and filter needed gates
  const std::vector<VarId> vars = init_vars(circuit);
  VarMap<uint32_t> v2n;
  for (std::size_t net = 0; net < vars.size(); ++net) {
    v2n.insert_or_assign(vars[net], static_cast<uint32_t>(net));
  }

  auto net_of = [&](VarId v) -> Expected<uint32_t, std::string> {
    const auto idx = v2n.find_idx(v);
    if (!idx.has_value()) {
      return make_unexpected("unknown VarId " + std::to_string(v) + " during ART emission");
    }
    return v2n.at_idx(*idx);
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
      return make_unexpected(rnet_res.take_error());
    }
    std::vector<uint32_t> vs;
    for (VarId v : cone.ops) {
      auto n_res = net_of(v);
      if (!n_res.has_value()) {
        return make_unexpected(n_res.take_error());
      }
      const uint32_t n = n_res.value();
      if (has_rule(n)) {
        vs.push_back(n);
      }
    }
    if (!vs.empty()) {
      cones_enc.push_back(EncCone{rnet_res.value(), std::move(vs)});
    }
  }

  std::vector<uint32_t> main_ops;
  for (const ArtOp& op : art_ops) {
    auto n_res = net_of(op.var);
    if (!n_res.has_value()) {
      return make_unexpected(n_res.take_error());
    }
    const uint32_t n = n_res.value();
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
      return make_unexpected(
          "output " + std::to_string(j) + " binding mismatch: net=" + std::to_string(net) +
          " bind=0x" + hex_u32(b) + " r=0x" + hex_u32(r) + " olit=" + std::to_string(raw_out));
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
      return make_unexpected(
          "failed to bind required gate node " + std::to_string(ni) + " (" +
          gate_name(node.gate()) + ")");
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
    return make_unexpected(std::string("ART certificate byte size overflow"));
  }
  bytes.reserve(*nbytes);
  for (uint32_t word : w) {
    append_u32_le(bytes, word);
  }
  return bytes;
}

}  // namespace arisca
