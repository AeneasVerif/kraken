#include "circuit.hpp"

#include <algorithm>
#include <array>
#include <cstddef>
#include <cstdint>
#include <optional>
#include <span>
#include <utility>
#include <vector>

namespace arisca {
namespace {

class PartialSim {
 public:
  explicit PartialSim(const Circuit& circuit ARISCA_LIFETIMEBOUND)
      : circuit_(circuit), vals_(circuit.nets().size(), 0U) {}

  [[nodiscard]] uint8_t eval_tt(
      std::span<const NetId> input_nets,
      std::span<const NetId> internal_nets,
      NetId root) {
    static constexpr std::array<uint8_t, 3> kRowMasks = {0xAAU, 0xCCU, 0xF0U};
    const std::size_t k = input_nets.size();
    const uint8_t row_mask = (k == 2U) ? 0x0FU : 0xFFU;
    vals_[0] = 0U;
    for (std::size_t i = 0; i < k; ++i) {
      vals_[input_nets[i]] = kRowMasks[i] & row_mask;
    }
    for (const NetId net : internal_nets) {
      if (const auto nid = circuit_.nets_at(net).driver(); nid.has_value()) {
        const Node& node = circuit_.nodes_at(*nid);
        const auto node_inputs = node.inputs();
        std::array<uint8_t, 3> in_v{};
        for (std::size_t idx = 0; idx < node_inputs.size(); ++idx) {
          const NetLit lit = node_inputs[idx];
          const uint8_t v = vals_[lit.net()];
          in_v[idx] = lit.negative() ? static_cast<uint8_t>((~v) & row_mask) : v;
        }
        uint8_t o0 = 0U;
        uint8_t o1 = 0U;
        const uint8_t a = in_v[0];
        const uint8_t b = in_v[1];
        const uint8_t c = in_v[2];
        switch (node.gate()) {
          case Gate::And:
            o0 = a & b;
            break;
          case Gate::Or:
            o0 = a | b;
            break;
          case Gate::Xor:
            o0 = a ^ b;
            break;
          case Gate::Xor3:
            o0 = a ^ b ^ c;
            break;
          case Gate::Maj:
            o0 = (a & b) | (b & c) | (a & c);
            break;
          case Gate::HalfAdder:
            o0 = a & b;
            o1 = a ^ b;
            break;
          case Gate::FullAdder:
            o0 = (a & b) | (b & c) | (a & c);
            o1 = a ^ b ^ c;
            break;
        }
        const auto node_outputs = node.outputs();
        vals_[node_outputs[0]] = o0;
        if (node_outputs.size() > 1U) {
          vals_[node_outputs[1]] = o1;
        }
      }
    }
    return vals_[root] & row_mask;
  }

  [[nodiscard]] DfsScratch& dfs_scratch() noexcept ARISCA_LIFETIMEBOUND { return scratch_; }

 private:
  const Circuit& circuit_;
  std::vector<uint8_t> vals_;
  DfsScratch scratch_;
};

enum class StrategyKind : uint8_t {
  Xor,
  And,
  Xor3,
  Maj,
};

[[nodiscard]] constexpr std::size_t strategy_cut_size(StrategyKind s) noexcept {
  switch (s) {
    case StrategyKind::Xor:
    case StrategyKind::And:
      return 2;
    case StrategyKind::Xor3:
    case StrategyKind::Maj:
      return 3;
  }
  return 0;
}

[[nodiscard]] constexpr Gate strategy_gate(StrategyKind s) noexcept {
  switch (s) {
    case StrategyKind::Xor:
      return Gate::Xor;
    case StrategyKind::And:
      return Gate::And;
    case StrategyKind::Xor3:
      return Gate::Xor3;
    case StrategyKind::Maj:
      return Gate::Maj;
  }
  return Gate::And;
}

struct MatchResult {
  bool output_negated{false};
  std::array<bool, 3> input_negations{};
};

constexpr uint16_t kNoMatch = 0xFFFFU;

consteval std::array<uint16_t, 16> make_and_lut() noexcept {
  std::array<uint16_t, 16> lut{};
  for (uint16_t& x : lut) {
    x = kNoMatch;
  }
  for (uint8_t mask = 0U; mask < 4U; ++mask) {
    for (uint8_t out_neg = 0U; out_neg < 2U; ++out_neg) {
      uint8_t tt = 0U;
      for (uint8_t i = 0U; i < 4U; ++i) {
        const bool v0 = ((i & 1U) != 0U) != ((mask & 1U) != 0U);
        const bool v1 = (((i >> 1U) & 1U) != 0U) != (((mask >> 1U) & 1U) != 0U);
        if ((v0 && v1) != (out_neg != 0U)) {
          tt |= static_cast<uint8_t>(1U << i);
        }
      }
      if (lut[tt] == kNoMatch) {
        lut[tt] = static_cast<uint16_t>((static_cast<uint16_t>(out_neg) << 3U) | mask);
      }
    }
  }
  return lut;
}

consteval std::array<uint16_t, 256> make_maj_lut() noexcept {
  std::array<uint16_t, 256> lut{};
  for (uint16_t& x : lut) {
    x = kNoMatch;
  }
  for (uint8_t mask = 0U; mask < 8U; ++mask) {
    for (uint8_t out_neg = 0U; out_neg < 2U; ++out_neg) {
      uint8_t tt = 0U;
      for (uint8_t i = 0U; i < 8U; ++i) {
        const uint8_t c0 = (((i & 1U) != 0U) != ((mask & 1U) != 0U)) ? 1U : 0U;
        const uint8_t c1 = ((((i >> 1U) & 1U) != 0U) != (((mask >> 1U) & 1U) != 0U)) ? 1U : 0U;
        const uint8_t c2 = ((((i >> 2U) & 1U) != 0U) != (((mask >> 2U) & 1U) != 0U)) ? 1U : 0U;
        if (((c0 + c1 + c2) >= 2U) != (out_neg != 0U)) {
          tt |= static_cast<uint8_t>(1U << i);
        }
      }
      if (lut[tt] == kNoMatch) {
        lut[tt] = static_cast<uint16_t>((static_cast<uint16_t>(out_neg) << 3U) | mask);
      }
    }
  }
  return lut;
}

inline constexpr std::array<uint16_t, 16> kAndLut = make_and_lut();
inline constexpr std::array<uint16_t, 256> kMajLut = make_maj_lut();

[[nodiscard]] inline std::optional<MatchResult> match_tt(
    StrategyKind s,
    uint8_t tt) noexcept {
  switch (s) {
    case StrategyKind::Xor:
      if (tt == 0x06U) return MatchResult{false, {false, false, false}};
      if (tt == 0x09U) return MatchResult{true, {false, false, false}};
      return std::nullopt;
    case StrategyKind::And: {
      const uint16_t code = kAndLut[tt & 0x0FU];
      if (code == kNoMatch) return std::nullopt;
      return MatchResult{
          (code & 8U) != 0U,
          {(code & 1U) != 0U, (code & 2U) != 0U, false},
      };
    }
    case StrategyKind::Xor3:
      if (tt == 0x96U) return MatchResult{false, {false, false, false}};
      if (tt == 0x69U) return MatchResult{true, {false, false, false}};
      return std::nullopt;
    case StrategyKind::Maj: {
      const uint16_t code = kMajLut[tt];
      if (code == kNoMatch) return std::nullopt;
      return MatchResult{
          (code & 8U) != 0U,
          {(code & 1U) != 0U, (code & 2U) != 0U, (code & 4U) != 0U},
      };
    }
  }
  return std::nullopt;
}

struct GateMatch {
  Cone cone;
  bool output_negated{false};
  std::array<bool, 3> input_negations{};
  Gate gate{Gate::And};
};

struct MatchCutReq {
  const Circuit& circuit;
  NetId root{0};
  const SmallCut& cut;
  StrategyKind strategy{StrategyKind::Xor};
};

[[nodiscard]] std::optional<GateMatch> try_match_cut(
    const MatchCutReq& req,
    PartialSim& sim) {
  const std::size_t k = strategy_cut_size(req.strategy);
  if (req.cut.len() != k || req.cut.contains(req.root)) {
    return std::nullopt;
  }
  Cone cone = req.circuit.get_dfs_cone_scratch(
      req.root, [&req](NetId n) { return req.cut.contains(n); }, sim.dfs_scratch());
  // Crucial guard: cone must actually depend on all `k` cut leaves (no constant/vacuous leaf)
  if (cone.inputs.size() != k ||
      std::find(cone.inputs.begin(), cone.inputs.end(), NetId{0}) != cone.inputs.end()) {
    return std::nullopt;
  }
  const uint8_t tt = sim.eval_tt(cone.inputs, cone.nets, req.root);
  const auto matched = match_tt(req.strategy, tt);
  if (!matched.has_value()) {
    return std::nullopt;
  }
  return GateMatch{
      std::move(cone),
      matched->output_negated,
      matched->input_negations,
      strategy_gate(req.strategy),
  };
}

[[nodiscard]] std::optional<uint32_t> flip_hint_lsb(
    std::optional<uint32_t> h,
    bool flip) noexcept {
  if (h.has_value() && flip) {
    return *h ^ 1U;
  }
  return h;
}

struct MatchEntry {
  Gate gate{Gate::And};
  uint8_t n_in{0};
  uint8_t n_out{1};
  std::array<NetId, 3> inputs{};
  std::array<bool, 3> input_negations{};
  std::array<NetId, 2> roots{};
};

struct ReconstructReq {
  const Circuit& circuit;
  std::span<const MatchEntry> entries;
  std::span<const uint8_t> negated_outputs;
  std::span<const std::size_t> match_lookup;
  std::span<const uint8_t> output_nets;
  bool simplify_ha_and{false};
};

[[nodiscard]] ARISCA_NOINLINE Circuit reconstruct_circuit(const ReconstructReq& req) {
  const Circuit& circuit = req.circuit;
  const std::size_t num_nets = circuit.nets().size();
  Circuit new_circuit = Circuit::empty();
  if (num_nets == 0U) {
    return new_circuit;
  }
  std::vector<NetId> net_map(num_nets, SIZE_MAX);
  net_map[0] = 0;
  for (const NetId in_net : circuit.inputs()) {
    const NetId new_in = new_circuit.add_input();
    new_circuit.set_hint(new_in, circuit.hint(in_net));
    net_map[in_net] = new_in;
  }

  std::vector<std::pair<NetId, uint8_t>> stk;
  for (const NetLit& out_lit : circuit.outputs()) {
    const NetId root_id = out_lit.net();
    if (net_map[root_id] == SIZE_MAX) {
      stk.clear();
      stk.emplace_back(root_id, uint8_t{0});
      while (!stk.empty()) {
        const auto [net_id, state] = stk.back();
        stk.pop_back();
        if (net_map[net_id] != SIZE_MAX) {
          continue;
        }
        if (state == uint8_t{0}) {
          stk.emplace_back(net_id, uint8_t{1});
          if (req.match_lookup[net_id] != SIZE_MAX) {
            const MatchEntry& e = req.entries[req.match_lookup[net_id]];
            for (std::size_t i = e.n_in; i > 0U; --i) {
              const NetId child = e.inputs[i - 1U];
              if (net_map[child] == SIZE_MAX) {
                stk.emplace_back(child, uint8_t{0});
              }
            }
          } else {
            const std::optional<NodeId> driver = circuit.nets_at(net_id).driver();
            if (!driver.has_value()) {
              __builtin_trap();
            }
            const auto orig_inputs = circuit.nodes_at(*driver).inputs();
            for (std::size_t i = orig_inputs.size(); i > 0U; --i) {
              const NetId child = orig_inputs[i - 1U].net();
              if (net_map[child] == SIZE_MAX) {
                stk.emplace_back(child, uint8_t{0});
              }
            }
          }
          continue;
        }

        if (req.match_lookup[net_id] != SIZE_MAX) {
          const MatchEntry& e = req.entries[req.match_lookup[net_id]];
          std::array<NetLit, 3> inputs{};
          for (std::size_t i = 0; i < e.n_in; ++i) {
            const NetId n = e.inputs[i];
            inputs[i] = NetLit{
                net_map[n],
                e.input_negations[i] != (req.negated_outputs[n] != 0U),
            };
          }
          const std::array<NetId, 2> outs =
              new_circuit.add_gate(e.gate, std::span<const NetLit>{inputs}.first(e.n_in));
          for (std::size_t oi = 0; oi < e.n_out; ++oi) {
            const NetId orig = e.roots[oi];
            new_circuit.set_hint(
                outs[oi],
                flip_hint_lsb(circuit.hint(orig), req.negated_outputs[orig] != 0U));
            net_map[orig] = outs[oi];
          }
          continue;
        }

        const std::optional<NodeId> driver = circuit.nets_at(net_id).driver();
        if (!driver.has_value()) {
          __builtin_trap();
        }
        const Node& node = circuit.nodes_at(*driver);
        const auto orig_inputs = node.inputs();
        const std::size_t n_in = orig_inputs.size();
        std::array<NetLit, 3> inputs{};
        for (std::size_t i = 0U; i < n_in; ++i) {
          const NetLit lit = orig_inputs[i];
          inputs[i] = NetLit{
              net_map[lit.net()],
              lit.negative() != (req.negated_outputs[lit.net()] != 0U),
          };
        }

        // Safe HalfAdder simplification `(s & !c) -> s`, `(!s & c) -> c`, `(!s & !c) -> !a & !b`
        if (req.simplify_ha_and &&
            node.gate() == Gate::And &&
            n_in >= 2U &&
            inputs[0].net() != inputs[1].net() &&
            req.output_nets[net_id] == 0U) {
          const std::optional<NodeId> d1 = new_circuit.nets_at(inputs[0].net()).driver();
          const std::optional<NodeId> d2 = new_circuit.nets_at(inputs[1].net()).driver();
          if (d1.has_value() && d2.has_value() && *d1 == *d2 &&
              new_circuit.nodes_at(*d1).gate() == Gate::HalfAdder) {
            const Node& ha_node = new_circuit.nodes_at(*d1);
            NetLit s_lit = inputs[0];
            NetLit c_lit = inputs[1];
            if (s_lit.net() == ha_node.outputs()[0]) {
              std::swap(s_lit, c_lit);
            }
            if (!s_lit.negative() && c_lit.negative()) {
              net_map[net_id] = s_lit.net();
              continue;
            }
            if (s_lit.negative() && !c_lit.negative()) {
              net_map[net_id] = c_lit.net();
              continue;
            }
            if (s_lit.negative() && c_lit.negative()) {
              const auto ha_inputs = ha_node.inputs();
              std::array<NetLit, 3> hop_inputs{};
              for (std::size_t i = 0U; i < ha_inputs.size(); ++i) {
                hop_inputs[i] = NetLit{ha_inputs[i].net(), !ha_inputs[i].negative()};
              }
              const NetId out = new_circuit.add_gate(
                  Gate::And, std::span<const NetLit>{hop_inputs}.first(ha_inputs.size()))[0];
              new_circuit.set_hint(
                  out,
                  flip_hint_lsb(circuit.hint(net_id), req.negated_outputs[net_id] != 0U));
              net_map[net_id] = out;
              continue;
            }
          }
        }

        const std::array<NetId, 2> outs =
            new_circuit.add_gate(node.gate(), std::span<const NetLit>{inputs}.first(n_in));
        const auto orig_outputs = node.outputs();
        for (std::size_t i = 0; i < orig_outputs.size(); ++i) {
          const NetId orig = orig_outputs[i];
          const NetId mapped = outs[i];
          new_circuit.set_hint(
              mapped,
              flip_hint_lsb(circuit.hint(orig), req.negated_outputs[orig] != 0U));
          net_map[orig] = mapped;
        }
      }
    }
    new_circuit.set_output(
        net_map[root_id],
        out_lit.negative() != (req.negated_outputs[root_id] != 0U));
  }
  return new_circuit;
}

[[nodiscard]] ARISCA_NOINLINE Circuit extract_generic(const Circuit& circuit, StrategyKind strategy) {
  std::vector<MatchEntry> entries;
  const std::size_t num_nets = circuit.nets().size();
  std::vector<uint8_t> negated_outputs(num_nets, 0U);
  std::vector<std::size_t> match_lookup(num_nets, SIZE_MAX);
  {
    PartialSim sim(circuit);
    const CutDb cut_db = circuit.get_cuts(strategy_cut_size(strategy), 20);
    for (NetId root = 1; root < num_nets; ++root) {
      for (const SmallCut& cut : cut_db.cuts(root)) {
        const MatchCutReq mreq{circuit, root, cut, strategy};
        if (auto m = try_match_cut(mreq, sim); m.has_value()) {
          MatchEntry e;
          e.gate = m->gate;
          e.n_in = static_cast<uint8_t>(m->cone.inputs.size());
          e.n_out = 1U;
          for (std::size_t i = 0; i < e.n_in; ++i) {
            e.inputs[i] = m->cone.inputs[i];
          }
          e.input_negations = m->input_negations;
          e.roots[0] = m->cone.root;
          if (m->output_negated) {
            negated_outputs[root] = 1U;
          }
          match_lookup[root] = entries.size();
          entries.push_back(e);
          break;
        }
      }
    }
  }

  return reconstruct_circuit(
      ReconstructReq{circuit, entries, negated_outputs, match_lookup, {}, false});
}

struct AdderMatch {
  GateMatch sum;
  GateMatch carry;
  Gate gate{Gate::HalfAdder};
};

class CutGroupMap {
 public:
  struct Entry {
    SmallCut key;
    std::vector<GateMatch> matches;
  };

  static constexpr uint32_t kEmpty = 0xFFFFFFFFU;

  [[nodiscard]] std::vector<GateMatch>& get_or_add(const SmallCut& cut) {
    if (buckets_.empty() || (entries_.size() + 1U) * 2U > buckets_.size()) {
      rehash(buckets_.empty() ? 64U : buckets_.size() * 2U);
    }
    const std::size_t mask = buckets_.size() - 1U;
    std::size_t slot = hash_cut(cut) & mask;
    while (buckets_[slot] != kEmpty) {
      const uint32_t idx = buckets_[slot];
      if (entries_[idx].key == cut) {
        return entries_[idx].matches;
      }
      slot = (slot + 1U) & mask;
    }
    const uint32_t idx = static_cast<uint32_t>(entries_.size());
    entries_.push_back(Entry{cut, {}});
    buckets_[slot] = idx;
    return entries_.back().matches;
  }

  [[nodiscard]] std::vector<uint32_t> sorted_indices() const {
    std::vector<uint32_t> order(entries_.size());
    for (std::size_t i = 0; i < entries_.size(); ++i) {
      order[i] = static_cast<uint32_t>(i);
    }
    std::sort(order.begin(), order.end(), [&](uint32_t a, uint32_t b) {
      return entries_[a].key < entries_[b].key;
    });
    return order;
  }

  [[nodiscard]] const std::vector<Entry>& entries() const noexcept { return entries_; }

 private:
  [[nodiscard]] static std::size_t hash_cut(const SmallCut& c) noexcept {
    uint64_t h = 0x9E3779B97F4A7C15ULL ^ static_cast<uint64_t>(c.len());
    for (NetId n : c.as_span()) {
      uint64_t x = static_cast<uint64_t>(n);
      x = (x ^ (x >> 30U)) * 0xBF58476D1CE4E5B9ULL;
      h ^= x + 0x9E3779B97F4A7C15ULL + (h << 6U) + (h >> 2U);
    }
    h ^= h >> 30U;
    h *= 0xBF58476D1CE4E5B9ULL;
    return static_cast<std::size_t>(h ^ (h >> 31U));
  }

  void rehash(std::size_t new_cap) {
    buckets_.assign(new_cap, kEmpty);
    const std::size_t mask = new_cap - 1U;
    for (uint32_t idx = 0; idx < static_cast<uint32_t>(entries_.size()); ++idx) {
      std::size_t slot = hash_cut(entries_[idx].key) & mask;
      while (buckets_[slot] != kEmpty) {
        slot = (slot + 1U) & mask;
      }
      buckets_[slot] = idx;
    }
  }

  std::vector<uint32_t> buckets_;
  std::vector<Entry> entries_;
};

ARISCA_NOINLINE void collect_adder_candidates(
    const Circuit& circuit,
    CutGroupMap& fa_candidates,
    CutGroupMap& ha_candidates) {
  const std::size_t num_nets = circuit.nets().size();
  PartialSim sim(circuit);
  const CutDb cut_db = circuit.get_cuts(3, 20);
  for (NetId root = 1; root < num_nets; ++root) {
    for (const SmallCut& cut : cut_db.cuts(root)) {
      if (cut.len() == 2U) {
        for (const StrategyKind strat : {StrategyKind::Xor, StrategyKind::And}) {
          const MatchCutReq mreq{circuit, root, cut, strat};
          if (auto m = try_match_cut(mreq, sim); m.has_value()) {
            ha_candidates.get_or_add(cut).push_back(std::move(*m));
            break;
          }
        }
      } else if (cut.len() == 3U) {
        for (const StrategyKind strat : {StrategyKind::Xor3, StrategyKind::Maj}) {
          const MatchCutReq mreq{circuit, root, cut, strat};
          if (auto m = try_match_cut(mreq, sim); m.has_value()) {
            fa_candidates.get_or_add(cut).push_back(std::move(*m));
            break;
          }
        }
      }
    }
  }
}

struct AdderBuildReq {
  const Circuit& circuit;
  std::span<const AdderMatch> matches;
  std::span<const uint8_t> output_nets;
};

[[nodiscard]] inline Circuit build_adder_circuit(const AdderBuildReq& req) {
  const std::size_t num_nets = req.circuit.nets().size();
  std::vector<MatchEntry> entries;
  entries.reserve(req.matches.size());
  std::vector<std::size_t> match_lookup(num_nets, SIZE_MAX);
  std::vector<uint8_t> negated_outputs(num_nets, 0U);
  for (std::size_t idx = 0; idx < req.matches.size(); ++idx) {
    const AdderMatch& m = req.matches[idx];
    match_lookup[m.sum.cone.root] = idx;
    match_lookup[m.carry.cone.root] = idx;
    if (m.carry.output_negated) {
      negated_outputs[m.carry.cone.root] = 1U;
    }
    const std::size_t n_in = gate_n_inputs(m.gate);
    std::size_t diff_count = 0;
    for (std::size_t i = 0; i < n_in; ++i) {
      if (m.sum.input_negations[i] != m.carry.input_negations[i]) {
        ++diff_count;
      }
    }
    if (m.sum.output_negated != ((diff_count % 2U) != 0U)) {
      negated_outputs[m.sum.cone.root] = 1U;
    }
    MatchEntry e;
    e.gate = m.gate;
    e.n_in = static_cast<uint8_t>(m.carry.cone.inputs.size());
    e.n_out = 2U;
    for (std::size_t i = 0; i < e.n_in; ++i) {
      e.inputs[i] = m.carry.cone.inputs[i];
    }
    e.input_negations = m.carry.input_negations;
    e.roots = {m.carry.cone.root, m.sum.cone.root};
    entries.push_back(e);
  }
  return reconstruct_circuit(
      ReconstructReq{req.circuit, entries, negated_outputs, match_lookup, req.output_nets, true});
}

[[nodiscard]] ARISCA_NOINLINE Circuit extract_adders(const Circuit& circuit) {
  const std::size_t num_nets = circuit.nets().size();
  std::vector<uint8_t> output_nets(num_nets, 0U);
  for (const NetLit& o : circuit.outputs()) {
    output_nets[o.net()] = 1U;
  }

  std::vector<AdderMatch> matches;
  {
    CutGroupMap fa_candidates;
    CutGroupMap ha_candidates;
    collect_adder_candidates(circuit, fa_candidates, ha_candidates);

    const LoadCsr load_csr = circuit.build_load_csr();
    std::vector<uint8_t> consumed_roots(num_nets, 0U);
    std::vector<uint32_t> node_stamp(circuit.nodes().size(), 0U);
    std::vector<uint32_t> net_stamp(num_nets, 0U);
    uint32_t stamp_gen = 0U;

    struct PairSpec {
      std::span<const GateMatch> ms;
      Gate sum_gate{Gate::Xor};
      Gate carry_gate{Gate::And};
      Gate adder_gate{Gate::HalfAdder};
    };

    const auto pair_adders = [&](const PairSpec& ps) {
      for (const GateMatch& s : ps.ms) {
        if (s.gate != ps.sum_gate || consumed_roots[s.cone.root] != 0U) {
          continue;
        }
        for (const GateMatch& c : ps.ms) {
          if (c.gate != ps.carry_gate ||
              s.cone.root == c.cone.root ||
              consumed_roots[c.cone.root] != 0U) {
            continue;
          }
          ++stamp_gen;
          if (stamp_gen == 0U) {
            std::fill(node_stamp.begin(), node_stamp.end(), 0U);
            std::fill(net_stamp.begin(), net_stamp.end(), 0U);
            stamp_gen = 1U;
          }
          for (const NodeId nid : s.cone.nodes) {
            node_stamp[nid] = stamp_gen;
          }
          for (const NodeId nid : c.cone.nodes) {
            node_stamp[nid] = stamp_gen;
          }

          const auto check_net = [&](NetId net) -> bool {
            if (net_stamp[net] == stamp_gen) {
              return true;
            }
            net_stamp[net] = stamp_gen;
            const bool is_out = output_nets[net] != 0U;
            const auto loads = load_csr.loads(net);
            if (net == s.cone.root || net == c.cone.root) {
              if (is_out) {
                return true;
              }
              for (const NodeId l : loads) {
                if (node_stamp[l] != stamp_gen) {
                  return true;
                }
              }
              return false;
            }
            if (is_out) {
              return false;
            }
            for (const NodeId l : loads) {
              if (node_stamp[l] != stamp_gen) {
                return false;
              }
            }
            return true;
          };

          bool valid_mffc = true;
          for (const NetId net : s.cone.nets) {
            if (!check_net(net)) {
              valid_mffc = false;
              break;
            }
          }
          if (valid_mffc) {
            for (const NetId net : c.cone.nets) {
              if (!check_net(net)) {
                valid_mffc = false;
                break;
              }
            }
          }
          if (!valid_mffc) {
            continue;
          }

          consumed_roots[s.cone.root] = 1U;
          consumed_roots[c.cone.root] = 1U;
          matches.push_back(AdderMatch{s, c, ps.adder_gate});
          break;
        }
      }
    };

    for (const uint32_t idx : fa_candidates.sorted_indices()) {
      const PairSpec ps{fa_candidates.entries()[idx].matches, Gate::Xor3, Gate::Maj, Gate::FullAdder};
      pair_adders(ps);
    }
    for (const uint32_t idx : ha_candidates.sorted_indices()) {
      const PairSpec ps{ha_candidates.entries()[idx].matches, Gate::Xor, Gate::And, Gate::HalfAdder};
      pair_adders(ps);
    }
  }

  const AdderBuildReq breq{circuit, matches, output_nets};
  return build_adder_circuit(breq);
}

}  // namespace

Circuit Circuit::empty() {
  Circuit c;
  c.nets_.emplace_back();  // net 0 reserved for constant false
  c.hints_.push_back(0U);
  return c;
}

NetId Circuit::add_input() {
  const NetId id = nets_.size();
  nets_.emplace_back();
  inputs_.push_back(id);
  hints_.push_back(kNoHint);
  return id;
}

std::array<NetId, 2> Circuit::add_gate(Gate gate, std::span<const NetLit> inputs) {
  const NodeId node_id = nodes_.size();
  const std::size_t n_out = gate_n_outputs(gate);
  std::array<NetId, 2> out_nets{};
  for (std::size_t i = 0; i < n_out; ++i) {
    const NetId net_id = nets_.size();
    nets_.emplace_back(node_id);
    hints_.push_back(kNoHint);
    out_nets[i] = net_id;
  }
  nodes_.emplace_back(gate, inputs, std::span<const NetId>{out_nets}.first(n_out));
  return out_nets;
}

void Circuit::set_output(NetId net, bool negative) {
  outputs_.emplace_back(net, negative);
}

LoadCsr Circuit::build_load_csr() const {
  const std::size_t nn = nets_.size();
  LoadCsr csr;
  csr.len.assign(nn, 0U);
  for (const Node& node : nodes_) {
    for (const NetLit lit : node.inputs()) {
      ++csr.len[lit.net()];
    }
  }
  csr.off.resize(nn);
  uint32_t total = 0U;
  for (std::size_t i = 0U; i < nn; ++i) {
    csr.off[i] = total;
    total += csr.len[i];
  }
  csr.pool.resize(static_cast<std::size_t>(total));
  std::vector<uint32_t> cur = csr.off;
  for (NodeId nid = 0U; nid < nodes_.size(); ++nid) {
    for (const NetLit lit : nodes_[nid].inputs()) {
      csr.pool[static_cast<std::size_t>(cur[lit.net()]++)] = nid;
    }
  }
  return csr;
}

ARISCA_NOINLINE Circuit Circuit::from_raw_aig(const RawAig& aig, SpecKind spec) {
  Circuit circuit = Circuit::empty();
  const std::size_t maxvar = static_cast<std::size_t>(aig.n_in) + aig.ands.size();
  circuit.reserve_storage(aig.ands.size() + 1U, maxvar + 2U);
  std::vector<NetId> var_to_net(maxvar + 1U, 0U);

  for (std::size_t i = 0; i < static_cast<std::size_t>(aig.n_in); ++i) {
    const NetId net = circuit.add_input();
    circuit.set_hint(net, 2U * (static_cast<uint32_t>(i) + 1U));
    var_to_net[i + 1U] = net;
  }

  const bool and_uses_const = std::any_of(
      aig.ands.begin(),
      aig.ands.end(),
      [](const AndGate& g) { return g.rhs0 <= 1U || g.rhs1 <= 1U; });
  const bool out_uses_const_non_miter =
      spec != SpecKind::Miter &&
      std::any_of(aig.outs.begin(), aig.outs.end(), [](uint32_t o) { return o <= 1U; });
  if ((and_uses_const || out_uses_const_non_miter) && aig.n_in >= 1U) {
    const NetId pi0 = var_to_net[1];
    const std::array<NetLit, 2> z_ins = {NetLit{pi0, false}, NetLit{pi0, true}};
    const NetId z = circuit.add_gate(Gate::And, z_ins)[0];
    circuit.set_hint(z, 0U);
    var_to_net[0] = z;
  }

  for (std::size_t k = 0; k < aig.ands.size(); ++k) {
    uint32_t r0 = aig.ands[k].rhs0;
    uint32_t r1 = aig.ands[k].rhs1;
    if (r0 < r1) {
      std::swap(r0, r1);
    }
    const std::size_t lhs_var = static_cast<std::size_t>(aig.n_in) + 1U + k;
    const NetId n0 = var_to_net[static_cast<std::size_t>(r0 >> 1U)];
    const NetId n1 = var_to_net[static_cast<std::size_t>(r1 >> 1U)];
    const std::array<NetLit, 2> g_ins = {
        NetLit{n0, (r0 & 1U) != 0U},
        NetLit{n1, (r1 & 1U) != 0U},
    };
    const NetId out = circuit.add_gate(Gate::And, g_ins)[0];
    circuit.set_hint(out, 2U * static_cast<uint32_t>(lhs_var));
    var_to_net[lhs_var] = out;
  }

  for (const uint32_t olit : aig.outs) {
    if (spec == SpecKind::Miter && olit <= 1U) {
      circuit.set_output(0, (olit & 1U) != 0U);
    } else {
      const NetId n = var_to_net[static_cast<std::size_t>(olit >> 1U)];
      circuit.set_output(n, (olit & 1U) != 0U);
    }
  }

  return circuit;
}

void Circuit::fixup_outputs_for_art(const RawAig& aig, SpecKind spec) {
  std::vector<uint32_t> desired_bind(
      std::max<std::size_t>(nets_.size(), 1U),
      kNoHint);
  desired_bind[0] = 0U;
  for (std::size_t i = 0; i < inputs_.size(); ++i) {
    desired_bind[inputs_[i]] = 2U * (static_cast<uint32_t>(i) + 1U);
  }

  for (std::size_t j = 0; j < outputs_.size(); ++j) {
    const uint32_t raw_out = aig.outs[j];
    if (spec == SpecKind::Miter && raw_out <= 1U) {
      continue;
    }
    const NetLit olit = outputs_[j];
    const NetId net = olit.net();
    const uint32_t want_b = raw_out ^ (olit.negative() ? 1U : 0U);
    const bool conflict =
        net < desired_bind.size() &&
        desired_bind[net] != kNoHint &&
        (desired_bind[net] != want_b || net == 0U);
    if (conflict) {
      const std::array<NetLit, 2> buf_ins = {olit, olit};
      const NetId buf = add_gate(Gate::And, buf_ins)[0];
      set_hint(buf, raw_out);
      outputs_[j] = NetLit{buf, false};
      if (buf >= desired_bind.size()) {
        desired_bind.resize(nets_.size(), kNoHint);
      }
      desired_bind[buf] = raw_out;
    } else {
      if (net >= desired_bind.size()) {
        desired_bind.resize(nets_.size(), kNoHint);
      }
      desired_bind[net] = want_b;
    }
  }
}

ARISCA_NOINLINE CutDb Circuit::get_cuts(
    std::size_t cut_size,
    std::size_t cut_limit) const {
  const std::size_t net_num = nets_.size();
  CutDb db;
  db.off.assign(net_num, 0U);
  db.len.assign(net_num, 0U);
  db.pool.reserve(net_num * 2U);
  std::vector<uint8_t> is_input(net_num, 0U);
  for (const NetId inp : inputs_) {
    is_input[inp] = 1U;
  }

  std::vector<SmallCut> cur;
  std::vector<SmallCut> next;

  const auto merge_into = [&](std::span<const SmallCut> c1,
                              std::span<const SmallCut> c2,
                              std::vector<SmallCut>& res) {
    res.clear();
    for (const SmallCut& a : c1) {
      for (const SmallCut& b : c2) {
        const auto merged = a.union_bounded(b, cut_size);
        if (!merged.has_value()) {
          continue;
        }
        const bool subsumed = std::any_of(
            res.begin(),
            res.end(),
            [&](const SmallCut& c) { return c.is_subset(*merged); });
        if (!subsumed) {
          res.push_back(*merged);
        }
      }
    }
    std::sort(res.begin(), res.end());
    if (res.size() > cut_limit) {
      res.resize(cut_limit);
    }
  };

  for (NetId net = 0; net < net_num; ++net) {
    const uint32_t base = static_cast<uint32_t>(db.pool.size());
    if (is_input[net] != 0U) {
      db.pool.push_back(SmallCut::singleton(net));
    } else if (const auto node_id = nets_[net].driver(); node_id.has_value()) {
      const Node& node = nodes_[*node_id];
      if (node.outputs().size() > 1U) {
        db.pool.push_back(SmallCut::singleton(net));
      } else {
        const auto ins = node.inputs();
        if (ins.empty()) {
          db.pool.push_back(SmallCut::empty());
        } else {
          const auto first_cuts = db.cuts(ins[0].net());
          cur.assign(first_cuts.begin(), first_cuts.end());
          for (const NetLit& lit : ins.subspan(1)) {
            merge_into(cur, db.cuts(lit.net()), next);
            std::swap(cur, next);
            if (cur.empty()) {
              break;
            }
          }
          db.pool.insert(db.pool.end(), cur.begin(), cur.end());
        }
        db.pool.push_back(SmallCut::singleton(net));
      }
    } else {
      db.pool.push_back(SmallCut::empty());
    }
    db.off[net] = base;
    db.len[net] = static_cast<uint32_t>(db.pool.size()) - base;
  }

  return db;
}

ARISCA_NOINLINE Circuit Circuit::apply_extractions(std::span<const ExtractPass> passes) const {
  if (passes.empty()) {
    return *this;
  }
  const auto run_pass = [](const Circuit& c, ExtractPass pass) -> Circuit {
    switch (pass) {
      case ExtractPass::Adder:
        return extract_adders(c);
      case ExtractPass::Xor3:
        return extract_generic(c, StrategyKind::Xor3);
      case ExtractPass::Maj:
        return extract_generic(c, StrategyKind::Maj);
      case ExtractPass::Xor:
        return extract_generic(c, StrategyKind::Xor);
    }
    return c;
  };

  Circuit cur = run_pass(*this, passes[0]);
  for (const ExtractPass pass : passes.subspan(1)) {
    cur = run_pass(cur, pass);
  }
  return cur;
}

}  // namespace arisca
