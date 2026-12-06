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

  [[nodiscard]] ARISCA_NOINLINE uint16_t eval_tt16(
      std::span<const NetId> input_nets,
      std::span<const NetId> internal_nets,
      NetId root) {
    static constexpr std::array<uint16_t, 4> kRowMasks = {
        0xAAAAU, 0xCCCCU, 0xF0F0U, 0xFF00U};
    const std::size_t k = input_nets.size();
    const uint16_t row_mask =
        (k == 2U) ? 0x000FU : ((k == 3U) ? 0x00FFU : 0xFFFFU);
    vals_[0] = 0U;
    for (std::size_t i = 0; i < k; ++i) {
      vals_[input_nets[i]] = kRowMasks[i] & row_mask;
    }
    for (const NetId net : internal_nets) {
      if (const auto nid = circuit_.nets_at(net).driver(); nid.has_value()) {
        const Node& node = circuit_.nodes_at(*nid);
        const auto node_inputs = node.inputs();
        std::array<uint16_t, 3> in_v{};
        for (std::size_t idx = 0; idx < node_inputs.size(); ++idx) {
          const NetLit lit = node_inputs[idx];
          const uint16_t v = vals_[lit.net()];
          in_v[idx] = lit.negative() ? static_cast<uint16_t>((~v) & row_mask) : v;
        }
        uint16_t o0 = 0U;
        uint16_t o1 = 0U;
        const uint16_t a = in_v[0];
        const uint16_t b = in_v[1];
        const uint16_t c = in_v[2];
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

  [[nodiscard]] ARISCA_NOINLINE uint8_t eval_tt(
      std::span<const NetId> input_nets,
      std::span<const NetId> internal_nets,
      NetId root) {
    return static_cast<uint8_t>(eval_tt16(input_nets, internal_nets, root));
  }

  [[nodiscard]] DfsScratch& dfs_scratch() noexcept ARISCA_LIFETIMEBOUND { return scratch_; }

 private:
  const Circuit& circuit_;
  std::vector<uint16_t> vals_;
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

[[nodiscard]] ARISCA_NOINLINE std::optional<MatchResult> match_tt(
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

[[nodiscard]] ARISCA_NOINLINE std::optional<GateMatch> try_match_cut(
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
  uint8_t expl_len{0};
  std::array<NetId, 3> inputs{};
  std::array<bool, 3> input_negations{};
  std::array<NetId, 2> roots{};
  std::array<NetId, 4> expl_cut{};
};

struct ReconstructReq {
  const Circuit& circuit;
  std::span<const MatchEntry> entries;
  std::span<const uint8_t> negated_outputs;
  std::span<const std::size_t> match_lookup;
  std::span<const uint8_t> output_nets;
  bool simplify_ha_and{false};
};

ARISCA_NOINLINE void reconstruct_push_children(
    const ReconstructReq& req,
    std::span<const std::size_t> ha_or_entry,
    NetId net_id,
    std::span<const NetId> net_map,
    std::vector<std::pair<NetId, uint8_t>>& stk) {
  const Circuit& circuit = req.circuit;
  stk.emplace_back(net_id, uint8_t{1});
  if (req.match_lookup[net_id] != SIZE_MAX) {
    const MatchEntry& e = req.entries[req.match_lookup[net_id]];
    for (std::size_t i = e.n_in; i > 0U; --i) {
      const NetId child = e.inputs[i - 1U];
      if (net_map[child] == SIZE_MAX) {
        stk.emplace_back(child, uint8_t{0});
      }
    }
    return;
  }
  if (ha_or_entry[net_id] != SIZE_MAX) {
    const MatchEntry& he = req.entries[ha_or_entry[net_id]];
    for (std::size_t oi = he.n_out; oi > 0U; --oi) {
      const NetId child = he.roots[oi - 1U];
      if (net_map[child] == SIZE_MAX) {
        stk.emplace_back(child, uint8_t{0});
      }
    }
    return;
  }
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

ARISCA_NOINLINE void reconstruct_emit_matched_node(
    const ReconstructReq& req,
    std::span<const uint8_t> local_negated,
    NetId net_id,
    Circuit& new_circuit,
    std::vector<NetId>& net_map) {
  const Circuit& circuit = req.circuit;
  const MatchEntry& e = req.entries[req.match_lookup[net_id]];
  std::array<NetLit, 3> inputs{};
  for (std::size_t i = 0; i < e.n_in; ++i) {
    const NetId n = e.inputs[i];
    inputs[i] = NetLit{
        net_map[n],
        e.input_negations[i] != (local_negated[n] != 0U),
    };
  }
  const std::array<NetId, 2> outs =
      new_circuit.add_gate(e.gate, std::span<const NetLit>{inputs}.first(e.n_in));
  if (e.expl_len > 0U) {
    const NodeId new_nid = new_circuit.nodes().size() - 1U;
    std::array<NetId, 4> mapped_expl{};
    bool ok_expl = true;
    for (std::size_t li = 0U; li < e.expl_len; ++li) {
      const NetId ml = net_map[e.expl_cut[li]];
      if (ml == SIZE_MAX) {
        ok_expl = false;
        break;
      }
      mapped_expl[li] = ml;
    }
    if (ok_expl) {
      new_circuit.add_expl_cut(
          new_nid, std::span<const NetId>{mapped_expl}.first(e.expl_len));
    }
  }
  for (std::size_t oi = 0; oi < e.n_out; ++oi) {
    const NetId orig = e.roots[oi];
    new_circuit.set_hint(
        outs[oi],
        flip_hint_lsb(circuit.hint(orig), local_negated[orig] != 0U));
    net_map[orig] = outs[oi];
  }
}

[[nodiscard]] ARISCA_NOINLINE bool try_simplify_ha_and(
    const Circuit& circuit,
    const std::vector<uint8_t>& local_negated,
    NetId net_id,
    std::span<const NetLit> inputs,
    Circuit& new_circuit,
    std::vector<NetId>& net_map) {
  const std::optional<NodeId> d1 = new_circuit.nets_at(inputs[0].net()).driver();
  const std::optional<NodeId> d2 = new_circuit.nets_at(inputs[1].net()).driver();
  if (!d1.has_value() || !d2.has_value() || *d1 != *d2 ||
      new_circuit.nodes_at(*d1).gate() != Gate::HalfAdder) {
    return false;
  }
  const Node& ha_node = new_circuit.nodes_at(*d1);
  NetLit s_lit = inputs[0];
  NetLit c_lit = inputs[1];
  if (s_lit.net() == ha_node.outputs()[0]) {
    std::swap(s_lit, c_lit);
  }
  if (!s_lit.negative() && c_lit.negative()) {
    net_map[net_id] = s_lit.net();
    return true;
  }
  if (s_lit.negative() && !c_lit.negative()) {
    net_map[net_id] = c_lit.net();
    return true;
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
        flip_hint_lsb(circuit.hint(net_id), local_negated[net_id] != 0U));
    net_map[net_id] = out;
    return true;
  }
  return false;
}

ARISCA_NOINLINE void reconstruct_emit_node(
    const ReconstructReq& req,
    std::span<const std::size_t> ha_or_entry,
    std::vector<uint8_t>& local_negated,
    NetId net_id,
    Circuit& new_circuit,
    std::vector<NetId>& net_map) {
  const Circuit& circuit = req.circuit;
  if (req.match_lookup[net_id] != SIZE_MAX) {
    reconstruct_emit_matched_node(req, local_negated, net_id, new_circuit, net_map);
    return;
  }

  if (ha_or_entry[net_id] != SIZE_MAX) {
    const MatchEntry& he = req.entries[ha_or_entry[net_id]];
    const std::array<NetLit, 2> or_ins = {
        NetLit{net_map[he.roots[0]], false},
        NetLit{net_map[he.roots[1]], false},
    };
    const NetId out = new_circuit.add_gate(Gate::Or, or_ins)[0];
    local_negated[net_id] = 1U;
    new_circuit.set_hint(out, flip_hint_lsb(circuit.hint(net_id), true));
    net_map[net_id] = out;
    return;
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
        lit.negative() != (local_negated[lit.net()] != 0U),
    };
  }

  if (req.simplify_ha_and &&
      node.gate() == Gate::And &&
      n_in >= 2U &&
      inputs[0].net() != inputs[1].net() &&
      req.output_nets[net_id] == 0U &&
      try_simplify_ha_and(
          circuit, local_negated, net_id, std::span<const NetLit>{inputs}.first(n_in),
          new_circuit, net_map)) {
    return;
  }

  const std::array<NetId, 2> outs =
      new_circuit.add_gate(node.gate(), std::span<const NetLit>{inputs}.first(n_in));
  const auto orig_outputs = node.outputs();
  for (std::size_t i = 0; i < orig_outputs.size(); ++i) {
    const NetId orig = orig_outputs[i];
    const NetId mapped = outs[i];
    new_circuit.set_hint(
        mapped,
        flip_hint_lsb(circuit.hint(orig), local_negated[orig] != 0U));
    net_map[orig] = mapped;
  }
}

[[nodiscard]] ARISCA_NOINLINE std::vector<std::size_t> build_ha_or_entries(
    const ReconstructReq& req) {
  const Circuit& circuit = req.circuit;
  const std::size_t num_nets = circuit.nets().size();
  std::vector<std::size_t> ha_or_entry(num_nets, SIZE_MAX);
  if (!req.simplify_ha_and) {
    return ha_or_entry;
  }
  struct HaOrKey {
    NetLit a;
    NetLit b;
    std::size_t entry_idx{0};
    [[nodiscard]] bool operator<(const HaOrKey& o) const noexcept {
      if (a != o.a) return a < o.a;
      if (b != o.b) return b < o.b;
      return entry_idx < o.entry_idx;
    }
  };
  std::vector<HaOrKey> ha_keys;
  for (std::size_t idx = 0U; idx < req.entries.size(); ++idx) {
    const MatchEntry& e = req.entries[idx];
    if (e.gate == Gate::HalfAdder && e.n_in == 2U) {
      NetLit la{e.inputs[0], !e.input_negations[0]};
      NetLit lb{e.inputs[1], !e.input_negations[1]};
      if (lb < la) {
        std::swap(la, lb);
      }
      ha_keys.push_back(HaOrKey{la, lb, idx});
    }
  }
  if (ha_keys.empty()) {
    return ha_or_entry;
  }
  std::sort(ha_keys.begin(), ha_keys.end());
  for (NetId nid_net = 1U; nid_net < num_nets; ++nid_net) {
    if (req.match_lookup[nid_net] != SIZE_MAX) {
      continue;
    }
    const auto drv = circuit.nets_at(nid_net).driver();
    if (!drv.has_value()) {
      continue;
    }
    const Node& nd = circuit.nodes_at(*drv);
    if (nd.gate() != Gate::And || nd.inputs().size() != 2U) {
      continue;
    }
    NetLit la = nd.inputs()[0];
    NetLit lb = nd.inputs()[1];
    if (lb < la) {
      std::swap(la, lb);
    }
    std::size_t lo = 0U;
    std::size_t hi = ha_keys.size();
    while (lo < hi) {
      const std::size_t mid = lo + (hi - lo) / 2U;
      const HaOrKey& mk = ha_keys[mid];
      if (mk.a < la || (mk.a == la && mk.b < lb)) {
        lo = mid + 1U;
      } else {
        hi = mid;
      }
    }
    if (lo < ha_keys.size() && ha_keys[lo].a == la && ha_keys[lo].b == lb) {
      const MatchEntry& he = req.entries[ha_keys[lo].entry_idx];
      if (nid_net != he.roots[0] && nid_net != he.roots[1]) {
        ha_or_entry[nid_net] = ha_keys[lo].entry_idx;
      }
    }
  }
  return ha_or_entry;
}

[[nodiscard]] ARISCA_NOINLINE Circuit reconstruct_circuit(const ReconstructReq& req) {
  const Circuit& circuit = req.circuit;
  const std::size_t num_nets = circuit.nets().size();
  Circuit new_circuit = Circuit::empty();
  if (num_nets == 0U) {
    return new_circuit;
  }
  std::vector<uint8_t> local_negated(
      req.negated_outputs.begin(), req.negated_outputs.end());
  const std::vector<std::size_t> ha_or_entry = build_ha_or_entries(req);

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
          reconstruct_push_children(req, ha_or_entry, net_id, net_map, stk);
        } else {
          reconstruct_emit_node(req, ha_or_entry, local_negated, net_id, new_circuit, net_map);
        }
      }
    }
    new_circuit.set_output(
        net_map[root_id],
        out_lit.negative() != (local_negated[root_id] != 0U));
  }
  return new_circuit;
}

ARISCA_NOINLINE void collect_generic_matches(
    const Circuit& circuit,
    StrategyKind strategy,
    std::vector<MatchEntry>& entries,
    std::vector<uint8_t>& negated_outputs,
    std::vector<std::size_t>& match_lookup) {
  const std::size_t num_nets = circuit.nets().size();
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

[[nodiscard]] ARISCA_NOINLINE Circuit extract_generic(const Circuit& circuit, StrategyKind strategy) {
  std::vector<MatchEntry> entries;
  const std::size_t num_nets = circuit.nets().size();
  std::vector<uint8_t> negated_outputs(num_nets, 0U);
  std::vector<std::size_t> match_lookup(num_nets, SIZE_MAX);
  collect_generic_matches(circuit, strategy, entries, negated_outputs, match_lookup);
  return reconstruct_circuit(
      ReconstructReq{circuit, entries, negated_outputs, match_lookup, {}, false});
}

struct AdderMatch {
  NetId sum_root{0};
  NetId carry_root{0};
  uint8_t carry_n_in{0};
  std::array<NetId, 3> carry_inputs{};
  bool sum_output_negated{false};
  bool carry_output_negated{false};
  std::array<bool, 3> sum_input_negations{};
  std::array<bool, 3> carry_input_negations{};
  Gate gate{Gate::HalfAdder};
  uint8_t expl_len{0};
  std::array<NetId, 4> expl_cut{};
};

[[nodiscard]] inline AdderMatch make_adder_match(
    const GateMatch& s,
    const GateMatch& c,
    Gate gate,
    uint8_t expl_len,
    std::array<NetId, 4> expl_cut) noexcept {
  AdderMatch m;
  m.sum_root = s.cone.root;
  m.carry_root = c.cone.root;
  m.carry_n_in = static_cast<uint8_t>(c.cone.inputs.size());
  for (std::size_t i = 0; i < m.carry_n_in; ++i) {
    m.carry_inputs[i] = c.cone.inputs[i];
  }
  m.sum_output_negated = s.output_negated;
  m.carry_output_negated = c.output_negated;
  m.sum_input_negations = s.input_negations;
  m.carry_input_negations = c.input_negations;
  m.gate = gate;
  m.expl_len = expl_len;
  m.expl_cut = expl_cut;
  return m;
}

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
    const CutDb& cut_db,
    CutGroupMap& fa_candidates,
    CutGroupMap& ha_candidates) {
  const std::size_t num_nets = circuit.nets().size();
  PartialSim sim(circuit);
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

[[nodiscard]] ARISCA_NOINLINE Circuit build_adder_circuit(const AdderBuildReq& req) {
  const std::size_t num_nets = req.circuit.nets().size();
  std::vector<MatchEntry> entries;
  entries.reserve(req.matches.size());
  std::vector<std::size_t> match_lookup(num_nets, SIZE_MAX);
  std::vector<uint8_t> negated_outputs(num_nets, 0U);
  for (std::size_t idx = 0; idx < req.matches.size(); ++idx) {
    const AdderMatch& m = req.matches[idx];
    match_lookup[m.sum_root] = idx;
    match_lookup[m.carry_root] = idx;
    if (m.carry_output_negated) {
      negated_outputs[m.carry_root] = 1U;
    }
    const std::size_t n_in = gate_n_inputs(m.gate);
    std::size_t diff_count = 0;
    for (std::size_t i = 0; i < n_in; ++i) {
      if (m.sum_input_negations[i] != m.carry_input_negations[i]) {
        ++diff_count;
      }
    }
    if (m.sum_output_negated != ((diff_count % 2U) != 0U)) {
      negated_outputs[m.sum_root] = 1U;
    }
    MatchEntry e;
    e.gate = m.gate;
    e.n_in = m.carry_n_in;
    e.n_out = 2U;
    e.expl_len = m.expl_len;
    e.expl_cut = m.expl_cut;
    for (std::size_t i = 0; i < e.n_in; ++i) {
      e.inputs[i] = m.carry_inputs[i];
    }
    e.input_negations = m.carry_input_negations;
    e.roots = {m.carry_root, m.sum_root};
    entries.push_back(e);
  }
  return reconstruct_circuit(
      ReconstructReq{req.circuit, entries, negated_outputs, match_lookup, req.output_nets, true});
}

struct AdderMffcCheckCtx {
  const LoadCsr& load_csr;
  std::span<const uint8_t> output_nets;
  std::vector<uint32_t>& node_stamp;
  uint32_t& stamp_gen;
};

// Relaxed MFFC check: require both roots to escape `{s.cone, c.cone}` while
// allowing shared internal And nodes to be retained for external loads.
[[nodiscard]] ARISCA_NOINLINE bool is_valid_adder_mffc_pair(
    AdderMffcCheckCtx& ctx,
    const GateMatch& s,
    const GateMatch& c) {
  ++ctx.stamp_gen;
  if (ctx.stamp_gen == 0U) {
    std::fill(ctx.node_stamp.begin(), ctx.node_stamp.end(), 0U);
    ctx.stamp_gen = 1U;
  }
  const uint32_t cur = ctx.stamp_gen;
  for (const NodeId nid : s.cone.nodes) {
    ctx.node_stamp[nid] = cur;
  }
  for (const NodeId nid : c.cone.nodes) {
    ctx.node_stamp[nid] = cur;
  }

  const auto escapes_pair = [&](NetId root) -> bool {
    if (ctx.output_nets[root] != 0U) {
      return true;
    }
    for (const NodeId l : ctx.load_csr.loads(root)) {
      if (ctx.node_stamp[l] != cur) {
        return true;
      }
    }
    return false;
  };
  return escapes_pair(s.cone.root) && escapes_pair(c.cone.root);
}

using Sim256 = std::array<uint64_t, 4>;

[[nodiscard]] inline uint64_t splitmix64_next(uint64_t& state) noexcept {
  state += 0x9E3779B97F4A7C15ULL;
  uint64_t z = state;
  z = (z ^ (z >> 30U)) * 0xBF58476D1CE4E5B9ULL;
  z = (z ^ (z >> 27U)) * 0x94D049BB133111EBULL;
  return z ^ (z >> 31U);
}

[[nodiscard]] constexpr Sim256 sim_not(const Sim256& s) noexcept {
  return {~s[0], ~s[1], ~s[2], ~s[3]};
}

class NetSigMap {
 public:
  static constexpr uint32_t kEmpty = 0xFFFFFFFFU;

  ARISCA_NOINLINE void init(std::size_t max_entries) {
    std::size_t cap = 64U;
    while (cap < max_entries * 2U) {
      cap <<= 1U;
    }
    buckets_.assign(cap, kEmpty);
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

  ARISCA_NOINLINE void push(const Sim256& raw_sig, NetId net) {
    const bool flip = (raw_sig[0] & 1ULL) != 0ULL;
    const Sim256 key = flip ? sim_not(raw_sig) : raw_sig;
    const NetLit lit{net, flip};
    const std::size_t mask = buckets_.size() - 1U;
    std::size_t slot = hash_sig(key) & mask;
    while (buckets_[slot] != kEmpty) {
      const uint32_t gi = buckets_[slot];
      if (keys_[gi] == key) {
        const uint32_t li = static_cast<uint32_t>(lits_.size());
        lits_.push_back(lit);
        nexts_.push_back(kEmpty);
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
    nexts_.push_back(kEmpty);
    buckets_[slot] = gi;
  }

  ARISCA_NOINLINE void find_matching(const Sim256& raw_sig, std::vector<NetLit>& out) const {
    out.clear();
    if (buckets_.empty()) {
      return;
    }
    const bool flip = (raw_sig[0] & 1ULL) != 0ULL;
    const Sim256 key = flip ? sim_not(raw_sig) : raw_sig;
    const std::size_t mask = buckets_.size() - 1U;
    std::size_t slot = hash_sig(key) & mask;
    while (buckets_[slot] != kEmpty) {
      const uint32_t gi = buckets_[slot];
      if (keys_[gi] == key) {
        for (uint32_t cur = heads_[gi]; cur != kEmpty; cur = nexts_[cur]) {
          const NetLit nl = lits_[cur];
          out.push_back(NetLit{nl.net(), nl.negative() != flip});
        }
        return;
      }
      slot = (slot + 1U) & mask;
    }
  }

 private:
  [[nodiscard]] static std::size_t hash_sig(const Sim256& s) noexcept {
    uint64_t h = s[0] ^ (s[1] * 0x9E3779B97F4A7C15ULL) ^
                 (s[2] * 0xBF58476D1CE4E5B9ULL) ^ (s[3] * 0x94D049BB133111EBULL);
    h ^= h >> 30U;
    h *= 0xBF58476D1CE4E5B9ULL;
    return static_cast<std::size_t>(h ^ (h >> 31U));
  }

  std::vector<uint32_t> buckets_;
  std::vector<Sim256> keys_;
  std::vector<uint32_t> heads_;
  std::vector<uint32_t> tails_;
  std::vector<NetLit> lits_;
  std::vector<uint32_t> nexts_;
};

[[nodiscard]] constexpr bool depends_on_both_2var(uint8_t f_tt) noexcept {
  return ((f_tt & 0x5U) != ((f_tt >> 1U) & 0x5U)) &&
         ((f_tt & 0x3U) != ((f_tt >> 2U) & 0x3U));
}

struct Lut4PartMatch {
  bool is_carry{false};
  uint8_t p{0};
  uint8_t q{0};
  uint8_t d{0};
  uint8_t e{0};
  uint8_t f_norm{0};
  bool f_neg{false};
  bool d_neg{false};
  bool e_neg{false};
  bool out_neg{false};
};

ARISCA_NOINLINE void match_lut4_part(
    uint16_t tt,
    const std::array<uint8_t, 4>& part,
    std::vector<Lut4PartMatch>& out) {
  const uint8_t p = part[0];
  const uint8_t q = part[1];
  const uint8_t d = part[2];
  const uint8_t e = part[3];
  std::array<uint8_t, 4> slices{};
  for (uint8_t kp = 0U; kp < 2U; ++kp) {
    for (uint8_t kq = 0U; kq < 2U; ++kq) {
      uint8_t s4 = 0U;
      for (uint8_t kd = 0U; kd < 2U; ++kd) {
        for (uint8_t ke = 0U; ke < 2U; ++ke) {
          const uint8_t row = static_cast<uint8_t>(
              (kp << p) | (kq << q) | (kd << d) | (ke << e));
          if (((tt >> row) & 1U) != 0U) {
            s4 |= static_cast<uint8_t>(1U << (kd | (ke << 1U)));
          }
        }
      }
      slices[kp | (kq << 1U)] = s4;
    }
  }

  bool xor_ok = true;
  uint8_t f_xor = 0U;
  for (uint8_t k = 0U; k < 4U; ++k) {
    if (slices[k] == 0x9U) {
      f_xor |= static_cast<uint8_t>(1U << k);
    } else if (slices[k] != 0x6U) {
      xor_ok = false;
      break;
    }
  }
  if (xor_ok && depends_on_both_2var(f_xor)) {
    const bool fn = (f_xor & 1U) != 0U;
    const uint8_t fn_tt = fn ? static_cast<uint8_t>(f_xor ^ 0xFU) : f_xor;
    out.push_back(Lut4PartMatch{
        false, p, q, d, e, fn_tt, false, false, false, fn});
  }

  for (uint8_t nd = 0U; nd < 2U; ++nd) {
    for (uint8_t ne = 0U; ne < 2U; ++ne) {
      const uint8_t and_v = static_cast<uint8_t>(
          1U << ((nd ^ 1U) | ((ne ^ 1U) << 1U)));
      const uint8_t or_v = static_cast<uint8_t>(
          0xFU ^ (1U << (nd | (ne << 1U))));
      for (uint8_t oneg = 0U; oneg < 2U; ++oneg) {
        const uint8_t lo = oneg ? static_cast<uint8_t>(and_v ^ 0xFU) : and_v;
        const uint8_t hi = oneg ? static_cast<uint8_t>(or_v ^ 0xFU) : or_v;
        bool maj_ok = true;
        uint8_t f_maj = 0U;
        for (uint8_t k = 0U; k < 4U; ++k) {
          if (slices[k] == hi) {
            f_maj |= static_cast<uint8_t>(1U << k);
          } else if (slices[k] != lo) {
            maj_ok = false;
            break;
          }
        }
        if (maj_ok && depends_on_both_2var(f_maj)) {
          const bool fn = (f_maj & 1U) != 0U;
          const uint8_t fn_tt = fn ? static_cast<uint8_t>(f_maj ^ 0xFU) : f_maj;
          out.push_back(Lut4PartMatch{
              true, p, q, d, e, fn_tt, fn, nd != 0U, ne != 0U, oneg != 0U});
        }
      }
    }
  }
}

ARISCA_NOINLINE void match_lut4_tt(
    uint16_t tt,
    std::vector<Lut4PartMatch>& out) {
  out.clear();
  static constexpr std::array<std::array<uint8_t, 4>, 6> kParts = {{
      {0, 1, 2, 3},
      {0, 2, 1, 3},
      {0, 3, 1, 2},
      {1, 2, 0, 3},
      {1, 3, 0, 2},
      {2, 3, 0, 1},
  }};
  for (const auto& part : kParts) {
    match_lut4_part(tt, part, out);
  }
}

[[nodiscard]] ARISCA_NOINLINE std::vector<Sim256> simulate_circuit_256(
    const Circuit& circuit) {
  const std::size_t nn = circuit.nets().size();
  std::vector<Sim256> sig(nn, Sim256{});
  uint64_t rng = 0x9E3779B97F4A7C15ULL;
  for (NetId inp : circuit.inputs()) {
    for (std::size_t w = 0U; w < 4U; ++w) {
      sig[inp][w] = splitmix64_next(rng);
    }
  }
  for (const Node& node : circuit.nodes()) {
    std::array<Sim256, 3> ins{};
    const auto nins = node.inputs();
    for (std::size_t i = 0U; i < nins.size(); ++i) {
      const Sim256& s = sig[nins[i].net()];
      ins[i] = nins[i].negative() ? sim_not(s) : s;
    }
    Sim256 o0{};
    Sim256 o1{};
    for (std::size_t w = 0U; w < 4U; ++w) {
      const uint64_t a = ins[0][w];
      const uint64_t b = ins[1][w];
      const uint64_t c = nins.size() > 2U ? ins[2][w] : 0ULL;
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
    const auto outs = node.outputs();
    sig[outs[0]] = o0;
    if (outs.size() > 1U) {
      sig[outs[1]] = o1;
    }
  }
  return sig;
}

[[nodiscard]] constexpr Sim256 eval_2op_sig(
    const Sim256& a,
    const Sim256& b,
    uint8_t f_tt) noexcept {
  Sim256 out{};
  for (std::size_t w = 0U; w < 4U; ++w) {
    uint64_t r = 0ULL;
    const uint64_t va = a[w];
    const uint64_t vb = b[w];
    if ((f_tt & 1U) != 0U) r |= (~va) & (~vb);
    if ((f_tt & 2U) != 0U) r |= va & (~vb);
    if ((f_tt & 4U) != 0U) r |= (~va) & vb;
    if ((f_tt & 8U) != 0U) r |= va & vb;
    out[w] = r;
  }
  return out;
}

struct AdderPairSpec {
  std::span<const GateMatch> ms;
  Gate sum_gate{Gate::Xor};
  Gate carry_gate{Gate::And};
  Gate adder_gate{Gate::HalfAdder};
};

ARISCA_NOINLINE void push_adder_match(
    const GateMatch& s,
    const GateMatch& c,
    Gate adder_gate,
    std::vector<AdderMatch>& matches) {
  matches.push_back(make_adder_match(s, c, adder_gate, 0U, {}));
}

ARISCA_NOINLINE void try_pair_adder_carry(
    const AdderPairSpec& ps,
    const GateMatch& s,
    AdderMffcCheckCtx& mctx,
    std::vector<uint8_t>& consumed_roots,
    std::vector<AdderMatch>& matches) {
  for (const GateMatch& c : ps.ms) {
    if (c.gate != ps.carry_gate ||
        s.cone.root == c.cone.root ||
        consumed_roots[c.cone.root] != 0U) {
      continue;
    }
    if (!is_valid_adder_mffc_pair(mctx, s, c)) {
      continue;
    }
    consumed_roots[s.cone.root] = 1U;
    consumed_roots[c.cone.root] = 1U;
    push_adder_match(s, c, ps.adder_gate, matches);
    return;
  }
}

ARISCA_NOINLINE void pair_adders_for_spec(
    const AdderPairSpec& ps,
    AdderMffcCheckCtx& mctx,
    std::vector<uint8_t>& consumed_roots,
    std::vector<AdderMatch>& matches) {
  for (const GateMatch& s : ps.ms) {
    if (s.gate != ps.sum_gate || consumed_roots[s.cone.root] != 0U) {
      continue;
    }
    try_pair_adder_carry(ps, s, mctx, consumed_roots, matches);
  }
}

struct Lut4Cand {
  SmallCut cut;
  uint8_t p{0};
  uint8_t q{0};
  uint8_t d{0};
  uint8_t e{0};
  uint8_t f_norm{0};
  bool is_carry{false};
  bool f_neg{false};
  bool d_neg{false};
  bool e_neg{false};
  bool out_neg{false};
  NetId root{0};
  uint32_t cone_idx{0};
};

[[nodiscard]] ARISCA_NOINLINE Cone get_cut_dfs_cone(
    const Circuit& circuit,
    NetId root,
    const SmallCut& cut,
    DfsScratch& scratch) {
  return circuit.get_dfs_cone_scratch(
      root, [&cut](NetId n) { return cut.contains(n); }, scratch);
}

[[nodiscard]] ARISCA_NOINLINE Cone get_pair_dfs_cone(
    const Circuit& circuit,
    NetId root,
    NetId a,
    NetId b,
    DfsScratch& scratch) {
  return circuit.get_dfs_cone_scratch(
      root, [a, b](NetId n) { return n == a || n == b; }, scratch);
}

ARISCA_NOINLINE void append_lut4_pmatches(
    const SmallCut& cut,
    NetId root,
    uint32_t cone_idx,
    std::span<const Lut4PartMatch> pmatches,
    std::vector<Lut4Cand>& l4_cands) {
  for (const Lut4PartMatch& pm : pmatches) {
    l4_cands.push_back(Lut4Cand{
        cut, pm.p, pm.q, pm.d, pm.e, pm.f_norm,
        pm.is_carry, pm.f_neg, pm.d_neg, pm.e_neg, pm.out_neg, root, cone_idx});
  }
}

ARISCA_NOINLINE void try_collect_lut4_cut(
    const Circuit& circuit,
    NetId root,
    const SmallCut& cut,
    PartialSim& sim,
    std::vector<Lut4PartMatch>& pmatches,
    std::vector<Cone>& lut4_cones,
    std::vector<Lut4Cand>& l4_cands) {
  if (cut.len() != 4U || cut.contains(root)) {
    return;
  }
  Cone cone = get_cut_dfs_cone(circuit, root, cut, sim.dfs_scratch());
  if (cone.inputs.size() != 4U || cone.nodes.size() > 60U ||
      std::find(cone.inputs.begin(), cone.inputs.end(), NetId{0}) != cone.inputs.end()) {
    return;
  }
  std::sort(cone.inputs.begin(), cone.inputs.end());
  const uint16_t tt = sim.eval_tt16(cone.inputs, cone.nets, root);
  match_lut4_tt(tt, pmatches);
  if (!pmatches.empty()) {
    const uint32_t cone_idx = static_cast<uint32_t>(lut4_cones.size());
    lut4_cones.push_back(std::move(cone));
    append_lut4_pmatches(cut, root, cone_idx, pmatches, l4_cands);
  }
}

struct Lut4CandPool {
  std::vector<Cone> cones;
  std::vector<Lut4Cand> cands;
};

[[nodiscard]] ARISCA_NOINLINE Lut4CandPool collect_lut4_cands(
    const Circuit& circuit,
    const CutDb& cut_db,
    std::span<const uint8_t> consumed_roots) {
  const std::size_t num_nets = circuit.nets().size();
  Lut4CandPool pool;
  PartialSim sim(circuit);
  std::vector<Lut4PartMatch> pmatches;
  for (NetId root = 1U; root < num_nets; ++root) {
    if (consumed_roots[root] != 0U) {
      continue;
    }
    for (const SmallCut& cut : cut_db.cuts(root)) {
      try_collect_lut4_cut(circuit, root, cut, sim, pmatches, pool.cones, pool.cands);
    }
  }
  return pool;
}

[[nodiscard]] ARISCA_NOINLINE std::optional<NetLit> find_lut4_g_lit(
    const Circuit& circuit,
    std::span<const Sim256> net_sigs,
    const NetSigMap& sig_map,
    NetId np,
    NetId nq,
    NetId nd,
    NetId ne,
    uint8_t f_norm,
    PartialSim& g_sim,
    std::vector<NetLit>& g_cands) {
  const Sim256 want_sig = eval_2op_sig(net_sigs[np], net_sigs[nq], f_norm);
  sig_map.find_matching(want_sig, g_cands);
  for (const NetLit gl : g_cands) {
    const NetId gn = gl.net();
    if (gn == np || gn == nq || gn == nd || gn == ne) {
      continue;
    }
    const Cone g_cone = get_pair_dfs_cone(circuit, gn, np, nq, g_sim.dfs_scratch());
    if (g_cone.inputs.size() != 2U || g_cone.nodes.size() > 16U) {
      continue;
    }
    const std::array<NetId, 2> g_ins = {np, nq};
    const uint8_t g_tt = g_sim.eval_tt(g_ins, g_cone.nets, gn);
    const uint8_t eff_tt = gl.negative() ? static_cast<uint8_t>(g_tt ^ 0xFU) : g_tt;
    if (eff_tt == f_norm) {
      return gl;
    }
  }
  return std::nullopt;
}

[[nodiscard]] ARISCA_NOINLINE bool try_pair_lut4_cand(
    const Lut4Cand& sc,
    const Lut4Cand& cc,
    std::span<const Cone> lut4_cones,
    NetLit gl,
    NetId nd,
    NetId ne,
    std::span<const uint32_t> cut_span,
    AdderMffcCheckCtx& mctx,
    std::vector<uint8_t>& consumed_roots,
    std::vector<AdderMatch>& matches) {
  const Cone& s_cone = lut4_cones[sc.cone_idx];
  const Cone& c_cone = lut4_cones[cc.cone_idx];
  const auto contains_net = [](const Cone& cone, NetId target) {
    return std::find(cone.nets.begin(), cone.nets.end(), target) != cone.nets.end();
  };
  if (contains_net(s_cone, c_cone.root) || contains_net(c_cone, s_cone.root)) {
    return false;
  }
  GateMatch gm_s{
      Cone{s_cone.root, {gl.net(), nd, ne}, s_cone.nets, s_cone.nodes},
      sc.out_neg,
      {sc.f_neg != gl.negative(), false, false},
      Gate::Xor3,
  };
  GateMatch gm_c{
      Cone{c_cone.root, {gl.net(), nd, ne}, c_cone.nets, c_cone.nodes},
      cc.out_neg,
      {cc.f_neg != gl.negative(), cc.d_neg, cc.e_neg},
      Gate::Maj,
  };
  if (!is_valid_adder_mffc_pair(mctx, gm_s, gm_c)) {
    return false;
  }
  consumed_roots[s_cone.root] = 1U;
  consumed_roots[c_cone.root] = 1U;
  std::array<NetId, 4> ecut = {
      cut_span[0], cut_span[1], cut_span[2], cut_span[3]};
  matches.push_back(make_adder_match(gm_s, gm_c, Gate::FullAdder, 4U, ecut));
  return true;
}

ARISCA_NOINLINE void pair_lut4_group(
    std::span<const Lut4Cand> l4_cands,
    std::span<const Cone> lut4_cones,
    std::size_t gi,
    std::size_t split,
    std::size_t gj,
    NetLit gl,
    NetId nd,
    NetId ne,
    std::span<const uint32_t> cut_span,
    AdderMffcCheckCtx& mctx,
    std::vector<uint8_t>& consumed_roots,
    std::vector<AdderMatch>& matches) {
  for (std::size_t si = gi; si < split; ++si) {
    const Lut4Cand& sc = l4_cands[si];
    if (consumed_roots[sc.root] != 0U || sc.root == gl.net()) {
      continue;
    }
    for (std::size_t ci = split; ci < gj; ++ci) {
      const Lut4Cand& cc = l4_cands[ci];
      if (cc.root == sc.root ||
          cc.root == gl.net() ||
          consumed_roots[cc.root] != 0U) {
        continue;
      }
      if (try_pair_lut4_cand(
              sc, cc, lut4_cones, gl, nd, ne, cut_span, mctx, consumed_roots, matches)) {
        break;
      }
    }
  }
}

ARISCA_NOINLINE void run_lut4_pairing_groups(
    const Circuit& circuit,
    std::span<const Sim256> net_sigs,
    const NetSigMap& sig_map,
    std::span<const Lut4Cand> l4_cands,
    std::span<const Cone> lut4_cones,
    AdderMffcCheckCtx& mctx,
    std::vector<uint8_t>& consumed_roots,
    std::vector<AdderMatch>& matches) {
  PartialSim g_sim(circuit);
  std::vector<NetLit> g_cands;
  std::size_t gi = 0U;
  while (gi < l4_cands.size()) {
    std::size_t gj = gi;
    std::size_t split = gi;
    while (gj < l4_cands.size() &&
           l4_cands[gj].cut == l4_cands[gi].cut &&
           l4_cands[gj].p == l4_cands[gi].p &&
           l4_cands[gj].q == l4_cands[gi].q &&
           l4_cands[gj].f_norm == l4_cands[gi].f_norm) {
      if (!l4_cands[gj].is_carry) {
        split = gj + 1U;
      }
      ++gj;
    }
    if (split > gi && split < gj) {
      const auto cut_span = l4_cands[gi].cut.as_span();
      const NetId np = cut_span[l4_cands[gi].p];
      const NetId nq = cut_span[l4_cands[gi].q];
      const NetId nd = cut_span[l4_cands[gi].d];
      const NetId ne = cut_span[l4_cands[gi].e];
      if (const auto chosen_g = find_lut4_g_lit(
              circuit, net_sigs, sig_map, np, nq, nd, ne,
              l4_cands[gi].f_norm, g_sim, g_cands);
          chosen_g.has_value()) {
        pair_lut4_group(
            l4_cands, lut4_cones, gi, split, gj, *chosen_g, nd, ne,
            cut_span, mctx, consumed_roots, matches);
      }
    }
    gi = gj;
  }
}

ARISCA_NOINLINE void extract_lut4_adders(
    const Circuit& circuit,
    const CutDb& cut_db,
    AdderMffcCheckCtx& mctx,
    std::vector<uint8_t>& consumed_roots,
    std::vector<AdderMatch>& matches) {
  Lut4CandPool pool = collect_lut4_cands(circuit, cut_db, consumed_roots);
  if (pool.cands.empty()) {
    return;
  }
  const std::size_t num_nets = circuit.nets().size();
  const std::vector<Sim256> net_sigs = simulate_circuit_256(circuit);
  NetSigMap sig_map;
  sig_map.init(num_nets);
  for (NetId net = 1U; net < num_nets; ++net) {
    if (circuit.nets_at(net).driver().has_value()) {
      sig_map.push(net_sigs[net], net);
    }
  }

  std::sort(pool.cands.begin(), pool.cands.end(), [](const Lut4Cand& a, const Lut4Cand& b) {
    if (a.cut != b.cut) return a.cut < b.cut;
    if (a.p != b.p) return a.p < b.p;
    if (a.q != b.q) return a.q < b.q;
    if (a.f_norm != b.f_norm) return a.f_norm < b.f_norm;
    if (a.is_carry != b.is_carry) return a.is_carry < b.is_carry;
    return a.root < b.root;
  });

  run_lut4_pairing_groups(
      circuit, net_sigs, sig_map, pool.cands, pool.cones, mctx, consumed_roots, matches);
}

ARISCA_NOINLINE void collect_and_pair_fa_ha_adders(
    const Circuit& circuit,
    const CutDb& cut_db,
    AdderMffcCheckCtx& mctx,
    std::vector<uint8_t>& consumed_roots,
    std::vector<AdderMatch>& matches) {
  CutGroupMap fa_candidates;
  CutGroupMap ha_candidates;
  collect_adder_candidates(circuit, cut_db, fa_candidates, ha_candidates);

  for (const uint32_t idx : fa_candidates.sorted_indices()) {
    const AdderPairSpec ps{
        fa_candidates.entries()[idx].matches, Gate::Xor3, Gate::Maj, Gate::FullAdder};
    pair_adders_for_spec(ps, mctx, consumed_roots, matches);
  }
  for (const uint32_t idx : ha_candidates.sorted_indices()) {
    const AdderPairSpec ps{
        ha_candidates.entries()[idx].matches, Gate::Xor, Gate::And, Gate::HalfAdder};
    pair_adders_for_spec(ps, mctx, consumed_roots, matches);
  }
}

[[nodiscard]] ARISCA_NOINLINE Circuit extract_adders(
    const Circuit& circuit,
    std::size_t cut_limit,
    bool sort_by_depth,
    bool enable_lut4) {
  const std::size_t num_nets = circuit.nets().size();
  std::vector<uint8_t> output_nets(num_nets, 0U);
  for (const NetLit& o : circuit.outputs()) {
    output_nets[o.net()] = 1U;
  }

  const std::size_t cut_k = enable_lut4 ? 4U : 3U;
  const CutDb cut_db = circuit.get_cuts(cut_k, cut_limit, sort_by_depth);

  std::vector<AdderMatch> matches;
  std::vector<uint8_t> consumed_roots(num_nets, 0U);
  const LoadCsr load_csr = circuit.build_load_csr();
  std::vector<uint32_t> node_stamp(circuit.nodes().size(), 0U);
  uint32_t stamp_gen = 0U;
  AdderMffcCheckCtx mctx{load_csr, output_nets, node_stamp, stamp_gen};

  collect_and_pair_fa_ha_adders(circuit, cut_db, mctx, consumed_roots, matches);

  if (enable_lut4) {
    extract_lut4_adders(circuit, cut_db, mctx, consumed_roots, matches);
  }

  const AdderBuildReq breq{circuit, matches, output_nets};
  return build_adder_circuit(breq);
}

struct DepthKey {
  std::size_t len{0};
  uint32_t inv_min_d{0};
  uint32_t inv_sum_d{0};
  uint32_t inv_max_d{0};
};

[[nodiscard]] inline DepthKey compute_cut_depth_key(
    const SmallCut& c,
    std::span<const uint32_t> depth) noexcept {
  uint32_t min_d = UINT32_MAX;
  uint32_t max_d = 0U;
  uint32_t sum_d = 0U;
  for (const uint32_t id : c.as_span()) {
    const uint32_t dv = depth[id];
    min_d = std::min(min_d, dv);
    max_d = std::max(max_d, dv);
    sum_d += dv;
  }
  return DepthKey{
      c.len(), UINT32_MAX - min_d, UINT32_MAX - sum_d, UINT32_MAX - max_d};
}

ARISCA_NOINLINE void sort_cuts_by_depth(
    std::vector<SmallCut>& res,
    std::span<const uint32_t> depth) {
  std::sort(res.begin(), res.end(), [&](const SmallCut& a, const SmallCut& b) {
    const DepthKey ka = compute_cut_depth_key(a, depth);
    const DepthKey kb = compute_cut_depth_key(b, depth);
    if (ka.len != kb.len) return ka.len < kb.len;
    if (ka.inv_min_d != kb.inv_min_d) return ka.inv_min_d < kb.inv_min_d;
    if (ka.inv_sum_d != kb.inv_sum_d) return ka.inv_sum_d < kb.inv_sum_d;
    if (ka.inv_max_d != kb.inv_max_d) return ka.inv_max_d < kb.inv_max_d;
    return a < b;
  });
}

ARISCA_NOINLINE void try_append_merged_cut(
    const SmallCut& a,
    const SmallCut& b,
    std::size_t cut_size,
    bool fast_dedup,
    std::vector<SmallCut>& res) {
  const auto merged = a.union_bounded(b, cut_size);
  if (!merged.has_value()) {
    return;
  }
  if (!fast_dedup) {
    const bool subsumed = std::any_of(
        res.begin(),
        res.end(),
        [&](const SmallCut& c) { return c.is_subset(*merged); });
    if (subsumed) {
      return;
    }
  }
  res.push_back(*merged);
}

ARISCA_NOINLINE void merge_cuts_raw(
    std::span<const SmallCut> c1,
    std::span<const SmallCut> c2,
    std::size_t cut_size,
    bool fast_dedup,
    std::vector<SmallCut>& res) {
  res.clear();
  for (const SmallCut& a : c1) {
    for (const SmallCut& b : c2) {
      try_append_merged_cut(a, b, cut_size, fast_dedup, res);
    }
  }
}

ARISCA_NOINLINE void merge_cuts_with_depth(
    std::span<const SmallCut> c1,
    std::span<const SmallCut> c2,
    std::size_t cut_size,
    std::size_t cut_limit,
    bool sort_by_depth,
    bool fast_dedup,
    std::span<const uint32_t> depth,
    std::vector<SmallCut>& res) {
  merge_cuts_raw(c1, c2, cut_size, fast_dedup, res);
  std::sort(res.begin(), res.end());
  if (fast_dedup) {
    res.erase(std::unique(res.begin(), res.end()), res.end());
  }
  if (sort_by_depth && res.size() > cut_limit) {
    sort_cuts_by_depth(res, depth);
  }
  if (res.size() > cut_limit) {
    res.resize(cut_limit);
  }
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

[[nodiscard]] ARISCA_NOINLINE std::vector<uint32_t> compute_cut_depths(
    std::span<const Node> nodes,
    std::span<const Net> nets,
    std::span<const uint8_t> is_input,
    bool sort_by_depth) {
  std::vector<uint32_t> depth;
  if (!sort_by_depth) {
    return depth;
  }
  const std::size_t net_num = nets.size();
  depth.assign(net_num, 0U);
  for (NetId net = 1U; net < net_num; ++net) {
    if (is_input[net] != 0U) {
      continue;
    }
    if (const auto nid = nets[net].driver(); nid.has_value()) {
      uint32_t d = 0U;
      for (const NetLit& lit : nodes[*nid].inputs()) {
        d = std::max(d, depth[lit.net()]);
      }
      depth[net] = d + 1U;
    }
  }
  return depth;
}

struct CutStepState {
  std::span<const Node> nodes;
  std::span<const Net> nets;
  std::span<const uint8_t> is_input;
  std::size_t cut_size{0};
  std::size_t cut_limit{0};
  bool sort_by_depth{false};
  bool fast_dedup{false};
  std::span<const uint32_t> depth;
  CutDb& db;
  std::vector<SmallCut>& cur;
  std::vector<SmallCut>& next;
};

ARISCA_NOINLINE void compute_net_cuts_step(NetId net, CutStepState& st) {
  const uint32_t base = static_cast<uint32_t>(st.db.pool.size());
  if (st.is_input[net] != 0U) {
    st.db.pool.push_back(SmallCut::singleton(net));
  } else if (const auto node_id = st.nets[net].driver(); node_id.has_value()) {
    const Node& node = st.nodes[*node_id];
    if (node.outputs().size() > 1U) {
      st.db.pool.push_back(SmallCut::singleton(net));
    } else {
      const auto ins = node.inputs();
      if (ins.empty()) {
        st.db.pool.push_back(SmallCut::empty());
      } else {
        const auto first_cuts = st.db.cuts(ins[0].net());
        st.cur.assign(first_cuts.begin(), first_cuts.end());
        for (const NetLit& lit : ins.subspan(1)) {
          merge_cuts_with_depth(
              st.cur, st.db.cuts(lit.net()), st.cut_size, st.cut_limit, st.sort_by_depth,
              st.fast_dedup, st.depth, st.next);
          std::swap(st.cur, st.next);
          if (st.cur.empty()) {
            break;
          }
        }
        st.db.pool.insert(st.db.pool.end(), st.cur.begin(), st.cur.end());
      }
      st.db.pool.push_back(SmallCut::singleton(net));
    }
  } else {
    st.db.pool.push_back(SmallCut::empty());
  }
  st.db.off[net] = base;
  st.db.len[net] = static_cast<uint32_t>(st.db.pool.size()) - base;
}

ARISCA_NOINLINE CutDb Circuit::get_cuts(
    std::size_t cut_size,
    std::size_t cut_limit,
    bool sort_by_depth) const {
  const std::size_t net_num = nets_.size();
  CutDb db;
  db.off.assign(net_num, 0U);
  db.len.assign(net_num, 0U);
  db.pool.reserve(net_num * 2U);
  std::vector<uint8_t> is_input(net_num, 0U);
  for (const NetId inp : inputs_) {
    is_input[inp] = 1U;
  }

  const std::vector<uint32_t> depth =
      compute_cut_depths(nodes_, nets_, is_input, sort_by_depth);

  std::vector<SmallCut> cur;
  std::vector<SmallCut> next;
  const bool fast_dedup = sort_by_depth || (cut_size >= 4U);
  CutStepState st{
      nodes_, nets_, is_input, cut_size, cut_limit, sort_by_depth, fast_dedup,
      depth, db, cur, next};

  for (NetId net = 0; net < net_num; ++net) {
    compute_net_cuts_step(net, st);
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
        return extract_adders(c, 20U, false, false);
      case ExtractPass::AdderDeep:
        return extract_adders(c, 64U, true, false);
      case ExtractPass::AdderLut4:
        return extract_adders(c, 32U, true, true);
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
