#include "reduce.hpp"

#include "art_emit.hpp"

#include <algorithm>
#include <array>
#include <cstddef>
#include <cstdint>
#include <limits>
#include <optional>
#include <span>
#include <utility>
#include <vector>

namespace arisca {
namespace {

[[nodiscard]] constexpr bool ratio_below_milli(
    std::size_t new_size,
    std::size_t cur_size,
    uint32_t max_ratio_milli) noexcept {
  return static_cast<uint64_t>(new_size) * 1000ULL <
         static_cast<uint64_t>(cur_size) * (1000ULL + static_cast<uint64_t>(max_ratio_milli));
}

[[nodiscard]] constexpr std::size_t sat_mul_sz(std::size_t a, std::size_t b) noexcept {
  if (a == 0U || b == 0U) {
    return 0U;
  }
  const std::size_t max_val = std::numeric_limits<std::size_t>::max();
  if (a > max_val / b) {
    return max_val;
  }
  return a * b;
}

[[nodiscard]] constexpr uint32_t sat_mul_u32(uint32_t a, uint32_t b) noexcept {
  const uint64_t p = static_cast<uint64_t>(a) * static_cast<uint64_t>(b);
  return p > UINT32_MAX ? UINT32_MAX : static_cast<uint32_t>(p);
}

[[nodiscard]] constexpr bool is_ha_pair(VarId prev, VarId x) noexcept {
  return x < 0 && (static_cast<uint32_t>(x) - static_cast<uint32_t>(prev) == 1U);
}

[[nodiscard]] Polynomial lit_poly(NetLit lit, std::span<const VarId> vars, u128 mask) {
  if (lit.net() == 0U) {
    return lit.negative() ? Polynomial::from_constant(1, mask) : Polynomial::zero(mask);
  }
  Polynomial p = Polynomial::from_var(vars[lit.net()], 1, mask);
  if (lit.negative()) {
    return Polynomial::from_constant(1, mask).sub(p);
  }
  return p;
}

struct Substitution {
  bool is_cone{false};
  Polynomial poly;
  Cone cone;
  bool is_conv{false};

  [[nodiscard]] static Substitution from_poly(Polynomial p) {
    return Substitution{false, std::move(p), Cone{}, false};
  }

  [[nodiscard]] static Substitution from_cone(Cone c, bool conv, Polynomial base_p) {
    return Substitution{true, std::move(base_p), std::move(c), conv};
  }
};

[[nodiscard]] std::size_t sub_size(const Substitution& s) noexcept {
  return s.poly.size();
}

[[nodiscard]] VarMap<Substitution> init_poly_map(
    const Circuit& circuit,
    std::span<const VarId> vars,
    u128 mask) {
  VarMap<Substitution> poly_map;
  const Polynomial two = Polynomial::from_constant(2, mask);
  const Polynomial four = Polynomial::from_constant(4, mask);

  for (const Node& node : circuit.nodes()) {
    std::vector<VarId> outputs;
    outputs.reserve(node.outputs().size());
    for (NetId n : node.outputs()) {
      outputs.push_back(vars[n]);
    }
    std::vector<Polynomial> in_p;
    in_p.reserve(node.inputs().size());
    for (NetLit l : node.inputs()) {
      in_p.push_back(lit_poly(l, vars, mask));
    }

    std::vector<Polynomial> res;
    res.reserve(gate_n_outputs(node.gate()));
    switch (node.gate()) {
      case Gate::And:
        res.push_back(in_p[0].mul(in_p[1]));
        break;
      case Gate::Or: {
        const Polynomial ab = in_p[0].mul(in_p[1]);
        res.push_back(in_p[0].add(in_p[1]).sub(ab));
        break;
      }
      case Gate::Xor: {
        const Polynomial ab2 = in_p[0].mul(in_p[1]).mul(two);
        res.push_back(in_p[0].add(in_p[1]).sub(ab2));
        break;
      }
      case Gate::Xor3: {
        const Polynomial ab = in_p[0].mul(in_p[1]);
        const Polynomial bc = in_p[1].mul(in_p[2]);
        const Polynomial ac = in_p[0].mul(in_p[2]);
        const Polynomial abc = ab.mul(in_p[2]);
        const Polynomial lin = in_p[0].add(in_p[1]).add(in_p[2]);
        const Polynomial quad = ab.add(bc).add(ac).mul(two);
        const Polynomial cub = abc.mul(four);
        res.push_back(lin.sub(quad).add(cub));
        break;
      }
      case Gate::Maj: {
        const Polynomial ab = in_p[0].mul(in_p[1]);
        const Polynomial bc = in_p[1].mul(in_p[2]);
        const Polynomial ac = in_p[0].mul(in_p[2]);
        const Polynomial abc2 = ab.mul(in_p[2]).mul(two);
        res.push_back(ab.add(bc).add(ac).sub(abc2));
        break;
      }
      case Gate::HalfAdder: {
        res.push_back(in_p[0].mul(in_p[1]));
        const Polynomial carry_term = Polynomial::from_var(outputs[0], u128{2} & mask, mask);
        res.push_back(in_p[0].add(in_p[1]).sub(carry_term));
        break;
      }
      case Gate::FullAdder: {
        const Polynomial ab = in_p[0].mul(in_p[1]);
        const Polynomial ac = in_p[0].mul(in_p[2]);
        const Polynomial bc = in_p[1].mul(in_p[2]);
        const Polynomial abc2 = ab.mul(in_p[2]).mul(two);
        res.push_back(ab.add(ac).add(bc).sub(abc2));
        const Polynomial carry_term = Polynomial::from_var(outputs[0], u128{2} & mask, mask);
        res.push_back(in_p[0].add(in_p[1]).add(in_p[2]).sub(carry_term));
        break;
      }
    }

    const auto node_outs = node.outputs();
    for (std::size_t i = 0; i < node_outs.size(); ++i) {
      poly_map.insert_or_assign(vars[node_outs[i]], Substitution::from_poly(std::move(res[i])));
    }
  }

  return poly_map;
}

[[nodiscard]] constexpr u128 pow2_mod(uint32_t e, u128 mask) noexcept {
  if (e < 128U) {
    return (u128{1} << e) & mask;
  }
  return u128{0};
}

[[nodiscard]] Polynomial build_sp0(
    const Circuit& circuit,
    std::span<const VarId> vars,
    SpecKind spec,
    u128 mask) {
  std::vector<Mono> monos;
  const auto outputs = circuit.outputs();

  const auto push_lit = [&](NetLit lit, u128 weight) {
    const u128 w = weight & mask;
    if (w == 0) {
      return;
    }
    if (lit.net() == 0U) {
      if (lit.negative()) {
        monos.push_back(Mono{w, Term::empty(), 0ULL});
      }
      return;
    }
    const VarId v = vars[lit.net()];
    if (lit.negative()) {
      monos.push_back(Mono{w, Term::empty(), 0ULL});
      const u128 nw = c_neg(w, mask);
      Term t = Term::single(v);
      const uint64_t s = t.sig();
      monos.push_back(Mono{nw, std::move(t), s});
    } else {
      Term t = Term::single(v);
      const uint64_t s = t.sig();
      monos.push_back(Mono{w, std::move(t), s});
    }
  };

  switch (spec) {
    case SpecKind::Miter: {
      const std::size_t w = outputs.size() / 2U;
      for (std::size_t j = 0; j < w; ++j) {
        if (outputs[j] == outputs[w + j]) {
          continue;
        }
        const u128 p2 = pow2_mod(static_cast<uint32_t>(j), mask);
        const u128 np2 = c_neg(p2, mask);
        push_lit(outputs[j], p2);
        push_lit(outputs[w + j], np2);
      }
      break;
    }
    case SpecKind::UnsignedMul:
    case SpecKind::SignedMul: {
      for (std::size_t j = 0; j < outputs.size(); ++j) {
        push_lit(outputs[j], pow2_mod(static_cast<uint32_t>(j), mask));
      }
      const auto inputs = circuit.inputs();
      const std::size_t n = inputs.size() / 2U;
      for (std::size_t i = 0; i < n; ++i) {
        for (std::size_t k = 0; k < n; ++k) {
          if (i + k < outputs.size()) {
            const VarId va = vars[inputs[i]];
            const VarId vb = vars[inputs[n + k]];
            const u128 p2 = pow2_mod(static_cast<uint32_t>(i + k), mask);
            const bool is_neg =
                (spec == SpecKind::SignedMul) && ((i == n - 1U) != (k == n - 1U));
            const u128 c = is_neg ? p2 : c_neg(p2, mask);
            Term t;
            if (va == vb) {
              t = Term::single(va);
            } else if (va < vb) {
              const std::array<VarId, 2> pair = {va, vb};
              t = Term::from_sorted_dedup_span(pair);
            } else {
              const std::array<VarId, 2> pair = {vb, va};
              t = Term::from_sorted_dedup_span(pair);
            }
            const uint64_t s = t.sig();
            monos.push_back(Mono{c, std::move(t), s});
          }
        }
      }
      break;
    }
  }

  return Polynomial::from_raw_monos(std::move(monos), mask);
}

std::size_t ffcc_get_depth(
    NetId root,
    const Circuit& circuit,
    std::span<const uint32_t> input_gen,
    uint32_t cur_in_gen,
    std::vector<uint32_t>& depth_gen,
    std::vector<std::size_t>& depth_val,
    uint32_t cur_d_gen) {
  if (input_gen[root] == cur_in_gen) {
    return 0U;
  }
  if (depth_gen[root] == cur_d_gen) {
    return depth_val[root];
  }
  std::vector<std::pair<NetId, uint8_t>> stk;
  stk.emplace_back(root, uint8_t{0});
  while (!stk.empty()) {
    const auto [net, state] = stk.back();
    stk.pop_back();
    if (input_gen[net] == cur_in_gen || depth_gen[net] == cur_d_gen) {
      continue;
    }
    if (state == uint8_t{1}) {
      std::size_t depth = 0U;
      if (const auto driver = circuit.nets_at(net).driver(); driver.has_value()) {
        const Node& node = circuit.nodes_at(*driver);
        std::size_t max_child = 0U;
        for (NetLit l : node.inputs()) {
          const NetId c = l.net();
          std::size_t cd = 0U;
          if (input_gen[c] != cur_in_gen && depth_gen[c] == cur_d_gen) {
            cd = depth_val[c];
          }
          max_child = std::max(max_child, cd);
        }
        depth = max_child + 1U;
      }
      depth_gen[net] = cur_d_gen;
      depth_val[net] = depth;
      continue;
    }
    stk.emplace_back(net, uint8_t{1});
    if (const auto driver = circuit.nets_at(net).driver(); driver.has_value()) {
      const auto inps = circuit.nodes_at(*driver).inputs();
      for (std::size_t i = inps.size(); i > 0U; --i) {
        const NetId c = inps[i - 1U].net();
        if (input_gen[c] != cur_in_gen && depth_gen[c] != cur_d_gen) {
          stk.emplace_back(c, uint8_t{0});
        }
      }
    }
  }
  return depth_gen[root] == cur_d_gen ? depth_val[root] : 0U;
}

void ffcc_collect_ordered(
    NetId root,
    const Circuit& circuit,
    std::span<const uint32_t> input_gen,
    uint32_t cur_in_gen,
    std::span<const uint32_t> depth_gen,
    std::span<const std::size_t> depth_val,
    uint32_t cur_d_gen,
    std::vector<NetId>& acc_nets,
    std::vector<NodeId>& acc_nodes) {
  std::vector<std::pair<NetId, uint8_t>> stk;
  stk.emplace_back(root, uint8_t{0});
  std::vector<NetId> children;
  while (!stk.empty()) {
    const auto [net, state] = stk.back();
    stk.pop_back();
    if (input_gen[net] == cur_in_gen) {
      continue;
    }
    const auto driver = circuit.nets_at(net).driver();
    if (!driver.has_value()) {
      continue;
    }
    if (state == uint8_t{1}) {
      acc_nodes.push_back(*driver);
      acc_nets.push_back(net);
      continue;
    }
    const Node& node = circuit.nodes_at(*driver);
    children.clear();
    children.reserve(node.inputs().size());
    for (NetLit l : node.inputs()) {
      children.push_back(l.net());
    }
    std::sort(children.begin(), children.end(), [&](NetId a, NetId b) {
      const std::size_t da = depth_gen[a] == cur_d_gen ? depth_val[a] : 0U;
      const std::size_t db = depth_gen[b] == cur_d_gen ? depth_val[b] : 0U;
      return std::pair<std::size_t, NetId>{da, a} < std::pair<std::size_t, NetId>{db, b};
    });
    stk.emplace_back(net, uint8_t{1});
    for (NetId child : children) {
      stk.emplace_back(child, uint8_t{0});
    }
  }
}

[[nodiscard]] std::vector<std::pair<Cone, bool>> find_ffcc(
    const Circuit& circuit,
    std::span<const VarId> vars,
    uint8_t pair_ratio_threshold) {
  const auto nets = circuit.nets();
  const std::size_t nn = nets.size();
  std::vector<uint8_t> output_nets(nn, 0U);
  for (NetLit o : circuit.outputs()) {
    output_nets[o.net()] = 1U;
  }

  std::vector<uint8_t> is_terminal(nn, 0U);
  std::vector<NetId> terminal_list;
  for (NetId net_id = 0; net_id < nn; ++net_id) {
    const Net& net = nets[net_id];
    if (const auto driver = net.driver(); driver.has_value()) {
      if (circuit.nodes_at(*driver).gate() != Gate::And) {
        continue;
      }
      if (net.loads().size() != 1U || output_nets[net_id] != 0U ||
          circuit.nodes_at(net.loads()[0]).gate() != Gate::And) {
        is_terminal[net_id] = 1U;
        terminal_list.push_back(net_id);
      }
    }
  }

  std::vector<uint32_t> root_to_cone_idx(nn, AR_NONE);
  std::vector<Cone> cones;
  cones.reserve(terminal_list.size());
  DfsScratch dfs_scratch;
  for (NetId root : terminal_list) {
    Cone cone = circuit.get_dfs_cone_scratch(
        root,
        [&](NetId net_id) {
          if (net_id != root && is_terminal[net_id] != 0U) {
            return true;
          }
          if (const auto driver = circuit.nets_at(net_id).driver(); driver.has_value()) {
            return circuit.nodes_at(*driver).gate() != Gate::And;
          }
          return true;
        },
        dfs_scratch);
    root_to_cone_idx[root] = static_cast<uint32_t>(cones.size());
    cones.push_back(std::move(cone));
  }

  std::vector<uint32_t> visited_gen(nn, 0U);
  std::vector<uint32_t> final_in_gen(nn, 0U);
  std::vector<uint32_t> depth_gen(nn, 0U);
  std::vector<std::size_t> depth_val(nn, 0U);
  uint32_t cur_gen = 0U;
  uint32_t cur_d_gen = 0U;

  std::vector<std::pair<Cone, bool>> result;
  result.reserve(cones.size());
  std::vector<uint32_t> queue;
  std::vector<NetId> final_inputs;
  std::vector<VarId> input_vars;

  for (std::size_t ci = 0; ci < cones.size(); ++ci) {
    const Cone& cone = cones[ci];
    if (cone.nodes.size() < 3U) {
      result.emplace_back(cone, false);
      continue;
    }

    ++cur_gen;
    final_inputs.clear();
    queue.clear();
    queue.push_back(static_cast<uint32_t>(ci));
    while (!queue.empty()) {
      const Cone& curr = cones[queue.back()];
      queue.pop_back();
      for (NetId inp : curr.inputs) {
        if (visited_gen[inp] == cur_gen) {
          continue;
        }
        visited_gen[inp] = cur_gen;
        const uint32_t up_idx = root_to_cone_idx[inp];
        if (up_idx != AR_NONE && cones[up_idx].nodes.size() < 5U) {
          queue.push_back(up_idx);
        } else if (final_in_gen[inp] != cur_gen) {
          final_in_gen[inp] = cur_gen;
          final_inputs.push_back(inp);
        }
      }
    }

    input_vars.clear();
    input_vars.reserve(final_inputs.size());
    for (NetId n : final_inputs) {
      input_vars.push_back(vars[n]);
    }
    std::sort(input_vars.begin(), input_vars.end());
    std::size_t pair_cnt = 0U;
    for (std::size_t i = 1U; i < input_vars.size(); ++i) {
      if (is_ha_pair(input_vars[i - 1U], input_vars[i])) {
        ++pair_cnt;
      }
    }
    const bool is_conv =
        pair_cnt * 20U > final_inputs.size() * static_cast<std::size_t>(pair_ratio_threshold);

    if (is_conv) {
      std::sort(final_inputs.begin(), final_inputs.end());
      ++cur_d_gen;
      (void)ffcc_get_depth(
          cone.root, circuit, final_in_gen, cur_gen, depth_gen, depth_val, cur_d_gen);
      std::vector<NetId> final_nets;
      std::vector<NodeId> final_nodes;
      ffcc_collect_ordered(
          cone.root,
          circuit,
          final_in_gen,
          cur_gen,
          depth_gen,
          depth_val,
          cur_d_gen,
          final_nets,
          final_nodes);
      Cone reordered{
          cone.root,
          final_inputs,
          std::move(final_nets),
          std::move(final_nodes),
      };
      result.emplace_back(std::move(reordered), true);
    } else {
      result.emplace_back(cone, false);
    }
  }

  return result;
}

using HeapItem = std::pair<uint32_t, VarId>;

struct MaxHeap {
  std::vector<HeapItem> data;

  [[nodiscard]] bool empty() const noexcept { return data.empty(); }

  void push(HeapItem item) {
    data.push_back(item);
    std::size_t i = data.size() - 1U;
    while (i > 0U) {
      const std::size_t p = (i - 1U) / 2U;
      if (data[p] < data[i]) {
        std::swap(data[p], data[i]);
        i = p;
      } else {
        break;
      }
    }
  }

  [[nodiscard]] HeapItem pop() {
    const HeapItem top = data[0];
    data[0] = data.back();
    data.pop_back();
    const std::size_t n = data.size();
    std::size_t i = 0U;
    for (;;) {
      std::size_t best = i;
      const std::size_t l = 2U * i + 1U;
      const std::size_t r = l + 1U;
      if (l < n && data[best] < data[l]) {
        best = l;
      }
      if (r < n && data[best] < data[r]) {
        best = r;
      }
      if (best == i) {
        break;
      }
      std::swap(data[i], data[best]);
      i = best;
    }
    return top;
  }
};

struct FifoQueue {
  std::vector<VarId> data;
  std::size_t head{0};

  [[nodiscard]] bool empty() const noexcept { return head >= data.size(); }
  void push(VarId v) { data.push_back(v); }
  [[nodiscard]] VarId pop() noexcept { return data[head++]; }
};

struct TopoVar {
  VarMap<std::vector<VarId>> adj;
  VarMap<std::size_t> in_degree;
  std::vector<VarId> queue;

  [[nodiscard]] static TopoVar build(VarMap<std::vector<VarId>> adj_map) {
    VarMap<std::size_t> deg;
    for (const auto& entry : adj_map.entries()) {
      (void)deg.get_or_emplace_with(entry.key, []() { return std::size_t{0}; });
      for (VarId u : entry.value) {
        ++deg.get_or_emplace_with(u, []() { return std::size_t{0}; });
      }
    }
    std::vector<VarId> q;
    for (const auto& entry : deg.entries()) {
      if (entry.value == 0U) {
        q.push_back(entry.key);
      }
    }
    // Keep deterministic ascending `VarId` order matching Rust's `BTreeMap` iteration.
    std::sort(q.begin(), q.end());
    return TopoVar{
        std::move(adj_map),
        std::move(deg),
        std::move(q),
    };
  }

  [[nodiscard]] std::vector<VarId> max_id_tiered(
      const VarMap<uint8_t>* tiers,
      const VarMap<uint32_t>& var_key) const {
    VarMap<std::size_t> cur_deg = in_degree;
    std::array<MaxHeap, 3> heaps;

    const auto key_of = [&](VarId v) -> uint32_t {
      return var_key.get_copy_or(v, uint32_t{0});
    };
    const auto tier_of = [&](VarId v) -> std::size_t {
      const uint8_t t = tiers != nullptr ? tiers->get_copy_or(v, uint8_t{2}) : uint8_t{2};
      return t < 3U ? static_cast<std::size_t>(t) : 2U;
    };

    for (VarId v : queue) {
      heaps[tier_of(v)].push(HeapItem{key_of(v), v});
    }

    std::vector<VarId> res;
    res.reserve(in_degree.size());
    for (;;) {
      std::optional<VarId> u;
      for (auto& h : heaps) {
        if (!h.empty()) {
          u = h.pop().second;
          break;
        }
      }
      if (!u.has_value()) {
        break;
      }
      res.push_back(*u);
      if (const auto adj_idx = adj.find_idx(*u); adj_idx.has_value()) {
        for (VarId v : adj.at_idx(*adj_idx)) {
          if (const auto deg_idx = cur_deg.find_idx(v); deg_idx.has_value()) {
            std::size_t& d = cur_deg.at_idx(*deg_idx);
            --d;
            if (d == 0U) {
              heaps[tier_of(v)].push(HeapItem{key_of(v), v});
            }
          }
        }
      }
    }
    std::reverse(res.begin(), res.end());
    return res;
  }

  [[nodiscard]] std::vector<VarId> bfs() const {
    VarMap<std::size_t> cur_deg = in_degree;
    FifoQueue q{queue, 0U};
    std::vector<VarId> res;
    res.reserve(in_degree.size());
    while (!q.empty()) {
      const VarId u = q.pop();
      res.push_back(u);
      if (const auto adj_idx = adj.find_idx(u); adj_idx.has_value()) {
        for (VarId v : adj.at_idx(*adj_idx)) {
          if (const auto deg_idx = cur_deg.find_idx(v); deg_idx.has_value()) {
            std::size_t& d = cur_deg.at_idx(*deg_idx);
            --d;
            if (d == 0U) {
              q.push(v);
            }
          }
        }
      }
    }
    std::reverse(res.begin(), res.end());
    return res;
  }

  [[nodiscard]] std::vector<VarId> bfs_tiered(const VarMap<uint8_t>* tiers) const {
    if (tiers == nullptr) {
      return bfs();
    }
    VarMap<std::size_t> cur_deg = in_degree;
    std::array<FifoQueue, 3> qs;
    const auto tier_of = [&](VarId v) -> std::size_t {
      const uint8_t t = tiers->get_copy_or(v, uint8_t{2});
      return t < 3U ? static_cast<std::size_t>(t) : 2U;
    };
    for (VarId v : queue) {
      qs[tier_of(v)].push(v);
    }

    std::vector<VarId> res;
    res.reserve(in_degree.size());
    for (;;) {
      std::optional<VarId> u;
      for (auto& q : qs) {
        if (!q.empty()) {
          u = q.pop();
          break;
        }
      }
      if (!u.has_value()) {
        break;
      }
      res.push_back(*u);
      if (const auto adj_idx = adj.find_idx(*u); adj_idx.has_value()) {
        for (VarId v : adj.at_idx(*adj_idx)) {
          if (const auto deg_idx = cur_deg.find_idx(v); deg_idx.has_value()) {
            std::size_t& d = cur_deg.at_idx(*deg_idx);
            --d;
            if (d == 0U) {
              qs[tier_of(v)].push(v);
            }
          }
        }
      }
    }
    std::reverse(res.begin(), res.end());
    return res;
  }

  void dfs_visit_iterative(VarId root, VarSet& visited, std::vector<VarId>& res) const {
    if (visited.contains(root)) {
      return;
    }
    struct Frame {
      VarId node{0};
      bool post{false};
    };
    std::vector<Frame> stack;
    stack.push_back(Frame{root, false});
    while (!stack.empty()) {
      const Frame top = stack.back();
      stack.pop_back();
      if (top.post) {
        res.push_back(top.node);
        continue;
      }
      if (!visited.insert(top.node)) {
        continue;
      }
      stack.push_back(Frame{top.node, true});
      if (const auto adj_idx = adj.find_idx(top.node); adj_idx.has_value()) {
        const auto& nbrs = adj.at_idx(*adj_idx);
        for (std::size_t i = nbrs.size(); i > 0U; --i) {
          const VarId child = nbrs[i - 1U];
          if (!visited.contains(child)) {
            stack.push_back(Frame{child, false});
          }
        }
      }
    }
  }

  [[nodiscard]] std::vector<VarId> dfs() const {
    VarSet visited;
    std::vector<VarId> res;
    res.reserve(in_degree.size());
    for (VarId node : queue) {
      dfs_visit_iterative(node, visited, res);
    }
    return res;
  }

  [[nodiscard]] std::vector<VarId> dfs_tiered(const VarMap<uint8_t>* tiers) const {
    if (tiers == nullptr) {
      return dfs();
    }
    VarSet visited;
    std::vector<VarId> res;
    res.reserve(in_degree.size());
    // Visit tier 2, then tier 1, then tier 0 so `Domain::Vec` pop_back pops tier 0 first.
    for (uint8_t target_tier : std::array<uint8_t, 3>{2U, 1U, 0U}) {
      for (VarId node : queue) {
        if (tiers->get_copy_or(node, uint8_t{2}) == target_tier) {
          dfs_visit_iterative(node, visited, res);
        }
      }
    }
    return res;
  }

  void update(VarId target) {
    for (std::size_t i = 0; i < queue.size(); ++i) {
      if (queue[i] == target) {
        if (i + 1U != queue.size()) {
          queue[i] = queue.back();
        }
        queue.pop_back();
        break;
      }
    }
    if (const auto adj_idx = adj.find_idx(target); adj_idx.has_value()) {
      for (VarId neighbor : adj.at_idx(*adj_idx)) {
        if (const auto deg_idx = in_degree.find_idx(neighbor); deg_idx.has_value()) {
          std::size_t& deg = in_degree.at_idx(*deg_idx);
          --deg;
          if (deg == 0U) {
            queue.push_back(neighbor);
          }
        }
      }
    }
  }
};

struct Domain {
  bool is_topo_val{false};
  TopoVar topo_val;
  std::vector<VarId> vec_val;

  [[nodiscard]] static Domain topo(TopoVar t) {
    return Domain{true, std::move(t), {}};
  }

  [[nodiscard]] static Domain vec(std::vector<VarId> v) {
    return Domain{false, TopoVar{}, std::move(v)};
  }

  [[nodiscard]] bool is_topo() const noexcept { return is_topo_val; }

  [[nodiscard]] std::span<const VarId> candidates() const noexcept {
    if (is_topo_val) {
      return topo_val.queue;
    }
    if (vec_val.empty()) {
      return {};
    }
    return std::span<const VarId>{vec_val}.last(1U);
  }

  void update(VarId target) {
    if (is_topo_val) {
      topo_val.update(target);
    } else if (!vec_val.empty()) {
      vec_val.pop_back();
    }
  }
};

struct FlipManager {
  VarSet flipped;

  [[nodiscard]] bool is_flip(VarId v) const noexcept { return flipped.contains(v); }

  [[nodiscard]] Polynomial normalize(
      VarId root,
      std::span<const VarId> new_vars,
      const Polynomial& poly) const {
    Polynomial p = poly;
    for (VarId v : new_vars) {
      if (is_flip(v)) {
        p.neg_var(v);
      }
    }
    if (is_flip(root)) {
      p.neg_self();
    }
    return p;
  }

  [[nodiscard]] std::vector<VarId> greedy_flip(
      IndexedPoly& poly,
      std::span<const VarId> vars) {
    std::vector<VarId> accepted;
    for (VarId v : vars) {
      if (v > 0 && !flipped.contains(v)) {
        if (poly.probe_neg_var_size(v) < poly.size()) {
          poly.neg_var(v);
          flipped.insert(v);
          accepted.push_back(v);
        }
      }
    }
    return accepted;
  }
};

struct EngineState {
  IndexedPoly poly;
  Domain domain;
  std::optional<FlipManager> flip;
  std::vector<ArtOp> art;
};

enum class AbortReason : uint8_t {
  Timeout,
  TermLimit,
  StepLimit,
  Cancelled,
};

struct ExecGuard {
  std::size_t max_terms{0};
  std::size_t max_steps{0};
  std::size_t steps{0};
  std::size_t peak_terms{0};

  [[nodiscard]] std::optional<AbortReason> check(std::size_t cur_terms) noexcept {
    if (cur_terms > peak_terms) {
      peak_terms = cur_terms;
    }
    if (cur_terms > max_terms) {
      return AbortReason::TermLimit;
    }
    if (steps >= max_steps) {
      return AbortReason::StepLimit;
    }
    return std::nullopt;
  }
};

[[nodiscard]] VarMap<std::vector<VarId>> build_cone_adj(
    const Cone& cone,
    const Circuit& circuit,
    std::span<const VarId> vars) {
  std::vector<uint8_t> is_input(circuit.nets().size(), 0U);
  for (NetId inp : cone.inputs) {
    is_input[inp] = 1U;
  }
  VarMap<std::vector<VarId>> adj;
  for (NodeId nid : cone.nodes) {
    const Node& node = circuit.nodes_at(nid);
    if (node.outputs()[0] == cone.root) {
      continue;
    }
    const VarId out_v = vars[node.outputs()[0]];
    std::vector<VarId> ins;
    for (NetLit l : node.inputs()) {
      if (is_input[l.net()] == 0U) {
        ins.push_back(vars[l.net()]);
      }
    }
    adj.insert_or_assign(out_v, std::move(ins));
  }
  return adj;
}

template <std::size_t Depth>
Expected<std::pair<IndexedPoly, std::vector<ArtOp>>, AbortReason> process_cone_with_state(
    const Cone& cone,
    IndexedPoly poly,
    bool is_conv,
    const VarMap<Substitution>& subs,
    const Circuit& circuit,
    std::span<const VarId> vars,
    std::size_t size_limit,
    FlipManager* external_flip,
    ExecGuard& guard);

struct TrialReady {
  IndexedPoly poly;
  std::vector<ArtOp> ops;
  std::vector<VarId> flips;
};

struct ProbeResult {
  std::size_t new_size{0};
  std::optional<TrialReady> ready;
};

template <std::size_t Depth>
[[nodiscard]] Expected<ProbeResult, AbortReason> probe_var_fast(
    const IndexedPoly& poly,
    const FlipManager* flip,
    VarId var,
    const VarMap<Substitution>& subs,
    const Circuit& circuit,
    std::span<const VarId> vars,
    std::size_t probe_limit,
    std::size_t cur_size,
    uint32_t max_ratio_milli,
    ExecGuard& guard) {
  guard.steps += 1U;
  if (!poly.contains_var(var)) {
    return ProbeResult{poly.size(), std::nullopt};
  }
  const auto sub_idx = subs.find_idx(var);
  if (!sub_idx.has_value()) {
    return ProbeResult{poly.size(), std::nullopt};
  }
  const std::size_t hard_lim = std::min(probe_limit, guard.max_terms);
  const Substitution& sub = subs.at_idx(*sub_idx);

  if (!sub.is_cone) {
    const Polynomial& gate_poly = sub.poly;
    if (flip != nullptr) {
      const std::vector<VarId> new_vars = gate_poly.distinct_vars();
      const Polynomial rhs = flip->normalize(var, new_vars, gate_poly);
      const auto sz_res = poly.probe_size(var, rhs, hard_lim);
      if (!sz_res.has_value()) {
        return make_unexpected(AbortReason::TermLimit);
      }
      const std::size_t sz = sz_res.value();
      if (ratio_below_milli(sz, cur_size, max_ratio_milli)) {
        // Flips can only shrink further; let `reduce_var` apply directly without cloning.
        return ProbeResult{sz, std::nullopt};
      }
      IndexedPoly trial = poly;
      if (!trial.substitute_checked(var, rhs, hard_lim).has_value()) {
        return make_unexpected(AbortReason::TermLimit);
      }
      std::vector<ArtOp> ops;
      ops.reserve(2U);
      ops.push_back(ArtOp::subst(var));
      FlipManager fm_copy = *flip;
      std::vector<VarId> new_flips = fm_copy.greedy_flip(trial, new_vars);
      for (VarId fv : new_flips) {
        ops.push_back(ArtOp::flip(fv));
      }
      const std::size_t t_sz = trial.size();
      return ProbeResult{
          t_sz,
          TrialReady{std::move(trial), std::move(ops), std::move(new_flips)},
      };
    }

    const auto sz_res = poly.probe_size(var, gate_poly, hard_lim);
    if (!sz_res.has_value()) {
      return make_unexpected(AbortReason::TermLimit);
    }
    return ProbeResult{sz_res.value(), std::nullopt};
  }

  if constexpr (Depth == 0U) {
    (void)circuit;
    (void)vars;
    return make_unexpected(AbortReason::TermLimit);
  } else {
    IndexedPoly trial = poly;
    const std::vector<VarId> new_vars = sub.poly.distinct_vars();
    std::optional<Polynomial> normalized;
    const Polynomial* rhs = &sub.poly;
    if (flip != nullptr) {
      normalized = flip->normalize(var, new_vars, sub.poly);
      rhs = &(*normalized);
    }
    if (!trial.substitute_checked(var, *rhs, hard_lim).has_value()) {
      return make_unexpected(AbortReason::TermLimit);
    }
    std::vector<ArtOp> ops;
    ops.reserve(2U);
    ops.push_back(ArtOp::subst(var));
    std::optional<FlipManager> fm_opt =
        flip != nullptr ? std::optional<FlipManager>(*flip) : std::nullopt;
    std::vector<VarId> all_flips;
    if (fm_opt.has_value()) {
      for (VarId fv : fm_opt->greedy_flip(trial, new_vars)) {
        ops.push_back(ArtOp::flip(fv));
        all_flips.push_back(fv);
      }
    }
    auto cone_res = process_cone_with_state<Depth>(
        sub.cone,
        std::move(trial),
        sub.is_conv,
        subs,
        circuit,
        vars,
        probe_limit,
        fm_opt.has_value() ? &(*fm_opt) : nullptr,
        guard);
    if (!cone_res.has_value()) {
      return make_unexpected(cone_res.error());
    }
    auto& [after_cone, cone_ops] = cone_res.value();
    ops.insert(ops.end(), cone_ops.begin(), cone_ops.end());
    for (const ArtOp& op : ops) {
      if (op.kind == ArtOp::Kind::Flip &&
          std::find(all_flips.begin(), all_flips.end(), op.var) == all_flips.end()) {
        all_flips.push_back(op.var);
      }
    }
    const std::size_t t_sz = after_cone.size();
    return ProbeResult{
        t_sz,
        TrialReady{std::move(after_cone), std::move(ops), std::move(all_flips)},
    };
  }
}

Expected<void, AbortReason> apply_rule(
    EngineState& state,
    VarId var,
    const Polynomial& gate_poly,
    std::optional<std::size_t> probe_limit,
    ExecGuard& guard) {
  const std::vector<VarId> new_vars = gate_poly.distinct_vars();
  std::optional<Polynomial> normalized;
  const Polynomial* rhs = &gate_poly;
  if (state.flip.has_value()) {
    normalized = state.flip->normalize(var, new_vars, gate_poly);
    rhs = &(*normalized);
  }
  const std::size_t hard_lim =
      probe_limit.has_value() ? std::min(*probe_limit, guard.max_terms) : guard.max_terms;
  if (!state.poly.substitute_checked(var, *rhs, hard_lim).has_value()) {
    return make_unexpected(AbortReason::TermLimit);
  }
  if (state.poly.size() > guard.peak_terms) {
    guard.peak_terms = state.poly.size();
  }
  state.art.push_back(ArtOp::subst(var));
  if (state.flip.has_value()) {
    for (VarId fv : state.flip->greedy_flip(state.poly, new_vars)) {
      state.art.push_back(ArtOp::flip(fv));
    }
  }
  return {};
}

template <std::size_t Depth>
Expected<void, AbortReason> reduce_var(
    EngineState& state,
    VarId var,
    const VarMap<Substitution>& subs,
    const Circuit& circuit,
    std::span<const VarId> vars,
    std::optional<std::size_t> probe_limit,
    ExecGuard& guard) {
  guard.steps += 1U;
  state.domain.update(var);

  if (!state.poly.contains_var(var)) {
    return {};
  }
  const auto sub_idx = subs.find_idx(var);
  if (!sub_idx.has_value()) {
    return {};
  }
  const Substitution& sub = subs.at_idx(*sub_idx);

  if (!sub.is_cone) {
    const Polynomial& gate_poly = sub.poly;
    if (auto res = apply_rule(state, var, gate_poly, probe_limit, guard); !res.has_value()) {
      return res;
    }
    if (!state.flip.has_value()) {
      for (VarId u : gate_poly.distinct_vars()) {
        const auto u_idx = subs.find_idx(u);
        if (!u_idx.has_value()) {
          continue;
        }
        const Substitution& usub = subs.at_idx(*u_idx);
        if (!usub.is_cone && usub.poly.size() <= 4U && state.poly.contains_var(u)) {
          const auto dvs = usub.poly.distinct_vars();
          const bool all_pi = std::all_of(dvs.begin(), dvs.end(), [&](VarId dv) {
            return dv > 0 && !subs.contains(dv);
          });
          if (all_pi) {
            if (auto res = apply_rule(state, u, usub.poly, probe_limit, guard); !res.has_value()) {
              return res;
            }
          }
        }
      }
    }
    return {};
  }

  if constexpr (Depth == 0U) {
    (void)circuit;
    (void)vars;
    return make_unexpected(AbortReason::TermLimit);
  } else {
    if (auto res = apply_rule(state, var, sub.poly, probe_limit, guard); !res.has_value()) {
      return res;
    }
    IndexedPoly taken = std::exchange(state.poly, IndexedPoly::zero(0));
    auto cone_res = process_cone_with_state<Depth>(
        sub.cone,
        std::move(taken),
        sub.is_conv,
        subs,
        circuit,
        vars,
        probe_limit.value_or(guard.max_terms),
        state.flip.has_value() ? &(*state.flip) : nullptr,
        guard);
    if (!cone_res.has_value()) {
      return make_unexpected(cone_res.error());
    }
    state.poly = std::move(cone_res.value().first);
    const auto& cone_ops = cone_res.value().second;
    state.art.insert(state.art.end(), cone_ops.begin(), cone_ops.end());
    return {};
  }
}

template <std::size_t Depth>
Expected<EngineState, AbortReason> run_engine(
    EngineState state,
    ReductionMode mode,
    uint32_t max_ratio_milli,
    const VarMap<Substitution>& subs,
    const Circuit& circuit,
    std::span<const VarId> vars,
    const VarMap<uint8_t>* tier_map,
    ExecGuard& guard) {
  VarMap<uint32_t> penalty;
  uint8_t phase = 0;

  for (;;) {
    if (const auto err = guard.check(state.poly.size()); err.has_value()) {
      return make_unexpected(*err);
    }
    auto raw_cands = state.domain.candidates();
    if (raw_cands.empty() || state.poly.is_zero()) {
      break;
    }

    // Fast-path: immediately drop any candidate with no substitution or 0 occurrences in `poly`.
    if (state.domain.is_topo()) {
      std::vector<VarId> to_drop;
      for (VarId v : raw_cands) {
        if (!subs.contains(v) || !state.poly.contains_var(v)) {
          to_drop.push_back(v);
        }
      }
      if (!to_drop.empty()) {
        for (VarId v : to_drop) {
          state.domain.update(v);
        }
        continue;
      }
      raw_cands = state.domain.candidates();
      if (raw_cands.empty()) {
        break;
      }
    }

    // For SPEC_MITER sequential cone reduction, filter candidates to active phase (`0 -> 1 -> 2`).
    std::vector<VarId> active_cands;
    if (tier_map != nullptr) {
      for (;;) {
        active_cands.clear();
        for (VarId v : raw_cands) {
          if (tier_map->get_copy_or(v, uint8_t{2}) <= phase) {
            active_cands.push_back(v);
          }
        }
        if (!active_cands.empty() || phase >= 2U) {
          break;
        }
        ++phase;
      }
      if (active_cands.empty()) {
        active_cands.assign(raw_cands.begin(), raw_cands.end());
      }
    } else {
      active_cands.assign(raw_cands.begin(), raw_cands.end());
    }

    if (mode != ReductionMode::Heuristic || active_cands.size() == 1U) {
      const VarId v = active_cands.back();
      if (auto res = reduce_var<Depth>(state, v, subs, circuit, vars, std::nullopt, guard);
          !res.has_value()) {
        return make_unexpected(res.error());
      }
      continue;
    }

    struct CandStat {
      uint32_t score{0};
      VarId v{0};
    };
    std::vector<CandStat> stats;
    stats.reserve(active_cands.size());
    for (VarId v : active_cands) {
      const uint32_t cnt = static_cast<uint32_t>(state.poly.occ_count(v));
      const auto s_idx = subs.find_idx(v);
      const uint32_t ssz = s_idx.has_value() ? static_cast<uint32_t>(sub_size(subs.at_idx(*s_idx))) : 0U;
      const uint32_t p = penalty.get_copy_or(v, uint32_t{1});
      stats.push_back(CandStat{sat_mul_u32(sat_mul_u32(cnt, ssz), p), v});
    }
    std::sort(stats.begin(), stats.end(), [](const CandStat& a, const CandStat& b) {
      return std::pair<uint32_t, VarId>{a.score, a.v} < std::pair<uint32_t, VarId>{b.score, b.v};
    });
    for (std::size_t i = 0; i < stats.size(); ++i) {
      active_cands[i] = stats[i].v;
    }

    const std::size_t cur_size = std::max<std::size_t>(state.poly.size(), 1U);
    const std::size_t probe_lim =
        std::min<std::size_t>(std::max<std::size_t>(sat_mul_sz(cur_size, 5U), 128U), guard.max_terms);

    struct BestPick {
      std::size_t new_size{0};
      VarId v{0};
      std::optional<TrialReady> ready;
    };
    std::optional<BestPick> best;
    bool accepted = false;
    std::size_t probes = 0;

    for (VarId v : active_cands) {
      if (best.has_value() && probes >= 24U) {
        break;
      }
      ++probes;
      if (const auto err = guard.check(state.poly.size()); err.has_value()) {
        return make_unexpected(*err);
      }
      auto probed = probe_var_fast<Depth>(
          state.poly,
          state.flip.has_value() ? &(*state.flip) : nullptr,
          v,
          subs,
          circuit,
          vars,
          probe_lim,
          cur_size,
          max_ratio_milli,
          guard);
      if (!probed.has_value()) {
        const AbortReason reason = probed.error();
        if (reason == AbortReason::Timeout || reason == AbortReason::Cancelled ||
            reason == AbortReason::StepLimit) {
          return make_unexpected(AbortReason::Timeout);
        }
        uint32_t& pen = penalty.get_or_emplace_with(v, []() { return uint32_t{1}; });
        pen = sat_mul_u32(pen, uint32_t{2});
        continue;
      }

      const std::size_t t_len = probed.value().new_size;
      if (t_len > guard.peak_terms) {
        guard.peak_terms = t_len;
      }
      if (ratio_below_milli(t_len, cur_size, max_ratio_milli)) {
        if (probed.value().ready.has_value()) {
          TrialReady tr = std::move(*probed.value().ready);
          state.domain.update(v);
          state.poly = std::move(tr.poly);
          state.art.insert(state.art.end(), tr.ops.begin(), tr.ops.end());
          if (state.flip.has_value()) {
            for (VarId fv : tr.flips) {
              state.flip->flipped.insert(fv);
            }
          }
        } else {
          if (auto res = reduce_var<Depth>(state, v, subs, circuit, vars, probe_lim, guard);
              !res.has_value()) {
            return make_unexpected(res.error());
          }
        }
        accepted = true;
        break;
      }

      uint32_t& pen = penalty.get_or_emplace_with(v, []() { return uint32_t{1}; });
      pen = sat_mul_u32(pen, uint32_t{2});
      if (!best.has_value() || t_len < best->new_size) {
        best = BestPick{t_len, v, std::move(probed.value().ready)};
      }
    }

    if (!accepted) {
      if (best.has_value() && best->ready.has_value()) {
        TrialReady tr = std::move(*best->ready);
        state.domain.update(best->v);
        state.poly = std::move(tr.poly);
        state.art.insert(state.art.end(), tr.ops.begin(), tr.ops.end());
        if (state.flip.has_value()) {
          for (VarId fv : tr.flips) {
            state.flip->flipped.insert(fv);
          }
        }
      } else {
        const VarId v = best.has_value() ? best->v : active_cands[0];
        if (auto res = reduce_var<Depth>(state, v, subs, circuit, vars, std::nullopt, guard);
            !res.has_value()) {
          return make_unexpected(res.error());
        }
      }
    }
  }

  return state;
}

template <std::size_t Depth>
Expected<std::pair<IndexedPoly, std::vector<ArtOp>>, AbortReason> process_cone_with_state(
    const Cone& cone,
    IndexedPoly poly,
    bool is_conv,
    const VarMap<Substitution>& subs,
    const Circuit& circuit,
    std::span<const VarId> vars,
    std::size_t size_limit,
    FlipManager* external_flip,
    ExecGuard& guard) {
  static_assert(Depth > 0U, "process_cone_with_state requires Depth > 0");
  const auto run_sub_engine = [&](IndexedPoly p,
                                  Domain dom,
                                  ReductionMode mode,
                                  uint32_t max_ratio_milli,
                                  std::size_t sub_max_terms)
      -> Expected<EngineState, AbortReason> {
    EngineState st{
        std::move(p),
        std::move(dom),
        external_flip != nullptr ? std::optional<FlipManager>(*external_flip) : std::nullopt,
        {},
    };
    ExecGuard sub_guard{
        sub_max_terms,
        guard.max_steps,
        guard.steps,
        guard.peak_terms,
    };
    auto out = run_engine<Depth - 1U>(
        std::move(st), mode, max_ratio_milli, subs, circuit, vars, nullptr, sub_guard);
    guard.steps = sub_guard.steps;
    guard.peak_terms = std::max(guard.peak_terms, sub_guard.peak_terms);
    return out;
  };

  Expected<EngineState, AbortReason> res = make_unexpected(AbortReason::TermLimit);
  if (is_conv) {
    const std::size_t len = cone.nets.empty() ? 0U : (cone.nets.size() - 1U);
    std::vector<VarId> order;
    order.reserve(len);
    for (std::size_t i = 0; i < len; ++i) {
      order.push_back(vars[cone.nets[i]]);
    }
    res = run_sub_engine(
        std::move(poly),
        Domain::vec(std::move(order)),
        ReductionMode::Bfs,
        10U,
        std::min(sat_mul_sz(size_limit, 10U), guard.max_terms));
  } else {
    TopoVar topo = TopoVar::build(build_cone_adj(cone, circuit, vars));
    const std::size_t tight_lim = std::min(size_limit, guard.max_terms);
    res = run_sub_engine(
        poly, Domain::vec(topo.bfs()), ReductionMode::Bfs, 10U, tight_lim);
    if (!res.has_value() && res.error() == AbortReason::TermLimit) {
      res = run_sub_engine(
          poly, Domain::vec(topo.dfs()), ReductionMode::Dfs, 10U, tight_lim);
    }
    if (!res.has_value() && res.error() == AbortReason::TermLimit) {
      res = run_sub_engine(
          std::move(poly),
          Domain::topo(std::move(topo)),
          ReductionMode::Heuristic,
          50U,
          std::min(sat_mul_sz(size_limit, 10U), guard.max_terms));
    }
  }

  if (!res.has_value()) {
    return make_unexpected(res.error());
  }
  EngineState& done = res.value();
  if (external_flip != nullptr && done.flip.has_value()) {
    for (const ArtOp& op : done.art) {
      if (op.kind == ArtOp::Kind::Flip) {
        external_flip->flipped.insert(op.var);
      }
    }
  }
  return std::pair<IndexedPoly, std::vector<ArtOp>>{
      std::move(done.poly),
      std::move(done.art),
  };
}

struct ConeMask {
  std::vector<uint8_t> in_cone;
  std::size_t gate_count{0};
};

[[nodiscard]] ConeMask collect_cone_nets(
    const Circuit& circuit,
    std::span<const NetLit> out_lits) {
  std::vector<uint8_t> visited(circuit.nets().size(), 0U);
  std::vector<NetId> stack;
  stack.reserve(out_lits.size());
  for (NetLit l : out_lits) {
    stack.push_back(l.net());
  }
  std::size_t gates = 0U;
  while (!stack.empty()) {
    const NetId net = stack.back();
    stack.pop_back();
    if (net == 0U || visited[net] != 0U) {
      continue;
    }
    visited[net] = 1U;
    if (const auto driver = circuit.nets_at(net).driver(); driver.has_value()) {
      ++gates;
      for (NetLit l : circuit.nodes_at(*driver).inputs()) {
        stack.push_back(l.net());
      }
    }
  }
  return ConeMask{std::move(visited), gates};
}

[[nodiscard]] VarMap<uint8_t> build_miter_tiers(
    const Circuit& circuit,
    std::span<const VarId> vars) {
  const auto outputs = circuit.outputs();
  const std::size_t w = outputs.size() / 2U;
  std::vector<NetLit> diff_a;
  std::vector<NetLit> diff_b;
  for (std::size_t j = 0; j < w; ++j) {
    if (outputs[j] != outputs[w + j]) {
      diff_a.push_back(outputs[j]);
      diff_b.push_back(outputs[w + j]);
    }
  }
  const ConeMask cone_a = collect_cone_nets(circuit, diff_a);
  const ConeMask cone_b = collect_cone_nets(circuit, diff_b);

  // Pick smaller cone first; tie-break `outB` (`cone_b`) so RHS `*` collapses first.
  const std::vector<uint8_t>& first =
      (cone_a.gate_count < cone_b.gate_count) ? cone_a.in_cone : cone_b.in_cone;
  const std::vector<uint8_t>& second =
      (cone_a.gate_count < cone_b.gate_count) ? cone_b.in_cone : cone_a.in_cone;

  const auto is_pi_only = [&](NetId n) -> bool {
    const auto drv = circuit.nets_at(n).driver();
    if (!drv.has_value()) {
      return false;
    }
    for (NetLit l : circuit.nodes_at(*drv).inputs()) {
      if (l.net() != 0U && circuit.nets_at(l.net()).driver().has_value()) {
        return false;
      }
    }
    return true;
  };

  VarMap<uint8_t> tiers;
  for (NetId n = 1U; n < first.size(); ++n) {
    if (first[n] != 0U) {
      const uint8_t tier = (second[n] != 0U && !is_pi_only(n)) ? 2U : 0U;
      tiers.insert_or_assign(vars[n], tier);
    }
  }
  for (NetId n = 1U; n < second.size(); ++n) {
    if (second[n] != 0U && first[n] == 0U) {
      tiers.insert_or_assign(vars[n], uint8_t{1});
    }
  }
  return tiers;
}

struct StrategyOk {
  std::vector<uint8_t> art_bytes;
  std::size_t peak_terms{0};
  std::size_t steps{0};
};

struct StrategyErr {
  SolveStatus status{SolveStatus::Timeout};
  std::size_t peak_terms{0};
  std::size_t steps{0};
};

using StrategyResult = Expected<StrategyOk, StrategyErr>;

[[nodiscard]] SolveStatus abort_to_solve_status(AbortReason r) noexcept {
  switch (r) {
    case AbortReason::Timeout:
    case AbortReason::Cancelled:
      return SolveStatus::Timeout;
    case AbortReason::TermLimit:
    case AbortReason::StepLimit:
      return SolveStatus::Limit;
  }
  return SolveStatus::Timeout;
}

[[nodiscard]] StrategyResult run_single_strategy(
    const RawAig& aig,
    const Circuit& circuit,
    SpecKind spec,
    uint32_t w,
    StrategyConfig strat,
    std::size_t max_terms,
    std::size_t max_steps) {
  const u128 mask = coeff_mask(w);
  const std::vector<VarId> vars = init_vars(circuit);
  Polynomial start_poly = build_sp0(circuit, vars, spec, mask);

  if (start_poly.is_zero() && spec == SpecKind::Miter) {
    return StrategyOk{emit_trivial_miter_art(aig), 0U, 0U};
  }

  VarMap<Substitution> subs = init_poly_map(circuit, vars, mask);
  VarMap<std::vector<VarId>> final_adj;
  std::vector<ArtCone> art_cones;
  ExecGuard guard{max_terms, max_steps, 0U, start_poly.size()};

  auto ffccs = find_ffcc(circuit, vars, cone_expansion_threshold(strat.cone_expansion));
  for (auto& [cone, is_conv] : ffccs) {
    const VarId root_var = vars[cone.root];
    std::vector<VarId> cin;
    cin.reserve(cone.inputs.size());
    for (NetId n : cone.inputs) {
      cin.push_back(vars[n]);
    }
    final_adj.insert_or_assign(root_var, std::move(cin));

    if (strat.delay) {
      if (const auto idx = subs.find_idx(root_var); idx.has_value()) {
        Substitution& cur = subs.at_idx(*idx);
        if (!cur.is_cone) {
          cur = Substitution::from_cone(std::move(cone), is_conv, std::move(cur.poly));
        }
      }
    } else if (const auto idx = subs.find_idx(root_var);
               idx.has_value() && !subs.at_idx(*idx).is_cone) {
      Polynomial base_p = std::move(subs.take(root_var)->poly);
      auto cone_res = process_cone_with_state<1U>(
          cone,
          IndexedPoly::from_polynomial(std::move(base_p)),
          is_conv,
          subs,
          circuit,
          vars,
          max_terms,
          nullptr,
          guard);
      if (!cone_res.has_value()) {
        return make_unexpected(
            StrategyErr{abort_to_solve_status(cone_res.error()), guard.peak_terms, guard.steps});
      }
      auto& [opt_poly, cone_ops] = cone_res.value();
      std::vector<VarId> subst_vars;
      for (const ArtOp& op : cone_ops) {
        if (op.kind == ArtOp::Kind::Subst) {
          subst_vars.push_back(op.var);
        }
      }
      art_cones.push_back(ArtCone{root_var, std::move(subst_vars)});
      subs.insert_or_assign(root_var, Substitution::from_poly(opt_poly.to_polynomial()));
    }
  }

  for (const Node& node : circuit.nodes()) {
    if (node.gate() != Gate::And) {
      std::vector<VarId> ins;
      ins.reserve(node.inputs().size() + node.outputs().size());
      for (NetLit l : node.inputs()) {
        ins.push_back(vars[l.net()]);
      }
      for (NetId out_net : node.outputs()) {
        const VarId v = vars[out_net];
        final_adj.insert_or_assign(v, ins);
        ins.push_back(v);
      }
    }
  }

  std::optional<VarMap<uint8_t>> tier_map;
  if (spec == SpecKind::Miter) {
    tier_map = build_miter_tiers(circuit, vars);
  }
  const VarMap<uint8_t>* tier_ptr = tier_map.has_value() ? &(*tier_map) : nullptr;

  VarMap<uint32_t> var_key;
  for (std::size_t net = 0; net < vars.size(); ++net) {
    const VarId v = vars[net];
    const auto h_opt = circuit.hint(net);
    const uint32_t h = h_opt.has_value() ? (*h_opt >> 1U) : static_cast<uint32_t>(net);
    // For multi-output HA/FA, keep carry and sum clustered at the gate's node hint.
    uint32_t& prev = var_key.get_or_emplace_with(v, [h]() { return h; });
    prev = std::max(prev, h);
  }

  TopoVar topo = TopoVar::build(std::move(final_adj));
  Domain domain = [&]() {
    switch (strat.mode) {
      case ReductionMode::MaxId:
        return Domain::vec(topo.max_id_tiered(tier_ptr, var_key));
      case ReductionMode::Bfs:
        return Domain::vec(topo.bfs_tiered(tier_ptr));
      case ReductionMode::Dfs:
        return Domain::vec(topo.dfs_tiered(tier_ptr));
      case ReductionMode::Heuristic:
        return Domain::topo(std::move(topo));
    }
    return Domain::topo(std::move(topo));
  }();

  EngineState init_state{
      IndexedPoly::from_polynomial(std::move(start_poly)),
      std::move(domain),
      strat.flip ? std::optional<FlipManager>(FlipManager{}) : std::nullopt,
      {},
  };

  auto engine_res = run_engine<2U>(
      std::move(init_state),
      strat.mode,
      strat.max_ratio_milli,
      subs,
      circuit,
      vars,
      strat.mode == ReductionMode::Heuristic ? tier_ptr : nullptr,
      guard);
  if (!engine_res.has_value()) {
    return make_unexpected(
        StrategyErr{abort_to_solve_status(engine_res.error()), guard.peak_terms, guard.steps});
  }

  const EngineState& final_state = engine_res.value();
  if (!final_state.poly.is_zero()) {
    return make_unexpected(StrategyErr{SolveStatus::NonZero, guard.peak_terms, guard.steps});
  }

  auto art_res = emit_art(aig, spec, circuit, art_cones, final_state.art);
  if (!art_res.has_value()) {
    return make_unexpected(StrategyErr{SolveStatus::Limit, guard.peak_terms, guard.steps});
  }
  return StrategyOk{std::move(*art_res), guard.peak_terms, guard.steps};
}

[[nodiscard]] std::vector<StrategyConfig> miter_strategies() {
  return {
      StrategyConfig{ReductionMode::MaxId, ConeExpansion::Medium, false, false, 10U},
      StrategyConfig{ReductionMode::Bfs, ConeExpansion::Medium, false, false, 10U},
      StrategyConfig{ReductionMode::Dfs, ConeExpansion::Medium, false, false, 10U},
      StrategyConfig{ReductionMode::Heuristic, ConeExpansion::Low, true, false, 10U},
      StrategyConfig{ReductionMode::Heuristic, ConeExpansion::None, true, true, 50U},
      StrategyConfig{ReductionMode::Heuristic, ConeExpansion::Medium, false, false, 10U},
  };
}

/// All 9 upstream `portfolio.toml` workers ordered by priority:
/// `[W1, W5, W4, W0, W2, W3, W6, W7, W8]`.
[[nodiscard]] std::vector<StrategyConfig> mul_strategies() {
  return {
      // W1: -m heuristic (default single-thread strategy)
      StrategyConfig{ReductionMode::Heuristic, ConeExpansion::Medium, false, false, 10U},
      // W5: -m bfs
      StrategyConfig{ReductionMode::Bfs, ConeExpansion::Medium, false, false, 10U},
      // W4: -m heuristic --max-ratio 0.1 --flip --cone-expansion none
      StrategyConfig{ReductionMode::Heuristic, ConeExpansion::None, true, false, 100U},
      // W0: -m heuristic --cone-expansion low
      StrategyConfig{ReductionMode::Heuristic, ConeExpansion::Low, false, false, 10U},
      // W2: -m heuristic --flip
      StrategyConfig{ReductionMode::Heuristic, ConeExpansion::Medium, true, false, 10U},
      // W3: -m heuristic --flip --cone-expansion none
      StrategyConfig{ReductionMode::Heuristic, ConeExpansion::None, true, false, 10U},
      // W6: -m dfs
      StrategyConfig{ReductionMode::Dfs, ConeExpansion::Medium, false, false, 10U},
      // W7: -m heuristic --cone-expansion none --delay
      StrategyConfig{ReductionMode::Heuristic, ConeExpansion::None, false, true, 10U},
      // W8: -m heuristic --cone-expansion none --delay --flip
      StrategyConfig{ReductionMode::Heuristic, ConeExpansion::None, true, true, 10U},
  };
}

}  // namespace

bool sim_finds_cex(const RawAig& aig, SpecKind spec) {
  const auto w_exp = aig.modulus_width(spec);
  if (!w_exp.has_value()) {
    return false;
  }
  const std::size_t w = static_cast<std::size_t>(w_exp.value());
  const u128 mask = coeff_mask(static_cast<uint32_t>(w));
  const std::size_t maxvar = static_cast<std::size_t>(aig.maxvar());
  SplitMix64 rng(0x9E3779B97F4A7C15ULL);

  std::vector<std::array<uint64_t, 4>> vals(
      maxvar + 1U, std::array<uint64_t, 4>{0ULL, 0ULL, 0ULL, 0ULL});
  for (std::size_t v = 1U; v <= static_cast<std::size_t>(aig.n_in); ++v) {
    vals[v][0] = (rng.next_u64() & ~uint64_t{3}) | uint64_t{2};
    vals[v][1] = rng.next_u64();
    vals[v][2] = rng.next_u64();
    vals[v][3] = rng.next_u64();
  }

  for (std::size_t k = 0U; k < aig.ands.size(); ++k) {
    const AndGate& g = aig.ands[k];
    const auto& a = vals[static_cast<std::size_t>(g.rhs0 >> 1U)];
    const auto& b = vals[static_cast<std::size_t>(g.rhs1 >> 1U)];
    const bool na = (g.rhs0 & 1U) != 0U;
    const bool nb = (g.rhs1 & 1U) != 0U;
    std::array<uint64_t, 4> out{};
    for (std::size_t lane = 0U; lane < 4U; ++lane) {
      const uint64_t va = na ? ~a[lane] : a[lane];
      const uint64_t vb = nb ? ~b[lane] : b[lane];
      out[lane] = va & vb;
    }
    vals[static_cast<std::size_t>(aig.n_in) + 1U + k] = out;
  }

  const auto get_bit = [&](uint32_t lit, std::size_t lane, std::size_t bit) -> u128 {
    const uint64_t v = (vals[static_cast<std::size_t>(lit >> 1U)][lane] >> bit) & 1ULL;
    return static_cast<u128>(v ^ static_cast<uint64_t>(lit & 1U)) & u128{1};
  };

  for (std::size_t lane = 0U; lane < 4U; ++lane) {
    for (std::size_t bit = 0U; bit < 64U; ++bit) {
      switch (spec) {
        case SpecKind::Miter: {
          u128 va = 0;
          u128 vb = 0;
          for (std::size_t j = 0U; j < w; ++j) {
            va |= get_bit(aig.outs[j], lane, bit) << j;
            vb |= get_bit(aig.outs[w + j], lane, bit) << j;
          }
          if (((va ^ vb) & mask) != 0) {
            return true;
          }
          break;
        }
        case SpecKind::UnsignedMul:
        case SpecKind::SignedMul: {
          const std::size_t n = static_cast<std::size_t>(aig.n_in / 2U);
          u128 a_val = 0;
          u128 b_val = 0;
          for (std::size_t i = 0U; i < n; ++i) {
            const u128 ba = static_cast<u128>((vals[1U + i][lane] >> bit) & 1ULL);
            const u128 bb = static_cast<u128>((vals[1U + n + i][lane] >> bit) & 1ULL);
            a_val |= ba << i;
            b_val |= bb << i;
          }
          if (spec == SpecKind::SignedMul && n > 0U && n < 128U) {
            if (((a_val >> (n - 1U)) & u128{1}) != 0) {
              a_val |= ~((u128{1} << n) - u128{1});
            }
            if (((b_val >> (n - 1U)) & u128{1}) != 0) {
              b_val |= ~((u128{1} << n) - u128{1});
            }
          }
          u128 out_val = 0;
          for (std::size_t j = 0U; j < w; ++j) {
            out_val |= get_bit(aig.outs[j], lane, bit) << j;
          }
          const u128 exp = (a_val * b_val) & mask;
          if (((out_val ^ exp) & mask) != 0) {
            return true;
          }
          break;
        }
      }
    }
  }
  return false;
}

std::vector<VarId> init_vars(const Circuit& circuit) {
  const std::size_t num_nets = circuit.nets().size();
  std::vector<VarId> vars(num_nets);
  for (std::size_t i = 0U; i < num_nets; ++i) {
    vars[i] = static_cast<VarId>(i);
  }
  std::size_t ha_idx = 0U;
  for (const Node& node : circuit.nodes()) {
    if (node.gate() == Gate::HalfAdder) {
      const auto outs = node.outputs();
      for (std::size_t j = 0U; j < outs.size(); ++j) {
        vars[outs[j]] = -static_cast<VarId>(3U * ha_idx + 2U - j);
      }
      ++ha_idx;
    }
  }
  return vars;
}

SolveOutcome solve_aig(const RawAig& aig, const SolveConfig& cfg) {
  const auto w_exp = aig.modulus_width(cfg.spec);
  if (!w_exp.has_value()) {
    return SolveOutcome{SolveStatus::NonZero, {}, 0U, 0U, 0ULL};
  }
  const uint32_t w = *w_exp;

  // Fast structural miter check (`outA == outB` everywhere -> zero-gate ART).
  if (cfg.spec == SpecKind::Miter) {
    const std::size_t wu = static_cast<std::size_t>(w);
    bool all_eq = true;
    for (std::size_t j = 0U; j < wu; ++j) {
      if (aig.outs[j] != aig.outs[wu + j]) {
        all_eq = false;
        break;
      }
    }
    if (all_eq) {
      return SolveOutcome{
          SolveStatus::Ok,
          emit_trivial_miter_art(aig),
          0U,
          0U,
          0ULL,
      };
    }
  }

  // Fast deterministic 256-bit simulation pre-filter (< 1 ms on counterexamples).
  if (sim_finds_cex(aig, cfg.spec)) {
    return SolveOutcome{
        SolveStatus::NonZero,
        {},
        0U,
        0U,
        0ULL,
    };
  }

  // Build and extract circuit.
  Circuit circuit = Circuit::from_raw_aig(aig, cfg.spec);
  circuit.fixup_outputs_for_art(aig, cfg.spec);
  constexpr std::array<ExtractPass, 4> kPasses = {
      ExtractPass::Adder,
      ExtractPass::Xor3,
      ExtractPass::Maj,
      ExtractPass::Xor,
  };
  circuit = circuit.apply_extractions(kPasses);
  circuit.fixup_outputs_for_art(aig, cfg.spec);

  std::vector<StrategyConfig> strategies;
  if (cfg.spec == SpecKind::Miter) {
    strategies = miter_strategies();
  } else {
    strategies.push_back(mul_strategies()[0]);
  }

  std::size_t max_terms_seen = 0U;
  std::size_t total_steps = 0U;
  SolveStatus last_err = SolveStatus::Timeout;

  const std::size_t n_strats = strategies.size();
  for (std::size_t idx = 0U; idx < n_strats; ++idx) {
    const StrategyConfig strat = strategies[idx];
    const std::size_t strat_max_terms =
        (cfg.spec == SpecKind::Miter && strat.mode != ReductionMode::Heuristic)
            ? std::min<std::size_t>(cfg.max_terms, 60'000U)
            : cfg.max_terms;

    StrategyResult res = run_single_strategy(
        aig,
        circuit,
        cfg.spec,
        w,
        strat,
        strat_max_terms,
        cfg.max_steps);

    if (res.has_value()) {
      max_terms_seen = std::max(max_terms_seen, res.value().peak_terms);
      total_steps += res.value().steps;
      return SolveOutcome{
          SolveStatus::Ok,
          std::move(res.value().art_bytes),
          max_terms_seen,
          total_steps,
          0ULL,
      };
    }

    const StrategyErr& err = res.error();
    max_terms_seen = std::max(max_terms_seen, err.peak_terms);
    total_steps += err.steps;
    last_err = err.status;
    // NonZero from a completed polynomial reduction without limits is conclusive.
    if (err.status == SolveStatus::NonZero) {
      break;
    }
  }

  return SolveOutcome{
      last_err,
      {},
      max_terms_seen,
      total_steps,
      0ULL,
  };
}

}  // namespace arisca
