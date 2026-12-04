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

#if defined(__wasm32__)
extern "C" {
void arisca_wasm_arena_ctl(uint32_t op) noexcept;
}
#endif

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

enum class SubKind : uint8_t {
  None,
  Poly,
  Cone,
};

struct Substitution {
  SubKind kind{SubKind::None};
  bool is_conv{false};
  Polynomial poly;
  Cone cone;

  [[nodiscard]] bool present() const noexcept { return kind != SubKind::None; }
  [[nodiscard]] bool is_cone() const noexcept { return kind == SubKind::Cone; }

  [[nodiscard]] static Substitution from_poly(Polynomial p) {
    return Substitution{SubKind::Poly, false, std::move(p), Cone{}};
  }

  [[nodiscard]] static Substitution from_cone(Cone c, bool conv, Polynomial base_p) {
    return Substitution{SubKind::Cone, conv, std::move(base_p), std::move(c)};
  }
};

[[nodiscard]] std::size_t sub_size(const Substitution& s) noexcept {
  return s.poly.size();
}

struct InitPolyMapReq {
  const Circuit& circuit;
  std::span<const VarId> vars;
  VarSpace vs;
  const CoeffRing& ring;
};

using Dense8 = std::array<u128, 8>;

[[nodiscard]] [[gnu::always_inline]] inline Dense8 dense_mul(
    const Dense8& a,
    const Dense8& b,
    const CoeffRing& ring,
    std::size_t nmasks) noexcept {
  Dense8 out{};
  for (std::size_t ma = 0U; ma < nmasks; ++ma) {
    if (a[ma] == 0) {
      continue;
    }
    for (std::size_t mb = 0U; mb < nmasks; ++mb) {
      if (b[mb] != 0) {
        out[ma | mb] = ring.add(out[ma | mb], ring.mul(a[ma], b[mb]));
      }
    }
  }
  return out;
}

struct DensePolyReq {
  const Dense8& d;
  std::span<const VarId> dvars;
  std::optional<VarId> neg2_var;
  const CoeffRing& ring;
};

[[nodiscard]] ARISCA_NOINLINE Polynomial dense_to_poly(const DensePolyReq& req) {
  const Dense8& d = req.d;
  const std::span<const VarId> dvars = req.dvars;
  const CoeffRing& ring = req.ring;
  const std::size_t m = dvars.size();
  const std::size_t nmasks = std::size_t{1} << m;
  std::vector<Mono> monos;
  monos.reserve(nmasks + (req.neg2_var.has_value() ? 1U : 0U));
  for (std::size_t mask = 0U; mask < nmasks; ++mask) {
    const u128 c = ring.trunc(d[mask]);
    if (c == 0) {
      continue;
    }
    std::array<VarId, 3> tv{};
    std::size_t len = 0U;
    for (std::size_t bit = 0U; bit < m; ++bit) {
      if ((mask & (std::size_t{1} << bit)) != 0U) {
        tv[len++] = dvars[bit];
      }
    }
    Term t = (len == 0U)   ? Term::empty()
             : (len == 1U) ? Term::single(tv[0])
                           : Term::from_sorted_dedup_span(std::span<const VarId>{tv}.first(len));
    const uint64_t s = t.sig();
    monos.push_back(Mono{c, std::move(t), s});
  }
  if (req.neg2_var.has_value()) {
    const u128 c = ring.neg(ring.trunc(u128{2}));
    if (c != 0) {
      monos.push_back(Mono{c, Term::single(*req.neg2_var), sigbit(*req.neg2_var)});
    }
  }
  return Polynomial::from_raw_monos(std::move(monos), ring);
}

[[nodiscard]] ARISCA_NOINLINE std::vector<Substitution> init_poly_map(
    const InitPolyMapReq& req) {
  const Circuit& circuit = req.circuit;
  const std::span<const VarId> vars = req.vars;
  const VarSpace vs = req.vs;
  const CoeffRing& ring = req.ring;
  std::vector<Substitution> poly_map(vs.size());
  const u128 one = ring.trunc(u128{1});
  const u128 neg_one = ring.neg(one);
  const u128 two = ring.trunc(u128{2});
  const u128 four = ring.trunc(u128{4});

  for (const Node& node : circuit.nodes()) {
    const auto node_outs = node.outputs();
    const auto node_ins = node.inputs();
    std::array<VarId, 3> dvars{};
    std::size_t m = 0U;
    for (NetLit l : node_ins) {
      if (l.net() == 0U) {
        continue;
      }
      const VarId v = vars[l.net()];
      bool seen = false;
      for (std::size_t i = 0U; i < m; ++i) {
        if (dvars[i] == v) {
          seen = true;
          break;
        }
      }
      if (!seen) {
        dvars[m++] = v;
      }
    }
    const auto dv_mut = std::span<VarId>{dvars}.first(m);
    std::sort(dv_mut.begin(), dv_mut.end());

    std::array<Dense8, 3> in_d{};
    for (std::size_t i = 0U; i < node_ins.size(); ++i) {
      const NetLit l = node_ins[i];
      if (l.net() == 0U) {
        if (l.negative()) {
          in_d[i][0] = one;
        }
      } else {
        const VarId v = vars[l.net()];
        std::size_t bit = 0U;
        while (dvars[bit] != v) {
          ++bit;
        }
        const std::size_t mb = std::size_t{1} << bit;
        if (l.negative()) {
          in_d[i][0] = one;
          in_d[i][mb] = neg_one;
        } else {
          in_d[i][mb] = one;
        }
      }
    }

    const std::size_t nmasks = std::size_t{1} << m;
    const Dense8 ab = dense_mul(in_d[0], in_d[1], ring, nmasks);
    Dense8 out0{};
    Dense8 out1{};
    std::optional<VarId> carry_out1;
    const Gate g = node.gate();
    if (g == Gate::And || g == Gate::HalfAdder) {
      out0 = ab;
      if (g == Gate::HalfAdder) {
        carry_out1 = vars[node_outs[0]];
        for (std::size_t k = 0U; k < nmasks; ++k) {
          out1[k] = ring.add(in_d[0][k], in_d[1][k]);
        }
      }
    } else if (g == Gate::Or) {
      for (std::size_t k = 0U; k < nmasks; ++k) {
        out0[k] = ring.sub(ring.add(in_d[0][k], in_d[1][k]), ab[k]);
      }
    } else if (g == Gate::Xor) {
      for (std::size_t k = 0U; k < nmasks; ++k) {
        out0[k] = ring.sub(ring.add(in_d[0][k], in_d[1][k]), ring.mul(two, ab[k]));
      }
    } else {
      const Dense8 ac = dense_mul(in_d[0], in_d[2], ring, nmasks);
      const Dense8 bc = dense_mul(in_d[1], in_d[2], ring, nmasks);
      const Dense8 abc = dense_mul(ab, in_d[2], ring, nmasks);
      if (g == Gate::Xor3) {
        for (std::size_t k = 0U; k < nmasks; ++k) {
          const u128 lin = ring.add(ring.add(in_d[0][k], in_d[1][k]), in_d[2][k]);
          const u128 quad = ring.mul(two, ring.add(ring.add(ab[k], ac[k]), bc[k]));
          const u128 cub = ring.mul(four, abc[k]);
          out0[k] = ring.add(ring.sub(lin, quad), cub);
        }
      } else {
        for (std::size_t k = 0U; k < nmasks; ++k) {
          const u128 pair_sum = ring.add(ring.add(ab[k], ac[k]), bc[k]);
          out0[k] = ring.sub(pair_sum, ring.mul(two, abc[k]));
        }
        if (g == Gate::FullAdder) {
          carry_out1 = vars[node_outs[0]];
          for (std::size_t k = 0U; k < nmasks; ++k) {
            out1[k] = ring.add(ring.add(in_d[0][k], in_d[1][k]), in_d[2][k]);
          }
        }
      }
    }

    const auto dv_span = std::span<const VarId>{dvars}.first(m);
    poly_map[vs.index(vars[node_outs[0]])] =
        Substitution::from_poly(dense_to_poly(DensePolyReq{out0, dv_span, std::nullopt, ring}));
    if (node_outs.size() > 1U) {
      poly_map[vs.index(vars[node_outs[1]])] =
          Substitution::from_poly(dense_to_poly(DensePolyReq{out1, dv_span, carry_out1, ring}));
    }
  }

  return poly_map;
}

[[nodiscard]] constexpr u128 pow2_mod(uint32_t e, CoeffRing ring) noexcept {
  if (e < 128U) {
    return ring.trunc(u128{1} << e);
  }
  return u128{0};
}

struct Sp0Req {
  const Circuit& circuit;
  std::span<const VarId> vars;
  SpecKind spec{SpecKind::UnsignedMul};
  const CoeffRing& ring;
};

[[nodiscard]] ARISCA_NOINLINE Polynomial build_sp0(const Sp0Req& req) {
  const Circuit& circuit = req.circuit;
  const std::span<const VarId> vars = req.vars;
  const SpecKind spec = req.spec;
  const CoeffRing& ring = req.ring;
  std::vector<Mono> monos;
  const auto outputs = circuit.outputs();

  const auto push_lit = [&](NetLit lit, u128 weight) {
    const u128 w = ring.trunc(weight);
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
      const u128 nw = ring.neg(w);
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
        const u128 p2 = pow2_mod(static_cast<uint32_t>(j), ring);
        const u128 np2 = ring.neg(p2);
        push_lit(outputs[j], p2);
        push_lit(outputs[w + j], np2);
      }
      break;
    }
    case SpecKind::UnsignedMul:
    case SpecKind::SignedMul: {
      for (std::size_t j = 0; j < outputs.size(); ++j) {
        push_lit(outputs[j], pow2_mod(static_cast<uint32_t>(j), ring));
      }
      const auto inputs = circuit.inputs();
      const std::size_t n = inputs.size() / 2U;
      for (std::size_t i = 0; i < n; ++i) {
        for (std::size_t k = 0; k < n; ++k) {
          if (i + k < outputs.size()) {
            const VarId va = vars[inputs[i]];
            const VarId vb = vars[inputs[n + k]];
            const u128 p2 = pow2_mod(static_cast<uint32_t>(i + k), ring);
            const bool is_neg =
                (spec == SpecKind::SignedMul) && ((i == n - 1U) != (k == n - 1U));
            const u128 c = is_neg ? p2 : ring.neg(p2);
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

  return Polynomial::from_raw_monos(std::move(monos), ring);
}

struct FfccDepthCtx {
  const Circuit& circuit;
  std::span<const uint32_t> input_gen;
  uint32_t cur_in_gen{0};
  std::vector<uint32_t>& depth_gen;
  std::vector<std::size_t>& depth_val;
  uint32_t cur_d_gen{0};
};

std::size_t ffcc_get_depth(NetId root, FfccDepthCtx& ctx) {
  if (ctx.input_gen[root] == ctx.cur_in_gen) {
    return 0U;
  }
  if (ctx.depth_gen[root] == ctx.cur_d_gen) {
    return ctx.depth_val[root];
  }
  std::vector<std::pair<NetId, uint8_t>> stk;
  stk.emplace_back(root, uint8_t{0});
  while (!stk.empty()) {
    const auto [net, state] = stk.back();
    stk.pop_back();
    if (ctx.input_gen[net] == ctx.cur_in_gen || ctx.depth_gen[net] == ctx.cur_d_gen) {
      continue;
    }
    if (state == uint8_t{1}) {
      std::size_t depth = 0U;
      if (const auto driver = ctx.circuit.nets_at(net).driver(); driver.has_value()) {
        const Node& node = ctx.circuit.nodes_at(*driver);
        std::size_t max_child = 0U;
        for (NetLit l : node.inputs()) {
          const NetId c = l.net();
          std::size_t cd = 0U;
          if (ctx.input_gen[c] != ctx.cur_in_gen && ctx.depth_gen[c] == ctx.cur_d_gen) {
            cd = ctx.depth_val[c];
          }
          max_child = std::max(max_child, cd);
        }
        depth = max_child + 1U;
      }
      ctx.depth_gen[net] = ctx.cur_d_gen;
      ctx.depth_val[net] = depth;
      continue;
    }
    stk.emplace_back(net, uint8_t{1});
    if (const auto driver = ctx.circuit.nets_at(net).driver(); driver.has_value()) {
      const auto inps = ctx.circuit.nodes_at(*driver).inputs();
      for (std::size_t i = inps.size(); i > 0U; --i) {
        const NetId c = inps[i - 1U].net();
        if (ctx.input_gen[c] != ctx.cur_in_gen && ctx.depth_gen[c] != ctx.cur_d_gen) {
          stk.emplace_back(c, uint8_t{0});
        }
      }
    }
  }
  return ctx.depth_gen[root] == ctx.cur_d_gen ? ctx.depth_val[root] : 0U;
}

void ffcc_collect_ordered(
    NetId root,
    const FfccDepthCtx& ctx,
    std::vector<uint32_t>& emit_gen,
    uint32_t cur_emit_gen,
    std::vector<NetId>& acc_nets,
    std::vector<NodeId>& acc_nodes) {
  auto run_pass = [&](bool dedup, std::size_t budget) -> bool {
    const std::size_t base_nets = acc_nets.size();
    const std::size_t base_nodes = acc_nodes.size();
    std::vector<std::pair<NetId, uint8_t>> stk;
    stk.emplace_back(root, uint8_t{0});
    std::vector<NetId> children;
    while (!stk.empty()) {
      const auto [net, state] = stk.back();
      stk.pop_back();
      if (ctx.input_gen[net] == ctx.cur_in_gen || (dedup && emit_gen[net] == cur_emit_gen)) {
        continue;
      }
      const auto driver = ctx.circuit.nets_at(net).driver();
      if (!driver.has_value()) {
        continue;
      }
      if (state == uint8_t{1}) {
        if (dedup) {
          emit_gen[net] = cur_emit_gen;
        }
        if (budget > 0U && acc_nodes.size() - base_nodes >= budget) {
          acc_nets.resize(base_nets);
          acc_nodes.resize(base_nodes);
          return false;
        }
        acc_nodes.push_back(*driver);
        acc_nets.push_back(net);
        continue;
      }
      const Node& node = ctx.circuit.nodes_at(*driver);
      children.clear();
      children.reserve(node.inputs().size());
      for (NetLit l : node.inputs()) {
        const NetId c = l.net();
        if (ctx.input_gen[c] != ctx.cur_in_gen && (!dedup || emit_gen[c] != cur_emit_gen)) {
          children.push_back(c);
        }
      }
      std::sort(children.begin(), children.end(), [&](NetId a, NetId b) {
        const std::size_t da = ctx.depth_gen[a] == ctx.cur_d_gen ? ctx.depth_val[a] : 0U;
        const std::size_t db = ctx.depth_gen[b] == ctx.cur_d_gen ? ctx.depth_val[b] : 0U;
        return std::pair<std::size_t, NetId>{da, a} < std::pair<std::size_t, NetId>{db, b};
      });
      children.erase(std::unique(children.begin(), children.end()), children.end());
      stk.emplace_back(net, uint8_t{1});
      for (NetId child : children) {
        stk.emplace_back(child, uint8_t{0});
      }
    }
    return true;
  };
  if (!run_pass(false, 65536U)) {
    (void)run_pass(true, 0U);
  }
}

struct BaseCones {
  std::vector<Cone> cones;
  std::vector<uint32_t> root_to_cone_idx;
};

[[nodiscard]] ARISCA_NOINLINE BaseCones find_base_ffcc_cones(
    const Circuit& circuit,
    const LoadCsr& load_csr) {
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
      const auto loads = load_csr.loads(net_id);
      if (loads.size() != 1U || output_nets[net_id] != 0U ||
          circuit.nodes_at(loads[0]).gate() != Gate::And) {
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
  return BaseCones{std::move(cones), std::move(root_to_cone_idx)};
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

struct FlatAdj {
  std::vector<VarId> keys;
  std::vector<uint32_t> off;
  std::vector<VarId> dst;

  void add(VarId k, std::span<const VarId> nbrs) {
    if (off.empty()) {
      off.push_back(0U);
    }
    keys.push_back(k);
    dst.insert(dst.end(), nbrs.begin(), nbrs.end());
    off.push_back(static_cast<uint32_t>(dst.size()));
  }
};

struct TopoVar {
  VarSpace vs{};
  std::vector<VarId> id_to_var;
  std::vector<uint32_t> var_to_id;
  std::vector<uint32_t> adj_off;
  std::vector<uint32_t> adj_dst;
  std::vector<uint32_t> in_degree;
  std::vector<VarId> queue;

  [[nodiscard]] uint32_t find_local(VarId v) const noexcept {
    if (!var_to_id.empty()) {
      if (!vs.valid(v)) {
        return AR_NONE;
      }
      return var_to_id[vs.index(v)];
    }
    std::size_t lo = 0U;
    std::size_t hi = id_to_var.size();
    while (lo < hi) {
      const std::size_t mid = lo + (hi - lo) / 2U;
      if (id_to_var[mid] < v) {
        lo = mid + 1U;
      } else if (v < id_to_var[mid]) {
        hi = mid;
      } else {
        return static_cast<uint32_t>(mid);
      }
    }
    return AR_NONE;
  }

  [[nodiscard]] static TopoVar build(VarSpace space, const FlatAdj& raw) {
    TopoVar tv;
    tv.vs = space;
    if (raw.keys.empty()) {
      return tv;
    }

    const bool use_dense = raw.keys.size() > 64U && space.size() > 0U;
    if (use_dense) {
      tv.var_to_id.assign(space.size(), AR_NONE);
      for (VarId k : raw.keys) {
        const std::size_t idx = space.index(k);
        if (tv.var_to_id[idx] == AR_NONE) {
          tv.var_to_id[idx] = 0U;
          tv.id_to_var.push_back(k);
        }
      }
      for (VarId u : raw.dst) {
        const std::size_t idx = space.index(u);
        if (tv.var_to_id[idx] == AR_NONE) {
          tv.var_to_id[idx] = 0U;
          tv.id_to_var.push_back(u);
        }
      }
      std::sort(tv.id_to_var.begin(), tv.id_to_var.end());
      for (std::size_t i = 0U; i < tv.id_to_var.size(); ++i) {
        tv.var_to_id[space.index(tv.id_to_var[i])] = static_cast<uint32_t>(i);
      }
    } else {
      tv.id_to_var.reserve(raw.keys.size() + raw.dst.size());
      tv.id_to_var.insert(tv.id_to_var.end(), raw.keys.begin(), raw.keys.end());
      tv.id_to_var.insert(tv.id_to_var.end(), raw.dst.begin(), raw.dst.end());
      std::sort(tv.id_to_var.begin(), tv.id_to_var.end());
      tv.id_to_var.erase(
          std::unique(tv.id_to_var.begin(), tv.id_to_var.end()), tv.id_to_var.end());
    }

    const std::size_t nv = tv.id_to_var.size();
    std::vector<uint32_t> key_entry(nv, AR_NONE);
    for (std::size_t e = 0U; e < raw.keys.size(); ++e) {
      const uint32_t lid = tv.find_local(raw.keys[e]);
      if (lid != AR_NONE) {
        key_entry[lid] = static_cast<uint32_t>(e);
      }
    }

    tv.adj_off.assign(nv + 1U, 0U);
    tv.in_degree.assign(nv, 0U);
    std::size_t total_edges = 0U;
    for (std::size_t u = 0U; u < nv; ++u) {
      tv.adj_off[u] = static_cast<uint32_t>(total_edges);
      const uint32_t e = key_entry[u];
      if (e != AR_NONE) {
        total_edges += static_cast<std::size_t>(raw.off[e + 1U] - raw.off[e]);
      }
    }
    tv.adj_off[nv] = static_cast<uint32_t>(total_edges);
    tv.adj_dst.reserve(total_edges);
    for (std::size_t u = 0U; u < nv; ++u) {
      const uint32_t e = key_entry[u];
      if (e != AR_NONE) {
        for (uint32_t j = raw.off[e]; j < raw.off[e + 1U]; ++j) {
          const uint32_t v_lid = tv.find_local(raw.dst[j]);
          tv.adj_dst.push_back(v_lid);
          ++tv.in_degree[v_lid];
        }
      }
    }

    // `id_to_var` is sorted ascending, preserving exact deterministic `VarId` order.
    for (std::size_t u = 0U; u < nv; ++u) {
      if (tv.in_degree[u] == 0U) {
        tv.queue.push_back(tv.id_to_var[u]);
      }
    }
    return tv;
  }

  [[nodiscard]] std::vector<VarId> max_id_tiered(
      const std::vector<uint8_t>* tiers,
      std::span<const uint32_t> var_key) const {
    std::vector<uint32_t> cur_deg = in_degree;
    std::array<MaxHeap, 3> heaps;

    const auto key_of = [&](VarId v) -> uint32_t {
      return vs.valid(v) ? var_key[vs.index(v)] : 0U;
    };
    const auto tier_of = [&](VarId v) -> std::size_t {
      const uint8_t t =
          (tiers != nullptr && vs.valid(v)) ? (*tiers)[vs.index(v)] : uint8_t{2};
      return t < 3U ? static_cast<std::size_t>(t) : 2U;
    };

    for (VarId v : queue) {
      heaps[tier_of(v)].push(HeapItem{key_of(v), v});
    }

    std::vector<VarId> res;
    res.reserve(id_to_var.size());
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
      const uint32_t u_lid = find_local(*u);
      if (u_lid != AR_NONE) {
        for (uint32_t ei = adj_off[u_lid]; ei < adj_off[u_lid + 1U]; ++ei) {
          const uint32_t v_lid = adj_dst[ei];
          --cur_deg[v_lid];
          if (cur_deg[v_lid] == 0U) {
            const VarId v = id_to_var[v_lid];
            heaps[tier_of(v)].push(HeapItem{key_of(v), v});
          }
        }
      }
    }
    std::reverse(res.begin(), res.end());
    return res;
  }

  [[nodiscard]] std::vector<VarId> bfs_tiered(const std::vector<uint8_t>* tiers) const {
    std::vector<uint32_t> cur_deg = in_degree;
    std::array<FifoQueue, 3> qs;
    const auto tier_of = [&](VarId v) -> std::size_t {
      if (tiers == nullptr) {
        return 0U;
      }
      const uint8_t t = vs.valid(v) ? (*tiers)[vs.index(v)] : uint8_t{2};
      return t < 3U ? static_cast<std::size_t>(t) : 2U;
    };
    for (VarId v : queue) {
      qs[tier_of(v)].push(v);
    }

    std::vector<VarId> res;
    res.reserve(id_to_var.size());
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
      const uint32_t u_lid = find_local(*u);
      if (u_lid != AR_NONE) {
        for (uint32_t ei = adj_off[u_lid]; ei < adj_off[u_lid + 1U]; ++ei) {
          const uint32_t v_lid = adj_dst[ei];
          --cur_deg[v_lid];
          if (cur_deg[v_lid] == 0U) {
            const VarId v = id_to_var[v_lid];
            qs[tier_of(v)].push(v);
          }
        }
      }
    }
    std::reverse(res.begin(), res.end());
    return res;
  }

  void dfs_visit_iterative(
      uint32_t root_lid,
      std::vector<uint8_t>& visited,
      std::vector<VarId>& res) const {
    if (root_lid == AR_NONE || visited[root_lid] != 0U) {
      return;
    }
    struct Frame {
      uint32_t lid{0};
      bool post{false};
    };
    std::vector<Frame> stack;
    stack.push_back(Frame{root_lid, false});
    while (!stack.empty()) {
      const Frame top = stack.back();
      stack.pop_back();
      if (top.post) {
        res.push_back(id_to_var[top.lid]);
        continue;
      }
      if (visited[top.lid] != 0U) {
        continue;
      }
      visited[top.lid] = 1U;
      stack.push_back(Frame{top.lid, true});
      const uint32_t beg = adj_off[top.lid];
      const uint32_t end = adj_off[top.lid + 1U];
      for (uint32_t ei = end; ei > beg; --ei) {
        const uint32_t child = adj_dst[ei - 1U];
        if (visited[child] == 0U) {
          stack.push_back(Frame{child, false});
        }
      }
    }
  }

  [[nodiscard]] std::vector<VarId> dfs_tiered(const std::vector<uint8_t>* tiers) const {
    std::vector<uint8_t> visited(id_to_var.size(), 0U);
    std::vector<VarId> res;
    res.reserve(id_to_var.size());
    if (tiers == nullptr) {
      for (VarId node : queue) {
        dfs_visit_iterative(find_local(node), visited, res);
      }
      return res;
    }
    // Visit tier 2, then tier 1, then tier 0 so `Domain::Vec` pop_back pops tier 0 first.
    for (uint8_t target_tier : std::array<uint8_t, 3>{2U, 1U, 0U}) {
      for (VarId node : queue) {
        const uint8_t t = vs.valid(node) ? (*tiers)[vs.index(node)] : uint8_t{2};
        if (t == target_tier) {
          dfs_visit_iterative(find_local(node), visited, res);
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
    const uint32_t u_lid = find_local(target);
    if (u_lid != AR_NONE) {
      for (uint32_t ei = adj_off[u_lid]; ei < adj_off[u_lid + 1U]; ++ei) {
        const uint32_t v_lid = adj_dst[ei];
        --in_degree[v_lid];
        if (in_degree[v_lid] == 0U) {
          queue.push_back(id_to_var[v_lid]);
        }
      }
    }
  }
};

struct Domain {
  bool is_topo_val{false};
  TopoVar topo_val;
  std::vector<VarId> vec_val;
  std::size_t total_vars{0};
  std::size_t done_vars{0};

  [[nodiscard]] static Domain topo(TopoVar t) {
    const std::size_t n = t.id_to_var.size();
    return Domain{true, std::move(t), {}, n, 0U};
  }

  [[nodiscard]] static Domain vec(std::vector<VarId> v) {
    const std::size_t n = v.size();
    return Domain{false, TopoVar{}, std::move(v), n, 0U};
  }

  [[nodiscard]] bool is_topo() const noexcept { return is_topo_val; }
  [[nodiscard]] std::size_t total_count() const noexcept { return total_vars; }
  [[nodiscard]] std::size_t done_count() const noexcept { return done_vars; }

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
      ++done_vars;
    } else if (!vec_val.empty()) {
      vec_val.pop_back();
      ++done_vars;
    }
  }
};

struct NormReq {
  VarId root{0};
  std::span<const VarId> new_vars;
  const Polynomial& poly;
};

struct FlipRuleIndex {
  std::vector<uint32_t> var_off;
  std::vector<uint32_t> var_rules;
  std::vector<uint32_t> rule_off;
  std::vector<VarId> rule_vars;
  uint32_t num_rules{0};

  [[nodiscard]] [[gnu::always_inline]] inline bool empty() const noexcept { return num_rules == 0U; }
};

[[nodiscard]] inline FlipRuleIndex build_flip_rule_index(
    VarSpace vs,
    std::span<const Substitution> subs) {
  FlipRuleIndex idx;
  std::vector<uint32_t> flat_edges;  // pairs: (v_idx, rid)
  for (std::size_t u = 0U; u < subs.size(); ++u) {
    if (!subs[u].present()) {
      continue;
    }
    const std::vector<VarId> dvs = subs[u].poly.distinct_vars();
    if (dvs.size() <= 6U) {
      continue;
    }
    const uint32_t rid = idx.num_rules++;
    idx.rule_off.push_back(static_cast<uint32_t>(idx.rule_vars.size()));
    for (VarId dv : dvs) {
      idx.rule_vars.push_back(dv);
      if (vs.valid(dv)) {
        flat_edges.push_back(static_cast<uint32_t>(vs.index(dv)));
        flat_edges.push_back(rid);
      }
    }
  }
  if (idx.num_rules == 0U) {
    return idx;
  }
  idx.rule_off.push_back(static_cast<uint32_t>(idx.rule_vars.size()));
  idx.var_off.assign(vs.size() + 1U, 0U);
  for (std::size_t i = 0U; i < flat_edges.size(); i += 2U) {
    ++idx.var_off[static_cast<std::size_t>(flat_edges[i]) + 1U];
  }
  for (std::size_t i = 0U; i < vs.size(); ++i) {
    idx.var_off[i + 1U] += idx.var_off[i];
  }
  idx.var_rules.resize(flat_edges.size() / 2U);
  std::vector<uint32_t> cur = idx.var_off;
  for (std::size_t i = 0U; i < flat_edges.size(); i += 2U) {
    idx.var_rules[cur[flat_edges[i]]++] = flat_edges[i + 1U];
  }
  return idx;
}

struct FlipManager {
  VarSpace vs{};
  std::vector<uint8_t> flipped;
  const FlipRuleIndex* rule_idx{nullptr};

  explicit FlipManager(VarSpace space, const FlipRuleIndex* ridx = nullptr)
      : vs(space), flipped(space.size(), 0U), rule_idx(ridx) {}

  [[nodiscard]] [[gnu::always_inline]] inline bool is_flip(VarId v) const noexcept {
    return vs.valid(v) && flipped[vs.index(v)] != 0U;
  }

  [[nodiscard]] inline bool can_flip(VarId v) const noexcept {
    if (v <= 0 || is_flip(v)) {
      return false;
    }
    if (rule_idx != nullptr && !rule_idx->empty() && vs.valid(v)) {
      const std::size_t v_idx = vs.index(v);
      const uint32_t rb = rule_idx->var_off[v_idx];
      const uint32_t re = rule_idx->var_off[v_idx + 1U];
      for (uint32_t ri = rb; ri < re; ++ri) {
        const uint32_t rid = rule_idx->var_rules[ri];
        const uint32_t vb = rule_idx->rule_off[rid];
        const uint32_t ve = rule_idx->rule_off[rid + 1U];
        uint32_t cnt = 0U;
        for (uint32_t vi = vb; vi < ve; ++vi) {
          if (is_flip(rule_idx->rule_vars[vi])) {
            ++cnt;
            if (cnt >= 6U) {
              return false;
            }
          }
        }
      }
    }
    return true;
  }

  [[gnu::always_inline]] inline void mark_flip(VarId v) noexcept {
    if (vs.valid(v)) {
      flipped[vs.index(v)] = 1U;
    }
  }

  [[nodiscard]] Polynomial normalize(const NormReq& req) const {
    Polynomial p = req.poly;
    for (VarId v : req.new_vars) {
      if (is_flip(v)) {
        p.neg_var(v);
      }
    }
    if (is_flip(req.root)) {
      p.neg_self();
    }
    return p;
  }

  [[nodiscard]] std::vector<VarId> greedy_flip(
      IndexedPoly& poly,
      std::span<const VarId> vars) {
    std::vector<VarId> accepted;
    for (VarId v : vars) {
      if (can_flip(v)) {
        if (poly.probe_neg_var_size(v) < poly.size()) {
          poly.neg_var(v);
          mark_flip(v);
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
  std::size_t prod_limit{0};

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

[[nodiscard]] FlatAdj build_cone_adj(
    const Cone& cone,
    const Circuit& circuit,
    std::span<const VarId> vars) {
  std::vector<NetId> sorted_inputs(cone.inputs.begin(), cone.inputs.end());
  std::sort(sorted_inputs.begin(), sorted_inputs.end());
  FlatAdj adj;
  std::array<VarId, 3> ins{};
  for (NodeId nid : cone.nodes) {
    const Node& node = circuit.nodes_at(nid);
    if (node.outputs()[0] == cone.root) {
      continue;
    }
    const VarId out_v = vars[node.outputs()[0]];
    std::size_t n_in = 0U;
    for (NetLit l : node.inputs()) {
      if (!std::binary_search(sorted_inputs.begin(), sorted_inputs.end(), l.net())) {
        ins[n_in++] = vars[l.net()];
      }
    }
    adj.add(out_v, std::span<const VarId>{ins}.first(n_in));
  }
  return adj;
}

struct EngineCtx {
  std::span<const Substitution> subs;
  VarSpace vs{};
  const Circuit& circuit;
  std::span<const VarId> vars;
  const std::vector<uint8_t>* tier_map{nullptr};
};

struct ConeReq {
  const Cone& cone;
  bool is_conv{false};
  std::size_t size_limit{0};
  FlipManager* external_flip{nullptr};
  ExecGuard& guard;
};

struct ProbeResult {
  std::size_t new_size{0};
  bool has_trial{false};
  std::vector<ArtOp> ops;
  std::vector<VarId> flips;
};

struct ProbeReq {
  const IndexedPoly& poly;
  IndexedPoly& trial;
  const FlipManager* flip{nullptr};
  VarId var{0};
  std::size_t probe_limit{0};
  std::size_t cur_size{0};
  uint32_t max_ratio_milli{10};
  ExecGuard& guard;
};

[[nodiscard]] ARISCA_NOINLINE Expected<ProbeResult, AbortReason> probe_poly_rule(
    const Polynomial& gate_poly,
    ProbeReq& req) {
  const std::size_t hard_lim = std::min(req.probe_limit, req.guard.max_terms);
  if (req.flip != nullptr) {
    const std::vector<VarId> new_vars = gate_poly.distinct_vars();
    const NormReq nreq{req.var, new_vars, gate_poly};
    const Polynomial rhs = req.flip->normalize(nreq);
    const ProbeQuery pq{req.var, &rhs, hard_lim};
    const auto sz_res = req.poly.probe_size(pq);
    if (!sz_res.has_value()) {
      return make_unexpected(AbortReason::TermLimit);
    }
    const std::size_t sz = sz_res.value();
    if (ratio_below_milli(sz, req.cur_size, req.max_ratio_milli)) {
      return ProbeResult{sz, false, {}, {}};
    }
    bool any_can_flip = false;
    for (VarId nv : new_vars) {
      if (req.flip->can_flip(nv)) {
        any_can_flip = true;
        break;
      }
    }
    if (!any_can_flip) {
      return ProbeResult{sz, false, {}, {}};
    }
    req.trial.copy_from(req.poly);
    const SubstQuery sq{
        req.var,
        &rhs,
        hard_lim,
        req.guard.prod_limit > 0U ? std::optional<std::size_t>(req.guard.prod_limit) : std::nullopt,
    };
    if (!req.trial.substitute_checked(sq).has_value()) {
      return make_unexpected(AbortReason::TermLimit);
    }
    std::vector<ArtOp> ops;
    ops.reserve(2U);
    ops.push_back(ArtOp::subst(req.var));
    FlipManager fm_copy = *req.flip;
    std::vector<VarId> new_flips = fm_copy.greedy_flip(req.trial, new_vars);
    for (VarId fv : new_flips) {
      ops.push_back(ArtOp::flip(fv));
    }
    return ProbeResult{
        req.trial.size(),
        true,
        std::move(ops),
        std::move(new_flips),
    };
  }

  const ProbeQuery pq{req.var, &gate_poly, hard_lim};
  const auto sz_res = req.poly.probe_size(pq);
  if (!sz_res.has_value()) {
    return make_unexpected(AbortReason::TermLimit);
  }
  return ProbeResult{sz_res.value(), false, {}, {}};
}

struct ApplyRuleReq {
  EngineState& state;
  VarId var{0};
  const Polynomial& gate_poly;
  std::optional<std::size_t> probe_limit;
  ExecGuard& guard;
};

ARISCA_NOINLINE Expected<void, AbortReason> apply_rule(ApplyRuleReq& req) {
  const std::vector<VarId> new_vars = req.gate_poly.distinct_vars();
  std::optional<Polynomial> normalized;
  const Polynomial* rhs = &req.gate_poly;
  if (req.state.flip.has_value()) {
    const NormReq nreq{req.var, new_vars, req.gate_poly};
    normalized = req.state.flip->normalize(nreq);
    rhs = &(*normalized);
  }
  const std::size_t hard_lim = req.probe_limit.has_value()
                                   ? std::min(*req.probe_limit, req.guard.max_terms)
                                   : req.guard.max_terms;
  const SubstQuery sq{
      req.var,
      rhs,
      hard_lim,
      req.guard.prod_limit > 0U ? std::optional<std::size_t>(req.guard.prod_limit) : std::nullopt,
  };
  if (!req.state.poly.substitute_checked(sq).has_value()) {
    return make_unexpected(AbortReason::TermLimit);
  }
  if (req.state.poly.size() > req.guard.peak_terms) {
    req.guard.peak_terms = req.state.poly.size();
  }
  req.state.art.push_back(ArtOp::subst(req.var));
  if (req.state.flip.has_value()) {
    for (VarId fv : req.state.flip->greedy_flip(req.state.poly, new_vars)) {
      req.state.art.push_back(ArtOp::flip(fv));
    }
  }
  return {};
}

struct ReduceReq {
  EngineState& state;
  VarId var{0};
  std::optional<std::size_t> probe_limit;
  ExecGuard& guard;
};

ARISCA_NOINLINE Expected<void, AbortReason> reduce_poly_rule(
    const EngineCtx& ctx,
    const Polynomial& gate_poly,
    ReduceReq& req) {
  ApplyRuleReq areq{req.state, req.var, gate_poly, req.probe_limit, req.guard};
  if (auto res = apply_rule(areq); !res.has_value()) {
    return res;
  }
  if (!req.state.flip.has_value()) {
    for (VarId u : gate_poly.distinct_vars()) {
      if (!ctx.vs.valid(u)) {
        continue;
      }
      const Substitution& usub = ctx.subs[ctx.vs.index(u)];
      if (usub.present() && !usub.is_cone() && usub.poly.size() <= 4U &&
          req.state.poly.contains_var(u)) {
        bool all_pi = true;
        for (VarId dv : usub.poly.distinct_vars()) {
          if (dv <= 0 || (ctx.vs.valid(dv) && ctx.subs[ctx.vs.index(dv)].present())) {
            all_pi = false;
            break;
          }
        }
        if (all_pi) {
          ApplyRuleReq ureq{req.state, u, usub.poly, req.probe_limit, req.guard};
          if (auto res = apply_rule(ureq); !res.has_value()) {
            return res;
          }
        }
      }
    }
  }
  return {};
}

struct EngineRunReq {
  EngineState state;
  ReductionMode mode{ReductionMode::Heuristic};
  uint32_t max_ratio_milli{10};
  ExecGuard& guard;
  bool check_stall{false};
};

struct ActiveCandReq {
  const EngineCtx& ctx;
  EngineRunReq& req;
  std::span<const uint32_t> penalty;
  uint8_t& phase;
  std::vector<VarId>& active_cands;
};

ARISCA_NOINLINE bool prepare_active_cands(ActiveCandReq& areq) {
  const EngineCtx& ctx = areq.ctx;
  EngineRunReq& req = areq.req;
  std::span<const uint32_t> penalty = areq.penalty;
  uint8_t& phase = areq.phase;
  std::vector<VarId>& active_cands = areq.active_cands;
  EngineState& state = req.state;
  auto raw_cands = state.domain.candidates();
  if (raw_cands.empty() || state.poly.is_zero()) {
    return false;
  }

  if (state.domain.is_topo()) {
    std::vector<VarId> to_drop;
    while (!raw_cands.empty()) {
      to_drop.clear();
      for (VarId v : raw_cands) {
        if (!ctx.vs.valid(v) || !ctx.subs[ctx.vs.index(v)].present() ||
            !state.poly.contains_var(v)) {
          to_drop.push_back(v);
        }
      }
      if (to_drop.empty()) {
        break;
      }
      for (VarId v : to_drop) {
        state.domain.update(v);
      }
      raw_cands = state.domain.candidates();
    }
    if (raw_cands.empty()) {
      return false;
    }
  }

  active_cands.clear();
  if (ctx.tier_map != nullptr) {
    for (;;) {
      active_cands.clear();
      for (VarId v : raw_cands) {
        const uint8_t t = ctx.vs.valid(v) ? (*ctx.tier_map)[ctx.vs.index(v)] : uint8_t{2};
        if (t <= phase) {
          active_cands.push_back(v);
        }
      }
      if (!active_cands.empty() || phase >= 2U) {
        break;
      }
      ++phase;
    }
  }
  if (active_cands.empty()) {
    active_cands.assign(raw_cands.begin(), raw_cands.end());
  }

  if (req.mode == ReductionMode::Heuristic && active_cands.size() > 1U) {
    struct CandStat {
      uint32_t score{0};
      VarId v{0};
    };
    std::vector<CandStat> stats;
    stats.reserve(active_cands.size());
    for (VarId v : active_cands) {
      const uint32_t cnt = static_cast<uint32_t>(state.poly.occ_count(v));
      const std::size_t vidx = ctx.vs.index(v);
      const uint32_t ssz =
          ctx.subs[vidx].present() ? static_cast<uint32_t>(sub_size(ctx.subs[vidx])) : 0U;
      stats.push_back(CandStat{sat_mul_u32(sat_mul_u32(cnt, ssz), penalty[vidx]), v});
    }
    std::sort(stats.begin(), stats.end(), [](const CandStat& a, const CandStat& b) {
      return std::pair<uint32_t, VarId>{a.score, a.v} < std::pair<uint32_t, VarId>{b.score, b.v};
    });
    for (std::size_t i = 0U; i < stats.size(); ++i) {
      active_cands[i] = stats[i].v;
    }
  }
  return true;
}

struct BestPick {
  std::size_t new_size{0};
  VarId v{0};
};

inline void apply_trial_swap(
    EngineState& state,
    VarId v,
    IndexedPoly& trial,
    ProbeResult& pr) {
  state.domain.update(v);
  std::swap(state.poly, trial);
  state.art.insert(state.art.end(), pr.ops.begin(), pr.ops.end());
  if (state.flip.has_value()) {
    for (VarId fv : pr.flips) {
      state.flip->mark_flip(fv);
    }
  }
}

[[nodiscard]] ARISCA_NOINLINE Expected<EngineState, AbortReason> run_engine_flat(
    const EngineCtx& ctx,
    EngineRunReq& req) {
  EngineState& state = req.state;
  ExecGuard& guard = req.guard;
  std::vector<uint32_t> penalty;
  if (req.mode == ReductionMode::Heuristic) {
    penalty.assign(ctx.vs.size(), uint32_t{1});
  }
  uint8_t phase = 0U;
  std::vector<VarId> active_cands;
  IndexedPoly trial_poly = IndexedPoly::zero(state.poly.ring(), ctx.vs);

  for (;;) {
    if (const auto err = guard.check(state.poly.size()); err.has_value()) {
      return make_unexpected(*err);
    }
    ActiveCandReq acreq{ctx, req, penalty, phase, active_cands};
    if (!prepare_active_cands(acreq)) {
      break;
    }

    auto reduce_flat = [&](VarId v, std::optional<std::size_t> lim) -> Expected<void, AbortReason> {
      guard.steps += 1U;
      state.domain.update(v);
      if (!state.poly.contains_var(v) || !ctx.vs.valid(v)) {
        return {};
      }
      const Substitution& sub = ctx.subs[ctx.vs.index(v)];
      if (!sub.present()) {
        return {};
      }
      ReduceReq rreq{state, v, lim, guard};
      return reduce_poly_rule(ctx, sub.poly, rreq);
    };

    if (req.mode != ReductionMode::Heuristic || active_cands.size() == 1U) {
      if (auto res = reduce_flat(active_cands.back(), std::nullopt); !res.has_value()) {
        return make_unexpected(res.error());
      }
      continue;
    }

    const std::size_t cur_size = std::max<std::size_t>(state.poly.size(), 1U);
    const std::size_t probe_lim =
        std::min<std::size_t>(std::max<std::size_t>(sat_mul_sz(cur_size, 5U), 128U), guard.max_terms);
    std::optional<BestPick> best;
    bool accepted = false;
    std::size_t probes = 0U;

    for (VarId v : active_cands) {
      if (best.has_value() && probes >= 24U) {
        break;
      }
      ++probes;
      if (const auto err = guard.check(state.poly.size()); err.has_value()) {
        return make_unexpected(*err);
      }
      guard.steps += 1U;
      Expected<ProbeResult, AbortReason> probed = ProbeResult{state.poly.size(), false, {}, {}};
      if (state.poly.contains_var(v) && ctx.vs.valid(v) && ctx.subs[ctx.vs.index(v)].present()) {
        ProbeReq preq{
            state.poly,
            trial_poly,
            state.flip.has_value() ? &(*state.flip) : nullptr,
            v,
            probe_lim,
            cur_size,
            req.max_ratio_milli,
            guard,
        };
        probed = probe_poly_rule(ctx.subs[ctx.vs.index(v)].poly, preq);
      }
      if (!probed.has_value()) {
        const AbortReason reason = probed.error();
        if (reason == AbortReason::Timeout || reason == AbortReason::Cancelled ||
            reason == AbortReason::StepLimit) {
          return make_unexpected(reason);
        }
        penalty[ctx.vs.index(v)] = sat_mul_u32(penalty[ctx.vs.index(v)], uint32_t{2});
        continue;
      }

      const std::size_t t_len = probed.value().new_size;
      if (t_len > guard.peak_terms) {
        guard.peak_terms = t_len;
      }
      if (ratio_below_milli(t_len, cur_size, req.max_ratio_milli)) {
        if (probed.value().has_trial) {
          apply_trial_swap(state, v, trial_poly, probed.value());
        } else if (auto res = reduce_flat(v, probe_lim); !res.has_value()) {
          return make_unexpected(res.error());
        }
        accepted = true;
        break;
      }

      penalty[ctx.vs.index(v)] = sat_mul_u32(penalty[ctx.vs.index(v)], uint32_t{2});
      if (!best.has_value() || t_len < best->new_size) {
        best.emplace(BestPick{t_len, v});
      }
    }

    if (!accepted) {
      const VarId v = best.has_value() ? best->v : active_cands[0];
      if (auto res = reduce_flat(v, std::nullopt); !res.has_value()) {
        return make_unexpected(res.error());
      }
    }
  }

  return std::move(state);
}

struct SubRunReq {
  IndexedPoly poly;
  Domain dom;
  ReductionMode mode{ReductionMode::Bfs};
  uint32_t max_ratio_milli{10};
  std::size_t sub_max_terms{0};
};

ARISCA_NOINLINE Expected<std::pair<IndexedPoly, std::vector<ArtOp>>, AbortReason>
process_cone_with_state(
    const EngineCtx& ctx,
    ConeReq& req,
    IndexedPoly poly) {
  const EngineCtx sub_ctx{ctx.subs, ctx.vs, ctx.circuit, ctx.vars, nullptr};
  const auto run_sub_engine = [&](SubRunReq& sr) -> Expected<EngineState, AbortReason> {
    ExecGuard sub_guard{
        sr.sub_max_terms,
        req.guard.max_steps,
        req.guard.steps,
        req.guard.peak_terms,
        req.guard.prod_limit,
    };
    EngineRunReq er{
        EngineState{
            std::move(sr.poly),
            std::move(sr.dom),
            req.external_flip != nullptr ? std::optional<FlipManager>(*req.external_flip)
                                         : std::nullopt,
            {},
        },
        sr.mode,
        sr.max_ratio_milli,
        sub_guard,
        false,
    };
    auto out = run_engine_flat(sub_ctx, er);
    req.guard.steps = sub_guard.steps;
    req.guard.peak_terms = std::max(req.guard.peak_terms, sub_guard.peak_terms);
    return out;
  };

  Expected<EngineState, AbortReason> res = make_unexpected(AbortReason::TermLimit);
  if (req.is_conv) {
    const std::size_t len = req.cone.nets.empty() ? 0U : (req.cone.nets.size() - 1U);
    std::vector<VarId> order;
    order.reserve(len);
    for (std::size_t i = 0; i < len; ++i) {
      order.push_back(ctx.vars[req.cone.nets[i]]);
    }
    SubRunReq sr{
        std::move(poly),
        Domain::vec(std::move(order)),
        ReductionMode::Bfs,
        10U,
        std::min(sat_mul_sz(req.size_limit, 10U), req.guard.max_terms),
    };
    res = run_sub_engine(sr);
  } else {
    TopoVar topo = TopoVar::build(ctx.vs, build_cone_adj(req.cone, ctx.circuit, ctx.vars));
    const std::size_t tight_lim = std::min(req.size_limit, req.guard.max_terms);
    {
      SubRunReq sr{poly, Domain::vec(topo.bfs_tiered(nullptr)), ReductionMode::Bfs, 10U, tight_lim};
      res = run_sub_engine(sr);
    }
    if (!res.has_value() && res.error() == AbortReason::TermLimit) {
      SubRunReq sr{poly, Domain::vec(topo.dfs_tiered(nullptr)), ReductionMode::Dfs, 10U, tight_lim};
      res = run_sub_engine(sr);
    }
    if (!res.has_value() && res.error() == AbortReason::TermLimit) {
      SubRunReq sr{
          std::move(poly),
          Domain::topo(std::move(topo)),
          ReductionMode::Heuristic,
          50U,
          std::min(sat_mul_sz(req.size_limit, 10U), req.guard.max_terms),
      };
      res = run_sub_engine(sr);
    }
  }

  if (!res.has_value()) {
    return make_unexpected(res.error());
  }
  EngineState& done = res.value();
  if (req.external_flip != nullptr && done.flip.has_value()) {
    for (const ArtOp& op : done.art) {
      if (op.kind == ArtOp::Kind::Flip) {
        req.external_flip->mark_flip(op.var);
      }
    }
  }
  return std::pair<IndexedPoly, std::vector<ArtOp>>{
      std::move(done.poly),
      std::move(done.art),
  };
}

[[nodiscard]] ARISCA_NOINLINE Expected<ProbeResult, AbortReason> probe_var_top(
    const EngineCtx& ctx,
    ProbeReq& req) {
  req.guard.steps += 1U;
  if (!req.poly.contains_var(req.var) || !ctx.vs.valid(req.var)) {
    return ProbeResult{req.poly.size(), false, {}, {}};
  }
  const Substitution& sub = ctx.subs[ctx.vs.index(req.var)];
  if (!sub.present()) {
    return ProbeResult{req.poly.size(), false, {}, {}};
  }
  if (!sub.is_cone()) {
    return probe_poly_rule(sub.poly, req);
  }

  const std::size_t hard_lim = std::min(req.probe_limit, req.guard.max_terms);
  req.trial.copy_from(req.poly);
  const std::vector<VarId> new_vars = sub.poly.distinct_vars();
  std::optional<Polynomial> normalized;
  const Polynomial* rhs = &sub.poly;
  if (req.flip != nullptr) {
    const NormReq nreq{req.var, new_vars, sub.poly};
    normalized = req.flip->normalize(nreq);
    rhs = &(*normalized);
  }
  const SubstQuery sq{
      req.var,
      rhs,
      hard_lim,
      req.guard.prod_limit > 0U ? std::optional<std::size_t>(req.guard.prod_limit) : std::nullopt,
  };
  if (!req.trial.substitute_checked(sq).has_value()) {
    return make_unexpected(AbortReason::TermLimit);
  }
  std::vector<ArtOp> ops;
  ops.reserve(2U);
  ops.push_back(ArtOp::subst(req.var));
  std::optional<FlipManager> fm_opt =
      req.flip != nullptr ? std::optional<FlipManager>(*req.flip) : std::nullopt;
  std::vector<VarId> all_flips;
  if (fm_opt.has_value()) {
    for (VarId fv : fm_opt->greedy_flip(req.trial, new_vars)) {
      ops.push_back(ArtOp::flip(fv));
      all_flips.push_back(fv);
    }
  }
  ConeReq creq{
      sub.cone,
      sub.is_conv,
      req.probe_limit,
      fm_opt.has_value() ? &(*fm_opt) : nullptr,
      req.guard,
  };
  auto cone_res = process_cone_with_state(ctx, creq, std::move(req.trial));
  if (!cone_res.has_value()) {
    return make_unexpected(cone_res.error());
  }
  req.trial = std::move(cone_res.value().first);
  const auto& cone_ops = cone_res.value().second;
  ops.insert(ops.end(), cone_ops.begin(), cone_ops.end());
  for (const ArtOp& op : ops) {
    if (op.kind == ArtOp::Kind::Flip &&
        std::find(all_flips.begin(), all_flips.end(), op.var) == all_flips.end()) {
      all_flips.push_back(op.var);
    }
  }
  return ProbeResult{
      req.trial.size(),
      true,
      std::move(ops),
      std::move(all_flips),
  };
}

ARISCA_NOINLINE Expected<void, AbortReason> reduce_var_top(
    const EngineCtx& ctx,
    ReduceReq& req) {
  req.guard.steps += 1U;
  req.state.domain.update(req.var);

  if (!req.state.poly.contains_var(req.var) || !ctx.vs.valid(req.var)) {
    return {};
  }
  const Substitution& sub = ctx.subs[ctx.vs.index(req.var)];
  if (!sub.present()) {
    return {};
  }
  if (!sub.is_cone()) {
    return reduce_poly_rule(ctx, sub.poly, req);
  }

  ApplyRuleReq areq{req.state, req.var, sub.poly, req.probe_limit, req.guard};
  if (auto res = apply_rule(areq); !res.has_value()) {
    return res;
  }
  IndexedPoly taken =
      std::exchange(req.state.poly, IndexedPoly::zero(CoeffRing{}, VarSpace{}));
  ConeReq creq{
      sub.cone,
      sub.is_conv,
      req.probe_limit.value_or(req.guard.max_terms),
      req.state.flip.has_value() ? &(*req.state.flip) : nullptr,
      req.guard,
  };
  auto cone_res = process_cone_with_state(ctx, creq, std::move(taken));
  if (!cone_res.has_value()) {
    return make_unexpected(cone_res.error());
  }
  req.state.poly = std::move(cone_res.value().first);
  const auto& cone_ops = cone_res.value().second;
  req.state.art.insert(req.state.art.end(), cone_ops.begin(), cone_ops.end());
  return {};
}

[[nodiscard]] ARISCA_NOINLINE Expected<void, AbortReason> run_heuristic_step_top(
    const EngineCtx& ctx,
    EngineRunReq& req,
    std::vector<uint32_t>& penalty,
    std::span<const VarId> active_cands,
    IndexedPoly& trial_poly) {
  EngineState& state = req.state;
  ExecGuard& guard = req.guard;
  const std::size_t cur_size = std::max<std::size_t>(state.poly.size(), 1U);
  const std::size_t probe_lim =
      std::min<std::size_t>(std::max<std::size_t>(sat_mul_sz(cur_size, 5U), 128U), guard.max_terms);
  std::optional<BestPick> best;
  bool accepted = false;
  std::size_t probes = 0U;

  for (VarId v : active_cands) {
    if (best.has_value() && probes >= 24U) {
      break;
    }
    ++probes;
    if (const auto err = guard.check(state.poly.size()); err.has_value()) {
      return make_unexpected(*err);
    }
    ProbeReq preq{
        state.poly,
        trial_poly,
        state.flip.has_value() ? &(*state.flip) : nullptr,
        v,
        probe_lim,
        cur_size,
        req.max_ratio_milli,
        guard,
    };
    auto probed = probe_var_top(ctx, preq);
    if (!probed.has_value()) {
      const AbortReason reason = probed.error();
      if (reason == AbortReason::Timeout || reason == AbortReason::Cancelled ||
          reason == AbortReason::StepLimit) {
        return make_unexpected(reason);
      }
      penalty[ctx.vs.index(v)] = sat_mul_u32(penalty[ctx.vs.index(v)], uint32_t{2});
      continue;
    }

    const std::size_t t_len = probed.value().new_size;
    if (t_len > guard.peak_terms) {
      guard.peak_terms = t_len;
    }
    if (ratio_below_milli(t_len, cur_size, req.max_ratio_milli)) {
      if (probed.value().has_trial) {
        apply_trial_swap(state, v, trial_poly, probed.value());
      } else {
        ReduceReq rreq{state, v, probe_lim, guard};
        if (auto res = reduce_var_top(ctx, rreq); !res.has_value()) {
          return make_unexpected(res.error());
        }
      }
      accepted = true;
      break;
    }

    penalty[ctx.vs.index(v)] = sat_mul_u32(penalty[ctx.vs.index(v)], uint32_t{2});
    if (!best.has_value() || t_len < best->new_size) {
      best.emplace(BestPick{t_len, v});
    }
  }

  if (!accepted) {
    const VarId v = best.has_value() ? best->v : active_cands[0];
    ReduceReq rreq{state, v, std::nullopt, guard};
    if (auto res = reduce_var_top(ctx, rreq); !res.has_value()) {
      return make_unexpected(res.error());
    }
  }
  return {};
}

[[nodiscard]] ARISCA_NOINLINE Expected<EngineState, AbortReason> run_engine_top(
    const EngineCtx& ctx,
    EngineRunReq& req) {
  EngineState& state = req.state;
  ExecGuard& guard = req.guard;
  std::vector<uint32_t> penalty;
  if (req.mode == ReductionMode::Heuristic) {
    penalty.assign(ctx.vs.size(), uint32_t{1});
  }
  uint8_t phase = 0U;
  std::vector<VarId> active_cands;
  bool stall_armed = false;
  std::size_t last_stall_step = guard.steps;
  std::size_t last_stall_vars = 0U;
  IndexedPoly trial_poly = IndexedPoly::zero(state.poly.ring(), ctx.vs);

  for (;;) {
    if (const auto err = guard.check(state.poly.size()); err.has_value()) {
      return make_unexpected(*err);
    }
    ActiveCandReq acreq{ctx, req, penalty, phase, active_cands};
    if (!prepare_active_cands(acreq)) {
      break;
    }
    if (!stall_armed) {
      stall_armed = true;
      last_stall_step = guard.steps;
      last_stall_vars = state.domain.done_count();
    } else if (req.check_stall && guard.steps - last_stall_step >= 50'000U) {
      const std::size_t cur_done = state.domain.done_count();
      const std::size_t total = std::max<std::size_t>(state.domain.total_count(), 1U);
      if ((cur_done - last_stall_vars) * 100U < total) {
        return make_unexpected(AbortReason::StepLimit);
      }
      last_stall_step = guard.steps;
      last_stall_vars = cur_done;
    }

    if (req.mode != ReductionMode::Heuristic || active_cands.size() == 1U) {
      ReduceReq rreq{state, active_cands.back(), std::nullopt, guard};
      if (auto res = reduce_var_top(ctx, rreq); !res.has_value()) {
        return make_unexpected(res.error());
      }
      continue;
    }

    if (auto res = run_heuristic_step_top(ctx, req, penalty, active_cands, trial_poly);
        !res.has_value()) {
      return make_unexpected(res.error());
    }
  }

  return std::move(state);
}

struct ConeMask {
  std::vector<uint8_t> in_cone;
  std::size_t gate_count{0};
};

[[nodiscard]] inline ConeMask collect_cone_nets(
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

struct MiterTierReq {
  const Circuit& circuit;
  std::span<const VarId> vars;
  VarSpace vs;
};

[[nodiscard]] ARISCA_NOINLINE std::vector<uint8_t> build_miter_tiers(
    const MiterTierReq& req) {
  const Circuit& circuit = req.circuit;
  const std::span<const VarId> vars = req.vars;
  const VarSpace vs = req.vs;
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

  std::vector<uint8_t> tiers(vs.size(), uint8_t{2});
  for (NetId n = 1U; n < first.size(); ++n) {
    if (first[n] != 0U) {
      const uint8_t tier = (second[n] != 0U && !is_pi_only(n)) ? 2U : 0U;
      tiers[vs.index(vars[n])] = tier;
    }
  }
  for (NetId n = 1U; n < second.size(); ++n) {
    if (second[n] != 0U && first[n] == 0U) {
      tiers[vs.index(vars[n])] = uint8_t{1};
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

struct PreparedCones {
  std::vector<Substitution> subs;
  TopoVar topo;
  std::vector<ArtCone> art_cones;
  FlipRuleIndex flip_idx;
  std::size_t prep_steps{0};
  std::size_t prep_peak_terms{0};
};

struct SharedSolveData {
  const RawAig& aig;
  const Circuit& circuit;
  LoadCsr load_csr;
  SpecKind spec{SpecKind::Miter};
  CoeffRing ring{};
  std::vector<VarId> vars;
  VarSpace vs{};
  Polynomial start_poly;
  std::vector<Substitution> base_subs;
  std::optional<std::vector<uint8_t>> tier_map;
  std::vector<uint32_t> var_key;
  std::optional<PreparedCones> medium_eager_cache;
  bool medium_prep_failed{false};
  StrategyErr medium_prep_err{};
};

struct PrepReq {
  ConeExpansion ce{ConeExpansion::Medium};
  bool delay{false};
  std::size_t max_terms{0};
  std::size_t max_steps{0};
  std::size_t cone_term_cap{0};
  std::size_t cone_prod_limit{0};
};

[[gnu::always_inline]] inline void register_primitive_cone_nodes(
    const SharedSolveData& shared,
    const Cone& c,
    FlatAdj& final_adj,
    std::vector<uint8_t>& in_final_adj) {
  for (NodeId nid : c.nodes) {
    const Node& nd = shared.circuit.nodes_at(nid);
    const VarId out_v = shared.vars[nd.outputs()[0]];
    const std::size_t out_idx = shared.vs.index(out_v);
    if (in_final_adj[out_idx] == 0U) {
      std::array<VarId, 3> nins{};
      std::size_t n_in = 0U;
      for (NetLit l : nd.inputs()) {
        nins[n_in++] = shared.vars[l.net()];
      }
      final_adj.add(out_v, std::span<const VarId>{nins}.first(n_in));
      in_final_adj[out_idx] = 1U;
    }
  }
}

struct AbsorbedCone {
  Cone cone;
  bool is_conv{false};
  std::size_t pair_cnt{0};
};

struct AbsorbCtx {
  const SharedSolveData& shared;
  const BaseCones& base;
  bool delay{false};
  uint8_t thresh{0};
  std::span<const Substitution> subs;
  std::span<const uint8_t> cone_aborted;
  std::span<const uint8_t> cone_expanded;
  std::vector<uint32_t>& visited_gen;
  std::vector<uint32_t>& final_in_gen;
  std::vector<uint32_t>& depth_gen;
  std::vector<std::size_t>& depth_val;
  std::vector<uint32_t>& emit_gen;
  uint32_t cur_gen{0};
  uint32_t cur_d_gen{0};
  uint32_t cur_emit_gen{0};
  std::vector<uint32_t>& queue;
  std::vector<NetId>& final_inputs;
  std::vector<VarId>& input_vars;
};

[[nodiscard]] ARISCA_NOINLINE AbsorbedCone absorb_ffcc_cone(
    AbsorbCtx& ac,
    std::size_t ci) {
  const SharedSolveData& shared = ac.shared;
  const BaseCones& base = ac.base;
  const Cone& base_cone = base.cones[ci];
  if (base_cone.nodes.size() < 3U) {
    ac.input_vars.clear();
    for (NetId n : base_cone.inputs) {
      ac.input_vars.push_back(shared.vars[n]);
    }
    std::sort(ac.input_vars.begin(), ac.input_vars.end());
    std::size_t pair_cnt = 0U;
    for (std::size_t i = 1U; i < ac.input_vars.size(); ++i) {
      if (is_ha_pair(ac.input_vars[i - 1U], ac.input_vars[i])) {
        ++pair_cnt;
      }
    }
    return AbsorbedCone{base_cone, false, pair_cnt};
  }

  ++ac.cur_gen;
  ac.final_inputs.clear();
  ac.queue.clear();
  ac.queue.push_back(static_cast<uint32_t>(ci));
  while (!ac.queue.empty()) {
    const Cone& curr = base.cones[ac.queue.back()];
    ac.queue.pop_back();
    for (NetId inp : curr.inputs) {
      if (ac.visited_gen[inp] == ac.cur_gen) {
        continue;
      }
      ac.visited_gen[inp] = ac.cur_gen;
      const uint32_t up_idx = base.root_to_cone_idx[inp];
      bool can_absorb = (up_idx != AR_NONE && base.cones[up_idx].nodes.size() < 5U &&
                         ac.cone_aborted[up_idx] == 0U);
      if (can_absorb) {
        if (ac.delay) {
          if (ac.cone_expanded[up_idx] != 0U) {
            can_absorb = false;
          }
        } else {
          const Substitution& up_sub = ac.subs[shared.vs.index(shared.vars[inp])];
          if (!up_sub.present() || up_sub.is_cone() || up_sub.poly.size() > 16U) {
            can_absorb = false;
          }
        }
      }
      if (can_absorb) {
        ac.queue.push_back(up_idx);
      } else if (ac.final_in_gen[inp] != ac.cur_gen) {
        ac.final_in_gen[inp] = ac.cur_gen;
        ac.final_inputs.push_back(inp);
      }
    }
  }

  ac.input_vars.clear();
  ac.input_vars.reserve(ac.final_inputs.size());
  for (NetId n : ac.final_inputs) {
    ac.input_vars.push_back(shared.vars[n]);
  }
  std::sort(ac.input_vars.begin(), ac.input_vars.end());
  std::size_t pair_cnt = 0U;
  for (std::size_t i = 1U; i < ac.input_vars.size(); ++i) {
    if (is_ha_pair(ac.input_vars[i - 1U], ac.input_vars[i])) {
      ++pair_cnt;
    }
  }
  const bool is_conv =
      pair_cnt * 20U > ac.final_inputs.size() * static_cast<std::size_t>(ac.thresh);
  if (!is_conv) {
    return AbsorbedCone{base_cone, false, pair_cnt};
  }

  std::sort(ac.final_inputs.begin(), ac.final_inputs.end());
  ++ac.cur_d_gen;
  FfccDepthCtx dctx{
      shared.circuit, ac.final_in_gen, ac.cur_gen, ac.depth_gen, ac.depth_val, ac.cur_d_gen};
  (void)ffcc_get_depth(base_cone.root, dctx);
  std::vector<NetId> final_nets;
  std::vector<NodeId> final_nodes;
  ++ac.cur_emit_gen;
  ffcc_collect_ordered(
      base_cone.root, dctx, ac.emit_gen, ac.cur_emit_gen, final_nets, final_nodes);
  return AbsorbedCone{
      Cone{base_cone.root, ac.final_inputs, std::move(final_nets), std::move(final_nodes)},
      true,
      pair_cnt,
  };
}

[[nodiscard]] ARISCA_NOINLINE Expected<PreparedCones, StrategyErr> prepare_cones(
    const SharedSolveData& shared,
    const PrepReq& req) {
  std::vector<Substitution> subs = shared.base_subs;
  FlatAdj final_adj;
  std::vector<ArtCone> art_cones;
  ExecGuard guard{req.max_terms, req.max_steps, 0U, shared.start_poly.size(), 0U};
  const EngineCtx ctx{subs, shared.vs, shared.circuit, shared.vars, nullptr};

  const BaseCones base = find_base_ffcc_cones(shared.circuit, shared.load_csr);
  const std::size_t nn = shared.circuit.nets().size();
  const uint8_t thresh = cone_expansion_threshold(req.ce);

  std::vector<uint32_t> visited_gen(nn, 0U);
  std::vector<uint32_t> final_in_gen(nn, 0U);
  std::vector<uint32_t> depth_gen(nn, 0U);
  std::vector<std::size_t> depth_val(nn, 0U);
  std::vector<uint32_t> emit_gen(nn, 0U);
  std::vector<uint32_t> queue;
  std::vector<NetId> final_inputs;
  std::vector<VarId> input_vars;
  std::vector<uint8_t> cone_aborted(base.cones.size(), 0U);
  std::vector<uint8_t> cone_expanded(base.cones.size(), 0U);
  std::vector<uint8_t> in_final_adj(shared.vs.size(), 0U);

  AbsorbCtx actx{
      shared,
      base,
      req.delay,
      thresh,
      subs,
      cone_aborted,
      cone_expanded,
      visited_gen,
      final_in_gen,
      depth_gen,
      depth_val,
      emit_gen,
      0U,
      0U,
      0U,
      queue,
      final_inputs,
      input_vars,
  };

  IndexedPoly cone_poly = IndexedPoly::zero(shared.ring, shared.vs);
  std::vector<VarId> cin;

  for (std::size_t ci = 0U; ci < base.cones.size(); ++ci) {
    AbsorbedCone ac = absorb_ffcc_cone(actx, ci);
    Cone work_cone = std::move(ac.cone);
    const bool is_conv = ac.is_conv;
    const std::size_t pair_cnt = ac.pair_cnt;
    if (is_conv && work_cone.nodes.size() >= 5U) {
      cone_expanded[ci] = 1U;
    }

    const VarId root_var = shared.vars[work_cone.root];
    cin.clear();
    cin.reserve(work_cone.inputs.size());
    for (NetId n : work_cone.inputs) {
      cin.push_back(shared.vars[n]);
    }

    Substitution& cur = subs[shared.vs.index(root_var)];
    if (req.delay) {
      final_adj.add(root_var, cin);
      in_final_adj[shared.vs.index(root_var)] = 1U;
      if (cur.present() && !cur.is_cone()) {
        cur = Substitution::from_cone(std::move(work_cone), is_conv, std::move(cur.poly));
      }
    } else if (cur.present() && !cur.is_cone()) {
      Polynomial base_p = std::move(cur.poly);
      cur.kind = SubKind::None;
      cone_poly.reset_from_polynomial(base_p);

      const std::size_t cap_base =
          (req.cone_term_cap > 0U) ? req.cone_term_cap : req.max_terms;
      const std::size_t cone_term_cap =
          (shared.spec == SpecKind::Miter && pair_cnt == 0U) ? 128U : cap_base;
      const std::size_t cone_lim = std::min(req.max_terms, cone_term_cap);
      ExecGuard cone_guard{
          cone_term_cap,
          req.max_steps,
          guard.steps,
          0U,
          req.cone_prod_limit,
      };
      ConeReq creq{
          work_cone,
          is_conv,
          cone_lim,
          nullptr,
          cone_guard,
      };
      auto cone_res = process_cone_with_state(ctx, creq, std::move(cone_poly));
      guard.steps = cone_guard.steps;

      if (!cone_res.has_value() &&
          (cone_res.error() == AbortReason::StepLimit ||
           cone_res.error() == AbortReason::Timeout)) {
        return make_unexpected(
            StrategyErr{abort_to_solve_status(cone_res.error()), guard.peak_terms, guard.steps});
      }

      if (!cone_res.has_value() || cone_res.value().first.size() > cone_term_cap) {
        cone_aborted[ci] = 1U;
        cur = Substitution::from_poly(std::move(base_p));
        cone_poly = cone_res.has_value() ? std::move(cone_res.value().first)
                                         : IndexedPoly::zero(shared.ring, shared.vs);
        register_primitive_cone_nodes(shared, work_cone, final_adj, in_final_adj);
        continue;
      }

      auto& [opt_poly, cone_ops] = cone_res.value();

      if (opt_poly.size() > guard.peak_terms) {
        guard.peak_terms = opt_poly.size();
      }
      final_adj.add(root_var, cin);
      in_final_adj[shared.vs.index(root_var)] = 1U;
      std::vector<VarId> subst_vars;
      for (const ArtOp& op : cone_ops) {
        if (op.kind == ArtOp::Kind::Subst) {
          subst_vars.push_back(op.var);
        }
      }
      art_cones.push_back(ArtCone{root_var, std::move(subst_vars)});
      cur = Substitution::from_poly(opt_poly.to_polynomial());
      cone_poly = std::move(opt_poly);
    } else {
      final_adj.add(root_var, cin);
      in_final_adj[shared.vs.index(root_var)] = 1U;
    }
  }

  std::array<VarId, 5> non_and_ins{};
  for (const Node& node : shared.circuit.nodes()) {
    if (node.gate() != Gate::And) {
      std::size_t n_ins = 0U;
      for (NetLit l : node.inputs()) {
        non_and_ins[n_ins++] = shared.vars[l.net()];
      }
      for (NetId out_net : node.outputs()) {
        const VarId v = shared.vars[out_net];
        final_adj.add(v, std::span<const VarId>{non_and_ins}.first(n_ins));
        non_and_ins[n_ins++] = v;
      }
    }
  }

  FlipRuleIndex flip_idx = build_flip_rule_index(shared.vs, subs);
  return PreparedCones{
      std::move(subs),
      TopoVar::build(shared.vs, final_adj),
      std::move(art_cones),
      std::move(flip_idx),
      guard.steps,
      guard.peak_terms,
  };
}

struct StratRunReq {
  StrategyConfig strat;
  std::size_t max_terms{0};
  std::size_t prep_max_terms{0};
  std::size_t prep_cone_cap{0};
  std::size_t prep_prod_limit{0};
  std::size_t max_steps{0};
  bool check_stall{false};
  bool use_tier{true};
};

[[nodiscard]] ARISCA_NOINLINE StrategyResult run_single_strategy(
    SharedSolveData& shared,
    const StratRunReq& req) {
  const StrategyConfig strat = req.strat;
  const PreparedCones* prep_ptr = nullptr;
  std::optional<PreparedCones> local_prep;
  const bool use_medium_cache =
      (!strat.delay && strat.cone_expansion == ConeExpansion::Medium);

  const PrepReq preq{
      strat.cone_expansion,
      strat.delay,
      req.prep_max_terms,
      std::max(req.max_steps, std::size_t{2'000'000U}),
      req.prep_cone_cap,
      req.prep_prod_limit,
  };
  if (use_medium_cache) {
    if (shared.medium_prep_failed) {
      return make_unexpected(shared.medium_prep_err);
    }
    if (!shared.medium_eager_cache.has_value()) {
      auto prep = prepare_cones(shared, preq);
      if (!prep.has_value()) {
        shared.medium_prep_failed = true;
        shared.medium_prep_err = prep.error();
        return make_unexpected(prep.error());
      }
      shared.medium_eager_cache = std::move(prep.value());
    }
    prep_ptr = &(*shared.medium_eager_cache);
  } else {
    auto prep = prepare_cones(shared, preq);
    if (!prep.has_value()) {
      return make_unexpected(prep.error());
    }
    local_prep = std::move(prep.value());
    prep_ptr = &(*local_prep);
  }

  const PreparedCones& prep = *prep_ptr;
  const std::vector<uint8_t>* tier_ptr =
      (req.use_tier && shared.tier_map.has_value()) ? &(*shared.tier_map) : nullptr;

  Domain domain = [&]() {
    switch (strat.mode) {
      case ReductionMode::MaxId:
        return Domain::vec(prep.topo.max_id_tiered(tier_ptr, shared.var_key));
      case ReductionMode::Bfs:
        return Domain::vec(prep.topo.bfs_tiered(tier_ptr));
      case ReductionMode::Dfs:
        return Domain::vec(prep.topo.dfs_tiered(tier_ptr));
      case ReductionMode::Heuristic:
        return Domain::topo(prep.topo);
    }
    return Domain::topo(prep.topo);
  }();

  ExecGuard guard{
      req.max_terms,
      req.max_steps,
      0U,
      std::max(prep.prep_peak_terms, shared.start_poly.size()),
      0U,
  };

  const EngineCtx ctx{
      prep.subs,
      shared.vs,
      shared.circuit,
      shared.vars,
      strat.mode == ReductionMode::Heuristic ? tier_ptr : nullptr,
  };
  EngineRunReq er{
      EngineState{
          IndexedPoly::from_polynomial(shared.start_poly, shared.vs),
          std::move(domain),
          strat.flip ? std::optional<FlipManager>(FlipManager{shared.vs, &prep.flip_idx})
                     : std::nullopt,
          {},
      },
      strat.mode,
      strat.max_ratio_milli,
      guard,
      req.check_stall,
  };
  auto engine_res = run_engine_top(ctx, er);
  if (!engine_res.has_value()) {
    return make_unexpected(StrategyErr{
        abort_to_solve_status(engine_res.error()),
        guard.peak_terms,
        prep.prep_steps + guard.steps,
    });
  }

  EngineState final_state = std::move(engine_res.value());
  if (!final_state.poly.is_zero()) {
    return make_unexpected(
        StrategyErr{SolveStatus::NonZero, guard.peak_terms, prep.prep_steps + guard.steps});
  }
  std::vector<ArtOp> art_ops = std::move(final_state.art);
  final_state = EngineState{};

  const ArtEmitCtx actx{shared.aig, shared.spec, shared.circuit, prep.art_cones, art_ops};
  auto art_res = emit_art(actx);
  if (!art_res.has_value()) {
    return make_unexpected(
        StrategyErr{SolveStatus::Limit, guard.peak_terms, prep.prep_steps + guard.steps});
  }
  return StrategyOk{std::move(*art_res), guard.peak_terms, prep.prep_steps + guard.steps};
}

struct StratEntry {
  StrategyConfig cfg;
  std::size_t max_terms{0};
  std::size_t max_steps{0};
  bool check_stall{false};
  bool use_tier{true};
  constexpr StratEntry(
      StrategyConfig c, std::size_t t, std::size_t s, bool cs, bool ut = true) noexcept
      : cfg(c), max_terms(t), max_steps(s), check_stall(cs), use_tier(ut) {}
};

enum class ScheduleTier : uint8_t {
  FastDefault,
  FastAdderQuick,
  FullDefaultW4,
  FastAdderTail,
  FullDefault,
  FullAdder,
  HeavyFallback,
};

[[nodiscard]] std::vector<StratEntry> build_schedule(
    const SolveConfig& cfg,
    ScheduleTier tier) {
  if (cfg.spec == SpecKind::Miter) {
    if (tier == ScheduleTier::FastDefault) {
      const std::size_t cap30k = std::min<std::size_t>(cfg.max_terms, 30'000U);
      const std::size_t cap60k = std::min<std::size_t>(cfg.max_terms, 60'000U);
      const std::size_t s1_steps = std::min<std::size_t>(cfg.max_steps, 45'000U);
      const std::size_t nt_steps = std::min<std::size_t>(cfg.max_steps, 90'000U);
      return {
          {{ReductionMode::MaxId, ConeExpansion::Medium, false, false, 10U}, cap30k, s1_steps, true},
          {{ReductionMode::Bfs, ConeExpansion::Medium, false, false, 10U}, cap30k, s1_steps, true},
          {{ReductionMode::Dfs, ConeExpansion::Medium, false, false, 10U}, cap30k, s1_steps, true},
          {{ReductionMode::Heuristic, ConeExpansion::Medium, false, false, 10U}, cap30k, s1_steps, true},
          {{ReductionMode::Heuristic, ConeExpansion::Medium, false, false, 10U}, cap60k, nt_steps, true, false},
          {{ReductionMode::Heuristic, ConeExpansion::Low, false, false, 10U}, cap30k, s1_steps, true},
          {{ReductionMode::Heuristic, ConeExpansion::None, true, false, 10U}, cap30k, s1_steps, true},
      };
    }
    if (tier == ScheduleTier::FastAdderQuick) {
      const std::size_t s1_terms = std::min<std::size_t>(cfg.max_terms, 150'000U);
      const std::size_t s1_steps = std::min<std::size_t>(cfg.max_steps, 100'000U);
      return {
          {{ReductionMode::MaxId, ConeExpansion::Medium, false, false, 10U}, s1_terms, s1_steps, true},
          {{ReductionMode::Bfs, ConeExpansion::Medium, false, false, 10U}, s1_terms, s1_steps, true},
          {{ReductionMode::Heuristic, ConeExpansion::Low, false, false, 10U}, s1_terms, s1_steps, true},
          {{ReductionMode::Heuristic, ConeExpansion::None, true, false, 10U}, s1_terms, s1_steps, true},
      };
    }
    if (tier == ScheduleTier::FullDefaultW4) {
      const std::size_t s2_steps = std::min<std::size_t>(cfg.max_steps, 1'500'000U);
      return {
          {{ReductionMode::Heuristic, ConeExpansion::None, true, false, 100U}, cfg.max_terms, s2_steps, true},
      };
    }
    if (tier == ScheduleTier::FastAdderTail) {
      const std::size_t fa_terms = std::min<std::size_t>(cfg.max_terms, 150'000U);
      const std::size_t fa_steps = std::min<std::size_t>(cfg.max_steps, 100'000U);
      return {
          {{ReductionMode::Heuristic, ConeExpansion::None, false, true, 10U}, fa_terms, fa_steps, true},
          {{ReductionMode::Heuristic, ConeExpansion::None, true, true, 10U}, fa_terms, fa_steps, true},
      };
    }
    if (tier == ScheduleTier::FullDefault) {
      const std::size_t s2_steps = std::min<std::size_t>(cfg.max_steps, 1'500'000U);
      return {
          {{ReductionMode::Heuristic, ConeExpansion::None, true, false, 10U}, cfg.max_terms, s2_steps, true},
          {{ReductionMode::Heuristic, ConeExpansion::None, true, false, 10U}, cfg.max_terms, s2_steps, true, false},
          {{ReductionMode::Heuristic, ConeExpansion::None, false, true, 10U}, cfg.max_terms, s2_steps, true},
          {{ReductionMode::Heuristic, ConeExpansion::None, true, true, 10U}, cfg.max_terms, s2_steps, true},
          {{ReductionMode::Heuristic, ConeExpansion::Low, true, false, 10U}, cfg.max_terms, s2_steps, true},
          {{ReductionMode::Heuristic, ConeExpansion::Low, false, false, 10U}, cfg.max_terms, s2_steps, true},
          {{ReductionMode::Heuristic, ConeExpansion::Medium, false, false, 10U}, cfg.max_terms, s2_steps, true},
      };
    }
    if (tier == ScheduleTier::FullAdder) {
      const std::size_t s2_steps = std::min<std::size_t>(cfg.max_steps, 1'500'000U);
      return {
          {{ReductionMode::MaxId, ConeExpansion::Medium, false, false, 10U}, cfg.max_terms, s2_steps, true},
          {{ReductionMode::Bfs, ConeExpansion::Medium, false, false, 10U}, cfg.max_terms, s2_steps, true},
          {{ReductionMode::Heuristic, ConeExpansion::None, true, false, 100U}, cfg.max_terms, s2_steps, true},
          {{ReductionMode::Heuristic, ConeExpansion::None, false, true, 10U}, cfg.max_terms, s2_steps, true},
          {{ReductionMode::Heuristic, ConeExpansion::None, true, true, 10U}, cfg.max_terms, s2_steps, true},
      };
    }
    const std::size_t h_terms = cfg.max_terms;
    const std::size_t h_steps =
        cfg.cap_heavy_fallback ? cfg.max_steps : std::max<std::size_t>(cfg.max_steps, 4'000'000U);
    return {
        {{ReductionMode::Heuristic, ConeExpansion::Low, true, false, 10U}, h_terms, h_steps, false},
        {{ReductionMode::Heuristic, ConeExpansion::None, true, false, 100U}, h_terms, h_steps, false},
        {{ReductionMode::Heuristic, ConeExpansion::None, true, true, 50U}, h_terms, h_steps, false},
        {{ReductionMode::Heuristic, ConeExpansion::Medium, false, false, 10U}, h_terms, h_steps, false},
        {{ReductionMode::Bfs, ConeExpansion::Medium, false, false, 10U}, h_terms, h_steps, false},
    };
  }

  const std::size_t s1_terms = std::min<std::size_t>(cfg.max_terms, 100'000U);
  const std::size_t s1_steps = std::min<std::size_t>(cfg.max_steps, 90'000U);
  const std::size_t fa_terms = std::min<std::size_t>(cfg.max_terms, 150'000U);
  const std::size_t fa_steps = std::min<std::size_t>(cfg.max_steps, 100'000U);
  const std::size_t s2_terms = cfg.max_terms;
  const std::size_t s2_steps = std::min<std::size_t>(cfg.max_steps, 1'500'000U);

  switch (tier) {
    case ScheduleTier::FastDefault:
      return {
          // Stage 1: Fast screen (100k terms / 90k steps / stall-bail, cone cap 8192 for -cl & bp-cn-bc)
          {{ReductionMode::Bfs, ConeExpansion::Medium, false, false, 10U}, s1_terms, s1_steps, true},         // W5
          {{ReductionMode::Dfs, ConeExpansion::Medium, false, false, 10U}, s1_terms, s1_steps, true},         // W6
          {{ReductionMode::Heuristic, ConeExpansion::Medium, false, false, 10U}, s1_terms, s1_steps, true},   // W1
          {{ReductionMode::Heuristic, ConeExpansion::Low, false, false, 10U}, s1_terms, s1_steps, true},      // W0
          {{ReductionMode::Heuristic, ConeExpansion::None, true, false, 10U}, s1_terms, s1_steps, true},      // W3
          {{ReductionMode::Heuristic, ConeExpansion::None, true, true, 10U}, s1_terms, s1_steps, true},       // W8
      };
    case ScheduleTier::FastAdderQuick:
      // Paper -e adder fast workers (solves sp-cn-csf, bp-cn-csv in seconds without delaying bp16).
      return {
          {{ReductionMode::Bfs, ConeExpansion::Medium, false, false, 10U}, fa_terms, fa_steps, true},         // W5
          {{ReductionMode::Dfs, ConeExpansion::Medium, false, false, 10U}, fa_terms, fa_steps, true},         // W6
          {{ReductionMode::Heuristic, ConeExpansion::Low, false, false, 10U}, fa_terms, fa_steps, true},      // W0
          {{ReductionMode::Heuristic, ConeExpansion::Medium, false, false, 10U}, fa_terms, fa_steps, true},   // W1
          {{ReductionMode::Heuristic, ConeExpansion::None, true, false, 10U}, fa_terms, fa_steps, true},      // W3
      };
    case ScheduleTier::FullDefaultW4:
      // Stage-2 W4 solves 24/36 bp16-* quickly before slow delay=true -e adder workers run.
      return {
          {{ReductionMode::Heuristic, ConeExpansion::None, true, false, 100U}, s2_terms, s2_steps, true},     // W4
      };
    case ScheduleTier::FastAdderTail:
      // Remaining -e adder fast workers (solves bp-cn-csf & sp-cwt-csf before Stage-2 Medium/Delay).
      return {
          {{ReductionMode::Heuristic, ConeExpansion::None, false, true, 10U}, fa_terms, fa_steps, true},      // W7
          {{ReductionMode::Heuristic, ConeExpansion::None, true, true, 10U}, fa_terms, fa_steps, true},       // W8
      };
    case ScheduleTier::FullDefault:
      return {
          {{ReductionMode::Bfs, ConeExpansion::Medium, false, false, 10U}, s2_terms, s2_steps, true},         // W5
          {{ReductionMode::Dfs, ConeExpansion::Medium, false, false, 10U}, s2_terms, s2_steps, true},         // W6
          {{ReductionMode::Heuristic, ConeExpansion::Low, false, false, 10U}, s2_terms, s2_steps, true},      // W0
          {{ReductionMode::Heuristic, ConeExpansion::Medium, false, false, 10U}, s2_terms, s2_steps, true},   // W1
          {{ReductionMode::Heuristic, ConeExpansion::None, true, false, 10U}, s2_terms, s2_steps, true},      // W3
          {{ReductionMode::Heuristic, ConeExpansion::Medium, true, false, 10U}, s2_terms, s2_steps, true},    // W2
          {{ReductionMode::Heuristic, ConeExpansion::None, false, true, 10U}, s2_terms, s2_steps, true},      // W7
          {{ReductionMode::Heuristic, ConeExpansion::None, true, true, 10U}, s2_terms, s2_steps, true},       // W8
      };
    case ScheduleTier::FullAdder:
      return {
          {{ReductionMode::Bfs, ConeExpansion::Medium, false, false, 10U}, s2_terms, s2_steps, true},         // W5
          {{ReductionMode::Dfs, ConeExpansion::Medium, false, false, 10U}, s2_terms, s2_steps, true},         // W6
          {{ReductionMode::Heuristic, ConeExpansion::Low, false, false, 10U}, s2_terms, s2_steps, true},      // W0
          {{ReductionMode::Heuristic, ConeExpansion::Medium, false, false, 10U}, s2_terms, s2_steps, true},   // W1
          {{ReductionMode::Heuristic, ConeExpansion::None, true, false, 10U}, s2_terms, s2_steps, true},      // W3
          {{ReductionMode::Heuristic, ConeExpansion::Medium, true, false, 10U}, s2_terms, s2_steps, true},    // W2
          {{ReductionMode::Heuristic, ConeExpansion::None, true, false, 100U}, s2_terms, s2_steps, true},     // W4
          {{ReductionMode::Heuristic, ConeExpansion::None, false, true, 10U}, s2_terms, s2_steps, true},      // W7
          {{ReductionMode::Heuristic, ConeExpansion::None, true, true, 10U}, s2_terms, s2_steps, true},       // W8
      };
    case ScheduleTier::HeavyFallback: {
      const std::size_t h_terms = cfg.max_terms;
      const std::size_t h_steps = std::max<std::size_t>(cfg.max_steps, 4'000'000U);
      return {
          {{ReductionMode::Bfs, ConeExpansion::Medium, false, false, 10U}, h_terms, h_steps, false},         // W5
          {{ReductionMode::Dfs, ConeExpansion::Medium, false, false, 10U}, h_terms, h_steps, false},         // W6
          {{ReductionMode::Heuristic, ConeExpansion::Medium, false, false, 10U}, h_terms, h_steps, false},   // W1
          {{ReductionMode::Heuristic, ConeExpansion::None, true, false, 10U}, h_terms, h_steps, false},      // W3
          {{ReductionMode::Heuristic, ConeExpansion::None, true, false, 100U}, h_terms, h_steps, false},     // W4
          {{ReductionMode::Heuristic, ConeExpansion::None, true, true, 10U}, h_terms, h_steps, false},       // W8
      };
    }
  }
  return {};
}

}  // namespace

namespace {

[[nodiscard]] ARISCA_NOINLINE std::vector<std::array<uint64_t, 4>> sim_eval_aig(
    const RawAig& aig) {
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
  return vals;
}

struct SimCheckReq {
  const RawAig& aig;
  std::span<const std::array<uint64_t, 4>> vals;
  std::size_t w{0};
  u128 mask{0};
  SpecKind spec{SpecKind::UnsignedMul};
};

[[nodiscard]] ARISCA_NOINLINE bool sim_check_miter(const SimCheckReq& req) {
  const RawAig& aig = req.aig;
  const auto vals = req.vals;
  const std::size_t w = req.w;
  for (std::size_t j = 0U; j < w; ++j) {
    const uint32_t la = aig.outs[j];
    const uint32_t lb = aig.outs[w + j];
    const auto& va = vals[static_cast<std::size_t>(la >> 1U)];
    const auto& vb = vals[static_cast<std::size_t>(lb >> 1U)];
    const uint64_t flip = ((la ^ lb) & 1U) != 0U ? ~uint64_t{0} : uint64_t{0};
    for (std::size_t lane = 0U; lane < 4U; ++lane) {
      if ((va[lane] ^ vb[lane] ^ flip) != 0ULL) {
        return true;
      }
    }
  }
  return false;
}

[[nodiscard]] ARISCA_NOINLINE bool sim_check_mul(const SimCheckReq& req) {
  const RawAig& aig = req.aig;
  const auto vals = req.vals;
  const std::size_t w = req.w;
  const u128 mask = req.mask;
  const std::size_t n = static_cast<std::size_t>(aig.n_in / 2U);
  const bool is_signed = (req.spec == SpecKind::SignedMul);
  const u128 sign_ext =
      (n > 0U && n < 128U) ? ~((u128{1} << n) - u128{1}) : u128{0};
  for (std::size_t lane = 0U; lane < 4U; ++lane) {
    for (std::size_t bit = 0U; bit < 64U; ++bit) {
      u128 a_val = 0;
      u128 b_val = 0;
      for (std::size_t i = 0U; i < n; ++i) {
        const u128 ba = static_cast<u128>((vals[1U + i][lane] >> bit) & 1ULL);
        const u128 bb = static_cast<u128>((vals[1U + n + i][lane] >> bit) & 1ULL);
        a_val |= ba << i;
        b_val |= bb << i;
      }
      if (is_signed && n > 0U && n < 128U) {
        if (((a_val >> (n - 1U)) & u128{1}) != 0) {
          a_val |= sign_ext;
        }
        if (((b_val >> (n - 1U)) & u128{1}) != 0) {
          b_val |= sign_ext;
        }
      }
      u128 out_val = 0;
      for (std::size_t j = 0U; j < w; ++j) {
        const uint32_t lit = aig.outs[j];
        const uint64_t bv = ((vals[static_cast<std::size_t>(lit >> 1U)][lane] >> bit) ^
                             static_cast<uint64_t>(lit & 1U)) &
                            1ULL;
        out_val |= static_cast<u128>(bv) << j;
      }
      u128 exp = 0;
      mul_u128_into(exp, a_val, b_val);
      if (((out_val ^ exp) & mask) != 0) {
        return true;
      }
    }
  }
  return false;
}

}  // namespace

ARISCA_NOINLINE bool sim_finds_cex(const RawAig& aig, SpecKind spec) {
  const auto w_exp = aig.modulus_width(spec);
  if (!w_exp.has_value()) {
    return false;
  }
  const std::size_t w = static_cast<std::size_t>(w_exp.value());
  const u128 mask = coeff_mask(static_cast<uint32_t>(w));
  const auto vals = sim_eval_aig(aig);
  const SimCheckReq req{aig, vals, w, mask, spec};
  if (spec == SpecKind::Miter) {
    return sim_check_miter(req);
  }
  return sim_check_mul(req);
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

namespace {

[[nodiscard]] inline Circuit build_and_extract_circuit(
    const RawAig& aig,
    SpecKind spec,
    std::span<const ExtractPass> passes) {
  Circuit circuit = Circuit::from_raw_aig(aig, spec);
  circuit.fixup_outputs_for_art(aig, spec);
  circuit = circuit.apply_extractions(passes);
  circuit.fixup_outputs_for_art(aig, spec);
  return circuit;
}

[[nodiscard]] inline std::vector<uint32_t> build_var_keys(
    const MiterTierReq& req) {
  const Circuit& circuit = req.circuit;
  const std::span<const VarId> vars = req.vars;
  const VarSpace vs = req.vs;
  std::vector<uint32_t> var_key(vs.size(), 0U);
  for (std::size_t net = 0U; net < vars.size(); ++net) {
    const VarId v = vars[net];
    const auto h_opt = circuit.hint(net);
    const uint32_t h = h_opt.has_value() ? (*h_opt >> 1U) : static_cast<uint32_t>(net);
    // For multi-output HA/FA, keep carry and sum clustered at the gate's node hint.
    uint32_t& prev = var_key[vs.index(v)];
    if (h > prev) {
      prev = h;
    }
  }
  return var_key;
}

struct PortfolioReq {
  const RawAig& aig;
  const Circuit& circuit;
  const SolveConfig& cfg;
  uint32_t w{0};
  ScheduleTier tier{ScheduleTier::FastDefault};
};

[[nodiscard]] ARISCA_NOINLINE SolveOutcome run_portfolio(const PortfolioReq& preq) {
  const RawAig& aig = preq.aig;
  const Circuit& circuit = preq.circuit;
  const SolveConfig& cfg = preq.cfg;

  const std::vector<StratEntry> strategies = build_schedule(cfg, preq.tier);
  if (strategies.empty()) {
    return SolveOutcome{SolveStatus::Limit, {}, 0U, 0U, 0ULL};
  }

  // Precompute circuit-wide tables once across all sequential fallback strategies.
  const CoeffRing ring = CoeffRing::from_width(preq.w);
  std::vector<VarId> vars = init_vars(circuit);
  const VarSpace vs = VarSpace::from_vars(vars);
  const Sp0Req sp0_req{circuit, vars, cfg.spec, ring};
  Polynomial start_poly = build_sp0(sp0_req);
  if (start_poly.is_zero() && cfg.spec == SpecKind::Miter) {
    return SolveOutcome{
        SolveStatus::Ok,
        emit_trivial_miter_art(aig),
        0U,
        0U,
        0ULL,
    };
  }

  const MiterTierReq mt_req{circuit, vars, vs};
  std::optional<std::vector<uint8_t>> tier_map;
  if (cfg.spec == SpecKind::Miter) {
    tier_map = build_miter_tiers(mt_req);
  }
  std::vector<uint32_t> var_key = build_var_keys(mt_req);

  SharedSolveData shared{
      aig,
      circuit,
      circuit.build_load_csr(),
      cfg.spec,
      ring,
      std::move(vars),
      vs,
      std::move(start_poly),
      {},
      std::move(tier_map),
      std::move(var_key),
      std::nullopt,
  };
  const InitPolyMapReq ipm_req{shared.circuit, shared.vars, shared.vs, shared.ring};
  shared.base_subs = init_poly_map(ipm_req);

  // Scale converging-cone cap cleanly across stages:
  // - FastDefault / FullDefault / FullAdder use 8,192 terms: large enough to converge all
  //   carry-lookahead (`-cl`) and `bp-cn-bc` cones while aborting `108k-130k`-term Booth-16
  //   partial-product monsters in `< 1 s` instead of bloating memory.
  // - FastAdderQuick / FullDefaultW4 / FastAdderTail use 512 terms (and skip `medium_eager_cache`
  //   when no Medium strategy is scheduled).
  // - HeavyFallback unlocks upstream-generous cone expansion (up to 10x / 2M bounded).
  const std::size_t prep_cone_cap =
      (preq.tier == ScheduleTier::HeavyFallback)
          ? std::min<std::size_t>(sat_mul_sz(cfg.max_terms, 10U), 2'000'000U)
          : ((preq.tier == ScheduleTier::FastAdderQuick ||
              preq.tier == ScheduleTier::FullDefaultW4 ||
              preq.tier == ScheduleTier::FastAdderTail)
                 ? 512U
                 : 8'192U);
  const std::size_t prep_steps_lim = std::max<std::size_t>(cfg.max_steps, 2'000'000U);

  bool needs_medium_cache = false;
  for (const StratEntry& entry : strategies) {
    if (!entry.cfg.delay && entry.cfg.cone_expansion == ConeExpansion::Medium) {
      needs_medium_cache = true;
      break;
    }
  }

  // Pre-populate the shared eager Medium cone cache (only when scheduled) BEFORE taking the Wasm
  // arena mark so subsequent sequential fallback strategies can reset the heap in O(1).
  if (needs_medium_cache) {
    if (auto prep = prepare_cones(
            shared,
            PrepReq{ConeExpansion::Medium, false, cfg.max_terms, prep_steps_lim, prep_cone_cap, 0U});
        prep.has_value()) {
      shared.medium_eager_cache = std::move(prep.value());
    } else {
      shared.medium_prep_failed = true;
      shared.medium_prep_err = prep.error();
    }
  }

  std::size_t max_terms_seen = 0U;
  std::size_t total_steps = 0U;
  SolveStatus last_err = SolveStatus::Timeout;

#if defined(__wasm32__)
  arisca_wasm_arena_ctl(0U);
#endif

  for (const StratEntry& entry : strategies) {
    const StratRunReq sreq{
        entry.cfg,
        entry.max_terms,
        cfg.max_terms,
        prep_cone_cap,
        0U,
        entry.max_steps,
        entry.check_stall,
        entry.use_tier,
    };
    {
      StrategyResult res = run_single_strategy(shared, sreq);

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
    }
#if defined(__wasm32__)
    arisca_wasm_arena_ctl(1U);
#endif
    // NonZero from a completed polynomial reduction without limits is conclusive.
    if (last_err == SolveStatus::NonZero) {
      break;
    }
  }

#if defined(__wasm32__)
  arisca_wasm_arena_ctl(2U);
#endif

  return SolveOutcome{
      last_err,
      {},
      max_terms_seen,
      total_steps,
      0ULL,
  };
}

[[nodiscard]] ARISCA_NOINLINE SolveOutcome run_extract_tier(
    const RawAig& aig,
    const SolveConfig& cfg,
    uint32_t w,
    std::span<const ExtractPass> passes,
    ScheduleTier tier) {
  const Circuit circuit = build_and_extract_circuit(aig, cfg.spec, passes);
  const PortfolioReq preq{aig, circuit, cfg, w, tier};
  return run_portfolio(preq);
}

inline void merge_outcome_stats(
    std::size_t& max_terms_seen,
    std::size_t& total_steps,
    SolveOutcome& out) {
  max_terms_seen = std::max(max_terms_seen, out.max_terms);
  total_steps += out.steps;
  out.max_terms = max_terms_seen;
  out.steps = total_steps;
}

}  // namespace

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

  constexpr std::array<ExtractPass, 4> kDefaultPasses = {
      ExtractPass::Adder,
      ExtractPass::Xor3,
      ExtractPass::Maj,
      ExtractPass::Xor,
  };
  constexpr std::array<ExtractPass, 1> kAdderPasses = {
      ExtractPass::Adder,
  };
  constexpr std::array<ExtractPass, 1> kAdderDeepPasses = {
      ExtractPass::AdderDeep,
  };
  constexpr std::array<ExtractPass, 1> kAdderLut4Passes = {
      ExtractPass::AdderLut4,
  };

  struct TierSpec {
    std::span<const ExtractPass> passes;
    ScheduleTier tier;
    bool heavy;
    bool miter_only;
  };
  const std::array<TierSpec, 10> kTiers = {{
      {kDefaultPasses, ScheduleTier::FastDefault, false, false},
      {kDefaultPasses, ScheduleTier::FullDefaultW4, false, false},
      {kAdderPasses, ScheduleTier::FastAdderQuick, false, false},
      {kAdderLut4Passes, ScheduleTier::FastAdderQuick, false, false},
      {kAdderPasses, ScheduleTier::FastAdderTail, false, false},
      {kDefaultPasses, ScheduleTier::FullDefault, false, false},
      {kAdderPasses, ScheduleTier::FullAdder, false, false},
      {kAdderDeepPasses, ScheduleTier::FullAdder, false, false},
      {kAdderLut4Passes, ScheduleTier::FullAdder, false, false},
      {kAdderDeepPasses, ScheduleTier::HeavyFallback, true, false},
  }};
  const std::array<TierSpec, 2> kHeavyTail = {{
      {kAdderLut4Passes, ScheduleTier::HeavyFallback, true, false},
      {kDefaultPasses, ScheduleTier::HeavyFallback, true, false},
  }};

  SolveConfig heavy_cfg = cfg;
  if (!cfg.cap_heavy_fallback && cfg.max_terms == 1'000'000U) {
#if defined(__wasm32__)
    heavy_cfg.max_terms = std::max<std::size_t>(cfg.max_terms, 4'500'000U);
#else
    heavy_cfg.max_terms = std::max<std::size_t>(cfg.max_terms, 8'000'000U);
#endif
    heavy_cfg.max_steps = std::max<std::size_t>(cfg.max_steps, 4'000'000U);
  }

  std::size_t max_terms_seen = 0U;
  std::size_t total_steps = 0U;
  SolveOutcome out{SolveStatus::Limit, {}, 0U, 0U, 0ULL};
  auto run_list = [&](std::span<const TierSpec> list, bool first_no_reset) -> bool {
    for (std::size_t i = 0U; i < list.size(); ++i) {
      const TierSpec& ts = list[i];
      if (ts.miter_only && cfg.spec != SpecKind::Miter) {
        continue;
      }
      if (!first_no_reset || i > 0U) {
#if defined(__wasm32__)
        arisca_wasm_arena_ctl(3U);
#endif
      }
      out = run_extract_tier(aig, ts.heavy ? heavy_cfg : cfg, w, ts.passes, ts.tier);
      merge_outcome_stats(max_terms_seen, total_steps, out);
      if (out.status == SolveStatus::Ok || out.status == SolveStatus::NonZero) {
        return true;
      }
    }
    return false;
  };
  if (run_list(kTiers, true)) {
    return out;
  }
  (void)run_list(kHeavyTail, false);
  return out;
}

}  // namespace arisca
