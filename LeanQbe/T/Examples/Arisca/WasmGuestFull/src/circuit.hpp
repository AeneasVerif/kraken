#pragma once

#include "io.hpp"
#include "safe_annotations.hpp"

#include <algorithm>
#include <array>
#include <cstddef>
#include <cstdint>
#include <optional>
#include <span>
#include <vector>

namespace arisca {

using NodeId = std::size_t;
using NetId = std::size_t;

enum class Gate : uint8_t {
  And,
  Or,
  Xor,
  Xor3,
  Maj,
  HalfAdder,
  FullAdder,
};

[[nodiscard]] constexpr std::size_t gate_n_inputs(Gate g) noexcept {
  switch (g) {
    case Gate::And:
    case Gate::Or:
    case Gate::Xor:
    case Gate::HalfAdder:
      return 2;
    case Gate::Xor3:
    case Gate::Maj:
    case Gate::FullAdder:
      return 3;
  }
  return 0;
}

[[nodiscard]] constexpr std::size_t gate_n_outputs(Gate g) noexcept {
  switch (g) {
    case Gate::And:
    case Gate::Or:
    case Gate::Xor:
    case Gate::Xor3:
    case Gate::Maj:
      return 1;
    case Gate::HalfAdder:
    case Gate::FullAdder:
      return 2;
  }
  return 0;
}

[[nodiscard]] constexpr uint32_t gate_code(Gate g) noexcept {
  switch (g) {
    case Gate::And:
      return 1;
    case Gate::Or:
      return 2;
    case Gate::Xor:
      return 3;
    case Gate::Xor3:
      return 4;
    case Gate::Maj:
      return 5;
    case Gate::HalfAdder:
      return 6;
    case Gate::FullAdder:
      return 7;
  }
  return 0;
}

[[nodiscard]] inline std::array<bool, 2> gate_eval(Gate g, std::span<const bool> inputs) noexcept {
  switch (g) {
    case Gate::And:
      return {inputs[0] && inputs[1], false};
    case Gate::Or:
      return {inputs[0] || inputs[1], false};
    case Gate::Xor:
      return {inputs[0] != inputs[1], false};
    case Gate::Xor3:
      return {(inputs[0] != inputs[1]) != inputs[2], false};
    case Gate::Maj: {
      const bool m = (inputs[0] && inputs[1]) || (inputs[1] && inputs[2]) || (inputs[0] && inputs[2]);
      return {m, false};
    }
    case Gate::HalfAdder:
      return {inputs[0] && inputs[1], inputs[0] != inputs[1]};
    case Gate::FullAdder: {
      const bool c = (inputs[0] && inputs[1]) || (inputs[1] && inputs[2]) || (inputs[0] && inputs[2]);
      const bool s = (inputs[0] != inputs[1]) != inputs[2];
      return {c, s};
    }
  }
  return {false, false};
}

class NetLit {
 public:
  constexpr NetLit() noexcept = default;
  constexpr NetLit(NetId net, bool negative) noexcept
      : raw_((static_cast<uint32_t>(net) << 1U) | (negative ? 1U : 0U)) {}

  [[nodiscard]] constexpr NetId net() const noexcept { return static_cast<NetId>(raw_ >> 1U); }
  [[nodiscard]] constexpr bool negative() const noexcept { return (raw_ & 1U) != 0U; }

  [[nodiscard]] constexpr bool operator==(const NetLit& o) const noexcept {
    return raw_ == o.raw_;
  }
  [[nodiscard]] constexpr bool operator!=(const NetLit& o) const noexcept {
    return raw_ != o.raw_;
  }
  [[nodiscard]] constexpr bool operator<(const NetLit& o) const noexcept {
    return raw_ < o.raw_;
  }

 private:
  uint32_t raw_{0};
};

class Node {
 public:
  constexpr Node() noexcept = default;
  Node(Gate gate, std::span<const NetLit> inputs, std::span<const NetId> outputs) noexcept
      : gate_(gate),
        nin_(static_cast<uint8_t>(inputs.size())),
        nout_(static_cast<uint8_t>(outputs.size())) {
    for (std::size_t i = 0U; i < inputs.size() && i < 3U; ++i) {
      inputs_[i] = inputs[i];
    }
    for (std::size_t i = 0U; i < outputs.size() && i < 2U; ++i) {
      outputs_[i] = outputs[i];
    }
  }

  [[nodiscard]] Gate gate() const noexcept { return gate_; }
  [[nodiscard]] std::span<const NetLit> inputs() const noexcept ARISCA_LIFETIMEBOUND {
    return std::span<const NetLit>{inputs_}.first(static_cast<std::size_t>(nin_));
  }
  [[nodiscard]] std::span<const NetId> outputs() const noexcept ARISCA_LIFETIMEBOUND {
    return std::span<const NetId>{outputs_}.first(static_cast<std::size_t>(nout_));
  }

 private:
  Gate gate_{Gate::And};
  uint8_t nin_{0};
  uint8_t nout_{0};
  std::array<NetLit, 3> inputs_{};
  std::array<NetId, 2> outputs_{};
};

class Net {
 public:
  constexpr Net() noexcept = default;
  explicit constexpr Net(NodeId d) noexcept : driver_(static_cast<uint32_t>(d)) {}

  [[nodiscard]] std::optional<NodeId> driver() const noexcept {
    if (driver_ == kNoDriver) {
      return std::nullopt;
    }
    return static_cast<NodeId>(driver_);
  }

  void set_driver(NodeId d) noexcept { driver_ = static_cast<uint32_t>(d); }

 private:
  static constexpr uint32_t kNoDriver = 0xFFFFFFFFU;
  uint32_t driver_{kNoDriver};
};

struct LoadCsr {
  std::vector<uint32_t> off;
  std::vector<uint32_t> len;
  std::vector<NodeId> pool;

  [[nodiscard]] std::span<const NodeId> loads(NetId net) const noexcept ARISCA_LIFETIMEBOUND {
    return std::span<const NodeId>{pool}.subspan(
        static_cast<std::size_t>(off[net]),
        static_cast<std::size_t>(len[net]));
  }
};

struct Cone {
  NetId root{0};
  std::vector<NetId> inputs;
  std::vector<NetId> nets;
  std::vector<NodeId> nodes;
};

enum class ExtractPass : uint8_t {
  Adder,
  AdderDeep,
  AdderLut4,
  Xor3,
  Maj,
  Xor,
};

struct ExplCutHint {
  NodeId node{0};
  std::array<NetId, 4> leaves{};
  uint8_t len{0};
};

class SmallCut {
 public:
  constexpr SmallCut() noexcept = default;

  [[nodiscard]] static constexpr SmallCut empty() noexcept { return SmallCut{}; }

  [[nodiscard]] static constexpr SmallCut singleton(NetId n) noexcept {
    SmallCut c;
    c.len_ = 1;
    c.ids_[0] = static_cast<uint32_t>(n);
    return c;
  }

  [[nodiscard]] std::span<const uint32_t> as_span() const noexcept ARISCA_LIFETIMEBOUND {
    return std::span<const uint32_t>{ids_}.first(static_cast<std::size_t>(len_));
  }

  [[nodiscard]] constexpr std::size_t len() const noexcept {
    return static_cast<std::size_t>(len_);
  }

  [[nodiscard]] bool contains(NetId n) const noexcept {
    const uint32_t target = static_cast<uint32_t>(n);
    for (std::size_t i = 0U; i < static_cast<std::size_t>(len_); ++i) {
      if (ids_[i] == target) {
        return true;
      }
    }
    return false;
  }

  [[nodiscard]] bool is_subset(const SmallCut& other) const noexcept {
    const auto a = as_span();
    const auto b = other.as_span();
    if (a.size() > b.size()) {
      return false;
    }
    std::size_t i = 0;
    std::size_t j = 0;
    while (i < a.size() && j < b.size()) {
      if (a[i] == b[j]) {
        ++i;
        ++j;
      } else if (a[i] > b[j]) {
        ++j;
      } else {
        return false;
      }
    }
    return i == a.size();
  }

  [[nodiscard]] std::optional<SmallCut> union_bounded(
      const SmallCut& other,
      std::size_t max_k) const noexcept {
    const auto a = as_span();
    const auto b = other.as_span();
    SmallCut out;
    std::size_t k = 0;
    std::size_t i = 0;
    std::size_t j = 0;
    while (i < a.size() || j < b.size()) {
      uint32_t x = 0;
      if (j >= b.size()) {
        x = a[i++];
      } else if (i >= a.size()) {
        x = b[j++];
      } else if (a[i] < b[j]) {
        x = a[i++];
      } else if (a[i] > b[j]) {
        x = b[j++];
      } else {
        x = a[i++];
        ++j;
      }
      if (k >= max_k || k >= 4U) {
        return std::nullopt;
      }
      out.ids_[k++] = x;
    }
    out.len_ = static_cast<uint8_t>(k);
    return out;
  }

  [[nodiscard]] constexpr bool operator==(const SmallCut& other) const noexcept {
    if (len_ != other.len_) {
      return false;
    }
    for (std::size_t i = 0; i < static_cast<std::size_t>(len_); ++i) {
      if (ids_[i] != other.ids_[i]) {
        return false;
      }
    }
    return true;
  }

  [[nodiscard]] constexpr bool operator!=(const SmallCut& other) const noexcept {
    return !(*this == other);
  }

  [[nodiscard]] constexpr bool operator<(const SmallCut& other) const noexcept {
    if (len_ != other.len_) {
      return len_ < other.len_;
    }
    for (std::size_t i = 0; i < static_cast<std::size_t>(len_); ++i) {
      if (ids_[i] != other.ids_[i]) {
        return ids_[i] < other.ids_[i];
      }
    }
    return false;
  }

 private:
  std::array<uint32_t, 4> ids_{};
  uint8_t len_{0};
};

struct CutDb {
  std::vector<uint32_t> off;
  std::vector<uint32_t> len;
  std::vector<SmallCut> pool;

  [[nodiscard]] std::span<const SmallCut> cuts(NetId net) const noexcept ARISCA_LIFETIMEBOUND {
    return std::span<const SmallCut>{pool}.subspan(
        static_cast<std::size_t>(off[net]),
        static_cast<std::size_t>(len[net]));
  }
};

struct DfsScratch {
  std::vector<uint32_t> stamp;
  std::vector<std::pair<NetId, uint8_t>> stack;
  uint32_t gen{0};

  void next_gen(std::size_t n) {
    if (stamp.size() < n) {
      stamp.assign(n, 0U);
      gen = 0U;
    }
    ++gen;
    if (gen == 0U) {
      std::fill(stamp.begin(), stamp.end(), 0U);
      gen = 1U;
    }
  }
};

class Circuit {
 public:
  [[nodiscard]] static Circuit empty();
  [[nodiscard]] static Circuit from_raw_aig(const RawAig& aig, SpecKind spec);

  [[nodiscard]] std::optional<uint32_t> hint(NetId net) const noexcept {
    if (net < hints_.size() && hints_[net] != kNoHint) {
      return hints_[net];
    }
    return std::nullopt;
  }

  void set_hint(NetId net, std::optional<uint32_t> lit) noexcept {
    if (net < hints_.size()) {
      hints_[net] = lit.has_value() ? *lit : kNoHint;
    }
  }

  [[nodiscard]] std::span<const Node> nodes() const noexcept ARISCA_LIFETIMEBOUND { return nodes_; }
  [[nodiscard]] const Node& nodes_at(NodeId i) const ARISCA_LIFETIMEBOUND { return nodes_[i]; }
  [[nodiscard]] std::span<const Net> nets() const noexcept ARISCA_LIFETIMEBOUND { return nets_; }
  [[nodiscard]] const Net& nets_at(NetId i) const ARISCA_LIFETIMEBOUND { return nets_[i]; }
  [[nodiscard]] std::span<const NetId> inputs() const noexcept ARISCA_LIFETIMEBOUND {
    return inputs_;
  }
  [[nodiscard]] std::span<const NetLit> outputs() const noexcept ARISCA_LIFETIMEBOUND {
    return outputs_;
  }

  void reserve_storage(std::size_t n_nodes, std::size_t n_nets) {
    nodes_.reserve(n_nodes);
    nets_.reserve(n_nets);
    hints_.reserve(n_nets);
  }

  NetId add_input();
  std::array<NetId, 2> add_gate(Gate gate, std::span<const NetLit> inputs);
  void set_output(NetId net, bool negative);

  [[nodiscard]] LoadCsr build_load_csr() const;

  void fixup_outputs_for_art(const RawAig& aig, SpecKind spec);

  template <typename Pred>
  [[nodiscard]] Cone get_dfs_cone_scratch(
      NetId root,
      Pred&& is_terminal,
      DfsScratch& scratch) const {
    Cone cone;
    cone.root = root;
    scratch.next_gen(nets_.size());
    const uint32_t cur_gen = scratch.gen;

    scratch.stack.clear();
    scratch.stack.emplace_back(root, uint8_t{0});
    while (!scratch.stack.empty()) {
      const auto [net, state] = scratch.stack.back();
      scratch.stack.pop_back();
      if (state == uint8_t{1}) {
        if (const auto drv = nets_[net].driver(); drv.has_value()) {
          cone.nodes.push_back(*drv);
        }
        cone.nets.push_back(net);
        continue;
      }
      if (net >= scratch.stamp.size() || scratch.stamp[net] == cur_gen) {
        continue;
      }
      scratch.stamp[net] = cur_gen;
      if (is_terminal(net)) {
        cone.inputs.push_back(net);
        continue;
      }
      scratch.stack.emplace_back(net, uint8_t{1});
      if (const auto drv = nets_[net].driver(); drv.has_value()) {
        const auto inps = nodes_[*drv].inputs();
        for (std::size_t i = inps.size(); i > 0U; --i) {
          scratch.stack.emplace_back(inps[i - 1U].net(), uint8_t{0});
        }
      }
    }
    return cone;
  }

  [[nodiscard]] CutDb get_cuts(
      std::size_t cut_size,
      std::size_t cut_limit,
      bool sort_by_depth = false) const;

  void add_expl_cut(NodeId node, std::span<const NetId> leaves) {
    ExplCutHint h;
    h.node = node;
    const std::size_t n = std::min<std::size_t>(leaves.size(), 4U);
    h.len = static_cast<uint8_t>(n);
    for (std::size_t i = 0U; i < n; ++i) {
      h.leaves[i] = leaves[i];
    }
    expl_cuts_.push_back(h);
  }

  [[nodiscard]] std::span<const ExplCutHint> expl_cuts() const noexcept ARISCA_LIFETIMEBOUND {
    return expl_cuts_;
  }

  [[nodiscard]] Circuit apply_extractions(std::span<const ExtractPass> passes) const;

 private:
  static constexpr uint32_t kNoHint = 0xFFFFFFFFU;
  std::vector<Node> nodes_;
  std::vector<Net> nets_;
  std::vector<NetId> inputs_;
  std::vector<NetLit> outputs_;
  std::vector<uint32_t> hints_;
  std::vector<ExplCutHint> expl_cuts_;
};

}  // namespace arisca
