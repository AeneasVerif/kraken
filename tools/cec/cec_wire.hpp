#pragma once
// Shared CEC2 problem & CEH2 hint stream wire codecs and exact working-AIG strash.
// Matches LeanQbe.T.Examples.Cec.Ref.Wire and Cec.Src.AigStrash node numbering.

#include <cstdint>
#include <fstream>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

namespace cec_tools {

constexpr uint32_t kCec2Magic = 0x32434543u;
constexpr uint32_t kCec2Version = 2u;
constexpr uint32_t kCeh2Magic = 0x32484543u;
constexpr uint32_t kCecMaxNodes = 0x04000000u;
constexpr uint32_t kCecMaxOut = 1048576u;
constexpr uint32_t kCecMaxArtWidth = 128u;
constexpr uint32_t kCecSimMaxCut = 12u;
constexpr uint32_t kCecNone = 0xFFFFFFFFu;

enum Ceh2Tag : uint32_t {
  OP_STRASH = 1u,
  OP_EQUIV_SAT = 2u,
  OP_EQUIV_ART_CUT = 3u,
  OP_OUTPUT_SAT = 4u,
  OP_CEX_PI = 5u,
  OP_EQUIV_SIM = 6u,
  OP_RE_STRASH = 7u,
  OP_EQUIV_ART_CUT_AUX = 8u,
};

struct CecProb {
  uint32_t n_pi = 0;
  uint32_t n_gates = 0;
  uint32_t n_out = 0;
  std::vector<std::pair<uint32_t, uint32_t>> gates;
  std::vector<std::pair<uint32_t, uint32_t>> outs;

  uint32_t orig_len() const { return n_pi + 1u + n_gates; }
};

inline uint32_t rd32_le(const uint8_t* p) {
  return static_cast<uint32_t>(p[0]) | (static_cast<uint32_t>(p[1]) << 8) |
         (static_cast<uint32_t>(p[2]) << 16) | (static_cast<uint32_t>(p[3]) << 24);
}

inline void push_u32_le(std::vector<uint8_t>& buf, uint32_t v) {
  buf.push_back(static_cast<uint8_t>(v & 0xFFu));
  buf.push_back(static_cast<uint8_t>((v >> 8) & 0xFFu));
  buf.push_back(static_cast<uint8_t>((v >> 16) & 0xFFu));
  buf.push_back(static_cast<uint8_t>((v >> 24) & 0xFFu));
}

inline CecProb read_cec2_file(const std::string& path) {
  std::ifstream ifs(path, std::ios::binary | std::ios::ate);
  if (!ifs) {
    throw std::runtime_error("cannot open problem file: " + path);
  }
  const std::streamsize sz = ifs.tellg();
  if (sz < 20) {
    throw std::runtime_error("truncated CEC2 header: " + path);
  }
  ifs.seekg(0, std::ios::beg);
  std::vector<uint8_t> buf(static_cast<size_t>(sz));
  if (!ifs.read(reinterpret_cast<char*>(buf.data()), sz)) {
    throw std::runtime_error("read failed: " + path);
  }
  const uint32_t magic = rd32_le(buf.data() + 0);
  const uint32_t ver = rd32_le(buf.data() + 4);
  if (magic != kCec2Magic || ver != kCec2Version) {
    throw std::runtime_error("invalid CEC2 magic/version in " + path);
  }
  CecProb p;
  p.n_pi = rd32_le(buf.data() + 8);
  p.n_gates = rd32_le(buf.data() + 12);
  p.n_out = rd32_le(buf.data() + 16);
  const uint64_t orig_len = static_cast<uint64_t>(p.n_pi) + 1ULL + p.n_gates;
  if (orig_len >= kCecMaxNodes || p.n_out == 0u || p.n_out > kCecMaxOut) {
    throw std::runtime_error("CEC2 dimensions out of range in " + path);
  }
  const uint64_t expect = 20ULL + 8ULL * (static_cast<uint64_t>(p.n_gates) + p.n_out);
  if (buf.size() != expect) {
    throw std::runtime_error("CEC2 file size mismatch in " + path);
  }
  p.gates.resize(p.n_gates);
  size_t off = 20;
  for (uint32_t i = 0; i < p.n_gates; ++i) {
    const uint32_t nd = p.n_pi + 1u + i;
    const uint32_t l0 = rd32_le(buf.data() + off);
    const uint32_t l1 = rd32_le(buf.data() + off + 4);
    off += 8;
    if ((l0 >> 1) >= nd || (l1 >> 1) >= nd) {
      throw std::runtime_error("non-topological gate in " + path);
    }
    p.gates[i] = {l0, l1};
  }
  p.outs.resize(p.n_out);
  for (uint32_t j = 0; j < p.n_out; ++j) {
    const uint32_t ol = rd32_le(buf.data() + off);
    const uint32_t or_ = rd32_le(buf.data() + off + 4);
    off += 8;
    if ((ol >> 1) >= orig_len || (or_ >> 1) >= orig_len) {
      throw std::runtime_error("out-of-bounds output literal in " + path);
    }
    p.outs[j] = {ol, or_};
  }
  return p;
}

inline uint32_t bv_hash_pair(uint32_t lhs, uint32_t rhs) {
  uint64_t x = static_cast<uint64_t>(lhs) * 2654435761ULL ^
               static_cast<uint64_t>(rhs) * 2246822519ULL;
  x = (x ^ (x >> 16)) * 0x45d9f3bULL;
  return static_cast<uint32_t>(x ^ (x >> 16));
}

// Working AIG matching `cec_mk_and` node assignment order exactly.
struct WorkingAig {
  uint32_t n_pi = 0;
  std::vector<std::pair<uint32_t, uint32_t>> gates;
  std::vector<uint32_t> ht;
  uint32_t ht_mask = 0;

  explicit WorkingAig(uint32_t num_pi, uint32_t est_gates = 1024u) : n_pi(num_pi) {
    uint32_t cap = 64u;
    const uint64_t want = static_cast<uint64_t>(est_gates) * 2ULL + 64ULL;
    while (cap < want && cap < (1u << 28)) {
      cap <<= 1;
    }
    ht.assign(cap, kCecNone);
    ht_mask = cap - 1u;
    gates.reserve(est_gates);
  }

  uint32_t new_len() const { return n_pi + 1u + static_cast<uint32_t>(gates.size()); }

  std::pair<uint32_t, uint32_t> gate(uint32_t nd) const {
    return gates[nd - (n_pi + 1u)];
  }

  void rehash(uint32_t new_cap) {
    ht.assign(new_cap, kCecNone);
    ht_mask = new_cap - 1u;
    for (uint32_t i = 0; i < gates.size(); ++i) {
      const uint32_t nid = n_pi + 1u + i;
      uint32_t slot = bv_hash_pair(gates[i].first, gates[i].second) & ht_mask;
      while (ht[slot] != kCecNone) {
        slot = (slot + 1u) & ht_mask;
      }
      ht[slot] = nid;
    }
  }

  uint32_t mk_and(uint32_t lhs, uint32_t rhs, bool* created = nullptr) {
    if (created) *created = false;
    if (lhs == 0u || rhs == 0u) return 0u;
    if (lhs == 1u) return rhs;
    if (rhs == 1u) return lhs;
    if (lhs == rhs) return lhs;
    if (lhs == (rhs ^ 1u)) return 0u;
    uint32_t l = lhs;
    uint32_t r = rhs;
    if (l > r) std::swap(l, r);
    if ((gates.size() + 1ULL) * 2ULL >= ht.size()) {
      rehash(static_cast<uint32_t>(ht.size() * 2u));
    }
    uint32_t slot = bv_hash_pair(l, r) & ht_mask;
    while (true) {
      const uint32_t idx = ht[slot];
      if (idx == kCecNone) {
        const uint32_t nid = new_len();
        gates.push_back({l, r});
        ht[slot] = nid;
        if (created) *created = true;
        return nid << 1;
      }
      if (gates[idx - (n_pi + 1u)] == std::pair<uint32_t, uint32_t>{l, r}) {
        return idx << 1;
      }
      slot = (slot + 1u) & ht_mask;
    }
  }

  uint32_t aig_xor(uint32_t a, uint32_t b) {
    const uint32_t nab = mk_and(a, b);
    const uint32_t na_nb = mk_and(a ^ 1u, b ^ 1u);
    return mk_and(nab ^ 1u, na_nb ^ 1u);
  }

  uint32_t aig_or(uint32_t a, uint32_t b) {
    return mk_and(a ^ 1u, b ^ 1u) ^ 1u;
  }
};

// Modular hybrid arithmetic-cut descriptor (OP_EQUIV_ART_CUT = 3).
struct ArtCutHint {
  std::vector<uint32_t> lhs;
  std::vector<uint32_t> rhs;
  std::vector<uint32_t> cut_nodes;
  std::vector<uint32_t> cone;
  std::vector<uint32_t> orig_targets;
};

// Auxiliary-witness arithmetic-cut descriptor (OP_EQUIV_ART_CUT_AUX = 8).
struct ArtCutAuxHint {
  uint32_t w_lo = 0u;
  std::vector<uint32_t> lhs;
  std::vector<uint32_t> rhs;
  std::vector<uint32_t> cut_nodes;
  std::vector<uint32_t> cone;
  std::vector<uint32_t> aux_gates;    // 2 * n_aux local (r0, r1) pairs
  std::vector<uint32_t> aux_olits;    // 2 * w_lo local literals: R_L[w_lo] ++ R_R[w_lo]
  std::vector<uint32_t> orig_targets;
};

class Ceh2Writer {
 public:
  void add_strash(uint32_t stop_node) {
    push_record(OP_STRASH, {stop_node});
  }

  void add_equiv_sat(uint32_t target, uint32_t ref_lit, uint32_t flags,
                     const std::vector<uint32_t>& cone) {
    std::vector<uint32_t> pl;
    pl.reserve(4 + cone.size());
    pl.push_back(target);
    pl.push_back(ref_lit);
    pl.push_back(flags);
    pl.push_back(static_cast<uint32_t>(cone.size()));
    pl.insert(pl.end(), cone.begin(), cone.end());
    push_record(OP_EQUIV_SAT, pl);
  }

  void add_equiv_sim(uint32_t target, uint32_t ref_lit, uint32_t flags,
                     const std::vector<uint32_t>& cut_nodes,
                     const std::vector<uint32_t>& cone) {
    std::vector<uint32_t> pl;
    pl.reserve(5 + cut_nodes.size() + cone.size());
    pl.push_back(target);
    pl.push_back(ref_lit);
    pl.push_back(flags);
    pl.push_back(static_cast<uint32_t>(cut_nodes.size()));
    pl.push_back(static_cast<uint32_t>(cone.size()));
    pl.insert(pl.end(), cut_nodes.begin(), cut_nodes.end());
    pl.insert(pl.end(), cone.begin(), cone.end());
    push_record(OP_EQUIV_SIM, pl);
  }

  void add_equiv_art_cut(const ArtCutHint& h) {
    if (h.lhs.empty() || h.lhs.size() > kCecMaxArtWidth ||
        h.lhs.size() != h.rhs.size() || h.lhs.size() != h.orig_targets.size()) {
      throw std::runtime_error("invalid ArtCutHint dimensions");
    }
    std::vector<uint32_t> pl;
    pl.reserve(3 + 3 * h.lhs.size() + h.cut_nodes.size() + h.cone.size());
    pl.push_back(static_cast<uint32_t>(h.lhs.size()));
    pl.push_back(static_cast<uint32_t>(h.cut_nodes.size()));
    pl.push_back(static_cast<uint32_t>(h.cone.size()));
    pl.insert(pl.end(), h.lhs.begin(), h.lhs.end());
    pl.insert(pl.end(), h.rhs.begin(), h.rhs.end());
    pl.insert(pl.end(), h.cut_nodes.begin(), h.cut_nodes.end());
    pl.insert(pl.end(), h.cone.begin(), h.cone.end());
    pl.insert(pl.end(), h.orig_targets.begin(), h.orig_targets.end());
    push_record(OP_EQUIV_ART_CUT, pl);
  }

  void add_equiv_art_cut_aux(const ArtCutAuxHint& h) {
    const size_t w_hi = h.lhs.size();
    if (w_hi == 0u || w_hi + h.w_lo > kCecMaxArtWidth ||
        h.rhs.size() != w_hi || h.orig_targets.size() != w_hi ||
        (h.aux_gates.size() & 1u) != 0u ||
        h.aux_olits.size() != 2u * static_cast<size_t>(h.w_lo)) {
      throw std::runtime_error("invalid ArtCutAuxHint dimensions");
    }
    const uint32_t n_aux = static_cast<uint32_t>(h.aux_gates.size() / 2u);
    std::vector<uint32_t> pl;
    pl.reserve(5 + 3 * w_hi + 2 * h.w_lo + h.cut_nodes.size() + h.cone.size() +
               h.aux_gates.size());
    pl.push_back(h.w_lo);
    pl.push_back(static_cast<uint32_t>(w_hi));
    pl.push_back(static_cast<uint32_t>(h.cut_nodes.size()));
    pl.push_back(static_cast<uint32_t>(h.cone.size()));
    pl.push_back(n_aux);
    pl.insert(pl.end(), h.lhs.begin(), h.lhs.end());
    pl.insert(pl.end(), h.rhs.begin(), h.rhs.end());
    pl.insert(pl.end(), h.cut_nodes.begin(), h.cut_nodes.end());
    pl.insert(pl.end(), h.cone.begin(), h.cone.end());
    pl.insert(pl.end(), h.aux_gates.begin(), h.aux_gates.end());
    pl.insert(pl.end(), h.aux_olits.begin(), h.aux_olits.end());
    pl.insert(pl.end(), h.orig_targets.begin(), h.orig_targets.end());
    push_record(OP_EQUIV_ART_CUT_AUX, pl);
  }

  void add_output_sat(const std::vector<uint32_t>& cone) {
    std::vector<uint32_t> pl;
    pl.reserve(1 + cone.size());
    pl.push_back(static_cast<uint32_t>(cone.size()));
    pl.insert(pl.end(), cone.begin(), cone.end());
    push_record(OP_OUTPUT_SAT, pl);
  }

  void add_cex_pi(const std::vector<uint32_t>& words) {
    std::vector<uint32_t> pl;
    pl.reserve(1 + words.size());
    pl.push_back(static_cast<uint32_t>(words.size()));
    pl.insert(pl.end(), words.begin(), words.end());
    push_record(OP_CEX_PI, pl);
  }

  void add_re_strash(const std::vector<uint32_t>& nodes) {
    std::vector<uint32_t> pl;
    pl.reserve(1 + nodes.size());
    pl.push_back(static_cast<uint32_t>(nodes.size()));
    pl.insert(pl.end(), nodes.begin(), nodes.end());
    push_record(OP_RE_STRASH, pl);
  }

  void clear() {
    n_ops_ = 0;
    body_.clear();
  }

  uint32_t num_ops() const { return n_ops_; }

  std::vector<uint8_t> finish() const {
    std::vector<uint8_t> out;
    out.reserve(8 + body_.size());
    push_u32_le(out, kCeh2Magic);
    push_u32_le(out, n_ops_);
    out.insert(out.end(), body_.begin(), body_.end());
    return out;
  }

  void write_file(const std::string& path) const {
    const auto bytes = finish();
    std::ofstream ofs(path, std::ios::binary);
    if (!ofs) {
      throw std::runtime_error("cannot open hints output: " + path);
    }
    ofs.write(reinterpret_cast<const char*>(bytes.data()),
              static_cast<std::streamsize>(bytes.size()));
    if (!ofs) {
      throw std::runtime_error("write failed: " + path);
    }
  }

 private:
  uint32_t n_ops_ = 0;
  std::vector<uint8_t> body_;

  void push_record(uint32_t tag, const std::vector<uint32_t>& words) {
    ++n_ops_;
    push_u32_le(body_, tag);
    push_u32_le(body_, static_cast<uint32_t>(words.size() * 4u));
    for (uint32_t w : words) {
      push_u32_le(body_, w);
    }
  }
};

}  // namespace cec_tools
