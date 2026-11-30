#include "cec_linked.hpp"

#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <filesystem>
#include <fstream>
#include <string>
#include <vector>

namespace fs = std::filesystem;
using tqbe::Mem;
using tqbe::bits;

namespace {

constexpr uint64_t kRetReject = 0ULL;
constexpr uint64_t kRetSat = 10ULL;
constexpr uint64_t kRetAccept = 20ULL;
constexpr uint64_t kOffKittenOk = 224ULL;
constexpr uint32_t kCec2Magic = 0x32434543u;
constexpr uint32_t kCeh2Magic = 0x32484543u;

struct ExactBuf {
  uint8_t* ptr = nullptr;
  size_t len = 0;

  explicit ExactBuf(const std::vector<uint8_t>& v) : len(v.size()) {
    ptr = new uint8_t[len ? len : 1];
    if (len) std::memcpy(ptr, v.data(), len);
  }
  explicit ExactBuf(size_t n, uint8_t fill = 0xA5) : len(n) {
    ptr = new uint8_t[n ? n : 1];
    if (n) std::memset(ptr, fill, n);
  }
  ~ExactBuf() { delete[] ptr; }
  ExactBuf(const ExactBuf&) = delete;
  ExactBuf& operator=(const ExactBuf&) = delete;

  uint64_t addr() const { return static_cast<uint64_t>(reinterpret_cast<uintptr_t>(ptr)); }
};

std::vector<uint8_t> read_file(const fs::path& p) {
  std::ifstream ifs(p, std::ios::binary);
  if (!ifs) {
    std::fprintf(stderr, "FAIL: missing file %s\n", p.c_str());
    std::exit(1);
  }
  return std::vector<uint8_t>(std::istreambuf_iterator<char>(ifs), {});
}

void write_u32_le(std::vector<uint8_t>& buf, size_t off, uint32_t v) {
  buf[off + 0] = static_cast<uint8_t>(v & 0xFFu);
  buf[off + 1] = static_cast<uint8_t>((v >> 8) & 0xFFu);
  buf[off + 2] = static_cast<uint8_t>((v >> 16) & 0xFFu);
  buf[off + 3] = static_cast<uint8_t>((v >> 24) & 0xFFu);
}

uint32_t read_u32_le(const std::vector<uint8_t>& buf, size_t off) {
  return static_cast<uint32_t>(buf[off + 0]) |
         (static_cast<uint32_t>(buf[off + 1]) << 8) |
         (static_cast<uint32_t>(buf[off + 2]) << 16) |
         (static_cast<uint32_t>(buf[off + 3]) << 24);
}

void push_u32_le(std::vector<uint8_t>& buf, uint32_t v) {
  size_t off = buf.size();
  buf.resize(off + 4);
  write_u32_le(buf, off, v);
}

uint64_t run_check(const std::vector<uint8_t>& prob,
                   const std::vector<uint8_t>& hints,
                   size_t work_cap,
                   int expect_kitten = -1) {
  Mem mem;
  ExactBuf pb(prob);
  ExactBuf hb(hints);
  ExactBuf wb(work_cap, 0xA5);
  if ((wb.addr() & 7ULL) != 0ULL) {
    std::fprintf(stderr, "FAIL: unaligned work alloc\n");
    std::exit(1);
  }
  uint64_t h_addr = hints.empty() ? 0ULL : hb.addr();
  if (expect_kitten >= 0) {
    uint64_t ctx = cec_init_ctx(mem, bits<64>(wb.addr()), bits<64>(work_cap),
                                bits<64>(pb.addr()), bits<64>(prob.size()),
                                bits<64>(h_addr), bits<64>(hints.size())).word(0);
    if (ctx != wb.addr()) {
      std::fprintf(stderr, "FAIL: cec_init_ctx failed (work_cap=%zu)\n", work_cap);
      std::exit(1);
    }
    uint32_t kok = tqbe::load<bits<32>>(mem, bits<64>(ctx + kOffKittenOk)).word(0);
    if (kok != static_cast<uint32_t>(expect_kitten)) {
      std::fprintf(stderr, "FAIL: expected kitten_ok=%d, got %u (work_cap=%zu)\n",
                   expect_kitten, kok, work_cap);
      std::exit(1);
    }
    uint64_t r_ctx = cec_run_ctx(mem, bits<64>(ctx)).word(0);
    std::memset(wb.ptr, 0x5A, work_cap);
    uint64_t r_bytes = cec_check_bytes(mem, bits<64>(pb.addr()), bits<64>(prob.size()),
                                       bits<64>(h_addr), bits<64>(hints.size()),
                                       bits<64>(wb.addr()), bits<64>(work_cap)).word(0);
    if (r_ctx != r_bytes) {
      std::fprintf(stderr, "FAIL: cec_run_ctx (%llu) != cec_check_bytes (%llu)\n",
                   (unsigned long long)r_ctx, (unsigned long long)r_bytes);
      std::exit(1);
    }
    if (!prob.empty() && std::memcmp(pb.ptr, prob.data(), prob.size()) != 0) {
      std::fprintf(stderr, "FAIL: prob buffer mutated!\n");
      std::exit(1);
    }
    if (!hints.empty() && std::memcmp(hb.ptr, hints.data(), hints.size()) != 0) {
      std::fprintf(stderr, "FAIL: hints buffer mutated!\n");
      std::exit(1);
    }
    return r_bytes;
  }
  uint64_t r = cec_check_bytes(mem, bits<64>(pb.addr()), bits<64>(prob.size()),
                               bits<64>(h_addr), bits<64>(hints.size()),
                               bits<64>(wb.addr()), bits<64>(work_cap)).word(0);
  if (!prob.empty() && std::memcmp(pb.ptr, prob.data(), prob.size()) != 0) {
    std::fprintf(stderr, "FAIL: prob buffer mutated!\n");
    std::exit(1);
  }
  if (!hints.empty() && std::memcmp(hb.ptr, hints.data(), hints.size()) != 0) {
    std::fprintf(stderr, "FAIL: hints buffer mutated!\n");
    std::exit(1);
  }
  return r;
}

void check_case(const fs::path& dir, const char* name, size_t work_cap,
                uint64_t expected, int expect_kitten = -1, bool force_empty_hints = false) {
  auto prob = read_file(dir / (std::string(name) + ".prob"));
  std::vector<uint8_t> hints = force_empty_hints
      ? std::vector<uint8_t>{}
      : read_file(dir / (std::string(name) + ".hints"));
  uint64_t got = run_check(prob, hints, work_cap, expect_kitten);
  if (got != expected) {
    std::fprintf(stderr, "FAIL [%s work=%zu empty=%d]: got=%llu expected=%llu\n",
                 name, work_cap, (int)force_empty_hints,
                 (unsigned long long)got, (unsigned long long)expected);
    std::exit(1);
  }
  std::string tag = std::string(name) + (force_empty_hints ? " [empty]" : "");
  std::printf("PASS %-32s work=%7zu kitten=%2d -> ret=%llu\n",
              tag.c_str(), work_cap, expect_kitten, (unsigned long long)got);
}

std::vector<uint8_t> make_cex_hints(const std::vector<uint32_t>& words) {
  std::vector<uint8_t> h;
  push_u32_le(h, kCeh2Magic);
  push_u32_le(h, 1u);
  push_u32_le(h, 5u);
  push_u32_le(h, static_cast<uint32_t>(4u * (1u + words.size())));
  push_u32_le(h, static_cast<uint32_t>(words.size()));
  for (uint32_t w : words) push_u32_le(h, w);
  return h;
}

void expect_zero(const char* tag, const std::vector<uint8_t>& prob,
                 const std::vector<uint8_t>& hints, size_t work_cap = 1 << 20) {
  uint64_t r = run_check(prob, hints, work_cap);
  if (r != kRetReject) {
    std::fprintf(stderr, "FAIL [neg %s]: expected 0, got %llu\n", tag, (unsigned long long)r);
    std::exit(1);
  }
}

void run_negative_and_fuzz(const fs::path& dir) {
  const auto eq_prob = read_file(dir / "adder_eq_8_fraig.prob");
  const auto eq_hints = read_file(dir / "adder_eq_8_fraig.hints");
  const auto bug_prob = read_file(dir / "adder_bug_8_fraig.prob");
  const auto mul_bug_prob = read_file(dir / "mul_bug_4_fraig.prob");
  size_t neg_checks = 0;

  // 1. Pointer, alignment, and capacity guards
  {
    Mem mem;
    ExactBuf pb(eq_prob), hb(eq_hints), wb(1 << 20);
    if (cec_check_bytes(mem, bits<64>(0), bits<64>(eq_prob.size()), bits<64>(0), bits<64>(0),
                        bits<64>(wb.addr()), bits<64>(wb.len)).word(0) != 0ULL) std::exit(1);
    if (cec_check_bytes(mem, bits<64>(pb.addr()), bits<64>(eq_prob.size()), bits<64>(0), bits<64>(0),
                        bits<64>(0), bits<64>(wb.len)).word(0) != 0ULL) std::exit(1);
    for (uint64_t off : {1ULL, 3ULL, 4ULL}) {
      if (cec_check_bytes(mem, bits<64>(pb.addr()), bits<64>(eq_prob.size()), bits<64>(0), bits<64>(0),
                          bits<64>(wb.addr() + off), bits<64>(wb.len - off)).word(0) != 0ULL) std::exit(1);
    }
    if (cec_check_bytes(mem, bits<64>(pb.addr()), bits<64>(eq_prob.size()), bits<64>(0),
                        bits<64>(8), bits<64>(wb.addr()), bits<64>(wb.len)).word(0) != 0ULL) std::exit(1);
    // Non-null empty hints buffer must still succeed cleanly
    if (cec_check_bytes(mem, bits<64>(pb.addr()), bits<64>(eq_prob.size()), bits<64>(hb.addr()),
                        bits<64>(0), bits<64>(wb.addr()), bits<64>(wb.len)).word(0) != kRetAccept) std::exit(1);
    for (size_t cap : {size_t(0), size_t(1), size_t(239), size_t(240), size_t(256), size_t(1024)}) {
      ExactBuf tiny(cap);
      if (cec_check_bytes(mem, bits<64>(pb.addr()), bits<64>(eq_prob.size()), bits<64>(0),
                          bits<64>(0), bits<64>(tiny.addr()), bits<64>(cap)).word(0) != 0ULL) std::exit(1);
    }
    neg_checks += 12;
  }

  // 2. Malformed CEC2 problem tests
  expect_zero("empty_prob", {}, {});
  for (size_t k = 0; k <= 32 && k < eq_prob.size(); ++k) {
    expect_zero("trunc_prob", std::vector<uint8_t>(eq_prob.begin(), eq_prob.begin() + k), {});
    ++neg_checks;
  }
  expect_zero("prob_drop_1", std::vector<uint8_t>(eq_prob.begin(), eq_prob.end() - 1), {});
  {
    auto p = eq_prob; p.push_back(0); expect_zero("prob_trailing_1", p, {});
    p = eq_prob; write_u32_le(p, 0, kCec2Magic ^ 1u); expect_zero("prob_bad_magic", p, {});
    p = eq_prob; write_u32_le(p, 4, 1u); expect_zero("prob_ver1", p, {});
    p = eq_prob; write_u32_le(p, 4, 3u); expect_zero("prob_ver3", p, {});
    p = eq_prob; write_u32_le(p, 8, 0x04000000u); expect_zero("prob_npi_oob", p, {});
    p = eq_prob; write_u32_le(p, 12, 0x04000000u); expect_zero("prob_ngates_oob", p, {});
    p = eq_prob; write_u32_le(p, 16, 0u); expect_zero("prob_nout_0", p, {});
    p = eq_prob; write_u32_le(p, 16, 65537u); expect_zero("prob_nout_oob", p, {});
    // Cyclic/forward gate ref in gate 0 (nd = n_pi + 1 = 18 -> lit = 36)
    p = eq_prob; write_u32_le(p, 20, 36u); expect_zero("prob_non_topo_gate", p, {});
    // Out-of-bounds output literal
    p = eq_prob; write_u32_le(p, p.size() - 4, 0x10000u); expect_zero("prob_bad_out_lit", p, {});
    neg_checks += 10;
  }

  // 3. Malformed CEH2 hints & lying oracle tests
  for (size_t k = 1; k < eq_hints.size() && k < 64; ++k) {
    expect_zero("trunc_hints", eq_prob, std::vector<uint8_t>(eq_hints.begin(), eq_hints.begin() + k));
    ++neg_checks;
  }
  {
    auto h = eq_hints; h.push_back(0); expect_zero("hints_trailing", eq_prob, h);
    h = eq_hints; write_u32_le(h, 0, kCeh2Magic ^ 1u); expect_zero("hints_bad_magic", eq_prob, h);
    uint32_t n_ops = read_u32_le(eq_hints, 4);
    h = eq_hints; write_u32_le(h, 4, n_ops + 1u); expect_zero("hints_nops_hi", eq_prob, h);
    h = eq_hints; write_u32_le(h, 4, n_ops - 1u); expect_zero("hints_nops_lo", eq_prob, h);
    h = eq_hints; write_u32_le(h, 8, 3u); expect_zero("hints_op_art_cut", eq_prob, h);
    h = eq_hints; write_u32_le(h, 8, 99u); expect_zero("hints_op_unknown", eq_prob, h);
    h = eq_hints; write_u32_le(h, 12, 8u); expect_zero("hints_strash_len", eq_prob, h);
    h = eq_hints; write_u32_le(h, 16, 100000u); expect_zero("hints_strash_oob", eq_prob, h);
    // Duplicate OUTPUT_SAT
    std::vector<uint8_t> dup;
    push_u32_le(dup, kCeh2Magic); push_u32_le(dup, 3u);
    push_u32_le(dup, 1u); push_u32_le(dup, 4u); push_u32_le(dup, 18u + 196u);
    push_u32_le(dup, 4u); push_u32_le(dup, 4u); push_u32_le(dup, 0u);
    push_u32_le(dup, 4u); push_u32_le(dup, 4u); push_u32_le(dup, 0u);
    expect_zero("hints_dup_output", eq_prob, dup);
    // Wrong CEX_PI on equiv and on broken (all-0 PI)
    expect_zero("cex_on_equiv", eq_prob, make_cex_hints({0u}));
    expect_zero("bad_cex_on_bug", bug_prob, make_cex_hints({0u}));
    // Malformed CEX_PI n_words mismatch
    auto bad_cex = make_cex_hints({0u});
    write_u32_le(bad_cex, 16, 999u);
    expect_zero("cex_nwords_mismatch", bug_prob, bad_cex);
    // Bogus EQUIV_SAT (invalid flags=2, non-increasing cone, lying ref_lit ^ 1)
    std::vector<uint8_t> eqv;
    push_u32_le(eqv, kCeh2Magic); push_u32_le(eqv, 2u);
    push_u32_le(eqv, 1u); push_u32_le(eqv, 4u); push_u32_le(eqv, 25u);
    push_u32_le(eqv, 2u); push_u32_le(eqv, 20u);
    push_u32_le(eqv, 20u); push_u32_le(eqv, 4u); push_u32_le(eqv, 2u); push_u32_le(eqv, 1u); push_u32_le(eqv, 19u);
    expect_zero("equiv_bad_flags", eq_prob, eqv);
    write_u32_le(eqv, 36, 0u); write_u32_le(eqv, 40, 2u); push_u32_le(eqv, 19u);
    write_u32_le(eqv, 24, 24u);
    expect_zero("equiv_noninc_cone", eq_prob, eqv);
    // Lying EQUIV_SAT: claim gate 18 == ref_lit 2 ^ 1 (actually inverted!)
    std::vector<uint8_t> lie;
    push_u32_le(lie, kCeh2Magic); push_u32_le(lie, 3u);
    push_u32_le(lie, 1u); push_u32_le(lie, 4u); push_u32_le(lie, 19u);
    push_u32_le(lie, 2u); push_u32_le(lie, 20u);
    push_u32_le(lie, 18u); push_u32_le(lie, 3u); push_u32_le(lie, 0u); push_u32_le(lie, 1u); push_u32_le(lie, 18u);
    push_u32_le(lie, 4u); push_u32_le(lie, 4u); push_u32_le(lie, 0u);
    expect_zero("equiv_lying_ref", eq_prob, lie);
    neg_checks += 15;
  }

  // 4. Deterministic PRNG fuzzing (500 mutated cases: 0 false 20s, 0 ASan/UBSan errors)
  uint64_t rng = 0x9E3779B97F4A7C15ULL;
  auto next_rng = [&]() -> uint64_t {
    rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17; return rng;
  };
  for (int it = 0; it < 500; ++it) {
    const bool use_mul = (it & 1) != 0;
    const auto& base_p = (it < 250) ? (use_mul ? mul_bug_prob : bug_prob) : eq_prob;
    auto p = base_p;
    std::vector<uint8_t> h = (it < 250) ? std::vector<uint8_t>{} : eq_hints;
    uint64_t mode = next_rng() % 5ULL;
    if (it < 250) {
      // Mutate hints (or build random CEH2 stream) against genuinely non-equiv miter -> MUST NEVER return 20!
      size_t hlen = (next_rng() % 96ULL) + 1ULL;
      h.resize(hlen);
      for (size_t i = 0; i < hlen; ++i) h[i] = static_cast<uint8_t>(next_rng() & 0xFFULL);
      if ((next_rng() & 1ULL) == 0ULL && hlen >= 8) {
        write_u32_le(h, 0, kCeh2Magic);
        write_u32_le(h, 4, static_cast<uint32_t>(next_rng() % 5ULL));
      }
      uint64_t r = run_check(base_p, h, 1 << 20);
      if (r == kRetAccept || (r != kRetReject && r != kRetSat)) {
        std::fprintf(stderr, "FAIL [fuzz non-equiv %d]: got=%llu\n", it, (unsigned long long)r);
        std::exit(1);
      }
    } else {
      if (mode == 0 && p.size() > 8) {
        p.resize(next_rng() % p.size());
      } else if (mode == 1) {
        p.push_back(static_cast<uint8_t>(next_rng() & 0xFFu));
      } else if (mode == 2 && !p.empty()) {
        p[next_rng() % p.size()] ^= static_cast<uint8_t>(1u << (next_rng() & 7u));
      } else if (mode == 3 && !h.empty()) {
        h.resize(1 + (next_rng() % h.size()));
      } else if (!h.empty()) {
        h[next_rng() % h.size()] ^= static_cast<uint8_t>(1u << (next_rng() & 7u));
      }
      uint64_t r = run_check(p, h, 1 << 20);
      if (r != kRetReject && r != kRetSat && r != kRetAccept) {
        std::fprintf(stderr, "FAIL [fuzz corrupt %d]: invalid return %llu\n", it, (unsigned long long)r);
        std::exit(1);
      }
      if ((mode == 0 || mode == 1) && r == kRetAccept) {
        std::fprintf(stderr, "FAIL [fuzz trunc/ext prob %d]: returned 20!\n", it);
        std::exit(1);
      }
    }
    ++neg_checks;
  }
  std::printf("PASS negative & fuzzing suite (%zu checks, 0 false 20s, 0 ASan/UBSan errors)\n",
              neg_checks);
}

}  // namespace

int main(int argc, char** argv) {
  if (argc < 2) {
    std::fprintf(stderr, "usage: %s <cases_dir>\n", argv[0]);
    return 2;
  }
  fs::path dir(argv[1]);
  constexpr size_t kBigWork = 4u * 1024u * 1024u;
  constexpr size_t kSmallWork = 400u * 1024u;
  constexpr size_t kMul6SmallWork = 460u * 1024u;

  // 1. Equivalent 8-bit & 16-bit ripple vs CLA adders (Tier 1 Kitten + Tier 2 Kissat)
  check_case(dir, "adder_eq_8_fraig",  kBigWork,       kRetAccept, 1);
  check_case(dir, "adder_eq_8_fraig",  kSmallWork,     kRetAccept, 0);
  check_case(dir, "adder_eq_8_flags1", kBigWork,       kRetAccept, 1);
  check_case(dir, "adder_eq_8_flags1", kSmallWork,     kRetAccept, 0);
  check_case(dir, "adder_eq_16_fraig", kBigWork,       kRetAccept, 1);
  check_case(dir, "adder_eq_16_fraig", kSmallWork,     kRetAccept, 0);
  check_case(dir, "adder_eq_16_mono",  kBigWork,       kRetAccept, 1);
  check_case(dir, "adder_eq_16_mono",  kSmallWork,     kRetAccept, 0);
  check_case(dir, "adder_eq_16_fraig", kBigWork,       kRetAccept, 1, /*empty=*/true);
  check_case(dir, "adder_eq_16_fraig", kSmallWork,     kRetAccept, 0, /*empty=*/true);

  // 2. Equivalent 4x4 & 6x6 multipliers + BV identities + AIGER pairs
  check_case(dir, "mul_eq_4_fraig",    kBigWork,       kRetAccept, 1);
  check_case(dir, "mul_eq_4_fraig",    kSmallWork,     kRetAccept, 0);
  check_case(dir, "mul_eq_4_fraig",    kBigWork,       kRetAccept, 1, /*empty=*/true);
  check_case(dir, "mul_eq_6_fraig",    kBigWork,       kRetAccept, 1);
  check_case(dir, "mul_eq_6_fraig",    kMul6SmallWork, kRetAccept, 0);
  check_case(dir, "mul_eq_6_mono",     kBigWork,       kRetAccept, 1);
  check_case(dir, "bv_add_assoc_8",    kBigWork,       kRetAccept, 1);
  check_case(dir, "bv_mul_comm_4",     kBigWork,       kRetAccept, 1);
  check_case(dir, "bv_dist_xor_16",    kBigWork,       kRetAccept, 1);
  check_case(dir, "aag_pair_adder8",   kBigWork,       kRetAccept, 1);
  check_case(dir, "aig_pair_mul4",     kBigWork,       kRetAccept, 1);

  // 3. Broken / non-equivalent adders & multipliers (OP_CEX_PI -> ret=10, empty -> ret=0)
  check_case(dir, "adder_bug_8_fraig",       kBigWork,   kRetSat,    1);
  check_case(dir, "adder_bug_16_fraig",      kBigWork,   kRetSat,    1);
  check_case(dir, "adder_rare_bug_16_fraig", kBigWork,   kRetSat,    1);
  check_case(dir, "mul_bug_4_fraig",         kBigWork,   kRetSat,    1);
  check_case(dir, "mul_bug_6_fraig",         kBigWork,   kRetSat,    1);
  check_case(dir, "aig_pair_bug",            kBigWork,   kRetSat,    1);
  check_case(dir, "adder_bug_8_fraig",       kSmallWork, kRetReject, 0, /*empty=*/true);
  check_case(dir, "mul_bug_4_fraig",         kSmallWork, kRetReject, 0, /*empty=*/true);

  // 4 & 5. Negative protocol, alignment, bounds, and fuzzing checks
  run_negative_and_fuzz(dir);

  std::printf("== test/cec/smoke_driver: ALL PASSED ==\n");
  return 0;
}
