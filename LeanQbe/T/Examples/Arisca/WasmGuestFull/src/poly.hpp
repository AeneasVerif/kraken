#pragma once

#include "safe_annotations.hpp"

#include <algorithm>
#include <array>
#include <cstddef>
#include <cstdint>
#include <new>
#include <optional>
#include <span>
#include <utility>
#include <vector>

#ifndef ARISCA_NARROW64_FASTPATH
#define ARISCA_NARROW64_FASTPATH 1
#endif

namespace arisca {

using VarId = int32_t;

[[nodiscard]] constexpr u128 coeff_mask(uint32_t w) noexcept {
  if (w >= 128U) {
    return ~u128{0};
  }
  if (w == 0U) {
    return u128{0};
  }
  return (u128{1} << w) - u128{1};
}

/// Coefficient ring `Z / 2^w Z` with native 64-bit fast-path when `w <= 64`.
struct CoeffRing {
  u128 mask{0};
  uint64_t mask64{0};
  bool narrow64{false};

  [[nodiscard]] static constexpr CoeffRing from_width(uint32_t w) noexcept {
    const u128 m = coeff_mask(w);
#if ARISCA_NARROW64_FASTPATH
    return CoeffRing{m, static_cast<uint64_t>(m), w <= 64U};
#else
    return CoeffRing{m, static_cast<uint64_t>(m), false};
#endif
  }

  [[nodiscard]] static constexpr CoeffRing from_mask(u128 m) noexcept {
#if ARISCA_NARROW64_FASTPATH
    return CoeffRing{m, static_cast<uint64_t>(m), static_cast<uint64_t>(m >> 64U) == 0ULL};
#else
    return CoeffRing{m, static_cast<uint64_t>(m), false};
#endif
  }

  [[nodiscard]] constexpr u128 trunc(u128 a) const noexcept {
    if (narrow64) {
      return static_cast<u128>(static_cast<uint64_t>(a) & mask64);
    }
    return a & mask;
  }

  [[nodiscard]] constexpr u128 add(u128 a, u128 b) const noexcept {
    if (narrow64) {
      return static_cast<u128>((static_cast<uint64_t>(a) + static_cast<uint64_t>(b)) & mask64);
    }
    return (a + b) & mask;
  }

  [[nodiscard]] constexpr u128 sub(u128 a, u128 b) const noexcept {
    if (narrow64) {
      return static_cast<u128>((static_cast<uint64_t>(a) - static_cast<uint64_t>(b)) & mask64);
    }
    return (a - b) & mask;
  }

  [[nodiscard]] constexpr u128 neg(u128 a) const noexcept {
    if (narrow64) {
      return static_cast<u128>((uint64_t{0} - static_cast<uint64_t>(a)) & mask64);
    }
    return ((~a) + u128{1}) & mask;
  }

  [[nodiscard]] constexpr u128 mul(u128 a, u128 b) const noexcept {
    if (narrow64) {
      return static_cast<u128>((static_cast<uint64_t>(a) * static_cast<uint64_t>(b)) & mask64);
    }
    if (b == u128{1}) {
      return a & mask;
    }
    if (b == mask) {
      return ((~a) + u128{1}) & mask;
    }
    return (a * b) & mask;
  }
};

[[nodiscard]] constexpr uint64_t sigbit(VarId v) noexcept {
  const uint32_t h = static_cast<uint32_t>(v) * 0x9E3779B1U;
  return uint64_t{1} << (h >> 26U);
}

inline constexpr std::size_t TERM_INLINE_CAP = 6;

[[nodiscard]] inline uint64_t hash_term_vars(std::span<const VarId> vs) noexcept {
  uint64_t h =
      0x9E3779B97F4A7C15ULL ^ (static_cast<uint64_t>(vs.size()) * 0xBF58476D1CE4E5B9ULL);
  for (VarId v : vs) {
    uint64_t x = static_cast<uint64_t>(static_cast<uint32_t>(v));
    x = (x ^ (x >> 16U)) * 0x85EBCA6B85EBCA6BULL;
    h ^= x + 0x9E3779B97F4A7C15ULL + (h << 6U) + (h >> 2U);
  }
  h ^= h >> 30U;
  h *= 0xBF58476D1CE4E5B9ULL;
  h ^= h >> 27U;
  h *= 0x94D049BB133111EBULL;
  return h ^ (h >> 31U);
}

/// Compact 32-byte multilinear monomial (inline up to degree 6, heap `std::vector` beyond).
class Term {
 public:
  Term() noexcept : deg_(0U) {}

  ~Term() noexcept {
    if (deg_ > TERM_INLINE_CAP) {
      data_.ext.~vector();
    }
  }

  Term(const Term& o) : deg_(o.deg_) {
    if (deg_ <= TERM_INLINE_CAP) {
      data_.inl = o.data_.inl;
    } else {
      ::new (&data_.ext) std::vector<VarId>(o.data_.ext);
    }
  }

  Term(Term&& o) noexcept : deg_(o.deg_) {
    if (deg_ <= TERM_INLINE_CAP) {
      data_.inl = o.data_.inl;
    } else {
      ::new (&data_.ext) std::vector<VarId>(std::move(o.data_.ext));
      o.data_.ext.~vector();
      o.deg_ = 0U;
      o.data_.inl = {};
    }
  }

  Term& operator=(const Term& o) {
    if (this == &o) {
      return *this;
    }
    if (deg_ > TERM_INLINE_CAP) {
      if (o.deg_ > TERM_INLINE_CAP) {
        data_.ext = o.data_.ext;
        deg_ = o.deg_;
        return *this;
      }
      data_.ext.~vector();
    }
    deg_ = o.deg_;
    if (deg_ <= TERM_INLINE_CAP) {
      data_.inl = o.data_.inl;
    } else {
      ::new (&data_.ext) std::vector<VarId>(o.data_.ext);
    }
    return *this;
  }

  Term& operator=(Term&& o) noexcept {
    if (this == &o) {
      return *this;
    }
    if (deg_ > TERM_INLINE_CAP) {
      data_.ext.~vector();
    }
    deg_ = o.deg_;
    if (deg_ <= TERM_INLINE_CAP) {
      data_.inl = o.data_.inl;
    } else {
      ::new (&data_.ext) std::vector<VarId>(std::move(o.data_.ext));
      o.data_.ext.~vector();
      o.deg_ = 0U;
      o.data_.inl = {};
    }
    return *this;
  }

  [[nodiscard]] static Term empty() noexcept { return Term{}; }

  [[nodiscard]] static Term single(VarId v) noexcept {
    Term t;
    t.deg_ = 1U;
    t.data_.inl[0] = v;
    return t;
  }

  [[nodiscard]] static Term from_sorted_dedup_span(std::span<const VarId> s);
  [[nodiscard]] static Term from_unsorted(std::vector<VarId> vars);

  [[nodiscard]] std::span<const VarId> vars() const noexcept ARISCA_LIFETIMEBOUND {
    if (deg_ <= TERM_INLINE_CAP) {
      return std::span<const VarId>{data_.inl}.first(static_cast<std::size_t>(deg_));
    }
    return std::span<const VarId>{data_.ext};
  }

  [[nodiscard]] std::size_t len() const noexcept { return static_cast<std::size_t>(deg_); }
  [[nodiscard]] bool is_empty() const noexcept { return deg_ == 0U; }

  [[nodiscard]] uint64_t sig() const noexcept {
    uint64_t g = 0;
    for (VarId v : vars()) {
      g |= sigbit(v);
    }
    return g;
  }

  [[nodiscard]] uint64_t hash() const noexcept { return hash_term_vars(vars()); }

  [[nodiscard]] bool contains(VarId v) const noexcept {
    const auto s = vars();
    return std::binary_search(s.begin(), s.end(), v);
  }

  [[nodiscard]] bool has_ha_vanish() const noexcept {
    const auto s = vars();
    if (s.size() < 2U) {
      return false;
    }
    for (std::size_t i = 1; i < s.size(); ++i) {
      if (s[i] >= 0) {
        return false;
      }
      if (static_cast<uint32_t>(s[i]) - static_cast<uint32_t>(s[i - 1]) == 1U) {
        return true;
      }
    }
    return false;
  }

  [[nodiscard]] std::optional<Term> remove_var(VarId v) const;
  [[nodiscard]] std::optional<std::pair<Term, uint64_t>> union_without(
      VarId skip_v,
      const Term& rhs) const;
  [[nodiscard]] std::optional<std::pair<Term, uint64_t>> mul(const Term& rhs) const;

  [[nodiscard]] bool operator==(const Term& other) const noexcept {
    const auto a = vars();
    const auto b = other.vars();
    return a.size() == b.size() && std::equal(a.begin(), a.end(), b.begin());
  }

  /// Graded-lexicographical order (smaller degree first, then lexicographical).
  [[nodiscard]] bool operator<(const Term& other) const noexcept {
    const auto a = vars();
    const auto b = other.vars();
    if (a.size() != b.size()) {
      return a.size() < b.size();
    }
    return std::lexicographical_compare(a.begin(), a.end(), b.begin(), b.end());
  }

 private:
  uint32_t deg_{0};
  union Storage {
    std::array<VarId, TERM_INLINE_CAP> inl;
    std::vector<VarId> ext;
    Storage() noexcept : inl{} {}
    ~Storage() noexcept {}
  } data_;
};

static_assert(sizeof(Term) <= 32, "Term should remain compact (<= 32 bytes)");

struct Mono {
  u128 coeff{0};
  Term term;
  uint64_t sig{0};
};

struct SizeLimitExceeded {
  std::size_t size{0};
  std::size_t limit{0};
};

/// Dense bijection mapping `VarId` (`v >= 0` or negative HalfAdder output `v < 0`) to `[0, size())`.
struct VarSpace {
  uint32_t n_pos{0};
  uint32_t n_neg{0};

  [[nodiscard]] constexpr std::size_t size() const noexcept {
    return static_cast<std::size_t>(n_pos) + static_cast<std::size_t>(n_neg);
  }

  [[nodiscard]] constexpr bool valid(VarId v) const noexcept {
    if (v >= 0) {
      return static_cast<uint32_t>(v) < n_pos;
    }
    const uint32_t ni = static_cast<uint32_t>(-(static_cast<int64_t>(v) + 1LL));
    return ni < n_neg;
  }

  [[nodiscard]] constexpr std::size_t index(VarId v) const noexcept {
    if (v >= 0) {
      return static_cast<std::size_t>(static_cast<uint32_t>(v));
    }
    return static_cast<std::size_t>(n_pos) +
           static_cast<std::size_t>(static_cast<uint32_t>(-(static_cast<int64_t>(v) + 1LL)));
  }

  [[nodiscard]] static VarSpace from_vars(std::span<const VarId> vars) noexcept {
    uint32_t max_pos = static_cast<uint32_t>(vars.size());
    uint32_t max_neg = 0U;
    for (VarId v : vars) {
      if (v >= 0) {
        const uint32_t p = static_cast<uint32_t>(v) + 1U;
        if (p > max_pos) {
          max_pos = p;
        }
      } else {
        const uint32_t ni = static_cast<uint32_t>(-(static_cast<int64_t>(v) + 1LL)) + 1U;
        if (ni > max_neg) {
          max_neg = ni;
        }
      }
    }
    return VarSpace{max_pos, max_neg};
  }
};

struct Polynomial {
  std::vector<Mono> terms;
  CoeffRing ring{};

  [[nodiscard]] static Polynomial zero(CoeffRing ring) noexcept { return Polynomial{{}, ring}; }
  [[nodiscard]] static Polynomial from_constant(u128 c, CoeffRing ring);
  [[nodiscard]] static Polynomial from_var(VarId v, u128 c, CoeffRing ring);
  [[nodiscard]] static Polynomial from_raw_monos(std::vector<Mono> items, CoeffRing ring);

  [[nodiscard]] std::size_t size() const noexcept { return terms.size(); }
  [[nodiscard]] bool is_zero() const noexcept { return terms.empty(); }

  [[nodiscard]] bool contains_var(VarId v) const noexcept;
  [[nodiscard]] std::vector<VarId> distinct_vars() const;

  [[nodiscard]] Polynomial add(const Polynomial& rhs) const;
  [[nodiscard]] Polynomial sub(const Polynomial& rhs) const;
  [[nodiscard]] Polynomial negated() const;
  [[nodiscard]] Polynomial scale(u128 k) const;
  [[nodiscard]] Polynomial mul(const Polynomial& rhs) const;

  void neg_var(VarId v);
  void neg_self();
};

/// Cache-friendly indexed active polynomial using an open-addressed backward-shift flat hash table
/// (`HashBucket`, 8 bytes/bucket, zero duplicate `Term` storage) and dense `VarSpace`-indexed
/// active `VarBucket`s (inline linear scan for tiny `<= 16`-var cone polynomials, `O(1)` flat
/// `var_to_bucket_` array once larger).
class IndexedPoly {
 public:
  [[nodiscard]] static IndexedPoly zero(CoeffRing ring, VarSpace vs);
  [[nodiscard]] static IndexedPoly from_polynomial(Polynomial p, VarSpace vs);

  void reset_from_polynomial(Polynomial p);

  [[nodiscard]] CoeffRing ring() const noexcept { return ring_; }
  [[nodiscard]] VarSpace var_space() const noexcept { return vs_; }
  [[nodiscard]] std::size_t len() const noexcept { return active_count_; }
  [[nodiscard]] std::size_t size() const noexcept { return active_count_; }
  [[nodiscard]] bool is_empty() const noexcept { return active_count_ == 0U; }
  [[nodiscard]] bool is_zero() const noexcept { return active_count_ == 0U; }

  [[nodiscard]] bool contains_var(VarId v) const noexcept;
  [[nodiscard]] std::size_t occ_count(VarId v) const noexcept;

  void insert_or_add(Term term, uint64_t sig, u128 coeff);

  [[nodiscard]] Expected<std::size_t, SizeLimitExceeded> probe_size(
      VarId v,
      const Polynomial& rhs,
      std::size_t limit) const;

  [[nodiscard]] std::size_t probe_neg_var_size(VarId v) const;

  void neg_var(VarId v);

  [[nodiscard]] Expected<void, SizeLimitExceeded> substitute_checked(
      VarId v,
      const Polynomial& rhs,
      std::optional<std::size_t> limit);

  [[nodiscard]] Polynomial to_polynomial() const;

 private:
  struct PolySlot {
    u128 coeff{0};
    Term term;
    uint64_t sig{0};
    uint64_t hash{0};
    uint32_t gen{0};
    bool occupied{false};
  };

  struct HashBucket {
    uint32_t sid{0xFFFFFFFFU};
    uint32_t h32{0};
  };

  struct SlotRef {
    uint32_t sid{0};
    uint32_t gen{0};
  };

  struct VarBucket {
    VarId key{0};
    std::size_t count{0};
    std::vector<SlotRef> sids;
  };

  static constexpr uint32_t kEmptyBucket = 0xFFFFFFFFU;
  static constexpr std::size_t kDenseVarThreshold = 16U;

  [[nodiscard]] std::optional<uint32_t> table_find(const Term& term, uint64_t h) const noexcept;
  void table_rehash(std::size_t new_cap);
  void table_insert_new(uint32_t sid, uint64_t h);
  void table_erase(const Term& term, uint64_t h) noexcept;

  [[nodiscard]] std::optional<std::size_t> find_var_bucket(VarId v) const noexcept;
  void materialize_var_index();
  [[nodiscard]] VarBucket& get_or_add_var_bucket(VarId v);
  [[nodiscard]] std::optional<VarBucket> take_var_bucket(VarId v);
  void restore_var_bucket(VarBucket bucket);

  void dec_var_count(VarId v);
  void add_var_slot(VarId v, uint32_t sid, uint32_t gen);

  CoeffRing ring_{};
  VarSpace vs_{};
  std::vector<PolySlot> slots_;
  std::vector<uint32_t> free_slots_;
  std::size_t active_count_{0};
  std::vector<HashBucket> table_;
  std::size_t table_mask_{0};
  std::vector<uint32_t> var_to_bucket_;
  std::vector<VarBucket> buckets_;
};

}  // namespace arisca
