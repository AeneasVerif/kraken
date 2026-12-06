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

/// Explicit 3-param 128-bit multiply avoiding compiler-rt 5-param `__multi3` ABI on wasm32.
inline void mul_u128_into(u128& out, const u128& a, const u128& b) noexcept {
  const uint64_t alo = static_cast<uint64_t>(a);
  const uint64_t ahi = static_cast<uint64_t>(a >> 64U);
  const uint64_t blo = static_cast<uint64_t>(b);
  const uint64_t bhi = static_cast<uint64_t>(b >> 64U);

  const uint64_t a0 = alo & 0xFFFFFFFFULL;
  const uint64_t a1 = alo >> 32U;
  const uint64_t b0 = blo & 0xFFFFFFFFULL;
  const uint64_t b1 = blo >> 32U;

  const uint64_t p00 = a0 * b0;
  const uint64_t p01 = a0 * b1;
  const uint64_t p10 = a1 * b0;
  const uint64_t p11 = a1 * b1;

  const uint64_t mid1 = (p00 >> 32U) + (p01 & 0xFFFFFFFFULL) + (p10 & 0xFFFFFFFFULL);
  const uint64_t lo = (p00 & 0xFFFFFFFFULL) | (mid1 << 32U);
  const uint64_t carry = (mid1 >> 32U) + (p01 >> 32U) + (p10 >> 32U);
  const uint64_t hi = p11 + carry + alo * bhi + ahi * blo;
  out = (static_cast<u128>(hi) << 64U) | static_cast<u128>(lo);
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

  [[nodiscard]] constexpr u128 trunc(const u128& a) const noexcept {
    if (narrow64) {
      return static_cast<u128>(static_cast<uint64_t>(a) & mask64);
    }
    return a & mask;
  }

  [[nodiscard]] constexpr u128 add(const u128& a, const u128& b) const noexcept {
    if (narrow64) {
      return static_cast<u128>((static_cast<uint64_t>(a) + static_cast<uint64_t>(b)) & mask64);
    }
    return (a + b) & mask;
  }

  [[nodiscard]] constexpr u128 sub(const u128& a, const u128& b) const noexcept {
    if (narrow64) {
      return static_cast<u128>((static_cast<uint64_t>(a) - static_cast<uint64_t>(b)) & mask64);
    }
    return (a - b) & mask;
  }

  [[nodiscard]] constexpr u128 neg(const u128& a) const noexcept {
    if (narrow64) {
      return static_cast<u128>((uint64_t{0} - static_cast<uint64_t>(a)) & mask64);
    }
    return ((~a) + u128{1}) & mask;
  }

  [[nodiscard]] u128 mul(const u128& a, const u128& b) const noexcept {
    if (narrow64) {
      return static_cast<u128>((static_cast<uint64_t>(a) * static_cast<uint64_t>(b)) & mask64);
    }
    if (b == u128{1}) {
      return a & mask;
    }
    if (b == mask) {
      return ((~a) + u128{1}) & mask;
    }
    u128 prod = 0;
    mul_u128_into(prod, a, b);
    return prod & mask;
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

  [[nodiscard]] static Polynomial zero(const CoeffRing& ring) noexcept {
    return Polynomial{{}, ring};
  }
  [[nodiscard]] static Polynomial from_constant(const u128& c, const CoeffRing& ring);
  [[nodiscard]] static Polynomial from_var(VarId v, const u128& c, const CoeffRing& ring);
  [[nodiscard]] static Polynomial from_raw_monos(std::vector<Mono> items, const CoeffRing& ring);

  [[nodiscard]] std::size_t size() const noexcept { return terms.size(); }
  [[nodiscard]] bool is_zero() const noexcept { return terms.empty(); }

  [[nodiscard]] bool contains_var(VarId v) const noexcept;
  [[nodiscard]] std::vector<VarId> distinct_vars() const;

  void neg_var(VarId v);
  void neg_self();
};

struct ProbeQuery {
  VarId v{0};
  const Polynomial* rhs{nullptr};
  std::size_t limit{0};
};

struct SubstQuery {
  VarId v{0};
  const Polynomial* rhs{nullptr};
  std::optional<std::size_t> limit;
  std::optional<std::size_t> prod_limit;
};

/// Cache-friendly indexed active polynomial using an open-addressed backward-shift flat hash table
/// (`HashBucket`, 8 bytes/bucket, zero duplicate `Term` storage), SoA `slot_coeffs_` + compact
/// `PolySlot` (no `u128` alignment padding), and compact inline-2 `VarBucket`s indexed by a
/// proportional open-addressed `var_ht_` table.
class IndexedPoly {
 public:
  IndexedPoly() noexcept = default;

  [[nodiscard]] static IndexedPoly zero(const CoeffRing& ring, VarSpace vs);
  [[nodiscard]] static IndexedPoly from_polynomial(Polynomial p, VarSpace vs);

  void reset_from_polynomial(Polynomial p);
  void copy_from(const IndexedPoly& src);

  [[nodiscard]] CoeffRing ring() const noexcept { return ring_; }
  [[nodiscard]] VarSpace var_space() const noexcept { return vs_; }
  [[nodiscard]] std::size_t len() const noexcept { return active_count_; }
  [[nodiscard]] std::size_t size() const noexcept { return active_count_; }
  [[nodiscard]] bool is_empty() const noexcept { return active_count_ == 0U; }
  [[nodiscard]] bool is_zero() const noexcept { return active_count_ == 0U; }

  [[nodiscard]] bool contains_var(VarId v) const noexcept;
  [[nodiscard]] std::size_t occ_count(VarId v) const noexcept;

  void insert_or_add(Term term, uint64_t sig, const u128& coeff);

  [[nodiscard]] Expected<std::size_t, SizeLimitExceeded> probe_size(const ProbeQuery& q) const;

  [[nodiscard]] std::size_t probe_neg_var_size(VarId v) const;

  void neg_var(VarId v);

  [[nodiscard]] Expected<void, SizeLimitExceeded> substitute_checked(const SubstQuery& q);

  [[nodiscard]] Polynomial to_polynomial() const;

 private:
  struct PolySlot {
    static constexpr uint32_t kOccBit = 0x80000000U;
    static constexpr uint32_t kGenMask = 0x7FFFFFFFU;

    uint64_t hash{0};
    uint32_t gen_occ{0};
    Term term;

    [[nodiscard]] bool occupied() const noexcept { return (gen_occ & kOccBit) != 0U; }
    [[nodiscard]] uint32_t gen() const noexcept { return gen_occ & kGenMask; }
    void set_occupied(uint32_t g) noexcept { gen_occ = kOccBit | (g & kGenMask); }
    void clear_occupied() noexcept { gen_occ = (gen_occ + 1U) & kGenMask; }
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
    static constexpr uint32_t kInlineCap = 2U;
    static constexpr uint32_t kExtTag = 0xFFFFFFFFU;

    VarId key{0};
    uint32_t count{0};
    uint32_t inl_len{0};
    union Storage {
      std::array<SlotRef, kInlineCap> inl;
      std::vector<SlotRef> ext;
      Storage() noexcept : inl{} {}
      ~Storage() noexcept {}
    } data_;

    VarBucket() noexcept = default;
    explicit VarBucket(VarId k) noexcept : key(k), count(0U), inl_len(0U) {}
    ~VarBucket() noexcept {
      if (inl_len == kExtTag) {
        data_.ext.~vector();
      }
    }
    VarBucket(const VarBucket& o) : key(o.key), count(o.count), inl_len(o.inl_len) {
      if (inl_len <= kInlineCap) {
        data_.inl = o.data_.inl;
      } else {
        ::new (&data_.ext) std::vector<SlotRef>(o.data_.ext);
      }
    }
    VarBucket(VarBucket&& o) noexcept : key(o.key), count(o.count), inl_len(o.inl_len) {
      if (inl_len <= kInlineCap) {
        data_.inl = o.data_.inl;
      } else {
        ::new (&data_.ext) std::vector<SlotRef>(std::move(o.data_.ext));
        o.data_.ext.~vector();
        o.inl_len = 0U;
        o.data_.inl = {};
      }
    }
    VarBucket& operator=(const VarBucket& o) {
      if (this == &o) {
        return *this;
      }
      if (inl_len == kExtTag) {
        if (o.inl_len == kExtTag) {
          data_.ext = o.data_.ext;
          key = o.key;
          count = o.count;
          return *this;
        }
        data_.ext.~vector();
      }
      key = o.key;
      count = o.count;
      inl_len = o.inl_len;
      if (inl_len <= kInlineCap) {
        data_.inl = o.data_.inl;
      } else {
        ::new (&data_.ext) std::vector<SlotRef>(o.data_.ext);
      }
      return *this;
    }
    VarBucket& operator=(VarBucket&& o) noexcept {
      if (this == &o) {
        return *this;
      }
      if (inl_len == kExtTag) {
        data_.ext.~vector();
      }
      key = o.key;
      count = o.count;
      inl_len = o.inl_len;
      if (inl_len <= kInlineCap) {
        data_.inl = o.data_.inl;
      } else {
        ::new (&data_.ext) std::vector<SlotRef>(std::move(o.data_.ext));
        o.data_.ext.~vector();
        o.inl_len = 0U;
        o.data_.inl = {};
      }
      return *this;
    }

    [[nodiscard]] std::span<const SlotRef> refs() const noexcept ARISCA_LIFETIMEBOUND {
      if (inl_len <= kInlineCap) {
        return std::span<const SlotRef>{data_.inl}.first(static_cast<std::size_t>(inl_len));
      }
      return std::span<const SlotRef>{data_.ext};
    }

    void push_ref(SlotRef r) {
      if (inl_len < kInlineCap) {
        data_.inl[inl_len++] = r;
        return;
      }
      if (inl_len == kInlineCap) {
        std::vector<SlotRef> v;
        v.reserve(4U);
        for (uint32_t i = 0U; i < kInlineCap; ++i) {
          v.push_back(data_.inl[i]);
        }
        v.push_back(r);
        inl_len = kExtTag;
        ::new (&data_.ext) std::vector<SlotRef>(std::move(v));
        return;
      }
      data_.ext.push_back(r);
    }

    template <typename Pred>
    void prune_if_oversized(std::size_t max_len, Pred&& is_live) {
      if (inl_len != kExtTag || data_.ext.size() <= max_len) {
        return;
      }
      std::erase_if(data_.ext, [&](const SlotRef& r) { return !is_live(r); });
      if (data_.ext.size() <= kInlineCap) {
        std::array<SlotRef, kInlineCap> tmp{};
        const uint32_t n = static_cast<uint32_t>(data_.ext.size());
        for (uint32_t i = 0U; i < n; ++i) {
          tmp[i] = data_.ext[i];
        }
        data_.ext.~vector();
        inl_len = n;
        data_.inl = tmp;
      }
    }
  };

  static constexpr uint32_t kEmptyBucket = 0xFFFFFFFFU;
  static constexpr std::size_t kDenseVarThreshold = 16U;

  [[nodiscard]] static constexpr uint32_t hash_var(VarId v) noexcept {
    uint32_t x = static_cast<uint32_t>(v);
    x ^= x >> 16U;
    x *= 0x85EBCA6BU;
    x ^= x >> 13U;
    x *= 0xC2B2AE35U;
    return x ^ (x >> 16U);
  }

  [[nodiscard]] std::optional<uint32_t> table_find(const Term& term, uint64_t h) const noexcept;
  void table_rehash(std::size_t new_cap);
  void table_insert_new(uint32_t sid, uint64_t h);
  void table_erase(const Term& term, uint64_t h) noexcept;

  [[nodiscard]] std::optional<std::size_t> find_var_bucket(VarId v) const noexcept;
  void var_ht_rehash(std::size_t new_cap);
  void var_ht_insert(VarId v, uint32_t bi);
  void var_ht_erase(VarId v) noexcept;
  void var_ht_update(VarId v, uint32_t new_bi) noexcept;
  [[nodiscard]] VarBucket& get_or_add_var_bucket(VarId v);
  [[nodiscard]] std::optional<VarBucket> take_var_bucket(VarId v);
  void restore_var_bucket(VarBucket bucket);

  void dec_var_count(VarId v);
  void add_var_slot(VarId v, uint32_t sid, uint32_t gen);
  void shrink_if_sparse();

  struct TakenMono {
    u128 coeff{0};
    Term term;
  };

  struct ProbeMono {
    u128 coeff{0};
    uint64_t hash{0};
    Term term;
  };

  [[nodiscard]] bool try_add_existing_slot(uint32_t sid, const u128& coeff);
  void insert_new_slot(Term term, uint64_t h, const u128& coeff);
  [[nodiscard]] std::vector<TakenMono> collect_taken_var_terms(
      VarId v,
      const VarBucket& bucket);
  static void insert_subst_products(
      IndexedPoly& poly,
      const CoeffRing& ring,
      VarId v,
      std::span<const TakenMono> taken_v,
      std::span<const Mono> rhs_terms);

  void collect_probe_prods(
      const VarBucket& bucket,
      VarId v,
      const Polynomial& rhs,
      std::vector<ProbeMono>& prods) const;
  static std::size_t dedup_probe_prods(
      const CoeffRing& ring,
      std::vector<ProbeMono>& prods,
      std::vector<uint32_t>& ht);
  [[nodiscard]] std::size_t count_probe_new_len(
      std::size_t cnt,
      std::span<const ProbeMono> prods,
      std::size_t uniq_len) const;

  struct ProbeScratch {
    std::vector<uint32_t> ht;
    ProbeScratch() = default;
    ProbeScratch(const ProbeScratch&) noexcept {}
    ProbeScratch& operator=(const ProbeScratch&) noexcept { return *this; }
    ProbeScratch(ProbeScratch&&) noexcept = default;
    ProbeScratch& operator=(ProbeScratch&&) noexcept = default;
  };

  CoeffRing ring_{};
  VarSpace vs_{};
  std::vector<u128> slot_coeffs_;
  std::vector<PolySlot> slots_;
  std::vector<uint32_t> free_slots_;
  std::size_t active_count_{0};
  std::vector<HashBucket> table_;
  std::size_t table_mask_{0};
  std::vector<uint32_t> var_ht_;
  std::size_t var_ht_mask_{0};
  std::vector<VarBucket> buckets_;
  mutable ProbeScratch probe_scratch_;
};

}  // namespace arisca
