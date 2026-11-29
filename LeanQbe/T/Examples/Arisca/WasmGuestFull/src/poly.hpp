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

[[nodiscard]] constexpr u128 c_add(u128 a, u128 b, u128 mask) noexcept {
  return (a + b) & mask;
}

[[nodiscard]] constexpr u128 c_sub(u128 a, u128 b, u128 mask) noexcept {
  return (a - b) & mask;
}

[[nodiscard]] constexpr u128 c_neg(u128 a, u128 mask) noexcept {
  return ((~a) + u128{1}) & mask;
}

[[nodiscard]] constexpr u128 c_mul(u128 a, u128 b, u128 mask) noexcept {
  return (a * b) & mask;
}

[[nodiscard]] constexpr u128 c_from_i64(int64_t v, u128 mask) noexcept {
  return static_cast<u128>(static_cast<i128>(v)) & mask;
}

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

/// Flat O(1) `VarId` set backed by two dense `std::vector<uint8_t>` arrays (`v >= 0` and `v < 0`).
class VarSet {
 public:
  [[nodiscard]] bool contains(VarId v) const noexcept {
    if (v >= 0) {
      const auto idx = static_cast<std::size_t>(v);
      return idx < pos_.size() && pos_[idx] != 0U;
    }
    const auto idx = neg_index(v);
    return idx < neg_.size() && neg_[idx] != 0U;
  }

  bool insert(VarId v) {
    if (v >= 0) {
      const auto idx = static_cast<std::size_t>(v);
      if (idx >= pos_.size()) {
        pos_.resize(idx + 1U, 0U);
      }
      if (pos_[idx] != 0U) {
        return false;
      }
      pos_[idx] = 1U;
      return true;
    }
    const auto idx = neg_index(v);
    if (idx >= neg_.size()) {
      neg_.resize(idx + 1U, 0U);
    }
    if (neg_[idx] != 0U) {
      return false;
    }
    neg_[idx] = 1U;
    return true;
  }

  void clear() noexcept {
    pos_.clear();
    neg_.clear();
  }

 private:
  [[nodiscard]] static constexpr std::size_t neg_index(VarId v) noexcept {
    return static_cast<std::size_t>(-(static_cast<int64_t>(v) + 1LL));
  }

  std::vector<uint8_t> pos_;
  std::vector<uint8_t> neg_;
};

/// Flat O(1) `VarId -> T` map backed by dense index arrays + compact active entries vector.
template <typename T>
class VarMap {
 public:
  static constexpr uint32_t kEmpty = 0xFFFFFFFFU;

  struct Entry {
    VarId key{0};
    T value;
  };

  [[nodiscard]] bool empty() const noexcept { return entries_.empty(); }
  [[nodiscard]] std::size_t size() const noexcept { return entries_.size(); }

  [[nodiscard]] std::optional<std::size_t> find_idx(VarId v) const noexcept {
    if (v >= 0) {
      const auto i = static_cast<std::size_t>(v);
      if (i < pos_idx_.size() && pos_idx_[i] != kEmpty) {
        return static_cast<std::size_t>(pos_idx_[i]);
      }
      return std::nullopt;
    }
    const auto i = neg_index(v);
    if (i < neg_idx_.size() && neg_idx_[i] != kEmpty) {
      return static_cast<std::size_t>(neg_idx_[i]);
    }
    return std::nullopt;
  }

  [[nodiscard]] bool contains(VarId v) const noexcept { return find_idx(v).has_value(); }

  [[nodiscard]] T& at_idx(std::size_t idx) ARISCA_LIFETIMEBOUND { return entries_[idx].value; }
  [[nodiscard]] const T& at_idx(std::size_t idx) const ARISCA_LIFETIMEBOUND {
    return entries_[idx].value;
  }

  [[nodiscard]] T get_copy_or(VarId v, T default_val) const {
    const auto idx = find_idx(v);
    return idx.has_value() ? entries_[*idx].value : std::move(default_val);
  }

  T& insert_or_assign(VarId v, T value) ARISCA_LIFETIMEBOUND {
    if (const auto idx = find_idx(v); idx.has_value()) {
      entries_[*idx].value = std::move(value);
      return entries_[*idx].value;
    }
    const auto new_idx = static_cast<uint32_t>(entries_.size());
    entries_.push_back(Entry{v, std::move(value)});
    set_slot_idx(v, new_idx);
    return entries_.back().value;
  }

  template <typename Factory>
  T& get_or_emplace_with(VarId v, Factory&& factory) ARISCA_LIFETIMEBOUND {
    if (const auto idx = find_idx(v); idx.has_value()) {
      return entries_[*idx].value;
    }
    const auto new_idx = static_cast<uint32_t>(entries_.size());
    entries_.push_back(Entry{v, factory()});
    set_slot_idx(v, new_idx);
    return entries_.back().value;
  }

  std::optional<T> take(VarId v) {
    const auto idx_opt = find_idx(v);
    if (!idx_opt.has_value()) {
      return std::nullopt;
    }
    const std::size_t idx = *idx_opt;
    T removed = std::move(entries_[idx].value);
    const std::size_t last = entries_.size() - 1U;
    if (idx != last) {
      const VarId moved_key = entries_[last].key;
      entries_[idx] = std::move(entries_[last]);
      set_slot_idx(moved_key, static_cast<uint32_t>(idx));
    }
    entries_.pop_back();
    set_slot_idx(v, kEmpty);
    return removed;
  }

  bool erase(VarId v) { return take(v).has_value(); }

  void clear() noexcept {
    pos_idx_.clear();
    neg_idx_.clear();
    entries_.clear();
  }

  [[nodiscard]] std::span<const Entry> entries() const noexcept ARISCA_LIFETIMEBOUND {
    return entries_;
  }

 private:
  [[nodiscard]] static constexpr std::size_t neg_index(VarId v) noexcept {
    return static_cast<std::size_t>(-(static_cast<int64_t>(v) + 1LL));
  }

  void set_slot_idx(VarId v, uint32_t slot) {
    if (v >= 0) {
      const auto i = static_cast<std::size_t>(v);
      if (i >= pos_idx_.size()) {
        pos_idx_.resize(i + 1U, kEmpty);
      }
      pos_idx_[i] = slot;
    } else {
      const auto i = neg_index(v);
      if (i >= neg_idx_.size()) {
        neg_idx_.resize(i + 1U, kEmpty);
      }
      neg_idx_[i] = slot;
    }
  }

  std::vector<uint32_t> pos_idx_;
  std::vector<uint32_t> neg_idx_;
  std::vector<Entry> entries_;
};

struct Polynomial {
  std::vector<Mono> terms;
  u128 mask{0};

  [[nodiscard]] static Polynomial zero(u128 mask) noexcept { return Polynomial{{}, mask}; }
  [[nodiscard]] static Polynomial from_constant(u128 c, u128 mask);
  [[nodiscard]] static Polynomial from_var(VarId v, u128 c, u128 mask);
  [[nodiscard]] static Polynomial from_raw_monos(std::vector<Mono> items, u128 mask);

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
/// (`TermSlotTable`, 8 bytes/bucket, zero duplicate `Term` storage) and flat `VarId`-indexed
/// `VarMap<VarBucket>` for O(1) lookup, substitution, and zero-clone size probing.
class IndexedPoly {
 public:
  [[nodiscard]] static IndexedPoly zero(u128 mask);
  [[nodiscard]] static IndexedPoly from_polynomial(Polynomial p);

  [[nodiscard]] u128 mask() const noexcept { return mask_; }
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
    std::size_t count{0};
    std::vector<SlotRef> sids;
  };

  static constexpr uint32_t kEmptyBucket = 0xFFFFFFFFU;

  [[nodiscard]] std::optional<uint32_t> table_find(const Term& term, uint64_t h) const noexcept;
  void table_rehash(std::size_t new_cap);
  void table_insert_new(uint32_t sid, uint64_t h);
  void table_erase(const Term& term, uint64_t h) noexcept;

  void dec_var_count(VarId v);
  void add_var_slot(VarId v, uint32_t sid, uint32_t gen);

  u128 mask_{0};
  std::vector<PolySlot> slots_;
  std::vector<uint32_t> free_slots_;
  std::size_t active_count_{0};
  std::vector<HashBucket> table_;
  std::size_t table_mask_{0};
  VarMap<VarBucket> by_var_;
};

}  // namespace arisca
