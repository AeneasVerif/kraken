#include "poly.hpp"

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

[[nodiscard]] constexpr std::size_t sat_mul(std::size_t a, std::size_t b) noexcept {
  if (a == 0U || b == 0U) {
    return 0U;
  }
  const std::size_t max_val = std::numeric_limits<std::size_t>::max();
  if (a > max_val / b) {
    return max_val;
  }
  return a * b;
}

[[nodiscard]] constexpr std::size_t sat_add(std::size_t a, std::size_t b) noexcept {
  const std::size_t max_val = std::numeric_limits<std::size_t>::max();
  if (a > max_val - b) {
    return max_val;
  }
  return a + b;
}

[[nodiscard]] constexpr bool is_ha_vanish_pair(VarId prev, VarId x) noexcept {
  return x < 0 && (static_cast<uint32_t>(x) - static_cast<uint32_t>(prev) == 1U);
}

[[nodiscard]] constexpr uint32_t hash_hi32(uint64_t h) noexcept {
  return static_cast<uint32_t>(h >> 32U);
}

/// Merge two sorted, deduplicated variable spans, optionally dropping `skip_a` from `a`.
/// When `check_ha` is true, returns `std::nullopt` if a HalfAdder vanishing pair appears.
[[nodiscard]] std::optional<std::pair<Term, uint64_t>> merge_terms_impl(
    std::span<const VarId> a,
    std::span<const VarId> b,
    std::optional<VarId> skip_a,
    bool check_ha) {
  const std::size_t max_len = a.size() + b.size();
  const auto merge_into = [&](auto&& emit) -> std::optional<uint64_t> {
    std::size_t i = 0;
    std::size_t j = 0;
    uint64_t g = 0;
    bool has_prev = false;
    VarId prev = 0;
    while (i < a.size() || j < b.size()) {
      if (skip_a.has_value() && i < a.size() && a[i] == *skip_a) {
        ++i;
        continue;
      }
      VarId x = 0;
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
      if (check_ha && has_prev && is_ha_vanish_pair(prev, x)) {
        return std::nullopt;
      }
      prev = x;
      has_prev = true;
      emit(x);
      g |= sigbit(x);
    }
    return g;
  };

  if (max_len <= TERM_INLINE_CAP + 2U) {
    std::array<VarId, TERM_INLINE_CAP + 2U> tmp{};
    std::size_t k = 0;
    const auto g = merge_into([&](VarId x) { tmp[k++] = x; });
    if (!g.has_value()) {
      return std::nullopt;
    }
    return std::pair<Term, uint64_t>{
        Term::from_sorted_dedup_span(std::span<const VarId>{tmp}.first(k)),
        *g,
    };
  }

  std::vector<VarId> out;
  out.reserve(max_len);
  const auto g = merge_into([&](VarId x) { out.push_back(x); });
  if (!g.has_value()) {
    return std::nullopt;
  }
  return std::pair<Term, uint64_t>{
      Term::from_sorted_dedup_span(out),
      *g,
  };
}

void sort_and_combine(std::vector<Mono>& items, const CoeffRing& ring) {
  if (items.empty()) {
    return;
  }
  std::sort(items.begin(), items.end(), [](const Mono& a, const Mono& b) {
    return a.term < b.term;
  });
  std::size_t write = 0;
  std::size_t i = 0;
  const std::size_t n = items.size();
  while (i < n) {
    u128 c = ring.trunc(items[i].coeff);
    std::size_t j = i + 1U;
    while (j < n && items[j].term == items[i].term) {
      c = ring.add(c, items[j].coeff);
      ++j;
    }
    if (c != 0) {
      if (write != i) {
        items[write] = std::move(items[i]);
      }
      items[write].coeff = c;
      ++write;
    }
    i = j;
  }
  items.resize(write);
}

}  // namespace

Term Term::from_sorted_dedup_span(std::span<const VarId> s) {
  Term t;
  t.deg_ = static_cast<uint32_t>(s.size());
  if (s.size() <= TERM_INLINE_CAP) {
    for (std::size_t i = 0; i < s.size(); ++i) {
      t.data_.inl[i] = s[i];
    }
  } else {
    ::new (&t.data_.ext) std::vector<VarId>(s.begin(), s.end());
  }
  return t;
}

Term Term::from_unsorted(std::vector<VarId> vars) {
  std::sort(vars.begin(), vars.end());
  vars.erase(std::unique(vars.begin(), vars.end()), vars.end());
  if (vars.size() <= TERM_INLINE_CAP) {
    return from_sorted_dedup_span(vars);
  }
  Term t;
  t.deg_ = static_cast<uint32_t>(vars.size());
  ::new (&t.data_.ext) std::vector<VarId>(std::move(vars));
  return t;
}

std::optional<Term> Term::remove_var(VarId v) const {
  const auto s = vars();
  std::size_t lo = 0;
  std::size_t hi = s.size();
  std::optional<std::size_t> pos_opt;
  while (lo < hi) {
    const std::size_t mid = lo + (hi - lo) / 2U;
    if (s[mid] < v) {
      lo = mid + 1U;
    } else if (s[mid] > v) {
      hi = mid;
    } else {
      pos_opt = mid;
      break;
    }
  }
  if (!pos_opt.has_value()) {
    return std::nullopt;
  }
  const std::size_t pos = *pos_opt;
  const std::size_t new_len = s.size() - 1U;
  if (new_len <= TERM_INLINE_CAP) {
    std::array<VarId, TERM_INLINE_CAP> buf{};
    for (std::size_t i = 0; i < pos; ++i) {
      buf[i] = s[i];
    }
    for (std::size_t i = pos; i < new_len; ++i) {
      buf[i] = s[i + 1U];
    }
    return from_sorted_dedup_span(std::span<const VarId>{buf}.first(new_len));
  }
  std::vector<VarId> out;
  out.reserve(new_len);
  const auto head = s.first(pos);
  const auto tail = s.subspan(pos + 1U);
  out.insert(out.end(), head.begin(), head.end());
  out.insert(out.end(), tail.begin(), tail.end());
  Term t;
  t.deg_ = static_cast<uint32_t>(out.size());
  ::new (&t.data_.ext) std::vector<VarId>(std::move(out));
  return t;
}

std::optional<std::pair<Term, uint64_t>> Term::union_without(
    VarId skip_v,
    const Term& rhs) const {
  return merge_terms_impl(vars(), rhs.vars(), skip_v, true);
}

Polynomial Polynomial::from_constant(const u128& c_in, const CoeffRing& ring) {
  const u128 c = ring.trunc(c_in);
  if (c == 0) {
    return zero(ring);
  }
  return Polynomial{{Mono{c, Term::empty(), 0ULL}}, ring};
}

Polynomial Polynomial::from_var(VarId v, const u128& c_in, const CoeffRing& ring) {
  const u128 c = ring.trunc(c_in);
  if (c == 0) {
    return zero(ring);
  }
  return Polynomial{{Mono{c, Term::single(v), sigbit(v)}}, ring};
}

Polynomial Polynomial::from_raw_monos(std::vector<Mono> items, const CoeffRing& ring) {
  std::erase_if(items, [&ring](const Mono& m) {
    return ring.trunc(m.coeff) == 0 || m.term.has_ha_vanish();
  });
  sort_and_combine(items, ring);
  return Polynomial{std::move(items), ring};
}

bool Polynomial::contains_var(VarId v) const noexcept {
  const uint64_t bit = sigbit(v);
  for (const Mono& m : terms) {
    if ((m.sig & bit) != 0ULL && m.term.contains(v)) {
      return true;
    }
  }
  return false;
}

std::vector<VarId> Polynomial::distinct_vars() const {
  std::vector<VarId> vs;
  for (const Mono& m : terms) {
    const auto tv = m.term.vars();
    vs.insert(vs.end(), tv.begin(), tv.end());
  }
  std::sort(vs.begin(), vs.end());
  vs.erase(std::unique(vs.begin(), vs.end()), vs.end());
  return vs;
}

void Polynomial::neg_var(VarId v) {
  const uint64_t bit = sigbit(v);
  std::vector<Mono> extracted;
  for (Mono& m : terms) {
    if ((m.sig & bit) != 0ULL) {
      if (auto rest = m.term.remove_var(v); rest.has_value()) {
        const uint64_t sig_rest = rest->sig();
        extracted.push_back(Mono{m.coeff, std::move(*rest), sig_rest});
        m.coeff = ring.neg(m.coeff);
      }
    }
  }
  if (extracted.empty()) {
    return;
  }
  terms.reserve(terms.size() + extracted.size());
  for (Mono& m : extracted) {
    terms.push_back(std::move(m));
  }
  sort_and_combine(terms, ring);
}

void Polynomial::neg_self() {
  for (Mono& m : terms) {
    m.coeff = ring.neg(m.coeff);
  }
  const u128 one = ring.trunc(1);
  if (one != 0) {
    terms.push_back(Mono{one, Term::empty(), 0ULL});
  }
  sort_and_combine(terms, ring);
}


IndexedPoly IndexedPoly::zero(const CoeffRing& ring, VarSpace vs) {
  IndexedPoly ip;
  ip.ring_ = ring;
  ip.vs_ = vs;
  return ip;
}

IndexedPoly IndexedPoly::from_polynomial(Polynomial p, VarSpace vs) {
  IndexedPoly ip = IndexedPoly::zero(p.ring, vs);
  ip.slot_coeffs_.reserve(p.terms.size());
  ip.slots_.reserve(p.terms.size());
  for (Mono& m : p.terms) {
    ip.insert_or_add(std::move(m.term), m.sig, m.coeff);
  }
  return ip;
}

void IndexedPoly::reset_from_polynomial(Polynomial p) {
  ring_ = p.ring;
  buckets_.clear();
  var_ht_.clear();
  var_ht_mask_ = 0U;
  slot_coeffs_.clear();
  slots_.clear();
  free_slots_.clear();
  active_count_ = 0U;
  if (table_.size() > 256U) {
    table_.clear();
    table_mask_ = 0U;
  } else {
    std::fill(table_.begin(), table_.end(), HashBucket{kEmptyBucket, 0U});
  }
  for (Mono& m : p.terms) {
    insert_or_add(std::move(m.term), m.sig, m.coeff);
  }
}

void IndexedPoly::copy_from(const IndexedPoly& src) {
  if (this == &src) {
    return;
  }
  ring_ = src.ring_;
  vs_ = src.vs_;
  slot_coeffs_ = src.slot_coeffs_;
  slots_ = src.slots_;
  free_slots_ = src.free_slots_;
  active_count_ = src.active_count_;
  table_ = src.table_;
  table_mask_ = src.table_mask_;
  var_ht_ = src.var_ht_;
  var_ht_mask_ = src.var_ht_mask_;
  buckets_ = src.buckets_;
}

std::optional<std::size_t> IndexedPoly::find_var_bucket(VarId v) const noexcept {
  if (!var_ht_.empty()) {
    std::size_t slot = static_cast<std::size_t>(hash_var(v)) & var_ht_mask_;
    for (;;) {
      const uint32_t bi = var_ht_[slot];
      if (bi == kEmptyBucket) {
        return std::nullopt;
      }
      if (buckets_[bi].key == v) {
        return static_cast<std::size_t>(bi);
      }
      slot = (slot + 1U) & var_ht_mask_;
    }
  }
  for (std::size_t i = 0U; i < buckets_.size(); ++i) {
    if (buckets_[i].key == v) {
      return i;
    }
  }
  return std::nullopt;
}

void IndexedPoly::var_ht_rehash(std::size_t new_cap) {
  std::size_t cap = 32U;
  while (cap < new_cap) {
    cap <<= 1U;
  }
  var_ht_.assign(cap, kEmptyBucket);
  var_ht_mask_ = cap - 1U;
  for (uint32_t bi = 0U; bi < static_cast<uint32_t>(buckets_.size()); ++bi) {
    std::size_t slot = static_cast<std::size_t>(hash_var(buckets_[bi].key)) & var_ht_mask_;
    while (var_ht_[slot] != kEmptyBucket) {
      slot = (slot + 1U) & var_ht_mask_;
    }
    var_ht_[slot] = bi;
  }
}

void IndexedPoly::var_ht_insert(VarId v, uint32_t bi) {
  if (var_ht_.empty() || (buckets_.size() + 1U) * 10U >= var_ht_.size() * 7U) {
    const std::size_t new_cap = var_ht_.empty() ? 32U : (var_ht_.size() * 2U);
    var_ht_rehash(new_cap);
    return;
  }
  std::size_t slot = static_cast<std::size_t>(hash_var(v)) & var_ht_mask_;
  while (var_ht_[slot] != kEmptyBucket) {
    slot = (slot + 1U) & var_ht_mask_;
  }
  var_ht_[slot] = bi;
}

void IndexedPoly::var_ht_erase(VarId v) noexcept {
  if (var_ht_.empty()) {
    return;
  }
  std::size_t hole = static_cast<std::size_t>(hash_var(v)) & var_ht_mask_;
  for (;;) {
    const uint32_t bi = var_ht_[hole];
    if (bi == kEmptyBucket) {
      return;
    }
    if (buckets_[bi].key == v) {
      break;
    }
    hole = (hole + 1U) & var_ht_mask_;
  }
  std::size_t cur = (hole + 1U) & var_ht_mask_;
  for (;;) {
    const uint32_t bi = var_ht_[cur];
    if (bi == kEmptyBucket) {
      break;
    }
    const std::size_t home = static_cast<std::size_t>(hash_var(buckets_[bi].key)) & var_ht_mask_;
    if (((hole - home) & var_ht_mask_) < ((cur - home) & var_ht_mask_)) {
      var_ht_[hole] = bi;
      hole = cur;
    }
    cur = (cur + 1U) & var_ht_mask_;
  }
  var_ht_[hole] = kEmptyBucket;
}

void IndexedPoly::var_ht_update(VarId v, uint32_t new_bi) noexcept {
  if (var_ht_.empty()) {
    return;
  }
  std::size_t slot = static_cast<std::size_t>(hash_var(v)) & var_ht_mask_;
  for (;;) {
    const uint32_t bi = var_ht_[slot];
    if (bi == kEmptyBucket) {
      return;
    }
    if (buckets_[bi].key == v) {
      var_ht_[slot] = new_bi;
      return;
    }
    slot = (slot + 1U) & var_ht_mask_;
  }
}

IndexedPoly::VarBucket& IndexedPoly::get_or_add_var_bucket(VarId v) {
  if (const auto bi = find_var_bucket(v); bi.has_value()) {
    return buckets_[*bi];
  }
  const uint32_t new_bi = static_cast<uint32_t>(buckets_.size());
  buckets_.emplace_back(v);
  if (!var_ht_.empty()) {
    var_ht_insert(v, new_bi);
  } else if (buckets_.size() > kDenseVarThreshold) {
    var_ht_rehash(buckets_.size() * 2U);
  }
  return buckets_.back();
}

std::optional<IndexedPoly::VarBucket> IndexedPoly::take_var_bucket(VarId v) {
  const auto bi_opt = find_var_bucket(v);
  if (!bi_opt.has_value()) {
    return std::nullopt;
  }
  const std::size_t bi = *bi_opt;
  if (!var_ht_.empty()) {
    var_ht_erase(v);
  }
  VarBucket removed = std::move(buckets_[bi]);
  const std::size_t last = buckets_.size() - 1U;
  if (bi != last) {
    const VarId moved_key = buckets_[last].key;
    buckets_[bi] = std::move(buckets_[last]);
    if (!var_ht_.empty()) {
      var_ht_update(moved_key, static_cast<uint32_t>(bi));
    }
  }
  buckets_.pop_back();
  if (!var_ht_.empty() && buckets_.size() <= 8U) {
    var_ht_.clear();
    var_ht_mask_ = 0U;
  }
  return removed;
}

void IndexedPoly::restore_var_bucket(VarBucket bucket) {
  const VarId v = bucket.key;
  const uint32_t new_bi = static_cast<uint32_t>(buckets_.size());
  buckets_.push_back(std::move(bucket));
  if (!var_ht_.empty()) {
    var_ht_insert(v, new_bi);
  } else if (buckets_.size() > kDenseVarThreshold) {
    var_ht_rehash(buckets_.size() * 2U);
  }
}

bool IndexedPoly::contains_var(VarId v) const noexcept {
  const auto idx = find_var_bucket(v);
  return idx.has_value() && buckets_[*idx].count > 0U;
}

std::size_t IndexedPoly::occ_count(VarId v) const noexcept {
  const auto idx = find_var_bucket(v);
  return idx.has_value() ? static_cast<std::size_t>(buckets_[*idx].count) : 0U;
}

std::optional<uint32_t> IndexedPoly::table_find(const Term& term, uint64_t h) const noexcept {
  if (table_.empty()) {
    return std::nullopt;
  }
  const uint32_t h32 = hash_hi32(h);
  std::size_t idx = static_cast<std::size_t>(h) & table_mask_;
  for (;;) {
    const HashBucket b = table_[idx];
    if (b.sid == kEmptyBucket) {
      return std::nullopt;
    }
    if (b.h32 == h32 && slots_[b.sid].term == term) {
      return b.sid;
    }
    idx = (idx + 1U) & table_mask_;
  }
}

void IndexedPoly::table_rehash(std::size_t new_cap) {
  std::size_t cap = 16U;
  while (cap < new_cap) {
    cap *= 2U;
  }
  table_.assign(cap, HashBucket{kEmptyBucket, 0U});
  table_mask_ = cap - 1U;
  for (uint32_t sid = 0; sid < static_cast<uint32_t>(slots_.size()); ++sid) {
    if (!slots_[sid].occupied()) {
      continue;
    }
    const uint64_t h = slots_[sid].hash;
    const uint32_t h32 = hash_hi32(h);
    std::size_t idx = static_cast<std::size_t>(h) & table_mask_;
    while (table_[idx].sid != kEmptyBucket) {
      idx = (idx + 1U) & table_mask_;
    }
    table_[idx] = HashBucket{sid, h32};
  }
}

void IndexedPoly::table_insert_new(uint32_t sid, uint64_t h) {
  if (table_.empty() || (active_count_ + 1U) * 10U >= table_.size() * 7U) {
    const std::size_t new_cap = table_.empty() ? 16U : (table_.size() * 2U);
    table_rehash(new_cap);
  }
  const uint32_t h32 = hash_hi32(h);
  std::size_t idx = static_cast<std::size_t>(h) & table_mask_;
  while (table_[idx].sid != kEmptyBucket) {
    idx = (idx + 1U) & table_mask_;
  }
  table_[idx] = HashBucket{sid, h32};
}

void IndexedPoly::table_erase(const Term& term, uint64_t h) noexcept {
  if (table_.empty()) {
    return;
  }
  const uint32_t h32 = hash_hi32(h);
  std::size_t hole = static_cast<std::size_t>(h) & table_mask_;
  for (;;) {
    const HashBucket b = table_[hole];
    if (b.sid == kEmptyBucket) {
      return;
    }
    if (b.h32 == h32 && slots_[b.sid].term == term) {
      break;
    }
    hole = (hole + 1U) & table_mask_;
  }

  std::size_t cur = (hole + 1U) & table_mask_;
  for (;;) {
    const HashBucket b = table_[cur];
    if (b.sid == kEmptyBucket) {
      break;
    }
    const std::size_t home = static_cast<std::size_t>(slots_[b.sid].hash) & table_mask_;
    if (((hole - home) & table_mask_) < ((cur - home) & table_mask_)) {
      table_[hole] = b;
      hole = cur;
    }
    cur = (cur + 1U) & table_mask_;
  }
  table_[hole] = HashBucket{kEmptyBucket, 0U};
}

ARISCA_NOINLINE void IndexedPoly::dec_var_count(VarId v) {
  if (const auto idx = find_var_bucket(v); idx.has_value()) {
    VarBucket& bucket = buckets_[*idx];
    if (bucket.count > 0U) {
      --bucket.count;
      if (bucket.count == 0U) {
        (void)take_var_bucket(v);
      }
    }
  }
}

void IndexedPoly::add_var_slot(VarId v, uint32_t sid, uint32_t gen) {
  VarBucket& bucket = get_or_add_var_bucket(v);
  ++bucket.count;
  bucket.push_ref(SlotRef{sid, gen});
  const std::size_t max_len = sat_add(sat_mul(static_cast<std::size_t>(bucket.count), 2U), 16U);
  bucket.prune_if_oversized(max_len, [this](const SlotRef& r) {
    return slots_[r.sid].occupied() && slots_[r.sid].gen() == r.gen;
  });
}

ARISCA_NOINLINE bool IndexedPoly::try_add_existing_slot(uint32_t sid, const u128& coeff) {
  const u128 new_c = ring_.add(slot_coeffs_[sid], coeff);
  if (new_c != 0) {
    slot_coeffs_[sid] = new_c;
    return true;
  }
  PolySlot& slot = slots_[sid];
  table_erase(slot.term, slot.hash);
  const Term removed_term = std::move(slot.term);
  slot.term = Term::empty();
  slot_coeffs_[sid] = 0;
  slot.hash = 0;
  slot.clear_occupied();
  free_slots_.push_back(sid);
  --active_count_;
  for (VarId u : removed_term.vars()) {
    dec_var_count(u);
  }
  return true;
}

ARISCA_NOINLINE void IndexedPoly::insert_new_slot(Term term, uint64_t h, const u128& coeff) {
  uint32_t sid = 0;
  uint32_t gen = 0;
  if (!free_slots_.empty()) {
    sid = free_slots_.back();
    free_slots_.pop_back();
    gen = slots_[sid].gen();
  } else {
    sid = static_cast<uint32_t>(slots_.size());
    slots_.emplace_back();
    slot_coeffs_.emplace_back(0);
    gen = 0;
  }
  // Keep `slots_[sid].occupied() == false` across `table_insert_new` so any rehash skips `sid`.
  table_insert_new(sid, h);
  PolySlot& slot = slots_[sid];
  slot_coeffs_[sid] = coeff;
  slot.term = std::move(term);
  slot.hash = h;
  slot.set_occupied(gen);
  ++active_count_;
  for (VarId u : slot.term.vars()) {
    add_var_slot(u, sid, gen);
  }
}

ARISCA_NOINLINE void IndexedPoly::insert_or_add(Term term, uint64_t sig, const u128& coeff_in) {
  (void)sig;
  const u128 coeff = ring_.trunc(coeff_in);
  if (coeff == 0) {
    return;
  }
  const uint64_t h = term.hash();
  if (const auto sid_opt = table_find(term, h); sid_opt.has_value()) {
    (void)try_add_existing_slot(*sid_opt, coeff);
    return;
  }
  insert_new_slot(std::move(term), h, coeff);
}

ARISCA_NOINLINE std::size_t IndexedPoly::dedup_probe_prods(
    const CoeffRing& ring,
    std::vector<ProbeMono>& prods,
    std::vector<uint32_t>& ht) {
  std::size_t uniq_len = 0U;
  if (prods.size() <= 16U) {
    for (std::size_t i = 0U; i < prods.size(); ++i) {
      bool merged = false;
      for (std::size_t j = 0U; j < uniq_len; ++j) {
        if (prods[j].hash == prods[i].hash && prods[j].term == prods[i].term) {
          prods[j].coeff = ring.add(prods[j].coeff, prods[i].coeff);
          merged = true;
          break;
        }
      }
      if (!merged) {
        if (uniq_len != i) {
          prods[uniq_len] = std::move(prods[i]);
        }
        ++uniq_len;
      }
    }
    return uniq_len;
  }

  std::size_t ht_cap = 64U;
  while (ht_cap < prods.size() * 2U) {
    ht_cap <<= 1U;
  }
  ht.assign(ht_cap, kEmptyBucket);
  const std::size_t mask = ht_cap - 1U;
  for (std::size_t i = 0U; i < prods.size(); ++i) {
    const uint64_t h = prods[i].hash;
    std::size_t sl = static_cast<std::size_t>(h) & mask;
    bool merged = false;
    while (ht[sl] != kEmptyBucket) {
      const uint32_t uid = ht[sl];
      if (prods[uid].hash == h && prods[uid].term == prods[i].term) {
        prods[uid].coeff = ring.add(prods[uid].coeff, prods[i].coeff);
        merged = true;
        break;
      }
      sl = (sl + 1U) & mask;
    }
    if (!merged) {
      if (uniq_len != i) {
        prods[uniq_len] = std::move(prods[i]);
      }
      ht[sl] = static_cast<uint32_t>(uniq_len++);
    }
  }
  return uniq_len;
}

ARISCA_NOINLINE void IndexedPoly::collect_probe_prods(
    const VarBucket& bucket,
    VarId v,
    const Polynomial& rhs,
    std::vector<ProbeMono>& prods) const {
  for (const SlotRef& r : bucket.refs()) {
    const PolySlot& slot = slots_[r.sid];
    if (!slot.occupied() || slot.gen() != r.gen) {
      continue;
    }
    const u128 sc = slot_coeffs_[r.sid];
    for (const Mono& rm : rhs.terms) {
      const u128 c = ring_.mul(sc, rm.coeff);
      if (c != 0) {
        if (auto res = slot.term.union_without(v, rm.term); res.has_value()) {
          const uint64_t h = res->first.hash();
          prods.push_back(ProbeMono{c, h, std::move(res->first)});
        }
      }
    }
  }
}

ARISCA_NOINLINE std::size_t IndexedPoly::count_probe_new_len(
    std::size_t cnt,
    std::span<const ProbeMono> prods,
    std::size_t uniq_len) const {
  std::size_t new_len = active_count_ - cnt;
  for (std::size_t uid = 0U; uid < uniq_len; ++uid) {
    if (prods[uid].coeff == 0) {
      continue;
    }
    if (const auto sid_opt = table_find(prods[uid].term, prods[uid].hash); !sid_opt.has_value()) {
      ++new_len;
    } else if (ring_.add(slot_coeffs_[*sid_opt], prods[uid].coeff) == 0) {
      --new_len;
    }
  }
  return new_len;
}

ARISCA_NOINLINE Expected<std::size_t, SizeLimitExceeded> IndexedPoly::probe_size(
    const ProbeQuery& q) const {
  const VarId v = q.v;
  const Polynomial& rhs = *q.rhs;
  const std::size_t limit = q.limit;
  const auto idx = find_var_bucket(v);
  if (!idx.has_value()) {
    return active_count_;
  }
  const VarBucket& bucket = buckets_[*idx];
  const std::size_t cnt = static_cast<std::size_t>(bucket.count);
  if (cnt == 0U) {
    return active_count_;
  }
  const std::size_t n_rhs = rhs.terms.size();
  const std::size_t max_prod = sat_mul(cnt, n_rhs);
  const std::size_t cap = std::max<std::size_t>(sat_mul(limit, 8U), 65536U);
  if (max_prod > cap) {
    return make_unexpected(SizeLimitExceeded{max_prod, limit});
  }

  std::vector<ProbeMono> prods;
  prods.reserve(std::min<std::size_t>(max_prod, 8192U));
  collect_probe_prods(bucket, v, rhs, prods);
  const std::size_t uniq_len = dedup_probe_prods(ring_, prods, probe_scratch_.ht);
  const std::size_t new_len = count_probe_new_len(cnt, prods, uniq_len);
  if (new_len > limit) {
    return make_unexpected(SizeLimitExceeded{new_len, limit});
  }
  return new_len;
}

std::size_t IndexedPoly::probe_neg_var_size(VarId v) const {
  const auto idx = find_var_bucket(v);
  if (!idx.has_value()) {
    return active_count_;
  }
  const VarBucket& bucket = buckets_[*idx];
  if (bucket.count == 0U) {
    return active_count_;
  }
  std::size_t new_len = active_count_;
  for (const SlotRef& r : bucket.refs()) {
    const PolySlot& slot = slots_[r.sid];
    if (!slot.occupied() || slot.gen() != r.gen) {
      continue;
    }
    if (const auto rest = slot.term.remove_var(v); rest.has_value()) {
      const uint64_t h = rest->hash();
      if (const auto rsid = table_find(*rest, h); !rsid.has_value()) {
        ++new_len;
      } else if (ring_.add(slot_coeffs_[*rsid], slot_coeffs_[r.sid]) == 0) {
        --new_len;
      }
    }
  }
  return new_len;
}

namespace {

struct NegAddition {
  u128 coeff{0};
  uint64_t sig{0};
  Term term;
};

ARISCA_NOINLINE void apply_neg_additions(
    IndexedPoly& poly,
    std::vector<NegAddition>& additions) {
  for (NegAddition& a : additions) {
    poly.insert_or_add(std::move(a.term), a.sig, a.coeff);
  }
}

}  // namespace

ARISCA_NOINLINE void IndexedPoly::neg_var(VarId v) {
  const auto idx = find_var_bucket(v);
  if (!idx.has_value()) {
    return;
  }
  const auto refs_span = buckets_[*idx].refs();
  std::vector<SlotRef> raw_sids(refs_span.begin(), refs_span.end());
  std::vector<NegAddition> additions;
  additions.reserve(raw_sids.size());
  for (const SlotRef& r : raw_sids) {
    const PolySlot& slot = slots_[r.sid];
    if (!slot.occupied() || slot.gen() != r.gen) {
      continue;
    }
    const u128 old_c = slot_coeffs_[r.sid];
    slot_coeffs_[r.sid] = ring_.neg(old_c);
    if (auto rest = slot.term.remove_var(v); rest.has_value()) {
      const uint64_t s = rest->sig();
      additions.push_back(NegAddition{old_c, s, std::move(*rest)});
    }
  }
  apply_neg_additions(*this, additions);
}

ARISCA_NOINLINE void IndexedPoly::shrink_if_sparse() {
  if (active_count_ == 0U) {
    slot_coeffs_.clear();
    slots_.clear();
    free_slots_.clear();
    table_.clear();
    table_mask_ = 0U;
    buckets_.clear();
    var_ht_.clear();
    var_ht_mask_ = 0U;
    return;
  }
  if (table_.size() > 1024U && active_count_ * 8U < table_.size()) {
    table_rehash(std::max<std::size_t>(active_count_ * 2U, 256U));
  }
  if (!var_ht_.empty() && var_ht_.size() > 1024U && buckets_.size() * 8U < var_ht_.size()) {
    var_ht_rehash(std::max<std::size_t>(buckets_.size() * 2U, 64U));
  }
}

ARISCA_NOINLINE void IndexedPoly::insert_subst_products(
    IndexedPoly& poly,
    const CoeffRing& ring,
    VarId v,
    std::span<const TakenMono> taken_v,
    std::span<const Mono> rhs_terms) {
  for (const TakenMono& tm : taken_v) {
    for (const Mono& rm : rhs_terms) {
      const u128 c = ring.mul(tm.coeff, rm.coeff);
      if (c != 0) {
        if (auto res = tm.term.union_without(v, rm.term); res.has_value()) {
          poly.insert_or_add(std::move(res->first), res->second, c);
        }
      }
    }
  }
}

ARISCA_NOINLINE std::vector<IndexedPoly::TakenMono> IndexedPoly::collect_taken_var_terms(
    VarId v,
    const VarBucket& bucket) {
  std::vector<TakenMono> taken_v;
  taken_v.reserve(static_cast<std::size_t>(bucket.count));
  for (const SlotRef& r : bucket.refs()) {
    PolySlot& slot = slots_[r.sid];
    if (!slot.occupied() || slot.gen() != r.gen) {
      continue;
    }
    table_erase(slot.term, slot.hash);
    Term m_term = std::move(slot.term);
    const u128 m_coeff = slot_coeffs_[r.sid];
    slot.term = Term::empty();
    slot_coeffs_[r.sid] = 0;
    slot.hash = 0;
    slot.clear_occupied();
    free_slots_.push_back(r.sid);
    --active_count_;

    for (VarId u : m_term.vars()) {
      if (u != v) {
        dec_var_count(u);
      }
    }
    taken_v.push_back(TakenMono{m_coeff, std::move(m_term)});
  }
  return taken_v;
}

ARISCA_NOINLINE Expected<void, SizeLimitExceeded> IndexedPoly::substitute_checked(
    const SubstQuery& q) {
  const VarId v = q.v;
  const Polynomial& rhs = *q.rhs;
  const std::optional<std::size_t> limit = q.limit;
  auto taken = take_var_bucket(v);
  if (!taken.has_value() || taken->count == 0U) {
    return {};
  }
  VarBucket bucket = std::move(*taken);
  const std::size_t n_rhs = rhs.terms.size();
  const std::size_t max_prod = sat_mul(static_cast<std::size_t>(bucket.count), n_rhs);
  if (q.prod_limit.has_value() && max_prod > *q.prod_limit) {
    restore_var_bucket(std::move(bucket));
    return make_unexpected(SizeLimitExceeded{max_prod, *q.prod_limit});
  }
  if (limit.has_value()) {
    const std::size_t cap = std::max<std::size_t>(sat_mul(*limit, 8U), 65536U);
    if (max_prod > cap) {
      restore_var_bucket(std::move(bucket));
      return make_unexpected(SizeLimitExceeded{max_prod, *limit});
    }
  }

  std::vector<TakenMono> taken_v = collect_taken_var_terms(v, bucket);
  insert_subst_products(*this, ring_, v, taken_v, rhs.terms);

  shrink_if_sparse();
  if (limit.has_value() && active_count_ > *limit) {
    return make_unexpected(SizeLimitExceeded{active_count_, *limit});
  }
  return {};
}

Polynomial IndexedPoly::to_polynomial() const {
  std::vector<Mono> monos;
  monos.reserve(active_count_);
  for (std::size_t sid = 0U; sid < slots_.size(); ++sid) {
    const PolySlot& s = slots_[sid];
    if (s.occupied()) {
      monos.push_back(Mono{slot_coeffs_[sid], s.term, s.term.sig()});
    }
  }
  sort_and_combine(monos, ring_);
  return Polynomial{std::move(monos), ring_};
}

}  // namespace arisca
