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

[[nodiscard]] std::vector<Mono> merge_sorted(
    std::span<const Mono> a,
    std::span<const Mono> b,
    const CoeffRing& ring) {
  std::vector<Mono> out;
  out.reserve(a.size() + b.size());
  std::size_t i = 0;
  std::size_t j = 0;
  while (i < a.size() && j < b.size()) {
    if (a[i].term < b[j].term) {
      out.push_back(a[i]);
      ++i;
    } else if (b[j].term < a[i].term) {
      out.push_back(b[j]);
      ++j;
    } else {
      const u128 c = ring.add(a[i].coeff, b[j].coeff);
      if (c != 0) {
        out.push_back(Mono{c, a[i].term, a[i].sig});
      }
      ++i;
      ++j;
    }
  }
  if (i < a.size()) {
    const auto tail = a.subspan(i);
    out.insert(out.end(), tail.begin(), tail.end());
  }
  if (j < b.size()) {
    const auto tail = b.subspan(j);
    out.insert(out.end(), tail.begin(), tail.end());
  }
  return out;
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

std::optional<std::pair<Term, uint64_t>> Term::mul(const Term& rhs) const {
  return merge_terms_impl(vars(), rhs.vars(), std::nullopt, true);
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

Polynomial Polynomial::add(const Polynomial& rhs) const {
  return Polynomial{merge_sorted(terms, rhs.terms, ring), ring};
}

Polynomial Polynomial::sub(const Polynomial& rhs) const {
  return add(rhs.negated());
}

Polynomial Polynomial::negated() const {
  std::vector<Mono> out;
  out.reserve(terms.size());
  for (const Mono& m : terms) {
    const u128 c = ring.neg(m.coeff);
    if (c != 0) {
      out.push_back(Mono{c, m.term, m.sig});
    }
  }
  return Polynomial{std::move(out), ring};
}

Polynomial Polynomial::scale(const u128& k_in) const {
  const u128 k = ring.trunc(k_in);
  if (k == 0 || is_zero()) {
    return zero(ring);
  }
  std::vector<Mono> out;
  out.reserve(terms.size());
  for (const Mono& m : terms) {
    const u128 c = ring.mul(m.coeff, k);
    if (c != 0) {
      out.push_back(Mono{c, m.term, m.sig});
    }
  }
  return Polynomial{std::move(out), ring};
}

Polynomial Polynomial::mul(const Polynomial& rhs) const {
  if (is_zero() || rhs.is_zero()) {
    return zero(ring);
  }
  std::vector<Mono> prods;
  const std::size_t max_prod = sat_mul(terms.size(), rhs.terms.size());
  prods.reserve(std::min<std::size_t>(max_prod, 1'000'000U));
  for (const Mono& m1 : terms) {
    for (const Mono& m2 : rhs.terms) {
      const u128 c = ring.mul(m1.coeff, m2.coeff);
      if (c != 0) {
        if (auto res = m1.term.mul(m2.term); res.has_value()) {
          prods.push_back(Mono{c, std::move(res->first), res->second});
        }
      }
    }
  }
  sort_and_combine(prods, ring);
  return Polynomial{std::move(prods), ring};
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
  std::erase_if(terms, [](const Mono& m) { return m.coeff == 0; });
  sort_and_combine(extracted, ring);
  terms = merge_sorted(terms, extracted, ring);
}

void Polynomial::neg_self() {
  *this = from_constant(1, ring).sub(*this);
}

IndexedPoly IndexedPoly::zero(const CoeffRing& ring, VarSpace vs) {
  IndexedPoly ip;
  ip.ring_ = ring;
  ip.vs_ = vs;
  return ip;
}

IndexedPoly IndexedPoly::from_polynomial(Polynomial p, VarSpace vs) {
  IndexedPoly ip = IndexedPoly::zero(p.ring, vs);
  ip.slots_.reserve(p.terms.size());
  for (Mono& m : p.terms) {
    ip.insert_or_add(std::move(m.term), m.sig, m.coeff);
  }
  return ip;
}

void IndexedPoly::reset_from_polynomial(Polynomial p) {
  ring_ = p.ring;
  if (!var_to_bucket_.empty()) {
    for (const VarBucket& b : buckets_) {
      var_to_bucket_[vs_.index(b.key)] = kEmptyBucket;
    }
  }
  buckets_.clear();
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

std::optional<std::size_t> IndexedPoly::find_var_bucket(VarId v) const noexcept {
  if (!var_to_bucket_.empty()) {
    if (!vs_.valid(v)) {
      return std::nullopt;
    }
    const uint32_t bi = var_to_bucket_[vs_.index(v)];
    if (bi != kEmptyBucket) {
      return static_cast<std::size_t>(bi);
    }
    return std::nullopt;
  }
  for (std::size_t i = 0U; i < buckets_.size(); ++i) {
    if (buckets_[i].key == v) {
      return i;
    }
  }
  return std::nullopt;
}

void IndexedPoly::materialize_var_index() {
  var_to_bucket_.assign(vs_.size(), kEmptyBucket);
  for (std::size_t i = 0U; i < buckets_.size(); ++i) {
    var_to_bucket_[vs_.index(buckets_[i].key)] = static_cast<uint32_t>(i);
  }
}

IndexedPoly::VarBucket& IndexedPoly::get_or_add_var_bucket(VarId v) {
  if (const auto bi = find_var_bucket(v); bi.has_value()) {
    return buckets_[*bi];
  }
  const uint32_t new_bi = static_cast<uint32_t>(buckets_.size());
  buckets_.push_back(VarBucket{v, 0U, {}});
  if (!var_to_bucket_.empty()) {
    var_to_bucket_[vs_.index(v)] = new_bi;
  } else if (buckets_.size() > kDenseVarThreshold && vs_.size() > 0U) {
    materialize_var_index();
  }
  return buckets_.back();
}

std::optional<IndexedPoly::VarBucket> IndexedPoly::take_var_bucket(VarId v) {
  const auto bi_opt = find_var_bucket(v);
  if (!bi_opt.has_value()) {
    return std::nullopt;
  }
  const std::size_t bi = *bi_opt;
  VarBucket removed = std::move(buckets_[bi]);
  const std::size_t last = buckets_.size() - 1U;
  if (bi != last) {
    const VarId moved_key = buckets_[last].key;
    buckets_[bi] = std::move(buckets_[last]);
    if (!var_to_bucket_.empty()) {
      var_to_bucket_[vs_.index(moved_key)] = static_cast<uint32_t>(bi);
    }
  }
  buckets_.pop_back();
  if (!var_to_bucket_.empty()) {
    var_to_bucket_[vs_.index(v)] = kEmptyBucket;
  }
  return removed;
}

void IndexedPoly::restore_var_bucket(VarBucket bucket) {
  const VarId v = bucket.key;
  const uint32_t new_bi = static_cast<uint32_t>(buckets_.size());
  buckets_.push_back(std::move(bucket));
  if (!var_to_bucket_.empty()) {
    var_to_bucket_[vs_.index(v)] = new_bi;
  } else if (buckets_.size() > kDenseVarThreshold && vs_.size() > 0U) {
    materialize_var_index();
  }
}

bool IndexedPoly::contains_var(VarId v) const noexcept {
  const auto idx = find_var_bucket(v);
  return idx.has_value() && buckets_[*idx].count > 0U;
}

std::size_t IndexedPoly::occ_count(VarId v) const noexcept {
  const auto idx = find_var_bucket(v);
  return idx.has_value() ? buckets_[*idx].count : 0U;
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
    if (!slots_[sid].occupied) {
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

void IndexedPoly::dec_var_count(VarId v) {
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
  bucket.sids.push_back(SlotRef{sid, gen});
  if (bucket.sids.size() > sat_add(sat_mul(bucket.count, 2U), 16U)) {
    std::erase_if(bucket.sids, [this](const SlotRef& r) {
      return !(slots_[r.sid].occupied && slots_[r.sid].gen == r.gen);
    });
  }
}

void IndexedPoly::insert_or_add(Term term, uint64_t sig, const u128& coeff_in) {
  const u128 coeff = ring_.trunc(coeff_in);
  if (coeff == 0) {
    return;
  }
  const uint64_t h = term.hash();
  if (const auto sid_opt = table_find(term, h); sid_opt.has_value()) {
    const uint32_t sid = *sid_opt;
    PolySlot& slot = slots_[sid];
    const u128 new_c = ring_.add(slot.coeff, coeff);
    if (new_c != 0) {
      slot.coeff = new_c;
      return;
    }
    table_erase(slot.term, slot.hash);
    const Term removed_term = std::move(slot.term);
    slot.term = Term::empty();
    slot.coeff = 0;
    slot.sig = 0;
    slot.hash = 0;
    slot.occupied = false;
    slot.gen += 1U;
    free_slots_.push_back(sid);
    --active_count_;
    for (VarId u : removed_term.vars()) {
      dec_var_count(u);
    }
    return;
  }

  uint32_t sid = 0;
  uint32_t gen = 0;
  if (!free_slots_.empty()) {
    sid = free_slots_.back();
    free_slots_.pop_back();
    gen = slots_[sid].gen;
  } else {
    sid = static_cast<uint32_t>(slots_.size());
    slots_.emplace_back();
    gen = 0;
  }
  // Keep `slots_[sid].occupied == false` across `table_insert_new` so any rehash skips `sid`.
  table_insert_new(sid, h);
  PolySlot& slot = slots_[sid];
  slot.coeff = coeff;
  slot.term = std::move(term);
  slot.sig = sig;
  slot.hash = h;
  slot.gen = gen;
  slot.occupied = true;
  ++active_count_;
  for (VarId u : slot.term.vars()) {
    add_var_slot(u, sid, gen);
  }
}

Expected<std::size_t, SizeLimitExceeded> IndexedPoly::probe_size(const ProbeQuery& q) const {
  const VarId v = q.v;
  const Polynomial& rhs = *q.rhs;
  const std::size_t limit = q.limit;
  const auto idx = find_var_bucket(v);
  if (!idx.has_value()) {
    return active_count_;
  }
  const VarBucket& bucket = buckets_[*idx];
  const std::size_t cnt = bucket.count;
  if (cnt == 0U) {
    return active_count_;
  }
  const std::size_t n_rhs = rhs.terms.size();
  const std::size_t max_prod = sat_mul(cnt, n_rhs);
  const std::size_t cap = std::max<std::size_t>(sat_mul(limit, 8U), 65536U);
  if (max_prod > cap) {
    return make_unexpected(SizeLimitExceeded{max_prod, limit});
  }

  std::vector<Mono> prods;
  prods.reserve(std::min<std::size_t>(max_prod, 1'000'000U));
  for (const SlotRef& r : bucket.sids) {
    const PolySlot& slot = slots_[r.sid];
    if (!slot.occupied || slot.gen != r.gen) {
      continue;
    }
    for (const Mono& rm : rhs.terms) {
      const u128 c = ring_.mul(slot.coeff, rm.coeff);
      if (c != 0) {
        if (auto res = slot.term.union_without(v, rm.term); res.has_value()) {
          prods.push_back(Mono{c, std::move(res->first), res->second});
        }
      }
    }
  }

  sort_and_combine(prods, ring_);

  std::size_t new_len = active_count_ - cnt;
  for (const Mono& p : prods) {
    const uint64_t h = p.term.hash();
    if (const auto sid_opt = table_find(p.term, h); !sid_opt.has_value()) {
      ++new_len;
    } else if (ring_.add(slots_[*sid_opt].coeff, p.coeff) == 0) {
      --new_len;
    }
  }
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
  for (const SlotRef& r : bucket.sids) {
    const PolySlot& slot = slots_[r.sid];
    if (!slot.occupied || slot.gen != r.gen) {
      continue;
    }
    if (const auto rest = slot.term.remove_var(v); rest.has_value()) {
      const uint64_t h = rest->hash();
      if (const auto rsid = table_find(*rest, h); !rsid.has_value()) {
        ++new_len;
      } else if (ring_.add(slots_[*rsid].coeff, slot.coeff) == 0) {
        --new_len;
      }
    }
  }
  return new_len;
}

namespace {

struct NegAddition {
  Term term;
  uint64_t sig{0};
  u128 coeff{0};
};

ARISCA_NOINLINE void apply_neg_additions(
    IndexedPoly& poly,
    std::vector<NegAddition>& additions) {
  for (NegAddition& a : additions) {
    poly.insert_or_add(std::move(a.term), a.sig, a.coeff);
  }
}

}  // namespace

void IndexedPoly::neg_var(VarId v) {
  const auto idx = find_var_bucket(v);
  if (!idx.has_value()) {
    return;
  }
  const std::vector<SlotRef> raw_sids = buckets_[*idx].sids;
  std::vector<NegAddition> additions;
  additions.reserve(raw_sids.size());
  for (const SlotRef& r : raw_sids) {
    PolySlot& slot = slots_[r.sid];
    if (!slot.occupied || slot.gen != r.gen) {
      continue;
    }
    const u128 old_c = slot.coeff;
    slot.coeff = ring_.neg(old_c);
    if (auto rest = slot.term.remove_var(v); rest.has_value()) {
      const uint64_t s = rest->sig();
      additions.push_back(NegAddition{std::move(*rest), s, old_c});
    }
  }
  apply_neg_additions(*this, additions);
}

Expected<void, SizeLimitExceeded> IndexedPoly::substitute_checked(const SubstQuery& q) {
  const VarId v = q.v;
  const Polynomial& rhs = *q.rhs;
  const std::optional<std::size_t> limit = q.limit;
  auto taken = take_var_bucket(v);
  if (!taken.has_value() || taken->count == 0U) {
    return {};
  }
  VarBucket bucket = std::move(*taken);
  const std::size_t n_rhs = rhs.terms.size();
  const std::size_t max_prod = sat_mul(bucket.count, n_rhs);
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

  struct TakenMono {
    u128 coeff{0};
    Term term;
  };
  std::vector<TakenMono> taken_v;
  taken_v.reserve(bucket.count);
  for (const SlotRef& r : bucket.sids) {
    PolySlot& slot = slots_[r.sid];
    if (!slot.occupied || slot.gen != r.gen) {
      continue;
    }
    table_erase(slot.term, slot.hash);
    Term m_term = std::move(slot.term);
    const u128 m_coeff = slot.coeff;
    slot.term = Term::empty();
    slot.coeff = 0;
    slot.sig = 0;
    slot.hash = 0;
    slot.occupied = false;
    slot.gen += 1U;
    free_slots_.push_back(r.sid);
    --active_count_;

    for (VarId u : m_term.vars()) {
      if (u != v) {
        dec_var_count(u);
      }
    }
    taken_v.push_back(TakenMono{m_coeff, std::move(m_term)});
  }

  for (const TakenMono& tm : taken_v) {
    for (const Mono& rm : rhs.terms) {
      const u128 c = ring_.mul(tm.coeff, rm.coeff);
      if (c != 0) {
        if (auto res = tm.term.union_without(v, rm.term); res.has_value()) {
          insert_or_add(std::move(res->first), res->second, c);
        }
      }
    }
  }

  if (limit.has_value() && active_count_ > *limit) {
    return make_unexpected(SizeLimitExceeded{active_count_, *limit});
  }
  return {};
}

Polynomial IndexedPoly::to_polynomial() const {
  std::vector<Mono> monos;
  monos.reserve(active_count_);
  for (const PolySlot& s : slots_) {
    if (s.occupied) {
      monos.push_back(Mono{s.coeff, s.term, s.sig});
    }
  }
  sort_and_combine(monos, ring_);
  return Polynomial{std::move(monos), ring_};
}

}  // namespace arisca
