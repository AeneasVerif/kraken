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

void sort_and_combine(std::vector<Mono>& items, u128 mask) {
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
    u128 c = items[i].coeff & mask;
    std::size_t j = i + 1U;
    while (j < n && items[j].term == items[i].term) {
      c = c_add(c, items[j].coeff, mask);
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
    u128 mask) {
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
      const u128 c = c_add(a[i].coeff, b[j].coeff, mask);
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
  switch (s.size()) {
    case 0:
      return t;
    case 1:
      t.storage_.emplace<1>(std::array<VarId, 1>{s[0]});
      return t;
    case 2:
      t.storage_.emplace<2>(std::array<VarId, 2>{s[0], s[1]});
      return t;
    case 3:
      t.storage_.emplace<3>(std::array<VarId, 3>{s[0], s[1], s[2]});
      return t;
    case 4:
      t.storage_.emplace<4>(std::array<VarId, 4>{s[0], s[1], s[2], s[3]});
      return t;
    case 5:
      t.storage_.emplace<5>(std::array<VarId, 5>{s[0], s[1], s[2], s[3], s[4]});
      return t;
    case 6:
      t.storage_.emplace<6>(std::array<VarId, 6>{s[0], s[1], s[2], s[3], s[4], s[5]});
      return t;
    default:
      t.storage_.emplace<7>(std::vector<VarId>(s.begin(), s.end()));
      return t;
  }
}

Term Term::from_unsorted(std::vector<VarId> vars) {
  std::sort(vars.begin(), vars.end());
  vars.erase(std::unique(vars.begin(), vars.end()), vars.end());
  if (vars.size() <= TERM_INLINE_CAP) {
    return from_sorted_dedup_span(vars);
  }
  Term t;
  t.storage_.emplace<7>(std::move(vars));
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
  t.storage_.emplace<7>(std::move(out));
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

Polynomial Polynomial::from_constant(u128 c, u128 mask) {
  c &= mask;
  if (c == 0) {
    return zero(mask);
  }
  return Polynomial{{Mono{c, Term::empty(), 0ULL}}, mask};
}

Polynomial Polynomial::from_var(VarId v, u128 c, u128 mask) {
  c &= mask;
  if (c == 0) {
    return zero(mask);
  }
  return Polynomial{{Mono{c, Term::single(v), sigbit(v)}}, mask};
}

Polynomial Polynomial::from_raw_monos(std::vector<Mono> items, u128 mask) {
  std::erase_if(items, [mask](const Mono& m) {
    return (m.coeff & mask) == 0 || m.term.has_ha_vanish();
  });
  sort_and_combine(items, mask);
  return Polynomial{std::move(items), mask};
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
  return Polynomial{merge_sorted(terms, rhs.terms, mask), mask};
}

Polynomial Polynomial::sub(const Polynomial& rhs) const {
  return add(rhs.negated());
}

Polynomial Polynomial::negated() const {
  std::vector<Mono> out;
  out.reserve(terms.size());
  for (const Mono& m : terms) {
    const u128 c = c_neg(m.coeff, mask);
    if (c != 0) {
      out.push_back(Mono{c, m.term, m.sig});
    }
  }
  return Polynomial{std::move(out), mask};
}

Polynomial Polynomial::scale(u128 k) const {
  k &= mask;
  if (k == 0 || is_zero()) {
    return zero(mask);
  }
  std::vector<Mono> out;
  out.reserve(terms.size());
  for (const Mono& m : terms) {
    const u128 c = c_mul(m.coeff, k, mask);
    if (c != 0) {
      out.push_back(Mono{c, m.term, m.sig});
    }
  }
  return Polynomial{std::move(out), mask};
}

Polynomial Polynomial::mul(const Polynomial& rhs) const {
  if (is_zero() || rhs.is_zero()) {
    return zero(mask);
  }
  std::vector<Mono> prods;
  const std::size_t max_prod = sat_mul(terms.size(), rhs.terms.size());
  prods.reserve(std::min<std::size_t>(max_prod, 1'000'000U));
  for (const Mono& m1 : terms) {
    for (const Mono& m2 : rhs.terms) {
      const u128 c = c_mul(m1.coeff, m2.coeff, mask);
      if (c != 0) {
        if (auto res = m1.term.mul(m2.term); res.has_value()) {
          prods.push_back(Mono{c, std::move(res->first), res->second});
        }
      }
    }
  }
  sort_and_combine(prods, mask);
  return Polynomial{std::move(prods), mask};
}

void Polynomial::neg_var(VarId v) {
  const uint64_t bit = sigbit(v);
  std::vector<Mono> extracted;
  for (Mono& m : terms) {
    if ((m.sig & bit) != 0ULL) {
      if (auto rest = m.term.remove_var(v); rest.has_value()) {
        const uint64_t sig_rest = rest->sig();
        extracted.push_back(Mono{m.coeff, std::move(*rest), sig_rest});
        m.coeff = c_neg(m.coeff, mask);
      }
    }
  }
  if (extracted.empty()) {
    return;
  }
  std::erase_if(terms, [](const Mono& m) { return m.coeff == 0; });
  sort_and_combine(extracted, mask);
  terms = merge_sorted(terms, extracted, mask);
}

void Polynomial::neg_self() {
  *this = from_constant(1, mask).sub(*this);
}

Expected<void, SizeLimitExceeded> Polynomial::substitute_by_poly_checked(
    VarId v,
    const Polynomial& rhs,
    std::optional<std::size_t> limit) {
  const uint64_t bit = sigbit(v);
  const std::size_t n_rhs = rhs.terms.size();
  const std::optional<std::size_t> prod_cap =
      limit.has_value()
          ? std::optional<std::size_t>(std::max<std::size_t>(sat_mul(*limit, 8U), 65536U))
          : std::nullopt;

  std::vector<std::size_t> hit_indices;
  std::vector<Mono> prods;

  for (std::size_t idx = 0; idx < terms.size(); ++idx) {
    const Mono& m = terms[idx];
    if ((m.sig & bit) != 0ULL && m.term.contains(v)) {
      hit_indices.push_back(idx);
      if (prod_cap.has_value()) {
        const std::size_t next_sz = sat_add(prods.size(), n_rhs);
        if (next_sz > *prod_cap) {
          return make_unexpected(SizeLimitExceeded{next_sz, *limit});
        }
      }
      for (const Mono& r : rhs.terms) {
        const u128 c = c_mul(m.coeff, r.coeff, mask);
        if (c != 0) {
          if (auto res = m.term.union_without(v, r.term); res.has_value()) {
            prods.push_back(Mono{c, std::move(res->first), res->second});
          }
        }
      }
    }
  }

  if (hit_indices.empty()) {
    return {};
  }

  sort_and_combine(prods, mask);

  std::vector<Mono> out;
  out.reserve(std::min<std::size_t>(
      sat_add(terms.size() - hit_indices.size(), prods.size()),
      1'000'000U));
  std::size_t i = 0;
  std::size_t hp = 0;
  std::size_t j = 0;

  while (i < terms.size() && j < prods.size()) {
    if (hp < hit_indices.size() && i == hit_indices[hp]) {
      ++i;
      ++hp;
      continue;
    }
    if (terms[i].term < prods[j].term) {
      out.push_back(terms[i]);
      ++i;
    } else if (prods[j].term < terms[i].term) {
      out.push_back(std::move(prods[j]));
      ++j;
    } else {
      const u128 c = c_add(terms[i].coeff, prods[j].coeff, mask);
      if (c != 0) {
        out.push_back(Mono{c, std::move(prods[j].term), prods[j].sig});
      }
      ++i;
      ++j;
    }
  }
  while (i < terms.size()) {
    if (hp < hit_indices.size() && i == hit_indices[hp]) {
      ++i;
      ++hp;
      continue;
    }
    out.push_back(terms[i]);
    ++i;
  }
  while (j < prods.size()) {
    out.push_back(std::move(prods[j]));
    ++j;
  }

  if (limit.has_value() && out.size() > *limit) {
    return make_unexpected(SizeLimitExceeded{out.size(), *limit});
  }
  terms = std::move(out);
  return {};
}

IndexedPoly IndexedPoly::zero(u128 mask) {
  IndexedPoly ip;
  ip.mask_ = mask;
  return ip;
}

IndexedPoly IndexedPoly::from_polynomial(Polynomial p) {
  IndexedPoly ip = IndexedPoly::zero(p.mask);
  ip.slots_.reserve(p.terms.size());
  for (Mono& m : p.terms) {
    ip.insert_or_add(std::move(m.term), m.sig, m.coeff);
  }
  return ip;
}

bool IndexedPoly::contains_var(VarId v) const noexcept {
  const auto idx = by_var_.find_idx(v);
  return idx.has_value() && by_var_.at_idx(*idx).count > 0U;
}

std::size_t IndexedPoly::occ_count(VarId v) const noexcept {
  const auto idx = by_var_.find_idx(v);
  return idx.has_value() ? by_var_.at_idx(*idx).count : 0U;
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
  if (const auto idx = by_var_.find_idx(v); idx.has_value()) {
    VarBucket& bucket = by_var_.at_idx(*idx);
    if (bucket.count > 0U) {
      --bucket.count;
      if (bucket.count == 0U) {
        by_var_.erase(v);
      }
    }
  }
}

void IndexedPoly::add_var_slot(VarId v, uint32_t sid, uint32_t gen) {
  VarBucket& bucket = by_var_.get_or_emplace_with(v, []() { return VarBucket{}; });
  ++bucket.count;
  bucket.sids.push_back(SlotRef{sid, gen});
  if (bucket.sids.size() > sat_add(sat_mul(bucket.count, 2U), 16U)) {
    std::erase_if(bucket.sids, [this](const SlotRef& r) {
      return !(slots_[r.sid].occupied && slots_[r.sid].gen == r.gen);
    });
  }
}

void IndexedPoly::insert_or_add(Term term, uint64_t sig, u128 coeff) {
  coeff &= mask_;
  if (coeff == 0) {
    return;
  }
  const uint64_t h = term.hash();
  if (const auto sid_opt = table_find(term, h); sid_opt.has_value()) {
    const uint32_t sid = *sid_opt;
    PolySlot& slot = slots_[sid];
    const u128 new_c = c_add(slot.coeff, coeff, mask_);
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

Expected<std::size_t, SizeLimitExceeded> IndexedPoly::probe_size(
    VarId v,
    const Polynomial& rhs,
    std::size_t limit) const {
  const auto idx = by_var_.find_idx(v);
  if (!idx.has_value()) {
    return active_count_;
  }
  const VarBucket& bucket = by_var_.at_idx(*idx);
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
      const u128 c = c_mul(slot.coeff, rm.coeff, mask_);
      if (c != 0) {
        if (auto res = slot.term.union_without(v, rm.term); res.has_value()) {
          prods.push_back(Mono{c, std::move(res->first), res->second});
        }
      }
    }
  }

  sort_and_combine(prods, mask_);

  std::size_t new_len = active_count_ - cnt;
  for (const Mono& p : prods) {
    const uint64_t h = p.term.hash();
    if (const auto sid_opt = table_find(p.term, h); !sid_opt.has_value()) {
      ++new_len;
    } else if (c_add(slots_[*sid_opt].coeff, p.coeff, mask_) == 0) {
      --new_len;
    }
  }
  if (new_len > limit) {
    return make_unexpected(SizeLimitExceeded{new_len, limit});
  }
  return new_len;
}

std::size_t IndexedPoly::probe_neg_var_size(VarId v) const {
  const auto idx = by_var_.find_idx(v);
  if (!idx.has_value()) {
    return active_count_;
  }
  const VarBucket& bucket = by_var_.at_idx(*idx);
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
      } else if (c_add(slots_[*rsid].coeff, slot.coeff, mask_) == 0) {
        --new_len;
      }
    }
  }
  return new_len;
}

void IndexedPoly::neg_var(VarId v) {
  const auto idx = by_var_.find_idx(v);
  if (!idx.has_value()) {
    return;
  }
  const std::vector<SlotRef> raw_sids = by_var_.at_idx(*idx).sids;
  struct Addition {
    Term term;
    uint64_t sig{0};
    u128 coeff{0};
  };
  std::vector<Addition> additions;
  for (const SlotRef& r : raw_sids) {
    PolySlot& slot = slots_[r.sid];
    if (!slot.occupied || slot.gen != r.gen) {
      continue;
    }
    const u128 old_c = slot.coeff;
    slot.coeff = c_neg(old_c, mask_);
    if (auto rest = slot.term.remove_var(v); rest.has_value()) {
      const uint64_t s = rest->sig();
      additions.push_back(Addition{std::move(*rest), s, old_c});
    }
  }
  for (Addition& a : additions) {
    insert_or_add(std::move(a.term), a.sig, a.coeff);
  }
}

Expected<void, SizeLimitExceeded> IndexedPoly::substitute_checked(
    VarId v,
    const Polynomial& rhs,
    std::optional<std::size_t> limit) {
  auto taken = by_var_.take(v);
  if (!taken.has_value() || taken->count == 0U) {
    return {};
  }
  VarBucket bucket = std::move(*taken);
  const std::size_t n_rhs = rhs.terms.size();
  const std::size_t max_prod = sat_mul(bucket.count, n_rhs);
  if (limit.has_value()) {
    const std::size_t cap = std::max<std::size_t>(sat_mul(*limit, 8U), 65536U);
    if (max_prod > cap) {
      by_var_.insert_or_assign(v, std::move(bucket));
      return make_unexpected(SizeLimitExceeded{max_prod, *limit});
    }
  }

  std::vector<Mono> prods;
  prods.reserve(std::min<std::size_t>(max_prod, 1'000'000U));
  for (const SlotRef& r : bucket.sids) {
    PolySlot& slot = slots_[r.sid];
    if (!slot.occupied || slot.gen != r.gen) {
      continue;
    }
    table_erase(slot.term, slot.hash);
    const Term m_term = std::move(slot.term);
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
    for (const Mono& rm : rhs.terms) {
      const u128 c = c_mul(m_coeff, rm.coeff, mask_);
      if (c != 0) {
        if (auto res = m_term.union_without(v, rm.term); res.has_value()) {
          prods.push_back(Mono{c, std::move(res->first), res->second});
        }
      }
    }
  }

  sort_and_combine(prods, mask_);
  for (Mono& p : prods) {
    insert_or_add(std::move(p.term), p.sig, p.coeff);
  }

  if (limit.has_value() && active_count_ > *limit) {
    return make_unexpected(SizeLimitExceeded{active_count_, *limit});
  }
  return {};
}

void IndexedPoly::substitute_with_partner(VarId v, std::span<const CheckerRhsTerm> rhs) {
  auto taken = by_var_.take(v);
  if (!taken.has_value() || taken->count == 0U) {
    return;
  }
  const VarBucket bucket = std::move(*taken);
  const std::size_t max_prod = sat_mul(bucket.count, rhs.size());
  std::vector<Mono> prods;
  prods.reserve(std::min<std::size_t>(max_prod, 1'000'000U));

  for (const SlotRef& r : bucket.sids) {
    PolySlot& slot = slots_[r.sid];
    if (!slot.occupied || slot.gen != r.gen) {
      continue;
    }
    table_erase(slot.term, slot.hash);
    const Term m_term = std::move(slot.term);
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
    for (const CheckerRhsTerm& rt : rhs) {
      const u128 c = c_mul(m_coeff, rt.coeff, mask_);
      if (c == 0) {
        continue;
      }
      bool van = false;
      for (VarId p : rt.vanish_partners) {
        if (m_term.contains(p)) {
          van = true;
          break;
        }
      }
      if (!van) {
        // Checker symbols are non-negative `2*net`; `vanish_partners` handles HA-partner vanishing.
        auto merged = merge_terms_impl(m_term.vars(), rt.term.vars(), v, false);
        if (merged.has_value()) {
          prods.push_back(Mono{c, std::move(merged->first), merged->second});
        }
      }
    }
  }

  sort_and_combine(prods, mask_);
  for (Mono& p : prods) {
    insert_or_add(std::move(p.term), p.sig, p.coeff);
  }
}

Polynomial IndexedPoly::to_polynomial() const {
  std::vector<Mono> monos;
  monos.reserve(active_count_);
  for (const PolySlot& s : slots_) {
    if (s.occupied) {
      monos.push_back(Mono{s.coeff, s.term, s.sig});
    }
  }
  sort_and_combine(monos, mask_);
  return Polynomial{std::move(monos), mask_};
}

}  // namespace arisca
