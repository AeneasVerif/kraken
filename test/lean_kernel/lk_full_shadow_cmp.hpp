// Strict structural ConstantInfo comparator & Lean 4.38.0 PersistentHashMap shadow
// helpers factored out of `lk_full_kernel_shim.cpp` so `lk_full_kernel_shim.cpp` stays
// well below the 102,400 B preflight file-size cap (R193-P2-2).
// Included inside `lk_full_kernel_shim.cpp` after `lk_c0_to_lean_persistent` / `lk_c0_to_lean_temp`.

#pragma once

/* Thread-stack-derived `ScopedNatDepth` cap in 1024-frame units (`0` -> default 24,576 on
 * <= 8 MiB stacks; ~248 on 64 MiB shell worker, ~504 -> 516,096 frames on 128 MiB worker).
 * Cached `thread_local` so the `pthread` stack query runs once per thread. */
static inline uint32_t lk_thread_nat_depth_cap_k10() noexcept {
  static thread_local uint32_t cached = 0xFFFFFFFFu;
  if (cached != 0xFFFFFFFFu) return cached;
  size_t ssz = 0u;
#if defined(__linux__)
  pthread_attr_t attr;
  if (pthread_getattr_np(pthread_self(), &attr) == 0) {
    if (pthread_attr_getstacksize(&attr, &ssz) != 0) ssz = 0u;
    pthread_attr_destroy(&attr);
  }
#elif defined(__APPLE__)
  ssz = pthread_get_stacksize_np(pthread_self());
#endif
  uint32_t cap_k10 = 0u;
  constexpr size_t kDefaultStackBytes = 8u * 1024u * 1024u;
  constexpr size_t kReserveBytes = 2u * 1024u * 1024u;
  if (ssz > kDefaultStackBytes) {
    size_t frames = (ssz - kReserveBytes) / 256u;
    size_t k10 = frames / 1024u;
    if (k10 > 1023u) k10 = 1023u;
    cap_k10 = (uint32_t)k10;
  }
  cached = cap_k10;
  return cap_k10;
}

/* ---- Strict Structural ConstantInfo Comparator (full-shadow & !do_check overwrite diff) ---- */

static bool lk_cmp_name_list(uint64_t a, uint64_t b) {
  while ((a & 1ULL) == 0ULL && (b & 1ULL) == 0ULL) {
    if (lk_name_eq(nullptr, lk_ctor_get(a, 0u), lk_ctor_get(b, 0u)) != 1u) return false;
    a = lk_ctor_get(a, 1u);
    b = lk_ctor_get(b, 1u);
  }
  return ((a & 1ULL) != 0ULL && (b & 1ULL) != 0ULL);
}

static bool lk_cmp_reducibility_hints(uint64_t a, uint64_t b) {
  if (a == b) return true;
  bool sa = (a & 1ULL) != 0ULL;
  bool sb = (b & 1ULL) != 0ULL;
  if (sa || sb) return false;
  if (lk_obj_tag(a) != lk_obj_tag(b)) return false;
  /* ReducibilityHints.regular (tag 2, 0 objs, 4-byte uint32 height at +8). */
  if (lk_obj_tag(a) == 2u) {
    uint32_t ha = *(const uint32_t*)((const uint8_t*)(uintptr_t)a + 8u);
    uint32_t hb = *(const uint32_t*)((const uint8_t*)(uintptr_t)b + 8u);
    return ha == hb;
  }
  return true;
}

static bool lk_cmp_cinfo_exact(void* rt, uint64_t ours, uint64_t up, bool log_diff = true) {
  if (ours == 0ULL || up == 0ULL) return false;
  u32 k = lk_cinfo_kind(ours);
  if (k != lk_cinfo_kind(up)) {
    if (log_diff) {
      fprintf(stderr, "CMP_DIFF kind %u vs %u\n", (unsigned)k, (unsigned)lk_cinfo_kind(up));
    }
    return false;
  }
  uint64_t ov = lk_cinfo_val(ours);
  uint64_t uv = lk_cinfo_val(up);
  uint64_t onm = lk_ctor_get(lk_ctor_get(ov, 0u), 0u);
  uint64_t unm = lk_ctor_get(lk_ctor_get(uv, 0u), 0u);
  if (lk_name_eq(nullptr, onm, unm) != 1u) {
    if (log_diff) fprintf(stderr, "CMP_DIFF cinfo_name kind=%u\n", (unsigned)k);
    return false;
  }
  if (!lk_cmp_name_list(lk_cinfo_lparams(ours), lk_cinfo_lparams(up))) {
    if (log_diff) fprintf(stderr, "CMP_DIFF lparams kind=%u\n", (unsigned)k);
    return false;
  }
  bool ty_ok = (lk_fk_expr_equal(rt, lk_cinfo_type(ours), lk_cinfo_type(up)) == 1u);
  if (!ty_ok) {
    if (log_diff) {
      u32 eqv = lk_fk_expr_eqv(rt, lk_cinfo_type(ours), lk_cinfo_type(up));
      fprintf(stderr, "CMP_DIFF type kind=%u eqv=%u\n", (unsigned)k, (unsigned)eqv);
      if (lk_is_debug()) {
        lean_object* o1 = lk_c0_to_lean_persistent(lk_cinfo_type(ours));
        lean_object* o2 = lk_c0_to_lean_persistent(lk_cinfo_type(up));
        lean_inc(o1); lean_inc(o2);
        LkObjRet s1(l_Lean_Expr_dbgToString___boxed(o1));
        LkObjRet s2(l_Lean_Expr_dbgToString___boxed(o2));
        fprintf(stderr, "  OURS: %s\n  UP:   %s\n", lean_string_cstr(s1.m_obj), lean_string_cstr(s2.m_obj));
      }
    }
    return false;
  }
  if (k == 0u) {
    return lk_ax_val_is_unsafe(ov) == lk_ax_val_is_unsafe(uv);
  } else if (k == 1u) {
    return lk_defn_val_safety(ov) == lk_defn_val_safety(uv) &&
           lk_fk_expr_equal(rt, lk_defn_val_value(ov), lk_defn_val_value(uv)) == 1u &&
           lk_cmp_reducibility_hints(lk_ctor_get(ov, 2u), lk_ctor_get(uv, 2u)) &&
           lk_cmp_name_list(lk_ctor_get(ov, 3u), lk_ctor_get(uv, 3u));
  } else if (k == 2u) {
    return lk_fk_expr_equal(rt, lk_thm_val_value(ov), lk_thm_val_value(uv)) == 1u &&
           lk_cmp_name_list(lk_ctor_get(ov, 2u), lk_ctor_get(uv, 2u));
  } else if (k == 3u) {
    uint8_t o_uns = *(const uint8_t*)((const uint8_t*)(uintptr_t)ov + 32u);
    uint8_t u_uns = *(const uint8_t*)((const uint8_t*)(uintptr_t)uv + 32u);
    return o_uns == u_uns &&
           lk_fk_expr_equal(rt, lk_opaque_val_value(ov), lk_opaque_val_value(uv)) == 1u &&
           lk_cmp_name_list(lk_ctor_get(ov, 2u), lk_ctor_get(uv, 2u));
  } else if (k == 4u) {
    return lk_quot_val_kind(ov) == lk_quot_val_kind(uv);
  } else if (k == 5u) {
    return lk_unbox(lk_induct_val_nparams(ov)) == lk_unbox(lk_induct_val_nparams(uv)) &&
           lk_unbox(lk_induct_val_nindices(ov)) == lk_unbox(lk_induct_val_nindices(uv)) &&
           lk_unbox(lk_induct_val_nnested(ov)) == lk_unbox(lk_induct_val_nnested(uv)) &&
           lk_induct_val_is_rec(ov) == lk_induct_val_is_rec(uv) &&
           lk_induct_val_is_unsafe(ov) == lk_induct_val_is_unsafe(uv) &&
           lk_induct_val_is_impredicative(ov) == lk_induct_val_is_impredicative(uv) &&
           lk_induct_val_is_k(ov) == lk_induct_val_is_k(uv) &&
           lk_induct_val_has_projections(ov) == lk_induct_val_has_projections(uv) &&
           lk_induct_val_has_eta(ov) == lk_induct_val_has_eta(uv) &&
           lk_induct_val_has_large_elim(ov) == lk_induct_val_has_large_elim(uv) &&
           lk_cmp_name_list(lk_induct_val_all(ov), lk_induct_val_all(uv)) &&
           lk_cmp_name_list(lk_induct_val_ctors(ov), lk_induct_val_ctors(uv));
  } else if (k == 6u) {
    return lk_name_eq(nullptr, lk_ctor_val_induct(ov), lk_ctor_val_induct(uv)) == 1u &&
           lk_unbox(lk_ctor_val_cidx(ov)) == lk_unbox(lk_ctor_val_cidx(uv)) &&
           lk_unbox(lk_ctor_val_nparams(ov)) == lk_unbox(lk_ctor_val_nparams(uv)) &&
           lk_unbox(lk_ctor_val_nfields(ov)) == lk_unbox(lk_ctor_val_nfields(uv)) &&
           lk_ctor_val_is_unsafe(ov) == lk_ctor_val_is_unsafe(uv);
  } else if (k == 7u) {
    if (lk_unbox(lk_rec_val_nparams(ov)) != lk_unbox(lk_rec_val_nparams(uv)) ||
        lk_unbox(lk_rec_val_nindices(ov)) != lk_unbox(lk_rec_val_nindices(uv)) ||
        lk_unbox(lk_rec_val_nmotives(ov)) != lk_unbox(lk_rec_val_nmotives(uv)) ||
        lk_unbox(lk_rec_val_nminors(ov)) != lk_unbox(lk_rec_val_nminors(uv)) ||
        lk_rec_val_k(ov) != lk_rec_val_k(uv) ||
        lk_rec_val_is_unsafe(ov) != lk_rec_val_is_unsafe(uv) ||
        !lk_cmp_name_list(lk_rec_val_all(ov), lk_rec_val_all(uv))) {
      if (log_diff) {
        fprintf(stderr, "CMP_DIFF rec hdr k=%u/%u\n",
                (unsigned)lk_rec_val_k(ov), (unsigned)lk_rec_val_k(uv));
      }
      return false;
    }
    uint64_t r1 = lk_rec_val_rules(ov), r2 = lk_rec_val_rules(uv);
    while ((r1 & 1ULL) == 0ULL && (r2 & 1ULL) == 0ULL) {
      uint64_t x1 = lk_ctor_get(r1, 0u), x2 = lk_ctor_get(r2, 0u);
      if (lk_name_eq(nullptr, lk_rec_rule_ctor(x1), lk_rec_rule_ctor(x2)) != 1u ||
          lk_unbox(lk_rec_rule_nfields(x1)) != lk_unbox(lk_rec_rule_nfields(x2)) ||
          lk_fk_expr_equal(rt, lk_rec_rule_rhs(x1), lk_rec_rule_rhs(x2)) != 1u) {
        if (log_diff) {
          u32 eqv = lk_fk_expr_eqv(rt, lk_rec_rule_rhs(x1), lk_rec_rule_rhs(x2));
          fprintf(stderr, "CMP_DIFF rec rule rhs eqv=%u\n", (unsigned)eqv);
        }
        return false;
      }
      r1 = lk_ctor_get(r1, 1u);
      r2 = lk_ctor_get(r2, 1u);
    }
    return ((r1 & 1ULL) != 0ULL && (r2 & 1ULL) != 0ULL);
  }
  return false;
}

#ifdef LK_MODE_FULL_SHADOW
static uint64_t lk_phm_count_node(lean_object* node) {
  if (!node || lean_is_scalar(node)) return 0ULL;
  unsigned tag = lean_obj_tag(node);
  if (tag == 1u /* PersistentHashMap.Node.collision */) {
    return (uint64_t)lean_array_size(lean_ctor_get(node, 0u));
  }
  if (tag != 0u /* PersistentHashMap.Node.entries */) return 0ULL;
  lean_object* arr = lean_ctor_get(node, 0u);
  size_t n = lean_array_size(arr);
  uint64_t cnt = 0ULL;
  for (size_t i = 0; i < n; i++) {
    lean_object* e = lean_array_get_core(arr, i);
    if (lean_is_scalar(e)) continue; /* Entry.null = box(2) */
    unsigned et = lean_obj_tag(e);
    if (et == 0u /* Entry.entry */) {
      cnt += 1ULL;
    } else if (et == 1u /* Entry.ref */) {
      cnt += lk_phm_count_node(lean_ctor_get(e, 0u));
    }
  }
  return cnt;
}

/* O(k log_32 N) delta count of entries added to `PersistentHashMap` (`after` vs `before`).
 * Shares unmodified subtrees via pointer equality so symmetric constant-set cardinality parity
 * (`|ours_added| == |upstream_added|`) runs in nanoseconds per `add_decl`. */
static int64_t lk_phm_count_delta(lean_object* after, lean_object* before) {
  if (after == before) return 0LL;
  if (!before || lean_is_scalar(before)) return (int64_t)lk_phm_count_node(after);
  if (!after || lean_is_scalar(after)) return -(int64_t)lk_phm_count_node(before);
  if (lean_obj_tag(after) == 0u && lean_obj_tag(before) == 0u) {
    lean_object* aa = lean_ctor_get(after, 0u);
    lean_object* ba = lean_ctor_get(before, 0u);
    if (aa == ba) return 0LL;
    size_t na = lean_array_size(aa);
    size_t nb = lean_array_size(ba);
    if (na == nb) {
      int64_t delta = 0LL;
      for (size_t i = 0; i < na; i++) {
        lean_object* ae = lean_array_get_core(aa, i);
        lean_object* be = lean_array_get_core(ba, i);
        if (ae == be) continue;
        if (!lean_is_scalar(ae) && !lean_is_scalar(be) &&
            lean_obj_tag(ae) == 1u && lean_obj_tag(be) == 1u) {
          delta += lk_phm_count_delta(lean_ctor_get(ae, 0u), lean_ctor_get(be, 0u));
          continue;
        }
        int64_t ca = lean_is_scalar(ae) ? 0LL
            : (lean_obj_tag(ae) == 0u ? 1LL
               : (lean_obj_tag(ae) == 1u ? (int64_t)lk_phm_count_node(lean_ctor_get(ae, 0u)) : 0LL));
        int64_t cb = lean_is_scalar(be) ? 0LL
            : (lean_obj_tag(be) == 0u ? 1LL
               : (lean_obj_tag(be) == 1u ? (int64_t)lk_phm_count_node(lean_ctor_get(be, 0u)) : 0LL));
        delta += (ca - cb);
      }
      return delta;
    }
  }
  return (int64_t)lk_phm_count_node(after) - (int64_t)lk_phm_count_node(before);
}
#endif

/* Exact read-only Lean 4.38.0 PersistentHashMap lookup (borrowed ConstantInfo* or nullptr). */
static lean_object* lk_phm_find(lean_object* root, lean_object* name) {
  if (!name) return nullptr;
  uint64_t h = lean_is_scalar(name) ? 1723ULL : lean_ctor_get_uint64(name, 2u * sizeof(void*));
  lean_object* node = root;
  for (unsigned depth = 0u; depth < 14u; depth++) {
    if (!node || lean_is_scalar(node)) return nullptr;
    unsigned tag = lean_obj_tag(node);
    if (tag == 0u /* PersistentHashMap.Node.entries */) {
      lean_object* arr = lean_ctor_get(node, 0u);
      size_t j = (size_t)(h & 31ULL);
      if (j >= lean_array_size(arr)) return nullptr;
      lean_object* e = lean_array_get_core(arr, j);
      if (!e || lean_is_scalar(e)) return nullptr;
      unsigned et = lean_obj_tag(e);
      if (et == 0u /* Entry.entry */) {
        lean_object* ek = lean_ctor_get(e, 0u);
        return (ek && lean_name_eq(ek, name) != 0u) ? lean_ctor_get(e, 1u) : nullptr;
      }
      if (et != 1u /* Entry.ref */) return nullptr;
      node = lean_ctor_get(e, 0u);
      h >>= 5u;
    } else if (tag == 1u /* PersistentHashMap.Node.collision */) {
      lean_object* ks = lean_ctor_get(node, 0u);
      lean_object* vs = lean_ctor_get(node, 1u);
      size_t n = lean_array_size(ks);
      if (n != lean_array_size(vs)) return nullptr;
      for (size_t i = 0u; i < n; i++) {
        lean_object* ek = lean_array_get_core(ks, i);
        if (ek && lean_name_eq(ek, name) != 0u) return lean_array_get_core(vs, i);
      }
      return nullptr;
    } else {
      return nullptr;
    }
  }
  return nullptr;
}
