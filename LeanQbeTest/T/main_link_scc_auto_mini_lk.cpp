// Miniature 3-way mutually recursive Lean-kernel SCC (`whnf <-> infer <-> defeq`)
// intentionally declared out of topological order to exercise Tarjan `sccOrder`
// condensation and automated `MainLinkSccAuto` budget + `ChunkTables` synthesis.

extern "C" {

u64 lookup_const(u64 id);
u64 fact_rec(u64 n);
u64 whnf(u64 tag, u64 arg, u64 fuel);
u64 infer(u64 tag, u64 arg, u64 fuel);
u64 defeq(u64 a, u64 b, u64 fuel);

// Top-level acyclic entrypoint (placed FIRST so Tarjan must move it LAST)
u64 check_expr(u64 tag, u64 arg, u64 fuel) {
  u64 ty = infer(tag, arg, fuel);
  u64 eq = defeq(arg, ty, fuel);
  return eq + fact_rec(fuel & 3ULL) + lookup_const(tag);
}

// 3-function mutually recursive SCC: whnf <-> infer <-> defeq
u64 whnf(u64 tag, u64 arg, u64 fuel) {
  if (fuel == 0ULL) {
    return arg;
  }
  if (tag == 0ULL) {
    return lookup_const(arg);
  }
  u64 ty = infer(0ULL, arg, fuel - 1ULL);
  return whnf(tag - 1ULL, ty, fuel - 1ULL);
}

u64 infer(u64 tag, u64 arg, u64 fuel) {
  if (fuel == 0ULL) {
    return 0ULL;
  }
  if (tag == 0ULL) {
    return lookup_const(arg) + 1ULL;
  }
  u64 w = whnf(tag - 1ULL, arg, fuel - 1ULL);
  return defeq(w, arg, fuel - 1ULL) + w;
}

u64 defeq(u64 a, u64 b, u64 fuel) {
  if (a == b) {
    return 1ULL;
  }
  if (fuel == 0ULL) {
    return 0ULL;
  }
  u64 wa = whnf(1ULL, a, fuel - 1ULL);
  u64 tb = infer(1ULL, b, fuel - 1ULL);
  return defeq(wa, tb, fuel - 1ULL);
}

// Self-recursive singleton SCC (must classify as `.recBudgetSCC`, NOT `.acyc`)
u64 fact_rec(u64 n) {
  if (n <= 1ULL) {
    return 1ULL;
  }
  return n * fact_rec(n - 1ULL);
}

// Acyclic leaf helper (placed LAST so Tarjan must move it BEFORE the SCC)
u64 lookup_const(u64 id) {
  return (id * 3ULL) + 7ULL;
}

} // extern "C"
