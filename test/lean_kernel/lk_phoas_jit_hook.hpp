// Mode-V `LeanQbe.T.Native.evalQbe3Wp` kernel hook factored out of `lk_full_kernel_shim.cpp`
// so `lk_full_kernel_shim.cpp` stays well below the 102,400 B preflight file-size cap.
// Included inside `lk_full_kernel_shim.cpp` after `lk_fk_strip_mdata_u64` / `LkFkAccelCtx`.

#pragma once

static void lk_qbe3wp_init_names(void) {
  lean_object* nm_nat_ns = lean_name_mk_string(lean_box(0), lean_mk_string("LeanQbe"));
  nm_nat_ns = lean_name_mk_string(nm_nat_ns, lean_mk_string("T"));
  nm_nat_ns = lean_name_mk_string(nm_nat_ns, lean_mk_string("Native"));
  lean_inc(nm_nat_ns);
  g_nm_evalQbe3Wp = lean_name_mk_string(nm_nat_ns, lean_mk_string("evalQbe3Wp"));
  lean_mark_persistent(g_nm_evalQbe3Wp);
  lean_object* nm_q3s = lean_name_mk_string(nm_nat_ns, lean_mk_string("Qbe3WpSingleton"));
  g_expr_qbe3wp_singleton = lean_expr_mk_const(nm_q3s, lean_box(0));
  lean_mark_persistent(g_expr_qbe3wp_singleton);
}

static uint64_t lk_fk_qbe3wp_worker(
    void* rt, LkFkAccelCtx* actx, const uint64_t a[5], uint64_t hwp) {
  if (!lk_phoas_jit_eval_qbe3wp_expr || !g_expr_qbe3wp_singleton) return 0ULL;
  /* P0-2: Require `Quot` initialized & unshadowed in upstream env, ro env, and lk_env. */
  if (!lk_verify_quot_initialized(actx->upstream_env, actx->lk_env)) {
    __atomic_fetch_add(&g_lk_err_env_unpinned_cnt, 1ULL, __ATOMIC_RELAXED);
    __atomic_fetch_add(&g_lk_wp_jit_reject_cnt, 1ULL, __ATOMIC_RELAXED);
    return 0ULL;
  }
  /* P0-1: Require ground `hwp` (no fvar/mvar/levelMVar/levelParam). */
  if (lk_ro_expr_is_ground(hwp) == 0u) {
    __atomic_fetch_add(&g_lk_wp_jit_reject_cnt, 1ULL, __ATOMIC_RELAXED);
    return 0ULL;
  }

  LkFkTcStateBuf st{};
  if (lk_fk_tc_state_init(&st, rt, actx->lk_env) == 0u) return 0ULL;

  uint64_t exp_ty = (u64)(uintptr_t)g_expr_qbe3wp_singleton;
  lk_fk_inc(exp_ty);
  for (int i = 0; i < 5 && exp_ty; i++) {
    lk_fk_inc(a[i]);
    exp_ty = lk_expr_mk_app(rt, exp_ty, a[i]);
  }
  bool ok = (exp_ty != 0ULL);
  if (ok) {
    u32 ce = 0u, de = 0u;
    /* P2-7: Type-check `exp_ty` in empty `lctx` with `hooks = NULL` before `is_def_eq`. */
    uint64_t exp_sort = lk_fk_check(&st, exp_ty, LK_H_LIST_NIL, 1u, nullptr, &ce);
    if (!exp_sort || ce) {
      if (exp_sort) lk_fk_dec(rt, exp_sort);
      ok = false;
    } else {
      lk_fk_dec(rt, exp_sort);
      uint64_t h_ty = lk_fk_check(&st, hwp, LK_H_LIST_NIL, 1u, nullptr, &ce);
      if (!h_ty || ce) {
        if (h_ty) lk_fk_dec(rt, h_ty);
        ok = false;
      } else {
        u32 eq = lk_fk_is_def_eq(&st, h_ty, exp_ty, nullptr, &de);
        lk_fk_dec(rt, h_ty);
        if (eq != 1u || de) ok = false;
      }
    }
    lk_fk_dec(rt, exp_ty);
  }
  uint64_t fn_n = 0ULL;
  if (ok) {
    uint64_t f0 = lk_fk_strip_mdata_u64(a[1]);
    if (lk_ro_is_ptr(f0) && lk_ro_obj_tag(f0) == LK_H_EXPR_LIT) {
      lk_fk_inc(f0);
      fn_n = f0;
    } else {
      u32 we = 0u;
      fn_n = lk_fk_whnf(&st, a[1], nullptr, &we);
      if (!fn_n || we) ok = false;
    }
  }
  lk_fk_tc_state_destroy(&st);

  uint64_t res_c0 = 0ULL;
  if (ok) {
    LkObjRet lm(lk_c0_to_lean_temp(a[0]));
    LkObjRet lf(lk_c0_to_lean_temp(fn_n));
    LkObjRet lb0(lk_c0_to_lean_temp(a[2]));
    LkObjRet lb1(lk_c0_to_lean_temp(a[3]));
    LkObjRet lb2(lk_c0_to_lean_temp(a[4]));
    LkObjRet lhwp(lk_c0_to_lean_temp(hwp));
    LkPhoasJitCode code{};
    LkPhoasJit3BufResult r{};
    char err[256] = {0};
    LkMutexLock q3_exec_lk(&g_qbe3wp_exec_mtx);
    {
      LkMutexLock pm(&g_pool_mgr_mtx);
      __atomic_fetch_add(&g_qbe3wp_active, 1u, __ATOMIC_RELEASE);
      pthread_cond_broadcast(&g_pool_avail_cv);
    }
    t_qbe3wp_active++;
    lean_object* lres = lk_phoas_jit_eval_qbe3wp_expr(
        actx->upstream_env, 1, lm.m_obj, lf.m_obj, lb0.m_obj, lb1.m_obj, lb2.m_obj, lhwp.m_obj,
        &code, &r, err, sizeof(err));
    t_qbe3wp_active--;
    __atomic_fetch_sub(&g_qbe3wp_active, 1u, __ATOMIC_ACQ_REL);
    if (lres) {
      res_c0 = lk_fk_import_obj(rt, (uint64_t)(uintptr_t)lres);
      lean_dec(lres);
      if (res_c0) {
        __atomic_fetch_add(&g_lk_wp_jit_hit_cnt, 1ULL, __ATOMIC_RELAXED);
        if (code.cache_hit) {
          __atomic_fetch_add(&g_lk_wp_jit_cache_hit_cnt, 1ULL, __ATOMIC_RELAXED);
        }
        __atomic_fetch_add(&g_lk_wp_jit_exec_ns, r.exec_ns, __ATOMIC_RELAXED);
      }
    } else if (lk_is_debug()) {
      fprintf(stderr, "LK_QBE3WP_ERR: %s\n", err);
    }
  } else if (lk_is_debug()) {
    fprintf(stderr, "LK_QBE3WP_GATE_FAIL\n");
  }
  if (fn_n) lk_fk_dec(rt, fn_n);
  if (!res_c0) __atomic_fetch_add(&g_lk_wp_jit_reject_cnt, 1ULL, __ATOMIC_RELAXED);
  return res_c0;
}
