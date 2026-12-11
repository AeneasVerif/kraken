/* Standalone ASan/UBSan bounds & safety regression test for `lcnf_io_shim.c` (Audit R71 P2-1..3).
 * Compile and run (<1s):
 *   cc -O1 -g -fsanitize=address,undefined -fno-omit-frame-pointer -Wall -Wextra -Werror \
 *     -Itest/lcnf test/lcnf/test_lcnf_io_shim_bounds.c -o /tmp/test_lcnf_io_shim_bounds
 */
#define LCNF_MAIN_SYM test_mock_lean_main
#define main lcnf_io_shim_entry_main
#include "lcnf_io_shim.c"
#undef main

#include <assert.h>
#include <limits.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

static LcnfC0RtBlock g_rt_blk;
static u64 g_dec_cold_calls = 0ULL;
static u64 g_last_dec_cold_obj = 0ULL;
static int g_mock_mode = 0;

static u64 make_ctor_hdr(u64 tag, u64 nobj, u64 bytes, u64 rc) {
  return (tag << 56ULL) | ((nobj & 0xffULL) << 48ULL) | ((bytes & 0xffffULL) << 32ULL) |
         (rc & 0xffffffffULL);
}

static u64 make_str_hdr(u64 rc) {
  return ((u64)LCNF_STRING_TAG << 56ULL) | (rc & 0xffffffffULL);
}

typedef struct {
  u64 hdr;
  u64 fields[3];
} FakeObj32;

typedef struct {
  u64 hdr;
  u64 m_size;
  u64 m_capacity;
  u64 m_length;
  char data[64];
} FakeStrObj;

static FakeObj32 g_main_res_obj;
static FakeObj32 g_main_err_obj;
static FakeStrObj g_main_fn_str;

u64 lcnf_io_get_args(u64 rt) {
  (void)rt;
  return 1ULL;
}

void lcnf_dec_ref_cold(u64 rt, u64 o) {
  (void)rt;
  g_dec_cold_calls += 1ULL;
  g_last_dec_cold_obj = o;
}

u64 test_mock_lean_main(u64 rt, u64 args, u64 world) {
  (void)rt;
  (void)args;
  (void)world;
  memset(&g_main_res_obj, 0, sizeof(g_main_res_obj));
  memset(&g_main_err_obj, 0, sizeof(g_main_err_obj));
  memset(&g_main_fn_str, 0, sizeof(g_main_fn_str));

  switch (g_mock_mode) {
    case 0:
      return 0ULL; /* NULL result */
    case 1:
      g_main_res_obj.hdr = make_ctor_hdr(0ULL, 1ULL, 16ULL, 1ULL);
      g_main_res_obj.fields[0] = 0ULL; /* ok(NULL payload) */
      return (u64)(uintptr_t)&g_main_res_obj;
    case 2:
      g_main_res_obj.hdr = make_ctor_hdr(0ULL, 1ULL, 16ULL, 1ULL);
      g_main_res_obj.fields[0] = (7ULL << 1ULL) | 1ULL; /* ok(7) */
      return (u64)(uintptr_t)&g_main_res_obj;
    case 3:
      g_main_res_obj.hdr = make_ctor_hdr(1ULL, 1ULL, 16ULL, 1ULL);
      g_main_res_obj.fields[0] = 0ULL; /* error(NULL) */
      return (u64)(uintptr_t)&g_main_res_obj;
    case 4:
      g_main_fn_str.hdr = make_str_hdr(2ULL);
      g_main_fn_str.m_size = 5ULL;
      g_main_fn_str.m_capacity = 5ULL;
      g_main_fn_str.m_length = 4ULL;
      memcpy(g_main_fn_str.data, "open", 5U);
      g_main_err_obj.hdr = make_ctor_hdr(11ULL, 2ULL, 32ULL, 1ULL);
      g_main_err_obj.fields[0] = (u64)(uintptr_t)&g_main_fn_str;
      g_main_err_obj.fields[1] = 0ULL; /* NULL msg inside tag=11 IO.Error */
      g_main_res_obj.hdr = make_ctor_hdr(1ULL, 1ULL, 16ULL, 1ULL);
      g_main_res_obj.fields[0] = (u64)(uintptr_t)&g_main_err_obj;
      return (u64)(uintptr_t)&g_main_res_obj;
    case 5:
      g_main_res_obj.hdr = make_ctor_hdr(0ULL, 0ULL, 16ULL, 1ULL); /* malformed nobj=0 */
      return (u64)(uintptr_t)&g_main_res_obj;
    default:
      return 1ULL;
  }
}

typedef void (*StderrCallback)(void *ctx);

static void capture_stderr(StderrCallback fn, void *ctx, char *buf, size_t cap) {
  int pfd[2];
  assert(pipe(pfd) == 0);
  fflush(stderr);
  int saved = dup(STDERR_FILENO);
  assert(saved >= 0);
  assert(dup2(pfd[1], STDERR_FILENO) >= 0);
  close(pfd[1]);

  fn(ctx);
  fflush(stderr);

  assert(dup2(saved, STDERR_FILENO) >= 0);
  close(saved);

  size_t total = 0U;
  while (total + 1U < cap) {
    ssize_t n = read(pfd[0], buf + total, cap - 1U - total);
    if (n <= 0) break;
    total += (size_t)n;
  }
  close(pfd[0]);
  buf[total] = '\0';
}

static void test_p2_1_argv_bounds(void) {
  char prog[] = "prog";
  char a0[] = "alpha";
  char a1[] = "beta";
  char *argv3[] = {prog, a0, a1, NULL};
  char *argv1[] = {prog, NULL};

  lcnf_io_set_args(0, NULL);
  assert(lcnf_host_argc(0ULL) == 0ULL);
  assert(lcnf_host_argv_ptr(0ULL) == 0ULL);
  assert(lcnf_host_argv_len(0ULL) == 0ULL);
  assert(lcnf_host_argv_ptr(UINT64_MAX) == 0ULL);

  lcnf_io_set_args(-1, argv3);
  assert(lcnf_host_argc(0ULL) == 0ULL);
  assert(lcnf_host_argv_ptr(0ULL) == 0ULL);
  assert(lcnf_host_argv_len(0ULL) == 0ULL);

  lcnf_io_set_args(1, argv1);
  assert(lcnf_host_argc(0ULL) == 0ULL);
  assert(lcnf_host_argv_ptr(0ULL) == 0ULL);
  assert(lcnf_host_argv_ptr(UINT64_MAX) == 0ULL);
  assert(lcnf_host_argv_len(UINT64_MAX) == 0ULL);

  lcnf_io_set_args(3, argv3);
  assert(lcnf_host_argc(0ULL) == 2ULL);
  assert(lcnf_host_argv_ptr(0ULL) == (u64)(uintptr_t)a0);
  assert(lcnf_host_argv_len(0ULL) == 5ULL);
  assert(lcnf_host_argv_ptr(1ULL) == (u64)(uintptr_t)a1);
  assert(lcnf_host_argv_len(1ULL) == 4ULL);

  const u64 bad_indices[] = {
      2ULL,
      3ULL,
      0x7fffffffULL,
      0x80000000ULL,
      0xffffffffULL,
      0xfffffffffffffffeULL,
      UINT64_MAX,
  };
  for (size_t i = 0U; i < sizeof(bad_indices) / sizeof(bad_indices[0]); ++i) {
    assert(lcnf_host_argv_ptr(bad_indices[i]) == 0ULL);
    assert(lcnf_host_argv_len(bad_indices[i]) == 0ULL);
  }
  lcnf_io_set_args(0, NULL);
}

static void test_p2_2_wraparound_and_shifts(void) {
  /* align_page overflow & boundary checks */
  size_t page = align_page(1U);
  assert(page >= 4096U && (page & (page - 1U)) == 0U);
  assert(align_page(0U) == 0U);
  assert(align_page(SIZE_MAX) == 0U);
  assert(align_page(SIZE_MAX - 1U) == 0U);
  assert(align_page(SIZE_MAX - (page - 2U)) == 0U);
  assert(align_page(SIZE_MAX - (page - 1U)) == SIZE_MAX - (page - 1U));

  /* path_len wraparound & NULL-pointer guards */
  const char *dummy = "nonexistent_path";
  u64 out7[7];
  assert(lcnf_host_io_open((u64)(uintptr_t)dummy, (u64)SIZE_MAX, 0ULL) < 0);
  assert(lcnf_host_io_open((u64)(uintptr_t)dummy, (u64)SIZE_MAX - 1ULL, 0ULL) < 0);
  assert(lcnf_host_io_open((u64)(uintptr_t)dummy, (u64)PTRDIFF_MAX, 0ULL) < 0);
  assert(lcnf_host_io_open(0ULL, 8ULL, 0ULL) < 0);
  assert(lcnf_host_io_open(0ULL, 0ULL, 0ULL) < 0);

  assert(lcnf_host_io_stat((u64)(uintptr_t)dummy, (u64)SIZE_MAX, (u64)(uintptr_t)out7) < 0);
  assert(lcnf_host_io_stat((u64)(uintptr_t)dummy, (u64)SIZE_MAX - 1ULL, (u64)(uintptr_t)out7) < 0);
  assert(lcnf_host_io_stat((u64)(uintptr_t)dummy, (u64)PTRDIFF_MAX, (u64)(uintptr_t)out7) < 0);
  assert(lcnf_host_io_stat(0ULL, 8ULL, (u64)(uintptr_t)out7) < 0);
  assert(lcnf_host_io_stat((u64)(uintptr_t)dummy, 4ULL, 0ULL) < 0);
  assert(lcnf_host_io_read(1ULL, 0ULL, 10ULL) < 0);
  assert(lcnf_host_io_write(1ULL, 0ULL, 10ULL) < 0);

  /* Adversarial LCNF_C0RT_INIT_CHUNK & LCNF_C0RT_INIT_WORK_CAP */
  u64 rt = (u64)(uintptr_t)&g_rt_blk;
  memset(&g_rt_blk, 0, sizeof(g_rt_blk));

  assert(setenv("LCNF_C0RT_INIT_CHUNK", "18446744073709551615", 1) == 0); /* UINT64_MAX */
  assert(lcnf_host_grow_heap(rt, 4096ULL) == 0ULL);
  g_rt_blk.base.s.nchunks = 1ULL;
  assert(lcnf_host_grow_heap(rt, 4096ULL) == 0ULL);

  /* (1ULL << 62) + 4096 with sh=2 previously wrapped to 16384! */
  assert(setenv("LCNF_C0RT_INIT_CHUNK", "4611686018427392000", 1) == 0);
  g_rt_blk.base.s.nchunks = 2ULL;
  assert(lcnf_host_grow_heap(rt, 4096ULL) == 0ULL);

  assert(setenv("LCNF_C0RT_INIT_CHUNK", "9223372036854775808", 1) == 0); /* 1ULL << 63 */
  g_rt_blk.base.s.nchunks = 1ULL;
  assert(lcnf_host_grow_heap(rt, 4096ULL) == 0ULL);

  assert(unsetenv("LCNF_C0RT_INIT_CHUNK") == 0);
  memset(&g_rt_blk, 0, sizeof(g_rt_blk));
  assert(lcnf_host_grow_heap(rt, UINT64_MAX) == 0ULL);
  assert(lcnf_host_grow_heap(rt, 4096ULL) == 1ULL);

  assert(setenv("LCNF_C0RT_INIT_WORK_CAP", "18446744073709551615", 1) == 0);
  assert(lcnf_host_grow_work(rt, 64ULL) == 0ULL);
  assert(unsetenv("LCNF_C0RT_INIT_WORK_CAP") == 0);
  assert(lcnf_host_grow_work(rt, UINT64_MAX) == 0ULL);
  assert(lcnf_host_grow_work(rt, 64ULL) == 1ULL);
  lcnf_rt_free(rt);
}

typedef struct {
  u64 ptr;
  u64 len;
} PanicMsgArgs;

static void call_panic_msg(void *ctx) {
  const PanicMsgArgs *a = (const PanicMsgArgs *)ctx;
  lcnf_host_panic_msg(a->ptr, a->len);
}

static void call_print_err(void *ctx) {
  u64 obj = *(const u64 *)ctx;
  print_uncaught_io_error(obj);
}

typedef struct {
  int mode;
  int argc;
  char **argv;
  int rc;
} MainArgs;

static void call_shim_main(void *ctx) {
  MainArgs *a = (MainArgs *)ctx;
  g_mock_mode = a->mode;
  a->rc = lcnf_io_shim_entry_main(a->argc, a->argv);
}

static void test_p2_3_null_tag_len_guards(void) {
  char errbuf[512];

  /* lcnf_host_panic_msg NULL & >INT_MAX precision guards */
  PanicMsgArgs p0 = {0ULL, 0ULL};
  capture_stderr(call_panic_msg, &p0, errbuf, sizeof(errbuf));
  assert(strcmp(errbuf, "PANIC: \n") == 0);

  PanicMsgArgs p1 = {0ULL, 0x80000000ULL};
  capture_stderr(call_panic_msg, &p1, errbuf, sizeof(errbuf));
  assert(strcmp(errbuf, "PANIC: \n") == 0);

  PanicMsgArgs p2 = {(u64)(uintptr_t)"boom", 0x80000000ULL};
  capture_stderr(call_panic_msg, &p2, errbuf, sizeof(errbuf));
  assert(strcmp(errbuf, "PANIC: boom\n") == 0);

  /* drop_rt_obj NULL, scalar, rc=0/1/2 guards */
  u64 rt = (u64)(uintptr_t)&g_rt_blk;
  memset(&g_rt_blk, 0, sizeof(g_rt_blk));
  g_dec_cold_calls = 0ULL;
  drop_rt_obj(rt, 0ULL);
  drop_rt_obj(rt, 1ULL);
  assert(g_dec_cold_calls == 0ULL);

  FakeObj32 o_rc2 = {make_ctor_hdr(0ULL, 0ULL, 16ULL, 2ULL), {0ULL, 0ULL, 0ULL}};
  drop_rt_obj(rt, (u64)(uintptr_t)&o_rc2);
  assert((o_rc2.hdr & 0xffffffffULL) == 1ULL);
  assert(g_dec_cold_calls == 0ULL);

  FakeObj32 o_rc0 = {make_ctor_hdr(0ULL, 0ULL, 16ULL, 0ULL), {0ULL, 0ULL, 0ULL}};
  drop_rt_obj(rt, (u64)(uintptr_t)&o_rc0);
  assert((o_rc0.hdr & 0xffffffffULL) == 0ULL);
  assert(g_dec_cold_calls == 0ULL);

  FakeObj32 o_rc1 = {make_ctor_hdr(0ULL, 0ULL, 16ULL, 1ULL), {0ULL, 0ULL, 0ULL}};
  drop_rt_obj(rt, (u64)(uintptr_t)&o_rc1);
  assert(g_dec_cold_calls == 1ULL);
  assert(g_last_dec_cold_obj == (u64)(uintptr_t)&o_rc1);

  /* print_uncaught_io_error NULL / non-string / m_size==0 / non-ctor tag guards */
  u64 arg = 0ULL;
  capture_stderr(call_print_err, &arg, errbuf, sizeof(errbuf));
  assert(strstr(errbuf, "null") != NULL);

  arg = 7ULL;
  capture_stderr(call_print_err, &arg, errbuf, sizeof(errbuf));
  assert(strstr(errbuf, "(3)") != NULL);

  FakeStrObj str_zero = {make_str_hdr(1ULL), 0ULL, 0ULL, 0ULL, ""};
  FakeStrObj str_empty = {make_str_hdr(1ULL), 1ULL, 1ULL, 0ULL, ""};
  FakeStrObj str_ok = {make_str_hdr(1ULL), 4ULL, 4ULL, 3ULL, "foo"};
  FakeObj32 non_str = {make_ctor_hdr(5ULL, 0ULL, 16ULL, 1ULL), {0ULL, 0ULL, 0ULL}};

  FakeObj32 err_18_n0 = {make_ctor_hdr(18ULL, 0ULL, 16ULL, 1ULL), {0ULL, 0ULL, 0ULL}};
  arg = (u64)(uintptr_t)&err_18_n0;
  capture_stderr(call_print_err, &arg, errbuf, sizeof(errbuf));
  assert(strstr(errbuf, "tag=18") != NULL);

  FakeObj32 err_18_null = {make_ctor_hdr(18ULL, 1ULL, 16ULL, 1ULL), {0ULL, 0ULL, 0ULL}};
  arg = (u64)(uintptr_t)&err_18_null;
  capture_stderr(call_print_err, &arg, errbuf, sizeof(errbuf));
  assert(strstr(errbuf, "tag=18") != NULL);

  FakeObj32 err_18_nonstr = {make_ctor_hdr(18ULL, 1ULL, 16ULL, 1ULL),
                             {(u64)(uintptr_t)&non_str, 0ULL, 0ULL}};
  arg = (u64)(uintptr_t)&err_18_nonstr;
  capture_stderr(call_print_err, &arg, errbuf, sizeof(errbuf));
  assert(strstr(errbuf, "tag=18") != NULL);

  FakeObj32 err_18_zero = {make_ctor_hdr(18ULL, 1ULL, 16ULL, 1ULL),
                           {(u64)(uintptr_t)&str_zero, 0ULL, 0ULL}};
  arg = (u64)(uintptr_t)&err_18_zero;
  capture_stderr(call_print_err, &arg, errbuf, sizeof(errbuf));
  assert(strcmp(errbuf, "uncaught exception: \n") == 0);

  FakeObj32 err_11_fn_null = {make_ctor_hdr(11ULL, 2ULL, 24ULL, 1ULL),
                              {0ULL, (u64)(uintptr_t)&str_ok, 0ULL}};
  arg = (u64)(uintptr_t)&err_11_fn_null;
  capture_stderr(call_print_err, &arg, errbuf, sizeof(errbuf));
  assert(strcmp(errbuf, "uncaught exception: foo\n") == 0);

  FakeObj32 err_11_msg_null = {make_ctor_hdr(11ULL, 2ULL, 24ULL, 1ULL),
                               {(u64)(uintptr_t)&str_ok, 0ULL, 0ULL}};
  arg = (u64)(uintptr_t)&err_11_msg_null;
  capture_stderr(call_print_err, &arg, errbuf, sizeof(errbuf));
  assert(strcmp(errbuf, "uncaught exception: foo: \n") == 0);

  FakeObj32 err_10_msg_nonstr = {make_ctor_hdr(10ULL, 2ULL, 24ULL, 1ULL),
                                 {(u64)(uintptr_t)&str_ok, (u64)(uintptr_t)&non_str, 0ULL}};
  arg = (u64)(uintptr_t)&err_10_msg_nonstr;
  capture_stderr(call_print_err, &arg, errbuf, sizeof(errbuf));
  assert(strcmp(errbuf, "uncaught exception: foo: \n") == 0);

  FakeObj32 err_10_zero = {make_ctor_hdr(10ULL, 2ULL, 24ULL, 1ULL),
                           {(u64)(uintptr_t)&str_zero, (u64)(uintptr_t)&str_empty, 0ULL}};
  arg = (u64)(uintptr_t)&err_10_zero;
  capture_stderr(call_print_err, &arg, errbuf, sizeof(errbuf));
  assert(strcmp(errbuf, "uncaught exception: : \n") == 0);

  /* Non-ctor SARRAY_TAG must not treat esz byte (8) as nobj=8 and read OOB! */
  struct {
    u64 hdr;
    u64 m_size;
  } small_sarray = {((u64)LCNF_SARRAY_TAG << 56ULL) | (8ULL << 48ULL) | 1ULL, 0ULL};
  arg = (u64)(uintptr_t)&small_sarray;
  capture_stderr(call_print_err, &arg, errbuf, sizeof(errbuf));
  assert(strstr(errbuf, "tag=248") != NULL);

  /* main NULL result / NULL payload / valid result paths */
  char prog[] = "test_shim";
  char *argv_m[] = {prog, NULL};
  int expected_rc[] = {1, 1, 7, 1, 1, 1};
  for (int m = 0; m <= 5; ++m) {
    MainArgs ma = {m, 1, argv_m, -1};
    capture_stderr(call_shim_main, &ma, errbuf, sizeof(errbuf));
    assert(ma.rc == expected_rc[m]);
  }
  lcnf_io_set_args(0, NULL);
}

int main(void) {
  test_p2_1_argv_bounds();
  test_p2_2_wraparound_and_shifts();
  test_p2_3_null_tag_len_guards();
  printf("test_lcnf_io_shim_bounds: ALL PASSED\n");
  return 0;
}
