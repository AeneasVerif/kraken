/* POSIX host shim for `rtC0IoMod` (Self-Hosting Wave A3 / SH-3):
 *   1. Dynamic multi-chunk OS `mmap`/`munmap` heap expansion (`lcnf_host_grow_heap`).
 *   2. Dynamic `mmap`/`munmap` DFS worklist doubling (`lcnf_host_grow_work`).
 *   3. Thin POSIX syscall wrappers for `IO.FS.Handle`, `System.FilePath.metadata`, `IO.getArgs`,
 *      `IO.monoMsNow` / `IO.monoNanosNow`, `IO.Process.exit`, and `panicCore`.
 *   4. Optional standalone ELF64 entrypoint (`-DLCNF_MAIN_SYM=<mangled_lean_main>`).
 *
 * ZERO Lean heap objects are constructed in C here; all Lean object headers, reference counts,
 * `ByteArray`/`String` buffers, `Metadata`, `IO.Error`, and `EST.Out` wrappers live in pure-C0
 * `rtC0IoMod` compiled by `LeanQbe`.
 */
#define _POSIX_C_SOURCE 200809L
#ifndef LCNF_C0RT
#define LCNF_C0RT 1
#endif
#include "lcnf_rt.h"

#include <errno.h>
#include <limits.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <time.h>
#include <unistd.h>

#define IO_DEFAULT_INIT_CHUNK (4ULL << 20)  /* 4 MiB first mmap chunk, doubles up to 64 MiB */
#define IO_MAX_STEP_CHUNK     (64ULL << 20) /* 64 MiB standard chunk ceiling */
#define IO_DEFAULT_WORK_CAP   65536ULL      /* 65536 u64 initial DFS worklist slots */
#define IO_SCRATCH_CAP        8192ULL       /* 8192 u64 BigNum + stat scratch limbs */

typedef int64_t i64;

typedef struct {
  void *base;
  size_t bytes;
} LcnfMmapChunk;

static int g_io_argc = 0;
static char **g_io_argv = NULL;

static FILE **g_handles = NULL;
static size_t g_handles_cap = 0;
static size_t g_open_user_handles = 0;

static void io_shim_fatal(const char *msg) {
  fprintf(stderr, "lcnf_io_shim: fatal: %s\n", msg);
  exit(3);
}

static size_t align_page(size_t n) {
  long ps = sysconf(_SC_PAGESIZE);
  size_t page = (ps > 0) ? (size_t)ps : 4096U;
  if ((page & (page - 1U)) != 0U) page = 4096U;
  if (n > SIZE_MAX - (page - 1U)) return 0U;
  return (n + page - 1U) & ~(page - 1U);
}

static u64 env_u64_or(const char *name, u64 dflt) {
  const char *v = getenv(name);
  if (!v || !*v) return dflt;
  char *end = NULL;
  unsigned long long parsed = strtoull(v, &end, 10);
  if (end == v || parsed == 0ULL) return dflt;
  return (u64)parsed;
}

static void *os_mmap_zero(size_t bytes) {
  if (bytes == 0U) return NULL;
  void *p = mmap(NULL, bytes, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
  if (p == MAP_FAILED) return NULL;
  return p;
}

LcnfState *lcnf_state(u64 rt) {
  return &((LcnfC0RtBlock *)(uintptr_t)rt)->base.s;
}

void lcnf_panic(u64 rt, u64 code) {
  (void)rt;
  fprintf(stderr, "lcnf_rt: panic %llu\n", (unsigned long long)code);
  exit(4);
}

void lcnf_host_panic_msg(u64 msg_ptr, u64 msg_len) {
  const char *p = (const char *)(uintptr_t)msg_ptr;
  int len = 0;
  if (p) {
    len = (msg_len > (u64)INT_MAX) ? INT_MAX : (int)msg_len;
  }
  fprintf(stderr, "PANIC: %.*s\n", len, p ? p : "");
  fflush(stderr);
}

u64 lcnf_host_grow_heap(u64 rt, u64 min_bytes) {
  if (rt == 0ULL) return 0ULL;
  LcnfState *s = lcnf_state(rt);
  u64 init_chunk = env_u64_or("LCNF_C0RT_INIT_CHUNK", IO_DEFAULT_INIT_CHUNK);
  u64 target = init_chunk;
  if (s->nchunks > 0ULL) {
    u64 sh = (s->nchunks < 6ULL) ? s->nchunks : 6ULL;
    u64 scaled = (init_chunk > (UINT64_MAX >> sh)) ? UINT64_MAX : (init_chunk << sh);
    target = (scaled > IO_MAX_STEP_CHUNK && init_chunk <= IO_MAX_STEP_CHUNK)
               ? IO_MAX_STEP_CHUNK
               : scaled;
  }
  if (target < min_bytes) target = min_bytes;
  if (target == 0ULL || target > (u64)SIZE_MAX) return 0ULL;
  size_t map_bytes = align_page((size_t)target);
  if (map_bytes == 0U) return 0ULL;

  LcnfMmapChunk *tbl = (LcnfMmapChunk *)(void *)s->chunks;
  if (s->nchunks == s->chunks_cap) {
    if (s->chunks_cap > (UINT64_MAX / 2ULL)) return 0ULL;
    u64 new_cap = (s->chunks_cap == 0ULL) ? 64ULL : (s->chunks_cap * 2ULL);
    if (new_cap > (u64)(SIZE_MAX / sizeof(LcnfMmapChunk))) return 0ULL;
    size_t old_tbl_bytes = (s->chunks_cap > 0ULL)
                             ? align_page((size_t)(s->chunks_cap * sizeof(LcnfMmapChunk)))
                             : 0U;
    size_t new_tbl_bytes = align_page((size_t)(new_cap * sizeof(LcnfMmapChunk)));
    if (new_tbl_bytes == 0U) return 0ULL;
    LcnfMmapChunk *ntbl = (LcnfMmapChunk *)os_mmap_zero(new_tbl_bytes);
    if (!ntbl) return 0ULL;
    if (tbl && s->nchunks > 0ULL) {
      memcpy(ntbl, tbl, (size_t)s->nchunks * sizeof(LcnfMmapChunk));
    }
    if (tbl && s->chunks_cap > 0ULL && old_tbl_bytes > 0U) {
      munmap(tbl, old_tbl_bytes);
    }
    tbl = ntbl;
    s->chunks = (void **)ntbl;
    s->chunks_cap = new_cap;
  }

  void *chunk = os_mmap_zero(map_bytes);
  if (!chunk) return 0ULL;
  tbl[s->nchunks].base = chunk;
  tbl[s->nchunks].bytes = map_bytes;
  s->nchunks += 1ULL;
  s->cur = (u64)(uintptr_t)chunk;
  s->end = s->cur + (u64)map_bytes;
  return 1ULL;
}

u64 lcnf_host_grow_work(u64 rt, u64 min_cap) {
  if (rt == 0ULL) return 0ULL;
  LcnfState *s = lcnf_state(rt);
  if (s->work_cap > (1ULL << 50) || min_cap > (1ULL << 50)) return 0ULL;
  u64 new_cap = (s->work_cap == 0ULL)
                  ? env_u64_or("LCNF_C0RT_INIT_WORK_CAP", IO_DEFAULT_WORK_CAP)
                  : (s->work_cap * 2ULL);
  if (new_cap > (1ULL << 50)) return 0ULL;
  while (new_cap < min_cap) {
    if (new_cap > (1ULL << 50)) return 0ULL;
    new_cap *= 2ULL;
  }
  if (new_cap > (1ULL << 50) || new_cap > (u64)(SIZE_MAX / sizeof(u64))) return 0ULL;
  size_t old_bytes = (s->work_cap > 0ULL) ? align_page((size_t)(s->work_cap * sizeof(u64))) : 0U;
  size_t new_bytes = align_page((size_t)(new_cap * sizeof(u64)));
  if (new_bytes == 0U) return 0ULL;
  u64 *nw = (u64 *)os_mmap_zero(new_bytes);
  if (!nw) return 0ULL;
  if (s->work && s->work_cap > 0ULL) {
    memcpy(nw, s->work, (size_t)s->work_cap * sizeof(u64));
    if (old_bytes > 0U) munmap(s->work, old_bytes);
  }
  s->work = nw;
  s->work_cap = new_cap;
  return 1ULL;
}

static void ensure_std_handles(void) {
  if (g_handles) return;
  g_handles_cap = 64U;
  g_handles = (FILE **)calloc(g_handles_cap, sizeof(FILE *));
  if (!g_handles) io_shim_fatal("handle table out of memory");
  g_handles[0] = stdin;
  g_handles[1] = stdout;
  g_handles[2] = stderr;
}

static FILE *lookup_handle(u64 hid) {
  ensure_std_handles();
  if (hid >= (u64)g_handles_cap) return NULL;
  return g_handles[hid];
}

void lcnf_host_handle_close(u64 rt, u64 hid) {
  (void)rt;
  if (hid < 3ULL || !g_handles || hid >= (u64)g_handles_cap) return;
  FILE *fp = g_handles[hid];
  if (fp) {
    fclose(fp);
    g_handles[hid] = NULL;
    if (g_open_user_handles > 0U) g_open_user_handles -= 1U;
  }
}

static char *dup_path_cstr(u64 path_ptr, u64 path_len, int *err_out) {
  if (path_len >= (u64)SIZE_MAX || path_len >= (u64)PTRDIFF_MAX) {
    *err_out = ENOMEM;
    return NULL;
  }
  if (path_len > 0ULL && path_ptr == 0ULL) {
    *err_out = EINVAL;
    return NULL;
  }
  char *cpath = (char *)malloc((size_t)path_len + 1U);
  if (!cpath) {
    *err_out = ENOMEM;
    return NULL;
  }
  if (path_len > 0ULL) {
    memcpy(cpath, (const void *)(uintptr_t)path_ptr, (size_t)path_len);
  }
  cpath[path_len] = '\0';
  return cpath;
}

i64 lcnf_host_io_open(u64 path_ptr, u64 path_len, u64 mode) {
  ensure_std_handles();
  int path_err = ENOMEM;
  char *cpath = dup_path_cstr(path_ptr, path_len, &path_err);
  if (!cpath) return -(i64)path_err;

  const char *fmode = "rb";
  if (mode == 0ULL) fmode = "rb";
  else if (mode == 1ULL) fmode = "wb";
  else if (mode == 2ULL) fmode = "wbx";
  else if (mode == 3ULL) fmode = "r+b";
  else if (mode == 4ULL) fmode = "ab";
  else {
    free(cpath);
    return -(i64)EINVAL;
  }

  errno = 0;
  FILE *fp = fopen(cpath, fmode);
  int saved_err = errno ? errno : EIO;
  free(cpath);
  if (!fp) return -(i64)saved_err;

  size_t slot = 0U;
  for (size_t i = 3U; i < g_handles_cap; ++i) {
    if (!g_handles[i]) {
      slot = i;
      break;
    }
  }
  if (slot == 0U) {
    size_t ncap = g_handles_cap * 2U;
    FILE **nh = (FILE **)realloc(g_handles, ncap * sizeof(FILE *));
    if (!nh) {
      fclose(fp);
      return -(i64)ENOMEM;
    }
    memset(nh + g_handles_cap, 0, (ncap - g_handles_cap) * sizeof(FILE *));
    slot = g_handles_cap;
    g_handles = nh;
    g_handles_cap = ncap;
  }
  g_handles[slot] = fp;
  g_open_user_handles += 1U;
  return (i64)slot;
}

i64 lcnf_host_io_read(u64 hid, u64 dst_ptr, u64 max_bytes) {
  FILE *fp = lookup_handle(hid);
  if (!fp) return -(i64)EBADF;
  if (max_bytes == 0ULL) return 0;
  if (dst_ptr == 0ULL || max_bytes > (u64)SIZE_MAX) return -(i64)EINVAL;
  errno = 0;
  size_t n = fread((void *)(uintptr_t)dst_ptr, 1U, (size_t)max_bytes, fp);
  if (n == 0U && ferror(fp)) {
    int err = errno ? errno : EIO;
    clearerr(fp);
    return -(i64)err;
  }
  return (i64)n;
}

i64 lcnf_host_io_write(u64 hid, u64 src_ptr, u64 len) {
  FILE *fp = lookup_handle(hid);
  if (!fp) return -(i64)EBADF;
  if (len == 0ULL) return 0;
  if (src_ptr == 0ULL || len > (u64)SIZE_MAX) return -(i64)EINVAL;
  errno = 0;
  size_t n = fwrite((const void *)(uintptr_t)src_ptr, 1U, (size_t)len, fp);
  if (n < (size_t)len) {
    int err = errno ? errno : EIO;
    return -(i64)err;
  }
  return 0;
}

i64 lcnf_host_io_flush(u64 hid) {
  FILE *fp = lookup_handle(hid);
  if (!fp) return -(i64)EBADF;
  errno = 0;
  if (fflush(fp) != 0) {
    return -(i64)(errno ? errno : EIO);
  }
  return 0;
}

i64 lcnf_host_io_read_byte(u64 hid) {
  FILE *fp = lookup_handle(hid);
  if (!fp) return -(i64)EBADF - 1;
  errno = 0;
  int ch = fgetc(fp);
  if (ch == EOF) {
    if (ferror(fp)) {
      int err = errno ? errno : EIO;
      clearerr(fp);
      return -(i64)err - 1;
    }
    return -1;
  }
  return (i64)(ch & 0xff);
}

u64 lcnf_host_io_is_tty(u64 hid) {
  FILE *fp = lookup_handle(hid);
  if (!fp) return 0ULL;
  int fd = fileno(fp);
  if (fd < 0) return 0ULL;
  return isatty(fd) ? 1ULL : 0ULL;
}

i64 lcnf_host_io_stat(u64 path_ptr, u64 path_len, u64 out7_ptr) {
  if (out7_ptr == 0ULL) return -(i64)EINVAL;
  int path_err = ENOMEM;
  char *cpath = dup_path_cstr(path_ptr, path_len, &path_err);
  if (!cpath) return -(i64)path_err;

  struct stat st;
  errno = 0;
  int rc = stat(cpath, &st);
  int saved_err = errno ? errno : EIO;
  free(cpath);
  if (rc != 0) return -(i64)saved_err;

  u64 ftype = 3ULL; /* IO.FS.FileType.other */
  if (S_ISDIR(st.st_mode)) ftype = 0ULL;
  else if (S_ISREG(st.st_mode)) ftype = 1ULL;
  else if (S_ISLNK(st.st_mode)) ftype = 2ULL;

  u64 *out = (u64 *)(uintptr_t)out7_ptr;
  out[0] = (u64)st.st_size;
  out[1] = (u64)st.st_nlink;
  out[2] = ftype;
  out[3] = (u64)st.st_atim.tv_sec;
  out[4] = (u64)st.st_atim.tv_nsec;
  out[5] = (u64)st.st_mtim.tv_sec;
  out[6] = (u64)st.st_mtim.tv_nsec;
  return 0;
}

u64 lcnf_host_strerror_len(u64 err_code) {
  const char *s = strerror((int)err_code);
  return s ? (u64)strlen(s) : 8ULL;
}

void lcnf_host_strerror_copy(u64 err_code, u64 dst_ptr, u64 max_len) {
  if (dst_ptr == 0ULL || max_len == 0ULL) return;
  const char *s = strerror((int)err_code);
  if (!s) s = "IO error";
  size_t n = strlen(s);
  if (n > (size_t)max_len) n = (size_t)max_len;
  if (n > 0U) memcpy((void *)(uintptr_t)dst_ptr, s, n);
}

void lcnf_io_set_args(int argc, char **argv) {
  g_io_argc = argc;
  g_io_argv = argv;
}

u64 lcnf_host_argc(u64 rt) {
  (void)rt;
  return (g_io_argc > 1 && g_io_argv) ? (u64)(g_io_argc - 1) : 0ULL;
}

static const char *lookup_argv(u64 idx) {
  if (!g_io_argv || g_io_argc <= 1 || idx >= (u64)(g_io_argc - 1)) return NULL;
  return g_io_argv[idx + 1ULL];
}

u64 lcnf_host_argv_ptr(u64 idx) {
  const char *s = lookup_argv(idx);
  return s ? (u64)(uintptr_t)s : 0ULL;
}

u64 lcnf_host_argv_len(u64 idx) {
  const char *s = lookup_argv(idx);
  return s ? (u64)strlen(s) : 0ULL;
}

u64 lcnf_host_mono_ms(u64 rt) {
  (void)rt;
  struct timespec ts;
  clock_gettime(CLOCK_MONOTONIC, &ts);
  return (u64)ts.tv_sec * 1000ULL + (u64)ts.tv_nsec / 1000000ULL;
}

u64 lcnf_host_mono_ns(u64 rt) {
  (void)rt;
  struct timespec ts;
  clock_gettime(CLOCK_MONOTONIC, &ts);
  return (u64)ts.tv_sec * 1000000000ULL + (u64)ts.tv_nsec;
}

void lcnf_rt_init(u64 rt) {
  (void)sizeof(char[sizeof(LcnfRt) == 33672 ? 1 : -1]);
  (void)sizeof(char[offsetof(LcnfC0RtBlock, scratch) == 33672 ? 1 : -1]);
  (void)sizeof(char[offsetof(LcnfC0RtBlock, scratch_cap) == 33680 ? 1 : -1]);
  (void)sizeof(char[offsetof(LcnfC0RtBlock, extra_hi) == LCNF_HI_EXTRA_OFF ? 1 : -1]);
  (void)sizeof(char[offsetof(LcnfC0RtBlock, globals_hi) == LCNF_HI_GLOBAL_OFF ? 1 : -1]);
  (void)sizeof(char[sizeof(LcnfC0RtBlock) == LCNF_HI_GLOBAL_OFF + 8 * LCNF_HI_GLOBAL_SLOTS ? 1 : -1]);
  LcnfC0RtBlock *blk = (LcnfC0RtBlock *)(uintptr_t)rt;
  memset(blk, 0, sizeof(*blk));
  ensure_std_handles();

  size_t scr_bytes = align_page((size_t)(IO_SCRATCH_CAP * sizeof(u64)));
  void *scr = os_mmap_zero(scr_bytes);
  if (!scr) io_shim_fatal("scratch mmap out of memory");
  blk->scratch = (u64)(uintptr_t)scr;
  blk->scratch_cap = IO_SCRATCH_CAP;

  u64 init_chunk = env_u64_or("LCNF_C0RT_INIT_CHUNK", IO_DEFAULT_INIT_CHUNK);
  u64 init_work = env_u64_or("LCNF_C0RT_INIT_WORK_CAP", IO_DEFAULT_WORK_CAP);
  if (!lcnf_host_grow_heap(rt, init_chunk)) io_shim_fatal("initial heap mmap out of memory");
  if (!lcnf_host_grow_work(rt, init_work)) io_shim_fatal("initial worklist mmap out of memory");
}

void lcnf_rt_free(u64 rt) {
  LcnfC0RtBlock *blk = (LcnfC0RtBlock *)(uintptr_t)rt;
  LcnfState *s = &blk->base.s;

  if (g_handles) {
    for (size_t i = 3U; i < g_handles_cap; ++i) {
      if (g_handles[i]) {
        fclose(g_handles[i]);
        g_handles[i] = NULL;
      }
    }
    free(g_handles);
    g_handles = NULL;
    g_handles_cap = 0U;
    g_open_user_handles = 0U;
  }

  LcnfMmapChunk *tbl = (LcnfMmapChunk *)(void *)s->chunks;
  if (tbl) {
    for (u64 i = 0ULL; i < s->nchunks; ++i) {
      if (tbl[i].base && tbl[i].bytes > 0U) {
        munmap(tbl[i].base, tbl[i].bytes);
      }
    }
    if (s->chunks_cap > 0ULL) {
      munmap(tbl, align_page((size_t)(s->chunks_cap * sizeof(LcnfMmapChunk))));
    }
  }
  if (s->work && s->work_cap > 0ULL) {
    munmap(s->work, align_page((size_t)(s->work_cap * sizeof(u64))));
  }
  if (blk->scratch && blk->scratch_cap > 0ULL) {
    munmap((void *)(uintptr_t)blk->scratch,
           align_page((size_t)(blk->scratch_cap * sizeof(u64))));
  }
  memset(blk, 0, sizeof(*blk));
}

void lcnf_host_exit(u64 rt, u64 code) {
  fflush(stdout);
  fflush(stderr);
  lcnf_rt_free(rt);
  exit((int)(code & 0xffULL));
}

void lcnf_rt_print_stats(u64 rt, const char *tag, FILE *f) {
  LcnfState *s = lcnf_state(rt);
  LcnfStats *st = &s->st;
  fprintf(f,
          "STAT %s allocs=%llu frees=%llu live=%llu peak=%llu persistent=%llu reused=%llu "
          "cold_decs=%llu bytes=%llu nchunks=%llu work_cap=%llu\n",
          tag, (unsigned long long)st->allocs, (unsigned long long)st->frees,
          (unsigned long long)st->live, (unsigned long long)st->peak_live,
          (unsigned long long)st->persistent, (unsigned long long)st->reused,
          (unsigned long long)st->cold_decs, (unsigned long long)st->bytes,
          (unsigned long long)s->nchunks, (unsigned long long)s->work_cap);
}

#ifdef LCNF_MAIN_SYM
extern u64 lcnf_io_get_args(u64 rt);

#ifndef LCNF_MAIN_HAS_ARGS
#define LCNF_MAIN_HAS_ARGS 1
#endif

#ifndef LCNF_MAIN_BORROWS_ARGS
#define LCNF_MAIN_BORROWS_ARGS 0
#endif

#if LCNF_MAIN_HAS_ARGS
extern u64 LCNF_MAIN_SYM(u64 rt, u64 args, u64 world);
#else
extern u64 LCNF_MAIN_SYM(u64 rt, u64 world);
#endif

static LcnfC0RtBlock g_io_rt_blk;

static void drop_rt_obj(u64 rt, u64 obj) {
  if (obj != 0ULL && (obj & 1ULL) == 0ULL) {
    u64 hdr = *(u64 *)(uintptr_t)obj;
    u64 rc = hdr & 0xffffffffULL;
    if (rc == 1ULL) {
      lcnf_dec_ref_cold(rt, obj);
    } else if (rc > 1ULL && rc < 2147483648ULL) {
      *(u64 *)(uintptr_t)obj = hdr - 1ULL;
    }
  }
}

static const char *obj_as_str_slice(u64 obj, int *len_out) {
  if (obj == 0ULL || (obj & 1ULL) != 0ULL) return NULL;
  if ((*(u64 *)(uintptr_t)obj >> 56ULL) != LCNF_STRING_TAG) return NULL;
  u64 sz_with_nul = *(u64 *)(uintptr_t)(obj + 8ULL);
  if (sz_with_nul <= 1ULL) {
    *len_out = 0;
    return "";
  }
  u64 len = sz_with_nul - 1ULL;
  *len_out = (len > (u64)INT_MAX) ? INT_MAX : (int)len;
  return (const char *)(uintptr_t)(obj + 32ULL);
}

static void print_uncaught_io_error(u64 err_obj) {
  if (err_obj == 0ULL) {
    fprintf(stderr, "uncaught exception: IO error (null)\n");
    return;
  }
  if ((err_obj & 1ULL) != 0ULL) {
    fprintf(stderr, "uncaught exception: IO error (%llu)\n",
            (unsigned long long)(err_obj >> 1ULL));
    return;
  }
  u64 hdr = *(u64 *)(uintptr_t)err_obj;
  u64 tag = hdr >> 56ULL;
  u64 nobj = (tag <= 244ULL) ? ((hdr >> 48ULL) & 0xffULL) : 0ULL;
  u64 msg = 0ULL;
  if (tag == 18ULL && nobj >= 1ULL) {
    msg = *(u64 *)(uintptr_t)(err_obj + 8ULL);
  } else if ((tag == 10ULL || tag == 11ULL) && nobj >= 2ULL) {
    u64 fn = *(u64 *)(uintptr_t)(err_obj + 8ULL);
    msg = *(u64 *)(uintptr_t)(err_obj + 16ULL);
    int flen = 0;
    const char *fs = obj_as_str_slice(fn, &flen);
    if (fs) {
      int mlen = 0;
      const char *ms = obj_as_str_slice(msg, &mlen);
      fprintf(stderr, "uncaught exception: %.*s: %.*s\n",
              flen, fs, mlen, ms ? ms : "");
      return;
    }
  } else if (nobj >= 1ULL) {
    msg = *(u64 *)(uintptr_t)(err_obj + 8ULL * (nobj - 1ULL));
  }
  int mlen = 0;
  const char *ms = obj_as_str_slice(msg, &mlen);
  if (ms) {
    fprintf(stderr, "uncaught exception: %.*s\n", mlen, ms);
  } else {
    fprintf(stderr, "uncaught exception: IO error (tag=%llu)\n", (unsigned long long)tag);
  }
}

int main(int argc, char **argv) {
  u64 rt = (u64)(uintptr_t)&g_io_rt_blk;
  lcnf_io_set_args(argc, argv);
  lcnf_rt_init(rt);

#if LCNF_MAIN_HAS_ARGS
  u64 args = lcnf_io_get_args(rt);
  u64 res = LCNF_MAIN_SYM(rt, args, 1ULL);
#if LCNF_MAIN_BORROWS_ARGS
  drop_rt_obj(rt, args);
#endif
#else
  u64 res = LCNF_MAIN_SYM(rt, 1ULL);
#endif

  int exit_code = 0;
  if (res == 0ULL) {
    fprintf(stderr, "uncaught exception: null IO result\n");
    exit_code = 1;
  } else if ((res & 1ULL) != 0ULL) {
    exit_code = (int)((res >> 1ULL) & 0xffULL);
  } else {
    u64 rhdr = *(u64 *)(uintptr_t)res;
    u64 rtag = rhdr >> 56ULL;
    u64 rnobj = (rtag <= 244ULL) ? ((rhdr >> 48ULL) & 0xffULL) : 0ULL;
    u64 payload = (rnobj >= 1ULL) ? *(u64 *)(uintptr_t)(res + 8ULL) : 0ULL;
    if (rtag == 0ULL) {
      if ((payload & 1ULL) != 0ULL) {
        exit_code = (int)((payload >> 1ULL) & 0xffULL);
      } else if (payload != 0ULL) {
        exit_code = (int)(*(u64 *)(uintptr_t)(payload + 8ULL) & 0xffULL);
      } else {
        exit_code = 1;
      }
    } else {
      print_uncaught_io_error(payload);
      exit_code = 1;
    }
    drop_rt_obj(rt, res);
  }

  fflush(stdout);
  fflush(stderr);

  LcnfState *s = lcnf_state(rt);
  const char *stats_file = getenv("LCNF_IO_STATS_FILE");
  const char *leak_chk = getenv("LCNF_IO_LEAKCHECK");
  int leaked = (s->st.live != s->st.persistent) || (g_open_user_handles != 0U);
  if ((leak_chk && *leak_chk && strcmp(leak_chk, "0") != 0) || stats_file) {
    if (leaked) {
      fprintf(stderr,
              "FAIL LEAKCHECK: live=%llu persistent=%llu open_handles=%zu\n",
              (unsigned long long)s->st.live, (unsigned long long)s->st.persistent,
              g_open_user_handles);
      lcnf_rt_free(rt);
      return 99;
    }
    if (stats_file && *stats_file) {
      FILE *sf = fopen(stats_file, "w");
      if (sf) {
        lcnf_rt_print_stats(rt, "io_main", sf);
        fprintf(sf, "LEAKCHECK ok\n");
        fclose(sf);
      }
    }
  }

  lcnf_rt_free(rt);
  return exit_code;
}
#endif
