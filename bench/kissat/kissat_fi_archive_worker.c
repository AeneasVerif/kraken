/*
 * Static pure-Lean `Pack64VM` full-archive Kissat worker (`kissat_fi_archive_worker`).
 *
 * Loads `kissat.p64` once via `fi_pack64_rt.c` (`LoadedP64`, `lean_mark_persistent`),
 * CoW-shares the bytecode program and parsed LPT task table across `-j N` forked workers,
 * streams `.cnf.xz` inputs in-process via `liblzma` (with raw `.cnf` fallback), sizes and
 * retries workspaces up to 512 MiB via `work_sizing.h` (`MADV_NOHUGEPAGE` under 64 MiB),
 * verifies every `rc == 10` SAT model in-process via `verify_kissat_sat_model`, isolates
 * per-CNF timeouts (`rc = 124`) via `setitimer(ITIMER_REAL)` + child respawn, and emits
 * atomic per-CNF JSONL telemetry.
 */
#define _DEFAULT_SOURCE
#define _POSIX_C_SOURCE 200809L

#include <lean/lean.h>
#include <ctype.h>
#include <errno.h>
#include <fcntl.h>
#include <inttypes.h>
#include <lzma.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <sys/time.h>
#include <sys/types.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

#include "work_sizing.h"

int fi_pack64_rt_standalone_main(int argc, char **argv);
#undef _POSIX_C_SOURCE
#define main fi_pack64_rt_standalone_main
#include "../../scripts/perf/fi_pack64_rt.c"
#undef main

#define FI_ARCHIVE_MAX_WORKERS 512u
#define FI_ARCHIVE_IN_CHUNK_BYTES (256u * 1024u)
#define FI_ARCHIVE_INIT_CNF_CAP (1024u * 1024u)
#define FI_ARCHIVE_MAX_CNF_BYTES ((size_t)(1024ULL << 20))
#define FI_ARCHIVE_DEFAULT_FUEL UINT64_C(1000000000000000)

typedef struct {
  int64_t idx;
  char *archive_id;
  char *xz_path;
  char expected_str[16];
  int exp_rc; /* 10 = SAT, 20 = UNSAT, 0 = unknown */
  uint64_t mem_mb;
  double timeout_s;
} TaskRow;

typedef struct {
  uint8_t *data;
  size_t len;
  size_t cap;
} ByteBuf;

typedef struct {
  size_t cur_task;
  uint64_t start_ns;
  double xz_ms;
  uint64_t work_mb;
  uint64_t oom_retries;
  uint32_t active;
  uint32_t emitted;
} WorkerSlot;

typedef struct {
  size_t next_task;
  uint64_t boot_ns;
  uint64_t done_count;
  uint64_t sat_count;
  uint64_t unsat_count;
  uint64_t unknown_count;
  uint64_t timeout_count;
  uint64_t disagree_count;
  uint64_t model_fail_count;
  uint64_t io_err_count;
  uint32_t abort_flag;
  WorkerSlot slots[FI_ARCHIVE_MAX_WORKERS];
} SharedQueue;

typedef struct {
  const char *p64_path;
  const char *tasks_path;
  const char *out_path;
  const char *rewrite_from;
  const char *rewrite_to;
  unsigned jobs;
  uint64_t max_work_mb;
  uint64_t fuel;
  double timeout_override_s;
  size_t limit_rows;
  int allow_disagree;
} WorkerConfig;

static volatile sig_atomic_t g_timer_armed = 0;
static volatile sig_atomic_t g_master_stop_sig = 0;

static void worker_sigalrm_handler(int sig) {
  (void)sig;
  if (g_timer_armed) {
    _exit(124);
  }
}

static void master_term_handler(int sig) {
  g_master_stop_sig = sig;
}

static uint64_t monotonic_ns(void) {
  struct timespec ts;
  clock_gettime(CLOCK_MONOTONIC, &ts);
  return (uint64_t)ts.tv_sec * UINT64_C(1000000000) + (uint64_t)ts.tv_nsec;
}

static char *dup_cstr(const char *s) {
  size_t n = strlen(s);
  char *p = (char *)malloc(n + 1u);
  if (!p) fi_oom();
  memcpy(p, s, n + 1u);
  return p;
}

static int write_all_fd(int fd, const char *buf, size_t len) {
  size_t off = 0u;
  while (off < len) {
    ssize_t w = write(fd, buf + off, len - off);
    if (w < 0) {
      if (errno == EINTR) continue;
      return -1;
    }
    off += (size_t)w;
  }
  return 0;
}

static void record_completion_and_progress(SharedQueue *shm, size_t num_tasks) {
  uint64_t done = __atomic_add_fetch(&shm->done_count, UINT64_C(1), __ATOMIC_SEQ_CST);
  if ((done % UINT64_C(2000)) == 0ULL ||
      (done < UINT64_C(2000) &&
       (done == UINT64_C(250) || done == UINT64_C(500) || done == UINT64_C(1000)))) {
    uint64_t sat = __atomic_load_n(&shm->sat_count, __ATOMIC_RELAXED);
    uint64_t unsat = __atomic_load_n(&shm->unsat_count, __ATOMIC_RELAXED);
    uint64_t to = __atomic_load_n(&shm->timeout_count, __ATOMIC_RELAXED);
    uint64_t unk = __atomic_load_n(&shm->unknown_count, __ATOMIC_RELAXED);
    uint64_t dis = __atomic_load_n(&shm->disagree_count, __ATOMIC_RELAXED);
    uint64_t mf = __atomic_load_n(&shm->model_fail_count, __ATOMIC_RELAXED);
    uint64_t ioe = __atomic_load_n(&shm->io_err_count, __ATOMIC_RELAXED);
    double elapsed_s = (double)(monotonic_ns() - shm->boot_ns) / 1e9;
    double pct = (num_tasks > 0u) ? (100.0 * (double)done / (double)num_tasks) : 100.0;
    char msg[512];
    int n = snprintf(
        msg, sizeof(msg),
        "[progress] %" PRIu64 "/%zu (%.1f%%) elapsed=%.1fs "
        "sat=%" PRIu64 " unsat=%" PRIu64 " to=%" PRIu64 " unk=%" PRIu64
        " disagree=%" PRIu64 " model_fail=%" PRIu64 " io_err=%" PRIu64 "\n",
        done, num_tasks, pct, elapsed_s,
        sat, unsat, to, unk, dis, mf, ioe);
    if (n > 0 && (size_t)n < sizeof(msg)) {
      (void)write_all_fd(STDERR_FILENO, msg, (size_t)n);
    }
  }
}

static size_t json_escape_into(char *dst, size_t cap, const char *src) {
  size_t o = 0u;
  for (size_t i = 0u; src[i] != '\0'; i++) {
    unsigned char c = (unsigned char)src[i];
    if (c == '"' || c == '\\') {
      if (o + 2u >= cap) break;
      dst[o++] = '\\';
      dst[o++] = (char)c;
    } else if (c < 0x20u) {
      if (o + 6u >= cap) break;
      int n = snprintf(dst + o, cap - o, "\\u%04x", (unsigned)c);
      if (n > 0) o += (size_t)n;
    } else {
      if (o + 1u >= cap) break;
      dst[o++] = (char)c;
    }
  }
  if (cap > 0u) dst[o < cap ? o : (cap - 1u)] = '\0';
  return o;
}

static int emit_jsonl_row(
    int out_fd, const TaskRow *t, uint64_t rc, int disagree, int model_ok,
    double wall_ms, double xz_ms, double run_ms, uint64_t work_mb, uint64_t oom_retries) {
  char id_esc[1024];
  char exp_esc[64];
  char line[2048];
  json_escape_into(id_esc, sizeof(id_esc), t->archive_id);
  json_escape_into(exp_esc, sizeof(exp_esc), t->expected_str);
  int n = snprintf(
      line, sizeof(line),
      "{\"idx\":%" PRId64 ",\"archive_id\":\"%s\",\"rc\":%" PRIu64
      ",\"expected\":\"%s\",\"disagree\":%d,\"model_ok\":%d"
      ",\"wall_ms\":%.3f,\"xz_ms\":%.3f,\"run_ms\":%.3f"
      ",\"work_mb\":%" PRIu64 ",\"oom_retries\":%" PRIu64 "}\n",
      t->idx, id_esc, rc, exp_esc, disagree, model_ok,
      wall_ms, xz_ms, run_ms, work_mb, oom_retries);
  if (n <= 0 || (size_t)n >= sizeof(line)) {
    return -1;
  }
  return write_all_fd(out_fd, line, (size_t)n);
}

static int has_xz_suffix(const char *path) {
  size_t n = strlen(path);
  if (n < 3u) return 0;
  return (path[n - 3u] == '.') &&
         (tolower((unsigned char)path[n - 2u]) == 'x') &&
         (tolower((unsigned char)path[n - 1u]) == 'z');
}

static int ensure_buf_cap(ByteBuf *b, size_t need_cap, char *err, size_t err_cap) {
  if (need_cap <= b->cap) return 0;
  if (need_cap > FI_ARCHIVE_MAX_CNF_BYTES) {
    snprintf(err, err_cap, "decompressed CNF exceeds %zu MiB safety cap",
             FI_ARCHIVE_MAX_CNF_BYTES >> 20);
    return -1;
  }
  size_t ncap = (b->cap == 0u) ? FI_ARCHIVE_INIT_CNF_CAP : b->cap;
  while (ncap < need_cap) {
    if (ncap > FI_ARCHIVE_MAX_CNF_BYTES / 2u) {
      ncap = FI_ARCHIVE_MAX_CNF_BYTES;
      break;
    }
    ncap *= 2u;
  }
  uint8_t *p = (uint8_t *)realloc(b->data, ncap);
  if (!p) {
    snprintf(err, err_cap, "realloc(%zu) failed during CNF load", ncap);
    return -1;
  }
  b->data = p;
  b->cap = ncap;
  return 0;
}

static ssize_t read_retry(int fd, uint8_t *dst, size_t len) {
  for (;;) {
    ssize_t r = read(fd, dst, len);
    if (r < 0 && errno == EINTR) continue;
    return r;
  }
}

static const char *lzma_ret_name(lzma_ret r) {
  switch (r) {
    case LZMA_OK: return "LZMA_OK";
    case LZMA_STREAM_END: return "LZMA_STREAM_END";
    case LZMA_MEM_ERROR: return "LZMA_MEM_ERROR";
    case LZMA_MEMLIMIT_ERROR: return "LZMA_MEMLIMIT_ERROR";
    case LZMA_FORMAT_ERROR: return "LZMA_FORMAT_ERROR";
    case LZMA_OPTIONS_ERROR: return "LZMA_OPTIONS_ERROR";
    case LZMA_DATA_ERROR: return "LZMA_DATA_ERROR";
    case LZMA_BUF_ERROR: return "LZMA_BUF_ERROR(truncated)";
    case LZMA_PROG_ERROR: return "LZMA_PROG_ERROR";
    default: return "LZMA_UNKNOWN_ERROR";
  }
}

/*
 * Strips legacy UBC SATLIB `%` end-of-clauses trailer (e.g. `\n%\n0\n`) outside `c`/`p` lines so
 * strict DIMACS parsers (`Kissat` and `verify_kissat_sat_model`) parse all 50,304 SATLIB CNFs.
 */
static size_t trim_satlib_percent_eof(const uint8_t *buf, size_t len) {
  size_t i = 0u;
  while (i < len) {
    size_t p = i;
    while (p < len && (buf[p] == ' ' || buf[p] == '\t' || buf[p] == '\r' ||
                       buf[p] == '\v' || buf[p] == '\f')) {
      p++;
    }
    if (p >= len) break;
    if (buf[p] == '\n') {
      i = p + 1u;
      continue;
    }
    if (buf[p] == 'c' || buf[p] == 'p') {
      while (p < len && buf[p] != '\n') p++;
      i = (p < len) ? (p + 1u) : len;
      continue;
    }
    while (p < len && buf[p] != '\n') {
      if (buf[p] == '%') return p;
      p++;
    }
    i = (p < len) ? (p + 1u) : len;
  }
  return len;
}

/*
 * Streams `.cnf.xz` in-process via `lzma_stream_decoder(..., LZMA_CONCATENATED)` (zero disk I/O,
 * handles multi-stream XZ and rejects truncated/corrupt streams), or reads raw `.cnf` bytes when
 * the input is not XZ-compressed.
 */
static int load_cnf_streaming(
    const char *path, ByteBuf *out_cnf, uint8_t *in_chunk,
    char *err, size_t err_cap) {
  out_cnf->len = 0u;
  int fd = open(path, O_RDONLY);
  if (fd < 0) {
    snprintf(err, err_cap, "open('%s'): %s", path, strerror(errno));
    return -1;
  }

  ssize_t first_n = read_retry(fd, in_chunk, FI_ARCHIVE_IN_CHUNK_BYTES);
  if (first_n < 0) {
    snprintf(err, err_cap, "read('%s'): %s", path, strerror(errno));
    close(fd);
    return -1;
  }

  static const uint8_t XZ_MAGIC[6] = { 0xFDu, '7', 'z', 'X', 'Z', 0x00u };
  int is_xz_ext = has_xz_suffix(path);
  int is_xz_magic = ((size_t)first_n >= 6u && memcmp(in_chunk, XZ_MAGIC, 6u) == 0);

  if (is_xz_ext || is_xz_magic) {
    if (first_n == 0) {
      snprintf(err, err_cap, "empty .xz stream '%s'", path);
      close(fd);
      return -1;
    }
    lzma_stream strm = LZMA_STREAM_INIT;
    lzma_ret init_rc = lzma_stream_decoder(&strm, UINT64_MAX, LZMA_CONCATENATED);
    if (init_rc != LZMA_OK) {
      snprintf(err, err_cap, "lzma_stream_decoder('%s'): %s", path, lzma_ret_name(init_rc));
      close(fd);
      return -1;
    }

    strm.next_in = in_chunk;
    strm.avail_in = (size_t)first_n;
    int eof_in = 0;
    size_t out_pos = 0u;

    for (;;) {
      if (strm.avail_in == 0u && !eof_in) {
        ssize_t got = read_retry(fd, in_chunk, FI_ARCHIVE_IN_CHUNK_BYTES);
        if (got < 0) {
          snprintf(err, err_cap, "read('%s'): %s", path, strerror(errno));
          lzma_end(&strm);
          close(fd);
          return -1;
        }
        if (got == 0) {
          eof_in = 1;
        } else {
          strm.next_in = in_chunk;
          strm.avail_in = (size_t)got;
        }
      }

      if (out_cnf->cap - out_pos < 65536u) {
        size_t want = (out_pos > FI_ARCHIVE_MAX_CNF_BYTES - 65536u)
                          ? (FI_ARCHIVE_MAX_CNF_BYTES + 1u)
                          : (out_pos + 65536u);
        if (ensure_buf_cap(out_cnf, want, err, err_cap) != 0) {
          lzma_end(&strm);
          close(fd);
          return -1;
        }
      }

      size_t space = out_cnf->cap - out_pos;
      strm.next_out = out_cnf->data + out_pos;
      strm.avail_out = space;
      lzma_action act = eof_in ? LZMA_FINISH : LZMA_RUN;
      lzma_ret r = lzma_code(&strm, act);
      out_pos += (space - strm.avail_out);

      if (r == LZMA_STREAM_END) {
        if (!eof_in || strm.avail_in != 0u) {
          snprintf(err, err_cap, "trailing bytes after LZMA_STREAM_END in '%s'", path);
          lzma_end(&strm);
          close(fd);
          return -1;
        }
        break;
      }
      if (r != LZMA_OK) {
        snprintf(err, err_cap, "lzma_code('%s'): %s", path, lzma_ret_name(r));
        lzma_end(&strm);
        close(fd);
        return -1;
      }
    }

    lzma_end(&strm);
    close(fd);
    out_cnf->len = trim_satlib_percent_eof(out_cnf->data, out_pos);
    return 0;
  }

  /* Raw uncompressed `.cnf` fallback */
  size_t out_pos = 0u;
  if (first_n > 0) {
    if (ensure_buf_cap(out_cnf, (size_t)first_n, err, err_cap) != 0) {
      close(fd);
      return -1;
    }
    memcpy(out_cnf->data, in_chunk, (size_t)first_n);
    out_pos = (size_t)first_n;
  }
  for (;;) {
    ssize_t got = read_retry(fd, in_chunk, FI_ARCHIVE_IN_CHUNK_BYTES);
    if (got < 0) {
      snprintf(err, err_cap, "read('%s'): %s", path, strerror(errno));
      close(fd);
      return -1;
    }
    if (got == 0) break;
    if ((size_t)got > FI_ARCHIVE_MAX_CNF_BYTES - out_pos ||
        ensure_buf_cap(out_cnf, out_pos + (size_t)got, err, err_cap) != 0) {
      if (err[0] == '\0') {
        snprintf(err, err_cap, "raw CNF '%s' exceeds safety cap", path);
      }
      close(fd);
      return -1;
    }
    memcpy(out_cnf->data + out_pos, in_chunk, (size_t)got);
    out_pos += (size_t)got;
  }
  close(fd);
  out_cnf->len = trim_satlib_percent_eof(out_cnf->data, out_pos);
  return 0;
}

static lean_sarray_object *alloc_mmap_sarray(
    size_t total_mem, size_t work_bytes, size_t *out_map_len) {
  long pg_l = sysconf(_SC_PAGESIZE);
  size_t pg = (pg_l > 0) ? (size_t)pg_l : 4096u;
  if (total_mem > SIZE_MAX - sizeof(lean_sarray_object) - pg) return NULL;
  size_t raw_bytes = sizeof(lean_sarray_object) + total_mem;
  size_t map_len = ((raw_bytes + pg - 1u) / pg) * pg;
  void *p = mmap(NULL, map_len, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
  if (p == MAP_FAILED) return NULL;
  (void)kissat_apply_work_thp_policy(p, map_len, work_bytes);
  lean_sarray_object *o = (lean_sarray_object *)p;
  lean_set_st_header((lean_object *)o, LeanScalarArray, 1u);
  ((lean_object *)o)->m_cs_sz = 0u;
  o->m_size = total_mem;
  o->m_capacity = total_mem;
  *out_map_len = map_len;
  return o;
}

static void release_vm_result(
    lean_object *res, lean_sarray_object *mmap_mem, size_t map_len) {
  lean_object *mem_out = lean_ctor_get(res, 1);
  if (mem_out == (lean_object *)mmap_mem) {
    if (mem_out->m_rc != 1) {
      fprintf(stderr, "FATAL: unexpected m_rc=%d on mmap workspace ByteArray\n", mem_out->m_rc);
      abort();
    }
    lean_ctor_set(res, 1, l_ByteArray_empty);
    lean_dec_ref(res);
    munmap((void *)mmap_mem, map_len);
  } else {
    lean_dec_ref(res);
  }
}

static void arm_real_timer(double timeout_s) {
  struct itimerval itv;
  memset(&itv, 0, sizeof(itv));
  if (timeout_s > 0.0) {
    time_t sec = (time_t)timeout_s;
    double rem = timeout_s - (double)sec;
    long usec = (long)(rem * 1000000.0 + 0.5);
    if (usec >= 1000000L) {
      sec += 1;
      usec -= 1000000L;
    }
    if (sec == 0 && usec <= 0L) {
      usec = 1L;
    }
    itv.it_value.tv_sec = sec;
    itv.it_value.tv_usec = (suseconds_t)usec;
    g_timer_armed = 1;
    if (setitimer(ITIMER_REAL, &itv, NULL) != 0) {
      fprintf(stderr, "FATAL: setitimer failed: %s\n", strerror(errno));
      _exit(2);
    }
  }
}

static void disarm_real_timer(void) {
  g_timer_armed = 0;
  struct itimerval zero_itv;
  memset(&zero_itv, 0, sizeof(zero_itv));
  (void)setitimer(ITIMER_REAL, &zero_itv, NULL);
}

static void worker_loop(
    unsigned slot, const LoadedP64 *prog, const WorkerConfig *cfg,
    const TaskRow *tasks, size_t num_tasks, SharedQueue *shm, int out_fd) {
  signal(SIGINT, SIG_DFL);
  signal(SIGTERM, SIG_DFL);

  struct sigaction sa;
  memset(&sa, 0, sizeof(sa));
  sa.sa_handler = worker_sigalrm_handler;
  sigemptyset(&sa.sa_mask);
  sa.sa_flags = 0;
  if (sigaction(SIGALRM, &sa, NULL) != 0) {
    fprintf(stderr, "FATAL: sigaction(SIGALRM) failed: %s\n", strerror(errno));
    _exit(2);
  }

  uint8_t *in_chunk = (uint8_t *)malloc(FI_ARCHIVE_IN_CHUNK_BYTES);
  if (!in_chunk) _exit(2);
  ByteBuf cnf_buf = { NULL, 0u, 0u };

  size_t max_work_bytes = (size_t)cfg->max_work_mb << 20;
  size_t frame_bytes = (size_t)prog->num_slots * 8u;
  if (frame_bytes < 48u) frame_bytes = 48u;

  for (;;) {
    if (__atomic_load_n(&shm->abort_flag, __ATOMIC_ACQUIRE) != 0u) break;
    size_t tidx = __atomic_fetch_add(&shm->next_task, (size_t)1u, __ATOMIC_SEQ_CST);
    if (tidx >= num_tasks) break;

    const TaskRow *t = &tasks[tidx];
    double eff_timeout = (cfg->timeout_override_s > 0.0) ? cfg->timeout_override_s : t->timeout_s;
    uint64_t t_wall0 = monotonic_ns();

    WorkerSlot *ws = &shm->slots[slot];
    ws->cur_task = tidx;
    ws->start_ns = t_wall0;
    ws->xz_ms = 0.0;
    ws->work_mb = 0ULL;
    ws->oom_retries = 0ULL;
    ws->emitted = 0u;
    __atomic_store_n(&ws->active, 1u, __ATOMIC_RELEASE);

    if (eff_timeout > 0.0) {
      arm_real_timer(eff_timeout);
    }

    char err_msg[512];
    err_msg[0] = '\0';
    uint64_t t_xz0 = monotonic_ns();
    int load_rc = load_cnf_streaming(t->xz_path, &cnf_buf, in_chunk, err_msg, sizeof(err_msg));
    uint64_t t_xz1 = monotonic_ns();
    double xz_ms = (double)(t_xz1 - t_xz0) / 1e6;
    ws->xz_ms = xz_ms;

    if (load_rc != 0) {
      disarm_real_timer();
      __atomic_store_n(&ws->emitted, 1u, __ATOMIC_RELEASE);
      __atomic_store_n(&ws->active, 0u, __ATOMIC_RELEASE);
      __atomic_fetch_add(&shm->io_err_count, UINT64_C(1), __ATOMIC_SEQ_CST);
      __atomic_store_n(&shm->abort_flag, 1u, __ATOMIC_RELEASE);
      fprintf(stderr, "ERROR [idx=%" PRId64 " %s]: CNF stream failed: %s\n",
              t->idx, t->archive_id, err_msg);
      free(cnf_buf.data);
      free(in_chunk);
      _exit(5);
    }

    size_t cnf_len = cnf_buf.len;
    size_t len1 = 16u + cnf_len;
    size_t work_off = (len1 + 63u) & ~(size_t)63u;
    size_t align_pad = work_off - len1;
    size_t work_bytes = kissat_initial_work_bytes(cnf_len, max_work_bytes);

    uint64_t oom_retries = 0ULL;
    double run_ms_sum = 0.0;
    uint64_t rc = 0ULL;
    int model_ok = -1;

    for (;;) {
      __atomic_store_n(&ws->work_mb, (uint64_t)(work_bytes >> 20), __ATOMIC_RELAXED);
      __atomic_store_n(&ws->oom_retries, oom_retries, __ATOMIC_RELAXED);
      size_t n_arg = align_pad + work_bytes;
      size_t total_mem = work_off + work_bytes;
      size_t map_len = 0u;
      lean_sarray_object *mmap_mem = alloc_mmap_sarray(total_mem, work_bytes, &map_len);
      if (!mmap_mem) {
        disarm_real_timer();
        __atomic_store_n(&ws->emitted, 1u, __ATOMIC_RELEASE);
        __atomic_store_n(&ws->active, 0u, __ATOMIC_RELEASE);
        __atomic_fetch_add(&shm->io_err_count, UINT64_C(1), __ATOMIC_SEQ_CST);
        __atomic_store_n(&shm->abort_flag, 1u, __ATOMIC_RELEASE);
        fprintf(stderr, "ERROR [idx=%" PRId64 " %s]: mmap(%zu) workspace failed\n",
                t->idx, t->archive_id, total_mem);
        free(cnf_buf.data);
        free(in_chunk);
        _exit(5);
      }

      uint8_t *mp = mmap_mem->m_data;
      write_u64_le(mp + 0u, cfg->fuel);
      write_u64_le(mp + 8u, 0ULL);
      if (cnf_len > 0u) {
        memcpy(mp + 16u, cnf_buf.data, cnf_len);
      }

      lean_object *hi = lean_alloc_sarray(1u, frame_bytes, frame_bytes);
      uint8_t *hp = lean_sarray_cptr(hi);
      memset(hp, 0, frame_bytes);
      write_u64_le(hp + 0u, 0ULL);
      write_u64_le(hp + 8u, (uint64_t)len1);
      write_u64_le(hp + 16u, (uint64_t)len1);
      write_u64_le(hp + 24u, 0ULL);
      write_u64_le(hp + 32u, (uint64_t)len1);
      write_u64_le(hp + 40u, (uint64_t)n_arg);

      uint64_t t_run0 = monotonic_ns();
      lean_object *res = lp_LeanQbe_LeanQbe_T_FastInterp_runPackedSafe___redArg(
          prog->pp, prog->entry_pc, hi, (lean_object *)mmap_mem,
          lean_box(0u), prog->ret_count);
      uint64_t t_run1 = monotonic_ns();
      run_ms_sum += (double)(t_run1 - t_run0) / 1e6;

      lean_object *rs_list = lean_ctor_get(res, 0);
      lean_object *mem_out = lean_ctor_get(res, 1);
      if (!lean_is_scalar(rs_list) && lean_obj_tag(rs_list) == 1u) {
        rc = lean_unbox_uint64(lean_ctor_get(rs_list, 0));
      } else {
        rc = 0ULL;
      }

      const uint8_t *mp_out = lean_sarray_cptr(mem_out);
      if (kissat_work_failed_oom(mp_out + work_off, work_bytes, rc)) {
        size_t next_work = kissat_next_work_bytes(work_bytes, max_work_bytes);
        if (next_work > work_bytes) {
          release_vm_result(res, mmap_mem, map_len);
          work_bytes = next_work;
          oom_retries++;
          __atomic_store_n(&ws->work_mb, (uint64_t)(work_bytes >> 20), __ATOMIC_RELAXED);
          __atomic_store_n(&ws->oom_retries, oom_retries, __ATOMIC_RELAXED);
          continue;
        }
      }

      /* Final attempt complete: disarm watchdog BEFORE SAT check & JSONL output. */
      disarm_real_timer();

      if (rc == 10ULL) {
        model_ok = verify_kissat_sat_model(cnf_buf.data, cnf_len, len1, 0u, mem_out) ? 1 : 0;
      }
      release_vm_result(res, mmap_mem, map_len);
      break;
    }

    double wall_ms = (double)(monotonic_ns() - t_wall0) / 1e6;
    uint64_t final_work_mb = (uint64_t)(work_bytes >> 20);
    int disagree = ((rc == 10ULL && t->exp_rc == 20) ||
                    (rc == 20ULL && t->exp_rc == 10)) ? 1 : 0;

    if (emit_jsonl_row(out_fd, t, rc, disagree, model_ok, wall_ms, xz_ms,
                       run_ms_sum, final_work_mb, oom_retries) != 0) {
      fprintf(stderr, "ERROR: failed writing JSONL row for idx=%" PRId64 "\n", t->idx);
      __atomic_store_n(&shm->abort_flag, 1u, __ATOMIC_RELEASE);
      free(cnf_buf.data);
      free(in_chunk);
      _exit(5);
    }

    __atomic_store_n(&ws->emitted, 1u, __ATOMIC_RELEASE);
    __atomic_store_n(&ws->active, 0u, __ATOMIC_RELEASE);

    if (rc == 10ULL) {
      __atomic_fetch_add(&shm->sat_count, UINT64_C(1), __ATOMIC_SEQ_CST);
    } else if (rc == 20ULL) {
      __atomic_fetch_add(&shm->unsat_count, UINT64_C(1), __ATOMIC_SEQ_CST);
    } else {
      __atomic_fetch_add(&shm->unknown_count, UINT64_C(1), __ATOMIC_SEQ_CST);
    }
    record_completion_and_progress(shm, num_tasks);

    if (rc != 0ULL && rc != 10ULL && rc != 20ULL) {
      fprintf(stderr, "ERROR [idx=%" PRId64 " %s]: unexpected solver rc=%" PRIu64 "\n",
              t->idx, t->archive_id, rc);
      __atomic_store_n(&shm->abort_flag, 1u, __ATOMIC_RELEASE);
      free(cnf_buf.data);
      free(in_chunk);
      _exit(5);
    }

    if (rc == 10ULL && model_ok != 1) {
      __atomic_fetch_add(&shm->model_fail_count, UINT64_C(1), __ATOMIC_SEQ_CST);
      __atomic_store_n(&shm->abort_flag, 1u, __ATOMIC_RELEASE);
      fprintf(stderr, "ERROR [idx=%" PRId64 " %s]: SAT MODEL VERIFICATION FAILED!\n",
              t->idx, t->archive_id);
      free(cnf_buf.data);
      free(in_chunk);
      _exit(3);
    }

    if (disagree) {
      __atomic_fetch_add(&shm->disagree_count, UINT64_C(1), __ATOMIC_SEQ_CST);
      fprintf(stderr,
              "ERROR [idx=%" PRId64 " %s]: VERDICT DISAGREEMENT (rc=%" PRIu64 " vs expected=%s)!\n",
              t->idx, t->archive_id, rc, t->expected_str);
      if (!cfg->allow_disagree) {
        __atomic_store_n(&shm->abort_flag, 1u, __ATOMIC_RELEASE);
        free(cnf_buf.data);
        free(in_chunk);
        _exit(4);
      }
    }
  }

  free(cnf_buf.data);
  free(in_chunk);
  _exit(0);
}

static void parse_expected_verdict(const char *tok, char out_str[16], int *out_rc) {
  char low[16];
  size_t i = 0u;
  for (; tok[i] != '\0' && i + 1u < sizeof(low); i++) {
    low[i] = (char)tolower((unsigned char)tok[i]);
  }
  low[i] = '\0';
  if (strcmp(low, "sat") == 0 || strcmp(low, "10") == 0) {
    memcpy(out_str, "sat", 4u);
    *out_rc = 10;
  } else if (strcmp(low, "unsat") == 0 || strcmp(low, "20") == 0) {
    memcpy(out_str, "unsat", 6u);
    *out_rc = 20;
  } else {
    memcpy(out_str, "unknown", 8u);
    *out_rc = 0;
  }
}

static char *rewrite_task_path(const char *raw_path, const WorkerConfig *cfg) {
  if (cfg->rewrite_from && cfg->rewrite_to) {
    size_t flen = strlen(cfg->rewrite_from);
    if (flen > 0u && strncmp(raw_path, cfg->rewrite_from, flen) == 0) {
      size_t tlen = strlen(cfg->rewrite_to);
      size_t rlen = strlen(raw_path + flen);
      char *out = (char *)malloc(tlen + rlen + 1u);
      if (!out) fi_oom();
      memcpy(out, cfg->rewrite_to, tlen);
      memcpy(out + tlen, raw_path + flen, rlen + 1u);
      return out;
    }
  }
  return dup_cstr(raw_path);
}

static TaskRow *load_tasks_tsv(
    const char *tsv_path, const WorkerConfig *cfg, size_t *out_count) {
  FILE *f = fopen(tsv_path, "r");
  if (!f) {
    fprintf(stderr, "ERROR: cannot open tasks TSV '%s': %s\n", tsv_path, strerror(errno));
    exit(2);
  }

  size_t cap = 1024u;
  size_t cnt = 0u;
  TaskRow *rows = (TaskRow *)malloc(cap * sizeof(TaskRow));
  if (!rows) fi_oom();

  char line[4096];
  size_t line_no = 0u;
  while (fgets(line, (int)sizeof(line), f)) {
    line_no++;
    size_t l = strlen(line);
    while (l > 0u && (line[l - 1u] == '\n' || line[l - 1u] == '\r')) {
      line[--l] = '\0';
    }
    size_t p = 0u;
    while (line[p] == ' ' || line[p] == '\t') p++;
    if (line[p] == '\0' || line[p] == '#') continue;

    char *cols[8];
    unsigned ncols = 0u;
    char *cur = line + p;
    while (ncols < 8u) {
      cols[ncols++] = cur;
      char *tab = strchr(cur, '\t');
      if (!tab) break;
      *tab = '\0';
      cur = tab + 1;
    }
    if (ncols < 6u) {
      fprintf(stderr, "ERROR: malformed TSV row at %s:%zu (expected >= 6 tab columns, got %u)\n",
              tsv_path, line_no, ncols);
      fclose(f);
      exit(2);
    }

    if (cnt == cap) {
      if (cap > SIZE_MAX / (2u * sizeof(TaskRow))) fi_oom();
      cap *= 2u;
      rows = (TaskRow *)realloc(rows, cap * sizeof(TaskRow));
      if (!rows) fi_oom();
    }

    char *endp = NULL;
    errno = 0;
    long long idx_v = strtoll(cols[0], &endp, 10);
    if (errno != 0 || !endp || *endp != '\0') {
      fprintf(stderr, "ERROR: invalid idx '%s' at %s:%zu\n", cols[0], tsv_path, line_no);
      fclose(f);
      exit(2);
    }
    errno = 0;
    unsigned long long mem_v = strtoull(cols[4], &endp, 10);
    if (errno != 0 || !endp || *endp != '\0') {
      fprintf(stderr, "ERROR: invalid mem_mb '%s' at %s:%zu\n", cols[4], tsv_path, line_no);
      fclose(f);
      exit(2);
    }
    errno = 0;
    double to_v = strtod(cols[5], &endp);
    if (errno != 0 || !endp || *endp != '\0' || to_v < 0.0) {
      fprintf(stderr, "ERROR: invalid timeout_s '%s' at %s:%zu\n", cols[5], tsv_path, line_no);
      fclose(f);
      exit(2);
    }

    TaskRow *r = &rows[cnt++];
    r->idx = (int64_t)idx_v;
    r->archive_id = dup_cstr(cols[1]);
    r->xz_path = rewrite_task_path(cols[2], cfg);
    parse_expected_verdict(cols[3], r->expected_str, &r->exp_rc);
    r->mem_mb = (uint64_t)mem_v;
    r->timeout_s = to_v;

    if (cfg->limit_rows > 0u && cnt >= cfg->limit_rows) break;
  }

  fclose(f);
  *out_count = cnt;
  return rows;
}

static void free_tasks(TaskRow *rows, size_t cnt) {
  for (size_t i = 0u; i < cnt; i++) {
    free(rows[i].archive_id);
    free(rows[i].xz_path);
  }
  free(rows);
}

static pid_t spawn_worker_slot(
    unsigned slot, const LoadedP64 *prog, const WorkerConfig *cfg,
    const TaskRow *tasks, size_t num_tasks, SharedQueue *shm, int out_fd) {
  shm->slots[slot].active = 0u;
  shm->slots[slot].emitted = 1u;
  shm->slots[slot].work_mb = 0ULL;
  shm->slots[slot].oom_retries = 0ULL;
  pid_t pid = fork();
  if (pid < 0) {
    fprintf(stderr, "ERROR: fork() failed for worker slot %u: %s\n", slot, strerror(errno));
    return -1;
  }
  if (pid == 0) {
    worker_loop(slot, prog, cfg, tasks, num_tasks, shm, out_fd);
  }
  return pid;
}

static void print_usage(const char *prog_name) {
  fprintf(
      stderr,
      "usage: %s --p64 <kissat.p64> --tasks <tasks.tsv> --out <results.jsonl|-> [options]\n"
      "options:\n"
      "  -j, --jobs <N>                  Worker processes (1..%u, default: 1)\n"
      "  --max-work-mb <MB>              Adaptive workspace ceiling in MiB (default: %llu)\n"
      "  --fuel <N>                      Pack64VM Kissat fuel word (default: %" PRIu64 ")\n"
      "  --timeout-s <SEC>               Override per-row TSV timeout_s (default: use TSV)\n"
      "  --limit <N>                     Process only first N TSV rows (default: all)\n"
      "  --rewrite-prefix <FROM=TO>      Rewrite leading path prefix on TSV xz_path column\n"
      "  --allow-disagree                Record disagreements without aborting sweep early\n"
      "  -h, --help                      Show this help message\n",
      prog_name,
      FI_ARCHIVE_MAX_WORKERS,
      (unsigned long long)KISSAT_WORK_DEFAULT_MB,
      FI_ARCHIVE_DEFAULT_FUEL);
}

int main(int argc, char **argv) {
  WorkerConfig cfg;
  memset(&cfg, 0, sizeof(cfg));
  cfg.jobs = 1u;
  cfg.max_work_mb = KISSAT_WORK_DEFAULT_MB;
  cfg.fuel = FI_ARCHIVE_DEFAULT_FUEL;
  cfg.timeout_override_s = 0.0;
  cfg.limit_rows = 0u;
  cfg.allow_disagree = 0;

  char *rewrite_buf = NULL;

  for (int i = 1; i < argc; i++) {
    if (strcmp(argv[i], "-h") == 0 || strcmp(argv[i], "--help") == 0) {
      print_usage(argv[0]);
      free(rewrite_buf);
      return 0;
    } else if (strcmp(argv[i], "--p64") == 0 && i + 1 < argc) {
      cfg.p64_path = argv[++i];
    } else if (strcmp(argv[i], "--tasks") == 0 && i + 1 < argc) {
      cfg.tasks_path = argv[++i];
    } else if (strcmp(argv[i], "--out") == 0 && i + 1 < argc) {
      cfg.out_path = argv[++i];
    } else if ((strcmp(argv[i], "-j") == 0 || strcmp(argv[i], "--jobs") == 0) && i + 1 < argc) {
      unsigned long v = strtoul(argv[++i], NULL, 10);
      if (v < 1UL || v > (unsigned long)FI_ARCHIVE_MAX_WORKERS) {
        fprintf(stderr, "ERROR: --jobs must be in 1..%u\n", FI_ARCHIVE_MAX_WORKERS);
        free(rewrite_buf);
        return 2;
      }
      cfg.jobs = (unsigned)v;
    } else if (strcmp(argv[i], "--max-work-mb") == 0 && i + 1 < argc) {
      unsigned long long v = strtoull(argv[++i], NULL, 10);
      if (v < 16ULL || v > 65536ULL) {
        fprintf(stderr, "ERROR: --max-work-mb must be in [16, 65536]\n");
        free(rewrite_buf);
        return 2;
      }
      cfg.max_work_mb = (uint64_t)v;
    } else if (strcmp(argv[i], "--fuel") == 0 && i + 1 < argc) {
      cfg.fuel = (uint64_t)strtoull(argv[++i], NULL, 10);
    } else if (strcmp(argv[i], "--timeout-s") == 0 && i + 1 < argc) {
      cfg.timeout_override_s = strtod(argv[++i], NULL);
      if (cfg.timeout_override_s <= 0.0) {
        fprintf(stderr, "ERROR: --timeout-s must be > 0\n");
        free(rewrite_buf);
        return 2;
      }
    } else if (strcmp(argv[i], "--limit") == 0 && i + 1 < argc) {
      cfg.limit_rows = (size_t)strtoull(argv[++i], NULL, 10);
    } else if (strcmp(argv[i], "--rewrite-prefix") == 0 && i + 1 < argc) {
      free(rewrite_buf);
      rewrite_buf = dup_cstr(argv[++i]);
      char *eq = strchr(rewrite_buf, '=');
      if (!eq || eq == rewrite_buf) {
        fprintf(stderr, "ERROR: --rewrite-prefix expects FROM=TO\n");
        free(rewrite_buf);
        return 2;
      }
      *eq = '\0';
      cfg.rewrite_from = rewrite_buf;
      cfg.rewrite_to = eq + 1;
    } else if (strcmp(argv[i], "--allow-disagree") == 0) {
      cfg.allow_disagree = 1;
    } else {
      fprintf(stderr, "ERROR: unknown argument '%s'\n", argv[i]);
      print_usage(argv[0]);
      free(rewrite_buf);
      return 2;
    }
  }

  if (!cfg.tasks_path || !cfg.out_path) {
    print_usage(argv[0]);
    free(rewrite_buf);
    return 2;
  }

  char resolved_p64[1024];
  resolve_p64_path(argv[0], NULL, cfg.p64_path, "kissat", resolved_p64, sizeof(resolved_p64));

  uint64_t t_boot0 = monotonic_ns();
  LoadedP64 prog;
  load_p64_file(resolved_p64, &prog);

  size_t num_tasks = 0u;
  TaskRow *tasks = load_tasks_tsv(cfg.tasks_path, &cfg, &num_tasks);

  int out_fd = STDOUT_FILENO;
  if (strcmp(cfg.out_path, "-") != 0) {
    out_fd = open(cfg.out_path, O_WRONLY | O_CREAT | O_TRUNC | O_APPEND, 0644);
    if (out_fd < 0) {
      fprintf(stderr, "ERROR: cannot open output '%s': %s\n", cfg.out_path, strerror(errno));
      free_tasks(tasks, num_tasks);
      free(rewrite_buf);
      return 2;
    }
  }

  if (num_tasks == 0u) {
    if (out_fd != STDOUT_FILENO) close(out_fd);
    free_tasks(tasks, num_tasks);
    free(rewrite_buf);
    fprintf(stderr, "[kissat_fi_archive_worker] 0 tasks in '%s'\n", cfg.tasks_path);
    return 0;
  }

  SharedQueue *shm = (SharedQueue *)mmap(
      NULL, sizeof(SharedQueue), PROT_READ | PROT_WRITE, MAP_SHARED | MAP_ANONYMOUS, -1, 0);
  if (shm == MAP_FAILED) {
    fprintf(stderr, "ERROR: mmap(SharedQueue) failed: %s\n", strerror(errno));
    if (out_fd != STDOUT_FILENO) close(out_fd);
    free_tasks(tasks, num_tasks);
    free(rewrite_buf);
    return 2;
  }
  memset(shm, 0, sizeof(*shm));
  shm->boot_ns = t_boot0;

  struct sigaction sa_term;
  memset(&sa_term, 0, sizeof(sa_term));
  sa_term.sa_handler = master_term_handler;
  sigemptyset(&sa_term.sa_mask);
  sa_term.sa_flags = 0;
  (void)sigaction(SIGINT, &sa_term, NULL);
  (void)sigaction(SIGTERM, &sa_term, NULL);

  unsigned nslots = cfg.jobs;
  if ((size_t)nslots > num_tasks) nslots = (unsigned)num_tasks;

  fprintf(stderr,
          "[kissat_fi_archive_worker] start tasks=%zu jobs=%u max_work_mb=%" PRIu64 "\n",
          num_tasks, nslots, cfg.max_work_mb);
  fflush(stderr);

  pid_t slot_pids[FI_ARCHIVE_MAX_WORKERS];
  for (unsigned s = 0u; s < FI_ARCHIVE_MAX_WORKERS; s++) slot_pids[s] = -1;

  unsigned live_children = 0u;
  int master_rc = 0;
  for (unsigned s = 0u; s < nslots; s++) {
    pid_t pid = spawn_worker_slot(s, &prog, &cfg, tasks, num_tasks, shm, out_fd);
    if (pid < 0) {
      __atomic_store_n(&shm->abort_flag, 1u, __ATOMIC_RELEASE);
      master_rc = 2;
      break;
    }
    slot_pids[s] = pid;
    live_children++;
  }

  while (live_children > 0u) {
    if (g_master_stop_sig != 0) {
      __atomic_store_n(&shm->abort_flag, 1u, __ATOMIC_RELEASE);
      for (unsigned s = 0u; s < nslots; s++) {
        if (slot_pids[s] > 0) (void)kill(slot_pids[s], SIGKILL);
      }
      master_rc = 128 + (int)g_master_stop_sig;
    }

    int status = 0;
    pid_t wpid = waitpid(-1, &status, 0);
    if (wpid < 0) {
      if (errno == EINTR) continue;
      break;
    }

    int slot = -1;
    for (unsigned s = 0u; s < nslots; s++) {
      if (slot_pids[s] == wpid) {
        slot = (int)s;
        slot_pids[s] = -1;
        live_children--;
        break;
      }
    }
    if (slot < 0) continue;

    int is_timeout = (WIFEXITED(status) && WEXITSTATUS(status) == 124) ||
                     (WIFSIGNALED(status) && WTERMSIG(status) == SIGALRM);
    if (is_timeout) {
      WorkerSlot *ws = &shm->slots[slot];
      if (__atomic_load_n(&ws->active, __ATOMIC_ACQUIRE) != 0u &&
          __atomic_load_n(&ws->emitted, __ATOMIC_ACQUIRE) == 0u) {
        size_t tidx = ws->cur_task;
        if (tidx < num_tasks) {
          const TaskRow *t = &tasks[tidx];
          double wall_ms = (double)(monotonic_ns() - ws->start_ns) / 1e6;
          double xz_ms = ws->xz_ms;
          double run_ms = (wall_ms > xz_ms) ? (wall_ms - xz_ms) : 0.0;
          uint64_t work_mb = __atomic_load_n(&ws->work_mb, __ATOMIC_ACQUIRE);
          uint64_t oom_retries = __atomic_load_n(&ws->oom_retries, __ATOMIC_ACQUIRE);
          if (emit_jsonl_row(out_fd, t, 124ULL, 0, -1, wall_ms, xz_ms,
                             run_ms, work_mb, oom_retries) != 0) {
            master_rc = 5;
            __atomic_store_n(&shm->abort_flag, 1u, __ATOMIC_RELEASE);
          }
          __atomic_fetch_add(&shm->timeout_count, UINT64_C(1), __ATOMIC_SEQ_CST);
          record_completion_and_progress(shm, num_tasks);
        }
        ws->emitted = 1u;
        ws->active = 0u;
      }

      if (g_master_stop_sig == 0 &&
          __atomic_load_n(&shm->abort_flag, __ATOMIC_ACQUIRE) == 0u &&
          __atomic_load_n(&shm->next_task, __ATOMIC_ACQUIRE) < num_tasks) {
        pid_t npid = spawn_worker_slot((unsigned)slot, &prog, &cfg, tasks, num_tasks, shm, out_fd);
        if (npid < 0) {
          master_rc = 2;
          __atomic_store_n(&shm->abort_flag, 1u, __ATOMIC_RELEASE);
        } else {
          slot_pids[slot] = npid;
          live_children++;
        }
      }
    } else if (WIFEXITED(status) && WEXITSTATUS(status) == 0) {
      /* Worker drained queue cleanly */
    } else {
      int ec = WIFEXITED(status) ? WEXITSTATUS(status)
                                 : (WIFSIGNALED(status) ? (128 + WTERMSIG(status)) : 1);
      if (master_rc == 0) master_rc = (ec != 0) ? ec : 1;
      __atomic_store_n(&shm->abort_flag, 1u, __ATOMIC_RELEASE);
    }
  }

  uint64_t total_done = shm->sat_count + shm->unsat_count + shm->unknown_count + shm->timeout_count;
  double total_wall_s = (double)(monotonic_ns() - t_boot0) / 1e9;
  fprintf(
      stderr,
      "[kissat_fi_archive_worker] done=%" PRIu64 "/%zu sat=%" PRIu64 " unsat=%" PRIu64
      " unknown=%" PRIu64 " timeout=%" PRIu64 " disagree=%" PRIu64
      " model_fail=%" PRIu64 " io_err=%" PRIu64 " jobs=%u wall_s=%.3f\n",
      total_done, num_tasks, shm->sat_count, shm->unsat_count,
      shm->unknown_count, shm->timeout_count, shm->disagree_count,
      shm->model_fail_count, shm->io_err_count, nslots, total_wall_s);

  if (master_rc == 0) {
    if (shm->model_fail_count > 0ULL) master_rc = 3;
    else if (shm->disagree_count > 0ULL && !cfg.allow_disagree) master_rc = 4;
    else if (shm->io_err_count > 0ULL) master_rc = 5;
    else if (total_done != (uint64_t)num_tasks) master_rc = 6;
  }

  munmap(shm, sizeof(*shm));
  if (out_fd != STDOUT_FILENO) close(out_fd);
  free_tasks(tasks, num_tasks);
  free(rewrite_buf);
  return master_rc;
}
