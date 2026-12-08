/*
 * Zero-dependency static C99 bare-metal DevRez benchmark runner for Sundance.
 *
 * Compiles with `gcc/clang -std=c99 -O2 -Wall -Wextra -Werror -static` (x86_64)
 * and `aarch64-clang -std=c99 -O2 -Wall -Wextra -Werror -static` (aarch64) with
 * zero `-lm` or dynamic library dependencies for `gcontain` execution.
 *
 * Enforces `RLIMIT_AS` + `RLIMIT_CPU` + `CLOCK_MONOTONIC` process-group `SIGKILL`
 * timeouts, Socket-0 physical core pinning (`sched_setaffinity`), inline
 * `sundance_chk_qbe` certificate verification, and 4-stage per-instance timing
 * (`solve_only_ms`, `solve_emit_ms`, `check_ms`, `total_certified_ms`, `cert_bytes`)
 * in `sundance_bench_v1` JSONL.
 */
#define _GNU_SOURCE
#include <ctype.h>
#include <errno.h>
#include <fcntl.h>
#include <inttypes.h>
#include <poll.h>
#include <sched.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/resource.h>
#include <sys/stat.h>
#include <sys/time.h>
#include <sys/types.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

#define MAX_INSTANCES 4096
#define MAX_LANES 16
#define MAX_CPUS 1024
#define MAX_WORKERS 128
#define MAX_EXEC_ARGS 64
#define CAPTURE_CAP 65536

typedef struct {
  char id[128];
  char theory[64];
  char kind[32]; /* smt2 | cpc1_chk */
  char rel_path[512];
  char sha256[80];
  char expected[32]; /* sat | unsat | unknown | any */
  char cert_rel[512];
} BenchInstance;

typedef struct {
  char lane_id[64];
  char kind[32]; /* sundance_4stage | checker_only | external_smt2 */
  char solver_bin[512];
  char checker_bin[512];
  char alt_checker_bin[512];
} BenchLane;

typedef struct {
  int exit_code;
  int term_sig;
  int timed_out;
  int oom_killed;
  double wall_ms;
  long peak_rss_kb;
  char stdout_buf[CAPTURE_CAP];
  char stderr_tail[256];
} ProcResult;

typedef struct {
  int has_rc;
  uint64_t rc;
  int has_internal_ms;
  double internal_ms;
  int has_check_ms;
  double check_ms;
  int has_check_rc;
  int check_rc;
  int has_model_ok;
  int model_ok;
  uint64_t engine_id;
  uint64_t n_nodes;
  uint64_t n_asserts;
  uint64_t cert_steps;
  char telem_hash[32];
} ParsedTelem;

typedef struct {
  uint32_t cert_steps;
  int has_subart;
  int n_kinds;
  char kinds[10][16];
} CertSummary;

typedef struct {
  int inst_idx;
  int lane_idx;
  int rep;
  int cpu;
  char verdict[24];
  char proof_mode[32];
  double solve_only_ms;
  double solve_emit_ms;
  double check_ms;
  double total_certified_ms;
  int has_check_c0_ms;
  double check_c0_ms;
  int has_check_rc;
  int check_rc;
  int has_model_ok;
  int model_ok;
  uint64_t prob_bytes;
  uint64_t cert_bytes;
  uint32_t cert_steps;
  int n_subcerts;
  char subcerts[10][16];
  long peak_rss_kb;
  int exit_code;
  uint64_t engine_id;
  uint64_t n_nodes;
  uint64_t n_asserts;
  char telem_hash[32];
  char error_tag[64];
} BenchRow;

typedef struct {
  int cpu;
  int pkg;
  int siblings[64];
  int nsiblings;
} PhysCore;

typedef struct {
  uint64_t idle;
  uint64_t total;
  int valid;
} CpuStat;

static double now_sec(void) {
  struct timespec ts;
  clock_gettime(CLOCK_MONOTONIC, &ts);
  return (double)ts.tv_sec + (double)ts.tv_nsec * 1e-9;
}

static const char *host_arch_str(void) {
#if defined(__x86_64__) || defined(_M_X64)
  return "x86_64";
#elif defined(__aarch64__)
  return "aarch64";
#else
  return "unknown";
#endif
}

static void detect_cpu_model(char *out, size_t cap) {
  snprintf(out, cap, "%s", host_arch_str());
  FILE *f = fopen("/proc/cpuinfo", "r");
  if (!f) return;
  char line[512];
  while (fgets(line, sizeof(line), f)) {
    if (strncmp(line, "model name", 10) == 0 || strncmp(line, "Model", 5) == 0 ||
        strncmp(line, "Processor", 9) == 0) {
      char *colon = strchr(line, ':');
      if (colon) {
        colon++;
        while (*colon == ' ' || *colon == '\t') colon++;
        size_t len = strlen(colon);
        while (len > 0 && (colon[len - 1] == '\n' || colon[len - 1] == '\r' || colon[len - 1] == ' ')) {
          colon[--len] = '\0';
        }
        if (len > 0) {
          snprintf(out, cap, "%s", colon);
          break;
        }
      }
    }
  }
  fclose(f);
}

static void json_write_escaped(FILE *f, const char *s) {
  fputc('"', f);
  if (s) {
    for (const unsigned char *p = (const unsigned char *)s; *p; p++) {
      if (*p == '"' || *p == '\\') {
        fputc('\\', f);
        fputc((int)*p, f);
      } else if (*p == '\n') {
        fputs("\\n", f);
      } else if (*p == '\r') {
        fputs("\\r", f);
      } else if (*p == '\t') {
        fputs("\\t", f);
      } else if (*p < 0x20) {
        fprintf(f, "\\u%04x", (unsigned)*p);
      } else {
        fputc((int)*p, f);
      }
    }
  }
  fputc('"', f);
}

static int read_int_file(const char *path, int defv) {
  FILE *f = fopen(path, "r");
  if (!f) return defv;
  int v = defv;
  if (fscanf(f, "%d", &v) != 1) v = defv;
  fclose(f);
  return v;
}

static int parse_sibling_list(const char *path, int fallback_cpu, int *out, int cap) {
  FILE *f = fopen(path, "r");
  if (!f) {
    if (cap > 0) { out[0] = fallback_cpu; return 1; }
    return 0;
  }
  char buf[512];
  if (!fgets(buf, sizeof(buf), f)) {
    fclose(f);
    if (cap > 0) { out[0] = fallback_cpu; return 1; }
    return 0;
  }
  fclose(f);
  int cnt = 0;
  char *save = NULL;
  for (char *tok = strtok_r(buf, ",\n\r", &save); tok && cnt < cap;
       tok = strtok_r(NULL, ",\n\r", &save)) {
    char *dash = strchr(tok, '-');
    if (dash) {
      *dash = '\0';
      int a = atoi(tok);
      int b = atoi(dash + 1);
      for (int c = a; c <= b && cnt < cap; c++) out[cnt++] = c;
    } else {
      out[cnt++] = atoi(tok);
    }
  }
  if (cnt == 0 && cap > 0) { out[0] = fallback_cpu; return 1; }
  return cnt;
}

static int read_proc_stat(CpuStat *stats, int max_cpus) {
  FILE *f = fopen("/proc/stat", "r");
  if (!f) return 0;
  for (int i = 0; i < max_cpus; i++) stats[i].valid = 0;
  char line[1024];
  int found = 0;
  while (fgets(line, sizeof(line), f)) {
    if (strncmp(line, "cpu", 3) != 0 || line[3] < '0' || line[3] > '9') continue;
    char *endp = NULL;
    long cid = strtol(line + 3, &endp, 10);
    if (cid < 0 || cid >= max_cpus || !endp) continue;
    uint64_t vals[10];
    int nvals = 0;
    char *p = endp;
    while (*p && nvals < 10) {
      while (*p == ' ' || *p == '\t') p++;
      if (*p < '0' || *p > '9') break;
      vals[nvals++] = (uint64_t)strtoull(p, &p, 10);
    }
    if (nvals >= 4) {
      uint64_t tot = 0;
      for (int i = 0; i < nvals; i++) tot += vals[i];
      stats[cid].idle = vals[3] + (nvals >= 5 ? vals[4] : 0ULL);
      stats[cid].total = tot;
      stats[cid].valid = 1;
      found++;
    }
  }
  fclose(f);
  return found > 0;
}

static int discover_physical_cores(const char *cpu_spec, int no_pin, int *out_cpus, int max_out) {
  if (no_pin || max_out <= 0) return 0;
  cpu_set_t allowed;
  CPU_ZERO(&allowed);
  int have_allowed = (sched_getaffinity(0, sizeof(allowed), &allowed) == 0);

  if (strcmp(cpu_spec, "auto") != 0) {
    char *endp = NULL;
    long v = strtol(cpu_spec, &endp, 10);
    if (!cpu_spec[0] || !endp || *endp != '\0' || v < 0 || v >= CPU_SETSIZE) {
      fprintf(stderr, "ERROR: invalid --cpu '%s'\n", cpu_spec);
      return -1;
    }
    if (have_allowed && !CPU_ISSET((int)v, &allowed)) {
      fprintf(stderr, "ERROR: requested --cpu %ld not in affinity mask\n", v);
      return -1;
    }
    out_cpus[0] = (int)v;
    return 1;
  }

  int nproc = (int)sysconf(_SC_NPROCESSORS_ONLN);
  if (nproc <= 0) nproc = 1;
  if (nproc > MAX_CPUS) nproc = MAX_CPUS;

  PhysCore cores[MAX_CPUS];
  int ncores = 0;
  int seen_pkg[MAX_CPUS];
  int seen_core[MAX_CPUS];

  for (int pass = 0; pass < 2; pass++) {
    for (int cpu = 0; cpu < nproc; cpu++) {
      if (have_allowed && !CPU_ISSET(cpu, &allowed)) continue;
      char p_pkg[256], p_core[256], p_sib[256];
      snprintf(p_pkg, sizeof(p_pkg), "/sys/devices/system/cpu/cpu%d/topology/physical_package_id", cpu);
      snprintf(p_core, sizeof(p_core), "/sys/devices/system/cpu/cpu%d/topology/core_id", cpu);
      snprintf(p_sib, sizeof(p_sib), "/sys/devices/system/cpu/cpu%d/topology/thread_siblings_list", cpu);
      int pkg = read_int_file(p_pkg, 0);
      if (pass == 0 && pkg != 0) continue;
      if (pass == 1 && pkg == 0) continue;
      int core_id = read_int_file(p_core, cpu);
      int dup = 0;
      for (int i = 0; i < ncores; i++) {
        if (seen_pkg[i] == pkg && seen_core[i] == core_id) { dup = 1; break; }
      }
      if (dup || ncores >= MAX_CPUS) continue;
      seen_pkg[ncores] = pkg;
      seen_core[ncores] = core_id;
      cores[ncores].cpu = cpu;
      cores[ncores].pkg = pkg;
      cores[ncores].nsiblings = parse_sibling_list(p_sib, cpu, cores[ncores].siblings, 64);
      ncores++;
    }
  }

  if (ncores == 0) {
    for (int cpu = 0; cpu < nproc && ncores < max_out; cpu++) {
      if (!have_allowed || CPU_ISSET(cpu, &allowed)) out_cpus[ncores++] = cpu;
    }
    if (ncores == 0) { out_cpus[0] = 0; ncores = 1; }
    return ncores;
  }

  double score[MAX_CPUS];
  for (int i = 0; i < ncores; i++) score[i] = (cores[i].pkg == 0 ? 10.0 : 0.0);
  CpuStat s0[MAX_CPUS], s1[MAX_CPUS];
  if (read_proc_stat(s0, MAX_CPUS)) {
    struct timespec sl = {0, 40000000};
    nanosleep(&sl, NULL);
    if (read_proc_stat(s1, MAX_CPUS)) {
      for (int i = 0; i < ncores; i++) {
        double min_sib = 1.0;
        for (int j = 0; j < cores[i].nsiblings; j++) {
          int sc = cores[i].siblings[j];
          if (sc >= 0 && sc < MAX_CPUS && s0[sc].valid && s1[sc].valid) {
            uint64_t dt = s1[sc].total - s0[sc].total;
            uint64_t di = s1[sc].idle - s0[sc].idle;
            double f = dt > 0 ? ((double)di / (double)dt) : 1.0;
            if (f < min_sib) min_sib = f;
          }
        }
        score[i] += min_sib;
      }
    }
  }

  int used[MAX_CPUS];
  memset(used, 0, sizeof(used));
  int nout = 0;
  while (nout < ncores && nout < max_out) {
    int best = -1;
    double best_sc = -1e9;
    for (int i = 0; i < ncores; i++) {
      if (!used[i] && score[i] > best_sc) {
        best_sc = score[i];
        best = i;
      }
    }
    if (best < 0) break;
    used[best] = 1;
    out_cpus[nout++] = cores[best].cpu;
  }
  return nout;
}

static void resolve_rel(const char *bundle_dir, const char *rel, char *out, size_t cap) {
  if (!rel || !rel[0] || strcmp(rel, "-") == 0) {
    out[0] = '\0';
    return;
  }
  if (rel[0] == '/' || !bundle_dir || !bundle_dir[0]) {
    snprintf(out, cap, "%s", rel);
  } else {
    snprintf(out, cap, "%s/%s", bundle_dir, rel);
  }
}

static uint64_t file_size_u64(const char *path) {
  struct stat st;
  if (!path || !path[0] || stat(path, &st) != 0 || st.st_size < 0) return 0ULL;
  return (uint64_t)st.st_size;
}

static uint32_t rd_u32_le(const uint8_t *p, size_t off) {
  return (uint32_t)p[off] | ((uint32_t)p[off + 1] << 8) |
         ((uint32_t)p[off + 2] << 16) | ((uint32_t)p[off + 3] << 24);
}

static void add_subcert_kind(CertSummary *cs, const char *k) {
  for (int i = 0; i < cs->n_kinds; i++) {
    if (strcmp(cs->kinds[i], k) == 0) return;
  }
  if (cs->n_kinds < 10) {
    snprintf(cs->kinds[cs->n_kinds], sizeof(cs->kinds[cs->n_kinds]), "%s", k);
    cs->n_kinds++;
  }
}

static void inspect_cpcp_file(const char *cert_path, CertSummary *cs) {
  memset(cs, 0, sizeof(*cs));
  FILE *f = fopen(cert_path, "rb");
  if (!f) return;
  if (fseek(f, 0, SEEK_END) != 0) { fclose(f); return; }
  long fsz = ftell(f);
  if (fsz < 64) { fclose(f); return; }
  rewind(f);
  size_t n = (size_t)fsz;
  uint8_t *buf = (uint8_t *)malloc(n);
  if (!buf) { fclose(f); return; }
  if (fread(buf, 1, n, f) != n) { free(buf); fclose(f); return; }
  fclose(f);

  if (rd_u32_le(buf, 0) != 0x50435043u || rd_u32_le(buf, 4) != 1u) {
    free(buf);
    return;
  }
  uint64_t nsx = rd_u32_le(buf, 8);
  uint64_t nsyx = rd_u32_le(buf, 12);
  uint64_t nnx = rd_u32_le(buf, 16);
  uint64_t npx = rd_u32_le(buf, 20);
  uint64_t nlx = rd_u32_le(buf, 24);
  uint32_t nsteps = rd_u32_le(buf, 28);
  uint64_t swords = rd_u32_le(buf, 32);
  cs->cert_steps = nsteps;

  uint64_t pool_bytes = ((npx * 4ULL) + 7ULL) & ~7ULL;
  uint64_t step_off = 64ULL + nsx * 16ULL + nsyx * 16ULL + nnx * 16ULL + pool_bytes + nlx * 8ULL;
  if (step_off + swords * 4ULL <= (uint64_t)n) {
    uint64_t pos = 0ULL;
    for (uint32_t s = 0; s < nsteps; s++) {
      if (pos + 4ULL > swords) break;
      size_t soff = (size_t)(step_off + pos * 4ULL);
      uint32_t opc = rd_u32_le(buf, soff) & 0xFFFFu;
      uint64_t np = rd_u32_le(buf, soff + 8);
      uint64_t na = rd_u32_le(buf, soff + 12);
      if (opc == 0x0082u) add_subcert_kind(cs, "subCc");
      else if (opc == 0x0083u) add_subcert_kind(cs, "subLrat");
      else if (opc == 0x0084u) add_subcert_kind(cs, "subLfk");
      else if (opc == 0x0085u) add_subcert_kind(cs, "subBvp");
      else if (opc == 0x0087u) add_subcert_kind(cs, "subLia");
      else if (opc == 0x0088u) { cs->has_subart = 1; add_subcert_kind(cs, "subArt"); }
      else if (opc >= 0x00C0u && opc <= 0x00C2u) add_subcert_kind(cs, "quant");
      else if (opc >= 0x00D0u && opc <= 0x00D8u) add_subcert_kind(cs, "dt");
      if (pos + 4ULL + np + na > swords) break;
      pos += 4ULL + np + na;
    }
  }
  free(buf);
}

static void drain_fd(int fd, char *dst, size_t cap, size_t *len, int *eof_flag) {
  char tmp[4096];
  for (;;) {
    ssize_t n = read(fd, tmp, sizeof(tmp));
    if (n > 0) {
      size_t cp = (size_t)n;
      if (*len + cp >= cap - 1) cp = cap - 1 - *len;
      if (cp > 0) {
        memcpy(dst + *len, tmp, cp);
        *len += cp;
      }
    } else if (n == 0) {
      *eof_flag = 1;
      break;
    } else {
      if (errno == EINTR) continue;
      if (errno == EAGAIN || errno == EWOULDBLOCK) break;
      *eof_flag = 1;
      break;
    }
  }
}

static void run_bounded_proc(char *const argv[], int cpu, double timeout_s, uint64_t mem_mb,
                             ProcResult *out) {
  memset(out, 0, sizeof(*out));
  int p_out[2], p_err[2];
  if (pipe(p_out) != 0) {
    out->exit_code = -1;
    snprintf(out->stderr_tail, sizeof(out->stderr_tail), "pipe failed");
    return;
  }
  if (pipe(p_err) != 0) {
    close(p_out[0]); close(p_out[1]);
    out->exit_code = -1;
    snprintf(out->stderr_tail, sizeof(out->stderr_tail), "pipe failed");
    return;
  }

  double t0 = now_sec();
  pid_t pid = fork();
  if (pid < 0) {
    close(p_out[0]); close(p_out[1]);
    close(p_err[0]); close(p_err[1]);
    out->exit_code = -1;
    snprintf(out->stderr_tail, sizeof(out->stderr_tail), "fork failed");
    return;
  }
  if (pid == 0) {
    setpgid(0, 0);
    if (cpu >= 0) {
      cpu_set_t mask;
      CPU_ZERO(&mask);
      CPU_SET(cpu, &mask);
      if (sched_setaffinity(0, sizeof(mask), &mask) != 0) _exit(125);
    }
    if (mem_mb > 0ULL) {
      struct rlimit rl_as;
      uint64_t bytes = mem_mb * 1024ULL * 1024ULL;
      rl_as.rlim_cur = (rlim_t)bytes;
      rl_as.rlim_max = (rlim_t)bytes;
      (void)setrlimit(RLIMIT_AS, &rl_as);
    }
    if (timeout_s > 0.0) {
      struct rlimit rl_cpu;
      rlim_t cpu_s = (rlim_t)((uint64_t)timeout_s + 3ULL);
      rl_cpu.rlim_cur = cpu_s;
      rl_cpu.rlim_max = cpu_s;
      (void)setrlimit(RLIMIT_CPU, &rl_cpu);
    }
    int devnull = open("/dev/null", O_RDONLY);
    if (devnull >= 0) {
      (void)dup2(devnull, STDIN_FILENO);
      if (devnull > 2) close(devnull);
    }
    (void)dup2(p_out[1], STDOUT_FILENO);
    (void)dup2(p_err[1], STDERR_FILENO);
    close(p_out[0]); close(p_out[1]);
    close(p_err[0]); close(p_err[1]);
    execv(argv[0], argv);
    fprintf(stderr, "execv(%s) failed: %s\n", argv[0], strerror(errno));
    _exit(127);
  }

  (void)setpgid(pid, pid);
  close(p_out[1]);
  close(p_err[1]);
  (void)fcntl(p_out[0], F_SETFL, O_NONBLOCK);
  (void)fcntl(p_err[0], F_SETFL, O_NONBLOCK);

  char err_buf[4096];
  size_t out_len = 0, err_len = 0;
  int eof_out = 0, eof_err = 0;
  while (!eof_out || !eof_err) {
    double elapsed = now_sec() - t0;
    if (timeout_s > 0.0 && elapsed >= timeout_s) {
      out->timed_out = 1;
      (void)kill(-pid, SIGKILL);
      (void)kill(pid, SIGKILL);
      break;
    }
    int rem_ms = 50;
    if (timeout_s > 0.0) {
      double rem_s = timeout_s - elapsed;
      if (rem_s * 1000.0 < (double)rem_ms) rem_ms = (int)(rem_s * 1000.0) + 1;
      if (rem_ms < 1) rem_ms = 1;
    }
    struct pollfd pfds[2];
    pfds[0].fd = eof_out ? -1 : p_out[0];
    pfds[0].events = POLLIN;
    pfds[0].revents = 0;
    pfds[1].fd = eof_err ? -1 : p_err[0];
    pfds[1].events = POLLIN;
    pfds[1].revents = 0;
    int pr = poll(pfds, 2, rem_ms);
    if (pr > 0) {
      if (!eof_out && (pfds[0].revents & (POLLIN | POLLHUP | POLLERR))) {
        drain_fd(p_out[0], out->stdout_buf, sizeof(out->stdout_buf), &out_len, &eof_out);
      }
      if (!eof_err && (pfds[1].revents & (POLLIN | POLLHUP | POLLERR))) {
        drain_fd(p_err[0], err_buf, sizeof(err_buf), &err_len, &eof_err);
      }
    }
  }
  drain_fd(p_out[0], out->stdout_buf, sizeof(out->stdout_buf), &out_len, &eof_out);
  drain_fd(p_err[0], err_buf, sizeof(err_buf), &err_len, &eof_err);
  close(p_out[0]);
  close(p_err[0]);
  out->stdout_buf[out_len] = '\0';
  err_buf[err_len] = '\0';

  int status = 0;
  struct rusage ru;
  memset(&ru, 0, sizeof(ru));
  while (wait4(pid, &status, 0, &ru) < 0) {
    if (errno != EINTR) break;
  }
  out->wall_ms = (now_sec() - t0) * 1000.0;
  out->peak_rss_kb = (long)ru.ru_maxrss;

  if (WIFEXITED(status)) {
    out->exit_code = WEXITSTATUS(status);
    if (out->exit_code == 137 || out->exit_code == 99) out->oom_killed = 1;
  } else if (WIFSIGNALED(status)) {
    out->term_sig = WTERMSIG(status);
    out->exit_code = 128 + out->term_sig;
    if (out->term_sig == SIGXCPU) out->timed_out = 1;
    else if (!out->timed_out && (out->term_sig == SIGKILL || out->term_sig == SIGSEGV ||
                                 out->term_sig == SIGABRT)) {
      if (strstr(err_buf, "OOM") != NULL || strstr(err_buf, "mmap") != NULL) out->oom_killed = 1;
    }
  }

  size_t tail_off = err_len > 220 ? (err_len - 220) : 0;
  snprintf(out->stderr_tail, sizeof(out->stderr_tail), "%s", err_buf + tail_off);
}

static int find_json_num(const char *s, const char *key, double *out_v) {
  char pat[96];
  snprintf(pat, sizeof(pat), "\"%s\":", key);
  const char *p = strstr(s, pat);
  if (!p) return 0;
  p += strlen(pat);
  while (*p == ' ' || *p == '\t') p++;
  if (strncmp(p, "null", 4) == 0) return 0;
  char *endp = NULL;
  double v = strtod(p, &endp);
  if (endp == p) return 0;
  *out_v = v;
  return 1;
}

static int find_json_u64(const char *s, const char *key, uint64_t *out_v) {
  char pat[96];
  snprintf(pat, sizeof(pat), "\"%s\":", key);
  const char *p = strstr(s, pat);
  if (!p) return 0;
  p += strlen(pat);
  while (*p == ' ' || *p == '\t') p++;
  if (*p < '0' || *p > '9') return 0;
  char *endp = NULL;
  unsigned long long v = strtoull(p, &endp, 10);
  if (endp == p) return 0;
  *out_v = (uint64_t)v;
  return 1;
}

static int find_json_str(const char *s, const char *key, char *dst, size_t cap) {
  char pat[96];
  snprintf(pat, sizeof(pat), "\"%s\":\"", key);
  const char *p = strstr(s, pat);
  if (!p) return 0;
  p += strlen(pat);
  size_t i = 0;
  while (*p && *p != '"' && i + 1 < cap) dst[i++] = *p++;
  dst[i] = '\0';
  return *p == '"';
}

static void parse_telem_output(const char *txt, ParsedTelem *pt) {
  memset(pt, 0, sizeof(*pt));
  snprintf(pt->telem_hash, sizeof(pt->telem_hash), "0x0000000000000000");
  uint64_t u = 0;
  double d = 0.0;
  if (find_json_u64(txt, "rc", &u)) { pt->has_rc = 1; pt->rc = u; }
  if (find_json_num(txt, "internal_ms", &d)) { pt->has_internal_ms = 1; pt->internal_ms = d; }
  if (find_json_num(txt, "check_ms", &d)) { pt->has_check_ms = 1; pt->check_ms = d; }
  if (find_json_u64(txt, "check_rc", &u)) { pt->has_check_rc = 1; pt->check_rc = (int)u; }
  if (find_json_u64(txt, "model_ok", &u)) { pt->has_model_ok = 1; pt->model_ok = (int)u; }
  (void)find_json_u64(txt, "engine_id", &pt->engine_id);
  (void)find_json_u64(txt, "n_nodes", &pt->n_nodes);
  (void)find_json_u64(txt, "n_asserts", &pt->n_asserts);
  (void)find_json_u64(txt, "cert_steps", &pt->cert_steps);
  (void)find_json_str(txt, "telem_hash", pt->telem_hash, sizeof(pt->telem_hash));

  /* Key=value fallback (`check_rc=1 check_ms=0.123`, `rc=20 internal_ms=1.234`) */
  const char *p = NULL;
  if (!pt->has_check_rc && (p = strstr(txt, "check_rc=")) != NULL) {
    pt->has_check_rc = 1;
    pt->check_rc = atoi(p + 9);
  }
  if (!pt->has_check_ms && (p = strstr(txt, "check_ms=")) != NULL) {
    pt->has_check_ms = 1;
    pt->check_ms = strtod(p + 9, NULL);
  }
  if (!pt->has_rc && (p = strstr(txt, "rc=")) != NULL) {
    pt->has_rc = 1;
    pt->rc = (uint64_t)strtoull(p + 3, NULL, 10);
  }
  if (!pt->has_internal_ms && (p = strstr(txt, "internal_ms=")) != NULL) {
    pt->has_internal_ms = 1;
    pt->internal_ms = strtod(p + 12, NULL);
  }
}

static void parse_external_verdict(const char *txt, char *verdict_out, size_t cap) {
  snprintf(verdict_out, cap, "%s", "unknown");
  const char *p = txt;
  while (*p) {
    while (*p == ' ' || *p == '\t' || *p == '\r' || *p == '\n') p++;
    if (!*p) break;
    const char *eol = strchr(p, '\n');
    size_t len = eol ? (size_t)(eol - p) : strlen(p);
    while (len > 0 && (p[len - 1] == '\r' || p[len - 1] == ' ' || p[len - 1] == '\t')) len--;
    if (len == 5 && strncmp(p, "unsat", 5) == 0) {
      snprintf(verdict_out, cap, "%s", "unsat");
      return;
    }
    if (len == 3 && strncmp(p, "sat", 3) == 0) {
      snprintf(verdict_out, cap, "%s", "sat");
      return;
    }
    if (len == 7 && strncmp(p, "unknown", 7) == 0) {
      snprintf(verdict_out, cap, "%s", "unknown");
      return;
    }
    if (!eol) break;
    p = eol + 1;
  }
}

static void execute_bench_task(
    const BenchInstance *inst, int inst_idx, const BenchLane *lane, int lane_idx,
    int rep, int cpu, uint64_t seq_id, const char *bundle_dir, const char *tmp_dir,
    double timeout_s, uint64_t mem_mb, uint64_t work_mb, int check_cert, int dual_check,
    BenchRow *row) {
  memset(row, 0, sizeof(*row));
  row->inst_idx = inst_idx;
  row->lane_idx = lane_idx;
  row->rep = rep;
  row->cpu = cpu;
  snprintf(row->verdict, sizeof(row->verdict), "%s", "unknown");
  snprintf(row->proof_mode, sizeof(row->proof_mode), "%s", "none");
  snprintf(row->telem_hash, sizeof(row->telem_hash), "0x0000000000000000");

  char solver_path[1024], checker_path[1024], alt_chk_path[1024], in_path[1024], cert_in_path[1024];
  resolve_rel(bundle_dir, lane->solver_bin, solver_path, sizeof(solver_path));
  resolve_rel(bundle_dir, lane->checker_bin, checker_path, sizeof(checker_path));
  resolve_rel(bundle_dir, lane->alt_checker_bin, alt_chk_path, sizeof(alt_chk_path));
  resolve_rel(bundle_dir, inst->rel_path, in_path, sizeof(in_path));
  resolve_rel(bundle_dir, inst->cert_rel, cert_in_path, sizeof(cert_in_path));

  char work_mb_str[32];
  snprintf(work_mb_str, sizeof(work_mb_str), "%" PRIu64, work_mb);

  /* Case 1: Standalone checker lane (`sun_chk_qbe`, `sun_chk_c0`) on `.prob` + `.cert`. */
  if (strcmp(lane->kind, "checker_only") == 0) {
    snprintf(row->proof_mode, sizeof(row->proof_mode), "%s", "standalone_check");
    if (strcmp(inst->kind, "cpc1_chk") != 0 || !cert_in_path[0]) {
      snprintf(row->verdict, sizeof(row->verdict), "%s", "unknown");
      snprintf(row->error_tag, sizeof(row->error_tag), "%s", "missing_cpc1_pair");
      row->exit_code = 2;
      return;
    }
    row->prob_bytes = file_size_u64(in_path);
    row->cert_bytes = file_size_u64(cert_in_path);
    CertSummary cs;
    inspect_cpcp_file(cert_in_path, &cs);
    row->cert_steps = cs.cert_steps;
    row->n_subcerts = cs.n_kinds;
    for (int i = 0; i < cs.n_kinds; i++) {
      snprintf(row->subcerts[i], sizeof(row->subcerts[i]), "%s", cs.kinds[i]);
    }

    char *argv[12];
    int ac = 0;
    argv[ac++] = solver_path;
    argv[ac++] = "--work-mb";
    argv[ac++] = work_mb_str;
    argv[ac++] = "--json";
    argv[ac++] = "--exit-zero";
    argv[ac++] = in_path;
    argv[ac++] = cert_in_path;
    argv[ac] = NULL;

    ProcResult pr;
    run_bounded_proc(argv, cpu, timeout_s, mem_mb, &pr);
    row->peak_rss_kb = pr.peak_rss_kb;
    row->exit_code = pr.exit_code;
    if (pr.timed_out) {
      snprintf(row->verdict, sizeof(row->verdict), "%s", "timeout");
      row->check_ms = pr.wall_ms;
      row->total_certified_ms = pr.wall_ms;
      snprintf(row->error_tag, sizeof(row->error_tag), "%s", "timeout");
      return;
    }
    if (pr.oom_killed) {
      snprintf(row->verdict, sizeof(row->verdict), "%s", "oom");
      row->check_ms = pr.wall_ms;
      row->total_certified_ms = pr.wall_ms;
      snprintf(row->error_tag, sizeof(row->error_tag), "%s", "oom");
      return;
    }
    ParsedTelem pt;
    parse_telem_output(pr.stdout_buf, &pt);
    double cms = pt.has_check_ms ? pt.check_ms : (pt.has_internal_ms ? pt.internal_ms : pr.wall_ms);
    int crc = pt.has_check_rc ? pt.check_rc : (pr.exit_code == 0 ? 1 : 0);
    row->check_ms = cms;
    row->total_certified_ms = cms;
    row->has_check_rc = 1;
    row->check_rc = crc;
    if (pr.exit_code != 0 && !pt.has_check_rc) {
      snprintf(row->verdict, sizeof(row->verdict), "%s", "err");
      snprintf(row->error_tag, sizeof(row->error_tag), "%s", "checker_exec_err");
    } else if (crc == 1) {
      snprintf(row->verdict, sizeof(row->verdict), "%s", "unsat");
      row->exit_code = 20;
    } else {
      snprintf(row->verdict, sizeof(row->verdict), "%s", "unknown");
      if (!cs.has_subart && strcmp(inst->expected, "unsat") == 0) {
        snprintf(row->error_tag, sizeof(row->error_tag), "%s", "cert_check_failed");
      }
    }
    return;
  }

  /* Case 2: External SMT-LIB2 solver baseline (`z3`, `cvc5`, `bitwuzla`). */
  if (strcmp(lane->kind, "external_smt2") == 0) {
    char *argv[4] = {solver_path, in_path, NULL, NULL};
    ProcResult pr;
    run_bounded_proc(argv, cpu, timeout_s, mem_mb, &pr);
    row->peak_rss_kb = pr.peak_rss_kb;
    row->exit_code = pr.exit_code;
    row->solve_only_ms = pr.wall_ms;
    row->solve_emit_ms = pr.wall_ms;
    row->check_ms = 0.0;
    row->total_certified_ms = pr.wall_ms;
    if (pr.timed_out) {
      snprintf(row->verdict, sizeof(row->verdict), "%s", "timeout");
      snprintf(row->error_tag, sizeof(row->error_tag), "%s", "timeout");
    } else if (pr.oom_killed) {
      snprintf(row->verdict, sizeof(row->verdict), "%s", "oom");
      snprintf(row->error_tag, sizeof(row->error_tag), "%s", "oom");
    } else {
      parse_external_verdict(pr.stdout_buf, row->verdict, sizeof(row->verdict));
    }
    return;
  }

  /* Case 3: Full 4-Stage Sundance Pipeline (`solve_only` -> `solve_emit` -> `check` -> `total`). */
  /* Stage 1: `solve-only` (proof logging disabled) */
  {
    char *argv1[10];
    int ac = 0;
    argv1[ac++] = solver_path;
    argv1[ac++] = "--mode";
    argv1[ac++] = "solve-only";
    argv1[ac++] = "--work-mb";
    argv1[ac++] = work_mb_str;
    argv1[ac++] = "--json-telem";
    argv1[ac++] = in_path;
    argv1[ac] = NULL;

    ProcResult pr1;
    run_bounded_proc(argv1, cpu, timeout_s, mem_mb, &pr1);
    if (pr1.peak_rss_kb > row->peak_rss_kb) row->peak_rss_kb = pr1.peak_rss_kb;
    if (pr1.timed_out) {
      snprintf(row->verdict, sizeof(row->verdict), "%s", "timeout");
      row->solve_only_ms = pr1.wall_ms;
      row->total_certified_ms = pr1.wall_ms;
      row->exit_code = pr1.exit_code;
      snprintf(row->error_tag, sizeof(row->error_tag), "%s", "timeout");
      return;
    }
    if (pr1.oom_killed) {
      snprintf(row->verdict, sizeof(row->verdict), "%s", "oom");
      row->solve_only_ms = pr1.wall_ms;
      row->total_certified_ms = pr1.wall_ms;
      row->exit_code = pr1.exit_code;
      snprintf(row->error_tag, sizeof(row->error_tag), "%s", "oom");
      return;
    }
    if (pr1.exit_code != 0 && pr1.exit_code != 10 && pr1.exit_code != 20) {
      snprintf(row->verdict, sizeof(row->verdict), "%s", "err");
      row->solve_only_ms = pr1.wall_ms;
      row->total_certified_ms = pr1.wall_ms;
      row->exit_code = pr1.exit_code;
      snprintf(row->error_tag, sizeof(row->error_tag), "%s", "solve_only_err");
      return;
    }
    ParsedTelem pt1;
    parse_telem_output(pr1.stdout_buf, &pt1);
    row->solve_only_ms = pt1.has_internal_ms ? pt1.internal_ms : pr1.wall_ms;
  }

  /* Stage 2: `solve-emit` (solve + PROB & CPCP/model emission into tmpfs) */
  char tmp_prob[1024], tmp_cert[1024], tmp_mdl[1024];
  pid_t self_pid = getpid();
  snprintf(tmp_prob, sizeof(tmp_prob), "%s/sun_%d_%" PRIu64 ".prob", tmp_dir, (int)self_pid, seq_id);
  snprintf(tmp_cert, sizeof(tmp_cert), "%s/sun_%d_%" PRIu64 ".cert", tmp_dir, (int)self_pid, seq_id);
  snprintf(tmp_mdl, sizeof(tmp_mdl), "%s/sun_%d_%" PRIu64 ".mdl", tmp_dir, (int)self_pid, seq_id);
  (void)unlink(tmp_prob);
  (void)unlink(tmp_cert);
  (void)unlink(tmp_mdl);

  uint64_t stage2_rc = 0ULL;
  {
    char *argv2[18];
    int ac = 0;
    argv2[ac++] = solver_path;
    argv2[ac++] = "--mode";
    argv2[ac++] = "solve-emit";
    argv2[ac++] = "--work-mb";
    argv2[ac++] = work_mb_str;
    argv2[ac++] = "--emit-prob";
    argv2[ac++] = tmp_prob;
    argv2[ac++] = "--emit-cert";
    argv2[ac++] = tmp_cert;
    argv2[ac++] = "--emit-model";
    argv2[ac++] = tmp_mdl;
    argv2[ac++] = "--json-telem";
    argv2[ac++] = in_path;
    argv2[ac] = NULL;

    ProcResult pr2;
    run_bounded_proc(argv2, cpu, timeout_s, mem_mb, &pr2);
    if (pr2.peak_rss_kb > row->peak_rss_kb) row->peak_rss_kb = pr2.peak_rss_kb;
    row->exit_code = pr2.exit_code;
    if (pr2.timed_out) {
      snprintf(row->verdict, sizeof(row->verdict), "%s", "timeout");
      row->solve_emit_ms = pr2.wall_ms;
      row->total_certified_ms = pr2.wall_ms;
      snprintf(row->error_tag, sizeof(row->error_tag), "%s", "timeout_emit");
      goto cleanup_tmp;
    }
    if (pr2.oom_killed) {
      snprintf(row->verdict, sizeof(row->verdict), "%s", "oom");
      row->solve_emit_ms = pr2.wall_ms;
      row->total_certified_ms = pr2.wall_ms;
      snprintf(row->error_tag, sizeof(row->error_tag), "%s", "oom_emit");
      goto cleanup_tmp;
    }
    if (pr2.exit_code != 0 && pr2.exit_code != 10 && pr2.exit_code != 20) {
      snprintf(row->verdict, sizeof(row->verdict), "%s", "err");
      row->solve_emit_ms = pr2.wall_ms;
      row->total_certified_ms = pr2.wall_ms;
      snprintf(row->error_tag, sizeof(row->error_tag), "%s", "solve_emit_err");
      goto cleanup_tmp;
    }
    ParsedTelem pt2;
    parse_telem_output(pr2.stdout_buf, &pt2);
    row->solve_emit_ms = pt2.has_internal_ms ? pt2.internal_ms : pr2.wall_ms;
    stage2_rc = pt2.has_rc ? pt2.rc : (uint64_t)pr2.exit_code;
    row->engine_id = pt2.engine_id;
    row->n_nodes = pt2.n_nodes;
    row->n_asserts = pt2.n_asserts;
    row->cert_steps = (uint32_t)pt2.cert_steps;
    snprintf(row->telem_hash, sizeof(row->telem_hash), "%s", pt2.telem_hash);
  }

  row->prob_bytes = file_size_u64(tmp_prob);

  /* Stage 3 & 4: Certificate checking (`sundance_chk_qbe`) or model validation + `total_certified_ms`. */
  if (stage2_rc == 20ULL) {
    row->cert_bytes = file_size_u64(tmp_cert);
    CertSummary cs;
    inspect_cpcp_file(tmp_cert, &cs);
    if (cs.cert_steps > 0) row->cert_steps = cs.cert_steps;
    row->n_subcerts = cs.n_kinds;
    for (int i = 0; i < cs.n_kinds; i++) {
      snprintf(row->subcerts[i], sizeof(row->subcerts[i]), "%s", cs.kinds[i]);
    }

    if (!check_cert || !checker_path[0]) {
      snprintf(row->verdict, sizeof(row->verdict), "%s", "unsat");
      snprintf(row->proof_mode, sizeof(row->proof_mode), "%s", "cpcp_unchecked");
      row->check_ms = 0.0;
      row->total_certified_ms = row->solve_emit_ms;
      row->exit_code = 20;
    } else if (row->prob_bytes == 0ULL || row->cert_bytes == 0ULL) {
      snprintf(row->verdict, sizeof(row->verdict), "%s", "err");
      snprintf(row->proof_mode, sizeof(row->proof_mode), "%s", "cpcp_checked");
      snprintf(row->error_tag, sizeof(row->error_tag), "%s", "missing_emitted_cert");
      row->has_check_rc = 1;
      row->check_rc = 0;
      row->total_certified_ms = row->solve_emit_ms;
    } else {
      char *argv3[12];
      int ac = 0;
      argv3[ac++] = checker_path;
      argv3[ac++] = "--work-mb";
      argv3[ac++] = work_mb_str;
      argv3[ac++] = "--json";
      argv3[ac++] = "--exit-zero";
      argv3[ac++] = tmp_prob;
      argv3[ac++] = tmp_cert;
      argv3[ac] = NULL;

      ProcResult pr3;
      run_bounded_proc(argv3, cpu, timeout_s, mem_mb, &pr3);
      if (pr3.peak_rss_kb > row->peak_rss_kb) row->peak_rss_kb = pr3.peak_rss_kb;
      ParsedTelem pt3;
      parse_telem_output(pr3.stdout_buf, &pt3);
      row->check_ms = pt3.has_check_ms ? pt3.check_ms
                                       : (pt3.has_internal_ms ? pt3.internal_ms : pr3.wall_ms);
      row->total_certified_ms = row->solve_emit_ms + row->check_ms;
      int crc = (!pr3.timed_out && !pr3.oom_killed && pt3.has_check_rc)
                    ? pt3.check_rc
                    : (!pr3.timed_out && !pr3.oom_killed && pr3.exit_code == 0 ? 1 : 0);
      row->has_check_rc = 1;
      row->check_rc = crc;

      if (pr3.timed_out || pr3.oom_killed) {
        snprintf(row->verdict, sizeof(row->verdict), "%s", pr3.timed_out ? "timeout" : "oom");
        snprintf(row->proof_mode, sizeof(row->proof_mode), "%s", "cpcp_checked");
        snprintf(row->error_tag, sizeof(row->error_tag), "%s",
                 pr3.timed_out ? "timeout_check" : "oom_check");
      } else if (crc == 1) {
        snprintf(row->verdict, sizeof(row->verdict), "%s", "unsat");
        snprintf(row->proof_mode, sizeof(row->proof_mode), "%s", "cpcp_checked");
        row->exit_code = 20;

        if (dual_check && alt_chk_path[0]) {
          char *argv_alt[12] = {
              alt_chk_path, "--work-mb", work_mb_str, "--json", "--exit-zero",
              tmp_prob, tmp_cert, NULL};
          ProcResult pr_alt;
          run_bounded_proc(argv_alt, cpu, timeout_s, mem_mb, &pr_alt);
          if (!pr_alt.timed_out && !pr_alt.oom_killed) {
            ParsedTelem pt_alt;
            parse_telem_output(pr_alt.stdout_buf, &pt_alt);
            row->has_check_c0_ms = 1;
            row->check_c0_ms = pt_alt.has_check_ms ? pt_alt.check_ms : pr_alt.wall_ms;
          }
        }
      } else if (cs.has_subart) {
        /* Phase-1 `StepOp.subArt` (`0x0088`) fails closed cleanly to `unknown` (matching Driver.lean). */
        snprintf(row->verdict, sizeof(row->verdict), "%s", "unknown");
        snprintf(row->proof_mode, sizeof(row->proof_mode), "%s", "subart_failclosed");
        row->exit_code = 0;
      } else {
        snprintf(row->verdict, sizeof(row->verdict), "%s", "err");
        snprintf(row->proof_mode, sizeof(row->proof_mode), "%s", "cpcp_checked");
        snprintf(row->error_tag, sizeof(row->error_tag), "%s", "cert_check_failed");
        row->exit_code = 1;
      }
    }
  } else if (stage2_rc == 10ULL) {
    row->cert_bytes = 0ULL;
    row->cert_steps = 0u;
    row->check_ms = 0.0;
    row->total_certified_ms = row->solve_emit_ms;
    if (row->prob_bytes > 0ULL && file_size_u64(tmp_mdl) > 0ULL) {
      char *argv_m[12];
      int ac = 0;
      argv_m[ac++] = solver_path;
      argv_m[ac++] = "--mode";
      argv_m[ac++] = "check-model";
      argv_m[ac++] = "--work-mb";
      argv_m[ac++] = work_mb_str;
      argv_m[ac++] = "--json-telem";
      argv_m[ac++] = tmp_prob;
      argv_m[ac++] = tmp_mdl;
      argv_m[ac] = NULL;

      ProcResult pr_m;
      run_bounded_proc(argv_m, cpu, timeout_s, mem_mb, &pr_m);
      if (pr_m.peak_rss_kb > row->peak_rss_kb) row->peak_rss_kb = pr_m.peak_rss_kb;
      ParsedTelem pt_m;
      parse_telem_output(pr_m.stdout_buf, &pt_m);
      int mok = (!pr_m.timed_out && !pr_m.oom_killed && pt_m.has_model_ok)
                    ? pt_m.model_ok
                    : (!pr_m.timed_out && !pr_m.oom_killed && pr_m.exit_code == 0 ? 1 : 0);
      row->has_model_ok = 1;
      row->model_ok = mok;
      if (mok == 1) {
        snprintf(row->verdict, sizeof(row->verdict), "%s", "sat");
        snprintf(row->proof_mode, sizeof(row->proof_mode), "%s", "model_checked");
        row->exit_code = 10;
      } else {
        snprintf(row->verdict, sizeof(row->verdict), "%s", "unknown");
        snprintf(row->proof_mode, sizeof(row->proof_mode), "%s", "model_failclosed");
        row->exit_code = 0;
      }
    } else {
      snprintf(row->verdict, sizeof(row->verdict), "%s", "sat");
      snprintf(row->proof_mode, sizeof(row->proof_mode), "%s", "sat_unchecked");
      row->exit_code = 10;
    }
  } else {
    snprintf(row->verdict, sizeof(row->verdict), "%s", "unknown");
    snprintf(row->proof_mode, sizeof(row->proof_mode), "%s", "failclosed");
    row->cert_bytes = 0ULL;
    row->check_ms = 0.0;
    row->total_certified_ms = row->solve_emit_ms;
    row->exit_code = 0;
  }

cleanup_tmp:
  (void)unlink(tmp_prob);
  (void)unlink(tmp_cert);
  (void)unlink(tmp_mdl);
}

static void write_jsonl_row(
    FILE *out, const BenchRow *r, const BenchInstance *inst, const BenchLane *lane,
    const char *run_id, const char *git_sha, const char *arch, const char *cpu_model,
    const char *suite_tier, double timeout_s, uint64_t mem_mb) {
  double proof_emit_ms =
      (r->solve_emit_ms > r->solve_only_ms) ? (r->solve_emit_ms - r->solve_only_ms) : 0.0;
  fputs("{\"schema\":\"sundance_bench_v1\",\"run_id\":", out);
  json_write_escaped(out, run_id);
  fputs(",\"git_sha\":", out);
  json_write_escaped(out, git_sha);
  fputs(",\"arch\":", out);
  json_write_escaped(out, arch);
  fputs(",\"cpu_model\":", out);
  json_write_escaped(out, cpu_model);
  fputs(",\"suite_tier\":", out);
  json_write_escaped(out, suite_tier);
  fputs(",\"theory\":", out);
  json_write_escaped(out, inst->theory);
  fputs(",\"instance\":", out);
  json_write_escaped(out, inst->rel_path);
  fputs(",\"instance_id\":", out);
  json_write_escaped(out, inst->id);
  fputs(",\"instance_sha256\":", out);
  json_write_escaped(out, inst->sha256);
  fputs(",\"lane\":", out);
  json_write_escaped(out, lane->lane_id);
  fputs(",\"proof_mode\":", out);
  json_write_escaped(out, r->proof_mode);
  fprintf(out,
          ",\"rep\":%d,\"cpu\":%d,\"timeout_s\":%.3f,\"mem_limit_mb\":%" PRIu64 ",\"verdict\":",
          r->rep, r->cpu, timeout_s, mem_mb);
  json_write_escaped(out, r->verdict);
  fprintf(out,
          ",\"solve_only_ms\":%.3f,\"solve_emit_ms\":%.3f,\"check_ms\":%.3f,"
          "\"total_certified_ms\":%.3f,\"solve_ms\":%.3f,\"proof_emit_ms\":%.3f,"
          "\"check_native_ms\":%.3f,",
          r->solve_only_ms, r->solve_emit_ms, r->check_ms,
          r->total_certified_ms, r->solve_only_ms, proof_emit_ms, r->check_ms);
  if (r->has_check_c0_ms) fprintf(out, "\"check_c0_ms\":%.3f,", r->check_c0_ms);
  else fputs("\"check_c0_ms\":null,", out);
  fputs("\"check_fi_ms\":null,", out);
  if (r->has_check_rc) fprintf(out, "\"check_rc\":%d,", r->check_rc);
  else fputs("\"check_rc\":null,", out);
  if (r->has_model_ok) fprintf(out, "\"model_ok\":%s,", r->model_ok ? "true" : "false");
  else fputs("\"model_ok\":null,", out);
  fprintf(out,
          "\"prob_bytes\":%" PRIu64 ",\"cert_bytes\":%" PRIu64 ",\"cert_steps\":%u,\"subcert_kinds\":[",
          r->prob_bytes, r->cert_bytes, r->cert_steps);
  for (int i = 0; i < r->n_subcerts; i++) {
    if (i > 0) fputc(',', out);
    json_write_escaped(out, r->subcerts[i]);
  }
  fprintf(out,
          "],\"peak_rss_kb\":%ld,\"exit_code\":%d,"
          "\"telem\":{\"engine_id\":%" PRIu64 ",\"n_nodes\":%" PRIu64
          ",\"n_asserts\":%" PRIu64 ",\"cert_steps\":%u},\"telem_hash\":",
          r->peak_rss_kb, r->exit_code, r->engine_id, r->n_nodes, r->n_asserts, r->cert_steps);
  json_write_escaped(out, r->telem_hash);
  fputs(",\"error_tag\":", out);
  if (r->error_tag[0]) json_write_escaped(out, r->error_tag);
  else fputs("null", out);
  fputs("}\n", out);
}

static int split_tsv(char *line, char **cols, int max_cols) {
  size_t len = strlen(line);
  while (len > 0 && (line[len - 1] == '\n' || line[len - 1] == '\r')) line[--len] = '\0';
  int n = 0;
  char *p = line;
  while (n < max_cols) {
    cols[n++] = p;
    char *tab = strchr(p, '\t');
    if (!tab) break;
    *tab = '\0';
    p = tab + 1;
  }
  return n;
}

static int load_instances_tsv(const char *path, BenchInstance *arr, int cap) {
  FILE *f = fopen(path, "r");
  if (!f) {
    fprintf(stderr, "ERROR: cannot open instances TSV '%s': %s\n", path, strerror(errno));
    return -1;
  }
  char line[2048];
  int cnt = 0;
  while (fgets(line, sizeof(line), f)) {
    if (line[0] == '#' || line[0] == '\n' || line[0] == '\r') continue;
    if (cnt >= cap) {
      fprintf(stderr, "ERROR: instances TSV exceeds MAX_INSTANCES (%d)\n", cap);
      fclose(f);
      return -1;
    }
    char *cols[8];
    int nc = split_tsv(line, cols, 8);
    if (nc < 6) {
      fprintf(stderr, "ERROR: malformed instances TSV row (expected >=6 cols)\n");
      fclose(f);
      return -1;
    }
    memset(&arr[cnt], 0, sizeof(arr[cnt]));
    snprintf(arr[cnt].id, sizeof(arr[cnt].id), "%s", cols[0]);
    snprintf(arr[cnt].theory, sizeof(arr[cnt].theory), "%s", cols[1]);
    snprintf(arr[cnt].kind, sizeof(arr[cnt].kind), "%s", cols[2]);
    snprintf(arr[cnt].rel_path, sizeof(arr[cnt].rel_path), "%s", cols[3]);
    snprintf(arr[cnt].sha256, sizeof(arr[cnt].sha256), "%s", cols[4]);
    snprintf(arr[cnt].expected, sizeof(arr[cnt].expected), "%s", cols[5]);
    if (nc >= 7 && strcmp(cols[6], "-") != 0) {
      snprintf(arr[cnt].cert_rel, sizeof(arr[cnt].cert_rel), "%s", cols[6]);
    }
    cnt++;
  }
  fclose(f);
  return cnt;
}

static int load_lanes_tsv(const char *path, BenchLane *arr, int cap) {
  FILE *f = fopen(path, "r");
  if (!f) {
    fprintf(stderr, "ERROR: cannot open lanes TSV '%s': %s\n", path, strerror(errno));
    return -1;
  }
  char line[2048];
  int cnt = 0;
  while (fgets(line, sizeof(line), f)) {
    if (line[0] == '#' || line[0] == '\n' || line[0] == '\r') continue;
    if (cnt >= cap) {
      fprintf(stderr, "ERROR: lanes TSV exceeds MAX_LANES (%d)\n", cap);
      fclose(f);
      return -1;
    }
    char *cols[6];
    int nc = split_tsv(line, cols, 6);
    if (nc < 4) {
      fprintf(stderr, "ERROR: malformed lanes TSV row (expected >=4 cols)\n");
      fclose(f);
      return -1;
    }
    memset(&arr[cnt], 0, sizeof(arr[cnt]));
    snprintf(arr[cnt].lane_id, sizeof(arr[cnt].lane_id), "%s", cols[0]);
    snprintf(arr[cnt].kind, sizeof(arr[cnt].kind), "%s", cols[1]);
    snprintf(arr[cnt].solver_bin, sizeof(arr[cnt].solver_bin), "%s", cols[2]);
    if (strcmp(cols[3], "-") != 0) {
      snprintf(arr[cnt].checker_bin, sizeof(arr[cnt].checker_bin), "%s", cols[3]);
    }
    if (nc >= 5 && strcmp(cols[4], "-") != 0) {
      snprintf(arr[cnt].alt_checker_bin, sizeof(arr[cnt].alt_checker_bin), "%s", cols[4]);
    }
    cnt++;
  }
  fclose(f);
  return cnt;
}

static void print_usage(const char *prog) {
  fprintf(stderr,
          "usage: %s --instances <instances.tsv> --lanes <lanes.tsv> --out <results.jsonl>\n"
          "          [--bundle-dir <dir>] [--tmp-dir <dir>] [--run-id <id>] [--git-sha <sha>]\n"
          "          [--arch <arch>] [--cpu-model <str>] [--suite-tier <dev|heldout|micro>]\n"
          "          [--timeout <sec>] [--mem-mb <MB>] [--work-mb <MB>] [--reps <R>]\n"
          "          [--jobs <J>] [--order <abba|seq>] [--cpu <auto|N>] [--no-pin]\n"
          "          [--check-cert|--no-check-cert] [--dual-check] [--limit <N>]\n"
          "          [--strict-expected] [--fail-on-integrity|--no-fail-on-integrity] [--list]\n",
          prog);
}

typedef struct {
  int inst_idx;
  int lane_idx;
  int rep;
} TaskSpec;

typedef struct {
  pid_t pid;
  int task_idx;
  int pipe_fd;
  int cpu;
} ActiveWorker;

int main(int argc, char **argv) {
  const char *instances_path = NULL;
  const char *lanes_path = NULL;
  const char *out_path = NULL;
  const char *bundle_dir = ".";
  const char *tmp_dir = NULL;
  const char *run_id = "local_run";
  const char *git_sha = "unknown";
  const char *arch = host_arch_str();
  const char *cpu_model_arg = NULL;
  const char *suite_tier = "dev";
  const char *cpu_spec = "auto";
  const char *order_mode = "abba";
  double timeout_s = 5.0;
  uint64_t mem_mb = 4096ULL;
  uint64_t work_mb = 64ULL;
  int reps = 1;
  int jobs = 1;
  int no_pin = 0;
  int check_cert = 1;
  int dual_check = 0;
  int strict_expected = 0;
  int fail_on_integrity = 1;
  int list_only = 0;
  int limit_inst = 0;

  for (int i = 1; i < argc; i++) {
    if (strcmp(argv[i], "--help") == 0 || strcmp(argv[i], "-h") == 0) {
      print_usage(argv[0]);
      return 0;
    } else if (strcmp(argv[i], "--instances") == 0 && i + 1 < argc) {
      instances_path = argv[++i];
    } else if (strcmp(argv[i], "--lanes") == 0 && i + 1 < argc) {
      lanes_path = argv[++i];
    } else if (strcmp(argv[i], "--out") == 0 && i + 1 < argc) {
      out_path = argv[++i];
    } else if (strcmp(argv[i], "--bundle-dir") == 0 && i + 1 < argc) {
      bundle_dir = argv[++i];
    } else if (strcmp(argv[i], "--tmp-dir") == 0 && i + 1 < argc) {
      tmp_dir = argv[++i];
    } else if (strcmp(argv[i], "--run-id") == 0 && i + 1 < argc) {
      run_id = argv[++i];
    } else if (strcmp(argv[i], "--git-sha") == 0 && i + 1 < argc) {
      git_sha = argv[++i];
    } else if (strcmp(argv[i], "--arch") == 0 && i + 1 < argc) {
      arch = argv[++i];
    } else if (strcmp(argv[i], "--cpu-model") == 0 && i + 1 < argc) {
      cpu_model_arg = argv[++i];
    } else if (strcmp(argv[i], "--suite-tier") == 0 && i + 1 < argc) {
      suite_tier = argv[++i];
    } else if (strcmp(argv[i], "--cpu") == 0 && i + 1 < argc) {
      cpu_spec = argv[++i];
    } else if (strcmp(argv[i], "--order") == 0 && i + 1 < argc) {
      order_mode = argv[++i];
    } else if (strcmp(argv[i], "--timeout") == 0 && i + 1 < argc) {
      timeout_s = strtod(argv[++i], NULL);
    } else if (strcmp(argv[i], "--mem-mb") == 0 && i + 1 < argc) {
      mem_mb = (uint64_t)strtoull(argv[++i], NULL, 10);
    } else if (strcmp(argv[i], "--work-mb") == 0 && i + 1 < argc) {
      work_mb = (uint64_t)strtoull(argv[++i], NULL, 10);
    } else if (strcmp(argv[i], "--reps") == 0 && i + 1 < argc) {
      reps = atoi(argv[++i]);
    } else if (strcmp(argv[i], "--jobs") == 0 && i + 1 < argc) {
      jobs = atoi(argv[++i]);
    } else if (strcmp(argv[i], "--limit") == 0 && i + 1 < argc) {
      limit_inst = atoi(argv[++i]);
    } else if (strcmp(argv[i], "--no-pin") == 0) {
      no_pin = 1;
    } else if (strcmp(argv[i], "--check-cert") == 0) {
      check_cert = 1;
    } else if (strcmp(argv[i], "--no-check-cert") == 0) {
      check_cert = 0;
    } else if (strcmp(argv[i], "--dual-check") == 0) {
      dual_check = 1;
    } else if (strcmp(argv[i], "--strict-expected") == 0) {
      strict_expected = 1;
    } else if (strcmp(argv[i], "--fail-on-integrity") == 0) {
      fail_on_integrity = 1;
    } else if (strcmp(argv[i], "--no-fail-on-integrity") == 0) {
      fail_on_integrity = 0;
    } else if (strcmp(argv[i], "--list") == 0) {
      list_only = 1;
    } else {
      fprintf(stderr, "ERROR: unknown argument '%s'\n", argv[i]);
      print_usage(argv[0]);
      return 2;
    }
  }

  if (!instances_path || !lanes_path || (!list_only && !out_path)) {
    fprintf(stderr, "ERROR: --instances, --lanes, and --out are required\n");
    print_usage(argv[0]);
    return 2;
  }
  if (reps < 1) reps = 1;
  if (jobs < 1) jobs = 1;
  if (jobs > MAX_WORKERS) jobs = MAX_WORKERS;
  if (strcmp(order_mode, "abba") != 0 && strcmp(order_mode, "seq") != 0) {
    fprintf(stderr, "ERROR: --order must be 'abba' or 'seq'\n");
    return 2;
  }

  static BenchInstance instances[MAX_INSTANCES];
  static BenchLane lanes[MAX_LANES];
  int n_inst = load_instances_tsv(instances_path, instances, MAX_INSTANCES);
  int n_lanes = load_lanes_tsv(lanes_path, lanes, MAX_LANES);
  if (n_inst < 0 || n_lanes < 0) return 2;
  if (n_inst == 0 || n_lanes == 0) {
    fprintf(stderr, "ERROR: empty instances (%d) or lanes (%d)\n", n_inst, n_lanes);
    return 2;
  }
  if (limit_inst > 0 && limit_inst < n_inst) n_inst = limit_inst;

  if (list_only) {
    for (int i = 0; i < n_inst; i++) {
      printf("%s\t%s\t%s\t%s\t%s\n",
             instances[i].id, instances[i].theory, instances[i].kind,
             instances[i].rel_path, instances[i].expected);
    }
    return 0;
  }

  if (!tmp_dir) {
    tmp_dir = (access("/dev/shm", W_OK | X_OK) == 0) ? "/dev/shm" : "/tmp";
  }

  char cpu_model[256];
  if (cpu_model_arg) snprintf(cpu_model, sizeof(cpu_model), "%s", cpu_model_arg);
  else detect_cpu_model(cpu_model, sizeof(cpu_model));

  int core_cpus[MAX_WORKERS];
  int n_cores = discover_physical_cores(cpu_spec, no_pin, core_cpus, jobs);
  if (n_cores < 0) return 2;

  /* Build deterministic task schedule matching `kind` compatibility (smt2 vs cpc1_chk). */
  size_t max_tasks = (size_t)n_inst * (size_t)n_lanes * (size_t)reps;
  TaskSpec *tasks = (TaskSpec *)calloc(max_tasks ? max_tasks : 1u, sizeof(TaskSpec));
  BenchRow *rows = (BenchRow *)calloc(max_tasks ? max_tasks : 1u, sizeof(BenchRow));
  if (!tasks || !rows) {
    fprintf(stderr, "ERROR: out of memory allocating schedule\n");
    free(tasks); free(rows);
    return 2;
  }

  size_t n_tasks = 0;
  for (int ii = 0; ii < n_inst; ii++) {
    int compat[MAX_LANES];
    int n_compat = 0;
    for (int li = 0; li < n_lanes; li++) {
      int lane_is_chk = (strcmp(lanes[li].kind, "checker_only") == 0);
      int inst_is_chk = (strcmp(instances[ii].kind, "cpc1_chk") == 0);
      if (lane_is_chk == inst_is_chk) compat[n_compat++] = li;
    }
    if (n_compat == 0) continue;

    if (strcmp(order_mode, "abba") == 0 && n_compat >= 2) {
      int r = 1;
      while (r <= reps) {
        for (int ci = 0; ci < n_compat; ci++) {
          tasks[n_tasks].inst_idx = ii;
          tasks[n_tasks].lane_idx = compat[ci];
          tasks[n_tasks].rep = r;
          n_tasks++;
        }
        r++;
        if (r <= reps) {
          for (int ci = n_compat - 1; ci >= 0; ci--) {
            tasks[n_tasks].inst_idx = ii;
            tasks[n_tasks].lane_idx = compat[ci];
            tasks[n_tasks].rep = r;
            n_tasks++;
          }
          r++;
        }
      }
    } else {
      for (int r = 1; r <= reps; r++) {
        for (int ci = 0; ci < n_compat; ci++) {
          tasks[n_tasks].inst_idx = ii;
          tasks[n_tasks].lane_idx = compat[ci];
          tasks[n_tasks].rep = r;
          n_tasks++;
        }
      }
    }
  }

  if (jobs == 1) {
    int pin_cpu = (n_cores > 0) ? core_cpus[0] : -1;
    for (size_t ti = 0; ti < n_tasks; ti++) {
      execute_bench_task(
          &instances[tasks[ti].inst_idx], tasks[ti].inst_idx,
          &lanes[tasks[ti].lane_idx], tasks[ti].lane_idx,
          tasks[ti].rep, pin_cpu, (uint64_t)ti, bundle_dir, tmp_dir,
          timeout_s, mem_mb, work_mb, check_cert, dual_check, &rows[ti]);
    }
  } else {
    ActiveWorker active[MAX_WORKERS];
    memset(active, 0, sizeof(active));
    int n_active = 0;
    size_t next_task = 0;

    while (next_task < n_tasks || n_active > 0) {
      while (next_task < n_tasks && n_active < jobs) {
        int slot = -1;
        for (int s = 0; s < jobs; s++) {
          if (active[s].pid == 0) { slot = s; break; }
        }
        if (slot < 0) break;
        int pfd[2];
        if (pipe(pfd) != 0) {
          fprintf(stderr, "ERROR: worker pipe failed\n");
          free(tasks); free(rows);
          return 2;
        }
        int w_cpu = (n_cores > 0) ? core_cpus[slot % n_cores] : -1;
        size_t ti = next_task++;
        pid_t wp = fork();
        if (wp < 0) {
          close(pfd[0]); close(pfd[1]);
          fprintf(stderr, "ERROR: worker fork failed\n");
          free(tasks); free(rows);
          return 2;
        }
        if (wp == 0) {
          close(pfd[0]);
          BenchRow wrow;
          execute_bench_task(
              &instances[tasks[ti].inst_idx], tasks[ti].inst_idx,
              &lanes[tasks[ti].lane_idx], tasks[ti].lane_idx,
              tasks[ti].rep, w_cpu, (uint64_t)ti, bundle_dir, tmp_dir,
              timeout_s, mem_mb, work_mb, check_cert, dual_check, &wrow);
          size_t wr = 0;
          const uint8_t *bp = (const uint8_t *)&wrow;
          while (wr < sizeof(wrow)) {
            ssize_t n = write(pfd[1], bp + wr, sizeof(wrow) - wr);
            if (n > 0) wr += (size_t)n;
            else if (n < 0 && errno == EINTR) continue;
            else break;
          }
          close(pfd[1]);
          _exit(0);
        }
        close(pfd[1]);
        active[slot].pid = wp;
        active[slot].task_idx = (int)ti;
        active[slot].pipe_fd = pfd[0];
        active[slot].cpu = w_cpu;
        n_active++;
      }

      int st = 0;
      pid_t done = waitpid(-1, &st, 0);
      if (done < 0) {
        if (errno == EINTR) continue;
        break;
      }
      for (int s = 0; s < jobs; s++) {
        if (active[s].pid == done) {
          BenchRow wrow;
          memset(&wrow, 0, sizeof(wrow));
          size_t rd = 0;
          uint8_t *bp = (uint8_t *)&wrow;
          while (rd < sizeof(wrow)) {
            ssize_t n = read(active[s].pipe_fd, bp + rd, sizeof(wrow) - rd);
            if (n > 0) rd += (size_t)n;
            else if (n < 0 && errno == EINTR) continue;
            else break;
          }
          close(active[s].pipe_fd);
          rows[active[s].task_idx] = wrow;
          active[s].pid = 0;
          n_active--;
          break;
        }
      }
    }
  }

  /* Cross-lane (and optional --strict-expected) soundness audit (`0` SAT vs UNSAT contradictions!). */
  int integrity_failures = 0;
  for (int ii = 0; ii < n_inst; ii++) {
    int saw_sat = 0, saw_unsat = 0;
    if (strict_expected) {
      if (strcmp(instances[ii].expected, "sat") == 0) saw_sat = 1;
      else if (strcmp(instances[ii].expected, "unsat") == 0) saw_unsat = 1;
    }

    for (size_t ti = 0; ti < n_tasks; ti++) {
      if (rows[ti].inst_idx != ii) continue;
      if (strcmp(rows[ti].verdict, "sat") == 0) saw_sat = 1;
      else if (strcmp(rows[ti].verdict, "unsat") == 0) saw_unsat = 1;
    }
    if (saw_sat && saw_unsat) {
      for (size_t ti = 0; ti < n_tasks; ti++) {
        if (rows[ti].inst_idx != ii) continue;
        if ((strcmp(rows[ti].verdict, "sat") == 0 || strcmp(rows[ti].verdict, "unsat") == 0) &&
            !rows[ti].error_tag[0]) {
          snprintf(rows[ti].error_tag, sizeof(rows[ti].error_tag), "%s", "verdict_contradiction");
        }
      }
    }
  }

  for (size_t ti = 0; ti < n_tasks; ti++) {
    if (strcmp(rows[ti].error_tag, "cert_check_failed") == 0 ||
        strcmp(rows[ti].error_tag, "missing_emitted_cert") == 0 ||
        strcmp(rows[ti].error_tag, "verdict_contradiction") == 0) {
      integrity_failures++;
    }
  }

  FILE *out_f = fopen(out_path, "w");
  if (!out_f) {
    fprintf(stderr, "ERROR: cannot open output JSONL '%s': %s\n", out_path, strerror(errno));
    free(tasks); free(rows);
    return 2;
  }
  size_t cnt_sat = 0, cnt_unsat = 0, cnt_unk = 0, cnt_to = 0, cnt_err = 0;
  for (size_t ti = 0; ti < n_tasks; ti++) {
    write_jsonl_row(
        out_f, &rows[ti], &instances[rows[ti].inst_idx], &lanes[rows[ti].lane_idx],
        run_id, git_sha, arch, cpu_model, suite_tier, timeout_s, mem_mb);
    if (strcmp(rows[ti].verdict, "sat") == 0) cnt_sat++;
    else if (strcmp(rows[ti].verdict, "unsat") == 0) cnt_unsat++;
    else if (strcmp(rows[ti].verdict, "unknown") == 0) cnt_unk++;
    else if (strcmp(rows[ti].verdict, "timeout") == 0) cnt_to++;
    else cnt_err++;
  }
  fclose(out_f);

  fprintf(stderr,
          "SUNDANCE_RUNNER_SUMMARY: arch=%s tier=%s tasks=%zu sat=%zu unsat=%zu "
          "unknown=%zu timeout=%zu err=%zu integrity_failures=%d\n",
          arch, suite_tier, n_tasks, cnt_sat, cnt_unsat, cnt_unk, cnt_to, cnt_err,
          integrity_failures);

  free(tasks);
  free(rows);
  if (fail_on_integrity && integrity_failures > 0) return 1;
  return 0;
}
