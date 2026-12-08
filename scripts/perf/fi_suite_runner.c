/*
 * Zero-dependency static C99 3-lane benchmark runner for the 8-suite FastInterp kit
 * (`clang -O3` vs `LeanQbe` native vs `FastInterp Pack64VM` pure bytecode).
 *
 * Compiles cleanly with `gcc/clang -std=c99 -O2 -static` (x86_64) and
 * `aarch64-clang -std=c99 -O2 -static` (aarch64) for bare-metal execution on
 * Zen 5 and Neoverse-V2 DevRez hosts with zero Python/Lean dependencies.
 *
 * Reads a 7-column `workloads.tsv` manifest:
 *   suite <TAB> workload <TAB> kind <TAB> clang_bin <TAB> leanqbe_bin <TAB> fastinterp_bin <TAB> args
 * (Also accepts 6-column `c0_suite_runner` manifests when `--lanes clang,leanqbe`.)
 *
 * Pins worker processes to a single Socket-0 physical core (`sched_setaffinity`),
 * runs multi-round symmetric palindrome trials (`ABCCBA`: C, Q, F, F, Q, C),
 * verifies 100% 3-way exit-code + `bench_rc` + `verdict` + 64-bit `checksum` parity,
 * emits JSONL rows (`wall_ms`, `internal_ms`, `init_ms`), and prints an 8-suite
 * geometric-mean summary to stderr.
 */
#define _GNU_SOURCE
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
#include <sys/stat.h>
#include <sys/types.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

#define MAX_WORKLOADS 512
#define MAX_EXEC_ARGS 128
#define MAX_CPUS 1024
#define CAPTURE_CAP 65536
#define NUM_LANES 3

enum {
  LANE_CLANG = 0,
  LANE_LEANQBE = 1,
  LANE_FASTINTERP = 2
};

static const char *const LANE_NAMES[NUM_LANES] = {
  "clang",
  "leanqbe",
  "fastinterp"
};

typedef struct {
  char suite[64];
  char workload[128];
  char kind[32]; /* driver | kissat | raw */
  char bins[NUM_LANES][512];
  int has_fi_col;
  char args[2048];
} WorkloadItem;

typedef struct {
  int exit_code;
  int timed_out;
  int has_bench_rc;
  uint64_t bench_rc;
  int has_internal_ms;
  double internal_ms;
  int has_init_ms;
  double init_ms;
  double wall_ms;
  char verdict[32];
  char checksum[128];
  char stderr_tail[256];
} RunSample;

typedef struct {
  int cpu;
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

/* Self-contained IEEE-754 natural log & exp so static builds need no -lm. */
static double fast_ln(double x) {
  if (x <= 0.0) return -1e300;
  uint64_t bits = 0;
  memcpy(&bits, &x, sizeof(bits));
  int e = (int)((bits >> 52) & 0x7FFULL) - 1023;
  bits = (bits & ((1ULL << 52) - 1ULL)) | (1023ULL << 52);
  double m = 1.0;
  memcpy(&m, &bits, sizeof(m));
  if (m > 1.4142135623730951) {
    m *= 0.5;
    e += 1;
  }
  double t = (m - 1.0) / (m + 1.0);
  double t2 = t * t;
  double p = t;
  double sum = t;
  for (int k = 3; k <= 19; k += 2) {
    p *= t2;
    sum += p / (double)k;
  }
  return 2.0 * sum + (double)e * 0.69314718055994530942;
}

static double fast_exp(double x) {
  if (x > 700.0) return 1e300;
  if (x < -700.0) return 0.0;
  const double inv_ln2 = 1.44269504088896340736;
  const double ln2 = 0.69314718055994530942;
  double kf = x * inv_ln2;
  int k = (kf >= 0.0) ? (int)(kf + 0.5) : (int)(kf - 0.5);
  double r = x - (double)k * ln2;
  double term = 1.0;
  double sum = 1.0;
  for (int i = 1; i <= 14; i++) {
    term *= r / (double)i;
    sum += term;
  }
  uint64_t scale_bits = (uint64_t)(k + 1023) << 52;
  double scale = 1.0;
  memcpy(&scale, &scale_bits, sizeof(scale));
  return sum * scale;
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
      uint64_t idle = vals[3] + (nvals >= 5 ? vals[4] : 0ULL);
      stats[cid].idle = idle;
      stats[cid].total = tot;
      stats[cid].valid = 1;
      found++;
    }
  }
  fclose(f);
  return found > 0;
}

static int discover_socket0_physical_core(const char *cpu_spec, int no_pin) {
  if (no_pin) return -1;
  cpu_set_t allowed;
  CPU_ZERO(&allowed);
  int have_allowed = (sched_getaffinity(0, sizeof(allowed), &allowed) == 0);

  if (strcmp(cpu_spec, "auto") != 0) {
    char *endp = NULL;
    long v = strtol(cpu_spec, &endp, 10);
    if (!cpu_spec[0] || !endp || *endp != '\0' || v < 0 || v >= CPU_SETSIZE) {
      fprintf(stderr, "ERROR: invalid --cpu value '%s'\n", cpu_spec);
      return -2;
    }
    if (have_allowed && !CPU_ISSET((int)v, &allowed)) {
      fprintf(stderr, "ERROR: requested --cpu %ld is not in sched_getaffinity mask\n", v);
      return -2;
    }
    return (int)v;
  }

  int nproc = (int)sysconf(_SC_NPROCESSORS_ONLN);
  if (nproc <= 0) nproc = 1;
  if (nproc > MAX_CPUS) nproc = MAX_CPUS;

  PhysCore cores[MAX_CPUS];
  int ncores = 0;
  int seen_core[MAX_CPUS];
  int nseen = 0;

  for (int cpu = 0; cpu < nproc; cpu++) {
    if (have_allowed && !CPU_ISSET(cpu, &allowed)) continue;
    char p_pkg[256], p_core[256], p_sib[256];
    snprintf(p_pkg, sizeof(p_pkg),
             "/sys/devices/system/cpu/cpu%d/topology/physical_package_id", cpu);
    snprintf(p_core, sizeof(p_core),
             "/sys/devices/system/cpu/cpu%d/topology/core_id", cpu);
    snprintf(p_sib, sizeof(p_sib),
             "/sys/devices/system/cpu/cpu%d/topology/thread_siblings_list", cpu);
    int pkg = read_int_file(p_pkg, 0);
    int core_id = read_int_file(p_core, cpu);
    if (pkg > 0) continue;
    int dup = 0;
    for (int i = 0; i < nseen; i++) {
      if (seen_core[i] == core_id) { dup = 1; break; }
    }
    if (dup) continue;
    if (nseen < MAX_CPUS) seen_core[nseen++] = core_id;
    cores[ncores].cpu = cpu;
    cores[ncores].nsiblings = parse_sibling_list(p_sib, cpu, cores[ncores].siblings, 64);
    ncores++;
  }

  if (ncores == 0) {
    for (int cpu = 0; cpu < nproc; cpu++) {
      if (!have_allowed || CPU_ISSET(cpu, &allowed)) return cpu;
    }
    return 0;
  }

  CpuStat s0[MAX_CPUS], s1[MAX_CPUS];
  if (!read_proc_stat(s0, MAX_CPUS)) return cores[0].cpu;
  struct timespec sl = {0, 50000000};
  nanosleep(&sl, NULL);
  if (!read_proc_stat(s1, MAX_CPUS)) return cores[0].cpu;

  int best_cpu = cores[0].cpu;
  double best_sib_idle = -1.0;
  double best_self_idle = -1.0;
  for (int i = 0; i < ncores; i++) {
    double min_sib = 1.0;
    for (int j = 0; j < cores[i].nsiblings; j++) {
      int sc = cores[i].siblings[j];
      double frac = 0.5;
      if (sc >= 0 && sc < MAX_CPUS && s0[sc].valid && s1[sc].valid) {
        uint64_t dt = s1[sc].total - s0[sc].total;
        uint64_t di = s1[sc].idle - s0[sc].idle;
        frac = dt > 0 ? ((double)di / (double)dt) : 1.0;
      }
      if (frac < min_sib) min_sib = frac;
    }
    int c = cores[i].cpu;
    double self_idle = 0.5;
    if (c >= 0 && c < MAX_CPUS && s0[c].valid && s1[c].valid) {
      uint64_t dt = s1[c].total - s0[c].total;
      uint64_t di = s1[c].idle - s0[c].idle;
      self_idle = dt > 0 ? ((double)di / (double)dt) : 1.0;
    }
    if (min_sib > best_sib_idle + 1e-6 ||
        (min_sib >= best_sib_idle - 1e-6 && self_idle > best_self_idle)) {
      best_sib_idle = min_sib;
      best_self_idle = self_idle;
      best_cpu = c;
    }
  }
  return best_cpu;
}

static const char *find_kv_value(const char *line, const char *key) {
  size_t klen = strlen(key);
  const char *p = line;
  while ((p = strstr(p, key)) != NULL) {
    int ok_left = (p == line || p[-1] == ' ' || p[-1] == '\t');
    if (ok_left && p[klen] == '=') return p + klen + 1;
    p += klen;
  }
  return NULL;
}

static void copy_token(const char *src, char *dst, size_t cap) {
  size_t i = 0;
  while (src[i] && src[i] != ' ' && src[i] != '\t' && src[i] != '\r' && src[i] != '\n' &&
         i + 1 < cap) {
    dst[i] = src[i];
    i++;
  }
  dst[i] = '\0';
}

static uint64_t fnv1a_64(const char *s, size_t n) {
  uint64_t h = 14695981039346656037ULL;
  for (size_t i = 0; i < n; i++) {
    h ^= (uint8_t)s[i];
    h *= 1099511628211ULL;
  }
  return h;
}

static void parse_stdout_metrics(const char *outbuf, size_t outlen, const char *kind,
                                 RunSample *res) {
  res->has_bench_rc = 0;
  res->bench_rc = 0;
  res->has_internal_ms = 0;
  res->internal_ms = -1.0;
  res->has_init_ms = 0;
  res->init_ms = -1.0;
  snprintf(res->verdict, sizeof(res->verdict), "%s", "ERR");
  res->checksum[0] = '\0';

  if (res->timed_out || res->exit_code != 0) {
    if (res->timed_out) snprintf(res->verdict, sizeof(res->verdict), "%s", "TIMEOUT");
    return;
  }

  if (strcmp(kind, "kissat") == 0) {
    /* <path>\t<10|20|0>\t<internal_ms>[\t<init_ms>...] */
    const char *line = outbuf;
    while (*line) {
      const char *nl = strchr(line, '\n');
      size_t len = nl ? (size_t)(nl - line) : strlen(line);
      if (len > 0) {
        const char *t1 = memchr(line, '\t', len);
        if (t1) {
          size_t rem1 = len - (size_t)(t1 - line) - 1;
          char *endp = NULL;
          uint64_t vc = (uint64_t)strtoull(t1 + 1, &endp, 10);
          if (endp && endp > t1 + 1) {
            res->has_bench_rc = 1;
            res->bench_rc = vc;
            if (vc == 10ULL) snprintf(res->verdict, sizeof(res->verdict), "%s", "SAT");
            else if (vc == 20ULL) snprintf(res->verdict, sizeof(res->verdict), "%s", "UNSAT");
            else if (vc == 0ULL) snprintf(res->verdict, sizeof(res->verdict), "%s", "UNK");
            else snprintf(res->verdict, sizeof(res->verdict), "RC_%" PRIu64, vc);
            snprintf(res->checksum, sizeof(res->checksum), "%s", res->verdict);
          }
          const char *t2 = memchr(t1 + 1, '\t', rem1);
          if (t2) {
            char *ms_end = NULL;
            double ims = strtod(t2 + 1, &ms_end);
            if (ms_end && ms_end > t2 + 1) {
              res->has_internal_ms = 1;
              res->internal_ms = ims;
            }
            size_t rem2 = len - (size_t)(t2 - line) - 1;
            const char *t3 = memchr(t2 + 1, '\t', rem2);
            if (t3) {
              char *init_end = NULL;
              double init_v = strtod(t3 + 1, &init_end);
              if (init_end && init_end > t3 + 1) {
                res->has_init_ms = 1;
                res->init_ms = init_v;
              }
            }
          }
          return;
        }
      }
      if (!nl) break;
      line = nl + 1;
    }
    return;
  }

  if (strcmp(kind, "driver") == 0) {
    const char *line = outbuf;
    char chk_tok[128] = {0};
    while (*line) {
      const char *nl = strchr(line, '\n');
      size_t len = nl ? (size_t)(nl - line) : strlen(line);
      if (len > 0 && len < 4096) {
        char tmp[4096];
        memcpy(tmp, line, len);
        tmp[len] = '\0';
        const char *v_rc = find_kv_value(tmp, "rc");
        if (v_rc) {
          char *endp = NULL;
          uint64_t rc_val = (uint64_t)strtoull(v_rc, &endp, 10);
          if (endp && endp > v_rc) {
            res->has_bench_rc = 1;
            res->bench_rc = rc_val;
          }
        }
        const char *v_chk = find_kv_value(tmp, "chk");
        if (v_chk) copy_token(v_chk, chk_tok, sizeof(chk_tok));
        const char *v_ms = find_kv_value(tmp, "ms");
        if (v_ms) {
          char *endp = NULL;
          double ims = strtod(v_ms, &endp);
          if (endp && endp > v_ms) {
            res->has_internal_ms = 1;
            res->internal_ms = ims;
          }
        }
        const char *v_init = find_kv_value(tmp, "init_ms");
        if (v_init) {
          char *endp = NULL;
          double init_v = strtod(v_init, &endp);
          if (endp && endp > v_init) {
            res->has_init_ms = 1;
            res->init_ms = init_v;
          }
        }
      }
      if (!nl) break;
      line = nl + 1;
    }
    if (res->has_bench_rc) {
      snprintf(res->verdict, sizeof(res->verdict), "%s", "OK");
      if (chk_tok[0]) snprintf(res->checksum, sizeof(res->checksum), "%s", chk_tok);
      else snprintf(res->checksum, sizeof(res->checksum), "rc=%" PRIu64, res->bench_rc);
    }
    return;
  }

  res->has_bench_rc = 1;
  res->bench_rc = (uint64_t)res->exit_code;
  snprintf(res->verdict, sizeof(res->verdict), "%s", "OK");
  uint64_t h = fnv1a_64(outbuf, outlen);
  snprintf(res->checksum, sizeof(res->checksum), "fnv64=0x%016" PRIx64, h);
}

static int build_argv(const char *bin_path, const char *args_str, char *buf, size_t buf_cap,
                      char **argv_out, int max_args) {
  int argc = 0;
  argv_out[argc++] = (char *)bin_path;
  snprintf(buf, buf_cap, "%s", args_str ? args_str : "");
  char *p = buf;
  while (*p && argc + 1 < max_args) {
    while (*p == ' ' || *p == '\t') p++;
    if (!*p) break;
    char quote = '\0';
    if (*p == '\'' || *p == '"') quote = *p++;
    argv_out[argc++] = p;
    if (quote) {
      while (*p && *p != quote) p++;
      if (*p == quote) *p++ = '\0';
    } else {
      while (*p && *p != ' ' && *p != '\t') p++;
      if (*p) *p++ = '\0';
    }
  }
  argv_out[argc] = NULL;
  return argc;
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

static void run_one(int cpu, const char *bundle_dir, const char *bin_path,
                    const char *args_str, const char *kind, double timeout_s,
                    RunSample *res) {
  memset(res, 0, sizeof(*res));
  res->internal_ms = -1.0;
  res->init_ms = -1.0;

  int pfd_out[2], pfd_err[2];
  if (pipe(pfd_out) != 0) {
    res->exit_code = -1;
    snprintf(res->verdict, sizeof(res->verdict), "%s", "PIPE_ERR");
    return;
  }
  if (pipe(pfd_err) != 0) {
    close(pfd_out[0]); close(pfd_out[1]);
    res->exit_code = -1;
    snprintf(res->verdict, sizeof(res->verdict), "%s", "PIPE_ERR");
    return;
  }

  char arg_buf[2048];
  char *argv[MAX_EXEC_ARGS];
  build_argv(bin_path, args_str, arg_buf, sizeof(arg_buf), argv, MAX_EXEC_ARGS);

  double t0 = now_sec();
  pid_t pid = fork();
  if (pid < 0) {
    close(pfd_out[0]); close(pfd_out[1]);
    close(pfd_err[0]); close(pfd_err[1]);
    res->exit_code = -1;
    snprintf(res->verdict, sizeof(res->verdict), "%s", "FORK_ERR");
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
    close(pfd_out[0]);
    close(pfd_err[0]);
    dup2(pfd_out[1], STDOUT_FILENO);
    dup2(pfd_err[1], STDERR_FILENO);
    close(pfd_out[1]);
    close(pfd_err[1]);
    int dn = open("/dev/null", O_RDONLY);
    if (dn >= 0) { dup2(dn, STDIN_FILENO); close(dn); }
    if (bundle_dir && bundle_dir[0]) {
      if (chdir(bundle_dir) != 0) _exit(126);
    }
    execv(bin_path, argv);
    _exit(127);
  }

  close(pfd_out[1]);
  close(pfd_err[1]);
  fcntl(pfd_out[0], F_SETFL, O_NONBLOCK);
  fcntl(pfd_err[0], F_SETFL, O_NONBLOCK);

  char outbuf[CAPTURE_CAP];
  char errbuf[4096];
  size_t outlen = 0, errlen = 0;
  int out_eof = 0, err_eof = 0;
  int status = 0;
  int reaped = 0;
  int timed_out = 0;

  while (!(out_eof && err_eof && reaped)) {
    double elapsed = now_sec() - t0;
    double rem = timeout_s - elapsed;
    if (rem <= 0.0) {
      timed_out = 1;
      kill(-pid, SIGKILL);
      kill(pid, SIGKILL);
      if (!reaped) {
        while (waitpid(pid, &status, 0) < 0 && errno == EINTR) {}
        reaped = 1;
      }
      break;
    }

    struct pollfd pfds[2];
    nfds_t nfds = 0;
    if (!out_eof) { pfds[nfds].fd = pfd_out[0]; pfds[nfds].events = POLLIN; pfds[nfds].revents = 0; nfds++; }
    if (!err_eof) { pfds[nfds].fd = pfd_err[0]; pfds[nfds].events = POLLIN; pfds[nfds].revents = 0; nfds++; }

    if (nfds > 0) {
      int pms = (int)(rem * 1000.0);
      if (pms < 1) pms = 1;
      if (pms > 200) pms = 200;
      int pr = poll(pfds, nfds, pms);
      if (pr < 0 && errno != EINTR) break;
    }

    if (!out_eof) drain_fd(pfd_out[0], outbuf, sizeof(outbuf), &outlen, &out_eof);
    if (!err_eof) drain_fd(pfd_err[0], errbuf, sizeof(errbuf), &errlen, &err_eof);

    if (!reaped) {
      pid_t w = waitpid(pid, &status, WNOHANG);
      if (w == pid) reaped = 1;
    }
    if (out_eof && err_eof && !reaped) {
      while (waitpid(pid, &status, 0) < 0 && errno == EINTR) {}
      reaped = 1;
    }
  }

  if (!out_eof) drain_fd(pfd_out[0], outbuf, sizeof(outbuf), &outlen, &out_eof);
  if (!err_eof) drain_fd(pfd_err[0], errbuf, sizeof(errbuf), &errlen, &err_eof);
  close(pfd_out[0]);
  close(pfd_err[0]);
  double t1 = now_sec();

  outbuf[outlen] = '\0';
  errbuf[errlen] = '\0';
  res->wall_ms = (t1 - t0) * 1000.0;
  res->timed_out = timed_out;
  if (timed_out) res->exit_code = 124;
  else if (WIFEXITED(status)) res->exit_code = WEXITSTATUS(status);
  else if (WIFSIGNALED(status)) res->exit_code = -WTERMSIG(status);
  else res->exit_code = -1;

  if (errlen > 0) {
    size_t copy_n = errlen < sizeof(res->stderr_tail) - 1 ? errlen : sizeof(res->stderr_tail) - 1;
    memcpy(res->stderr_tail, errbuf, copy_n);
    res->stderr_tail[copy_n] = '\0';
  }
  parse_stdout_metrics(outbuf, outlen, kind, res);
}

static void write_json_escaped(FILE *f, const char *s) {
  fputc('"', f);
  for (const unsigned char *p = (const unsigned char *)s; *p; p++) {
    unsigned char ch = *p;
    if (ch == '"' || ch == '\\') { fputc('\\', f); fputc((int)ch, f); }
    else if (ch == '\n') fputs("\\n", f);
    else if (ch == '\r') fputs("\\r", f);
    else if (ch == '\t') fputs("\\t", f);
    else if (ch < 0x20) fprintf(f, "\\u%04x", (unsigned)ch);
    else fputc((int)ch, f);
  }
  fputc('"', f);
}

static const char *canonical_suite_alias(const char *raw) {
  static char low[64];
  size_t i = 0;
  for (; raw[i] && i + 1 < sizeof(low); i++) {
    char c = raw[i];
    if (c >= 'A' && c <= 'Z') c = (char)(c - 'A' + 'a');
    low[i] = c;
  }
  low[i] = '\0';
  if (strcmp(low, "bv") == 0 || strcmp(low, "bitblast") == 0) return "bitblast";
  if (strcmp(low, "uf") == 0 || strcmp(low, "unionfind") == 0) return "unionfind";
  return low;
}

static int suite_selected(const char *suite_name, const char *suites_csv) {
  if (!suites_csv || strcmp(suites_csv, "all") == 0) return 1;
  char target[64];
  snprintf(target, sizeof(target), "%s", canonical_suite_alias(suite_name));
  char buf[512];
  snprintf(buf, sizeof(buf), "%s", suites_csv);
  char *save = NULL;
  for (char *tok = strtok_r(buf, ",", &save); tok; tok = strtok_r(NULL, ",", &save)) {
    while (*tok == ' ' || *tok == '\t') tok++;
    if (!*tok) continue;
    if (strcmp(canonical_suite_alias(tok), target) == 0) return 1;
  }
  return 0;
}

static int parse_lanes_spec(const char *spec, int *active_out, int *n_active_out) {
  if (!spec || strcmp(spec, "all") == 0) {
    active_out[0] = LANE_CLANG;
    active_out[1] = LANE_LEANQBE;
    active_out[2] = LANE_FASTINTERP;
    *n_active_out = 3;
    return 0;
  }
  char buf[256];
  snprintf(buf, sizeof(buf), "%s", spec);
  int seen[NUM_LANES] = {0, 0, 0};
  int cnt = 0;
  char *save = NULL;
  for (char *tok = strtok_r(buf, ",", &save); tok; tok = strtok_r(NULL, ",", &save)) {
    while (*tok == ' ' || *tok == '\t') tok++;
    if (!*tok) continue;
    int lid = -1;
    if (strcmp(tok, "clang") == 0 || strcmp(tok, "c") == 0) lid = LANE_CLANG;
    else if (strcmp(tok, "leanqbe") == 0 || strcmp(tok, "qbe") == 0) lid = LANE_LEANQBE;
    else if (strcmp(tok, "fastinterp") == 0 || strcmp(tok, "fi") == 0) lid = LANE_FASTINTERP;
    else {
      fprintf(stderr, "ERROR: unknown lane '%s' in --lanes (expected clang|leanqbe|fastinterp|all)\n", tok);
      return -1;
    }
    if (!seen[lid]) {
      seen[lid] = 1;
      active_out[cnt++] = lid;
    }
  }
  if (cnt == 0) return -1;
  *n_active_out = cnt;
  return 0;
}

static void derive_bundle_dir(const char *manifest_path, char *out_dir, size_t cap) {
  const char *slash = strrchr(manifest_path, '/');
  if (!slash) snprintf(out_dir, cap, "%s", ".");
  else if (slash == manifest_path) snprintf(out_dir, cap, "%s", "/");
  else {
    size_t n = (size_t)(slash - manifest_path);
    if (n >= cap) n = cap - 1;
    memcpy(out_dir, manifest_path, n);
    out_dir[n] = '\0';
  }
}

static int parse_manifest(const char *path, const char *suites_csv,
                          WorkloadItem *items, int max_items) {
  FILE *f = fopen(path, "r");
  if (!f) { perror("fopen manifest"); return -1; }
  char line[4096];
  int count = 0;
  int line_no = 0;
  while (fgets(line, sizeof(line), f)) {
    line_no++;
    size_t len = strlen(line);
    while (len > 0 && (line[len - 1] == '\n' || line[len - 1] == '\r')) line[--len] = '\0';
    if (len == 0 || line[0] == '#') continue;
    char *fields[7];
    int nf = 0;
    char *cur = line;
    fields[nf++] = cur;
    while (nf < 7) {
      char *tab = strchr(cur, '\t');
      if (!tab) break;
      *tab = '\0';
      cur = tab + 1;
      fields[nf++] = cur;
    }
    if (nf < 5) {
      fprintf(stderr, "ERROR: %s:%d: expected 6 or 7 tab-separated columns, got %d\n",
              path, line_no, nf);
      fclose(f);
      return -1;
    }
    if (!suite_selected(fields[0], suites_csv)) continue;
    if (count >= max_items) {
      fprintf(stderr, "ERROR: too many workloads (>%d) in %s\n", max_items, path);
      fclose(f);
      return -1;
    }
    WorkloadItem *it = &items[count++];
    memset(it, 0, sizeof(*it));
    snprintf(it->suite, sizeof(it->suite), "%s", fields[0]);
    snprintf(it->workload, sizeof(it->workload), "%s", fields[1]);
    snprintf(it->kind, sizeof(it->kind), "%s", fields[2]);
    snprintf(it->bins[LANE_CLANG], sizeof(it->bins[0]), "%s", fields[3]);
    snprintf(it->bins[LANE_LEANQBE], sizeof(it->bins[0]), "%s", fields[4]);
    if (nf >= 7) {
      it->has_fi_col = 1;
      snprintf(it->bins[LANE_FASTINTERP], sizeof(it->bins[0]), "%s", fields[5]);
      snprintf(it->args, sizeof(it->args), "%s", fields[6]);
    } else {
      it->has_fi_col = 0;
      it->bins[LANE_FASTINTERP][0] = '\0';
      snprintf(it->args, sizeof(it->args), "%s", (nf == 6) ? fields[5] : "");
    }
  }
  fclose(f);
  return count;
}

static void print_usage(const char *prog) {
  fprintf(stderr,
          "usage: %s --manifest <workloads.tsv> --out <results.jsonl> [options]\n"
          "  --manifest, --workloads <path>  7-column TSV (suite, workload, kind, clang_bin, leanqbe_bin, fastinterp_bin, args)\n"
          "  --bundle-dir <dir>              Working directory for relative bin/bytecode/fixture paths\n"
          "  --out <path>                    Output JSONL path ('-' for stdout)\n"
          "  --lanes <csv|all>               Active lanes: all | clang,leanqbe,fastinterp (default: all)\n"
          "  --rounds <N>                    Interleaved rounds per workload (default: 3)\n"
          "  --reps <K>                      Palindrome blocks per round (default: 1)\n"
          "  --order <palindrome|abba|alt>   Interleave order: palindrome (ABCCBA/ABBA) or alt (default: palindrome)\n"
          "  --cpu <id|auto>                 Socket-0 physical core id or 'auto' (default: auto)\n"
          "  --no-pin                        Disable sched_setaffinity CPU pinning\n"
          "  --timeout <sec>                 Per-invocation timeout in seconds (default: 180.0)\n"
          "  --suites <csv|all>              Comma-separated suite filter (default: all)\n"
          "  --list                          List resolved workloads and exit 0\n"
          "  --no-fail-on-parity             Exit 0 even if parity mismatches occur\n"
          "  -h, --help                      Show this help\n",
          prog);
}

int main(int argc, char **argv) {
  const char *manifest_path = NULL;
  const char *bundle_dir_arg = NULL;
  const char *out_path = NULL;
  const char *cpu_spec = "auto";
  const char *order_mode = "palindrome";
  const char *suites_csv = "all";
  const char *lanes_spec = "all";
  int lanes_explicit = 0;
  int rounds = 3;
  int reps = 1;
  int no_pin = 0;
  int list_only = 0;
  int fail_on_parity = 1;
  double timeout_s = 180.0;

  for (int i = 1; i < argc; i++) {
    if ((strcmp(argv[i], "--manifest") == 0 || strcmp(argv[i], "--workloads") == 0) && i + 1 < argc) {
      manifest_path = argv[++i];
    } else if (strcmp(argv[i], "--bundle-dir") == 0 && i + 1 < argc) {
      bundle_dir_arg = argv[++i];
    } else if (strcmp(argv[i], "--out") == 0 && i + 1 < argc) {
      out_path = argv[++i];
    } else if (strcmp(argv[i], "--lanes") == 0 && i + 1 < argc) {
      lanes_spec = argv[++i];
      lanes_explicit = 1;
    } else if (strcmp(argv[i], "--rounds") == 0 && i + 1 < argc) {
      rounds = atoi(argv[++i]);
    } else if (strcmp(argv[i], "--reps") == 0 && i + 1 < argc) {
      reps = atoi(argv[++i]);
    } else if (strcmp(argv[i], "--order") == 0 && i + 1 < argc) {
      order_mode = argv[++i];
    } else if (strcmp(argv[i], "--cpu") == 0 && i + 1 < argc) {
      cpu_spec = argv[++i];
    } else if (strcmp(argv[i], "--no-pin") == 0) {
      no_pin = 1;
    } else if (strcmp(argv[i], "--timeout") == 0 && i + 1 < argc) {
      timeout_s = atof(argv[++i]);
    } else if (strcmp(argv[i], "--suites") == 0 && i + 1 < argc) {
      suites_csv = argv[++i];
    } else if (strcmp(argv[i], "--list") == 0) {
      list_only = 1;
    } else if (strcmp(argv[i], "--no-fail-on-parity") == 0) {
      fail_on_parity = 0;
    } else if (strcmp(argv[i], "-h") == 0 || strcmp(argv[i], "--help") == 0) {
      print_usage(argv[0]);
      return 0;
    } else {
      fprintf(stderr, "ERROR: unknown or incomplete argument '%s'\n", argv[i]);
      print_usage(argv[0]);
      return 2;
    }
  }

  if (!manifest_path || (!out_path && !list_only)) {
    print_usage(argv[0]);
    return 2;
  }
  if (rounds < 1 || reps < 1 || timeout_s <= 0.0) {
    fprintf(stderr, "ERROR: require rounds >= 1, reps >= 1, timeout > 0\n");
    return 2;
  }
  if (strcmp(order_mode, "palindrome") != 0 &&
      strcmp(order_mode, "abba") != 0 &&
      strcmp(order_mode, "abccba") != 0 &&
      strcmp(order_mode, "alt") != 0) {
    fprintf(stderr, "ERROR: invalid --order '%s' (expected palindrome|abba|abccba|alt)\n", order_mode);
    return 2;
  }

  int active_lanes[NUM_LANES];
  int n_active = 0;
  if (parse_lanes_spec(lanes_spec, active_lanes, &n_active) != 0) {
    return 2;
  }

  WorkloadItem *items = calloc(MAX_WORKLOADS, sizeof(WorkloadItem));
  if (!items) { perror("calloc items"); return 3; }
  int nitems = parse_manifest(manifest_path, suites_csv, items, MAX_WORKLOADS);
  if (nitems < 0) { free(items); return 3; }
  if (nitems == 0) {
    fprintf(stderr, "ERROR: no workloads matched in %s (suites=%s)\n", manifest_path, suites_csv);
    free(items);
    return 3;
  }

  if (!lanes_explicit && !items[0].has_fi_col) {
    active_lanes[0] = LANE_CLANG;
    active_lanes[1] = LANE_LEANQBE;
    n_active = 2;
  }

  for (int k = 0; k < n_active; k++) {
    if (active_lanes[k] == LANE_FASTINTERP && !items[0].has_fi_col) {
      fprintf(stderr, "ERROR: fastinterp lane requested, but %s has only 6 columns\n", manifest_path);
      free(items);
      return 3;
    }
  }

  if (list_only) {
    for (int i = 0; i < nitems; i++) {
      if (items[i].has_fi_col) {
        printf("%s\t%s\t%s\t%s\t%s\t%s\t%s\n",
               items[i].suite, items[i].workload, items[i].kind,
               items[i].bins[0], items[i].bins[1], items[i].bins[2], items[i].args);
      } else {
        printf("%s\t%s\t%s\t%s\t%s\t%s\n",
               items[i].suite, items[i].workload, items[i].kind,
               items[i].bins[0], items[i].bins[1], items[i].args);
      }
    }
    free(items);
    return 0;
  }

  char bundle_dir[1024];
  if (bundle_dir_arg) snprintf(bundle_dir, sizeof(bundle_dir), "%s", bundle_dir_arg);
  else derive_bundle_dir(manifest_path, bundle_dir, sizeof(bundle_dir));

  int pinned_cpu = discover_socket0_physical_core(cpu_spec, no_pin);
  if (pinned_cpu < -1) { free(items); return 2; }

  FILE *fo = (strcmp(out_path, "-") == 0) ? stdout : fopen(out_path, "w");
  if (!fo) { perror("fopen out"); free(items); return 4; }

  const char *arch = host_arch_str();
  fprintf(stderr,
          "[fi_suite_runner] arch=%s bundle=%s workloads=%d lanes=%d rounds=%d reps=%d order=%s cpu=%d\n",
          arch, bundle_dir, nitems, n_active, rounds, reps, order_mode, pinned_cpu);
  fflush(stderr);

  int is_pal = (strcmp(order_mode, "alt") != 0);
  int seq_len = is_pal ? ((n_active == 1) ? 1 : (2 * n_active)) : n_active;

  int parity_failures = 0;
  int total_runs = 0;

  /* Per-workload best internal_ms (fallback wall_ms) for quick stderr geomean summary */
  double *best_ms = calloc((size_t)nitems * NUM_LANES, sizeof(double));
  for (int i = 0; i < nitems * NUM_LANES; i++) best_ms[i] = -1.0;

  for (int wi = 0; wi < nitems; wi++) {
    const WorkloadItem *it = &items[wi];
    int is_kissat = (strcmp(it->kind, "kissat") == 0);
    int have_ref = 0;
    uint64_t ref_brc = 0;
    char ref_verdict[32] = {0};
    char ref_checksum[128] = {0};
    int lane_rep[NUM_LANES] = {0, 0, 0};
    double lane_min_ms[NUM_LANES] = {1e30, 1e30, 1e30};
    int lane_cnt[NUM_LANES] = {0, 0, 0};
    int w_parity_ok = 1;

    for (int r = 0; r < rounds; r++) {
      for (int rp = 0; rp < reps; rp++) {
        for (int s = 0; s < seq_len; s++) {
          int pos;
          if (is_pal) {
            pos = (s < n_active) ? s : (2 * n_active - 1 - s);
          } else {
            pos = (r + rp + s) % n_active;
          }
          int lid = active_lanes[pos];
          const char *lane_name = LANE_NAMES[lid];
          const char *bin_path = it->bins[lid];

          RunSample smp;
          run_one(pinned_cpu, bundle_dir, bin_path, it->args, it->kind, timeout_s, &smp);
          total_runs++;

          int sample_valid = (!smp.timed_out && smp.exit_code == 0 && smp.has_bench_rc &&
                              (!is_kissat || smp.bench_rc == 10ULL || smp.bench_rc == 20ULL));
          int row_parity_ok = sample_valid;
          if (sample_valid) {
            if (!have_ref) {
              have_ref = 1;
              ref_brc = smp.bench_rc;
              snprintf(ref_verdict, sizeof(ref_verdict), "%s", smp.verdict);
              snprintf(ref_checksum, sizeof(ref_checksum), "%s", smp.checksum);
            } else if (smp.bench_rc != ref_brc ||
                       strcmp(smp.verdict, ref_verdict) != 0 ||
                       strcmp(smp.checksum, ref_checksum) != 0) {
              row_parity_ok = 0;
            }
          }
          if (!row_parity_ok) {
            w_parity_ok = 0;
            parity_failures++;
            fprintf(stderr,
                    "PARITY_FAIL %s/%s lane=%s round=%d slot=%d rc=%d timed_out=%d "
                    "bench_rc=%" PRIu64 " verdict=%s chk=%s (expected bench_rc=%" PRIu64
                    " verdict=%s chk=%s) stderr=%s\n",
                    it->suite, it->workload, lane_name, r, s, smp.exit_code, smp.timed_out,
                    smp.bench_rc, smp.verdict, smp.checksum, ref_brc, ref_verdict,
                    ref_checksum, smp.stderr_tail);
          }

          double eff_ms = smp.has_internal_ms ? smp.internal_ms : smp.wall_ms;
          if (eff_ms < lane_min_ms[lid]) lane_min_ms[lid] = eff_ms;
          lane_cnt[lid]++;

          fputs("{\"arch\":", fo); write_json_escaped(fo, arch);
          fputs(",\"suite\":", fo); write_json_escaped(fo, it->suite);
          fputs(",\"workload\":", fo); write_json_escaped(fo, it->workload);
          fputs(",\"kind\":", fo); write_json_escaped(fo, it->kind);
          fputs(",\"lane\":", fo); write_json_escaped(fo, lane_name);
          fprintf(fo, ",\"round\":%d,\"slot\":%d,\"rep\":%d,\"cpu\":%d",
                  r, s, lane_rep[lid]++, pinned_cpu);
          fprintf(fo, ",\"exit_code\":%d,\"timed_out\":%s,\"bench_rc\":%" PRIu64
                      ",\"has_bench_rc\":%s",
                  smp.exit_code, smp.timed_out ? "true" : "false", smp.bench_rc,
                  smp.has_bench_rc ? "true" : "false");
          fputs(",\"verdict\":", fo); write_json_escaped(fo, smp.verdict);
          fputs(",\"checksum\":", fo); write_json_escaped(fo, smp.checksum);
          fprintf(fo, ",\"wall_ms\":%.4f,\"internal_ms\":%.4f,\"has_internal_ms\":%s"
                      ",\"init_ms\":%.4f,\"has_init_ms\":%s,\"parity_ok\":%s}\n",
                  smp.wall_ms, smp.internal_ms, smp.has_internal_ms ? "true" : "false",
                  smp.init_ms, smp.has_init_ms ? "true" : "false",
                  row_parity_ok ? "true" : "false");
        }
      }
    }
    fflush(fo);
    for (int l = 0; l < NUM_LANES; l++) {
      if (lane_cnt[l] > 0) best_ms[wi * NUM_LANES + l] = lane_min_ms[l];
    }
    fprintf(stderr, "  [%d/%d] %-10s %-28s c=%.2fms qbe=%.2fms fi=%.2fms parity=%s\n",
            wi + 1, nitems, it->suite, it->workload,
            lane_cnt[0] ? lane_min_ms[0] : -1.0,
            lane_cnt[1] ? lane_min_ms[1] : -1.0,
            lane_cnt[2] ? lane_min_ms[2] : -1.0,
            w_parity_ok ? "OK" : "FAIL");
    fflush(stderr);
  }

  /* Compute workload geomeans across pairs present */
  double log_fi_c = 0.0, log_fi_q = 0.0, log_q_c = 0.0;
  int n_fi_c = 0, n_fi_q = 0, n_q_c = 0;
  for (int wi = 0; wi < nitems; wi++) {
    double mc = best_ms[wi * NUM_LANES + LANE_CLANG];
    double mq = best_ms[wi * NUM_LANES + LANE_LEANQBE];
    double mf = best_ms[wi * NUM_LANES + LANE_FASTINTERP];
    if (mc >= 0.05 && mf > 0.0) { log_fi_c += fast_ln(mf / mc); n_fi_c++; }
    if (mq >= 0.05 && mf > 0.0) { log_fi_q += fast_ln(mf / mq); n_fi_q++; }
    if (mc >= 0.05 && mq > 0.0) { log_q_c += fast_ln(mq / mc); n_q_c++; }
  }

  fprintf(stderr, "[fi_suite_runner] DONE total_runs=%d parity_failures=%d",
          total_runs, parity_failures);
  if (n_q_c > 0) fprintf(stderr, " geomean_qbe_vs_c=%.3fx", fast_exp(log_q_c / n_q_c));
  if (n_fi_c > 0) fprintf(stderr, " geomean_fi_vs_c=%.3fx", fast_exp(log_fi_c / n_fi_c));
  if (n_fi_q > 0) fprintf(stderr, " geomean_fi_vs_qbe=%.3fx", fast_exp(log_fi_q / n_fi_q));
  fputc('\n', stderr);

  if (fo != stdout) fclose(fo);
  free(best_ms);
  free(items);
  if (parity_failures > 0 && fail_on_parity) return 1;
  return 0;
}
