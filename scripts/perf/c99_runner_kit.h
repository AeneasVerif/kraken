/*
 * Shared C99 runner, timing, topology, subprocess, and little-endian IO kit
 * for static zero-dependency tools in `scripts/perf/` (`fi_suite_runner.c`,
 * `fi_pack64_rt.c`, and staged C0/Sundance drivers).
 *
 * All helpers are `static inline` so callers compile cleanly with
 * `-std=c99 -Wall -Wextra -Werror` and `-std=gnu11 -Wall -Wextra -Werror`.
 * Define `C99_RUNNER_KIT_FULL` (with `_GNU_SOURCE`) before including this header
 * to enable POSIX subprocess execution, CPU topology pinning, and no-`-lm` math.
 */
#ifndef C99_RUNNER_KIT_H
#define C99_RUNNER_KIT_H

#if !defined(_POSIX_C_SOURCE) && !defined(_GNU_SOURCE)
#  define _POSIX_C_SOURCE 200809L
#endif

#include <errno.h>
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#ifdef C99_RUNNER_KIT_FULL
#  include <fcntl.h>
#  include <poll.h>
#  include <sched.h>
#  include <signal.h>
#  include <sys/stat.h>
#  include <sys/types.h>
#  include <sys/wait.h>
#  include <unistd.h>
#endif

/* ========================================================================= *
 * Core Layer: Little-Endian Wire IO, Monotonic Clock, Files, JSON, FNV-1a
 * ========================================================================= */

static inline uint32_t c99_read_u32_le(const uint8_t *p) {
  uint32_t v = 0;
  memcpy(&v, p, 4);
  return v;
}

static inline uint64_t c99_read_u64_le(const uint8_t *p) {
  uint64_t v = 0;
  memcpy(&v, p, 8);
  return v;
}

static inline void c99_write_u32_le(uint8_t *p, uint32_t v) {
  memcpy(p, &v, 4);
}

static inline void c99_write_u64_le(uint8_t *p, uint64_t v) {
  memcpy(p, &v, 8);
}

static inline void c99_u32_words_to_le(const uint32_t *words, size_t nbytes,
                                       uint8_t *out) {
  size_t nwords = nbytes / 4u;
  for (size_t j = 0u; j < nwords; j++) {
    c99_write_u32_le(out + 4u * j, words[j]);
  }
}

static inline double c99_elapsed_ms(struct timespec t0, struct timespec t1) {
  return (double)(t1.tv_sec - t0.tv_sec) * 1000.0 +
         (double)(t1.tv_nsec - t0.tv_nsec) / 1e6;
}

static inline double c99_now_sec(void) {
  struct timespec ts;
  clock_gettime(CLOCK_MONOTONIC, &ts);
  return (double)ts.tv_sec + (double)ts.tv_nsec * 1e-9;
}

static inline int c99_file_exists(const char *path) {
  FILE *f = fopen(path, "rb");
  if (!f) return 0;
  fclose(f);
  return 1;
}

static inline uint8_t *c99_read_bin_file(const char *path, size_t *out_len) {
  FILE *f = fopen(path, "rb");
  if (!f) {
    fprintf(stderr, "ERROR: cannot open '%s': %s\n", path, strerror(errno));
    exit(2);
  }
  if (fseek(f, 0, SEEK_END) != 0) exit(2);
  long sz = ftell(f);
  if (sz < 0) exit(2);
  rewind(f);
  size_t n = (size_t)sz;
  uint8_t *buf = (uint8_t *)malloc(n == 0u ? 1u : n);
  if (!buf) {
    fprintf(stderr, "ERROR: out of memory reading '%s' (%zu bytes)\n", path, n);
    exit(2);
  }
  if (n > 0u && fread(buf, 1u, n, f) != n) {
    fprintf(stderr, "ERROR: short read on '%s'\n", path);
    free(buf);
    fclose(f);
    exit(2);
  }
  fclose(f);
  *out_len = n;
  return buf;
}

static inline uint64_t c99_fnv1a_64_seed(uint64_t h, const void *buf, size_t n) {
  const uint8_t *p = (const uint8_t *)buf;
  for (size_t i = 0; i < n; i++) {
    h ^= (uint64_t)p[i];
    h *= 1099511628211ULL;
  }
  return h;
}

static inline uint64_t c99_fnv1a_64(const void *buf, size_t n) {
  return c99_fnv1a_64_seed(14695981039346656037ULL, buf, n);
}

static inline const char *c99_host_arch_str(void) {
#if defined(__x86_64__) || defined(_M_X64)
  return "x86_64";
#elif defined(__aarch64__)
  return "aarch64";
#else
  return "unknown";
#endif
}

static inline void c99_derive_dir(const char *path, char *out_dir, size_t cap) {
  const char *slash = strrchr(path, '/');
  if (!slash) {
    snprintf(out_dir, cap, "%s", ".");
  } else if (slash == path) {
    snprintf(out_dir, cap, "%s", "/");
  } else {
    size_t n = (size_t)(slash - path);
    if (n >= cap) n = cap - 1;
    memcpy(out_dir, path, n);
    out_dir[n] = '\0';
  }
}

static inline void c99_write_json_escaped(FILE *f, const char *s) {
  fputc('"', f);
  for (const unsigned char *p = (const unsigned char *)s; *p; p++) {
    unsigned char ch = *p;
    if (ch == '"' || ch == '\\') {
      fputc('\\', f);
      fputc((int)ch, f);
    } else if (ch == '\n') {
      fputs("\\n", f);
    } else if (ch == '\r') {
      fputs("\\r", f);
    } else if (ch == '\t') {
      fputs("\\t", f);
    } else if (ch < 0x20) {
      fprintf(f, "\\u%04x", (unsigned)ch);
    } else {
      fputc((int)ch, f);
    }
  }
  fputc('"', f);
}

/* ========================================================================= *
 * Full Runner Layer: Math (no -lm), CPU Topology Pinning, Subprocess Drain
 * ========================================================================= */
#ifdef C99_RUNNER_KIT_FULL

#define C99_MAX_EXEC_ARGS 128
#define C99_MAX_CPUS 1024

typedef struct {
  int cpu;
  int siblings[64];
  int nsiblings;
} C99PhysCore;

typedef struct {
  uint64_t idle;
  uint64_t total;
  int valid;
} C99CpuStat;

typedef struct {
  int exit_code;
  int timed_out;
  double wall_ms;
  char stderr_tail[256];
} C99SubprocResult;

/* Self-contained IEEE-754 natural log & exp so static builds need no -lm. */
static inline double c99_fast_ln(double x) {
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

static inline double c99_fast_exp(double x) {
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

static inline int c99_read_int_file(const char *path, int defv) {
  FILE *f = fopen(path, "r");
  if (!f) return defv;
  int v = defv;
  if (fscanf(f, "%d", &v) != 1) v = defv;
  fclose(f);
  return v;
}

static inline int c99_parse_sibling_list(const char *path, int fallback_cpu,
                                         int *out, int cap) {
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

static inline int c99_read_proc_stat(C99CpuStat *stats, int max_cpus) {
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

static inline double c99_cpu_idle_frac(const C99CpuStat *s0, const C99CpuStat *s1, int cpu) {
  if (cpu < 0 || cpu >= C99_MAX_CPUS || !s0[cpu].valid || !s1[cpu].valid) return 0.5;
  uint64_t dt = s1[cpu].total - s0[cpu].total;
  uint64_t di = s1[cpu].idle - s0[cpu].idle;
  return dt > 0 ? ((double)di / (double)dt) : 1.0;
}

static inline int c99_discover_socket0_physical_core(const char *cpu_spec, int no_pin) {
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
  if (nproc > C99_MAX_CPUS) nproc = C99_MAX_CPUS;

  C99PhysCore *cores = calloc(C99_MAX_CPUS, sizeof(C99PhysCore));
  int seen_core[C99_MAX_CPUS];
  C99CpuStat *s0 = calloc(C99_MAX_CPUS, sizeof(C99CpuStat));
  C99CpuStat *s1 = calloc(C99_MAX_CPUS, sizeof(C99CpuStat));
  if (!cores || !s0 || !s1) {
    free(cores); free(s0); free(s1);
    return 0;
  }

  int ncores = 0, nseen = 0;
  for (int cpu = 0; cpu < nproc; cpu++) {
    if (have_allowed && !CPU_ISSET(cpu, &allowed)) continue;
    char p_pkg[256], p_core[256], p_sib[256];
    snprintf(p_pkg, sizeof(p_pkg),
             "/sys/devices/system/cpu/cpu%d/topology/physical_package_id", cpu);
    snprintf(p_core, sizeof(p_core),
             "/sys/devices/system/cpu/cpu%d/topology/core_id", cpu);
    snprintf(p_sib, sizeof(p_sib),
             "/sys/devices/system/cpu/cpu%d/topology/thread_siblings_list", cpu);
    int pkg = c99_read_int_file(p_pkg, 0);
    int core_id = c99_read_int_file(p_core, cpu);
    if (pkg > 0) continue;
    int dup = 0;
    for (int i = 0; i < nseen; i++) {
      if (seen_core[i] == core_id) { dup = 1; break; }
    }
    if (dup) continue;
    if (nseen < C99_MAX_CPUS) seen_core[nseen++] = core_id;
    cores[ncores].cpu = cpu;
    cores[ncores].nsiblings = c99_parse_sibling_list(p_sib, cpu, cores[ncores].siblings, 64);
    ncores++;
  }

  int best_cpu = -1;
  if (ncores == 0) {
    for (int cpu = 0; cpu < nproc; cpu++) {
      if (!have_allowed || CPU_ISSET(cpu, &allowed)) { best_cpu = cpu; break; }
    }
    if (best_cpu < 0) best_cpu = 0;
    goto done;
  }

  best_cpu = cores[0].cpu;
  if (!c99_read_proc_stat(s0, C99_MAX_CPUS)) goto done;
  struct timespec sl = {0, 50000000};
  nanosleep(&sl, NULL);
  if (!c99_read_proc_stat(s1, C99_MAX_CPUS)) goto done;

  double best_sib_idle = -1.0;
  double best_self_idle = -1.0;
  for (int i = 0; i < ncores; i++) {
    double min_sib = 1.0;
    for (int j = 0; j < cores[i].nsiblings; j++) {
      double frac = c99_cpu_idle_frac(s0, s1, cores[i].siblings[j]);
      if (frac < min_sib) min_sib = frac;
    }
    int c = cores[i].cpu;
    double self_idle = c99_cpu_idle_frac(s0, s1, c);
    if (min_sib > best_sib_idle + 1e-6 ||
        (min_sib >= best_sib_idle - 1e-6 && self_idle > best_self_idle)) {
      best_sib_idle = min_sib;
      best_self_idle = self_idle;
      best_cpu = c;
    }
  }

done:
  free(cores); free(s0); free(s1);
  return best_cpu;
}

static inline const char *c99_find_kv_value(const char *line, const char *key) {
  size_t klen = strlen(key);
  const char *p = line;
  while ((p = strstr(p, key)) != NULL) {
    int ok_left = (p == line || p[-1] == ' ' || p[-1] == '\t');
    if (ok_left && p[klen] == '=') return p + klen + 1;
    p += klen;
  }
  return NULL;
}

static inline void c99_copy_token(const char *src, char *dst, size_t cap) {
  size_t i = 0;
  while (src[i] && src[i] != ' ' && src[i] != '\t' && src[i] != '\r' &&
         src[i] != '\n' && i + 1 < cap) {
    dst[i] = src[i];
    i++;
  }
  dst[i] = '\0';
}

static inline int c99_build_argv(const char *bin_path, const char *args_str,
                                 char *buf, size_t buf_cap,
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

static inline void c99_drain_fd(int fd, char *dst, size_t cap,
                                size_t *len, int *eof_flag) {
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

static inline int c99_wait_reap(pid_t pid, int *status_out, int options) {
  pid_t w;
  do {
    w = waitpid(pid, status_out, options);
  } while (w < 0 && errno == EINTR);
  if (w == pid) return 1;
  if (w < 0) return -1;
  return 0;
}

static inline void c99_kill_and_reap(pid_t pid, int *status_out,
                                     int *reaped, int *have_status) {
  kill(-pid, SIGKILL);
  kill(pid, SIGKILL);
  if (!*reaped) {
    int rw = c99_wait_reap(pid, status_out, 0);
    if (rw != 0) {
      *reaped = 1;
      if (rw > 0) *have_status = 1;
    }
  }
}

static inline int c99_run_subproc(
    int cpu, const char *work_dir, const char *bin_path, const char *args_str,
    double timeout_s, char *outbuf, size_t out_cap, size_t *outlen_ptr,
    C99SubprocResult *res, const char **err_tag) {
  memset(res, 0, sizeof(*res));
  *outlen_ptr = 0;
  if (err_tag) *err_tag = NULL;

  int pfd_out[2], pfd_err[2];
  if (pipe(pfd_out) != 0) {
    res->exit_code = -1;
    if (err_tag) *err_tag = "PIPE_ERR";
    return -1;
  }
  if (pipe(pfd_err) != 0) {
    close(pfd_out[0]); close(pfd_out[1]);
    res->exit_code = -1;
    if (err_tag) *err_tag = "PIPE_ERR";
    return -1;
  }

  char arg_buf[2048];
  char *argv[C99_MAX_EXEC_ARGS];
  c99_build_argv(bin_path, args_str, arg_buf, sizeof(arg_buf), argv, C99_MAX_EXEC_ARGS);

  double t0 = c99_now_sec();
  pid_t pid = fork();
  if (pid < 0) {
    close(pfd_out[0]); close(pfd_out[1]);
    close(pfd_err[0]); close(pfd_err[1]);
    res->exit_code = -1;
    if (err_tag) *err_tag = "FORK_ERR";
    return -1;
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
    if (work_dir && work_dir[0]) {
      if (chdir(work_dir) != 0) _exit(126);
    }
    execv(bin_path, argv);
    _exit(127);
  }

  close(pfd_out[1]);
  close(pfd_err[1]);
  fcntl(pfd_out[0], F_SETFL, O_NONBLOCK);
  fcntl(pfd_err[0], F_SETFL, O_NONBLOCK);

  char errbuf[4096];
  size_t outlen = 0, errlen = 0;
  int out_eof = 0, err_eof = 0;
  int status = 0, reaped = 0, have_status = 0, timed_out = 0, poll_err = 0;

  while (!(out_eof && err_eof && reaped)) {
    double rem = timeout_s - (c99_now_sec() - t0);
    if (!(rem > 0.0)) {
      timed_out = 1;
      c99_kill_and_reap(pid, &status, &reaped, &have_status);
      break;
    }

    struct pollfd pfds[2];
    nfds_t nfds = 0;
    if (!out_eof) {
      pfds[nfds].fd = pfd_out[0];
      pfds[nfds].events = POLLIN;
      pfds[nfds].revents = 0;
      nfds++;
    }
    if (!err_eof) {
      pfds[nfds].fd = pfd_err[0];
      pfds[nfds].events = POLLIN;
      pfds[nfds].revents = 0;
      nfds++;
    }

    if (nfds > 0) {
      double rem_ms = rem * 1000.0;
      if (!(rem_ms >= 1.0)) rem_ms = 1.0;
      if (rem_ms > 200.0) rem_ms = 200.0;
      int pms = (int)rem_ms;
      if (poll(pfds, nfds, pms) < 0 && errno != EINTR) {
        poll_err = 1;
        c99_kill_and_reap(pid, &status, &reaped, &have_status);
        break;
      }
    }

    if (!out_eof) c99_drain_fd(pfd_out[0], outbuf, out_cap, &outlen, &out_eof);
    if (!err_eof) c99_drain_fd(pfd_err[0], errbuf, sizeof(errbuf), &errlen, &err_eof);

    if (!reaped) {
      int rw = c99_wait_reap(pid, &status, (out_eof && err_eof) ? 0 : WNOHANG);
      if (rw != 0) {
        reaped = 1;
        if (rw > 0) have_status = 1;
      }
    }
  }

  if (!reaped) {
    c99_kill_and_reap(pid, &status, &reaped, &have_status);
  }

  if (!out_eof) c99_drain_fd(pfd_out[0], outbuf, out_cap, &outlen, &out_eof);
  if (!err_eof) c99_drain_fd(pfd_err[0], errbuf, sizeof(errbuf), &errlen, &err_eof);
  close(pfd_out[0]);
  close(pfd_err[0]);
  double t1 = c99_now_sec();

  outbuf[outlen] = '\0';
  errbuf[errlen] = '\0';
  *outlen_ptr = outlen;
  res->wall_ms = (t1 - t0) * 1000.0;
  res->timed_out = timed_out;

  if (errlen > 0) {
    size_t copy_n = errlen < sizeof(res->stderr_tail) - 1 ? errlen : sizeof(res->stderr_tail) - 1;
    memcpy(res->stderr_tail, errbuf, copy_n);
    res->stderr_tail[copy_n] = '\0';
  }

  if (poll_err) {
    res->exit_code = -1;
    if (err_tag) *err_tag = "POLL_ERR";
    return -1;
  }
  if (timed_out) res->exit_code = 124;
  else if (have_status && WIFEXITED(status)) res->exit_code = WEXITSTATUS(status);
  else if (have_status && WIFSIGNALED(status)) res->exit_code = -WTERMSIG(status);
  else res->exit_code = -1;
  return 0;
}

#endif /* C99_RUNNER_KIT_FULL */
#endif /* C99_RUNNER_KIT_H */
