#define _DEFAULT_SOURCE
#define _POSIX_C_SOURCE 200809L
#include "../../scripts/perf/c99_runner_kit.h"
#include <sys/mman.h>
#include <sys/wait.h>
#include <unistd.h>
#include "../../test/guarded_buf.h"
#include "kissat_verify.h"
#include "work_sizing.h"

extern uint64_t kissat_solve_bytes(
    const uint8_t *cnf_ptr, uint64_t cnf_len,
    uint8_t *work_ptr, uint64_t work_len, uint64_t fuel);
#if defined(__GNUC__) || defined(__clang__)
__attribute__((weak))
#endif
extern uint64_t kissat_solve_bytes_cfg(
    const uint8_t *cnf_ptr, uint64_t cnf_len,
    uint8_t *work_ptr, uint64_t work_len, uint64_t fuel, uint64_t cfg_id);

/* FullHdr layout (144 u64 words = 1152 bytes, LeanQbe/T/Examples/Kissat/Src/Header.lean:120-154).
 * Note: M2 (FullFastSched / FullFast) aliases hdr[140] (fwd_sub_cnt) -> last_probe_ticks
 * and hdr[141] (fwd_str_cnt) -> last_elim_ticks. */
#define FULL_HDR_BYTES 1152ULL
#define KT_EXT_MAGIC   0x4B54454C4D303031ULL
#define KT_EXT_WORDS   32ULL

typedef struct {
  int ok;
  int status;
  double ms;
  uint64_t conflicts;
  uint64_t decisions;
  uint64_t propagations;
  uint64_t reductions;
  uint64_t restarts;
  uint64_t vivified;
  uint64_t substituted;
  uint64_t congruent;
  uint64_t swept;
  uint64_t eliminated;
  uint64_t factored;
  uint64_t transitive_reduced;
} kissat_ref_stats_t;

static int parse_kissat_stat(const char *line, const char *key, uint64_t *out) {
  if (line[0] != 'c' || line[1] != ' ') return 0;
  const char *p = line + 2;
  while (*p == ' ') p++;
  size_t klen = strlen(key);
  if (strncmp(p, key, klen) != 0 || p[klen] != ':') return 0;
  p += klen + 1;
  while (*p == ' ') p++;
  if (*p < '0' || *p > '9') return 0;
  *out = (uint64_t)strtoull(p, NULL, 10);
  return 1;
}

static kissat_ref_stats_t run_kissat_ref(const char *kbin, const char *cnf_path) {
  kissat_ref_stats_t st;
  memset(&st, 0, sizeof(st));
  if (!kbin || access(kbin, X_OK) != 0) return st;

  int pfd[2];
  if (pipe(pfd) != 0) return st;

  struct timespec t0, t1;
  clock_gettime(CLOCK_MONOTONIC, &t0);
  pid_t pid = fork();
  if (pid < 0) {
    close(pfd[0]);
    close(pfd[1]);
    return st;
  }
  if (pid == 0) {
    close(pfd[0]);
    dup2(pfd[1], STDOUT_FILENO);
    close(pfd[1]);
    char *argv_k[5];
    argv_k[0] = (char *)kbin;
    argv_k[1] = (char *)"-n";
    argv_k[2] = (char *)"-v";
    argv_k[3] = (char *)cnf_path;
    argv_k[4] = NULL;
    execv(kbin, argv_k);
    _exit(127);
  }
  close(pfd[1]);
  FILE *fp = fdopen(pfd[0], "r");
  if (fp) {
    struct {
      const char *key;
      uint64_t *dst;
    } kmap[] = {
      { "conflicts", &st.conflicts },
      { "decisions", &st.decisions },
      { "propagations", &st.propagations },
      { "reductions", &st.reductions },
      { "restarts", &st.restarts },
      { "vivified", &st.vivified },
      { "substituted", &st.substituted },
      { "congruent", &st.congruent },
      { "swept", &st.swept },
      { "eliminated", &st.eliminated },
      { "factored", &st.factored },
      { "transitive_reduced", &st.transitive_reduced },
    };
    char buf[512];
    while (fgets(buf, sizeof(buf), fp)) {
      for (size_t ki = 0; ki < sizeof(kmap) / sizeof(kmap[0]); ki++) {
        if (parse_kissat_stat(buf, kmap[ki].key, kmap[ki].dst)) break;
      }
    }
    fclose(fp);
  } else {
    close(pfd[0]);
  }
  int wstatus = 0;
  if (waitpid(pid, &wstatus, 0) > 0 && WIFEXITED(wstatus)) {
    int code = WEXITSTATUS(wstatus);
    if (code == 10 || code == 20 || code == 0) {
      st.ok = 1;
      st.status = code;
    }
  }
  clock_gettime(CLOCK_MONOTONIC, &t1);
  st.ms = c99_elapsed_ms(t0, t1);
  return st;
}

static void print_extended_telemetry(const uint64_t *hdr, size_t work_len, uintptr_t pad) {
  if (work_len < pad + FULL_HDR_BYTES) return;
  uintptr_t del_addr = (uintptr_t)hdr[16];
  uint64_t del_cap = hdr[56];
  uintptr_t ws_lo = (uintptr_t)hdr;
  uintptr_t ws_hi = ws_lo + (work_len - pad);
  uint64_t ext[KT_EXT_WORDS];
  if (!del_addr || del_cap < 22ULL ||
      del_addr < ws_lo || del_addr > ws_hi || (ws_hi - del_addr) < sizeof(ext)) {
    printf("\text_telem=0");
    return;
  }
  memcpy(ext, (const void *)del_addr, sizeof(ext));
  if (ext[0] != KT_EXT_MAGIC) {
    printf("\text_telem=0");
    return;
  }
  printf(
      "\text_telem=1"
      "\tdecisions=%llu\tpropagations=%llu\tchrono_bt_cnt=%llu"
      "\tkitten_calls=%llu\tkitten_ticks=%llu\tbackbone_units=%llu"
      "\treduced_clauses=%llu\tprobe_ticks=%llu\tprobe_wall_ns=%llu"
      "\telim_ticks=%llu\telim_wall_ns=%llu\tvivify_ticks=%llu"
      "\tvivify_wall_ns=%llu\tsweep_ticks=%llu\tsweep_wall_ns=%llu"
      "\tcong_ticks=%llu\tcong_wall_ns=%llu\tfactor_ticks=%llu"
      "\tfactor_wall_ns=%llu\tsubst_wall_ns=%llu\ttrans_wall_ns=%llu"
      "\tbackbone_wall_ns=%llu\tfwd_sub_wall_ns=%llu\tcompact_cnt=%llu"
      "\tcompact_wall_ns=%llu\totfs_subsume=%llu\trestarts_reused_levels=%llu"
      "\tstable_decisions=%llu\tfocused_decisions=%llu\tprobe_calls=%llu"
      "\tvivify_calls=%llu",
      (unsigned long long)ext[1], (unsigned long long)ext[2],
      (unsigned long long)ext[3], (unsigned long long)ext[4],
      (unsigned long long)ext[5], (unsigned long long)ext[6],
      (unsigned long long)ext[7], (unsigned long long)ext[8],
      (unsigned long long)ext[9], (unsigned long long)ext[10],
      (unsigned long long)ext[11], (unsigned long long)ext[12],
      (unsigned long long)ext[13], (unsigned long long)ext[14],
      (unsigned long long)ext[15], (unsigned long long)ext[16],
      (unsigned long long)ext[17], (unsigned long long)ext[18],
      (unsigned long long)ext[19], (unsigned long long)ext[20],
      (unsigned long long)ext[21], (unsigned long long)ext[22],
      (unsigned long long)ext[23], (unsigned long long)ext[24],
      (unsigned long long)ext[25], (unsigned long long)ext[26],
      (unsigned long long)ext[27], (unsigned long long)ext[28],
      (unsigned long long)ext[29], (unsigned long long)ext[30],
      (unsigned long long)ext[31]);
}

static void print_full_telemetry(
    const char *path, uint64_t got, double ms,
    const uint64_t *hdr, const uint64_t *m6_ext,
    size_t work_init_bytes, size_t work_len, uint64_t oom_retries,
    uintptr_t pad, int m2_alias, int ext_tel, const kissat_ref_stats_t *kref) {
  uint64_t z[144];
  const uint64_t *h = z;
  memset(z, 0, sizeof(z));
  if (work_len >= pad + FULL_HDR_BYTES) {
    h = hdr;
  }
  uint64_t decisions = m6_ext ? (m6_ext[1] & 0x00FFFFFFFFFFFFFFULL) : 0ULL;
  uint64_t wm4 = m6_ext ? (m6_ext[25] >> 32) : 0ULL;
  uint64_t bigbig = (wm4 >> 1) & 1ULL;
  uint64_t backbone_comps = (wm4 >> 2) & 0xFFFFULL;
  const char *slot140 = m2_alias ? "last_probe_ticks" : "fwd_sub";
  const char *slot141 = m2_alias ? "last_elim_ticks" : "fwd_str";
  printf(
      "%s\t%llu\t%.3f"
      "\tconflicts=%llu\tlearned_lits=%llu\tmin_removed=%llu"
      "\tnum_irred=%llu\tnum_redundant=%llu\tnum_binary=%llu"
      "\tswitched=%llu\tsearch_ticks=%llu\trephased=%llu"
      "\treductions=%llu\ttier1=%llu\ttier2=%llu\trestarts=%llu"
      "\toom=%llu\tfuel=%llu\tmax_vars=%llu\tcur_vars=%llu\tunassigned=%llu"
      "\totfs=%llu\teager_sub=%llu\tprobings=%llu\teliminations=%llu\telim_bound=%llu"
      "\thbr=%llu\ttrans=%llu\tviv=%llu\tsubst=%llu"
      "\tcong=%llu\tsweep=%llu\tbve=%llu\tbce=%llu"
      "\tbva=%llu\twalks=%llu\t%s=%llu\t%s=%llu"
      "\twork_init_bytes=%llu\twork_final_bytes=%llu\toom_retries=%llu"
      "\text_cap=%llu\text_len=%llu\tscr_cap=%llu"
      "\twcap=%llu\tarena_cap=%llu\tdecisions=%llu"
      "\tbigbig=%llu\tbackbone_comps=%llu",
      path, (unsigned long long)got, ms,
      (unsigned long long)h[42], (unsigned long long)h[43], (unsigned long long)h[44],
      (unsigned long long)h[61], (unsigned long long)h[62], (unsigned long long)h[63],
      (unsigned long long)h[70], (unsigned long long)h[75], (unsigned long long)h[84],
      (unsigned long long)h[86], (unsigned long long)h[87], (unsigned long long)h[88],
      (unsigned long long)h[89],
      (unsigned long long)h[95], (unsigned long long)h[21], (unsigned long long)h[96],
      (unsigned long long)h[97],
      (unsigned long long)h[99],
      (unsigned long long)h[120], (unsigned long long)h[121], (unsigned long long)h[123],
      (unsigned long long)h[125], (unsigned long long)h[126],
      (unsigned long long)h[130], (unsigned long long)h[131], (unsigned long long)h[132],
      (unsigned long long)h[133],
      (unsigned long long)h[134], (unsigned long long)h[135], (unsigned long long)h[136],
      (unsigned long long)h[137],
      (unsigned long long)h[138], (unsigned long long)h[139],
      slot140, (unsigned long long)h[140],
      slot141, (unsigned long long)h[141],
      (unsigned long long)work_init_bytes,
      (unsigned long long)work_len,
      (unsigned long long)oom_retries,
      (unsigned long long)h[113], (unsigned long long)h[114], (unsigned long long)h[116],
      (unsigned long long)h[5], (unsigned long long)h[4], (unsigned long long)decisions,
      (unsigned long long)bigbig, (unsigned long long)backbone_comps);
  if (ext_tel) {
    print_extended_telemetry(hdr, work_len, pad);
  }
  if (kref && kref->ok) {
    printf(
        "\tk_status=%d\tk_ms=%.3f\tk_conflicts=%llu\tk_decisions=%llu"
        "\tk_propagations=%llu\tk_reductions=%llu\tk_restarts=%llu"
        "\tk_viv=%llu\tk_subst=%llu\tk_cong=%llu\tk_sweep=%llu"
        "\tk_bve=%llu\tk_bva=%llu\tk_trans=%llu",
        kref->status, kref->ms,
        (unsigned long long)kref->conflicts, (unsigned long long)kref->decisions,
        (unsigned long long)kref->propagations, (unsigned long long)kref->reductions,
        (unsigned long long)kref->restarts, (unsigned long long)kref->vivified,
        (unsigned long long)kref->substituted, (unsigned long long)kref->congruent,
        (unsigned long long)kref->swept, (unsigned long long)kref->eliminated,
        (unsigned long long)kref->factored, (unsigned long long)kref->transitive_reduced);
  }
  putchar('\n');
}

static void flush_v_buf(FILE *out, char *buf, size_t *pos) {
  if (*pos > 0) {
    fwrite(buf, 1, *pos, out);
    *pos = 0;
  }
}

static void append_v_bytes(
    FILE *out, char *buf, size_t cap, size_t *pos, const char *src, size_t len) {
  if (*pos + len > cap) {
    flush_v_buf(out, buf, pos);
  }
  if (len > cap) {
    fwrite(src, 1, len, out);
  } else {
    memcpy(buf + *pos, src, len);
    *pos += len;
  }
}

static void write_dimacs_model(FILE *out, const int8_t *vals, uint64_t mv) {
  char obuf[65536];
  size_t opos = 0;
  size_t col = 0;
  for (uint64_t v = 1ULL; v <= mv; v++) {
    int8_t b = vals[2ULL * (v - 1ULL)];
    char tok[32];
    size_t ti = sizeof(tok);
    uint64_t x = v;
    do {
      tok[--ti] = (char)('0' + (x % 10ULL));
      x /= 10ULL;
    } while (x != 0ULL);
    if (b <= 0) {
      tok[--ti] = '-';
    }
    size_t n = sizeof(tok) - ti;
    if (col == 0) {
      append_v_bytes(out, obuf, sizeof(obuf), &opos, "v ", 2);
      col = 2;
    } else if (col + 1 + n > 78) {
      append_v_bytes(out, obuf, sizeof(obuf), &opos, "\nv ", 3);
      col = 2;
    } else {
      append_v_bytes(out, obuf, sizeof(obuf), &opos, " ", 1);
      col++;
    }
    append_v_bytes(out, obuf, sizeof(obuf), &opos, tok + ti, n);
    col += n;
  }
  if (col == 0) {
    append_v_bytes(out, obuf, sizeof(obuf), &opos, "v 0\n", 4);
  } else if (col + 2 > 78) {
    append_v_bytes(out, obuf, sizeof(obuf), &opos, "\nv 0\n", 5);
  } else {
    append_v_bytes(out, obuf, sizeof(obuf), &opos, " 0\n", 3);
  }
  flush_v_buf(out, obuf, &opos);
}

static int handle_sat_model(
    const char *path, const uint8_t *raw, size_t cnf_len,
    const guarded_buf_t *gw, size_t work_len, uintptr_t pad, const uint64_t *hdr,
    int no_verify, int print_model, const char *dump_model_path) {
  if (work_len < pad + 72ULL) {
    fprintf(stderr, "FAIL %s: truncated SAT header\n", path);
    return 1;
  }
  uint64_t mv = hdr[0];
  uintptr_t vals_ptr = (uintptr_t)hdr[8];
  uintptr_t ws_lo = (uintptr_t)hdr + 72ULL;
  uintptr_t ws_hi = (uintptr_t)gw->ptr + work_len;
  if (mv > 0ULL &&
      (vals_ptr < ws_lo || vals_ptr > ws_hi || mv > (uint64_t)(ws_hi - vals_ptr) / 2ULL)) {
    fprintf(stderr, "FAIL %s: invalid SAT model pointer\n", path);
    return 1;
  }
  const int8_t *vals = (const int8_t *)vals_ptr;
  if (!no_verify) {
    if (!kissat_verify_dimacs_model((const char *)raw, cnf_len, vals, mv)) {
      fprintf(stderr, "FAIL %s: invalid SAT model\n", path);
      return 1;
    }
  } else if (print_model || dump_model_path) {
    for (uint64_t v = 0ULL; v < mv; v++) {
      int8_t pos = vals[v * 2ULL];
      int8_t neg = vals[v * 2ULL + 1ULL];
      if (!((pos == 1 && neg == -1) || (pos == -1 && neg == 1))) {
        fprintf(stderr, "FAIL %s: inconsistent SAT model polarity\n", path);
        return 1;
      }
    }
  }
  if (print_model) {
    write_dimacs_model(stdout, vals, mv);
  }
  if (dump_model_path) {
    if (strcmp(dump_model_path, "-") == 0) {
      if (!print_model) write_dimacs_model(stdout, vals, mv);
    } else {
      FILE *mf = fopen(dump_model_path, "w");
      if (!mf) {
        fprintf(stderr, "FAIL %s: cannot open dump-model %s\n", path, dump_model_path);
        return 1;
      }
      write_dimacs_model(mf, vals, mv);
      if (fclose(mf) != 0) {
        fprintf(stderr, "FAIL %s: failed writing dump-model %s\n", path, dump_model_path);
        return 1;
      }
    }
  }
  return 0;
}

int main(int argc, char **argv) {
  int argi = 1;
  int telemetry = 0;
  int plain_tel = 0;
  int full_tel = 0;
  int ext_tel = 0;
  int m2_alias = 0;
#if defined(KISSAT_BENCH_DEFAULT_PLAIN) && KISSAT_BENCH_DEFAULT_PLAIN
  uint64_t cfg_id = 1ULL;
#else
  uint64_t cfg_id = 0ULL;
#endif
  int poison_work = 0;
  int adaptive_work = 0;
  size_t force_init_mb = 0;
  int no_verify = 0;
  int print_model = 0;
  const char *dump_model_path = NULL;
  const char *kissat_bin = NULL;
  while (argi < argc && argv[argi][0] == '-') {
    if (strcmp(argv[argi], "--telemetry") == 0) {
      telemetry = 1;
      argi++;
    } else if (strcmp(argv[argi], "--plain-telemetry") == 0) {
      plain_tel = 1;
      argi++;
    } else if (strcmp(argv[argi], "--full-telemetry") == 0) {
      full_tel = 1;
      argi++;
    } else if (strcmp(argv[argi], "--full-telemetry-m2") == 0) {
      full_tel = 1;
      m2_alias = 1;
      argi++;
    } else if (strcmp(argv[argi], "--extended-telemetry") == 0) {
      full_tel = 1;
      ext_tel = 1;
      argi++;
    } else if (strcmp(argv[argi], "--extended-telemetry-m2") == 0) {
      full_tel = 1;
      ext_tel = 1;
      m2_alias = 1;
      argi++;
    } else if (strcmp(argv[argi], "--m2") == 0) {
      m2_alias = 1;
      argi++;
    } else if (strcmp(argv[argi], "--plain") == 0) {
      cfg_id = 1ULL;
      argi++;
    } else if (strcmp(argv[argi], "--default") == 0) {
      cfg_id = 0ULL;
      argi++;
    } else if (strcmp(argv[argi], "--poison-work") == 0) {
      poison_work = 1;
      argi++;
    } else if (strcmp(argv[argi], "--adaptive-work") == 0) {
      adaptive_work = 1;
      argi++;
    } else if (strcmp(argv[argi], "--force-init-mb") == 0 && argi + 1 < argc) {
      char *endp = NULL;
      unsigned long long mb = strtoull(argv[argi + 1], &endp, 10);
      if (!argv[argi + 1][0] || (endp && *endp) || mb == 0ULL) {
        fprintf(stderr, "ERROR: --force-init-mb expects a positive integer MB\n");
        return 2;
      }
      force_init_mb = (size_t)mb;
      argi += 2;
    } else if (strcmp(argv[argi], "--no-verify") == 0) {
      no_verify = 1;
      argi++;
    } else if (strcmp(argv[argi], "--print-model") == 0) {
      print_model = 1;
      argi++;
    } else if (strcmp(argv[argi], "--dump-model") == 0 && argi + 1 < argc) {
      dump_model_path = argv[argi + 1];
      argi += 2;
    } else if (strcmp(argv[argi], "--kissat") == 0 && argi + 1 < argc) {
      kissat_bin = argv[argi + 1];
      argi += 2;
    } else {
      break;
    }
  }
  if (argc - argi < 3) {
    fprintf(stderr,
            "usage: %s [--telemetry|--plain-telemetry|--full-telemetry|--full-telemetry-m2|"
            "--extended-telemetry|--extended-telemetry-m2]"
            " [--m2] [--poison-work] [--adaptive-work] [--force-init-mb <MB>] [--no-verify]"
            " [--print-model] [--dump-model <path>] [--kissat <bin>] <work_bytes> <fuel> <cnf>...\n",
            argv[0]);
    return 2;
  }
  size_t max_work_len = (size_t)strtoull(argv[argi++], NULL, 10);
  uint64_t fuel = (uint64_t)strtoull(argv[argi++], NULL, 10);
  size_t pg = (size_t)sysconf(_SC_PAGESIZE);

  for (int i = argi; i < argc; i++) {
    const char *path = argv[i];
    size_t cnf_len = 0;
    uint8_t *raw = c99_read_bin_file(path, &cnf_len);
    guarded_buf_t gc = adaptive_work
        ? alloc_guarded_thp(raw, cnf_len, 0, kissat_should_disable_thp(cnf_len))
        : alloc_guarded(raw, cnf_len, 0);
    size_t work_len = max_work_len;
    if (adaptive_work) {
      if (force_init_mb > 0u) {
        size_t max_mb = ((size_t)-1) >> 20;
        size_t forced = (force_init_mb > max_mb) ? (size_t)-1 : (force_init_mb << 20);
        work_len = (forced > max_work_len) ? max_work_len : forced;
      } else {
        work_len = kissat_initial_work_bytes(cnf_len, max_work_len);
      }
    }
    size_t work_init_bytes = work_len;
    uint64_t oom_retries = 0ULL;
    guarded_buf_t gw;
    uint64_t got = 0ULL;

    struct timespec t0, t1;
    clock_gettime(CLOCK_MONOTONIC, &t0);
    for (;;) {
      gw = adaptive_work
          ? alloc_guarded_thp(NULL, work_len, 1, kissat_should_disable_thp(work_len))
          : alloc_guarded(NULL, work_len, 1);
      uint8_t *w_mid = (uint8_t *)gw.base + pg;
      if (poison_work && work_len > 0) memset(gw.ptr, 0xA5, work_len);
      if (cfg_id == 0ULL) {
        got = kissat_solve_bytes(gc.ptr, cnf_len, gw.ptr, work_len, fuel);
      } else {
        if (!kissat_solve_bytes_cfg) {
          fprintf(stderr, "FAIL %s: kissat_solve_bytes_cfg not linked\n", path);
          return 1;
        }
        got = kissat_solve_bytes_cfg(gc.ptr, cnf_len, gw.ptr, work_len, fuel, cfg_id);
      }
      if (got != 0ULL && got != 10ULL && got != 20ULL) {
        fprintf(stderr, "FAIL %s: invalid status=%llu\n", path, (unsigned long long)got);
        return 1;
      }
      for (uint8_t *p = w_mid; p < gw.ptr; p++) {
        if (*p != 0xAA) {
          fprintf(stderr, "FAIL %s: wrote before work_ptr\n", path);
          return 1;
        }
      }
      if (!adaptive_work || !kissat_work_failed_oom(gw.ptr, work_len, got)) break;
      size_t next_len = kissat_next_work_bytes(work_len, max_work_len);
      if (next_len == 0u) break;
      free_guarded(gw);
      work_len = next_len;
      oom_retries++;
    }
    clock_gettime(CLOCK_MONOTONIC, &t1);
    double ms = c99_elapsed_ms(t0, t1);
    uintptr_t wp = (uintptr_t)gw.ptr;
    uintptr_t pad = (wp & 7u) ? (8u - (wp & 7u)) : 0u;
    const uint64_t *hdr = (const uint64_t *)(gw.ptr + pad);
    const uint64_t *m6_ext = NULL;
    if (work_len >= pad + 8ULL && hdr[0] == 0x4D36484452455831ULL) {
      /* M6 extended work header (`FullM6Hdr`, "M6HDREX1"): `FullHdr` starts at word 288. */
      if (work_len < pad + 288ULL * 8ULL) {
        fprintf(stderr, "FAIL %s: truncated M6 header\n", path);
        return 1;
      }
      m6_ext = hdr;
      pad += 288ULL * 8ULL;
      hdr = hdr + 288;
    }
    if (got == 10ULL &&
        handle_sat_model(path, raw, cnf_len, &gw, work_len, pad, hdr,
                         no_verify, print_model, dump_model_path) != 0) {
      return 1;
    }
    uint64_t conflicts = 0, learned = 0, min_rem = 0;
    if (full_tel) {
      kissat_ref_stats_t kref = run_kissat_ref(kissat_bin, path);
      print_full_telemetry(
          path, got, ms, hdr, m6_ext, work_init_bytes, work_len, oom_retries,
          pad, m2_alias, ext_tel, &kref);
    } else if (plain_tel) {
      uint64_t rst = 0, red = 0, rph = 0, sw = 0;
      if (work_len >= pad + 768ULL) {
        conflicts = hdr[42];
        learned = hdr[43];
        min_rem = hdr[44];
        sw = hdr[70];
        rph = hdr[84];
        red = hdr[86];
        rst = hdr[89];
      }
      printf("%s\t%llu\t%.3f\t%llu\t%llu\t%llu\t%llu\t%llu\t%llu\t%llu\n",
             path, (unsigned long long)got, ms,
             (unsigned long long)conflicts, (unsigned long long)learned,
             (unsigned long long)min_rem, (unsigned long long)rst,
             (unsigned long long)red, (unsigned long long)rph,
             (unsigned long long)sw);
    } else {
      if (telemetry && (got == 10ULL || got == 20ULL) && work_len >= pad + 360ULL) {
        conflicts = hdr[42];
        learned = hdr[43];
        min_rem = hdr[44];
      }
      printf("%s\t%llu\t%.3f\t%llu\t%llu\t%llu\n", path, (unsigned long long)got, ms,
             (unsigned long long)conflicts, (unsigned long long)learned,
             (unsigned long long)min_rem);
    }
    free_guarded(gw);
    free_guarded(gc);
    free(raw);
  }
  return 0;
}
