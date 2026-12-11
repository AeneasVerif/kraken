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
#define C99_RUNNER_KIT_FULL 1
#include "c99_runner_kit.h"

#define MAX_WORKLOADS 512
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
  const char *manifest_path;
  const char *bundle_dir_arg;
  const char *out_path;
  const char *cpu_spec;
  const char *order_mode;
  const char *suites_csv;
  const char *lanes_spec;
  int lanes_explicit;
  int rounds;
  int reps;
  int no_pin;
  int list_only;
  int fail_on_parity;
  double timeout_s;
} RunnerCliOpts;

static int parse_double_kv(const char *line, const char *key, double *out, int *has) {
  const char *v = c99_find_kv_value(line, key);
  if (!v) return 0;
  char *endp = NULL;
  double d = strtod(v, &endp);
  if (endp && endp > v) {
    *out = d;
    *has = 1;
    return 1;
  }
  return 0;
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
      const char *t1 = (len > 0) ? memchr(line, '\t', len) : NULL;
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
        const char *v_rc = c99_find_kv_value(tmp, "rc");
        if (v_rc) {
          char *endp = NULL;
          uint64_t rc_val = (uint64_t)strtoull(v_rc, &endp, 10);
          if (endp && endp > v_rc) {
            res->has_bench_rc = 1;
            res->bench_rc = rc_val;
          }
        }
        const char *v_chk = c99_find_kv_value(tmp, "chk");
        if (v_chk) c99_copy_token(v_chk, chk_tok, sizeof(chk_tok));
        parse_double_kv(tmp, "ms", &res->internal_ms, &res->has_internal_ms);
        parse_double_kv(tmp, "init_ms", &res->init_ms, &res->has_init_ms);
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
  uint64_t h = c99_fnv1a_64(outbuf, outlen);
  snprintf(res->checksum, sizeof(res->checksum), "fnv64=0x%016" PRIx64, h);
}

static void run_one(int cpu, const char *bundle_dir, const char *bin_path,
                    const char *args_str, const char *kind, double timeout_s,
                    RunSample *res) {
  memset(res, 0, sizeof(*res));
  res->internal_ms = -1.0;
  res->init_ms = -1.0;

  char outbuf[CAPTURE_CAP];
  size_t outlen = 0;
  C99SubprocResult proc;
  const char *err_tag = NULL;
  if (c99_run_subproc(cpu, bundle_dir, bin_path, args_str, timeout_s,
                      outbuf, sizeof(outbuf), &outlen, &proc, &err_tag) != 0) {
    res->exit_code = -1;
    snprintf(res->verdict, sizeof(res->verdict), "%s", err_tag ? err_tag : "ERR");
    return;
  }
  res->exit_code = proc.exit_code;
  res->timed_out = proc.timed_out;
  res->wall_ms = proc.wall_ms;
  snprintf(res->stderr_tail, sizeof(res->stderr_tail), "%s", proc.stderr_tail);
  parse_stdout_metrics(outbuf, outlen, kind, res);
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
    if (*tok && strcmp(canonical_suite_alias(tok), target) == 0) return 1;
  }
  return 0;
}

static int parse_lanes_spec(const char *spec, int *active_out, int *n_active_out) {
  if (!spec || strcmp(spec, "all") == 0) {
    for (int i = 0; i < NUM_LANES; i++) active_out[i] = i;
    *n_active_out = NUM_LANES;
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

static int parse_manifest(const char *path, const char *suites_csv,
                          WorkloadItem *items, int max_items) {
  FILE *f = fopen(path, "r");
  if (!f) { perror("fopen manifest"); return -1; }
  char line[4096];
  int count = 0, line_no = 0;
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
    it->has_fi_col = (nf >= 7);
    snprintf(it->bins[LANE_FASTINTERP], sizeof(it->bins[0]), "%s", it->has_fi_col ? fields[5] : "");
    snprintf(it->args, sizeof(it->args), "%s",
             it->has_fi_col ? fields[6] : ((nf == 6) ? fields[5] : ""));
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

static int parse_cli_args(int argc, char **argv, RunnerCliOpts *o) {
  memset(o, 0, sizeof(*o));
  o->cpu_spec = "auto";
  o->order_mode = "palindrome";
  o->suites_csv = "all";
  o->lanes_spec = "all";
  o->rounds = 3;
  o->reps = 1;
  o->fail_on_parity = 1;
  o->timeout_s = 180.0;

  for (int i = 1; i < argc; i++) {
    if ((strcmp(argv[i], "--manifest") == 0 || strcmp(argv[i], "--workloads") == 0) && i + 1 < argc) {
      o->manifest_path = argv[++i];
    } else if (strcmp(argv[i], "--bundle-dir") == 0 && i + 1 < argc) {
      o->bundle_dir_arg = argv[++i];
    } else if (strcmp(argv[i], "--out") == 0 && i + 1 < argc) {
      o->out_path = argv[++i];
    } else if (strcmp(argv[i], "--lanes") == 0 && i + 1 < argc) {
      o->lanes_spec = argv[++i];
      o->lanes_explicit = 1;
    } else if (strcmp(argv[i], "--rounds") == 0 && i + 1 < argc) {
      o->rounds = atoi(argv[++i]);
    } else if (strcmp(argv[i], "--reps") == 0 && i + 1 < argc) {
      o->reps = atoi(argv[++i]);
    } else if (strcmp(argv[i], "--order") == 0 && i + 1 < argc) {
      o->order_mode = argv[++i];
    } else if (strcmp(argv[i], "--cpu") == 0 && i + 1 < argc) {
      o->cpu_spec = argv[++i];
    } else if (strcmp(argv[i], "--no-pin") == 0) {
      o->no_pin = 1;
    } else if (strcmp(argv[i], "--timeout") == 0 && i + 1 < argc) {
      o->timeout_s = atof(argv[++i]);
    } else if (strcmp(argv[i], "--suites") == 0 && i + 1 < argc) {
      o->suites_csv = argv[++i];
    } else if (strcmp(argv[i], "--list") == 0) {
      o->list_only = 1;
    } else if (strcmp(argv[i], "--no-fail-on-parity") == 0) {
      o->fail_on_parity = 0;
    } else if (strcmp(argv[i], "-h") == 0 || strcmp(argv[i], "--help") == 0) {
      print_usage(argv[0]);
      return 1;
    } else {
      fprintf(stderr, "ERROR: unknown or incomplete argument '%s'\n", argv[i]);
      print_usage(argv[0]);
      return 2;
    }
  }
  if (!o->manifest_path || (!o->out_path && !o->list_only)) {
    print_usage(argv[0]);
    return 2;
  }
  if (o->rounds < 1 || o->reps < 1 || o->timeout_s <= 0.0) {
    fprintf(stderr, "ERROR: require rounds >= 1, reps >= 1, timeout > 0\n");
    return 2;
  }
  if (strcmp(o->order_mode, "palindrome") != 0 && strcmp(o->order_mode, "abba") != 0 &&
      strcmp(o->order_mode, "abccba") != 0 && strcmp(o->order_mode, "alt") != 0) {
    fprintf(stderr, "ERROR: invalid --order '%s' (expected palindrome|abba|abccba|alt)\n",
            o->order_mode);
    return 2;
  }
  return 0;
}

static void write_jsonl_row(FILE *fo, const char *arch, const WorkloadItem *it,
                            const char *lane_name, int round, int slot, int rep_idx,
                            int cpu, const RunSample *smp, int row_parity_ok) {
  fputs("{\"arch\":", fo); c99_write_json_escaped(fo, arch);
  fputs(",\"suite\":", fo); c99_write_json_escaped(fo, it->suite);
  fputs(",\"workload\":", fo); c99_write_json_escaped(fo, it->workload);
  fputs(",\"kind\":", fo); c99_write_json_escaped(fo, it->kind);
  fputs(",\"lane\":", fo); c99_write_json_escaped(fo, lane_name);
  fprintf(fo, ",\"round\":%d,\"slot\":%d,\"rep\":%d,\"cpu\":%d", round, slot, rep_idx, cpu);
  fprintf(fo, ",\"exit_code\":%d,\"timed_out\":%s,\"bench_rc\":%" PRIu64 ",\"has_bench_rc\":%s",
          smp->exit_code, smp->timed_out ? "true" : "false", smp->bench_rc,
          smp->has_bench_rc ? "true" : "false");
  fputs(",\"verdict\":", fo); c99_write_json_escaped(fo, smp->verdict);
  fputs(",\"checksum\":", fo); c99_write_json_escaped(fo, smp->checksum);
  fprintf(fo, ",\"wall_ms\":%.4f,\"internal_ms\":%.4f,\"has_internal_ms\":%s"
              ",\"init_ms\":%.4f,\"has_init_ms\":%s,\"parity_ok\":%s}\n",
          smp->wall_ms, smp->internal_ms, smp->has_internal_ms ? "true" : "false",
          smp->init_ms, smp->has_init_ms ? "true" : "false",
          row_parity_ok ? "true" : "false");
}

static void run_workload_trials(
    FILE *fo, const char *arch, int wi, int nitems, const WorkloadItem *it,
    const int *active_lanes, int n_active, int seq_len, int is_pal,
    const RunnerCliOpts *opts, const char *bundle_dir, int pinned_cpu,
    double *best_ms_row, int *total_runs, int *parity_failures) {
  int is_kissat = (strcmp(it->kind, "kissat") == 0);
  int have_ref = 0;
  uint64_t ref_brc = 0;
  char ref_verdict[32] = {0}, ref_checksum[128] = {0};
  int lane_rep[NUM_LANES] = {0, 0, 0}, lane_cnt[NUM_LANES] = {0, 0, 0};
  double lane_min_ms[NUM_LANES] = {1e30, 1e30, 1e30};
  int w_parity_ok = 1;

  for (int r = 0; r < opts->rounds; r++) {
    for (int rp = 0; rp < opts->reps; rp++) {
      for (int s = 0; s < seq_len; s++) {
        int pos = is_pal ? ((s < n_active) ? s : (2 * n_active - 1 - s))
                         : ((r + rp + s) % n_active);
        int lid = active_lanes[pos];
        const char *lane_name = LANE_NAMES[lid];
        RunSample smp;
        run_one(pinned_cpu, bundle_dir, it->bins[lid], it->args, it->kind, opts->timeout_s, &smp);
        (*total_runs)++;

        int sample_valid = (!smp.timed_out && smp.exit_code == 0 && smp.has_bench_rc &&
                            (!is_kissat || smp.bench_rc == 10ULL || smp.bench_rc == 20ULL));
        int row_parity_ok = sample_valid;
        if (sample_valid) {
          if (!have_ref) {
            have_ref = 1;
            ref_brc = smp.bench_rc;
            snprintf(ref_verdict, sizeof(ref_verdict), "%s", smp.verdict);
            snprintf(ref_checksum, sizeof(ref_checksum), "%s", smp.checksum);
          } else if (smp.bench_rc != ref_brc || strcmp(smp.verdict, ref_verdict) != 0 ||
                     strcmp(smp.checksum, ref_checksum) != 0) {
            row_parity_ok = 0;
          }
        }
        if (!row_parity_ok) {
          w_parity_ok = 0;
          (*parity_failures)++;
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
        write_jsonl_row(fo, arch, it, lane_name, r, s, lane_rep[lid]++, pinned_cpu, &smp, row_parity_ok);
      }
    }
  }
  fflush(fo);
  for (int l = 0; l < NUM_LANES; l++) {
    if (lane_cnt[l] > 0) best_ms_row[l] = lane_min_ms[l];
  }
  fprintf(stderr, "  [%d/%d] %-10s %-28s c=%.2fms qbe=%.2fms fi=%.2fms parity=%s\n",
          wi + 1, nitems, it->suite, it->workload,
          lane_cnt[0] ? lane_min_ms[0] : -1.0,
          lane_cnt[1] ? lane_min_ms[1] : -1.0,
          lane_cnt[2] ? lane_min_ms[2] : -1.0,
          w_parity_ok ? "OK" : "FAIL");
  fflush(stderr);
}

static void print_geomean_summary(const double *best_ms, int nitems,
                                  int total_runs, int parity_failures) {
  double log_fi_c = 0.0, log_fi_q = 0.0, log_q_c = 0.0;
  int n_fi_c = 0, n_fi_q = 0, n_q_c = 0;
  for (int wi = 0; wi < nitems; wi++) {
    double mc = best_ms[wi * NUM_LANES + LANE_CLANG];
    double mq = best_ms[wi * NUM_LANES + LANE_LEANQBE];
    double mf = best_ms[wi * NUM_LANES + LANE_FASTINTERP];
    if (mc >= 0.05 && mf > 0.0) { log_fi_c += c99_fast_ln(mf / mc); n_fi_c++; }
    if (mq >= 0.05 && mf > 0.0) { log_fi_q += c99_fast_ln(mf / mq); n_fi_q++; }
    if (mc >= 0.05 && mq > 0.0) { log_q_c += c99_fast_ln(mq / mc); n_q_c++; }
  }
  fprintf(stderr, "[fi_suite_runner] DONE total_runs=%d parity_failures=%d",
          total_runs, parity_failures);
  if (n_q_c > 0) fprintf(stderr, " geomean_qbe_vs_c=%.3fx", c99_fast_exp(log_q_c / n_q_c));
  if (n_fi_c > 0) fprintf(stderr, " geomean_fi_vs_c=%.3fx", c99_fast_exp(log_fi_c / n_fi_c));
  if (n_fi_q > 0) fprintf(stderr, " geomean_fi_vs_qbe=%.3fx", c99_fast_exp(log_fi_q / n_fi_q));
  fputc('\n', stderr);
}

int main(int argc, char **argv) {
  RunnerCliOpts opts;
  int parse_rc = parse_cli_args(argc, argv, &opts);
  if (parse_rc != 0) return (parse_rc == 1) ? 0 : parse_rc;

  int active_lanes[NUM_LANES], n_active = 0;
  if (parse_lanes_spec(opts.lanes_spec, active_lanes, &n_active) != 0) return 2;

  WorkloadItem *items = calloc(MAX_WORKLOADS, sizeof(WorkloadItem));
  if (!items) { perror("calloc items"); return 3; }
  int nitems = parse_manifest(opts.manifest_path, opts.suites_csv, items, MAX_WORKLOADS);
  if (nitems <= 0) {
    if (nitems == 0) {
      fprintf(stderr, "ERROR: no workloads matched in %s (suites=%s)\n",
              opts.manifest_path, opts.suites_csv);
    }
    free(items);
    return 3;
  }

  if (!opts.lanes_explicit && !items[0].has_fi_col) {
    active_lanes[0] = LANE_CLANG;
    active_lanes[1] = LANE_LEANQBE;
    n_active = 2;
  }
  for (int k = 0; k < n_active; k++) {
    if (active_lanes[k] == LANE_FASTINTERP && !items[0].has_fi_col) {
      fprintf(stderr, "ERROR: fastinterp lane requested, but %s has only 6 columns\n",
              opts.manifest_path);
      free(items);
      return 3;
    }
  }

  if (opts.list_only) {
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
  if (opts.bundle_dir_arg) snprintf(bundle_dir, sizeof(bundle_dir), "%s", opts.bundle_dir_arg);
  else c99_derive_dir(opts.manifest_path, bundle_dir, sizeof(bundle_dir));

  int pinned_cpu = c99_discover_socket0_physical_core(opts.cpu_spec, opts.no_pin);
  if (pinned_cpu < -1) { free(items); return 2; }

  FILE *fo = (strcmp(opts.out_path, "-") == 0) ? stdout : fopen(opts.out_path, "w");
  if (!fo) { perror("fopen out"); free(items); return 4; }

  const char *arch = c99_host_arch_str();
  fprintf(stderr,
          "[fi_suite_runner] arch=%s bundle=%s workloads=%d lanes=%d rounds=%d reps=%d order=%s cpu=%d\n",
          arch, bundle_dir, nitems, n_active, opts.rounds, opts.reps, opts.order_mode, pinned_cpu);
  fflush(stderr);

  int is_pal = (strcmp(opts.order_mode, "alt") != 0);
  int seq_len = is_pal ? ((n_active == 1) ? 1 : (2 * n_active)) : n_active;
  int parity_failures = 0, total_runs = 0;

  double *best_ms = calloc((size_t)nitems * NUM_LANES, sizeof(double));
  for (int i = 0; i < nitems * NUM_LANES; i++) best_ms[i] = -1.0;

  for (int wi = 0; wi < nitems; wi++) {
    run_workload_trials(fo, arch, wi, nitems, &items[wi], active_lanes, n_active,
                        seq_len, is_pal, &opts, bundle_dir, pinned_cpu,
                        &best_ms[wi * NUM_LANES], &total_runs, &parity_failures);
  }
  print_geomean_summary(best_ms, nitems, total_runs, parity_failures);

  if (fo != stdout) fclose(fo);
  free(best_ms);
  free(items);
  return (parity_failures > 0 && opts.fail_on_parity) ? 1 : 0;
}
