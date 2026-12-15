// Main driver for Wave 4f-D Differential Fuzzer (`lk_diff_fuzz_438`).
// Runs Suites 1–4 side-by-side against live upstream Lean 4.38.0 (`libleanshared.so`)
// and prints structured per-suite + aggregate metrics and any discovered reproducers.

#include "diff_fuzz_438_common.hpp"
#include <inttypes.h>

static void print_suite(const SuiteStats& s) {
  printf("  %-28s total=%5llu passed=%5llu mismatches=%4llu leaks=%llu "
         "cinfo=%4llu acc=%4llu rej=%4llu time=%.3fs\n",
         s.name.c_str(),
         (unsigned long long)s.total,
         (unsigned long long)s.passed,
         (unsigned long long)s.mismatches,
         (unsigned long long)s.leaks,
         (unsigned long long)s.cinfo_checked,
         (unsigned long long)s.accepted,
         (unsigned long long)s.rejected,
         s.elapsed_s);
}

int main(int argc, char** argv) {
  uint64_t seed = 0x4380F022ULL;
  const char* sysroot = nullptr;
  const char* json_out = nullptr;

  for (int i = 1; i < argc; i++) {
    if (strcmp(argv[i], "--seed") == 0 && i + 1 < argc) {
      seed = strtoull(argv[++i], nullptr, 0);
    } else if (strcmp(argv[i], "--sysroot") == 0 && i + 1 < argc) {
      sysroot = argv[++i];
    } else if (strcmp(argv[i], "--json") == 0 && i + 1 < argc) {
      json_out = argv[++i];
    } else {
      fprintf(stderr, "Usage: %s --sysroot <lean-prefix> [--seed <u64>] [--json <path>]\n", argv[0]);
      return 2;
    }
  }
  if (!sysroot || sysroot[0] == '\0') {
    fprintf(stderr, "ERROR: --sysroot is required\n");
    return 2;
  }

  double t_all0 = mono_sec();
  lean_initialize();
  lean_object* init_r = initialize_Lean(1u);
  if (lean_io_result_is_error(init_r)) {
    lean_io_result_show_error(init_r);
    lean_dec(init_r);
    return 9;
  }
  lean_dec(init_r);
  lean_io_mark_end_initialization();
  lean_init_task_manager();

  LObj init_env = load_init_env(sysroot, {"Init"});

  FkPool pool;
  if (!pool.ensure_init()) {
    fprintf(stderr, "ERROR: failed to initialize verified C0MultiHeap pool\n");
    return 10;
  }

  printf("=== Wave 4f-D Lean 4.38.0 Differential Fuzzer (seed=0x%016" PRIx64 ") ===\n", seed);
  fflush(stdout);

  std::vector<SuiteStats> suites;
  suites.push_back(run_suite1_levels(pool, seed));
  print_suite(suites.back()); fflush(stdout);

  suites.push_back(run_suite2_tc(pool, init_env, seed));
  print_suite(suites.back()); fflush(stdout);

  suites.push_back(run_suite3_inductive(pool, init_env, seed));
  print_suite(suites.back()); fflush(stdout);

  suites.push_back(run_suite4_exceptions_mutations(pool, init_env, seed));
  print_suite(suites.back()); fflush(stdout);

  uint64_t tot_cases = 0, tot_pass = 0, tot_mis = 0, tot_leaks = 0, tot_cinfo = 0;
  std::array<uint64_t, 17> agg_tags{};
  for (const auto& s : suites) {
    tot_cases += s.total;
    tot_pass += s.passed;
    tot_mis += s.mismatches;
    tot_leaks += s.leaks;
    tot_cinfo += s.cinfo_checked;
    for (size_t t = 0; t < 17; t++) agg_tags[t] += s.ex_tag_hits[t];
  }
  double total_s = mono_sec() - t_all0;

  printf("--------------------------------------------------------------------------\n");
  printf("TOTAL: cases=%llu passed=%llu mismatches=%llu leaks=%llu cinfo=%llu elapsed=%.3fs\n",
         (unsigned long long)tot_cases, (unsigned long long)tot_pass,
         (unsigned long long)tot_mis, (unsigned long long)tot_leaks,
         (unsigned long long)tot_cinfo, total_s);
  printf("Kernel.Exception tags covered:");
  for (unsigned t = 0; t < 17; t++) {
    if (agg_tags[t] > 0) {
      printf(" %u:%s(%llu)", t, kex_tag_name(t), (unsigned long long)agg_tags[t]);
    }
  }
  printf("\n");

  if (tot_mis > 0) {
    printf("\n=== MISMATCH REPRODUCERS (up to 60 per suite) ===\n");
    for (const auto& s : suites) {
      for (const auto& m : s.sample_mismatches) {
        printf("  [%s][%s] %s :: %s\n",
               m.suite.c_str(), m.case_id.c_str(), m.kind.c_str(), m.detail.c_str());
      }
    }
  }

  if (json_out && json_out[0] != '\0') {
    FILE* f = fopen(json_out, "w");
    if (f) {
      fprintf(f, "{\n  \"seed\": \"0x%016" PRIx64 "\",\n", seed);
      fprintf(f, "  \"total\": %llu,\n  \"passed\": %llu,\n  \"mismatches\": %llu,\n",
              (unsigned long long)tot_cases, (unsigned long long)tot_pass, (unsigned long long)tot_mis);
      fprintf(f, "  \"leaks\": %llu,\n  \"cinfo_checked\": %llu,\n  \"elapsed_s\": %.4f,\n",
              (unsigned long long)tot_leaks, (unsigned long long)tot_cinfo, total_s);
      fprintf(f, "  \"ex_tags\": {");
      bool first_t = true;
      for (unsigned t = 0; t < 17; t++) {
        if (!first_t) fprintf(f, ", ");
        first_t = false;
        fprintf(f, "\"%u_%s\": %llu", t, kex_tag_name(t), (unsigned long long)agg_tags[t]);
      }
      fprintf(f, "},\n  \"suites\": [\n");
      for (size_t i = 0; i < suites.size(); i++) {
        const auto& s = suites[i];
        fprintf(f, "    {\"name\": \"%s\", \"total\": %llu, \"passed\": %llu, \"mismatches\": %llu, "
                   "\"leaks\": %llu, \"cinfo\": %llu, \"accepted\": %llu, \"rejected\": %llu, \"elapsed_s\": %.4f}%s\n",
                s.name.c_str(), (unsigned long long)s.total, (unsigned long long)s.passed,
                (unsigned long long)s.mismatches, (unsigned long long)s.leaks,
                (unsigned long long)s.cinfo_checked, (unsigned long long)s.accepted,
                (unsigned long long)s.rejected, s.elapsed_s,
                (i + 1 < suites.size()) ? "," : "");
      }
      fprintf(f, "  ]\n}\n");
      fclose(f);
    }
  }

  return (tot_mis == 0 && tot_leaks == 0) ? 0 : 1;
}
