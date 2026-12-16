// Minimal `lean_main` shell entrypoint for relinking swapped Lean 4.38.0 `libleanshared.so`.
//
// Upstream Lean 4.38.0 compiles `src/shell/lean.cpp` directly into `libleanshared.so` (outside
// `libleancpp.a`), while all option processing and execution live in `Lean.Shell` (`libLean.a`).
// This C++17 file provides the exact `lean_main(int argc, char** argv)` driver with zero libc++
// ABI coupling so `build_full_kernel_toolchain.sh --with-lean` can relink `libleanshared.so`
// against our 5 verified LeanQbe ELF64 kernel `.o` objects via `ld.lld --wrap=`.

#include <cstddef>
#include <getopt.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <lean/lean.h>

extern "C" {
extern void lk_lean_initializer_ctor(void* self) __asm__("_ZN4lean11initializerC1Ev");
extern void lk_lean_initializer_dtor(void* self) __asm__("_ZN4lean11initializerD1Ev");
extern void lk_lean_scoped_tm_ctor(void* self, uint32_t n)
    __asm__("_ZN4lean19scoped_task_managerC1Ej");
extern void lk_lean_scoped_tm_dtor(void* self)
    __asm__("_ZN4lean19scoped_task_managerD1Ev");

extern lean_object* lean_init_search_path(void);
extern void lean_enable_initializer_execution(void);
extern void lean_io_mark_end_initialization(void);
extern void lean_initialize_thread(void);
extern void lean_finalize_thread(void);

extern lean_object* lean_shell_options_mk(lean_object* unit);
extern uint8_t lean_shell_options_get_run(lean_object* opts);
extern uint32_t lean_shell_options_get_num_threads(lean_object* opts);
extern lean_object* lean_shell_options_process(
    lean_object* opts, uint32_t opt, lean_object* opt_arg);
extern lean_object* lean_shell_main(lean_object* args, lean_object* opts);
}

namespace {

constexpr const char* kOptString =
    "PdD:o:i:b:c:C:qgvVht:012j:012rR:M:012T:012ap:eE:Y:Z:H:s:012";

const struct option kLongOptions[] = {
  { "version",          no_argument,       nullptr, 'v' },
  { "help",             no_argument,       nullptr, 'h' },
  { "githash",          no_argument,       nullptr, 'g' },
  { "short-version",    no_argument,       nullptr, 'V' },
  { "run",              no_argument,       nullptr, 'r' },
  { "o",                optional_argument, nullptr, 'o' },
  { "i",                optional_argument, nullptr, 'i' },
  { "stdin",            no_argument,       nullptr, 'I' },
  { "root",             required_argument, nullptr, 'R' },
  { "memory",           required_argument, nullptr, 'M' },
  { "trust",            required_argument, nullptr, 't' },
  { "profile",          no_argument,       nullptr, 'P' },
  { "stats",            no_argument,       nullptr, 'a' },
  { "quiet",            no_argument,       nullptr, 'q' },
  { "deps",             no_argument,       nullptr, 'd' },
  { "src-deps",         no_argument,       nullptr, 'O' },
  { "deps-json",        no_argument,       nullptr, 'N' },
  { "timeout",          optional_argument, nullptr, 'T' },
  { "c",                optional_argument, nullptr, 'c' },
  { "bc",               optional_argument, nullptr, 'b' },
  { "features",         no_argument,       nullptr, 'f' },
  { "exitOnPanic",      no_argument,       nullptr, 'e' },
  { "threads",          required_argument, nullptr, 'j' },
  { "tstack",           required_argument, nullptr, 's' },
  { "server",           no_argument,       nullptr, 'S' },
  { "worker",           no_argument,       nullptr, 'W' },
  { "plugin",           required_argument, nullptr, 'p' },
  { "load-dynlib",      required_argument, nullptr, 'l' },
  { "setup",            required_argument, nullptr, 'u' },
  { "error",            required_argument, nullptr, 'E' },
  { "json",             no_argument,       nullptr, 'J' },
  { "print-prefix",     no_argument,       nullptr, 'x' },
  { "print-libdir",     no_argument,       nullptr, 'L' },
  { "incr-save",        required_argument, nullptr, 'Y' },
  { "incr-load",        required_argument, nullptr, 'Z' },
  { "incr-header-save", required_argument, nullptr, 'H' },
  { nullptr,            0,                 nullptr, 0   },
};

struct ShellRunCtx {
  lean_object* args;
  lean_object* opts;
  int exit_code;
};

static void* shell_worker_thread(void* raw) {
  auto* ctx = static_cast<ShellRunCtx*>(raw);
  lean_initialize_thread();
  lean_object* res = lean_shell_main(ctx->args, ctx->opts);
  if (lean_io_result_is_error(res)) {
    lean_io_result_show_error(res);
    lean_dec_ref(res);
    ctx->exit_code = 1;
  } else {
    lean_object* val = lean_io_result_get_value(res);
    ctx->exit_code = static_cast<int>(lean_unbox_uint32(val));
    lean_dec_ref(res);
  }
  lean_finalize_thread();
  return nullptr;
}

static bool consume_unit_io(lean_object* res) {
  if (lean_io_result_is_error(res)) {
    lean_io_result_show_error(res);
    lean_dec_ref(res);
    return false;
  }
  lean_dec_ref(res);
  return true;
}

} /* namespace */

extern "C" __attribute__((visibility("default")))
int lean_main(int argc, char** argv) {
  alignas(std::max_align_t) uint8_t init_storage[64] = {0};
  lk_lean_initializer_ctor(init_storage);

  if (!consume_unit_io(lean_init_search_path())) {
    lk_lean_initializer_dtor(init_storage);
    return 1;
  }
  lean_enable_initializer_execution();

  lean_object* opts = lean_shell_options_mk(lean_box(0));

  int exit_code = 0;
  bool early_exit = false;
  for (;;) {
    int c = getopt_long(argc, argv, kOptString, kLongOptions, nullptr);
    if (c == -1) break;
    lean_object* arg_opt = lean_box(0); /* Option.none */
    if (optarg != nullptr) {
      lean_object* s = lean_mk_string(optarg);
      arg_opt = lean_alloc_ctor(1u /* Option.some */, 1u, 0u);
      lean_ctor_set(arg_opt, 0u, s);
    }
    lean_object* pr = lean_shell_options_process(opts, static_cast<uint32_t>(c), arg_opt);
    if (lean_obj_tag(pr) == 0u /* EStateM.Result.ok */) {
      opts = lean_ctor_get(pr, 0u);
      lean_inc(opts);
      lean_dec_ref(pr);
    } else {
      lean_object* err_code = lean_ctor_get(pr, 0u);
      exit_code = static_cast<int>(lean_unbox_uint32(err_code));
      lean_dec_ref(pr);
      opts = nullptr;
      early_exit = true;
      break;
    }
    lean_inc(opts);
    if (lean_shell_options_get_run(opts)) break;
  }

  if (early_exit) {
    lk_lean_initializer_dtor(init_storage);
    return exit_code;
  }

  lean_io_mark_end_initialization();

  lean_inc(opts);
  uint32_t num_threads = lean_shell_options_get_num_threads(opts);
  alignas(std::max_align_t) uint8_t tm_storage[64] = {0};
  lk_lean_scoped_tm_ctor(tm_storage, num_threads);

  /* Build `List String` of remaining positional arguments `argv[optind..argc-1]`. */
  lean_object* args_list = lean_box(0); /* List.nil */
  for (int i = argc - 1; i >= optind; i--) {
    lean_object* cons = lean_alloc_ctor(1u, 2u, 0u);
    lean_ctor_set(cons, 0u, lean_mk_string(argv[i]));
    lean_ctor_set(cons, 1u, args_list);
    args_list = cons;
  }

  ShellRunCtx ctx{ args_list, opts, 1 };
  pthread_attr_t attr;
  pthread_attr_init(&attr);
  /* Match Lean's generous elaboration worker stack (64 MiB). */
  pthread_attr_setstacksize(&attr, 64u * 1024u * 1024u);
  pthread_t tid;
  if (pthread_create(&tid, &attr, shell_worker_thread, &ctx) == 0) {
    pthread_join(tid, nullptr);
  } else {
    /* Fallback to direct execution on main thread if pthread creation fails. */
    lean_object* res = lean_shell_main(args_list, opts);
    if (lean_io_result_is_error(res)) {
      lean_io_result_show_error(res);
      lean_dec_ref(res);
      ctx.exit_code = 1;
    } else {
      ctx.exit_code = static_cast<int>(lean_unbox_uint32(lean_io_result_get_value(res)));
      lean_dec_ref(res);
    }
  }
  pthread_attr_destroy(&attr);

  lk_lean_scoped_tm_dtor(tm_storage);
  lk_lean_initializer_dtor(init_storage);
  return ctx.exit_code;
}
