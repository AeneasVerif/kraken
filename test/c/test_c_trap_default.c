#ifdef TQBE_C_CATCH_UB
#error "test_c_trap_default.c must NOT define TQBE_C_CATCH_UB"
#endif

#include "gen_edge.h"
#include "gen_ext.h"

#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <sys/wait.h>
#include <unistd.h>

uint64_t ext_inc(uint64_t x) { return x + 7ULL; }

static void expect_trap(const char *name, void (*fn)(void)) {
  int status = 0;
  pid_t pid;
  fflush(NULL);
  pid = fork();
  if (pid < 0) {
    perror("fork");
    abort();
  }
  if (pid == 0) {
    fn();
    _exit(123);
  }
  if (waitpid(pid, &status, 0) != pid) {
    perror("waitpid");
    abort();
  }
  if (!WIFSIGNALED(status)) {
    fprintf(stderr, "TRAP CHECK FAILED (%s): exited(%d)\n", name,
            WIFEXITED(status) ? WEXITSTATUS(status) : -1);
    abort();
  }
  if (WTERMSIG(status) != SIGILL && WTERMSIG(status) != SIGTRAP &&
      WTERMSIG(status) != SIGABRT) {
    fprintf(stderr, "TRAP CHECK BAD SIG (%s): sig=%d\n", name, WTERMSIG(status));
    abort();
  }
}

static void trap_jnz_hlt(void) { (void)jnz_hlt(false, 10ULL); }
static void trap_sdiv_min_neg1(void) {
  (void)div_edge(0x8000000000000000ULL, 0xFFFFFFFFFFFFFFFFULL, 1U);
}
static void trap_udiv_zero(void) { (void)div_edge(1ULL, 0ULL, 3U); }
static void trap_bool_bad(void) {
  volatile uint8_t bad_bool = 2U;
  (void)mem_ub_edge(true, (uint64_t)(uintptr_t)&bad_bool);
}
static void trap_exit_default(void) { exit_edge(true, (tqbe_f128_t){{0ULL, 0ULL}}); }

int main(void) {
  if (jnz_hlt(true, 10ULL) != 52ULL) return 1;
  if (fib_swap(20ULL) != 6765ULL) return 2;
  if (call_ext_inc(35ULL) != 42ULL) return 3;

  expect_trap("jnz_hlt(false)", trap_jnz_hlt);
  expect_trap("sdiv(MIN,-1)", trap_sdiv_min_neg1);
  expect_trap("udiv(1,0)", trap_udiv_zero);
  expect_trap("load_bool(2)", trap_bool_bad);
  expect_trap("exit_default", trap_exit_default);

  printf("ALL C99 RULE-A6 TRAP-DEFAULT TESTS PASSED\n");
  return 0;
}
