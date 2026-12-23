/* SHA alignment probe: the legacy SHA instructions with a memory operand that is not 16-byte
   aligned. The spec raises #GP (`Explicitly_Aligned`, as for any legacy SSE instruction without an
   unaligned form), and so does Kraken. An AMD processor was seen to complete instead.
   `paddd` and `pshufb` are controls: they must fault everywhere.

   Each case runs in a child process on `1(%rsi)`. Exit status: 0 if every supported case faults.
   Build: cc -O0 -o sha sha-alignment.c */
#define _GNU_SOURCE
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <sys/wait.h>
#include <unistd.h>

static void on_signal(int s) { _exit(s == SIGILL ? 4 : 5); }

static unsigned char buf[64] __attribute__((aligned(64)));

#define CASE(fn, ...)                                                        \
  static void fn(void) {                                                     \
    __asm__ volatile(".byte " #__VA_ARGS__ :: "S"(buf) : "xmm0", "xmm1");    \
  }
CASE(do_msg1, 0x0f, 0x38, 0xcc, 0x4e, 0x01)        /* sha256msg1 1(%rsi), %xmm1 */
CASE(do_msg2, 0x0f, 0x38, 0xcd, 0x4e, 0x01)        /* sha256msg2 1(%rsi), %xmm1 */
CASE(do_rnds2, 0x0f, 0x38, 0xcb, 0x4e, 0x01)       /* sha256rnds2 %xmm0, 1(%rsi), %xmm1 */
CASE(do_paddd, 0x66, 0x0f, 0xfe, 0x4e, 0x01)       /* paddd 1(%rsi), %xmm1 */
CASE(do_pshufb, 0x66, 0x0f, 0x38, 0x00, 0x4e, 0x01) /* pshufb 1(%rsi), %xmm1 */

static int run_case(const char *name, void (*f)(void)) {
  fflush(stdout);
  pid_t pid = fork();
  if (pid == 0) {
    signal(SIGSEGV, on_signal);
    signal(SIGBUS, on_signal);
    signal(SIGILL, on_signal);
    f();
    _exit(0);
  }
  int st = 0;
  waitpid(pid, &st, 0);
  int code = WIFEXITED(st) ? WEXITSTATUS(st) : -1;
  const char *verdict = code == 5 ? "#GP (as the spec and Kraken)"
                        : code == 4 ? "not supported here (#UD)"
                        : code == 0 ? "COMPLETES: alignment is not enforced"
                        : "child died (an emulator's own alignment check?)";
  printf("  %-28s %s\n", name, verdict);
  return code == 0;
}

int main(void) {
  puts("");
  int bad = 0;
  bad |= run_case("sha256msg1 1(%rsi), %xmm1", do_msg1);
  bad |= run_case("sha256msg2 1(%rsi), %xmm1", do_msg2);
  bad |= run_case("sha256rnds2 1(%rsi), %xmm1", do_rnds2);
  bad |= run_case("paddd 1(%rsi), %xmm1", do_paddd);
  bad |= run_case("pshufb 1(%rsi), %xmm1", do_pshufb);
  return bad;
}
