/* GAP-7 probe: with RFLAGS.AC set in user mode (Linux sets CR0.AM), `add` from a misaligned 8-byte
   operand. The spec raises #AC; Kraken completes. Prints which happened.
   Build: cc -O0 -o gap7 gap7-alignment-check.c */
#define _GNU_SOURCE
#include <signal.h>
#include <stdint.h>
#include <unistd.h>

static void handler(int s) {
  (void)s;
  /* The kernel leaves AC set in the handler; clear it before calling into libc. */
  __asm__ volatile("pushfq\n\tandq $~0x40000, (%%rsp)\n\tpopfq" ::: "memory", "cc");
  static const char m[] = "SIGBUS: #AC (as the spec)\n";
  write(1, m, sizeof m - 1);
  _exit(0);
}

int main(void) {
  signal(SIGBUS, handler);
  static unsigned char buf[32] __attribute__((aligned(16)));
  __asm__ volatile("pushfq\n\torq $0x40000, (%%rsp)\n\tpopfq\n\t"
                   "xorq %%rax, %%rax\n\taddq 1(%0), %%rax\n\t"
                   "pushfq\n\tandq $~0x40000, (%%rsp)\n\tpopfq"
                   ::"r"(buf) : "rax", "memory", "cc");
  static const char m[] = "completed (as Kraken)\n";
  write(1, m, sizeof m - 1);
  return 1;
}
