/* GAP-1 probe: near branches whose target is not canonical. The spec raises #GP at the branch,
   before RIP changes; Kraken jumps. For each kind of branch, prints the exception and where it was
   reported: the branch's address (as the spec says) or the target (as Kraken would).

   Cases:
   - `jz rel32` (taken) from just below 2^47 to 2^47 + 0x1000. That target is not canonical under
     4-level paging only. Under 5-level paging (LA57) it is canonical, the branch is taken, and the
     fetch at the target page-faults: the probe reports that as "not applicable", from the exception
     number (#PF, 14, instead of #GP, 13).
   - `jmp *%rax`, `call *%rax` and `ret` to 0x4000000000001000, not canonical under either paging
     mode. For these it also says whether RSP changed (`call` must not have pushed; `ret` must not
     have popped).

   Each case runs in a child process. Exit status: 0 if every applicable case faults at the branch
   with #GP, 1 otherwise.
   Build: cc -O0 -o gap1 gap1-noncanonical-branch.c. Needs the page below 2^47 to be free. */
#define _GNU_SOURCE
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/wait.h>
#include <ucontext.h>
#include <unistd.h>

static uint64_t insn_addr, target;
static const char *name;

static void handler(int s, siginfo_t *si, void *ctx) {
  greg_t *g = ((ucontext_t *)ctx)->uc_mcontext.gregs;
  uint64_t rip = g[REG_RIP], trap = g[REG_TRAPNO];
  int at_branch = rip == insn_addr, at_target = rip == target;
  /* R15 holds RSP as it was just before the branch. */
  long moved = (long)(g[REG_RSP] - g[REG_R15]);
  const char *exc = trap == 13 ? "#GP" : trap == 14 ? "#PF" : "exception";
  const char *verdict =
      trap == 14 && at_target ? "not applicable: the target is canonical here (5-level paging?)"
      : at_branch && trap == 13 ? "at the branch (as the spec)"
      : at_target ? "at the target (as Kraken)"
      : "elsewhere";
  printf("  %-10s signal %d, %s (trap %lu, si_code %d), rip %#lx, rsp moved %ld: %s\n", name, s, exc,
         (unsigned long)trap, si->si_code, (unsigned long)rip, moved, verdict);
  fflush(stdout);
  _exit(trap == 14 && at_target ? 3 : at_branch && trap == 13 && moved == 0 ? 0 : 1);
}

/* Runs the branch at `insn` with RAX = `rax`, ZF set, and (if `push`) `rax` pushed first. */
static void go(unsigned char *insn, uint64_t rax, int push) {
  if (push)
    __asm__ volatile("pushq %%rax\n\tmovq %%rsp, %%r15\n\txorl %%edx, %%edx\n\tjmp *%%rcx"
                     :: "a"(rax), "c"(insn) : "rdx", "r15", "memory", "cc");
  else
    __asm__ volatile("movq %%rsp, %%r15\n\txorl %%edx, %%edx\n\tjmp *%%rcx"
                     :: "a"(rax), "c"(insn) : "rdx", "r15", "memory", "cc");
}

static int run_case(const char *n, unsigned char *insn, uint64_t tgt, int push) {
  fflush(stdout);
  pid_t pid = fork();
  if (pid == 0) {
    name = n;
    insn_addr = (uint64_t)insn;
    target = tgt;
    struct sigaction sa = {0};
    sa.sa_sigaction = handler;
    sa.sa_flags = SA_SIGINFO;
    sigaction(SIGSEGV, &sa, 0);
    sigaction(SIGBUS, &sa, 0);
    go(insn, tgt, push);
    printf("  %-10s no fault\n", n);
    _exit(1);
  }
  int st = 0;
  waitpid(pid, &st, 0);
  if (!WIFEXITED(st)) {
    printf("  %-10s child died (status %#x)\n", n, st);
    return 1;
  }
  return WEXITSTATUS(st);
}

int main(void) {
  uint64_t page = (1ULL << 47) - 2 * 4096;
  unsigned char *p = mmap((void *)page, 4096, PROT_READ | PROT_WRITE | PROT_EXEC,
                          MAP_FIXED_NOREPLACE | MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
  if (p == MAP_FAILED) { perror("mmap"); return 2; }
  puts("");
  int bad = 0, r;

  /* jz rel32, taken, across 2^47. */
  unsigned char *jz = p + 4096 - 6 - 16;
  uint64_t t47 = (1ULL << 47) + 0x1000;
  int32_t rel = (int32_t)(t47 - ((uint64_t)jz + 6));
  jz[0] = 0x0f; jz[1] = 0x84; memcpy(jz + 2, &rel, 4);
  r = run_case("jz rel32", jz, t47, 0);
  bad |= r != 0 && r != 3;

  uint64_t nc = 0x4000000000001000ULL;
  unsigned char *jmp = p, *call = p + 16, *ret = p + 32;
  jmp[0] = 0xff; jmp[1] = 0xe0;    /* jmp *%rax */
  call[0] = 0xff; call[1] = 0xd0;  /* call *%rax */
  ret[0] = 0xc3;                   /* ret */
  bad |= run_case("jmp *%rax", jmp, nc, 0) != 0;
  bad |= run_case("call *%rax", call, nc, 0) != 0;
  bad |= run_case("ret", ret, nc, 1) != 0;
  return bad;
}
