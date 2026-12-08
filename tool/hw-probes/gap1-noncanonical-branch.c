/* GAP-1 probe: a taken `jz rel32` whose target is not canonical (2^47 + 0x1000, under 4-level
   paging). The spec raises #GP at the branch, before RIP changes; Kraken jumps. Prints where the
   fault was reported: the branch's address (as the spec says) or the target (as Kraken would).
   Build: cc -O0 -o gap1 gap1-noncanonical-branch.c. Needs the page below the top of the user half. */
#define _GNU_SOURCE
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <sys/mman.h>
#include <ucontext.h>
#include <unistd.h>

static uint64_t insn_addr, target;

static void handler(int s, siginfo_t *si, void *ctx) {
  (void)si;
  uint64_t rip = ((ucontext_t *)ctx)->uc_mcontext.gregs[REG_RIP];
  printf("signal %d at rip %#lx: %s\n", s, (unsigned long)rip,
         rip == insn_addr ? "at the branch (as the spec)" : rip == target ? "at the target (as Kraken)" : "elsewhere");
  fflush(stdout);
  _exit(rip == insn_addr ? 0 : 1);
}

int main(void) {
  struct sigaction sa = {0};
  sa.sa_sigaction = handler;
  sa.sa_flags = SA_SIGINFO;
  sigaction(SIGSEGV, &sa, 0);
  uint64_t page = (1ULL << 47) - 2 * 4096;
  unsigned char *p = mmap((void *)page, 4096, PROT_READ | PROT_WRITE | PROT_EXEC,
                          MAP_FIXED_NOREPLACE | MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
  if (p == MAP_FAILED) { perror("mmap"); return 2; }
  unsigned char *insn = p + 4096 - 6 - 16;
  insn_addr = (uint64_t)insn;
  target = (1ULL << 47) + 0x1000;
  int32_t rel = (int32_t)(target - (insn_addr + 6));
  insn[0] = 0x0f; insn[1] = 0x84; memcpy(insn + 2, &rel, 4);
  __asm__ volatile("xor %%eax, %%eax\n\tcall *%0" ::"r"(insn) : "rax", "memory");
  puts("no fault");
  return 1;
}
