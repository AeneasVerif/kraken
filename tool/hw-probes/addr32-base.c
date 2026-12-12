/* Address-size probe: with the `67` prefix in 64-bit mode, a memory operand's address is the low
   32 bits of base + index*scale + displacement; the base register's upper 32 bits are ignored
   (Kraken and the spec model agree). Each case runs one instruction on `(%esi)`
   with RSI = 0x5a5a5a5a00000000 | buffer, so it faults if the full register is used.

   Why it exists: Intel SDE 10.13.1 gets this wrong for `lzcnt`, `tzcnt`, the SHA instructions and
   EVEX-encoded instructions when the operand is a base register alone with a zero displacement
   (sde-67-base/REPORT.md). An AMD processor runs the legacy cases correctly; the EVEX case needs
   a processor with AVX-512.

   Each case runs in a child process. Exit status: 0 if every supported case truncates.
   Build: cc -O0 -o addr32 addr32-base.c */
#define _GNU_SOURCE
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/wait.h>
#include <unistd.h>

static void on_signal(int s) { _exit(s == SIGILL ? 4 : 5); }

/* Each returns 0 if the instruction read the buffer (whose first dword is 0x100). */
static int do_mov(uint64_t rsi) {
  uint32_t r = 0;
  __asm__ volatile(".byte 0x67, 0x8b, 0x1e" : "=b"(r) : "S"(rsi));           /* mov (%esi), %ebx */
  return r != 0x100;
}
static int do_lzcnt(uint64_t rsi) {
  uint32_t r = 0;
  __asm__ volatile(".byte 0x67, 0xf3, 0x0f, 0xbd, 0x1e" : "=b"(r) : "S"(rsi) : "cc"); /* lzcnt */
  return r != 23;
}
static int do_tzcnt(uint64_t rsi) {
  uint32_t r = 0;
  __asm__ volatile(".byte 0x67, 0xf3, 0x0f, 0xbc, 0x1e" : "=b"(r) : "S"(rsi) : "cc"); /* tzcnt */
  return r != 8;
}
static int do_sha(uint64_t rsi) {
  __asm__ volatile(".byte 0x67, 0x0f, 0x38, 0xcc, 0x0e" :: "S"(rsi) : "xmm1"); /* sha256msg1 (%esi), %xmm1 */
  return 0;
}
static int do_evex(uint64_t rsi) {
  /* vpaddd (%esi), %zmm2, %zmm1 */
  __asm__ volatile(".byte 0x67, 0x62, 0xf1, 0x6d, 0x48, 0xfe, 0x0e" :: "S"(rsi) : "xmm1");
  return 0;
}

static int run_case(const char *name, int (*f)(uint64_t), uint64_t rsi) {
  fflush(stdout);
  pid_t pid = fork();
  if (pid == 0) {
    signal(SIGSEGV, on_signal);
    signal(SIGBUS, on_signal);
    signal(SIGILL, on_signal);
    _exit(f(rsi) ? 6 : 0);
  }
  int st = 0;
  waitpid(pid, &st, 0);
  int code = WIFEXITED(st) ? WEXITSTATUS(st) : -1;
  const char *verdict = code == 0 ? "low 32 bits used (as the spec)"
                        : code == 4 ? "not supported here (#UD)"
                        : code == 5 ? "FAULT: the full 64-bit base register was used"
                        : code == 6 ? "WRONG VALUE read"
                        : "child died (an emulator crash?)";
  printf("  %-34s %s\n", name, verdict);
  return code != 0 && code != 4;
}

int main(void) {
  /* 16-byte aligned, below 4 GiB. */
  uint32_t *buf = mmap(0, 4096, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS | MAP_32BIT, -1, 0);
  if (buf == MAP_FAILED) { perror("mmap"); return 2; }
  buf[0] = 0x100;
  uint64_t rsi = 0x5a5a5a5a00000000ULL | (uint64_t)(uintptr_t)buf;
  puts("");
  int bad = 0;
  bad |= run_case("mov (%esi), %ebx", do_mov, rsi);
  bad |= run_case("lzcnt (%esi), %ebx", do_lzcnt, rsi);
  bad |= run_case("tzcnt (%esi), %ebx", do_tzcnt, rsi);
  bad |= run_case("sha256msg1 (%esi), %xmm1", do_sha, rsi);
  bad |= run_case("vpaddd (%esi), %zmm2, %zmm1 (EVEX)", do_evex, rsi);
  return bad;
}
