/* Probe: what a zero-count `rep movs`/`rep stos` at a 32-bit address size (prefix 67) does to the
   upper halves of RCX, RSI and RDI (GAPS.md, GAP-14).

   The SDM: with ECX zero the instruction writes no register. Processors differ. Linux KVM commit
   428e3d08574b and kraken PR #247 report three behaviours:
     A. nothing written (AMD);
     B. RCX written back as a 32-bit register, so its upper half cleared (older Intel);
     C. RCX and the instruction's pointer registers (RSI and RDI for movs, RDI for stos) written
        back so (recent Intel).
   The spec model's errata override allows exactly A, B and C. Kraken allows A and C but not B
   (kraken#252).

   The count is zero, so no memory is accessed; the pointers are deliberately not valid addresses.
   For each instruction this prints which registers kept their upper half, and the behaviour
   (A, B, C, or "other"). lods, scas and cmps are printed for comparison but not classified.
   It exits 0 if every movs/stos line is A, B or C, and 1 if any is "other".

   Build and run: see README.md. */
#include <cpuid.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

static const uint64_t RCX0 = 0xffffffff00000000ull, RSI0 = 0x1111111122222222ull,
                      RDI0 = 0x3333333344444444ull;

static int failures;

/* Classify movs (uses RSI and RDI) or stos (uses RDI only); others: print only. */
static void report(const char *name, int kind, uint64_t c, uint64_t s, uint64_t d) {
  int ck = (c >> 32) != 0, sk = (s >> 32) != 0, dk = (d >> 32) != 0;
  const char *cls = "";
  if (kind == 1) /* movs */
    cls = (ck && sk && dk) ? "A" : (!ck && sk && dk) ? "B" : (!ck && !sk && !dk) ? "C" : "other";
  else if (kind == 2) /* stos: RSI is not one of its registers and must be kept */
    cls = !sk ? "other" : (ck && dk) ? "A" : (!ck && dk) ? "B" : (!ck && !dk) ? "C" : "other";
  if (!strcmp(cls, "other")) failures++;
  printf("%-18s rcx %-7s rsi %-7s rdi %-7s %s%s\n", name, ck ? "kept" : "CLEARED",
         sk ? "kept" : "CLEARED", dk ? "kept" : "CLEARED", kind ? "behaviour " : "", cls);
}

#define T(name, kind, bytes)                                                                       \
  do {                                                                                              \
    uint64_t c = RCX0, s = RSI0, d = RDI0, a = 0;                                                   \
    __asm__ volatile(".byte " bytes : "+c"(c), "+S"(s), "+D"(d), "+a"(a) : : "memory", "cc");       \
    report(name, kind, c, s, d);                                                                    \
  } while (0)

int main(void) {
  unsigned a = 0, b = 0, c = 0, d = 0;
  char vendor[13] = {0}, brand[49] = {0};
  __get_cpuid(0, &a, &b, &c, &d);
  memcpy(vendor, &b, 4), memcpy(vendor + 4, &d, 4), memcpy(vendor + 8, &c, 4);
  __get_cpuid(1, &a, &b, &c, &d);
  unsigned sig = a;
  for (unsigned i = 0; i < 3; i++) {
    __get_cpuid(0x80000002 + i, &a, &b, &c, &d);
    memcpy(brand + 16 * i, &a, 4), memcpy(brand + 16 * i + 4, &b, 4);
    memcpy(brand + 16 * i + 8, &c, 4), memcpy(brand + 16 * i + 12, &d, 4);
  }
  printf("cpu: vendor=%s signature=%#x brand=\"%s\"\n", vendor, sig, brand);
  T("addr32 rep movsb", 1, "0x67,0xf3,0xa4");
  T("addr32 rep movsw", 1, "0x67,0x66,0xf3,0xa5");
  T("addr32 rep movsl", 1, "0x67,0xf3,0xa5");
  T("addr32 rep movsq", 1, "0x67,0xf3,0x48,0xa5");
  T("addr32 rep stosb", 2, "0x67,0xf3,0xaa");
  T("addr32 rep stosw", 2, "0x67,0x66,0xf3,0xab");
  T("addr32 rep stosl", 2, "0x67,0xf3,0xab");
  T("addr32 rep stosq", 2, "0x67,0xf3,0x48,0xab");
  T("addr32 rep lodsb", 0, "0x67,0xf3,0xac");
  T("addr32 repe scasb", 0, "0x67,0xf3,0xae");
  T("addr32 repe cmpsb", 0, "0x67,0xf3,0xa6");
  printf("summary: 8 movs/stos cases, %d not A, B or C\n", failures);
  return failures != 0;
}
