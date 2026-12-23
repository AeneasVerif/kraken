/* Probe: CF after an 8- or 16-bit `shl`/`shr` whose masked count is at least the operand size.

   Intel's SDM disagrees with itself here. The Operation pseudocode of SAL/SAR/SHL/SHR shifts one bit
   at a time, so CF is the last bit shifted out: at count = size, the operand's low bit (shl) or high
   bit (shr); above it, 0. Intel's machine-readable spec transcribes that loop. The page's "Flags
   Affected" text says CF "is undefined for SHL and SHR instructions where the count is greater than
   or equal to the size (in bits) of the destination operand". AMD's APM Vol. 3 defines CF as the last
   bit shifted out, with no exception. Kraken leaves CF undefined there.

   For every count from the operand size to 31, by `cl` and by immediate, with CF clear and set
   beforehand, and a few operand values, this prints what the processor does and compares CF and the
   result with the pseudocode. It exits 0 if every case matches, 1 otherwise.

   Build and run: see README.md. Build with -mno-red-zone: the inline assembly pushes and pops. */
#include <cpuid.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

/* Run `insn %cl, dst` (or `insn $imm, dst`) on an 8- or 16-bit value with RFLAGS = flags in, and
   return the result and RFLAGS out. */
#define SHIFT_CL(insn, mod, T, val, cnt, fl)                                                       \
  do {                                                                                              \
    T v_ = (T)(val);                                                                                \
    asm volatile("push %[f]\n\tpopfq\n\tmov %[c], %%cl\n\t" insn " %%cl, %" mod "[v]\n\t"           \
                 "pushfq\n\tpop %[f]"                                                               \
                 : [v] "+q"(v_), [f] "+r"(fl)                                                       \
                 : [c] "r"((uint8_t)(cnt))                                                          \
                 : "rcx", "cc");                                                                    \
    res = v_;                                                                                       \
  } while (0)

#define SHIFT_IMM(insn, mod, T, val, n, fl)                                                        \
  do {                                                                                              \
    T v_ = (T)(val);                                                                                \
    asm volatile("push %[f]\n\tpopfq\n\t" insn " $" #n ", %" mod "[v]\n\tpushfq\n\tpop %[f]"        \
                 : [v] "+q"(v_), [f] "+r"(fl)                                                       \
                 :                                                                                  \
                 : "cc");                                                                           \
    res = v_;                                                                                       \
  } while (0)

static const uint64_t vals[] = {0xffff, 0x8001, 0x1234, 0x0000, 0x7ffe, 0x00ff};
#define NVALS (sizeof vals / sizeof vals[0])

static int cases, mismatches;

/* The pseudocode's CF for a shift of `a` (already truncated to `size` bits) by `cnt` >= size. */
static int spec_cf(int left, int size, uint64_t a, int cnt) {
  if (cnt > size) return 0;
  return left ? (int)(a & 1) : (int)((a >> (size - 1)) & 1);
}

static void check(const char *insn, const char *how, int left, int size, int cnt, int cfin, uint64_t a,
                  uint64_t res, uint64_t fl) {
  int cf = (int)(fl & 1), of = (int)((fl >> 11) & 1), want = spec_cf(left, size, a, cnt);
  int ok = cf == want && res == 0;
  cases++;
  if (!ok) mismatches++;
  printf("%s %-3s count=%2d cf_in=%d val=%#6llx -> res=%#6llx CF=%d OF=%d expected_CF=%d%s\n", insn, how,
         cnt, cfin, (unsigned long long)a, (unsigned long long)res, cf, of, want, ok ? "" : "  MISMATCH");
}

static uint64_t flags_in(int cf) { return 0x2 | (uint64_t)cf; }

/* Immediate counts must be literal, so each one is its own instantiation. */
#define IMM8(insn, left, n)                                                                         \
  for (int cf = 0; cf < 2; cf++)                                                                    \
    for (unsigned i = 0; i < NVALS; i++) {                                                          \
      uint64_t fl = flags_in(cf), res, a = vals[i] & 0xff;                                          \
      SHIFT_IMM(insn, "b", uint8_t, a, n, fl);                                                      \
      check(insn, "imm", left, 8, n, cf, a, res, fl);                                               \
    }
#define IMM16(insn, left, n)                                                                        \
  for (int cf = 0; cf < 2; cf++)                                                                    \
    for (unsigned i = 0; i < NVALS; i++) {                                                          \
      uint64_t fl = flags_in(cf), res, a = vals[i] & 0xffff;                                        \
      SHIFT_IMM(insn, "w", uint16_t, a, n, fl);                                                     \
      check(insn, "imm", left, 16, n, cf, a, res, fl);                                              \
    }

static void print_cpu(void) {
  unsigned r[12] = {0}, a = 0, b = 0, c = 0, d = 0;
  char vendor[13] = {0}, brand[49] = {0};
  if (__get_cpuid(0, &a, &b, &c, &d)) {
    memcpy(vendor, &b, 4); memcpy(vendor + 4, &d, 4); memcpy(vendor + 8, &c, 4);
  }
  if (__get_cpuid(0x80000000, &a, &b, &c, &d) && a >= 0x80000004) {
    for (unsigned k = 0; k < 3; k++) __get_cpuid(0x80000002 + k, &r[4 * k], &r[4 * k + 1], &r[4 * k + 2], &r[4 * k + 3]);
    memcpy(brand, r, 48);
  }
  if (!__get_cpuid(1, &a, &b, &c, &d)) a = 0;
  printf("cpu: vendor=%s family/model/stepping signature=%#x brand=\"%s\"\n", vendor, a, brand);
}

int main(void) {
  print_cpu();
  for (int cnt = 8; cnt <= 31; cnt++)
    for (int cf = 0; cf < 2; cf++)
      for (unsigned i = 0; i < NVALS; i++) {
        uint64_t fl, res, a = vals[i] & 0xff;
        fl = flags_in(cf); SHIFT_CL("shlb", "b", uint8_t, a, cnt, fl); check("shlb", "cl", 1, 8, cnt, cf, a, res, fl);
        fl = flags_in(cf); SHIFT_CL("shrb", "b", uint8_t, a, cnt, fl); check("shrb", "cl", 0, 8, cnt, cf, a, res, fl);
      }
  for (int cnt = 16; cnt <= 31; cnt++)
    for (int cf = 0; cf < 2; cf++)
      for (unsigned i = 0; i < NVALS; i++) {
        uint64_t fl, res, a = vals[i] & 0xffff;
        fl = flags_in(cf); SHIFT_CL("shlw", "w", uint16_t, a, cnt, fl); check("shlw", "cl", 1, 16, cnt, cf, a, res, fl);
        fl = flags_in(cf); SHIFT_CL("shrw", "w", uint16_t, a, cnt, fl); check("shrw", "cl", 0, 16, cnt, cf, a, res, fl);
      }
  IMM8("shlb", 1, 8) IMM8("shlb", 1, 9) IMM8("shlb", 1, 16) IMM8("shlb", 1, 31)
  IMM8("shrb", 0, 8) IMM8("shrb", 0, 9) IMM8("shrb", 0, 16) IMM8("shrb", 0, 31)
  IMM16("shlw", 1, 16) IMM16("shlw", 1, 17) IMM16("shlw", 1, 31)
  IMM16("shrw", 0, 16) IMM16("shrw", 0, 17) IMM16("shrw", 0, 31)
  printf("summary: %d cases, %d mismatches with the SDM pseudocode (CF = last bit shifted out, result 0)\n",
         cases, mismatches);
  return mismatches != 0;
}
