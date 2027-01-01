// Tiny freestanding compiler-rt + weak ISR stubs for RV32EMC bare-metal SDK
#include <stdint.h>
#include <stddef.h>

void *memcpy(void *dst, const void *src, size_t n) {
  uint8_t *d = (uint8_t *)dst;
  const uint8_t *s = (const uint8_t *)src;
  for (size_t i = 0; i < n; i++) d[i] = s[i];
  return dst;
}

void *memset(void *dst, int c, size_t n) {
  uint8_t *d = (uint8_t *)dst;
  for (size_t i = 0; i < n; i++) d[i] = (uint8_t)c;
  return dst;
}

void *memmove(void *dst, const void *src, size_t n) {
  uint8_t *d = (uint8_t *)dst;
  const uint8_t *s = (const uint8_t *)src;
  if (d < s) {
    for (size_t i = 0; i < n; i++) d[i] = s[i];
  } else {
    for (size_t i = n; i > 0; i--) d[i - 1] = s[i - 1];
  }
  return dst;
}

int memcmp(const void *a, const void *b, size_t n) {
  const uint8_t *pa = (const uint8_t *)a;
  const uint8_t *pb = (const uint8_t *)b;
  for (size_t i = 0; i < n; i++) {
    if (pa[i] != pb[i]) return (int)pa[i] - (int)pb[i];
  }
  return 0;
}

uint64_t __ashldi3(uint64_t a, int b) {
  uint32_t lo = (uint32_t)a, hi = (uint32_t)(a >> 32);
  b &= 63;
  if (b == 0) return a;
  if (b >= 32) { hi = lo << (b - 32); lo = 0; }
  else { hi = (hi << b) | (lo >> (32 - b)); lo <<= b; }
  return ((uint64_t)hi << 32) | lo;
}

uint64_t __lshrdi3(uint64_t a, int b) {
  uint32_t lo = (uint32_t)a, hi = (uint32_t)(a >> 32);
  b &= 63;
  if (b == 0) return a;
  if (b >= 32) { lo = hi >> (b - 32); hi = 0; }
  else { lo = (lo >> b) | (hi << (32 - b)); hi >>= b; }
  return ((uint64_t)hi << 32) | lo;
}

int64_t __ashrdi3(int64_t a, int b) {
  uint32_t lo = (uint32_t)a;
  int32_t hi = (int32_t)(a >> 32);
  b &= 63;
  if (b == 0) return a;
  if (b >= 32) { lo = (uint32_t)(hi >> (b - 32)); hi = hi >> 31; }
  else { lo = (lo >> b) | ((uint32_t)hi << (32 - b)); hi >>= b; }
  return (int64_t)(((uint64_t)(uint32_t)hi << 32) | lo);
}

__attribute__((weak, naked)) void isr_timer_vec(void)   { __asm__ volatile("mret"); }
__attribute__((weak, naked)) void isr_uart_vec(void)    { __asm__ volatile("mret"); }
__attribute__((weak, naked)) void isr_fault_vec(void)   { __asm__ volatile("mret"); }
__attribute__((weak, naked)) void isr_sdtrig_vec(void)  { __asm__ volatile("mret"); }
__attribute__((weak, naked)) void isr_default_vec(void) { __asm__ volatile("mret"); }
