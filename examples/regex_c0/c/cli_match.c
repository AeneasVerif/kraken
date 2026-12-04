#include "../../../LeanQbe/T/Frontend/C0/c0.h"
#include <stdio.h>
#include <stdlib.h>
#include "rxm.c0"
int main(void) {
  int nr, total = 0, bad = 0, ovf = 0;
  while (scanf("%d", &nr) == 1) {
    u64 cap = 1u << 14, hb = 15, tcap = 1u << 10, cb = 14, kcap = 1u << 10;
    u64 nw = 6 + 3 * (u64)nr;
    u64 *in = calloc(nw, 8);
    in[0] = nr; in[1] = cap; in[2] = hb; in[3] = tcap; in[4] = cb; in[5] = kcap;
    for (int i = 0; i < 3 * nr; i++) { unsigned long long v; scanf("%llu", &v); in[6 + i] = v; }
    int L; scanf("%d", &L);
    u64 *str = calloc(L + 1, 8);
    for (int i = 0; i < L; i++) { unsigned long long v; scanf("%llu", &v); str[i] = v; }
    int e; scanf("%d", &e);
    u64 need = 16 + 4*cap + (1ull<<hb) + 3*(1ull<<cb) + tcap + 3*kcap + (u64)nr;
    u64 *work = calloc(need, 8);
    u64 rc = rx_match(in, nw * 8, str, (u64)L * 8, work, need * 8);
    total++;
    if (rc == 3) ovf++;
    else if (rc != (u64)e) { bad++; if (bad <= 3) printf("MISMATCH case %d rc=%llu expected %d\n", total, (unsigned long long)rc, e); }
    free(in); free(str); free(work);
  }
  printf("cases %d mismatches %d overflow %d\n", total, bad, ovf);
  return bad != 0;
}
