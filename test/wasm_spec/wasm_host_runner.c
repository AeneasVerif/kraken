/*
 * Persistent x86-64 host runner for differential WebAssembly spec testing.
 * Reads line commands on stdin:
 *   LOAD <so_path> <has_mem> <init_pages> <cap_pages>
 *   CALL <fn_name> <fuel> <a0> <a1> <a2> <a3>
 *   READ_MEM <offset> <len>
 *   WRITE_MEM <offset> <hex_bytes>
 *   FREE
 */
#define _POSIX_C_SOURCE 200809L
#include <dlfcn.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct {
  uint64_t mem_base;
  uint64_t mem_len;
  uint64_t mem_cap;
} WasmVmCtx;

typedef struct {
  uint64_t status;
  uint64_t rem_fuel;
  uint64_t res0;
  uint64_t res1;
} WasmCallResult;

extern void wasm_trampoline(void *fn_ptr, const uint64_t *in_args6, WasmCallResult *out);

static void *g_so = NULL;
static uint8_t *g_wmem = NULL;
static size_t g_alloc_cap = 0;
static WasmVmCtx g_vm = {0, 0, 0};

static void free_instance(void) {
  if (g_so) {
    dlclose(g_so);
    g_so = NULL;
  }
  free(g_wmem);
  g_wmem = NULL;
  g_alloc_cap = 0;
  memset(&g_vm, 0, sizeof(g_vm));
}

static int hex_nibble(char c) {
  if (c >= '0' && c <= '9') return c - '0';
  if (c >= 'a' && c <= 'f') return 10 + (c - 'a');
  if (c >= 'A' && c <= 'F') return 10 + (c - 'A');
  return -1;
}

int main(void) {
  char line[16384];
  while (fgets(line, sizeof(line), stdin) != NULL) {
    size_t len = strlen(line);
    while (len > 0 && (line[len - 1] == '\n' || line[len - 1] == '\r')) {
      line[--len] = '\0';
    }
    if (len == 0) continue;

    if (strncmp(line, "LOAD ", 5) == 0) {
      free_instance();
      char so_path[4096];
      unsigned has_mem = 0;
      unsigned long long init_pages = 0, cap_pages = 0;
      if (sscanf(line + 5, "%4095s %u %llu %llu", so_path, &has_mem,
                 &init_pages, &cap_pages) != 4) {
        printf("ERR BAD_LOAD_CMD\n");
        fflush(stdout);
        continue;
      }
      g_so = dlopen(so_path, RTLD_NOW | RTLD_LOCAL);
      if (!g_so) {
        printf("ERR DLOPEN %s\n", dlerror());
        fflush(stdout);
        continue;
      }
      if (has_mem) {
        size_t alloc_bytes = (size_t)(cap_pages * 65536ULL);
        if (alloc_bytes < 4096) alloc_bytes = 4096;
        g_wmem = (uint8_t *)calloc(1, alloc_bytes);
        if (!g_wmem) {
          free_instance();
          printf("ERR OOM\n");
          fflush(stdout);
          continue;
        }
        g_alloc_cap = alloc_bytes;
        g_vm.mem_base = (uint64_t)(uintptr_t)g_wmem;
        g_vm.mem_len = (uint64_t)init_pages * 65536ULL;
        g_vm.mem_cap = (uint64_t)cap_pages * 65536ULL;
      } else {
        g_vm.mem_base = 0;
        g_vm.mem_len = 0;
        g_vm.mem_cap = 0;
      }
      printf("OK\n");
      fflush(stdout);
    } else if (strncmp(line, "CALL ", 5) == 0) {
      if (!g_so) {
        printf("ERR NO_MODULE\n");
        fflush(stdout);
        continue;
      }
      char fn_name[4096];
      unsigned long long fuel = 0, a0 = 0, a1 = 0, a2 = 0, a3 = 0;
      if (sscanf(line + 5, "%4095s %llu %llu %llu %llu %llu",
                 fn_name, &fuel, &a0, &a1, &a2, &a3) != 6) {
        printf("ERR BAD_CALL_CMD\n");
        fflush(stdout);
        continue;
      }
      dlerror();
      void *fn = dlsym(g_so, fn_name);
      if (!fn) {
        printf("ERR DLSYM %s\n", fn_name);
        fflush(stdout);
        continue;
      }
      uint64_t args6[6] = {
        (uint64_t)(uintptr_t)&g_vm,
        (uint64_t)fuel,
        (uint64_t)a0,
        (uint64_t)a1,
        (uint64_t)a2,
        (uint64_t)a3
      };
      WasmCallResult res = {0, 0, 0, 0};
      wasm_trampoline(fn, args6, &res);
      printf("OK %llu %llu %llu %llu %llu\n",
             (unsigned long long)res.status,
             (unsigned long long)res.rem_fuel,
             (unsigned long long)res.res0,
             (unsigned long long)res.res1,
             (unsigned long long)g_vm.mem_len);
      fflush(stdout);
    } else if (strncmp(line, "READ_MEM ", 9) == 0) {
      unsigned long long off = 0, n = 0;
      if (!g_wmem || sscanf(line + 9, "%llu %llu", &off, &n) != 2) {
        printf("ERR READ_MEM\n");
        fflush(stdout);
        continue;
      }
      if (off > g_alloc_cap || n > g_alloc_cap - off) {
        printf("ERR READ_MEM_OOB\n");
        fflush(stdout);
        continue;
      }
      printf("OK ");
      for (unsigned long long i = 0; i < n; i++) {
        printf("%02x", g_wmem[off + i]);
      }
      printf("\n");
      fflush(stdout);
    } else if (strncmp(line, "WRITE_MEM ", 10) == 0) {
      unsigned long long off = 0;
      char hexbuf[8192];
      if (!g_wmem || sscanf(line + 10, "%llu %8191s", &off, hexbuf) != 2) {
        printf("ERR WRITE_MEM\n");
        fflush(stdout);
        continue;
      }
      size_t hlen = strlen(hexbuf);
      if ((hlen % 2) != 0 || off > g_alloc_cap || (hlen / 2) > g_alloc_cap - off) {
        printf("ERR WRITE_MEM_OOB\n");
        fflush(stdout);
        continue;
      }
      int bad = 0;
      for (size_t i = 0; i < hlen / 2; i++) {
        int hi = hex_nibble(hexbuf[2 * i]);
        int lo = hex_nibble(hexbuf[2 * i + 1]);
        if (hi < 0 || lo < 0) { bad = 1; break; }
        g_wmem[off + i] = (uint8_t)((hi << 4) | lo);
      }
      printf(bad ? "ERR WRITE_MEM_HEX\n" : "OK\n");
      fflush(stdout);
    } else if (strcmp(line, "FREE") == 0) {
      free_instance();
      printf("OK\n");
      fflush(stdout);
    } else {
      printf("ERR UNKNOWN_CMD\n");
      fflush(stdout);
    }
  }
  free_instance();
  return 0;
}
