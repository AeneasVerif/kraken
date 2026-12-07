/*
 * Persistent x86-64 host runner for differential WebAssembly spec testing.
 * Reads line commands on stdin:
 *   LOAD <so_path> <has_mem> <init_pages> <cap_pages> [<aux_bytes>]
 *   CALL <fn_name> <fuel> <a0> <a1> <a2> <a3>
 *   READ_MEM <offset> <len>
 *   WRITE_MEM <offset> <hex_bytes>
 *   WRITE_AUX <offset> <hex_bytes>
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
  uint64_t aux_base;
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
static uint8_t *g_aux = NULL;
static size_t g_aux_cap = 0;
static WasmVmCtx g_vm = {0, 0, 0, 0};

static void free_instance(void) {
  if (g_so) {
    dlclose(g_so);
    g_so = NULL;
  }
  free(g_wmem);
  g_wmem = NULL;
  g_alloc_cap = 0;
  free(g_aux);
  g_aux = NULL;
  g_aux_cap = 0;
  memset(&g_vm, 0, sizeof(g_vm));
}

static int hex_nibble(char c) {
  if (c >= '0' && c <= '9') return c - '0';
  if (c >= 'a' && c <= 'f') return 10 + (c - 'a');
  if (c >= 'A' && c <= 'F') return 10 + (c - 'A');
  return -1;
}

static void handle_write_cmd(uint8_t *buf, size_t cap, const char *args, const char *tag) {
  if (!buf) {
    printf("ERR %s\n", tag);
    fflush(stdout);
    return;
  }
  char *endptr = NULL;
  unsigned long long off = strtoull(args, &endptr, 10);
  if (endptr == args || (*endptr != ' ' && *endptr != '\t')) {
    printf("ERR %s\n", tag);
    fflush(stdout);
    return;
  }
  while (*endptr == ' ' || *endptr == '\t') {
    endptr++;
  }
  size_t hlen = strlen(endptr);
  if ((hlen % 2) != 0 || off > cap || (hlen / 2) > cap - (size_t)off) {
    printf("ERR %s_OOB\n", tag);
    fflush(stdout);
    return;
  }
  for (size_t i = 0; i < hlen / 2; i++) {
    int hi = hex_nibble(endptr[2 * i]);
    int lo = hex_nibble(endptr[2 * i + 1]);
    if (hi < 0 || lo < 0) {
      printf("ERR %s_HEX\n", tag);
      fflush(stdout);
      return;
    }
    buf[(size_t)off + i] = (uint8_t)((hi << 4) | lo);
  }
  printf("OK\n");
  fflush(stdout);
}

int main(void) {
  char line[65536];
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
      unsigned long long init_pages = 0, cap_pages = 0, aux_bytes = 0;
      int nparsed = sscanf(line + 5, "%4095s %u %llu %llu %llu", so_path, &has_mem,
                           &init_pages, &cap_pages, &aux_bytes);
      if (nparsed < 4) {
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
      if (aux_bytes > 0) {
        g_aux = (uint8_t *)calloc(1, (size_t)aux_bytes);
        if (!g_aux) {
          free_instance();
          printf("ERR OOM\n");
          fflush(stdout);
          continue;
        }
        g_aux_cap = (size_t)aux_bytes;
        g_vm.aux_base = (uint64_t)(uintptr_t)g_aux;
      } else {
        g_vm.aux_base = 0;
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
      handle_write_cmd(g_wmem, g_alloc_cap, line + 10, "WRITE_MEM");
    } else if (strncmp(line, "WRITE_AUX ", 10) == 0) {
      handle_write_cmd(g_aux, g_aux_cap, line + 10, "WRITE_AUX");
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
