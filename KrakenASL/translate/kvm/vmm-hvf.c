/*
 * vmm-hvf.c - minimal macOS (Apple silicon) VMM for the KrakenASL
 * hardware-session "kvm" step, using Hypervisor.framework.
 *
 * It is the macOS counterpart of vmm-kvm.c and implements the same
 * guest/VMM protocol (see guest.S and kvm.py):
 *
 *   vmm-hvf GUEST.bin INPUT.bin OUTPUT.bin OUTSIZE TIMEOUT_S [CPU]
 *
 *   - one RAM region: guest physical 0x40000000, 64 MiB, RWX, zero-filled;
 *     no devices, no GIC, no timer, one vCPU;
 *   - GUEST.bin loaded at 0x40000000 (max 0x00400000 bytes),
 *     INPUT.bin loaded at 0x40400000 (max 0x00C00000 bytes);
 *   - entry: PC = 0x40000000, PSTATE = 0x3c5 (EL1h, DAIF masked),
 *     MMU and caches off, general-purpose registers 0;
 *   - the guest finishes with `hvc #0` and x0 = 0x84000008
 *     (PSCI SYSTEM_OFF);
 *   - guest memory [0x41000000, 0x41000000 + OUTSIZE) is ALWAYS written
 *     to OUTPUT.bin once the vCPU has run (ok, timeout and unexpected),
 *     OUTSIZE <= 0x03000000. The VMM never interprets its contents.
 *
 * Exit status: 0 the guest did SYSTEM_OFF; 2 usage or setup error
 * (hypervisor unavailable, file too big, ...); 3 timeout; 4 unexpected
 * exit. Exactly one line goes to stdout:
 *   vmm: ok <secs> s | vmm: timeout <details> | vmm: unexpected <details>
 * (usage and set-up errors print `vmm: error <what>` and write no
 * OUTPUT.bin). Diagnostics go to stderr.
 *
 * CPU is accepted for command-line compatibility with vmm-kvm.c and
 * ignored: macOS has no API to pin a thread to a core (type).
 *
 * Build (on the macOS host, with the Xcode command-line tools):
 *   clang -O2 -Wall -Wextra -o vmm-hvf vmm-hvf.c -framework Hypervisor
 *   codesign -s - --entitlements ent.plist -f vmm-hvf
 * where ent.plist (written by the session script) sets the boolean
 * entitlement com.apple.security.hypervisor to true. Without it,
 * hv_vm_create fails with HV_DENIED.
 *
 * It must run directly on the macOS host (macOS 13 or later, Apple
 * M1-M3), not inside a Linux or macOS VM: nested virtualization is not
 * available there.
 *
 * Note on HVC exits: HVC is trapped like an exception whose preferred
 * return address is the instruction after the HVC, and Hypervisor.framework
 * reports HV_REG_PC already advanced past it (QEMU's hvf backend relies on
 * this and does not advance the PC for HVC, whereas it does for trapped
 * SMC, which reports the PC of the SMC itself). This VMM never resumes
 * after an HVC (SYSTEM_OFF ends the run; any other HVC is unexpected), so
 * it does not depend on this.
 */

#include <Hypervisor/Hypervisor.h>

#include <errno.h>
#include <inttypes.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <time.h>

#define RAM_BASE UINT64_C(0x40000000)
#define RAM_SIZE UINT64_C(0x04000000)
#define GUEST_OFF UINT64_C(0x00000000)
#define GUEST_MAX UINT64_C(0x00400000)
#define INPUT_OFF UINT64_C(0x00400000)
#define INPUT_MAX UINT64_C(0x00C00000)
#define OUTPUT_OFF UINT64_C(0x01000000)
#define OUTPUT_MAX UINT64_C(0x03000000)
#define ENTRY_CPSR UINT64_C(0x3c5)
#define PSCI_SYSTEM_OFF UINT64_C(0x84000008)
#define EC_HVC64 0x16u

#define EXIT_OK 0
#define EXIT_SETUP 2
#define EXIT_TIMEOUT 3
#define EXIT_UNEXPECTED 4

static uint8_t *g_mem;
static const char *g_output_path;
static uint64_t g_outsize;

static hv_vcpu_t g_vcpu;
static unsigned g_timeout_s;
static atomic_bool g_timed_out;
static struct timespec g_t0;

static double elapsed_s(void) {
  struct timespec t1;
  clock_gettime(CLOCK_MONOTONIC, &t1);
  return (double)(t1.tv_sec - g_t0.tv_sec) +
         (double)(t1.tv_nsec - g_t0.tv_nsec) / 1e9;
}

static const char *hv_strerror(hv_return_t r) {
  switch ((uint32_t)r) {
  case 0x00000000u: return "HV_SUCCESS";
  case 0xfae94001u: return "HV_ERROR";
  case 0xfae94002u: return "HV_BUSY";
  case 0xfae94003u: return "HV_BAD_ARGUMENT";
  case 0xfae94004u: return "HV_ILLEGAL_GUEST_STATE";
  case 0xfae94005u: return "HV_NO_RESOURCES";
  case 0xfae94006u: return "HV_NO_DEVICE";
  case 0xfae94007u: return "HV_DENIED";
  case 0xfae9400fu: return "HV_UNSUPPORTED";
  default: return "unknown hv_return_t";
  }
}

/* Reports a failed Hypervisor.framework call; returns true on failure. */
static bool hv_failed(hv_return_t r, const char *what) {
  if (r == HV_SUCCESS)
    return false;
  fprintf(stderr, "vmm-hvf: %s failed: %s (0x%08x)\n", what, hv_strerror(r),
          (unsigned)r);
  if ((uint32_t)r == 0xfae94007u)
    fprintf(stderr, "vmm-hvf: is the binary codesigned with the "
                    "com.apple.security.hypervisor entitlement, and running "
                    "on the macOS host (not in a VM)?\n");
  return true;
}

static void usage(void) {
  fprintf(stderr,
          "usage: vmm-hvf GUEST.bin INPUT.bin OUTPUT.bin OUTSIZE TIMEOUT_S "
          "[CPU]\n");
}

static bool parse_u64(const char *s, uint64_t *out) {
  char *end;
  errno = 0;
  if (s[0] == '-' || s[0] == '\0')
    return false;
  unsigned long long v = strtoull(s, &end, 0);
  if (errno != 0 || *end != '\0')
    return false;
  *out = (uint64_t)v;
  return true;
}

/* Loads a whole file at g_mem + off; fails if it exceeds max bytes. */
static bool load_file(const char *path, uint64_t off, uint64_t max) {
  FILE *f = fopen(path, "rb");
  if (f == NULL) {
    fprintf(stderr, "vmm-hvf: cannot open %s: %s\n", path, strerror(errno));
    return false;
  }
  size_t n = fread(g_mem + off, 1, (size_t)max, f);
  if (ferror(f)) {
    fprintf(stderr, "vmm-hvf: cannot read %s: %s\n", path, strerror(errno));
    fclose(f);
    return false;
  }
  int extra = fgetc(f);
  fclose(f);
  if (extra != EOF) {
    fprintf(stderr, "vmm-hvf: %s is larger than 0x%" PRIx64 " bytes\n", path,
            max);
    return false;
  }
  fprintf(stderr, "vmm-hvf: loaded %s (%zu bytes) at 0x%" PRIx64 "\n", path,
          n, RAM_BASE + off);
  return true;
}

/* Writes the output window; returns false (after a message) on failure. */
static bool write_output(void) {
  FILE *f = fopen(g_output_path, "wb");
  if (f == NULL) {
    fprintf(stderr, "vmm-hvf: cannot create %s: %s\n", g_output_path,
            strerror(errno));
    return false;
  }
  size_t n = fwrite(g_mem + OUTPUT_OFF, 1, (size_t)g_outsize, f);
  bool ok = n == (size_t)g_outsize;
  if (fclose(f) != 0)
    ok = false;
  if (!ok)
    fprintf(stderr, "vmm-hvf: cannot write %s\n", g_output_path);
  return ok;
}

/* Writes OUTPUT.bin, prints the stdout line and returns the exit status
   (2 if OUTPUT.bin cannot be written, as in vmm-kvm.c). */
static int finish(int status, const char *word, const char *details) {
  if (!write_output()) {
    printf("vmm: error writing %s\n", g_output_path);
    fflush(stdout);
    return EXIT_SETUP;
  }
  printf("vmm: %s %s\n", word, details);
  fflush(stdout);
  return status;
}

static void *timeout_thread(void *arg) {
  (void)arg;
  struct timespec ts = {.tv_sec = (time_t)g_timeout_s, .tv_nsec = 0};
  while (nanosleep(&ts, &ts) != 0 && errno == EINTR) {
  }
  atomic_store(&g_timed_out, true);
  hv_return_t r = hv_vcpus_exit(&g_vcpu, 1);
  if (r != HV_SUCCESS)
    hv_failed(r, "hv_vcpus_exit");
  return NULL;
}

static uint64_t get_reg(hv_reg_t reg) {
  uint64_t v = 0;
  hv_return_t r = hv_vcpu_get_reg(g_vcpu, reg, &v);
  if (r != HV_SUCCESS)
    hv_failed(r, "hv_vcpu_get_reg");
  return v;
}

int main(int argc, char **argv) {
  if (argc != 6 && argc != 7) {
    usage();
    printf("vmm: error usage\n");
    return EXIT_SETUP;
  }
  const char *guest_path = argv[1];
  const char *input_path = argv[2];
  g_output_path = argv[3];
  uint64_t timeout = 0;
  if (!parse_u64(argv[4], &g_outsize) || g_outsize == 0 ||
      g_outsize > OUTPUT_MAX) {
    fprintf(stderr, "vmm-hvf: OUTSIZE must be 1 to 0x%" PRIx64 "\n",
            OUTPUT_MAX);
    printf("vmm: error bad OUTSIZE\n");
    return EXIT_SETUP;
  }
  if (!parse_u64(argv[5], &timeout) || timeout == 0 || timeout > 86400) {
    fprintf(stderr, "vmm-hvf: TIMEOUT_S must be a number in 1..86400\n");
    printf("vmm: error bad TIMEOUT_S\n");
    return EXIT_SETUP;
  }
  g_timeout_s = (unsigned)timeout;
  if (argc == 7)
    fprintf(stderr, "vmm-hvf: note: CPU argument '%s' ignored (macOS has no "
                    "CPU affinity API)\n", argv[6]);

  /* Fresh anonymous mapping: page-aligned (16 KiB pages) and zero-filled. */
  void *m = mmap(NULL, (size_t)RAM_SIZE, PROT_READ | PROT_WRITE,
                 MAP_PRIVATE | MAP_ANON, -1, 0);
  if (m == MAP_FAILED) {
    fprintf(stderr, "vmm-hvf: mmap of guest RAM failed: %s\n",
            strerror(errno));
    printf("vmm: error mmap failed\n");
    return EXIT_SETUP;
  }
  g_mem = m;
  if (!load_file(guest_path, GUEST_OFF, GUEST_MAX) ||
      !load_file(input_path, INPUT_OFF, INPUT_MAX)) {
    printf("vmm: error cannot load guest or input\n");
    return EXIT_SETUP;
  }

  if (hv_failed(hv_vm_create(NULL), "hv_vm_create")) {
    printf("vmm: error hypervisor unavailable\n");
    return EXIT_SETUP;
  }
  if (hv_failed(hv_vm_map(g_mem, RAM_BASE, (size_t)RAM_SIZE,
                          HV_MEMORY_READ | HV_MEMORY_WRITE | HV_MEMORY_EXEC),
                "hv_vm_map")) {
    printf("vmm: error cannot map guest RAM\n");
    return EXIT_SETUP;
  }

  /* The vCPU belongs to the thread that creates it; run it on this one. */
  hv_vcpu_exit_t *ex = NULL;
  if (hv_failed(hv_vcpu_create(&g_vcpu, &ex, NULL), "hv_vcpu_create")) {
    printf("vmm: error cannot create vCPU\n");
    return EXIT_SETUP;
  }
  if (hv_failed(hv_vcpu_set_reg(g_vcpu, HV_REG_PC, RAM_BASE),
                "hv_vcpu_set_reg(PC)") ||
      hv_failed(hv_vcpu_set_reg(g_vcpu, HV_REG_CPSR, ENTRY_CPSR),
                "hv_vcpu_set_reg(CPSR)")) {
    printf("vmm: error cannot set entry state\n");
    return EXIT_SETUP;
  }

  pthread_t timer;
  int perr = pthread_create(&timer, NULL, timeout_thread, NULL);
  if (perr != 0) {
    fprintf(stderr, "vmm-hvf: pthread_create failed: %s\n", strerror(perr));
    printf("vmm: error cannot start timer\n");
    return EXIT_SETUP;
  }
  pthread_detach(timer);
  clock_gettime(CLOCK_MONOTONIC, &g_t0);

  char details[256];
  for (;;) {
    hv_return_t r = hv_vcpu_run(g_vcpu);
    if (r != HV_SUCCESS) {
      hv_failed(r, "hv_vcpu_run");
      snprintf(details, sizeof details, "hv_vcpu_run %s",
               hv_strerror(r));
      return finish(EXIT_UNEXPECTED, "unexpected", details);
    }
    switch (ex->reason) {
    case HV_EXIT_REASON_EXCEPTION: {
      uint64_t esr = ex->exception.syndrome;
      unsigned ec = (unsigned)((esr >> 26) & 0x3f);
      uint64_t x0 = get_reg(HV_REG_X0);
      uint64_t pc = get_reg(HV_REG_PC);
      if (ec == EC_HVC64 && x0 == PSCI_SYSTEM_OFF) {
        fprintf(stderr, "vmm-hvf: system off at pc=0x%" PRIx64 "\n", pc);
        snprintf(details, sizeof details, "%.2f s", elapsed_s());
        return finish(EXIT_OK, "ok", details);
      }
      fprintf(stderr,
              "vmm-hvf: unexpected exception exit: EC=0x%02x ESR=0x%" PRIx64
              " PC=0x%" PRIx64 " x0=0x%" PRIx64 " VA=0x%" PRIx64
              " IPA=0x%" PRIx64 "\n",
              ec, esr, pc, x0, ex->exception.virtual_address,
              ex->exception.physical_address);
      snprintf(details, sizeof details,
               "exception ec=0x%02x esr=0x%" PRIx64 " pc=0x%" PRIx64
               " x0=0x%" PRIx64,
               ec, esr, pc, x0);
      return finish(EXIT_UNEXPECTED, "unexpected", details);
    }
    case HV_EXIT_REASON_VTIMER_ACTIVATED:
      /* The guest uses no timer; unmask and carry on. */
      if (hv_failed(hv_vcpu_set_vtimer_mask(g_vcpu, false),
                    "hv_vcpu_set_vtimer_mask"))
        return finish(EXIT_UNEXPECTED, "unexpected", "vtimer unmask failed");
      continue;
    case HV_EXIT_REASON_CANCELED:
      if (atomic_load(&g_timed_out)) {
        snprintf(details, sizeof details, "after %u s, pc 0x%" PRIx64,
                 g_timeout_s, get_reg(HV_REG_PC));
        fprintf(stderr, "vmm-hvf: timeout %s\n", details);
        return finish(EXIT_TIMEOUT, "timeout", details);
      }
      fprintf(stderr, "vmm-hvf: vCPU canceled without a timeout\n");
      return finish(EXIT_UNEXPECTED, "unexpected", "canceled");
    default:
      fprintf(stderr, "vmm-hvf: unexpected exit reason %u, pc=0x%" PRIx64
                      "\n", (unsigned)ex->reason, get_reg(HV_REG_PC));
      snprintf(details, sizeof details, "exit-reason %u",
               (unsigned)ex->reason);
      return finish(EXIT_UNEXPECTED, "unexpected", details);
    }
  }
}
