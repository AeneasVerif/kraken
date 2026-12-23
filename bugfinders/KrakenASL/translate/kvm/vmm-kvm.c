// KrakenASL kvm step: the virtual machine monitor for Linux (/dev/kvm on AArch64).
//
// Runs the bare-metal guest (guest.S) in a one-vCPU virtual machine with one RAM region and no
// devices, and writes the guest's output region to a file. The protocol (shared with vmm-hvf.c,
// the macOS counterpart) is in kvm.py: RAM at guest physical 0x40000000 (64 MiB), the image at
// its start, the input at +4 MiB, the output read back from +16 MiB; the guest starts at EL1 at
// the image's first byte and ends with PSCI SYSTEM_OFF.
//
//   cc -O2 -Wall -o vmm-kvm vmm-kvm.c
//   vmm-kvm GUEST.bin INPUT.bin OUTPUT.bin OUTSIZE TIMEOUT_S [CPU]
//
// CPU, if given, pins this process to that CPU before the vCPU is created (one run per core
// type). Exit status: 0 the guest powered off; 2 usage or set-up error; 3 timeout; 4 an
// unexpected exit. The output region is written in every case but 2. One line on standard
// output says what happened; details go to standard error.

#define _GNU_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <linux/kvm.h>
#include <sched.h>
#include <signal.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/ioctl.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <time.h>
#include <unistd.h>

#define RAM_BASE 0x40000000ULL
#define RAM_SIZE 0x04000000ULL
#define IMAGE_MAX 0x00400000ULL
#define INPUT_OFF 0x00400000ULL
#define INPUT_MAX 0x00C00000ULL
#define OUTPUT_OFF 0x01000000ULL
#define OUTPUT_MAX 0x03000000ULL
#define PSCI_SYSTEM_OFF 0x84000008ULL

// The core register ids (arch/arm64/include/uapi/asm/kvm.h: KVM_REG_ARM_CORE_REG).
#define CORE_REG(off) (KVM_REG_ARM64 | KVM_REG_SIZE_U64 | KVM_REG_ARM_CORE | ((off) / 4))
#define REG_X(n) CORE_REG(offsetof(struct kvm_regs, regs.regs[n]))
#define REG_PC CORE_REG(offsetof(struct kvm_regs, regs.pc))
#define REG_PSTATE CORE_REG(offsetof(struct kvm_regs, regs.pstate))

static volatile sig_atomic_t timed_out;
static struct kvm_run *volatile run;

static void on_alarm(int sig) {
  (void)sig;
  timed_out = 1;
  // (a signal that arrives just before KVM_RUN enters the guest would otherwise be missed)
  if (run) run->immediate_exit = 1;
}

static void die(const char *what) {
  fprintf(stderr, "vmm-kvm: %s: %s\n", what, strerror(errno));
  printf("vmm: error %s\n", what);
  exit(2);
}

static size_t load(const char *path, uint8_t *dst, size_t max) {
  int fd = open(path, O_RDONLY);
  if (fd < 0) die(path);
  struct stat st;
  if (fstat(fd, &st) < 0) die(path);
  if ((uint64_t)st.st_size > max) {
    fprintf(stderr, "vmm-kvm: %s: %lld bytes, more than %zu\n", path, (long long)st.st_size, max);
    printf("vmm: error %s too large\n", path);
    exit(2);
  }
  size_t done = 0;
  while (done < (size_t)st.st_size) {
    ssize_t n = read(fd, dst + done, (size_t)st.st_size - done);
    if (n <= 0) die(path);
    done += (size_t)n;
  }
  close(fd);
  return done;
}

static void save(const char *path, const uint8_t *src, size_t n) {
  FILE *f = fopen(path, "wb");
  if (!f || fwrite(src, 1, n, f) != n || fclose(f) != 0) {
    fprintf(stderr, "vmm-kvm: cannot write %s: %s\n", path, strerror(errno));
    printf("vmm: error writing %s\n", path);
    exit(2);
  }
}

static uint64_t get_reg(int vcpu, uint64_t id) {
  uint64_t v = 0;
  struct kvm_one_reg r = {.id = id, .addr = (uint64_t)(uintptr_t)&v};
  if (ioctl(vcpu, KVM_GET_ONE_REG, &r) < 0) return ~0ULL;
  return v;
}

static void set_reg(int vcpu, uint64_t id, uint64_t v) {
  struct kvm_one_reg r = {.id = id, .addr = (uint64_t)(uintptr_t)&v};
  if (ioctl(vcpu, KVM_SET_ONE_REG, &r) < 0) die("KVM_SET_ONE_REG");
}

int main(int argc, char **argv) {
  if (argc < 6 || argc > 7) {
    fprintf(stderr, "usage: %s GUEST.bin INPUT.bin OUTPUT.bin OUTSIZE TIMEOUT_S [CPU]\n", argv[0]);
    return 2;
  }
  const char *out_path = argv[3];
  char *end;
  unsigned long long outsize = strtoull(argv[4], &end, 0);
  if (*end || outsize == 0 || outsize > OUTPUT_MAX) {
    fprintf(stderr, "vmm-kvm: OUTSIZE must be 1 to 0x%llx\n", OUTPUT_MAX);
    return 2;
  }
  long timeout = strtol(argv[5], &end, 0);
  if (*end || timeout <= 0) {
    fprintf(stderr, "vmm-kvm: TIMEOUT_S must be positive\n");
    return 2;
  }
  if (argc == 7) {
    long cpu = strtol(argv[6], &end, 0);
    if (*end || cpu < 0 || cpu >= CPU_SETSIZE) {
      fprintf(stderr, "vmm-kvm: bad CPU %s\n", argv[6]);
      return 2;
    }
    cpu_set_t set;
    CPU_ZERO(&set);
    CPU_SET((int)cpu, &set);
    if (sched_setaffinity(0, sizeof set, &set) < 0) die("sched_setaffinity");
  }

  uint8_t *ram = mmap(NULL, RAM_SIZE, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
  if (ram == MAP_FAILED) die("mmap");
  load(argv[1], ram, IMAGE_MAX);
  load(argv[2], ram + INPUT_OFF, INPUT_MAX);

  int kvm = open("/dev/kvm", O_RDWR | O_CLOEXEC);
  if (kvm < 0) die("/dev/kvm");
  if (ioctl(kvm, KVM_GET_API_VERSION, 0) != KVM_API_VERSION) die("KVM_GET_API_VERSION");
  // The default IPA size (40 bits) holds the RAM; type 0 asks for it.
  int vm = ioctl(kvm, KVM_CREATE_VM, 0);
  if (vm < 0) die("KVM_CREATE_VM");
  struct kvm_userspace_memory_region region = {
      .slot = 0,
      .guest_phys_addr = RAM_BASE,
      .memory_size = RAM_SIZE,
      .userspace_addr = (uint64_t)(uintptr_t)ram,
  };
  if (ioctl(vm, KVM_SET_USER_MEMORY_REGION, &region) < 0) die("KVM_SET_USER_MEMORY_REGION");
  int vcpu = ioctl(vm, KVM_CREATE_VCPU, 0);
  if (vcpu < 0) die("KVM_CREATE_VCPU");
  struct kvm_vcpu_init init;
  if (ioctl(vm, KVM_ARM_PREFERRED_TARGET, &init) < 0) die("KVM_ARM_PREFERRED_TARGET");
  init.features[0] |= 1u << KVM_ARM_VCPU_PSCI_0_2;
  if (ioctl(vcpu, KVM_ARM_VCPU_INIT, &init) < 0) die("KVM_ARM_VCPU_INIT");
  int mmap_size = ioctl(kvm, KVM_GET_VCPU_MMAP_SIZE, 0);
  if (mmap_size < (int)sizeof(struct kvm_run)) die("KVM_GET_VCPU_MMAP_SIZE");
  void *rp = mmap(NULL, (size_t)mmap_size, PROT_READ | PROT_WRITE, MAP_SHARED, vcpu, 0);
  if (rp == MAP_FAILED) die("mmap kvm_run");
  run = rp;
  // Reset state is EL1h with DAIF masked and the MMU off; set it anyway, and the PC.
  set_reg(vcpu, REG_PSTATE, 0x3c5);
  set_reg(vcpu, REG_PC, RAM_BASE);

  struct sigaction sa;
  memset(&sa, 0, sizeof sa);
  sa.sa_handler = on_alarm;  // no SA_RESTART: KVM_RUN returns EINTR
  sigemptyset(&sa.sa_mask);
  if (sigaction(SIGALRM, &sa, NULL) < 0) die("sigaction");
  struct timespec t0, t1;
  clock_gettime(CLOCK_MONOTONIC, &t0);
  alarm((unsigned)timeout);

  int status = 4;
  char what[256] = "";
  for (;;) {
    if (timed_out) {
      status = 3;
      snprintf(what, sizeof what, "after %ld s, pc 0x%llx", timeout,
               (unsigned long long)get_reg(vcpu, REG_PC));
      break;
    }
    int r = ioctl(vcpu, KVM_RUN, 0);
    if (r < 0) {
      if (errno == EINTR || errno == EAGAIN) continue;
      snprintf(what, sizeof what, "KVM_RUN failed: %s", strerror(errno));
      break;
    }
    if (run->exit_reason == KVM_EXIT_SYSTEM_EVENT &&
        run->system_event.type == KVM_SYSTEM_EVENT_SHUTDOWN) {
      status = 0;
      break;
    }
    if (run->exit_reason == KVM_EXIT_INTR) continue;
    unsigned long long pc = (unsigned long long)get_reg(vcpu, REG_PC);
    unsigned long long x0 = (unsigned long long)get_reg(vcpu, REG_X(0));
    if (run->exit_reason == KVM_EXIT_MMIO)
      snprintf(what, sizeof what, "MMIO %s at 0x%llx (%u bytes), pc 0x%llx",
               run->mmio.is_write ? "write" : "read", (unsigned long long)run->mmio.phys_addr,
               run->mmio.len, pc);
    else if (run->exit_reason == KVM_EXIT_SYSTEM_EVENT)
      snprintf(what, sizeof what, "system event %u, pc 0x%llx x0 0x%llx",
               run->system_event.type, pc, x0);
    else if (run->exit_reason == KVM_EXIT_FAIL_ENTRY)
      snprintf(what, sizeof what, "entry failed, reason 0x%llx",
               (unsigned long long)run->fail_entry.hardware_entry_failure_reason);
    else
      snprintf(what, sizeof what, "exit reason %u, pc 0x%llx x0 0x%llx", run->exit_reason, pc, x0);
    break;
  }
  alarm(0);
  clock_gettime(CLOCK_MONOTONIC, &t1);
  save(out_path, ram + OUTPUT_OFF, (size_t)outsize);
  double secs = (double)(t1.tv_sec - t0.tv_sec) + (double)(t1.tv_nsec - t0.tv_nsec) / 1e9;
  if (status == 0) {
    printf("vmm: ok %.2f s\n", secs);
  } else {
    fprintf(stderr, "vmm-kvm: %s\n", what);
    printf("vmm: %s %s\n", status == 3 ? "timeout" : "unexpected", what);
  }
  return status;
}
