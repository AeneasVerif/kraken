#ifndef TIER1_GPU_NUMOPT_GPU_ABI_H
#define TIER1_GPU_NUMOPT_GPU_ABI_H

/*
 * numopt_gpu_abi.h - Portable Zero-TCB Vulkan Compute Stage-1 GPU ABI for
 * Verified NumOpt (AMD RDNA 3.5 gfx1150/gfx1151 & RDNA 4 gfx120x mobile APUs).
 *
 * Zero-TCB Invariant:
 *   - All GPU code is strictly untrusted Stage-1 proposal generation.
 *   - Every (beta_prop, theta_prop) produced here MUST be passed to the
 *     machine-checked CPU Stage-2 verified solver (`bwen_verified_solver.h` /
 *     `bwenVerifiedSolverProc` with `warm_start = 2u`) for certified interval
 *     verification and fail-closed rollback.
 *   - Zero build-time Vulkan SDK or GPU driver header dependencies.
 */

#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

/* Dispatch architecture selection codes */
#define NUMOPT_GPU_ARCH_CPU_ONLY  0u /* Small problem or no suitable GPU */
#define NUMOPT_GPU_ARCH_A_HYBRID  1u /* Single-problem Hybrid Celer (np >= 2M) */
#define NUMOPT_GPU_ARCH_B1_WMMA   2u /* Batched K>=32 WMMA path (np >= 500k) */
#define NUMOPT_GPU_ARCH_B3_SPARSE 3u /* Sparse BWN2 SELL-32-sigma (nnz >= 2M) */

/* Auto-dispatch crossover thresholds (Strix Halo / Strix Point / RDNA 4) */
#define NUMOPT_GPU_SINGLE_NP_MIN  2000000ULL /* 2M entries for single solve */
#define NUMOPT_GPU_BATCH_NP_MIN    500000ULL /* 500k entries for K >= 32 path */
#define NUMOPT_GPU_BATCH_K_MIN         32u   /* Min batch width for WMMA B1 */
#define NUMOPT_GPU_SPARSE_NNZ_MIN 2000000ULL /* 2M nnz for SELL-32-sigma B3 */

/* Flag bits for NumOptGpuCfg.flags */
#define NUMOPT_GPU_FLAG_FORCE_CPU       (1u << 0)
#define NUMOPT_GPU_FLAG_FORCE_GPU       (1u << 1)
#define NUMOPT_GPU_FLAG_PREFER_FP16     (1u << 2)
#define NUMOPT_GPU_FLAG_ENABLE_SCREEN   (1u << 3)
#define NUMOPT_GPU_FLAG_ALLOW_EXTERNAL  (1u << 4)

/* Wave32 slice width & default sorting window for SELL-32-sigma */
#define NUMOPT_SELL32_SLICE_W     32u
#define NUMOPT_SELL32_DEFAULT_SIGMA 512u

/* Runtime-probed Vulkan GPU capabilities (0-initialized when unavailable) */
typedef struct NumOptGpuCaps {
  uint32_t vulkan_available;      /* 1 iff libvulkan.so.1 loaded & GPU found */
  uint32_t is_amd_rdna;           /* 1 iff vendorID == 0x1002 & Wave32 GPU */
  uint32_t has_uma_coherent;      /* 1 iff DEVICE_LOCAL|HOST_VISIBLE|COHERENT */
  uint32_t has_coop_matrix;       /* 1 iff VK_KHR_cooperative_matrix */
  uint32_t has_bfloat16;          /* 1 iff VK_KHR_shader_bfloat16 */
  uint32_t has_ext_mem_host;      /* 1 iff VK_EXT_external_memory_host */
  uint32_t vendor_id;             /* PCI vendor ID (0x1002 = AMD) */
  uint32_t device_id;             /* PCI device ID */
  uint32_t subgroup_size;         /* Wave size (32 on RDNA 3.5 / RDNA 4) */
  uint32_t compute_queue_family;  /* Selected Vulkan compute queue family */
  uint64_t uma_heap_bytes;        /* Largest coherent UMA heap size in bytes */
  uint64_t lds_max_bytes;         /* maxComputeSharedMemorySize */
  char     device_name[256];      /* VkPhysicalDeviceProperties.deviceName */
} NumOptGpuCaps;

/* Stage-1 GPU solver configuration */
typedef struct NumOptGpuCfg {
  double   tol;                   /* Target duality gap (default 1e-10) */
  uint64_t max_outer_epochs;      /* Max Stage-1 outer epochs (0 => 200) */
  uint32_t ws_topk;               /* Top-K working-set budget (0 => 256) */
  uint32_t batch_k;               /* Batch size K (1 for single, >=32 path) */
  uint32_t flags;                 /* Bitmask of NUMOPT_GPU_FLAG_* */
  uint32_t reserved;              /* Must be 0 */
} NumOptGpuCfg;

/*
 * SELL-32-sigma (Sliced ELLPACK with C=32 Wave32 slices and window sigma)
 * sparse matrix layout for column-major BWN2 matrices X in R^{n x p}.
 *
 * Columns [0..p) are partitioned into windows of size `sigma`, sorted in
 * descending order of column nnz within each window, and grouped into
 * `num_slices = (p + 31) / 32` Wave32 slices. Within slice `s`, each row
 * `k in [0, slice_len[s])` stores 32 contiguous entries across the 32 lanes:
 *   idx = slice_ptr[s] + k * 32 + lane
 * giving 100% coalesced 128-byte Wave32 transactions on RDNA 3.5 / RDNA 4.
 */
typedef struct NumOptSell32 {
  uint32_t  n;           /* Number of rows */
  uint32_t  p;           /* Number of columns */
  uint32_t  sigma;       /* Sorting window size (e.g. 512, multiple of 32) */
  uint32_t  num_slices;  /* ceil(p / 32) */
  uint64_t  total_slots; /* Total padded entries (multiple of 32) */
  uint32_t *col_perm;    /* [p] sorted_col -> orig_col */
  uint32_t *col_inv_perm;/* [p] orig_col -> sorted_col */
  uint32_t *slice_ptr;   /* [num_slices + 1] slot offset of each slice */
  uint32_t *slice_len;   /* [num_slices] max nnz in each 32-col slice */
  uint32_t *row_idx;     /* [total_slots] row index (0 for padding slots) */
  double   *val_f64;     /* [total_slots] exact f64 values (0.0 for pad) */
  float    *val_f32;     /* [total_slots] f32 shadow values (0.0f for pad) */
} NumOptSell32;

/*
 * Probe Vulkan compute capabilities via runtime `dlopen("libvulkan.so.1")`.
 * Never fails hard: if libvulkan is missing or no Vulkan GPU is present,
 * zeroes `*out_caps` and returns 0. Returns 1 iff a usable Vulkan compute
 * device was found.
 */
int numopt_gpu_probe_caps(NumOptGpuCaps *out_caps);

/*
 * Select optimal Stage-1 execution architecture based on workload dimensions
 * and probed GPU capabilities:
 *   - NUMOPT_GPU_ARCH_B3_SPARSE if is_sparse && nnz >= 2M
 *   - NUMOPT_GPU_ARCH_B1_WMMA   if batch_k >= 32 && n*p >= 500k
 *   - NUMOPT_GPU_ARCH_A_HYBRID  if n*p >= 2M
 *   - NUMOPT_GPU_ARCH_CPU_ONLY  otherwise (or if GPU unavailable / forced CPU)
 */
uint32_t numopt_gpu_select_arch(const NumOptGpuCaps *caps,
                                uint64_t n, uint64_t p,
                                uint64_t nnz, uint32_t batch_k,
                                uint32_t flags);

/*
 * Stage-1 GPU proposal solver for a single BWN1 dense wire problem.
 * Writes candidate primal `beta_out[p]` and dual `theta_out[n]`.
 *
 * Returns:
 *   1 if GPU Stage-1 produced a candidate (caller MUST verify via Stage-2!),
 *   0 if GPU is unavailable, problem is below crossover threshold, or GPU
 *     declined (caller cleanly falls back to CPU Stage-1 / verified Stage-2).
 */
int numopt_gpu_solve_stage1_bwn1(const uint8_t *prob_buf, size_t prob_len,
                                 const NumOptGpuCfg *cfg,
                                 double *beta_out, size_t p,
                                 double *theta_out, size_t n);

/*
 * Stage-1 GPU batched path solver (Arch B1 WMMA) for K lambda-path points
 * sharing the same BWN1 design matrix X and response y.
 *   lam_scale[K]   : positive multipliers applied to base lam_pos/lam_neg
 *   beta_out[K*p]  : row-major K proposals of length p
 *   theta_out[K*n] : row-major K dual proposals of length n
 *
 * Returns 1 iff GPU batched Stage-1 succeeded, 0 on graceful CPU fallback.
 */
int numopt_gpu_solve_path_bwn1(const uint8_t *prob_buf, size_t prob_len,
                               const double *lam_scale, uint32_t batch_k,
                               const NumOptGpuCfg *cfg,
                               double *beta_out, double *theta_out);

/*
 * Pack a CSC (Compressed Sparse Column) matrix of shape (n x p) into
 * Wave32-aligned SELL-32-sigma format.
 *   col_ptr[p + 1] : CSC column pointers
 *   row_idx[nnz]   : CSC row indices in [0, n)
 *   val[nnz]       : CSC non-zero values
 *   sigma          : sorting window (0 => NUMOPT_SELL32_DEFAULT_SIGMA = 512)
 *
 * Returns 1 on success (caller must free with `numopt_gpu_free_sell32`),
 * 0 on invalid arguments or allocation failure.
 */
int numopt_gpu_pack_sell32(uint32_t n, uint32_t p,
                           const uint32_t *col_ptr,
                           const uint32_t *row_idx,
                           const double *val,
                           uint32_t sigma,
                           NumOptSell32 *out_sell);

/* Free all heap arrays owned by `sell` and zero the struct. */
void numopt_gpu_free_sell32(NumOptSell32 *sell);

/*
 * Reference Wave32-emulated SELL-32-sigma transpose SpMV: v_out[j] = <X_j, r>
 * (exact f64 lane accumulation matching the spmv_sell32.comp shader layout).
 * Returns 1 on success, 0 on invalid arguments.
 */
int numopt_gpu_spmv_t_sell32_ref(const NumOptSell32 *sell,
                                 const double *r,
                                 double *v_out);

/*
 * Reference Wave32-emulated SELL-32-sigma forward SpMV: y_out = X * beta.
 * Returns 1 on success, 0 on invalid arguments.
 */
int numopt_gpu_spmv_sell32_ref(const NumOptSell32 *sell,
                               const double *beta,
                               double *y_out);

/*
 * Reference exact Wave32 bitonic-sort ELITIST_L12 proximal operator
 * matching `prox_tier12.comp`:
 *   argmin_b  0.5 * ||b - v||_2^2 + 0.5 * gw * (sum_j |b_j|)^2
 *             + sum_j (lam_pos[j] * b_j^+ + lam_neg[j] * b_j^- + 0.5 * rho[j] * b_j^2)
 * (for uniform rho[j] == rho_const, symmetric or asymmetric lam_pos/lam_neg,
 *  and group size len <= 32, or arbitrary len via exact O(m log m) water-filling).
 * Returns 1 on success, 0 on invalid arguments.
 */
int numopt_gpu_prox_elitist_wave32_ref(const double *v,
                                       const double *lam_pos,
                                       const double *lam_neg,
                                       double rho_const,
                                       double gw,
                                       uint32_t len,
                                       double *b_out);

#ifdef __cplusplus
}
#endif

#endif /* TIER1_GPU_NUMOPT_GPU_ABI_H */
