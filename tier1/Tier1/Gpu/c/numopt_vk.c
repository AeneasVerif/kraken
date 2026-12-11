/*
 * numopt_vk.c - Portable Zero-TCB Vulkan Compute Runtime Loader, Capability
 * Prober, Arch A/B1/B3 Auto-Dispatcher, SELL-32-sigma Wave32 Sparse Packer,
 * and Exact Wave32 Bitonic-Sort ELITIST_L12 Prox Reference.
 *
 * Zero build-time Vulkan SDK dependency: loads `libvulkan.so.1` via dlopen().
 * Always degrades gracefully (`return 0`) on headless/CPU-only hosts.
 */

#include "numopt_gpu_abi.h"

#include <dlfcn.h>
#include <math.h>
#include <stdlib.h>
#include <string.h>

/* ========================================================================= */
/* 1. Minimal Self-Contained Vulkan 1.1+ ABI Definitions (Zero SDK headers)  */
/* ========================================================================= */

typedef int32_t  VkResult;
typedef uint32_t VkFlags;
typedef uint32_t VkBool32;
typedef uint64_t VkDeviceSize;
typedef void    *VkInstance;
typedef void    *VkPhysicalDevice;
typedef void   (*PFN_vkVoidFunction)(void);

#define VK_SUCCESS    0
#define VK_INCOMPLETE 5
#define VK_MAKE_API_VERSION(v, maj, min, pat) \
  ((((uint32_t)(v)) << 29) | (((uint32_t)(maj)) << 22) | \
   (((uint32_t)(min)) << 12) | ((uint32_t)(pat)))

#define VK_STRUCTURE_TYPE_APPLICATION_INFO                     0
#define VK_STRUCTURE_TYPE_INSTANCE_CREATE_INFO                 1
#define VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_PROPERTIES_2         1000059001
#define VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_SUBGROUP_PROPERTIES  1000094000

#define VK_PHYSICAL_DEVICE_TYPE_INTEGRATED_GPU 1u
#define VK_PHYSICAL_DEVICE_TYPE_DISCRETE_GPU   2u
#define VK_PHYSICAL_DEVICE_TYPE_CPU            4u

#define VK_QUEUE_COMPUTE_BIT                 0x00000002u
#define VK_MEMORY_PROPERTY_DEVICE_LOCAL_BIT  0x00000001u
#define VK_MEMORY_PROPERTY_HOST_VISIBLE_BIT  0x00000002u
#define VK_MEMORY_PROPERTY_HOST_COHERENT_BIT 0x00000004u
#define VK_MEMORY_UMA_COHERENT_MASK \
  (VK_MEMORY_PROPERTY_DEVICE_LOCAL_BIT | \
   VK_MEMORY_PROPERTY_HOST_VISIBLE_BIT | \
   VK_MEMORY_PROPERTY_HOST_COHERENT_BIT)

#define VK_MAX_PHYSICAL_DEVICE_NAME_SIZE 256
#define VK_MAX_EXTENSION_NAME_SIZE       256
#define VK_UUID_SIZE                     16
#define VK_MAX_MEMORY_TYPES              32
#define VK_MAX_MEMORY_HEAPS              16

typedef struct VkApplicationInfo {
  uint32_t    sType;
  const void *pNext;
  const char *pApplicationName;
  uint32_t    applicationVersion;
  const char *pEngineName;
  uint32_t    engineVersion;
  uint32_t    apiVersion;
} VkApplicationInfo;

typedef struct VkInstanceCreateInfo {
  uint32_t                 sType;
  const void              *pNext;
  VkFlags                  flags;
  const VkApplicationInfo *pApplicationInfo;
  uint32_t                 enabledLayerCount;
  const char *const       *ppEnabledLayerNames;
  uint32_t                 enabledExtensionCount;
  const char *const       *ppEnabledExtensionNames;
} VkInstanceCreateInfo;

/* Minimal VkPhysicalDeviceLimits prefix up to maxComputeSharedMemorySize */
typedef struct VkPhysicalDeviceLimits {
  uint32_t maxImageDimension1D;
  uint32_t maxImageDimension2D;
  uint32_t maxImageDimension3D;
  uint32_t maxImageDimensionCube;
  uint32_t maxImageArrayLayers;
  uint32_t maxTexelBufferElements;
  uint32_t maxUniformBufferRange;
  uint32_t maxStorageBufferRange;
  uint32_t maxPushConstantsSize;
  uint32_t maxMemoryAllocationCount;
  uint32_t maxSamplerAllocationCount;
  VkDeviceSize bufferImageGranularity;
  VkDeviceSize sparseAddressSpaceSize;
  uint32_t maxBoundDescriptorSets;
  uint32_t maxPerStageDescriptorSamplers;
  uint32_t maxPerStageDescriptorUniformBuffers;
  uint32_t maxPerStageDescriptorStorageBuffers;
  uint32_t maxPerStageDescriptorSampledImages;
  uint32_t maxPerStageDescriptorStorageImages;
  uint32_t maxPerStageDescriptorInputAttachments;
  uint32_t maxPerStageResources;
  uint32_t maxDescriptorSetSamplers;
  uint32_t maxDescriptorSetUniformBuffers;
  uint32_t maxDescriptorSetUniformBuffersDynamic;
  uint32_t maxDescriptorSetStorageBuffers;
  uint32_t maxDescriptorSetStorageBuffersDynamic;
  uint32_t maxDescriptorSetSampledImages;
  uint32_t maxDescriptorSetStorageImages;
  uint32_t maxDescriptorSetInputAttachments;
  uint32_t maxVertexInputAttributes;
  uint32_t maxVertexInputBindings;
  uint32_t maxVertexInputAttributeOffset;
  uint32_t maxVertexInputBindingStride;
  uint32_t maxVertexOutputComponents;
  uint32_t maxTessellationGenerationLevel;
  uint32_t maxTessellationPatchSize;
  uint32_t maxTessellationControlPerVertexInputComponents;
  uint32_t maxTessellationControlPerVertexOutputComponents;
  uint32_t maxTessellationControlPerPatchOutputComponents;
  uint32_t maxTessellationControlTotalOutputComponents;
  uint32_t maxTessellationEvaluationInputComponents;
  uint32_t maxTessellationEvaluationOutputComponents;
  uint32_t maxGeometryShaderInvocations;
  uint32_t maxGeometryInputComponents;
  uint32_t maxGeometryOutputComponents;
  uint32_t maxGeometryOutputVertices;
  uint32_t maxGeometryTotalOutputComponents;
  uint32_t maxFragmentInputComponents;
  uint32_t maxFragmentOutputAttachments;
  uint32_t maxFragmentDualSrcAttachments;
  uint32_t maxFragmentCombinedOutputResources;
  uint32_t maxComputeSharedMemorySize;
  uint32_t maxComputeWorkGroupCount[3];
  uint32_t maxComputeWorkGroupInvocations;
  uint32_t maxComputeWorkGroupSize[3];
  /* Remaining fields padded safely to cover full 504-byte Vulkan 1.0 struct */
  uint8_t  _pad[512];
} VkPhysicalDeviceLimits;

typedef struct VkPhysicalDeviceSparseProperties {
  VkBool32 residencyStandard2DBlockShape;
  VkBool32 residencyStandard2DMultisampleBlockShape;
  VkBool32 residencyStandard3DBlockShape;
  VkBool32 residencyAlignedMipSize;
  VkBool32 residencyNonResidentStrict;
} VkPhysicalDeviceSparseProperties;

typedef struct VkPhysicalDeviceProperties {
  uint32_t                         apiVersion;
  uint32_t                         driverVersion;
  uint32_t                         vendorID;
  uint32_t                         deviceID;
  uint32_t                         deviceType;
  char                             deviceName[VK_MAX_PHYSICAL_DEVICE_NAME_SIZE];
  uint8_t                          pipelineCacheUUID[VK_UUID_SIZE];
  VkPhysicalDeviceLimits           limits;
  VkPhysicalDeviceSparseProperties sparseProperties;
} VkPhysicalDeviceProperties;

typedef struct VkPhysicalDeviceSubgroupProperties {
  uint32_t sType;
  void    *pNext;
  uint32_t subgroupSize;
  VkFlags  supportedStages;
  VkFlags  supportedOperations;
  VkBool32 quadOperationsInAllStages;
} VkPhysicalDeviceSubgroupProperties;

typedef struct VkPhysicalDeviceProperties2 {
  uint32_t                   sType;
  void                      *pNext;
  VkPhysicalDeviceProperties properties;
} VkPhysicalDeviceProperties2;

typedef struct VkMemoryType {
  VkFlags  propertyFlags;
  uint32_t heapIndex;
} VkMemoryType;

typedef struct VkMemoryHeap {
  VkDeviceSize size;
  VkFlags      flags;
} VkMemoryHeap;

typedef struct VkPhysicalDeviceMemoryProperties {
  uint32_t     memoryTypeCount;
  VkMemoryType memoryTypes[VK_MAX_MEMORY_TYPES];
  uint32_t     memoryHeapCount;
  VkMemoryHeap memoryHeaps[VK_MAX_MEMORY_HEAPS];
} VkPhysicalDeviceMemoryProperties;

typedef struct VkExtent3D {
  uint32_t width;
  uint32_t height;
  uint32_t depth;
} VkExtent3D;

typedef struct VkQueueFamilyProperties {
  VkFlags    queueFlags;
  uint32_t   queueCount;
  uint32_t   timestampValidBits;
  VkExtent3D minImageTransferGranularity;
} VkQueueFamilyProperties;

typedef struct VkExtensionProperties {
  char     extensionName[VK_MAX_EXTENSION_NAME_SIZE];
  uint32_t specVersion;
} VkExtensionProperties;

typedef PFN_vkVoidFunction (*PFN_vkGetInstanceProcAddr)(VkInstance, const char *);
typedef VkResult (*PFN_vkCreateInstance)(const VkInstanceCreateInfo *, const void *, VkInstance *);
typedef void (*PFN_vkDestroyInstance)(VkInstance, const void *);
typedef VkResult (*PFN_vkEnumeratePhysicalDevices)(VkInstance, uint32_t *, VkPhysicalDevice *);
typedef void (*PFN_vkGetPhysicalDeviceProperties)(VkPhysicalDevice, VkPhysicalDeviceProperties *);
typedef void (*PFN_vkGetPhysicalDeviceProperties2)(VkPhysicalDevice, VkPhysicalDeviceProperties2 *);
typedef void (*PFN_vkGetPhysicalDeviceMemoryProperties)(VkPhysicalDevice, VkPhysicalDeviceMemoryProperties *);
typedef void (*PFN_vkGetPhysicalDeviceQueueFamilyProperties)(VkPhysicalDevice, uint32_t *, VkQueueFamilyProperties *);
typedef VkResult (*PFN_vkEnumerateDeviceExtensionProperties)(VkPhysicalDevice, const char *, uint32_t *, VkExtensionProperties *);

/* ========================================================================= */
/* 2. Runtime dlopen("libvulkan.so.1") Capability Prober                     */
/* ========================================================================= */

static uint64_t numopt_rd_u64_le(const uint8_t *p, size_t off) {
  uint64_t v = 0;
  memcpy(&v, p + off, sizeof(v));
  return v;
}

int numopt_gpu_probe_caps(NumOptGpuCaps *out_caps) {
  if (out_caps == NULL) {
    return 0;
  }
  memset(out_caps, 0, sizeof(*out_caps));

  void *lib = dlopen("libvulkan.so.1", RTLD_LAZY | RTLD_LOCAL);
  if (lib == NULL) {
    return 0;
  }

  PFN_vkGetInstanceProcAddr p_gipa = NULL;
  void *sym = dlsym(lib, "vkGetInstanceProcAddr");
  if (sym == NULL) {
    dlclose(lib);
    return 0;
  }
  memcpy(&p_gipa, &sym, sizeof(p_gipa));

  PFN_vkCreateInstance p_create_inst =
      (PFN_vkCreateInstance)p_gipa(NULL, "vkCreateInstance");
  if (p_create_inst == NULL) {
    dlclose(lib);
    return 0;
  }

  VkApplicationInfo app;
  memset(&app, 0, sizeof(app));
  app.sType = VK_STRUCTURE_TYPE_APPLICATION_INFO;
  app.pApplicationName = "LeanQbeNumOptStage1";
  app.applicationVersion = 1u;
  app.pEngineName = "Tier1GpuVk";
  app.engineVersion = 1u;
  app.apiVersion = VK_MAKE_API_VERSION(0u, 1u, 2u, 0u);

  VkInstanceCreateInfo ici;
  memset(&ici, 0, sizeof(ici));
  ici.sType = VK_STRUCTURE_TYPE_INSTANCE_CREATE_INFO;
  ici.pApplicationInfo = &app;

  VkInstance inst = NULL;
  if (p_create_inst(&ici, NULL, &inst) != VK_SUCCESS || inst == NULL) {
    /* Fallback to Vulkan 1.1 if 1.2 fails */
    app.apiVersion = VK_MAKE_API_VERSION(0u, 1u, 1u, 0u);
    if (p_create_inst(&ici, NULL, &inst) != VK_SUCCESS || inst == NULL) {
      dlclose(lib);
      return 0;
    }
  }

  PFN_vkDestroyInstance p_destroy_inst =
      (PFN_vkDestroyInstance)p_gipa(inst, "vkDestroyInstance");
  PFN_vkEnumeratePhysicalDevices p_enum_pd =
      (PFN_vkEnumeratePhysicalDevices)p_gipa(inst, "vkEnumeratePhysicalDevices");
  PFN_vkGetPhysicalDeviceProperties p_get_props =
      (PFN_vkGetPhysicalDeviceProperties)p_gipa(inst, "vkGetPhysicalDeviceProperties");
  PFN_vkGetPhysicalDeviceProperties2 p_get_props2 =
      (PFN_vkGetPhysicalDeviceProperties2)p_gipa(inst, "vkGetPhysicalDeviceProperties2");
  PFN_vkGetPhysicalDeviceMemoryProperties p_get_mem =
      (PFN_vkGetPhysicalDeviceMemoryProperties)p_gipa(inst, "vkGetPhysicalDeviceMemoryProperties");
  PFN_vkGetPhysicalDeviceQueueFamilyProperties p_get_qf =
      (PFN_vkGetPhysicalDeviceQueueFamilyProperties)p_gipa(
          inst, "vkGetPhysicalDeviceQueueFamilyProperties");
  PFN_vkEnumerateDeviceExtensionProperties p_enum_ext =
      (PFN_vkEnumerateDeviceExtensionProperties)p_gipa(
          inst, "vkEnumerateDeviceExtensionProperties");

  if (p_destroy_inst == NULL || p_enum_pd == NULL || p_get_props == NULL ||
      p_get_mem == NULL || p_get_qf == NULL || p_enum_ext == NULL) {
    if (p_destroy_inst != NULL) {
      p_destroy_inst(inst, NULL);
    }
    dlclose(lib);
    return 0;
  }

  uint32_t dev_count = 0;
  if (p_enum_pd(inst, &dev_count, NULL) != VK_SUCCESS || dev_count == 0) {
    p_destroy_inst(inst, NULL);
    dlclose(lib);
    return 0;
  }

  if (dev_count > 16u) {
    dev_count = 16u;
  }
  VkPhysicalDevice devs[16];
  VkResult enum_res = p_enum_pd(inst, &dev_count, devs);
  if ((enum_res != VK_SUCCESS && enum_res != VK_INCOMPLETE) || dev_count == 0) {
    p_destroy_inst(inst, NULL);
    dlclose(lib);
    return 0;
  }

  /* Select best compute device (prefer AMD RDNA 0x1002 with UMA coherent heap) */
  int found = 0;
  uint32_t best_score = 0;

  for (uint32_t d = 0; d < dev_count; ++d) {
    NumOptGpuCaps cand;
    memset(&cand, 0, sizeof(cand));

    VkPhysicalDeviceProperties props;
    memset(&props, 0, sizeof(props));
    uint32_t sg_size = 32u;

    if (p_get_props2 != NULL) {
      VkPhysicalDeviceSubgroupProperties sg;
      memset(&sg, 0, sizeof(sg));
      sg.sType = VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_SUBGROUP_PROPERTIES;
      VkPhysicalDeviceProperties2 p2;
      memset(&p2, 0, sizeof(p2));
      p2.sType = VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_PROPERTIES_2;
      p2.pNext = &sg;
      p_get_props2(devs[d], &p2);
      props = p2.properties;
      if (sg.subgroupSize != 0u) {
        sg_size = sg.subgroupSize;
      }
    } else {
      p_get_props(devs[d], &props);
    }

    /* Skip software CPU rasterizers (e.g. Mesa llvmpipe on headless servers) */
    if (props.deviceType == VK_PHYSICAL_DEVICE_TYPE_CPU) {
      continue;
    }

    /* Find a compute-capable queue family */
    uint32_t qf_count = 0;
    p_get_qf(devs[d], &qf_count, NULL);
    if (qf_count == 0u) {
      continue;
    }
    if (qf_count > 32u) {
      qf_count = 32u;
    }
    VkQueueFamilyProperties qfs[32];
    p_get_qf(devs[d], &qf_count, qfs);

    int has_compute = 0;
    uint32_t compute_qf = 0u;
    for (uint32_t q = 0; q < qf_count; ++q) {
      if ((qfs[q].queueFlags & VK_QUEUE_COMPUTE_BIT) != 0u &&
          qfs[q].queueCount > 0u) {
        compute_qf = q;
        has_compute = 1;
        break;
      }
    }
    if (!has_compute) {
      continue;
    }

    /* Probe UMA coherent heap */
    VkPhysicalDeviceMemoryProperties mem;
    memset(&mem, 0, sizeof(mem));
    p_get_mem(devs[d], &mem);
    uint64_t best_uma = 0;
    for (uint32_t m = 0; m < mem.memoryTypeCount && m < VK_MAX_MEMORY_TYPES; ++m) {
      if ((mem.memoryTypes[m].propertyFlags & VK_MEMORY_UMA_COHERENT_MASK) ==
          VK_MEMORY_UMA_COHERENT_MASK) {
        uint32_t hi = mem.memoryTypes[m].heapIndex;
        if (hi < mem.memoryHeapCount && hi < VK_MAX_MEMORY_HEAPS) {
          uint64_t sz = (uint64_t)mem.memoryHeaps[hi].size;
          if (sz > best_uma) {
            best_uma = sz;
          }
        }
      }
    }

    /* Probe required/optional extensions */
    uint32_t ext_count = 0;
    if (p_enum_ext(devs[d], NULL, &ext_count, NULL) == VK_SUCCESS && ext_count > 0u) {
      VkExtensionProperties *exts =
          (VkExtensionProperties *)malloc((size_t)ext_count * sizeof(VkExtensionProperties));
      if (exts != NULL) {
        if (p_enum_ext(devs[d], NULL, &ext_count, exts) == VK_SUCCESS) {
          for (uint32_t e = 0; e < ext_count; ++e) {
            if (strcmp(exts[e].extensionName, "VK_KHR_cooperative_matrix") == 0) {
              cand.has_coop_matrix = 1u;
            } else if (strcmp(exts[e].extensionName, "VK_KHR_shader_bfloat16") == 0) {
              cand.has_bfloat16 = 1u;
            } else if (strcmp(exts[e].extensionName, "VK_EXT_external_memory_host") == 0) {
              cand.has_ext_mem_host = 1u;
            }
          }
        }
        free(exts);
      }
    }

    cand.vulkan_available = 1u;
    cand.vendor_id = props.vendorID;
    cand.device_id = props.deviceID;
    cand.subgroup_size = sg_size;
    cand.is_amd_rdna = (props.vendorID == 0x1002u && sg_size == 32u) ? 1u : 0u;
    cand.has_uma_coherent = (best_uma > 0ULL) ? 1u : 0u;
    cand.compute_queue_family = compute_qf;
    cand.uma_heap_bytes = best_uma;
    cand.lds_max_bytes = (uint64_t)props.limits.maxComputeSharedMemorySize;
    memcpy(cand.device_name, props.deviceName, sizeof(cand.device_name) - 1u);
    cand.device_name[sizeof(cand.device_name) - 1u] = '\0';

    uint32_t score = 1u;
    if (cand.is_amd_rdna) score += 16u;
    if (cand.has_uma_coherent) score += 8u;
    if (cand.has_coop_matrix) score += 4u;
    if (cand.has_bfloat16) score += 2u;

    if (!found || score > best_score) {
      *out_caps = cand;
      best_score = score;
      found = 1;
    }
  }

  p_destroy_inst(inst, NULL);
  dlclose(lib);
  return found;
}

/* ========================================================================= */
/* 3. Arch A / Arch B1 / Arch B3 Dispatch Policy                             */
/* ========================================================================= */

uint32_t numopt_gpu_select_arch(const NumOptGpuCaps *caps,
                                uint64_t n, uint64_t p,
                                uint64_t nnz, uint32_t batch_k,
                                uint32_t flags) {
  if ((flags & NUMOPT_GPU_FLAG_FORCE_CPU) != 0u) {
    return NUMOPT_GPU_ARCH_CPU_ONLY;
  }
  if (caps == NULL || caps->vulkan_available == 0u) {
    return NUMOPT_GPU_ARCH_CPU_ONLY;
  }
  if (n == 0ULL || p == 0ULL) {
    return NUMOPT_GPU_ARCH_CPU_ONLY;
  }

  const int force_gpu = ((flags & NUMOPT_GPU_FLAG_FORCE_GPU) != 0u);

  /* Sparse BWN2 path (Arch B3 SELL-32-sigma) */
  if (nnz > 0ULL) {
    if (nnz >= NUMOPT_GPU_SPARSE_NNZ_MIN || force_gpu) {
      return NUMOPT_GPU_ARCH_B3_SPARSE;
    }
    return NUMOPT_GPU_ARCH_CPU_ONLY;
  }

  /* Overflow-safe n * p */
  uint64_t np = (p > UINT64_MAX / n) ? UINT64_MAX : (n * p);

  /* Batched lambda-path (Arch B1 WMMA) */
  if (batch_k >= NUMOPT_GPU_BATCH_K_MIN) {
    if (np >= NUMOPT_GPU_BATCH_NP_MIN || force_gpu) {
      if (caps->has_coop_matrix || force_gpu) {
        return NUMOPT_GPU_ARCH_B1_WMMA;
      }
      return NUMOPT_GPU_ARCH_A_HYBRID;
    }
    return NUMOPT_GPU_ARCH_CPU_ONLY;
  }

  /* Single-problem dense (Arch A Hybrid Celer) */
  if (np >= NUMOPT_GPU_SINGLE_NP_MIN || force_gpu) {
    return NUMOPT_GPU_ARCH_A_HYBRID;
  }
  return NUMOPT_GPU_ARCH_CPU_ONLY;
}

/* ========================================================================= */
/* 4. Stage-1 Dense & Batched Path Entrypoints (Graceful Fallback)           */
/* ========================================================================= */

static int numopt_parse_bwn1_dims(const uint8_t *prob_buf, size_t prob_len,
                                  uint64_t *out_n, uint64_t *out_p) {
  if (prob_buf == NULL || prob_len < 64u) {
    return 0;
  }
  uint64_t magic = numopt_rd_u64_le(prob_buf, 0u);
  uint64_t version = numopt_rd_u64_le(prob_buf, 8u);
  if (magic != 0x314E5742ULL || version != 1ULL) {
    return 0;
  }
  uint64_t n = numopt_rd_u64_le(prob_buf, 16u);
  uint64_t p = numopt_rd_u64_le(prob_buf, 24u);
  if (n == 0ULL || p == 0ULL) {
    return 0;
  }
  *out_n = n;
  *out_p = p;
  return 1;
}

int numopt_gpu_solve_stage1_bwn1(const uint8_t *prob_buf, size_t prob_len,
                                 const NumOptGpuCfg *cfg,
                                 double *beta_out, size_t p,
                                 double *theta_out, size_t n) {
  uint64_t bn = 0, bp = 0;
  if (!numopt_parse_bwn1_dims(prob_buf, prob_len, &bn, &bp)) {
    return 0;
  }
  if (beta_out == NULL || theta_out == NULL || (size_t)bp != p || (size_t)bn != n) {
    return 0;
  }

  NumOptGpuCaps caps;
  if (!numopt_gpu_probe_caps(&caps)) {
    return 0;
  }

  uint32_t flags = (cfg != NULL) ? cfg->flags : 0u;
  uint32_t batch_k = (cfg != NULL && cfg->batch_k > 0u) ? cfg->batch_k : 1u;
  uint32_t arch = numopt_gpu_select_arch(&caps, bn, bp, 0ULL, batch_k, flags);
  if (arch == NUMOPT_GPU_ARCH_CPU_ONLY) {
    return 0;
  }

  /*
   * SPIR-V pipeline execution requires pre-compiled SPIR-V blobs (`shaders/spv/`)
   * built with glslc/glslangValidator. When absent (or on headless hosts),
   * return 0 so caller falls back seamlessly to CPU Stage-1 / verified Stage-2.
   */
  return 0;
}

int numopt_gpu_solve_path_bwn1(const uint8_t *prob_buf, size_t prob_len,
                               const double *lam_scale, uint32_t batch_k,
                               const NumOptGpuCfg *cfg,
                               double *beta_out, double *theta_out) {
  uint64_t bn = 0, bp = 0;
  if (!numopt_parse_bwn1_dims(prob_buf, prob_len, &bn, &bp)) {
    return 0;
  }
  if (lam_scale == NULL || batch_k == 0u || beta_out == NULL || theta_out == NULL) {
    return 0;
  }

  NumOptGpuCaps caps;
  if (!numopt_gpu_probe_caps(&caps)) {
    return 0;
  }

  uint32_t flags = (cfg != NULL) ? cfg->flags : 0u;
  uint32_t arch = numopt_gpu_select_arch(&caps, bn, bp, 0ULL, batch_k, flags);
  if (arch == NUMOPT_GPU_ARCH_CPU_ONLY) {
    return 0;
  }

  return 0;
}

/* ========================================================================= */
/* 5. SELL-32-sigma Wave32 Sparse Packer & Reference SpMV Verifiers          */
/* ========================================================================= */

typedef struct ColLenPair {
  uint32_t col;
  uint32_t len;
} ColLenPair;

static int cmp_col_len_desc(const void *a, const void *b) {
  const ColLenPair *ca = (const ColLenPair *)a;
  const ColLenPair *cb = (const ColLenPair *)b;
  if (ca->len != cb->len) {
    return (ca->len < cb->len) ? 1 : -1;
  }
  return (ca->col < cb->col) ? -1 : ((ca->col > cb->col) ? 1 : 0);
}

void numopt_gpu_free_sell32(NumOptSell32 *sell) {
  if (sell == NULL) {
    return;
  }
  free(sell->col_perm);
  free(sell->col_inv_perm);
  free(sell->slice_ptr);
  free(sell->slice_len);
  free(sell->row_idx);
  free(sell->val_f64);
  free(sell->val_f32);
  memset(sell, 0, sizeof(*sell));
}

int numopt_gpu_pack_sell32(uint32_t n, uint32_t p,
                           const uint32_t *col_ptr,
                           const uint32_t *row_idx,
                           const double *val,
                           uint32_t sigma,
                           NumOptSell32 *out_sell) {
  if (out_sell == NULL) {
    return 0;
  }
  memset(out_sell, 0, sizeof(*out_sell));
  if (n == 0u || p == 0u || col_ptr == NULL) {
    return 0;
  }

  /* Validate CSC col_ptr monotonicity */
  for (uint32_t j = 0; j < p; ++j) {
    if (col_ptr[j + 1u] < col_ptr[j]) {
      return 0;
    }
  }
  uint32_t nnz = col_ptr[p];
  if (nnz > 0u && (row_idx == NULL || val == NULL)) {
    return 0;
  }
  for (uint32_t k = 0; k < nnz; ++k) {
    if (row_idx[k] >= n) {
      return 0;
    }
  }

  if (sigma == 0u) {
    sigma = NUMOPT_SELL32_DEFAULT_SIGMA;
  }
  /* Round sigma up to a multiple of 32 (Wave32 slice width) */
  sigma = (sigma + 31u) & ~31u;
  if (sigma == 0u) {
    sigma = NUMOPT_SELL32_DEFAULT_SIGMA;
  }

  uint32_t num_slices = (p + 31u) / 32u;

  uint32_t *col_perm = (uint32_t *)malloc((size_t)p * sizeof(uint32_t));
  uint32_t *col_inv_perm = (uint32_t *)malloc((size_t)p * sizeof(uint32_t));
  uint32_t *slice_ptr = (uint32_t *)malloc(((size_t)num_slices + 1u) * sizeof(uint32_t));
  uint32_t *slice_len = (uint32_t *)malloc((size_t)num_slices * sizeof(uint32_t));
  ColLenPair *win = (ColLenPair *)malloc((size_t)sigma * sizeof(ColLenPair));

  if (col_perm == NULL || col_inv_perm == NULL || slice_ptr == NULL ||
      slice_len == NULL || win == NULL) {
    free(col_perm);
    free(col_inv_perm);
    free(slice_ptr);
    free(slice_len);
    free(win);
    return 0;
  }

  /* Window-sort columns by descending nnz within each window of size sigma */
  for (uint32_t w0 = 0; w0 < p; w0 += sigma) {
    uint32_t wlen = (p - w0 < sigma) ? (p - w0) : sigma;
    for (uint32_t i = 0; i < wlen; ++i) {
      uint32_t c = w0 + i;
      win[i].col = c;
      win[i].len = col_ptr[c + 1u] - col_ptr[c];
    }
    qsort(win, (size_t)wlen, sizeof(ColLenPair), cmp_col_len_desc);
    for (uint32_t i = 0; i < wlen; ++i) {
      uint32_t sorted_col = w0 + i;
      uint32_t orig_col = win[i].col;
      col_perm[sorted_col] = orig_col;
      col_inv_perm[orig_col] = sorted_col;
    }
  }
  free(win);

  /* Compute Wave32 slice lengths and offsets */
  uint64_t total_slots = 0ULL;
  for (uint32_t s = 0; s < num_slices; ++s) {
    uint32_t max_len = 0u;
    for (uint32_t lane = 0; lane < 32u; ++lane) {
      uint32_t sc = s * 32u + lane;
      if (sc < p) {
        uint32_t oc = col_perm[sc];
        uint32_t clen = col_ptr[oc + 1u] - col_ptr[oc];
        if (clen > max_len) {
          max_len = clen;
        }
      }
    }
    slice_len[s] = max_len;
    if (total_slots > UINT32_MAX - (uint64_t)max_len * 32ULL) {
      free(col_perm);
      free(col_inv_perm);
      free(slice_ptr);
      free(slice_len);
      return 0;
    }
    slice_ptr[s] = (uint32_t)total_slots;
    total_slots += (uint64_t)max_len * 32ULL;
  }
  slice_ptr[num_slices] = (uint32_t)total_slots;

  size_t alloc_slots = (total_slots > 0ULL) ? (size_t)total_slots : 1u;
  uint32_t *s_row = (uint32_t *)calloc(alloc_slots, sizeof(uint32_t));
  double   *s_f64 = (double *)calloc(alloc_slots, sizeof(double));
  float    *s_f32 = (float *)calloc(alloc_slots, sizeof(float));

  if (s_row == NULL || s_f64 == NULL || s_f32 == NULL) {
    free(col_perm);
    free(col_inv_perm);
    free(slice_ptr);
    free(slice_len);
    free(s_row);
    free(s_f64);
    free(s_f32);
    return 0;
  }

  /* Scatter CSC columns into Wave32-coalesced SELL-32-sigma layout */
  for (uint32_t s = 0; s < num_slices; ++s) {
    uint32_t base = slice_ptr[s];
    for (uint32_t lane = 0; lane < 32u; ++lane) {
      uint32_t sc = s * 32u + lane;
      if (sc >= p) {
        continue;
      }
      uint32_t oc = col_perm[sc];
      uint32_t start = col_ptr[oc];
      uint32_t end = col_ptr[oc + 1u];
      uint32_t clen = end - start;
      for (uint32_t k = 0; k < clen; ++k) {
        uint32_t slot = base + (k << 5u) + lane;
        s_row[slot] = row_idx[start + k];
        double v = val[start + k];
        s_f64[slot] = v;
        s_f32[slot] = (float)v;
      }
    }
  }

  out_sell->n = n;
  out_sell->p = p;
  out_sell->sigma = sigma;
  out_sell->num_slices = num_slices;
  out_sell->total_slots = total_slots;
  out_sell->col_perm = col_perm;
  out_sell->col_inv_perm = col_inv_perm;
  out_sell->slice_ptr = slice_ptr;
  out_sell->slice_len = slice_len;
  out_sell->row_idx = s_row;
  out_sell->val_f64 = s_f64;
  out_sell->val_f32 = s_f32;
  return 1;
}

int numopt_gpu_spmv_t_sell32_ref(const NumOptSell32 *sell,
                                 const double *r,
                                 double *v_out) {
  if (sell == NULL || r == NULL || v_out == NULL) {
    return 0;
  }
  for (uint32_t s = 0; s < sell->num_slices; ++s) {
    uint32_t base = sell->slice_ptr[s];
    uint32_t slen = sell->slice_len[s];
    for (uint32_t lane = 0; lane < 32u; ++lane) {
      uint32_t sc = (s << 5u) + lane;
      if (sc >= sell->p) {
        continue;
      }
      double acc = 0.0;
      for (uint32_t k = 0; k < slen; ++k) {
        uint32_t slot = base + (k << 5u) + lane;
        double xv = sell->val_f64[slot];
        if (xv != 0.0) {
          acc += xv * r[sell->row_idx[slot]];
        }
      }
      v_out[sell->col_perm[sc]] = acc;
    }
  }
  return 1;
}

int numopt_gpu_spmv_sell32_ref(const NumOptSell32 *sell,
                               const double *beta,
                               double *y_out) {
  if (sell == NULL || beta == NULL || y_out == NULL) {
    return 0;
  }
  for (uint32_t i = 0; i < sell->n; ++i) {
    y_out[i] = 0.0;
  }
  for (uint32_t s = 0; s < sell->num_slices; ++s) {
    uint32_t base = sell->slice_ptr[s];
    uint32_t slen = sell->slice_len[s];
    for (uint32_t lane = 0; lane < 32u; ++lane) {
      uint32_t sc = (s << 5u) + lane;
      if (sc >= sell->p) {
        continue;
      }
      double bj = beta[sell->col_perm[sc]];
      if (bj == 0.0) {
        continue;
      }
      for (uint32_t k = 0; k < slen; ++k) {
        uint32_t slot = base + (k << 5u) + lane;
        double xv = sell->val_f64[slot];
        if (xv != 0.0) {
          y_out[sell->row_idx[slot]] += xv * bj;
        }
      }
    }
  }
  return 1;
}

/* ========================================================================= */
/* 6. Exact Wave32 Bitonic-Sort ELITIST_L12 Prox Reference                   */
/* ========================================================================= */

static int cmp_double_desc(const void *a, const void *b) {
  double da = *(const double *)a;
  double db = *(const double *)b;
  return (da < db) ? 1 : ((da > db) ? -1 : 0);
}

int numopt_gpu_prox_elitist_wave32_ref(const double *v,
                                       const double *lam_pos,
                                       const double *lam_neg,
                                       double rho_const,
                                       double gw,
                                       uint32_t len,
                                       double *b_out) {
  if (v == NULL || lam_pos == NULL || lam_neg == NULL || b_out == NULL || len == 0u) {
    return 0;
  }
  if (!(rho_const >= 0.0) || !(gw >= 0.0)) {
    return 0;
  }
  double c = 1.0 + rho_const;

  if (len <= 32u) {
    /* Exact 32-lane Wave32 bitonic sort matching prox_tier12.comp */
    double sgn[32];
    double a_orig[32];
    double sorted[32];
    for (uint32_t lane = 0; lane < 32u; ++lane) {
      if (lane < len) {
        double vj = v[lane];
        double lp = lam_pos[lane];
        double ln = lam_neg[lane];
        if (vj > lp) {
          sgn[lane] = 1.0;
          a_orig[lane] = vj - lp;
        } else if (vj < -ln) {
          sgn[lane] = -1.0;
          a_orig[lane] = -vj - ln;
        } else {
          sgn[lane] = 0.0;
          a_orig[lane] = 0.0;
        }
      } else {
        sgn[lane] = 0.0;
        a_orig[lane] = 0.0;
      }
      sorted[lane] = a_orig[lane];
    }

    /* 5-stage Wave32 bitonic sort network (descending) */
    for (uint32_t size = 2u; size <= 32u; size <<= 1u) {
      for (uint32_t stride = size >> 1u; stride > 0u; stride >>= 1u) {
        double next_s[32];
        for (uint32_t lane = 0; lane < 32u; ++lane) {
          uint32_t partner = lane ^ stride;
          int dir_desc = ((lane & size) == 0u);
          int is_upper = ((lane & stride) != 0u);
          int want_max = (dir_desc != is_upper);
          double x = sorted[lane];
          double y = sorted[partner];
          next_s[lane] = want_max ? ((x > y) ? x : y) : ((x < y) ? x : y);
        }
        memcpy(sorted, next_s, sizeof(sorted));
      }
    }

    /* Inclusive prefix sum & exact water-filling cutoff */
    double pref = 0.0;
    double tau = 0.0;
    for (uint32_t lane = 0; lane < len; ++lane) {
      pref += sorted[lane];
      double tau_r = (gw * pref) / (c + (double)(lane + 1u) * gw);
      if (sorted[lane] > tau_r) {
        tau = tau_r;
      }
    }

    for (uint32_t lane = 0; lane < len; ++lane) {
      double shrunk = a_orig[lane] - tau;
      if (shrunk < 0.0) {
        shrunk = 0.0;
      }
      b_out[lane] = (sgn[lane] * shrunk) / c;
    }
    return 1;
  }

  /* General fallback for len > 32 */
  double *sgn = (double *)malloc((size_t)len * sizeof(double));
  double *a_orig = (double *)malloc((size_t)len * sizeof(double));
  double *sorted = (double *)malloc((size_t)len * sizeof(double));
  if (sgn == NULL || a_orig == NULL || sorted == NULL) {
    free(sgn);
    free(a_orig);
    free(sorted);
    return 0;
  }
  for (uint32_t j = 0; j < len; ++j) {
    if (v[j] > lam_pos[j]) {
      sgn[j] = 1.0;
      a_orig[j] = v[j] - lam_pos[j];
    } else if (v[j] < -lam_neg[j]) {
      sgn[j] = -1.0;
      a_orig[j] = -v[j] - lam_neg[j];
    } else {
      sgn[j] = 0.0;
      a_orig[j] = 0.0;
    }
    sorted[j] = a_orig[j];
  }
  qsort(sorted, (size_t)len, sizeof(double), cmp_double_desc);
  double pref = 0.0;
  double tau = 0.0;
  for (uint32_t r = 0; r < len; ++r) {
    pref += sorted[r];
    double tau_r = (gw * pref) / (c + (double)(r + 1u) * gw);
    if (sorted[r] > tau_r) {
      tau = tau_r;
    }
  }
  for (uint32_t j = 0; j < len; ++j) {
    double shrunk = a_orig[j] - tau;
    if (shrunk < 0.0) {
      shrunk = 0.0;
    }
    b_out[j] = (sgn[j] * shrunk) / c;
  }
  free(sgn);
  free(a_orig);
  free(sorted);
  return 1;
}
