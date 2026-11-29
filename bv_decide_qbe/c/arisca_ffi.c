#include <lean/lean.h>
#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

#define LEANQBE_AR_ALIGN_PAD  64u
#define LEANQBE_AR_MIN_WORK   16384u
#define LEANQBE_AMIT_NEED_BIT 0x8000000000000000ULL

extern uint64_t bv_solve_bytes_art(const uint8_t *prog_ptr, uint64_t prog_len,
                                   const uint8_t *art_ptr, uint64_t art_len,
                                   uint8_t *work_ptr, uint64_t work_cap);
extern uint64_t bv_bitblast_to_amit(const uint8_t *prog_ptr, uint64_t prog_len,
                                    uint8_t *work_ptr, uint64_t work_cap,
                                    uint8_t *out_ptr, uint64_t out_cap);

static inline uint8_t *align64(uint8_t *p) {
  return (uint8_t *)(((uintptr_t)p + 63u) & ~(uintptr_t)63u);
}

LEAN_EXPORT uint64_t leanqbe_solve_bv_bytes_art(b_lean_obj_arg prog, b_lean_obj_arg art,
                                                lean_obj_arg work) {
  size_t prog_len = lean_sarray_size(prog), art_len = lean_sarray_size(art);
  size_t wsize = lean_sarray_size(work);
  if (wsize < (size_t)(LEANQBE_AR_ALIGN_PAD + LEANQBE_AR_MIN_WORK)) {
    lean_dec_ref(work);
    return 0ULL;
  }
  if (!lean_is_exclusive(work)) {
    lean_dec_ref(work);
    work = lean_alloc_sarray(1, wsize, wsize);
    memset(lean_sarray_cptr(work), 0, LEANQBE_AR_ALIGN_PAD + 4096u);
  }
  uint64_t rc = bv_solve_bytes_art(
      lean_sarray_cptr(prog), (uint64_t)prog_len, lean_sarray_cptr(art), (uint64_t)art_len,
      align64(lean_sarray_cptr(work)), (uint64_t)(wsize - LEANQBE_AR_ALIGN_PAD));
  lean_dec_ref(work);
  return (rc == 20ULL) ? 20ULL : 0ULL;
}

LEAN_EXPORT lean_obj_res leanqbe_bitblast_to_amit(b_lean_obj_arg prog) {
  size_t prog_len = lean_sarray_size(prog);
  const uint8_t *prog_ptr = lean_sarray_cptr(prog);
  if (prog_len < 32u || (prog_len & 3u) != 0u) return lean_box(0);
  size_t wsize = 128u * 1024u * 1024u + LEANQBE_AR_ALIGN_PAD;
  uint8_t *raw = (uint8_t *)malloc(wsize);
  if (raw == NULL) return lean_box(0);
  uint8_t *work_ptr = align64(raw);
  uint64_t work_cap = (uint64_t)(wsize - LEANQBE_AR_ALIGN_PAD);
  uint64_t q = bv_bitblast_to_amit(prog_ptr, (uint64_t)prog_len, work_ptr, work_cap, NULL, 0ULL);
  if ((q & LEANQBE_AMIT_NEED_BIT) == 0ULL) { free(raw); return lean_box(0); }
  uint64_t need = q & ~LEANQBE_AMIT_NEED_BIT;
  if (need == 0ULL || need > (uint64_t)(512ULL * 1024ULL * 1024ULL)) {
    free(raw);
    return lean_box(0);
  }
  lean_obj_res out = lean_alloc_sarray(1, (size_t)need, (size_t)need);
  uint64_t written = bv_bitblast_to_amit(prog_ptr, (uint64_t)prog_len, work_ptr, work_cap,
                                         lean_sarray_cptr(out), need);
  free(raw);
  if (written != need) { lean_dec_ref(out); return lean_box(0); }
  lean_obj_res some = lean_alloc_ctor(1, 1, 0);
  lean_ctor_set(some, 0, out);
  return some;
}
