/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.IL
public import LeanQbe.T.Module
public import LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap
import LeanQbe.T.Frontend.C0.Cpp.Elab
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap
meta import LeanQbe.T.Frontend.C0.Cpp.Elab
meta import LeanQbe.T.Native.Std3Guard

/-!
# C++0 Fidelity Suite: Scalar `&local` Out-Params & Dynamic `C0MultiHeap` `CBB` (`CbsCbb.FidCpp`)

Architecture-free (`0` ISA imports, `<= std3`) C++0 elaboration (`cpp0_decl! (wf := true)`) of:
1. Exact upstream `48` B `CBB` and `16` B `CBS` structs verified via `static_assert`.
2. `cbs_cbb_local_roundtrip_demo`: real `C0PP-M4b` stack-local `CBB`, `CBS`, and scalar `&local`
   out-parameters (`&b8`, `&b16`, `&b24`, `&b32`, `&b64`, `&fin_ptr`, `&fin_len`), exercising
   `CBS_get_u{8,16,24,32,64}`, `CBS_get_u{16,24}_length_prefixed`, `CBS_mem_equal`,
   `CBB_discard_child`, `CBB_finish`, and error poison-bit latching.
3. Dynamic resizing `CBB` (`CBB_init`, `CBB_cleanup_dyn`, `CBB_reserve_dyn`, `CBB_add_bytes_dyn`,
   `CBB_add_u8_dyn`, `CBB_add_u16_length_prefixed_dyn`, `CBB_finish_dyn`,
   `cbs_cbb_dyn_roundtrip_demo`) backed by `C0MultiHeap` (`c0_mheap_{malloc,realloc,free}`) with
   overflow-safe `cap * 2` doubling (`cbb.cc:99-111`), composed into closed acyclic module
   `cbsCbbDynMod` (`35 + 41 = 76` functions, `0` externs, `0` exits).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Crypto.CbsCbb.FidCpp

open LeanQbe.T
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap

public section

cpp0_decl! (wf := true) cbsCbbFidCpp "
struct C0MultiHeap {
  u64 num_regions;
  u64 active;
  u64 heaps[64];
  u64 bases[64];
  u64 ends[64];
};

struct CBS {
  const u8 *data;
  size_t len;
};

struct cbb_buffer_st {
  u8 *buf;
  size_t len;
  size_t cap;
  u32 can_resize : 1;
  u32 error : 1;
};

struct cbb_child_st {
  cbb_buffer_st *base;
  size_t offset;
  u8 pending_len_len;
  u32 pending_is_asn1 : 1;
};

union cbb_u_st {
  cbb_buffer_st base;
  cbb_child_st child;
};

struct CBB {
  CBB *child;
  i8 is_child;
  cbb_u_st u;
};

static_assert(sizeof(CBS) == 16ULL, \"CBS must be 16 bytes\");
static_assert(offsetof(CBS, data) == 0ULL, \"CBS.data offset\");
static_assert(offsetof(CBS, len) == 8ULL, \"CBS.len offset\");
static_assert(sizeof(cbb_buffer_st) == 32ULL, \"cbb_buffer_st must be 32 bytes\");
static_assert(offsetof(cbb_buffer_st, buf) == 0ULL, \"cbb_buffer_st.buf offset\");
static_assert(offsetof(cbb_buffer_st, len) == 8ULL, \"cbb_buffer_st.len offset\");
static_assert(offsetof(cbb_buffer_st, cap) == 16ULL, \"cbb_buffer_st.cap offset\");
static_assert(sizeof(cbb_child_st) == 24ULL, \"cbb_child_st must be 24 bytes\");
static_assert(offsetof(cbb_child_st, base) == 0ULL, \"cbb_child_st.base offset\");
static_assert(offsetof(cbb_child_st, offset) == 8ULL, \"cbb_child_st.offset offset\");
static_assert(offsetof(cbb_child_st, pending_len_len) == 16ULL, \"cbb_child_st.pending_len_len\");
static_assert(sizeof(cbb_u_st) == 32ULL, \"cbb_u_st must be 32 bytes\");
static_assert(sizeof(CBB) == 48ULL, \"CBB must be 48 bytes\");
static_assert(offsetof(CBB, child) == 0ULL, \"CBB.child offset\");
static_assert(offsetof(CBB, is_child) == 8ULL, \"CBB.is_child offset\");
static_assert(offsetof(CBB, u) == 16ULL, \"CBB.u offset\");

extern \"C\" u64 c0_mheap_malloc(C0MultiHeap *mh, u64 sz);
extern \"C\" u64 c0_mheap_realloc(C0MultiHeap *mh, u64 p, u64 new_sz);
extern \"C\" void c0_mheap_free(C0MultiHeap *mh, u64 p);

static u32 cbb_size_lo(size_t v) { return static_cast<u32>(v & 0xffffffffULL); }
static u32 cbb_size_hi(size_t v) { return static_cast<u32>(v >> 32); }
static size_t cbb_size_num(size_t v) {
  return static_cast<size_t>(cbb_size_lo(v)) | (static_cast<size_t>(cbb_size_hi(v)) << 32);
}

extern \"C\" void CBS_init(CBS *cbs, const u8 *data, size_t len) {
  cbs->data = data;
  cbs->len = len;
}

extern \"C\" size_t CBS_len(const CBS *cbs) {
  return cbs->len;
}

extern \"C\" i32 CBS_get_u8(CBS *cbs, u8 *out) {
  if (cbs->len < 1ULL) { return 0; }
  *out = cbs->data[0];
  cbs->data = cbs->data + 1ULL;
  cbs->len = cbs->len - 1ULL;
  return 1;
}

extern \"C\" i32 CBS_get_u16(CBS *cbs, u16 *out) {
  if (cbs->len < 2ULL) { return 0; }
  u16 v = static_cast<u16>((static_cast<u32>(cbs->data[0]) << 8) |
                           static_cast<u32>(cbs->data[1]));
  *out = v;
  cbs->data = cbs->data + 2ULL;
  cbs->len = cbs->len - 2ULL;
  return 1;
}

extern \"C\" i32 CBS_get_u24(CBS *cbs, u32 *out) {
  if (cbs->len < 3ULL) { return 0; }
  u32 v = (static_cast<u32>(cbs->data[0]) << 16) |
          (static_cast<u32>(cbs->data[1]) << 8) |
          static_cast<u32>(cbs->data[2]);
  *out = v;
  cbs->data = cbs->data + 3ULL;
  cbs->len = cbs->len - 3ULL;
  return 1;
}

extern \"C\" i32 CBS_get_u32(CBS *cbs, u32 *out) {
  if (cbs->len < 4ULL) { return 0; }
  u32 v = (static_cast<u32>(cbs->data[0]) << 24) |
          (static_cast<u32>(cbs->data[1]) << 16) |
          (static_cast<u32>(cbs->data[2]) << 8) |
          static_cast<u32>(cbs->data[3]);
  *out = v;
  cbs->data = cbs->data + 4ULL;
  cbs->len = cbs->len - 4ULL;
  return 1;
}

extern \"C\" i32 CBS_get_u64(CBS *cbs, u64 *out) {
  if (cbs->len < 8ULL) { return 0; }
  u64 v = (static_cast<u64>(cbs->data[0]) << 56) |
          (static_cast<u64>(cbs->data[1]) << 48) |
          (static_cast<u64>(cbs->data[2]) << 40) |
          (static_cast<u64>(cbs->data[3]) << 32) |
          (static_cast<u64>(cbs->data[4]) << 24) |
          (static_cast<u64>(cbs->data[5]) << 16) |
          (static_cast<u64>(cbs->data[6]) << 8) |
          static_cast<u64>(cbs->data[7]);
  *out = v;
  cbs->data = cbs->data + 8ULL;
  cbs->len = cbs->len - 8ULL;
  return 1;
}

extern \"C\" i32 CBS_get_u8_length_prefixed(CBS *cbs, CBS *out) {
  if (cbs->len < 1ULL) { return 0; }
  size_t n = static_cast<size_t>(cbs->data[0]);
  if (cbs->len - 1ULL < n) { return 0; }
  out->data = cbs->data + 1ULL;
  out->len = n;
  cbs->data = cbs->data + (1ULL + n);
  cbs->len = cbs->len - (1ULL + n);
  return 1;
}

extern \"C\" i32 CBS_get_u16_length_prefixed(CBS *cbs, CBS *out) {
  if (cbs->len < 2ULL) { return 0; }
  size_t n = (static_cast<size_t>(cbs->data[0]) << 8) |
             static_cast<size_t>(cbs->data[1]);
  if (cbs->len - 2ULL < n) { return 0; }
  out->data = cbs->data + 2ULL;
  out->len = n;
  cbs->data = cbs->data + (2ULL + n);
  cbs->len = cbs->len - (2ULL + n);
  return 1;
}

extern \"C\" i32 CBS_get_u24_length_prefixed(CBS *cbs, CBS *out) {
  if (cbs->len < 3ULL) { return 0; }
  size_t n = (static_cast<size_t>(cbs->data[0]) << 16) |
             (static_cast<size_t>(cbs->data[1]) << 8) |
             static_cast<size_t>(cbs->data[2]);
  if (cbs->len - 3ULL < n) { return 0; }
  out->data = cbs->data + 3ULL;
  out->len = n;
  cbs->data = cbs->data + (3ULL + n);
  cbs->len = cbs->len - (3ULL + n);
  return 1;
}

extern \"C\" i32 CBS_mem_equal(const CBS *cbs, const u8 *data, size_t len) {
  if (cbs->len != len) { return 0; }
  u32 diff = 0u;
  size_t i = 0ULL;
  while (i < len) {
    diff = diff | static_cast<u32>(cbs->data[i] ^ data[i]);
    i = i + 1ULL;
  }
  return (diff == 0u) ? 1 : 0;
}

extern \"C\" cbb_buffer_st *cbb_get_base(CBB *cbb) {
  if (cbb->is_child != 0) {
    return cbb->u.child.base;
  }
  return &cbb->u.base;
}

extern \"C\" void cbb_on_error(CBB *cbb) {
  cbb_buffer_st *base = cbb_get_base(cbb);
  if (base != nullptr) {
    base->error = 1u;
  }
  cbb->child = nullptr;
}

extern \"C\" void CBB_zero(CBB *cbb) {
  u8 *p = reinterpret_cast<u8 *>(cbb);
  size_t i = 0ULL;
  while (i < 48ULL) {
    p[i] = 0u;
    i = i + 1ULL;
  }
}

extern \"C\" i32 CBB_init_fixed(CBB *cbb, u8 *buf, size_t cap) {
  CBB_zero(cbb);
  cbb->u.base.buf = buf;
  cbb->u.base.len = 0ULL;
  cbb->u.base.cap = cap;
  cbb->u.base.can_resize = 0u;
  cbb->u.base.error = 0u;
  return 1;
}

extern \"C\" void CBB_cleanup(CBB *cbb) {
  if (cbb->is_child != 0) { return; }
  cbb->u.base.buf = nullptr;
}

extern \"C\" i32 CBB_flush(CBB *cbb) {
  cbb_buffer_st *base = cbb_get_base(cbb);
  if (base == nullptr || base->error != 0) {
    return 0;
  }
  while (cbb->child != nullptr) {
    CBB *parent = cbb;
    CBB *cur = cbb->child;
    while (cur->child != nullptr) {
      parent = cur;
      cur = cur->child;
    }
    size_t offset = cur->u.child.offset;
    size_t pend = static_cast<size_t>(cur->u.child.pending_len_len);
    size_t child_start = offset + pend;
    if (child_start < offset || base->len < child_start || base->cap < base->len) {
      cbb_on_error(cbb);
      return 0;
    }
    size_t len = base->len - child_start;
    size_t rem = pend;
    while (rem > 0ULL) {
      rem = rem - 1ULL;
      base->buf[offset + rem] = static_cast<u8>(len & 0xffULL);
      len = len >> 8;
    }
    if (len != 0ULL) {
      cbb_on_error(cbb);
      return 0;
    }
    cur->u.child.base = nullptr;
    parent->child = nullptr;
  }
  return 1;
}

extern \"C\" void CBB_discard_child(CBB *cbb) {
  if (cbb->child == nullptr) { return; }
  cbb_buffer_st *base = cbb_get_base(cbb);
  if (base != nullptr) {
    base->len = cbb_size_num(cbb->child->u.child.offset);
  }
  while (cbb->child != nullptr) {
    CBB *parent = cbb;
    CBB *cur = cbb->child;
    while (cur->child != nullptr) {
      parent = cur;
      cur = cur->child;
    }
    cur->u.child.base = nullptr;
    parent->child = nullptr;
  }
}

extern \"C\" i32 CBB_finish(CBB *cbb, u8 **out_data, size_t *out_len) {
  if (cbb->is_child != 0) { return 0; }
  if (!CBB_flush(cbb)) { return 0; }
  if (out_data != nullptr) { *out_data = cbb->u.base.buf; }
  if (out_len != nullptr) { *out_len = cbb_size_num(cbb->u.base.len); }
  cbb->u.base.buf = nullptr;
  CBB_cleanup(cbb);
  return 1;
}

extern \"C\" i32 CBB_add_bytes(CBB *cbb, const u8 *data, size_t len) {
  if (!CBB_flush(cbb)) { return 0; }
  cbb_buffer_st *base = cbb_get_base(cbb);
  size_t newlen = base->len + len;
  if (newlen < base->len || newlen > base->cap) {
    base->error = 1u;
    return 0;
  }
  size_t pos = base->len;
  if (len != 0ULL) {
    size_t i = 0ULL;
    while (i < len) {
      base->buf[pos + i] = data[i];
      i = i + 1ULL;
    }
  }
  base->len = cbb_size_num(newlen);
  return 1;
}

extern \"C\" i32 CBB_add_u8(CBB *cbb, u8 v) {
  if (!CBB_flush(cbb)) { return 0; }
  cbb_buffer_st *base = cbb_get_base(cbb);
  size_t newlen = base->len + 1ULL;
  if (newlen < base->len || newlen > base->cap) { base->error = 1u; return 0; }
  base->buf[base->len] = v;
  base->len = cbb_size_num(newlen);
  return 1;
}

extern \"C\" i32 CBB_add_u16(CBB *cbb, u16 v) {
  if (!CBB_flush(cbb)) { return 0; }
  cbb_buffer_st *base = cbb_get_base(cbb);
  size_t newlen = base->len + 2ULL;
  if (newlen < base->len || newlen > base->cap) { base->error = 1u; return 0; }
  size_t pos = base->len;
  base->buf[pos] = static_cast<u8>((static_cast<u32>(v) >> 8) & 0xffu);
  base->buf[pos + 1ULL] = static_cast<u8>(static_cast<u32>(v) & 0xffu);
  base->len = cbb_size_num(newlen);
  return 1;
}

extern \"C\" i32 CBB_add_u24(CBB *cbb, u32 v) {
  if (!CBB_flush(cbb)) { return 0; }
  if (v > 0xffffffu) { cbb_on_error(cbb); return 0; }
  cbb_buffer_st *base = cbb_get_base(cbb);
  size_t newlen = base->len + 3ULL;
  if (newlen < base->len || newlen > base->cap) { base->error = 1u; return 0; }
  size_t pos = base->len;
  base->buf[pos] = static_cast<u8>((v >> 16) & 0xffu);
  base->buf[pos + 1ULL] = static_cast<u8>((v >> 8) & 0xffu);
  base->buf[pos + 2ULL] = static_cast<u8>(v & 0xffu);
  base->len = cbb_size_num(newlen);
  return 1;
}

extern \"C\" i32 CBB_add_u32(CBB *cbb, u32 v) {
  if (!CBB_flush(cbb)) { return 0; }
  cbb_buffer_st *base = cbb_get_base(cbb);
  size_t newlen = base->len + 4ULL;
  if (newlen < base->len || newlen > base->cap) { base->error = 1u; return 0; }
  size_t pos = base->len;
  base->buf[pos] = static_cast<u8>((v >> 24) & 0xffu);
  base->buf[pos + 1ULL] = static_cast<u8>((v >> 16) & 0xffu);
  base->buf[pos + 2ULL] = static_cast<u8>((v >> 8) & 0xffu);
  base->buf[pos + 3ULL] = static_cast<u8>(v & 0xffu);
  base->len = cbb_size_num(newlen);
  return 1;
}

extern \"C\" i32 CBB_add_u64(CBB *cbb, u64 v) {
  if (!CBB_flush(cbb)) { return 0; }
  cbb_buffer_st *base = cbb_get_base(cbb);
  size_t newlen = base->len + 8ULL;
  if (newlen < base->len || newlen > base->cap) { base->error = 1u; return 0; }
  size_t pos = base->len;
  base->buf[pos] = static_cast<u8>((v >> 56) & 0xffULL);
  base->buf[pos + 1ULL] = static_cast<u8>((v >> 48) & 0xffULL);
  base->buf[pos + 2ULL] = static_cast<u8>((v >> 40) & 0xffULL);
  base->buf[pos + 3ULL] = static_cast<u8>((v >> 32) & 0xffULL);
  base->buf[pos + 4ULL] = static_cast<u8>((v >> 24) & 0xffULL);
  base->buf[pos + 5ULL] = static_cast<u8>((v >> 16) & 0xffULL);
  base->buf[pos + 6ULL] = static_cast<u8>((v >> 8) & 0xffULL);
  base->buf[pos + 7ULL] = static_cast<u8>(v & 0xffULL);
  base->len = cbb_size_num(newlen);
  return 1;
}

extern \"C\" i32 cbb_add_length_prefixed(CBB *cbb, CBB *out_contents, u8 len_len) {
  if (!CBB_flush(cbb)) { return 0; }
  cbb_buffer_st *base = cbb_get_base(cbb);
  size_t offset = base->len;
  size_t n = static_cast<size_t>(len_len);
  size_t newlen = offset + n;
  if (newlen < offset || newlen > base->cap) { base->error = 1u; return 0; }
  size_t i = 0ULL;
  while (i < n) {
    base->buf[offset + i] = 0u;
    i = i + 1ULL;
  }
  base->len = cbb_size_num(newlen);
  CBB_zero(out_contents);
  out_contents->is_child = 1;
  out_contents->u.child.base = base;
  out_contents->u.child.offset = cbb_size_num(offset);
  out_contents->u.child.pending_len_len = len_len;
  out_contents->u.child.pending_is_asn1 = 0u;
  cbb->child = out_contents;
  return 1;
}

extern \"C\" i32 CBB_add_u8_length_prefixed(CBB *cbb, CBB *out_contents) {
  return cbb_add_length_prefixed(cbb, out_contents, 1u);
}

extern \"C\" i32 CBB_add_u16_length_prefixed(CBB *cbb, CBB *out_contents) {
  return cbb_add_length_prefixed(cbb, out_contents, 2u);
}

extern \"C\" i32 CBB_add_u24_length_prefixed(CBB *cbb, CBB *out_contents) {
  return cbb_add_length_prefixed(cbb, out_contents, 3u);
}

extern \"C\" u64 cbs_cbb_local_roundtrip_demo(u8 *buf, size_t cap,
    const u8 *label, size_t label_len) {
  CBB cbb;
  CBB frame_child;
  CBB lbl_child;
  CBB u24_child;
  CBS cbs;
  CBS frame;
  CBS u24_body;
  u8 b8 = 0u;
  u16 b16 = 0u;
  u32 b24 = 0u;
  u32 b32 = 0u;
  u64 b64 = 0ULL;
  u8 *fin_ptr = nullptr;
  size_t fin_len = 0ULL;

  if (!CBB_init_fixed(&cbb, buf, cap)) { return 0ULL; }
  if (!CBB_add_u16_length_prefixed(&cbb, &frame_child)) { return 0ULL; }
  if (!CBB_add_u8(&frame_child, 0x5au)) { return 0ULL; }
  if (!CBB_add_u16(&frame_child, 0x1234u)) { return 0ULL; }
  if (!CBB_add_u24(&frame_child, 0xabcdefu)) { return 0ULL; }
  if (!CBB_add_u32(&frame_child, 0x11223344u)) { return 0ULL; }
  if (!CBB_add_u64(&frame_child, 0x0102030405060708ULL)) { return 0ULL; }
  if (!CBB_add_u8_length_prefixed(&frame_child, &lbl_child)) { return 0ULL; }
  if (!CBB_add_u8(&lbl_child, 0xffu)) { return 0ULL; }
  CBB_discard_child(&frame_child);
  if (!CBB_add_u24_length_prefixed(&frame_child, &u24_child)) { return 0ULL; }
  if (!CBB_add_bytes(&u24_child, label, label_len)) { return 0ULL; }
  if (!CBB_finish(&cbb, &fin_ptr, &fin_len)) { return 0ULL; }

  CBS_init(&cbs, fin_ptr, fin_len);
  if (!CBS_get_u16_length_prefixed(&cbs, &frame) || CBS_len(&cbs) != 0ULL) { return 0ULL; }
  if (!CBS_get_u8(&frame, &b8) || b8 != 0x5au) { return 0ULL; }
  if (!CBS_get_u16(&frame, &b16) || b16 != 0x1234u) { return 0ULL; }
  if (!CBS_get_u24(&frame, &b24) || b24 != 0xabcdefu) { return 0ULL; }
  if (!CBS_get_u32(&frame, &b32) || b32 != 0x11223344u) { return 0ULL; }
  if (!CBS_get_u64(&frame, &b64) || b64 != 0x0102030405060708ULL) { return 0ULL; }
  if (!CBS_get_u24_length_prefixed(&frame, &u24_body)) { return 0ULL; }
  if (!CBS_mem_equal(&u24_body, label, label_len)) { return 0ULL; }
  if (CBS_len(&frame) != 0ULL) { return 0ULL; }

  CBB err_cbb;
  if (!CBB_init_fixed(&err_cbb, buf, cap)) { return 0ULL; }
  if (CBB_add_u24(&err_cbb, 0x01000000u) != 0) { return 0ULL; }
  if (CBB_add_u8(&err_cbb, 0x01u) != 0) { return 0ULL; }
  if (CBB_flush(&err_cbb) != 0) { return 0ULL; }
  return 1ULL;
}

extern \"C\" i32 CBB_init(CBB *cbb, C0MultiHeap *mh, size_t initial_capacity) {
  CBB_zero(cbb);
  u8 *buf = nullptr;
  if (initial_capacity > 0ULL) {
    u64 raw = c0_mheap_malloc(mh, initial_capacity);
    if (raw == 0ULL) {
      return 0;
    }
    buf = reinterpret_cast<u8 *>(raw);
  }
  cbb->is_child = 0;
  cbb->child = nullptr;
  cbb->u.base.buf = buf;
  cbb->u.base.len = 0ULL;
  cbb->u.base.cap = initial_capacity;
  cbb->u.base.can_resize = 1u;
  cbb->u.base.error = 0u;
  return 1;
}

extern \"C\" void CBB_cleanup_dyn(CBB *cbb, C0MultiHeap *mh) {
  if (cbb->is_child != 0) { return; }
  if (cbb->u.base.can_resize != 0 && cbb->u.base.buf != nullptr) {
    c0_mheap_free(mh, reinterpret_cast<u64>(cbb->u.base.buf));
  }
  cbb->u.base.buf = nullptr;
}

extern \"C\" i32 CBB_reserve_dyn(CBB *cbb, C0MultiHeap *mh, u8 **out_data, size_t len) {
  if (!CBB_flush(cbb)) { return 0; }
  cbb_buffer_st *base = cbb_get_base(cbb);
  size_t newlen = base->len + len;
  if (newlen < base->len) {
    base->error = 1u;
    return 0;
  }
  if (newlen > base->cap) {
    if (base->can_resize == 0) {
      base->error = 1u;
      return 0;
    }
    size_t newcap = base->cap * 2ULL;
    if (newcap < base->cap || newcap < newlen) {
      newcap = newlen;
    }
    u64 newraw = c0_mheap_realloc(mh, reinterpret_cast<u64>(base->buf), newcap);
    if (newraw == 0ULL) {
      base->error = 1u;
      return 0;
    }
    base->buf = reinterpret_cast<u8 *>(newraw);
    base->cap = cbb_size_num(newcap);
  }
  if (out_data != nullptr) {
    if (base->len != 0ULL) {
      *out_data = base->buf + base->len;
    } else {
      *out_data = base->buf;
    }
  }
  return 1;
}

extern \"C\" i32 CBB_add_bytes_dyn(CBB *cbb, C0MultiHeap *mh, const u8 *data, size_t len) {
  u8 *out = nullptr;
  if (!CBB_reserve_dyn(cbb, mh, &out, len)) { return 0; }
  if (len != 0ULL) {
    size_t i = 0ULL;
    while (i < len) {
      out[i] = data[i];
      i = i + 1ULL;
    }
  }
  cbb_buffer_st *base = cbb_get_base(cbb);
  base->len = cbb_size_num(base->len + len);
  return 1;
}

extern \"C\" i32 CBB_add_u8_dyn(CBB *cbb, C0MultiHeap *mh, u8 v) {
  u8 *out = nullptr;
  if (!CBB_reserve_dyn(cbb, mh, &out, 1ULL)) { return 0; }
  out[0] = v;
  cbb_buffer_st *base = cbb_get_base(cbb);
  base->len = cbb_size_num(base->len + 1ULL);
  return 1;
}

extern \"C\" i32 CBB_add_u16_length_prefixed_dyn(CBB *cbb, C0MultiHeap *mh, CBB *out_contents) {
  u8 *prefix = nullptr;
  if (!CBB_reserve_dyn(cbb, mh, &prefix, 2ULL)) { return 0; }
  cbb_buffer_st *base = cbb_get_base(cbb);
  size_t offset = base->len;
  prefix[0] = 0u;
  prefix[1] = 0u;
  base->len = cbb_size_num(offset + 2ULL);
  CBB_zero(out_contents);
  out_contents->is_child = 1;
  out_contents->u.child.base = base;
  out_contents->u.child.offset = cbb_size_num(offset);
  out_contents->u.child.pending_len_len = 2u;
  out_contents->u.child.pending_is_asn1 = 0u;
  cbb->child = out_contents;
  return 1;
}

extern \"C\" i32 CBB_finish_dyn(CBB *cbb, C0MultiHeap *mh, u8 **out_data, size_t *out_len) {
  if (cbb->is_child != 0) { return 0; }
  if (!CBB_flush(cbb)) { return 0; }
  if (cbb->u.base.can_resize != 0 && (out_data == nullptr || out_len == nullptr)) {
    return 0;
  }
  if (out_data != nullptr) { *out_data = cbb->u.base.buf; }
  if (out_len != nullptr) { *out_len = cbb_size_num(cbb->u.base.len); }
  cbb->u.base.buf = nullptr;
  CBB_cleanup_dyn(cbb, mh);
  return 1;
}

extern \"C\" u64 cbs_cbb_dyn_roundtrip_demo(C0MultiHeap *mh,
    const u8 *payload, size_t payload_len) {
  CBB cbb;
  CBB child;
  CBS cbs;
  CBS body;
  u8 tag = 0u;
  u8 *fin_ptr = nullptr;
  size_t fin_len = 0ULL;
  if (!CBB_init(&cbb, mh, 4ULL)) { return 0ULL; }
  if (!CBB_add_u16_length_prefixed_dyn(&cbb, mh, &child)) {
    CBB_cleanup_dyn(&cbb, mh);
    return 0ULL;
  }
  if (!CBB_add_u8_dyn(&child, mh, 0x42u)) {
    CBB_cleanup_dyn(&cbb, mh);
    return 0ULL;
  }
  if (!CBB_add_bytes_dyn(&child, mh, payload, payload_len)) {
    CBB_cleanup_dyn(&cbb, mh);
    return 0ULL;
  }
  if (!CBB_finish_dyn(&cbb, mh, &fin_ptr, &fin_len)) {
    CBB_cleanup_dyn(&cbb, mh);
    return 0ULL;
  }
  CBS_init(&cbs, fin_ptr, fin_len);
  u64 ok = 0ULL;
  if (CBS_get_u16_length_prefixed(&cbs, &body) && CBS_len(&cbs) == 0ULL &&
      CBS_get_u8(&body, &tag) && tag == 0x42u &&
      CBS_mem_equal(&body, payload, payload_len)) {
    ok = 1ULL;
  }
  c0_mheap_free(mh, reinterpret_cast<u64>(fin_ptr));
  return ok;
}
"

/-- Closed acyclic `LeanQbe.T.Module` composing `C0MultiHeap` (`35` fns) with C++0 `CbsCbb`
(`41` fns, total `76` fns, `0` externs, `0` exits). -/
@[expose] def cbsCbbDynMod : LeanQbe.T.Module :=
  { fns := c0MultiHeapMod.fns ++ cbsCbbFidCpp_fns, externs := [], exits := [] }

theorem cbsCbbDynMod_externs : cbsCbbDynMod.externs = [] := rfl

theorem cbsCbbDynMod_exits : cbsCbbDynMod.exits = [] := rfl

theorem cbsCbbDynMod_wf : ∀ f ∈ cbsCbbDynMod.fns, f.Wf := by
  intro f hf
  simp only [cbsCbbDynMod, List.mem_append] at hf
  rcases hf with hm | hc
  · exact c0MultiHeapMod_wf f hm
  · exact cbsCbbFidCpp_fns_wf f hc

end

#guard cbsCbbFidCpp_fns.length == 41
#guard cbsCbbDynMod.fns.length == 76
#guard (cbsCbbDynMod.fns.map Fn.name).eraseDups.length == 76
#guard cbsCbbDynMod.checkAcyclic == true
#guard cbsCbbDynMod.externs.isEmpty
#guard cbsCbbDynMod.exits.isEmpty

#assert_std3 cbsCbbDynMod_wf

end LeanQbe.T.Examples.Crypto.CbsCbb.FidCpp

namespace LeanQbe.T.Examples.Crypto.CbsCbb

/-- Re-export `cbsCbbDynMod` in `CbsCbb` namespace. -/
public abbrev cbsCbbDynMod := FidCpp.cbsCbbDynMod

end LeanQbe.T.Examples.Crypto.CbsCbb
