/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.IL
public import LeanQbe.T.Module
public import LeanQbe.T.Logic.FrameCalc
public import LeanQbe.T.Logic.FrameCalc.Std.Bytes
public import LeanQbe.T.Logic.FrameCalc.Std.C0
public import LeanQbe.T.Examples.Crypto.CbsCbb.Spec
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Frontend.C0.Parser
import LeanQbe.T.Frontend.C0.Lower
import LeanQbe.T.Frontend.C0.RecordBytesElab
meta import Lean
meta import LeanQbe.T.Module
meta import LeanQbe.T.Frontend.C0.Parser
meta import LeanQbe.T.Frontend.C0.Lower
meta import LeanQbe.T.Frontend.C0.RecordBytesElab

/-!
# Verified BoringSSL `CBS` / `CBB` (`bytestring.h`) C0 Program (`CbsCbb.Program`)

Architecture-free (zero ISA imports, `<= std3`, `exprOpsDet = true`, `0` `stackAlloc`, `0` externs,
`0` exits) Extended C0 implementation of BoringSSL's `CBS` (`16` B) and exact upstream `48` B `CBB`
(`struct cbb_st` with `cbb_buffer_st` / `cbb_child_st` union & packed bitfields `can_resize`,
`error`, `pending_is_asn1`), elaborated via `elabC0DeclAndRecordBytes`:
- `15` `CBS` functions: `CBS_init`, `CBS_data`, `CBS_len`, `CBS_skip`, `CBS_get_u{8,16,24,32,64}`,
  `CBS_get_bytes`, `CBS_copy_bytes`, `CBS_get_u{8,16,24}_length_prefixed`, constant-time
  `CBS_mem_equal`.
- `23` `CBB` functions: `cbb_get_base`, `cbb_on_error`, `CBB_zero`, `CBB_init_fixed`, `CBB_cleanup`,
  iterative bottom-up `CBB_flush`, `CBB_discard_child`, `CBB_finish`, `CBB_data`, `CBB_len`,
  `CBB_reserve`, `CBB_did_write`, `CBB_add_space`, `CBB_add_bytes`, `CBB_add_u{8,16,24,32,64}`,
  `cbb_add_length_prefixed`, `CBB_add_u{8,16,24}_length_prefixed`.
- End-to-end C-ABI round-trip entrypoint `cbs_cbb_roundtrip_entry` (`688` B scratch, `520` B wire
  output, reusing `[520..688)` between `CBB` and `CBS` phases).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Crypto.CbsCbb

open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Frontend.C0
open scoped LeanQbe.T.FC

public section

run_cmd
  elabC0DeclAndRecordBytes (some `cbsCbb)
    (some ["CBS", "cbb_buffer_st", "cbb_child_st", "CBB"])
    (forceExpose := true) (emitWf := true) "
typedef struct cbs_st {
  const u8 *data;
  size_t len;
} CBS;

struct cbb_buffer_st {
  u8 *buf;
  size_t len;
  size_t cap;
  u32 can_resize : 1;
  u32 error : 1;
};

struct cbb_child_st {
  struct cbb_buffer_st *base;
  size_t offset;
  u8 pending_len_len;
  u32 pending_is_asn1 : 1;
};

typedef struct cbb_st CBB;

struct cbb_st {
  CBB *child;
  i8 is_child;
  union {
    struct cbb_buffer_st base;
    struct cbb_child_st child;
  } u;
};

_Static_assert(sizeof(CBS) == 16, \"CBS must be 16 bytes\");
_Static_assert(offsetof(CBS, data) == 0, \"CBS.data offset\");
_Static_assert(offsetof(CBS, len) == 8, \"CBS.len offset\");
_Static_assert(sizeof(struct cbb_buffer_st) == 32, \"cbb_buffer_st must be 32 bytes\");
_Static_assert(offsetof(struct cbb_buffer_st, buf) == 0, \"cbb_buffer_st.buf offset\");
_Static_assert(offsetof(struct cbb_buffer_st, len) == 8, \"cbb_buffer_st.len offset\");
_Static_assert(offsetof(struct cbb_buffer_st, cap) == 16, \"cbb_buffer_st.cap offset\");
_Static_assert(sizeof(struct cbb_child_st) == 24, \"cbb_child_st must be 24 bytes\");
_Static_assert(offsetof(struct cbb_child_st, base) == 0, \"cbb_child_st.base offset\");
_Static_assert(offsetof(struct cbb_child_st, offset) == 8, \"cbb_child_st.offset offset\");
_Static_assert(offsetof(struct cbb_child_st, pending_len_len) == 16, \"pending_len_len offset\");
_Static_assert(sizeof(CBB) == 48, \"CBB must be 48 bytes\");
_Static_assert(offsetof(CBB, child) == 0, \"CBB.child offset\");
_Static_assert(offsetof(CBB, is_child) == 8, \"CBB.is_child offset\");
_Static_assert(offsetof(CBB, u) == 16, \"CBB.u offset\");

void CBS_init(CBS *cbs, const u8 *data, size_t len) {
  cbs->data = data;
  cbs->len = len;
}

const u8 *CBS_data(const CBS *cbs) {
  return cbs->data;
}

size_t CBS_len(const CBS *cbs) {
  return cbs->len;
}

i32 CBS_skip(CBS *cbs, size_t len) {
  if (cbs->len < len) {
    return 0;
  }
  if (len != 0ULL) {
    cbs->data = cbs->data + len;
  }
  cbs->len = cbs->len - len;
  return 1;
}

i32 CBS_get_u8(CBS *cbs, u8 *out) {
  if (cbs->len < 1ULL) {
    return 0;
  }
  *out = cbs->data[0];
  cbs->data = cbs->data + 1ULL;
  cbs->len = cbs->len - 1ULL;
  return 1;
}

i32 CBS_get_u16(CBS *cbs, u16 *out) {
  if (cbs->len < 2ULL) {
    return 0;
  }
  u16 v = (u16)(((u32)cbs->data[0] << 8) | (u32)cbs->data[1]);
  *out = v;
  cbs->data = cbs->data + 2ULL;
  cbs->len = cbs->len - 2ULL;
  return 1;
}

i32 CBS_get_u24(CBS *cbs, u32 *out) {
  if (cbs->len < 3ULL) {
    return 0;
  }
  u32 v = ((u32)cbs->data[0] << 16) | ((u32)cbs->data[1] << 8) | (u32)cbs->data[2];
  *out = v;
  cbs->data = cbs->data + 3ULL;
  cbs->len = cbs->len - 3ULL;
  return 1;
}

i32 CBS_get_u32(CBS *cbs, u32 *out) {
  if (cbs->len < 4ULL) {
    return 0;
  }
  u32 v = ((u32)cbs->data[0] << 24) | ((u32)cbs->data[1] << 16) |
          ((u32)cbs->data[2] << 8) | (u32)cbs->data[3];
  *out = v;
  cbs->data = cbs->data + 4ULL;
  cbs->len = cbs->len - 4ULL;
  return 1;
}

i32 CBS_get_u64(CBS *cbs, u64 *out) {
  if (cbs->len < 8ULL) {
    return 0;
  }
  u64 v = ((u64)cbs->data[0] << 56) | ((u64)cbs->data[1] << 48) |
          ((u64)cbs->data[2] << 40) | ((u64)cbs->data[3] << 32) |
          ((u64)cbs->data[4] << 24) | ((u64)cbs->data[5] << 16) |
          ((u64)cbs->data[6] << 8) | (u64)cbs->data[7];
  *out = v;
  cbs->data = cbs->data + 8ULL;
  cbs->len = cbs->len - 8ULL;
  return 1;
}

i32 CBS_get_bytes(CBS *cbs, CBS *out, size_t len) {
  if (cbs->len < len) {
    return 0;
  }
  out->data = cbs->data;
  out->len = len;
  if (len != 0ULL) {
    cbs->data = cbs->data + len;
  }
  cbs->len = cbs->len - len;
  return 1;
}

i32 CBS_copy_bytes(CBS *cbs, u8 *out, size_t len) {
  if (cbs->len < len) {
    return 0;
  }
  if (len != 0ULL) {
    size_t i = 0ULL;
    while (i < len) {
      out[i] = cbs->data[i];
      i = i + 1ULL;
    }
    cbs->data = cbs->data + len;
  }
  cbs->len = cbs->len - len;
  return 1;
}

i32 CBS_get_u8_length_prefixed(CBS *cbs, CBS *out) {
  if (cbs->len < 1ULL) {
    return 0;
  }
  size_t n = (size_t)cbs->data[0];
  if (cbs->len - 1ULL < n) {
    return 0;
  }
  out->data = cbs->data + 1ULL;
  out->len = n;
  cbs->data = cbs->data + (1ULL + n);
  cbs->len = cbs->len - (1ULL + n);
  return 1;
}

i32 CBS_get_u16_length_prefixed(CBS *cbs, CBS *out) {
  if (cbs->len < 2ULL) {
    return 0;
  }
  size_t n = ((size_t)cbs->data[0] << 8) | (size_t)cbs->data[1];
  if (cbs->len - 2ULL < n) {
    return 0;
  }
  out->data = cbs->data + 2ULL;
  out->len = n;
  cbs->data = cbs->data + (2ULL + n);
  cbs->len = cbs->len - (2ULL + n);
  return 1;
}

i32 CBS_get_u24_length_prefixed(CBS *cbs, CBS *out) {
  if (cbs->len < 3ULL) {
    return 0;
  }
  size_t n = ((size_t)cbs->data[0] << 16) | ((size_t)cbs->data[1] << 8) | (size_t)cbs->data[2];
  if (cbs->len - 3ULL < n) {
    return 0;
  }
  out->data = cbs->data + 3ULL;
  out->len = n;
  cbs->data = cbs->data + (3ULL + n);
  cbs->len = cbs->len - (3ULL + n);
  return 1;
}

i32 CBS_mem_equal(const CBS *cbs, const u8 *data, size_t len) {
  if (cbs->len != len) {
    return 0;
  }
  u32 diff = 0u;
  size_t i = 0ULL;
  while (i < len) {
    diff = diff | (u32)(cbs->data[i] ^ data[i]);
    i = i + 1ULL;
  }
  if (diff == 0u) {
    return 1;
  }
  return 0;
}

struct cbb_buffer_st *cbb_get_base(CBB *cbb) {
  if (cbb->is_child != 0) {
    return cbb->u.child.base;
  }
  return &cbb->u.base;
}

void cbb_on_error(CBB *cbb) {
  struct cbb_buffer_st *base = cbb_get_base(cbb);
  if (base != NULL) {
    base->error = 1u;
  }
  cbb->child = NULL;
}

void CBB_zero(CBB *cbb) {
  u64 *p = (u64 *)cbb;
  p[0] = 0ULL;
  p[1] = 0ULL;
  p[2] = 0ULL;
  p[3] = 0ULL;
  p[4] = 0ULL;
  p[5] = 0ULL;
}

i32 CBB_init_fixed(CBB *cbb, u8 *buf, size_t cap) {
  CBB_zero(cbb);
  cbb->u.base.buf = buf;
  cbb->u.base.len = 0ULL;
  cbb->u.base.cap = cap;
  cbb->u.base.can_resize = 0u;
  cbb->u.base.error = 0u;
  return 1;
}

void CBB_cleanup(CBB *cbb) {
  if (cbb->is_child != 0) {
    return;
  }
  cbb->u.base.buf = NULL;
}

i32 CBB_flush(CBB *cbb) {
  struct cbb_buffer_st *base = cbb_get_base(cbb);
  if (base == NULL || base->error != 0) {
    return 0;
  }
  while (cbb->child != NULL) {
    CBB *parent = cbb;
    CBB *cur = cbb->child;
    while (cur->child != NULL) {
      parent = cur;
      cur = cur->child;
    }
    size_t offset = cur->u.child.offset;
    size_t pend = (size_t)cur->u.child.pending_len_len;
    size_t child_start = offset + pend;
    if (child_start < offset || base->len < child_start || base->cap < base->len) {
      cbb_on_error(cbb);
      return 0;
    }
    size_t len = base->len - child_start;
    size_t rem = pend;
    while (rem > 0ULL) {
      rem = rem - 1ULL;
      base->buf[offset + rem] = (u8)(len & 0xffULL);
      len = len >> 8;
    }
    if (len != 0ULL) {
      cbb_on_error(cbb);
      return 0;
    }
    cur->u.child.base = NULL;
    parent->child = NULL;
  }
  return 1;
}

void CBB_discard_child(CBB *cbb) {
  if (cbb->child == NULL) {
    return;
  }
  struct cbb_buffer_st *base = cbb_get_base(cbb);
  if (base != NULL) {
    base->len = cbb->child->u.child.offset;
  }
  CBB *cur = cbb->child;
  cbb->child = NULL;
  while (cur != NULL) {
    CBB *next = cur->child;
    cur->child = NULL;
    cur->u.child.base = NULL;
    cur = next;
  }
}

i32 CBB_finish(CBB *cbb, u8 **out_data, size_t *out_len) {
  if (cbb->is_child != 0) {
    return 0;
  }
  if (!CBB_flush(cbb)) {
    return 0;
  }
  if (out_data != NULL) {
    *out_data = cbb->u.base.buf;
  }
  if (out_len != NULL) {
    *out_len = cbb->u.base.len;
  }
  cbb->u.base.buf = NULL;
  CBB_cleanup(cbb);
  return 1;
}

u8 *CBB_data(const CBB *cbb) {
  if (cbb->is_child != 0) {
    struct cbb_buffer_st *base = cbb->u.child.base;
    if (base == NULL || base->error != 0) {
      return NULL;
    }
    size_t offset = cbb->u.child.offset;
    size_t off = offset + (size_t)cbb->u.child.pending_len_len;
    if (off < offset || base->len < off) {
      return NULL;
    }
    if (off != 0ULL) {
      return base->buf + off;
    }
    return base->buf;
  }
  if (cbb->u.base.error != 0) {
    return NULL;
  }
  return cbb->u.base.buf;
}

size_t CBB_len(const CBB *cbb) {
  if (cbb->is_child != 0) {
    struct cbb_buffer_st *base = cbb->u.child.base;
    if (base == NULL || base->error != 0) {
      return 0ULL;
    }
    size_t offset = cbb->u.child.offset;
    size_t start = offset + (size_t)cbb->u.child.pending_len_len;
    if (start < offset || base->len < start) {
      return 0ULL;
    }
    return base->len - start;
  }
  if (cbb->u.base.error != 0) {
    return 0ULL;
  }
  return cbb->u.base.len;
}

i32 CBB_reserve(CBB *cbb, u8 **out_data, size_t len) {
  if (!CBB_flush(cbb)) {
    return 0;
  }
  struct cbb_buffer_st *base = cbb_get_base(cbb);
  size_t newlen = base->len + len;
  if (newlen < base->len || newlen > base->cap) {
    base->error = 1u;
    return 0;
  }
  if (out_data != NULL) {
    if (base->len != 0ULL) {
      *out_data = base->buf + base->len;
    } else {
      *out_data = base->buf;
    }
  }
  return 1;
}

i32 CBB_did_write(CBB *cbb, size_t len) {
  struct cbb_buffer_st *base = cbb_get_base(cbb);
  if (base == NULL || base->error != 0) {
    return 0;
  }
  if (cbb->child != NULL) {
    base->error = 1u;
    return 0;
  }
  size_t newlen = base->len + len;
  if (newlen < base->len || newlen > base->cap) {
    base->error = 1u;
    return 0;
  }
  base->len = newlen;
  return 1;
}

i32 CBB_add_space(CBB *cbb, u8 **out_data, size_t len) {
  if (!CBB_reserve(cbb, out_data, len)) {
    return 0;
  }
  struct cbb_buffer_st *base = cbb_get_base(cbb);
  base->len = base->len + len;
  return 1;
}

i32 CBB_add_bytes(CBB *cbb, const u8 *data, size_t len) {
  if (!CBB_flush(cbb)) {
    return 0;
  }
  struct cbb_buffer_st *base = cbb_get_base(cbb);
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
  base->len = newlen;
  return 1;
}

i32 CBB_add_u8(CBB *cbb, u8 v) {
  if (!CBB_flush(cbb)) {
    return 0;
  }
  struct cbb_buffer_st *base = cbb_get_base(cbb);
  size_t newlen = base->len + 1ULL;
  if (newlen < base->len || newlen > base->cap) {
    base->error = 1u;
    return 0;
  }
  base->buf[base->len] = v;
  base->len = newlen;
  return 1;
}

i32 CBB_add_u16(CBB *cbb, u16 v) {
  if (!CBB_flush(cbb)) {
    return 0;
  }
  struct cbb_buffer_st *base = cbb_get_base(cbb);
  size_t newlen = base->len + 2ULL;
  if (newlen < base->len || newlen > base->cap) {
    base->error = 1u;
    return 0;
  }
  size_t pos = base->len;
  base->buf[pos] = (u8)(((u32)v >> 8) & 0xffu);
  base->buf[pos + 1ULL] = (u8)((u32)v & 0xffu);
  base->len = newlen;
  return 1;
}

i32 CBB_add_u24(CBB *cbb, u32 v) {
  if (!CBB_flush(cbb)) {
    return 0;
  }
  if (v > 0xffffffu) {
    cbb_on_error(cbb);
    return 0;
  }
  struct cbb_buffer_st *base = cbb_get_base(cbb);
  size_t newlen = base->len + 3ULL;
  if (newlen < base->len || newlen > base->cap) {
    base->error = 1u;
    return 0;
  }
  size_t pos = base->len;
  base->buf[pos] = (u8)((v >> 16) & 0xffu);
  base->buf[pos + 1ULL] = (u8)((v >> 8) & 0xffu);
  base->buf[pos + 2ULL] = (u8)(v & 0xffu);
  base->len = newlen;
  return 1;
}

i32 CBB_add_u32(CBB *cbb, u32 v) {
  if (!CBB_flush(cbb)) {
    return 0;
  }
  struct cbb_buffer_st *base = cbb_get_base(cbb);
  size_t newlen = base->len + 4ULL;
  if (newlen < base->len || newlen > base->cap) {
    base->error = 1u;
    return 0;
  }
  size_t pos = base->len;
  base->buf[pos] = (u8)((v >> 24) & 0xffu);
  base->buf[pos + 1ULL] = (u8)((v >> 16) & 0xffu);
  base->buf[pos + 2ULL] = (u8)((v >> 8) & 0xffu);
  base->buf[pos + 3ULL] = (u8)(v & 0xffu);
  base->len = newlen;
  return 1;
}

i32 CBB_add_u64(CBB *cbb, u64 v) {
  if (!CBB_flush(cbb)) {
    return 0;
  }
  struct cbb_buffer_st *base = cbb_get_base(cbb);
  size_t newlen = base->len + 8ULL;
  if (newlen < base->len || newlen > base->cap) {
    base->error = 1u;
    return 0;
  }
  size_t pos = base->len;
  base->buf[pos] = (u8)((v >> 56) & 0xffULL);
  base->buf[pos + 1ULL] = (u8)((v >> 48) & 0xffULL);
  base->buf[pos + 2ULL] = (u8)((v >> 40) & 0xffULL);
  base->buf[pos + 3ULL] = (u8)((v >> 32) & 0xffULL);
  base->buf[pos + 4ULL] = (u8)((v >> 24) & 0xffULL);
  base->buf[pos + 5ULL] = (u8)((v >> 16) & 0xffULL);
  base->buf[pos + 6ULL] = (u8)((v >> 8) & 0xffULL);
  base->buf[pos + 7ULL] = (u8)(v & 0xffULL);
  base->len = newlen;
  return 1;
}

i32 cbb_add_length_prefixed(CBB *cbb, CBB *out_contents, u8 len_len) {
  if (!CBB_flush(cbb)) {
    return 0;
  }
  struct cbb_buffer_st *base = cbb_get_base(cbb);
  size_t offset = base->len;
  size_t n = (size_t)len_len;
  size_t newlen = offset + n;
  if (newlen < offset || newlen > base->cap) {
    base->error = 1u;
    return 0;
  }
  size_t i = 0ULL;
  while (i < n) {
    base->buf[offset + i] = 0u;
    i = i + 1ULL;
  }
  base->len = newlen;
  CBB_zero(out_contents);
  out_contents->is_child = 1;
  out_contents->u.child.base = base;
  out_contents->u.child.offset = offset;
  out_contents->u.child.pending_len_len = len_len;
  out_contents->u.child.pending_is_asn1 = 0u;
  cbb->child = out_contents;
  return 1;
}

i32 CBB_add_u8_length_prefixed(CBB *cbb, CBB *out_contents) {
  return cbb_add_length_prefixed(cbb, out_contents, 1u);
}

i32 CBB_add_u16_length_prefixed(CBB *cbb, CBB *out_contents) {
  return cbb_add_length_prefixed(cbb, out_contents, 2u);
}

i32 CBB_add_u24_length_prefixed(CBB *cbb, CBB *out_contents) {
  return cbb_add_length_prefixed(cbb, out_contents, 3u);
}

u64 cbs_cbb_roundtrip_entry(u8 *scr, u8 *label, size_t label_len, u8 *ctx, size_t ctx_len) {
  if (label_len > 249ULL || ctx_len > 255ULL) {
    return 0ULL;
  }
  CBB *cbb = (CBB *)(scr + 520ULL);
  CBB *frame_child = (CBB *)(scr + 568ULL);
  CBB *lbl_child = (CBB *)(scr + 616ULL);
  u8 **fin_data = (u8 **)(scr + 664ULL);
  size_t *fin_len = (size_t *)(scr + 672ULL);
  if (!CBB_init_fixed(cbb, scr, 520ULL)) { return 0ULL; }
  if (!CBB_add_u16_length_prefixed(cbb, frame_child)) { return 0ULL; }
  if (!CBB_add_u16(frame_child, 32u)) { return 0ULL; }
  if (!CBB_add_u8_length_prefixed(frame_child, lbl_child)) { return 0ULL; }
  if (!CBB_add_u8(lbl_child, 0x74u)) { return 0ULL; }
  if (!CBB_add_u8(lbl_child, 0x6cu)) { return 0ULL; }
  if (!CBB_add_u8(lbl_child, 0x73u)) { return 0ULL; }
  if (!CBB_add_u8(lbl_child, 0x31u)) { return 0ULL; }
  if (!CBB_add_u8(lbl_child, 0x33u)) { return 0ULL; }
  if (!CBB_add_u8(lbl_child, 0x20u)) { return 0ULL; }
  if (!CBB_add_bytes(lbl_child, label, label_len)) { return 0ULL; }
  if (!CBB_flush(frame_child)) { return 0ULL; }
  if (!CBB_add_u8_length_prefixed(frame_child, lbl_child)) { return 0ULL; }
  if (!CBB_add_bytes(lbl_child, ctx, ctx_len)) { return 0ULL; }
  if (!CBB_add_u24(frame_child, 0x010203u)) { return 0ULL; }
  if (!CBB_add_u8(frame_child, 0x04u)) { return 0ULL; }
  if (!CBB_finish(cbb, fin_data, fin_len)) { return 0ULL; }
  size_t total_len = *fin_len;
  CBS *cbs = (CBS *)(scr + 520ULL);
  CBS *frame = (CBS *)(scr + 536ULL);
  CBS *full_lbl = (CBS *)(scr + 552ULL);
  CBS *pfx_cbs = (CBS *)(scr + 568ULL);
  CBS *got_ctx = (CBS *)(scr + 584ULL);
  CBS *u32_cbs = (CBS *)(scr + 600ULL);
  u16 *got_out_len = (u16 *)(scr + 616ULL);
  u8 *tmp_u8 = scr + 624ULL;
  u32 *tmp_u32 = (u32 *)(scr + 632ULL);
  CBS_init(cbs, scr, total_len);
  if (!CBS_get_u16_length_prefixed(cbs, frame)) { return 0ULL; }
  if (CBS_len(cbs) != 0ULL) { return 0ULL; }
  if (!CBS_get_u16(frame, got_out_len)) { return 0ULL; }
  if (*got_out_len != 32u) { return 0ULL; }
  if (!CBS_get_u8_length_prefixed(frame, full_lbl)) { return 0ULL; }
  if (!CBS_get_bytes(full_lbl, pfx_cbs, 6ULL)) { return 0ULL; }
  if (!CBS_get_u8(pfx_cbs, tmp_u8) || *tmp_u8 != 0x74u) { return 0ULL; }
  if (!CBS_get_u8(pfx_cbs, tmp_u8) || *tmp_u8 != 0x6cu) { return 0ULL; }
  if (!CBS_get_u8(pfx_cbs, tmp_u8) || *tmp_u8 != 0x73u) { return 0ULL; }
  if (!CBS_get_u8(pfx_cbs, tmp_u8) || *tmp_u8 != 0x31u) { return 0ULL; }
  if (!CBS_get_u8(pfx_cbs, tmp_u8) || *tmp_u8 != 0x33u) { return 0ULL; }
  if (!CBS_get_u8(pfx_cbs, tmp_u8) || *tmp_u8 != 0x20u) { return 0ULL; }
  if (!CBS_mem_equal(full_lbl, label, label_len)) { return 0ULL; }
  if (!CBS_get_u8_length_prefixed(frame, got_ctx)) { return 0ULL; }
  if (!CBS_mem_equal(got_ctx, ctx, ctx_len)) { return 0ULL; }
  CBS_init(u32_cbs, CBS_data(frame), CBS_len(frame));
  if (!CBS_get_u32(u32_cbs, tmp_u32) || *tmp_u32 != 0x01020304u) { return 0ULL; }
  if (!CBS_get_u24(frame, tmp_u32) || *tmp_u32 != 0x010203u) { return 0ULL; }
  if (!CBS_get_u8(frame, tmp_u8) || *tmp_u8 != 0x04u) { return 0ULL; }
  if (CBS_len(frame) != 0ULL) { return 0ULL; }
  return 1ULL;
}
"

end

end LeanQbe.T.Examples.Crypto.CbsCbb
