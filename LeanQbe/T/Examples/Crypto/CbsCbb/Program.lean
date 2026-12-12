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

Architecture-free (zero ISA imports, `<= std3`) Extended C0 implementation of BoringSSL's
`CBS` (Cryptographic ByteString) reader and `CBB` (Cryptographic ByteBuilder) fixed-buffer writer
elaborated via `elabC0DeclAndRecordBytes`:
- Record byte views (`CBS`, `CBB`, `CBBChild`) with bijective `toBytes`/`fromBytes` and
  `@[fc_bytes]` slice/update theorems.
- Zero-copy `CBS` cursor readers (`CBS_init`, `CBS_len`, `CBS_get_u8`, `CBS_get_u16`,
  `CBS_get_u24`, `CBS_get_u32`, `CBS_get_bytes`, transactional `CBS_get_u8_length_prefixed` &
  `CBS_get_u16_length_prefixed`).
- Overflow-safe `CBB` writers (`CBB_init_fixed`, `CBB_len`, `CBB_add_u8`, `CBB_add_u16`,
  `CBB_add_u24`, `CBB_add_bytes`, `CBB_add_u8_length_prefixed_bytes`,
  `CBB_add_u16_length_prefixed_bytes`, and child framing
  `CBB_add_u8_length_prefixed_{begin,finish}`, `CBB_add_u16_length_prefixed_{begin,finish}`).
- End-to-end C-ABI round-trip entrypoint `cbs_cbb_roundtrip_entry`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Crypto.CbsCbb

open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Frontend.C0
open scoped LeanQbe.T.FC

public section

run_cmd
  elabC0DeclAndRecordBytes (some `cbsCbb)
    (some ["CBS", "CBB", "CBBChild"])
    (forceExpose := true) (emitWf := true) "
typedef struct {
  const u8 *data;
  size_t len;
} CBS;

typedef struct {
  u8 *buf;
  size_t len;
  size_t cap;
} CBB;

typedef struct {
  size_t len_off;
} CBBChild;

void CBS_init(CBS *cbs, const u8 *data, size_t len) {
  cbs->data = data;
  cbs->len = len;
}

size_t CBS_len(const CBS *cbs) {
  return cbs->len;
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

i32 CBS_get_bytes(CBS *cbs, CBS *out, size_t len) {
  if (cbs->len < len) {
    return 0;
  }
  out->data = cbs->data;
  out->len = len;
  cbs->data = cbs->data + len;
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

i32 CBB_init_fixed(CBB *cbb, u8 *buf, size_t cap) {
  cbb->buf = buf;
  cbb->len = 0ULL;
  cbb->cap = cap;
  return 1;
}

size_t CBB_len(const CBB *cbb) {
  return cbb->len;
}

i32 CBB_add_u8(CBB *cbb, u8 v) {
  if (cbb->cap < cbb->len || cbb->cap - cbb->len < 1ULL) {
    return 0;
  }
  cbb->buf[cbb->len] = v;
  cbb->len = cbb->len + 1ULL;
  return 1;
}

i32 CBB_add_u16(CBB *cbb, u16 v) {
  if (cbb->cap < cbb->len || cbb->cap - cbb->len < 2ULL) {
    return 0;
  }
  size_t pos = cbb->len;
  cbb->buf[pos] = (u8)(((u32)v >> 8) & 0xffu);
  cbb->buf[pos + 1ULL] = (u8)((u32)v & 0xffu);
  cbb->len = pos + 2ULL;
  return 1;
}

i32 CBB_add_u24(CBB *cbb, u32 v) {
  if (v > 0xffffffu) {
    return 0;
  }
  if (cbb->cap < cbb->len || cbb->cap - cbb->len < 3ULL) {
    return 0;
  }
  size_t pos = cbb->len;
  cbb->buf[pos] = (u8)((v >> 16) & 0xffu);
  cbb->buf[pos + 1ULL] = (u8)((v >> 8) & 0xffu);
  cbb->buf[pos + 2ULL] = (u8)(v & 0xffu);
  cbb->len = pos + 3ULL;
  return 1;
}

i32 CBB_add_bytes(CBB *cbb, const u8 *data, size_t len) {
  if (cbb->cap < cbb->len || cbb->cap - cbb->len < len) {
    return 0;
  }
  size_t pos = cbb->len;
  size_t i = 0ULL;
  while (i < len) {
    cbb->buf[pos + i] = data[i];
    i = i + 1ULL;
  }
  cbb->len = pos + len;
  return 1;
}

i32 CBB_add_u8_length_prefixed_bytes(CBB *cbb, const u8 *data, size_t len) {
  if (len > 255ULL) {
    return 0;
  }
  if (cbb->cap < cbb->len || cbb->cap - cbb->len < 1ULL + len) {
    return 0;
  }
  size_t pos = cbb->len;
  cbb->buf[pos] = (u8)len;
  size_t i = 0ULL;
  while (i < len) {
    cbb->buf[pos + 1ULL + i] = data[i];
    i = i + 1ULL;
  }
  cbb->len = pos + 1ULL + len;
  return 1;
}

i32 CBB_add_u16_length_prefixed_bytes(CBB *cbb, const u8 *data, size_t len) {
  if (len > 65535ULL) {
    return 0;
  }
  if (cbb->cap < cbb->len || cbb->cap - cbb->len < 2ULL + len) {
    return 0;
  }
  size_t pos = cbb->len;
  cbb->buf[pos] = (u8)((len >> 8) & 0xffULL);
  cbb->buf[pos + 1ULL] = (u8)(len & 0xffULL);
  size_t i = 0ULL;
  while (i < len) {
    cbb->buf[pos + 2ULL + i] = data[i];
    i = i + 1ULL;
  }
  cbb->len = pos + 2ULL + len;
  return 1;
}

i32 CBB_add_u8_length_prefixed_begin(CBB *cbb, CBBChild *child) {
  if (cbb->cap < cbb->len || cbb->cap - cbb->len < 1ULL) {
    return 0;
  }
  child->len_off = cbb->len;
  cbb->buf[cbb->len] = 0u;
  cbb->len = cbb->len + 1ULL;
  return 1;
}

i32 CBB_add_u8_length_prefixed_finish(CBB *cbb, CBBChild *child) {
  if (cbb->len <= child->len_off || cbb->cap < cbb->len) {
    return 0;
  }
  size_t child_len = cbb->len - child->len_off - 1ULL;
  if (child_len > 255ULL) {
    return 0;
  }
  cbb->buf[child->len_off] = (u8)child_len;
  return 1;
}

i32 CBB_add_u16_length_prefixed_begin(CBB *cbb, CBBChild *child) {
  if (cbb->cap < cbb->len || cbb->cap - cbb->len < 2ULL) {
    return 0;
  }
  child->len_off = cbb->len;
  cbb->buf[cbb->len] = 0u;
  cbb->buf[cbb->len + 1ULL] = 0u;
  cbb->len = cbb->len + 2ULL;
  return 1;
}

i32 CBB_add_u16_length_prefixed_finish(CBB *cbb, CBBChild *child) {
  if (cbb->len < child->len_off || cbb->len - child->len_off < 2ULL || cbb->cap < cbb->len) {
    return 0;
  }
  size_t child_len = (cbb->len - child->len_off) - 2ULL;
  if (child_len > 65535ULL) {
    return 0;
  }
  cbb->buf[child->len_off] = (u8)((child_len >> 8) & 0xffULL);
  cbb->buf[child->len_off + 1ULL] = (u8)(child_len & 0xffULL);
  return 1;
}

u64 cbs_cbb_roundtrip_entry(u8 *scr, u8 *label, size_t label_len, u8 *ctx, size_t ctx_len) {
  if (label_len > 249ULL || ctx_len > 255ULL) {
    return 0ULL;
  }
  CBB *cbb = (CBB *)(scr + 520ULL);
  CBBChild *frame_child = (CBBChild *)(scr + 544ULL);
  CBBChild *lbl_child = (CBBChild *)(scr + 552ULL);
  CBS *cbs = (CBS *)(scr + 560ULL);
  CBS *frame = (CBS *)(scr + 576ULL);
  CBS *full_lbl = (CBS *)(scr + 592ULL);
  CBS *pfx_cbs = (CBS *)(scr + 608ULL);
  CBS *got_ctx = (CBS *)(scr + 624ULL);
  u16 *got_out_len = (u16 *)(scr + 640ULL);
  u8 *tmp_u8 = scr + 648ULL;
  u32 *tmp_u32 = (u32 *)(scr + 656ULL);
  CBS *u32_cbs = (CBS *)(scr + 664ULL);
  if (!CBB_init_fixed(cbb, scr, 520ULL)) { return 0ULL; }
  if (!CBB_add_u16_length_prefixed_begin(cbb, frame_child)) { return 0ULL; }
  if (!CBB_add_u16(cbb, 32u)) { return 0ULL; }
  if (!CBB_add_u8_length_prefixed_begin(cbb, lbl_child)) { return 0ULL; }
  if (!CBB_add_u8(cbb, 0x74u)) { return 0ULL; }
  if (!CBB_add_u8(cbb, 0x6cu)) { return 0ULL; }
  if (!CBB_add_u8(cbb, 0x73u)) { return 0ULL; }
  if (!CBB_add_u8(cbb, 0x31u)) { return 0ULL; }
  if (!CBB_add_u8(cbb, 0x33u)) { return 0ULL; }
  if (!CBB_add_u8(cbb, 0x20u)) { return 0ULL; }
  if (!CBB_add_bytes(cbb, label, label_len)) { return 0ULL; }
  if (!CBB_add_u8_length_prefixed_finish(cbb, lbl_child)) { return 0ULL; }
  if (!CBB_add_u8_length_prefixed_bytes(cbb, ctx, ctx_len)) { return 0ULL; }
  if (!CBB_add_u24(cbb, 0x010203u)) { return 0ULL; }
  if (!CBB_add_u8(cbb, 0x04u)) { return 0ULL; }
  if (!CBB_add_u16_length_prefixed_finish(cbb, frame_child)) { return 0ULL; }
  size_t total_len = CBB_len(cbb);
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
  if (CBS_len(full_lbl) != label_len) { return 0ULL; }
  size_t i = 0ULL;
  while (i < label_len) {
    if (!CBS_get_u8(full_lbl, tmp_u8) || *tmp_u8 != label[i]) {
      return 0ULL;
    }
    i = i + 1ULL;
  }
  if (!CBS_get_u8_length_prefixed(frame, got_ctx)) { return 0ULL; }
  if (CBS_len(got_ctx) != ctx_len) { return 0ULL; }
  size_t j = 0ULL;
  while (j < ctx_len) {
    if (!CBS_get_u8(got_ctx, tmp_u8) || *tmp_u8 != ctx[j]) {
      return 0ULL;
    }
    j = j + 1ULL;
  }
  CBS_init(u32_cbs, frame->data, frame->len);
  if (!CBS_get_u32(u32_cbs, tmp_u32) || *tmp_u32 != 0x01020304u) { return 0ULL; }
  if (!CBS_get_u24(frame, tmp_u32) || *tmp_u32 != 0x010203u) { return 0ULL; }
  if (!CBS_get_u8(frame, tmp_u8) || *tmp_u8 != 0x04u) { return 0ULL; }
  if (CBS_len(frame) != 0ULL) { return 0ULL; }
  return 1ULL;
}
"

end

end LeanQbe.T.Examples.Crypto.CbsCbb
