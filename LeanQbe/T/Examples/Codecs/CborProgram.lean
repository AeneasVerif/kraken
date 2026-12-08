/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Module
import LeanQbe.T.Frontend.C0.Elab
meta import LeanQbe.T.Frontend.C0.Elab

namespace LeanQbe.T.Examples.Codecs

section
private def cborSrc : String := "
u64 cbor_head_len(u64 val) {
  if (val < 24) { return 1; }
  if (val < 256) { return 2; }
  if (val < 65536) { return 3; }
  if (val < 4294967296) { return 5; }
  return 9;
}

u64 cbor_head_arg_ok(u64 mt, u64 val) {
  if (mt > 7) { return 0; }
  if (mt == 7) {
    if (val < 24) { return 1; }
    if (val < 32) { return 0; }
    if (val < 256) { return 1; }
    return 0;
  }
  return 1;
}

u64 cbor_ext_len(u64 ai) {
  if (ai == 24) { return 1; }
  if (ai == 25) { return 2; }
  if (ai == 26) { return 4; }
  if (ai == 27) { return 8; }
  return 0;
}

u64 cbor_ext_min(u64 mt, u64 ai) {
  if (mt == 7) {
    if (ai == 24) { return 32; }
    return 0xffffffffffffffff;
  }
  if (ai == 24) { return 24; }
  if (ai == 25) { return 256; }
  if (ai == 26) { return 65536; }
  if (ai == 27) { return 4294967296; }
  return 0xffffffffffffffff;
}

u64 cbor_encode_head(u64 dst, u64 dst_cap, u64 mt, u64 val) {
  if (cbor_head_arg_ok(mt, val) == 0) { return 0xffffffffffffffff; }
  u64 need = cbor_head_len(val);
  if (dst_cap < need) { return 0xffffffffffffffff; }
  u64 m = mt << 5;
  if (need == 1) {
    ((u8 *)dst)[0] = (u8)(m | val);
    return 1;
  }
  if (need == 2) {
    ((u8 *)dst)[0] = (u8)(m | 24);
    ((u8 *)dst)[1] = (u8)(val & 255);
    return 2;
  }
  if (need == 3) {
    ((u8 *)dst)[0] = (u8)(m | 25);
    ((u8 *)dst)[1] = (u8)((val >> 8) & 255);
    ((u8 *)dst)[2] = (u8)(val & 255);
    return 3;
  }
  if (need == 5) {
    ((u8 *)dst)[0] = (u8)(m | 26);
    ((u8 *)dst)[1] = (u8)((val >> 24) & 255);
    ((u8 *)dst)[2] = (u8)((val >> 16) & 255);
    ((u8 *)dst)[3] = (u8)((val >> 8) & 255);
    ((u8 *)dst)[4] = (u8)(val & 255);
    return 5;
  }
  ((u8 *)dst)[0] = (u8)(m | 27);
  ((u8 *)dst)[1] = (u8)((val >> 56) & 255);
  ((u8 *)dst)[2] = (u8)((val >> 48) & 255);
  ((u8 *)dst)[3] = (u8)((val >> 40) & 255);
  ((u8 *)dst)[4] = (u8)((val >> 32) & 255);
  ((u8 *)dst)[5] = (u8)((val >> 24) & 255);
  ((u8 *)dst)[6] = (u8)((val >> 16) & 255);
  ((u8 *)dst)[7] = (u8)((val >> 8) & 255);
  ((u8 *)dst)[8] = (u8)(val & 255);
  return 9;
}

u64 cbor_read_be(u64 src, u64 off, u64 k) {
  u64 v = 0;
  u64 j = 0;
  while (j < k) {
    v = (v << 8) | (u64)(((u8 *)src)[off + j]);
    j = j + 1;
  }
  return v;
}

u64 cbor_copy_range(u64 dst, u64 dst_off, u64 src, u64 src_off, u64 len) {
  u64 i = 0;
  while (i < len) {
    ((u8 *)dst)[dst_off + i] = ((u8 *)src)[src_off + i];
    i = i + 1;
  }
  return len;
}

u64 cbor_decode_head(u64 src, u64 src_len, u64 out_mt_val) {
  if (src_len == 0) { return 0xffffffffffffffff; }
  u64 ib = (u64)(((u8 *)src)[0]);
  u64 mt = ib >> 5;
  u64 ai = ib & 31;
  if (ai < 24) {
    ((u64 *)out_mt_val)[0] = mt;
    ((u64 *)out_mt_val)[1] = ai;
    return 1;
  }
  u64 k = cbor_ext_len(ai);
  if (k == 0) { return 0xffffffffffffffff; }
  u64 min_v = cbor_ext_min(mt, ai);
  if (min_v == 0xffffffffffffffff) { return 0xffffffffffffffff; }
  if (src_len - 1 < k) { return 0xffffffffffffffff; }
  u64 v = cbor_read_be(src, 1, k);
  if (v < min_v) { return 0xffffffffffffffff; }
  ((u64 *)out_mt_val)[0] = mt;
  ((u64 *)out_mt_val)[1] = v;
  return 1 + k;
}

u64 cbor_utf8_step(u64 state, u64 b) {
  u64 hi = b >> 4ULL;
  u64 base = (13133678630146146304ULL >> (hi << 2ULL)) & 15ULL;
  u64 dC0 = (u64)((b >> 1ULL) == 96ULL) * 7ULL;
  u64 dE0 = (u64)(b == 224ULL);
  u64 dED = (u64)(b == 237ULL);
  u64 dF0 = (u64)(b == 240ULL) * 3ULL;
  u64 dF1 = (u64)((b - 241ULL) < 3ULL) * 2ULL;
  u64 dF4 = (u64)(b == 244ULL);
  u64 cls = base + dC0 - dE0 + dED - dF0 - dF1 - dF4;
  u64 s0Next = (26896482046224ULL >> (cls << 2ULL)) & 15ULL;
  u64 isc = (u64)((cls - 1ULL) < 3ULL);
  u64 cmask = ((1ULL << (cls & 3ULL)) >> 1ULL) * isc;
  u64 ok = (u64)(((33148864ULL >> (state * 3ULL)) & cmask) != 0ULL);
  u64 validNext = (13742776336ULL >> (state << 2ULL)) & 3ULL;
  u64 non0Next = 1ULL ^ (ok * (validNext ^ 1ULL));
  u64 is0 = (u64)(state == 0ULL);
  return is0 * s0Next + (1ULL - is0) * non0Next;
}

u64 cbor_utf8_range(u64 buf, u64 off, u64 len) {
  u64 state = 0;
  u64 i = 0;
  while (i < len) {
    u64 b = (u64)(((u8 *)buf)[off + i]);
    state = cbor_utf8_step(state, b);
    if (state == 1) { return 0; }
    i = i + 1;
  }
  if (state == 0) { return 1; }
  return 0;
}

u64 cbor_utf8_ok(u64 buf, u64 len) {
  return cbor_utf8_range(buf, 0, len);
}

u64 cbor_encode_bytes(u64 src, u64 src_len, u64 dst, u64 dst_cap, u64 is_text) {
  if (is_text != 0) {
    if (cbor_utf8_range(src, 0, src_len) == 0) {
      return 0xffffffffffffffff;
    }
    u64 need = cbor_head_len(src_len);
    if (dst_cap < need) { return 0xffffffffffffffff; }
    if (dst_cap - need < src_len) { return 0xffffffffffffffff; }
    u64 hlen = cbor_encode_head(dst, dst_cap, 3, src_len);
    if (hlen == 0xffffffffffffffff) { return 0xffffffffffffffff; }
    cbor_copy_range(dst, hlen, src, 0, src_len);
    return hlen + src_len;
  }
  u64 need = cbor_head_len(src_len);
  if (dst_cap < need) { return 0xffffffffffffffff; }
  if (dst_cap - need < src_len) { return 0xffffffffffffffff; }
  u64 hlen = cbor_encode_head(dst, dst_cap, 2, src_len);
  if (hlen == 0xffffffffffffffff) { return 0xffffffffffffffff; }
  cbor_copy_range(dst, hlen, src, 0, src_len);
  return hlen + src_len;
}

u64 cbor_is_bytes_mt(u64 mt) {
  if (mt == 2) { return 1; }
  if (mt == 3) { return 1; }
  return 0;
}

u64 cbor_bytes_copy(u64 src, u64 hlen, u64 val, u64 dst, u64 expected_mt) {
  if (expected_mt == 3) {
    if (cbor_utf8_range(src, hlen, val) == 0) {
      return 0xffffffffffffffff;
    }
  }
  cbor_copy_range(dst, 0, src, hlen, val);
  return val;
}

u64 cbor_decode_bytes(u64 src, u64 src_len, u64 dst, u64 dst_cap, u64 expected_mt) {
  if (cbor_is_bytes_mt(expected_mt) == 0) { return 0xffffffffffffffff; }
  if (src_len == 0) { return 0xffffffffffffffff; }
  u64 ib = (u64)(((u8 *)src)[0]);
  u64 mt = ib >> 5;
  u64 ai = ib & 31;
  if (mt != expected_mt) { return 0xffffffffffffffff; }
  if (ai < 24) {
    if (src_len - 1 != ai) { return 0xffffffffffffffff; }
    if (dst_cap < ai) { return 0xffffffffffffffff; }
    return cbor_bytes_copy(src, 1, ai, dst, expected_mt);
  }
  u64 k = cbor_ext_len(ai);
  if (k == 0) { return 0xffffffffffffffff; }
  if (src_len - 1 < k) { return 0xffffffffffffffff; }
  u64 val = cbor_read_be(src, 1, k);
  u64 min_v = cbor_ext_min(mt, ai);
  if (val < min_v) { return 0xffffffffffffffff; }
  u64 hlen = 1 + k;
  if (src_len - hlen != val) { return 0xffffffffffffffff; }
  if (dst_cap < val) { return 0xffffffffffffffff; }
  return cbor_bytes_copy(src, hlen, val, dst, expected_mt);
}

u64 cbor_f16_ok(u64 fbits) {
  u64 mag = fbits & 0x7fff;
  if (mag > 0x7c00) {
    if (fbits == 0x7e00) { return 1; }
    return 0;
  }
  return 1;
}

u64 cbor_f32_ok(u64 fbits) {
  u64 u = fbits & 0x7fffffff;
  if (u > 0x7f800000) { return 0; }
  if (u == 0) { return 0; }
  if (u == 0x7f800000) { return 0; }
  u64 exp32 = u >> 23;
  u64 mant32 = u & 0x7fffff;
  if (exp32 < 103) { return 1; }
  if (exp32 > 142) { return 1; }
  if (exp32 >= 113) {
    if ((mant32 & 0x1fff) == 0) { return 0; }
    return 1;
  }
  u64 sh = 126 - exp32;
  u64 mask = (((u64)1) << sh) - 1;
  if ((mant32 & mask) == 0) { return 0; }
  return 1;
}

u64 cbor_f64_ok(u64 fbits) {
  u64 u = fbits & 0x7fffffffffffffff;
  if (u > 0x7ff0000000000000) { return 0; }
  if (u == 0) { return 0; }
  if (u == 0x7ff0000000000000) { return 0; }
  u64 exp64 = u >> 52;
  u64 mant64 = u & 0x000fffffffffffff;
  if (exp64 < 874) { return 1; }
  if (exp64 > 1150) { return 1; }
  if (exp64 >= 897) {
    if ((mant64 & 0x1fffffff) == 0) { return 0; }
    return 1;
  }
  u64 sh = 926 - exp64;
  u64 mask = (((u64)1) << sh) - 1;
  if ((mant64 & mask) == 0) { return 0; }
  return 1;
}

u64 cbor_float_ok(u64 ai, u64 fbits) {
  if (ai == 25) { return cbor_f16_ok(fbits); }
  if (ai == 26) { return cbor_f32_ok(fbits); }
  if (ai == 27) { return cbor_f64_ok(fbits); }
  return 0;
}

u64 cbor_u64_min(u64 a, u64 b) {
  if (b < a) { return b; }
  return a;
}

u64 cbor_lex_lt(u64 src, u64 s1, u64 e1, u64 s2, u64 e2) {
  u64 l1 = e1 - s1;
  u64 l2 = e2 - s2;
  u64 n = cbor_u64_min(l1, l2);
  u64 i = 0;
  while (i < n) {
    u64 b1 = (u64)(((u8 *)src)[s1 + i]);
    u64 b2 = (u64)(((u8 *)src)[s2 + i]);
    if (b1 < b2) { return 1; }
    if (b1 > b2) { return 0; }
    i = i + 1;
  }
  if (l1 < l2) { return 1; }
  return 0;
}

u64 cbor_pop_frames(u64 src, u64 pos, u64 work, u64 sp) {
  while (sp > 0) {
    u64 idx = (sp - 1) * 5;
    u64 kind = ((u64 *)work)[idx + 0];
    u64 rem = ((u64 *)work)[idx + 1];
    if (kind == 0) {
      if (rem > 1) {
        ((u64 *)work)[idx + 1] = rem - 1;
        return sp;
      }
      sp = sp - 1;
    } else if (kind == 1) {
      u64 cstart = ((u64 *)work)[idx + 4];
      ((u64 *)work)[idx + 0] = 3;
      ((u64 *)work)[idx + 2] = cstart;
      ((u64 *)work)[idx + 3] = pos;
      return sp;
    } else if (kind == 2) {
      u64 ps = ((u64 *)work)[idx + 2];
      u64 pe = ((u64 *)work)[idx + 3];
      u64 cs = ((u64 *)work)[idx + 4];
      if (cbor_lex_lt(src, ps, pe, cs, pos) == 0) {
        return 0xffffffffffffffff;
      }
      ((u64 *)work)[idx + 0] = 3;
      ((u64 *)work)[idx + 2] = cs;
      ((u64 *)work)[idx + 3] = pos;
      return sp;
    } else {
      if (rem > 1) {
        ((u64 *)work)[idx + 0] = 2;
        ((u64 *)work)[idx + 1] = rem - 1;
        ((u64 *)work)[idx + 4] = pos;
        return sp;
      }
      sp = sp - 1;
    }
  }
  return 0;
}

u64 cbor_det_head_valid(u64 src, u64 pos, u64 src_len) {
  if (pos >= src_len) { return 0; }
  u64 ib = (u64)(((u8 *)src)[pos]);
  u64 mt = ib >> 5;
  u64 ai = ib & 31;
  if (ai < 24) { return 1; }
  u64 k = cbor_ext_len(ai);
  if (k == 0) { return 0; }
  if (src_len - pos - 1 < k) { return 0; }
  u64 val = cbor_read_be(src, pos + 1, k);
  if (mt == 7) {
    if (ai == 24) {
      if (val < 32) { return 0; }
      return 1;
    }
    return cbor_float_ok(ai, val);
  }
  u64 min_v = cbor_ext_min(mt, ai);
  if (val < min_v) { return 0; }
  return 1;
}

u64 cbor_det_head_p1(u64 src, u64 pos) {
  u64 ai = ((u64)(((u8 *)src)[pos])) & 31;
  return pos + 1 + cbor_ext_len(ai);
}

u64 cbor_det_head_val(u64 src, u64 pos) {
  u64 ai = ((u64)(((u8 *)src)[pos])) & 31;
  if (ai < 24) { return ai; }
  return cbor_read_be(src, pos + 1, cbor_ext_len(ai));
}

u64 cbor_is_scalar_mt(u64 mt) {
  if (mt <= 1) { return 1; }
  if (mt == 7) { return 1; }
  return 0;
}

u64 cbor_push_frame(u64 work, u64 sp, u64 kind, u64 rem, u64 cstart) {
  u64 idx = sp * 5;
  ((u64 *)work)[idx + 0] = kind;
  ((u64 *)work)[idx + 1] = rem;
  ((u64 *)work)[idx + 2] = 0;
  ((u64 *)work)[idx + 3] = 0;
  ((u64 *)work)[idx + 4] = cstart;
  return sp + 1;
}

u64 cbor_validate_det(u64 src, u64 src_len, u64 work, u64 work_cap) {
  if (src_len == 0) { return 0; }
  u64 max_depth = work_cap / 40;
  u64 pos = 0;
  u64 sp = 0;
  while (pos < src_len) {
    if (cbor_det_head_valid(src, pos, src_len) == 0) { return 0; }
    u64 ib = (u64)(((u8 *)src)[pos]);
    u64 mt = ib >> 5;
    u64 p1 = cbor_det_head_p1(src, pos);
    u64 val = cbor_det_head_val(src, pos);
    if (cbor_is_scalar_mt(mt) != 0) {
      sp = cbor_pop_frames(src, p1, work, sp);
      pos = p1;
      if (sp == 0xffffffffffffffff) { return 0; }
      if (sp == 0) {
        if (pos == src_len) { return 1; }
        return 0;
      }
    } else if (mt == 2) {
      if (val > src_len - p1) { return 0; }
      u64 p2 = p1 + val;
      sp = cbor_pop_frames(src, p2, work, sp);
      pos = p2;
      if (sp == 0xffffffffffffffff) { return 0; }
      if (sp == 0) {
        if (pos == src_len) { return 1; }
        return 0;
      }
    } else if (mt == 3) {
      if (val > src_len - p1) { return 0; }
      if (cbor_utf8_range(src, p1, val) == 0) { return 0; }
      u64 p2 = p1 + val;
      sp = cbor_pop_frames(src, p2, work, sp);
      pos = p2;
      if (sp == 0xffffffffffffffff) { return 0; }
      if (sp == 0) {
        if (pos == src_len) { return 1; }
        return 0;
      }
    } else if (mt == 4) {
      if (val == 0) {
        sp = cbor_pop_frames(src, p1, work, sp);
        pos = p1;
        if (sp == 0xffffffffffffffff) { return 0; }
        if (sp == 0) {
          if (pos == src_len) { return 1; }
          return 0;
        }
      } else {
        if (val > src_len - p1) { return 0; }
        if (sp >= max_depth) { return 0; }
        sp = cbor_push_frame(work, sp, 0, val, 0);
        pos = p1;
      }
    } else if (mt == 5) {
      if (val == 0) {
        sp = cbor_pop_frames(src, p1, work, sp);
        pos = p1;
        if (sp == 0xffffffffffffffff) { return 0; }
        if (sp == 0) {
          if (pos == src_len) { return 1; }
          return 0;
        }
      } else {
        if (val > ((src_len - p1) >> 1)) { return 0; }
        if (sp >= max_depth) { return 0; }
        sp = cbor_push_frame(work, sp, 1, val, p1);
        pos = p1;
      }
    } else if (mt == 6) {
      if (p1 >= src_len) { return 0; }
      if (sp >= max_depth) { return 0; }
      sp = cbor_push_frame(work, sp, 0, 1, 0);
      pos = p1;
    } else {
      return 0;
    }
  }
  return 0;
}
"
end

@[expose] public section

run_cmd
  LeanQbe.T.Frontend.C0.elabC0Module (some `cbor) cborSrc
    (forceExpose := true) (emitWf := false) (pruneInline := true)

/-- QBE module containing the zero-alloc deterministic CBOR codec functions. -/
def cborModule : LeanQbe.T.Module :=
  { fns := cbor_fns, externs := [], exits := [] }

end

public section

#guard cborModule.checkAcyclic == true
#guard cborModule.externs.isEmpty
#guard cborModule.exits.isEmpty
#guard cborModule.fns.all (fun f => f.as.length <= 6)

end

end LeanQbe.T.Examples.Codecs
