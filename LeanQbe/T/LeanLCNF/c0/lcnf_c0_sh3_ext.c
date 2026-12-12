/*
 * Pure acyclic C0 runtime extension for Self-Hosting Wave A3 (SH-3):
 *   - Hash & MurmurHash64A: `lcnf_mix_hash`, `lcnf_string_hash`, `lcnf_slice_hash`, `lcnf_ba_hash`
 *   - String <-> ByteArray & UTF-8 validation: `lcnf_string_to_ba`, `lcnf_ba_validate_utf8`,
 *     `lcnf_string_of_ba`
 *   - Slice & ByteArray copy/compare: `lcnf_ba_copy_slice`, `lcnf_string_memcmp`
 *   - String.Pos / String.Internal ops: `lcnf_string_utf8_set`, `lcnf_string_utf8_prev`,
 *     `lcnf_string_offset_of_pos`, `lcnf_string_pos_of`, `lcnf_string_pushn`,
 *     `lcnf_string_is_prefix_of`
 *   - Signed Int64..Int8 conversions & ops: `lcnf_int64_of_int`, `lcnf_sint_to_int`,
 *     `lcnf_int64_bin`
 *   - Diagnostic panic: `lcnf_panic_core`
 *
 * All functions have <= 6 arguments (SysV x86-64 & AAPCS64 Arm64 register-only calls),
 * zero recursion, zero alloca, and zero shift/signed-overflow C99 UB.
 */

#include "lcnf_c0_rt.h"

#ifndef LCNF_C0_SH4_ONLY

extern void lcnf_panic(u64 rt, u64 code);
extern void r2_inc_obj(u64 o);
extern void r2_dec_obj(u64 rt, u64 o);
extern void r2_mem_copy_bytes(u64 dst, u64 src, u64 len);
extern u64 r2_cmp_byte_slices(u64 ap, u64 la, u64 bp, u64 lb);
extern u64 r2_alloc_sarray(u64 rt, u64 size, u64 cap);
extern u64 r2b_str_alloc_cap(u64 rt, u64 cap, u64 size, u64 length);
extern u64 r2b_utf8_len(u64 cp);
extern u64 r2b_utf8_write(u64 dst, u64 cp);
extern u64 r2b_utf8_decode_step(u64 data, u64 sz, u64 idx);
extern u64 r2b_utf8_decode_cp(u64 data, u64 sz, u64 idx);
extern void lcnf_host_panic_msg(u64 msg_ptr, u64 msg_len);

/* ---- 1. 64-bit MixHash & MurmurHash64A (seed = 11, matching Lean 4 `lean_string_hash`) ---- */

u64 lcnf_mix_hash(u64 rt, u64 h, u64 k) {
  u64 m = 0xc6a4a7935bd1e995ULL;
  u64 k1 = k * m;
  u64 k2 = k1 ^ (k1 >> 47ULL);
  u64 k3 = k2 ^ m;
  u64 h1 = (h ^ k3) * m;
  return h1;
}

u64 sh3_read_le64(u64 p) {
  u64 b0 = (u64)(*(u8 *)(p + 0ULL));
  u64 b1 = (u64)(*(u8 *)(p + 1ULL)) << 8ULL;
  u64 b2 = (u64)(*(u8 *)(p + 2ULL)) << 16ULL;
  u64 b3 = (u64)(*(u8 *)(p + 3ULL)) << 24ULL;
  u64 b4 = (u64)(*(u8 *)(p + 4ULL)) << 32ULL;
  u64 b5 = (u64)(*(u8 *)(p + 5ULL)) << 40ULL;
  u64 b6 = (u64)(*(u8 *)(p + 6ULL)) << 48ULL;
  u64 b7 = (u64)(*(u8 *)(p + 7ULL)) << 56ULL;
  return b0 | b1 | b2 | b3 | b4 | b5 | b6 | b7;
}

u64 sh3_murmur64a(u64 data, u64 len, u64 seed) {
  u64 m = 0xc6a4a7935bd1e995ULL;
  u64 h = seed ^ (len * m);
  u64 nblocks = len >> 3ULL;
  u64 bi = 0ULL;
  while (bi < nblocks) {
    u64 k = sh3_read_le64(data + 8ULL * bi);
    k = k * m;
    k = k ^ (k >> 47ULL);
    k = k * m;
    h = h ^ k;
    h = h * m;
    bi = bi + 1ULL;
  }
  u64 tail = data + 8ULL * nblocks;
  u64 rem = len & 7ULL;
  if (rem >= 7ULL) {
    h = h ^ ((u64)(*(u8 *)(tail + 6ULL)) << 48ULL);
  }
  if (rem >= 6ULL) {
    h = h ^ ((u64)(*(u8 *)(tail + 5ULL)) << 40ULL);
  }
  if (rem >= 5ULL) {
    h = h ^ ((u64)(*(u8 *)(tail + 4ULL)) << 32ULL);
  }
  if (rem >= 4ULL) {
    h = h ^ ((u64)(*(u8 *)(tail + 3ULL)) << 24ULL);
  }
  if (rem >= 3ULL) {
    h = h ^ ((u64)(*(u8 *)(tail + 2ULL)) << 16ULL);
  }
  if (rem >= 2ULL) {
    h = h ^ ((u64)(*(u8 *)(tail + 1ULL)) << 8ULL);
  }
  if (rem >= 1ULL) {
    h = h ^ (u64)(*(u8 *)tail);
    h = h * m;
  }
  h = h ^ (h >> 47ULL);
  h = h * m;
  h = h ^ (h >> 47ULL);
  return h;
}

u64 lcnf_string_hash(u64 rt, u64 s) {
  u64 sz = *(u64 *)(s + 8ULL) - 1ULL;
  return sh3_murmur64a(s + 32ULL, sz, 11ULL);
}

u64 lcnf_slice_hash(u64 rt, u64 sl) {
  u64 str = *(u64 *)(sl + 8ULL);
  u64 start_v = *(u64 *)(sl + 16ULL);
  u64 end_v = *(u64 *)(sl + 24ULL);
  u64 sz = *(u64 *)(str + 8ULL) - 1ULL;
  u64 b = sz;
  if ((start_v & 1ULL) != 0ULL) {
    b = start_v >> 1ULL;
    if (b > sz) {
      b = sz;
    }
  }
  u64 e = sz;
  if ((end_v & 1ULL) != 0ULL) {
    e = end_v >> 1ULL;
    if (e > sz) {
      e = sz;
    }
  }
  if (e < b) {
    e = b;
  }
  return sh3_murmur64a(str + 32ULL + b, e - b, 11ULL);
}

u64 lcnf_ba_hash(u64 rt, u64 ba) {
  u64 sz = *(u64 *)(ba + 8ULL);
  return sh3_murmur64a(ba + 24ULL, sz, 11ULL);
}

/* ---- 2. String <-> ByteArray & RFC 3629 UTF-8 Validation ---- */

u64 lcnf_string_to_ba(u64 rt, u64 s) {
  u64 sz = *(u64 *)(s + 8ULL) - 1ULL;
  u64 ba = r2_alloc_sarray(rt, sz, sz);
  r2_mem_copy_bytes(ba + 24ULL, s + 32ULL, sz);
  r2_dec_obj(rt, s);
  return ba;
}

u64 lcnf_ba_validate_utf8(u64 rt, u64 ba) {
  u64 sz = *(u64 *)(ba + 8ULL);
  u64 data = ba + 24ULL;
  u64 i = 0ULL;
  while (i < sz) {
    u64 b0 = (u64)(*(u8 *)(data + i));
    if (b0 <= 0x7fULL) {
      i = i + 1ULL;
    } else if (b0 >= 0xc2ULL && b0 <= 0xdfULL) {
      if (sz - i < 2ULL) {
        return 0ULL;
      }
      u64 b1 = (u64)(*(u8 *)(data + i + 1ULL));
      if ((b1 & 0xc0ULL) != 0x80ULL) {
        return 0ULL;
      }
      i = i + 2ULL;
    } else if (b0 >= 0xe0ULL && b0 <= 0xefULL) {
      if (sz - i < 3ULL) {
        return 0ULL;
      }
      u64 b1 = (u64)(*(u8 *)(data + i + 1ULL));
      u64 b2 = (u64)(*(u8 *)(data + i + 2ULL));
      if ((b1 & 0xc0ULL) != 0x80ULL || (b2 & 0xc0ULL) != 0x80ULL) {
        return 0ULL;
      }
      if (b0 == 0xe0ULL && b1 < 0xa0ULL) {
        return 0ULL;
      }
      if (b0 == 0xedULL && b1 >= 0xa0ULL) {
        return 0ULL;
      }
      i = i + 3ULL;
    } else if (b0 >= 0xf0ULL && b0 <= 0xf4ULL) {
      if (sz - i < 4ULL) {
        return 0ULL;
      }
      u64 b1 = (u64)(*(u8 *)(data + i + 1ULL));
      u64 b2 = (u64)(*(u8 *)(data + i + 2ULL));
      u64 b3 = (u64)(*(u8 *)(data + i + 3ULL));
      if ((b1 & 0xc0ULL) != 0x80ULL || (b2 & 0xc0ULL) != 0x80ULL || (b3 & 0xc0ULL) != 0x80ULL) {
        return 0ULL;
      }
      if (b0 == 0xf0ULL && b1 < 0x90ULL) {
        return 0ULL;
      }
      if (b0 == 0xf4ULL && b1 >= 0x90ULL) {
        return 0ULL;
      }
      i = i + 4ULL;
    } else {
      return 0ULL;
    }
  }
  return 1ULL;
}

u64 sh3_utf8_count_codepoints(u64 data, u64 sz) {
  u64 cnt = 0ULL;
  u64 pos = 0ULL;
  while (pos < sz) {
    u64 st = r2b_utf8_decode_step(data, sz, pos);
    pos = pos + st;
    cnt = cnt + 1ULL;
  }
  return cnt;
}

u64 lcnf_string_of_ba(u64 rt, u64 ba) {
  u64 sz = *(u64 *)(ba + 8ULL);
  if (sz >= 268435415ULL) {
    lcnf_panic(rt, 2ULL);
    return 0ULL;
  }
  u64 clen = sh3_utf8_count_codepoints(ba + 24ULL, sz);
  u64 dst = r2b_str_alloc_cap(rt, sz + 1ULL, sz, clen);
  r2_mem_copy_bytes(dst + 32ULL, ba + 24ULL, sz);
  r2_dec_obj(rt, ba);
  return dst;
}

/* ---- 3. ByteArray.copySlice & String.Slice.Pattern.Internal.memcmpStr ---- */

void sh3_mem_move_bytes(u64 dst, u64 src, u64 len) {
  if (len == 0ULL || dst == src) {
    return;
  }
  if (dst < src) {
    u64 i = 0ULL;
    while (i < len) {
      u8 b = *(u8 *)(src + i);
      *(u8 *)(dst + i) = b;
      i = i + 1ULL;
    }
  } else {
    u64 j = len;
    while (j > 0ULL) {
      j = j - 1ULL;
      u8 b = *(u8 *)(src + j);
      *(u8 *)(dst + j) = b;
    }
  }
}

u64 sh3_unbox_clamped(u64 v, u64 lim) {
  if ((v & 1ULL) == 0ULL) {
    return lim;
  }
  u64 u = v >> 1ULL;
  if (u > lim) {
    return lim;
  }
  return u;
}

u64 lcnf_ba_copy_slice(u64 rt, u64 src, u64 src_off_v, u64 dest, u64 dest_off_v, u64 len_v) {
  LcnfC0Rt *r = (LcnfC0Rt *)rt;
  u64 exact = r->extra_args[0ULL] & 1ULL;
  u64 src_sz = *(u64 *)(src + 8ULL);
  u64 dest_sz = *(u64 *)(dest + 8ULL);
  u64 dest_cap = *(u64 *)(dest + 16ULL);
  u64 soff = sh3_unbox_clamped(src_off_v, src_sz);
  u64 doff = sh3_unbox_clamped(dest_off_v, dest_sz);
  u64 avail = src_sz - soff;
  u64 cnt = sh3_unbox_clamped(len_v, avail);
  r2_dec_obj(rt, src_off_v);
  r2_dec_obj(rt, dest_off_v);
  r2_dec_obj(rt, len_v);
  if (cnt == 0ULL) {
    return dest;
  }
  if (doff > 268435416ULL || cnt > 268435416ULL - doff) {
    lcnf_panic(rt, 2ULL);
    return 0ULL;
  }
  u64 new_sz = dest_sz;
  if (doff + cnt > new_sz) {
    new_sz = doff + cnt;
  }
  u64 dhdr = *(u64 *)dest;
  u64 drc = dhdr & 0xffffffffULL;
  if (drc == 1ULL && new_sz <= dest_cap) {
    sh3_mem_move_bytes(dest + 24ULL + doff, src + 24ULL + soff, cnt);
    *(u64 *)(dest + 8ULL) = new_sz;
    return dest;
  }
  u64 new_cap = new_sz;
  if (exact == 0ULL && new_sz > dest_cap) {
    if (new_sz <= 134217708ULL) {
      new_cap = new_sz * 2ULL;
    } else {
      new_cap = 268435416ULL;
    }
  }
  u64 out = r2_alloc_sarray(rt, new_sz, new_cap);
  r2_mem_copy_bytes(out + 24ULL, dest + 24ULL, doff);
  r2_mem_copy_bytes(out + 24ULL + doff, src + 24ULL + soff, cnt);
  if (doff + cnt < dest_sz) {
    u64 tail_off = doff + cnt;
    r2_mem_copy_bytes(out + 24ULL + tail_off, dest + 24ULL + tail_off, dest_sz - tail_off);
  }
  r2_dec_obj(rt, dest);
  return out;
}

u64 lcnf_string_memcmp(u64 rt, u64 s1, u64 s2, u64 lstart_v, u64 rstart_v, u64 len_v) {
  u64 sz1 = *(u64 *)(s1 + 8ULL) - 1ULL;
  u64 sz2 = *(u64 *)(s2 + 8ULL) - 1ULL;
  if ((lstart_v & 1ULL) == 0ULL || (rstart_v & 1ULL) == 0ULL || (len_v & 1ULL) == 0ULL) {
    return 0ULL;
  }
  u64 ls = lstart_v >> 1ULL;
  u64 rs = rstart_v >> 1ULL;
  u64 ln = len_v >> 1ULL;
  if (ls > sz1 || rs > sz2) {
    return 0ULL;
  }
  if (ln > sz1 - ls || ln > sz2 - rs) {
    return 0ULL;
  }
  u64 ord = r2_cmp_byte_slices(s1 + 32ULL + ls, ln, s2 + 32ULL + rs, ln);
  if (ord == 1ULL) {
    return 1ULL;
  }
  return 0ULL;
}

/* ---- 4. String.Pos.{Raw.set, set, Raw.prev} & String.Internal.{offsetOfPos,posOf,pushn} ---- */

u64 lcnf_string_utf8_set(u64 rt, u64 s, u64 idx_v, u64 c, u64 own_idx) {
  u64 sz = *(u64 *)(s + 8ULL) - 1ULL;
  u64 len = *(u64 *)(s + 24ULL);
  if ((idx_v & 1ULL) == 0ULL) {
    if (own_idx != 0ULL) {
      r2_dec_obj(rt, idx_v);
    }
    return s;
  }
  u64 idx = idx_v >> 1ULL;
  if (idx >= sz) {
    return s;
  }
  u64 b0 = (u64)(*(u8 *)(s + 32ULL + idx));
  if ((b0 & 0xc0ULL) == 0x80ULL) {
    return s;
  }
  u64 cp = c & 0xffffffffULL;
  u64 old_w = r2b_utf8_decode_step(s + 32ULL, sz, idx);
  u64 new_w = r2b_utf8_len(cp);
  u64 hdr = *(u64 *)s;
  u64 rc = hdr & 0xffffffffULL;
  if (rc == 1ULL && old_w == new_w) {
    r2b_utf8_write(s + 32ULL + idx, cp);
    return s;
  }
  u64 rem_sz = sz - (idx + old_w);
  if (idx + new_w >= 268435415ULL - rem_sz) {
    lcnf_panic(rt, 2ULL);
    return 0ULL;
  }
  u64 new_sz = idx + new_w + rem_sz;
  u64 dst = r2b_str_alloc_cap(rt, new_sz + 1ULL, new_sz, len);
  r2_mem_copy_bytes(dst + 32ULL, s + 32ULL, idx);
  r2b_utf8_write(dst + 32ULL + idx, cp);
  r2_mem_copy_bytes(dst + 32ULL + idx + new_w, s + 32ULL + idx + old_w, rem_sz);
  r2_dec_obj(rt, s);
  return dst;
}

u64 lcnf_string_utf8_prev(u64 rt, u64 s, u64 idx_v) {
  u64 sz = *(u64 *)(s + 8ULL) - 1ULL;
  if ((idx_v & 1ULL) == 0ULL) {
    return 1ULL;
  }
  u64 i = idx_v >> 1ULL;
  if (i == 0ULL) {
    return 1ULL;
  }
  if (i > sz) {
    return ((i - 1ULL) << 1ULL) | 1ULL;
  }
  i = i - 1ULL;
  u64 steps = 0ULL;
  while (i > 0ULL && steps < 3ULL) {
    u64 b = (u64)(*(u8 *)(s + 32ULL + i));
    if ((b & 0xc0ULL) != 0x80ULL) {
      break;
    }
    i = i - 1ULL;
    steps = steps + 1ULL;
  }
  return (i << 1ULL) | 1ULL;
}

u64 lcnf_string_offset_of_pos(u64 rt, u64 s, u64 pos_v) {
  u64 sz = *(u64 *)(s + 8ULL) - 1ULL;
  u64 lim = sh3_unbox_clamped(pos_v, sz);
  u64 cnt = 0ULL;
  u64 cur = 0ULL;
  while (cur < lim) {
    u64 st = r2b_utf8_decode_step(s + 32ULL, sz, cur);
    cur = cur + st;
    cnt = cnt + 1ULL;
  }
  r2_dec_obj(rt, s);
  r2_dec_obj(rt, pos_v);
  return (cnt << 1ULL) | 1ULL;
}

u64 lcnf_string_pos_of(u64 rt, u64 s, u64 c) {
  u64 sz = *(u64 *)(s + 8ULL) - 1ULL;
  u64 target = c & 0xffffffffULL;
  u64 cur = 0ULL;
  while (cur < sz) {
    u64 cp = r2b_utf8_decode_cp(s + 32ULL, sz, cur);
    if (cp == target) {
      break;
    }
    u64 st = r2b_utf8_decode_step(s + 32ULL, sz, cur);
    cur = cur + st;
  }
  r2_dec_obj(rt, s);
  return (cur << 1ULL) | 1ULL;
}

u64 lcnf_string_pushn(u64 rt, u64 s, u64 c, u64 n_v) {
  if ((n_v & 1ULL) == 0ULL) {
    r2_dec_obj(rt, n_v);
    r2_dec_obj(rt, s);
    lcnf_panic(rt, 2ULL);
    return 0ULL;
  }
  u64 cnt = n_v >> 1ULL;
  if (cnt == 0ULL) {
    return s;
  }
  u64 sz = *(u64 *)(s + 8ULL) - 1ULL;
  u64 cap = *(u64 *)(s + 16ULL);
  u64 len = *(u64 *)(s + 24ULL);
  u64 cp = c & 0xffffffffULL;
  u64 cw = r2b_utf8_len(cp);
  if (cnt >= 268435415ULL || cw * cnt >= 268435415ULL) {
    lcnf_panic(rt, 2ULL);
    return 0ULL;
  }
  u64 add_bytes = cw * cnt;
  if (sz >= 268435415ULL - add_bytes) {
    lcnf_panic(rt, 2ULL);
    return 0ULL;
  }
  u64 new_sz = sz + add_bytes;
  u64 hdr = *(u64 *)s;
  u64 rc = hdr & 0xffffffffULL;
  if (rc == 1ULL && new_sz + 1ULL <= cap) {
    u64 k = 0ULL;
    u64 p = s + 32ULL + sz;
    while (k < cnt) {
      r2b_utf8_write(p, cp);
      p = p + cw;
      k = k + 1ULL;
    }
    *(u8 *)(s + 32ULL + new_sz) = (u8)0ULL;
    *(u64 *)(s + 8ULL) = new_sz + 1ULL;
    *(u64 *)(s + 24ULL) = len + cnt;
    return s;
  }
  u64 dst = r2b_str_alloc_cap(rt, new_sz + 1ULL, new_sz, len + cnt);
  r2_mem_copy_bytes(dst + 32ULL, s + 32ULL, sz);
  u64 k2 = 0ULL;
  u64 p2 = dst + 32ULL + sz;
  while (k2 < cnt) {
    r2b_utf8_write(p2, cp);
    p2 = p2 + cw;
    k2 = k2 + 1ULL;
  }
  r2_dec_obj(rt, s);
  return dst;
}

u64 lcnf_string_is_prefix_of(u64 rt, u64 p, u64 s) {
  u64 sz_p = *(u64 *)(p + 8ULL) - 1ULL;
  u64 sz_s = *(u64 *)(s + 8ULL) - 1ULL;
  u64 res = 0ULL;
  if (sz_p <= sz_s) {
    u64 ord = r2_cmp_byte_slices(p + 32ULL, sz_p, s + 32ULL, sz_p);
    if (ord == 1ULL) {
      res = 1ULL;
    }
  }
  r2_dec_obj(rt, p);
  r2_dec_obj(rt, s);
  return res;
}

/* ---- 5. Signed Int64 / Int32 / Int16 / Int8 Conversions & Diagnostics ---- */

u64 lcnf_int64_of_int(u64 rt, u64 a) {
  if ((a & 1ULL) != 0ULL) {
    u64 u = a >> 1ULL;
    if ((a & 0x8000000000000000ULL) != 0ULL) {
      u = u | 0x8000000000000000ULL;
    }
    return u;
  }
  u64 hdr = *(u64 *)a;
  u64 sign = (hdr >> 48ULL) & 0xffULL;
  u64 nsz = (*(u64 *)(a + 8ULL)) >> 32ULL;
  u64 w0 = 0ULL;
  if (nsz > 0ULL) {
    w0 = *(u64 *)(a + 16ULL);
  }
  if (sign != 0ULL) {
    return 0ULL - w0;
  }
  return w0;
}

u64 lcnf_sint_to_int(u64 rt, u64 width, u64 a) {
  u64 v = a;
  if (width == 8ULL) {
    v = a & 0xffULL;
    if ((v & 0x80ULL) != 0ULL) {
      v = v | 0xffffffffffffff00ULL;
    }
  } else if (width == 16ULL) {
    v = a & 0xffffULL;
    if ((v & 0x8000ULL) != 0ULL) {
      v = v | 0xffffffffffff0000ULL;
    }
  } else {
    v = a & 0xffffffffULL;
    if ((v & 0x80000000ULL) != 0ULL) {
      v = v | 0xffffffff00000000ULL;
    }
  }
  return (v << 1ULL) | 1ULL;
}

u64 lcnf_int64_bin(u64 rt, u64 op, u64 a, u64 b) {
  if (op == 0ULL) {
    if (b == 0ULL) {
      return 0ULL;
    }
    if (a == 0x8000000000000000ULL && b == 0xffffffffffffffffULL) {
      return 0x8000000000000000ULL;
    }
    return (u64)((i64)a / (i64)b);
  }
  if (op == 1ULL) {
    if (b == 0ULL) {
      return a;
    }
    if (a == 0x8000000000000000ULL && b == 0xffffffffffffffffULL) {
      return 0ULL;
    }
    return (u64)((i64)a % (i64)b);
  }
  u64 sh = b & 63ULL;
  if (op == 2ULL) {
    return a << sh;
  }
  if (sh == 0ULL) {
    return a;
  }
  u64 lsr = a >> sh;
  if ((a & 0x8000000000000000ULL) != 0ULL) {
    u64 fill = (0ULL - 1ULL) << (64ULL - sh);
    return lsr | fill;
  }
  return lsr;
}

u64 lcnf_panic_core(u64 rt, u64 def_val, u64 msg) {
  u64 sz = *(u64 *)(msg + 8ULL) - 1ULL;
  lcnf_host_panic_msg(msg + 32ULL, sz);
  r2_dec_obj(rt, msg);
  r2_inc_obj(def_val);
  return def_val;
}

#endif /* !LCNF_C0_SH4_ONLY */

#ifdef LCNF_C0_SH4_EXT

/*
 * Self-Hosting Wave B1 (SH-4) String.Internal extensions:
 *   - `lcnf_string_is_empty(rt, s)`: `String.Internal.isEmpty` (`s : obj` owned -> `u8` `0`/`1`).
 *   - `lcnf_string_uget_byte(rt, s, idx)`: `String.Internal.ugetUTF8Byte` (`s : @& obj` borrowed).
 */

extern void r2_dec_obj(u64 rt, u64 o);

u64 lcnf_string_is_empty(u64 rt, u64 s) {
  u64 sz_with_nul = *(u64 *)(s + 8ULL);
  u64 res = (sz_with_nul <= 1ULL) ? 1ULL : 0ULL;
  r2_dec_obj(rt, s);
  return res;
}

u64 lcnf_string_uget_byte(u64 rt, u64 s, u64 idx) {
  u64 sz_with_nul = *(u64 *)(s + 8ULL);
  if (sz_with_nul <= 1ULL) {
    return 0ULL;
  }
  u64 sz = sz_with_nul - 1ULL;
  if (idx >= sz) {
    return 0ULL;
  }
  return (u64)(*(u8 *)(s + 32ULL + idx));
}

#endif /* LCNF_C0_SH4_EXT */
