/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Module
import LeanQbe.T.Frontend.C0.Elab
meta import LeanQbe.T.Frontend.C0.Elab

/-!
# Verified Systems Codecs in Extended C0 (`Codecs.Program`)

Pure zero-exit, acyclic, `<= 6`-argument Extended C0 implementations (`0` externs, `0` global
mutable state) of:
1. `crc32c_bytes(buf, len, work, work_len) -> u64`: Castagnoli CRC32C (`0x82F63B78`, RFC 3720)
   using Slicing-by-8 (`8 × 256 × u32 = 8192` bytes) in `work` when `work_len >= 8192`, falling back
   to branchless bitwise updates when `work_len < 8192`.
2. `lz4_compress_block(src, src_len, dst, dst_cap, work, work_len) -> u64`: LZ4 block compressor
   with a `4096 × u32` (`16384` bytes) hash table in `work` when `work_len >= 16384`, and valid
   literal-only LZ4 fallback when `work_len < 16384`.
3. `lz4_decompress_block(src, src_len, dst, dst_cap) -> u64`: bounds-checked LZ4 block
   decompressor returning `0xFFFFFFFFFFFFFFFF` on malformed/truncated/overflowing input.
4. `utf8_validate_bytes(buf, len) -> u64`: 16-byte + 8-byte SWAR ASCII fast-skip coupled with the
   branch-light register-packed Bjoern Hoehrmann 12-class 9-state UTF-8 DFA.

Elaborated with private `LeanQbe.T.Frontend.C0.Elab` (M3 firewall compliant) and `emitWf := false`
(`Func.Wf` theorems live in `Proofs.lean`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Codecs

open LeanQbe.T

section
private meta def codecsSrc : String := "
/* 1. Castagnoli CRC32C (0x82F63B78, RFC 3720) */
u32 crc32c_bit_byte(u32 crc, u8 b) {
  u32 c = crc ^ (u32)b;
  u64 k = 0ULL;
  while (k < 8ULL) {
    u32 mask = (u32)0U - (c & 1U);
    c = (c >> 1U) ^ (mask & 0x82F63B78U);
    k = k + 1ULL;
  }
  return c;
}

void crc32c_init_slice8(u32 *tbl) {
  u64 i = 0ULL;
  while (i < 256ULL) {
    tbl[i] = crc32c_bit_byte(0U, (u8)i);
    i = i + 1ULL;
  }
  u64 k = 1ULL;
  while (k < 8ULL) {
    u64 j = 0ULL;
    u64 base = k * 256ULL;
    u64 prev_base = base - 256ULL;
    while (j < 256ULL) {
      u32 prev = tbl[prev_base + j];
      tbl[base + j] = (prev >> 8U) ^ tbl[(u64)(prev & 255U)];
      j = j + 1ULL;
    }
    k = k + 1ULL;
  }
}

u32 crc32c_update_slice8(u32 crc, u8 *buf, u64 len, u32 *tbl) {
  u32 c = crc;
  u64 idx = 0ULL;
  while (len - idx >= 8ULL) {
    u64 q = *((u64 *)(buf + idx));
    u32 d0 = c ^ (u32)q;
    u32 d1 = (u32)(q >> 32ULL);
    c = tbl[1792ULL + (u64)(d0 & 255U)] ^
        tbl[1536ULL + (u64)((d0 >> 8U) & 255U)] ^
        tbl[1280ULL + (u64)((d0 >> 16U) & 255U)] ^
        tbl[1024ULL + (u64)(d0 >> 24U)] ^
        tbl[768ULL  + (u64)(d1 & 255U)] ^
        tbl[512ULL  + (u64)((d1 >> 8U) & 255U)] ^
        tbl[256ULL  + (u64)((d1 >> 16U) & 255U)] ^
        tbl[(u64)(d1 >> 24U)];
    idx = idx + 8ULL;
  }
  while (idx < len) {
    c = crc32c_bit_byte(c, buf[idx]);
    idx = idx + 1ULL;
  }
  return c;
}

u64 crc32c_bytes(u8 *buf, u64 len, u8 *work, u64 work_len) {
  u32 c = 0xFFFFFFFFU;
  if (work_len >= 8192ULL) {
    u32 *tbl = (u32 *)work;
    crc32c_init_slice8(tbl);
    c = crc32c_update_slice8(c, buf, len, tbl);
  } else {
    u64 i = 0ULL;
    while (i < len) {
      c = crc32c_bit_byte(c, buf[i]);
      i = i + 1ULL;
    }
  }
  return (u64)(c ^ 0xFFFFFFFFU);
}

/* 2. LZ4 Block Compressor & Decompressor */
u64 lz4_write_ext(u8 *dst, u64 pos, u64 n) {
  u64 p = pos;
  u64 rem = n;
  while (rem >= 255ULL) {
    dst[p] = (u8)255U;
    p = p + 1ULL;
    rem = rem - 255ULL;
  }
  dst[p] = (u8)rem;
  return p + 1ULL;
}

u64 lz4_emit_final(u8 *src, u64 anchor, u64 rem_len, u8 *dst, u64 out_pos) {
  u64 p = out_pos;
  u64 tok_lit = rem_len;
  if (tok_lit >= 15ULL) {
    tok_lit = 15ULL;
  }
  dst[p] = (u8)(tok_lit << 4ULL);
  p = p + 1ULL;
  if (rem_len >= 15ULL) {
    p = lz4_write_ext(dst, p, rem_len - 15ULL);
  }
  u64 i = 0ULL;
  while (i < rem_len) {
    dst[p + i] = src[anchor + i];
    i = i + 1ULL;
  }
  return p + rem_len;
}

u64 lz4_compress_block(u8 *src, u64 src_len, u8 *dst, u64 dst_cap,
                       u8 *work, u64 work_len) {
  if (src_len > 0x7E000000ULL) {
    return 0ULL;
  }
  u64 need = src_len + (src_len / 255ULL) + 16ULL;
  if (dst_cap < need) {
    return 0ULL;
  }
  if (src_len < 13ULL || work_len < 16384ULL) {
    return lz4_emit_final(src, 0ULL, src_len, dst, 0ULL);
  }
  u32 *htbl = (u32 *)work;
  u64 hi = 0ULL;
  while (hi < 4096ULL) {
    htbl[hi] = 0U;
    hi = hi + 1ULL;
  }
  u32 v0 = *((u32 *)src);
  u64 h0 = (u64)(((u32)(v0 * 2654435761U)) >> 20U);
  htbl[h0] = 0U;
  u64 limit = src_len - 5ULL;
  u64 anchor = 0ULL;
  u64 ip = 1ULL;
  u64 out_pos = 0ULL;
  while (ip < limit) {
    u32 vip = *((u32 *)(src + ip));
    u64 h = (u64)(((u32)(vip * 2654435761U)) >> 20U);
    u64 mref = (u64)htbl[h];
    htbl[h] = (u32)ip;
    u64 matched = 0ULL;
    if (mref < ip) {
      if (ip - mref < 65536ULL) {
        u32 vref = *((u32 *)(src + mref));
        if (vref == vip) {
          matched = 1ULL;
        }
      }
    }
    if (matched != 0ULL) {
      u64 m = 4ULL;
      u64 cont = 1ULL;
      while (cont != 0ULL) {
        if (ip + m < limit) {
          if (src[mref + m] == src[ip + m]) {
            m = m + 1ULL;
          } else {
            cont = 0ULL;
          }
        } else {
          cont = 0ULL;
        }
      }
      u64 off = ip - mref;
      u64 lit_len = ip - anchor;
      u64 lit_base = lit_len;
      if (lit_base >= 15ULL) {
        lit_base = 15ULL;
      }
      u64 ml_adj = m - 4ULL;
      u64 ml_base = ml_adj;
      if (ml_base >= 15ULL) {
        ml_base = 15ULL;
      }
      dst[out_pos] = (u8)((lit_base << 4ULL) | ml_base);
      out_pos = out_pos + 1ULL;
      if (lit_len >= 15ULL) {
        out_pos = lz4_write_ext(dst, out_pos, lit_len - 15ULL);
      }
      u64 li = 0ULL;
      while (li < lit_len) {
        dst[out_pos + li] = src[anchor + li];
        li = li + 1ULL;
      }
      out_pos = out_pos + lit_len;
      dst[out_pos] = (u8)(off & 255ULL);
      dst[out_pos + 1ULL] = (u8)((off >> 8ULL) & 255ULL);
      out_pos = out_pos + 2ULL;
      if (ml_adj >= 15ULL) {
        out_pos = lz4_write_ext(dst, out_pos, ml_adj - 15ULL);
      }
      ip = ip + m;
      anchor = ip;
    } else {
      ip = ip + 1ULL;
    }
  }
  return lz4_emit_final(src, anchor, src_len - anchor, dst, out_pos);
}

void lz4_copy_match(u8 *dst, u64 dp, u64 off, u64 ml) {
  u64 k = 0ULL;
  while (k < ml) {
    dst[dp + k] = dst[dp + k - off];
    k = k + 1ULL;
  }
}

u64 lz4_decompress_block(u8 *src, u64 src_len, u8 *dst, u64 dst_cap) {
  u64 err = 0xFFFFFFFFFFFFFFFFULL;
  if (src_len == 0ULL) {
    return err;
  }
  if (dst_cap == err) {
    return err;
  }
  u64 sp = 0ULL;
  u64 dp = 0ULL;
  while (1) {
    if (sp >= src_len) {
      return err;
    }
    u64 tok = (u64)src[sp];
    sp = sp + 1ULL;
    u64 lit_len = tok >> 4ULL;
    u64 ml_base = tok & 15ULL;
    if (lit_len > dst_cap - dp) {
      return err;
    }
    if (lit_len == 15ULL) {
      u64 more_l = 1ULL;
      while (more_l != 0ULL) {
        if (sp >= src_len) {
          return err;
        }
        u64 eb = (u64)src[sp];
        sp = sp + 1ULL;
        if (eb > dst_cap - dp - lit_len) {
          return err;
        }
        lit_len = lit_len + eb;
        if (eb != 255ULL) {
          more_l = 0ULL;
        }
      }
    }
    if (lit_len > src_len - sp) {
      return err;
    }
    u64 li = 0ULL;
    while (li < lit_len) {
      dst[dp + li] = src[sp + li];
      li = li + 1ULL;
    }
    sp = sp + lit_len;
    dp = dp + lit_len;
    u64 rem = src_len - sp;
    if (rem == 0ULL) {
      return dp;
    }
    if (rem < 2ULL) {
      return err;
    }
    u64 off = (u64)src[sp] + 256ULL * (u64)src[sp + 1ULL];
    sp = sp + 2ULL;
    if (off == 0ULL || off > dp) {
      return err;
    }
    u64 ml = ml_base + 4ULL;
    if (ml > dst_cap - dp) {
      return err;
    }
    if (ml_base == 15ULL) {
      u64 more_m = 1ULL;
      while (more_m != 0ULL) {
        if (sp >= src_len) {
          return err;
        }
        u64 eb = (u64)src[sp];
        sp = sp + 1ULL;
        if (eb > dst_cap - dp - ml) {
          return err;
        }
        ml = ml + eb;
        if (eb != 255ULL) {
          more_m = 0ULL;
        }
      }
    }
    lz4_copy_match(dst, dp, off, ml);
    dp = dp + ml;
  }
  return err;
}

/* 3. RFC 3629 Branch-Light DFA + SWAR UTF-8 Validator */
"

private meta def utf8SharedSrc : String := "
static inline u64 utf8_step_inl(u64 state, u64 b) {
  u64 hi = b >> 4ULL;
  u64 base = (0xB644332100000000ULL >> (hi << 2ULL)) & 15ULL;
  u64 dC0 = (u64)((b >> 1ULL) == 96ULL) * 7ULL;
  u64 dE0 = (u64)(b == 224ULL);
  u64 dED = (u64)(b == 237ULL);
  u64 dF0 = (u64)(b == 240ULL) * 3ULL;
  u64 dF1 = (u64)((b - 241ULL) < 3ULL) * 2ULL;
  u64 dF4 = (u64)(b == 244ULL);
  u64 cls = base + dC0 - dE0 + dED - dF0 - dF1 - dF4;
  u64 s0_next = (0x187653421110ULL >> (cls << 2ULL)) & 15ULL;
  u64 isc = (u64)((cls - 1ULL) < 3ULL);
  u64 cmask = ((1ULL << (cls & 3ULL)) >> 1ULL) * isc;
  u64 ok = (u64)(((0x01F9CFC0ULL >> (state * 3ULL)) & cmask) != 0ULL);
  u64 valid_next = (0x333222010ULL >> (state << 2ULL)) & 3ULL;
  u64 non0_next = 1ULL ^ (ok * (valid_next ^ 1ULL));
  u64 is0 = (u64)(state == 0ULL);
  return (is0 * s0_next) + ((1ULL - is0) * non0_next);
}

u64 utf8_step(u64 state, u64 b) {
  return utf8_step_inl(state, b);
}

u64 utf8_range(u8 *buf, u64 off, u64 len) {
  u64 state = 0ULL;
  u64 i = 0ULL;
  while (i < len) {
    if (state == 0ULL) {
      u64 go16 = (u64)(len - i >= 16ULL);
      while (go16 != 0ULL) {
        u64 w0 = *((u64 *)(buf + (off + i)));
        u64 w1 = *((u64 *)(buf + (off + i + 8ULL)));
        if (((w0 | w1) & 0x8080808080808080ULL) == 0ULL) {
          i = i + 16ULL;
          go16 = (u64)(len - i >= 16ULL);
        } else {
          go16 = 0ULL;
        }
      }
      u64 go8 = (u64)(len - i >= 8ULL);
      while (go8 != 0ULL) {
        u64 w = *((u64 *)(buf + (off + i)));
        if ((w & 0x8080808080808080ULL) == 0ULL) {
          i = i + 8ULL;
          go8 = (u64)(len - i >= 8ULL);
        } else {
          go8 = 0ULL;
        }
      }
    }
    if (i < len) {
      state = utf8_step_inl(state, (u64)buf[off + i]);
      if (state == 1ULL) {
        return 0ULL;
      }
      i = i + 1ULL;
    }
  }
  if (state == 0ULL) {
    return 1ULL;
  }
  return 0ULL;
}
"
end

@[expose] public section

run_cmd
  LeanQbe.T.Frontend.C0.elabC0Module none utf8SharedSrc
    (forceExpose := true) (emitModule := false) (emitWf := false) (pruneInline := true)

run_cmd
  LeanQbe.T.Frontend.C0.elabC0Module none codecsSrc
    (forceExpose := true) (emitModule := false) (emitWf := false) (pruneInline := true)

/-- Zero-offset PHOAS specialization of `utf8_range_body` for `utf8_validate_bytes(buf, len)`. -/
def utf8_validate_bytes_body : Func [i64, i64] [i64] :=
  fun V L (buf, len, ()) =>
    .let_ ⟨.copy i64, (.imm 0#64, ())⟩ fun (zero, ()) =>
      utf8_range_body V L (buf, zero, len, ())

def utf8_validate_bytes : Fn :=
  ⟨"utf8_validate_bytes", [i64, i64], [i64], utf8_validate_bytes_body⟩

def codecs_fns : List Fn :=
  [ crc32c_bit_byte, crc32c_init_slice8, crc32c_update_slice8, crc32c_bytes
  , lz4_write_ext, lz4_emit_final, lz4_compress_block, lz4_copy_match, lz4_decompress_block
  , utf8_validate_bytes ]

/-- Pure zero-exit, zero-extern, acyclic module for verified systems codecs. -/
def codecsModule : LeanQbe.T.Module :=
  { fns := codecs_fns, externs := [], exits := [] }

end

#guard codecsModule.checkAcyclic == true
#guard codecsModule.externs.isEmpty
#guard codecsModule.exits.isEmpty
#guard codecsModule.fns.all (fun f => f.as.length <= 6)

end LeanQbe.T.Examples.Codecs
