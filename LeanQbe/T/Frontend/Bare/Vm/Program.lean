/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.Bare.Vm.SpecRefine
public import LeanQbe.T.Frontend.C0
public import LeanQbe.T.Logic.Mem
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Module
public import LeanQbe.T.Wf
meta import LeanQbe.T.Frontend.C0

/-!
# Universal Verified `BareVM` C0 Codec Engine (`Frontend.Bare.Vm.Program`)

Pure acyclic Extended C0 implementation of the universal IETF `draft-devault-bare-15` `"BAR1"`
codec engine (`<= 6` register args everywhere, `0` externs, `0` exits, `0` division, `0` FP ops,
at most one flat `while` loop per function):

1. **Wire Primitives:** `bare_zigzag_enc`, `bare_zigzag_dec`, `bare_rd_u16`, `bare_rd_u32`,
   `bare_rd_u64`, `bare_read_uint` (1-byte fast path + canonical `<= 10`-byte ULEB128),
   `bare_write_uint`, `bare_utf8_valid` (strict RFC 3629 §4 / Table 3-7).
2. **`"BAR1"` ROM Validation & `O(log K)` Lookups:** `bare_enum_has_tag`, `bare_union_find_tag`,
   `bare_node_is_key`, `bare_check_enum_tags`, `bare_check_union_arms`, `bare_check_struct_fields`,
   `bare_rom_validate_node`, `bare_rom_validate`.
3. **Deterministic `O(N log N)` Duplicate-Key Rejection:** `bare_slice_le`, `bare_slice_eq`,
   `bare_copy_pairs`, `bare_merge_run`, `bare_merge_pass`, `bare_check_no_dup_keys`.
4. **Universal Streaming Validator & Flat-Tape Codec:** `bare_eval_leaf`, `bare_emit_tape`,
   `bare_vm_exec`, `bare_validate_exact`, `bare_validate_tid`, `bare_decode_tape`,
   `bare_copy_bytes`, `bare_write_fixed_le`, `bare_encode_tape`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Frontend.Bare.Vm

open Std.ExtHashMap LeanQbe.T LeanQbe.T.Frontend.C0 LeanQbe.T.Frontend.Bare

@[expose] public section

local elab "barevm_c0! " pfx:ident src:str : command => do
  let srcId := Lean.mkIdent (pfx.getId.appendAfter "_src")
  Lean.Elab.Command.elabCommand (← `(def $srcId : String := $src))
  LeanQbe.T.Frontend.C0.elabC0Module (some pfx.getId) src.getString
    (forceExpose := true) (emitWf := true)

barevm_c0! barevm "
u64 bare_zigzag_enc(u64 s) {
  return (s << 1ULL) ^ (0ULL - (s >> 63ULL));
}

u64 bare_zigzag_dec(u64 u) {
  return (u >> 1ULL) ^ (0ULL - (u & 1ULL));
}

u64 bare_rd_u16(const u8 *buf, u64 off) {
  u64 b0 = (u64)buf[off];
  u64 b1 = (u64)buf[off + 1ULL];
  return b0 + (b1 << 8ULL);
}

u64 bare_rd_u32(const u8 *buf, u64 off) {
  u64 b0 = (u64)buf[off];
  u64 b1 = (u64)buf[off + 1ULL];
  u64 b2 = (u64)buf[off + 2ULL];
  u64 b3 = (u64)buf[off + 3ULL];
  return b0 + (b1 << 8ULL) + (b2 << 16ULL) + (b3 << 24ULL);
}

u64 bare_rd_u64(const u8 *buf, u64 off) {
  u64 lo = bare_rd_u32(buf, off);
  u64 hi = bare_rd_u32(buf, off + 4ULL);
  return lo + (hi << 32ULL);
}

u64 bare_read_uint(const u8 *buf, u64 pos, u64 len, u64 *out_val) {
  if (pos >= len) { return 0xFFFFFFFFFFFFFFFFULL; }
  u64 b0 = (u64)buf[pos];
  if (b0 < 128ULL) {
    out_val[0ULL] = b0;
    return pos + 1ULL;
  }
  u64 acc = b0 - 128ULL;
  u64 p = pos + 1ULL;
  u64 idx = 1ULL;
  while (idx < 9ULL) {
    if (p >= len) { return 0xFFFFFFFFFFFFFFFFULL; }
    u64 b = (u64)buf[p];
    u64 sh = idx * 7ULL;
    if (b < 128ULL) {
      if (b == 0ULL) { return 0xFFFFFFFFFFFFFFFFULL; }
      out_val[0ULL] = acc + (b << sh);
      return p + 1ULL;
    }
    acc = acc + ((b - 128ULL) << sh);
    p = p + 1ULL;
    idx = idx + 1ULL;
  }
  if (p >= len) { return 0xFFFFFFFFFFFFFFFFULL; }
  u64 b9 = (u64)buf[p];
  if (b9 != 1ULL) { return 0xFFFFFFFFFFFFFFFFULL; }
  out_val[0ULL] = acc + (1ULL << 63ULL);
  return p + 1ULL;
}

u64 bare_write_uint(u8 *out, u64 pos, u64 cap, u64 val) {
  u64 p = pos;
  u64 v = val;
  while (v >= 128ULL) {
    if (p >= cap) { return 0xFFFFFFFFFFFFFFFFULL; }
    out[p] = (u8)((v & 127ULL) | 128ULL);
    v = v >> 7ULL;
    p = p + 1ULL;
  }
  if (p >= cap) { return 0xFFFFFFFFFFFFFFFFULL; }
  out[p] = (u8)v;
  return p + 1ULL;
}

u64 bare_utf8_valid(const u8 *buf, u64 pos, u64 len) {
  u64 i = pos;
  u64 end = pos + len;
  while (i < end) {
    u64 b0 = (u64)buf[i];
    if (b0 < 128ULL) {
      i = i + 1ULL;
    } else if (b0 >= 194ULL && b0 <= 223ULL) {
      if (end - i < 2ULL) { return 0ULL; }
      u64 b1 = (u64)buf[i + 1ULL];
      if ((b1 & 192ULL) != 128ULL) { return 0ULL; }
      i = i + 2ULL;
    } else if (b0 >= 224ULL && b0 <= 239ULL) {
      if (end - i < 3ULL) { return 0ULL; }
      u64 b1 = (u64)buf[i + 1ULL];
      u64 b2 = (u64)buf[i + 2ULL];
      if ((b1 & 192ULL) != 128ULL || (b2 & 192ULL) != 128ULL) { return 0ULL; }
      if (b0 == 224ULL && b1 < 160ULL) { return 0ULL; }
      if (b0 == 237ULL && b1 >= 160ULL) { return 0ULL; }
      i = i + 3ULL;
    } else if (b0 >= 240ULL && b0 <= 244ULL) {
      if (end - i < 4ULL) { return 0ULL; }
      u64 b1 = (u64)buf[i + 1ULL];
      u64 b2 = (u64)buf[i + 2ULL];
      u64 b3 = (u64)buf[i + 3ULL];
      if ((b1 & 192ULL) != 128ULL || (b2 & 192ULL) != 128ULL ||
          (b3 & 192ULL) != 128ULL) { return 0ULL; }
      if (b0 == 240ULL && b1 < 144ULL) { return 0ULL; }
      if (b0 == 244ULL && b1 >= 144ULL) { return 0ULL; }
      i = i + 4ULL;
    } else {
      return 0ULL;
    }
  }
  return 1ULL;
}

u64 bare_enum_has_tag(const u8 *rom, u64 tags_boff, u64 off, u64 cnt, u64 tag) {
  u64 lo = 0ULL;
  u64 hi = cnt;
  while (lo < hi) {
    u64 mid = lo + ((hi - lo) >> 1ULL);
    u64 v = bare_rd_u64(rom, tags_boff + ((off + mid) << 3ULL));
    if (tag == v) { return 1ULL; }
    if (tag < v) { hi = mid; } else { lo = mid + 1ULL; }
  }
  return 0ULL;
}

u64 bare_union_find_tag(const u8 *rom, u64 tags_boff, u64 off, u64 cnt, u64 tag) {
  u64 lo = 0ULL;
  u64 hi = cnt;
  while (lo < hi) {
    u64 mid = lo + ((hi - lo) >> 1ULL);
    u64 idx = off + (mid << 1ULL);
    u64 v = bare_rd_u64(rom, tags_boff + (idx << 3ULL));
    if (tag == v) {
      return bare_rd_u64(rom, tags_boff + ((idx + 1ULL) << 3ULL)) & 0xFFFFFFFFULL;
    }
    if (tag < v) { hi = mid; } else { lo = mid + 1ULL; }
  }
  return 0xFFFFFFFFFFFFFFFFULL;
}

u64 bare_node_is_key(const u8 *rom, u64 tid) {
  u64 no = 24ULL + (tid << 4ULL);
  u64 opc = (u64)rom[no];
  if (opc == 0ULL || opc == 1ULL || opc == 3ULL || opc == 5ULL || opc == 7ULL) {
    return 1ULL;
  }
  if (opc == 2ULL) {
    u64 flags = (u64)rom[no + 1ULL];
    u64 b = bare_rd_u64(rom, no + 8ULL);
    if ((flags == 0ULL || flags == 1ULL) &&
        (b == 1ULL || b == 2ULL || b == 4ULL || b == 8ULL)) {
      return 1ULL;
    }
  }
  return 0ULL;
}

u64 bare_check_enum_tags(const u8 *rom, u64 tags_boff, u64 off, u64 cnt) {
  if (cnt == 0ULL) { return 0ULL; }
  u64 prev = bare_rd_u64(rom, tags_boff + (off << 3ULL));
  u64 j = 1ULL;
  while (j < cnt) {
    u64 cur = bare_rd_u64(rom, tags_boff + ((off + j) << 3ULL));
    if (prev >= cur) { return 0ULL; }
    prev = cur;
    j = j + 1ULL;
  }
  return 1ULL;
}

u64 bare_check_union_arms(const u8 *rom, u64 tags_boff, u64 off, u64 cnt,
                          u64 tid, const u64 *depths) {
  if (cnt == 0ULL) { return 0xFFFFFFFFFFFFFFFFULL; }
  u64 prev = bare_rd_u64(rom, tags_boff + (off << 3ULL));
  u64 aw0 = bare_rd_u64(rom, tags_boff + ((off + 1ULL) << 3ULL));
  if ((aw0 >> 32ULL) != 0ULL) { return 0xFFFFFFFFFFFFFFFFULL; }
  u64 at0 = aw0 & 0xFFFFFFFFULL;
  if (at0 >= tid) { return 0xFFFFFFFFFFFFFFFFULL; }
  u64 md = depths[at0];
  u64 j = 1ULL;
  while (j < cnt) {
    u64 idx = off + (j << 1ULL);
    u64 tag = bare_rd_u64(rom, tags_boff + (idx << 3ULL));
    u64 aw = bare_rd_u64(rom, tags_boff + ((idx + 1ULL) << 3ULL));
    if (prev >= tag) { return 0xFFFFFFFFFFFFFFFFULL; }
    if ((aw >> 32ULL) != 0ULL) { return 0xFFFFFFFFFFFFFFFFULL; }
    u64 at = aw & 0xFFFFFFFFULL;
    if (at >= tid) { return 0xFFFFFFFFFFFFFFFFULL; }
    u64 d = depths[at];
    if (d > md) { md = d; }
    prev = tag;
    j = j + 1ULL;
  }
  return 1ULL + md;
}

u64 bare_check_struct_fields(const u8 *rom, u64 fields_boff, u64 off, u64 cnt,
                             u64 tid, const u64 *depths) {
  if (cnt == 0ULL) { return 0xFFFFFFFFFFFFFFFFULL; }
  u64 md = 0ULL;
  u64 j = 0ULL;
  while (j < cnt) {
    u64 ftid = bare_rd_u32(rom, fields_boff + ((off + j) << 2ULL));
    if (ftid >= tid) { return 0xFFFFFFFFFFFFFFFFULL; }
    if ((u64)rom[24ULL + (ftid << 4ULL)] == 4ULL) { return 0xFFFFFFFFFFFFFFFFULL; }
    u64 d = depths[ftid];
    if (d > md) { md = d; }
    j = j + 1ULL;
  }
  return 1ULL + md;
}

u64 bare_rom_validate_node(const u8 *rom, u64 tid, u64 tags_boff,
                           u64 fields_boff, u64 *depths) {
  u64 max_depth = bare_rd_u32(rom, 8ULL);
  u64 n_fields = bare_rd_u32(rom, 12ULL);
  u64 n_tags = bare_rd_u32(rom, 16ULL);
  u64 no = 24ULL + (tid << 4ULL);
  u64 opc = (u64)rom[no];
  u64 flags = (u64)rom[no + 1ULL];
  u64 min_b = bare_rd_u16(rom, no + 2ULL);
  u64 a = bare_rd_u32(rom, no + 4ULL);
  u64 b = bare_rd_u64(rom, no + 8ULL);
  u64 dep = 0ULL;
  if (opc == 0ULL || opc == 1ULL || opc == 3ULL || opc == 5ULL || opc == 6ULL) {
    if (flags != 0ULL || min_b != 1ULL || a != 0ULL || b != 0ULL) { return 0ULL; }
    dep = 0ULL;
  } else if (opc == 4ULL) {
    if (flags != 0ULL || min_b != 0ULL || a != 0ULL || b != 0ULL) { return 0ULL; }
    dep = 0ULL;
  } else if (opc == 2ULL) {
    if (a != 0ULL || b == 0ULL) { return 0ULL; }
    u64 sat = (b < 65535ULL) ? b : 65535ULL;
    if (min_b != sat) { return 0ULL; }
    if (flags == 0ULL || flags == 1ULL) {
      if (b != 1ULL && b != 2ULL && b != 4ULL && b != 8ULL) { return 0ULL; }
    } else if (flags == 2ULL) {
      if (b != 4ULL && b != 8ULL) { return 0ULL; }
    } else if (flags != 3ULL) {
      return 0ULL;
    }
    dep = 0ULL;
  } else if (opc == 7ULL) {
    if (flags != 0ULL || min_b != 1ULL || b == 0ULL || b > n_tags || a + b > n_tags) {
      return 0ULL;
    }
    if (bare_check_enum_tags(rom, tags_boff, a, b) == 0ULL) { return 0ULL; }
    dep = 0ULL;
  } else if (opc == 8ULL) {
    if (flags != 0ULL || min_b != 1ULL || b != 0ULL || a >= tid) { return 0ULL; }
    if ((u64)rom[24ULL + (a << 4ULL)] == 4ULL) { return 0ULL; }
    dep = 1ULL + depths[a];
  } else if (opc == 9ULL) {
    if (flags != 0ULL || min_b != 1ULL || b == 0ULL || a >= tid) { return 0ULL; }
    if ((u64)rom[24ULL + (a << 4ULL)] == 4ULL) { return 0ULL; }
    dep = 1ULL + depths[a];
  } else if (opc == 10ULL) {
    if (flags != 0ULL || b == 0ULL || min_b == 0ULL || a >= tid) { return 0ULL; }
    if ((u64)rom[24ULL + (a << 4ULL)] == 4ULL) { return 0ULL; }
    dep = 1ULL + depths[a];
  } else if (opc == 11ULL) {
    if (flags != 0ULL || min_b != 1ULL || b < 2ULL || a + 2ULL > n_fields) { return 0ULL; }
    u64 ktid = bare_rd_u32(rom, fields_boff + (a << 2ULL));
    u64 vtid = bare_rd_u32(rom, fields_boff + ((a + 1ULL) << 2ULL));
    if (ktid >= tid || vtid >= tid) { return 0ULL; }
    if (bare_node_is_key(rom, ktid) == 0ULL) { return 0ULL; }
    if ((u64)rom[24ULL + (vtid << 4ULL)] == 4ULL) { return 0ULL; }
    u64 dk = depths[ktid];
    u64 dv = depths[vtid];
    dep = 1ULL + ((dk >= dv) ? dk : dv);
  } else if (opc == 12ULL) {
    if (flags != 0ULL || min_b != 1ULL || b == 0ULL || b > n_tags ||
        a + (b << 1ULL) > n_tags) { return 0ULL; }
    dep = bare_check_union_arms(rom, tags_boff, a, b, tid, depths);
    if (dep == 0xFFFFFFFFFFFFFFFFULL) { return 0ULL; }
  } else if (opc == 13ULL) {
    if (flags != 0ULL || min_b == 0ULL || b == 0ULL || b > n_fields ||
        a + b > n_fields) { return 0ULL; }
    dep = bare_check_struct_fields(rom, fields_boff, a, b, tid, depths);
    if (dep == 0xFFFFFFFFFFFFFFFFULL) { return 0ULL; }
  } else {
    return 0ULL;
  }
  if (dep > max_depth) { return 0ULL; }
  depths[tid] = dep;
  return 1ULL;
}

u64 bare_rom_validate(const u8 *rom, u64 rom_len, u64 *depths, u64 depth_cap) {
  if (rom_len < 24ULL) { return 0ULL; }
  u64 magic = bare_rd_u32(rom, 0ULL);
  if (magic != 0x31524142ULL) { return 0ULL; }
  u64 n_types = bare_rd_u32(rom, 4ULL);
  u64 n_fields = bare_rd_u32(rom, 12ULL);
  u64 n_tags = bare_rd_u32(rom, 16ULL);
  u64 rom_bytes = bare_rd_u32(rom, 20ULL);
  if (n_types == 0ULL || n_types > depth_cap) { return 0ULL; }
  u64 tags_boff = 24ULL + (n_types << 4ULL);
  u64 fields_boff = tags_boff + (n_tags << 3ULL);
  u64 exp_bytes = fields_boff + (n_fields << 2ULL);
  if (exp_bytes >= 0x100000000ULL || rom_bytes != exp_bytes || rom_len != exp_bytes) {
    return 0ULL;
  }
  u64 tid = 0ULL;
  while (tid < n_types) {
    if (bare_rom_validate_node(rom, tid, tags_boff, fields_boff, depths) == 0ULL) {
      return 0ULL;
    }
    tid = tid + 1ULL;
  }
  return 1ULL;
}

u64 bare_slice_le(const u8 *wire, u64 off1, u64 len1, u64 off2, u64 len2) {
  if (len1 < len2) { return 1ULL; }
  if (len1 > len2) { return 0ULL; }
  u64 i = 0ULL;
  while (i < len1) {
    u64 a = (u64)wire[off1 + i];
    u64 b = (u64)wire[off2 + i];
    if (a < b) { return 1ULL; }
    if (a > b) { return 0ULL; }
    i = i + 1ULL;
  }
  return 1ULL;
}

u64 bare_slice_eq(const u8 *wire, u64 off1, u64 len1, u64 off2, u64 len2) {
  if (len1 != len2) { return 0ULL; }
  u64 i = 0ULL;
  while (i < len1) {
    if (wire[off1 + i] != wire[off2 + i]) { return 0ULL; }
    i = i + 1ULL;
  }
  return 1ULL;
}

u64 bare_copy_pairs(const u64 *src, u64 *dst, u64 src_i, u64 src_end, u64 dst_i) {
  u64 s = src_i;
  u64 d = dst_i;
  u64 rem = src_end - src_i;
  while (rem > 0ULL) {
    dst[d + d] = src[s + s];
    dst[d + d + 1ULL] = src[s + s + 1ULL];
    s = s + 1ULL;
    d = d + 1ULL;
    rem = rem - 1ULL;
  }
  return d;
}

u64 bare_merge_run(const u8 *wire, const u64 *src, u64 *dst, u64 lo, u64 mid, u64 hi) {
  u64 p = lo;
  u64 q = mid;
  u64 o = lo;
  while (p < mid && q < hi) {
    u64 po = src[p + p];
    u64 pl = src[p + p + 1ULL];
    u64 qo = src[q + q];
    u64 ql = src[q + q + 1ULL];
    if (bare_slice_le(wire, po, pl, qo, ql) != 0ULL) {
      dst[o + o] = po;
      dst[o + o + 1ULL] = pl;
      p = p + 1ULL;
    } else {
      dst[o + o] = qo;
      dst[o + o + 1ULL] = ql;
      q = q + 1ULL;
    }
    o = o + 1ULL;
  }
  o = bare_copy_pairs(src, dst, p, mid, o);
  bare_copy_pairs(src, dst, q, hi, o);
  return hi;
}

u64 bare_merge_pass(const u8 *wire, const u64 *src, u64 *dst, u64 n, u64 width) {
  u64 lo = 0ULL;
  while (lo < n) {
    u64 rem = n - lo;
    u64 mid = (rem < width) ? n : (lo + width);
    u64 w2 = width + width;
    u64 hi = (rem < w2) ? n : (lo + w2);
    bare_merge_run(wire, src, dst, lo, mid, hi);
    lo = hi;
  }
  return n;
}

u64 bare_check_no_dup_keys(const u8 *wire, u64 *descs, u64 *tmp, u64 n) {
  if (n <= 1ULL) { return 1ULL; }
  u64 width = 1ULL;
  while (width < n) {
    bare_merge_pass(wire, descs, tmp, n, width);
    u64 w2 = width + width;
    if (w2 < n) {
      bare_merge_pass(wire, tmp, descs, n, w2);
      width = w2 + w2;
    } else {
      bare_copy_pairs(tmp, descs, 0ULL, n, 0ULL);
      width = n;
    }
  }
  u64 i = 0ULL;
  while (i + 1ULL < n) {
    u64 i2 = i + i;
    if (bare_slice_eq(wire, descs[i2], descs[i2 + 1ULL],
                      descs[i2 + 2ULL], descs[i2 + 3ULL]) != 0ULL) {
      return 0ULL;
    }
    i = i + 1ULL;
  }
  return 1ULL;
}

u64 bare_eval_leaf(const u8 *rom, u64 tid, const u8 *wire, u64 pos,
                   u64 wire_len, u64 *out_tn) {
  u64 n_types = bare_rd_u32(rom, 4ULL);
  u64 tags_boff = 24ULL + (n_types << 4ULL);
  u64 no = 24ULL + (tid << 4ULL);
  u64 opc = (u64)rom[no];
  if (opc == 0ULL) {
    u64 ep = bare_read_uint(wire, pos, wire_len, out_tn + 2ULL);
    if (ep == 0xFFFFFFFFFFFFFFFFULL) { return ep; }
    out_tn[0ULL] = 0ULL;
    out_tn[1ULL] = 0ULL;
    return ep;
  }
  if (opc == 1ULL) {
    u64 ep = bare_read_uint(wire, pos, wire_len, out_tn + 2ULL);
    if (ep == 0xFFFFFFFFFFFFFFFFULL) { return ep; }
    out_tn[0ULL] = 1ULL;
    out_tn[1ULL] = 0ULL;
    out_tn[2ULL] = bare_zigzag_dec(out_tn[2ULL]);
    return ep;
  }
  if (opc == 2ULL) {
    u64 flags = (u64)rom[no + 1ULL];
    u64 blen = bare_rd_u64(rom, no + 8ULL);
    if (blen > wire_len - pos) { return 0xFFFFFFFFFFFFFFFFULL; }
    if (flags == 3ULL) {
      out_tn[0ULL] = 7ULL;
      out_tn[1ULL] = pos;
      out_tn[2ULL] = blen;
      return pos + blen;
    }
    u64 v = 0ULL;
    if (blen == 1ULL) { v = (u64)wire[pos]; }
    else if (blen == 2ULL) { v = bare_rd_u16(wire, pos); }
    else if (blen == 4ULL) { v = bare_rd_u32(wire, pos); }
    else if (blen == 8ULL) { v = bare_rd_u64(wire, pos); }
    else { return 0xFFFFFFFFFFFFFFFFULL; }
    out_tn[0ULL] = 2ULL;
    out_tn[1ULL] = blen;
    out_tn[2ULL] = v;
    return pos + blen;
  }
  if (opc == 3ULL) {
    if (pos >= wire_len) { return 0xFFFFFFFFFFFFFFFFULL; }
    u64 bv = (u64)wire[pos];
    if (bv > 1ULL) { return 0xFFFFFFFFFFFFFFFFULL; }
    out_tn[0ULL] = 3ULL;
    out_tn[1ULL] = 0ULL;
    out_tn[2ULL] = bv;
    return pos + 1ULL;
  }
  if (opc == 4ULL) {
    out_tn[0ULL] = 4ULL;
    out_tn[1ULL] = 0ULL;
    out_tn[2ULL] = 0ULL;
    return pos;
  }
  if (opc == 5ULL) {
    u64 dp = bare_read_uint(wire, pos, wire_len, out_tn + 2ULL);
    if (dp == 0xFFFFFFFFFFFFFFFFULL) { return dp; }
    u64 slen = out_tn[2ULL];
    if (slen > wire_len - dp) { return 0xFFFFFFFFFFFFFFFFULL; }
    if (bare_utf8_valid(wire, dp, slen) == 0ULL) { return 0xFFFFFFFFFFFFFFFFULL; }
    out_tn[0ULL] = 5ULL;
    out_tn[1ULL] = dp;
    out_tn[2ULL] = slen;
    return dp + slen;
  }
  if (opc == 6ULL) {
    u64 dp = bare_read_uint(wire, pos, wire_len, out_tn + 2ULL);
    if (dp == 0xFFFFFFFFFFFFFFFFULL) { return dp; }
    u64 dlen = out_tn[2ULL];
    if (dlen > wire_len - dp) { return 0xFFFFFFFFFFFFFFFFULL; }
    out_tn[0ULL] = 6ULL;
    out_tn[1ULL] = dp;
    out_tn[2ULL] = dlen;
    return dp + dlen;
  }
  if (opc == 7ULL) {
    u64 ep = bare_read_uint(wire, pos, wire_len, out_tn + 2ULL);
    if (ep == 0xFFFFFFFFFFFFFFFFULL) { return ep; }
    u64 tag = out_tn[2ULL];
    u64 a = bare_rd_u32(rom, no + 4ULL);
    u64 b = bare_rd_u64(rom, no + 8ULL);
    if (bare_enum_has_tag(rom, tags_boff, a, b, tag) == 0ULL) {
      return 0xFFFFFFFFFFFFFFFFULL;
    }
    out_tn[0ULL] = 8ULL;
    out_tn[1ULL] = 0ULL;
    out_tn[2ULL] = tag;
    return ep;
  }
  return 0xFFFFFFFFFFFFFFFFULL;
}

u64 bare_emit_tape(u64 *work, u64 tape_wpos, u64 tape_wlim, u64 k, u64 a, u64 b) {
  if (tape_wlim - tape_wpos < 3ULL) { return 0xFFFFFFFFFFFFFFFFULL; }
  work[tape_wpos] = k;
  work[tape_wpos + 1ULL] = a;
  work[tape_wpos + 2ULL] = b;
  return tape_wpos + 3ULL;
}

u64 bare_vm_exec(const u8 *rom, u64 rom_len, const u8 *wire, u64 wire_len,
                 u64 *work, u64 cfg) {
  u64 work_words = cfg & 0xFFFFFFFFULL;
  u64 root_raw = (cfg >> 32ULL) & 0x7FFFFFFFULL;
  u64 emit_tape = cfg >> 63ULL;
  if (bare_rom_validate(rom, rom_len, work, work_words) == 0ULL) {
    return 0xFFFFFFFFFFFFFFFFULL;
  }
  u64 n_types = bare_rd_u32(rom, 4ULL);
  u64 max_depth = bare_rd_u32(rom, 8ULL);
  u64 n_tags = bare_rd_u32(rom, 16ULL);
  u64 tags_boff = 24ULL + (n_types << 4ULL);
  u64 fields_boff = tags_boff + (n_tags << 3ULL);
  u64 root_tid = (root_raw == 0x7FFFFFFFULL) ? (n_types - 1ULL) : root_raw;
  if (root_tid >= n_types) { return 0xFFFFFFFFFFFFFFFFULL; }
  if (wire_len > 0x0FFFFFFFULL) { return 0xFFFFFFFFFFFFFFFFULL; }
  u64 stack_cap = max_depth + 1ULL;
  u64 scratch_need = 4ULL + (stack_cap << 2ULL) + (wire_len << 2ULL);
  if (work_words < scratch_need) { return 0xFFFFFFFFFFFFFFFFULL; }
  u64 tape_wlim = (emit_tape != 0ULL) ? (work_words - scratch_need) : 0ULL;
  u64 *tmp4 = work + tape_wlim;
  u64 *stk = tmp4 + 4ULL;
  u64 *kdescs = stk + (stack_cap << 2ULL);
  u64 *stmp = kdescs + (wire_len << 1ULL);
  stk[0ULL] = 0ULL;
  stk[1ULL] = root_tid;
  stk[2ULL] = 0ULL;
  stk[3ULL] = 0ULL;
  u64 sp = 1ULL;
  u64 pos = 0ULL;
  u64 ktop = 0ULL;
  u64 twpos = 0ULL;
  u64 tnodes = 0ULL;
  while (sp > 0ULL) {
    u64 top = (sp - 1ULL) << 2ULL;
    u64 ftag = stk[top];
    u64 fa = stk[top + 1ULL];
    u64 fb = stk[top + 2ULL];
    u64 fc = stk[top + 3ULL];
    if (ftag == 0ULL) {
      u64 no = 24ULL + (fa << 4ULL);
      u64 opc = (u64)rom[no];
      if (opc == 8ULL) {
        if (pos >= wire_len) { return 0xFFFFFFFFFFFFFFFFULL; }
        u64 bv = (u64)wire[pos];
        if (bv == 0ULL) {
          pos = pos + 1ULL;
          sp = sp - 1ULL;
          if (emit_tape != 0ULL) {
            twpos = bare_emit_tape(work, twpos, tape_wlim, 9ULL, 0ULL, 0ULL);
            if (twpos == 0xFFFFFFFFFFFFFFFFULL) { return twpos; }
            tnodes = tnodes + 1ULL;
          }
        } else if (bv == 1ULL) {
          pos = pos + 1ULL;
          stk[top + 1ULL] = bare_rd_u32(rom, no + 4ULL);
          if (emit_tape != 0ULL) {
            twpos = bare_emit_tape(work, twpos, tape_wlim, 9ULL, 1ULL, 0ULL);
            if (twpos == 0xFFFFFFFFFFFFFFFFULL) { return twpos; }
            tnodes = tnodes + 1ULL;
          }
        } else {
          return 0xFFFFFFFFFFFFFFFFULL;
        }
      } else if (opc == 9ULL) {
        u64 ip = bare_read_uint(wire, pos, wire_len, tmp4);
        if (ip == 0xFFFFFFFFFFFFFFFFULL) { return ip; }
        u64 cnt = tmp4[0ULL];
        if (cnt > wire_len - ip) { return 0xFFFFFFFFFFFFFFFFULL; }
        pos = ip;
        stk[top] = 1ULL;
        stk[top + 1ULL] = bare_rd_u32(rom, no + 4ULL);
        stk[top + 2ULL] = cnt;
        stk[top + 3ULL] = 0ULL;
        if (emit_tape != 0ULL) {
          twpos = bare_emit_tape(work, twpos, tape_wlim, 10ULL, 0ULL, cnt);
          if (twpos == 0xFFFFFFFFFFFFFFFFULL) { return twpos; }
          tnodes = tnodes + 1ULL;
        }
      } else if (opc == 10ULL) {
        u64 cnt = bare_rd_u64(rom, no + 8ULL);
        if (cnt > wire_len - pos) { return 0xFFFFFFFFFFFFFFFFULL; }
        stk[top] = 1ULL;
        stk[top + 1ULL] = bare_rd_u32(rom, no + 4ULL);
        stk[top + 2ULL] = cnt;
        stk[top + 3ULL] = 0ULL;
        if (emit_tape != 0ULL) {
          twpos = bare_emit_tape(work, twpos, tape_wlim, 11ULL, 0ULL, cnt);
          if (twpos == 0xFFFFFFFFFFFFFFFFULL) { return twpos; }
          tnodes = tnodes + 1ULL;
        }
      } else if (opc == 11ULL) {
        u64 ip = bare_read_uint(wire, pos, wire_len, tmp4);
        if (ip == 0xFFFFFFFFFFFFFFFFULL) { return ip; }
        u64 cnt = tmp4[0ULL];
        if (cnt > wire_len - ip) { return 0xFFFFFFFFFFFFFFFFULL; }
        pos = ip;
        stk[top] = 3ULL;
        stk[top + 1ULL] = bare_rd_u32(rom, no + 4ULL);
        stk[top + 2ULL] = cnt;
        stk[top + 3ULL] = ktop;
        if (emit_tape != 0ULL) {
          twpos = bare_emit_tape(work, twpos, tape_wlim, 12ULL, 0ULL, cnt);
          if (twpos == 0xFFFFFFFFFFFFFFFFULL) { return twpos; }
          tnodes = tnodes + 1ULL;
        }
      } else if (opc == 12ULL) {
        u64 ap = bare_read_uint(wire, pos, wire_len, tmp4);
        if (ap == 0xFFFFFFFFFFFFFFFFULL) { return ap; }
        u64 utag = tmp4[0ULL];
        u64 aoff = bare_rd_u32(rom, no + 4ULL);
        u64 acnt = bare_rd_u64(rom, no + 8ULL);
        u64 arm_tid = bare_union_find_tag(rom, tags_boff, aoff, acnt, utag);
        if (arm_tid == 0xFFFFFFFFFFFFFFFFULL) { return arm_tid; }
        pos = ap;
        stk[top + 1ULL] = arm_tid;
        if (emit_tape != 0ULL) {
          twpos = bare_emit_tape(work, twpos, tape_wlim, 13ULL, arm_tid, utag);
          if (twpos == 0xFFFFFFFFFFFFFFFFULL) { return twpos; }
          tnodes = tnodes + 1ULL;
        }
      } else if (opc == 13ULL) {
        u64 foff = bare_rd_u32(rom, no + 4ULL);
        u64 fcnt = bare_rd_u64(rom, no + 8ULL);
        stk[top] = 2ULL;
        stk[top + 1ULL] = foff;
        stk[top + 2ULL] = fcnt;
        stk[top + 3ULL] = fa;
        if (emit_tape != 0ULL) {
          twpos = bare_emit_tape(work, twpos, tape_wlim, 14ULL, 0ULL, fcnt);
          if (twpos == 0xFFFFFFFFFFFFFFFFULL) { return twpos; }
          tnodes = tnodes + 1ULL;
        }
      } else {
        u64 ep = bare_eval_leaf(rom, fa, wire, pos, wire_len, tmp4);
        if (ep == 0xFFFFFFFFFFFFFFFFULL) { return ep; }
        pos = ep;
        sp = sp - 1ULL;
        if (emit_tape != 0ULL) {
          twpos = bare_emit_tape(work, twpos, tape_wlim, tmp4[0ULL], tmp4[1ULL], tmp4[2ULL]);
          if (twpos == 0xFFFFFFFFFFFFFFFFULL) { return twpos; }
          tnodes = tnodes + 1ULL;
        }
      }
    } else if (ftag == 1ULL) {
      if (fb == 0ULL) {
        sp = sp - 1ULL;
      } else {
        stk[top + 2ULL] = fb - 1ULL;
        u64 nt = sp << 2ULL;
        stk[nt] = 0ULL;
        stk[nt + 1ULL] = fa;
        stk[nt + 2ULL] = 0ULL;
        stk[nt + 3ULL] = 0ULL;
        sp = sp + 1ULL;
      }
    } else if (ftag == 2ULL) {
      if (fb == 0ULL) {
        sp = sp - 1ULL;
      } else {
        u64 ftid = bare_rd_u32(rom, fields_boff + (fa << 2ULL));
        stk[top + 1ULL] = fa + 1ULL;
        stk[top + 2ULL] = fb - 1ULL;
        u64 nt = sp << 2ULL;
        stk[nt] = 0ULL;
        stk[nt + 1ULL] = ftid;
        stk[nt + 2ULL] = 0ULL;
        stk[nt + 3ULL] = 0ULL;
        sp = sp + 1ULL;
      }
    } else {
      if (fb == 0ULL) {
        u64 kcnt = ktop - fc;
        if (bare_check_no_dup_keys(wire, kdescs + (fc << 1ULL), stmp, kcnt) == 0ULL) {
          return 0xFFFFFFFFFFFFFFFFULL;
        }
        ktop = fc;
        sp = sp - 1ULL;
      } else {
        u64 ktid = bare_rd_u32(rom, fields_boff + (fa << 2ULL));
        u64 vtid = bare_rd_u32(rom, fields_boff + ((fa + 1ULL) << 2ULL));
        u64 kend = bare_eval_leaf(rom, ktid, wire, pos, wire_len, tmp4);
        if (kend == 0xFFFFFFFFFFFFFFFFULL) { return kend; }
        kdescs[ktop + ktop] = pos;
        kdescs[ktop + ktop + 1ULL] = kend - pos;
        ktop = ktop + 1ULL;
        pos = kend;
        stk[top + 2ULL] = fb - 1ULL;
        u64 nt = sp << 2ULL;
        stk[nt] = 0ULL;
        stk[nt + 1ULL] = vtid;
        stk[nt + 2ULL] = 0ULL;
        stk[nt + 3ULL] = 0ULL;
        sp = sp + 1ULL;
        if (emit_tape != 0ULL) {
          twpos = bare_emit_tape(work, twpos, tape_wlim, tmp4[0ULL], tmp4[1ULL], tmp4[2ULL]);
          if (twpos == 0xFFFFFFFFFFFFFFFFULL) { return twpos; }
          tnodes = tnodes + 1ULL;
        }
      }
    }
  }
  if (pos != wire_len) { return 0xFFFFFFFFFFFFFFFFULL; }
  return (emit_tape != 0ULL) ? tnodes : 0ULL;
}

u64 bare_validate_exact(const u8 *rom, u64 rom_len, const u8 *wire, u64 wire_len,
                        u8 *work, u64 work_len) {
  u64 ww = work_len >> 3ULL;
  if (ww > 0xFFFFFFFFULL) { ww = 0xFFFFFFFFULL; }
  u64 cfg = (0x7FFFFFFFULL << 32ULL) | ww;
  u64 rc = bare_vm_exec(rom, rom_len, wire, wire_len, (u64 *)work, cfg);
  if (rc == 0xFFFFFFFFFFFFFFFFULL) { return 0ULL; }
  return 1ULL;
}

u64 bare_validate_tid(const u8 *rom, u64 rom_len, const u8 *wire, u64 wire_len,
                      u8 *work, u64 tid_wlen) {
  u64 tid = tid_wlen >> 32ULL;
  u64 wlen = tid_wlen & 0xFFFFFFFFULL;
  if (tid >= 0x7FFFFFFFULL) { return 0ULL; }
  u64 ww = wlen >> 3ULL;
  u64 cfg = (tid << 32ULL) | ww;
  u64 rc = bare_vm_exec(rom, rom_len, wire, wire_len, (u64 *)work, cfg);
  if (rc == 0xFFFFFFFFFFFFFFFFULL) { return 0ULL; }
  return 1ULL;
}

u64 bare_decode_tape(const u8 *rom, u64 rom_len, const u8 *wire, u64 wire_len,
                     u8 *work, u64 work_len) {
  u64 ww = work_len >> 3ULL;
  if (ww > 0xFFFFFFFFULL) { ww = 0xFFFFFFFFULL; }
  u64 cfg = (1ULL << 63ULL) | (0x7FFFFFFFULL << 32ULL) | ww;
  return bare_vm_exec(rom, rom_len, wire, wire_len, (u64 *)work, cfg);
}

u64 bare_copy_bytes(const u8 *src, u64 soff, u8 *dst, u64 doff, u64 n) {
  u64 i = 0ULL;
  while (i < n) {
    dst[doff + i] = src[soff + i];
    i = i + 1ULL;
  }
  return doff + n;
}

u64 bare_write_fixed_le(u8 *out, u64 pos, u64 cap, u64 k, u64 val) {
  if (k > cap - pos) { return 0xFFFFFFFFFFFFFFFFULL; }
  u64 i = 0ULL;
  u64 v = val;
  while (i < k) {
    out[pos + i] = (u8)(v & 255ULL);
    v = v >> 8ULL;
    i = i + 1ULL;
  }
  return pos + k;
}

u64 bare_encode_tape(const u8 *wire, u64 wire_len, const u8 *tape, u64 tape_bytes,
                     u8 *out, u64 out_cap) {
  u64 toff = 0ULL;
  u64 opos = 0ULL;
  while (tape_bytes - toff >= 24ULL) {
    u64 kind = bare_rd_u64(tape, toff);
    u64 a = bare_rd_u64(tape, toff + 8ULL);
    u64 b = bare_rd_u64(tape, toff + 16ULL);
    if (kind == 0ULL || kind == 8ULL || kind == 10ULL || kind == 12ULL || kind == 13ULL) {
      opos = bare_write_uint(out, opos, out_cap, b);
      if (opos == 0xFFFFFFFFFFFFFFFFULL) { return opos; }
    } else if (kind == 1ULL) {
      opos = bare_write_uint(out, opos, out_cap, bare_zigzag_enc(b));
      if (opos == 0xFFFFFFFFFFFFFFFFULL) { return opos; }
    } else if (kind == 2ULL) {
      if (a != 1ULL && a != 2ULL && a != 4ULL && a != 8ULL) {
        return 0xFFFFFFFFFFFFFFFFULL;
      }
      opos = bare_write_fixed_le(out, opos, out_cap, a, b);
      if (opos == 0xFFFFFFFFFFFFFFFFULL) { return opos; }
    } else if (kind == 3ULL) {
      if (b > 1ULL || opos >= out_cap) { return 0xFFFFFFFFFFFFFFFFULL; }
      out[opos] = (u8)b;
      opos = opos + 1ULL;
    } else if (kind == 4ULL || kind == 11ULL || kind == 14ULL) {
      opos = opos;
    } else if (kind == 5ULL || kind == 6ULL) {
      if (a > wire_len || b > wire_len - a) { return 0xFFFFFFFFFFFFFFFFULL; }
      opos = bare_write_uint(out, opos, out_cap, b);
      if (opos == 0xFFFFFFFFFFFFFFFFULL) { return opos; }
      if (b > out_cap - opos) { return 0xFFFFFFFFFFFFFFFFULL; }
      opos = bare_copy_bytes(wire, a, out, opos, b);
    } else if (kind == 7ULL) {
      if (a > wire_len || b > wire_len - a) { return 0xFFFFFFFFFFFFFFFFULL; }
      if (b > out_cap - opos) { return 0xFFFFFFFFFFFFFFFFULL; }
      opos = bare_copy_bytes(wire, a, out, opos, b);
    } else if (kind == 9ULL) {
      if (a > 1ULL || opos >= out_cap) { return 0xFFFFFFFFFFFFFFFFULL; }
      out[opos] = (u8)a;
      opos = opos + 1ULL;
    } else {
      return 0xFFFFFFFFFFFFFFFFULL;
    }
    toff = toff + 24ULL;
  }
  if (toff != tape_bytes) { return 0xFFFFFFFFFFFFFFFFULL; }
  return opos;
}
"

/-! ## Separation-Logic Specifications & Closed `bareVmEnv` -/

/-- Convert a `List UInt8` into a `ByteArray`. -/
def toBA (bs : List UInt8) : ByteArray := ⟨⟨bs⟩⟩

/-- Read 2-word `(off, len)` wire-slice descriptor `i` from `u64` array `ws`. -/
def pairAt (ws : List (BitVec 64)) (i : Nat) : Nat × Nat :=
  ((ws.getD (2 * i) 0#64).toNat, (ws.getD (2 * i + 1) 0#64).toNat)

/-- Slice of `len` wire-slice descriptors starting at index `lo` in `ws`. -/
def pairsSlice (ws : List (BitVec 64)) (lo len : Nat) : List (Nat × Nat) :=
  (List.range len).map fun k => pairAt ws (lo + k)

/-- All descriptors in `ds` fit inside `wireLen`. -/
def PairsInBounds (wireLen : Nat) (ds : List (Nat × Nat)) : Prop :=
  ∀ d ∈ ds, d.1 + d.2 ≤ wireLen

/-- Required `u64` scratch words for `bare_vm_exec` on ROM `r` and wire length `wireLen`. -/
def vmScratchWords (r : BareRom) (wireLen : Nat) : Nat :=
  4 + 4 * (r.maxDepth.toNat + 1) + 4 * wireLen

/-- Exact specification for `bare_zigzag_enc(s)`. -/
def zigzagEncSpec : Spec [i64] [i64] := fun (s, ()) m Q _ =>
  Q ((zigzagEncode (Int64.ofUInt64 (UInt64.ofBitVec s))).toBitVec, ()) m

/-- Exact specification for `bare_zigzag_dec(u)`. -/
def zigzagDecSpec : Spec [i64] [i64] := fun (u, ()) m Q _ =>
  Q ((zigzagDecode (UInt64.ofBitVec u)).toUInt64.toBitVec, ()) m

/-- Exact specification for `bare_rd_u16(buf, off)`. -/
def rdU16Spec : Spec [i64, i64] [i64] := fun (buf, off, ()) m Q _ =>
  ∃ (bs : List UInt8) (R : Mem 64 → Prop),
    (bytes buf bs ⋆ R) m ∧ off.toNat + 2 ≤ bs.length ∧ bs.length < 2 ^ 60 ∧
    ∀ v : UInt16, decodeU16At (toBA bs) off.toNat = some (v, off.toNat + 2) →
      Q (BitVec.ofNat 64 v.toNat, ()) m

/-- Exact specification for `bare_rd_u32(buf, off)`. -/
def rdU32Spec : Spec [i64, i64] [i64] := fun (buf, off, ()) m Q _ =>
  ∃ (bs : List UInt8) (R : Mem 64 → Prop),
    (bytes buf bs ⋆ R) m ∧ off.toNat + 4 ≤ bs.length ∧ bs.length < 2 ^ 60 ∧
    ∀ v : UInt32, decodeU32At (toBA bs) off.toNat = some (v, off.toNat + 4) →
      Q (BitVec.ofNat 64 v.toNat, ()) m

/-- Exact specification for `bare_rd_u64(buf, off)`. -/
def rdU64Spec : Spec [i64, i64] [i64] := fun (buf, off, ()) m Q _ =>
  ∃ (bs : List UInt8) (R : Mem 64 → Prop),
    (bytes buf bs ⋆ R) m ∧ off.toNat + 8 ≤ bs.length ∧ bs.length < 2 ^ 60 ∧
    ∀ v : UInt64, decodeU64At (toBA bs) off.toNat = some (v, off.toNat + 8) →
      Q (v.toBitVec, ()) m

/-- Exact specification for `bare_read_uint(buf, pos, len, out_val)`. -/
def readUintSpec : Spec [i64, i64, i64, i64] [i64] := fun (buf, pos, len, outVal, ()) m Q _ =>
  ∃ (bs : List UInt8) (v0 : BitVec 64) (R : Mem 64 → Prop),
    (bytes buf bs ⋆ array (t := i64) outVal [v0] ⋆ R) m ∧
    len.toNat = bs.length ∧ bs.length < 2 ^ 60 ∧
    match decodeUintAt (toBA bs) pos.toNat with
    | some (v, ep) =>
      ∀ m', (bytes buf bs ⋆ array (t := i64) outVal [v.toBitVec] ⋆ R) m' →
        Q (BitVec.ofNat 64 ep, ()) m'
    | none =>
      Q (0xFFFFFFFFFFFFFFFF#64, ()) m

/-- Exact specification for `bare_write_uint(out, pos, cap, val)`. -/
def writeUintSpec : Spec [i64, i64, i64, i64] [i64] := fun (out, pos, cap, val, ()) m Q _ =>
  ∃ (obs : List UInt8) (R : Mem 64 → Prop),
    (bytes out obs ⋆ R) m ∧
    cap.toNat = obs.length ∧ pos.toNat ≤ obs.length ∧ obs.length < 2 ^ 60 ∧
    let enc := (encodeUint (UInt64.ofBitVec val)).data.toList
    if pos.toNat + enc.length ≤ obs.length then
      ∀ obs' m', obs'.length = obs.length →
        obs'.take pos.toNat = obs.take pos.toNat →
        (obs'.drop pos.toNat).take enc.length = enc →
        (bytes out obs' ⋆ R) m' →
        Q (BitVec.ofNat 64 (pos.toNat + enc.length), ()) m'
    else
      ∀ obs' m', obs'.length = obs.length → (bytes out obs' ⋆ R) m' →
        Q (0xFFFFFFFFFFFFFFFF#64, ()) m'

/-- Exact specification for `bare_utf8_valid(buf, pos, len)`. -/
def utf8ValidSpec : Spec [i64, i64, i64] [i64] := fun (buf, pos, len, ()) m Q _ =>
  ∃ (bs : List UInt8) (R : Mem 64 → Prop),
    (bytes buf bs ⋆ R) m ∧ pos.toNat + len.toNat ≤ bs.length ∧ bs.length < 2 ^ 60 ∧
    Q (if utf8ValidSlice (toBA bs) pos.toNat len.toNat then 1#64 else 0#64, ()) m

/-- Exact specification for `bare_enum_has_tag(rom, tags_boff, off, cnt, tag)`. -/
def enumHasTagSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (rom, tagsBoff, off, cnt, tag, ()) m Q _ =>
    ∃ (r : BareRom) (R : Mem 64 → Prop),
      (bytes rom (encodeRom r).data.toList ⋆ R) m ∧
      (encodeRom r).size < 2 ^ 60 ∧
      tagsBoff.toNat = 24 + 16 * r.nodes.size ∧
      off.toNat + cnt.toNat ≤ r.tags.size ∧
      Q (if romEnumSearch r.tags off.toNat (UInt64.ofBitVec tag) 0 cnt.toNat
         then 1#64 else 0#64, ()) m

/-- Exact specification for `bare_union_find_tag(rom, tags_boff, off, cnt, tag)`. -/
def unionFindTagSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (rom, tagsBoff, off, cnt, tag, ()) m Q _ =>
    ∃ (r : BareRom) (R : Mem 64 → Prop),
      (bytes rom (encodeRom r).data.toList ⋆ R) m ∧
      (encodeRom r).size < 2 ^ 60 ∧
      tagsBoff.toNat = 24 + 16 * r.nodes.size ∧
      off.toNat + 2 * cnt.toNat ≤ r.tags.size ∧
      let res := match romUnionSearch r.tags off.toNat (UInt64.ofBitVec tag) 0 cnt.toNat with
        | some armTid => BitVec.ofNat 64 armTid
        | none => 0xFFFFFFFFFFFFFFFF#64
      Q (res, ()) m

/-- Exact specification for `bare_node_is_key(rom, tid)`. -/
def nodeIsKeySpec : Spec [i64, i64] [i64] := fun (rom, tid, ()) m Q _ =>
  ∃ (r : BareRom) (R : Mem 64 → Prop),
    (bytes rom (encodeRom r).data.toList ⋆ R) m ∧
    (encodeRom r).size < 2 ^ 60 ∧
    ∃ htid : tid.toNat < r.nodes.size,
      Q (if nodeIsKeyB r.nodes[tid.toNat] then 1#64 else 0#64, ()) m

/-- Exact specification for `bare_check_enum_tags(rom, tags_boff, off, cnt)`. -/
def checkEnumTagsSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (rom, tagsBoff, off, cnt, ()) m Q _ =>
    ∃ (r : BareRom) (R : Mem 64 → Prop),
      (bytes rom (encodeRom r).data.toList ⋆ R) m ∧
      (encodeRom r).size < 2 ^ 60 ∧
      tagsBoff.toNat = 24 + 16 * r.nodes.size ∧
      off.toNat + cnt.toNat ≤ r.tags.size ∧
      Q (if strictlySortedU64SliceB r.tags off.toNat cnt.toNat then 1#64 else 0#64, ()) m

/-- Exact specification for `bare_check_union_arms(rom, tags_boff, off, cnt, tid, depths)`. -/
def checkUnionArmsSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (rom, tagsBoff, off, cnt, tid, depths, ()) m Q _ =>
    ∃ (r : BareRom) (ds : List (BitVec 64)) (R : Mem 64 → Prop),
      (bytes rom (encodeRom r).data.toList ⋆ array (t := i64) depths ds ⋆ R) m ∧
      (encodeRom r).size < 2 ^ 60 ∧
      tagsBoff.toNat = 24 + 16 * r.nodes.size ∧
      off.toNat + 2 * cnt.toNat ≤ r.tags.size ∧
      tid.toNat ≤ ds.length ∧ ds.length < 2 ^ 32 ∧
      (∀ k, k < tid.toNat → (ds.getD k 0#64).toNat = nodeDepth r k ∧ nodeDepth r k < 2 ^ 32) ∧
      let res :=
        if unionArmsSliceB r.tags off.toNat cnt.toNat tid.toNat then
          BitVec.ofNat 64 (1 + maxUnionDepth r.nodes r.tags r.fields tid.toNat off.toNat cnt.toNat)
        else 0xFFFFFFFFFFFFFFFF#64
      Q (res, ()) m

/-- Exact specification for `bare_check_struct_fields(rom, fields_boff, off, cnt, tid, depths)`. -/
def checkStructFieldsSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (rom, fieldsBoff, off, cnt, tid, depths, ()) m Q _ =>
    ∃ (r : BareRom) (ds : List (BitVec 64)) (R : Mem 64 → Prop),
      (bytes rom (encodeRom r).data.toList ⋆ array (t := i64) depths ds ⋆ R) m ∧
      (encodeRom r).size < 2 ^ 60 ∧
      fieldsBoff.toNat = 24 + 16 * r.nodes.size + 8 * r.tags.size ∧
      off.toNat + cnt.toNat ≤ r.fields.size ∧
      tid.toNat ≤ r.nodes.size ∧ tid.toNat ≤ ds.length ∧ ds.length < 2 ^ 32 ∧
      (∀ k, k < tid.toNat → (ds.getD k 0#64).toNat = nodeDepth r k ∧ nodeDepth r k < 2 ^ 32) ∧
      let res :=
        if structFieldsSliceB r.fields r.nodes off.toNat cnt.toNat tid.toNat then
          BitVec.ofNat 64
            (1 + maxStructDepth r.nodes r.tags r.fields tid.toNat off.toNat cnt.toNat)
        else 0xFFFFFFFFFFFFFFFF#64
      Q (res, ()) m

/-- Exact specification for `bare_rom_validate_node(rom, tid, tags_boff, fields_boff, depths)`. -/
def romValidateNodeSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (rom, tid, tagsBoff, fieldsBoff, depths, ()) m Q _ =>
    ∃ (r : BareRom) (ds : List (BitVec 64)) (R : Mem 64 → Prop),
      (bytes rom (encodeRom r).data.toList ⋆ array (t := i64) depths ds ⋆ R) m ∧
      (encodeRom r).size < 2 ^ 32 ∧
      r.nodes.size < 2 ^ 32 ∧ r.tags.size < 2 ^ 32 ∧ r.fields.size < 2 ^ 32 ∧
      tagsBoff.toNat = 24 + 16 * r.nodes.size ∧
      fieldsBoff.toNat = 24 + 16 * r.nodes.size + 8 * r.tags.size ∧
      tid.toNat < r.nodes.size ∧ tid.toNat < ds.length ∧ ds.length < 2 ^ 32 ∧
      (∀ k, k < tid.toNat →
        (ds.getD k 0#64).toNat = nodeDepth r k ∧ nodeDepth r k ≤ r.maxDepth.toNat) ∧
      ∃ htid : tid.toNat < r.nodes.size,
        if romNodeWfB r.nodes r.tags r.fields tid.toNat r.nodes[tid.toNat] &&
            decide (nodeDepth r tid.toNat ≤ r.maxDepth.toNat) then
          ∀ ds' m', ds'.length = ds.length →
            (∀ k, k ≤ tid.toNat →
              (ds'.getD k 0#64).toNat = nodeDepth r k ∧ nodeDepth r k ≤ r.maxDepth.toNat) →
            (bytes rom (encodeRom r).data.toList ⋆ array (t := i64) depths ds' ⋆ R) m' →
            Q (1#64, ()) m'
        else
          Q (0#64, ()) m

/-- Exact specification for `bare_rom_validate(rom, rom_len, depths, depth_cap)`. -/
def romValidateSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (rom, romLen, depths, depthCap, ()) m Q _ =>
    ∃ (romBs : List UInt8) (ds : List (BitVec 64)) (R : Mem 64 → Prop),
      (bytes rom romBs ⋆ array (t := i64) depths ds ⋆ R) m ∧
      romLen.toNat = romBs.length ∧ romBs.length < 2 ^ 60 ∧
      depthCap.toNat ≤ ds.length ∧ ds.length < 2 ^ 32 ∧
      ∀ res ds' m', ds'.length = ds.length →
        (bytes rom romBs ⋆ array (t := i64) depths ds' ⋆ R) m' →
        (res = 0#64 ∨ res = 1#64) →
        (res = 1#64 → ∃ r : BareRom, decodeRom (toBA romBs) = some r ∧
          r.nodes.size ≤ depthCap.toNat) →
        (∀ r : BareRom, decodeRom (toBA romBs) = some r → r.nodes.size ≤ depthCap.toNat →
          res = 1#64) →
        Q (res, ()) m'

/-- Exact specification for `bare_slice_le(wire, off1, len1, off2, len2)`. -/
def sliceLeSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (wire, off1, len1, off2, len2, ()) m Q _ =>
    ∃ (wbs : List UInt8) (R : Mem 64 → Prop),
      (bytes wire wbs ⋆ R) m ∧ wbs.length < 2 ^ 60 ∧
      off1.toNat + len1.toNat ≤ wbs.length ∧ off2.toNat + len2.toNat ≤ wbs.length ∧
      Q (if sliceLe (toBA wbs) (off1.toNat, len1.toNat) (off2.toNat, len2.toNat)
         then 1#64 else 0#64, ()) m

/-- Exact specification for `bare_slice_eq(wire, off1, len1, off2, len2)`. -/
def sliceEqSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (wire, off1, len1, off2, len2, ()) m Q _ =>
    ∃ (wbs : List UInt8) (R : Mem 64 → Prop),
      (bytes wire wbs ⋆ R) m ∧ wbs.length < 2 ^ 60 ∧
      off1.toNat + len1.toNat ≤ wbs.length ∧ off2.toNat + len2.toNat ≤ wbs.length ∧
      Q (if wireSlice (toBA wbs) (off1.toNat, len1.toNat) ==
            wireSlice (toBA wbs) (off2.toNat, len2.toNat)
         then 1#64 else 0#64, ()) m

/-- Exact specification for `bare_copy_pairs(src, dst, src_i, src_end, dst_i)`. -/
def copyPairsSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (src, dst, srcI, srcEnd, dstI, ()) m Q _ =>
    ∃ (ss ds : List (BitVec 64)) (cap : Nat) (R : Mem 64 → Prop),
      (array (t := i64) src ss ⋆ array (t := i64) dst ds ⋆ R) m ∧
      ss.length = 2 * cap ∧ ds.length = 2 * cap ∧
      srcI.toNat ≤ srcEnd.toNat ∧ srcEnd.toNat ≤ cap ∧
      dstI.toNat + (srcEnd.toNat - srcI.toNat) ≤ cap ∧ cap < 2 ^ 30 ∧
      ∀ ds' m', ds'.length = ds.length →
        pairsSlice ds' 0 dstI.toNat = pairsSlice ds 0 dstI.toNat →
        pairsSlice ds' dstI.toNat (srcEnd.toNat - srcI.toNat) =
          pairsSlice ss srcI.toNat (srcEnd.toNat - srcI.toNat) →
        (array (t := i64) src ss ⋆ array (t := i64) dst ds' ⋆ R) m' →
        Q (dstI + (srcEnd - srcI), ()) m'

/-- Exact specification for `bare_merge_run(wire, src, dst, lo, mid, hi)`:
merges two `sliceLe`-sorted adjacent runs `[lo, mid)` and `[mid, hi)` into a `sliceLe`-sorted
permutation at `dst[lo..hi)`, leaving `dst[0..lo)` intact. -/
def mergeRunSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (wire, src, dst, lo, mid, hi, ()) m Q _ =>
    ∃ (wbs : List UInt8) (ss ds : List (BitVec 64)) (cap : Nat) (R : Mem 64 → Prop),
      (bytes wire wbs ⋆ array (t := i64) src ss ⋆ array (t := i64) dst ds ⋆ R) m ∧
      wbs.length < 2 ^ 60 ∧ ss.length = 2 * cap ∧ ds.length = 2 * cap ∧
      lo.toNat ≤ mid.toNat ∧ mid.toNat ≤ hi.toNat ∧ hi.toNat ≤ cap ∧ cap < 2 ^ 30 ∧
      PairsInBounds wbs.length (pairsSlice ss lo.toNat (hi.toNat - lo.toNat)) ∧
      (pairsSlice ss lo.toNat (mid.toNat - lo.toNat)).Pairwise
        (fun a b => sliceLe (toBA wbs) a b = true) ∧
      (pairsSlice ss mid.toNat (hi.toNat - mid.toNat)).Pairwise
        (fun a b => sliceLe (toBA wbs) a b = true) ∧
      ∀ ds' m', ds'.length = ds.length →
        pairsSlice ds' 0 lo.toNat = pairsSlice ds 0 lo.toNat →
        List.Perm (pairsSlice ds' lo.toNat (hi.toNat - lo.toNat))
          (pairsSlice ss lo.toNat (hi.toNat - lo.toNat)) →
        (pairsSlice ds' lo.toNat (hi.toNat - lo.toNat)).Pairwise
          (fun a b => sliceLe (toBA wbs) a b = true) →
        (bytes wire wbs ⋆ array (t := i64) src ss ⋆ array (t := i64) dst ds' ⋆ R) m' →
        Q (hi, ()) m'

/-- Exact specification for `bare_merge_pass(wire, src, dst, n, width)`:
merges all `width`-sized sorted blocks of `src[0..n)` into `2*width`-sized sorted blocks in
`dst[0..n)`. -/
def mergePassSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (wire, src, dst, n, width, ()) m Q _ =>
    ∃ (wbs : List UInt8) (ss ds : List (BitVec 64)) (cap : Nat) (R : Mem 64 → Prop),
      (bytes wire wbs ⋆ array (t := i64) src ss ⋆ array (t := i64) dst ds ⋆ R) m ∧
      wbs.length < 2 ^ 60 ∧ ss.length = 2 * cap ∧ ds.length = 2 * cap ∧
      n.toNat ≤ cap ∧ 0 < width.toNat ∧ width.toNat < 2 ^ 30 ∧ cap < 2 ^ 30 ∧
      PairsInBounds wbs.length (pairsSlice ss 0 n.toNat) ∧
      (∀ k, k * width.toNat < n.toNat →
        (pairsSlice ss (k * width.toNat)
          (min width.toNat (n.toNat - k * width.toNat))).Pairwise
          (fun a b => sliceLe (toBA wbs) a b = true)) ∧
      ∀ ds' m', ds'.length = ds.length →
        List.Perm (pairsSlice ds' 0 n.toNat) (pairsSlice ss 0 n.toNat) →
        (∀ k, k * (2 * width.toNat) < n.toNat →
          (pairsSlice ds' (k * (2 * width.toNat))
            (min (2 * width.toNat) (n.toNat - k * (2 * width.toNat)))).Pairwise
            (fun a b => sliceLe (toBA wbs) a b = true)) →
        (bytes wire wbs ⋆ array (t := i64) src ss ⋆ array (t := i64) dst ds' ⋆ R) m' →
        Q (n, ()) m'

/-- Exact specification for `bare_check_no_dup_keys(wire, descs, tmp, n)`:
returns `1#64` iff all `n` key wire slices in `descs[0..n)` are pairwise distinct, else `0#64`! -/
def checkNoDupKeysSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (wire, descs, tmp, n, ()) m Q _ =>
    ∃ (wbs : List UInt8) (ds ts : List (BitVec 64)) (cap : Nat) (R : Mem 64 → Prop),
      (bytes wire wbs ⋆ array (t := i64) descs ds ⋆ array (t := i64) tmp ts ⋆ R) m ∧
      wbs.length < 2 ^ 60 ∧ ds.length = 2 * cap ∧ ts.length = 2 * cap ∧
      n.toNat ≤ cap ∧ cap < 2 ^ 30 ∧
      PairsInBounds wbs.length (pairsSlice ds 0 n.toNat) ∧
      ∀ ds' ts' m', ds'.length = ds.length → ts'.length = ts.length →
        (bytes wire wbs ⋆ array (t := i64) descs ds' ⋆ array (t := i64) tmp ts' ⋆ R) m' →
        Q (if hasNoDupsB ((pairsSlice ds 0 n.toNat).map (wireSlice (toBA wbs)))
           then 1#64 else 0#64, ()) m'

/-- Exact specification for `bare_eval_leaf(rom, tid, wire, pos, wire_len, out_tn)`. -/
def evalLeafSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (rom, tid, wire, pos, wireLen, outTn, ()) m Q _ =>
    ∃ (r : BareRom) (wbs : List UInt8) (t0 t1 t2 : BitVec 64) (R : Mem 64 → Prop),
      (bytes rom (encodeRom r).data.toList ⋆ bytes wire wbs ⋆
        array (t := i64) outTn [t0, t1, t2] ⋆ R) m ∧
      r.Wf ∧ (encodeRom r).size < 2 ^ 60 ∧
      wireLen.toNat = wbs.length ∧ pos.toNat ≤ wbs.length ∧ wbs.length < 2 ^ 60 ∧
      ∃ htid : tid.toNat < r.nodes.size,
        match vmEvalLeaf r r.nodes[tid.toNat] (toBA wbs) pos.toNat with
        | some (ep, tn) =>
          ∀ m', (bytes rom (encodeRom r).data.toList ⋆ bytes wire wbs ⋆
            array (t := i64) outTn [tn.kind.toBitVec, tn.a.toBitVec, tn.b.toBitVec] ⋆ R) m' →
            Q (BitVec.ofNat 64 ep, ()) m'
        | none =>
          ∀ t0' t1' t2' m', (bytes rom (encodeRom r).data.toList ⋆ bytes wire wbs ⋆
            array (t := i64) outTn [t0', t1', t2'] ⋆ R) m' →
            Q (0xFFFFFFFFFFFFFFFF#64, ()) m'

/-- Exact specification for `bare_emit_tape(work, tape_wpos, tape_wlim, k, a, b)`. -/
def emitTapeSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (work, twpos, twlim, k, a, b, ()) m Q _ =>
    ∃ (ws : List (BitVec 64)) (R : Mem 64 → Prop),
      (array (t := i64) work ws ⋆ R) m ∧
      twpos.toNat ≤ twlim.toNat ∧ twlim.toNat ≤ ws.length ∧ ws.length < 2 ^ 32 ∧
      if twpos.toNat + 3 ≤ twlim.toNat then
        ∀ m', (array (t := i64) work
            (((ws.set twpos.toNat k).set (twpos.toNat + 1) a).set (twpos.toNat + 2) b) ⋆ R) m' →
          Q (BitVec.ofNat 64 (twpos.toNat + 3), ()) m'
      else
        Q (0xFFFFFFFFFFFFFFFF#64, ()) m

/-- Exact specification for `bare_vm_exec(rom, rom_len, wire, wire_len, work, cfg)`:
unconditional soundness + completeness + flat-tape fidelity against `Bare.Denote`! -/
def vmExecSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (rom, romLen, wire, wireLen, work, cfg, ()) m Q _ =>
    ∃ (romBs wbs : List UInt8) (ws : List (BitVec 64)) (R : Mem 64 → Prop),
      (bytes rom romBs ⋆ bytes wire wbs ⋆ array (t := i64) work ws ⋆ R) m ∧
      romLen.toNat = romBs.length ∧ wireLen.toNat = wbs.length ∧
      romBs.length < 2 ^ 60 ∧ wbs.length < 2 ^ 60 ∧
      cfg.toNat % 2 ^ 32 ≤ ws.length ∧ ws.length < 2 ^ 32 ∧
      let workWords := cfg.toNat % 2 ^ 32
      let rootRaw := (cfg.toNat / 2 ^ 32) % 2 ^ 31
      let emitTape := cfg.toNat / 2 ^ 63 ≠ 0
      ∀ rc ws' m', ws'.length = ws.length →
        (bytes rom romBs ⋆ bytes wire wbs ⋆ array (t := i64) work ws' ⋆ R) m' →
        (rc ≠ 0xFFFFFFFFFFFFFFFF#64 →
          ∃ (r : BareRom) (rootTid : Nat) (ty : ResolvedTy)
            (tape : List TapeNode) (v : BareVal),
            decodeRom (toBA romBs) = some r ∧
            rootTid = (if rootRaw = 0x7FFFFFFF then r.nodes.size - 1 else rootRaw) ∧
            rootTid < r.nodes.size ∧
            romToResolvedTy? r rootTid = some ty ∧
            vmRunExact r (toBA wbs) rootTid = some tape ∧
            decodeExact ty (toBA wbs) = some v ∧
            encode ty v = toBA wbs ∧
            encodeTapeNodes (toBA wbs) tape = some (toBA wbs) ∧
            (if emitTape then
              rc.toNat = tape.length ∧
              3 * tape.length ≤ ws'.length ∧
              bytesOf (t := i64) (ws'.take (3 * tape.length)) =
                (tapeNodesToBytes tape).data.toList
             else rc = 0#64)) →
        (∀ (r : BareRom) (ty : ResolvedTy),
          decodeRom (toBA romBs) = some r →
          let rootTid := if rootRaw = 0x7FFFFFFF then r.nodes.size - 1 else rootRaw
          rootTid < r.nodes.size →
          romToResolvedTy? r rootTid = some ty →
          wbs.length ≤ 0x0FFFFFFF →
          r.nodes.size ≤ workWords →
          vmScratchWords r wbs.length ≤ workWords →
          (∀ tape, vmRunExact r (toBA wbs) rootTid = some tape →
            emitTape → vmScratchWords r wbs.length + 3 * tape.length ≤ workWords) →
          rc = 0xFFFFFFFFFFFFFFFF#64 → decodeExact ty (toBA wbs) = none) →
        Q (rc, ()) m'

/-- Exact specification for `bare_validate_exact(rom, rom_len, wire, wire_len, work, work_len)`. -/
def validateExactSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (rom, romLen, wire, wireLen, work, workLen, ()) m Q _ =>
    ∃ (romBs wbs wb : List UInt8) (R : Mem 64 → Prop),
      (bytes rom romBs ⋆ bytes wire wbs ⋆ bytes work wb ⋆ R) m ∧
      romLen.toNat = romBs.length ∧ wireLen.toNat = wbs.length ∧ workLen.toNat = wb.length ∧
      romBs.length < 2 ^ 60 ∧ wbs.length < 2 ^ 60 ∧ wb.length < 2 ^ 60 ∧
      ∀ rc wb' m', wb'.length = wb.length →
        (bytes rom romBs ⋆ bytes wire wbs ⋆ bytes work wb' ⋆ R) m' →
        (rc = 0#64 ∨ rc = 1#64) →
        (rc = 1#64 →
          ∃ (r : BareRom) (ty : ResolvedTy) (v : BareVal),
            decodeRom (toBA romBs) = some r ∧
            romToResolvedTy? r (r.nodes.size - 1) = some ty ∧
            decodeExact ty (toBA wbs) = some v ∧
            encode ty v = toBA wbs) →
        (∀ (r : BareRom) (ty : ResolvedTy),
          decodeRom (toBA romBs) = some r →
          romToResolvedTy? r (r.nodes.size - 1) = some ty →
          wbs.length ≤ 0x0FFFFFFF →
          let ww := min (wb.length / 8) 0xFFFFFFFF
          r.nodes.size ≤ ww → vmScratchWords r wbs.length ≤ ww →
          rc = 0#64 → decodeExact ty (toBA wbs) = none) →
        Q (rc, ()) m'

/-- Exact specification for `bare_validate_tid(rom, rom_len, wire, wire_len, work, tid_wlen)`. -/
def validateTidSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (rom, romLen, wire, wireLen, work, tidWlen, ()) m Q _ =>
    ∃ (romBs wbs wb : List UInt8) (R : Mem 64 → Prop),
      (bytes rom romBs ⋆ bytes wire wbs ⋆ bytes work wb ⋆ R) m ∧
      romLen.toNat = romBs.length ∧ wireLen.toNat = wbs.length ∧
      tidWlen.toNat % 2 ^ 32 ≤ wb.length ∧
      romBs.length < 2 ^ 60 ∧ wbs.length < 2 ^ 60 ∧ wb.length < 2 ^ 60 ∧
      let tid := tidWlen.toNat / 2 ^ 32
      let wlen := tidWlen.toNat % 2 ^ 32
      ∀ rc wb' m', wb'.length = wb.length →
        (bytes rom romBs ⋆ bytes wire wbs ⋆ bytes work wb' ⋆ R) m' →
        (rc = 0#64 ∨ rc = 1#64) →
        (rc = 1#64 →
          ∃ (r : BareRom) (ty : ResolvedTy) (v : BareVal),
            decodeRom (toBA romBs) = some r ∧
            tid < r.nodes.size ∧
            romToResolvedTy? r tid = some ty ∧
            decodeExact ty (toBA wbs) = some v ∧
            encode ty v = toBA wbs) →
        (∀ (r : BareRom) (ty : ResolvedTy),
          decodeRom (toBA romBs) = some r →
          tid < 0x7FFFFFFF → tid < r.nodes.size →
          romToResolvedTy? r tid = some ty →
          wbs.length ≤ 0x0FFFFFFF →
          r.nodes.size ≤ wlen / 8 → vmScratchWords r wbs.length ≤ wlen / 8 →
          rc = 0#64 → decodeExact ty (toBA wbs) = none) →
        Q (rc, ()) m'

/-- Exact specification for `bare_decode_tape(rom, rom_len, wire, wire_len, work, work_len)`. -/
def decodeTapeSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (rom, romLen, wire, wireLen, work, workLen, ()) m Q _ =>
    ∃ (romBs wbs wb : List UInt8) (R : Mem 64 → Prop),
      (bytes rom romBs ⋆ bytes wire wbs ⋆ bytes work wb ⋆ R) m ∧
      romLen.toNat = romBs.length ∧ wireLen.toNat = wbs.length ∧ workLen.toNat = wb.length ∧
      romBs.length < 2 ^ 60 ∧ wbs.length < 2 ^ 60 ∧ wb.length < 2 ^ 60 ∧
      ∀ rc wb' m', wb'.length = wb.length →
        (bytes rom romBs ⋆ bytes wire wbs ⋆ bytes work wb' ⋆ R) m' →
        (rc ≠ 0xFFFFFFFFFFFFFFFF#64 →
          ∃ (r : BareRom) (ty : ResolvedTy) (tape : List TapeNode) (v : BareVal),
            decodeRom (toBA romBs) = some r ∧
            romToResolvedTy? r (r.nodes.size - 1) = some ty ∧
            vmRunExact r (toBA wbs) (r.nodes.size - 1) = some tape ∧
            decodeExact ty (toBA wbs) = some v ∧
            encode ty v = toBA wbs ∧
            encodeTapeNodes (toBA wbs) tape = some (toBA wbs) ∧
            rc.toNat = tape.length ∧
            24 * tape.length ≤ wb'.length ∧
            wb'.take (24 * tape.length) = (tapeNodesToBytes tape).data.toList) →
        (∀ (r : BareRom) (ty : ResolvedTy),
          decodeRom (toBA romBs) = some r →
          romToResolvedTy? r (r.nodes.size - 1) = some ty →
          wbs.length ≤ 0x0FFFFFFF →
          let ww := min (wb.length / 8) 0xFFFFFFFF
          r.nodes.size ≤ ww → vmScratchWords r wbs.length ≤ ww →
          (∀ tape, vmRunExact r (toBA wbs) (r.nodes.size - 1) = some tape →
            vmScratchWords r wbs.length + 3 * tape.length ≤ ww) →
          rc = 0xFFFFFFFFFFFFFFFF#64 → decodeExact ty (toBA wbs) = none) →
        Q (rc, ()) m'

/-- Exact specification for `bare_copy_bytes(src, soff, dst, doff, n)`. -/
def copyBytesSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (src, soff, dst, doff, n, ()) m Q _ =>
    ∃ (sbs dbs : List UInt8) (R : Mem 64 → Prop),
      (bytes src sbs ⋆ bytes dst dbs ⋆ R) m ∧
      soff.toNat + n.toNat ≤ sbs.length ∧ doff.toNat + n.toNat ≤ dbs.length ∧
      sbs.length < 2 ^ 60 ∧ dbs.length < 2 ^ 60 ∧
      ∀ dbs' m', dbs'.length = dbs.length →
        dbs'.take doff.toNat = dbs.take doff.toNat →
        (dbs'.drop doff.toNat).take n.toNat = (sbs.drop soff.toNat).take n.toNat →
        (bytes src sbs ⋆ bytes dst dbs' ⋆ R) m' →
        Q (BitVec.ofNat 64 (doff.toNat + n.toNat), ()) m'

/-- Exact specification for `bare_write_fixed_le(out, pos, cap, k, val)`. -/
def writeFixedLeSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (out, pos, cap, k, val, ()) m Q _ =>
    ∃ (obs : List UInt8) (R : Mem 64 → Prop),
      (bytes out obs ⋆ R) m ∧
      cap.toNat = obs.length ∧ pos.toNat ≤ obs.length ∧ obs.length < 2 ^ 60 ∧
      (k.toNat = 1 ∨ k.toNat = 2 ∨ k.toNat = 4 ∨ k.toNat = 8) ∧
      if pos.toNat + k.toNat ≤ obs.length then
        let enc := (encodeFixedLE k.toNat (val.toNat % 256 ^ k.toNat)).data.toList
        ∀ obs' m', obs'.length = obs.length →
          obs'.take pos.toNat = obs.take pos.toNat →
          (obs'.drop pos.toNat).take k.toNat = enc →
          (bytes out obs' ⋆ R) m' →
          Q (BitVec.ofNat 64 (pos.toNat + k.toNat), ()) m'
      else
        Q (0xFFFFFFFFFFFFFFFF#64, ()) m

/-- Exact specification for `bare_encode_tape(wire, wire_len, tape, tape_bytes, out, out_cap)`. -/
def encodeTapeSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (wire, wireLen, tape, tapeBytes, out, outCap, ()) m Q _ =>
    ∃ (wbs tbs obs : List UInt8) (R : Mem 64 → Prop),
      (bytes wire wbs ⋆ bytes tape tbs ⋆ bytes out obs ⋆ R) m ∧
      wireLen.toNat = wbs.length ∧ tapeBytes.toNat = tbs.length ∧ outCap.toNat = obs.length ∧
      wbs.length < 2 ^ 60 ∧ tbs.length < 2 ^ 60 ∧ obs.length < 2 ^ 60 ∧
      ∀ rc obs' m', obs'.length = obs.length →
        (bytes wire wbs ⋆ bytes tape tbs ⋆ bytes out obs' ⋆ R) m' →
        (rc ≠ 0xFFFFFFFFFFFFFFFF#64 →
          ∃ (nodes : List TapeNode) (enc : ByteArray),
            decodeTapeBytes (toBA tbs) = some nodes ∧
            encodeTapeNodes (toBA wbs) nodes = some enc ∧
            rc.toNat = enc.size ∧
            enc.size ≤ obs'.length ∧
            obs'.take enc.size = enc.data.toList) →
        (∀ (nodes : List TapeNode) (enc : ByteArray),
          decodeTapeBytes (toBA tbs) = some nodes →
          encodeTapeNodes (toBA wbs) nodes = some enc →
          enc.size ≤ obs.length →
          rc = BitVec.ofNat 64 enc.size ∧ obs'.take enc.size = enc.data.toList) →
        Q (rc, ()) m'

/-- Closed specification environment for all 27 C0 functions of `barevm_module`. -/
def bareVmEnv : Env
  | "bare_zigzag_enc",          [.bits 64], [.bits 64] => zigzagEncSpec
  | "bare_zigzag_dec",          [.bits 64], [.bits 64] => zigzagDecSpec
  | "bare_rd_u16",              [.bits 64, .bits 64], [.bits 64] => rdU16Spec
  | "bare_rd_u32",              [.bits 64, .bits 64], [.bits 64] => rdU32Spec
  | "bare_rd_u64",              [.bits 64, .bits 64], [.bits 64] => rdU64Spec
  | "bare_read_uint",           [.bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
      readUintSpec
  | "bare_write_uint",          [.bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
      writeUintSpec
  | "bare_utf8_valid",          [.bits 64, .bits 64, .bits 64], [.bits 64] => utf8ValidSpec
  | "bare_enum_has_tag",        [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
      enumHasTagSpec
  | "bare_union_find_tag",      [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
      unionFindTagSpec
  | "bare_node_is_key",         [.bits 64, .bits 64], [.bits 64] => nodeIsKeySpec
  | "bare_check_enum_tags",     [.bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
      checkEnumTagsSpec
  | "bare_check_union_arms",    [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64],
      [.bits 64] => checkUnionArmsSpec
  | "bare_check_struct_fields", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64],
      [.bits 64] => checkStructFieldsSpec
  | "bare_rom_validate_node",   [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
      romValidateNodeSpec
  | "bare_rom_validate",        [.bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
      romValidateSpec
  | "bare_slice_le",            [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
      sliceLeSpec
  | "bare_slice_eq",            [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
      sliceEqSpec
  | "bare_copy_pairs",          [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
      copyPairsSpec
  | "bare_merge_run",           [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64],
      [.bits 64] => mergeRunSpec
  | "bare_merge_pass",          [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
      mergePassSpec
  | "bare_check_no_dup_keys",   [.bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
      checkNoDupKeysSpec
  | "bare_eval_leaf",           [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64],
      [.bits 64] => evalLeafSpec
  | "bare_emit_tape",           [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64],
      [.bits 64] => emitTapeSpec
  | "bare_vm_exec",             [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64],
      [.bits 64] => vmExecSpec
  | "bare_validate_exact",      [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64],
      [.bits 64] => validateExactSpec
  | "bare_validate_tid",        [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64],
      [.bits 64] => validateTidSpec
  | "bare_decode_tape",         [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64],
      [.bits 64] => decodeTapeSpec
  | "bare_copy_bytes",          [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
      copyBytesSpec
  | "bare_write_fixed_le",      [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
      writeFixedLeSpec
  | "bare_encode_tape",         [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64],
      [.bits 64] => encodeTapeSpec
  | _, _, _ => fun _ _ _ _ => False

end

end LeanQbe.T.Frontend.Bare.Vm
