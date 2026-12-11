/*
 * Pure acyclic C0 Dynamic Multi-Chunk R0 Allocator + Growable DFS Worklist + Standalone POSIX IO
 * Runtime (`rtC0IoMod`, Self-Hosting Wave A3 / SH-3).
 *
 * Preserves the exact 33,688-byte `LcnfC0FullRt` header layout (`LcnfC0Rt` = 33,672 B + R1
 * `scratch`/`scratch_cap`) while replacing static-slab R0 OOM panics with:
 *   1. Multi-chunk OS `mmap` growth (`lcnf_host_grow_heap`), carving residual `[cur, end)` chunk
 *      tails (>= 16 B) into `free_list` / `large_free` before opening a new chunk.
 *   2. Dynamic DFS worklist doubling (`lcnf_host_grow_work`) in `lcnf_dec_ref_cold` and
 *      `lcnf_mark_persistent` so arbitrarily deep object graphs drop without stack or worklist OOM.
 *   3. External `IO.FS.Handle` (`tag == 247`) deterministic close on `m_rc: 1 -> 0` in
 *      `lcnf_free_obj` via `lcnf_host_handle_close`.
 *   4. Unboxed `RealWorld` (`EIO` / `BaseIO`) POSIX `IO` primitives constructing canonical Lean 4
 *      heap objects (`EST.Out.{ok,error}`, `IO.Error`, `IO.FS.Metadata`, `IO.FS.SystemTime`,
 *      `ByteArray`, `String`, `List String`).
 */

typedef struct {
  u64 allocs;
  u64 frees;
  u64 live;
  u64 peak_live;
  u64 persistent;
  u64 reused;
  u64 cold_decs;
  u64 bytes;
} LcnfIoStats;

typedef struct {
  u64 large_free;
  u64 ba_empty;
  u64 cur;
  u64 end;
  u64 work;
  u64 work_cap;
  u64 chunks;
  u64 nchunks;
  u64 chunks_cap;
  LcnfIoStats st;
} LcnfIoHdr;

typedef struct {
  u64 extra_args[32];
  u64 globals[4096];
  u64 free_list[64];
  LcnfIoHdr s;
  u64 scratch;
  u64 scratch_cap;
} LcnfIoFullRt;

extern void lcnf_panic(u64 rt, u64 code);
extern u64 lcnf_host_grow_heap(u64 rt, u64 min_bytes);
extern u64 lcnf_host_grow_work(u64 rt, u64 min_cap);
extern void lcnf_host_handle_close(u64 rt, u64 hid);

extern i64 lcnf_host_io_open(u64 path_ptr, u64 path_len, u64 mode);
extern i64 lcnf_host_io_read(u64 hid, u64 dst_ptr, u64 max_bytes);
extern i64 lcnf_host_io_write(u64 hid, u64 src_ptr, u64 len);
extern i64 lcnf_host_io_flush(u64 hid);
extern i64 lcnf_host_io_read_byte(u64 hid);
extern u64 lcnf_host_io_is_tty(u64 hid);
extern i64 lcnf_host_io_stat(u64 path_ptr, u64 path_len, u64 out5_ptr);
extern u64 lcnf_host_strerror_len(u64 err_code);
extern void lcnf_host_strerror_copy(u64 err_code, u64 dst_ptr, u64 max_len);
extern u64 lcnf_host_argc(u64 rt);
extern u64 lcnf_host_argv_ptr(u64 idx);
extern u64 lcnf_host_argv_len(u64 idx);
extern u64 lcnf_host_mono_ms(u64 rt);
extern u64 lcnf_host_mono_ns(u64 rt);
extern void lcnf_host_exit(u64 rt, u64 code);

/* ---- Part A: Dynamic Multi-Chunk R0 (`lcnf_alloc`, `lcnf_free_obj`, `lcnf_dec_ref_cold`,
 *              `lcnf_mark_persistent`, `lcnf_clo_under`) ---- */

void r0d_retire_chunk_tail(u64 rt) {
  LcnfIoFullRt *r = (LcnfIoFullRt *)rt;
  u64 cur = r->s.cur;
  u64 end = r->s.end;
  if (end > cur) {
    u64 rem = (end - cur) & 0xfffffffffffffff8ULL;
    if (rem >= 16ULL && rem < 268435456ULL) {
      u64 cls = rem >> 3ULL;
      *(u64 *)cur = 0ULL;
      if (cls < 64ULL) {
        *(u64 *)(cur + 8ULL) = r->free_list[cls];
        r->free_list[cls] = cur;
      } else {
        *(u64 *)(cur + 8ULL) = r->s.large_free;
        *(u64 *)(cur + 16ULL) = rem;
        r->s.large_free = cur;
      }
    }
  }
}

u64 r0d_bump_or_grow(u64 rt, u64 bytes) {
  LcnfIoFullRt *r = (LcnfIoFullRt *)rt;
  u64 cur = r->s.cur;
  u64 end = r->s.end;
  if (end < cur || bytes > end - cur) {
    r0d_retire_chunk_tail(rt);
    u64 ok = lcnf_host_grow_heap(rt, bytes);
    if (ok == 0ULL) {
      lcnf_panic(rt, 3ULL);
      return 0ULL;
    }
    cur = r->s.cur;
    end = r->s.end;
    if (end < cur || bytes > end - cur) {
      lcnf_panic(rt, 3ULL);
      return 0ULL;
    }
  }
  r->s.cur = cur + bytes;
  return cur;
}

u64 lcnf_alloc(u64 rt, u64 sz) {
  LcnfIoFullRt *r = (LcnfIoFullRt *)rt;
  if (sz > 268435448ULL) {
    lcnf_panic(rt, 2ULL);
    return 0ULL;
  }
  u64 bytes = (sz + 7ULL) & 0xfffffffffffffff8ULL;
  if (bytes < 16ULL) {
    lcnf_panic(rt, 2ULL);
    return 0ULL;
  }
  u64 cls = bytes >> 3ULL;
  u64 p = 0ULL;
  if (cls < 64ULL) {
    p = r->free_list[cls];
    if (p != 0ULL) {
      r->free_list[cls] = *(u64 *)(p + 8ULL);
      r->s.st.reused = r->s.st.reused + 1ULL;
    } else {
      p = r0d_bump_or_grow(rt, bytes);
    }
  } else {
    u64 prev = 0ULL;
    u64 lcur = r->s.large_free;
    while (lcur != 0ULL) {
      if (*(u64 *)(lcur + 16ULL) == bytes) {
        u64 nxt = *(u64 *)(lcur + 8ULL);
        if (prev != 0ULL) {
          *(u64 *)(prev + 8ULL) = nxt;
        } else {
          r->s.large_free = nxt;
        }
        p = lcur;
        r->s.st.reused = r->s.st.reused + 1ULL;
        break;
      }
      prev = lcur;
      lcur = *(u64 *)(lcur + 8ULL);
    }
    if (p == 0ULL) {
      p = r0d_bump_or_grow(rt, bytes);
    }
  }
  r->s.st.allocs = r->s.st.allocs + 1ULL;
  r->s.st.bytes = r->s.st.bytes + bytes;
  u64 live = r->s.st.live + 1ULL;
  r->s.st.live = live;
  if (live > r->s.st.peak_live) {
    r->s.st.peak_live = live;
  }
  return p;
}

void lcnf_free_obj(u64 rt, u64 o) {
  if ((o & 1ULL) != 0ULL) {
    return;
  }
  LcnfIoFullRt *r = (LcnfIoFullRt *)rt;
  u64 hdr = *(u64 *)o;
  u64 tag = hdr >> 56ULL;
  u64 bytes = 0ULL;
  if (tag == 246ULL) {
    u64 cap = *(u64 *)(o + 16ULL);
    if (cap > 33554428ULL) {
      lcnf_panic(rt, 5ULL);
      return;
    }
    bytes = 24ULL + 8ULL * cap;
  } else if (tag == 247ULL) {
    u64 hid = *(u64 *)(o + 8ULL);
    lcnf_host_handle_close(rt, hid);
    bytes = (hdr >> 32ULL) & 0xffffULL;
  } else if (tag == 248ULL) {
    u64 esz = (hdr >> 48ULL) & 127ULL;
    u64 cap = *(u64 *)(o + 16ULL);
    if (cap > 268435455ULL) {
      lcnf_panic(rt, 5ULL);
      return;
    }
    bytes = (24ULL + esz * cap + 7ULL) & 0xfffffffffffffff8ULL;
  } else if (tag == 249ULL) {
    u64 cap = *(u64 *)(o + 16ULL);
    if (cap > 268435415ULL) {
      lcnf_panic(rt, 5ULL);
      return;
    }
    bytes = (32ULL + cap + 7ULL) & 0xfffffffffffffff8ULL;
  } else if (tag == 250ULL) {
    u64 cap = *(u64 *)(o + 8ULL) & 0xffffffffULL;
    if (cap > 33554429ULL) {
      lcnf_panic(rt, 5ULL);
      return;
    }
    bytes = 16ULL + 8ULL * cap;
  } else {
    bytes = (hdr >> 32ULL) & 0xffffULL;
  }
  if ((bytes & 7ULL) != 0ULL || bytes < 16ULL || bytes >= 268435456ULL) {
    lcnf_panic(rt, 5ULL);
    return;
  }
  u64 cls = bytes >> 3ULL;
  *(u64 *)o = 0ULL;
  if (cls < 64ULL) {
    *(u64 *)(o + 8ULL) = r->free_list[cls];
    r->free_list[cls] = o;
  } else {
    *(u64 *)(o + 8ULL) = r->s.large_free;
    *(u64 *)(o + 16ULL) = bytes;
    r->s.large_free = o;
  }
  r->s.st.frees = r->s.st.frees + 1ULL;
  r->s.st.live = r->s.st.live - 1ULL;
}

void lcnf_dec_ref_cold(u64 rt, u64 o) {
  LcnfIoFullRt *r = (LcnfIoFullRt *)rt;
  r->s.st.cold_decs = r->s.st.cold_decs + 1ULL;
  if ((o & 1ULL) != 0ULL) {
    return;
  }
  u64 w = r->s.work;
  u64 cap = r->s.work_cap;
  if (cap == 0ULL) {
    u64 ok0 = lcnf_host_grow_work(rt, 1024ULL);
    if (ok0 == 0ULL) {
      lcnf_panic(rt, 4ULL);
      return;
    }
    w = r->s.work;
    cap = r->s.work_cap;
  }
  ((u64 *)w)[0ULL] = o;
  u64 len = 1ULL;
  while (len > 0ULL) {
    len = len - 1ULL;
    u64 x = ((u64 *)w)[len];
    u64 hdr = *(u64 *)x;
    u64 tag = hdr >> 56ULL;
    u64 n = 0ULL;
    u64 off = 8ULL;
    if (tag == 245ULL) {
      u64 cmeta = *(u64 *)(x + 16ULL);
      n = (cmeta >> 16ULL) & 0xffffULL;
      off = 24ULL;
    } else if (tag == 246ULL) {
      n = *(u64 *)(x + 8ULL);
      off = 24ULL;
    } else if (tag <= 244ULL) {
      n = (hdr >> 48ULL) & 0xffULL;
      off = 8ULL;
    }
    u64 i = 0ULL;
    while (i < n) {
      u64 c = *(u64 *)(x + off + 8ULL * i);
      if ((c & 1ULL) == 0ULL) {
        u64 chdr = *(u64 *)c;
        u64 crc = chdr & 0xffffffffULL;
        if (crc == 1ULL) {
          if (len == cap) {
            u64 ok = lcnf_host_grow_work(rt, len + 1ULL);
            if (ok == 0ULL) {
              lcnf_panic(rt, 4ULL);
              return;
            }
            w = r->s.work;
            cap = r->s.work_cap;
          }
          ((u64 *)w)[len] = c;
          len = len + 1ULL;
        } else if (crc > 1ULL && crc < 2147483648ULL) {
          *(u64 *)c = chdr - 1ULL;
        }
      }
      i = i + 1ULL;
    }
    lcnf_free_obj(rt, x);
  }
}

void lcnf_mark_persistent(u64 rt, u64 o) {
  if ((o & 1ULL) != 0ULL) {
    return;
  }
  u64 hdr0 = *(u64 *)o;
  if ((hdr0 & 0xffffffffULL) == 0ULL) {
    return;
  }
  LcnfIoFullRt *r = (LcnfIoFullRt *)rt;
  *(u64 *)o = hdr0 & 0xffffffff00000000ULL;
  r->s.st.persistent = r->s.st.persistent + 1ULL;
  u64 w = r->s.work;
  u64 cap = r->s.work_cap;
  if (cap == 0ULL) {
    u64 ok0 = lcnf_host_grow_work(rt, 1024ULL);
    if (ok0 == 0ULL) {
      lcnf_panic(rt, 4ULL);
      return;
    }
    w = r->s.work;
    cap = r->s.work_cap;
  }
  ((u64 *)w)[0ULL] = o;
  u64 len = 1ULL;
  while (len > 0ULL) {
    len = len - 1ULL;
    u64 x = ((u64 *)w)[len];
    u64 hdr = *(u64 *)x;
    u64 tag = hdr >> 56ULL;
    u64 n = 0ULL;
    u64 off = 8ULL;
    if (tag == 245ULL) {
      u64 cmeta = *(u64 *)(x + 16ULL);
      n = (cmeta >> 16ULL) & 0xffffULL;
      off = 24ULL;
    } else if (tag == 246ULL) {
      n = *(u64 *)(x + 8ULL);
      off = 24ULL;
    } else if (tag <= 244ULL) {
      n = (hdr >> 48ULL) & 0xffULL;
      off = 8ULL;
    }
    u64 i = 0ULL;
    while (i < n) {
      u64 c = *(u64 *)(x + off + 8ULL * i);
      if ((c & 1ULL) == 0ULL) {
        u64 chdr = *(u64 *)c;
        if ((chdr & 0xffffffffULL) != 0ULL) {
          *(u64 *)c = chdr & 0xffffffff00000000ULL;
          r->s.st.persistent = r->s.st.persistent + 1ULL;
          if (len == cap) {
            u64 ok = lcnf_host_grow_work(rt, len + 1ULL);
            if (ok == 0ULL) {
              lcnf_panic(rt, 4ULL);
              return;
            }
            w = r->s.work;
            cap = r->s.work_cap;
          }
          ((u64 *)w)[len] = c;
          len = len + 1ULL;
        }
      }
      i = i + 1ULL;
    }
  }
}

u64 lcnf_clo_under(u64 rt, u64 f, u64 k) {
  u64 fmeta = *(u64 *)(f + 16ULL);
  u64 arity = fmeta & 0xffffULL;
  u64 nfix = (fmeta >> 16ULL) & 0xffffULL;
  if (k > 8188ULL || nfix + k > 8188ULL) {
    lcnf_panic(rt, 6ULL);
    return 0ULL;
  }
  u64 n2 = nfix + k;
  u64 sz = 24ULL + 8ULL * n2;
  u64 c = lcnf_alloc(rt, sz);
  *(u64 *)c = 1ULL | (sz << 32ULL) | (245ULL << 56ULL);
  *(u64 *)(c + 8ULL) = *(u64 *)(f + 8ULL);
  *(u64 *)(c + 16ULL) = arity | (n2 << 16ULL);
  u64 i = 0ULL;
  while (i < nfix) {
    *(u64 *)(c + 24ULL + 8ULL * i) = *(u64 *)(f + 24ULL + 8ULL * i);
    i = i + 1ULL;
  }
  u64 fhdr = *(u64 *)f;
  u64 frc = fhdr & 0xffffffffULL;
  if (frc == 1ULL) {
    lcnf_free_obj(rt, f);
  } else {
    u64 j = 0ULL;
    while (j < nfix) {
      u64 cap = *(u64 *)(f + 24ULL + 8ULL * j);
      if ((cap & 1ULL) == 0ULL) {
        u64 chdr = *(u64 *)cap;
        u64 crc = chdr & 0xffffffffULL;
        if (crc != 0ULL && crc < 2147483647ULL) {
          *(u64 *)cap = chdr + 1ULL;
        }
      }
      j = j + 1ULL;
    }
    if (frc > 1ULL && frc < 2147483648ULL) {
      *(u64 *)f = fhdr - 1ULL;
    }
  }
  return c;
}
