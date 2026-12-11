/*
 * Pure acyclic C0 Standalone `IO` Primitives (`c0/lcnf_c0_io_prim.c`, SH-3).
 *
 * Layered strictly AFTER `rtR0Dyn` + `rtR1` + `rtR2` + `rtR2b` + `rtSh3Ext` so `rtC0IoMod`
 * satisfies `Module.checkAcyclic = true` in strict callees-before-callers order!
 *
 * Implements Lean 4's unboxed-`RealWorld` (`EIO` / `BaseIO`) POSIX I/O boundary:
 *   - `EST.Out.ok(val)` (`ctor_0`, 16 B) & `EST.Out.error(err)` (`ctor_1`, 16 B)
 *   - `IO.Error.noFileOrDirectory` (`ctor_11`, 32 B) & `IO.Error.otherError` (`ctor_1`, 24 B)
 *   - `IO.FS.Handle.{mk, read, write, putStr, flush, getLine, isTty}` (`tag 247` external handles
 *     for opened files + tagged scalars `0/1/2` for `stdin/stdout/stderr`)
 *   - `System.FilePath.metadata` (`IO.FS.Metadata` + `IO.FS.SystemTime`)
 *   - `IO.{getArgs, monoMsNow, monoNanosNow, Process.exit}`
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
} LcnfIoPStats;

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
  LcnfIoPStats st;
} LcnfIoPHdr;

typedef struct {
  u64 extra_args[32];
  u64 globals[4096];
  u64 free_list[64];
  LcnfIoPHdr s;
  u64 scratch;
  u64 scratch_cap;
} LcnfIoPRt;

extern void lcnf_panic(u64 rt, u64 code);
extern u64 lcnf_alloc(u64 rt, u64 sz);
extern void lcnf_free_obj(u64 rt, u64 o);
extern void r2_inc_obj(u64 o);
extern void r2_mem_copy_bytes(u64 dst, u64 src, u64 len);
extern u64 r2_alloc_sarray(u64 rt, u64 size, u64 cap);
extern u64 lcnf_ba_push(u64 rt, u64 ba, u64 b);
extern u64 r2b_str_alloc_cap(u64 rt, u64 cap, u64 size, u64 length);
extern u64 lcnf_string_of_ba(u64 rt, u64 ba);
extern u64 sh3_utf8_count_codepoints(u64 data, u64 sz);

extern u64 lcnf_int_op(u64 rt, u64 op, u64 a, u64 b);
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

u64 io_unbox_hid(u64 h) {
  if ((h & 1ULL) != 0ULL) {
    return h >> 1ULL;
  }
  return *(u64 *)(h + 8ULL);
}

u64 io_mk_ok(u64 rt, u64 val) {
  u64 p = lcnf_alloc(rt, 16ULL);
  *(u64 *)p = 0x0001001000000001ULL;
  *(u64 *)(p + 8ULL) = val;
  return p;
}

u64 io_mk_err_wrap(u64 rt, u64 err_obj) {
  u64 p = lcnf_alloc(rt, 16ULL);
  *(u64 *)p = 0x0101001000000001ULL;
  *(u64 *)(p + 8ULL) = err_obj;
  return p;
}

u64 io_mk_errno_err(u64 rt, u64 err_code, u64 path_or_zero) {
  u64 mlen = lcnf_host_strerror_len(err_code);
  if (mlen > 4096ULL) {
    mlen = 4096ULL;
  }
  u64 msg = r2b_str_alloc_cap(rt, mlen + 1ULL, mlen, mlen);
  lcnf_host_strerror_copy(err_code, msg + 32ULL, mlen);
  u64 clen = sh3_utf8_count_codepoints(msg + 32ULL, mlen);
  *(u64 *)(msg + 24ULL) = clen;
  if (err_code == 2ULL && path_or_zero != 0ULL) {
    r2_inc_obj(path_or_zero);
    u64 e11 = lcnf_alloc(rt, 32ULL);
    *(u64 *)e11 = 0x0b02002000000001ULL;
    *(u64 *)(e11 + 8ULL) = path_or_zero;
    *(u64 *)(e11 + 16ULL) = msg;
    *(u32 *)(e11 + 24ULL) = (u32)err_code;
    return io_mk_err_wrap(rt, e11);
  }
  u64 e1 = lcnf_alloc(rt, 24ULL);
  *(u64 *)e1 = 0x0101001800000001ULL;
  *(u64 *)(e1 + 8ULL) = msg;
  *(u32 *)(e1 + 16ULL) = (u32)err_code;
  return io_mk_err_wrap(rt, e1);
}

u64 lcnf_io_handle_mk(u64 rt, u64 path, u64 mode) {
  u64 plen = *(u64 *)(path + 8ULL) - 1ULL;
  i64 hid = lcnf_host_io_open(path + 32ULL, plen, mode & 0xffULL);
  if (hid < 0) {
    return io_mk_errno_err(rt, (u64)(0 - hid), path);
  }
  u64 h = lcnf_alloc(rt, 16ULL);
  *(u64 *)h = 0xf700001000000001ULL;
  *(u64 *)(h + 8ULL) = (u64)hid;
  return io_mk_ok(rt, h);
}

u64 lcnf_io_handle_read(u64 rt, u64 h, u64 nbytes) {
  if (nbytes > 268435416ULL) {
    nbytes = 268435416ULL;
  }
  u64 hid = io_unbox_hid(h);
  u64 ba = r2_alloc_sarray(rt, 0ULL, nbytes);
  if (nbytes == 0ULL) {
    return io_mk_ok(rt, ba);
  }
  i64 got = lcnf_host_io_read(hid, ba + 24ULL, nbytes);
  if (got < 0) {
    lcnf_free_obj(rt, ba);
    return io_mk_errno_err(rt, (u64)(0 - got), 0ULL);
  }
  *(u64 *)(ba + 8ULL) = (u64)got;
  return io_mk_ok(rt, ba);
}

u64 lcnf_io_handle_write(u64 rt, u64 h, u64 ba) {
  u64 hid = io_unbox_hid(h);
  u64 sz = *(u64 *)(ba + 8ULL);
  i64 rc = lcnf_host_io_write(hid, ba + 24ULL, sz);
  if (rc < 0) {
    return io_mk_errno_err(rt, (u64)(0 - rc), 0ULL);
  }
  return io_mk_ok(rt, 1ULL);
}

u64 lcnf_io_handle_put_str(u64 rt, u64 h, u64 s) {
  u64 hid = io_unbox_hid(h);
  u64 sz = *(u64 *)(s + 8ULL) - 1ULL;
  i64 rc = lcnf_host_io_write(hid, s + 32ULL, sz);
  if (rc < 0) {
    return io_mk_errno_err(rt, (u64)(0 - rc), 0ULL);
  }
  return io_mk_ok(rt, 1ULL);
}

u64 lcnf_io_handle_flush(u64 rt, u64 h) {
  u64 hid = io_unbox_hid(h);
  i64 rc = lcnf_host_io_flush(hid);
  if (rc < 0) {
    return io_mk_errno_err(rt, (u64)(0 - rc), 0ULL);
  }
  return io_mk_ok(rt, 1ULL);
}

u64 lcnf_io_handle_get_line(u64 rt, u64 h) {
  u64 hid = io_unbox_hid(h);
  u64 ba = r2_alloc_sarray(rt, 0ULL, 64ULL);
  while (1ULL != 0ULL) {
    i64 ch = lcnf_host_io_read_byte(hid);
    if (ch < 0) {
      if (ch == -1) {
        break;
      }
      lcnf_free_obj(rt, ba);
      return io_mk_errno_err(rt, (u64)(0 - ch - 1), 0ULL);
    }
    u64 b = (u64)ch & 0xffULL;
    ba = lcnf_ba_push(rt, ba, b);
    if (b == 10ULL) {
      break;
    }
  }
  u64 s = lcnf_string_of_ba(rt, ba);
  return io_mk_ok(rt, s);
}

u64 lcnf_io_handle_is_tty(u64 rt, u64 h) {
  u64 hid = io_unbox_hid(h);
  return lcnf_host_io_is_tty(hid) & 1ULL;
}

u64 io_mk_sys_time(u64 rt, u64 sec, u64 nsec) {
  u64 sec_obj = lcnf_int_op(rt, 13ULL, sec, 0ULL);
  u64 t = lcnf_alloc(rt, 24ULL);
  *(u64 *)t = 0x0001001800000001ULL;
  *(u64 *)(t + 8ULL) = sec_obj;
  *(u32 *)(t + 16ULL) = (u32)nsec;
  return t;
}

u64 lcnf_io_metadata(u64 rt, u64 path) {
  LcnfIoPRt *r = (LcnfIoPRt *)rt;
  u64 scr = r->scratch;
  if (scr == 0ULL || r->scratch_cap < 8ULL) {
    lcnf_panic(rt, 3ULL);
    return 0ULL;
  }
  u64 plen = *(u64 *)(path + 8ULL) - 1ULL;
  i64 rc = lcnf_host_io_stat(path + 32ULL, plen, scr);
  if (rc < 0) {
    return io_mk_errno_err(rt, (u64)(0 - rc), path);
  }
  u64 byte_sz = *(u64 *)(scr + 0ULL);
  u64 nlinks = *(u64 *)(scr + 8ULL);
  u64 ftype = *(u64 *)(scr + 16ULL) & 0xffULL;
  u64 asec = *(u64 *)(scr + 24ULL);
  u64 ansec = *(u64 *)(scr + 32ULL);
  u64 msec = *(u64 *)(scr + 40ULL);
  u64 mnsec = *(u64 *)(scr + 48ULL);
  u64 at = io_mk_sys_time(rt, asec, ansec);
  u64 mt = io_mk_sys_time(rt, msec, mnsec);
  u64 md = lcnf_alloc(rt, 48ULL);
  *(u64 *)md = 0x0002003000000001ULL;
  *(u64 *)(md + 8ULL) = at;
  *(u64 *)(md + 16ULL) = mt;
  *(u64 *)(md + 24ULL) = byte_sz;
  *(u64 *)(md + 32ULL) = nlinks;
  *(u8 *)(md + 40ULL) = (u8)ftype;
  return io_mk_ok(rt, md);
}

u64 lcnf_io_get_args(u64 rt) {
  u64 n = lcnf_host_argc(rt);
  u64 list = 1ULL;
  u64 i = n;
  while (i > 0ULL) {
    i = i - 1ULL;
    u64 ptr = lcnf_host_argv_ptr(i);
    u64 blen = lcnf_host_argv_len(i);
    if (blen >= 268435415ULL) {
      lcnf_panic(rt, 2ULL);
      return 0ULL;
    }
    u64 clen = sh3_utf8_count_codepoints(ptr, blen);
    u64 s = r2b_str_alloc_cap(rt, blen + 1ULL, blen, clen);
    r2_mem_copy_bytes(s + 32ULL, ptr, blen);
    u64 node = lcnf_alloc(rt, 24ULL);
    *(u64 *)node = 0x0102001800000001ULL;
    *(u64 *)(node + 8ULL) = s;
    *(u64 *)(node + 16ULL) = list;
    list = node;
  }
  return list;
}

u64 lcnf_io_mono_ms_now(u64 rt) {
  u64 ms = lcnf_host_mono_ms(rt);
  return ((ms & 0x7fffffffffffffffULL) << 1ULL) | 1ULL;
}

u64 lcnf_io_mono_nanos_now(u64 rt) {
  u64 ns = lcnf_host_mono_ns(rt);
  return ((ns & 0x7fffffffffffffffULL) << 1ULL) | 1ULL;
}

u64 lcnf_io_exit(u64 rt, u64 code) {
  lcnf_host_exit(rt, code & 0xffULL);
  return 1ULL;
}
