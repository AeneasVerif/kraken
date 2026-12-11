/*
 * Pure acyclic C0 runtime extension for Self-Hosting Wave B1 (SH-4):
 *   - `lcnf_string_is_empty(rt, s)`: `String.Internal.isEmpty` (`s : obj` owned -> `u8` `0`/`1`,
 *     reading `m_size = *(u64 *)(s + 8)` and decrementing `s`).
 *   - `lcnf_string_uget_byte(rt, s, idx)`: `String.Internal.ugetUTF8Byte` (`s : @& obj` borrowed,
 *     `idx : usize` unboxed byte offset -> `u8` byte `*(u8 *)(s + 32 + idx)`).
 *
 * All functions have <= 6 arguments (SysV x86-64 & AAPCS64 Arm64 register-only calls),
 * zero recursion, zero alloca, and zero shift/signed-overflow C99 UB.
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
