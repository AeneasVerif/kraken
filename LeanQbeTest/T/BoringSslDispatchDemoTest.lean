/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.IL
import LeanQbe.T.Module
import LeanQbe.T.FlatLemmas
import LeanQbe.T.FlatInterp
import LeanQbe.T.PrintC
import LeanQbe.T.Native.Portable
import LeanQbe.T.Native.Interp
import LeanQbe.T.Det.Reloc
import LeanQbe.T.Det.RelocCheck
import LeanQbe.T.Det.RelocLockstep
import LeanQbe.T.Det.RelocBoundary
import LeanQbe.T.Frontend.C0.Parser
import LeanQbe.T.Frontend.C0.Lower
import LeanQbe.T.Frontend.C0.RecordBytesElab
import LeanQbe.T.Frontend.C0.Cpp.Lower
import LeanQbe.T.Frontend.C0.Cpp.Elab
import LeanQbe.T.Logic.SpecTable
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.FastInterp.Compile
import LeanQbe.T.FastInterp.SlotAlloc
import LeanQbe.T.FastInterp.Fuse
import LeanQbe.T.FastInterp.VMLemmas
import LeanQbe.T.FastInterp.Pack64
import LeanQbe.T.FastInterp.Pack64VM
import LeanQbe.T.FastInterp.Pack64Lemmas
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Module
meta import LeanQbe.T.FlatInterp
meta import LeanQbe.T.PrintC
meta import LeanQbe.T.Frontend.C0.Parser
meta import LeanQbe.T.Frontend.C0.Lower
meta import LeanQbe.T.Frontend.C0.RecordBytesElab
meta import LeanQbe.T.Frontend.C0.Cpp.Lower
meta import LeanQbe.T.Frontend.C0.Cpp.Elab
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.FastInterp.Compile
meta import LeanQbe.T.FastInterp.SlotAlloc
meta import LeanQbe.T.FastInterp.Fuse
meta import LeanQbe.T.FastInterp.VMLemmas
meta import LeanQbe.T.FastInterp.Pack64
meta import LeanQbe.T.FastInterp.Pack64VM
meta import LeanQbe.T.FastInterp.Pack64Lemmas
meta import LeanQbe.T.Native.Std3Guard

/-!
# BoringSSL End-to-End 4-Subsystem C++0 Polymorphic Dispatch Demo (`exp/CO-3`, Core)
Arch-free (`0` `Amd64` / `Arm64` imports, strict `[M6]` private-import leaf test, `<= std3`)
verification of all four BoringSSL polymorphic dispatch subsystems in a single verified
mini-TLS-1.3 pipeline (`namespace bssl`):
1. `bssl::EvpMd` (`EVP_MD`-style descriptor with `const` scalar metadata + `void` `const` virtual
   `init`/`update`/`final_md`, concrete `Sha256Md final` & `Sha384Md final`, and `evp_digest`).
2. `bssl::EvpAead` (`EVP_AEAD`-style 12-field `AeadSealParams` caller-stack parameter block +
   `seal_scatter` + optional non-pure default `cleanup` overridden with `EvpAead::cleanup` super
   call in `ChaCha20Poly1305Aead final`).
3. `bssl::Bio` + `ScopedBio` RAII (`BIO_METHOD`-style heterogeneous `MemBio final` 32B &
   `CountingSinkBio final` 24B, `bwrite`/`bread`/`ctrl` with `void *parg`, ISO `[class.cdtor]/4`
   static dispatch in `Bio` ctor/dtor, and `ScopedBio` RAII invoking `bio_->~Bio()` across normal
   and `TRY(...)` exits).
4. `bssl::SslProtocolMethod` (`SSL_PROTOCOL_METHOD`-style mixed `bool is_dtls` + virtual hooks +
   non-virtual `send_handshake_flight` calling `this->version_from_wire`, `write_message`, and
   `on_handshake_complete`, plus C-ABI boundary-checked `bssl_tls_checked_dispatch`).
-/

set_option autoImplicit false
set_option framecalc.check true
namespace LeanQbeTest.T.BoringSslDispatchDemoTest
open Std Std.ExtHashMap
open LeanQbe.T hiding TFlatFn
open LeanQbe.T.Native
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.FastInterp
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Frontend.C0.Cpp

/-! ## 0. Architecture-Isolation Guard (`0` `Amd64` / `Arm64` Imports) -/

#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let archMods := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
    s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !archMods.isEmpty then
    throwError "BoringSslDispatchDemoTest leaked arch imports: {archMods.toList}"

/-! ## 1. Four-Subsystem BoringSSL C++0 Module (`bsslDemoMod`) -/

cpp0_decl_and_record_bytes! (wf := true, prune_inline := true) bsslDemoMod
  [bssl__MsgBuf4, bssl__Word64Slot, bssl__U32Slot,
   bssl__EvpMdCtx, bssl__EvpMd, bssl__Sha256Md, bssl__Sha384Md,
   bssl__EvpAeadCtx, bssl__AeadSealParams, bssl__EvpAead,
   bssl__Aes128GcmAead, bssl__ChaCha20Poly1305Aead,
   bssl__Bio, bssl__MemBio, bssl__CountingSinkBio,
   bssl__SslState, bssl__SslProtocolMethod, bssl__Tls13Method, bssl__Dtls13Method] "
namespace bssl {
struct MsgBuf4 { u8 b0; u8 b1; u8 b2; u8 b3; u32 pad_; };
struct Word64Slot { size_t val; };
struct U32Slot { u32 val; };
struct EvpMdCtx { u64 state; u64 total_len; };
class EvpMd {
public:
  u32 nid; u32 md_size; u32 block_size;
  inline EvpMd(u32 n, u32 msz, u32 bsz) : nid(n), md_size(msz), block_size(bsz) {}
  virtual void init(EvpMdCtx *ctx) const = 0;
  virtual void update(EvpMdCtx *ctx, const u8 *in, size_t len) const = 0;
  virtual void final_md(EvpMdCtx *ctx, u8 *out) const = 0;
};
class Sha256Md final : public EvpMd {
public:
  inline Sha256Md() : EvpMd(672u, 32u, 64u) {}
  inline void init(EvpMdCtx *ctx) const override {
    ctx->state = 0x6a09e667ULL; ctx->total_len = 0ULL;
  }
  inline void update(EvpMdCtx *ctx, const u8 *in, size_t len) const override {
    u64 w = (u64)in[0] + ((u64)in[1] << 8); ctx->state = (ctx->state ^ w) + 0x100ULL;
    ctx->total_len = ctx->total_len + len;
  }
  inline void final_md(EvpMdCtx *ctx, u8 *out) const override {
    u64 h = ctx->state + ctx->total_len;
    out[0] = (u8)(h & 0xffULL); out[1] = (u8)((h >> 8) & 0xffULL);
  }
};
class Sha384Md final : public EvpMd {
public:
  inline Sha384Md() : EvpMd(673u, 48u, 128u) {}
  inline void init(EvpMdCtx *ctx) const override {
    ctx->state = 0xcbbb9d5dULL; ctx->total_len = 0ULL;
  }
  inline void update(EvpMdCtx *ctx, const u8 *in, size_t len) const override {
    u64 w = (u64)in[0] + ((u64)in[1] << 8); ctx->state = (ctx->state ^ w) + 0x200ULL;
    ctx->total_len = ctx->total_len + len;
  }
  inline void final_md(EvpMdCtx *ctx, u8 *out) const override {
    u64 h = ctx->state + (ctx->total_len << 1);
    out[0] = (u8)(h & 0xffULL); out[1] = (u8)((h >> 8) & 0xffULL);
  }
};
bool evp_digest(const EvpMd *md, EvpMdCtx *ctx, const u8 *in, size_t len, u8 *out) {
  if (md == nullptr || md->__vtag >= EvpMd::VTAG_COUNT) { return false; }
  md->init(ctx); md->update(ctx, in, len); md->final_md(ctx, out); return true;
}
struct EvpAeadCtx { u64 key_mask; u32 seal_calls; u32 clean_calls; };
struct AeadSealParams {
  u8 *out; u8 *out_tag; size_t *out_tag_len; size_t max_out_tag_len;
  const u8 *nonce; size_t nonce_len; const u8 *in; size_t in_len;
  const u8 *extra_in; size_t extra_in_len; const u8 *ad; size_t ad_len;
};
class EvpAead {
public:
  u8 key_len; u8 nonce_len; u8 overhead; u8 pad_;
  inline EvpAead(u8 kl, u8 nl, u8 ov) : key_len(kl), nonce_len(nl), overhead(ov), pad_(0u) {}
  virtual i32 seal_scatter(EvpAeadCtx *ctx, const AeadSealParams *p) const = 0;
  inline virtual void cleanup(EvpAeadCtx *ctx) const { ctx->clean_calls += 1u; }
};
class Aes128GcmAead final : public EvpAead {
public:
  inline Aes128GcmAead() : EvpAead(16u, 12u, 16u) {}
  inline i32 seal_scatter(EvpAeadCtx *ctx, const AeadSealParams *p) const override {
    if (p->max_out_tag_len < (size_t)overhead) { return 0; }
    u8 k = (u8)(ctx->key_mask & 0xffULL); p->out[0] = p->in[0] ^ k ^ p->nonce[0];
    p->out_tag[0] = (u8)(p->ad_len + p->in_len + (size_t)k);
    *(p->out_tag_len) = (size_t)overhead; ctx->seal_calls += 1u; return 1;
  }
};
class ChaCha20Poly1305Aead final : public EvpAead {
public:
  inline ChaCha20Poly1305Aead() : EvpAead(32u, 12u, 16u) {}
  inline i32 seal_scatter(EvpAeadCtx *ctx, const AeadSealParams *p) const override {
    if (p->max_out_tag_len < (size_t)overhead) { return 0; }
    u8 k = (u8)((ctx->key_mask >> 8) & 0xffULL);
    p->out[0] = (u8)(p->in[0] + k + (u8)p->extra_in_len);
    p->out_tag[0] = (u8)(p->ad[0] ^ k ^ 0xa5u); *(p->out_tag_len) = (size_t)overhead;
    ctx->seal_calls += 1u; return 1;
  }
  inline void cleanup(EvpAeadCtx *ctx) const override {
    ctx->key_mask = 0ULL; EvpAead::cleanup(ctx);
  }
};
i32 aead_seal_and_clean(const EvpAead *aead, EvpAeadCtx *ctx, const AeadSealParams *p) {
  if (aead == nullptr || aead->__vtag >= EvpAead::VTAG_COUNT) { return -1; }
  i32 ok = aead->seal_scatter(ctx, p); aead->cleanup(ctx); return ok;
}
class Bio {
protected:
  u32 base_bias_; u32 *dtor_log_;
  inline Bio(u32 *dlog, u32 bias) : base_bias_(bias), dtor_log_(dlog) {
    if (dlog != nullptr) { *dlog += tag_id(); }
  }
public:
  inline virtual u32 tag_id() const { return 1u; }
  virtual i32 bwrite(const u8 *data, u32 len) = 0; virtual i32 bread(u8 *out, u32 len) = 0;
  virtual i64 ctrl(i32 cmd, i64 larg, void *parg) = 0;
  inline virtual ~Bio() { if (dtor_log_ != nullptr) { *dtor_log_ += 100u + tag_id(); } }
};
class MemBio final : public Bio {
public:
  u8 *buf_; u32 cap_; u32 wpos_;
  inline MemBio(u8 *buf, u32 cap, u32 *dlog)
      : Bio(dlog, 10u), buf_(buf), cap_(cap), wpos_(0u) {}
  inline u32 tag_id() const override { return 7u; }
  inline i32 bwrite(const u8 *data, u32 len) override {
    if (len > 0u) { buf_[0] = data[0]; }
    wpos_ += len; return (i32)len;
  }
  inline i32 bread(u8 *out, u32 len) override {
    if (len > 0u) { out[0] = buf_[0]; }
    return (i32)(len <= wpos_ ? len : wpos_);
  }
  inline i64 ctrl(i32 cmd, i64 larg, void *parg) override {
    if (cmd == 1) { return (i64)wpos_; }
    if (cmd == 2 && parg != nullptr) {
      u32 *out_bias = reinterpret_cast<u32 *>(parg); *out_bias = base_bias_; return 1LL;
    }
    return larg;
  }
  inline ~MemBio() override { if (dtor_log_ != nullptr) { *dtor_log_ += 10u; } }
};
class CountingSinkBio final : public Bio {
public:
  u32 total_written_; u32 write_calls_;
  inline CountingSinkBio(u32 *dlog) : Bio(dlog, 20u), total_written_(0u), write_calls_(0u) {}
  inline u32 tag_id() const override { return 9u; }
  inline i32 bwrite(const u8 *data, u32 len) override {
    (void)data; total_written_ += len; write_calls_ += 1u; return (i32)len;
  }
  inline i32 bread(u8 *out, u32 len) override { (void)out; (void)len; return 0; }
  inline i64 ctrl(i32 cmd, i64 larg, void *parg) override {
    if (cmd == 1) { return (i64)total_written_; }
    if (cmd == 2 && parg != nullptr) {
      u32 *out_bias = reinterpret_cast<u32 *>(parg); *out_bias = base_bias_; return 1LL;
    }
    return larg;
  }
  inline ~CountingSinkBio() override { if (dtor_log_ != nullptr) { *dtor_log_ += 20u; } }
};
class ScopedBio {
  Bio *bio_;
public:
  inline explicit ScopedBio(Bio *b) : bio_(b) {}
  ScopedBio(const ScopedBio &) = delete;
  inline Bio *get() const { return bio_; }
  inline ~ScopedBio() { if (bio_ != nullptr) { bio_->~Bio(); } }
};
static inline expected<u32, u32> maybe_fail_step(bool should_fail, u32 val) {
  if (should_fail) { return expected<u32, u32>::err(77u); }
  return expected<u32, u32>::ok(val + 5u);
}
static inline expected<u32, u32> run_scoped_bio_try_inner(
    Bio *bio, const u8 *msg, u32 len, bool fail_midway) {
  ScopedBio guard(bio); i32 w = guard.get()->bwrite(msg, len);
  TRY(u32 step, maybe_fail_step(fail_midway, (u32)w)); return expected<u32, u32>::ok(step);
}
i64 bio_scoped_session(Bio *bio, const u8 *msg, u32 len, u32 *bias_out, bool fail_midway) {
  if (bio == nullptr || bio->__vtag >= Bio::VTAG_COUNT) { return -1LL; }
  if (fail_midway) {
    auto res = run_scoped_bio_try_inner(bio, msg, len, true);
    return res.has_value() ? (i64)res.value() : -(i64)res.error();
  }
  ScopedBio guard(bio); i32 w = guard.get()->bwrite(msg, len);
  i64 ok_bias = guard.get()->ctrl(2, 0LL, bias_out);
  if (w <= 0 || ok_bias != 1LL) { return -2LL; }
  return guard.get()->ctrl(1, 0LL, nullptr);
}
struct SslState { u16 negotiated_ver; u16 complete_flag; u32 flights; };
class SslProtocolMethod {
public:
  bool is_dtls; u8 hdr_len; u16 pad_;
  inline SslProtocolMethod(bool dtls, u8 hlen) : is_dtls(dtls), hdr_len(hlen), pad_(0u) {}
  virtual u16 version_from_wire(u16 wire_ver) const = 0;
  virtual i32 write_message(Bio *bio, const u8 *msg, u32 len) const = 0;
  virtual void on_handshake_complete(SslState *st) const = 0;
  i32 send_handshake_flight(SslState *st, Bio *bio, u16 wire_ver,
                            const u8 *msg, u32 len) const {
    if (this->__vtag >= SslProtocolMethod::VTAG_COUNT) { return -1; }
    u16 norm = this->version_from_wire(wire_ver); st->negotiated_ver = norm;
    i32 written = write_message(bio, msg, len);
    if (written > 0) { st->flights += 1u; on_handshake_complete(st); }
    return written;
  }
};
class Tls13Method final : public SslProtocolMethod {
public:
  MsgBuf4 hdr_buf_;
  inline Tls13Method() : SslProtocolMethod(false, 1u) {
    hdr_buf_.b0 = 0x16u; hdr_buf_.b1 = 0u; hdr_buf_.b2 = 0u; hdr_buf_.b3 = 0u; hdr_buf_.pad_ = 0u;
  }
  inline u16 version_from_wire(u16 wire_ver) const override {
    return wire_ver == 0x0304u ? 0x0304u : 0u;
  }
  inline i32 write_message(Bio *bio, const u8 *msg, u32 len) const override {
    i32 h = bio->bwrite(&hdr_buf_.b0, 1u); i32 b = bio->bwrite(msg, len); return h + b;
  }
  inline void on_handshake_complete(SslState *st) const override { st->complete_flag = 1u; }
};
class Dtls13Method final : public SslProtocolMethod {
public:
  MsgBuf4 hdr_buf_;
  inline Dtls13Method() : SslProtocolMethod(true, 2u) {
    hdr_buf_.b0 = 0xfeu; hdr_buf_.b1 = 0xfcu; hdr_buf_.b2 = 0u; hdr_buf_.b3 = 0u;
    hdr_buf_.pad_ = 0u;
  }
  inline u16 version_from_wire(u16 wire_ver) const override {
    return wire_ver == 0xfefcu ? 0x0304u : 0u;
  }
  inline i32 write_message(Bio *bio, const u8 *msg, u32 len) const override {
    i32 h = bio->bwrite(&hdr_buf_.b0, 2u); i32 b = bio->bwrite(msg, len); return h + b;
  }
  inline void on_handshake_complete(SslState *st) const override { st->complete_flag = 2u; }
};
u8 run_evp_stage(u8 *sub, u64 md_tag) {
  EvpMdCtx *md_ctx = reinterpret_cast<EvpMdCtx *>(sub + 16);
  MsgBuf4 *msg_buf = reinterpret_cast<MsgBuf4 *>(sub + 32);
  MsgBuf4 *dig_out = reinterpret_cast<MsgBuf4 *>(sub + 40);
  msg_buf->b0 = 0x11u; msg_buf->b1 = 0x22u; msg_buf->b2 = 0x33u; msg_buf->b3 = 0x44u;
  const EvpMd *md = nullptr;
  if (md_tag == 0ULL) {
    Sha256Md *sha256 = reinterpret_cast<Sha256Md *>(sub + 0);
    Sha256Md::init(sha256); md = sha256;
  } else {
    Sha384Md *sha384 = reinterpret_cast<Sha384Md *>(sub + 0);
    Sha384Md::init(sha384); md = sha384;
  }
  if (!evp_digest(md, md_ctx, &msg_buf->b0, 4ULL, &dig_out->b0)) { return 0u; }
  return dig_out->b0;
}
u16 run_aead_stage(u8 *sub, u64 aead_tag) {
  EvpAeadCtx *aead_ctx = reinterpret_cast<EvpAeadCtx *>(sub + 8);
  AeadSealParams *sp = reinterpret_cast<AeadSealParams *>(sub + 24);
  MsgBuf4 *ct_out = reinterpret_cast<MsgBuf4 *>(sub + 120);
  MsgBuf4 *tag_out = reinterpret_cast<MsgBuf4 *>(sub + 128);
  MsgBuf4 *nonce_buf = reinterpret_cast<MsgBuf4 *>(sub + 136);
  MsgBuf4 *in_buf = reinterpret_cast<MsgBuf4 *>(sub + 144);
  MsgBuf4 *ad_buf = reinterpret_cast<MsgBuf4 *>(sub + 152);
  Word64Slot *tag_len_slot = reinterpret_cast<Word64Slot *>(sub + 160);
  in_buf->b0 = 0x11u; ad_buf->b0 = 0x55u; nonce_buf->b0 = 0x05u; tag_len_slot->val = 0ULL;
  aead_ctx->key_mask = 0x5634ULL; aead_ctx->seal_calls = 0u; aead_ctx->clean_calls = 0u;
  sp->out = &ct_out->b0; sp->out_tag = &tag_out->b0; sp->out_tag_len = &tag_len_slot->val;
  sp->max_out_tag_len = 16ULL; sp->nonce = &nonce_buf->b0; sp->nonce_len = 4ULL;
  sp->in = &in_buf->b0; sp->in_len = 4ULL; sp->extra_in = nullptr; sp->extra_in_len = 2ULL;
  sp->ad = &ad_buf->b0; sp->ad_len = 4ULL; const EvpAead *aead = nullptr;
  if (aead_tag == 0ULL) {
    Aes128GcmAead *aes = reinterpret_cast<Aes128GcmAead *>(sub + 0);
    Aes128GcmAead::init(aes); aead = aes;
  } else {
    ChaCha20Poly1305Aead *chacha = reinterpret_cast<ChaCha20Poly1305Aead *>(sub + 0);
    ChaCha20Poly1305Aead::init(chacha); aead = chacha;
  }
  if (aead_seal_and_clean(aead, aead_ctx, sp) != 1) { return 0u; }
  u16 scrubbed = aead_ctx->key_mask == 0ULL ? 1u : 0u; u8 ct0 = sp->out[0];
  return (u16)ct0 | (u16)(scrubbed << 8);
}
u64 exec_flight_session(u8 *sub, const SslProtocolMethod *pm, Bio *bio, u16 wire_ver) {
  SslState *ssl_st = reinterpret_cast<SslState *>(sub + 48);
  MsgBuf4 *ct_msg = reinterpret_cast<MsgBuf4 *>(sub + 64);
  U32Slot *dlog_slot = reinterpret_cast<U32Slot *>(sub + 72);
  U32Slot *bias_slot = reinterpret_cast<U32Slot *>(sub + 76);
  if (bio == nullptr || bio->__vtag >= Bio::VTAG_COUNT) { return 0ULL; }
  i32 written = 0; i64 ok_bias = 0LL; i64 pending = 0LL;
  {
    ScopedBio guard(bio);
    written = pm->send_handshake_flight(ssl_st, guard.get(), wire_ver, &ct_msg->b0, 4u);
    ok_bias = guard.get()->ctrl(2, 0LL, &bias_slot->val);
    pending = guard.get()->ctrl(1, 0LL, nullptr);
  }
  if (written <= 0 || ok_bias != 1LL || pending != (i64)written) { return 0ULL; }
  return (u64)(dlog_slot->val & 0xffffu) | ((u64)written << 16) |
         ((u64)ssl_st->complete_flag << 24) | ((u64)bias_slot->val << 32);
}
u64 run_ssl_bio_stage(u8 *sub, u64 method_tag, u8 ct_byte) {
  SslState *ssl_st = reinterpret_cast<SslState *>(sub + 48);
  MsgBuf4 *ring_buf = reinterpret_cast<MsgBuf4 *>(sub + 56);
  MsgBuf4 *ct_msg = reinterpret_cast<MsgBuf4 *>(sub + 64);
  U32Slot *dlog_slot = reinterpret_cast<U32Slot *>(sub + 72);
  U32Slot *bias_slot = reinterpret_cast<U32Slot *>(sub + 76);
  ct_msg->b0 = ct_byte; dlog_slot->val = 0u; bias_slot->val = 0u;
  ssl_st->negotiated_ver = 0u; ssl_st->complete_flag = 0u; ssl_st->flights = 0u;
  if (method_tag == 0ULL) {
    MemBio *mbio = reinterpret_cast<MemBio *>(sub + 0);
    Tls13Method *tls13 = reinterpret_cast<Tls13Method *>(sub + 32);
    MemBio::init(mbio, &ring_buf->b0, 8u, &dlog_slot->val); Tls13Method::init(tls13);
    return exec_flight_session(sub, tls13, mbio, 0x0304u);
  } else {
    CountingSinkBio *sbio = reinterpret_cast<CountingSinkBio *>(sub + 0);
    Dtls13Method *dtls13 = reinterpret_cast<Dtls13Method *>(sub + 32);
    CountingSinkBio::init(sbio, &dlog_slot->val); Dtls13Method::init(dtls13);
    return exec_flight_session(sub, dtls13, sbio, 0xfefcu);
  }
}
} // namespace bssl
extern \"C\" u64 bssl_tls_checked_dispatch(u8 *arena, u64 method_tag, u64 aead_tag, u64 md_tag) {
  using namespace bssl;
  if (method_tag >= 2ULL || aead_tag >= 2ULL || md_tag >= 2ULL) { return 0ULL; }
  u8 dig0 = run_evp_stage(arena + 16, md_tag);
  u16 aead_res = run_aead_stage(arena + 64, aead_tag); u8 ct0 = (u8)(aead_res & 0xffu);
  u64 scrubbed = (u64)((aead_res >> 8) & 0xffu);
  u64 ssl_res = run_ssl_bio_stage(arena + 240, method_tag, ct0);
  return (u64)dig0 | ((u64)ct0 << 8) | (ssl_res << 16) | (scrubbed << 56);
}
"
set_option maxRecDepth 32768 in
theorem bsslDemoMod_checkAcyclic : bsslDemoMod_module.checkAcyclic = true := rfl

/-! ## 2. `PolyAt` Representation & 1-Step `FrameCalc` `fcall_tbl` Proofs (`<= std3`) -/

/-! ### 2.1 Subsystem 1: `bssl::EvpMd` (`Sha256Md` & `Sha384Md`) -/

private theorem sep_pure_pred_eq {φ : Prop} {P R : Mem 64 → Prop} :
    ((fun m => φ ∧ P m) ⋆ R) = fun m => φ ∧ (P ⋆ R) m :=
  funext fun _ => propext sep_pure_l
private theorem sep_pure_pred_r {φ : Prop} {P R : Mem 64 → Prop} :
    (P ⋆ fun m => φ ∧ R m) = fun m => φ ∧ (P ⋆ R) m := by
  rw [sep_comm, sep_pure_pred_eq]; simp only [sep_comm]
@[reducible] def EvpMd_PolyAt (tag : Nat) (hdr : bssl__EvpMd) (p : BitVec 64) : Mem 64 → Prop :=
  fun m => (tag < 2 ∧ hdr.__vtag = BitVec.ofNat 32 tag) ∧ Eq (hdr.At p) m
def evpMdInitState : Nat → BitVec 64
  | 0 => 0x6a09e667#64
  | _ => 0xcbbb9d5d#64
def evpMdUpdState (i : Nat) (st : BitVec 64) (msg : bssl__MsgBuf4) : BitVec 64 :=
  let w := msg.b0.setWidth 64 + (msg.b1.setWidth 64 <<< 8)
  match i with
  | 0 => (st ^^^ w) + 0x100#64
  | _ => (st ^^^ w) + 0x200#64
def evpMdFinalWord : Nat → BitVec 64 → BitVec 64 → BitVec 64
  | 0, st, tot => st + tot
  | _, st, tot => st + (tot <<< 1)
def evpMdFinalOut (i : Nat) (st tot : BitVec 64) (out : bssl__MsgBuf4) : bssl__MsgBuf4 :=
  let h := evpMdFinalWord i st tot
  { out with b0 := (h &&& 0xff#64).setWidth 8, b1 := ((h >>> 8) &&& 0xff#64).setWidth 8 }
def evpMdInitSpec (i : Nat) : Spec [i64, i64] [] := fun (mdPtr, ctxPtr, ()) m Q _ =>
    ∃ (hdr : bssl__EvpMd) (ctx : bssl__EvpMdCtx) (R : Mem 64 → Prop),
      (Eq (hdr.At mdPtr) ⋆ Eq (ctx.At ctxPtr) ⋆ R) m ∧ ∀ m', (Eq (hdr.At mdPtr) ⋆
        Eq (({ state := evpMdInitState i, total_len := 0#64 } : bssl__EvpMdCtx).At ctxPtr) ⋆
        R) m' → Q () m'
def evpMdInitUniformSpec : Spec [i64, i64] [] := fun (mdPtr, ctxPtr, ()) m Q _ =>
    ∃ (hdr : bssl__EvpMd) (ctx : bssl__EvpMdCtx) (R : Mem 64 → Prop),
      (Eq (hdr.At mdPtr) ⋆ Eq (ctx.At ctxPtr) ⋆ R) m ∧ ∀ (st' : BitVec 64) m',
        (Eq (hdr.At mdPtr) ⋆
          Eq (({ state := st', total_len := 0#64 } : bssl__EvpMdCtx).At ctxPtr) ⋆ R) m' →
        Q () m'
def evpMdUpdateSpec (i : Nat) : Spec [i64, i64, i64, i64] [] :=
  fun (mdPtr, ctxPtr, inPtr, len, ()) m Q _ =>
    ∃ (hdr : bssl__EvpMd) (ctx : bssl__EvpMdCtx) (msg : bssl__MsgBuf4) (R : Mem 64 → Prop),
      (Eq (hdr.At mdPtr) ⋆ Eq (ctx.At ctxPtr) ⋆ Eq (msg.At inPtr) ⋆ R) m ∧
      ∀ m', (Eq (hdr.At mdPtr) ⋆
        Eq (({ state := evpMdUpdState i ctx.state msg,
               total_len := ctx.total_len + len } : bssl__EvpMdCtx).At ctxPtr) ⋆
        Eq (msg.At inPtr) ⋆ R) m' → Q () m'
def evpMdUpdateUniformSpec : Spec [i64, i64, i64, i64] [] :=
  fun (mdPtr, ctxPtr, inPtr, len, ()) m Q _ =>
    ∃ (hdr : bssl__EvpMd) (ctx : bssl__EvpMdCtx) (msg : bssl__MsgBuf4) (R : Mem 64 → Prop),
      (Eq (hdr.At mdPtr) ⋆ Eq (ctx.At ctxPtr) ⋆ Eq (msg.At inPtr) ⋆ R) m ∧ ∀ (st' : BitVec 64) m',
        (Eq (hdr.At mdPtr) ⋆
          Eq (({ state := st', total_len := ctx.total_len + len } : bssl__EvpMdCtx).At ctxPtr) ⋆
          Eq (msg.At inPtr) ⋆ R) m' → Q () m'
def evpMdFinalSpec (i : Nat) : Spec [i64, i64, i64] [] := fun (mdPtr, ctxPtr, outPtr, ()) m Q _ =>
    ∃ (hdr : bssl__EvpMd) (ctx : bssl__EvpMdCtx) (out : bssl__MsgBuf4) (R : Mem 64 → Prop),
      (Eq (hdr.At mdPtr) ⋆ Eq (ctx.At ctxPtr) ⋆ Eq (out.At outPtr) ⋆ R) m ∧
      ∀ m', (Eq (hdr.At mdPtr) ⋆ Eq (ctx.At ctxPtr) ⋆
        Eq ((evpMdFinalOut i ctx.state ctx.total_len out).At outPtr) ⋆ R) m' → Q () m'
def evpMdFinalUniformSpec : Spec [i64, i64, i64] [] := fun (mdPtr, ctxPtr, outPtr, ()) m Q _ =>
    ∃ (hdr : bssl__EvpMd) (ctx : bssl__EvpMdCtx) (out : bssl__MsgBuf4) (R : Mem 64 → Prop),
      (Eq (hdr.At mdPtr) ⋆ Eq (ctx.At ctxPtr) ⋆ Eq (out.At outPtr) ⋆ R) m ∧
      ∀ (b0' b1' : BitVec 8) m',
        (Eq (hdr.At mdPtr) ⋆ Eq (ctx.At ctxPtr) ⋆
          Eq (({ out with b0 := b0', b1 := b1' } : bssl__MsgBuf4).At outPtr) ⋆ R) m' → Q () m'
theorem sha256_init_vthunk_spec (Γ : Env) (mdPtr ctxPtr : BitVec 64) (m : Mem 64)
    (Q : Post []) (X : XPost) (h : evpMdInitSpec 0 (mdPtr, ctxPtr, ()) m Q X) :
    Func.wp Γ bssl__Sha256Md__0__init__vthunk_body (mdPtr, ctxPtr, ()) m Q X := by
  rcases h with ⟨hdr, ctx, R, hm, hpost⟩; dsimp only [evpMdInitState] at hpost
  dsimp only [Func.wp, bssl__Sha256Md__0__init__vthunk_body]
  sym =>
    fsteps
    framecalc
theorem sha384_init_vthunk_spec (Γ : Env) (mdPtr ctxPtr : BitVec 64) (m : Mem 64)
    (Q : Post []) (X : XPost) (h : evpMdInitSpec 1 (mdPtr, ctxPtr, ()) m Q X) :
    Func.wp Γ bssl__Sha384Md__0__init__vthunk_body (mdPtr, ctxPtr, ()) m Q X := by
  rcases h with ⟨hdr, ctx, R, hm, hpost⟩; dsimp only [evpMdInitState] at hpost
  dsimp only [Func.wp, bssl__Sha384Md__0__init__vthunk_body]
  sym =>
    fsteps
    framecalc
theorem sha256_update_vthunk_spec (Γ : Env) (mdPtr ctxPtr inPtr len : BitVec 64) (m : Mem 64)
    (Q : Post []) (X : XPost) (h : evpMdUpdateSpec 0 (mdPtr, ctxPtr, inPtr, len, ()) m Q X) :
    Func.wp Γ bssl__Sha256Md__1__update__vthunk_body (mdPtr, ctxPtr, inPtr, len, ()) m Q X := by
  rcases h with ⟨hdr, ctx, msg, R, hm, hpost⟩; dsimp only [evpMdUpdState] at hpost
  dsimp only [Func.wp, bssl__Sha256Md__1__update__vthunk_body]
  sym =>
    fsteps
    framecalc
theorem sha384_update_vthunk_spec (Γ : Env) (mdPtr ctxPtr inPtr len : BitVec 64) (m : Mem 64)
    (Q : Post []) (X : XPost) (h : evpMdUpdateSpec 1 (mdPtr, ctxPtr, inPtr, len, ()) m Q X) :
    Func.wp Γ bssl__Sha384Md__1__update__vthunk_body (mdPtr, ctxPtr, inPtr, len, ()) m Q X := by
  rcases h with ⟨hdr, ctx, msg, R, hm, hpost⟩; dsimp only [evpMdUpdState] at hpost
  dsimp only [Func.wp, bssl__Sha384Md__1__update__vthunk_body]
  sym =>
    fsteps
    framecalc
theorem sha256_final_vthunk_spec (Γ : Env) (mdPtr ctxPtr outPtr : BitVec 64) (m : Mem 64)
    (Q : Post []) (X : XPost) (h : evpMdFinalSpec 0 (mdPtr, ctxPtr, outPtr, ()) m Q X) :
    Func.wp Γ bssl__Sha256Md__2__final_md__vthunk_body (mdPtr, ctxPtr, outPtr, ()) m Q X := by
  rcases h with ⟨hdr, ctx, out, R, hm, hpost⟩; dsimp only [evpMdFinalOut, evpMdFinalWord] at hpost
  dsimp only [Func.wp, bssl__Sha256Md__2__final_md__vthunk_body]
  sym =>
    fsteps
    framecalc
theorem sha384_final_vthunk_spec (Γ : Env) (mdPtr ctxPtr outPtr : BitVec 64) (m : Mem 64)
    (Q : Post []) (X : XPost) (h : evpMdFinalSpec 1 (mdPtr, ctxPtr, outPtr, ()) m Q X) :
    Func.wp Γ bssl__Sha384Md__2__final_md__vthunk_body (mdPtr, ctxPtr, outPtr, ()) m Q X := by
  rcases h with ⟨hdr, ctx, out, R, hm, hpost⟩; dsimp only [evpMdFinalOut, evpMdFinalWord] at hpost
  dsimp only [Func.wp, bssl__Sha384Md__2__final_md__vthunk_body]
  sym =>
    fsteps
    framecalc
def evpDigestSpec : Spec [i64, i64, i64, i64, i64] [.bool] :=
  fun (mdPtr, ctxPtr, inPtr, len, outPtr, ()) m Q _ =>
    ∃ (tag : Nat) (hdr : bssl__EvpMd) (ctx : bssl__EvpMdCtx)
      (msg out : bssl__MsgBuf4) (R : Mem 64 → Prop),
      mdPtr ≠ 0#64 ∧ (EvpMd_PolyAt tag hdr mdPtr ⋆ Eq (ctx.At ctxPtr) ⋆
        Eq (msg.At inPtr) ⋆ Eq (out.At outPtr) ⋆ R) m ∧
      let st1 := evpMdUpdState tag (evpMdInitState tag) msg
      let out' := evpMdFinalOut tag st1 len out
      ∀ m', (EvpMd_PolyAt tag hdr mdPtr ⋆
        Eq (({ state := st1, total_len := len } : bssl__EvpMdCtx).At ctxPtr) ⋆
        Eq (msg.At inPtr) ⋆ Eq (out'.At outPtr) ⋆ R) m' →
        Q (true, ()) m'
/-- 1-step polymorphic `fcall_tbl` proof of `bssl::evp_digest` across all 3 `EvpMd` virtual tables
(`init`, `update`, `final_md`) with ZERO subclass case splits! -/
theorem evp_digest_spec (Γ : Env) (hInit : Γ.HasTable bssl__EvpMd__vtbl__init evpMdInitSpec)
    (hUpd : Γ.HasTable bssl__EvpMd__vtbl__update evpMdUpdateSpec)
    (hFin : Γ.HasTable bssl__EvpMd__vtbl__final_md evpMdFinalSpec)
    (mdPtr ctxPtr inPtr len outPtr : BitVec 64) (m : Mem 64) (Q : Post [.bool]) (X : XPost)
    (h : evpDigestSpec (mdPtr, ctxPtr, inPtr, len, outPtr, ()) m Q X) :
    Func.wp Γ bssl__evp_digest_body (mdPtr, ctxPtr, inPtr, len, outPtr, ()) m Q X := by
  rcases h with ⟨tag, hdr, ctx, msg, out, R, hnn, hm, hpost⟩
  simp only [sep_pure_pred_eq] at hm hpost; rcases hm with ⟨⟨htag, hvtag⟩, hm⟩
  have hvtNat : hdr.__vtag.toNat = tag := by
    rw [hvtag, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hvtLt : hdr.__vtag < 2#32 := (BitVec.lt_def).mpr (by show hdr.__vtag.toNat < 2; omega)
  have hpost' : ∀ m', (Eq (hdr.At mdPtr) ⋆
      Eq (({ state := evpMdUpdState hdr.__vtag.toNat (evpMdInitState hdr.__vtag.toNat) msg,
             total_len := 0#64 + len } : bssl__EvpMdCtx).At ctxPtr) ⋆
      Eq (msg.At inPtr) ⋆ Eq ((evpMdFinalOut hdr.__vtag.toNat
        (evpMdUpdState hdr.__vtag.toNat (evpMdInitState hdr.__vtag.toNat) msg)
        (0#64 + len) out).At outPtr) ⋆ R) m' → Q (true, ()) m' := by
    intro m' hm'
    rw [hvtNat, BitVec.zero_add] at hm'
    exact hpost m' ⟨⟨htag, hvtag⟩, hm'⟩
  clear hpost; dsimp only [Func.wp, bssl__evp_digest_body]
  sym =>
    fsteps
    fcall_tbl hInit
    · fsteps
      fcall_tbl hUpd
      · fsteps
        fcall_tbl hFin
        · fsteps
          framecalc
        · tactic => change hdr.__vtag.toNat < 2; omega
      · tactic => change hdr.__vtag.toNat < 2; omega
    · tactic => change hdr.__vtag.toNat < 2; omega

/-! ### 2.2 Subsystem 2: `bssl::EvpAead` (`Aes128GcmAead` & `ChaCha20Poly1305Aead`) -/

@[reducible] def EvpAead_PolyAt (tag : Nat) (hdr : bssl__EvpAead) (p : BitVec 64) :
    Mem 64 → Prop :=
  fun m => (tag < 2 ∧ hdr.__vtag = BitVec.ofNat 32 tag) ∧ Eq (hdr.At p) m
def aeadCtByte : Nat → bssl__EvpAeadCtx → bssl__AeadSealParams →
    bssl__MsgBuf4 → bssl__MsgBuf4 → BitVec 8
  | 0, ctx, _, inB, nonceB => BitVec.setWidth 8 (BitVec.setWidth 32 inB.b0 ^^^
        BitVec.setWidth 32 (BitVec.setWidth 8 (ctx.key_mask &&& 0xff#64)) ^^^
        BitVec.setWidth 32 nonceB.b0)
  | _, ctx, sp, inB, _ => BitVec.setWidth 8 (BitVec.setWidth 32 inB.b0 +
        BitVec.setWidth 32 (BitVec.setWidth 8 ((ctx.key_mask >>> 8) &&& 0xff#64)) +
        BitVec.setWidth 32 (BitVec.setWidth 8 sp.extra_in_len))
def aeadTagByte : Nat → bssl__EvpAeadCtx → bssl__AeadSealParams → bssl__MsgBuf4 → BitVec 8
  | 0, ctx, sp, _ => BitVec.setWidth 8
      (sp.ad_len + sp.in_len + BitVec.setWidth 64 (BitVec.setWidth 8 (ctx.key_mask &&& 0xff#64)))
  | _, ctx, _, adB => BitVec.setWidth 8 (BitVec.setWidth 32 adB.b0 ^^^
        BitVec.setWidth 32 (BitVec.setWidth 8 ((ctx.key_mask >>> 8) &&& 0xff#64)) ^^^ 0xa5#32)
def aeadCleanKeyMask : Nat → BitVec 64 → BitVec 64
  | 0, km => km
  | _, _ => 0#64
def evpAeadSealSpec (i : Nat) : Spec [i64, i64, i64] [i32] :=
  fun (aeadPtr, ctxPtr, spPtr, ()) m Q _ =>
    ∃ (hdr : bssl__EvpAead) (ctx : bssl__EvpAeadCtx) (sp : bssl__AeadSealParams)
      (ctOut tagOut nonceB inB adB : bssl__MsgBuf4) (tagLen : bssl__Word64Slot)
      (R : Mem 64 → Prop),
      hdr.overhead.setWidth 64 ≤ sp.max_out_tag_len ∧
      (Eq (hdr.At aeadPtr) ⋆ Eq (ctx.At ctxPtr) ⋆ Eq (sp.At spPtr) ⋆
        Eq (ctOut.At sp.out) ⋆ Eq (tagOut.At sp.out_tag) ⋆ Eq (tagLen.At sp.out_tag_len) ⋆
        Eq (nonceB.At sp.nonce) ⋆ Eq (inB.At sp.in) ⋆ Eq (adB.At sp.ad) ⋆ R) m ∧
      let ctOut' : bssl__MsgBuf4 := { ctOut with b0 := aeadCtByte i ctx sp inB nonceB }
      let tagOut' : bssl__MsgBuf4 := { tagOut with b0 := aeadTagByte i ctx sp adB }
      let tagLen' : bssl__Word64Slot := { val := hdr.overhead.setWidth 64 }
      let ctx' : bssl__EvpAeadCtx := { ctx with seal_calls := ctx.seal_calls + 1#32 }
      ∀ m', (Eq (hdr.At aeadPtr) ⋆ Eq (ctx'.At ctxPtr) ⋆ Eq (sp.At spPtr) ⋆
        Eq (ctOut'.At sp.out) ⋆ Eq (tagOut'.At sp.out_tag) ⋆ Eq (tagLen'.At sp.out_tag_len) ⋆
        Eq (nonceB.At sp.nonce) ⋆ Eq (inB.At sp.in) ⋆ Eq (adB.At sp.ad) ⋆ R) m' →
        Q (1#32, ()) m'
def evpAeadCleanupSpec (i : Nat) : Spec [i64, i64] [] := fun (aeadPtr, ctxPtr, ()) m Q _ =>
    ∃ (hdr : bssl__EvpAead) (ctx : bssl__EvpAeadCtx) (R : Mem 64 → Prop),
      (Eq (hdr.At aeadPtr) ⋆ Eq (ctx.At ctxPtr) ⋆ R) m ∧
      let ctx' : bssl__EvpAeadCtx :=
        { ctx with key_mask := aeadCleanKeyMask i ctx.key_mask,
                   clean_calls := ctx.clean_calls + 1#32 }
      ∀ m', (Eq (hdr.At aeadPtr) ⋆ Eq (ctx'.At ctxPtr) ⋆ R) m' → Q () m'
theorem aes_seal_vthunk_spec (Γ : Env) (aeadPtr ctxPtr spPtr : BitVec 64) (m : Mem 64)
    (Q : Post [i32]) (X : XPost) (h : evpAeadSealSpec 0 (aeadPtr, ctxPtr, spPtr, ()) m Q X) :
    Func.wp Γ bssl__Aes128GcmAead__0__seal_scatter__vthunk_body
      (aeadPtr, ctxPtr, spPtr, ()) m Q X := by
  rcases h with ⟨hdr, ctx, sp, ctOut, tagOut, nonceB, inB, adB, tagLen, R, hcap, hm, hpost⟩
  have hnotLt : ¬ (sp.max_out_tag_len < hdr.overhead.setWidth 64) :=
    fun hlt => Nat.not_lt_of_ge ((BitVec.le_def).mp hcap) ((BitVec.lt_def).mp hlt)
  dsimp only [aeadCtByte, aeadTagByte] at hpost
  dsimp only [Func.wp, bssl__Aes128GcmAead__0__seal_scatter__vthunk_body]
  sym =>
    fsteps
    framecalc
theorem chacha_seal_vthunk_spec (Γ : Env) (aeadPtr ctxPtr spPtr : BitVec 64) (m : Mem 64)
    (Q : Post [i32]) (X : XPost) (h : evpAeadSealSpec 1 (aeadPtr, ctxPtr, spPtr, ()) m Q X) :
    Func.wp Γ bssl__ChaCha20Poly1305Aead__0__seal_scatter__vthunk_body
      (aeadPtr, ctxPtr, spPtr, ()) m Q X := by
  rcases h with ⟨hdr, ctx, sp, ctOut, tagOut, nonceB, inB, adB, tagLen, R, hcap, hm, hpost⟩
  have hnotLt : ¬ (sp.max_out_tag_len < hdr.overhead.setWidth 64) :=
    fun hlt => Nat.not_lt_of_ge ((BitVec.le_def).mp hcap) ((BitVec.lt_def).mp hlt)
  dsimp only [aeadCtByte, aeadTagByte] at hpost
  dsimp only [Func.wp, bssl__ChaCha20Poly1305Aead__0__seal_scatter__vthunk_body]
  sym =>
    fsteps
    framecalc
theorem aes_cleanup_vthunk_spec (Γ : Env) (aeadPtr ctxPtr : BitVec 64) (m : Mem 64)
    (Q : Post []) (X : XPost) (h : evpAeadCleanupSpec 0 (aeadPtr, ctxPtr, ()) m Q X) :
    Func.wp Γ bssl__Aes128GcmAead__1__cleanup__vthunk_body (aeadPtr, ctxPtr, ()) m Q X := by
  rcases h with ⟨hdr, ctx, R, hm, hpost⟩; dsimp only [aeadCleanKeyMask] at hpost
  dsimp only [Func.wp, bssl__Aes128GcmAead__1__cleanup__vthunk_body]
  sym =>
    fsteps
    framecalc
theorem chacha_cleanup_vthunk_spec (Γ : Env) (aeadPtr ctxPtr : BitVec 64) (m : Mem 64)
    (Q : Post []) (X : XPost) (h : evpAeadCleanupSpec 1 (aeadPtr, ctxPtr, ()) m Q X) :
    Func.wp Γ bssl__ChaCha20Poly1305Aead__1__cleanup__vthunk_body (aeadPtr, ctxPtr, ()) m Q X := by
  rcases h with ⟨hdr, ctx, R, hm, hpost⟩; dsimp only [aeadCleanKeyMask] at hpost
  dsimp only [Func.wp, bssl__ChaCha20Poly1305Aead__1__cleanup__vthunk_body]
  sym =>
    fsteps
    framecalc
def aeadSealAndCleanSpec : Spec [i64, i64, i64] [i32] := fun (aeadPtr, ctxPtr, spPtr, ()) m Q _ =>
    ∃ (tag : Nat) (hdr : bssl__EvpAead) (ctx : bssl__EvpAeadCtx) (sp : bssl__AeadSealParams)
      (ctOut tagOut nonceB inB adB : bssl__MsgBuf4) (tagLen : bssl__Word64Slot)
      (R : Mem 64 → Prop),
      aeadPtr ≠ 0#64 ∧ hdr.overhead.setWidth 64 ≤ sp.max_out_tag_len ∧
      (EvpAead_PolyAt tag hdr aeadPtr ⋆ Eq (ctx.At ctxPtr) ⋆ Eq (sp.At spPtr) ⋆
        Eq (ctOut.At sp.out) ⋆ Eq (tagOut.At sp.out_tag) ⋆ Eq (tagLen.At sp.out_tag_len) ⋆
        Eq (nonceB.At sp.nonce) ⋆ Eq (inB.At sp.in) ⋆ Eq (adB.At sp.ad) ⋆ R) m ∧
      let ctOut' : bssl__MsgBuf4 := { ctOut with b0 := aeadCtByte tag ctx sp inB nonceB }
      let tagOut' : bssl__MsgBuf4 := { tagOut with b0 := aeadTagByte tag ctx sp adB }
      let tagLen' : bssl__Word64Slot := { val := hdr.overhead.setWidth 64 }
      let ctx' : bssl__EvpAeadCtx :=
        { key_mask := aeadCleanKeyMask tag ctx.key_mask,
          seal_calls := ctx.seal_calls + 1#32,
          clean_calls := ctx.clean_calls + 1#32 }
      ∀ m', (EvpAead_PolyAt tag hdr aeadPtr ⋆ Eq (ctx'.At ctxPtr) ⋆ Eq (sp.At spPtr) ⋆
        Eq (ctOut'.At sp.out) ⋆ Eq (tagOut'.At sp.out_tag) ⋆ Eq (tagLen'.At sp.out_tag_len) ⋆
        Eq (nonceB.At sp.nonce) ⋆ Eq (inB.At sp.in) ⋆ Eq (adB.At sp.ad) ⋆ R) m' →
        Q (1#32, ()) m'
/-- 1-step polymorphic `fcall_tbl` proof of `bssl::aead_seal_and_clean` over the 12-field
`AeadSealParams` block + optional default vs overridden `cleanup` (ZERO subclass case splits!). -/
theorem aead_seal_and_clean_spec (Γ : Env)
    (hSeal : Γ.HasTable bssl__EvpAead__vtbl__seal_scatter evpAeadSealSpec)
    (hClean : Γ.HasTable bssl__EvpAead__vtbl__cleanup evpAeadCleanupSpec)
    (aeadPtr ctxPtr spPtr : BitVec 64) (m : Mem 64) (Q : Post [i32]) (X : XPost)
    (h : aeadSealAndCleanSpec (aeadPtr, ctxPtr, spPtr, ()) m Q X) :
    Func.wp Γ bssl__aead_seal_and_clean_body (aeadPtr, ctxPtr, spPtr, ()) m Q X := by
  rcases h with
    ⟨tag, hdr, ctx, sp, ctOut, tagOut, nonceB, inB, adB, tagLen, R, hnn, hcap, hm, hpost⟩
  simp only [sep_pure_pred_eq] at hm hpost; rcases hm with ⟨⟨htag, hvtag⟩, hm⟩
  have hvtNat : hdr.__vtag.toNat = tag := by
    rw [hvtag, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hvtLt : hdr.__vtag < 2#32 := (BitVec.lt_def).mpr (by show hdr.__vtag.toNat < 2; omega)
  have hpost' : ∀ m', (Eq (hdr.At aeadPtr) ⋆
      Eq (({ key_mask := aeadCleanKeyMask hdr.__vtag.toNat ctx.key_mask,
             seal_calls := ctx.seal_calls + 1#32,
             clean_calls := ctx.clean_calls + 1#32 } : bssl__EvpAeadCtx).At ctxPtr) ⋆
      Eq (sp.At spPtr) ⋆ Eq (({ ctOut with b0 := aeadCtByte hdr.__vtag.toNat ctx sp inB nonceB } :
        bssl__MsgBuf4).At sp.out) ⋆
      Eq (({ tagOut with b0 := aeadTagByte hdr.__vtag.toNat ctx sp adB } :
        bssl__MsgBuf4).At sp.out_tag) ⋆
      Eq (({ val := hdr.overhead.setWidth 64 } : bssl__Word64Slot).At sp.out_tag_len) ⋆
      Eq (nonceB.At sp.nonce) ⋆ Eq (inB.At sp.in) ⋆ Eq (adB.At sp.ad) ⋆ R) m' →
      Q (1#32, ()) m' := by
    intro m' hm'
    rw [hvtNat] at hm'
    exact hpost m' ⟨⟨htag, hvtag⟩, hm'⟩
  clear hpost; dsimp only [Func.wp, bssl__aead_seal_and_clean_body]
  sym =>
    fsteps
    fcall_tbl hSeal
    · fsteps
      fcall_tbl hClean
      · fsteps
        framecalc
      · tactic => change hdr.__vtag.toNat < 2; omega
    · tactic => change hdr.__vtag.toNat < 2; omega

/-! ### 2.3 Subsystem 3: `bssl::Bio` + `ScopedBio` RAII (`MemBio` 32B & `CountingSinkBio` 24B) -/

structure BioState where
  tag : Nat
  memBio : bssl__MemBio
  ringSlot : bssl__MsgBuf4
  sinkBio : bssl__CountingSinkBio
def BioState.base (bs : BioState) : bssl__Bio := match bs.tag with
  | 0 => bs.memBio.__base
  | _ => bs.sinkBio.__base
def memBioTailBytes (s : bssl__MemBio) : List UInt8 :=
  Int.toBytes 8 s.buf_.toInt ++ (Int.toBytes 4 s.cap_.toInt ++ Int.toBytes 4 s.wpos_.toInt)
def sinkBioTailBytes (s : bssl__CountingSinkBio) : List UInt8 :=
  Int.toBytes 4 s.total_written_.toInt ++ Int.toBytes 4 s.write_calls_.toInt
def BioState.TailAt (bs : BioState) (p : BitVec 64) : Mem 64 → Prop := match bs.tag with
  | 0 => Eq ((memBioTailBytes bs.memBio).At (p + 16#64)) ⋆ Eq (bs.ringSlot.At bs.memBio.buf_)
  | _ => Eq ((sinkBioTailBytes bs.sinkBio).At (p + 16#64))
@[reducible] def Bio_PolyAt (bs : BioState) (p : BitVec 64) : Mem 64 → Prop := fun m =>
    (bs.tag < 2 ∧ bs.base.__vtag = BitVec.ofNat 32 bs.tag ∧ p.toNat + 32 ≤ 2 ^ 64) ∧
      (Eq (bs.base.At p) ⋆ bs.TailAt p) m
private theorem memBio_split_eq (p : BitVec 64) (_hfit : p.toNat + 32 ≤ 2 ^ 64)
    (s : bssl__MemBio) :
    Eq (s.At p) = (Eq (s.__base.At p) ⋆ Eq ((memBioTailBytes s).At (p + 16#64))) := by
  have hbytes : s.toBytes = s.__base.toBytes ++ memBioTailBytes s := by
    dsimp only [bssl__MemBio.toBytes, memBioTailBytes]
    simp only [List.append_assoc]
  have hlen1 : s.__base.toBytes.length = 16 := bssl__Bio.toBytes_length s.__base
  have hlen2 : (memBioTailBytes s).length = 16 := by
    simp [memBioTailBytes, Int.toBytes_length]
  change Eq (s.toBytes.At p) = _; rw [hbytes, Mem.At_append_sep _ _ p (by omega), hlen1]
private theorem sinkBio_split_eq (p : BitVec 64) (_hfit : p.toNat + 32 ≤ 2 ^ 64)
    (s : bssl__CountingSinkBio) :
    Eq (s.At p) = (Eq (s.__base.At p) ⋆ Eq ((sinkBioTailBytes s).At (p + 16#64))) := by
  have hbytes : s.toBytes = s.__base.toBytes ++ sinkBioTailBytes s := by
    dsimp only [bssl__CountingSinkBio.toBytes, sinkBioTailBytes]
  have hlen1 : s.__base.toBytes.length = 16 := bssl__Bio.toBytes_length s.__base
  have hlen2 : (sinkBioTailBytes s).length = 8 := by
    simp [sinkBioTailBytes, Int.toBytes_length]
  change Eq (s.toBytes.At p) = _; rw [hbytes, Mem.At_append_sep _ _ p (by omega), hlen1]
def BioState.afterWrite (bs : BioState) (b0 : BitVec 8) (len : BitVec 32) : BioState :=
  match bs.tag with
  | 0 => { bs with memBio := { bs.memBio with wpos_ := bs.memBio.wpos_ + len },
                   ringSlot := { bs.ringSlot with b0 := b0 } }
  | _ => { bs with sinkBio := { bs.sinkBio with total_written_ := bs.sinkBio.total_written_ + len,
                                                write_calls_ := bs.sinkBio.write_calls_ + 1#32 } }
def BioState.pending (bs : BioState) : BitVec 32 := match bs.tag with
  | 0 => bs.memBio.wpos_
  | _ => bs.sinkBio.total_written_
def bioTagIdVal : Nat → BitVec 32
  | 0 => 7#32
  | _ => 9#32
def bioDtorDelta : Nat → BitVec 32
  | 0 => 111#32
  | _ => 121#32
def bioTagIdSpec (i : Nat) : Spec [i64] [i32] := fun (bioPtr, ()) m Q _ =>
    ∃ (bs : BioState) (R : Mem 64 → Prop),
      bs.tag = i ∧ bioPtr.toNat + 32 ≤ 2 ^ 64 ∧
      (Eq (bs.base.At bioPtr) ⋆ bs.TailAt bioPtr ⋆ R) m ∧
      ∀ m', (Eq (bs.base.At bioPtr) ⋆ bs.TailAt bioPtr ⋆ R) m' →
        Q (bioTagIdVal i, ()) m'
def bioBwriteSpec (i : Nat) : Spec [i64, i64, i32] [i32] := fun (bioPtr, msgPtr, len, ()) m Q _ =>
    ∃ (bs : BioState) (msg : bssl__MsgBuf4) (R : Mem 64 → Prop),
      bs.tag = i ∧ bioPtr.toNat + 32 ≤ 2 ^ 64 ∧ 0#32 < len ∧
      (Eq (bs.base.At bioPtr) ⋆ bs.TailAt bioPtr ⋆ Eq (msg.At msgPtr) ⋆ R) m ∧
      let bs' := bs.afterWrite msg.b0 len
      ∀ m', (Eq (bs'.base.At bioPtr) ⋆ bs'.TailAt bioPtr ⋆ Eq (msg.At msgPtr) ⋆ R) m' →
        Q (len, ()) m'
def bioBreadSpec (i : Nat) : Spec [i64, i64, i32] [i32] := fun (bioPtr, outPtr, len, ()) m Q _ =>
    ∃ (bs : BioState) (out : bssl__MsgBuf4) (R : Mem 64 → Prop),
      bs.tag = i ∧ bioPtr.toNat + 32 ≤ 2 ^ 64 ∧ 0#32 < len ∧ len ≤ bs.memBio.wpos_ ∧
      (Eq (bs.base.At bioPtr) ⋆ bs.TailAt bioPtr ⋆ Eq (out.At outPtr) ⋆ R) m ∧
      let out' : bssl__MsgBuf4 := match i with
        | 0 => { out with b0 := bs.ringSlot.b0 }
        | _ => out
      let ret : BitVec 32 := match i with | 0 => len | _ => 0#32
      ∀ m', (Eq (bs.base.At bioPtr) ⋆ bs.TailAt bioPtr ⋆ Eq (out'.At outPtr) ⋆ R) m' →
        Q (ret, ()) m'
def bioCtrl1Spec (i : Nat) : Spec [i64, i32, i64, i64] [i64] :=
  fun (bioPtr, cmd, _larg, _parg, ()) m Q _ => ∃ (bs : BioState) (R : Mem 64 → Prop),
      bs.tag = i ∧ bioPtr.toNat + 32 ≤ 2 ^ 64 ∧ cmd = 1#32 ∧
      (Eq (bs.base.At bioPtr) ⋆ bs.TailAt bioPtr ⋆ R) m ∧
      ∀ m', (Eq (bs.base.At bioPtr) ⋆ bs.TailAt bioPtr ⋆ R) m' →
        Q (bs.pending.setWidth 64, ()) m'
def bioCtrl2Spec (i : Nat) : Spec [i64, i32, i64, i64] [i64] :=
  fun (bioPtr, cmd, _larg, parg, ()) m Q _ =>
    ∃ (bs : BioState) (outSlot : bssl__U32Slot) (R : Mem 64 → Prop),
      bs.tag = i ∧ bioPtr.toNat + 32 ≤ 2 ^ 64 ∧ cmd = 2#32 ∧ parg ≠ 0#64 ∧
      (Eq (bs.base.At bioPtr) ⋆ bs.TailAt bioPtr ⋆ Eq (outSlot.At parg) ⋆ R) m ∧
      let outSlot' : bssl__U32Slot := { val := bs.base.base_bias_ }
      ∀ m', (Eq (bs.base.At bioPtr) ⋆ bs.TailAt bioPtr ⋆ Eq (outSlot'.At parg) ⋆ R) m' →
        Q (1#64, ()) m'
def bioDtorLogSpec (i : Nat) : Spec [i64] [] := fun (bioPtr, ()) m Q _ =>
    ∃ (bs : BioState) (dlog : bssl__U32Slot) (R : Mem 64 → Prop),
      bs.tag = i ∧ bioPtr.toNat + 32 ≤ 2 ^ 64 ∧ bs.base.dtor_log_ ≠ 0#64 ∧
      (Eq (bs.base.At bioPtr) ⋆ bs.TailAt bioPtr ⋆ Eq (dlog.At bs.base.dtor_log_) ⋆ R) m ∧
      let dlog' : bssl__U32Slot := { val := dlog.val + bioDtorDelta i }
      ∀ m', (Eq (bs.base.At bioPtr) ⋆ bs.TailAt bioPtr ⋆
        Eq (dlog'.At bs.base.dtor_log_) ⋆ R) m' → Q () m'
theorem memBio_tag_id_vthunk_spec (Γ : Env) (bioPtr : BitVec 64) (m : Mem 64)
    (Q : Post [i32]) (X : XPost) (h : bioTagIdSpec 0 (bioPtr, ()) m Q X) :
    Func.wp Γ bssl__MemBio__0__tag_id__vthunk_body (bioPtr, ()) m Q X := by
  rcases h with ⟨bs, R, htag, hfit, hm, hpost⟩
  simp only [BioState.base, BioState.TailAt, htag, ← sep_assoc, ← memBio_split_eq bioPtr hfit]
    at hm hpost
  dsimp only [bioTagIdVal, Func.wp, bssl__MemBio__0__tag_id__vthunk_body] at *
  sym =>
    fsteps
    framecalc
theorem sinkBio_tag_id_vthunk_spec (Γ : Env) (bioPtr : BitVec 64) (m : Mem 64)
    (Q : Post [i32]) (X : XPost) (h : bioTagIdSpec 1 (bioPtr, ()) m Q X) :
    Func.wp Γ bssl__CountingSinkBio__0__tag_id__vthunk_body (bioPtr, ()) m Q X := by
  rcases h with ⟨bs, R, htag, hfit, hm, hpost⟩
  simp only [BioState.base, BioState.TailAt, htag, ← sinkBio_split_eq bioPtr hfit]
    at hm hpost
  dsimp only [bioTagIdVal, Func.wp, bssl__CountingSinkBio__0__tag_id__vthunk_body] at *
  sym =>
    fsteps
    framecalc
theorem memBio_bwrite_vthunk_spec (Γ : Env) (bioPtr msgPtr : BitVec 64) (len : BitVec 32)
    (m : Mem 64) (Q : Post [i32]) (X : XPost)
    (h : bioBwriteSpec 0 (bioPtr, msgPtr, len, ()) m Q X) :
    Func.wp Γ bssl__MemBio__1__bwrite__vthunk_body (bioPtr, msgPtr, len, ()) m Q X := by
  rcases h with ⟨bs, msg, R, htag, hfit, hlen, hm, hpost⟩
  simp only [BioState.base, BioState.TailAt, htag, ← sep_assoc,
    ← memBio_split_eq bioPtr hfit] at hm
  let s' : bssl__MemBio := { bs.memBio with wpos_ := bs.memBio.wpos_ + len }
  let r' : bssl__MsgBuf4 := { bs.ringSlot with b0 := msg.b0 }
  have hpost' : ∀ m', (Eq (s'.At bioPtr) ⋆ Eq (r'.At bs.memBio.buf_) ⋆
      Eq (msg.At msgPtr) ⋆ R) m' → Q (len, ()) m' := by
    intro m' hm'
    rw [memBio_split_eq bioPtr hfit s'] at hm'
    refine hpost m' ?_
    simp only [BioState.afterWrite, BioState.base, BioState.TailAt, htag, ← sep_assoc]
    simpa only [s', r', sep_assoc] using hm'
  clear hpost; dsimp only [Func.wp, bssl__MemBio__1__bwrite__vthunk_body]
  sym =>
    fsteps
    framecalc
theorem sinkBio_bwrite_vthunk_spec (Γ : Env) (bioPtr msgPtr : BitVec 64) (len : BitVec 32)
    (m : Mem 64) (Q : Post [i32]) (X : XPost)
    (h : bioBwriteSpec 1 (bioPtr, msgPtr, len, ()) m Q X) :
    Func.wp Γ bssl__CountingSinkBio__1__bwrite__vthunk_body (bioPtr, msgPtr, len, ()) m Q X := by
  rcases h with ⟨bs, msg, R, htag, hfit, _hlen, hm, hpost⟩
  simp only [BioState.base, BioState.TailAt, htag,
    ← sinkBio_split_eq bioPtr hfit] at hm
  let s' : bssl__CountingSinkBio := { bs.sinkBio with
      total_written_ := bs.sinkBio.total_written_ + len,
      write_calls_ := bs.sinkBio.write_calls_ + 1#32 }
  have hpost' : ∀ m', (Eq (s'.At bioPtr) ⋆ Eq (msg.At msgPtr) ⋆ R) m' → Q (len, ()) m' := by
    intro m' hm'
    rw [sinkBio_split_eq bioPtr hfit s'] at hm'
    refine hpost m' ?_
    simp only [BioState.afterWrite, BioState.base, BioState.TailAt, htag]
    exact hm'
  clear hpost; dsimp only [Func.wp, bssl__CountingSinkBio__1__bwrite__vthunk_body]
  sym =>
    fsteps
    framecalc
theorem memBio_bread_vthunk_spec (Γ : Env) (bioPtr outPtr : BitVec 64) (len : BitVec 32)
    (m : Mem 64) (Q : Post [i32]) (X : XPost)
    (h : bioBreadSpec 0 (bioPtr, outPtr, len, ()) m Q X) :
    Func.wp Γ bssl__MemBio__2__bread__vthunk_body (bioPtr, outPtr, len, ()) m Q X := by
  rcases h with ⟨bs, out, R, htag, hfit, hlen, hle, hm, hpost⟩
  simp only [BioState.base, BioState.TailAt, htag, ← sep_assoc,
    ← memBio_split_eq bioPtr hfit] at hm hpost
  dsimp only [Func.wp, bssl__MemBio__2__bread__vthunk_body] at *
  sym =>
    fsteps
    framecalc
theorem sinkBio_bread_vthunk_spec (Γ : Env) (bioPtr outPtr : BitVec 64) (len : BitVec 32)
    (m : Mem 64) (Q : Post [i32]) (X : XPost)
    (h : bioBreadSpec 1 (bioPtr, outPtr, len, ()) m Q X) :
    Func.wp Γ bssl__CountingSinkBio__2__bread__vthunk_body (bioPtr, outPtr, len, ()) m Q X := by
  rcases h with ⟨bs, out, R, htag, hfit, _hlen, _hle, hm, hpost⟩
  simp only [BioState.base, BioState.TailAt, htag,
    ← sinkBio_split_eq bioPtr hfit] at hm hpost
  dsimp only [Func.wp, bssl__CountingSinkBio__2__bread__vthunk_body] at *
  sym =>
    fsteps
    framecalc
theorem memBio_ctrl1_vthunk_spec (Γ : Env) (bioPtr : BitVec 64) (cmd : BitVec 32)
    (larg parg : BitVec 64) (m : Mem 64) (Q : Post [i64]) (X : XPost)
    (h : bioCtrl1Spec 0 (bioPtr, cmd, larg, parg, ()) m Q X) :
    Func.wp Γ bssl__MemBio__3__ctrl__vthunk_body (bioPtr, cmd, larg, parg, ()) m Q X := by
  rcases h with ⟨bs, R, htag, hfit, hcmd, hm, hpost⟩; subst hcmd
  simp only [BioState.pending, BioState.base, BioState.TailAt, htag, ← sep_assoc,
    ← memBio_split_eq bioPtr hfit] at hm hpost
  dsimp only [Func.wp, bssl__MemBio__3__ctrl__vthunk_body]
  sym =>
    fsteps
    framecalc
theorem sinkBio_ctrl1_vthunk_spec (Γ : Env) (bioPtr : BitVec 64) (cmd : BitVec 32)
    (larg parg : BitVec 64) (m : Mem 64) (Q : Post [i64]) (X : XPost)
    (h : bioCtrl1Spec 1 (bioPtr, cmd, larg, parg, ()) m Q X) :
    Func.wp Γ bssl__CountingSinkBio__3__ctrl__vthunk_body (bioPtr, cmd, larg, parg, ()) m Q X := by
  rcases h with ⟨bs, R, htag, hfit, hcmd, hm, hpost⟩; subst hcmd
  simp only [BioState.pending, BioState.base, BioState.TailAt, htag,
    ← sinkBio_split_eq bioPtr hfit] at hm hpost
  dsimp only [Func.wp, bssl__CountingSinkBio__3__ctrl__vthunk_body]
  sym =>
    fsteps
    framecalc
theorem memBio_ctrl2_vthunk_spec (Γ : Env) (bioPtr : BitVec 64) (cmd : BitVec 32)
    (larg parg : BitVec 64) (m : Mem 64) (Q : Post [i64]) (X : XPost)
    (h : bioCtrl2Spec 0 (bioPtr, cmd, larg, parg, ()) m Q X) :
    Func.wp Γ bssl__MemBio__3__ctrl__vthunk_body (bioPtr, cmd, larg, parg, ()) m Q X := by
  rcases h with ⟨bs, outSlot, R, htag, hfit, hcmd, hparg, hm, hpost⟩; subst hcmd
  simp only [BioState.base, BioState.TailAt, htag, ← sep_assoc,
    ← memBio_split_eq bioPtr hfit] at hm hpost
  dsimp only [Func.wp, bssl__MemBio__3__ctrl__vthunk_body]
  sym =>
    fsteps
    framecalc
theorem sinkBio_ctrl2_vthunk_spec (Γ : Env) (bioPtr : BitVec 64) (cmd : BitVec 32)
    (larg parg : BitVec 64) (m : Mem 64) (Q : Post [i64]) (X : XPost)
    (h : bioCtrl2Spec 1 (bioPtr, cmd, larg, parg, ()) m Q X) :
    Func.wp Γ bssl__CountingSinkBio__3__ctrl__vthunk_body (bioPtr, cmd, larg, parg, ()) m Q X := by
  rcases h with ⟨bs, outSlot, R, htag, hfit, hcmd, hparg, hm, hpost⟩; subst hcmd
  simp only [BioState.base, BioState.TailAt, htag,
    ← sinkBio_split_eq bioPtr hfit] at hm hpost
  dsimp only [Func.wp, bssl__CountingSinkBio__3__ctrl__vthunk_body]
  sym =>
    fsteps
    framecalc
theorem memBio_vdtor_spec (Γ : Env) (bioPtr : BitVec 64) (m : Mem 64)
    (Q : Post []) (X : XPost) (h : bioDtorLogSpec 0 (bioPtr, ()) m Q X) :
    Func.wp Γ bssl__MemBio__vdtor_body (bioPtr, ()) m Q X := by
  rcases h with ⟨bs, dlog, R, htag, hfit, hnn, hm, hpost⟩
  simp only [bioDtorDelta, BioState.base, BioState.TailAt, htag, ← sep_assoc,
    ← memBio_split_eq bioPtr hfit] at hnn hm hpost
  have heq111 : ∀ v : BitVec 32, v + 10#32 + 101#32 = v + 111#32 := by
    intro v; rw [BitVec.add_assoc]; rfl
  dsimp only [Func.wp, bssl__MemBio__vdtor_body]
  sym =>
    fsteps
    tactic =>
      simp only [heq111] at *
      framecalc
theorem sinkBio_vdtor_spec (Γ : Env) (bioPtr : BitVec 64) (m : Mem 64)
    (Q : Post []) (X : XPost) (h : bioDtorLogSpec 1 (bioPtr, ()) m Q X) :
    Func.wp Γ bssl__CountingSinkBio__vdtor_body (bioPtr, ()) m Q X := by
  rcases h with ⟨bs, dlog, R, htag, hfit, hnn, hm, hpost⟩
  simp only [bioDtorDelta, BioState.base, BioState.TailAt, htag,
    ← sinkBio_split_eq bioPtr hfit] at hnn hm hpost
  have heq121 : ∀ v : BitVec 32, v + 20#32 + 101#32 = v + 121#32 := by
    intro v; rw [BitVec.add_assoc]; rfl
  dsimp only [Func.wp, bssl__CountingSinkBio__vdtor_body]
  sym =>
    fsteps
    tactic =>
      simp only [heq121] at *
      framecalc
private theorem bioState_afterWrite_tag (bs : BioState) (b0 : BitVec 8) (len : BitVec 32) :
    (bs.afterWrite b0 len).tag = bs.tag := by
  unfold BioState.afterWrite
  cases bs.tag <;> rfl
private theorem bioState_afterWrite_base (bs : BioState) (b0 : BitVec 8) (len : BitVec 32) :
    (bs.afterWrite b0 len).base = bs.base := by
  unfold BioState.afterWrite BioState.base
  cases bs.tag <;> rfl
def bioScopedSessionOkSpec : Spec [i64, i64, i32, i64, .bool] [i64] :=
  fun (bioPtr, msgPtr, len, biasPtr, failMidway, ()) m Q _ =>
    ∃ (bs : BioState) (msg : bssl__MsgBuf4) (biasSlot dlog : bssl__U32Slot)
      (R : Mem 64 → Prop),
      bioPtr ≠ 0#64 ∧ biasPtr ≠ 0#64 ∧ bs.base.dtor_log_ ≠ 0#64 ∧
      0#32 < len ∧ len.toNat ≤ 1048576 ∧ failMidway = false ∧
      (Bio_PolyAt bs bioPtr ⋆ Eq (msg.At msgPtr) ⋆ Eq (biasSlot.At biasPtr) ⋆
        Eq (dlog.At bs.base.dtor_log_) ⋆ R) m ∧
      let bs1 := bs.afterWrite msg.b0 len
      let biasSlot' : bssl__U32Slot := { val := bs.base.base_bias_ }
      let dlog' : bssl__U32Slot := { val := dlog.val + bioDtorDelta bs.tag }
      ∀ m', (Bio_PolyAt bs1 bioPtr ⋆ Eq (msg.At msgPtr) ⋆ Eq (biasSlot'.At biasPtr) ⋆
        Eq (dlog'.At bs.base.dtor_log_) ⋆ R) m' →
        Q (bs1.pending.setWidth 64, ()) m'
/-- 1-step `fcall_tbl` proof of `bssl::bio_scoped_session` (`fail_midway = false`): verifies
heterogeneous `Bio` `bwrite`, `ctrl(2)` via `void *parg`, `ctrl(1)`, AND `ScopedBio` RAII
`~ScopedBio() -> bio_->~Bio()` virtual destructor with ZERO `Bio` subclass case splits! -/
theorem bio_scoped_session_ok_spec (Γ : Env)
    (hWrite : Γ.HasTable bssl__Bio__vtbl__bwrite bioBwriteSpec)
    (hCtrl1 : Γ.HasTable bssl__Bio__vtbl__ctrl bioCtrl1Spec)
    (hCtrl2 : Γ.HasTable bssl__Bio__vtbl__ctrl bioCtrl2Spec)
    (hDtor : Γ.HasTable bssl__Bio__vtbl__dtor bioDtorLogSpec)
    (bioPtr msgPtr : BitVec 64) (len : BitVec 32) (biasPtr : BitVec 64)
    (failMidway : Bool) (m : Mem 64) (Q : Post [i64]) (X : XPost)
    (h : bioScopedSessionOkSpec (bioPtr, msgPtr, len, biasPtr, failMidway, ()) m Q X) :
    Func.wp Γ bssl__bio_scoped_session_body
      (bioPtr, msgPtr, len, biasPtr, failMidway, ()) m Q X := by
  rcases h with ⟨bs, msg, biasSlot, dlog, R, hbio, hbias, hdlog, hlen, hlenMax, hfail, hm, hpost⟩
  subst hfail; simp only [sep_pure_pred_eq] at hm hpost; rcases hm with ⟨⟨htag, hvtag, hfit⟩, hm⟩
  have hvtNat : bs.base.__vtag.toNat = bs.tag := by
    rw [hvtag, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hvtLt : bs.base.__vtag < 2#32 :=
    (BitVec.lt_def).mpr (by show bs.base.__vtag.toNat < 2; omega)
  have hlenPos : ¬ BitVec.sle len 0#32 = true := by
    have hgt0 : 0 < len.toNat := (BitVec.lt_def).mp hlen
    simp only [BitVec.sle, decide_eq_true_iff, BitVec.toInt_zero]
    rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
  let bs1 := bs.afterWrite msg.b0 len
  have hbs1Tag : bs1.tag = bs.tag := bioState_afterWrite_tag bs msg.b0 len
  have hbs1Base : bs1.base = bs.base := bioState_afterWrite_base bs msg.b0 len
  have hpost' : ∀ m', (Eq (bs1.base.At bioPtr) ⋆ bs1.TailAt bioPtr ⋆ Eq (msg.At msgPtr) ⋆
      Eq (({ val := bs1.base.base_bias_ } : bssl__U32Slot).At biasPtr) ⋆
      Eq (({ val := dlog.val + bioDtorDelta bs1.base.__vtag.toNat } : bssl__U32Slot).At
        bs1.base.dtor_log_) ⋆ R) m' →
      Q (bs1.pending.setWidth 64, ()) m' := by
    intro m' hm'
    rw [hbs1Base, hvtNat] at hm'
    exact hpost m' ⟨⟨hbs1Tag ▸ htag, by rw [hbs1Base, hbs1Tag]; exact hvtag, hfit⟩,
      by rw [hbs1Base]; exact hm'⟩
  clear hpost; dsimp only [Func.wp, bssl__bio_scoped_session_body]
  sym =>
    fsteps
    fcall_tbl hWrite
    · fsteps
      fcall_tbl hCtrl2
      · fsteps
        fcall_tbl hCtrl1
        · fsteps
          fcall_tbl hDtor
          · fsteps
            framecalc
          · tactic => change bs1.base.__vtag.toNat < 2; rw [hbs1Base]; omega
        · tactic => change bs1.base.__vtag.toNat < 2; rw [hbs1Base]; omega
      · tactic => change bs1.base.__vtag.toNat < 2; rw [hbs1Base]; omega
    · tactic => change bs.base.__vtag.toNat < 2; omega
def bioScopedSessionTryFailSpec : Spec [i64, i64, i32, i64, .bool] [i64] :=
  fun (bioPtr, msgPtr, len, _biasPtr, failMidway, ()) m Q _ =>
    ∃ (bs : BioState) (msg : bssl__MsgBuf4) (dlog : bssl__U32Slot) (R : Mem 64 → Prop),
      bioPtr ≠ 0#64 ∧ bs.base.dtor_log_ ≠ 0#64 ∧ 0#32 < len ∧ failMidway = true ∧
      (Bio_PolyAt bs bioPtr ⋆ Eq (msg.At msgPtr) ⋆ Eq (dlog.At bs.base.dtor_log_) ⋆ R) m ∧
      let bs1 := bs.afterWrite msg.b0 len
      let dlog' : bssl__U32Slot := { val := dlog.val + bioDtorDelta bs.tag }
      ∀ m', (Bio_PolyAt bs1 bioPtr ⋆ Eq (msg.At msgPtr) ⋆
        Eq (dlog'.At bs.base.dtor_log_) ⋆ R) m' →
        Q (-77#64, ()) m'
/-- 1-step `fcall_tbl` proof of `bssl::bio_scoped_session` (`fail_midway = true`): verifies that
`TRY(...)` early-error unwinding STILL runs `~ScopedBio() -> bio_->~Bio()` virtual destructor with
ZERO `Bio` subclass case splits! -/
theorem bio_scoped_session_try_fail_spec (Γ : Env)
    (hWrite : Γ.HasTable bssl__Bio__vtbl__bwrite bioBwriteSpec)
    (hDtor : Γ.HasTable bssl__Bio__vtbl__dtor bioDtorLogSpec)
    (bioPtr msgPtr : BitVec 64) (len : BitVec 32) (biasPtr : BitVec 64)
    (failMidway : Bool) (m : Mem 64) (Q : Post [i64]) (X : XPost)
    (h : bioScopedSessionTryFailSpec (bioPtr, msgPtr, len, biasPtr, failMidway, ()) m Q X) :
    Func.wp Γ bssl__bio_scoped_session_body
      (bioPtr, msgPtr, len, biasPtr, failMidway, ()) m Q X := by
  rcases h with ⟨bs, msg, dlog, R, hbio, hdlog, hlen, hfail, hm, hpost⟩; subst hfail
  simp only [sep_pure_pred_eq] at hm hpost; rcases hm with ⟨⟨htag, hvtag, hfit⟩, hm⟩
  have hvtNat : bs.base.__vtag.toNat = bs.tag := by
    rw [hvtag, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hvtLt : bs.base.__vtag < 2#32 :=
    (BitVec.lt_def).mpr (by show bs.base.__vtag.toNat < 2; omega)
  let bs1 := bs.afterWrite msg.b0 len
  have hbs1Tag : bs1.tag = bs.tag := bioState_afterWrite_tag bs msg.b0 len
  have hbs1Base : bs1.base = bs.base := bioState_afterWrite_base bs msg.b0 len
  have hpost' : ∀ m', (Eq (bs1.base.At bioPtr) ⋆ bs1.TailAt bioPtr ⋆ Eq (msg.At msgPtr) ⋆
      Eq (({ val := dlog.val + bioDtorDelta bs1.base.__vtag.toNat } : bssl__U32Slot).At
        bs1.base.dtor_log_) ⋆ R) m' →
      Q (-77#64, ()) m' := by
    intro m' hm'
    rw [hbs1Base, hvtNat] at hm'
    exact hpost m' ⟨⟨hbs1Tag ▸ htag, by rw [hbs1Base, hbs1Tag]; exact hvtag, hfit⟩,
      by rw [hbs1Base]; exact hm'⟩
  clear hpost; dsimp only [Func.wp, bssl__bio_scoped_session_body]
  sym =>
    fsteps
    fcall_tbl hWrite
    · fsteps
      fcall_tbl hDtor
      · fsteps
        framecalc
      · tactic => change bs1.base.__vtag.toNat < 2; rw [hbs1Base]; omega
    · tactic => change bs.base.__vtag.toNat < 2; omega

/-! ### 2.4 Subsystem 4: `bssl::SslProtocolMethod` (`Tls13Method` & `Dtls13Method`) -/

structure SslProtoState where
  tag : Nat
  tls13 : bssl__Tls13Method
  dtls13 : bssl__Dtls13Method
def SslProtoState.base (ps : SslProtoState) : bssl__SslProtocolMethod := match ps.tag with
  | 0 => ps.tls13.__base
  | _ => ps.dtls13.__base
def SslProtoState.hdrBuf (ps : SslProtoState) : bssl__MsgBuf4 := match ps.tag with
  | 0 => ps.tls13.hdr_buf_
  | _ => ps.dtls13.hdr_buf_
@[reducible] def SslProtocolMethod_PolyAt (ps : SslProtoState) (p : BitVec 64) : Mem 64 → Prop :=
  fun m => (ps.tag < 2 ∧ ps.base.__vtag = BitVec.ofNat 32 ps.tag ∧ p.toNat + 16 ≤ 2 ^ 64) ∧
      (Eq (ps.base.At p) ⋆ Eq (ps.hdrBuf.At (p + 8#64))) m
private theorem tls13_split_eq (p : BitVec 64) (_hfit : p.toNat + 16 ≤ 2 ^ 64)
    (s : bssl__Tls13Method) :
    Eq (s.At p) = (Eq (s.__base.At p) ⋆ Eq (s.hdr_buf_.At (p + 8#64))) := by
  have hbytes : s.toBytes = s.__base.toBytes ++ s.hdr_buf_.toBytes := rfl
  have hlen1 : s.__base.toBytes.length = 8 := bssl__SslProtocolMethod.toBytes_length s.__base
  have hlen2 : s.hdr_buf_.toBytes.length = 8 := bssl__MsgBuf4.toBytes_length s.hdr_buf_
  change Eq (s.toBytes.At p) = _; rw [hbytes, Mem.At_append_sep _ _ p (by omega), hlen1]
private theorem dtls13_split_eq (p : BitVec 64) (_hfit : p.toNat + 16 ≤ 2 ^ 64)
    (s : bssl__Dtls13Method) :
    Eq (s.At p) = (Eq (s.__base.At p) ⋆ Eq (s.hdr_buf_.At (p + 8#64))) := by
  have hbytes : s.toBytes = s.__base.toBytes ++ s.hdr_buf_.toBytes := rfl
  have hlen1 : s.__base.toBytes.length = 8 := bssl__SslProtocolMethod.toBytes_length s.__base
  have hlen2 : s.hdr_buf_.toBytes.length = 8 := bssl__MsgBuf4.toBytes_length s.hdr_buf_
  change Eq (s.toBytes.At p) = _; rw [hbytes, Mem.At_append_sep _ _ p (by omega), hlen1]
def sslNormVer : Nat → BitVec 16 → BitVec 16
  | 0, w => if w == 0x0304#16 then 0x0304#16 else 0#16
  | _, w => if w == 0xfefc#16 then 0x0304#16 else 0#16
def sslHdrLen : Nat → BitVec 32
  | 0 => 1#32
  | _ => 2#32
def sslCompleteFlag : Nat → BitVec 16
  | 0 => 1#16
  | _ => 2#16
def sslVerFromWireSpec (i : Nat) : Spec [i64, .bits 16] [.bits 16] :=
  fun (pmPtr, wireVer, ()) m Q _ => ∃ (ps : SslProtoState) (R : Mem 64 → Prop),
      ps.tag = i ∧ pmPtr.toNat + 16 ≤ 2 ^ 64 ∧
      (Eq (ps.base.At pmPtr) ⋆ Eq (ps.hdrBuf.At (pmPtr + 8#64)) ⋆ R) m ∧
      ∀ m', (Eq (ps.base.At pmPtr) ⋆ Eq (ps.hdrBuf.At (pmPtr + 8#64)) ⋆ R) m' →
        Q (sslNormVer i wireVer, ()) m'
def sslWriteMsgSpec (i : Nat) : Spec [i64, i64, i64, i32] [i32] :=
  fun (pmPtr, bioPtr, msgPtr, len, ()) m Q _ =>
    ∃ (ps : SslProtoState) (bs : BioState) (msg : bssl__MsgBuf4) (R : Mem 64 → Prop),
      ps.tag = i ∧ pmPtr.toNat + 16 ≤ 2 ^ 64 ∧
      bs.tag < 2 ∧ bs.base.__vtag = BitVec.ofNat 32 bs.tag ∧ bioPtr.toNat + 32 ≤ 2 ^ 64 ∧
      0#32 < len ∧ (Eq (ps.base.At pmPtr) ⋆ Eq (ps.hdrBuf.At (pmPtr + 8#64)) ⋆
        Eq (bs.base.At bioPtr) ⋆ bs.TailAt bioPtr ⋆ Eq (msg.At msgPtr) ⋆ R) m ∧
      let bs' := (bs.afterWrite ps.hdrBuf.b0 (sslHdrLen i)).afterWrite msg.b0 len
      ∀ m', (Eq (ps.base.At pmPtr) ⋆ Eq (ps.hdrBuf.At (pmPtr + 8#64)) ⋆
        Eq (bs'.base.At bioPtr) ⋆ bs'.TailAt bioPtr ⋆ Eq (msg.At msgPtr) ⋆ R) m' →
        Q (sslHdrLen i + len, ()) m'
def sslOnCompleteSpec (i : Nat) : Spec [i64, i64] [] := fun (pmPtr, stPtr, ()) m Q _ =>
    ∃ (ps : SslProtoState) (st : bssl__SslState) (R : Mem 64 → Prop),
      ps.tag = i ∧ pmPtr.toNat + 16 ≤ 2 ^ 64 ∧
      (Eq (ps.base.At pmPtr) ⋆ Eq (ps.hdrBuf.At (pmPtr + 8#64)) ⋆ Eq (st.At stPtr) ⋆ R) m ∧
      let st' : bssl__SslState := { st with complete_flag := sslCompleteFlag i }
      ∀ m', (Eq (ps.base.At pmPtr) ⋆ Eq (ps.hdrBuf.At (pmPtr + 8#64)) ⋆
        Eq (st'.At stPtr) ⋆ R) m' → Q () m'
theorem tls13_ver_vthunk_spec (Γ : Env) (pmPtr : BitVec 64) (wireVer : BitVec 16)
    (m : Mem 64) (Q : Post [.bits 16]) (X : XPost)
    (h : sslVerFromWireSpec 0 (pmPtr, wireVer, ()) m Q X) :
    Func.wp Γ bssl__Tls13Method__0__version_from_wire__vthunk_body (pmPtr, wireVer, ()) m Q X := by
  rcases h with ⟨ps, R, htag, hfit, hm, hpost⟩
  simp only [SslProtoState.base, SslProtoState.hdrBuf, sslNormVer, htag,
    ← tls13_split_eq pmPtr hfit] at hm hpost
  dsimp only [Func.wp, bssl__Tls13Method__0__version_from_wire__vthunk_body]
  by_cases hw : wireVer = 0x0304#16
  · subst hw
    simp only [beq_self_eq_true, ↓reduceIte] at hpost
    sym =>
      fsteps
      framecalc
  · have hbeq : (wireVer == 0x0304#16) = false := beq_false_of_ne hw
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hpost
    sym =>
      fsteps
      framecalc
theorem dtls13_ver_vthunk_spec (Γ : Env) (pmPtr : BitVec 64) (wireVer : BitVec 16)
    (m : Mem 64) (Q : Post [.bits 16]) (X : XPost)
    (h : sslVerFromWireSpec 1 (pmPtr, wireVer, ()) m Q X) :
    Func.wp Γ bssl__Dtls13Method__0__version_from_wire__vthunk_body (pmPtr, wireVer, ()) m Q X := by
  rcases h with ⟨ps, R, htag, hfit, hm, hpost⟩
  simp only [SslProtoState.base, SslProtoState.hdrBuf, sslNormVer, htag,
    ← dtls13_split_eq pmPtr hfit] at hm hpost
  dsimp only [Func.wp, bssl__Dtls13Method__0__version_from_wire__vthunk_body]
  by_cases hw : wireVer = 0xfefc#16
  · subst hw
    simp only [beq_self_eq_true, ↓reduceIte] at hpost
    sym =>
      fsteps
      framecalc
  · have hbeq : (wireVer == 0xfefc#16) = false := beq_false_of_ne hw
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hpost
    sym =>
      fsteps
      framecalc
theorem tls13_write_msg_vthunk_spec (Γ : Env)
    (hWrite : Γ.HasTable bssl__Bio__vtbl__bwrite bioBwriteSpec)
    (pmPtr bioPtr msgPtr : BitVec 64) (len : BitVec 32) (m : Mem 64) (Q : Post [i32]) (X : XPost)
    (h : sslWriteMsgSpec 0 (pmPtr, bioPtr, msgPtr, len, ()) m Q X) :
    Func.wp Γ bssl__Tls13Method__1__write_message__vthunk_body
      (pmPtr, bioPtr, msgPtr, len, ()) m Q X := by
  rcases h with ⟨ps, bs, msg, R, hptag, _hpfit, hbtag, hbvtag, hbfit, hlen, hm, hpost⟩
  have hbvtNat : bs.base.__vtag.toNat = bs.tag := by
    rw [hbvtag, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  let bs1 := bs.afterWrite ps.tls13.hdr_buf_.b0 1#32
  have hbs1Tag : bs1.tag = bs.tag := bioState_afterWrite_tag _ _ _
  have hbs1Base : bs1.base = bs.base := bioState_afterWrite_base _ _ _
  simp only [SslProtoState.base, SslProtoState.hdrBuf, sslHdrLen, hptag] at hm hpost
  have h1 : 0#32 < 1#32 := by decide
  dsimp only [Func.wp, bssl__Tls13Method__1__write_message__vthunk_body]
  sym =>
    fsteps
    fcall_tbl hWrite
    · fsteps
      fcall_tbl hWrite
      · fsteps
        framecalc
      · tactic => change bs1.base.__vtag.toNat < 2; rw [hbs1Base]; omega
    · tactic => change bs.base.__vtag.toNat < 2; omega
theorem dtls13_write_msg_vthunk_spec (Γ : Env)
    (hWrite : Γ.HasTable bssl__Bio__vtbl__bwrite bioBwriteSpec)
    (pmPtr bioPtr msgPtr : BitVec 64) (len : BitVec 32) (m : Mem 64) (Q : Post [i32]) (X : XPost)
    (h : sslWriteMsgSpec 1 (pmPtr, bioPtr, msgPtr, len, ()) m Q X) :
    Func.wp Γ bssl__Dtls13Method__1__write_message__vthunk_body
      (pmPtr, bioPtr, msgPtr, len, ()) m Q X := by
  rcases h with ⟨ps, bs, msg, R, hptag, _hpfit, hbtag, hbvtag, hbfit, hlen, hm, hpost⟩
  have hbvtNat : bs.base.__vtag.toNat = bs.tag := by
    rw [hbvtag, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  let bs1 := bs.afterWrite ps.dtls13.hdr_buf_.b0 2#32
  have hbs1Tag : bs1.tag = bs.tag := bioState_afterWrite_tag _ _ _
  have hbs1Base : bs1.base = bs.base := bioState_afterWrite_base _ _ _
  simp only [SslProtoState.base, SslProtoState.hdrBuf, sslHdrLen, hptag] at hm hpost
  have h2 : 0#32 < 2#32 := by decide
  dsimp only [Func.wp, bssl__Dtls13Method__1__write_message__vthunk_body]
  sym =>
    fsteps
    fcall_tbl hWrite
    · fsteps
      fcall_tbl hWrite
      · fsteps
        framecalc
      · tactic => change bs1.base.__vtag.toNat < 2; rw [hbs1Base]; omega
    · tactic => change bs.base.__vtag.toNat < 2; omega
theorem tls13_on_complete_vthunk_spec (Γ : Env) (pmPtr stPtr : BitVec 64)
    (m : Mem 64) (Q : Post []) (X : XPost) (h : sslOnCompleteSpec 0 (pmPtr, stPtr, ()) m Q X) :
    Func.wp Γ bssl__Tls13Method__2__on_handshake_complete__vthunk_body
      (pmPtr, stPtr, ()) m Q X := by
  rcases h with ⟨ps, st, R, htag, hfit, hm, hpost⟩
  simp only [SslProtoState.base, SslProtoState.hdrBuf, sslCompleteFlag, htag,
    ← tls13_split_eq pmPtr hfit] at hm hpost
  dsimp only [Func.wp, bssl__Tls13Method__2__on_handshake_complete__vthunk_body]
  sym =>
    fsteps
    framecalc
theorem dtls13_on_complete_vthunk_spec (Γ : Env) (pmPtr stPtr : BitVec 64)
    (m : Mem 64) (Q : Post []) (X : XPost) (h : sslOnCompleteSpec 1 (pmPtr, stPtr, ()) m Q X) :
    Func.wp Γ bssl__Dtls13Method__2__on_handshake_complete__vthunk_body
      (pmPtr, stPtr, ()) m Q X := by
  rcases h with ⟨ps, st, R, htag, hfit, hm, hpost⟩
  simp only [SslProtoState.base, SslProtoState.hdrBuf, sslCompleteFlag, htag,
    ← dtls13_split_eq pmPtr hfit] at hm hpost
  dsimp only [Func.wp, bssl__Dtls13Method__2__on_handshake_complete__vthunk_body]
  sym =>
    fsteps
    framecalc
def sendHandshakeFlightSpec : Spec [i64, i64, i64, .bits 16, i64, i32] [i32] :=
  fun (pmPtr, stPtr, bioPtr, wireVer, msgPtr, len, ()) m Q _ =>
    ∃ (ps : SslProtoState) (st : bssl__SslState) (bs : BioState) (msg : bssl__MsgBuf4)
      (R : Mem 64 → Prop),
      0#32 < len ∧ len.toNat ≤ 1048576 ∧ (SslProtocolMethod_PolyAt ps pmPtr ⋆ Eq (st.At stPtr) ⋆
        Bio_PolyAt bs bioPtr ⋆ Eq (msg.At msgPtr) ⋆ R) m ∧
      let bs' := (bs.afterWrite ps.hdrBuf.b0 (sslHdrLen ps.tag)).afterWrite msg.b0 len
      let st' : bssl__SslState :=
        { negotiated_ver := sslNormVer ps.tag wireVer,
          complete_flag := sslCompleteFlag ps.tag,
          flights := st.flights + 1#32 }
      ∀ m', (SslProtocolMethod_PolyAt ps pmPtr ⋆ Eq (st'.At stPtr) ⋆
        Bio_PolyAt bs' bioPtr ⋆ Eq (msg.At msgPtr) ⋆ R) m' →
        Q (sslHdrLen ps.tag + len, ()) m'
/-- 1-step `fcall_tbl` proof of `bssl::SslProtocolMethod::send_handshake_flight` (non-virtual base
method calling `this->version_from_wire`, unqualified `write_message`, and unqualified
`on_handshake_complete` on `this`, with ZERO subclass case splits across BOTH `SslProtocolMethod`
AND `Bio`!). -/
theorem send_handshake_flight_spec (Γ : Env)
    (hVer : Γ.HasTable bssl__SslProtocolMethod__vtbl__version_from_wire sslVerFromWireSpec)
    (hWriteMsg : Γ.HasTable bssl__SslProtocolMethod__vtbl__write_message sslWriteMsgSpec)
    (hComp : Γ.HasTable bssl__SslProtocolMethod__vtbl__on_handshake_complete sslOnCompleteSpec)
    (pmPtr stPtr bioPtr : BitVec 64) (wireVer : BitVec 16) (msgPtr : BitVec 64)
    (len : BitVec 32) (m : Mem 64) (Q : Post [i32]) (X : XPost)
    (h : sendHandshakeFlightSpec (pmPtr, stPtr, bioPtr, wireVer, msgPtr, len, ()) m Q X) :
    Func.wp Γ bssl__SslProtocolMethod__send_handshake_flight_body
      (pmPtr, stPtr, bioPtr, wireVer, msgPtr, len, ()) m Q X := by
  rcases h with ⟨ps, st, bs, msg, R, hlen, hlenMax, hm, hpost⟩
  simp only [sep_pure_pred_eq, sep_pure_pred_r] at hm hpost
  rcases hm with ⟨⟨hbtag, hbvtag, hbfit⟩, ⟨hptag, hpvtag, hpfit⟩, hm⟩
  have hpvtNat : ps.base.__vtag.toNat = ps.tag := by
    rw [hpvtag, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hpvtLt : ps.base.__vtag < 2#32 :=
    (BitVec.lt_def).mpr (by show ps.base.__vtag.toNat < 2; omega)
  have hpos : BitVec.slt 0#32 (sslHdrLen ps.base.__vtag.toNat + len) = true := by
    have hhl : (sslHdrLen ps.base.__vtag.toNat).toNat = 1 ∨
        (sslHdrLen ps.base.__vtag.toNat).toNat = 2 := by
      unfold sslHdrLen; cases ps.base.__vtag.toNat <;> simp
    have hgt0 : 0 < len.toNat := (BitVec.lt_def).mp hlen
    simp only [BitVec.slt, decide_eq_true_iff, BitVec.toInt_zero]
    rw [BitVec.toInt_eq_toNat_cond]
    have hadd : (sslHdrLen ps.base.__vtag.toNat + len).toNat =
        (sslHdrLen ps.base.__vtag.toNat).toNat + len.toNat := by
      rw [BitVec.toNat_add, Nat.mod_eq_of_lt]; rcases hhl with h1 | h2 <;> omega
    rw [hadd]
    split <;> rcases hhl with h1 | h2 <;> omega
  let bs' := (bs.afterWrite ps.hdrBuf.b0 (sslHdrLen ps.base.__vtag.toNat)).afterWrite msg.b0 len
  have hbs'Tag : bs'.tag = bs.tag :=
    (bioState_afterWrite_tag _ _ _).trans (bioState_afterWrite_tag _ _ _)
  have hbs'Base : bs'.base = bs.base :=
    (bioState_afterWrite_base _ _ _).trans (bioState_afterWrite_base _ _ _)
  let st' : bssl__SslState :=
    { negotiated_ver := sslNormVer ps.base.__vtag.toNat wireVer,
      complete_flag := sslCompleteFlag ps.base.__vtag.toNat,
      flights := st.flights + 1#32 }
  have hpost' : ∀ m', ((Eq (ps.base.At pmPtr) ⋆ Eq (ps.hdrBuf.At (pmPtr + 8#64))) ⋆
      Eq (st'.At stPtr) ⋆ (Eq (bs'.base.At bioPtr) ⋆ bs'.TailAt bioPtr) ⋆
      Eq (msg.At msgPtr) ⋆ R) m' →
      Q (sslHdrLen ps.base.__vtag.toNat + len, ()) m' := by
    intro m' hm'
    have hbioOk : bs'.tag < 2 ∧ bs'.base.__vtag = BitVec.ofNat 32 bs'.tag ∧
        bioPtr.toNat + 32 ≤ 2 ^ 64 :=
      ⟨hbs'Tag ▸ hbtag, by rw [hbs'Base, hbs'Tag]; exact hbvtag, hbfit⟩
    dsimp only [bs', st'] at hm' hbioOk
    rw [hpvtNat] at hm' hbioOk ⊢
    exact hpost m' ⟨hbioOk, ⟨hptag, hpvtag, hpfit⟩, hm'⟩
  clear hpost; dsimp only [Func.wp, bssl__SslProtocolMethod__send_handshake_flight_body]
  sym =>
    fsteps
    fcall_tbl hVer
    · fsteps
      fcall_tbl hWriteMsg
      · fsteps
        fcall_tbl hComp
        · fsteps
          framecalc
        · tactic => change ps.base.__vtag.toNat < 2; omega
      · tactic => change ps.base.__vtag.toNat < 2; omega
    · tactic => change ps.base.__vtag.toNat < 2; omega

/-! ### 2.5 Clean Spatial Specs, Top-Level `bssl_tls_checked_dispatch`, `ModuleOk`, & `QbeUnit` -/

def evpDigestCleanSpec : Spec [i64, i64, i64, i64, i64] [.bool] :=
  fun (mdPtr, ctxPtr, inPtr, len, outPtr, ()) m Q _ =>
    ∃ (hdr : bssl__EvpMd) (ctx : bssl__EvpMdCtx)
      (msg out : bssl__MsgBuf4) (R : Mem 64 → Prop),
      hdr.__vtag < 2#32 ∧ mdPtr ≠ 0#64 ∧ (Eq (hdr.At mdPtr) ⋆ Eq (ctx.At ctxPtr) ⋆
        Eq (msg.At inPtr) ⋆ Eq (out.At outPtr) ⋆ R) m ∧
      let tag := hdr.__vtag.toNat
      let st1 := evpMdUpdState tag (evpMdInitState tag) msg
      let out' := evpMdFinalOut tag st1 len out
      ∀ m', (Eq (hdr.At mdPtr) ⋆
        Eq (({ state := st1, total_len := len } : bssl__EvpMdCtx).At ctxPtr) ⋆
        Eq (msg.At inPtr) ⋆ Eq (out'.At outPtr) ⋆ R) m' →
        Q (true, ()) m'
theorem evpDigest_of_clean {xs : Tup Val [i64, i64, i64, i64, i64]} {m : Mem 64}
    {Q : Post [.bool]} {X : XPost} (h : evpDigestCleanSpec xs m Q X) :
    evpDigestSpec xs m Q X := by
  rcases xs with ⟨mdPtr, ctxPtr, inPtr, len, outPtr, ⟨⟩⟩
  rcases h with ⟨hdr, ctx, msg, out, R, hvlt, hnn, hm, hpost⟩
  have htag : hdr.__vtag.toNat < 2 := (BitVec.lt_def).mp hvlt
  have hvtag : hdr.__vtag = BitVec.ofNat 32 hdr.__vtag.toNat :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
  refine ⟨hdr.__vtag.toNat, hdr, ctx, msg, out, R, hnn, ?_, ?_⟩
  · simp only [sep_pure_pred_eq]; exact ⟨⟨htag, hvtag⟩, hm⟩
  · dsimp only
    intro m' hm'
    simp only [sep_pure_pred_eq] at hm'
    exact hpost m' hm'.2
def aeadSealStageSpec (i : Nat) (sub : BitVec 64) : Spec [i64, i64, i64] [i32] :=
  fun (aeadPtr, ctxPtr, spPtr, ()) m Q _ =>
    ∃ (hdr : bssl__EvpAead) (ctx : bssl__EvpAeadCtx) (sp : bssl__AeadSealParams)
      (ctOut tagOut nonceB inB adB : bssl__MsgBuf4) (tagLen : bssl__Word64Slot)
      (R : Mem 64 → Prop),
      i < 2 ∧ hdr.__vtag = BitVec.ofNat 32 i ∧ aeadPtr ≠ 0#64 ∧
      hdr.overhead.setWidth 64 ≤ sp.max_out_tag_len ∧ ctxPtr = sub + 8#64 ∧ spPtr = sub + 24#64 ∧
      sp.out = sub + 120#64 ∧ sp.out_tag = sub + 128#64 ∧ sp.out_tag_len = sub + 160#64 ∧
      sp.nonce = sub + 136#64 ∧ sp.in = sub + 144#64 ∧ sp.ad = sub + 152#64 ∧
      (Eq (hdr.At aeadPtr) ⋆ Eq (ctx.At (sub + 8#64)) ⋆ Eq (sp.At (sub + 24#64)) ⋆
        Eq (ctOut.At (sub + 120#64)) ⋆ Eq (tagOut.At (sub + 128#64)) ⋆
        Eq (tagLen.At (sub + 160#64)) ⋆ Eq (nonceB.At (sub + 136#64)) ⋆
        Eq (inB.At (sub + 144#64)) ⋆ Eq (adB.At (sub + 152#64)) ⋆ R) m ∧
      let ctOut' : bssl__MsgBuf4 := { ctOut with b0 := aeadCtByte i ctx sp inB nonceB }
      let tagOut' : bssl__MsgBuf4 := { tagOut with b0 := aeadTagByte i ctx sp adB }
      let tagLen' : bssl__Word64Slot := { val := hdr.overhead.setWidth 64 }
      let ctx' : bssl__EvpAeadCtx :=
        { key_mask := match i with | 0 => ctx.key_mask | _ => 0#64,
          seal_calls := ctx.seal_calls + 1#32,
          clean_calls := ctx.clean_calls + 1#32 }
      ∀ m', (Eq (hdr.At aeadPtr) ⋆ Eq (ctx'.At (sub + 8#64)) ⋆ Eq (sp.At (sub + 24#64)) ⋆
        Eq (ctOut'.At (sub + 120#64)) ⋆ Eq (tagOut'.At (sub + 128#64)) ⋆
        Eq (tagLen'.At (sub + 160#64)) ⋆ Eq (nonceB.At (sub + 136#64)) ⋆
        Eq (inB.At (sub + 144#64)) ⋆ Eq (adB.At (sub + 152#64)) ⋆ R) m' →
        Q (1#32, ()) m'
theorem aeadSeal_of_stage {i : Nat} {sub : BitVec 64} {xs : Tup Val [i64, i64, i64]} {m : Mem 64}
    {Q : Post [i32]} {X : XPost} (h : aeadSealStageSpec i sub xs m Q X) :
    aeadSealAndCleanSpec xs m Q X := by
  rcases xs with ⟨aeadPtr, ctxPtr, spPtr, ⟨⟩⟩
  rcases h with ⟨hdr, ctx, sp, ctOut, tagOut, nonceB, inB, adB, tagLen, R,
      htag, hvtag, hnn, hcap, rfl, rfl, hout, htagp, htlp, hnp, hinp, hadp, hm, hpost⟩
  refine ⟨i, hdr, ctx, sp, ctOut, tagOut, nonceB, inB, adB, tagLen, R, hnn, hcap, ?_, ?_⟩
  · simp only [sep_pure_pred_eq, hout, htagp, htlp, hnp, hinp, hadp]
    exact ⟨⟨htag, hvtag⟩, hm⟩
  · dsimp only
    intro m' hm'
    have hkm : ∀ j, aeadCleanKeyMask j ctx.key_mask =
        (match j with | 0 => ctx.key_mask | _ => 0#64) := fun j => by cases j <;> rfl
    simp only [sep_pure_pred_eq, hout, htagp, htlp, hnp, hinp, hadp, hkm i] at hm'
    exact hpost m' hm'.2
def sendFlightCleanSpec : Spec [i64, i64, i64, .bits 16, i64, i32] [i32] :=
  fun (pmPtr, stPtr, bioPtr, wireVer, msgPtr, len, ()) m Q _ =>
    ∃ (ps : SslProtoState) (st : bssl__SslState) (bs : BioState) (msg : bssl__MsgBuf4)
      (R : Mem 64 → Prop),
      ps.tag < 2 ∧ ps.base.__vtag = BitVec.ofNat 32 ps.tag ∧ pmPtr.toNat + 16 ≤ 2 ^ 64 ∧
      bs.tag < 2 ∧ bs.base.__vtag = BitVec.ofNat 32 bs.tag ∧ bioPtr.toNat + 32 ≤ 2 ^ 64 ∧
      0#32 < len ∧ len.toNat ≤ 1048576 ∧
      (Eq (ps.base.At pmPtr) ⋆ Eq (ps.hdrBuf.At (pmPtr + 8#64)) ⋆ Eq (st.At stPtr) ⋆
        Eq (bs.base.At bioPtr) ⋆ bs.TailAt bioPtr ⋆ Eq (msg.At msgPtr) ⋆ R) m ∧
      let bs' := (bs.afterWrite ps.hdrBuf.b0 (sslHdrLen ps.tag)).afterWrite msg.b0 len
      let st' : bssl__SslState :=
        { negotiated_ver := sslNormVer ps.tag wireVer,
          complete_flag := sslCompleteFlag ps.tag,
          flights := st.flights + 1#32 }
      ∀ m', (Eq (ps.base.At pmPtr) ⋆ Eq (ps.hdrBuf.At (pmPtr + 8#64)) ⋆ Eq (st'.At stPtr) ⋆
        Eq (bs'.base.At bioPtr) ⋆ bs'.TailAt bioPtr ⋆ Eq (msg.At msgPtr) ⋆ R) m' →
        Q (sslHdrLen ps.tag + len, ()) m'
theorem sendFlight_of_clean {xs : Tup Val [i64, i64, i64, .bits 16, i64, i32]} {m : Mem 64}
    {Q : Post [i32]} {X : XPost} (h : sendFlightCleanSpec xs m Q X) :
    sendHandshakeFlightSpec xs m Q X := by
  rcases xs with ⟨pmPtr, stPtr, bioPtr, wireVer, msgPtr, len, ⟨⟩⟩
  rcases h with
    ⟨ps, st, bs, msg, R, hptag, hpvtag, hpfit, hbtag, hbvtag, hbfit, hlen, hlenMax, hm, hpost⟩
  refine ⟨ps, st, bs, msg, R, hlen, hlenMax, ?_, ?_⟩
  · simp only [sep_pure_pred_eq, sep_pure_pred_r]
    exact ⟨⟨hbtag, hbvtag, hbfit⟩, ⟨hptag, hpvtag, hpfit⟩, by simpa only [sep_assoc] using hm⟩
  · dsimp only
    intro m' hm'
    simp only [sep_pure_pred_eq, sep_pure_pred_r] at hm'
    exact hpost m' (by simpa only [sep_assoc] using hm'.2.2)
private theorem replicate_add_u8 (m n : Nat) (x : UInt8) :
    List.replicate (m + n) x = List.replicate m x ++ List.replicate n x := by
  induction m with
  | zero => simp
  | succ k ih => rw [Nat.succ_add, List.replicate_succ, List.replicate_succ, List.cons_append, ih]
private theorem carve_zero_default {bs : List UInt8} (sz rest : Nat)
    (heq : bs = List.replicate sz 0) (base : BitVec 64) (off : Nat)
    (hpos : 0 < rest) (hfit : base.toNat + (off + sz + rest) ≤ 2 ^ 64) :
    Eq ((List.replicate (sz + rest) (0 : UInt8)).At (base + BitVec.ofNat 64 off)) =
      (Eq (bs.At (base + BitVec.ofNat 64 off)) ⋆
       Eq ((List.replicate rest (0 : UInt8)).At (base + BitVec.ofNat 64 (off + sz)))) := by
  have hrep : List.replicate (sz + rest) (0 : UInt8) =
      List.replicate sz 0 ++ List.replicate rest 0 := replicate_add_u8 sz rest 0
  have hbaseOff : (base + BitVec.ofNat 64 off).toNat = base.toNat + off := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  have haddOff : (base + BitVec.ofNat 64 off) + BitVec.ofNat 64 sz =
      base + BitVec.ofNat 64 (off + sz) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [hrep, Mem.At_append_sep _ _ _ (by rw [List.length_replicate, List.length_replicate]; omega),
    List.length_replicate, haddOff, heq]
def zeroSealParams : bssl__AeadSealParams := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
def bsslArenaBytes : Nat := 336
def evpStageByte (mdTag : BitVec 64) : BitVec 8 := if mdTag == 0#64 then 0x7a#8 else 0x54#8
def aeadStageWord (aeadTag : BitVec 64) : BitVec 16 :=
  if aeadTag == 0#64 then 0x0020#16 else 0x0169#16
def sslStageWord (methodTag : BitVec 64) : BitVec 64 :=
  if methodTag == 0#64 then 0x000a01050070#64 else 0x00140206007a#64
def bsslExpectedWord (methodTag aeadTag mdTag : BitVec 64) : BitVec 64 :=
  let dig0 := (evpStageByte mdTag).setWidth 64
  let aw := aeadStageWord aeadTag
  let ct0 := (aw &&& 0xff#16).setWidth 64
  let scrubbed := ((aw >>> 8#16) &&& 0xff#16).setWidth 64
  let sslRes := sslStageWord methodTag
  dig0 ||| (ct0 <<< 8#64) ||| (sslRes <<< 16#64) ||| (scrubbed <<< 56#64)
def bsslExpectedTls13 : BitVec 64 := 0x000a01050070207a#64
def bsslExpectedDtls13 : BitVec 64 := 0x01140206007a6954#64
theorem bsslExpectedWord_tls13 : bsslExpectedWord 0#64 0#64 0#64 = bsslExpectedTls13 := rfl
theorem bsslExpectedWord_dtls13 : bsslExpectedWord 1#64 1#64 1#64 = bsslExpectedDtls13 := rfl
private theorem carve_zero_exact {bs : List UInt8} (sz : Nat)
    (heq : bs = List.replicate sz 0) (base : BitVec 64) (off : Nat) :
    Eq ((List.replicate sz (0 : UInt8)).At (base + BitVec.ofNat 64 off)) =
      Eq (bs.At (base + BitVec.ofNat 64 off)) := by
  rw [heq]
private theorem split_evp_48 (sub : BitVec 64) (hfit : sub.toNat + 48 ≤ 2 ^ 64) :
    Eq ((List.replicate 48 (0 : UInt8)).At sub) = (Eq ((default : bssl__EvpMd).At sub) ⋆
       Eq ((default : bssl__EvpMdCtx).At (sub + 16#64)) ⋆
       Eq ((default : bssl__MsgBuf4).At (sub + 32#64)) ⋆
       Eq ((default : bssl__MsgBuf4).At (sub + 40#64))) := by
  rw [show Eq ((List.replicate 48 (0 : UInt8)).At sub) =
      Eq ((List.replicate (16 + 32) (0 : UInt8)).At (sub + BitVec.ofNat 64 0)) by
    rw [BitVec.add_zero]]
  rw [carve_zero_default (bs := (default : bssl__EvpMd).toBytes) 16 32 rfl sub 0
    (by decide) (by omega)]
  rw [carve_zero_default (bs := (default : bssl__EvpMdCtx).toBytes) 16 16 rfl sub 16
    (by decide) (by omega)]
  rw [carve_zero_default (bs := (default : bssl__MsgBuf4).toBytes) 8 8 rfl sub 32
    (by decide) (by omega)]
  rw [carve_zero_exact (bs := (default : bssl__MsgBuf4).toBytes) 8 rfl sub 40]
  rw [BitVec.add_zero]; simp only [sep_assoc]
private theorem split_aead_176 (sub : BitVec 64) (hfit : sub.toNat + 176 ≤ 2 ^ 64) :
    Eq ((List.replicate 176 (0 : UInt8)).At sub) = (Eq ((default : bssl__EvpAead).At sub) ⋆
       Eq ((default : bssl__EvpAeadCtx).At (sub + 8#64)) ⋆ Eq (zeroSealParams.At (sub + 24#64)) ⋆
       Eq ((default : bssl__MsgBuf4).At (sub + 120#64)) ⋆
       Eq ((default : bssl__MsgBuf4).At (sub + 128#64)) ⋆
       Eq ((default : bssl__MsgBuf4).At (sub + 136#64)) ⋆
       Eq ((default : bssl__MsgBuf4).At (sub + 144#64)) ⋆
       Eq ((default : bssl__MsgBuf4).At (sub + 152#64)) ⋆
       Eq ((default : bssl__Word64Slot).At (sub + 160#64)) ⋆
       Eq ((List.replicate 8 (0 : UInt8)).At (sub + 168#64))) := by
  rw [show Eq ((List.replicate 176 (0 : UInt8)).At sub) =
      Eq ((List.replicate (8 + 168) (0 : UInt8)).At (sub + BitVec.ofNat 64 0)) by
    rw [BitVec.add_zero]]
  rw [carve_zero_default (bs := (default : bssl__EvpAead).toBytes) 8 168 rfl sub 0
    (by decide) (by omega)]
  rw [carve_zero_default (bs := (default : bssl__EvpAeadCtx).toBytes) 16 152 rfl sub 8
    (by decide) (by omega)]
  rw [carve_zero_default (bs := zeroSealParams.toBytes) 96 56 rfl sub 24
    (by decide) (by omega)]
  rw [carve_zero_default (bs := (default : bssl__MsgBuf4).toBytes) 8 48 rfl sub 120
    (by decide) (by omega)]
  rw [carve_zero_default (bs := (default : bssl__MsgBuf4).toBytes) 8 40 rfl sub 128
    (by decide) (by omega)]
  rw [carve_zero_default (bs := (default : bssl__MsgBuf4).toBytes) 8 32 rfl sub 136
    (by decide) (by omega)]
  rw [carve_zero_default (bs := (default : bssl__MsgBuf4).toBytes) 8 24 rfl sub 144
    (by decide) (by omega)]
  rw [carve_zero_default (bs := (default : bssl__MsgBuf4).toBytes) 8 16 rfl sub 152
    (by decide) (by omega)]
  rw [carve_zero_default (bs := (default : bssl__Word64Slot).toBytes) 8 8 rfl sub 160
    (by decide) (by omega)]
  rw [BitVec.add_zero]; simp only [sep_assoc]
private theorem split_ssl_tls13_96 (sub : BitVec 64) (hfit : sub.toNat + 96 ≤ 2 ^ 64) :
    Eq ((List.replicate 96 (0 : UInt8)).At sub) = (Eq ((default : bssl__MemBio).At sub) ⋆
       Eq ((default : bssl__Tls13Method).At (sub + 32#64)) ⋆
       Eq ((default : bssl__SslState).At (sub + 48#64)) ⋆
       Eq ((default : bssl__MsgBuf4).At (sub + 56#64)) ⋆
       Eq ((default : bssl__MsgBuf4).At (sub + 64#64)) ⋆
       Eq ((default : bssl__U32Slot).At (sub + 72#64)) ⋆
       Eq ((default : bssl__U32Slot).At (sub + 76#64)) ⋆
       Eq ((List.replicate 16 (0 : UInt8)).At (sub + 80#64))) := by
  rw [show Eq ((List.replicate 96 (0 : UInt8)).At sub) =
      Eq ((List.replicate (32 + 64) (0 : UInt8)).At (sub + BitVec.ofNat 64 0)) by
    rw [BitVec.add_zero]]
  rw [carve_zero_default (bs := (default : bssl__MemBio).toBytes) 32 64 rfl sub 0
    (by decide) (by omega)]
  rw [carve_zero_default (bs := (default : bssl__Tls13Method).toBytes) 16 48 rfl sub 32
    (by decide) (by omega)]
  rw [carve_zero_default (bs := (default : bssl__SslState).toBytes) 8 40 rfl sub 48
    (by decide) (by omega)]
  rw [carve_zero_default (bs := (default : bssl__MsgBuf4).toBytes) 8 32 rfl sub 56
    (by decide) (by omega)]
  rw [carve_zero_default (bs := (default : bssl__MsgBuf4).toBytes) 8 24 rfl sub 64
    (by decide) (by omega)]
  rw [carve_zero_default (bs := (default : bssl__U32Slot).toBytes) 4 20 rfl sub 72
    (by decide) (by omega)]
  rw [carve_zero_default (bs := (default : bssl__U32Slot).toBytes) 4 16 rfl sub 76
    (by decide) (by omega)]
  rw [BitVec.add_zero]; simp only [sep_assoc]
private theorem split_ssl_dtls13_96 (sub : BitVec 64) (hfit : sub.toNat + 96 ≤ 2 ^ 64) :
    Eq ((List.replicate 96 (0 : UInt8)).At sub) = (Eq ((default : bssl__CountingSinkBio).At sub) ⋆
       Eq ((List.replicate 8 (0 : UInt8)).At (sub + 24#64)) ⋆
       Eq ((default : bssl__Dtls13Method).At (sub + 32#64)) ⋆
       Eq ((default : bssl__SslState).At (sub + 48#64)) ⋆
       Eq ((default : bssl__MsgBuf4).At (sub + 56#64)) ⋆
       Eq ((default : bssl__MsgBuf4).At (sub + 64#64)) ⋆
       Eq ((default : bssl__U32Slot).At (sub + 72#64)) ⋆
       Eq ((default : bssl__U32Slot).At (sub + 76#64)) ⋆
       Eq ((List.replicate 16 (0 : UInt8)).At (sub + 80#64))) := by
  rw [show Eq ((List.replicate 96 (0 : UInt8)).At sub) =
      Eq ((List.replicate (24 + 72) (0 : UInt8)).At (sub + BitVec.ofNat 64 0)) by
    rw [BitVec.add_zero]]
  rw [carve_zero_default (bs := (default : bssl__CountingSinkBio).toBytes) 24 72 rfl sub 0
    (by decide) (by omega)]
  rw [carve_zero_default (bs := List.replicate 8 (0 : UInt8)) 8 64 rfl sub 24
    (by decide) (by omega)]
  rw [carve_zero_default (bs := (default : bssl__Dtls13Method).toBytes) 16 48 rfl sub 32
    (by decide) (by omega)]
  rw [carve_zero_default (bs := (default : bssl__SslState).toBytes) 8 40 rfl sub 48
    (by decide) (by omega)]
  rw [carve_zero_default (bs := (default : bssl__MsgBuf4).toBytes) 8 32 rfl sub 56
    (by decide) (by omega)]
  rw [carve_zero_default (bs := (default : bssl__MsgBuf4).toBytes) 8 24 rfl sub 64
    (by decide) (by omega)]
  rw [carve_zero_default (bs := (default : bssl__U32Slot).toBytes) 4 20 rfl sub 72
    (by decide) (by omega)]
  rw [carve_zero_default (bs := (default : bssl__U32Slot).toBytes) 4 16 rfl sub 76
    (by decide) (by omega)]
  rw [BitVec.add_zero]; simp only [sep_assoc]
private theorem split_arena_336 (arena : BitVec 64)
    (hfit : arena.toNat + bsslArenaBytes ≤ 2 ^ 64) :
    Eq ((List.replicate bsslArenaBytes (0 : UInt8)).At arena) =
      (Eq ((List.replicate 16 (0 : UInt8)).At arena) ⋆
       Eq ((List.replicate 48 (0 : UInt8)).At (arena + 16#64)) ⋆
       Eq ((List.replicate 176 (0 : UInt8)).At (arena + 64#64)) ⋆
       Eq ((List.replicate 96 (0 : UInt8)).At (arena + 240#64))) := by
  dsimp only [bsslArenaBytes] at hfit ⊢; rw [show Eq ((List.replicate 336 (0 : UInt8)).At arena) =
      Eq ((List.replicate (16 + 320) (0 : UInt8)).At (arena + BitVec.ofNat 64 0)) by
    rw [BitVec.add_zero]]
  rw [carve_zero_default (bs := List.replicate 16 (0 : UInt8)) 16 320 rfl arena 0
    (by decide) (by omega)]
  rw [carve_zero_default (bs := List.replicate 48 (0 : UInt8)) 48 272 rfl arena 16
    (by decide) (by omega)]
  rw [carve_zero_default (bs := List.replicate 176 (0 : UInt8)) 176 96 rfl arena 64
    (by decide) (by omega)]
  rw [BitVec.add_zero]; simp only [sep_assoc]
private theorem ex_sep_step {A B R : Mem 64 → Prop}
    (h : ∃ Q, B = (Q ⋆ R)) : ∃ Q', (A ⋆ B) = (Q' ⋆ R) := by
  rcases h with ⟨Q, rfl⟩
  exact ⟨A ⋆ Q, by rw [sep_assoc]⟩
private theorem close_stage_of_hyp {α : Type} {v : α} {R : Mem 64 → Prop}
    {m' : Mem 64} {Q : α → Mem 64 → Prop}
    (hpost : ∀ (P_sub' : Mem 64 → Prop) m', (P_sub' ⋆ R) m' → Q v m')
    {P : Mem 64 → Prop} (hm' : P m') (heq : ∃ P_sub', P = (P_sub' ⋆ R)) : Q v m' := by
  rcases heq with ⟨P_sub', rfl⟩
  exact hpost P_sub' m' hm'
local macro "close_stage_post " hpost:ident : tactic =>
  `(tactic| (refine close_stage_of_hyp $hpost (by assumption) ?_
             repeat (first | exact ⟨_, rfl⟩ | refine ex_sep_step ?_)))
private theorem ptr_pos_offset_ne_zero (base : BitVec 64) (off bound : Nat)
    (hpos : 0 < off) (hfit : base.toNat + bound ≤ 2 ^ 64) (hoff : off < bound) :
    base + BitVec.ofNat 64 off ≠ 0#64 := by
  intro heq
  have hsum : (base + BitVec.ofNat 64 off).toNat = base.toNat + off := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  have hz : (base + BitVec.ofNat 64 off).toNat = 0 := by rw [heq]; rfl
  omega
def execFlightRetWord (tag : Nat) (dlog0 bias : BitVec 32) : BitVec 64 :=
  let dlog1 := dlog0 + bioDtorDelta tag
  let written := sslHdrLen tag + 4#32
  ((dlog1 &&& 0xffff#32).setWidth 64) |||
    (BitVec.signExtend 64 written <<< 16#64) |||
    ((sslCompleteFlag tag).setWidth 64 <<< 24#64) |||
    (bias.setWidth 64 <<< 32#64)
def execFlightSessionSpec : Spec [i64, i64, i64, .bits 16] [i64] :=
  fun (sub, pmPtr, bioPtr, _wireVer, ()) m Q _ =>
    ∃ (ps : SslProtoState) (st : bssl__SslState) (bs : BioState) (msg : bssl__MsgBuf4)
      (dlog bias : bssl__U32Slot) (R : Mem 64 → Prop),
      sub.toNat + 96 ≤ 2 ^ 64 ∧ pmPtr.toNat + 16 ≤ 2 ^ 64 ∧
      bioPtr ≠ 0#64 ∧ bioPtr.toNat + 32 ≤ 2 ^ 64 ∧
      ps.tag < 2 ∧ ps.base.__vtag = BitVec.ofNat 32 ps.tag ∧
      bs.tag = ps.tag ∧ bs.base.__vtag = BitVec.ofNat 32 bs.tag ∧
      bs.pending = 0#32 ∧ bs.base.dtor_log_ = sub + 72#64 ∧
      (Eq (ps.base.At pmPtr) ⋆ Eq (ps.hdrBuf.At (pmPtr + 8#64)) ⋆
        Eq (st.At (sub + 48#64)) ⋆ Eq (bs.base.At bioPtr) ⋆ bs.TailAt bioPtr ⋆
        Eq (msg.At (sub + 64#64)) ⋆ Eq (dlog.At (sub + 72#64)) ⋆
        Eq (bias.At (sub + 76#64)) ⋆ R) m ∧
      ∀ (P_sub' : Mem 64 → Prop) m',
        (P_sub' ⋆ R) m' → Q (execFlightRetWord ps.tag dlog.val bs.base.base_bias_, ()) m'
theorem exec_flight_session_spec (Γ : Env) (hFlight : ∀ xs m Q X, sendFlightCleanSpec xs m Q X →
      Γ "bssl__SslProtocolMethod__send_handshake_flight"
        [i64, i64, i64, .bits 16, i64, i32] [i32] xs m Q X)
    (hCtrl1 : Γ.HasTable bssl__Bio__vtbl__ctrl bioCtrl1Spec)
    (hCtrl2 : Γ.HasTable bssl__Bio__vtbl__ctrl bioCtrl2Spec)
    (hDtor : Γ.HasTable bssl__Bio__vtbl__dtor bioDtorLogSpec)
    (sub pmPtr bioPtr : BitVec 64) (wireVer : BitVec 16) (m : Mem 64) (Q : Post [i64]) (X : XPost)
    (h : execFlightSessionSpec (sub, pmPtr, bioPtr, wireVer, ()) m Q X) :
    Func.wp Γ bssl__exec_flight_session_body (sub, pmPtr, bioPtr, wireVer, ()) m Q X := by
  rcases h with ⟨ps, st, bs, msg, dlog, bias, R, hsubFit, hpfit, hbioNN, hbfit,
      hptag, hpvtag, hbstag, hbvtag, hbpend, hbdlog, hm, hpost⟩
  have hbtag : bs.tag < 2 := hbstag ▸ hptag
  have hbvtNat : bs.base.__vtag.toNat = bs.tag := by
    rw [hbvtag, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hbvtLt : bs.base.__vtag < 2#32 :=
    (BitVec.lt_def).mpr (by show bs.base.__vtag.toNat < 2; omega)
  have hnn72 : sub + 72#64 ≠ 0#64 :=
    ptr_pos_offset_ne_zero sub 72 96 (by decide) hsubFit (by decide)
  have hnn76 : sub + 76#64 ≠ 0#64 :=
    ptr_pos_offset_ne_zero sub 76 96 (by decide) hsubFit (by decide)
  let bs2 := (bs.afterWrite ps.hdrBuf.b0 (sslHdrLen ps.tag)).afterWrite msg.b0 4#32
  have hbs2Tag : bs2.tag = bs.tag :=
    (bioState_afterWrite_tag _ _ _).trans (bioState_afterWrite_tag _ _ _)
  have hbs2Base : bs2.base = bs.base :=
    (bioState_afterWrite_base _ _ _).trans (bioState_afterWrite_base _ _ _)
  have hbs2DlogNN : bs2.base.dtor_log_ ≠ 0#64 := by rw [hbs2Base, hbdlog]; exact hnn72
  have hbs2Pend : bs2.pending = sslHdrLen ps.tag + 4#32 := by
    dsimp only [bs2, BioState.pending, BioState.afterWrite]
    rcases (by omega : bs.tag = 0 ∨ bs.tag = 1) with h0 | h1
    · simp only [h0] at hbpend ⊢; rw [BioState.pending] at hbpend; simp only [h0] at hbpend
      rw [hbpend, BitVec.zero_add]
    · simp only [h1] at hbpend ⊢; rw [BioState.pending] at hbpend; simp only [h1] at hbpend
      rw [hbpend, BitVec.zero_add]
  have hwPos : ¬ BitVec.sle (sslHdrLen ps.tag + 4#32) 0#32 = true := by
    rcases (by omega : ps.tag = 0 ∨ ps.tag = 1) with h0 | h1
    · rw [h0]; decide
    · rw [h1]; decide
  have hwEq : bs2.pending.setWidth 64 = BitVec.signExtend 64 (sslHdrLen ps.tag + 4#32) := by
    rw [hbs2Pend]
    rcases (by omega : ps.tag = 0 ∨ ps.tag = 1) with h0 | h1
    · rw [h0]; decide
    · rw [h1]; decide
  have hwNotNe : ¬ (bs2.pending.setWidth 64 ≠ BitVec.signExtend 64 (sslHdrLen ps.tag + 4#32)) :=
    fun hne => hne hwEq
  rw [← hbdlog] at hm; dsimp only [Func.wp, bssl__exec_flight_session_body]
  sym =>
    fsteps
    fcall hFlight
    · fsteps
      fcall_tbl hCtrl2
      · fsteps
        fcall_tbl hCtrl1
        · fsteps
          fcall_tbl hDtor
          · fsteps
            tactic =>
              simp only [bioState_afterWrite_base, hbvtNat, hbstag]
              close_stage_post hpost
          · tactic => change bs2.base.__vtag.toNat < 2; rw [hbs2Base]; omega
        · tactic => change bs2.base.__vtag.toNat < 2; rw [hbs2Base]; omega
      · tactic => change bs2.base.__vtag.toNat < 2; rw [hbs2Base]; omega
def execFlightTls13DirectSpec : Spec [i64, i64, i64, .bits 16] [i64] :=
  fun (sub, pmPtr, bioPtr, _wireVer, ()) m Q _ =>
    ∃ (tls : bssl__Tls13Method) (st : bssl__SslState) (mbio : bssl__MemBio)
      (ring msg : bssl__MsgBuf4) (dlog bias : bssl__U32Slot) (R : Mem 64 → Prop),
      sub.toNat + 96 ≤ 2 ^ 64 ∧ pmPtr.toNat + 16 ≤ 2 ^ 64 ∧
      bioPtr ≠ 0#64 ∧ bioPtr.toNat + 32 ≤ 2 ^ 64 ∧
      tls.__base.__vtag = 0#32 ∧ mbio.__base.__vtag = 0#32 ∧
      mbio.wpos_ = 0#32 ∧ mbio.__base.dtor_log_ = sub + 72#64 ∧
      (Eq (tls.At pmPtr) ⋆ Eq (st.At (sub + 48#64)) ⋆ Eq (mbio.At bioPtr) ⋆
        Eq (ring.At mbio.buf_) ⋆ Eq (msg.At (sub + 64#64)) ⋆
        Eq (dlog.At (sub + 72#64)) ⋆ Eq (bias.At (sub + 76#64)) ⋆ R) m ∧
      ∀ (P_sub' : Mem 64 → Prop) m',
        (P_sub' ⋆ R) m' → Q (execFlightRetWord 0 dlog.val mbio.__base.base_bias_, ()) m'
theorem execFlight_of_tls13_direct {xs : Tup Val [i64, i64, i64, .bits 16]} {m : Mem 64}
    {Q : Post [i64]} {X : XPost} (h : execFlightTls13DirectSpec xs m Q X) :
    execFlightSessionSpec xs m Q X := by
  rcases xs with ⟨sub, pmPtr, bioPtr, wireVer, ⟨⟩⟩
  rcases h with ⟨tls, st, mbio, ring, msg, dlog, bias, R, hsub, hpfit, hbioNN, hbfit,
      htvt, hmbvt, hwpos, hdlog, hm, hpost⟩
  refine ⟨⟨0, tls, default⟩, st, ⟨0, mbio, ring, default⟩, msg, dlog, bias, R,
    hsub, hpfit, hbioNN, hbfit, Nat.zero_lt_succ 1, htvt, rfl, hmbvt, hwpos, hdlog, ?_, hpost⟩
  dsimp only [SslProtoState.base, SslProtoState.hdrBuf, BioState.base, BioState.TailAt]
  rw [tls13_split_eq pmPtr hpfit, memBio_split_eq bioPtr hbfit] at hm
  simpa only [sep_assoc] using hm
def execFlightDtls13DirectSpec : Spec [i64, i64, i64, .bits 16] [i64] :=
  fun (sub, pmPtr, bioPtr, _wireVer, ()) m Q _ =>
    ∃ (dtls : bssl__Dtls13Method) (st : bssl__SslState) (sbio : bssl__CountingSinkBio)
      (msg : bssl__MsgBuf4) (dlog bias : bssl__U32Slot) (R : Mem 64 → Prop),
      sub.toNat + 96 ≤ 2 ^ 64 ∧ pmPtr.toNat + 16 ≤ 2 ^ 64 ∧
      bioPtr ≠ 0#64 ∧ bioPtr.toNat + 32 ≤ 2 ^ 64 ∧
      dtls.__base.__vtag = 1#32 ∧ sbio.__base.__vtag = 1#32 ∧
      sbio.total_written_ = 0#32 ∧ sbio.__base.dtor_log_ = sub + 72#64 ∧
      (Eq (dtls.At pmPtr) ⋆ Eq (st.At (sub + 48#64)) ⋆ Eq (sbio.At bioPtr) ⋆
        Eq (msg.At (sub + 64#64)) ⋆ Eq (dlog.At (sub + 72#64)) ⋆
        Eq (bias.At (sub + 76#64)) ⋆ R) m ∧
      ∀ (P_sub' : Mem 64 → Prop) m',
        (P_sub' ⋆ R) m' → Q (execFlightRetWord 1 dlog.val sbio.__base.base_bias_, ()) m'
theorem execFlight_of_dtls13_direct {xs : Tup Val [i64, i64, i64, .bits 16]} {m : Mem 64}
    {Q : Post [i64]} {X : XPost} (h : execFlightDtls13DirectSpec xs m Q X) :
    execFlightSessionSpec xs m Q X := by
  rcases xs with ⟨sub, pmPtr, bioPtr, wireVer, ⟨⟩⟩
  rcases h with ⟨dtls, st, sbio, msg, dlog, bias, R, hsub, hpfit, hbioNN, hbfit,
      htvt, hsbvt, htot, hdlog, hm, hpost⟩
  refine ⟨⟨1, default, dtls⟩, st, ⟨1, default, default, sbio⟩, msg, dlog, bias, R,
    hsub, hpfit, hbioNN, hbfit, Nat.lt_succ_self 1, htvt, rfl, hsbvt, htot, hdlog, ?_, hpost⟩
  dsimp only [SslProtoState.base, SslProtoState.hdrBuf, BioState.base, BioState.TailAt]
  rw [dtls13_split_eq pmPtr hpfit, sinkBio_split_eq bioPtr hbfit] at hm
  simpa only [sep_assoc] using hm
def runEvpStageSpec : Spec [i64, i64] [.bits 8] := fun (sub, mdTag, ()) m Q _ =>
    ∃ R : Mem 64 → Prop,
      mdTag < 2#64 ∧ sub ≠ 0#64 ∧ sub.toNat + 48 ≤ 2 ^ 64 ∧
      (Eq ((List.replicate 48 (0 : UInt8)).At sub) ⋆ R) m ∧
      ∀ (P_sub' : Mem 64 → Prop) m', (P_sub' ⋆ R) m' → Q (evpStageByte mdTag, ()) m'
theorem run_evp_stage_spec (Γ : Env) (hEvp : ∀ xs m Q X, evpDigestCleanSpec xs m Q X →
      Γ "bssl__evp_digest" [i64, i64, i64, i64, i64] [.bool] xs m Q X)
    (sub mdTag : BitVec 64) (m : Mem 64) (Q : Post [.bits 8]) (X : XPost)
    (h : runEvpStageSpec (sub, mdTag, ()) m Q X) :
    Func.wp Γ bssl__run_evp_stage_body (sub, mdTag, ()) m Q X := by
  rcases h with ⟨R, htag, hnn, hfit, hm, hpost⟩
  have htagLt : mdTag.toNat < 2 := (BitVec.lt_def).mp htag
  have hcases : mdTag = 0#64 ∨ mdTag = 1#64 := by
    rcases (by omega : mdTag.toNat = 0 ∨ mdTag.toNat = 1) with h0 | h1
    · exact Or.inl (BitVec.eq_of_toNat_eq h0)
    · exact Or.inr (BitVec.eq_of_toNat_eq h1)
  have hnn0 : sub + 0#64 ≠ 0#64 := by simpa only [BitVec.add_zero] using hnn
  rw [split_evp_48 sub hfit] at hm; rcases hcases with rfl | rfl
  · rw [show evpStageByte 0#64 = 0x7a#8 from rfl] at hpost
    dsimp only [Func.wp, bssl__run_evp_stage_body] at *
    sym =>
      fsteps
      fcall hEvp
      fsteps
      tactic => close_stage_post hpost
  · rw [show evpStageByte 1#64 = 0x54#8 from rfl] at hpost
    dsimp only [Func.wp, bssl__run_evp_stage_body] at *
    sym =>
      fsteps
      fcall hEvp
      fsteps
      tactic => close_stage_post hpost
def runAeadStageSpec : Spec [i64, i64] [.bits 16] := fun (sub, aeadTag, ()) m Q _ =>
    ∃ R : Mem 64 → Prop,
      aeadTag < 2#64 ∧ sub ≠ 0#64 ∧ sub.toNat + 176 ≤ 2 ^ 64 ∧
      (Eq ((List.replicate 176 (0 : UInt8)).At sub) ⋆ R) m ∧
      ∀ (P_sub' : Mem 64 → Prop) m', (P_sub' ⋆ R) m' → Q (aeadStageWord aeadTag, ()) m'
theorem run_aead_stage_spec (Γ : Env)
    (hAead : ∀ i sub xs m Q X, aeadSealStageSpec i sub xs m Q X →
      Γ "bssl__aead_seal_and_clean" [i64, i64, i64] [i32] xs m Q X)
    (sub aeadTag : BitVec 64) (m : Mem 64) (Q : Post [.bits 16]) (X : XPost)
    (h : runAeadStageSpec (sub, aeadTag, ()) m Q X) :
    Func.wp Γ bssl__run_aead_stage_body (sub, aeadTag, ()) m Q X := by
  rcases h with ⟨R, htag, hnn, hfit, hm, hpost⟩
  have htagLt : aeadTag.toNat < 2 := (BitVec.lt_def).mp htag
  have hcases : aeadTag = 0#64 ∨ aeadTag = 1#64 := by
    rcases (by omega : aeadTag.toNat = 0 ∨ aeadTag.toNat = 1) with h0 | h1
    · exact Or.inl (BitVec.eq_of_toNat_eq h0)
    · exact Or.inr (BitVec.eq_of_toNat_eq h1)
  have hnn0 : sub + 0#64 ≠ 0#64 := by simpa only [BitVec.add_zero] using hnn
  have hAead0 := hAead 0 sub
  have hAead1 := hAead 1 sub
  rw [split_aead_176 sub hfit] at hm; rcases hcases with rfl | rfl
  · rw [show aeadStageWord 0#64 = 0x0020#16 from rfl] at hpost
    dsimp only [Func.wp, bssl__run_aead_stage_body] at *
    sym =>
      fsteps
      fcall hAead0
      · fsteps
        tactic =>
          rw [show ∀ ctx sp inB nonceB, aeadCtByte 0 ctx sp inB nonceB =
            BitVec.setWidth 8 (BitVec.setWidth 32 inB.b0 ^^^
              BitVec.setWidth 32 (BitVec.setWidth 8 (ctx.key_mask &&& 0xff#64)) ^^^
              BitVec.setWidth 32 nonceB.b0) from fun _ _ _ _ => rfl]
          dsimp only
          close_stage_post hpost
      · tactic => exact BitVec.le_refl _
  · rw [show aeadStageWord 1#64 = 0x0169#16 from rfl] at hpost
    dsimp only [Func.wp, bssl__run_aead_stage_body] at *
    sym =>
      fsteps
      fcall hAead1
      · fsteps
        tactic =>
          rw [show ∀ ctx sp inB nonceB, aeadCtByte 1 ctx sp inB nonceB =
            BitVec.setWidth 8 (BitVec.setWidth 32 inB.b0 +
              BitVec.setWidth 32 (BitVec.setWidth 8 ((ctx.key_mask >>> 8) &&& 0xff#64)) +
              BitVec.setWidth 32 (BitVec.setWidth 8 sp.extra_in_len)) from fun _ _ _ _ => rfl]
          dsimp only [zeroSealParams, bssl__AeadSealParams.set_out,
            bssl__AeadSealParams.set_out_tag, bssl__AeadSealParams.set_out_tag_len,
            bssl__AeadSealParams.set_max_out_tag_len, bssl__AeadSealParams.set_nonce,
            bssl__AeadSealParams.set_nonce_len, bssl__AeadSealParams.set_in,
            bssl__AeadSealParams.set_in_len, bssl__AeadSealParams.set_extra_in,
            bssl__AeadSealParams.set_extra_in_len, bssl__AeadSealParams.set_ad,
            bssl__AeadSealParams.set_ad_len]
          close_stage_post hpost
      · tactic => exact BitVec.le_refl _
def runSslBioStageSpec : Spec [i64, i64, .bits 8] [i64] :=
  fun (sub, methodTag, _ctByte, ()) m Q _ => ∃ R : Mem 64 → Prop,
      methodTag < 2#64 ∧ sub ≠ 0#64 ∧ sub.toNat + 96 ≤ 2 ^ 64 ∧
      (Eq ((List.replicate 96 (0 : UInt8)).At sub) ⋆ R) m ∧
      ∀ (P_sub' : Mem 64 → Prop) m', (P_sub' ⋆ R) m' → Q (sslStageWord methodTag, ()) m'
theorem run_ssl_bio_stage_spec (Γ : Env)
    (hExec0 : ∀ xs m Q X, execFlightTls13DirectSpec xs m Q X →
      Γ "bssl__exec_flight_session" [i64, i64, i64, .bits 16] [i64] xs m Q X)
    (hExec1 : ∀ xs m Q X, execFlightDtls13DirectSpec xs m Q X →
      Γ "bssl__exec_flight_session" [i64, i64, i64, .bits 16] [i64] xs m Q X)
    (sub methodTag : BitVec 64) (ctByte : BitVec 8) (m : Mem 64) (Q : Post [i64]) (X : XPost)
    (h : runSslBioStageSpec (sub, methodTag, ctByte, ()) m Q X) :
    Func.wp Γ bssl__run_ssl_bio_stage_body (sub, methodTag, ctByte, ()) m Q X := by
  rcases h with ⟨R, htag, hnn, hfit, hm, hpost⟩
  have htagLt : methodTag.toNat < 2 := (BitVec.lt_def).mp htag
  have hcases : methodTag = 0#64 ∨ methodTag = 1#64 := by
    rcases (by omega : methodTag.toNat = 0 ∨ methodTag.toNat = 1) with h0 | h1
    · exact Or.inl (BitVec.eq_of_toNat_eq h0)
    · exact Or.inr (BitVec.eq_of_toNat_eq h1)
  have hnn0 : sub + 0#64 ≠ 0#64 := by simpa only [BitVec.add_zero] using hnn
  have hnn72 : sub + 72#64 ≠ 0#64 := ptr_pos_offset_ne_zero sub 72 96 (by decide) hfit (by decide)
  have hfit0 : sub.toNat + 32 ≤ 2 ^ 64 := by omega
  have hfit0' : (sub + 0#64).toNat + 32 ≤ 2 ^ 64 := by simpa only [BitVec.add_zero] using hfit0
  have hfit32 : (sub + 32#64).toNat + 16 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 32 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega)]; omega
  rcases hcases with rfl | rfl
  · rw [split_ssl_tls13_96 sub hfit] at hm
    rw [show sslStageWord 0#64 = 0x000a01050070#64 from rfl] at hpost
    dsimp only [Func.wp, bssl__run_ssl_bio_stage_body] at *
    sym =>
      fsteps
      fcall hExec0
      fsteps
      tactic =>
        dsimp only [execFlightRetWord, bioDtorDelta, sslHdrLen, sslCompleteFlag]
        close_stage_post hpost
  · rw [split_ssl_dtls13_96 sub hfit] at hm
    rw [show sslStageWord 1#64 = 0x00140206007a#64 from rfl] at hpost
    dsimp only [Func.wp, bssl__run_ssl_bio_stage_body] at *
    sym =>
      fsteps
      fcall hExec1
      fsteps
      tactic =>
        dsimp only [execFlightRetWord, bioDtorDelta, sslHdrLen, sslCompleteFlag]
        close_stage_post hpost
def bsslTlsDispatchSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (arena, methodTag, aeadTag, mdTag, ()) m Q _ =>
    ((2 ≤ methodTag.toNat ∨ 2 ≤ aeadTag.toNat ∨ 2 ≤ mdTag.toNat) ∧ Q (0#64, ()) m) ∨
    (methodTag < 2#64 ∧ aeadTag < 2#64 ∧ mdTag < 2#64 ∧ arena.toNat + bsslArenaBytes ≤ 2 ^ 64 ∧
      (∃ R : Mem 64 → Prop,
        (Eq ((List.replicate bsslArenaBytes (0 : UInt8)).At arena) ⋆ R) m) ∧
      ∀ m', Q (bsslExpectedWord methodTag aeadTag mdTag, ()) m')
/-- End-to-end `FrameCalc` verification of `bssl_tls_checked_dispatch` covering BOTH untrusted
C-ABI boundary rejection (`>= 2 -> 0#64`) AND ALL EIGHT `(method_tag, aead_tag, md_tag) ∈ {0, 1}³`
polymorphic dispatch combinations (`<= std3`)! -/
theorem bssl_tls_checked_dispatch_spec (Γ : Env)
    (hStageEvp : ∀ xs m Q X, runEvpStageSpec xs m Q X →
      Γ "bssl__run_evp_stage" [i64, i64] [.bits 8] xs m Q X)
    (hStageAead : ∀ xs m Q X, runAeadStageSpec xs m Q X →
      Γ "bssl__run_aead_stage" [i64, i64] [.bits 16] xs m Q X)
    (hStageSsl : ∀ xs m Q X, runSslBioStageSpec xs m Q X →
      Γ "bssl__run_ssl_bio_stage" [i64, i64, .bits 8] [i64] xs m Q X)
    (arena methodTag aeadTag mdTag : BitVec 64) (m : Mem 64) (Q : Post [i64]) (X : XPost)
    (h : bsslTlsDispatchSpec (arena, methodTag, aeadTag, mdTag, ()) m Q X) :
    Func.wp Γ bssl_tls_checked_dispatch_body (arena, methodTag, aeadTag, mdTag, ()) m Q X := by
  rcases h with ⟨hge, hQ⟩ | ⟨hmLt, haLt, hdLt, hfit, ⟨R, hm⟩, hQ⟩
  · dsimp only [Func.wp, bssl_tls_checked_dispatch_body]
    rcases hge with hmGe | haGe | hdGe
    · have hnm : ¬ (methodTag < 2#64) := fun hlt => Nat.not_lt_of_ge hmGe ((BitVec.lt_def).mp hlt)
      sym => fsteps
    · by_cases hmLt : methodTag < 2#64
      · have hna : ¬ (aeadTag < 2#64) := fun hlt => Nat.not_lt_of_ge haGe ((BitVec.lt_def).mp hlt)
        sym => fsteps
      · sym => fsteps
    · by_cases hmLt : methodTag < 2#64
      · by_cases haLt : aeadTag < 2#64
        · have hnd : ¬ (mdTag < 2#64) := fun hlt => Nat.not_lt_of_ge hdGe ((BitVec.lt_def).mp hlt)
          sym => fsteps
        · sym => fsteps
      · sym => fsteps
  · rw [split_arena_336 arena hfit] at hm
    have hnn16 : arena + 16#64 ≠ 0#64 :=
      ptr_pos_offset_ne_zero arena 16 336 (by decide) hfit (by decide)
    have hnn64 : arena + 64#64 ≠ 0#64 :=
      ptr_pos_offset_ne_zero arena 64 336 (by decide) hfit (by decide)
    have hnn240 : arena + 240#64 ≠ 0#64 :=
      ptr_pos_offset_ne_zero arena 240 336 (by decide) hfit (by decide)
    have hfit16 : (arena + 16#64).toNat + 48 ≤ 2 ^ 64 := by
      dsimp only [bsslArenaBytes] at hfit
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 16 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega)]; omega
    have hfit64 : (arena + 64#64).toNat + 176 ≤ 2 ^ 64 := by
      dsimp only [bsslArenaBytes] at hfit
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 64 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega)]; omega
    have hfit240 : (arena + 240#64).toNat + 96 ≤ 2 ^ 64 := by
      dsimp only [bsslArenaBytes] at hfit
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 240 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega)]; omega
    have hmCases : methodTag = 0#64 ∨ methodTag = 1#64 := by
      have hlt : methodTag.toNat < 2 := (BitVec.lt_def).mp hmLt
      rcases (by omega : methodTag.toNat = 0 ∨ methodTag.toNat = 1) with h0 | h1
      · exact Or.inl (BitVec.eq_of_toNat_eq h0)
      · exact Or.inr (BitVec.eq_of_toNat_eq h1)
    have haCases : aeadTag = 0#64 ∨ aeadTag = 1#64 := by
      have hlt : aeadTag.toNat < 2 := (BitVec.lt_def).mp haLt
      rcases (by omega : aeadTag.toNat = 0 ∨ aeadTag.toNat = 1) with h0 | h1
      · exact Or.inl (BitVec.eq_of_toNat_eq h0)
      · exact Or.inr (BitVec.eq_of_toNat_eq h1)
    have hdCases : mdTag = 0#64 ∨ mdTag = 1#64 := by
      have hlt : mdTag.toNat < 2 := (BitVec.lt_def).mp hdLt
      rcases (by omega : mdTag.toNat = 0 ∨ mdTag.toNat = 1) with h0 | h1
      · exact Or.inl (BitVec.eq_of_toNat_eq h0)
      · exact Or.inr (BitVec.eq_of_toNat_eq h1)
    dsimp only [Func.wp, bssl_tls_checked_dispatch_body] at *
    sym =>
      fsteps
      fcall hStageEvp
      · fsteps
        fcall hStageAead
        · fsteps
          fcall hStageSsl
          · fsteps
            tactic =>
              rcases hmCases with rfl | rfl <;>
                rcases haCases with rfl | rfl <;>
                rcases hdCases with rfl | rfl <;>
                exact hQ _

/-! ## 3. Closed `bsslEnv`, `HasTable`, `ModuleOk`, `QbeUnit`, & `QbeCallSpec` -/

def bsslEnv : Env := fun sym as bs xs m Q X => match sym, as, bs with
  | "bssl__MemBio__vdtor", [.bits 64], [] => bioDtorLogSpec 0 xs m Q X
  | "bssl__CountingSinkBio__vdtor", [.bits 64], [] => bioDtorLogSpec 1 xs m Q X
  | "bssl__Tls13Method__0__version_from_wire__vthunk", [.bits 64, .bits 16], [.bits 16] =>
      sslVerFromWireSpec 0 xs m Q X
  | "bssl__Dtls13Method__0__version_from_wire__vthunk", [.bits 64, .bits 16], [.bits 16] =>
      sslVerFromWireSpec 1 xs m Q X
  | "bssl__MemBio__1__bwrite__vthunk", [.bits 64, .bits 64, .bits 32], [.bits 32] =>
      bioBwriteSpec 0 xs m Q X
  | "bssl__CountingSinkBio__1__bwrite__vthunk", [.bits 64, .bits 64, .bits 32], [.bits 32] =>
      bioBwriteSpec 1 xs m Q X
  | "bssl__Tls13Method__1__write_message__vthunk",
    [.bits 64, .bits 64, .bits 64, .bits 32], [.bits 32] => sslWriteMsgSpec 0 xs m Q X
  | "bssl__Dtls13Method__1__write_message__vthunk",
    [.bits 64, .bits 64, .bits 64, .bits 32], [.bits 32] => sslWriteMsgSpec 1 xs m Q X
  | "bssl__Tls13Method__2__on_handshake_complete__vthunk", [.bits 64, .bits 64], [] =>
      sslOnCompleteSpec 0 xs m Q X
  | "bssl__Dtls13Method__2__on_handshake_complete__vthunk", [.bits 64, .bits 64], [] =>
      sslOnCompleteSpec 1 xs m Q X
  | "bssl__SslProtocolMethod__send_handshake_flight",
    [.bits 64, .bits 64, .bits 64, .bits 16, .bits 64, .bits 32], [.bits 32] =>
      sendHandshakeFlightSpec xs m Q X
  | "bssl__Sha256Md__0__init__vthunk", [.bits 64, .bits 64], [] => evpMdInitSpec 0 xs m Q X
  | "bssl__Sha384Md__0__init__vthunk", [.bits 64, .bits 64], [] => evpMdInitSpec 1 xs m Q X
  | "bssl__Sha256Md__1__update__vthunk", [.bits 64, .bits 64, .bits 64, .bits 64], [] =>
      evpMdUpdateSpec 0 xs m Q X
  | "bssl__Sha384Md__1__update__vthunk", [.bits 64, .bits 64, .bits 64, .bits 64], [] =>
      evpMdUpdateSpec 1 xs m Q X
  | "bssl__Sha256Md__2__final_md__vthunk", [.bits 64, .bits 64, .bits 64], [] =>
      evpMdFinalSpec 0 xs m Q X
  | "bssl__Sha384Md__2__final_md__vthunk", [.bits 64, .bits 64, .bits 64], [] =>
      evpMdFinalSpec 1 xs m Q X
  | "bssl__evp_digest", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bool] =>
      evpDigestSpec xs m Q X
  | "bssl__Aes128GcmAead__0__seal_scatter__vthunk", [.bits 64, .bits 64, .bits 64], [.bits 32] =>
      evpAeadSealSpec 0 xs m Q X
  | "bssl__ChaCha20Poly1305Aead__0__seal_scatter__vthunk",
    [.bits 64, .bits 64, .bits 64], [.bits 32] => evpAeadSealSpec 1 xs m Q X
  | "bssl__Aes128GcmAead__1__cleanup__vthunk", [.bits 64, .bits 64], [] =>
      evpAeadCleanupSpec 0 xs m Q X
  | "bssl__ChaCha20Poly1305Aead__1__cleanup__vthunk", [.bits 64, .bits 64], [] =>
      evpAeadCleanupSpec 1 xs m Q X
  | "bssl__aead_seal_and_clean", [.bits 64, .bits 64, .bits 64], [.bits 32] =>
      aeadSealAndCleanSpec xs m Q X
  | "bssl__MemBio__3__ctrl__vthunk", [.bits 64, .bits 32, .bits 64, .bits 64], [.bits 64] =>
      bioCtrl1Spec 0 xs m Q X ∨ bioCtrl2Spec 0 xs m Q X
  | "bssl__CountingSinkBio__3__ctrl__vthunk", [.bits 64, .bits 32, .bits 64, .bits 64],
    [.bits 64] =>
      bioCtrl1Spec 1 xs m Q X ∨ bioCtrl2Spec 1 xs m Q X
  | "bssl__bio_scoped_session", [.bits 64, .bits 64, .bits 32, .bits 64, .bool], [.bits 64] =>
      bioScopedSessionOkSpec xs m Q X ∨ bioScopedSessionTryFailSpec xs m Q X
  | "bssl__run_evp_stage", [.bits 64, .bits 64], [.bits 8] => runEvpStageSpec xs m Q X
  | "bssl__run_aead_stage", [.bits 64, .bits 64], [.bits 16] => runAeadStageSpec xs m Q X
  | "bssl__exec_flight_session", [.bits 64, .bits 64, .bits 64, .bits 16], [.bits 64] =>
      execFlightSessionSpec xs m Q X
  | "bssl__run_ssl_bio_stage", [.bits 64, .bits 64, .bits 8], [.bits 64] =>
      runSslBioStageSpec xs m Q X
  | "bssl_tls_checked_dispatch", [.bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
      bsslTlsDispatchSpec xs m Q X
  | "bssl__MemBio__0__tag_id__vthunk", [.bits 64], [.bits 32] => bioTagIdSpec 0 xs m Q X
  | "bssl__CountingSinkBio__0__tag_id__vthunk", [.bits 64], [.bits 32] => bioTagIdSpec 1 xs m Q X
  | "bssl__MemBio__2__bread__vthunk", [.bits 64, .bits 64, .bits 32], [.bits 32] =>
      bioBreadSpec 0 xs m Q X
  | "bssl__CountingSinkBio__2__bread__vthunk", [.bits 64, .bits 64, .bits 32], [.bits 32] =>
      bioBreadSpec 1 xs m Q X
  | _, _, _ => False
private theorem hasTable_2 {as bs : List Ty} (tbl : CallTable) (specs : Nat → Spec as bs)
    (ht : tbl.targets = [tbl.targets.getD 0 "", tbl.targets.getD 1 ""])
    (h0 : ∀ xs m Q X, specs 0 xs m Q X → bsslEnv (tbl.targets.getD 0 "") as bs xs m Q X)
    (h1 : ∀ xs m Q X, specs 1 xs m Q X → bsslEnv (tbl.targets.getD 1 "") as bs xs m Q X) :
    bsslEnv.HasTable tbl specs := by
  refine Env.HasTable.of_sat fun i f hget => ?_
  rw [ht] at hget
  match i with
  | 0 => simp only [List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget; exact h0
  | 1 =>
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hget
    subst hget; exact h1
  | _ + 2 => simp at hget
theorem bsslEnv_has_evpInit : bsslEnv.HasTable bssl__EvpMd__vtbl__init evpMdInitSpec :=
  hasTable_2 _ _ rfl (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
theorem bsslEnv_has_evpUpdate : bsslEnv.HasTable bssl__EvpMd__vtbl__update evpMdUpdateSpec :=
  hasTable_2 _ _ rfl (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
theorem bsslEnv_has_evpFinal : bsslEnv.HasTable bssl__EvpMd__vtbl__final_md evpMdFinalSpec :=
  hasTable_2 _ _ rfl (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
theorem bsslEnv_has_aeadSeal : bsslEnv.HasTable bssl__EvpAead__vtbl__seal_scatter evpAeadSealSpec :=
  hasTable_2 _ _ rfl (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
theorem bsslEnv_has_aeadClean : bsslEnv.HasTable bssl__EvpAead__vtbl__cleanup evpAeadCleanupSpec :=
  hasTable_2 _ _ rfl (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
theorem bsslEnv_has_bioTagId : bsslEnv.HasTable bssl__Bio__vtbl__tag_id bioTagIdSpec :=
  hasTable_2 _ _ rfl (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
theorem bsslEnv_has_bioBwrite : bsslEnv.HasTable bssl__Bio__vtbl__bwrite bioBwriteSpec :=
  hasTable_2 _ _ rfl (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
theorem bsslEnv_has_bioBread : bsslEnv.HasTable bssl__Bio__vtbl__bread bioBreadSpec :=
  hasTable_2 _ _ rfl (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
theorem bsslEnv_has_bioCtrl1 : bsslEnv.HasTable bssl__Bio__vtbl__ctrl bioCtrl1Spec :=
  hasTable_2 _ _ rfl (fun _ _ _ _ h => Or.inl h) (fun _ _ _ _ h => Or.inl h)
theorem bsslEnv_has_bioCtrl2 : bsslEnv.HasTable bssl__Bio__vtbl__ctrl bioCtrl2Spec :=
  hasTable_2 _ _ rfl (fun _ _ _ _ h => Or.inr h) (fun _ _ _ _ h => Or.inr h)
theorem bsslEnv_has_bioDtor : bsslEnv.HasTable bssl__Bio__vtbl__dtor bioDtorLogSpec :=
  hasTable_2 _ _ rfl (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
theorem bsslEnv_has_sslVer :
    bsslEnv.HasTable bssl__SslProtocolMethod__vtbl__version_from_wire sslVerFromWireSpec :=
  hasTable_2 _ _ rfl (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
theorem bsslEnv_has_sslWrite :
    bsslEnv.HasTable bssl__SslProtocolMethod__vtbl__write_message sslWriteMsgSpec :=
  hasTable_2 _ _ rfl (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
theorem bsslEnv_has_sslComp :
    bsslEnv.HasTable bssl__SslProtocolMethod__vtbl__on_handshake_complete sslOnCompleteSpec :=
  hasTable_2 _ _ rfl (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
/-- Uniform (`Env.HasUniformTable`) weakening across `EvpMd` virtual tables. -/
theorem bsslEnv_hasUniform_evpInit :
    bsslEnv.HasUniformTable bssl__EvpMd__vtbl__init evpMdInitUniformSpec :=
  hasTable_2 _ _ rfl
    (fun ⟨_, _, ⟨⟩⟩ _ _ _ ⟨hdr, ctx, R, hm, hp⟩ => ⟨hdr, ctx, R, hm, hp _⟩)
    (fun ⟨_, _, ⟨⟩⟩ _ _ _ ⟨hdr, ctx, R, hm, hp⟩ => ⟨hdr, ctx, R, hm, hp _⟩)
theorem bsslEnv_hasUniform_evpUpdate :
    bsslEnv.HasUniformTable bssl__EvpMd__vtbl__update evpMdUpdateUniformSpec :=
  hasTable_2 _ _ rfl
    (fun ⟨_, _, _, _, ⟨⟩⟩ _ _ _ ⟨hdr, ctx, msg, R, hm, hp⟩ => ⟨hdr, ctx, msg, R, hm, hp _⟩)
    (fun ⟨_, _, _, _, ⟨⟩⟩ _ _ _ ⟨hdr, ctx, msg, R, hm, hp⟩ => ⟨hdr, ctx, msg, R, hm, hp _⟩)
theorem bsslEnv_hasUniform_evpFinal :
    bsslEnv.HasUniformTable bssl__EvpMd__vtbl__final_md evpMdFinalUniformSpec :=
  hasTable_2 _ _ rfl
    (fun ⟨_, _, _, ⟨⟩⟩ _ _ _ ⟨hdr, ctx, out, R, hm, hp⟩ => ⟨hdr, ctx, out, R, hm, hp _ _⟩)
    (fun ⟨_, _, _, ⟨⟩⟩ _ _ _ ⟨hdr, ctx, out, R, hm, hp⟩ => ⟨hdr, ctx, out, R, hm, hp _ _⟩)
/-- Full 35-function `ModuleOk` proof for `bsslDemoMod_module` (`<= std3`, `0` sorry). -/
theorem bsslDemoMod_ok : ModuleOk bsslEnv bsslDemoMod_module := by
  refine Module.moduleOk_of_checkAcyclic bsslDemoMod_checkAcyclic bsslDemoMod_fns_wf ?_
  intro fn hfn xs m Q X hspec
  simp only [bsslDemoMod_module, bsslDemoMod_fns, List.mem_cons, List.not_mem_nil, or_false] at hfn
  rcases hfn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl
  · rcases xs with ⟨p, ⟨⟩⟩; exact memBio_vdtor_spec bsslEnv p m Q X hspec
  · rcases xs with ⟨p, ⟨⟩⟩; exact sinkBio_vdtor_spec bsslEnv p m Q X hspec
  · rcases xs with ⟨p, w, ⟨⟩⟩; exact tls13_ver_vthunk_spec bsslEnv p w m Q X hspec
  · rcases xs with ⟨p, w, ⟨⟩⟩; exact dtls13_ver_vthunk_spec bsslEnv p w m Q X hspec
  · rcases xs with ⟨p, msg, len, ⟨⟩⟩; exact memBio_bwrite_vthunk_spec bsslEnv p msg len m Q X hspec
  · rcases xs with ⟨p, msg, len, ⟨⟩⟩; exact sinkBio_bwrite_vthunk_spec bsslEnv p msg len m Q X hspec
  · rcases xs with ⟨pm, bio, msg, len, ⟨⟩⟩
    exact tls13_write_msg_vthunk_spec bsslEnv bsslEnv_has_bioBwrite pm bio msg len m Q X hspec
  · rcases xs with ⟨pm, bio, msg, len, ⟨⟩⟩
    exact dtls13_write_msg_vthunk_spec bsslEnv bsslEnv_has_bioBwrite pm bio msg len m Q X hspec
  · rcases xs with ⟨pm, st, ⟨⟩⟩; exact tls13_on_complete_vthunk_spec bsslEnv pm st m Q X hspec
  · rcases xs with ⟨pm, st, ⟨⟩⟩; exact dtls13_on_complete_vthunk_spec bsslEnv pm st m Q X hspec
  · rcases xs with ⟨pm, st, bio, w, msg, len, ⟨⟩⟩
    exact send_handshake_flight_spec bsslEnv bsslEnv_has_sslVer bsslEnv_has_sslWrite
      bsslEnv_has_sslComp pm st bio w msg len m Q X hspec
  · rcases xs with ⟨md, ctx, ⟨⟩⟩; exact sha256_init_vthunk_spec bsslEnv md ctx m Q X hspec
  · rcases xs with ⟨md, ctx, ⟨⟩⟩; exact sha384_init_vthunk_spec bsslEnv md ctx m Q X hspec
  · rcases xs with ⟨md, ctx, inp, len, ⟨⟩⟩
    exact sha256_update_vthunk_spec bsslEnv md ctx inp len m Q X hspec
  · rcases xs with ⟨md, ctx, inp, len, ⟨⟩⟩
    exact sha384_update_vthunk_spec bsslEnv md ctx inp len m Q X hspec
  · rcases xs with ⟨md, ctx, out, ⟨⟩⟩; exact sha256_final_vthunk_spec bsslEnv md ctx out m Q X hspec
  · rcases xs with ⟨md, ctx, out, ⟨⟩⟩; exact sha384_final_vthunk_spec bsslEnv md ctx out m Q X hspec
  · rcases xs with ⟨md, ctx, inp, len, out, ⟨⟩⟩
    exact evp_digest_spec bsslEnv bsslEnv_has_evpInit bsslEnv_has_evpUpdate bsslEnv_has_evpFinal
      md ctx inp len out m Q X hspec
  · rcases xs with ⟨a, c, sp, ⟨⟩⟩; exact aes_seal_vthunk_spec bsslEnv a c sp m Q X hspec
  · rcases xs with ⟨a, c, sp, ⟨⟩⟩; exact chacha_seal_vthunk_spec bsslEnv a c sp m Q X hspec
  · rcases xs with ⟨a, c, ⟨⟩⟩; exact aes_cleanup_vthunk_spec bsslEnv a c m Q X hspec
  · rcases xs with ⟨a, c, ⟨⟩⟩; exact chacha_cleanup_vthunk_spec bsslEnv a c m Q X hspec
  · rcases xs with ⟨a, c, sp, ⟨⟩⟩
    exact aead_seal_and_clean_spec bsslEnv bsslEnv_has_aeadSeal bsslEnv_has_aeadClean
      a c sp m Q X hspec
  · rcases xs with ⟨bio, cmd, larg, parg, ⟨⟩⟩
    rcases hspec with h1 | h2
    · exact memBio_ctrl1_vthunk_spec bsslEnv bio cmd larg parg m Q X h1
    · exact memBio_ctrl2_vthunk_spec bsslEnv bio cmd larg parg m Q X h2
  · rcases xs with ⟨bio, cmd, larg, parg, ⟨⟩⟩
    rcases hspec with h1 | h2
    · exact sinkBio_ctrl1_vthunk_spec bsslEnv bio cmd larg parg m Q X h1
    · exact sinkBio_ctrl2_vthunk_spec bsslEnv bio cmd larg parg m Q X h2
  · rcases xs with ⟨bio, msg, len, bias, failM, ⟨⟩⟩
    rcases hspec with hok | herr
    · exact bio_scoped_session_ok_spec bsslEnv bsslEnv_has_bioBwrite bsslEnv_has_bioCtrl1
        bsslEnv_has_bioCtrl2 bsslEnv_has_bioDtor bio msg len bias failM m Q X hok
    · exact bio_scoped_session_try_fail_spec bsslEnv bsslEnv_has_bioBwrite bsslEnv_has_bioDtor
        bio msg len bias failM m Q X herr
  · rcases xs with ⟨sub, mdT, ⟨⟩⟩
    exact run_evp_stage_spec bsslEnv (fun _ _ _ _ h => evpDigest_of_clean h) sub mdT m Q X hspec
  · rcases xs with ⟨sub, aeadT, ⟨⟩⟩
    exact run_aead_stage_spec bsslEnv (fun _ _ _ _ _ _ h => aeadSeal_of_stage h)
      sub aeadT m Q X hspec
  · rcases xs with ⟨sub, pm, bio, w, ⟨⟩⟩
    exact exec_flight_session_spec bsslEnv (fun _ _ _ _ h => sendFlight_of_clean h)
      bsslEnv_has_bioCtrl1 bsslEnv_has_bioCtrl2 bsslEnv_has_bioDtor sub pm bio w m Q X hspec
  · rcases xs with ⟨sub, mT, ct, ⟨⟩⟩
    exact run_ssl_bio_stage_spec bsslEnv (fun _ _ _ _ h => execFlight_of_tls13_direct h)
      (fun _ _ _ _ h => execFlight_of_dtls13_direct h) sub mT ct m Q X hspec
  · rcases xs with ⟨arena, mT, aT, dT, ⟨⟩⟩
    exact bssl_tls_checked_dispatch_spec bsslEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
      (fun _ _ _ _ h => h) arena mT aT dT m Q X hspec
  · rcases xs with ⟨p, ⟨⟩⟩; exact memBio_tag_id_vthunk_spec bsslEnv p m Q X hspec
  · rcases xs with ⟨p, ⟨⟩⟩; exact sinkBio_tag_id_vthunk_spec bsslEnv p m Q X hspec
  · rcases xs with ⟨p, out, len, ⟨⟩⟩; exact memBio_bread_vthunk_spec bsslEnv p out len m Q X hspec
  · rcases xs with ⟨p, out, len, ⟨⟩⟩; exact sinkBio_bread_vthunk_spec bsslEnv p out len m Q X hspec
/-- Arch-free verified `QbeUnit` for the 4-subsystem BoringSSL C++0 module. -/
def bsslDemoUnit : QbeUnit := ⟨bsslDemoMod_module, bsslEnv, bsslDemoMod_ok⟩
def bsslAbi (mTag aTag dTag : UInt64) : NativeAbi :=
  NativeAbi.ofArgs #[.scratchPtr 0, .imm mTag, .imm aTag, .imm dTag] #[bsslArenaBytes]
def bsslDom (mTag aTag dTag : UInt64) : NativeDom :=
  nativeArenaDom (bsslAbi mTag aTag dTag) maxNativeArenaBytes
def bsslExpectedForTags (mTag aTag dTag : UInt64) : BitVec 64 :=
  if mTag.toNat < 2 && aTag.toNat < 2 && dTag.toNat < 2 then
    bsslExpectedWord mTag.toBitVec aTag.toBitVec dTag.toBitVec
  else 0#64
def bsslPost (mTag aTag dTag : UInt64) : NativePost :=
  fun _ obs => obs.rc = bsslExpectedForTags mTag aTag dTag
theorem bsslDom_empty (mTag aTag dTag : UInt64) : bsslDom mTag aTag dTag #[] = true := by
  simp [bsslDom, nativeArenaDom, NativeAbi.guardDom, NativeAbi.wellFormed,
    NativeAbi.outsWellFormed, bsslAbi, NativeAbi.ofArgs, bsslArenaBytes, maxNativeArenaBytes]
/-- Parametric `QbeCallSpec` covering ALL `(mTag, aTag, dTag : UInt64)` (all 8 polymorphic
dispatch combinations + C-ABI boundary rejection) with zero architecture assumptions (`<= std3`). -/
theorem bssl_callSpec (mTag aTag dTag : UInt64) :
    QbeCallSpec bsslDemoUnit "bssl_tls_checked_dispatch"
      (bsslAbi mTag aTag dTag) (bsslDom mTag aTag dTag) (bsslPost mTag aTag dTag) := by
  refine ⟨bssl_tls_checked_dispatch_body, ?_, rfl, fun _ h => h, ?_⟩
  · simp [bsslDemoUnit, bsslDemoMod_module, bsslDemoMod_fns, bssl_tls_checked_dispatch,
      nativeSig, bsslAbi, NativeAbi.ofArgs]
  intro ins _ inBufs scrBufs _ hscr _ hnws m hm
  rcases hscr with ⟨hscrLen, hscrBytes⟩
  have hscrLen1 : scrBufs.length = 1 := by simpa [bsslAbi, NativeAbi.ofArgs] using hscrLen
  rcases scrBufs with _ | ⟨⟨arena, scrBs⟩, _ | _⟩
  · simp at hscrLen1
  · have hscrEq : scrBs = List.replicate bsslArenaBytes 0 := by
      simpa [bsslAbi, NativeAbi.ofArgs] using hscrBytes 0 (Nat.zero_lt_succ 0)
    subst hscrEq
    have hnw : arena.toNat + bsslArenaBytes < 2 ^ 64 := by
      simpa [List.length_replicate] using
        hnws (arena, List.replicate bsslArenaBytes 0) List.mem_cons_self
    have hm' : (Eq ((List.replicate bsslArenaBytes (0 : UInt8)).At arena) ⋆ arenaMem inBufs) m := by
      dsimp only [arenaMem] at hm
      rw [Std.ExtHashMap.sep_emp, sep_comm] at hm
      exact hm
    dsimp only [bsslAbi, NativeAbi.ofArgs, nativeArgs, evalNativeArg, List.toList_toArray,
      List.getD]
    refine bssl_tls_checked_dispatch_spec bsslEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
      (fun _ _ _ _ h => h) arena mTag.toBitVec aTag.toBitVec dTag.toBitVec m _ _ ?_
    by_cases hall : mTag.toNat < 2 ∧ aTag.toNat < 2 ∧ dTag.toNat < 2
    · rcases hall with ⟨hm2, ha2, hd2⟩
      refine Or.inr ⟨(BitVec.lt_def).mpr hm2, (BitVec.lt_def).mpr ha2, (BitVec.lt_def).mpr hd2,
        Nat.le_of_lt hnw, ⟨arenaMem inBufs, hm'⟩, fun _ => ⟨#[], ArenaReadsOuts.empty, ?_⟩⟩
      simp [bsslPost, bsslExpectedForTags, hm2, ha2, hd2]
    · have hge : 2 ≤ mTag.toNat ∨ 2 ≤ aTag.toNat ∨ 2 ≤ dTag.toNat := by omega
      have hcond : (mTag.toNat < 2 && aTag.toNat < 2 && dTag.toNat < 2) = false := by
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
      refine Or.inl ⟨hge, #[], ArenaReadsOuts.empty, ?_⟩
      simp [bsslPost, bsslExpectedForTags, hcond]
  · simp at hscrLen1
def bsslProc (mTag aTag dTag : UInt64) : NativeProc where
  unit := bsslDemoUnit
  fn := "bssl_tls_checked_dispatch"
  abi := bsslAbi mTag aTag dTag
  dom := bsslDom mTag aTag dTag
  post := bsslPost mTag aTag dTag
  spec := bssl_callSpec mTag aTag dTag
theorem bssl_tls13_callSpec : QbeCallSpec bsslDemoUnit "bssl_tls_checked_dispatch"
      (bsslAbi 0 0 0) (bsslDom 0 0 0) (fun _ obs => obs.rc = 0x000a01050070207a#64) :=
  bssl_callSpec 0 0 0
theorem bssl_dtls13_callSpec : QbeCallSpec bsslDemoUnit "bssl_tls_checked_dispatch"
      (bsslAbi 1 1 1) (bsslDom 1 1 1) (fun _ obs => obs.rc = 0x01140206007a6954#64) :=
  bssl_callSpec 1 1 1
theorem bssl_reject_callSpec : QbeCallSpec bsslDemoUnit "bssl_tls_checked_dispatch"
      (bsslAbi 2 0 0) (bsslDom 2 0 0) (fun _ obs => obs.rc = 0#64) :=
  bssl_callSpec 2 0 0
theorem bssl_interp_totality_and_consistency (mTag aTag dTag : UInt64) :
    (¬ QbeCallSpec bsslDemoUnit "bssl_tls_checked_dispatch"
        (bsslAbi mTag aTag dTag) (bsslDom mTag aTag dTag) (fun _ _ => False)) ∧
    ∃ obs, (bsslProc mTag aTag dTag).Returns #[] obs ∧
      obs.rc = bsslExpectedForTags mTag aTag dTag :=
  ⟨(nativeProc_consistent_closed (P := bsslProc mTag aTag dTag) rfl
      (bsslDom_empty mTag aTag dTag)).1,
   interpModule_exists_returns (P := bsslProc mTag aTag dTag) rfl
      (bsslDom_empty mTag aTag dTag)⟩

/-! ## 4. `Det/Reloc` Theorem B (`bsslDemoMod_opsDet`, `Module.relocCheck`, `detOutcome`) -/

set_option maxRecDepth 32768 in
theorem bsslDemoMod_opsDet : bsslDemoMod_module.opsDet = true := rfl
def bsslEvpRelocCfg : RelocCfg where
  regions := [⟨4, none⟩, ⟨4, none⟩, ⟨3, none⟩, ⟨3, none⟩]
theorem bsslEvpRelocCfg_fieldRangesScalar : bsslEvpRelocCfg.fieldRangesScalar = true := rfl
def sigEvpInit : RelocSig := ⟨[.ptr 0 .unbnd, .ptr 1 .unbnd], []⟩
def sigEvpUpdate : RelocSig := ⟨[.ptr 0 .unbnd, .ptr 1 .unbnd, .ptr 2 .unbnd, .scal .any], []⟩
def sigEvpFinal : RelocSig := ⟨[.ptr 0 .unbnd, .ptr 1 .unbnd, .ptr 3 .unbnd], []⟩
def sigEvpDigest : RelocSig :=
  ⟨[.optPtr 0 false, .ptr 1 .unbnd, .ptr 2 .unbnd, .scal .any, .ptr 3 .unbnd], [.scal .any]⟩
def bsslEvpRelocSigs : SigTable := [ ("bssl__Sha256Md__0__init__vthunk", sigEvpInit)
  , ("bssl__Sha384Md__0__init__vthunk", sigEvpInit)
  , ("bssl__Sha256Md__1__update__vthunk", sigEvpUpdate)
  , ("bssl__Sha384Md__1__update__vthunk", sigEvpUpdate)
  , ("bssl__Sha256Md__2__final_md__vthunk", sigEvpFinal)
  , ("bssl__Sha384Md__2__final_md__vthunk", sigEvpFinal)
  , ("bssl__evp_digest", sigEvpDigest) ]
def bsslEvpRelocMod : Module :=
  { fns := [ bssl__Sha256Md__0__init__vthunk, bssl__Sha384Md__0__init__vthunk
           , bssl__Sha256Md__1__update__vthunk, bssl__Sha384Md__1__update__vthunk
           , bssl__Sha256Md__2__final_md__vthunk, bssl__Sha384Md__2__final_md__vthunk
           , bssl__evp_digest ] }
set_option maxRecDepth 32768 in
theorem bsslEvpRelocMod_checked :
    bsslEvpRelocMod.relocCheck bsslEvpRelocCfg bsslEvpRelocSigs (fun _ => .empty) = true := rfl
theorem bssl_evp_digest_reloc_sound :
    FnRelocOK bsslEvpRelocCfg bsslEvpRelocMod bssl__evp_digest sigEvpDigest :=
  Module.relocCheck_sound bsslEvpRelocMod_checked (by simp [bsslEvpRelocMod]) rfl
theorem bssl_evp_digest_detOutcome_any_valid
    {ρ₁ ρ₂ : Placement} (hV₁ : ValidPlacement bsslEvpRelocCfg ρ₁)
    (hV₂ : ValidPlacement bsslEvpRelocCfg ρ₂)
    (hsz : ∀ r < bsslEvpRelocCfg.numRegions, ρ₁.size r = ρ₂.size r)
    (hfit : RelocMidFit bsslEvpRelocCfg ρ₁)
    {fuel : Nat} {args₁ args₂ : Tup Val bssl__evp_digest.as} {m₁ m₂ : Mem 64}
    {r₁ : Tup Val bssl__evp_digest.rs} {m₁' : Mem 64}
    (hargs : TupValRel bsslEvpRelocCfg ρ₁ ρ₂ sigEvpDigest.argKinds bssl__evp_digest.as args₁ args₂)
    (hm : MemRel bsslEvpRelocCfg ρ₁ ρ₂ m₁ m₂)
    (h1 : interpFn bsslEvpRelocMod fuel bssl__evp_digest args₁ m₁ = .ok r₁ m₁')
    (hno_ub : ∀ (ρ : Placement) (args : Tup Val bssl__evp_digest.as) (m : Mem 64),
      ValidPlacement bsslEvpRelocCfg ρ →
      (∀ r < bsslEvpRelocCfg.numRegions, ρ₁.size r = ρ.size r) →
      TupValRel bsslEvpRelocCfg ρ₁ ρ sigEvpDigest.argKinds bssl__evp_digest.as args₁ args →
      MemRel bsslEvpRelocCfg ρ₁ ρ m₁ m →
      interpFn bsslEvpRelocMod fuel bssl__evp_digest args m ≠ .ub) : ∃ r₂ m₂',
      interpFn bsslEvpRelocMod fuel bssl__evp_digest args₂ m₂ = .ok r₂ m₂' ∧
      detOutcome bsslEvpRelocMod bssl__evp_digest args₁ m₁ = (r₁, m₁') ∧
      detOutcome bsslEvpRelocMod bssl__evp_digest args₂ m₂ = (r₂, m₂') ∧ r₁.1 = r₂.1 ∧
      MemRel bsslEvpRelocCfg ρ₁ ρ₂ m₁' m₂' := by
  have hlock : FnRelocLockstep bsslEvpRelocCfg bsslEvpRelocMod bssl__evp_digest sigEvpDigest :=
    Module.relocCheck_lockstep bsslEvpRelocMod_checked (by simp [bsslEvpRelocMod]) rfl
  obtain ⟨r₂, m₂', h2, hd1, hd2, hret, hm'⟩ :=
    Fn.detOutcome_reloc_any_valid hlock hV₁ hV₂ hsz hfit bsslEvpRelocCfg_fieldRangesScalar
      rfl rfl hargs hm h1 hno_ub
  exact ⟨r₂, m₂', h2, hd1, hd2, hret.1.1, hm'⟩

/-! ## 5. 3-Way Parity: `FlatInterp` vs `FastInterp` (`Pack64` `131`) vs `PrintC` ASan/UBSan -/

private theorem memRefines_at0 (mem : ByteArray) (hsz : mem.size < USize.size) :
    MemRefines mem (mem.data.toList.At 0#64) := by
  have husz : USize.size ≤ 2 ^ 64 := USize.size_le
  have hlen : mem.data.toList.length = mem.size := Array.length_toList
  intro p b hget
  have hmem : p ∈ mem.data.toList.At 0#64 := by
    rw [ExtHashMap.get?_eq_getElem?] at hget
    exact (ExtHashMap.mem_iff_isSome_getElem?.mpr (by simp [hget]))
  obtain ⟨j, hj, rfl⟩ := (mem_At_iff mem.data.toList 0#64 p).mp hmem
  rw [get?_At_idx mem.data.toList 0#64 j (by omega) (by omega), List.getElem?_eq_getElem hj,
    Option.some.injEq] at hget
  have hp : (0#64 + BitVec.ofNat 64 j).toNat = j := by
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64)]
  refine ⟨by rw [hp]; omega, ?_⟩
  have heq : mem[(0#64 + BitVec.ofNat 64 j).toNat]'(by rw [hp]; omega) =
      mem.data.toList[j]'hj := by simp only [hp]; rfl
  exact heq.trans hget
private def countOpcodeByte (pp : PackedProg) (op : UInt8) : Nat := Id.run do
  let n := pp.words.size / 8
  let mut cnt := 0
  for i in [:n] do if pp.words[i * 8]! == op then cnt := cnt + 1
  return cnt
private def runFlatDispatch (mT aT dT : UInt64) (fuel : Nat := 50000) :
    Option (UInt64 × ByteArray) :=
  let baseOff : Nat := 64
  let totalSz := baseOff + bsslArenaBytes
  let m0 : Mem 64 := (List.replicate totalSz (0 : UInt8)).At 0#64
  match interpModule bsslDemoMod_module fuel "bssl_tls_checked_dispatch"
      [i64, i64, i64, i64] [i64]
      (BitVec.ofNat 64 baseOff, mT.toBitVec, aT.toBitVec, dT.toBitVec, ()) m0 with
  | .ok (retBv, ()) mOut =>
    let outArr : Array UInt8 := (List.range totalSz).toArray.map fun i =>
      (mOut.get? (BitVec.ofNat 64 i)).getD 0
    some (retBv.toNat.toUInt64, ByteArray.mk outArr)
  | _ => none
private def runFastDispatch (mT aT dT : UInt64) (fuel : Nat := 50000) :
    Option (UInt64 × ByteArray × Nat) :=
  match FastInterp.compile bsslDemoMod_module with
  | .error _ => none
  | .ok P0 =>
    let Pf := FastInterp.fuse (FastInterp.slotAlloc P0)
    let pp := packProg Pf
    let op131Cnt := countOpcodeByte pp callTableOpcode
    let args : List UInt64 := [64, mT, aT, dT]
    let mem0 := ByteArray.mk (Array.replicate (64 + bsslArenaBytes) 0)
    if hwf : Pf.wf = true then
      if hcl : progClosed Pf = true then
        if hchk : checkPacked Pf pp = true then
          if hmem : mem0.size < USize.size then
            match hfind : Pf.findFn "bssl_tls_checked_dispatch" with
            | none => none
            | some idx => match hfn : Pf.fns[idx]? with
              | none => none
              | some fn => if hargs : args.length ≤ fn.arity.toNat then
                  let m0 := mem0.data.toList.At 0#64
                  let a0 := AVM.init Pf "bssl_tls_checked_dispatch" args m0
                  match hrun : AVM.run Pf fuel a0 with
                  | .done [retVal] _ =>
                    have hcl' : Pf.closed = true := (progClosed_eq_closed Pf).symm.trans hcl
                    have hrel : StateRel Pf a0 (initVMState fn args mem0) :=
                      stateRel_of_init hwf hcl' hfind hfn hargs hmem (memRefines_at0 mem0 hmem)
                    have hs : VM.SafeHalts Pf (initVMState fn args mem0) :=
                      (vm_refines hwf hrel hrun).choose
                    let s0 := initVMState fn args mem0
                    let (rsPack, memPack) :=
                      runPackedSafe Pf pp hchk s0.pc s0.lo s0.hi s0.mem s0.stk s0.retCount hs
                    let (rsVm, memVm) :=
                      VM.runSafe Pf s0.pc s0.lo s0.hi s0.mem s0.stk s0.retCount hs
                    if rsPack == [retVal] && rsVm == [retVal] && memPack == memVm then
                      some (retVal, memPack, op131Cnt)
                    else none
                  | _ => none
                else none
          else none
        else none
      else none
    else none
private def bsslParityVectors : List (UInt64 × UInt64 × UInt64 × UInt64) :=
  [ (0, 0, 0, 0x000a01050070207a)
  , (1, 1, 1, 0x01140206007a6954)
  , (0, 1, 1, 0x010a010500706954)
  , (1, 0, 0, 0x00140206007a207a)
  , (2, 0, 0, 0) ]
private def testBsslFlatAndFastParity : Bool := bsslParityVectors.all fun (mT, aT, dT, want) =>
    match runFlatDispatch mT aT dT, runFastDispatch mT aT dT with
    | some (rFlat, mFlat), some (rFast, mFast, op131Cnt) =>
      rFlat == want && rFast == want && mFlat == mFast && op131Cnt >= 10
    | _, _ => false
/-- info: true -/
#guard_msgs in #eval testBsslFlatAndFastParity
private def strHas (hay needle : String) : Bool := (hay.splitOn needle).length >= 2
#eval show IO Unit from do
  let cSrc ← match PrintC.ppTModule bsslDemoMod_module, PrintC.ppTHeader bsslDemoMod_module with
    | .ok c, .ok h => do
      if !strHas c "TQBE_C_UB(\"callTable out of bounds\")" ||
         !strHas h "bssl_tls_checked_dispatch" then
        throw <| IO.userError "PrintC missing callTable guard or entry prototype"
      pure c
    | .error e, _ => throw <| IO.userError s!"PrintC.ppTModule failed: {e}"
    | _, .error e => throw <| IO.userError s!"PrintC.ppTHeader failed: {e}"
  let harness := cSrc ++ "
#include <stdio.h>
#include <string.h>
int main(void) {
  static const uint64_t cases[5][4] = {
    {0, 0, 0, 0x000a01050070207aULL},
    {1, 1, 1, 0x01140206007a6954ULL},
    {0, 1, 1, 0x010a010500706954ULL},
    {1, 0, 0, 0x00140206007a207aULL},
    {2, 0, 0, 0ULL}
  };
  for (int i = 0; i < 5; ++i) {
    uint8_t arena[336];
    memset(arena, 0, sizeof(arena));
    uint64_t r = bssl_tls_checked_dispatch((uint64_t)(uintptr_t)arena,
      cases[i][0], cases[i][1], cases[i][2]);
    if (r != cases[i][3]) {
      fprintf(stderr, \"case %d mismatch: got 0x%llx want 0x%llx\\n\",
        i, (unsigned long long)r, (unsigned long long)cases[i][3]);
      return 1;
    }
  }
  return 0;
}
"
  IO.FS.withTempDir fun dir => do
    let cPath := dir / "bssl_demo_printc.c"
    let binPath := dir / "bssl_demo_printc.bin"
    IO.FS.writeFile cPath harness
    let sanFlags := #[
      "-std=c99", "-O2", "-Wall", "-Werror", "-ILeanQbe/T/Runtime",
      "-fsanitize=address,undefined", "-fno-sanitize-recover=all",
      cPath.toString, "-o", binPath.toString
    ]
    let mut linked := false
    for cc in ["clang", "gcc"] do
      if !linked then
        let comp ← IO.Process.output { cmd := cc, args := sanFlags }
        if comp.exitCode == 0 then linked := true
    if !linked then
      let compGcc ← IO.Process.output { cmd := "gcc", args := sanFlags }
      throw <| IO.userError s!"PrintC C99 ASan+UBSan compile failed:\n{compGcc.stderr}"
    let runOut ← IO.Process.output { cmd := binPath.toString, args := #[] }
    if runOut.exitCode != 0 then
      throw <| IO.userError s!"PrintC sanitized binary failed:\n{runOut.stderr}"

/-! ## 6. Strict `<= std3` Axiom Audit & Public Headline Witness -/

public theorem co3_boringssl_core_suite_std3 : True := by
  have _ := @bsslDemoMod_ok
  have _ := @bssl_callSpec
  have _ := @bssl_tls13_callSpec
  have _ := @bssl_dtls13_callSpec
  have _ := @bssl_reject_callSpec
  have _ := @bssl_interp_totality_and_consistency
  have _ := @bssl_evp_digest_reloc_sound
  have _ := @bssl_evp_digest_detOutcome_any_valid
  exact trivial
#assert_std3 bsslDemoMod_checkAcyclic
#assert_std3 bsslDemoMod_fns_wf
#assert_std3 evp_digest_spec
#assert_std3 aead_seal_and_clean_spec
#assert_std3 bio_scoped_session_ok_spec
#assert_std3 bio_scoped_session_try_fail_spec
#assert_std3 send_handshake_flight_spec
#assert_std3 exec_flight_session_spec
#assert_std3 bssl_tls_checked_dispatch_spec
#assert_std3 bsslEnv_hasUniform_evpInit
#assert_std3 bsslEnv_hasUniform_evpUpdate
#assert_std3 bsslEnv_hasUniform_evpFinal
#assert_std3 bsslDemoMod_ok
#assert_std3 bssl_callSpec
#assert_std3 bssl_tls13_callSpec
#assert_std3 bssl_dtls13_callSpec
#assert_std3 bssl_reject_callSpec
#assert_std3 bssl_interp_totality_and_consistency
#assert_std3 bsslDemoMod_opsDet
#assert_std3 bsslEvpRelocMod_checked
#assert_std3 bssl_evp_digest_reloc_sound
#assert_std3 bssl_evp_digest_detOutcome_any_valid
#assert_std3 co3_boringssl_core_suite_std3
end LeanQbeTest.T.BoringSslDispatchDemoTest
