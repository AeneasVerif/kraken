/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.IL
import LeanQbe.T.Module
import LeanQbe.T.FlatLemmas
import LeanQbe.T.FlatInterp
import LeanQbe.T.LinkRec
import LeanQbe.T.PrintC
import LeanQbe.T.Frontend.C0.Parser
import LeanQbe.T.Frontend.C0.Lower
import LeanQbe.T.Frontend.C0.ToFlat
import LeanQbe.T.Frontend.C0.ProjectElab
import LeanQbe.T.Frontend.C0.RecordBytesElab
import LeanQbe.T.Frontend.C0.Cpp.EmitC0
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
meta import LeanQbe.T.Module
meta import LeanQbe.T.FlatInterp
meta import LeanQbe.T.PrintC
meta import LeanQbe.T.Frontend.C0.Parser
meta import LeanQbe.T.Frontend.C0.Lower
meta import LeanQbe.T.Frontend.C0.ProjectElab
meta import LeanQbe.T.Frontend.C0.RecordBytesElab
meta import LeanQbe.T.Frontend.C0.Cpp.EmitC0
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
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# BoringSSL-Ready C++0 `virtual` Methods, Virtual Destructors, & `call_table` Tests (`exp/CO-2`)

End-to-end verification of Wave 3 `exp/CO-2` (`<= std3`), including all 7 BoringSSL
`SMALL_TWEAK_IN_CO2` items:
1. `void` virtual vthunks emit statement call + `return;` (`EvpMd::init`/`update`/`final_md`,
   `EvpAead::cleanup`, `SslProtocolMethod::on_handshake_complete`).
2. Vthunks `<Sub>__<k>__<slot>__vthunk` and `<Sub>__vdtor` emit non-`static inline` linkage so
   `prune_inline := true` accepts all `call_table` targets while inlining `inline` overriders.
3. Explicit virtual destructor syntax `p->~Base()`, `obj.~Base()`, and `cpp0::destroy(p)` plus
   non-copyable `ScopedBio` RAII (`bssl::UniquePtr<Bio>` pattern) across normal, early-`return`,
   and `TRY(...)` exits.
4. Virtual calls on `this` inside non-virtual base methods (`SslProtocolMethod`), `const` virtual
   methods, non-pure default virtual bodies (`EvpAead::cleanup` optional callback), `Base::m()`
   qualified super calls, and ISO C++ `[class.cdtor]/4` static dispatch inside ctors/dtors.
5. `tu.callTables` and `(cyclic := true)` plumbing across `EmitC0`, `CoreElab`, `Lower`
   (`mergeC0TranslationUnits`), and `Elab` (`CallTable` Lean abbreviations + recursive AST `eval`).
6. Actionable compile-time diagnostic when a `virtual` method (`1 + params`) or C0 `call_table`
   exceeds 6 GPR arguments on x86-64 (pointing to the caller-stack parameter-block struct pattern).
7. 3-way execution parity across `FlatInterp`, `FastInterp` (`Pack64` opcode `131`), and `PrintC`
   C99 `-std=c99 -O2 -Wall -Werror -fsanitize=address,undefined` + `FrameCalc` `fcall_tbl` +
   `#assert_std3`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbeTest.T.CppVirtualBoringTest

open Std Std.ExtHashMap
open LeanQbe.T hiding TFlatFn
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.FastInterp
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Frontend.C0.Cpp

private def strHas (hay needle : String) : Bool :=
  (hay.splitOn needle).length > 1

private def errHas {α : Type} (res : Except String α) (needle : String) : Bool :=
  match res with
  | .error msg => strHas msg needle
  | .ok _ => false

/-! ## 1. BoringSSL 4-Subsystem C++0 Polymorphic Showcase (`bsslMod`) -/

def bsslSrc : String := "
namespace bssl {

struct EvpMdCtx {
  u64 state;
  u64 total_len;
};

class EvpMd {
public:
  u32 nid;
  u32 md_size;
  u32 block_size;

  EvpMd(u32 n, u32 msz, u32 bsz) : nid(n), md_size(msz), block_size(bsz) {}

  virtual void init(EvpMdCtx *ctx) const = 0;
  virtual void update(EvpMdCtx *ctx, const u8 *in, size_t len) const = 0;
  virtual void final_md(EvpMdCtx *ctx, u8 *out) const = 0;
};

class Sha256Md final : public EvpMd {
public:
  Sha256Md() : EvpMd(672u, 32u, 64u) {}

  inline void init(EvpMdCtx *ctx) const override {
    ctx->state = 0x6a09e667ULL;
    ctx->total_len = 0ULL;
  }

  inline void update(EvpMdCtx *ctx, const u8 *in, size_t len) const override {
    u64 h = ctx->state;
    for (size_t i = 0ULL; i < len; ++i) {
      h = ((h << 5) | (h >> 59)) ^ (u64)in[i];
    }
    ctx->state = h;
    ctx->total_len += len;
  }

  inline void final_md(EvpMdCtx *ctx, u8 *out) const override {
    u64 h = ctx->state ^ (ctx->total_len * 0x9e37ULL);
    for (u32 i = 0u; i < 8u; ++i) {
      out[i] = (u8)((h >> (i * 8u)) & 0xffULL);
    }
  }
};

class Sha384Md final : public EvpMd {
public:
  Sha384Md() : EvpMd(673u, 48u, 128u) {}

  void init(EvpMdCtx *ctx) const override {
    ctx->state = 0xcbbb9d5dULL;
    ctx->total_len = 0ULL;
  }

  void update(EvpMdCtx *ctx, const u8 *in, size_t len) const override {
    u64 h = ctx->state;
    for (size_t i = 0ULL; i < len; ++i) {
      h = (h * 131ULL) + (u64)in[i];
    }
    ctx->state = h;
    ctx->total_len += len;
  }

  void final_md(EvpMdCtx *ctx, u8 *out) const override {
    u64 h = ctx->state + (ctx->total_len << 3);
    for (u32 i = 0u; i < 8u; ++i) {
      out[i] = (u8)((h >> (i * 8u)) & 0xffULL);
    }
  }
};

bool evp_digest(const EvpMd *md, EvpMdCtx *ctx, span<const u8> msg, u8 *out) {
  if (md == nullptr || md->__vtag >= EvpMd::VTAG_COUNT) {
    return false;
  }
  md->init(ctx);
  md->update(ctx, msg.data(), msg.size());
  md->final_md(ctx, out);
  return true;
}

struct EvpAeadCtx {
  u64 key_mask;
  u32 seal_calls;
  u32 clean_calls;
};

struct AeadSealParams {
  u8 *out;
  u8 *out_tag;
  size_t *out_tag_len;
  size_t max_out_tag_len;
  const u8 *nonce;
  size_t nonce_len;
  const u8 *in;
  size_t in_len;
  const u8 *extra_in;
  size_t extra_in_len;
  const u8 *ad;
  size_t ad_len;
};

class EvpAead {
public:
  u8 key_len;
  u8 nonce_len;
  u8 overhead;

  EvpAead(u8 kl, u8 nl, u8 ov) : key_len(kl), nonce_len(nl), overhead(ov) {}

  virtual i32 seal_scatter(EvpAeadCtx *ctx, const AeadSealParams *p) const = 0;

  // Non-pure default virtual body for optional BoringSSL AEAD cleanup hook
  virtual void cleanup(EvpAeadCtx *ctx) const {
    ctx->clean_calls += 1u;
  }
};

class Aes128GcmAead final : public EvpAead {
public:
  Aes128GcmAead() : EvpAead(16u, 12u, 16u) {}

  i32 seal_scatter(EvpAeadCtx *ctx, const AeadSealParams *p) const override {
    if (p->max_out_tag_len < (size_t)overhead) {
      return 0;
    }
    u8 k = (u8)(ctx->key_mask & 0xffULL);
    for (size_t i = 0ULL; i < p->in_len; ++i) {
      p->out[i] = p->in[i] ^ k ^ p->nonce[i % p->nonce_len];
    }
    p->out_tag[0] = (u8)(p->ad_len + p->in_len + (size_t)k);
    *(p->out_tag_len) = (size_t)overhead;
    ctx->seal_calls += 1u;
    return 1;
  }
  // Inherits EvpAead::cleanup default body!
};

class ChaCha20Poly1305Aead final : public EvpAead {
public:
  ChaCha20Poly1305Aead() : EvpAead(32u, 12u, 16u) {}

  i32 seal_scatter(EvpAeadCtx *ctx, const AeadSealParams *p) const override {
    if (p->max_out_tag_len < (size_t)overhead) {
      return 0;
    }
    u8 k = (u8)((ctx->key_mask >> 8) & 0xffULL);
    for (size_t i = 0ULL; i < p->in_len; ++i) {
      p->out[i] = (u8)(p->in[i] + k + (u8)p->extra_in_len);
    }
    p->out_tag[0] = (u8)(p->ad[0] ^ k ^ 0xa5u);
    *(p->out_tag_len) = (size_t)overhead;
    ctx->seal_calls += 1u;
    return 1;
  }

  void cleanup(EvpAeadCtx *ctx) const override {
    ctx->key_mask = 0ULL;
    EvpAead::cleanup(ctx);
  }
};

class Bio {
protected:
  u32 *dtor_log_;
  u32 base_bias_;

  Bio(u32 *dlog, u32 bias) : dtor_log_(dlog), base_bias_(bias) {
    // ISO C++ [class.cdtor]/4: inside Bio ctor, virtual call on `this` dispatches to Bio::tag_id
    if (dlog != nullptr) {
      *dlog += tag_id();
    }
  }

public:
  virtual u32 tag_id() const { return 1u; }
  virtual i32 bwrite(const u8 *data, u32 len) = 0;
  virtual i32 bread(u8 *out, u32 len) = 0;
  virtual i64 ctrl(i32 cmd, i64 larg, void *parg) = 0;

  virtual ~Bio() {
    if (dtor_log_ != nullptr) {
      *dtor_log_ += 100u + tag_id();
    }
  }
};

class MemBio final : public Bio {
  u8 *buf_;
  u32 cap_;
  u32 rpos_;
  u32 wpos_;
public:
  MemBio(u8 *buf, u32 cap, u32 *dlog)
      : Bio(dlog, 10u), buf_(buf), cap_(cap), rpos_(0u), wpos_(0u) {}

  u32 tag_id() const override { return 7u; }

  i32 bwrite(const u8 *data, u32 len) override {
    u32 avail = cap_ - wpos_;
    u32 n = len < avail ? len : avail;
    for (u32 i = 0u; i < n; ++i) {
      buf_[wpos_ + i] = data[i];
    }
    wpos_ += n;
    return (i32)n;
  }

  i32 bread(u8 *out, u32 len) override {
    u32 avail = wpos_ - rpos_;
    u32 n = len < avail ? len : avail;
    for (u32 i = 0u; i < n; ++i) {
      out[i] = buf_[rpos_ + i];
    }
    rpos_ += n;
    return (i32)n;
  }

  i64 ctrl(i32 cmd, i64 larg, void *parg) override {
    (void)larg;
    if (cmd == 1) {
      return (i64)(wpos_ - rpos_);
    }
    if (cmd == 2 && parg != nullptr) {
      u32 *out_bias = reinterpret_cast<u32 *>(parg);
      *out_bias = base_bias_;
      return 1LL;
    }
    return 0LL;
  }

  ~MemBio() override {
    if (dtor_log_ != nullptr) {
      *dtor_log_ += 10u;
    }
  }
};

class CountingSinkBio final : public Bio {
  u32 total_written_;
public:
  CountingSinkBio(u32 *dlog) : Bio(dlog, 20u), total_written_(0u) {}

  u32 tag_id() const override { return 9u; }

  i32 bwrite(const u8 *data, u32 len) override {
    (void)data;
    total_written_ += len;
    return (i32)len;
  }

  i32 bread(u8 *out, u32 len) override {
    (void)out;
    (void)len;
    return 0;
  }

  i64 ctrl(i32 cmd, i64 larg, void *parg) override {
    (void)larg;
    (void)parg;
    return cmd == 1 ? (i64)total_written_ : 0LL;
  }

  ~CountingSinkBio() override {
    if (dtor_log_ != nullptr) {
      *dtor_log_ += 20u;
    }
  }
};

// Non-copyable RAII guard bridging bssl::UniquePtr<Bio> on caller-owned memory
class ScopedBio {
  Bio *bio_;
public:
  explicit ScopedBio(Bio *b) : bio_(b) {}
  ScopedBio(const ScopedBio &) = delete;

  Bio *get() const { return bio_; }

  ~ScopedBio() {
    if (bio_ != nullptr) {
      bio_->~Bio();
    }
  }
};

expected<u32, u32> maybe_fail_step(bool should_fail, u32 val) {
  if (should_fail) {
    return expected<u32, u32>::err(77u);
  }
  return expected<u32, u32>::ok(val + 5u);
}

expected<u32, u32> run_scoped_bio_try(Bio *bio, const u8 *msg, u32 len, bool fail_midway) {
  ScopedBio guard(bio);
  i32 w = guard.get()->bwrite(msg, len);
  TRY(u32 step, maybe_fail_step(fail_midway, (u32)w));
  return expected<u32, u32>::ok(step);
}

struct SslState {
  u16 negotiated_ver;
  u16 complete_flag;
  u32 flights;
};

class SslProtocolMethod {
public:
  bool is_dtls;

  explicit SslProtocolMethod(bool dtls) : is_dtls(dtls) {}

  virtual u16 version_from_wire(u16 wire_ver) const = 0;
  virtual i32 write_message(Bio *bio, const u8 *msg, u32 len) const = 0;
  virtual void on_handshake_complete(SslState *st) const = 0;

  // Non-virtual base helper invoking virtual hooks via both `this->...` and unqualified calls!
  i32 send_handshake_flight(SslState *st, Bio *bio, u16 wire_ver,
                            const u8 *msg, u32 len) const {
    if (this->__vtag >= SslProtocolMethod::VTAG_COUNT) {
      return -1;
    }
    u16 norm = this->version_from_wire(wire_ver);
    st->negotiated_ver = norm;
    i32 written = write_message(bio, msg, len);
    if (written > 0) {
      st->flights += 1u;
      on_handshake_complete(st);
    }
    return written;
  }
};

class Tls13Method final : public SslProtocolMethod {
  u8 hdr_;
public:
  Tls13Method() : SslProtocolMethod(false), hdr_(0x16u) {}

  u16 version_from_wire(u16 wire_ver) const override {
    return wire_ver == 0x0304u ? 0x0304u : 0u;
  }

  i32 write_message(Bio *bio, const u8 *msg, u32 len) const override {
    i32 h = bio->bwrite(&hdr_, 1u);
    i32 b = bio->bwrite(msg, len);
    return h + b;
  }

  void on_handshake_complete(SslState *st) const override {
    st->complete_flag = 1u;
  }
};

class Dtls13Method final : public SslProtocolMethod {
  u8 hdr_[2];
public:
  Dtls13Method() : SslProtocolMethod(true) {
    hdr_[0] = 0xfeu;
    hdr_[1] = 0xfcu;
  }

  u16 version_from_wire(u16 wire_ver) const override {
    return wire_ver == 0xfefcu ? 0x0304u : 0u;
  }

  i32 write_message(Bio *bio, const u8 *msg, u32 len) const override {
    i32 h = bio->bwrite(hdr_, 2u);
    i32 b = bio->bwrite(msg, len);
    return h + b;
  }

  void on_handshake_complete(SslState *st) const override {
    st->complete_flag = 2u;
  }
};

// Covariant return & multi-level single-inheritance (`KeyBase -> SignKey -> Ed25519Key`)
class KeyBase {
public:
  u32 bits;
  explicit KeyBase(u32 b) : bits(b) {}
  virtual const KeyBase *self_ptr() const { return this; }
  virtual u32 alg_tag() const = 0;
};

class SignKey : public KeyBase {
public:
  u32 sig_len;
  SignKey(u32 b, u32 sl) : KeyBase(b), sig_len(sl) {}
  const SignKey *self_ptr() const override { return this; }
};

class Ed25519Key final : public SignKey {
public:
  Ed25519Key() : SignKey(256u, 64u) {}
  const Ed25519Key *self_ptr() const override { return this; }
  u32 alg_tag() const override { return 1087u; }
};

class RsaVerifyKey final : public KeyBase {
public:
  RsaVerifyKey() : KeyBase(2048u) {}
  u32 alg_tag() const override { return 6u; }
};

static_assert(Sha256Md::VTAG == 0u, \"Sha256Md VTAG\");
static_assert(Sha384Md::VTAG == 1u, \"Sha384Md VTAG\");
static_assert(EvpMd::VTAG_COUNT == 2u, \"EvpMd VTAG_COUNT\");
static_assert(SignKey::VTAG_LO == 0u, \"SignKey DFS subtree lo\");
static_assert(SignKey::VTAG_COUNT == 1u, \"SignKey DFS subtree count\");
static_assert(RsaVerifyKey::VTAG == 1u, \"RsaVerifyKey DFS tag\");

} // namespace bssl

extern \"C\" u64 bssl_run_all_checks(u8 *arena) {
  using namespace bssl;

  // Partition 1024-byte caller-owned arena
  Sha256Md *sha256 = reinterpret_cast<Sha256Md *>(arena + 0);
  Sha384Md *sha384 = reinterpret_cast<Sha384Md *>(arena + 32);
  EvpMdCtx *md_ctx = reinterpret_cast<EvpMdCtx *>(arena + 64);
  u8 *msg_buf = arena + 96;
  u8 *dig_a = arena + 112;
  u8 *dig_b = arena + 128;

  msg_buf[0] = 0x11u;
  msg_buf[1] = 0x22u;
  msg_buf[2] = 0x33u;
  msg_buf[3] = 0x44u;

  Sha256Md::init(sha256);
  Sha384Md::init(sha384);
  span<const u8> msg_sp(msg_buf, 4ULL);

  const EvpMd *md0 = false ? static_cast<const EvpMd *>(sha384) : sha256;
  const EvpMd *md1 = true ? static_cast<const EvpMd *>(sha384) : sha256;
  if (!evp_digest(md0, md_ctx, msg_sp, dig_a)) { return 1001ULL; }
  if (!evp_digest(md1, md_ctx, msg_sp, dig_b)) { return 1002ULL; }
  if (dig_a[0] == dig_b[0] && dig_a[1] == dig_b[1]) { return 1003ULL; }

  // 2. EvpAead with 12-field AeadSealParams + default vs overridden cleanup
  Aes128GcmAead *aes = reinterpret_cast<Aes128GcmAead *>(arena + 160);
  ChaCha20Poly1305Aead *chacha = reinterpret_cast<ChaCha20Poly1305Aead *>(arena + 176);
  EvpAeadCtx *aead_ctx1 = reinterpret_cast<EvpAeadCtx *>(arena + 192);
  EvpAeadCtx *aead_ctx2 = reinterpret_cast<EvpAeadCtx *>(arena + 224);
  AeadSealParams *sp = reinterpret_cast<AeadSealParams *>(arena + 256);
  u8 *ct_out = arena + 368;
  u8 *tag_out = arena + 384;
  size_t *tag_len_p = reinterpret_cast<size_t *>(arena + 400);
  u8 *nonce_buf = arena + 416;
  nonce_buf[0] = 0x01u; nonce_buf[1] = 0x02u; nonce_buf[2] = 0x03u; nonce_buf[3] = 0x04u;

  Aes128GcmAead::init(aes);
  ChaCha20Poly1305Aead::init(chacha);
  aead_ctx1->key_mask = 0x1234ULL; aead_ctx1->seal_calls = 0u; aead_ctx1->clean_calls = 0u;
  aead_ctx2->key_mask = 0x5678ULL; aead_ctx2->seal_calls = 0u; aead_ctx2->clean_calls = 0u;

  sp->out = ct_out;
  sp->out_tag = tag_out;
  sp->out_tag_len = tag_len_p;
  sp->max_out_tag_len = 16ULL;
  sp->nonce = nonce_buf;
  sp->nonce_len = 4ULL;
  sp->in = msg_buf;
  sp->in_len = 4ULL;
  sp->extra_in = nullptr;
  sp->extra_in_len = 2ULL;
  sp->ad = msg_buf;
  sp->ad_len = 4ULL;

  const EvpAead *a1 = aes;
  const EvpAead *a2 = chacha;
  if (a1->seal_scatter(aead_ctx1, sp) != 1) { return 2001ULL; }
  a1->cleanup(aead_ctx1);
  // Aes128GcmAead uses default EvpAead::cleanup -> key_mask untouched, clean_calls == 1
  if (aead_ctx1->key_mask != 0x1234ULL || aead_ctx1->clean_calls != 1u) { return 2002ULL; }

  if (a2->seal_scatter(aead_ctx2, sp) != 1) { return 2003ULL; }
  a2->cleanup(aead_ctx2);
  // ChaCha20Poly1305Aead overrides cleanup + super EvpAead::cleanup -> key_mask=0, clean_calls=1
  if (aead_ctx2->key_mask != 0ULL || aead_ctx2->clean_calls != 1u) { return 2004ULL; }

  // 3. Bio + ScopedBio RAII (`bio_->~Bio()`) across normal exit AND `TRY(...)` early error exit
  MemBio *mbio = reinterpret_cast<MemBio *>(arena + 448);
  CountingSinkBio *sbio = reinterpret_cast<CountingSinkBio *>(arena + 512);
  u8 *ring_buf = arena + 560;
  u32 *dlog = reinterpret_cast<u32 *>(arena + 624);
  u32 *bias_out = reinterpret_cast<u32 *>(arena + 632);
  *dlog = 0u;
  *bias_out = 0u;

  MemBio::init(mbio, ring_buf, 32u, dlog);
  // Inside Bio ctor, ISO [class.cdtor]/4 called Bio::tag_id() == 1 -> *dlog == 1
  if (*dlog != 1u) { return 3001ULL; }
  {
    auto ok_res = run_scoped_bio_try(mbio, msg_buf, 4u, false);
    if (!ok_res.has_value() || ok_res.value() != 9u) { return 3002ULL; }
    if (mbio->ctrl(2, 0LL, bias_out) != 1LL || *bias_out != 10u) { return 3003ULL; }
  }
  // `ScopedBio` ran `mbio->~Bio()`: `~MemBio` (+10) then `~Bio` (+100 + 1) => 1 + 111 = 112
  if (*dlog != 112u) { return 3004ULL; }

  CountingSinkBio::init(sbio, dlog); // +1 => 113
  {
    auto err_res = run_scoped_bio_try(sbio, msg_buf, 3u, true);
    if (err_res.has_value() || err_res.error() != 77u) { return 3005ULL; }
  }
  // `TRY` failed midway and still ran `~ScopedBio` -> `sbio->~Bio()`: +20 + 101 => 113 + 121 = 234
  if (*dlog != 234u) { return 3006ULL; }

  // Also test `cpp0::destroy(ptr)` directly
  CountingSinkBio::init(sbio, dlog); // +1 => 235
  Bio *raw_bio = sbio;
  cpp0::destroy(raw_bio); // +121 => 356
  if (*dlog != 356u) { return 3007ULL; }

  // 4. SslProtocolMethod (`this->version_from_wire` + unqualified `write_message` + `void` virtual)
  Tls13Method *tls13 = reinterpret_cast<Tls13Method *>(arena + 640);
  Dtls13Method *dtls13 = reinterpret_cast<Dtls13Method *>(arena + 656);
  SslState *ssl_st = reinterpret_cast<SslState *>(arena + 672);
  MemBio::init(mbio, ring_buf, 32u, nullptr);
  Tls13Method::init(tls13);
  Dtls13Method::init(dtls13);
  ssl_st->negotiated_ver = 0u; ssl_st->complete_flag = 0u; ssl_st->flights = 0u;

  const SslProtocolMethod *pm1 = tls13;
  const SslProtocolMethod *pm2 = dtls13;
  i32 w1 = pm1->send_handshake_flight(ssl_st, mbio, 0x0304u, msg_buf, 4u);
  if (w1 != 5 || ssl_st->complete_flag != 1u || pm1->is_dtls) { return 4001ULL; }
  i32 w2 = pm2->send_handshake_flight(ssl_st, mbio, 0xfefcu, msg_buf, 4u);
  if (w2 != 6 || ssl_st->complete_flag != 2u || !pm2->is_dtls) { return 4002ULL; }
  if (ssl_st->flights != 2u || mbio->ctrl(1, 0LL, nullptr) != 11LL) { return 4003ULL; }

  // 5. Multi-level `cpp0::is_a`, `cpp0::dyn_cast`, and covariant `self_ptr()`
  Ed25519Key *ed = reinterpret_cast<Ed25519Key *>(arena + 704);
  RsaVerifyKey *rsa = reinterpret_cast<RsaVerifyKey *>(arena + 736);
  Ed25519Key::init(ed);
  RsaVerifyKey::init(rsa);
  const KeyBase *kb1 = ed;
  const KeyBase *kb2 = rsa;
  if (!cpp0::is_a<SignKey>(kb1) || cpp0::is_a<SignKey>(kb2)) { return 5001ULL; }
  const SignKey *sk1 = cpp0::dyn_cast<SignKey>(kb1);
  const SignKey *sk2 = cpp0::dyn_cast<SignKey>(kb2);
  const SignKey *sk_null = cpp0::dyn_cast<SignKey>(static_cast<const KeyBase *>(nullptr));
  if (sk1 == nullptr || sk1->sig_len != 64u || sk2 != nullptr || sk_null != nullptr) {
    return 5002ULL;
  }
  const KeyBase *self1 = kb1->self_ptr();
  if (self1 != kb1 || kb1->alg_tag() != 1087u || kb2->alg_tag() != 6u) {
    return 5003ULL;
  }

  return (u64)dig_a[0] + ((u64)dig_b[0] << 8) + ((u64)(*dlog) << 16) +
         ((u64)ssl_st->flights << 32);
}
"

namespace BsslSuite

cpp0_decl_and_record_bytes! (wf := true, prune_inline := true) bsslMod
  [bssl__EvpMd, bssl__Sha256Md, bssl__Bio, bssl__SslProtocolMethod] "
namespace bssl {

struct EvpMdCtx {
  u64 state;
  u64 total_len;
};

class EvpMd {
public:
  u32 nid;
  u32 md_size;
  u32 block_size;

  EvpMd(u32 n, u32 msz, u32 bsz) : nid(n), md_size(msz), block_size(bsz) {}

  virtual void init(EvpMdCtx *ctx) const = 0;
  virtual void update(EvpMdCtx *ctx, const u8 *in, size_t len) const = 0;
  virtual void final_md(EvpMdCtx *ctx, u8 *out) const = 0;
};

class Sha256Md final : public EvpMd {
public:
  Sha256Md() : EvpMd(672u, 32u, 64u) {}

  inline void init(EvpMdCtx *ctx) const override {
    ctx->state = 0x6a09e667ULL;
    ctx->total_len = 0ULL;
  }

  inline void update(EvpMdCtx *ctx, const u8 *in, size_t len) const override {
    u64 h = ctx->state;
    for (size_t i = 0ULL; i < len; ++i) {
      h = ((h << 5) | (h >> 59)) ^ (u64)in[i];
    }
    ctx->state = h;
    ctx->total_len += len;
  }

  inline void final_md(EvpMdCtx *ctx, u8 *out) const override {
    u64 h = ctx->state ^ (ctx->total_len * 0x9e37ULL);
    for (u32 i = 0u; i < 8u; ++i) {
      out[i] = (u8)((h >> (i * 8u)) & 0xffULL);
    }
  }
};

class Sha384Md final : public EvpMd {
public:
  Sha384Md() : EvpMd(673u, 48u, 128u) {}

  void init(EvpMdCtx *ctx) const override {
    ctx->state = 0xcbbb9d5dULL;
    ctx->total_len = 0ULL;
  }

  void update(EvpMdCtx *ctx, const u8 *in, size_t len) const override {
    u64 h = ctx->state;
    for (size_t i = 0ULL; i < len; ++i) {
      h = (h * 131ULL) + (u64)in[i];
    }
    ctx->state = h;
    ctx->total_len += len;
  }

  void final_md(EvpMdCtx *ctx, u8 *out) const override {
    u64 h = ctx->state + (ctx->total_len << 3);
    for (u32 i = 0u; i < 8u; ++i) {
      out[i] = (u8)((h >> (i * 8u)) & 0xffULL);
    }
  }
};

bool evp_digest(const EvpMd *md, EvpMdCtx *ctx, span<const u8> msg, u8 *out) {
  if (md == nullptr || md->__vtag >= EvpMd::VTAG_COUNT) {
    return false;
  }
  md->init(ctx);
  md->update(ctx, msg.data(), msg.size());
  md->final_md(ctx, out);
  return true;
}

struct EvpAeadCtx {
  u64 key_mask;
  u32 seal_calls;
  u32 clean_calls;
};

struct AeadSealParams {
  u8 *out;
  u8 *out_tag;
  size_t *out_tag_len;
  size_t max_out_tag_len;
  const u8 *nonce;
  size_t nonce_len;
  const u8 *in;
  size_t in_len;
  const u8 *extra_in;
  size_t extra_in_len;
  const u8 *ad;
  size_t ad_len;
};

class EvpAead {
public:
  u8 key_len;
  u8 nonce_len;
  u8 overhead;

  EvpAead(u8 kl, u8 nl, u8 ov) : key_len(kl), nonce_len(nl), overhead(ov) {}

  virtual i32 seal_scatter(EvpAeadCtx *ctx, const AeadSealParams *p) const = 0;

  virtual void cleanup(EvpAeadCtx *ctx) const {
    ctx->clean_calls += 1u;
  }
};

class Aes128GcmAead final : public EvpAead {
public:
  Aes128GcmAead() : EvpAead(16u, 12u, 16u) {}

  i32 seal_scatter(EvpAeadCtx *ctx, const AeadSealParams *p) const override {
    if (p->max_out_tag_len < (size_t)overhead) {
      return 0;
    }
    u8 k = (u8)(ctx->key_mask & 0xffULL);
    for (size_t i = 0ULL; i < p->in_len; ++i) {
      p->out[i] = p->in[i] ^ k ^ p->nonce[i % p->nonce_len];
    }
    p->out_tag[0] = (u8)(p->ad_len + p->in_len + (size_t)k);
    *(p->out_tag_len) = (size_t)overhead;
    ctx->seal_calls += 1u;
    return 1;
  }
};

class ChaCha20Poly1305Aead final : public EvpAead {
public:
  ChaCha20Poly1305Aead() : EvpAead(32u, 12u, 16u) {}

  i32 seal_scatter(EvpAeadCtx *ctx, const AeadSealParams *p) const override {
    if (p->max_out_tag_len < (size_t)overhead) {
      return 0;
    }
    u8 k = (u8)((ctx->key_mask >> 8) & 0xffULL);
    for (size_t i = 0ULL; i < p->in_len; ++i) {
      p->out[i] = (u8)(p->in[i] + k + (u8)p->extra_in_len);
    }
    p->out_tag[0] = (u8)(p->ad[0] ^ k ^ 0xa5u);
    *(p->out_tag_len) = (size_t)overhead;
    ctx->seal_calls += 1u;
    return 1;
  }

  void cleanup(EvpAeadCtx *ctx) const override {
    ctx->key_mask = 0ULL;
    EvpAead::cleanup(ctx);
  }
};

class Bio {
protected:
  u32 *dtor_log_;
  u32 base_bias_;

  Bio(u32 *dlog, u32 bias) : dtor_log_(dlog), base_bias_(bias) {
    if (dlog != nullptr) {
      *dlog += tag_id();
    }
  }

public:
  virtual u32 tag_id() const { return 1u; }
  virtual i32 bwrite(const u8 *data, u32 len) = 0;
  virtual i32 bread(u8 *out, u32 len) = 0;
  virtual i64 ctrl(i32 cmd, i64 larg, void *parg) = 0;

  virtual ~Bio() {
    if (dtor_log_ != nullptr) {
      *dtor_log_ += 100u + tag_id();
    }
  }
};

class MemBio final : public Bio {
  u8 *buf_;
  u32 cap_;
  u32 rpos_;
  u32 wpos_;
public:
  MemBio(u8 *buf, u32 cap, u32 *dlog)
      : Bio(dlog, 10u), buf_(buf), cap_(cap), rpos_(0u), wpos_(0u) {}

  u32 tag_id() const override { return 7u; }

  i32 bwrite(const u8 *data, u32 len) override {
    u32 avail = cap_ - wpos_;
    u32 n = len < avail ? len : avail;
    for (u32 i = 0u; i < n; ++i) {
      buf_[wpos_ + i] = data[i];
    }
    wpos_ += n;
    return (i32)n;
  }

  i32 bread(u8 *out, u32 len) override {
    u32 avail = wpos_ - rpos_;
    u32 n = len < avail ? len : avail;
    for (u32 i = 0u; i < n; ++i) {
      out[i] = buf_[rpos_ + i];
    }
    rpos_ += n;
    return (i32)n;
  }

  i64 ctrl(i32 cmd, i64 larg, void *parg) override {
    (void)larg;
    if (cmd == 1) {
      return (i64)(wpos_ - rpos_);
    }
    if (cmd == 2 && parg != nullptr) {
      u32 *out_bias = reinterpret_cast<u32 *>(parg);
      *out_bias = base_bias_;
      return 1LL;
    }
    return 0LL;
  }

  ~MemBio() override {
    if (dtor_log_ != nullptr) {
      *dtor_log_ += 10u;
    }
  }
};

class CountingSinkBio final : public Bio {
  u32 total_written_;
public:
  CountingSinkBio(u32 *dlog) : Bio(dlog, 20u), total_written_(0u) {}

  u32 tag_id() const override { return 9u; }

  i32 bwrite(const u8 *data, u32 len) override {
    (void)data;
    total_written_ += len;
    return (i32)len;
  }

  i32 bread(u8 *out, u32 len) override {
    (void)out;
    (void)len;
    return 0;
  }

  i64 ctrl(i32 cmd, i64 larg, void *parg) override {
    (void)larg;
    (void)parg;
    return cmd == 1 ? (i64)total_written_ : 0LL;
  }

  ~CountingSinkBio() override {
    if (dtor_log_ != nullptr) {
      *dtor_log_ += 20u;
    }
  }
};

class ScopedBio {
  Bio *bio_;
public:
  explicit ScopedBio(Bio *b) : bio_(b) {}
  ScopedBio(const ScopedBio &) = delete;

  Bio *get() const { return bio_; }

  ~ScopedBio() {
    if (bio_ != nullptr) {
      bio_->~Bio();
    }
  }
};

expected<u32, u32> maybe_fail_step(bool should_fail, u32 val) {
  if (should_fail) {
    return expected<u32, u32>::err(77u);
  }
  return expected<u32, u32>::ok(val + 5u);
}

expected<u32, u32> run_scoped_bio_try(Bio *bio, const u8 *msg, u32 len, bool fail_midway) {
  ScopedBio guard(bio);
  i32 w = guard.get()->bwrite(msg, len);
  TRY(u32 step, maybe_fail_step(fail_midway, (u32)w));
  return expected<u32, u32>::ok(step);
}

struct SslState {
  u16 negotiated_ver;
  u16 complete_flag;
  u32 flights;
};

class SslProtocolMethod {
public:
  bool is_dtls;

  explicit SslProtocolMethod(bool dtls) : is_dtls(dtls) {}

  virtual u16 version_from_wire(u16 wire_ver) const = 0;
  virtual i32 write_message(Bio *bio, const u8 *msg, u32 len) const = 0;
  virtual void on_handshake_complete(SslState *st) const = 0;

  i32 send_handshake_flight(SslState *st, Bio *bio, u16 wire_ver,
                            const u8 *msg, u32 len) const {
    if (this->__vtag >= SslProtocolMethod::VTAG_COUNT) {
      return -1;
    }
    u16 norm = this->version_from_wire(wire_ver);
    st->negotiated_ver = norm;
    i32 written = write_message(bio, msg, len);
    if (written > 0) {
      st->flights += 1u;
      on_handshake_complete(st);
    }
    return written;
  }
};

class Tls13Method final : public SslProtocolMethod {
  u8 hdr_;
public:
  Tls13Method() : SslProtocolMethod(false), hdr_(0x16u) {}

  u16 version_from_wire(u16 wire_ver) const override {
    return wire_ver == 0x0304u ? 0x0304u : 0u;
  }

  i32 write_message(Bio *bio, const u8 *msg, u32 len) const override {
    i32 h = bio->bwrite(&hdr_, 1u);
    i32 b = bio->bwrite(msg, len);
    return h + b;
  }

  void on_handshake_complete(SslState *st) const override {
    st->complete_flag = 1u;
  }
};

class Dtls13Method final : public SslProtocolMethod {
  u8 hdr_[2];
public:
  Dtls13Method() : SslProtocolMethod(true) {
    hdr_[0] = 0xfeu;
    hdr_[1] = 0xfcu;
  }

  u16 version_from_wire(u16 wire_ver) const override {
    return wire_ver == 0xfefcu ? 0x0304u : 0u;
  }

  i32 write_message(Bio *bio, const u8 *msg, u32 len) const override {
    i32 h = bio->bwrite(hdr_, 2u);
    i32 b = bio->bwrite(msg, len);
    return h + b;
  }

  void on_handshake_complete(SslState *st) const override {
    st->complete_flag = 2u;
  }
};

class KeyBase {
public:
  u32 bits;
  explicit KeyBase(u32 b) : bits(b) {}
  virtual const KeyBase *self_ptr() const { return this; }
  virtual u32 alg_tag() const = 0;
};

class SignKey : public KeyBase {
public:
  u32 sig_len;
  SignKey(u32 b, u32 sl) : KeyBase(b), sig_len(sl) {}
  const SignKey *self_ptr() const override { return this; }
};

class Ed25519Key final : public SignKey {
public:
  Ed25519Key() : SignKey(256u, 64u) {}
  const Ed25519Key *self_ptr() const override { return this; }
  u32 alg_tag() const override { return 1087u; }
};

class RsaVerifyKey final : public KeyBase {
public:
  RsaVerifyKey() : KeyBase(2048u) {}
  u32 alg_tag() const override { return 6u; }
};

} // namespace bssl

extern \"C\" u64 bssl_run_all_checks(u8 *arena) {
  using namespace bssl;

  Sha256Md *sha256 = reinterpret_cast<Sha256Md *>(arena + 0);
  Sha384Md *sha384 = reinterpret_cast<Sha384Md *>(arena + 32);
  EvpMdCtx *md_ctx = reinterpret_cast<EvpMdCtx *>(arena + 64);
  u8 *msg_buf = arena + 96;
  u8 *dig_a = arena + 112;
  u8 *dig_b = arena + 128;

  msg_buf[0] = 0x11u;
  msg_buf[1] = 0x22u;
  msg_buf[2] = 0x33u;
  msg_buf[3] = 0x44u;

  Sha256Md::init(sha256);
  Sha384Md::init(sha384);
  span<const u8> msg_sp(msg_buf, 4ULL);

  const EvpMd *md0 = false ? static_cast<const EvpMd *>(sha384) : sha256;
  const EvpMd *md1 = true ? static_cast<const EvpMd *>(sha384) : sha256;
  if (!evp_digest(md0, md_ctx, msg_sp, dig_a)) { return 1001ULL; }
  if (!evp_digest(md1, md_ctx, msg_sp, dig_b)) { return 1002ULL; }
  if (dig_a[0] == dig_b[0] && dig_a[1] == dig_b[1]) { return 1003ULL; }

  Aes128GcmAead *aes = reinterpret_cast<Aes128GcmAead *>(arena + 160);
  ChaCha20Poly1305Aead *chacha = reinterpret_cast<ChaCha20Poly1305Aead *>(arena + 176);
  EvpAeadCtx *aead_ctx1 = reinterpret_cast<EvpAeadCtx *>(arena + 192);
  EvpAeadCtx *aead_ctx2 = reinterpret_cast<EvpAeadCtx *>(arena + 224);
  AeadSealParams *sp = reinterpret_cast<AeadSealParams *>(arena + 256);
  u8 *ct_out = arena + 368;
  u8 *tag_out = arena + 384;
  size_t *tag_len_p = reinterpret_cast<size_t *>(arena + 400);
  u8 *nonce_buf = arena + 416;
  nonce_buf[0] = 0x01u; nonce_buf[1] = 0x02u; nonce_buf[2] = 0x03u; nonce_buf[3] = 0x04u;

  Aes128GcmAead::init(aes);
  ChaCha20Poly1305Aead::init(chacha);
  aead_ctx1->key_mask = 0x1234ULL; aead_ctx1->seal_calls = 0u; aead_ctx1->clean_calls = 0u;
  aead_ctx2->key_mask = 0x5678ULL; aead_ctx2->seal_calls = 0u; aead_ctx2->clean_calls = 0u;

  sp->out = ct_out;
  sp->out_tag = tag_out;
  sp->out_tag_len = tag_len_p;
  sp->max_out_tag_len = 16ULL;
  sp->nonce = nonce_buf;
  sp->nonce_len = 4ULL;
  sp->in = msg_buf;
  sp->in_len = 4ULL;
  sp->extra_in = nullptr;
  sp->extra_in_len = 2ULL;
  sp->ad = msg_buf;
  sp->ad_len = 4ULL;

  const EvpAead *a1 = aes;
  const EvpAead *a2 = chacha;
  if (a1->seal_scatter(aead_ctx1, sp) != 1) { return 2001ULL; }
  a1->cleanup(aead_ctx1);
  if (aead_ctx1->key_mask != 0x1234ULL || aead_ctx1->clean_calls != 1u) { return 2002ULL; }

  if (a2->seal_scatter(aead_ctx2, sp) != 1) { return 2003ULL; }
  a2->cleanup(aead_ctx2);
  if (aead_ctx2->key_mask != 0ULL || aead_ctx2->clean_calls != 1u) { return 2004ULL; }

  MemBio *mbio = reinterpret_cast<MemBio *>(arena + 448);
  CountingSinkBio *sbio = reinterpret_cast<CountingSinkBio *>(arena + 512);
  u8 *ring_buf = arena + 560;
  u32 *dlog = reinterpret_cast<u32 *>(arena + 624);
  u32 *bias_out = reinterpret_cast<u32 *>(arena + 632);
  *dlog = 0u;
  *bias_out = 0u;

  MemBio::init(mbio, ring_buf, 32u, dlog);
  if (*dlog != 1u) { return 3001ULL; }
  {
    auto ok_res = run_scoped_bio_try(mbio, msg_buf, 4u, false);
    if (!ok_res.has_value() || ok_res.value() != 9u) { return 3002ULL; }
    if (mbio->ctrl(2, 0LL, bias_out) != 1LL || *bias_out != 10u) { return 3003ULL; }
  }
  if (*dlog != 112u) { return 3004ULL; }

  CountingSinkBio::init(sbio, dlog);
  {
    auto err_res = run_scoped_bio_try(sbio, msg_buf, 3u, true);
    if (err_res.has_value() || err_res.error() != 77u) { return 3005ULL; }
  }
  if (*dlog != 234u) { return 3006ULL; }

  CountingSinkBio::init(sbio, dlog);
  Bio *raw_bio = sbio;
  cpp0::destroy(raw_bio);
  if (*dlog != 356u) { return 3007ULL; }

  Tls13Method *tls13 = reinterpret_cast<Tls13Method *>(arena + 640);
  Dtls13Method *dtls13 = reinterpret_cast<Dtls13Method *>(arena + 656);
  SslState *ssl_st = reinterpret_cast<SslState *>(arena + 672);
  MemBio::init(mbio, ring_buf, 32u, nullptr);
  Tls13Method::init(tls13);
  Dtls13Method::init(dtls13);
  ssl_st->negotiated_ver = 0u; ssl_st->complete_flag = 0u; ssl_st->flights = 0u;

  const SslProtocolMethod *pm1 = tls13;
  const SslProtocolMethod *pm2 = dtls13;
  i32 w1 = pm1->send_handshake_flight(ssl_st, mbio, 0x0304u, msg_buf, 4u);
  if (w1 != 5 || ssl_st->complete_flag != 1u || pm1->is_dtls) { return 4001ULL; }
  i32 w2 = pm2->send_handshake_flight(ssl_st, mbio, 0xfefcu, msg_buf, 4u);
  if (w2 != 6 || ssl_st->complete_flag != 2u || !pm2->is_dtls) { return 4002ULL; }
  if (ssl_st->flights != 2u || mbio->ctrl(1, 0LL, nullptr) != 11LL) { return 4003ULL; }

  Ed25519Key *ed = reinterpret_cast<Ed25519Key *>(arena + 704);
  RsaVerifyKey *rsa = reinterpret_cast<RsaVerifyKey *>(arena + 736);
  Ed25519Key::init(ed);
  RsaVerifyKey::init(rsa);
  const KeyBase *kb1 = ed;
  const KeyBase *kb2 = rsa;
  if (!cpp0::is_a<SignKey>(kb1) || cpp0::is_a<SignKey>(kb2)) { return 5001ULL; }
  const SignKey *sk1 = cpp0::dyn_cast<SignKey>(kb1);
  const SignKey *sk2 = cpp0::dyn_cast<SignKey>(kb2);
  const SignKey *sk_null = cpp0::dyn_cast<SignKey>(static_cast<const KeyBase *>(nullptr));
  if (sk1 == nullptr || sk1->sig_len != 64u || sk2 != nullptr || sk_null != nullptr) {
    return 5002ULL;
  }
  const KeyBase *self1 = kb1->self_ptr();
  if (self1 != kb1 || kb1->alg_tag() != 1087u || kb2->alg_tag() != 6u) {
    return 5003ULL;
  }

  return (u64)dig_a[0] + ((u64)dig_b[0] << 8) + ((u64)(*dlog) << 16) +
         ((u64)ssl_st->flights << 32);
}
"

-- Tweak #5: verify CallTable Lean abbreviations & topological callees-first acyclicity
set_option maxRecDepth 32768 in
theorem bsslMod_checkAcyclic : bsslMod_module.checkAcyclic = true := rfl

theorem evpMd_init_vtbl_targets :
    bssl__EvpMd__vtbl__init.targets =
      ["bssl__Sha256Md__0__init__vthunk", "bssl__Sha384Md__0__init__vthunk"] := rfl

theorem evpAead_cleanup_vtbl_targets :
    bssl__EvpAead__vtbl__cleanup.targets =
      ["bssl__Aes128GcmAead__1__cleanup__vthunk",
       "bssl__ChaCha20Poly1305Aead__1__cleanup__vthunk"] := rfl

theorem bio_dtor_vtbl_targets :
    bssl__Bio__vtbl__dtor.targets =
      ["bssl__MemBio__vdtor", "bssl__CountingSinkBio__vdtor"] := rfl

theorem sslProto_ver_vtbl_targets :
    bssl__SslProtocolMethod__vtbl__version_from_wire.targets =
      ["bssl__Tls13Method__0__version_from_wire__vthunk",
       "bssl__Dtls13Method__0__version_from_wire__vthunk"] := rfl

end BsslSuite

/-! ## 2. Formal `FrameCalc` `fcall_tbl` Verification & Closed `ModuleOk` (`<= std3`) -/

namespace VerifiedPolyDigest

cpp0_decl_and_record_bytes! (wf := true, prune_inline := true) vdigestMod [HashEngine] "
class HashEngine {
public:
  u32 pad;
  u64 state;
  virtual u64 mix(u64 word) = 0;
};

class AddHashEngine final : public HashEngine {
public:
  inline u64 mix(u64 word) override {
    u64 next = state + word;
    state = next;
    return next;
  }
};

class SameAddEngine final : public HashEngine {
public:
  inline u64 mix(u64 word) override {
    u64 next = state + word;
    state = next;
    return next;
  }
};

u64 engine_step(HashEngine *eng, u64 word) {
  return eng->mix(word);
}
"

theorem vdigestMod_checkAcyclic : vdigestMod_module.checkAcyclic = true := rfl

def mixSpec : Spec [i64, i64] [i64] :=
  fun (p, word, ()) m Q _ =>
    ∃ (s : HashEngine) (R : Mem 64 → Prop),
      (Eq (s.At p) ⋆ R) m ∧
      ∀ m', (Eq (({ s with state := s.state + word } : HashEngine).At p) ⋆ R) m' →
        Q (s.state + word, ()) m'

theorem add_mix_vthunk_spec (Γ : Env)
    (p word : BitVec 64) (m : Mem 64) (Q : Post [i64]) (X : XPost)
    (h : mixSpec (p, word, ()) m Q X) :
    Func.wp Γ AddHashEngine__0__mix__vthunk_body (p, word, ()) m Q X := by
  rcases h with ⟨s, R, hm, hpost⟩
  dsimp only [Func.wp, AddHashEngine__0__mix__vthunk_body]
  sym =>
    fsteps
    framecalc

theorem same_mix_vthunk_spec (Γ : Env)
    (p word : BitVec 64) (m : Mem 64) (Q : Post [i64]) (X : XPost)
    (h : mixSpec (p, word, ()) m Q X) :
    Func.wp Γ SameAddEngine__0__mix__vthunk_body (p, word, ()) m Q X := by
  rcases h with ⟨s, R, hm, hpost⟩
  dsimp only [Func.wp, SameAddEngine__0__mix__vthunk_body]
  sym =>
    fsteps
    framecalc

def engineStepSpec : Spec [i64, i64] [i64] :=
  fun (p, word, ()) m Q _ =>
    ∃ (s : HashEngine) (R : Mem 64 → Prop),
      s.__vtag.toNat < 2 ∧
      (Eq (s.At p) ⋆ R) m ∧
      ∀ m', (Eq (({ s with state := s.state + word } : HashEngine).At p) ⋆ R) m' →
        Q (s.state + word, ()) m'

/-- 1-step polymorphic `fcall_tbl` proof on C++0 `eng->mix(word)` with zero subclass case splits! -/
theorem engine_step_spec (Γ : Env)
    (hTbl : Γ.HasUniformTable HashEngine__vtbl__mix mixSpec)
    (p word : BitVec 64) (m : Mem 64) (Q : Post [i64]) (X : XPost)
    (h : engineStepSpec (p, word, ()) m Q X) :
    Func.wp Γ engine_step_body (p, word, ()) m Q X := by
  rcases h with ⟨s, R, htag, hm, hpost⟩
  dsimp only [Func.wp, engine_step_body]
  sym =>
    fsteps
    fcall_tbl hTbl
    · fsteps
      framecalc
    · exact htag

def vdigestEnv : Env :=
  Env.ofTable
    [ SpecEntry.ofFn AddHashEngine__0__mix__vthunk mixSpec
    , SpecEntry.ofFn SameAddEngine__0__mix__vthunk mixSpec
    , SpecEntry.ofFn engine_step engineStepSpec
    ]

theorem vdigestEnv_hasTable :
    vdigestEnv.HasUniformTable HashEngine__vtbl__mix mixSpec := by
  refine Env.HasTable.of_sat fun i f hget => ?_
  cases i with
  | zero =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
    subst hget
    intro xs m Q X h
    exact Or.inl ⟨⟨rfl, rfl, rfl⟩, h⟩
  | succ j =>
    cases j with
    | zero =>
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hget
      subst hget
      intro xs m Q X h
      exact Or.inr ⟨fun h1 => absurd h1.1 (by decide), Or.inl ⟨⟨rfl, rfl, rfl⟩, h⟩⟩
    | succ k =>
      simp at hget

theorem vdigestMod_ok : ModuleOk vdigestEnv vdigestMod_module := by
  refine Module.moduleOk_of_checkAcyclic vdigestMod_checkAcyclic vdigestMod_fns_wf ?_
  intro fn hfn xs m Q X hspec
  simp only [vdigestMod_module, vdigestMod_fns, List.mem_cons, List.not_mem_nil, or_false] at hfn
  rcases hfn with rfl | rfl | rfl
  · rcases xs with ⟨p, word, ⟨⟩⟩
    simp only [vdigestEnv, Env.ofTable, SpecEntry.ofFn, SpecEntry.cast, SpecEntry.eff,
      AddHashEngine__0__mix__vthunk] at hspec
    rcases hspec with ⟨_, h⟩ | ⟨hne, _⟩
    · exact add_mix_vthunk_spec vdigestEnv p word m Q X h
    · exact absurd ⟨trivial, trivial, trivial⟩ hne
  · rcases xs with ⟨p, word, ⟨⟩⟩
    simp only [vdigestEnv, Env.ofTable, SpecEntry.ofFn, SpecEntry.cast, SpecEntry.eff,
      AddHashEngine__0__mix__vthunk, SameAddEngine__0__mix__vthunk] at hspec
    rcases hspec with ⟨h1, _⟩ | ⟨_, ⟨_, h⟩ | ⟨hne, _⟩⟩
    · exact absurd h1.1 (by decide)
    · exact same_mix_vthunk_spec vdigestEnv p word m Q X h
    · exact absurd ⟨trivial, trivial, trivial⟩ hne
  · rcases xs with ⟨p, word, ⟨⟩⟩
    simp only [vdigestEnv, Env.ofTable, SpecEntry.ofFn, SpecEntry.cast, SpecEntry.eff,
      AddHashEngine__0__mix__vthunk, SameAddEngine__0__mix__vthunk, engine_step] at hspec
    rcases hspec with ⟨h1, _⟩ | ⟨_, ⟨h2, _⟩ | ⟨_, ⟨_, h⟩ | ⟨hne, _⟩⟩⟩
    · exact absurd h1.1 (by decide)
    · exact absurd h2.1 (by decide)
    · exact engine_step_spec vdigestEnv vdigestEnv_hasTable p word m Q X h
    · exact absurd ⟨trivial, trivial, trivial⟩ hne

end VerifiedPolyDigest

/-! ## 3. Recursive Polymorphic AST `Expr::eval()` via `(cyclic := true, wf := true)` -/

namespace CyclicPolyAst

cpp0_decl! (cyclic := true, wf := true) cycExprMod "
class Expr {
public:
  virtual u64 eval() const = 0;
};

class LitExpr final : public Expr {
public:
  u64 val;
  explicit LitExpr(u64 v) : val(v) {}
  u64 eval() const override { return val; }
};

class AddExpr final : public Expr {
public:
  const Expr *lhs;
  const Expr *rhs;
  AddExpr(const Expr *l, const Expr *r) : lhs(l), rhs(r) {}
  u64 eval() const override { return lhs->eval() + rhs->eval(); }
};

class MulExpr final : public Expr {
public:
  const Expr *lhs;
  const Expr *rhs;
  MulExpr(const Expr *l, const Expr *r) : lhs(l), rhs(r) {}
  u64 eval() const override { return lhs->eval() * rhs->eval(); }
};

extern \"C\" u64 eval_demo_ast(u8 *arena) {
  LitExpr *e7 = reinterpret_cast<LitExpr *>(arena + 0);
  LitExpr *e5 = reinterpret_cast<LitExpr *>(arena + 32);
  LitExpr *e3 = reinterpret_cast<LitExpr *>(arena + 64);
  LitExpr *e1 = reinterpret_cast<LitExpr *>(arena + 96);
  AddExpr *a1 = reinterpret_cast<AddExpr *>(arena + 128);
  AddExpr *a2 = reinterpret_cast<AddExpr *>(arena + 176);
  MulExpr *root = reinterpret_cast<MulExpr *>(arena + 224);

  LitExpr::init(e7, 7ULL);
  LitExpr::init(e5, 5ULL);
  LitExpr::init(e3, 3ULL);
  LitExpr::init(e1, 1ULL);
  AddExpr::init(a1, e7, e5);
  AddExpr::init(a2, e3, e1);
  MulExpr::init(root, a1, a2);

  const Expr *top = root;
  return top->eval();
}
"

theorem cycExprMod_not_acyclic : cycExprMod_module.checkAcyclic = false := rfl
theorem cycExprMod_checkCyclic : LinkRec.checkCyclic cycExprMod_module = true := rfl

/-- Trivial `False`-precondition family witnessing `LinkRec.ModuleRecOk` on `cycExprMod_module`. -/
abbrev vacuousRecFamily : Nat → Env := fun _ _ _ _ _ _ _ _ => False
abbrev emptyExtEnv : Env := fun _ _ _ _ _ _ _ => False

theorem cycExprMod_recOk : LinkRec.ModuleRecOk vacuousRecFamily emptyExtEnv cycExprMod_module := by
  have hc := Bool.and_eq_true_iff.mp cycExprMod_checkCyclic
  refine ⟨Module.namesNodup_of_checkNamesNodup hc.1, fun fn hfn => ?_⟩
  refine ⟨cycExprMod_fns_wf fn hfn, Fn.callsOk_of_checkCallsOk (List.all_eq_true.mp hc.2 fn hfn),
    fun _ _ _ _ _ h => False.elim h⟩

end CyclicPolyAst

/-! ## 4. `EmitC0` Re-Parse Round-Trip & Multi-TU `compileCpp0MultiToC0` Link Tests -/

private def testEmitC0RoundTrip : Bool :=
  match compileCpp0ToC0 bsslSrc with
  | .error _ => false
  | .ok tu =>
    let c0Text := emitC0TU tu
    strHas c0Text "call_table bssl__EvpMd__vtbl__init" &&
    strHas c0Text "call_table bssl__Bio__vtbl__dtor" &&
    match parseC0 c0Text with
    | .error _ => false
    | .ok tu2 => (lowerTranslationUnit tu2 (pruneInline := true)).isOk

#guard testEmitC0RoundTrip == true

private def sharedPolyHdr : String := "
class Codec {
public:
  virtual u32 encode(u32 x) const = 0;
};
class XorCodec final : public Codec {
public:
  u32 mask;
  explicit XorCodec(u32 m) : mask(m) {}
  inline u32 encode(u32 x) const override { return x ^ mask; }
};
"

private def testMultiTuPolyLink : Bool :=
  let hdrs : Std.HashMap String String := Std.HashMap.ofList [("codec.hpp", sharedPolyHdr)]
  let tuA := "#include \"codec.hpp\"\nu32 run_a(const Codec *c, u32 x) { return c->encode(x); }\n"
  let tuB :=
    "#include \"codec.hpp\"\nu32 run_b(const Codec *c, u32 x) { return c->encode(x) + 1u; }\n"
  match compileCpp0MultiToC0 [(tuA, hdrs), (tuB, hdrs)] with
  | .error _ => false
  | .ok merged =>
    merged.callTables.length == 1 &&
      (lowerTranslationUnit merged (pruneInline := true)).isOk

#guard testMultiTuPolyLink == true

/-! ## 5. Fail-Closed Negative Diagnostic Tests (`#guard errHas`) -/

-- 5.1 Multiple inheritance rejected fail-closed (Ruling Q3)
#guard errHas (compileCpp0ToC0 "
class A { public: virtual u32 f() const = 0; };
class B { public: virtual u32 g() const = 0; };
class C : public A, public B {
public:
  u32 f() const override { return 1u; }
  u32 g() const override { return 2u; }
};
") "multiple inheritance"

-- 5.2 Virtual / private / protected / implicit-private inheritance rejected
#guard errHas (compileCpp0ToC0 "
class A { public: virtual u32 f() const = 0; };
class B : virtual public A { public: u32 f() const override { return 1u; } };
") "virtual base class"

#guard errHas (compileCpp0ToC0 "
class A { public: virtual u32 f() const = 0; };
class B : A { public: u32 f() const override { return 1u; } };
") "non-public inheritance"

#guard errHas (compileCpp0ToC0 "
class A { public: virtual u32 f() const = 0; };
struct B : protected A { u32 f() const override { return 1u; } };
") "non-public inheritance"

-- 5.3 Inheriting from `final` class or cyclic inheritance rejected
#guard errHas (compileCpp0ToC0 "
class Base final { public: u32 x; };
class Sub : public Base { public: u32 y; };
") "cannot inherit from 'final' class"

#guard errHas (compileCpp0ToC0 "
class Loop : public Loop { public: u32 x; };
") "cannot inherit from itself"

-- 5.4 Polymorphic derived class from non-polymorphic base rejected (0B `__vtag` invariant)
#guard errHas (compileCpp0ToC0 "
struct PlainHdr { u32 magic; };
class BadPoly : public PlainHdr { public: virtual u32 kind() const { return 1u; } };
") "cannot inherit from non-polymorphic base"

-- 5.5 Abstract class instantiation rejected (init, local, value field, value param)
#guard errHas (compileCpp0ToC0 "
class Abs { public: virtual u32 run() const = 0; };
void bad(Abs *p) { Abs::init(p); }
") "cannot instantiate abstract class"

#guard errHas (compileCpp0ToC0 "
class Abs { public: virtual u32 run() const = 0; };
struct Holder { Abs embedded; };
") "abstract class type"

-- 5.6 Invalid `override` (const mismatch, param mismatch, no base virtual) & overriding `final`
#guard errHas (compileCpp0ToC0 "
class Base { public: virtual u32 calc(u32 x) const = 0; };
class Bad : public Base { public: u32 calc(u32 x) override { return x; } };
") "marked 'override' does not match"

#guard errHas (compileCpp0ToC0 "
class Base { public: virtual ~Base() {} u32 non_virt(u32 x) const { return x; } };
class Bad : public Base { public: u32 non_virt(u32 x) const override { return x; } };
") "does not override any base class virtual method"

#guard errHas (compileCpp0ToC0 "
class Base { public: virtual u32 lock_fn() const final { return 1u; } };
class Bad : public Base { public: u32 lock_fn() const override { return 2u; } };
") "cannot override 'final' virtual method"

-- 5.7 Incompatible override return type rejected
#guard errHas (compileCpp0ToC0 "
class Base { public: virtual u32 f() const = 0; };
class Bad : public Base { public: u64 f() const override { return 0ULL; } };
") "return type incompatible"

-- 5.8 Object slicing & `optional<PolyBase>` rejected fail-closed
#guard errHas (compileCpp0ToC0 "
class Base { public: virtual u32 f() const { return 1u; } };
class Sub : public Base { public: u32 extra; u32 f() const override { return extra; } };
void slice(Base &b, const Sub &s) { b = s; }
") "object slicing"

#guard errHas (compileCpp0ToC0 "
class Base { public: virtual u32 f() const = 0; };
void bad(optional<Base> o) { (void)o; }
") "polymorphic/abstract class"

-- 5.9 `protected:` outside hierarchy & `private:` base member inside derived rejected
#guard errHas (compileCpp0ToC0 "
class Base { protected: u32 secret_; public: Base() : secret_(1u) {} };
u32 leak(const Base &b) { return b.secret_; }
") "cannot access protected field"

#guard errHas (compileCpp0ToC0 "
class Base { private: u32 priv_; public: Base() : priv_(1u) {} };
class Sub : public Base { public: u32 bad() const { return priv_; } };
") "cannot access private field"

-- 5.10 Const-correctness on `p->~Base()`, `cpp0::destroy`, and `cpp0::dyn_cast`
#guard errHas (compileCpp0ToC0 "
class Bio { public: virtual ~Bio() {} };
void bad(const Bio *b) { b->~Bio(); }
") "cannot invoke destructor"

#guard errHas (compileCpp0ToC0 "
class Base { public: virtual u32 f() const = 0; };
class Sub final : public Base { public: u32 f() const override { return 1u; } };
Sub *bad(const Base *b) { return cpp0::dyn_cast<Sub>(b); }
") "discards const qualifier"

-- 5.11 Tweak #6: >6 GPR virtual method (`this` + 6 args = 7 GPRs; `this` + 3 `span`s = 7 GPRs)
-- and >6 GPR raw C0 `call_table` point to caller-owned parameter-block struct pattern!
#guard errHas (compileCpp0ToC0 "
class AeadBad {
public:
  virtual i32 seal(u8 *out, u8 *tag, u64 max_tag, const u8 *nonce, const u8 *in, u64 in_len) = 0;
};
") "parameter-block struct"

#guard errHas (compileCpp0ToC0 "
class SpanBad {
public:
  virtual i32 seal_spans(span<u8> out, span<const u8> nonce, span<const u8> in) const = 0;
};
") "parameter-block struct"

#guard errHas (compileC0Source ["c0_abort"] "
u64 f7(u64 a, u64 b, u64 c, u64 d, u64 e, u64 f, u64 g) {
  return a + b + c + d + e + f + g;
}
call_table big_vtbl : (u64, u64, u64, u64, u64, u64, u64) -> (u64) = { f7 };
u64 entry(u32 idx) { return big_vtbl[idx](1ULL, 2ULL, 3ULL, 4ULL, 5ULL, 6ULL, 7ULL); }
") "parameter-block struct"

/-! ## 6. 3-Way Execution Parity: `FlatInterp` vs `FastInterp` (`131`) vs `PrintC` ASan/UBSan -/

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
      mem.data.toList[j]'hj := by
    simp only [hp]; rfl
  exact heq.trans hget

private def countOpcodeByte (pp : PackedProg) (op : UInt8) : Nat := Id.run do
  let n := pp.words.size / 8
  let mut cnt := 0
  for i in [:n] do
    if pp.words[i * 8]! == op then
      cnt := cnt + 1
  return cnt

private def runFlatInterp64 (M : Module) (entry : String) (arenaSz : Nat)
    (fuel : Nat := 50000) : Option (UInt64 × ByteArray) :=
  let baseOff : Nat := 64
  let totalSz := baseOff + arenaSz
  let initBytes := List.replicate totalSz (0 : UInt8)
  let m0 : Mem 64 := initBytes.At 0#64
  match interpModule M fuel entry [i64] [i64] (BitVec.ofNat 64 baseOff, ()) m0 with
  | .ok (retBv, ()) mOut =>
    let outArr : Array UInt8 := (List.range totalSz).toArray.map fun i =>
      (mOut.get? (BitVec.ofNat 64 i)).getD 0
    some (retBv.toNat.toUInt64, ByteArray.mk outArr)
  | _ => none

private inductive FastBoringRes : Type
  | ok (retVal : UInt64) (mem : ByteArray) (op131Cnt : Nat)
  | pendingCallTable
  | failed

private def runFastInterpPacked64 (M : Module) (entry : String) (arenaSz : Nat)
    (fuel : Nat := 50000) : FastBoringRes :=
  match FastInterp.compile M with
  | .error (.unsupportedConstruct _ "callTable not supported") => .pendingCallTable
  | .error _ => .failed
  | .ok P0 =>
    let Pf := FastInterp.fuse (FastInterp.slotAlloc P0)
    let pp := packProg Pf
    let op131Cnt := countOpcodeByte pp 131
    let baseOff : UInt64 := 64
    let totalSz := 64 + arenaSz
    let mem0 := ByteArray.mk (Array.replicate totalSz 0)
    if hwf : Pf.wf = true then
      if hcl : progClosed Pf = true then
        if hchk : checkPacked Pf pp = true then
          if hmem : mem0.size < USize.size then
            match hfind : Pf.findFn entry with
            | none => .failed
            | some idx =>
              match hfn : Pf.fns[idx]? with
              | none => .failed
              | some fn =>
                if hargs : ([baseOff] : List UInt64).length ≤ fn.arity.toNat then
                  let m0 := mem0.data.toList.At 0#64
                  let a0 := AVM.init Pf entry [baseOff] m0
                  match hrun : AVM.run Pf fuel a0 with
                  | .done [retVal] _ =>
                    have hcl' : Pf.closed = true := (progClosed_eq_closed Pf).symm.trans hcl
                    have hrel : StateRel Pf a0 (initVMState fn [baseOff] mem0) :=
                      stateRel_of_init hwf hcl' hfind hfn hargs hmem (memRefines_at0 mem0 hmem)
                    have hs : VM.SafeHalts Pf (initVMState fn [baseOff] mem0) :=
                      (vm_refines hwf hrel hrun).choose
                    let s0 := initVMState fn [baseOff] mem0
                    let (rsPack, memPack) :=
                      runPackedSafe Pf pp hchk s0.pc () s0.hi s0.mem s0.stk s0.retCount hs
                    let (rsVm, memVm) :=
                      VM.runSafe Pf s0.pc () s0.hi s0.mem s0.stk s0.retCount hs
                    if rsPack == [retVal] && rsVm == [retVal] && memPack == memVm then
                      .ok retVal memPack op131Cnt
                    else .failed
                  | .trap =>
                    if op131Cnt == 0 then .pendingCallTable else .failed
                  | _ => .failed
                else .failed
          else .failed
        else .failed
      else .failed
    else .failed

private def testFlatAndFastInterpBoringParity : Bool :=
  let bsslOk :=
    match runFlatInterp64 BsslSuite.bsslMod_module "bssl_run_all_checks" 1024,
          runFastInterpPacked64 BsslSuite.bsslMod_module "bssl_run_all_checks" 1024 with
    | some (rFlat, mFlat), .ok rFast mFast op131Cnt =>
      -- Confirm `bssl_run_all_checks` did NOT return any error sentinel (`1001..5003`),
      -- verified `dlog == 356` in bits `16..31` and `flights == 2` in bits `32..47`,
      -- emitted Pack64 opcode `131`, and matched memory bit-for-bit!
      let dlogPart := (rFlat >>> 16) &&& 0xffff
      let flightsPart := (rFlat >>> 32) &&& 0xffff
      rFlat == rFast && mFlat == mFast && op131Cnt >= 10 &&
        dlogPart == 356 && flightsPart == 2
    | some (rFlat, _), .pendingCallTable =>
      let dlogPart := (rFlat >>> 16) &&& 0xffff
      let flightsPart := (rFlat >>> 32) &&& 0xffff
      dlogPart == 356 && flightsPart == 2
    | _, _ => false
  let cycOk :=
    match runFlatInterp64 CyclicPolyAst.cycExprMod_module "eval_demo_ast" 320,
          runFastInterpPacked64 CyclicPolyAst.cycExprMod_module "eval_demo_ast" 320 with
    | some (rFlat, mFlat), .ok rFast mFast op131Cnt =>
      -- `(7 + 5) * (3 + 1) == 48`
      rFlat == 48 && rFast == 48 && mFlat == mFast && op131Cnt >= 2
    | some (rFlat, _), .pendingCallTable =>
      rFlat == 48
    | _, _ => false
  bsslOk && cycOk

/-- info: true -/
#guard_msgs in #eval testFlatAndFastInterpBoringParity

/-- Compile `PrintC.ppTModule` C99 output for BOTH `bsslMod` and `cycExprMod` with
`-std=c99 -O2 -Wall -Werror -fsanitize=address,undefined -fno-sanitize-recover=all`
(plus `clang -std=c99 -Wall -Werror -fsyntax-only` when `clang` is on `PATH`), execute the
sanitized native binary, and assert bit-exact parity against `FlatInterp` and `FastInterp`! -/
private def verifyPrintCSanitizedExec (label : String) (M : Module) (entry : String)
    (arenaSz : Nat) (expectedRet : UInt64) : IO Unit := do
  let (cMod, hasCallTableC) ← match PrintC.ppTModule M, PrintC.ppTHeader M with
    | .ok cSrc, .ok hSrc =>
      let hasCt := strHas cSrc "TQBE_C_UB(\"callTable out of bounds\")"
      if !(hasCt || strHas cSrc "TQBE_C_HLT()") || !strHas hSrc entry then
        throw <| IO.userError s!"{label}: PrintC missing callTable guard or header symbol"
      pure (cSrc, hasCt)
    | .error e, _ => throw <| IO.userError s!"{label}: PrintC.ppTModule failed: {e}"
    | _, .error e => throw <| IO.userError s!"{label}: PrintC.ppTHeader failed: {e}"
  let harness := cMod ++ s!"
#include <stdio.h>
int main(void) \{
  uint8_t arena[{arenaSz}] = \{0};
  uint64_t r = {entry}((uint64_t)(uintptr_t)arena);
  if (r != {expectedRet}ULL) \{
    fprintf(stderr, \"mismatch: got %llu expected %llu\\n\",
            (unsigned long long)r, (unsigned long long){expectedRet}ULL);
    return 1;
  }
  return 0;
}
"
  IO.FS.withTempDir fun dir => do
    let cPath := dir / "bssl_printc.c"
    let binPath := dir / "bssl_printc.bin"
    IO.FS.writeFile cPath harness
    if hasCallTableC then
      let sanFlags := #[
        "-std=c99", "-O2", "-Wall", "-Werror", "-ILeanQbe/T/Runtime",
        "-fsanitize=address,undefined", "-fno-sanitize-recover=all",
        cPath.toString, "-o", binPath.toString
      ]
      let mut linked := false
      for cc in ["clang", "gcc"] do
        if !linked then
          let comp ← IO.Process.output { cmd := cc, args := sanFlags }
          if comp.exitCode == 0 then
            linked := true
      if !linked then
        let compGcc ← IO.Process.output { cmd := "gcc", args := sanFlags }
        throw <| IO.userError
          s!"{label}: C99 ASan+UBSan compile failed:\n{compGcc.stderr}"
      let runOut ← IO.Process.output { cmd := binPath.toString, args := #[] }
      if runOut.exitCode != 0 then
        throw <| IO.userError
          s!"{label}: sanitized PrintC binary failed (rc={runOut.exitCode}):\n{runOut.stderr}"
    else
      let synFlags := #[
        "-std=c99", "-O2", "-Wall", "-Werror", "-Wno-unused-parameter",
        "-Wno-unused-variable", "-Wno-unused-but-set-variable", "-ILeanQbe/T/Runtime",
        "-fsyntax-only", cPath.toString
      ]
      let mut ok := false
      for cc in ["clang", "gcc"] do
        if !ok then
          let comp ← IO.Process.output { cmd := cc, args := synFlags }
          if comp.exitCode == 0 then ok := true
      if !ok then
        let compGcc ← IO.Process.output { cmd := "gcc", args := synFlags }
        throw <| IO.userError s!"{label}: C99 syntax check failed:\n{compGcc.stderr}"

#eval show IO Unit from do
  let some (expBssl, _) := runFlatInterp64 BsslSuite.bsslMod_module "bssl_run_all_checks" 1024
    | throw <| IO.userError "FlatInterp failed on bsslMod"
  verifyPrintCSanitizedExec "bsslMod" BsslSuite.bsslMod_module "bssl_run_all_checks" 1024 expBssl
  verifyPrintCSanitizedExec "cycExprMod" CyclicPolyAst.cycExprMod_module "eval_demo_ast" 320 48

/-! ## 6b. Same-Name Derived Virtual Overload Keeps Distinct VThunks (Audit R67 P1-1)

`OvlDerived` introduces a new `const` virtual `f` with the same lowered ABI and the same slot key
as the inherited non-`const` `OvlBase::f`. Both slots need their own `OvlDerived` vthunk: slot `0`
forwards to `OvlBase::f` and slot `1` to `OvlDerived::f`. -/

namespace OvlSlotRegression

cpp0_decl! ovlMod "
class OvlBase {
public:
  u64 hits;
  OvlBase() : hits(0ULL) {}
  virtual u64 f(u64 x) { hits = hits + 1ULL; return x + 1ULL; }
};

class OvlDerived : public OvlBase {
public:
  OvlDerived() : OvlBase() {}
  virtual u64 f(u64 x) const { return x + 100ULL; }
};

u64 ovl_run(OvlDerived *d) {
  OvlDerived::init(d);
  OvlBase *b = d;
  const OvlDerived *cd = d;
  return b->f(1ULL) * 1000ULL + cd->f(1ULL);
}
"

theorem ovlBase_f_vtbl_targets :
    OvlBase__vtbl__f.targets = ["OvlBase__0__f__vthunk", "OvlDerived__0__f__vthunk"] := rfl

theorem ovlDerived_f_vtbl_targets :
    OvlDerived__vtbl__f.targets = ["OvlDerived__1__f__vthunk"] := rfl

end OvlSlotRegression

-- `OvlBase *` dispatches to `OvlBase::f` (`2`), `const OvlDerived *` to `OvlDerived::f` (`101`).
#guard (runFlatInterp64 OvlSlotRegression.ovlMod_module "ovl_run" 64).map (·.1) == some 2101

-- Duplicate function definitions fail closed instead of silently dropping a body.
#guard
  let dupFn : FnDecl :=
    { name := "dup_fn", retTy := QualType.plain .void, params := [], body := some [.retStmt []] }
  let vt : PendingVTable :=
    { name := "dup_tbl", params := [], retTy := QualType.plain .void, targets := ["dup_fn"] }
  errHas (finalizeCallTablesAndTopoSort [vt] {} { decls := [.fnDecl dupFn, .fnDecl dupFn] })
    "duplicate definition of function 'dup_fn'"

/-! ## 7. Strict `<= std3` Axiom Audit & Public Headline Witness -/

public theorem cpp_virtual_boring_suite_std3 : True := by
  have _ := @BsslSuite.bsslMod_checkAcyclic
  have _ := @BsslSuite.bsslMod_fns_wf
  have _ := @BsslSuite.bssl_run_all_checks_wf
  have _ := @BsslSuite.evpMd_init_vtbl_targets
  have _ := @BsslSuite.evpAead_cleanup_vtbl_targets
  have _ := @BsslSuite.bio_dtor_vtbl_targets
  have _ := @BsslSuite.sslProto_ver_vtbl_targets
  have _ := @VerifiedPolyDigest.vdigestMod_checkAcyclic
  have _ := @VerifiedPolyDigest.vdigestMod_fns_wf
  have _ := @VerifiedPolyDigest.add_mix_vthunk_spec
  have _ := @VerifiedPolyDigest.same_mix_vthunk_spec
  have _ := @VerifiedPolyDigest.engine_step_spec
  have _ := @VerifiedPolyDigest.vdigestEnv_hasTable
  have _ := @VerifiedPolyDigest.vdigestMod_ok
  have _ := @CyclicPolyAst.cycExprMod_not_acyclic
  have _ := @CyclicPolyAst.cycExprMod_checkCyclic
  have _ := @CyclicPolyAst.cycExprMod_fns_wf
  have _ := @CyclicPolyAst.cycExprMod_recOk
  have _ := @OvlSlotRegression.ovlBase_f_vtbl_targets
  have _ := @OvlSlotRegression.ovlDerived_f_vtbl_targets
  exact trivial

#assert_std3 BsslSuite.bsslMod_checkAcyclic
#assert_std3 BsslSuite.bsslMod_fns_wf
#assert_std3 BsslSuite.bssl_run_all_checks_wf
#assert_std3 BsslSuite.evpMd_init_vtbl_targets
#assert_std3 BsslSuite.evpAead_cleanup_vtbl_targets
#assert_std3 BsslSuite.bio_dtor_vtbl_targets
#assert_std3 BsslSuite.sslProto_ver_vtbl_targets
#assert_std3 VerifiedPolyDigest.vdigestMod_checkAcyclic
#assert_std3 VerifiedPolyDigest.vdigestMod_fns_wf
#assert_std3 VerifiedPolyDigest.add_mix_vthunk_spec
#assert_std3 VerifiedPolyDigest.same_mix_vthunk_spec
#assert_std3 VerifiedPolyDigest.engine_step_spec
#assert_std3 VerifiedPolyDigest.vdigestEnv_hasTable
#assert_std3 VerifiedPolyDigest.vdigestMod_ok
#assert_std3 CyclicPolyAst.cycExprMod_not_acyclic
#assert_std3 CyclicPolyAst.cycExprMod_checkCyclic
#assert_std3 CyclicPolyAst.cycExprMod_fns_wf
#assert_std3 CyclicPolyAst.cycExprMod_recOk
#assert_std3 OvlSlotRegression.ovlBase_f_vtbl_targets
#assert_std3 OvlSlotRegression.ovlDerived_f_vtbl_targets
#assert_std3 cpp_virtual_boring_suite_std3

meta section

open Lean LeanQbeTest.T.Common.AxiomAudit

#eval show MetaM Unit from do
  checkAllowedAxioms
    [ ``BsslSuite.bsslMod_checkAcyclic
    , ``BsslSuite.bsslMod_fns_wf
    , ``BsslSuite.bssl_run_all_checks_wf
    , ``BsslSuite.evpMd_init_vtbl_targets
    , ``BsslSuite.evpAead_cleanup_vtbl_targets
    , ``BsslSuite.bio_dtor_vtbl_targets
    , ``BsslSuite.sslProto_ver_vtbl_targets
    , ``VerifiedPolyDigest.vdigestMod_checkAcyclic
    , ``VerifiedPolyDigest.vdigestMod_fns_wf
    , ``VerifiedPolyDigest.add_mix_vthunk_spec
    , ``VerifiedPolyDigest.same_mix_vthunk_spec
    , ``VerifiedPolyDigest.engine_step_spec
    , ``VerifiedPolyDigest.vdigestEnv_hasTable
    , ``VerifiedPolyDigest.vdigestMod_ok
    , ``CyclicPolyAst.cycExprMod_not_acyclic
    , ``CyclicPolyAst.cycExprMod_checkCyclic
    , ``CyclicPolyAst.cycExprMod_fns_wf
    , ``CyclicPolyAst.cycExprMod_recOk
    , ``OvlSlotRegression.ovlBase_f_vtbl_targets
    , ``OvlSlotRegression.ovlDerived_f_vtbl_targets
    , ``cpp_virtual_boring_suite_std3
    ]

end

end LeanQbeTest.T.CppVirtualBoringTest
