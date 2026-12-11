/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.IL
import LeanQbe.T.Module
import LeanQbe.T.FlatLemmas
import LeanQbe.T.WPGenLemmas
import LeanQbe.T.SemExt.CT
import LeanQbe.T.Logic.SpecTable
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Det.Reloc
import LeanQbe.T.Det.RelocCheck
import LeanQbe.T.Det.RelocLockstep
import LeanQbe.T.Det.RelocBoundary
import LeanQbe.T.FlatInterp
import LeanQbe.T.PrintC
import LeanQbe.T.FastInterp.Compile
import LeanQbe.T.FastInterp.SlotAlloc
import LeanQbe.T.FastInterp.Fuse
import LeanQbe.T.FastInterp.VMLemmas
import LeanQbe.T.FastInterp.Pack64
import LeanQbe.T.FastInterp.Pack64VM
import LeanQbe.T.FastInterp.Pack64Lemmas
import LeanQbe.T.Frontend.C0.Elab
import LeanQbe.T.Frontend.C0.RecordBytesElab
import LeanQbe.T.Frontend.C0.Cpp.Lower
import LeanQbe.T.Frontend.C0.Cpp.Elab
import LeanQbe.T.Frontend.C0.Cpp.Obj.MethodStruct
import LeanQbe.T.Std.Alloc.Src.PageBuddy
import LeanQbe.T.Std.Alloc.Src.Slab
import LeanQbe.T.Native.Std3Guard
import LeanQbeTest.T.BoringSslDispatchDemoCommon
meta import Lean.Elab.Command
meta import LeanQbe.T.Module
meta import LeanQbe.T.FlatInterp
meta import LeanQbe.T.PrintC
meta import LeanQbe.T.FastInterp.Compile
meta import LeanQbe.T.FastInterp.SlotAlloc
meta import LeanQbe.T.FastInterp.Fuse
meta import LeanQbe.T.FastInterp.VMLemmas
meta import LeanQbe.T.FastInterp.Pack64
meta import LeanQbe.T.FastInterp.Pack64VM
meta import LeanQbe.T.FastInterp.Pack64Lemmas
meta import LeanQbe.T.Frontend.C0.Elab
meta import LeanQbe.T.Frontend.C0.RecordBytesElab
meta import LeanQbe.T.Frontend.C0.Cpp.Lower
meta import LeanQbe.T.Frontend.C0.Cpp.Elab
meta import LeanQbe.T.Frontend.C0.Cpp.Obj.MethodStruct
meta import LeanQbe.T.Std.Alloc.Src.PageBuddy
meta import LeanQbe.T.Std.Alloc.Src.Slab
meta import LeanQbe.T.Native.Std3Guard

/-!
# BoringSSL Method-Struct Defunctionalization, DOIT CT, & Container Closure Tests (`CO-2b`, `IC-2c`)

Arch-isolated (`0` `Amd64`/`Arm64` imports, strict `[M6]` private-import leaf test, `<= std3`):
1. Closed-world BoringSSL C method-struct defunctionalization (`Obj/MethodStruct.lean`) across ALL
   6 BoringSSL method-struct families (`EVP_MD`, `EVP_CIPHER`, `EVP_AEAD` with parameter-block
   struct, `BIO_METHOD` with `void *parg`, `SSL_PROTOCOL_METHOD` with `bool is_dtls`, and 6-arg
   `EC_METHOD`), mixing scalar metadata with nullable function-pointer slots (`0U = NULL`,
   `1U..K -> CallTable`), positional & C99 designated initializers, zero `.rodata` relocations,
   `c0_record_bytes!` byte-for-byte parity with `emitAllMethodStructRodata`, and negative ABI /
   nonnull / unknown-field guards.
2. `IC-2c` DOIT constant-time alignment: `fnIsDoitSafe = true` on all 6 BoringSSL method-struct
   dispatchers AND on `BoringSslDispatchDemoCommon.bsslDemoMod_module`, plus `ObsSem.ct`
   `Func.IsCT` & `Func.ct_noninterference` proofs via `WpEnvG.HasTableCt` and
   `Func.IsCT_of_callTable`.
3. `Det/Reloc` Theorem B (`relocCheck = true`, `FnRelocOK`, `detOutcome_reloc_any_valid`) confirming
   `u32` slot tags are `.scal` with zero `.rodata` fn-ptr relocations.
4. 3-way execution parity (`FlatInterp` vs `FastInterp` `Pack64` opcode `131` vs `PrintC` C99
   `-Wall -Werror -fsanitize=address,undefined`).
5. `BoringContainers.lean` TLS 1.3 gap closure: `UniquePtr<Base>` polymorphic virtual dtor via
   `cpp0::destroy`, `UniquePtr ==/!=` & `swap`, stack-local & memory-backed `InplaceVector`
   (`front`/`back`/`TryResize`/`Shrink`/`TryCopyFrom`/`pop_back`/`try_push_back` + RAII dtor),
   `Array` (`CopyFrom`/`front`/`back`/`Shrink`/`subspan`/`first`/`last`), and `span`
   (`front`/`back`) verified across `FlatInterp`, `FastInterp`, and `PrintC` ASan+UBSan (`0` leaks).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbeTest.T.BoringSslMethodStructTest

open Std Std.ExtHashMap
open LeanQbe.T hiding TFlatFn
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Frontend.C0.Cpp
open LeanQbe.T.FastInterp
open LeanQbe.T.Std.Alloc.Src.Slab

/-! ## 0. Architecture-Isolation Guard (`0` `Amd64` / `Arm64` Imports) -/

#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let archMods := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
    s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !archMods.isEmpty then
    throwError "BoringSslMethodStructTest leaked arch imports: {archMods.toList}"

private def strHas (hay needle : String) : Bool :=
  (hay.splitOn needle).length > 1

private def errHas {α : Type} (res : Except String α) (needle : String) : Bool :=
  match res with
  | .error msg => strHas msg needle
  | .ok _ => false

/-! ## 1. All 6 BoringSSL C Method-Struct Families (`CO-2b`) -/

private def bsslMethodStructDeclsSrc : String := "
typedef struct {
  uint32_t acc;
  uint32_t count;
} EvpMdCtx;

typedef struct {
  uint32_t state;
  uint32_t cleaned;
  uint32_t ctrl_seen;
} EvpCipherCtx;

typedef struct {
  uint32_t key_tag;
  uint32_t scrubbed;
} EvpAeadCtx;

typedef struct {
  uint8_t *out;
  uint8_t *out_tag;
  uint64_t *out_tag_len;
  uint64_t max_out_tag_len;
  const uint8_t *nonce;
  uint64_t nonce_len;
  const uint8_t *in;
  uint64_t in_len;
  const uint8_t *ad;
  uint64_t ad_len;
} AeadSealParams;

typedef struct {
  uint8_t *buf;
  uint32_t cap;
  uint32_t pos;
  uint32_t lifecycle;
} BioCtx;

typedef struct {
  uint32_t completed;
  uint32_t flags;
} SslState;

typedef struct {
  uint32_t curve_id;
  uint32_t finished;
} EcGroup;

typedef struct {
  uint64_t x;
  uint64_t y;
} EcPoint;

/* 1. EVP_MD: scalar metadata + void-returning init/update/final_md */
typedef struct evp_md_st {
  uint32_t type;
  uint32_t md_size;
  uint32_t flags;
  uint32_t block_size;
  uint32_t ctx_size;
  /* nonnull */ void (*init)(EvpMdCtx *ctx);
  /* nonnull */ void (*update)(EvpMdCtx *ctx, const uint8_t *data, uint64_t len);
  /* nonnull */ void (*final_md)(EvpMdCtx *ctx, uint8_t *out);
} EVP_MD;

/* 2. EVP_CIPHER: scalar metadata + nullable cleanup & ctrl */
typedef struct evp_cipher_st {
  uint32_t nid;
  uint32_t block_size;
  uint32_t key_len;
  uint32_t iv_len;
  uint32_t ctx_size;
  uint32_t flags;
  /* nonnull */ int32_t (*init)(EvpCipherCtx *ctx, const uint8_t *key,
      const uint8_t *iv, int32_t enc);
  /* nonnull */ int32_t (*cipher)(EvpCipherCtx *ctx, uint8_t *out,
      const uint8_t *in, uint64_t inl);
  void (*cleanup)(EvpCipherCtx *ctx);
  int32_t (*ctrl)(EvpCipherCtx *ctx, int32_t type, int32_t arg, void *ptr);
} EVP_CIPHER;

/* 3. EVP_AEAD: parameter-block struct pointer (2 args <= 6 GPR) + nullable cleanup */
typedef struct evp_aead_st {
  uint8_t key_len;
  uint8_t nonce_len;
  uint8_t overhead;
  uint8_t max_tag_len;
  uint32_t flags;
  /* nonnull */ int32_t (*seal_scatter)(const EvpAeadCtx *ctx, const AeadSealParams *p);
  void (*cleanup)(EvpAeadCtx *ctx);
} EVP_AEAD;

/* 4. BIO_METHOD: stream ops + void *parg ctrl + nullable create/destroy */
typedef struct bio_method_st {
  int32_t type;
  /* nonnull */ int32_t (*bwrite)(BioCtx *bio, const uint8_t *buf, uint32_t len);
  /* nonnull */ int32_t (*bread)(BioCtx *bio, uint8_t *buf, uint32_t len);
  /* nonnull */ int64_t (*ctrl)(BioCtx *bio, int32_t cmd, int64_t larg, void *parg);
  int32_t (*create)(BioCtx *bio);
  int32_t (*destroy)(BioCtx *bio);
} BIO_METHOD;

/* 5. SSL_PROTOCOL_METHOD: bool is_dtls + mixed scalar + void hook */
typedef struct ssl_protocol_method_st {
  bool is_dtls;
  uint32_t min_ver;
  /* nonnull */ uint16_t (*version_from_wire)(uint16_t wire);
  /* nonnull */ int32_t (*write_message)(BioCtx *bio, const BIO_METHOD *bm,
      const uint8_t *msg, uint32_t len);
  /* nonnull */ void (*on_handshake_complete)(SslState *st);
} SSL_PROTOCOL_METHOD;

/* 6. EC_METHOD: 6-arg mul (exact x86-64 GPR ceiling) + nullable group_finish */
typedef struct ec_method_st {
  uint32_t curve_nid;
  uint32_t field_bits;
  /* nonnull */ int32_t (*mul)(const EcGroup *g, EcPoint *r, const uint64_t *g_scalar,
      const EcPoint *p, const uint64_t *p_scalar, uint64_t flags);
  void (*group_finish)(EcGroup *g);
} EC_METHOD;

/* --- Concrete target implementations --- */

void sha256_init(EvpMdCtx *ctx) {
  ctx->acc = 0x256U;
  ctx->count = 0U;
}

void sha256_update(EvpMdCtx *ctx, const uint8_t *data, uint64_t len) {
  uint64_t i = 0ULL;
  while (i < len) {
    ctx->acc = (ctx->acc * 31U) + (uint32_t)data[i];
    ctx->count = ctx->count + 1U;
    i = i + 1ULL;
  }
}

void sha256_final(EvpMdCtx *ctx, uint8_t *out) {
  out[0] = (uint8_t)(ctx->acc & 0xFFU);
  out[1] = (uint8_t)((ctx->acc >> 8) & 0xFFU);
  out[2] = (uint8_t)(ctx->count & 0xFFU);
  out[3] = 0x25U;
}

void sha384_init(EvpMdCtx *ctx) {
  ctx->acc = 0x384U;
  ctx->count = 0U;
}

void sha384_update(EvpMdCtx *ctx, const uint8_t *data, uint64_t len) {
  uint64_t i = 0ULL;
  while (i < len) {
    ctx->acc = (ctx->acc * 131U) ^ (uint32_t)data[i];
    ctx->count = ctx->count + 1U;
    i = i + 1ULL;
  }
}

void sha384_final(EvpMdCtx *ctx, uint8_t *out) {
  out[0] = (uint8_t)(ctx->acc & 0xFFU);
  out[1] = (uint8_t)((ctx->acc >> 8) & 0xFFU);
  out[2] = (uint8_t)(ctx->count & 0xFFU);
  out[3] = 0x38U;
}

int32_t aes_ctr_init(EvpCipherCtx *ctx, const uint8_t *key, const uint8_t *iv, int32_t enc) {
  ctx->state = (uint32_t)key[0] + (uint32_t)iv[0] + (uint32_t)enc;
  ctx->cleaned = 0U;
  ctx->ctrl_seen = 0U;
  return 1;
}

int32_t aes_ctr_cipher(EvpCipherCtx *ctx, uint8_t *out, const uint8_t *in, uint64_t inl) {
  uint64_t i = 0ULL;
  while (i < inl) {
    out[i] = (uint8_t)(in[i] ^ (uint8_t)(ctx->state & 0xFFU));
    i = i + 1ULL;
  }
  return (int32_t)inl;
}

int32_t aes_cbc_init(EvpCipherCtx *ctx, const uint8_t *key, const uint8_t *iv, int32_t enc) {
  ctx->state = ((uint32_t)key[0] << 1) ^ (uint32_t)iv[0] ^ (uint32_t)enc;
  ctx->cleaned = 0U;
  ctx->ctrl_seen = 0U;
  return 1;
}

int32_t aes_cbc_cipher(EvpCipherCtx *ctx, uint8_t *out, const uint8_t *in, uint64_t inl) {
  uint64_t i = 0ULL;
  while (i < inl) {
    out[i] = (uint8_t)(in[i] + (uint8_t)(ctx->state & 0xFFU));
    i = i + 1ULL;
  }
  return (int32_t)inl;
}

void aes_cbc_cleanup(EvpCipherCtx *ctx) {
  ctx->state = 0U;
  ctx->cleaned = 1U;
}

int32_t aes_cbc_ctrl(EvpCipherCtx *ctx, int32_t type, int32_t arg, void *ptr) {
  uint32_t *out_flag = (uint32_t *)ptr;
  ctx->ctrl_seen = (uint32_t)(type + arg);
  if (out_flag != NULL) {
    *out_flag = ctx->ctrl_seen;
  }
  return 1;
}

int32_t aead_gcm_seal(const EvpAeadCtx *ctx, const AeadSealParams *p) {
  uint64_t i = 0ULL;
  uint8_t tag = (uint8_t)(ctx->key_tag & 0xFFU);
  while (i < p->in_len) {
    p->out[i] = (uint8_t)(p->in[i] ^ p->nonce[0] ^ tag);
    tag = (uint8_t)(tag + p->out[i]);
    i = i + 1ULL;
  }
  if (p->ad_len > 0ULL) {
    tag = (uint8_t)(tag ^ p->ad[0]);
  }
  if (p->max_out_tag_len < 1ULL) {
    return 0;
  }
  p->out_tag[0] = tag;
  *(p->out_tag_len) = 1ULL;
  return 1;
}

int32_t aead_chacha_seal(const EvpAeadCtx *ctx, const AeadSealParams *p) {
  uint64_t i = 0ULL;
  uint8_t tag = (uint8_t)((ctx->key_tag + 0x5AU) & 0xFFU);
  while (i < p->in_len) {
    p->out[i] = (uint8_t)(p->in[i] + p->nonce[0] + tag);
    tag = (uint8_t)(tag ^ p->out[i]);
    i = i + 1ULL;
  }
  if (p->ad_len > 0ULL) {
    tag = (uint8_t)(tag + p->ad[0]);
  }
  if (p->max_out_tag_len < 1ULL) {
    return 0;
  }
  p->out_tag[0] = tag;
  *(p->out_tag_len) = 1ULL;
  return 1;
}

void aead_chacha_cleanup(EvpAeadCtx *ctx) {
  ctx->key_tag = 0U;
  ctx->scrubbed = 1U;
}

int32_t bio_mem_write(BioCtx *bio, const uint8_t *buf, uint32_t len) {
  uint32_t i = 0U;
  while (i < len && bio->pos < bio->cap) {
    bio->buf[bio->pos] = buf[i];
    bio->pos = bio->pos + 1U;
    i = i + 1U;
  }
  return (int32_t)i;
}

int32_t bio_mem_read(BioCtx *bio, uint8_t *buf, uint32_t len) {
  uint32_t i = 0U;
  while (i < len && i < bio->pos) {
    buf[i] = bio->buf[i];
    i = i + 1U;
  }
  return (int32_t)i;
}

int64_t bio_mem_ctrl(BioCtx *bio, int32_t cmd, int64_t larg, void *parg) {
  uint32_t *outp = (uint32_t *)parg;
  if (cmd == 1 && outp != NULL) {
    *outp = bio->pos;
  }
  return (int64_t)bio->pos + larg;
}

int32_t bio_mem_create(BioCtx *bio) {
  bio->lifecycle = bio->lifecycle + 1U;
  return 1;
}

int32_t bio_mem_destroy(BioCtx *bio) {
  bio->lifecycle = bio->lifecycle + 10U;
  return 1;
}

int32_t bio_sink_write(BioCtx *bio, const uint8_t *buf, uint32_t len) {
  uint32_t i = 0U;
  uint32_t sum = 0U;
  while (i < len) {
    sum = sum + (uint32_t)buf[i];
    i = i + 1U;
  }
  bio->pos = bio->pos + len;
  bio->lifecycle = bio->lifecycle + (sum & 0xFFU);
  return (int32_t)len;
}

int32_t bio_sink_read(BioCtx *bio, uint8_t *buf, uint32_t len) {
  (void)bio;
  (void)buf;
  (void)len;
  return 0;
}

int64_t bio_sink_ctrl(BioCtx *bio, int32_t cmd, int64_t larg, void *parg) {
  (void)cmd;
  (void)parg;
  return (int64_t)bio->pos + larg + 100LL;
}
"

private def bsslMethodStructClientsSrc : String := "
uint16_t tls13_version_from_wire(uint16_t wire) {
  return (uint16_t)(wire + 1U);
}

int32_t tls13_write_message(BioCtx *bio, const BIO_METHOD *bm,
    const uint8_t *msg, uint32_t len) {
  return bm->bwrite(bio, msg, len);
}

void tls13_on_complete(SslState *st) {
  st->completed = st->completed + 1U;
  st->flags = st->flags | 0x10U;
}

uint16_t dtls13_version_from_wire(uint16_t wire) {
  return (uint16_t)(wire ^ 0x00FFU);
}

int32_t dtls13_write_message(BioCtx *bio, const BIO_METHOD *bm,
    const uint8_t *msg, uint32_t len) {
  int32_t n = bm->bwrite(bio, msg, len);
  return n + 1;
}

void dtls13_on_complete(SslState *st) {
  st->completed = st->completed + 2U;
  st->flags = st->flags | 0x20U;
}

int32_t ec_p256_mul(const EcGroup *g, EcPoint *r, const uint64_t *g_scalar,
    const EcPoint *p, const uint64_t *p_scalar, uint64_t flags) {
  r->x = (p->x * (*p_scalar)) + (*g_scalar) + (uint64_t)g->curve_id;
  r->y = p->y ^ flags;
  return 1;
}

int32_t ec_p384_mul(const EcGroup *g, EcPoint *r, const uint64_t *g_scalar,
    const EcPoint *p, const uint64_t *p_scalar, uint64_t flags) {
  r->x = (p->x * (*p_scalar)) ^ (*g_scalar) ^ (uint64_t)g->curve_id;
  r->y = p->y + flags + 384ULL;
  return 1;
}

void ec_p384_finish(EcGroup *g) {
  g->finished = 1U;
}

/* --- Static const method-struct descriptors (positional & designated, with NULL slots!) --- */

static const EVP_MD kSha256Md = {
  672, 32, 0, 64, 8, sha256_init, sha256_update, sha256_final
};

static const EVP_MD kSha384Md = {
  .type = 673,
  .md_size = 48,
  .flags = 1,
  .block_size = 128,
  .ctx_size = 8,
  .init = sha384_init,
  .update = sha384_update,
  .final_md = sha384_final
};

static const EVP_CIPHER kAes128CtrCipher = {
  .nid = 904,
  .block_size = 1,
  .key_len = 16,
  .iv_len = 16,
  .ctx_size = 12,
  .flags = 0,
  .init = aes_ctr_init,
  .cipher = aes_ctr_cipher,
  .cleanup = NULL,
  .ctrl = NULL
};

static const EVP_CIPHER kAes256CbcCipher = {
  .nid = 427,
  .block_size = 16,
  .key_len = 32,
  .iv_len = 16,
  .ctx_size = 12,
  .flags = 2,
  .init = aes_cbc_init,
  .cipher = aes_cbc_cipher,
  .cleanup = aes_cbc_cleanup,
  .ctrl = aes_cbc_ctrl
};

static const EVP_AEAD kAes128GcmAead = {
  .key_len = 16,
  .nonce_len = 12,
  .overhead = 16,
  .max_tag_len = 16,
  .flags = 0,
  .seal_scatter = aead_gcm_seal,
  .cleanup = NULL
};

static const EVP_AEAD kChaCha20Aead = {
  .key_len = 32,
  .nonce_len = 12,
  .overhead = 16,
  .max_tag_len = 16,
  .flags = 1,
  .seal_scatter = aead_chacha_seal,
  .cleanup = aead_chacha_cleanup
};

static const BIO_METHOD kMemBioMethod = {
  .type = 1,
  .bwrite = bio_mem_write,
  .bread = bio_mem_read,
  .ctrl = bio_mem_ctrl,
  .create = bio_mem_create,
  .destroy = bio_mem_destroy
};

static const BIO_METHOD kSinkBioMethod = {
  .type = 2,
  .bwrite = bio_sink_write,
  .bread = bio_sink_read,
  .ctrl = bio_sink_ctrl,
  .create = NULL,
  .destroy = NULL
};

static const SSL_PROTOCOL_METHOD kTls13Method = {
  .is_dtls = false,
  .min_ver = 0x0304,
  .version_from_wire = tls13_version_from_wire,
  .write_message = tls13_write_message,
  .on_handshake_complete = tls13_on_complete
};

static const SSL_PROTOCOL_METHOD kDtls13Method = {
  .is_dtls = true,
  .min_ver = 0xFEFC,
  .version_from_wire = dtls13_version_from_wire,
  .write_message = dtls13_write_message,
  .on_handshake_complete = dtls13_on_complete
};

static const EC_METHOD kP256Method = {
  .curve_nid = 415,
  .field_bits = 256,
  .mul = ec_p256_mul,
  .group_finish = NULL
};

static const EC_METHOD kP384Method = {
  .curve_nid = 715,
  .field_bits = 384,
  .mul = ec_p384_mul,
  .group_finish = ec_p384_finish
};

/* --- Dispatch clients using idiomatic BoringSSL C syntax: p->m(args...) & p->m != NULL --- */

uint32_t evp_md_run(const EVP_MD *md, EvpMdCtx *ctx,
    const uint8_t *in, uint64_t len, uint8_t *out) {
  md->init(ctx);
  md->update(ctx, in, len);
  md->final_md(ctx, out);
  return md->md_size + (uint32_t)out[0] + ((uint32_t)out[3] << 8);
}

uint32_t evp_cipher_run(const EVP_CIPHER *ciph, EvpCipherCtx *ctx,
    uint8_t *out, const uint8_t *in, uint64_t len, uint32_t *ctrl_out) {
  (void)ciph->init(ctx, in, in + 1, 1);
  int32_t n = ciph->cipher(ctx, out, in, len);
  if (ciph->ctrl != NULL) {
    (void)ciph->ctrl(ctx, 7, 3, (void *)ctrl_out);
  }
  if (ciph->cleanup != NULL) {
    ciph->cleanup(ctx);
  }
  return (uint32_t)n + (uint32_t)out[0] + (ctx->cleaned << 8) + (ctx->ctrl_seen << 12);
}

uint32_t evp_aead_run(const EVP_AEAD *aead, EvpAeadCtx *ctx, const AeadSealParams *p) {
  int32_t ok = aead->seal_scatter(ctx, p);
  if (aead->cleanup != NULL) {
    aead->cleanup(ctx);
  }
  return (uint32_t)ok + ((uint32_t)p->out_tag[0] << 4) + (ctx->scrubbed << 12);
}

uint32_t bio_ssl_run(const SSL_PROTOCOL_METHOD *pm, const BIO_METHOD *bm,
    BioCtx *bio, SslState *st, const uint8_t *msg, uint32_t len, uint32_t *ctrl_out) {
  if (bm->create != NULL) {
    (void)bm->create(bio);
  }
  uint16_t ver = pm->version_from_wire(0x0303U);
  int32_t wn = pm->write_message(bio, bm, msg, len);
  int64_t cv = bm->ctrl(bio, 1, 2LL, (void *)ctrl_out);
  pm->on_handshake_complete(st);
  if (bm->destroy != NULL) {
    (void)bm->destroy(bio);
  }
  uint32_t dtls_bit = pm->is_dtls ? 1U : 0U;
  return (uint32_t)ver + ((uint32_t)wn << 12) + ((uint32_t)(cv & 0xFFLL) << 16) +
    (st->completed << 24) + (bio->lifecycle << 26) + (dtls_bit << 31);
}

uint64_t ec_method_run(const EC_METHOD *ec, EcGroup *g, EcPoint *r,
    const uint64_t *gs, const EcPoint *p, const uint64_t *ps) {
  (void)ec->mul(g, r, gs, p, ps, 0x0FULL);
  if (ec->group_finish != NULL) {
    ec->group_finish(g);
  }
  return r->x + r->y + (uint64_t)g->finished * 1000ULL + (uint64_t)ec->field_bits;
}

/* Unified pipeline across all 6 BoringSSL C method-struct families (profile 0 or 1).
   Caller supplies a 1024-byte 8-byte-aligned arena; all descriptors & contexts live inside it. */
uint64_t bssl_methodstruct_pipeline(uint8_t *arena, uint32_t profile) {
  EVP_MD *md = (EVP_MD *)(arena + 256);
  EVP_CIPHER *ciph = (EVP_CIPHER *)(arena + 320);
  EVP_AEAD *aead = (EVP_AEAD *)(arena + 384);
  BIO_METHOD *bm = (BIO_METHOD *)(arena + 448);
  SSL_PROTOCOL_METHOD *pm = (SSL_PROTOCOL_METHOD *)(arena + 512);
  EC_METHOD *ec = (EC_METHOD *)(arena + 576);
  EvpMdCtx *md_ctx = (EvpMdCtx *)(arena + 640);
  EvpCipherCtx *ciph_ctx = (EvpCipherCtx *)(arena + 672);
  EvpAeadCtx *aead_ctx = (EvpAeadCtx *)(arena + 704);
  AeadSealParams *ap = (AeadSealParams *)(arena + 736);
  BioCtx *bio = (BioCtx *)(arena + 832);
  SslState *st = (SslState *)(arena + 864);
  EcGroup *ecg = (EcGroup *)(arena + 880);
  EcPoint *ecp = (EcPoint *)(arena + 896);
  EcPoint *ecr = (EcPoint *)(arena + 912);
  uint64_t *tag_len = (uint64_t *)(arena + 928);
  uint32_t *ciph_ctrl = (uint32_t *)(arena + 936);
  uint32_t *bio_ctrl = (uint32_t *)(arena + 944);
  uint64_t *g_sc = (uint64_t *)(arena + 952);
  uint64_t *p_sc = (uint64_t *)(arena + 960);

  *tag_len = 0ULL;
  *ciph_ctrl = 0U;
  *bio_ctrl = 0U;
  *g_sc = 5ULL;
  *p_sc = 3ULL;

  if (profile == 0U) {
    kSha256Md__init(md);
    kAes128CtrCipher__init(ciph);
    kAes128GcmAead__init(aead);
    kMemBioMethod__init(bm);
    kTls13Method__init(pm);
    kP256Method__init(ec);
  } else {
    kSha384Md__init(md);
    kAes256CbcCipher__init(ciph);
    kChaCha20Aead__init(aead);
    kSinkBioMethod__init(bm);
    kDtls13Method__init(pm);
    kP384Method__init(ec);
  }

  /* arena slices: [0..3]=in, [16..19]=md_out, [32..35]=ciph_out,
     [48..51]=aead_out, [64..67]=tag, [80..83]=nonce, [96..99]=ad, [112..127]=bio */
  arena[0] = 0x41U;
  arena[1] = 0x42U;
  arena[2] = 0x43U;
  arena[3] = 0x44U;
  arena[80] = 0x09U;
  arena[96] = 0x07U;

  uint32_t r_md = evp_md_run(md, md_ctx, arena, 4ULL, arena + 16);
  uint32_t r_ciph = evp_cipher_run(ciph, ciph_ctx, arena + 32, arena, 4ULL, ciph_ctrl);

  aead_ctx->key_tag = 0x22U;
  aead_ctx->scrubbed = 0U;
  ap->out = arena + 48;
  ap->out_tag = arena + 64;
  ap->out_tag_len = tag_len;
  ap->max_out_tag_len = 4ULL;
  ap->nonce = arena + 80;
  ap->nonce_len = 1ULL;
  ap->in = arena;
  ap->in_len = 4ULL;
  ap->ad = arena + 96;
  ap->ad_len = 1ULL;
  uint32_t r_aead = evp_aead_run(aead, aead_ctx, ap);

  bio->buf = arena + 112;
  bio->cap = 16U;
  bio->pos = 0U;
  bio->lifecycle = 0U;
  st->completed = 0U;
  st->flags = 0U;
  uint32_t r_ssl = bio_ssl_run(pm, bm, bio, st, arena, 4U, bio_ctrl);

  ecg->curve_id = ec->curve_nid;
  ecg->finished = 0U;
  ecp->x = 11ULL;
  ecp->y = 29ULL;
  ecr->x = 0ULL;
  ecr->y = 0ULL;
  uint64_t r_ec = ec_method_run(ec, ecg, ecr, g_sc, ecp, p_sc);

  return ((uint64_t)r_md) ^ ((uint64_t)r_ciph << 11) ^ ((uint64_t)r_aead << 21) ^
    ((uint64_t)r_ssl << 31) ^ (r_ec << 3) ^ ((uint64_t)(*ciph_ctrl) << 5) ^
    ((uint64_t)(*bio_ctrl) << 7) ^ ((*tag_len) << 2);
}
"

private def bsslMethodStructSrc : String :=
  bsslMethodStructDeclsSrc ++ bsslMethodStructClientsSrc

-- Pure plan, C0 TU, and zero-relocation `.rodata` validation
private def checkMethodStructPlanAndRodata : Bool :=
  match compileMethodStructsToC0TU bsslMethodStructSrc with
  | .error _ => false
  | .ok (tu, plan, rodata) =>
    -- All 6 method structs, 12 static const instances, 12 zero-reloc `.rodata` blobs
    plan.defs.length == 6 &&
    plan.insts.length == 12 &&
    rodata.length == 12 &&
    -- Tightly scoped per-(Struct, Field) CallTables (no cross-struct merging!)
    plan.getTag? "EVP_MD" "init" "sha256_init" == some 1 &&
    plan.getTag? "EVP_MD" "init" "sha384_init" == some 2 &&
    -- Nullable slots encode `0` for `NULL` and `1` for concrete target!
    plan.getInstTag? "kAes128CtrCipher" "cleanup" == some 0 &&
    plan.getInstTag? "kAes128CtrCipher" "ctrl" == some 0 &&
    plan.getInstTag? "kAes256CbcCipher" "cleanup" == some 1 &&
    plan.getInstTag? "kAes256CbcCipher" "ctrl" == some 1 &&
    plan.getInstTag? "kAes128GcmAead" "cleanup" == some 0 &&
    plan.getInstTag? "kChaCha20Aead" "cleanup" == some 1 &&
    plan.getInstTag? "kMemBioMethod" "create" == some 1 &&
    plan.getInstTag? "kMemBioMethod" "destroy" == some 1 &&
    plan.getInstTag? "kSinkBioMethod" "create" == some 0 &&
    plan.getInstTag? "kSinkBioMethod" "destroy" == some 0 &&
    plan.getInstTag? "kP256Method" "group_finish" == some 0 &&
    plan.getInstTag? "kP384Method" "group_finish" == some 1 &&
    -- Generated `CallTableDecl`s present on parsed `C0.TranslationUnit`
    tu.callTables.length >= 16

#guard checkMethodStructPlanAndRodata

-- Negative tests: 13-arg raw EVP_AEAD ABI rejection, nonnull rejection, unknown field rejection
private def badRawAead13ArgSrc : String := "
typedef struct {
  uint32_t flags;
  int32_t (*seal_scatter)(void *ctx, uint8_t *out, uint8_t *tag, uint64_t *tag_len,
    uint64_t max_tag, const uint8_t *nonce, uint64_t nonce_len,
    const uint8_t *in, uint64_t in_len, const uint8_t *extra, uint64_t extra_len,
    const uint8_t *ad, uint64_t ad_len);
} RawEvpAead;
static const RawEvpAead kBad = { 0, NULL };
"

private def badNonnullSrc : String := "
typedef struct {
  uint32_t type;
  /* nonnull */ void (*init)(void *ctx);
} StrictMd;
static const StrictMd kBadMd = { 1, NULL };
"

private def badUnknownFieldSrc : String := "
typedef struct {
  uint32_t type;
  void (*init)(void *ctx);
} SimpleMd;
static const SimpleMd kBadMd = { .type = 1, .no_such_slot = NULL };
"

#guard errHas (desugarMethodStructsToC0 badRawAead13ArgSrc) "exceeding the x86-64 6-register"
#guard errHas (desugarMethodStructsToC0 badNonnullSrc) "non-nullable"
#guard errHas (desugarMethodStructsToC0 badUnknownFieldSrc) "unknown field"

-- Live end-to-end elaboration of `desugarMethodStructsToC0 bsslMethodStructSrc`
-- into BOTH `c0_record_bytes!` struct views AND `c0_decl! (wf := true, prune_inline := true)`!
local syntax "bssl_methodstruct_elab! " ident ident ident : command

local elab_rules : command
  | `(bssl_methodstruct_elab! $pfx:ident $srcId1:ident $srcId2:ident) => do
    let getStr (id : Lean.Ident) : Lean.Elab.Command.CommandElabM String :=
      Lean.Elab.Command.liftTermElabM do
        let env ← Lean.getEnv
        let fullName ← Lean.resolveGlobalConstNoOverload id
        match env.find? fullName with
        | some info =>
          match info.value? with
          | some (.lit (.strVal s)) => pure s
          | _ => throwError "expected string literal definition for '{id}'"
        | none => throwError "unknown source constant '{id}'"
    let srcVal := (← getStr srcId1) ++ (← getStr srcId2)
    let (c0Src, _) ← match desugarMethodStructsToC0 srcVal with
      | .ok r => pure r
      | .error e => throwError "desugarMethodStructsToC0 failed: {e}"
    elabC0DeclAndRecordBytes (some pfx.getId) none c0Src (emitWf := true) (pruneInline := true)

bssl_methodstruct_elab! bsslMs bsslMethodStructDeclsSrc bsslMethodStructClientsSrc

/-! ## 2. `c0_record_bytes!` Parity with Zero-Reloc `.rodata` & Acyclicity (`<= std3`) -/

theorem bsslMs_checkAcyclic : bsslMs_module.checkAcyclic = true := by t_kernel_rfl

theorem bsslMs_all_wf : ∀ f ∈ bsslMs_module.fns, f.Wf := by
  intro f hf
  simp only [bsslMs_module, bsslMs_fns, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact sha256_init_wf
  · exact sha256_update_wf
  · exact sha256_final_wf
  · exact sha384_init_wf
  · exact sha384_update_wf
  · exact sha384_final_wf
  · exact aes_ctr_init_wf
  · exact aes_ctr_cipher_wf
  · exact aes_cbc_init_wf
  · exact aes_cbc_cipher_wf
  · exact aes_cbc_cleanup_wf
  · exact aes_cbc_ctrl_wf
  · exact aead_gcm_seal_wf
  · exact aead_chacha_seal_wf
  · exact aead_chacha_cleanup_wf
  · exact bio_mem_write_wf
  · exact bio_mem_read_wf
  · exact bio_mem_ctrl_wf
  · exact bio_mem_create_wf
  · exact bio_mem_destroy_wf
  · exact bio_sink_write_wf
  · exact bio_sink_read_wf
  · exact bio_sink_ctrl_wf
  · exact tls13_version_from_wire_wf
  · exact tls13_write_message_wf
  · exact tls13_on_complete_wf
  · exact dtls13_version_from_wire_wf
  · exact dtls13_write_message_wf
  · exact dtls13_on_complete_wf
  · exact ec_p256_mul_wf
  · exact ec_p384_mul_wf
  · exact ec_p384_finish_wf
  · exact evp_md_run_wf
  · exact evp_cipher_run_wf
  · exact evp_aead_run_wf
  · exact bio_ssl_run_wf
  · exact ec_method_run_wf
  · exact bssl_methodstruct_pipeline_wf

private def kSha256MdBytes : List UInt8 :=
  [0xA0, 0x02, 0x00, 0x00, 0x20, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
   0x40, 0x00, 0x00, 0x00, 0x08, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00,
   0x01, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00]

private def kSha384MdBytes : List UInt8 :=
  [0xA1, 0x02, 0x00, 0x00, 0x30, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00,
   0x80, 0x00, 0x00, 0x00, 0x08, 0x00, 0x00, 0x00, 0x02, 0x00, 0x00, 0x00,
   0x02, 0x00, 0x00, 0x00, 0x02, 0x00, 0x00, 0x00]

private def kAes128CtrCipherBytes : List UInt8 :=
  [0x88, 0x03, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, 0x10, 0x00, 0x00, 0x00,
   0x10, 0x00, 0x00, 0x00, 0x0C, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
   0x01, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
   0x00, 0x00, 0x00, 0x00]

private def kAes128GcmAeadBytes : List UInt8 :=
  [0x10, 0x0C, 0x10, 0x10, 0x00, 0x00, 0x00, 0x00,
   0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]

private def kSinkBioMethodBytes : List UInt8 :=
  [0x02, 0x00, 0x00, 0x00, 0x02, 0x00, 0x00, 0x00, 0x02, 0x00, 0x00, 0x00,
   0x02, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]

private def kTls13MethodBytes : List UInt8 :=
  [0x00, 0x00, 0x00, 0x00, 0x04, 0x03, 0x00, 0x00,
   0x01, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00]

private def kP256MethodBytes : List UInt8 :=
  [0x9F, 0x01, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00,
   0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]

/-- Kernel proof (`<= std3`): `c0_record_bytes!` `toBytes` matches exact little-endian zero-reloc
descriptor byte slabs across all 6 BoringSSL method-struct families (`0` = NULL, `1..K` = tag). -/
theorem bsslMs_rodata_matches_recordBytes :
    ({ type := 672#32, md_size := 32#32, flags := 0#32, block_size := 64#32, ctx_size := 8#32
       init := 1#32, update := 1#32, final_md := 1#32 : EVP_MD }).toBytes = kSha256MdBytes ∧
    ({ type := 673#32, md_size := 48#32, flags := 1#32, block_size := 128#32, ctx_size := 8#32
       init := 2#32, update := 2#32, final_md := 2#32 : EVP_MD }).toBytes = kSha384MdBytes ∧
    ({ nid := 904#32, block_size := 1#32, key_len := 16#32, iv_len := 16#32, ctx_size := 12#32
       flags := 0#32, init := 1#32, cipher := 1#32, cleanup := 0#32, ctrl := 0#32
       : EVP_CIPHER }).toBytes = kAes128CtrCipherBytes ∧
    ({ key_len := 16#8, nonce_len := 12#8, overhead := 16#8, max_tag_len := 16#8
       flags := 0#32, seal_scatter := 1#32, cleanup := 0#32
       : EVP_AEAD }).toBytes = kAes128GcmAeadBytes ∧
    ({ type := 2#32, bwrite := 2#32, bread := 2#32, ctrl := 2#32, create := 0#32, destroy := 0#32
       : BIO_METHOD }).toBytes = kSinkBioMethodBytes ∧
    ({ is_dtls := 0#8, _pad0 := 0#24, min_ver := 0x0304#32
       version_from_wire := 1#32, write_message := 1#32, on_handshake_complete := 1#32
       : SSL_PROTOCOL_METHOD }).toBytes = kTls13MethodBytes ∧
    ({ curve_nid := 415#32, field_bits := 256#32, mul := 1#32, group_finish := 0#32
       : EC_METHOD }).toBytes = kP256MethodBytes := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> t_kernel_rfl

-- Verify `emitAllMethodStructRodata` matches the kernel-proven `c0_record_bytes!` slabs!
#eval show IO Unit from do
  let (_, _, rodata) ← match compileMethodStructsToC0TU bsslMethodStructSrc with
    | .ok r => pure r
    | .error e => throw <| IO.userError s!"compileMethodStructsToC0TU failed: {e}"
  let chk (nm : String) (want : List UInt8) : IO Unit := do
    let some rd := rodata.find? (·.name == nm)
      | throw <| IO.userError s!"missing rodata '{nm}'"
    if rd.evalBytes != want then
      throw <| IO.userError s!"rodata '{nm}' mismatch: got {rd.evalBytes}, want {want}"
  chk "kSha256Md" kSha256MdBytes
  chk "kSha384Md" kSha384MdBytes
  chk "kAes128CtrCipher" kAes128CtrCipherBytes
  chk "kAes128GcmAead" kAes128GcmAeadBytes
  chk "kSinkBioMethod" kSinkBioMethodBytes
  chk "kTls13Method" kTls13MethodBytes
  chk "kP256Method" kP256MethodBytes

/-! ## 3. `IC-2c` DOIT Constant-Time Proofs (`fnIsDoitSafe` & `ObsSem.ct` `IsCT`) -/

set_option maxRecDepth 32768 in
/-- Every function across ALL 6 BoringSSL C method-struct families (`EVP_MD`, `EVP_CIPHER`,
`EVP_AEAD`, `BIO_METHOD`, `SSL_PROTOCOL_METHOD`, `EC_METHOD`) passes `SemExt.fnIsDoitSafe`! -/
theorem bsslMs_all_doitSafe : bsslMs_module.fns.all SemExt.fnIsDoitSafe = true := by
  t_kernel_rfl

set_option maxRecDepth 32768 in
/-- The full 4-subsystem C++0 BoringSSL dispatch demo (`BoringSslDispatchDemoCommon`) ALSO passes
`SemExt.fnIsDoitSafe = true` cleanly on every function after `IC-2c`! -/
theorem bsslDemoMod_all_doitSafe :
    BoringSslDispatchDemoCommon.bsslDemoMod_module.fns.all SemExt.fnIsDoitSafe = true := by
  t_kernel_rfl

/-- Public-index `EVP_MD` `init` dispatch (`EVP_MD__init_tbl`) satisfies `SemExt.Func.IsCT` and
`SemExt.Func.ct_noninterference` under `ObsSem.ct` using `WpEnvG.HasTableCt`! -/
def evpMdInitTbl : CallTable := ⟨"EVP_MD__init_tbl", ["sha256_init", "sha384_init"]⟩

def evpMdInitDispatch : Func [i32, i64] [i64] := fun _ _ (tag, ctxPtr, ()) =>
  .callTable evpMdInitTbl (as := [i64]) (bs := []) (.var tag) (.var ctxPtr, ()) fun () =>
  .ret (.var ctxPtr, ())

theorem evpMdInitDispatch_wf : evpMdInitDispatch.Wf := by t_wf_reify

theorem evpMdInitDispatch_doitSafe : SemExt.funcIsDoitSafe evpMdInitDispatch = true := by
  t_kernel_rfl

private def evpMdInitCtEntry (delta : BitVec 64 → SemExt.LeakTrace)
    (as bs : List Ty) : SpecG SemExt.LeakTrace as bs :=
  if h : as = [i64] ∧ bs = [] then
    h.1 ▸ h.2 ▸ (fun (ctxPtr, ()) m tr Q _ => Q () m (tr ++ delta ctxPtr) :
      SpecG SemExt.LeakTrace [i64] [])
  else
    fun _ _ _ _ _ => False

def evpMdInitCtEnv : WpEnvG SemExt.LeakTrace where
  call
    | "sha256_init", as, bs =>
      evpMdInitCtEntry (fun p => [.store i32 p, .store i32 (p + 4#64)]) as bs
    | "sha384_init", as, bs =>
      evpMdInitCtEntry (fun p => [.store i32 p, .store i32 (p + 4#64)]) as bs
    | _, _, _ => fun _ _ _ _ _ => False

def evpMdInitCtSlotSpec (_ : Nat) : SpecG SemExt.LeakTrace [i64] [] :=
  fun (ctxPtr, ()) m tr Q _ => Q () m (tr ++ [.store i32 ctxPtr, .store i32 (ctxPtr + 4#64)])

theorem evpMdInitCtEnv_hasTableCt :
    SemExt.WpEnvG.HasTableCt evpMdInitCtEnv evpMdInitTbl [i64] [] evpMdInitCtSlotSpec := by
  refine SemExt.WpEnvG.HasTableCt.of_lt fun i hi (ctxPtr, ()) m tr Q X hs => ?_
  have hi2 : i = 0 ∨ i = 1 := by simp [evpMdInitTbl] at hi; omega
  rcases hi2 with rfl | rfl
  · change evpMdInitCtEnv.call "sha256_init" [i64] [] (ctxPtr, ()) m tr Q X
    simp only [evpMdInitCtEnv, evpMdInitCtEntry, and_self, ↓reduceDIte]
    exact hs
  · change evpMdInitCtEnv.call "sha384_init" [i64] [] (ctxPtr, ()) m tr Q X
    simp only [evpMdInitCtEnv, evpMdInitCtEntry, and_self, ↓reduceDIte]
    exact hs

theorem evpMdInitDispatch_isCT :
    SemExt.Func.IsCT (Pub := BitVec 32 × BitVec 64) (Sec := Mem 64)
      evpMdInitCtEnv evpMdInitDispatch
      (fun pub _ => (pub.1, pub.2, ()))
      (fun _ sec => sec)
      (fun pub _ => pub.1.toNat < evpMdInitTbl.targets.length)
      (fun pub =>
        [.callTable evpMdInitTbl.name pub.1,
         .call evpMdInitTbl.targets[pub.1.toNat]!,
         .store i32 pub.2,
         .store i32 (pub.2 + 4#64)]) := by
  have h := SemExt.Func.IsCT_of_callTable evpMdInitCtEnv_hasTableCt
    (Pub := BitVec 32 × BitVec 64) (Sec := Mem 64) (f := evpMdInitDispatch)
    (mkArgs := fun pub _ => (pub.1, pub.2, ()))
    (mkMem := fun _ sec => sec)
    (valid := fun pub _ => pub.1.toNat < evpMdInitTbl.targets.length)
    (pubIdx := fun pub => pub.1)
    (hlt := fun _ _ hv => hv)
    (preLeak := fun _ => [])
    (idx := fun pub _ => .var pub.1)
    (hidx := fun _ _ _ => rfl)
    (calArgs := fun pub _ => (.var pub.2, ()))
    (calMem := fun _ sec => sec)
    (calPost := fun _ sec _ m' => m' = sec)
    (calLeak := fun _ pub => [.store i32 pub.2, .store i32 (pub.2 + 4#64)])
    (k := fun pub _ () => .ret (.var pub.2, ()))
    (contLeak := fun _ => [])
    (hreduce := fun _ _ _ _ _ _ hstep => by
      simpa [Func.wpGen, evpMdInitDispatch, List.append_nil] using hstep)
    (hcal := fun _ _ _ _ => ⟨rfl, rfl⟩)
    (hk := fun _ _ _ _ tr_k _ _ => by
      dsimp only [wpGen, SemExt.ObsSem.ct]
      exact (List.append_nil tr_k).symm)
  simpa only [List.nil_append, List.append_nil, List.cons_append] using h

theorem evpMdInitDispatch_noninterference {tag : BitVec 32} (ctxPtr : BitVec 64)
    (hlt : tag.toNat < evpMdInitTbl.targets.length) (mSec₁ mSec₂ : Mem 64) :
    ∃ L : SemExt.LeakTrace,
      evpMdInitDispatch.wpGen SemExt.ObsSem.ct evpMdInitCtEnv (tag, ctxPtr, ()) mSec₁ []
        (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) ∧
      evpMdInitDispatch.wpGen SemExt.ObsSem.ct evpMdInitCtEnv (tag, ctxPtr, ()) mSec₂ []
        (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) :=
  SemExt.Func.ct_noninterference (pub := (tag, ctxPtr)) evpMdInitDispatch_isCT hlt hlt

/-! ## 4. `Det/Reloc` Theorem B on Method-Struct Dispatch (`u32` Slot Tags = `.scal`) -/

def msRelocCfg : RelocCfg where
  regions := [⟨4, none⟩, ⟨4, none⟩, ⟨3, none⟩, ⟨3, none⟩]

theorem msRelocCfg_fieldRangesScalar : msRelocCfg.fieldRangesScalar = true := rfl

def sigMdInit : RelocSig := ⟨[.ptr 1 .unbnd], []⟩
def sigMdUpdate : RelocSig := ⟨[.ptr 1 .unbnd, .ptr 2 .unbnd, .scal .any], []⟩
def sigMdFinal : RelocSig := ⟨[.ptr 1 .unbnd, .ptr 3 .unbnd], []⟩
def sigMdRun : RelocSig :=
  ⟨[.ptr 0 .unbnd, .ptr 1 .unbnd, .ptr 2 .unbnd, .scal .any, .ptr 3 .unbnd], [.scal .any]⟩

def msRelocSigs : SigTable :=
  [ ("sha256_init", sigMdInit)
  , ("sha384_init", sigMdInit)
  , ("sha256_update", sigMdUpdate)
  , ("sha384_update", sigMdUpdate)
  , ("sha256_final", sigMdFinal)
  , ("sha384_final", sigMdFinal)
  , ("evp_md_run", sigMdRun) ]

def msRelocMod : Module :=
  { fns := [sha256_init, sha384_init, sha256_update, sha384_update,
            sha256_final, sha384_final, evp_md_run] }

set_option maxRecDepth 32768 in
theorem msRelocMod_checked :
    msRelocMod.relocCheck msRelocCfg msRelocSigs (fun _ => .empty) = true := rfl

theorem evp_md_run_reloc_sound :
    FnRelocOK msRelocCfg msRelocMod evp_md_run sigMdRun :=
  Module.relocCheck_sound msRelocMod_checked (by simp [msRelocMod]) rfl

theorem evp_md_run_detOutcome_any_valid
    {ρ₁ ρ₂ : Placement} (hV₁ : ValidPlacement msRelocCfg ρ₁) (hV₂ : ValidPlacement msRelocCfg ρ₂)
    (hsz : ∀ r < msRelocCfg.numRegions, ρ₁.size r = ρ₂.size r)
    (hfit : RelocMidFit msRelocCfg ρ₁)
    {fuel : Nat} {args₁ args₂ : Tup Val evp_md_run.as} {m₁ m₂ : Mem 64}
    {r₁ : Tup Val evp_md_run.rs} {m₁' : Mem 64}
    (hargs : TupValRel msRelocCfg ρ₁ ρ₂ sigMdRun.argKinds evp_md_run.as args₁ args₂)
    (hm : MemRel msRelocCfg ρ₁ ρ₂ m₁ m₂)
    (h1 : interpFn msRelocMod fuel evp_md_run args₁ m₁ = .ok r₁ m₁')
    (hno_ub : ∀ (ρ : Placement) (args : Tup Val evp_md_run.as) (m : Mem 64),
      ValidPlacement msRelocCfg ρ →
      (∀ r < msRelocCfg.numRegions, ρ₁.size r = ρ.size r) →
      TupValRel msRelocCfg ρ₁ ρ sigMdRun.argKinds evp_md_run.as args₁ args →
      MemRel msRelocCfg ρ₁ ρ m₁ m →
      interpFn msRelocMod fuel evp_md_run args m ≠ .ub) :
    ∃ r₂ m₂',
      interpFn msRelocMod fuel evp_md_run args₂ m₂ = .ok r₂ m₂' ∧
      detOutcome msRelocMod evp_md_run args₁ m₁ = (r₁, m₁') ∧
      detOutcome msRelocMod evp_md_run args₂ m₂ = (r₂, m₂') ∧
      r₁.1 = r₂.1 ∧
      MemRel msRelocCfg ρ₁ ρ₂ m₁' m₂' := by
  have hlock : FnRelocLockstep msRelocCfg msRelocMod evp_md_run sigMdRun :=
    Module.relocCheck_lockstep msRelocMod_checked (by simp [msRelocMod]) rfl
  obtain ⟨r₂, m₂', h2, hd1, hd2, hret, hm'⟩ :=
    Fn.detOutcome_reloc_any_valid hlock hV₁ hV₂ hsz hfit msRelocCfg_fieldRangesScalar
      rfl rfl hargs hm h1 hno_ub
  exact ⟨r₂, m₂', h2, hd1, hd2, hret.1.1, hm'⟩

/-! ## 5. 3-Way Execution Parity (`FlatInterp` vs `FastInterp` `131` vs `PrintC` ASan/UBSan) -/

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

private def runMsFlat (prof : UInt32) (fuel : Nat := 100000) : Option (UInt64 × ByteArray) :=
  let totalSz : Nat := 1152
  let m0 : Mem 64 := (List.replicate totalSz (0 : UInt8)).At 0#64
  match interpModule bsslMs_module fuel "bssl_methodstruct_pipeline"
      [i64, i32] [i64] (BitVec.ofNat 64 64, BitVec.ofNat 32 prof.toNat, ()) m0 with
  | .ok (retBv, ()) mOut =>
    let outArr : Array UInt8 := (List.range totalSz).toArray.map fun i =>
      (mOut.get? (BitVec.ofNat 64 i)).getD 0
    some (retBv.toNat.toUInt64, ByteArray.mk outArr)
  | _ => none

private def runMsFast (prof : UInt32) (fuel : Nat := 100000) : Option (UInt64 × ByteArray × Nat) :=
  match FastInterp.compile bsslMs_module with
  | .error _ => none
  | .ok P0 =>
    let Pf := FastInterp.fuse (FastInterp.slotAlloc P0)
    let pp := packProg Pf
    let op131Cnt := countOpcodeByte pp callTableOpcode
    let args : List UInt64 := [64, prof.toUInt64]
    let mem0 := ByteArray.mk (Array.replicate 1152 0)
    if hwf : Pf.wf = true then
      if hcl : progClosed Pf = true then
        if hchk : checkPacked Pf pp = true then
          if hmem : mem0.size < USize.size then
            match hfind : Pf.findFn "bssl_methodstruct_pipeline" with
            | none => none
            | some idx => match hfn : Pf.fns[idx]? with
              | none => none
              | some fn => if hargs : args.length ≤ fn.arity.toNat then
                  let m0 := mem0.data.toList.At 0#64
                  let a0 := AVM.init Pf "bssl_methodstruct_pipeline" args m0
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

private def testMsFlatFastParity : Bool :=
  match runMsFlat 0, runMsFast 0, runMsFlat 1, runMsFast 1 with
  | some (r0F, m0F), some (r0V, m0V, cnt0), some (r1F, m1F), some (r1V, m1V, cnt1) =>
    r0F == r0V && m0F == m0V && r1F == r1V && m1F == m1V && r0F != r1F && cnt0 >= 16 && cnt1 >= 16
  | _, _, _, _ => false

/-- info: true -/
#guard_msgs in #eval testMsFlatFastParity

-- `PrintC` C99 + ASan + UBSan execution parity against `FlatInterp`/`FastInterp`
#eval show IO Unit from do
  let some (exp0, _) := runMsFlat 0
    | throw <| IO.userError "runMsFlat 0 failed"
  let some (exp1, _) := runMsFlat 1
    | throw <| IO.userError "runMsFlat 1 failed"
  let cSrc ← match PrintC.ppTModule bsslMs_module, PrintC.ppTHeader bsslMs_module with
    | .ok c, .ok h => do
      if !strHas c "TQBE_C_UB(\"callTable out of bounds\")" ||
         !strHas h "bssl_methodstruct_pipeline" then
        throw <| IO.userError "PrintC missing callTable guard or pipeline prototype"
      pure c
    | .error e, _ => throw <| IO.userError s!"PrintC.ppTModule failed: {e}"
    | _, .error e => throw <| IO.userError s!"PrintC.ppTHeader failed: {e}"
  let harness := cSrc ++ s!"
#include <stdio.h>
#include <string.h>
int main(void) \{
  uint8_t a0[1024], a1[1024];
  memset(a0, 0, sizeof(a0));
  memset(a1, 0, sizeof(a1));
  uint64_t r0 = bssl_methodstruct_pipeline((uint64_t)(uintptr_t)a0, 0U);
  uint64_t r1 = bssl_methodstruct_pipeline((uint64_t)(uintptr_t)a1, 1U);
  if (r0 != {exp0.toNat}ULL) \{
    fprintf(stderr, \"profile 0 mismatch: got %llu want {exp0.toNat}\\n\",
      (unsigned long long)r0);
    return 1;
  }
  if (r1 != {exp1.toNat}ULL) \{
    fprintf(stderr, \"profile 1 mismatch: got %llu want {exp1.toNat}\\n\",
      (unsigned long long)r1);
    return 1;
  }
  return 0;
}
"
  IO.FS.withTempDir fun dir => do
    let cPath := dir / "bssl_ms_printc.c"
    let binPath := dir / "bssl_ms_printc.bin"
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

/-! ## 6. `BoringContainers.lean` TLS 1.3 Gap Closure Tests (C++0 + `C0Alloc` + ASan/UBSan) -/

cpp0_decl! (wf := true) bsslCont "
namespace bssl {

struct DtorAudit {
  uint32_t base_dtors;
  uint32_t derived_dtors;
  uint32_t item_dtors;
};

class PolySession {
public:
  DtorAudit *audit_;
  PolySession() : audit_(nullptr) {}
  void bind(DtorAudit *a) { audit_ = a; }
  virtual ~PolySession() {
    if (audit_ != nullptr) {
      audit_->base_dtors = audit_->base_dtors + 1U;
    }
  }
  virtual uint32_t tag() const { return 1U; }
};

class Tls13Session : public PolySession {
public:
  uint32_t epoch_;
  Tls13Session() : PolySession(), epoch_(0U) {}
  void init_tls(DtorAudit *a, uint32_t ep) {
    audit_ = a;
    epoch_ = ep;
  }
  ~Tls13Session() override {
    if (audit_ != nullptr) {
      audit_->derived_dtors = audit_->derived_dtors + epoch_;
    }
  }
  uint32_t tag() const override { return 13U + epoch_; }
};

class InheritedDtorSession : public PolySession {
public:
  uint32_t id_;
  InheritedDtorSession() : PolySession(), id_(7U) {}
  uint32_t tag() const override { return id_; }
};

struct TrackedItem {
  DtorAudit *audit_;
  uint32_t code_;
  TrackedItem() : audit_(nullptr), code_(0U) {}
  void set(DtorAudit *a, uint32_t c) { audit_ = a; code_ = c; }
  ~TrackedItem() {
    if (audit_ != nullptr) {
      audit_->item_dtors = audit_->item_dtors + code_;
    }
  }
};

struct MemVecHolder {
  InplaceVector<uint32_t, 6> nums;
  InplaceVector<TrackedItem, 4> tracked;
};

uint64_t test_boring_containers_tls13(void *heap, DtorAudit *aud,
    const uint8_t *wire, uint64_t wire_len) {
  uint64_t acc = 0ULL;

  // 1. `UniquePtr<Base>` polymorphic virtual destruction + `==`/`!=` + `swap`
  {
    UniquePtr<Tls13Session> d1 = MakeUnique<Tls13Session>(heap);
    d1->init_tls(aud, 5U);
    PolySession *raw_base = (PolySession *)d1.release();
    UniquePtr<PolySession> p1(heap, raw_base);
    UniquePtr<PolySession> p2;
    if (p1 != p2 && p1 != nullptr && p2 == nullptr) {
      acc = acc + (uint64_t)p1->tag();
    }
    p1.swap(p2);
    if (p1 == nullptr && p2 != nullptr) {
      acc = acc + ((uint64_t)p2->tag() << 4);
    }
    // `UniquePtr<InheritedDtorSession>` inherits `virtual ~PolySession()`
    UniquePtr<InheritedDtorSession> inh = MakeUnique<InheritedDtorSession>(heap);
    inh->bind(aud);
    acc = acc + ((uint64_t)inh->tag() << 8);
  }

  // 2. `span<const uint8_t>`: `front()` & `back()`
  auto wire_sp = MakeConstSpan(wire, wire_len);
  acc = acc + ((uint64_t)wire_sp.front() << 12) + ((uint64_t)wire_sp.back() << 16);

  // 3. `Array<uint8_t>`: `CopyFrom`, `front`, `back`, `Shrink`, `subspan`, `first`, `last`
  Array<uint8_t> buf;
  if (!buf.CopyFrom(heap, wire_sp)) {
    return 0ULL;
  }
  auto mid = buf.subspan(1ULL, 3ULL);
  auto hd = buf.first(2ULL);
  auto tl = buf.last(2ULL);
  acc = acc + ((uint64_t)buf.front() << 20) + ((uint64_t)buf.back() << 24) +
    ((uint64_t)mid.front() << 28) + ((uint64_t)hd.back() << 32) + ((uint64_t)tl.front() << 36);
  buf.Shrink(3ULL);
  acc = acc + ((uint64_t)buf.back() << 40);

  // 4. Stack-local `InplaceVector<uint8_t, 8>`: `TryCopyFrom`, `front`/`back`, `TryResize`/`Shrink`
  InplaceVector<uint8_t, 8> iv;
  if (!iv.TryCopyFrom(wire_sp)) {
    return 0ULL;
  }
  acc = acc + ((uint64_t)iv.front() << 44) + ((uint64_t)iv.back() << 48);
  if (!iv.TryResize(6ULL)) {
    return 0ULL;
  }
  if (iv.TryResize(12ULL)) {
    return 0ULL;
  }
  iv[5] = 0x33U;
  acc = acc + ((uint64_t)iv.back() << 52);
  iv.Shrink(2ULL);
  acc = acc + ((uint64_t)iv.back() << 56);

  // 5. Memory-backed `InplaceVector` (`try_push_back`, `pop_back`, `front`, `back`,
  //    `TryResize`, `Shrink`, `TryCopyFrom`, and RAII element destructor!)
  {
    UniquePtr<MemVecHolder> mh = MakeUnique<MemVecHolder>(heap);
    if (!mh->nums.try_push_back(10U)) { return 0ULL; }
    if (!mh->nums.try_push_back(20U)) { return 0ULL; }
    if (!mh->nums.try_push_back(30U)) { return 0ULL; }
    acc = acc + (uint64_t)mh->nums.front() + (uint64_t)mh->nums.back();
    mh->nums.pop_back();
    if (!mh->nums.TryResize(4ULL)) { return 0ULL; }
    mh->nums[3] = 40U;
    acc = acc + (uint64_t)mh->nums.back();
    mh->nums.Shrink(2ULL);
    acc = acc + (uint64_t)mh->nums.back();
    if (!mh->tracked.TryResize(2ULL)) { return 0ULL; }
    mh->tracked[0].set(aud, 3U);
    mh->tracked[1].set(aud, 4U);
  }

  return acc;
}

} // namespace bssl
"

private def topoSortFnsCont : Nat → List Fn → List Fn → List Fn
  | 0, done, rem => done ++ rem
  | _, done, [] => done
  | k + 1, done, rem =>
    let sigs := done.map Fn.sig
    let (ready, wait) := rem.partition fun f => f.checkCallsOk sigs ["c0_abort"]
    if ready.isEmpty then done ++ rem
    else topoSortFnsCont k (done ++ ready) wait

private def bsslContAllFns : List Fn := c0AllocMod.fns ++ bsslCont_fns

private def bsslContFullMod : Module :=
  { fns := topoSortFnsCont bsslContAllFns.length [] bsslContAllFns
    externs := []
    exits := ["c0_abort"] }

private def sampleWire : List UInt8 := [0x16, 0x03, 0x04, 0xAA, 0x55]

private def writeBytesAt (m : Mem 64) (base : BitVec 64) (bs : List UInt8) : Mem 64 :=
  (bs.zipIdx).foldl (fun acc (b, i) => acc.insert (base + BitVec.ofNat 64 i) b) m

private def zeroMemRegion (base : BitVec 64) (len : Nat) : Mem 64 :=
  (List.range len).foldl (fun acc i => acc.insert (base + BitVec.ofNat 64 i) 0) {}

private def leToU32 (m : Mem 64) (addr : Nat) : BitVec 32 :=
  BitVec.ofNat 32 <| (List.range 4).foldl (fun acc i =>
    let b := (m.get? (BitVec.ofNat 64 (addr + i))).getD 0
    acc ||| (b.toNat <<< (8 * i))) 0

private def leToU64 (m : Mem 64) (addr : Nat) : BitVec 64 :=
  BitVec.ofNat 64 <| (List.range 8).foldl (fun acc i =>
    let b := (m.get? (BitVec.ofNat 64 (addr + i))).getD 0
    acc ||| (b.toNat <<< (8 * i))) 0

-- Verify `BoringContainers` TLS 1.3 closure across `FlatInterp`, `FastInterp`, & `PrintC` ASan
#eval show IO Unit from do
  let poolCap : Nat := 65536
  let audOff : Nat := poolCap
  let wireOff : Nat := poolCap + 64
  let m0 := writeBytesAt (zeroMemRegion 0#64 (poolCap + 128))
    (BitVec.ofNat 64 wireOff) sampleWire
  let (hAddr, mh0) ← match interpModule bsslContFullMod 500000 "c0_heap_init"
      [i64, i64] [i64] (0#64, BitVec.ofNat 64 poolCap, ()) m0 with
    | .ok (h, ()) m' => pure (h, m')
    | _ => throw <| IO.userError "c0_heap_init failed in BoringContainers test"
  let free0 := loadVal mh0 i32 (hAddr + 76#64)
  let (flatRet, mh1) ← match interpModule bsslContFullMod 500000
      "bssl__test_boring_containers_tls13" [i64, i64, i64, i64] [i64]
      (hAddr, BitVec.ofNat 64 audOff, BitVec.ofNat 64 wireOff,
       BitVec.ofNat 64 sampleWire.length, ()) mh0 with
    | .ok (r, ()) m' => pure (r, m')
    | _ => throw <| IO.userError "FlatInterp bssl__test_boring_containers_tls13 failed"
  let baseDtors := leToU32 mh1 audOff
  let derDtors := leToU32 mh1 (audOff + 4)
  let itemDtors := leToU32 mh1 (audOff + 8)
  -- `baseDtors == 2` (`Tls13Session` via virtual `UniquePtr<PolySession>` + `InheritedDtor`),
  -- `derDtors == 5` (virtual dtor ran!), `itemDtors == 7` (3 + 4 from `MemVecHolder`)!
  if baseDtors != 2#32 || derDtors != 5#32 || itemDtors != 7#32 then
    throw <| IO.userError (s!"RAII dtor audit mismatch: base={baseDtors.toNat} " ++
      s!"der={derDtors.toNat} item={itemDtors.toNat}")
  if loadVal mh1 i64 (hAddr + 56#64) != some 0#64 ||
     loadVal mh1 i64 (hAddr + 64#64) != some 0#64 ||
     loadVal mh1 i32 (hAddr + 76#64) != free0 then
    throw <| IO.userError "C0Heap leak detected after BoringContainers TLS 1.3 closure test"
  -- `FastInterp` parity check
  let prog ← match FastInterp.compile bsslContFullMod with
    | .ok p => pure (FastInterp.fuse p)
    | .error e => throw <| IO.userError s!"FastInterp.compile bsslContFullMod failed: {repr e}"
  let st0 := AVM.init prog "c0_heap_init" [0, poolCap.toUInt64] m0
  let (hU64, fm1) ← match AVM.run prog 500000 st0 with
    | .done [h] m' => pure (h, m')
    | _ => throw <| IO.userError "FastInterp c0_heap_init failed"
  let st1 := AVM.init prog "bssl__test_boring_containers_tls13"
    [hU64, audOff.toUInt64, wireOff.toUInt64, sampleWire.length.toUInt64] fm1
  let (fastRet, fm2) ← match AVM.run prog 500000 st1 with
    | .done [r] m' => pure (BitVec.ofNat 64 r.toNat, m')
    | _ => throw <| IO.userError "FastInterp bssl__test_boring_containers_tls13 failed"
  if fastRet != flatRet || leToU32 fm2 audOff != 2#32 ||
     leToU32 fm2 (audOff + 4) != 5#32 || leToU32 fm2 (audOff + 8) != 7#32 ||
     leToU64 fm2 (hU64.toNat + 56) != 0#64 then
    throw <| IO.userError "FastInterp parity/audit mismatch in BoringContainers test"
  -- `PrintC` C99 + ASan + UBSan check
  let cSrc ← match PrintC.ppTModule bsslContFullMod with
    | .ok c => pure c
    | .error e => throw <| IO.userError s!"PrintC.ppTModule bsslContFullMod failed: {e}"
  let harness := cSrc ++ s!"
#include <stdio.h>
#include <string.h>
int main(void) \{
  static uint8_t pool[65536];
  uint32_t aud[3] = \{0, 0, 0};
  const uint8_t wire[5] = \{0x16, 0x03, 0x04, 0xAA, 0x55};
  uint64_t h = c0_heap_init((uint64_t)(uintptr_t)pool, sizeof(pool));
  if (h == 0ULL) return 1;
  uint64_t r = bssl__test_boring_containers_tls13(
    h, (uint64_t)(uintptr_t)aud, (uint64_t)(uintptr_t)wire, 5ULL);
  if (r != {flatRet.toNat}ULL) \{
    fprintf(stderr, \"ret mismatch: got %llu want {flatRet.toNat}\\n\", (unsigned long long)r);
    return 2;
  }
  if (aud[0] != 2U || aud[1] != 5U || aud[2] != 7U) \{
    fprintf(stderr, \"audit mismatch: %u %u %u\\n\", aud[0], aud[1], aud[2]);
    return 3;
  }
  return 0;
}
"
  IO.FS.withTempDir fun dir => do
    let cPath := dir / "bssl_cont_printc.c"
    let binPath := dir / "bssl_cont_printc.bin"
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
      throw <| IO.userError s!"PrintC BoringContainers ASan+UBSan compile failed:\n{compGcc.stderr}"
    let runOut ← IO.Process.output { cmd := binPath.toString, args := #[] }
    if runOut.exitCode != 0 then
      throw <| IO.userError s!"PrintC BoringContainers sanitized binary failed:\n{runOut.stderr}"

theorem bsslCont_all_wf : ∀ f ∈ bsslCont_fns, f.Wf := bsslCont_fns_wf

/-! ## 7. Strict `<= std3` Axiom Audit & Public Headline Witness -/

public theorem bssl_methodstruct_suite_std3 : True := by
  have _ := @bsslMs_checkAcyclic
  have _ := @bsslMs_all_wf
  have _ := @bsslMs_rodata_matches_recordBytes
  have _ := @bsslMs_all_doitSafe
  have _ := @bsslDemoMod_all_doitSafe
  have _ := @evpMdInitDispatch_wf
  have _ := @evpMdInitDispatch_doitSafe
  have _ := @evpMdInitCtEnv_hasTableCt
  have _ := @evpMdInitDispatch_isCT
  have _ := @evpMdInitDispatch_noninterference
  have _ := @msRelocMod_checked
  have _ := @evp_md_run_reloc_sound
  have _ := @evp_md_run_detOutcome_any_valid
  have _ := @bsslCont_all_wf
  exact trivial

#assert_std3 bsslMs_checkAcyclic
#assert_std3 bsslMs_all_wf
#assert_std3 bsslMs_rodata_matches_recordBytes
#assert_std3 bsslMs_all_doitSafe
#assert_std3 bsslDemoMod_all_doitSafe
#assert_std3 evpMdInitDispatch_wf
#assert_std3 evpMdInitDispatch_doitSafe
#assert_std3 evpMdInitCtEnv_hasTableCt
#assert_std3 evpMdInitDispatch_isCT
#assert_std3 evpMdInitDispatch_noninterference
#assert_std3 msRelocMod_checked
#assert_std3 evp_md_run_reloc_sound
#assert_std3 evp_md_run_detOutcome_any_valid
#assert_std3 bsslCont_all_wf
#assert_std3 bssl_methodstruct_suite_std3

end LeanQbeTest.T.BoringSslMethodStructTest
