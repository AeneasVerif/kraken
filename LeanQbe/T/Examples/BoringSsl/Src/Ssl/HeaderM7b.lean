/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.IL
public import LeanQbe.T.Module
public import LeanQbe.T.Logic.FrameCalc.Std.BytesBase
public import LeanQbe.T.Frontend.C0.RodataModule
public import LeanQbe.T.Examples.BoringSsl.Src.Header
import LeanQbe.T.Frontend.C0.Cpp.Elab
import LeanQbe.T.Frontend.C0.Cpp.RodataElab
meta import LeanQbe.T.Examples.BoringSsl.Src.Header
meta import LeanQbe.T.Frontend.C0.Cpp.Elab
meta import LeanQbe.T.Frontend.C0.Cpp.RodataElab

/-!
# M7-B BIO & `BSSL_SSL` LP64 Struct Layouts & Header Definitions (`BoringSsl.Src.Ssl.HeaderM7b`)

Additive M7-B header (`"bssl_tls13_m7b.hpp"`) extending `Src.Header` (`"bssl_tls13.hpp"`) with
zero churn to M6's `SSL_HANDSHAKE` (`2752` B) and `SSL_SERVER_CTX` (`2880` B):
- `bssl_rand_fn` mandatory CSPRNG callback typedef (retiring `BSSL-DEV-011`)
- Upstream BoringSSL `SSL_ERROR_*`, `SSL_*_SHUTDOWN`, `SSL_MODE_*`, `SSL_VERIFY_*`,
  `BIO_FLAGS_*`, `BIO_RR_*`, `BIO_TYPE_*`, `BIO_CTRL_*`, `BIO_C_SET_SSL` constants
- `BSSL_BIO` (`56` B, mirroring `crypto/bio/internal.h:class Bio`)
- `BSSL_SSL` (`3016` B, embedding `SSL_SERVER_CTX srv` at offset `0`, mirroring
  `ssl/internal.h:SSLImpl` + `SSL3_STATE`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BoringSsl.Src.Ssl.HeaderM7b

open LeanQbe.T
open LeanQbe.T.Examples.BoringSsl.Src

public section

cpp0_header! "bssl_tls13_m7b.hpp" "
#ifndef BSSL_TLS13_M7B_HPP
#define BSSL_TLS13_M7B_HPP

#include \"bssl_tls13.hpp\"

// Mandatory verified CSPRNG callback hook for `SSL_*` sessions (addresses `BSSL-DEV-011`).
typedef i32 (*bssl_rand_fn)(void *ctx, u8 *out, size_t len);

static constexpr size_t BSSL_MAX_PLAIN_RECORD = 16384ULL;

// Upstream `include/openssl/ssl.h:406-452, 690-697, 2932-2938, 5615-5616`
static constexpr i32 BSSL_ERROR_NONE = 0;
static constexpr i32 BSSL_ERROR_SSL = 1;
static constexpr i32 BSSL_ERROR_WANT_READ = 2;
static constexpr i32 BSSL_ERROR_WANT_WRITE = 3;
static constexpr i32 BSSL_ERROR_WANT_X509_LOOKUP = 4;
static constexpr i32 BSSL_ERROR_SYSCALL = 5;
static constexpr i32 BSSL_ERROR_ZERO_RETURN = 6;
static constexpr i32 BSSL_ERROR_WANT_CONNECT = 7;
static constexpr i32 BSSL_ERROR_WANT_ACCEPT = 8;

static constexpr i32 BSSL_SENT_SHUTDOWN = 1;
static constexpr i32 BSSL_RECEIVED_SHUTDOWN = 2;

static constexpr u8 BSSL_SHUTDOWN_NONE = 0u;
static constexpr u8 BSSL_SHUTDOWN_CLOSE_NOTIFY = 1u;
static constexpr u8 BSSL_SHUTDOWN_ERROR = 2u;

static constexpr u32 BSSL_MODE_ENABLE_PARTIAL_WRITE = 0x00000001u;
static constexpr u32 BSSL_MODE_ACCEPT_MOVING_WRITE_BUFFER = 0x00000002u;
static constexpr u32 BSSL_VERIFY_NONE = 0x00u;
static constexpr u32 BSSL_VERIFY_PEER = 0x01u;

// Upstream `include/openssl/bio.h:185-188, 798-823, 935-989`
static constexpr i32 BSSL_BIO_CTRL_GET_CLOSE = 8;
static constexpr i32 BSSL_BIO_CTRL_WPENDING = 13;
static constexpr i32 BSSL_BIO_C_SET_SSL = 109;

static constexpr u32 BSSL_BIO_FLAGS_READ = 0x01u;
static constexpr u32 BSSL_BIO_FLAGS_WRITE = 0x02u;
static constexpr u32 BSSL_BIO_FLAGS_IO_SPECIAL = 0x04u;
static constexpr u32 BSSL_BIO_FLAGS_RWS = 0x07u;
static constexpr u32 BSSL_BIO_FLAGS_SHOULD_RETRY = 0x08u;

static constexpr i32 BSSL_BIO_RR_CONNECT = 0x02;
static constexpr i32 BSSL_BIO_RR_ACCEPT = 0x03;

static constexpr i32 BSSL_BIO_TYPE_MEM = 1025;
static constexpr i32 BSSL_BIO_TYPE_SSL = 519;

// Upstream `bssl::Bio` (`crypto/bio/internal.h:56-87`), zero-heap LP64 layout (56 B).
struct BSSL_BIO {
  const BIO_METHOD *method;
  void *ptr;
  i32 init;
  i32 shutdown;
  u32 flags;
  i32 retry_reason;
  i32 num;
  u32 _pad0;
  u64 num_read;
  u64 num_write;
};

// Upstream `SSLImpl` + `SSL3_STATE` (`ssl/internal.h:2817-2895, 4219-4300`), zero-heap LP64.
struct BSSL_SSL {
  SSL_SERVER_CTX srv;
  BSSL_BIO *rbio;
  BSSL_BIO *wbio;
  bssl_rand_fn rand_fn;
  void *rand_ctx;
  u8 *write_buf;
  size_t write_buf_off;
  size_t write_buf_len;
  size_t write_buf_cap;
  u8 *app_buf;
  size_t app_buf_off;
  size_t app_buf_len;
  size_t app_buf_cap;
  size_t pending_write_pt_len;
  size_t unreported_bytes_written;
  i32 rwstate;
  i32 err_code;
  u32 mode;
  u32 verify_mode;
  u16 max_send_fragment;
  u8 mode_set;
  u8 read_shutdown;
  u8 write_shutdown;
  u8 quiet_shutdown;
  u8 init_flight_queued;
  u8 close_notify_queued;
};

#endif
"

cpp0_record_bytes! (real_fnptr := true) [BSSL_BIO, BSSL_SSL] "
#include \"bssl_tls13_m7b.hpp\"

static_assert(sizeof(BSSL_BIO) == 56ULL, \"BSSL_BIO must be 56 bytes\");
static_assert(offsetof(BSSL_BIO, method) == 0ULL, \"BSSL_BIO.method\");
static_assert(offsetof(BSSL_BIO, ptr) == 8ULL, \"BSSL_BIO.ptr\");
static_assert(offsetof(BSSL_BIO, init) == 16ULL, \"BSSL_BIO.init\");
static_assert(offsetof(BSSL_BIO, shutdown) == 20ULL, \"BSSL_BIO.shutdown\");
static_assert(offsetof(BSSL_BIO, flags) == 24ULL, \"BSSL_BIO.flags\");
static_assert(offsetof(BSSL_BIO, retry_reason) == 28ULL, \"BSSL_BIO.retry_reason\");
static_assert(offsetof(BSSL_BIO, num) == 32ULL, \"BSSL_BIO.num\");
static_assert(offsetof(BSSL_BIO, num_read) == 40ULL, \"BSSL_BIO.num_read\");
static_assert(offsetof(BSSL_BIO, num_write) == 48ULL, \"BSSL_BIO.num_write\");

static_assert(sizeof(BSSL_SSL) == 3016ULL, \"BSSL_SSL must be 3016 bytes\");
static_assert(offsetof(BSSL_SSL, srv) == 0ULL, \"BSSL_SSL.srv\");
static_assert(offsetof(BSSL_SSL, rbio) == 2880ULL, \"BSSL_SSL.rbio\");
static_assert(offsetof(BSSL_SSL, wbio) == 2888ULL, \"BSSL_SSL.wbio\");
static_assert(offsetof(BSSL_SSL, rand_fn) == 2896ULL, \"BSSL_SSL.rand_fn\");
static_assert(offsetof(BSSL_SSL, rand_ctx) == 2904ULL, \"BSSL_SSL.rand_ctx\");
static_assert(offsetof(BSSL_SSL, write_buf) == 2912ULL, \"BSSL_SSL.write_buf\");
static_assert(offsetof(BSSL_SSL, write_buf_off) == 2920ULL, \"BSSL_SSL.write_buf_off\");
static_assert(offsetof(BSSL_SSL, write_buf_len) == 2928ULL, \"BSSL_SSL.write_buf_len\");
static_assert(offsetof(BSSL_SSL, write_buf_cap) == 2936ULL, \"BSSL_SSL.write_buf_cap\");
static_assert(offsetof(BSSL_SSL, app_buf) == 2944ULL, \"BSSL_SSL.app_buf\");
static_assert(offsetof(BSSL_SSL, app_buf_off) == 2952ULL, \"BSSL_SSL.app_buf_off\");
static_assert(offsetof(BSSL_SSL, app_buf_len) == 2960ULL, \"BSSL_SSL.app_buf_len\");
static_assert(offsetof(BSSL_SSL, app_buf_cap) == 2968ULL, \"BSSL_SSL.app_buf_cap\");
static_assert(offsetof(BSSL_SSL, rwstate) == 2992ULL, \"BSSL_SSL.rwstate\");
static_assert(offsetof(BSSL_SSL, err_code) == 2996ULL, \"BSSL_SSL.err_code\");
static_assert(offsetof(BSSL_SSL, mode) == 3000ULL, \"BSSL_SSL.mode\");
static_assert(offsetof(BSSL_SSL, verify_mode) == 3004ULL, \"BSSL_SSL.verify_mode\");
static_assert(offsetof(BSSL_SSL, max_send_fragment) == 3008ULL, \"BSSL_SSL.max_send_fragment\");
static_assert(offsetof(BSSL_SSL, mode_set) == 3010ULL, \"BSSL_SSL.mode_set\");
static_assert(offsetof(BSSL_SSL, read_shutdown) == 3011ULL, \"BSSL_SSL.read_shutdown\");
static_assert(offsetof(BSSL_SSL, write_shutdown) == 3012ULL, \"BSSL_SSL.write_shutdown\");
static_assert(offsetof(BSSL_SSL, quiet_shutdown) == 3013ULL, \"BSSL_SSL.quiet_shutdown\");
static_assert(offsetof(BSSL_SSL, init_flight_queued) == 3014ULL, \"BSSL_SSL.init_flight_queued\");
static_assert(offsetof(BSSL_SSL, close_notify_queued) == 3015ULL, \"BSSL_SSL.close_notify_queued\");
"

end

end LeanQbe.T.Examples.BoringSsl.Src.Ssl.HeaderM7b
