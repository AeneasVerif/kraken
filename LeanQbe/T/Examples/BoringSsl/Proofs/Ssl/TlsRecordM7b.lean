/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.TlsRecordM7b.Basic
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.TlsRecordM7b.bssl_tls_seal_record_m7b
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.TlsRecordM7b.bssl_tls_open_record_m7b

/-!
# Hub for M7-B Zero-Stack TLS 1.3 Record Layer Proofs (`Proofs.Ssl.TlsRecordM7b`)

Re-exports `Basic` (DOIT closure, 99.5% stackalloc reduction `16,740 B -> 57 B` raw / `80 B`
aligned `<= 160 B`, Case-4 exact in-place `EvpAeadDispatch` helpers, unified direct-to-`out_pt`
unpad & scrub) and both per-function FrameCalc V2.9 WP proofs (`bssl_tls_seal_record_m7b`,
`bssl_tls_open_record_m7b`) with RFC 8446 `TLSCiphertext.{seal,open,openWire}` refinement.
-/
