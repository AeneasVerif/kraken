;; Feature-Classifier Partition Sample (Unsupported Constructs Outside 0-WASI Core Subset)
;; Verifies explicit reason-tag reporting in the M0 Coverage Matrix.

;; Unsupported: float type (f32)
(module
  (func (export "f32_id") (param f32) (result f32)
    (local.get 0)))

;; Unsupported: WASI / host import (Sec 2)
(module
  (import "wasi_snapshot_preview1" "fd_write" (func (param i32 i32 i32 i32) (result i32)))
  (func (export "noop")))

;; Unsupported: call_indirect (0x11) + non-empty elem
(module
  (table 1 funcref)
  (func $f (result i32) (i32.const 1))
  (func (export "indirect") (result i32)
    (call_indirect (result i32) (i32.const 0))))

;; Unsupported: start section (Sec 8)
(module
  (func $init)
  (start $init)
  (func (export "ping") (result i32) (i32.const 1)))
