;; Core Wasm Linear Memory, Bulk Memory, Immutable & Mutable Globals Suite (0-WASI M0)

;; Module 1: Core Decode + Normalize compatible memory ops (no mutable globals, no Sec 11)
(module
  (memory 1 3)
  (global $imm32 i32 (i32.const 0x12345678))
  (global $imm64 i64 (i64.const 0x0102030405060708))

  (func (export "get_globals") (result i32 i64)
    (global.get $imm32)
    (global.get $imm64))

  ;; All 7 stores and 12 loads (including unaligned offsets & sign extensions)
  (func (export "store_load_all") (param $p i32) (result i64)
    (i32.store (local.get $p) (i32.const 0x807f0201))
    (i32.store8 offset=4 (local.get $p) (i32.const 0x85))
    (i32.store16 offset=5 (local.get $p) (i32.const 0x8001))
    (i64.store offset=8 (local.get $p) (i64.const -1))
    (i64.store8 offset=16 (local.get $p) (i64.const 0xfe))
    (i64.store16 offset=17 (local.get $p) (i64.const 0x8002))
    (i64.store32 offset=19 (local.get $p) (i64.const 0x80000003))
    ;; Sum several loads to verify little-endian & sign extension
    (i64.add
      (i64.extend_i32_s
        (i32.add
          (i32.add (i32.load8_s (local.get $p)) (i32.load8_u offset=3 (local.get $p)))
          (i32.add (i32.load16_s offset=1 (local.get $p)) (i32.load16_u offset=5 (local.get $p)))))
      (i64.add
        (i64.add (i64.load offset=8 (local.get $p)) (i64.load8_s offset=16 (local.get $p)))
        (i64.add
          (i64.add (i64.load8_u offset=16 (local.get $p)) (i64.load16_s offset=17 (local.get $p)))
          (i64.add (i64.load16_u offset=17 (local.get $p))
            (i64.add (i64.load32_s offset=19 (local.get $p))
              (i64.add (i64.load32_u offset=19 (local.get $p))
                (i64.extend_i32_s (i32.load align=1 offset=1 (local.get $p))))))))))

  (func (export "load32_at") (param i32) (result i32) (i32.load (local.get 0)))
  (func (export "load32_off4") (param i32) (result i32) (i32.load offset=4 (local.get 0)))
  (func (export "load8_at") (param i32) (result i32) (i32.load8_u (local.get 0)))
  (func (export "store8_at") (param i32 i32) (i32.store8 (local.get 0) (local.get 1)))

  (func (export "mem_size") (result i32) (memory.size))
  (func (export "mem_grow") (param i32) (result i32) (memory.grow (local.get 0)))
  (func (export "mem_fill") (param i32 i32 i32)
    (memory.fill (local.get 0) (local.get 1) (local.get 2)))
  (func (export "mem_copy") (param i32 i32 i32)
    (memory.copy (local.get 0) (local.get 1) (local.get 2)))
)

(assert_return (invoke "get_globals") (i32.const 0x12345678) (i64.const 0x0102030405060708))
;; Store/load all widths check (verified against V8 oracle)
(assert_return (invoke "store_load_all" (i32.const 2048)) (i64.const -2055110773))

;; Bounds & 32-bit address wraparound traps
(assert_trap (invoke "load32_at" (i32.const 65533)) "out of bounds")
(assert_trap (invoke "load32_off4" (i32.const 0xfffffffc)) "out of bounds")
(assert_return (invoke "load32_at" (i32.const 65532)) (i32.const 0))

;; Bulk fill + overlap copy + n=0 OOB traps
(invoke "mem_fill" (i32.const 4096) (i32.const 0x41) (i32.const 4))
(assert_return (invoke "load32_at" (i32.const 4096)) (i32.const 0x41414141))
(invoke "store8_at" (i32.const 4097) (i32.const 0x42))
(invoke "store8_at" (i32.const 4098) (i32.const 0x43))
(invoke "store8_at" (i32.const 4099) (i32.const 0x44))
;; Backward overlapping copy: dst=4098, src=4096, n=4 -> [4096..4102) = 41 42 41 42 43 44
(invoke "mem_copy" (i32.const 4098) (i32.const 4096) (i32.const 4))
(assert_return (invoke "load8_at" (i32.const 4098)) (i32.const 0x41))
(assert_return (invoke "load8_at" (i32.const 4101)) (i32.const 0x44))
;; Forward overlapping copy: dst=4096, src=4097, n=3 -> [4096..4099) = 42 41 42
(invoke "mem_copy" (i32.const 4096) (i32.const 4097) (i32.const 3))
(assert_return (invoke "load8_at" (i32.const 4096)) (i32.const 0x42))
(assert_return (invoke "load8_at" (i32.const 4098)) (i32.const 0x42))
(assert_return (invoke "mem_fill" (i32.const 65536) (i32.const 1) (i32.const 0)))
(assert_trap (invoke "mem_fill" (i32.const 65537) (i32.const 1) (i32.const 0)) "out of bounds")
(assert_trap (invoke "mem_copy" (i32.const 65537) (i32.const 0) (i32.const 0)) "out of bounds")
(assert_trap (invoke "mem_copy" (i32.const 0xfffffff0) (i32.const 0) (i32.const 32)) "out of bounds")

;; memory.size and memory.grow (1 -> 3, max 3)
(assert_return (invoke "mem_size") (i32.const 1))
(assert_return (invoke "mem_grow" (i32.const 0)) (i32.const 1))
(assert_return (invoke "mem_grow" (i32.const 2)) (i32.const 1))
(assert_return (invoke "mem_size") (i32.const 3))
(assert_return (invoke "load32_at" (i32.const 65536)) (i32.const 0))
(assert_return (invoke "mem_grow" (i32.const 1)) (i32.const -1))

;; Module 2: Normalize path (mutable globals + global.set + active data >= 1024)
(module
  (memory 1 2)
  (global $g32 (mut i32) (i32.const 10))
  (global $g64 (mut i64) (i64.const 100))
  (data (i32.const 1024) "\04\03\02\01")

  (func (export "step") (param $d i32) (result i64)
    (global.set $g32 (i32.add (global.get $g32) (local.get $d)))
    (global.set $g64 (i64.add (global.get $g64) (i64.extend_i32_s (local.get $d))))
    (i64.add
      (i64.extend_i32_u (i32.load (i32.const 1024)))
      (i64.add (i64.extend_i32_u (global.get $g32)) (global.get $g64))))
)

(assert_return (invoke "step" (i32.const 5)) (i64.const 16909180))
(assert_return (invoke "step" (i32.const 3)) (i64.const 16909186))
