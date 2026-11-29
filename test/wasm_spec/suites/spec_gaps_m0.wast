;; Targeted Regression Suite Exercising All 6 Critical Soundness/Conformance Gaps
;; Documented in `wasm_sandbox_correctness_plan.md` (M0 Baseline).

;; ============================================================================
;; GAP 1: `DataCount (12)`-before-`Code (10)` in `Decode.lean:460`
;; ============================================================================

;; Valid Wasm 2.0 binary with Sec 12 (DataCount = 0) before Sec 10 (Code).
;; Bytes: header | Sec1:()->i32 | Sec3:[0] | Sec5:1page | Sec7:"f"->0 | Sec12:0 | Sec10:i32.const 42
;; @id gap1_datacount0_mod
(module binary
  "\00asm\01\00\00\00"
  "\01\05\01\60\00\01\7f"
  "\03\02\01\00"
  "\05\03\01\00\01"
  "\07\05\01\01f\00\00"
  "\0c\01\00"
  "\0a\06\01\04\00\41\2a\0b")

;; @id gap1_datacount0_before_code
(assert_return (invoke "f") (i32.const 42))

;; Valid Wasm 2.0 module with active Data + DataCount(1) before Code
;; @id gap1_datacount1_mod
(module
  (datacount 1)
  (memory 1)
  (func (export "read") (result i32) (i32.load8_u (i32.const 1024)))
  (data (i32.const 1024) "\2a"))

;; @id gap1_datacount1_before_code
(assert_return (invoke "read") (i32.const 42))

;; Invalid section order: Sec 10 (Code) BEFORE Sec 12 (DataCount)
;; @id gap1_datacount_after_code_malformed
(assert_malformed
  (module binary
    "\00asm\01\00\00\00"
    "\01\05\01\60\00\01\7f"
    "\03\02\01\00"
    "\07\05\01\01f\00\00"
    "\0a\06\01\04\00\41\2a\0b"
    "\0c\01\00")
  "unexpected content after last section")

;; ============================================================================
;; GAP 2: Export alias `find?` dropping + non-func export checks (`Decode.lean:376-391`)
;; ============================================================================

;; @id gap2_alias_mod
(module
  (func (export "primary") (export "alias") (result i32)
    (i32.const 77)))

;; @id gap2_export_alias_primary
(assert_return (invoke "primary") (i32.const 77))
;; @id gap2_export_alias_secondary
(assert_return (invoke "alias") (i32.const 77))

;; Unexported func 0 synthesizes "wasm_fn_0", colliding with exported func 1 named "wasm_fn_0"
;; @id gap2_wasm_fn0_mod
(module
  (func (result i32) (i32.const 1))
  (func (export "wasm_fn_0") (result i32) (i32.const 2)))

;; @id gap2_wasm_fn_0_collision
(assert_return (invoke "wasm_fn_0") (i32.const 2))

;; Duplicate export name across func and memory (invalid in Wasm)
;; @id gap2_dup_export_func_mem
(assert_invalid
  (module
    (memory 1)
    (func (export "x") (result i32) (i32.const 1))
    (export "x" (memory 0)))
  "duplicate export name")

;; Out-of-bounds memory export index (no memory declared)
;; @id gap2_oob_mem_export
(assert_invalid
  (module
    (func (export "f"))
    (export "m" (memory 0)))
  "unknown memory")

;; Out-of-bounds global export index (no globals declared)
;; @id gap2_oob_global_export
(assert_invalid
  (module
    (func (export "f"))
    (export "g" (global 0)))
  "unknown global")

;; ============================================================================
;; GAP 3: `WMemArg.align` illegal `2^align > width.bytes` (`Validate.lean:160-165`)
;; ============================================================================

;; @id gap3_invalid_load_align8
(assert_invalid
  (module
    (memory 1)
    (func (param i32) (result i32)
      (i32.load align=8 (local.get 0))))
  "alignment must not be larger than natural")

;; @id gap3_invalid_store8_align2
(assert_invalid
  (module
    (memory 1)
    (func (param i32 i32)
      (i32.store8 align=2 (local.get 0) (local.get 1))))
  "alignment must not be larger than natural")

;; @id gap3_invalid_i64load_align16
(assert_invalid
  (module
    (memory 1)
    (func (param i32) (result i64)
      (i64.load align=16 (local.get 0))))
  "alignment must not be larger than natural")

;; ============================================================================
;; GAP 4: Polymorphic unreachable stack (`Validate.lean:46-49`)
;; ============================================================================

;; @id gap4_unreach_mod
(module
  (func (export "poly_select_eqz") (result i32)
    unreachable
    select
    i64.eqz)
  (func (export "poly_select_add") (result i64)
    unreachable
    (i32.const 1)
    select
    (i64.const 2)
    i64.add))

;; @id gap4_unreach_select_i64_eqz
(assert_trap (invoke "poly_select_eqz") "unreachable")
;; @id gap4_unreach_select_i64_add
(assert_trap (invoke "poly_select_add") "unreachable")

;; ============================================================================
;; GAP 5: Mutable globals / `spSlot` / `initFlagSlot` `[0..1024)` + lazy `__init_data`
;; ============================================================================

;; 5a: Guest store to 1020 aliases first mutable i32 global (`spCanShareG0`)
;; @id gap5_global_alias_1020_mod
(module
  (memory 1)
  (global $g0 (mut i32) (i32.const 42))
  (func (export "corrupt_and_get") (result i32)
    (i32.store (i32.const 1020) (i32.const 999))
    (global.get $g0)))

;; @id gap5_global_alias_1020
(assert_return (invoke "corrupt_and_get") (i32.const 42))

;; 5a-2: Guest store to 1008 aliases second mutable global
;; @id gap5_global2_alias_1008_mod
(module
  (memory 1)
  (global $g0 (mut i32) (i32.const 1))
  (global $g1 (mut i32) (i32.const 7))
  (func (export "corrupt_g1") (result i32)
    (i32.store (i32.const 1008) (i32.const 888))
    (global.get $g1)))

;; @id gap5_global2_alias_1008
(assert_return (invoke "corrupt_g1") (i32.const 7))

;; 5b: Clearing mem[1016] triggers lazy __init_data re-execution on next export call
;; @id gap5_init_flag_mod
(module
  (memory 1)
  (data (i32.const 1024) "\2a\00\00\00")
  (func (export "mutate_and_zero_flag") (result i32)
    (i32.store (i32.const 1024) (i32.const 77))
    (i32.store (i32.const 1016) (i32.const 0))
    (i32.load (i32.const 1024)))
  (func (export "read_1024") (result i32)
    (i32.load (i32.const 1024))))

(assert_return (invoke "mutate_and_zero_flag") (i32.const 77))
;; @id gap5_init_flag_reinit_1016
(assert_return (invoke "read_1024") (i32.const 77))

;; 5c-1: Valid active data segment in [0..1024) rejected due to slot overlap
;; @id gap5_data_in_low_mem_mod
(module
  (memory 1)
  (data (i32.const 1016) "\01\02\03\04")
  (func (export "rd") (result i32)
    (i32.load (i32.const 1016))))

;; @id gap5_data_in_low_mem_1016
(assert_return (invoke "rd") (i32.const 0x04030201))

;; 5c-2: 5-param shadow stack clobbers guest memory near end of page 0 (65520)
;; @id gap5_shadow_stack_mod
(module
  (memory 1)
  (func $leaf5 (param i32 i32 i32 i32 i32) (result i32)
    (local.get 4))
  (func (export "run") (result i32)
    (i32.store (i32.const 65520) (i32.const 123456))
    (drop (call $leaf5 (i32.const 1) (i32.const 2) (i32.const 3) (i32.const 4) (i32.const 5)))
    (i32.load (i32.const 65520))))

;; @id gap5_shadow_stack_clobber
(assert_return (invoke "run") (i32.const 123456))

;; 5d-1: memory(min=0) + mutable global traps on lazy __init_data writing initFlagSlot(1016)
;; @id gap5_init_pages0_mod
(module
  (memory 0)
  (global $g (mut i32) (i32.const 42))
  (func (export "getg") (result i32)
    (global.get $g)))

;; @id gap5_init_pages0_mut_global
(assert_return (invoke "getg") (i32.const 42))

;; 5d-2: OOB active data segment must trap at module instantiation (not accepted + lazy trap)
;; @id gap5_oob_data_instantiation
(assert_trap
  (module
    (memory 1 1)
    (data (i32.const 1024) "\aa")
    (data (i32.const 65536) "\bb")
    (func (export "rd") (result i32) (i32.load8_u (i32.const 1024))))
  "out of bounds memory access")
