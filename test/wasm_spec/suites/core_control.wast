;; Core Wasm Structured Control, Calls, Recursion, Locals & Multi-Value Suite (0-WASI M0)

(module
  (type $mv_block (func (param i32) (result i32 i64)))

  (func $add1 (param i32) (result i32)
    (i32.add (local.get 0) (i32.const 1)))

  (func (export "nop_const") (result i32)
    nop
    (i32.const 123)
    (drop (i32.const 999)))

  (func (export "trap_unreachable") (result i32)
    unreachable)

  (func (export "select_i32") (param i32 i32 i32) (result i32)
    (select (local.get 0) (local.get 1) (local.get 2)))

  (func (export "select_i64") (param i64 i64 i32) (result i64)
    (select (local.get 0) (local.get 1) (local.get 2)))

  ;; Multi-value block & s33 type index + br / br_if
  (func (export "block_mv") (param $x i32) (result i32 i64)
    (local.get $x)
    (block $done (type $mv_block)
      (if (param i32) (result i32 i64)
        (i32.lt_s (local.get $x) (i32.const 0))
        (then
          drop
          (i32.const -1)
          (i64.const -100)
          br $done)
        (else
          (local.set $x)
          (i32.add (local.get $x) (i32.const 10))
          (i64.extend_i32_s (local.get $x))))))

  ;; Loop accumulator + local.tee
  (func (export "sum_to") (param $n i32) (result i32)
    (local $i i32)
    (local $acc i32)
    (block $break
      (loop $top
        (br_if $break (i32.gt_s (local.get $i) (local.get $n)))
        (local.set $acc (i32.add (local.get $acc) (local.get $i)))
        (drop (local.tee $i (i32.add (local.get $i) (i32.const 1))))
        (br $top)))
    (local.get $acc))

  ;; br_table dispatch
  (func (export "dispatch") (param $sel i32) (param $base i32) (result i32)
    (block $d
      (block $c
        (block $b
          (block $a
            (br_table $a $b $c $d (local.get $sel)))
          (return (i32.add (local.get $base) (i32.const 10))))
        (return (i32.add (local.get $base) (i32.const 20))))
      (return (i32.add (local.get $base) (i32.const 30))))
    (i32.add (local.get $base) (i32.const 40)))

  ;; 18 extra locals (phi-pruning preservation test: unmodified locals stay intact)
  (func (export "phi_prune_loop") (param i32 i32) (result i32)
    (local i32 i32 i32 i32 i32 i32 i32 i32 i32 i32 i32 i32 i32 i32 i32 i32)
    (local.set 12 (i32.const 7))
    (local.set 5 (i32.add (local.get 0) (local.get 1)))
    (block $exit
      (loop $hdr
        (br_if $exit (i32.ge_u (local.get 2) (local.get 0)))
        (if (i32.and (local.get 2) (i32.const 1))
          (then (local.set 17 (i32.add (local.get 17) (local.get 5))))
          (else (local.set 17 (i32.xor (local.get 17) (local.get 12)))))
        (local.set 2 (i32.add (local.get 2) (i32.const 1)))
        (br $hdr)))
    (i32.add (local.get 17) (local.get 5)))

  ;; Direct call + self recursion
  (func $fac (export "fac") (param $n i32) (result i32)
    (if (result i32) (i32.le_s (local.get $n) (i32.const 1))
      (then (i32.const 1))
      (else (i32.mul (local.get $n) (call $fac (i32.sub (local.get $n) (i32.const 1)))))))

  (func (export "call_helper") (param i32) (result i32)
    (call $add1 (call $fac (local.get 0))))
)

(assert_return (invoke "nop_const") (i32.const 123))
(assert_trap (invoke "trap_unreachable") "unreachable")
(assert_return (invoke "select_i32" (i32.const 11) (i32.const 22) (i32.const 1)) (i32.const 11))
(assert_return (invoke "select_i32" (i32.const 11) (i32.const 22) (i32.const 0)) (i32.const 22))
(assert_return (invoke "select_i32" (i32.const 11) (i32.const 22) (i32.const -5)) (i32.const 11))
(assert_return (invoke "select_i64" (i64.const 0x100000001) (i64.const -9) (i32.const 0)) (i64.const -9))
(assert_return (invoke "block_mv" (i32.const -3)) (i32.const -1) (i64.const -100))
(assert_return (invoke "block_mv" (i32.const 5)) (i32.const 15) (i64.const 5))
(assert_return (invoke "sum_to" (i32.const 10)) (i32.const 55))
(assert_return (invoke "sum_to" (i32.const 0)) (i32.const 0))
(assert_return (invoke "dispatch" (i32.const 0) (i32.const 100)) (i32.const 110))
(assert_return (invoke "dispatch" (i32.const 1) (i32.const 100)) (i32.const 120))
(assert_return (invoke "dispatch" (i32.const 2) (i32.const 100)) (i32.const 130))
(assert_return (invoke "dispatch" (i32.const 99) (i32.const 100)) (i32.const 140))
(assert_return (invoke "dispatch" (i32.const -1) (i32.const 100)) (i32.const 140))
(assert_return (invoke "phi_prune_loop" (i32.const 4) (i32.const 3)) (i32.const 23))
(assert_return (invoke "fac" (i32.const 6)) (i32.const 720))
(assert_return (invoke "call_helper" (i32.const 5)) (i32.const 121))
