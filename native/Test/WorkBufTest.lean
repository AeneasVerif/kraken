module

public import LeanQbeNative

/-!
# Reusable Mutable `WorkBuf` & `Code.runWithRoAndWork` Tests (`Test.WorkBufTest`)

Exercises:
1. `WorkBuf.alloc`, `WorkBuf.load`, `WorkBuf.withAlloc`, `WorkBuf.withLoaded`, `write`/`read`,
   bounds checks, empty/oversized rejection, double-free idempotence, and UAF rejection.
2. Zero-`mmap` execution via `Code.runWithRoAndWork` (`bufs := #[]`) passing both
   `.roPtr 0`/`.roLen 0` and `.workPtr 0`/`.workLen 0` across repeated calls with persisted state.
3. Combined `RoBuf` + `WorkBuf` + per-call `Buf` + `reads` path and error/rollback lease release.
4. Aliasing rejection (`workBufs = #[w, w]` referenced at two distinct indices) + clean release.
5. Concurrent `IO.asTask` exclusion on the same `WorkBuf`, deferred `free` while leased, and
   parallel execution of distinct `WorkBuf`s sharing one `RoBuf`.
-/

set_option autoImplicit false

public section

namespace Test.WorkBufTest

open LeanQbe.Native

private def assertTrue (msg : String) (cond : Bool) : IO Unit := do
  unless cond do
    throw (IO.userError s!"ASSERT FAILED: {msg}")

private def expectIOError {α : Type} (tag : String) (wantSubstr : String)
    (act : IO α) : IO Unit := do
  let err? ←
    try
      let _ ← act
      pure none
    catch e =>
      pure (some e.toString)
  match err? with
  | none => throw (IO.userError s!"{tag}: expected IO error, but succeeded")
  | some msg =>
    unless (msg.splitOn wantSubstr).length > 1 do
      throw (IO.userError s!"{tag}: expected '{wantSubstr}' in error, got: {msg}")

private def bytesOfList (xs : List UInt8) : ByteArray :=
  ByteArray.mk xs.toArray

private def wordsLE (ws : List UInt32) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity (ws.length * 4)
  for w in ws do
    out := out.push (w &&& 0xff).toUInt8
    out := out.push ((w >>> 8) &&& 0xff).toUInt8
    out := out.push ((w >>> 16) &&& 0xff).toUInt8
    out := out.push ((w >>> 24) &&& 0xff).toUInt8
  return out

/-- `add6(a0..a5) = a0 + a1 + a2 + a3 + a4 + a5`. -/
private def add6Bytes : Arch → ByteArray
  | .x86_64 => bytesOfList [
      0x48, 0x8d, 0x04, 0x37, -- lea rax, [rdi + rsi]
      0x48, 0x01, 0xd0,       -- add rax, rdx
      0x48, 0x01, 0xc8,       -- add rax, rcx
      0x4c, 0x01, 0xc0,       -- add rax, r8
      0x4c, 0x01, 0xc8,       -- add rax, r9
      0xc3                    -- ret
    ]
  | .aarch64 => wordsLE [
      0x8b010000, -- add x0, x0, x1
      0x8b020000, -- add x0, x0, x2
      0x8b030000, -- add x0, x0, x3
      0x8b040000, -- add x0, x0, x4
      0x8b050000, -- add x0, x0, x5
      0xd65f03c0  -- ret
    ]

/-- `roAccumWork(ro_ptr, ro_len, work_ptr, work_len, key, rounds) -> sum`:
Let `n = min(ro_len, work_len)`. Repeats `rounds` times: for `i < n`,
`work[i] := ((work[i] + ro[i]) ^ (key & 0xff)) & 0xff`. Returns `∑_{i < n} work[i]`. -/
private def roAccumWorkBytes : Arch → ByteArray
  | .x86_64 => bytesOfList [
      0x48, 0x39, 0xf1,                   -- cmp rcx, rsi
      0x48, 0x0f, 0x42, 0xf1,             -- cmovb rsi, rcx
      0x4d, 0x85, 0xc9,                   -- outer: test r9, r9
      0x74, 0x25,                         -- je sum_init
      0x45, 0x31, 0xd2,                   -- xor r10d, r10d
      0x49, 0x39, 0xf2,                   -- inner: cmp r10, rsi
      0x73, 0x18,                         -- jae next_round
      0x42, 0x0f, 0xb6, 0x04, 0x12,       -- movzx eax, byte ptr [rdx + r10]
      0x42, 0x0f, 0xb6, 0x0c, 0x17,       -- movzx ecx, byte ptr [rdi + r10]
      0x01, 0xc8,                         -- add eax, ecx
      0x44, 0x31, 0xc0,                   -- xor eax, r8d
      0x42, 0x88, 0x04, 0x12,             -- mov byte ptr [rdx + r10], al
      0x49, 0xff, 0xc2,                   -- inc r10
      0xeb, 0xe3,                         -- jmp inner
      0x49, 0xff, 0xc9,                   -- next_round: dec r9
      0xeb, 0xd6,                         -- jmp outer
      0x31, 0xc0,                         -- sum_init: xor eax, eax
      0x45, 0x31, 0xd2,                   -- xor r10d, r10d
      0x49, 0x39, 0xf2,                   -- sum_loop: cmp r10, rsi
      0x73, 0x0d,                         -- jae done
      0x42, 0x0f, 0xb6, 0x0c, 0x12,       -- movzx ecx, byte ptr [rdx + r10]
      0x48, 0x01, 0xc8,                   -- add rax, rcx
      0x49, 0xff, 0xc2,                   -- inc r10
      0xeb, 0xee,                         -- jmp sum_loop
      0xc3                                -- done: ret
    ]
  | .aarch64 => wordsLE [
      0xeb03003f, -- cmp x1, x3
      0x9a839021, -- csel x1, x1, x3, ls
      0xb40001a5, -- outer: cbz x5, sum_init
      0xd2800006, -- mov x6, #0
      0xeb0100df, -- inner: cmp x6, x1
      0x54000102, -- b.cs next_round
      0x38666847, -- ldrb w7, [x2, x6]
      0x38666808, -- ldrb w8, [x0, x6]
      0x0b0800e7, -- add w7, w7, w8
      0x4a0400e7, -- eor w7, w7, w4
      0x38266847, -- strb w7, [x2, x6]
      0x910004c6, -- add x6, x6, #1
      0x17fffff8, -- b inner
      0xd10004a5, -- next_round: sub x5, x5, #1
      0x17fffff4, -- b outer
      0xd2800009, -- sum_init: mov x9, #0
      0xd2800006, -- mov x6, #0
      0xeb0100df, -- sum_loop: cmp x6, x1
      0x540000a2, -- b.cs done
      0x38666847, -- ldrb w7, [x2, x6]
      0x8b070129, -- add x9, x9, x7
      0x910004c6, -- add x6, x6, #1
      0x17fffffb, -- b sum_loop
      0xaa0903e0, -- done: mov x0, x9
      0xd65f03c0  -- ret
    ]

/-- Reference model for `roAccumWorkBytes` with small `rounds`. -/
private def refAccumWork (ro workInit : ByteArray) (key : UInt8) (rounds : Nat) :
    ByteArray × UInt64 := Id.run do
  let n := min ro.size workInit.size
  let mut arr := workInit.data
  for _ in [:rounds] do
    for i in [:n] do
      let v : UInt8 := (arr[i]! + ro.get! i) ^^^ key
      arr := arr.set! i v
  let mut sum : UInt64 := 0
  for i in [:n] do
    sum := sum + arr[i]!.toUInt64
  return (ByteArray.mk arr, sum)

/-- Closed-form O(n) reference model for `roAccumWorkBytes` when `key == 0`. -/
private def refAccumWorkKey0 (ro workInit : ByteArray) (rounds : Nat) : ByteArray × UInt64 :=
  Id.run do
    let n := min ro.size workInit.size
    let rMod : UInt8 := (rounds % 256).toUInt8
    let mut arr := workInit.data
    let mut sum : UInt64 := 0
    for i in [:n] do
      let v : UInt8 := arr[i]! + rMod * ro.get! i
      arr := arr.set! i v
      sum := sum + v.toUInt64
    return (ByteArray.mk arr, sum)

private def testWorkBufLifecycle : IO Unit := do
  -- WorkArg BEq / DecidableEq
  assertTrue "WorkArg BEq"
    ((WorkArg.workPtr 0 == WorkArg.workPtr 0) && (WorkArg.workPtr 0 != WorkArg.workLen 0))

  -- Zero and oversized allocation rejection
  expectIOError "workbuf_alloc_0" "empty or oversized" (WorkBuf.alloc 0)
  expectIOError "workbuf_alloc_huge" "empty or oversized" (WorkBuf.alloc (2 ^ 40))
  expectIOError "workbuf_load_empty_0" "empty or oversized" (WorkBuf.load ByteArray.empty 0)

  -- WorkBuf.alloc: zero-filled, page-crossing size, write/read/bounds
  WorkBuf.withAlloc 5000 fun w => do
    assertTrue "workbuf alloc size == 5000" (w.size == 5000)
    assertTrue "workbuf initial !isBusy" (!(← w.isBusy))
    let head ← w.read 0 64
    assertTrue "workbuf alloc zero-filled head" (head.size == 64 && head.toList.all (· == 0))
    let tail ← w.read 4936 64
    assertTrue "workbuf alloc zero-filled tail" (tail.size == 64 && tail.toList.all (· == 0))
    assertTrue "workbuf !isBusy after read" (!(← w.isBusy))
    -- Write at offset 0 and crossing 4 KiB boundary
    let pat1 := bytesOfList [0xde, 0xad, 0xbe, 0xef]
    let pat2 := bytesOfList [0x11, 0x22, 0x33, 0x44, 0x55, 0x66]
    w.write 0 pat1
    w.write 4094 pat2
    assertTrue "workbuf !isBusy after write" (!(← w.isBusy))
    assertTrue "workbuf readback pat1" ((← w.read 0 4) == pat1)
    assertTrue "workbuf readback pat2 across 4KiB" ((← w.read 4094 6) == pat2)
    assertTrue "workbuf untouched byte remains 0" ((← w.read 4 1) == bytesOfList [0])
    -- Empty write/read at valid offsets (including end == size)
    w.write 5000 ByteArray.empty
    assertTrue "workbuf empty read at end" ((← w.read 5000 0).isEmpty)
    assertTrue "workbuf empty read mid" ((← w.read 10 0).isEmpty)
    -- Out-of-bounds read and write must fail cleanly and release lease
    expectIOError "workbuf_read_oob" "out of bounds" (w.read 4995 10)
    assertTrue "workbuf !isBusy after oob read" (!(← w.isBusy))
    expectIOError "workbuf_read_empty_oob" "out of bounds" (w.read 5001 0)
    assertTrue "workbuf !isBusy after empty oob read" (!(← w.isBusy))
    expectIOError "workbuf_write_oob" "out of bounds" (w.write 4998 pat1)
    assertTrue "workbuf !isBusy after oob write" (!(← w.isBusy))
    expectIOError "workbuf_write_empty_oob" "out of bounds" (w.write 5001 ByteArray.empty)
    assertTrue "workbuf !isBusy after empty oob write" (!(← w.isBusy))
    -- Original bytes remain intact after rejected writes
    assertTrue "workbuf pat1 intact after oob write" ((← w.read 0 4) == pat1)

  -- WorkBuf.load with init + extraZeros and with empty init + non-zero extraZeros
  let init := bytesOfList [9, 8, 7, 6, 5]
  WorkBuf.withLoaded init 11 fun w => do
    assertTrue "workbuf load size == 16" (w.size == 16)
    assertTrue "workbuf load prefix" ((← w.read 0 5) == init)
    let zeros ← w.read 5 11
    assertTrue "workbuf load extraZeros all 0" (zeros.size == 11 && zeros.toList.all (· == 0))
  WorkBuf.withLoaded ByteArray.empty 16 fun w => do
    assertTrue "workbuf load empty+16 size" (w.size == 16)
    assertTrue "workbuf load empty+16 zeros" ((← w.read 0 16).toList.all (· == 0))

  -- RAII frees on normal exit AND on exception exit
  let escapedRef ← IO.mkRef (none : Option WorkBuf)
  WorkBuf.withAlloc 32 fun w => escapedRef.set (some w)
  if let some w := ← escapedRef.get then
    expectIOError "withAlloc_raii_uaf" "freed" (w.read 0 1)
  else
    throw (IO.userError "expected escaped WorkBuf")

  let escapedErrRef ← IO.mkRef (none : Option WorkBuf)
  expectIOError "withLoaded_err_propagates" "boom" <|
    WorkBuf.withLoaded init 4 fun w => do
      escapedErrRef.set (some w)
      (throw (IO.userError "boom") : IO Unit)
  if let some w := ← escapedErrRef.get then
    expectIOError "withLoaded_err_raii_uaf" "freed" (w.write 0 (bytesOfList [1]))
  else
    throw (IO.userError "expected escaped WorkBuf on error")

  -- Explicit free, concurrent double-free idempotence, and UAF rejection
  let w2 ← WorkBuf.load (bytesOfList [1, 2, 3, 4])
  assertTrue "w2 read before free" ((← w2.read 0 4) == bytesOfList [1, 2, 3, 4])
  let tF1 ← IO.asTask w2.free
  let tF2 ← IO.asTask w2.free
  let _ ← IO.ofExcept tF1.get
  let _ ← IO.ofExcept tF2.get
  w2.free
  assertTrue "w2 !isBusy after free" (!(← w2.isBusy))
  expectIOError "workbuf_uaf_read" "freed" (w2.read 0 1)
  expectIOError "workbuf_uaf_write" "freed" (w2.write 0 (bytesOfList [7]))

private def testRunWithRoAndWork (cAdd cAccum : Code) : IO Unit := do
  let n : Nat := 4100
  let roData := ByteArray.mk (Array.ofFn fun (i : Fin n) => ((i.val * 13 + 5) % 256).toUInt8)
  let wInit := ByteArray.mk (Array.ofFn fun (i : Fin n) => ((i.val * 3 + 1) % 256).toUInt8)
  RoBuf.withLoaded roData fun ro => do
    WorkBuf.withLoaded wInit 0 fun w => do
      -- 1. Repeated zero-mmap calls (`bufs := #[]` omitted & explicit) with state persistence
      let args : Array WorkArg :=
        #[.roPtr 0, .roLen 0, .workPtr 0, .workLen 0, .imm 0x5a, .imm 2]
      let r1 ← cAccum.runWithRoAndWork 0 #[ro] #[w] (args := args)
      assertTrue "runWithRoAndWork call 1 empty outputs" r1.outputs.isEmpty
      assertTrue "ro activeReaders == 0 after call 1" ((← ro.activeReaders) == 0)
      assertTrue "w !isBusy after call 1" (!(← w.isBusy))
      let (exp1, sum1) := refAccumWork roData wInit 0x5a 2
      assertTrue s!"call 1 rc ({r1.rc} == {sum1})" (r1.rc == sum1)
      assertTrue "call 1 persisted work bytes" ((← w.read 0 n) == exp1)

      -- Call 2 continues from persisted state in `w` with explicit `bufs := #[]`
      let args2 : Array WorkArg :=
        #[.roPtr 0, .roLen 0, .workPtr 0, .workLen 0, .imm 0x3c, .imm 3]
      let r2 ← cAccum.runWithRoAndWork 0 #[ro] #[w] #[] args2
      assertTrue "ro activeReaders == 0 after call 2" ((← ro.activeReaders) == 0)
      assertTrue "w !isBusy after call 2" (!(← w.isBusy))
      let (exp2, sum2) := refAccumWork roData exp1 0x3c 3
      assertTrue s!"call 2 rc ({r2.rc} == {sum2})" (r2.rc == sum2)
      assertTrue "call 2 persisted work bytes" ((← w.read 0 n) == exp2)

      -- Call 3 with rounds == 0 verifies state stayed intact without modifying `w`
      let r3 ← cAccum.runWithRoAndWork 0 #[ro] #[w] #[]
        #[.roPtr 0, .roLen 0, .workPtr 0, .workLen 0, .imm 0xff, .imm 0]
      assertTrue s!"call 3 rounds=0 rc ({r3.rc} == {sum2})" (r3.rc == sum2)
      assertTrue "call 3 work bytes unchanged" ((← w.read 0 n) == exp2)

      -- 2. Two distinct WorkBufs in one zero-mmap call (passing both workPtr/workLen pairs)
      WorkBuf.withLoaded (bytesOfList [10, 20, 30, 40]) 0 fun wA =>
        WorkBuf.withLoaded (bytesOfList [1, 2, 3, 4]) 0 fun wB => do
          let rTwo ← cAccum.runWithRoAndWork 0 #[] #[wA, wB] #[]
            #[.workPtr 0, .workLen 0, .workPtr 1, .workLen 1, .imm 0x15, .imm 2]
          let (expB, sumB) :=
            refAccumWork (bytesOfList [10, 20, 30, 40]) (bytesOfList [1, 2, 3, 4]) 0x15 2
          assertTrue s!"two distinct workBufs rc ({rTwo.rc} == {sumB})" (rTwo.rc == sumB)
          assertTrue "two distinct workBufs wB mutated" ((← wB.read 0 4) == expB)
          assertTrue "two distinct workBufs wA intact"
            ((← wA.read 0 4) == bytesOfList [10, 20, 30, 40])
          assertTrue "wA !isBusy after two-workbuf call" (!(← wA.isBusy))
          assertTrue "wB !isBusy after two-workbuf call" (!(← wB.isBusy))

      -- 3. Combined path: RoBuf + WorkBuf + per-call Buf + reads (pointer + len + readback)
      let perCallInit := bytesOfList [10, 20, 30, 40]
      let rMix ← cAdd.runWithRoAndWork 0 #[ro] #[w] #[{ init := perCallInit, zeros := 6 }]
        #[.roLen 0, .workLen 0, .len 0, .imm 7] #[(0, 0, 4), (0, 4, 6)]
      assertTrue "mixed rc == roLen + workLen + bufLen + 7"
        (rMix.rc == (n + n + 10 + 7).toUInt64)
      assertTrue "mixed reads size == 2" (rMix.outputs.size == 2)
      assertTrue "mixed read 0 == init" (rMix.outputs[0]! == perCallInit)
      assertTrue "mixed read 1 == zeros" (rMix.outputs[1]!.toList.all (· == 0))
      assertTrue "ro activeReaders == 0 after mixed" ((← ro.activeReaders) == 0)
      assertTrue "w !isBusy after mixed" (!(← w.isBusy))
      WorkBuf.withLoaded (bytesOfList [5, 6, 7, 8]) 0 fun wMix => do
        let rMixPtr ← cAccum.runWithRoAndWork 0 #[ro] #[wMix]
          #[{ init := bytesOfList [1, 2, 3, 4], zeros := 0 }]
          #[.workPtr 0, .workLen 0, .ptr 0, .len 0, .imm 0x0f, .imm 1]
          #[(0, 0, 4)]
        let (expOut, sumOut) :=
          refAccumWork (bytesOfList [5, 6, 7, 8]) (bytesOfList [1, 2, 3, 4]) 0x0f 1
        assertTrue s!"mixed ptr rc ({rMixPtr.rc} == {sumOut})" (rMixPtr.rc == sumOut)
        assertTrue "mixed ptr readback matches" (rMixPtr.outputs[0]! == expOut)
        assertTrue "wMix !isBusy after mixed ptr" (!(← wMix.isBusy))

      -- 4. Error & mid-acquisition rollback paths must release all acquired ro/work leases
      expectIOError "rw_bad_entry" "bad entry offset"
        (cAdd.runWithRoAndWork cAdd.size.toNat #[ro] #[w] #[] #[.roLen 0, .workLen 0])
      expectIOError "rw_7_args" "more than 6 arguments"
        (cAdd.runWithRoAndWork 0 #[ro] #[w] #[]
          #[.imm 0, .imm 1, .imm 2, .imm 3, .imm 4, .imm 5, .imm 6])
      expectIOError "rw_bad_buf_after_acquire" "bad buffer index"
        (cAdd.runWithRoAndWork 0 #[ro] #[w] #[] #[.roLen 0, .workLen 0, .ptr 0])
      assertTrue "ro released after bad buf" ((← ro.activeReaders) == 0)
      assertTrue "w released after bad buf" (!(← w.isBusy))
      expectIOError "rw_bad_ro_after_work" "bad robuf index"
        (cAdd.runWithRoAndWork 0 #[ro] #[w] #[] #[.workLen 0, .roPtr 5])
      assertTrue "w released after bad ro" (!(← w.isBusy))
      expectIOError "rw_bad_work_after_ro_and_work" "bad workbuf index"
        (cAdd.runWithRoAndWork 0 #[ro] #[w] #[] #[.roPtr 0, .workPtr 0, .workLen 3])
      assertTrue "ro released after bad work" ((← ro.activeReaders) == 0)
      assertTrue "w released after bad work" (!(← w.isBusy))
      expectIOError "rw_empty_bufs_bad_read" "read out of bounds"
        (cAdd.runWithRoAndWork 0 #[ro] #[w] #[] #[.roLen 0, .workLen 0] #[(0, 0, 1)])
      assertTrue "ro released after empty-bufs bad read" ((← ro.activeReaders) == 0)
      assertTrue "w released after empty-bufs bad read" (!(← w.isBusy))
      expectIOError "rw_nonempty_bufs_bad_read" "read out of bounds"
        (cAdd.runWithRoAndWork 0 #[ro] #[w] #[{ zeros := 8 }]
          #[.roLen 0, .workLen 0, .len 0] #[(0, 4, 8)])
      assertTrue "ro released after nonempty-bufs bad read" ((← ro.activeReaders) == 0)
      assertTrue "w released after nonempty-bufs bad read" (!(← w.isBusy))

      -- 4. Aliasing rejection: same WorkBuf at distinct indices `#[w, w]` or dup `.workPtr 0`
      expectIOError "rw_alias_ptr_ptr" "busy"
        (cAdd.runWithRoAndWork 0 #[ro] #[w, w] #[] #[.roPtr 0, .workPtr 0, .workPtr 1])
      assertTrue "ro released after alias ptr/ptr" ((← ro.activeReaders) == 0)
      assertTrue "w released after alias ptr/ptr" (!(← w.isBusy))
      expectIOError "rw_alias_same_idx_ptr_ptr" "busy"
        (cAdd.runWithRoAndWork 0 #[ro] #[w] #[] #[.roPtr 0, .workPtr 0, .workPtr 0])
      assertTrue "ro released after same-idx alias ptr/ptr" ((← ro.activeReaders) == 0)
      assertTrue "w released after same-idx alias ptr/ptr" (!(← w.isBusy))
      expectIOError "rw_alias_same_idx_len_ptr_ptr" "busy"
        (cAdd.runWithRoAndWork 0 #[ro] #[w] #[] #[.workLen 0, .workPtr 0, .workPtr 0])
      assertTrue "w released after len+ptr+ptr alias" (!(← w.isBusy))
      expectIOError "rw_alias_ptr_len" "busy"
        (cAdd.runWithRoAndWork 0 #[ro] #[w, w] #[] #[.workPtr 0, .workLen 1])
      assertTrue "w released after alias ptr/len" (!(← w.isBusy))
      -- Duplicate `.workLen 0` without duplicate `.workPtr 0` remains allowed
      let rDupLen ← cAdd.runWithRoAndWork 0 #[ro] #[w] #[] #[.workLen 0, .workLen 0]
      assertTrue "duplicate workLen allowed" (rDupLen.rc == (2 * n).toUInt64)
      assertTrue "w released after duplicate workLen" (!(← w.isBusy))
      -- Subsequent call on `w` MUST still succeed after rejected aliasing attempts
      let rAfter ← cAdd.runWithRoAndWork 0 #[ro] #[w] #[] #[.roLen 0, .workLen 0]
      assertTrue "call after aliasing rejection succeeds" (rAfter.rc == (2 * n).toUInt64)
      assertTrue "ro released after recovery call" ((← ro.activeReaders) == 0)
      assertTrue "w released after recovery call" (!(← w.isBusy))

      -- 5. Freed RoBuf / WorkBuf mid-acquisition rollback
      let freedRo ← RoBuf.load (bytesOfList [1, 2])
      freedRo.free
      expectIOError "rw_freed_ro_after_work" "freed"
        (cAdd.runWithRoAndWork 0 #[freedRo] #[w] #[] #[.workPtr 0, .roPtr 0])
      assertTrue "w released after freed ro" (!(← w.isBusy))

      let freedW ← WorkBuf.alloc 16
      freedW.free
      expectIOError "rw_freed_work_after_ro" "freed"
        (cAdd.runWithRoAndWork 0 #[ro] #[w, freedW] #[] #[.roPtr 0, .workPtr 0, .workPtr 1])
      assertTrue "ro released after freed work" ((← ro.activeReaders) == 0)
      assertTrue "w released after freed work" (!(← w.isBusy))

private def calibrateRounds (cAccum : Code) (ro : RoBuf) (w : WorkBuf)
    (targetMs : Nat) : IO Nat := do
  let probeRounds : Nat := 200
  let t0 ← IO.monoNanosNow
  let _ ← cAccum.runWithRoAndWork 0 #[ro] #[w] #[]
    #[.roPtr 0, .roLen 0, .workPtr 0, .workLen 0, .imm 0, .imm probeRounds.toUInt64]
  let t1 ← IO.monoNanosNow
  let dtNs := max (t1 - t0) 1
  let raw := (probeRounds * targetMs * 1000000) / dtNs
  return max 2000 (min 250000 raw)

private def waitUntilBusy (w : WorkBuf) {α : Type} (t : Task (Except IO.Error α)) : IO Bool := do
  for _ in [:5000] do
    if ← w.isBusy then
      return true
    if ← IO.hasFinished t then
      return false
    IO.sleep 1
  return ← w.isBusy

private def testConcurrencyAndDeferredFree (cAdd cAccum : Code) : IO Unit := do
  let n : Nat := 4096
  let roData := ByteArray.mk (Array.ofFn fun (i : Fin n) => ((i.val * 11 + 1) % 256).toUInt8)
  let init1 := ByteArray.mk (Array.ofFn fun (i : Fin n) => ((i.val * 5 + 3) % 256).toUInt8)
  let init2 := ByteArray.mk (Array.ofFn fun (i : Fin n) => ((i.val * 7 + 9) % 256).toUInt8)

  RoBuf.withLoaded roData fun ro => do
    -- Calibrate so each concurrency probe lasts ~150 ms regardless of host CPU speed
    let baseRounds ← WorkBuf.withAlloc n fun wCal => calibrateRounds cAccum ro wCal 150

    -- Part A: Concurrent exclusion on same WorkBuf + concurrent sharing of same RoBuf
    let observedBusyRef ← IO.mkRef false
    let mut rounds := baseRounds
    for _ in [:2] do
      if !(← observedBusyRef.get) then
        WorkBuf.withLoaded init1 0 fun w1 => do
          WorkBuf.withLoaded init2 0 fun w2 => do
            let t1 ← IO.asTask <|
              cAccum.runWithRoAndWork 0 #[ro] #[w1] #[]
                #[.roPtr 0, .roLen 0, .workPtr 0, .workLen 0, .imm 0, .imm rounds.toUInt64]
            if ← waitUntilBusy w1 t1 then
              observedBusyRef.set true
              -- All concurrent accesses to the SAME WorkBuf `w1` must fail cleanly with "busy"
              expectIOError "conc_w1_read_busy" "busy" (w1.read 0 1)
              expectIOError "conc_w1_write_busy" "busy" (w1.write 0 (bytesOfList [1]))
              expectIOError "conc_w1_call_busy" "busy"
                (cAdd.runWithRoAndWork 0 #[] #[w1] #[] #[.workPtr 0, .workLen 0])
              -- A DISTINCT WorkBuf `w2` sharing the SAME `ro` runs cleanly concurrently!
              let t2 ← IO.asTask <|
                cAccum.runWithRoAndWork 0 #[ro] #[w2] #[]
                  #[.roPtr 0, .roLen 0, .workPtr 0, .workLen 0, .imm 0, .imm 17]
              let r2 ← IO.ofExcept t2.get
              let (exp2, sum2) := refAccumWorkKey0 roData init2 17
              assertTrue s!"conc w2 rc ({r2.rc} == {sum2})" (r2.rc == sum2)
              assertTrue "conc w2 bytes exact" ((← w2.read 0 n) == exp2)
              assertTrue "conc w2 !isBusy" (!(← w2.isBusy))
            let r1 ← IO.ofExcept t1.get
            let (exp1, sum1) := refAccumWorkKey0 roData init1 rounds
            assertTrue s!"conc w1 rc ({r1.rc} == {sum1})" (r1.rc == sum1)
            assertTrue "conc w1 bytes exact (no corruption)" ((← w1.read 0 n) == exp1)
            assertTrue "conc w1 !isBusy after join" (!(← w1.isBusy))
        rounds := min 400000 (rounds * 2)
    assertTrue "observed concurrent WorkBuf busy exclusion" (← observedBusyRef.get)
    assertTrue "ro activeReaders == 0 after Part A" ((← ro.activeReaders) == 0)

    -- Part B: Deferred `free` while a native call holds an active lease on `wDef`
    let mut observedDeferred := false
    let mut defRounds := baseRounds
    for _ in [:2] do
      if !observedDeferred then
        let wDef ← WorkBuf.load init1
        let tDef ← IO.asTask <|
          cAccum.runWithRoAndWork 0 #[ro] #[wDef] #[]
            #[.roPtr 0, .roLen 0, .workPtr 0, .workLen 0, .imm 0, .imm defRounds.toUInt64]
        if ← waitUntilBusy wDef tDef then
          observedDeferred := true
          -- Free while native kernel is actively reading/writing `wDef` (must defer munmap!)
          wDef.free
          expectIOError "deferred_free_uaf_while_busy" "freed" (wDef.read 0 1)
        let rDef ← IO.ofExcept tDef.get
        let (_, sumDef) := refAccumWorkKey0 roData init1 defRounds
        assertTrue s!"deferred-free task rc ({rDef.rc} == {sumDef})" (rDef.rc == sumDef)
        wDef.free -- idempotent even if already unmapped on release
        assertTrue "wDef !isBusy after deferred free" (!(← wDef.isBusy))
        expectIOError "deferred_free_uaf_after_join" "freed" (wDef.write 0 (bytesOfList [1]))
        defRounds := min 400000 (defRounds * 2)
    assertTrue "observed deferred WorkBuf.free while leased" observedDeferred
    assertTrue "ro activeReaders == 0 after Part B" ((← ro.activeReaders) == 0)

    -- Part C: 4 parallel worker tasks sharing 1 RoBuf, each owning a distinct WorkBuf
    let numWorkers : Nat := 4
    let mut tasks : Array (Task (Except IO.Error Unit)) := Array.mkEmpty numWorkers
    for k in [:numWorkers] do
      let task ← IO.asTask do
        let wInitK := ByteArray.mk (Array.ofFn fun (i : Fin n) => ((i.val + k * 37) % 256).toUInt8)
        let stepRounds : Nat := 13 + k * 7
        let totalRounds : Nat := stepRounds * 5
        WorkBuf.withLoaded wInitK 0 fun wk => do
          let mut lastRc : UInt64 := 0
          for _ in [:5] do
            let r ← cAccum.runWithRoAndWork 0 #[ro] #[wk] #[]
              #[.roPtr 0, .roLen 0, .workPtr 0, .workLen 0, .imm 0, .imm stepRounds.toUInt64]
            lastRc := r.rc
          let (expK, sumK) := refAccumWorkKey0 roData wInitK totalRounds
          assertTrue s!"worker {k} rc ({lastRc} == {sumK})" (lastRc == sumK)
          assertTrue s!"worker {k} bytes exact" ((← wk.read 0 n) == expK)
      tasks := tasks.push task
    for t in tasks do
      let _ ← IO.ofExcept t.get
    assertTrue "ro activeReaders == 0 after 4-worker parallel test" ((← ro.activeReaders) == 0)

/-- Run all `WorkBuf` and `Code.runWithRoAndWork` tests on supported hosts. -/
def runAll : IO Unit := do
  if System.Platform.isOSX || System.Platform.isWindows then
    return
  let some arch := hostArch? | return
  testWorkBufLifecycle
  let cAdd ← Code.load arch (add6Bytes arch)
  let cAccum ← Code.load arch (roAccumWorkBytes arch)
  testRunWithRoAndWork cAdd cAccum
  testConcurrencyAndDeferredFree cAdd cAccum
  IO.println s!"[WorkBufTest] arch={repr arch}: ALL PASSED"

end Test.WorkBufTest

end
