module

public import LeanQbeNative
public import Test.VerifiedKernelTest
public import Test.WorkBufTest

/-!
# Runnable Tests & Overhead Benchmarks for `LeanQbe.Native` (`Test.NativeTest`)

Exercises:
1. Portable unit tests (`Arch`, `Buf.size`, `Arg`, error paths on `Code.load`/`Code.run`/bounds).
2. Verified position-independent machine-code kernels on Linux x86-64 and AArch64:
   - `add6`: 6-register C ABI (`a0..a5 -> rc`) with zero arena buffers.
   - `multi`: non-zero entry offset dispatch (`add_one` at offset 0, `sub_one` at offset 5/8).
   - `xorCopy`: 2-buffer fresh arena (`init` + `zeros` tail, `.ptr`/`.len`, buffer disjointness,
     readback via `Code.run`, input immutability).
3. Optional `--wx-deny-check` mode: verifies `Code.load` returns a clean `IO.userError` under
   `MemoryDenyWriteExecute=yes` (W^X denied).
4. Per-call overhead measurement (zero-buffer direct call + fresh-arena 64B & 64KiB calls).
-/

set_option autoImplicit false

public section

namespace Test.NativeTest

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

/-- `add6(a0..a5) = a0 + a1 + a2 + a3 + a4 + a5` (SysV x86-64: 17 B; AAPCS64: 24 B). -/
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

/-- Two entry points in one blob: offset 0 = `a0 + 1`, second entry = `a0 - 1`. -/
private def multiEntryBytes : Arch → (ByteArray × Nat)
  | .x86_64 =>
    (bytesOfList [
      0x48, 0x8d, 0x47, 0x01, 0xc3, -- [0] lea rax, [rdi + 1]; ret
      0x48, 0x8d, 0x47, 0xff, 0xc3  -- [5] lea rax, [rdi - 1]; ret
    ], 5)
  | .aarch64 =>
    (wordsLE [
      0x91000400, 0xd65f03c0, -- [0] add x0, x0, #1; ret
      0xd1000400, 0xd65f03c0  -- [8] sub x0, x0, #1; ret
    ], 8)

/-- `xorCopy(src, len, dst, key)`: writes `dst[i] = src[i] ^ (key & 0xff)` for `i < len`,
and returns `∑ dst[i]` in `rax`/`x0`. -/
private def xorCopyBytes : Arch → ByteArray
  | .x86_64 => bytesOfList [
      0x31, 0xc0,                   -- xor eax, eax
      0x45, 0x31, 0xc0,             -- xor r8d, r8d
      0x49, 0x39, 0xf0,             -- cmp r8, rsi
      0x73, 0x14,                   -- jae +20 (ret)
      0x46, 0x0f, 0xb6, 0x0c, 0x07, -- movzx r9d, byte ptr [rdi + r8]
      0x41, 0x30, 0xc9,             -- xor r9b, cl
      0x46, 0x88, 0x0c, 0x02,       -- mov byte ptr [rdx + r8], r9b
      0x4c, 0x01, 0xc8,             -- add rax, r9
      0x49, 0xff, 0xc0,             -- inc r8
      0xeb, 0xe7,                   -- jmp loop
      0xc3                          -- ret
    ]
  | .aarch64 => wordsLE [
      0xd2800004, -- mov x4, #0
      0xd2800005, -- mov x5, #0
      0xeb0100bf, -- cmp x5, x1
      0x54000102, -- b.cs done
      0x38656806, -- ldrb w6, [x0, x5]
      0x4a0300c6, -- eor w6, w6, w3
      0x12001cc6, -- and w6, w6, #0xff
      0x38256846, -- strb w6, [x2, x5]
      0x8b060084, -- add x4, x4, x6
      0x910004a5, -- add x5, x5, #1
      0x17fffff8, -- b loop
      0xaa0403e0, -- mov x0, x4
      0xd65f03c0  -- ret
    ]

private def oppositeArch : Arch → Arch
  | .x86_64 => .aarch64
  | .aarch64 => .x86_64

private def fmtUs (ns : Nat) : String :=
  let tenths := (ns * 10) / 1000
  s!"{tenths / 10}.{tenths % 10} us"

private def testPortableUnits : IO Unit := do
  let b0 : Buf := {}
  let b1 : Buf := { init := bytesOfList [1, 2, 3], zeros := 10 }
  assertTrue "empty Buf.size == 0" (b0.size == 0)
  assertTrue "Buf.size == init.size + zeros" (b1.size == 13)
  assertTrue "Arch BEq reflexive" ((Arch.x86_64 == Arch.x86_64) && (Arch.x86_64 != Arch.aarch64))
  assertTrue "Arg BEq" ((Arg.imm 7 == Arg.imm 7) && (Arg.ptr 0 != Arg.len 0))

private def testLoadAndCallErrors (arch : Arch) (cAdd : Code) : IO Unit := do
  expectIOError "load_empty" "empty or oversized" (Code.load arch ByteArray.empty)
  expectIOError "load_wrong_arch" "does not match host"
    (Code.load (oppositeArch arch) (add6Bytes arch))
  expectIOError "call_entry_eq_size" "bad entry offset"
    (cAdd.run cAdd.size.toNat #[] #[])
  expectIOError "call_entry_gt_size" "bad entry offset"
    (cAdd.run (cAdd.size.toNat + 10) #[] #[])
  expectIOError "call_7_args" "more than 6 arguments"
    (cAdd.run 0 #[] #[.imm 0, .imm 1, .imm 2, .imm 3, .imm 4, .imm 5, .imm 6])
  expectIOError "call_ptr_oob_empty" "bad buffer index"
    (cAdd.run 0 #[] #[.ptr 0])
  expectIOError "call_len_oob" "bad buffer index"
    (cAdd.run 0 #[{ zeros := 8 }] #[.len 1])
  expectIOError "run_read_buf_oob" "read out of bounds"
    (cAdd.run 0 #[{ zeros := 8 }] #[] #[(1, 0, 1)])
  expectIOError "run_read_off_oob" "read out of bounds"
    (cAdd.run 0 #[{ zeros := 8 }] #[] #[(0, 5, 4)])
  let rInBounds ← cAdd.run 0 #[{ init := bytesOfList [42], zeros := 7 }] #[.imm 1] #[(0, 0, 1)]
  assertTrue "in-scope Code.run readback succeeds"
    (rInBounds.outputs.size == 1 && rInBounds.outputs[0]! == bytesOfList [42])

private def checkXorArenaSpan (cXor : Code) (totalLen : Nat) : IO Unit := do
  -- `4096` in `Code.call` is only intra-arena buffer spacing inside one `mmap` (not an OS page-size
  -- assumption); test spans crossing both 4 KiB (`4100`) and 64 KiB (`65540`) boundaries.
  let srcInit := bytesOfList [0x10, 0x20, 0x30, 0x40]
  let srcSnap := ByteArray.mk srcInit.data
  let key : UInt8 := 0x5a
  let bufs : Array Buf := #[
    { init := srcInit, zeros := totalLen - srcInit.size },
    { zeros := totalLen },
    { zeros := totalLen + 900 }
  ]
  let args : Array Arg := #[.ptr 0, .len 0, .ptr 1, .imm key.toUInt64]
  let rXor ← cXor.run 0 bufs args #[(1, 0, totalLen), (1, 0, 0), (2, 0, 16)]
  assertTrue "src ByteArray untouched after call" (srcInit == srcSnap)
  assertTrue "3 readback outputs recorded" (rXor.outputs.size == 3)
  let out := rXor.outputs[0]!
  assertTrue "empty slice read returns empty ByteArray" rXor.outputs[1]!.isEmpty
  assertTrue "untouched zero buffer reads all zeros" (rXor.outputs[2]!.toList.all (· == 0))
  assertTrue s!"xorCopy output len == {totalLen}" (out.size == totalLen)
  let mut wantSum : UInt64 := 0
  for i in [:totalLen] do
    let orig : UInt8 := if i < srcInit.size then srcInit.get! i else 0
    let want : UInt8 := orig ^^^ key
    assertTrue s!"xorCopy byte {i} mismatch" (out.get! i == want)
    wantSum := wantSum + want.toUInt64
  assertTrue s!"xorCopy sum {rXor.rc} == {wantSum}" (rXor.rc == wantSum)

private def reportHostPageSize : IO Unit := do
  let res? ←
    try
      pure (some (← IO.Process.output { cmd := "getconf", args := #["PAGESIZE"] }))
    catch _ =>
      pure none
  if let some res := res? then
    if res.exitCode == 0 then
      if let some ps := res.stdout.trimAscii.toString.toNat? then
        assertTrue s!"host page size positive & >= 4096 (got {ps})"
          (ps >= 4096 && ps % 4096 == 0)
        IO.println s!"[NativeTest] host page_size={ps} B (page-size-agnostic arena OK)"

private def testKernelsAndLayout (arch : Arch) : IO (Code × Code) := do
  -- 1. 6-arg register kernel with zero buffers
  let cAdd ← Code.load arch (add6Bytes arch)
  let rAdd ← cAdd.run 0 #[] #[.imm 10, .imm 20, .imm 30, .imm 40, .imm 50, .imm 60]
  assertTrue s!"add6(10..60) == 210 (got {rAdd.rc})" (rAdd.rc == 210)
  let rAddWrap ← cAdd.run 0 #[] #[.imm 0xffffffffffffffff, .imm 2, .imm 0, .imm 0, .imm 0, .imm 0]
  assertTrue s!"add6 wraparound == 1 (got {rAddWrap.rc})" (rAddWrap.rc == 1)

  -- 2. Multi-entry blob dispatch
  let (multiBytes, subOff) := multiEntryBytes arch
  let cMulti ← Code.load arch multiBytes
  let rInc ← cMulti.run 0 #[] #[.imm 41]
  let rDec ← cMulti.run subOff #[] #[.imm 43]
  assertTrue s!"multi entry 0: 41 + 1 == 42 (got {rInc.rc})" (rInc.rc == 42)
  assertTrue s!"multi entry {subOff}: 43 - 1 == 42 (got {rDec.rc})" (rDec.rc == 42)

  -- 3. Multi-buffer fresh arena: page-size-agnostic spans crossing 4 KiB and 64 KiB
  let cXor ← Code.load arch (xorCopyBytes arch)
  checkXorArenaSpan cXor 4100
  checkXorArenaSpan cXor 65540

  -- 4. RoBuf immutable PROT_READ mapping + zero-copy Code.runWithRo
  expectIOError "robuf_empty" "empty or oversized" (RoBuf.load ByteArray.empty)
  let roData := ByteArray.mk (Array.ofFn fun (i : Fin 5000) => ((i.val * 7 + 3) % 256).toUInt8)
  RoBuf.withLoaded roData fun ro => do
    assertTrue "robuf size" (ro.size == 5000)
    assertTrue "robuf initial activeReaders == 0" ((← ro.activeReaders) == 0)
    let slice ← ro.read 10 16
    assertTrue "robuf readback" (slice == roData.extract 10 26)
    assertTrue "robuf activeReaders == 0 after read" ((← ro.activeReaders) == 0)
    expectIOError "robuf_oob" "out of bounds" (ro.read 4990 20)
    assertTrue "robuf activeReaders == 0 after oob read" ((← ro.activeReaders) == 0)
    let key : UInt8 := 0x5a
    let res ← cXor.runWithRo 0 #[ro] #[{ zeros := 5000 }]
      #[.roPtr 0, .roLen 0, .ptr 0, .imm key.toUInt64] #[(0, 0, 5000)]
    assertTrue "robuf activeReaders == 0 after runWithRo" ((← ro.activeReaders) == 0)
    let out := res.outputs[0]!
    let mut expectSum : UInt64 := 0
    for i in [:5000] do
      let want := roData.get! i ^^^ key
      assertTrue s!"robuf xor mismatch at {i}" (out.get! i == want)
      expectSum := expectSum + want.toUInt64
    assertTrue "robuf xor sum" (res.rc == expectSum)
    -- Re-use same RoBuf a second time without copying
    let res2 ← cXor.runWithRo 0 #[ro] #[{ zeros := 5000 }]
      #[.roPtr 0, .roLen 0, .ptr 0, .imm key.toUInt64]
    assertTrue "robuf reuse sum" (res2.rc == expectSum)
    assertTrue "robuf activeReaders == 0 after reuse" ((← ro.activeReaders) == 0)
    -- Early-return path (`bufs.isEmpty`) must also release all acquired pins
    let resEmpty ← cAdd.runWithRo 0 #[ro] #[] #[.roLen 0, .imm 7]
    assertTrue "robuf empty-bufs early return rc" (resEmpty.rc == 5007)
    assertTrue "robuf activeReaders == 0 after empty-bufs runWithRo" ((← ro.activeReaders) == 0)
    -- Error/throw paths after acquiring pins must release every pin in `finally`
    expectIOError "robuf_mid_arg_bad_ro" "bad robuf index"
      (cAdd.runWithRo 0 #[ro] #[] #[.roLen 0, .roPtr 99])
    assertTrue "robuf activeReaders == 0 after mid-arg bad robuf" ((← ro.activeReaders) == 0)
    expectIOError "robuf_mid_arg_bad_buf" "bad buffer index"
      (cAdd.runWithRo 0 #[ro] #[] #[.roLen 0, .ptr 0])
    assertTrue "robuf activeReaders == 0 after mid-arg bad buf" ((← ro.activeReaders) == 0)
    expectIOError "robuf_empty_bufs_bad_read" "read out of bounds"
      (cAdd.runWithRo 0 #[ro] #[] #[.roLen 0] #[(0, 0, 1)])
    assertTrue "robuf activeReaders == 0 after empty-bufs bad read" ((← ro.activeReaders) == 0)
    expectIOError "robuf_post_call_bad_read" "read out of bounds"
      (cXor.runWithRo 0 #[ro] #[{ zeros := 5000 }]
        #[.roPtr 0, .roLen 0, .ptr 0, .imm 1] #[(0, 4990, 20)])
    assertTrue "robuf activeReaders == 0 after post-call bad read" ((← ro.activeReaders) == 0)
  -- Explicit free after `Code.runWithRo` (normal + early-exit + error): pin count must be 0 so
  -- `RoBuf.free` unmaps immediately, plus concurrent `free` idempotence and UAF rejection.
  let ro2 ← RoBuf.load (bytesOfList [1, 2, 3, 4])
  let r2Ok ← cXor.runWithRo 0 #[ro2] #[{ zeros := 4 }]
    #[.roPtr 0, .roLen 0, .ptr 0, .imm 0x11] #[(0, 0, 4)]
  assertTrue "ro2 xor rc" (r2Ok.rc == ((1 ^^^ 0x11) + (2 ^^^ 0x11) + (3 ^^^ 0x11) + (4 ^^^ 0x11)))
  let r2Early ← cAdd.runWithRo 0 #[ro2] #[] #[.roLen 0, .imm 1]
  assertTrue "ro2 empty-bufs rc == 5" (r2Early.rc == 5)
  expectIOError "ro2_err_release" "bad robuf index"
    (cAdd.runWithRo 0 #[ro2] #[] #[.roPtr 0, .roLen 0, .roPtr 5])
  assertTrue "ro2 activeReaders == 0 before free" ((← ro2.activeReaders) == 0)
  let tFree1 ← IO.asTask ro2.free
  let tFree2 ← IO.asTask ro2.free
  let _ ← IO.ofExcept tFree1.get
  let _ ← IO.ofExcept tFree2.get
  ro2.free
  assertTrue "ro2 activeReaders == 0 after free" ((← ro2.activeReaders) == 0)
  expectIOError "robuf_uaf_read" "freed" (ro2.read 0 1)
  expectIOError "robuf_uaf_call" "already freed"
    (cXor.runWithRo 0 #[ro2] #[{ zeros := 4 }] #[.roPtr 0, .roLen 0, .ptr 0, .imm 1])
  return (cAdd, cXor)

private def runOverheadBench (cAdd cXor : Code) : IO Unit := do
  -- 1. Zero-buffer direct call overhead
  let nDirect : Nat := 10000
  let t0 ← IO.monoNanosNow
  let mut acc : UInt64 := 0
  for i in [:nDirect] do
    let r ← cAdd.run 0 #[] #[.imm i.toUInt64, .imm 1, .imm 2, .imm 3, .imm 4, .imm 5]
    acc := acc + r.rc
  let t1 ← IO.monoNanosNow
  assertTrue "direct bench non-zero acc" (acc > 0)
  let nsDirect := (t1 - t0) / nDirect

  -- 2. Fresh-arena 2-buffer call (64 B in + 64 B out + readback)
  let nSmall : Nat := 2000
  let in64 := ByteArray.mk (Array.replicate 64 (0x33 : UInt8))
  let bufs64 : Array Buf := #[{ init := in64 }, { zeros := 64 }]
  let argsXor : Array Arg := #[.ptr 0, .len 0, .ptr 1, .imm 0x0f]
  let t2 ← IO.monoNanosNow
  let mut sum64 : UInt64 := 0
  for _ in [:nSmall] do
    let r ← cXor.run 0 bufs64 argsXor #[(1, 0, 64)]
    sum64 := sum64 + r.rc
  let t3 ← IO.monoNanosNow
  assertTrue "small arena bench exact sum" (sum64 == (nSmall * 64 * (0x33 ^^^ 0x0f)).toUInt64)
  let nsSmall := (t3 - t2) / nSmall

  -- 3. Fresh-arena 2-buffer call (64 KiB in + 64 KiB out + readback)
  let n64K : Nat := 200
  let sz64K : Nat := 65536
  let in64K := ByteArray.mk (Array.replicate sz64K (0x12 : UInt8))
  let bufs64K : Array Buf := #[{ init := in64K }, { zeros := sz64K }]
  let t4 ← IO.monoNanosNow
  let mut sum64K : UInt64 := 0
  for _ in [:n64K] do
    let r ← cXor.run 0 bufs64K argsXor #[(1, 0, sz64K)]
    sum64K := sum64K + r.rc
  let t5 ← IO.monoNanosNow
  assertTrue "64KiB arena bench exact sum" (sum64K == (n64K * sz64K * (0x12 ^^^ 0x0f)).toUInt64)
  let ns64K := (t5 - t4) / n64K

  -- 4. Zero-mmap RoBuf + WorkBuf 64 KiB call (no per-call mmap/munmap/copy)
  let nsRoWork64K ← RoBuf.withLoaded in64K fun ro64K =>
    WorkBuf.withAlloc sz64K fun w64K => do
      let argsRoWork : Array WorkArg := #[.roPtr 0, .roLen 0, .workPtr 0, .imm 0x0f]
      let t6 ← IO.monoNanosNow
      let mut sumRW : UInt64 := 0
      for _ in [:n64K] do
        let r ← cXor.runWithRoAndWork 0 #[ro64K] #[w64K] #[] argsRoWork
        sumRW := sumRW + r.rc
      let t7 ← IO.monoNanosNow
      assertTrue "64KiB ro+work bench exact sum"
        (sumRW == (n64K * sz64K * (0x12 ^^^ 0x0f)).toUInt64)
      return (t7 - t6) / n64K

  IO.println (s!"[bench] direct 0-buf ({nDirect}x): {nsDirect} ns/call ({fmtUs nsDirect}) | " ++
    s!"arena 64B ({nSmall}x): {fmtUs nsSmall}/call | " ++
    s!"arena 64KiB ({n64K}x): {fmtUs ns64K}/call | " ++
    s!"ro+work 64KiB ({n64K}x): {fmtUs nsRoWork64K}/call")

/-- Verify `Code.load` returns a clean `IO.userError` when W^X denies `mprotect(RX)`. -/
def runWxDenyCheck : IO Unit := do
  let some arch := hostArch?
    | throw (IO.userError s!"unsupported host target: {System.Platform.target}")
  expectIOError "wx_deny_load" "mprotect(RX) denied" (Code.load arch (add6Bytes arch))
  IO.println "[wx-deny-check] Code.load returned clean IO.userError under W^X denial: PASS"

/-- Run all portable and native execution tests plus overhead benchmarks. -/
def runAll : IO Unit := do
  testPortableUnits
  Test.VerifiedKernelTest.runAll
  if System.Platform.isOSX then
    expectIOError "macos_unsupported" "macOS host is currently unsupported"
      (Code.load .aarch64 (add6Bytes .aarch64))
    IO.println "[NativeTest] macOS unsupported guard + portable unit tests: PASS"
    return
  let some arch := hostArch?
    | throw (IO.userError s!"unsupported host target: {System.Platform.target}")
  reportHostPageSize
  let (cAdd, cXor) ← testKernelsAndLayout arch
  testLoadAndCallErrors arch cAdd
  Test.WorkBufTest.runAll
  runOverheadBench cAdd cXor
  IO.println s!"[NativeTest] arch={repr arch}: ALL PASSED"

end Test.NativeTest

def main (args : List String) : IO Unit := do
  if args.contains "--wx-deny-check" then
    Test.NativeTest.runWxDenyCheck
  else
    Test.NativeTest.runAll

end
