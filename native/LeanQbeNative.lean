module

/-!
# Minimal Portable Zero-Dependency Native Execution Boundary (`LeanQbeNative` / `LeanQbe.Native`)

The entire trusted native execution surface for LeanQbe:
- **Imports `Init` only** (zero LeanQbe imports), compiled with `precompileModules = true`.
- **7 `private` `@[extern c inline]` primitives** (`<= 40` lines of C total, zero `%:` digraphs,
  zero reference-count manipulation): `sysMmap`, `sysMprotect`, `sysMunmap`, `poke`, `peek`,
  `flushICache`, and `call6`.
- **Zero Lean objects handed to machine code:** inputs are copied into a fresh, zero-filled,
  page-aligned private arena and outputs are copied back out before `munmap`.
- **Portability & macOS policy:** Linux x86-64 and AArch64 are supported out of the box with zero
  Linux-only `/proc` or ELF assumptions. macOS is currently declared unsupported (returns a clean
  `IO.userError`) until hardware CI is available, while preserving the `MAP_JIT` and weak
  `pthread_jit_write_protect_np` hook inside `Code.load` with zero design blockers.
- **W^X-denied hosts:** `Code.load` unmaps cleanly and returns a clean `IO.userError`.
- **No `import all LeanQbeNative`:** enforced repository-wide so raw primitives stay `private`.
-/

set_option autoImplicit false

namespace LeanQbe.Native

/-! ## 1. Seven Private C Primitives -/

/-- Anonymous private mapping; returns `0` on failure. -/
@[extern c inline "({ extern void *mmap(void*, size_t, int, int, int, long);
  void *p = mmap((void*)0, #1, (int)#2, (int)#3, -1, 0);
  lean_io_result_mk_ok(lean_box_usize(p == (void*)-1 ? 0 : (size_t)p)); })"]
private opaque sysMmap (len : USize) (prot flags : UInt32) : IO USize

/-- Change memory protection on `[addr, addr + len)`; returns `true` on success. -/
@[extern c inline "({ extern int mprotect(void*, size_t, int);
  lean_io_result_mk_ok(lean_box(mprotect((void*)#1, #2, (int)#3) == 0)); })"]
private opaque sysMprotect (addr len : USize) (prot : UInt32) : IO Bool

/-- Unmap `[addr, addr + len)`. -/
@[extern c inline "({ extern int munmap(void*, size_t); munmap((void*)#1, #2);
  lean_io_result_mk_ok(lean_box(0)); })"]
private opaque sysMunmap (addr len : USize) : IO Unit

/-- Copy `src` to `addr`. When `jit ≠ 0`, brackets the copy with Apple's per-thread
JIT write toggle (weak symbol: null on Linux). -/
@[extern c inline "({ extern void *memcpy(void*, const void*, size_t);
  extern void pthread_jit_write_protect_np(int) __attribute__((weak));
  size_t sz = lean_sarray_size(#2);
  if (#3 && pthread_jit_write_protect_np) pthread_jit_write_protect_np(0);
  if (sz) memcpy((void*)#1, lean_sarray_cptr(#2), sz);
  if (#3 && pthread_jit_write_protect_np) pthread_jit_write_protect_np(1);
  lean_io_result_mk_ok(lean_box(0)); })"]
private opaque poke (addr : USize) (src : @& ByteArray) (jit : UInt8) : IO Unit

/-- Fresh `ByteArray` copy of `[addr, addr + len)`. -/
@[extern c inline "({ extern void *memcpy(void*, const void*, size_t);
  lean_object *r = lean_alloc_sarray(1, #2, #2);
  if (#2) memcpy(lean_sarray_cptr(r), (const void*)#1, #2);
  lean_io_result_mk_ok(r); })"]
private opaque peek (addr len : USize) : IO ByteArray

/-- Flush instruction cache for `[addr, addr + len)`. -/
@[extern c inline "({ __builtin___clear_cache((char*)#1, (char*)#1 + #2);
  lean_io_result_mk_ok(lean_box(0)); })"]
private opaque flushICache (addr len : USize) : IO Unit

/-- The only indirect call: `fn(a0..a5)` under the platform C ABI. -/
@[extern c inline "lean_io_result_mk_ok(lean_box_uint64(
  ((uint64_t (*)(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t))#1)(
    #2, #3, #4, #5, #6, #7)))"]
private opaque call6 (fn : USize) (a0 a1 a2 a3 a4 a5 : UInt64) : IO UInt64

/-! ## 2. Loading -/

public section

/-- Supported target CPU architectures for position-independent native code blobs. -/
inductive Arch where
  | x86_64
  | aarch64
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Host CPU architecture parsed from `System.Platform.target`. -/
def hostArch? : Option Arch :=
  let t := System.Platform.target
  if t.startsWith "x86_64" then some .x86_64
  else if t.startsWith "aarch64_be" then none
  else if t.startsWith "aarch64" || t.startsWith "arm64" then some .aarch64
  else none

private def anonFlags : UInt32 :=
  if System.Platform.isOSX then 0x1002 else 0x22

private def fail {α : Type} (msg : String) : IO α :=
  throw (IO.userError s!"native: {msg}")

/-- Executable, immutable copy of a position-independent code blob.
Never unmapped once constructed, so code pointers cannot dangle.
The constructor is `private`: a `Code` exists only if `Code.load` succeeded. -/
structure Code where
  private mk ::
  base : USize
  size : USize

/-- Map raw position-independent `text` bytes into W^X read-execute memory (O2/O3).
Returns a clean `IO.userError` (and unmaps cleanly) on unsupported hosts, arch mismatch,
empty/oversized image, W^X `mprotect(RX)` denial, address-range failure, or readback mismatch. -/
def Code.load (arch : Arch) (text : ByteArray) : IO Code := do
  if System.Platform.isOSX then
    fail "macOS host is currently unsupported (MAP_JIT path reserved pending hardware CI)"
  if System.Platform.isWindows then
    fail "Windows host is unsupported"
  unless hostArch? == some arch do
    fail "image architecture does not match host architecture"
  if text.isEmpty || text.size ≥ 2 ^ 40 then
    fail "empty or oversized code image"
  let n := text.size.toUSize
  let jit := System.Platform.isOSX && arch == .aarch64
  let flags := if jit then anonFlags ||| 0x800 else anonFlags
  let base ← sysMmap n (if jit then 7 else 3) flags
  if base == 0 then fail "mmap failed"
  if base.toNat + text.size ≥ 2 ^ 63 then
    sysMunmap base n
    fail "code address range exceeds 2^63"
  poke base text (if jit then 1 else 0)
  unless jit do
    unless ← sysMprotect base n 5 do
      sysMunmap base n
      fail "mprotect(RX) denied (W^X policy)"
  flushICache base n
  unless (← peek base n) == text do
    sysMunmap base n
    fail "readback mismatch"
  return ⟨base, n⟩

/-! ## 3. Calling -/

/-- One register argument (`a0..a5`). Buffers are indexed by position in `bufs`. -/
inductive Arg where
  | imm (v : UInt64)
  | ptr (buf : Nat)
  | len (buf : Nat)
  deriving Repr, BEq, DecidableEq, Inhabited

/-- A private zero-filled arena buffer: `init` bytes followed by `zeros` zero bytes. -/
structure Buf where
  init : ByteArray := .empty
  zeros : Nat := 0
  deriving Inhabited

/-- Total logical byte size of `b`. -/
def Buf.size (b : Buf) : Nat := b.init.size + b.zeros

/-- Scoped call result handed to the continuation of `Code.call`:
return register `rc` and bounds- and lifetime-checked `read`. -/
private structure Result where
  rc : UInt64
  read : (buf off len : Nat) → IO ByteArray

/-- Pure value returned by `Code.run` after the call arena has been unmapped. -/
structure RunResult where
  rc : UInt64
  outputs : Array ByteArray
  deriving Inhabited

/-- Call `c` at byte offset `entry` with at most six arguments. Buffers live in one fresh,
zero-filled, page-aligned private mapping that exists only for this call. `Result.read` is
guarded against use after the arena is unmapped. -/
private def Code.call {α : Type} (c : Code) (entry : Nat) (bufs : Array Buf) (args : Array Arg)
    (k : Result → IO α) : IO α := do
  unless entry < c.size.toNat && args.size ≤ 6 do
    fail "bad entry offset or more than 6 arguments"
  for x in args do
    match x with
    | .imm _ => pure ()
    | .ptr i | .len i =>
      unless i < bufs.size do fail "bad buffer index"
  if bufs.isEmpty then
    let g (i : Nat) : UInt64 :=
      match args[i]? with | some (.imm v) => v | _ => 0
    let rc ← call6 (c.base + entry.toUSize) (g 0) (g 1) (g 2) (g 3) (g 4) (g 5)
    return ← k { rc, read := fun _ _ _ => fail "read out of bounds" }
  let mut offs : Array Nat := Array.mkEmpty bufs.size
  let mut total := 0
  for b in bufs do
    offs := offs.push total
    total := total + (b.size / 4096 + 1) * 4096
  unless 0 < total && total < 2 ^ 40 do fail "arena size"
  let base ← sysMmap total.toUSize 3 anonFlags
  if base == 0 then fail "arena mmap failed"
  if base.toNat + total ≥ 2 ^ 63 then
    sysMunmap base total.toUSize
    fail "arena address range exceeds 2^63"
  let alive ← IO.mkRef true
  try
    let addr (i : Nat) : Nat := if h : i < offs.size then base.toNat + offs[i] else 0
    for i in [:bufs.size] do
      if !bufs[i]!.init.isEmpty then
        poke (addr i).toUSize bufs[i]!.init 0
    let mut a : Array UInt64 := Array.mkEmpty args.size
    for x in args do
      match x with
      | .imm v => a := a.push v
      | .ptr i => a := a.push (addr i).toUInt64
      | .len i => a := a.push bufs[i]!.size.toUInt64
    let g (i : Nat) : UInt64 := a.getD i 0
    let rc ← call6 (c.base + entry.toUSize) (g 0) (g 1) (g 2) (g 3) (g 4) (g 5)
    k {
      rc
      read := fun i off len => do
        unless ← alive.get do fail "read after call arena unmapped"
        unless i < bufs.size && off + len ≤ bufs[i]!.size do fail "read out of bounds"
        if len == 0 then return ByteArray.empty
        peek (addr i + off).toUSize len.toUSize
    }
  finally
    alive.set false
    sysMunmap base total.toUSize

/-- Execute `c` at byte offset `entry` with at most six arguments. Buffers live in one fresh,
zero-filled, page-aligned private mapping that exists only for this call; requested
`(bufIdx, offset, len)` slices are copied out into `RunResult.outputs` before `munmap`. -/
def Code.run (c : Code) (entry : Nat) (bufs : Array Buf) (args : Array Arg)
    (reads : Array (Nat × Nat × Nat) := #[]) : IO RunResult :=
  c.call entry bufs args fun res => do
    let mut outs := Array.mkEmpty reads.size
    for (i, off, len) in reads do
      outs := outs.push (← res.read i off len)
    return { rc := res.rc, outputs := outs }

/-! ## 4. Immutable Zero-Copy Read-Only Buffers (`RoBuf`) -/

/-- Immutable, page-aligned, `PROT_READ`-only mapping of a `ByteArray` shared zero-copy across
calls and worker tasks. Constructor is `private`: a `RoBuf` exists only if `RoBuf.load` succeeded.
State `(alive, activeReaders)` is updated atomically via `IO.Ref.modifyGet` so concurrent `free`
calls cannot double-`munmap` and defer `munmap` until the last active reader/call exits. -/
structure RoBuf where
  private mk ::
  private base : USize
  private len : USize
  private state : IO.Ref (Bool × Nat)

/-- Logical byte length of `b`. -/
def RoBuf.size (b : RoBuf) : Nat := b.len.toNat

/-- Number of currently pinned active `RoBuf.read` / `Code.runWithRo` calls on `b`. -/
def RoBuf.activeReaders (b : RoBuf) : IO Nat := do
  let (_, readers) ← b.state.get
  return readers

/-- Atomically pin `b` for an active reader or native call; returns `false` if already freed. -/
private def RoBuf.acquire (b : RoBuf) : IO Bool :=
  b.state.modifyGet fun (alive, readers) =>
    if alive then (true, (true, readers + 1)) else (false, (false, readers))

/-- Release a pin acquired via `RoBuf.acquire`, unmapping if `free` was deferred until now. -/
private def RoBuf.release (b : RoBuf) : IO Unit := do
  let shouldUnmap ← b.state.modifyGet fun (alive, readers) =>
    let readers' := readers - 1
    (!alive && readers' == 0, (alive, readers'))
  if shouldUnmap then
    sysMunmap b.base b.len

/-- Map `src` bytes into an immutable `PROT_READ` anonymous private mapping.
Verifies full readback before returning; unmaps cleanly on any error. -/
def RoBuf.load (src : ByteArray) : IO RoBuf := do
  if System.Platform.isWindows then
    fail "Windows host is unsupported"
  unless hostArch?.isSome do
    fail "unsupported host architecture"
  if src.isEmpty || src.size ≥ 2 ^ 40 then
    fail "empty or oversized read-only buffer"
  let n := src.size.toUSize
  let base ← sysMmap n 3 anonFlags
  if base == 0 then fail "robuf mmap failed"
  if base.toNat + src.size ≥ 2 ^ 63 then
    sysMunmap base n
    fail "robuf address range exceeds 2^63"
  poke base src 0
  unless ← sysMprotect base n 1 do
    sysMunmap base n
    fail "mprotect(R) denied"
  unless (← peek base n) == src do
    sysMunmap base n
    fail "robuf readback mismatch"
  let state ← IO.mkRef (true, 0)
  return ⟨base, n, state⟩

/-- Unmap `b`. Idempotent and concurrency-safe: transitions `alive := false` atomically, cannot
double-`munmap`, and defers `munmap` until the last active `RoBuf.read` / `Code.runWithRo` exits. -/
def RoBuf.free (b : RoBuf) : IO Unit := do
  let shouldUnmap ← b.state.modifyGet fun (alive, readers) =>
    if alive then (readers == 0, (false, readers)) else (false, (false, readers))
  if shouldUnmap then
    sysMunmap b.base b.len

/-- Scoped RAII helper: maps `src` into a `RoBuf`, runs `k`, and unmaps in `finally`. -/
def RoBuf.withLoaded {α : Type} (src : ByteArray) (k : RoBuf → IO α) : IO α := do
  let b ← RoBuf.load src
  try k b finally b.free

/-- Bounds- and lifetime-checked readback of `[off, off + len)` from `b`. -/
def RoBuf.read (b : RoBuf) (off len : Nat) : IO ByteArray := do
  unless ← b.acquire do fail "read after robuf freed"
  try
    unless off + len ≤ b.len.toNat do fail "robuf read out of bounds"
    if len == 0 then return ByteArray.empty
    peek (b.base + off.toUSize) len.toUSize
  finally
    b.release

/-- Register argument (`a0..a5`) for `Code.runWithRo`, supporting both per-call mutable `Buf`s
and pre-mapped zero-copy immutable `RoBuf`s. -/
inductive RoArg where
  | imm (v : UInt64)
  | ptr (buf : Nat)
  | len (buf : Nat)
  | roPtr (ro : Nat)
  | roLen (ro : Nat)
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Execute `c` at `entry` with zero-copy `PROT_READ` buffers `roBufs` plus per-call mutable
scratch buffers `bufs`. Referenced `roBufs` are pinned across the call and released in `finally`. -/
def Code.runWithRo (c : Code) (entry : Nat) (roBufs : Array RoBuf) (bufs : Array Buf)
    (args : Array RoArg) (reads : Array (Nat × Nat × Nat) := #[]) : IO RunResult := do
  unless entry < c.size.toNat && args.size ≤ 6 do
    fail "bad entry offset or more than 6 arguments"
  let pinnedRef ← IO.mkRef (Array.mkEmpty args.size : Array RoBuf)
  try
    for x in args do
      match x with
      | .imm _ => pure ()
      | .ptr i | .len i =>
        unless i < bufs.size do fail "bad buffer index"
      | .roPtr i | .roLen i =>
        if h : i < roBufs.size then
          let b := roBufs[i]
          unless ← b.acquire do fail "robuf already freed"
          pinnedRef.modify (·.push b)
        else
          fail "bad robuf index"
    if bufs.isEmpty then
      unless reads.isEmpty do fail "read out of bounds"
      let mut a : Array UInt64 := Array.mkEmpty args.size
      for x in args do
        match x with
        | .imm v => a := a.push v
        | .roPtr i => a := a.push (if h : i < roBufs.size then roBufs[i].base.toUInt64 else 0)
        | .roLen i => a := a.push (if h : i < roBufs.size then roBufs[i].len.toUInt64 else 0)
        | .ptr _ | .len _ => a := a.push 0
      let g (i : Nat) : UInt64 := a.getD i 0
      let rc ← call6 (c.base + entry.toUSize) (g 0) (g 1) (g 2) (g 3) (g 4) (g 5)
      return { rc, outputs := #[] }
    let mut offs : Array Nat := Array.mkEmpty bufs.size
    let mut total := 0
    for b in bufs do
      offs := offs.push total
      total := total + (b.size / 4096 + 1) * 4096
    unless 0 < total && total < 2 ^ 40 do fail "arena size"
    let base ← sysMmap total.toUSize 3 anonFlags
    if base == 0 then fail "arena mmap failed"
    if base.toNat + total ≥ 2 ^ 63 then
      sysMunmap base total.toUSize
      fail "arena address range exceeds 2^63"
    try
      let addr (i : Nat) : Nat := if h : i < offs.size then base.toNat + offs[i] else 0
      for i in [:bufs.size] do
        if !bufs[i]!.init.isEmpty then
          poke (addr i).toUSize bufs[i]!.init 0
      let mut a : Array UInt64 := Array.mkEmpty args.size
      for x in args do
        match x with
        | .imm v => a := a.push v
        | .ptr i => a := a.push (addr i).toUInt64
        | .len i => a := a.push bufs[i]!.size.toUInt64
        | .roPtr i => a := a.push (if h : i < roBufs.size then roBufs[i].base.toUInt64 else 0)
        | .roLen i => a := a.push (if h : i < roBufs.size then roBufs[i].len.toUInt64 else 0)
      let g (i : Nat) : UInt64 := a.getD i 0
      let rc ← call6 (c.base + entry.toUSize) (g 0) (g 1) (g 2) (g 3) (g 4) (g 5)
      let mut outs := Array.mkEmpty reads.size
      for (i, off, len) in reads do
        unless i < bufs.size && off + len ≤ bufs[i]!.size do fail "read out of bounds"
        let chunk ← if len == 0 then pure ByteArray.empty
          else peek (addr i + off).toUSize len.toUSize
        outs := outs.push chunk
      return { rc, outputs := outs }
    finally
      sysMunmap base total.toUSize
  finally
    for b in ← pinnedRef.get do
      b.release

/-! ## 5. Reusable Mutable Buffers (`WorkBuf`) -/

/-- Reusable, page-aligned, `PROT_READ | PROT_WRITE` mapping for zero-`mmap` repeated native calls.
Constructor is `private`: a `WorkBuf` exists only if `WorkBuf.alloc` succeeded.
State `(alive, busy)` is updated atomically via `IO.Ref.modifyGet` to enforce an exclusive lease:
concurrent or aliased uses are rejected cleanly, and `free` defers `munmap` until an active lease
exits without double-unmapping. -/
structure WorkBuf where
  private mk ::
  private base : USize
  private len : USize
  private state : IO.Ref (Bool × Bool)

/-- Logical byte length of `b`. -/
def WorkBuf.size (b : WorkBuf) : Nat := b.len.toNat

/-- Whether `b` is currently leased by an active `WorkBuf.read`, `WorkBuf.write`, or native call. -/
def WorkBuf.isBusy (b : WorkBuf) : IO Bool := do
  let (_, busy) ← b.state.get
  return busy

/-- Atomically acquire the exclusive lease on `b`; returns an error reason if freed or busy. -/
private def WorkBuf.acquire (b : WorkBuf) : IO (Option String) :=
  b.state.modifyGet fun (alive, busy) =>
    if !alive then (some "workbuf already freed", (false, busy))
    else if busy then (some "workbuf already busy (aliased or concurrent use)", (true, true))
    else (none, (true, true))

/-- Release the exclusive lease acquired via `WorkBuf.acquire`, unmapping if `free` was deferred. -/
private def WorkBuf.release (b : WorkBuf) : IO Unit := do
  let shouldUnmap ← b.state.modifyGet fun (alive, busy) =>
    if busy then (!alive, (alive, false)) else (false, (alive, false))
  if shouldUnmap then
    sysMunmap b.base b.len

/-- Allocate a zero-filled `PROT_READ | PROT_WRITE` page-aligned anonymous private buffer of `size`
bytes (`0 < size < 2^40`). Unmaps cleanly on any error. -/
def WorkBuf.alloc (size : Nat) : IO WorkBuf := do
  if System.Platform.isWindows then
    fail "Windows host is unsupported"
  unless hostArch?.isSome do
    fail "unsupported host architecture"
  if size == 0 || size ≥ 2 ^ 40 then
    fail "empty or oversized work buffer"
  let n := size.toUSize
  let base ← sysMmap n 3 anonFlags
  if base == 0 then fail "workbuf mmap failed"
  if base.toNat + size ≥ 2 ^ 63 then
    sysMunmap base n
    fail "workbuf address range exceeds 2^63"
  let state ← IO.mkRef (true, false)
  return ⟨base, n, state⟩

/-- Allocate a `WorkBuf` of `init.size + extraZeros` bytes initialized with `init` followed by
zero bytes. -/
def WorkBuf.load (init : ByteArray) (extraZeros : Nat := 0) : IO WorkBuf := do
  let b ← WorkBuf.alloc (init.size + extraZeros)
  if !init.isEmpty then
    poke b.base init 0
  return b

/-- Unmap `b`. Idempotent and concurrency-safe: transitions `alive := false` atomically, cannot
double-`munmap`, and defers `munmap` until any active lease exits. -/
def WorkBuf.free (b : WorkBuf) : IO Unit := do
  let shouldUnmap ← b.state.modifyGet fun (alive, busy) =>
    if alive then (!busy, (false, busy)) else (false, (false, busy))
  if shouldUnmap then
    sysMunmap b.base b.len

/-- Scoped RAII helper: allocates a zero-filled `WorkBuf` of `size` bytes, runs `k`, and unmaps
in `finally`. -/
def WorkBuf.withAlloc {α : Type} (size : Nat) (k : WorkBuf → IO α) : IO α := do
  let b ← WorkBuf.alloc size
  try k b finally b.free

/-- Scoped RAII helper: allocates and initializes a `WorkBuf`, runs `k`, and unmaps in `finally`. -/
def WorkBuf.withLoaded {α : Type} (init : ByteArray) (extraZeros : Nat := 0)
    (k : WorkBuf → IO α) : IO α := do
  let b ← WorkBuf.load init extraZeros
  try k b finally b.free

/-- Bounds-, lifetime-, and exclusive-lease-checked write of `src` at `[off, off + src.size)`. -/
def WorkBuf.write (b : WorkBuf) (off : Nat) (src : ByteArray) : IO Unit := do
  if let some err ← b.acquire then fail err
  try
    unless off + src.size ≤ b.len.toNat do fail "workbuf write out of bounds"
    if !src.isEmpty then
      poke (b.base + off.toUSize) src 0
  finally
    b.release

/-- Bounds-, lifetime-, and exclusive-lease-checked readback of `[off, off + len)` from `b`. -/
def WorkBuf.read (b : WorkBuf) (off len : Nat) : IO ByteArray := do
  if let some err ← b.acquire then fail err
  try
    unless off + len ≤ b.len.toNat do fail "workbuf read out of bounds"
    if len == 0 then return ByteArray.empty
    peek (b.base + off.toUSize) len.toUSize
  finally
    b.release

/-- Register argument (`a0..a5`) for `Code.runWithRoAndWork`, supporting per-call mutable `Buf`s,
pre-mapped immutable `RoBuf`s, and reusable mutable `WorkBuf`s. -/
inductive WorkArg where
  | imm (v : UInt64)
  | ptr (buf : Nat)
  | len (buf : Nat)
  | roPtr (ro : Nat)
  | roLen (ro : Nat)
  | workPtr (w : Nat)
  | workLen (w : Nat)
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Execute `c` at `entry` with zero-copy `PROT_READ` buffers `roBufs`, reusable exclusive-lease
`PROT_READ | PROT_WRITE` buffers `workBufs`, and optional per-call scratch buffers `bufs`.
When `bufs.isEmpty`, performs zero `sysMmap` and zero `sysMunmap` calls.
Each referenced `roBufs[i]` is pinned and each referenced `workBufs[i]` index is exclusively leased
once across the call (so `.workPtr i` + `.workLen i` works, while aliasing the same `WorkBuf` at
two distinct indices fails cleanly); all acquired leases and pins are released in `finally`. -/
def Code.runWithRoAndWork (c : Code) (entry : Nat) (roBufs : Array RoBuf)
    (workBufs : Array WorkBuf) (bufs : Array Buf := #[]) (args : Array WorkArg)
    (reads : Array (Nat × Nat × Nat) := #[]) : IO RunResult := do
  unless entry < c.size.toNat && args.size ≤ 6 do
    fail "bad entry offset or more than 6 arguments"
  let pinnedRoRef ← IO.mkRef (Array.mkEmpty args.size : Array RoBuf)
  let pinnedWorkRef ← IO.mkRef (Array.mkEmpty args.size : Array WorkBuf)
  try
    let mut seenRo : Array Nat := Array.mkEmpty args.size
    let mut seenWork : Array Nat := Array.mkEmpty args.size
    let mut seenWorkPtr : Array Nat := Array.mkEmpty args.size
    for x in args do
      match x with
      | .imm _ => pure ()
      | .ptr i | .len i =>
        unless i < bufs.size do fail "bad buffer index"
      | .roPtr i | .roLen i =>
        if h : i < roBufs.size then
          unless seenRo.contains i do
            let b := roBufs[i]
            unless ← b.acquire do fail "robuf already freed"
            pinnedRoRef.modify (·.push b)
            seenRo := seenRo.push i
        else
          fail "bad robuf index"
      | .workPtr i =>
        if h : i < workBufs.size then
          if seenWorkPtr.contains i then
            fail "workbuf already busy (aliased or concurrent use)"
          seenWorkPtr := seenWorkPtr.push i
          unless seenWork.contains i do
            let w := workBufs[i]
            if let some err ← w.acquire then fail err
            pinnedWorkRef.modify (·.push w)
            seenWork := seenWork.push i
        else
          fail "bad workbuf index"
      | .workLen i =>
        if h : i < workBufs.size then
          unless seenWork.contains i do
            let w := workBufs[i]
            if let some err ← w.acquire then fail err
            pinnedWorkRef.modify (·.push w)
            seenWork := seenWork.push i
        else
          fail "bad workbuf index"
    if bufs.isEmpty then
      unless reads.isEmpty do fail "read out of bounds"
      let mut a : Array UInt64 := Array.mkEmpty args.size
      for x in args do
        match x with
        | .imm v => a := a.push v
        | .roPtr i => a := a.push (if h : i < roBufs.size then roBufs[i].base.toUInt64 else 0)
        | .roLen i => a := a.push (if h : i < roBufs.size then roBufs[i].len.toUInt64 else 0)
        | .workPtr i =>
          a := a.push (if h : i < workBufs.size then workBufs[i].base.toUInt64 else 0)
        | .workLen i =>
          a := a.push (if h : i < workBufs.size then workBufs[i].len.toUInt64 else 0)
        | .ptr _ | .len _ => a := a.push 0
      let g (i : Nat) : UInt64 := a.getD i 0
      let rc ← call6 (c.base + entry.toUSize) (g 0) (g 1) (g 2) (g 3) (g 4) (g 5)
      return { rc, outputs := #[] }
    let mut offs : Array Nat := Array.mkEmpty bufs.size
    let mut total := 0
    for b in bufs do
      offs := offs.push total
      total := total + (b.size / 4096 + 1) * 4096
    unless 0 < total && total < 2 ^ 40 do fail "arena size"
    let base ← sysMmap total.toUSize 3 anonFlags
    if base == 0 then fail "arena mmap failed"
    if base.toNat + total ≥ 2 ^ 63 then
      sysMunmap base total.toUSize
      fail "arena address range exceeds 2^63"
    try
      let addr (i : Nat) : Nat := if h : i < offs.size then base.toNat + offs[i] else 0
      for i in [:bufs.size] do
        if !bufs[i]!.init.isEmpty then
          poke (addr i).toUSize bufs[i]!.init 0
      let mut a : Array UInt64 := Array.mkEmpty args.size
      for x in args do
        match x with
        | .imm v => a := a.push v
        | .ptr i => a := a.push (addr i).toUInt64
        | .len i => a := a.push bufs[i]!.size.toUInt64
        | .roPtr i => a := a.push (if h : i < roBufs.size then roBufs[i].base.toUInt64 else 0)
        | .roLen i => a := a.push (if h : i < roBufs.size then roBufs[i].len.toUInt64 else 0)
        | .workPtr i =>
          a := a.push (if h : i < workBufs.size then workBufs[i].base.toUInt64 else 0)
        | .workLen i =>
          a := a.push (if h : i < workBufs.size then workBufs[i].len.toUInt64 else 0)
      let g (i : Nat) : UInt64 := a.getD i 0
      let rc ← call6 (c.base + entry.toUSize) (g 0) (g 1) (g 2) (g 3) (g 4) (g 5)
      let mut outs := Array.mkEmpty reads.size
      for (i, off, len) in reads do
        unless i < bufs.size && off + len ≤ bufs[i]!.size do fail "read out of bounds"
        let chunk ← if len == 0 then pure ByteArray.empty
          else peek (addr i + off).toUSize len.toUSize
        outs := outs.push chunk
      return { rc, outputs := outs }
    finally
      sysMunmap base total.toUSize
  finally
    for w in ← pinnedWorkRef.get do
      w.release
    for b in ← pinnedRoRef.get do
      b.release

end

end LeanQbe.Native
