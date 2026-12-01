module

public import BvDecideQbe.JitRaw
public import LeanQbe.T.Asm.JitImage
public import LeanQbe.T.Asm.Elf64Read

/-!
# Validated Cached-RX `JitImage` Runtime (`BvDecideQbe.JitRuntime`)

High-level validated wrapper around the precompiled header-free primitives in
`BvDecideQbe.JitRaw` connecting `LeanQbe.T.Asm.JitImage` / `Elf64Read` to in-process W^X
execution:
- Verifies host architecture (`hostArch`), `img.verifyDigest`, `JitImage.checkEntries`,
  non-empty `.text`, and strict in-bounds entry offsets before mapping executable memory.
- Provides `JitExecHandle` (private constructor, explicit `free` / `withJitImage` bracket,
  use-after-free protection), pre-resolved `JitEntryPoint`, and bounded process-lifetime
  RX caching (`loadJitImageCached`, `resolveCachedEntry`, `jitCacheStats`, `clearJitCache`).
- Safe typed `ByteArray` call methods (`call1Buf`, `call5Bytes`, `call5BytesAligned`,
  `call6Bytes`) backed by `BvDecideQbe.JitRaw`'s CoW-exclusive, alias-isolated stubs.
-/

set_option autoImplicit false

public section

namespace BvDecideQbe.JitRuntime

open LeanQbe.T.Asm
open BvDecideQbe.JitRaw

/-! ## 1. Host Configuration & Re-exported Buffer Helpers -/

/-- Host CPU architecture for verifying `JitImage.arch`, derived from compiled C host macros. -/
def hostArch : JitArch :=
  if isHostAArch64 then .aarch64 else .x86_64

/-- Compiled host architecture (`none` if compiled for an unsupported CPU architecture). -/
def compiledHostArch? : Option JitArch :=
  match compiledHostArchTag () with
  | 1 => some .x86_64
  | 2 => some .aarch64
  | _ => none

/-- Re-export of `JitRaw.allocWorkBuf` (uninitialized scratch `ByteArray`). -/
abbrev allocWorkBuf := JitRaw.allocWorkBuf

/-- Re-export of `JitRaw.byteArrayPtr` (underlying pointer address for exclusivity checks). -/
abbrev byteArrayPtr := JitRaw.byteArrayPtr

/-- Re-export of `JitRaw.isSupportedHost`. -/
abbrev isSupportedHost := JitRaw.isSupportedHost

/-- Re-export of `JitRaw.maxJitCacheEntries`. -/
abbrev maxJitCacheEntries := JitRaw.maxJitCacheEntries

/-! ## 2. Validated `JitExecHandle`, `PinnedCode` & Pre-Resolved `JitEntryPoint` -/

/-- Validated handle to a mapped W^X executable `JitImage`.
Constructor is `private` so handles can only be produced by `loadJitImage*`. -/
structure JitExecHandle where
  private mk ::
  base : USize
  len : USize
  image : JitImage
  cached : Bool
  private freedRef : IO.Ref Bool

/-- Process-lifetime pinned RX mapping that is never unmapped (not stored in the clearable RX
cache). Safe backing for pure deterministic Buffer ABI B fixed-limb kernels. -/
structure PinnedCode where
  private mk ::
  base : USize
  len : USize
  image : JitImage

/-- Pre-resolved executable entry point inside a `JitExecHandle` for zero-lookup hot calls. -/
structure JitEntryPoint where
  private mk ::
  handle : JitExecHandle
  sym : String
  offset : Nat
  fn : USize

/-- Cache key combining `(digest, codeSize, entryOff)` for entry-level lookups. -/
structure JitCacheKey where
  digest : UInt64
  codeSize : Nat
  entryOff : Nat
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Validate all preconditions on `img` before mapping executable pages, enforcing compiled
host architecture match (`__x86_64__` vs `__aarch64__`) before `mmap`. -/
def validateJitImage (img : JitImage) : Except String Unit := do
  if !isSupportedHost then
    throw s!"jit: unsupported host platform '{System.Platform.target}'"
  let some compiledArch := compiledHostArch?
    | throw s!"jit: unsupported compiled host architecture (tag={compiledHostArchTag ()})"
  if img.arch != compiledArch then
    throw s!"jit: arch mismatch (image={repr img.arch}, compiledHost={repr compiledArch})"
  if img.arch != hostArch then
    throw s!"jit: arch mismatch (image={repr img.arch}, host={repr hostArch})"
  if img.text.isEmpty then
    throw "jit: empty .text image"
  if !img.verifyDigest then
    throw "jit: FNV-1a digest verification failed"
  let globals := img.entries.map (·.name)
  JitImage.checkEntries globals img.entries img.text.size
  for e in img.entries do
    if e.offset >= img.text.size then
      throw s!"jit: entry '{e.name}' offset {e.offset} >= text size {img.text.size}"

private def pushU64LE (ba : ByteArray) (v : UInt64) : ByteArray :=
  (((((((ba.push v.toUInt8).push (v >>> 8).toUInt8).push (v >>> 16).toUInt8).push
    (v >>> 24).toUInt8).push (v >>> 32).toUInt8).push (v >>> 40).toUInt8).push
    (v >>> 48).toUInt8).push (v >>> 56).toUInt8

private def encodeEntriesSig (entries : List JitEntry) : ByteArray :=
  entries.foldl (init := pushU64LE ByteArray.empty (UInt64.ofNat entries.length)) fun acc e =>
    let nb := e.name.toUTF8
    let acc := pushU64LE acc (UInt64.ofNat nb.size)
    let acc := acc ++ nb
    pushU64LE acc (UInt64.ofNat e.offset)

/-- Validate `img` (host arch, FNV-1a digest, entry bounds) and map its `.text` into an RX page.
Call `h.free` (or use `withJitImage`) when finished. -/
def loadJitImage (img : JitImage) : IO JitExecHandle := do
  match validateJitImage img with
  | .error msg => throw (IO.userError msg)
  | .ok () => pure ()
  let base ← mapRxRaw img.text hostMapFlags hostUseMapJit img.arch.tagByte
  let freedRef ← IO.mkRef false
  return {
    base := base
    len := img.text.size.toUSize
    image := img
    cached := false
    freedRef := freedRef
  }

/-- Validate `img` and map its `.text` into a permanent, never-unmapped RX page (`PinnedCode`). -/
def PinnedCode.pin (img : JitImage) : IO PinnedCode := do
  match validateJitImage img with
  | .error msg => throw (IO.userError msg)
  | .ok () => pure ()
  let base ← mapRxRaw img.text hostMapFlags hostUseMapJit img.arch.tagByte
  return { base := base, len := img.text.size.toUSize, image := img }

/-- Resolve a named exported symbol's byte offset in `pc`, verifying strict in-bounds offset. -/
def PinnedCode.entryOffset (pc : PinnedCode) (sym : String) : Except String USize :=
  match pc.image.entry? sym with
  | some off =>
    if off < pc.len.toNat then
      .ok off.toUSize
    else
      .error s!"jit: pinned entry '{sym}' offset {off} >= text size {pc.len.toNat}"
  | none => .error s!"jit: unknown pinned entry symbol '{sym}'"

/-- Resolve a named exported symbol's executable entry address (`pc.base + off`). -/
def PinnedCode.entryAddr (pc : PinnedCode) (sym : String) : Except String USize := do
  let off ← pc.entryOffset sym
  return pc.base + off

/-- Load `img` through the bounded process-lifetime RX cache keyed by `(digest, text.size)`
with exact `(arch, text, entries)` verification on hit. -/
def loadJitImageCached (img : JitImage) : IO JitExecHandle := do
  match validateJitImage img with
  | .error msg => throw (IO.userError msg)
  | .ok () => pure ()
  let sig := encodeEntriesSig img.entries
  let (base, freedRef) ← mapRxCached img.arch.tagByte img.digest img.text sig
  return {
    base := base
    len := img.text.size.toUSize
    image := img
    cached := true
    freedRef := freedRef
  }

/-- Parse a relocation-free ELF64 `.o` byte array via `JitImage.ofObj` and map it into RX. -/
def loadJitImageFromObj (objBytes : ByteArray) : IO JitExecHandle := do
  match JitImage.ofObj objBytes with
  | .error e => throw (IO.userError s!"jit: ELF64 load failed: {e}")
  | .ok img => loadJitImage img

/-- Check whether `h` is still mapped and executable. -/
def JitExecHandle.isAlive (h : JitExecHandle) : IO Bool :=
  return !(← h.freedRef.get)

/-- Explicitly release an uncached RX mapping (idempotent; no-op on cached handles). -/
def JitExecHandle.free (h : JitExecHandle) : IO Unit := do
  if h.cached then
    return ()
  let already ← h.freedRef.modifyGet fun f => (f, true)
  if !already then
    unmapRxRaw h.base h.len

/-- Bracketed RX mapping that always frees the uncached mapping on normal return or error. -/
def withJitImage {α : Type} (img : JitImage) (k : JitExecHandle → IO α) : IO α := do
  let h ← loadJitImage img
  try
    k h
  finally
    h.free

/-- Pure lookup of a symbol's entry address relative to `h.base` (does not check `freed`). -/
def JitExecHandle.entry? (h : JitExecHandle) (sym : String) : Option USize :=
  match h.image.entry? sym with
  | some off => if off < h.len.toNat then some (h.base + off.toUSize) else none
  | none => none

/-- Resolve a named exported entry point in `h`, verifying liveness and bounds. -/
def JitExecHandle.resolve (h : JitExecHandle) (sym : String) : IO JitEntryPoint := do
  if ← h.freedRef.get then
    throw (IO.userError s!"jit: handle already freed while resolving '{sym}'")
  let some off := h.image.entry? sym
    | throw (IO.userError s!"jit: unknown entry symbol '{sym}'")
  if off >= h.len.toNat then
    throw (IO.userError s!"jit: entry '{sym}' offset {off} >= text size {h.len.toNat}")
  return { handle := h, sym := sym, offset := off, fn := h.base + off.toUSize }

/-- Resolve a named exported entry point to its raw executable address. -/
def JitExecHandle.entry (h : JitExecHandle) (sym : String) : IO USize :=
  return (← h.resolve sym).fn

/-- Resolve `(img, sym)` through the process RX cache, returning `(entryPoint, cacheKey)`. -/
def resolveCachedEntry (img : JitImage) (sym : String) : IO (JitEntryPoint × JitCacheKey) := do
  let h ← loadJitImageCached img
  let ep ← h.resolve sym
  return (ep, { digest := img.digest, codeSize := img.text.size, entryOff := ep.offset })

/-- Return `(cachedCount, hits, misses)` statistics for the process RX cache. -/
def jitCacheStats : IO (Nat × Nat × Nat) := rawCacheStats

/-- Unmap and clear all process-cached RX mappings (for test teardown / hygiene). -/
def clearJitCache : IO Unit := clearRawCache

/-! ## 3. Safe Typed Call Methods on `JitEntryPoint` -/

@[inline] private def ensureAlive (ep : JitEntryPoint) : IO Unit := do
  if ← ep.handle.freedRef.get then
    throw (IO.userError s!"jit: use-after-free on entry '{ep.sym}'")

/-- Call a 1-buffer native kernel `void f(uint8_t *buf, size_t len)` with CoW exclusivity. -/
@[inline] def JitEntryPoint.call1Buf (ep : JitEntryPoint) (buf : ByteArray) : IO ByteArray := do
  ensureAlive ep
  call1BufRaw ep.fn buf

/-- Run `n` cached native calls of a 1-buffer kernel in compiled code (for latency checks). -/
def JitEntryPoint.benchCall1 (ep : JitEntryPoint) (buf : ByteArray) (n : Nat) :
    IO (ByteArray × Nat) := do
  ensureAlive ep
  benchCall1Raw ep.fn buf n

/-- Call a 5-arg solver entry `u64 f(inp, inp_len, work, work_len, fuel)` with CoW exclusivity. -/
@[inline] def JitEntryPoint.call5Bytes (ep : JitEntryPoint) (inp : @& ByteArray)
    (work : ByteArray) (fuel : UInt64) : IO (UInt64 × ByteArray) := do
  ensureAlive ep
  call5BytesRaw ep.fn inp work fuel

/-- Call a 5-arg solver entry with 64-byte aligned `work` and `hdrZeroBytes` zeroed prefix.
Returns `(rc, alignOff, workAddr, work)`. -/
@[inline] def JitEntryPoint.call5BytesAligned (ep : JitEntryPoint) (inp : @& ByteArray)
    (work : ByteArray) (fuel : UInt64) (hdrZeroBytes : USize) :
    IO (UInt64 × USize × USize × ByteArray) := do
  ensureAlive ep
  call5BytesAlignedRaw ep.fn inp work fuel hdrZeroBytes

/-- Call a 6-arg checker entry `u64 f(a, a_len, b, b_len, work, work_len)` with CoW exclusivity
and 8-byte alignment check on `work`. -/
@[inline] def JitEntryPoint.call6Bytes (ep : JitEntryPoint) (a : @& ByteArray)
    (b : @& ByteArray) (work : ByteArray) : IO (UInt64 × ByteArray) := do
  ensureAlive ep
  call6BytesRaw ep.fn a b work

/-- Call a 6-arg bundled ARiSCA entry `u64 bv_solve_bytes_arisca(...)` with 3-way alias
isolation, CoW exclusivity, `[0 .. 0x110000)` low-mem reset, and stack-local `vm_ctx[3]`. -/
@[inline] def JitEntryPoint.call6Arisca (ep : JitEntryPoint) (prog : @& ByteArray)
    (wmem : ByteArray) (memInitLen : UInt64) (fuel : UInt64) (work : ByteArray) :
    IO (UInt64 × ByteArray × ByteArray) := do
  ensureAlive ep
  call6AriscaRaw ep.fn prog wmem memInitLen fuel work

end BvDecideQbe.JitRuntime
