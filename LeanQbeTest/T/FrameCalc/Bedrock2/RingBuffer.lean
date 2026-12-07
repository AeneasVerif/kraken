module

public import LeanQbe.T.Frontend.C0
meta import LeanQbe.T.Frontend.C0

/-!
# Bedrock2 LiveVerif `ring_buffer` ported to C0

Port of `bedrock2/src/LiveVerifExamples/ring_buffer.v` (mit-plv/bedrock2), a fixed-capacity
FIFO of machine words. The source is a LiveVerif file, not `func!`: the program is written as
C-like text interleaved with the proof (`.**/ … /**.`). The ported program is the code in
those C fragments. The proofs are not ported.

Memory layout (the source's packed `raw_ring_buf_t`, `12 + 4 * cap` bytes):

| offset   | field         | type                 |
|----------|---------------|----------------------|
| `0`      | `capacity`    | `uint32_t`           |
| `4`      | `dequeue_pos` | `uint32_t`           |
| `8`      | `n_elems`     | `uint32_t`           |
| `12`     | `data[cap]`   | `uintptr_t` (4 bytes)|

## Mapping

| Bedrock2 / LiveVerif                               | C0 (`c0_decl! b2ring`)                     |
|----------------------------------------------------|--------------------------------------------|
| `raw_ring_buf_init(uintptr_t addr, uintptr_t cap)` | `void raw_ring_buf_init(u64 addr, u32 cap)` |
| `ring_buf_init(uintptr_t addr, uintptr_t cap)`     | `void ring_buf_init(u64 addr, u32 cap)`    |
| `ring_buf_enq(uintptr_t b_addr, uintptr_t v)`      | `void ring_buf_enq(u64 b_addr, u32 v)`     |
| `typedef struct … raw_ring_buf_t`                  | `struct { … u32 data[]; } RawRingBuf`      |

## Deviations

* **`ring_buf_enq` is unfinished upstream.** The source's `ring_buf_enq` stops after its first
  statement, `uintptr_t i = (load32(b_addr+4) + load32(b_addr+8)) % load32(b_addr);`, followed
  by a TODO comment and `Abort.`. The port keeps that statement and adds the two that its spec
  (`ring_buf cap vs b_addr` ↦ `ring_buf cap (vs ++ [v]) b_addr`) and the TODO
  (`store32(&b_addr->data + …`) clearly intend: `data[i] = v;` and `n_elems = n_elems + 1;`.
  The upstream file has no dequeue function, so none is ported.
* **Word width.** LiveVerif's `word` is 32-bit here: the footprint is `12 + 4 * cap` bytes, so
  each `uintptr_t` data slot is 4 bytes. The port keeps that layout: data slots, `cap` and `v`
  are `u32`. (The C0 parser maps `uintptr_t` to `u64`, so the source's `uintptr_t` spelling is
  *not* used for these.) Pointer arguments are `u64` byte addresses because C0 memory is
  `Mem 64`.
* **Field access.** The source uses raw `load32(addr + k)` / `store32(addr + k, v)` offsets. Its
  TODO says it would rather write `&p->field`. The port declares the packed struct as
  `RawRingBuf` and uses `b->field`, which lowers to the same offsets (`0`, `4`, `8`, `12`):
  all fields are `u32`, so natural alignment equals the packed layout. The source's
  `__attribute__((__packed__))` is dropped because the C0 parser does not accept attributes.
  The flexible array `data[/**# capacity r #**/]` (length is a ghost value) becomes the C99
  flexible array member `u32 data[];`.
* **Call.** `ring_buf_init` calls `raw_ring_buf_init` exactly as in the source, so its proof
  needs the callee's spec in `Γ`.
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbeTest.T.FrameCalc.Bedrock2.RingBuffer

open LeanQbe.T LeanQbe.T.Frontend.C0

run_cmd LeanQbe.T.Frontend.C0.elabC0Module (some `b2ring) (forceExpose := true) "
typedef struct {
  u32 capacity;
  u32 dequeue_pos;
  u32 n_elems;
  u32 data[];
} RawRingBuf;

void raw_ring_buf_init(u64 addr, u32 cap) {
  RawRingBuf *b = (RawRingBuf *)addr;
  b->capacity = cap;
}

void ring_buf_init(u64 addr, u32 cap) {
  raw_ring_buf_init(addr, cap);
  RawRingBuf *b = (RawRingBuf *)addr;
  b->dequeue_pos = 0u;
  b->n_elems = 0u;
}

void ring_buf_enq(u64 b_addr, u32 v) {
  RawRingBuf *b = (RawRingBuf *)b_addr;
  u32 i = (b->dequeue_pos + b->n_elems) % b->capacity;
  b->data[i] = v;
  b->n_elems = b->n_elems + 1u;
}
"

/-!
## Specs

Abstract predicate (Bedrock2 `ring_buf cap vs addr`), in our vocabulary, with
`cap : Nat`, `vs : List (BitVec 32)`:
```
ringBuf (cap : Nat) (vs : List (BitVec 32)) (addr : BitVec 64) : Mem 64 → Prop :=
  ∃ (deq n : BitVec 32) (data : List (BitVec 32)),
    array (t := i32) addr ([BitVec.ofNat 32 cap, deq, n] ++ data) ⋆
    ⌜data.length = cap ∧ n.toNat ≤ cap ∧ (0 < n.toNat → deq.toNat < cap) ∧
     ((data ++ data).drop deq.toNat).take n.toNat = vs⌝
```
(`⌜P⌝` is the pure assertion `emp ∧ P`; the header and the data are one `i32` array because
`data` begins at offset 12 = 3 · 4.) The raw, uninitialised form is
`region addr (12 + 4 * cap)`, Bedrock2's `array (uint 8) (12 + 4 * \[cap]) ? addr`.
-/

/-- **`raw_ring_buf_init`** (LiveVerif `spec_of_raw_ring_buf_init`).

LiveVerif:
```
requires t m := <{ * array (uint 8) (12 + 4 * \[cap]) ? addr * R }> m;
ensures t' m' := t' = t /\ exists b: raw_ring_buf,
    len (data b) = \[cap] /\ <{ * raw_ring_buf_t b addr * R }> m'
```
Translated (`capacity b = cap` is implied by the store; the source leaves it to
`raw_ring_buf_t`):
```
(region addr (12 + 4 * cap.toNat) ⋆ R) m →
(∀ m' (deq n : BitVec 32) (data : List (BitVec 32)), data.length = cap.toNat →
   (array (t := i32) addr ([cap, deq, n] ++ data) ⋆ R) m' → Q () m') →
Func.wp Γ raw_ring_buf_init_body (addr, cap, ()) m Q X
```
Only the `capacity` word is written; `deq`, `n` and `data` are whatever bytes were there. -/
add_decl_doc raw_ring_buf_init_body

/-- **`ring_buf_init`** (LiveVerif `spec_of_ring_buf_init`).

LiveVerif:
```
requires t m := <{ * array (uint 8) (12 + 4 * \[cap]) ? addr * R }> m;
ensures t' m' := t' = t /\ <{ * ring_buf \[cap] nil addr * R }> m'
```
Translated, with `Γ "raw_ring_buf_init"` meeting the spec above:
```
(region addr (12 + 4 * cap.toNat) ⋆ R) m →
(∀ m', (ringBuf cap.toNat [] addr ⋆ R) m' → Q () m') →
Func.wp Γ ring_buf_init_body (addr, cap, ()) m Q X
```
-/
add_decl_doc ring_buf_init_body

/-- **`ring_buf_enq`** (LiveVerif `spec_of_ring_buf_enq`; body completed, see module doc).

LiveVerif:
```
ghost_args := cap vs (R: mem -> Prop);
requires t m := <{ * ring_buf cap vs b_addr * R }> m /\ len vs < cap;
ensures t' m' := t' = t /\ <{ * ring_buf cap (vs ++ [|v|]) b_addr * R }> m'
```
Translated:
```
(ringBuf cap vs b_addr ⋆ R) m → vs.length < cap → cap < 2^31 →
(∀ m', (ringBuf cap (vs ++ [v]) b_addr ⋆ R) m' → Q () m') →
Func.wp Γ ring_buf_enq_body (b_addr, v, ()) m Q X
```
`vs.length < cap` gives `capacity ≠ 0`, so the `%` is defined. The extra `cap < 2^31` makes
`dequeue_pos + n_elems < 2 * cap` fit in a `u32` without wrapping. LiveVerif needs the same
fact for its 32-bit words, but the source never states it because the proof was not finished. -/
add_decl_doc ring_buf_enq_body

#check @raw_ring_buf_init_body
#check @ring_buf_init_body
#check @ring_buf_enq_body

end LeanQbeTest.T.FrameCalc.Bedrock2.RingBuffer
