module

public import LeanQbe.T.Notation
public import LeanQbe.T.Module
public import LeanQbe.T.Examples.Crypto.Blake3.Spec

/-!
# Branch-Free Constant-Time `blake3_compress` IR (`LeanQbe.T.Examples.Crypto.Blake3.Program`)

Pure 100%-PHOAS `tqbe` IR implementation of the official 7-round BLAKE3 compression function:
- **Zero branches, zero loops, zero variable-latency ops** (`add`, `xor`, `rotr` by constants
  `16/12/8/7`, `load`/`store` of `i32` at statically determined public offsets).
- Lowering of `rotr` on `i32` emits single-instruction BMI2 `rorx` on x86-64 and single-instruction
  `EXTR` (`ROR` alias) on AArch64.
- Precomputed static message-schedule offsets load `m[sched(r, k)]` directly from `block + 4*idx`
  with a 1-instruction live range, keeping all 16 state words hot in registers and avoiding
  runtime message-permutation copies.
- `blake3Compress`: 4-arg native entry `blake3_compress(out, cv, block, meta) -> i64` returning `0`.
- `blake3CompressFi`: thin 6-arg `FastInterp.Verified6` entry
  `blake3_compress_fi(pBlk, lBlk, pCtx, lCtx, pOut, nOut) -> i64` calling `blake3_compress`.
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.Examples.Crypto.Blake3

open LeanQbe.T
open LeanQbe.T.Examples.Crypto.Blake3.Spec

/-! ## 1. Static-Offset `i32` Word Load & Store Fragments -/

/-- Load 32-bit word `idx` from `base + 4 * idx` (`base` directly when `idx = 0`). -/
def loadWordK {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (base : V i64) (idx : Nat) (k : V i32 → Expr V L rs) : Expr V L rs :=
  match idx with
  | 0 =>
    tqbe {
      %x:w = load %base
      ⟨k x⟩
    }
  | _ =>
    tqbe {
      %p:l = add %base, imm ⟨BitVec.ofNat 64 (4 * idx)⟩
      %x:w = load %p
      ⟨k x⟩
    }

/-- Store 32-bit word `v` to `base + 4 * idx` (`base` directly when `idx = 0`). -/
def storeWordK {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (base : V i64) (idx : Nat) (v : V i32) (k : Expr V L rs) : Expr V L rs :=
  match idx with
  | 0 =>
    tqbe {
      store %v, %base
      ⟨k⟩
    }
  | _ =>
    tqbe {
      %p:l = add %base, imm ⟨BitVec.ofNat 64 (4 * idx)⟩
      store %v, %p
      ⟨k⟩
    }

/-! ## 2. BLAKE3 Quarter-Round `gK`, Full Round `roundK`, and Feedforward `finalizeK` -/

/-- Branch-free BLAKE3 quarter round `g` loading `m[ix]` and `m[iy]` from `block` on demand,
using 32-bit `rotr` by `(16, 12, 8, 7)`. -/
def gK {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (block : V i64) (ix iy : Nat) (a b c d : V i32)
    (k : V i32 → V i32 → V i32 → V i32 → Expr V L rs) : Expr V L rs :=
  loadWordK block ix fun mx =>
  tqbe {
    %t0:w = add %a, %b
    %a1:w = add %t0, %mx
    %d0:w = xor %d, %a1
    %d1:w = rotr %d0, 16
    %c1:w = add %c, %d1
    %b0:w = xor %b, %c1
    %b1:w = rotr %b0, 12
    ⟨loadWordK block iy fun my =>
      tqbe {
        %t1:w = add %a1, %b1
        %a2:w = add %t1, %my
        %d2:w = xor %d1, %a2
        %d3:w = rotr %d2, 8
        %c2:w = add %c1, %d3
        %b2:w = xor %b1, %c2
        %b3:w = rotr %b2, 7
        ⟨k a2 b3 c2 d3⟩
      }⟩
  }

/-- One full BLAKE3 round (4 column `gK`s + 4 diagonal `gK`s) parameterized by the 16 static
message-word indices for that round. -/
def roundK {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (block : V i64)
    (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 : Nat)
    (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 : V i32)
    (k : V i32 → V i32 → V i32 → V i32 → V i32 → V i32 → V i32 → V i32 →
         V i32 → V i32 → V i32 → V i32 → V i32 → V i32 → V i32 → V i32 → Expr V L rs) :
    Expr V L rs :=
  gK block p0  p1  v0 v4 v8  v12 fun v0 v4 v8  v12 =>
  gK block p2  p3  v1 v5 v9  v13 fun v1 v5 v9  v13 =>
  gK block p4  p5  v2 v6 v10 v14 fun v2 v6 v10 v14 =>
  gK block p6  p7  v3 v7 v11 v15 fun v3 v7 v11 v15 =>
  gK block p8  p9  v0 v5 v10 v15 fun v0 v5 v10 v15 =>
  gK block p10 p11 v1 v6 v11 v12 fun v1 v6 v11 v12 =>
  gK block p12 p13 v2 v7 v8  v13 fun v2 v7 v8  v13 =>
  gK block p14 p15 v3 v4 v9  v14 fun v3 v4 v9  v14 =>
  k v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15

/-- Finalize one output word pair `(i, i + 8)`:
`out[i] = lo ^ hi` and `out[i + 8] = hi ^ cv[i]`. -/
def finalizePairK {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (out cv : V i64) (idx : Nat) (lo hi : V i32) (k : Expr V L rs) : Expr V L rs :=
  tqbe {
    %o0:w = xor %lo, %hi
    ⟨storeWordK out idx o0 <|
      loadWordK cv idx fun ci =>
      tqbe {
        %o1:w = xor %hi, %ci
        ⟨storeWordK out (idx + 8) o1 k⟩
      }⟩
  }

/-- Feedforward finalization writing all 16 XOF output words to `out[0..15]`. -/
def finalizeK {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (out cv : V i64)
    (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 : V i32)
    (k : Expr V L rs) : Expr V L rs :=
  finalizePairK out cv 0 v0 v8  <|
  finalizePairK out cv 1 v1 v9  <|
  finalizePairK out cv 2 v2 v10 <|
  finalizePairK out cv 3 v3 v11 <|
  finalizePairK out cv 4 v4 v12 <|
  finalizePairK out cv 5 v5 v13 <|
  finalizePairK out cv 6 v6 v14 <|
  finalizePairK out cv 7 v7 v15 <|
  k

/-! ## 3. Top-Level `blake3_compress` & `FastInterp` Wrapper -/

/-- Branch-free, constant-time, 7-round unrolled BLAKE3 compression function:
`blake3_compress(out, cv, block, meta) -> 0` where:
- `out`   points to 64 bytes (`16 × LE u32` XOF output)
- `cv`    points to 32 bytes (`8 × LE u32` chaining value)
- `block` points to 64 bytes (`16 × LE u32` message block)
- `meta`  points to 16 bytes (`4 × LE u32`: `[counterLo, counterHi, blockLen, flags]`). -/
def blake3Compress : Func [i64, i64, i64, i64] [i64] :=
  fun _ _ (out, cv, block, mt, ()) =>
  loadWordK cv 0 fun v0 =>
  loadWordK cv 1 fun v1 =>
  loadWordK cv 2 fun v2 =>
  loadWordK cv 3 fun v3 =>
  loadWordK cv 4 fun v4 =>
  loadWordK cv 5 fun v5 =>
  loadWordK cv 6 fun v6 =>
  loadWordK cv 7 fun v7 =>
  loadWordK mt 0 fun v12 =>
  loadWordK mt 1 fun v13 =>
  loadWordK mt 2 fun v14 =>
  loadWordK mt 3 fun v15 =>
  .let_ (op1 (.copy i32) (.imm iv0)) fun (v8, ()) =>
  .let_ (op1 (.copy i32) (.imm iv1)) fun (v9, ()) =>
  .let_ (op1 (.copy i32) (.imm iv2)) fun (v10, ()) =>
  .let_ (op1 (.copy i32) (.imm iv3)) fun (v11, ()) =>
  -- Round 0
  roundK block 0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15
    v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 fun
    v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 =>
  -- Round 1
  roundK block 2 6 3 10 7 0 4 13 1 11 12 5 9 14 15 8
    v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 fun
    v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 =>
  -- Round 2
  roundK block 3 4 10 12 13 2 7 14 6 5 9 0 11 15 8 1
    v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 fun
    v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 =>
  -- Round 3
  roundK block 10 7 12 9 14 3 13 15 4 0 11 2 5 8 1 6
    v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 fun
    v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 =>
  -- Round 4
  roundK block 12 13 9 11 15 10 14 8 7 2 5 3 0 1 6 4
    v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 fun
    v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 =>
  -- Round 5
  roundK block 9 14 11 5 8 12 15 1 13 3 0 10 2 6 4 7
    v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 fun
    v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 =>
  -- Round 6
  roundK block 11 15 5 0 1 9 8 6 14 10 2 12 3 4 7 13
    v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 fun
    v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 =>
  finalizeK out cv v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 <|
  .ret (.imm 0#64, ())

def blake3CompressFn : Fn :=
  ⟨"blake3_compress", [i64, i64, i64, i64], [i64], blake3Compress⟩

/-- Single-function native module containing only `blake3_compress`. -/
def blake3Module : Module :=
  ⟨[blake3CompressFn], [], [], []⟩

/-- Thin 6-arg `FastInterp.Verified6` wrapper:
`pBlk` = 64B block, `pCtx` = 48B (`cv` [0..32) ++ `meta` [32..48)), `pOut` = 64B output. -/
def blake3CompressFi : Func [i64, i64, i64, i64, i64, i64] [i64] :=
  fun _ _ (pBlk, _lBlk, pCtx, _lCtx, pOut, _nOut, ()) =>
  .let_ (op2 (.add i64) (.var pCtx) (.imm 32#64)) fun (pMeta, ()) =>
  .call (as := [i64, i64, i64, i64]) (bs := [i64]) "blake3_compress"
    (.var pOut, .var pCtx, .var pBlk, .var pMeta, ()) fun (_rc, ()) =>
  .ret (.imm 1#64, ())

def blake3CompressFiFn : Fn :=
  ⟨"blake3_compress_fi", [i64, i64, i64, i64, i64, i64], [i64], blake3CompressFi⟩

/-- Two-function module for `FastInterp.Verified6` (`blake3_compress` + `blake3_compress_fi`). -/
def blake3FiModule : Module :=
  ⟨[blake3CompressFn, blake3CompressFiFn], [], [], []⟩

end LeanQbe.T.Examples.Crypto.Blake3
