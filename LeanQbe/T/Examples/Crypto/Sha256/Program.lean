/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Notation
public import LeanQbe.T.Module
public import LeanQbe.T.Examples.Crypto.Sha256.Spec

/-!
# Constant-Time `tqbe` IR for FIPS 180-4 SHA-256 (`LeanQbe.T.Examples.Crypto.Sha256.Program`)

Compact (~1.4 KB `.text`), secret-branch-free constant-time PHOAS typed IR (`0` `.rodata`,
`0` secret-dependent branches or memory addresses, `0` variable-latency opcodes):
- `sha256LoadK8` (`sha256_load_k8(out, batch)`): materializes the 8 round constants
  `K[8*batch .. 8*batch + 7]` into `out[0..7]` for public batch index `batch ∈ [0, 8)`.
- `sha256Compress` (`sha256_compress(out, state, block, work) -> 0`):
  - Loads initial chaining state `h0..h7` from `state[0..7]` (`uint32_t[8]`, 32 bytes) and keeps
    all 8 working variables `(a, b, c, d, e, f, g, h)` register-resident across 64 rounds.
  - Phase 1 (`batch = 0..1`, `j = 0..7`, rounds `t = 0..15`): loads `K[8*batch .. 8*batch+7]`,
    loads `block[t]`, applies hardware `bswap` (`bswapl` / `rev w`), stores `work[t] = W[t]`, and
    executes `roundDynK` using `rotr` (`rorl` / `ror w`), 3-op `Ch`, and 4-op `Maj`.
  - Phase 2 (`batch = 2..7`, `j = 0..7`, rounds `t = 16..63`): loads `K[8*batch .. 8*batch+7]`,
    expands `W[t]` on-the-fly in the 16-word rolling ring buffer `work` using `rotr` and `lshr`,
    and executes `roundDynK`.
  - Reloads `state[0..7]`, adds FIPS 180-4 feedforward, writes `out[0..7]`, and returns `0`.
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.Examples.Crypto.Sha256

open LeanQbe.T

/-- Load 32-bit word at `base + 4 * idx` (static index `idx`). -/
def loadWordK {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (base : V i64) (idx : Nat) (k : V i32 → Expr V L rs) : Expr V L rs :=
  tqbe {
    %p:l = add %base, imm ⟨BitVec.ofNat 64 (4 * idx)⟩
    %v:w = load %p
    ⟨k v⟩
  }

/-- Store 32-bit word `v` at `base + 4 * idx` (static index `idx`). -/
def storeWordK {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (base : V i64) (idx : Nat) (v : V i32) (k : Expr V L rs) : Expr V L rs :=
  tqbe {
    %p:l = add %base, imm ⟨BitVec.ofNat 64 (4 * idx)⟩
    store %v, %p
    ⟨k⟩
  }

/-- Store 32-bit immediate constant `c` at `base + 4 * idx`. -/
def storeImmWordK {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (base : V i64) (idx : Nat) (c : Word) (k : Expr V L rs) : Expr V L rs :=
  tqbe {
    %v:w = copy imm ⟨c⟩
    ⟨storeWordK base idx v k⟩
  }

/-- Store the 8 SHA-256 round constants `K[8*b .. 8*b + 7]` into `out[0..7]` and return. -/
def storeK8BatchK {V : Ty → Type} {L : List Ty → Type}
    (out : V i64) (b : Nat) : Expr V L [] :=
  storeImmWordK out 0 (K (8 * b + 0)) <|
  storeImmWordK out 1 (K (8 * b + 1)) <|
  storeImmWordK out 2 (K (8 * b + 2)) <|
  storeImmWordK out 3 (K (8 * b + 3)) <|
  storeImmWordK out 4 (K (8 * b + 4)) <|
  storeImmWordK out 5 (K (8 * b + 5)) <|
  storeImmWordK out 6 (K (8 * b + 6)) <|
  storeImmWordK out 7 (K (8 * b + 7)) <|
  tqbe { ret }

/-- Materialize 8 round constants `K[8*batch .. 8*batch + 7]` into `out[0..7]` (`batch < 8`). -/
def sha256LoadK8 : Func [i64, i32] [] :=
  tqbe(%out:l, %batch:w) -> () {
    %lt4:b = cultw %batch, 4
    jnz %lt4, {
      %lt2:b = cultw %batch, 2
      jnz %lt2, {
        %lt1:b = cultw %batch, 1
        jnz %lt1, { ⟨storeK8BatchK out 0⟩ }, { ⟨storeK8BatchK out 1⟩ }
      }, {
        %lt3:b = cultw %batch, 3
        jnz %lt3, { ⟨storeK8BatchK out 2⟩ }, { ⟨storeK8BatchK out 3⟩ }
      }
    }, {
      %lt6:b = cultw %batch, 6
      jnz %lt6, {
        %lt5:b = cultw %batch, 5
        jnz %lt5, { ⟨storeK8BatchK out 4⟩ }, { ⟨storeK8BatchK out 5⟩ }
      }, {
        %lt7:b = cultw %batch, 7
        jnz %lt7, { ⟨storeK8BatchK out 6⟩ }, { ⟨storeK8BatchK out 7⟩ }
      }
    }
  }

/-- One branch-free FIPS 180-4 SHA-256 compression round with 3-op `Ch`, 4-op `Maj`, and hardware
32-bit `rotr` (`Σ0`, `Σ1`). -/
def roundDynK {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (a b c d e f g h kt w : V i32)
    (k : V i32 → V i32 → V i32 → V i32 → V i32 → V i32 → V i32 → V i32 → Expr V L rs) :
    Expr V L rs :=
  tqbe {
    %hk:w = add %h, %kt
    %hkw:w = add %hk, %w
    %e6:w = rotr %e, 6
    %e11:w = rotr %e, 11
    %s1a:w = xor %e6, %e11
    %e25:w = rotr %e, 25
    %s1:w = xor %s1a, %e25
    %hkw_s1:w = add %hkw, %s1
    %fg:w = xor %f, %g
    %efg:w = and %e, %fg
    %ch:w = xor %g, %efg
    %t1:w = add %hkw_s1, %ch
    %d1:w = add %d, %t1
    %a2:w = rotr %a, 2
    %a13:w = rotr %a, 13
    %s0a:w = xor %a2, %a13
    %a22:w = rotr %a, 22
    %s0:w = xor %s0a, %a22
    %t1s0:w = add %t1, %s0
    %bc_or:w = or %b, %c
    %abc:w = and %a, %bc_or
    %bc_and:w = and %b, %c
    %maj:w = or %abc, %bc_and
    %a1:w = add %t1s0, %maj
    ⟨k a1 a b c d1 e f g⟩
  }

/-- Load 8 `i32` state words from `state[0..7]`. -/
def loadStateK {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (state : V i64)
    (k : V i32 → V i32 → V i32 → V i32 → V i32 → V i32 → V i32 → V i32 → Expr V L rs) :
    Expr V L rs :=
  loadWordK state 0 fun h0 =>
  loadWordK state 1 fun h1 =>
  loadWordK state 2 fun h2 =>
  loadWordK state 3 fun h3 =>
  loadWordK state 4 fun h4 =>
  loadWordK state 5 fun h5 =>
  loadWordK state 6 fun h6 =>
  loadWordK state 7 fun h7 =>
    k h0 h1 h2 h3 h4 h5 h6 h7

/-- Add initial `state[idx]` to working variable `v` and store to `out[idx]`. -/
def addStoreWordK {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (out state : V i64) (idx : Nat) (v : V i32) (k : Expr V L rs) : Expr V L rs :=
  loadWordK state idx fun h =>
    tqbe {
      %s:w = add %v, %h
      ⟨storeWordK out idx s k⟩
    }

/-- Feedforward addition `out[i] = a_i + state[i]` for `i = 0..7`. -/
def finishStateK {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (out state : V i64) (a b c d e f g h : V i32) (k : Expr V L rs) : Expr V L rs :=
  addStoreWordK out state 0 a <|
  addStoreWordK out state 1 b <|
  addStoreWordK out state 2 c <|
  addStoreWordK out state 3 d <|
  addStoreWordK out state 4 e <|
  addStoreWordK out state 5 f <|
  addStoreWordK out state 6 g <|
  addStoreWordK out state 7 h k

/-- Verified constant-time SHA-256 compression function:
`sha256_compress(out, state, block, work) -> 0`. -/
def sha256Compress : Func [i64, i64, i64, i64] [i64] :=
  tqbe(%out:l, %state:l, %block:l, %work:l) -> l {
    ⟨loadStateK state fun h0 h1 h2 h3 h4 h5 h6 h7 =>
      tqbe {
        loop @b1(%a0:w = %h0, %b0:w = %h1, %c0:w = %h2, %d0:w = %h3,
                 %e0:w = %h4, %f0:w = %h5, %g0:w = %h6, %h0v:w = %h7, %batch1:w = 0)
            -> @b1done(%ma:w, %mb:w, %mc:w, %md:w, %me:w, %mf:w, %mg:w, %mh:w) {
          call $sha256_load_k8(%out, %batch1)
          %tbase1:w = shl %batch1, 3
          loop @in1(%a:w = %a0, %b:w = %b0, %c:w = %c0, %d:w = %d0,
                    %e:w = %e0, %f:w = %f0, %g:w = %g0, %h:w = %h0v, %j:w = 0)
              -> @in1done(%na:w, %nb:w, %nc:w, %nd:w, %ne:w, %nf:w, %ng:w, %nh:w) {
            %jo:l = zext %j
            %jo4:l = shl %jo, 2
            %kp:l = add %out, %jo4
            %kt:w = load %kp
            %t:w = add %tbase1, %j
            %to:l = zext %t
            %to4:l = shl %to, 2
            %bp:l = add %block, %to4
            %raw:w = load %bp
            %w0:w = bswap %raw
            %wp:l = add %work, %to4
            store %w0, %wp
            %a1:w, %b1:w, %c1:w, %d1:w, %e1:w, %f1:w, %g1:w, %h1:w <-
              roundDynK(%a, %b, %c, %d, %e, %f, %g, %h, %kt, %w0)
            %j1:w = add %j, 1
            %jmore:b = cultw %j1, 8
            jnz %jmore, continue @in1(%a1, %b1, %c1, %d1, %e1, %f1, %g1, %h1, %j1),
                        break @in1done(%a1, %b1, %c1, %d1, %e1, %f1, %g1, %h1)
          }
          %bn1:w = add %batch1, 1
          %bmore1:b = cultw %bn1, 2
          jnz %bmore1, continue @b1(%na, %nb, %nc, %nd, %ne, %nf, %ng, %nh, %bn1),
                       break @b1done(%na, %nb, %nc, %nd, %ne, %nf, %ng, %nh)
        }
        loop @b2(%a2:w = %ma, %b2:w = %mb, %c2:w = %mc, %d2:w = %md,
                 %e2:w = %me, %f2:w = %mf, %g2:w = %mg, %h2:w = %mh, %batch2:w = 2)
            -> @b2done(%fa:w, %fb:w, %fc:w, %fd:w, %fe:w, %ff:w, %fg:w, %fh:w) {
          call $sha256_load_k8(%out, %batch2)
          %tbase2:w = shl %batch2, 3
          loop @in2(%a:w = %a2, %b:w = %b2, %c:w = %c2, %d:w = %d2,
                    %e:w = %e2, %f:w = %f2, %g:w = %g2, %h:w = %h2, %j:w = 0)
              -> @in2done(%na:w, %nb:w, %nc:w, %nd:w, %ne:w, %nf:w, %ng:w, %nh:w) {
            %jo:l = zext %j
            %jo4:l = shl %jo, 2
            %kp:l = add %out, %jo4
            %kt:w = load %kp
            %t:w = add %tbase2, %j
            %i16:w = and %t, 15
            %o16:l = zext %i16
            %o16b:l = shl %o16, 2
            %p16:l = add %work, %o16b
            %w16:w = load %p16
            %t7:w = add %t, 9
            %i7:w = and %t7, 15
            %o7:l = zext %i7
            %o7b:l = shl %o7, 2
            %p7:l = add %work, %o7b
            %w7:w = load %p7
            %sum0:w = add %w16, %w7
            %t15:w = add %t, 1
            %i15:w = and %t15, 15
            %o15:l = zext %i15
            %o15b:l = shl %o15, 2
            %p15:l = add %work, %o15b
            %w15:w = load %p15
            %r7:w = rotr %w15, 7
            %r18:w = rotr %w15, 18
            %s0a:w = xor %r7, %r18
            %sh3:w = lshr %w15, 3
            %s0w:w = xor %s0a, %sh3
            %sum1:w = add %sum0, %s0w
            %t2:w = add %t, 14
            %i2:w = and %t2, 15
            %o2:l = zext %i2
            %o2b:l = shl %o2, 2
            %p2:l = add %work, %o2b
            %w2:w = load %p2
            %r17:w = rotr %w2, 17
            %r19:w = rotr %w2, 19
            %s1a:w = xor %r17, %r19
            %sh10:w = lshr %w2, 10
            %s1w:w = xor %s1a, %sh10
            %wexp:w = add %sum1, %s1w
            store %wexp, %p16
            %a1:w, %b1:w, %c1:w, %d1:w, %e1:w, %f1:w, %g1:w, %h1:w <-
              roundDynK(%a, %b, %c, %d, %e, %f, %g, %h, %kt, %wexp)
            %j1:w = add %j, 1
            %jmore:b = cultw %j1, 8
            jnz %jmore, continue @in2(%a1, %b1, %c1, %d1, %e1, %f1, %g1, %h1, %j1),
                        break @in2done(%a1, %b1, %c1, %d1, %e1, %f1, %g1, %h1)
          }
          %bn2:w = add %batch2, 1
          %bmore2:b = cultw %bn2, 8
          jnz %bmore2, continue @b2(%na, %nb, %nc, %nd, %ne, %nf, %ng, %nh, %bn2),
                       break @b2done(%na, %nb, %nc, %nd, %ne, %nf, %ng, %nh)
        }
        ⟨finishStateK out state fa fb fc fd fe ff fg fh (tqbe { ret 0 })⟩
      }⟩
  }

/-- Named QBE function wrapper for `sha256_load_k8`. -/
def sha256LoadK8Fn : Fn :=
  ⟨"sha256_load_k8", [i64, i32], [], sha256LoadK8⟩

/-- Named QBE function wrapper for `sha256_compress`. -/
def sha256CompressFn : Fn :=
  ⟨"sha256_compress", [i64, i64, i64, i64], [i64], sha256Compress⟩

/-- Two-function QBE module containing `sha256_load_k8` and `sha256_compress`. -/
def sha256Mod : Module :=
  ⟨[sha256LoadK8Fn, sha256CompressFn], [], [], []⟩

end LeanQbe.T.Examples.Crypto.Sha256
