/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Notation
public import LeanQbe.T.Module

/-!
# Verified High-Speed SWAR 64-Bit Data Kernels (`DataKernels.Program`)

Pure PHOAS typed-IR definitions (`0` arch imports) for:
1. `memchr_swar(buf, len, needle) -> u64`: 8-byte-at-a-time Mycroft SWAR byte search using
   `(v - 0x0101010101010101) & ~v & 0x8080808080808080` + hardware `ctz` (`tzcntq` on x86-64,
   `rbit + clz` on AArch64) + safe `< 8`-byte scalar tail (`0` page-overread UB).
2. `popcnt_buf(buf, len) -> u64` & `popcnt_buf_hw(buf, len) -> u64`:
   - `popcnt_buf`: dual-arch 4×-unrolled 32-byte-at-a-time Carry-Save Adder (`3:2` CSA + half
     adder) + 64-bit SWAR population count (`x86-64` & `AArch64` `byteSem`).
   - `popcnt_buf_hw`: 4×-unrolled 32-byte-at-a-time balanced-tree hardware `OpCode.popcnt 64`
     (`4× popcntq` per 32 B on x86-64 `byteSem`, `__builtin_popcountll` / `CNT` via `PrintC`).
3. `utf8_validate(buf, len) -> u64`: 16-byte + 8-byte unaligned SWAR ASCII fast path
   (`((w0 | w1) & 0x8080808080808080) == 0`) coupled with an exact RFC 3629 §4 / Unicode Table 3-7
   multibyte validator that immediately re-enters SWAR after every multibyte codepoint.
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.Examples.Crypto.DataKernels

open LeanQbe.T

/-! ## 1. 64-Bit SWAR Masks & Building Blocks -/

def swarOnes  : BitVec 64 := 0x0101010101010101#64
def swarHighs : BitVec 64 := 0x8080808080808080#64
def swarM55   : BitVec 64 := 0x5555555555555555#64
def swarM33   : BitVec 64 := 0x3333333333333333#64
def swarM0F   : BitVec 64 := 0x0F0F0F0F0F0F0F0F#64

/-- Branchless 64-bit SWAR population count (`x86-64` and `AArch64` scalar GPRs). -/
def swarPopcnt64K {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} (x : V i64)
    (k : V i64 → Expr V L rs) : Expr V L rs :=
  tqbe {
    %s1:l   = lshr %x, 1
    %s1m:l  = and %s1, imm ⟨swarM55⟩
    %x1:l   = sub %x, %s1m
    %x1a:l  = and %x1, imm ⟨swarM33⟩
    %x1s:l  = lshr %x1, 2
    %x1b:l  = and %x1s, imm ⟨swarM33⟩
    %x2:l   = add %x1a, %x1b
    %x2s:l  = lshr %x2, 4
    %x2a:l  = add %x2, %x2s
    %x3:l   = and %x2a, imm ⟨swarM0F⟩
    %prod:l = mul %x3, imm ⟨swarOnes⟩
    %res:l  = lshr %prod, 56
    ⟨k res⟩
  }

/-- 3:2 Carry-Save Adder: `cpop a + cpop b + cpop c = cpop ones + 2 * cpop twos`. -/
def csa3K {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} (a b c : V i64)
    (k : V i64 → V i64 → Expr V L rs) : Expr V L rs :=
  tqbe {
    %t:l    = xor %a, %b
    %ones:l = xor %t, %c
    %ab:l   = and %a, %b
    %tc:l   = and %t, %c
    %twos:l = or %ab, %tc
    ⟨k ones twos⟩
  }

/-! ## 2. Kernel 1: `memchr_swar(buf, len, needle) -> u64` -/

/-- 8-byte-at-a-time SWAR `memchr` using Mycroft's `(v - 0x0101...) & ~v & 0x8080...` + `ctz`. -/
def memchrSwar : Func [i64, i64, i64] [i64] :=
  tqbe(%buf:l, %len:l, %needle:l) -> l {
    %n8:l    = and %needle, 255
    %bcast:l = mul %n8, imm ⟨swarOnes⟩
    %idxTail:l <- loop @swar_lp(%idx:l = 0) {
      %rem:l  = sub %len, %idx
      %can8:b = cugel %rem, 8
      jnz %can8, {
        %p:l    = add %buf, %idx
        %w:l    = load %p
        %v:l    = xor %w, %bcast
        %sub1:l = sub %v, imm ⟨swarOnes⟩
        %nv:l   = not %v
        %t1:l   = and %sub1, %nv
        %mask:l = and %t1, imm ⟨swarHighs⟩
        %hit:b  = cnel %mask, 0
        jnz %hit, {
          %tz:l   = ctz %mask
          %lane:l = lshr %tz, 3
          %ans:l  = add %idx, %lane
          ret %ans
        }, {
          %idx1:l = add %idx, 8
          continue @swar_lp(%idx1)
        }
      }, {
        break(%idx)
      }
    }
    loop @tail_lp(%i:l = %idxTail) {
      %more:b = cultl %i, %len
      jnz %more, {
        %pt:l  = add %buf, %i
        %b8:i8 = load %pt
        %b64:l = zext %b8
        %eq:b  = ceql %b64, %n8
        jnz %eq, {
          ret %i
        }, {
          %i1:l = add %i, 1
          continue @tail_lp(%i1)
        }
      }, {
        ret %len
      }
    }
  }

/-! ## 3. Kernel 2: 4×-Unrolled `popcnt_buf` (Dual-Arch CSA+SWAR & Hardware `popcnt`) -/

/-- Dual-arch 4×-unrolled (32 B/iter) Carry-Save Adder + SWAR `popcnt_buf(buf, len) -> u64`. -/
def popcntBuf : Func [i64, i64] [i64] :=
  tqbe(%buf:l, %len:l) -> l {
    %idx1:l, %acc1:l <- loop @u4_lp(%idx:l = 0, %acc:l = 0) {
      %rem32:l = sub %len, %idx
      %can32:b = cugel %rem32, 32
      jnz %can32, {
        %p0:l = add %buf, %idx
        %w0:l = load %p0
        %p1:l = add %p0, 8
        %w1:l = load %p1
        %p2:l = add %p0, 16
        %w2:l = load %p2
        %p3:l = add %p0, 24
        %w3:l = load %p3
        %s1:l, %c1:l <- csa3K(%w0, %w1, %w2)
        %ones:l = xor %s1, %w3
        %c2:l   = and %s1, %w3
        %pOnes:l <- swarPopcnt64K(%ones)
        %pC1:l   <- swarPopcnt64K(%c1)
        %pC2:l   <- swarPopcnt64K(%c2)
        %pTwos:l = add %pC1, %pC2
        %pTwoS:l = shl %pTwos, 1
        %blk:l   = add %pOnes, %pTwoS
        %accN:l  = add %acc, %blk
        %idxN:l  = add %idx, 32
        continue @u4_lp(%idxN, %accN)
      }, {
        break(%idx, %acc)
      }
    }
    %idx2:l, %acc2:l <- loop @w_lp(%i:l = %idx1, %a:l = %acc1) {
      %rem8:l = sub %len, %i
      %can8:b = cugel %rem8, 8
      jnz %can8, {
        %pw:l = add %buf, %i
        %w:l  = load %pw
        %cw:l <- swarPopcnt64K(%w)
        %aN:l = add %a, %cw
        %iN:l = add %i, 8
        continue @w_lp(%iN, %aN)
      }, {
        break(%i, %a)
      }
    }
    loop @b_lp(%j:l = %idx2, %s:l = %acc2) {
      %more:b = cultl %j, %len
      jnz %more, {
        %pb:l  = add %buf, %j
        %b8:i8 = load %pb
        %b64:l = zext %b8
        %cb:l  <- swarPopcnt64K(%b64)
        %sN:l  = add %s, %cb
        %jN:l  = add %j, 1
        continue @b_lp(%jN, %sN)
      }, {
        ret %s
      }
    }
  }

/-- 4×-unrolled (32 B/iter) hardware `OpCode.popcnt 64` `popcnt_buf_hw(buf, len) -> u64`
(lowers to `4× popcntq` per 32 B on x86-64 `byteSem` and `__builtin_popcountll`/`CNT` via C). -/
def popcntBufHw : Func [i64, i64] [i64] :=
  tqbe(%buf:l, %len:l) -> l {
    %idx1:l, %acc1:l <- loop @u4_lp(%idx:l = 0, %acc:l = 0) {
      %rem32:l = sub %len, %idx
      %can32:b = cugel %rem32, 32
      jnz %can32, {
        %p0:l  = add %buf, %idx
        %w0:l  = load %p0
        %p1:l  = add %p0, 8
        %w1:l  = load %p1
        %p2:l  = add %p0, 16
        %w2:l  = load %p2
        %p3:l  = add %p0, 24
        %w3:l  = load %p3
        %c0:l  = popcnt %w0
        %c1:l  = popcnt %w1
        %c2:l  = popcnt %w2
        %c3:l  = popcnt %w3
        %s01:l = add %c0, %c1
        %s23:l = add %c2, %c3
        %blk:l = add %s01, %s23
        %accN:l = add %acc, %blk
        %idxN:l = add %idx, 32
        continue @u4_lp(%idxN, %accN)
      }, {
        break(%idx, %acc)
      }
    }
    %idx2:l, %acc2:l <- loop @w_lp(%i:l = %idx1, %a:l = %acc1) {
      %rem8:l = sub %len, %i
      %can8:b = cugel %rem8, 8
      jnz %can8, {
        %pw:l = add %buf, %i
        %w:l  = load %pw
        %cw:l = popcnt %w
        %aN:l = add %a, %cw
        %iN:l = add %i, 8
        continue @w_lp(%iN, %aN)
      }, {
        break(%i, %a)
      }
    }
    loop @b_lp(%j:l = %idx2, %s:l = %acc2) {
      %more:b = cultl %j, %len
      jnz %more, {
        %pb:l  = add %buf, %j
        %b8:i8 = load %pb
        %b64:l = zext %b8
        %cb:l  = popcnt %b64
        %sN:l  = add %s, %cb
        %jN:l  = add %j, 1
        continue @b_lp(%jN, %sN)
      }, {
        ret %s
      }
    }
  }

/-! ## 4. Kernel 3: `utf8_validate(buf, len) -> u64` (16B+8B SWAR ASCII + RFC 3629) -/

/-- Exact RFC 3629 UTF-8 validator with unaligned 16-byte + 8-byte SWAR ASCII fast-skip. -/
def utf8Validate : Func [i64, i64] [i64] :=
  tqbe(%buf:l, %len:l) -> l {
    loop @cp_lp(%idx0:l = 0) {
      %idx1:l <- loop @asc16_lp(%i:l = %idx0) {
        %rem16:l = sub %len, %i
        %can16:b = cugel %rem16, 16
        jnz %can16, {
          %p0:l   = add %buf, %i
          %w0:l   = load %p0
          %p1:l   = add %p0, 8
          %w1:l   = load %p1
          %wor:l  = or %w0, %w1
          %hi16:l = and %wor, imm ⟨swarHighs⟩
          %ok16:b = ceql %hi16, 0
          jnz %ok16, {
            %i16:l = add %i, 16
            continue @asc16_lp(%i16)
          }, {
            break(%i)
          }
        }, {
          break(%i)
        }
      }
      %idx2:l <- loop @asc8_lp(%j:l = %idx1) {
        %rem8:l = sub %len, %j
        %can8:b = cugel %rem8, 8
        jnz %can8, {
          %p8:l  = add %buf, %j
          %w8:l  = load %p8
          %hi8:l = and %w8, imm ⟨swarHighs⟩
          %ok8:b = ceql %hi8, 0
          jnz %ok8, {
            %j8:l = add %j, 8
            continue @asc8_lp(%j8)
          }, {
            break(%j)
          }
        }, {
          break(%j)
        }
      }
      %done:b = ceql %idx2, %len
      jnz %done, {
        ret 1
      }, {
        %pb0:l  = add %buf, %idx2
        %b0_8:i8 = load %pb0
        %b0:l   = zext %b0_8
        %isAsc:b = cultl %b0, 128
        jnz %isAsc, {
          %nxt1:l = add %idx2, 1
          continue @cp_lp(%nxt1)
        }, {
          %d2:l  = sub %b0, 194
          %is2:b = culel %d2, 29
          jnz %is2, {
            %rem:l  = sub %len, %idx2
            %has2:b = cugel %rem, 2
            jnz %has2, {
              %pb1:l   = add %pb0, 1
              %b1_8:i8 = load %pb1
              %b1:l    = zext %b1_8
              %m1:l    = and %b1, 192
              %c1:b    = ceql %m1, 128
              jnz %c1, {
                %nxt2:l = add %idx2, 2
                continue @cp_lp(%nxt2)
              }, {
                ret 0
              }
            }, {
              ret 0
            }
          }, {
            %d3:l  = sub %b0, 224
            %is3:b = culel %d3, 15
            jnz %is3, {
              %rem:l  = sub %len, %idx2
              %has3:b = cugel %rem, 3
              jnz %has3, {
                %pb1:l   = add %pb0, 1
                %b1_8:i8 = load %pb1
                %b1:l    = zext %b1_8
                %pb2:l   = add %pb0, 2
                %b2_8:i8 = load %pb2
                %b2:l    = zext %b2_8
                %m1:l    = and %b1, 192
                %c1:b    = ceql %m1, 128
                %m2:l    = and %b2, 192
                %c2:b    = ceql %m2, 128
                %cc:b    = and %c1, %c2
                jnz %cc, {
                  %e0:b   = ceql %b0, 224
                  %ltA0:b = cultl %b1, 160
                  %over:b = and %e0, %ltA0
                  jnz %over, {
                    ret 0
                  }, {
                    %ed:b   = ceql %b0, 237
                    %geA0:b = cugel %b1, 160
                    %surr:b = and %ed, %geA0
                    jnz %surr, {
                      ret 0
                    }, {
                      %nxt3:l = add %idx2, 3
                      continue @cp_lp(%nxt3)
                    }
                  }
                }, {
                  ret 0
                }
              }, {
                ret 0
              }
            }, {
              %d4:l  = sub %b0, 240
              %is4:b = culel %d4, 4
              jnz %is4, {
                %rem:l  = sub %len, %idx2
                %has4:b = cugel %rem, 4
                jnz %has4, {
                  %pb1:l   = add %pb0, 1
                  %b1_8:i8 = load %pb1
                  %b1:l    = zext %b1_8
                  %pb2:l   = add %pb0, 2
                  %b2_8:i8 = load %pb2
                  %b2:l    = zext %b2_8
                  %pb3:l   = add %pb0, 3
                  %b3_8:i8 = load %pb3
                  %b3:l    = zext %b3_8
                  %m1:l    = and %b1, 192
                  %c1:b    = ceql %m1, 128
                  %m2:l    = and %b2, 192
                  %c2:b    = ceql %m2, 128
                  %m3:l    = and %b3, 192
                  %c3:b    = ceql %m3, 128
                  %c12:b   = and %c1, %c2
                  %ccc:b   = and %c12, %c3
                  jnz %ccc, {
                    %f0:b   = ceql %b0, 240
                    %lt90:b = cultl %b1, 144
                    %over:b = and %f0, %lt90
                    jnz %over, {
                      ret 0
                    }, {
                      %f4:b   = ceql %b0, 244
                      %ge90:b = cugel %b1, 144
                      %oob:b  = and %f4, %ge90
                      jnz %oob, {
                        ret 0
                      }, {
                        %nxt4:l = add %idx2, 4
                        continue @cp_lp(%nxt4)
                      }
                    }
                  }, {
                    ret 0
                  }
                }, {
                  ret 0
                }
              }, {
                ret 0
              }
            }
          }
        }
      }
    }
  }

/-! ## 5. Top-Level `Fn`s and Closed `Module`s -/

def memchrSwarFn   : Fn := ⟨"memchr_swar",   [i64, i64, i64], [i64], memchrSwar⟩
def popcntBufFn    : Fn := ⟨"popcnt_buf",    [i64, i64],      [i64], popcntBuf⟩
def popcntBufHwFn  : Fn := ⟨"popcnt_buf_hw", [i64, i64],      [i64], popcntBufHw⟩
def utf8ValidateFn : Fn := ⟨"utf8_validate", [i64, i64],      [i64], utf8Validate⟩

/-- Closed dual-arch module (`x86-64` & `AArch64` `byteSem`): exports `memchr_swar`,
`popcnt_buf` (4×-unrolled CSA+SWAR), and `utf8_validate`. -/
def dataKernelsModule : Module :=
  ⟨[memchrSwarFn, popcntBufFn, utf8ValidateFn], [], [], []⟩

/-- Closed hardware-`popcnt` module (`x86-64` `byteSem` `4× popcntq` + `FastInterp` + `PrintC`):
exports `popcnt_buf_hw`. -/
def popcntHwModule : Module :=
  ⟨[popcntBufHwFn], [], [], []⟩

end LeanQbe.T.Examples.Crypto.DataKernels
