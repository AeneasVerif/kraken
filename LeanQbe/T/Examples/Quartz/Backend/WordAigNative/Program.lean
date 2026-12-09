/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Notation
public import LeanQbe.T.Module
public import LeanQbe.T.Examples.Quartz.Backend.WordAigNative.Spec

/-!
# Verified QBE-IR Native `WordNetlist → AigerSeq` Lowering Checker
(`Quartz.Backend.WordAigNative.Program`)

Compact 21-function pure-QBE module (`wordAigMod`) with `≤ 6` register args per function, zero
stack spills, and zero scratch buffers implementing `check_word_aig` across **all 20 `WordOp`s**:
- Primitive gate checkers: `wa_check_and`, `wa_check_xor`, `wa_check_ite`, `wa_check_fa`.
- Compound op checkers: `wa_check_addsub` (`add`/`sub`), `wa_check_cmp` (`ult`/`slt`),
  `wa_check_eq` (`eq`), `wa_check_shift` (`shl`/`lshr`/`ashr`), `wa_check_mul` (`mul`).
- Structural checkers: `wa_check_aig_wf`, `wa_check_slots_io`, `wa_check_wire_op`,
  `wa_check_gate_op`, and exported entry point `check_word_aig`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Backend.WordAigNative

open LeanQbe.T

public section

/-! ## 1. Primitive Gate-Equation Checkers (`and`, `xor`, `ite`, `fa`) -/

/-- Exact `CheckAndLit` checker against `WAG1` or `CEC2` header + gate array at `aig + 20`. -/
@[expose] def waCheckAndBody : Func [i64, i32, i32, i32] [i64] :=
  tqbe(%aig:l, %res:w, %a:w, %b:w) -> l {
    %mag:w = load %aig
    %isCec:b = ceqw %mag, 0x32434543
    %pI:l = add %aig, 4
    %w4:w = load %pI
    %pL:l = add %aig, 8
    %w8:w = load %pL
    %pO:l = add %aig, 12
    %w12:w = load %pO
    %pA:l = add %aig, 16
    %w16:w = load %pA
    %nI32:w = select %isCec, 0, %w4
    %nG32:w = select %isCec, %w12, %w16
    %nI:l = extuw %nI32
    %nL:l = extuw %w8
    %nG:l = extuw %nG32
    %il:l = add %nI, %nL
    %nAtoms:l = add %il, 1
    %total:l = add %nAtoms, %nG
    %va32:w = shr %a, 1
    %va:l = extuw %va32
    %aOk:b = cultl %va, %total
    jnz %aOk, {
      %vb32:w = shr %b, 1
      %vb:l = extuw %vb32
      %bOk:b = cultl %vb, %total
      jnz %bOk, {
        %a0:b = ceqw %a, 0
        jnz %a0, {
          %r0:b = ceqw %res, 0
          %o0:l = select %r0, 1, 0
          ret %o0
        }, {
          %b0:b = ceqw %b, 0
          jnz %b0, {
            %r0b:b = ceqw %res, 0
            %o0b:l = select %r0b, 1, 0
            ret %o0b
          }, {
            %a1:b = ceqw %a, 1
            jnz %a1, {
              %rb:b = ceqw %res, %b
              %ob:l = select %rb, 1, 0
              ret %ob
            }, {
              %b1:b = ceqw %b, 1
              jnz %b1, {
                %ra:b = ceqw %res, %a
                %oa:l = select %ra, 1, 0
                ret %oa
              }, {
                %ab:b = ceqw %a, %b
                jnz %ab, {
                  %rab:b = ceqw %res, %a
                  %oab:l = select %rab, 1, 0
                  ret %oab
                }, {
                  %nb:w = xor %b, 1
                  %ainv:b = ceqw %a, %nb
                  jnz %ainv, {
                    %ri:b = ceqw %res, 0
                    %oi:l = select %ri, 1, 0
                    ret %oi
                  }, {
                    %pol:w = and %res, 1
                    %ev:b = ceqw %pol, 0
                    jnz %ev, {
                      %nd32:w = shr %res, 1
                      %nd:l = extuw %nd32
                      %geA:b = culel %nAtoms, %nd
                      jnz %geA, {
                        %ltT:b = cultl %nd, %total
                        jnz %ltT, {
                          %idx:l = sub %nd, %nAtoms
                          %goff:l = shl %idx, 3
                          %gbase:l = add %aig, 20
                          %gp0:l = add %gbase, %goff
                          %gl:w = load %gp0
                          %gp1:l = add %gp0, 4
                          %gr:w = load %gp1
                          %m1l:b = ceqw %gl, %a
                          jnz %m1l, {
                            %m1r:b = ceqw %gr, %b
                            jnz %m1r, { ret 1 }, {
                              %m2l:b = ceqw %gl, %b
                              jnz %m2l, {
                                %m2r:b = ceqw %gr, %a
                                %o2:l = select %m2r, 1, 0
                                ret %o2
                              }, { ret 0 }
                            }
                          }, {
                            %m2lb:b = ceqw %gl, %b
                            jnz %m2lb, {
                              %m2rb:b = ceqw %gr, %a
                              %o2b:l = select %m2rb, 1, 0
                              ret %o2b
                            }, { ret 0 }
                          }
                        }, { ret 0 }
                      }, { ret 0 }
                    }, { ret 0 }
                  }
                }
              }
            }
          }
        }
      }, { ret 0 }
    }, { ret 0 }
  }

@[expose] def waCheckAndFn : Fn :=
  ⟨"wa_check_and", [i64, i32, i32, i32], [i64], waCheckAndBody⟩

/-- Exact `CheckXorLit`: `w1 = a ∧ b`, `w2 = ¬a ∧ ¬b`, `res = ¬w1 ∧ ¬w2`. -/
@[expose] def waCheckXorBody : Func [i64, i32, i32, i32, i32, i32] [i64] :=
  tqbe(%aig:l, %res:w, %a:w, %b:w, %w1:w, %w2:w) -> l {
    %ok1:l = call $wa_check_and(%aig, %w1, %a, %b)
    %z1:b = ceql %ok1, 0
    jnz %z1, { ret 0 }, {
      %na:w = xor %a, 1
      %nb:w = xor %b, 1
      %ok2:l = call $wa_check_and(%aig, %w2, %na, %nb)
      %z2:b = ceql %ok2, 0
      jnz %z2, { ret 0 }, {
        %nw1:w = xor %w1, 1
        %nw2:w = xor %w2, 1
        %ok3:l = call $wa_check_and(%aig, %res, %nw1, %nw2)
        ret %ok3
      }
    }
  }

@[expose] def waCheckXorFn : Fn :=
  ⟨"wa_check_xor", [i64, i32, i32, i32, i32, i32], [i64], waCheckXorBody⟩

/-- Exact `CheckIteLit`: reads `w1 = aux[0]`, `w2 = aux[4]`. -/
@[expose] def waCheckIteBody : Func [i64, i32, i32, i32, i32, i64] [i64] :=
  tqbe(%aig:l, %c:w, %t:w, %f:w, %res:w, %aux:l) -> l {
    %tfEq:b = ceqw %t, %f
    jnz %tfEq, {
      %rtEq:b = ceqw %res, %t
      jnz %rtEq, {
        %mag:w = load %aig
        %isCec:b = ceqw %mag, 0x32434543
        %pI:l = add %aig, 4
        %w4:w = load %pI
        %pL:l = add %aig, 8
        %w8:w = load %pL
        %pO:l = add %aig, 12
        %w12:w = load %pO
        %pA:l = add %aig, 16
        %w16:w = load %pA
        %nI32:w = select %isCec, 0, %w4
        %nG32:w = select %isCec, %w12, %w16
        %nI:l = extuw %nI32
        %nL:l = extuw %w8
        %nG:l = extuw %nG32
        %il:l = add %nI, %nL
        %na:l = add %il, 1
        %tot:l = add %na, %nG
        %vt32:w = shr %t, 1
        %vt:l = extuw %vt32
        %tOk:b = cultl %vt, %tot
        %o:l = select %tOk, 1, 0
        ret %o
      }, { ret 0 }
    }, {
      %w1:w = load %aux
      %p2:l = add %aux, 4
      %w2:w = load %p2
      %ok1:l = call $wa_check_and(%aig, %w1, %c, %t)
      %z1:b = ceql %ok1, 0
      jnz %z1, { ret 0 }, {
        %nc:w = xor %c, 1
        %ok2:l = call $wa_check_and(%aig, %w2, %nc, %f)
        %z2:b = ceql %ok2, 0
        jnz %z2, { ret 0 }, {
          %nres:w = xor %res, 1
          %nw1:w = xor %w1, 1
          %nw2:w = xor %w2, 1
          %ok3:l = call $wa_check_and(%aig, %nres, %nw1, %nw2)
          ret %ok3
        }
      }
    }
  }

@[expose] def waCheckIteFn : Fn :=
  ⟨"wa_check_ite", [i64, i32, i32, i32, i32, i64], [i64], waCheckIteBody⟩

/-- Exact `CheckFaLit`: reads `[w1, w2, axb, w3, w4, ab, cAxb, cout]` at `aux[0..28]`. -/
@[expose] def waCheckFaBody : Func [i64, i32, i32, i32, i32, i64] [i64] :=
  tqbe(%aig:l, %a:w, %b:w, %cin:w, %sum:w, %aux:l) -> l {
    %w1:w = load %aux
    %p1:l = add %aux, 4
    %w2:w = load %p1
    %p2:l = add %aux, 8
    %axb:w = load %p2
    %p3:l = add %aux, 12
    %w3:w = load %p3
    %p4:l = add %aux, 16
    %w4:w = load %p4
    %p5:l = add %aux, 20
    %ab:w = load %p5
    %p6:l = add %aux, 24
    %cAxb:w = load %p6
    %p7:l = add %aux, 28
    %cout:w = load %p7
    %ok1:l = call $wa_check_xor(%aig, %axb, %a, %b, %w1, %w2)
    %z1:b = ceql %ok1, 0
    jnz %z1, { ret 0 }, {
      %ok2:l = call $wa_check_xor(%aig, %sum, %axb, %cin, %w3, %w4)
      %z2:b = ceql %ok2, 0
      jnz %z2, { ret 0 }, {
        %ok3:l = call $wa_check_and(%aig, %ab, %a, %b)
        %z3:b = ceql %ok3, 0
        jnz %z3, { ret 0 }, {
          %ok4:l = call $wa_check_and(%aig, %cAxb, %axb, %cin)
          %z4:b = ceql %ok4, 0
          jnz %z4, { ret 0 }, {
            %ncout:w = xor %cout, 1
            %nab:w = xor %ab, 1
            %ncAxb:w = xor %cAxb, 1
            %ok5:l = call $wa_check_and(%aig, %ncout, %nab, %ncAxb)
            ret %ok5
          }
        }
      }
    }
  }

@[expose] def waCheckFaFn : Fn :=
  ⟨"wa_check_fa", [i64, i32, i32, i32, i32, i64], [i64], waCheckFaBody⟩

/-! ## 2. Compound Operation Checkers (`add`/`sub`, `ult`/`slt`, `eq`, `shift`, `mul`) -/

/-- Ripple-carry adder/subtractor checker (`w = wAndSub >>> 1`, `isSub = wAndSub &&& 1`). -/
@[expose] def waCheckAddSubBody : Func [i64, i64, i64, i64, i64, i64] [i64] :=
  tqbe(%aig:l, %aPtr:l, %bPtr:l, %outPtr:l, %aux:l, %wAndSub:l) -> l {
    %w:l = shr %wAndSub, 1
    %w0:b = ceql %w, 0
    jnz %w0, { ret 1 }, {
      %isSub:l = and %wAndSub, 1
      %isSubW:w = trunc %isSub
      loop @lp(%j:l = 0, %cin:w = %isSubW) -> @done() {
        %j4:l = shl %j, 2
        %pa:l = add %aPtr, %j4
        %al:w = load %pa
        %pb:l = add %bPtr, %j4
        %blRaw:w = load %pb
        %bl:w = xor %blRaw, %isSubW
        %po:l = add %outPtr, %j4
        %sl:w = load %po
        %j32:l = shl %j, 5
        %faAux:l = add %aux, %j32
        %ok:l = call $wa_check_fa(%aig, %al, %bl, %cin, %sl, %faAux)
        %z:b = ceql %ok, 0
        jnz %z, { ret 0 }, {
          %pc:l = add %faAux, 28
          %cout:w = load %pc
          %j1:l = add %j, 1
          %more:b = cultl %j1, %w
          jnz %more, continue @lp(%j1, %cout), break @done()
        }
      }
      ret 1
    }
  }

@[expose] def waCheckAddSubFn : Fn :=
  ⟨"wa_check_addsub", [i64, i64, i64, i64, i64, i64], [i64], waCheckAddSubBody⟩

/-- Unsigned/signed less-than checker (`w = wAndSlt >>> 1`, `isSlt = wAndSlt &&& 1`). -/
@[expose] def waCheckCmpBody : Func [i64, i64, i64, i64, i64, i64] [i64] :=
  tqbe(%aig:l, %aPtr:l, %bPtr:l, %outPtr:l, %aux:l, %wAndSlt:l) -> l {
    %w:l = shr %wAndSlt, 1
    %outLit:w = load %outPtr
    %w0:b = ceql %w, 0
    jnz %w0, {
      %z0:b = ceqw %outLit, 0
      %o0:l = select %z0, 1, 0
      ret %o0
    }, {
      %isSlt:l = and %wAndSlt, 1
      %wm1:l = sub %w, 1
      loop @lp(%j:l = 0, %cin:w = 1) -> @done(%finalC:w) {
        %j4:l = shl %j, 2
        %pa:l = add %aPtr, %j4
        %al0:w = load %pa
        %pb:l = add %bPtr, %j4
        %bl0:w = load %pb
        %isLast:b = ceql %j, %wm1
        %lastL:l = select %isLast, 1, 0
        %doFlip:l = and %isSlt, %lastL
        %flipW:w = trunc %doFlip
        %al:w = xor %al0, %flipW
        %bl1:w = xor %bl0, %flipW
        %bl:w = xor %bl1, 1
        %j36:l = mul %j, 36
        %base:l = add %aux, %j36
        %ps:l = add %base, 28
        %sl:w = load %ps
        %pc:l = add %base, 32
        %cout:w = load %pc
        -- Note: `wa_check_fa` reads `cout` at `base+28`; check FA inline with `sum` at `base+28`,
        -- `cout` at `base+32`: pass `[w1..cAxb]` at `base+0..24` via 4 calls!
        %w1:w = load %base
        %p1:l = add %base, 4
        %w2:w = load %p1
        %p2:l = add %base, 8
        %axb:w = load %p2
        %p3:l = add %base, 12
        %w3:w = load %p3
        %p4:l = add %base, 16
        %w4:w = load %p4
        %p5:l = add %base, 20
        %ab:w = load %p5
        %p6:l = add %base, 24
        %cAxb:w = load %p6
        %ok1:l = call $wa_check_xor(%aig, %axb, %al, %bl, %w1, %w2)
        %z1:b = ceql %ok1, 0
        jnz %z1, { ret 0 }, {
          %ok2:l = call $wa_check_xor(%aig, %sl, %axb, %cin, %w3, %w4)
          %z2:b = ceql %ok2, 0
          jnz %z2, { ret 0 }, {
            %ok3:l = call $wa_check_and(%aig, %ab, %al, %bl)
            %z3:b = ceql %ok3, 0
            jnz %z3, { ret 0 }, {
              %ok4:l = call $wa_check_and(%aig, %cAxb, %axb, %cin)
              %z4:b = ceql %ok4, 0
              jnz %z4, { ret 0 }, {
                %ncout:w = xor %cout, 1
                %nab:w = xor %ab, 1
                %ncAxb:w = xor %cAxb, 1
                %ok5:l = call $wa_check_and(%aig, %ncout, %nab, %ncAxb)
                %z5:b = ceql %ok5, 0
                jnz %z5, { ret 0 }, {
                  %j1:l = add %j, 1
                  %more:b = cultl %j1, %w
                  jnz %more, continue @lp(%j1, %cout), break @done(%cout)
                }
              }
            }
          }
        }
      }
      %expOut:w = xor %finalC, 1
      %eqOut:b = ceqw %outLit, %expOut
      %res:l = select %eqOut, 1, 0
      ret %res
    }
  }

@[expose] def waCheckCmpFn : Fn :=
  ⟨"wa_check_cmp", [i64, i64, i64, i64, i64, i64], [i64], waCheckCmpBody⟩

/-- Equality reduction checker (`eq w a b`). -/
@[expose] def waCheckEqBody : Func [i64, i64, i64, i64, i64, i64] [i64] :=
  tqbe(%aig:l, %aPtr:l, %bPtr:l, %outPtr:l, %aux:l, %w:l) -> l {
    %outLit:w = load %outPtr
    %w0:b = ceql %w, 0
    jnz %w0, {
      %eq1:b = ceqw %outLit, 1
      %o0:l = select %eq1, 1, 0
      ret %o0
    }, {
      loop @lp(%j:l = 0, %acc:w = 1) -> @done(%finalAcc:w) {
        %j4:l = shl %j, 2
        %pa:l = add %aPtr, %j4
        %al:w = load %pa
        %pb:l = add %bPtr, %j4
        %bl:w = load %pb
        %j16:l = shl %j, 4
        %base:l = add %aux, %j16
        %w1:w = load %base
        %p1:l = add %base, 4
        %w2:w = load %p1
        %p2:l = add %base, 8
        %xj:w = load %p2
        %p3:l = add %base, 12
        %acc1:w = load %p3
        %ok1:l = call $wa_check_xor(%aig, %xj, %al, %bl, %w1, %w2)
        %z1:b = ceql %ok1, 0
        jnz %z1, { ret 0 }, {
          %nxj:w = xor %xj, 1
          %ok2:l = call $wa_check_and(%aig, %acc1, %acc, %nxj)
          %z2:b = ceql %ok2, 0
          jnz %z2, { ret 0 }, {
            %j1:l = add %j, 1
            %more:b = cultl %j1, %w
            jnz %more, continue @lp(%j1, %acc1), break @done(%acc1)
          }
        }
      }
      %eqOut:b = ceqw %outLit, %finalAcc
      %res:l = select %eqOut, 1, 0
      ret %res
    }
  }

@[expose] def waCheckEqFn : Fn :=
  ⟨"wa_check_eq", [i64, i64, i64, i64, i64, i64], [i64], waCheckEqBody⟩

/-- Barrel-shifter checker (`w = packed &&& 0xFFFFFF`, `nw = (packed >>> 24) &&& 0xFFFFFF`,
`kind = packed >>> 48`: `0=shl`, `1=lshr`, `2=ashr`). -/
@[expose] def waCheckShiftBody : Func [i64, i64, i64, i64, i64, i64] [i64] :=
  tqbe(%aig:l, %aPtr:l, %sPtr:l, %outPtr:l, %aux:l, %packed:l) -> l {
    %w:l = and %packed, 0xFFFFFF
    %w0:b = ceql %w, 0
    jnz %w0, { ret 1 }, {
      %p24:l = shr %packed, 24
      %nw:l = and %p24, 0xFFFFFF
      %kind:l = shr %packed, 48
      %nw0:b = ceql %nw, 0
      jnz %nw0, {
        loop @cp0(%j:l = 0) -> @cp0Done() {
          %j4:l = shl %j, 2
          %pa:l = add %aPtr, %j4
          %al:w = load %pa
          %po:l = add %outPtr, %j4
          %ol:w = load %po
          %eq:b = ceqw %ol, %al
          jnz %eq, {
            %j1:l = add %j, 1
            %more:b = cultl %j1, %w
            jnz %more, continue @cp0(%j1), break @cp0Done()
          }, { ret 0 }
        }
        ret 1
      }, {
        %w4:l = shl %w, 2
        %stageBytes:l = mul %w, 12
        %wm1:l = sub %w, 1
        %wm1_4:l = shl %wm1, 2
        loop @stg(%p:l = 0, %curPtr:l = %aPtr) -> @stgDone(%lastPtr:l) {
          %p4:l = shl %p, 2
          %psp:l = add %sPtr, %p4
          %sp:w = load %psp
          %pSmall:b = cultl %p, 24
          %sh1:l = shl 1, %p
          %step:l = select %pSmall, %sh1, %w
          %pOff:l = mul %p, %stageBytes
          %nxtPtr:l = add %aux, %pOff
          %muxAuxBase:l = add %nxtPtr, %w4
          %pSign:l = add %curPtr, %wm1_4
          %signLit:w = load %pSign
          loop @bit(%j:l = 0) -> @bitDone() {
            %j4:l = shl %j, 2
            %pc:l = add %curPtr, %j4
            %curJ:w = load %pc
            %pn:l = add %nxtPtr, %j4
            %nxtJ:w = load %pn
            %j8:l = shl %j, 3
            %bitAux:l = add %muxAuxBase, %j8
            %isShl:b = ceql %kind, 0
            jnz %isShl, {
              %geS:b = culel %step, %j
              jnz %geS, {
                %srcIdx:l = sub %j, %step
                %src4:l = shl %srcIdx, 2
                %psrc:l = add %curPtr, %src4
                %shL:w = load %psrc
                %ok:l = call $wa_check_ite(%aig, %sp, %shL, %curJ, %nxtJ, %bitAux)
                %z:b = ceql %ok, 0
                jnz %z, { ret 0 }, {
                  %j1:l = add %j, 1
                  %more:b = cultl %j1, %w
                  jnz %more, continue @bit(%j1), break @bitDone()
                }
              }, {
                %ok:l = call $wa_check_ite(%aig, %sp, 0:w, %curJ, %nxtJ, %bitAux)
                %z:b = ceql %ok, 0
                jnz %z, { ret 0 }, {
                  %j1:l = add %j, 1
                  %more:b = cultl %j1, %w
                  jnz %more, continue @bit(%j1), break @bitDone()
                }
              }
            }, {
              %jps:l = add %j, %step
              %inW:b = cultl %jps, %w
              jnz %inW, {
                %src4:l = shl %jps, 2
                %psrc:l = add %curPtr, %src4
                %shL:w = load %psrc
                %ok:l = call $wa_check_ite(%aig, %sp, %shL, %curJ, %nxtJ, %bitAux)
                %z:b = ceql %ok, 0
                jnz %z, { ret 0 }, {
                  %j1:l = add %j, 1
                  %more:b = cultl %j1, %w
                  jnz %more, continue @bit(%j1), break @bitDone()
                }
              }, {
                %isLshr:b = ceql %kind, 1
                %fill:w = select %isLshr, 0, %signLit
                %ok:l = call $wa_check_ite(%aig, %sp, %fill, %curJ, %nxtJ, %bitAux)
                %z:b = ceql %ok, 0
                jnz %z, { ret 0 }, {
                  %j1:l = add %j, 1
                  %more:b = cultl %j1, %w
                  jnz %more, continue @bit(%j1), break @bitDone()
                }
              }
            }
          }
          %p1:l = add %p, 1
          %moreP:b = cultl %p1, %nw
          jnz %moreP, continue @stg(%p1, %nxtPtr), break @stgDone(%nxtPtr)
        }
        loop @cp(%j:l = 0) -> @cpDone() {
          %j4:l = shl %j, 2
          %pl:l = add %lastPtr, %j4
          %ll:w = load %pl
          %po:l = add %outPtr, %j4
          %ol:w = load %po
          %eq:b = ceqw %ol, %ll
          jnz %eq, {
            %j1:l = add %j, 1
            %more:b = cultl %j1, %w
            jnz %more, continue @cp(%j1), break @cpDone()
          }, { ret 0 }
        }
        ret 1
      }
    }
  }

@[expose] def waCheckShiftFn : Fn :=
  ⟨"wa_check_shift", [i64, i64, i64, i64, i64, i64], [i64], waCheckShiftBody⟩

/-- Shift-and-add multiplier checker (`mul w a b`). -/
@[expose] def waCheckMulBody : Func [i64, i64, i64, i64, i64, i64] [i64] :=
  tqbe(%aig:l, %aPtr:l, %bPtr:l, %outPtr:l, %aux:l, %w:l) -> l {
    %w0:b = ceql %w, 0
    jnz %w0, { ret 1 }, {
      %w4:l = shl %w, 2
      %w12:l = mul %w, 12
      %w48:l = mul %w, 48
      %b0:w = load %bPtr
      %aux0Mux:l = add %aux, %w4
      loop @st0(%j:l = 0) -> @st0Done() {
        %j4:l = shl %j, 2
        %pa:l = add %aPtr, %j4
        %al:w = load %pa
        %pr:l = add %aux, %j4
        %rl:w = load %pr
        %j8:l = shl %j, 3
        %ba:l = add %aux0Mux, %j8
        %ok:l = call $wa_check_ite(%aig, %b0, %al, 0:w, %rl, %ba)
        %z:b = ceql %ok, 0
        jnz %z, { ret 0 }, {
          %j1:l = add %j, 1
          %more:b = cultl %j1, %w
          jnz %more, continue @st0(%j1), break @st0Done()
        }
      }
      %w1:b = ceql %w, 1
      jnz %w1, {
        loop @cp1(%j:l = 0) -> @cp1Done() {
          %j4:l = shl %j, 2
          %pl:l = add %aux, %j4
          %ll:w = load %pl
          %po:l = add %outPtr, %j4
          %ol:w = load %po
          %eq:b = ceqw %ol, %ll
          jnz %eq, {
            %j1:l = add %j, 1
            %more:b = cultl %j1, %w
            jnz %more, continue @cp1(%j1), break @cp1Done()
          }, { ret 0 }
        }
        ret 1
      }, {
        %w2:l = shl %w, 1
        %stgBase0:l = add %aux, %w12
        loop @stg(%k:l = 1, %prevAcc:l = %aux) -> @stgDone(%finalAcc:l) {
          %km1:l = sub %k, 1
          %kOff:l = mul %km1, %w48
          %termPtr:l = add %stgBase0, %kOff
          %muxAux:l = add %termPtr, %w4
          %nextAcc:l = add %termPtr, %w12
          %addAux:l = add %nextAcc, %w4
          %k4:l = shl %k, 2
          %pbk:l = add %bPtr, %k4
          %bk:w = load %pbk
          loop @tm(%j:l = 0) -> @tmDone() {
            %j4:l = shl %j, 2
            %pt:l = add %termPtr, %j4
            %tl:w = load %pt
            %j8:l = shl %j, 3
            %ba:l = add %muxAux, %j8
            %geK:b = culel %k, %j
            jnz %geK, {
              %srcIdx:l = sub %j, %k
              %src4:l = shl %srcIdx, 2
              %pa:l = add %aPtr, %src4
              %al:w = load %pa
              %ok:l = call $wa_check_ite(%aig, %bk, %al, 0:w, %tl, %ba)
              %z:b = ceql %ok, 0
              jnz %z, { ret 0 }, {
                %j1:l = add %j, 1
                %more:b = cultl %j1, %w
                jnz %more, continue @tm(%j1), break @tmDone()
              }
            }, {
              %ok:l = call $wa_check_ite(%aig, %bk, 0:w, 0:w, %tl, %ba)
              %z:b = ceql %ok, 0
              jnz %z, { ret 0 }, {
                %j1:l = add %j, 1
                %more:b = cultl %j1, %w
                jnz %more, continue @tm(%j1), break @tmDone()
              }
            }
          }
          %okAdd:l = call $wa_check_addsub(%aig, %prevAcc, %termPtr, %nextAcc, %addAux, %w2)
          %zAdd:b = ceql %okAdd, 0
          jnz %zAdd, { ret 0 }, {
            %k1:l = add %k, 1
            %moreK:b = cultl %k1, %w
            jnz %moreK, continue @stg(%k1, %nextAcc), break @stgDone(%nextAcc)
          }
        }
        loop @cp(%j:l = 0) -> @cpDone() {
          %j4:l = shl %j, 2
          %pl:l = add %finalAcc, %j4
          %ll:w = load %pl
          %po:l = add %outPtr, %j4
          %ol:w = load %po
          %eq:b = ceqw %ol, %ll
          jnz %eq, {
            %j1:l = add %j, 1
            %more:b = cultl %j1, %w
            jnz %more, continue @cp(%j1), break @cpDone()
          }, { ret 0 }
        }
        ret 1
      }
    }
  }

@[expose] def waCheckMulFn : Fn :=
  ⟨"wa_check_mul", [i64, i64, i64, i64, i64, i64], [i64], waCheckMulBody⟩

/-! ## 3. Structural Checkers (`aig_wf`, `slots_io`, `wire_op`, `gate_op`, `check_word_aig`) -/

/-- Check topological well-formedness (`< nAtoms + i`, `gl ≤ gr`) of `WAG1` gates and bounds on
`latchNext` and `outs`. -/
@[expose] def waCheckAigWfBody : Func [i64] [i64] :=
  tqbe(%aig:l) -> l {
    %pI:l = add %aig, 4
    %nI32:w = load %pI
    %nI:l = extuw %nI32
    %pL:l = add %aig, 8
    %nL32:w = load %pL
    %nL:l = extuw %nL32
    %pO:l = add %aig, 12
    %nO32:w = load %pO
    %nO:l = extuw %nO32
    %pA:l = add %aig, 16
    %nG32:w = load %pA
    %nG:l = extuw %nG32
    %il:l = add %nI, %nL
    %nAtoms:l = add %il, 1
    %total:l = add %nAtoms, %nG
    %gBase:l = add %aig, 20
    %g0:b = ceql %nG, 0
    jnz %g0, {
      %nextBase0:l = add %aig, 20
      %l0:b = ceql %nL, 0
      jnz %l0, {
        %o0:b = ceql %nO, 0
        jnz %o0, { ret 1 }, {
          loop @oc0(%j:l = 0) -> @oc0Done() {
            %j4:l = shl %j, 2
            %po:l = add %nextBase0, %j4
            %ol:w = load %po
            %vo32:w = shr %ol, 1
            %vo:l = extuw %vo32
            %ok:b = cultl %vo, %total
            jnz %ok, {
              %j1:l = add %j, 1
              %more:b = cultl %j1, %nO
              jnz %more, continue @oc0(%j1), break @oc0Done()
            }, { ret 0 }
          }
          ret 1
        }
      }, {
        loop @lc0(%j:l = 0) -> @lc0Done() {
          %j4:l = shl %j, 2
          %pl:l = add %nextBase0, %j4
          %ll:w = load %pl
          %vl32:w = shr %ll, 1
          %vl:l = extuw %vl32
          %ok:b = cultl %vl, %total
          jnz %ok, {
            %j1:l = add %j, 1
            %more:b = cultl %j1, %nL
            jnz %more, continue @lc0(%j1), break @lc0Done()
          }, { ret 0 }
        }
        %nL4:l = shl %nL, 2
        %outBase0:l = add %nextBase0, %nL4
        %o0b:b = ceql %nO, 0
        jnz %o0b, { ret 1 }, {
          loop @oc0b(%j:l = 0) -> @oc0bDone() {
            %j4:l = shl %j, 2
            %po:l = add %outBase0, %j4
            %ol:w = load %po
            %vo32:w = shr %ol, 1
            %vo:l = extuw %vo32
            %ok:b = cultl %vo, %total
            jnz %ok, {
              %j1:l = add %j, 1
              %more:b = cultl %j1, %nO
              jnz %more, continue @oc0b(%j1), break @oc0bDone()
            }, { ret 0 }
          }
          ret 1
        }
      }
    }, {
      loop @gc(%i:l = 0) -> @gcDone() {
        %i8:l = shl %i, 3
        %gp0:l = add %gBase, %i8
        %gl:w = load %gp0
        %gp1:l = add %gp0, 4
        %gr:w = load %gp1
        %lim:l = add %nAtoms, %i
        %vl32:w = shr %gl, 1
        %vl:l = extuw %vl32
        %vr32:w = shr %gr, 1
        %vr:l = extuw %vr32
        %lOk:b = cultl %vl, %lim
        jnz %lOk, {
          %rOk:b = cultl %vr, %lim
          jnz %rOk, {
            %sOk:b = culew %gl, %gr
            jnz %sOk, {
              %i1:l = add %i, 1
              %more:b = cultl %i1, %nG
              jnz %more, continue @gc(%i1), break @gcDone()
            }, { ret 0 }
          }, { ret 0 }
        }, { ret 0 }
      }
      %nG8:l = shl %nG, 3
      %nextBase:l = add %gBase, %nG8
      %nL4:l = shl %nL, 2
      %outBase:l = add %nextBase, %nL4
      %l0:b = ceql %nL, 0
      jnz %l0, {
        %o0:b = ceql %nO, 0
        jnz %o0, { ret 1 }, {
          loop @oc1(%j:l = 0) -> @oc1Done() {
            %j4:l = shl %j, 2
            %po:l = add %outBase, %j4
            %ol:w = load %po
            %vo32:w = shr %ol, 1
            %vo:l = extuw %vo32
            %ok:b = cultl %vo, %total
            jnz %ok, {
              %j1:l = add %j, 1
              %more:b = cultl %j1, %nO
              jnz %more, continue @oc1(%j1), break @oc1Done()
            }, { ret 0 }
          }
          ret 1
        }
      }, {
        loop @lc(%j:l = 0) -> @lcDone() {
          %j4:l = shl %j, 2
          %pl:l = add %nextBase, %j4
          %ll:w = load %pl
          %vl32:w = shr %ll, 1
          %vl:l = extuw %vl32
          %ok:b = cultl %vl, %total
          jnz %ok, {
            %j1:l = add %j, 1
            %more:b = cultl %j1, %nL
            jnz %more, continue @lc(%j1), break @lcDone()
          }, { ret 0 }
        }
        %o0b:b = ceql %nO, 0
        jnz %o0b, { ret 1 }, {
          loop @oc2(%j:l = 0) -> @oc2Done() {
            %j4:l = shl %j, 2
            %po:l = add %outBase, %j4
            %ol:w = load %po
            %vo32:w = shr %ol, 1
            %vo:l = extuw %vo32
            %ok:b = cultl %vo, %total
            jnz %ok, {
              %j1:l = add %j, 1
              %more:b = cultl %j1, %nO
              jnz %more, continue @oc2(%j1), break @oc2Done()
            }, { ret 0 }
          }
          ret 1
        }
      }
    }
  }

@[expose] def waCheckAigWfFn : Fn :=
  ⟨"wa_check_aig_wf", [i64], [i64], waCheckAigWfBody⟩

/-- Check `In` slots `0 .. nInS-1` map to PI atoms `2*(1 + bit)` with `In.sum == nIn`. -/
@[expose] def waCheckInSlotsBody : Func [i64, i64, i64] [i64] :=
  tqbe(%aig:l, %word:l, %wit:l) -> l {
    %pAI:l = add %aig, 4
    %nIn32:w = load %pAI
    %nIn:l = extuw %nIn32
    %pWInS:l = add %word, 4
    %nInS32:w = load %pWInS
    %nInS:l = extuw %nInS32
    %inS0:b = ceql %nInS, 0
    jnz %inS0, {
      %inB0:b = ceql %nIn, 0
      %res0:l = select %inB0, 1, 0
      ret %res0
    }, {
      %pSlots:l = add %wit, 4
      %nSlots32:w = load %pSlots
      %nSlots:l = extuw %nSlots32
      %pSL:l = add %wit, 8
      %nSL32:w = load %pSL
      %nSL:l = extuw %nSL32
      %metaBase:l = add %wit, 16
      %metaBytes:l = mul %nSlots, 12
      %slBase:l = add %metaBase, %metaBytes
      %inWBase:l = add %word, 32
      loop @inLp(%k:l = 0, %bit:l = 0) -> @inDone(%endInBit:l) {
        %k4:l = shl %k, 2
        %pw:l = add %inWBase, %k4
        %w32:w = load %pw
        %w:l = extuw %w32
        %k12:l = mul %k, 12
        %pm:l = add %metaBase, %k12
        %off32:w = load %pm
        %off:l = extuw %off32
        %pm4:l = add %pm, 4
        %sw32:w = load %pm4
        %sw:l = extuw %sw32
        %wEq:b = ceql %sw, %w
        jnz %wEq, {
          %endO:l = add %off, %w
          %oFit:b = culel %endO, %nSL
          jnz %oFit, {
            %endB:l = add %bit, %w
            %bFit:b = culel %endB, %nIn
            jnz %bFit, {
              %w0:b = ceql %w, 0
              jnz %w0, {
                %k1:l = add %k, 1
                %moreK:b = cultl %k1, %nInS
                jnz %moreK, continue @inLp(%k1, %endB), break @inDone(%endB)
              }, {
                loop @inBit(%j:l = 0) -> @inBitDone() {
                  %oj:l = add %off, %j
                  %oj4:l = shl %oj, 2
                  %pl:l = add %slBase, %oj4
                  %lit:w = load %pl
                  %bj:l = add %bit, %j
                  %atom:l = add 1, %bj
                  %exp64:l = shl %atom, 1
                  %exp:w = trunc %exp64
                  %eq:b = ceqw %lit, %exp
                  jnz %eq, {
                    %j1:l = add %j, 1
                    %moreJ:b = cultl %j1, %w
                    jnz %moreJ, continue @inBit(%j1), break @inBitDone()
                  }, { ret 0 }
                }
                %k1:l = add %k, 1
                %moreK:b = cultl %k1, %nInS
                jnz %moreK, continue @inLp(%k1, %endB), break @inDone(%endB)
              }
            }, { ret 0 }
          }, { ret 0 }
        }, { ret 0 }
      }
      %inSumOk:b = ceql %endInBit, %nIn
      %res:l = select %inSumOk, 1, 0
      ret %res
    }
  }

@[expose] def waCheckInSlotsFn : Fn :=
  ⟨"wa_check_in_slots", [i64, i64, i64], [i64], waCheckInSlotsBody⟩

/-- Check `Reg` slots `nInS .. nInS+nRegS-1` map to Reg atoms `2*(1 + nIn + bit)` AND
`nextRegSlots` match `aig.latchNext` with `Reg.sum == nReg`. -/
@[expose] def waCheckRegSlotsBody : Func [i64, i64, i64] [i64] :=
  tqbe(%aig:l, %word:l, %wit:l) -> l {
    %pAI:l = add %aig, 4
    %nIn32:w = load %pAI
    %nIn:l = extuw %nIn32
    %pAL:l = add %aig, 8
    %nReg32:w = load %pAL
    %nReg:l = extuw %nReg32
    %pAA:l = add %aig, 16
    %nG32:w = load %pAA
    %nG:l = extuw %nG32
    %pWInS:l = add %word, 4
    %nInS32:w = load %pWInS
    %nInS:l = extuw %nInS32
    %pWRegS:l = add %word, 8
    %nRegS32:w = load %pWRegS
    %nRegS:l = extuw %nRegS32
    %regS0:b = ceql %nRegS, 0
    jnz %regS0, {
      %regB0:b = ceql %nReg, 0
      %res0:l = select %regB0, 1, 0
      ret %res0
    }, {
      %pWSt:l = add %word, 12
      %nSt32:w = load %pWSt
      %nSt:l = extuw %nSt32
      %pWOutS:l = add %word, 16
      %nOutS32:w = load %pWOutS
      %nOutS:l = extuw %nOutS32
      %pSlots:l = add %wit, 4
      %nSlots32:w = load %pSlots
      %nSlots:l = extuw %nSlots32
      %pSL:l = add %wit, 8
      %nSL32:w = load %pSL
      %nSL:l = extuw %nSL32
      %metaBase:l = add %wit, 16
      %metaBytes:l = mul %nSlots, 12
      %slBase:l = add %metaBase, %metaBytes
      %nInS4:l = shl %nInS, 2
      %inWBase:l = add %word, 32
      %regWBase:l = add %inWBase, %nInS4
      %nRegS4:l = shl %nRegS, 2
      %outWBase:l = add %regWBase, %nRegS4
      %nOutS4:l = shl %nOutS, 2
      %stmtBase:l = add %outWBase, %nOutS4
      %nSt20:l = mul %nSt, 20
      %nextSBase:l = add %stmtBase, %nSt20
      %gBase:l = add %aig, 20
      %nG8:l = shl %nG, 3
      %aigNextBase:l = add %gBase, %nG8
      loop @regLp(%k:l = 0, %bit:l = 0) -> @regDone(%endRB:l) {
        %k4:l = shl %k, 2
        %pw:l = add %regWBase, %k4
        %w32:w = load %pw
        %w:l = extuw %w32
        %rSlot:l = add %nInS, %k
        %r12:l = mul %rSlot, 12
        %pm:l = add %metaBase, %r12
        %off32:w = load %pm
        %off:l = extuw %off32
        %pm4:l = add %pm, 4
        %sw32:w = load %pm4
        %sw:l = extuw %sw32
        %wEq:b = ceql %sw, %w
        jnz %wEq, {
          %endO:l = add %off, %w
          %oFit:b = culel %endO, %nSL
          jnz %oFit, {
            %endB:l = add %bit, %w
            %bFit:b = culel %endB, %nReg
            jnz %bFit, {
              %ps:l = add %nextSBase, %k4
              %nsl32:w = load %ps
              %nsl:l = extuw %nsl32
              %nslOk:b = cultl %nsl, %nSlots
              jnz %nslOk, {
                %nsl12:l = mul %nsl, 12
                %pnm:l = add %metaBase, %nsl12
                %noff32:w = load %pnm
                %noff:l = extuw %noff32
                %pnm4:l = add %pnm, 4
                %nsw32:w = load %pnm4
                %nsw:l = extuw %nsw32
                %nwEq:b = ceql %nsw, %w
                jnz %nwEq, {
                  %nendO:l = add %noff, %w
                  %noFit:b = culel %nendO, %nSL
                  jnz %noFit, {
                    %w0:b = ceql %w, 0
                    jnz %w0, {
                      %k1:l = add %k, 1
                      %moreK:b = cultl %k1, %nRegS
                      jnz %moreK, continue @regLp(%k1, %endB), break @regDone(%endB)
                    }, {
                      loop @rBit(%j:l = 0) -> @rBitDone() {
                        %oj:l = add %off, %j
                        %oj4:l = shl %oj, 2
                        %pl:l = add %slBase, %oj4
                        %lit:w = load %pl
                        %bj:l = add %bit, %j
                        %ibj:l = add %nIn, %bj
                        %atom:l = add 1, %ibj
                        %exp64:l = shl %atom, 1
                        %exp:w = trunc %exp64
                        %eq1:b = ceqw %lit, %exp
                        jnz %eq1, {
                          %noj:l = add %noff, %j
                          %noj4:l = shl %noj, 2
                          %pnl:l = add %slBase, %noj4
                          %nlit:w = load %pnl
                          %bj4:l = shl %bj, 2
                          %pa:l = add %aigNextBase, %bj4
                          %alit:w = load %pa
                          %eq2:b = ceqw %alit, %nlit
                          jnz %eq2, {
                            %j1:l = add %j, 1
                            %moreJ:b = cultl %j1, %w
                            jnz %moreJ, continue @rBit(%j1), break @rBitDone()
                          }, { ret 0 }
                        }, { ret 0 }
                      }
                      %k1:l = add %k, 1
                      %moreK:b = cultl %k1, %nRegS
                      jnz %moreK, continue @regLp(%k1, %endB), break @regDone(%endB)
                    }
                  }, { ret 0 }
                }, { ret 0 }
              }, { ret 0 }
            }, { ret 0 }
          }, { ret 0 }
        }, { ret 0 }
      }
      %rSumOk:b = ceql %endRB, %nReg
      %res:l = select %rSumOk, 1, 0
      ret %res
    }
  }

@[expose] def waCheckRegSlotsFn : Fn :=
  ⟨"wa_check_reg_slots", [i64, i64, i64], [i64], waCheckRegSlotsBody⟩

/-- Check `outSlots` match `aig.outs` with `Out.sum == nOut`. -/
@[expose] def waCheckOutSlotsBody : Func [i64, i64, i64] [i64] :=
  tqbe(%aig:l, %word:l, %wit:l) -> l {
    %pAL:l = add %aig, 8
    %nReg32:w = load %pAL
    %nReg:l = extuw %nReg32
    %pAO:l = add %aig, 12
    %nOut32:w = load %pAO
    %nOut:l = extuw %nOut32
    %pAA:l = add %aig, 16
    %nG32:w = load %pAA
    %nG:l = extuw %nG32
    %pWOutS:l = add %word, 16
    %nOutS32:w = load %pWOutS
    %nOutS:l = extuw %nOutS32
    %outS0:b = ceql %nOutS, 0
    jnz %outS0, {
      %outB0:b = ceql %nOut, 0
      %res0:l = select %outB0, 1, 0
      ret %res0
    }, {
      %pWInS:l = add %word, 4
      %nInS32:w = load %pWInS
      %nInS:l = extuw %nInS32
      %pWRegS:l = add %word, 8
      %nRegS32:w = load %pWRegS
      %nRegS:l = extuw %nRegS32
      %pWSt:l = add %word, 12
      %nSt32:w = load %pWSt
      %nSt:l = extuw %nSt32
      %pSlots:l = add %wit, 4
      %nSlots32:w = load %pSlots
      %nSlots:l = extuw %nSlots32
      %pSL:l = add %wit, 8
      %nSL32:w = load %pSL
      %nSL:l = extuw %nSL32
      %metaBase:l = add %wit, 16
      %metaBytes:l = mul %nSlots, 12
      %slBase:l = add %metaBase, %metaBytes
      %inWBase:l = add %word, 32
      %nInS4:l = shl %nInS, 2
      %regWBase:l = add %inWBase, %nInS4
      %nRegS4:l = shl %nRegS, 2
      %outWBase:l = add %regWBase, %nRegS4
      %nOutS4:l = shl %nOutS, 2
      %stmtBase:l = add %outWBase, %nOutS4
      %nSt20:l = mul %nSt, 20
      %nextSBase:l = add %stmtBase, %nSt20
      %outSBase:l = add %nextSBase, %nRegS4
      %gBase:l = add %aig, 20
      %nG8:l = shl %nG, 3
      %aigNextBase:l = add %gBase, %nG8
      %nReg4:l = shl %nReg, 2
      %aigOutBase:l = add %aigNextBase, %nReg4
      loop @outLp(%k:l = 0, %bit:l = 0) -> @outDone(%endOB:l) {
        %k4:l = shl %k, 2
        %pw:l = add %outWBase, %k4
        %w32:w = load %pw
        %w:l = extuw %w32
        %ps:l = add %outSBase, %k4
        %sl32:w = load %ps
        %sl:l = extuw %sl32
        %slOk:b = cultl %sl, %nSlots
        jnz %slOk, {
          %sl12:l = mul %sl, 12
          %pm:l = add %metaBase, %sl12
          %off32:w = load %pm
          %off:l = extuw %off32
          %pm4:l = add %pm, 4
          %sw32:w = load %pm4
          %sw:l = extuw %sw32
          %wEq:b = ceql %sw, %w
          jnz %wEq, {
            %endO:l = add %off, %w
            %oFit:b = culel %endO, %nSL
            jnz %oFit, {
              %endB:l = add %bit, %w
              %bFit:b = culel %endB, %nOut
              jnz %bFit, {
                %w0:b = ceql %w, 0
                jnz %w0, {
                  %k1:l = add %k, 1
                  %moreK:b = cultl %k1, %nOutS
                  jnz %moreK, continue @outLp(%k1, %endB), break @outDone(%endB)
                }, {
                  loop @oBit(%j:l = 0) -> @oBitDone() {
                    %oj:l = add %off, %j
                    %oj4:l = shl %oj, 2
                    %pl:l = add %slBase, %oj4
                    %slit:w = load %pl
                    %bj:l = add %bit, %j
                    %bj4:l = shl %bj, 2
                    %pa:l = add %aigOutBase, %bj4
                    %alit:w = load %pa
                    %eq:b = ceqw %alit, %slit
                    jnz %eq, {
                      %j1:l = add %j, 1
                      %moreJ:b = cultl %j1, %w
                      jnz %moreJ, continue @oBit(%j1), break @oBitDone()
                    }, { ret 0 }
                  }
                  %k1:l = add %k, 1
                  %moreK:b = cultl %k1, %nOutS
                  jnz %moreK, continue @outLp(%k1, %endB), break @outDone(%endB)
                }
              }, { ret 0 }
            }, { ret 0 }
          }, { ret 0 }
        }, { ret 0 }
      }
      %oSumOk:b = ceql %endOB, %nOut
      %res:l = select %oSumOk, 1, 0
      ret %res
    }
  }

@[expose] def waCheckOutSlotsFn : Fn :=
  ⟨"wa_check_out_slots", [i64, i64, i64], [i64], waCheckOutSlotsBody⟩

/-- Combined `In`, `Reg`, and `Out` slot & IO checker. -/
@[expose] def waCheckSlotsIoBody : Func [i64, i64, i64] [i64] :=
  tqbe(%aig:l, %word:l, %wit:l) -> l {
    %ok1:l = call $wa_check_in_slots(%aig, %word, %wit)
    %z1:b = ceql %ok1, 0
    jnz %z1, { ret 0 }, {
      %ok2:l = call $wa_check_reg_slots(%aig, %word, %wit)
      %z2:b = ceql %ok2, 0
      jnz %z2, { ret 0 }, {
        %ok3:l = call $wa_check_out_slots(%aig, %word, %wit)
        ret %ok3
      }
    }
  }

@[expose] def waCheckSlotsIoFn : Fn :=
  ⟨"wa_check_slots_io", [i64, i64, i64], [i64], waCheckSlotsIoBody⟩

/-- Check low wire ops (`const=0, not=1, extract=14, concat=15`). -/
@[expose] def waCheckWireLoBody : Func [i64, i64, i64, i64, i64, i64] [i64] :=
  tqbe(%word:l, %wit:l, %stOff:l, %slot:l, %outPtr:l, %outW:l) -> l {
    %pWInS:l = add %word, 4
    %nInS32:w = load %pWInS
    %nInS:l = extuw %nInS32
    %pWRegS:l = add %word, 8
    %nRegS32:w = load %pWRegS
    %nRegS:l = extuw %nRegS32
    %pWSt:l = add %word, 12
    %nSt32:w = load %pWSt
    %nSt:l = extuw %nSt32
    %pWOutS:l = add %word, 16
    %nOutS32:w = load %pWOutS
    %nOutS:l = extuw %nOutS32
    %pWC:l = add %word, 20
    %nC32:w = load %pWC
    %nConst:l = extuw %nC32
    %pSlots:l = add %wit, 4
    %nSlots32:w = load %pSlots
    %nSlots:l = extuw %nSlots32
    %metaBase:l = add %wit, 16
    %metaBytes:l = mul %nSlots, 12
    %slBase:l = add %metaBase, %metaBytes
    %stPtr:l = add %word, %stOff
    %tag32:w = load %stPtr
    %tag:l = extuw %tag32
    %pp0:l = add %stPtr, 4
    %p0_32:w = load %pp0
    %p0:l = extuw %p0_32
    %pp1:l = add %stPtr, 8
    %p1_32:w = load %pp1
    %p1:l = extuw %p1_32
    %pp2:l = add %stPtr, 12
    %p2_32:w = load %pp2
    %p2:l = extuw %p2_32
    %pp3:l = add %stPtr, 16
    %p3_32:w = load %pp3
    %p3:l = extuw %p3_32
    %t0:b = ceql %tag, 0
    jnz %t0, {
      %wEq:b = ceql %outW, %p0
      jnz %wEq, {
        %cEnd:l = add %p1, %p0
        %cFit:b = culel %cEnd, %nConst
        jnz %cFit, {
          %w0:b = ceql %p0, 0
          jnz %w0, { ret 1 }, {
            %s1:l = add %nInS, %nRegS
            %s2:l = add %s1, %nOutS
            %s2_4:l = shl %s2, 2
            %h1:l = add 32, %s2_4
            %st20:l = mul %nSt, 20
            %h2:l = add %h1, %st20
            %ro:l = add %nRegS, %nOutS
            %ro4:l = shl %ro, 2
            %cOff:l = add %h2, %ro4
            %cBase:l = add %word, %cOff
            loop @cLp(%j:l = 0) -> @cDone() {
              %cj:l = add %p1, %j
              %cj4:l = shl %cj, 2
              %pc:l = add %cBase, %cj4
              %bv:w = load %pc
              %bOk:b = culew %bv, 1
              jnz %bOk, {
                %j4:l = shl %j, 2
                %po:l = add %outPtr, %j4
                %ol:w = load %po
                %eq:b = ceqw %ol, %bv
                jnz %eq, {
                  %j1:l = add %j, 1
                  %more:b = cultl %j1, %p0
                  jnz %more, continue @cLp(%j1), break @cDone()
                }, { ret 0 }
              }, { ret 0 }
            }
            ret 1
          }
        }, { ret 0 }
      }, { ret 0 }
    }, {
      %t1:b = ceql %tag, 1
      jnz %t1, {
        %wEq:b = ceql %outW, %p0
        jnz %wEq, {
          %aLt:b = cultl %p1, %slot
          jnz %aLt, {
            %a12:l = mul %p1, 12
            %pam:l = add %metaBase, %a12
            %aOff32:w = load %pam
            %aOff:l = extuw %aOff32
            %pam4:l = add %pam, 4
            %aW32:w = load %pam4
            %aW:l = extuw %aW32
            %aWEq:b = ceql %aW, %p0
            jnz %aWEq, {
              %w0:b = ceql %p0, 0
              jnz %w0, { ret 1 }, {
                %aOff4:l = shl %aOff, 2
                %aPtr:l = add %slBase, %aOff4
                loop @nLp(%j:l = 0) -> @nDone() {
                  %j4:l = shl %j, 2
                  %pa:l = add %aPtr, %j4
                  %al:w = load %pa
                  %nal:w = xor %al, 1
                  %po:l = add %outPtr, %j4
                  %ol:w = load %po
                  %eq:b = ceqw %ol, %nal
                  jnz %eq, {
                    %j1:l = add %j, 1
                    %more:b = cultl %j1, %p0
                    jnz %more, continue @nLp(%j1), break @nDone()
                  }, { ret 0 }
                }
                ret 1
              }
            }, { ret 0 }
          }, { ret 0 }
        }, { ret 0 }
      }, {
        %t14:b = ceql %tag, 14
        jnz %t14, {
          %wEq:b = ceql %outW, %p2
          jnz %wEq, {
            %aLt:b = cultl %p3, %slot
            jnz %aLt, {
              %a12:l = mul %p3, 12
              %pam:l = add %metaBase, %a12
              %aOff32:w = load %pam
              %aOff:l = extuw %aOff32
              %pam4:l = add %pam, 4
              %aW32:w = load %pam4
              %aW:l = extuw %aW32
              %aWEq:b = ceql %aW, %p0
              jnz %aWEq, {
                %w0:b = ceql %p2, 0
                jnz %w0, { ret 1 }, {
                  %aOff4:l = shl %aOff, 2
                  %aPtr:l = add %slBase, %aOff4
                  loop @eLp(%j:l = 0) -> @eDone() {
                    %j4:l = shl %j, 2
                    %po:l = add %outPtr, %j4
                    %ol:w = load %po
                    %idx:l = add %p1, %j
                    %inA:b = cultl %idx, %p0
                    jnz %inA, {
                      %idx4:l = shl %idx, 2
                      %pa:l = add %aPtr, %idx4
                      %al:w = load %pa
                      %eq:b = ceqw %ol, %al
                      jnz %eq, {
                        %j1:l = add %j, 1
                        %more:b = cultl %j1, %p2
                        jnz %more, continue @eLp(%j1), break @eDone()
                      }, { ret 0 }
                    }, {
                      %eq0:b = ceqw %ol, 0
                      jnz %eq0, {
                        %j1:l = add %j, 1
                        %more:b = cultl %j1, %p2
                        jnz %more, continue @eLp(%j1), break @eDone()
                      }, { ret 0 }
                    }
                  }
                  ret 1
                }
              }, { ret 0 }
            }, { ret 0 }
          }, { ret 0 }
        }, {
          %t15:b = ceql %tag, 15
          jnz %t15, {
            %sumW:l = add %p0, %p1
            %wEq:b = ceql %outW, %sumW
            jnz %wEq, {
              %hiLt:b = cultl %p2, %slot
              jnz %hiLt, {
                %loLt:b = cultl %p3, %slot
                jnz %loLt, {
                  %h12:l = mul %p2, 12
                  %phm:l = add %metaBase, %h12
                  %hOff32:w = load %phm
                  %hOff:l = extuw %hOff32
                  %phm4:l = add %phm, 4
                  %hW32:w = load %phm4
                  %hW:l = extuw %hW32
                  %l12:l = mul %p3, 12
                  %plm:l = add %metaBase, %l12
                  %lOff32:w = load %plm
                  %lOff:l = extuw %lOff32
                  %plm4:l = add %plm, 4
                  %lW32:w = load %plm4
                  %lW:l = extuw %lW32
                  %hWEq:b = ceql %hW, %p0
                  jnz %hWEq, {
                    %lWEq:b = ceql %lW, %p1
                    jnz %lWEq, {
                      %w0:b = ceql %sumW, 0
                      jnz %w0, { ret 1 }, {
                        %hOff4:l = shl %hOff, 2
                        %hPtr:l = add %slBase, %hOff4
                        %lOff4:l = shl %lOff, 2
                        %lPtr:l = add %slBase, %lOff4
                        loop @catLp(%j:l = 0) -> @catDone() {
                          %j4:l = shl %j, 2
                          %po:l = add %outPtr, %j4
                          %ol:w = load %po
                          %inLo:b = cultl %j, %p1
                          jnz %inLo, {
                            %pl:l = add %lPtr, %j4
                            %ll:w = load %pl
                            %eq:b = ceqw %ol, %ll
                            jnz %eq, {
                              %j1:l = add %j, 1
                              %more:b = cultl %j1, %sumW
                              jnz %more, continue @catLp(%j1), break @catDone()
                            }, { ret 0 }
                          }, {
                            %hiIdx:l = sub %j, %p1
                            %hi4:l = shl %hiIdx, 2
                            %ph:l = add %hPtr, %hi4
                            %hl:w = load %ph
                            %eq:b = ceqw %ol, %hl
                            jnz %eq, {
                              %j1:l = add %j, 1
                              %more:b = cultl %j1, %sumW
                              jnz %more, continue @catLp(%j1), break @catDone()
                            }, { ret 0 }
                          }
                        }
                        ret 1
                      }
                    }, { ret 0 }
                  }, { ret 0 }
                }, { ret 0 }
              }, { ret 0 }
            }, { ret 0 }
          }, { ret 0 }
        }
      }
    }
  }

@[expose] def waCheckWireLoFn : Fn :=
  ⟨"wa_check_wire_lo", [i64, i64, i64, i64, i64, i64], [i64], waCheckWireLoBody⟩

/-- Check high wire ops (`zext=16, sext=17, rep=18`). -/
@[expose] def waCheckWireHiBody : Func [i64, i64, i64, i64, i64, i64] [i64] :=
  tqbe(%word:l, %wit:l, %stOff:l, %slot:l, %outPtr:l, %outW:l) -> l {
    %pSlots:l = add %wit, 4
    %nSlots32:w = load %pSlots
    %nSlots:l = extuw %nSlots32
    %metaBase:l = add %wit, 16
    %metaBytes:l = mul %nSlots, 12
    %slBase:l = add %metaBase, %metaBytes
    %stPtr:l = add %word, %stOff
    %tag32:w = load %stPtr
    %tag:l = extuw %tag32
    %pp0:l = add %stPtr, 4
    %p0_32:w = load %pp0
    %p0:l = extuw %p0_32
    %pp1:l = add %stPtr, 8
    %p1_32:w = load %pp1
    %p1:l = extuw %p1_32
    %pp2:l = add %stPtr, 12
    %p2_32:w = load %pp2
    %p2:l = extuw %p2_32
    %t16:b = ceql %tag, 16
            jnz %t16, {
              %wEq:b = ceql %outW, %p1
              jnz %wEq, {
                %aLt:b = cultl %p2, %slot
                jnz %aLt, {
                  %a12:l = mul %p2, 12
                  %pam:l = add %metaBase, %a12
                  %aOff32:w = load %pam
                  %aOff:l = extuw %aOff32
                  %pam4:l = add %pam, 4
                  %aW32:w = load %pam4
                  %aW:l = extuw %aW32
                  %aWEq:b = ceql %aW, %p0
                  jnz %aWEq, {
                    %w0:b = ceql %p1, 0
                    jnz %w0, { ret 1 }, {
                      %aOff4:l = shl %aOff, 2
                      %aPtr:l = add %slBase, %aOff4
                      loop @zLp(%j:l = 0) -> @zDone() {
                        %j4:l = shl %j, 2
                        %po:l = add %outPtr, %j4
                        %ol:w = load %po
                        %inA:b = cultl %j, %p0
                        jnz %inA, {
                          %pa:l = add %aPtr, %j4
                          %al:w = load %pa
                          %eq:b = ceqw %ol, %al
                          jnz %eq, {
                            %j1:l = add %j, 1
                            %more:b = cultl %j1, %p1
                            jnz %more, continue @zLp(%j1), break @zDone()
                          }, { ret 0 }
                        }, {
                          %eq0:b = ceqw %ol, 0
                          jnz %eq0, {
                            %j1:l = add %j, 1
                            %more:b = cultl %j1, %p1
                            jnz %more, continue @zLp(%j1), break @zDone()
                          }, { ret 0 }
                        }
                      }
                      ret 1
                    }
                  }, { ret 0 }
                }, { ret 0 }
              }, { ret 0 }
            }, {
              %t17:b = ceql %tag, 17
              jnz %t17, {
                %wEq:b = ceql %outW, %p1
                jnz %wEq, {
                  %aLt:b = cultl %p2, %slot
                  jnz %aLt, {
                    %a12:l = mul %p2, 12
                    %pam:l = add %metaBase, %a12
                    %aOff32:w = load %pam
                    %aOff:l = extuw %aOff32
                    %pam4:l = add %pam, 4
                    %aW32:w = load %pam4
                    %aW:l = extuw %aW32
                    %aWEq:b = ceql %aW, %p0
                    jnz %aWEq, {
                      %w0:b = ceql %p1, 0
                      jnz %w0, { ret 1 }, {
                        %aOff4:l = shl %aOff, 2
                        %aPtr:l = add %slBase, %aOff4
                        %aw0:b = ceql %p0, 0
                        jnz %aw0, {
                          loop @s0Lp(%j:l = 0) -> @s0Done() {
                            %j4:l = shl %j, 2
                            %po:l = add %outPtr, %j4
                            %ol:w = load %po
                            %eq0:b = ceqw %ol, 0
                            jnz %eq0, {
                              %j1:l = add %j, 1
                              %more:b = cultl %j1, %p1
                              jnz %more, continue @s0Lp(%j1), break @s0Done()
                            }, { ret 0 }
                          }
                          ret 1
                        }, {
                          %am1:l = sub %p0, 1
                          %am1_4:l = shl %am1, 2
                          %psgn:l = add %aPtr, %am1_4
                          %sgn:w = load %psgn
                          loop @sLp(%j:l = 0) -> @sDone() {
                            %j4:l = shl %j, 2
                            %po:l = add %outPtr, %j4
                            %ol:w = load %po
                            %inA:b = cultl %j, %p0
                            jnz %inA, {
                              %pa:l = add %aPtr, %j4
                              %al:w = load %pa
                              %eq:b = ceqw %ol, %al
                              jnz %eq, {
                                %j1:l = add %j, 1
                                %more:b = cultl %j1, %p1
                                jnz %more, continue @sLp(%j1), break @sDone()
                              }, { ret 0 }
                            }, {
                              %eqS:b = ceqw %ol, %sgn
                              jnz %eqS, {
                                %j1:l = add %j, 1
                                %more:b = cultl %j1, %p1
                                jnz %more, continue @sLp(%j1), break @sDone()
                              }, { ret 0 }
                            }
                          }
                          ret 1
                        }
                      }
                    }, { ret 0 }
                  }, { ret 0 }
                }, { ret 0 }
              }, {
                %t18:b = ceql %tag, 18
                jnz %t18, {
                  %prodW:l = mul %p0, %p1
                  %wEq:b = ceql %outW, %prodW
                  jnz %wEq, {
                    %aLt:b = cultl %p2, %slot
                    jnz %aLt, {
                      %a12:l = mul %p2, 12
                      %pam:l = add %metaBase, %a12
                      %aOff32:w = load %pam
                      %aOff:l = extuw %aOff32
                      %pam4:l = add %pam, 4
                      %aW32:w = load %pam4
                      %aW:l = extuw %aW32
                      %aWEq:b = ceql %aW, %p0
                      jnz %aWEq, {
                        %w0:b = ceql %prodW, 0
                        jnz %w0, { ret 1 }, {
                          %aOff4:l = shl %aOff, 2
                          %aPtr:l = add %slBase, %aOff4
                          loop @rLp(%r:l = 0) -> @rDone() {
                            %rBase:l = mul %r, %p0
                            loop @kLp(%k:l = 0) -> @kDone() {
                              %k4:l = shl %k, 2
                              %pa:l = add %aPtr, %k4
                              %al:w = load %pa
                              %rk:l = add %rBase, %k
                              %rk4:l = shl %rk, 2
                              %po:l = add %outPtr, %rk4
                              %ol:w = load %po
                              %eq:b = ceqw %ol, %al
                              jnz %eq, {
                                %k1:l = add %k, 1
                                %moreK:b = cultl %k1, %p0
                                jnz %moreK, continue @kLp(%k1), break @kDone()
                              }, { ret 0 }
                            }
                            %r1:l = add %r, 1
                            %moreR:b = cultl %r1, %p1
                            jnz %moreR, continue @rLp(%r1), break @rDone()
                          }
                          ret 1
                        }
                      }, { ret 0 }
                    }, { ret 0 }
                  }, { ret 0 }
                }, { ret 0 }
              }
            }
  }

@[expose] def waCheckWireHiFn : Fn :=
  ⟨"wa_check_wire_hi", [i64, i64, i64, i64, i64, i64], [i64], waCheckWireHiBody⟩

/-- Dispatch all 7 zero-gate wire ops (`0, 1, 14, 15` vs `16, 17, 18`). -/
@[expose] def waCheckWireOpBody : Func [i64, i64, i64, i64, i64, i64] [i64] :=
  tqbe(%word:l, %wit:l, %stOff:l, %slot:l, %outPtr:l, %outW:l) -> l {
    %stPtr:l = add %word, %stOff
    %tag32:w = load %stPtr
    %tag:l = extuw %tag32
    %isLo:b = culel %tag, 15
    jnz %isLo, {
      %ok:l = call $wa_check_wire_lo(%word, %wit, %stOff, %slot, %outPtr, %outW)
      ret %ok
    }, {
      %ok:l = call $wa_check_wire_hi(%word, %wit, %stOff, %slot, %outPtr, %outW)
      ret %ok
    }
  }

@[expose] def waCheckWireOpFn : Fn :=
  ⟨"wa_check_wire_op", [i64, i64, i64, i64, i64, i64], [i64], waCheckWireOpBody⟩

/-- Check high gate-emitting ops (`ite=19, shl=8, lshr=9, ashr=10, eq=11, ult=12, slt=13`). -/
@[expose] def waCheckGateHiBody : Func [i64, i64, i64, i64, i64, i64] [i64] :=
  tqbe(%aig:l, %word:l, %wit:l, %stOff:l, %slot:l, %outPtr:l) -> l {
    %pSlots:l = add %wit, 4
    %nSlots32:w = load %pSlots
    %nSlots:l = extuw %nSlots32
    %pSL:l = add %wit, 8
    %nSL32:w = load %pSL
    %nSL:l = extuw %nSL32
    %pAL:l = add %wit, 12
    %nAux32:w = load %pAL
    %nAux:l = extuw %nAux32
    %metaBase:l = add %wit, 16
    %metaBytes:l = mul %nSlots, 12
    %slBase:l = add %metaBase, %metaBytes
    %slBytes:l = shl %nSL, 2
    %auxBase:l = add %slBase, %slBytes
    %slot12:l = mul %slot, 12
    %pSm:l = add %metaBase, %slot12
    %pSm4:l = add %pSm, 4
    %outW32:w = load %pSm4
    %outW:l = extuw %outW32
    %pSm8:l = add %pSm, 8
    %ax0_32:w = load %pSm8
    %ax0:l = extuw %ax0_32
    %ax0_4:l = shl %ax0, 2
    %auxPtr:l = add %auxBase, %ax0_4
    %stPtr:l = add %word, %stOff
    %tag32:w = load %stPtr
    %tag:l = extuw %tag32
    %pp0:l = add %stPtr, 4
    %p0_32:w = load %pp0
    %p0:l = extuw %p0_32
    %pp1:l = add %stPtr, 8
    %p1_32:w = load %pp1
    %p1:l = extuw %p1_32
    %pp2:l = add %stPtr, 12
    %p2_32:w = load %pp2
    %p2:l = extuw %p2_32
    %pp3:l = add %stPtr, 16
    %p3_32:w = load %pp3
    %p3:l = extuw %p3_32
    -- Case 19: ite(w=p0, c=p1, t=p2, f=p3)
    %t19:b = ceql %tag, 19
    jnz %t19, {
      %wEq:b = ceql %outW, %p0
      jnz %wEq, {
        %cLt:b = cultl %p1, %slot
        jnz %cLt, {
          %tLt:b = cultl %p2, %slot
          jnz %tLt, {
            %fLt:b = cultl %p3, %slot
            jnz %fLt, {
              %c12:l = mul %p1, 12
              %pcm:l = add %metaBase, %c12
              %cOff32:w = load %pcm
              %cOff:l = extuw %cOff32
              %pcm4:l = add %pcm, 4
              %cW32:w = load %pcm4
              %cW:l = extuw %cW32
              %t12:l = mul %p2, 12
              %ptm:l = add %metaBase, %t12
              %tOff32:w = load %ptm
              %tOff:l = extuw %tOff32
              %ptm4:l = add %ptm, 4
              %tW32:w = load %ptm4
              %tW:l = extuw %tW32
              %f12:l = mul %p3, 12
              %pfm:l = add %metaBase, %f12
              %fOff32:w = load %pfm
              %fOff:l = extuw %fOff32
              %pfm4:l = add %pfm, 4
              %fW32:w = load %pfm4
              %fW:l = extuw %fW32
              %cWEq:b = ceql %cW, 1
              jnz %cWEq, {
                %tWEq:b = ceql %tW, %p0
                jnz %tWEq, {
                  %fWEq:b = ceql %fW, %p0
                  jnz %fWEq, {
                    %need:l = shl %p0, 1
                    %axEnd:l = add %ax0, %need
                    %axFit:b = culel %axEnd, %nAux
                    jnz %axFit, {
                      %w0:b = ceql %p0, 0
                      jnz %w0, { ret 1 }, {
                        %cOff4:l = shl %cOff, 2
                        %pc0:l = add %slBase, %cOff4
                        %c0:w = load %pc0
                        %tOff4:l = shl %tOff, 2
                        %tPtr:l = add %slBase, %tOff4
                        %fOff4:l = shl %fOff, 2
                        %fPtr:l = add %slBase, %fOff4
                        loop @iLp(%j:l = 0) -> @iDone() {
                          %j4:l = shl %j, 2
                          %pt:l = add %tPtr, %j4
                          %tl:w = load %pt
                          %pf:l = add %fPtr, %j4
                          %fl:w = load %pf
                          %po:l = add %outPtr, %j4
                          %ol:w = load %po
                          %j8:l = shl %j, 3
                          %ba:l = add %auxPtr, %j8
                          %ok:l = call $wa_check_ite(%aig, %c0, %tl, %fl, %ol, %ba)
                          %z:b = ceql %ok, 0
                          jnz %z, { ret 0 }, {
                            %j1:l = add %j, 1
                            %more:b = cultl %j1, %p0
                            jnz %more, continue @iLp(%j1), break @iDone()
                          }
                        }
                        ret 1
                      }
                    }, { ret 0 }
                  }, { ret 0 }
                }, { ret 0 }
              }, { ret 0 }
            }, { ret 0 }
          }, { ret 0 }
        }, { ret 0 }
      }, { ret 0 }
    }, {
      -- Cases 8, 9, 10: shl/lshr/ashr(w=p0, nw=p1, a=p2, s=p3)
      %ge8:b = culel 8, %tag
      jnz %ge8, {
        %le10:b = culel %tag, 10
        jnz %le10, {
          %wEq:b = ceql %outW, %p0
          jnz %wEq, {
            %wBd:b = cultl %p0, 0x1000000
            jnz %wBd, {
              %nwBd:b = cultl %p1, 0x1000000
              jnz %nwBd, {
                %aLt:b = cultl %p2, %slot
                jnz %aLt, {
                  %sLt:b = cultl %p3, %slot
                  jnz %sLt, {
                    %a12:l = mul %p2, 12
                    %pam:l = add %metaBase, %a12
                    %aOff32:w = load %pam
                    %aOff:l = extuw %aOff32
                    %pam4:l = add %pam, 4
                    %aW32:w = load %pam4
                    %aW:l = extuw %aW32
                    %s12:l = mul %p3, 12
                    %psm:l = add %metaBase, %s12
                    %sOff32:w = load %psm
                    %sOff:l = extuw %sOff32
                    %psm4:l = add %psm, 4
                    %sW32:w = load %psm4
                    %sW:l = extuw %sW32
                    %aWEq:b = ceql %aW, %p0
                    jnz %aWEq, {
                      %sWEq:b = ceql %sW, %p1
                      jnz %sWEq, {
                        %w3:l = mul %p0, 3
                        %need:l = mul %w3, %p1
                        %axEnd:l = add %ax0, %need
                        %axFit:b = culel %axEnd, %nAux
                        jnz %axFit, {
                          %aOff4:l = shl %aOff, 2
                          %aPtr:l = add %slBase, %aOff4
                          %sOff4:l = shl %sOff, 2
                          %sPtr:l = add %slBase, %sOff4
                          %kind:l = sub %tag, 8
                          %nw24:l = shl %p1, 24
                          %k48:l = shl %kind, 48
                          %pk1:l = or %p0, %nw24
                          %pk:l = or %pk1, %k48
                          %ok:l = call $wa_check_shift(%aig, %aPtr, %sPtr, %outPtr, %auxPtr, %pk)
                          ret %ok
                        }, { ret 0 }
                      }, { ret 0 }
                    }, { ret 0 }
                  }, { ret 0 }
                }, { ret 0 }
              }, { ret 0 }
            }, { ret 0 }
          }, { ret 0 }
        }, {
          -- Cases 11 (eq), 12 (ult), 13 (slt): all have outW=1, a=p1, b=p2, w=p0
          %wEq1:b = ceql %outW, 1
          jnz %wEq1, {
            %aLt:b = cultl %p1, %slot
            jnz %aLt, {
              %bLt:b = cultl %p2, %slot
              jnz %bLt, {
                %a12:l = mul %p1, 12
                %pam:l = add %metaBase, %a12
                %aOff32:w = load %pam
                %aOff:l = extuw %aOff32
                %pam4:l = add %pam, 4
                %aW32:w = load %pam4
                %aW:l = extuw %aW32
                %b12:l = mul %p2, 12
                %pbm:l = add %metaBase, %b12
                %bOff32:w = load %pbm
                %bOff:l = extuw %bOff32
                %pbm4:l = add %pbm, 4
                %bW32:w = load %pbm4
                %bW:l = extuw %bW32
                %aWEq:b = ceql %aW, %p0
                jnz %aWEq, {
                  %bWEq:b = ceql %bW, %p0
                  jnz %bWEq, {
                    %aOff4:l = shl %aOff, 2
                    %aPtr:l = add %slBase, %aOff4
                    %bOff4:l = shl %bOff, 2
                    %bPtr:l = add %slBase, %bOff4
                    %t11:b = ceql %tag, 11
                    jnz %t11, {
                      %need:l = shl %p0, 2
                      %axEnd:l = add %ax0, %need
                      %axFit:b = culel %axEnd, %nAux
                      jnz %axFit, {
                        %ok:l = call $wa_check_eq(%aig, %aPtr, %bPtr, %outPtr, %auxPtr, %p0)
                        ret %ok
                      }, { ret 0 }
                    }, {
                      %le13:b = culel %tag, 13
                      jnz %le13, {
                        %need:l = mul %p0, 9
                        %axEnd:l = add %ax0, %need
                        %axFit:b = culel %axEnd, %nAux
                        jnz %axFit, {
                          %isSlt:l = sub %tag, 12
                          %w2:l = shl %p0, 1
                          %ws:l = or %w2, %isSlt
                          %ok:l = call $wa_check_cmp(%aig, %aPtr, %bPtr, %outPtr, %auxPtr, %ws)
                          ret %ok
                        }, { ret 0 }
                      }, { ret 0 }
                    }
                  }, { ret 0 }
                }, { ret 0 }
              }, { ret 0 }
            }, { ret 0 }
          }, { ret 0 }
        }
      }, { ret 0 }
    }
  }

@[expose] def waCheckGateHiFn : Fn :=
  ⟨"wa_check_gate_hi", [i64, i64, i64, i64, i64, i64], [i64], waCheckGateHiBody⟩

/-- Check low gate-emitting ops (`and=2, or=3, xor=4, add=5, sub=6, mul=7`). -/
@[expose] def waCheckGateLoBody : Func [i64, i64, i64, i64, i64, i64] [i64] :=
  tqbe(%aig:l, %word:l, %wit:l, %stOff:l, %slot:l, %outPtr:l) -> l {
    %pSlots:l = add %wit, 4
    %nSlots32:w = load %pSlots
    %nSlots:l = extuw %nSlots32
    %pSL:l = add %wit, 8
    %nSL32:w = load %pSL
    %nSL:l = extuw %nSL32
    %pAL:l = add %wit, 12
    %nAux32:w = load %pAL
    %nAux:l = extuw %nAux32
    %metaBase:l = add %wit, 16
    %metaBytes:l = mul %nSlots, 12
    %slBase:l = add %metaBase, %metaBytes
    %slBytes:l = shl %nSL, 2
    %auxBase:l = add %slBase, %slBytes
    %slot12:l = mul %slot, 12
    %pSm:l = add %metaBase, %slot12
    %pSm4:l = add %pSm, 4
    %outW32:w = load %pSm4
    %outW:l = extuw %outW32
    %pSm8:l = add %pSm, 8
    %ax0_32:w = load %pSm8
    %ax0:l = extuw %ax0_32
    %ax0_4:l = shl %ax0, 2
    %auxPtr:l = add %auxBase, %ax0_4
    %stPtr:l = add %word, %stOff
    %tag32:w = load %stPtr
    %tag:l = extuw %tag32
    %pp0:l = add %stPtr, 4
    %p0_32:w = load %pp0
    %p0:l = extuw %p0_32
    %pp1:l = add %stPtr, 8
    %p1_32:w = load %pp1
    %p1:l = extuw %p1_32
    %pp2:l = add %stPtr, 12
    %p2_32:w = load %pp2
    %p2:l = extuw %p2_32
    %ge2:b = culel 2, %tag
    jnz %ge2, {
      %wEq:b = ceql %outW, %p0
        jnz %wEq, {
          %aLt:b = cultl %p1, %slot
          jnz %aLt, {
            %bLt:b = cultl %p2, %slot
            jnz %bLt, {
              %a12:l = mul %p1, 12
              %pam:l = add %metaBase, %a12
              %aOff32:w = load %pam
              %aOff:l = extuw %aOff32
              %pam4:l = add %pam, 4
              %aW32:w = load %pam4
              %aW:l = extuw %aW32
              %b12:l = mul %p2, 12
              %pbm:l = add %metaBase, %b12
              %bOff32:w = load %pbm
              %bOff:l = extuw %bOff32
              %pbm4:l = add %pbm, 4
              %bW32:w = load %pbm4
              %bW:l = extuw %bW32
              %aWEq:b = ceql %aW, %p0
              jnz %aWEq, {
                %bWEq:b = ceql %bW, %p0
                jnz %bWEq, {
                  %aOff4:l = shl %aOff, 2
                  %aPtr:l = add %slBase, %aOff4
                  %bOff4:l = shl %bOff, 2
                  %bPtr:l = add %slBase, %bOff4
                  %t2:b = ceql %tag, 2
                  jnz %t2, {
                    %w0:b = ceql %p0, 0
                    jnz %w0, { ret 1 }, {
                      loop @andLp(%j:l = 0) -> @andDone() {
                        %j4:l = shl %j, 2
                        %pa:l = add %aPtr, %j4
                        %al:w = load %pa
                        %pb:l = add %bPtr, %j4
                        %bl:w = load %pb
                        %po:l = add %outPtr, %j4
                        %ol:w = load %po
                        %ok:l = call $wa_check_and(%aig, %ol, %al, %bl)
                        %z:b = ceql %ok, 0
                        jnz %z, { ret 0 }, {
                          %j1:l = add %j, 1
                          %more:b = cultl %j1, %p0
                          jnz %more, continue @andLp(%j1), break @andDone()
                        }
                      }
                      ret 1
                    }
                  }, {
                    %t3:b = ceql %tag, 3
                    jnz %t3, {
                      %w0:b = ceql %p0, 0
                      jnz %w0, { ret 1 }, {
                        loop @orLp(%j:l = 0) -> @orDone() {
                          %j4:l = shl %j, 2
                          %pa:l = add %aPtr, %j4
                          %al:w = load %pa
                          %pb:l = add %bPtr, %j4
                          %bl:w = load %pb
                          %po:l = add %outPtr, %j4
                          %ol:w = load %po
                          %nal:w = xor %al, 1
                          %nbl:w = xor %bl, 1
                          %nol:w = xor %ol, 1
                          %ok:l = call $wa_check_and(%aig, %nol, %nal, %nbl)
                          %z:b = ceql %ok, 0
                          jnz %z, { ret 0 }, {
                            %j1:l = add %j, 1
                            %more:b = cultl %j1, %p0
                            jnz %more, continue @orLp(%j1), break @orDone()
                          }
                        }
                        ret 1
                      }
                    }, {
                      %t4:b = ceql %tag, 4
                      jnz %t4, {
                        %need:l = shl %p0, 1
                        %axEnd:l = add %ax0, %need
                        %axFit:b = culel %axEnd, %nAux
                        jnz %axFit, {
                          %w0:b = ceql %p0, 0
                          jnz %w0, { ret 1 }, {
                            loop @xorLp(%j:l = 0) -> @xorDone() {
                              %j4:l = shl %j, 2
                              %pa:l = add %aPtr, %j4
                              %al:w = load %pa
                              %pb:l = add %bPtr, %j4
                              %bl:w = load %pb
                              %po:l = add %outPtr, %j4
                              %ol:w = load %po
                              %j8:l = shl %j, 3
                              %p1:l = add %auxPtr, %j8
                              %w1:w = load %p1
                              %p2:l = add %p1, 4
                              %w2:w = load %p2
                              %ok:l = call $wa_check_xor(%aig, %ol, %al, %bl, %w1, %w2)
                              %z:b = ceql %ok, 0
                              jnz %z, { ret 0 }, {
                                %j1:l = add %j, 1
                                %more:b = cultl %j1, %p0
                                jnz %more, continue @xorLp(%j1), break @xorDone()
                              }
                            }
                            ret 1
                          }
                        }, { ret 0 }
                      }, {
                        %t56:b = culel %tag, 6
                        jnz %t56, {
                          %need:l = shl %p0, 3
                          %axEnd:l = add %ax0, %need
                          %axFit:b = culel %axEnd, %nAux
                          jnz %axFit, {
                            %isSub:l = sub %tag, 5
                            %w2:l = shl %p0, 1
                            %ws:l = or %w2, %isSub
                            %ok:l = call $wa_check_addsub(%aig, %aPtr, %bPtr, %outPtr, %auxPtr, %ws)
                            ret %ok
                          }, { ret 0 }
                        }, {
                          %t7:b = ceql %tag, 7
                          jnz %t7, {
                            %w0:b = ceql %p0, 0
                            jnz %w0, { ret 1 }, {
                              %wm1:l = sub %p0, 1
                              %w3:l = mul %p0, 3
                              %w12:l = mul %p0, 12
                              %rest:l = mul %w12, %wm1
                              %need:l = add %w3, %rest
                              %axEnd:l = add %ax0, %need
                              %axFit:b = culel %axEnd, %nAux
                              jnz %axFit, {
                                %ok:l = call $wa_check_mul(
                                  %aig, %aPtr, %bPtr, %outPtr, %auxPtr, %p0)
                                ret %ok
                              }, { ret 0 }
                            }
                          }, { ret 0 }
                        }
                      }
                    }
                  }
                }, { ret 0 }
              }, { ret 0 }
            }, { ret 0 }
          }, { ret 0 }
        }, { ret 0 }
        }, { ret 0 }
  }

@[expose] def waCheckGateLoFn : Fn :=
  ⟨"wa_check_gate_lo", [i64, i64, i64, i64, i64, i64], [i64], waCheckGateLoBody⟩

/-- Dispatch all 13 gate-emitting ops (`8..13, 19` vs `2..7`). -/
@[expose] def waCheckGateOpBody : Func [i64, i64, i64, i64, i64, i64] [i64] :=
  tqbe(%aig:l, %word:l, %wit:l, %stOff:l, %slot:l, %outPtr:l) -> l {
    %stPtr:l = add %word, %stOff
    %tag32:w = load %stPtr
    %tag:l = extuw %tag32
    %ge8:b = culel 8, %tag
    jnz %ge8, {
      %ok:l = call $wa_check_gate_hi(%aig, %word, %wit, %stOff, %slot, %outPtr)
      ret %ok
    }, {
      %ok:l = call $wa_check_gate_lo(%aig, %word, %wit, %stOff, %slot, %outPtr)
      ret %ok
    }
  }

@[expose] def waCheckGateOpFn : Fn :=
  ⟨"wa_check_gate_op", [i64, i64, i64, i64, i64, i64], [i64], waCheckGateOpBody⟩

/-- Exported `check_word_aig(aig, aigLen, word, wordLen, wit, witLen) -> {0, 1}`:
validates all 3 headers (`WAG1`/`WRD1`/`WAW1`), bounds, exact lengths, AIG topological WF,
slot/IO bindings, and all `nStmts` `WordOp` witness equations. Returns `1` iff `WordAigOk`. -/
@[expose] def checkWordAigBody : Func [i64, i64, i64, i64, i64, i64] [i64] :=
  tqbe(%aig:l, %aigLen:l, %word:l, %wordLen:l, %wit:l, %witLen:l) -> l {
    %aSmall:b = cultl %aigLen, 20
    jnz %aSmall, { ret 0 }, {
      %wSmall:b = cultl %wordLen, 32
      jnz %wSmall, { ret 0 }, {
        %witSmall:b = cultl %witLen, 16
        jnz %witSmall, { ret 0 }, {
          %aMag:w = load %aig
          %aMagOk:b = ceqw %aMag, 0x31474157
          jnz %aMagOk, {
            %wMag:w = load %word
            %wMagOk:b = ceqw %wMag, 0x31445257
            jnz %wMagOk, {
              %witMag:w = load %wit
              %witMagOk:b = ceqw %witMag, 0x31574157
              jnz %witMagOk, {
                %pAI:l = add %aig, 4
                %nIn32:w = load %pAI
                %nIn:l = extuw %nIn32
                %pAL:l = add %aig, 8
                %nReg32:w = load %pAL
                %nReg:l = extuw %nReg32
                %pAO:l = add %aig, 12
                %nOut32:w = load %pAO
                %nOut:l = extuw %nOut32
                %pAA:l = add %aig, 16
                %nG32:w = load %pAA
                %nG:l = extuw %nG32
                %il:l = add %nIn, %nReg
                %na:l = add %il, 1
                %totN:l = add %na, %nG
                %nOk:b = cultl %totN, 0x04000000
                jnz %nOk, {
                  %oOk:b = culel %nOut, 1048576
                  jnz %oOk, {
                    %nG8:l = shl %nG, 3
                    %ro:l = add %nReg, %nOut
                    %ro4:l = shl %ro, 2
                    %a1:l = add 20, %nG8
                    %expAL:l = add %a1, %ro4
                    %aLenOk:b = ceql %aigLen, %expAL
                    jnz %aLenOk, {
                      %pWInS:l = add %word, 4
                      %nInS32:w = load %pWInS
                      %nInS:l = extuw %nInS32
                      %pWRegS:l = add %word, 8
                      %nRegS32:w = load %pWRegS
                      %nRegS:l = extuw %nRegS32
                      %pWSt:l = add %word, 12
                      %nSt32:w = load %pWSt
                      %nSt:l = extuw %nSt32
                      %pWOutS:l = add %word, 16
                      %nOutS32:w = load %pWOutS
                      %nOutS:l = extuw %nOutS32
                      %pWC:l = add %word, 20
                      %nC32:w = load %pWC
                      %nC:l = extuw %nC32
                      %pWInB:l = add %word, 24
                      %wInB32:w = load %pWInB
                      %wInB:l = extuw %wInB32
                      %pWRegB:l = add %word, 28
                      %wRegB32:w = load %pWRegB
                      %wRegB:l = extuw %wRegB32
                      %inBEq:b = ceql %wInB, %nIn
                      jnz %inBEq, {
                        %regBEq:b = ceql %wRegB, %nReg
                        jnz %regBEq, {
                          %inSLt:b = cultl %nInS, 0x1000000
                          jnz %inSLt, {
                            %regSLt:b = cultl %nRegS, 0x1000000
                            jnz %regSLt, {
                              %outSLt:b = cultl %nOutS, 0x1000000
                              jnz %outSLt, {
                                %stLt:b = cultl %nSt, 0x1000000
                                jnz %stLt, {
                                  %cLt:b = cultl %nC, 0x10000000
                                  jnz %cLt, {
                                    %s1:l = add %nInS, %nRegS
                                    %s2:l = add %s1, %nOutS
                                    %s2_4:l = shl %s2, 2
                                    %stOff0:l = add 32, %s2_4
                                    %st20:l = mul %nSt, 20
                                    %w1:l = add %stOff0, %st20
                                    %rso:l = add %nRegS, %nOutS
                                    %rso4:l = shl %rso, 2
                                    %w2:l = add %w1, %rso4
                                    %c4:l = shl %nC, 2
                                    %expWL:l = add %w2, %c4
                                    %wLenOk:b = ceql %wordLen, %expWL
                                    jnz %wLenOk, {
                                      %pSlots:l = add %wit, 4
                                      %nSlots32:w = load %pSlots
                                      %nSlots:l = extuw %nSlots32
                                      %pSL:l = add %wit, 8
                                      %nSL32:w = load %pSL
                                      %nSL:l = extuw %nSL32
                                      %pAux:l = add %wit, 12
                                      %nAux32:w = load %pAux
                                      %nAux:l = extuw %nAux32
                                      %expSlots:l = add %s1, %nSt
                                      %slEq:b = ceql %nSlots, %expSlots
                                      jnz %slEq, {
                                        %mBytes:l = mul %nSlots, 12
                                        %slBytes:l = shl %nSL, 2
                                        %auxBytes:l = shl %nAux, 2
                                        %t1:l = add 16, %mBytes
                                        %t2:l = add %t1, %slBytes
                                        %expWitL:l = add %t2, %auxBytes
                                        %witLenOk:b = ceql %witLen, %expWitL
                                        jnz %witLenOk, {
                                          %wfOk:l = call $wa_check_aig_wf(%aig)
                                          %zWf:b = ceql %wfOk, 0
                                          jnz %zWf, { ret 0 }, {
                                            %ioOk:l = call $wa_check_slots_io(%aig, %word, %wit)
                                            %zIo:b = ceql %ioOk, 0
                                            jnz %zIo, { ret 0 }, {
                                              %st0:b = ceql %nSt, 0
                                              jnz %st0, { ret 1 }, {
                                                %metaBase:l = add %wit, 16
                                                %slBase:l = add %metaBase, %mBytes
                                                loop @sLp(%s:l = 0) -> @sDone() {
                                                  %slot:l = add %s1, %s
                                                  %slot12:l = mul %slot, 12
                                                  %pm:l = add %metaBase, %slot12
                                                  %o32:w = load %pm
                                                  %off:l = extuw %o32
                                                  %pm4:l = add %pm, 4
                                                  %ow32:w = load %pm4
                                                  %outW:l = extuw %ow32
                                                  %endO:l = add %off, %outW
                                                  %oFit:b = culel %endO, %nSL
                                                  jnz %oFit, {
                                                    %wBd:b = culel %outW, 1048576
                                                    jnz %wBd, {
                                                      %off4:l = shl %off, 2
                                                      %outPtr:l = add %slBase, %off4
                                                      %s20:l = mul %s, 20
                                                      %stOff:l = add %stOff0, %s20
                                                      %stP:l = add %word, %stOff
                                                      %tag32:w = load %stP
                                                      %tag:l = extuw %tag32
                                                      %isLowW:b = culel %tag, 1
                                                      %isHiW1:b = culel 14, %tag
                                                      %isHiW2:b = culel %tag, 18
                                                      %isHiW:b = and %isHiW1, %isHiW2
                                                      %isWire:b = or %isLowW, %isHiW
                                                      jnz %isWire, {
                                                        %ok:l = call $wa_check_wire_op(
                                                          %word, %wit, %stOff, %slot,
                                                          %outPtr, %outW)
                                                        %z:b = ceql %ok, 0
                                                        jnz %z, { ret 0 }, {
                                                          %s1_:l = add %s, 1
                                                          %more:b = cultl %s1_, %nSt
                                                          jnz %more, continue @sLp(%s1_),
                                                            break @sDone()
                                                        }
                                                      }, {
                                                        %ok:l = call $wa_check_gate_op(
                                                          %aig, %word, %wit, %stOff, %slot, %outPtr)
                                                        %z:b = ceql %ok, 0
                                                        jnz %z, { ret 0 }, {
                                                          %s1_:l = add %s, 1
                                                          %more:b = cultl %s1_, %nSt
                                                          jnz %more, continue @sLp(%s1_),
                                                            break @sDone()
                                                        }
                                                      }
                                                    }, { ret 0 }
                                                  }, { ret 0 }
                                                }
                                                ret 1
                                              }
                                            }
                                          }
                                        }, { ret 0 }
                                      }, { ret 0 }
                                    }, { ret 0 }
                                  }, { ret 0 }
                                }, { ret 0 }
                              }, { ret 0 }
                            }, { ret 0 }
                          }, { ret 0 }
                        }, { ret 0 }
                      }, { ret 0 }
                    }, { ret 0 }
                  }, { ret 0 }
                }, { ret 0 }
              }, { ret 0 }
            }, { ret 0 }
          }, { ret 0 }
        }
      }
    }
  }

@[expose] def checkWordAigFn : Fn :=
  ⟨"check_word_aig", [i64, i64, i64, i64, i64, i64], [i64], checkWordAigBody⟩

@[expose] def wordAigFns : List Fn :=
  [ waCheckAndFn, waCheckXorFn, waCheckIteFn, waCheckFaFn
  , waCheckAddSubFn, waCheckCmpFn, waCheckEqFn, waCheckShiftFn, waCheckMulFn
  , waCheckAigWfFn, waCheckInSlotsFn, waCheckRegSlotsFn, waCheckOutSlotsFn, waCheckSlotsIoFn
  , waCheckWireLoFn, waCheckWireHiFn, waCheckWireOpFn
  , waCheckGateHiFn, waCheckGateLoFn, waCheckGateOpFn, checkWordAigFn ]

/-- Complete 21-function QBE module for native `WordNetlist → AigerSeq` lowering verification. -/
@[expose] def wordAigMod : Module :=
  { fns := wordAigFns }

/-- Exported native entry point of `wordAigMod`. -/
@[expose] def wordAigExports : List String :=
  ["check_word_aig"]

end

end LeanQbe.T.Examples.Quartz.Backend.WordAigNative
