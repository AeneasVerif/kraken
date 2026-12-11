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


/-- Shared 9-function core arithmetic & gate checkers reused by `ModProgram` (`wordAigAllFns`). -/
@[expose] def wordAigFns : List Fn :=
  [ waCheckAndFn, waCheckXorFn, waCheckIteFn, waCheckFaFn
  , waCheckAddSubFn, waCheckCmpFn, waCheckEqFn, waCheckShiftFn, waCheckMulFn ]

end

end LeanQbe.T.Examples.Quartz.Backend.WordAigNative
