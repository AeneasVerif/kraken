/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Backend.WordAigNative.Program
public import LeanQbe.T.Examples.Quartz.Backend.WordAigNative.ModSpec

/-!
# Verified QBE-IR Modular `ModWordPkg → CEC2` Left-Half Checker
(`Quartz.Backend.WordAigNative.ModProgram`)

Compact 10-function pure-QBE extension (`modWordFns`) with `≤ 6` register args per function,
zero stack spills, and zero scratch buffers implementing `check_mod_word_miter` across **all 20
`WordOp`s plus `.call` (tag `20`)**, directly reusing `WordAigNative.Program`'s already-proved
arithmetic & gate checkers (`wa_check_and`, `wa_check_xor`, `wa_check_ite`, `wa_check_addsub`,
`wa_check_cmp`, `wa_check_eq`, `wa_check_shift`, `wa_check_mul`) inside the **SAME** verified
x86-64 image (`wordAigUnit` / `wordAigReal`):
- `mw_check_cec_wf(cec) -> {0,1}`: `CEC2` topological acyclicity & output-pair bounds.
- `mw_check_pkg_table(pkg, pkgLen, wit) -> {0,1}`: `fnMeta` partition + `W2AG` op-span walk.
- `mw_check_wire_lo` (`const`, `not`) & `mw_check_wire_hi` (`extract`, `concat`, `zext`, `sext`,
  `rep`).
- `mw_check_gate_lo` (`and`, `or`, `xor`, `add`, `sub`, `mul`) & `mw_check_gate_hi` (`shl`,
  `lshr`, `ashr`, `eq`, `ult`, `slt`, `ite`).
- `mw_check_call_op` (`.call`: acyclic callee, bottom-up child frame, bit-exact arg/result copy).
- `mw_check_frame`, `mw_check_root_io`, and exported entry point `check_mod_word_miter`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Backend.WordAigNative

open LeanQbe.T

public section

/-! ## 1. `CEC2` Topological Well-Formedness (`mw_check_cec_wf`) -/

/-- Validate `CecTopoWfRaw`: all `nGates` AND gates refer strictly earlier and all `nOut` output
pairs lie below `nPi + 1 + nGates`. -/
@[expose] def mwCheckCecWfBody : Func [i64] [i64] :=
  tqbe(%cec:l) -> l {
    %pPi:l = add %cec, 8
    %nPi32:w = load %pPi
    %nPi:l = extuw %nPi32
    %pG:l = add %cec, 12
    %nG32:w = load %pG
    %nG:l = extuw %nG32
    %pO:l = add %cec, 16
    %nO32:w = load %pO
    %nO:l = extuw %nO32
    %nAtoms:l = add %nPi, 1
    %total:l = add %nAtoms, %nG
    %gBase:l = add %cec, 20
    %g0:b = ceql %nG, 0
    jnz %g0, {
      %o0:b = ceql %nO, 0
      jnz %o0, { ret 1 }, {
        loop @oLp0(%j:l = 0) -> @oDone0() {
          %j8:l = shl %j, 3
          %po:l = add %gBase, %j8
          %ol32:w = load %po
          %vl32:w = shr %ol32, 1
          %vl:l = extuw %vl32
          %lOk:b = cultl %vl, %total
          jnz %lOk, {
            %po4:l = add %po, 4
            %or32:w = load %po4
            %vr32:w = shr %or32, 1
            %vr:l = extuw %vr32
            %rOk:b = cultl %vr, %total
            jnz %rOk, {
              %j1:l = add %j, 1
              %more:b = cultl %j1, %nO
              jnz %more, continue @oLp0(%j1), break @oDone0()
            }, { ret 0 }
          }, { ret 0 }
        }
        ret 1
      }
    }, {
      loop @gLp(%i:l = 0) -> @gDone() {
        %i8:l = shl %i, 3
        %pg:l = add %gBase, %i8
        %l32:w = load %pg
        %pg4:l = add %pg, 4
        %r32:w = load %pg4
        %lim:l = add %nAtoms, %i
        %vl32:w = shr %l32, 1
        %vl:l = extuw %vl32
        %lOk:b = cultl %vl, %lim
        jnz %lOk, {
          %vr32:w = shr %r32, 1
          %vr:l = extuw %vr32
          %rOk:b = cultl %vr, %lim
          jnz %rOk, {
            %i1:l = add %i, 1
            %more:b = cultl %i1, %nG
            jnz %more, continue @gLp(%i1), break @gDone()
          }, { ret 0 }
        }, { ret 0 }
      }
      %nG8:l = shl %nG, 3
      %oBase:l = add %gBase, %nG8
      %o0:b = ceql %nO, 0
      jnz %o0, { ret 1 }, {
        loop @oLp(%j:l = 0) -> @oDone() {
          %j8:l = shl %j, 3
          %po:l = add %oBase, %j8
          %ol32:w = load %po
          %vl32:w = shr %ol32, 1
          %vl:l = extuw %vl32
          %lOk:b = cultl %vl, %total
          jnz %lOk, {
            %po4:l = add %po, 4
            %or32:w = load %po4
            %vr32:w = shr %or32, 1
            %vr:l = extuw %vr32
            %rOk:b = cultl %vr, %total
            jnz %rOk, {
              %j1:l = add %j, 1
              %more:b = cultl %j1, %nO
              jnz %more, continue @oLp(%j1), break @oDone()
            }, { ret 0 }
          }, { ret 0 }
        }
        ret 1
      }
    }
  }

@[expose] def mwCheckCecWfFn : Fn :=
  ⟨"mw_check_cec_wf", [i64], [i64], mwCheckCecWfBody⟩

/-! ## 2. `W2AG` Function-Table & Op-Span Checker (`mw_check_fn_span`, `mw_check_pkg_table`) -/

/-- Validate one `ModWordFn` header at `fOff` and walk its `nSt` `W2AG` ops to verify exact span
`fOff + 16 .. fEnd` (`W2agOpsSpan`). -/
@[expose] def mwCheckFnSpanBody : Func [i64, i64, i64, i64] [i64] :=
  tqbe(%pkg:l, %pkgLen:l, %fOff:l, %fEnd:l) -> l {
    %f16:l = add %fOff, 16
    %pfh:l = add %pkg, %fOff
    %inW32:w = load %pfh
    %inW:l = extuw %inW32
    %pfh4:l = add %pfh, 4
    %outW32:w = load %pfh4
    %outW:l = extuw %outW32
    %pfh8:l = add %pfh, 8
    %outS32:w = load %pfh8
    %outS:l = extuw %outS32
    %pfh12:l = add %pfh, 12
    %nSt32:w = load %pfh12
    %nSt:l = extuw %nSt32
    %inOk:b = culel %inW, 1048576
    jnz %inOk, {
      %outOk:b = culel %outW, 1048576
      jnz %outOk, {
        %stLim:l = add %nSt, 1
        %osOk:b = cultl %outS, %stLim
        jnz %osOk, {
          %st0:b = ceql %nSt, 0
          jnz %st0, {
            %eqE:b = ceql %f16, %fEnd
            %res0:l = select %eqE, 1, 0
            ret %res0
          }, {
            loop @opLp(%k:l = 0, %pos:l = %f16) -> @opDone(%finPos:l) {
              %pos12:l = add %pos, 12
              %pFit:b = culel %pos12, %pkgLen
              jnz %pFit, {
                %pp:l = add %pkg, %pos
                %tag32:w = load %pp
                %tag:l = extuw %tag32
                %tOk:b = culel %tag, 20
                jnz %tOk, {
                  %pp4:l = add %pp, 4
                  %p0_32:w = load %pp4
                  %p0:l = extuw %p0_32
                  %is0:b = ceql %tag, 0
                  jnz %is0, {
                    %wOk:b = culel %p0, 1048576
                    jnz %wOk, {
                      %pp8:l = add %pp, 8
                      %nL32:w = load %pp8
                      %nL:l = extuw %nL32
                      %p0p:l = add %p0, 31
                      %expNL:l = shr %p0p, 5
                      %nlOk:b = ceql %nL, %expNL
                      jnz %nlOk, {
                        %nl4:l = shl %expNL, 2
                        %step:l = add 12, %nl4
                        %nxPos:l = add %pos, %step
                        %sFit:b = culel %nxPos, %pkgLen
                        jnz %sFit, {
                          %k1:l = add %k, 1
                          %moreK:b = cultl %k1, %nSt
                          jnz %moreK, continue @opLp(%k1, %nxPos), break @opDone(%nxPos)
                        }, { ret 0 }
                      }, { ret 0 }
                    }, { ret 0 }
                  }, {
                    %is1:b = ceql %tag, 1
                    %le7:b = culel %tag, 7
                    %ge11:b = culel 11, %tag
                    %le13:b = culel %tag, 13
                    %b11:b = and %ge11, %le13
                    %ge16:b = culel 16, %tag
                    %le18:b = culel %tag, 18
                    %b16:b = and %ge16, %le18
                    %m1:b = or %le7, %b11
                    %is16:b = or %m1, %b16
                    %stA:l = select %is16, 16, 20
                    %step:l = select %is1, 12, %stA
                    %nxPos:l = add %pos, %step
                    %sFit:b = culel %nxPos, %pkgLen
                    jnz %sFit, {
                      %k1:l = add %k, 1
                      %moreK:b = cultl %k1, %nSt
                      jnz %moreK, continue @opLp(%k1, %nxPos), break @opDone(%nxPos)
                    }, { ret 0 }
                  }
                }, { ret 0 }
              }, { ret 0 }
            }
            %eqE:b = ceql %finPos, %fEnd
            %res:l = select %eqE, 1, 0
            ret %res
          }
        }, { ret 0 }
      }, { ret 0 }
    }, { ret 0 }
  }

@[expose] def mwCheckFnSpanFn : Fn :=
  ⟨"mw_check_fn_span", [i64, i64, i64, i64], [i64], mwCheckFnSpanBody⟩

/-- Validate `PkgTableOkRaw`: `fnMeta[0 .. nFns - 1]` partitions `pkg[12 .. pkgLen)` into
contiguous self-delimiting `ModWordFn` records with valid `W2agOpsSpan`. -/
@[expose] def mwCheckPkgTableBody : Func [i64, i64, i64] [i64] :=
  tqbe(%pkg:l, %pkgLen:l, %wit:l) -> l {
    %pNFns:l = add %wit, 4
    %nFns32:w = load %pNFns
    %nFns:l = extuw %nFns32
    %fnMeta:l = add %wit, 40
    %off0_32:w = load %fnMeta
    %off0:l = extuw %off0_32
    %ok0:b = ceql %off0, 12
    jnz %ok0, {
      %lastF:l = sub %nFns, 1
      %last8:l = shl %lastF, 3
      %pLast:l = add %fnMeta, %last8
      %pLast4:l = add %pLast, 4
      %endL32:w = load %pLast4
      %endL:l = extuw %endL32
      %okL:b = ceql %endL, %pkgLen
      jnz %okL, {
        loop @fLp(%f:l = 0) -> @fDone() {
          %f8:l = shl %f, 3
          %pfm:l = add %fnMeta, %f8
          %fOff32:w = load %pfm
          %fOff:l = extuw %fOff32
          %pfm4:l = add %pfm, 4
          %fEnd32:w = load %pfm4
          %fEnd:l = extuw %fEnd32
          %f16:l = add %fOff, 16
          %le1:b = culel %f16, %fEnd
          jnz %le1, {
            %le2:b = culel %fEnd, %pkgLen
            jnz %le2, {
              %okS:l = call $mw_check_fn_span(%pkg, %pkgLen, %fOff, %fEnd)
              %zs:b = ceql %okS, 0
              jnz %zs, { ret 0 }, {
                %f1:l = add %f, 1
                %hasN:b = cultl %f1, %nFns
                jnz %hasN, {
                  %pfm8:l = add %pfm, 8
                  %nx32:w = load %pfm8
                  %nx:l = extuw %nx32
                  %nxOk:b = ceql %nx, %fEnd
                  jnz %nxOk, { continue @fLp(%f1) }, { ret 0 }
                }, { break @fDone() }
              }
            }, { ret 0 }
          }, { ret 0 }
        }
        ret 1
      }, { ret 0 }
    }, { ret 0 }
  }

@[expose] def mwCheckPkgTableFn : Fn :=
  ⟨"mw_check_pkg_table", [i64, i64, i64], [i64], mwCheckPkgTableBody⟩

/-! ## 3. Wire-Only Op Checkers (`mw_check_wire_lo` & `mw_check_wire_hi`) -/

/-- Check low wire-only ops (`const = 0` with inline limbs, `not = 1`). -/
@[expose] def mwCheckWireLoBody : Func [i64, i64, i64, i64, i64, i64] [i64] :=
  tqbe(%pkg:l, %wit:l, %opOff:l, %slotBase:l, %s:l, %outPtr:l) -> l {
    %pNFns:l = add %wit, 4
    %nFns32:w = load %pNFns
    %nFns:l = extuw %nFns32
    %pNFr:l = add %wit, 8
    %nFr32:w = load %pNFr
    %nFr:l = extuw %nFr32
    %pNSl:l = add %wit, 12
    %nSl32:w = load %pNSl
    %nSl:l = extuw %nSl32
    %ff:l = add %nFns, %nFr
    %ff8:l = shl %ff, 3
    %h40:l = add %wit, 40
    %metaBase:l = add %h40, %ff8
    %metaBytes:l = mul %nSl, 12
    %slBase:l = add %metaBase, %metaBytes
    %lim:l = add 1, %s
    %gSlot:l = add %slotBase, %lim
    %gSlot12:l = mul %gSlot, 12
    %pSm:l = add %metaBase, %gSlot12
    %pSm4:l = add %pSm, 4
    %outW32:w = load %pSm4
    %outW:l = extuw %outW32
    %opPtr:l = add %pkg, %opOff
    %tag32:w = load %opPtr
    %tag:l = extuw %tag32
    %pp0:l = add %opPtr, 4
    %p0_32:w = load %pp0
    %p0:l = extuw %p0_32
    %pp1:l = add %opPtr, 8
    %p1_32:w = load %pp1
    %p1:l = extuw %p1_32
    %t0:b = ceql %tag, 0
    jnz %t0, {
      %wEq:b = ceql %outW, %p0
      jnz %wEq, {
        %p0p:l = add %p0, 31
        %expNL:l = shr %p0p, 5
        %nlEq:b = ceql %p1, %expNL
        jnz %nlEq, {
          %w0:b = ceql %p0, 0
          jnz %w0, { ret 1 }, {
            %limbBase:l = add %opPtr, 12
            loop @cLp(%j:l = 0) -> @cDone() {
              %wi:l = shr %j, 5
              %wi4:l = shl %wi, 2
              %pl:l = add %limbBase, %wi4
              %limb:w = load %pl
              %bi64:l = and %j, 31
              %bi:w = trunc %bi64
              %sh:w = shr %limb, %bi
              %bit:w = and %sh, 1
              %j4:l = shl %j, 2
              %po:l = add %outPtr, %j4
              %ol:w = load %po
              %eq:b = ceqw %ol, %bit
              jnz %eq, {
                %j1:l = add %j, 1
                %more:b = cultl %j1, %p0
                jnz %more, continue @cLp(%j1), break @cDone()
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
          %aLt:b = cultl %p1, %lim
          jnz %aLt, {
            %aSl:l = add %slotBase, %p1
            %a12:l = mul %aSl, 12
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
                  %inv:w = xor %al, 1
                  %po:l = add %outPtr, %j4
                  %ol:w = load %po
                  %eq:b = ceqw %ol, %inv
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
      }, { ret 0 }
    }
  }

@[expose] def mwCheckWireLoFn : Fn :=
  ⟨"mw_check_wire_lo", [i64, i64, i64, i64, i64, i64], [i64], mwCheckWireLoBody⟩

/-- Check high wire-only ops (`extract = 14`, `concat = 15`, `zext = 16`, `sext = 17`, `rep = 18`).
Only loads `p3` (`+16`) inside `tag == 14` and `tag == 15` branches so `16`-byte ops never read
past `opOff + 16`. -/
@[expose] def mwCheckWireHiBody : Func [i64, i64, i64, i64, i64, i64] [i64] :=
  tqbe(%pkg:l, %wit:l, %opOff:l, %slotBase:l, %s:l, %outPtr:l) -> l {
    %pNFns:l = add %wit, 4
    %nFns32:w = load %pNFns
    %nFns:l = extuw %nFns32
    %pNFr:l = add %wit, 8
    %nFr32:w = load %pNFr
    %nFr:l = extuw %nFr32
    %pNSl:l = add %wit, 12
    %nSl32:w = load %pNSl
    %nSl:l = extuw %nSl32
    %ff:l = add %nFns, %nFr
    %ff8:l = shl %ff, 3
    %h40:l = add %wit, 40
    %metaBase:l = add %h40, %ff8
    %metaBytes:l = mul %nSl, 12
    %slBase:l = add %metaBase, %metaBytes
    %lim:l = add 1, %s
    %gSlot:l = add %slotBase, %lim
    %gSlot12:l = mul %gSlot, 12
    %pSm:l = add %metaBase, %gSlot12
    %pSm4:l = add %pSm, 4
    %outW32:w = load %pSm4
    %outW:l = extuw %outW32
    %opPtr:l = add %pkg, %opOff
    %tag32:w = load %opPtr
    %tag:l = extuw %tag32
    %pp0:l = add %opPtr, 4
    %p0_32:w = load %pp0
    %p0:l = extuw %p0_32
    %pp1:l = add %opPtr, 8
    %p1_32:w = load %pp1
    %p1:l = extuw %p1_32
    %pp2:l = add %opPtr, 12
    %p2_32:w = load %pp2
    %p2:l = extuw %p2_32
    %t14:b = ceql %tag, 14
    jnz %t14, {
      %pp3:l = add %opPtr, 16
      %p3_32:w = load %pp3
      %p3:l = extuw %p3_32
      %wEq:b = ceql %outW, %p2
      jnz %wEq, {
        %aLt:b = cultl %p3, %lim
        jnz %aLt, {
          %aSl:l = add %slotBase, %p3
          %a12:l = mul %aSl, 12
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
        %pp3:l = add %opPtr, 16
        %p3_32:w = load %pp3
        %p3:l = extuw %p3_32
        %sumW:l = add %p0, %p1
        %wEq:b = ceql %outW, %sumW
        jnz %wEq, {
          %hiLt:b = cultl %p2, %lim
          jnz %hiLt, {
            %loLt:b = cultl %p3, %lim
            jnz %loLt, {
              %hiSl:l = add %slotBase, %p2
              %hi12:l = mul %hiSl, 12
              %phm:l = add %metaBase, %hi12
              %hiOff32:w = load %phm
              %hiOff:l = extuw %hiOff32
              %phm4:l = add %phm, 4
              %hiW32:w = load %phm4
              %hiW:l = extuw %hiW32
              %loSl:l = add %slotBase, %p3
              %lo12:l = mul %loSl, 12
              %plm:l = add %metaBase, %lo12
              %loOff32:w = load %plm
              %loOff:l = extuw %loOff32
              %plm4:l = add %plm, 4
              %loW32:w = load %plm4
              %loW:l = extuw %loW32
              %hiWEq:b = ceql %hiW, %p0
              jnz %hiWEq, {
                %loWEq:b = ceql %loW, %p1
                jnz %loWEq, {
                  %w0:b = ceql %sumW, 0
                  jnz %w0, { ret 1 }, {
                    %hiOff4:l = shl %hiOff, 2
                    %hiPtr:l = add %slBase, %hiOff4
                    %loOff4:l = shl %loOff, 2
                    %loPtr:l = add %slBase, %loOff4
                    loop @kLp(%j:l = 0) -> @kDone() {
                      %j4:l = shl %j, 2
                      %po:l = add %outPtr, %j4
                      %ol:w = load %po
                      %inLo:b = cultl %j, %p1
                      jnz %inLo, {
                        %pl:l = add %loPtr, %j4
                        %ll:w = load %pl
                        %eq:b = ceqw %ol, %ll
                        jnz %eq, {
                          %j1:l = add %j, 1
                          %more:b = cultl %j1, %sumW
                          jnz %more, continue @kLp(%j1), break @kDone()
                        }, { ret 0 }
                      }, {
                        %hj:l = sub %j, %p1
                        %hj4:l = shl %hj, 2
                        %ph:l = add %hiPtr, %hj4
                        %hl:w = load %ph
                        %eq:b = ceqw %ol, %hl
                        jnz %eq, {
                          %j1:l = add %j, 1
                          %more:b = cultl %j1, %sumW
                          jnz %more, continue @kLp(%j1), break @kDone()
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
      }, {
        %t16:b = ceql %tag, 16
        jnz %t16, {
          %wEq:b = ceql %outW, %p1
          jnz %wEq, {
            %aLt:b = cultl %p2, %lim
            jnz %aLt, {
              %aSl:l = add %slotBase, %p2
              %a12:l = mul %aSl, 12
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
              %aLt:b = cultl %p2, %lim
              jnz %aLt, {
                %aSl:l = add %slotBase, %p2
                %a12:l = mul %aSl, 12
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
                %aLt:b = cultl %p2, %lim
                jnz %aLt, {
                  %aSl:l = add %slotBase, %p2
                  %a12:l = mul %aSl, 12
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
                        loop @rkLp(%k:l = 0) -> @rkDone() {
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
                            jnz %moreK, continue @rkLp(%k1), break @rkDone()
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
    }
  }

@[expose] def mwCheckWireHiFn : Fn :=
  ⟨"mw_check_wire_hi", [i64, i64, i64, i64, i64, i64], [i64], mwCheckWireHiBody⟩

/-! ## 4. Gate-Emitting Op Checkers (`mw_check_gate_lo` & `mw_check_gate_hi`) -/

/-- Check low gate-emitting ops (`and=2, or=3, xor=4, add=5, sub=6, mul=7`) directly reusing
`wa_check_and`, `wa_check_xor`, `wa_check_addsub`, and `wa_check_mul` on `CEC2`! -/
@[expose] def mwCheckGateLoBody : Func [i64, i64, i64, i64, i64, i64] [i64] :=
  tqbe(%pkg:l, %cec:l, %wit:l, %opOff:l, %slotBase:l, %s:l) -> l {
    %pNFns:l = add %wit, 4
    %nFns32:w = load %pNFns
    %nFns:l = extuw %nFns32
    %pNFr:l = add %wit, 8
    %nFr32:w = load %pNFr
    %nFr:l = extuw %nFr32
    %pNSl:l = add %wit, 12
    %nSl32:w = load %pNSl
    %nSl:l = extuw %nSl32
    %pNSL:l = add %wit, 16
    %nSL32:w = load %pNSL
    %nSL:l = extuw %nSL32
    %pNAux:l = add %wit, 20
    %nAux32:w = load %pNAux
    %nAux:l = extuw %nAux32
    %ff:l = add %nFns, %nFr
    %ff8:l = shl %ff, 3
    %h40:l = add %wit, 40
    %metaBase:l = add %h40, %ff8
    %metaBytes:l = mul %nSl, 12
    %slBase:l = add %metaBase, %metaBytes
    %slBytes:l = shl %nSL, 2
    %auxBase:l = add %slBase, %slBytes
    %lim:l = add 1, %s
    %gSlot:l = add %slotBase, %lim
    %gSlot12:l = mul %gSlot, 12
    %pSm:l = add %metaBase, %gSlot12
    %outOff32:w = load %pSm
    %outOff:l = extuw %outOff32
    %outOff4:l = shl %outOff, 2
    %outPtr:l = add %slBase, %outOff4
    %pSm4:l = add %pSm, 4
    %outW32:w = load %pSm4
    %outW:l = extuw %outW32
    %pSm8:l = add %pSm, 8
    %ax0_32:w = load %pSm8
    %ax0:l = extuw %ax0_32
    %ax0_4:l = shl %ax0, 2
    %auxPtr:l = add %auxBase, %ax0_4
    %opPtr:l = add %pkg, %opOff
    %tag32:w = load %opPtr
    %tag:l = extuw %tag32
    %pp0:l = add %opPtr, 4
    %p0_32:w = load %pp0
    %p0:l = extuw %p0_32
    %pp1:l = add %opPtr, 8
    %p1_32:w = load %pp1
    %p1:l = extuw %p1_32
    %pp2:l = add %opPtr, 12
    %p2_32:w = load %pp2
    %p2:l = extuw %p2_32
    %ge2:b = culel 2, %tag
    jnz %ge2, {
      %wEq:b = ceql %outW, %p0
      jnz %wEq, {
        %aLt:b = cultl %p1, %lim
        jnz %aLt, {
          %bLt:b = cultl %p2, %lim
          jnz %bLt, {
            %aSl:l = add %slotBase, %p1
            %a12:l = mul %aSl, 12
            %pam:l = add %metaBase, %a12
            %aOff32:w = load %pam
            %aOff:l = extuw %aOff32
            %pam4:l = add %pam, 4
            %aW32:w = load %pam4
            %aW:l = extuw %aW32
            %bSl:l = add %slotBase, %p2
            %b12:l = mul %bSl, 12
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
                      %ok:l = call $wa_check_and(%cec, %ol, %al, %bl)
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
                        %ok:l = call $wa_check_and(%cec, %nol, %nal, %nbl)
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
                            %pw1:l = add %auxPtr, %j8
                            %w1:w = load %pw1
                            %pw2:l = add %pw1, 4
                            %w2:w = load %pw2
                            %ok:l = call $wa_check_xor(%cec, %ol, %al, %bl, %w1, %w2)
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
                          %ok:l = call $wa_check_addsub(%cec, %aPtr, %bPtr, %outPtr, %auxPtr, %ws)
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
                                %cec, %aPtr, %bPtr, %outPtr, %auxPtr, %p0)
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

@[expose] def mwCheckGateLoFn : Fn :=
  ⟨"mw_check_gate_lo", [i64, i64, i64, i64, i64, i64], [i64], mwCheckGateLoBody⟩

/-- Check high gate-emitting ops (`shl=8, lshr=9, ashr=10, eq=11, ult=12, slt=13, ite=19`)
directly reusing `wa_check_shift`, `wa_check_eq`, `wa_check_cmp`, and `wa_check_ite` on `CEC2`!
Only loads `p3` (`+16`) inside `tag == 19` and `8 ≤ tag ≤ 10` branches. -/
@[expose] def mwCheckGateHiBody : Func [i64, i64, i64, i64, i64, i64] [i64] :=
  tqbe(%pkg:l, %cec:l, %wit:l, %opOff:l, %slotBase:l, %s:l) -> l {
    %pNFns:l = add %wit, 4
    %nFns32:w = load %pNFns
    %nFns:l = extuw %nFns32
    %pNFr:l = add %wit, 8
    %nFr32:w = load %pNFr
    %nFr:l = extuw %nFr32
    %pNSl:l = add %wit, 12
    %nSl32:w = load %pNSl
    %nSl:l = extuw %nSl32
    %pNSL:l = add %wit, 16
    %nSL32:w = load %pNSL
    %nSL:l = extuw %nSL32
    %pNAux:l = add %wit, 20
    %nAux32:w = load %pNAux
    %nAux:l = extuw %nAux32
    %ff:l = add %nFns, %nFr
    %ff8:l = shl %ff, 3
    %h40:l = add %wit, 40
    %metaBase:l = add %h40, %ff8
    %metaBytes:l = mul %nSl, 12
    %slBase:l = add %metaBase, %metaBytes
    %slBytes:l = shl %nSL, 2
    %auxBase:l = add %slBase, %slBytes
    %lim:l = add 1, %s
    %gSlot:l = add %slotBase, %lim
    %gSlot12:l = mul %gSlot, 12
    %pSm:l = add %metaBase, %gSlot12
    %outOff32:w = load %pSm
    %outOff:l = extuw %outOff32
    %outOff4:l = shl %outOff, 2
    %outPtr:l = add %slBase, %outOff4
    %pSm4:l = add %pSm, 4
    %outW32:w = load %pSm4
    %outW:l = extuw %outW32
    %pSm8:l = add %pSm, 8
    %ax0_32:w = load %pSm8
    %ax0:l = extuw %ax0_32
    %ax0_4:l = shl %ax0, 2
    %auxPtr:l = add %auxBase, %ax0_4
    %opPtr:l = add %pkg, %opOff
    %tag32:w = load %opPtr
    %tag:l = extuw %tag32
    %pp0:l = add %opPtr, 4
    %p0_32:w = load %pp0
    %p0:l = extuw %p0_32
    %pp1:l = add %opPtr, 8
    %p1_32:w = load %pp1
    %p1:l = extuw %p1_32
    %pp2:l = add %opPtr, 12
    %p2_32:w = load %pp2
    %p2:l = extuw %p2_32
    %t19:b = ceql %tag, 19
    jnz %t19, {
      %pp3:l = add %opPtr, 16
      %p3_32:w = load %pp3
      %p3:l = extuw %p3_32
      %wEq:b = ceql %outW, %p0
      jnz %wEq, {
        %cLt:b = cultl %p1, %lim
        jnz %cLt, {
          %tLt:b = cultl %p2, %lim
          jnz %tLt, {
            %fLt:b = cultl %p3, %lim
            jnz %fLt, {
              %cSl:l = add %slotBase, %p1
              %c12:l = mul %cSl, 12
              %pcm:l = add %metaBase, %c12
              %cOff32:w = load %pcm
              %cOff:l = extuw %cOff32
              %pcm4:l = add %pcm, 4
              %cW32:w = load %pcm4
              %cW:l = extuw %cW32
              %tSl:l = add %slotBase, %p2
              %t12:l = mul %tSl, 12
              %ptm:l = add %metaBase, %t12
              %tOff32:w = load %ptm
              %tOff:l = extuw %tOff32
              %ptm4:l = add %ptm, 4
              %tW32:w = load %ptm4
              %tW:l = extuw %tW32
              %fSl:l = add %slotBase, %p3
              %f12:l = mul %fSl, 12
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
                        %pc:l = add %slBase, %cOff4
                        %c0:w = load %pc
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
                          %ok:l = call $wa_check_ite(%cec, %c0, %tl, %fl, %ol, %ba)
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
      %ge8:b = culel 8, %tag
      jnz %ge8, {
        %le10:b = culel %tag, 10
        jnz %le10, {
          %pp3:l = add %opPtr, 16
          %p3_32:w = load %pp3
          %p3:l = extuw %p3_32
          %wEq:b = ceql %outW, %p0
          jnz %wEq, {
            %wBd:b = cultl %p0, 0x1000000
            jnz %wBd, {
              %nwBd:b = cultl %p1, 0x1000000
              jnz %nwBd, {
                %aLt:b = cultl %p2, %lim
                jnz %aLt, {
                  %sLt:b = cultl %p3, %lim
                  jnz %sLt, {
                    %aSl:l = add %slotBase, %p2
                    %a12:l = mul %aSl, 12
                    %pam:l = add %metaBase, %a12
                    %aOff32:w = load %pam
                    %aOff:l = extuw %aOff32
                    %pam4:l = add %pam, 4
                    %aW32:w = load %pam4
                    %aW:l = extuw %aW32
                    %sSl:l = add %slotBase, %p3
                    %s12:l = mul %sSl, 12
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
                          %ok:l = call $wa_check_shift(%cec, %aPtr, %sPtr, %outPtr, %auxPtr, %pk)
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
          %wEq1:b = ceql %outW, 1
          jnz %wEq1, {
            %aLt:b = cultl %p1, %lim
            jnz %aLt, {
              %bLt:b = cultl %p2, %lim
              jnz %bLt, {
                %aSl:l = add %slotBase, %p1
                %a12:l = mul %aSl, 12
                %pam:l = add %metaBase, %a12
                %aOff32:w = load %pam
                %aOff:l = extuw %aOff32
                %pam4:l = add %pam, 4
                %aW32:w = load %pam4
                %aW:l = extuw %aW32
                %bSl:l = add %slotBase, %p2
                %b12:l = mul %bSl, 12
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
                        %ok:l = call $wa_check_eq(%cec, %aPtr, %bPtr, %outPtr, %auxPtr, %p0)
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
                          %ok:l = call $wa_check_cmp(%cec, %aPtr, %bPtr, %outPtr, %auxPtr, %ws)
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

@[expose] def mwCheckGateHiFn : Fn :=
  ⟨"mw_check_gate_hi", [i64, i64, i64, i64, i64, i64], [i64], mwCheckGateHiBody⟩

/-! ## 5. Modular `.call` Op Checker (`mw_check_eq_lits`, `mw_check_call_op`) -/

/-- Compare `n` contiguous `u32` AIG literals at `pA` and `pB` for exact wordwise equality. -/
@[expose] def mwCheckEqLitsBody : Func [i64, i64, i64] [i64] :=
  tqbe(%pA:l, %pB:l, %n:l) -> l {
    %z0:b = ceql %n, 0
    jnz %z0, { ret 1 }, {
      loop @eqLp(%j:l = 0) -> @eqDone() {
        %j4:l = shl %j, 2
        %pa:l = add %pA, %j4
        %al:w = load %pa
        %pb:l = add %pB, %j4
        %bl:w = load %pb
        %eq:b = ceqw %al, %bl
        jnz %eq, {
          %j1:l = add %j, 1
          %more:b = cultl %j1, %n
          jnz %more, continue @eqLp(%j1), break @eqDone()
        }, { ret 0 }
      }
      ret 1
    }
  }

@[expose] def mwCheckEqLitsFn : Fn :=
  ⟨"mw_check_eq_lits", [i64, i64, i64], [i64], mwCheckEqLitsBody⟩

/-- Check tag `20` (`.call calleeIdx inW outW argSlot`) with `(fnIdx <<< 32) ||| fr` packed in
`fnFrPk` to stay strictly `≤ 6` register args. Verifies acyclic callee (`p0 < fnIdx`), bottom-up
child frame (`childFr < fr`), frame/function signature agreement, and bit-exact argument & result
AIG literal equality. -/
@[expose] def mwCheckCallOpBody : Func [i64, i64, i64, i64, i64, i64] [i64] :=
  tqbe(%pkg:l, %wit:l, %opOff:l, %fnFrPk:l, %slotBase:l, %s:l) -> l {
    %fnIdx:l = shr %fnFrPk, 32
    %fr:l = and %fnFrPk, 0xFFFFFFFF
    %pNFns:l = add %wit, 4
    %nFns32:w = load %pNFns
    %nFns:l = extuw %nFns32
    %pNFr:l = add %wit, 8
    %nFr32:w = load %pNFr
    %nFr:l = extuw %nFr32
    %pNSl:l = add %wit, 12
    %nSl32:w = load %pNSl
    %nSl:l = extuw %nSl32
    %fnMeta:l = add %wit, 40
    %nFns8:l = shl %nFns, 3
    %frMeta:l = add %fnMeta, %nFns8
    %nFr8:l = shl %nFr, 3
    %metaBase:l = add %frMeta, %nFr8
    %metaBytes:l = mul %nSl, 12
    %slBase:l = add %metaBase, %metaBytes
    %lim:l = add 1, %s
    %gSlot:l = add %slotBase, %lim
    %gSlot12:l = mul %gSlot, 12
    %pSm:l = add %metaBase, %gSlot12
    %outOff32:w = load %pSm
    %outOff:l = extuw %outOff32
    %pSm4:l = add %pSm, 4
    %outW32:w = load %pSm4
    %outW:l = extuw %outW32
    %pSm8:l = add %pSm, 8
    %chFr32:w = load %pSm8
    %chFr:l = extuw %chFr32
    %opPtr:l = add %pkg, %opOff
    %pp0:l = add %opPtr, 4
    %p0_32:w = load %pp0
    %p0:l = extuw %p0_32
    %pp1:l = add %opPtr, 8
    %p1_32:w = load %pp1
    %p1:l = extuw %p1_32
    %pp2:l = add %opPtr, 12
    %p2_32:w = load %pp2
    %p2:l = extuw %p2_32
    %pp3:l = add %opPtr, 16
    %p3_32:w = load %pp3
    %p3:l = extuw %p3_32
    %calOk:b = cultl %p0, %fnIdx
    jnz %calOk, {
      %chOk:b = cultl %chFr, %fr
      jnz %chOk, {
        %ch8:l = shl %chFr, 3
        %pChM:l = add %frMeta, %ch8
        %chFn32:w = load %pChM
        %chFn:l = extuw %chFn32
        %chFnOk:b = ceql %chFn, %p0
        jnz %chFnOk, {
          %pChM4:l = add %pChM, 4
          %cBase32:w = load %pChM4
          %cBase:l = extuw %cBase32
          %p0_8:l = shl %p0, 3
          %pCFnM:l = add %fnMeta, %p0_8
          %cFnOff32:w = load %pCFnM
          %cFnOff:l = extuw %cFnOff32
          %pCFh:l = add %pkg, %cFnOff
          %cInW32:w = load %pCFh
          %cInW:l = extuw %cInW32
          %pCFh4:l = add %pCFh, 4
          %cOutW32:w = load %pCFh4
          %cOutW:l = extuw %cOutW32
          %pCFh8:l = add %pCFh, 8
          %cOutS32:w = load %pCFh8
          %cOutS:l = extuw %cOutS32
          %inEq:b = ceql %cInW, %p1
          jnz %inEq, {
            %outEq:b = ceql %cOutW, %p2
            jnz %outEq, {
              %sOutEq:b = ceql %outW, %p2
              jnz %sOutEq, {
                %argLt:b = cultl %p3, %lim
                jnz %argLt, {
                  %argSl:l = add %slotBase, %p3
                  %arg12:l = mul %argSl, 12
                  %pArgM:l = add %metaBase, %arg12
                  %argOff32:w = load %pArgM
                  %argOff:l = extuw %argOff32
                  %pArgM4:l = add %pArgM, 4
                  %argW32:w = load %pArgM4
                  %argW:l = extuw %argW32
                  %argWEq:b = ceql %argW, %p1
                  jnz %argWEq, {
                    %cB12:l = mul %cBase, 12
                    %pCInM:l = add %metaBase, %cB12
                    %cInOff32:w = load %pCInM
                    %cInOff:l = extuw %cInOff32
                    %cInOff4:l = shl %cInOff, 2
                    %cInPtr:l = add %slBase, %cInOff4
                    %argOff4:l = shl %argOff, 2
                    %argPtr:l = add %slBase, %argOff4
                    %okIn:l = call $mw_check_eq_lits(%cInPtr, %argPtr, %p1)
                    %zIn:b = ceql %okIn, 0
                    jnz %zIn, { ret 0 }, {
                      %cOSl:l = add %cBase, %cOutS
                      %cO12:l = mul %cOSl, 12
                      %pCOM:l = add %metaBase, %cO12
                      %cOutOff32:w = load %pCOM
                      %cOutOff:l = extuw %cOutOff32
                      %cOutOff4:l = shl %cOutOff, 2
                      %cOutPtr:l = add %slBase, %cOutOff4
                      %outOff4:l = shl %outOff, 2
                      %outPtr:l = add %slBase, %outOff4
                      %okOut:l = call $mw_check_eq_lits(%outPtr, %cOutPtr, %p2)
                      ret %okOut
                    }
                  }, { ret 0 }
                }, { ret 0 }
              }, { ret 0 }
            }, { ret 0 }
          }, { ret 0 }
        }, { ret 0 }
      }, { ret 0 }
    }, { ret 0 }
  }

@[expose] def mwCheckCallOpFn : Fn :=
  ⟨"mw_check_call_op", [i64, i64, i64, i64, i64, i64], [i64], mwCheckCallOpBody⟩

/-! ## 6. Single-Frame Checker (`mw_check_frame`) & Root-I/O Checker (`mw_check_root_io`) -/

/-- Validate one call frame `fr < nFrames`: `FrameWitOk`. Dispatches every statement to
`mw_check_wire_lo`, `mw_check_wire_hi`, `mw_check_call_op`, `mw_check_gate_lo`, or
`mw_check_gate_hi`, advancing `opOff` by `w2agOpBytes`. -/
@[expose] def mwCheckFrameBody : Func [i64, i64, i64, i64] [i64] :=
  tqbe(%pkg:l, %cec:l, %wit:l, %fr:l) -> l {
    %pNFns:l = add %wit, 4
    %nFns32:w = load %pNFns
    %nFns:l = extuw %nFns32
    %pNFr:l = add %wit, 8
    %nFr32:w = load %pNFr
    %nFr:l = extuw %nFr32
    %pNSl:l = add %wit, 12
    %nSl32:w = load %pNSl
    %nSl:l = extuw %nSl32
    %pNSL:l = add %wit, 16
    %nSL32:w = load %pNSL
    %nSL:l = extuw %nSL32
    %fnMeta:l = add %wit, 40
    %nFns8:l = shl %nFns, 3
    %frMeta:l = add %fnMeta, %nFns8
    %nFr8:l = shl %nFr, 3
    %metaBase:l = add %frMeta, %nFr8
    %metaBytes:l = mul %nSl, 12
    %slBase:l = add %metaBase, %metaBytes
    %fr8:l = shl %fr, 3
    %pFrM:l = add %frMeta, %fr8
    %fnIdx32:w = load %pFrM
    %fnIdx:l = extuw %fnIdx32
    %pFrM4:l = add %pFrM, 4
    %slotBase32:w = load %pFrM4
    %slotBase:l = extuw %slotBase32
    %fnOk:b = cultl %fnIdx, %nFns
    jnz %fnOk, {
      %fn8:l = shl %fnIdx, 3
      %pFnM:l = add %fnMeta, %fn8
      %fOff32:w = load %pFnM
      %fOff:l = extuw %fOff32
      %pFh:l = add %pkg, %fOff
      %inW32:w = load %pFh
      %inW:l = extuw %inW32
      %pFh4:l = add %pFh, 4
      %outW32:w = load %pFh4
      %outW:l = extuw %outW32
      %pFh8:l = add %pFh, 8
      %outS32:w = load %pFh8
      %outS:l = extuw %outS32
      %pFh12:l = add %pFh, 12
      %nSt32:w = load %pFh12
      %nSt:l = extuw %nSt32
      %sb1:l = add %slotBase, 1
      %sbEnd:l = add %sb1, %nSt
      %slFit:b = culel %sbEnd, %nSl
      jnz %slFit, {
        %sb12:l = mul %slotBase, 12
        %pS0:l = add %metaBase, %sb12
        %s0Off32:w = load %pS0
        %s0Off:l = extuw %s0Off32
        %pS04:l = add %pS0, 4
        %s0W32:w = load %pS04
        %s0W:l = extuw %s0W32
        %inEq:b = ceql %s0W, %inW
        jnz %inEq, {
          %s0End:l = add %s0Off, %inW
          %s0Fit:b = culel %s0End, %nSL
          jnz %s0Fit, {
            %osSl:l = add %slotBase, %outS
            %os12:l = mul %osSl, 12
            %pOS:l = add %metaBase, %os12
            %pOS4:l = add %pOS, 4
            %osW32:w = load %pOS4
            %osW:l = extuw %osW32
            %osEq:b = ceql %osW, %outW
            jnz %osEq, {
              %st0:b = ceql %nSt, 0
              jnz %st0, { ret 1 }, {
                %fnSh:l = shl %fnIdx, 32
                %fnFrPk:l = or %fnSh, %fr
                %op0:l = add %fOff, 16
                loop @sLp(%s:l = 0, %opOff:l = %op0) -> @sDone() {
                  %gSlot:l = add %sb1, %s
                  %g12:l = mul %gSlot, 12
                  %pSm:l = add %metaBase, %g12
                  %o32:w = load %pSm
                  %off:l = extuw %o32
                  %pSm4:l = add %pSm, 4
                  %ow32:w = load %pSm4
                  %sOutW:l = extuw %ow32
                  %endO:l = add %off, %sOutW
                  %oFit:b = culel %endO, %nSL
                  jnz %oFit, {
                    %wBd:b = culel %sOutW, 1048576
                    jnz %wBd, {
                      %opP:l = add %pkg, %opOff
                      %tag32:w = load %opP
                      %tag:l = extuw %tag32
                      %pp0:l = add %opP, 4
                      %p0_32:w = load %pp0
                      %p0:l = extuw %p0_32
                      %is0:b = ceql %tag, 0
                      %p0p:l = add %p0, 31
                      %nl:l = shr %p0p, 5
                      %nl4:l = shl %nl, 2
                      %st0B:l = add 12, %nl4
                      %is1:b = ceql %tag, 1
                      %le7:b = culel %tag, 7
                      %ge11:b = culel 11, %tag
                      %le13:b = culel %tag, 13
                      %b11:b = and %ge11, %le13
                      %ge16:b = culel 16, %tag
                      %le18:b = culel %tag, 18
                      %b16:b = and %ge16, %le18
                      %m1:b = or %le7, %b11
                      %is16:b = or %m1, %b16
                      %stA:l = select %is16, 16, 20
                      %stB:l = select %is1, 12, %stA
                      %step:l = select %is0, %st0B, %stB
                      %nxOp:l = add %opOff, %step
                      %s1:l = add %s, 1
                      %isWLo:b = culel %tag, 1
                      jnz %isWLo, {
                        %off4:l = shl %off, 2
                        %outPtr:l = add %slBase, %off4
                        %ok:l = call $mw_check_wire_lo(
                          %pkg, %wit, %opOff, %slotBase, %s, %outPtr)
                        %z:b = ceql %ok, 0
                        jnz %z, { ret 0 }, {
                          %more:b = cultl %s1, %nSt
                          jnz %more, continue @sLp(%s1, %nxOp), break @sDone()
                        }
                      }, {
                        %ge14:b = culel 14, %tag
                        %isWHi:b = and %ge14, %le18
                        jnz %isWHi, {
                          %off4:l = shl %off, 2
                          %outPtr:l = add %slBase, %off4
                          %ok:l = call $mw_check_wire_hi(
                            %pkg, %wit, %opOff, %slotBase, %s, %outPtr)
                          %z:b = ceql %ok, 0
                          jnz %z, { ret 0 }, {
                            %more:b = cultl %s1, %nSt
                            jnz %more, continue @sLp(%s1, %nxOp), break @sDone()
                          }
                        }, {
                          %isCall:b = ceql %tag, 20
                          jnz %isCall, {
                            %ok:l = call $mw_check_call_op(
                              %pkg, %wit, %opOff, %fnFrPk, %slotBase, %s)
                            %z:b = ceql %ok, 0
                            jnz %z, { ret 0 }, {
                              %more:b = cultl %s1, %nSt
                              jnz %more, continue @sLp(%s1, %nxOp), break @sDone()
                            }
                          }, {
                            jnz %le7, {
                              %ok:l = call $mw_check_gate_lo(
                                %pkg, %cec, %wit, %opOff, %slotBase, %s)
                              %z:b = ceql %ok, 0
                              jnz %z, { ret 0 }, {
                                %more:b = cultl %s1, %nSt
                                jnz %more, continue @sLp(%s1, %nxOp), break @sDone()
                              }
                            }, {
                              %ok:l = call $mw_check_gate_hi(
                                %pkg, %cec, %wit, %opOff, %slotBase, %s)
                              %z:b = ceql %ok, 0
                              jnz %z, { ret 0 }, {
                                %more:b = cultl %s1, %nSt
                                jnz %more, continue @sLp(%s1, %nxOp), break @sDone()
                              }
                            }
                          }
                        }
                      }
                    }, { ret 0 }
                  }, { ret 0 }
                }
                ret 1
              }
            }, { ret 0 }
          }, { ret 0 }
        }, { ret 0 }
      }, { ret 0 }
    }, { ret 0 }
  }

@[expose] def mwCheckFrameFn : Fn :=
  ⟨"mw_check_frame", [i64, i64, i64, i64], [i64], mwCheckFrameBody⟩

/-- Check `poIdx[0 .. nPo - 1]` against `cec.outs[0 .. nPo - 1].1`. -/
@[expose] def mwCheckRootPoBody : Func [i64, i64, i64, i64, i64] [i64] :=
  tqbe(%cecOutBase:l, %poBase:l, %rOutPtr:l, %rOut:l, %nPo:l) -> l {
    %po0:b = ceql %nPo, 0
    jnz %po0, { ret 1 }, {
      loop @poLp(%j:l = 0) -> @poDone() {
        %j4:l = shl %j, 2
        %pp:l = add %poBase, %j4
        %p32:w = load %pp
        %p:l = extuw %p32
        %pOk:b = cultl %p, %rOut
        jnz %pOk, {
          %p4:l = shl %p, 2
          %ps:l = add %rOutPtr, %p4
          %sl:w = load %ps
          %j8:l = shl %j, 3
          %pc:l = add %cecOutBase, %j8
          %cl:w = load %pc
          %eq:b = ceqw %cl, %sl
          jnz %eq, {
            %j1:l = add %j, 1
            %more:b = cultl %j1, %nPo
            jnz %more, continue @poLp(%j1), break @poDone()
          }, { ret 0 }
        }, { ret 0 }
      }
      ret 1
    }
  }

@[expose] def mwCheckRootPoFn : Fn :=
  ⟨"mw_check_root_po", [i64, i64, i64, i64, i64], [i64], mwCheckRootPoBody⟩

/-- Check `rmapBind[0 .. nFl - 1]` against `cec.outs[nPo + u].1` up to polarity `inv`. -/
@[expose] def mwCheckRootRmapBody : Func [i64, i64, i64, i64, i64, i64] [i64] :=
  tqbe(%cecFlBase:l, %rmBase:l, %rOutPtr:l, %rSt:l, %rOut:l, %nFl:l) -> l {
    %fl0:b = ceql %nFl, 0
    jnz %fl0, { ret 1 }, {
      loop @flLp(%u:l = 0) -> @flDone() {
        %u4:l = shl %u, 2
        %pr:l = add %rmBase, %u4
        %rw:w = load %pr
        %gi32:w = shr %rw, 1
        %gi:l = extuw %gi32
        %giOk:b = cultl %gi, %rSt
        jnz %giOk, {
          %inv:w = and %rw, 1
          %idx:l = add %rOut, %gi
          %idx4:l = shl %idx, 2
          %ps:l = add %rOutPtr, %idx4
          %sl:w = load %ps
          %exp:w = xor %sl, %inv
          %u8:l = shl %u, 3
          %pc:l = add %cecFlBase, %u8
          %cl:w = load %pc
          %eq:b = ceqw %cl, %exp
          jnz %eq, {
            %u1:l = add %u, 1
            %more:b = cultl %u1, %nFl
            jnz %more, continue @flLp(%u1), break @flDone()
          }, { ret 0 }
        }, { ret 0 }
      }
      ret 1
    }
  }

@[expose] def mwCheckRootRmapFn : Fn :=
  ⟨"mw_check_root_rmap", [i64, i64, i64, i64, i64, i64], [i64], mwCheckRootRmapBody⟩

/-- Check that `n` root input literals at `rInPtr` are `CEC2` primary-input atoms (`≤ nPi`). -/
@[expose] def mwCheckRootInBody : Func [i64, i64, i64] [i64] :=
  tqbe(%rInPtr:l, %rInW:l, %nPi:l) -> l {
    %in0:b = ceql %rInW, 0
    jnz %in0, { ret 1 }, {
      loop @inLp(%k:l = 0) -> @inDone() {
        %k4:l = shl %k, 2
        %pi:l = add %rInPtr, %k4
        %il:w = load %pi
        %va32:w = shr %il, 1
        %va:l = extuw %va32
        %vaOk:b = culel %va, %nPi
        jnz %vaOk, {
          %k1:l = add %k, 1
          %more:b = cultl %k1, %rInW
          jnz %more, continue @inLp(%k1), break @inDone()
        }, { ret 0 }
      }
      ret 1
    }
  }

@[expose] def mwCheckRootInFn : Fn :=
  ⟨"mw_check_root_in", [i64, i64, i64], [i64], mwCheckRootInBody⟩

/-- Validate `RootIoOkRaw`: root frame matches last function, root input literals are `CEC2`
primary-input atoms (`≤ nPi`), `poIdx[0 .. nConnPo - 1]` match `cec.outs[0 .. nConnPo - 1].1`,
and `rmapBind[0 .. nFlop - 1]` match `cec.outs[nConnPo + u].1` up to polarity `inv`. -/
@[expose] def mwCheckRootIoBody : Func [i64, i64, i64] [i64] :=
  tqbe(%pkg:l, %cec:l, %wit:l) -> l {
    %pNFns:l = add %wit, 4
    %nFns32:w = load %pNFns
    %nFns:l = extuw %nFns32
    %pNFr:l = add %wit, 8
    %nFr32:w = load %pNFr
    %nFr:l = extuw %nFr32
    %pNSl:l = add %wit, 12
    %nSl32:w = load %pNSl
    %nSl:l = extuw %nSl32
    %pNSL:l = add %wit, 16
    %nSL32:w = load %pNSL
    %nSL:l = extuw %nSL32
    %pNAux:l = add %wit, 20
    %nAux32:w = load %pNAux
    %nAux:l = extuw %nAux32
    %pNPo:l = add %wit, 24
    %nPo32:w = load %pNPo
    %nPo:l = extuw %nPo32
    %pNFl:l = add %wit, 28
    %nFl32:w = load %pNFl
    %nFl:l = extuw %nFl32
    %pRSt:l = add %wit, 32
    %rSt32:w = load %pRSt
    %rSt:l = extuw %rSt32
    %pROut:l = add %wit, 36
    %rOut32:w = load %pROut
    %rOut:l = extuw %rOut32
    %fnMeta:l = add %wit, 40
    %nFns8:l = shl %nFns, 3
    %frMeta:l = add %fnMeta, %nFns8
    %nFr8:l = shl %nFr, 3
    %metaBase:l = add %frMeta, %nFr8
    %metaBytes:l = mul %nSl, 12
    %slBase:l = add %metaBase, %metaBytes
    %slBytes:l = shl %nSL, 2
    %auxBase:l = add %slBase, %slBytes
    %auxBytes:l = shl %nAux, 2
    %poBase:l = add %auxBase, %auxBytes
    %poBytes:l = shl %nPo, 2
    %rmBase:l = add %poBase, %poBytes
    %lastFr:l = sub %nFr, 1
    %lastFr8:l = shl %lastFr, 3
    %pRFrM:l = add %frMeta, %lastFr8
    %rFn32:w = load %pRFrM
    %rFn:l = extuw %rFn32
    %pRFrM4:l = add %pRFrM, 4
    %rBase32:w = load %pRFrM4
    %rBase:l = extuw %rBase32
    %lastFn:l = sub %nFns, 1
    %rFnOk:b = ceql %rFn, %lastFn
    jnz %rFnOk, {
      %lastFn8:l = shl %lastFn, 3
      %pRFnM:l = add %fnMeta, %lastFn8
      %rFnOff32:w = load %pRFnM
      %rFnOff:l = extuw %rFnOff32
      %pRFh:l = add %pkg, %rFnOff
      %rInW32:w = load %pRFh
      %rInW:l = extuw %rInW32
      %pRFh4:l = add %pRFh, 4
      %rFnOutW32:w = load %pRFh4
      %rFnOutW:l = extuw %rFnOutW32
      %pRFh8:l = add %pRFh, 8
      %rOutS32:w = load %pRFh8
      %rOutS:l = extuw %rOutS32
      %sumOut:l = add %rSt, %rOut
      %sumOk:b = ceql %rFnOutW, %sumOut
      jnz %sumOk, {
        %rOutSl:l = add %rBase, %rOutS
        %rOut12:l = mul %rOutSl, 12
        %pROM:l = add %metaBase, %rOut12
        %rOutOff32:w = load %pROM
        %rOutOff:l = extuw %rOutOff32
        %pROM4:l = add %pROM, 4
        %rOutW32:w = load %pROM4
        %rOutW:l = extuw %rOutW32
        %rwOk:b = ceql %rOutW, %rFnOutW
        jnz %rwOk, {
          %pPi:l = add %cec, 8
          %nPi32:w = load %pPi
          %nPi:l = extuw %nPi32
          %pG:l = add %cec, 12
          %nG32:w = load %pG
          %nG:l = extuw %nG32
          %nG8:l = shl %nG, 3
          %c20:l = add %cec, 20
          %cecOutBase:l = add %c20, %nG8
          %rB12:l = mul %rBase, 12
          %pRIM:l = add %metaBase, %rB12
          %rInOff32:w = load %pRIM
          %rInOff:l = extuw %rInOff32
          %rInOff4:l = shl %rInOff, 2
          %rInPtr:l = add %slBase, %rInOff4
          %okIn:l = call $mw_check_root_in(%rInPtr, %rInW, %nPi)
          %zIn:b = ceql %okIn, 0
          jnz %zIn, { ret 0 }, {
            %rOutOff4:l = shl %rOutOff, 2
            %rOutPtr:l = add %slBase, %rOutOff4
            %okPo:l = call $mw_check_root_po(%cecOutBase, %poBase, %rOutPtr, %rOut, %nPo)
            %zPo:b = ceql %okPo, 0
            jnz %zPo, { ret 0 }, {
              %nPo8:l = shl %nPo, 3
              %cecFlBase:l = add %cecOutBase, %nPo8
              %okRm:l = call $mw_check_root_rmap(
                %cecFlBase, %rmBase, %rOutPtr, %rSt, %rOut, %nFl)
              ret %okRm
            }
          }
        }, { ret 0 }
      }, { ret 0 }
    }, { ret 0 }
  }

@[expose] def mwCheckRootIoFn : Fn :=
  ⟨"mw_check_root_io", [i64, i64, i64], [i64], mwCheckRootIoBody⟩

/-! ## 7. Exported Entry Point (`check_mod_word_miter`) & Combined Module (`wordAigModAll`) -/

/-- Exported `check_mod_word_miter(pkg, pkgLen, cec, cecLen, wit, witLen) -> {0, 1}`:
validates `W2AG` v1, `CEC2` v2, and `MWW1` headers/lengths/bounds, `CEC2` topological WF, `fnMeta`
partition + op spans, all `nFrames` bottom-up call frames, and root I/O + `rmap` miter bindings.
Returns `1` iff `ModWordMiterOk`. -/
@[expose] def checkModWordMiterBody : Func [i64, i64, i64, i64, i64, i64] [i64] :=
  tqbe(%pkg:l, %pkgLen:l, %cec:l, %cecLen:l, %wit:l, %witLen:l) -> l {
    %pSmall:b = cultl %pkgLen, 12
    jnz %pSmall, { ret 0 }, {
      %cSmall:b = cultl %cecLen, 20
      jnz %cSmall, { ret 0 }, {
        %wSmall:b = cultl %witLen, 40
        jnz %wSmall, { ret 0 }, {
          %pMag:w = load %pkg
          %pMagOk:b = ceqw %pMag, 0x47413257
          jnz %pMagOk, {
            %pVerP:l = add %pkg, 4
            %pVer:w = load %pVerP
            %pVerOk:b = ceqw %pVer, 1
            jnz %pVerOk, {
              %cMag:w = load %cec
              %cMagOk:b = ceqw %cMag, 0x32434543
              jnz %cMagOk, {
                %cVerP:l = add %cec, 4
                %cVer:w = load %cVerP
                %cVerOk:b = ceqw %cVer, 2
                jnz %cVerOk, {
                  %wMag:w = load %wit
                  %wMagOk:b = ceqw %wMag, 0x3157574D
                  jnz %wMagOk, {
                    %pPi:l = add %cec, 8
                    %nPi32:w = load %pPi
                    %nPi:l = extuw %nPi32
                    %pG:l = add %cec, 12
                    %nG32:w = load %pG
                    %nG:l = extuw %nG32
                    %pO:l = add %cec, 16
                    %nO32:w = load %pO
                    %nO:l = extuw %nO32
                    %nAt:l = add %nPi, 1
                    %totN:l = add %nAt, %nG
                    %nOk:b = cultl %totN, 0x04000000
                    jnz %nOk, {
                      %oPos:b = culel 1, %nO
                      jnz %oPos, {
                        %oBd:b = culel %nO, 1048576
                        jnz %oBd, {
                          %nG8:l = shl %nG, 3
                          %nO8:l = shl %nO, 3
                          %c1:l = add 20, %nG8
                          %expCL:l = add %c1, %nO8
                          %cLenOk:b = ceql %cecLen, %expCL
                          jnz %cLenOk, {
                            %pPFns:l = add %pkg, 8
                            %pNFns32:w = load %pPFns
                            %pNFns:l = extuw %pNFns32
                            %pWFns:l = add %wit, 4
                            %nFns32:w = load %pWFns
                            %nFns:l = extuw %nFns32
                            %fnEq:b = ceql %pNFns, %nFns
                            jnz %fnEq, {
                              %fnPos:b = culel 1, %nFns
                              jnz %fnPos, {
                                %fnBd:b = cultl %nFns, 0x1000000
                                jnz %fnBd, {
                                  %pNFr:l = add %wit, 8
                                  %nFr32:w = load %pNFr
                                  %nFr:l = extuw %nFr32
                                  %frPos:b = culel 1, %nFr
                                  jnz %frPos, {
                                    %frBd:b = cultl %nFr, 0x1000000
                                    jnz %frBd, {
                                      %pNSl:l = add %wit, 12
                                      %nSl32:w = load %pNSl
                                      %nSl:l = extuw %nSl32
                                      %slBd:b = cultl %nSl, 0x10000000
                                      jnz %slBd, {
                                        %pNSL:l = add %wit, 16
                                        %nSL32:w = load %pNSL
                                        %nSL:l = extuw %nSL32
                                        %sLBd:b = cultl %nSL, 0x20000000
                                        jnz %sLBd, {
                                          %pNAux:l = add %wit, 20
                                          %nAux32:w = load %pNAux
                                          %nAux:l = extuw %nAux32
                                          %axBd:b = cultl %nAux, 0x20000000
                                          jnz %axBd, {
                                            %pNPo:l = add %wit, 24
                                            %nPo32:w = load %pNPo
                                            %nPo:l = extuw %nPo32
                                            %pNFl:l = add %wit, 28
                                            %nFl32:w = load %pNFl
                                            %nFl:l = extuw %nFl32
                                            %oSum:l = add %nPo, %nFl
                                            %oEq:b = ceql %oSum, %nO
                                            jnz %oEq, {
                                              %ff:l = add %nFns, %nFr
                                              %ff8:l = shl %ff, 3
                                              %t1:l = add 40, %ff8
                                              %sl12:l = mul %nSl, 12
                                              %t2:l = add %t1, %sl12
                                              %litsSum:l = add %nSL, %nAux
                                              %litsSum2:l = add %litsSum, %oSum
                                              %lits4:l = shl %litsSum2, 2
                                              %expWL:l = add %t2, %lits4
                                              %wLenOk:b = ceql %witLen, %expWL
                                              jnz %wLenOk, {
                                                %cOk:l = call $mw_check_cec_wf(%cec)
                                                %zc:b = ceql %cOk, 0
                                                jnz %zc, { ret 0 }, {
                                                  %pOk:l = call $mw_check_pkg_table(
                                                    %pkg, %pkgLen, %wit)
                                                  %zp:b = ceql %pOk, 0
                                                  jnz %zp, { ret 0 }, {
                                                    loop @frLp(%fr:l = 0) -> @frDone() {
                                                      %fOk:l = call $mw_check_frame(
                                                        %pkg, %cec, %wit, %fr)
                                                      %zf:b = ceql %fOk, 0
                                                      jnz %zf, { ret 0 }, {
                                                        %fr1:l = add %fr, 1
                                                        %more:b = cultl %fr1, %nFr
                                                        jnz %more, continue @frLp(%fr1),
                                                          break @frDone()
                                                      }
                                                    }
                                                  %rOk:l = call $mw_check_root_io(%pkg, %cec, %wit)
                                                  ret %rOk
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
              }, { ret 0 }
            }, { ret 0 }
          }, { ret 0 }
        }
      }
    }
  }

@[expose] def checkModWordMiterFn : Fn :=
  ⟨"check_mod_word_miter", [i64, i64, i64, i64, i64, i64], [i64], checkModWordMiterBody⟩

/-- The 15 modular-checker functions added to `wordAigFns` (reusing all 9 core `wa_check_*` gate
checkers inside the same single verified x86-64 image!). -/
@[expose] def modWordFns : List Fn :=
  [ mwCheckCecWfFn, mwCheckFnSpanFn, mwCheckPkgTableFn
  , mwCheckWireLoFn, mwCheckWireHiFn
  , mwCheckGateLoFn, mwCheckGateHiFn
  , mwCheckEqLitsFn, mwCheckCallOpFn, mwCheckFrameFn
  , mwCheckRootInFn, mwCheckRootPoFn, mwCheckRootRmapFn, mwCheckRootIoFn
  , checkModWordMiterFn ]

/-- Complete 24-function unified QBE module serving `check_mod_word_miter` (`W2AG/CEC2/MWW1`)
(9 shared core `wa_check_*` arithmetic/gate checkers + 15 modular `mw_check_*` checkers) inside
ONE verified x86-64 image. -/
@[expose] def wordAigAllFns : List Fn :=
  wordAigFns ++ modWordFns

@[expose] def wordAigAllMod : Module :=
  { fns := wordAigAllFns }

end

end LeanQbe.T.Examples.Quartz.Backend.WordAigNative
