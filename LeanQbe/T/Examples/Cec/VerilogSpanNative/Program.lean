/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Notation
public import LeanQbe.T.Module

/-!
# Verified QBE-IR 4-Pass `VSP1` v1 Verilog-Span Checker
(`LeanQbe.T.Examples.Cec.VerilogSpanNative.Program`)

Pure read-only, zero-scratch, zero-malloc, `≤ 6`-argument QBE-IR module (`15` small functions)
checking `(nlBuf, nlLen, elagBuf, elagLen, witBuf, witLen) -> {0, 1}` in linear `O(N)` time,
matching `Spec.checkVerilogSpanWire` 1-to-1:
- `vsp_rd8`, `vsp_rd32`: bounds-checked little-endian byte and `u32` readers.
- `vsp_skip_line_cmt`, `vsp_skip_block_cmt`, `vsp_skip_ws_cmts`, `vsp_pass1`: Pass 1 contiguous
  byte-span coverage of raw Verilog source `nlBuf`.
- `vsp_pass2_insts`, `vsp_pass2_ports`: Pass 2 acyclic hierarchy & port-binding literal equality.
- `vsp_pass3_cells`: Pass 3 cell/assign/DFF/ICG/blackbox-cut cross-check against `ELAG` v1.
- `vsp_pass4_clk`, `vsp_pass4_dead_{flags,ops,flops,pos}`: Pass 4 clock/reset hops & dead-net
  isolation.
- `verilog_span_check`: top-level header + bounds + 4-pass driver returning `1` iff
  `Spec.checkVerilogSpanWire nlBs elagBs witBs = true`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.VerilogSpanNative

open LeanQbe.T

public section

/-- Read unsigned byte at `buf + pos` and zero-extend to `i64`. -/
@[expose] def vspRd8Fn : Fn := tqbe $vsp_rd8(%buf:l, %pos:l) -> l {
  %p:l = add %buf, %pos
  %b8:i8 = load %p
  %v:l = zext %b8
  ret %v
}

/-- Read 32-bit unsigned little-endian word `idx` at `buf + 4 * idx`. -/
@[expose] def vspRd32Fn : Fn := tqbe $vsp_rd32(%buf:l, %idx:l) -> l {
  %off:l = shl %idx, 2
  %p:l = add %buf, %off
  %w:w = load %p
  %v:l = zext %w
  ret %v
}

/-- Advance past `// ... \n` starting at `%pos`, returning index after `\n` or `%len`. -/
@[expose] def vspSkipLineCmtFn : Fn := tqbe $vsp_skip_line_cmt(%buf:l, %len:l, %pos:l) -> l {
  loop @lp(%p:l = %pos) {
    %done:b = cugel %p, %len
    jnz %done, { ret %len }, {
      %c:l = call $vsp_rd8(%buf, %p)
      %p1:l = add %p, 1
      %isNl:b = ceql %c, 10
      jnz %isNl, { ret %p1 }, { continue @lp(%p1) }
    }
  }
}

/-- Advance past `/* ... */` starting at `%pos`, returning `%len + 1` if unterminated. -/
@[expose] def vspSkipBlockCmtFn : Fn := tqbe $vsp_skip_block_cmt(%buf:l, %len:l, %pos:l) -> l {
  loop @lp(%p:l = %pos) {
    %p1:l = add %p, 1
    %oob:b = cugel %p1, %len
    jnz %oob, {
      %fail:l = add %len, 1
      ret %fail
    }, {
      %c0:l = call $vsp_rd8(%buf, %p)
      %isStar:b = ceql %c0, 42
      jnz %isStar, {
        %c1:l = call $vsp_rd8(%buf, %p1)
        %isSl:b = ceql %c1, 47
        jnz %isSl, {
          %p2:l = add %p, 2
          ret %p2
        }, { continue @lp(%p1) }
      }, { continue @lp(%p1) }
    }
  }
}

/-- Skip Verilog whitespace (` `, `\t`, `\n`, `\r`), `//...\n`, and `/*...*/` comments. -/
@[expose] def vspSkipWsCmtsFn : Fn := tqbe $vsp_skip_ws_cmts(%buf:l, %len:l, %pos:l) -> l {
  loop @lp(%p:l = %pos) {
    %done:b = cugel %p, %len
    jnz %done, { ret %p }, {
      %c:l = call $vsp_rd8(%buf, %p)
      %p1:l = add %p, 1
      %wSp:b = ceql %c, 32
      jnz %wSp, { continue @lp(%p1) }, {
        %wTb:b = ceql %c, 9
        jnz %wTb, { continue @lp(%p1) }, {
          %wNl:b = ceql %c, 10
          jnz %wNl, { continue @lp(%p1) }, {
            %wCr:b = ceql %c, 13
            jnz %wCr, { continue @lp(%p1) }, {
              %isSl:b = ceql %c, 47
              jnz %isSl, {
                %hasNxt:b = cultl %p1, %len
                jnz %hasNxt, {
                  %c1:l = call $vsp_rd8(%buf, %p1)
                  %isLine:b = ceql %c1, 47
                  jnz %isLine, {
                    %p2:l = add %p, 2
                    %nxtL:l = call $vsp_skip_line_cmt(%buf, %len, %p2)
                    continue @lp(%nxtL)
                  }, {
                    %isBlk:b = ceql %c1, 42
                    jnz %isBlk, {
                      %p2b:l = add %p, 2
                      %nxtB:l = call $vsp_skip_block_cmt(%buf, %len, %p2b)
                      %badB:b = cugtl %nxtB, %len
                      jnz %badB, {
                        %fail:l = add %len, 1
                        ret %fail
                      }, { continue @lp(%nxtB) }
                    }, { ret %p }
                  }
                }, { ret %p }
              }, { ret %p }
            }
          }
        }
      }
    }
  }
}

/-- Pass 1: verify `nSpans` spans partition `[0, nlLen)` modulo whitespace & comments. -/
@[expose] def vspPass1Fn : Fn := tqbe $vsp_pass1(%nlBuf:l, %nlLen:l, %witBuf:l, %nSpans:l) -> l {
  loop @lp(%idx:l = 0, %pos:l = 0) {
    %p1:l = call $vsp_skip_ws_cmts(%nlBuf, %nlLen, %pos)
    %done:b = cugel %idx, %nSpans
    jnz %done, {
      %eqEnd:b = ceql %p1, %nlLen
      %rc:l = select %eqEnd, 1, 0
      ret %rc
    }, {
      %badP:b = cugtl %p1, %nlLen
      jnz %badP, { ret 0 }, {
        %i3:l = mul %idx, 3
        %w0:l = add %i3, 10
        %w1:l = add %w0, 1
        %w2:l = add %w0, 2
        %sStart:l = call $vsp_rd32(%witBuf, %w0)
        %sEnd:l = call $vsp_rd32(%witBuf, %w1)
        %sKind:l = call $vsp_rd32(%witBuf, %w2)
        %eqSt:b = ceql %p1, %sStart
        jnz %eqSt, {
          %ltSE:b = cultl %sStart, %sEnd
          jnz %ltSE, {
            %leLen:b = culel %sEnd, %nlLen
            jnz %leLen, {
              %leKind:b = culel %sKind, 4
              jnz %leKind, {
                %idx1:l = add %idx, 1
                continue @lp(%idx1, %sEnd)
              }, { ret 0 }
            }, { ret 0 }
          }, { ret 0 }
        }, { ret 0 }
      }
    }
  }
}

/-- Pass 2a: verify instances (`spanIdx`, non-empty module name inside span, acyclic parent). -/
@[expose] def vspPass2InstsFn : Fn :=
  tqbe $vsp_pass2_insts(%witBuf:l, %nSpans:l, %oInst:l, %nInsts:l) -> l {
  loop @lp(%i:l = 0) {
    %done:b = cugel %i, %nInsts
    jnz %done, { ret 1 }, {
      %i4:l = shl %i, 2
      %w0:l = add %oInst, %i4
      %w1:l = add %w0, 1
      %w2:l = add %w0, 2
      %w3:l = add %w0, 3
      %spIdx:l = call $vsp_rd32(%witBuf, %w0)
      %nmOff:l = call $vsp_rd32(%witBuf, %w1)
      %nmLen:l = call $vsp_rd32(%witBuf, %w2)
      %parent:l = call $vsp_rd32(%witBuf, %w3)
      %spOob:b = cugel %spIdx, %nSpans
      jnz %spOob, { ret 0 }, {
        %sp3:l = mul %spIdx, 3
        %sw0:l = add %sp3, 10
        %sw1:l = add %sw0, 1
        %spStart:l = call $vsp_rd32(%witBuf, %sw0)
        %spEnd:l = call $vsp_rd32(%witBuf, %sw1)
        %lenZero:b = ceql %nmLen, 0
        jnz %lenZero, { ret 0 }, {
          %offBad:b = cultl %nmOff, %spStart
          jnz %offBad, { ret 0 }, {
            %nmEnd:l = add %nmOff, %nmLen
            %endBad:b = cugtl %nmEnd, %spEnd
            jnz %endBad, { ret 0 }, {
              %isRoot:b = ceql %parent, 4294967295
              jnz %isRoot, {
                %i1:l = add %i, 1
                continue @lp(%i1)
              }, {
                %parLt:b = cultl %parent, %i
                jnz %parLt, {
                  %i1b:l = add %i, 1
                  continue @lp(%i1b)
                }, { ret 0 }
              }
            }
          }
        }
      }
    }
  }
}

/-- Pass 2b: verify port bindings equate `ELAG` literals `netToLit[child] == netToLit[parent]`. -/
@[expose] def vspPass2PortsFn : Fn :=
  tqbe $vsp_pass2_ports(%elagBuf:l, %witBuf:l, %oPort:l, %oElagNet:l) -> l {
    %nInsts:l = call $vsp_rd32(%witBuf, 3:l)
    %nPorts:l = call $vsp_rd32(%witBuf, 4:l)
    %numNets:l = call $vsp_rd32(%elagBuf, 2:l)
    loop @lp(%p:l = 0) {
      %done:b = cugel %p, %nPorts
      jnz %done, { ret 1 }, {
        %p3:l = mul %p, 3
        %w0:l = add %oPort, %p3
        %w1:l = add %w0, 1
        %w2:l = add %w0, 2
        %instIdx:l = call $vsp_rd32(%witBuf, %w0)
        %childNet:l = call $vsp_rd32(%witBuf, %w1)
        %parentNet:l = call $vsp_rd32(%witBuf, %w2)
        %iOob:b = cugel %instIdx, %nInsts
        jnz %iOob, { ret 0 }, {
          %cOob:b = cugel %childNet, %numNets
          jnz %cOob, { ret 0 }, {
            %pOob:b = cugel %parentNet, %numNets
            jnz %pOob, { ret 0 }, {
              %ci:l = add %oElagNet, %childNet
              %pi:l = add %oElagNet, %parentNet
              %cLit:l = call $vsp_rd32(%elagBuf, %ci)
              %pLit:l = call $vsp_rd32(%elagBuf, %pi)
              %eqL:b = ceql %cLit, %pLit
              jnz %eqL, {
                %p1:l = add %p, 1
                continue @lp(%p1)
              }, { ret 0 }
            }
          }
        }
      }
    }
  }

/-- Pass 3: verify every cell record (`ASSIGN_COPY`, `COMB_OP`, `DFF_FLOP`, `ICG`,
`BLACKBOX_CUT`) against `ELAG` v1. -/
@[expose] def vspPass3CellsFn : Fn :=
  tqbe $vsp_pass3_cells(%elagBuf:l, %witBuf:l, %oElagPi:l, %oElagFlop:l,
      %oElagPo:l, %oCell:l) -> l {
    %nInsts:l = call $vsp_rd32(%witBuf, 3:l)
    %nCells:l = call $vsp_rd32(%witBuf, 5:l)
    %numNets:l = call $vsp_rd32(%elagBuf, 2:l)
    %nPi:l = call $vsp_rd32(%elagBuf, 3:l)
    %nFlop:l = call $vsp_rd32(%elagBuf, 4:l)
    %nPo:l = call $vsp_rd32(%elagBuf, 5:l)
    %nOp:l = call $vsp_rd32(%elagBuf, 7:l)
    %po2:l = shl %nPo, 1
    %oElagOp:l = add %oElagPo, %po2
    loop @lp(%c:l = 0) {
      %done:b = cugel %c, %nCells
      jnz %done, { ret 1 }, {
        %c6:l = mul %c, 6
        %w0:l = add %oCell, %c6
        %w1:l = add %w0, 1
        %w2:l = add %w0, 2
        %w3:l = add %w0, 3
        %w4:l = add %w0, 4
        %w5:l = add %w0, 5
        %instIdx:l = call $vsp_rd32(%witBuf, %w0)
        %kind:l = call $vsp_rd32(%witBuf, %w1)
        %eIdx:l = call $vsp_rd32(%witBuf, %w2)
        %aNet:l = call $vsp_rd32(%witBuf, %w3)
        %bNet:l = call $vsp_rd32(%witBuf, %w4)
        %outNet:l = call $vsp_rd32(%witBuf, %w5)
        %iOob:b = cugel %instIdx, %nInsts
        jnz %iOob, { ret 0 }, {
          %oOob:b = cugel %outNet, %numNets
          jnz %oOob, { ret 0 }, {
            %k0:b = ceql %kind, 0
            jnz %k0, {
              %opOob0:b = cugel %eIdx, %nOp
              jnz %opOob0, { ret 0 }, {
                %aOob0:b = cugel %aNet, %numNets
                jnz %aOob0, { ret 0 }, {
                  %bBad0:b = cugtl %bNet, 1
                  jnz %bBad0, { ret 0 }, {
                    %e4_0:l = shl %eIdx, 2
                    %ow0:l = add %oElagOp, %e4_0
                    %ow1:l = add %ow0, 1
                    %ow2:l = add %ow0, 2
                    %ow3:l = add %ow0, 3
                    %eo0:l = call $vsp_rd32(%elagBuf, %ow0)
                    %et0:l = call $vsp_rd32(%elagBuf, %ow1)
                    %ea0:l = call $vsp_rd32(%elagBuf, %ow2)
                    %eb0:l = call $vsp_rd32(%elagBuf, %ow3)
                    %m0o:b = ceql %eo0, %outNet
                    jnz %m0o, {
                      %m0t:b = ceql %et0, 1
                      jnz %m0t, {
                        %m0a:b = ceql %ea0, %aNet
                        jnz %m0a, {
                          %m0b:b = ceql %eb0, %bNet
                          jnz %m0b, {
                            %c1_0:l = add %c, 1
                            continue @lp(%c1_0)
                          }, { ret 0 }
                        }, { ret 0 }
                      }, { ret 0 }
                    }, { ret 0 }
                  }
                }
              }
            }, {
              %k1:b = ceql %kind, 1
              jnz %k1, {
                %opOob1:b = cugel %eIdx, %nOp
                jnz %opOob1, { ret 0 }, {
                  %e4_1:l = shl %eIdx, 2
                  %ow0_1:l = add %oElagOp, %e4_1
                  %ow2_1:l = add %ow0_1, 2
                  %ow3_1:l = add %ow0_1, 3
                  %eo1:l = call $vsp_rd32(%elagBuf, %ow0_1)
                  %ea1:l = call $vsp_rd32(%elagBuf, %ow2_1)
                  %eb1:l = call $vsp_rd32(%elagBuf, %ow3_1)
                  %m1o:b = ceql %eo1, %outNet
                  jnz %m1o, {
                    %m1a:b = ceql %ea1, %aNet
                    jnz %m1a, {
                      %m1b:b = ceql %eb1, %bNet
                      jnz %m1b, {
                        %c1_1:l = add %c, 1
                        continue @lp(%c1_1)
                      }, { ret 0 }
                    }, { ret 0 }
                  }, { ret 0 }
                }
              }, {
                %k2:b = ceql %kind, 2
                jnz %k2, {
                  %flOob:b = cugel %eIdx, %nFlop
                  jnz %flOob, { ret 0 }, {
                    %aOob2:b = cugel %aNet, %numNets
                    jnz %aOob2, { ret 0 }, {
                      %bOob2:b = cugel %bNet, %numNets
                      jnz %bOob2, { ret 0 }, {
                        %f3:l = mul %eIdx, 3
                        %fw0:l = add %oElagFlop, %f3
                        %fw1:l = add %fw0, 1
                        %fq:l = call $vsp_rd32(%elagBuf, %fw0)
                        %fnx:l = call $vsp_rd32(%elagBuf, %fw1)
                        %m2q:b = ceql %fq, %outNet
                        jnz %m2q, {
                          %m2n:b = ceql %fnx, %aNet
                          jnz %m2n, {
                            %c1_2:l = add %c, 1
                            continue @lp(%c1_2)
                          }, { ret 0 }
                        }, { ret 0 }
                      }
                    }
                  }
                }, {
                  %k3:b = ceql %kind, 3
                  jnz %k3, {
                    %opOob3:b = cugel %eIdx, %nOp
                    jnz %opOob3, { ret 0 }, {
                      %aOob3:b = cugel %aNet, %numNets
                      jnz %aOob3, { ret 0 }, {
                        %bOob3:b = cugel %bNet, %numNets
                        jnz %bOob3, { ret 0 }, {
                          %e4_3:l = shl %eIdx, 2
                          %ow0_3:l = add %oElagOp, %e4_3
                          %ow1_3:l = add %ow0_3, 1
                          %ow2_3:l = add %ow0_3, 2
                          %ow3_3:l = add %ow0_3, 3
                          %eo3:l = call $vsp_rd32(%elagBuf, %ow0_3)
                          %et3:l = call $vsp_rd32(%elagBuf, %ow1_3)
                          %ea3:l = call $vsp_rd32(%elagBuf, %ow2_3)
                          %eb3:l = call $vsp_rd32(%elagBuf, %ow3_3)
                          %m3o:b = ceql %eo3, %outNet
                          jnz %m3o, {
                            %m3t:b = ceql %et3, 2
                            jnz %m3t, {
                              %m3a:b = ceql %ea3, %aNet
                              jnz %m3a, {
                                %m3b:b = ceql %eb3, %bNet
                                jnz %m3b, {
                                  %c1_3:l = add %c, 1
                                  continue @lp(%c1_3)
                                }, { ret 0 }
                              }, { ret 0 }
                            }, { ret 0 }
                          }, { ret 0 }
                        }
                      }
                    }
                  }, {
                    %k4:b = ceql %kind, 4
                    jnz %k4, {
                      %e0:b = ceql %eIdx, 0
                      jnz %e0, {
                        %piOob:b = cugel %aNet, %nPi
                        jnz %piOob, { ret 0 }, {
                          %piW:l = add %oElagPi, %aNet
                          %piId:l = call $vsp_rd32(%elagBuf, %piW)
                          %m4i:b = ceql %piId, %outNet
                          jnz %m4i, {
                            %c1_4a:l = add %c, 1
                            continue @lp(%c1_4a)
                          }, { ret 0 }
                        }
                      }, {
                        %e1:b = ceql %eIdx, 1
                        jnz %e1, {
                          %poOob:b = cugel %aNet, %nPo
                          jnz %poOob, { ret 0 }, {
                            %a2:l = shl %aNet, 1
                            %poW:l = add %oElagPo, %a2
                            %poId:l = call $vsp_rd32(%elagBuf, %poW)
                            %m4o:b = ceql %poId, %outNet
                            jnz %m4o, {
                              %c1_4b:l = add %c, 1
                              continue @lp(%c1_4b)
                            }, { ret 0 }
                          }
                        }, { ret 0 }
                      }
                    }, { ret 0 }
                  }
                }
              }
            }
          }
        }
      }
    }
  }

/-- Pass 4a: verify every clock/reset trace hop (`0=BUF`, `1=INV`, `2=ICG_GATE`). -/
@[expose] def vspPass4ClkFn : Fn :=
  tqbe $vsp_pass4_clk(%elagBuf:l, %witBuf:l, %oElagNet:l, %oElagOp:l, %oClk:l) -> l {
    %nInsts:l = call $vsp_rd32(%witBuf, 3:l)
    %nClk:l = call $vsp_rd32(%witBuf, 6:l)
    %numNets:l = call $vsp_rd32(%elagBuf, 2:l)
    %nOp:l = call $vsp_rd32(%elagBuf, 7:l)
    loop @lp(%h:l = 0) {
      %done:b = cugel %h, %nClk
      jnz %done, { ret 1 }, {
        %h4:l = shl %h, 2
        %w0:l = add %oClk, %h4
        %w1:l = add %w0, 1
        %w2:l = add %w0, 2
        %w3:l = add %w0, 3
        %instIdx:l = call $vsp_rd32(%witBuf, %w0)
        %hKind:l = call $vsp_rd32(%witBuf, %w1)
        %srcNet:l = call $vsp_rd32(%witBuf, %w2)
        %dstNet:l = call $vsp_rd32(%witBuf, %w3)
        %sOob:b = cugel %srcNet, %numNets
        jnz %sOob, { ret 0 }, {
          %dOob:b = cugel %dstNet, %numNets
          jnz %dOob, { ret 0 }, {
            %hk0:b = ceql %hKind, 0
            jnz %hk0, {
              %iOob0:b = cugel %instIdx, %nInsts
              jnz %iOob0, { ret 0 }, {
                %di0:l = add %oElagNet, %dstNet
                %si0:l = add %oElagNet, %srcNet
                %dLit0:l = call $vsp_rd32(%elagBuf, %di0)
                %sLit0:l = call $vsp_rd32(%elagBuf, %si0)
                %eq0:b = ceql %dLit0, %sLit0
                jnz %eq0, {
                  %h1_0:l = add %h, 1
                  continue @lp(%h1_0)
                }, { ret 0 }
              }
            }, {
              %hk1:b = ceql %hKind, 1
              jnz %hk1, {
                %iOob1:b = cugel %instIdx, %nInsts
                jnz %iOob1, { ret 0 }, {
                  %di1:l = add %oElagNet, %dstNet
                  %si1:l = add %oElagNet, %srcNet
                  %dLit1:l = call $vsp_rd32(%elagBuf, %di1)
                  %sLit1:l = call $vsp_rd32(%elagBuf, %si1)
                  %sInv:l = xor %sLit1, 1
                  %eq1:b = ceql %dLit1, %sInv
                  jnz %eq1, {
                    %h1_1:l = add %h, 1
                    continue @lp(%h1_1)
                  }, { ret 0 }
                }
              }, {
                %hk2:b = ceql %hKind, 2
                jnz %hk2, {
                  %opOob:b = cugel %instIdx, %nOp
                  jnz %opOob, { ret 0 }, {
                    %o4:l = shl %instIdx, 2
                    %ow0:l = add %oElagOp, %o4
                    %ow1:l = add %ow0, 1
                    %ow2:l = add %ow0, 2
                    %eo:l = call $vsp_rd32(%elagBuf, %ow0)
                    %et:l = call $vsp_rd32(%elagBuf, %ow1)
                    %ea:l = call $vsp_rd32(%elagBuf, %ow2)
                    %m2o:b = ceql %eo, %dstNet
                    jnz %m2o, {
                      %m2t:b = ceql %et, 2
                      jnz %m2t, {
                        %m2a:b = ceql %ea, %srcNet
                        jnz %m2a, {
                          %h1_2:l = add %h, 1
                          continue @lp(%h1_2)
                        }, { ret 0 }
                      }, { ret 0 }
                    }, { ret 0 }
                  }
                }, { ret 0 }
              }
            }
          }
        }
      }
    }
  }

/-- Pass 4b-1: verify all `deadFlags[0..numNets)` are in `{0, 1}`. -/
@[expose] def vspPass4DeadFlagsFn : Fn :=
  tqbe $vsp_pass4_dead_flags(%witBuf:l, %oDead:l, %numNets:l) -> l {
    loop @lp(%id:l = 0) {
      %done:b = cugel %id, %numNets
      jnz %done, { ret 1 }, {
        %wi:l = add %oDead, %id
        %fl:l = call $vsp_rd32(%witBuf, %wi)
        %bad:b = cugtl %fl, 1
        jnz %bad, { ret 0 }, {
          %id1:l = add %id, 1
          continue @lp(%id1)
        }
      }
    }
  }

/-- Pass 4b-2: verify no live `ELAG` op reads a dead net. -/
@[expose] def vspPass4DeadOpsFn : Fn :=
  tqbe $vsp_pass4_dead_ops(%elagBuf:l, %witBuf:l, %oElagOp:l, %oDead:l, %numNets:l, %nOp:l) -> l {
    loop @lp(%k:l = 0) {
      %done:b = cugel %k, %nOp
      jnz %done, { ret 1 }, {
        %k4:l = shl %k, 2
        %w0:l = add %oElagOp, %k4
        %w1:l = add %w0, 1
        %w2:l = add %w0, 2
        %w3:l = add %w0, 3
        %outId:l = call $vsp_rd32(%elagBuf, %w0)
        %tag:l = call $vsp_rd32(%elagBuf, %w1)
        %aId:l = call $vsp_rd32(%elagBuf, %w2)
        %bId:l = call $vsp_rd32(%elagBuf, %w3)
        %oOob:b = cugel %outId, %numNets
        jnz %oOob, { ret 0 }, {
          %doW:l = add %oDead, %outId
          %dOut:l = call $vsp_rd32(%witBuf, %doW)
          %isDead:b = cnel %dOut, 0
          jnz %isDead, {
            %k1d:l = add %k, 1
            continue @lp(%k1d)
          }, {
            %t0:b = ceql %tag, 0
            jnz %t0, {
              %k1_0:l = add %k, 1
              continue @lp(%k1_0)
            }, {
              %t1:b = ceql %tag, 1
              jnz %t1, {
                %aOob1:b = cugel %aId, %numNets
                jnz %aOob1, { ret 0 }, {
                  %daW1:l = add %oDead, %aId
                  %dA1:l = call $vsp_rd32(%witBuf, %daW1)
                  %aLive1:b = ceql %dA1, 0
                  jnz %aLive1, {
                    %k1_1:l = add %k, 1
                    continue @lp(%k1_1)
                  }, { ret 0 }
                }
              }, {
                %t2:b = ceql %tag, 2
                %t3:b = ceql %tag, 3
                %t23:b = or %t2, %t3
                jnz %t23, {
                  %aOob2:b = cugel %aId, %numNets
                  jnz %aOob2, { ret 0 }, {
                    %bOob2:b = cugel %bId, %numNets
                    jnz %bOob2, { ret 0 }, {
                      %daW2:l = add %oDead, %aId
                      %dbW2:l = add %oDead, %bId
                      %dA2:l = call $vsp_rd32(%witBuf, %daW2)
                      %dB2:l = call $vsp_rd32(%witBuf, %dbW2)
                      %aLive2:b = ceql %dA2, 0
                      jnz %aLive2, {
                        %bLive2:b = ceql %dB2, 0
                        jnz %bLive2, {
                          %k1_2:l = add %k, 1
                          continue @lp(%k1_2)
                        }, { ret 0 }
                      }, { ret 0 }
                    }
                  }
                }, { ret 0 }
              }
            }
          }
        }
      }
    }
  }

/-- Pass 4b-3: verify no `ELAG` flop `qId` or `nextId` is marked dead. -/
@[expose] def vspPass4DeadFlopsFn : Fn :=
  tqbe $vsp_pass4_dead_flops(%elagBuf:l, %witBuf:l, %oElagFlop:l, %oDead:l,
      %numNets:l, %nFlop:l) -> l {
    loop @lp(%u:l = 0) {
      %done:b = cugel %u, %nFlop
      jnz %done, { ret 1 }, {
        %u3:l = mul %u, 3
        %w0:l = add %oElagFlop, %u3
        %w1:l = add %w0, 1
        %qId:l = call $vsp_rd32(%elagBuf, %w0)
        %nId:l = call $vsp_rd32(%elagBuf, %w1)
        %qOob:b = cugel %qId, %numNets
        jnz %qOob, { ret 0 }, {
          %nOob:b = cugel %nId, %numNets
          jnz %nOob, { ret 0 }, {
            %dqW:l = add %oDead, %qId
            %dnW:l = add %oDead, %nId
            %dQ:l = call $vsp_rd32(%witBuf, %dqW)
            %dN:l = call $vsp_rd32(%witBuf, %dnW)
            %qLive:b = ceql %dQ, 0
            jnz %qLive, {
              %nLive:b = ceql %dN, 0
              jnz %nLive, {
                %u1:l = add %u, 1
                continue @lp(%u1)
              }, { ret 0 }
            }, { ret 0 }
          }
        }
      }
    }
  }

/-- Pass 4b-4: verify no `ELAG` PO `poId` is marked dead. -/
@[expose] def vspPass4DeadPosFn : Fn :=
  tqbe $vsp_pass4_dead_pos(%elagBuf:l, %witBuf:l, %oElagPo:l, %oDead:l, %numNets:l, %nPo:l) -> l {
    loop @lp(%p:l = 0) {
      %done:b = cugel %p, %nPo
      jnz %done, { ret 1 }, {
        %p2:l = shl %p, 1
        %w0:l = add %oElagPo, %p2
        %poId:l = call $vsp_rd32(%elagBuf, %w0)
        %pOob:b = cugel %poId, %numNets
        jnz %pOob, { ret 0 }, {
          %dpW:l = add %oDead, %poId
          %dP:l = call $vsp_rd32(%witBuf, %dpW)
          %pLive:b = ceql %dP, 0
          jnz %pLive, {
            %p1:l = add %p, 1
            continue @lp(%p1)
          }, { ret 0 }
        }
      }
    }
  }

/-- Top-level 4-pass `VSP1` v1 Verilog-span witness checker (`6` read-only register args, `0`
scratch). Returns `1` iff `Spec.checkVerilogSpanWire nlBs elagBs witBs = true`. -/
@[expose] def verilogSpanCheckFn : Fn :=
  tqbe $verilog_span_check(%nlBuf:l, %nlLen:l, %elagBuf:l, %elagLen:l, %witBuf:l, %witLen:l) -> l {
    %eShort:b = cultl %elagLen, 32
    jnz %eShort, { ret 0 }, {
      %wShort:b = cultl %witLen, 40
      jnz %wShort, { ret 0 }, {
        %eMag:l = call $vsp_rd32(%elagBuf, 0:l)
        %eVer:l = call $vsp_rd32(%elagBuf, 1:l)
        %eMagOk:b = ceql %eMag, 1195461701
        jnz %eMagOk, {
          %eVerOk:b = ceql %eVer, 1
          jnz %eVerOk, {
            %wMag:l = call $vsp_rd32(%witBuf, 0:l)
            %wVer:l = call $vsp_rd32(%witBuf, 1:l)
            %wMagOk:b = ceql %wMag, 827347798
            jnz %wMagOk, {
              %wVerOk:b = ceql %wVer, 1
              jnz %wVerOk, {
                %numNets:l = call $vsp_rd32(%elagBuf, 2:l)
                %nPi:l = call $vsp_rd32(%elagBuf, 3:l)
                %nFlop:l = call $vsp_rd32(%elagBuf, 4:l)
                %nPo:l = call $vsp_rd32(%elagBuf, 5:l)
                %nAnd:l = call $vsp_rd32(%elagBuf, 6:l)
                %nOp:l = call $vsp_rd32(%elagBuf, 7:l)
                %nSpans:l = call $vsp_rd32(%witBuf, 2:l)
                %nInsts:l = call $vsp_rd32(%witBuf, 3:l)
                %nPorts:l = call $vsp_rd32(%witBuf, 4:l)
                %nCells:l = call $vsp_rd32(%witBuf, 5:l)
                %nClk:l = call $vsp_rd32(%witBuf, 6:l)
                %nDead:l = call $vsp_rd32(%witBuf, 7:l)
                %wNumNets:l = call $vsp_rd32(%witBuf, 8:l)
                %wNOp:l = call $vsp_rd32(%witBuf, 9:l)
                %and2:l = shl %nAnd, 1
                %oElagNet:l = add %and2, 8
                %oElagPi:l = add %oElagNet, %numNets
                %oElagFlop:l = add %oElagPi, %nPi
                %fl3:l = mul %nFlop, 3
                %oElagPo:l = add %oElagFlop, %fl3
                %po2:l = shl %nPo, 1
                %oElagOp:l = add %oElagPo, %po2
                %op4:l = shl %nOp, 2
                %elagTotW:l = add %oElagOp, %op4
                %elagTotB:l = shl %elagTotW, 2
                %eLenOk:b = ceql %elagLen, %elagTotB
                jnz %eLenOk, {
                  %pf:l = add %nPi, %nFlop
                  %pf1:l = add %pf, 1
                  %maxV:l = add %pf1, %nAnd
                  %maxVBad:b = cugtl %maxV, 1073741823
                  jnz %maxVBad, { ret 0 }, {
                    %sp3:l = mul %nSpans, 3
                    %oInst:l = add %sp3, 10
                    %in4:l = shl %nInsts, 2
                    %oPort:l = add %oInst, %in4
                    %pt3:l = mul %nPorts, 3
                    %oCell:l = add %oPort, %pt3
                    %ce6:l = mul %nCells, 6
                    %oClk:l = add %oCell, %ce6
                    %ck4:l = shl %nClk, 2
                    %oDead:l = add %oClk, %ck4
                    %witTotW:l = add %oDead, %nDead
                    %witTotB:l = shl %witTotW, 2
                    %wLenOk:b = ceql %witLen, %witTotB
                    jnz %wLenOk, {
                      %dEq:b = ceql %nDead, %numNets
                      jnz %dEq, {
                        %nEq:b = ceql %wNumNets, %numNets
                        jnz %nEq, {
                          %oEq:b = ceql %wNOp, %nOp
                          jnz %oEq, {
                            %r1:l = call $vsp_pass1(%nlBuf, %nlLen, %witBuf, %nSpans)
                            %r1ok:b = cnel %r1, 0
                            jnz %r1ok, {
                              %r2a:l = call $vsp_pass2_insts(%witBuf, %nSpans, %oInst, %nInsts)
                              %r2aok:b = cnel %r2a, 0
                              jnz %r2aok, {
                                %r2b:l = call $vsp_pass2_ports(%elagBuf, %witBuf, %oPort, %oElagNet)
                                %r2bok:b = cnel %r2b, 0
                                jnz %r2bok, {
                                  %r3:l = call $vsp_pass3_cells(%elagBuf, %witBuf,
                                    %oElagPi, %oElagFlop, %oElagPo, %oCell)
                                  %r3ok:b = cnel %r3, 0
                                  jnz %r3ok, {
                                    %r4a:l = call $vsp_pass4_clk(%elagBuf, %witBuf,
                                      %oElagNet, %oElagOp, %oClk)
                                    %r4aok:b = cnel %r4a, 0
                                    jnz %r4aok, {
                                      %r4b1:l = call $vsp_pass4_dead_flags(%witBuf,
                                        %oDead, %numNets)
                                      %r4b1ok:b = cnel %r4b1, 0
                                      jnz %r4b1ok, {
                                        %r4b2:l = call $vsp_pass4_dead_ops(%elagBuf, %witBuf,
                                          %oElagOp, %oDead, %numNets, %nOp)
                                        %r4b2ok:b = cnel %r4b2, 0
                                        jnz %r4b2ok, {
                                          %r4b3:l = call $vsp_pass4_dead_flops(%elagBuf, %witBuf,
                                            %oElagFlop, %oDead, %numNets, %nFlop)
                                          %r4b3ok:b = cnel %r4b3, 0
                                          jnz %r4b3ok, {
                                            %r4b4:l = call $vsp_pass4_dead_pos(%elagBuf, %witBuf,
                                              %oElagPo, %oDead, %numNets, %nPo)
                                            %r4b4ok:b = cnel %r4b4, 0
                                            %rc:l = select %r4b4ok, 1, 0
                                            ret %rc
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
                }, { ret 0 }
              }, { ret 0 }
            }, { ret 0 }
          }, { ret 0 }
        }, { ret 0 }
      }
    }
  }

/-- Complete read-only QBE-IR module (`15` functions, acyclic call graph, zero mutable scratch). -/
@[expose] def verilogSpanMod : Module :=
  { fns :=
      [ vspRd8Fn
      , vspRd32Fn
      , vspSkipLineCmtFn
      , vspSkipBlockCmtFn
      , vspSkipWsCmtsFn
      , vspPass1Fn
      , vspPass2InstsFn
      , vspPass2PortsFn
      , vspPass3CellsFn
      , vspPass4ClkFn
      , vspPass4DeadFlagsFn
      , vspPass4DeadOpsFn
      , vspPass4DeadFlopsFn
      , vspPass4DeadPosFn
      , verilogSpanCheckFn ] }

end

end LeanQbe.T.Examples.Cec.VerilogSpanNative
