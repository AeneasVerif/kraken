/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Notation
public import LeanQbe.T.Module

/-!
# Verified QBE-IR Linear-Pass `ELAG` `ElabNetlist → AigerSeq` Checker
(`LeanQbe.T.Examples.Cec.ElabAigNative.Program`)

Pure read-only, zero-scratch, `≤ 6`-argument QBE-IR module (`9` small functions) checking an
`ELAG` v1 binary buffer (`elab_aig_check_bytes(buf, len) -> l`) in one `O(N)` pass:
- `elab_aig_rd32`: reads 32-bit little-endian word `idx` from `buf` and zero-extends to `i64`.
- `elab_aig_check_and`: checks strashed/constant-folded AIG AND gate equivalence.
- `elab_aig_check_{ands,nets,pis,flops,pos,ops}`: single-loop validators matching the `6` sections
  of `Spec.checkElabAigWire` 1-to-1.
- `elab_aig_check_bytes`: top-level header + bounds + 6-section driver returning `1` iff
  `checkElabAigWire buf = true`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.ElabAigNative

open LeanQbe.T

public section

/-- Read 32-bit unsigned little-endian word `idx` at `buf + 4 * idx`. -/
@[expose] def elabAigRd32Fn : Fn := tqbe $elab_aig_rd32(%buf:l, %idx:l) -> l {
  %off:l = shl %idx, 2
  %p:l = add %buf, %off
  %w:w = load %p
  %v:l = zext %w
  ret %v
}

/-- Check strashed/constant-folded AIG conjunction `outLit = la ∧ lb`. -/
@[expose] def elabAigCheckAndFn : Fn :=
  tqbe $elab_aig_check_and(%buf:l, %baseLits:l, %nAnd:l, %outLit:l, %la:l, %lb:l) -> l {
    %la0:b = ceql %la, 0
    jnz %la0, {
      %o0:b = ceql %outLit, 0
      %r0:l = select %o0, 1, 0
      ret %r0
    }, {
      %lb0:b = ceql %lb, 0
      jnz %lb0, {
        %o0b:b = ceql %outLit, 0
        %r0b:l = select %o0b, 1, 0
        ret %r0b
      }, {
        %lbInv:l = xor %lb, 1
        %comp:b = ceql %la, %lbInv
        jnz %comp, {
          %o0c:b = ceql %outLit, 0
          %r0c:l = select %o0c, 1, 0
          ret %r0c
        }, {
          %la1:b = ceql %la, 1
          jnz %la1, {
            %ob:b = ceql %outLit, %lb
            %rb:l = select %ob, 1, 0
            ret %rb
          }, {
            %lb1:b = ceql %lb, 1
            jnz %lb1, {
              %oa:b = ceql %outLit, %la
              %ra:l = select %oa, 1, 0
              ret %ra
            }, {
              %same:b = ceql %la, %lb
              jnz %same, {
                %oas:b = ceql %outLit, %la
                %ras:l = select %oas, 1, 0
                ret %ras
              }, {
                %ltBase:b = cultl %outLit, %baseLits
                jnz %ltBase, { ret 0 }, {
                  %oddBit:l = and %outLit, 1
                  %isOdd:b = cnel %oddBit, 0
                  jnz %isOdd, { ret 0 }, {
                    %diff:l = sub %outLit, %baseLits
                    %gIdx:l = lshr %diff, 1
                    %oob:b = cugel %gIdx, %nAnd
                    jnz %oob, { ret 0 }, {
                      %g2:l = shl %gIdx, 1
                      %i0:l = add %g2, 8
                      %i1:l = add %i0, 1
                      %g0:l = call $elab_aig_rd32(%buf, %i0)
                      %g1:l = call $elab_aig_rd32(%buf, %i1)
                      %m00:b = ceql %g0, %la
                      jnz %m00, {
                        %m01:b = ceql %g1, %lb
                        jnz %m01, { ret 1 }, {
                          %m10a:b = ceql %g0, %lb
                          jnz %m10a, {
                            %m11a:b = ceql %g1, %la
                            %ra1:l = select %m11a, 1, 0
                            ret %ra1
                          }, { ret 0 }
                        }
                      }, {
                        %m10:b = ceql %g0, %lb
                        jnz %m10, {
                          %m11:b = ceql %g1, %la
                          %ra2:l = select %m11, 1, 0
                          ret %ra2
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
    }
  }

/-- Section 1: check every AIG AND gate `k < nAnd` satisfies `a < lhs ∧ b < lhs`. -/
@[expose] def elabAigCheckAndsFn : Fn :=
  tqbe $elab_aig_check_ands(%buf:l, %baseLits:l, %nAnd:l) -> l {
  loop @lp(%k:l = 0) {
    %done:b = cugel %k, %nAnd
    jnz %done, { ret 1 }, {
      %k2:l = shl %k, 1
      %lhs:l = add %baseLits, %k2
      %i0:l = add %k2, 8
      %i1:l = add %i0, 1
      %a:l = call $elab_aig_rd32(%buf, %i0)
      %okA:b = cultl %a, %lhs
      jnz %okA, {
        %b:l = call $elab_aig_rd32(%buf, %i1)
        %okB:b = cultl %b, %lhs
        jnz %okB, {
          %k1:l = add %k, 1
          continue @lp(%k1)
        }, { ret 0 }
      }, { ret 0 }
    }
  }
}

/-- Section 2: check every `netToLit[id] < maxLit` for `id < numNets`. -/
@[expose] def elabAigCheckNetsFn : Fn :=
  tqbe $elab_aig_check_nets(%buf:l, %oN:l, %numNets:l, %maxLit:l) -> l {
    loop @lp(%id:l = 0) {
      %done:b = cugel %id, %numNets
      jnz %done, { ret 1 }, {
        %idx:l = add %oN, %id
        %lit:l = call $elab_aig_rd32(%buf, %idx)
        %ok:b = cultl %lit, %maxLit
        jnz %ok, {
          %id1:l = add %id, 1
          continue @lp(%id1)
        }, { ret 0 }
      }
    }
  }

/-- Section 3: check every PI `i < nPi` satisfies `pid < numNets ∧ netToLit[pid] = 2*(i+1)`. -/
@[expose] def elabAigCheckPisFn : Fn :=
  tqbe $elab_aig_check_pis(%buf:l, %oN:l, %oP:l, %numNets:l, %nPi:l) -> l {
    loop @lp(%i:l = 0) {
      %done:b = cugel %i, %nPi
      jnz %done, { ret 1 }, {
        %pIdx:l = add %oP, %i
        %pid:l = call $elab_aig_rd32(%buf, %pIdx)
        %inB:b = cultl %pid, %numNets
        jnz %inB, {
          %nIdx:l = add %oN, %pid
          %lit:l = call $elab_aig_rd32(%buf, %nIdx)
          %i1:l = add %i, 1
          %exp:l = shl %i1, 1
          %ok:b = ceql %lit, %exp
          jnz %ok, { continue @lp(%i1) }, { ret 0 }
        }, { ret 0 }
      }
    }
  }

/-- Section 4: check every flop `j < nFlop` binds `qId`, `nextId`, and `nextLit`. -/
@[expose] def elabAigCheckFlopsFn : Fn :=
  tqbe $elab_aig_check_flops(%buf:l, %oN:l, %oF:l, %numNets:l, %nPi:l, %nFlop:l) -> l {
    loop @lp(%j:l = 0) {
      %done:b = cugel %j, %nFlop
      jnz %done, { ret 1 }, {
        %j3:l = mul %j, 3
        %fi0:l = add %oF, %j3
        %fi1:l = add %fi0, 1
        %fi2:l = add %fi0, 2
        %qId:l = call $elab_aig_rd32(%buf, %fi0)
        %qOk:b = cultl %qId, %numNets
        jnz %qOk, {
          %qnIdx:l = add %oN, %qId
          %qLit:l = call $elab_aig_rd32(%buf, %qnIdx)
          %pj:l = add %nPi, %j
          %pj1:l = add %pj, 1
          %expQ:l = shl %pj1, 1
          %qlOk:b = ceql %qLit, %expQ
          jnz %qlOk, {
            %nId:l = call $elab_aig_rd32(%buf, %fi1)
            %nOk:b = cultl %nId, %numNets
            jnz %nOk, {
              %nnIdx:l = add %oN, %nId
              %nLitA:l = call $elab_aig_rd32(%buf, %nnIdx)
              %nLitB:l = call $elab_aig_rd32(%buf, %fi2)
              %nlOk:b = ceql %nLitA, %nLitB
              jnz %nlOk, {
                %j1:l = add %j, 1
                continue @lp(%j1)
              }, { ret 0 }
            }, { ret 0 }
          }, { ret 0 }
        }, { ret 0 }
      }
    }
  }

/-- Section 5: check every PO `k < nPo` binds `poId < numNets ∧ netToLit[poId] = poLit`. -/
@[expose] def elabAigCheckPosFn : Fn :=
  tqbe $elab_aig_check_pos(%buf:l, %oN:l, %oO:l, %numNets:l, %nPo:l) -> l {
    loop @lp(%k:l = 0) {
      %done:b = cugel %k, %nPo
      jnz %done, { ret 1 }, {
        %k2:l = shl %k, 1
        %oi0:l = add %oO, %k2
        %oi1:l = add %oi0, 1
        %poId:l = call $elab_aig_rd32(%buf, %oi0)
        %inB:b = cultl %poId, %numNets
        jnz %inB, {
          %nIdx:l = add %oN, %poId
          %litA:l = call $elab_aig_rd32(%buf, %nIdx)
          %litB:l = call $elab_aig_rd32(%buf, %oi1)
          %ok:b = ceql %litA, %litB
          jnz %ok, {
            %k1:l = add %k, 1
            continue @lp(%k1)
          }, { ret 0 }
        }, { ret 0 }
      }
    }
  }

/-- Section 6: check every primitive op `k < nOp` (`CONST`, `COPY/NOT`, `AND`, `OR`).
Computes `oN = 8 + 2 * nAnd` locally to stay within `6` register arguments. -/
@[expose] def elabAigCheckOpsFn : Fn :=
  tqbe $elab_aig_check_ops(%buf:l, %baseLits:l, %nAnd:l, %oOp:l, %numNets:l, %nOp:l) -> l {
    %nAnd2:l = shl %nAnd, 1
    %oN:l = add %nAnd2, 8
    loop @lp(%k:l = 0) {
      %done:b = cugel %k, %nOp
      jnz %done, { ret 1 }, {
        %k4:l = shl %k, 2
        %bi0:l = add %oOp, %k4
        %bi1:l = add %bi0, 1
        %bi2:l = add %bi0, 2
        %bi3:l = add %bi0, 3
        %outId:l = call $elab_aig_rd32(%buf, %bi0)
        %outOk:b = cultl %outId, %numNets
        jnz %outOk, {
          %onIdx:l = add %oN, %outId
          %outLit:l = call $elab_aig_rd32(%buf, %onIdx)
          %tag:l = call $elab_aig_rd32(%buf, %bi1)
          %aId:l = call $elab_aig_rd32(%buf, %bi2)
          %bId:l = call $elab_aig_rd32(%buf, %bi3)
          %k1:l = add %k, 1
          %isT0:b = ceql %tag, 0
          jnz %isT0, {
            %aLe1:b = culel %aId, 1
            jnz %aLe1, {
              %cOk:b = ceql %outLit, %aId
              jnz %cOk, { continue @lp(%k1) }, { ret 0 }
            }, { ret 0 }
          }, {
            %isT1:b = ceql %tag, 1
            jnz %isT1, {
              %aIn:b = cultl %aId, %numNets
              jnz %aIn, {
                %bLe1:b = culel %bId, 1
                jnz %bLe1, {
                  %anIdx:l = add %oN, %aId
                  %la:l = call $elab_aig_rd32(%buf, %anIdx)
                  %exp:l = xor %la, %bId
                  %eq:b = ceql %outLit, %exp
                  jnz %eq, { continue @lp(%k1) }, { ret 0 }
                }, { ret 0 }
              }, { ret 0 }
            }, {
              %isT2:b = ceql %tag, 2
              jnz %isT2, {
                %aIn2:b = cultl %aId, %numNets
                jnz %aIn2, {
                  %bIn2:b = cultl %bId, %numNets
                  jnz %bIn2, {
                    %anIdx2:l = add %oN, %aId
                    %bnIdx2:l = add %oN, %bId
                    %la2:l = call $elab_aig_rd32(%buf, %anIdx2)
                    %lb2:l = call $elab_aig_rd32(%buf, %bnIdx2)
                    %ok2:l = call $elab_aig_check_and(%buf, %baseLits, %nAnd, %outLit, %la2, %lb2)
                    %ok2b:b = cnel %ok2, 0
                    jnz %ok2b, { continue @lp(%k1) }, { ret 0 }
                  }, { ret 0 }
                }, { ret 0 }
              }, {
                %isT3:b = ceql %tag, 3
                jnz %isT3, {
                  %aIn3:b = cultl %aId, %numNets
                  jnz %aIn3, {
                    %bIn3:b = cultl %bId, %numNets
                    jnz %bIn3, {
                      %anIdx3:l = add %oN, %aId
                      %bnIdx3:l = add %oN, %bId
                      %la3:l = call $elab_aig_rd32(%buf, %anIdx3)
                      %lb3:l = call $elab_aig_rd32(%buf, %bnIdx3)
                      %outInv:l = xor %outLit, 1
                      %laInv:l = xor %la3, 1
                      %lbInv:l = xor %lb3, 1
                      %ok3:l = call $elab_aig_check_and(%buf, %baseLits, %nAnd, %outInv, %laInv,
                        %lbInv)
                      %ok3b:b = cnel %ok3, 0
                      jnz %ok3b, { continue @lp(%k1) }, { ret 0 }
                    }, { ret 0 }
                  }, { ret 0 }
                }, { ret 0 }
              }
            }
          }
        }, { ret 0 }
      }
    }
  }

/-- Top-level `ELAG` v1 wire validator (`elab_aig_check_bytes(buf, len) -> l`).
Returns `1` iff `buf[0..len)` is a valid `ELAG` v1 buffer satisfying `Spec.checkElabAigWire`. -/
@[expose] def elabAigCheckBytesFn : Fn := tqbe $elab_aig_check_bytes(%buf:l, %len:l) -> l {
  %tooSmall:b = cultl %len, 32
  jnz %tooSmall, { ret 0 }, {
    %magic:l = call $elab_aig_rd32(%buf, 0:l)
    %magOk:b = ceql %magic, 1195461701
    jnz %magOk, {
      %ver:l = call $elab_aig_rd32(%buf, 1:l)
      %verOk:b = ceql %ver, 1
      jnz %verOk, {
        %numNets:l = call $elab_aig_rd32(%buf, 2:l)
        %nPi:l = call $elab_aig_rd32(%buf, 3:l)
        %nFlop:l = call $elab_aig_rd32(%buf, 4:l)
        %nPo:l = call $elab_aig_rd32(%buf, 5:l)
        %nAnd:l = call $elab_aig_rd32(%buf, 6:l)
        %nOp:l = call $elab_aig_rd32(%buf, 7:l)
        %v0:l = add %nPi, %nFlop
        %v1:l = add %v0, 1
        %vTot:l = add %v1, %nAnd
        %vBig:b = cugtl %vTot, 1073741823
        jnz %vBig, { ret 0 }, {
          %nAnd2:l = shl %nAnd, 1
          %oN:l = add %nAnd2, 8
          %oP:l = add %oN, %numNets
          %oF:l = add %oP, %nPi
          %nFlop3:l = mul %nFlop, 3
          %oO:l = add %oF, %nFlop3
          %nPo2:l = shl %nPo, 1
          %oOp:l = add %oO, %nPo2
          %nOp4:l = shl %nOp, 2
          %totW:l = add %oOp, %nOp4
          %totB:l = shl %totW, 2
          %lenOk:b = ceql %len, %totB
          jnz %lenOk, {
            %baseLits:l = shl %v1, 1
            %maxLit:l = add %baseLits, %nAnd2
            %r1:l = call $elab_aig_check_ands(%buf, %baseLits, %nAnd)
            %b1:b = cnel %r1, 0
            jnz %b1, {
              %r2:l = call $elab_aig_check_nets(%buf, %oN, %numNets, %maxLit)
              %b2:b = cnel %r2, 0
              jnz %b2, {
                %r3:l = call $elab_aig_check_pis(%buf, %oN, %oP, %numNets, %nPi)
                %b3:b = cnel %r3, 0
                jnz %b3, {
                  %r4:l = call $elab_aig_check_flops(%buf, %oN, %oF, %numNets, %nPi, %nFlop)
                  %b4:b = cnel %r4, 0
                  jnz %b4, {
                    %r5:l = call $elab_aig_check_pos(%buf, %oN, %oO, %numNets, %nPo)
                    %b5:b = cnel %r5, 0
                    jnz %b5, {
                      %r6:l = call $elab_aig_check_ops(%buf, %baseLits, %nAnd, %oOp, %numNets, %nOp)
                      ret %r6
                    }, { ret 0 }
                  }, { ret 0 }
                }, { ret 0 }
              }, { ret 0 }
            }, { ret 0 }
          }, { ret 0 }
        }
      }, { ret 0 }
    }, { ret 0 }
  }
}

/-- Constant-folding / identity fallback for `cec2_check_and`. -/
@[expose] def cec2CheckAndFoldFn : Fn := tqbe $cec2_check_and_fold(%outLit:l, %la:l, %lb:l) -> l {
  %la0:b = ceql %la, 0
  jnz %la0, {
    %o0:b = ceql %outLit, 0
    %r0:l = select %o0, 1, 0
    ret %r0
  }, {
    %lb0:b = ceql %lb, 0
    jnz %lb0, {
      %o1:b = ceql %outLit, 0
      %r1:l = select %o1, 1, 0
      ret %r1
    }, {
      %lbInv:l = xor %lb, 1
      %comp:b = ceql %la, %lbInv
      jnz %comp, {
        %o2:b = ceql %outLit, 0
        %r2:l = select %o2, 1, 0
        ret %r2
      }, {
        %la1:b = ceql %la, 1
        jnz %la1, {
          %o3:b = ceql %outLit, %lb
          %r3:l = select %o3, 1, 0
          ret %r3
        }, {
          %lb1:b = ceql %lb, 1
          jnz %lb1, {
            %o4:b = ceql %outLit, %la
            %r4:l = select %o4, 1, 0
            ret %r4
          }, {
            %same:b = ceql %la, %lb
            jnz %same, {
              %o5:b = ceql %outLit, %la
              %r5:l = select %o5, 1, 0
              ret %r5
            }, { ret 0 }
          }
        }
      }
    }
  }
}

/-- Verify `outLit = la ∧ lb` inside a `CEC2` AIG stored at word offset `5` (`offCec2Gates`) of
`origBuf`: checks direct gate lookup FIRST (handling unfolded `piConsts` gates), then constant
folding and identities (`MiterLinkSpec.checkCec2AndEqWords`). -/
@[expose] def cec2CheckAndFn : Fn := tqbe $cec2_check_and(
    %origBuf:l, %origBase:l, %origNGates:l, %outLit:l, %la:l, %lb:l) -> l {
  %ltBase:b = cultl %outLit, %origBase
  jnz %ltBase, {
    %rf0:l = call $cec2_check_and_fold(%outLit, %la, %lb)
    ret %rf0
  }, {
    %oddBit:l = and %outLit, 1
    %isOdd:b = cnel %oddBit, 0
    jnz %isOdd, {
      %rf1:l = call $cec2_check_and_fold(%outLit, %la, %lb)
      ret %rf1
    }, {
      %diff:l = sub %outLit, %origBase
      %gIdx:l = shr %diff, 1
      %inBnd:b = cultl %gIdx, %origNGates
      jnz %inBnd, {
        %gIdx2:l = shl %gIdx, 1
        %i0:l = add %gIdx2, 5
        %i1:l = add %i0, 1
        %g0:l = call $elab_aig_rd32(%origBuf, %i0)
        %g1:l = call $elab_aig_rd32(%origBuf, %i1)
        %m00:b = ceql %g0, %la
        jnz %m00, {
          %m01:b = ceql %g1, %lb
          jnz %m01, { ret 1 }, {
            %m10a:b = ceql %g0, %lb
            jnz %m10a, {
              %m11a:b = ceql %g1, %la
              jnz %m11a, { ret 1 }, {
                %rf2:l = call $cec2_check_and_fold(%outLit, %la, %lb)
                ret %rf2
              }
            }, {
              %rf3:l = call $cec2_check_and_fold(%outLit, %la, %lb)
              ret %rf3
            }
          }
        }, {
          %m10:b = ceql %g0, %lb
          jnz %m10, {
            %m11:b = ceql %g1, %la
            jnz %m11, { ret 1 }, {
              %rf4:l = call $cec2_check_and_fold(%outLit, %la, %lb)
              ret %rf4
            }
          }, {
            %rf5:l = call $cec2_check_and_fold(%outLit, %la, %lb)
            ret %rf5
          }
        }
      }, {
        %rf6:l = call $cec2_check_and_fold(%outLit, %la, %lb)
        ret %rf6
      }
    }
  }
}

/-- Remap an `ELAG` literal `lit` through `EMAP` v1 buffer `mapBuf` (`piMap`, `flopMap`,
`gateMap`), returning `0xFFFFFFFF` (`4294967295`) if out of range or dead. -/
@[expose] def emapRemapLitFn : Fn := tqbe $emap_remap_lit(
    %mapBuf:l, %nPi:l, %nFlop:l, %oGate:l, %nAnd:l, %lit:l) -> l {
  %isConst:b = cultl %lit, 2
  jnz %isConst, { ret %lit }, {
    %v:l = shr %lit, 1
    %pol:l = and %lit, 1
    %inPi:b = culel %v, %nPi
    jnz %inPi, {
      %vi:l = sub %v, 1
      %idxP:l = add %vi, 6
      %baseP:l = call $elab_aig_rd32(%mapBuf, %idxP)
      %isDeadP:b = ceql %baseP, 4294967295
      jnz %isDeadP, { ret 4294967295 }, {
        %resP:l = xor %baseP, %pol
        ret %resP
      }
    }, {
      %nPiFl:l = add %nPi, %nFlop
      %inFl:b = culel %v, %nPiFl
      jnz %inFl, {
        %vSubPi:l = sub %v, %nPi
        %u:l = sub %vSubPi, 1
        %oFl:l = add %nPi, 6
        %idxF:l = add %oFl, %u
        %baseF:l = call $elab_aig_rd32(%mapBuf, %idxF)
        %isDeadF:b = ceql %baseF, 4294967295
        jnz %isDeadF, { ret 4294967295 }, {
          %resF:l = xor %baseF, %pol
          ret %resF
        }
      }, {
        %baseV:l = add %nPiFl, 1
        %gIdx:l = sub %v, %baseV
        %inG:b = cultl %gIdx, %nAnd
        jnz %inG, {
          %idxG:l = add %oGate, %gIdx
          %baseG:l = call $elab_aig_rd32(%mapBuf, %idxG)
          %isDeadG:b = ceql %baseG, 4294967295
          jnz %isDeadG, { ret 4294967295 }, {
            %resG:l = xor %baseG, %pol
            ret %resG
          }
        }, { ret 4294967295 }
      }
    }
  }
}

/-- Check `piMap` entries in `mapBuf[6 .. 6 + nPi)`: each is `< maxOrigLit` or `0xFFFFFFFF`. -/
@[expose] def emapCheckPisFn : Fn := tqbe $emap_check_pis(%mapBuf:l, %nPi:l, %maxOrigLit:l) -> l {
  loop @lp(%i:l = 0) {
    %done:b = cugel %i, %nPi
    jnz %done, { ret 1 }, {
      %idx:l = add %i, 6
      %e:l = call $elab_aig_rd32(%mapBuf, %idx)
      %inB:b = cultl %e, %maxOrigLit
      jnz %inB, {
        %i1:l = add %i, 1
        continue @lp(%i1)
      }, {
        %isD:b = ceql %e, 4294967295
        jnz %isD, {
          %i2:l = add %i, 1
          continue @lp(%i2)
        }, { ret 0 }
      }
    }
  }
}

/-- Check every active `ELAG` AND gate `k < nAnd` maps soundly into `origBuf` (`CEC2`). -/
@[expose] def emapCheckGatesFn : Fn := tqbe $emap_check_gates(
    %elabBuf:l, %origBuf:l, %mapBuf:l, %origBase:l, %origNGates:l, %maxOrigLit:l) -> l {
  %nPi:l = call $elab_aig_rd32(%mapBuf, 2:l)
  %nFlop:l = call $elab_aig_rd32(%mapBuf, 3:l)
  %nConnPo:l = call $elab_aig_rd32(%mapBuf, 4:l)
  %nAnd:l = call $elab_aig_rd32(%mapBuf, 5:l)
  %o1:l = add %nPi, 6
  %o2:l = add %o1, %nFlop
  %oGate:l = add %o2, %nConnPo
  loop @lp(%k:l = 0) {
    %done:b = cugel %k, %nAnd
    jnz %done, { ret 1 }, {
      %gIdx:l = add %oGate, %k
      %mLit:l = call $elab_aig_rd32(%mapBuf, %gIdx)
      %isDead:b = ceql %mLit, 4294967295
      jnz %isDead, {
        %k1:l = add %k, 1
        continue @lp(%k1)
      }, {
        %mOk:b = cultl %mLit, %maxOrigLit
        jnz %mOk, {
          %k2:l = shl %k, 1
          %i0:l = add %k2, 8
          %i1:l = add %i0, 1
          %a:l = call $elab_aig_rd32(%elabBuf, %i0)
          %b:l = call $elab_aig_rd32(%elabBuf, %i1)
          %la:l = call $emap_remap_lit(%mapBuf, %nPi, %nFlop, %oGate, %nAnd, %a)
          %laOk:b = cultl %la, %maxOrigLit
          jnz %laOk, {
            %lb:l = call $emap_remap_lit(%mapBuf, %nPi, %nFlop, %oGate, %nAnd, %b)
            %lbOk:b = cultl %lb, %maxOrigLit
            jnz %lbOk, {
              %ok:l = call $cec2_check_and(%origBuf, %origBase, %origNGates, %mLit, %la, %lb)
              %okB:b = cnel %ok, 0
              jnz %okB, {
                %kNext:l = add %k, 1
                continue @lp(%kNext)
              }, { ret 0 }
            }, { ret 0 }
          }, { ret 0 }
        }, { ret 0 }
      }
    }
  }
}

/-- Check every connected PO `j < nConnPo`: `remap(w.poLits[poMap[j]]) == orig.outs[j].2`. -/
@[expose] def emapCheckPosFn : Fn := tqbe $emap_check_pos(
    %elabBuf:l, %origBuf:l, %mapBuf:l, %offElabPo:l, %offOrigOuts:l, %maxOrigLit:l) -> l {
  %nPi:l = call $elab_aig_rd32(%mapBuf, 2:l)
  %nFlop:l = call $elab_aig_rd32(%mapBuf, 3:l)
  %nConnPo:l = call $elab_aig_rd32(%mapBuf, 4:l)
  %nAnd:l = call $elab_aig_rd32(%mapBuf, 5:l)
  %o1:l = add %nPi, 6
  %oPoMap:l = add %o1, %nFlop
  %oGate:l = add %oPoMap, %nConnPo
  loop @lp(%j:l = 0) {
    %done:b = cugel %j, %nConnPo
    jnz %done, { ret 1 }, {
      %pIdxPos:l = add %oPoMap, %j
      %poIdx:l = call $elab_aig_rd32(%mapBuf, %pIdxPos)
      %poIdx2:l = shl %poIdx, 1
      %ep0:l = add %offElabPo, %poIdx2
      %ep1:l = add %ep0, 1
      %wLit:l = call $elab_aig_rd32(%elabBuf, %ep1)
      %rLit:l = call $emap_remap_lit(%mapBuf, %nPi, %nFlop, %oGate, %nAnd, %wLit)
      %rOk:b = cultl %rLit, %maxOrigLit
      jnz %rOk, {
        %j2:l = shl %j, 1
        %oo0:l = add %offOrigOuts, %j2
        %oo1:l = add %oo0, 1
        %oLit:l = call $elab_aig_rd32(%origBuf, %oo1)
        %eq:b = ceql %rLit, %oLit
        jnz %eq, {
          %j1:l = add %j, 1
          continue @lp(%j1)
        }, { ret 0 }
      }, { ret 0 }
    }
  }
}

/-- Check every flop next-state `u < nFlop`: `remap(w.flopNextLits[u]) == orig.outs[nConnPo+u].2`.
-/
@[expose] def emapCheckNextsFn : Fn := tqbe $emap_check_nexts(
    %elabBuf:l, %origBuf:l, %mapBuf:l, %offElabFlop:l, %offOrigLatchOuts:l, %maxOrigLit:l) -> l {
  %nPi:l = call $elab_aig_rd32(%mapBuf, 2:l)
  %nFlop:l = call $elab_aig_rd32(%mapBuf, 3:l)
  %nConnPo:l = call $elab_aig_rd32(%mapBuf, 4:l)
  %nAnd:l = call $elab_aig_rd32(%mapBuf, 5:l)
  %o1:l = add %nPi, 6
  %o2:l = add %o1, %nFlop
  %oGate:l = add %o2, %nConnPo
  loop @lp(%u:l = 0) {
    %done:b = cugel %u, %nFlop
    jnz %done, { ret 1 }, {
      %u3:l = mul %u, 3
      %ef0:l = add %offElabFlop, %u3
      %ef2:l = add %ef0, 2
      %wLit:l = call $elab_aig_rd32(%elabBuf, %ef2)
      %rLit:l = call $emap_remap_lit(%mapBuf, %nPi, %nFlop, %oGate, %nAnd, %wLit)
      %rOk:b = cultl %rLit, %maxOrigLit
      jnz %rOk, {
        %u2:l = shl %u, 1
        %ol0:l = add %offOrigLatchOuts, %u2
        %ol1:l = add %ol0, 1
        %oLit:l = call $elab_aig_rd32(%origBuf, %ol1)
        %eq:b = ceql %rLit, %oLit
        jnz %eq, {
          %u1:l = add %u, 1
          continue @lp(%u1)
        }, { ret 0 }
      }, { ret 0 }
    }
  }
}

/-- Top-level `ELAG → CEC2` miter-linkage validator (`elab_to_miter_check`).
Returns `1` iff `(elabBuf, origBuf, mapBuf)` satisfy `MiterLinkSpec.checkElabToMiterWire`. -/
@[expose] def elabToMiterCheckFn : Fn := tqbe $elab_to_miter_check(
    %elabBuf:l, %elabLen:l, %origBuf:l, %origLen:l, %mapBuf:l, %mapLen:l) -> l {
  %eSmall:b = cultl %elabLen, 32
  jnz %eSmall, { ret 0 }, {
    %oSmall:b = cultl %origLen, 20
    jnz %oSmall, { ret 0 }, {
      %mSmall:b = cultl %mapLen, 24
      jnz %mSmall, { ret 0 }, {
        %eMag:l = call $elab_aig_rd32(%elabBuf, 0:l)
        %eMagOk:b = ceql %eMag, 1195461701
        jnz %eMagOk, {
          %eVer:l = call $elab_aig_rd32(%elabBuf, 1:l)
          %eVerOk:b = ceql %eVer, 1
          jnz %eVerOk, {
            %oMag:l = call $elab_aig_rd32(%origBuf, 0:l)
            %oMagOk:b = ceql %oMag, 843269443
            jnz %oMagOk, {
              %oVer:l = call $elab_aig_rd32(%origBuf, 1:l)
              %oVerOk:b = ceql %oVer, 2
              jnz %oVerOk, {
                %mMag:l = call $elab_aig_rd32(%mapBuf, 0:l)
                %mMagOk:b = ceql %mMag, 1346456901
                jnz %mMagOk, {
                  %mVer:l = call $elab_aig_rd32(%mapBuf, 1:l)
                  %mVerOk:b = ceql %mVer, 1
                  jnz %mVerOk, {
                    %numNets:l = call $elab_aig_rd32(%elabBuf, 2:l)
                    %nPi:l = call $elab_aig_rd32(%elabBuf, 3:l)
                    %nFlop:l = call $elab_aig_rd32(%elabBuf, 4:l)
                    %nPo:l = call $elab_aig_rd32(%elabBuf, 5:l)
                    %nAnd:l = call $elab_aig_rd32(%elabBuf, 6:l)
                    %nOp:l = call $elab_aig_rd32(%elabBuf, 7:l)
                    %origNPi:l = call $elab_aig_rd32(%origBuf, 2:l)
                    %origNGates:l = call $elab_aig_rd32(%origBuf, 3:l)
                    %origNOut:l = call $elab_aig_rd32(%origBuf, 4:l)
                    %mNPi:l = call $elab_aig_rd32(%mapBuf, 2:l)
                    %mNFlop:l = call $elab_aig_rd32(%mapBuf, 3:l)
                    %nConnPo:l = call $elab_aig_rd32(%mapBuf, 4:l)
                    %mNAnd:l = call $elab_aig_rd32(%mapBuf, 5:l)
                    %v0:l = add %nPi, %nFlop
                    %v1:l = add %v0, 1
                    %vTot:l = add %v1, %nAnd
                    %vBig:b = cugtl %vTot, 1073741823
                    jnz %vBig, { ret 0 }, {
                      %nAnd2:l = shl %nAnd, 1
                      %oN:l = add %nAnd2, 8
                      %oP:l = add %oN, %numNets
                      %oF:l = add %oP, %nPi
                      %nFlop3:l = mul %nFlop, 3
                      %oO:l = add %oF, %nFlop3
                      %nPo2:l = shl %nPo, 1
                      %oOp:l = add %oO, %nPo2
                      %nOp4:l = shl %nOp, 2
                      %eTotW:l = add %oOp, %nOp4
                      %eTotB:l = shl %eTotW, 2
                      %eLenOk:b = ceql %elabLen, %eTotB
                      jnz %eLenOk, {
                        %oNd0:l = add %origNPi, 1
                        %oNdTot:l = add %oNd0, %origNGates
                        %oNdBad:b = cugel %oNdTot, 67108864
                        jnz %oNdBad, { ret 0 }, {
                          %oOutLo:b = cultl %origNOut, 1
                          jnz %oOutLo, { ret 0 }, {
                            %oOutHi:b = cugtl %origNOut, 1048576
                            jnz %oOutHi, { ret 0 }, {
                              %oG2:l = shl %origNGates, 1
                              %offOrigOuts:l = add %oG2, 5
                              %oOut2:l = shl %origNOut, 1
                              %oTotW:l = add %offOrigOuts, %oOut2
                              %oTotB:l = shl %oTotW, 2
                              %oLenOk:b = ceql %origLen, %oTotB
                              jnz %oLenOk, {
                                %piEq:b = ceql %mNPi, %nPi
                                jnz %piEq, {
                                  %flEq:b = ceql %mNFlop, %nFlop
                                  jnz %flEq, {
                                    %andEq:b = ceql %mNAnd, %nAnd
                                    jnz %andEq, {
                                      %outSum:l = add %nConnPo, %nFlop
                                      %outEq:b = ceql %outSum, %origNOut
                                      jnz %outEq, {
                                        %mFlOff:l = add %nPi, 6
                                        %mPoOff:l = add %mFlOff, %nFlop
                                        %mGateOff:l = add %mPoOff, %nConnPo
                                        %mTotW:l = add %mGateOff, %nAnd
                                        %mTotB:l = shl %mTotW, 2
                                        %mLenOk:b = ceql %mapLen, %mTotB
                                        jnz %mLenOk, {
                                          %origBase:l = shl %oNd0, 1
                                          %maxOrigLit:l = add %origBase, %oG2
                                          %cPo2:l = shl %nConnPo, 1
                                          %offOrigLatchOuts:l = add %offOrigOuts, %cPo2
                                          %r1:l = call $emap_check_pis(%mapBuf, %nPi, %maxOrigLit)
                                          %b1:b = cnel %r1, 0
                                          jnz %b1, {
                                            %r2:l = call $elab_aig_check_nets(
                                              %mapBuf, %mFlOff, %nFlop, %maxOrigLit)
                                            %b2:b = cnel %r2, 0
                                            jnz %b2, {
                                              %r3:l = call $elab_aig_check_nets(
                                                %mapBuf, %mPoOff, %nConnPo, %nPo)
                                              %b3:b = cnel %r3, 0
                                              jnz %b3, {
                                                %r4:l = call $emap_check_gates(
                                                  %elabBuf, %origBuf, %mapBuf,
                                                  %origBase, %origNGates, %maxOrigLit)
                                                %b4:b = cnel %r4, 0
                                                jnz %b4, {
                                                  %r5:l = call $emap_check_pos(
                                                    %elabBuf, %origBuf, %mapBuf,
                                                    %oO, %offOrigOuts, %maxOrigLit)
                                                  %b5:b = cnel %r5, 0
                                                  jnz %b5, {
                                                    %r6:l = call $emap_check_nexts(
                                                      %elabBuf, %origBuf, %mapBuf,
                                                      %oF, %offOrigLatchOuts, %maxOrigLit)
                                                    ret %r6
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
                      }, { ret 0 }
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

/-- Base `9`-function `ELAG` v1 list (`elab_aig_check_bytes`). -/
@[expose] def elabAigBaseFns : List Fn :=
  [ elabAigRd32Fn, elabAigCheckAndFn, elabAigCheckAndsFn, elabAigCheckNetsFn
  , elabAigCheckPisFn, elabAigCheckFlopsFn, elabAigCheckPosFn, elabAigCheckOpsFn
  , elabAigCheckBytesFn ]

/-- Complete `17`-function QBE-IR module for `ELAG` v1 + `EMAP` v1 (`0` externs, `0` exits). -/
@[expose] def elabAigMod : Module :=
  ⟨elabAigBaseFns ++
    [ cec2CheckAndFoldFn, cec2CheckAndFn, emapRemapLitFn, emapCheckPisFn, emapCheckGatesFn
    , emapCheckPosFn, emapCheckNextsFn, elabToMiterCheckFn ], [], [], []⟩

end

end LeanQbe.T.Examples.Cec.ElabAigNative
