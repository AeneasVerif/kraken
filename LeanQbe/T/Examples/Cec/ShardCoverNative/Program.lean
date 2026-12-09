/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Notation
public import LeanQbe.T.Module
public import LeanQbe.T.Examples.Cec.ShardCoverNative.Spec

/-!
# Verified QBE-IR Native `ShardCover` Checker (`Cec.ShardCoverNative.Program`)

Compact 4-function pure-QBE module (`shardCoverMod`) with zero stack spills (`≤ 6` register args
per function) implementing:
- `shard_lift_lit`: `O(1)` literal remapping via the flat `wit` table (`liftLitRaw`).
- `shard_check_gates`: `O(nSubGates)` topological WF + lifted gate agreement checker.
- `shard_check_outs`: `O(nSubOut)` lifted output-pair agreement checker.
- `check_trim_witness`: exported `CEC2` header/length validator + gate & output checker.
- `check_mask_cover`: exported `O(nOut + nEntries)` byte-mask coverage checker.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.ShardCoverNative

open LeanQbe.T

public section

/-- `O(1)` literal lifting matching `liftLitRaw nPi witBs lit`:
if `(lit >>> 1) ≤ nPi` returns `lit`; otherwise loads `oi := wit[(lit >>> 1) - (nPi + 1)]`
and returns `((nPi + 1 + oi) <<< 1) ||| (lit &&& 1)`. -/
@[expose] def shardLiftLitBody : Func [i64, i64, i32] [i32] :=
  tqbe(%nPi:l, %wit:l, %lit:w) -> w {
    %v32:w = shr %lit, 1
    %v:l = extuw %v32
    %le:b = culel %v, %nPi
    jnz %le, {
      ret %lit
    }, {
      %base:l = add %nPi, 1
      %idx:l = sub %v, %base
      %off:l = shl %idx, 2
      %p:l = add %wit, %off
      %oi32:w = load %p
      %oi:l = extuw %oi32
      %nd:l = add %base, %oi
      %nd2:l = shl %nd, 1
      %nd2w:w = trunc %nd2
      %pol:w = and %lit, 1
      %res:w = or %nd2w, %pol
      ret %res
    }
  }

@[expose] def shardLiftLitFn : Fn :=
  ⟨"shard_lift_lit", [i64, i64, i32], [i32], shardLiftLitBody⟩

/-- `O(nSubGates)` gate loop: verifies for every `0 ≤ i < nSubGates` that `oi = wit[i] < nOrigG`,
both shard gate inputs are `< nPi + 1 + i`, and lifting them through `wit` matches `orig[oi]`. -/
@[expose] def shardCheckGatesBody : Func [i64, i64, i64] [i64] :=
  tqbe(%orig:l, %sub:l, %wit:l) -> l {
    %pPi:l = add %orig, 8
    %nPi32:w = load %pPi
    %nPi:l = extuw %nPi32
    %pOG:l = add %orig, 12
    %origNG32:w = load %pOG
    %origNG:l = extuw %origNG32
    %pSG:l = add %sub, 12
    %subNG32:w = load %pSG
    %subNG:l = extuw %subNG32
    %empty:b = ceql %subNG, 0
    jnz %empty, {
      ret 1
    }, {
      %origGates:l = add %orig, 20
      %subGates:l = add %sub, 20
      %base:l = add %nPi, 1
      loop @lp(%i:l = 0) -> @done() {
        %woff:l = shl %i, 2
        %wp:l = add %wit, %woff
        %oi32:w = load %wp
        %oi:l = extuw %oi32
        %oiOk:b = cultl %oi, %origNG
        jnz %oiOk, {
          %soff:l = shl %i, 3
          %sp0:l = add %subGates, %soff
          %sl:w = load %sp0
          %sp1:l = add %sp0, 4
          %sr:w = load %sp1
          %lim:l = add %base, %i
          %vl32:w = shr %sl, 1
          %vl:l = extuw %vl32
          %vr32:w = shr %sr, 1
          %vr:l = extuw %vr32
          %lOk:b = cultl %vl, %lim
          jnz %lOk, {
            %rOk:b = cultl %vr, %lim
            jnz %rOk, {
              %lsl:w = call $shard_lift_lit(%nPi, %wit, %sl)
              %lsr:w = call $shard_lift_lit(%nPi, %wit, %sr)
              %ooff:l = shl %oi, 3
              %op0:l = add %origGates, %ooff
              %ol:w = load %op0
              %op1:l = add %op0, 4
              %or_:w = load %op1
              %eqL:b = ceqw %lsl, %ol
              jnz %eqL, {
                %eqR:b = ceqw %lsr, %or_
                jnz %eqR, {
                  %i1:l = add %i, 1
                  %more:b = cultl %i1, %subNG
                  jnz %more, continue @lp(%i1), break @done()
                }, { ret 0 }
              }, { ret 0 }
            }, { ret 0 }
          }, { ret 0 }
        }, { ret 0 }
      }
      ret 1
    }
  }

@[expose] def shardCheckGatesFn : Fn :=
  ⟨"shard_check_gates", [i64, i64, i64], [i64], shardCheckGatesBody⟩

/-- `O(nSubOut)` output loop: verifies for every `0 ≤ k < nSubOut` (`1 ≤ nSubOut`) that
`ok = wit[nSubG + k] < nOrigOut`, both shard output literals are `< nPi + 1 + nSubG`, and lifting
them through `wit` matches `origOuts[ok]`. -/
@[expose] def shardCheckOutsBody : Func [i64, i64, i64] [i64] :=
  tqbe(%orig:l, %sub:l, %wit:l) -> l {
    %pPi:l = add %orig, 8
    %nPi32:w = load %pPi
    %nPi:l = extuw %nPi32
    %pOG:l = add %orig, 12
    %origNG32:w = load %pOG
    %origNG:l = extuw %origNG32
    %pOO:l = add %orig, 16
    %origNO32:w = load %pOO
    %origNO:l = extuw %origNO32
    %pSG:l = add %sub, 12
    %subNG32:w = load %pSG
    %subNG:l = extuw %subNG32
    %pSO:l = add %sub, 16
    %subNO32:w = load %pSO
    %subNO:l = extuw %subNO32
    %ogBytes:l = shl %origNG, 3
    %origOOff:l = add 20, %ogBytes
    %origOuts:l = add %orig, %origOOff
    %sgBytes:l = shl %subNG, 3
    %subOOff:l = add 20, %sgBytes
    %subOuts:l = add %sub, %subOOff
    %witOOff:l = shl %subNG, 2
    %witOuts:l = add %wit, %witOOff
    %base:l = add %nPi, 1
    %subLim:l = add %base, %subNG
    loop @lp(%k:l = 0) -> @done() {
      %woff:l = shl %k, 2
      %wp:l = add %witOuts, %woff
      %ok32:w = load %wp
      %ok:l = extuw %ok32
      %okValid:b = cultl %ok, %origNO
      jnz %okValid, {
        %soff:l = shl %k, 3
        %sp0:l = add %subOuts, %soff
        %ql:w = load %sp0
        %sp1:l = add %sp0, 4
        %qr:w = load %sp1
        %vl32:w = shr %ql, 1
        %vl:l = extuw %vl32
        %vr32:w = shr %qr, 1
        %vr:l = extuw %vr32
        %lOk:b = cultl %vl, %subLim
        jnz %lOk, {
          %rOk:b = cultl %vr, %subLim
          jnz %rOk, {
            %lql:w = call $shard_lift_lit(%nPi, %wit, %ql)
            %lqr:w = call $shard_lift_lit(%nPi, %wit, %qr)
            %ooff:l = shl %ok, 3
            %op0:l = add %origOuts, %ooff
            %pl:w = load %op0
            %op1:l = add %op0, 4
            %pr:w = load %op1
            %eqL:b = ceqw %lql, %pl
            jnz %eqL, {
              %eqR:b = ceqw %lqr, %pr
              jnz %eqR, {
                %k1:l = add %k, 1
                %more:b = cultl %k1, %subNO
                jnz %more, continue @lp(%k1), break @done()
              }, { ret 0 }
            }, { ret 0 }
          }, { ret 0 }
        }, { ret 0 }
      }, { ret 0 }
    }
    ret 1
  }

@[expose] def shardCheckOutsFn : Fn :=
  ⟨"shard_check_outs", [i64, i64, i64], [i64], shardCheckOutsBody⟩

/-- Exported `check_trim_witness(orig, origLen, sub, subLen, wit, witLen) -> {0, 1}`:
validates both `CEC2` headers and all buffer lengths, then runs `shard_check_gates` and
`shard_check_outs`. Returns `1` iff the trim witness certifies `TrimWitnessOk`. -/
@[expose] def checkTrimWitnessBody : Func [i64, i64, i64, i64, i64, i64] [i64] :=
  tqbe(%orig:l, %origLen:l, %sub:l, %subLen:l, %wit:l, %witLen:l) -> l {
    %oSmall:b = cultl %origLen, 20
    jnz %oSmall, { ret 0 }, {
      %sSmall:b = cultl %subLen, 20
      jnz %sSmall, { ret 0 }, {
        %oMag:w = load %orig
        %oMagOk:b = ceqw %oMag, 0x32434543
        jnz %oMagOk, {
          %pOV:l = add %orig, 4
          %oVer:w = load %pOV
          %oVerOk:b = ceqw %oVer, 2
          jnz %oVerOk, {
            %sMag:w = load %sub
            %sMagOk:b = ceqw %sMag, 0x32434543
            jnz %sMagOk, {
              %pSV:l = add %sub, 4
              %sVer:w = load %pSV
              %sVerOk:b = ceqw %sVer, 2
              jnz %sVerOk, {
                %pOPi:l = add %orig, 8
                %oPi32:w = load %pOPi
                %pSPi:l = add %sub, 8
                %sPi32:w = load %pSPi
                %piEq:b = ceqw %oPi32, %sPi32
                jnz %piEq, {
                  %nPi:l = extuw %oPi32
                  %pOG:l = add %orig, 12
                  %oG32:w = load %pOG
                  %origNG:l = extuw %oG32
                  %pOO:l = add %orig, 16
                  %oO32:w = load %pOO
                  %origNO:l = extuw %oO32
                  %pSG:l = add %sub, 12
                  %sG32:w = load %pSG
                  %subNG:l = extuw %sG32
                  %pSO:l = add %sub, 16
                  %sO32:w = load %pSO
                  %subNO:l = extuw %sO32
                  %base:l = add %nPi, 1
                  %oLim:l = add %base, %origNG
                  %oLimOk:b = cultl %oLim, 0x04000000
                  jnz %oLimOk, {
                    %sLim:l = add %base, %subNG
                    %sLimOk:b = cultl %sLim, 0x04000000
                    jnz %sLimOk, {
                      %oONe:b = culel 1, %origNO
                      jnz %oONe, {
                        %oOLe:b = culel %origNO, 1048576
                        jnz %oOLe, {
                          %sONe:b = culel 1, %subNO
                          jnz %sONe, {
                            %sOLe:b = culel %subNO, 1048576
                            jnz %sOLe, {
                              %oSum:l = add %origNG, %origNO
                              %oBody:l = shl %oSum, 3
                              %expOL:l = add 20, %oBody
                              %olEq:b = ceql %origLen, %expOL
                              jnz %olEq, {
                                %sSum:l = add %subNG, %subNO
                                %sBody:l = shl %sSum, 3
                                %expSL:l = add 20, %sBody
                                %slEq:b = ceql %subLen, %expSL
                                jnz %slEq, {
                                  %expWL:l = shl %sSum, 2
                                  %wlEq:b = ceql %witLen, %expWL
                                  jnz %wlEq, {
                                    %gOk:l = call $shard_check_gates(%orig, %sub, %wit)
                                    %gZero:b = ceql %gOk, 0
                                    jnz %gZero, { ret 0 }, {
                                      %oOk:l = call $shard_check_outs(%orig, %sub, %wit)
                                      ret %oOk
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
      }
    }
  }

@[expose] def checkTrimWitnessFn : Fn :=
  ⟨"check_trim_witness", [i64, i64, i64, i64, i64, i64], [i64], checkTrimWitnessBody⟩

/-- Exported `check_mask_cover(buf, bufLen, cov, covLen) -> {0, 1}`:
checks header `[nOut:u32, nEntries:u32]` (`nOut ≤ 1048576`, `nOut ≤ covLen`,
`bufLen == 8 + 4 * nEntries`), zeroes `cov[0..nOut)`, marks `cov[idx] = 1` for every entry
`idx < nOut`, and verifies `∀ j < nOut, cov[j] ≠ 0`. -/
@[expose] def checkMaskCoverBody : Func [i64, i64, i64, i64] [i64] :=
  tqbe(%buf:l, %bufLen:l, %cov:l, %covLen:l) -> l {
    %small:b = cultl %bufLen, 8
    jnz %small, { ret 0 }, {
      %nOut32:w = load %buf
      %nOut:l = extuw %nOut32
      %pEnt:l = add %buf, 4
      %nEnt32:w = load %pEnt
      %nEnt:l = extuw %nEnt32
      %maxOk:b = culel %nOut, 1048576
      jnz %maxOk, {
        %covOk:b = culel %nOut, %covLen
        jnz %covOk, {
          %eBytes:l = shl %nEnt, 2
          %expLen:l = add 8, %eBytes
          %lenOk:b = ceql %bufLen, %expLen
          jnz %lenOk, {
            %zeroOut:b = ceql %nOut, 0
            jnz %zeroOut, { ret 1 }, {
              loop @clr(%j:l = 0) -> @clrDone() {
                %cp:l = add %cov, %j
                store (0:i8), %cp
                %j1:l = add %j, 1
                %more:b = cultl %j1, %nOut
                jnz %more, continue @clr(%j1), break @clrDone()
              }
              %zeroEnt:b = ceql %nEnt, 0
              jnz %zeroEnt, { ret 0 }, {
                %entries:l = add %buf, 8
                loop @mark(%t:l = 0) -> @markDone() {
                  %toff:l = shl %t, 2
                  %ep:l = add %entries, %toff
                  %idx32:w = load %ep
                  %idx:l = extuw %idx32
                  %inRng:b = cultl %idx, %nOut
                  jnz %inRng, {
                    %mp:l = add %cov, %idx
                    store (1:i8), %mp
                    %t1:l = add %t, 1
                    %more:b = cultl %t1, %nEnt
                    jnz %more, continue @mark(%t1), break @markDone()
                  }, {
                    %t1:l = add %t, 1
                    %more:b = cultl %t1, %nEnt
                    jnz %more, continue @mark(%t1), break @markDone()
                  }
                }
                loop @chk(%j:l = 0) -> @chkDone() {
                  %cp:l = add %cov, %j
                  %b:i8 = load %cp
                  %bw:w = extub %b
                  %isZero:b = ceqw %bw, 0
                  jnz %isZero, { ret 0 }, {
                    %j1:l = add %j, 1
                    %more:b = cultl %j1, %nOut
                    jnz %more, continue @chk(%j1), break @chkDone()
                  }
                }
                ret 1
              }
            }
          }, { ret 0 }
        }, { ret 0 }
      }, { ret 0 }
    }
  }

@[expose] def checkMaskCoverFn : Fn :=
  ⟨"check_mask_cover", [i64, i64, i64, i64], [i64], checkMaskCoverBody⟩

@[expose] def shardCoverFns : List Fn :=
  [shardLiftLitFn, shardCheckGatesFn, shardCheckOutsFn, checkTrimWitnessFn, checkMaskCoverFn]

/-- Complete 5-function QBE module for native `ShardCover` witness & coverage checking. -/
@[expose] def shardCoverMod : Module :=
  { fns := shardCoverFns }

/-- Exported native entry points of `shardCoverMod`. -/
@[expose] def shardCoverExports : List String :=
  ["check_trim_witness", "check_mask_cover"]

end

end LeanQbe.T.Examples.Cec.ShardCoverNative
