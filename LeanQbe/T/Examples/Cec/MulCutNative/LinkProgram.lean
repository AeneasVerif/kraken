/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Notation
public import LeanQbe.T.Module
public import LeanQbe.T.Examples.Cec.MulCutNative.LinkSpec
import LeanQbe.T.FlatLemmas
import LeanQbe.T.WfLemmas

public section

/-!
# Verified Read-Only QBE-IR `MulCutNative` v2 Linkage Checker
  (`LeanQbe.T.Examples.Cec.MulCutNative.LinkProgram`)

Pure read-only, register-passed (`≤ 6` arguments per function, `0` scratch buffers, `0` memory
writes) QBE-IR implementation of `LinkSpec.MulCutLinkOk`. Calls `$mul_cut_read_u32` from
`MulCutNative.Program` and exports `$mul_cut_link_check(%buf0, %len0, %buf1, %len1, %buf2, %len2)`
inside the same `mulCutMod` / `mulCutReal` native x86-64 image.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.MulCutNative

open LeanQbe.T

/-! ## 1. `CEC2` & `MulCutProblem` Header / Target Equality Checkers -/

/-- Check `CEC2` gate acyclicity over `0 ≤ g < nGates` (gates start at word offset `5`). -/
@[expose] def mulCutLinkCheckCec2GatesFn : Fn :=
  tqbe $mul_cut_link_check_cec2_gates(%buf:l, %nPi:l, %nGates:l) -> l {
    %lim0 =l add %nPi, 1
    loop @lpCg(%g:l = 0) {
      %done =b cugel %g, %nGates
      jnz %done, { ret 1 }, {
        %g2 =l shl %g, 1
        %ia =l add 5, %g2
        %ib =l add %ia, 1
        %la =l call $mul_cut_read_u32(%buf, %ia)
        %lb =l call $mul_cut_read_u32(%buf, %ib)
        %va =l lshr %la, 1
        %vb =l lshr %lb, 1
        %lim =l add %lim0, %g
        %oka =b cultl %va, %lim
        %okb =b cultl %vb, %lim
        %ok =b and %oka, %okb
        jnz %ok, {
          %g1 =l add %g, 1
          continue @lpCg(%g1)
        }, { ret 0 }
      }
    }
  }

/-- Check `CEC2` output-pair literal bounds (`< origLen`) over `0 ≤ o < nOut`. -/
@[expose] def mulCutLinkCheckCec2OutsFn : Fn :=
  tqbe $mul_cut_link_check_cec2_outs(%buf:l, %offOuts:l, %nOut:l, %origLen:l) -> l {
    loop @lpCo(%o:l = 0) {
      %done =b cugel %o, %nOut
      jnz %done, { ret 1 }, {
        %o2 =l shl %o, 1
        %i1 =l add %offOuts, %o2
        %i2 =l add %i1, 1
        %l1 =l call $mul_cut_read_u32(%buf, %i1)
        %l2 =l call $mul_cut_read_u32(%buf, %i2)
        %v1 =l lshr %l1, 1
        %v2 =l lshr %l2, 1
        %ok1 =b cultl %v1, %origLen
        %ok2 =b cultl %v2, %origLen
        %ok =b and %ok1, %ok2
        jnz %ok, {
          %o1 =l add %o, 1
          continue @lpCo(%o1)
        }, { ret 0 }
      }
    }
  }

/-- Validate a complete `CEC2` buffer `(buf, len)` matching `LinkSpec.cec2ValidBs`. -/
@[expose] def mulCutLinkCheckCec2Fn : Fn :=
  tqbe $mul_cut_link_check_cec2(%buf:l, %len:l) -> l {
    %ge20 =b cugel %len, 20
    %al =l and %len, 3
    %alOk =b ceql %al, 0
    %h0 =b and %ge20, %alOk
    jnz %h0, {
      %mag =l call $mul_cut_read_u32(%buf, 0:l)
      %ver =l call $mul_cut_read_u32(%buf, 1:l)
      %nPi =l call $mul_cut_read_u32(%buf, 2:l)
      %nG =l call $mul_cut_read_u32(%buf, 3:l)
      %nO =l call $mul_cut_read_u32(%buf, 4:l)
      %mOk =b ceql %mag, 843269443
      %vOk =b ceql %ver, 2
      %orig0 =l add %nPi, 1
      %origLen =l add %orig0, %nG
      %b1 =b cultl %origLen, 67108864
      %b2 =b cugel %nO, 1
      %b3 =b culel %nO, 1048576
      %nG8 =l shl %nG, 3
      %nO8 =l shl %nO, 3
      %w0 =l add 20, %nG8
      %wantLen =l add %w0, %nO8
      %lOk =b ceql %len, %wantLen
      %c0 =b and %mOk, %vOk
      %c1 =b and %b1, %b2
      %c2 =b and %b3, %lOk
      %c3 =b and %c0, %c1
      %allOk =b and %c3, %c2
      jnz %allOk, {
        %rg =l call $mul_cut_link_check_cec2_gates(%buf, %nPi, %nG)
        %gOk =b ceql %rg, 1
        jnz %gOk, {
          %nG2 =l shl %nG, 1
          %offOuts =l add 5, %nG2
          %ro =l call $mul_cut_link_check_cec2_outs(%buf, %offOuts, %nO, %origLen)
          ret %ro
        }, { ret 0 }
      }, { ret 0 }
    }, { ret 0 }
  }

/-- Check `MulCutProblem` header bounds and exact byte length (`parseMulCutProblem`). -/
@[expose] def mulCutLinkCheckCutHdrFn : Fn :=
  tqbe $mul_cut_link_check_cut_hdr(%buf:l, %len:l) -> l {
    %ge24 =b cugel %len, 24
    %al =l and %len, 3
    %alOk =b ceql %al, 0
    %ok0 =b and %ge24, %alOk
    jnz %ok0, {
      %nPi =l call $mul_cut_read_u32(%buf, 0:l)
      %nCut =l call $mul_cut_read_u32(%buf, 1:l)
      %nOut =l call $mul_cut_read_u32(%buf, 2:l)
      %nTgt =l call $mul_cut_read_u32(%buf, 3:l)
      %nLane =l call $mul_cut_read_u32(%buf, 4:l)
      %nShell =l call $mul_cut_read_u32(%buf, 5:l)
      %b0 =b cultl %nPi, 268435456
      %b1 =b cultl %nCut, 268435456
      %b2 =b cultl %nOut, 268435456
      %b3 =b cultl %nTgt, 268435456
      %b4 =b cultl %nLane, 268435456
      %b5 =b cultl %nShell, 268435456
      %c0 =b and %b0, %b1
      %c1 =b and %b2, %b3
      %c2 =b and %b4, %b5
      %c3 =b and %c0, %c1
      %bOk =b and %c3, %c2
      jnz %bOk, {
        %t2 =l shl %nTgt, 1
        %l2 =l shl %nLane, 1
        %s2 =l shl %nShell, 1
        %w0 =l add 6, %t2
        %w1 =l add %w0, %nOut
        %w2 =l add %w1, %l2
        %w3 =l add %w2, %nCut
        %w4 =l add %w3, %nLane
        %w5 =l add %w4, %s2
        %w6 =l add %w5, %nOut
        %tot =l add %w6, %nShell
        %wantLen =l shl %tot, 2
        %lOk =b ceql %len, %wantLen
        %res =l select %lOk, 1, 0
        ret %res
      }, { ret 0 }
    }, { ret 0 }
  }

/-- Check exact word-for-word equality of `mul1SubProb.orig.nodes` (`sub[5..]`) vs
`p.tgt.nodes` (`cut[6..]`) over `0 ≤ k < 2 * nGates`. -/
@[expose] def mulCutLinkCheckTgtGatesFn : Fn :=
  tqbe $mul_cut_link_check_tgt_gates(%subBuf:l, %cutBuf:l, %nGates:l) -> l {
    %nW =l shl %nGates, 1
    loop @lpTg(%k:l = 0) {
      %done =b cugel %k, %nW
      jnz %done, { ret 1 }, {
        %is =l add 5, %k
        %ic =l add 6, %k
        %ws =l call $mul_cut_read_u32(%subBuf, %is)
        %wc =l call $mul_cut_read_u32(%cutBuf, %ic)
        %eq =b ceql %ws, %wc
        jnz %eq, {
          %k1 =l add %k, 1
          continue @lpTg(%k1)
        }, { ret 0 }
      }
    }
  }

/-- Check exact equality of `mul1SubProb.outs[o]` (side `0` = `.1`, `1` = `.2`) vs
`p.tgtOuts[o]` over `0 ≤ o < nOut`. -/
@[expose] def mulCutLinkCheckTgtOutsFn : Fn :=
  tqbe $mul_cut_link_check_tgt_outs(%subBuf:l, %cutBuf:l, %nGates:l, %nOut:l, %side:l) -> l {
    %nG2 =l shl %nGates, 1
    %subOff =l add 5, %nG2
    %cutOff =l add 6, %nG2
    loop @lpTo(%o:l = 0) {
      %done =b cugel %o, %nOut
      jnz %done, { ret 1 }, {
        %o2 =l shl %o, 1
        %is0 =l add %subOff, %o2
        %is =l add %is0, %side
        %ic =l add %cutOff, %o
        %ws =l call $mul_cut_read_u32(%subBuf, %is)
        %wc =l call $mul_cut_read_u32(%cutBuf, %ic)
        %eq =b ceql %ws, %wc
        jnz %eq, {
          %o1 =l add %o, 1
          continue @lpTo(%o1)
        }, { ret 0 }
      }
    }
  }

/-! ## 2. Shell `CEC2` Embedding Checkers (`hMul1Shell`) -/

/-- Validate `(shellPiToCec, cecPiToShell)` left-inverse table over `0 ≤ i < nShellPi`. -/
@[expose] def mulCutLinkCheckShellPiMapFn : Fn :=
  tqbe $mul_cut_link_check_shell_pimap(%witBuf:l, %offPiToCec:l, %offCecToPi:l,
      %nShellPi:l, %cecNPi:l) -> l {
    loop @lpSp(%i:l = 0) {
      %done =b cugel %i, %nShellPi
      jnz %done, { ret 1 }, {
        %idx =l add %offPiToCec, %i
        %cl =l call $mul_cut_read_u32(%witBuf, %idx)
        %isUn =b ceql %cl, 4294967295
        jnz %isUn, {
          %i1 =l add %i, 1
          continue @lpSp(%i1)
        }, {
          %odd =l and %cl, 1
          %isEv =b ceql %odd, 0
          %k =l lshr %cl, 1
          %k1 =b cugel %k, 1
          %k2 =b culel %k, %cecNPi
          %c0 =b and %isEv, %k1
          %c1 =b and %c0, %k2
          jnz %c1, {
            %km1 =l sub %k, 1
            %cidx =l add %offCecToPi, %km1
            %back =l call $mul_cut_read_u32(%witBuf, %cidx)
            %want =l add %i, 1
            %ok =b ceql %back, %want
            jnz %ok, {
              %i2 =l add %i, 1
              continue @lpSp(%i2)
            }, { ret 0 }
          }, { ret 0 }
        }
      }
    }
  }

/-- Check `Spec.gateMatch` against a `CEC2` buffer whose AND gates start at word offset `5`. -/
@[expose] def mulCutLinkCecGateMatchFn : Fn :=
  tqbe $mul_cut_link_cec_gate_match(%cecBuf:l, %nPi:l, %nGates:l, %ma:l, %mb:l, %tl:l) -> l {
    %ma0 =b ceql %ma, 0
    %mb0 =b ceql %mb, 0
    %any0 =b or %ma0, %mb0
    %tl0 =b ceql %tl, 0
    %s0 =b and %any0, %tl0
    %ma1 =b ceql %ma, 1
    %tlMb =b ceql %tl, %mb
    %s1 =b and %ma1, %tlMb
    %mb1 =b ceql %mb, 1
    %tlMa =b ceql %tl, %ma
    %s2 =b and %mb1, %tlMa
    %same =b ceql %ma, %mb
    %s3 =b and %same, %tlMa
    %o01 =b or %s0, %s1
    %o012 =b or %o01, %s2
    %shortOk =b or %o012, %s3
    jnz %shortOk, { ret 1 }, {
      %tlOdd =l and %tl, 1
      %isNeg =b cnel %tlOdd, 0
      jnz %isNeg, { ret 0 }, {
        %tv =l lshr %tl, 1
        %gtPi =b cugtl %tv, %nPi
        jnz %gtPi, {
          %t0 =l sub %tv, %nPi
          %ti =l sub %t0, 1
          %inBnd =b cultl %ti, %nGates
          jnz %inBnd, {
            %ti2 =l shl %ti, 1
            %idxA =l add 5, %ti2
            %idxB =l add %idxA, 1
            %ta =l call $mul_cut_read_u32(%cecBuf, %idxA)
            %tb =l call $mul_cut_read_u32(%cecBuf, %idxB)
            %a1 =b ceql %ma, %ta
            %b1 =b ceql %mb, %tb
            %m1 =b and %a1, %b1
            %a2 =b ceql %ma, %tb
            %b2 =b ceql %mb, %ta
            %m2 =b and %a2, %b2
            %m =b or %m1, %m2
            %rm =l select %m, 1, 0
            ret %rm
          }, { ret 0 }
        }, { ret 0 }
      }
    }
  }

/-- Map a shell literal `%lit` through `(shellPiToCec, shellGateMap)` into `mul1ShellProb`
(`0xFFFFFFFF` if an unmapped PI is referenced). -/
@[expose] def mulCutLinkMapShellLitFn : Fn :=
  tqbe $mul_cut_link_map_shell_lit(%witBuf:l, %offPiToCec:l, %offGateMap:l,
      %nShellPi:l, %lit:l) -> l {
    %v =l lshr %lit, 1
    %is0 =b ceql %v, 0
    jnz %is0, { ret %lit }, {
      %isPi =b culel %v, %nShellPi
      jnz %isPi, {
        %vm1 =l sub %v, 1
        %pidx =l add %offPiToCec, %vm1
        %cl =l call $mul_cut_read_u32(%witBuf, %pidx)
        %isUn =b ceql %cl, 4294967295
        jnz %isUn, { ret 4294967295 }, {
          %inv =l and %lit, 1
          %res =l xor %cl, %inv
          ret %res
        }
      }, {
        %t0 =l sub %v, %nShellPi
        %gi =l sub %t0, 1
        %gidx =l add %offGateMap, %gi
        %gl =l call $mul_cut_read_u32(%witBuf, %gidx)
        %inv =l and %lit, 1
        %res =l xor %gl, %inv
        ret %res
      }
    }
  }

/-- Check structural gate embedding of `cutBuf`'s `shell` AIG into `shellCecBuf`. -/
@[expose] def mulCutLinkCheckShellGatesFn : Fn :=
  tqbe $mul_cut_link_check_shell_gates(%shellCecBuf:l, %cutBuf:l, %witBuf:l,
      %offPiToCec:l, %offGateMap:l) -> l {
    %nPi =l call $mul_cut_read_u32(%cutBuf, 0:l)
    %nCut =l call $mul_cut_read_u32(%cutBuf, 1:l)
    %nOut =l call $mul_cut_read_u32(%cutBuf, 2:l)
    %nTgt =l call $mul_cut_read_u32(%cutBuf, 3:l)
    %nLane =l call $mul_cut_read_u32(%cutBuf, 4:l)
    %nShell =l call $mul_cut_read_u32(%cutBuf, 5:l)
    %nShellPi =l add %nPi, %nCut
    %t2 =l shl %nTgt, 1
    %l2 =l shl %nLane, 1
    %o0 =l add 6, %t2
    %o1 =l add %o0, %nOut
    %o2 =l add %o1, %l2
    %o3 =l add %o2, %nCut
    %offShell =l add %o3, %nLane
    %cecNPi =l call $mul_cut_read_u32(%shellCecBuf, 2:l)
    %cecNG =l call $mul_cut_read_u32(%shellCecBuf, 3:l)
    %lim0 =l add %nShellPi, 1
    loop @lpSg(%j:l = 0) {
      %done =b cugel %j, %nShell
      jnz %done, { ret 1 }, {
        %j2 =l shl %j, 1
        %ia =l add %offShell, %j2
        %ib =l add %ia, 1
        %la =l call $mul_cut_read_u32(%cutBuf, %ia)
        %lb =l call $mul_cut_read_u32(%cutBuf, %ib)
        %va =l lshr %la, 1
        %vb =l lshr %lb, 1
        %lim =l add %lim0, %j
        %oka =b cultl %va, %lim
        %okb =b cultl %vb, %lim
        %okab =b and %oka, %okb
        jnz %okab, {
          %ma =l call $mul_cut_link_map_shell_lit(%witBuf, %offPiToCec, %offGateMap, %nShellPi, %la)
          %mb =l call $mul_cut_link_map_shell_lit(%witBuf, %offPiToCec, %offGateMap, %nShellPi, %lb)
          %maOk =b cnel %ma, 4294967295
          %mbOk =b cnel %mb, 4294967295
          %mOk =b and %maOk, %mbOk
          jnz %mOk, {
            %gidx =l add %offGateMap, %j
            %tl =l call $mul_cut_read_u32(%witBuf, %gidx)
            %gm =l call $mul_cut_link_cec_gate_match(%shellCecBuf, %cecNPi, %cecNG, %ma, %mb, %tl)
            %gmOk =b ceql %gm, 1
            jnz %gmOk, {
              %j1 =l add %j, 1
              continue @lpSg(%j1)
            }, { ret 0 }
          }, { ret 0 }
        }, { ret 0 }
      }
    }
  }

/-- Check shell output-literal correspondence against `shellCecBuf.outs[o]` (`side = 0/1`). -/
@[expose] def mulCutLinkCheckShellOutsFn : Fn :=
  tqbe $mul_cut_link_check_shell_outs(%shellCecBuf:l, %cutBuf:l, %witBuf:l,
      %offPiToCec:l, %offGateMap:l, %side:l) -> l {
    %nPi =l call $mul_cut_read_u32(%cutBuf, 0:l)
    %nCut =l call $mul_cut_read_u32(%cutBuf, 1:l)
    %nOut =l call $mul_cut_read_u32(%cutBuf, 2:l)
    %nTgt =l call $mul_cut_read_u32(%cutBuf, 3:l)
    %nLane =l call $mul_cut_read_u32(%cutBuf, 4:l)
    %nShell =l call $mul_cut_read_u32(%cutBuf, 5:l)
    %nShellPi =l add %nPi, %nCut
    %t2 =l shl %nTgt, 1
    %l2 =l shl %nLane, 1
    %s2 =l shl %nShell, 1
    %o0 =l add 6, %t2
    %o1 =l add %o0, %nOut
    %o2 =l add %o1, %l2
    %o3 =l add %o2, %nCut
    %o4 =l add %o3, %nLane
    %offShellOuts =l add %o4, %s2
    %cecNG =l call $mul_cut_read_u32(%shellCecBuf, 3:l)
    %cg2 =l shl %cecNG, 1
    %cecOffOuts =l add 5, %cg2
    %lim0 =l add %nShellPi, 1
    %lim =l add %lim0, %nShell
    loop @lpSo(%o:l = 0) {
      %done =b cugel %o, %nOut
      jnz %done, { ret 1 }, {
        %oi =l add %offShellOuts, %o
        %sl =l call $mul_cut_read_u32(%cutBuf, %oi)
        %sv =l lshr %sl, 1
        %inB =b cultl %sv, %lim
        jnz %inB, {
          %ms =l call $mul_cut_link_map_shell_lit(%witBuf, %offPiToCec, %offGateMap, %nShellPi, %sl)
          %mOk =b cnel %ms, 4294967295
          jnz %mOk, {
            %o2 =l shl %o, 1
            %co0 =l add %cecOffOuts, %o2
            %co =l add %co0, %side
            %want =l call $mul_cut_read_u32(%shellCecBuf, %co)
            %eq =b ceql %ms, %want
            jnz %eq, {
              %o1 =l add %o, 1
              continue @lpSo(%o1)
            }, { ret 0 }
          }, { ret 0 }
        }, { ret 0 }
      }
    }
  }

/-! ## 3. `BVP1` Lane Well-Formedness & Embedding Checkers (`hMul1Lanes`) -/

/-- Check `BVP1` variable table `[0, 1, 1, 1, ..., nVars-1, 1]` starting at word offset `8`. -/
@[expose] def mulCutLinkCheckBvpVarsFn : Fn :=
  tqbe $mul_cut_link_check_bvp_vars(%bvpBuf:l, %nVars:l) -> l {
    loop @lpBv(%k:l = 0) {
      %done =b cugel %k, %nVars
      jnz %done, { ret 1 }, {
        %k2 =l shl %k, 1
        %i0 =l add 8, %k2
        %i1 =l add %i0, 1
        %v0 =l call $mul_cut_read_u32(%bvpBuf, %i0)
        %v1 =l call $mul_cut_read_u32(%bvpBuf, %i1)
        %ok0 =b ceql %v0, %k
        %ok1 =b ceql %v1, 1
        %ok =b and %ok0, %ok1
        jnz %ok, {
          %k1 =l add %k, 1
          continue @lpBv(%k1)
        }, { ret 0 }
      }
    }
  }

/-- Check `BVP1` 1-bit core pairs `(2*m, 2*m+1)` for `2 ≤ id < nCore`. -/
@[expose] def mulCutLinkCheckBvpCoreFn : Fn :=
  tqbe $mul_cut_link_check_bvp_core(%bvpBuf:l, %nodesOff:l, %nVars:l, %nCore:l) -> l {
    loop @lpBc(%id:l = 2) {
      %done =b cugel %id, %nCore
      jnz %done, { ret 1 }, {
        %id4 =l shl %id, 2
        %id5 =l add %id4, %id
        %p0 =l add %nodesOff, %id5
        %p1 =l add %p0, 1
        %p2 =l add %p0, 2
        %p3 =l add %p0, 3
        %p4 =l add %p0, 4
        %op =l call $mul_cut_read_u32(%bvpBuf, %p0)
        %bw =l call $mul_cut_read_u32(%bvpBuf, %p1)
        %a =l call $mul_cut_read_u32(%bvpBuf, %p2)
        %b =l call $mul_cut_read_u32(%bvpBuf, %p3)
        %c =l call $mul_cut_read_u32(%bvpBuf, %p4)
        %bwOk =b ceql %bw, 1
        %cOk =b ceql %c, 0
        %isV =b ceql %op, 0
        %aV =b cultl %a, %nVars
        %bV =b ceql %b, 0
        %v0 =b and %isV, %aV
        %vOk =b and %v0, %bV
        %isA =b ceql %op, 3
        %aA =b cultl %a, %id
        %bA =b cultl %b, %id
        %a0 =b and %isA, %aA
        %aOk =b and %a0, %bA
        %opOk =b or %vOk, %aOk
        %e0 =b and %bwOk, %cOk
        %evOk =b and %e0, %opOk
        jnz %evOk, {
          %q0 =l add %p0, 5
          %q1 =l add %q0, 1
          %q2 =l add %q0, 2
          %q3 =l add %q0, 3
          %q4 =l add %q0, 4
          %nop =l call $mul_cut_read_u32(%bvpBuf, %q0)
          %nbw =l call $mul_cut_read_u32(%bvpBuf, %q1)
          %na =l call $mul_cut_read_u32(%bvpBuf, %q2)
          %nb =l call $mul_cut_read_u32(%bvpBuf, %q3)
          %nc =l call $mul_cut_read_u32(%bvpBuf, %q4)
          %n0 =b ceql %nop, 10
          %n1 =b ceql %nbw, 1
          %n2 =b ceql %na, %id
          %n3 =b ceql %nb, 0
          %n4 =b ceql %nc, 0
          %m0 =b and %n0, %n1
          %m1 =b and %n2, %n3
          %m2 =b and %m0, %m1
          %odOk =b and %m2, %n4
          jnz %odOk, {
            %idNext =l add %id, 2
            continue @lpBc(%idNext)
          }, { ret 0 }
        }, { ret 0 }
      }
    }
  }

/-- Check `BVP1` LHS & RHS `opAppend` chains (`sliceLen ≥ 2`) over `1 ≤ j < sliceLen`. -/
@[expose] def mulCutLinkCheckBvpChainsFn : Fn :=
  tqbe $mul_cut_link_check_bvp_chains(%bvpBuf:l, %nodesOff:l, %nCore:l, %sliceLen:l) -> l {
    %sm1 =l sub %sliceLen, 1
    %baseB =l add %nCore, %sm1
    %a04 =l shl %nCore, 2
    %a05 =l add %a04, %nCore
    %a0b =l add %nodesOff, %a05
    %a0b3 =l add %a0b, 3
    %lhs0 =l call $mul_cut_read_u32(%bvpBuf, %a0b3)
    %b04 =l shl %baseB, 2
    %b05 =l add %b04, %baseB
    %b0b =l add %nodesOff, %b05
    %b0b3 =l add %b0b, 3
    %rhs0 =l call $mul_cut_read_u32(%bvpBuf, %b0b3)
    %l0Ok =b cultl %lhs0, %nCore
    %r0Ok =b cultl %rhs0, %nCore
    %lrOk =b and %l0Ok, %r0Ok
    jnz %lrOk, {
      loop @lpCh(%j:l = 1) {
        %done =b cugel %j, %sliceLen
        jnz %done, { ret 1 }, {
          %jm1 =l sub %j, 1
          %nidA =l add %nCore, %jm1
          %nidB =l add %baseB, %jm1
          %na4 =l shl %nidA, 2
          %na5 =l add %na4, %nidA
          %pa =l add %nodesOff, %na5
          %pa1 =l add %pa, 1
          %pa2 =l add %pa, 2
          %pa3 =l add %pa, 3
          %pa4 =l add %pa, 4
          %opA =l call $mul_cut_read_u32(%bvpBuf, %pa)
          %wA =l call $mul_cut_read_u32(%bvpBuf, %pa1)
          %aA =l call $mul_cut_read_u32(%bvpBuf, %pa2)
          %bA =l call $mul_cut_read_u32(%bvpBuf, %pa3)
          %cA =l call $mul_cut_read_u32(%bvpBuf, %pa4)
          %jp1 =l add %j, 1
          %isJ1 =b ceql %j, 1
          %prevA =l sub %nidA, 1
          %wantBA =l select %isJ1, %lhs0, %prevA
          %okA0 =b ceql %opA, 17
          %okA1 =b ceql %wA, %jp1
          %okA2 =b cultl %aA, %nCore
          %okA3 =b ceql %bA, %wantBA
          %okA4 =b ceql %cA, 0
          %tA0 =b and %okA0, %okA1
          %tA1 =b and %okA2, %okA3
          %tA2 =b and %tA0, %tA1
          %okA =b and %tA2, %okA4
          jnz %okA, {
            %nb4 =l shl %nidB, 2
            %nb5 =l add %nb4, %nidB
            %pb =l add %nodesOff, %nb5
            %pb1 =l add %pb, 1
            %pb2 =l add %pb, 2
            %pb3 =l add %pb, 3
            %pb4 =l add %pb, 4
            %opB =l call $mul_cut_read_u32(%bvpBuf, %pb)
            %wB =l call $mul_cut_read_u32(%bvpBuf, %pb1)
            %aB =l call $mul_cut_read_u32(%bvpBuf, %pb2)
            %bB =l call $mul_cut_read_u32(%bvpBuf, %pb3)
            %cB =l call $mul_cut_read_u32(%bvpBuf, %pb4)
            %prevB =l sub %nidB, 1
            %wantBB =l select %isJ1, %rhs0, %prevB
            %okB0 =b ceql %opB, 17
            %okB1 =b ceql %wB, %jp1
            %okB2 =b cultl %aB, %nCore
            %okB3 =b ceql %bB, %wantBB
            %okB4 =b ceql %cB, 0
            %tB0 =b and %okB0, %okB1
            %tB1 =b and %okB2, %okB3
            %tB2 =b and %tB0, %tB1
            %okB =b and %tB2, %okB4
            jnz %okB, {
              continue @lpCh(%jp1)
            }, { ret 0 }
          }, { ret 0 }
        }
      }
    }, { ret 0 }
  }

/-- Check `BVP1` tail nodes (`opEq` + `opBNot` root) and optional `opAppend` chains. -/
@[expose] def mulCutLinkCheckBvpTailFn : Fn :=
  tqbe $mul_cut_link_check_bvp_tail(%bvpBuf:l, %nodesOff:l, %nNodes:l, %nCore:l, %sliceLen:l) -> l {
    %eqIdx =l sub %nNodes, 2
    %eq4 =l shl %eqIdx, 2
    %eq5 =l add %eq4, %eqIdx
    %pe =l add %nodesOff, %eq5
    %pe1 =l add %pe, 1
    %pe2 =l add %pe, 2
    %pe3 =l add %pe, 3
    %pe4 =l add %pe, 4
    %eop =l call $mul_cut_read_u32(%bvpBuf, %pe)
    %ebw =l call $mul_cut_read_u32(%bvpBuf, %pe1)
    %ea =l call $mul_cut_read_u32(%bvpBuf, %pe2)
    %eb =l call $mul_cut_read_u32(%bvpBuf, %pe3)
    %ec =l call $mul_cut_read_u32(%bvpBuf, %pe4)
    %pr =l add %pe, 5
    %pr1 =l add %pr, 1
    %pr2 =l add %pr, 2
    %pr3 =l add %pr, 3
    %pr4 =l add %pr, 4
    %rop =l call $mul_cut_read_u32(%bvpBuf, %pr)
    %rbw =l call $mul_cut_read_u32(%bvpBuf, %pr1)
    %ra =l call $mul_cut_read_u32(%bvpBuf, %pr2)
    %rb =l call $mul_cut_read_u32(%bvpBuf, %pr3)
    %rc =l call $mul_cut_read_u32(%bvpBuf, %pr4)
    %ok0 =b ceql %eop, 22
    %ok1 =b ceql %ebw, 1
    %ok2 =b ceql %ec, 0
    %ok3 =b ceql %rop, 26
    %ok4 =b ceql %rbw, 1
    %ok5 =b ceql %ra, %eqIdx
    %ok6 =b ceql %rb, 0
    %ok7 =b ceql %rc, 0
    %c0 =b and %ok0, %ok1
    %c1 =b and %ok2, %ok3
    %c2 =b and %ok4, %ok5
    %c3 =b and %ok6, %ok7
    %c4 =b and %c0, %c1
    %c5 =b and %c2, %c3
    %rtOk =b and %c4, %c5
    jnz %rtOk, {
      %is1 =b ceql %sliceLen, 1
      jnz %is1, {
        %aOk =b cultl %ea, %nCore
        %bOk =b cultl %eb, %nCore
        %abOk =b and %aOk, %bOk
        %r1 =l select %abOk, 1, 0
        ret %r1
      }, {
        %sm1 =l sub %sliceLen, 1
        %sm2 =l sub %sliceLen, 2
        %wantA =l add %nCore, %sm2
        %baseB =l add %nCore, %sm1
        %wantB =l add %baseB, %sm2
        %aOk =b ceql %ea, %wantA
        %bOk =b ceql %eb, %wantB
        %abOk =b and %aOk, %bOk
        jnz %abOk, {
          %rch =l call $mul_cut_link_check_bvp_chains(%bvpBuf, %nodesOff, %nCore, %sliceLen)
          ret %rch
        }, { ret 0 }
      }
    }, { ret 0 }
  }

/-- Validate a complete `BVP1` lane buffer `(bvpBuf, bvpLen)` matching `LinkSpec.bvpLaneValidBs`. -/
@[expose] def mulCutLinkCheckBvpWfFn : Fn :=
  tqbe $mul_cut_link_check_bvp_wf(%bvpBuf:l, %bvpLen:l, %sliceLen:l) -> l {
    %s1 =b cugel %sliceLen, 1
    %s2 =b culel %sliceLen, 128
    %l32 =b cugel %bvpLen, 32
    %al =l and %bvpLen, 3
    %alOk =b ceql %al, 0
    %h0 =b and %s1, %s2
    %h1 =b and %l32, %alOk
    %hOk =b and %h0, %h1
    jnz %hOk, {
      %mag =l call $mul_cut_read_u32(%bvpBuf, 0:l)
      %ver =l call $mul_cut_read_u32(%bvpBuf, 1:l)
      %nVars =l call $mul_cut_read_u32(%bvpBuf, 2:l)
      %nNodes =l call $mul_cut_read_u32(%bvpBuf, 3:l)
      %nCw =l call $mul_cut_read_u32(%bvpBuf, 4:l)
      %root =l call $mul_cut_read_u32(%bvpBuf, 5:l)
      %r0 =l call $mul_cut_read_u32(%bvpBuf, 6:l)
      %r1 =l call $mul_cut_read_u32(%bvpBuf, 7:l)
      %sm1 =l sub %sliceLen, 1
      %sm12 =l shl %sm1, 1
      %tail =l add %sm12, 2
      %minN =l add 2, %tail
      %mOk =b ceql %mag, 827348546
      %vOk =b ceql %ver, 1
      %nvOk =b cultl %nVars, 268435456
      %nnOk =b cultl %nNodes, 268435456
      %cwOk =b ceql %nCw, 2
      %rt1 =l add %root, 1
      %rtOk =b ceql %rt1, %nNodes
      %r0Ok =b ceql %r0, 0
      %r1Ok =b ceql %r1, 0
      %minOk =b cugel %nNodes, %minN
      %p0 =b and %mOk, %vOk
      %p1 =b and %nvOk, %nnOk
      %p2 =b and %cwOk, %rtOk
      %p3 =b and %r0Ok, %r1Ok
      %q0 =b and %p0, %p1
      %q1 =b and %p2, %p3
      %q2 =b and %q0, %q1
      %hdrOk =b and %q2, %minOk
      jnz %hdrOk, {
        %nCore =l sub %nNodes, %tail
        %ncOdd =l and %nCore, 1
        %evOk =b ceql %ncOdd, 0
        %nv2 =l shl %nVars, 1
        %nodesOff =l add 10, %nv2
        %nn4 =l shl %nNodes, 2
        %nn5 =l add %nn4, %nNodes
        %totW =l add %nodesOff, %nn5
        %wantLen =l shl %totW, 2
        %lenOk =b ceql %bvpLen, %wantLen
        %ok2 =b and %evOk, %lenOk
        jnz %ok2, {
          %cwOff =l add 8, %nv2
          %cwOff1 =l add %cwOff, 1
          %cw0 =l call $mul_cut_read_u32(%bvpBuf, %cwOff)
          %cw1 =l call $mul_cut_read_u32(%bvpBuf, %cwOff1)
          %n00 =l call $mul_cut_read_u32(%bvpBuf, %nodesOff)
          %p01 =l add %nodesOff, 1
          %p02 =l add %nodesOff, 2
          %p03 =l add %nodesOff, 3
          %p04 =l add %nodesOff, 4
          %p05 =l add %nodesOff, 5
          %p06 =l add %nodesOff, 6
          %p07 =l add %nodesOff, 7
          %p08 =l add %nodesOff, 8
          %p09 =l add %nodesOff, 9
          %n01 =l call $mul_cut_read_u32(%bvpBuf, %p01)
          %n02 =l call $mul_cut_read_u32(%bvpBuf, %p02)
          %n03 =l call $mul_cut_read_u32(%bvpBuf, %p03)
          %n04 =l call $mul_cut_read_u32(%bvpBuf, %p04)
          %n10 =l call $mul_cut_read_u32(%bvpBuf, %p05)
          %n11 =l call $mul_cut_read_u32(%bvpBuf, %p06)
          %n12 =l call $mul_cut_read_u32(%bvpBuf, %p07)
          %n13 =l call $mul_cut_read_u32(%bvpBuf, %p08)
          %n14 =l call $mul_cut_read_u32(%bvpBuf, %p09)
          %k0 =b ceql %cw0, 0
          %k1 =b ceql %cw1, 1
          %k2 =b ceql %n00, 1
          %k3 =b ceql %n01, 1
          %k4 =b ceql %n02, 0
          %k5 =b ceql %n03, 0
          %k6 =b ceql %n04, 0
          %k7 =b ceql %n10, 1
          %k8 =b ceql %n11, 1
          %k9 =b ceql %n12, 1
          %ka =b ceql %n13, 0
          %kb =b ceql %n14, 0
          %z0 =b and %k0, %k1
          %z1 =b and %k2, %k3
          %z2 =b and %k4, %k5
          %z3 =b and %k6, %k7
          %z4 =b and %k8, %k9
          %z5 =b and %ka, %kb
          %y0 =b and %z0, %z1
          %y1 =b and %z2, %z3
          %y2 =b and %z4, %z5
          %y3 =b and %y0, %y1
          %cOk =b and %y3, %y2
          jnz %cOk, {
            %rv =l call $mul_cut_link_check_bvp_vars(%bvpBuf, %nVars)
            %rvOk =b ceql %rv, 1
            jnz %rvOk, {
              %rc =l call $mul_cut_link_check_bvp_core(%bvpBuf, %nodesOff, %nVars, %nCore)
              %rcOk =b ceql %rc, 1
              jnz %rcOk, {
                %rt =l call $mul_cut_link_check_bvp_tail(%bvpBuf, %nodesOff, %nNodes,
                  %nCore, %sliceLen)
                ret %rt
              }, { ret 0 }
            }, { ret 0 }
          }, { ret 0 }
        }, { ret 0 }
      }, { ret 0 }
    }, { ret 0 }
  }

/-- Check `LinkSpec.bvpGateMatch` on a valid `BVP1` core region. -/
@[expose] def mulCutLinkBvpGateMatchFn : Fn :=
  tqbe $mul_cut_link_bvp_gate_match(%bvpBuf:l, %nodesOff:l, %nCore:l, %ma:l, %mb:l, %tl:l) -> l {
    %ma0 =b ceql %ma, 0
    %mb0 =b ceql %mb, 0
    %mbFlip =l xor %mb, 1
    %comp =b ceql %ma, %mbFlip
    %z0 =b or %ma0, %mb0
    %any0 =b or %z0, %comp
    jnz %any0, {
      %ok0 =b ceql %tl, 0
      %r0 =l select %ok0, 1, 0
      ret %r0
    }, {
      %ma1 =b ceql %ma, 1
      jnz %ma1, {
        %ok1 =b ceql %tl, %mb
        %r1 =l select %ok1, 1, 0
        ret %r1
      }, {
        %mb1 =b ceql %mb, 1
        jnz %mb1, {
          %ok2 =b ceql %tl, %ma
          %r2 =l select %ok2, 1, 0
          ret %r2
        }, {
          %same =b ceql %ma, %mb
          jnz %same, {
            %ok3 =b ceql %tl, %ma
            %r3 =l select %ok3, 1, 0
            ret %r3
          }, {
            %tlOdd =l and %tl, 1
            %ev =b ceql %tlOdd, 0
            %ge2 =b cugel %tl, 2
            %ltC =b cultl %tl, %nCore
            %b0 =b and %ev, %ge2
            %bOk =b and %b0, %ltC
            jnz %bOk, {
              %t4 =l shl %tl, 2
              %t5 =l add %t4, %tl
              %p =l add %nodesOff, %t5
              %pa =l add %p, 2
              %pb =l add %p, 3
              %op =l call $mul_cut_read_u32(%bvpBuf, %p)
              %a =l call $mul_cut_read_u32(%bvpBuf, %pa)
              %b =l call $mul_cut_read_u32(%bvpBuf, %pb)
              %opOk =b ceql %op, 3
              %a1 =b ceql %a, %ma
              %b1 =b ceql %b, %mb
              %m1 =b and %a1, %b1
              %a2 =b ceql %a, %mb
              %b2 =b ceql %b, %ma
              %m2 =b and %a2, %b2
              %ab =b or %m1, %m2
              %m =b and %opOk, %ab
              %rm =l select %m, 1, 0
              ret %rm
            }, { ret 0 }
          }
        }
      }
    }
  }

/-- Check `bvpVarToPi` bounds (`1 ≤ varToPi[k] ≤ nPi`) over `0 ≤ k < nVars`. -/
@[expose] def mulCutLinkCheckBvpVarBoundsFn : Fn :=
  tqbe $mul_cut_link_check_bvp_var_bounds(%witBuf:l, %offVarToPi:l, %nVars:l, %nPi:l) -> l {
    loop @lpVb(%k:l = 0) {
      %done =b cugel %k, %nVars
      jnz %done, { ret 1 }, {
        %idx =l add %offVarToPi, %k
        %p =l call $mul_cut_read_u32(%witBuf, %idx)
        %ok1 =b cugel %p, 1
        %ok2 =b culel %p, %nPi
        %ok =b and %ok1, %ok2
        jnz %ok, {
          %k1 =l add %k, 1
          continue @lpVb(%k1)
        }, { ret 0 }
      }
    }
  }

/-- Check `BvpPiMapOk` (`bvpVarToPi` bounds + `piToBvp` points to `opVar k` with
`varToPi[k] = v+1`). -/
@[expose] def mulCutLinkCheckBvpPiMapFn : Fn :=
  tqbe $mul_cut_link_check_bvp_pimap(%bvpBuf:l, %witBuf:l, %offVarToPi:l,
      %offPiToBvp:l, %nPi:l, %nCore:l) -> l {
    %nVars =l call $mul_cut_read_u32(%bvpBuf, 2:l)
    %r0 =l call $mul_cut_link_check_bvp_var_bounds(%witBuf, %offVarToPi, %nVars, %nPi)
    %r0Ok =b ceql %r0, 1
    jnz %r0Ok, {
      %nv2 =l shl %nVars, 1
      %nodesOff =l add 10, %nv2
      loop @lpBp(%v:l = 0) {
        %done =b cugel %v, %nPi
        jnz %done, { ret 1 }, {
          %pidx =l add %offPiToBvp, %v
          %nd =l call $mul_cut_read_u32(%witBuf, %pidx)
          %isUn =b ceql %nd, 4294967295
          jnz %isUn, {
            %v1 =l add %v, 1
            continue @lpBp(%v1)
          }, {
            %odd =l and %nd, 1
            %ev =b ceql %odd, 0
            %ge2 =b cugel %nd, 2
            %ltC =b cultl %nd, %nCore
            %b0 =b and %ev, %ge2
            %bOk =b and %b0, %ltC
            jnz %bOk, {
              %nd4 =l shl %nd, 2
              %nd5 =l add %nd4, %nd
              %np =l add %nodesOff, %nd5
              %npa =l add %np, 2
              %op =l call $mul_cut_read_u32(%bvpBuf, %np)
              %k =l call $mul_cut_read_u32(%bvpBuf, %npa)
              %opOk =b ceql %op, 0
              %kOk =b cultl %k, %nVars
              %okK =b and %opOk, %kOk
              jnz %okK, {
                %vidx =l add %offVarToPi, %k
                %pv =l call $mul_cut_read_u32(%witBuf, %vidx)
                %want =l add %v, 1
                %pOk =b ceql %pv, %want
                jnz %pOk, {
                  %v2 =l add %v, 1
                  continue @lpBp(%v2)
                }, { ret 0 }
              }, { ret 0 }
            }, { ret 0 }
          }
        }
      }
    }, { ret 0 }
  }

/-- Map a lane literal `%lit` through `(piToBvp, laneMap)` into a `BVP1` core node
(`0xFFFFFFFF` if an unmapped PI or out-of-COI gate is referenced). -/
@[expose] def mulCutLinkMapBvpLitFn : Fn :=
  tqbe $mul_cut_link_map_bvp_lit(%witBuf:l, %offPiToBvp:l, %offLaneMap:l, %nPi:l, %lit:l) -> l {
    %v =l lshr %lit, 1
    %inv =l and %lit, 1
    %is0 =b ceql %v, 0
    jnz %is0, { ret %inv }, {
      %isPi =b culel %v, %nPi
      jnz %isPi, {
        %vm1 =l sub %v, 1
        %pidx =l add %offPiToBvp, %vm1
        %nd =l call $mul_cut_read_u32(%witBuf, %pidx)
        %isUn =b ceql %nd, 4294967295
        jnz %isUn, { ret 4294967295 }, {
          %res =l xor %nd, %inv
          ret %res
        }
      }, {
        %t0 =l sub %v, %nPi
        %gi =l sub %t0, 1
        %gidx =l add %offLaneMap, %gi
        %nd =l call $mul_cut_read_u32(%witBuf, %gidx)
        %isUn =b ceql %nd, 4294967295
        jnz %isUn, { ret 4294967295 }, {
          %res =l xor %nd, %inv
          ret %res
        }
      }
    }
  }

/-- Check structural gate embedding of active COI gates of `cutBuf.lanes` into `bvpBuf`. -/
@[expose] def mulCutLinkCheckLaneGatesFn : Fn :=
  tqbe $mul_cut_link_check_lane_gates(%bvpBuf:l, %cutBuf:l, %witBuf:l,
      %offPiToBvp:l, %offLaneMap:l, %nCore:l) -> l {
    %nPi =l call $mul_cut_read_u32(%cutBuf, 0:l)
    %nOut =l call $mul_cut_read_u32(%cutBuf, 2:l)
    %nTgt =l call $mul_cut_read_u32(%cutBuf, 3:l)
    %nLane =l call $mul_cut_read_u32(%cutBuf, 4:l)
    %t2 =l shl %nTgt, 1
    %o0 =l add 6, %t2
    %offLane =l add %o0, %nOut
    %nVars =l call $mul_cut_read_u32(%bvpBuf, 2:l)
    %nv2 =l shl %nVars, 1
    %nodesOff =l add 10, %nv2
    %lim0 =l add %nPi, 1
    loop @lpLg(%i:l = 0) {
      %done =b cugel %i, %nLane
      jnz %done, { ret 1 }, {
        %midx =l add %offLaneMap, %i
        %tl =l call $mul_cut_read_u32(%witBuf, %midx)
        %isUn =b ceql %tl, 4294967295
        jnz %isUn, {
          %i1 =l add %i, 1
          continue @lpLg(%i1)
        }, {
          %tlOk =b cultl %tl, %nCore
          jnz %tlOk, {
            %i2 =l shl %i, 1
            %ia =l add %offLane, %i2
            %ib =l add %ia, 1
            %la =l call $mul_cut_read_u32(%cutBuf, %ia)
            %lb =l call $mul_cut_read_u32(%cutBuf, %ib)
            %va =l lshr %la, 1
            %vb =l lshr %lb, 1
            %lim =l add %lim0, %i
            %oka =b cultl %va, %lim
            %okb =b cultl %vb, %lim
            %okab =b and %oka, %okb
            jnz %okab, {
              %ma =l call $mul_cut_link_map_bvp_lit(%witBuf, %offPiToBvp, %offLaneMap, %nPi, %la)
              %mb =l call $mul_cut_link_map_bvp_lit(%witBuf, %offPiToBvp, %offLaneMap, %nPi, %lb)
              %maOk =b cnel %ma, 4294967295
              %mbOk =b cnel %mb, 4294967295
              %mOk =b and %maOk, %mbOk
              jnz %mOk, {
                %gm =l call $mul_cut_link_bvp_gate_match(%bvpBuf, %nodesOff, %nCore, %ma, %mb, %tl)
                %gmOk =b ceql %gm, 1
                jnz %gmOk, {
                  %i2n =l add %i, 1
                  continue @lpLg(%i2n)
                }, { ret 0 }
              }, { ret 0 }
            }, { ret 0 }
          }, { ret 0 }
        }
      }
    }
  }

/-- Check slice output correspondence of `cutBuf.laneOuts[lo .. lo+sliceLen)` against `bvpBuf`
(`packed = (lo <<< 16) ||| (sliceLen <<< 1) ||| side`). -/
@[expose] def mulCutLinkCheckLaneOutsFn : Fn :=
  tqbe $mul_cut_link_check_lane_outs(%bvpBuf:l, %cutBuf:l, %witBuf:l,
      %offPiToBvp:l, %offLaneMap:l, %packed:l) -> l {
    %side =l and %packed, 1
    %p1 =l lshr %packed, 1
    %sliceLen =l and %p1, 32767
    %lo =l lshr %packed, 16
    %nPi =l call $mul_cut_read_u32(%cutBuf, 0:l)
    %nOut =l call $mul_cut_read_u32(%cutBuf, 2:l)
    %nTgt =l call $mul_cut_read_u32(%cutBuf, 3:l)
    %nLane =l call $mul_cut_read_u32(%cutBuf, 4:l)
    %t2 =l shl %nTgt, 1
    %l2 =l shl %nLane, 1
    %o0 =l add 6, %t2
    %o1 =l add %o0, %nOut
    %offLaneOuts =l add %o1, %l2
    %nVars =l call $mul_cut_read_u32(%bvpBuf, 2:l)
    %nNodes =l call $mul_cut_read_u32(%bvpBuf, 3:l)
    %nv2 =l shl %nVars, 1
    %nodesOff =l add 10, %nv2
    %sm1 =l sub %sliceLen, 1
    %sm12 =l shl %sm1, 1
    %tail =l add %sm12, 2
    %nCore =l sub %nNodes, %tail
    %lim0 =l add %nPi, 1
    %lim =l add %lim0, %nLane
    %isSide0 =b ceql %side, 0
    %baseB =l add %nCore, %sm1
    %baseOut =l select %isSide0, %nCore, %baseB
    %isLen1 =b ceql %sliceLen, 1
    loop @lpLo(%j:l = 0) {
      %done =b cugel %j, %sliceLen
      jnz %done, { ret 1 }, {
        %c =l add %lo, %j
        %ci =l add %offLaneOuts, %c
        %ol =l call $mul_cut_read_u32(%cutBuf, %ci)
        %ov =l lshr %ol, 1
        %inB =b cultl %ov, %lim
        jnz %inB, {
          %mo =l call $mul_cut_link_map_bvp_lit(%witBuf, %offPiToBvp, %offLaneMap, %nPi, %ol)
          %mOk =b cnel %mo, 4294967295
          jnz %mOk, {
            jnz %isLen1, {
              %nc4 =l shl %nCore, 2
              %nc5 =l add %nc4, %nCore
              %pe =l add %nodesOff, %nc5
              %pe2 =l add %pe, 2
              %pw =l add %pe2, %side
              %want1 =l call $mul_cut_read_u32(%bvpBuf, %pw)
              %eq1 =b ceql %mo, %want1
              jnz %eq1, {
                %j1 =l add %j, 1
                continue @lpLo(%j1)
              }, { ret 0 }
            }, {
              %isJ0 =b ceql %j, 0
              jnz %isJ0, {
                %bo4 =l shl %baseOut, 2
                %bo5 =l add %bo4, %baseOut
                %pb =l add %nodesOff, %bo5
                %pb3 =l add %pb, 3
                %want0 =l call $mul_cut_read_u32(%bvpBuf, %pb3)
                %eq0 =b ceql %mo, %want0
                jnz %eq0, {
                  %j2 =l add %j, 1
                  continue @lpLo(%j2)
                }, { ret 0 }
              }, {
                %jm1 =l sub %j, 1
                %nid =l add %baseOut, %jm1
                %nd4 =l shl %nid, 2
                %nd5 =l add %nd4, %nid
                %pn =l add %nodesOff, %nd5
                %pn2 =l add %pn, 2
                %wantN =l call $mul_cut_read_u32(%bvpBuf, %pn2)
                %eqN =b ceql %mo, %wantN
                jnz %eqN, {
                  %j3 =l add %j, 1
                  continue @lpLo(%j3)
                }, { ret 0 }
              }
            }
          }, { ret 0 }
        }, { ret 0 }
      }
    }
  }

/-- Check one `BVP1` lane's PI-map + Gold & Impl lane embeddings
(`slicePacked = (lo <<< 16) ||| len`). -/
@[expose] def mulCutLinkCheckOneLaneFn : Fn :=
  tqbe $mul_cut_link_check_one_lane(%bvpPtr:l, %goldBuf:l, %implBuf:l,
      %witBuf:l, %witCur:l, %slicePacked:l) -> l {
    %lo =l lshr %slicePacked, 16
    %sliceLen =l and %slicePacked, 65535
    %nVars =l call $mul_cut_read_u32(%bvpPtr, 2:l)
    %nNodes =l call $mul_cut_read_u32(%bvpPtr, 3:l)
    %sm1 =l sub %sliceLen, 1
    %sm12 =l shl %sm1, 1
    %tail =l add %sm12, 2
    %nCore =l sub %nNodes, %tail
    %nPi =l call $mul_cut_read_u32(%goldBuf, 0:l)
    %nLaneG =l call $mul_cut_read_u32(%goldBuf, 4:l)
    %offPiToBvp =l add %witCur, %nVars
    %offMapG =l add %offPiToBvp, %nPi
    %offMapI =l add %offMapG, %nLaneG
    %rp =l call $mul_cut_link_check_bvp_pimap(%bvpPtr, %witBuf, %witCur, %offPiToBvp, %nPi, %nCore)
    %rpOk =b ceql %rp, 1
    jnz %rpOk, {
      %rgg =l call $mul_cut_link_check_lane_gates(%bvpPtr, %goldBuf, %witBuf,
        %offPiToBvp, %offMapG, %nCore)
      %rggOk =b ceql %rgg, 1
      jnz %rggOk, {
        %loSh =l shl %lo, 16
        %slSh =l shl %sliceLen, 1
        %pkG =l or %loSh, %slSh
        %rgo =l call $mul_cut_link_check_lane_outs(%bvpPtr, %goldBuf, %witBuf,
          %offPiToBvp, %offMapG, %pkG)
        %rgoOk =b ceql %rgo, 1
        jnz %rgoOk, {
          %rig =l call $mul_cut_link_check_lane_gates(%bvpPtr, %implBuf, %witBuf,
            %offPiToBvp, %offMapI, %nCore)
          %rigOk =b ceql %rig, 1
          jnz %rigOk, {
            %pkI =l or %pkG, 1
            %rio =l call $mul_cut_link_check_lane_outs(%bvpPtr, %implBuf, %witBuf,
              %offPiToBvp, %offMapI, %pkI)
            ret %rio
          }, { ret 0 }
        }, { ret 0 }
      }, { ret 0 }
    }, { ret 0 }
  }

/-! ## 4. Cut-Coverage, All-Lanes Loop & Top-Level `$mul_cut_link_check` -/

/-- Validate `laneSlices` bounds (`1 ≤ len_m ≤ 128`, `lo_m + len_m ≤ nCut`) over
`0 ≤ m < nLanes`. -/
@[expose] def mulCutLinkCheckSlicesFn : Fn :=
  tqbe $mul_cut_link_check_slices(%witBuf:l, %offSlices:l, %nCut:l, %nLanes:l) -> l {
    loop @lpSl(%m:l = 0) {
      %done =b cugel %m, %nLanes
      jnz %done, { ret 1 }, {
        %m2 =l shl %m, 1
        %i0 =l add %offSlices, %m2
        %i1 =l add %i0, 1
        %lo =l call $mul_cut_read_u32(%witBuf, %i0)
        %sl =l call $mul_cut_read_u32(%witBuf, %i1)
        %ok1 =b cugel %sl, 1
        %ok2 =b culel %sl, 128
        %hi =l add %lo, %sl
        %ok3 =b culel %hi, %nCut
        %c0 =b and %ok1, %ok2
        %ok =b and %c0, %ok3
        jnz %ok, {
          %m1 =l add %m, 1
          continue @lpSl(%m1)
        }, { ret 0 }
      }
    }
  }

/-- Validate `cutToLane[c]` covers every `0 ≤ c < nCut` via `laneSlices`. -/
@[expose] def mulCutLinkCheckCutCoverFn : Fn :=
  tqbe $mul_cut_link_check_cut_cover(%witBuf:l, %offCutToLane:l, %offSlices:l,
      %nCut:l, %nLanes:l) -> l {
    %rs =l call $mul_cut_link_check_slices(%witBuf, %offSlices, %nCut, %nLanes)
    %rsOk =b ceql %rs, 1
    jnz %rsOk, {
      loop @lpCc(%c:l = 0) {
        %done =b cugel %c, %nCut
        jnz %done, { ret 1 }, {
          %ci =l add %offCutToLane, %c
          %m =l call $mul_cut_read_u32(%witBuf, %ci)
          %mOk =b cultl %m, %nLanes
          jnz %mOk, {
            %m2 =l shl %m, 1
            %i0 =l add %offSlices, %m2
            %i1 =l add %i0, 1
            %lo =l call $mul_cut_read_u32(%witBuf, %i0)
            %sl =l call $mul_cut_read_u32(%witBuf, %i1)
            %hi =l add %lo, %sl
            %ok1 =b culel %lo, %c
            %ok2 =b cultl %c, %hi
            %ok =b and %ok1, %ok2
            jnz %ok, {
              %c1 =l add %c, 1
              continue @lpCc(%c1)
            }, { ret 0 }
          }, { ret 0 }
        }
      }
    }, { ret 0 }
  }

/-- Walk all `nLanes` framed `BVP1` lane buffers in `(bvpBuf, bvpLen)` and per-lane witness records
in `(witBuf, witWords)`, checking exact framing exhaustion on both streams. -/
@[expose] def mulCutLinkCheckAllLanesFn : Fn :=
  tqbe $mul_cut_link_check_all_lanes(%bvpBuf:l, %bvpLen:l, %witBuf:l, %witWords:l,
      %goldBuf:l, %implBuf:l) -> l {
    %nPi =l call $mul_cut_read_u32(%goldBuf, 0:l)
    %nCut =l call $mul_cut_read_u32(%goldBuf, 1:l)
    %nLaneG =l call $mul_cut_read_u32(%goldBuf, 4:l)
    %nShellG =l call $mul_cut_read_u32(%goldBuf, 5:l)
    %nLaneI =l call $mul_cut_read_u32(%implBuf, 4:l)
    %nShellI =l call $mul_cut_read_u32(%implBuf, 5:l)
    %nLanes =l call $mul_cut_read_u32(%witBuf, 2:l)
    %cecNPi =l call $mul_cut_read_u32(%witBuf, 3:l)
    %nShellPi =l add %nPi, %nCut
    %w0 =l add 4, %nShellPi
    %w1 =l add %w0, %cecNPi
    %w2 =l add %w1, %nShellG
    %offCutToLane =l add %w2, %nShellI
    %offSlices =l add %offCutToLane, %nCut
    %nL2 =l shl %nLanes, 1
    %offRecs =l add %offSlices, %nL2
    %baseRec0 =l add %nPi, %nLaneG
    %baseRec =l add %baseRec0, %nLaneI
    loop @lpAll(%m:l = 0, %bvpPos:l = 0, %witCur:l = %offRecs) {
      %done =b cugel %m, %nLanes
      jnz %done, {
        %e1 =b ceql %bvpPos, %bvpLen
        %e2 =b ceql %witCur, %witWords
        %eq =b and %e1, %e2
        %res =l select %eq, 1, 0
        ret %res
      }, {
        %bvpPos4 =l add %bvpPos, 4
        %hasHdr =b culel %bvpPos4, %bvpLen
        jnz %hasHdr, {
          %bwIdx =l lshr %bvpPos, 2
          %bvpSLen =l call $mul_cut_read_u32(%bvpBuf, %bwIdx)
          %al =l and %bvpSLen, 3
          %alOk =b ceql %al, 0
          %bvpNext =l add %bvpPos4, %bvpSLen
          %inB =b culel %bvpNext, %bvpLen
          %fOk =b and %alOk, %inB
          jnz %fOk, {
            %bvpPtr =l add %bvpBuf, %bvpPos4
            %m2 =l shl %m, 1
            %s0 =l add %offSlices, %m2
            %s1 =l add %s0, 1
            %lo =l call $mul_cut_read_u32(%witBuf, %s0)
            %sl =l call $mul_cut_read_u32(%witBuf, %s1)
            %rwf =l call $mul_cut_link_check_bvp_wf(%bvpPtr, %bvpSLen, %sl)
            %rwfOk =b ceql %rwf, 1
            jnz %rwfOk, {
              %nVars =l call $mul_cut_read_u32(%bvpPtr, 2:l)
              %recW =l add %nVars, %baseRec
              %witNext =l add %witCur, %recW
              %wInB =b culel %witNext, %witWords
              jnz %wInB, {
                %loSh =l shl %lo, 16
                %slPk =l or %loSh, %sl
                %rl =l call $mul_cut_link_check_one_lane(%bvpPtr, %goldBuf, %implBuf,
                  %witBuf, %witCur, %slPk)
                %rlOk =b ceql %rl, 1
                jnz %rlOk, {
                  %m1 =l add %m, 1
                  continue @lpAll(%m1, %bvpNext, %witNext)
                }, { ret 0 }
              }, { ret 0 }
            }, { ret 0 }
          }, { ret 0 }
        }, { ret 0 }
      }
    }
  }

/-- Check all `16` cross-buffer dimension equalities, witness magic/version, and witness-section
bounds (`dimsOk`) across `subBs`, `shellBs`, `goldBs`, `implBs`, and `witBuf`. -/
@[expose] def mulCutLinkCheckDimsFn : Fn :=
  tqbe $mul_cut_link_check_dims(%pSub:l, %pShell:l, %pGold:l, %pImpl:l,
      %buf2:l, %witWords:l) -> l {
    %subNPi =l call $mul_cut_read_u32(%pSub, 2:l)
    %subNG =l call $mul_cut_read_u32(%pSub, 3:l)
    %subNO =l call $mul_cut_read_u32(%pSub, 4:l)
    %shNPi =l call $mul_cut_read_u32(%pShell, 2:l)
    %shNO =l call $mul_cut_read_u32(%pShell, 4:l)
    %gNPi =l call $mul_cut_read_u32(%pGold, 0:l)
    %gNCut =l call $mul_cut_read_u32(%pGold, 1:l)
    %gNOut =l call $mul_cut_read_u32(%pGold, 2:l)
    %gNTgt =l call $mul_cut_read_u32(%pGold, 3:l)
    %gNSh =l call $mul_cut_read_u32(%pGold, 5:l)
    %iNPi =l call $mul_cut_read_u32(%pImpl, 0:l)
    %iNCut =l call $mul_cut_read_u32(%pImpl, 1:l)
    %iNOut =l call $mul_cut_read_u32(%pImpl, 2:l)
    %iNTgt =l call $mul_cut_read_u32(%pImpl, 3:l)
    %iNSh =l call $mul_cut_read_u32(%pImpl, 5:l)
    %wMag =l call $mul_cut_read_u32(%buf2, 0:l)
    %wVer =l call $mul_cut_read_u32(%buf2, 1:l)
    %nLanes =l call $mul_cut_read_u32(%buf2, 2:l)
    %wShPi =l call $mul_cut_read_u32(%buf2, 3:l)
    %d0 =b ceql %subNPi, %gNPi
    %d1 =b ceql %gNPi, %iNPi
    %d2 =b cugel %gNCut, 1
    %d3 =b ceql %gNCut, %iNCut
    %d4 =b ceql %subNO, %gNOut
    %d5 =b ceql %gNOut, %iNOut
    %d6 =b ceql %subNG, %gNTgt
    %d7 =b ceql %gNTgt, %iNTgt
    %d8 =b ceql %shNO, %gNOut
    %d9 =b ceql %wMag, 827081549
    %da =b ceql %wVer, 1
    %db =b cugel %nLanes, 1
    %dc =b culel %nLanes, 1024
    %dd =b ceql %wShPi, %shNPi
    %nShellPi =l add %gNPi, %gNCut
    %de =b cultl %nShellPi, 268435456
    %u0 =l add 4, %nShellPi
    %u1 =l add %u0, %shNPi
    %u2 =l add %u1, %gNSh
    %offCut2 =l add %u2, %iNSh
    %offSl =l add %offCut2, %gNCut
    %nl2 =l shl %nLanes, 1
    %offRecs =l add %offSl, %nl2
    %df =b culel %offRecs, %witWords
    %m0 =b and %d0, %d1
    %m1 =b and %d2, %d3
    %m2 =b and %d4, %d5
    %m3 =b and %d6, %d7
    %m4 =b and %d8, %d9
    %m5 =b and %da, %db
    %m6 =b and %dc, %dd
    %m7 =b and %de, %df
    %n0 =b and %m0, %m1
    %n1 =b and %m2, %m3
    %n2 =b and %m4, %m5
    %n3 =b and %m6, %m7
    %q0 =b and %n0, %n1
    %q1 =b and %n2, %n3
    %dimsOk =b and %q0, %q1
    %res =l select %dimsOk, 1, 0
    ret %res
  }

/-- Check Gold & Impl target gates and outputs against `subBs` (`hMul1Link`). -/
@[expose] def mulCutLinkCheckTgtPartFn : Fn :=
  tqbe $mul_cut_link_check_tgt_part(%pSub:l, %pGold:l, %pImpl:l, %subNG:l, %subNO:l) -> l {
    %rt0 =l call $mul_cut_link_check_tgt_gates(%pSub, %pGold, %subNG)
    %rt1 =l call $mul_cut_link_check_tgt_gates(%pSub, %pImpl, %subNG)
    %rt2 =l call $mul_cut_link_check_tgt_outs(%pSub, %pGold, %subNG, %subNO, 0:l)
    %rt3 =l call $mul_cut_link_check_tgt_outs(%pSub, %pImpl, %subNG, %subNO, 1:l)
    %t0 =b ceql %rt0, 1
    %t1 =b ceql %rt1, 1
    %t2 =b ceql %rt2, 1
    %t3 =b ceql %rt3, 1
    %tt0 =b and %t0, %t1
    %tt1 =b and %t2, %t3
    %tgtOk =b and %tt0, %tt1
    %res =l select %tgtOk, 1, 0
    ret %res
  }

/-- Check shell PI bijection and Gold & Impl shell gate/output embeddings (`hMul1Shell`). -/
@[expose] def mulCutLinkCheckShellPartFn : Fn :=
  tqbe $mul_cut_link_check_shell_part(%pShell:l, %pGold:l, %pImpl:l, %buf2:l,
      %nShellPi:l, %shNPi:l) -> l {
    %gNSh =l call $mul_cut_read_u32(%pGold, 5:l)
    %u0 =l add 4, %nShellPi
    %u1 =l add %u0, %shNPi
    %u2 =l add %u1, %gNSh
    %rs0 =l call $mul_cut_link_check_shell_pimap(%buf2, 4:l, %u0, %nShellPi, %shNPi)
    %rs1 =l call $mul_cut_link_check_shell_gates(%pShell, %pGold, %buf2, 4:l, %u1)
    %rs2 =l call $mul_cut_link_check_shell_outs(%pShell, %pGold, %buf2, 4:l, %u1, 0:l)
    %rs3 =l call $mul_cut_link_check_shell_gates(%pShell, %pImpl, %buf2, 4:l, %u2)
    %rs4 =l call $mul_cut_link_check_shell_outs(%pShell, %pImpl, %buf2, 4:l, %u2, 1:l)
    %s0 =b ceql %rs0, 1
    %s1 =b ceql %rs1, 1
    %s2 =b ceql %rs2, 1
    %s3 =b ceql %rs3, 1
    %s4 =b ceql %rs4, 1
    %ss0 =b and %s0, %s1
    %ss1 =b and %s2, %s3
    %ss2 =b and %ss0, %ss1
    %shOk =b and %ss2, %s4
    %res =l select %shOk, 1, 0
    ret %res
  }

/-- **Top-Level Exported `MulCutNative` v2 Linkage Checker:**
`mul_cut_link_check(%buf0, %len0, %buf1, %len1, %buf2, %len2) -> l` (`1` iff `MulCutLinkOk`). -/
@[expose] def mulCutLinkCheckFn : Fn :=
  tqbe $mul_cut_link_check(%buf0:l, %len0:l, %buf1:l, %len1:l, %buf2:l, %len2:l) -> l {
    %a0 =l and %len0, 3
    %a1 =l and %len1, 3
    %a2 =l and %len2, 3
    %okA0 =b ceql %a0, 0
    %okA1 =b ceql %a1, 0
    %okA2 =b ceql %a2, 0
    %ge16 =b cugel %len2, 16
    %ge16b0 =b cugel %len0, 16
    %z0 =b and %okA0, %okA1
    %z1 =b and %okA2, %ge16
    %z2 =b and %z0, %z1
    %initOk =b and %z2, %ge16b0
    jnz %initOk, {
      %subLen =l call $mul_cut_read_u32(%buf0, 0:l)
      %sa0 =l and %subLen, 3
      %sa0Ok =b ceql %sa0, 0
      %pSub =l add %buf0, 4
      %off1 =l add 4, %subLen
      %off1p4 =l add %off1, 4
      %b1Ok =b culel %off1p4, %len0
      %f0Ok =b and %sa0Ok, %b1Ok
      jnz %f0Ok, {
        %w1 =l lshr %off1, 2
        %shellLen =l call $mul_cut_read_u32(%buf0, %w1)
        %sa1 =l and %shellLen, 3
        %sa1Ok =b ceql %sa1, 0
        %pShell =l add %buf0, %off1p4
        %off2 =l add %off1p4, %shellLen
        %off2p4 =l add %off2, 4
        %b2Ok =b culel %off2p4, %len0
        %f1Ok =b and %sa1Ok, %b2Ok
        jnz %f1Ok, {
          %w2 =l lshr %off2, 2
          %goldLen =l call $mul_cut_read_u32(%buf0, %w2)
          %sa2 =l and %goldLen, 3
          %sa2Ok =b ceql %sa2, 0
          %pGold =l add %buf0, %off2p4
          %off3 =l add %off2p4, %goldLen
          %off3p4 =l add %off3, 4
          %b3Ok =b culel %off3p4, %len0
          %f2Ok =b and %sa2Ok, %b3Ok
          jnz %f2Ok, {
            %w3 =l lshr %off3, 2
            %implLen =l call $mul_cut_read_u32(%buf0, %w3)
            %sa3 =l and %implLen, 3
            %sa3Ok =b ceql %sa3, 0
            %pImpl =l add %buf0, %off3p4
            %end0 =l add %off3p4, %implLen
            %endOk =b ceql %end0, %len0
            %f3Ok =b and %sa3Ok, %endOk
            jnz %f3Ok, {
              %rc0 =l call $mul_cut_link_check_cec2(%pSub, %subLen)
              %rc1 =l call $mul_cut_link_check_cec2(%pShell, %shellLen)
              %rc2 =l call $mul_cut_link_check_cut_hdr(%pGold, %goldLen)
              %rc3 =l call $mul_cut_link_check_cut_hdr(%pImpl, %implLen)
              %k0 =b ceql %rc0, 1
              %k1 =b ceql %rc1, 1
              %k2 =b ceql %rc2, 1
              %k3 =b ceql %rc3, 1
              %kk0 =b and %k0, %k1
              %kk1 =b and %k2, %k3
              %hdrsOk =b and %kk0, %kk1
              jnz %hdrsOk, {
                %witWords =l lshr %len2, 2
                %rd =l call $mul_cut_link_check_dims(%pSub, %pShell, %pGold, %pImpl,
                  %buf2, %witWords)
                %dimsOk =b ceql %rd, 1
                jnz %dimsOk, {
                  %subNG =l call $mul_cut_read_u32(%pSub, 3:l)
                  %subNO =l call $mul_cut_read_u32(%pSub, 4:l)
                  %rt =l call $mul_cut_link_check_tgt_part(%pSub, %pGold, %pImpl, %subNG, %subNO)
                  %tgtOk =b ceql %rt, 1
                  jnz %tgtOk, {
                    %gNPi =l call $mul_cut_read_u32(%pGold, 0:l)
                    %gNCut =l call $mul_cut_read_u32(%pGold, 1:l)
                    %gNSh =l call $mul_cut_read_u32(%pGold, 5:l)
                    %iNSh =l call $mul_cut_read_u32(%pImpl, 5:l)
                    %shNPi =l call $mul_cut_read_u32(%pShell, 2:l)
                    %nLanes =l call $mul_cut_read_u32(%buf2, 2:l)
                    %nShellPi =l add %gNPi, %gNCut
                    %rs =l call $mul_cut_link_check_shell_part(%pShell, %pGold, %pImpl,
                      %buf2, %nShellPi, %shNPi)
                    %shOk =b ceql %rs, 1
                    jnz %shOk, {
                      %u0 =l add 4, %nShellPi
                      %u1 =l add %u0, %shNPi
                      %u2 =l add %u1, %gNSh
                      %offCut2 =l add %u2, %iNSh
                      %offSl =l add %offCut2, %gNCut
                      %rcov =l call $mul_cut_link_check_cut_cover(%buf2, %offCut2, %offSl,
                        %gNCut, %nLanes)
                      %covOk =b ceql %rcov, 1
                      jnz %covOk, {
                        %rall =l call $mul_cut_link_check_all_lanes(%buf1, %len1, %buf2,
                          %witWords, %pGold, %pImpl)
                        ret %rall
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

/-- All `30` QBE functions implementing `mul_cut_link_check`. -/
@[expose] def mulCutLinkFns : List Fn :=
  [ mulCutLinkCheckCec2GatesFn, mulCutLinkCheckCec2OutsFn, mulCutLinkCheckCec2Fn
  , mulCutLinkCheckCutHdrFn, mulCutLinkCheckTgtGatesFn, mulCutLinkCheckTgtOutsFn
  , mulCutLinkCheckShellPiMapFn, mulCutLinkCecGateMatchFn, mulCutLinkMapShellLitFn
  , mulCutLinkCheckShellGatesFn, mulCutLinkCheckShellOutsFn
  , mulCutLinkCheckBvpVarsFn, mulCutLinkCheckBvpCoreFn, mulCutLinkCheckBvpChainsFn
  , mulCutLinkCheckBvpTailFn, mulCutLinkCheckBvpWfFn, mulCutLinkBvpGateMatchFn
  , mulCutLinkCheckBvpVarBoundsFn, mulCutLinkCheckBvpPiMapFn, mulCutLinkMapBvpLitFn
  , mulCutLinkCheckLaneGatesFn, mulCutLinkCheckLaneOutsFn, mulCutLinkCheckOneLaneFn
  , mulCutLinkCheckSlicesFn, mulCutLinkCheckCutCoverFn, mulCutLinkCheckAllLanesFn
  , mulCutLinkCheckDimsFn, mulCutLinkCheckTgtPartFn, mulCutLinkCheckShellPartFn
  , mulCutLinkCheckFn ]

theorem mulCutLinkCheckCec2Gates_wf : Fn.Wf mulCutLinkCheckCec2GatesFn := by t_wf_reify
theorem mulCutLinkCheckCec2Outs_wf : Fn.Wf mulCutLinkCheckCec2OutsFn := by t_wf_reify
theorem mulCutLinkCheckCec2_wf : Fn.Wf mulCutLinkCheckCec2Fn := by t_wf_reify
theorem mulCutLinkCheckCutHdr_wf : Fn.Wf mulCutLinkCheckCutHdrFn := by t_wf_reify
theorem mulCutLinkCheckTgtGates_wf : Fn.Wf mulCutLinkCheckTgtGatesFn := by t_wf_reify
theorem mulCutLinkCheckTgtOuts_wf : Fn.Wf mulCutLinkCheckTgtOutsFn := by t_wf_reify
theorem mulCutLinkCheckShellPiMap_wf : Fn.Wf mulCutLinkCheckShellPiMapFn := by t_wf_reify
theorem mulCutLinkCecGateMatch_wf : Fn.Wf mulCutLinkCecGateMatchFn := by t_wf_reify
theorem mulCutLinkMapShellLit_wf : Fn.Wf mulCutLinkMapShellLitFn := by t_wf_reify
theorem mulCutLinkCheckShellGates_wf : Fn.Wf mulCutLinkCheckShellGatesFn := by t_wf_reify
theorem mulCutLinkCheckShellOuts_wf : Fn.Wf mulCutLinkCheckShellOutsFn := by t_wf_reify
theorem mulCutLinkCheckBvpVars_wf : Fn.Wf mulCutLinkCheckBvpVarsFn := by t_wf_reify
theorem mulCutLinkCheckBvpCore_wf : Fn.Wf mulCutLinkCheckBvpCoreFn := by t_wf_reify
theorem mulCutLinkCheckBvpChains_wf : Fn.Wf mulCutLinkCheckBvpChainsFn := by t_wf_reify
theorem mulCutLinkCheckBvpTail_wf : Fn.Wf mulCutLinkCheckBvpTailFn := by t_wf_reify
theorem mulCutLinkCheckBvpWf_wf : Fn.Wf mulCutLinkCheckBvpWfFn := by t_wf_reify
theorem mulCutLinkBvpGateMatch_wf : Fn.Wf mulCutLinkBvpGateMatchFn := by t_wf_reify
theorem mulCutLinkCheckBvpVarBounds_wf : Fn.Wf mulCutLinkCheckBvpVarBoundsFn := by t_wf_reify
theorem mulCutLinkCheckBvpPiMap_wf : Fn.Wf mulCutLinkCheckBvpPiMapFn := by t_wf_reify
theorem mulCutLinkMapBvpLit_wf : Fn.Wf mulCutLinkMapBvpLitFn := by t_wf_reify
theorem mulCutLinkCheckLaneGates_wf : Fn.Wf mulCutLinkCheckLaneGatesFn := by t_wf_reify
theorem mulCutLinkCheckLaneOuts_wf : Fn.Wf mulCutLinkCheckLaneOutsFn := by t_wf_reify
theorem mulCutLinkCheckOneLane_wf : Fn.Wf mulCutLinkCheckOneLaneFn := by t_wf_reify
theorem mulCutLinkCheckSlices_wf : Fn.Wf mulCutLinkCheckSlicesFn := by t_wf_reify
theorem mulCutLinkCheckCutCover_wf : Fn.Wf mulCutLinkCheckCutCoverFn := by t_wf_reify
theorem mulCutLinkCheckAllLanes_wf : Fn.Wf mulCutLinkCheckAllLanesFn := by t_wf_reify
theorem mulCutLinkCheckDims_wf : Fn.Wf mulCutLinkCheckDimsFn := by t_wf_reify
theorem mulCutLinkCheckTgtPart_wf : Fn.Wf mulCutLinkCheckTgtPartFn := by t_wf_reify
theorem mulCutLinkCheckShellPart_wf : Fn.Wf mulCutLinkCheckShellPartFn := by t_wf_reify
theorem mulCutLinkCheck_wf : Fn.Wf mulCutLinkCheckFn := by t_wf_reify

end LeanQbe.T.Examples.Cec.MulCutNative

end
