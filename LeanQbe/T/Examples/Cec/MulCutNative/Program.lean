/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Notation
public import LeanQbe.T.Module
public import LeanQbe.T.Examples.Cec.MulCutNative.Spec
import LeanQbe.T.FlatLemmas
import LeanQbe.T.WfLemmas

@[expose] public section

/-!
# Verified Read-Only QBE-IR AIG Cut/Substitution Checker
  (`LeanQbe.T.Examples.Cec.MulCutNative.Program`)

Pure read-only, register-passed (`≤ 6` arguments per function, `0` scratch buffers, `0` memory
writes) QBE-IR implementation of `Spec.checkAigCutSubst`, factored into `9` small functions:

1. `mul_cut_read_u32(%buf, %idx) -> l`: little-endian `u32` load at `buf + 4 * idx` zero-extended.
2. `mul_cut_map_lane(%buf, %offLaneMap, %nPi, %lit) -> l`: implements `Spec.mapLaneLit`.
3. `mul_cut_map_shell(%buf, %offLaneOuts, %offShellMap, %nPi, %nCut, %lit) -> l`:
   implements `Spec.mapShellLit`.
4. `mul_cut_gate_match(%buf, %nPi, %nTgt, %ma, %mb, %tl) -> l`: implements `Spec.gateMatch`.
5. `mul_cut_pass_tgt(%buf, %nPi, %nTgt) -> l`: Pass 0 (`tgt.Wf`).
6. `mul_cut_pass_cut(%buf, %offLaneOuts, %nCut, %laneLim) -> l`: Pass 1 (`laneOuts` bounds).
7. `mul_cut_pass_lane(%buf, %offLane, %offLaneMap, %nPi, %nTgt, %nLane) -> l`: Pass 2 (`lanes`).
8. `mul_cut_pass_shell(%buf, %offLaneOuts, %offShell, %offShellMap, %nPi, %nCut) -> l`: Pass 3.
9. `mul_cut_pass_out(%buf, %offTgtOuts, %offLaneOuts, %offShellOuts, %offShellMap, %nPi) -> l`:
   Pass 4 (`shellOuts` bounds + `mapShellLit == tgtOuts`).
10. `mul_cut_check(%buf, %len) -> l`: header + length guard dispatching Passes 0–4.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.MulCutNative

open LeanQbe.T

/-- Load little-endian `u32` at word index `%idx` (`buf + 4 * idx`), zero-extended to `i64`. -/
def mulCutReadU32Fn : Fn := tqbe $mul_cut_read_u32(%buf:l, %idx:l) -> l {
  %off =l shl %idx, 2
  %p =l add %buf, %off
  %w =w load %p
  %v =l zext %w
  ret %v
}

/-- Map a lane AIG literal `%lit` into its witness target literal in `tgt`. -/
def mulCutMapLaneFn : Fn := tqbe $mul_cut_map_lane(%buf:l, %offLaneMap:l, %nPi:l, %lit:l) -> l {
  %v =l lshr %lit, 1
  %isPi =b culel %v, %nPi
  jnz %isPi, { ret %lit }, {
    %t0 =l sub %v, %nPi
    %gi =l sub %t0, 1
    %widx =l add %offLaneMap, %gi
    %mapped =l call $mul_cut_read_u32(%buf, %widx)
    %neg =l and %lit, 1
    %res =l xor %mapped, %neg
    ret %res
  }
}

/-- Map a shell AIG literal `%lit` into its witness target literal in `tgt`, substituting
cut-point PIs `nPi + 1 .. nPi + nCut` via `mul_cut_map_lane` on `laneOuts`. -/
def mulCutMapShellFn : Fn :=
  tqbe $mul_cut_map_shell(%buf:l, %offLaneOuts:l, %offShellMap:l, %nPi:l, %nCut:l, %lit:l) -> l {
    %v =l lshr %lit, 1
    %isPi =b culel %v, %nPi
    jnz %isPi, { ret %lit }, {
      %piCut =l add %nPi, %nCut
      %isCut =b culel %v, %piCut
      jnz %isCut, {
        %t0 =l sub %v, %nPi
        %ci =l sub %t0, 1
        %loIdx =l add %offLaneOuts, %ci
        %laneLit =l call $mul_cut_read_u32(%buf, %loIdx)
        %offLaneMap =l add %offLaneOuts, %nCut
        %mapped =l call $mul_cut_map_lane(%buf, %offLaneMap, %nPi, %laneLit)
        %neg =l and %lit, 1
        %res =l xor %mapped, %neg
        ret %res
      }, {
        %t1 =l sub %v, %piCut
        %gi =l sub %t1, 1
        %smIdx =l add %offShellMap, %gi
        %mapped =l call $mul_cut_read_u32(%buf, %smIdx)
        %neg =l and %lit, 1
        %res =l xor %mapped, %neg
        ret %res
      }
    }
  }

/-- Check `Spec.gateMatch tgt nPi ma mb tl` against `tgtAnds` starting at word offset `6`. -/
def mulCutGateMatchFn : Fn :=
  tqbe $mul_cut_gate_match(%buf:l, %nPi:l, %nTgt:l, %ma:l, %mb:l, %tl:l) -> l {
    %ma0 =b ceql %ma, 0
    %mb0 =b ceql %mb, 0
    %any0 =b or %ma0, %mb0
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
            %isNeg =b cnel %tlOdd, 0
            jnz %isNeg, { ret 0 }, {
              %tv =l lshr %tl, 1
              %gtPi =b cugtl %tv, %nPi
              jnz %gtPi, {
                %t0 =l sub %tv, %nPi
                %ti =l sub %t0, 1
                %inBnd =b cultl %ti, %nTgt
                jnz %inBnd, {
                  %ti2 =l shl %ti, 1
                  %idxA =l add 6, %ti2
                  %idxB =l add %idxA, 1
                  %ta =l call $mul_cut_read_u32(%buf, %idxA)
                  %tb =l call $mul_cut_read_u32(%buf, %idxB)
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
      }
    }
  }

/-- Pass 0: check `tgt.Wf` over `0 ≤ ti < nTgt`. -/
def mulCutPassTgtFn : Fn := tqbe $mul_cut_pass_tgt(%buf:l, %nPi:l, %nTgt:l) -> l {
  %lim0 =l add %nPi, 1
  loop @lpTgt(%ti:l = 0) {
    %done =b cugel %ti, %nTgt
    jnz %done, { ret 1 }, {
      %ti2 =l shl %ti, 1
      %ia =l add 6, %ti2
      %ib =l add %ia, 1
      %ta =l call $mul_cut_read_u32(%buf, %ia)
      %tb =l call $mul_cut_read_u32(%buf, %ib)
      %va =l lshr %ta, 1
      %vb =l lshr %tb, 1
      %lim =l add %lim0, %ti
      %oka =b cultl %va, %lim
      %okb =b cultl %vb, %lim
      %ok =b and %oka, %okb
      jnz %ok, {
        %ti1 =l add %ti, 1
        continue @lpTgt(%ti1)
      }, { ret 0 }
    }
  }
}

/-- Pass 1: check `laneOuts[c]` literal bounds (`< nPi + 1 + nLane`) over `0 ≤ c < nCut`. -/
def mulCutPassCutFn : Fn :=
  tqbe $mul_cut_pass_cut(%buf:l, %offLaneOuts:l, %nCut:l, %laneLim:l) -> l {
    loop @lpCut(%c:l = 0) {
      %done =b cugel %c, %nCut
      jnz %done, { ret 1 }, {
        %ci =l add %offLaneOuts, %c
        %cl =l call $mul_cut_read_u32(%buf, %ci)
        %cv =l lshr %cl, 1
        %ok =b cultl %cv, %laneLim
        jnz %ok, {
          %c1 =l add %c, 1
          continue @lpCut(%c1)
        }, { ret 0 }
      }
    }
  }

/-- Pass 2: check `lanes` WF + `gateMatch` over `0 ≤ i < nLane`. -/
def mulCutPassLaneFn : Fn :=
  tqbe $mul_cut_pass_lane(%buf:l, %offLane:l, %offLaneMap:l, %nPi:l, %nTgt:l, %nLane:l) -> l {
    %lim0 =l add %nPi, 1
    loop @lpLane(%i:l = 0) {
      %done =b cugel %i, %nLane
      jnz %done, { ret 1 }, {
        %i2 =l shl %i, 1
        %ia =l add %offLane, %i2
        %ib =l add %ia, 1
        %la =l call $mul_cut_read_u32(%buf, %ia)
        %lb =l call $mul_cut_read_u32(%buf, %ib)
        %va =l lshr %la, 1
        %vb =l lshr %lb, 1
        %lim =l add %lim0, %i
        %oka =b cultl %va, %lim
        %okb =b cultl %vb, %lim
        %okab =b and %oka, %okb
        jnz %okab, {
          %ma =l call $mul_cut_map_lane(%buf, %offLaneMap, %nPi, %la)
          %mb =l call $mul_cut_map_lane(%buf, %offLaneMap, %nPi, %lb)
          %mi =l add %offLaneMap, %i
          %tl =l call $mul_cut_read_u32(%buf, %mi)
          %gm =l call $mul_cut_gate_match(%buf, %nPi, %nTgt, %ma, %mb, %tl)
          %gmOk =b ceql %gm, 1
          jnz %gmOk, {
            %i1 =l add %i, 1
            continue @lpLane(%i1)
          }, { ret 0 }
        }, { ret 0 }
      }
    }
  }

/-- Pass 3: check `shell` WF + `gateMatch` over `0 ≤ j < nShell` (reading `nTgt`/`nShell` from
header words `3` and `5`). -/
def mulCutPassShellFn : Fn :=
  tqbe $mul_cut_pass_shell(%buf:l, %offLaneOuts:l, %offShell:l, %offShellMap:l, %nPi:l,
      %nCut:l) -> l {
    %nTgt =l call $mul_cut_read_u32(%buf, 3:l)
    %nShell =l call $mul_cut_read_u32(%buf, 5:l)
    %piCut =l add %nPi, %nCut
    %lim0 =l add %piCut, 1
    loop @lpShell(%j:l = 0) {
      %done =b cugel %j, %nShell
      jnz %done, { ret 1 }, {
        %j2 =l shl %j, 1
        %ia =l add %offShell, %j2
        %ib =l add %ia, 1
        %la =l call $mul_cut_read_u32(%buf, %ia)
        %lb =l call $mul_cut_read_u32(%buf, %ib)
        %va =l lshr %la, 1
        %vb =l lshr %lb, 1
        %lim =l add %lim0, %j
        %oka =b cultl %va, %lim
        %okb =b cultl %vb, %lim
        %okab =b and %oka, %okb
        jnz %okab, {
          %ma =l call $mul_cut_map_shell(%buf, %offLaneOuts, %offShellMap, %nPi, %nCut, %la)
          %mb =l call $mul_cut_map_shell(%buf, %offLaneOuts, %offShellMap, %nPi, %nCut, %lb)
          %mi =l add %offShellMap, %j
          %tl =l call $mul_cut_read_u32(%buf, %mi)
          %gm =l call $mul_cut_gate_match(%buf, %nPi, %nTgt, %ma, %mb, %tl)
          %gmOk =b ceql %gm, 1
          jnz %gmOk, {
            %j1 =l add %j, 1
            continue @lpShell(%j1)
          }, { ret 0 }
        }, { ret 0 }
      }
    }
  }

/-- Pass 4: check `shellOuts` bounds and `mapShellLit == tgtOuts` over `0 ≤ o < nOut` (reading
`nCut`/`nOut`/`nShell` from header words `1`, `2`, `5`). -/
def mulCutPassOutFn : Fn :=
  tqbe $mul_cut_pass_out(%buf:l, %offTgtOuts:l, %offLaneOuts:l, %offShellOuts:l, %offShellMap:l,
      %nPi:l) -> l {
    %nCut =l call $mul_cut_read_u32(%buf, 1:l)
    %nOut =l call $mul_cut_read_u32(%buf, 2:l)
    %nShell =l call $mul_cut_read_u32(%buf, 5:l)
    %piCut =l add %nPi, %nCut
    %lim0 =l add %piCut, 1
    %shellLim =l add %lim0, %nShell
    loop @lpOut(%o:l = 0) {
      %done =b cugel %o, %nOut
      jnz %done, { ret 1 }, {
        %si =l add %offShellOuts, %o
        %sl =l call $mul_cut_read_u32(%buf, %si)
        %sv =l lshr %sl, 1
        %oks =b cultl %sv, %shellLim
        jnz %oks, {
          %ms =l call $mul_cut_map_shell(%buf, %offLaneOuts, %offShellMap, %nPi, %nCut, %sl)
          %ti =l add %offTgtOuts, %o
          %tl =l call $mul_cut_read_u32(%buf, %ti)
          %eqo =b ceql %ms, %tl
          jnz %eqo, {
            %o1 =l add %o, 1
            continue @lpOut(%o1)
          }, { ret 0 }
        }, { ret 0 }
      }
    }
  }

/-- Top-level read-only AIG cut/substitution checker (`1` = certified valid, `0` = rejected). -/
def mulCutCheckFn : Fn := tqbe $mul_cut_check(%buf:l, %len:l) -> l {
  %short =b cultl %len, 24
  jnz %short, { ret 0 }, {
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
    %b01 =b and %b0, %b1
    %b23 =b and %b2, %b3
    %b45 =b and %b4, %b5
    %b0123 =b and %b01, %b23
    %bAll =b and %b0123, %b45
    jnz %bAll, {
      %nTgt2 =l shl %nTgt, 1
      %offTgtOuts =l add 6, %nTgt2
      %offLane =l add %offTgtOuts, %nOut
      %nLane2 =l shl %nLane, 1
      %offLaneOuts =l add %offLane, %nLane2
      %offLaneMap =l add %offLaneOuts, %nCut
      %offShell =l add %offLaneMap, %nLane
      %nShell2 =l shl %nShell, 1
      %offShellOuts =l add %offShell, %nShell2
      %offShellMap =l add %offShellOuts, %nOut
      %totWords =l add %offShellMap, %nShell
      %wantLen =l shl %totWords, 2
      %lenOk =b ceql %len, %wantLen
      jnz %lenOk, {
        %r0 =l call $mul_cut_pass_tgt(%buf, %nPi, %nTgt)
        %ok0 =b ceql %r0, 1
        jnz %ok0, {
          %laneLim0 =l add %nPi, 1
          %laneLim =l add %laneLim0, %nLane
          %r1 =l call $mul_cut_pass_cut(%buf, %offLaneOuts, %nCut, %laneLim)
          %ok1 =b ceql %r1, 1
          jnz %ok1, {
            %r2 =l call $mul_cut_pass_lane(%buf, %offLane, %offLaneMap, %nPi, %nTgt, %nLane)
            %ok2 =b ceql %r2, 1
            jnz %ok2, {
              %r3 =l call $mul_cut_pass_shell(%buf, %offLaneOuts, %offShell, %offShellMap,
                %nPi, %nCut)
              %ok3 =b ceql %r3, 1
              jnz %ok3, {
                %r4 =l call $mul_cut_pass_out(%buf, %offTgtOuts, %offLaneOuts, %offShellOuts,
                  %offShellMap, %nPi)
                ret %r4
              }, { ret 0 }
            }, { ret 0 }
          }, { ret 0 }
        }, { ret 0 }
      }, { ret 0 }
    }, { ret 0 }
  }
}

/-- Complete 10-function QBE module for AIG cut/substitution checking. -/
def mulCutMod : Module :=
  ⟨[ mulCutReadU32Fn, mulCutMapLaneFn, mulCutMapShellFn, mulCutGateMatchFn
   , mulCutPassTgtFn, mulCutPassCutFn, mulCutPassLaneFn, mulCutPassShellFn
   , mulCutPassOutFn, mulCutCheckFn ], [], []⟩

theorem mulCutReadU32_wf : Fn.Wf mulCutReadU32Fn := by t_wf_reify
theorem mulCutMapLane_wf : Fn.Wf mulCutMapLaneFn := by t_wf_reify
theorem mulCutMapShell_wf : Fn.Wf mulCutMapShellFn := by t_wf_reify
theorem mulCutGateMatch_wf : Fn.Wf mulCutGateMatchFn := by t_wf_reify
theorem mulCutPassTgt_wf : Fn.Wf mulCutPassTgtFn := by t_wf_reify
theorem mulCutPassCut_wf : Fn.Wf mulCutPassCutFn := by t_wf_reify
theorem mulCutPassLane_wf : Fn.Wf mulCutPassLaneFn := by t_wf_reify
theorem mulCutPassShell_wf : Fn.Wf mulCutPassShellFn := by t_wf_reify
theorem mulCutPassOut_wf : Fn.Wf mulCutPassOutFn := by t_wf_reify
theorem mulCutCheck_wf : Fn.Wf mulCutCheckFn := by t_wf_reify

theorem mulCutMod_acyclic : mulCutMod.checkAcyclic = true := by t_kernel_rfl

end LeanQbe.T.Examples.Cec.MulCutNative

end
