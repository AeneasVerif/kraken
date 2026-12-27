/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio.DriverHelpers
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio.SharedSubs
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio.FusedAddSub
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio.FusedMul
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio.FusedSqr
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio.SplitMul
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio.SafeGcdSubs
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio.SafeGcdSubs2
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio.StepEngine

/-!
# Core 0 Full-Program `CoreIoExec` Driver (`X25519_4Bio.Core0Driver`)

Proves the complete instruction-by-instruction `CoreIoExec 0` trace of `x25519_4core_c0` from
any reset state (`pc = 0x0000`) through `_start`, `main` init (`k`/`u` ingest, clamp, broadcast),
all 255 Montgomery ladder rounds, final `cswap(x2, x3)`, `z2` freeze & broadcast, all 20 SafeGCD
`divsteps_n` rounds, `dFinal` freeze/cneg, final `x2f * dInv` freeze, `out[0..7] -> FIFO2`,
cycle-count `-> FIFO3` (`.fifoPushAny 3`), and hardware halt at `0x0f0a` (`.word 0x00000000`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
  (readWords imemAgreeOutside imemAgreeOutside_writeWord readWords_eq_of_agreeOutside
   getSReg setSReg)

@[expose] public section

/-! ## 1. Core 0 Exact IO Trace Definitions & Secret-Independent PC Projection -/

def c0X3WaitMask (iter : Nat) : BitVec 32 := if iter % 2 = 0 then 8#32 else 16#32
def c0CswapDoneMask (iter : Nat) : BitVec 24 := if iter % 2 = 0 then 128#24 else 256#24
def c0BarWaitMask (iter : Nat) : BitVec 32 := if iter % 2 = 0 then 2#32 else 4#32

def c0InitTr (k u : List (BitVec 32)) : List (BitVec 32 × BioIoOp) :=
  let k' := clampK4 k
  let u' := clearU4 u
  let s0 : List (BitVec 32 × BioIoOp) :=
    [(0x0000#32, .pure), (0x0004#32, .pure),
     (0x0c90#32, .pure), (0x0c94#32, .pure), (0x0c96#32, .pure), (0x0c98#32, .pure)]
  let s1 : List (BitVec 32 × BioIoOp) :=
    (List.zipWith (fun kw uw =>
      [(0x0c9a#32, .fifoPop 0 kw), (0x0c9c#32, .pure),
       (0x0c9e#32, .fifoPop 1 uw), (0x0ca0#32, .pure),
       (0x0ca2#32, .pure), (0x0ca4#32, .pure), (0x0ca6#32, .pure), (0x0ca8#32, .pure)]) k u).flatten
  let s2 : List (BitVec 32 × BioIoOp) :=
    [(0x0caa#32, .pure), (0x0cac#32, .evSet 1#24), (0x0cae#32, .readClk), (0x0cb0#32, .pure),
     (0x0cb2#32, .pure), (0x0cb4#32, .pure), (0x0cb6#32, .pure), (0x0cb8#32, .pure),
     (0x0cba#32, .pure), (0x0cbc#32, .pure), (0x0cbe#32, .pure), (0x0cc0#32, .pure),
     (0x0cc2#32, .pure), (0x0cc4#32, .pure), (0x0cc6#32, .pure), (0x0cc8#32, .pure),
     (0x0cca#32, .pure), (0x0ccc#32, .pure), (0x0cce#32, .pure), (0x0cd0#32, .pure)]
  let s3 : List (BitVec 32 × BioIoOp) :=
    (u'.map fun w =>
      [(0x0cd2#32, .pure), (0x0cd4#32, .fifoPush 2 w), (0x0cd6#32, .fifoPush 3 w),
       (0x0cd8#32, .pure), (0x0cda#32, .pure), (0x0cdc#32, .pure)]).flatten
  let s4 : List (BitVec 32 × BioIoOp) := [(0x0cde#32, .pure)]
  let s5 : List (BitVec 32 × BioIoOp) :=
    (k'.map fun w =>
      [(0x0ce0#32, .pure), (0x0ce2#32, .fifoPush 1 w),
       (0x0ce4#32, .pure), (0x0ce6#32, .pure), (0x0ce8#32, .pure)]).flatten
  let s6 : List (BitVec 32 × BioIoOp) :=
    [(0x0cea#32, .pure), (0x0cec#32, .pure), (0x0cee#32, .pure)]
  let s7 : List (BitVec 32 × BioIoOp) :=
    (List.replicate 8 [(0x0cf0#32, .pure), (0x0cf4#32, .pure),
      (0x0cf6#32, .pure), (0x0cf8#32, .pure)]).flatten
  let s8 : List (BitVec 32 × BioIoOp) :=
    [(0x0cfa#32, .pure), (0x0cfc#32, .pure), (0x0cfe#32, .pure), (0x0d00#32, .pure),
     (0x0d04#32, .pure), (0x0d08#32, .pure), (0x0d0a#32, .pure), (0x0d0c#32, .pure),
     (0x0d0e#32, .pure), (0x0d10#32, .pure), (0x0d12#32, .pure), (0x0d14#32, .pure),
     (0x0d16#32, .pure)]
  s0 ++ s1 ++ s2 ++ s3 ++ s4 ++ s5 ++ s6 ++ s7 ++ s8

def c0PushAaTr (aa : List (BitVec 32)) : List (BitVec 32 × BioIoOp) :=
  [(0x0d6c#32, .pure),
   (0x0d6e#32, .pure), (0x0d70#32, .fifoPush 1 (aa.getD 0 0#32)),
   (0x0d72#32, .pure), (0x0d74#32, .fifoPush 1 (aa.getD 1 0#32)),
   (0x0d76#32, .pure), (0x0d78#32, .fifoPush 1 (aa.getD 2 0#32)),
   (0x0d7a#32, .pure), (0x0d7c#32, .fifoPush 1 (aa.getD 3 0#32)),
   (0x0d7e#32, .pure), (0x0d80#32, .fifoPush 1 (aa.getD 4 0#32)),
   (0x0d82#32, .pure), (0x0d84#32, .fifoPush 1 (aa.getD 5 0#32)),
   (0x0d86#32, .pure), (0x0d88#32, .fifoPush 1 (aa.getD 6 0#32)),
   (0x0d8a#32, .pure), (0x0d8c#32, .fifoPush 1 (aa.getD 7 0#32))]

def c0ScalarShiftTr (iter : Nat) : List (BitVec 32 × BioIoOp) :=
  let s0 : List (BitVec 32 × BioIoOp) :=
    [(0x0da0#32, .pure), (0x0da4#32, .pure), (0x0da8#32, .pure), (0x0dac#32, .pure),
     (0x0db0#32, .pure), (0x0db2#32, .pure), (0x0db4#32, .pure), (0x0db8#32, .pure),
     (0x0dba#32, .pure), (0x0dbc#32, .pure)]
  let s1 : List (BitVec 32 × BioIoOp) :=
    if iter % 32 > 0 then
      [(0x0dd8#32, .pure), (0x0ddc#32, .pure), (0x0de0#32, .pure), (0x0de2#32, .pure),
       (0x0de4#32, .pure), (0x0de8#32, .pure), (0x0dec#32, .pure), (0x0dee#32, .pure)]
    else if iter > 0 then
      [(0x0dc0#32, .pure), (0x0dc2#32, .pure), (0x0dc4#32, .pure), (0x0dc8#32, .pure),
       (0x0dca#32, .pure), (0x0dcc#32, .pure), (0x0dce#32, .pure), (0x0dd0#32, .pure),
       (0x0dd2#32, .pure), (0x0dd4#32, .pure), (0x0dd6#32, .pure),
       (0x0dd8#32, .pure), (0x0ddc#32, .pure), (0x0de0#32, .pure), (0x0de2#32, .pure),
       (0x0de4#32, .pure), (0x0de8#32, .pure), (0x0dec#32, .pure), (0x0dee#32, .pure)]
    else
      [(0x0dc0#32, .pure), (0x0dc2#32, .pure), (0x0dc4#32, .pure)]
  let s2 : List (BitVec 32 × BioIoOp) :=
    [(0x0df0#32, .evWait (c0BarWaitMask iter)), (0x0df4#32, .pure)]
  s0 ++ s1 ++ s2

def c0RoundTr (iter : Nat) (st : Ladder4State) (rd : Ladder4Round) :
    List (BitVec 32 × BioIoOp) :=
  let s0 : List (BitVec 32 × BioIoOp) :=
    [(0x0d18#32, .pure), (0x0d1a#32, .fifoPush 2 rd.mask),
     (0x0d1c#32, .pure), (0x0d1e#32, .pure)]
  let s1 : List (BitVec 32 × BioIoOp) :=
    [(0x0d5e#32, .pure), (0x0d60#32, .pure), (0x0d64#32, .evSet (c0CswapDoneMask iter)),
     (0x0d66#32, .pure), (0x0d68#32, .pure)]
  let s2 : List (BitVec 32 × BioIoOp) :=
    [(0x0d8e#32, .pure), (0x0d90#32, .pure), (0x0d94#32, .pure)]
  let s3 : List (BitVec 32 × BioIoOp) := [(0x0d98#32, .pure), (0x0d9c#32, .pure)]
  s0 ++ cswap2xTr 0x0d20 2 0 st.x2 st.x3 ++ s1 ++
  c0FeAddX16HeadTr rd.x2s rd.z2s rd.A (c0X3WaitMask iter) ++
  feSqr012Tr 0 ++ c0PushAaTr rd.AA ++ s2 ++ c0FeMulTr rd.BB ++ s3 ++
  mul3RowsTr 0x0328 0 3 (rd.tSq.getD 5 0#32) (rd.tSq.getD 6 0#32) (rd.tSq.getD 7 0#32) rd.rHi ++
  c0ScalarShiftTr iter

def c0LadderLoopTr (k' u' : List (BitVec 32)) :
    Nat → Ladder4State → List (BitVec 32 × BioIoOp)
  | 0, _ => []
  | n + 1, st =>
    let rd := ladder4Round u' (scalarBitMask k' n) st
    c0RoundTr n st rd ++ c0LadderLoopTr k' u' n rd.next

def c0FinAndFreezeTr (x2 x3 z2f z2fr : List (BitVec 32)) : List (BitVec 32 × BioIoOp) :=
  let s0 : List (BitVec 32 × BioIoOp) :=
    [(0x0df8#32, .pure), (0x0dfa#32, .pure), (0x0dfc#32, .pure)]
  let s1 : List (BitVec 32 × BioIoOp) :=
    (List.zipWith (fun w2 w3 =>
      [(0x0dfe#32, .pure), (0x0e00#32, .fifoPush 2 w2), (0x0e02#32, .fifoPop 0 w3),
       (0x0e04#32, .pure), (0x0e06#32, .pure), (0x0e08#32, .pure), (0x0e0a#32, .pure),
       (0x0e0c#32, .pure), (0x0e0e#32, .pure), (0x0e10#32, .pure)]) x2 x3).flatten
  let s2 : List (BitVec 32 × BioIoOp) :=
    [(0x0e12#32, .pure), (0x0e14#32, .pure), (0x0e18#32, .evClr 128#24),
     (0x0e1a#32, .pure), (0x0e1c#32, .evSet 1024#24),
     (0x0e1e#32, .pure), (0x0e20#32, .pure)]
  let s3 : List (BitVec 32 × BioIoOp) :=
    (z2f.map fun w =>
      [(0x0e22#32, .fifoPop 0 w), (0x0e24#32, .pure), (0x0e26#32, .pure),
       (0x0e28#32, .pure), (0x0e2a#32, .pure)]).flatten
  let s4 : List (BitVec 32 × BioIoOp) := [(0x0e2c#32, .pure), (0x0e2e#32, .pure)]
  let s5 : List (BitVec 32 × BioIoOp) := [(0x0e30#32, .pure), (0x0e32#32, .pure)]
  let s6 : List (BitVec 32 × BioIoOp) :=
    (z2fr.map fun w =>
      [(0x0e34#32, .pure), (0x0e36#32, .fifoPush 1 w), (0x0e38#32, .pure),
       (0x0e3a#32, .pure), (0x0e3c#32, .pure)]).flatten
  let s7 : List (BitVec 32 × BioIoOp) :=
    [(0x0e3e#32, .pure), (0x0e40#32, .pure), (0x0e42#32, .pure),
     (0x0e44#32, .pure), (0x0e46#32, .pure)]
  s0 ++ s1 ++ s2 ++ s3 ++ s4 ++ c0FeFreezeTr ++ s5 ++ s6 ++ s7

def c0SgRoundTr (rd : Sg4Round) : List (BitVec 32 × BioIoOp) :=
  let s0 : List (BitVec 32 × BioIoOp) :=
    [(0x0e48#32, .pure), (0x0e4a#32, .pure), (0x0e4c#32, .pure),
     (0x0e4e#32, .pure), (0x0e50#32, .pure), (0x0e54#32, .pure)]
  let s1 : List (BitVec 32 × BioIoOp) :=
    [(0x0e56#32, .pure), (0x0e58#32, .pure),
     (0x0e5a#32, .fifoPush 1 rd.u), (0x0e5c#32, .fifoPush 1 rd.v),
     (0x0e5e#32, .fifoPush 2 rd.q), (0x0e60#32, .fifoPush 2 rd.rr),
     (0x0e62#32, .fifoPush 1 rd.q), (0x0e64#32, .fifoPush 1 rd.rr),
     (0x0e66#32, .fifoPush 2 rd.u), (0x0e68#32, .fifoPush 2 rd.v),
     (0x0e6a#32, .fifoPop 0 rd.fNew0),
     (0x0e6c#32, .pure), (0x0e70#32, .pure), (0x0e72#32, .evWait 512#32),
     (0x0e74#32, .evClr 512#24), (0x0e76#32, .fifoPop 3 rd.gNew0),
     (0x0e78#32, .pure), (0x0e7c#32, .evSet 128#24), (0x0e7e#32, .pure)]
  s0 ++ c0DivstepsNTr 3 ++ s1

def c0SgLoopTr (z2fr : List (BitVec 32)) : Nat → List (BitVec 32 × BioIoOp)
  | 0 => []
  | r + 1 =>
    let st := sg4Run z2fr r
    c0SgLoopTr z2fr r ++ c0SgRoundTr (sg4Step r st)

def c0SgLastAndOutTrOf (u19 v19 fSign : BitVec 32)
    (dFinal dInv out : List (BitVec 32)) : List (BitVec 32 × BioIoOp) :=
  let s0 : List (BitVec 32 × BioIoOp) :=
    [(0x0e48#32, .pure), (0x0e4a#32, .pure), (0x0e4c#32, .pure),
     (0x0e4e#32, .pure), (0x0e50#32, .pure), (0x0e52#32, .pure), (0x0e54#32, .pure)]
  let s1 : List (BitVec 32 × BioIoOp) :=
    [(0x0e56#32, .pure), (0x0e58#32, .pure),
     (0x0e80#32, .fifoPush 1 u19), (0x0e82#32, .fifoPush 1 v19),
     (0x0e84#32, .fifoPush 2 u19), (0x0e86#32, .fifoPush 2 v19),
     (0x0e88#32, .fifoPop 0 fSign), (0x0e8a#32, .pure),
     (0x0e8c#32, .pure), (0x0e8e#32, .pure)]
  let s2 : List (BitVec 32 × BioIoOp) :=
    (dFinal.map fun w =>
      [(0x0e90#32, .fifoPop 3 w), (0x0e92#32, .pure), (0x0e94#32, .pure),
       (0x0e96#32, .pure), (0x0e98#32, .pure)]).flatten
  let s3 : List (BitVec 32 × BioIoOp) := [(0x0e9a#32, .pure), (0x0e9c#32, .pure)]
  let s4 : List (BitVec 32 × BioIoOp) := [(0x0e9e#32, .pure)]
  let s5 : List (BitVec 32 × BioIoOp) :=
    [(0x0ea0#32, .pure), (0x0ea2#32, .pure), (0x0ea4#32, .pure),
     (0x0ea6#32, .pure), (0x0ea8#32, .pure), (0x0eaa#32, .pure)]
  let s6 : List (BitVec 32 × BioIoOp) :=
    (List.replicate 8
      [(0x0eac#32, .pure), (0x0eae#32, .pure), (0x0eb0#32, .pure), (0x0eb4#32, .pure),
       (0x0eb8#32, .pure), (0x0ebc#32, .pure), (0x0ec0#32, .pure), (0x0ec4#32, .pure),
       (0x0ec6#32, .pure), (0x0ec8#32, .pure), (0x0eca#32, .pure), (0x0ecc#32, .pure),
       (0x0ece#32, .pure), (0x0ed0#32, .pure), (0x0ed2#32, .pure)]).flatten
  let s7 : List (BitVec 32 × BioIoOp) := [(0x0ed4#32, .pure), (0x0ed6#32, .pure)]
  let s8 : List (BitVec 32 × BioIoOp) :=
    (dInv.map fun w =>
      [(0x0ed8#32, .pure), (0x0eda#32, .fifoPush 0 w), (0x0edc#32, .pure),
       (0x0ede#32, .pure), (0x0ee0#32, .pure)]).flatten
  let s9 : List (BitVec 32 × BioIoOp) :=
    [(0x0ee2#32, .pure), (0x0ee4#32, .pure), (0x0ee6#32, .pure), (0x0ee8#32, .pure)]
  let s10 : List (BitVec 32 × BioIoOp) := [(0x0eec#32, .pure), (0x0eee#32, .pure)]
  let s11 : List (BitVec 32 × BioIoOp) :=
    [(0x0ef0#32, .readClk), (0x0ef2#32, .pure), (0x0ef4#32, .pure),
     (0x0ef6#32, .pure), (0x0ef8#32, .pure), (0x0efa#32, .pure), (0x0efc#32, .pure)]
  let s12 : List (BitVec 32 × BioIoOp) :=
    (out.map fun w =>
      [(0x0efe#32, .pure), (0x0f00#32, .fifoPush 2 w), (0x0f02#32, .pure),
       (0x0f04#32, .pure), (0x0f06#32, .pure)]).flatten
  let s13 : List (BitVec 32 × BioIoOp) := [(0x0f08#32, .fifoPushAny 3), (0x0f0a#32, .halt)]
  s0 ++ c0DivstepsNTr 2 ++ s1 ++ s2 ++ s3 ++ c0FeFreezeTr ++ s4 ++ c0InitPTr ++ s5 ++ s6 ++
  s7 ++ s8 ++ s9 ++ c0FeMulTr dInv ++ s10 ++ c0FeFreezeTr ++ s11 ++ s12 ++ s13

def c0SgLastAndOutTr (k u : List (BitVec 32)) : List (BitVec 32 × BioIoOp) :=
  let k' := clampK4 k
  let u' := clearU4 u
  let z2fr := feFreeze8 (ladder4FinalZ2 k' u')
  let st := sg4Run z2fr 19
  let ds := divstepsN_bv32 2 st.m (st.f.getD 0 0#32) (st.g.getD 0 0#32)
  let sf := sg4Final z2fr
  let dInv := condNeg8 (feFreeze8 sf.2) (sf.1.sshiftRight 31)
  c0SgLastAndOutTrOf ds.2.1 ds.2.2.1 sf.1 sf.2 dInv (protocol4Out k u)

def c0FullTr (k u : List (BitVec 32)) : List (BitVec 32 × BioIoOp) :=
  let k' := clampK4 k
  let u' := clearU4 u
  let st255 := ladder4After255 k' u'
  let z2f := ladder4FinalZ2 k' u'
  let z2fr := feFreeze8 z2f
  c0InitTr k u ++ c0LadderLoopTr k' u' 255 (ladder4Init u') ++
  c0FinAndFreezeTr st255.x2 st255.x3 z2f z2fr ++ c0SgLoopTr z2fr 19 ++ c0SgLastAndOutTr k u

def c0FullPcs : List (BitVec 32) :=
  (c0FullTr (List.replicate 8 0#32) (List.replicate 8 0#32)).map Prod.fst

end

/-! ## 2. Secret-Independent PC Projection -/

private theorem map_fst_c0InitTr {k1 u1 k2 u2 : List (BitVec 32)}
    (hk1 : k1.length = 8) (hu1 : u1.length = 8) (hk2 : k2.length = 8) (hu2 : u2.length = 8) :
    (c0InitTr k1 u1).map Prod.fst = (c0InitTr k2 u2).map Prod.fst := by
  match k1, hk1, u1, hu1, k2, hk2, u2, hu2 with
  | [_, _, _, _, _, _, _, _], _, [_, _, _, _, _, _, _, _], _,
    [_, _, _, _, _, _, _, _], _, [_, _, _, _, _, _, _, _], _ => rfl

private theorem map_fst_c0PushAaTr (a b : List (BitVec 32)) :
    (c0PushAaTr a).map Prod.fst = (c0PushAaTr b).map Prod.fst := rfl

private theorem map_fst_c0RoundTr (iter : Nat) {u' : List (BitVec 32)} (hu : u'.length = 8)
    {kt : BitVec 32} {st : Ladder4State}
    (hx2 : st.x2.length = 8) (hz2 : st.z2.length = 8)
    (hx3 : st.x3.length = 8) (hz3 : st.z3.length = 8) :
    (c0RoundTr iter st (ladder4Round u' kt st)).map Prod.fst =
      (c0RoundTr iter (ladder4Init (List.replicate 8 0#32))
        (ladder4Round (List.replicate 8 0#32) 0#32 (ladder4Init (List.replicate 8 0#32)))).map
        Prod.fst := by
  have hl1 := drv_ladder4Round_lens hu (kt := kt) hx2 hz2 hx3 hz3
  have hl2 := drv_ladder4Round_lens (u' := List.replicate 8 0#32) rfl (kt := 0#32)
    (st := ladder4Init (List.replicate 8 0#32)) rfl rfl rfl rfl
  simp only [c0RoundTr, List.map_append, List.map_cons, List.map_nil,
    cswap2xTr_pcs _ _ _ _ _ hx2 hx3,
    cswap2xTr_pcs _ _ _ _ _ (show (ladder4Init (List.replicate 8 0#32)).x2.length = 8 from rfl)
      (show (ladder4Init (List.replicate 8 0#32)).x3.length = 8 from rfl),
    c0FeAddX16HeadTr_pcs _ _ _ _ hl1.1 hl1.2.1 hl1.2.2.2.2.1,
    c0FeAddX16HeadTr_pcs _ _ _ _ hl2.1 hl2.2.1 hl2.2.2.2.2.1,
    map_fst_c0PushAaTr _ (ladder4Round (List.replicate 8 0#32) 0#32
      (ladder4Init (List.replicate 8 0#32))).AA,
    c0FeMulTr_pcs _ hl1.2.2.2.2.2.2.2.2.2.1,
    c0FeMulTr_pcs _ hl2.2.2.2.2.2.2.2.2.2.1,
    mul3RowsTr_pcs _ _ _ _ _ _ _ hl1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    mul3RowsTr_pcs _ _ _ _ _ _ _ hl2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]

private theorem map_fst_c0LadderLoopTr (n : Nat) :
    ∀ (k1 u1 k2 u2 : List (BitVec 32)), u1.length = 8 → u2.length = 8 →
    ∀ (st1 st2 : Ladder4State),
      st1.x2.length = 8 → st1.z2.length = 8 → st1.x3.length = 8 → st1.z3.length = 8 →
      st2.x2.length = 8 → st2.z2.length = 8 → st2.x3.length = 8 → st2.z3.length = 8 →
      (c0LadderLoopTr k1 u1 n st1).map Prod.fst = (c0LadderLoopTr k2 u2 n st2).map Prod.fst := by
  induction n with
  | zero => intros; rfl
  | succ m ih =>
    intro k1 u1 k2 u2 hu1 hu2 st1 st2 hx21 hz21 hx31 hz31 hx22 hz22 hx32 hz32
    have hl1 := drv_ladder4Round_lens hu1 (kt := scalarBitMask k1 m) hx21 hz21 hx31 hz31
    have hl2 := drv_ladder4Round_lens hu2 (kt := scalarBitMask k2 m) hx22 hz22 hx32 hz32
    simp only [c0LadderLoopTr, List.map_append]
    rw [map_fst_c0RoundTr m hu1 hx21 hz21 hx31 hz31,
      ← map_fst_c0RoundTr m hu2 hx22 hz22 hx32 hz32,
      ih k1 u1 k2 u2 hu1 hu2 _ _
        hl1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hl1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        hl1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hl1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
        hl2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hl2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        hl2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hl2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]

private theorem map_fst_c0FinAndFreezeTr {a2 a3 af afr b2 b3 bf bfr : List (BitVec 32)}
    (ha2 : a2.length = 8) (ha3 : a3.length = 8) (haf : af.length = 8) (hafr : afr.length = 8)
    (hb2 : b2.length = 8) (hb3 : b3.length = 8) (hbf : bf.length = 8) (hbfr : bfr.length = 8) :
    (c0FinAndFreezeTr a2 a3 af afr).map Prod.fst =
      (c0FinAndFreezeTr b2 b3 bf bfr).map Prod.fst := by
  unfold c0FinAndFreezeTr
  generalize c0FeFreezeTr = frz
  match a2, ha2, a3, ha3, af, haf, afr, hafr, b2, hb2, b3, hb3, bf, hbf, bfr, hbfr with
  | [_, _, _, _, _, _, _, _], _, [_, _, _, _, _, _, _, _], _,
    [_, _, _, _, _, _, _, _], _, [_, _, _, _, _, _, _, _], _,
    [_, _, _, _, _, _, _, _], _, [_, _, _, _, _, _, _, _], _,
    [_, _, _, _, _, _, _, _], _, [_, _, _, _, _, _, _, _], _ =>
    simp only [List.map_append]
    rfl

private theorem map_fst_c0SgRoundTr (rd1 rd2 : Sg4Round) :
    (c0SgRoundTr rd1).map Prod.fst = (c0SgRoundTr rd2).map Prod.fst := by
  unfold c0SgRoundTr
  generalize c0DivstepsNTr 3 = ds
  simp only [List.map_append]
  rfl

private theorem map_fst_c0SgLoopTr (n : Nat) (z1 z2 : List (BitVec 32)) :
    (c0SgLoopTr z1 n).map Prod.fst = (c0SgLoopTr z2 n).map Prod.fst := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [c0SgLoopTr, List.map_append, ih, map_fst_c0SgRoundTr _ (sg4Step k (sg4Run z2 k))]

private theorem map_fst_c0SgLastAndOutTr_aux (u1 v1 s1 u2 v2 s2 : BitVec 32)
    (df1 di1 o1 df2 di2 o2 : List (BitVec 32))
    (hdf1 : df1.length = 8) (hdi1 : di1.length = 8) (ho1 : o1.length = 8)
    (hdf2 : df2.length = 8) (hdi2 : di2.length = 8) (ho2 : o2.length = 8) :
    (c0SgLastAndOutTrOf u1 v1 s1 df1 di1 o1).map Prod.fst =
    (c0SgLastAndOutTrOf u2 v2 s2 df2 di2 o2).map Prod.fst := by
  have hm := c0FeMulTr_pcs di1 hdi1
  have hm2 := c0FeMulTr_pcs di2 hdi2
  unfold c0SgLastAndOutTrOf
  generalize c0DivstepsNTr 2 = ds
  generalize c0FeFreezeTr = frz
  generalize c0InitPTr = ip
  simp only [List.map_append]
  rw [hm, ← hm2]
  match df1, hdf1, di1, hdi1, o1, ho1, df2, hdf2, di2, hdi2, o2, ho2 with
  | [_, _, _, _, _, _, _, _], _, [_, _, _, _, _, _, _, _], _, [_, _, _, _, _, _, _, _], _,
    [_, _, _, _, _, _, _, _], _, [_, _, _, _, _, _, _, _], _, [_, _, _, _, _, _, _, _], _ =>
    rfl

private theorem c0_condNeg8_len {d : List (BitVec 32)} (hd : d.length = 8) (m : BitVec 32) :
    (condNeg8 d m).length = 8 := by
  match d, hd with
  | [_, _, _, _, _, _, _, _], _ => rfl

private theorem drv_sg4Final_len {z : List (BitVec 32)} (hz : z.length = 8) :
    (sg4Final z).2.length = 8 := by
  have h19 := drv_sg4Run_lens hz 19 (Nat.le_refl 19)
  unfold sg4Final
  generalize sg4Run z 19 = st at h19 ⊢
  exact drv_sgUpdateDeBv_len _ _ _ _ h19.2.2.1 h19.2.2.2

private theorem c0_feFreeze_mul_len {a b : List (BitVec 32)} (ha : a.length = 8) (hb : b.length =
    8) :
    (feFreeze8 (reduce512_8 (win4Mul16 a b))).length = 8 :=
  (feFreeze8_exact (reduce512_8_mod (win4Mul16_exact ha hb).1).1).1

private theorem map_fst_c0SgLastAndOutTr (k1 u1 k2 u2 : List (BitVec 32))
    (hu1 : u1.length = 8) (hu2 : u2.length = 8) :
    (c0SgLastAndOutTr k1 u1).map Prod.fst = (c0SgLastAndOutTr k2 u2).map Prod.fst := by
  have h1 : ∀ (k u : List (BitVec 32)), u.length = 8 →
      let k' := clampK4 k
      let u' := clearU4 u
      let z2fr := feFreeze8 (ladder4FinalZ2 k' u')
      let sf := sg4Final z2fr
      let dInv := condNeg8 (feFreeze8 sf.2) (sf.1.sshiftRight 31)
      sf.2.length = 8 ∧ dInv.length = 8 ∧ (protocol4Out k u).length = 8 := by
    intro k u hu
    have hu' := drv_clearU4_len hu
    have hl := drv_ladder4Loop_lens 255 (k' := clampK4 k) hu' (st := ladder4Init (clearU4 u))
      rfl rfl hu' rfl
    have hx2f : (ladder4FinalX2 (clampK4 k) (clearU4 u)).length = 8 := by
      unfold ladder4FinalX2 ladder4After255
      rw [cswapWords_length _ _ _ (hl.1.trans hl.2.2.1.symm), hl.1]
    have hz2f : (ladder4FinalZ2 (clampK4 k) (clearU4 u)).length = 8 := by
      unfold ladder4FinalZ2 ladder4After255
      rw [cswapWords_length _ _ _ (hl.2.1.trans hl.2.2.2.symm), hl.2.1]
    have hz := (feFreeze8_exact hz2f).1
    have hdf := drv_sg4Final_len hz
    have hdi := c0_condNeg8_len (feFreeze8_exact hdf).1
      ((sg4Final (feFreeze8 (ladder4FinalZ2 (clampK4 k) (clearU4 u)))).1.sshiftRight 31)
    have ho : (protocol4Out k u).length = 8 := by
      unfold protocol4Out
      dsimp only
      exact c0_feFreeze_mul_len hx2f hdi
    exact ⟨hdf, hdi, ho⟩
  obtain ⟨hdf1, hdi1, ho1⟩ := h1 k1 u1 hu1
  obtain ⟨hdf2, hdi2, ho2⟩ := h1 k2 u2 hu2
  unfold c0SgLastAndOutTr
  exact map_fst_c0SgLastAndOutTr_aux _ _ _ _ _ _ _ _ _ _ _ _ hdf1 hdi1 ho1 hdf2 hdi2 ho2

public section

theorem c0FullTr_pcs (k u : List (BitVec 32)) (hk : k.length = 8) (hu : u.length = 8) :
    (c0FullTr k u).map Prod.fst = c0FullPcs := by
  have hu' := drv_clearU4_len hu
  have hu0 : (clearU4 (List.replicate 8 0#32)).length = 8 := rfl
  have hl1 := drv_ladder4Loop_lens 255 (k' := clampK4 k) hu' (st := ladder4Init (clearU4 u))
    rfl rfl hu' rfl
  have hl0 := drv_ladder4Loop_lens 255 (k' := clampK4 (List.replicate 8 0#32)) hu0
    (st := ladder4Init (clearU4 (List.replicate 8 0#32))) rfl rfl hu0 rfl
  have hz2f1 : (ladder4FinalZ2 (clampK4 k) (clearU4 u)).length = 8 := by
    unfold ladder4FinalZ2 ladder4After255
    rw [cswapWords_length _ _ _ (hl1.2.1.trans hl1.2.2.2.symm), hl1.2.1]
  have hz2f0 : (ladder4FinalZ2 (clampK4 (List.replicate 8 0#32))
      (clearU4 (List.replicate 8 0#32))).length = 8 := by
    unfold ladder4FinalZ2 ladder4After255
    rw [cswapWords_length _ _ _ (hl0.2.1.trans hl0.2.2.2.symm), hl0.2.1]
  have hz1 := (feFreeze8_exact hz2f1).1
  have hz0 := (feFreeze8_exact hz2f0).1
  simp only [c0FullPcs, c0FullTr, ladder4After255, List.map_append]
  rw [map_fst_c0InitTr (k2 := List.replicate 8 0#32) (u2 := List.replicate 8 0#32) hk hu rfl rfl,
    map_fst_c0LadderLoopTr 255 (clampK4 k) (clearU4 u)
      (clampK4 (List.replicate 8 0#32)) (clearU4 (List.replicate 8 0#32)) hu' hu0
      (ladder4Init (clearU4 u)) (ladder4Init (clearU4 (List.replicate 8 0#32)))
      rfl rfl hu' rfl rfl rfl hu0 rfl,
    map_fst_c0FinAndFreezeTr hl1.1 hl1.2.2.1 hz2f1 hz1 hl0.1 hl0.2.2.1 hz2f0 hz0,
    map_fst_c0SgLoopTr 19,
    map_fst_c0SgLastAndOutTr k u (List.replicate 8 0#32) (List.replicate 8 0#32) hu rfl]

end

/-! ## 3. Core 0 Static Decode Certificates (Init & Ladder) -/

@[expose] public def c0Sp : BitVec 32 := 0x0f6c#32

private noncomputable def c0StartOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0000, .imm .lui .x2 .x0 1, 4)]

private noncomputable def c0InitHeadOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0c90, .imm .addi .x2 .x2 (-148), 4), (0x0c94, .imm .addi .x10 .x2 112, 2),
   (0x0c96, .imm .addi .x11 .x2 80, 2), (0x0c98, .imm .addi .x12 .x0 8, 2)]

private noncomputable def c0PopKuBodyOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0c9a, .fifoPop .x14 0, 2), (0x0c9c, .sw .x14 .x10 0, 2),
   (0x0c9e, .fifoPop .x14 1, 2), (0x0ca0, .sw .x14 .x11 0, 2),
   (0x0ca2, .imm .addi .x10 .x10 4, 2), (0x0ca4, .imm .addi .x11 .x11 4, 2),
   (0x0ca6, .imm .addi .x12 .x12 (-1), 2)]

private noncomputable def c0EvStartOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0caa, .imm .addi .x10 .x0 1, 2), (0x0cac, .evSet .x10, 2)]

private noncomputable def c0ClampAOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0cb0, .sw .x10 .x2 144, 2), (0x0cb2, .lw .x10 .x2 112, 2),
   (0x0cb4, .imm .andi .x10 .x10 (-8), 2), (0x0cb6, .sw .x10 .x2 112, 2),
   (0x0cb8, .lw .x10 .x2 140, 2), (0x0cba, .imm .slli .x10 .x10 1, 2),
   (0x0cbc, .imm .srli .x10 .x10 1, 2)]

private noncomputable def c0ClampBOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0cbe, .imm .addi .x11 .x0 1, 2), (0x0cc0, .imm .slli .x11 .x11 30, 2),
   (0x0cc2, .bin .or .x10 .x10 .x11, 2), (0x0cc4, .sw .x10 .x2 140, 2),
   (0x0cc6, .lw .x10 .x2 108, 2), (0x0cc8, .imm .slli .x10 .x10 1, 2),
   (0x0cca, .imm .srli .x10 .x10 1, 2), (0x0ccc, .sw .x10 .x2 108, 2),
   (0x0cce, .imm .addi .x10 .x2 80, 2), (0x0cd0, .imm .addi .x12 .x0 8, 2)]

private noncomputable def c0SendUBodyOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0cd2, .lw .x14 .x10 0, 2), (0x0cd4, .fifoPush 2 .x14, 2),
   (0x0cd6, .fifoPush 3 .x14, 2), (0x0cd8, .imm .addi .x10 .x10 4, 2),
   (0x0cda, .imm .addi .x12 .x12 (-1), 2)]

private noncomputable def c0SendKHeadOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0cde, .imm .addi .x12 .x0 8, 2)]

private noncomputable def c0SendKBodyOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0ce0, .lw .x14 .x10 0, 2), (0x0ce2, .fifoPush 1 .x14, 2),
   (0x0ce4, .imm .addi .x10 .x10 4, 2), (0x0ce6, .imm .addi .x12 .x12 (-1), 2)]

private noncomputable def c0ZeroHeadOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0cea, .nop, 2), (0x0cec, .bin .add .x10 .x0 .x2, 2), (0x0cee, .imm .addi .x12 .x0 8, 2)]

private noncomputable def c0ZeroBodyOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0cf0, .sw .x0 .x10 0, 4), (0x0cf4, .imm .addi .x10 .x10 4, 2),
   (0x0cf6, .imm .addi .x12 .x12 (-1), 2)]

private noncomputable def c0InitTailAOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0cfa, .imm .addi .x10 .x0 1, 2), (0x0cfc, .sw .x10 .x2 0, 2),
   (0x0cfe, .lw .x10 .x2 140, 2), (0x0d00, .imm .slli .x10 .x10 1, 4),
   (0x0d04, .imm .srai .x26 .x10 31, 4), (0x0d08, .imm .slli .x10 .x10 1, 2)]

private noncomputable def c0InitTailBOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0d0a, .sw .x10 .x2 44, 2), (0x0d0c, .sw .x26 .x2 32, 2),
   (0x0d0e, .imm .addi .x10 .x0 30, 2), (0x0d10, .sw .x10 .x2 36, 2),
   (0x0d12, .imm .addi .x10 .x0 7, 2), (0x0d14, .sw .x10 .x2 40, 2),
   (0x0d16, .imm .addi .x6 .x0 8, 2)]

private noncomputable def c0LadHeadOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0d18, .bin .add .x12 .x0 .x26, 2), (0x0d1a, .fifoPush 2 .x12, 2),
   (0x0d1c, .bin .add .x10 .x0 .x2, 2), (0x0d1e, .imm .addi .x11 .x0 2, 2)]

private noncomputable def c0PreAddOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0d5e, .imm .addi .x10 .x2 48, 2), (0x0d60, .imm .slli .x13 .x6 4, 4),
   (0x0d64, .evSet .x13, 2), (0x0d66, .nop, 2)]

private noncomputable def c0PushAaAOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0d6c, .imm .addi .x10 .x2 48, 2),
   (0x0d6e, .lw .x14 .x10 0, 2), (0x0d70, .fifoPush 1 .x14, 2),
   (0x0d72, .lw .x14 .x10 4, 2), (0x0d74, .fifoPush 1 .x14, 2),
   (0x0d76, .lw .x14 .x10 8, 2), (0x0d78, .fifoPush 1 .x14, 2),
   (0x0d7a, .lw .x14 .x10 12, 2), (0x0d7c, .fifoPush 1 .x14, 2)]

private noncomputable def c0PushAaBOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0d7e, .lw .x14 .x10 16, 2), (0x0d80, .fifoPush 1 .x14, 2),
   (0x0d82, .lw .x14 .x10 20, 2), (0x0d84, .fifoPush 1 .x14, 2),
   (0x0d86, .lw .x14 .x10 24, 2), (0x0d88, .fifoPush 1 .x14, 2),
   (0x0d8a, .lw .x14 .x10 28, 2), (0x0d8c, .fifoPush 1 .x14, 2)]

private noncomputable def c0PreMulOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0d8e, .bin .add .x10 .x0 .x2, 2), (0x0d90, .imm .addi .x12 .x2 48, 4)]

private noncomputable def c0PreMul3Ops : List (Nat × MiniOp4 × Nat) :=
  [(0x0d98, .imm .addi .x11 .x2 80, 4)]

private noncomputable def c0ShHeadOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0da0, .lw .x10 .x2 36, 4), (0x0da4, .imm .andi .x11 .x10 1, 4),
   (0x0da8, .imm .addi .x12 .x0 2, 4), (0x0dac, .bin .sll .x12 .x12 .x11, 4),
   (0x0db0, .bin .add .x27 .x0 .x12, 2), (0x0db2, .imm .addi .x10 .x10 (-1), 2),
   (0x0db4, .imm .xori .x6 .x12 6, 4), (0x0db8, .imm .slli .x6 .x6 2, 2),
   (0x0dba, .sw .x10 .x2 36, 2)]

private noncomputable def c0ShReloadHeadOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0dc0, .lw .x10 .x2 40, 2), (0x0dc2, .imm .addi .x10 .x10 (-1), 2)]

private noncomputable def c0ShReloadBodyOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0dc8, .sw .x10 .x2 40, 2), (0x0dca, .imm .slli .x10 .x10 2, 2),
   (0x0dcc, .imm .addi .x11 .x2 112, 2), (0x0dce, .bin .add .x11 .x11 .x10, 2),
   (0x0dd0, .lw .x10 .x11 0, 2), (0x0dd2, .sw .x10 .x2 44, 2),
   (0x0dd4, .imm .addi .x10 .x0 31, 2), (0x0dd6, .sw .x10 .x2 36, 2)]

private noncomputable def c0ShBitOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0dd8, .lw .x10 .x2 44, 4), (0x0ddc, .imm .srai .x13 .x10 31, 4),
   (0x0de0, .imm .slli .x10 .x10 1, 2), (0x0de2, .sw .x10 .x2 44, 2),
   (0x0de4, .lw .x14 .x2 32, 4), (0x0de8, .bin .xor .x26 .x14 .x13, 4),
   (0x0dec, .sw .x13 .x2 32, 2), (0x0dee, .imm .addi .x10 .x0 0, 2)]

private theorem c0Drv_dec1 :
    decodeSLBlock4 0 0x0000 1 = some c0StartOps ∧
    checkJal4At 0 0x0004 .x0 3212 4 = true ∧
    decodeSLBlock4 0 0x0c90 4 = some c0InitHeadOps ∧
    decodeSLBlock4 0 0x0c9a 7 = some c0PopKuBodyOps ∧
    checkBranch4At 0 0x0ca8 1 .x12 .x0 (-14) 2 = true ∧
    decodeSLBlock4 0 0x0caa 2 = some c0EvStartOps ∧
    checkReadClk4At 0 0x0cae .x10 2 = true :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

private theorem c0Drv_dec2 :
    decodeSLBlock4 0 0x0cb0 7 = some c0ClampAOps ∧
    decodeSLBlock4 0 0x0cbe 10 = some c0ClampBOps ∧
    decodeSLBlock4 0 0x0cd2 5 = some c0SendUBodyOps ∧
    checkBranch4At 0 0x0cdc 1 .x12 .x0 (-10) 2 = true ∧
    decodeSLBlock4 0 0x0cde 1 = some c0SendKHeadOps ∧
    decodeSLBlock4 0 0x0ce0 4 = some c0SendKBodyOps ∧
    checkBranch4At 0 0x0ce8 1 .x12 .x0 (-8) 2 = true :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

private theorem c0Drv_dec3 :
    decodeSLBlock4 0 0x0cea 3 = some c0ZeroHeadOps ∧
    decodeSLBlock4 0 0x0cf0 3 = some c0ZeroBodyOps ∧
    checkBranch4At 0 0x0cf8 1 .x12 .x0 (-8) 2 = true ∧
    decodeSLBlock4 0 0x0cfa 6 = some c0InitTailAOps ∧
    decodeSLBlock4 0 0x0d0a 7 = some c0InitTailBOps ∧
    decodeSLBlock4 0 0x0d18 4 = some c0LadHeadOps ∧
    decodeSLBlock4 0 0x0d5e 4 = some c0PreAddOps :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

private theorem c0Drv_dec4 :
    checkJal4At 0 0x0d68 .x1 (-3424) 4 = true ∧
    decodeSLBlock4 0 0x0d6c 9 = some c0PushAaAOps ∧
    decodeSLBlock4 0 0x0d7e 8 = some c0PushAaBOps ∧
    decodeSLBlock4 0 0x0d8e 2 = some c0PreMulOps ∧
    checkJal4At 0 0x0d94 .x1 (-3248) 4 = true ∧
    decodeSLBlock4 0 0x0d98 1 = some c0PreMul3Ops ∧
    checkJal4At 0 0x0d9c .x1 (-2676) 4 = true :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

private theorem c0Drv_dec5 :
    decodeSLBlock4 0 0x0da0 9 = some c0ShHeadOps ∧
    checkBranch4At 0 0x0dbc 3 .x10 .x0 28 4 = true ∧
    decodeSLBlock4 0 0x0dc0 2 = some c0ShReloadHeadOps ∧
    checkBranch4At 0 0x0dc4 2 .x10 .x0 44 4 = true ∧
    decodeSLBlock4 0 0x0dc8 8 = some c0ShReloadBodyOps ∧
    decodeSLBlock4 0 0x0dd8 8 = some c0ShBitOps ∧
    checkEvWait4At 0 0x0df0 .x11 4 = true ∧
    checkBranch4At 0 0x0df4 3 .x10 .x0 (-220) 4 = true :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-! ## 4. Core 0 Stack & Parametric Loop Helpers -/

private theorem c0_stack_ok (ofs : Nat) (h : ofs ≤ 144) (ha : ofs % 4 = 0) :
    isCoreStackAddr 0 (c0Sp + BitVec.ofNat 32 ofs) := by
  have ht : (c0Sp + BitVec.ofNat 32 ofs).toNat = 3948 + ofs := by
    have hsp : c0Sp.toNat = 3948 := rfl
    rw [BitVec.toNat_add, hsp, BitVec.toNat_ofNat]; omega
  have hcb : coreStackBase 0 = 0x0f34 := rfl
  exact ⟨by rw [hcb]; omega, by omega, by omega⟩

private theorem c0_local_ok (ofs : Nat) (h : ofs ≤ 144) (ha : ofs % 4 = 0) :
    isLocalWordAddr (c0Sp + BitVec.ofNat 32 ofs) :=
  let ⟨_, h1, h2⟩ := c0_stack_ok ofs h ha; ⟨h1, h2⟩

private theorem c0_idx_toNat (ofs : Nat) (h : ofs ≤ 144) (ha : ofs % 4 = 0) :
    ((c0Sp + BitVec.ofNat 32 ofs).extractLsb' 2 10).toNat = 987 + ofs / 4 := by
  have ht : (c0Sp + BitVec.ofNat 32 ofs).toNat = 3948 + ofs := by
    have hsp : c0Sp.toNat = 3948 := rfl
    rw [BitVec.toNat_add, hsp, BitVec.toNat_ofNat]; omega
  rw [BitVec.extractLsb'_toNat, ht, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (by omega)]; omega

private theorem c0_bv32_add4 (ofs : Nat) (_ : ofs ≤ 144) :
    c0Sp + BitVec.ofNat 32 ofs + (4 : Int64).toBitVec.setWidth 32 =
      c0Sp + BitVec.ofNat 32 (ofs + 4) := by
  apply BitVec.eq_of_toNat_eq
  have hsp : c0Sp.toNat = 3948 := rfl
  have h4 : ((4 : Int64).toBitVec.setWidth 32).toNat = 4 := by decide
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add, hsp, h4,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega

private theorem c0_bv32_dec1 (k : Nat) (_ : k < 2 ^ 31) :
    BitVec.ofNat 32 (k + 1) + (-1 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 k := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have hm1 : ((-1 : Int64).toBitVec.setWidth 32).toNat = 2 ^ 32 - 1 := by decide
  rw [hm1]; omega

private theorem c0_bne_nz (k : Nat) (hk : k < 2 ^ 31) :
    (BitVec.ofNat 32 k != 0#32) = decide (0 < k) := by
  by_cases h0 : k = 0
  · subst h0; decide
  · have hpos : 0 < k := Nat.pos_of_ne_zero h0
    rw [decide_eq_true hpos, bne_iff_ne]
    intro heq
    have := congrArg BitVec.toNat heq
    rw [BitVec.toNat_ofNat] at this
    have : (0#32 : BitVec 32).toNat = 0 := rfl; omega

private theorem c0_pop_ku_loop_exec : ∀ (n : Nat), n ≤ 8 →
    ∀ (ks us : List (BitVec 32)), ks.length = n → us.length = n →
    ∀ (ofs : Nat), ofs + 4 * n ≤ 32 → ofs % 4 = 0 →
    ∀ (c0 : BioCoreState) (im0 : Imem),
      coreImemLoaded 0 im0 → c0.trapped = false → c0.pendingWb = none →
      c0.pc = (if 0 < n then 0x0c9a#32 else 0x0caa#32) →
      c0.regs.X2 = c0Sp →
      c0.regs.X10 = c0Sp + BitVec.ofNat 32 (112 + ofs) →
      c0.regs.X11 = c0Sp + BitVec.ofNat 32 (80 + ofs) →
      c0.regs.X12 = BitVec.ofNat 32 n →
      ∃ (c1 : BioCoreState) (im1 : Imem),
        CoreIoExec 0
          ((List.zipWith (fun kw uw =>
            [(0x0c9a#32, .fifoPop 0 kw), (0x0c9c#32, .pure),
             (0x0c9e#32, .fifoPop 1 uw), (0x0ca0#32, .pure),
             (0x0ca2#32, .pure), (0x0ca4#32, .pure), (0x0ca6#32, .pure), (0x0ca8#32, .pure)])
            ks us).flatten)
          (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im1) ∧
        coreImemLoaded 0 im1 ∧
        (∀ idx : BitVec 10,
          (idx.toNat < 1007 + ofs / 4 ∨ 1007 + ofs / 4 + n ≤ idx.toNat) →
          (idx.toNat < 1015 + ofs / 4 ∨ 1015 + ofs / 4 + n ≤ idx.toNat) →
          im1.readWord idx = im0.readWord idx) ∧
        readWords im1 (c0Sp + BitVec.ofNat 32 (112 + ofs)) n = ks ∧
        readWords im1 (c0Sp + BitVec.ofNat 32 (80 + ofs)) n = us ∧
        c1.trapped = false ∧ c1.pendingWb = none ∧
        c1.pc = 0x0caa#32 ∧ c1.regs.X2 = c0Sp := by
  intro n
  induction n with
  | zero =>
    intro _ ks us hk hu ofs _ _ c0 im0 hld hnt hnp hpc hsp _ _ _
    cases ks <;> cases us <;> try (simp at hk hu; done)
    exact ⟨c0, im0, CoreIoExec.nil fun _ _ h => h, hld, fun _ _ _ => rfl, rfl, rfl, hnt, hnp,
      by simpa using hpc, hsp⟩
  | succ k ih =>
    intro hle ks us hk hu ofs hofs hal c0 im0 hld hnt hnp hpc hsp hx10 hx11 hx12
    cases ks with
    | nil => simp at hk
    | cons kw rk =>
      cases us with
      | nil => simp at hu
      | cons uw ru =>
        rcases c0 with ⟨pc', ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
          gm, em, tr, pw⟩
        dsimp only at hnt hnp hpc hsp hx10 hx11 hx12 ⊢
        have hpc' : pc' = 0x0c9a#32 := by simpa using hpc
        subst tr; subst pw; subst hpc'; subst hsp; subst hx10; subst hx11; subst hx12
        let c0' : BioCoreState :=
          ⟨0x0c9a#32, ⟨x1, c0Sp, x3, x4, x5, x6, x7, x8, x9,
            c0Sp + BitVec.ofNat 32 (112 + ofs), c0Sp + BitVec.ofNat 32 (80 + ofs),
            BitVec.ofNat 32 (k + 1), x13, x14, x15⟩, gm, em, false, none⟩
        have h0k : c0Sp + BitVec.ofNat 32 (112 + ofs) + (0 : Int64).toBitVec.setWidth 32 =
            c0Sp + BitVec.ofNat 32 (112 + ofs) := by
          rw [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]
        have h0u : c0Sp + BitVec.ofNat 32 (80 + ofs) + (0 : Int64).toBitVec.setWidth 32 =
            c0Sp + BitVec.ofNat 32 (80 + ofs) := by
          rw [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]
        have hB := coreIoExec_of_slBlock4 0 7 0x0c9a c0PopKuBodyOps c0' im0 [kw, uw]
          c0Drv_dec1.2.2.2.1 hld rfl rfl rfl (by
            dsimp only [SLBlock4Pre, c0PopKuBodyOps, Mini4Pre, execMini4, getSReg, setSReg,
              BioRegs.get, BioRegs.set, c0']
            rw [h0k, h0u]
            exact ⟨List.cons_ne_nil _ _, c0_stack_ok (112 + ofs) (by omega) (by omega),
              List.cons_ne_nil _ _, c0_stack_ok (80 + ofs) (by omega) (by omega),
              trivial, trivial, trivial, trivial⟩)
        dsimp only [evalSLBlock4, c0PopKuBodyOps, execMini4, evalImmOp4, getSReg, setSReg,
          BioRegs.get, BioRegs.set, c0'] at hB
        rcases hB with ⟨hexB, hldB, _, _, _⟩
        have hx10' : c0Sp + BitVec.ofNat 32 (112 + ofs) + (4 : Int64).toBitVec.setWidth 32 =
            c0Sp + BitVec.ofNat 32 (112 + (ofs + 4)) := by
          rw [c0_bv32_add4 (112 + ofs) (by omega), show 112 + ofs + 4 = 112 + (ofs + 4) by omega]
        have hx11' : c0Sp + BitVec.ofNat 32 (80 + ofs) + (4 : Int64).toBitVec.setWidth 32 =
            c0Sp + BitVec.ofNat 32 (80 + (ofs + 4)) := by
          rw [c0_bv32_add4 (80 + ofs) (by omega), show 80 + ofs + 4 = 80 + (ofs + 4) by omega]
        have hx12' := c0_bv32_dec1 k (by omega)
        simp only [List.headD_cons, h0k, h0u, hx10', hx11', hx12',
          show (0x0c9a#32 : BitVec 32) + 2#32 = 0x0c9c#32 by decide,
          show (0x0c9c#32 : BitVec 32) + 2#32 = 0x0c9e#32 by decide,
          show (0x0c9e#32 : BitVec 32) + 2#32 = 0x0ca0#32 by decide,
          show (0x0ca0#32 : BitVec 32) + 2#32 = 0x0ca2#32 by decide,
          show (0x0ca2#32 : BitVec 32) + 2#32 = 0x0ca4#32 by decide,
          show (0x0ca4#32 : BitVec 32) + 2#32 = 0x0ca6#32 by decide,
          show (0x0ca6#32 : BitVec 32) + 2#32 = 0x0ca8#32 by decide] at hexB hldB
        let imM := (im0.writeWord ((c0Sp + BitVec.ofNat 32 (112 +
          ofs)).extractLsb' 2 10) kw).writeWord
          ((c0Sp + BitVec.ofNat 32 (80 + ofs)).extractLsb' 2 10) uw
        let cM : BioCoreState :=
          ⟨0x0ca8#32, ⟨x1, c0Sp, x3, x4, x5, x6, x7, x8, x9,
            c0Sp + BitVec.ofNat 32 (112 + (ofs + 4)), c0Sp + BitVec.ofNat 32 (80 + (ofs + 4)),
            BitVec.ofNat 32 k, x13, uw, x15⟩, gm, em, false, none⟩
        have hBr := coreIoExec_branch4_tgt 0 0x0ca8 1 .x12 .x0 (-14) 2 0x0c9a#32 0x0caa#32
          cM imM c0Drv_dec1.2.2.2.2.1 (by decide) (by decide) hldB rfl rfl rfl
        have hcond : (getSReg cM .x12 != getSReg cM .x0) = decide (0 < k) := c0_bne_nz k (by omega)
        let cN : BioCoreState := { cM with pc := if 0 < k then 0x0c9a#32 else 0x0caa#32 }
        have hBr' : CoreIoExec 0 [(0x0ca8#32, .pure)]
            (fun c im => c = cM ∧ im = imM) (fun c im => c = cN ∧ im = imM) :=
          hBr.conseq (fun _ _ h => h)
            (fun c im ⟨hc, hi⟩ => ⟨by simpa only [hcond, decide_eq_true_eq] using hc, hi⟩)
        rcases ih (by omega) rk ru (Nat.succ.inj hk) (Nat.succ.inj hu) (ofs + 4) (by omega)
          (by omega) cN imM hldB rfl rfl rfl rfl rfl rfl rfl with
          ⟨cF, imF, heRest, hldF, hagRest, hrkF, hruF, hntF, hnpF, hpcF, hspF⟩
        have hki : ((c0Sp + BitVec.ofNat 32 (112 + ofs)).extractLsb' 2 10).toNat = 1015 +
          ofs / 4 := by
          rw [c0_idx_toNat (112 + ofs) (by omega) (by omega)]; omega
        have hui : ((c0Sp + BitVec.ofNat 32 (80 + ofs)).extractLsb' 2 10).toNat = 1007 +
          ofs / 4 := by
          rw [c0_idx_toNat (80 + ofs) (by omega) (by omega)]; omega
        have hAll := (hexB.trans hBr').trans heRest
        simp only [List.zipWith_cons_cons, List.flatten_cons, List.cons_append,
          List.nil_append] at hAll ⊢
        refine ⟨cF, imF, hAll, hldF, ?_, ?_, ?_, hntF, hnpF, hpcF, hspF⟩
        · intro idx huo hko
          rw [hagRest idx (by omega) (by omega),
            drv_wr_ne _ _ _ _ (by
              simp only [beq_eq_false_iff_ne, ne_eq]
              intro h; rw [h, hui] at huo; omega),
            drv_wr_ne _ _ _ _ (by
              simp only [beq_eq_false_iff_ne, ne_eq]
              intro h; rw [h, hki] at hko; omega)]
        · simp only [readWords, List.cons.injEq]
          refine ⟨?_, ?_⟩
          · rw [hagRest _ (by omega) (by omega),
              drv_wr_ne _ _ _ _ (by
                simp only [beq_eq_false_iff_ne, ne_eq]
                intro h; rw [h] at hki; omega),
              drv_wr_eq _ _ _ _ rfl]
          · rw [show c0Sp + BitVec.ofNat 32 (112 + ofs) + 4#32 = c0Sp + BitVec.ofNat 32 (112 +
              (ofs + 4)) by
              simpa [show 112 + ofs + 4 = 112 + (ofs + 4) by omega] using c0_bv32_add4 (112 +
                ofs) (by omega)]
            exact hrkF
        · simp only [readWords, List.cons.injEq]
          refine ⟨?_, ?_⟩
          · rw [hagRest _ (by omega) (by omega), drv_wr_eq _ _ _ _ rfl]
          · rw [show c0Sp + BitVec.ofNat 32 (80 + ofs) + 4#32 = c0Sp + BitVec.ofNat 32 (80 + (ofs +
              4)) by
              simpa [show 80 + ofs + 4 = 80 + (ofs + 4) by omega] using c0_bv32_add4 (80 +
                ofs) (by omega)]
            exact hruF

private theorem c0_send_u_loop_exec : ∀ (n : Nat), n ≤ 8 →
    ∀ (us : List (BitVec 32)), us.length = n →
    ∀ (ofs : Nat), ofs + 4 * n ≤ 32 → ofs % 4 = 0 →
    ∀ (c0 : BioCoreState) (im0 : Imem),
      coreImemLoaded 0 im0 → c0.trapped = false → c0.pendingWb = none →
      c0.pc = (if 0 < n then 0x0cd2#32 else 0x0cde#32) →
      c0.regs.X2 = c0Sp →
      c0.regs.X10 = c0Sp + BitVec.ofNat 32 (80 + ofs) →
      c0.regs.X12 = BitVec.ofNat 32 n →
      readWords im0 (c0Sp + BitVec.ofNat 32 (80 + ofs)) n = us →
      ∃ c1 : BioCoreState,
        CoreIoExec 0
          ((us.map fun w =>
            [(0x0cd2#32, .pure), (0x0cd4#32, .fifoPush 2 w), (0x0cd6#32, .fifoPush 3 w),
             (0x0cd8#32, .pure), (0x0cda#32, .pure), (0x0cdc#32, .pure)]).flatten)
          (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im0) ∧
        c1.trapped = false ∧ c1.pendingWb = none ∧
        c1.pc = 0x0cde#32 ∧ c1.regs.X2 = c0Sp ∧
        c1.regs.X10 = c0Sp + BitVec.ofNat 32 (80 + ofs + 4 * n) := by
  intro n
  induction n with
  | zero =>
    intro _ us hus ofs _ _ c0 im0 _ hnt hnp hpc hsp hx10 _ _
    cases us with
    | cons _ _ => simp at hus
    | nil =>
      exact ⟨c0, CoreIoExec.nil fun _ _ h => h, hnt, hnp, by simpa using hpc, hsp,
        by simpa using hx10⟩
  | succ k ih =>
    intro hle us hus ofs hofs hal c0 im0 hld hnt hnp hpc hsp hx10 hx12 hrd
    cases us with
    | nil => simp at hus
    | cons w rest =>
      simp only [readWords, List.cons.injEq] at hrd
      rcases hrd with ⟨hw, hrest⟩
      rcases c0 with ⟨pc', ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
        gm, em, tr, pw⟩
      dsimp only at hnt hnp hpc hsp hx10 hx12 ⊢
      have hpc' : pc' = 0x0cd2#32 := by simpa using hpc
      subst tr; subst pw; subst hpc'; subst hsp; subst hx10; subst hx12
      let c0' : BioCoreState :=
        ⟨0x0cd2#32, ⟨x1, c0Sp, x3, x4, x5, x6, x7, x8, x9, c0Sp + BitVec.ofNat 32 (80 + ofs),
          x11, BitVec.ofNat 32 (k + 1), x13, x14, x15⟩, gm, em, false, none⟩
      have h0 : c0Sp + BitVec.ofNat 32 (80 + ofs) + (0 : Int64).toBitVec.setWidth 32 =
          c0Sp + BitVec.ofNat 32 (80 + ofs) := by
        rw [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]
      have hB := coreIoExec_of_slBlock4 0 5 0x0cd2 c0SendUBodyOps c0' im0 []
        c0Drv_dec2.2.2.1 hld rfl rfl rfl (by
          dsimp only [SLBlock4Pre, c0SendUBodyOps, Mini4Pre, execMini4, getSReg, BioRegs.get, c0']
          rw [h0]; exact ⟨c0_local_ok (80 + ofs) (by omega) (by omega), trivial, trivial, trivial,
            trivial, trivial⟩)
      dsimp only [evalSLBlock4, c0SendUBodyOps, execMini4, evalImmOp4, getSReg, setSReg,
        BioRegs.get, BioRegs.set, c0'] at hB
      rcases hB with ⟨hexB, _, _, _, _⟩
      have hx10' : c0Sp + BitVec.ofNat 32 (80 + ofs) + (4 : Int64).toBitVec.setWidth 32 =
          c0Sp + BitVec.ofNat 32 (80 + (ofs + 4)) := by
        rw [c0_bv32_add4 (80 + ofs) (by omega), show 80 + ofs + 4 = 80 + (ofs + 4) by omega]
      have hx12' := c0_bv32_dec1 k (by omega)
      simp only [h0, hw, hx10', hx12',
        show (0x0cd2#32 : BitVec 32) + 2#32 = 0x0cd4#32 by decide,
        show (0x0cd4#32 : BitVec 32) + 2#32 = 0x0cd6#32 by decide,
        show (0x0cd6#32 : BitVec 32) + 2#32 = 0x0cd8#32 by decide,
        show (0x0cd8#32 : BitVec 32) + 2#32 = 0x0cda#32 by decide,
        show (0x0cda#32 : BitVec 32) + 2#32 = 0x0cdc#32 by decide] at hexB
      let cM : BioCoreState :=
        ⟨0x0cdc#32, ⟨x1, c0Sp, x3, x4, x5, x6, x7, x8, x9, c0Sp + BitVec.ofNat 32 (80 + (ofs + 4)),
          x11, BitVec.ofNat 32 k, x13, w, x15⟩, gm, em, false, none⟩
      have hBr := coreIoExec_branch4_tgt 0 0x0cdc 1 .x12 .x0 (-10) 2 0x0cd2#32 0x0cde#32
        cM im0 c0Drv_dec2.2.2.2.1 (by decide) (by decide) hld rfl rfl rfl
      have hcond : (getSReg cM .x12 != getSReg cM .x0) = decide (0 < k) := c0_bne_nz k (by omega)
      let cN : BioCoreState := { cM with pc := if 0 < k then 0x0cd2#32 else 0x0cde#32 }
      have hBr' : CoreIoExec 0 [(0x0cdc#32, .pure)]
          (fun c im => c = cM ∧ im = im0) (fun c im => c = cN ∧ im = im0) :=
        hBr.conseq (fun _ _ h => h)
          (fun c im ⟨hc, hi⟩ => ⟨by simpa only [hcond, decide_eq_true_eq] using hc, hi⟩)
      rw [show c0Sp + BitVec.ofNat 32 (80 + ofs) + 4#32 = c0Sp + BitVec.ofNat 32 (80 + (ofs + 4)) by
        simpa [show 80 + ofs + 4 = 80 + (ofs + 4) by omega] using c0_bv32_add4 (80 +
          ofs) (by omega)] at hrest
      rcases ih (by omega) rest (Nat.succ.inj hus) (ofs + 4) (by omega) (by omega) cN im0 hld
        rfl rfl rfl rfl rfl rfl hrest with ⟨cF, heRest, hntF, hnpF, hpcF, hspF, hx10F⟩
      have hAll := (hexB.trans hBr').trans heRest
      simp only [List.map_cons, List.flatten_cons, List.cons_append, List.nil_append] at hAll ⊢
      exact ⟨cF, hAll, hntF, hnpF, hpcF, hspF,
        by simpa [show 80 + (ofs + 4) + 4 * k = 80 + ofs + 4 * (k + 1) by omega] using hx10F⟩

private theorem c0_send_k_loop_exec : ∀ (n : Nat), n ≤ 8 →
    ∀ (ks : List (BitVec 32)), ks.length = n →
    ∀ (ofs : Nat), ofs + 4 * n ≤ 32 → ofs % 4 = 0 →
    ∀ (c0 : BioCoreState) (im0 : Imem),
      coreImemLoaded 0 im0 → c0.trapped = false → c0.pendingWb = none →
      c0.pc = (if 0 < n then 0x0ce0#32 else 0x0cea#32) →
      c0.regs.X2 = c0Sp →
      c0.regs.X10 = c0Sp + BitVec.ofNat 32 (112 + ofs) →
      c0.regs.X12 = BitVec.ofNat 32 n →
      readWords im0 (c0Sp + BitVec.ofNat 32 (112 + ofs)) n = ks →
      ∃ c1 : BioCoreState,
        CoreIoExec 0
          ((ks.map fun w =>
            [(0x0ce0#32, .pure), (0x0ce2#32, .fifoPush 1 w),
             (0x0ce4#32, .pure), (0x0ce6#32, .pure), (0x0ce8#32, .pure)]).flatten)
          (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im0) ∧
        c1.trapped = false ∧ c1.pendingWb = none ∧
        c1.pc = 0x0cea#32 ∧ c1.regs.X2 = c0Sp := by
  intro n
  induction n with
  | zero =>
    intro _ ks hks ofs _ _ c0 im0 _ hnt hnp hpc hsp _ _ _
    cases ks with
    | cons _ _ => simp at hks
    | nil => exact ⟨c0, CoreIoExec.nil fun _ _ h => h, hnt, hnp, by simpa using hpc, hsp⟩
  | succ k ih =>
    intro hle ks hks ofs hofs hal c0 im0 hld hnt hnp hpc hsp hx10 hx12 hrd
    cases ks with
    | nil => simp at hks
    | cons w rest =>
      simp only [readWords, List.cons.injEq] at hrd
      rcases hrd with ⟨hw, hrest⟩
      rcases c0 with ⟨pc', ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
        gm, em, tr, pw⟩
      dsimp only at hnt hnp hpc hsp hx10 hx12 ⊢
      have hpc' : pc' = 0x0ce0#32 := by simpa using hpc
      subst tr; subst pw; subst hpc'; subst hsp; subst hx10; subst hx12
      let c0' : BioCoreState :=
        ⟨0x0ce0#32, ⟨x1, c0Sp, x3, x4, x5, x6, x7, x8, x9, c0Sp + BitVec.ofNat 32 (112 + ofs),
          x11, BitVec.ofNat 32 (k + 1), x13, x14, x15⟩, gm, em, false, none⟩
      have h0 : c0Sp + BitVec.ofNat 32 (112 + ofs) + (0 : Int64).toBitVec.setWidth 32 =
          c0Sp + BitVec.ofNat 32 (112 + ofs) := by
        rw [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]
      have hB := coreIoExec_of_slBlock4 0 4 0x0ce0 c0SendKBodyOps c0' im0 []
        c0Drv_dec2.2.2.2.2.2.1 hld rfl rfl rfl (by
          dsimp only [SLBlock4Pre, c0SendKBodyOps, Mini4Pre, execMini4, getSReg, BioRegs.get, c0']
          rw [h0]; exact ⟨c0_local_ok (112 + ofs) (by omega) (by omega), trivial, trivial, trivial,
            trivial⟩)
      dsimp only [evalSLBlock4, c0SendKBodyOps, execMini4, evalImmOp4, getSReg, setSReg,
        BioRegs.get, BioRegs.set, c0'] at hB
      rcases hB with ⟨hexB, _, _, _, _⟩
      have hx10' : c0Sp + BitVec.ofNat 32 (112 + ofs) + (4 : Int64).toBitVec.setWidth 32 =
          c0Sp + BitVec.ofNat 32 (112 + (ofs + 4)) := by
        rw [c0_bv32_add4 (112 + ofs) (by omega), show 112 + ofs + 4 = 112 + (ofs + 4) by omega]
      have hx12' := c0_bv32_dec1 k (by omega)
      simp only [h0, hw, hx10', hx12',
        show (0x0ce0#32 : BitVec 32) + 2#32 = 0x0ce2#32 by decide,
        show (0x0ce2#32 : BitVec 32) + 2#32 = 0x0ce4#32 by decide,
        show (0x0ce4#32 : BitVec 32) + 2#32 = 0x0ce6#32 by decide,
        show (0x0ce6#32 : BitVec 32) + 2#32 = 0x0ce8#32 by decide] at hexB
      let cM : BioCoreState :=
        ⟨0x0ce8#32, ⟨x1, c0Sp, x3, x4, x5, x6, x7, x8, x9, c0Sp + BitVec.ofNat 32 (112 + (ofs + 4)),
          x11, BitVec.ofNat 32 k, x13, w, x15⟩, gm, em, false, none⟩
      have hBr := coreIoExec_branch4_tgt 0 0x0ce8 1 .x12 .x0 (-8) 2 0x0ce0#32 0x0cea#32
        cM im0 c0Drv_dec2.2.2.2.2.2.2 (by decide) (by decide) hld rfl rfl rfl
      have hcond : (getSReg cM .x12 != getSReg cM .x0) = decide (0 < k) := c0_bne_nz k (by omega)
      let cN : BioCoreState := { cM with pc := if 0 < k then 0x0ce0#32 else 0x0cea#32 }
      have hBr' : CoreIoExec 0 [(0x0ce8#32, .pure)]
          (fun c im => c = cM ∧ im = im0) (fun c im => c = cN ∧ im = im0) :=
        hBr.conseq (fun _ _ h => h)
          (fun c im ⟨hc, hi⟩ => ⟨by simpa only [hcond, decide_eq_true_eq] using hc, hi⟩)
      rw [show c0Sp + BitVec.ofNat 32 (112 + ofs) + 4#32 = c0Sp + BitVec.ofNat 32 (112 + (ofs +
        4)) by
        simpa [show 112 + ofs + 4 = 112 + (ofs + 4) by omega] using c0_bv32_add4 (112 +
          ofs) (by omega)] at hrest
      rcases ih (by omega) rest (Nat.succ.inj hks) (ofs + 4) (by omega) (by omega) cN im0 hld
        rfl rfl rfl rfl rfl rfl hrest with ⟨cF, heRest, hntF, hnpF, hpcF, hspF⟩
      have hAll := (hexB.trans hBr').trans heRest
      simp only [List.map_cons, List.flatten_cons, List.cons_append, List.nil_append] at hAll ⊢
      exact ⟨cF, hAll, hntF, hnpF, hpcF, hspF⟩

private theorem c0_zero_loop_exec : ∀ (n : Nat), n ≤ 8 →
    ∀ (ofs : Nat), ofs + 4 * n ≤ 32 → ofs % 4 = 0 →
    ∀ (c0 : BioCoreState) (im0 : Imem),
      coreImemLoaded 0 im0 → c0.trapped = false → c0.pendingWb = none →
      c0.pc = (if 0 < n then 0x0cf0#32 else 0x0cfa#32) →
      c0.regs.X2 = c0Sp →
      c0.regs.X10 = c0Sp + BitVec.ofNat 32 ofs →
      c0.regs.X12 = BitVec.ofNat 32 n →
      ∃ (c1 : BioCoreState) (im1 : Imem),
        CoreIoExec 0
          ((List.replicate n [(0x0cf0#32, .pure), (0x0cf4#32, .pure),
            (0x0cf6#32, .pure), (0x0cf8#32, .pure)]).flatten)
          (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im1) ∧
        coreImemLoaded 0 im1 ∧
        imemAgreeOutside im0 im1 (987 + ofs / 4) (987 + ofs / 4 + n) ∧
        readWords im1 (c0Sp + BitVec.ofNat 32 ofs) n = List.replicate n 0#32 ∧
        c1.trapped = false ∧ c1.pendingWb = none ∧
        c1.pc = 0x0cfa#32 ∧ c1.regs.X2 = c0Sp := by
  intro n
  induction n with
  | zero =>
    intro _ ofs _ _ c0 im0 hld hnt hnp hpc hsp _ _
    exact ⟨c0, im0, CoreIoExec.nil fun _ _ h => h, hld, .refl _ _ _, rfl, hnt, hnp,
      by simpa using hpc, hsp⟩
  | succ k ih =>
    intro hle ofs hofs hal c0 im0 hld hnt hnp hpc hsp hx10 hx12
    rcases c0 with ⟨pc', ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
      gm, em, tr, pw⟩
    dsimp only at hnt hnp hpc hsp hx10 hx12 ⊢
    have hpc' : pc' = 0x0cf0#32 := by simpa using hpc
    subst tr; subst pw; subst hpc'; subst hsp; subst hx10; subst hx12
    let c0' : BioCoreState :=
      ⟨0x0cf0#32, ⟨x1, c0Sp, x3, x4, x5, x6, x7, x8, x9, c0Sp + BitVec.ofNat 32 ofs, x11,
        BitVec.ofNat 32 (k + 1), x13, x14, x15⟩, gm, em, false, none⟩
    have h0 : c0Sp + BitVec.ofNat 32 ofs + (0 : Int64).toBitVec.setWidth 32 =
        c0Sp + BitVec.ofNat 32 ofs := by
      rw [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]
    have hB := coreIoExec_of_slBlock4 0 3 0x0cf0 c0ZeroBodyOps c0' im0 []
      c0Drv_dec3.2.1 hld rfl rfl rfl (by
        dsimp only [SLBlock4Pre, c0ZeroBodyOps, Mini4Pre, execMini4, getSReg, BioRegs.get, c0']
        rw [h0]; exact ⟨c0_stack_ok ofs (by omega) hal, trivial, trivial, trivial⟩)
    dsimp only [evalSLBlock4, c0ZeroBodyOps, execMini4, evalImmOp4, getSReg, setSReg,
      BioRegs.get, BioRegs.set, c0'] at hB
    rcases hB with ⟨hexB, hldB, _, _, _⟩
    have hx10' := c0_bv32_add4 ofs (by omega)
    have hx12' := c0_bv32_dec1 k (by omega)
    simp only [h0, hx10', hx12',
      show (0x0cf0#32 : BitVec 32) + 4#32 = 0x0cf4#32 by decide,
      show (0x0cf4#32 : BitVec 32) + 2#32 = 0x0cf6#32 by decide,
      show (0x0cf6#32 : BitVec 32) + 2#32 = 0x0cf8#32 by decide] at hexB hldB
    let imM := im0.writeWord ((c0Sp + BitVec.ofNat 32 ofs).extractLsb' 2 10) 0#32
    let cM : BioCoreState :=
      ⟨0x0cf8#32, ⟨x1, c0Sp, x3, x4, x5, x6, x7, x8, x9, c0Sp + BitVec.ofNat 32 (ofs + 4), x11,
        BitVec.ofNat 32 k, x13, x14, x15⟩, gm, em, false, none⟩
    have hBr := coreIoExec_branch4_tgt 0 0x0cf8 1 .x12 .x0 (-8) 2 0x0cf0#32 0x0cfa#32
      cM imM c0Drv_dec3.2.2.1 (by decide) (by decide) hldB rfl rfl rfl
    have hcond : (getSReg cM .x12 != getSReg cM .x0) = decide (0 < k) := c0_bne_nz k (by omega)
    let cN : BioCoreState := { cM with pc := if 0 < k then 0x0cf0#32 else 0x0cfa#32 }
    have hBr' : CoreIoExec 0 [(0x0cf8#32, .pure)]
        (fun c im => c = cM ∧ im = imM) (fun c im => c = cN ∧ im = imM) :=
      hBr.conseq (fun _ _ h => h)
        (fun c im ⟨hc, hi⟩ => ⟨by simpa only [hcond, decide_eq_true_eq] using hc, hi⟩)
    rcases ih (by omega) (ofs + 4) (by omega) (by omega) cN imM hldB rfl rfl rfl rfl rfl rfl with
      ⟨cF, imF, heRest, hldF, hagRest, hrdRest, hntF, hnpF, hpcF, hspF⟩
    have hag1 : imemAgreeOutside im0 imM (987 + ofs / 4) (987 + ofs / 4 + 1) :=
      imemAgreeOutside_writeWord (by rw [c0_idx_toNat ofs (by omega) hal]; omega)
        (by rw [c0_idx_toNat ofs (by omega) hal]; omega) _
    have hAll := (hexB.trans hBr').trans heRest
    simp only [List.replicate_succ, List.flatten_cons, List.cons_append, List.nil_append] at hAll ⊢
    refine ⟨cF, imF, hAll, hldF, ?_, ?_, hntF, hnpF, hpcF, hspF⟩
    · intro idx hidx
      rw [hagRest idx (by omega), hag1 idx (by omega)]
    · simp only [readWords, List.cons.injEq]
      refine ⟨?_, ?_⟩
      · rw [hagRest _ (by rw [c0_idx_toNat ofs (by omega) hal]; omega)]
        exact drv_wr_eq _ _ _ _ rfl
      · rw [show c0Sp + BitVec.ofNat 32 ofs + 4#32 = c0Sp + BitVec.ofNat 32 (ofs + 4) from
          c0_bv32_add4 ofs (by omega)]
        exact hrdRest

/-! ## 5. Core 0 Init, Ladder Round & Ladder Loop (`0x0000 -> 0x0df8`) -/

private theorem c0_clamp_k_mem (im : Imem) (k : List (BitVec 32)) (hk : k.length = 8)
    (hkM : readWords im (c0Sp + 112#32) 8 = k) :
    let k0 := im.readWord ((c0Sp + 112#32).extractLsb' 2 10)
    let k7 := im.readWord ((c0Sp + 140#32).extractLsb' 2 10)
    let im' := (im.writeWord ((c0Sp + 112#32).extractLsb' 2 10) (k0 &&& 0xfffffff8#32)).writeWord
      ((c0Sp + 140#32).extractLsb' 2 10) (((k7 <<< 1).ushiftRight 1) ||| (1#32 <<< 30))
    readWords im' (c0Sp + 112#32) 8 = clampK4 k := by
  rcases k with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | ⟨w5, _ | ⟨w6, _ | ⟨w7,
    _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try (simp at hk; done)
  simp only [readWords, List.cons.injEq] at hkM ⊢
  rcases hkM with ⟨h0, h1, h2, h3, h4, h5, h6, h7, _⟩
  simp only [show c0Sp + 112#32 + 4#32 = c0Sp + 116#32 by decide,
    show c0Sp + 116#32 + 4#32 = c0Sp + 120#32 by decide,
    show c0Sp + 120#32 + 4#32 = c0Sp + 124#32 by decide,
    show c0Sp + 124#32 + 4#32 = c0Sp + 128#32 by decide,
    show c0Sp + 128#32 + 4#32 = c0Sp + 132#32 by decide,
    show c0Sp + 132#32 + 4#32 = c0Sp + 136#32 by decide,
    show c0Sp + 136#32 + 4#32 = c0Sp + 140#32 by decide] at h1 h2 h3 h4 h5 h6 h7 ⊢
  simp only [clampK4, List.cons.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  · rw [drv_wr_ne _ _ _ _ (by decide), drv_wr_eq _ _ _ _ rfl, h0]
  · rw [drv_wr_ne _ _ _ _ (by decide), drv_wr_ne _ _ _ _ (by decide), h1]
  · rw [drv_wr_ne _ _ _ _ (by decide), drv_wr_ne _ _ _ _ (by decide), h2]
  · rw [drv_wr_ne _ _ _ _ (by decide), drv_wr_ne _ _ _ _ (by decide), h3]
  · rw [drv_wr_ne _ _ _ _ (by decide), drv_wr_ne _ _ _ _ (by decide), h4]
  · rw [drv_wr_ne _ _ _ _ (by decide), drv_wr_ne _ _ _ _ (by decide), h5]
  · rw [drv_wr_ne _ _ _ _ (by decide), drv_wr_ne _ _ _ _ (by decide), h6]
  · rw [drv_wr_eq _ _ _ _ rfl, h7]

private theorem c0_clear_u_mem (im : Imem) (u : List (BitVec 32)) (hu : u.length = 8)
    (huM : readWords im (c0Sp + 80#32) 8 = u) :
    let u7 := im.readWord ((c0Sp + 108#32).extractLsb' 2 10)
    let im' := im.writeWord ((c0Sp + 108#32).extractLsb' 2 10) ((u7 <<< 1).ushiftRight 1)
    readWords im' (c0Sp + 80#32) 8 = clearU4 u := by
  rcases u with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | ⟨w5, _ | ⟨w6, _ | ⟨w7,
    _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try (simp at hu; done)
  simp only [readWords, List.cons.injEq] at huM ⊢
  rcases huM with ⟨h0, h1, h2, h3, h4, h5, h6, h7, _⟩
  simp only [show c0Sp + 80#32 + 4#32 = c0Sp + 84#32 by decide,
    show c0Sp + 84#32 + 4#32 = c0Sp + 88#32 by decide,
    show c0Sp + 88#32 + 4#32 = c0Sp + 92#32 by decide,
    show c0Sp + 92#32 + 4#32 = c0Sp + 96#32 by decide,
    show c0Sp + 96#32 + 4#32 = c0Sp + 100#32 by decide,
    show c0Sp + 100#32 + 4#32 = c0Sp + 104#32 by decide,
    show c0Sp + 104#32 + 4#32 = c0Sp + 108#32 by decide] at h1 h2 h3 h4 h5 h6 h7 ⊢
  simp only [clearU4, List.cons.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  · rw [drv_wr_ne _ _ _ _ (by decide), h0]
  · rw [drv_wr_ne _ _ _ _ (by decide), h1]
  · rw [drv_wr_ne _ _ _ _ (by decide), h2]
  · rw [drv_wr_ne _ _ _ _ (by decide), h3]
  · rw [drv_wr_ne _ _ _ _ (by decide), h4]
  · rw [drv_wr_ne _ _ _ _ (by decide), h5]
  · rw [drv_wr_ne _ _ _ _ (by decide), h6]
  · rw [drv_wr_eq _ _ _ _ rfl, h7]

public theorem c0_init_exec (k u : List (BitVec 32)) (hk : k.length = 8) (hu : u.length = 8)
    (c0 : BioCoreState) (im0 : Imem)
    (hload : coreImemLoaded 0 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x0000#32) :
    let k' := clampK4 k
    let u' := clearU4 u
    CoreIoExec 0 (c0InitTr k u)
      (fun c im => c = c0 ∧ im = im0)
      (fun c im =>
        coreImemLoaded 0 im ∧
        readWords im c0Sp 8 = (ladder4Init u').x2 ∧
        readWords im (c0Sp + 80#32) 8 = u' ∧
        readWords im (c0Sp + 112#32) 8 = k' ∧
        im.readWord ((c0Sp + 36#32).extractLsb' 2 10) = 30#32 ∧
        im.readWord ((c0Sp + 32#32).extractLsb' 2 10) = scalarBitMask k' 254 ∧
        im.readWord ((c0Sp + 40#32).extractLsb' 2 10) = 7#32 ∧
        im.readWord ((c0Sp + 44#32).extractLsb' 2 10) = drvKWord k' 254 ∧
        c.regs.X6 = c0X3WaitMask 254 ∧
        c.gpioMask = ((ladder4Init u').swap ^^^ scalarBitMask k' 254) ∧
        c.trapped = false ∧ c.pendingWb = none ∧
        c.pc = 0x0d18#32 ∧ c.regs.X2 = c0Sp) := by
  let k' := clampK4 k
  let u' := clearU4 u
  have hk' := drv_clampK4_len hk
  have hu' := drv_clearU4_len hu
  have hS := coreIoExec_of_slBlock4 0 1 0x0000 c0StartOps c0 im0 [] c0Drv_dec1.1
    hload hnt hnp hpc (by dsimp [SLBlock4Pre, c0StartOps, Mini4Pre]; exact ⟨trivial, trivial⟩)
  let cS := (evalSLBlock4 c0StartOps c0 im0 []).1
  have hS' : CoreIoExec 0 [(0x0000#32, .pure)]
      (fun c im => c = c0 ∧ im = im0) (fun c im => c = cS ∧ im = im0) := hS.1
  have hJ := coreIoExec_jal4_tgt 0 0x0004 .x0 3212 4 0x0008#32 0x0c90#32
    cS im0 c0Drv_dec1.2.1 (by decide) (by decide) hS.2.1 hS.2.2.2.1 hS.2.2.2.2
    (by dsimp only [cS, evalSLBlock4, c0StartOps, execMini4]; rw [hpc]; decide)
  let cJ : BioCoreState := { setSReg cS .x0 0x0008#32 with pc := 0x0c90#32 }
  have hcJ_sp : cJ.regs.X2 = 0x1000#32 := by
    dsimp only [cJ, cS, evalSLBlock4, c0StartOps, execMini4, evalImmOp4, setSReg, BioRegs.set]
    decide
  have hIH := coreIoExec_of_slBlock4 0 4 0x0c90 c0InitHeadOps cJ im0 [] c0Drv_dec1.2.2.1
    hS.2.1 hS.2.2.2.1 hS.2.2.2.2 rfl
    (by dsimp [SLBlock4Pre, c0InitHeadOps, Mini4Pre]; exact ⟨trivial, trivial, trivial, trivial,
      trivial⟩)
  let cIH := (evalSLBlock4 c0InitHeadOps cJ im0 []).1
  have hIH' : CoreIoExec 0 [(0x0c90#32, .pure), (0x0c94#32, .pure), (0x0c96#32, .pure),
      (0x0c98#32, .pure)] (fun c im => c = cJ ∧ im = im0) (fun c im => c = cIH ∧ im = im0) := hIH.1
  have hcIH_sp : cIH.regs.X2 = c0Sp := by
    dsimp only [cIH, evalSLBlock4, c0InitHeadOps, execMini4, evalImmOp4, getSReg, setSReg,
      BioRegs.get, BioRegs.set]; rw [hcJ_sp]; decide
  rcases c0_pop_ku_loop_exec 8 (Nat.le_refl 8) k u hk hu 0 (by decide) (by decide) cIH im0
    hIH.2.1 hIH.2.2.2.1 hIH.2.2.2.2
    (by dsimp only [cIH, evalSLBlock4, c0InitHeadOps, execMini4, cJ]; decide)
    hcIH_sp
    (by dsimp only [cIH, evalSLBlock4, c0InitHeadOps, execMini4, evalImmOp4, getSReg, setSReg,
      BioRegs.get, BioRegs.set]; rw [hcJ_sp]; decide)
    (by dsimp only [cIH, evalSLBlock4, c0InitHeadOps, execMini4, evalImmOp4, getSReg, setSReg,
      BioRegs.get, BioRegs.set]; rw [hcJ_sp]; decide)
    (by dsimp only [cIH, evalSLBlock4, c0InitHeadOps, execMini4, evalImmOp4, getSReg, setSReg,
      BioRegs.get, BioRegs.set]; decide) with
    ⟨c1, im1, hePop, hld1, _, hk1, hu1, hnt1, hnp1, hpc1, hsp1⟩
  have hEv := coreIoExec_of_slBlock4 0 2 0x0caa c0EvStartOps c1 im1 []
    c0Drv_dec1.2.2.2.2.2.1 hld1 hnt1 hnp1 hpc1
    (by dsimp [SLBlock4Pre, c0EvStartOps, Mini4Pre]; exact ⟨trivial, trivial, trivial⟩)
  let cEv := (evalSLBlock4 c0EvStartOps c1 im1 []).1
  have hEv' : CoreIoExec 0 [(0x0caa#32, .pure), (0x0cac#32, .evSet 1#24)]
      (fun c im => c = c1 ∧ im = im1) (fun c im => c = cEv ∧ im = im1) := hEv.1
  have hClk := coreIoExec_readClk4 0 0x0cae .x10 2 0x0cb0#32 cEv im1
    c0Drv_dec1.2.2.2.2.2.2 (by decide) hEv.2.1 hEv.2.2.2.1 hEv.2.2.2.2
    (by dsimp only [cEv, evalSLBlock4, c0EvStartOps, execMini4]; rw [hpc1]; decide)
  have hClk' : CoreIoExec 0 [(0x0cae#32, .readClk)]
      (fun c im => c = cEv ∧ im = im1)
      (fun c im => ∃ v, c = { setSReg cEv .x10 v with pc := 0x0cb0#32 } ∧ im = im1) :=
    hClk.conseq (fun _ _ h => h) (fun c im ⟨⟨v, hv⟩, hi⟩ => ⟨v, hv, hi⟩)
  have hAfterClk : ∀ clkVal : BitVec 32,
      let cA : BioCoreState := { setSReg cEv .x10 clkVal with pc := 0x0cb0#32 }
      let t0 : List (BitVec 32 × BioIoOp) :=
        [(0x0cb0#32, .pure), (0x0cb2#32, .pure), (0x0cb4#32, .pure), (0x0cb6#32, .pure),
         (0x0cb8#32, .pure), (0x0cba#32, .pure), (0x0cbc#32, .pure), (0x0cbe#32, .pure),
         (0x0cc0#32, .pure), (0x0cc2#32, .pure), (0x0cc4#32, .pure), (0x0cc6#32, .pure),
         (0x0cc8#32, .pure), (0x0cca#32, .pure), (0x0ccc#32, .pure), (0x0cce#32, .pure),
         (0x0cd0#32, .pure)]
      let t1 : List (BitVec 32 × BioIoOp) :=
        (u'.map fun w =>
          [(0x0cd2#32, .pure), (0x0cd4#32, .fifoPush 2 w), (0x0cd6#32, .fifoPush 3 w),
           (0x0cd8#32, .pure), (0x0cda#32, .pure), (0x0cdc#32, .pure)]).flatten
      let t2 : List (BitVec 32 × BioIoOp) := [(0x0cde#32, .pure)]
      let t3 : List (BitVec 32 × BioIoOp) :=
        (k'.map fun w =>
          [(0x0ce0#32, .pure), (0x0ce2#32, .fifoPush 1 w),
           (0x0ce4#32, .pure), (0x0ce6#32, .pure), (0x0ce8#32, .pure)]).flatten
      let t4 : List (BitVec 32 × BioIoOp) :=
        [(0x0cea#32, .pure), (0x0cec#32, .pure), (0x0cee#32, .pure)]
      let t5 : List (BitVec 32 × BioIoOp) :=
        (List.replicate 8 [(0x0cf0#32, .pure), (0x0cf4#32, .pure),
          (0x0cf6#32, .pure), (0x0cf8#32, .pure)]).flatten
      let t6 : List (BitVec 32 × BioIoOp) :=
        [(0x0cfa#32, .pure), (0x0cfc#32, .pure), (0x0cfe#32, .pure), (0x0d00#32, .pure),
         (0x0d04#32, .pure), (0x0d08#32, .pure), (0x0d0a#32, .pure), (0x0d0c#32, .pure),
         (0x0d0e#32, .pure), (0x0d10#32, .pure), (0x0d12#32, .pure), (0x0d14#32, .pure),
         (0x0d16#32, .pure)]
      CoreIoExec 0 (t0 ++ t1 ++ t2 ++ t3 ++ t4 ++ t5 ++ t6)
        (fun c im => c = cA ∧ im = im1)
        (fun c im =>
          coreImemLoaded 0 im ∧ readWords im c0Sp 8 = (ladder4Init u').x2 ∧
          readWords im (c0Sp + 80#32) 8 = u' ∧ readWords im (c0Sp + 112#32) 8 = k' ∧
          im.readWord ((c0Sp + 36#32).extractLsb' 2 10) = 30#32 ∧
          im.readWord ((c0Sp + 32#32).extractLsb' 2 10) = scalarBitMask k' 254 ∧
          im.readWord ((c0Sp + 40#32).extractLsb' 2 10) = 7#32 ∧
          im.readWord ((c0Sp + 44#32).extractLsb' 2 10) = drvKWord k' 254 ∧
          c.regs.X6 = c0X3WaitMask 254 ∧
          c.gpioMask = ((ladder4Init u').swap ^^^ scalarBitMask k' 254) ∧
          c.trapped = false ∧ c.pendingWb = none ∧
          c.pc = 0x0d18#32 ∧ c.regs.X2 = c0Sp) := by
    intro clkVal
    have hcA_sp : ({ setSReg cEv .x10 clkVal with pc :=
      0x0cb0#32 } : BioCoreState).regs.X2 = c0Sp := by
      dsimp only [cEv, evalSLBlock4, c0EvStartOps, execMini4, setSReg, BioRegs.set]; exact hsp1
    have hcA_nt : ({ setSReg cEv .x10 clkVal with pc :=
      0x0cb0#32 } : BioCoreState).trapped = false :=
      hEv.2.2.2.1
    have hcA_np : ({ setSReg cEv .x10 clkVal with pc :=
      0x0cb0#32 } : BioCoreState).pendingWb = none :=
      hEv.2.2.2.2
    have hcA_pc : ({ setSReg cEv .x10 clkVal with pc :=
      0x0cb0#32 } : BioCoreState).pc = 0x0cb0#32 := rfl
    generalize hcAEq : ({ setSReg cEv .x10 clkVal with pc :=
      0x0cb0#32 } : BioCoreState) = cA0 at hcA_sp hcA_nt hcA_np hcA_pc ⊢
    rcases cA0 with ⟨pcA, ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15⟩,
      gmA, emA, trA, pwA⟩
    dsimp only at hcA_sp hcA_nt hcA_np hcA_pc ⊢
    subst trA; subst pwA; subst pcA; subst hcA_sp
    let cA' : BioCoreState :=
      ⟨0x0cb0#32, ⟨a1, c0Sp, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15⟩,
       gmA, emA, false, none⟩
    have hClA := coreIoExec_of_slBlock4 0 7 0x0cb0 c0ClampAOps cA' im1 []
      c0Drv_dec2.1 hld1 rfl rfl rfl (by
        dsimp only [SLBlock4Pre, c0ClampAOps, Mini4Pre, execMini4, getSReg, setSReg,
          BioRegs.get, BioRegs.set, cA']
        exact ⟨c0_stack_ok 144 (by decide) (by decide), c0_local_ok 112 (by decide) (by decide),
          trivial, c0_stack_ok 112 (by decide) (by decide), c0_local_ok 140 (by decide) (by decide),
          trivial, trivial, trivial⟩)
    let cClA := (evalSLBlock4 c0ClampAOps cA' im1 []).1
    let im2a := (evalSLBlock4 c0ClampAOps cA' im1 []).2.1
    have hClA' : CoreIoExec 0 [(0x0cb0#32, .pure), (0x0cb2#32, .pure), (0x0cb4#32, .pure),
        (0x0cb6#32, .pure), (0x0cb8#32, .pure), (0x0cba#32, .pure), (0x0cbc#32, .pure)]
        (fun c im => c = cA' ∧ im = im1) (fun c im => c = cClA ∧ im = im2a) := hClA.1
    have hClB := coreIoExec_of_slBlock4 0 10 0x0cbe c0ClampBOps cClA im2a []
      c0Drv_dec2.2.1 hClA.2.1 hClA.2.2.2.1 hClA.2.2.2.2
      (by dsimp only [cClA, evalSLBlock4, c0ClampAOps, execMini4, cA']; decide)
      (by dsimp only [SLBlock4Pre, c0ClampBOps, Mini4Pre, execMini4, getSReg, setSReg,
            BioRegs.get, BioRegs.set, cClA, evalSLBlock4, c0ClampAOps, cA']
          exact ⟨trivial, trivial, trivial, c0_stack_ok 140 (by decide) (by decide),
            c0_local_ok 108 (by decide) (by decide), trivial, trivial,
            c0_stack_ok 108 (by decide) (by decide), trivial, trivial, trivial⟩)
    let cClB := (evalSLBlock4 c0ClampBOps cClA im2a []).1
    let im2 := (evalSLBlock4 c0ClampBOps cClA im2a []).2.1
    have hClB' : CoreIoExec 0 [(0x0cbe#32, .pure), (0x0cc0#32, .pure), (0x0cc2#32, .pure),
        (0x0cc4#32, .pure), (0x0cc6#32, .pure), (0x0cc8#32, .pure), (0x0cca#32, .pure),
        (0x0ccc#32, .pure), (0x0cce#32, .pure), (0x0cd0#32, .pure)]
        (fun c im => c = cClA ∧ im = im2a) (fun c im => c = cClB ∧ im = im2) := hClB.1
    have him2Eq : im2 =
        (((im1.writeWord ((c0Sp + 144#32).extractLsb' 2 10) a10).writeWord
          ((c0Sp + 112#32).extractLsb' 2 10)
          (im1.readWord ((c0Sp + 112#32).extractLsb' 2 10) &&& 0xfffffff8#32)).writeWord
          ((c0Sp + 140#32).extractLsb' 2 10)
          ((((im1.readWord ((c0Sp + 140#32).extractLsb' 2 10)) <<< 1).ushiftRight 1) |||
            (1#32 <<< 30))).writeWord
          ((c0Sp + 108#32).extractLsb' 2 10)
          (((im1.readWord ((c0Sp + 108#32).extractLsb' 2 10)) <<< 1).ushiftRight 1) := by
      dsimp only [im2, im2a, cClA, evalSLBlock4, c0ClampBOps, c0ClampAOps, execMini4, evalBinOp4,
        evalImmOp4, getSReg, setSReg, BioRegs.get, BioRegs.set, cA']
      have h144 : (144 : Int64).toBitVec.setWidth 32 = 144#32 := by decide
      have h112 : (112 : Int64).toBitVec.setWidth 32 = 112#32 := by decide
      have h140 : (140 : Int64).toBitVec.setWidth 32 = 140#32 := by decide
      have h108 : (108 : Int64).toBitVec.setWidth 32 = 108#32 := by decide
      have hm8 : (-8 : Int64).toBitVec.setWidth 32 = 0xfffffff8#32 := by decide
      have h1n : (1 : Int64).toBitVec.toNat = 1 := by decide
      have h30n : (30 : Int64).toBitVec.toNat = 30 := by decide
      have h1w : (1 : Int64).toBitVec.setWidth 32 = 1#32 := by decide
      simp only [h144, h112, h140, h108, hm8, h1n, h30n, h1w, BitVec.zero_add]
      rw [drv_wr_ne _ _ _ _ (by decide), drv_wr_ne _ _ _ _ (by decide),
        drv_wr_ne _ _ _ _ (by decide), drv_wr_ne _ _ _ _ (by decide),
        drv_wr_ne _ _ _ _ (by decide), drv_wr_ne _ _ _ _ (by decide)]
    have hk2 : readWords im2 (c0Sp + 112#32) 8 = k' := by
      rw [him2Eq]
      have hag0 : imemAgreeOutside im1 (im1.writeWord ((c0Sp +
        144#32).extractLsb' 2 10) a10) 1023 1024 :=
        imemAgreeOutside_writeWord (by decide) (by decide) _
      have hag1 : imemAgreeOutside
          (((im1.writeWord ((c0Sp + 144#32).extractLsb' 2 10) a10).writeWord
            ((c0Sp + 112#32).extractLsb' 2 10)
            (im1.readWord ((c0Sp + 112#32).extractLsb' 2 10) &&& 0xfffffff8#32)).writeWord
            ((c0Sp + 140#32).extractLsb' 2 10)
            ((((im1.readWord ((c0Sp + 140#32).extractLsb' 2 10)) <<< 1).ushiftRight 1) |||
              (1#32 <<< 30)))
          ((((im1.writeWord ((c0Sp + 144#32).extractLsb' 2 10) a10).writeWord
            ((c0Sp + 112#32).extractLsb' 2 10)
            (im1.readWord ((c0Sp + 112#32).extractLsb' 2 10) &&& 0xfffffff8#32)).writeWord
            ((c0Sp + 140#32).extractLsb' 2 10)
            ((((im1.readWord ((c0Sp + 140#32).extractLsb' 2 10)) <<< 1).ushiftRight 1) |||
              (1#32 <<< 30))).writeWord
            ((c0Sp + 108#32).extractLsb' 2 10)
            (((im1.readWord ((c0Sp + 108#32).extractLsb' 2 10)) <<< 1).ushiftRight 1))
          1014 1015 :=
        imemAgreeOutside_writeWord (by decide) (by decide) _
      rw [drv_readWords_eq_of_agree (by decide) (by decide) hag1 (by decide)]
      have h1 := c0_clamp_k_mem (im1.writeWord ((c0Sp + 144#32).extractLsb' 2 10) a10) k hk
        (by rw [drv_readWords_eq_of_agree (by decide) (by decide) hag0 (by decide)]; exact hk1)
      dsimp only at h1
      rw [drv_wr_ne _ _ _ _ (by decide), drv_wr_ne _ _ _ _ (by decide)] at h1
      exact h1
    have hu2 : readWords im2 (c0Sp + 80#32) 8 = u' := by
      rw [him2Eq]
      have h1022 : ((c0Sp + 140#32).extractLsb' 2 10).toNat = 1022 := by decide
      have h1015 : ((c0Sp + 112#32).extractLsb' 2 10).toNat = 1015 := by decide
      have h1023 : ((c0Sp + 144#32).extractLsb' 2 10).toNat = 1023 := by decide
      have hag1 : imemAgreeOutside im1
          (((im1.writeWord ((c0Sp + 144#32).extractLsb' 2 10) a10).writeWord
            ((c0Sp + 112#32).extractLsb' 2 10)
            (im1.readWord ((c0Sp + 112#32).extractLsb' 2 10) &&& 0xfffffff8#32)).writeWord
            ((c0Sp + 140#32).extractLsb' 2 10)
            ((((im1.readWord ((c0Sp + 140#32).extractLsb' 2 10)) <<< 1).ushiftRight 1) |||
              (1#32 <<< 30))) 1015 1024 := by
        intro idx hidx
        rw [drv_wr_ne _ _ _ _ (by
              simp only [beq_eq_false_iff_ne, ne_eq]
              intro h; rw [← h] at h1022; omega),
          drv_wr_ne _ _ _ _ (by
              simp only [beq_eq_false_iff_ne, ne_eq]
              intro h; rw [← h] at h1015; omega),
          drv_wr_ne _ _ _ _ (by
              simp only [beq_eq_false_iff_ne, ne_eq]
              intro h; rw [← h] at h1023; omega)]
      have h1 := c0_clear_u_mem
        (((im1.writeWord ((c0Sp + 144#32).extractLsb' 2 10) a10).writeWord
          ((c0Sp + 112#32).extractLsb' 2 10)
          (im1.readWord ((c0Sp + 112#32).extractLsb' 2 10) &&& 0xfffffff8#32)).writeWord
          ((c0Sp + 140#32).extractLsb' 2 10)
          ((((im1.readWord ((c0Sp + 140#32).extractLsb' 2 10)) <<< 1).ushiftRight 1) |||
            (1#32 <<< 30))) u hu
        (by rw [drv_readWords_eq_of_agree (by decide) (by decide) hag1 (by decide)]; exact hu1)
      dsimp only at h1
      rw [drv_wr_ne _ _ _ _ (by decide), drv_wr_ne _ _ _ _ (by decide),
        drv_wr_ne _ _ _ _ (by decide)] at h1
      exact h1
    rcases c0_send_u_loop_exec 8 (Nat.le_refl 8) u' hu' 0 (by decide) (by decide) cClB im2
      hClB.2.1 hClB.2.2.2.1 hClB.2.2.2.2
      (by dsimp only [cClB, cClA, evalSLBlock4, c0ClampBOps, c0ClampAOps, execMini4, cA']; decide)
      (by dsimp only [cClB, cClA, evalSLBlock4, c0ClampBOps, c0ClampAOps, execMini4, setSReg,
        BioRegs.set, cA'])
      (by dsimp only [cClB, cClA, evalSLBlock4, c0ClampBOps, c0ClampAOps, execMini4, evalImmOp4,
        getSReg, setSReg, BioRegs.get, BioRegs.set, cA']; decide)
      (by dsimp only [cClB, cClA, evalSLBlock4, c0ClampBOps, c0ClampAOps, execMini4, evalImmOp4,
        getSReg, setSReg, BioRegs.get, BioRegs.set, cA']; decide)
      hu2 with ⟨c2, heSU, hnt2, hnp2, hpc2, hsp2, hx10_2⟩
    have hSKH := coreIoExec_of_slBlock4 0 1 0x0cde c0SendKHeadOps c2 im2 []
      c0Drv_dec2.2.2.2.2.1 hClB.2.1 hnt2 hnp2 hpc2
      (by dsimp [SLBlock4Pre, c0SendKHeadOps, Mini4Pre]; exact ⟨trivial, trivial⟩)
    let cSKH := (evalSLBlock4 c0SendKHeadOps c2 im2 []).1
    have hSKH' : CoreIoExec 0 [(0x0cde#32, .pure)]
        (fun c im => c = c2 ∧ im = im2) (fun c im => c = cSKH ∧ im = im2) := hSKH.1
    rcases c0_send_k_loop_exec 8 (Nat.le_refl 8) k' hk' 0 (by decide) (by decide) cSKH im2
      hSKH.2.1 hSKH.2.2.2.1 hSKH.2.2.2.2
      (by dsimp only [cSKH, evalSLBlock4, c0SendKHeadOps, execMini4]; rw [hpc2]; decide)
      (by dsimp only [cSKH, evalSLBlock4, c0SendKHeadOps, execMini4, setSReg,
        BioRegs.set]; exact hsp2)
      (by dsimp only [cSKH, evalSLBlock4, c0SendKHeadOps, execMini4, setSReg, BioRegs.set]
          simpa using hx10_2)
      (by dsimp only [cSKH, evalSLBlock4, c0SendKHeadOps, execMini4, evalImmOp4, getSReg,
        setSReg, BioRegs.get, BioRegs.set]; decide)
      hk2 with ⟨c3, heSK, hnt3, hnp3, hpc3, hsp3⟩
    have hZH := coreIoExec_of_slBlock4 0 3 0x0cea c0ZeroHeadOps c3 im2 []
      c0Drv_dec3.1 hClB.2.1 hnt3 hnp3 hpc3
      (by dsimp [SLBlock4Pre, c0ZeroHeadOps, Mini4Pre]; exact ⟨trivial, trivial, trivial, trivial⟩)
    let cZH := (evalSLBlock4 c0ZeroHeadOps c3 im2 []).1
    have hZH' : CoreIoExec 0 [(0x0cea#32, .pure), (0x0cec#32, .pure), (0x0cee#32, .pure)]
        (fun c im => c = c3 ∧ im = im2) (fun c im => c = cZH ∧ im = im2) := hZH.1
    rcases c0_zero_loop_exec 8 (Nat.le_refl 8) 0 (by decide) (by decide) cZH im2
      hZH.2.1 hZH.2.2.2.1 hZH.2.2.2.2
      (by dsimp only [cZH, evalSLBlock4, c0ZeroHeadOps, execMini4]; rw [hpc3]; decide)
      (by
        dsimp only [cZH, evalSLBlock4, c0ZeroHeadOps, execMini4, setSReg, BioRegs.set]
        exact hsp3)
      (by
        dsimp only [cZH, evalSLBlock4, c0ZeroHeadOps, execMini4, evalBinOp4, getSReg, setSReg,
          BioRegs.get, BioRegs.set]
        rw [hsp3, BitVec.zero_add, show BitVec.ofNat 32 0 = 0#32 from rfl, BitVec.add_zero])
      (by
        dsimp only [cZH, evalSLBlock4, c0ZeroHeadOps, execMini4, evalImmOp4, getSReg, setSReg,
          BioRegs.get, BioRegs.set]
        decide) with
      ⟨c4, im3, heZ, hld3, hag23, hz3, hnt4, hnp4, hpc4, hsp4⟩
    have hInitTail : CoreIoExec 0
        [(0x0cfa#32, .pure), (0x0cfc#32, .pure), (0x0cfe#32, .pure), (0x0d00#32, .pure),
         (0x0d04#32, .pure), (0x0d08#32, .pure), (0x0d0a#32, .pure), (0x0d0c#32, .pure),
         (0x0d0e#32, .pure), (0x0d10#32, .pure), (0x0d12#32, .pure), (0x0d14#32, .pure),
         (0x0d16#32, .pure)]
        (fun c im => c = c4 ∧ im = im3)
        (fun c im =>
          coreImemLoaded 0 im ∧ readWords im c0Sp 8 = (ladder4Init u').x2 ∧
          readWords im (c0Sp + 80#32) 8 = u' ∧ readWords im (c0Sp + 112#32) 8 = k' ∧
          im.readWord ((c0Sp + 36#32).extractLsb' 2 10) = 30#32 ∧
          im.readWord ((c0Sp + 32#32).extractLsb' 2 10) = scalarBitMask k' 254 ∧
          im.readWord ((c0Sp + 40#32).extractLsb' 2 10) = 7#32 ∧
          im.readWord ((c0Sp + 44#32).extractLsb' 2 10) = drvKWord k' 254 ∧
          c.regs.X6 = c0X3WaitMask 254 ∧
          c.gpioMask = ((ladder4Init u').swap ^^^ scalarBitMask k' 254) ∧
          c.trapped = false ∧ c.pendingWb = none ∧
          c.pc = 0x0d18#32 ∧ c.regs.X2 = c0Sp) := by
      rcases c4 with ⟨pc4, ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15⟩,
        gm4, em4, tr4, pw4⟩
      dsimp only at hnt4 hnp4 hpc4 hsp4 ⊢
      subst tr4; subst pw4; subst pc4; subst hsp4
      let c4' : BioCoreState :=
        ⟨0x0cfa#32, ⟨b1, c0Sp, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15⟩,
         gm4, em4, false, none⟩
      have hTA := coreIoExec_of_slBlock4 0 6 0x0cfa c0InitTailAOps c4' im3 []
        c0Drv_dec3.2.2.2.1 hld3 rfl rfl rfl (by
          dsimp only [SLBlock4Pre, c0InitTailAOps, Mini4Pre, execMini4, getSReg, setSReg,
            BioRegs.get, BioRegs.set, c4']
          exact ⟨trivial, c0_stack_ok 0 (by decide) (by decide),
            c0_local_ok 140 (by decide) (by decide), trivial, trivial, trivial, trivial⟩)
      let cTA := (evalSLBlock4 c0InitTailAOps c4' im3 []).1
      let im4a := (evalSLBlock4 c0InitTailAOps c4' im3 []).2.1
      have hTB := coreIoExec_of_slBlock4 0 7 0x0d0a c0InitTailBOps cTA im4a []
        c0Drv_dec3.2.2.2.2.1 hTA.2.1 hTA.2.2.2.1 hTA.2.2.2.2
        (by dsimp only [cTA, evalSLBlock4, c0InitTailAOps, execMini4, c4']; decide)
        (by dsimp only [SLBlock4Pre, c0InitTailBOps, Mini4Pre, execMini4, getSReg, setSReg,
              BioRegs.get, BioRegs.set, cTA, evalSLBlock4, c0InitTailAOps, c4']
            exact ⟨c0_stack_ok 44 (by decide) (by decide), c0_stack_ok 32 (by decide) (by decide),
              trivial, c0_stack_ok 36 (by decide) (by decide), trivial,
              c0_stack_ok 40 (by decide) (by decide), trivial, trivial⟩)
      let cTB := (evalSLBlock4 c0InitTailBOps cTA im4a []).1
      let im4 := (evalSLBlock4 c0InitTailBOps cTA im4a []).2.1
      have hk3 : readWords im3 (c0Sp + 112#32) 8 = k' := by
        rw [drv_readWords_eq_of_agree (by decide) (by decide) hag23 (by decide), hk2]
      have hu3 : readWords im3 (c0Sp + 80#32) 8 = u' := by
        rw [drv_readWords_eq_of_agree (by decide) (by decide) hag23 (by decide), hu2]
      have hk7_3 : im3.readWord ((c0Sp + 140#32).extractLsb' 2 10) = k'.getD 7 0#32 := by
        have h := congrArg (fun l => l.getD 7 0#32) hk3
        simp only [readWords, BitVec.add_assoc, List.getD, List.getElem?_cons_succ,
          List.getElem?_cons_zero] at h
        simpa [show (112#32 : BitVec 32) + 4#32 + 4#32 + 4#32 + 4#32 + 4#32 + 4#32 + 4#32 =
          140#32 by
          decide] using h
      have h140eq : im4a.readWord ((c0Sp + 140#32).extractLsb' 2 10) = k'.getD 7 0#32 := by
        dsimp only [im4a, evalSLBlock4, c0InitTailAOps, execMini4, getSReg, setSReg,
          BioRegs.get, BioRegs.set, c4']
        rw [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero,
          drv_wr_ne _ _ _ _ (by decide), hk7_3]
      have hkw0 := drv_kWord_init k'
      have him4Eq : im4 =
          ((((im3.writeWord (c0Sp.extractLsb' 2 10) 1#32).writeWord
            ((c0Sp + 44#32).extractLsb' 2 10) (drvKWord k' 254)).writeWord
            ((c0Sp + 32#32).extractLsb' 2 10) (scalarBitMask k' 254)).writeWord
            ((c0Sp + 36#32).extractLsb' 2 10) 30#32).writeWord
            ((c0Sp + 40#32).extractLsb' 2 10) 7#32 := by
        dsimp only [im4, im4a, cTA, evalSLBlock4, c0InitTailBOps, c0InitTailAOps, execMini4,
          evalImmOp4, getSReg, setSReg, BioRegs.get, BioRegs.set, c4']
        rw [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero,
          show (140 : Int64).toBitVec.setWidth 32 = 140#32 from rfl,
          show (44 : Int64).toBitVec.setWidth 32 = 44#32 from rfl,
          show (32 : Int64).toBitVec.setWidth 32 = 32#32 from rfl,
          show (36 : Int64).toBitVec.setWidth 32 = 36#32 from rfl,
          show (40 : Int64).toBitVec.setWidth 32 = 40#32 from rfl,
          show (1 : Int64).toBitVec.setWidth 32 = 1#32 from rfl,
          show (30 : Int64).toBitVec.setWidth 32 = 30#32 from rfl,
          show (7 : Int64).toBitVec.setWidth 32 = 7#32 from rfl,
          show (1 : Int64).toBitVec.toNat = 1 by decide,
          show (31 : Int64).toBitVec.toNat = 31 by decide,
          BitVec.zero_add, drv_wr_ne _ _ _ _ (by decide), hk7_3, hkw0.1, hkw0.2]
        rfl
      have hagTail : imemAgreeOutside (im3.writeWord (c0Sp.extractLsb' 2 10) 1#32) im4 995 999 := by
        rw [him4Eq]
        exact (((imemAgreeOutside_writeWord (by decide) (by decide) _).trans
          (imemAgreeOutside_writeWord (by decide) (by decide) _)).trans
          (imemAgreeOutside_writeWord (by decide) (by decide) _)).trans
          (imemAgreeOutside_writeWord (by decide) (by decide) _)
      have hag34 : imemAgreeOutside im3 im4 987 999 :=
        (imemAgreeOutside_writeWord (by decide) (by decide) _).trans
          (fun idx hidx => hagTail idx (by omega))
      have hx2_4 : readWords im4 c0Sp 8 = (ladder4Init u').x2 := by
        have h1 : readWords (im3.writeWord (c0Sp.extractLsb' 2 10) 1#32) c0Sp 8 =
            [1#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32] := by
          have hz3' : readWords im3 c0Sp 8 = List.replicate 8 0#32 := by
            simpa [BitVec.add_zero] using hz3
          simp only [readWords, List.replicate, BitVec.add_assoc, List.cons.injEq] at hz3' ⊢
          rcases hz3' with ⟨_, h1, h2, h3, h4, h5, h6, h7, _⟩
          exact ⟨drv_wr_eq _ _ _ _ rfl, by rw [drv_wr_ne _ _ _ _ (by decide), h1],
            by rw [drv_wr_ne _ _ _ _ (by decide), h2], by rw [drv_wr_ne _ _ _ _ (by decide), h3],
            by rw [drv_wr_ne _ _ _ _ (by decide), h4], by rw [drv_wr_ne _ _ _ _ (by decide), h5],
            by rw [drv_wr_ne _ _ _ _ (by decide), h6], by rw [drv_wr_ne _ _ _ _ (by decide), h7],
              trivial⟩
        rw [drv_readWords_eq_of_agree (by decide) (by decide) hagTail (by decide), h1]; rfl
      have hu4 : readWords im4 (c0Sp + 80#32) 8 = u' := by
        rw [drv_readWords_eq_of_agree (by decide) (by decide) hag34 (by decide), hu3]
      have hk4 : readWords im4 (c0Sp + 112#32) 8 = k' := by
        rw [drv_readWords_eq_of_agree (by decide) (by decide) hag34 (by decide), hk3]
      have hbi4 : im4.readWord ((c0Sp + 36#32).extractLsb' 2 10) = 30#32 := by
        rw [him4Eq, drv_wr_ne _ _ _ _ (by decide), drv_wr_eq _ _ _ _ rfl]
      have hsw4 : im4.readWord ((c0Sp + 32#32).extractLsb' 2 10) = scalarBitMask k' 254 := by
        rw [him4Eq, drv_wr_ne _ _ _ _ (by decide), drv_wr_ne _ _ _ _ (by decide),
          drv_wr_eq _ _ _ _ rfl]
      have hwi4 : im4.readWord ((c0Sp + 40#32).extractLsb' 2 10) = 7#32 := by
        rw [him4Eq, drv_wr_eq _ _ _ _ rfl]
      have hkw4 : im4.readWord ((c0Sp + 44#32).extractLsb' 2 10) = drvKWord k' 254 := by
        rw [him4Eq, drv_wr_ne _ _ _ _ (by decide), drv_wr_ne _ _ _ _ (by decide),
          drv_wr_ne _ _ _ _ (by decide), drv_wr_eq _ _ _ _ rfl]
      have hTB_gm : cTB.gpioMask = ((ladder4Init u').swap ^^^ scalarBitMask k' 254) := by
        dsimp only [cTB, cTA, evalSLBlock4, c0InitTailBOps, c0InitTailAOps, execMini4, evalImmOp4,
          getSReg, setSReg, BioRegs.get, BioRegs.set, c4', ladder4Init]
        rw [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero,
          show (140 : Int64).toBitVec.setWidth 32 = 140#32 from rfl,
          show (1 : Int64).toBitVec.toNat = 1 by decide,
          show (31 : Int64).toBitVec.toNat = 31 by decide,
          drv_wr_ne _ _ _ _ (by decide), hk7_3, hkw0.1, BitVec.zero_xor]
      have hTB_x6 : cTB.regs.X6 = c0X3WaitMask 254 := by
        dsimp only [cTB, cTA, evalSLBlock4, c0InitTailBOps, c0InitTailAOps, execMini4,
          evalImmOp4, getSReg, setSReg, BioRegs.get, BioRegs.set, c4', c0X3WaitMask]; decide
      have hTB_pc : cTB.pc = 0x0d18#32 := by
        dsimp only [cTB, cTA, evalSLBlock4, c0InitTailBOps, c0InitTailAOps, execMini4, c4']; decide
      have hTB_sp : cTB.regs.X2 = c0Sp := by
        dsimp only [cTB, cTA, evalSLBlock4, c0InitTailBOps, c0InitTailAOps, execMini4, setSReg,
          BioRegs.set, c4']
      exact (hTA.1.trans hTB.1).conseq (fun _ _ h => h) fun c im ⟨hc, hi⟩ => by
        subst hc; subst hi
        exact ⟨hTB.2.1, hx2_4, hu4, hk4, hbi4, hsw4, hwi4, hkw4, hTB_x6, hTB_gm,
          hTB.2.2.2.1, hTB.2.2.2.2, hTB_pc, hTB_sp⟩
    have hAAll := (((((hClA'.trans hClB').trans heSU).trans hSKH').trans heSK).trans hZH').trans
      (heZ.trans hInitTail)
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using hAAll
  have hTail := coreIoExec_exists_left hAfterClk
  have hFull := ((((hS'.trans hJ).trans hIH').trans hePop).trans hEv').trans (hClk'.trans hTail)
  simpa only [c0InitTr, List.append_assoc, List.cons_append, List.nil_append] using hFull

private theorem c0_push_aa_exec (aa : List (BitVec 32)) (haa : aa.length = 8)
    (c0 : BioCoreState) (im0 : Imem)
    (hld : coreImemLoaded 0 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x0d6c#32) (hsp : c0.regs.X2 = c0Sp)
    (haaM : readWords im0 (c0Sp + 48#32) 8 = aa) :
    ∃ c1 : BioCoreState,
      CoreIoExec 0 (c0PushAaTr aa)
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im0) ∧
      c1.trapped = false ∧ c1.pendingWb = none ∧
      c1.pc = 0x0d8e#32 ∧ c1.regs.X2 = c0Sp := by
  rcases aa with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7,
    _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try (simp at haa; done)
  simp only [readWords, List.cons.injEq] at haaM
  rcases haaM with ⟨h0, h1, h2, h3, h4, h5, h6, h7, _⟩
  simp only [show c0Sp + 48#32 + 4#32 = c0Sp + 52#32 by decide,
    show c0Sp + 52#32 + 4#32 = c0Sp + 56#32 by decide,
    show c0Sp + 56#32 + 4#32 = c0Sp + 60#32 by decide,
    show c0Sp + 60#32 + 4#32 = c0Sp + 64#32 by decide,
    show c0Sp + 64#32 + 4#32 = c0Sp + 68#32 by decide,
    show c0Sp + 68#32 + 4#32 = c0Sp + 72#32 by decide,
    show c0Sp + 72#32 + 4#32 = c0Sp + 76#32 by decide] at h1 h2 h3 h4 h5 h6 h7
  rcases c0 with ⟨pc', ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  dsimp only at hnt hnp hpc hsp ⊢
  subst tr; subst pw; subst pc'; subst hsp
  let c0' : BioCoreState :=
    ⟨0x0d6c#32, ⟨x1, c0Sp, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
     gm, em, false, none⟩
  have hA := coreIoExec_of_slBlock4 0 9 0x0d6c c0PushAaAOps c0' im0 []
    c0Drv_dec4.2.1 hld rfl rfl rfl (by
      dsimp only [SLBlock4Pre, c0PushAaAOps, Mini4Pre, execMini4, evalImmOp4, getSReg, setSReg,
        BioRegs.get, BioRegs.set, c0']
      rw [show (48 : Int64).toBitVec.setWidth 32 = 48#32 from rfl,
        show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero,
        show (4 : Int64).toBitVec.setWidth 32 = 4#32 from rfl,
        show (8 : Int64).toBitVec.setWidth 32 = 8#32 from rfl,
        show (12 : Int64).toBitVec.setWidth 32 = 12#32 from rfl,
        BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc,
        show (48#32 : BitVec 32) + 4#32 = 52#32 by decide,
        show (48#32 : BitVec 32) + 8#32 = 56#32 by decide,
        show (48#32 : BitVec 32) + 12#32 = 60#32 by decide]
      exact ⟨trivial, c0_local_ok 48 (by decide) (by decide), trivial,
        c0_local_ok 52 (by decide) (by decide), trivial,
        c0_local_ok 56 (by decide) (by decide), trivial,
        c0_local_ok 60 (by decide) (by decide), trivial, trivial⟩)
  let cA := (evalSLBlock4 c0PushAaAOps c0' im0 []).1
  have hB := coreIoExec_of_slBlock4 0 8 0x0d7e c0PushAaBOps cA im0 []
    c0Drv_dec4.2.2.1 hA.2.1 hA.2.2.2.1 hA.2.2.2.2
    (by dsimp only [cA, evalSLBlock4, c0PushAaAOps, execMini4, c0']; decide)
    (by dsimp only [SLBlock4Pre, c0PushAaBOps, Mini4Pre, execMini4, evalImmOp4, getSReg, setSReg,
          BioRegs.get, BioRegs.set, cA, evalSLBlock4, c0PushAaAOps, c0']
        rw [show (48 : Int64).toBitVec.setWidth 32 = 48#32 from rfl,
          show (16 : Int64).toBitVec.setWidth 32 = 16#32 from rfl,
          show (20 : Int64).toBitVec.setWidth 32 = 20#32 from rfl,
          show (24 : Int64).toBitVec.setWidth 32 = 24#32 from rfl,
          show (28 : Int64).toBitVec.setWidth 32 = 28#32 from rfl,
          BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc,
          show (48#32 : BitVec 32) + 16#32 = 64#32 by decide,
          show (48#32 : BitVec 32) + 20#32 = 68#32 by decide,
          show (48#32 : BitVec 32) + 24#32 = 72#32 by decide,
          show (48#32 : BitVec 32) + 28#32 = 76#32 by decide]
        exact ⟨c0_local_ok 64 (by decide) (by decide), trivial,
          c0_local_ok 68 (by decide) (by decide), trivial,
          c0_local_ok 72 (by decide) (by decide), trivial,
          c0_local_ok 76 (by decide) (by decide), trivial, trivial⟩)
  let cB := (evalSLBlock4 c0PushAaBOps cA im0 []).1
  have htr : (evalSLBlock4 c0PushAaAOps c0' im0 []).2.2.2 ++
      (evalSLBlock4 c0PushAaBOps cA im0 []).2.2.2 =
      c0PushAaTr [a0, a1, a2, a3, a4, a5, a6, a7] := by
    dsimp only [cA, evalSLBlock4, c0PushAaAOps, c0PushAaBOps, execMini4, evalImmOp4, getSReg,
      setSReg, BioRegs.get, BioRegs.set, c0', c0PushAaTr, List.getD]
    rw [show (48 : Int64).toBitVec.setWidth 32 = 48#32 from rfl,
      show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero,
      show (4 : Int64).toBitVec.setWidth 32 = 4#32 from rfl,
      show (8 : Int64).toBitVec.setWidth 32 = 8#32 from rfl,
      show (12 : Int64).toBitVec.setWidth 32 = 12#32 from rfl,
      show (16 : Int64).toBitVec.setWidth 32 = 16#32 from rfl,
      show (20 : Int64).toBitVec.setWidth 32 = 20#32 from rfl,
      show (24 : Int64).toBitVec.setWidth 32 = 24#32 from rfl,
      show (28 : Int64).toBitVec.setWidth 32 = 28#32 from rfl,
      show c0Sp + 48#32 + 4#32 = c0Sp + 52#32 by decide,
      show c0Sp + 48#32 + 8#32 = c0Sp + 56#32 by decide,
      show c0Sp + 48#32 + 12#32 = c0Sp + 60#32 by decide,
      show c0Sp + 48#32 + 16#32 = c0Sp + 64#32 by decide,
      show c0Sp + 48#32 + 20#32 = c0Sp + 68#32 by decide,
      show c0Sp + 48#32 + 24#32 = c0Sp + 72#32 by decide,
      show c0Sp + 48#32 + 28#32 = c0Sp + 76#32 by decide,
      h0, h1, h2, h3, h4, h5, h6, h7]
    rfl
  exact ⟨cB, htr ▸ (hA.1.trans hB.1), hB.2.2.2.1, hB.2.2.2.2,
    by dsimp only [cB, cA, evalSLBlock4, c0PushAaBOps, c0PushAaAOps, execMini4, c0']; decide,
    by dsimp only [cB, cA, evalSLBlock4, c0PushAaBOps, c0PushAaAOps, execMini4, setSReg,
      BioRegs.set, c0']⟩

private theorem c0_slt_zero_of_lt (n : Nat) (h : n < 32) :
    (BitVec.ofNat 32 n).slt 0#32 = false := by
  rw [BitVec.slt_eq_decide]
  simp only [decide_eq_false_iff_not, BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega)]
  simp only [show 2 * n < 2 ^ 32 by omega, ↓reduceIte]; omega

private theorem c0_sh_wait_branch (iter : Nat) (k' : List (BitVec 32))
    (cW : BioCoreState) (im0 imW : Imem)
    (hldW : coreImemLoaded 0 imW) (hagW : imemAgreeOutside im0 imW 995 999)
    (hntW : cW.trapped = false) (hnpW : cW.pendingWb = none) (hpcW : cW.pc = 0x0df0#32)
    (hspW : cW.regs.X2 = c0Sp) (hemW : cW.eventMask = c0BarWaitMask iter)
    (hx10W : cW.regs.X10 = (if 0 < iter then 0#32 else 0xffffffff#32))
    (hposW : 0 < iter →
      imW.readWord ((c0Sp + 36#32).extractLsb' 2 10) = BitVec.ofNat 32 ((iter - 1) % 32) ∧
      imW.readWord ((c0Sp + 32#32).extractLsb' 2 10) = scalarBitMask k' (iter - 1) ∧
      imW.readWord ((c0Sp + 40#32).extractLsb' 2 10) = BitVec.ofNat 32 ((iter - 1) / 32) ∧
      imW.readWord ((c0Sp + 44#32).extractLsb' 2 10) = drvKWord k' (iter - 1) ∧
      cW.regs.X6 = c0X3WaitMask (iter - 1) ∧
      cW.gpioMask = (scalarBitMask k' iter ^^^ scalarBitMask k' (iter - 1)))
    (h0W : iter = 0 → imW.readWord ((c0Sp + 32#32).extractLsb' 2 10) = scalarBitMask k' 0) :
    CoreIoExec 0 [(0x0df0#32, .evWait (c0BarWaitMask iter)), (0x0df4#32, .pure)]
      (fun c im => c = cW ∧ im = imW)
      (fun c im =>
        coreImemLoaded 0 im ∧ imemAgreeOutside im0 im 995 999 ∧
        (0 < iter →
          im.readWord ((c0Sp + 36#32).extractLsb' 2 10) = BitVec.ofNat 32 ((iter - 1) % 32) ∧
          im.readWord ((c0Sp + 32#32).extractLsb' 2 10) = scalarBitMask k' (iter - 1) ∧
          im.readWord ((c0Sp + 40#32).extractLsb' 2 10) = BitVec.ofNat 32 ((iter - 1) / 32) ∧
          im.readWord ((c0Sp + 44#32).extractLsb' 2 10) = drvKWord k' (iter - 1) ∧
          c.regs.X6 = c0X3WaitMask (iter - 1) ∧
          c.gpioMask = (scalarBitMask k' iter ^^^ scalarBitMask k' (iter - 1))) ∧
        (iter = 0 → im.readWord ((c0Sp + 32#32).extractLsb' 2 10) = scalarBitMask k' 0) ∧
        c.trapped = false ∧ c.pendingWb = none ∧
        c.pc = (if 0 < iter then 0x0d18#32 else 0x0df8#32) ∧ c.regs.X2 = c0Sp) := by
  have hEW := coreIoExec_evWait4 0 0x0df0 .x11 4 0x0df4#32 cW imW c0Drv_dec5.2.2.2.2.2.2.1
    (by decide) (by rw [hemW]; unfold c0BarWaitMask; split <;> decide) hldW hntW hnpW hpcW
  rw [hemW] at hEW
  have hEW' : CoreIoExec 0 [(0x0df0#32, .evWait (c0BarWaitMask iter))]
      (fun c im => c = cW ∧ im = imW)
      (fun c im => ∃ v, c = { setSReg cW .x11 v with pc := 0x0df4#32 } ∧ im = imW) :=
    hEW.conseq (fun _ _ h => h) (fun c im ⟨⟨v, hv⟩, hi⟩ => ⟨v, hv, hi⟩)
  have hAfter : ∀ evVal : BitVec 32,
      let cE : BioCoreState := { setSReg cW .x11 evVal with pc := 0x0df4#32 }
      CoreIoExec 0 [(0x0df4#32, .pure)] (fun c im => c = cE ∧ im = imW)
        (fun c im =>
          coreImemLoaded 0 im ∧ imemAgreeOutside im0 im 995 999 ∧
          (0 < iter →
            im.readWord ((c0Sp + 36#32).extractLsb' 2 10) = BitVec.ofNat 32 ((iter - 1) % 32) ∧
            im.readWord ((c0Sp + 32#32).extractLsb' 2 10) = scalarBitMask k' (iter - 1) ∧
            im.readWord ((c0Sp + 40#32).extractLsb' 2 10) = BitVec.ofNat 32 ((iter - 1) / 32) ∧
            im.readWord ((c0Sp + 44#32).extractLsb' 2 10) = drvKWord k' (iter - 1) ∧
            c.regs.X6 = c0X3WaitMask (iter - 1) ∧
            c.gpioMask = (scalarBitMask k' iter ^^^ scalarBitMask k' (iter - 1))) ∧
          (iter = 0 → im.readWord ((c0Sp + 32#32).extractLsb' 2 10) = scalarBitMask k' 0) ∧
          c.trapped = false ∧ c.pendingWb = none ∧
          c.pc = (if 0 < iter then 0x0d18#32 else 0x0df8#32) ∧ c.regs.X2 = c0Sp) := by
    intro evVal
    let cE : BioCoreState := { setSReg cW .x11 evVal with pc := 0x0df4#32 }
    have hBrE := coreIoExec_branch4_tgt 0 0x0df4 3 .x10 .x0 (-220) 4 0x0d18#32 0x0df8#32
      cE imW c0Drv_dec5.2.2.2.2.2.2.2 (by decide) (by decide) hldW hntW hnpW rfl
    refine hBrE.conseq (fun _ _ h => h) fun c im ⟨hc, hi⟩ => ?_
    subst hc; subst hi
    have hge : (!(getSReg cE .x10).slt (getSReg cE .x0)) = decide (0 < iter) := by
      change (!cW.regs.X10.slt 0#32) = decide (0 < iter)
      rw [hx10W]; by_cases hp : 0 < iter <;> simp [hp] <;> decide
    refine ⟨hldW, hagW, fun hp => by
        dsimp only [cE, setSReg, BioRegs.set]; exact hposW hp,
      h0W, hntW, hnpW, ?_, by dsimp only [cE, setSReg, BioRegs.set]; exact hspW⟩
    change (if (!(getSReg cE .x10).slt (getSReg cE .x0)) = true then 0x0d18#32 else 0x0df8#32) = _
    rw [hge]; by_cases hp : 0 < iter <;> simp [hp]
  simpa only [List.cons_append, List.nil_append] using hEW'.trans (coreIoExec_exists_left hAfter)

private theorem c0_sh_shift_bit (iter : Nat) (hiter : iter < 255) (hpos : 0 < iter)
    (k' : List (BitVec 32)) (cS : BioCoreState) (im0 imS : Imem)
    (hldS : coreImemLoaded 0 imS) (hagS : imemAgreeOutside im0 imS 995 999)
    (hntS : cS.trapped = false) (hnpS : cS.pendingWb = none) (hpcS : cS.pc = 0x0dd8#32)
    (hspS : cS.regs.X2 = c0Sp) (hemS : cS.eventMask = c0BarWaitMask iter)
    (hx6S : cS.regs.X6 = c0X3WaitMask (iter - 1))
    (hbiS : imS.readWord ((c0Sp + 36#32).extractLsb' 2 10) = BitVec.ofNat 32 ((iter - 1) % 32))
    (hswS : imS.readWord ((c0Sp + 32#32).extractLsb' 2 10) = scalarBitMask k' iter)
    (hwiS : imS.readWord ((c0Sp + 40#32).extractLsb' 2 10) = BitVec.ofNat 32 ((iter - 1) / 32))
    (hkwS : imS.readWord ((c0Sp + 44#32).extractLsb' 2 10) =
      (if iter % 32 = 0 then k'.getD ((iter - 1) / 32) 0#32 else drvKWord k' iter)) :
    CoreIoExec 0
      [(0x0dd8#32, .pure), (0x0ddc#32, .pure), (0x0de0#32, .pure), (0x0de2#32, .pure),
       (0x0de4#32, .pure), (0x0de8#32, .pure), (0x0dec#32, .pure), (0x0dee#32, .pure),
       (0x0df0#32, .evWait (c0BarWaitMask iter)), (0x0df4#32, .pure)]
      (fun c im => c = cS ∧ im = imS)
      (fun c im =>
        coreImemLoaded 0 im ∧ imemAgreeOutside im0 im 995 999 ∧
        (0 < iter →
          im.readWord ((c0Sp + 36#32).extractLsb' 2 10) = BitVec.ofNat 32 ((iter - 1) % 32) ∧
          im.readWord ((c0Sp + 32#32).extractLsb' 2 10) = scalarBitMask k' (iter - 1) ∧
          im.readWord ((c0Sp + 40#32).extractLsb' 2 10) = BitVec.ofNat 32 ((iter - 1) / 32) ∧
          im.readWord ((c0Sp + 44#32).extractLsb' 2 10) = drvKWord k' (iter - 1) ∧
          c.regs.X6 = c0X3WaitMask (iter - 1) ∧
          c.gpioMask = (scalarBitMask k' iter ^^^ scalarBitMask k' (iter - 1))) ∧
        (iter = 0 → im.readWord ((c0Sp + 32#32).extractLsb' 2 10) = scalarBitMask k' 0) ∧
        c.trapped = false ∧ c.pendingWb = none ∧
        c.pc = (if 0 < iter then 0x0d18#32 else 0x0df8#32) ∧ c.regs.X2 = c0Sp) := by
  rcases cS with ⟨pcS, ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15⟩,
    gmS, emS, trS, pwS⟩
  dsimp only at hntS hnpS hpcS hspS hemS hx6S ⊢
  subst trS; subst pwS; subst pcS; subst hspS; subst hemS; subst hx6S
  let cS' : BioCoreState :=
    ⟨0x0dd8#32, ⟨s1, c0Sp, s3, s4, s5, c0X3WaitMask (iter - 1), s7, s8, s9, s10, s11, s12,
      s13, s14, s15⟩, gmS, c0BarWaitMask iter, false, none⟩
  have hB := coreIoExec_of_slBlock4 0 8 0x0dd8 c0ShBitOps cS' imS []
    c0Drv_dec5.2.2.2.2.2.1 hldS rfl rfl rfl (by
      dsimp only [SLBlock4Pre, c0ShBitOps, Mini4Pre, execMini4, getSReg, setSReg,
        BioRegs.get, BioRegs.set, cS']
      exact ⟨c0_local_ok 44 (by decide) (by decide), trivial, trivial,
        c0_stack_ok 44 (by decide) (by decide), c0_local_ok 32 (by decide) (by decide),
        trivial, c0_stack_ok 32 (by decide) (by decide), trivial, trivial⟩)
  let cB := (evalSLBlock4 c0ShBitOps cS' imS []).1
  let imB := (evalSLBlock4 c0ShBitOps cS' imS []).2.1
  have hkwStep := drv_kWord_step k' iter hpos (by omega)
  dsimp only at hkwStep
  have hkwSrc : imS.readWord ((c0Sp + 44#32).extractLsb' 2 10) =
      (if iter % 32 = 0 then k'.getD (iter / 32 - 1) 0#32 else drvKWord k' iter) := by
    rw [hkwS]; by_cases h32 : iter % 32 = 0
    · simp only [h32, ↓reduceIte, show (iter - 1) / 32 = iter / 32 - 1 by omega]
    · simp only [h32, ↓reduceIte]
  have hsrai : (imS.readWord ((c0Sp + 44#32).extractLsb' 2 10)).sshiftRight 31 =
      scalarBitMask k' (iter - 1) := by rw [hkwSrc]; exact hkwStep.1
  have hsll : (imS.readWord ((c0Sp + 44#32).extractLsb' 2 10)) <<< 1 =
      drvKWord k' (iter - 1) := by rw [hkwSrc]; exact hkwStep.2
  have himBEq : imB = (imS.writeWord ((c0Sp + 44#32).extractLsb' 2 10) (drvKWord k' (iter -
    1))).writeWord
      ((c0Sp + 32#32).extractLsb' 2 10) (scalarBitMask k' (iter - 1)) := by
    dsimp only [imB, evalSLBlock4, c0ShBitOps, execMini4, evalImmOp4, getSReg, setSReg,
      BioRegs.get, BioRegs.set, cS']
    rw [show (44 : Int64).toBitVec.setWidth 32 = 44#32 from rfl,
      show (32 : Int64).toBitVec.setWidth 32 = 32#32 from rfl,
      show (31 : Int64).toBitVec.toNat = 31 by decide,
      show (1 : Int64).toBitVec.toNat = 1 by decide, hsrai, hsll]
  have h995 : ((c0Sp + 32#32).extractLsb' 2 10).toNat = 995 := by decide
  have h998 : ((c0Sp + 44#32).extractLsb' 2 10).toNat = 998 := by decide
  have hagSB : imemAgreeOutside imS imB 995 999 := by
    rw [himBEq]; intro idx hidx
    rw [drv_wr_ne _ _ _ _ (by
          simp only [beq_eq_false_iff_ne, ne_eq]
          intro h; rw [← h] at h995; omega),
      drv_wr_ne _ _ _ _ (by
          simp only [beq_eq_false_iff_ne, ne_eq]
          intro h; rw [← h] at h998; omega)]
  have hWB := c0_sh_wait_branch iter k' cB im0 imB hB.2.1 (hagS.trans hagSB) hB.2.2.2.1 hB.2.2.2.2
    (by dsimp only [cB, evalSLBlock4, c0ShBitOps, execMini4, cS']; decide)
    (by dsimp only [cB, evalSLBlock4, c0ShBitOps, execMini4, setSReg, BioRegs.set, cS'])
    (by dsimp only [cB, evalSLBlock4, c0ShBitOps, execMini4, setSReg, BioRegs.set, cS'])
    (by simp only [hpos, ↓reduceIte]
        dsimp only [cB, evalSLBlock4, c0ShBitOps, execMini4, evalImmOp4, getSReg, setSReg,
          BioRegs.get, BioRegs.set, cS']; decide)
    (fun _ => ⟨by rw [himBEq, drv_wr_ne _ _ _ _ (by decide), drv_wr_ne _ _ _ _ (by decide), hbiS],
      by rw [himBEq, drv_wr_eq _ _ _ _ rfl],
      by rw [himBEq, drv_wr_ne _ _ _ _ (by decide), drv_wr_ne _ _ _ _ (by decide), hwiS],
      by rw [himBEq, drv_wr_ne _ _ _ _ (by decide), drv_wr_eq _ _ _ _ rfl],
      by dsimp only [cB, evalSLBlock4, c0ShBitOps, execMini4, setSReg, BioRegs.set, cS'],
      by dsimp only [cB, evalSLBlock4, c0ShBitOps, execMini4, evalBinOp4, evalImmOp4, getSReg,
           setSReg, BioRegs.get, BioRegs.set, cS']
         rw [show (44 : Int64).toBitVec.setWidth 32 = 44#32 from rfl,
           show (32 : Int64).toBitVec.setWidth 32 = 32#32 from rfl,
           show (31 : Int64).toBitVec.toNat = 31 by decide,
           drv_wr_ne _ _ _ _ (by decide), hswS, hsrai]⟩)
    (fun hz => absurd hz (by omega))
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using hB.1.trans hWB

private theorem c0_sh_reload_block (iter : Nat) (hiter : iter < 255) (hpos : 0 < iter)
    (hmod0 : iter % 32 = 0) (k' : List (BitVec 32))
    (cRL : BioCoreState) (im0 imH : Imem)
    (hldH : coreImemLoaded 0 imH) (hag0H : imemAgreeOutside im0 imH 995 999)
    (hkM : readWords im0 (c0Sp + 112#32) 8 = k')
    (hswM : imH.readWord ((c0Sp + 32#32).extractLsb' 2 10) = scalarBitMask k' iter)
    (hnt : cRL.trapped = false) (hnp : cRL.pendingWb = none) (hpc : cRL.pc = 0x0dc8#32)
    (hsp : cRL.regs.X2 = c0Sp) (hem : cRL.eventMask = c0BarWaitMask iter)
    (hx6 : cRL.regs.X6 = c0X3WaitMask (iter - 1))
    (hx10 : cRL.regs.X10 = BitVec.ofNat 32 ((iter - 1) / 32)) :
    CoreIoExec 0
      [(0x0dc8#32, .pure), (0x0dca#32, .pure), (0x0dcc#32, .pure), (0x0dce#32, .pure),
       (0x0dd0#32, .pure), (0x0dd2#32, .pure), (0x0dd4#32, .pure), (0x0dd6#32, .pure),
       (0x0dd8#32, .pure), (0x0ddc#32, .pure), (0x0de0#32, .pure), (0x0de2#32, .pure),
       (0x0de4#32, .pure), (0x0de8#32, .pure), (0x0dec#32, .pure), (0x0dee#32, .pure),
       (0x0df0#32, .evWait (c0BarWaitMask iter)), (0x0df4#32, .pure)]
      (fun c im => c = cRL ∧ im = imH)
      (fun c im =>
        coreImemLoaded 0 im ∧ imemAgreeOutside im0 im 995 999 ∧
        (0 < iter →
          im.readWord ((c0Sp + 36#32).extractLsb' 2 10) = BitVec.ofNat 32 ((iter - 1) % 32) ∧
          im.readWord ((c0Sp + 32#32).extractLsb' 2 10) = scalarBitMask k' (iter - 1) ∧
          im.readWord ((c0Sp + 40#32).extractLsb' 2 10) = BitVec.ofNat 32 ((iter - 1) / 32) ∧
          im.readWord ((c0Sp + 44#32).extractLsb' 2 10) = drvKWord k' (iter - 1) ∧
          c.regs.X6 = c0X3WaitMask (iter - 1) ∧
          c.gpioMask = (scalarBitMask k' iter ^^^ scalarBitMask k' (iter - 1))) ∧
        (iter = 0 → im.readWord ((c0Sp + 32#32).extractLsb' 2 10) = scalarBitMask k' 0) ∧
        c.trapped = false ∧ c.pendingWb = none ∧
        c.pc = (if 0 < iter then 0x0d18#32 else 0x0df8#32) ∧ c.regs.X2 = c0Sp) := by
  let widx := (iter - 1) / 32
  have hwidx8 : widx < 8 := by omega
  rcases cRL with ⟨pcR, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
    gmR, emR, trR, pwR⟩
  dsimp only at hnt hnp hpc hsp hem hx6 hx10 ⊢
  subst trR; subst pwR; subst pcR; subst hsp; subst hem; subst hx6; subst hx10
  let cRL' : BioCoreState :=
    ⟨0x0dc8#32, ⟨r1, c0Sp, r3, r4, r5, c0X3WaitMask (iter - 1), r7, r8, r9,
      BitVec.ofNat 32 widx, r11, r12, r13, r14, r15⟩, gmR, c0BarWaitMask iter, false, none⟩
  have haddr : c0Sp + 112#32 + (BitVec.ofNat 32 widx <<< 2) =
      c0Sp + BitVec.ofNat 32 (112 + 4 * widx) := by
    apply BitVec.eq_of_toNat_eq
    have h112 : (112#32 : BitVec 32).toNat = 112 := rfl
    have hspN : c0Sp.toNat = 3948 := rfl
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_shiftLeft,
      h112, hspN, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  have hRB := coreIoExec_of_slBlock4 0 8 0x0dc8 c0ShReloadBodyOps cRL' imH []
    c0Drv_dec5.2.2.2.2.1 hldH rfl rfl rfl (by
      dsimp only [SLBlock4Pre, c0ShReloadBodyOps, Mini4Pre, execMini4, evalBinOp4, evalImmOp4,
        getSReg, setSReg, BioRegs.get, BioRegs.set, cRL']
      rw [show (112 : Int64).toBitVec.setWidth 32 = 112#32 from rfl,
        show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero,
        show (2 : Int64).toBitVec.toNat = 2 by decide, haddr]
      exact ⟨c0_stack_ok 40 (by decide) (by decide), trivial, trivial, trivial,
        c0_local_ok (112 + 4 * widx) (by omega) (by omega),
        c0_stack_ok 44 (by decide) (by decide), trivial,
        c0_stack_ok 36 (by decide) (by decide), trivial⟩)
  let cRB := (evalSLBlock4 c0ShReloadBodyOps cRL' imH []).1
  let imRB := (evalSLBlock4 c0ShReloadBodyOps cRL' imH []).2.1
  have hkH : readWords imH (c0Sp + 112#32) 8 = k' := by
    rw [drv_readWords_eq_of_agree (by decide) (by decide) hag0H (by decide), hkM]
  have hkwRd : imH.readWord ((c0Sp + BitVec.ofNat 32 (112 + 4 * widx)).extractLsb' 2 10) =
      k'.getD widx 0#32 := by
    have h := congrArg (fun l => l.getD widx 0#32) hkH
    have hget : ∀ (n m : Nat) (b : BitVec 32), m < n → b.toNat + 4 * n ≤ 0x1000 →
        (readWords imH b n).getD m 0#32 =
          imH.readWord ((b + BitVec.ofNat 32 (4 * m)).extractLsb' 2 10) := by
      intro n; induction n with
      | zero => intro m _ hm; omega
      | succ l ihl =>
        intro m b hm hhi
        cases m with
        | zero => simp [readWords]
        | succ m' =>
          have hb4 : (b + 4#32).toNat = b.toNat + 4 := by
            rw [BitVec.toNat_add]; have : (4#32 : BitVec 32).toNat = 4 := rfl; omega
          change (readWords imH (b + 4#32) l).getD m' 0#32 = _
          rw [ihl m' (b + 4#32) (by omega) (by omega)]
          congr 2; apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_add, hb4, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
          omega
    rw [hget 8 widx (c0Sp + 112#32) hwidx8 (by decide)] at h
    have heqA : c0Sp + 112#32 + BitVec.ofNat 32 (4 * widx) =
        c0Sp + BitVec.ofNat 32 (112 + 4 * widx) := by
      apply BitVec.eq_of_toNat_eq
      have h112 : (112#32 : BitVec 32).toNat = 112 := rfl
      have hspN : c0Sp.toNat = 3948 := rfl
      rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add,
        h112, hspN, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega
    rw [← heqA]; exact h
  have himRBEq : imRB =
      ((imH.writeWord ((c0Sp + 40#32).extractLsb' 2 10) (BitVec.ofNat 32 widx)).writeWord
        ((c0Sp + 44#32).extractLsb' 2 10) (k'.getD widx 0#32)).writeWord
        ((c0Sp + 36#32).extractLsb' 2 10) 31#32 := by
    dsimp only [imRB, evalSLBlock4, c0ShReloadBodyOps, execMini4, evalBinOp4, evalImmOp4,
      getSReg, setSReg, BioRegs.get, BioRegs.set, cRL']
    rw [show (40 : Int64).toBitVec.setWidth 32 = 40#32 from rfl,
      show (44 : Int64).toBitVec.setWidth 32 = 44#32 from rfl,
      show (36 : Int64).toBitVec.setWidth 32 = 36#32 from rfl,
      show (112 : Int64).toBitVec.setWidth 32 = 112#32 from rfl,
      show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero,
      show (31 : Int64).toBitVec.setWidth 32 = 31#32 from rfl,
      show (2 : Int64).toBitVec.toNat = 2 by decide,
      haddr, BitVec.zero_add]
    have hne : ((c0Sp + BitVec.ofNat 32 (112 + 4 * widx)).extractLsb' 2 10 ==
        (c0Sp + 40#32).extractLsb' 2 10) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq]; intro heq
      have h1 := c0_idx_toNat (112 + 4 * widx) (by omega) (by omega)
      have h2 : ((c0Sp + 40#32).extractLsb' 2 10).toNat = 997 := by decide
      rw [heq] at h1; omega
    rw [drv_wr_ne _ _ _ _ hne, hkwRd]
  have h996 : ((c0Sp + 36#32).extractLsb' 2 10).toNat = 996 := by decide
  have h998 : ((c0Sp + 44#32).extractLsb' 2 10).toNat = 998 := by decide
  have h997 : ((c0Sp + 40#32).extractLsb' 2 10).toNat = 997 := by decide
  have hagHRB : imemAgreeOutside imH imRB 995 999 := by
    rw [himRBEq]; intro idx hidx
    rw [drv_wr_ne _ _ _ _ (by
          simp only [beq_eq_false_iff_ne, ne_eq]
          intro h; rw [← h] at h996; omega),
      drv_wr_ne _ _ _ _ (by
          simp only [beq_eq_false_iff_ne, ne_eq]
          intro h; rw [← h] at h998; omega),
      drv_wr_ne _ _ _ _ (by
          simp only [beq_eq_false_iff_ne, ne_eq]
          intro h; rw [← h] at h997; omega)]
  have hSB := c0_sh_shift_bit iter hiter hpos k' cRB im0 imRB hRB.2.1 (hag0H.trans hagHRB)
    hRB.2.2.2.1 hRB.2.2.2.2
    (by dsimp only [cRB, evalSLBlock4, c0ShReloadBodyOps, execMini4, cRL']; decide)
    (by dsimp only [cRB, evalSLBlock4, c0ShReloadBodyOps, execMini4, setSReg, BioRegs.set, cRL'])
    (by dsimp only [cRB, evalSLBlock4, c0ShReloadBodyOps, execMini4, setSReg, BioRegs.set, cRL'])
    (by dsimp only [cRB, evalSLBlock4, c0ShReloadBodyOps, execMini4, setSReg, BioRegs.set, cRL'])
    (by rw [himRBEq, drv_wr_eq _ _ _ _ rfl, show (iter - 1) % 32 = 31 by omega])
    (by rw [himRBEq, drv_wr_ne _ _ _ _ (by decide), drv_wr_ne _ _ _ _ (by decide),
          drv_wr_ne _ _ _ _ (by decide), hswM])
    (by rw [himRBEq, drv_wr_ne _ _ _ _ (by decide), drv_wr_ne _ _ _ _ (by decide),
          drv_wr_eq _ _ _ _ rfl])
    (by rw [himRBEq, drv_wr_ne _ _ _ _ (by decide), drv_wr_eq _ _ _ _ rfl]
        simp only [hmod0, ↓reduceIte]; rfl)
  have hRBtr : (evalSLBlock4 c0ShReloadBodyOps cRL' imH []).2.2.2 =
      [(0x0dc8#32, .pure), (0x0dca#32, .pure), (0x0dcc#32, .pure), (0x0dce#32, .pure),
       (0x0dd0#32, .pure), (0x0dd2#32, .pure), (0x0dd4#32, .pure), (0x0dd6#32, .pure)] := by
    dsimp only [evalSLBlock4, c0ShReloadBodyOps, execMini4, cRL']
  have hRB1 : CoreIoExec 0
      [(0x0dc8#32, .pure), (0x0dca#32, .pure), (0x0dcc#32, .pure), (0x0dce#32, .pure),
       (0x0dd0#32, .pure), (0x0dd2#32, .pure), (0x0dd4#32, .pure), (0x0dd6#32, .pure)]
      (fun c im => c = cRL' ∧ im = imH) (fun c im => c = cRB ∧ im = imRB) :=
    hRBtr ▸ hRB.1
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using hRB1.trans hSB

private theorem c0_scalar_shift_exec (iter : Nat) (hiter : iter < 255)
    (k' : List (BitVec 32)) (_ : k'.length = 8)
    (c0 : BioCoreState) (im0 : Imem)
    (hld : coreImemLoaded 0 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x0da0#32) (hsp : c0.regs.X2 = c0Sp)
    (hkM : readWords im0 (c0Sp + 112#32) 8 = k')
    (hbitM : im0.readWord ((c0Sp + 36#32).extractLsb' 2 10) = BitVec.ofNat 32 (iter % 32))
    (hswM : im0.readWord ((c0Sp + 32#32).extractLsb' 2 10) = scalarBitMask k' iter)
    (hwidxM : im0.readWord ((c0Sp + 40#32).extractLsb' 2 10) = BitVec.ofNat 32 (iter / 32))
    (hkwM : im0.readWord ((c0Sp + 44#32).extractLsb' 2 10) = drvKWord k' iter) :
    CoreIoExec 0 (c0ScalarShiftTr iter)
      (fun c im => c = c0 ∧ im = im0)
      (fun c im =>
        coreImemLoaded 0 im ∧ imemAgreeOutside im0 im 995 999 ∧
        (0 < iter →
          im.readWord ((c0Sp + 36#32).extractLsb' 2 10) = BitVec.ofNat 32 ((iter - 1) % 32) ∧
          im.readWord ((c0Sp + 32#32).extractLsb' 2 10) = scalarBitMask k' (iter - 1) ∧
          im.readWord ((c0Sp + 40#32).extractLsb' 2 10) = BitVec.ofNat 32 ((iter - 1) / 32) ∧
          im.readWord ((c0Sp + 44#32).extractLsb' 2 10) = drvKWord k' (iter - 1) ∧
          c.regs.X6 = c0X3WaitMask (iter - 1) ∧
          c.gpioMask = (scalarBitMask k' iter ^^^ scalarBitMask k' (iter - 1))) ∧
        (iter = 0 → im.readWord ((c0Sp + 32#32).extractLsb' 2 10) = scalarBitMask k' 0) ∧
        c.trapped = false ∧ c.pendingWb = none ∧
        c.pc = (if 0 < iter then 0x0d18#32 else 0x0df8#32) ∧ c.regs.X2 = c0Sp) := by
  rcases c0 with ⟨pc', ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  dsimp only at hnt hnp hpc hsp ⊢
  subst tr; subst pw; subst pc'; subst hsp
  let c0' : BioCoreState :=
    ⟨0x0da0#32, ⟨x1, c0Sp, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
     gm, em, false, none⟩
  have hH := coreIoExec_of_slBlock4 0 9 0x0da0 c0ShHeadOps c0' im0 []
    c0Drv_dec5.1 hld rfl rfl rfl (by
      dsimp only [SLBlock4Pre, c0ShHeadOps, Mini4Pre, execMini4, getSReg, setSReg,
        BioRegs.get, BioRegs.set, c0']
      exact ⟨c0_local_ok 36 (by decide) (by decide), trivial, trivial, trivial, trivial, trivial,
        trivial, trivial, c0_stack_ok 36 (by decide) (by decide), trivial⟩)
  dsimp only [evalSLBlock4, c0ShHeadOps, execMini4, evalBinOp4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set, c0'] at hH
  rcases hH with ⟨hH', hcH_ld, _, _, _⟩
  have hbarMask : (2#32 : BitVec 32) <<< ((BitVec.ofNat 32 (iter % 32) &&& 1#32).toNat % 32) =
      c0BarWaitMask iter := by
    have hpar : (BitVec.ofNat 32 (iter % 32) &&& 1#32) = BitVec.ofNat 32 (iter % 2) := by
      apply BitVec.eq_of_toNat_eq
      have h1 : (1#32 : BitVec 32).toNat = 1 := rfl
      rw [BitVec.toNat_and, h1, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.and_one_is_mod]
      omega
    rw [hpar]; unfold c0BarWaitMask
    by_cases he : iter % 2 = 0
    · simp only [he, ↓reduceIte]; decide
    · have ho : iter % 2 = 1 := by omega
      simp only [ho, show ¬ (1 = 0) by decide, ↓reduceIte]; decide
  have hx6Val : ((c0BarWaitMask iter ^^^ 6#32) <<< 2) =
      if 0 < iter then c0X3WaitMask (iter - 1) else (c0BarWaitMask iter ^^^ 6#32) <<< 2 := by
    by_cases hp : 0 < iter
    · simp only [hp, ↓reduceIte]; unfold c0BarWaitMask c0X3WaitMask
      by_cases he : iter % 2 = 0
      · have ho : (iter - 1) % 2 ≠ 0 := by omega
        simp only [he, ho, ↓reduceIte]; decide
      · have he1 : (iter - 1) % 2 = 0 := by omega
        simp only [he, he1, ↓reduceIte]; decide
    · simp only [hp, ↓reduceIte]
  simp only [show (36 : Int64).toBitVec.setWidth 32 = 36#32 from rfl, hbitM,
    show (1 : Int64).toBitVec.setWidth 32 = 1#32 from rfl,
    show (2 : Int64).toBitVec.setWidth 32 = 2#32 from rfl,
    show (6 : Int64).toBitVec.setWidth 32 = 6#32 from rfl,
    show (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 from rfl,
    show (2 : Int64).toBitVec.toNat = 2 from rfl,
    BitVec.zero_add, hbarMask,
    show (0x0da0#32 : BitVec 32) + 4#32 = 0x0da4#32 by decide,
    show (0x0da4#32 : BitVec 32) + 4#32 = 0x0da8#32 by decide,
    show (0x0da8#32 : BitVec 32) + 4#32 = 0x0dac#32 by decide,
    show (0x0dac#32 : BitVec 32) + 4#32 = 0x0db0#32 by decide,
    show (0x0db0#32 : BitVec 32) + 2#32 = 0x0db2#32 by decide,
    show (0x0db2#32 : BitVec 32) + 2#32 = 0x0db4#32 by decide,
    show (0x0db4#32 : BitVec 32) + 4#32 = 0x0db8#32 by decide,
    show (0x0db8#32 : BitVec 32) + 2#32 = 0x0dba#32 by decide,
    show (0x0dba#32 : BitVec 32) + 2#32 = 0x0dbc#32 by decide] at hH' hcH_ld
  let cH' : BioCoreState :=
    ⟨0x0dbc#32, ⟨x1, c0Sp, x3, x4, x5, (c0BarWaitMask iter ^^^ 6#32) <<< 2, x7, x8, x9,
      BitVec.ofNat 32 (iter % 32) + 0xffffffff#32, BitVec.ofNat 32 (iter % 32) &&& 1#32,
      c0BarWaitMask iter, x13, x14, x15⟩, gm, c0BarWaitMask iter, false, none⟩
  let imH' : Imem := im0.writeWord ((c0Sp + 36#32).extractLsb' 2 10) cH'.regs.X10
  have hcH_em : cH'.eventMask = c0BarWaitMask iter := rfl
  have hcH_x6 : cH'.regs.X6 = (c0BarWaitMask iter ^^^ 6#32) <<< 2 := rfl
  have hcH_x10 : cH'.regs.X10 = BitVec.ofNat 32 (iter % 32) + 0xffffffff#32 := rfl
  have hcH_sp : cH'.regs.X2 = c0Sp := rfl
  have himH : imH' = im0.writeWord ((c0Sp + 36#32).extractLsb' 2 10) cH'.regs.X10 := rfl
  have hag0H : imemAgreeOutside im0 imH' 995 999 :=
    imemAgreeOutside_writeWord (by decide) (by decide) _
  have hcH_nt : cH'.trapped = false := rfl
  have hcH_np : cH'.pendingWb = none := rfl
  have hcH_pc : cH'.pc = 0x0dbc#32 := rfl
  have hBr1 := coreIoExec_branch4_tgt 0 0x0dbc 3 .x10 .x0 28 4 0x0dd8#32 0x0dc0#32
    cH' imH' c0Drv_dec5.2.1 (by decide) (by decide) hcH_ld hcH_nt hcH_np hcH_pc
  by_cases hm : iter % 32 > 0
  · have hpos : 0 < iter := by omega
    have hdecEq : BitVec.ofNat 32 (iter % 32) + 0xffffffff#32 = BitVec.ofNat 32 ((iter -
      1) % 32) := by
      have := c0_bv32_dec1 (iter % 32 - 1) (by omega)
      simpa [show iter % 32 - 1 + 1 = iter % 32 by omega,
        show (iter - 1) % 32 = iter % 32 - 1 by omega] using this
    have hge1 : (!(getSReg cH' .x10).slt (getSReg cH' .x0)) = true := by
      change (!cH'.regs.X10.slt 0#32) = true; rw [hcH_x10, hdecEq]
      simp [c0_slt_zero_of_lt ((iter - 1) % 32) (by omega)]
    let cS0 : BioCoreState := { cH' with pc := 0x0dd8#32 }
    have hBr1' : CoreIoExec 0 [(0x0dbc#32, .pure)]
        (fun c im => c = cH' ∧ im = imH') (fun c im => c = cS0 ∧ im = imH') :=
      hBr1.conseq (fun _ _ h => h) (fun c im ⟨hc, hi⟩ => by rw [hge1] at hc; exact ⟨hc, hi⟩)
    have hSB := c0_sh_shift_bit iter hiter hpos k' cS0 im0 imH' hcH_ld hag0H hcH_nt hcH_np
      rfl hcH_sp hcH_em
      (by dsimp only [cS0]; rw [hcH_x6, hx6Val]; simp [hpos])
      (by rw [himH, drv_wr_eq _ _ _ _ rfl, hcH_x10, hdecEq])
      (by rw [himH, drv_wr_ne _ _ _ _ (by decide), hswM])
      (by rw [himH, drv_wr_ne _ _ _ _ (by decide), hwidxM,
            show (iter - 1) / 32 = iter / 32 by omega])
      (by rw [himH, drv_wr_ne _ _ _ _ (by decide), hkwM]; simp [show iter % 32 ≠ 0 by omega])
    have hAll := (hH'.trans hBr1').trans hSB
    simpa only [c0ScalarShiftTr, hm, ↓reduceIte, List.append_assoc, List.cons_append,
      List.nil_append] using hAll
  · have hmod0 : iter % 32 = 0 := by omega
    have hge1 : (!(getSReg cH' .x10).slt (getSReg cH' .x0)) = false := by
      change (!cH'.regs.X10.slt 0#32) = false; rw [hcH_x10, hmod0]; decide
    let cR0 : BioCoreState := { cH' with pc := 0x0dc0#32 }
    have hBr1' : CoreIoExec 0 [(0x0dbc#32, .pure)]
        (fun c im => c = cH' ∧ im = imH') (fun c im => c = cR0 ∧ im = imH') :=
      hBr1.conseq (fun _ _ h => h) (fun c im ⟨hc, hi⟩ => by rw [hge1] at hc; exact ⟨hc, hi⟩)
    have hRH := coreIoExec_of_slBlock4 0 2 0x0dc0 c0ShReloadHeadOps cR0 imH' []
      c0Drv_dec5.2.2.1 hcH_ld hcH_nt hcH_np rfl (by
        dsimp only [SLBlock4Pre, c0ShReloadHeadOps, Mini4Pre, execMini4, getSReg, BioRegs.get, cR0]
        rw [hcH_sp]; exact ⟨c0_local_ok 40 (by decide) (by decide), trivial, trivial⟩)
    let cRH := (evalSLBlock4 c0ShReloadHeadOps cR0 imH' []).1
    have hRH' : CoreIoExec 0 [(0x0dc0#32, .pure), (0x0dc2#32, .pure)]
        (fun c im => c = cR0 ∧ im = imH') (fun c im => c = cRH ∧ im = imH') := hRH.1
    have hcRH_x10 : cRH.regs.X10 = BitVec.ofNat 32 (iter / 32) + 0xffffffff#32 := by
      dsimp only [cRH, evalSLBlock4, c0ShReloadHeadOps, execMini4, evalImmOp4, getSReg, setSReg,
        BioRegs.get, BioRegs.set, cR0]
      rw [hcH_sp, show (40 : Int64).toBitVec.setWidth 32 = 40#32 from rfl,
        himH, drv_wr_ne _ _ _ _ (by decide), hwidxM]; rfl
    have hcRH_sp : cRH.regs.X2 = c0Sp := by
      dsimp only [cRH, evalSLBlock4, c0ShReloadHeadOps, execMini4, setSReg, BioRegs.set, cR0]
    have hcRH_em : cRH.eventMask = c0BarWaitMask iter := by
      dsimp only [cRH, evalSLBlock4, c0ShReloadHeadOps, execMini4, setSReg, BioRegs.set, cR0]
    have hcRH_x6 : cRH.regs.X6 = (c0BarWaitMask iter ^^^ 6#32) <<< 2 := by
      dsimp only [cRH, evalSLBlock4, c0ShReloadHeadOps, execMini4, setSReg, BioRegs.set, cR0]
    have hcRH_ld : coreImemLoaded 0 imH' := hRH.2.1
    have hcRH_nt : cRH.trapped = false := hRH.2.2.2.1
    have hcRH_np : cRH.pendingWb = none := hRH.2.2.2.2
    have hcRH_pc : cRH.pc = 0x0dc4#32 := by
      dsimp only [cRH, evalSLBlock4, c0ShReloadHeadOps, execMini4, cR0]
      decide
    clear hRH
    generalize cRH = cRH' at hRH' hcRH_x10 hcRH_sp hcRH_em hcRH_x6 hcRH_nt hcRH_np hcRH_pc
    have hBr2 := coreIoExec_branch4_tgt 0 0x0dc4 2 .x10 .x0 44 4 0x0df0#32 0x0dc8#32
      cRH' imH' c0Drv_dec5.2.2.2.1 (by decide) (by decide) hcRH_ld hcRH_nt hcRH_np hcRH_pc
    by_cases hpos : iter > 0
    · have hwDecEq : BitVec.ofNat 32 (iter / 32) + 0xffffffff#32 = BitVec.ofNat 32 ((iter -
        1) / 32) := by
        have := c0_bv32_dec1 (iter / 32 - 1) (by omega)
        simpa [show iter / 32 - 1 + 1 = iter / 32 by omega,
          show (iter - 1) / 32 = iter / 32 - 1 by omega] using this
      have hslt2 : (getSReg cRH' .x10).slt (getSReg cRH' .x0) = false := by
        change cRH'.regs.X10.slt 0#32 = false; rw [hcRH_x10, hwDecEq]
        exact c0_slt_zero_of_lt ((iter - 1) / 32) (by omega)
      have hRLBlock := c0_sh_reload_block iter hiter hpos hmod0 k' { cRH' with pc := 0x0dc8#32 }
        im0 imH' hcRH_ld hag0H hkM (by rw [himH, drv_wr_ne _ _ _ _ (by decide), hswM])
        hcRH_nt hcRH_np rfl hcRH_sp hcRH_em
        (by change cRH'.regs.X6 = _; rw [hcRH_x6, hx6Val]; simp [hpos]) (hcRH_x10.trans hwDecEq)
      have hBr2' : CoreIoExec 0 [(0x0dc4#32, .pure)]
          (fun c im => c = cRH' ∧ im = imH')
          (fun c im => c = { cRH' with pc := 0x0dc8#32 } ∧ im = imH') :=
        hBr2.conseq (fun _ _ h => h) (fun c im ⟨hc, hi⟩ => by rw [hslt2] at hc; exact ⟨hc, hi⟩)
      have hAll := (((hH'.trans hBr1').trans hRH').trans hBr2').trans hRLBlock
      simpa only [c0ScalarShiftTr, hm, hpos, ↓reduceIte, List.append_assoc, List.cons_append,
        List.nil_append] using hAll
    · have hz : iter = 0 := by omega
      have hslt2 : (getSReg cRH' .x10).slt (getSReg cRH' .x0) = true := by
        change cRH'.regs.X10.slt 0#32 = true; rw [hcRH_x10, hz]; decide
      let cW0 : BioCoreState := { cRH' with pc := 0x0df0#32 }
      have hBr2' : CoreIoExec 0 [(0x0dc4#32, .pure)]
          (fun c im => c = cRH' ∧ im = imH') (fun c im => c = cW0 ∧ im = imH') :=
        hBr2.conseq (fun _ _ h => h) (fun c im ⟨hc, hi⟩ => by rw [hslt2] at hc; exact ⟨hc, hi⟩)
      have hWB := c0_sh_wait_branch iter k' cW0 im0 imH' hcRH_ld hag0H hcRH_nt hcRH_np
        rfl hcRH_sp hcRH_em
        (by dsimp only [cW0]; rw [hcRH_x10, hz]; decide)
        (fun h => absurd h (by omega))
        (fun _ => by rw [himH, drv_wr_ne _ _ _ _ (by decide), hswM, hz])
      have hAll := (((hH'.trans hBr1').trans hRH').trans hBr2').trans hWB
      simpa only [c0ScalarShiftTr, hm, hpos, ↓reduceIte, List.append_assoc, List.cons_append,
        List.nil_append] using hAll

private theorem c0_round_exec (iter : Nat) (hiter : iter < 255)
    (k' u' : List (BitVec 32)) (hk : k'.length = 8) (hu : u'.length = 8)
    (st : Ladder4State)
    (hx2 : st.x2.length = 8) (hz2 : st.z2.length = 8)
    (hx3 : st.x3.length = 8) (hz3 : st.z3.length = 8)
    (c0 : BioCoreState) (im0 : Imem)
    (hld : coreImemLoaded 0 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x0d18#32) (hsp : c0.regs.X2 = c0Sp)
    (hx6 : c0.regs.X6 = c0X3WaitMask iter)
    (hgm : c0.gpioMask = (st.swap ^^^ scalarBitMask k' iter))
    (hx2M : readWords im0 c0Sp 8 = st.x2)
    (huM : readWords im0 (c0Sp + 80#32) 8 = u')
    (hkM : readWords im0 (c0Sp + 112#32) 8 = k')
    (hbitM : im0.readWord ((c0Sp + 36#32).extractLsb' 2 10) = BitVec.ofNat 32 (iter % 32))
    (hswM : im0.readWord ((c0Sp + 32#32).extractLsb' 2 10) = scalarBitMask k' iter)
    (hwidxM : im0.readWord ((c0Sp + 40#32).extractLsb' 2 10) = BitVec.ofNat 32 (iter / 32))
    (hkwM : im0.readWord ((c0Sp + 44#32).extractLsb' 2 10) = drvKWord k' iter) :
    let rd := ladder4Round u' (scalarBitMask k' iter) st
    CoreIoExec 0 (c0RoundTr iter st rd)
      (fun c im => c = c0 ∧ im = im0)
      (fun c im =>
        coreImemLoaded 0 im ∧
        readWords im c0Sp 8 = rd.next.x2 ∧
        readWords im (c0Sp + 80#32) 8 = u' ∧
        readWords im (c0Sp + 112#32) 8 = k' ∧
        (0 < iter →
          im.readWord ((c0Sp + 36#32).extractLsb' 2 10) = BitVec.ofNat 32 ((iter - 1) % 32) ∧
          im.readWord ((c0Sp + 32#32).extractLsb' 2 10) = scalarBitMask k' (iter - 1) ∧
          im.readWord ((c0Sp + 40#32).extractLsb' 2 10) = BitVec.ofNat 32 ((iter - 1) / 32) ∧
          im.readWord ((c0Sp + 44#32).extractLsb' 2 10) = drvKWord k' (iter - 1) ∧
          c.regs.X6 = c0X3WaitMask (iter - 1) ∧
          c.gpioMask = (rd.next.swap ^^^ scalarBitMask k' (iter - 1))) ∧
        (iter = 0 → im.readWord ((c0Sp + 32#32).extractLsb' 2 10) = rd.next.swap) ∧
        c.trapped = false ∧ c.pendingWb = none ∧
        c.pc = (if 0 < iter then 0x0d18#32 else 0x0df8#32) ∧ c.regs.X2 = c0Sp) := by
  let rd := ladder4Round u' (scalarBitMask k' iter) st
  have hrl := drv_ladder4Round_lens hu (kt := scalarBitMask k' iter) hx2 hz2 hx3 hz3
  -- 1. Head + cswap2x (`0x0d18..0x0d5c`)
  have hLH := coreIoExec_of_slBlock4 0 4 0x0d18 c0LadHeadOps c0 im0 []
    c0Drv_dec3.2.2.2.2.2.1 hld hnt hnp hpc
    (by dsimp [SLBlock4Pre, c0LadHeadOps, Mini4Pre]; exact ⟨trivial, trivial, trivial, trivial,
      trivial⟩)
  let cLH := (evalSLBlock4 c0LadHeadOps c0 im0 []).1
  have hLH' : CoreIoExec 0 [(0x0d18#32, .pure), (0x0d1a#32, .fifoPush 2 rd.mask),
      (0x0d1c#32, .pure), (0x0d1e#32, .pure)]
      (fun c im => c = c0 ∧ im = im0) (fun c im => c = cLH ∧ im = im0) := by
    have h1 := hLH.1
    have heq : (evalSLBlock4 c0LadHeadOps c0 im0 []).2.2.2 =
        [(0x0d18#32, .pure), (0x0d1a#32, .fifoPush 2 rd.mask),
         (0x0d1c#32, .pure), (0x0d1e#32, .pure)] := by
      dsimp only [evalSLBlock4, c0LadHeadOps, execMini4, evalBinOp4, getSReg, setSReg,
        BioRegs.get, BioRegs.set]
      rw [hgm, BitVec.zero_add]; rfl
    exact heq ▸ h1
  rcases cswap2x_exec 0 (Or.inl rfl) cLH im0 st.x3 hx3
    hLH.2.1 hLH.2.2.2.1 hLH.2.2.2.2
    (by dsimp only [cLH, evalSLBlock4, c0LadHeadOps, execMini4]; rw [hpc]; decide)
    (by dsimp only [cLH, evalSLBlock4, c0LadHeadOps, execMini4, evalBinOp4, getSReg, setSReg,
      BioRegs.get, BioRegs.set]; rw [BitVec.zero_add])
    (by dsimp only [cLH, evalSLBlock4, c0LadHeadOps, execMini4, evalImmOp4, getSReg, setSReg,
      BioRegs.get, BioRegs.set]; decide)
    (by dsimp only [cLH, evalSLBlock4, c0LadHeadOps, execMini4, setSReg,
      BioRegs.set]; rw [hsp]; decide)
    (by dsimp only [cLH, evalSLBlock4, c0LadHeadOps, execMini4, setSReg,
      BioRegs.set]; rw [hsp]; decide)
    (by dsimp only [cLH, evalSLBlock4, c0LadHeadOps, execMini4, setSReg,
      BioRegs.set]; rw [hsp]; decide) with
    ⟨c1, im1, heSw, hld1, hag01, hx2_1, hnt1, hnp1, hpc1, _, hsp1, hx6_1⟩
  have hcLH_sp : cLH.regs.X2 = c0Sp := by
    dsimp only [cLH, evalSLBlock4, c0LadHeadOps, execMini4, setSReg, BioRegs.set]; exact hsp
  have hcLH_x12 : cLH.regs.X12 = rd.mask := by
    dsimp only [cLH, evalSLBlock4, c0LadHeadOps, execMini4, evalBinOp4, getSReg, setSReg,
      BioRegs.get, BioRegs.set]; rw [hgm, BitVec.zero_add]; rfl
  have hcLH_x6 : cLH.regs.X6 = c0X3WaitMask iter := by
    dsimp only [cLH, evalSLBlock4, c0LadHeadOps, execMini4, setSReg, BioRegs.set]; exact hx6
  rw [hcLH_sp] at hag01 hsp1
  rw [hcLH_sp, hx2M] at heSw
  rw [hcLH_sp, hx2M, hcLH_x12] at hx2_1
  have hx6_1' : c1.regs.X6 = c0X3WaitMask iter := hx6_1.1.trans hcLH_x6
  have hx2_1' : readWords im1 c0Sp 8 = rd.x2s := by
    rw [hx2_1, drv_cswap8_eq_cswapWords rd.mask hx2 hx3]; rfl
  -- 2. PreAdd + `fe_add_x16_head_exec` + `fe_sqr_c012_exec 0` (`0x0d5e..0x0d68`)
  have hPA := coreIoExec_of_slBlock4 0 4 0x0d5e c0PreAddOps c1 im1 []
    c0Drv_dec3.2.2.2.2.2.2 hld1 hnt1 hnp1 hpc1
    (by dsimp [SLBlock4Pre, c0PreAddOps, Mini4Pre]; exact ⟨trivial, trivial, trivial, trivial,
      trivial⟩)
  let cPA := (evalSLBlock4 c0PreAddOps c1 im1 []).1
  have hPA' : CoreIoExec 0 [(0x0d5e#32, .pure), (0x0d60#32, .pure),
      (0x0d64#32, .evSet (c0CswapDoneMask iter)), (0x0d66#32, .pure)]
      (fun c im => c = c1 ∧ im = im1) (fun c im => c = cPA ∧ im = im1) := by
    have h1 := hPA.1
    have heq : (evalSLBlock4 c0PreAddOps c1 im1 []).2.2.2 =
        [(0x0d5e#32, .pure), (0x0d60#32, .pure),
         (0x0d64#32, .evSet (c0CswapDoneMask iter)), (0x0d66#32, .pure)] := by
      dsimp only [evalSLBlock4, c0PreAddOps, execMini4, evalImmOp4, getSReg, setSReg,
        BioRegs.get, BioRegs.set]
      rw [hx6_1', show (4 : Int64).toBitVec.toNat = 4 by decide]
      unfold c0X3WaitMask c0CswapDoneMask; split <;> decide
    exact heq ▸ h1
  have hJA := coreIoExec_jal4_tgt 0 0x0d68 .x1 (-3424) 4 0x0d6c#32 0x0008#32
    cPA im1 c0Drv_dec4.1 (by decide) (by decide) hPA.2.1 hPA.2.2.2.1 hPA.2.2.2.2
    (by dsimp only [cPA, evalSLBlock4, c0PreAddOps, execMini4]; rw [hpc1]; decide)
  let cJA : BioCoreState := { setSReg cPA .x1 0x0d6c#32 with pc := 0x0008#32 }
  have hcJA_sp : cJA.regs.X2 = c0Sp := by
    dsimp only [cJA, cPA, evalSLBlock4, c0PreAddOps, execMini4, setSReg, BioRegs.set]; exact hsp1
  have hcJA_x6 : cJA.regs.X6 = c0X3WaitMask iter := by
    dsimp only [cJA, cPA, evalSLBlock4, c0PreAddOps, execMini4, setSReg, BioRegs.set]; exact hx6_1'
  have hcJA_x10 : cJA.regs.X10 = c0Sp + 48#32 := by
    dsimp only [cJA, cPA, evalSLBlock4, c0PreAddOps, execMini4, evalImmOp4, getSReg, setSReg,
      BioRegs.get, BioRegs.set]; rw [hsp1]; rfl
  rcases fe_add_x16_head_exec cJA im1 rd.z2s hrl.2.1 hPA.2.1 hPA.2.2.2.1 hPA.2.2.2.2 rfl
    (by rw [hcJA_sp]; decide) (by rw [hcJA_sp]; decide)
    (by rw [hcJA_x6]; unfold c0X3WaitMask; split <;> decide) with
    ⟨c2, heAddH, hnt2, hnp2, hpc2, hx1_2, hsp2, hx10_2, hregs2⟩
  rw [hcJA_sp, hx2_1', hcJA_x6] at heAddH
  rw [hcJA_sp] at hsp2; rw [hcJA_x10] at hx10_2
  have hregs2' : [c2.regs.X11, c2.regs.X12, c2.regs.X8, c2.regs.X9,
      c2.regs.X3, c2.regs.X4, c2.gpioMask, c2.eventMask] = rd.A := by
    rw [hregs2, hcJA_sp, hx2_1']; rfl
  rcases fe_sqr_c012_exec 0 (Or.inl rfl) c2 im1 hPA.2.1 hnt2 hnp2 hpc2
    (by rw [hsp2]; decide) (by rw [hsp2]; decide) (by rw [hsp2]; decide)
    (by rw [hx10_2]; decide) (by rw [hx10_2]; decide) (by rw [hx10_2]; decide)
    (by right; rw [hsp2, hx10_2]; decide) with
    ⟨c3, im2, heSqr, hld2, hag12, hAA2, hnt3, hnp3, hpc3, _, hsp3, _⟩
  rw [hregs2', hx10_2] at hAA2
  rw [hsp2] at hsp3 hag12; rw [hx10_2] at hag12
  have hpc3' : c3.pc = 0x0d6c#32 := by
    rw [hpc3, hx1_2]; dsimp only [cJA, setSReg, BioRegs.set]; decide
  -- 3. Push AA to F1 (`0x0d6c..0x0d8c`)
  rcases c0_push_aa_exec rd.AA hrl.2.2.2.2.2.2.2.2.1 c3 im2 hld2 hnt3 hnp3 hpc3' hsp3 hAA2 with
    ⟨c4, hePushAA, hnt4, hnp4, hpc4, hsp4⟩
  -- 4. `fe_mul_c0_exec`: `x2' = BB * AA = AA * BB` (`0x0d8e..0x0d94`)
  have hPM := coreIoExec_of_slBlock4 0 2 0x0d8e c0PreMulOps c4 im2 []
    c0Drv_dec4.2.2.2.1 hld2 hnt4 hnp4 hpc4
    (by dsimp [SLBlock4Pre, c0PreMulOps, Mini4Pre]; exact ⟨trivial, trivial, trivial⟩)
  let cPM := (evalSLBlock4 c0PreMulOps c4 im2 []).1
  have hPM' : CoreIoExec 0 [(0x0d8e#32, .pure), (0x0d90#32, .pure)]
      (fun c im => c = c4 ∧ im = im2) (fun c im => c = cPM ∧ im = im2) := hPM.1
  have hJM := coreIoExec_jal4_tgt 0 0x0d94 .x1 (-3248) 4 0x0d98#32 0x00e4#32
    cPM im2 c0Drv_dec4.2.2.2.2.1 (by decide) (by decide) hPM.2.1 hPM.2.2.2.1 hPM.2.2.2.2
    (by dsimp only [cPM, evalSLBlock4, c0PreMulOps, execMini4]; rw [hpc4]; decide)
  let cJM : BioCoreState := { setSReg cPM .x1 0x0d98#32 with pc := 0x00e4#32 }
  have hcJM_sp : cJM.regs.X2 = c0Sp := by
    dsimp only [cJM, cPM, evalSLBlock4, c0PreMulOps, execMini4, setSReg, BioRegs.set]; exact hsp4
  have hcJM_x10 : cJM.regs.X10 = c0Sp := by
    dsimp only [cJM, cPM, evalSLBlock4, c0PreMulOps, execMini4, evalBinOp4, getSReg, setSReg,
      BioRegs.get, BioRegs.set]; rw [hsp4, BitVec.zero_add]
  have hcJM_x12 : cJM.regs.X12 = c0Sp + 48#32 := by
    dsimp only [cJM, cPM, evalSLBlock4, c0PreMulOps, execMini4, evalImmOp4, getSReg, setSReg,
      BioRegs.get, BioRegs.set]; rw [hsp4]; rfl
  rcases fe_mul_c0_exec cJM im2 rd.BB hrl.2.2.2.2.2.2.2.2.2.1 hPM.2.1 hPM.2.2.2.1 hPM.2.2.2.2 rfl
    (by rw [hcJM_sp]; decide) (by rw [hcJM_sp]; decide) (by rw [hcJM_sp]; decide)
    (by rw [hcJM_x10]; decide) (by rw [hcJM_x10]; decide) (by rw [hcJM_x10]; decide)
    (by rw [hcJM_x12]; decide) (by rw [hcJM_x12]; decide)
    (by right; rw [hcJM_sp, hcJM_x10]; decide) (by right; rw [hcJM_sp, hcJM_x12]; decide) with
    ⟨c5, im3, heMul, hld3, hag23, hx2_3, hnt5, hnp5, hpc5, _, hsp5, _⟩
  rw [hcJM_x10, hcJM_x12, hAA2] at hx2_3
  have hx2_3' : readWords im3 c0Sp 8 = rd.next.x2 := by
    rw [hx2_3]
    change reduce512_8 (win4Mul16 rd.BB rd.AA) = reduce512_8 (win4Mul16 rd.AA rd.BB)
    rw [drv_win4Mul16_comm hrl.2.2.2.2.2.2.2.2.2.1 hrl.2.2.2.2.2.2.2.2.1]
  rw [hcJM_sp] at hsp5 hag23; rw [hcJM_x10] at hag23
  have hpc5' : c5.pc = 0x0d98#32 := by
    rw [hpc5]; dsimp only [cJM, setSReg, BioRegs.set]; decide
  -- Frame agreement outside `[973, 995) ∪ [999, 1007)` = preserves `32..47(sp)` and `80..143(sp)`!
  have hagAll : ∀ idx : BitVec 10,
      (995 ≤ idx.toNat ∧ idx.toNat < 999) ∨ 1007 ≤ idx.toNat →
      im3.readWord idx = im0.readWord idx := by
    intro idx hidx
    have hspN : c0Sp.toNat = 3948 := rfl
    have h48N : (c0Sp + 48#32).toNat = 3996 := by decide
    rw [hag23 idx (by omega) (by omega), hag12 idx (by omega) (by omega), hag01 idx (by omega)]
  have hu3 : readWords im3 (c0Sp + 80#32) 8 = u' := by
    have hagU : imemAgreeOutside im0 im3 0 1007 := fun idx hidx => hagAll idx (by omega)
    rw [drv_readWords_eq_of_agree (by decide) (by decide) hagU (by decide), huM]
  have hk3 : readWords im3 (c0Sp + 112#32) 8 = k' := by
    have hagK : imemAgreeOutside im0 im3 0 1007 := fun idx hidx => hagAll idx (by omega)
    rw [drv_readWords_eq_of_agree (by decide) (by decide) hagK (by decide), hkM]
  -- 5. `fe_mul_3rows_push_exec 0`: `rHi` (`0x0d98..0x0d9c`)
  have hP3 := coreIoExec_of_slBlock4 0 1 0x0d98 c0PreMul3Ops c5 im3 []
    c0Drv_dec4.2.2.2.2.2.1 hld3 hnt5 hnp5 hpc5'
    (by dsimp [SLBlock4Pre, c0PreMul3Ops, Mini4Pre]; exact ⟨trivial, trivial⟩)
  let cP3 := (evalSLBlock4 c0PreMul3Ops c5 im3 []).1
  have hP3' : CoreIoExec 0 [(0x0d98#32, .pure)]
      (fun c im => c = c5 ∧ im = im3) (fun c im => c = cP3 ∧ im = im3) := hP3.1
  have hJ3 := coreIoExec_jal4_tgt 0 0x0d9c .x1 (-2676) 4 0x0da0#32 0x0328#32
    cP3 im3 c0Drv_dec4.2.2.2.2.2.2 (by decide) (by decide) hP3.2.1 hP3.2.2.2.1 hP3.2.2.2.2
    (by dsimp only [cP3, evalSLBlock4, c0PreMul3Ops, execMini4]; rw [hpc5']; decide)
  let cJ3 : BioCoreState := { setSReg cP3 .x1 0x0da0#32 with pc := 0x0328#32 }
  have hcJ3_sp : cJ3.regs.X2 = c0Sp := by
    dsimp only [cJ3, cP3, evalSLBlock4, c0PreMul3Ops, execMini4, setSReg, BioRegs.set]; exact hsp5
  have hcJ3_x11 : cJ3.regs.X11 = c0Sp + 80#32 := by
    dsimp only [cJ3, cP3, evalSLBlock4, c0PreMul3Ops, execMini4, evalImmOp4, getSReg, setSReg,
      BioRegs.get, BioRegs.set]; rw [hsp5]; rfl
  rcases fe_mul_3rows_push_exec 0 (Or.inl rfl) cJ3 im3
    (rd.tSq.getD 5 0#32) (rd.tSq.getD 6 0#32) (rd.tSq.getD 7 0#32)
    hP3.2.1 hP3.2.2.2.1 hP3.2.2.2.2 rfl
    (by rw [hcJ3_x11]; decide) (by rw [hcJ3_x11]; decide) with
    ⟨c6, heM3, hnt6, hnp6, hpc6, hsp6⟩
  rw [hcJ3_x11, hu3] at heM3; rw [hcJ3_sp] at hsp6
  have hpc6' : c6.pc = 0x0da0#32 := by
    rw [hpc6]; dsimp only [cJ3, setSReg, BioRegs.set]; decide
  -- 6. Scalar shift + barrier (`0x0da0..0x0df4`)
  have hSh := c0_scalar_shift_exec iter hiter k' hk c6 im3 hld3 hnt6 hnp6 hpc6' hsp6 hk3
    (by rw [hagAll _ (by decide), hbitM]) (by rw [hagAll _ (by decide), hswM])
    (by rw [hagAll _ (by decide), hwidxM]) (by rw [hagAll _ (by decide), hkwM])
  have hSh' : CoreIoExec 0 (c0ScalarShiftTr iter) (fun c im => c = c6 ∧ im = im3)
      (fun c im =>
        coreImemLoaded 0 im ∧ readWords im c0Sp 8 = rd.next.x2 ∧
        readWords im (c0Sp + 80#32) 8 = u' ∧ readWords im (c0Sp + 112#32) 8 = k' ∧
        (0 < iter →
          im.readWord ((c0Sp + 36#32).extractLsb' 2 10) = BitVec.ofNat 32 ((iter - 1) % 32) ∧
          im.readWord ((c0Sp + 32#32).extractLsb' 2 10) = scalarBitMask k' (iter - 1) ∧
          im.readWord ((c0Sp + 40#32).extractLsb' 2 10) = BitVec.ofNat 32 ((iter - 1) / 32) ∧
          im.readWord ((c0Sp + 44#32).extractLsb' 2 10) = drvKWord k' (iter - 1) ∧
          c.regs.X6 = c0X3WaitMask (iter - 1) ∧
          c.gpioMask = (rd.next.swap ^^^ scalarBitMask k' (iter - 1))) ∧
        (iter = 0 → im.readWord ((c0Sp + 32#32).extractLsb' 2 10) = rd.next.swap) ∧
        c.trapped = false ∧ c.pendingWb = none ∧
        c.pc = (if 0 < iter then 0x0d18#32 else 0x0df8#32) ∧ c.regs.X2 = c0Sp) :=
    hSh.conseq (fun _ _ h => h) fun cF imF ⟨h1, hagF, hposF, h0F, h5, h6, h7, h8⟩ =>
      ⟨h1, by rw [drv_readWords_eq_of_agree (by decide) (by decide) hagF (by decide)]; exact hx2_3',
       by rw [drv_readWords_eq_of_agree (by decide) (by decide) hagF (by decide), hu3],
       by rw [drv_readWords_eq_of_agree (by decide) (by decide) hagF (by decide), hk3],
       hposF, fun hz => by rw [h0F hz]; change scalarBitMask k' 0 = scalarBitMask k' iter; rw [hz],
       h5, h6, h7, h8⟩
  have heM3' : CoreIoExec 0
      (mul3RowsTr 0x0328 0 3 (rd.tSq.getD 5 0#32) (rd.tSq.getD 6 0#32) (rd.tSq.getD 7 0#32) rd.rHi)
      (fun c im => c = cJ3 ∧ im = im3) (fun c im => c = c6 ∧ im = im3) := by
    simpa only [↓reduceIte, rd, ladder4Round] using heM3
  have heAddH' : CoreIoExec 0 (c0FeAddX16HeadTr rd.x2s rd.z2s rd.A (c0X3WaitMask iter))
      (fun c im => c = cJA ∧ im = im1) (fun c im => c = c2 ∧ im = im1) := heAddH
  have hFull := ((((((((((hLH'.trans heSw).trans hPA').trans hJA).trans heAddH').trans
    heSqr).trans hePushAA).trans hPM').trans hJM).trans heMul).trans hP3').trans
    (hJ3.trans (heM3'.trans hSh'))
  simpa only [c0RoundTr, rd, List.append_assoc, List.cons_append, List.nil_append] using hFull

public theorem c0_ladder_loop_exec (k' u' : List (BitVec 32)) (hk : k'.length = 8)
    (hu : u'.length = 8) :
    ∀ (n : Nat), n ≤ 255 →
    ∀ (st : Ladder4State),
      st.x2.length = 8 → st.z2.length = 8 → st.x3.length = 8 → st.z3.length = 8 →
      CoreIoExec 0 (c0LadderLoopTr k' u' n st)
        (fun c im =>
          coreImemLoaded 0 im ∧
          readWords im c0Sp 8 = st.x2 ∧
          readWords im (c0Sp + 80#32) 8 = u' ∧
          readWords im (c0Sp + 112#32) 8 = k' ∧
          (0 < n →
            im.readWord ((c0Sp + 36#32).extractLsb' 2 10) = BitVec.ofNat 32 ((n - 1) % 32) ∧
            im.readWord ((c0Sp + 32#32).extractLsb' 2 10) = scalarBitMask k' (n - 1) ∧
            im.readWord ((c0Sp + 40#32).extractLsb' 2 10) = BitVec.ofNat 32 ((n - 1) / 32) ∧
            im.readWord ((c0Sp + 44#32).extractLsb' 2 10) = drvKWord k' (n - 1) ∧
            c.regs.X6 = c0X3WaitMask (n - 1) ∧
            c.gpioMask = (st.swap ^^^ scalarBitMask k' (n - 1))) ∧
          (n = 0 → im.readWord ((c0Sp + 32#32).extractLsb' 2 10) = st.swap) ∧
          c.trapped = false ∧ c.pendingWb = none ∧
          c.pc = (if 0 < n then 0x0d18#32 else 0x0df8#32) ∧ c.regs.X2 = c0Sp)
        (fun c im =>
          let stF := ladder4Loop k' u' n st
          coreImemLoaded 0 im ∧
          readWords im c0Sp 8 = stF.x2 ∧
          im.readWord ((c0Sp + 32#32).extractLsb' 2 10) = stF.swap ∧
          c.trapped = false ∧ c.pendingWb = none ∧
          c.pc = 0x0df8#32 ∧ c.regs.X2 = c0Sp) := by
  intro n
  induction n with
  | zero =>
    intro _ st _ _ _ _
    exact (CoreIoExec.nil fun _ _ h => h).conseq (fun _ _ h => h)
      (fun _ _ ⟨h1, h2, _, _, _, h0, h6, h7, h8, h9⟩ =>
        ⟨h1, h2, h0 rfl, h6, h7, by simpa using h8, h9⟩)
  | succ m ih =>
    intro hle st hx2 hz2 hx3 hz3
    have hl := drv_ladder4Round_lens hu (kt := scalarBitMask k' m) hx2 hz2 hx3 hz3
    have hStep := coreIoExec_of_forall (P := fun c im =>
        coreImemLoaded 0 im ∧ readWords im c0Sp 8 = st.x2 ∧
        readWords im (c0Sp + 80#32) 8 = u' ∧ readWords im (c0Sp + 112#32) 8 = k' ∧
        (0 < m + 1 →
          im.readWord ((c0Sp + 36#32).extractLsb' 2 10) = BitVec.ofNat 32 ((m + 1 - 1) % 32) ∧
          im.readWord ((c0Sp + 32#32).extractLsb' 2 10) = scalarBitMask k' (m + 1 - 1) ∧
          im.readWord ((c0Sp + 40#32).extractLsb' 2 10) = BitVec.ofNat 32 ((m + 1 - 1) / 32) ∧
          im.readWord ((c0Sp + 44#32).extractLsb' 2 10) = drvKWord k' (m + 1 - 1) ∧
          c.regs.X6 = c0X3WaitMask (m + 1 - 1) ∧
          c.gpioMask = (st.swap ^^^ scalarBitMask k' (m + 1 - 1))) ∧
        (m + 1 = 0 → im.readWord ((c0Sp + 32#32).extractLsb' 2 10) = st.swap) ∧
        c.trapped = false ∧ c.pendingWb = none ∧
        c.pc = (if 0 < m + 1 then 0x0d18#32 else 0x0df8#32) ∧ c.regs.X2 = c0Sp)
      fun c0 im0 ⟨hld, hx2M, huM, hkM, hpos, _, hnt, hnp, hpc, hsp⟩ =>
        let ⟨hbitM, hswM, hwidxM, hkwM, hx6M, hgmM⟩ := hpos (Nat.succ_pos m)
        c0_round_exec m (by omega) k' u' hk hu st hx2 hz2 hx3 hz3 c0 im0 hld hnt hnp
          (by simpa using hpc) hsp hx6M hgmM hx2M huM hkM hbitM hswM hwidxM hkwM
    have hRest := ih (by omega) (ladder4Round u' (scalarBitMask k' m) st).next
      hl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      hl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    exact hStep.trans hRest

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio
