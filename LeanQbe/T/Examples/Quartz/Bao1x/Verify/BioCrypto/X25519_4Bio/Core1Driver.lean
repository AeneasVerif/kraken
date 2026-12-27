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
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio.SafeGcdSubs3
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio.StepEngine

/-!
# Core 1 Full-Program `CoreIoExec` Driver (`X25519_4Bio.Core1Driver`)

Proves the complete instruction-by-instruction `CoreIoExec 1` trace of `x25519_4core_c1` from
any reset state (`pc = 0x0000`) through `_start`, `main` init, all 255 Montgomery ladder rounds,
final `cswap(z2, z3)`, `z2_final` exchange + `z2fr` receipt, all 20 SafeGCD rounds (`sg_limb0(f)`
+ `sg_update_fg`), final `fTopSignWord -> FIFO0`, and permanent park `.Lc1_done` (`pc = 0x0ec0`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
  (readWords imemAgreeOutside imemAgreeOutside_writeWord readWords_eq_of_agreeOutside
   getSReg setSReg)

@[expose] public section

/-! ## 1. Core 1 Exact IO Trace Definitions & Secret-Independent PC Projection -/

def c1X3WaitMask (iter : Nat) : BitVec 32 := if iter % 2 = 0 then 8#32 else 16#32
def c1CswapWaitMask (iter : Nat) : BitVec 32 := if iter % 2 = 0 then 128#32 else 256#32
def c1AaDoneMask (iter : Nat) : BitVec 24 := if iter % 2 = 0 then 32#24 else 64#24
def c1BarWaitMask (iter : Nat) : BitVec 32 := if iter % 2 = 0 then 2#32 else 4#32

def c1PopnX17Tr (ws : List (BitVec 32)) : List (BitVec 32 × BioIoOp) :=
  (ws.map fun w =>
    [(0x0ec4#32, .fifoPop 1 w), (0x0ec6#32, .pure), (0x0ec8#32, .pure),
     (0x0eca#32, .pure), (0x0ecc#32, .pure)]).flatten ++
  [(0x0ece#32, .pure)]

def c1InitTr (k' : List (BitVec 32)) : List (BitVec 32 × BioIoOp) :=
  [(0x0000#32, .pure), (0x0004#32, .pure),
   (0x0c4c#32, .pure), (0x0c4e#32, .pure), (0x0c50#32, .pure), (0x0c52#32, .evWait 1#32),
   (0x0c54#32, .pure), (0x0c56#32, .pure), (0x0c58#32, .pure)] ++
  c1PopnX17Tr k' ++
  [(0x0c5a#32, .pure), (0x0c5c#32, .pure), (0x0c5e#32, .pure)] ++
  (List.replicate 8 [(0x0c60#32, .pure), (0x0c64#32, .pure),
    (0x0c66#32, .pure), (0x0c68#32, .pure)]).flatten ++
  [(0x0c6a#32, .pure), (0x0c6c#32, .pure), (0x0c70#32, .pure), (0x0c74#32, .pure),
   (0x0c76#32, .pure), (0x0c78#32, .pure), (0x0c7a#32, .pure), (0x0c7c#32, .pure),
   (0x0c7e#32, .pure), (0x0c80#32, .pure), (0x0c82#32, .pure)]

def c1PushBbTr (bb : List (BitVec 32)) : List (BitVec 32 × BioIoOp) :=
  [(0x0cdc#32, .pure),
   (0x0ce0#32, .pure), (0x0ce2#32, .fifoPush 0 (bb.getD 0 0#32)),
   (0x0ce4#32, .pure), (0x0ce6#32, .fifoPush 0 (bb.getD 1 0#32)),
   (0x0ce8#32, .pure), (0x0cea#32, .fifoPush 0 (bb.getD 2 0#32)),
   (0x0cec#32, .pure), (0x0cee#32, .fifoPush 0 (bb.getD 3 0#32)),
   (0x0cf0#32, .pure), (0x0cf2#32, .fifoPush 0 (bb.getD 4 0#32)),
   (0x0cf4#32, .pure), (0x0cf6#32, .fifoPush 0 (bb.getD 5 0#32)),
   (0x0cf8#32, .pure), (0x0cfa#32, .fifoPush 0 (bb.getD 6 0#32)),
   (0x0cfc#32, .pure), (0x0cfe#32, .fifoPush 0 (bb.getD 7 0#32))]

def c1ScalarShiftTr (iter : Nat) : List (BitVec 32 × BioIoOp) :=
  [(0x0d40#32, .pure), (0x0d44#32, .pure), (0x0d48#32, .pure), (0x0d4c#32, .pure),
   (0x0d50#32, .pure), (0x0d52#32, .pure), (0x0d54#32, .pure), (0x0d58#32, .pure),
   (0x0d5a#32, .pure), (0x0d5c#32, .pure)] ++
  (if iter % 32 > 0 then
     [(0x0d78#32, .pure), (0x0d7c#32, .pure), (0x0d80#32, .pure), (0x0d82#32, .pure),
      (0x0d84#32, .pure), (0x0d88#32, .pure), (0x0d8c#32, .pure), (0x0d8e#32, .pure)]
   else if iter > 0 then
     [(0x0d60#32, .pure), (0x0d62#32, .pure), (0x0d64#32, .pure), (0x0d68#32, .pure),
      (0x0d6a#32, .pure), (0x0d6c#32, .pure), (0x0d6e#32, .pure), (0x0d70#32, .pure),
      (0x0d72#32, .pure), (0x0d74#32, .pure), (0x0d76#32, .pure),
      (0x0d78#32, .pure), (0x0d7c#32, .pure), (0x0d80#32, .pure), (0x0d82#32, .pure),
      (0x0d84#32, .pure), (0x0d88#32, .pure), (0x0d8c#32, .pure), (0x0d8e#32, .pure)]
   else
     [(0x0d60#32, .pure), (0x0d62#32, .pure), (0x0d64#32, .pure)]) ++
  [(0x0d90#32, .evWait (c1BarWaitMask iter)), (0x0d94#32, .pure)]

def c1RoundTr (iter : Nat) (st : Ladder4State) (rd : Ladder4Round) :
    List (BitVec 32 × BioIoOp) :=
  [(0x0c84#32, .pure), (0x0c86#32, .fifoPush 3 rd.mask),
   (0x0c88#32, .pure), (0x0c8a#32, .pure)] ++
  cswap2xTr 0x0c8c 3 1 st.z2 st.z3 ++
  [(0x0cca#32, .pure), (0x0ccc#32, .pure), (0x0cd0#32, .pure),
   (0x0cd2#32, .evWait (c1CswapWaitMask iter)), (0x0cd4#32, .pure), (0x0cd8#32, .pure)] ++
  c1FeSubX17HeadTr rd.x2s rd.z2s rd.B (c1X3WaitMask iter) ++
  feSqr012Tr 1 ++
  c1PushBbTr rd.BB ++
  [(0x0d00#32, .pure), (0x0d02#32, .pure)] ++
  (rd.AA.map fun w =>
    [(0x0d04#32, .fifoPop 1 w), (0x0d06#32, .pure), (0x0d08#32, .pure),
     (0x0d0a#32, .pure), (0x0d0c#32, .pure)]).flatten ++
  [(0x0d0e#32, .pure), (0x0d10#32, .pure), (0x0d14#32, .pure), (0x0d18#32, .pure),
   (0x0d1c#32, .evSet (c1AaDoneMask iter)),
   (0x0d1e#32, .pure), (0x0d20#32, .pure), (0x0d22#32, .pure), (0x0d24#32, .pure)] ++
  c1FeSubTr ++
  [(0x0d28#32, .pure), (0x0d2a#32, .pure), (0x0d2c#32, .pure), (0x0d30#32, .pure)] ++
  c1FeMaddA24Tr ++
  [(0x0d34#32, .pure), (0x0d36#32, .pure), (0x0d38#32, .pure), (0x0d3c#32, .pure)] ++
  c1FeMulTr ++
  c1ScalarShiftTr iter

def c1LadderLoopTr (k' u' : List (BitVec 32)) :
    Nat → Ladder4State → List (BitVec 32 × BioIoOp)
  | 0, _ => []
  | n + 1, st =>
    let rd := ladder4Round u' (scalarBitMask k' n) st
    c1RoundTr n st rd ++ c1LadderLoopTr k' u' n rd.next

def c1FinAndSgInitTr (z2 z3 z2f z2fr : List (BitVec 32)) : List (BitVec 32 × BioIoOp) :=
  [(0x0d98#32, .pure), (0x0d9a#32, .pure), (0x0d9c#32, .pure)] ++
  (List.zipWith (fun w2 w3 =>
    [(0x0d9e#32, .pure), (0x0da0#32, .fifoPush 3 w2), (0x0da2#32, .fifoPop 1 w3),
     (0x0da4#32, .pure), (0x0da6#32, .pure), (0x0da8#32, .pure), (0x0daa#32, .pure),
     (0x0dac#32, .pure), (0x0dae#32, .pure), (0x0db0#32, .pure)]) z2 z3).flatten ++
  [(0x0db2#32, .pure), (0x0db4#32, .pure), (0x0db8#32, .pure), (0x0dba#32, .evWait 1024#32),
   (0x0dbc#32, .pure), (0x0dbe#32, .pure)] ++
  (z2f.map fun w =>
    [(0x0dc0#32, .pure), (0x0dc2#32, .fifoPush 0 w), (0x0dc4#32, .pure),
     (0x0dc6#32, .pure), (0x0dc8#32, .pure)]).flatten ++
  [(0x0dca#32, .pure), (0x0dcc#32, .pure), (0x0dce#32, .pure)] ++
  c1PopnX17Tr z2fr ++
  [(0x0dd0#32, .pure), (0x0dd2#32, .pure), (0x0dd4#32, .pure),
   (0x0dd6#32, .pure), (0x0dd8#32, .pure), (0x0dda#32, .pure)] ++
  (List.replicate 6 [(0x0ddc#32, .pure), (0x0dde#32, .pure),
    (0x0de0#32, .pure), (0x0de2#32, .pure)]).flatten ++
  [(0x0de4#32, .pure), (0x0de8#32, .pure), (0x0dea#32, .pure), (0x0dec#32, .pure),
   (0x0dee#32, .pure), (0x0df0#32, .fifoPush 3 0xffffffed#32),
   (0x0df2#32, .pure), (0x0df4#32, .fifoPush 3 0xffffffff#32),
   (0x0df6#32, .pure), (0x0df8#32, .fifoPush 3 (z2fr.getD 0 0#32)),
   (0x0dfa#32, .pure), (0x0dfc#32, .fifoPush 3 (z2fr.getD 1 0#32)),
   (0x0dfe#32, .pure), (0x0e00#32, .pure), (0x0e04#32, .evSet 256#24), (0x0e06#32, .pure)]

def c1SgRoundTr (r : Nat) (rd : Sg4Round) : List (BitVec 32 × BioIoOp) :=
  let nU := sgNu r
  [(0x0e08#32, .fifoPop 1 rd.u), (0x0e0a#32, .fifoPop 1 rd.v),
   (0x0e0c#32, .pure), (0x0e10#32, .pure),
   (0x0e14#32, .pure), (0x0e18#32, .pure), (0x0e1c#32, .pure), (0x0e20#32, .pure),
   (0x0e24#32, .pure), (0x0e26#32, .pure), (0x0e28#32, .pure), (0x0e2c#32, .pure),
   (0x0e2e#32, .pure), (0x0e30#32, .pure), (0x0e34#32, .pure), (0x0e38#32, .pure),
   (0x0e3a#32, .pure), (0x0e3c#32, .pure), (0x0e3e#32, .pure),
   (0x0e40#32, .fifoPush 0 rd.fNew0),
   (0x0e42#32, .fifoPop 1 rd.q), (0x0e44#32, .fifoPop 1 rd.rr),
   (0x0e46#32, .pure), (0x0e48#32, .pure), (0x0e4a#32, .pure),
   (0x0e4c#32, .pure), (0x0e50#32, .pure), (0x0e52#32, .pure), (0x0e54#32, .pure)] ++
  (if r < 8 then [(0x0e58#32, .pure)] else []) ++
  [(0x0e5a#32, .pure), (0x0e5c#32, .pure), (0x0e5e#32, .pure), (0x0e60#32, .pure),
   (0x0e62#32, .pure), (0x0e64#32, .pure)] ++
  c1SgUpdateFgTr nU ++
  [(0x0e66#32, .pure), (0x0e68#32, .pure), (0x0e6a#32, .pure), (0x0e6c#32, .pure),
   (0x0e6e#32, .pure), (0x0e70#32, .pure), (0x0e72#32, .pure)] ++
  c1SgUpdateFgTr nU ++
  [(0x0e74#32, .pure), (0x0e76#32, .pure), (0x0e78#32, .pure), (0x0e7a#32, .pure)] ++
  (List.replicate (nU + 1) [(0x0e7c#32, .pure), (0x0e7e#32, .pure),
    (0x0e80#32, .pure), (0x0e82#32, .pure), (0x0e84#32, .pure)]).flatten ++
  [(0x0e88#32, .pure), (0x0e8c#32, .pure), (0x0e8e#32, .evWait 128#32),
   (0x0e90#32, .evClr 128#24), (0x0e92#32, .pure),
   (0x0e94#32, .pure), (0x0e98#32, .pure)] ++
  (if r < 18 then
     [(0x0e9a#32, .pure), (0x0e9c#32, .fifoPush 3 (rd.next.f.getD 0 0#32)),
      (0x0e9e#32, .pure), (0x0ea0#32, .fifoPush 3 (rd.next.f.getD 1 0#32)),
      (0x0ea2#32, .pure), (0x0ea4#32, .fifoPush 3 (rd.next.g.getD 0 0#32)),
      (0x0ea6#32, .pure), (0x0ea8#32, .fifoPush 3 (rd.next.g.getD 1 0#32)),
      (0x0eaa#32, .pure), (0x0eac#32, .pure), (0x0eb0#32, .evSet 256#24),
      (0x0eb2#32, .pure)]
   else [])

def c1SgLoopTr (z2fr : List (BitVec 32)) : Nat → List (BitVec 32 × BioIoOp)
  | 0 => []
  | r + 1 =>
    let st := sg4Run z2fr r
    c1SgLoopTr z2fr r ++ c1SgRoundTr r (sg4Step r st)

def c1SgLastTr (z2fr : List (BitVec 32)) : List (BitVec 32 × BioIoOp) :=
  let st := sg4Run z2fr 19
  let (_, u, v, _, _) := divstepsN_bv32 2 st.m (st.f.getD 0 0#32) (st.g.getD 0 0#32)
  let fFinal := sgUpdateFg u v (st.f.take 3) (st.g.take 3)
  [(0x0e08#32, .fifoPop 1 u), (0x0e0a#32, .fifoPop 1 v),
   (0x0e0c#32, .pure), (0x0e10#32, .pure),
   (0x0eb4#32, .pure), (0x0eb6#32, .pure), (0x0eb8#32, .pure),
   (0x0eba#32, .pure), (0x0ebc#32, .pure)] ++
  c1SgUpdateFgTr 2 ++
  [(0x0ebe#32, .fifoPush 0 (fFinal.getD 2 0#32))]

def c1FullTr (k u : List (BitVec 32)) : List (BitVec 32 × BioIoOp) :=
  let k' := clampK4 k
  let u' := clearU4 u
  let st255 := ladder4After255 k' u'
  let z2f := ladder4FinalZ2 k' u'
  let z2fr := feFreeze8 z2f
  c1InitTr k' ++ c1LadderLoopTr k' u' 255 (ladder4Init u') ++
  c1FinAndSgInitTr st255.z2 st255.z3 z2f z2fr ++ c1SgLoopTr z2fr 19 ++ c1SgLastTr z2fr

def c1FullPcs : List (BitVec 32) :=
  (c1FullTr (List.replicate 8 0#32) (List.replicate 8 0#32)).map Prod.fst

end

/-! ## 2. Secret-Independent PC Projection -/

private theorem map_fst_c1PopnX17Tr {a b : List (BitVec 32)} (ha : a.length = 8) (hb : b.length =
    8) :
    (c1PopnX17Tr a).map Prod.fst = (c1PopnX17Tr b).map Prod.fst := by
  rcases a with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    (try simp at ha; done)
  rcases b with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    (try simp at hb; done)
  rfl

private theorem map_fst_c1InitTr {k1 k2 : List (BitVec 32)} (h1 : k1.length = 8) (h2 : k2.length =
    8) :
    (c1InitTr k1).map Prod.fst = (c1InitTr k2).map Prod.fst := by
  simp only [c1InitTr, List.map_append, map_fst_c1PopnX17Tr h1 h2]

private theorem map_fst_c1PushBbTr (a b : List (BitVec 32)) :
    (c1PushBbTr a).map Prod.fst = (c1PushBbTr b).map Prod.fst := rfl

private theorem map_fst_c1RoundTr (iter : Nat) {u' : List (BitVec 32)} (hu : u'.length = 8)
    {kt : BitVec 32} {st : Ladder4State}
    (hx2 : st.x2.length = 8) (hz2 : st.z2.length = 8)
    (hx3 : st.x3.length = 8) (hz3 : st.z3.length = 8) :
    (c1RoundTr iter st (ladder4Round u' kt st)).map Prod.fst =
      (c1RoundTr iter (ladder4Init (List.replicate 8 0#32))
        (ladder4Round (List.replicate 8 0#32) 0#32 (ladder4Init (List.replicate 8 0#32)))).map
        Prod.fst := by
  have hl1 := drv_ladder4Round_lens hu (kt := kt) hx2 hz2 hx3 hz3
  have hl2 := drv_ladder4Round_lens (u' := List.replicate 8 0#32) rfl (kt := 0#32)
    (st := ladder4Init (List.replicate 8 0#32)) rfl rfl rfl rfl
  have hAA : ∀ l1 l2 : List (BitVec 32), l1.length = 8 → l2.length = 8 →
      ((l1.map fun w => [(0x0d04#32, BioIoOp.fifoPop 1 w), (0x0d06#32, .pure), (0x0d08#32, .pure),
        (0x0d0a#32, .pure), (0x0d0c#32, .pure)]).flatten).map Prod.fst =
      ((l2.map fun w => [(0x0d04#32, BioIoOp.fifoPop 1 w), (0x0d06#32, .pure), (0x0d08#32, .pure),
        (0x0d0a#32, .pure), (0x0d0c#32, .pure)]).flatten).map Prod.fst := by
    intro l1 l2 h1 h2
    rcases l1 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
      (try simp at h1; done)
    rcases l2 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
      (try simp at h2; done)
    rfl
  simp only [c1RoundTr, List.map_append, List.map_cons, List.map_nil,
    cswap2xTr_pcs _ _ _ _ _ hz2 hz3,
    cswap2xTr_pcs _ _ _ _ _ (show (ladder4Init (List.replicate 8 0#32)).z2.length = 8 from rfl)
      (show (ladder4Init (List.replicate 8 0#32)).z3.length = 8 from rfl),
    c1FeSubX17HeadTr_pcs _ _ _ _ hl1.1 hl1.2.1 hl1.2.2.2.2.2.1,
    c1FeSubX17HeadTr_pcs _ _ _ _ hl2.1 hl2.2.1 hl2.2.2.2.2.2.1,
    map_fst_c1PushBbTr _ (ladder4Round (List.replicate 8 0#32) 0#32
      (ladder4Init (List.replicate 8 0#32))).BB,
    hAA _ _ hl1.2.2.2.2.2.2.2.2.1 hl2.2.2.2.2.2.2.2.2.1]

private theorem map_fst_c1LadderLoopTr (n : Nat) :
    ∀ (k1 u1 k2 u2 : List (BitVec 32)), u1.length = 8 → u2.length = 8 →
    ∀ (st1 st2 : Ladder4State),
      st1.x2.length = 8 → st1.z2.length = 8 → st1.x3.length = 8 → st1.z3.length = 8 →
      st2.x2.length = 8 → st2.z2.length = 8 → st2.x3.length = 8 → st2.z3.length = 8 →
      (c1LadderLoopTr k1 u1 n st1).map Prod.fst = (c1LadderLoopTr k2 u2 n st2).map Prod.fst := by
  induction n with
  | zero => intros; rfl
  | succ m ih =>
    intro k1 u1 k2 u2 hu1 hu2 st1 st2 hx21 hz21 hx31 hz31 hx22 hz22 hx32 hz32
    have hl1 := drv_ladder4Round_lens hu1 (kt := scalarBitMask k1 m) hx21 hz21 hx31 hz31
    have hl2 := drv_ladder4Round_lens hu2 (kt := scalarBitMask k2 m) hx22 hz22 hx32 hz32
    simp only [c1LadderLoopTr, List.map_append]
    rw [map_fst_c1RoundTr m hu1 hx21 hz21 hx31 hz31,
      ← map_fst_c1RoundTr m hu2 hx22 hz22 hx32 hz32,
      ih k1 u1 k2 u2 hu1 hu2 _ _
        hl1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hl1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        hl1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hl1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
        hl2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hl2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        hl2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hl2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]

private theorem map_fst_c1FinAndSgInitTr {a2 a3 af afr b2 b3 bf bfr : List (BitVec 32)}
    (ha2 : a2.length = 8) (ha3 : a3.length = 8) (haf : af.length = 8) (hafr : afr.length = 8)
    (hb2 : b2.length = 8) (hb3 : b3.length = 8) (hbf : bf.length = 8) (hbfr : bfr.length = 8) :
    (c1FinAndSgInitTr a2 a3 af afr).map Prod.fst =
      (c1FinAndSgInitTr b2 b3 bf bfr).map Prod.fst := by
  rcases a2 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    (try simp at ha2; done)
  rcases a3 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    (try simp at ha3; done)
  rcases af with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    (try simp at haf; done)
  rcases afr with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    (try simp at hafr; done)
  rcases b2 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    (try simp at hb2; done)
  rcases b3 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    (try simp at hb3; done)
  rcases bf with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    (try simp at hbf; done)
  rcases bfr with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    (try simp at hbfr; done)
  rfl

private theorem map_fst_c1SgRoundTr (r : Nat) (rd1 rd2 : Sg4Round) :
    (c1SgRoundTr r rd1).map Prod.fst = (c1SgRoundTr r rd2).map Prod.fst := by
  unfold c1SgRoundTr
  simp only [List.map_append]
  split <;> split <;> rfl

private theorem map_fst_c1SgLoopTr (n : Nat) (z1 z2 : List (BitVec 32)) :
    (c1SgLoopTr z1 n).map Prod.fst = (c1SgLoopTr z2 n).map Prod.fst := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [c1SgLoopTr, List.map_append, ih, map_fst_c1SgRoundTr k _ (sg4Step k (sg4Run z2 k))]

private theorem map_fst_c1SgLastTr (z1 z2 : List (BitVec 32)) :
    (c1SgLastTr z1).map Prod.fst = (c1SgLastTr z2).map Prod.fst := by
  unfold c1SgLastTr
  simp only [List.map_append, List.map_cons, List.map_nil]

public section

theorem c1FullTr_pcs (k u : List (BitVec 32)) (hk : k.length = 8) (hu : u.length = 8) :
    (c1FullTr k u).map Prod.fst = c1FullPcs := by
  have hk' := drv_clampK4_len hk
  have hu' := drv_clearU4_len hu
  have hk0 : (clampK4 (List.replicate 8 0#32)).length = 8 := rfl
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
  simp only [c1FullPcs, c1FullTr, ladder4After255, List.map_append]
  rw [map_fst_c1InitTr hk' hk0,
    map_fst_c1LadderLoopTr 255 (clampK4 k) (clearU4 u)
      (clampK4 (List.replicate 8 0#32)) (clearU4 (List.replicate 8 0#32)) hu' hu0
      (ladder4Init (clearU4 u)) (ladder4Init (clearU4 (List.replicate 8 0#32)))
      rfl rfl hu' rfl rfl rfl hu0 rfl,
    map_fst_c1FinAndSgInitTr hl1.2.1 hl1.2.2.2 hz2f1 hz1 hl0.2.1 hl0.2.2.2 hz2f0 hz0,
    map_fst_c1SgLoopTr 19,
    map_fst_c1SgLastTr]

end

/-! ## 3. Core 1 Static Decode Certificates -/

private noncomputable def c1StartOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0000, .imm .lui .x2 .x0 1, 4)]

private noncomputable def c1InitWaitOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0c4c, .imm .addi .x2 .x2 (-176), 2), (0x0c4e, .imm .addi .x10 .x0 1, 2),
   (0x0c50, .bin .add .x27 .x0 .x10, 2)]

private noncomputable def c1InitPopKOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0c54, .imm .addi .x10 .x2 128, 2), (0x0c56, .imm .addi .x12 .x0 8, 2)]

private noncomputable def c1ZeroHeadOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0c5a, .bin .add .x10 .x0 .x2, 2), (0x0c5c, .imm .addi .x12 .x0 8, 2), (0x0c5e, .nop, 2)]

private noncomputable def c1ZeroBodyOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0c60, .sw .x0 .x10 0, 4), (0x0c64, .imm .addi .x10 .x10 4, 2),
   (0x0c66, .imm .addi .x12 .x12 (-1), 2)]

private noncomputable def c1InitTailOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0c6a, .lw .x10 .x2 156, 2), (0x0c6c, .imm .slli .x10 .x10 1, 4),
   (0x0c70, .imm .srai .x26 .x10 31, 4), (0x0c74, .imm .slli .x10 .x10 1, 2),
   (0x0c76, .sw .x10 .x2 172, 2), (0x0c78, .imm .addi .x10 .x0 30, 2),
   (0x0c7a, .sw .x10 .x2 160, 2), (0x0c7c, .sw .x26 .x2 164, 2),
   (0x0c7e, .imm .addi .x10 .x0 7, 2), (0x0c80, .sw .x10 .x2 168, 2),
   (0x0c82, .imm .addi .x6 .x0 8, 2)]

private noncomputable def c1LoopHeadOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0c84, .bin .add .x12 .x0 .x26, 2), (0x0c86, .fifoPush 3 .x12, 2),
   (0x0c88, .bin .add .x10 .x0 .x2, 2), (0x0c8a, .imm .addi .x11 .x0 2, 2)]

private noncomputable def c1WaitCswapOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0cca, .imm .addi .x10 .x2 32, 2), (0x0ccc, .imm .slli .x13 .x6 4, 4),
   (0x0cd0, .bin .add .x27 .x0 .x13, 2)]

private noncomputable def c1PreSubX17Ops : List (Nat × MiniOp4 × Nat) :=
  [(0x0cd4, .imm .addi .x12 .x2 0, 4)]

private noncomputable def c1PushBbOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0cdc, .imm .addi .x10 .x2 32, 4),
   (0x0ce0, .lw .x14 .x10 0, 2), (0x0ce2, .fifoPush 0 .x14, 2),
   (0x0ce4, .lw .x14 .x10 4, 2), (0x0ce6, .fifoPush 0 .x14, 2),
   (0x0ce8, .lw .x14 .x10 8, 2), (0x0cea, .fifoPush 0 .x14, 2),
   (0x0cec, .lw .x14 .x10 12, 2), (0x0cee, .fifoPush 0 .x14, 2),
   (0x0cf0, .lw .x14 .x10 16, 2), (0x0cf2, .fifoPush 0 .x14, 2),
   (0x0cf4, .lw .x14 .x10 20, 2), (0x0cf6, .fifoPush 0 .x14, 2),
   (0x0cf8, .lw .x14 .x10 24, 2), (0x0cfa, .fifoPush 0 .x14, 2),
   (0x0cfc, .lw .x14 .x10 28, 2), (0x0cfe, .fifoPush 0 .x14, 2)]

private noncomputable def c1PopAaHeadOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0d00, .imm .addi .x10 .x2 96, 2), (0x0d02, .imm .addi .x11 .x0 8, 2)]

private noncomputable def c1PopAaBodyOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0d04, .fifoPop .x14 1, 2), (0x0d06, .sw .x14 .x10 0, 2),
   (0x0d08, .imm .addi .x10 .x10 4, 2), (0x0d0a, .imm .addi .x11 .x11 (-1), 2)]

private noncomputable def c1SetAaPreSubOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0d0e, .lw .x13 .x2 160, 2), (0x0d10, .imm .andi .x13 .x13 1, 4),
   (0x0d14, .imm .addi .x14 .x0 32, 4), (0x0d18, .bin .sll .x14 .x14 .x13, 4),
   (0x0d1c, .evSet .x14, 2), (0x0d1e, .imm .addi .x10 .x2 64, 2),
   (0x0d20, .imm .addi .x11 .x2 96, 2), (0x0d22, .imm .addi .x12 .x2 32, 2)]

private noncomputable def c1PreMaddOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0d28, .imm .addi .x10 .x2 32, 2), (0x0d2a, .imm .addi .x11 .x2 64, 2),
   (0x0d2c, .imm .addi .x12 .x2 96, 4)]

private noncomputable def c1PreMulOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0d34, .bin .add .x10 .x0 .x2, 2), (0x0d36, .imm .addi .x11 .x2 64, 2),
   (0x0d38, .imm .addi .x12 .x2 32, 4)]

private noncomputable def c1ShiftHeadOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0d40, .lw .x10 .x2 160, 4), (0x0d44, .imm .andi .x11 .x10 1, 4),
   (0x0d48, .imm .addi .x12 .x0 2, 4), (0x0d4c, .bin .sll .x12 .x12 .x11, 4),
   (0x0d50, .bin .add .x27 .x0 .x12, 2), (0x0d52, .imm .addi .x10 .x10 (-1), 2),
   (0x0d54, .imm .xori .x6 .x12 6, 4), (0x0d58, .imm .slli .x6 .x6 2, 2),
   (0x0d5a, .sw .x10 .x2 160, 2)]

private noncomputable def c1ShiftWordChkOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0d60, .lw .x10 .x2 168, 2), (0x0d62, .imm .addi .x10 .x10 (-1), 2)]

private noncomputable def c1ShiftReloadOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0d68, .sw .x10 .x2 168, 2), (0x0d6a, .imm .slli .x10 .x10 2, 2),
   (0x0d6c, .imm .addi .x11 .x2 128, 2), (0x0d6e, .bin .add .x11 .x11 .x10, 2),
   (0x0d70, .lw .x10 .x11 0, 2), (0x0d72, .sw .x10 .x2 172, 2),
   (0x0d74, .imm .addi .x10 .x0 31, 2), (0x0d76, .sw .x10 .x2 160, 2)]

private noncomputable def c1ShiftBitOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0d78, .lw .x10 .x2 172, 4), (0x0d7c, .imm .srai .x13 .x10 31, 4),
   (0x0d80, .imm .slli .x10 .x10 1, 2), (0x0d82, .sw .x10 .x2 172, 2),
   (0x0d84, .lw .x14 .x2 164, 4), (0x0d88, .bin .xor .x26 .x14 .x13, 4),
   (0x0d8c, .sw .x13 .x2 164, 2), (0x0d8e, .imm .addi .x10 .x0 0, 2)]

private noncomputable def c1FinSwHeadOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0d98, .lw .x12 .x2 164, 2), (0x0d9a, .bin .add .x10 .x0 .x2, 2),
   (0x0d9c, .imm .addi .x11 .x0 8, 2)]

private noncomputable def c1FinSwBodyOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0d9e, .lw .x13 .x10 0, 2), (0x0da0, .fifoPush 3 .x13, 2),
   (0x0da2, .fifoPop .x14 1, 2), (0x0da4, .bin .xor .x14 .x14 .x13, 2),
   (0x0da6, .bin .and .x14 .x14 .x12, 2), (0x0da8, .bin .xor .x13 .x13 .x14, 2),
   (0x0daa, .sw .x13 .x10 0, 2), (0x0dac, .imm .addi .x10 .x10 4, 2),
   (0x0dae, .imm .addi .x11 .x11 (-1), 2)]

private noncomputable def c1Wait10Ops : List (Nat × MiniOp4 × Nat) :=
  [(0x0db2, .nop, 2), (0x0db4, .imm .addi .x13 .x0 1024, 4),
   (0x0db8, .bin .add .x27 .x0 .x13, 2)]

private noncomputable def c1SendZ2HeadOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0dbc, .bin .add .x10 .x0 .x2, 2), (0x0dbe, .imm .addi .x11 .x0 8, 2)]

private noncomputable def c1SendZ2BodyOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0dc0, .lw .x13 .x10 0, 2), (0x0dc2, .fifoPush 0 .x13, 2),
   (0x0dc4, .imm .addi .x10 .x10 4, 2), (0x0dc6, .imm .addi .x11 .x11 (-1), 2)]

private noncomputable def c1PopZ2frOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0dca, .imm .addi .x10 .x2 36, 2), (0x0dcc, .imm .addi .x12 .x0 8, 2)]

private noncomputable def c1InitFgHeadOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0dd0, .sw .x0 .x2 68, 2), (0x0dd2, .imm .addi .x13 .x0 (-19), 2),
   (0x0dd4, .sw .x13 .x2 0, 2), (0x0dd6, .imm .addi .x10 .x2 4, 2),
   (0x0dd8, .imm .addi .x12 .x0 6, 2), (0x0dda, .imm .addi .x13 .x0 (-1), 2)]

private noncomputable def c1InitFgBodyOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0ddc, .sw .x13 .x10 0, 2), (0x0dde, .imm .addi .x10 .x10 4, 2),
   (0x0de0, .imm .addi .x12 .x12 (-1), 2)]

private noncomputable def c1InitFgTailOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0de4, .imm .lui .x13 .x0 524288, 4), (0x0de8, .imm .addi .x13 .x13 (-1), 2),
   (0x0dea, .sw .x13 .x2 28, 2), (0x0dec, .sw .x0 .x2 32, 2),
   (0x0dee, .imm .addi .x11 .x0 (-19), 2), (0x0df0, .fifoPush 3 .x11, 2),
   (0x0df2, .imm .addi .x12 .x0 (-1), 2), (0x0df4, .fifoPush 3 .x12, 2),
   (0x0df6, .lw .x5 .x2 36, 2), (0x0df8, .fifoPush 3 .x5, 2),
   (0x0dfa, .lw .x6 .x2 40, 2), (0x0dfc, .fifoPush 3 .x6, 2),
   (0x0dfe, .nop, 2), (0x0e00, .imm .addi .x13 .x0 256, 4),
   (0x0e04, .evSet .x13, 2), (0x0e06, .imm .addi .x26 .x0 20, 2)]

private noncomputable def c1SgHeadOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0e08, .fifoPop .x8 1, 2), (0x0e0a, .fifoPop .x9 1, 2),
   (0x0e0c, .imm .addi .x26 .x26 (-1), 4)]

private noncomputable def c1SgLimb0AOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0e14, .bin .mul .x15 .x8 .x11, 4), (0x0e18, .bin .mulhsu .x3 .x8 .x11, 4),
   (0x0e1c, .bin .mul .x13 .x9 .x5, 4), (0x0e20, .bin .mulhsu .x4 .x9 .x5, 4),
   (0x0e24, .bin .add .x15 .x15 .x13, 2), (0x0e26, .bin .add .x3 .x3 .x4, 2),
   (0x0e28, .bin .sltu .x13 .x15 .x13, 4), (0x0e2c, .imm .srli .x15 .x15 30, 2),
   (0x0e2e, .bin .add .x3 .x3 .x13, 2)]

private noncomputable def c1SgLimb0BOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0e30, .bin .mul .x13 .x8 .x12, 4), (0x0e34, .bin .mul .x14 .x9 .x6, 4),
   (0x0e38, .bin .add .x13 .x13 .x14, 2), (0x0e3a, .bin .add .x13 .x13 .x3, 2),
   (0x0e3c, .imm .slli .x13 .x13 2, 2), (0x0e3e, .bin .or .x13 .x13 .x15, 2),
   (0x0e40, .fifoPush 0 .x13, 2), (0x0e42, .fifoPop .x13 1, 2),
   (0x0e44, .fifoPop .x14 1, 2), (0x0e46, .sw .x13 .x2 116, 2),
   (0x0e48, .sw .x14 .x2 120, 2), (0x0e4a, .nop, 2),
   (0x0e4c, .imm .srli .x6 .x26 1, 4), (0x0e50, .imm .addi .x6 .x6 2, 2),
   (0x0e52, .imm .addi .x14 .x0 8, 2)]

private noncomputable def c1SgClamp8Ops : List (Nat × MiniOp4 × Nat) :=
  [(0x0e58, .imm .addi .x6 .x0 8, 2)]

private noncomputable def c1SgCallFOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0e5a, .nop, 2), (0x0e5c, .sw .x6 .x2 124, 2),
   (0x0e5e, .imm .addi .x10 .x2 72, 2), (0x0e60, .bin .add .x11 .x0 .x2, 2),
   (0x0e62, .imm .addi .x12 .x2 36, 2)]

private noncomputable def c1SgCallGOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0e66, .lw .x8 .x2 116, 2), (0x0e68, .lw .x9 .x2 120, 2),
   (0x0e6a, .lw .x6 .x2 124, 2), (0x0e6c, .imm .addi .x10 .x2 36, 2),
   (0x0e6e, .bin .add .x11 .x0 .x2, 2), (0x0e70, .bin .add .x12 .x0 .x10, 2)]

private noncomputable def c1SgCopyHeadOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0e74, .lw .x6 .x2 124, 2), (0x0e76, .imm .addi .x6 .x6 1, 2),
   (0x0e78, .bin .add .x10 .x0 .x2, 2), (0x0e7a, .nop, 2)]

private noncomputable def c1SgCopyBodyOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0e7c, .lw .x14 .x10 72, 2), (0x0e7e, .sw .x14 .x10 0, 2),
   (0x0e80, .imm .addi .x10 .x10 4, 2), (0x0e82, .imm .addi .x6 .x6 (-1), 2)]

private noncomputable def c1SgWait7Ops : List (Nat × MiniOp4 × Nat) :=
  [(0x0e88, .imm .addi .x13 .x0 128, 4), (0x0e8c, .bin .add .x27 .x0 .x13, 2)]

private noncomputable def c1SgClrChkOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0e90, .evClr .x13, 2), (0x0e92, .nop, 2), (0x0e94, .imm .addi .x14 .x26 (-1), 4)]

private noncomputable def c1SgSendNextOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0e9a, .lw .x11 .x2 0, 2), (0x0e9c, .fifoPush 3 .x11, 2),
   (0x0e9e, .lw .x12 .x2 4, 2), (0x0ea0, .fifoPush 3 .x12, 2),
   (0x0ea2, .lw .x5 .x2 36, 2), (0x0ea4, .fifoPush 3 .x5, 2),
   (0x0ea6, .lw .x6 .x2 40, 2), (0x0ea8, .fifoPush 3 .x6, 2),
   (0x0eaa, .nop, 2), (0x0eac, .imm .addi .x13 .x0 256, 4),
   (0x0eb0, .evSet .x13, 2)]

private noncomputable def c1SgLastCallOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0eb4, .imm .addi .x10 .x2 72, 2), (0x0eb6, .bin .add .x11 .x0 .x2, 2),
   (0x0eb8, .imm .addi .x12 .x2 36, 2), (0x0eba, .imm .addi .x6 .x0 2, 2)]

private noncomputable def c1SgPushSignOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0ebe, .fifoPush 0 .x15, 2)]

private noncomputable def c1PopnBodyOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0ec4, .fifoPop .x14 1, 2), (0x0ec6, .sw .x14 .x10 0, 2),
   (0x0ec8, .imm .addi .x10 .x10 4, 2), (0x0eca, .imm .addi .x12 .x12 (-1), 2)]

private theorem c1Drv_dec1 :
    decodeSLBlock4 1 0x0000 1 = some c1StartOps ∧
    checkJal4At 1 0x0004 .x0 0x0c48 4 = true ∧
    decodeSLBlock4 1 0x0c4c 3 = some c1InitWaitOps ∧
    checkEvWait4At 1 0x0c52 .x10 2 = true ∧
    decodeSLBlock4 1 0x0c54 2 = some c1InitPopKOps ∧
    checkJal4At 1 0x0c58 .x1 620 2 = true ∧
    decodeSLBlock4 1 0x0c5a 3 = some c1ZeroHeadOps ∧
    decodeSLBlock4 1 0x0c60 3 = some c1ZeroBodyOps ∧
    checkBranch4At 1 0x0c68 1 .x12 .x0 (-8) 2 = true ∧
    decodeSLBlock4 1 0x0c6a 11 = some c1InitTailOps :=
  ⟨by decide, by decide, by decide, by decide, by decide,
   by decide, by decide, by decide, by decide, by decide⟩

private theorem c1Drv_dec2 :
    decodeSLBlock4 1 0x0c84 4 = some c1LoopHeadOps ∧
    decodeSLBlock4 1 0x0cca 3 = some c1WaitCswapOps ∧
    checkEvWait4At 1 0x0cd2 .x13 2 = true ∧
    decodeSLBlock4 1 0x0cd4 1 = some c1PreSubX17Ops ∧
    checkJal4At 1 0x0cd8 .x1 (-3280) 4 = true ∧
    decodeSLBlock4 1 0x0cdc 17 = some c1PushBbOps ∧
    decodeSLBlock4 1 0x0d00 2 = some c1PopAaHeadOps ∧
    decodeSLBlock4 1 0x0d04 4 = some c1PopAaBodyOps ∧
    checkBranch4At 1 0x0d0c 1 .x11 .x0 (-8) 2 = true ∧
    decodeSLBlock4 1 0x0d0e 8 = some c1SetAaPreSubOps ∧
    checkJal4At 1 0x0d24 .x1 (-3112) 4 = true :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide,
   by decide, by decide, by decide, by decide, by decide⟩

private theorem c1Drv_dec3 :
    decodeSLBlock4 1 0x0d28 3 = some c1PreMaddOps ∧
    checkJal4At 1 0x0d30 .x1 (-2944) 4 = true ∧
    decodeSLBlock4 1 0x0d34 3 = some c1PreMulOps ∧
    checkJal4At 1 0x0d3c .x1 (-2852) 4 = true ∧
    decodeSLBlock4 1 0x0d40 9 = some c1ShiftHeadOps ∧
    checkBranch4At 1 0x0d5c 3 .x10 .x0 28 4 = true ∧
    decodeSLBlock4 1 0x0d60 2 = some c1ShiftWordChkOps ∧
    checkBranch4At 1 0x0d64 2 .x10 .x0 44 4 = true ∧
    decodeSLBlock4 1 0x0d68 8 = some c1ShiftReloadOps ∧
    decodeSLBlock4 1 0x0d78 8 = some c1ShiftBitOps ∧
    checkEvWait4At 1 0x0d90 .x11 4 = true ∧
    checkBranch4At 1 0x0d94 3 .x10 .x0 (-272) 4 = true :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide,
   by decide, by decide, by decide, by decide, by decide, by decide⟩

private theorem c1Drv_dec4 :
    decodeSLBlock4 1 0x0d98 3 = some c1FinSwHeadOps ∧
    decodeSLBlock4 1 0x0d9e 9 = some c1FinSwBodyOps ∧
    checkBranch4At 1 0x0db0 1 .x11 .x0 (-18) 2 = true ∧
    decodeSLBlock4 1 0x0db2 3 = some c1Wait10Ops ∧
    checkEvWait4At 1 0x0dba .x13 2 = true ∧
    decodeSLBlock4 1 0x0dbc 2 = some c1SendZ2HeadOps ∧
    decodeSLBlock4 1 0x0dc0 4 = some c1SendZ2BodyOps ∧
    checkBranch4At 1 0x0dc8 1 .x11 .x0 (-8) 2 = true ∧
    decodeSLBlock4 1 0x0dca 2 = some c1PopZ2frOps ∧
    checkJal4At 1 0x0dce .x1 246 2 = true :=
  ⟨by decide, by decide, by decide, by decide, by decide,
   by decide, by decide, by decide, by decide, by decide⟩

private theorem c1Drv_dec5 :
    decodeSLBlock4 1 0x0dd0 6 = some c1InitFgHeadOps ∧
    decodeSLBlock4 1 0x0ddc 3 = some c1InitFgBodyOps ∧
    checkBranch4At 1 0x0de2 1 .x12 .x0 (-6) 2 = true ∧
    decodeSLBlock4 1 0x0de4 16 = some c1InitFgTailOps ∧
    decodeSLBlock4 1 0x0e08 3 = some c1SgHeadOps ∧
    checkBranch4At 1 0x0e10 0 .x26 .x0 164 4 = true ∧
    decodeSLBlock4 1 0x0e14 9 = some c1SgLimb0AOps ∧
    decodeSLBlock4 1 0x0e30 15 = some c1SgLimb0BOps ∧
    checkBranch4At 1 0x0e54 2 .x6 .x14 6 4 = true ∧
    decodeSLBlock4 1 0x0e58 1 = some c1SgClamp8Ops :=
  ⟨by decide, by decide, by decide, by decide, by decide,
   by decide, by decide, by decide, by decide, by decide⟩

private theorem c1Drv_dec6 :
    decodeSLBlock4 1 0x0e5a 5 = some c1SgCallFOps ∧
    checkJal4At 1 0x0e64 .x1 (-696) 2 = true ∧
    decodeSLBlock4 1 0x0e66 6 = some c1SgCallGOps ∧
    checkJal4At 1 0x0e72 .x1 (-710) 2 = true ∧
    decodeSLBlock4 1 0x0e74 4 = some c1SgCopyHeadOps ∧
    decodeSLBlock4 1 0x0e7c 4 = some c1SgCopyBodyOps ∧
    checkBranch4At 1 0x0e84 1 .x6 .x0 (-8) 4 = true ∧
    decodeSLBlock4 1 0x0e88 2 = some c1SgWait7Ops ∧
    checkEvWait4At 1 0x0e8e .x14 2 = true ∧
    decodeSLBlock4 1 0x0e90 3 = some c1SgClrChkOps ∧
    checkBranch4At 1 0x0e98 0 .x14 .x0 (-144) 2 = true :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide,
   by decide, by decide, by decide, by decide, by decide⟩

private theorem c1Drv_dec7 :
    decodeSLBlock4 1 0x0e9a 11 = some c1SgSendNextOps ∧
    checkJal4At 1 0x0eb2 .x0 (-170) 2 = true ∧
    decodeSLBlock4 1 0x0eb4 4 = some c1SgLastCallOps ∧
    checkJal4At 1 0x0ebc .x1 (-784) 2 = true ∧
    decodeSLBlock4 1 0x0ebe 1 = some c1SgPushSignOps ∧
    checkJal4At 1 0x0ec0 .x0 0 2 = true ∧
    decodeSLBlock4 1 0x0ec4 4 = some c1PopnBodyOps ∧
    checkBranch4At 1 0x0ecc 1 .x12 .x0 (-8) 2 = true ∧
    checkJalr4At 1 0x0ece .x1 = true :=
  ⟨by decide, by decide, by decide, by decide, by decide,
   by decide, by decide, by decide, by decide⟩

/-! ## 4. Core 1 Stack & Parametric Inductive Loop Helpers -/

@[expose] public def c1Sp : BitVec 32 := 0x0f50#32

private theorem c1_stack_ok (ofs : Nat) (h : ofs ≤ 172) (ha : ofs % 4 = 0) :
    isCoreStackAddr 1 (c1Sp + BitVec.ofNat 32 ofs) := by
  have ht : (c1Sp + BitVec.ofNat 32 ofs).toNat = 3920 + ofs := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have hsp : (c1Sp : BitVec 32).toNat = 3920 := rfl
    have hmod : ofs % 2 ^ 32 = ofs := Nat.mod_eq_of_lt (by omega)
    rw [hsp, hmod]
    exact Nat.mod_eq_of_lt (by omega)
  have hcb : coreStackBase 1 = 0x0f14 := rfl
  exact ⟨by rw [hcb]; omega, by omega, by omega⟩

private theorem c1_local_ok (ofs : Nat) (h : ofs ≤ 172) (ha : ofs % 4 = 0) :
    isLocalWordAddr (c1Sp + BitVec.ofNat 32 ofs) :=
  let ⟨_, h1, h2⟩ := c1_stack_ok ofs h ha; ⟨h1, h2⟩

private theorem c1_bv32_dec1 (n : Nat) (_ : n < 16) :
    BitVec.ofNat 32 (n + 1) + (-1 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 n := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have : ((-1 : Int64).toBitVec.setWidth 32).toNat = 2 ^ 32 - 1 := by decide
  rw [this]; omega

private theorem c1_bv32_add4 (ofs : Nat) (_ : ofs ≤ 172) :
    c1Sp + BitVec.ofNat 32 ofs + (4 : Int64).toBitVec.setWidth 32 =
      c1Sp + BitVec.ofNat 32 (ofs + 4) := by
  rw [BitVec.add_assoc]
  apply congrArg (c1Sp + ·)
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  have : ((4 : Int64).toBitVec.setWidth 32).toNat = 4 := rfl
  omega

private theorem c1_slt_zero_of_lt (m : Nat) (hm : m < 2 ^ 31) :
    (BitVec.ofNat 32 m).slt 0#32 = false := by
  have hm32 : m % 2 ^ 32 = m := Nat.mod_eq_of_lt (by omega)
  have h1 : (BitVec.ofNat 32 m).toInt = (m : Int) := by
    rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, hm32]
    simp [show 2 * m < 2 ^ 32 by omega]
  simp only [BitVec.slt, h1, show (0#32 : BitVec 32).toInt = 0 from rfl, decide_eq_false_iff_not]
  omega

private theorem c1_bne_nz (n : Nat) (hn : n < 16) :
    (BitVec.ofNat 32 n != 0#32) = decide (0 < n) := by
  by_cases h0 : 0 < n
  · simp only [h0, decide_true, bne_iff_ne, ne_eq]
    intro heq
    have ht := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_ofNat] at ht
    omega
  · have : n = 0 := by omega
    subst this; decide

private theorem c1_idx_toNat (ofs : Nat) (h : ofs ≤ 172) (ha : ofs % 4 = 0) :
    ((c1Sp + BitVec.ofNat 32 ofs).extractLsb' 2 10).toNat = 980 + ofs / 4 := by
  have ht : (c1Sp + BitVec.ofNat 32 ofs).toNat = 3920 + ofs := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have hsp : (c1Sp : BitVec 32).toNat = 3920 := rfl
    have hmod : ofs % 2 ^ 32 = ofs := Nat.mod_eq_of_lt (by omega)
    rw [hsp, hmod]
    exact Nat.mod_eq_of_lt (by omega)
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, ht]
  omega

/-- Parametric `.Lc1_popn_x17` loop (`0x0ec4..0x0ecc`): pops `n` words from FIFO 1 into
`c1Sp + ofs .. c1Sp + ofs + 4*(n-1)`, returning to `0x0ece`. -/
private theorem c1_popn_loop_exec : ∀ (n : Nat), n ≤ 8 →
    ∀ (ws : List (BitVec 32)), ws.length = n →
    ∀ (ofs : Nat), ofs + 4 * n ≤ 176 → ofs % 4 = 0 →
    ∀ (c0 : BioCoreState) (im0 : Imem),
      coreImemLoaded 1 im0 → c0.trapped = false → c0.pendingWb = none →
      c0.pc = (if 0 < n then 0x0ec4#32 else 0x0ece#32) →
      c0.regs.X2 = c1Sp → c0.regs.X10 = c1Sp + BitVec.ofNat 32 ofs →
      c0.regs.X12 = BitVec.ofNat 32 n →
      ∃ (c1 : BioCoreState) (im1 : Imem),
        CoreIoExec 1
          ((ws.map fun w =>
            [(0x0ec4#32, .fifoPop 1 w), (0x0ec6#32, .pure), (0x0ec8#32, .pure),
             (0x0eca#32, .pure), (0x0ecc#32, .pure)]).flatten)
          (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im1) ∧
        coreImemLoaded 1 im1 ∧
        imemAgreeOutside im0 im1 (980 + ofs / 4) (980 + ofs / 4 + n) ∧
        readWords im1 (c1Sp + BitVec.ofNat 32 ofs) n = ws ∧
        c1.trapped = false ∧ c1.pendingWb = none ∧
        c1.pc = 0x0ece#32 ∧ c1.regs.X1 = c0.regs.X1 ∧ c1.regs.X2 = c1Sp := by
  intro n
  induction n with
  | zero =>
    intro _ ws hws ofs _ _ c0 im0 hld hnt hnp hpc hsp _ _
    cases ws with
    | cons _ _ => simp at hws
    | nil =>
      exact ⟨c0, im0, CoreIoExec.nil fun _ _ h => h, hld, .refl _ _ _, rfl, hnt, hnp,
        by simpa using hpc, rfl, hsp⟩
  | succ k ih =>
    intro hle ws hws ofs hofs hal c0 im0 hld hnt hnp hpc hsp hx10 hx12
    cases ws with
    | nil => simp at hws
    | cons w rest =>
      have hrest : rest.length = k := Nat.succ.inj hws
      rcases c0 with ⟨pc', ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
        gm, em, tr, pw⟩
      dsimp only at hnt hnp hpc hsp hx10 hx12 ⊢
      have hpc' : pc' = 0x0ec4#32 := by simpa using hpc
      subst tr; subst pw; subst hpc'; subst hsp; subst hx10; subst hx12
      let c0' : BioCoreState :=
        ⟨0x0ec4#32, ⟨x1, c1Sp, x3, x4, x5, x6, x7, x8, x9, c1Sp + BitVec.ofNat 32 ofs, x11,
          BitVec.ofNat 32 (k + 1), x13, x14, x15⟩, gm, em, false, none⟩
      have h0 : c1Sp + BitVec.ofNat 32 ofs + (0 : Int64).toBitVec.setWidth 32 =
          c1Sp + BitVec.ofNat 32 ofs := by
        rw [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]
      have hB := coreIoExec_of_slBlock4 1 4 0x0ec4 c1PopnBodyOps c0' im0 [w]
        c1Drv_dec7.2.2.2.2.2.2.1 hld rfl rfl rfl (by
          dsimp only [SLBlock4Pre, c1PopnBodyOps, Mini4Pre, execMini4, getSReg, setSReg,
            BioRegs.get, BioRegs.set, c0']
          rw [h0]
          exact ⟨List.cons_ne_nil _ _, c1_stack_ok ofs (by omega) hal, trivial, trivial, trivial⟩)
      dsimp only [evalSLBlock4, c1PopnBodyOps, execMini4, evalImmOp4, getSReg, setSReg,
        BioRegs.get, BioRegs.set, c0'] at hB
      rcases hB with ⟨hexB, hldB, _, _, _⟩
      have hx10' := c1_bv32_add4 ofs (by omega)
      have hx12' := c1_bv32_dec1 k (by omega)
      simp only [List.headD_cons, h0, hx10', hx12',
        show (0x0ec4#32 : BitVec 32) + 2#32 = 0x0ec6#32 by decide,
        show (0x0ec6#32 : BitVec 32) + 2#32 = 0x0ec8#32 by decide,
        show (0x0ec8#32 : BitVec 32) + 2#32 = 0x0eca#32 by decide,
        show (0x0eca#32 : BitVec 32) + 2#32 = 0x0ecc#32 by decide] at hexB hldB
      let imM := im0.writeWord ((c1Sp + BitVec.ofNat 32 ofs).extractLsb' 2 10) w
      let cM : BioCoreState :=
        ⟨0x0ecc#32, ⟨x1, c1Sp, x3, x4, x5, x6, x7, x8, x9, c1Sp + BitVec.ofNat 32 (ofs + 4), x11,
          BitVec.ofNat 32 k, x13, w, x15⟩, gm, em, false, none⟩
      have hBr := coreIoExec_branch4_tgt 1 0x0ecc 1 .x12 .x0 (-8) 2 0x0ec4#32 0x0ece#32
        cM imM c1Drv_dec7.2.2.2.2.2.2.2.1 (by decide) (by decide) hldB rfl rfl rfl
      have hcond : (getSReg cM .x12 != getSReg cM .x0) = decide (0 < k) := c1_bne_nz k (by omega)
      let cN : BioCoreState := { cM with pc := if 0 < k then 0x0ec4#32 else 0x0ece#32 }
      have hBr' : CoreIoExec 1 [(0x0ecc#32, .pure)]
          (fun c im => c = cM ∧ im = imM) (fun c im => c = cN ∧ im = imM) :=
        hBr.conseq (fun _ _ h => h)
          (fun c im ⟨hc, hi⟩ => ⟨by simpa only [hcond, decide_eq_true_eq] using hc, hi⟩)
      have h1 := hexB.trans hBr'
      rcases ih (by omega) rest hrest (ofs + 4) (by omega) (by omega) cN imM hldB rfl rfl rfl
        rfl rfl rfl with ⟨cF, imF, heRest, hldF, hagRest, hrdRest, hntF, hnpF, hpcF, hx1F, hspF⟩
      have hag1 : imemAgreeOutside im0 imM (980 + ofs / 4) (980 + ofs / 4 + 1) :=
        imemAgreeOutside_writeWord (by rw [c1_idx_toNat ofs (by omega) hal]; omega)
          (by rw [c1_idx_toNat ofs (by omega) hal]; omega) _
      have hAll := h1.trans heRest
      simp only [List.map_cons, List.flatten_cons, List.cons_append, List.nil_append] at hAll ⊢
      refine ⟨cF, imF, hAll, hldF, ?_, ?_, hntF, hnpF, hpcF, hx1F, hspF⟩
      · intro idx hidx
        rw [hagRest idx (by omega), hag1 idx (by omega)]
      · simp only [readWords, List.cons.injEq]
        refine ⟨?_, ?_⟩
        · rw [hagRest _ (by rw [c1_idx_toNat ofs (by omega) hal]; omega)]
          exact drv_wr_eq _ _ _ _ rfl
        · rw [show c1Sp + BitVec.ofNat 32 ofs + 4#32 = c1Sp + BitVec.ofNat 32 (ofs + 4) from
            c1_bv32_add4 ofs (by omega)]
          exact hrdRest

public theorem c1_popn_x17_exec (ws : List (BitVec 32)) (hws : ws.length = 8)
    (ofs : Nat) (hofs : ofs + 32 ≤ 176) (hal : ofs % 4 = 0)
    (c0 : BioCoreState) (im0 : Imem)
    (hload : coreImemLoaded 1 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x0ec4#32) (hsp : c0.regs.X2 = c1Sp)
    (hx10 : c0.regs.X10 = c1Sp + BitVec.ofNat 32 ofs) (hx12 : c0.regs.X12 = 8#32) :
    ∃ (c1 : BioCoreState) (im1 : Imem),
      CoreIoExec 1 (c1PopnX17Tr ws)
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im1) ∧
      coreImemLoaded 1 im1 ∧
      imemAgreeOutside im0 im1 (980 + ofs / 4) (980 + ofs / 4 + 8) ∧
      readWords im1 (c1Sp + BitVec.ofNat 32 ofs) 8 = ws ∧
      c1.trapped = false ∧ c1.pendingWb = none ∧
      c1.pc = (c0.regs.X1 &&& ~~~1#32) ∧ c1.regs.X2 = c1Sp := by
  rcases c1_popn_loop_exec 8 (Nat.le_refl 8) ws hws ofs hofs hal c0 im0 hload hnt hnp
    (by simpa using hpc) hsp hx10 hx12 with
    ⟨cM, im1, heLoop, hld1, hag1, hrd1, hntM, hnpM, hpcM, hx1M, hspM⟩
  have hRet := coreIoExec_jalr4 1 0x0ece .x1 cM im1 c1Drv_dec7.2.2.2.2.2.2.2.2
    hld1 hntM hnpM hpcM
  have hAll := heLoop.trans hRet
  refine ⟨_, im1, hAll, hld1, hag1, hrd1, hntM, hnpM, ?_, hspM⟩
  dsimp only [getSReg, BioRegs.get]
  rw [hx1M]

/-- Parametric zeroing loop (`0x0c60..0x0c68`): writes `n` zeros at `c1Sp + ofs`. -/
private theorem c1_zero_loop_exec : ∀ (n : Nat), n ≤ 8 →
    ∀ (ofs : Nat), ofs + 4 * n ≤ 176 → ofs % 4 = 0 →
    ∀ (c0 : BioCoreState) (im0 : Imem),
      coreImemLoaded 1 im0 → c0.trapped = false → c0.pendingWb = none →
      c0.pc = (if 0 < n then 0x0c60#32 else 0x0c6a#32) →
      c0.regs.X2 = c1Sp → c0.regs.X10 = c1Sp + BitVec.ofNat 32 ofs →
      c0.regs.X12 = BitVec.ofNat 32 n →
      ∃ (c1 : BioCoreState) (im1 : Imem),
        CoreIoExec 1
          ((List.replicate n [(0x0c60#32, .pure), (0x0c64#32, .pure),
            (0x0c66#32, .pure), (0x0c68#32, .pure)]).flatten)
          (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im1) ∧
        coreImemLoaded 1 im1 ∧
        imemAgreeOutside im0 im1 (980 + ofs / 4) (980 + ofs / 4 + n) ∧
        readWords im1 (c1Sp + BitVec.ofNat 32 ofs) n = List.replicate n 0#32 ∧
        c1.trapped = false ∧ c1.pendingWb = none ∧
        c1.pc = 0x0c6a#32 ∧ c1.regs.X2 = c1Sp := by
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
    have hpc' : pc' = 0x0c60#32 := by simpa using hpc
    subst tr; subst pw; subst hpc'; subst hsp; subst hx10; subst hx12
    let c0' : BioCoreState :=
      ⟨0x0c60#32, ⟨x1, c1Sp, x3, x4, x5, x6, x7, x8, x9, c1Sp + BitVec.ofNat 32 ofs, x11,
        BitVec.ofNat 32 (k + 1), x13, x14, x15⟩, gm, em, false, none⟩
    have h0 : c1Sp + BitVec.ofNat 32 ofs + (0 : Int64).toBitVec.setWidth 32 =
        c1Sp + BitVec.ofNat 32 ofs := by
      rw [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]
    have hB := coreIoExec_of_slBlock4 1 3 0x0c60 c1ZeroBodyOps c0' im0 []
      c1Drv_dec1.2.2.2.2.2.2.2.1 hld rfl rfl rfl (by
        dsimp only [SLBlock4Pre, c1ZeroBodyOps, Mini4Pre, execMini4, getSReg, setSReg,
          BioRegs.get, BioRegs.set, c0']
        rw [h0]
        exact ⟨c1_stack_ok ofs (by omega) hal, trivial, trivial, trivial⟩)
    dsimp only [evalSLBlock4, c1ZeroBodyOps, execMini4, evalImmOp4, getSReg, setSReg,
      BioRegs.get, BioRegs.set, c0'] at hB
    rcases hB with ⟨hexB, hldB, _, _, _⟩
    have hx10' := c1_bv32_add4 ofs (by omega)
    have hx12' := c1_bv32_dec1 k (by omega)
    simp only [h0, hx10', hx12',
      show (0x0c60#32 : BitVec 32) + 4#32 = 0x0c64#32 by decide,
      show (0x0c64#32 : BitVec 32) + 2#32 = 0x0c66#32 by decide,
      show (0x0c66#32 : BitVec 32) + 2#32 = 0x0c68#32 by decide] at hexB hldB
    let imM := im0.writeWord ((c1Sp + BitVec.ofNat 32 ofs).extractLsb' 2 10) 0#32
    let cM : BioCoreState :=
      ⟨0x0c68#32, ⟨x1, c1Sp, x3, x4, x5, x6, x7, x8, x9, c1Sp + BitVec.ofNat 32 (ofs + 4), x11,
        BitVec.ofNat 32 k, x13, x14, x15⟩, gm, em, false, none⟩
    have hBr := coreIoExec_branch4_tgt 1 0x0c68 1 .x12 .x0 (-8) 2 0x0c60#32 0x0c6a#32
      cM imM c1Drv_dec1.2.2.2.2.2.2.2.2.1 (by decide) (by decide) hldB rfl rfl rfl
    have hcond : (getSReg cM .x12 != getSReg cM .x0) = decide (0 < k) := c1_bne_nz k (by omega)
    let cN : BioCoreState := { cM with pc := if 0 < k then 0x0c60#32 else 0x0c6a#32 }
    have hBr' : CoreIoExec 1 [(0x0c68#32, .pure)]
        (fun c im => c = cM ∧ im = imM) (fun c im => c = cN ∧ im = imM) :=
      hBr.conseq (fun _ _ h => h)
        (fun c im ⟨hc, hi⟩ => ⟨by simpa only [hcond, decide_eq_true_eq] using hc, hi⟩)
    rcases ih (by omega) (ofs + 4) (by omega) (by omega) cN imM hldB rfl rfl rfl rfl rfl rfl with
      ⟨cF, imF, heRest, hldF, hagRest, hrdRest, hntF, hnpF, hpcF, hspF⟩
    have hag1 : imemAgreeOutside im0 imM (980 + ofs / 4) (980 + ofs / 4 + 1) :=
      imemAgreeOutside_writeWord (by rw [c1_idx_toNat ofs (by omega) hal]; omega)
        (by rw [c1_idx_toNat ofs (by omega) hal]; omega) _
    have hAll := (hexB.trans hBr').trans heRest
    simp only [List.replicate_succ, List.flatten_cons, List.cons_append, List.nil_append] at hAll ⊢
    refine ⟨cF, imF, hAll, hldF, ?_, ?_, hntF, hnpF, hpcF, hspF⟩
    · intro idx hidx
      rw [hagRest idx (by omega), hag1 idx (by omega)]
    · simp only [readWords, List.cons.injEq]
      refine ⟨?_, ?_⟩
      · rw [hagRest _ (by rw [c1_idx_toNat ofs (by omega) hal]; omega)]
        exact drv_wr_eq _ _ _ _ rfl
      · rw [show c1Sp + BitVec.ofNat 32 ofs + 4#32 = c1Sp + BitVec.ofNat 32 (ofs + 4) from
          c1_bv32_add4 ofs (by omega)]
        exact hrdRest

/-- Parametric AA pop loop (`0x0d04..0x0d0c`): pops `n` words from FIFO 1 into `c1Sp + ofs`. -/
private theorem c1_pop_aa_loop_exec : ∀ (n : Nat), n ≤ 8 →
    ∀ (ws : List (BitVec 32)), ws.length = n →
    ∀ (ofs : Nat), ofs + 4 * n ≤ 176 → ofs % 4 = 0 →
    ∀ (c0 : BioCoreState) (im0 : Imem),
      coreImemLoaded 1 im0 → c0.trapped = false → c0.pendingWb = none →
      c0.pc = (if 0 < n then 0x0d04#32 else 0x0d0e#32) →
      c0.regs.X2 = c1Sp → c0.regs.X10 = c1Sp + BitVec.ofNat 32 ofs →
      c0.regs.X11 = BitVec.ofNat 32 n →
      ∃ (c1 : BioCoreState) (im1 : Imem),
        CoreIoExec 1
          ((ws.map fun w =>
            [(0x0d04#32, .fifoPop 1 w), (0x0d06#32, .pure), (0x0d08#32, .pure),
             (0x0d0a#32, .pure), (0x0d0c#32, .pure)]).flatten)
          (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im1) ∧
        coreImemLoaded 1 im1 ∧
        imemAgreeOutside im0 im1 (980 + ofs / 4) (980 + ofs / 4 + n) ∧
        readWords im1 (c1Sp + BitVec.ofNat 32 ofs) n = ws ∧
        c1.trapped = false ∧ c1.pendingWb = none ∧
        c1.pc = 0x0d0e#32 ∧ c1.regs.X2 = c1Sp := by
  intro n
  induction n with
  | zero =>
    intro _ ws hws ofs _ _ c0 im0 hld hnt hnp hpc hsp _ _
    cases ws with
    | cons _ _ => simp at hws
    | nil =>
      exact ⟨c0, im0, CoreIoExec.nil fun _ _ h => h, hld, .refl _ _ _, rfl, hnt, hnp,
        by simpa using hpc, hsp⟩
  | succ k ih =>
    intro hle ws hws ofs hofs hal c0 im0 hld hnt hnp hpc hsp hx10 hx11
    cases ws with
    | nil => simp at hws
    | cons w rest =>
      have hrest : rest.length = k := Nat.succ.inj hws
      rcases c0 with ⟨pc', ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
        gm, em, tr, pw⟩
      dsimp only at hnt hnp hpc hsp hx10 hx11 ⊢
      have hpc' : pc' = 0x0d04#32 := by simpa using hpc
      subst tr; subst pw; subst hpc'; subst hsp; subst hx10; subst hx11
      let c0' : BioCoreState :=
        ⟨0x0d04#32, ⟨x1, c1Sp, x3, x4, x5, x6, x7, x8, x9, c1Sp + BitVec.ofNat 32 ofs,
          BitVec.ofNat 32 (k + 1), x12, x13, x14, x15⟩, gm, em, false, none⟩
      have h0 : c1Sp + BitVec.ofNat 32 ofs + (0 : Int64).toBitVec.setWidth 32 =
          c1Sp + BitVec.ofNat 32 ofs := by
        rw [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]
      have hB := coreIoExec_of_slBlock4 1 4 0x0d04 c1PopAaBodyOps c0' im0 [w]
        c1Drv_dec2.2.2.2.2.2.2.2.1 hld rfl rfl rfl (by
          dsimp only [SLBlock4Pre, c1PopAaBodyOps, Mini4Pre, execMini4, getSReg, setSReg,
            BioRegs.get, BioRegs.set, c0']
          rw [h0]
          exact ⟨List.cons_ne_nil _ _, c1_stack_ok ofs (by omega) hal, trivial, trivial, trivial⟩)
      dsimp only [evalSLBlock4, c1PopAaBodyOps, execMini4, evalImmOp4, getSReg, setSReg,
        BioRegs.get, BioRegs.set, c0'] at hB
      rcases hB with ⟨hexB, hldB, _, _, _⟩
      have hx10' := c1_bv32_add4 ofs (by omega)
      have hx11' := c1_bv32_dec1 k (by omega)
      simp only [List.headD_cons, h0, hx10', hx11',
        show (0x0d04#32 : BitVec 32) + 2#32 = 0x0d06#32 by decide,
        show (0x0d06#32 : BitVec 32) + 2#32 = 0x0d08#32 by decide,
        show (0x0d08#32 : BitVec 32) + 2#32 = 0x0d0a#32 by decide,
        show (0x0d0a#32 : BitVec 32) + 2#32 = 0x0d0c#32 by decide] at hexB hldB
      let imM := im0.writeWord ((c1Sp + BitVec.ofNat 32 ofs).extractLsb' 2 10) w
      let cM : BioCoreState :=
        ⟨0x0d0c#32, ⟨x1, c1Sp, x3, x4, x5, x6, x7, x8, x9, c1Sp + BitVec.ofNat 32 (ofs + 4),
          BitVec.ofNat 32 k, x12, x13, w, x15⟩, gm, em, false, none⟩
      have hBr := coreIoExec_branch4_tgt 1 0x0d0c 1 .x11 .x0 (-8) 2 0x0d04#32 0x0d0e#32
        cM imM c1Drv_dec2.2.2.2.2.2.2.2.2.1 (by decide) (by decide) hldB rfl rfl rfl
      have hcond : (getSReg cM .x11 != getSReg cM .x0) = decide (0 < k) := c1_bne_nz k (by omega)
      let cN : BioCoreState := { cM with pc := if 0 < k then 0x0d04#32 else 0x0d0e#32 }
      have hBr' : CoreIoExec 1 [(0x0d0c#32, .pure)]
          (fun c im => c = cM ∧ im = imM) (fun c im => c = cN ∧ im = imM) :=
        hBr.conseq (fun _ _ h => h)
          (fun c im ⟨hc, hi⟩ => ⟨by simpa only [hcond, decide_eq_true_eq] using hc, hi⟩)
      rcases ih (by omega) rest hrest (ofs + 4) (by omega) (by omega) cN imM hldB rfl rfl rfl
        rfl rfl rfl with ⟨cF, imF, heRest, hldF, hagRest, hrdRest, hntF, hnpF, hpcF, hspF⟩
      have hag1 : imemAgreeOutside im0 imM (980 + ofs / 4) (980 + ofs / 4 + 1) :=
        imemAgreeOutside_writeWord (by rw [c1_idx_toNat ofs (by omega) hal]; omega)
          (by rw [c1_idx_toNat ofs (by omega) hal]; omega) _
      have hAll := (hexB.trans hBr').trans heRest
      simp only [List.map_cons, List.flatten_cons, List.cons_append, List.nil_append] at hAll ⊢
      refine ⟨cF, imF, hAll, hldF, ?_, ?_, hntF, hnpF, hpcF, hspF⟩
      · intro idx hidx
        rw [hagRest idx (by omega), hag1 idx (by omega)]
      · simp only [readWords, List.cons.injEq]
        refine ⟨?_, ?_⟩
        · rw [hagRest _ (by rw [c1_idx_toNat ofs (by omega) hal]; omega)]
          exact drv_wr_eq _ _ _ _ rfl
        · rw [show c1Sp + BitVec.ofNat 32 ofs + 4#32 = c1Sp + BitVec.ofNat 32 (ofs + 4) from
            c1_bv32_add4 ofs (by omega)]
          exact hrdRest

/-- Parametric final cswap loop (`0x0d9e..0x0db0`): swaps `n` limbs in-place at `c1Sp + ofs`. -/
public theorem c1_fin_cswap_loop_exec : ∀ (n : Nat), n ≤ 8 →
    ∀ (z2 z3 : List (BitVec 32)), z2.length = n → z3.length = n →
    ∀ (ofs : Nat), ofs + 4 * n ≤ 176 → ofs % 4 = 0 →
    ∀ (mask : BitVec 32) (c0 : BioCoreState) (im0 : Imem),
      coreImemLoaded 1 im0 → c0.trapped = false → c0.pendingWb = none →
      c0.pc = (if 0 < n then 0x0d9e#32 else 0x0db2#32) →
      c0.regs.X2 = c1Sp → c0.regs.X10 = c1Sp + BitVec.ofNat 32 ofs →
      c0.regs.X11 = BitVec.ofNat 32 n → c0.regs.X12 = mask →
      readWords im0 (c1Sp + BitVec.ofNat 32 ofs) n = z2 →
      ∃ (c1 : BioCoreState) (im1 : Imem),
        CoreIoExec 1
          ((List.zipWith (fun w2 w3 =>
            [(0x0d9e#32, .pure), (0x0da0#32, .fifoPush 3 w2), (0x0da2#32, .fifoPop 1 w3),
             (0x0da4#32, .pure), (0x0da6#32, .pure), (0x0da8#32, .pure), (0x0daa#32, .pure),
             (0x0dac#32, .pure), (0x0dae#32, .pure), (0x0db0#32, .pure)]) z2 z3).flatten)
          (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im1) ∧
        coreImemLoaded 1 im1 ∧
        imemAgreeOutside im0 im1 (980 + ofs / 4) (980 + ofs / 4 + n) ∧
        readWords im1 (c1Sp + BitVec.ofNat 32 ofs) n = cswapWords z2 z3 mask ∧
        c1.trapped = false ∧ c1.pendingWb = none ∧
        c1.pc = 0x0db2#32 ∧ c1.regs.X2 = c1Sp := by
  intro n
  induction n with
  | zero =>
    intro _ z2 z3 h2 h3 ofs _ _ mask c0 im0 hld hnt hnp hpc hsp _ _ _ _
    cases z2 <;> cases z3 <;> try (simp at h2 h3; done)
    exact ⟨c0, im0, CoreIoExec.nil fun _ _ h => h, hld, .refl _ _ _, rfl, hnt, hnp,
      by simpa using hpc, hsp⟩
  | succ k ih =>
    intro hle z2 z3 h2 h3 ofs hofs hal mask c0 im0 hld hnt hnp hpc hsp hx10 hx11 hx12 hrd0
    cases z2 with
    | nil => simp at h2
    | cons w2 r2 =>
      cases z3 with
      | nil => simp at h3
      | cons w3 r3 =>
        simp only [readWords, List.cons.injEq] at hrd0
        rcases hrd0 with ⟨hw2, hr2⟩
        rcases c0 with ⟨pc', ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
          gm, em, tr, pw⟩
        dsimp only at hnt hnp hpc hsp hx10 hx11 hx12 ⊢
        have hpc' : pc' = 0x0d9e#32 := by simpa using hpc
        subst tr; subst pw; subst hpc'; subst hsp; subst hx10; subst hx11; subst x12
        let c0' : BioCoreState :=
          ⟨0x0d9e#32, ⟨x1, c1Sp, x3, x4, x5, x6, x7, x8, x9, c1Sp + BitVec.ofNat 32 ofs,
            BitVec.ofNat 32 (k + 1), mask, x13, x14, x15⟩, gm, em, false, none⟩
        have h0 : c1Sp + BitVec.ofNat 32 ofs + (0 : Int64).toBitVec.setWidth 32 =
            c1Sp + BitVec.ofNat 32 ofs := by
          rw [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]
        have hB := coreIoExec_of_slBlock4 1 9 0x0d9e c1FinSwBodyOps c0' im0 [w3]
          c1Drv_dec4.2.1 hld rfl rfl rfl (by
            dsimp only [SLBlock4Pre, c1FinSwBodyOps, Mini4Pre, execMini4, getSReg, setSReg,
              BioRegs.get, BioRegs.set, c0']
            rw [h0]
            exact ⟨c1_local_ok ofs (by omega) hal, trivial, List.cons_ne_nil _ _, trivial, trivial,
              trivial, c1_stack_ok ofs (by omega) hal, trivial, trivial, trivial⟩)
        dsimp only [evalSLBlock4, c1FinSwBodyOps, execMini4, evalBinOp4, evalImmOp4, getSReg,
          setSReg, BioRegs.get, BioRegs.set, c0'] at hB
        rcases hB with ⟨hexB, hldB, _, _, _⟩
        have hx10' := c1_bv32_add4 ofs (by omega)
        have hx11' := c1_bv32_dec1 k (by omega)
        simp only [List.headD_cons, h0, hw2, hx10', hx11',
          show (0x0d9e#32 : BitVec 32) + 2#32 = 0x0da0#32 by decide,
          show (0x0da0#32 : BitVec 32) + 2#32 = 0x0da2#32 by decide,
          show (0x0da2#32 : BitVec 32) + 2#32 = 0x0da4#32 by decide,
          show (0x0da4#32 : BitVec 32) + 2#32 = 0x0da6#32 by decide,
          show (0x0da6#32 : BitVec 32) + 2#32 = 0x0da8#32 by decide,
          show (0x0da8#32 : BitVec 32) + 2#32 = 0x0daa#32 by decide,
          show (0x0daa#32 : BitVec 32) + 2#32 = 0x0dac#32 by decide,
          show (0x0dac#32 : BitVec 32) + 2#32 = 0x0dae#32 by decide,
          show (0x0dae#32 : BitVec 32) + 2#32 = 0x0db0#32 by decide] at hexB hldB
        let sw := w2 ^^^ ((w3 ^^^ w2) &&& mask)
        let imM := im0.writeWord ((c1Sp + BitVec.ofNat 32 ofs).extractLsb' 2 10) sw
        let cM : BioCoreState :=
          ⟨0x0db0#32, ⟨x1, c1Sp, x3, x4, x5, x6, x7, x8, x9, c1Sp + BitVec.ofNat 32 (ofs + 4),
            BitVec.ofNat 32 k, mask, sw, (w3 ^^^ w2) &&& mask, x15⟩, gm, em, false, none⟩
        have hBr := coreIoExec_branch4_tgt 1 0x0db0 1 .x11 .x0 (-18) 2 0x0d9e#32 0x0db2#32
          cM imM c1Drv_dec4.2.2.1 (by decide) (by decide) hldB rfl rfl rfl
        have hcond : (getSReg cM .x11 != getSReg cM .x0) = decide (0 < k) := c1_bne_nz k (by omega)
        let cN : BioCoreState := { cM with pc := if 0 < k then 0x0d9e#32 else 0x0db2#32 }
        have hBr' : CoreIoExec 1 [(0x0db0#32, .pure)]
            (fun c im => c = cM ∧ im = imM) (fun c im => c = cN ∧ im = imM) :=
          hBr.conseq (fun _ _ h => h)
            (fun c im ⟨hc, hi⟩ => ⟨by simpa only [hcond, decide_eq_true_eq] using hc, hi⟩)
        have hag1 : imemAgreeOutside im0 imM (980 + ofs / 4) (980 + ofs / 4 + 1) :=
          imemAgreeOutside_writeWord (by rw [c1_idx_toNat ofs (by omega) hal]; omega)
            (by rw [c1_idx_toNat ofs (by omega) hal]; omega) _
        have hr2M : readWords imM (c1Sp + BitVec.ofNat 32 (ofs + 4)) k = r2 := by
          have ht4 : (c1Sp + BitVec.ofNat 32 (ofs + 4)).toNat = 3920 + (ofs + 4) := by
            rw [BitVec.toNat_add, BitVec.toNat_ofNat]
            have : (c1Sp : BitVec 32).toNat = 3920 := rfl
            have : (ofs + 4) % 2 ^ 32 = ofs + 4 := Nat.mod_eq_of_lt (by omega)
            rw [this]; omega
          rw [drv_readWords_eq_of_agree (by omega) (by omega) hag1 (by right; omega),
            ← c1_bv32_add4 ofs (by omega)]
          exact hr2
        rcases ih (by omega) r2 r3 (Nat.succ.inj h2) (Nat.succ.inj h3) (ofs + 4) (by omega)
          (by omega) mask cN imM hldB rfl rfl rfl rfl rfl rfl rfl hr2M with
          ⟨cF, imF, heRest, hldF, hagRest, hrdRest, hntF, hnpF, hpcF, hspF⟩
        have hAll := (hexB.trans hBr').trans heRest
        simp only [List.zipWith_cons_cons, List.flatten_cons, List.cons_append,
          List.nil_append] at hAll ⊢
        refine ⟨cF, imF, hAll, hldF, ?_, ?_, hntF, hnpF, hpcF, hspF⟩
        · intro idx hidx
          rw [hagRest idx (by omega), hag1 idx (by omega)]
        · simp only [readWords, cswapWords, List.zipWith_cons_cons, List.cons.injEq]
          refine ⟨?_, ?_⟩
          · rw [hagRest _ (by rw [c1_idx_toNat ofs (by omega) hal]; omega)]
            exact drv_wr_eq _ _ _ _ rfl
          · rw [show c1Sp + BitVec.ofNat 32 ofs + 4#32 = c1Sp + BitVec.ofNat 32 (ofs + 4) from
              c1_bv32_add4 ofs (by omega)]
            exact hrdRest

/-- Parametric `z2f -> FIFO0` push loop (`0x0dc0..0x0dc8`). -/
public theorem c1_send_z2_loop_exec : ∀ (n : Nat), n ≤ 8 →
    ∀ (ws : List (BitVec 32)), ws.length = n →
    ∀ (ofs : Nat), ofs + 4 * n ≤ 176 → ofs % 4 = 0 →
    ∀ (c0 : BioCoreState) (im0 : Imem),
      coreImemLoaded 1 im0 → c0.trapped = false → c0.pendingWb = none →
      c0.pc = (if 0 < n then 0x0dc0#32 else 0x0dca#32) →
      c0.regs.X2 = c1Sp → c0.regs.X10 = c1Sp + BitVec.ofNat 32 ofs →
      c0.regs.X11 = BitVec.ofNat 32 n →
      readWords im0 (c1Sp + BitVec.ofNat 32 ofs) n = ws →
      ∃ c1 : BioCoreState,
        CoreIoExec 1
          ((ws.map fun w =>
            [(0x0dc0#32, .pure), (0x0dc2#32, .fifoPush 0 w), (0x0dc4#32, .pure),
             (0x0dc6#32, .pure), (0x0dc8#32, .pure)]).flatten)
          (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im0) ∧
        c1.trapped = false ∧ c1.pendingWb = none ∧
        c1.pc = 0x0dca#32 ∧ c1.regs.X2 = c1Sp := by
  intro n
  induction n with
  | zero =>
    intro _ ws hws ofs _ _ c0 im0 _ hnt hnp hpc hsp _ _ _
    cases ws with
    | cons _ _ => simp at hws
    | nil => exact ⟨c0, CoreIoExec.nil fun _ _ h => h, hnt, hnp, by simpa using hpc, hsp⟩
  | succ k ih =>
    intro hle ws hws ofs hofs hal c0 im0 hld hnt hnp hpc hsp hx10 hx11 hrd0
    cases ws with
    | nil => simp at hws
    | cons w rest =>
      simp only [readWords, List.cons.injEq] at hrd0
      rcases hrd0 with ⟨hw, hrestRd⟩
      rcases c0 with ⟨pc', ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
        gm, em, tr, pw⟩
      dsimp only at hnt hnp hpc hsp hx10 hx11 ⊢
      have hpc' : pc' = 0x0dc0#32 := by simpa using hpc
      subst tr; subst pw; subst hpc'; subst hsp; subst hx10; subst hx11
      let c0' : BioCoreState :=
        ⟨0x0dc0#32, ⟨x1, c1Sp, x3, x4, x5, x6, x7, x8, x9, c1Sp + BitVec.ofNat 32 ofs,
          BitVec.ofNat 32 (k + 1), x12, x13, x14, x15⟩, gm, em, false, none⟩
      have h0 : c1Sp + BitVec.ofNat 32 ofs + (0 : Int64).toBitVec.setWidth 32 =
          c1Sp + BitVec.ofNat 32 ofs := by
        rw [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]
      have hB := coreIoExec_of_slBlock4 1 4 0x0dc0 c1SendZ2BodyOps c0' im0 []
        c1Drv_dec4.2.2.2.2.2.2.1 hld rfl rfl rfl (by
          dsimp only [SLBlock4Pre, c1SendZ2BodyOps, Mini4Pre, execMini4, getSReg, BioRegs.get, c0']
          rw [h0]; exact ⟨c1_local_ok ofs (by omega) hal, trivial, trivial, trivial, trivial⟩)
      dsimp only [evalSLBlock4, c1SendZ2BodyOps, execMini4, evalImmOp4, getSReg, setSReg,
        BioRegs.get, BioRegs.set, c0'] at hB
      rcases hB with ⟨hexB, _, _, _, _⟩
      have hx10' := c1_bv32_add4 ofs (by omega)
      have hx11' := c1_bv32_dec1 k (by omega)
      simp only [h0, hw, hx10', hx11',
        show (0x0dc0#32 : BitVec 32) + 2#32 = 0x0dc2#32 by decide,
        show (0x0dc2#32 : BitVec 32) + 2#32 = 0x0dc4#32 by decide,
        show (0x0dc4#32 : BitVec 32) + 2#32 = 0x0dc6#32 by decide,
        show (0x0dc6#32 : BitVec 32) + 2#32 = 0x0dc8#32 by decide] at hexB
      let cM : BioCoreState :=
        ⟨0x0dc8#32, ⟨x1, c1Sp, x3, x4, x5, x6, x7, x8, x9, c1Sp + BitVec.ofNat 32 (ofs + 4),
          BitVec.ofNat 32 k, x12, w, x14, x15⟩, gm, em, false, none⟩
      have hBr := coreIoExec_branch4_tgt 1 0x0dc8 1 .x11 .x0 (-8) 2 0x0dc0#32 0x0dca#32
        cM im0 c1Drv_dec4.2.2.2.2.2.2.2.1 (by decide) (by decide) hld rfl rfl rfl
      have hcond : (getSReg cM .x11 != getSReg cM .x0) = decide (0 < k) := c1_bne_nz k (by omega)
      let cN : BioCoreState := { cM with pc := if 0 < k then 0x0dc0#32 else 0x0dca#32 }
      have hBr' : CoreIoExec 1 [(0x0dc8#32, .pure)]
          (fun c im => c = cM ∧ im = im0) (fun c im => c = cN ∧ im = im0) :=
        hBr.conseq (fun _ _ h => h)
          (fun c im ⟨hc, hi⟩ => ⟨by simpa only [hcond, decide_eq_true_eq] using hc, hi⟩)
      rw [show c1Sp + BitVec.ofNat 32 ofs + 4#32 = c1Sp + BitVec.ofNat 32 (ofs + 4) from
        c1_bv32_add4 ofs (by omega)] at hrestRd
      rcases ih (by omega) rest (Nat.succ.inj hws) (ofs + 4) (by omega) (by omega) cN im0 hld
        rfl rfl rfl rfl rfl rfl hrestRd with ⟨cF, heRest, hntF, hnpF, hpcF, hspF⟩
      have hAll := (hexB.trans hBr').trans heRest
      simp only [List.map_cons, List.flatten_cons, List.cons_append, List.nil_append] at hAll ⊢
      exact ⟨cF, hAll, hntF, hnpF, hpcF, hspF⟩

/-- Parametric fill-`0xffffffff` loop (`0x0ddc..0x0de2`): fills `n` words at `c1Sp + ofs`. -/
public theorem c1_fill_neg1_loop_exec : ∀ (n : Nat), n ≤ 6 →
    ∀ (ofs : Nat), ofs + 4 * n ≤ 32 → ofs % 4 = 0 →
    ∀ (c0 : BioCoreState) (im0 : Imem),
      coreImemLoaded 1 im0 → c0.trapped = false → c0.pendingWb = none →
      c0.pc = (if 0 < n then 0x0ddc#32 else 0x0de4#32) →
      c0.regs.X2 = c1Sp → c0.regs.X10 = c1Sp + BitVec.ofNat 32 ofs →
      c0.regs.X12 = BitVec.ofNat 32 n → c0.regs.X13 = 0xffffffff#32 →
      ∃ (c1 : BioCoreState) (im1 : Imem),
        CoreIoExec 1
          ((List.replicate n [(0x0ddc#32, .pure), (0x0dde#32, .pure),
            (0x0de0#32, .pure), (0x0de2#32, .pure)]).flatten)
          (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im1) ∧
        coreImemLoaded 1 im1 ∧
        imemAgreeOutside im0 im1 (980 + ofs / 4) (980 + ofs / 4 + n) ∧
        readWords im1 (c1Sp + BitVec.ofNat 32 ofs) n = List.replicate n 0xffffffff#32 ∧
        c1.trapped = false ∧ c1.pendingWb = none ∧
        c1.pc = 0x0de4#32 ∧ c1.regs.X2 = c1Sp := by
  intro n
  induction n with
  | zero =>
    intro _ ofs _ _ c0 im0 hld hnt hnp hpc hsp _ _ _
    exact ⟨c0, im0, CoreIoExec.nil fun _ _ h => h, hld, .refl _ _ _, rfl, hnt, hnp,
      by simpa using hpc, hsp⟩
  | succ k ih =>
    intro hle ofs hofs hal c0 im0 hld hnt hnp hpc hsp hx10 hx12 hx13
    rcases c0 with ⟨pc', ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
      gm, em, tr, pw⟩
    dsimp only at hnt hnp hpc hsp hx10 hx12 hx13 ⊢
    have hpc' : pc' = 0x0ddc#32 := by simpa using hpc
    subst tr; subst pw; subst hpc'; subst hsp; subst hx10; subst hx12; subst hx13
    let c0' : BioCoreState :=
      ⟨0x0ddc#32, ⟨x1, c1Sp, x3, x4, x5, x6, x7, x8, x9, c1Sp + BitVec.ofNat 32 ofs, x11,
        BitVec.ofNat 32 (k + 1), 0xffffffff#32, x14, x15⟩, gm, em, false, none⟩
    have h0 : c1Sp + BitVec.ofNat 32 ofs + (0 : Int64).toBitVec.setWidth 32 =
        c1Sp + BitVec.ofNat 32 ofs := by
      rw [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]
    have hB := coreIoExec_of_slBlock4 1 3 0x0ddc c1InitFgBodyOps c0' im0 []
      c1Drv_dec5.2.1 hld rfl rfl rfl (by
        dsimp only [SLBlock4Pre, c1InitFgBodyOps, Mini4Pre, execMini4, getSReg, setSReg,
          BioRegs.get, BioRegs.set, c0']
        rw [h0]; exact ⟨c1_stack_ok ofs (by omega) hal, trivial, trivial, trivial⟩)
    dsimp only [evalSLBlock4, c1InitFgBodyOps, execMini4, evalImmOp4, getSReg, setSReg,
      BioRegs.get, BioRegs.set, c0'] at hB
    rcases hB with ⟨hexB, hldB, _, _, _⟩
    have hx10' := c1_bv32_add4 ofs (by omega)
    have hx12' := c1_bv32_dec1 k (by omega)
    simp only [h0, hx10', hx12',
      show (0x0ddc#32 : BitVec 32) + 2#32 = 0x0dde#32 by decide,
      show (0x0dde#32 : BitVec 32) + 2#32 = 0x0de0#32 by decide,
      show (0x0de0#32 : BitVec 32) + 2#32 = 0x0de2#32 by decide] at hexB hldB
    let imM := im0.writeWord ((c1Sp + BitVec.ofNat 32 ofs).extractLsb' 2 10) 0xffffffff#32
    let cM : BioCoreState :=
      ⟨0x0de2#32, ⟨x1, c1Sp, x3, x4, x5, x6, x7, x8, x9, c1Sp + BitVec.ofNat 32 (ofs + 4), x11,
        BitVec.ofNat 32 k, 0xffffffff#32, x14, x15⟩, gm, em, false, none⟩
    have hBr := coreIoExec_branch4_tgt 1 0x0de2 1 .x12 .x0 (-6) 2 0x0ddc#32 0x0de4#32
      cM imM c1Drv_dec5.2.2.1 (by decide) (by decide) hldB rfl rfl rfl
    have hcond : (getSReg cM .x12 != getSReg cM .x0) = decide (0 < k) := c1_bne_nz k (by omega)
    let cN : BioCoreState := { cM with pc := if 0 < k then 0x0ddc#32 else 0x0de4#32 }
    have hBr' : CoreIoExec 1 [(0x0de2#32, .pure)]
        (fun c im => c = cM ∧ im = imM) (fun c im => c = cN ∧ im = imM) :=
      hBr.conseq (fun _ _ h => h)
        (fun c im ⟨hc, hi⟩ => ⟨by simpa only [hcond, decide_eq_true_eq] using hc, hi⟩)
    rcases ih (by omega) (ofs +
      4) (by omega) (by omega) cN imM hldB rfl rfl rfl rfl rfl rfl rfl with
      ⟨cF, imF, heRest, hldF, hagRest, hrdRest, hntF, hnpF, hpcF, hspF⟩
    have hag1 : imemAgreeOutside im0 imM (980 + ofs / 4) (980 + ofs / 4 + 1) :=
      imemAgreeOutside_writeWord (by rw [c1_idx_toNat ofs (by omega) hal]; omega)
        (by rw [c1_idx_toNat ofs (by omega) hal]; omega) _
    have hAll := (hexB.trans hBr').trans heRest
    simp only [List.replicate_succ, List.flatten_cons, List.cons_append, List.nil_append] at hAll ⊢
    refine ⟨cF, imF, hAll, hldF, ?_, ?_, hntF, hnpF, hpcF, hspF⟩
    · intro idx hidx
      rw [hagRest idx (by omega), hag1 idx (by omega)]
    · simp only [readWords, List.cons.injEq]
      refine ⟨?_, ?_⟩
      · rw [hagRest _ (by rw [c1_idx_toNat ofs (by omega) hal]; omega)]
        exact drv_wr_eq _ _ _ _ rfl
      · rw [show c1Sp + BitVec.ofNat 32 ofs + 4#32 = c1Sp + BitVec.ofNat 32 (ofs + 4) from
          c1_bv32_add4 ofs (by omega)]
        exact hrdRest

/-- Parametric SafeGCD copy loop (`0x0e7c..0x0e84`): copies `n` words from `72(sp) + ofs` to
`0(sp) + ofs`, preserving `s10` (`gpioMask`). -/
public theorem c1_copyN_loop_exec : ∀ (n : Nat), n ≤ 9 →
    ∀ (ofs : Nat), ofs + 4 * n ≤ 36 → ofs % 4 = 0 →
    ∀ (c0 : BioCoreState) (im0 : Imem),
      coreImemLoaded 1 im0 → c0.trapped = false → c0.pendingWb = none →
      c0.pc = (if 0 < n then 0x0e7c#32 else 0x0e88#32) →
      c0.regs.X2 = c1Sp → c0.regs.X10 = c1Sp + BitVec.ofNat 32 ofs →
      c0.regs.X6 = BitVec.ofNat 32 n →
      ∃ (c1 : BioCoreState) (im1 : Imem),
        CoreIoExec 1
          ((List.replicate n [(0x0e7c#32, .pure), (0x0e7e#32, .pure),
            (0x0e80#32, .pure), (0x0e82#32, .pure), (0x0e84#32, .pure)]).flatten)
          (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im1) ∧
        coreImemLoaded 1 im1 ∧
        imemAgreeOutside im0 im1 (980 + ofs / 4) (980 + ofs / 4 + n) ∧
        readWords im1 (c1Sp + BitVec.ofNat 32 ofs) n =
          readWords im0 (c1Sp + BitVec.ofNat 32 (72 + ofs)) n ∧
        c1.trapped = false ∧ c1.pendingWb = none ∧
        c1.pc = 0x0e88#32 ∧ c1.regs.X2 = c1Sp ∧ c1.gpioMask = c0.gpioMask := by
  intro n
  induction n with
  | zero =>
    intro _ ofs _ _ c0 im0 hld hnt hnp hpc hsp _ _
    exact ⟨c0, im0, CoreIoExec.nil fun _ _ h => h, hld, .refl _ _ _, rfl, hnt, hnp,
      by simpa using hpc, hsp, rfl⟩
  | succ k ih =>
    intro hle ofs hofs hal c0 im0 hld hnt hnp hpc hsp hx10 hx6
    rcases c0 with ⟨pc', ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
      gm, em, tr, pw⟩
    dsimp only at hnt hnp hpc hsp hx10 hx6 ⊢
    have hpc' : pc' = 0x0e7c#32 := by simpa using hpc
    subst tr; subst pw; subst hpc'; subst hsp; subst hx10; subst hx6
    let c0' : BioCoreState :=
      ⟨0x0e7c#32, ⟨x1, c1Sp, x3, x4, x5, BitVec.ofNat 32 (k + 1), x7, x8, x9,
        c1Sp + BitVec.ofNat 32 ofs, x11, x12, x13, x14, x15⟩, gm, em, false, none⟩
    have h72 : c1Sp + BitVec.ofNat 32 ofs + (72 : Int64).toBitVec.setWidth 32 =
        c1Sp + BitVec.ofNat 32 (72 + ofs) := by
      rw [BitVec.add_assoc]; apply congrArg (c1Sp + ·); apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      have : ((72 : Int64).toBitVec.setWidth 32).toNat = 72 := rfl
      omega
    have h0 : c1Sp + BitVec.ofNat 32 ofs + (0 : Int64).toBitVec.setWidth 32 =
        c1Sp + BitVec.ofNat 32 ofs := by
      rw [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]
    have hB := coreIoExec_of_slBlock4 1 4 0x0e7c c1SgCopyBodyOps c0' im0 []
      c1Drv_dec6.2.2.2.2.2.1 hld rfl rfl rfl (by
        dsimp only [SLBlock4Pre, c1SgCopyBodyOps, Mini4Pre, execMini4, getSReg, setSReg,
          BioRegs.get, BioRegs.set, c0']
        rw [h72, h0]
        exact ⟨c1_local_ok (72 + ofs) (by omega) (by omega), c1_stack_ok ofs (by omega) hal,
          trivial, trivial, trivial⟩)
    dsimp only [evalSLBlock4, c1SgCopyBodyOps, execMini4, evalImmOp4, getSReg, setSReg,
      BioRegs.get, BioRegs.set, c0'] at hB
    rcases hB with ⟨hexB, hldB, _, _, _⟩
    have hx10' := c1_bv32_add4 ofs (by omega)
    have hx6' := c1_bv32_dec1 k (by omega)
    simp only [h72, h0, hx10', hx6',
      show (0x0e7c#32 : BitVec 32) + 2#32 = 0x0e7e#32 by decide,
      show (0x0e7e#32 : BitVec 32) + 2#32 = 0x0e80#32 by decide,
      show (0x0e80#32 : BitVec 32) + 2#32 = 0x0e82#32 by decide,
      show (0x0e82#32 : BitVec 32) + 2#32 = 0x0e84#32 by decide] at hexB hldB
    let w := im0.readWord ((c1Sp + BitVec.ofNat 32 (72 + ofs)).extractLsb' 2 10)
    let imM := im0.writeWord ((c1Sp + BitVec.ofNat 32 ofs).extractLsb' 2 10) w
    let cM : BioCoreState :=
      ⟨0x0e84#32, ⟨x1, c1Sp, x3, x4, x5, BitVec.ofNat 32 k, x7, x8, x9,
        c1Sp + BitVec.ofNat 32 (ofs + 4), x11, x12, x13, w, x15⟩, gm, em, false, none⟩
    have hBr := coreIoExec_branch4_tgt 1 0x0e84 1 .x6 .x0 (-8) 4 0x0e7c#32 0x0e88#32
      cM imM c1Drv_dec6.2.2.2.2.2.2.1 (by decide) (by decide) hldB rfl rfl rfl
    have hcond : (getSReg cM .x6 != getSReg cM .x0) = decide (0 < k) := c1_bne_nz k (by omega)
    let cN : BioCoreState := { cM with pc := if 0 < k then 0x0e7c#32 else 0x0e88#32 }
    have hBr' : CoreIoExec 1 [(0x0e84#32, .pure)]
        (fun c im => c = cM ∧ im = imM) (fun c im => c = cN ∧ im = imM) :=
      hBr.conseq (fun _ _ h => h)
        (fun c im ⟨hc, hi⟩ => ⟨by simpa only [hcond, decide_eq_true_eq] using hc, hi⟩)
    rcases ih (by omega) (ofs + 4) (by omega) (by omega) cN imM hldB rfl rfl rfl rfl rfl rfl with
      ⟨cF, imF, heRest, hldF, hagRest, hrdRest, hntF, hnpF, hpcF, hspF, hgmF⟩
    have hag1 : imemAgreeOutside im0 imM (980 + ofs / 4) (980 + ofs / 4 + 1) :=
      imemAgreeOutside_writeWord (by rw [c1_idx_toNat ofs (by omega) hal]; omega)
        (by rw [c1_idx_toNat ofs (by omega) hal]; omega) _
    have hAll := (hexB.trans hBr').trans heRest
    simp only [List.replicate_succ, List.flatten_cons, List.cons_append, List.nil_append] at hAll ⊢
    refine ⟨cF, imF, hAll, hldF, ?_, ?_, hntF, hnpF, hpcF, hspF, hgmF⟩
    · intro idx hidx
      rw [hagRest idx (by omega), hag1 idx (by omega)]
    · simp only [readWords, List.cons.injEq]
      refine ⟨?_, ?_⟩
      · rw [hagRest _ (by rw [c1_idx_toNat ofs (by omega) hal]; omega)]
        exact drv_wr_eq _ _ _ _ rfl
      · rw [show c1Sp + BitVec.ofNat 32 ofs + 4#32 = c1Sp + BitVec.ofNat 32 (ofs + 4) from
          c1_bv32_add4 ofs (by omega), hrdRest]
        have ht72 : (c1Sp + BitVec.ofNat 32 (72 + (ofs + 4))).toNat = 3920 + (72 + (ofs + 4)) := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat]
          have : (c1Sp : BitVec 32).toNat = 3920 := rfl
          have : (72 + (ofs + 4)) % 2 ^ 32 = 72 + (ofs + 4) := Nat.mod_eq_of_lt (by omega)
          rw [this]; omega
        rw [drv_readWords_eq_of_agree (by omega) (by omega) hag1 (by right; omega),
          show c1Sp + BitVec.ofNat 32 (72 + ofs) + 4#32 = c1Sp + BitVec.ofNat 32 (72 + (ofs + 4)) by
            have := c1_bv32_add4 (72 + ofs) (by omega)
            simpa [Nat.add_assoc] using this]

/-! ## 5. Core 1 Init & Montgomery Ladder Phase Proofs -/

private abbrev C1InitPost (k' : List (BitVec 32)) (c : BioCoreState) (im : Imem) : Prop :=
  coreImemLoaded 1 im ∧ readWords im c1Sp 8 = List.replicate 8 0#32 ∧
  readWords im (c1Sp + 128#32) 8 = k' ∧
  im.readWord ((c1Sp + 160#32).extractLsb' 2 10) = 30#32 ∧
  im.readWord ((c1Sp + 164#32).extractLsb' 2 10) = scalarBitMask k' 254 ∧
  im.readWord ((c1Sp + 168#32).extractLsb' 2 10) = 7#32 ∧
  im.readWord ((c1Sp + 172#32).extractLsb' 2 10) = drvKWord k' 254 ∧
  c.trapped = false ∧ c.pendingWb = none ∧
  c.pc = 0x0c84#32 ∧ c.regs.X2 = c1Sp ∧
  c.regs.X6 = 8#32 ∧ c.gpioMask = scalarBitMask k' 254

public theorem c1_init_exec (k' : List (BitVec 32)) (hk : k'.length = 8)
    (c0 : BioCoreState) (im0 : Imem)
    (hload : coreImemLoaded 1 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x0000#32) :
    CoreIoExec 1 (c1InitTr k')
      (fun c im => c = c0 ∧ im = im0)
      (fun c im =>
        coreImemLoaded 1 im ∧
        readWords im c1Sp 8 = List.replicate 8 0#32 ∧
        readWords im (c1Sp + 128#32) 8 = k' ∧
        im.readWord ((c1Sp + 160#32).extractLsb' 2 10) = 30#32 ∧
        im.readWord ((c1Sp + 164#32).extractLsb' 2 10) = scalarBitMask k' 254 ∧
        im.readWord ((c1Sp + 168#32).extractLsb' 2 10) = 7#32 ∧
        im.readWord ((c1Sp + 172#32).extractLsb' 2 10) = drvKWord k' 254 ∧
        c.trapped = false ∧ c.pendingWb = none ∧
        c.pc = 0x0c84#32 ∧ c.regs.X2 = c1Sp ∧
        c.regs.X6 = 8#32 ∧ c.gpioMask = scalarBitMask k' 254) := by
  rcases c0 with ⟨pc0, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm0, em0, tr0, pw0⟩
  dsimp only at hnt hnp hpc ⊢
  subst tr0; subst pw0; subst pc0
  let c0' : BioCoreState :=
    ⟨0x0000#32, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
     gm0, em0, false, none⟩
  have hS := coreIoExec_of_slBlock4 1 1 0x0000 c1StartOps c0' im0 [] c1Drv_dec1.1
    hload rfl rfl rfl (by dsimp [SLBlock4Pre, c1StartOps, Mini4Pre]; exact ⟨trivial, trivial⟩)
  let cS := (evalSLBlock4 c1StartOps c0' im0 []).1
  have hS' : CoreIoExec 1 [(0x0000#32, .pure)]
      (fun c im => c = c0' ∧ im = im0) (fun c im => c = cS ∧ im = im0) := hS.1
  have hJ := coreIoExec_jal4_tgt 1 0x0004 .x0 0x0c48 4 0x0008#32 0x0c4c#32
    cS im0 c1Drv_dec1.2.1 (by decide) (by decide) hS.2.1 hS.2.2.2.1 hS.2.2.2.2
    (by dsimp only [cS, evalSLBlock4, c1StartOps, execMini4, c0']; decide)
  let cMain : BioCoreState := { setSReg cS .x0 0x0008#32 with pc := 0x0c4c#32 }
  have hW := coreIoExec_of_slBlock4 1 3 0x0c4c c1InitWaitOps cMain im0 [] c1Drv_dec1.2.2.1
    hS.2.1 hS.2.2.2.1 hS.2.2.2.2 rfl
    (by dsimp [SLBlock4Pre, c1InitWaitOps, Mini4Pre]; exact ⟨trivial, trivial, trivial, trivial⟩)
  let cW := (evalSLBlock4 c1InitWaitOps cMain im0 []).1
  have hW' : CoreIoExec 1 [(0x0c4c#32, .pure), (0x0c4e#32, .pure), (0x0c50#32, .pure)]
      (fun c im => c = cMain ∧ im = im0) (fun c im => c = cW ∧ im = im0) := hW.1
  have hcW_em : cW.eventMask = 1#32 := by
    dsimp only [cW, evalSLBlock4, c1InitWaitOps, execMini4, evalBinOp4, evalImmOp4, getSReg,
      setSReg, BioRegs.get, BioRegs.set, cMain, cS, c1StartOps, c0']; decide
  have hEW := coreIoExec_evWait4 1 0x0c52 .x10 2 0x0c54#32 cW im0 c1Drv_dec1.2.2.2.1 (by decide)
    (by rw [hcW_em]; decide) hW.2.1 hW.2.2.2.1 hW.2.2.2.2
    (by dsimp only [cW, evalSLBlock4, c1InitWaitOps, execMini4, cMain]; decide)
  rw [hcW_em] at hEW
  have hEW' : CoreIoExec 1 [(0x0c52#32, .evWait 1#32)]
      (fun c im => c = cW ∧ im = im0)
      (fun c im => ∃ v, c = { setSReg cW .x10 v with pc := 0x0c54#32 } ∧ im = im0) :=
    hEW.conseq (fun _ _ h => h) (fun c im ⟨⟨v, hv⟩, hi⟩ => ⟨v, hv, hi⟩)
  have hAfterWait : ∀ evVal : BitVec 32,
      let cA : BioCoreState := { setSReg cW .x10 evVal with pc := 0x0c54#32 }
      CoreIoExec 1
        ([(0x0c54#32, .pure), (0x0c56#32, .pure), (0x0c58#32, .pure)] ++
         c1PopnX17Tr k' ++
         [(0x0c5a#32, .pure), (0x0c5c#32, .pure), (0x0c5e#32, .pure)] ++
         (List.replicate 8 [(0x0c60#32, .pure), (0x0c64#32, .pure),
           (0x0c66#32, .pure), (0x0c68#32, .pure)]).flatten ++
         [(0x0c6a#32, .pure), (0x0c6c#32, .pure), (0x0c70#32, .pure), (0x0c74#32, .pure),
          (0x0c76#32, .pure), (0x0c78#32, .pure), (0x0c7a#32, .pure), (0x0c7c#32, .pure),
          (0x0c7e#32, .pure), (0x0c80#32, .pure), (0x0c82#32, .pure)])
        (fun c im => c = cA ∧ im = im0) (C1InitPost k') := by
    intro evVal
    let cA : BioCoreState := { setSReg cW .x10 evVal with pc := 0x0c54#32 }
    have hcA_sp : cA.regs.X2 = c1Sp := by
      dsimp only [cA, cW, evalSLBlock4, c1InitWaitOps, execMini4, evalImmOp4, getSReg, setSReg,
        BioRegs.get, BioRegs.set, cMain, cS, c1StartOps, c0']; decide
    have hPK := coreIoExec_of_slBlock4 1 2 0x0c54 c1InitPopKOps cA im0 [] c1Drv_dec1.2.2.2.2.1
      hload hW.2.2.2.1 hW.2.2.2.2 rfl
      (by dsimp [SLBlock4Pre, c1InitPopKOps, Mini4Pre]; exact ⟨trivial, trivial, trivial⟩)
    let cPK := (evalSLBlock4 c1InitPopKOps cA im0 []).1
    have hPK' : CoreIoExec 1 [(0x0c54#32, .pure), (0x0c56#32, .pure)]
        (fun c im => c = cA ∧ im = im0) (fun c im => c = cPK ∧ im = im0) := hPK.1
    have hJP := coreIoExec_jal4_tgt 1 0x0c58 .x1 620 2 0x0c5a#32 0x0ec4#32
      cPK im0 c1Drv_dec1.2.2.2.2.2.1 (by decide) (by decide) hPK.2.1 hPK.2.2.2.1 hPK.2.2.2.2
      (by dsimp only [cPK, evalSLBlock4, c1InitPopKOps, execMini4, cA]; decide)
    let cJP : BioCoreState := { setSReg cPK .x1 0x0c5a#32 with pc := 0x0ec4#32 }
    rcases c1_popn_x17_exec k' hk 128 (by decide) (by decide) cJP im0 hload
      hPK.2.2.2.1 hPK.2.2.2.2 rfl
      (by dsimp only [cJP, cPK, evalSLBlock4, c1InitPopKOps, execMini4, setSReg,
        BioRegs.set]; exact hcA_sp)
      (by dsimp only [cJP, cPK, evalSLBlock4, c1InitPopKOps, execMini4, evalImmOp4, getSReg,
        setSReg, BioRegs.get, BioRegs.set]; rw [hcA_sp]; rfl)
      (by dsimp only [cJP, cPK, evalSLBlock4, c1InitPopKOps, execMini4, evalImmOp4, getSReg,
        setSReg, BioRegs.get, BioRegs.set]; decide) with
      ⟨c1, im1, hePop, hld1, hag1, hk1, hnt1, hnp1, hpc1, hsp1⟩
    have hpc1' : c1.pc = 0x0c5a#32 := by
      rw [hpc1]; dsimp only [cJP, setSReg, BioRegs.set]; decide
    have hZH := coreIoExec_of_slBlock4 1 3 0x0c5a c1ZeroHeadOps c1 im1 []
      c1Drv_dec1.2.2.2.2.2.2.1 hld1 hnt1 hnp1 hpc1'
      (by dsimp [SLBlock4Pre, c1ZeroHeadOps, Mini4Pre]; exact ⟨trivial, trivial, trivial, trivial⟩)
    let cZH := (evalSLBlock4 c1ZeroHeadOps c1 im1 []).1
    have hZH' : CoreIoExec 1 [(0x0c5a#32, .pure), (0x0c5c#32, .pure), (0x0c5e#32, .pure)]
        (fun c im => c = c1 ∧ im = im1) (fun c im => c = cZH ∧ im = im1) := hZH.1
    rcases c1_zero_loop_exec 8 (Nat.le_refl 8) 0 (by decide) (by decide) cZH im1
      hZH.2.1 hZH.2.2.2.1 hZH.2.2.2.2
      (by dsimp only [cZH, evalSLBlock4, c1ZeroHeadOps, execMini4]; rw [hpc1']; decide)
      (by dsimp only [cZH, evalSLBlock4, c1ZeroHeadOps, execMini4, setSReg,
        BioRegs.set]; exact hsp1)
      (by dsimp only [cZH, evalSLBlock4, c1ZeroHeadOps, execMini4, evalBinOp4, getSReg, setSReg,
        BioRegs.get, BioRegs.set]; rw [hsp1]; decide)
      (by dsimp only [cZH, evalSLBlock4, c1ZeroHeadOps, execMini4, evalImmOp4, getSReg, setSReg,
        BioRegs.get, BioRegs.set]; decide) with
      ⟨c2, im2, heZ, hld2, hag2, hz2, hnt2, hnp2, hpc2, hsp2⟩
    have hk2 : readWords im2 (c1Sp + 128#32) 8 = k' := by
      rw [drv_readWords_eq_of_agree (by decide) (by decide) hag2 (by decide), hk1]
    have hk7 : im2.readWord ((c1Sp + 156#32).extractLsb' 2 10) = k'.getD 7 0#32 := by
      have h1 := congrArg (fun l => l.getD 7 0#32) hk2
      simp only [readWords, BitVec.add_assoc, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD_some] at h1
      rw [show (c1Sp + 156#32 : BitVec 32) = c1Sp + 128#32 + (4#32 + (4#32 + (4#32 + (4#32 + (4#32 +
        (4#32 + 4#32)))))) by decide]
      exact h1
    -- Tail (`0x0c6a..0x0c82`, destructure `c2` first!)
    have hTail : CoreIoExec 1
        [(0x0c6a#32, .pure), (0x0c6c#32, .pure), (0x0c70#32, .pure), (0x0c74#32, .pure),
         (0x0c76#32, .pure), (0x0c78#32, .pure), (0x0c7a#32, .pure), (0x0c7c#32, .pure),
         (0x0c7e#32, .pure), (0x0c80#32, .pure), (0x0c82#32, .pure)]
        (fun c im => c = c2 ∧ im = im2) (C1InitPost k') := by
      rcases c2 with ⟨pc2, ⟨y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15⟩,
        gm2, em2, tr2, pw2⟩
      dsimp only at hnt2 hnp2 hpc2 hsp2 ⊢
      subst tr2; subst pw2; subst pc2; subst hsp2
      let c2' : BioCoreState :=
        ⟨0x0c6a#32, ⟨y1, c1Sp, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15⟩,
         gm2, em2, false, none⟩
      have hT := coreIoExec_of_slBlock4 1 11 0x0c6a c1InitTailOps c2' im2 []
        c1Drv_dec1.2.2.2.2.2.2.2.2.2 hld2 rfl rfl rfl (by
          dsimp only [SLBlock4Pre, c1InitTailOps, Mini4Pre, execMini4, getSReg, setSReg,
            BioRegs.get, BioRegs.set, c2']
          exact ⟨c1_local_ok 156 (by decide) (by decide), trivial, trivial, trivial,
            c1_stack_ok 172 (by decide) (by decide), trivial,
            c1_stack_ok 160 (by decide) (by decide), c1_stack_ok 164 (by decide) (by decide),
            trivial, c1_stack_ok 168 (by decide) (by decide), trivial, trivial⟩)
      dsimp only [evalSLBlock4, c1InitTailOps, execMini4, evalImmOp4, getSReg, setSReg,
        BioRegs.get, BioRegs.set, c2'] at hT
      rcases hT with ⟨hexT, hldT, _, _, _⟩
      have hki := drv_kWord_init k'
      simp only [show (156 : Int64).toBitVec.setWidth 32 = 156#32 from rfl, hk7,
        show (1 : Int64).toBitVec.toNat = 1 from rfl, show (31 : Int64).toBitVec.toNat =
          31 from rfl,
        hki.1, hki.2] at hexT hldT
      refine hexT.conseq (fun _ _ h => h) ?_
      rintro cF imF ⟨hcEq, himEq⟩
      rw [hcEq]
      have hagT : imemAgreeOutside im2 imF 1020 1024 := by
        rw [himEq]
        exact (((imemAgreeOutside_writeWord (by decide) (by decide) _).trans
          (imemAgreeOutside_writeWord (by decide) (by decide) _)).trans
          (imemAgreeOutside_writeWord (by decide) (by decide) _)).trans
          (imemAgreeOutside_writeWord (by decide) (by decide) _)
      refine ⟨himEq ▸ hldT, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl, by dsimp only; decide, rfl,
        by dsimp only; decide, rfl⟩
      · rw [drv_readWords_eq_of_agree (by decide) (by decide) hagT (by decide)]
        simpa using hz2
      · rw [drv_readWords_eq_of_agree (by decide) (by decide) hagT (by decide), hk2]
      · rw [himEq, drv_wr_ne _ _ _ _ (by decide), drv_wr_ne _ _ _ _ (by decide),
          drv_wr_eq _ _ _ _ (by decide)]; decide
      · rw [himEq, drv_wr_ne _ _ _ _ (by decide), drv_wr_eq _ _ _ _ (by decide)]
      · rw [himEq, drv_wr_eq _ _ _ _ (by decide)]; decide
      · rw [himEq, drv_wr_ne _ _ _ _ (by decide), drv_wr_ne _ _ _ _ (by decide),
          drv_wr_ne _ _ _ _ (by decide), drv_wr_eq _ _ _ _ (by decide)]
    have hAll2 := hPK'.trans (hJP.trans (hePop.trans (hZH'.trans (heZ.trans hTail))))
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using hAll2
  have hTail := coreIoExec_exists_left hAfterWait
  have hAll := hS'.trans (hJ.trans (hW'.trans (hEW'.trans hTail)))
  simpa only [c1InitTr, List.append_assoc, List.cons_append, List.nil_append] using hAll

/-- Postcondition of Core 1 scalar shift + barrier (`0x0d40..0x0d94`). -/
private abbrev C1ShiftPost (iter : Nat) (k' : List (BitVec 32)) (im0 : Imem)
    (c : BioCoreState) (im : Imem) : Prop :=
  coreImemLoaded 1 im ∧
  imemAgreeOutside im0 im 1020 1024 ∧
  (0 < iter →
    im.readWord ((c1Sp + 160#32).extractLsb' 2 10) = BitVec.ofNat 32 ((iter - 1) % 32) ∧
    im.readWord ((c1Sp + 164#32).extractLsb' 2 10) = scalarBitMask k' (iter - 1) ∧
    im.readWord ((c1Sp + 168#32).extractLsb' 2 10) = BitVec.ofNat 32 ((iter - 1) / 32) ∧
    im.readWord ((c1Sp + 172#32).extractLsb' 2 10) = drvKWord k' (iter - 1) ∧
    c.regs.X6 = c1X3WaitMask (iter - 1) ∧
    c.gpioMask = (scalarBitMask k' iter ^^^ scalarBitMask k' (iter - 1))) ∧
  (iter = 0 → im.readWord ((c1Sp + 164#32).extractLsb' 2 10) = scalarBitMask k' 0) ∧
  c.trapped = false ∧ c.pendingWb = none ∧
  c.pc = (if 0 < iter then 0x0c84#32 else 0x0d98#32) ∧ c.regs.X2 = c1Sp

/-- Core 1 scalar shift + barrier (`0x0d40..0x0d94`) at end of ladder iteration `iter ≤ 254`. -/
private theorem c1_scalar_shift_exec (iter : Nat) (hiter : iter ≤ 254)
    (k' : List (BitVec 32)) (_ : k'.length = 8)
    (c0 : BioCoreState) (im0 : Imem)
    (hload : coreImemLoaded 1 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x0d40#32) (hsp : c0.regs.X2 = c1Sp)
    (hkM : readWords im0 (c1Sp + 128#32) 8 = k')
    (hbitM : im0.readWord ((c1Sp + 160#32).extractLsb' 2 10) = BitVec.ofNat 32 (iter % 32))
    (hswM : im0.readWord ((c1Sp + 164#32).extractLsb' 2 10) = scalarBitMask k' iter)
    (hwidxM : im0.readWord ((c1Sp + 168#32).extractLsb' 2 10) = BitVec.ofNat 32 (iter / 32))
    (hkwM : im0.readWord ((c1Sp + 172#32).extractLsb' 2 10) = drvKWord k' iter) :
    CoreIoExec 1 (c1ScalarShiftTr iter)
      (fun c im => c = c0 ∧ im = im0) (C1ShiftPost iter k' im0) := by
  rcases c0 with ⟨pc0, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm0, em0, tr0, pw0⟩
  dsimp only at hnt hnp hpc hsp ⊢
  subst tr0; subst pw0; subst pc0; subst hsp
  let c0' : BioCoreState :=
    ⟨0x0d40#32, ⟨x1, c1Sp, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
     gm0, em0, false, none⟩
  have hSH := coreIoExec_of_slBlock4 1 9 0x0d40 c1ShiftHeadOps c0' im0 []
    c1Drv_dec3.2.2.2.2.1 hload rfl rfl rfl (by
      dsimp only [SLBlock4Pre, c1ShiftHeadOps, Mini4Pre, execMini4, getSReg, setSReg,
        BioRegs.get, BioRegs.set, c0']
      exact ⟨c1_local_ok 160 (by decide) (by decide), trivial, trivial, trivial, trivial,
        trivial, trivial, trivial, c1_stack_ok 160 (by decide) (by decide), trivial⟩)
  dsimp only [evalSLBlock4, c1ShiftHeadOps, execMini4, evalBinOp4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set, c0'] at hSH
  rcases hSH with ⟨hexH, hldH, _, _, _⟩
  have hpar : (BitVec.ofNat 32 (iter % 32) &&& 1#32) =
      if iter % 2 = 0 then 0#32 else 1#32 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
    have h1 : (iter % 32) % 2 ^ 32 = iter % 32 := Nat.mod_eq_of_lt (by omega)
    rw [h1, show (1 : Nat) % 2 ^ 32 = 1 from rfl, Nat.and_one_is_mod]
    by_cases he : iter % 2 = 0
    · simp [he, show (iter % 32) % 2 = 0 by omega]
    · simp [he, show (iter % 32) % 2 = 1 by omega]
  have hbarMask : (2#32 : BitVec 32) <<< ((BitVec.ofNat 32 (iter % 32) &&& 1#32).toNat % 32) =
      c1BarWaitMask iter := by
    rw [hpar]; unfold c1BarWaitMask; split <;> decide
  have hx3Next : (((c1BarWaitMask iter) ^^^ 6#32) <<< 2) =
      if iter % 2 = 0 then 16#32 else 8#32 := by
    unfold c1BarWaitMask; split <;> decide
  have hx3NextEq : 0 < iter → (if iter % 2 = 0 then 16#32 else 8#32) = c1X3WaitMask (iter - 1) := by
    intro hpos; unfold c1X3WaitMask
    by_cases he : iter % 2 = 0
    · simp [he, show (iter - 1) % 2 ≠ 0 by omega]
    · simp [he, show (iter - 1) % 2 = 0 by omega]
  let bDec := BitVec.ofNat 32 (iter % 32) + (-1 : Int64).toBitVec.setWidth 32
  let t1N : BitVec 32 := if iter % 2 = 0 then 16#32 else 8#32
  simp only [show (160 : Int64).toBitVec.setWidth 32 = 160#32 from rfl, hbitM,
    show (1 : Int64).toBitVec.setWidth 32 = 1#32 from rfl,
    show (2 : Int64).toBitVec.setWidth 32 = 2#32 from rfl,
    show (6 : Int64).toBitVec.setWidth 32 = 6#32 from rfl,
    show (2 : Int64).toBitVec.toNat = 2 from rfl,
    BitVec.zero_add, hbarMask, hx3Next,
    show (0x0d40#32 : BitVec 32) + 4#32 = 0x0d44#32 by decide,
    show (0x0d44#32 : BitVec 32) + 4#32 = 0x0d48#32 by decide,
    show (0x0d48#32 : BitVec 32) + 4#32 = 0x0d4c#32 by decide,
    show (0x0d4c#32 : BitVec 32) + 4#32 = 0x0d50#32 by decide,
    show (0x0d50#32 : BitVec 32) + 2#32 = 0x0d52#32 by decide,
    show (0x0d52#32 : BitVec 32) + 2#32 = 0x0d54#32 by decide,
    show (0x0d54#32 : BitVec 32) + 4#32 = 0x0d58#32 by decide,
    show (0x0d58#32 : BitVec 32) + 2#32 = 0x0d5a#32 by decide,
    show (0x0d5a#32 : BitVec 32) + 2#32 = 0x0d5c#32 by decide] at hexH hldH
  let imH := im0.writeWord ((c1Sp + 160#32).extractLsb' 2 10) bDec
  let cH : BioCoreState :=
    ⟨0x0d5c#32, ⟨x1, c1Sp, x3, x4, x5, t1N, x7, x8, x9, bDec,
      BitVec.ofNat 32 (iter % 32) &&& 1#32, c1BarWaitMask iter, x13, x14, x15⟩,
     gm0, c1BarWaitMask iter, false, none⟩
  have hagH : imemAgreeOutside im0 imH 1020 1021 :=
    imemAgreeOutside_writeWord (by decide) (by decide) _
  have hBr1 := coreIoExec_branch4_tgt 1 0x0d5c 3 .x10 .x0 28 4 0x0d78#32 0x0d60#32
    cH imH c1Drv_dec3.2.2.2.2.2.1 (by decide) (by decide) hldH rfl rfl rfl
  have hSltB : bDec.slt 0#32 = decide (iter % 32 = 0) := by
    have hm1 : ((-1 : Int64).toBitVec.setWidth 32).toNat = 2 ^ 32 - 1 := by decide
    by_cases hz : iter % 32 = 0
    · simp only [bDec, hz]; decide
    · have hbDec : bDec = BitVec.ofNat 32 (iter % 32 - 1) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, hm1]; omega
      rw [hbDec, show decide (iter % 32 = 0) = false from decide_eq_false hz]
      exact c1_slt_zero_of_lt (iter % 32 - 1) (by omega)
  -- Helper for `0x0d90` evWait + `0x0d94` branch (`0x0c84` if `0 < iter` else `0x0d98`)
  have hBarEnd : ∀ (cE : BioCoreState) (imE : Imem) (hldE : coreImemLoaded 1 imE)
      (hagE : imemAgreeOutside im0 imE 1020 1024),
      cE.trapped = false → cE.pendingWb = none → cE.pc = 0x0d90#32 → cE.regs.X2 = c1Sp →
      cE.eventMask = c1BarWaitMask iter →
      cE.regs.X10 = (if 0 < iter then 0#32 else 0xffffffff#32) →
      (0 < iter →
        imE.readWord ((c1Sp + 160#32).extractLsb' 2 10) = BitVec.ofNat 32 ((iter - 1) % 32) ∧
        imE.readWord ((c1Sp + 164#32).extractLsb' 2 10) = scalarBitMask k' (iter - 1) ∧
        imE.readWord ((c1Sp + 168#32).extractLsb' 2 10) = BitVec.ofNat 32 ((iter - 1) / 32) ∧
        imE.readWord ((c1Sp + 172#32).extractLsb' 2 10) = drvKWord k' (iter - 1) ∧
        cE.regs.X6 = c1X3WaitMask (iter - 1) ∧
        cE.gpioMask = (scalarBitMask k' iter ^^^ scalarBitMask k' (iter - 1))) →
      (iter = 0 → imE.readWord ((c1Sp + 164#32).extractLsb' 2 10) = scalarBitMask k' 0) →
      CoreIoExec 1 [(0x0d90#32, .evWait (c1BarWaitMask iter)), (0x0d94#32, .pure)]
        (fun c im => c = cE ∧ im = imE) (C1ShiftPost iter k' im0) := by
    intro cE imE hldE hagE hntE hnpE hpcE hspE hemE hx10E hposInv h0Inv
    have hEW := coreIoExec_evWait4 1 0x0d90 .x11 4 0x0d94#32 cE imE
      c1Drv_dec3.2.2.2.2.2.2.2.2.2.2.1 (by decide)
      (by rw [hemE]; unfold c1BarWaitMask; split <;> decide) hldE hntE hnpE hpcE
    rw [hemE] at hEW
    have hEW' : CoreIoExec 1 [(0x0d90#32, .evWait (c1BarWaitMask iter))]
        (fun c im => c = cE ∧ im = imE)
        (fun c im => ∃ v, c = { setSReg cE .x11 v with pc := 0x0d94#32 } ∧ im = imE) :=
      hEW.conseq (fun _ _ h => h) (fun c im ⟨⟨v, hv⟩, hi⟩ => ⟨v, hv, hi⟩)
    have hAfter : ∀ v : BitVec 32,
        let cW : BioCoreState := { setSReg cE .x11 v with pc := 0x0d94#32 }
        CoreIoExec 1 [(0x0d94#32, .pure)] (fun c im => c = cW ∧ im = imE)
          (C1ShiftPost iter k' im0) := by
      intro v
      let cW : BioCoreState := { setSReg cE .x11 v with pc := 0x0d94#32 }
      have hBrF := coreIoExec_branch4_tgt 1 0x0d94 3 .x10 .x0 (-272) 4 0x0c84#32 0x0d98#32
        cW imE c1Drv_dec3.2.2.2.2.2.2.2.2.2.2.2 (by decide) (by decide) hldE hntE hnpE rfl
      refine hBrF.conseq (fun _ _ h => h) ?_
      rintro cF imF ⟨hcEq, himEq⟩
      rw [hcEq, himEq]
      refine ⟨hldE, hagE, hposInv, h0Inv, hntE, hnpE, ?_, hspE⟩
      dsimp only [getSReg, BioRegs.get, cW, setSReg, BioRegs.set]
      by_cases hpos : 0 < iter <;> simp only [hx10E, hpos, ↓reduceIte] <;> decide
    exact (hEW'.trans (coreIoExec_exists_left hAfter))
  -- Helper for `0x0d78..0x0d8e` bit extract (used when `0 < iter`)
  have hShiftBit : ∀ (hpos : 0 < iter) (cB : BioCoreState) (imB : Imem)
      (hldB : coreImemLoaded 1 imB) (hagB : imemAgreeOutside im0 imB 1020 1024),
      cB.trapped = false → cB.pendingWb = none → cB.pc = 0x0d78#32 → cB.regs.X2 = c1Sp →
      cB.regs.X6 = t1N → cB.eventMask = c1BarWaitMask iter →
      imB.readWord ((c1Sp + 160#32).extractLsb' 2 10) = BitVec.ofNat 32 ((iter - 1) % 32) →
      imB.readWord ((c1Sp + 164#32).extractLsb' 2 10) = scalarBitMask k' iter →
      imB.readWord ((c1Sp + 168#32).extractLsb' 2 10) = BitVec.ofNat 32 ((iter - 1) / 32) →
      imB.readWord ((c1Sp + 172#32).extractLsb' 2 10) =
        (if iter % 32 = 0 then k'.getD (iter / 32 - 1) 0#32 else drvKWord k' iter) →
      CoreIoExec 1
        [(0x0d78#32, .pure), (0x0d7c#32, .pure), (0x0d80#32, .pure), (0x0d82#32, .pure),
         (0x0d84#32, .pure), (0x0d88#32, .pure), (0x0d8c#32, .pure), (0x0d8e#32, .pure),
         (0x0d90#32, .evWait (c1BarWaitMask iter)), (0x0d94#32, .pure)]
        (fun c im => c = cB ∧ im = imB) (C1ShiftPost iter k' im0) := by
    intro hpos cB imB hldB hagB hntB hnpB hpcB hspB hx6B hemB hbB hswB hwiB hkwB
    rcases cB with ⟨pcB, ⟨y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15⟩,
      gmB, emB, trB, pwB⟩
    dsimp only at hntB hnpB hpcB hspB hx6B hemB ⊢
    subst trB; subst pwB; subst pcB; subst hspB; subst hx6B; subst hemB
    let cB' : BioCoreState :=
      ⟨0x0d78#32, ⟨y1, c1Sp, y3, y4, y5, t1N, y7, y8, y9, y10, y11, y12, y13, y14, y15⟩,
       gmB, c1BarWaitMask iter, false, none⟩
    have hSB := coreIoExec_of_slBlock4 1 8 0x0d78 c1ShiftBitOps cB' imB []
      c1Drv_dec3.2.2.2.2.2.2.2.2.2.1 hldB rfl rfl rfl (by
        dsimp only [SLBlock4Pre, c1ShiftBitOps, Mini4Pre, execMini4, getSReg, setSReg,
          BioRegs.get, BioRegs.set, cB']
        exact ⟨c1_local_ok 172 (by decide) (by decide), trivial, trivial,
          c1_stack_ok 172 (by decide) (by decide), c1_local_ok 164 (by decide) (by decide),
          trivial, c1_stack_ok 164 (by decide) (by decide), trivial, trivial⟩)
    dsimp only [evalSLBlock4, c1ShiftBitOps, execMini4, evalBinOp4, evalImmOp4, getSReg, setSReg,
      BioRegs.get, BioRegs.set, cB'] at hSB
    rcases hSB with ⟨hexSB, hldSB, _, _, _⟩
    have hks := drv_kWord_step k' iter hpos hiter
    dsimp only at hks
    simp only [show (172 : Int64).toBitVec.setWidth 32 = 172#32 from rfl,
      show (164 : Int64).toBitVec.setWidth 32 = 164#32 from rfl,
      show (31 : Int64).toBitVec.toNat = 31 from rfl,
      show (1 : Int64).toBitVec.toNat = 1 from rfl,
      show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.zero_add,
      hkwB, hks.1, hks.2,
      drv_wr_ne _ _ _ _ (by decide : ((c1Sp + 164#32).extractLsb' 2 10 == (c1Sp +
        172#32).extractLsb' 2 10) = false),
      hswB,
      show (0x0d78#32 : BitVec 32) + 4#32 = 0x0d7c#32 by decide,
      show (0x0d7c#32 : BitVec 32) + 4#32 = 0x0d80#32 by decide,
      show (0x0d80#32 : BitVec 32) + 2#32 = 0x0d82#32 by decide,
      show (0x0d82#32 : BitVec 32) + 2#32 = 0x0d84#32 by decide,
      show (0x0d84#32 : BitVec 32) + 4#32 = 0x0d88#32 by decide,
      show (0x0d88#32 : BitVec 32) + 4#32 = 0x0d8c#32 by decide,
      show (0x0d8c#32 : BitVec 32) + 2#32 = 0x0d8e#32 by decide,
      show (0x0d8e#32 : BitVec 32) + 2#32 = 0x0d90#32 by decide] at hexSB hldSB
    let imE := (imB.writeWord ((c1Sp + 172#32).extractLsb' 2 10) (drvKWord k' (iter - 1))).writeWord
      ((c1Sp + 164#32).extractLsb' 2 10) (scalarBitMask k' (iter - 1))
    let cE : BioCoreState :=
      ⟨0x0d90#32, ⟨y1, c1Sp, y3, y4, y5, t1N, y7, y8, y9, 0#32, y11, y12,
        scalarBitMask k' (iter - 1), scalarBitMask k' iter, y15⟩,
       scalarBitMask k' iter ^^^ scalarBitMask k' (iter - 1), c1BarWaitMask iter, false, none⟩
    have hagE : imemAgreeOutside im0 imE 1020 1024 :=
      (hagB.trans (imemAgreeOutside_writeWord (by decide) (by decide) _)).trans
        (imemAgreeOutside_writeWord (by decide) (by decide) _)
    have hTail := hBarEnd cE imE hldSB hagE rfl rfl rfl rfl rfl (by dsimp only [cE]; simp [hpos])
      (fun _ => ⟨by rw [drv_wr_ne _ _ _ _ (by decide), drv_wr_ne _ _ _ _ (by decide), hbB],
        by exact drv_wr_eq _ _ _ _ rfl,
        by rw [drv_wr_ne _ _ _ _ (by decide), drv_wr_ne _ _ _ _ (by decide), hwiB],
        by rw [drv_wr_ne _ _ _ _ (by decide), drv_wr_eq _ _ _ _ rfl],
        hx3NextEq hpos, rfl⟩)
      (fun hz => absurd hz (by omega))
    simpa only [List.cons_append, List.nil_append] using hexSB.trans hTail
  -- Split into the 3 public loop-counter cases
  by_cases hmod : iter % 32 > 0
  · have hpos : 0 < iter := by omega
    have hnz : iter % 32 ≠ 0 := by omega
    have hcond1 : (!((getSReg cH .x10).slt (getSReg cH .x0))) = true := by
      dsimp only [getSReg, BioRegs.get, cH]; rw [hSltB]; simp [hnz]
    let cB : BioCoreState := { cH with pc := 0x0d78#32 }
    have hBr1' : CoreIoExec 1 [(0x0d5c#32, .pure)]
        (fun c im => c = cH ∧ im = imH) (fun c im => c = cB ∧ im = imH) :=
      hBr1.conseq (fun _ _ h => h) (fun c im ⟨hc, hi⟩ =>
        ⟨by simpa only [hcond1, ↓reduceIte] using hc, hi⟩)
    have hbDecEq : bDec = BitVec.ofNat 32 ((iter - 1) % 32) := by
      apply BitVec.eq_of_toNat_eq
      have hm1 : ((-1 : Int64).toBitVec.setWidth 32).toNat = 2 ^ 32 - 1 := by decide
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, hm1]; omega
    have hT := hShiftBit hpos cB imH hldH (fun idx hidx => hagH idx (by omega))
      rfl rfl rfl rfl rfl rfl
      (by rw [drv_wr_eq _ _ _ _ rfl, hbDecEq])
      (by rw [drv_wr_ne _ _ _ _ (by decide), hswM])
      (by rw [drv_wr_ne _ _ _ _ (by decide), hwidxM, show (iter - 1) / 32 = iter / 32 by omega])
      (by rw [drv_wr_ne _ _ _ _ (by decide), hkwM]; simp [hnz])
    have hAll := hexH.trans (hBr1'.trans hT)
    simpa only [c1ScalarShiftTr, hmod, ↓reduceIte, List.cons_append, List.nil_append,
      List.append_assoc] using hAll
  · have hm0 : iter % 32 = 0 := by omega
    have hcond1 : (!((getSReg cH .x10).slt (getSReg cH .x0))) = false := by
      dsimp only [getSReg, BioRegs.get, cH]; rw [hSltB]; simp [hm0]
    let cWC0 : BioCoreState := { cH with pc := 0x0d60#32 }
    have hBr1' : CoreIoExec 1 [(0x0d5c#32, .pure)]
        (fun c im => c = cH ∧ im = imH) (fun c im => c = cWC0 ∧ im = imH) :=
      hBr1.conseq (fun _ _ h => h)
        (fun c im ⟨hc, hi⟩ => ⟨by simpa only [hcond1, Bool.false_eq_true, ↓reduceIte] using hc, hi⟩)
    have hWC := coreIoExec_of_slBlock4 1 2 0x0d60 c1ShiftWordChkOps cWC0 imH []
      c1Drv_dec3.2.2.2.2.2.2.1 hldH rfl rfl rfl (by
        dsimp only [SLBlock4Pre, c1ShiftWordChkOps, Mini4Pre, execMini4, getSReg, BioRegs.get, cWC0,
          cH]
        exact ⟨c1_local_ok 168 (by decide) (by decide), trivial, trivial⟩)
    dsimp only [evalSLBlock4, c1ShiftWordChkOps, execMini4, evalImmOp4, getSReg, setSReg,
      BioRegs.get, BioRegs.set, cWC0, cH] at hWC
    rcases hWC with ⟨hexWC, _, _, _, _⟩
    let wDec := BitVec.ofNat 32 (iter / 32) + (-1 : Int64).toBitVec.setWidth 32
    have hwidxH : imH.readWord ((c1Sp + 168#32).extractLsb' 2 10) =
      BitVec.ofNat 32 (iter / 32) := by
      rw [drv_wr_ne _ _ _ _ (by decide), hwidxM]
    simp only [show (168 : Int64).toBitVec.setWidth 32 = 168#32 from rfl, hwidxH,
      show (0x0d60#32 : BitVec 32) + 2#32 = 0x0d62#32 by decide,
      show (0x0d62#32 : BitVec 32) + 2#32 = 0x0d64#32 by decide] at hexWC
    let cWC : BioCoreState :=
      ⟨0x0d64#32, ⟨x1, c1Sp, x3, x4, x5, t1N, x7, x8, x9, wDec,
        BitVec.ofNat 32 (iter % 32) &&& 1#32, c1BarWaitMask iter, x13, x14, x15⟩,
       gm0, c1BarWaitMask iter, false, none⟩
    have hBr2 := coreIoExec_branch4_tgt 1 0x0d64 2 .x10 .x0 44 4 0x0d90#32 0x0d68#32
      cWC imH c1Drv_dec3.2.2.2.2.2.2.2.1 (by decide) (by decide) hldH rfl rfl rfl
    by_cases hpos : iter > 0
    · have hwPos : 0 < iter / 32 := by omega
      have hwDecEq : wDec = BitVec.ofNat 32 (iter / 32 - 1) := by
        apply BitVec.eq_of_toNat_eq
        have hm1 : ((-1 : Int64).toBitVec.setWidth 32).toNat = 2 ^ 32 - 1 := by decide
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, hm1]; omega
      have hcond2 : ((getSReg cWC .x10).slt (getSReg cWC .x0)) = false := by
        dsimp only [getSReg, BioRegs.get, cWC]; rw [hwDecEq]
        exact c1_slt_zero_of_lt (iter / 32 - 1) (by omega)
      let cRL0 : BioCoreState :=
        ⟨0x0d68#32, ⟨x1, c1Sp, x3, x4, x5, t1N, x7, x8, x9, BitVec.ofNat 32 (iter / 32 - 1),
          BitVec.ofNat 32 (iter % 32) &&& 1#32, c1BarWaitMask iter, x13, x14, x15⟩,
         gm0, c1BarWaitMask iter, false, none⟩
      have hBr2' : CoreIoExec 1 [(0x0d64#32, .pure)]
          (fun c im => c = cWC ∧ im = imH) (fun c im => c = cRL0 ∧ im = imH) :=
        hBr2.conseq (fun _ _ h => h)
          (fun c im ⟨hc, hi⟩ => ⟨by
            rw [hc, hcond2]
            simp only [Bool.false_eq_true, ↓reduceIte, cWC, hwDecEq]
            rfl, hi⟩)
      have haddr : c1Sp + 128#32 + (BitVec.ofNat 32 (iter / 32 - 1) <<< 2) =
          c1Sp + BitVec.ofNat 32 (128 + 4 * (iter / 32 - 1)) := by
        rw [BitVec.add_assoc]; apply congrArg (c1Sp + ·); apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
        omega
      have hRL := coreIoExec_of_slBlock4 1 8 0x0d68 c1ShiftReloadOps cRL0 imH []
        c1Drv_dec3.2.2.2.2.2.2.2.2.1 hldH rfl rfl rfl (by
          dsimp only [SLBlock4Pre, c1ShiftReloadOps, Mini4Pre, execMini4, evalBinOp4, evalImmOp4,
            getSReg, setSReg, BioRegs.get, BioRegs.set, cRL0]
          rw [show (2 : Int64).toBitVec.toNat = 2 from rfl,
            show (128 : Int64).toBitVec.setWidth 32 = 128#32 from rfl,
            show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero, haddr]
          exact ⟨c1_stack_ok 168 (by decide) (by decide), trivial, trivial, trivial,
            c1_local_ok (128 + 4 * (iter / 32 - 1)) (by omega) (by omega),
            c1_stack_ok 172 (by decide) (by decide), trivial,
            c1_stack_ok 160 (by decide) (by decide), trivial⟩)
      dsimp only [evalSLBlock4, c1ShiftReloadOps, execMini4, evalBinOp4, evalImmOp4, getSReg,
        setSReg, BioRegs.get, BioRegs.set, cRL0] at hRL
      rcases hRL with ⟨hexRL, hldRL, _, _, _⟩
      have hkRead : ((imH.writeWord ((c1Sp + 168#32).extractLsb' 2 10)
          (BitVec.ofNat 32 (iter / 32 - 1))).readWord
          ((c1Sp + BitVec.ofNat 32 (128 + 4 * (iter / 32 - 1))).extractLsb' 2 10)) =
          k'.getD (iter / 32 - 1) 0#32 := by
        have hidxK : ((c1Sp + BitVec.ofNat 32 (128 + 4 * (iter / 32 - 1))).extractLsb' 2 10).toNat =
            1012 + (iter / 32 - 1) := by
          have := c1_idx_toNat (128 + 4 * (iter / 32 - 1)) (by omega) (by omega)
          omega
        rw [drv_wr_ne _ _ _ _ (by
              have : ((c1Sp + 168#32).extractLsb' 2 10).toNat = 1022 := by decide
              simp only [beq_eq_false_iff_ne, ne_eq]; intro h; rw [h] at hidxK; omega),
            hagH _ (by omega)]
        have h1 := congrArg (fun l => l.getD (iter / 32 - 1) 0#32) hkM
        rw [← h1]
        have hm := show iter / 32 - 1 < 8 by omega
        generalize iter / 32 - 1 = j at hm ⊢
        match j, hm with
        | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ =>
          simp only [readWords, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
            Option.getD_some]
          try exact congrArg im0.readWord (by decide)
      simp only [show (168 : Int64).toBitVec.setWidth 32 = 168#32 from rfl,
        show (128 : Int64).toBitVec.setWidth 32 = 128#32 from rfl,
        show (172 : Int64).toBitVec.setWidth 32 = 172#32 from rfl,
        show (160 : Int64).toBitVec.setWidth 32 = 160#32 from rfl,
        show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero,
        show (2 : Int64).toBitVec.toNat = 2 from rfl,
        show (31 : Int64).toBitVec.setWidth 32 = 31#32 from rfl, BitVec.zero_add,
        haddr, hkRead,
        show (0x0d68#32 : BitVec 32) + 2#32 = 0x0d6a#32 by decide,
        show (0x0d6a#32 : BitVec 32) + 2#32 = 0x0d6c#32 by decide,
        show (0x0d6c#32 : BitVec 32) + 2#32 = 0x0d6e#32 by decide,
        show (0x0d6e#32 : BitVec 32) + 2#32 = 0x0d70#32 by decide,
        show (0x0d70#32 : BitVec 32) + 2#32 = 0x0d72#32 by decide,
        show (0x0d72#32 : BitVec 32) + 2#32 = 0x0d74#32 by decide,
        show (0x0d74#32 : BitVec 32) + 2#32 = 0x0d76#32 by decide,
        show (0x0d76#32 : BitVec 32) + 2#32 = 0x0d78#32 by decide] at hexRL hldRL
      let imRL := ((imH.writeWord ((c1Sp + 168#32).extractLsb' 2 10)
        (BitVec.ofNat 32 (iter / 32 - 1))).writeWord ((c1Sp + 172#32).extractLsb' 2 10)
        (k'.getD (iter / 32 - 1) 0#32)).writeWord ((c1Sp + 160#32).extractLsb' 2 10) 31#32
      let cRL : BioCoreState :=
        ⟨0x0d78#32, ⟨x1, c1Sp, x3, x4, x5, t1N, x7, x8, x9, 31#32,
          c1Sp + BitVec.ofNat 32 (128 + 4 * (iter / 32 - 1)), c1BarWaitMask iter, x13, x14, x15⟩,
         gm0, c1BarWaitMask iter, false, none⟩
      have hagH' : imemAgreeOutside im0 imH 1020 1024 := fun idx hidx => hagH idx (by omega)
      have hagRL : imemAgreeOutside im0 imRL 1020 1024 :=
        imemAgreeOutside.trans
          (imemAgreeOutside.trans
            (imemAgreeOutside.trans hagH'
              (imemAgreeOutside_writeWord (by decide) (by decide) _))
            (imemAgreeOutside_writeWord (by decide) (by decide) _))
          (imemAgreeOutside_writeWord (by decide) (by decide) _)
      have hT := hShiftBit hpos cRL imRL hldRL hagRL rfl rfl rfl rfl rfl rfl
        (by rw [drv_wr_eq _ _ _ _ rfl, show (iter - 1) % 32 = 31 by omega])
        (by rw [drv_wr_ne _ _ _ _ (by decide), drv_wr_ne _ _ _ _ (by decide),
            drv_wr_ne _ _ _ _ (by decide), drv_wr_ne _ _ _ _ (by decide), hswM])
        (by rw [drv_wr_ne _ _ _ _ (by decide), drv_wr_ne _ _ _ _ (by decide),
            drv_wr_eq _ _ _ _ rfl, show (iter - 1) / 32 = iter / 32 - 1 by omega])
        (by rw [drv_wr_ne _ _ _ _ (by decide), drv_wr_eq _ _ _ _ rfl]; simp [hm0])
      have hAll := hexH.trans (hBr1'.trans (hexWC.trans (hBr2'.trans (hexRL.trans hT))))
      simpa only [c1ScalarShiftTr, hmod, hpos, ↓reduceIte, List.cons_append, List.nil_append,
        List.append_assoc] using hAll
    · have hz : iter = 0 := by omega
      have hwDecEq : wDec = 0xffffffff#32 := by simp only [wDec, hz]; decide
      have hcond2 : ((getSReg cWC .x10).slt (getSReg cWC .x0)) = true := by
        dsimp only [getSReg, BioRegs.get, cWC]; rw [hwDecEq]; decide
      let cEnd : BioCoreState := { cWC with pc := 0x0d90#32 }
      have hBr2' : CoreIoExec 1 [(0x0d64#32, .pure)]
          (fun c im => c = cWC ∧ im = imH) (fun c im => c = cEnd ∧ im = imH) :=
        hBr2.conseq (fun _ _ h => h)
          (fun c im ⟨hc, hi⟩ => ⟨by simpa only [hcond2, ↓reduceIte] using hc, hi⟩)
      have hT := hBarEnd cEnd imH hldH (fun idx hidx => hagH idx (by omega))
        rfl rfl rfl rfl rfl (by dsimp only [cEnd, cWC]; rw [hwDecEq]; simp [hz])
        (fun hlt => absurd hlt (by omega))
        (fun _ => by rw [drv_wr_ne _ _ _ _ (by decide), hswM, hz])
      have hAll := hexH.trans (hBr1'.trans (hexWC.trans (hBr2'.trans hT)))
      simpa only [c1ScalarShiftTr, hmod, hpos, ↓reduceIte, List.cons_append, List.nil_append,
        List.append_assoc] using hAll

private theorem c1_push_bb_exec (bb : List (BitVec 32)) (hbb : bb.length = 8)
    (c0 : BioCoreState) (im0 : Imem)
    (hload : coreImemLoaded 1 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x0cdc#32) (hsp : c0.regs.X2 = c1Sp)
    (hbbM : readWords im0 (c1Sp + 32#32) 8 = bb) :
    ∃ c1 : BioCoreState,
      CoreIoExec 1 (c1PushBbTr bb)
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im0) ∧
      c1.trapped = false ∧ c1.pendingWb = none ∧
      c1.pc = 0x0d00#32 ∧ c1.regs.X2 = c1Sp := by
  rcases bb with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7,
    _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    (try simp at hbb; done)
  simp only [readWords, List.cons.injEq, and_true] at hbbM
  rcases hbbM with ⟨hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7⟩
  rcases c0 with ⟨pc0, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  dsimp only at hnt hnp hpc hsp ⊢
  subst tr; subst pw; subst pc0; subst hsp
  let c0' : BioCoreState :=
    ⟨0x0cdc#32, ⟨x1, c1Sp, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
     gm, em, false, none⟩
  have hB := coreIoExec_of_slBlock4 1 17 0x0cdc c1PushBbOps c0' im0 []
    c1Drv_dec2.2.2.2.2.2.1 hload rfl rfl rfl (by
      dsimp only [SLBlock4Pre, c1PushBbOps, Mini4Pre, execMini4, evalImmOp4, getSReg, setSReg,
        BioRegs.get, BioRegs.set, c0']
      exact ⟨trivial, c1_local_ok 32 (by decide) (by decide), trivial,
        c1_local_ok 36 (by decide) (by decide), trivial, c1_local_ok 40 (by decide) (by decide),
        trivial, c1_local_ok 44 (by decide) (by decide), trivial,
        c1_local_ok 48 (by decide) (by decide), trivial, c1_local_ok 52 (by decide) (by decide),
        trivial, c1_local_ok 56 (by decide) (by decide), trivial,
        c1_local_ok 60 (by decide) (by decide), trivial, trivial⟩)
  dsimp only [evalSLBlock4, c1PushBbOps, execMini4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set, c0'] at hB
  rcases hB with ⟨hex, _, _, _, _⟩
  simp only [show (32 : Int64).toBitVec.setWidth 32 = 32#32 from rfl,
    show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero] at hex
  simp only [show (c1Sp + 32#32 + (4 : Int64).toBitVec.setWidth 32) = c1Sp + 32#32 + 4#32 from rfl,
    show (c1Sp + 32#32 + (8 : Int64).toBitVec.setWidth 32) = c1Sp + 32#32 + 4#32 + 4#32 by decide,
    show (c1Sp + 32#32 + (12 : Int64).toBitVec.setWidth 32) = c1Sp + 32#32 + 4#32 + 4#32 +
      4#32 by decide,
    show (c1Sp + 32#32 + (16 : Int64).toBitVec.setWidth 32) = c1Sp + 32#32 + 4#32 + 4#32 + 4#32 +
      4#32 by decide,
    show (c1Sp + 32#32 + (20 : Int64).toBitVec.setWidth 32) = c1Sp + 32#32 + 4#32 + 4#32 + 4#32 +
      4#32 + 4#32 by decide,
    show (c1Sp + 32#32 + (24 : Int64).toBitVec.setWidth 32) = c1Sp + 32#32 + 4#32 + 4#32 + 4#32 +
      4#32 + 4#32 + 4#32 by decide,
    show (c1Sp + 32#32 + (28 : Int64).toBitVec.setWidth 32) = c1Sp + 32#32 + 4#32 + 4#32 + 4#32 +
      4#32 + 4#32 + 4#32 + 4#32 by decide,
    hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7] at hex
  exact ⟨_, hex, rfl, rfl,
    show (0x0cdc#32 : BitVec 32) + 4#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 +
      2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 = 0x0d00#32 by decide, rfl⟩

private theorem c1_set_aa_sub_exec (iter : Nat) (_ : iter ≤ 254)
    (c0 : BioCoreState) (im0 : Imem)
    (hload : coreImemLoaded 1 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x0d0e#32) (hsp : c0.regs.X2 = c1Sp)
    (hbitM : im0.readWord ((c1Sp + 160#32).extractLsb' 2 10) = BitVec.ofNat 32 (iter % 32)) :
    ∃ (c1 : BioCoreState) (im1 : Imem),
      CoreIoExec 1
        ([(0x0d0e#32, .pure), (0x0d10#32, .pure), (0x0d14#32, .pure), (0x0d18#32, .pure),
          (0x0d1c#32, .evSet (c1AaDoneMask iter)),
          (0x0d1e#32, .pure), (0x0d20#32, .pure), (0x0d22#32, .pure), (0x0d24#32, .pure)] ++
         c1FeSubTr)
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im1) ∧
      coreImemLoaded 1 im1 ∧
      imemAgreeOutside im0 im1 996 1004 ∧
      readWords im1 (c1Sp + 64#32) 8 =
        pfSub8 (readWords im0 (c1Sp + 96#32) 8) (readWords im0 (c1Sp + 32#32) 8) ∧
      c1.trapped = false ∧ c1.pendingWb = none ∧
      c1.pc = 0x0d28#32 ∧ c1.regs.X2 = c1Sp := by
  rcases c0 with ⟨pc0, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  dsimp only at hnt hnp hpc hsp ⊢
  subst tr; subst pw; subst pc0; subst hsp
  let c0' : BioCoreState :=
    ⟨0x0d0e#32, ⟨x1, c1Sp, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
     gm, em, false, none⟩
  have hB := coreIoExec_of_slBlock4 1 8 0x0d0e c1SetAaPreSubOps c0' im0 []
    c1Drv_dec2.2.2.2.2.2.2.2.2.2.1 hload rfl rfl rfl (by
      dsimp only [SLBlock4Pre, c1SetAaPreSubOps, Mini4Pre, execMini4, getSReg, BioRegs.get, c0']
      exact ⟨c1_local_ok 160 (by decide) (by decide), trivial, trivial, trivial, trivial,
        trivial, trivial, trivial, trivial⟩)
  dsimp only [evalSLBlock4, c1SetAaPreSubOps, execMini4, evalBinOp4, evalImmOp4, getSReg,
    setSReg, BioRegs.get, BioRegs.set, c0'] at hB
  rcases hB with ⟨hexB, _, _, _, _⟩
  have haaMask : ((32#32 : BitVec 32) <<< ((BitVec.ofNat 32 (iter % 32) &&& 1#32).toNat %
    32)).extractLsb' 0 24 =
      c1AaDoneMask iter := by
    have hpar : (BitVec.ofNat 32 (iter % 32) &&& 1#32) =
        if iter % 2 = 0 then 0#32 else 1#32 := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
      have h1 : (iter % 32) % 2 ^ 32 = iter % 32 := Nat.mod_eq_of_lt (by omega)
      rw [h1, show (1 : Nat) % 2 ^ 32 = 1 from rfl, Nat.and_one_is_mod]
      by_cases he : iter % 2 = 0
      · simp [he, show (iter % 32) % 2 = 0 by omega]
      · simp [he, show (iter % 32) % 2 = 1 by omega]
    rw [hpar]; unfold c1AaDoneMask; split <;> decide
  simp only [show (160 : Int64).toBitVec.setWidth 32 = 160#32 from rfl, hbitM,
    show (1 : Int64).toBitVec.setWidth 32 = 1#32 from rfl,
    show (32 : Int64).toBitVec.setWidth 32 = 32#32 from rfl,
    show (64 : Int64).toBitVec.setWidth 32 = 64#32 from rfl,
    show (96 : Int64).toBitVec.setWidth 32 = 96#32 from rfl,
    BitVec.zero_add, haaMask,
    show (0x0d0e#32 : BitVec 32) + 2#32 = 0x0d10#32 by decide,
    show (0x0d10#32 : BitVec 32) + 4#32 = 0x0d14#32 by decide,
    show (0x0d14#32 : BitVec 32) + 4#32 = 0x0d18#32 by decide,
    show (0x0d18#32 : BitVec 32) + 4#32 = 0x0d1c#32 by decide,
    show (0x0d1c#32 : BitVec 32) + 2#32 = 0x0d1e#32 by decide,
    show (0x0d1e#32 : BitVec 32) + 2#32 = 0x0d20#32 by decide,
    show (0x0d20#32 : BitVec 32) + 2#32 = 0x0d22#32 by decide,
    show (0x0d22#32 : BitVec 32) + 2#32 = 0x0d24#32 by decide] at hexB
  let cM : BioCoreState :=
    ⟨0x0d24#32, ⟨x1, c1Sp, x3, x4, x5, x6, x7, x8, x9, c1Sp + 64#32, c1Sp + 96#32, c1Sp + 32#32,
      BitVec.ofNat 32 (iter % 32) &&& 1#32,
      32#32 <<< ((BitVec.ofNat 32 (iter % 32) &&& 1#32).toNat % 32), x15⟩,
     gm, em, false, none⟩
  have hJ := coreIoExec_jal4_tgt 1 0x0d24 .x1 (-3112) 4 0x0d28#32 0x00fc#32
    cM im0 c1Drv_dec2.2.2.2.2.2.2.2.2.2.2 (by decide) (by decide) hload rfl rfl rfl
  let cJ : BioCoreState := { setSReg cM .x1 0x0d28#32 with pc := 0x00fc#32 }
  rcases fe_sub_c1_exec cJ im0 hload rfl rfl rfl
    (by dsimp only [cJ, cM, setSReg, BioRegs.set]; decide)
    (by dsimp only [cJ, cM, setSReg, BioRegs.set]; decide)
    (by dsimp only [cJ, cM, setSReg, BioRegs.set]; decide)
    (by dsimp only [cJ, cM, setSReg, BioRegs.set]; decide)
    (by dsimp only [cJ, cM, setSReg, BioRegs.set]; decide)
    (by dsimp only [cJ, cM, setSReg, BioRegs.set]; decide)
    (by dsimp only [cJ, cM, setSReg, BioRegs.set]; decide)
    (Or.inr (Or.inr (by dsimp only [cJ, cM, setSReg, BioRegs.set]; decide)))
    (Or.inr (Or.inl (by dsimp only [cJ, cM, setSReg, BioRegs.set]; decide))) with
    ⟨c1, im1, heSub, hld1, hag1, hrd1, hnt1, hnp1, hpc1, _, hsp1, _⟩
  have hAll := hexB.trans (hJ.trans heSub)
  simp only [List.cons_append, List.nil_append] at hAll
  dsimp only [cJ, cM, setSReg, BioRegs.set] at hag1 hrd1 hpc1 hsp1
  refine ⟨c1, im1, hAll, hld1, ?_, hrd1, hnt1, hnp1, by rw [hpc1]; decide, hsp1⟩
  have h64 : (c1Sp + 64#32).toNat / 4 = 996 := by decide
  simpa only [h64] using hag1

private abbrev C1LadInv (n : Nat) (k' : List (BitVec 32)) (st : Ladder4State)
    (c : BioCoreState) (im : Imem) : Prop :=
  coreImemLoaded 1 im ∧
  readWords im c1Sp 8 = st.z2 ∧
  readWords im (c1Sp + 128#32) 8 = k' ∧
  (0 < n →
    im.readWord ((c1Sp + 160#32).extractLsb' 2 10) = BitVec.ofNat 32 ((n - 1) % 32) ∧
    im.readWord ((c1Sp + 164#32).extractLsb' 2 10) = scalarBitMask k' (n - 1) ∧
    im.readWord ((c1Sp + 168#32).extractLsb' 2 10) = BitVec.ofNat 32 ((n - 1) / 32) ∧
    im.readWord ((c1Sp + 172#32).extractLsb' 2 10) = drvKWord k' (n - 1) ∧
    c.regs.X6 = c1X3WaitMask (n - 1) ∧
    c.gpioMask = (st.swap ^^^ scalarBitMask k' (n - 1))) ∧
  (n = 0 → im.readWord ((c1Sp + 164#32).extractLsb' 2 10) = st.swap) ∧
  c.trapped = false ∧ c.pendingWb = none ∧
  c.pc = (if 0 < n then 0x0c84#32 else 0x0d98#32) ∧ c.regs.X2 = c1Sp

private theorem c1_round_exec (iter : Nat) (hiter : iter ≤ 254)
    (k' u' : List (BitVec 32)) (hk : k'.length = 8) (hu : u'.length = 8)
    (st : Ladder4State)
    (hx2 : st.x2.length = 8) (hz2 : st.z2.length = 8)
    (hx3 : st.x3.length = 8) (hz3 : st.z3.length = 8)
    (c0 : BioCoreState) (im0 : Imem)
    (hload : coreImemLoaded 1 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x0c84#32) (hsp : c0.regs.X2 = c1Sp)
    (hx6 : c0.regs.X6 = c1X3WaitMask iter)
    (hgm : c0.gpioMask = (st.swap ^^^ scalarBitMask k' iter))
    (hz2M : readWords im0 c1Sp 8 = st.z2)
    (hkM : readWords im0 (c1Sp + 128#32) 8 = k')
    (hbitM : im0.readWord ((c1Sp + 160#32).extractLsb' 2 10) = BitVec.ofNat 32 (iter % 32))
    (hswM : im0.readWord ((c1Sp + 164#32).extractLsb' 2 10) = scalarBitMask k' iter)
    (hwidxM : im0.readWord ((c1Sp + 168#32).extractLsb' 2 10) = BitVec.ofNat 32 (iter / 32))
    (hkwM : im0.readWord ((c1Sp + 172#32).extractLsb' 2 10) = drvKWord k' iter) :
    let rd := ladder4Round u' (scalarBitMask k' iter) st
    CoreIoExec 1 (c1RoundTr iter st rd)
      (fun c im => c = c0 ∧ im = im0) (C1LadInv iter k' rd.next) := by
  let rd := ladder4Round u' (scalarBitMask k' iter) st
  have hlens := drv_ladder4Round_lens hu (kt := scalarBitMask k' iter) hx2 hz2 hx3 hz3
  -- 1. Loop head (`0x0c84..0x0c8a`) + `cswap2x_exec 1` (`0x0c8c -> 0x0cca`)
  have hLH := coreIoExec_of_slBlock4 1 4 0x0c84 c1LoopHeadOps c0 im0 [] c1Drv_dec2.1
    hload hnt hnp hpc
    (by dsimp [SLBlock4Pre, c1LoopHeadOps, Mini4Pre]; exact ⟨trivial, trivial, trivial, trivial,
      trivial⟩)
  let cLH := (evalSLBlock4 c1LoopHeadOps c0 im0 []).1
  have hLH' : CoreIoExec 1
      [(0x0c84#32, .pure), (0x0c86#32, .fifoPush 3 rd.mask),
       (0x0c88#32, .pure), (0x0c8a#32, .pure)]
      (fun c im => c = c0 ∧ im = im0) (fun c im => c = cLH ∧ im = im0) := by
    have htr : (evalSLBlock4 c1LoopHeadOps c0 im0 []).2.2.2 =
        [(0x0c84#32, .pure), (0x0c86#32, .fifoPush 3 rd.mask),
         (0x0c88#32, .pure), (0x0c8a#32, .pure)] := by
      dsimp only [evalSLBlock4, c1LoopHeadOps, execMini4, evalBinOp4, getSReg, setSReg,
        BioRegs.get, BioRegs.set]
      rw [BitVec.zero_add, hgm]
      rfl
    have h1 := hLH.1
    change CoreIoExec 1 (evalSLBlock4 c1LoopHeadOps c0 im0 []).2.2.2 _ _ at h1
    rwa [htr] at h1
  have hcLH_x12 : cLH.regs.X12 = rd.mask := by
    dsimp only [cLH, evalSLBlock4, c1LoopHeadOps, execMini4, evalBinOp4, getSReg, setSReg,
      BioRegs.get, BioRegs.set]
    rw [hgm, BitVec.zero_add]; rfl
  rcases cswap2x_exec 1 (Or.inr (Or.inl rfl)) cLH im0 st.z3 hz3
    hLH.2.1 hLH.2.2.2.1 hLH.2.2.2.2
    (by dsimp only [cLH, evalSLBlock4, c1LoopHeadOps, execMini4]; rw [hpc]; decide)
    (by dsimp only [cLH, evalSLBlock4, c1LoopHeadOps, execMini4, evalBinOp4, getSReg, setSReg,
      BioRegs.get, BioRegs.set]; rw [BitVec.zero_add])
    (by dsimp only [cLH, evalSLBlock4, c1LoopHeadOps, execMini4, evalImmOp4, getSReg, setSReg,
      BioRegs.get, BioRegs.set]; decide)
    (by dsimp only [cLH, evalSLBlock4, c1LoopHeadOps, execMini4, setSReg,
      BioRegs.set]; rw [hsp]; decide)
    (by dsimp only [cLH, evalSLBlock4, c1LoopHeadOps, execMini4, setSReg,
      BioRegs.set]; rw [hsp]; decide)
    (by dsimp only [cLH, evalSLBlock4, c1LoopHeadOps, execMini4, setSReg,
      BioRegs.set]; rw [hsp]; decide) with
    ⟨c1, im1, heSw, hld1, hag1, hrd1, hnt1, hnp1, hpc1, _, hsp1, hx61, _, _, _, _, _⟩
  have hcLH_sp : cLH.regs.X2 = c1Sp := by
    dsimp only [cLH, evalSLBlock4, c1LoopHeadOps, execMini4, setSReg, BioRegs.set]; exact hsp
  have hcLH_x6 : cLH.regs.X6 = c1X3WaitMask iter := by
    dsimp only [cLH, evalSLBlock4, c1LoopHeadOps, execMini4, setSReg, BioRegs.set]; exact hx6
  rw [hcLH_sp, hz2M] at heSw
  rw [hcLH_sp, hcLH_x12, hz2M, drv_cswap8_eq_cswapWords rd.mask hz2 hz3] at hrd1
  rw [hcLH_sp] at hag1 hsp1
  rw [hcLH_x6] at hx61
  have hk_1 : readWords im1 (c1Sp + 128#32) 8 = k' := by
    rw [drv_readWords_eq_of_agree (by decide) (by decide) hag1 (by decide), hkM]
  have hbit_1 : im1.readWord ((c1Sp + 160#32).extractLsb' 2 10) = BitVec.ofNat 32 (iter % 32) := by
    rw [hag1 _ (by decide), hbitM]
  have hsw_1 : im1.readWord ((c1Sp + 164#32).extractLsb' 2 10) = scalarBitMask k' iter := by
    rw [hag1 _ (by decide), hswM]
  have hwidx_1 : im1.readWord ((c1Sp + 168#32).extractLsb' 2 10) = BitVec.ofNat 32 (iter / 32) := by
    rw [hag1 _ (by decide), hwidxM]
  have hkw_1 : im1.readWord ((c1Sp + 172#32).extractLsb' 2 10) = drvKWord k' iter := by
    rw [hag1 _ (by decide), hkwM]
  -- 2. Wait `ev_cswap_done` (`0x0cca..0x0cd2`)
  have hWC := coreIoExec_of_slBlock4 1 3 0x0cca c1WaitCswapOps c1 im1 [] c1Drv_dec2.2.1
    hld1 hnt1 hnp1 hpc1
    (by dsimp [SLBlock4Pre, c1WaitCswapOps, Mini4Pre]; exact ⟨trivial, trivial, trivial, trivial⟩)
  let cWC := (evalSLBlock4 c1WaitCswapOps c1 im1 []).1
  have hWC' : CoreIoExec 1 [(0x0cca#32, .pure), (0x0ccc#32, .pure), (0x0cd0#32, .pure)]
      (fun c im => c = c1 ∧ im = im1) (fun c im => c = cWC ∧ im = im1) := hWC.1
  have hcWC_em : cWC.eventMask = c1CswapWaitMask iter := by
    dsimp only [cWC, evalSLBlock4, c1WaitCswapOps, execMini4, evalBinOp4, evalImmOp4, getSReg,
      setSReg, BioRegs.get, BioRegs.set]
    rw [hx61, BitVec.zero_add, show (4 : Int64).toBitVec.toNat = 4 from rfl]
    unfold c1X3WaitMask c1CswapWaitMask; split <;> decide
  have hEW := coreIoExec_evWait4 1 0x0cd2 .x13 2 0x0cd4#32 cWC im1 c1Drv_dec2.2.2.1 (by decide)
    (by rw [hcWC_em]; unfold c1CswapWaitMask; split <;> decide)
    hWC.2.1 hWC.2.2.2.1 hWC.2.2.2.2
    (by dsimp only [cWC, evalSLBlock4, c1WaitCswapOps, execMini4]; rw [hpc1]; decide)
  rw [hcWC_em] at hEW
  have hEW' : CoreIoExec 1 [(0x0cd2#32, .evWait (c1CswapWaitMask iter))]
      (fun c im => c = cWC ∧ im = im1)
      (fun c im => ∃ v, c = { setSReg cWC .x13 v with pc := 0x0cd4#32 } ∧ im = im1) :=
    hEW.conseq (fun _ _ h => h) (fun c im ⟨⟨v, hv⟩, hi⟩ => ⟨v, hv, hi⟩)
  have hAfterWait : ∀ evVal : BitVec 32,
      let cW : BioCoreState := { setSReg cWC .x13 evVal with pc := 0x0cd4#32 }
      CoreIoExec 1
        ([(0x0cd4#32, .pure), (0x0cd8#32, .pure)] ++
         c1FeSubX17HeadTr rd.x2s rd.z2s rd.B (c1X3WaitMask iter) ++
         feSqr012Tr 1 ++ c1PushBbTr rd.BB ++
         [(0x0d00#32, .pure), (0x0d02#32, .pure)] ++
         (rd.AA.map fun w => [(0x0d04#32, .fifoPop 1 w), (0x0d06#32, .pure), (0x0d08#32, .pure),
           (0x0d0a#32, .pure), (0x0d0c#32, .pure)]).flatten ++
         [(0x0d0e#32, .pure), (0x0d10#32, .pure), (0x0d14#32, .pure), (0x0d18#32, .pure),
          (0x0d1c#32, .evSet (c1AaDoneMask iter)),
          (0x0d1e#32, .pure), (0x0d20#32, .pure), (0x0d22#32, .pure), (0x0d24#32, .pure)] ++
         c1FeSubTr ++
         [(0x0d28#32, .pure), (0x0d2a#32, .pure), (0x0d2c#32, .pure), (0x0d30#32, .pure)] ++
         c1FeMaddA24Tr ++
         [(0x0d34#32, .pure), (0x0d36#32, .pure), (0x0d38#32, .pure), (0x0d3c#32, .pure)] ++
         c1FeMulTr ++ c1ScalarShiftTr iter)
        (fun c im => c = cW ∧ im = im1)
        (fun c im =>
          coreImemLoaded 1 im ∧ readWords im c1Sp 8 = rd.next.z2 ∧
          readWords im (c1Sp + 128#32) 8 = k' ∧
          (0 < iter →
            im.readWord ((c1Sp + 160#32).extractLsb' 2 10) = BitVec.ofNat 32 ((iter - 1) % 32) ∧
            im.readWord ((c1Sp + 164#32).extractLsb' 2 10) = scalarBitMask k' (iter - 1) ∧
            im.readWord ((c1Sp + 168#32).extractLsb' 2 10) = BitVec.ofNat 32 ((iter - 1) / 32) ∧
            im.readWord ((c1Sp + 172#32).extractLsb' 2 10) = drvKWord k' (iter - 1) ∧
            c.regs.X6 = c1X3WaitMask (iter - 1) ∧
            c.gpioMask = (rd.next.swap ^^^ scalarBitMask k' (iter - 1))) ∧
          (iter = 0 → im.readWord ((c1Sp + 164#32).extractLsb' 2 10) = rd.next.swap) ∧
          c.trapped = false ∧ c.pendingWb = none ∧
          c.pc = (if 0 < iter then 0x0c84#32 else 0x0d98#32) ∧ c.regs.X2 = c1Sp) := by
    intro evVal
    let cW : BioCoreState := { setSReg cWC .x13 evVal with pc := 0x0cd4#32 }
    -- 3. `fe_sub_x17` + `fe_sqr` (`0x0cd4..0x0cd8` -> `0x0008` -> `0x0cdc`)
    have hPS := coreIoExec_of_slBlock4 1 1 0x0cd4 c1PreSubX17Ops cW im1 []
      c1Drv_dec2.2.2.2.1 hld1 hWC.2.2.2.1 hWC.2.2.2.2 rfl
      (by dsimp [SLBlock4Pre, c1PreSubX17Ops, Mini4Pre]; exact ⟨trivial, trivial⟩)
    let cPS := (evalSLBlock4 c1PreSubX17Ops cW im1 []).1
    have hPS' : CoreIoExec 1 [(0x0cd4#32, .pure)]
        (fun c im => c = cW ∧ im = im1) (fun c im => c = cPS ∧ im = im1) := hPS.1
    have hJS := coreIoExec_jal4_tgt 1 0x0cd8 .x1 (-3280) 4 0x0cdc#32 0x0008#32
      cPS im1 c1Drv_dec2.2.2.2.2.1 (by decide) (by decide) hPS.2.1 hPS.2.2.2.1 hPS.2.2.2.2
      (by dsimp only [cPS, evalSLBlock4, c1PreSubX17Ops, execMini4, cW]; decide)
    let cJS : BioCoreState := { setSReg cPS .x1 0x0cdc#32 with pc := 0x0008#32 }
    have hcJS_sp : cJS.regs.X2 = c1Sp := by
      dsimp only [cJS, cPS, evalSLBlock4, c1PreSubX17Ops, execMini4, cW, cWC, c1WaitCswapOps,
        setSReg, BioRegs.set]; exact hsp1
    have hcJS_a0 : cJS.regs.X10 = c1Sp + 32#32 := by
      dsimp only [cJS, cPS, evalSLBlock4, c1PreSubX17Ops, execMini4, cW, cWC, c1WaitCswapOps,
        evalImmOp4, getSReg, setSReg, BioRegs.get, BioRegs.set]; rw [hsp1]; rfl
    have hcJS_a2 : cJS.regs.X12 = c1Sp := by
      dsimp only [cJS, cPS, evalSLBlock4, c1PreSubX17Ops, execMini4, cW, cWC, c1WaitCswapOps,
        evalImmOp4, getSReg, setSReg, BioRegs.get, BioRegs.set]
      rw [hsp1, show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]
    have hcJS_x6 : cJS.regs.X6 = c1X3WaitMask iter := by
      dsimp only [cJS, cPS, evalSLBlock4, c1PreSubX17Ops, execMini4, cW, cWC, c1WaitCswapOps,
        setSReg, BioRegs.set]; exact hx61
    rcases fe_sub_x17_head_exec cJS im1 rd.x2s hlens.1 hld1 hPS.2.2.2.1 hPS.2.2.2.2 rfl
      (by rw [hcJS_a2]; decide) (by rw [hcJS_a2]; decide)
      (by rw [hcJS_x6]; unfold c1X3WaitMask; split <;> decide) with
      ⟨c2, heSubH, hnt2, hnp2, hpc2, hra2, hsp2, ha02, hregs2⟩
    rw [hcJS_a2, hrd1, hcJS_x6] at heSubH
    have heSubH' : CoreIoExec 1 (c1FeSubX17HeadTr rd.x2s rd.z2s rd.B (c1X3WaitMask iter))
        (fun c im => c = cJS ∧ im = im1) (fun c im => c = c2 ∧ im = im1) := heSubH
    rw [hcJS_a2, hrd1] at hregs2
    rw [hcJS_sp] at hsp2
    rw [hcJS_a0] at ha02
    rcases fe_sqr_c012_exec 1 (Or.inr (Or.inl rfl)) c2 im1 hld1 hnt2 hnp2 hpc2
      (by rw [hsp2]; decide) (by rw [hsp2]; decide) (by rw [hsp2]; decide)
      (by rw [ha02]; decide) (by rw [ha02]; decide) (by rw [ha02]; decide)
      (Or.inr (by rw [hsp2, ha02]; decide)) with
      ⟨c3, im2, heSqr, hld2, hag2, hrd2, hnt3, hnp3, hpc3, _, hsp3, _⟩
    rw [hregs2, ha02] at hrd2
    rw [hsp2, ha02] at hag2
    rw [hsp2] at hsp3
    have hpc3' : c3.pc = 0x0cdc#32 := by
      rw [hpc3, hra2]; dsimp only [cJS, setSReg, BioRegs.set]; decide
    have hag2' : imemAgreeOutside im1 im2 965 996 := by
      intro idx hidx
      have : c1Sp.toNat = 3920 := rfl
      have : (feSqrCfg012 1).2 = 60 := rfl
      have : (c1Sp + 32#32).toNat = 3952 := by decide
      apply hag2 idx <;> omega
    -- 4. Push `BB` -> FIFO 0 (`0x0cdc..0x0cfe`)
    rcases c1_push_bb_exec rd.BB hlens.2.2.2.2.2.2.2.2.2.1 c3 im2 hld2 hnt3 hnp3 hpc3' hsp3 hrd2
      with
      ⟨c4, heBB, hnt4, hnp4, hpc4, hsp4⟩
    -- 5. Pop `AA` <- FIFO 1 (`0x0d00..0x0d0c`)
    have hPA := coreIoExec_of_slBlock4 1 2 0x0d00 c1PopAaHeadOps c4 im2 []
      c1Drv_dec2.2.2.2.2.2.2.1 hld2 hnt4 hnp4 hpc4
      (by dsimp [SLBlock4Pre, c1PopAaHeadOps, Mini4Pre]; exact ⟨trivial, trivial, trivial⟩)
    let cPA := (evalSLBlock4 c1PopAaHeadOps c4 im2 []).1
    have hPA' : CoreIoExec 1 [(0x0d00#32, .pure), (0x0d02#32, .pure)]
        (fun c im => c = c4 ∧ im = im2) (fun c im => c = cPA ∧ im = im2) := hPA.1
    rcases c1_pop_aa_loop_exec 8 (Nat.le_refl 8) rd.AA hlens.2.2.2.2.2.2.2.2.1 96
      (by decide) (by decide) cPA im2 hPA.2.1 hPA.2.2.2.1 hPA.2.2.2.2
      (by dsimp only [cPA, evalSLBlock4, c1PopAaHeadOps, execMini4]; rw [hpc4]; decide)
      (by dsimp only [cPA, evalSLBlock4, c1PopAaHeadOps, execMini4, setSReg,
        BioRegs.set]; exact hsp4)
      (by dsimp only [cPA, evalSLBlock4, c1PopAaHeadOps, execMini4, evalImmOp4, getSReg, setSReg,
        BioRegs.get, BioRegs.set]; rw [hsp4]; rfl)
      (by dsimp only [cPA, evalSLBlock4, c1PopAaHeadOps, execMini4, evalImmOp4, getSReg, setSReg,
        BioRegs.get, BioRegs.set]; decide) with
      ⟨c5, im3, heAA, hld3, hag3, haa3, hnt5, hnp5, hpc5, hsp5⟩
    have hbb3 : readWords im3 (c1Sp + 32#32) 8 = rd.BB := by
      rw [drv_readWords_eq_of_agree (by decide) (by decide) hag3 (by decide)]; exact hrd2
    have hbit3 : im3.readWord ((c1Sp + 160#32).extractLsb' 2 10) = BitVec.ofNat 32 (iter % 32) := by
      rw [hag3 _ (by decide), hag2' _ (by decide), hbit_1]
    -- 6. Set `ev_aa_done` + `fe_sub` (`0x0d0e..0x0d24` -> `0x00fc` -> `0x0d28`)
    rcases c1_set_aa_sub_exec iter hiter c5 im3 hld3 hnt5 hnp5 hpc5 hsp5 hbit3 with
      ⟨c6, im4, heSub, hld4, hag4, hE4, hnt6, hnp6, hpc6, hsp6⟩
    rw [haa3, hbb3] at hE4
    have haa4 : readWords im4 (c1Sp + 96#32) 8 = rd.AA := by
      rw [drv_readWords_eq_of_agree (by decide) (by decide) hag4 (by decide), haa3]
    -- 7. `fe_madd_a24` (`0x0d28..0x0d30` -> `0x01b0` -> `0x0d34`)
    have hPMa := coreIoExec_of_slBlock4 1 3 0x0d28 c1PreMaddOps c6 im4 [] c1Drv_dec3.1
      hld4 hnt6 hnp6 hpc6
      (by dsimp [SLBlock4Pre, c1PreMaddOps, Mini4Pre]; exact ⟨trivial, trivial, trivial, trivial⟩)
    let cPMa := (evalSLBlock4 c1PreMaddOps c6 im4 []).1
    have hPMa' : CoreIoExec 1 [(0x0d28#32, .pure), (0x0d2a#32, .pure), (0x0d2c#32, .pure)]
        (fun c im => c = c6 ∧ im = im4) (fun c im => c = cPMa ∧ im = im4) := hPMa.1
    have hJMa := coreIoExec_jal4_tgt 1 0x0d30 .x1 (-2944) 4 0x0d34#32 0x01b0#32
      cPMa im4 c1Drv_dec3.2.1 (by decide) (by decide) hPMa.2.1 hPMa.2.2.2.1 hPMa.2.2.2.2
      (by dsimp only [cPMa, evalSLBlock4, c1PreMaddOps, execMini4]; rw [hpc6]; decide)
    let cJMa : BioCoreState := { setSReg cPMa .x1 0x0d34#32 with pc := 0x01b0#32 }
    have hcJMa_sp : cJMa.regs.X2 = c1Sp := by
      dsimp only [cJMa, cPMa, evalSLBlock4, c1PreMaddOps, execMini4, setSReg, BioRegs.set]
      exact hsp6
    have hcJMa_a0 : cJMa.regs.X10 = c1Sp + 32#32 := by
      dsimp only [cJMa, cPMa, evalSLBlock4, c1PreMaddOps, execMini4, evalImmOp4, getSReg, setSReg,
        BioRegs.get, BioRegs.set]; rw [hsp6]; rfl
    have hcJMa_a1 : cJMa.regs.X11 = c1Sp + 64#32 := by
      dsimp only [cJMa, cPMa, evalSLBlock4, c1PreMaddOps, execMini4, evalImmOp4, getSReg, setSReg,
        BioRegs.get, BioRegs.set]; rw [hsp6]; rfl
    have hcJMa_a2 : cJMa.regs.X12 = c1Sp + 96#32 := by
      dsimp only [cJMa, cPMa, evalSLBlock4, c1PreMaddOps, execMini4, evalImmOp4, getSReg, setSReg,
        BioRegs.get, BioRegs.set]; rw [hsp6]; rfl
    rcases fe_madd_a24_c1_exec cJMa im4 hld4 hPMa.2.2.2.1 hPMa.2.2.2.2 rfl
      (by rw [hcJMa_a0]; decide) (by rw [hcJMa_a0]; decide) (by rw [hcJMa_a0]; decide)
      (by rw [hcJMa_a1]; decide) (by rw [hcJMa_a1]; decide)
      (by rw [hcJMa_a2]; decide) (by rw [hcJMa_a2]; decide)
      (Or.inr (Or.inr (by rw [hcJMa_a0, hcJMa_a1]; decide)))
      (Or.inr (Or.inr (by rw [hcJMa_a0, hcJMa_a2]; decide))) with
      ⟨c7, im5, heMadd, hld5, hag5, hA24_5, hnt7, hnp7, hpc7, _, hsp7⟩
    rw [hcJMa_a0] at hag5
    rw [hcJMa_a0, hcJMa_a1, hcJMa_a2, hE4, haa4] at hA24_5
    rw [hcJMa_sp] at hsp7
    have hpc7' : c7.pc = 0x0d34#32 := by
      rw [hpc7]; dsimp only [cJMa, setSReg, BioRegs.set]; decide
    have hE5 : readWords im5 (c1Sp + 64#32) 8 = rd.E := by
      rw [drv_readWords_eq_of_agree (by decide) (by decide) hag5 (by decide)]; exact hE4
    -- 8. `fe_mul` (`0x0d34..0x0d3c` -> `0x0218` -> `0x0d40`)
    have hPMu := coreIoExec_of_slBlock4 1 3 0x0d34 c1PreMulOps c7 im5 [] c1Drv_dec3.2.2.1
      hld5 hnt7 hnp7 hpc7'
      (by dsimp [SLBlock4Pre, c1PreMulOps, Mini4Pre]; exact ⟨trivial, trivial, trivial, trivial⟩)
    let cPMu := (evalSLBlock4 c1PreMulOps c7 im5 []).1
    have hPMu' : CoreIoExec 1 [(0x0d34#32, .pure), (0x0d36#32, .pure), (0x0d38#32, .pure)]
        (fun c im => c = c7 ∧ im = im5) (fun c im => c = cPMu ∧ im = im5) := hPMu.1
    have hJMu := coreIoExec_jal4_tgt 1 0x0d3c .x1 (-2852) 4 0x0d40#32 0x0218#32
      cPMu im5 c1Drv_dec3.2.2.2.1 (by decide) (by decide) hPMu.2.1 hPMu.2.2.2.1 hPMu.2.2.2.2
      (by dsimp only [cPMu, evalSLBlock4, c1PreMulOps, execMini4]; rw [hpc7']; decide)
    let cJMu : BioCoreState := { setSReg cPMu .x1 0x0d40#32 with pc := 0x0218#32 }
    have hcJMu_sp : cJMu.regs.X2 = c1Sp := by
      dsimp only [cJMu, cPMu, evalSLBlock4, c1PreMulOps, execMini4, setSReg, BioRegs.set]
      exact hsp7
    have hcJMu_a0 : cJMu.regs.X10 = c1Sp := by
      dsimp only [cJMu, cPMu, evalSLBlock4, c1PreMulOps, execMini4, evalBinOp4, getSReg, setSReg,
        BioRegs.get, BioRegs.set]; rw [hsp7, BitVec.zero_add]
    have hcJMu_a1 : cJMu.regs.X11 = c1Sp + 64#32 := by
      dsimp only [cJMu, cPMu, evalSLBlock4, c1PreMulOps, execMini4, evalImmOp4, getSReg, setSReg,
        BioRegs.get, BioRegs.set]; rw [hsp7]; rfl
    have hcJMu_a2 : cJMu.regs.X12 = c1Sp + 32#32 := by
      dsimp only [cJMu, cPMu, evalSLBlock4, c1PreMulOps, execMini4, evalImmOp4, getSReg, setSReg,
        BioRegs.get, BioRegs.set]; rw [hsp7]; rfl
    rcases fe_mul_c1_exec cJMu im5 hld5 hPMu.2.2.2.1 hPMu.2.2.2.2 rfl
      (by rw [hcJMu_sp]; decide) (by rw [hcJMu_sp]; decide) (by rw [hcJMu_sp]; decide)
      (by rw [hcJMu_a0]; decide) (by rw [hcJMu_a0]; decide) (by rw [hcJMu_a0]; decide)
      (by rw [hcJMu_a1]; decide) (by rw [hcJMu_a1]; decide)
      (by rw [hcJMu_a2]; decide) (by rw [hcJMu_a2]; decide)
      (Or.inr (by rw [hcJMu_sp, hcJMu_a0]; decide))
      (Or.inr (by rw [hcJMu_sp, hcJMu_a1]; decide))
      (Or.inr (by rw [hcJMu_sp, hcJMu_a2]; decide)) with
      ⟨c8, im6, heMul, hld6, hag6, hz2_6, hnt8, hnp8, hpc8, _, hsp8⟩
    rw [hcJMu_sp, hcJMu_a0] at hag6
    rw [hcJMu_a0, hcJMu_a1, hcJMu_a2, hE5, hA24_5] at hz2_6
    rw [hcJMu_sp] at hsp8
    have hpc8' : c8.pc = 0x0d40#32 := by
      rw [hpc8]; dsimp only [cJMu, setSReg, BioRegs.set]; decide
    have hagAll : imemAgreeOutside im1 im6 965 1012 := by
      intro idx hidx
      have hspN : c1Sp.toNat = 3920 := rfl
      have h32N : (c1Sp + 32#32).toNat = 3952 := by decide
      rw [hag6 idx (by omega) (by omega), hag5 idx (by omega), hag4 idx (by omega),
        hag3 idx (by omega), hag2' idx (by omega)]
    have hk6 : readWords im6 (c1Sp + 128#32) 8 = k' := by
      rw [drv_readWords_eq_of_agree (by decide) (by decide) hagAll (by decide), hk_1]
    -- 9. Scalar shift + barrier (`0x0d40..0x0d94`)
    have hSh := c1_scalar_shift_exec iter hiter k' hk c8 im6 hld6 hnt8 hnp8 hpc8' hsp8.1 hk6
      (by rw [hagAll _ (by decide), hbit_1]) (by rw [hagAll _ (by decide), hsw_1])
      (by rw [hagAll _ (by decide), hwidx_1]) (by rw [hagAll _ (by decide), hkw_1])
    have hSh' : CoreIoExec 1 (c1ScalarShiftTr iter) (fun c im => c = c8 ∧ im = im6)
        (C1LadInv iter k' rd.next) :=
      hSh.conseq (fun _ _ h => h) fun cF imF ⟨h1, hagF, hposF, h0F, h5, h6, h7, h8⟩ =>
        ⟨h1,
         by
           rw [drv_readWords_eq_of_agree (by decide) (by decide) hagF (by decide)]
           exact hz2_6,
         by rw [drv_readWords_eq_of_agree (by decide) (by decide) hagF (by decide), hk6],
         hposF, fun hz =>
           by rw [h0F hz]; change scalarBitMask k' 0 = scalarBitMask k' iter; rw [hz],
         h5, h6, h7, h8⟩
    have hAll2 := hPS'.trans (hJS.trans (heSubH'.trans (heSqr.trans (heBB.trans (hPA'.trans
      (heAA.trans (heSub.trans (hPMa'.trans (hJMa.trans (heMadd.trans (hPMu'.trans
        (hJMu.trans (heMul.trans hSh')))))))))))))
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using hAll2
  have hTail := coreIoExec_exists_left hAfterWait
  have hFull := hLH'.trans (heSw.trans (hWC'.trans (hEW'.trans hTail)))
  simpa only [c1RoundTr, List.append_assoc, List.cons_append, List.nil_append] using hFull

public theorem c1_ladder_loop_exec (k' u' : List (BitVec 32)) (hk : k'.length = 8)
    (hu : u'.length = 8) :
    ∀ (n : Nat), n ≤ 255 →
    ∀ (st : Ladder4State),
      st.x2.length = 8 → st.z2.length = 8 → st.x3.length = 8 → st.z3.length = 8 →
      CoreIoExec 1 (c1LadderLoopTr k' u' n st)
        (fun c im =>
          coreImemLoaded 1 im ∧
          readWords im c1Sp 8 = st.z2 ∧
          readWords im (c1Sp + 128#32) 8 = k' ∧
          (0 < n →
            im.readWord ((c1Sp + 160#32).extractLsb' 2 10) = BitVec.ofNat 32 ((n - 1) % 32) ∧
            im.readWord ((c1Sp + 164#32).extractLsb' 2 10) = scalarBitMask k' (n - 1) ∧
            im.readWord ((c1Sp + 168#32).extractLsb' 2 10) = BitVec.ofNat 32 ((n - 1) / 32) ∧
            im.readWord ((c1Sp + 172#32).extractLsb' 2 10) = drvKWord k' (n - 1) ∧
            c.regs.X6 = c1X3WaitMask (n - 1) ∧
            c.gpioMask = (st.swap ^^^ scalarBitMask k' (n - 1))) ∧
          (n = 0 → im.readWord ((c1Sp + 164#32).extractLsb' 2 10) = st.swap) ∧
          c.trapped = false ∧ c.pendingWb = none ∧
          c.pc = (if 0 < n then 0x0c84#32 else 0x0d98#32) ∧ c.regs.X2 = c1Sp)
        (fun c im =>
          let stF := ladder4Loop k' u' n st
          coreImemLoaded 1 im ∧
          readWords im c1Sp 8 = stF.z2 ∧
          im.readWord ((c1Sp + 164#32).extractLsb' 2 10) = stF.swap ∧
          c.trapped = false ∧ c.pendingWb = none ∧
          c.pc = 0x0d98#32 ∧ c.regs.X2 = c1Sp) := by
  intro n
  induction n with
  | zero =>
    intro _ st _ _ _ _
    exact (CoreIoExec.nil fun _ _ h => h).conseq (fun _ _ h => h)
      (fun _ _ ⟨h1, h2, _, _, h0, h6, h7, h8, h9⟩ =>
        ⟨h1, h2, h0 rfl, h6, h7, by simpa using h8, h9⟩)
  | succ m ih =>
    intro hle st hx2 hz2 hx3 hz3
    have hl := drv_ladder4Round_lens hu (kt := scalarBitMask k' m) hx2 hz2 hx3 hz3
    have hStep := coreIoExec_of_forall (P := C1LadInv (m + 1) k' st)
      fun c0 im0 ⟨hld, hz2M, hkM, hpos, _, hnt, hnp, hpc, hsp⟩ =>
        let ⟨hbitM, hswM, hwidxM, hkwM, hx6M, hgmM⟩ := hpos (Nat.succ_pos m)
        c1_round_exec m (by omega) k' u' hk hu st hx2 hz2 hx3 hz3 c0 im0 hld hnt hnp
          (by simpa using hpc) hsp hx6M hgmM hz2M hkM hbitM hswM hwidxM hkwM
    have hRest := ih (by omega) (ladder4Round u' (scalarBitMask k' m) st).next
      hl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      hl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    exact hStep.trans hRest

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio
