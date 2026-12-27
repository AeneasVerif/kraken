/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio.DriverHelpers
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio.FusedAddSub2
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio.FusedMul
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio.FusedSqr
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio.SplitMul
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio.SafeGcdSubs3
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio.StepEngine

/-!
# Core 2 Full-Program `CoreIoExec` Driver (`X25519_4Bio.Core2Driver`)

Proves the complete instruction-by-instruction `CoreIoExec 2` trace of `x25519_4core_c2` from
any reset state (`pc = 0x0000`) through `_start`, `main` init, all 255 Montgomery ladder rounds,
final `cswap(x3, x2)`, `.Lc2_e0` load, all 20 SafeGCD rounds (`sg_limb0(g)` + `sg_update_de`),
final `d'[0..7] -> FIFO3` output, and permanent park `.Lc2_done` (`pc = 0x0ef6`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
  (readWords imemAgreeOutside imemAgreeOutside_writeWord readWords_eq_of_agreeOutside
   getSReg setSReg)

@[expose] public section

/-! ## 1. Core 2 Exact IO Trace Definitions & Secret-Independent PC Projection -/

def c2AaWaitMask (iter : Nat) : BitVec 32 := if iter % 2 = 0 then 32#32 else 64#32
def c2BarWaitMask (iter : Nat) : BitVec 32 := if iter % 2 = 0 then 2#32 else 4#32

def c2InitTr (u' : List (BitVec 32)) : List (BitVec 32 × BioIoOp) :=
  [(0x0000#32, .pure), (0x0004#32, .pure),
   (0x0d58#32, .pure), (0x0d5a#32, .pure), (0x0d5c#32, .pure)] ++
  (u'.map fun w =>
    [(0x0d5e#32, .fifoPop 2 w), (0x0d60#32, .pure), (0x0d62#32, .pure),
     (0x0d64#32, .pure), (0x0d66#32, .pure), (0x0d68#32, .pure)]).flatten ++
  [(0x0d6c#32, .pure), (0x0d70#32, .pure), (0x0d74#32, .pure), (0x0d76#32, .pure)]

def c2CswapLimbTr (pc : Nat) (a b : BitVec 32) : List (BitVec 32 × BioIoOp) :=
  [(BitVec.ofNat 32 pc, .pure), (BitVec.ofNat 32 (pc + 2), .fifoPush 0 a),
   (BitVec.ofNat 32 (pc + 4), .fifoPop 2 b), (BitVec.ofNat 32 (pc + 6), .pure),
   (BitVec.ofNat 32 (pc + 8), .pure), (BitVec.ofNat 32 (pc + 10), .pure),
   (BitVec.ofNat 32 (pc + 12), .pure)]

def c2Cswap8Tr (x3 x2 : List (BitVec 32)) : List (BitVec 32 × BioIoOp) :=
  c2CswapLimbTr 0x0d7a (x3.getD 0 0#32) (x2.getD 0 0#32) ++
  c2CswapLimbTr 0x0d88 (x3.getD 1 0#32) (x2.getD 1 0#32) ++
  c2CswapLimbTr 0x0d96 (x3.getD 2 0#32) (x2.getD 2 0#32) ++
  c2CswapLimbTr 0x0da4 (x3.getD 3 0#32) (x2.getD 3 0#32) ++
  c2CswapLimbTr 0x0db2 (x3.getD 4 0#32) (x2.getD 4 0#32) ++
  c2CswapLimbTr 0x0dc0 (x3.getD 5 0#32) (x2.getD 5 0#32) ++
  c2CswapLimbTr 0x0dce (x3.getD 6 0#32) (x2.getD 6 0#32) ++
  c2CswapLimbTr 0x0ddc (x3.getD 7 0#32) (x2.getD 7 0#32)

def c2RoundTr (iter : Nat) (st : Ladder4State) (rd : Ladder4Round) :
    List (BitVec 32 × BioIoOp) :=
  [(0x0d78#32, .fifoPop 2 rd.mask)] ++
  c2Cswap8Tr st.x3 st.x2 ++
  [(0x0dea#32, .pure), (0x0dec#32, .pure), (0x0df0#32, .pure)] ++
  c2FeSubX18BTr rd.x3s rd.z3s ++
  [(0x0df4#32, .pure), (0x0df6#32, .pure), (0x0df8#32, .pure)] ++
  c2FeMulTr rd.A ++
  [(0x0dfc#32, .pure), (0x0e00#32, .pure), (0x0e04#32, .pure),
   (0x0e06#32, .evWait (c2AaWaitMask iter)), (0x0e08#32, .pure)] ++
  c2FeAddX18HeadTr rd.DA rd.CB ++
  feSqr012Tr 2 ++
  [(0x0e0c#32, .pure), (0x0e10#32, .pure)] ++
  mul3RowsTr 0x0574 2 1 (rd.tSq.getD 2 0#32) (rd.tSq.getD 3 0#32) (rd.tSq.getD 4 0#32) rd.rMid ++
  [(0x0e14#32, .pure), (0x0e18#32, .pure), (0x0e1c#32, .pure), (0x0e20#32, .pure),
   (0x0e24#32, .pure), (0x0e28#32, .pure), (0x0e2a#32, .evWait (c2BarWaitMask iter)),
   (0x0e2c#32, .pure)]

def c2LadderLoopTr (k' u' : List (BitVec 32)) :
    Nat → Ladder4State → List (BitVec 32 × BioIoOp)
  | 0, _ => []
  | n + 1, st =>
    let rd := ladder4Round u' (scalarBitMask k' n) st
    c2RoundTr n st rd ++ c2LadderLoopTr k' u' n rd.next

def c2FinalCswapAndE0Tr (x3 x2 : List (BitVec 32)) : List (BitVec 32 × BioIoOp) :=
  [(0x0e30#32, .pure), (0x0e32#32, .pure)] ++
  (List.zipWith (fun w3 w2 =>
    [(0x0e34#32, .pure), (0x0e36#32, .fifoPush 0 w3), (0x0e38#32, .fifoPop 2 w2),
     (0x0e3a#32, .pure), (0x0e3e#32, .pure), (0x0e40#32, .pure), (0x0e42#32,
       .pure)]) x3 x2).flatten ++
  [(0x0e44#32, .pure), (0x0e48#32, .pure), (0x0e4c#32, .pure), (0x0e4e#32, .pure)] ++
  (List.replicate 8 [(0x0e50#32, .pure), (0x0e52#32, .pure), (0x0e54#32, .pure),
    (0x0e56#32, .pure), (0x0e58#32, .pure), (0x0e5a#32, .pure)]).flatten ++
  [(0x0e5c#32, .pure), (0x0e5e#32, .pure)]

def c2SgRoundTr (r : Nat) (st : Sg4State) (rd : Sg4Round) : List (BitVec 32 × BioIoOp) :=
  [(0x0e60#32, .pure), (0x0e64#32, .pure), (0x0e66#32, .evWait 256#32),
   (0x0e68#32, .evClr 256#24),
   (0x0e6a#32, .fifoPop 3 (st.f.getD 0 0#32)), (0x0e6c#32, .fifoPop 3 (st.f.getD 1 0#32)),
   (0x0e6e#32, .fifoPop 3 (st.g.getD 0 0#32)), (0x0e70#32, .fifoPop 3 (st.g.getD 1 0#32)),
   (0x0e72#32, .pure),
   (0x0e74#32, .fifoPop 2 rd.q), (0x0e76#32, .fifoPop 2 rd.rr),
   (0x0e78#32, .pure), (0x0e7c#32, .pure), (0x0e80#32, .pure), (0x0e84#32, .pure),
   (0x0e88#32, .pure), (0x0e8a#32, .pure), (0x0e8c#32, .pure), (0x0e90#32, .pure),
   (0x0e92#32, .pure), (0x0e94#32, .pure), (0x0e98#32, .pure), (0x0e9c#32, .pure),
   (0x0e9e#32, .pure), (0x0ea0#32, .pure), (0x0ea2#32, .pure),
   (0x0ea4#32, .fifoPush 3 rd.gNew0), (0x0ea6#32, .pure), (0x0ea8#32, .pure),
   (0x0eac#32, .evSet 512#24), (0x0eae#32, .pure),
   (0x0eb0#32, .fifoPop 2 rd.u), (0x0eb2#32, .fifoPop 2 rd.v),
   (0x0eb4#32, .pure), (0x0eb6#32, .pure), (0x0eb8#32, .pure), (0x0eba#32, .pure)] ++
  c2SgUpdateDeTr ++
  [(0x0ebc#32, .pure), (0x0ebe#32, .pure), (0x0ec0#32, .pure), (0x0ec2#32, .pure),
   (0x0ec4#32, .pure), (0x0ec6#32, .pure), (0x0ec8#32, .pure), (0x0eca#32, .pure),
   (0x0ecc#32, .pure), (0x0ece#32, .pure)] ++
  c2SgUpdateDeTr ++
  [(0x0ed0#32, .pure), (0x0ed2#32, .pure)] ++
  (List.replicate 8 [(0x0ed4#32, .pure), (0x0ed6#32, .pure), (0x0ed8#32, .pure),
    (0x0eda#32, .pure), (0x0edc#32, .pure)]).flatten ++
  [(0x0ee0#32, .pure), (0x0ee2#32, .pure)] ++
  (if r < 18 then [] else [(0x0ee4#32, .pure)])

def c2SgLoopTr (z2fr : List (BitVec 32)) : Nat → List (BitVec 32 × BioIoOp)
  | 0 => []
  | r + 1 =>
    let st := sg4Run z2fr r
    c2SgLoopTr z2fr r ++ c2SgRoundTr r st (sg4Step r st)

def c2SgLastTr (z2fr : List (BitVec 32)) : List (BitVec 32 × BioIoOp) :=
  let st := sg4Run z2fr 19
  let (_, u, v, _, _) := divstepsN_bv32 2 st.m (st.f.getD 0 0#32) (st.g.getD 0 0#32)
  let dFinal := sgUpdateDeBv u v st.d st.e
  [(0x0eb0#32, .fifoPop 2 u), (0x0eb2#32, .fifoPop 2 v),
   (0x0eb4#32, .pure), (0x0eb6#32, .pure), (0x0eb8#32, .pure), (0x0eba#32, .pure)] ++
  c2SgUpdateDeTr ++
  [(0x0ebc#32, .pure), (0x0ebe#32, .pure), (0x0ee6#32, .pure), (0x0ee8#32, .pure)] ++
  (dFinal.map fun w =>
    [(0x0eea#32, .pure), (0x0eec#32, .fifoPush 3 w), (0x0eee#32, .pure),
     (0x0ef0#32, .pure), (0x0ef2#32, .pure)]).flatten

def c2FullTr (k u : List (BitVec 32)) : List (BitVec 32 × BioIoOp) :=
  let k' := clampK4 k
  let u' := clearU4 u
  let st255 := ladder4After255 k' u'
  let z2fr := feFreeze8 (ladder4FinalZ2 k' u')
  c2InitTr u' ++ c2LadderLoopTr k' u' 255 (ladder4Init u') ++
  c2FinalCswapAndE0Tr st255.x3 st255.x2 ++ c2SgLoopTr z2fr 19 ++ c2SgLastTr z2fr

def c2FullPcs : List (BitVec 32) :=
  (c2FullTr (List.replicate 8 0#32) (List.replicate 8 0#32)).map Prod.fst

end

/-! ## 2. Secret-Independent PC Projection -/

private theorem map_fst_c2InitTr {u' : List (BitVec 32)} (hu : u'.length = 8) :
    (c2InitTr u').map Prod.fst = (c2InitTr (List.replicate 8 0#32)).map Prod.fst := by
  rcases u' with _ | ⟨u0, _ | ⟨u1, _ | ⟨u2, _ | ⟨u3, _ | ⟨u4, _ | ⟨u5, _ | ⟨u6, _ | ⟨u7,
    _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    (try simp at hu; done)
  rfl

private theorem map_fst_c2Cswap8Tr (x3 x2 y3 y2 : List (BitVec 32)) :
    (c2Cswap8Tr x3 x2).map Prod.fst = (c2Cswap8Tr y3 y2).map Prod.fst := rfl

private theorem map_fst_c2RoundTr (iter : Nat) {u' : List (BitVec 32)} (hu : u'.length = 8)
    {kt : BitVec 32} {st : Ladder4State}
    (hx2 : st.x2.length = 8) (hz2 : st.z2.length = 8)
    (hx3 : st.x3.length = 8) (hz3 : st.z3.length = 8) :
    (c2RoundTr iter st (ladder4Round u' kt st)).map Prod.fst =
      (c2RoundTr iter (ladder4Init (List.replicate 8 0#32))
        (ladder4Round (List.replicate 8 0#32) 0#32 (ladder4Init (List.replicate 8 0#32)))).map
        Prod.fst := by
  have hl1 := drv_ladder4Round_lens hu (kt := kt) hx2 hz2 hx3 hz3
  have hl2 := drv_ladder4Round_lens (u' := List.replicate 8 0#32) rfl (kt := 0#32)
    (st := ladder4Init (List.replicate 8 0#32)) rfl rfl rfl rfl
  simp only [c2RoundTr, List.map_append, List.map_cons, List.map_nil,
    map_fst_c2Cswap8Tr _ _ (ladder4Init (List.replicate 8 0#32)).x3
      (ladder4Init (List.replicate 8 0#32)).x2,
    c2FeSubX18BTr_pcs _ _ hl1.2.2.1 hl1.2.2.2.1,
    c2FeSubX18BTr_pcs _ _ hl2.2.2.1 hl2.2.2.2.1,
    c2FeMulTr_pcs _ hl1.2.2.2.2.1,
    c2FeMulTr_pcs _ hl2.2.2.2.2.1,
    c2FeAddX18HeadTr_pcs _ _ hl1.2.2.2.2.2.2.2.2.2.2.1 hl1.2.2.2.2.2.2.2.2.2.2.2.1,
    c2FeAddX18HeadTr_pcs _ _ hl2.2.2.2.2.2.2.2.2.2.2.1 hl2.2.2.2.2.2.2.2.2.2.2.2.1,
    mul3RowsTr_pcs _ _ _ _ _ _ _ hl1.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    mul3RowsTr_pcs _ _ _ _ _ _ _ hl2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]

private theorem map_fst_c2LadderLoopTr (n : Nat) :
    ∀ (k1 u1 k2 u2 : List (BitVec 32)), u1.length = 8 → u2.length = 8 →
    ∀ (st1 st2 : Ladder4State),
      st1.x2.length = 8 → st1.z2.length = 8 → st1.x3.length = 8 → st1.z3.length = 8 →
      st2.x2.length = 8 → st2.z2.length = 8 → st2.x3.length = 8 → st2.z3.length = 8 →
      (c2LadderLoopTr k1 u1 n st1).map Prod.fst = (c2LadderLoopTr k2 u2 n st2).map Prod.fst := by
  induction n with
  | zero => intros; rfl
  | succ m ih =>
    intro k1 u1 k2 u2 hu1 hu2 st1 st2 hx21 hz21 hx31 hz31 hx22 hz22 hx32 hz32
    have hl1 := drv_ladder4Round_lens hu1 (kt := scalarBitMask k1 m) hx21 hz21 hx31 hz31
    have hl2 := drv_ladder4Round_lens hu2 (kt := scalarBitMask k2 m) hx22 hz22 hx32 hz32
    simp only [c2LadderLoopTr, List.map_append]
    rw [map_fst_c2RoundTr m hu1 hx21 hz21 hx31 hz31,
      ← map_fst_c2RoundTr m hu2 hx22 hz22 hx32 hz32,
      ih k1 u1 k2 u2 hu1 hu2 _ _
        hl1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hl1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        hl1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hl1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
        hl2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hl2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        hl2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hl2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]

private theorem map_fst_c2FinalCswapAndE0Tr {x3 x2 : List (BitVec 32)}
    (h3 : x3.length = 8) (h2 : x2.length = 8) :
    (c2FinalCswapAndE0Tr x3 x2).map Prod.fst =
      (c2FinalCswapAndE0Tr (List.replicate 8 0#32) (List.replicate 8 0#32)).map Prod.fst := by
  rcases x3 with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7,
    _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    (try simp at h3; done)
  rcases x2 with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7,
    _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    (try simp at h2; done)
  rfl

private theorem map_fst_c2SgRoundTr (r : Nat) (st1 st2 : Sg4State) (rd1 rd2 : Sg4Round) :
    (c2SgRoundTr r st1 rd1).map Prod.fst = (c2SgRoundTr r st2 rd2).map Prod.fst := by
  unfold c2SgRoundTr; split <;> rfl

private theorem map_fst_c2SgLoopTr (n : Nat) (z1 z2 : List (BitVec 32)) :
    (c2SgLoopTr z1 n).map Prod.fst = (c2SgLoopTr z2 n).map Prod.fst := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [c2SgLoopTr, List.map_append, ih,
      map_fst_c2SgRoundTr k _ (sg4Run z2 k) _ (sg4Step k (sg4Run z2 k))]

private theorem map_fst_c2SgLastTr_aux (st1 st2 : Sg4State)
    (hd1 : st1.d.length = 8) (he1 : st1.e.length = 8)
    (hd2 : st2.d.length = 8) (he2 : st2.e.length = 8) :
    let (_, u1, v1, _, _) := divstepsN_bv32 2 st1.m (st1.f.getD 0 0#32) (st1.g.getD 0 0#32)
    let (_, u2, v2, _, _) := divstepsN_bv32 2 st2.m (st2.f.getD 0 0#32) (st2.g.getD 0 0#32)
    let d1 := sgUpdateDeBv u1 v1 st1.d st1.e
    let d2 := sgUpdateDeBv u2 v2 st2.d st2.e
    (([(0x0eb0#32, .fifoPop 2 u1), (0x0eb2#32, .fifoPop 2 v1),
      (0x0eb4#32, .pure), (0x0eb6#32, .pure), (0x0eb8#32, .pure), (0x0eba#32, .pure)] ++
     c2SgUpdateDeTr ++
     [(0x0ebc#32, .pure), (0x0ebe#32, .pure), (0x0ee6#32, .pure), (0x0ee8#32, .pure)] ++
     (d1.map fun w =>
       [(0x0eea#32, .pure), (0x0eec#32, .fifoPush 3 w), (0x0eee#32, .pure),
        (0x0ef0#32, .pure), (0x0ef2#32,
          .pure)]).flatten) : List (BitVec 32 × BioIoOp)).map Prod.fst =
    (([(0x0eb0#32, .fifoPop 2 u2), (0x0eb2#32, .fifoPop 2 v2),
      (0x0eb4#32, .pure), (0x0eb6#32, .pure), (0x0eb8#32, .pure), (0x0eba#32, .pure)] ++
     c2SgUpdateDeTr ++
     [(0x0ebc#32, .pure), (0x0ebe#32, .pure), (0x0ee6#32, .pure), (0x0ee8#32, .pure)] ++
     (d2.map fun w =>
       [(0x0eea#32, .pure), (0x0eec#32, .fifoPush 3 w), (0x0eee#32, .pure),
        (0x0ef0#32, .pure), (0x0ef2#32,
          .pure)]).flatten) : List (BitVec 32 × BioIoOp)).map Prod.fst := by
  dsimp only
  have hl1 := drv_sgUpdateDeBv_len
    (divstepsN_bv32 2 st1.m (st1.f.getD 0 0#32) (st1.g.getD 0 0#32)).2.1
    (divstepsN_bv32 2 st1.m (st1.f.getD 0 0#32) (st1.g.getD 0 0#32)).2.2.1 st1.d st1.e hd1 he1
  have hl2 := drv_sgUpdateDeBv_len
    (divstepsN_bv32 2 st2.m (st2.f.getD 0 0#32) (st2.g.getD 0 0#32)).2.1
    (divstepsN_bv32 2 st2.m (st2.f.getD 0 0#32) (st2.g.getD 0 0#32)).2.2.1 st2.d st2.e hd2 he2
  generalize sgUpdateDeBv _ _ st1.d st1.e = d1 at hl1 ⊢
  generalize sgUpdateDeBv _ _ st2.d st2.e = d2 at hl2 ⊢
  rcases d1 with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7,
    _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    (try simp at hl1; done)
  rcases d2 with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7,
    _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    (try simp at hl2; done)
  simp only [List.map_append, List.map, List.flatten, List.append_eq]

private theorem map_fst_c2SgLastTr {z1 z2 : List (BitVec 32)}
    (h1 : z1.length = 8) (h2 : z2.length = 8) :
    (c2SgLastTr z1).map Prod.fst = (c2SgLastTr z2).map Prod.fst := by
  have h19_1 := drv_sg4Run_lens h1 19 (Nat.le_refl 19)
  have h19_2 := drv_sg4Run_lens h2 19 (Nat.le_refl 19)
  exact map_fst_c2SgLastTr_aux (sg4Run z1 19) (sg4Run z2 19)
    h19_1.2.2.1 h19_1.2.2.2 h19_2.2.2.1 h19_2.2.2.2

public section

theorem c2FullTr_pcs (k u : List (BitVec 32)) (hu : u.length = 8) :
    (c2FullTr k u).map Prod.fst = c2FullPcs := by
  have hu' := drv_clearU4_len hu
  have hu0 : (clearU4 (List.replicate 8 0#32)).length = 8 := rfl
  have hl1 := drv_ladder4Loop_lens 255 (k' := clampK4 k) hu' (st := ladder4Init (clearU4 u))
    rfl rfl hu' rfl
  have hl0 := drv_ladder4Loop_lens 255 (k' := clampK4 (List.replicate 8 0#32)) hu0
    (st := ladder4Init (clearU4 (List.replicate 8 0#32))) rfl rfl hu0 rfl
  have hz1 : (feFreeze8 (ladder4FinalZ2 (clampK4 k) (clearU4 u))).length = 8 :=
    (feFreeze8_exact (by
      unfold ladder4FinalZ2 ladder4After255
      rw [cswapWords_length _ _ _ (hl1.2.1.trans hl1.2.2.2.symm), hl1.2.1])).1
  have hz0 : (feFreeze8 (ladder4FinalZ2 (clampK4 (List.replicate 8 0#32))
      (clearU4 (List.replicate 8 0#32)))).length = 8 :=
    (feFreeze8_exact (by
      unfold ladder4FinalZ2 ladder4After255
      rw [cswapWords_length _ _ _ (hl0.2.1.trans hl0.2.2.2.symm), hl0.2.1])).1
  simp only [c2FullPcs, c2FullTr, ladder4After255, List.map_append]
  rw [map_fst_c2InitTr hu', ← map_fst_c2InitTr hu0,
    map_fst_c2LadderLoopTr 255 (clampK4 k) (clearU4 u)
      (clampK4 (List.replicate 8 0#32)) (clearU4 (List.replicate 8 0#32)) hu' hu0
      (ladder4Init (clearU4 u)) (ladder4Init (clearU4 (List.replicate 8 0#32)))
      rfl rfl hu' rfl rfl rfl hu0 rfl,
    map_fst_c2FinalCswapAndE0Tr hl1.2.2.1 hl1.1,
    ← map_fst_c2FinalCswapAndE0Tr hl0.2.2.1 hl0.1,
    map_fst_c2SgLoopTr 19,
    map_fst_c2SgLastTr hz1 hz0]

end

/-! ## 3. Core 2 Static Decode Certificates -/

private noncomputable def c2StartOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0000, .imm .lui .x2 .x0 1, 4)]

private noncomputable def c2InitHeadOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0d58, .imm .addi .x2 .x2 (-144), 2), (0x0d5a, .bin .add .x10 .x0 .x2, 2),
   (0x0d5c, .imm .addi .x6 .x0 8, 2)]

private noncomputable def c2InitBodyOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0d5e, .fifoPop .x14 2, 2), (0x0d60, .sw .x14 .x10 64, 2),
   (0x0d62, .sw .x14 .x10 0, 2), (0x0d64, .imm .addi .x10 .x10 4, 2),
   (0x0d66, .imm .addi .x6 .x6 (-1), 2)]

private noncomputable def c2InitTailOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0d6c, .imm .lui .x10 .x0 32, 4), (0x0d70, .imm .addi .x10 .x10 (-854), 4),
   (0x0d74, .sw .x10 .x2 128, 2), (0x0d76, .nop, 2)]

private noncomputable def c2PopMaskOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0d78, .fifoPop .x12 2, 2)]

private noncomputable def c2CswapLimbOps (pc : Nat) (ofs : Int64) : List (Nat × MiniOp4 × Nat) :=
  [(pc, .lw .x13 .x2 ofs, 2), (pc + 2, .fifoPush 0 .x13, 2),
   (pc + 4, .fifoPop .x14 2, 2), (pc + 6, .bin .xor .x14 .x14 .x13, 2),
   (pc + 8, .bin .and .x14 .x14 .x12, 2), (pc + 10, .bin .xor .x13 .x13 .x14, 2),
   (pc + 12, .sw .x13 .x2 ofs, 2)]

private noncomputable def c2PreSubOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0dea, .imm .addi .x10 .x2 32, 2), (0x0dec, .imm .addi .x11 .x2 0, 4)]

private noncomputable def c2PreMulOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0df4, .imm .addi .x10 .x2 32, 2), (0x0df6, .imm .addi .x12 .x2 32, 2)]

private noncomputable def c2WaitAaOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0dfc, .lw .x13 .x2 128, 4), (0x0e00, .imm .andi .x14 .x13 96, 4),
   (0x0e04, .bin .add .x27 .x0 .x14, 2)]

private noncomputable def c2Pre3RowsOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0e0c, .imm .addi .x11 .x2 64, 4)]

private noncomputable def c2BarPrepOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0e14, .lw .x10 .x2 128, 4), (0x0e18, .imm .andi .x12 .x10 6, 4),
   (0x0e1c, .imm .xori .x13 .x10 510, 4), (0x0e20, .imm .addi .x27 .x12 0, 4),
   (0x0e24, .imm .addi .x10 .x13 (-512), 4), (0x0e28, .sw .x10 .x2 128, 2)]

private noncomputable def c2FinSwHeadOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0e30, .bin .add .x10 .x0 .x2, 2), (0x0e32, .imm .addi .x11 .x0 8, 2)]

private noncomputable def c2FinSwBodyOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0e34, .lw .x14 .x10 0, 2), (0x0e36, .fifoPush 0 .x14, 2),
   (0x0e38, .fifoPop .x14 2, 2), (0x0e3a, .sw .x0 .x10 0, 4),
   (0x0e3e, .imm .addi .x10 .x10 4, 2), (0x0e40, .imm .addi .x11 .x11 (-1), 2)]

private noncomputable def c2E0HeadOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0e44, .imm .auipc .x10 .x0 0, 4), (0x0e48, .imm .addi .x10 .x10 184, 4),
   (0x0e4c, .imm .addi .x11 .x2 32, 2), (0x0e4e, .imm .addi .x12 .x0 8, 2)]

private noncomputable def c2E0BodyOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0e50, .lw .x14 .x10 0, 2), (0x0e52, .sw .x14 .x11 0, 2),
   (0x0e54, .imm .addi .x10 .x10 4, 2), (0x0e56, .imm .addi .x11 .x11 4, 2),
   (0x0e58, .imm .addi .x12 .x12 (-1), 2)]

private noncomputable def c2SgInitRemOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0e5c, .imm .addi .x13 .x0 19, 2), (0x0e5e, .sw .x13 .x2 64, 2)]

private theorem c2Drv_dec1 :
    decodeSLBlock4 2 0x0000 1 = some c2StartOps ∧
    checkJal4At 2 0x0004 .x0 0x0d54 4 = true ∧
    decodeSLBlock4 2 0x0d58 3 = some c2InitHeadOps ∧
    decodeSLBlock4 2 0x0d5e 5 = some c2InitBodyOps ∧
    checkBranch4At 2 0x0d68 1 .x6 .x0 (-10) 4 = true ∧
    decodeSLBlock4 2 0x0d6c 4 = some c2InitTailOps ∧
    decodeSLBlock4 2 0x0d78 1 = some c2PopMaskOps := by decide

private theorem c2Drv_dec_cswap :
    decodeSLBlock4 2 0x0d7a 7 = some (c2CswapLimbOps 0x0d7a 0) ∧
    decodeSLBlock4 2 0x0d88 7 = some (c2CswapLimbOps 0x0d88 4) ∧
    decodeSLBlock4 2 0x0d96 7 = some (c2CswapLimbOps 0x0d96 8) ∧
    decodeSLBlock4 2 0x0da4 7 = some (c2CswapLimbOps 0x0da4 12) ∧
    decodeSLBlock4 2 0x0db2 7 = some (c2CswapLimbOps 0x0db2 16) ∧
    decodeSLBlock4 2 0x0dc0 7 = some (c2CswapLimbOps 0x0dc0 20) ∧
    decodeSLBlock4 2 0x0dce 7 = some (c2CswapLimbOps 0x0dce 24) ∧
    decodeSLBlock4 2 0x0ddc 7 = some (c2CswapLimbOps 0x0ddc 28) :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

private theorem c2Drv_dec2 :
    decodeSLBlock4 2 0x0dea 2 = some c2PreSubOps ∧
    checkJal4At 2 0x0df0 .x1 (-3360) 4 = true ∧
    decodeSLBlock4 2 0x0df4 2 = some c2PreMulOps ∧
    checkJal4At 2 0x0df8 .x1 (-3152) 4 = true ∧
    decodeSLBlock4 2 0x0dfc 3 = some c2WaitAaOps ∧
    checkEvWait4At 2 0x0e06 .x13 2 = true ∧
    checkJal4At 2 0x0e08 .x1 (-3584) 4 = true ∧
    decodeSLBlock4 2 0x0e0c 1 = some c2Pre3RowsOps ∧
    checkJal4At 2 0x0e10 .x1 (-2204) 4 = true ∧
    decodeSLBlock4 2 0x0e14 6 = some c2BarPrepOps ∧
    checkEvWait4At 2 0x0e2a .x11 2 = true ∧
    checkBranch4At 2 0x0e2c 3 .x10 .x0 (-180) 4 = true :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide,
   by decide, by decide, by decide, by decide, by decide, by decide⟩

private theorem c2Drv_dec3 :
    decodeSLBlock4 2 0x0e30 2 = some c2FinSwHeadOps ∧
    decodeSLBlock4 2 0x0e34 6 = some c2FinSwBodyOps ∧
    checkBranch4At 2 0x0e42 1 .x11 .x0 (-14) 2 = true ∧
    decodeSLBlock4 2 0x0e44 4 = some c2E0HeadOps ∧
    decodeSLBlock4 2 0x0e50 5 = some c2E0BodyOps ∧
    checkBranch4At 2 0x0e5a 1 .x12 .x0 (-10) 2 = true ∧
    decodeSLBlock4 2 0x0e5c 2 = some c2SgInitRemOps :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-! ## 4. Core 2 Stack, `.Lc2_e0`, Init & Ladder Phase Proofs -/

@[expose] public def c2Sp : BitVec 32 := 0x0f70#32

public theorem c2_stack_ok (ofs : Nat) (h : ofs ≤ 140) (ha : ofs % 4 = 0) :
    isCoreStackAddr 2 (c2Sp + BitVec.ofNat 32 ofs) := by
  have ht : (c2Sp + BitVec.ofNat 32 ofs).toNat = 3952 + ofs := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have hsp : (c2Sp : BitVec 32).toNat = 3952 := rfl
    have hmod : ofs % 2 ^ 32 = ofs := Nat.mod_eq_of_lt (by omega)
    rw [hsp, hmod]
    exact Nat.mod_eq_of_lt (by omega)
  have hcb : coreStackBase 2 = 0x0f38 := rfl
  exact ⟨by rw [hcb]; omega, by omega, by omega⟩

public theorem c2_local_ok (ofs : Nat) (h : ofs ≤ 140) (ha : ofs % 4 = 0) :
    isLocalWordAddr (c2Sp + BitVec.ofNat 32 ofs) :=
  let ⟨_, h1, h2⟩ := c2_stack_ok ofs h ha; ⟨h1, h2⟩

private theorem c2_bv32_eq_of_hws (w : BitVec 32) (lo hi : BitVec 16)
    (hlo : w.extractLsb' 0 16 = lo) (hhi : w.extractLsb' 16 16 = hi) :
    w = hi ++ lo := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hlt
  rw [BitVec.getLsbD_append]
  by_cases h16 : i < 16
  · simp only [h16, ↓reduceIte, ← hlo, BitVec.getLsbD_extractLsb', decide_true,
      Bool.true_and, Nat.zero_add]
  · simp only [h16, ↓reduceIte, ← hhi, BitVec.getLsbD_extractLsb',
      show i - 16 < 16 by omega, decide_true, Bool.true_and, show 16 + (i - 16) = i by omega]

private theorem c2_e0_words_loaded {im : Imem} (hload : coreImemLoaded 2 im) :
    readWords im 0x0efc#32 8 = e0Words := by
  have hw : ∀ (k : Nat) (hk : 2 * (959 + k) + 1 < coreHwLen 2),
      im.readWord (BitVec.ofNat 10 (959 + k)) =
        coreHwAt 2 (2 * (959 + k) + 1) ++ coreHwAt 2 (2 * (959 + k)) := by
    intro k hk
    have h0 := hload (2 * (959 + k)) (by omega)
    have h1 := hload (2 * (959 + k) + 1) hk
    simp only [show (2 * (959 + k)) % 2 = 0 by omega, show (2 * (959 + k) + 1) % 2 = 1 by omega,
      show (2 * (959 + k)) / 2 = 959 + k by omega,
      show (2 * (959 + k) + 1) / 2 = 959 + k by omega,
      show (0 : Nat) ≠ 1 by decide, ↓reduceIte] at h0 h1
    exact c2_bv32_eq_of_hws _ _ _ h0 h1
  simp only [readWords, e0Words, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show ((0x0efc#32 : BitVec 32).extractLsb' 2 10) = BitVec.ofNat 10 (959 + 0) by decide,
      hw 0 (by decide)]
    decide
  · rw [show (((0x0efc#32 : BitVec 32) + 4#32).extractLsb' 2 10) = BitVec.ofNat 10 (959 +
      1) by decide,
      hw 1 (by decide)]
    decide
  · rw [show (((0x0efc#32 : BitVec 32) + 4#32 + 4#32).extractLsb' 2 10) =
      BitVec.ofNat 10 (959 + 2) by decide, hw 2 (by decide)]
    decide
  · rw [show (((0x0efc#32 : BitVec 32) + 4#32 + 4#32 + 4#32).extractLsb' 2 10) =
      BitVec.ofNat 10 (959 + 3) by decide, hw 3 (by decide)]
    decide
  · rw [show (((0x0efc#32 : BitVec 32) + 4#32 + 4#32 + 4#32 + 4#32).extractLsb' 2 10) =
      BitVec.ofNat 10 (959 + 4) by decide, hw 4 (by decide)]
    decide
  · rw [show (((0x0efc#32 : BitVec 32) + 4#32 + 4#32 + 4#32 + 4#32 + 4#32).extractLsb' 2 10) =
      BitVec.ofNat 10 (959 + 5) by decide, hw 5 (by decide)]
    decide
  · rw [show (((0x0efc#32 : BitVec 32) + 4#32 + 4#32 + 4#32 + 4#32 + 4#32 +
      4#32).extractLsb' 2 10) =
      BitVec.ofNat 10 (959 + 6) by decide, hw 6 (by decide)]
    decide
  · rw [show (((0x0efc#32 : BitVec 32) + 4#32 + 4#32 + 4#32 + 4#32 + 4#32 + 4#32 +
      4#32).extractLsb' 2 10) =
      BitVec.ofNat 10 (959 + 7) by decide, hw 7 (by decide)]
    decide

public theorem c2_bne_dec8 (k : Nat) (hk : k < 8) :
    (BitVec.ofNat 32 (8 - (k + 1)) != 0#32) = decide (k < 7) := by
  by_cases h7 : k < 7
  · simp only [h7, decide_true, bne_iff_ne, ne_eq]
    intro heq
    have ht := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_ofNat] at ht
    omega
  · have hk7 : 8 - (k + 1) = 0 := by omega
    simp [h7, hk7]

public theorem c2_dec8 (k : Nat) (hk : k < 8) :
    BitVec.ofNat 32 (8 - k) + (-1 : Int64).toBitVec.setWidth 32 =
      BitVec.ofNat 32 (8 - (k + 1)) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    show ((-1 : Int64).toBitVec.setWidth 32).toNat = 2 ^ 32 - 1 by decide]
  omega

public theorem c2_ofs_add (b k : Nat) (_hb : b + 4 * (k + 1) < 2 ^ 32) :
    c2Sp + BitVec.ofNat 32 (b + 4 * k) + (4 : Int64).toBitVec.setWidth 32 =
      c2Sp + BitVec.ofNat 32 (b + 4 * (k + 1)) := by
  rw [BitVec.add_assoc]; apply congrArg (c2Sp + ·); apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add]; omega

public theorem c2_ofs_add0 (a : BitVec 32) :
    a + (0 : Int64).toBitVec.setWidth 32 = a := by
  rw [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]

public theorem c2_idx_ne (b lo hi : Nat) (hlo : lo = 988 + b / 4) (hhi : hi = lo + 8)
    (hb : b % 4 = 0) (hb2 : b ≤ 112) (idx : BitVec 10) (hidx : idx.toNat < lo ∨ hi ≤ idx.toNat)
    (k : Nat) (hk : k < 8) :
    idx ≠ (c2Sp + BitVec.ofNat 32 (b + 4 * k)).extractLsb' 2 10 := by
  intro heq
  have ht := congrArg BitVec.toNat heq
  have h1 : (c2Sp + BitVec.ofNat 32 (b + 4 * k)).toNat = 3952 + (b + 4 * k) := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have : (c2Sp : BitVec 32).toNat = 3952 := rfl
    have : (b + 4 * k) % 2 ^ 32 = b + 4 * k := Nat.mod_eq_of_lt (by omega)
    omega
  simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, h1,
    show 2 ^ 2 = 4 from rfl, show 2 ^ 10 = 1024 from rfl] at ht
  omega

public theorem c2_init_exec (u' : List (BitVec 32)) (hu : u'.length = 8)
    (c0 : BioCoreState) (im0 : Imem)
    (hload : coreImemLoaded 2 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x0000#32) :
    ∃ (c1 : BioCoreState) (im1 : Imem),
      CoreIoExec 2 (c2InitTr u')
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im1) ∧
      coreImemLoaded 2 im1 ∧
      readWords im1 c2Sp 8 = (ladder4Init u').x3 ∧
      readWords im1 (c2Sp + 64#32) 8 = u' ∧
      im1.readWord ((c2Sp + 128#32).extractLsb' 2 10) = drvPackedWord 254 ∧
      c1.trapped = false ∧ c1.pendingWb = none ∧
      c1.pc = 0x0d78#32 ∧ c1.regs.X2 = c2Sp := by
  rcases u' with _ | ⟨u0, _ | ⟨u1, _ | ⟨u2, _ | ⟨u3, _ | ⟨u4, _ | ⟨u5, _ | ⟨u6, _ | ⟨u7,
    _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    (try simp at hu; done)
  rcases c0 with ⟨pc0, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm0, em0, tr0, pw0⟩
  dsimp only at hnt hnp hpc ⊢
  subst tr0; subst pw0; subst pc0
  let c0' : BioCoreState :=
    ⟨0x0000#32, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
     gm0, em0, false, none⟩
  have hS := coreIoExec_of_slBlock4 2 1 0x0000 c2StartOps c0' im0 [] c2Drv_dec1.1
    hload rfl rfl rfl (by dsimp [SLBlock4Pre, c2StartOps, Mini4Pre]; exact ⟨trivial, trivial⟩)
  let cS := (evalSLBlock4 c2StartOps c0' im0 []).1
  have hpcS : cS.pc = 0x0004#32 := by
    dsimp only [cS, evalSLBlock4, c2StartOps, execMini4, c0']; decide
  have hJ := coreIoExec_jal4_tgt 2 0x0004 .x0 0x0d54 4 0x0008#32 0x0d58#32
    cS im0 c2Drv_dec1.2.1 (by decide) (by decide) hS.2.1 hS.2.2.2.1 hS.2.2.2.2 hpcS
  let cMain : BioCoreState := { setSReg cS .x0 0x0008#32 with pc := 0x0d58#32 }
  have hH := coreIoExec_of_slBlock4 2 3 0x0d58 c2InitHeadOps cMain im0 [] c2Drv_dec1.2.2.1
    hS.2.1 hS.2.2.2.1 hS.2.2.2.2 rfl
    (by dsimp [SLBlock4Pre, c2InitHeadOps, Mini4Pre]; exact ⟨trivial, trivial, trivial, trivial⟩)
  let cH := (evalSLBlock4 c2InitHeadOps cMain im0 []).1
  have hstep : ∀ (k : Nat) (hk : k < 8) (v : BitVec 32) (cA : BioCoreState) (imA : Imem),
      coreImemLoaded 2 imA → cA.trapped = false → cA.pendingWb = none →
      cA.pc = 0x0d5e#32 → cA.regs.X2 = c2Sp →
      cA.regs.X10 = c2Sp + BitVec.ofNat 32 (4 * k) → cA.regs.X6 = BitVec.ofNat 32 (8 - k) →
      ∃ (cB : BioCoreState) (imB : Imem),
        CoreIoExec 2
          [(0x0d5e#32, .fifoPop 2 v), (0x0d60#32, .pure), (0x0d62#32, .pure),
           (0x0d64#32, .pure), (0x0d66#32, .pure), (0x0d68#32, .pure)]
          (fun c im => c = cA ∧ im = imA) (fun c im => c = cB ∧ im = imB) ∧
        coreImemLoaded 2 imB ∧
        imB.readWord ((c2Sp + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10) = v ∧
        imB.readWord ((c2Sp + BitVec.ofNat 32 (64 + 4 * k)).extractLsb' 2 10) = v ∧
        (∀ idx : BitVec 10,
          idx ≠ (c2Sp + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10 →
          idx ≠ (c2Sp + BitVec.ofNat 32 (64 + 4 * k)).extractLsb' 2 10 →
          imB.readWord idx = imA.readWord idx) ∧
        cB.trapped = false ∧ cB.pendingWb = none ∧
        cB.pc = (if k < 7 then 0x0d5e#32 else 0x0d6c#32) ∧
        cB.regs.X2 = c2Sp ∧
        cB.regs.X10 = c2Sp + BitVec.ofNat 32 (4 * (k + 1)) ∧
        cB.regs.X6 = BitVec.ofNat 32 (8 - (k + 1)) := by
    intro k hk v cA imA hldA hntA hnpA hpcA hspA hx10A hx6A
    rcases cA with ⟨pc', ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
      gm, em, tr, pw⟩
    dsimp only at hntA hnpA hpcA hspA hx10A hx6A ⊢
    subst tr
    subst pw
    subst pc'
    subst hspA
    subst hx10A
    subst hx6A
    let cA' : BioCoreState :=
      ⟨0x0d5e#32, ⟨x1, c2Sp, x3, x4, x5, BitVec.ofNat 32 (8 - k), x7, x8, x9,
        c2Sp + BitVec.ofNat 32 (4 * k), x11, x12, x13, x14, x15⟩, gm, em, false, none⟩
    have h64 : c2Sp + BitVec.ofNat 32 (4 * k) + (64 : Int64).toBitVec.setWidth 32 =
        c2Sp + BitVec.ofNat 32 (64 + 4 * k) := by
      rw [BitVec.add_assoc]
      apply congrArg (c2Sp + ·)
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_add]
      omega
    have h0 : c2Sp + BitVec.ofNat 32 (4 * k) + (0 : Int64).toBitVec.setWidth 32 =
        c2Sp + BitVec.ofNat 32 (4 * k) := by
      rw [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]
    have hB := coreIoExec_of_slBlock4 2 5 0x0d5e c2InitBodyOps cA' imA [v] c2Drv_dec1.2.2.2.1
      hldA rfl rfl rfl (by
        dsimp only [SLBlock4Pre, c2InitBodyOps, Mini4Pre, execMini4, getSReg, setSReg, BioRegs.get,
          BioRegs.set, cA']
        refine ⟨List.cons_ne_nil _ _, ?_, ?_, trivial, trivial, trivial⟩
        · rw [h64]
          exact c2_stack_ok (64 + 4 * k) (by omega) (by omega)
        · rw [h0]
          exact c2_stack_ok (4 * k) (by omega) (by omega))
    dsimp only [evalSLBlock4, c2InitBodyOps, execMini4, evalImmOp4, getSReg, setSReg,
      BioRegs.get, BioRegs.set, cA'] at hB
    have hx6' : BitVec.ofNat 32 (8 - k) + (-1 : Int64).toBitVec.setWidth 32 =
        BitVec.ofNat 32 (8 - (k + 1)) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      have : ((-1 : Int64).toBitVec.setWidth 32).toNat = 2 ^ 32 - 1 := by decide
      rw [this]
      omega
    have hx10' := c2_ofs_add 0 k (by omega)
    simp only [Nat.zero_add] at hx10'
    rcases hB with ⟨hexB, hldB, _, _, _⟩
    simp only [List.headD_cons, h64, h0, hx10', c2_dec8 k hk,
      show (0x0d5e#32 : BitVec 32) + 2#32 = 0x0d60#32 by decide,
      show (0x0d60#32 : BitVec 32) + 2#32 = 0x0d62#32 by decide,
      show (0x0d62#32 : BitVec 32) + 2#32 = 0x0d64#32 by decide,
      show (0x0d64#32 : BitVec 32) + 2#32 = 0x0d66#32 by decide,
      show (0x0d66#32 : BitVec 32) + 2#32 = 0x0d68#32 by decide] at hexB hldB
    let imM := (imA.writeWord ((c2Sp + BitVec.ofNat 32 (64 + 4 * k)).extractLsb' 2 10) v).writeWord
      ((c2Sp + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10) v
    let cM : BioCoreState :=
      ⟨0x0d68#32, ⟨x1, c2Sp, x3, x4, x5, BitVec.ofNat 32 (8 - (k + 1)), x7, x8, x9,
        c2Sp + BitVec.ofNat 32 (4 * (k + 1)), x11, x12, x13, v, x15⟩, gm, em, false, none⟩
    have hBr := coreIoExec_branch4_tgt 2 0x0d68 1 .x6 .x0 (-10) 4 0x0d5e#32 0x0d6c#32
      cM imM c2Drv_dec1.2.2.2.2.1 (by decide) (by decide) hldB rfl rfl rfl
    have hcond : (getSReg cM .x6 != getSReg cM .x0) = decide (k < 7) := c2_bne_dec8 k hk
    have hBr' : CoreIoExec 2 [(0x0d68#32, .pure)] (fun c im => c = cM ∧ im = imM)
        (fun c im => c = { cM with pc := if decide (k < 7) then 0x0d5e#32 else 0x0d6c#32 } ∧
          im = imM) :=
      hBr.conseq (fun _ _ h => h) (fun c im ⟨hc, hi⟩ => ⟨by simpa only [hcond] using hc, hi⟩)
    have hc := hexB.trans hBr'
    simp only [List.cons_append, List.nil_append] at hc
    have hneq_k : ((c2Sp + BitVec.ofNat 32 (64 + 4 * k)).extractLsb' 2 10) ≠
        ((c2Sp + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10) := by
      have hne := c2_idx_ne 0 988 996 rfl rfl (by decide) (by decide)
        ((c2Sp + BitVec.ofNat 32 (64 + 4 * k)).extractLsb' 2 10)
        (Or.inr (by
          have h1 : (c2Sp + BitVec.ofNat 32 (64 + 4 * k)).toNat = 3952 + (64 + 4 * k) := by
            rw [BitVec.toNat_add, BitVec.toNat_ofNat]
            have : (c2Sp : BitVec 32).toNat = 3952 := rfl
            have : (64 + 4 * k) % 2 ^ 32 = 64 + 4 * k := Nat.mod_eq_of_lt (by omega)
            omega
          simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, h1]; omega)) k hk
      simpa only [Nat.zero_add] using hne
    refine ⟨_, imM, hc, hldB, ?_, ?_, ?_, rfl, rfl, ?_, rfl, rfl, rfl⟩
    · exact drv_wr_eq _ _ _ _ rfl
    · dsimp only [imM]
      rw [drv_wr_ne _ _ _ _ (by simpa [beq_eq_false_iff_ne] using hneq_k), drv_wr_eq _ _ _ _ rfl]
    · intro idx hne1 hne2
      dsimp only [imM]
      rw [drv_wr_ne _ _ _ _ (by simpa [beq_eq_false_iff_ne] using hne1),
        drv_wr_ne _ _ _ _ (by simpa [beq_eq_false_iff_ne] using hne2)]
    · by_cases h7 : k < 7 <;> simp [h7]
  have hcH_pc : cH.pc = 0x0d5e#32 := by
    dsimp only [cH, evalSLBlock4, c2InitHeadOps, execMini4, cMain]; decide
  have hcH_sp : cH.regs.X2 = c2Sp := by
    dsimp only [cH, evalSLBlock4, c2InitHeadOps, execMini4, evalImmOp4, getSReg, setSReg,
      BioRegs.get, BioRegs.set, cMain, cS, c2StartOps]; decide
  have hcH_x10 : cH.regs.X10 = c2Sp + BitVec.ofNat 32 (4 * 0) := by
    dsimp only [cH, evalSLBlock4, c2InitHeadOps, execMini4, evalBinOp4, evalImmOp4, getSReg,
      setSReg,
      BioRegs.get, BioRegs.set, cMain, cS, c2StartOps]; decide
  have hcH_x6 : cH.regs.X6 = BitVec.ofNat 32 (8 - 0) := by
    dsimp only [cH, evalSLBlock4, c2InitHeadOps, execMini4, evalImmOp4, getSReg, setSReg,
      BioRegs.get, BioRegs.set, cMain]; decide
  rcases hstep 0 (by decide) u0 cH im0 hH.2.1 hH.2.2.2.1 hH.2.2.2.2 hcH_pc hcH_sp hcH_x10 hcH_x6
    with
    ⟨c1, im1, he0, hld1, hx0_1, hu0_1, hag1, hnt1, hnp1, hpc1, hsp1, hx101, hx61⟩
  rcases hstep 1 (by decide) u1 c1 im1 hld1 hnt1 hnp1 (by simpa using hpc1) hsp1 hx101 hx61 with
    ⟨c2, im2, he1, hld2, hx1_2, hu1_2, hag2, hnt2, hnp2, hpc2, hsp2, hx102, hx62⟩
  rcases hstep 2 (by decide) u2 c2 im2 hld2 hnt2 hnp2 (by simpa using hpc2) hsp2 hx102 hx62 with
    ⟨c3, im3, he2, hld3, hx2_3, hu2_3, hag3, hnt3, hnp3, hpc3, hsp3, hx103, hx63⟩
  rcases hstep 3 (by decide) u3 c3 im3 hld3 hnt3 hnp3 (by simpa using hpc3) hsp3 hx103 hx63 with
    ⟨c4, im4, he3, hld4, hx3_4, hu3_4, hag4, hnt4, hnp4, hpc4, hsp4, hx104, hx64⟩
  rcases hstep 4 (by decide) u4 c4 im4 hld4 hnt4 hnp4 (by simpa using hpc4) hsp4 hx104 hx64 with
    ⟨c5, im5, he4, hld5, hx4_5, hu4_5, hag5, hnt5, hnp5, hpc5, hsp5, hx105, hx65⟩
  rcases hstep 5 (by decide) u5 c5 im5 hld5 hnt5 hnp5 (by simpa using hpc5) hsp5 hx105 hx65 with
    ⟨c6, im6, he5, hld6, hx5_6, hu5_6, hag6, hnt6, hnp6, hpc6, hsp6, hx106, hx66⟩
  rcases hstep 6 (by decide) u6 c6 im6 hld6 hnt6 hnp6 (by simpa using hpc6) hsp6 hx106 hx66 with
    ⟨c7, im7, he6, hld7, hx6_7, hu6_7, hag7, hnt7, hnp7, hpc7, hsp7, hx107, hx67⟩
  rcases hstep 7 (by decide) u7 c7 im7 hld7 hnt7 hnp7 (by simpa using hpc7) hsp7 hx107 hx67 with
    ⟨c8, im8, he7, hld8, hx7_8, hu7_8, hag8, hnt8, hnp8, hpc8, hsp8, _, _⟩
  have hpc8' : c8.pc = 0x0d6c#32 := by simpa using hpc8
  rcases c8 with ⟨pc8, ⟨y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15⟩,
    gm8, em8, tr8, pw8⟩
  dsimp only at hnt8 hnp8 hpc8' hsp8 he7 ⊢
  subst tr8; subst pw8; subst pc8; subst hsp8
  let c8' : BioCoreState :=
    ⟨0x0d6c#32, ⟨y1, c2Sp, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15⟩,
     gm8, em8, false, none⟩
  have hT := coreIoExec_of_slBlock4 2 4 0x0d6c c2InitTailOps c8' im8 [] c2Drv_dec1.2.2.2.2.2.1
    hld8 rfl rfl rfl (by
      dsimp only [SLBlock4Pre, c2InitTailOps, Mini4Pre, execMini4, getSReg, setSReg, BioRegs.get,
        BioRegs.set, c8']
      exact ⟨trivial, trivial, c2_stack_ok 128 (by decide) (by decide), trivial, trivial⟩)
  have hS' : CoreIoExec 2 [(0x0000#32, .pure)]
      (fun c im => c = c0' ∧ im = im0) (fun c im => c = cS ∧ im = im0) := hS.1
  have hH' : CoreIoExec 2 [(0x0d58#32, .pure), (0x0d5a#32, .pure), (0x0d5c#32, .pure)]
      (fun c im => c = cMain ∧ im = im0) (fun c im => c = cH ∧ im = im0) := hH.1
  have hT' : CoreIoExec 2
      [(0x0d6c#32, .pure), (0x0d70#32, .pure), (0x0d74#32, .pure), (0x0d76#32, .pure)]
      (fun c im => c = c8' ∧ im = im8)
      (fun c im => c = (evalSLBlock4 c2InitTailOps c8' im8 []).1 ∧
        im = (evalSLBlock4 c2InitTailOps c8' im8 []).2.1) := hT.1
  have hAll := hS'.trans (hJ.trans (hH'.trans (he0.trans (he1.trans (he2.trans (he3.trans
    (he4.trans (he5.trans (he6.trans (he7.trans hT'))))))))))
  have hAll' : CoreIoExec 2 (c2InitTr [u0, u1, u2, u3, u4, u5, u6, u7])
      (fun c im => c = c0' ∧ im = im0)
      (fun c im => c = (evalSLBlock4 c2InitTailOps c8' im8 []).1 ∧
        im = (evalSLBlock4 c2InitTailOps c8' im8 []).2.1) := by
    simpa only [c2InitTr, List.map, List.flatten, List.append_eq, List.cons_append,
      List.nil_append, List.append_assoc] using hAll
  dsimp only [evalSLBlock4, c2InitTailOps, execMini4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set, c8'] at hAll' hT
  have hx8 : readWords im8 c2Sp 8 = [u0, u1, u2, u3, u4, u5, u6, u7] := by
    simp only [readWords, BitVec.add_assoc, List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hx7_8⟩
    · rw [hag8 _ (by decide) (by decide), hag7 _ (by decide) (by decide),
        hag6 _ (by decide) (by decide), hag5 _ (by decide) (by decide),
        hag4 _ (by decide) (by decide), hag3 _ (by decide) (by decide),
        hag2 _ (by decide) (by decide)]; exact hx0_1
    · rw [hag8 _ (by decide) (by decide), hag7 _ (by decide) (by decide),
        hag6 _ (by decide) (by decide), hag5 _ (by decide) (by decide),
        hag4 _ (by decide) (by decide), hag3 _ (by decide) (by decide)]; exact hx1_2
    · rw [hag8 _ (by decide) (by decide), hag7 _ (by decide) (by decide),
        hag6 _ (by decide) (by decide), hag5 _ (by decide) (by decide),
        hag4 _ (by decide) (by decide)]; exact hx2_3
    · rw [hag8 _ (by decide) (by decide), hag7 _ (by decide) (by decide),
        hag6 _ (by decide) (by decide), hag5 _ (by decide) (by decide)]; exact hx3_4
    · rw [hag8 _ (by decide) (by decide), hag7 _ (by decide) (by decide),
        hag6 _ (by decide) (by decide)]; exact hx4_5
    · rw [hag8 _ (by decide) (by decide), hag7 _ (by decide) (by decide)]; exact hx5_6
    · rw [hag8 _ (by decide) (by decide)]; exact hx6_7
  have hu8 : readWords im8 (c2Sp + 64#32) 8 = [u0, u1, u2, u3, u4, u5, u6, u7] := by
    simp only [readWords, BitVec.add_assoc, List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hu7_8⟩
    · rw [hag8 _ (by decide) (by decide), hag7 _ (by decide) (by decide),
        hag6 _ (by decide) (by decide), hag5 _ (by decide) (by decide),
        hag4 _ (by decide) (by decide), hag3 _ (by decide) (by decide),
        hag2 _ (by decide) (by decide)]; exact hu0_1
    · rw [hag8 _ (by decide) (by decide), hag7 _ (by decide) (by decide),
        hag6 _ (by decide) (by decide), hag5 _ (by decide) (by decide),
        hag4 _ (by decide) (by decide), hag3 _ (by decide) (by decide)]; exact hu1_2
    · rw [hag8 _ (by decide) (by decide), hag7 _ (by decide) (by decide),
        hag6 _ (by decide) (by decide), hag5 _ (by decide) (by decide),
        hag4 _ (by decide) (by decide)]; exact hu2_3
    · rw [hag8 _ (by decide) (by decide), hag7 _ (by decide) (by decide),
        hag6 _ (by decide) (by decide), hag5 _ (by decide) (by decide)]; exact hu3_4
    · rw [hag8 _ (by decide) (by decide), hag7 _ (by decide) (by decide),
        hag6 _ (by decide) (by decide)]; exact hu4_5
    · rw [hag8 _ (by decide) (by decide), hag7 _ (by decide) (by decide)]; exact hu5_6
    · rw [hag8 _ (by decide) (by decide)]; exact hu6_7
  have h130218 : (((32 : Int64).toBitVec.setWidth 32) <<< 12) +
    (-854 : Int64).toBitVec.setWidth 32 =
      drvPackedWord 254 := by decide
  have hagT : imemAgreeOutside im8
      (im8.writeWord ((c2Sp + (128 : Int64).toBitVec.setWidth 32).extractLsb' 2 10)
        ((((32 : Int64).toBitVec.setWidth 32) <<< 12) + (-854 : Int64).toBitVec.setWidth 32))
      1020 1021 := imemAgreeOutside_writeWord (by decide) (by decide) _
  refine ⟨_, _, hAll', hT.2.1,
    by rw [drv_readWords_eq_of_agree (by decide) (by decide) hagT (by decide)]; exact hx8,
    by rw [drv_readWords_eq_of_agree (by decide) (by decide) hagT (by decide)]; exact hu8,
    by rw [h130218]; exact drv_wr_eq _ _ _ _ (by decide), rfl, rfl, by dsimp only; decide, rfl⟩

private theorem c2_cswap_limb_exec (pc : Nat) (ofs : Int64) (ofsN : Nat)
    (hdec : decodeSLBlock4 2 pc 7 = some (c2CswapLimbOps pc ofs))
    (hofs : ofs.toBitVec.setWidth 32 = BitVec.ofNat 32 ofsN)
    (hle : ofsN ≤ 28) (hal : ofsN % 4 = 0)
    (hpcAdd : BitVec.ofNat 32 pc + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 =
      BitVec.ofNat 32 (pc + 14))
    (a b mask : BitVec 32) (c0 : BioCoreState) (im0 : Imem)
    (hload : coreImemLoaded 2 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = BitVec.ofNat 32 pc) (hsp : c0.regs.X2 = c2Sp) (hm : c0.regs.X12 = mask)
    (hrd : im0.readWord ((c2Sp + BitVec.ofNat 32 ofsN).extractLsb' 2 10) = a) :
    let sw := a ^^^ ((b ^^^ a) &&& mask)
    ∃ (c1 : BioCoreState) (im1 : Imem),
      CoreIoExec 2 (c2CswapLimbTr pc a b)
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im1) ∧
      coreImemLoaded 2 im1 ∧
      im1.readWord ((c2Sp + BitVec.ofNat 32 ofsN).extractLsb' 2 10) = sw ∧
      (∀ idx : BitVec 10, idx ≠ (c2Sp + BitVec.ofNat 32 ofsN).extractLsb' 2 10 →
        im1.readWord idx = im0.readWord idx) ∧
      c1.trapped = false ∧ c1.pendingWb = none ∧
      c1.pc = BitVec.ofNat 32 (pc + 14) ∧ c1.regs.X2 = c2Sp ∧ c1.regs.X12 = mask := by
  rcases c0 with ⟨pc', ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  dsimp only at hnt hnp hpc hsp hm ⊢
  subst tr; subst pw; subst pc'; subst hsp; subst x12
  let c0' : BioCoreState :=
    ⟨BitVec.ofNat 32 pc, ⟨x1, c2Sp, x3, x4, x5, x6, x7, x8, x9, x10, x11, mask, x13, x14, x15⟩,
     gm, em, false, none⟩
  have hB := coreIoExec_of_slBlock4 2 7 pc (c2CswapLimbOps pc ofs) c0' im0 [b] hdec
    hload rfl rfl rfl (by
      dsimp only [SLBlock4Pre, c2CswapLimbOps, Mini4Pre, execMini4, getSReg, setSReg,
        BioRegs.get, BioRegs.set, c0']
      rw [hofs]
      exact ⟨c2_local_ok ofsN (by omega) hal, trivial, List.cons_ne_nil _ _, trivial, trivial,
        trivial, c2_stack_ok ofsN (by omega) hal, trivial⟩)
  dsimp only [evalSLBlock4, c2CswapLimbOps, execMini4, evalBinOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set, c0'] at hB
  rcases hB with ⟨hex, hld, _, _, _⟩
  simp only [List.headD_cons, hofs, hrd, hpcAdd] at hex hld
  refine ⟨_, _, hex, hld, drv_wr_eq _ _ _ _ rfl, ?_, rfl, rfl, rfl, rfl, rfl⟩
  intro idx hne
  exact drv_wr_ne _ _ _ _ (by simpa [beq_eq_false_iff_ne] using hne)

private theorem c2_cswap8_exec (x3 x2 : List (BitVec 32)) (h3 : x3.length = 8) (h2 : x2.length = 8)
    (mask : BitVec 32) (c0 : BioCoreState) (im0 : Imem)
    (hload : coreImemLoaded 2 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x0d7a#32) (hsp : c0.regs.X2 = c2Sp) (hm : c0.regs.X12 = mask)
    (hx3M : readWords im0 c2Sp 8 = x3) :
    ∃ (c1 : BioCoreState) (im1 : Imem),
      CoreIoExec 2 (c2Cswap8Tr x3 x2)
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im1) ∧
      coreImemLoaded 2 im1 ∧
      imemAgreeOutside im0 im1 (c2Sp.toNat / 4) (c2Sp.toNat / 4 + 8) ∧
      readWords im1 c2Sp 8 = cswapWords x3 x2 mask ∧
      c1.trapped = false ∧ c1.pendingWb = none ∧
      c1.pc = 0x0dea#32 ∧ c1.regs.X2 = c2Sp := by
  rcases x3 with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7,
    _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    (try simp at h3; done)
  rcases x2 with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7,
    _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    (try simp at h2; done)
  simp only [readWords, BitVec.add_assoc, List.cons.injEq, and_true] at hx3M
  rcases hx3M with ⟨hr0, hr1, hr2, hr3, hr4, hr5, hr6, hr7⟩
  rcases c2_cswap_limb_exec 0x0d7a 0 0 c2Drv_dec_cswap.1 rfl (by decide) (by decide) (by decide)
    a0 b0 mask c0 im0 hload hnt hnp hpc hsp hm (by simpa using hr0) with
    ⟨c1, im1, he0, hld1, hw0, hag1, hnt1, hnp1, hpc1, hsp1, hm1⟩
  rcases c2_cswap_limb_exec 0x0d88 4 4 c2Drv_dec_cswap.2.1 rfl (by decide) (by decide) (by decide)
    a1 b1 mask c1 im1 hld1 hnt1 hnp1 hpc1 hsp1 hm1 (by rw [hag1 _ (by decide)]; exact hr1) with
    ⟨c2, im2, he1, hld2, hw1, hag2, hnt2, hnp2, hpc2, hsp2, hm2⟩
  rcases c2_cswap_limb_exec 0x0d96 8 8 c2Drv_dec_cswap.2.2.1 rfl (by decide) (by decide) (by decide)
    a2 b2 mask c2 im2 hld2 hnt2 hnp2 hpc2 hsp2 hm2
    (by rw [hag2 _ (by decide), hag1 _ (by decide)]; exact hr2) with
    ⟨c3, im3, he2, hld3, hw2, hag3, hnt3, hnp3, hpc3, hsp3, hm3⟩
  rcases c2_cswap_limb_exec 0x0da4 12 12 c2Drv_dec_cswap.2.2.2.1 rfl (by decide) (by decide)
    (by decide) a3 b3 mask c3 im3 hld3 hnt3 hnp3 hpc3 hsp3 hm3
    (by rw [hag3 _ (by decide), hag2 _ (by decide), hag1 _ (by decide)]; exact hr3) with
    ⟨c4, im4, he3, hld4, hw3, hag4, hnt4, hnp4, hpc4, hsp4, hm4⟩
  rcases c2_cswap_limb_exec 0x0db2 16 16 c2Drv_dec_cswap.2.2.2.2.1 rfl (by decide) (by decide)
    (by decide) a4 b4 mask c4 im4 hld4 hnt4 hnp4 hpc4 hsp4 hm4
    (by rw [hag4 _ (by decide), hag3 _ (by decide), hag2 _ (by decide),
      hag1 _ (by decide)]; exact hr4) with
    ⟨c5, im5, he4, hld5, hw4, hag5, hnt5, hnp5, hpc5, hsp5, hm5⟩
  rcases c2_cswap_limb_exec 0x0dc0 20 20 c2Drv_dec_cswap.2.2.2.2.2.1 rfl (by decide) (by decide)
    (by decide) a5 b5 mask c5 im5 hld5 hnt5 hnp5 hpc5 hsp5 hm5
    (by rw [hag5 _ (by decide), hag4 _ (by decide), hag3 _ (by decide), hag2 _ (by decide),
      hag1 _ (by decide)]; exact hr5) with
    ⟨c6, im6, he5, hld6, hw5, hag6, hnt6, hnp6, hpc6, hsp6, hm6⟩
  rcases c2_cswap_limb_exec 0x0dce 24 24 c2Drv_dec_cswap.2.2.2.2.2.2.1 rfl (by decide) (by decide)
    (by decide) a6 b6 mask c6 im6 hld6 hnt6 hnp6 hpc6 hsp6 hm6
    (by rw [hag6 _ (by decide), hag5 _ (by decide), hag4 _ (by decide), hag3 _ (by decide),
      hag2 _ (by decide), hag1 _ (by decide)]; exact hr6) with
    ⟨c7, im7, he6, hld7, hw6, hag7, hnt7, hnp7, hpc7, hsp7, hm7⟩
  rcases c2_cswap_limb_exec 0x0ddc 28 28 c2Drv_dec_cswap.2.2.2.2.2.2.2 rfl (by decide) (by decide)
    (by decide) a7 b7 mask c7 im7 hld7 hnt7 hnp7 hpc7 hsp7 hm7
    (by rw [hag7 _ (by decide), hag6 _ (by decide), hag5 _ (by decide), hag4 _ (by decide),
      hag3 _ (by decide), hag2 _ (by decide), hag1 _ (by decide)]; exact hr7) with
    ⟨c8, im8, he7, hld8, hw7, hag8, hnt8, hnp8, hpc8, hsp8, _⟩
  have hAll := he0.trans (he1.trans (he2.trans (he3.trans (he4.trans (he5.trans (he6.trans he7))))))
  have hAll' : CoreIoExec 2 (c2Cswap8Tr [a0, a1, a2, a3, a4, a5, a6, a7]
      [b0, b1, b2, b3, b4, b5, b6, b7])
      (fun c im => c = c0 ∧ im = im0) (fun c im => c = c8 ∧ im = im8) := by
    simpa only [c2Cswap8Tr, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, List.append_assoc] using hAll
  refine ⟨c8, im8, hAll', hld8, ?_, ?_, hnt8, hnp8, hpc8, hsp8⟩
  · intro idx hidx
    have hne : ∀ k : Nat, k < 8 → idx ≠ (c2Sp + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10 := by
      intro k hk heq
      have ht := congrArg BitVec.toNat heq
      have hspN : c2Sp.toNat = 3952 := rfl
      have h1 : (c2Sp + BitVec.ofNat 32 (4 * k)).toNat = 3952 + 4 * k := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]
        have : (4 * k) % 2 ^ 32 = 4 * k := Nat.mod_eq_of_lt (by omega)
        omega
      simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, h1] at ht
      omega
    rw [hag8 _ (hne 7 (by decide)), hag7 _ (hne 6 (by decide)), hag6 _ (hne 5 (by decide)),
      hag5 _ (hne 4 (by decide)), hag4 _ (hne 3 (by decide)), hag3 _ (hne 2 (by decide)),
      hag2 _ (hne 1 (by decide)), hag1 _ (hne 0 (by decide))]
  · simp only [readWords, BitVec.add_assoc, cswapWords, List.zipWith, List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hag8 _ (by decide), hag7 _ (by decide), hag6 _ (by decide), hag5 _ (by decide),
        hag4 _ (by decide), hag3 _ (by decide), hag2 _ (by decide)]; simpa using hw0
    · rw [hag8 _ (by decide), hag7 _ (by decide), hag6 _ (by decide), hag5 _ (by decide),
        hag4 _ (by decide), hag3 _ (by decide)]; exact hw1
    · rw [hag8 _ (by decide), hag7 _ (by decide), hag6 _ (by decide), hag5 _ (by decide),
        hag4 _ (by decide)]; exact hw2
    · rw [hag8 _ (by decide), hag7 _ (by decide), hag6 _ (by decide), hag5 _ (by decide)]; exact hw3
    · rw [hag8 _ (by decide), hag7 _ (by decide), hag6 _ (by decide)]; exact hw4
    · rw [hag8 _ (by decide), hag7 _ (by decide)]; exact hw5
    · rw [hag8 _ (by decide)]; exact hw6
    · exact hw7

private theorem c2_round_exec (iter : Nat) (hiter : iter ≤ 254)
    (u' : List (BitVec 32)) (hu : u'.length = 8) (kt : BitVec 32) (st : Ladder4State)
    (hx2 : st.x2.length = 8) (hz2 : st.z2.length = 8)
    (hx3 : st.x3.length = 8) (hz3 : st.z3.length = 8)
    (c0 : BioCoreState) (im0 : Imem)
    (hload : coreImemLoaded 2 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x0d78#32) (hsp : c0.regs.X2 = c2Sp)
    (hx3M : readWords im0 c2Sp 8 = st.x3)
    (hx1M : readWords im0 (c2Sp + 64#32) 8 = u')
    (hpkM : im0.readWord ((c2Sp + 128#32).extractLsb' 2 10) = drvPackedWord iter) :
    let rd := ladder4Round u' kt st
    CoreIoExec 2 (c2RoundTr iter st rd)
      (fun c im => c = c0 ∧ im = im0)
      (fun c im =>
        coreImemLoaded 2 im ∧
        readWords im c2Sp 8 = rd.next.x3 ∧
        readWords im (c2Sp + 64#32) 8 = u' ∧
        (0 < iter → im.readWord ((c2Sp + 128#32).extractLsb' 2 10) = drvPackedWord (iter - 1)) ∧
        c.trapped = false ∧ c.pendingWb = none ∧
        c.pc = (if 0 < iter then 0x0d78#32 else 0x0e30#32) ∧ c.regs.X2 = c2Sp) := by
  let rd := ladder4Round u' kt st
  have hlens := drv_ladder4Round_lens hu (kt := kt) hx2 hz2 hx3 hz3
  have hpSt := drv_packed_step iter hiter
  -- 1. Pop mask at `0x0d78`
  have hPM := coreIoExec_of_slBlock4 2 1 0x0d78 c2PopMaskOps c0 im0 [rd.mask]
    c2Drv_dec1.2.2.2.2.2.2 hload hnt hnp hpc
    (by dsimp [SLBlock4Pre, c2PopMaskOps, Mini4Pre]; exact ⟨List.cons_ne_nil _ _, trivial⟩)
  let cPM := (evalSLBlock4 c2PopMaskOps c0 im0 [rd.mask]).1
  have hPM' : CoreIoExec 2 [(0x0d78#32, .fifoPop 2 rd.mask)]
      (fun c im => c = c0 ∧ im = im0) (fun c im => c = cPM ∧ im = im0) := hPM.1
  -- 2. Inline 8-limb cswap (`0x0d7a..0x0de8`)
  rcases c2_cswap8_exec st.x3 st.x2 hx3 hx2 rd.mask cPM im0 hPM.2.1 hPM.2.2.2.1 hPM.2.2.2.2
    (by dsimp only [cPM, evalSLBlock4, c2PopMaskOps, execMini4]; rw [hpc]; decide)
    (by dsimp only [cPM, evalSLBlock4, c2PopMaskOps, execMini4, setSReg, BioRegs.set]; exact hsp)
    (by dsimp only [cPM, evalSLBlock4, c2PopMaskOps, execMini4, setSReg, BioRegs.set]; rfl)
    hx3M with
    ⟨c1, im1, heSw, hld1, hag1, hrd1, hnt1, hnp1, hpc1, hsp1⟩
  have hx1_1 : readWords im1 (c2Sp + 64#32) 8 = u' := by
    rw [drv_readWords_eq_of_agree (by decide) (by decide) hag1 (by decide), hx1M]
  have hpk_1 : im1.readWord ((c2Sp + 128#32).extractLsb' 2 10) = drvPackedWord iter := by
    rw [hag1 _ (by decide), hpkM]
  -- 3. `fe_sub_x18_b` (`0x0dea..0x0df0` -> `0x00d0` -> `0x0df4`)
  have hPS := coreIoExec_of_slBlock4 2 2 0x0dea c2PreSubOps c1 im1 [] c2Drv_dec2.1
    hld1 hnt1 hnp1 hpc1 (by dsimp [SLBlock4Pre, c2PreSubOps, Mini4Pre]; exact ⟨trivial, trivial,
      trivial⟩)
  let cPS := (evalSLBlock4 c2PreSubOps c1 im1 []).1
  have hPS' : CoreIoExec 2 [(0x0dea#32, .pure), (0x0dec#32, .pure)]
      (fun c im => c = c1 ∧ im = im1) (fun c im => c = cPS ∧ im = im1) := hPS.1
  have hJS := coreIoExec_jal4_tgt 2 0x0df0 .x1 (-3360) 4 0x0df4#32 0x00d0#32
    cPS im1 c2Drv_dec2.2.1 (by decide) (by decide) hPS.2.1 hPS.2.2.2.1 hPS.2.2.2.2
    (by dsimp only [cPS, evalSLBlock4, c2PreSubOps, execMini4]; rw [hpc1]; decide)
  let cJS : BioCoreState := { setSReg cPS .x1 0x0df4#32 with pc := 0x00d0#32 }
  have hcJS_sp : cJS.regs.X2 = c2Sp := by
    dsimp only [cJS, cPS, evalSLBlock4, c2PreSubOps, execMini4, setSReg, BioRegs.set]; exact hsp1
  have hcJS_a0 : cJS.regs.X10 = c2Sp + 32#32 := by
    dsimp only [cJS, cPS, evalSLBlock4, c2PreSubOps, execMini4, evalImmOp4, getSReg, setSReg,
      BioRegs.get, BioRegs.set]; rw [hsp1]; rfl
  have hcJS_a1 : cJS.regs.X11 = c2Sp := by
    dsimp only [cJS, cPS, evalSLBlock4, c2PreSubOps, execMini4, evalImmOp4, getSReg, setSReg,
      BioRegs.get, BioRegs.set]; rw [hsp1, show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl,
      BitVec.add_zero]
  rcases fe_sub_x18_b_exec cJS im1 rd.z3s hlens.2.2.2.1 hld1 hPS.2.2.2.1 hPS.2.2.2.2 rfl
    (by rw [hcJS_a0]; decide) (by rw [hcJS_a0]; decide) (by rw [hcJS_a0]; decide)
    (by rw [hcJS_a1]; decide) (by rw [hcJS_a1]; decide)
    (Or.inr (Or.inl (by rw [hcJS_a0, hcJS_a1]; decide))) with
    ⟨c2, im2, heSub, hld2, hag2, hrd2, hnt2, hnp2, hpc2, _, hsp2, _⟩
  rw [hcJS_a1, hrd1] at heSub
  have heSub' : CoreIoExec 2 (c2FeSubX18BTr rd.x3s rd.z3s)
      (fun c im => c = cJS ∧ im = im1) (fun c im => c = c2 ∧ im = im2) := heSub
  rw [hcJS_a0, hcJS_a1, hrd1] at hrd2
  rw [hcJS_a0] at hag2
  rw [hcJS_sp] at hsp2
  have hpc2' : c2.pc = 0x0df4#32 := by
    rw [hpc2]; dsimp only [cJS, setSReg, BioRegs.set]; decide
  have hx1_2 : readWords im2 (c2Sp + 64#32) 8 = u' := by
    rw [drv_readWords_eq_of_agree (by decide) (by decide) hag2 (by decide), hx1_1]
  have hpk_2 : im2.readWord ((c2Sp + 128#32).extractLsb' 2 10) = drvPackedWord iter := by
    rw [hag2 _ (by decide), hpk_1]
  -- 4. `fe_mul_c2` (`0x0df4..0x0df8` -> `0x01a8` -> `0x0dfc`)
  have hPMul := coreIoExec_of_slBlock4 2 2 0x0df4 c2PreMulOps c2 im2 [] c2Drv_dec2.2.2.1
    hld2 hnt2 hnp2 hpc2'
    (by dsimp [SLBlock4Pre, c2PreMulOps, Mini4Pre]; exact ⟨trivial, trivial, trivial⟩)
  let cPMul := (evalSLBlock4 c2PreMulOps c2 im2 []).1
  have hPMul' : CoreIoExec 2 [(0x0df4#32, .pure), (0x0df6#32, .pure)]
      (fun c im => c = c2 ∧ im = im2) (fun c im => c = cPMul ∧ im = im2) := hPMul.1
  have hJM := coreIoExec_jal4_tgt 2 0x0df8 .x1 (-3152) 4 0x0dfc#32 0x01a8#32
    cPMul im2 c2Drv_dec2.2.2.2.1 (by decide) (by decide) hPMul.2.1 hPMul.2.2.2.1 hPMul.2.2.2.2
    (by dsimp only [cPMul, evalSLBlock4, c2PreMulOps, execMini4]; rw [hpc2']; decide)
  let cJM : BioCoreState := { setSReg cPMul .x1 0x0dfc#32 with pc := 0x01a8#32 }
  have hcJM_sp : cJM.regs.X2 = c2Sp := by
    dsimp only [cJM, cPMul, evalSLBlock4, c2PreMulOps, execMini4, setSReg, BioRegs.set]; exact hsp2
  have hcJM_a0 : cJM.regs.X10 = c2Sp + 32#32 := by
    dsimp only [cJM, cPMul, evalSLBlock4, c2PreMulOps, execMini4, evalImmOp4, getSReg, setSReg,
      BioRegs.get, BioRegs.set]; rw [hsp2]; rfl
  have hcJM_a2 : cJM.regs.X12 = c2Sp + 32#32 := by
    dsimp only [cJM, cPMul, evalSLBlock4, c2PreMulOps, execMini4, evalImmOp4, getSReg, setSReg,
      BioRegs.get, BioRegs.set]; rw [hsp2]; rfl
  rcases fe_mul_c2_exec cJM im2 rd.A hlens.2.2.2.2.1 hld2 hPMul.2.2.2.1 hPMul.2.2.2.2 rfl
    (by rw [hcJM_sp]; decide) (by rw [hcJM_sp]; decide) (by rw [hcJM_sp]; decide)
    (by rw [hcJM_a0]; decide) (by rw [hcJM_a0]; decide) (by rw [hcJM_a0]; decide)
    (by rw [hcJM_a2]; decide) (by rw [hcJM_a2]; decide)
    (Or.inr (by rw [hcJM_sp, hcJM_a0]; decide))
    (Or.inr (by rw [hcJM_sp, hcJM_a2]; decide)) with
    ⟨c3, im3, heMul, hld3, hag3, hrd3, hnt3, hnp3, hpc3, _, hsp3, ha03, ha23⟩
  have hrd2' : readWords im2 (c2Sp + 32#32) 8 = rd.D := hrd2
  rw [hcJM_sp, hcJM_a0] at hag3
  rw [hcJM_sp] at hsp3
  rw [hcJM_a0] at ha03
  rw [hcJM_a0, hcJM_a2, hrd2', drv_win4Mul16_comm hlens.2.2.2.2.1 hlens.2.2.2.2.2.2.2.1] at hrd3
  rw [hcJM_a2, hrd2', drv_win4Mul16_comm hlens.2.2.2.2.1 hlens.2.2.2.2.2.2.2.1] at ha23
  have hrd3' : readWords im3 (c2Sp + 32#32) 8 = rd.DA := hrd3
  have ha23' : c3.regs.X12 = rd.DA.getD 7 0#32 := ha23
  have hpc3' : c3.pc = 0x0dfc#32 := by
    rw [hpc3]; dsimp only [cJM, setSReg, BioRegs.set]; decide
  have hx1_3 : readWords im3 (c2Sp + 64#32) 8 = u' := by
    have hag3' : imemAgreeOutside im2 im3 (c2Sp.toNat / 4 - 14) (c2Sp.toNat / 4 + 16) := by
      intro idx hidx
      have hspN : c2Sp.toNat = 3952 := rfl
      have h32N : (c2Sp + 32#32).toNat = 3984 := by decide
      apply hag3 idx <;> omega
    rw [drv_readWords_eq_of_agree (by decide) (by decide) hag3' (by decide), hx1_2]
  have hpk_3 : im3.readWord ((c2Sp + 128#32).extractLsb' 2 10) = drvPackedWord iter := by
    rw [hag3 _ (by decide) (by decide), hpk_2]
  -- 5. Wait `ev_aa_done` (`0x0dfc..0x0e06`)
  have hWA := coreIoExec_of_slBlock4 2 3 0x0dfc c2WaitAaOps c3 im3 [] c2Drv_dec2.2.2.2.2.1
    hld3 hnt3 hnp3 hpc3' (by
      dsimp only [SLBlock4Pre, c2WaitAaOps, Mini4Pre, execMini4, getSReg, setSReg, BioRegs.get,
        BioRegs.set]
      rw [hsp3, show (128 : Int64).toBitVec.setWidth 32 = 128#32 from rfl]
      exact ⟨c2_local_ok 128 (by decide) (by decide), trivial, trivial, trivial⟩)
  let cWA := (evalSLBlock4 c2WaitAaOps c3 im3 []).1
  have hWA' : CoreIoExec 2 [(0x0dfc#32, .pure), (0x0e00#32, .pure), (0x0e04#32, .pure)]
      (fun c im => c = c3 ∧ im = im3) (fun c im => c = cWA ∧ im = im3) := hWA.1
  have hcWA_em : cWA.eventMask = c2AaWaitMask iter := by
    dsimp only [cWA, evalSLBlock4, c2WaitAaOps, execMini4, evalBinOp4, evalImmOp4, getSReg,
      setSReg, BioRegs.get, BioRegs.set]
    rw [hsp3, show (128 : Int64).toBitVec.setWidth 32 = 128#32 from rfl, hpk_3,
      show (96 : Int64).toBitVec.setWidth 32 = 96#32 from rfl, BitVec.zero_add]
    exact hpSt.1
  have hEW := coreIoExec_evWait4 2 0x0e06 .x13 2 0x0e08#32 cWA im3
    c2Drv_dec2.2.2.2.2.2.1 (by decide)
    (by rw [hcWA_em]; unfold c2AaWaitMask; split <;> decide)
    hWA.2.1 hWA.2.2.2.1 hWA.2.2.2.2
    (by dsimp only [cWA, evalSLBlock4, c2WaitAaOps, execMini4]; rw [hpc3']; decide)
  rw [hcWA_em] at hEW
  have hEW' : CoreIoExec 2 [(0x0e06#32, .evWait (c2AaWaitMask iter))]
      (fun c im => c = cWA ∧ im = im3)
      (fun c im => ∃ evVal, c = { setSReg cWA .x13 evVal with pc := 0x0e08#32 } ∧ im = im3) :=
    hEW.conseq (fun _ _ h => h) (fun c im ⟨⟨v, hv⟩, hi⟩ => ⟨v, hv, hi⟩)
  -- 6. After `ev_aa_done` wait: `fe_add_x18` + `fe_sqr` + `fe_mul_3rows_push` + barrier
  have hAfterAa : ∀ evVal : BitVec 32,
      let cW : BioCoreState := { setSReg cWA .x13 evVal with pc := 0x0e08#32 }
      CoreIoExec 2
        ([(0x0e08#32, .pure)] ++ c2FeAddX18HeadTr rd.DA rd.CB ++ feSqr012Tr 2 ++
         [(0x0e0c#32, .pure), (0x0e10#32, .pure)] ++
         mul3RowsTr 0x0574 2 1 (rd.tSq.getD 2 0#32) (rd.tSq.getD 3 0#32) (rd.tSq.getD 4 0#32)
           rd.rMid ++
         [(0x0e14#32, .pure), (0x0e18#32, .pure), (0x0e1c#32, .pure), (0x0e20#32, .pure),
          (0x0e24#32, .pure), (0x0e28#32, .pure), (0x0e2a#32, .evWait (c2BarWaitMask iter)),
          (0x0e2c#32, .pure)])
        (fun c im => c = cW ∧ im = im3)
        (fun c im =>
          coreImemLoaded 2 im ∧
          readWords im c2Sp 8 = rd.next.x3 ∧
          readWords im (c2Sp + 64#32) 8 = u' ∧
          (0 < iter → im.readWord ((c2Sp + 128#32).extractLsb' 2 10) = drvPackedWord (iter - 1)) ∧
          c.trapped = false ∧ c.pendingWb = none ∧
          c.pc = (if 0 < iter then 0x0d78#32 else 0x0e30#32) ∧ c.regs.X2 = c2Sp) := by
    intro evVal
    let cW : BioCoreState := { setSReg cWA .x13 evVal with pc := 0x0e08#32 }
    have hJA := coreIoExec_jal4_tgt 2 0x0e08 .x1 (-3584) 4 0x0e0c#32 0x0008#32
      cW im3 c2Drv_dec2.2.2.2.2.2.2.1 (by decide) (by decide) hld3 hWA.2.2.2.1 hWA.2.2.2.2 rfl
    let cJA : BioCoreState := { setSReg cW .x1 0x0e0c#32 with pc := 0x0008#32 }
    have hcJA_sp : cJA.regs.X2 = c2Sp := by
      dsimp only [cJA, cW, cWA, evalSLBlock4, c2WaitAaOps, execMini4, setSReg, BioRegs.set]
      exact hsp3
    have hcJA_a0 : cJA.regs.X10 = c2Sp + 32#32 := by
      dsimp only [cJA, cW, cWA, evalSLBlock4, c2WaitAaOps, execMini4, setSReg, BioRegs.set]
      exact ha03
    have hcJA_a2 : cJA.regs.X12 = im3.readWord ((c2Sp + 32#32 + 28#32).extractLsb' 2 10) := by
      dsimp only [cJA, cW, cWA, evalSLBlock4, c2WaitAaOps, execMini4, setSReg, BioRegs.set]
      rw [ha23', ← hrd3']
      simp only [readWords, BitVec.add_assoc, List.getD, List.getElem?_cons_succ,
        List.getElem?_cons_zero, Option.getD_some]
      rfl
    rcases fe_add_x18_head_exec cJA im3 rd.CB hlens.2.2.2.2.2.2.2.2.2.2.2.1
      hld3 hWA.2.2.2.1 hWA.2.2.2.2 rfl
      (by rw [hcJA_a0]; decide) (by rw [hcJA_a0]; decide) (by rw [hcJA_a0]; exact hcJA_a2) with
      ⟨c4, heAdd, hnt4, hnp4, hpc4, hra4, hsp4, ha04, hregs4⟩
    rw [hcJA_a0, hrd3'] at heAdd hregs4
    rw [hcJA_sp] at hsp4 ha04
    rcases fe_sqr_c012_exec 2 (Or.inr (Or.inr rfl)) c4 im3 hld3 hnt4 hnp4 hpc4
      (by rw [hsp4]; decide) (by rw [hsp4]; decide) (by rw [hsp4]; decide)
      (by rw [ha04]; decide) (by rw [ha04]; decide) (by rw [ha04]; decide)
      (Or.inr (by rw [hsp4, ha04]; decide)) with
      ⟨c5, im4, heSqr, hld4, hag4, hrd4, hnt5, hnp5, hpc5, _, hsp5, _⟩
    rw [hregs4, ha04] at hrd4
    rw [hsp4, ha04] at hag4
    rw [hsp4] at hsp5
    have hpc5' : c5.pc = 0x0e0c#32 := by
      rw [hpc5, hra4]; dsimp only [cJA, setSReg, BioRegs.set]; decide
    have hx1_4 : readWords im4 (c2Sp + 64#32) 8 = u' := by
      have hag4' : imemAgreeOutside im3 im4 (c2Sp.toNat / 4 - 14) (c2Sp.toNat / 4 + 8) := by
        intro idx hidx
        have hspN : c2Sp.toNat = 3952 := rfl
        have hfsN : (feSqrCfg012 2).2 = 56 := rfl
        apply hag4 idx <;> omega
      rw [drv_readWords_eq_of_agree (by decide) (by decide) hag4' (by decide), hx1_3]
    have hpk_4 : im4.readWord ((c2Sp + 128#32).extractLsb' 2 10) = drvPackedWord iter := by
      rw [hag4 _ (by decide) (by decide), hpk_3]
    -- `fe_mul_3rows_push` (`0x0e0c..0x0e10` -> `0x0574` -> `0x0e14`)
    have hP3 := coreIoExec_of_slBlock4 2 1 0x0e0c c2Pre3RowsOps c5 im4 [] c2Drv_dec2.2.2.2.2.2.2.2.1
      hld4 hnt5 hnp5 hpc5' (by dsimp [SLBlock4Pre, c2Pre3RowsOps, Mini4Pre]; exact ⟨trivial,
        trivial⟩)
    let cP3 := (evalSLBlock4 c2Pre3RowsOps c5 im4 []).1
    have hP3' : CoreIoExec 2 [(0x0e0c#32, .pure)]
        (fun c im => c = c5 ∧ im = im4) (fun c im => c = cP3 ∧ im = im4) := hP3.1
    have hJ3 := coreIoExec_jal4_tgt 2 0x0e10 .x1 (-2204) 4 0x0e14#32 0x0574#32
      cP3 im4 c2Drv_dec2.2.2.2.2.2.2.2.2.1 (by decide) (by decide) hP3.2.1 hP3.2.2.2.1 hP3.2.2.2.2
      (by dsimp only [cP3, evalSLBlock4, c2Pre3RowsOps, execMini4]; rw [hpc5']; decide)
    let cJ3 : BioCoreState := { setSReg cP3 .x1 0x0e14#32 with pc := 0x0574#32 }
    have hcJ3_sp : cJ3.regs.X2 = c2Sp := by
      dsimp only [cJ3, cP3, evalSLBlock4, c2Pre3RowsOps, execMini4, setSReg, BioRegs.set]
      exact hsp5
    have hcJ3_a1 : cJ3.regs.X11 = c2Sp + 64#32 := by
      dsimp only [cJ3, cP3, evalSLBlock4, c2Pre3RowsOps, execMini4, evalImmOp4, getSReg, setSReg,
        BioRegs.get, BioRegs.set]; rw [hsp5]; rfl
    rcases fe_mul_3rows_push_exec 2 (Or.inr rfl) cJ3 im4
      (rd.tSq.getD 2 0#32) (rd.tSq.getD 3 0#32) (rd.tSq.getD 4 0#32)
      hld4 hP3.2.2.2.1 hP3.2.2.2.2 rfl
      (by rw [hcJ3_a1]; decide) (by rw [hcJ3_a1]; decide) with
      ⟨c6, he3R, hnt6, hnp6, hpc6, hsp6⟩
    rw [hcJ3_a1, hx1_4] at he3R
    rw [hcJ3_sp] at hsp6
    have hpc6' : c6.pc = 0x0e14#32 := by
      rw [hpc6]; dsimp only [cJ3, setSReg, BioRegs.set]; decide
    -- Barrier prep + `evWait` + branch (`0x0e14..0x0e2c`)
    have hBarStep : CoreIoExec 2
        [(0x0e14#32, .pure), (0x0e18#32, .pure), (0x0e1c#32, .pure), (0x0e20#32, .pure),
         (0x0e24#32, .pure), (0x0e28#32, .pure), (0x0e2a#32, .evWait (c2BarWaitMask iter)),
         (0x0e2c#32, .pure)]
        (fun c im => c = c6 ∧ im = im4)
        (fun c im =>
          coreImemLoaded 2 im ∧
          readWords im c2Sp 8 = rd.next.x3 ∧
          readWords im (c2Sp + 64#32) 8 = u' ∧
          (0 < iter → im.readWord ((c2Sp + 128#32).extractLsb' 2 10) = drvPackedWord (iter - 1)) ∧
          c.trapped = false ∧ c.pendingWb = none ∧
          c.pc = (if 0 < iter then 0x0d78#32 else 0x0e30#32) ∧ c.regs.X2 = c2Sp) := by
      rcases c6 with ⟨pc', ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
        gm, em, tr, pw⟩
      dsimp only at hnt6 hnp6 hpc6' hsp6 ⊢
      subst tr; subst pw; subst pc'; subst hsp6
      let c6' : BioCoreState :=
        ⟨0x0e14#32, ⟨x1, c2Sp, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
         gm, em, false, none⟩
      have hB := coreIoExec_of_slBlock4 2 6 0x0e14 c2BarPrepOps c6' im4 []
        c2Drv_dec2.2.2.2.2.2.2.2.2.2.1 hld4 rfl rfl rfl (by
          dsimp only [SLBlock4Pre, c2BarPrepOps, Mini4Pre, execMini4, getSReg, setSReg,
            BioRegs.get, BioRegs.set, c6']
          rw [show (128 : Int64).toBitVec.setWidth 32 = 128#32 from rfl]
          exact ⟨c2_local_ok 128 (by decide) (by decide), trivial, trivial, trivial, trivial,
            c2_stack_ok 128 (by decide) (by decide), trivial⟩)
      dsimp only [evalSLBlock4, c2BarPrepOps, execMini4, evalImmOp4, getSReg, setSReg,
        BioRegs.get, BioRegs.set, c6'] at hB
      rcases hB with ⟨hexB, hldB, _, _, _⟩
      simp only [show (128 : Int64).toBitVec.setWidth 32 = 128#32 from rfl, hpk_4,
        show (6 : Int64).toBitVec.setWidth 32 = 6#32 from rfl,
        show (510 : Int64).toBitVec.setWidth 32 = 0x1fe#32 from rfl,
        show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero,
        show (0x0e14#32 : BitVec 32) + 4#32 = 0x0e18#32 by decide,
        show (0x0e18#32 : BitVec 32) + 4#32 = 0x0e1c#32 by decide,
        show (0x0e1c#32 : BitVec 32) + 4#32 = 0x0e20#32 by decide,
        show (0x0e20#32 : BitVec 32) + 4#32 = 0x0e24#32 by decide,
        show (0x0e24#32 : BitVec 32) + 4#32 = 0x0e28#32 by decide,
        show (0x0e28#32 : BitVec 32) + 2#32 = 0x0e2a#32 by decide] at hexB hldB
      let nextPk := (drvPackedWord iter ^^^ 0x1fe#32) + (-512 : Int64).toBitVec.setWidth 32
      let im5 := im4.writeWord ((c2Sp + 128#32).extractLsb' 2 10) nextPk
      let cB : BioCoreState :=
        ⟨0x0e2a#32, ⟨x1, c2Sp, x3, x4, x5, x6, x7, x8, x9, nextPk, x11,
          drvPackedWord iter &&& 6#32, drvPackedWord iter ^^^ 0x1fe#32, x14, x15⟩,
         gm, drvPackedWord iter &&& 6#32, false, none⟩
      have hcB_em : cB.eventMask = c2BarWaitMask iter := hpSt.2.1
      have hEWb := coreIoExec_evWait4 2 0x0e2a .x11 2 0x0e2c#32 cB im5
        c2Drv_dec2.2.2.2.2.2.2.2.2.2.2.1 (by decide)
        (by rw [hcB_em]; unfold c2BarWaitMask; split <;> decide) hldB rfl rfl rfl
      rw [hcB_em] at hEWb
      have hEWb' : CoreIoExec 2 [(0x0e2a#32, .evWait (c2BarWaitMask iter))]
          (fun c im => c = cB ∧ im = im5)
          (fun c im => ∃ v, c = { setSReg cB .x11 v with pc := 0x0e2c#32 } ∧ im = im5) :=
        hEWb.conseq (fun _ _ h => h) (fun c im ⟨⟨v, hv⟩, hi⟩ => ⟨v, hv, hi⟩)
      have hAfterBar : ∀ v : BitVec 32,
          let cW2 : BioCoreState := { setSReg cB .x11 v with pc := 0x0e2c#32 }
          CoreIoExec 2 [(0x0e2c#32, .pure)]
            (fun c im => c = cW2 ∧ im = im5)
            (fun c im =>
              coreImemLoaded 2 im ∧
              readWords im c2Sp 8 = rd.next.x3 ∧
              readWords im (c2Sp + 64#32) 8 = u' ∧
              (0 < iter → im.readWord ((c2Sp + 128#32).extractLsb' 2 10) = drvPackedWord (iter -
                1)) ∧
              c.trapped = false ∧ c.pendingWb = none ∧
              c.pc = (if 0 < iter then 0x0d78#32 else 0x0e30#32) ∧ c.regs.X2 = c2Sp) := by
        intro v
        let cW2 : BioCoreState := { setSReg cB .x11 v with pc := 0x0e2c#32 }
        have hBr := coreIoExec_branch4_tgt 2 0x0e2c 3 .x10 .x0 (-180) 4 0x0d78#32 0x0e30#32
          cW2 im5 c2Drv_dec2.2.2.2.2.2.2.2.2.2.2.2 (by decide) (by decide) hldB rfl rfl rfl
        have hcondB : (!((getSReg cW2 .x10).slt (getSReg cW2 .x0))) = !decide (iter = 0) := by
          dsimp only [getSReg, BioRegs.get, cW2, cB, setSReg, BioRegs.set, nextPk]
          rw [hpSt.2.2.2]
        refine hBr.conseq (fun _ _ h => h) ?_
        rintro cF imF ⟨hcEq, himEq⟩
        rw [hcEq, himEq]
        have hag5 : imemAgreeOutside im4 im5 1020 1021 :=
          imemAgreeOutside_writeWord (by decide) (by decide) _
        refine ⟨hldB, ?_, ?_, ?_, rfl, rfl, ?_, rfl⟩
        · rw [drv_readWords_eq_of_agree (by decide) (by decide) hag5 (by decide)]; exact hrd4
        · rw [drv_readWords_eq_of_agree (by decide) (by decide) hag5 (by decide), hx1_4]
        · intro hpos
          rw [drv_wr_eq _ _ _ _ rfl]
          exact hpSt.2.2.1 hpos
        · simp only [hcondB]
          by_cases hz : iter = 0
          · subst hz; simp
          · simp [hz, show 0 < iter by omega]
      have hBarTail := coreIoExec_exists_left hAfterBar
      have hcB := hexB.trans (hEWb'.trans hBarTail)
      simpa only [List.cons_append, List.nil_append, List.append_assoc] using hcB
    have he3R' : CoreIoExec 2
        (mul3RowsTr 0x0574 2 1 (rd.tSq.getD 2 0#32) (rd.tSq.getD 3 0#32) (rd.tSq.getD 4 0#32)
          rd.rMid)
        (fun c im => c = cJ3 ∧ im = im4) (fun c im => c = c6 ∧ im = im4) := he3R
    have hAll2 :=
      hJA.trans (heAdd.trans (heSqr.trans (hP3'.trans (hJ3.trans (he3R'.trans hBarStep)))))
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using hAll2
  have hTail := coreIoExec_exists_left hAfterAa
  have hFull := hPM'.trans (heSw.trans (hPS'.trans (hJS.trans (heSub'.trans (hPMul'.trans
    (hJM.trans (heMul.trans (hWA'.trans (hEW'.trans hTail)))))))))
  simpa only [c2RoundTr, List.append_assoc, List.cons_append, List.nil_append] using hFull

public theorem c2_ladder_loop_exec (k' u' : List (BitVec 32)) (hu : u'.length = 8) :
    ∀ (n : Nat), n ≤ 255 →
    ∀ (st : Ladder4State),
      st.x2.length = 8 → st.z2.length = 8 → st.x3.length = 8 → st.z3.length = 8 →
      CoreIoExec 2 (c2LadderLoopTr k' u' n st)
        (fun c im =>
          coreImemLoaded 2 im ∧
          readWords im c2Sp 8 = st.x3 ∧
          readWords im (c2Sp + 64#32) 8 = u' ∧
          (0 < n → im.readWord ((c2Sp + 128#32).extractLsb' 2 10) = drvPackedWord (n - 1)) ∧
          c.trapped = false ∧ c.pendingWb = none ∧
          c.pc = (if 0 < n then 0x0d78#32 else 0x0e30#32) ∧ c.regs.X2 = c2Sp)
        (fun c im =>
          let stF := ladder4Loop k' u' n st
          coreImemLoaded 2 im ∧
          readWords im c2Sp 8 = stF.x3 ∧
          readWords im (c2Sp + 64#32) 8 = u' ∧
          c.trapped = false ∧ c.pendingWb = none ∧
          c.pc = 0x0e30#32 ∧ c.regs.X2 = c2Sp) := by
  intro n
  induction n with
  | zero =>
    intro _ st _ _ _ _
    exact (CoreIoExec.nil fun _ _ h => h).conseq (fun _ _ h => h)
      (fun _ _ ⟨h1, h2, h3, _, h5, h6, h7, h8⟩ => ⟨h1, h2, h3, h5, h6, by simpa using h7, h8⟩)
  | succ m ih =>
    intro hle st hx2 hz2 hx3 hz3
    have hl := drv_ladder4Round_lens hu (kt := scalarBitMask k' m) hx2 hz2 hx3 hz3
    have hStep := coreIoExec_of_forall (P := fun c im =>
        coreImemLoaded 2 im ∧ readWords im c2Sp 8 = st.x3 ∧
        readWords im (c2Sp + 64#32) 8 = u' ∧
        (0 < m + 1 → im.readWord ((c2Sp + 128#32).extractLsb' 2 10) = drvPackedWord (m + 1 - 1)) ∧
        c.trapped = false ∧ c.pendingWb = none ∧
        c.pc = (if 0 < m + 1 then 0x0d78#32 else 0x0e30#32) ∧ c.regs.X2 = c2Sp)
      fun c0 im0 ⟨hld, hx3M, hx1M, hpkM, hnt, hnp, hpc, hsp⟩ =>
      c2_round_exec m (by omega) u' hu (scalarBitMask k' m) st hx2 hz2 hx3 hz3
        c0 im0 hld hnt hnp (by simpa using hpc) hsp hx3M hx1M (hpkM (Nat.succ_pos m))
    have hRest := ih (by omega) (ladder4Round u' (scalarBitMask k' m) st).next
      hl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      hl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    exact hStep.trans hRest

/-! ## 5. Core 2 Final Cswap + `.Lc2_e0` Load + SafeGCD 20 Rounds + Full Driver -/

public theorem c2_fin_cswap_e0_exec (x3 x2 : List (BitVec 32))
    (h3 : x3.length = 8) (h2 : x2.length = 8)
    (c0 : BioCoreState) (im0 : Imem)
    (hload : coreImemLoaded 2 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x0e30#32) (hsp : c0.regs.X2 = c2Sp)
    (hx3M : readWords im0 c2Sp 8 = x3) :
    ∃ (c1 : BioCoreState) (im1 : Imem),
      CoreIoExec 2 (c2FinalCswapAndE0Tr x3 x2)
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im1) ∧
      coreImemLoaded 2 im1 ∧
      readWords im1 c2Sp 8 = List.replicate 8 0#32 ∧
      readWords im1 (c2Sp + 32#32) 8 = e0Words ∧
      im1.readWord ((c2Sp + 64#32).extractLsb' 2 10) = 19#32 ∧
      c1.trapped = false ∧ c1.pendingWb = none ∧
      c1.pc = 0x0e60#32 ∧ c1.regs.X2 = c2Sp := by
  rcases x3 with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7,
    _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    (try simp at h3; done)
  rcases x2 with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7,
    _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    (try simp at h2; done)
  have hH := coreIoExec_of_slBlock4 2 2 0x0e30 c2FinSwHeadOps c0 im0 [] c2Drv_dec3.1
    hload hnt hnp hpc (by dsimp [SLBlock4Pre, c2FinSwHeadOps, Mini4Pre]; exact ⟨trivial, trivial,
      trivial⟩)
  let cH := (evalSLBlock4 c2FinSwHeadOps c0 im0 []).1
  have hH' : CoreIoExec 2 [(0x0e30#32, .pure), (0x0e32#32, .pure)]
      (fun c im => c = c0 ∧ im = im0) (fun c im => c = cH ∧ im = im0) := hH.1
  have hswStep : ∀ (k : Nat) (hk : k < 8) (w3 w2 : BitVec 32) (cA : BioCoreState) (imA : Imem),
      coreImemLoaded 2 imA → cA.trapped = false → cA.pendingWb = none →
      cA.pc = 0x0e34#32 → cA.regs.X2 = c2Sp →
      cA.regs.X10 = c2Sp + BitVec.ofNat 32 (4 * k) → cA.regs.X11 = BitVec.ofNat 32 (8 - k) →
      imA.readWord ((c2Sp + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10) = w3 →
      ∃ (cB : BioCoreState) (imB : Imem),
        CoreIoExec 2
          [(0x0e34#32, .pure), (0x0e36#32, .fifoPush 0 w3), (0x0e38#32, .fifoPop 2 w2),
           (0x0e3a#32, .pure), (0x0e3e#32, .pure), (0x0e40#32, .pure), (0x0e42#32, .pure)]
          (fun c im => c = cA ∧ im = imA) (fun c im => c = cB ∧ im = imB) ∧
        coreImemLoaded 2 imB ∧
        imB.readWord ((c2Sp + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10) = 0#32 ∧
        (∀ idx : BitVec 10, idx ≠ (c2Sp + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10 →
          imB.readWord idx = imA.readWord idx) ∧
        cB.trapped = false ∧ cB.pendingWb = none ∧
        cB.pc = (if k < 7 then 0x0e34#32 else 0x0e44#32) ∧ cB.regs.X2 = c2Sp ∧
        cB.regs.X10 = c2Sp + BitVec.ofNat 32 (4 * (k + 1)) ∧
        cB.regs.X11 = BitVec.ofNat 32 (8 - (k + 1)) := by
    intro k hk w3 w2 cA imA hldA hntA hnpA hpcA hspA hx10A hx11A hrdA
    rcases cA with ⟨pc', ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
      gm, em, tr, pw⟩
    dsimp only at hntA hnpA hpcA hspA hx10A hx11A ⊢
    subst tr; subst pw; subst pc'; subst hspA; subst hx10A; subst hx11A
    let cA' : BioCoreState :=
      ⟨0x0e34#32, ⟨x1, c2Sp, x3, x4, x5, x6, x7, x8, x9, c2Sp + BitVec.ofNat 32 (4 * k),
        BitVec.ofNat 32 (8 - k), x12, x13, x14, x15⟩, gm, em, false, none⟩
    have h0 : c2Sp + BitVec.ofNat 32 (4 * k) + (0 : Int64).toBitVec.setWidth 32 =
        c2Sp + BitVec.ofNat 32 (4 * k) := by
      rw [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]
    have hB := coreIoExec_of_slBlock4 2 6 0x0e34 c2FinSwBodyOps cA' imA [w2] c2Drv_dec3.2.1
      hldA rfl rfl rfl (by
        dsimp only [SLBlock4Pre, c2FinSwBodyOps, Mini4Pre, execMini4, getSReg, setSReg, BioRegs.get,
          BioRegs.set, cA']
        rw [h0]
        exact ⟨c2_local_ok (4 * k) (by omega) (by omega), trivial, List.cons_ne_nil _ _,
          c2_stack_ok (4 * k) (by omega) (by omega), trivial, trivial, trivial⟩)
    dsimp only [evalSLBlock4, c2FinSwBodyOps, execMini4, evalImmOp4, getSReg, setSReg,
      BioRegs.get, BioRegs.set, cA'] at hB
    have hx10' := c2_ofs_add 0 k (by omega)
    simp only [Nat.zero_add] at hx10'
    rcases hB with ⟨hexB, hldB, _, _, _⟩
    simp only [List.headD_cons, c2_ofs_add0, hrdA, hx10', c2_dec8 k hk,
      show (0x0e34#32 : BitVec 32) + 2#32 = 0x0e36#32 by decide,
      show (0x0e36#32 : BitVec 32) + 2#32 = 0x0e38#32 by decide,
      show (0x0e38#32 : BitVec 32) + 2#32 = 0x0e3a#32 by decide,
      show (0x0e3a#32 : BitVec 32) + 4#32 = 0x0e3e#32 by decide,
      show (0x0e3e#32 : BitVec 32) + 2#32 = 0x0e40#32 by decide,
      show (0x0e40#32 : BitVec 32) + 2#32 = 0x0e42#32 by decide] at hexB hldB
    let imM := imA.writeWord ((c2Sp + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10) 0#32
    let cM : BioCoreState :=
      ⟨0x0e42#32, ⟨x1, c2Sp, x3, x4, x5, x6, x7, x8, x9, c2Sp + BitVec.ofNat 32 (4 * (k + 1)),
        BitVec.ofNat 32 (8 - (k + 1)), x12, x13, w2, x15⟩, gm, em, false, none⟩
    have hBr := coreIoExec_branch4_tgt 2 0x0e42 1 .x11 .x0 (-14) 2 0x0e34#32 0x0e44#32
      cM imM c2Drv_dec3.2.2.1 (by decide) (by decide) hldB rfl rfl rfl
    have hcond : (getSReg cM .x11 != getSReg cM .x0) = decide (k < 7) := c2_bne_dec8 k hk
    have hBr' : CoreIoExec 2 [(0x0e42#32, .pure)] (fun c im => c = cM ∧ im = imM)
        (fun c im => c = { cM with pc := if decide (k < 7) then 0x0e34#32 else 0x0e44#32 } ∧
          im = imM) :=
      hBr.conseq (fun _ _ h => h) (fun c im ⟨hc, hi⟩ => ⟨by simpa only [hcond] using hc, hi⟩)
    have hc := hexB.trans hBr'
    simp only [List.cons_append, List.nil_append] at hc
    refine ⟨_, imM, hc, hldB, drv_wr_eq _ _ _ _ rfl, ?_, rfl, rfl, ?_, rfl, rfl, rfl⟩
    · intro idx hne
      exact drv_wr_ne _ _ _ _ (by simpa [beq_eq_false_iff_ne] using hne)
    · by_cases h7 : k < 7 <;> simp [h7]
  simp only [readWords, BitVec.add_assoc, List.cons.injEq, and_true] at hx3M
  rcases hx3M with ⟨hr0, hr1, hr2, hr3, hr4, hr5, hr6, hr7⟩
  have hpcH : cH.pc = 0x0e34#32 := by
    dsimp only [cH, evalSLBlock4, c2FinSwHeadOps, execMini4]; rw [hpc]; decide
  have hspH : cH.regs.X2 = c2Sp := by
    dsimp only [cH, evalSLBlock4, c2FinSwHeadOps, execMini4, setSReg, BioRegs.set]; exact hsp
  have hx10H : cH.regs.X10 = c2Sp + BitVec.ofNat 32 (4 * 0) := by
    dsimp only [cH, evalSLBlock4, c2FinSwHeadOps, execMini4, evalBinOp4, getSReg, setSReg,
      BioRegs.get, BioRegs.set]; rw [hsp]; decide
  have hx11H : cH.regs.X11 = BitVec.ofNat 32 (8 - 0) := by
    dsimp only [cH, evalSLBlock4, c2FinSwHeadOps, execMini4, evalImmOp4, getSReg, setSReg,
      BioRegs.get, BioRegs.set]; decide
  rcases hswStep 0 (by decide) a0 b0 cH im0 hH.2.1 hH.2.2.2.1 hH.2.2.2.2 hpcH hspH hx10H hx11H
    (by simpa using hr0) with
    ⟨c1, im1, hs0, hld1, hd0, hag1, hnt1, hnp1, hpc1, hsp1, hx101, hx111⟩
  rcases hswStep 1 (by decide) a1 b1 c1 im1 hld1 hnt1 hnp1 (by simpa using hpc1) hsp1 hx101 hx111
    (by rw [hag1 _ (by decide)]; exact hr1) with
    ⟨c2, im2, hs1, hld2, hd1, hag2, hnt2, hnp2, hpc2, hsp2, hx102, hx112⟩
  rcases hswStep 2 (by decide) a2 b2 c2 im2 hld2 hnt2 hnp2 (by simpa using hpc2) hsp2 hx102 hx112
    (by rw [hag2 _ (by decide), hag1 _ (by decide)]; exact hr2) with
    ⟨c3, im3, hs2, hld3, hd2, hag3, hnt3, hnp3, hpc3, hsp3, hx103, hx113⟩
  rcases hswStep 3 (by decide) a3 b3 c3 im3 hld3 hnt3 hnp3 (by simpa using hpc3) hsp3 hx103 hx113
    (by rw [hag3 _ (by decide), hag2 _ (by decide), hag1 _ (by decide)]; exact hr3) with
    ⟨c4, im4, hs3, hld4, hd3, hag4, hnt4, hnp4, hpc4, hsp4, hx104, hx114⟩
  rcases hswStep 4 (by decide) a4 b4 c4 im4 hld4 hnt4 hnp4 (by simpa using hpc4) hsp4 hx104 hx114
    (by rw [hag4 _ (by decide), hag3 _ (by decide), hag2 _ (by decide),
      hag1 _ (by decide)]; exact hr4) with
    ⟨c5, im5, hs4, hld5, hd4, hag5, hnt5, hnp5, hpc5, hsp5, hx105, hx115⟩
  rcases hswStep 5 (by decide) a5 b5 c5 im5 hld5 hnt5 hnp5 (by simpa using hpc5) hsp5 hx105 hx115
    (by rw [hag5 _ (by decide), hag4 _ (by decide), hag3 _ (by decide), hag2 _ (by decide),
      hag1 _ (by decide)]; exact hr5) with
    ⟨c6, im6, hs5, hld6, hd5, hag6, hnt6, hnp6, hpc6, hsp6, hx106, hx116⟩
  rcases hswStep 6 (by decide) a6 b6 c6 im6 hld6 hnt6 hnp6 (by simpa using hpc6) hsp6 hx106 hx116
    (by rw [hag6 _ (by decide), hag5 _ (by decide), hag4 _ (by decide), hag3 _ (by decide),
      hag2 _ (by decide), hag1 _ (by decide)]; exact hr6) with
    ⟨c7, im7, hs6, hld7, hd6, hag7, hnt7, hnp7, hpc7, hsp7, hx107, hx117⟩
  rcases hswStep 7 (by decide) a7 b7 c7 im7 hld7 hnt7 hnp7 (by simpa using hpc7) hsp7 hx107 hx117
    (by rw [hag7 _ (by decide), hag6 _ (by decide), hag5 _ (by decide), hag4 _ (by decide),
      hag3 _ (by decide), hag2 _ (by decide), hag1 _ (by decide)]; exact hr7) with
    ⟨c8, im8, hs7, hld8, hd7, hag8, hnt8, hnp8, hpc8, hsp8, _, _⟩
  have hd8 : readWords im8 c2Sp 8 = List.replicate 8 0#32 := by
    simp only [readWords, BitVec.add_assoc, List.replicate, List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hd7⟩
    · rw [hag8 _ (by decide), hag7 _ (by decide), hag6 _ (by decide), hag5 _ (by decide),
        hag4 _ (by decide), hag3 _ (by decide), hag2 _ (by decide)]
      simpa only [show BitVec.ofNat 32 (4 * 0) = 0#32 from rfl, BitVec.add_zero] using hd0
    · rw [hag8 _ (by decide), hag7 _ (by decide), hag6 _ (by decide), hag5 _ (by decide),
        hag4 _ (by decide), hag3 _ (by decide)]; exact hd1
    · rw [hag8 _ (by decide), hag7 _ (by decide), hag6 _ (by decide), hag5 _ (by decide),
        hag4 _ (by decide)]; exact hd2
    · rw [hag8 _ (by decide), hag7 _ (by decide), hag6 _ (by decide), hag5 _ (by decide)]
      exact hd3
    · rw [hag8 _ (by decide), hag7 _ (by decide), hag6 _ (by decide)]; exact hd4
    · rw [hag8 _ (by decide), hag7 _ (by decide)]; exact hd5
    · rw [hag8 _ (by decide)]; exact hd6
  -- Load `.Lc2_e0` (`0x0e44..0x0e5a`)
  have hpc8' : c8.pc = 0x0e44#32 := by simpa using hpc8
  have hEH := coreIoExec_of_slBlock4 2 4 0x0e44 c2E0HeadOps c8 im8 [] c2Drv_dec3.2.2.2.1
    hld8 hnt8 hnp8 hpc8'
    (by dsimp [SLBlock4Pre, c2E0HeadOps, Mini4Pre]; exact ⟨trivial, trivial, trivial, trivial,
      trivial⟩)
  let cEH := (evalSLBlock4 c2E0HeadOps c8 im8 []).1
  have hEH' : CoreIoExec 2
      [(0x0e44#32, .pure), (0x0e48#32, .pure), (0x0e4c#32, .pure), (0x0e4e#32, .pure)]
      (fun c im => c = c8 ∧ im = im8) (fun c im => c = cEH ∧ im = im8) := hEH.1
  have he0Step : ∀ (k : Nat) (hk : k < 8) (cA : BioCoreState) (imA : Imem),
      coreImemLoaded 2 imA → cA.trapped = false → cA.pendingWb = none →
      cA.pc = 0x0e50#32 → cA.regs.X2 = c2Sp →
      cA.regs.X10 = 0x0efc#32 + BitVec.ofNat 32 (4 * k) →
      cA.regs.X11 = c2Sp + BitVec.ofNat 32 (32 + 4 * k) →
      cA.regs.X12 = BitVec.ofNat 32 (8 - k) →
      ∃ (cB : BioCoreState) (imB : Imem),
        CoreIoExec 2
          [(0x0e50#32, .pure), (0x0e52#32, .pure), (0x0e54#32, .pure),
           (0x0e56#32, .pure), (0x0e58#32, .pure), (0x0e5a#32, .pure)]
          (fun c im => c = cA ∧ im = imA) (fun c im => c = cB ∧ im = imB) ∧
        coreImemLoaded 2 imB ∧
        imB.readWord ((c2Sp + BitVec.ofNat 32 (32 + 4 * k)).extractLsb' 2 10) =
          e0Words.getD k 0#32 ∧
        (∀ idx : BitVec 10, idx ≠ (c2Sp + BitVec.ofNat 32 (32 + 4 * k)).extractLsb' 2 10 →
          imB.readWord idx = imA.readWord idx) ∧
        cB.trapped = false ∧ cB.pendingWb = none ∧
        cB.pc = (if k < 7 then 0x0e50#32 else 0x0e5c#32) ∧ cB.regs.X2 = c2Sp ∧
        cB.regs.X10 = 0x0efc#32 + BitVec.ofNat 32 (4 * (k + 1)) ∧
        cB.regs.X11 = c2Sp + BitVec.ofNat 32 (32 + 4 * (k + 1)) ∧
        cB.regs.X12 = BitVec.ofNat 32 (8 - (k + 1)) := by
    intro k hk cA imA hldA hntA hnpA hpcA hspA hx10A hx11A hx12A
    rcases cA with ⟨pc', ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
      gm, em, tr, pw⟩
    dsimp only at hntA hnpA hpcA hspA hx10A hx11A hx12A ⊢
    subst tr; subst pw; subst pc'; subst hspA; subst hx10A; subst hx11A; subst hx12A
    let cA' : BioCoreState :=
      ⟨0x0e50#32, ⟨x1, c2Sp, x3, x4, x5, x6, x7, x8, x9, 0x0efc#32 + BitVec.ofNat 32 (4 * k),
        c2Sp + BitVec.ofNat 32 (32 + 4 * k), BitVec.ofNat 32 (8 - k), x13, x14, x15⟩,
       gm, em, false, none⟩
    have h0src : (0x0efc#32 : BitVec 32) + BitVec.ofNat 32 (4 * k) +
        (0 : Int64).toBitVec.setWidth 32 = 0x0efc#32 + BitVec.ofNat 32 (4 * k) := by
      rw [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]
    have h0dst : c2Sp + BitVec.ofNat 32 (32 + 4 * k) + (0 : Int64).toBitVec.setWidth 32 =
        c2Sp + BitVec.ofNat 32 (32 + 4 * k) := by
      rw [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]
    have hlocSrc : isLocalWordAddr (0x0efc#32 + BitVec.ofNat 32 (4 * k)) := by
      have ht : ((0x0efc#32 : BitVec 32) + BitVec.ofNat 32 (4 * k)).toNat = 0x0efc + 4 * k := by
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      exact ⟨by omega, by omega⟩
    have hB := coreIoExec_of_slBlock4 2 5 0x0e50 c2E0BodyOps cA' imA [] c2Drv_dec3.2.2.2.2.1
      hldA rfl rfl rfl (by
        dsimp only [SLBlock4Pre, c2E0BodyOps, Mini4Pre, execMini4, getSReg, setSReg, BioRegs.get,
          BioRegs.set, cA']
        rw [h0src, h0dst]
        exact ⟨hlocSrc, c2_stack_ok (32 + 4 * k) (by omega) (by omega), trivial, trivial,
          trivial, trivial⟩)
    dsimp only [evalSLBlock4, c2E0BodyOps, execMini4, evalImmOp4, getSReg, setSReg,
      BioRegs.get, BioRegs.set, cA'] at hB
    have he0Val : imA.readWord (((0x0efc#32 : BitVec 32) + BitVec.ofNat 32 (4 *
      k)).extractLsb' 2 10) =
        e0Words.getD k 0#32 := by
      have hall := c2_e0_words_loaded hldA
      have h1 := congrArg (fun l => l.getD k 0#32) hall
      rw [← h1]
      have hget : ∀ m : Nat, m < 8 →
          (readWords imA 0x0efc#32 8).getD m 0#32 =
            imA.readWord (((0x0efc#32 : BitVec 32) + BitVec.ofNat 32 (4 *
              m)).extractLsb' 2 10) := by
        intro m hm
        match m, hm with
        | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ =>
          simp only [readWords, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
            Option.getD_some]
          try exact congrArg imA.readWord (by decide)
      exact (hget k hk).symm
    have hx10' : (0x0efc#32 : BitVec 32) + BitVec.ofNat 32 (4 * k) +
      (4 : Int64).toBitVec.setWidth 32 =
        0x0efc#32 + BitVec.ofNat 32 (4 * (k + 1)) := by
      rw [BitVec.add_assoc]; apply congrArg (0x0efc#32 + ·); apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_add]; omega
    have hx11' : c2Sp + BitVec.ofNat 32 (32 + 4 * k) + (4 : Int64).toBitVec.setWidth 32 =
        c2Sp + BitVec.ofNat 32 (32 + 4 * (k + 1)) := by
      rw [BitVec.add_assoc]; apply congrArg (c2Sp + ·); apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_add]; omega
    have hx12' : BitVec.ofNat 32 (8 - k) + (-1 : Int64).toBitVec.setWidth 32 =
        BitVec.ofNat 32 (8 - (k + 1)) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      have : ((-1 : Int64).toBitVec.setWidth 32).toNat = 2 ^ 32 - 1 := by decide
      rw [this]; omega
    rcases hB with ⟨hexB, hldB, _, _, _⟩
    simp only [h0src, h0dst, he0Val, hx10', hx11', hx12',
      show (0x0e50#32 : BitVec 32) + 2#32 = 0x0e52#32 by decide,
      show (0x0e52#32 : BitVec 32) + 2#32 = 0x0e54#32 by decide,
      show (0x0e54#32 : BitVec 32) + 2#32 = 0x0e56#32 by decide,
      show (0x0e56#32 : BitVec 32) + 2#32 = 0x0e58#32 by decide,
      show (0x0e58#32 : BitVec 32) + 2#32 = 0x0e5a#32 by decide] at hexB hldB
    let imM := imA.writeWord ((c2Sp + BitVec.ofNat 32 (32 + 4 * k)).extractLsb' 2 10)
      (e0Words.getD k 0#32)
    let cM : BioCoreState :=
      ⟨0x0e5a#32, ⟨x1, c2Sp, x3, x4, x5, x6, x7, x8, x9,
        0x0efc#32 + BitVec.ofNat 32 (4 * (k + 1)),
        c2Sp + BitVec.ofNat 32 (32 + 4 * (k + 1)), BitVec.ofNat 32 (8 - (k + 1)),
        x13, e0Words.getD k 0#32, x15⟩, gm, em, false, none⟩
    have hBr := coreIoExec_branch4_tgt 2 0x0e5a 1 .x12 .x0 (-10) 2 0x0e50#32 0x0e5c#32
      cM imM c2Drv_dec3.2.2.2.2.2.1 (by decide) (by decide) hldB rfl rfl rfl
    have hcond : (getSReg cM .x12 != getSReg cM .x0) = decide (k < 7) := c2_bne_dec8 k hk
    have hBr' : CoreIoExec 2 [(0x0e5a#32, .pure)] (fun c im => c = cM ∧ im = imM)
        (fun c im => c = { cM with pc := if decide (k < 7) then 0x0e50#32 else 0x0e5c#32 } ∧
          im = imM) :=
      hBr.conseq (fun _ _ h => h) (fun c im ⟨hc, hi⟩ => ⟨by simpa only [hcond] using hc, hi⟩)
    have hc := hexB.trans hBr'
    simp only [List.cons_append, List.nil_append] at hc
    refine ⟨_, imM, hc, hldB, drv_wr_eq _ _ _ _ rfl, ?_, rfl, rfl, ?_, rfl, rfl, rfl, rfl⟩
    · intro idx hne
      exact drv_wr_ne _ _ _ _ (by simpa [beq_eq_false_iff_ne] using hne)
    · by_cases h7 : k < 7 <;> simp [h7]
  have hpcEH : cEH.pc = 0x0e50#32 := by
    dsimp only [cEH, evalSLBlock4, c2E0HeadOps, execMini4]; rw [hpc8']; decide
  have hspEH : cEH.regs.X2 = c2Sp := by
    dsimp only [cEH, evalSLBlock4, c2E0HeadOps, execMini4, setSReg, BioRegs.set]; exact hsp8
  have hx10EH : cEH.regs.X10 = 0x0efc#32 + BitVec.ofNat 32 (4 * 0) := by
    dsimp only [cEH, evalSLBlock4, c2E0HeadOps, execMini4, evalImmOp4, getSReg, setSReg,
      BioRegs.get, BioRegs.set]; rw [hpc8']; decide
  have hx11EH : cEH.regs.X11 = c2Sp + BitVec.ofNat 32 (32 + 4 * 0) := by
    dsimp only [cEH, evalSLBlock4, c2E0HeadOps, execMini4, evalImmOp4, getSReg, setSReg,
      BioRegs.get, BioRegs.set]; rw [hsp8]; decide
  have hx12EH : cEH.regs.X12 = BitVec.ofNat 32 (8 - 0) := by
    dsimp only [cEH, evalSLBlock4, c2E0HeadOps, execMini4, evalImmOp4, getSReg, setSReg,
      BioRegs.get, BioRegs.set]; decide
  rcases he0Step 0 (by decide) cEH im8 hEH.2.1 hEH.2.2.2.1 hEH.2.2.2.2 hpcEH hspEH hx10EH hx11EH
    hx12EH with
    ⟨e1, jm1, hf0, jld1, he0_0, jag1, jnt1, jnp1, jpc1, jsp1, jx101, jx111, jx121⟩
  rcases he0Step 1 (by decide) e1 jm1 jld1 jnt1 jnp1 (by simpa using jpc1) jsp1 jx101 jx111 jx121
    with
    ⟨e2, jm2, hf1, jld2, he0_1, jag2, jnt2, jnp2, jpc2, jsp2, jx102, jx112, jx122⟩
  rcases he0Step 2 (by decide) e2 jm2 jld2 jnt2 jnp2 (by simpa using jpc2) jsp2 jx102 jx112 jx122
    with
    ⟨e3, jm3, hf2, jld3, he0_2, jag3, jnt3, jnp3, jpc3, jsp3, jx103, jx113, jx123⟩
  rcases he0Step 3 (by decide) e3 jm3 jld3 jnt3 jnp3 (by simpa using jpc3) jsp3 jx103 jx113 jx123
    with
    ⟨e4, jm4, hf3, jld4, he0_3, jag4, jnt4, jnp4, jpc4, jsp4, jx104, jx114, jx124⟩
  rcases he0Step 4 (by decide) e4 jm4 jld4 jnt4 jnp4 (by simpa using jpc4) jsp4 jx104 jx114 jx124
    with
    ⟨e5, jm5, hf4, jld5, he0_4, jag5, jnt5, jnp5, jpc5, jsp5, jx105, jx115, jx125⟩
  rcases he0Step 5 (by decide) e5 jm5 jld5 jnt5 jnp5 (by simpa using jpc5) jsp5 jx105 jx115 jx125
    with
    ⟨e6, jm6, hf5, jld6, he0_5, jag6, jnt6, jnp6, jpc6, jsp6, jx106, jx116, jx126⟩
  rcases he0Step 6 (by decide) e6 jm6 jld6 jnt6 jnp6 (by simpa using jpc6) jsp6 jx106 jx116 jx126
    with
    ⟨e7, jm7, hf6, jld7, he0_6, jag7, jnt7, jnp7, jpc7, jsp7, jx107, jx117, jx127⟩
  rcases he0Step 7 (by decide) e7 jm7 jld7 jnt7 jnp7 (by simpa using jpc7) jsp7 jx107 jx117 jx127
    with
    ⟨e8, jm8, hf7, jld8, he0_7, jag8, jnt8, jnp8, jpc8, jsp8, _, _, _⟩
  have hpcE8 : e8.pc = 0x0e5c#32 := by simpa using jpc8
  rcases e8 with ⟨pe8, ⟨z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15⟩,
    gme, eme, tre, pwe⟩
  dsimp only at jnt8 jnp8 hpcE8 jsp8 hf7 ⊢
  subst tre; subst pwe; subst pe8; subst jsp8
  let e8' : BioCoreState :=
    ⟨0x0e5c#32, ⟨z1, c2Sp, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15⟩,
     gme, eme, false, none⟩
  have hR := coreIoExec_of_slBlock4 2 2 0x0e5c c2SgInitRemOps e8' jm8 [] c2Drv_dec3.2.2.2.2.2.2
    jld8 rfl rfl rfl (by
      dsimp only [SLBlock4Pre, c2SgInitRemOps, Mini4Pre, execMini4, getSReg, setSReg, BioRegs.get,
        BioRegs.set, e8']
      exact ⟨trivial, c2_stack_ok 64 (by decide) (by decide), trivial⟩)
  have hR' : CoreIoExec 2 [(0x0e5c#32, .pure), (0x0e5e#32, .pure)]
      (fun c im => c = e8' ∧ im = jm8)
      (fun c im => c = (evalSLBlock4 c2SgInitRemOps e8' jm8 []).1 ∧
        im = (evalSLBlock4 c2SgInitRemOps e8' jm8 []).2.1) := hR.1
  have hAll := hH'.trans (hs0.trans (hs1.trans (hs2.trans (hs3.trans (hs4.trans (hs5.trans
    (hs6.trans (hs7.trans (hEH'.trans (hf0.trans (hf1.trans (hf2.trans (hf3.trans (hf4.trans
      (hf5.trans (hf6.trans (hf7.trans hR')))))))))))))))))
  have hAll' : CoreIoExec 2 (c2FinalCswapAndE0Tr [a0, a1, a2, a3, a4, a5, a6, a7]
      [b0, b1, b2, b3, b4, b5, b6, b7])
      (fun c im => c = c0 ∧ im = im0)
      (fun c im => c = (evalSLBlock4 c2SgInitRemOps e8' jm8 []).1 ∧
        im = (evalSLBlock4 c2SgInitRemOps e8' jm8 []).2.1) := by
    simpa only [c2FinalCswapAndE0Tr, List.zipWith, List.replicate, List.flatten, List.append_eq,
      List.cons_append, List.nil_append, List.append_assoc] using hAll
  dsimp only [evalSLBlock4, c2SgInitRemOps, execMini4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set, e8'] at hAll' hR
  have hjagAll : imemAgreeOutside im8 jm8 (c2Sp.toNat / 4 + 8) (c2Sp.toNat / 4 + 16) := by
    intro idx hidx
    have hne := c2_idx_ne 32 (c2Sp.toNat / 4 + 8) (c2Sp.toNat / 4 + 16) rfl rfl
      (by decide) (by decide) idx hidx
    rw [jag8 _ (hne 7 (by decide)), jag7 _ (hne 6 (by decide)), jag6 _ (hne 5 (by decide)),
      jag5 _ (hne 4 (by decide)), jag4 _ (hne 3 (by decide)), jag3 _ (hne 2 (by decide)),
      jag2 _ (hne 1 (by decide)), jag1 _ (hne 0 (by decide))]
  have heJm8 : readWords jm8 (c2Sp + 32#32) 8 = e0Words := by
    simp only [readWords, BitVec.add_assoc, e0Words, List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, he0_7⟩
    · rw [jag8 _ (by decide), jag7 _ (by decide), jag6 _ (by decide), jag5 _ (by decide),
        jag4 _ (by decide), jag3 _ (by decide), jag2 _ (by decide)]; exact he0_0
    · rw [jag8 _ (by decide), jag7 _ (by decide), jag6 _ (by decide), jag5 _ (by decide),
        jag4 _ (by decide), jag3 _ (by decide)]; exact he0_1
    · rw [jag8 _ (by decide), jag7 _ (by decide), jag6 _ (by decide), jag5 _ (by decide),
        jag4 _ (by decide)]; exact he0_2
    · rw [jag8 _ (by decide), jag7 _ (by decide), jag6 _ (by decide), jag5 _ (by decide)]
      exact he0_3
    · rw [jag8 _ (by decide), jag7 _ (by decide), jag6 _ (by decide)]; exact he0_4
    · rw [jag8 _ (by decide), jag7 _ (by decide)]; exact he0_5
    · rw [jag8 _ (by decide)]; exact he0_6
  have hagR : imemAgreeOutside jm8
      (jm8.writeWord ((c2Sp + (64 : Int64).toBitVec.setWidth 32).extractLsb' 2 10)
        (0#32 + (19 : Int64).toBitVec.setWidth 32))
      1004 1005 := imemAgreeOutside_writeWord (by decide) (by decide) _
  refine ⟨_, _, hAll', hR.2.1,
    by rw [drv_readWords_eq_of_agree (by decide) (by decide) hagR (by decide),
      drv_readWords_eq_of_agree (by decide) (by decide) hjagAll (by decide), hd8],
    by rw [drv_readWords_eq_of_agree (by decide) (by decide) hagR (by decide), heJm8],
    drv_wr_eq _ _ _ _ (by decide), rfl, rfl, by dsimp only; decide, rfl⟩


end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio
