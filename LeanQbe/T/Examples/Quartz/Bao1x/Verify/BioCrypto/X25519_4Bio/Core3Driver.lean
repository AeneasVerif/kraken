/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio.DriverHelpers
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio.SharedSubs
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio.FusedAddSub2
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio.FusedMul
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio.FusedSqr
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio.SplitMulLo2
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio.StepEngine

/-!
# Core 3 Full-Program `CoreIoExec` Driver (`X25519_4Bio.Core3Driver`)

Proves the complete instruction-by-instruction `CoreIoExec 3` trace of `x25519_4core_c3` from
`BioCoreState.init` (`pc = 0x0000`) through `_start`, `main` init, all 255 Montgomery ladder
rounds, final `cswap(z3, z2)`, to the permanent park loop `.Lc3_done` (`pc = 0x0f3c`),
plus exact secret-independent PC-trace equivalence (`c3FullTr_pcs`). Zero Kraken types exported.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
  (readWords imemAgreeOutside imemAgreeOutside_writeWord readWords_eq_of_agreeOutside
   getSReg setSReg)

@[expose] public section

/-! ## 1. Core 3 Exact IO Trace Definitions & Secret-Independent PC Projection -/

/-- Packed ladder counter/event word stored at `96(sp)` (`0x0ffc`) on Core 3 at iteration
`iter ∈ 0..254`: `(iter <<< 9) ||| (if iter % 2 = 0 then 0xAA else 0x154)`. -/
def c3PackedWord (iter : Nat) : BitVec 32 :=
  (BitVec.ofNat 32 iter <<< 9) ||| (if iter % 2 = 0 then 0xaa#32 else 0x154#32)

/-- Core 3 `evClr` 24-bit mask emitted at `0x0f1c` in iteration `iter`. -/
def c3ClrMask (iter : Nat) : BitVec 24 :=
  (c3PackedWord iter ^^^ 0x1fe#32).extractLsb' 0 24

/-- Core 3 `evSet` 24-bit barrier mask emitted at `0x0f1e` in iteration `iter`. -/
def c3BarrierMask (iter : Nat) : BitVec 24 :=
  if iter % 2 = 0 then 2#24 else 4#24

/-- Core 3 `evWait` 32-bit `ev_cswap_done` mask waited at `0x0efa` in iteration `iter`. -/
def c3CswapWaitMask (iter : Nat) : BitVec 32 :=
  if iter % 2 = 0 then 128#32 else 256#32

/-- Core 3 `ev_x3_done` 24-bit mask emitted inside `fe_add_x19` in iteration `iter`. -/
def c3X3DoneMask (iter : Nat) : BitVec 24 :=
  if iter % 2 = 0 then 8#24 else 16#24

/-- Core 3 `_start` + `main` initialization trace (`0x0000 -> 0x0eac`), popping `u'[0..7]`
from `FIFO3`. -/
def c3InitTr (u' : List (BitVec 32)) : List (BitVec 32 × BioIoOp) :=
  [(0x0000#32, .pure), (0x0004#32, .pure),
   (0x0e84#32, .pure), (0x0e88#32, .pure), (0x0e8a#32, .pure)] ++
  (u'.map fun w =>
    [(0x0e8c#32, .fifoPop 3 w), (0x0e8e#32, .pure), (0x0e90#32, .pure),
     (0x0e94#32, .pure), (0x0e96#32, .pure), (0x0e98#32, .pure)]).flatten ++
  [(0x0e9a#32, .pure), (0x0e9c#32, .pure), (0x0e9e#32, .pure),
   (0x0ea0#32, .pure), (0x0ea4#32, .pure), (0x0ea8#32, .pure), (0x0eaa#32, .pure)]

/-- Core 3 single Montgomery ladder round trace (`0x0eac -> 0x0eac` or `0x0f2c`). -/
def c3RoundTr (iter : Nat) (st : Ladder4State) (rd : Ladder4Round) :
    List (BitVec 32 × BioIoOp) :=
  [(0x0eac#32, .fifoPop 3 rd.mask), (0x0eae#32, .pure), (0x0eb0#32, .pure), (0x0eb2#32, .pure)] ++
  cswap2xTr 0x0eb4 1 3 st.z3 st.z2 ++
  [(0x0ef2#32, .pure), (0x0ef4#32, .pure), (0x0ef8#32, .pure),
   (0x0efa#32, .evWait (c3CswapWaitMask iter)),
   (0x0efc#32, .pure), (0x0f00#32, .pure)] ++
  c3FeAddX19Tr rd.z3s rd.x3s (c3X3DoneMask iter) ++
  [(0x0f04#32, .pure), (0x0f08#32, .pure)] ++
  c3FeMulTr rd.B ++
  [(0x0f0c#32, .pure)] ++
  c3FeSubX19AHeadTr rd.DA rd.CB ++
  c3FeSqrStreamTTr rd.tSq ++
  c3MulLo2Tr rd.rMid rd.rHi ++
  [(0x0f10#32, .pure), (0x0f14#32, .pure), (0x0f18#32, .pure),
   (0x0f1c#32, .evClr (c3ClrMask iter)), (0x0f1e#32, .evSet (c3BarrierMask iter)),
   (0x0f20#32, .pure), (0x0f24#32, .pure), (0x0f28#32, .pure)]

/-- Core 3 `n`-round ladder loop trace (iterations `n - 1` down to `0`). -/
def c3LadderLoopTr (k' u' : List (BitVec 32)) :
    Nat → Ladder4State → List (BitVec 32 × BioIoOp)
  | 0, _ => []
  | n + 1, st =>
    let rd := ladder4Round u' (scalarBitMask k' n) st
    c3RoundTr n st rd ++ c3LadderLoopTr k' u' n rd.next

/-- Core 3 final cswap loop trace (`0x0f2c -> 0x0f3c`). -/
def c3FinalCswapTr (z3 z2 : List (BitVec 32)) : List (BitVec 32 × BioIoOp) :=
  [(0x0f2c#32, .pure), (0x0f2e#32, .pure)] ++
  (List.zipWith (fun w3 w2 =>
    [(0x0f30#32, .pure), (0x0f32#32, .fifoPop 3 w2), (0x0f34#32, .fifoPush 1 w3),
     (0x0f36#32, .pure), (0x0f38#32, .pure), (0x0f3a#32, .pure)]) z3 z2).flatten

/-- Complete Core 3 IO trace from `pc = 0x0000` to permanent park `.Lc3_done` (`0x0f3c`). -/
def c3FullTr (k u : List (BitVec 32)) : List (BitVec 32 × BioIoOp) :=
  let k' := clampK4 k
  let u' := clearU4 u
  let st255 := ladder4After255 k' u'
  c3InitTr u' ++ c3LadderLoopTr k' u' 255 (ladder4Init u') ++ c3FinalCswapTr st255.z3 st255.z2

/-- Secret-independent PC sequence of Core 3. -/
def c3FullPcs : List (BitVec 32) :=
  (c3FullTr (List.replicate 8 0#32) (List.replicate 8 0#32)).map Prod.fst

end

/-! ## 2. Secret-Independent PC Projection Proofs -/

private theorem map_fst_c3InitTr {u' : List (BitVec 32)} (hu : u'.length = 8) :
    (c3InitTr u').map Prod.fst = (c3InitTr (List.replicate 8 0#32)).map Prod.fst := by
  rcases u' with _ | ⟨u0, _ | ⟨u1, _ | ⟨u2, _ | ⟨u3, _ | ⟨u4, _ | ⟨u5, _ | ⟨u6, _ | ⟨u7,
    _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    (try simp at hu; done)
  rfl

private theorem map_fst_c3FinalCswapTr {z3 z2 : List (BitVec 32)}
    (h3 : z3.length = 8) (h2 : z2.length = 8) :
    (c3FinalCswapTr z3 z2).map Prod.fst =
      (c3FinalCswapTr (List.replicate 8 0#32) (List.replicate 8 0#32)).map Prod.fst := by
  rcases z3 with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7,
    _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    (try simp at h3; done)
  rcases z2 with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7,
    _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    (try simp at h2; done)
  rfl

private theorem ladder4Round_all_lens {u' : List (BitVec 32)} (hu : u'.length = 8)
    {kt : BitVec 32} {st : Ladder4State}
    (hx2 : st.x2.length = 8) (hz2 : st.z2.length = 8)
    (hx3 : st.x3.length = 8) (hz3 : st.z3.length = 8) :
    let rd := ladder4Round u' kt st
    rd.x2s.length = 8 ∧ rd.z2s.length = 8 ∧ rd.x3s.length = 8 ∧ rd.z3s.length = 8 ∧
    rd.A.length = 8 ∧ rd.B.length = 8 ∧ rd.C.length = 8 ∧ rd.D.length = 8 ∧
    rd.AA.length = 8 ∧ rd.BB.length = 8 ∧ rd.DA.length = 8 ∧ rd.CB.length = 8 ∧
    rd.tSq.length = 8 ∧ rd.rMid.length = 11 ∧ rd.rHi.length = 11 ∧
    rd.next.x2.length = 8 ∧ rd.next.z2.length = 8 ∧ rd.next.x3.length = 8 ∧ rd.next.z3.length =
      8 := by
  dsimp only [ladder4Round]
  have hx2s : (cswapWords st.x2 st.x3 (st.swap ^^^ kt)).length = 8 := by
    rw [cswapWords_length _ _ _ (hx2.trans hx3.symm), hx2]
  have hz2s : (cswapWords st.z2 st.z3 (st.swap ^^^ kt)).length = 8 := by
    rw [cswapWords_length _ _ _ (hz2.trans hz3.symm), hz2]
  have hx3s : (cswapWords st.x3 st.x2 (st.swap ^^^ kt)).length = 8 := by
    rw [cswapWords_length _ _ _ (hx3.trans hx2.symm), hx3]
  have hz3s : (cswapWords st.z3 st.z2 (st.swap ^^^ kt)).length = 8 := by
    rw [cswapWords_length _ _ _ (hz3.trans hz2.symm), hz3]
  have hA := (pfAdd8_mod hx2s hz2s).1
  have hB := (pfSub8_mod hx2s hz2s).1
  have hC := (pfAdd8_mod hx3s hz3s).1
  have hD := (pfSub8_mod hx3s hz3s).1
  have hAA := (feSqr8_mod hA).1
  have hBB := (feSqr8_mod hB).1
  have hDA := (feMul8_mod hD hA).1
  have hCB := (feMul8_mod hC hB).1
  have hE := (pfSub8_mod hAA hBB).1
  have ha24E := (maddA24_8_mod hE hAA).1
  have hx3Sum := (pfAdd8_mod hDA hCB).1
  have hz3Diff := (pfSub8_mod hDA hCB).1
  have htSq := (feSqr8_mod hz3Diff).1
  let tSq := reduce512_8 (combaSqr16 (pfSub8
    (reduce512_8 (win4Mul16 (pfSub8 (cswapWords st.x3 st.x2 (st.swap ^^^ kt))
      (cswapWords st.z3 st.z2 (st.swap ^^^ kt)))
      (pfAdd8 (cswapWords st.x2 st.x3 (st.swap ^^^ kt))
        (cswapWords st.z2 st.z3 (st.swap ^^^ kt)))))
    (reduce512_8 (win4Mul16 (pfAdd8 (cswapWords st.x3 st.x2 (st.swap ^^^ kt))
      (cswapWords st.z3 st.z2 (st.swap ^^^ kt)))
      (pfSub8 (cswapWords st.x2 st.x3 (st.swap ^^^ kt))
        (cswapWords st.z2 st.z3 (st.swap ^^^ kt)))))))
  have hrMid := (mul3Rows11_exact hu (tSq.getD 2 0#32) (tSq.getD 3 0#32) (tSq.getD 4 0#32)).1
  have hrHi := (mul3Rows11_exact hu (tSq.getD 5 0#32) (tSq.getD 6 0#32) (tSq.getD 7 0#32)).1
  have hz3' : (reduce512_8 (mulLo2Merge16 u' (tSq.getD 0 0#32) (tSq.getD 1 0#32)
      (mul3Rows11 u' (tSq.getD 2 0#32) (tSq.getD 3 0#32) (tSq.getD 4 0#32))
      (mul3Rows11 u' (tSq.getD 5 0#32) (tSq.getD 6 0#32) (tSq.getD 7 0#32)))).length = 8 := by
    change tSq.length = 8 at htSq
    rcases tSq with _ | ⟨t0, _ | ⟨t1, _ | ⟨t2, _ | ⟨t3, _ | ⟨t4, _ | ⟨t5, _ | ⟨t6, _ | ⟨t7,
      _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
      (try simp at htSq; done)
    have hml := mulLo2Merge16_exact hu (show [t0, t1, t2, t3, t4, t5, t6, t7].length = 8 from rfl)
    exact (reduce512_8_mod hml.1).1
  exact ⟨hx2s, hz2s, hx3s, hz3s, hA, hB, hC, hD, hAA, hBB, hDA, hCB, htSq, hrMid, hrHi,
    (feMul8_mod hAA hBB).1, (feMul8_mod hE ha24E).1, (feSqr8_mod hx3Sum).1, hz3'⟩

private theorem map_fst_c3RoundTr (iter : Nat) {u' : List (BitVec 32)} (hu : u'.length = 8)
    {kt : BitVec 32} {st : Ladder4State}
    (hx2 : st.x2.length = 8) (hz2 : st.z2.length = 8)
    (hx3 : st.x3.length = 8) (hz3 : st.z3.length = 8) :
    (c3RoundTr iter st (ladder4Round u' kt st)).map Prod.fst =
      (c3RoundTr iter (ladder4Init (List.replicate 8 0#32))
        (ladder4Round (List.replicate 8 0#32) 0#32 (ladder4Init (List.replicate 8 0#32)))).map
        Prod.fst := by
  have hl1 := ladder4Round_all_lens hu (kt := kt) hx2 hz2 hx3 hz3
  have hl2 := ladder4Round_all_lens (u' := List.replicate 8 0#32) rfl (kt := 0#32)
    (st := ladder4Init (List.replicate 8 0#32)) rfl rfl rfl rfl
  simp only [c3RoundTr, List.map_append, List.map_cons, List.map_nil,
    cswap2xTr_pcs _ _ _ _ _ hz3 hz2,
    cswap2xTr_pcs _ _ _ _ _ (show (ladder4Init (List.replicate 8 0#32)).z3.length = 8 from rfl)
      (show (ladder4Init (List.replicate 8 0#32)).z2.length = 8 from rfl),
    c3FeAddX19Tr_pcs _ _ _ hl1.2.2.2.1 hl1.2.2.1,
    c3FeAddX19Tr_pcs _ _ _ hl2.2.2.2.1 hl2.2.2.1,
    c3FeMulTr_pcs _ hl1.2.2.2.2.2.1,
    c3FeMulTr_pcs _ hl2.2.2.2.2.2.1,
    c3FeSubX19AHeadTr_pcs _ _ hl1.2.2.2.2.2.2.2.2.2.2.1 hl1.2.2.2.2.2.2.2.2.2.2.2.1,
    c3FeSubX19AHeadTr_pcs _ _ hl2.2.2.2.2.2.2.2.2.2.2.1 hl2.2.2.2.2.2.2.2.2.2.2.2.1,
    c3FeSqrStreamTTr_pcs _ hl1.2.2.2.2.2.2.2.2.2.2.2.2.1,
    c3FeSqrStreamTTr_pcs _ hl2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    c3MulLo2Tr_pcs _ _ hl1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hl1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    c3MulLo2Tr_pcs _ _ hl2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hl2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]

private theorem map_fst_c3LadderLoopTr (n : Nat) :
    ∀ (k1 u1 k2 u2 : List (BitVec 32)), u1.length = 8 → u2.length = 8 →
    ∀ (st1 st2 : Ladder4State),
      st1.x2.length = 8 → st1.z2.length = 8 → st1.x3.length = 8 → st1.z3.length = 8 →
      st2.x2.length = 8 → st2.z2.length = 8 → st2.x3.length = 8 → st2.z3.length = 8 →
      (c3LadderLoopTr k1 u1 n st1).map Prod.fst = (c3LadderLoopTr k2 u2 n st2).map Prod.fst ∧
      (ladder4Loop k1 u1 n st1).x2.length = 8 ∧ (ladder4Loop k1 u1 n st1).z2.length = 8 ∧
      (ladder4Loop k1 u1 n st1).x3.length = 8 ∧ (ladder4Loop k1 u1 n st1).z3.length = 8 := by
  induction n with
  | zero =>
    intro _ _ _ _ _ _ st1 _ hx2 hz2 hx3 hz3 _ _ _ _
    exact ⟨rfl, hx2, hz2, hx3, hz3⟩
  | succ m ih =>
    intro k1 u1 k2 u2 hu1 hu2 st1 st2 hx21 hz21 hx31 hz31 hx22 hz22 hx32 hz32
    have hl1 := ladder4Round_all_lens hu1 (kt := scalarBitMask k1 m) hx21 hz21 hx31 hz31
    have hl2 := ladder4Round_all_lens hu2 (kt := scalarBitMask k2 m) hx22 hz22 hx32 hz32
    have hrec := ih k1 u1 k2 u2 hu1 hu2 _ _
      hl1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hl1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      hl1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hl1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      hl2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hl2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      hl2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hl2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    refine ⟨?_, hrec.2⟩
    simp only [c3LadderLoopTr, List.map_append]
    rw [map_fst_c3RoundTr m hu1 hx21 hz21 hx31 hz31,
      ← map_fst_c3RoundTr m hu2 hx22 hz22 hx32 hz32, hrec.1]

public section

/-- Core 3's PC trace is completely secret-independent for ALL 8-word inputs `(k, u)`. -/
theorem c3FullTr_pcs (k u : List (BitVec 32)) (hu : u.length = 8) :
    (c3FullTr k u).map Prod.fst = c3FullPcs := by
  have hu' : (clearU4 u).length = 8 := by
    rcases u with _ | ⟨u0, _ | ⟨u1, _ | ⟨u2, _ | ⟨u3, _ | ⟨u4, _ | ⟨u5, _ | ⟨u6, _ | ⟨u7,
      _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
      (try simp at hu; done)
    rfl
  have hu0 : (clearU4 (List.replicate 8 0#32)).length = 8 := rfl
  have hl := map_fst_c3LadderLoopTr 255 (clampK4 k) (clearU4 u)
    (clampK4 (List.replicate 8 0#32)) (clearU4 (List.replicate 8 0#32)) hu' hu0
    (ladder4Init (clearU4 u)) (ladder4Init (clearU4 (List.replicate 8 0#32)))
    rfl rfl hu' rfl rfl rfl hu0 rfl
  have hl0 := map_fst_c3LadderLoopTr 255
    (clampK4 (List.replicate 8 0#32)) (clearU4 (List.replicate 8 0#32))
    (clampK4 (List.replicate 8 0#32)) (clearU4 (List.replicate 8 0#32)) hu0 hu0
    (ladder4Init (clearU4 (List.replicate 8 0#32))) (ladder4Init (clearU4 (List.replicate 8 0#32)))
    rfl rfl hu0 rfl rfl rfl hu0 rfl
  simp only [c3FullPcs, c3FullTr, ladder4After255, List.map_append]
  rw [map_fst_c3InitTr hu', ← map_fst_c3InitTr hu0, hl.1,
    map_fst_c3FinalCswapTr hl.2.2.2.2 hl.2.2.1,
    ← map_fst_c3FinalCswapTr hl0.2.2.2.2 hl0.2.2.1]

end

/-! ## 3. Core 3 Static Decode Certificates (Zero Kernel Replay Bloat) -/

private noncomputable def c3StartOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0000, .imm .lui .x2 .x0 1, 4)]

private noncomputable def c3InitHeadOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0e84, .imm .addi .x2 .x2 (-100), 4), (0x0e88, .bin .add .x10 .x0 .x2, 2),
   (0x0e8a, .imm .addi .x11 .x0 8, 2)]

private noncomputable def c3InitBodyOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0e8c, .fifoPop .x14 3, 2), (0x0e8e, .sw .x14 .x10 64, 2),
   (0x0e90, .sw .x0 .x10 0, 4), (0x0e94, .imm .addi .x10 .x10 4, 2),
   (0x0e96, .imm .addi .x11 .x11 (-1), 2)]

private noncomputable def c3InitTailOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0e9a, .imm .addi .x10 .x0 1, 2), (0x0e9c, .sw .x10 .x2 0, 2),
   (0x0e9e, .nop, 2), (0x0ea0, .imm .lui .x10 .x0 32, 4),
   (0x0ea4, .imm .addi .x10 .x10 (-854), 4), (0x0ea8, .sw .x10 .x2 96, 2),
   (0x0eaa, .nop, 2)]

private noncomputable def c3LoopHeadOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0eac, .fifoPop .x12 3, 2), (0x0eae, .bin .add .x10 .x0 .x2, 2),
   (0x0eb0, .imm .addi .x11 .x0 2, 2), (0x0eb2, .nop, 2)]

private noncomputable def c3WaitPrepOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0ef2, .lw .x13 .x2 96, 2), (0x0ef4, .imm .andi .x13 .x13 384, 4),
   (0x0ef8, .bin .add .x27 .x0 .x13, 2)]

private noncomputable def c3CallAddOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0efc, .imm .addi .x10 .x2 32, 4)]

private noncomputable def c3CallMulOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0f04, .imm .addi .x12 .x10 0, 4)]

private noncomputable def c3BarrierOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0f10, .lw .x10 .x2 96, 4), (0x0f14, .imm .andi .x12 .x10 6, 4),
   (0x0f18, .imm .xori .x13 .x10 510, 4), (0x0f1c, .evClr .x13, 2),
   (0x0f1e, .evSet .x12, 2), (0x0f20, .imm .addi .x10 .x13 (-512), 4),
   (0x0f24, .sw .x10 .x2 96, 4)]

private noncomputable def c3FinHeadOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0f2c, .bin .add .x10 .x0 .x2, 2), (0x0f2e, .imm .addi .x11 .x0 8, 2)]

private noncomputable def c3FinBodyOps : List (Nat × MiniOp4 × Nat) :=
  [(0x0f30, .lw .x14 .x10 0, 2), (0x0f32, .fifoPop .x13 3, 2),
   (0x0f34, .fifoPush 1 .x14, 2), (0x0f36, .imm .addi .x10 .x10 4, 2),
   (0x0f38, .imm .addi .x11 .x11 (-1), 2)]

private theorem c3Drv_dec1 :
    decodeSLBlock4 3 0x0000 1 = some c3StartOps ∧
    checkJal4At 3 0x0004 .x0 0x0e80 4 = true ∧
    decodeSLBlock4 3 0x0e84 3 = some c3InitHeadOps ∧
    decodeSLBlock4 3 0x0e8c 5 = some c3InitBodyOps ∧
    checkBranch4At 3 0x0e98 1 .x11 .x0 (-12) 2 = true ∧
    decodeSLBlock4 3 0x0e9a 7 = some c3InitTailOps := by decide

private theorem c3Drv_dec2 :
    decodeSLBlock4 3 0x0eac 4 = some c3LoopHeadOps ∧
    decodeSLBlock4 3 0x0ef2 3 = some c3WaitPrepOps ∧
    checkEvWait4At 3 0x0efa .x13 2 = true ∧
    decodeSLBlock4 3 0x0efc 1 = some c3CallAddOps ∧
    checkJal4At 3 0x0f00 .x1 (-3832) 4 = true ∧
    decodeSLBlock4 3 0x0f04 1 = some c3CallMulOps ∧
    checkJal4At 3 0x0f08 .x1 (-3424) 4 = true ∧
    checkJal4At 3 0x0f0c .x1 (-3640) 4 = true := by decide

private theorem c3Drv_dec3 :
    decodeSLBlock4 3 0x0f10 7 = some c3BarrierOps ∧
    checkBranch4At 3 0x0f28 3 .x10 .x0 (-124) 4 = true ∧
    decodeSLBlock4 3 0x0f2c 2 = some c3FinHeadOps ∧
    decodeSLBlock4 3 0x0f30 5 = some c3FinBodyOps ∧
    checkBranch4At 3 0x0f3a 1 .x11 .x0 (-10) 2 = true ∧
    checkJal4At 3 0x0f3c .x0 0 2 = true := by decide

/-! ## 4. Core 3 Stack Helpers & Phase Execution Lemmas -/

private def c3Sp : BitVec 32 := 0x0f9c#32

private theorem c3_stack_addr_ok (ofs : Nat) (h : ofs ≤ 96) (ha : ofs % 4 = 0) :
    isCoreStackAddr 3 (c3Sp + BitVec.ofNat 32 ofs) := by
  have ht : (c3Sp + BitVec.ofNat 32 ofs).toNat = 3996 + ofs := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have hsp : (c3Sp : BitVec 32).toNat = 3996 := rfl
    have hmod : ofs % 2 ^ 32 = ofs := Nat.mod_eq_of_lt (by omega)
    rw [hsp, hmod]; exact Nat.mod_eq_of_lt (by omega)
  have hcb : coreStackBase 3 = 0x0f64 := rfl
  exact ⟨by rw [hcb]; omega, by omega, by omega⟩

private theorem c3_local_addr_ok (ofs : Nat) (h : ofs ≤ 96) (ha : ofs % 4 = 0) :
    isLocalWordAddr (c3Sp + BitVec.ofNat 32 ofs) :=
  let ⟨_, h1, h2⟩ := c3_stack_addr_ok ofs h ha; ⟨h1, h2⟩

private theorem c3_readWords_eq_of_agree {imA imB : Imem} {base : BitVec 32} {n lo hi : Nat}
    (hb : base.toNat + 4 * n ≤ 0x1000) (hal : base.toNat % 4 = 0)
    (hag : imemAgreeOutside imA imB lo hi)
    (hdisj : base.toNat / 4 + n ≤ lo ∨ hi ≤ base.toNat / 4) :
    readWords imB base n = readWords imA base n := by
  induction n generalizing base with
  | zero => rfl
  | succ k ih =>
    simp only [readWords, List.cons.injEq]
    have hidx : (base.extractLsb' 2 10).toNat = base.toNat / 4 := by
      rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
      have : base.toNat / 4 < 1024 := by omega
      rw [Nat.mod_eq_of_lt this]
    have h4 : (base + 4#32).toNat = base.toNat + 4 := by
      rw [BitVec.toNat_add]; have : (4#32 : BitVec 32).toNat = 4 := rfl; omega
    have hdisj' : (base + 4#32).toNat / 4 + k ≤ lo ∨ hi ≤ (base + 4#32).toNat / 4 := by
      rcases hdisj with hd | hd
      · left; omega
      · right; omega
    refine ⟨hag _ (by rcases hdisj with hd | hd <;> omega), ih (by omega) (by omega) hdisj'⟩

private theorem c3_packed_step (iter : Nat) (h : iter ≤ 254) :
    (c3PackedWord iter &&& 384#32) = c3CswapWaitMask iter ∧
    ((c3PackedWord iter &&& 24#32).extractLsb' 0 24) = c3X3DoneMask iter ∧
    ((c3PackedWord iter &&& 6#32).extractLsb' 0 24) = c3BarrierMask iter ∧
    (0 < iter → (c3PackedWord iter ^^^ 0x1fe#32) + (-512 : Int64).toBitVec.setWidth 32 =
      c3PackedWord (iter - 1)) ∧
    (((c3PackedWord iter ^^^ 0x1fe#32) + (-512 : Int64).toBitVec.setWidth 32).slt 0#32 =
      decide (iter = 0)) := by
  have hm512 : (-512 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 (2 ^ 32 - 512) := by decide
  have hsh : (BitVec.ofNat 32 iter <<< 9).toNat = iter * 512 := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    have : iter % 2 ^ 32 = iter := Nat.mod_eq_of_lt (by omega)
    rw [this]; exact Nat.mod_eq_of_lt (by omega)
  have hpacked_val : ∀ (n : Nat), n ≤ 254 → ∀ (m : BitVec 32), m.toNat < 512 →
      ((BitVec.ofNat 32 n <<< 9) ||| m).toNat = n * 512 + m.toNat := by
    intro n hn m hm
    have hshn : (BitVec.ofNat 32 n <<< 9).toNat = n * 512 := by
      rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
      have : n % 2 ^ 32 = n := Nat.mod_eq_of_lt (by omega)
      rw [this]; exact Nat.mod_eq_of_lt (by omega)
    rw [BitVec.toNat_or, hshn]
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_or]
    by_cases hi : i < 9
    · have hpow : 512 = 2 ^ (9 - i) * 2 ^ i := by
        have : 2 ^ 9 = 512 := by decide
        rw [← this, ← Nat.pow_add]; congr 1; omega
      have heven : 2 ^ (9 - i) % 2 = 0 := by
        have : 9 - i = (8 - i) + 1 := by omega
        rw [this, Nat.pow_succ]; omega
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two]
      rw [hpow, ← Nat.mul_assoc, Nat.mul_div_cancel _ (Nat.two_pow_pos i),
        Nat.add_comm (n * _ * _), Nat.add_mul_div_right _ _ (Nat.two_pow_pos i),
        Nat.mul_mod, heven, Nat.mul_zero, Nat.zero_mod, bne_self_eq_false, Bool.false_or,
        Nat.add_mod, Nat.mul_mod, heven, Nat.mul_zero, Nat.zero_mod, Nat.add_zero, Nat.mod_mod]
    · have hge : 9 ≤ i := by omega
      have hpow : 2 ^ i = 512 * 2 ^ (i - 9) := by
        have : 2 ^ 9 = 512 := by decide
        rw [← this, ← Nat.pow_add]; congr 1; omega
      have hlt : m.toNat < 2 ^ i := by
        calc m.toNat < 2 ^ 9 := by omega
          _ ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hge
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two,
        Nat.div_eq_of_lt hlt, Nat.zero_mod, bne_self_eq_false, Bool.or_false]
      rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
        Nat.mul_div_cancel _ (by decide : 0 < 512), Nat.add_comm (n * 512),
        Nat.add_mul_div_right _ _ (by decide : 0 < 512), Nat.div_eq_of_lt hm, Nat.zero_add]
  have hlow_and : ∀ (mask : BitVec 32), mask.toNat < 512 →
      (BitVec.ofNat 32 iter <<< 9) &&& mask = 0#32 := by
    intro mask hml
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_zero]
    by_cases h9 : i < 9
    · simp [h9]
    · have hmb : mask.getLsbD i = false := by
        simp only [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow]
        have : 512 ≤ 2 ^ i := calc 512 = 2 ^ 9 := by decide
          _ ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
        rw [Nat.div_eq_of_lt (by omega)]; rfl
      rw [hmb, Bool.and_false]
  have hxor_lo : ∀ (a b : BitVec 32), a.toNat < 512 → b.toNat < 512 →
      ((BitVec.ofNat 32 iter <<< 9) ||| a) ^^^ b = (BitVec.ofNat 32 iter <<< 9) ||| (a ^^^ b) := by
    intro a b ha hb
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
    by_cases h9 : i < 9
    · simp [h9]
    · have hab : a.getLsbD i = false ∧ b.getLsbD i = false := by
        have h512 : 512 ≤ 2 ^ i := calc 512 = 2 ^ 9 := by decide
          _ ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
        refine ⟨?_, ?_⟩
        · simp only [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow]
          rw [Nat.div_eq_of_lt (by omega)]; rfl
        · simp only [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow]
          rw [Nat.div_eq_of_lt (by omega)]; rfl
      simp [hab.1, hab.2]
  have hdist_and : ∀ (a m : BitVec 32), m.toNat < 512 →
      ((BitVec.ofNat 32 iter <<< 9) ||| a) &&& m = a &&& m := by
    intro a m hm
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
    by_cases h9 : i < 9
    · simp [h9]
    · have hmb : m.getLsbD i = false := by
        simp only [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow]
        have : 512 ≤ 2 ^ i := calc 512 = 2 ^ 9 := by decide
          _ ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
        rw [Nat.div_eq_of_lt (by omega)]; rfl
      simp [hmb]
  have hpv : (c3PackedWord iter ^^^ 0x1fe#32).toNat =
      iter * 512 + (if iter % 2 = 0 then 0x154 else 0xaa) := by
    unfold c3PackedWord
    by_cases hev : iter % 2 = 0
    · simp only [hev, ↓reduceIte]
      rw [hxor_lo 0xaa#32 0x1fe#32 (by decide) (by decide),
        show (0xaa#32 : BitVec 32) ^^^ 0x1fe#32 = 0x154#32 from rfl,
        hpacked_val iter h 0x154#32 (by decide)]; rfl
    · simp only [hev, ↓reduceIte]
      rw [hxor_lo 0x154#32 0x1fe#32 (by decide) (by decide),
        show (0x154#32 : BitVec 32) ^^^ 0x1fe#32 = 0xaa#32 from rfl,
        hpacked_val iter h 0xaa#32 (by decide)]; rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold c3PackedWord c3CswapWaitMask
    by_cases hev : iter % 2 = 0 <;> simp only [hev, ↓reduceIte, hdist_and _ 384#32 (by decide)] <;>
      decide
  · unfold c3PackedWord c3X3DoneMask
    by_cases hev : iter % 2 = 0 <;> simp only [hev, ↓reduceIte, hdist_and _ 24#32 (by decide)] <;>
      decide
  · unfold c3PackedWord c3BarrierMask
    by_cases hev : iter % 2 = 0 <;> simp only [hev, ↓reduceIte, hdist_and _ 6#32 (by decide)] <;>
      decide
  · intro hpos
    apply BitVec.eq_of_toNat_eq
    rw [hm512, BitVec.toNat_add, hpv, BitVec.toNat_ofNat]
    have hprev : (c3PackedWord (iter - 1)).toNat =
        (iter - 1) * 512 + (if (iter - 1) % 2 = 0 then 0xaa else 0x154) := by
      unfold c3PackedWord
      by_cases hev : (iter - 1) % 2 = 0
      · simp only [hev, ↓reduceIte]
        rw [hpacked_val (iter - 1) (by omega) 0xaa#32 (by decide)]; rfl
      · simp only [hev, ↓reduceIte]
        rw [hpacked_val (iter - 1) (by omega) 0x154#32 (by decide)]; rfl
    rw [hprev]
    by_cases hev : iter % 2 = 0
    · have hne : ¬((iter - 1) % 2 = 0) := by omega
      simp only [hev, hne, ↓reduceIte]; omega
    · have hne : (iter - 1) % 2 = 0 := by omega
      simp only [hev, hne, ↓reduceIte]; omega
  · rw [hm512, BitVec.slt, BitVec.toInt_eq_toNat_cond, BitVec.toNat_add, hpv, BitVec.toNat_ofNat,
      show (0#32 : BitVec 32).toInt = 0 from rfl]
    by_cases hz : iter = 0
    · subst hz; decide
    · simp only [hz, decide_false, decide_eq_false_iff_not]
      by_cases hev : iter % 2 = 0
      · simp only [hev, ↓reduceIte]; split <;> omega
      · simp only [hev, ↓reduceIte]; split <;> omega

/-! ## 5. Core 3 Init, Ladder Round, Ladder Loop, Final Cswap & Full Driver -/

private theorem c3_init_exec (c0 : BioCoreState) (im0 : Imem) (u' : List (BitVec 32))
    (hu : u'.length = 8) (hload : coreImemLoaded 3 im0)
    (hnt : c0.trapped = false) (hnp : c0.pendingWb = none) (hpc : c0.pc = 0x0000#32) :
    ∃ (c1 : BioCoreState) (im1 : Imem),
      CoreIoExec 3 (c3InitTr u')
        (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1) ∧
      coreImemLoaded 3 im1 ∧
      readWords im1 c3Sp 8 = (ladder4Init u').z3 ∧
      readWords im1 (c3Sp + 64#32) 8 = u' ∧
      im1.readWord ((c3Sp + 96#32).extractLsb' 2 10) = c3PackedWord 254 ∧
      c1.trapped = false ∧ c1.pendingWb = none ∧
      c1.pc = 0x0eac#32 ∧ c1.regs.X2 = c3Sp := by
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
  -- `_start`: 0x0000 lui sp, 1 ; 0x0004 j 0x0e84
  have hS := coreIoExec_of_slBlock4 3 1 0x0000 c3StartOps c0' im0 [] c3Drv_dec1.1
    hload rfl rfl rfl (by dsimp [SLBlock4Pre, c3StartOps, Mini4Pre]; trivial)
  let cS := (evalSLBlock4 c3StartOps c0' im0 []).1
  have hpc4 : cS.pc = 0x0004#32 := by
    dsimp only [cS, evalSLBlock4, c3StartOps, execMini4, c0']; decide
  have hJ := coreIoExec_jal4_tgt 3 0x0004 .x0 0x0e80 4 0x0008#32 0x0e84#32
    cS im0 c3Drv_dec1.2.1 (by decide) (by decide) hS.2.1 hS.2.2.2.1 hS.2.2.2.2 hpc4
  let cMain : BioCoreState := { setSReg cS .x0 0x0008#32 with pc := 0x0e84#32 }
  -- `main` head: 0x0e84..0x0e8a
  have hH := coreIoExec_of_slBlock4 3 3 0x0e84 c3InitHeadOps cMain im0 [] c3Drv_dec1.2.2.1
    hload hS.2.2.2.1 hS.2.2.2.2 rfl
    (by dsimp [SLBlock4Pre, c3InitHeadOps, Mini4Pre]; exact ⟨trivial, trivial, trivial, trivial⟩)
  let cH := (evalSLBlock4 c3InitHeadOps cMain im0 []).1
  -- Init loop (8 iterations)
  have hstep : ∀ (k : Nat) (hk : k < 8) (v : BitVec 32) (cA : BioCoreState) (imA : Imem),
      coreImemLoaded 3 imA → cA.trapped = false → cA.pendingWb = none →
      cA.pc = 0x0e8c#32 → cA.regs.X2 = c3Sp →
      cA.regs.X10 = c3Sp + BitVec.ofNat 32 (4 * k) → cA.regs.X11 = BitVec.ofNat 32 (8 - k) →
      ∃ (cB : BioCoreState) (imB : Imem),
        CoreIoExec 3
          [(0x0e8c#32, .fifoPop 3 v), (0x0e8e#32, .pure), (0x0e90#32, .pure),
           (0x0e94#32, .pure), (0x0e96#32, .pure), (0x0e98#32, .pure)]
          (fun c im => c = cA ∧ im = imA) (fun c im => c = cB ∧ im = imB) ∧
        coreImemLoaded 3 imB ∧
        imB.readWord ((c3Sp + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10) = 0#32 ∧
        imB.readWord ((c3Sp + BitVec.ofNat 32 (64 + 4 * k)).extractLsb' 2 10) = v ∧
        (∀ idx : BitVec 10,
          idx ≠ (c3Sp + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10 →
          idx ≠ (c3Sp + BitVec.ofNat 32 (64 + 4 * k)).extractLsb' 2 10 →
          imB.readWord idx = imA.readWord idx) ∧
        cB.trapped = false ∧ cB.pendingWb = none ∧
        cB.pc = (if k < 7 then 0x0e8c#32 else 0x0e9a#32) ∧
        cB.regs.X2 = c3Sp ∧
        cB.regs.X10 = c3Sp + BitVec.ofNat 32 (4 * (k + 1)) ∧
        cB.regs.X11 = BitVec.ofNat 32 (8 - (k + 1)) := by
    intro k hk v cA imA hldA hntA hnpA hpcA hspA hx10A hx11A
    rcases cA with ⟨pc', ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
      gm, em, tr, pw⟩
    dsimp only at hntA hnpA hpcA hspA hx10A hx11A ⊢
    subst tr; subst pw; subst pc'; subst hspA; subst hx10A; subst hx11A
    let cA' : BioCoreState :=
      ⟨0x0e8c#32, ⟨x1, c3Sp, x3, x4, x5, x6, x7, x8, x9, c3Sp + BitVec.ofNat 32 (4 * k),
        BitVec.ofNat 32 (8 - k), x12, x13, x14, x15⟩, gm, em, false, none⟩
    have h64 : c3Sp + BitVec.ofNat 32 (4 * k) + (64 : Int64).toBitVec.setWidth 32 =
        c3Sp + BitVec.ofNat 32 (64 + 4 * k) := by
      rw [BitVec.add_assoc]; apply congrArg (c3Sp + ·); apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_add]; omega
    have h0 : c3Sp + BitVec.ofNat 32 (4 * k) + (0 : Int64).toBitVec.setWidth 32 =
        c3Sp + BitVec.ofNat 32 (4 * k) := by
      rw [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]
    have hB := coreIoExec_of_slBlock4 3 5 0x0e8c c3InitBodyOps cA' imA [v] c3Drv_dec1.2.2.2.1
      hldA rfl rfl rfl (by
        dsimp only [SLBlock4Pre, c3InitBodyOps, Mini4Pre, execMini4, getSReg, setSReg, BioRegs.get,
          BioRegs.set, cA']
        refine ⟨List.cons_ne_nil _ _, ?_, ?_, trivial, trivial, trivial⟩
        · rw [h64]; exact c3_stack_addr_ok (64 + 4 * k) (by omega) (by omega)
        · rw [h0]; exact c3_stack_addr_ok (4 * k) (by omega) (by omega))
    dsimp only [evalSLBlock4, c3InitBodyOps, execMini4, evalImmOp4, getSReg, setSReg,
      BioRegs.get, BioRegs.set, cA'] at hB
    have hx11' : BitVec.ofNat 32 (8 - k) + (-1 : Int64).toBitVec.setWidth 32 =
        BitVec.ofNat 32 (8 - (k + 1)) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      have : ((-1 : Int64).toBitVec.setWidth 32).toNat = 2 ^ 32 - 1 := by decide
      rw [this]; omega
    have hx10' : c3Sp + BitVec.ofNat 32 (4 * k) + (4 : Int64).toBitVec.setWidth 32 =
        c3Sp + BitVec.ofNat 32 (4 * (k + 1)) := by
      rw [BitVec.add_assoc]; apply congrArg (c3Sp + ·); apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_add]; omega
    rcases hB with ⟨hexB, hldB, _, _, _⟩
    simp only [List.headD_cons, h64, h0, hx10', hx11',
      show (0x0e8c#32 : BitVec 32) + 2#32 = 0x0e8e#32 by decide,
      show (0x0e8e#32 : BitVec 32) + 2#32 = 0x0e90#32 by decide,
      show (0x0e90#32 : BitVec 32) + 4#32 = 0x0e94#32 by decide,
      show (0x0e94#32 : BitVec 32) + 2#32 = 0x0e96#32 by decide,
      show (0x0e96#32 : BitVec 32) + 2#32 = 0x0e98#32 by decide] at hexB hldB
    let imM := (imA.writeWord ((c3Sp + BitVec.ofNat 32 (64 + 4 * k)).extractLsb' 2 10) v).writeWord
      ((c3Sp + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10) 0#32
    let cM : BioCoreState :=
      ⟨0x0e98#32, ⟨x1, c3Sp, x3, x4, x5, x6, x7, x8, x9, c3Sp + BitVec.ofNat 32 (4 * (k + 1)),
        BitVec.ofNat 32 (8 - (k + 1)), x12, x13, v, x15⟩, gm, em, false, none⟩
    have hBr := coreIoExec_branch4_tgt 3 0x0e98 1 .x11 .x0 (-12) 2 0x0e8c#32 0x0e9a#32
      cM imM c3Drv_dec1.2.2.2.2.1 (by decide) (by decide) hldB rfl rfl rfl
    have hcond : (getSReg cM .x11 != getSReg cM .x0) = decide (k < 7) := by
      dsimp only [getSReg, BioRegs.get, cM]
      by_cases h7 : k < 7
      · simp only [h7, decide_true, bne_iff_ne, ne_eq]
        intro heq
        have ht := congrArg BitVec.toNat heq
        simp only [BitVec.toNat_ofNat] at ht
        omega
      · have hk7 : 8 - (k + 1) = 0 := by omega
        simp [h7, hk7]
    have hBr' : CoreIoExec 3 [(0x0e98#32, .pure)] (fun c im => c = cM ∧ im = imM)
        (fun c im => c = { cM with
          pc := (if decide (k < 7) then 0x0e8c#32 else 0x0e9a#32) } ∧ im = imM) :=
      hBr.conseq (fun _ _ h => h) (fun c im ⟨hc, hi⟩ => ⟨by simpa only [hcond] using hc, hi⟩)
    have hc := hexB.trans hBr'
    simp only [List.cons_append, List.nil_append] at hc
    have hneq_k : ((c3Sp + BitVec.ofNat 32 (64 + 4 * k)).extractLsb' 2 10) ≠
        ((c3Sp + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10) := by
      intro heq
      have ht := congrArg BitVec.toNat heq
      have h1 : (c3Sp + BitVec.ofNat 32 (64 + 4 * k)).toNat = 3996 + (64 + 4 * k) := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]
        have : (c3Sp : BitVec 32).toNat = 3996 := rfl
        have : (64 + 4 * k) % 2 ^ 32 = 64 + 4 * k := Nat.mod_eq_of_lt (by omega)
        omega
      have h2 : (c3Sp + BitVec.ofNat 32 (4 * k)).toNat = 3996 + 4 * k := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]
        have : (c3Sp : BitVec 32).toNat = 3996 := rfl
        have : (4 * k) % 2 ^ 32 = 4 * k := Nat.mod_eq_of_lt (by omega)
        omega
      simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, h1, h2] at ht
      omega
    refine ⟨_, imM, hc, hldB, ?_, ?_, ?_, rfl, rfl, ?_, rfl, rfl, rfl⟩
    · exact drv_wr_eq _ _ _ _ rfl
    · dsimp only [imM]
      rw [drv_wr_ne _ _ _ _ (by simpa [beq_eq_false_iff_ne] using hneq_k), drv_wr_eq _ _ _ _ rfl]
    · intro idx hne1 hne2
      dsimp only [imM]
      rw [drv_wr_ne _ _ _ _ (by simpa [beq_eq_false_iff_ne] using hne1),
        drv_wr_ne _ _ _ _ (by simpa [beq_eq_false_iff_ne] using hne2)]
    · by_cases h7 : k < 7 <;> simp [h7]
  -- Unroll the 8 iterations
  have hcH_pc : cH.pc = 0x0e8c#32 := by
    dsimp only [cH, evalSLBlock4, c3InitHeadOps, execMini4, cMain]; decide
  have hcH_sp : cH.regs.X2 = c3Sp := by
    dsimp only [cH, evalSLBlock4, c3InitHeadOps, execMini4, evalImmOp4, getSReg, setSReg,
      BioRegs.get, BioRegs.set, cMain, cS, c3StartOps]; decide
  have hcH_x10 : cH.regs.X10 = c3Sp + BitVec.ofNat 32 (4 * 0) := by
    dsimp only [cH, evalSLBlock4, c3InitHeadOps, execMini4, evalBinOp4, evalImmOp4, getSReg,
      setSReg,
      BioRegs.get, BioRegs.set, cMain, cS, c3StartOps]; decide
  have hcH_x11 : cH.regs.X11 = BitVec.ofNat 32 (8 - 0) := by
    dsimp only [cH, evalSLBlock4, c3InitHeadOps, execMini4, evalImmOp4, getSReg, setSReg,
      BioRegs.get, BioRegs.set, cMain]; decide
  rcases hstep 0 (by decide) u0 cH im0 hH.2.1 hH.2.2.2.1 hH.2.2.2.2 hcH_pc hcH_sp hcH_x10 hcH_x11
    with
    ⟨c1, im1, he0, hld1, hz0_1, hu0_1, hag1, hnt1, hnp1, hpc1, hsp1, hx101, hx111⟩
  rcases hstep 1 (by decide) u1 c1 im1 hld1 hnt1 hnp1 (by simpa using hpc1) hsp1 hx101 hx111 with
    ⟨c2, im2, he1, hld2, hz1_2, hu1_2, hag2, hnt2, hnp2, hpc2, hsp2, hx102, hx112⟩
  rcases hstep 2 (by decide) u2 c2 im2 hld2 hnt2 hnp2 (by simpa using hpc2) hsp2 hx102 hx112 with
    ⟨c3, im3, he2, hld3, hz2_3, hu2_3, hag3, hnt3, hnp3, hpc3, hsp3, hx103, hx113⟩
  rcases hstep 3 (by decide) u3 c3 im3 hld3 hnt3 hnp3 (by simpa using hpc3) hsp3 hx103 hx113 with
    ⟨c4, im4, he3, hld4, hz3_4, hu3_4, hag4, hnt4, hnp4, hpc4, hsp4, hx104, hx114⟩
  rcases hstep 4 (by decide) u4 c4 im4 hld4 hnt4 hnp4 (by simpa using hpc4) hsp4 hx104 hx114 with
    ⟨c5, im5, he4, hld5, hz4_5, hu4_5, hag5, hnt5, hnp5, hpc5, hsp5, hx105, hx115⟩
  rcases hstep 5 (by decide) u5 c5 im5 hld5 hnt5 hnp5 (by simpa using hpc5) hsp5 hx105 hx115 with
    ⟨c6, im6, he5, hld6, hz5_6, hu5_6, hag6, hnt6, hnp6, hpc6, hsp6, hx106, hx116⟩
  rcases hstep 6 (by decide) u6 c6 im6 hld6 hnt6 hnp6 (by simpa using hpc6) hsp6 hx106 hx116 with
    ⟨c7, im7, he6, hld7, hz6_7, hu6_7, hag7, hnt7, hnp7, hpc7, hsp7, hx107, hx117⟩
  rcases hstep 7 (by decide) u7 c7 im7 hld7 hnt7 hnp7 (by simpa using hpc7) hsp7 hx107 hx117 with
    ⟨c8, im8, he7, hld8, hz7_8, hu7_8, hag8, hnt8, hnp8, hpc8, hsp8, _, _⟩
  -- Init tail: 0x0e9a..0x0eaa
  have hpc8' : c8.pc = 0x0e9a#32 := by simpa using hpc8
  rcases c8 with ⟨pc8, ⟨y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15⟩,
    gm8, em8, tr8, pw8⟩
  dsimp only at hnt8 hnp8 hpc8' hsp8 he7 ⊢
  subst tr8; subst pw8; subst pc8; subst hsp8
  let c8' : BioCoreState :=
    ⟨0x0e9a#32, ⟨y1, c3Sp, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15⟩,
     gm8, em8, false, none⟩
  have hT := coreIoExec_of_slBlock4 3 7 0x0e9a c3InitTailOps c8' im8 [] c3Drv_dec1.2.2.2.2.2
    hld8 rfl rfl rfl (by
      dsimp only [SLBlock4Pre, c3InitTailOps, Mini4Pre, execMini4, getSReg, setSReg, BioRegs.get,
        BioRegs.set, c8']
      refine ⟨trivial, ?_, trivial, trivial, trivial, ?_, trivial, trivial⟩
      · exact c3_stack_addr_ok 0 (by decide) (by decide)
      · exact c3_stack_addr_ok 96 (by decide) (by decide))
  have h130218 : (((32 : Int64).toBitVec.setWidth 32) <<< 12) +
    (-854 : Int64).toBitVec.setWidth 32 =
      c3PackedWord 254 := by decide
  have hS' : CoreIoExec 3 [(0x0000#32, .pure)]
      (fun c im => c = c0' ∧ im = im0) (fun c im => c = cS ∧ im = im0) := hS.1
  have hH' : CoreIoExec 3 [(0x0e84#32, .pure), (0x0e88#32, .pure), (0x0e8a#32, .pure)]
      (fun c im => c = cMain ∧ im = im0) (fun c im => c = cH ∧ im = im0) := hH.1
  have hT' : CoreIoExec 3
      [(0x0e9a#32, .pure), (0x0e9c#32, .pure), (0x0e9e#32, .pure),
       (0x0ea0#32, .pure), (0x0ea4#32, .pure), (0x0ea8#32, .pure), (0x0eaa#32, .pure)]
      (fun c im => c = c8' ∧ im = im8)
      (fun c im => c = (evalSLBlock4 c3InitTailOps c8' im8 []).1 ∧
        im = (evalSLBlock4 c3InitTailOps c8' im8 []).2.1) := hT.1
  have hAll := hS'.trans (hJ.trans (hH'.trans (he0.trans (he1.trans (he2.trans (he3.trans
    (he4.trans (he5.trans (he6.trans (he7.trans hT'))))))))))
  have hAll' : CoreIoExec 3 (c3InitTr [u0, u1, u2, u3, u4, u5, u6, u7])
      (fun c im => c = c0' ∧ im = im0)
      (fun c im => c = (evalSLBlock4 c3InitTailOps c8' im8 []).1 ∧
        im = (evalSLBlock4 c3InitTailOps c8' im8 []).2.1) := by
    simpa only [c3InitTr, List.map, List.flatten, List.append_eq, List.cons_append,
      List.nil_append, List.append_assoc] using hAll
  dsimp only [evalSLBlock4, c3InitTailOps, execMini4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set, c8'] at hAll' hT
  have hz8 : ∀ j : Nat, j < 8 → im8.readWord ((c3Sp + BitVec.ofNat 32 (4 * j)).extractLsb' 2 10) =
    0#32 := by
    intro j hj
    match j, hj with
    | 0, _ => rw [hag8 _ (by decide) (by decide), hag7 _ (by decide) (by decide),
        hag6 _ (by decide) (by decide), hag5 _ (by decide) (by decide),
          hag4 _ (by decide) (by decide), hag3 _ (by decide) (by decide),
            hag2 _ (by decide) (by decide), hz0_1]
    | 1, _ => rw [hag8 _ (by decide) (by decide), hag7 _ (by decide) (by decide),
        hag6 _ (by decide) (by decide), hag5 _ (by decide) (by decide),
          hag4 _ (by decide) (by decide), hag3 _ (by decide) (by decide), hz1_2]
    | 2, _ => rw [hag8 _ (by decide) (by decide), hag7 _ (by decide) (by decide),
        hag6 _ (by decide) (by decide), hag5 _ (by decide) (by decide),
          hag4 _ (by decide) (by decide), hz2_3]
    | 3, _ => rw [hag8 _ (by decide) (by decide), hag7 _ (by decide) (by decide),
        hag6 _ (by decide) (by decide), hag5 _ (by decide) (by decide), hz3_4]
    | 4, _ => rw [hag8 _ (by decide) (by decide), hag7 _ (by decide) (by decide),
        hag6 _ (by decide) (by decide), hz4_5]
    | 5, _ => rw [hag8 _ (by decide) (by decide), hag7 _ (by decide) (by decide), hz5_6]
    | 6, _ => rw [hag8 _ (by decide) (by decide), hz6_7]
    | 7, _ => exact hz7_8
  have hu8 : readWords im8 (c3Sp + 64#32) 8 = [u0, u1, u2, u3, u4, u5, u6, u7] := by
    simp only [readWords, BitVec.add_assoc, List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
    · exact hu7_8
  refine ⟨_, _, hAll', hT.2.1, ?_, ?_, ?_, rfl, rfl, by dsimp only; decide, rfl⟩
  · -- `z3 = [1, 0, 0, 0, 0, 0, 0, 0]` at `0..28(sp)`
    simp only [readWords, BitVec.add_assoc, List.cons.injEq, and_true, ladder4Init]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [drv_wr_ne _ _ _ _ (by decide), drv_wr_eq _ _ _ _ (by decide)]; decide
    · rw [drv_wr_ne _ _ _ _ (by decide), drv_wr_ne _ _ _ _ (by decide)]; exact hz8 1 (by decide)
    · rw [drv_wr_ne _ _ _ _ (by decide), drv_wr_ne _ _ _ _ (by decide)]; exact hz8 2 (by decide)
    · rw [drv_wr_ne _ _ _ _ (by decide), drv_wr_ne _ _ _ _ (by decide)]; exact hz8 3 (by decide)
    · rw [drv_wr_ne _ _ _ _ (by decide), drv_wr_ne _ _ _ _ (by decide)]; exact hz8 4 (by decide)
    · rw [drv_wr_ne _ _ _ _ (by decide), drv_wr_ne _ _ _ _ (by decide)]; exact hz8 5 (by decide)
    · rw [drv_wr_ne _ _ _ _ (by decide), drv_wr_ne _ _ _ _ (by decide)]; exact hz8 6 (by decide)
    · rw [drv_wr_ne _ _ _ _ (by decide), drv_wr_ne _ _ _ _ (by decide)]; exact hz8 7 (by decide)
  · -- `x1 = u'` at `64..92(sp)`
    simp only [readWords, BitVec.add_assoc, List.cons.injEq, and_true] at hu8 ⊢
    rcases hu8 with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [drv_wr_ne _ _ _ _ (by decide), drv_wr_ne _ _ _ _ (by decide)]; exact h0
    · rw [drv_wr_ne _ _ _ _ (by decide), drv_wr_ne _ _ _ _ (by decide)]; exact h1
    · rw [drv_wr_ne _ _ _ _ (by decide), drv_wr_ne _ _ _ _ (by decide)]; exact h2
    · rw [drv_wr_ne _ _ _ _ (by decide), drv_wr_ne _ _ _ _ (by decide)]; exact h3
    · rw [drv_wr_ne _ _ _ _ (by decide), drv_wr_ne _ _ _ _ (by decide)]; exact h4
    · rw [drv_wr_ne _ _ _ _ (by decide), drv_wr_ne _ _ _ _ (by decide)]; exact h5
    · rw [drv_wr_ne _ _ _ _ (by decide), drv_wr_ne _ _ _ _ (by decide)]; exact h6
    · rw [drv_wr_ne _ _ _ _ (by decide), drv_wr_ne _ _ _ _ (by decide)]; exact h7
  · -- `96(sp) = c3PackedWord 254`
    rw [h130218, readWord_writeWord_ite]
    simp [c3Sp]

private theorem c3_round_exec (iter : Nat) (hiter : iter ≤ 254)
    (u' : List (BitVec 32)) (hu : u'.length = 8) (kt : BitVec 32) (st : Ladder4State)
    (hx2 : st.x2.length = 8) (hz2 : st.z2.length = 8)
    (hx3 : st.x3.length = 8) (hz3 : st.z3.length = 8)
    (c0 : BioCoreState) (im0 : Imem)
    (hload : coreImemLoaded 3 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x0eac#32) (hsp : c0.regs.X2 = c3Sp)
    (hz3M : readWords im0 c3Sp 8 = st.z3)
    (hx1M : readWords im0 (c3Sp + 64#32) 8 = u')
    (hpkM : im0.readWord ((c3Sp + 96#32).extractLsb' 2 10) = c3PackedWord iter) :
    let rd := ladder4Round u' kt st
    CoreIoExec 3 (c3RoundTr iter st rd)
      (fun c im => c = c0 ∧ im = im0)
      (fun c im =>
        coreImemLoaded 3 im ∧
        readWords im c3Sp 8 = rd.next.z3 ∧
        readWords im (c3Sp + 64#32) 8 = u' ∧
        (0 < iter → im.readWord ((c3Sp + 96#32).extractLsb' 2 10) = c3PackedWord (iter - 1)) ∧
        c.trapped = false ∧ c.pendingWb = none ∧
        c.pc = (if 0 < iter then 0x0eac#32 else 0x0f2c#32) ∧ c.regs.X2 = c3Sp) := by
  let rd := ladder4Round u' kt st
  have hlens := ladder4Round_all_lens hu (kt := kt) hx2 hz2 hx3 hz3
  have hpSt := c3_packed_step iter hiter
  -- 1. Loop head: 0x0eac..0x0eb2
  have hLH := coreIoExec_of_slBlock4 3 4 0x0eac c3LoopHeadOps c0 im0 [rd.mask] c3Drv_dec2.1
    hload hnt hnp hpc (by
      dsimp only [SLBlock4Pre, c3LoopHeadOps, Mini4Pre, execMini4]
      exact ⟨List.cons_ne_nil _ _, trivial, trivial, trivial, trivial⟩)
  let cLH := (evalSLBlock4 c3LoopHeadOps c0 im0 [rd.mask]).1
  -- 2. `cswap2x_exec 3` (`0x0eb4 -> 0x0ef2`)
  have hpcLH : cLH.pc = BitVec.ofNat 32 (cswap2xCfg 3).1 := by
    dsimp only [cLH, evalSLBlock4, c3LoopHeadOps, execMini4]; rw [hpc]; decide
  have hspLH : cLH.regs.X2 = c3Sp := by
    dsimp only [cLH, evalSLBlock4, c3LoopHeadOps, execMini4, setSReg, BioRegs.set]; exact hsp
  have ha0LH : cLH.regs.X10 = cLH.regs.X2 := by
    dsimp only [cLH, evalSLBlock4, c3LoopHeadOps, execMini4, evalBinOp4, getSReg, setSReg,
      BioRegs.get, BioRegs.set]; simp
  have ha1LH : cLH.regs.X11 = 2#32 := by
    dsimp only [cLH, evalSLBlock4, c3LoopHeadOps, execMini4, evalImmOp4, getSReg, setSReg,
      BioRegs.get, BioRegs.set]; decide
  have ha2LH : cLH.regs.X12 = rd.mask := by
    dsimp only [cLH, evalSLBlock4, c3LoopHeadOps, execMini4, getSReg, setSReg,
      BioRegs.get, BioRegs.set]; rfl
  rcases cswap2x_exec 3 (Or.inr (Or.inr rfl)) cLH im0 st.z2 hz2 hLH.2.1 hLH.2.2.2.1 hLH.2.2.2.2
    hpcLH ha0LH ha1LH
    (by rw [hspLH]; decide) (by rw [hspLH]; decide) (by rw [hspLH]; decide) with
    ⟨c2, im1, heSw, hld1, hag1, hrd1, hnt2, hnp2, hpc2, _, hsp2, _, _, _, _, _, _⟩
  rw [hspLH, hz3M] at heSw
  rw [hspLH, hz3M, ha2LH] at hrd1
  have hsp2' : c2.regs.X2 = c3Sp := by rw [hsp2, hspLH]
  have hz3s_eq : cswap8 rd.mask st.z3 st.z2 = rd.z3s := by
    have : ∀ (a b : List (BitVec 32)), a.length = 8 → b.length = 8 →
        cswap8 rd.mask a b = cswapWords a b rd.mask := by
      intro a b ha hb
      rcases a with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7,
        _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
        (try simp at ha; done)
      rcases b with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7,
        _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
        (try simp at hb; done)
      rfl
    exact this st.z3 st.z2 hz3 hz2
  rw [hz3s_eq] at hrd1
  have hx1_1 : readWords im1 (c3Sp + 64#32) 8 = u' := by
    rw [c3_readWords_eq_of_agree (lo := c3Sp.toNat / 4) (hi := c3Sp.toNat / 4 + 8)
      (by decide) (by decide) (by simpa [hspLH] using hag1) (by decide), hx1M]
  have hpk_1 : im1.readWord ((c3Sp + 96#32).extractLsb' 2 10) = c3PackedWord iter := by
    rw [(by simpa [hspLH] using hag1 : imemAgreeOutside im0 im1 (c3Sp.toNat / 4) (c3Sp.toNat / 4 +
      8))
      _ (by decide), hpkM]
  -- 3. `ev_cswap_done` wait prep (`0x0ef2..0x0ef8`) + `evWait` (`0x0efa`)
  have hWP := coreIoExec_of_slBlock4 3 3 0x0ef2 c3WaitPrepOps c2 im1 [] c3Drv_dec2.2.1
    hld1 hnt2 hnp2 (by simpa using hpc2) (by
      dsimp only [SLBlock4Pre, c3WaitPrepOps, Mini4Pre, execMini4, getSReg, BioRegs.get]
      rw [hsp2']; exact ⟨c3_local_addr_ok 96 (by decide) (by decide), trivial, trivial, trivial⟩)
  let cWP := (evalSLBlock4 c3WaitPrepOps c2 im1 []).1
  have hEm : cWP.eventMask = c3CswapWaitMask iter := by
    dsimp only [cWP, evalSLBlock4, c3WaitPrepOps, execMini4, evalBinOp4, evalImmOp4, getSReg,
      setSReg, BioRegs.get, BioRegs.set]
    rw [hsp2', show (96 : Int64).toBitVec.setWidth 32 = 96#32 from rfl, hpk_1, BitVec.zero_add,
      show (384 : Int64).toBitVec.setWidth 32 = 384#32 from rfl, hpSt.1]
  have hEmNe : c3CswapWaitMask iter ≠ 0#32 := by
    unfold c3CswapWaitMask; split <;> decide
  have hpcWP : cWP.pc = 0x0efa#32 := by
    dsimp only [cWP, evalSLBlock4, c3WaitPrepOps, execMini4]
    rw [show c2.pc = 0x0ef2#32 by simpa using hpc2]; decide
  have hEW := coreIoExec_evWait4 3 0x0efa .x13 2 0x0efc#32 cWP im1 c3Drv_dec2.2.2.1
    (by decide) (by rw [hEm]; exact hEmNe) hWP.2.1 hWP.2.2.2.1 hWP.2.2.2.2 hpcWP
  rw [hEm] at hEW
  have hEW' : CoreIoExec 3 [(0x0efa#32, .evWait (c3CswapWaitMask iter))]
      (fun c im => c = cWP ∧ im = im1)
      (fun c im => ∃ evVal : BitVec 32, c = { setSReg cWP .x13 evVal with pc :=
        0x0efc#32 } ∧ im = im1) :=
    hEW.conseq (fun _ _ h => h) (fun _ _ ⟨⟨ev, hc⟩, hi⟩ => ⟨ev, hc, hi⟩)
  -- Continuation from after `evWait` (eliminating `evVal` via `coreIoExec_exists_left`)
  have hAfterWait : ∀ evVal : BitVec 32,
      let cW : BioCoreState := { setSReg cWP .x13 evVal with pc := 0x0efc#32 }
      CoreIoExec 3
        ([(0x0efc#32, .pure), (0x0f00#32, .pure)] ++
         c3FeAddX19Tr rd.z3s rd.x3s (c3X3DoneMask iter) ++
         [(0x0f04#32, .pure), (0x0f08#32, .pure)] ++
         c3FeMulTr rd.B ++
         [(0x0f0c#32, .pure)] ++
         c3FeSubX19AHeadTr rd.DA rd.CB ++
         c3FeSqrStreamTTr rd.tSq ++
         c3MulLo2Tr rd.rMid rd.rHi ++
         [(0x0f10#32, .pure), (0x0f14#32, .pure), (0x0f18#32, .pure),
          (0x0f1c#32, .evClr (c3ClrMask iter)), (0x0f1e#32, .evSet (c3BarrierMask iter)),
          (0x0f20#32, .pure), (0x0f24#32, .pure), (0x0f28#32, .pure)])
        (fun c im => c = cW ∧ im = im1)
        (fun c im =>
          coreImemLoaded 3 im ∧
          readWords im c3Sp 8 = rd.next.z3 ∧
          readWords im (c3Sp + 64#32) 8 = u' ∧
          (0 < iter → im.readWord ((c3Sp + 96#32).extractLsb' 2 10) = c3PackedWord (iter - 1)) ∧
          c.trapped = false ∧ c.pendingWb = none ∧
          c.pc = (if 0 < iter then 0x0eac#32 else 0x0f2c#32) ∧ c.regs.X2 = c3Sp) := by
    intro evVal
    let cW : BioCoreState := { setSReg cWP .x13 evVal with pc := 0x0efc#32 }
    have hcW_sp : cW.regs.X2 = c3Sp := by simpa [cW, cWP, evalSLBlock4, c3WaitPrepOps, execMini4,
      setSReg, BioRegs.set] using hsp2'
    have hcW_nt : cW.trapped = false := hnt2
    have hcW_np : cW.pendingWb = none := hnp2
    -- 4. Call `fe_add_x19`: `0x0efc` addi a0, sp, 32 ; `0x0f00` jal ra, 0x0008
    have hCA := coreIoExec_of_slBlock4 3 1 0x0efc c3CallAddOps cW im1 [] c3Drv_dec2.2.2.2.1
      hld1 hcW_nt hcW_np rfl (by dsimp [SLBlock4Pre, c3CallAddOps, Mini4Pre]; exact ⟨trivial,
        trivial⟩)
    let cCA := (evalSLBlock4 c3CallAddOps cW im1 []).1
    have hpcCA : cCA.pc = 0x0f00#32 := by
      dsimp only [cCA, cW, evalSLBlock4, c3CallAddOps, execMini4]; decide
    have hJA := coreIoExec_jal4_tgt 3 0x0f00 .x1 (-3832) 4 0x0f04#32 0x0008#32
      cCA im1 c3Drv_dec2.2.2.2.2.1 (by decide) (by decide) hCA.2.1 hCA.2.2.2.1 hCA.2.2.2.2 hpcCA
    let cJA : BioCoreState := { setSReg cCA .x1 0x0f04#32 with pc := 0x0008#32 }
    have hcJA_sp : cJA.regs.X2 = c3Sp := by
      dsimp only [cJA, cCA, evalSLBlock4, c3CallAddOps, execMini4, setSReg, BioRegs.set]
      exact hcW_sp
    have hcJA_a0 : cJA.regs.X10 = c3Sp + 32#32 := by
      dsimp only [cJA, cCA, evalSLBlock4, c3CallAddOps, execMini4, evalImmOp4, getSReg, setSReg,
        BioRegs.get, BioRegs.set]
      rw [hcW_sp]; rfl
    rcases fe_add_x19_exec cJA im1 rd.x3s hlens.2.2.1 hld1 hCA.2.2.2.1 hCA.2.2.2.2 rfl
      (by rw [hcJA_sp]; decide) (by rw [hcJA_sp]; decide)
      (by rw [hcJA_a0]; decide) (by rw [hcJA_a0]; decide) (by rw [hcJA_a0]; decide)
      (Or.inr (Or.inl (by rw [hcJA_sp, hcJA_a0]; decide)))
      (Or.inr (by rw [hcJA_sp, hcJA_a0]; decide)) with
      ⟨c3, im2, heAdd, hld2, hag2, hrd2, hnt3, hnp3, hpc3, _, hsp3, ha03⟩
    rw [hcJA_sp, hrd1, hpk_1, hpSt.2.1] at heAdd
    rw [hcJA_a0] at hag2 ha03
    rw [hcJA_sp, hcJA_a0, hrd1, drv_pfAdd8_comm] at hrd2
    rw [hcJA_sp] at hsp3
    have hpc3' : c3.pc = 0x0f04#32 := by
      rw [hpc3]; dsimp only [cJA, setSReg, BioRegs.set]; decide
    have hx1_2 : readWords im2 (c3Sp + 64#32) 8 = u' := by
      rw [c3_readWords_eq_of_agree (by decide) (by decide) hag2 (by decide), hx1_1]
    have hpk_2 : im2.readWord ((c3Sp + 96#32).extractLsb' 2 10) = c3PackedWord iter := by
      rw [hag2 _ (by decide), hpk_1]
    -- 5. Call `fe_mul`: `0x0f04` mv a2, a0 ; `0x0f08` jal ra, 0x01a8
    have hCM := coreIoExec_of_slBlock4 3 1 0x0f04 c3CallMulOps c3 im2 [] c3Drv_dec2.2.2.2.2.2.1
      hld2 hnt3 hnp3 hpc3'
      (by dsimp [SLBlock4Pre, c3CallMulOps, Mini4Pre]; exact ⟨trivial, trivial⟩)
    let cCM := (evalSLBlock4 c3CallMulOps c3 im2 []).1
    have hpcCM : cCM.pc = 0x0f08#32 := by
      dsimp only [cCM, evalSLBlock4, c3CallMulOps, execMini4]; rw [hpc3']; decide
    have hJM := coreIoExec_jal4_tgt 3 0x0f08 .x1 (-3424) 4 0x0f0c#32 0x01a8#32
      cCM im2 c3Drv_dec2.2.2.2.2.2.2.1 (by decide) (by decide) hCM.2.1 hCM.2.2.2.1 hCM.2.2.2.2 hpcCM
    let cJM : BioCoreState := { setSReg cCM .x1 0x0f0c#32 with pc := 0x01a8#32 }
    have hcJM_sp : cJM.regs.X2 = c3Sp := by
      dsimp only [cJM, cCM, evalSLBlock4, c3CallMulOps, execMini4, setSReg, BioRegs.set]; exact hsp3
    have hcJM_a2 : cJM.regs.X12 = c3Sp + 32#32 := by
      dsimp only [cJM, cCM, evalSLBlock4, c3CallMulOps, execMini4, evalImmOp4, getSReg, setSReg,
        BioRegs.get, BioRegs.set]
      rw [ha03, show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]
    rcases fe_mul_c3_exec cJM im2 rd.B hlens.2.2.2.2.2.1 hld2 hCM.2.2.2.1 hCM.2.2.2.2 rfl
      (by rw [hcJM_sp]; decide) (by rw [hcJM_sp]; decide) (by rw [hcJM_sp]; decide)
      (by rw [hcJM_a2]; decide) (by rw [hcJM_a2]; decide)
      (Or.inr (by rw [hcJM_sp, hcJM_a2]; decide)) with
      ⟨c4, im3, heMul, hld3, hag3, hrd3, hnt4, hnp4, hpc4, _, hsp4, ha04, ha24⟩
    rw [hcJM_sp] at hag3 hsp4 ha04
    have hC_len : (pfAdd8 rd.x3s rd.z3s).length = 8 := hlens.2.2.2.2.2.2.1
    rw [hcJM_sp, hcJM_a2, hrd2, drv_win4Mul16_comm hlens.2.2.2.2.2.1 hC_len] at hrd3
    rw [hcJM_a2, hrd2, drv_win4Mul16_comm hlens.2.2.2.2.2.1 hC_len] at ha24
    have hrd3' : readWords im3 (c3Sp + 32#32) 8 = rd.CB := hrd3
    have hpc4' : c4.pc = 0x0f0c#32 := by
      rw [hpc4]; dsimp only [cJM, setSReg, BioRegs.set]; decide
    have hx1_3 : readWords im3 (c3Sp + 64#32) 8 = u' := by
      have hag3' : imemAgreeOutside im2 im3 (c3Sp.toNat / 4 - 14) (c3Sp.toNat / 4 + 16) := by
        intro idx hidx; apply hag3 idx <;> omega
      rw [c3_readWords_eq_of_agree (by decide) (by decide) hag3' (by decide), hx1_2]
    have hpk_3 : im3.readWord ((c3Sp + 96#32).extractLsb' 2 10) = c3PackedWord iter := by
      rw [hag3 _ (by decide) (by decide), hpk_2]
    -- 6. Call `fe_sub_x19_a` (`0x0f0c` jal ra, 0x00d4) -> `c3_fe_sqr_stream_t` -> `fe_mul_lo2_3way`
    have hJS := coreIoExec_jal4_tgt 3 0x0f0c .x1 (-3640) 4 0x0f10#32 0x00d4#32
      c4 im3 c3Drv_dec2.2.2.2.2.2.2.2 (by decide) (by decide) hld3 hnt4 hnp4 hpc4'
    let cJS : BioCoreState := { setSReg c4 .x1 0x0f10#32 with pc := 0x00d4#32 }
    have hcb7 : cJS.regs.X12 = im3.readWord ((c3Sp + 32#32 + 28#32).extractLsb' 2 10) := by
      dsimp only [cJS, setSReg, BioRegs.set]
      rw [ha24, ← hrd3]
      simp only [readWords, BitVec.add_assoc, List.getD, List.getElem?_cons_succ,
        List.getElem?_cons_zero, Option.getD_some]
      rfl
    have hcJS_a0 : cJS.regs.X10 = c3Sp + 32#32 := ha04
    rcases fe_sub_x19_a_head_exec cJS im3 rd.DA hlens.2.2.2.2.2.2.2.2.2.2.1 hld3 hnt4 hnp4 rfl
      (by rw [hcJS_a0]; decide) (by rw [hcJS_a0]; decide) (by rw [hcJS_a0]; exact hcb7) with
      ⟨c5, heSub, hnt5, hnp5, hpc5, hra5, hsp5, ha05, hregs5⟩
    rw [hcJS_a0, hrd3'] at heSub hregs5
    have hsp5' : c5.regs.X2 = c3Sp := by rw [hsp5]; exact hsp4
    have hra5' : c5.regs.X1 = 0x0f10#32 := hra5
    rcases c3_fe_sqr_stream_t_exec c5 im3 hld3 hnt5 hnp5 hpc5
      (by rw [hsp5']; decide) (by rw [hsp5']; decide) (by rw [hsp5']; decide) with
      ⟨c6, im4, heSqr, hld4, hag4, hra4, ht01_4, hnt6, hnp6, hpc6, hsp6, ha06⟩
    rw [hregs5] at heSqr ht01_4
    have htsq_def : reduce512_8 (combaSqr16 (pfSub8 rd.DA rd.CB)) = rd.tSq := rfl
    rw [htsq_def] at heSqr ht01_4
    rw [hsp5'] at hag4 hra4 ht01_4 hsp6 ha06
    rw [hra5'] at hra4
    have hx1_4 : readWords im4 (c3Sp + 64#32) 8 = u' := by
      have hag4' : imemAgreeOutside im3 im4 (c3Sp.toNat / 4 - 14) (c3Sp.toNat / 4 + 10) := by
        intro idx hidx; apply hag4 idx <;> omega
      rw [c3_readWords_eq_of_agree (by decide) (by decide) hag4' (by decide), hx1_3]
    have hpk_4 : im4.readWord ((c3Sp + 96#32).extractLsb' 2 10) = c3PackedWord iter := by
      rw [hag4 _ (by decide) (by decide), hpk_3]
    have hsp'Eq : c3Sp + (-56 : Int64).toBitVec.setWidth 32 = 0x0f64#32 := by decide
    have hsp6' : c6.regs.X2 = 0x0f64#32 := by rw [hsp6, hsp'Eq]
    rcases fe_mul_lo2_3way_exec c6 im4 rd.rMid rd.rHi
      hlens.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hlens.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      hld4 hnt6 hnp6 hpc6 (by rw [hsp6']; decide)
      (by rw [hsp6']; decide) (by rw [hsp6']; decide)
      (by rw [ha06, hsp6']; decide) with
      ⟨c7, im5, heLo2, hld5, hag5, hrd5, hnt7, hnp7, hpc7, _, hsp7⟩
    rw [hsp6'] at hag5 hrd5 hpc7 hsp7
    have ht0_eq : im4.readWord (((0x0f64#32 : BitVec 32) + 88#32).extractLsb' 2 10) =
      rd.tSq.getD 0 0#32 := by
      have h1 := congrArg (fun l => l.getD 0 0#32) ht01_4
      simp only [readWords, List.getD, List.getElem?_cons_zero, Option.getD_some,
        List.getElem?_take_of_lt (by decide : 0 < 2)] at h1
      rw [show (0x0f64#32 : BitVec 32) + 88#32 = c3Sp + 32#32 by decide]; exact h1
    have ht1_eq : im4.readWord (((0x0f64#32 : BitVec 32) + 92#32).extractLsb' 2 10) =
      rd.tSq.getD 1 0#32 := by
      have h1 := congrArg (fun l => l.getD 1 0#32) ht01_4
      simp only [readWords, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.getD_some,
        List.getElem?_take_of_lt (by decide : 1 < 2)] at h1
      rw [show (0x0f64#32 : BitVec 32) + 92#32 = c3Sp + 32#32 + 4#32 by decide]; exact h1
    have hx1_lo2 : readWords im4 ((0x0f64#32 : BitVec 32) + 120#32) 8 = u' := by
      rw [show (0x0f64#32 : BitVec 32) + 120#32 = c3Sp + 64#32 by decide]; exact hx1_4
    have hra_lo2 : im4.readWord (((0x0f64#32 : BitVec 32) + 48#32).extractLsb' 2 10) =
      0x0f10#32 := by
      rw [← hsp'Eq]; exact hra4
    rw [ht0_eq, ht1_eq, hx1_lo2] at hrd5
    rw [hra_lo2] at hpc7
    have hx1_5 : readWords im5 (c3Sp + 64#32) 8 = u' := by
      have hag5' : imemAgreeOutside im4 im5 (0x0f64 / 4) (0x0f64 / 4 + 22) := by
        intro idx hidx
        have h985 : (0x0f64#32 : BitVec 32).toNat / 4 = 0x0f64 / 4 := rfl
        apply hag5 idx <;> omega
      rw [c3_readWords_eq_of_agree (by decide) (by decide) hag5' (by decide), hx1_4]
    have hpk_5 : im5.readWord ((c3Sp + 96#32).extractLsb' 2 10) = c3PackedWord iter := by
      rw [hag5 _ (by decide) (by decide), hpk_4]
    -- 7. Barrier & loop control (`0x0f10..0x0f28`)
    have hsp7' : c7.regs.X2 = c3Sp := by rw [hsp7]; decide
    have hpc7' : c7.pc = 0x0f10#32 := by rw [hpc7]; decide
    have hBarStep : CoreIoExec 3
        [(0x0f10#32, .pure), (0x0f14#32, .pure), (0x0f18#32, .pure),
         (0x0f1c#32, .evClr (c3ClrMask iter)), (0x0f1e#32, .evSet (c3BarrierMask iter)),
         (0x0f20#32, .pure), (0x0f24#32, .pure), (0x0f28#32, .pure)]
        (fun c im => c = c7 ∧ im = im5)
        (fun c im =>
          coreImemLoaded 3 im ∧
          readWords im c3Sp 8 = rd.next.z3 ∧
          readWords im (c3Sp + 64#32) 8 = u' ∧
          (0 < iter → im.readWord ((c3Sp + 96#32).extractLsb' 2 10) = c3PackedWord (iter - 1)) ∧
          c.trapped = false ∧ c.pendingWb = none ∧
          c.pc = (if 0 < iter then 0x0eac#32 else 0x0f2c#32) ∧ c.regs.X2 = c3Sp) := by
      rcases c7 with ⟨pc', ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
        gm, em, tr, pw⟩
      dsimp only at hnt7 hnp7 hpc7' hsp7' ⊢
      subst tr; subst pw; subst pc'; subst hsp7'
      let c7' : BioCoreState :=
        ⟨0x0f10#32, ⟨x1, c3Sp, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
         gm, em, false, none⟩
      have hB := coreIoExec_of_slBlock4 3 7 0x0f10 c3BarrierOps c7' im5 [] c3Drv_dec3.1
        hld5 rfl rfl rfl (by
          dsimp only [SLBlock4Pre, c3BarrierOps, Mini4Pre, execMini4, getSReg, setSReg, BioRegs.get,
            BioRegs.set, c7']
          exact ⟨c3_local_addr_ok 96 (by decide) (by decide), trivial, trivial, trivial, trivial,
            trivial, c3_stack_addr_ok 96 (by decide) (by decide), trivial⟩)
      dsimp only [evalSLBlock4, c3BarrierOps, execMini4, evalImmOp4, getSReg, setSReg,
        BioRegs.get, BioRegs.set, c7'] at hB
      rcases hB with ⟨hexB, hldB, _, _, _⟩
      simp only [show (96 : Int64).toBitVec.setWidth 32 = 96#32 from rfl, hpk_5,
        show (510 : Int64).toBitVec.setWidth 32 = 0x1fe#32 from rfl,
        show (6 : Int64).toBitVec.setWidth 32 = 6#32 from rfl, hpSt.2.2.1,
        show (0x0f10#32 : BitVec 32) + 4#32 = 0x0f14#32 by decide,
        show (0x0f14#32 : BitVec 32) + 4#32 = 0x0f18#32 by decide,
        show (0x0f18#32 : BitVec 32) + 4#32 = 0x0f1c#32 by decide,
        show (0x0f1c#32 : BitVec 32) + 2#32 = 0x0f1e#32 by decide,
        show (0x0f1e#32 : BitVec 32) + 2#32 = 0x0f20#32 by decide,
        show (0x0f20#32 : BitVec 32) + 4#32 = 0x0f24#32 by decide,
        show (0x0f24#32 : BitVec 32) + 4#32 = 0x0f28#32 by decide] at hexB hldB
      let nextPk := (c3PackedWord iter ^^^ 0x1fe#32) + (-512 : Int64).toBitVec.setWidth 32
      let im6 := im5.writeWord ((c3Sp + 96#32).extractLsb' 2 10) nextPk
      let cB : BioCoreState :=
        ⟨0x0f28#32, ⟨x1, c3Sp, x3, x4, x5, x6, x7, x8, x9, nextPk, x11,
          c3PackedWord iter &&& 6#32, c3PackedWord iter ^^^ 0x1fe#32, x14, x15⟩,
         gm, em, false, none⟩
      have hBr := coreIoExec_branch4_tgt 3 0x0f28 3 .x10 .x0 (-124) 4 0x0eac#32 0x0f2c#32
        cB im6 c3Drv_dec3.2.1 (by decide) (by decide) hldB rfl rfl rfl
      have hcondB : (!((getSReg cB .x10).slt (getSReg cB .x0))) = !decide (iter = 0) := by
        dsimp only [getSReg, BioRegs.get, cB, nextPk]; rw [hpSt.2.2.2.2]
      have hBr' : CoreIoExec 3 [(0x0f28#32, .pure)] (fun c im => c = cB ∧ im = im6)
          (fun c im => c = { cB with
            pc := (if !decide (iter = 0) then 0x0eac#32 else 0x0f2c#32) } ∧ im = im6) :=
        hBr.conseq (fun _ _ h => h) (fun c im ⟨hc, hi⟩ => ⟨by simpa only [hcondB] using hc, hi⟩)
      have hcB := hexB.trans hBr'
      simp only [List.cons_append, List.nil_append] at hcB
      refine hcB.conseq (fun _ _ h => h) ?_
      rintro cF imF ⟨hcEq, himEq⟩
      rw [hcEq, himEq]
      refine ⟨hldB, ?_, ?_, ?_, rfl, rfl, ?_, rfl⟩
      · have hag6 : imemAgreeOutside im5 im6 1023 1024 :=
          imemAgreeOutside_writeWord (by decide) (by decide) _
        rw [c3_readWords_eq_of_agree (by decide) (by decide) hag6 (by decide)]
        rw [show (0x0f64#32 : BitVec 32) + 56#32 = c3Sp by decide] at hrd5
        exact hrd5
      · have hag6 : imemAgreeOutside im5 im6 1023 1024 :=
          imemAgreeOutside_writeWord (by decide) (by decide) _
        rw [c3_readWords_eq_of_agree (by decide) (by decide) hag6 (by decide), hx1_5]
      · intro hpos
        rw [readWord_writeWord_ite, beq_self_eq_true]
        exact hpSt.2.2.2.1 hpos
      · by_cases hz : iter = 0
        · subst hz; simp
        · simp [hz, show 0 < iter by omega]
    have hCA' : CoreIoExec 3 [(0x0efc#32, .pure)]
        (fun c im => c = cW ∧ im = im1) (fun c im => c = cCA ∧ im = im1) := hCA.1
    have hCM' : CoreIoExec 3 [(0x0f04#32, .pure)]
        (fun c im => c = c3 ∧ im = im2) (fun c im => c = cCM ∧ im = im2) := hCM.1
    have hAll2 := hCA'.trans (hJA.trans (heAdd.trans (hCM'.trans (hJM.trans (heMul.trans
      (hJS.trans (heSub.trans (heSqr.trans (heLo2.trans hBarStep)))))))))
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using hAll2
  have hTail := coreIoExec_exists_left hAfterWait
  have hFull := hLH.1.trans (heSw.trans (hWP.1.trans (hEW'.trans hTail)))
  simpa only [c3RoundTr, List.headD_cons, List.append_assoc, List.cons_append,
    List.nil_append] using hFull

private theorem c3_ladder_loop_exec (k' u' : List (BitVec 32)) (hu : u'.length = 8) :
    ∀ (n : Nat), n ≤ 255 →
    ∀ (st : Ladder4State),
      st.x2.length = 8 → st.z2.length = 8 → st.x3.length = 8 → st.z3.length = 8 →
      CoreIoExec 3 (c3LadderLoopTr k' u' n st)
        (fun c im =>
          coreImemLoaded 3 im ∧
          readWords im c3Sp 8 = st.z3 ∧
          readWords im (c3Sp + 64#32) 8 = u' ∧
          (0 < n → im.readWord ((c3Sp + 96#32).extractLsb' 2 10) = c3PackedWord (n - 1)) ∧
          c.trapped = false ∧ c.pendingWb = none ∧
          c.pc = (if 0 < n then 0x0eac#32 else 0x0f2c#32) ∧ c.regs.X2 = c3Sp)
        (fun c im =>
          let stF := ladder4Loop k' u' n st
          coreImemLoaded 3 im ∧
          readWords im c3Sp 8 = stF.z3 ∧
          readWords im (c3Sp + 64#32) 8 = u' ∧
          c.trapped = false ∧ c.pendingWb = none ∧
          c.pc = 0x0f2c#32 ∧ c.regs.X2 = c3Sp) := by
  intro n
  induction n with
  | zero =>
    intro _ st _ _ _ _
    exact .nil fun c im ⟨hld, hz3, hx1, _, hnt, hnp, hpc, hsp⟩ =>
      ⟨hld, hz3, hx1, hnt, hnp, by simpa using hpc, hsp⟩
  | succ m ih =>
    intro hm st hx2 hz2 hx3 hz3
    have hlens := ladder4Round_all_lens hu (kt := scalarBitMask k' m) hx2 hz2 hx3 hz3
    have hOne := coreIoExec_of_forall (P := fun c im =>
        coreImemLoaded 3 im ∧ readWords im c3Sp 8 = st.z3 ∧ readWords im (c3Sp + 64#32) 8 = u' ∧
        (0 < m + 1 → im.readWord ((c3Sp + 96#32).extractLsb' 2 10) = c3PackedWord (m + 1 - 1)) ∧
        c.trapped = false ∧ c.pendingWb = none ∧
        c.pc = (if 0 < m + 1 then 0x0eac#32 else 0x0f2c#32) ∧ c.regs.X2 = c3Sp)
      fun c0 im0 ⟨hld, hz3M, hx1M, hpkM, hnt, hnp, hpc, hsp⟩ =>
        c3_round_exec m (by omega) u' hu (scalarBitMask k' m) st hx2 hz2 hx3 hz3
          c0 im0 hld hnt hnp (by simpa using hpc) hsp hz3M hx1M (hpkM (Nat.succ_pos m))
    exact hOne.trans
      (ih (by omega) _ hlens.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hlens.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        hlens.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hlens.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private theorem c3_final_cswap_exec (z3 z2 : List (BitVec 32))
    (h3 : z3.length = 8) (h2 : z2.length = 8)
    (c0 : BioCoreState) (im0 : Imem)
    (hload : coreImemLoaded 3 im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x0f2c#32) (hsp : c0.regs.X2 = c3Sp) (hz3M : readWords im0 c3Sp 8 = z3) :
    CoreIoExec 3 (c3FinalCswapTr z3 z2)
      (fun c im => c = c0 ∧ im = im0)
      (fun c im => CoreEndState 3 c im ∧ c.pc = 0x0f3c#32) := by
  rcases z3 with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7,
    _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    (try simp at h3; done)
  rcases z2 with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7,
    _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    (try simp at h2; done)
  have hH := coreIoExec_of_slBlock4 3 2 0x0f2c c3FinHeadOps c0 im0 [] c3Drv_dec3.2.2.1
    hload hnt hnp hpc (by dsimp [SLBlock4Pre, c3FinHeadOps, Mini4Pre]; exact ⟨trivial, trivial,
      trivial⟩)
  let cH := (evalSLBlock4 c3FinHeadOps c0 im0 []).1
  have hstep : ∀ (k : Nat) (hk : k < 8) (w3 w2 : BitVec 32) (cA : BioCoreState),
      cA.trapped = false → cA.pendingWb = none → cA.pc = 0x0f30#32 →
      cA.regs.X10 = c3Sp + BitVec.ofNat 32 (4 * k) → cA.regs.X11 = BitVec.ofNat 32 (8 - k) →
      im0.readWord ((c3Sp + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10) = w3 →
      ∃ cB : BioCoreState,
        CoreIoExec 3
          [(0x0f30#32, .pure), (0x0f32#32, .fifoPop 3 w2), (0x0f34#32, .fifoPush 1 w3),
           (0x0f36#32, .pure), (0x0f38#32, .pure), (0x0f3a#32, .pure)]
          (fun c im => c = cA ∧ im = im0) (fun c im => c = cB ∧ im = im0) ∧
        cB.trapped = false ∧ cB.pendingWb = none ∧
        cB.pc = (if k < 7 then 0x0f30#32 else 0x0f3c#32) ∧
        cB.regs.X10 = c3Sp + BitVec.ofNat 32 (4 * (k + 1)) ∧
        cB.regs.X11 = BitVec.ofNat 32 (8 - (k + 1)) := by
    intro k hk w3 w2 cA hntA hnpA hpcA hx10A hx11A hrdA
    rcases cA with ⟨pc', ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
      gm, em, tr, pw⟩
    dsimp only at hntA hnpA hpcA hx10A hx11A ⊢
    subst tr; subst pw; subst pc'; subst hx10A; subst hx11A
    let cA' : BioCoreState :=
      ⟨0x0f30#32, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, c3Sp + BitVec.ofNat 32 (4 * k),
        BitVec.ofNat 32 (8 - k), x12, x13, x14, x15⟩, gm, em, false, none⟩
    have h0 : c3Sp + BitVec.ofNat 32 (4 * k) + (0 : Int64).toBitVec.setWidth 32 =
        c3Sp + BitVec.ofNat 32 (4 * k) := by
      rw [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]
    have hB := coreIoExec_of_slBlock4 3 5 0x0f30 c3FinBodyOps cA' im0 [w2] c3Drv_dec3.2.2.2.1
      hload rfl rfl rfl (by
        dsimp only [SLBlock4Pre, c3FinBodyOps, Mini4Pre, execMini4, getSReg, BioRegs.get, cA']
        refine ⟨?_, List.cons_ne_nil _ _, trivial, trivial, trivial, trivial⟩
        rw [h0]; exact c3_local_addr_ok (4 * k) (by omega) (by omega))
    dsimp only [evalSLBlock4, c3FinBodyOps, execMini4, evalImmOp4, getSReg, setSReg,
      BioRegs.get, BioRegs.set, cA'] at hB
    have hx11' : BitVec.ofNat 32 (8 - k) + (-1 : Int64).toBitVec.setWidth 32 =
        BitVec.ofNat 32 (8 - (k + 1)) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      have : ((-1 : Int64).toBitVec.setWidth 32).toNat = 2 ^ 32 - 1 := by decide
      rw [this]; omega
    have hx10' : c3Sp + BitVec.ofNat 32 (4 * k) + (4 : Int64).toBitVec.setWidth 32 =
        c3Sp + BitVec.ofNat 32 (4 * (k + 1)) := by
      rw [BitVec.add_assoc]; apply congrArg (c3Sp + ·); apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_add]; omega
    rcases hB with ⟨hexB, _, _, _, _⟩
    simp only [List.headD_cons, h0, hrdA, hx10', hx11',
      show (0x0f30#32 : BitVec 32) + 2#32 = 0x0f32#32 by decide,
      show (0x0f32#32 : BitVec 32) + 2#32 = 0x0f34#32 by decide,
      show (0x0f34#32 : BitVec 32) + 2#32 = 0x0f36#32 by decide,
      show (0x0f36#32 : BitVec 32) + 2#32 = 0x0f38#32 by decide,
      show (0x0f38#32 : BitVec 32) + 2#32 = 0x0f3a#32 by decide] at hexB
    let cM : BioCoreState :=
      ⟨0x0f3a#32, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, c3Sp + BitVec.ofNat 32 (4 * (k + 1)),
        BitVec.ofNat 32 (8 - (k + 1)), x12, w2, w3, x15⟩, gm, em, false, none⟩
    have hBr := coreIoExec_branch4_tgt 3 0x0f3a 1 .x11 .x0 (-10) 2 0x0f30#32 0x0f3c#32
      cM im0 c3Drv_dec3.2.2.2.2.1 (by decide) (by decide) hload rfl rfl rfl
    have hcond : (getSReg cM .x11 != getSReg cM .x0) = decide (k < 7) := by
      dsimp only [getSReg, BioRegs.get, cM]
      by_cases h7 : k < 7
      · simp only [h7, decide_true, bne_iff_ne, ne_eq]
        intro heq
        have ht := congrArg BitVec.toNat heq
        simp only [BitVec.toNat_ofNat] at ht
        omega
      · have hk7 : 8 - (k + 1) = 0 := by omega
        simp [h7, hk7]
    have hBr' : CoreIoExec 3 [(0x0f3a#32, .pure)] (fun c im => c = cM ∧ im = im0)
        (fun c im => c = { cM with
          pc := (if decide (k < 7) then 0x0f30#32 else 0x0f3c#32) } ∧ im = im0) :=
      hBr.conseq (fun _ _ h => h) (fun c im ⟨hc, hi⟩ => ⟨by simpa only [hcond] using hc, hi⟩)
    have hc := hexB.trans hBr'
    simp only [List.cons_append, List.nil_append] at hc
    refine ⟨_, hc, rfl, rfl, ?_, rfl, rfl⟩
    by_cases h7 : k < 7 <;> simp [h7]
  simp only [readWords, BitVec.add_assoc, List.cons.injEq, and_true] at hz3M
  rcases hz3M with ⟨hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7⟩
  have hpcF0 : cH.pc = 0x0f30#32 := by
    dsimp only [cH, evalSLBlock4, c3FinHeadOps, execMini4]; rw [hpc]; decide
  have hx10F0 : cH.regs.X10 = c3Sp + BitVec.ofNat 32 (4 * 0) := by
    dsimp only [cH, evalSLBlock4, c3FinHeadOps, execMini4, evalBinOp4, getSReg, setSReg,
      BioRegs.get, BioRegs.set]
    rw [hsp, BitVec.zero_add, show BitVec.ofNat 32 (4 * 0) = 0#32 from rfl, BitVec.add_zero]
  have hx11F0 : cH.regs.X11 = BitVec.ofNat 32 (8 - 0) := by
    dsimp only [cH, evalSLBlock4, c3FinHeadOps, execMini4, evalImmOp4, getSReg, setSReg,
      BioRegs.get, BioRegs.set]; decide
  rcases hstep 0 (by decide) a0 b0 cH hH.2.2.2.1 hH.2.2.2.2 hpcF0 hx10F0 hx11F0
    (by simpa using hw0) with ⟨c1, he0, hnt1, hnp1, hpc1, hx101, hx111⟩
  rcases hstep 1 (by decide) a1 b1 c1 hnt1 hnp1 (by simpa using hpc1) hx101 hx111
    (by simpa using hw1) with ⟨c2, he1, hnt2, hnp2, hpc2, hx102, hx112⟩
  rcases hstep 2 (by decide) a2 b2 c2 hnt2 hnp2 (by simpa using hpc2) hx102 hx112
    (by simpa using hw2) with ⟨c3, he2, hnt3, hnp3, hpc3, hx103, hx113⟩
  rcases hstep 3 (by decide) a3 b3 c3 hnt3 hnp3 (by simpa using hpc3) hx103 hx113
    (by simpa using hw3) with ⟨c4, he3, hnt4, hnp4, hpc4, hx104, hx114⟩
  rcases hstep 4 (by decide) a4 b4 c4 hnt4 hnp4 (by simpa using hpc4) hx104 hx114
    (by simpa using hw4) with ⟨c5, he4, hnt5, hnp5, hpc5, hx105, hx115⟩
  rcases hstep 5 (by decide) a5 b5 c5 hnt5 hnp5 (by simpa using hpc5) hx105 hx115
    (by simpa using hw5) with ⟨c6, he5, hnt6, hnp6, hpc6, hx106, hx116⟩
  rcases hstep 6 (by decide) a6 b6 c6 hnt6 hnp6 (by simpa using hpc6) hx106 hx116
    (by simpa using hw6) with ⟨c7, he6, hnt7, hnp7, hpc7, hx107, hx117⟩
  rcases hstep 7 (by decide) a7 b7 c7 hnt7 hnp7 (by simpa using hpc7) hx107 hx117
    (by simpa using hw7) with ⟨c8, he7, hnt8, hnp8, hpc8, _, _⟩
  have hAll := hH.1.trans (he0.trans (he1.trans (he2.trans (he3.trans (he4.trans (he5.trans
    (he6.trans he7)))))))
  have hAll' : CoreIoExec 3 (c3FinalCswapTr [a0, a1, a2, a3, a4, a5, a6, a7] [b0, b1, b2, b3, b4,
    b5, b6, b7])
      (fun c im => c = c0 ∧ im = im0) (fun c im => c = c8 ∧ im = im0) := by
    simpa only [c3FinalCswapTr, List.zipWith, List.flatten, List.append_eq, List.cons_append,
      List.nil_append, List.append_assoc] using hAll
  refine hAll'.conseq (fun _ _ h => h) ?_
  rintro c im ⟨hcEq, himEq⟩
  rw [hcEq, himEq]
  have hpc8' : c8.pc = 0x0f3c#32 := by simpa using hpc8
  exact ⟨coreEndState_selfLoop 3 (by decide) 0x0f3c 2 c8 im0 c3Drv_dec3.2.2.2.2.2 hload hnt8 hnp8
    hpc8', hpc8'⟩

public section

/-- **Complete Core 3 Full-Program `CoreIoExec 3` Theorem (Zero-Kraken-TCB):**
Executes `x25519_4core_c3` from any reset state (`pc = 0x0000`, `trapped = false`,
`pendingWb = none`) through `_start`, `main` init, all 255 Montgomery ladder rounds, and
final `cswap(z3, z2)` to permanent park at `.Lc3_done` (`pc = 0x0f3c`). -/
theorem core3_full_exec (k u : List (BitVec 32)) (hu : u.length = 8)
    (c0 : BioCoreState) (im0 : Imem) (hload : coreImemLoaded 3 im0)
    (hnt : c0.trapped = false) (hnp : c0.pendingWb = none) (hpc : c0.pc = 0x0000#32) :
    CoreIoExec 3 (c3FullTr k u)
      (fun c im => c = c0 ∧ im = im0)
      (fun c im => CoreEndState 3 c im ∧ c.pc = 0x0f3c#32) := by
  let k' := clampK4 k
  let u' := clearU4 u
  have hu' : u'.length = 8 := by
    rcases u with _ | ⟨u0, _ | ⟨u1, _ | ⟨u2, _ | ⟨u3, _ | ⟨u4, _ | ⟨u5, _ | ⟨u6, _ | ⟨u7,
      _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
      (try simp at hu; done)
    rfl
  rcases c3_init_exec c0 im0 u' hu' hload hnt hnp hpc with
    ⟨c1, im1, heInit, hld1, hz3_1, hx1_1, hpk_1, hnt1, hnp1, hpc1, hsp1⟩
  have hLoop := c3_ladder_loop_exec k' u' hu' 255 (Nat.le_refl 255) (ladder4Init u') rfl rfl hu' rfl
  have hl255 := map_fst_c3LadderLoopTr 255 k' u' k' u' hu' hu' (ladder4Init u') (ladder4Init u')
    rfl rfl hu' rfl rfl rfl hu' rfl
  have hFin := coreIoExec_of_forall (P := fun c im =>
      let stF := ladder4Loop k' u' 255 (ladder4Init u')
      coreImemLoaded 3 im ∧ readWords im c3Sp 8 = stF.z3 ∧ readWords im (c3Sp + 64#32) 8 = u' ∧
      c.trapped = false ∧ c.pendingWb = none ∧ c.pc = 0x0f2c#32 ∧ c.regs.X2 = c3Sp)
    fun cF imF ⟨hld, hz3M, _, hntF, hnpF, hpcF, hspF⟩ =>
      c3_final_cswap_exec (ladder4After255 k' u').z3 (ladder4After255 k' u').z2
        hl255.2.2.2.2 hl255.2.2.1 cF imF hld hntF hnpF hpcF hspF hz3M
  have h12 := (heInit.conseq (fun _ _ h => h) (fun c im ⟨h1, h2⟩ => by
    subst h1; subst h2
    exact ⟨hld1, hz3_1, hx1_1, fun _ => hpk_1, hnt1, hnp1, by simpa using hpc1, hsp1⟩)).trans hLoop
  exact h12.trans hFin

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio
