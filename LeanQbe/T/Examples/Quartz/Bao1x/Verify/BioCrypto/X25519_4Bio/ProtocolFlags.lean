/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio.ProtocolToks

/-!
# 4-Core X25519 Secret-Independent `ioFlags`, PCs & Halt Properties (`ProtocolFlags`)

Proves secret-independent `ioFlags`, `map Prod.fst` PC projections, and Core 0 halt termination
for `x4FullTr` across all 4 cores (`c0..c3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa

private theorem fid0_val : (0 : FifoId).val = 0 := rfl
private theorem fid1_val : (1 : FifoId).val = 1 := rfl
private theorem fid2_val : (2 : FifoId).val = 2 := rfl
private theorem fid3_val : (3 : FifoId).val = 3 := rfl

public section

/-- Core 0's full trace ends in the hardware halt instruction `(0x0f0a#32, .halt)`. -/
theorem x4LastIo0 (k u : List (BitVec 32)) :
    ∃ pc op, isIoOp op = true ∧ x4FullTr k u 0 = (x4FullTr k u 0).dropLast ++ [(pc, op)] := by
  refine ⟨0x0f0a#32, .halt, rfl, ?_⟩
  have hLastOf : ∀ u19 v19 fSign dFinal dInv out,
      ∃ p, c0SgLastAndOutTrOf u19 v19 fSign dFinal dInv out = p ++ [(0x0f0a#32, .halt)] := by
    intro u19 v19 fSign dFinal dInv out
    have hApp : ∀ (a : List (BitVec 32 × BioIoOp)),
        ∃ p, a ++ [(0x0f08#32, .fifoPushAny 3), (0x0f0a#32, .halt)] = p ++ [(0x0f0a#32, .halt)] :=
      fun a => ⟨a ++ [(0x0f08#32, .fifoPushAny 3)], by simp [List.append_assoc]⟩
    exact hApp _
  have hEq0 : x4FullTr k u 0 =
      (c0InitTr k u ++ c0LadderLoopTr (clampK4 k) (clearU4 u) 255 (ladder4Init (clearU4 u)) ++
        c0FinAndFreezeTr (ladder4After255 (clampK4 k) (clearU4 u)).x2
          (ladder4After255 (clampK4 k) (clearU4 u)).x3
          (ladder4FinalZ2 (clampK4 k) (clearU4 u))
          (feFreeze8 (ladder4FinalZ2 (clampK4 k) (clearU4 u))) ++
        c0SgLoopTr (feFreeze8 (ladder4FinalZ2 (clampK4 k) (clearU4 u))) 19) ++
      c0SgLastAndOutTr k u := by
    simp only [x4FullTr, fid0_val, c0FullTr, List.append_assoc]
  rw [hEq0]
  unfold c0SgLastAndOutTr
  dsimp only
  obtain ⟨p, hp⟩ := hLastOf _ _ _ _ _ _
  rw [hp, ← List.append_assoc, List.dropLast_concat]

/-- Secret-independent PC projection for all 4 cores. -/
theorem x4FullTr_pcs (k u : List (BitVec 32)) (hk : k.length = 8) (hu : u.length = 8)
    (cid : CoreId) : (x4FullTr k u cid).map Prod.fst = x4FullPcs cid := by
  rcases cid with ⟨c, hc⟩
  match c, hc with
  | 0, _ => exact c0FullTr_pcs k u hk hu
  | 1, _ => exact c1FullTr_pcs k u hk hu
  | 2, _ => exact c2FullTr_pcs k u hu
  | 3, _ => exact c3FullTr_pcs k u hu

private theorem ioFlags_map_flatten_eq {α : Type} (f : α → List (BitVec 32 × BioIoOp))
    (hf : ∀ a b, ioFlags (f a) = ioFlags (f b)) :
    ∀ {xs ys : List α}, xs.length = ys.length →
      ioFlags (xs.map f).flatten = ioFlags (ys.map f).flatten
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
    simp only [List.map_cons, List.flatten_cons, ioFlags_append, hf x y,
      ioFlags_map_flatten_eq f hf (Nat.succ.inj h)]

private theorem ioFlags_zipWith_flatten_eq {α β : Type}
    (f : α → β → List (BitVec 32 × BioIoOp))
    (hf : ∀ a1 b1 a2 b2, ioFlags (f a1 b1) = ioFlags (f a2 b2)) :
    ∀ {x1 y1 : List α} {x2 y2 : List β},
      x1.length = y1.length → x1.length = x2.length → y1.length = y2.length →
      ioFlags (List.zipWith f x1 x2).flatten = ioFlags (List.zipWith f y1 y2).flatten
  | [], [], [], [], _, _, _ => rfl
  | a1 :: x1, a2 :: y1, b1 :: x2, b2 :: y2, h1, h2, h3 => by
    simp only [List.zipWith_cons_cons, List.flatten_cons, ioFlags_append, hf a1 b1 a2 b2,
      ioFlags_zipWith_flatten_eq f hf (Nat.succ.inj h1) (Nat.succ.inj h2) (Nat.succ.inj h3)]

private theorem x4_ladLoop_ioFlags_indep (k' u' k0' u0' : List (BitVec 32))
    (hu' : u'.length = 8) (hu0' : u0'.length = 8)
    (cid' : CoreId) (n : Nat) (st1 st2 : Ladder4State)
    (hx21 : st1.x2.length = 8) (hz21 : st1.z2.length = 8)
    (hx31 : st1.x3.length = 8) (hz31 : st1.z3.length = 8)
    (hx22 : st2.x2.length = 8) (hz22 : st2.z2.length = 8)
    (hx32 : st2.x3.length = 8) (hz32 : st2.z3.length = 8) :
    ioFlags (match cid'.val with
      | 0 => c0LadderLoopTr k' u' n st1 | 1 => c1LadderLoopTr k' u' n st1
      | 2 => c2LadderLoopTr k' u' n st1 | _ => c3LadderLoopTr k' u' n st1) =
    ioFlags (match cid'.val with
      | 0 => c0LadderLoopTr k0' u0' n st2 | 1 => c1LadderLoopTr k0' u0' n st2
      | 2 => c2LadderLoopTr k0' u0' n st2 | _ => c3LadderLoopTr k0' u0' n st2) := by
  have hLenEq : ∀ {l1 l2 m1 m2 : List (BitVec 32 × BioIoOp)},
      ioFlags l1 = ioFlags l2 → ioFlags m1 = ioFlags m2 →
        ioFlags (l1 ++ m1) = ioFlags (l2 ++ m2) := fun h1 h2 => by
    rw [ioFlags_append, ioFlags_append, h1, h2]
  have hCswap : ∀ pc pf gf (a1 b1 a2 b2 : List (BitVec 32)),
      a1.length = 8 → b1.length = 8 → a2.length = 8 → b2.length = 8 →
      ioFlags (cswap2xTr pc pf gf a1 b1) = ioFlags (cswap2xTr pc pf gf a2 b2) :=
    fun pc pf gf a1 b1 a2 b2 ha1 hb1 ha2 hb2 => by
    match a1, ha1, b1, hb1, a2, ha2, b2, hb2 with
    | [_, _, _, _, _, _, _, _], _, [_, _, _, _, _, _, _, _], _,
      [_, _, _, _, _, _, _, _], _, [_, _, _, _, _, _, _, _], _ => rfl
  have hMul3 : ∀ base gf pf x0 x1 x2 y0 y1 y2 (o1 o2 : List (BitVec 32)),
      o1.length = 11 → o2.length = 11 →
      ioFlags (mul3RowsTr base gf pf x0 x1 x2 o1) =
        ioFlags (mul3RowsTr base gf pf y0 y1 y2 o2) :=
    fun base gf pf x0 x1 x2 y0 y1 y2 o1 o2 h1 h2 => by
    match o1, h1, o2, h2 with
    | [_, _, _, _, _, _, _, _, _, _, _], _, [_, _, _, _, _, _, _, _, _, _, _], _ =>
      simp only [mul3RowsTr, ioFlags_append, ioFlags_purePcs]; rfl
  induction n generalizing st1 st2 with
    | zero =>
      rcases cid' with ⟨c, hc⟩; match c, hc with | 0, _ | 1, _ | 2, _ | 3, _ => rfl
    | succ m ih =>
      rcases drv_ladder4Round_lens hu' (kt := scalarBitMask k' m) hx21 hz21 hx31 hz31 with
        ⟨hx2s1, hz2s1, hx3s1, hz3s1, hA1, hB1, _, _, hAA1, hBB1, hDA1, hCB1, htSq1, hrMid1, hrHi1,
         hx2n1, hz2n1, hx3n1, hz3n1⟩
      rcases drv_ladder4Round_lens hu0' (kt := scalarBitMask k0' m) hx22 hz22 hx32 hz32 with
        ⟨hx2s2, hz2s2, hx3s2, hz3s2, hA2, hB2, _, _, hAA2, hBB2, hDA2, hCB2, htSq2, hrMid2, hrHi2,
         hx2n2, hz2n2, hx3n2, hz3n2⟩
      have hTail := ih _ _ hx2n1 hz2n1 hx3n1 hz3n1 hx2n2 hz2n2 hx3n2 hz3n2
      rcases cid' with ⟨c, hc⟩
      match c, hc with
      | 0, _ =>
        dsimp only [c0LadderLoopTr, c0RoundTr] at hTail ⊢
        refine hLenEq ?_ hTail
        have hAdd0 : ∀ x1 z1 a1 x2 z2 a2 e1 e2,
            x1.length = 8 → z1.length = 8 → a1.length = 8 →
            x2.length = 8 → z2.length = 8 → a2.length = 8 →
            ioFlags (c0FeAddX16HeadTr x1 z1 a1 e1) = ioFlags (c0FeAddX16HeadTr x2 z2 a2 e2) := by
          intro x1 z1 a1 x2 z2 a2 e1 e2 h1 h2 h3 h4 h5 h6
          match x1, h1, z1, h2, a1, h3, x2, h4, z2, h5, a2, h6 with
          | [_, _, _, _, _, _, _, _], _, [_, _, _, _, _, _, _, _], _, [_, _, _, _, _, _, _, _], _,
            [_, _, _, _, _, _, _, _], _, [_, _, _, _, _, _, _, _], _, [_, _, _, _, _, _, _, _], _ =>
            simp only [c0FeAddX16HeadTr, pfAddStepATr, pfAddStepBTr, ioFlags_append,
              ioFlags_purePcs]; rfl
        have hMul0 : ∀ a1 a2, a1.length = 8 → a2.length = 8 →
            ioFlags (c0FeMulTr a1) = ioFlags (c0FeMulTr a2) := fun a1 a2 ha1 ha2 => by
          match a1, ha1, a2, ha2 with
          | [_, _, _, _, _, _, _, _], _, [_, _, _, _, _, _, _, _], _ =>
            simp only [c0FeMulTr, ioFlags_append, ioFlags_purePcs]; rfl
        have hPushAa : ∀ a b, ioFlags (c0PushAaTr a) = ioFlags (c0PushAaTr b) := fun _ _ => rfl
        have hS0 : ∀ m1 m2 : BitVec 32,
            ioFlags [(0x0d18#32, .pure), (0x0d1a#32, .fifoPush 2 m1), (0x0d1c#32, .pure),
              (0x0d1e#32, .pure)] =
            ioFlags [(0x0d18#32, .pure), (0x0d1a#32, .fifoPush 2 m2), (0x0d1c#32, .pure),
              (0x0d1e#32, .pure)] :=
          fun _ _ => rfl
        simp only [ioFlags_append]
        rw [hS0 _ (ladder4Round u0' (scalarBitMask k0' m) st2).mask,
          hCswap _ _ _ _ _ _ _ hx21 hx31 hx22 hx32,
          hAdd0 _ _ _ _ _ _ _ _ hx2s1 hz2s1 hA1 hx2s2 hz2s2 hA2,
          hPushAa _ (ladder4Round u0' (scalarBitMask k0' m) st2).AA,
          hMul0 _ _ hBB1 hBB2, hMul3 _ _ _ _ _ _ _ _ _ _ _ hrHi1 hrHi2]
      | 1, _ =>
        dsimp only [c1LadderLoopTr, c1RoundTr] at hTail ⊢
        refine hLenEq ?_ hTail
        have hSub1 : ∀ x1 z1 b1 x2 z2 b2 e1 e2,
            x1.length = 8 → z1.length = 8 → b1.length = 8 →
            x2.length = 8 → z2.length = 8 → b2.length = 8 →
            ioFlags (c1FeSubX17HeadTr x1 z1 b1 e1) = ioFlags (c1FeSubX17HeadTr x2 z2 b2 e2) := by
          intro x1 z1 b1 x2 z2 b2 e1 e2 h1 h2 h3 h4 h5 h6
          match x1, h1, z1, h2, b1, h3, x2, h4, z2, h5, b2, h6 with
          | [_, _, _, _, _, _, _, _], _, [_, _, _, _, _, _, _, _], _, [_, _, _, _, _, _, _, _], _,
            [_, _, _, _, _, _, _, _], _, [_, _, _, _, _, _, _, _], _, [_, _, _, _, _, _, _, _], _ =>
            simp only [c1FeSubX17HeadTr, pfSubStreamStepTr, ioFlags_append, ioFlags_purePcs]; rfl
        have hPushBb : ∀ a b, ioFlags (c1PushBbTr a) = ioFlags (c1PushBbTr b) := fun _ _ => rfl
        have hS0 : ∀ m1 m2 : BitVec 32,
            ioFlags [(0x0c84#32, .pure), (0x0c86#32, .fifoPush 3 m1), (0x0c88#32, .pure),
              (0x0c8a#32, .pure)] =
            ioFlags [(0x0c84#32, .pure), (0x0c86#32, .fifoPush 3 m2), (0x0c88#32, .pure),
              (0x0c8a#32, .pure)] :=
          fun _ _ => rfl
        simp only [ioFlags_append]
        rw [hS0 _ (ladder4Round u0' (scalarBitMask k0' m) st2).mask,
          hCswap _ _ _ _ _ _ _ hz21 hz31 hz22 hz32,
          hSub1 _ _ _ _ _ _ _ _ hx2s1 hz2s1 hB1 hx2s2 hz2s2 hB2,
          hPushBb _ (ladder4Round u0' (scalarBitMask k0' m) st2).BB,
          ioFlags_map_flatten_eq (fun w => [(0x0d04#32, BioIoOp.fifoPop 1 w), (0x0d06#32, .pure),
            (0x0d08#32, .pure), (0x0d0a#32, .pure), (0x0d0c#32, .pure)]) (fun _ _ => rfl)
            (hAA1.trans hAA2.symm)]
      | 2, _ =>
        dsimp only [c2LadderLoopTr, c2RoundTr] at hTail ⊢
        refine hLenEq ?_ hTail
        have hSub2 : ∀ a1 b1 a2 b2, a1.length = 8 → b1.length = 8 → a2.length = 8 → b2.length = 8 →
            ioFlags (c2FeSubX18BTr a1 b1) = ioFlags (c2FeSubX18BTr a2 b2) := by
          intro a1 b1 a2 b2 h1 h2 h3 h4
          match a1, h1, b1, h2, a2, h3, b2, h4 with
          | [_, _, _, _, _, _, _, _], _, [_, _, _, _, _, _, _, _], _,
            [_, _, _, _, _, _, _, _], _, [_, _, _, _, _, _, _, _], _ =>
            simp only [c2FeSubX18BTr, c2SubStepTr, ioFlags_append, ioFlags_purePcs]; rfl
        have hMul2 : ∀ a1 a2, a1.length = 8 → a2.length = 8 →
            ioFlags (c2FeMulTr a1) = ioFlags (c2FeMulTr a2) := fun a1 a2 ha1 ha2 => by
          match a1, ha1, a2, ha2 with
          | [_, _, _, _, _, _, _, _], _, [_, _, _, _, _, _, _, _], _ =>
            simp only [c2FeMulTr, ioFlags_append, ioFlags_purePcs]; rfl
        have hAdd2 : ∀ a1 b1 a2 b2, a1.length = 8 → b1.length = 8 → a2.length = 8 → b2.length = 8 →
            ioFlags (c2FeAddX18HeadTr a1 b1) = ioFlags (c2FeAddX18HeadTr a2 b2) := by
          intro a1 b1 a2 b2 h1 h2 h3 h4
          match a1, h1, b1, h2, a2, h3, b2, h4 with
          | [_, _, _, _, _, _, _, _], _, [_, _, _, _, _, _, _, _], _,
            [_, _, _, _, _, _, _, _], _, [_, _, _, _, _, _, _, _], _ =>
            simp only [c2FeAddX18HeadTr, pfAddStepATr, pfAddStepBTr, ioFlags_append,
              ioFlags_purePcs]; rfl
        have hSw2 : ∀ x1 y1 x2 y2, ioFlags (c2Cswap8Tr x1 y1) = ioFlags (c2Cswap8Tr x2 y2) :=
          fun _ _ _ _ => rfl
        have hS0 : ∀ m1 m2 : BitVec 32,
            ioFlags [(0x0d78#32, BioIoOp.fifoPop 2 m1)] = ioFlags [(0x0d78#32,
              BioIoOp.fifoPop 2 m2)] :=
          fun _ _ => rfl
        simp only [ioFlags_append]
        rw [hS0 _ (ladder4Round u0' (scalarBitMask k0' m) st2).mask,
          hSw2 _ _ st2.x3 st2.x2,
          hSub2 _ _ _ _ hx3s1 hz3s1 hx3s2 hz3s2,
          hMul2 _ _ hA1 hA2,
          hAdd2 _ _ _ _ hDA1 hCB1 hDA2 hCB2,
          hMul3 _ _ _ _ _ _ _ _ _ _ _ hrMid1 hrMid2]
      | 3, _ =>
        dsimp only [c3LadderLoopTr, c3RoundTr] at hTail ⊢
        refine hLenEq ?_ hTail
        have hAdd3 : ∀ b1 a1 b2 a2 e1 e2, b1.length = 8 → a1.length = 8 → b2.length = 8 →
          a2.length = 8 →
            ioFlags (c3FeAddX19Tr b1 a1 e1) = ioFlags (c3FeAddX19Tr b2 a2 e2) := by
          intro b1 a1 b2 a2 e1 e2 h1 h2 h3 h4
          match b1, h1, a1, h2, b2, h3, a2, h4 with
          | [_, _, _, _, _, _, _, _], _, [_, _, _, _, _, _, _, _], _,
            [_, _, _, _, _, _, _, _], _, [_, _, _, _, _, _, _, _], _ =>
            simp only [c3FeAddX19Tr, pfAddStepATr, pfAddStepBTr, ioFlags_append, ioFlags_purePcs]
            rfl
        have hMul3' : ∀ a1 a2, a1.length = 8 → a2.length = 8 →
            ioFlags (c3FeMulTr a1) = ioFlags (c3FeMulTr a2) := fun a1 a2 ha1 ha2 => by
          match a1, ha1, a2, ha2 with
          | [_, _, _, _, _, _, _, _], _, [_, _, _, _, _, _, _, _], _ =>
            simp only [c3FeMulTr, ioFlags_append, ioFlags_purePcs]; rfl
        have hSub3 : ∀ a1 b1 a2 b2, a1.length = 8 → b1.length = 8 → a2.length = 8 → b2.length = 8 →
            ioFlags (c3FeSubX19AHeadTr a1 b1) = ioFlags (c3FeSubX19AHeadTr a2 b2) := by
          intro a1 b1 a2 b2 h1 h2 h3 h4
          match a1, h1, b1, h2, a2, h3, b2, h4 with
          | [_, _, _, _, _, _, _, _], _, [_, _, _, _, _, _, _, _], _,
            [_, _, _, _, _, _, _, _], _, [_, _, _, _, _, _, _, _], _ =>
            simp only [c3FeSubX19AHeadTr, pfSubStreamStepTr, ioFlags_append, ioFlags_purePcs]; rfl
        have hSqr3 : ∀ t1 t2, t1.length = 8 → t2.length = 8 →
            ioFlags (c3FeSqrStreamTTr t1) = ioFlags (c3FeSqrStreamTTr t2) := fun t1 t2 ht1 ht2 => by
          match t1, ht1, t2, ht2 with
          | [_, _, _, _, _, _, _, _], _, [_, _, _, _, _, _, _, _], _ =>
            simp only [c3FeSqrStreamTTr, c3RedStreamTTr, ioFlags_append, ioFlags_purePcs]; rfl
        have hLo3 : ∀ m1 h1' m2 h2', m1.length = 11 → h1'.length = 11 →
            m2.length = 11 → h2'.length = 11 →
            ioFlags (c3MulLo2Tr m1 h1') = ioFlags (c3MulLo2Tr m2 h2') := by
          intro m1 h1' m2 h2' hm1 hh1 hm2 hh2
          have hfM1 : ∀ pc a b, ioFlags (lo2M1Tr pc a) = ioFlags (lo2M1Tr pc b) := fun _ _ _ => rfl
          have hfM2 : ∀ pc a1 b1 a2 b2 o, ioFlags (lo2M2Tr pc a1 b1 o) =
            ioFlags (lo2M2Tr pc a2 b2 o) :=
            fun _ _ _ _ _ _ => rfl
          have hfHi : ∀ pc a1 b1 a2 b2, ioFlags (lo2HiTr pc a1 b1) = ioFlags (lo2HiTr pc a2 b2) :=
            fun _ _ _ _ _ => rfl
          have hfP1 : ∀ a b, ioFlags [(0x05f0#32, BioIoOp.fifoPop 1 a)] = ioFlags [(0x05f0#32,
            .fifoPop 1 b)] :=
            fun _ _ => rfl
          have hfP2 : ∀ a1 b1 a2 b2,
              ioFlags [(0x07b0#32, BioIoOp.fifoPop 1 a1), (0x07b2#32, .fifoPop 3 b1)] =
              ioFlags [(0x07b0#32, .fifoPop 1 a2), (0x07b2#32, .fifoPop 3 b2)] := fun _ _ _ _ => rfl
          have hfP3 : ∀ a1 b1 c1 a2 b2 c2,
              ioFlags [(0x07c8#32, BioIoOp.fifoPop 3 a1), (0x07ca#32, .pure), (0x07cc#32, .pure),
                (0x07d0#32, .fifoPop 3 b1), (0x07d2#32, .pure), (0x07d4#32, .pure),
                (0x07d8#32, .fifoPop 3 c1), (0x07da#32, .pure), (0x07dc#32, .pure),
                (0x07de#32, .pure), (0x07e0#32, .pure), (0x07e2#32, .pure)] =
              ioFlags [(0x07c8#32, .fifoPop 3 a2), (0x07ca#32, .pure), (0x07cc#32, .pure),
                (0x07d0#32, .fifoPop 3 b2), (0x07d2#32, .pure), (0x07d4#32, .pure),
                (0x07d8#32, .fifoPop 3 c2), (0x07da#32, .pure), (0x07dc#32, .pure),
                (0x07de#32, .pure), (0x07e0#32, .pure), (0x07e2#32, .pure)] := fun _ _ _ _ _ _ =>
                  rfl
          match m1, hm1, h1', hh1, m2, hm2, h2', hh2 with
          | [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10], _,
            [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10], _,
            [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10], _,
            [d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10], _ =>
            unfold c3MulLo2Tr; simp only [ioFlags_append]
            rw [hfP1 a0 c0, hfM1 _ a1 c1, hfM1 _ a2 c2, hfM2 _ a3 b0 c3 d0 _,
              hfM2 _ a4 b1 c4 d1 _, hfM2 _ a5 b2 c5 d2 _, hfM2 _ a6 b3 c6 d3 _,
              hfM2 _ a7 b4 c7 d4 _, hfHi _ a8 b5 c8 d5, hfHi _ a9 b6 c9 d6,
              hfP2 a10 b7 c10 d7, hfP3 b8 b9 b10 d8 d9 d10]
        have hS0 : ∀ m1 m2 : BitVec 32,
            ioFlags [(0x0eac#32, .fifoPop 3 m1), (0x0eae#32, .pure), (0x0eb0#32, .pure), (0x0eb2#32,
              .pure)] =
            ioFlags [(0x0eac#32, .fifoPop 3 m2), (0x0eae#32, .pure), (0x0eb0#32, .pure), (0x0eb2#32,
              .pure)] :=
          fun _ _ => rfl
        have ha1 := hS0 (ladder4Round u' (scalarBitMask k' m) st1).mask (ladder4Round u0'
          (scalarBitMask k0' m) st2).mask
        have ha2 := hCswap 0x0eb4 1 3 st1.z3 st1.z2 st2.z3 st2.z2 hz31 hz21 hz32 hz22
        have ha3 := hAdd3 _ _ _ _ (c3X3DoneMask m) (c3X3DoneMask m) hz3s1 hx3s1 hz3s2 hx3s2
        have ha4 := hMul3' _ _ hB1 hB2
        have ha5 := hSub3 _ _ _ _ hDA1 hCB1 hDA2 hCB2
        have ha6 := hSqr3 _ _ htSq1 htSq2
        have ha7 := hLo3 _ _ _ _ hrMid1 hrHi1 hrMid2 hrHi2
        simp only [ioFlags_append]
        rw [ha1, ha2, ha3, ha4, ha5, ha6, ha7]

private theorem x4FullTr_ioFlags_indep (k u k0 u0 : List (BitVec 32))
    (hk : k.length = 8) (hu : u.length = 8) (hk0 : k0.length = 8) (hu0 : u0.length = 8)
    (cid : CoreId) : ioFlags (x4FullTr k u cid) = ioFlags (x4FullTr k0 u0 cid) := by
  let k' := clampK4 k; let u' := clearU4 u
  let k0' := clampK4 k0; let u0' := clearU4 u0
  have hk' := drv_clampK4_len hk; have hu' := drv_clearU4_len hu
  have hk0' := drv_clampK4_len hk0; have hu0' := drv_clearU4_len hu0
  have hl255 := drv_ladder4Loop_lens 255 (k' := k') hu' (st := ladder4Init u') rfl rfl hu' rfl
  have hl0 := drv_ladder4Loop_lens 255 (k' := k0') hu0' (st := ladder4Init u0') rfl rfl hu0' rfl
  have hz2f : (ladder4FinalZ2 k' u').length = 8 := by
    dsimp only [ladder4FinalZ2, ladder4After255]
    rw [cswapWords_length _ _ _ (hl255.2.1.trans hl255.2.2.2.symm), hl255.2.1]
  have hz2f0 : (ladder4FinalZ2 k0' u0').length = 8 := by
    dsimp only [ladder4FinalZ2, ladder4After255]
    rw [cswapWords_length _ _ _ (hl0.2.1.trans hl0.2.2.2.symm), hl0.2.1]
  have hz2fr : (feFreeze8 (ladder4FinalZ2 k' u')).length = 8 := (feFreeze8_exact hz2f).1
  have hz2fr0 : (feFreeze8 (ladder4FinalZ2 k0' u0')).length = 8 := (feFreeze8_exact hz2f0).1
  have hLadInd := x4_ladLoop_ioFlags_indep k' u' k0' u0' hu' hu0'
  have hLastOf : ∀ u1 v1 f1 df1 di1 o1 u2 v2 f2 df2 di2 o2,
      df1.length = 8 → df2.length = 8 → di1.length = 8 → di2.length = 8 →
      o1.length = 8 → o2.length = 8 →
      ioFlags (c0SgLastAndOutTrOf u1 v1 f1 df1 di1 o1) =
        ioFlags (c0SgLastAndOutTrOf u2 v2 f2 df2 di2 o2) := by
    intro u1 v1 f1 df1 di1 o1 u2 v2 f2 df2 di2 o2 hdf1 hdf2 hdi1 hdi2 ho1 ho2
    have hMul0 : ∀ a1 a2, a1.length = 8 → a2.length = 8 →
        ioFlags (c0FeMulTr a1) = ioFlags (c0FeMulTr a2) := fun a1 a2 ha1 ha2 => by
      match a1, ha1, a2, ha2 with
      | [_, _, _, _, _, _, _, _], _, [_, _, _, _, _, _, _, _], _ =>
        simp only [c0FeMulTr, ioFlags_append, ioFlags_purePcs]; rfl
    have hS1 : ioFlags [(0x0e56#32, .pure), (0x0e58#32, .pure),
        (0x0e80#32, .fifoPush 1 u1), (0x0e82#32, .fifoPush 1 v1),
        (0x0e84#32, .fifoPush 2 u1), (0x0e86#32, .fifoPush 2 v1),
        (0x0e88#32, .fifoPop 0 f1), (0x0e8a#32, .pure), (0x0e8c#32, .pure), (0x0e8e#32, .pure)] =
      ioFlags [(0x0e56#32, .pure), (0x0e58#32, .pure),
        (0x0e80#32, .fifoPush 1 u2), (0x0e82#32, .fifoPush 1 v2),
        (0x0e84#32, .fifoPush 2 u2), (0x0e86#32, .fifoPush 2 v2),
        (0x0e88#32, .fifoPop 0 f2), (0x0e8a#32, .pure), (0x0e8c#32, .pure), (0x0e8e#32, .pure)] :=
          rfl
    unfold c0SgLastAndOutTrOf
    dsimp only
    simp only [ioFlags_append]
    rw [hS1,
      ioFlags_map_flatten_eq (fun w => [(0x0e90#32, BioIoOp.fifoPop 3 w), (0x0e92#32, .pure),
        (0x0e94#32, .pure), (0x0e96#32, .pure), (0x0e98#32, .pure)]) (fun _ _ =>
          rfl) (hdf1.trans hdf2.symm),
      ioFlags_map_flatten_eq (fun w => [(0x0ed8#32, BioIoOp.pure), (0x0eda#32, .fifoPush 0 w),
        (0x0edc#32, .pure), (0x0ede#32, .pure), (0x0ee0#32, .pure)]) (fun _ _ =>
          rfl) (hdi1.trans hdi2.symm),
      hMul0 _ _ hdi1 hdi2,
      ioFlags_map_flatten_eq (fun w => [(0x0efe#32, BioIoOp.pure), (0x0f00#32, .fifoPush 2 w),
        (0x0f02#32, .pure), (0x0f04#32, .pure), (0x0f06#32, .pure)]) (fun _ _ =>
          rfl) (ho1.trans ho2.symm)]
  rcases cid with ⟨c, hc⟩
  match c, hc with
  | 0, _ =>
    unfold x4FullTr c0FullTr
    simp only [ioFlags_append]
    have hI : ioFlags (c0InitTr k u) = ioFlags (c0InitTr k0 u0) := by
      unfold c0InitTr; simp only [ioFlags_append]
      rw [ioFlags_zipWith_flatten_eq (fun kw uw =>
          [(0x0c9a#32, BioIoOp.fifoPop 0 kw), (0x0c9c#32, .pure), (0x0c9e#32, .fifoPop 1 uw),
           (0x0ca0#32, .pure), (0x0ca2#32, .pure), (0x0ca4#32, .pure), (0x0ca6#32, .pure),
           (0x0ca8#32, .pure)]) (fun _ _ _ _ => rfl)
          (hk.trans hk0.symm) (hk.trans hu.symm) (hk0.trans hu0.symm),
        ioFlags_map_flatten_eq (fun w => [(0x0cd2#32, BioIoOp.pure), (0x0cd4#32, .fifoPush 2 w),
          (0x0cd6#32, .fifoPush 3 w), (0x0cd8#32, .pure), (0x0cda#32, .pure), (0x0cdc#32, .pure)])
          (fun _ _ => rfl) (hu'.trans hu0'.symm),
        ioFlags_map_flatten_eq (fun w => [(0x0ce0#32, BioIoOp.pure), (0x0ce2#32, .fifoPush 1 w),
          (0x0ce4#32, .pure), (0x0ce6#32, .pure), (0x0ce8#32, .pure)])
          (fun _ _ => rfl) (hk'.trans hk0'.symm)]
    have hL := hLadInd 0 255 (ladder4Init u') (ladder4Init u0') rfl rfl hu' rfl rfl rfl hu0' rfl
    simp only [fid0_val] at hL
    have hF : ioFlags (c0FinAndFreezeTr (ladder4After255 k' u').x2 (ladder4After255 k' u').x3
        (ladder4FinalZ2 k' u') (feFreeze8 (ladder4FinalZ2 k' u'))) =
      ioFlags (c0FinAndFreezeTr (ladder4After255 k0' u0').x2 (ladder4After255 k0' u0').x3
        (ladder4FinalZ2 k0' u0') (feFreeze8 (ladder4FinalZ2 k0' u0'))) := by
      unfold c0FinAndFreezeTr ladder4After255; dsimp only [u', u0']; simp only [ioFlags_append]
      rw [ioFlags_zipWith_flatten_eq (fun w2 w3 =>
          [(0x0dfe#32, BioIoOp.pure), (0x0e00#32, .fifoPush 2 w2), (0x0e02#32, .fifoPop 0 w3),
           (0x0e04#32, .pure), (0x0e06#32, .pure), (0x0e08#32, .pure), (0x0e0a#32, .pure),
           (0x0e0c#32, .pure), (0x0e0e#32, .pure), (0x0e10#32, .pure)]) (fun _ _ _ _ => rfl)
          (hl255.1.trans hl0.1.symm) (hl255.1.trans hl255.2.2.1.symm) (hl0.1.trans hl0.2.2.1.symm),
        ioFlags_map_flatten_eq (fun w => [(0x0e22#32, BioIoOp.fifoPop 0 w), (0x0e24#32, .pure),
          (0x0e26#32, .pure), (0x0e28#32, .pure), (0x0e2a#32, .pure)])
          (fun _ _ => rfl) (hz2f.trans hz2f0.symm),
        ioFlags_map_flatten_eq (fun w => [(0x0e34#32, BioIoOp.pure), (0x0e36#32, .fifoPush 1 w),
          (0x0e38#32, .pure), (0x0e3a#32, .pure), (0x0e3c#32, .pure)])
          (fun _ _ => rfl) (hz2fr.trans hz2fr0.symm)]
    have hSg : ∀ n z1 z2, ioFlags (c0SgLoopTr z1 n) = ioFlags (c0SgLoopTr z2 n) := by
      intro n; induction n with
      | zero => intros; rfl
      | succ m ihm =>
        intro z1 z2
        have hR : ∀ r1 r2 : Sg4Round, ioFlags (c0SgRoundTr r1) = ioFlags (c0SgRoundTr r2) := by
          intro r1 r2; unfold c0SgRoundTr; simp only [ioFlags_append]; rfl
        rw [c0SgLoopTr, c0SgLoopTr, ioFlags_append, ioFlags_append, ihm z1 z2, hR]
    have hLast : ioFlags (c0SgLastAndOutTr k u) = ioFlags (c0SgLastAndOutTr k0 u0) := by
      have hLens : ∀ (ka ua : List (BitVec 32)), ua.length = 8 →
          let ka' := clampK4 ka; let ua' := clearU4 ua
          let sf := sg4Final (feFreeze8 (ladder4FinalZ2 ka' ua'))
          sf.2.length = 8 ∧
          (condNeg8 (feFreeze8 sf.2) (sf.1.sshiftRight 31)).length = 8 ∧
          (protocol4Out ka ua).length = 8 := by
        intro ka ua hua
        have hua' := drv_clearU4_len hua
        have hl := drv_ladder4Loop_lens 255 (k' := clampK4 ka) hua' (st :=
          ladder4Init (clearU4 ua)) rfl rfl hua' rfl
        have hxf : (ladder4FinalX2 (clampK4 ka) (clearU4 ua)).length = 8 := by
          dsimp only [ladder4FinalX2, ladder4After255]
          rw [cswapWords_length _ _ _ (hl.1.trans hl.2.2.1.symm), hl.1]
        have hzf : (ladder4FinalZ2 (clampK4 ka) (clearU4 ua)).length = 8 := by
          dsimp only [ladder4FinalZ2, ladder4After255]
          rw [cswapWords_length _ _ _ (hl.2.1.trans hl.2.2.2.symm), hl.2.1]
        have hzfr := (feFreeze8_exact hzf).1
        have h19 := drv_sg4Run_lens hzfr 19 (Nat.le_refl 19)
        have hdf : (sg4Final (feFreeze8 (ladder4FinalZ2 (clampK4 ka) (clearU4 ua)))).2.length =
          8 := by
          dsimp only [sg4Final]; generalize sg4Run _ 19 = s at h19 ⊢
          exact drv_sgUpdateDeBv_len _ _ _ _ h19.2.2.1 h19.2.2.2
        have hdi : (condNeg8 (feFreeze8 (sg4Final (feFreeze8 (ladder4FinalZ2 (clampK4 ka) (clearU4
          ua)))).2)
            ((sg4Final (feFreeze8 (ladder4FinalZ2 (clampK4 ka) (clearU4 ua)))).1.sshiftRight
              31)).length = 8 := by
          have hfr := (feFreeze8_exact hdf).1; dsimp only [condNeg8, p25519Limbs]
          generalize feFreeze8 _ = df at hfr ⊢
          match df, hfr with | [_, _, _, _, _, _, _, _], _ => rfl
        have ho : (protocol4Out ka ua).length = 8 := by
          unfold protocol4Out
          dsimp only
          rcases hsf : sg4Final (feFreeze8 (ladder4FinalZ2 (clampK4 ka) (clearU4 ua))) with ⟨fS, dF⟩
          rw [hsf] at hdi
          exact (feFreeze8_exact (reduce512_8_mod (win4Mul16_exact hxf hdi).1).1).1
        exact ⟨hdf, hdi, ho⟩
      obtain ⟨hdf, hdi, ho⟩ := hLens k u hu
      obtain ⟨hdf0, hdi0, ho0⟩ := hLens k0 u0 hu0
      unfold c0SgLastAndOutTr
      exact hLastOf _ _ _ _ _ _ _ _ _ _ _ _ hdf hdf0 hdi hdi0 ho ho0
    rw [hI, hL, hF, hSg 19, hLast]
  | 1, _ =>
    unfold x4FullTr c1FullTr
    simp only [ioFlags_append]
    have hI : ioFlags (c1InitTr k') = ioFlags (c1InitTr k0') := by
      unfold c1InitTr c1PopnX17Tr; simp only [ioFlags_append]
      rw [ioFlags_map_flatten_eq (fun w => [(0x0ec4#32, BioIoOp.fifoPop 1 w), (0x0ec6#32, .pure),
        (0x0ec8#32, .pure), (0x0eca#32, .pure), (0x0ecc#32, .pure)]) (fun _ _ =>
          rfl) (hk'.trans hk0'.symm)]
    have hL := hLadInd 1 255 (ladder4Init u') (ladder4Init u0') rfl rfl hu' rfl rfl rfl hu0' rfl
    simp only [fid1_val] at hL
    have hF : ioFlags (c1FinAndSgInitTr (ladder4After255 k' u').z2 (ladder4After255 k' u').z3
        (ladder4FinalZ2 k' u') (feFreeze8 (ladder4FinalZ2 k' u'))) =
      ioFlags (c1FinAndSgInitTr (ladder4After255 k0' u0').z2 (ladder4After255 k0' u0').z3
        (ladder4FinalZ2 k0' u0') (feFreeze8 (ladder4FinalZ2 k0' u0'))) := by
      unfold c1FinAndSgInitTr c1PopnX17Tr ladder4After255; dsimp only [u', u0']
      simp only [ioFlags_append]
      have hTailF : ∀ a1 b1 a2 b2 : BitVec 32,
          ioFlags [(0x0de4#32, .pure), (0x0de8#32, .pure), (0x0dea#32, .pure), (0x0dec#32, .pure),
            (0x0dee#32, .pure), (0x0df0#32, .fifoPush 3 0xffffffed#32),
            (0x0df2#32, .pure), (0x0df4#32, .fifoPush 3 0xffffffff#32),
            (0x0df6#32, .pure), (0x0df8#32, .fifoPush 3 a1),
            (0x0dfa#32, .pure), (0x0dfc#32, .fifoPush 3 b1),
            (0x0dfe#32, .pure), (0x0e00#32, .pure), (0x0e04#32, .evSet 256#24), (0x0e06#32,
              .pure)] =
          ioFlags [(0x0de4#32, .pure), (0x0de8#32, .pure), (0x0dea#32, .pure), (0x0dec#32, .pure),
            (0x0dee#32, .pure), (0x0df0#32, .fifoPush 3 0xffffffed#32),
            (0x0df2#32, .pure), (0x0df4#32, .fifoPush 3 0xffffffff#32),
            (0x0df6#32, .pure), (0x0df8#32, .fifoPush 3 a2),
            (0x0dfa#32, .pure), (0x0dfc#32, .fifoPush 3 b2),
            (0x0dfe#32, .pure), (0x0e00#32, .pure), (0x0e04#32, .evSet 256#24), (0x0e06#32,
              .pure)] :=
        fun _ _ _ _ => rfl
      rw [ioFlags_zipWith_flatten_eq (fun w2 w3 =>
          [(0x0d9e#32, BioIoOp.pure), (0x0da0#32, .fifoPush 3 w2), (0x0da2#32, .fifoPop 1 w3),
           (0x0da4#32, .pure), (0x0da6#32, .pure), (0x0da8#32, .pure), (0x0daa#32, .pure),
           (0x0dac#32, .pure), (0x0dae#32, .pure), (0x0db0#32, .pure)]) (fun _ _ _ _ => rfl)
          (hl255.2.1.trans hl0.2.1.symm) (hl255.2.1.trans hl255.2.2.2.symm) (hl0.2.1.trans
            hl0.2.2.2.symm),
        ioFlags_map_flatten_eq (fun w => [(0x0dc0#32, BioIoOp.pure), (0x0dc2#32, .fifoPush 0 w),
          (0x0dc4#32, .pure), (0x0dc6#32, .pure), (0x0dc8#32, .pure)]) (fun _ _ =>
            rfl) (hz2f.trans hz2f0.symm),
        ioFlags_map_flatten_eq (fun w => [(0x0ec4#32, BioIoOp.fifoPop 1 w), (0x0ec6#32, .pure),
          (0x0ec8#32, .pure), (0x0eca#32, .pure), (0x0ecc#32, .pure)]) (fun _ _ =>
            rfl) (hz2fr.trans hz2fr0.symm),
        hTailF _ _ ((feFreeze8 (ladder4FinalZ2 k0' (clearU4 u0))).getD 0 0#32)
          ((feFreeze8 (ladder4FinalZ2 k0' (clearU4 u0))).getD 1 0#32)]
    have hSg : ∀ n z1 z2, ioFlags (c1SgLoopTr z1 n) = ioFlags (c1SgLoopTr z2 n) := by
      have hR : ∀ r (r1 r2 : Sg4Round), ioFlags (c1SgRoundTr r r1) =
        ioFlags (c1SgRoundTr r r2) := by
        intro r r1 r2
        unfold c1SgRoundTr; simp only [ioFlags_append]
        have hA : ioFlags [(0x0e08#32, .fifoPop 1 r1.u), (0x0e0a#32, .fifoPop 1 r1.v),
            (0x0e0c#32, .pure), (0x0e10#32, .pure), (0x0e14#32, .pure), (0x0e18#32, .pure),
            (0x0e1c#32, .pure), (0x0e20#32, .pure), (0x0e24#32, .pure), (0x0e26#32, .pure),
            (0x0e28#32, .pure), (0x0e2c#32, .pure), (0x0e2e#32, .pure), (0x0e30#32, .pure),
            (0x0e34#32, .pure), (0x0e38#32, .pure), (0x0e3a#32, .pure), (0x0e3c#32, .pure),
            (0x0e3e#32, .pure), (0x0e40#32, .fifoPush 0 r1.fNew0),
            (0x0e42#32, .fifoPop 1 r1.q), (0x0e44#32, .fifoPop 1 r1.rr),
            (0x0e46#32, .pure), (0x0e48#32, .pure), (0x0e4a#32, .pure),
            (0x0e4c#32, .pure), (0x0e50#32, .pure), (0x0e52#32, .pure), (0x0e54#32, .pure)] =
          ioFlags [(0x0e08#32, .fifoPop 1 r2.u), (0x0e0a#32, .fifoPop 1 r2.v),
            (0x0e0c#32, .pure), (0x0e10#32, .pure), (0x0e14#32, .pure), (0x0e18#32, .pure),
            (0x0e1c#32, .pure), (0x0e20#32, .pure), (0x0e24#32, .pure), (0x0e26#32, .pure),
            (0x0e28#32, .pure), (0x0e2c#32, .pure), (0x0e2e#32, .pure), (0x0e30#32, .pure),
            (0x0e34#32, .pure), (0x0e38#32, .pure), (0x0e3a#32, .pure), (0x0e3c#32, .pure),
            (0x0e3e#32, .pure), (0x0e40#32, .fifoPush 0 r2.fNew0),
            (0x0e42#32, .fifoPop 1 r2.q), (0x0e44#32, .fifoPop 1 r2.rr),
            (0x0e46#32, .pure), (0x0e48#32, .pure), (0x0e4a#32, .pure),
            (0x0e4c#32, .pure), (0x0e50#32, .pure), (0x0e52#32, .pure), (0x0e54#32, .pure)] := rfl
        have hB : ioFlags (if r < 18 then
            [(0x0e9a#32, .pure), (0x0e9c#32, .fifoPush 3 (r1.next.f.getD 0 0#32)),
             (0x0e9e#32, .pure), (0x0ea0#32, .fifoPush 3 (r1.next.f.getD 1 0#32)),
             (0x0ea2#32, .pure), (0x0ea4#32, .fifoPush 3 (r1.next.g.getD 0 0#32)),
             (0x0ea6#32, .pure), (0x0ea8#32, .fifoPush 3 (r1.next.g.getD 1 0#32)),
             (0x0eaa#32, .pure), (0x0eac#32, .pure), (0x0eb0#32, .evSet 256#24), (0x0eb2#32,
               .pure)] else []) =
          ioFlags (if r < 18 then
            [(0x0e9a#32, .pure), (0x0e9c#32, .fifoPush 3 (r2.next.f.getD 0 0#32)),
             (0x0e9e#32, .pure), (0x0ea0#32, .fifoPush 3 (r2.next.f.getD 1 0#32)),
             (0x0ea2#32, .pure), (0x0ea4#32, .fifoPush 3 (r2.next.g.getD 0 0#32)),
             (0x0ea6#32, .pure), (0x0ea8#32, .fifoPush 3 (r2.next.g.getD 1 0#32)),
             (0x0eaa#32, .pure), (0x0eac#32, .pure), (0x0eb0#32, .evSet 256#24), (0x0eb2#32,
               .pure)] else []) := by
          split <;> rfl
        rw [hA, hB]
      intro n; induction n with
      | zero => intros; rfl
      | succ m ihm =>
        intro z1 z2
        rw [c1SgLoopTr, c1SgLoopTr, ioFlags_append, ioFlags_append, ihm z1 z2, hR]
    have hLast : ioFlags (c1SgLastTr (feFreeze8 (ladder4FinalZ2 k' u'))) =
        ioFlags (c1SgLastTr (feFreeze8 (ladder4FinalZ2 k0' u0'))) := by
      unfold c1SgLastTr; dsimp only; simp only [ioFlags_append]
      have hA : ∀ u1 v1 u2 v2 : BitVec 32,
          ioFlags [(0x0e08#32, .fifoPop 1 u1), (0x0e0a#32, .fifoPop 1 v1),
            (0x0e0c#32, .pure), (0x0e10#32, .pure), (0x0eb4#32, .pure), (0x0eb6#32, .pure),
            (0x0eb8#32, .pure), (0x0eba#32, .pure), (0x0ebc#32, .pure)] =
          ioFlags [(0x0e08#32, .fifoPop 1 u2), (0x0e0a#32, .fifoPop 1 v2),
            (0x0e0c#32, .pure), (0x0e10#32, .pure), (0x0eb4#32, .pure), (0x0eb6#32, .pure),
            (0x0eb8#32, .pure), (0x0eba#32, .pure), (0x0ebc#32, .pure)] := fun _ _ _ _ => rfl
      have hB : ∀ a b : BitVec 32,
          ioFlags [(0x0ebe#32, BioIoOp.fifoPush 0 a)] = ioFlags [(0x0ebe#32, .fifoPush 0 b)] :=
            fun _ _ => rfl
      rw [hA _ _ (divstepsN_bv32 2 (sg4Run (feFreeze8 (ladder4FinalZ2 k0' u0')) 19).m _ _).2.1
        (divstepsN_bv32 2 (sg4Run (feFreeze8 (ladder4FinalZ2 k0' u0')) 19).m _ _).2.2.1,
        hB _ ((sgUpdateFg _ _ _ _).getD 2 0#32)]
    rw [hI, hL, hF, hSg 19, hLast]
  | 2, _ =>
    unfold x4FullTr c2FullTr
    simp only [ioFlags_append]
    have hI : ioFlags (c2InitTr u') = ioFlags (c2InitTr u0') := by
      unfold c2InitTr; simp only [ioFlags_append]
      rw [ioFlags_map_flatten_eq (fun w => [(0x0d5e#32, BioIoOp.fifoPop 2 w), (0x0d60#32, .pure),
        (0x0d62#32, .pure), (0x0d64#32, .pure), (0x0d66#32, .pure), (0x0d68#32, .pure)])
        (fun _ _ => rfl) (hu'.trans hu0'.symm)]
    have hL := hLadInd 2 255 (ladder4Init u') (ladder4Init u0') rfl rfl hu' rfl rfl rfl hu0' rfl
    simp only [fid2_val] at hL
    have hF : ioFlags (c2FinalCswapAndE0Tr (ladder4After255 k' u').x3 (ladder4After255 k' u').x2) =
        ioFlags (c2FinalCswapAndE0Tr (ladder4After255 k0' u0').x3 (ladder4After255 k0'
          u0').x2) := by
      unfold c2FinalCswapAndE0Tr ladder4After255; dsimp only [u', u0']; simp only [ioFlags_append]
      rw [ioFlags_zipWith_flatten_eq (fun w3 w2 =>
          [(0x0e34#32, BioIoOp.pure), (0x0e36#32, .fifoPush 0 w3), (0x0e38#32, .fifoPop 2 w2),
           (0x0e3a#32, .pure), (0x0e3e#32, .pure), (0x0e40#32, .pure), (0x0e42#32, .pure)])
          (fun _ _ _ _ => rfl) (hl255.2.2.1.trans hl0.2.2.1.symm)
          (hl255.2.2.1.trans hl255.1.symm) (hl0.2.2.1.trans hl0.1.symm)]
    have hSg : ∀ n z1 z2, ioFlags (c2SgLoopTr z1 n) = ioFlags (c2SgLoopTr z2 n) := by
      have hR : ∀ r (s1 s2 : Sg4State) (r1 r2 : Sg4Round),
          ioFlags (c2SgRoundTr r s1 r1) = ioFlags (c2SgRoundTr r s2 r2) := by
        intro r s1 s2 r1 r2
        unfold c2SgRoundTr; simp only [ioFlags_append]
        have hA : ioFlags [(0x0e60#32, .pure), (0x0e64#32, .pure), (0x0e66#32, .evWait 256#32),
            (0x0e68#32, .evClr 256#24),
            (0x0e6a#32, .fifoPop 3 (s1.f.getD 0 0#32)), (0x0e6c#32, .fifoPop 3 (s1.f.getD 1 0#32)),
            (0x0e6e#32, .fifoPop 3 (s1.g.getD 0 0#32)), (0x0e70#32, .fifoPop 3 (s1.g.getD 1 0#32)),
            (0x0e72#32, .pure), (0x0e74#32, .fifoPop 2 r1.q), (0x0e76#32, .fifoPop 2 r1.rr),
            (0x0e78#32, .pure), (0x0e7c#32, .pure), (0x0e80#32, .pure), (0x0e84#32, .pure),
            (0x0e88#32, .pure), (0x0e8a#32, .pure), (0x0e8c#32, .pure), (0x0e90#32, .pure),
            (0x0e92#32, .pure), (0x0e94#32, .pure), (0x0e98#32, .pure), (0x0e9c#32, .pure),
            (0x0e9e#32, .pure), (0x0ea0#32, .pure), (0x0ea2#32, .pure),
            (0x0ea4#32, .fifoPush 3 r1.gNew0), (0x0ea6#32, .pure), (0x0ea8#32, .pure),
            (0x0eac#32, .evSet 512#24), (0x0eae#32, .pure),
            (0x0eb0#32, .fifoPop 2 r1.u), (0x0eb2#32, .fifoPop 2 r1.v),
            (0x0eb4#32, .pure), (0x0eb6#32, .pure), (0x0eb8#32, .pure), (0x0eba#32, .pure)] =
          ioFlags [(0x0e60#32, .pure), (0x0e64#32, .pure), (0x0e66#32, .evWait 256#32),
            (0x0e68#32, .evClr 256#24),
            (0x0e6a#32, .fifoPop 3 (s2.f.getD 0 0#32)), (0x0e6c#32, .fifoPop 3 (s2.f.getD 1 0#32)),
            (0x0e6e#32, .fifoPop 3 (s2.g.getD 0 0#32)), (0x0e70#32, .fifoPop 3 (s2.g.getD 1 0#32)),
            (0x0e72#32, .pure), (0x0e74#32, .fifoPop 2 r2.q), (0x0e76#32, .fifoPop 2 r2.rr),
            (0x0e78#32, .pure), (0x0e7c#32, .pure), (0x0e80#32, .pure), (0x0e84#32, .pure),
            (0x0e88#32, .pure), (0x0e8a#32, .pure), (0x0e8c#32, .pure), (0x0e90#32, .pure),
            (0x0e92#32, .pure), (0x0e94#32, .pure), (0x0e98#32, .pure), (0x0e9c#32, .pure),
            (0x0e9e#32, .pure), (0x0ea0#32, .pure), (0x0ea2#32, .pure),
            (0x0ea4#32, .fifoPush 3 r2.gNew0), (0x0ea6#32, .pure), (0x0ea8#32, .pure),
            (0x0eac#32, .evSet 512#24), (0x0eae#32, .pure),
            (0x0eb0#32, .fifoPop 2 r2.u), (0x0eb2#32, .fifoPop 2 r2.v),
            (0x0eb4#32, .pure), (0x0eb6#32, .pure), (0x0eb8#32, .pure), (0x0eba#32, .pure)] := rfl
        rw [hA]
      intro n; induction n with
      | zero => intros; rfl
      | succ m ihm =>
        intro z1 z2
        rw [c2SgLoopTr, c2SgLoopTr, ioFlags_append, ioFlags_append, ihm z1 z2, hR]
    have hLast : ioFlags (c2SgLastTr (feFreeze8 (ladder4FinalZ2 k' u'))) =
        ioFlags (c2SgLastTr (feFreeze8 (ladder4FinalZ2 k0' u0'))) := by
      have h19 := drv_sg4Run_lens hz2fr 19 (Nat.le_refl 19)
      have h190 := drv_sg4Run_lens hz2fr0 19 (Nat.le_refl 19)
      unfold c2SgLastTr; dsimp only
      generalize sg4Run (feFreeze8 (ladder4FinalZ2 k' u')) 19 = s1 at h19 ⊢
      generalize sg4Run (feFreeze8 (ladder4FinalZ2 k0' u0')) 19 = s2 at h190 ⊢
      have hd1 := drv_sgUpdateDeBv_len (divstepsN_bv32 2 s1.m (s1.f.getD 0 0#32) (s1.g.getD 0
        0#32)).2.1
        (divstepsN_bv32 2 s1.m (s1.f.getD 0 0#32) (s1.g.getD 0 0#32)).2.2.1 s1.d s1.e h19.2.2.1
          h19.2.2.2
      have hd2 := drv_sgUpdateDeBv_len (divstepsN_bv32 2 s2.m (s2.f.getD 0 0#32) (s2.g.getD 0
        0#32)).2.1
        (divstepsN_bv32 2 s2.m (s2.f.getD 0 0#32) (s2.g.getD 0 0#32)).2.2.1 s2.d s2.e h190.2.2.1
          h190.2.2.2
      have hA : ∀ u1 v1 u2 v2 : BitVec 32,
          ioFlags [(0x0eb0#32, .fifoPop 2 u1), (0x0eb2#32, .fifoPop 2 v1),
            (0x0eb4#32, .pure), (0x0eb6#32, .pure), (0x0eb8#32, .pure), (0x0eba#32, .pure)] =
          ioFlags [(0x0eb0#32, .fifoPop 2 u2), (0x0eb2#32, .fifoPop 2 v2),
            (0x0eb4#32, .pure), (0x0eb6#32, .pure), (0x0eb8#32, .pure), (0x0eba#32, .pure)] :=
        fun _ _ _ _ => rfl
      simp only [ioFlags_append]
      rw [hA _ _ (divstepsN_bv32 2 s2.m (s2.f.getD 0 0#32) (s2.g.getD 0 0#32)).2.1
          (divstepsN_bv32 2 s2.m (s2.f.getD 0 0#32) (s2.g.getD 0 0#32)).2.2.1,
        ioFlags_map_flatten_eq (fun w => [(0x0eea#32, BioIoOp.pure), (0x0eec#32, .fifoPush 3 w),
          (0x0eee#32, .pure), (0x0ef0#32, .pure), (0x0ef2#32, .pure)]) (fun _ _ =>
            rfl) (hd1.trans hd2.symm)]
    rw [hI, hL, hF, hSg 19, hLast]
  | 3, _ =>
    unfold x4FullTr c3FullTr
    simp only [ioFlags_append]
    have hI : ioFlags (c3InitTr u') = ioFlags (c3InitTr u0') := by
      unfold c3InitTr; simp only [ioFlags_append]
      rw [ioFlags_map_flatten_eq (fun w => [(0x0e8c#32, BioIoOp.fifoPop 3 w), (0x0e8e#32, .pure),
        (0x0e90#32, .pure), (0x0e94#32, .pure), (0x0e96#32, .pure), (0x0e98#32, .pure)])
        (fun _ _ => rfl) (hu'.trans hu0'.symm)]
    have hL := hLadInd 3 255 (ladder4Init u') (ladder4Init u0') rfl rfl hu' rfl rfl rfl hu0' rfl
    simp only [fid3_val] at hL
    have hF : ioFlags (c3FinalCswapTr (ladder4After255 k' u').z3 (ladder4After255 k' u').z2) =
        ioFlags (c3FinalCswapTr (ladder4After255 k0' u0').z3 (ladder4After255 k0' u0').z2) := by
      unfold c3FinalCswapTr ladder4After255; dsimp only [u', u0']; simp only [ioFlags_append]
      rw [ioFlags_zipWith_flatten_eq (fun w3 w2 =>
          [(0x0f30#32, BioIoOp.pure), (0x0f32#32, .fifoPop 3 w2), (0x0f34#32, .fifoPush 1 w3),
           (0x0f36#32, .pure), (0x0f38#32, .pure), (0x0f3a#32, .pure)]) (fun _ _ _ _ => rfl)
          (hl255.2.2.2.trans hl0.2.2.2.symm) (hl255.2.2.2.trans hl255.2.1.symm) (hl0.2.2.2.trans
            hl0.2.1.symm)]
    rw [hI, hL, hF]

/-- Secret-independent `ioFlags` projection for all 4 cores. -/
theorem x4FullTr_ioFlags (k u : List (BitVec 32)) (hk : k.length = 8) (hu : u.length = 8)
    (cid : CoreId) : ioFlags (x4FullTr k u cid) = x4FullFlags cid :=
  x4FullTr_ioFlags_indep k u (List.replicate 8 0#32) (List.replicate 8 0#32) hk hu rfl rfl cid

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio
