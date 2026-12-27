/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio.KahnSkelSound
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio.KahnNetCert
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio.KahnCt

/-!
# Instantiated 3-Core Kahn Process Network for `ed25519_3bio` (`Ed25519_3Bio.KahnNet`)

Connects `ed3CoreTrace rs` (`DataflowMath`) to the kernel-verified periodic skeleton
`ed3PeriodicSkel` (`KahnNetCert`) at `N = 21`:
1. `ed3WaitEcPinned_cert`: kernel-verified `checkWaitEcPinned` for universal deadlock-freedom.
2. `ed3Streams`: global 4-FIFO word streams built directly from `ed3Run rs`.
3. `ed3_ioOfTrace_matches_skel`: proves `SkelMatchList (ed3Streams rs)` for
   `ioOfTrace (ed3CoreTrace rs c)`
   (ed3PeriodicSkel.fullSk 21 c)` for all 3 cores and all 8-word scalars `rs`.
4. Exports `ed3IoInv`, `ed3IoSched`, `ed3IoInv_eq`, `ed3IoInv_init`, `ed3IoInv_step`,
   `ed3IoSched_unblocked`, `ed3IoSched_end`, `ed3IoInv_done_out`, and `ed3IoInv_progress`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency (limbs32Val)

@[expose] public section

/-! ## 1. Kernel Deadlock-Freedom Certificate (`ed3WaitEcPinned_cert`) -/

set_option maxRecDepth 2048 in
/-- At every `.evWait b` in `ed3PeriodicSkel.fullSk 3`, no other core clears `b` inside the
causal window `[lo..up]`. Proved directly in the Lean 4 kernel (`decide +kernel`). -/
theorem ed3WaitEcPinned_cert :
    checkWaitEcPinned ed3PeriodicSkel ed3Sk0 ed3Sk1 ed3Sk2 ed3Cert3 = true := by
  decide +kernel

/-! ## 2. Global 4-FIFO Word Streams (`ed3Streams`) -/

/-- Per-round FIFO token deltas for `ed3PeriodicSkel` (avoids unfolding literal schedules). -/
abbrev ed3DeltaF : Vec4 Nat := ⟨50, 50, 48, 56⟩

/-- One comb iteration's contribution to the 4 FIFO streams (lengths `50, 50, 48, 56`). -/
noncomputable def ed3CombStreamStep (i0 : C0IterInputs) (i1 : C1IterInputs) (i2 : C2IterInputs) :
    FifoId → List (Option (BitVec 32))
  | ⟨0, _⟩ =>
    (rot7f i0.bB ++ (i0.f' ++ ([i0.cmdHi, i0.cmdLo] ++
      (rot7f i0.y1 ++ (rot7f i0.m1H ++ (rot7f i0.y2 ++ rot7f i0.m1L)))))).map some
  | ⟨1, _⟩ =>
    (rot7f i1.aA ++ (i1.h' ++ ([i0.cmdHi, i0.cmdLo] ++
      (rot7f i1.x1 ++ (rot7f i1.m0H ++ (rot7f i1.x2 ++ rot7f i1.m0L)))))).map some
  | ⟨2, _⟩ =>
    (rot7f i2.x0 ++ (rot7f i0.sC2 ++ (i2.t1 ++ (i0.fH ++ (i2.eH ++ i0.fL))))).map some
  | ⟨3, _⟩ =>
    (rot7f i2.y0 ++ (rot7f i2.g' ++ (i1.f' ++
      (rot7f i2.z1 ++ (i1.gH ++ (i2.hH ++ i1.gL)))))).map some

/-- Concatenated comb-round streams over lockstep lists `(l0, l1, l2)`. -/
noncomputable def ed3CombStreams :
    List C0IterInputs → List C1IterInputs → List C2IterInputs →
    FifoId → List (Option (BitVec 32))
  | i0 :: r0, i1 :: r1, i2 :: r2, f =>
    ed3CombStreamStep i0 i1 i2 f ++ ed3CombStreams r0 r1 r2 f
  | _, _, _, _ => []

/-- Flatten 4-word SafeGCD transition matrices `(u, v, q, r)` into a word list. -/
def flatSgMats : List SgMat4 → List (BitVec 32)
  | [] => []
  | (u, v, q, r) :: rest => u :: v :: q :: r :: flatSgMats rest

/-- Flatten 2-word SafeGCD feedback pairs `(f0', g0')` into a word list. -/
def flatSgNexts : List (BitVec 32 × BitVec 32) → List (BitVec 32)
  | [] => []
  | (f0', g0') :: rest => f0' :: g0' :: flatSgNexts rest

/-- Pre-stage stream prefix (lengths `34, 32, 24, 25`). -/
noncomputable def ed3PreStream (rs : List (BitVec 32)) (d : Ed3RunData) :
    FifoId → List (Option (BitVec 32))
  | ⟨0, _⟩ => (rs ++ ([d.cmdHi21, d.cmdLo21] ++
      (rot7f d.ypx21 ++ (rot7f d.y2Init ++ rot7f d.m1Lo21)))).map some
  | ⟨1, _⟩ => (rs ++ (rot7f d.ymx21 ++ (rot7f d.x2Init ++ rot7f d.m0Lo21))).map some
  | ⟨2, _⟩ => (d.eInit ++ (d.x2Init ++ d.fLo21)).map some
  | ⟨3, _⟩ => ([d.cmdLo21] ++ (d.hInit ++ (d.y2Init ++ d.gLo21))).map some

/-- Post-stage stream suffix (lengths `97, 96, 46, 1`). -/
noncomputable def ed3PostStream (d : Ed3RunData) : FifoId → List (Option (BitVec 32))
  | ⟨0, _⟩ => (c2ConstInv2Words ++ (flatSgMats d.sgMats ++ ([d.fSign] ++ d.yOut))).map some
  | ⟨1, _⟩ => (d.zf ++ (flatSgMats d.sgMats ++ d.zInv)).map some
  | ⟨2, _⟩ => (flatSgNexts d.sgNexts ++ d.outWs).map some
  | ⟨3, _⟩ => [none]

/-- Complete global 4-FIFO streams parameterized by `(rs, d)`. -/
noncomputable def ed3StreamsOf (rs : List (BitVec 32)) (d : Ed3RunData) (f : FifoId) :
    List (Option (BitVec 32)) :=
  ed3PreStream rs d f ++ ed3CombStreams d.c0Iters d.c1Iters d.c2Iters f ++ ed3PostStream d f

/-- Complete global 4-FIFO streams for 8-word input scalar `rs`. -/
noncomputable def ed3Streams (rs : List (BitVec 32)) : FifoId → List (Option (BitVec 32)) :=
  ed3StreamsOf rs (ed3Run rs)

/-- Instantiated compressed-IO Kahn invariant for `ed25519_3bio`. -/
noncomputable def ed3IoInv (rs : List (BitVec 32)) (q : Nat × Nat × Nat)
    (sh : BioSharedState) : Prop :=
  ed3PeriodicSkel.IoInvWith ed3Cert3 (ed3Streams rs) 21 q sh

/-- Instantiated compressed-IO unblocked schedule for `ed25519_3bio` (length `9,973`). -/
noncomputable def ed3IoSched : List (Fin 3) :=
  ed3PeriodicSkel.fullSched 21

end

/-! ## 3. Stream-Slice & Skeleton-Matching Combinators -/

section MatchHelpers

private theorem ed3Sk_fullSk (n : Nat) (c : Fin 3) :
    ed3PeriodicSkel.fullSk n c =
      ed3PreSk c ++ repeatShiftOps ed3DeltaF (ed3RepSk c) n ++
      (ed3PostSk c).map (shiftSkelOp (scaleVec4 (n - 3) ed3DeltaF)) := rfl

private theorem ed3Sk_initPush : ed3PeriodicSkel.initPush = ⟨8, 0, 0, 0⟩ := rfl
private theorem ed3Sk_repDeltaF : ed3PeriodicSkel.repDeltaF = ed3DeltaF := rfl

private theorem range8_eq : List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] := rfl
private theorem range7_eq : List.range 7 = [0, 1, 2, 3, 4, 5, 6] := rfl

private def OptSliceAt (S : FifoId → List (Option (BitVec 32))) (f : FifoId) (base : Nat)
    (ws : List (BitVec 32)) : Prop :=
  ∀ i (hi : i < ws.length), (S f)[base + i]? = some (some (ws[i]'hi))

private theorem rot7f_length (ws : List (BitVec 32)) (hw : ws.length = 8) :
    (rot7f ws).length = 8 := by
  match ws, hw with
  | [_, _, _, _, _, _, _, _], _ => rfl

private theorem optSliceAt_append {S f base a b} (h : OptSliceAt S f base (a ++ b)) :
    OptSliceAt S f base a ∧ OptSliceAt S f (base + a.length) b := by
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · have h1 := h i (by simp only [List.length_append]; omega)
    rwa [List.getElem_append_left hi] at h1
  · have h1 := h (a.length + i) (by simp only [List.length_append]; omega)
    simpa only [List.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
      ← Nat.add_assoc] using h1

private theorem optSliceAt_single {S f base w} (h : OptSliceAt S f base [w]) :
    (S f)[base]? = some (some w) := by
  simpa using h 0 Nat.zero_lt_one

private theorem shift_skPushN (dF : Vec4 Nat) (f : FifoId) (base n : Nat) :
    (skPushN f base n).map (shiftSkelOp dF) = skPushN f (base + dF.get f) n := by
  simp only [skPushN, List.map_map]
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp, shiftSkelOp, Nat.add_assoc, Nat.add_comm (dF.get f)]

private theorem shift_skPopN (dF : Vec4 Nat) (f : FifoId) (base n : Nat) :
    (skPopN f base n).map (shiftSkelOp dF) = skPopN f (base + dF.get f) n := by
  simp only [skPopN, List.map_map]
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp, shiftSkelOp, Nat.add_assoc, Nat.add_comm (dF.get f)]

private theorem shift_skExch8 (dF : Vec4 Nat) (pf qf : FifoId) (pb qb : Nat) :
    (skExch8 pf qf pb qb).map (shiftSkelOp dF) =
      skExch8 pf qf (pb + dF.get pf) (qb + dF.get qf) := by
  simp only [skExch8, List.map_flatten, List.map_map]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp, List.map_cons, List.map_nil, shiftSkelOp, Nat.add_assoc,
    Nat.add_comm (dF.get pf), Nat.add_comm (dF.get qf)]

private theorem shift_skWaitEv (dF : Vec4 Nat) (b : Fin 5) :
    (skWaitEv b).map (shiftSkelOp dF) = skWaitEv b := rfl

private theorem shift_skMaddFg (dF : Vec4 Nat) (fb gb : Nat) :
    (skMaddFg fb gb).map (shiftSkelOp dF) =
      skMaddFg (fb + dF.get ⟨2, by decide⟩) (gb + dF.get ⟨3, by decide⟩) := by
  simp only [skMaddFg, List.map_append, List.map_flatten, List.map_map, List.map_cons,
    List.map_nil, shiftSkelOp]
  congr 2
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp, List.map_cons, List.map_nil, shiftSkelOp, Nat.add_assoc,
    Nat.add_comm (dF.get ⟨2, by decide⟩), Nat.add_comm (dF.get ⟨3, by decide⟩)]

private theorem shift_skW0Add (dF : Vec4 Nat) (xb yb : Nat) :
    (skW0Add xb yb).map (shiftSkelOp dF) =
      skW0Add (xb + dF.get ⟨2, by decide⟩) (yb + dF.get ⟨3, by decide⟩) := by
  simp only [skW0Add, List.map_flatten, List.map_map]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp, List.map_cons, List.map_nil, shiftSkelOp, Nat.add_assoc,
    Nat.add_comm (dF.get ⟨2, by decide⟩), Nat.add_comm (dF.get ⟨3, by decide⟩)]

private theorem shift_skW1W2 (dF : Vec4 Nat) (gb f0b f3b : Nat) :
    (skW1W2 gb f0b f3b).map (shiftSkelOp dF) =
      skW1W2 (gb + dF.get ⟨3, by decide⟩) (f0b + dF.get ⟨0, by decide⟩)
        (f3b + dF.get ⟨3, by decide⟩) := by
  simp only [skW1W2, List.map_append, List.map_flatten, List.map_map, List.map_cons,
    List.map_nil, shiftSkelOp, shift_skPushN]
  congr 3
  · congr 1
    refine List.map_congr_left fun i _ => ?_
    simp only [Function.comp, List.map_cons, List.map_nil, shiftSkelOp]
    have h1 : gb + 1 + i + dF.get ⟨3, by decide⟩ = gb + dF.get ⟨3, by decide⟩ + 1 + i := by omega
    have h2 : f0b + i + dF.get ⟨0, by decide⟩ = f0b + dF.get ⟨0, by decide⟩ + i := by omega
    rw [h1, h2]
  · simp only [Nat.add_assoc, Nat.add_comm (dF.get ⟨0, by decide⟩)]

private theorem shift_skSgC0Loop (dF : Vec4 Nat) : ∀ n b,
    (skSgC0Loop n b).map (shiftSkelOp dF) = skSgC0Loop n (b + dF.get ⟨0, by decide⟩)
  | 0, _ => rfl
  | n + 1, b => by
    simp only [skSgC0Loop, List.map_append, shift_skPopN, shift_skSgC0Loop dF n]
    have : b + 4 + dF.get ⟨0, by decide⟩ = b + dF.get ⟨0, by decide⟩ + 4 := by omega
    rw [this]

private theorem shift_skSgC1ContLoop (dF : Vec4 Nat) : ∀ n b1 b2,
    (skSgC1ContLoop n b1 b2).map (shiftSkelOp dF) =
      skSgC1ContLoop n (b1 + dF.get ⟨1, by decide⟩) (b2 + dF.get ⟨2, by decide⟩)
  | 0, _, _ => rfl
  | n + 1, b1, b2 => by
    simp only [skSgC1ContLoop, List.map_append, shift_skPopN, shift_skPushN,
      shift_skSgC1ContLoop dF n]
    have h1 : b1 + 4 + dF.get ⟨1, by decide⟩ = b1 + dF.get ⟨1, by decide⟩ + 4 := by omega
    have h2 : b2 + 2 + dF.get ⟨2, by decide⟩ = b2 + dF.get ⟨2, by decide⟩ + 2 := by omega
    rw [h1, h2]

private theorem shift_skSgC2ContLoop (dF : Vec4 Nat) : ∀ n b0 b1 b2,
    (skSgC2ContLoop n b0 b1 b2).map (shiftSkelOp dF) =
      skSgC2ContLoop n (b0 + dF.get ⟨0, by decide⟩) (b1 + dF.get ⟨1, by decide⟩)
        (b2 + dF.get ⟨2, by decide⟩)
  | 0, _, _, _ => rfl
  | n + 1, b0, b1, b2 => by
    simp only [skSgC2ContLoop, List.map_append, shift_skPopN, shift_skPushN,
      shift_skSgC2ContLoop dF n]
    have h0 : b0 + 4 + dF.get ⟨0, by decide⟩ = b0 + dF.get ⟨0, by decide⟩ + 4 := by omega
    have h1 : b1 + 4 + dF.get ⟨1, by decide⟩ = b1 + dF.get ⟨1, by decide⟩ + 4 := by omega
    have h2 : b2 + 2 + dF.get ⟨2, by decide⟩ = b2 + dF.get ⟨2, by decide⟩ + 2 := by omega
    rw [h0, h1, h2]

private theorem skelMatch_pushN {S f base n ws} (hSl : OptSliceAt S f base ws)
    (hLen : ws.length = n) :
    SkelMatchList S (ws.map (.fifoPush f)) (skPushN f base n) := by
  refine ⟨by simp [skPushN, hLen], fun k hk1 hk2 => ?_⟩
  simp only [List.length_map] at hk1
  have h1 := hSl k hk1
  simpa [skPushN, opMatchesSkel] using h1

private theorem skelMatch_popN {S f base n ws} (hSl : OptSliceAt S f base ws)
    (hLen : ws.length = n) :
    SkelMatchList S (ws.map (.fifoPop f)) (skPopN f base n) := by
  refine ⟨by simp [skPopN, hLen], fun k hk1 hk2 => ?_⟩
  simp only [List.length_map] at hk1
  have h1 := hSl k hk1
  simpa [skPopN, opMatchesSkel] using h1

private theorem skelMatch_exch8 {S pf qf pb qb loc rem}
    (hLoc : OptSliceAt S pf pb (rot7f loc)) (hRem : OptSliceAt S qf qb (rot7f rem))
    (hl : loc.length = 8) (hr : rem.length = 8) :
    SkelMatchList S (ioOfTrace (feAddFifoTr pf qf loc rem)) (skExch8 pf qf pb qb) := by
  rw [ioOfTrace_feAddFifo pf qf loc rem hl hr]
  match loc, hl, rem, hr with
  | [a0, a1, a2, a3, a4, a5, a6, a7], _, [b0, b1, b2, b3, b4, b5, b6, b7], _ =>
    have hp := fun i (hi : i < 8) => hLoc i (by simpa [rot7f] using hi)
    have hq := fun i (hi : i < 8) => hRem i (by simpa [rot7f] using hi)
    dsimp only [skExch8]
    rw [range8_eq]
    dsimp only [List.map, List.flatten, List.append]
    refine skelMatchList_cons ⟨rfl, hp 0 (by decide)⟩ (skelMatchList_cons ⟨rfl, hq 0 (by decide)⟩
      (skelMatchList_cons ⟨rfl, hp 1 (by decide)⟩ (skelMatchList_cons ⟨rfl, hq 1 (by decide)⟩
      (skelMatchList_cons ⟨rfl, hp 2 (by decide)⟩ (skelMatchList_cons ⟨rfl, hq 2 (by decide)⟩
      (skelMatchList_cons ⟨rfl, hp 3 (by decide)⟩ (skelMatchList_cons ⟨rfl, hq 3 (by decide)⟩
      (skelMatchList_cons ⟨rfl, hp 4 (by decide)⟩ (skelMatchList_cons ⟨rfl, hq 4 (by decide)⟩
      (skelMatchList_cons ⟨rfl, hp 5 (by decide)⟩ (skelMatchList_cons ⟨rfl, hq 5 (by decide)⟩
      (skelMatchList_cons ⟨rfl, hp 6 (by decide)⟩ (skelMatchList_cons ⟨rfl, hq 6 (by decide)⟩
      (skelMatchList_cons ⟨rfl, hp 7 (by decide)⟩ (skelMatchList_cons ⟨rfl, hq 7 (by decide)⟩
        (skelMatchList_nil S))))))))))))))))

private theorem skelMatch_maddFg {S fb gb f g}
    (hF : OptSliceAt S ⟨2, by decide⟩ fb f) (hG : OptSliceAt S ⟨3, by decide⟩ gb g)
    (hf : f.length = 8) (hg : g.length = 8) :
    SkelMatchList S (ioOfTrace (c2MaddFgTrace f g)) (skMaddFg fb gb) := by
  rw [ioOfTrace_c2MaddFg f g hf hg]
  match f, hf, g, hg with
  | [a0, a1, a2, a3, a4, a5, a6, a7], _, [b0, b1, b2, b3, b4, b5, b6, b7], _ =>
    have hp := fun i (hi : i < 8) => hF i (by simpa using hi)
    have hq := fun i (hi : i < 8) => hG i (by simpa using hi)
    dsimp only [skMaddFg]
    rw [range8_eq]
    dsimp only [List.zipWith, List.map, List.flatten, List.append]
    refine skelMatchList_cons ⟨rfl, hp 0 (by decide)⟩ (skelMatchList_cons ⟨rfl, hq 0 (by decide)⟩
      (skelMatchList_cons ⟨rfl, hp 1 (by decide)⟩ (skelMatchList_cons ⟨rfl, hq 1 (by decide)⟩
      (skelMatchList_cons ⟨rfl, hp 2 (by decide)⟩ (skelMatchList_cons ⟨rfl, hq 2 (by decide)⟩
      (skelMatchList_cons ⟨rfl, hp 3 (by decide)⟩ (skelMatchList_cons ⟨rfl, hq 3 (by decide)⟩
      (skelMatchList_cons ⟨rfl, hp 4 (by decide)⟩ (skelMatchList_cons ⟨rfl, hq 4 (by decide)⟩
      (skelMatchList_cons ⟨rfl, hp 5 (by decide)⟩ (skelMatchList_cons ⟨rfl, hq 5 (by decide)⟩
      (skelMatchList_cons ⟨rfl, hp 6 (by decide)⟩ (skelMatchList_cons ⟨rfl, hq 6 (by decide)⟩
      (skelMatchList_cons ⟨rfl, hp 7 (by decide)⟩ (skelMatchList_cons ⟨rfl, hq 7 (by decide)⟩
      (skelMatchList_cons rfl (skelMatchList_cons rfl
        (skelMatchList_nil S))))))))))))))))))

private theorem skelMatch_w0Add {S xb yb x y}
    (hX : OptSliceAt S ⟨2, by decide⟩ xb (rot7f x))
    (hY : OptSliceAt S ⟨3, by decide⟩ yb (rot7f y))
    (hx : x.length = 8) (hy : y.length = 8) :
    SkelMatchList S (ioOfTrace (c2W0AddTrace x y)) (skW0Add xb yb) := by
  rw [ioOfTrace_c2W0Add x y hx hy]
  match x, hx, y, hy with
  | [a0, a1, a2, a3, a4, a5, a6, a7], _, [b0, b1, b2, b3, b4, b5, b6, b7], _ =>
    have hp := fun i (hi : i < 8) => hX i (by simpa [rot7f] using hi)
    have hq := fun i (hi : i < 8) => hY i (by simpa [rot7f] using hi)
    dsimp only [skW0Add]
    rw [range8_eq]
    dsimp only [List.take, List.zipWith, List.map, List.flatten, List.append, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    refine skelMatchList_cons ⟨rfl, hp 0 (by decide)⟩ (skelMatchList_cons ⟨rfl, hq 0 (by decide)⟩
      (skelMatchList_cons ⟨rfl, hp 1 (by decide)⟩ (skelMatchList_cons ⟨rfl, hq 1 (by decide)⟩
      (skelMatchList_cons ⟨rfl, hp 2 (by decide)⟩ (skelMatchList_cons ⟨rfl, hq 2 (by decide)⟩
      (skelMatchList_cons ⟨rfl, hp 3 (by decide)⟩ (skelMatchList_cons ⟨rfl, hq 3 (by decide)⟩
      (skelMatchList_cons ⟨rfl, hp 4 (by decide)⟩ (skelMatchList_cons ⟨rfl, hq 4 (by decide)⟩
      (skelMatchList_cons ⟨rfl, hp 5 (by decide)⟩ (skelMatchList_cons ⟨rfl, hq 5 (by decide)⟩
      (skelMatchList_cons ⟨rfl, hp 6 (by decide)⟩ (skelMatchList_cons ⟨rfl, hq 6 (by decide)⟩
      (skelMatchList_cons ⟨rfl, hp 7 (by decide)⟩ (skelMatchList_cons ⟨rfl, hq 7 (by decide)⟩
        (skelMatchList_nil S))))))))))))))))

private theorem skelMatch_w1W2 {S gb f0b f3b g f'}
    (hG : OptSliceAt S ⟨3, by decide⟩ gb (rot7f g))
    (hF0 : OptSliceAt S ⟨0, by decide⟩ f0b f')
    (hF3 : OptSliceAt S ⟨3, by decide⟩ f3b f')
    (hg : g.length = 8) (hf : f'.length = 8) :
    SkelMatchList S (ioOfTrace (c2W1W2DblAddTrace g f')) (skW1W2 gb f0b f3b) := by
  rw [ioOfTrace_c2W1W2 g f' hg hf]
  match g, hg, f', hf with
  | [g0, g1, g2, g3, g4, g5, g6, g7], _, [f0, f1, f2, f3, f4, f5, f6, f7], _ =>
    have hp := fun i (hi : i < 8) => hG i (by simpa [rot7f] using hi)
    have h0 := fun i (hi : i < 8) => hF0 i (by simpa using hi)
    have h3 := fun i (hi : i < 8) => hF3 i (by simpa using hi)
    dsimp only [skW1W2, skPushN]
    rw [range7_eq, range8_eq]
    dsimp only [List.take, List.zipWith, List.map, List.flatten, List.append, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    refine skelMatchList_cons ⟨rfl, hp 0 (by decide)⟩
      (skelMatchList_cons ⟨rfl, hp 1 (by decide)⟩ (skelMatchList_cons ⟨rfl, h0 0 (by decide)⟩
      (skelMatchList_cons ⟨rfl, hp 2 (by decide)⟩ (skelMatchList_cons ⟨rfl, h0 1 (by decide)⟩
      (skelMatchList_cons ⟨rfl, hp 3 (by decide)⟩ (skelMatchList_cons ⟨rfl, h0 2 (by decide)⟩
      (skelMatchList_cons ⟨rfl, hp 4 (by decide)⟩ (skelMatchList_cons ⟨rfl, h0 3 (by decide)⟩
      (skelMatchList_cons ⟨rfl, hp 5 (by decide)⟩ (skelMatchList_cons ⟨rfl, h0 4 (by decide)⟩
      (skelMatchList_cons ⟨rfl, hp 6 (by decide)⟩ (skelMatchList_cons ⟨rfl, h0 5 (by decide)⟩
      (skelMatchList_cons ⟨rfl, hp 7 (by decide)⟩ (skelMatchList_cons ⟨rfl, h0 6 (by decide)⟩
      (skelMatchList_cons ⟨rfl, h0 7 (by decide)⟩
      (skelMatchList_cons ⟨rfl, h3 0 (by decide)⟩ (skelMatchList_cons ⟨rfl, h3 1 (by decide)⟩
      (skelMatchList_cons ⟨rfl, h3 2 (by decide)⟩ (skelMatchList_cons ⟨rfl, h3 3 (by decide)⟩
      (skelMatchList_cons ⟨rfl, h3 4 (by decide)⟩ (skelMatchList_cons ⟨rfl, h3 5 (by decide)⟩
      (skelMatchList_cons ⟨rfl, h3 6 (by decide)⟩ (skelMatchList_cons ⟨rfl, h3 7 (by decide)⟩
        (skelMatchList_nil S))))))))))))))))))))))))

private theorem ioOfTrace_c0SgRound (u v q r : BitVec 32) (isLast : Bool) :
    ioOfTrace (c0SgRoundTrace u v q r isLast) =
      [.fifoPop ⟨0, by decide⟩ u, .fifoPop ⟨0, by decide⟩ v,
       .fifoPop ⟨0, by decide⟩ q, .fifoPop ⟨0, by decide⟩ r] := by
  cases isLast <;>
    simp [c0SgRoundTrace, ioOfTrace_append, ioOfTrace_pureOffs, ioOfTrace_sgUpdateDe,
      ioOfTrace_cons, ioOfTrace_nil, isCommOp]

private theorem ioOfTrace_c1SgRoundCont (u v q r f0' g0' : BitVec 32) :
    ioOfTrace (c1SgRoundContTrace u v q r f0' g0') =
      [.fifoPop ⟨1, by decide⟩ u, .fifoPop ⟨1, by decide⟩ v,
       .fifoPop ⟨1, by decide⟩ q, .fifoPop ⟨1, by decide⟩ r,
       .fifoPush ⟨2, by decide⟩ f0', .fifoPush ⟨2, by decide⟩ g0'] := by
  simp [c1SgRoundContTrace, ioOfTrace_append, ioOfTrace_pureOffs, ioOfTrace_sgLimb0Reg,
    ioOfTrace_sgUpdateFg8, ioOfTrace_c1SgCpy, ioOfTrace_cons, isCommOp]

private theorem ioOfTrace_c1SgRoundLast (u v q r fSign : BitVec 32) :
    ioOfTrace (c1SgRoundLastTrace u v q r fSign) =
      [.fifoPop ⟨1, by decide⟩ u, .fifoPop ⟨1, by decide⟩ v,
       .fifoPop ⟨1, by decide⟩ q, .fifoPop ⟨1, by decide⟩ r,
       .fifoPush ⟨0, by decide⟩ fSign] := by
  simp [c1SgRoundLastTrace, ioOfTrace_append, ioOfTrace_pureOffs, ioOfTrace_sgUpdateFg,
    ioOfTrace_cons, ioOfTrace_nil, isCommOp]

private theorem ioOfTrace_c2InitPopX (ws : List (BitVec 32)) :
    ioOfTrace (c2InitPopXTrace ws) = ws.map (.fifoPop ⟨2, by decide⟩) := by
  induction ws with
  | nil => rfl
  | cons _ _ ih =>
    simp [c2InitPopXTrace, ioOfTrace_cons, isCommOp, ih]

private theorem skelMatch_c0SgLoop {S} : ∀ (n b0 : Nat) (d e : List (BitVec 32))
    (mats : List SgMat4),
    mats.length = n + 1 → OptSliceAt S ⟨0, by decide⟩ b0 (flatSgMats mats) →
    SkelMatchList S (ioOfTrace (c0SgLoopRun d e mats).1)
      (skSgC0Loop n b0 ++ skPopN ⟨0, by decide⟩ (b0 + 4 * n) 4)
  | 0, b0, d, e, [(u, v, q, r)], _, hSl => by
    simp only [c0SgLoopRun, ioOfTrace_c0SgRound, skSgC0Loop, List.nil_append, Nat.mul_zero,
      Nat.add_zero]
    exact skelMatch_popN hSl rfl
  | n + 1, b0, d, e, (u, v, q, r) :: m2 :: rest, hLen, hSl => by
    simp only [flatSgMats] at hSl
    obtain ⟨hHead, hTail⟩ := optSliceAt_append
      (a := [u, v, q, r]) (b := flatSgMats (m2 :: rest)) hSl
    simp only [c0SgLoopRun, ioOfTrace_append, ioOfTrace_c0SgRound, skSgC0Loop, List.append_assoc]
    have hRec := skelMatch_c0SgLoop n (b0 + 4) (sgUpdateDeBv u v d e) (sgUpdateDeBv q r d e)
      (m2 :: rest) (by simp only [List.length_cons] at hLen ⊢; omega) hTail
    have hEq : b0 + 4 + 4 * n = b0 + 4 * (n + 1) := by omega
    rw [hEq] at hRec
    exact skelMatchList_append (skelMatch_popN hHead rfl) hRec
  | _, _, _, _, [], hLen, _ => by simp at hLen
  | _ + 1, _, _, _, [_], hLen, _ => by simp at hLen

private theorem skelMatch_c1SgLoop {S} : ∀ (n b1 b2 bSign : Nat) (f g : List (BitVec 32))
    (mats : List SgMat4),
    mats.length = n + 1 →
    OptSliceAt S ⟨1, by decide⟩ b1 (flatSgMats mats) →
    OptSliceAt S ⟨2, by decide⟩ b2 (flatSgNexts (c1SgLoopRun f g mats).2.2) →
    (S ⟨0, by decide⟩)[bSign]? = some (some (c1SgLoopRun f g mats).2.1) →
    SkelMatchList S (ioOfTrace (c1SgLoopRun f g mats).1)
      (skSgC1ContLoop n b1 b2 ++ skPopN ⟨1, by decide⟩ (b1 + 4 * n) 4 ++
        [.push ⟨0, by decide⟩ bSign false])
  | 0, b1, b2, bSign, f, g, [(u, v, q, r)], _, hM, _, hSign => by
    simp only [c1SgLoopRun, ioOfTrace_c1SgRoundLast, skSgC1ContLoop, List.nil_append, Nat.mul_zero,
      Nat.add_zero]
    have hS : [BioIoOp.fifoPop ⟨1, by decide⟩ u, .fifoPop ⟨1, by decide⟩ v,
        .fifoPop ⟨1, by decide⟩ q, .fifoPop ⟨1, by decide⟩ r,
        .fifoPush ⟨0, by decide⟩ ((sgUpdateFg u v (f.take 3) (g.take 3)).getLastD 0#32)] =
        ([u, v, q, r].map (.fifoPop ⟨1, by decide⟩)) ++
          [BioIoOp.fifoPush ⟨0, by decide⟩
            ((sgUpdateFg u v (f.take 3) (g.take 3)).getLastD 0#32)] :=
      rfl
    rw [hS]
    exact skelMatchList_append (skelMatch_popN hM rfl)
      (skelMatchList_cons ⟨rfl, hSign⟩ (skelMatchList_nil S))
  | n + 1, b1, b2, bSign, f, g, (u, v, q, r) :: m2 :: rest, hLen, hM, hNx, hSign => by
    simp only [flatSgMats] at hM
    obtain ⟨hMHead, hMTail⟩ := optSliceAt_append
      (a := [u, v, q, r]) (b := flatSgMats (m2 :: rest)) hM
    dsimp only [c1SgLoopRun] at hNx hSign ⊢
    simp only [flatSgNexts] at hNx
    obtain ⟨hNHead, hNTail⟩ := optSliceAt_append
      (a := [sgLimb0 u v (f.getD 0 0#32) (f.getD 1 0#32) (g.getD 0 0#32) (g.getD 1 0#32),
             sgLimb0 q r (f.getD 0 0#32) (f.getD 1 0#32) (g.getD 0 0#32) (g.getD 1 0#32)])
      (b := flatSgNexts (c1SgLoopRun (sgUpdateFg u v f g) (sgUpdateFg q r f g) (m2 :: rest)).2.2)
      hNx
    simp only [ioOfTrace_append, ioOfTrace_c1SgRoundCont, skSgC1ContLoop, List.append_assoc]
    have hRec := skelMatch_c1SgLoop n (b1 + 4) (b2 + 2) bSign (sgUpdateFg u v f g)
      (sgUpdateFg q r f g) (m2 :: rest) (by simp only [List.length_cons] at hLen ⊢; omega)
      hMTail hNTail hSign
    have hEq : b1 + 4 + 4 * n = b1 + 4 * (n + 1) := by omega
    rw [hEq] at hRec
    simp only [List.append_assoc] at hRec
    have hRnd : ∀ f0' g0', [BioIoOp.fifoPop ⟨1, by decide⟩ u, .fifoPop ⟨1, by decide⟩ v,
        .fifoPop ⟨1, by decide⟩ q, .fifoPop ⟨1, by decide⟩ r,
        .fifoPush ⟨2, by decide⟩ f0', .fifoPush ⟨2, by decide⟩ g0'] =
        ([u, v, q, r].map (.fifoPop ⟨1, by decide⟩)) ++
          ([f0', g0'].map (.fifoPush ⟨2, by decide⟩)) := fun _ _ => rfl
    rw [hRnd, List.append_assoc]
    exact skelMatchList_append (skelMatch_popN hMHead rfl)
      (skelMatchList_append (skelMatch_pushN hNHead rfl) hRec)
  | _, _, _, _, _, _, [], hLen, _, _, _ => by simp at hLen
  | _ + 1, _, _, _, _, _, [_], hLen, _, _, _ => by simp at hLen

private theorem skelMatch_c2SgLoop {S} : ∀ (n b0 b1 b2 : Nat) (m f0 g0 : BitVec 32)
    (nexts : List (BitVec 32 × BitVec 32)),
    nexts.length = n →
    OptSliceAt S ⟨0, by decide⟩ b0 (flatSgMats (c2SgLoopRun m f0 g0 nexts).2) →
    OptSliceAt S ⟨1, by decide⟩ b1 (flatSgMats (c2SgLoopRun m f0 g0 nexts).2) →
    OptSliceAt S ⟨2, by decide⟩ b2 (flatSgNexts nexts) →
    SkelMatchList S (ioOfTrace (c2SgLoopRun m f0 g0 nexts).1)
      (skSgC2ContLoop n b0 b1 b2 ++
        skPushN ⟨0, by decide⟩ (b0 + 4 * n) 4 ++ skPushN ⟨1, by decide⟩ (b1 + 4 * n) 4)
  | 0, b0, b1, b2, m, f0, g0, [], _, hM0, hM1, _ => by
    dsimp only [c2SgLoopRun] at hM0 hM1 ⊢
    generalize divstepsN_bv32 2 m f0 g0 = d2 at hM0 hM1 ⊢
    rcases d2 with ⟨_, u, v, q, r⟩
    simp only [ioOfTrace_c2SgRound, List.append_nil, skSgC2ContLoop, List.nil_append, Nat.mul_zero,
      Nat.add_zero]
    have hEq : [BioIoOp.fifoPush ⟨0, by decide⟩ u, .fifoPush ⟨0, by decide⟩ v,
        .fifoPush ⟨0, by decide⟩ q, .fifoPush ⟨0, by decide⟩ r,
        .fifoPush ⟨1, by decide⟩ u, .fifoPush ⟨1, by decide⟩ v,
        .fifoPush ⟨1, by decide⟩ q, .fifoPush ⟨1, by decide⟩ r] =
        [u, v, q, r].map (.fifoPush ⟨0, by decide⟩) ++
          [u, v, q, r].map (.fifoPush ⟨1, by decide⟩) := rfl
    rw [hEq]
    exact skelMatchList_append (skelMatch_pushN hM0 rfl) (skelMatch_pushN hM1 rfl)
  | n + 1, b0, b1, b2, m, f0, g0, (f0', g0') :: rest, hLen, hM0, hM1, hNx => by
    dsimp only [c2SgLoopRun] at hM0 hM1 ⊢
    generalize divstepsN_bv32 3 m f0 g0 = d3 at hM0 hM1 ⊢
    rcases d3 with ⟨m', u, v, q, r⟩
    simp only [flatSgMats] at hM0 hM1
    simp only [flatSgNexts] at hNx
    obtain ⟨h0H, h0T⟩ := optSliceAt_append
      (a := [u, v, q, r]) (b := flatSgMats (c2SgLoopRun m' f0' g0' rest).2) hM0
    obtain ⟨h1H, h1T⟩ := optSliceAt_append
      (a := [u, v, q, r]) (b := flatSgMats (c2SgLoopRun m' f0' g0' rest).2) hM1
    obtain ⟨hNH, hNT⟩ := optSliceAt_append
      (a := [f0', g0']) (b := flatSgNexts rest) hNx
    simp only [ioOfTrace_append, ioOfTrace_c2SgRound, skSgC2ContLoop, List.append_assoc]
    have hRec := skelMatch_c2SgLoop n (b0 + 4) (b1 + 4) (b2 + 2) m' f0' g0' rest
      (by simp only [List.length_cons] at hLen; omega) h0T h1T hNT
    have e0 : b0 + 4 + 4 * n = b0 + 4 * (n + 1) := by omega
    have e1 : b1 + 4 + 4 * n = b1 + 4 * (n + 1) := by omega
    rw [e0, e1] at hRec
    simp only [List.append_assoc] at hRec
    have hRnd : [BioIoOp.fifoPush ⟨0, by decide⟩ u, .fifoPush ⟨0, by decide⟩ v,
        .fifoPush ⟨0, by decide⟩ q, .fifoPush ⟨0, by decide⟩ r,
        .fifoPush ⟨1, by decide⟩ u, .fifoPush ⟨1, by decide⟩ v,
        .fifoPush ⟨1, by decide⟩ q, .fifoPush ⟨1, by decide⟩ r] =
        [u, v, q, r].map (.fifoPush ⟨0, by decide⟩) ++
          [u, v, q, r].map (.fifoPush ⟨1, by decide⟩) := rfl
    rw [hRnd, List.append_assoc]
    exact skelMatchList_append (skelMatch_pushN h0H rfl)
      (skelMatchList_append (skelMatch_pushN h1H rfl)
        (skelMatchList_append (skelMatch_popN hNH rfl) hRec))
  | 0, _, _, _, _, _, _, _ :: _, hLen, _, _, _ => by simp at hLen
  | _ + 1, _, _, _, _, _, _, [], hLen, _, _, _ => by simp at hLen

/-! ## 4. Lockstep Comb & SafeGCD Agreements (`ed3CombRun` / `ed3SgRun`) -/

private theorem ed3CombStreamStep_length (i0 : C0IterInputs) (i1 : C1IterInputs)
    (i2 : C2IterInputs) (h0 : i0.Valid) (h1 : i1.Valid) (h2 : i2.Valid) (f : FifoId) :
    (ed3CombStreamStep i0 i1 i2 f).length = ed3DeltaF.get f := by
  rcases h0 with ⟨hbB, hsC2, hf0, _, _, hy1, hm1H, hfH, hy2, hm1L, hfL⟩
  rcases h1 with ⟨haA, hh', hf1, hx1, hm0H, hgH, hx2, hm0L, hgL⟩
  rcases h2 with ⟨hx0, hy0, hg', _, _, ht1, hz1, hhH, heH⟩
  rcases f with ⟨fn, hfn⟩
  match fn, hfn with
  | 0, _ =>
    simp only [ed3CombStreamStep, Vec4.get, List.length_map, List.length_append,
      List.length_cons, List.length_nil, rot7f_length _ hbB, hf0, rot7f_length _ hy1,
      rot7f_length _ hm1H, rot7f_length _ hy2, rot7f_length _ hm1L]
  | 1, _ =>
    simp only [ed3CombStreamStep, Vec4.get, List.length_map, List.length_append,
      List.length_cons, List.length_nil, rot7f_length _ haA, hh', rot7f_length _ hx1,
      rot7f_length _ hm0H, rot7f_length _ hx2, rot7f_length _ hm0L]
  | 2, _ =>
    simp only [ed3CombStreamStep, Vec4.get, List.length_map, List.length_append,
      rot7f_length _ hx0, rot7f_length _ hsC2, ht1, hfH, heH, hfL]
  | 3, _ =>
    simp only [ed3CombStreamStep, Vec4.get, List.length_map, List.length_append,
      rot7f_length _ hy0, rot7f_length _ hg', hf1, rot7f_length _ hz1, hgH, hhH, hgL]

private theorem ed3CombStreams_length :
    ∀ (l0 : List C0IterInputs) (l1 : List C1IterInputs) (l2 : List C2IterInputs),
      l0.length = l1.length → l1.length = l2.length →
      (∀ i ∈ l0, i.Valid) → (∀ i ∈ l1, i.Valid) → (∀ i ∈ l2, i.Valid) →
      ∀ f : FifoId, (ed3CombStreams l0 l1 l2 f).length = l0.length * ed3DeltaF.get f
  | [], [], [], _, _, _, _, _, _ => by simp [ed3CombStreams]
  | i0 :: r0, i1 :: r1, i2 :: r2, h01, h12, hv0, hv1, hv2, f => by
    simp only [ed3CombStreams, List.length_append, List.length_cons, Nat.succ_mul]
    rw [ed3CombStreamStep_length i0 i1 i2 (hv0 i0 (List.mem_cons_self ..))
          (hv1 i1 (List.mem_cons_self ..)) (hv2 i2 (List.mem_cons_self ..)) f,
        ed3CombStreams_length r0 r1 r2 (by simp at h01; exact h01) (by simp at h12; exact h12)
          (fun x hx => hv0 x (List.mem_cons_of_mem _ hx))
          (fun x hx => hv1 x (List.mem_cons_of_mem _ hx))
          (fun x hx => hv2 x (List.mem_cons_of_mem _ hx)) f]
    omega
  | [], _ :: _, _, h01, _, _, _, _, _ | _ :: _, [], _, h01, _, _, _, _, _ => by simp at h01
  | _ :: _, _ :: _, [], _, h12, _, _, _, _ => by simp at h12

private structure CombIterSlices (S : FifoId → List (Option (BitVec 32))) (r : Nat)
    (i0 : C0IterInputs) (i1 : C1IterInputs) (i2 : C2IterInputs) : Prop where
  s0_bB : OptSliceAt S 0 (34 + (scaleVec4 r ed3DeltaF).get 0) (rot7f i0.bB)
  s0_f' : OptSliceAt S 0 (42 + (scaleVec4 r ed3DeltaF).get 0) i0.f'
  s0_cmd0 : (S 0)[50 + (scaleVec4 r ed3DeltaF).get 0]? = some (some i0.cmdHi)
  s0_cmd1 : (S 0)[51 + (scaleVec4 r ed3DeltaF).get 0]? = some (some i0.cmdLo)
  s0_y1 : OptSliceAt S 0 (52 + (scaleVec4 r ed3DeltaF).get 0) (rot7f i0.y1)
  s0_m1H : OptSliceAt S 0 (60 + (scaleVec4 r ed3DeltaF).get 0) (rot7f i0.m1H)
  s0_y2 : OptSliceAt S 0 (68 + (scaleVec4 r ed3DeltaF).get 0) (rot7f i0.y2)
  s0_m1L : OptSliceAt S 0 (76 + (scaleVec4 r ed3DeltaF).get 0) (rot7f i0.m1L)
  s1_aA : OptSliceAt S 1 (32 + (scaleVec4 r ed3DeltaF).get 1) (rot7f i1.aA)
  s1_h' : OptSliceAt S 1 (40 + (scaleVec4 r ed3DeltaF).get 1) i1.h'
  s1_cmd0 : (S 1)[48 + (scaleVec4 r ed3DeltaF).get 1]? = some (some i0.cmdHi)
  s1_cmd1 : (S 1)[49 + (scaleVec4 r ed3DeltaF).get 1]? = some (some i0.cmdLo)
  s1_x1 : OptSliceAt S 1 (50 + (scaleVec4 r ed3DeltaF).get 1) (rot7f i1.x1)
  s1_m0H : OptSliceAt S 1 (58 + (scaleVec4 r ed3DeltaF).get 1) (rot7f i1.m0H)
  s1_x2 : OptSliceAt S 1 (66 + (scaleVec4 r ed3DeltaF).get 1) (rot7f i1.x2)
  s1_m0L : OptSliceAt S 1 (74 + (scaleVec4 r ed3DeltaF).get 1) (rot7f i1.m0L)
  s2_x0 : OptSliceAt S 2 (24 + (scaleVec4 r ed3DeltaF).get 2) (rot7f i2.x0)
  s2_sC2 : OptSliceAt S 2 (32 + (scaleVec4 r ed3DeltaF).get 2) (rot7f i0.sC2)
  s2_t1 : OptSliceAt S 2 (40 + (scaleVec4 r ed3DeltaF).get 2) i2.t1
  s2_fH : OptSliceAt S 2 (48 + (scaleVec4 r ed3DeltaF).get 2) i0.fH
  s2_eH : OptSliceAt S 2 (56 + (scaleVec4 r ed3DeltaF).get 2) i2.eH
  s2_fL : OptSliceAt S 2 (64 + (scaleVec4 r ed3DeltaF).get 2) i0.fL
  s3_y0 : OptSliceAt S 3 (25 + (scaleVec4 r ed3DeltaF).get 3) (rot7f i2.y0)
  s3_g' : OptSliceAt S 3 (33 + (scaleVec4 r ed3DeltaF).get 3) (rot7f i2.g')
  s3_f' : OptSliceAt S 3 (41 + (scaleVec4 r ed3DeltaF).get 3) i1.f'
  s3_z1 : OptSliceAt S 3 (49 + (scaleVec4 r ed3DeltaF).get 3) (rot7f i2.z1)
  s3_gH : OptSliceAt S 3 (57 + (scaleVec4 r ed3DeltaF).get 3) i1.gH
  s3_hH : OptSliceAt S 3 (65 + (scaleVec4 r ed3DeltaF).get 3) i2.hH
  s3_gL : OptSliceAt S 3 (73 + (scaleVec4 r ed3DeltaF).get 3) i1.gL

private theorem combIterSlices_mk {S : FifoId → List (Option (BitVec 32))} (r : Nat)
    (i0 : C0IterInputs) (i1 : C1IterInputs) (i2 : C2IterInputs)
    (hv0 : i0.Valid) (hv1 : i1.Valid) (hv2 : i2.Valid)
    (hSl : ∀ f : FifoId,
      let base := match f.val with | 0 => 34 | 1 => 32 | 2 => 24 | _ => 25
      let dF := scaleVec4 r ed3DeltaF
      ∀ i (hi : i < (ed3CombStreamStep i0 i1 i2 f).length),
        (S f)[base + dF.get f + i]? = some ((ed3CombStreamStep i0 i1 i2 f)[i]'hi)) :
    CombIterSlices S r i0 i1 i2 := by
  rcases hv0 with ⟨hbB, hsC2, hf'0, _, _, hy1, hm1H, hfH, hy2, _, _⟩
  rcases hv1 with ⟨haA, hh', hf'1, hx1, hm0H, hgH, hx2, _, _⟩
  rcases hv2 with ⟨hx0, hy0, hg', _, _, ht1, hz1, hhH, heH⟩
  have hS0 : OptSliceAt S 0 (34 + (scaleVec4 r ed3DeltaF).get 0)
      (rot7f i0.bB ++ (i0.f' ++ ([i0.cmdHi, i0.cmdLo] ++
       (rot7f i0.y1 ++ (rot7f i0.m1H ++ (rot7f i0.y2 ++ rot7f i0.m1L)))))) := fun i hi => by
    have h := hSl 0 i (by simpa [ed3CombStreamStep] using hi)
    have hB : (match (0 : FifoId).val with | 0 => 34 | 1 => 32 | 2 => 24 | _ => 25) = 34 := rfl
    rw [hB] at h
    simpa only [ed3CombStreamStep, List.getElem_map] using h
  have hS1 : OptSliceAt S 1 (32 + (scaleVec4 r ed3DeltaF).get 1)
      (rot7f i1.aA ++ (i1.h' ++ ([i0.cmdHi, i0.cmdLo] ++
       (rot7f i1.x1 ++ (rot7f i1.m0H ++ (rot7f i1.x2 ++ rot7f i1.m0L)))))) := fun i hi => by
    have h := hSl 1 i (by simpa [ed3CombStreamStep] using hi)
    have hB : (match (1 : FifoId).val with | 0 => 34 | 1 => 32 | 2 => 24 | _ => 25) = 32 := rfl
    rw [hB] at h
    simpa only [ed3CombStreamStep, List.getElem_map] using h
  have hS2 : OptSliceAt S 2 (24 + (scaleVec4 r ed3DeltaF).get 2)
      (rot7f i2.x0 ++ (rot7f i0.sC2 ++ (i2.t1 ++ (i0.fH ++ (i2.eH ++ i0.fL))))) := fun i hi => by
    have h := hSl 2 i (by simpa [ed3CombStreamStep] using hi)
    have hB : (match (2 : FifoId).val with | 0 => 34 | 1 => 32 | 2 => 24 | _ => 25) = 24 := rfl
    rw [hB] at h
    simpa only [ed3CombStreamStep, List.getElem_map] using h
  have hS3 : OptSliceAt S 3 (25 + (scaleVec4 r ed3DeltaF).get 3)
      (rot7f i2.y0 ++ (rot7f i2.g' ++ (i1.f' ++
       (rot7f i2.z1 ++ (i1.gH ++ (i2.hH ++ i1.gL)))))) := fun i hi => by
    have h := hSl 3 i (by simpa [ed3CombStreamStep] using hi)
    have hB : (match (3 : FifoId).val with | 0 => 34 | 1 => 32 | 2 => 24 | _ => 25) = 25 := rfl
    rw [hB] at h
    simpa only [ed3CombStreamStep, List.getElem_map] using h
  obtain ⟨s0_bB, s0_1⟩ := optSliceAt_append hS0
  rw [rot7f_length _ hbB, show 34 + (scaleVec4 r ed3DeltaF).get 0 + 8 =
      42 + (scaleVec4 r ed3DeltaF).get 0 by omega] at s0_1
  obtain ⟨s0_f', s0_2⟩ := optSliceAt_append s0_1
  rw [hf'0, show 42 + (scaleVec4 r ed3DeltaF).get 0 + 8 =
      50 + (scaleVec4 r ed3DeltaF).get 0 by omega] at s0_2
  obtain ⟨s0_cmd, s0_3⟩ := optSliceAt_append s0_2
  have s0_cmd1 : (S 0)[51 + (scaleVec4 r ed3DeltaF).get 0]? = some (some i0.cmdLo) := by
    rw [show 51 + (scaleVec4 r ed3DeltaF).get 0 = 50 + (scaleVec4 r ed3DeltaF).get 0 + 1 by omega]
    exact s0_cmd 1 (Nat.lt_succ_self 1)
  rw [show [i0.cmdHi, i0.cmdLo].length = 2 from rfl, show 50 + (scaleVec4 r ed3DeltaF).get 0 + 2 =
      52 + (scaleVec4 r ed3DeltaF).get 0 by omega] at s0_3
  obtain ⟨s0_y1, s0_4⟩ := optSliceAt_append s0_3
  rw [rot7f_length _ hy1, show 52 + (scaleVec4 r ed3DeltaF).get 0 + 8 =
      60 + (scaleVec4 r ed3DeltaF).get 0 by omega] at s0_4
  obtain ⟨s0_m1H, s0_5⟩ := optSliceAt_append s0_4
  rw [rot7f_length _ hm1H, show 60 + (scaleVec4 r ed3DeltaF).get 0 + 8 =
      68 + (scaleVec4 r ed3DeltaF).get 0 by omega] at s0_5
  obtain ⟨s0_y2, s0_m1L⟩ := optSliceAt_append s0_5
  rw [rot7f_length _ hy2, show 68 + (scaleVec4 r ed3DeltaF).get 0 + 8 =
      76 + (scaleVec4 r ed3DeltaF).get 0 by omega] at s0_m1L
  obtain ⟨s1_aA, s1_1⟩ := optSliceAt_append hS1
  rw [rot7f_length _ haA, show 32 + (scaleVec4 r ed3DeltaF).get 1 + 8 =
      40 + (scaleVec4 r ed3DeltaF).get 1 by omega] at s1_1
  obtain ⟨s1_h', s1_2⟩ := optSliceAt_append s1_1
  rw [hh', show 40 + (scaleVec4 r ed3DeltaF).get 1 + 8 =
      48 + (scaleVec4 r ed3DeltaF).get 1 by omega] at s1_2
  obtain ⟨s1_cmd, s1_3⟩ := optSliceAt_append s1_2
  have s1_cmd1 : (S 1)[49 + (scaleVec4 r ed3DeltaF).get 1]? = some (some i0.cmdLo) := by
    rw [show 49 + (scaleVec4 r ed3DeltaF).get 1 = 48 + (scaleVec4 r ed3DeltaF).get 1 + 1 by omega]
    exact s1_cmd 1 (Nat.lt_succ_self 1)
  rw [show [i0.cmdHi, i0.cmdLo].length = 2 from rfl, show 48 + (scaleVec4 r ed3DeltaF).get 1 + 2 =
      50 + (scaleVec4 r ed3DeltaF).get 1 by omega] at s1_3
  obtain ⟨s1_x1, s1_4⟩ := optSliceAt_append s1_3
  rw [rot7f_length _ hx1, show 50 + (scaleVec4 r ed3DeltaF).get 1 + 8 =
      58 + (scaleVec4 r ed3DeltaF).get 1 by omega] at s1_4
  obtain ⟨s1_m0H, s1_5⟩ := optSliceAt_append s1_4
  rw [rot7f_length _ hm0H, show 58 + (scaleVec4 r ed3DeltaF).get 1 + 8 =
      66 + (scaleVec4 r ed3DeltaF).get 1 by omega] at s1_5
  obtain ⟨s1_x2, s1_m0L⟩ := optSliceAt_append s1_5
  rw [rot7f_length _ hx2, show 66 + (scaleVec4 r ed3DeltaF).get 1 + 8 =
      74 + (scaleVec4 r ed3DeltaF).get 1 by omega] at s1_m0L
  obtain ⟨s2_x0, s2_1⟩ := optSliceAt_append hS2
  rw [rot7f_length _ hx0, show 24 + (scaleVec4 r ed3DeltaF).get 2 + 8 =
      32 + (scaleVec4 r ed3DeltaF).get 2 by omega] at s2_1
  obtain ⟨s2_sC2, s2_2⟩ := optSliceAt_append s2_1
  rw [rot7f_length _ hsC2, show 32 + (scaleVec4 r ed3DeltaF).get 2 + 8 =
      40 + (scaleVec4 r ed3DeltaF).get 2 by omega] at s2_2
  obtain ⟨s2_t1, s2_3⟩ := optSliceAt_append s2_2
  rw [ht1, show 40 + (scaleVec4 r ed3DeltaF).get 2 + 8 =
      48 + (scaleVec4 r ed3DeltaF).get 2 by omega] at s2_3
  obtain ⟨s2_fH, s2_4⟩ := optSliceAt_append s2_3
  rw [hfH, show 48 + (scaleVec4 r ed3DeltaF).get 2 + 8 =
      56 + (scaleVec4 r ed3DeltaF).get 2 by omega] at s2_4
  obtain ⟨s2_eH, s2_fL⟩ := optSliceAt_append s2_4
  rw [heH, show 56 + (scaleVec4 r ed3DeltaF).get 2 + 8 =
      64 + (scaleVec4 r ed3DeltaF).get 2 by omega] at s2_fL
  obtain ⟨s3_y0, s3_1⟩ := optSliceAt_append hS3
  rw [rot7f_length _ hy0, show 25 + (scaleVec4 r ed3DeltaF).get 3 + 8 =
      33 + (scaleVec4 r ed3DeltaF).get 3 by omega] at s3_1
  obtain ⟨s3_g', s3_2⟩ := optSliceAt_append s3_1
  rw [rot7f_length _ hg', show 33 + (scaleVec4 r ed3DeltaF).get 3 + 8 =
      41 + (scaleVec4 r ed3DeltaF).get 3 by omega] at s3_2
  obtain ⟨s3_f', s3_3⟩ := optSliceAt_append s3_2
  rw [hf'1, show 41 + (scaleVec4 r ed3DeltaF).get 3 + 8 =
      49 + (scaleVec4 r ed3DeltaF).get 3 by omega] at s3_3
  obtain ⟨s3_z1, s3_4⟩ := optSliceAt_append s3_3
  rw [rot7f_length _ hz1, show 49 + (scaleVec4 r ed3DeltaF).get 3 + 8 =
      57 + (scaleVec4 r ed3DeltaF).get 3 by omega] at s3_4
  obtain ⟨s3_gH, s3_5⟩ := optSliceAt_append s3_4
  rw [hgH, show 57 + (scaleVec4 r ed3DeltaF).get 3 + 8 =
      65 + (scaleVec4 r ed3DeltaF).get 3 by omega] at s3_5
  obtain ⟨s3_hH, s3_gL⟩ := optSliceAt_append s3_5
  rw [hhH, show 65 + (scaleVec4 r ed3DeltaF).get 3 + 8 =
      73 + (scaleVec4 r ed3DeltaF).get 3 by omega] at s3_gL
  exact ⟨s0_bB, s0_f', s0_cmd 0 Nat.zero_lt_two, s0_cmd1, s0_y1, s0_m1H, s0_y2, s0_m1L,
    s1_aA, s1_h', s1_cmd 0 Nat.zero_lt_two, s1_cmd1, s1_x1, s1_m0H, s1_x2, s1_m0L,
    s2_x0, s2_sC2, s2_t1, s2_fH, s2_eH, s2_fL,
    s3_y0, s3_g', s3_f', s3_z1, s3_gH, s3_hH, s3_gL⟩

private theorem ioOfTrace_c0MaddCore (cmd : BitVec 32) (x y m1 : List (BitVec 32))
    (hx : x.length = 8) (hy : y.length = 8) (hcmd : isC2TblCmd cmd) (hm1 : m1.length = 8) :
    ioOfTrace (c0MaddCoreTr cmd x y m1) =
      ioOfTrace (feAddFifoTr ⟨1, by decide⟩ ⟨0, by decide⟩ x y) ++
      ioOfTrace (feAddFifoTr ⟨1, by decide⟩ ⟨0, by decide⟩
        (feMulWords (c0AddSubCtOut cmd.msb x y) (c0TblWords cmd)) m1) := by
  have hu := c0AddSubCtOut_length cmd.msb x y hx hy
  have hm := (feMulWords_spec _ _ hu (c0TblWords_length cmd hcmd)).1
  simp only [c0MaddCoreTr, ioOfTrace_append, ioOfTrace_pureOffs, ioOfTrace_feMulMem,
    ioOfTrace_c0AddSubCt _ _ _ hx hy, ioOfTrace_c0AddSubCt _ _ _ hm hm1,
    List.nil_append, List.append_nil]

private theorem ioOfTrace_c1MaddCore (cmd : BitVec 32) (y x m0 : List (BitVec 32))
    (hy : y.length = 8) (hx : x.length = 8) (hcmd : isC2TblCmd cmd) (hm0 : m0.length = 8) :
    ioOfTrace (c1MaddCoreTr cmd y x m0) =
      ioOfTrace (feAddFifoTr ⟨0, by decide⟩ ⟨1, by decide⟩ y x) ++
      ioOfTrace (feAddFifoTr ⟨0, by decide⟩ ⟨1, by decide⟩
        (feMulWords (c1AddSubCtOut cmd.msb y x) (c1TblWords cmd)) m0) := by
  have hu := c1AddSubCtOut_length cmd.msb y x hy hx
  have hm := (feMulWords_spec _ _ hu (c1TblWords_length cmd hcmd)).1
  simp only [c1MaddCoreTr, ioOfTrace_append, ioOfTrace_pureOffs, ioOfTrace_feMulMem,
    ioOfTrace_c1AddSubCt _ _ _ hy hx, ioOfTrace_c1AddSubCt _ _ _ hm hm0,
    List.nil_append, List.append_nil]

private theorem ed3CombIter_c0_match {S : FifoId → List (Option (BitVec 32))} (r : Nat)
    (x0 : List (BitVec 32)) (i0 : C0IterInputs) (i1 : C1IterInputs) (i2 : C2IterInputs)
    (hv0 : i0.Valid) (hv1 : i1.Valid) (hv2 : i2.Valid) (sl : CombIterSlices S r i0 i1 i2)
    (hx0Eq : i2.x0 = x0) (haA : feMulWords x0 x0 = i1.aA)
    (hh' : pfAdd8 i1.aA i0.bB = i1.h') (ht1 : feMulWords (pfSub8 i1.h' i0.sC2) i1.h' = i2.t1)
    (hx1 : feMulWords (pfSub8 i1.h' i0.sC2) i0.f' = i1.x1)
    (hm0H : feMulWords (c0AddSubCtOut i0.cmdHi.msb i1.x1 i0.y1) (c0TblWords i0.cmdHi) = i1.m0H)
    (heH : c0AddSubCtOut i0.cmdHi.msb i1.m0H i0.m1H = i2.eH)
    (hx2 : feMulWords i2.eH i0.fH = i1.x2)
    (hm0L : feMulWords (c0AddSubCtOut i0.cmdLo.msb i1.x2 i0.y2) (c0TblWords i0.cmdLo) = i1.m0L) :
    SkelMatchList S (ioOfTrace (c0LoopIterTrace x0 i0))
      ((ed3RepSk 0).map (shiftSkelOp (scaleVec4 r ed3DeltaF))) := by
  rcases hv0 with ⟨hbB, hsC2, hf', hch, hcl, hy1, hm1H, hfH, hy2, hm1L, hfL⟩
  rcases hv1 with ⟨haAL, hh'L, _, hx1L, hm0HL, _, hx2L, hm0LL, _⟩
  rcases hv2 with ⟨hx0L, _, _, _, _, ht1L, _, _, heHL⟩
  have hx0 : x0.length = 8 := hx0Eq ▸ hx0L
  dsimp only [c0LoopIterTrace, c0MaddCoreOut]
  rw [haA, hh', ht1, hx1, hm0H, heH, hx2]
  simp only [ioOfTrace_append, ioOfTrace_cons, ioOfTrace_nil, isCommOp,
    Bool.false_eq_true, ↓reduceIte, List.append_nil,
    ioOfTrace_c0LoopW0 _ hx0, ioOfTrace_waitEv, ioOfTrace_feSubSFifo _ hsC2,
    ioOfTrace_c0LoopW1W2 _ _ _ _ _ hh'L ht1L hf', ioOfTrace_c0LoopW4 _ _ hfH heHL,
    ioOfTrace_c0MaddLoTail _ hfL, ioOfTrace_c0MaddCore _ _ _ _ hx1L hy1 hch hm1H,
    ioOfTrace_c0MaddCore _ _ _ _ hx2L hy2 hcl hm1L,
    ed3RepSk, List.map_append, shift_skPushN, shift_skPopN, shift_skExch8,
    skWaitEv, List.map_cons, List.map_nil, shiftSkelOp]
  rw [hm0H, hm0L]
  simp only [List.append_assoc]
  refine skelMatchList_append (skelMatch_pushN (hx0Eq ▸ sl.s2_x0) (rot7f_length _ hx0))
    (skelMatchList_append (skelMatch_exch8 sl.s1_aA sl.s0_bB haAL hbB)
    (skelMatchList_append (skelMatchList_cons rfl (skelMatchList_cons rfl (skelMatchList_nil S)))
    (skelMatchList_append (skelMatch_popN sl.s2_sC2 (rot7f_length _ hsC2))
    (skelMatchList_append (skelMatch_pushN sl.s1_h' hh'L)
    (skelMatchList_append (skelMatch_pushN sl.s2_t1 ht1L)
    (skelMatchList_append (skelMatch_popN sl.s0_f' hf')
    (skelMatchList_append (skelMatchList_cons ⟨rfl, sl.s0_cmd0⟩
      (skelMatchList_cons ⟨rfl, sl.s0_cmd1⟩ (skelMatchList_nil S)))
    (skelMatchList_append (skelMatch_exch8 sl.s1_x1 sl.s0_y1 hx1L hy1)
    (skelMatchList_append (skelMatch_exch8 sl.s1_m0H sl.s0_m1H hm0HL hm1H)
    (skelMatchList_append (skelMatchList_cons rfl (skelMatchList_cons rfl (skelMatchList_nil S)))
    (skelMatchList_append (skelMatch_popN sl.s2_fH hfH)
    (skelMatchList_append (skelMatch_pushN sl.s2_eH heHL)
    (skelMatchList_append (skelMatchList_cons rfl (skelMatchList_nil S))
    (skelMatchList_append (skelMatch_exch8 sl.s1_x2 sl.s0_y2 hx2L hy2)
    (skelMatchList_append (skelMatch_exch8 sl.s1_m0L sl.s0_m1L hm0LL hm1L)
    (skelMatchList_append (skelMatchList_cons rfl (skelMatchList_cons rfl (skelMatchList_nil S)))
    (skelMatchList_append (skelMatch_popN sl.s2_fL hfL)
      (skelMatchList_cons rfl (skelMatchList_nil S)))))))))))))))))))

private theorem ed3CombIter_c1_match {S : FifoId → List (Option (BitVec 32))} (b j r : Nat)
    (y0 : List (BitVec 32)) (i0 : C0IterInputs) (i1 : C1IterInputs) (i2 : C2IterInputs)
    (hv0 : i0.Valid) (hv1 : i1.Valid) (hv2 : i2.Valid) (sl : CombIterSlices S r i0 i1 i2)
    (hy0Eq : i2.y0 = y0) (hbB : feMulWords y0 y0 = i0.bB)
    (hg' : pfSub8 i1.aA i0.bB = i2.g') (hy1 : feMulWords i2.g' i1.h' = i0.y1)
    (hch : combCmdWord ⟨1, by decide⟩ b j = i0.cmdHi)
    (hcl : combCmdWord ⟨0, by decide⟩ b j = i0.cmdLo)
    (hz1 : feMulWords i1.f' i2.g' = i2.z1)
    (hm1H : feMulWords (c1AddSubCtOut i0.cmdHi.msb i0.y1 i1.x1) (c1TblWords i0.cmdHi) = i0.m1H)
    (hhH : c1AddSubCtOut i0.cmdHi.msb i0.m1H i1.m0H = i2.hH)
    (hy2 : feMulWords i1.gH i2.hH = i0.y2)
    (hm1L : feMulWords (c1AddSubCtOut i0.cmdLo.msb i0.y2 i1.x2) (c1TblWords i0.cmdLo) = i0.m1L) :
    SkelMatchList S (ioOfTrace (c1LoopIterTrace b j y0 i1))
      ((ed3RepSk 1).map (shiftSkelOp (scaleVec4 r ed3DeltaF))) := by
  rcases hv0 with ⟨hbBL, _, _, hchV, hclV, hy1L, hm1HL, _, hy2L, hm1LL, _⟩
  rcases hv1 with ⟨haAL, hh'L, hf'L, hx1L, hm0HL, hgHL, hx2L, hm0LL, hgLL⟩
  rcases hv2 with ⟨_, hy0L, hg'L, _, _, _, hz1L, hhHL, _⟩
  have hy0 : y0.length = 8 := hy0Eq ▸ hy0L
  dsimp only [c1LoopIterTrace, c1MaddCoreOut]
  rw [hbB, hg', hy1, hch, hcl, hz1, hm1H, hhH, hy2]
  simp only [ioOfTrace_append, ioOfTrace_cons, ioOfTrace_nil, isCommOp,
    Bool.false_eq_true, ↓reduceIte, List.append_nil,
    ioOfTrace_c1LoopW0 _ hy0, ioOfTrace_c1LoopW1 _ _ _ _ hh'L hg'L,
    ioOfTrace_c1LoopW2 _ _ _ _ hf'L hz1L, ioOfTrace_c1LoopW4 _ _ hgHL hhHL,
    ioOfTrace_c1MaddLoTail _ hgLL, ioOfTrace_c1MaddCore _ _ _ _ hy1L hx1L hchV hm0HL,
    ioOfTrace_c1MaddCore _ _ _ _ hy2L hx2L hclV hm0LL,
    ed3RepSk, List.map_append, shift_skPushN, shift_skPopN, shift_skExch8,
    skWaitEv, List.map_cons, List.map_nil, shiftSkelOp]
  rw [ioOfTrace_feSubBaFifo _ _ _ _ hbBL haAL, ← ioOfTrace_feAddFifo _ _ _ _ hbBL haAL,
    hm1H, hm1L]
  simp only [List.append_assoc]
  refine skelMatchList_append (skelMatch_pushN (hy0Eq ▸ sl.s3_y0) (rot7f_length _ hy0))
    (skelMatchList_append (skelMatch_exch8 sl.s0_bB sl.s1_aA hbBL haAL)
    (skelMatchList_append (skelMatch_popN sl.s1_h' hh'L)
    (skelMatchList_append (skelMatch_pushN sl.s3_g' (rot7f_length _ hg'L))
    (skelMatchList_append (skelMatchList_cons ⟨rfl, sl.s1_cmd0⟩
      (skelMatchList_cons ⟨rfl, sl.s1_cmd1⟩ (skelMatchList_nil S)))
    (skelMatchList_append (skelMatchList_cons rfl (skelMatchList_cons rfl (skelMatchList_nil S)))
    (skelMatchList_append (skelMatch_popN sl.s3_f' hf'L)
    (skelMatchList_append (skelMatchList_cons ⟨rfl, sl.s0_cmd0⟩
      (skelMatchList_cons ⟨rfl, sl.s0_cmd1⟩ (skelMatchList_nil S)))
    (skelMatchList_append (skelMatch_pushN sl.s3_z1 (rot7f_length _ hz1L))
    (skelMatchList_append (skelMatchList_cons rfl (skelMatchList_nil S))
    (skelMatchList_append (skelMatch_exch8 sl.s0_y1 sl.s1_x1 hy1L hx1L)
    (skelMatchList_append (skelMatch_exch8 sl.s0_m1H sl.s1_m0H hm1HL hm0HL)
    (skelMatchList_append (skelMatchList_cons rfl (skelMatchList_cons rfl (skelMatchList_nil S)))
    (skelMatchList_append (skelMatch_popN sl.s3_gH hgHL)
    (skelMatchList_append (skelMatch_pushN sl.s3_hH hhHL)
    (skelMatchList_append (skelMatchList_cons rfl (skelMatchList_nil S))
    (skelMatchList_append (skelMatch_exch8 sl.s0_y2 sl.s1_x2 hy2L hx2L)
    (skelMatchList_append (skelMatch_exch8 sl.s0_m1L sl.s1_m0L hm1LL hm0LL)
    (skelMatchList_append (skelMatchList_cons rfl (skelMatchList_cons rfl (skelMatchList_nil S)))
    (skelMatchList_append (skelMatch_popN sl.s3_gL hgLL)
      (skelMatchList_cons rfl (skelMatchList_nil S)))))))))))))))))))))

private theorem ed3CombIter_c2_match {S : FifoId → List (Option (BitVec 32))} (r : Nat)
    (z0 z3 : List (BitVec 32)) (i0 : C0IterInputs) (i1 : C1IterInputs) (i2 : C2IterInputs)
    (hv0 : i0.Valid) (hv1 : i1.Valid) (hv2 : i2.Valid) (sl : CombIterSlices S r i0 i1 i2)
    (hf'Eq : i1.f' = i0.f') (hchEq : i2.cmdHi = i0.cmdHi) (hclEq : i2.cmdLo = i0.cmdLo)
    (hC2Step : c2IterStep z0 i2 =
      { s := i0.sC2, f' := i0.f', fH := i0.fH, gH := i1.gH,
        fL := i0.fL, gL := i1.gL, zNext := z3 }) :
    SkelMatchList S (ioOfTrace (c2LoopIterTrace z0 i2))
      ((ed3RepSk 2).map (shiftSkelOp (scaleVec4 r ed3DeltaF))) := by
  rcases hv0 with ⟨_, hsC2, hf', _, _, _, _, hfH, _, _, hfL⟩
  rcases hv1 with ⟨_, _, _, _, _, hgH, _, _, hgL⟩
  rcases hv2 with ⟨hx0, hy0, hg', _, _, ht1, hz1, hhH, heH⟩
  dsimp only [c2LoopIterTrace]
  rw [hC2Step]
  simp only [c2LoopW0W2Trace, c2LoopW3W6Trace, c2MaddLoTrace,
    ioOfTrace_append, ioOfTrace_cons, ioOfTrace_nil, isCommOp, Bool.false_eq_true, ↓reduceIte,
    List.nil_append, List.append_nil, ioOfTrace_pureOffs, ioOfTrace_feSqr, ioOfTrace_c2TblA2,
    ioOfTrace_feMulMem, ioOfTrace_feDblMem, ioOfTrace_waitEv,
    ioOfTrace_fifoPush7fC _ _ _ hsC2, ioOfTrace_feMulFifo 2 _ ht1,
    ioOfTrace_feDblFifo _ hz1, ioOfTrace_fifoPopC _ _ _ hhH, ioOfTrace_feMulFifo 2 _ heH,
    ed3RepSk, List.map_append, shift_skPushN, shift_skPopN, skWaitEv,
    shift_skMaddFg, shift_skW0Add, shift_skW1W2, List.map_cons, List.map_nil, shiftSkelOp]
  simp only [List.append_assoc]
  refine skelMatchList_append (skelMatch_w0Add sl.s2_x0 sl.s3_y0 hx0 hy0)
    (skelMatchList_append (skelMatch_pushN sl.s2_sC2 (rot7f_length _ hsC2))
    (skelMatchList_append (skelMatchList_cons rfl (skelMatchList_nil S))
    (skelMatchList_append (skelMatch_w1W2 sl.s3_g' sl.s0_f' (hf'Eq ▸ sl.s3_f') hg' hf')
    (skelMatchList_append (skelMatchList_cons ⟨rfl, hchEq ▸ sl.s1_cmd0⟩
      (skelMatchList_cons ⟨rfl, hclEq ▸ sl.s1_cmd1⟩
      (skelMatchList_cons rfl (skelMatchList_nil S))))
    (skelMatchList_append (skelMatch_popN sl.s2_t1 ht1)
    (skelMatchList_append (skelMatchList_cons rfl (skelMatchList_cons rfl (skelMatchList_nil S)))
    (skelMatchList_append (skelMatch_popN sl.s3_z1 (rot7f_length _ hz1))
    (skelMatchList_append (skelMatch_maddFg sl.s2_fH sl.s3_gH hfH hgH)
    (skelMatchList_append (skelMatchList_cons rfl (skelMatchList_cons rfl (skelMatchList_nil S)))
    (skelMatchList_append (skelMatch_popN sl.s3_hH hhH)
    (skelMatchList_append (skelMatchList_cons rfl (skelMatchList_cons rfl (skelMatchList_nil S)))
    (skelMatchList_append (skelMatch_popN sl.s2_eH heH)
    (skelMatchList_append (skelMatch_maddFg sl.s2_fL sl.s3_gL hfL hgL)
    (skelMatchList_append (skelMatchList_cons rfl (skelMatchList_cons rfl (skelMatchList_nil S)))
      (skelMatchList_cons rfl (skelMatchList_cons rfl (skelMatchList_nil S)))))))))))))))))

private theorem ed3CombIterStep_elim
    {P : C0IterInputs × C1IterInputs × C2IterInputs ×
      (List (BitVec 32) × List (BitVec 32) × List (BitVec 32)) → Prop}
    (b j : Nat) (x0 y0 z0 : List (BitVec 32))
    (h : ∀ (aA bB s0 sC2 h' g' e' t1 z2 f' x1 y1 z1 : List (BitVec 32))
           (cmdHi cmdLo : BitVec 32)
           (dH cH fH gH u0H u1H m0H m1H eH hH x2 y2 z2h t2 dL : List (BitVec 32))
           (x3 y3 z3 m0L m1L eL hL fL gL : List (BitVec 32)),
      feMulWords x0 x0 = aA → feMulWords y0 y0 = bB → pfAdd8Words x0 y0 = s0 →
      feMulWords s0 s0 = sC2 → pfAdd8 aA bB = h' → pfSub8 aA bB = g' →
      pfSub8 h' sC2 = e' → feMulWords e' h' = t1 → feMulWords z0 z0 = z2 →
      pfDblAdd8Words z2 g' = f' → feMulWords e' f' = x1 → feMulWords g' h' = y1 →
      feMulWords f' g' = z1 → combCmdWord ⟨1, by decide⟩ b j = cmdHi →
      combCmdWord ⟨0, by decide⟩ b j = cmdLo → feDbl8Words z1 = dH →
      feMulWords t1 (c2TblWords cmdHi) = cH →
      (if cmdHi.msb then pfAdd8Words dH cH else pfSub8Words dH cH) = fH →
      (if cmdHi.msb then pfSub8Words dH cH else pfAdd8Words dH cH) = gH →
      c0AddSubCtOut cmdHi.msb x1 y1 = u0H → c1AddSubCtOut cmdHi.msb y1 x1 = u1H →
      feMulWords u0H (c0TblWords cmdHi) = m0H → feMulWords u1H (c1TblWords cmdHi) = m1H →
      c0AddSubCtOut cmdHi.msb m0H m1H = eH → c1AddSubCtOut cmdHi.msb m1H m0H = hH →
      feMulWords eH fH = x2 → feMulWords gH hH = y2 →
      feMulWords (pfSub8Words dH cH) (pfAdd8Words dH cH) = z2h →
      feMulWords eH hH = t2 → feDbl8Words z2h = dL →
      ed3MaddStep cmdLo x2 y2 dL t2 = (x3, y3, z3, m0L, m1L, eL, hL, fL, gL) →
      P (⟨bB, sC2, f', cmdHi, cmdLo, y1, m1H, fH, y2, m1L, fL⟩,
         ⟨aA, h', f', x1, m0H, gH, x2, m0L, gL⟩,
         ⟨x0, y0, g', cmdHi, cmdLo, t1, z1, hH, eH⟩,
         (x3, y3, z3))) :
    P (ed3CombIterStep b j x0 y0 z0) := by
  unfold ed3CombIterStep
  extract_lets aA bB s0 sC2 h' g' e' t1 z2 f' x1 y1 z1 cmdHi cmdLo dH cH fH gH u0H u1H m0H m1H eH
    hH x2 y2 z2h t2 dL
  rcases hMl : ed3MaddStep cmdLo x2 y2 dL t2 with ⟨x3, y3, z3, m0L, m1L, eL, hL, fL, gL⟩
  exact h aA bB s0 sC2 h' g' e' t1 z2 f' x1 y1 z1 cmdHi cmdLo dH cH fH gH u0H u1H m0H m1H eH hH
    x2 y2 z2h t2 dL x3 y3 z3 m0L m1L eL hL fL gL
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hMl

private theorem ed3CombIterStep_match {S : FifoId → List (Option (BitVec 32))}
    (b j r : Nat) (x0 y0 z0 : List (BitVec 32))
    (hx0 : x0.length = 8) (hy0 : y0.length = 8) (hz0 : z0.length = 8)
    (hSl : ∀ f : FifoId,
      let step := ed3CombIterStep b j x0 y0 z0
      let base := match f.val with | 0 => 34 | 1 => 32 | 2 => 24 | _ => 25
      let dF := scaleVec4 r ed3DeltaF
      ∀ i (hi : i < (ed3CombStreamStep step.1 step.2.1 step.2.2.1 f).length),
        (S f)[base + dF.get f + i]? =
          some ((ed3CombStreamStep step.1 step.2.1 step.2.2.1 f)[i]'hi)) :
    let step := ed3CombIterStep b j x0 y0 z0
    let dF := scaleVec4 r ed3DeltaF
    step.1.Valid ∧ step.2.1.Valid ∧ step.2.2.1.Valid ∧
    step.2.2.2.1.length = 8 ∧ step.2.2.2.2.1.length = 8 ∧ step.2.2.2.2.2.length = 8 ∧
    c0IterNextX x0 step.1 = step.2.2.2.1 ∧
    c1IterNextY b j y0 step.2.1 = step.2.2.2.2.1 ∧
    (c2IterStep z0 step.2.2.1).zNext = step.2.2.2.2.2 ∧
    SkelMatchList S (ioOfTrace (c0LoopIterTrace x0 step.1))
      ((ed3RepSk 0).map (shiftSkelOp dF)) ∧
    SkelMatchList S (ioOfTrace (c1LoopIterTrace b j y0 step.2.1))
      ((ed3RepSk 1).map (shiftSkelOp dF)) ∧
    SkelMatchList S (ioOfTrace (c2LoopIterTrace z0 step.2.2.1))
      ((ed3RepSk 2).map (shiftSkelOp dF)) := by
  revert hSl
  refine ed3CombIterStep_elim (P := fun step =>
      let dF := scaleVec4 r ed3DeltaF
      (∀ f : FifoId,
        let base := match f.val with | 0 => 34 | 1 => 32 | 2 => 24 | _ => 25
        ∀ i (hi : i < (ed3CombStreamStep step.1 step.2.1 step.2.2.1 f).length),
          (S f)[base + dF.get f + i]? =
            some ((ed3CombStreamStep step.1 step.2.1 step.2.2.1 f)[i]'hi)) →
      step.1.Valid ∧ step.2.1.Valid ∧ step.2.2.1.Valid ∧
      step.2.2.2.1.length = 8 ∧ step.2.2.2.2.1.length = 8 ∧ step.2.2.2.2.2.length = 8 ∧
      c0IterNextX x0 step.1 = step.2.2.2.1 ∧
      c1IterNextY b j y0 step.2.1 = step.2.2.2.2.1 ∧
      (c2IterStep z0 step.2.2.1).zNext = step.2.2.2.2.2 ∧
      SkelMatchList S (ioOfTrace (c0LoopIterTrace x0 step.1))
        ((ed3RepSk 0).map (shiftSkelOp dF)) ∧
      SkelMatchList S (ioOfTrace (c1LoopIterTrace b j y0 step.2.1))
        ((ed3RepSk 1).map (shiftSkelOp dF)) ∧
      SkelMatchList S (ioOfTrace (c2LoopIterTrace z0 step.2.2.1))
        ((ed3RepSk 2).map (shiftSkelOp dF))) b j x0 y0 z0
    fun aA bB s0 sC2 h' g' e' t1 z2 f' x1 y1 z1 cmdHi cmdLo
      dH cH fH gH u0H u1H m0H m1H eH hH x2 y2 z2h t2 dL x3 y3 z3 m0L m1L eL hL fL gL
      haADef hbBDef hs0Def hsC2Def hh'Def hg'Def he'Def ht1Def hz2Def hf'Def hx1Def hy1Def hz1Def
      hchDef hclDef hdHDef hcHDef hfHDef hgHDef hu0HDef hu1HDef hm0HDef hm1HDef heHDef hhHDef
      hx2Def hy2Def hz2hDef ht2Def hdLDef hMlEq hSl => ?_
  have hch : isC2TblCmd cmdHi := hchDef ▸ combCmdWord_isC2TblCmd ⟨1, by decide⟩ b j
  have hcl : isC2TblCmd cmdLo := hclDef ▸ combCmdWord_isC2TblCmd ⟨0, by decide⟩ b j
  have haA : aA.length = 8 := haADef ▸ (feMulWords_spec x0 x0 hx0 hx0).1
  have hbB : bB.length = 8 := hbBDef ▸ (feMulWords_spec y0 y0 hy0 hy0).1
  have hs0 : s0.length = 8 := hs0Def ▸ (pfAdd8Words_spec x0 y0 hx0 hy0).1
  have hsC2 : sC2.length = 8 := hsC2Def ▸ (feMulWords_spec s0 s0 hs0 hs0).1
  have hh' : h'.length = 8 := hh'Def ▸ (pfAdd8_mod haA hbB).1
  have hg' : g'.length = 8 := hg'Def ▸ (pfSub8_mod haA hbB).1
  have he' : e'.length = 8 := he'Def ▸ (pfSub8_mod hh' hsC2).1
  have ht1 : t1.length = 8 := ht1Def ▸ (feMulWords_spec e' h' he' hh').1
  have hz2 : z2.length = 8 := hz2Def ▸ (feMulWords_spec z0 z0 hz0 hz0).1
  have hf' : f'.length = 8 := hf'Def ▸ (pfDblAdd8Words_spec z2 g' hz2 hg').1
  have hx1 : x1.length = 8 := hx1Def ▸ (feMulWords_spec e' f' he' hf').1
  have hy1 : y1.length = 8 := hy1Def ▸ (feMulWords_spec g' h' hg' hh').1
  have hz1 : z1.length = 8 := hz1Def ▸ (feMulWords_spec f' g' hf' hg').1
  have hdH : dH.length = 8 := hdHDef ▸ (feDbl8Words_spec z1 hz1).1
  have hcH : cH.length = 8 := hcHDef ▸ (feMulWords_spec t1 _ ht1 (c2TblWords_length _ hch)).1
  have hfH : fH.length = 8 := by
    rw [← hfHDef]; split
    · exact (pfAdd8Words_spec _ _ hdH hcH).1
    · exact (pfSub8Words_spec _ _ hdH hcH).1
  have hgH : gH.length = 8 := by
    rw [← hgHDef]; split
    · exact (pfSub8Words_spec _ _ hdH hcH).1
    · exact (pfAdd8Words_spec _ _ hdH hcH).1
  have hu0H : u0H.length = 8 := hu0HDef ▸ c0AddSubCtOut_length cmdHi.msb x1 y1 hx1 hy1
  have hu1H : u1H.length = 8 := hu1HDef ▸ c1AddSubCtOut_length cmdHi.msb y1 x1 hy1 hx1
  have hm0H : m0H.length = 8 := hm0HDef ▸ (feMulWords_spec u0H _ hu0H (c0TblWords_length _ hch)).1
  have hm1H : m1H.length = 8 := hm1HDef ▸ (feMulWords_spec u1H _ hu1H (c1TblWords_length _ hch)).1
  have heH : eH.length = 8 := heHDef ▸ c0AddSubCtOut_length cmdHi.msb m0H m1H hm0H hm1H
  have hhH : hH.length = 8 := hhHDef ▸ c1AddSubCtOut_length cmdHi.msb m1H m0H hm1H hm0H
  have hx2 : x2.length = 8 := hx2Def ▸ (feMulWords_spec eH fH heH hfH).1
  have hy2 : y2.length = 8 := hy2Def ▸ (feMulWords_spec gH hH hgH hhH).1
  have hz2h : z2h.length = 8 := hz2hDef ▸ (feMulWords_spec _ _ (pfSub8Words_spec _ _ hdH hcH).1
    (pfAdd8Words_spec _ _ hdH hcH).1).1
  have ht2 : t2.length = 8 := ht2Def ▸ (feMulWords_spec eH hH heH hhH).1
  have hdL : dL.length = 8 := hdLDef ▸ (feDbl8Words_spec z2h hz2h).1
  have hMlL := ed3MaddStep_lengths cmdLo x2 y2 dL t2 hcl hx2 hy2 hdL ht2
  rw [hMlEq] at hMlL
  rcases hMlL with ⟨hx3, hy3, hz3, hm0L, hm1L, _, _, hfL, hgL⟩
  have hMlUnf : x3 = feMulWords fL eL ∧ y3 = feMulWords gL hL ∧
      m0L = feMulWords (c0AddSubCtOut cmdLo.msb x2 y2) (c0TblWords cmdLo) ∧
      m1L = feMulWords (c1AddSubCtOut cmdLo.msb y2 x2) (c1TblWords cmdLo) ∧
      eL = c0AddSubCtOut cmdLo.msb m0L m1L ∧ hL = c1AddSubCtOut cmdLo.msb m1L m0L ∧
      (z3, fL, gL) = c2MaddLoStep dL t2 cmdLo := by
    dsimp only [ed3MaddStep] at hMlEq
    rcases hC2M : c2MaddLoStep dL t2 cmdLo with ⟨z3', fL', gL'⟩
    rw [hC2M] at hMlEq
    injection hMlEq with e1 e2
    injection e2 with e2 e3; injection e3 with e3 e4; injection e4 with e4 e5
    injection e5 with e5 e6; injection e6 with e6 e7; injection e7 with e7 e8
    injection e8 with e8 e9
    subst e1; subst e2; subst e3; subst e4; subst e5; subst e6; subst e7; subst e8; subst e9
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  let i0 : C0IterInputs := ⟨bB, sC2, f', cmdHi, cmdLo, y1, m1H, fH, y2, m1L, fL⟩
  let i1 : C1IterInputs := ⟨aA, h', f', x1, m0H, gH, x2, m0L, gL⟩
  let i2 : C2IterInputs := ⟨x0, y0, g', cmdHi, cmdLo, t1, z1, hH, eH⟩
  have hv0 : i0.Valid := ⟨hbB, hsC2, hf', hch, hcl, hy1, hm1H, hfH, hy2, hm1L, hfL⟩
  have hv1 : i1.Valid := ⟨haA, hh', hf', hx1, hm0H, hgH, hx2, hm0L, hgL⟩
  have hv2 : i2.Valid := ⟨hx0, hy0, hg', hch, hcl, ht1, hz1, hhH, heH⟩
  have sl : CombIterSlices S r i0 i1 i2 := combIterSlices_mk r i0 i1 i2 hv0 hv1 hv2 hSl
  have hC0Next : c0IterNextX x0 i0 = x3 := by
    dsimp only [c0IterNextX, c0MaddCoreOut, i0]
    rw [haADef, hh'Def, he'Def, hx1Def, hu0HDef, hm0HDef, heHDef, hx2Def, ← hMlUnf.2.2.1,
      ← hMlUnf.2.2.2.2.1, ← hMlUnf.1]
  have hC1Next : c1IterNextY b j y0 i1 = y3 := by
    dsimp only [c1IterNextY, c1MaddCoreOut, i1]
    rw [hbBDef, hg'Def, hy1Def, hchDef, hclDef, hu1HDef, hm1HDef, hhHDef, hy2Def,
      ← hMlUnf.2.2.2.1, ← hMlUnf.2.2.2.2.2.1, ← hMlUnf.2.1]
  have hC2Step : c2IterStep z0 i2 =
      { s := i0.sC2, f' := i0.f', fH := i0.fH, gH := i1.gH,
        fL := i0.fL, gL := i1.gL, zNext := z3 } := by
    dsimp only [c2IterStep, i0, i1, i2]
    rw [hs0Def, hsC2Def, hz2Def, hf'Def, hcHDef, hdHDef, hfHDef, hgHDef, hz2hDef, ht2Def, hdLDef,
      ← hMlUnf.2.2.2.2.2.2]
  refine ⟨hv0, hv1, hv2, hx3, hy3, hz3, hC0Next, hC1Next, congrArg C2IterOutputs.zNext hC2Step,
    ed3CombIter_c0_match r x0 i0 i1 i2 hv0 hv1 hv2 sl rfl haADef hh'Def (he'Def.symm ▸ ht1Def)
      (he'Def.symm ▸ hx1Def) (hu0HDef.symm ▸ hm0HDef) heHDef hx2Def hMlUnf.2.2.1.symm,
    ed3CombIter_c1_match b j r y0 i0 i1 i2 hv0 hv1 hv2 sl rfl hbBDef hg'Def hy1Def hchDef hclDef
      hz1Def (hu1HDef.symm ▸ hm1HDef) hhHDef hy2Def hMlUnf.2.2.2.1.symm,
    ed3CombIter_c2_match r z0 z3 i0 i1 i2 hv0 hv1 hv2 sl rfl rfl rfl hC2Step⟩

private theorem ed3CombRun_match {S : FifoId → List (Option (BitVec 32))} (b : Nat) :
    ∀ (n r : Nat) (x0 y0 z0 : List (BitVec 32)),
      x0.length = 8 → y0.length = 8 → z0.length = 8 →
      (∀ f : FifoId,
        let cr := ed3CombRun b n x0 y0 z0
        let base := match f.val with | 0 => 34 | 1 => 32 | 2 => 24 | _ => 25
        let dF := scaleVec4 r ed3DeltaF
        ∀ i (hi : i < (ed3CombStreams cr.1 cr.2.1 cr.2.2.1 f).length),
          (S f)[base + dF.get f + i]? = some ((ed3CombStreams cr.1 cr.2.1 cr.2.2.1 f)[i]'hi)) →
      let cr := ed3CombRun b n x0 y0 z0
      (c0LoopRun x0 cr.1).2 = cr.2.2.2.1 ∧
      (c1LoopRun b y0 cr.2.1).2 = cr.2.2.2.2.1 ∧
      (c2LoopRun z0 cr.2.2.1).2 = cr.2.2.2.2.2 ∧
      SkelMatchList S (ioOfTrace (c0LoopRun x0 cr.1).1)
        (repeatShiftOpsAux ed3DeltaF (ed3RepSk 0) n r) ∧
      SkelMatchList S (ioOfTrace (c1LoopRun b y0 cr.2.1).1)
        (repeatShiftOpsAux ed3DeltaF (ed3RepSk 1) n r) ∧
      SkelMatchList S (ioOfTrace (c2LoopRun z0 cr.2.2.1).1)
        (repeatShiftOpsAux ed3DeltaF (ed3RepSk 2) n r)
  | 0, _, _, _, _, _, _, _, _ =>
    ⟨rfl, rfl, rfl, skelMatchList_nil S, skelMatchList_nil S, skelMatchList_nil S⟩
  | n + 1, r, x0, y0, z0, hx0, hy0, hz0, hSl => by
    dsimp only [ed3CombRun] at hSl ⊢
    rcases hStepEq : ed3CombIterStep b n x0 y0 z0 with ⟨i0, i1, i2, x', y', z'⟩
    rcases hRunEq : ed3CombRun b n x' y' z' with ⟨r0, r1, r2, xf, yf, zf⟩
    rw [hStepEq, hRunEq] at hSl
    have hM := ed3CombIterStep_match (S := S) b n r x0 y0 z0 hx0 hy0 hz0 (fun f i hi => by
      have hi' : i < (ed3CombStreamStep i0 i1 i2 f).length := by
        simpa only [hStepEq] using hi
      have h := hSl f i (by dsimp only [ed3CombStreams]; rw [List.length_append]; omega)
      dsimp only [ed3CombStreams] at h
      rw [List.getElem_append_left hi'] at h
      simpa only [hStepEq] using h)
    rw [hStepEq] at hM
    rcases hM with ⟨hv0, hv1, hv2, hx', hy', hz', hNext0, hNext1, hNext2, hM0, hM1, hM2⟩
    have hStepLen := ed3CombStreamStep_length i0 i1 i2 hv0 hv1 hv2
    have hRec := ed3CombRun_match b n (r + 1) x' y' z' hx' hy' hz'
      (fun f i hi => by
        have hi' : i < (ed3CombStreams r0 r1 r2 f).length := by
          simpa only [hRunEq] using hi
        have h := hSl f ((ed3CombStreamStep i0 i1 i2 f).length + i) (by
          dsimp only [ed3CombStreams]; rw [List.length_append]; omega)
        dsimp only [ed3CombStreams] at h
        simp only [List.getElem_append_right (Nat.le_add_right _ _),
          Nat.add_sub_cancel_left] at h
        have hIdx : (match f.val with | 0 => 34 | 1 => 32 | 2 => 24 | _ => 25) +
            (scaleVec4 (r + 1) ed3DeltaF).get f + i =
            (match f.val with | 0 => 34 | 1 => 32 | 2 => 24 | _ => 25) +
            (scaleVec4 r ed3DeltaF).get f +
            ((ed3CombStreamStep i0 i1 i2 f).length + i) := by
          rw [scaleVec4_get, scaleVec4_get, hStepLen f, Nat.add_mul, Nat.one_mul]; omega
        rw [hIdx]
        simpa only [hRunEq] using h)
    rw [hRunEq] at hRec
    have hLen1 : r1.length = n := by
      have hv := (ed3CombRun_valid b n x' y' z' hx' hy' hz').2.1
      rw [hRunEq] at hv
      exact hv
    dsimp only [c0LoopRun, c1LoopRun, c2LoopRun, repeatShiftOpsAux]
    rw [hLen1, hNext0, hNext1, hNext2]
    simp only [ioOfTrace_append]
    exact ⟨hRec.1, hRec.2.1, hRec.2.2.1,
      skelMatchList_append hM0 hRec.2.2.2.1,
      skelMatchList_append hM1 hRec.2.2.2.2.1,
      skelMatchList_append hM2 hRec.2.2.2.2.2⟩

private theorem ed3SgRun_c0_c1 :
    ∀ (k : Nat) (m : BitVec 32) (d e f g : List (BitVec 32)),
      let sg := ed3SgRun (k + 1) m d e f g
      (c0SgLoopRun d e sg.1).2 = sg.2.2.1 ∧
      (c1SgLoopRun f g sg.1).2 = (sg.2.2.2, sg.2.1)
  | 0, m, d, e, f, g => by
    dsimp only [ed3SgRun, c0SgLoopRun, c1SgLoopRun]
    generalize divstepsN_bv32 2 m (f.getD 0 0#32) (g.getD 0 0#32) = d2
    rcases d2 with ⟨_, u, v, q, r⟩
    exact ⟨rfl, rfl⟩
  | k + 1, m, d, e, f, g => by
    dsimp only [ed3SgRun]
    generalize divstepsN_bv32 3 m (f.getD 0 0#32) (g.getD 0 0#32) = d3
    rcases d3 with ⟨m', u, v, q, r⟩
    have hRec := ed3SgRun_c0_c1 k m' (sgUpdateDeBv u v d e) (sgUpdateDeBv q r d e)
      (sgUpdateFg u v f g) (sgUpdateFg q r f g)
    dsimp only at hRec
    have hNe : (ed3SgRun (k + 1) m' (sgUpdateDeBv u v d e) (sgUpdateDeBv q r d e)
        (sgUpdateFg u v f g) (sgUpdateFg q r f g)).1 ≠ [] := by
      have hL := (ed3SgRun_lengths (k + 1) (Nat.succ_pos _) m' (sgUpdateDeBv u v d e)
        (sgUpdateDeBv q r d e) (sgUpdateFg u v f g) (sgUpdateFg q r f g)).1
      intro h; rw [h] at hL; simp at hL
    cases hMs : (ed3SgRun (k + 1) m' (sgUpdateDeBv u v d e) (sgUpdateDeBv q r d e)
        (sgUpdateFg u v f g) (sgUpdateFg q r f g)).1 with
    | nil => exact absurd hMs hNe
    | cons m2 rest =>
      rw [hMs] at hRec
      dsimp only [c0SgLoopRun, c1SgLoopRun] at hRec ⊢
      refine ⟨hRec.1, ?_⟩
      rcases hRec2 : (c1SgLoopRun (sgUpdateFg u v f g) (sgUpdateFg q r f g) (m2 :: rest)).2 with
        ⟨fs, nxs⟩
      rw [hRec2] at hRec
      injection hRec.2 with e1 e2
      rw [e1, e2]

private theorem ed3PreStream_length (rs : List (BitVec 32)) (hr : rs.length = 8)
    (d : Ed3RunData) (hymx : d.ymx21.length = 8) (hypx : d.ypx21.length = 8)
    (heI : d.eInit.length = 8) (hhI : d.hInit.length = 8)
    (hx2 : d.x2Init.length = 8) (hy2 : d.y2Init.length = 8)
    (hm0 : d.m0Lo21.length = 8) (hm1 : d.m1Lo21.length = 8)
    (hfL : d.fLo21.length = 8) (hgL : d.gLo21.length = 8) (f : FifoId) :
    (ed3PreStream rs d f).length = match f.val with | 0 => 34 | 1 => 32 | 2 => 24 | _ => 25 := by
  rcases f with ⟨fn, hfn⟩
  match fn, hfn with
  | 0, _ =>
    simp [ed3PreStream, hr, rot7f_length _ hypx, rot7f_length _ hy2, rot7f_length _ hm1]
  | 1, _ =>
    simp [ed3PreStream, hr, rot7f_length _ hymx, rot7f_length _ hx2, rot7f_length _ hm0]
  | 2, _ => simp [ed3PreStream, heI, hx2, hfL]
  | 3, _ => simp [ed3PreStream, hhI, hy2, hgL]

private theorem flatSgMats_length (ms : List SgMat4) : (flatSgMats ms).length = 4 * ms.length := by
  induction ms with
  | nil => rfl
  | cons m rest ih => rcases m with ⟨_, _, _, _⟩; simp [flatSgMats, ih]; omega

private theorem flatSgNexts_length (ns : List (BitVec 32 × BitVec 32)) :
    (flatSgNexts ns).length = 2 * ns.length := by
  induction ns with
  | nil => rfl
  | cons p rest ih => rcases p with ⟨_, _⟩; simp [flatSgNexts, ih]; omega

private theorem hostPushFifoWords_ev (sys : BioSystem) (fid : FifoId) (ws : List (BitVec 32)) :
    (hostPushFifoWords sys fid ws).shared.eventBits = sys.shared.eventBits ∧
    (hostPushFifoWords sys fid ws).shared.fifoEvents = sys.shared.fifoEvents := by
  induction ws generalizing sys with
  | nil => exact ⟨rfl, rfl⟩
  | cons _ _ ih => exact ih _

private structure Ed3StreamSlices (S : FifoId → List (Option (BitVec 32)))
    (rs : List (BitVec 32)) (d : Ed3RunData) : Prop where
  p0_rs : OptSliceAt S 0 0 rs
  p0_cmd0 : (S 0)[8]? = some (some d.cmdHi21)
  p0_cmd1 : (S 0)[9]? = some (some d.cmdLo21)
  p0_ypx : OptSliceAt S 0 10 (rot7f d.ypx21)
  p0_y2 : OptSliceAt S 0 18 (rot7f d.y2Init)
  p0_m1 : OptSliceAt S 0 26 (rot7f d.m1Lo21)
  p1_rs : OptSliceAt S 1 0 rs
  p1_ymx : OptSliceAt S 1 8 (rot7f d.ymx21)
  p1_x2 : OptSliceAt S 1 16 (rot7f d.x2Init)
  p1_m0 : OptSliceAt S 1 24 (rot7f d.m0Lo21)
  p2_e : OptSliceAt S 2 0 d.eInit
  p2_x2 : OptSliceAt S 2 8 d.x2Init
  p2_fL : OptSliceAt S 2 16 d.fLo21
  p3_cmd : (S 3)[0]? = some (some d.cmdLo21)
  p3_h : OptSliceAt S 3 1 d.hInit
  p3_y2 : OptSliceAt S 3 9 d.y2Init
  p3_gL : OptSliceAt S 3 17 d.gLo21
  q0_inv2 : OptSliceAt S 0 1084 c2ConstInv2Words
  q0_mats : OptSliceAt S 0 1092 (flatSgMats d.sgMats)
  q0_fSign : (S 0)[1172]? = some (some d.fSign)
  q0_yOut : OptSliceAt S 0 1173 d.yOut
  q1_zf : OptSliceAt S 1 1082 d.zf
  q1_mats : OptSliceAt S 1 1090 (flatSgMats d.sgMats)
  q1_zInv : OptSliceAt S 1 1170 d.zInv
  q2_nx : OptSliceAt S 2 1032 (flatSgNexts d.sgNexts)
  q2_out : OptSliceAt S 2 1070 d.outWs
  q3Clk : (S 3)[1201]? = some none

private theorem c2ConstInv2Words_len : c2ConstInv2Words.length = 8 := by decide +kernel

private theorem ed3StreamSlices_mk (rs : List (BitVec 32)) (hrLen : rs.length = 8) :
    Ed3StreamSlices (ed3Streams rs) rs (ed3Run rs) := by
  have hV := ed3Run_valid_all rs hrLen
  rcases hV with ⟨_, _, hymx, hypx, heI, hhI, hx2I, hy2I, hm0, hm1, hfL, hgL,
    hl0, hl1, hl2, ha0, ha1, ha2, _, _, _, hzfL, hsgML, hsgNL, _, _, _, _⟩
  let d := ed3Run rs
  have hPreLen := ed3PreStream_length rs hrLen d hymx hypx heI hhI hx2I hy2I hm0 hm1 hfL hgL
  have hCombLen : ∀ f : FifoId,
      (ed3CombStreams d.c0Iters d.c1Iters d.c2Iters f).length = 21 * ed3DeltaF.get f := fun f => by
    rw [ed3CombStreams_length d.c0Iters d.c1Iters d.c2Iters (hl0.trans hl1.symm)
      (hl1.trans hl2.symm) ha0 ha1 ha2 f, hl0]
  have hPreS : ∀ f : FifoId, ∀ i (hi : i < (ed3PreStream rs d f).length),
      (ed3Streams rs f)[i]? = some ((ed3PreStream rs d f)[i]'hi) := fun f i hi => by
    dsimp only [ed3Streams, ed3StreamsOf]
    rw [List.append_assoc, List.getElem?_append_left hi, List.getElem?_eq_getElem hi]
  have hPostS : ∀ f : FifoId,
      let off := (match f.val with | 0 => 34 | 1 => 32 | 2 => 24 | _ => 25) + 21 * ed3DeltaF.get f
      ∀ i (hi : i < (ed3PostStream d f).length),
        (ed3Streams rs f)[off + i]? = some ((ed3PostStream d f)[i]'hi) := fun f i hi => by
    dsimp only [ed3Streams, ed3StreamsOf]
    have hL : (ed3PreStream rs d f ++ ed3CombStreams d.c0Iters d.c1Iters d.c2Iters f).length =
        (match f.val with | 0 => 34 | 1 => 32 | 2 => 24 | _ => 25) + 21 * ed3DeltaF.get f := by
      rw [List.length_append, hPreLen f, hCombLen f]
    rw [List.getElem?_append_right (by rw [hL]; omega)]
    have hSub : ((match f.val with | 0 => 34 | 1 => 32 | 2 => 24 | _ => 25) +
        21 * ed3DeltaF.get f + i) -
        (ed3PreStream rs d f ++ ed3CombStreams d.c0Iters d.c1Iters d.c2Iters f).length = i := by
      rw [hL]; omega
    rw [hSub, List.getElem?_eq_getElem hi]
  have p0All : OptSliceAt (ed3Streams rs) 0 0
      (rs ++ ([d.cmdHi21, d.cmdLo21] ++ (rot7f d.ypx21 ++ (rot7f d.y2Init ++ rot7f d.m1Lo21)))) :=
    fun i hi => by
      have h := hPreS 0 i (by simp only [ed3PreStream, List.length_map]; exact hi)
      simpa only [ed3PreStream, List.getElem_map, Nat.zero_add] using h
  have p1All : OptSliceAt (ed3Streams rs) 1 0
      (rs ++ (rot7f d.ymx21 ++ (rot7f d.x2Init ++ rot7f d.m0Lo21))) := fun i hi => by
    have h := hPreS 1 i (by simp only [ed3PreStream, List.length_map]; exact hi)
    simpa only [ed3PreStream, List.getElem_map, Nat.zero_add] using h
  have p2All : OptSliceAt (ed3Streams rs) 2 0 (d.eInit ++ (d.x2Init ++ d.fLo21)) := fun i hi => by
    have h := hPreS 2 i (by simp only [ed3PreStream, List.length_map]; exact hi)
    simpa only [ed3PreStream, List.getElem_map, Nat.zero_add] using h
  have p3All : OptSliceAt (ed3Streams rs) 3 0 ([d.cmdLo21] ++ (d.hInit ++ (d.y2Init ++ d.gLo21))) :=
    fun i hi => by
      have h := hPreS 3 i (by simp only [ed3PreStream, List.length_map]; exact hi)
      simpa only [ed3PreStream, List.getElem_map, Nat.zero_add] using h
  obtain ⟨p0_rs, p0_a⟩ := optSliceAt_append p0All; rw [hrLen] at p0_a
  obtain ⟨p0_cmd, p0_b⟩ := optSliceAt_append p0_a
  obtain ⟨p0_ypx, p0_c⟩ := optSliceAt_append p0_b; rw [rot7f_length _ hypx] at p0_c
  obtain ⟨p0_y2, p0_m1⟩ := optSliceAt_append p0_c; rw [rot7f_length _ hy2I] at p0_m1
  obtain ⟨p1_rs, p1_a⟩ := optSliceAt_append p1All; rw [hrLen] at p1_a
  obtain ⟨p1_ymx, p1_b⟩ := optSliceAt_append p1_a; rw [rot7f_length _ hymx] at p1_b
  obtain ⟨p1_x2, p1_m0⟩ := optSliceAt_append p1_b; rw [rot7f_length _ hx2I] at p1_m0
  obtain ⟨p2_e, p2_a⟩ := optSliceAt_append p2All; rw [heI] at p2_a
  obtain ⟨p2_x2, p2_fL⟩ := optSliceAt_append p2_a; rw [hx2I] at p2_fL
  obtain ⟨p3_cmd, p3_a⟩ := optSliceAt_append p3All
  obtain ⟨p3_h, p3_b⟩ := optSliceAt_append p3_a; rw [hhI] at p3_b
  obtain ⟨p3_y2, p3_gL⟩ := optSliceAt_append p3_b; rw [hy2I] at p3_gL
  have q0All : OptSliceAt (ed3Streams rs) 0 1084
      (c2ConstInv2Words ++ (flatSgMats d.sgMats ++ ([d.fSign] ++ d.yOut))) := fun i hi => by
    have h := hPostS 0 i (by simp only [ed3PostStream, List.length_map]; exact hi)
    have hOff : (match (0 : FifoId).val with | 0 => 34 | 1 => 32 | 2 => 24 | _ => 25) +
        21 * ed3DeltaF.get 0 = 1084 := by decide
    rw [hOff] at h; simpa only [ed3PostStream, List.getElem_map] using h
  have q1All : OptSliceAt (ed3Streams rs) 1 1082
      (d.zf ++ (flatSgMats d.sgMats ++ d.zInv)) := fun i hi => by
    have h := hPostS 1 i (by simp only [ed3PostStream, List.length_map]; exact hi)
    have hOff : (match (1 : FifoId).val with | 0 => 34 | 1 => 32 | 2 => 24 | _ => 25) +
        21 * ed3DeltaF.get 1 = 1082 := by decide
    rw [hOff] at h; simpa only [ed3PostStream, List.getElem_map] using h
  have q2All : OptSliceAt (ed3Streams rs) 2 1032 (flatSgNexts d.sgNexts ++ d.outWs) :=
    fun i hi => by
      have h := hPostS 2 i (by simp only [ed3PostStream, List.length_map]; exact hi)
      have hOff : (match (2 : FifoId).val with | 0 => 34 | 1 => 32 | 2 => 24 | _ => 25) +
          21 * ed3DeltaF.get 2 = 1032 := by decide
      rw [hOff] at h; simpa only [ed3PostStream, List.getElem_map] using h
  have q3Clk : (ed3Streams rs 3)[1201]? = some none := by
    have h := hPostS 3 0 (by
      simp only [ed3PostStream, List.length_singleton]
      exact Nat.zero_lt_one)
    have hOff : (match (3 : FifoId).val with | 0 => 34 | 1 => 32 | 2 => 24 | _ => 25) +
        21 * ed3DeltaF.get 3 = 1201 := by decide
    rw [hOff, Nat.add_zero] at h; exact h
  obtain ⟨q0_inv2, q0_a⟩ := optSliceAt_append q0All; rw [c2ConstInv2Words_len] at q0_a
  obtain ⟨q0_mats, q0_b⟩ := optSliceAt_append q0_a; rw [flatSgMats_length, hsgML] at q0_b
  obtain ⟨q0_fSign, q0_yOut⟩ := optSliceAt_append q0_b
  obtain ⟨q1_zf, q1_a⟩ := optSliceAt_append q1All; rw [hzfL] at q1_a
  obtain ⟨q1_mats, q1_zInv⟩ := optSliceAt_append q1_a; rw [flatSgMats_length, hsgML] at q1_zInv
  obtain ⟨q2_nx, q2_out⟩ := optSliceAt_append q2All; rw [flatSgNexts_length, hsgNL] at q2_out
  exact ⟨p0_rs, p0_cmd 0 Nat.zero_lt_two, p0_cmd 1 (Nat.lt_succ_self 1), p0_ypx, p0_y2, p0_m1,
    p1_rs, p1_ymx, p1_x2, p1_m0, p2_e, p2_x2, p2_fL, optSliceAt_single p3_cmd, p3_h, p3_y2, p3_gL,
    q0_inv2, q0_mats, optSliceAt_single q0_fSign, q0_yOut, q1_zf, q1_mats, q1_zInv, q2_nx, q2_out,
    q3Clk⟩

private theorem ed3Run_fields (rs : List (BitVec 32)) :
    let d := ed3Run rs
    let ml21 := ed3MaddStep d.cmdLo21 d.x2Init d.y2Init c2InitDWords (feMulWords d.eInit d.hInit)
    d.b = combBits 264 (oddAdjustL (limbs32Val rs)) ∧
    d.cmdHi21 = combCmdWord ⟨1, by decide⟩ d.b 21 ∧
    d.cmdLo21 = combCmdWord ⟨0, by decide⟩ d.b 21 ∧
    d.ymx21 = c0TblWords d.cmdHi21 ∧ d.ypx21 = c1TblWords d.cmdHi21 ∧
    d.eInit = pfSub8 d.ypx21 d.ymx21 ∧ d.hInit = pfAdd8 d.ypx21 d.ymx21 ∧
    d.x2Init = feDbl8Words d.eInit ∧ d.y2Init = feDbl8Words d.hInit ∧
    d.m0Lo21 = ml21.2.2.2.1 ∧ d.m1Lo21 = ml21.2.2.2.2.1 ∧
    d.fLo21 = ml21.2.2.2.2.2.2.2.1 ∧ d.gLo21 = ml21.2.2.2.2.2.2.2.2 ∧
    ed3CombRun d.b 21 ml21.1 ml21.2.1 ml21.2.2.1 =
      (d.c0Iters, d.c1Iters, d.c2Iters, (d.xFin, d.yFin, d.zFin)) := by
  dsimp only [ed3Run]
  generalize combBits 264 (oddAdjustL (limbs32Val rs)) = b
  generalize ed3MaddStep (combCmdWord ⟨0, by decide⟩ b 21) _ _ c2InitDWords _ = ml21
  generalize ed3CombRun b 21 ml21.1 ml21.2.1 ml21.2.2.1 = cr
  generalize ed3SgRun 20 (-1#32) (List.replicate 8 0#32) c2ConstInv2Words
    c1Phase4FInitWords (c2FoldZWords cr.2.2.2.2.2 ++ [0#32]) = sg
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem ed3MaddStep_proj (cmd : BitVec 32) (x y d t2 : List (BitVec 32)) :
    let ml := ed3MaddStep cmd x y d t2
    (c0MaddCoreOut cmd x y ml.2.2.2.2.1).1 = ml.2.2.2.1 ∧
    (c1MaddCoreOut cmd y x ml.2.2.2.1).1 = ml.2.2.2.2.1 ∧
    (c2MaddLoStep d t2 cmd).2.1 = ml.2.2.2.2.2.2.2.1 ∧
    (c2MaddLoStep d t2 cmd).2.2 = ml.2.2.2.2.2.2.2.2 ∧
    ml.1 = feMulWords ml.2.2.2.2.2.2.2.1 (c0MaddCoreOut cmd x y ml.2.2.2.2.1).2 ∧
    ml.2.1 = feMulWords ml.2.2.2.2.2.2.2.2 (c1MaddCoreOut cmd y x ml.2.2.2.1).2 ∧
    ml.2.2.1 = (c2MaddLoStep d t2 cmd).1 := by
  dsimp only
  unfold ed3MaddStep
  extract_lets u0 u1 m0 m1 eL hL
  rcases hC2 : c2MaddLoStep d t2 cmd with ⟨z', f', g'⟩
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem ed3PostSk0_shift :
    (ed3PostSk 0).map (shiftSkelOp (scaleVec4 18 ed3DeltaF)) =
      skPopN ⟨0, by decide⟩ 1084 8 ++
      ((skSgC0Loop 19 1092 ++ skPopN ⟨0, by decide⟩ (1092 + 4 * 19) 4) ++
      ([.pop ⟨0, by decide⟩ 1172] ++
      (skPushN ⟨1, by decide⟩ 1170 8 ++
      (skPopN ⟨0, by decide⟩ 1173 8 ++
      (skPushN ⟨2, by decide⟩ 1070 8 ++
      [.push ⟨3, by decide⟩ 1201 true, .halt]))))) := by
  dsimp only [ed3PostSk]
  simp only [List.map_append, shift_skPopN, shift_skPushN, shift_skSgC0Loop,
    List.map_cons, List.map_nil, shiftSkelOp, Vec4.get, List.append_assoc]
  rfl

private theorem ed3PostSk1_shift :
    (ed3PostSk 1).map (shiftSkelOp (scaleVec4 18 ed3DeltaF)) =
      skPopN ⟨1, by decide⟩ 1082 8 ++
      ((skSgC1ContLoop 19 1090 1032 ++ skPopN ⟨1, by decide⟩ (1090 + 4 * 19) 4 ++
        [.push ⟨0, by decide⟩ 1172 false]) ++
      (skPopN ⟨1, by decide⟩ 1170 8 ++
       skPushN ⟨0, by decide⟩ 1173 8)) := by
  dsimp only [ed3PostSk]
  simp only [List.map_append, shift_skPopN, shift_skPushN, shift_skSgC1ContLoop,
    List.map_cons, List.map_nil, shiftSkelOp, Vec4.get, List.append_assoc]
  rfl

private theorem ed3PostSk2_shift :
    (ed3PostSk 2).map (shiftSkelOp (scaleVec4 18 ed3DeltaF)) =
      skPushN ⟨1, by decide⟩ 1082 8 ++
      (skPushN ⟨0, by decide⟩ 1084 8 ++
      (skSgC2ContLoop 19 1092 1090 1032 ++
        skPushN ⟨0, by decide⟩ (1092 + 4 * 19) 4 ++
        skPushN ⟨1, by decide⟩ (1090 + 4 * 19) 4)) := by
  dsimp only [ed3PostSk]
  simp only [List.map_append, shift_skPushN, shift_skSgC2ContLoop, Vec4.get, List.append_assoc]
  rfl

private theorem ed3CoreTrace_0 (rs : List (BitVec 32)) :
    ed3CoreTrace rs 0 = c0FullTrace rs (ed3Run rs).cmdHi21 (ed3Run rs).cmdLo21 (ed3Run rs).ypx21
      (ed3Run rs).x2Init (ed3Run rs).y2Init (ed3Run rs).m1Lo21 (ed3Run rs).fLo21
      (ed3Run rs).c0Iters c2ConstInv2Words (ed3Run rs).sgMats (ed3Run rs).fSign
      (ed3Run rs).yOut := rfl

private theorem ed3CoreTrace_1 (rs : List (BitVec 32)) :
    ed3CoreTrace rs 1 = c1FullTrace rs (ed3Run rs).ymx21 (ed3Run rs).y2Init (ed3Run rs).x2Init
      (ed3Run rs).m0Lo21 (ed3Run rs).gLo21 (ed3Run rs).c1Iters (ed3Run rs).zf
      (ed3Run rs).sgMats (ed3Run rs).zInv := rfl

private theorem ed3CoreTrace_2 (rs : List (BitVec 32)) :
    ed3CoreTrace rs 2 = c2FullTrace (ed3Run rs).cmdLo21 (ed3Run rs).eInit (ed3Run rs).hInit
      (ed3Run rs).c2Iters (ed3Run rs).sgNexts := rfl

private theorem ed3_ioOfTrace_matches_c0 {S : FifoId → List (Option (BitVec 32))}
    (rs : List (BitVec 32)) (hrLen : rs.length = 8) (d : Ed3RunData)
    (sl : Ed3StreamSlices S rs d)
    (hcl : isC2TblCmd d.cmdLo21) (hymx : d.ymx21.length = 8) (hypx : d.ypx21.length = 8)
    (heI : d.eInit.length = 8) (hx2I : d.x2Init.length = 8) (hy2I : d.y2Init.length = 8)
    (hm0 : d.m0Lo21.length = 8) (hm1 : d.m1Lo21.length = 8) (hfL : d.fLo21.length = 8)
    (hsgML : d.sgMats.length = 20) (hzInvL : d.zInv.length = 8) (hyOutL : d.yOut.length = 8)
    (houtL : d.outWs.length = 8)
    (hymxEq : d.ymx21 = c0TblWords d.cmdHi21) (heInitEq : d.eInit = pfSub8 d.ypx21 d.ymx21)
    (hzInvEq' : d.zInv = c0CnegWords d.fSign (feFreeze8 d.d20))
    (houtEq : d.outWs = c0Phase5OutWords d.xFin d.d20 d.fSign d.yOut)
    (hXFin : (c0LoopRun (feMulWords d.fLo21
      (c0MaddCoreOut d.cmdLo21 d.x2Init d.y2Init d.m1Lo21).2) d.c0Iters).2 = d.xFin)
    (hComb0 : SkelMatchList S
      (ioOfTrace (c0LoopRun (feMulWords d.fLo21
        (c0MaddCoreOut d.cmdLo21 d.x2Init d.y2Init d.m1Lo21).2) d.c0Iters).1)
      (repeatShiftOpsAux ed3DeltaF (ed3RepSk 0) 21 0))
    (hD20 : (c0SgLoopRun (List.replicate 8 0#32) c2ConstInv2Words d.sgMats).2 = d.d20)
    (hm0LoEq : feMulWords (c0AddSubCtOut d.cmdLo21.msb d.x2Init d.y2Init)
      (c0TblWords d.cmdLo21) = d.m0Lo21) :
    SkelMatchList S
      (ioOfTrace (c0FullTrace rs d.cmdHi21 d.cmdLo21 d.ypx21 d.x2Init d.y2Init d.m1Lo21 d.fLo21
        d.c0Iters c2ConstInv2Words d.sgMats d.fSign d.yOut))
      (ed3PeriodicSkel.fullSk 21 0) := by
  have hInv2L := c2ConstInv2Words_len
  rw [ed3Sk_fullSk]
  dsimp only [c0FullTrace, c0CombToPhase4, c0Phase5Trace]
  rw [← hymxEq, ← heInitEq, hXFin, hD20, ← hzInvEq', ← houtEq]
  have hMadd0 : ioOfTrace (c0MaddCoreTr d.cmdLo21 d.x2Init d.y2Init d.m1Lo21) =
      ioOfTrace (feAddFifoTr ⟨1, by decide⟩ ⟨0, by decide⟩ d.x2Init d.y2Init) ++
      ioOfTrace (feAddFifoTr ⟨1, by decide⟩ ⟨0, by decide⟩ d.m0Lo21 d.m1Lo21) := by
    rw [ioOfTrace_c0MaddCore _ _ _ _ hx2I hy2I hcl hm1, hm0LoEq]
  simp only [ioOfTrace_append, ioOfTrace_cons, ioOfTrace_nil, isCommOp, Bool.false_eq_true,
    ↓reduceIte, List.nil_append, List.append_nil, ioOfTrace_pureOffs, ioOfTrace_feFreeze,
    ioOfTrace_c0StartPopFwd _ _ _ hrLen, ioOfTrace_c0InitTail _ _ heI hx2I,
    ioOfTrace_c0MaddLoTail _ hfL, hMadd0, ioOfTrace_c0Phase4Prep _ hInv2L,
    ioOfTrace_c0Cneg, ioOfTrace_c0Phase5Mid _ hzInvL, ioOfTrace_c0Phase5PopY _ hyOutL,
    ioOfTrace_c0PackOutHalt _ houtL]
  rw [ioOfTrace_feSubBaFifo _ _ _ _ hymx hypx, ← ioOfTrace_feAddFifo _ _ _ _ hymx hypx]
  have hPre0 : SkelMatchList S
      (rs.map (.fifoPop ⟨0, by decide⟩) ++ (rs.map (.fifoPush ⟨1, by decide⟩) ++
       ([.fifoPop ⟨0, by decide⟩ d.cmdHi21, .fifoPop ⟨0, by decide⟩ d.cmdLo21] ++
       (ioOfTrace (feAddFifoTr ⟨1, by decide⟩ ⟨0, by decide⟩ d.ymx21 d.ypx21) ++
       (d.eInit.map (.fifoPush ⟨2, by decide⟩) ++ ([.evWait 1#32, .evClr 1#24] ++
       (d.x2Init.map (.fifoPop ⟨2, by decide⟩) ++
       (ioOfTrace (feAddFifoTr ⟨1, by decide⟩ ⟨0, by decide⟩ d.x2Init d.y2Init) ++
       (ioOfTrace (feAddFifoTr ⟨1, by decide⟩ ⟨0, by decide⟩ d.m0Lo21 d.m1Lo21) ++
       ([.evWait 1#32, .evClr 1#24] ++
       (d.fLo21.map (.fifoPop ⟨2, by decide⟩) ++ [.evSet 16#24])))))))))))
      (ed3PreSk 0) := by
    dsimp only [ed3PreSk, skWaitEv]
    simp only [List.append_assoc]
    refine skelMatchList_append (skelMatch_popN sl.p0_rs hrLen)
      (skelMatchList_append (skelMatch_pushN sl.p1_rs hrLen)
      (skelMatchList_append (skelMatchList_cons ⟨rfl, sl.p0_cmd0⟩
        (skelMatchList_cons ⟨rfl, sl.p0_cmd1⟩ (skelMatchList_nil _)))
      (skelMatchList_append (skelMatch_exch8 sl.p1_ymx sl.p0_ypx hymx hypx)
      (skelMatchList_append (skelMatch_pushN sl.p2_e heI)
      (skelMatchList_append (skelMatchList_cons rfl (skelMatchList_cons rfl (skelMatchList_nil _)))
      (skelMatchList_append (skelMatch_popN sl.p2_x2 hx2I)
      (skelMatchList_append (skelMatch_exch8 sl.p1_x2 sl.p0_y2 hx2I hy2I)
      (skelMatchList_append (skelMatch_exch8 sl.p1_m0 sl.p0_m1 hm0 hm1)
      (skelMatchList_append (skelMatchList_cons rfl (skelMatchList_cons rfl (skelMatchList_nil _)))
      (skelMatchList_append (skelMatch_popN sl.p2_fL hfL)
        (skelMatchList_cons rfl (skelMatchList_nil _))))))))))))
  have hPost0 : SkelMatchList S
      (c2ConstInv2Words.map (.fifoPop ⟨0, by decide⟩) ++
       (ioOfTrace (c0SgLoopRun (List.replicate 8 0#32) c2ConstInv2Words d.sgMats).1 ++
       ([.fifoPop ⟨0, by decide⟩ d.fSign] ++
       (d.zInv.map (.fifoPush ⟨1, by decide⟩) ++
       (d.yOut.map (.fifoPop ⟨0, by decide⟩) ++
       (d.outWs.map (.fifoPush ⟨2, by decide⟩) ++ [.fifoPushAny ⟨3, by decide⟩, .halt]))))))
      ((ed3PostSk 0).map (shiftSkelOp (scaleVec4 18 ed3DeltaF))) := by
    rw [ed3PostSk0_shift]
    have hSgM := skelMatch_c0SgLoop 19 1092 (List.replicate 8 0#32) c2ConstInv2Words
      d.sgMats hsgML sl.q0_mats
    refine skelMatchList_append (skelMatch_popN sl.q0_inv2 hInv2L)
      (skelMatchList_append hSgM
      (skelMatchList_append (skelMatchList_cons ⟨rfl, sl.q0_fSign⟩ (skelMatchList_nil _))
      (skelMatchList_append (skelMatch_pushN sl.q1_zInv hzInvL)
      (skelMatchList_append (skelMatch_popN sl.q0_yOut hyOutL)
      (skelMatchList_append (skelMatch_pushN sl.q2_out houtL)
        (skelMatchList_cons ⟨rfl, sl.q3Clk⟩ (skelMatchList_cons trivial (skelMatchList_nil _))))))))
  rw [show (21 - 3 : Nat) = 18 from rfl]
  simpa only [List.append_assoc, repeatShiftOps] using
    skelMatchList_append (skelMatchList_append hPre0 hComb0) hPost0

private theorem ed3_ioOfTrace_matches_c1 {S : FifoId → List (Option (BitVec 32))}
    (rs : List (BitVec 32)) (hrLen : rs.length = 8) (d : Ed3RunData)
    (sl : Ed3StreamSlices S rs d)
    (hcl : isC2TblCmd d.cmdLo21) (hymx : d.ymx21.length = 8) (hypx : d.ypx21.length = 8)
    (hhI : d.hInit.length = 8) (hx2I : d.x2Init.length = 8) (hy2I : d.y2Init.length = 8)
    (hm0 : d.m0Lo21.length = 8) (hm1 : d.m1Lo21.length = 8) (hgL : d.gLo21.length = 8)
    (hzfL : d.zf.length = 8) (hsgML : d.sgMats.length = 20) (hzInvL : d.zInv.length = 8)
    (hyOutL : d.yOut.length = 8)
    (hbEq : d.b = combBits 264 (oddAdjustL (limbs32Val rs)))
    (hCmdHiEq : d.cmdHi21 = combCmdWord ⟨1, by decide⟩ d.b 21)
    (hCmdLoEq : d.cmdLo21 = combCmdWord ⟨0, by decide⟩ d.b 21)
    (hypxEq : d.ypx21 = c1TblWords d.cmdHi21) (hhInitEq : d.hInit = pfAdd8 d.ypx21 d.ymx21)
    (hyOutEq : d.yOut = feMulWords d.yFin d.zInv)
    (hYFin : (c1LoopRun d.b (feMulWords d.gLo21
      (c1MaddCoreOut d.cmdLo21 d.y2Init d.x2Init d.m0Lo21).2) d.c1Iters).2 = d.yFin)
    (hComb1 : SkelMatchList S
      (ioOfTrace (c1LoopRun d.b (feMulWords d.gLo21
        (c1MaddCoreOut d.cmdLo21 d.y2Init d.x2Init d.m0Lo21).2) d.c1Iters).1)
      (repeatShiftOpsAux ed3DeltaF (ed3RepSk 1) 21 0))
    (hSg1 : (c1SgLoopRun c1Phase4FInitWords (d.zf ++ [0#32]) d.sgMats).2 =
      (d.fSign, d.sgNexts))
    (hm1LoEq : feMulWords (c1AddSubCtOut d.cmdLo21.msb d.y2Init d.x2Init)
      (c1TblWords d.cmdLo21) = d.m1Lo21) :
    SkelMatchList S
      (ioOfTrace (c1FullTrace rs d.ymx21 d.y2Init d.x2Init d.m0Lo21 d.gLo21 d.c1Iters d.zf
        d.sgMats d.zInv))
      (ed3PeriodicSkel.fullSk 21 1) := by
  rw [ed3Sk_fullSk]
  dsimp only [c1FullTrace, c1CombToPhase4]
  rw [← hbEq, ← hCmdHiEq, ← hCmdLoEq, ← hypxEq, ← hhInitEq, hYFin, ← hyOutEq]
  have hMadd1 : ioOfTrace (c1MaddCoreTr d.cmdLo21 d.y2Init d.x2Init d.m0Lo21) =
      ioOfTrace (feAddFifoTr ⟨0, by decide⟩ ⟨1, by decide⟩ d.y2Init d.x2Init) ++
      ioOfTrace (feAddFifoTr ⟨0, by decide⟩ ⟨1, by decide⟩ d.m1Lo21 d.m0Lo21) := by
    rw [ioOfTrace_c1MaddCore _ _ _ _ hy2I hx2I hcl hm0, hm1LoEq]
  simp only [ioOfTrace_append, ioOfTrace_cons, ioOfTrace_nil, isCommOp, Bool.false_eq_true,
    ↓reduceIte, List.append_nil,
    ioOfTrace_c1StartOddCmds _ _ _ hrLen, ioOfTrace_c1InitTail _ _ hhI hy2I,
    ioOfTrace_c1MaddLoTail _ hgL, hMadd1, ioOfTrace_c1Phase4Prep _ hzfL,
    ioOfTrace_c1Phase5 _ _ hzInvL]
  have hPre1 : SkelMatchList S
      (rs.map (.fifoPop ⟨1, by decide⟩) ++
       ([.fifoPush ⟨0, by decide⟩ d.cmdHi21, .fifoPush ⟨0, by decide⟩ d.cmdLo21,
         .fifoPush ⟨3, by decide⟩ d.cmdLo21] ++
       (ioOfTrace (feAddFifoTr ⟨0, by decide⟩ ⟨1, by decide⟩ d.ypx21 d.ymx21) ++
       (d.hInit.map (.fifoPush ⟨3, by decide⟩) ++ ([.evWait 2#32, .evClr 2#24] ++
       (d.y2Init.map (.fifoPop ⟨3, by decide⟩) ++
       (ioOfTrace (feAddFifoTr ⟨0, by decide⟩ ⟨1, by decide⟩ d.y2Init d.x2Init) ++
       (ioOfTrace (feAddFifoTr ⟨0, by decide⟩ ⟨1, by decide⟩ d.m1Lo21 d.m0Lo21) ++
       ([.evWait 4#32, .evClr 4#24] ++
       (d.gLo21.map (.fifoPop ⟨3, by decide⟩) ++ [.evSet 2#24]))))))))))
      (ed3PreSk 1) := by
    dsimp only [ed3PreSk, skWaitEv]
    simp only [List.append_assoc]
    refine skelMatchList_append (skelMatch_popN sl.p1_rs hrLen)
      (skelMatchList_append (skelMatchList_cons ⟨rfl, sl.p0_cmd0⟩
        (skelMatchList_cons ⟨rfl, sl.p0_cmd1⟩
        (skelMatchList_cons ⟨rfl, sl.p3_cmd⟩ (skelMatchList_nil _))))
      (skelMatchList_append (skelMatch_exch8 sl.p0_ypx sl.p1_ymx hypx hymx)
      (skelMatchList_append (skelMatch_pushN sl.p3_h hhI)
      (skelMatchList_append (skelMatchList_cons rfl (skelMatchList_cons rfl (skelMatchList_nil _)))
      (skelMatchList_append (skelMatch_popN sl.p3_y2 hy2I)
      (skelMatchList_append (skelMatch_exch8 sl.p0_y2 sl.p1_x2 hy2I hx2I)
      (skelMatchList_append (skelMatch_exch8 sl.p0_m1 sl.p1_m0 hm1 hm0)
      (skelMatchList_append (skelMatchList_cons rfl (skelMatchList_cons rfl (skelMatchList_nil _)))
      (skelMatchList_append (skelMatch_popN sl.p3_gL hgL)
        (skelMatchList_cons rfl (skelMatchList_nil _)))))))))))
  have hPost1 : SkelMatchList S
      (d.zf.map (.fifoPop ⟨1, by decide⟩) ++
       (ioOfTrace (c1SgLoopRun c1Phase4FInitWords (d.zf ++ [0#32]) d.sgMats).1 ++
       (d.zInv.map (.fifoPop ⟨1, by decide⟩) ++
        d.yOut.map (.fifoPush ⟨0, by decide⟩))))
      ((ed3PostSk 1).map (shiftSkelOp (scaleVec4 18 ed3DeltaF))) := by
    rw [ed3PostSk1_shift]
    have hSgM := skelMatch_c1SgLoop 19 1090 1032 1172 c1Phase4FInitWords (d.zf ++ [0#32])
      d.sgMats hsgML sl.q1_mats (by rw [hSg1]; exact sl.q2_nx)
      (by rw [hSg1]; exact sl.q0_fSign)
    refine skelMatchList_append (skelMatch_popN sl.q1_zf hzfL)
      (skelMatchList_append hSgM
      (skelMatchList_append (skelMatch_popN sl.q1_zInv hzInvL)
        (skelMatch_pushN sl.q0_yOut hyOutL)))
  rw [show (21 - 3 : Nat) = 18 from rfl]
  simpa only [List.append_assoc, repeatShiftOps] using
    skelMatchList_append (skelMatchList_append hPre1 hComb1) hPost1

private theorem ed3_ioOfTrace_matches_c2 {S : FifoId → List (Option (BitVec 32))}
    (rs : List (BitVec 32)) (d : Ed3RunData)
    (sl : Ed3StreamSlices S rs d)
    (heI : d.eInit.length = 8) (hhI : d.hInit.length = 8) (hx2I : d.x2Init.length = 8)
    (hy2I : d.y2Init.length = 8) (hfL : d.fLo21.length = 8) (hgL : d.gLo21.length = 8)
    (hzfL : d.zf.length = 8) (hsgNL : d.sgNexts.length = 19)
    (hzfEq : d.zf = c2FoldZWords d.zFin)
    (hx2InitEq : d.x2Init = feDbl8Words d.eInit) (hy2InitEq : d.y2Init = feDbl8Words d.hInit)
    (hZFin : (c2LoopRun (c2MaddLoStep c2InitDWords
      (feMulWords d.eInit d.hInit) d.cmdLo21).1 d.c2Iters).2 = d.zFin)
    (hComb2 : SkelMatchList S
      (ioOfTrace (c2LoopRun (c2MaddLoStep c2InitDWords
        (feMulWords d.eInit d.hInit) d.cmdLo21).1 d.c2Iters).1)
      (repeatShiftOpsAux ed3DeltaF (ed3RepSk 2) 21 0))
    (hfLoEq : (c2MaddLoStep c2InitDWords (feMulWords d.eInit d.hInit) d.cmdLo21).2.1 = d.fLo21)
    (hgLoEq : (c2MaddLoStep c2InitDWords (feMulWords d.eInit d.hInit) d.cmdLo21).2.2 = d.gLo21)
    (hSg2 : (c2SgLoopRun (-1#32) (-19#32) (d.zf.getD 0 0#32) d.sgNexts).2 = d.sgMats) :
    SkelMatchList S
      (ioOfTrace (c2FullTrace d.cmdLo21 d.eInit d.hInit d.c2Iters d.sgNexts))
      (ed3PeriodicSkel.fullSk 21 2) := by
  have hInv2L := c2ConstInv2Words_len
  rw [ed3Sk_fullSk]
  dsimp only [c2FullTrace, c2CombToPhase4]
  rw [hfLoEq, hgLoEq, hZFin, ← hzfEq]
  simp only [c2InitTrace, c2MaddLoTrace, ioOfTrace_append, ioOfTrace_cons, ioOfTrace_nil,
    isCommOp, Bool.false_eq_true, ↓reduceIte, List.nil_append, List.append_nil,
    ioOfTrace_pureOffs, ioOfTrace_feDblMem, ioOfTrace_feMulMem, ioOfTrace_c2TblA2,
    ioOfTrace_c2InitPopX, ioOfTrace_fifoPopC _ _ _ hhI,
    ioOfTrace_fifoPushC _ _ _ (show (feDbl8Words d.eInit).length = 8 from
      (feDbl8Words_spec _ heI).1),
    ioOfTrace_fifoPushC _ _ _ (show (feDbl8Words d.hInit).length = 8 from
      (feDbl8Words_spec _ hhI).1),
    ioOfTrace_waitEv, ioOfTrace_c2Phase4Prep _ hzfL]
  rw [← hx2InitEq, ← hy2InitEq]
  have hPre2 : SkelMatchList S
      ([.fifoPop ⟨3, by decide⟩ d.cmdLo21] ++
       (d.eInit.map (.fifoPop ⟨2, by decide⟩) ++
       (d.hInit.map (.fifoPop ⟨3, by decide⟩) ++
       (d.x2Init.map (.fifoPush ⟨2, by decide⟩) ++ ([.evSet 1#24] ++
       (d.y2Init.map (.fifoPush ⟨3, by decide⟩) ++ ([.evSet 2#24] ++
       (ioOfTrace (c2MaddFgTrace d.fLo21 d.gLo21) ++
       ([.evWait 16#32, .evClr 16#24] ++ [.evWait 2#32, .evClr 2#24])))))))))
      (ed3PreSk 2) := by
    dsimp only [ed3PreSk, skWaitEv]
    simp only [List.append_assoc]
    refine skelMatchList_append (skelMatchList_cons ⟨rfl, sl.p3_cmd⟩ (skelMatchList_nil _))
      (skelMatchList_append (skelMatch_popN sl.p2_e heI)
      (skelMatchList_append (skelMatch_popN sl.p3_h hhI)
      (skelMatchList_append (skelMatch_pushN sl.p2_x2 hx2I)
      (skelMatchList_append (skelMatchList_cons rfl (skelMatchList_nil _))
      (skelMatchList_append (skelMatch_pushN sl.p3_y2 hy2I)
      (skelMatchList_append (skelMatchList_cons rfl (skelMatchList_nil _))
      (skelMatchList_append (skelMatch_maddFg sl.p2_fL sl.p3_gL hfL hgL)
      (skelMatchList_append (skelMatchList_cons rfl (skelMatchList_cons rfl (skelMatchList_nil _)))
        (skelMatchList_cons rfl (skelMatchList_cons rfl (skelMatchList_nil _)))))))))))
  have hPost2 : SkelMatchList S
      (d.zf.map (.fifoPush ⟨1, by decide⟩) ++
       (c2ConstInv2Words.map (.fifoPush ⟨0, by decide⟩) ++
        ioOfTrace (c2SgLoopRun (-1#32) (-19#32) (d.zf.getD 0 0#32) d.sgNexts).1))
      ((ed3PostSk 2).map (shiftSkelOp (scaleVec4 18 ed3DeltaF))) := by
    rw [ed3PostSk2_shift]
    have hSgM := skelMatch_c2SgLoop 19 1092 1090 1032 (-1#32) (-19#32)
      (d.zf.getD 0 0#32) d.sgNexts hsgNL
      (by rw [hSg2]; exact sl.q0_mats) (by rw [hSg2]; exact sl.q1_mats) sl.q2_nx
    refine skelMatchList_append (skelMatch_pushN sl.q1_zf hzfL)
      (skelMatchList_append (skelMatch_pushN sl.q0_inv2 hInv2L) hSgM)
  rw [show (BitVec.extractLsb' 0 24 16#32) = 16#24 from rfl,
    show (BitVec.extractLsb' 0 24 2#32) = 2#24 from rfl, show (21 - 3 : Nat) = 18 from rfl]
  simpa only [List.append_assoc, repeatShiftOps] using
    skelMatchList_append (skelMatchList_append hPre2 hComb2) hPost2

end MatchHelpers

@[expose] public section

/-! ## 5. Master Skeleton Match & Instantiated 3-Core Kahn Process Network -/

/-- **Master Skeleton-Match Theorem (`ed3_ioOfTrace_matches_skel`):**
For EVERY 8-word scalar `rs` and every core `c : Fin 3`, the exact compressed IO trace
`ioOfTrace (ed3CoreTrace rs c)` matches `ed3PeriodicSkel.fullSk 21 c` against `ed3Streams rs`. -/
theorem ed3_ioOfTrace_matches_skel (rs : List (BitVec 32)) (hrLen : rs.length = 8) (c : Fin 3) :
    SkelMatchList (ed3Streams rs) (ioOfTrace (ed3CoreTrace rs c))
      (ed3PeriodicSkel.fullSk 21 c) := by
  have sl := ed3StreamSlices_mk rs hrLen
  have hV := ed3Run_valid_all rs hrLen
  have hP := ed3Run_proj rs
  have hF := ed3Run_fields rs
  obtain ⟨_, _, _, _, _, hzL', hzNz⟩ := ed3Comb_correct rs hrLen
  have hSgCorr := ed3SafeGcd_correct (ed3Run rs).zFin hzL' (ed3Run_zFin_lt rs) hzNz
  rcases hV with ⟨_, hcl, hymx, hypx, heI, hhI, hx2I, hy2I, hm0, hm1, hfL, hgL,
    _, _, _, _, _, _, _, _, _, hzfL, hsgML, hsgNL, _, hzInvL, hyOutL, houtL⟩
  rcases hP with ⟨hzfEq, hsgMEq, hsgNEq, hd20Eq, hfSignEq, hzInvEq, hyOutEq, houtEq⟩
  rcases hF with ⟨hbEq, hCmdHiEq, hCmdLoEq, hymxEq, hypxEq, heInitEq, hhInitEq, hx2InitEq,
    hy2InitEq, hm0P, hm1P, hfLP, hgLP, hCombEqRaw⟩
  let d := ed3Run rs
  have hPreLen := ed3PreStream_length rs hrLen d hymx hypx heI hhI hx2I hy2I hm0 hm1 hfL hgL
  have hMaddP := ed3MaddStep_proj d.cmdLo21 d.x2Init d.y2Init c2InitDWords
    (feMulWords d.eInit d.hInit)
  dsimp only at hMaddP
  rw [← hm0P, ← hm1P, ← hfLP, ← hgLP] at hMaddP
  rcases hMaddP with ⟨hm0LoEq, hm1LoEq, hfLoEq, hgLoEq, hx21P, hy21P, hz21P⟩
  let x21 := feMulWords d.fLo21 (c0MaddCoreOut d.cmdLo21 d.x2Init d.y2Init d.m1Lo21).2
  let y21 := feMulWords d.gLo21 (c1MaddCoreOut d.cmdLo21 d.y2Init d.x2Init d.m0Lo21).2
  let z21 := (c2MaddLoStep c2InitDWords (feMulWords d.eInit d.hInit) d.cmdLo21).1
  dsimp only [d] at hx21P hy21P hz21P
  have hCombEq : ed3CombRun d.b 21 x21 y21 z21 =
      (d.c0Iters, d.c1Iters, d.c2Iters, (d.xFin, d.yFin, d.zFin)) := by
    dsimp only [d, x21, y21, z21]
    rw [← hx21P, ← hy21P, ← hz21P]; exact hCombEqRaw
  have hx21L : x21.length = 8 := by
    dsimp only [x21, c0MaddCoreOut]
    have hu := c0AddSubCtOut_length d.cmdLo21.msb _ _ hx2I hy2I
    have hm := (feMulWords_spec _ _ hu (c0TblWords_length _ hcl)).1
    exact (feMulWords_spec _ _ hfL (c0AddSubCtOut_length d.cmdLo21.msb _ _ hm hm1)).1
  have hy21L : y21.length = 8 := by
    dsimp only [y21, c1MaddCoreOut]
    have hu := c1AddSubCtOut_length d.cmdLo21.msb _ _ hy2I hx2I
    have hm := (feMulWords_spec _ _ hu (c1TblWords_length _ hcl)).1
    exact (feMulWords_spec _ _ hgL (c1AddSubCtOut_length d.cmdLo21.msb _ _ hm hm0)).1
  have hz21L : z21.length = 8 := by
    dsimp only [z21, c2MaddLoStep]
    have ht := (feMulWords_spec _ _ heI hhI).1
    have hc := (feMulWords_spec _ _ ht (c2TblWords_length _ hcl)).1
    exact (feMulWords_spec _ _ (pfSub8Words_spec _ _ rfl hc).1 (pfAdd8Words_spec _ _ rfl hc).1).1
  have hCombGen : ∀ (n : Nat) (i0 : List C0IterInputs) (i1 : List C1IterInputs)
      (i2 : List C2IterInputs) (xf yf zf : List (BitVec 32)),
      ed3CombRun d.b n x21 y21 z21 = (i0, i1, i2, (xf, yf, zf)) →
      (∀ f : FifoId, ∀ i (hi : i < (ed3CombStreams i0 i1 i2 f).length),
        (ed3Streams rs f)[(match f.val with | 0 => 34 | 1 => 32 | 2 => 24 | _ => 25) +
          (scaleVec4 0 ed3DeltaF).get f + i]? =
          some ((ed3CombStreams i0 i1 i2 f)[i]'hi)) →
      (c0LoopRun x21 i0).2 = xf ∧ (c1LoopRun d.b y21 i1).2 = yf ∧ (c2LoopRun z21 i2).2 = zf ∧
      SkelMatchList (ed3Streams rs) (ioOfTrace (c0LoopRun x21 i0).1)
        (repeatShiftOpsAux ed3DeltaF (ed3RepSk 0) n 0) ∧
      SkelMatchList (ed3Streams rs) (ioOfTrace (c1LoopRun d.b y21 i1).1)
        (repeatShiftOpsAux ed3DeltaF (ed3RepSk 1) n 0) ∧
      SkelMatchList (ed3Streams rs) (ioOfTrace (c2LoopRun z21 i2).1)
        (repeatShiftOpsAux ed3DeltaF (ed3RepSk 2) n 0) := by
    intro n i0 i1 i2 xf yf zf hcr hSl
    have hM := ed3CombRun_match (S := ed3Streams rs) d.b n 0 x21 y21 z21 hx21L hy21L hz21L
      (fun f i hi => by
        have h1 : ∀ {a b : List C0IterInputs × List C1IterInputs × List C2IterInputs ×
            (List (BitVec 32) × List (BitVec 32) × List (BitVec 32))}
            (he : a = b) (h : i < (ed3CombStreams a.1 a.2.1 a.2.2.1 f).length)
            (h' : i < (ed3CombStreams b.1 b.2.1 b.2.2.1 f).length),
            (ed3Streams rs f)[(match f.val with | 0 => 34 | 1 => 32 | 2 => 24 | _ => 25) +
              (scaleVec4 0 ed3DeltaF).get f + i]? =
              some ((ed3CombStreams b.1 b.2.1 b.2.2.1 f)[i]'h') →
            (ed3Streams rs f)[(match f.val with | 0 => 34 | 1 => 32 | 2 => 24 | _ => 25) +
              (scaleVec4 0 ed3DeltaF).get f + i]? =
              some ((ed3CombStreams a.1 a.2.1 a.2.2.1 f)[i]'h) :=
              fun he _ _ h => by subst he; exact h
        have hi' : i < (ed3CombStreams i0 i1 i2 f).length := by rw [hcr] at hi; exact hi
        exact h1 hcr hi hi' (hSl f i hi'))
    dsimp only at hM; rw [hcr] at hM; exact hM
  have hCombM' := hCombGen 21 d.c0Iters d.c1Iters d.c2Iters d.xFin d.yFin d.zFin
    hCombEq (fun f i hi => by
      dsimp only [ed3Streams, ed3StreamsOf]
      rw [scaleVec4_get, Nat.zero_mul, Nat.add_zero, List.append_assoc,
        List.getElem?_append_right (by rw [hPreLen f]; omega)]
      have hSub : (match f.val with | 0 => 34 | 1 => 32 | 2 => 24 | _ => 25) + i -
          (ed3PreStream rs d f).length = i := by rw [hPreLen f]; omega
      rw [hSub, List.getElem?_append_left hi, List.getElem?_eq_getElem hi])
  have hSg01 : (c0SgLoopRun (List.replicate 8 0#32) c2ConstInv2Words (ed3Run rs).sgMats).2 =
        (ed3Run rs).d20 ∧
      (c1SgLoopRun c1Phase4FInitWords ((ed3Run rs).zf ++ [0#32]) (ed3Run rs).sgMats).2 =
        ((ed3Run rs).fSign, (ed3Run rs).sgNexts) := by
    rw [hzfEq, hsgMEq, hsgNEq, hd20Eq, hfSignEq]
    exact ed3SgRun_c0_c1 19 (-1#32) (List.replicate 8 0#32) c2ConstInv2Words c1Phase4FInitWords
      (c2FoldZWords (ed3Run rs).zFin ++ [0#32])
  have hSg2 : (c2SgLoopRun (-1#32) (-19#32) ((ed3Run rs).zf.getD 0 0#32) (ed3Run rs).sgNexts).2 =
      (ed3Run rs).sgMats := by
    rw [hzfEq, hsgMEq, hsgNEq]; exact hSgCorr.2.2.1
  have hzInvEq' : (ed3Run rs).zInv = c0CnegWords (ed3Run rs).fSign (feFreeze8 (ed3Run rs).d20) := by
    rw [hzInvEq, hd20Eq, hfSignEq]
  dsimp only [d, c0MaddCoreOut] at hm0LoEq
  dsimp only [d, c1MaddCoreOut] at hm1LoEq
  dsimp only [d] at hfLoEq hgLoEq
  dsimp only [d, x21, y21, z21] at hCombM'
  rcases c with ⟨cv, hcv⟩
  match cv, hcv with
  | 0, h0 =>
    rw [show (⟨0, h0⟩ : Fin 3) = 0 from rfl, ed3CoreTrace_0]
    exact ed3_ioOfTrace_matches_c0 rs hrLen (ed3Run rs) sl hcl hymx hypx heI hx2I hy2I hm0 hm1
      hfL hsgML hzInvL hyOutL houtL hymxEq heInitEq hzInvEq' houtEq hCombM'.1 hCombM'.2.2.2.1
      hSg01.1 hm0LoEq
  | 1, h1 =>
    rw [show (⟨1, h1⟩ : Fin 3) = 1 from rfl, ed3CoreTrace_1]
    exact ed3_ioOfTrace_matches_c1 rs hrLen (ed3Run rs) sl hcl hymx hypx hhI hx2I hy2I hm0 hm1
      hgL hzfL hsgML hzInvL hyOutL hbEq hCmdHiEq hCmdLoEq hypxEq hhInitEq hyOutEq hCombM'.2.1
      hCombM'.2.2.2.2.1 hSg01.2 hm1LoEq
  | 2, h2 =>
    rw [show (⟨2, h2⟩ : Fin 3) = 2 from rfl, ed3CoreTrace_2]
    exact ed3_ioOfTrace_matches_c2 rs (ed3Run rs) sl heI hhI hx2I hy2I hfL hgL hzfL hsgNL
      hzfEq hx2InitEq hy2InitEq hCombM'.2.2.1 hCombM'.2.2.2.2.2 hfLoEq hgLoEq hSg2

/-! ## 6. Exported Kahn Process Network Invariants, Schedule, & Universal Deadlock-Freedom -/

theorem ed3IoInv_eq (rs : List (BitVec 32)) (hr : rs.length = 8)
    (q : Nat × Nat × Nat) (sh₁ sh₂ : BioSharedState)
    (hEq : SharedCommStateEq sh₁ sh₂) (hInv : ed3IoInv rs q sh₁) :
    ed3IoInv rs q sh₂ :=
  (ed3PeriodicSkel.sound ed3Sk0 ed3Sk1 ed3Sk2 ed3Cert3 ed3Sk_match_cert ed3PeriodicSkel_cert
    21 (by decide) (ed3Streams rs) (fun c => ioOfTrace (ed3CoreTrace rs c))
    (ed3_ioOfTrace_matches_skel rs hr)).1 q sh₁ sh₂ hEq hInv

private theorem ed3SharedSlice_init (rs : List (BitVec 32)) (hr : rs.length = 8)
    {imemPred : Vec4 Imem → Prop} {bio0 : BioSystem}
    (hReady : CryptoBioReadyState 7#4 imemPred bio0) :
    SharedSliceMatch (ed3Streams rs) (fun _ => 0) (fun f => ed3PeriodicSkel.initPush.get f)
      (fun _ => false) (feedEdBaseInputs rs bio0).shared := by
  have hF0Empty := hReady.2.2.2.1 0
  have hCap : (bio0.shared.fifos.get 0).entries.length + rs.length ≤ bioFifoDepth := by
    rw [hF0Empty, List.length_nil, hr]; decide
  have hPush := hostPushFifoWords_entries bio0 0 rs hCap
  have hEv := hostPushFifoWords_ev bio0 0 rs
  refine ⟨fun f => ?_, ?_, ?_⟩
  · have hFDisj : f = 0 ∨ f = 1 ∨ f = 2 ∨ f = 3 := by
      rcases f with ⟨fn, hfn⟩
      match fn, hfn with
      | 0, _ => exact .inl rfl
      | 1, _ => exact .inr (.inl rfl)
      | 2, _ => exact .inr (.inr (.inl rfl))
      | 3, _ => exact .inr (.inr (.inr rfl))
    rcases hFDisj with rfl | rfl | rfl | rfl
    · have hLen0 : 8 ≤ (ed3Streams rs 0).length := by
        dsimp only [ed3Streams, ed3StreamsOf, ed3PreStream]
        simp only [List.length_append, List.length_map, hr]; omega
      have hTake0 : ((ed3Streams rs 0).drop 0).take 8 = rs.map some := by
        dsimp only [ed3Streams, ed3StreamsOf, ed3PreStream]
        simp only [List.drop_zero, List.map_append, List.append_assoc,
          List.take_append_of_le_length (by simp [hr] : 8 ≤ (rs.map some).length),
          List.take_of_length_le (by simp [hr] : (rs.map some).length ≤ 8)]
      rw [ed3Sk_initPush]
      refine ⟨by decide, hLen0, ?_⟩
      dsimp only [feedEdBaseInputs]
      rw [show (⟨0, by decide⟩ : FifoId) = 0 from rfl, hPush.1, hF0Empty, List.nil_append,
        show (⟨8, 0, 0, 0⟩ : Vec4 Nat).get 0 - 0 = 8 from rfl, hTake0]
      have hLM : ∀ xs : List (BitVec 32), ListMatchOpt xs (xs.map some) := fun xs => by
        induction xs with
        | nil => trivial
        | cons _ _ ih => exact ⟨rfl, ih⟩
      exact hLM rs
    · rw [ed3Sk_initPush]
      refine ⟨Nat.le_refl _, Nat.zero_le _, ?_⟩
      dsimp only [feedEdBaseInputs]
      rw [show (⟨0, by decide⟩ : FifoId) = 0 from rfl, hPush.2.1 1 (by decide), hReady.2.2.2.1 1]
      exact trivial
    · rw [ed3Sk_initPush]
      refine ⟨Nat.le_refl _, Nat.zero_le _, ?_⟩
      dsimp only [feedEdBaseInputs]
      rw [show (⟨0, by decide⟩ : FifoId) = 0 from rfl, hPush.2.1 2 (by decide), hReady.2.2.2.1 2]
      exact trivial
    · rw [ed3Sk_initPush]
      refine ⟨Nat.le_refl _, Nat.zero_le _, ?_⟩
      dsimp only [feedEdBaseInputs]
      rw [show (⟨0, by decide⟩ : FifoId) = 0 from rfl, hPush.2.1 3 (by decide), hReady.2.2.2.1 3]
      exact trivial
  · rw [show (feedEdBaseInputs rs bio0).shared.eventBits = bio0.shared.eventBits from hEv.1,
      hReady.2.2.2.2.1, evBitsOfFlags_zero]
  · rw [show (feedEdBaseInputs rs bio0).shared.fifoEvents = bio0.shared.fifoEvents from hEv.2,
      hReady.2.2.2.2.2.1]

theorem ed3IoInv_init (rs : List (BitVec 32)) (hr : rs.length = 8)
    {imemPred : Vec4 Imem → Prop} {bio0 : BioSystem}
    (hReady : CryptoBioReadyState 7#4 imemPred bio0) :
    ed3IoInv rs (0, 0, 0) (feedEdBaseInputs rs bio0).shared :=
  (ed3PeriodicSkel.sound ed3Sk0 ed3Sk1 ed3Sk2 ed3Cert3 ed3Sk_match_cert ed3PeriodicSkel_cert
    21 (by decide) (ed3Streams rs) (fun c => ioOfTrace (ed3CoreTrace rs c))
    (ed3_ioOfTrace_matches_skel rs hr)).2.1 _ (ed3SharedSlice_init rs hr hReady)

theorem ed3IoInv_step (rs : List (BitVec 32)) (hr : rs.length = 8) :
    IoStepOk (fun c => ioOfTrace (ed3CoreTrace rs c)) (ed3IoInv rs) :=
  (ed3PeriodicSkel.sound ed3Sk0 ed3Sk1 ed3Sk2 ed3Cert3 ed3Sk_match_cert ed3PeriodicSkel_cert
    21 (by decide) (ed3Streams rs) (fun c => ioOfTrace (ed3CoreTrace rs c))
    (ed3_ioOfTrace_matches_skel rs hr)).2.2.1

theorem ed3IoSched_unblocked (rs : List (BitVec 32)) (hr : rs.length = 8) :
    IoSchedUnblocked (fun c => ioOfTrace (ed3CoreTrace rs c)) (ed3IoInv rs)
      ed3IoSched (0, 0, 0) :=
  (ed3PeriodicSkel.sound ed3Sk0 ed3Sk1 ed3Sk2 ed3Cert3 ed3Sk_match_cert ed3PeriodicSkel_cert
    21 (by decide) (ed3Streams rs) (fun c => ioOfTrace (ed3CoreTrace rs c))
    (ed3_ioOfTrace_matches_skel rs hr)).2.2.2.1

theorem ed3IoSched_end (rs : List (BitVec 32)) (hr : rs.length = 8) (c : Fin 3) :
    progGet (schedProgress ed3IoSched (0, 0, 0)) c = (ioOfTrace (ed3CoreTrace rs c)).length :=
  (ed3PeriodicSkel.sound ed3Sk0 ed3Sk1 ed3Sk2 ed3Cert3 ed3Sk_match_cert ed3PeriodicSkel_cert
    21 (by decide) (ed3Streams rs) (fun c => ioOfTrace (ed3CoreTrace rs c))
    (ed3_ioOfTrace_matches_skel rs hr)).2.2.2.2.1 c

set_option maxRecDepth 2048 in
private theorem ed3_end_counts :
    let qEnd := (ed3PeriodicSkel.lenN 21 0, ed3PeriodicSkel.lenN 21 1, ed3PeriodicSkel.lenN 21 2)
    ed3PeriodicSkel.totPo 21 qEnd 2 = 1070 ∧
    ed3PeriodicSkel.totPu 21 qEnd 2 = 1078 ∧
    ed3PeriodicSkel.totPo 21 qEnd 3 = 1201 ∧
    ed3PeriodicSkel.totPu 21 qEnd 3 = 1202 := by
  have F := unpackCertFacts ed3PeriodicSkel ed3Sk0 ed3Sk1 ed3Sk2 ed3Cert3 ed3Sk_match_cert
    ed3PeriodicSkel_cert
  have hTot := tot_shift_in_win ed3PeriodicSkel F (show 3 ≤ 21 by decide) 2 18 (.inr (.inr rfl))
    (Nat.le_refl _) ⟨fun h => absurd h (by decide), fun _ => rfl⟩
    (ed3PeriodicSkel.lenN 3 0) (ed3PeriodicSkel.lenN 3 1) (ed3PeriodicSkel.lenN 3 2)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hQEq : ed3PeriodicSkel.shiftTriple 18
      (ed3PeriodicSkel.lenN 3 0, ed3PeriodicSkel.lenN 3 1, ed3PeriodicSkel.lenN 3 2) =
      (ed3PeriodicSkel.lenN 21 0, ed3PeriodicSkel.lenN 21 1, ed3PeriodicSkel.lenN 21 2) := by
    decide +kernel
  rw [hQEq] at hTot
  have h2Po : ((ed3Cert3.cnt 0).get .zero (ed3PeriodicSkel.lenN 3 0)).po 2 +
      ((ed3Cert3.cnt 1).get .zero (ed3PeriodicSkel.lenN 3 1)).po 2 +
      ((ed3Cert3.cnt 2).get .zero (ed3PeriodicSkel.lenN 3 2)).po 2 +
      18 * ed3PeriodicSkel.repDeltaF.get 2 = 1070 := by decide +kernel
  have h2Pu : ed3PeriodicSkel.initPush.get 2 +
      ((ed3Cert3.cnt 0).get .zero (ed3PeriodicSkel.lenN 3 0)).pu 2 +
      ((ed3Cert3.cnt 1).get .zero (ed3PeriodicSkel.lenN 3 1)).pu 2 +
      ((ed3Cert3.cnt 2).get .zero (ed3PeriodicSkel.lenN 3 2)).pu 2 +
      18 * ed3PeriodicSkel.repDeltaF.get 2 = 1078 := by decide +kernel
  have h3Po : ((ed3Cert3.cnt 0).get .zero (ed3PeriodicSkel.lenN 3 0)).po 3 +
      ((ed3Cert3.cnt 1).get .zero (ed3PeriodicSkel.lenN 3 1)).po 3 +
      ((ed3Cert3.cnt 2).get .zero (ed3PeriodicSkel.lenN 3 2)).po 3 +
      18 * ed3PeriodicSkel.repDeltaF.get 3 = 1201 := by decide +kernel
  have h3Pu : ed3PeriodicSkel.initPush.get 3 +
      ((ed3Cert3.cnt 0).get .zero (ed3PeriodicSkel.lenN 3 0)).pu 3 +
      ((ed3Cert3.cnt 1).get .zero (ed3PeriodicSkel.lenN 3 1)).pu 3 +
      ((ed3Cert3.cnt 2).get .zero (ed3PeriodicSkel.lenN 3 2)).pu 3 +
      18 * ed3PeriodicSkel.repDeltaF.get 3 = 1202 := by decide +kernel
  exact ⟨(hTot.2.1 2).trans h2Po, (hTot.1 2).trans h2Pu,
    (hTot.2.1 3).trans h3Po, (hTot.1 3).trans h3Pu⟩

theorem ed3IoInv_done_out (rs : List (BitVec 32)) (hr : rs.length = 8)
    {q : Nat × Nat × Nat} {sh : BioSharedState}
    (hInv : ed3IoInv rs q sh) (hq0 : q.1 = (ioOfTrace (ed3CoreTrace rs 0)).length) :
    (sh.fifos.get ⟨2, by decide⟩).entries = edScalarmultBaseSpecWords rs ∧
    (edScalarmultBaseSpecWords rs).length = 8 ∧
    (sh.fifos.get ⟨3, by decide⟩).entries.length = 1 := by
  have hAll := (ed3PeriodicSkel.sound ed3Sk0 ed3Sk1 ed3Sk2 ed3Cert3 ed3Sk_match_cert
    ed3PeriodicSkel_cert 21 (by decide) (ed3Streams rs) (fun c => ioOfTrace (ed3CoreTrace rs c))
    (ed3_ioOfTrace_matches_skel rs hr)).2.2.2.2.2 q sh hInv hq0
  have hQEq : q = (ed3PeriodicSkel.lenN 21 0, ed3PeriodicSkel.lenN 21 1,
      ed3PeriodicSkel.lenN 21 2) := by
    have h0 := hAll 0; have h1 := hAll 1; have h2 := hAll 2
    rcases q with ⟨q0, q1, q2⟩
    exact Prod.ext h0 (Prod.ext h1 h2)
  subst hQEq
  have hCnt := ed3_end_counts
  dsimp only at hCnt
  have hSlice := hInv.2.2.2
  have hF3Len : (sh.fifos.get 3).entries.length = 1 := by
    have h := sharedSliceMatch_fifo_len hSlice 3
    rw [hCnt.2.2.1, hCnt.2.2.2] at h
    exact h
  have hV := ed3Run_valid_all rs hr
  rcases hV with ⟨_, _, hymx, hypx, heI, hhI, hx2I, hy2I, hm0, hm1, hfL, hgL,
    hl0, hl1, hl2, ha0, ha1, ha2, _, _, _, _, _, hsgNL, _, _, _, houtL⟩
  have hPre2 : (ed3PreStream rs (ed3Run rs) 2).length = 24 :=
    ed3PreStream_length rs hr (ed3Run rs) hymx hypx heI hhI hx2I hy2I hm0 hm1 hfL hgL 2
  have hComb2 :
      (ed3CombStreams (ed3Run rs).c0Iters (ed3Run rs).c1Iters (ed3Run rs).c2Iters 2).length
      = 1008 := by
    rw [ed3CombStreams_length _ _ _ (hl0.trans hl1.symm) (hl1.trans hl2.symm) ha0 ha1 ha2 2, hl0]
    rfl
  have hNx2 : (flatSgNexts (ed3Run rs).sgNexts).length = 38 := by
    rw [flatSgNexts_length, hsgNL]
  have hDrop2 : ((ed3Streams rs 2).drop 1070).take 8 = (ed3Run rs).outWs.map some := by
    dsimp only [ed3Streams, ed3StreamsOf, ed3PostStream]
    have hPrefLen : (ed3PreStream rs (ed3Run rs) 2 ++
        ed3CombStreams (ed3Run rs).c0Iters (ed3Run rs).c1Iters (ed3Run rs).c2Iters 2 ++
        (flatSgNexts (ed3Run rs).sgNexts).map some).length = 1070 := by
      simp only [List.length_append, List.length_map, hPre2, hComb2, hNx2]
    rw [List.map_append, ← List.append_assoc, List.drop_append,
      List.drop_eq_nil_of_le (by rw [hPrefLen]; exact Nat.le_refl _), List.nil_append, hPrefLen,
      Nat.sub_self, List.drop_zero, List.take_of_length_le (by simp [houtL])]
  have hF2Opt := (hSlice.1 2).2.2
  rw [hCnt.1, hCnt.2.1, show 1078 - 1070 = 8 from rfl, hDrop2] at hF2Opt
  have hF2Eq : (sh.fifos.get 2).entries = (ed3Run rs).outWs :=
    listMatchOpt_all_some_eq hF2Opt
  rw [show (⟨2, by decide⟩ : FifoId) = 2 from rfl, hF2Eq, ed3Run_outWords_eq_spec rs hr]
  exact ⟨rfl, edScalarmultBaseSpecWords_length rs, hF3Len⟩

/-- **Universal Arbitrary-Interleaving Deadlock-Freedom for `ed25519_3bio` (`ed3IoInv_progress`):**
At ANY reachable `ed3IoInv` state `(q, sh)` where not all 3 cores have finished their compressed
IO trace, at least one core `c : Fin 3` has its next compressed IO op unblocked in `sh`. -/
theorem ed3IoInv_progress (rs : List (BitVec 32)) (hr : rs.length = 8)
    {imemPred : Vec4 Imem → Prop} {bio0 : BioSystem}
    (hReady : CryptoBioReadyState 7#4 imemPred bio0)
    {q : Nat × Nat × Nat} {sh : BioSharedState}
    (hInv : ed3IoInv rs q sh)
    (hNotEnd : ∃ c : Fin 3, progGet q c < (ioOfTrace (ed3CoreTrace rs c)).length) :
    ∃ (c : Fin 3) (hk : progGet q c < (ioOfTrace (ed3CoreTrace rs c)).length),
      IoOpUnblocked ((ioOfTrace (ed3CoreTrace rs c))[progGet q c]'hk) sh :=
  ed3PeriodicSkel.progress ed3Sk0 ed3Sk1 ed3Sk2 ed3Cert3 ed3Sk_match_cert ed3PeriodicSkel_cert
    ed3WaitEcPinned_cert 21 (by decide) (ed3Streams rs) (fun c => ioOfTrace (ed3CoreTrace rs c))
    (ed3_ioOfTrace_matches_skel rs hr) (feedEdBaseInputs rs bio0).shared
    (ed3SharedSlice_init rs hr hReady) hInv hNotEnd

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio
