/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio.IoStream
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio.Core0SafeGcd
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio.Core1SafeGcd
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio.Core2Driver
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio.Core3Driver

/-!
# 4-Core X25519 Global FIFO Streams, Secret-Independent IO Tokens & `TokListMatch`

Constructs the global FIFO word streams `x4Stream k u : FifoId → List (Option (BitVec 32))` and
secret-independent IO token sequences `x4Toks : CoreId → List IoTok` across all 4 cores (`c0..c3`),
proving:
1. Exact `TokListMatch (x4Stream k u) (x4Toks cid) (ioOps (x4FullTr k u cid))` for all 4 cores.
2. Secret-independent `ioFlags (x4FullTr k u cid) = x4FullFlags cid`.
3. Core 0's trace ends in `(0x0f0a#32, .halt)`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa

@[expose] public section

/-! ## 1. Combined Full-Trace & Secret-Independent PC/Flag Accessors -/

/-- Unified per-core full IO trace for inputs `(k, u)`. -/
def x4FullTr (k u : List (BitVec 32)) (cid : CoreId) : List (BitVec 32 × BioIoOp) :=
  match cid.val with
  | 0 => c0FullTr k u
  | 1 => c1FullTr k u
  | 2 => c2FullTr k u
  | _ => c3FullTr k u

/-- Secret-independent PC sequence for core `cid`. -/
def x4FullPcs (cid : CoreId) : List (BitVec 32) :=
  match cid.val with
  | 0 => c0FullPcs
  | 1 => c1FullPcs
  | 2 => c2FullPcs
  | _ => c3FullPcs

/-- Secret-independent end PC for core `cid`. -/
def x4EndPc (cid : CoreId) : BitVec 32 :=
  match cid.val with
  | 0 => 0x0f0a#32
  | 1 => 0x0ec0#32
  | 2 => 0x0ef6#32
  | _ => 0x0f3c#32

/-- Secret-independent IO-op boolean mask for core `cid`. -/
def x4FullFlags (cid : CoreId) : List Bool :=
  ioFlags (x4FullTr (List.replicate 8 0#32) (List.replicate 8 0#32) cid)

/-- Rotate an 8-limb list so limb 7 comes first: `[x7, x0, x1, x2, x3, x4, x5, x6]`. -/
def rot7 (xs : List (BitVec 32)) : List (BitVec 32) :=
  [xs.getD 7 0#32, xs.getD 0 0#32, xs.getD 1 0#32, xs.getD 2 0#32,
   xs.getD 3 0#32, xs.getD 4 0#32, xs.getD 5 0#32, xs.getD 6 0#32]

/-! ## 2. Global FIFO Word Streams (`x4Stream`) -/

/-- Base global FIFO stream indices for each phase. -/
def x4BaseInit : Vec4 Nat := ⟨0, 0, 0, 0⟩
def x4BaseLad (r : Nat) : Vec4 Nat := ⟨8 + 27 * r, 16 + 35 * r, 8 + 36 * r, 8 + 44 * r⟩
def x4BaseFin : Vec4 Nat := x4BaseLad 255
def x4BaseSg0 : Vec4 Nat :=
    ⟨x4BaseFin.e0 + 16, x4BaseFin.e1 + 16, x4BaseFin.e2 + 8, x4BaseFin.e3 + 12⟩
def x4BaseSg (r : Nat) : Vec4 Nat :=
  ⟨x4BaseSg0.e0 + r, x4BaseSg0.e1 + 4 * r, x4BaseSg0.e2 + 4 * r, x4BaseSg0.e3 + 5 * r⟩
def x4BaseLast : Vec4 Nat :=
    ⟨x4BaseSg0.e0 + 19, x4BaseSg0.e1 + 76, x4BaseSg0.e2 + 76, x4BaseSg0.e3 + 91⟩

def ladStreamChunk (st : Ladder4State) (rd : Ladder4Round) (fid : FifoId) :
    List (Option (BitVec 32)) :=
  (match fid.val with
  | 0 => st.x3 ++ rot7 rd.z2s ++ rd.BB ++
      [rd.tSq.getD 5 0#32, rd.tSq.getD 6 0#32, rd.tSq.getD 7 0#32]
  | 1 => st.z3 ++ rot7 rd.x2s ++ rd.AA ++ rd.rMid
  | 2 => [rd.mask] ++ st.x2 ++ rot7 rd.z3s ++ rd.A ++ rot7 rd.CB ++
      [rd.tSq.getD 2 0#32, rd.tSq.getD 3 0#32, rd.tSq.getD 4 0#32]
  | _ => [rd.mask] ++ st.z2 ++ rot7 rd.x3s ++ rd.B ++ rot7 rd.DA ++ rd.rHi).map some

def ladLoopStream (k' u' : List (BitVec 32)) :
    Nat → Ladder4State → FifoId → List (Option (BitVec 32))
  | 0, _, _ => []
  | n + 1, st, fid =>
    let rd := ladder4Round u' (scalarBitMask k' n) st
    ladStreamChunk st rd fid ++ ladLoopStream k' u' n rd.next fid

def finStreamChunk (st255 : Ladder4State) (z2f z2fr : List (BitVec 32)) (fid : FifoId) :
    List (Option (BitVec 32)) :=
  (match fid.val with
  | 0 => st255.x3 ++ z2f
  | 1 => st255.z3 ++ z2fr
  | 2 => st255.x2
  | _ => st255.z2 ++ [0xffffffed#32, 0xffffffff#32, z2fr.getD 0 0#32, z2fr.getD 1 0#32]).map some

def sgRoundStreamChunk (r : Nat) (rd : Sg4Round) (fid : FifoId) : List (Option (BitVec 32)) :=
  (match fid.val with
  | 0 => [rd.fNew0]
  | 1 => [rd.u, rd.v, rd.q, rd.rr]
  | 2 => [rd.q, rd.rr, rd.u, rd.v]
  | _ => [rd.gNew0] ++
      if r < 18 then
        [rd.next.f.getD 0 0#32, rd.next.f.getD 1 0#32,
         rd.next.g.getD 0 0#32, rd.next.g.getD 1 0#32]
      else []).map some

def sgLoopStream (z2fr : List (BitVec 32)) : Nat → FifoId → List (Option (BitVec 32))
  | 0, _ => []
  | r + 1, fid =>
    let st := sg4Run z2fr r
    sgLoopStream z2fr r fid ++ sgRoundStreamChunk r (sg4Step r st) fid

def lastStreamChunk (k u : List (BitVec 32)) (fid : FifoId) : List (Option (BitVec 32)) :=
  let k' := clampK4 k
  let u' := clearU4 u
  let z2fr := feFreeze8 (ladder4FinalZ2 k' u')
  let st := sg4Run z2fr 19
  let ds := divstepsN_bv32 2 st.m (st.f.getD 0 0#32) (st.g.getD 0 0#32)
  let sf := sg4Final z2fr
  let dInv := condNeg8 (feFreeze8 sf.2) (sf.1.sshiftRight 31)
  match fid.val with
  | 0 => some sf.1 :: dInv.map some
  | 1 => [some ds.2.1, some ds.2.2.1]
  | 2 => some ds.2.1 :: some ds.2.2.1 :: (protocol4Out k u).map some
  | _ => sf.2.map some ++ [none]

/-- Complete global FIFO word stream for `x25519_4bio` on inputs `(k, u)`. -/
def x4Stream (k u : List (BitVec 32)) (fid : FifoId) : List (Option (BitVec 32)) :=
  let k' := clampK4 k
  let u' := clearU4 u
  let st255 := ladder4After255 k' u'
  let z2f := ladder4FinalZ2 k' u'
  let z2fr := feFreeze8 z2f
  let initS : List (Option (BitVec 32)) :=
    (match fid.val with
    | 0 => k
    | 1 => u ++ k'
    | 2 => u'
    | _ => u').map some
  initS ++ ladLoopStream k' u' 255 (ladder4Init u') fid ++
    finStreamChunk st255 z2f z2fr fid ++ sgLoopStream z2fr 19 fid ++ lastStreamChunk k u fid

/-! ## 3. Secret-Independent IO Token Builders (`x4Toks`) -/

def pushRange (fid : FifoId) (base n : Nat) : List IoTok :=
  (List.range n).map fun i => .push fid (base + i)

def popRange (fid : FifoId) (base n : Nat) : List IoTok :=
  (List.range n).map fun i => .pop fid (base + i)

def altPushPop (pf gf : FifoId) (pb gb n : Nat) : List IoTok :=
  ((List.range n).map fun i => [IoTok.push pf (pb + i), IoTok.pop gf (gb + i)]).flatten

def altPopPush (gf pf : FifoId) (gb pb n : Nat) : List IoTok :=
  ((List.range n).map fun i => [IoTok.pop gf (gb + i), IoTok.push pf (pb + i)]).flatten

def initToks (cid : CoreId) : List IoTok :=
  match cid.val with
  | 0 =>
    ((List.range 8).map fun i => [IoTok.pop 0 i, IoTok.pop 1 i]).flatten ++
    [.evSet 1#24] ++
    ((List.range 8).map fun i => [IoTok.push 2 i, IoTok.push 3 i]).flatten ++
    pushRange 1 8 8
  | 1 => [.evWait 1#32] ++ popRange 1 8 8
  | 2 => popRange 2 0 8
  | _ => popRange 3 0 8

/-- Single ladder-round token template for iteration `iter` at FIFO base `b`. -/
def ladRoundToks (iter : Nat) (b : Vec4 Nat) (cid : CoreId) : List IoTok :=
  match cid.val with
  | 0 =>
    [.push 2 b.e2] ++
    altPushPop 2 0 (b.e2 + 1) b.e0 8 ++
    [.evSet (c0CswapDoneMask iter), .pop 0 (b.e0 + 8), .push 1 (b.e1 + 8)] ++
    altPushPop 1 0 (b.e1 + 9) (b.e0 + 9) 7 ++
    [.evWait (c0X3WaitMask iter)] ++
    pushRange 2 (b.e2 + 17) 8 ++
    pushRange 1 (b.e1 + 16) 8 ++
    popRange 0 (b.e0 + 16) 8 ++
    popRange 0 (b.e0 + 24) 3 ++
    pushRange 3 (b.e3 + 33) 11 ++
    [.evWait (c0BarWaitMask iter)]
  | 1 =>
    [.push 3 b.e3] ++
    altPushPop 3 1 (b.e3 + 1) b.e1 8 ++
    [.evWait (c1CswapWaitMask iter)] ++
    altPushPop 0 1 (b.e0 + 8) (b.e1 + 8) 8 ++
    [.evWait (c1X3WaitMask iter)] ++
    pushRange 3 (b.e3 + 17) 8 ++
    pushRange 0 (b.e0 + 16) 8 ++
    popRange 1 (b.e1 + 16) 8 ++
    [.evSet (c1AaDoneMask iter), .evWait (c1BarWaitMask iter)]
  | 2 =>
    [.pop 2 b.e2] ++
    altPushPop 0 2 b.e0 (b.e2 + 1) 8 ++
    [.pop 2 (b.e2 + 9), .push 3 (b.e3 + 9)] ++
    altPushPop 3 2 (b.e3 + 10) (b.e2 + 10) 7 ++
    popRange 2 (b.e2 + 17) 8 ++
    [.evWait (c2AaWaitMask iter)] ++
    altPushPop 3 2 (b.e3 + 25) (b.e2 + 25) 8 ++
    popRange 2 (b.e2 + 33) 3 ++
    pushRange 1 (b.e1 + 24) 11 ++
    [.evWait (c2BarWaitMask iter)]
  | _ =>
    [.pop 3 b.e3] ++
    altPushPop 1 3 b.e1 (b.e3 + 1) 8 ++
    [.evWait (c3CswapWaitMask iter)] ++
    altPushPop 2 3 (b.e2 + 9) (b.e3 + 9) 8 ++
    [.evSet (c3X3DoneMask iter)] ++
    popRange 3 (b.e3 + 17) 8 ++
    [.pop 3 (b.e3 + 25), .push 2 (b.e2 + 25)] ++
    altPushPop 2 3 (b.e2 + 26) (b.e3 + 26) 7 ++
    pushRange 2 (b.e2 + 33) 3 ++
    pushRange 0 (b.e0 + 24) 3 ++
    [.pop 1 (b.e1 + 24), .pop 1 (b.e1 + 25), .pop 1 (b.e1 + 26),
     .pop 1 (b.e1 + 27), .pop 3 (b.e3 + 33),
     .pop 1 (b.e1 + 28), .pop 3 (b.e3 + 34),
     .pop 1 (b.e1 + 29), .pop 3 (b.e3 + 35),
     .pop 1 (b.e1 + 30), .pop 3 (b.e3 + 36),
     .pop 1 (b.e1 + 31), .pop 3 (b.e3 + 37),
     .pop 1 (b.e1 + 32), .pop 3 (b.e3 + 38),
     .pop 1 (b.e1 + 33), .pop 3 (b.e3 + 39),
     .pop 1 (b.e1 + 34), .pop 3 (b.e3 + 40),
     .pop 3 (b.e3 + 41), .pop 3 (b.e3 + 42), .pop 3 (b.e3 + 43),
     .evClr (c3ClrMask iter), .evSet (c3BarrierMask iter)]

def ladLoopToks : Nat → Nat → CoreId → List IoTok
  | 0, _, _ => []
  | n + 1, r, cid => ladRoundToks n (x4BaseLad r) cid ++ ladLoopToks n (r + 1) cid

def finInitToks (cid : CoreId) : List IoTok :=
  let b := x4BaseFin
  match cid.val with
  | 0 =>
    altPushPop 2 0 b.e2 b.e0 8 ++
    [.evClr 128#24, .evSet 1024#24] ++
    popRange 0 (b.e0 + 8) 8 ++
    pushRange 1 (b.e1 + 8) 8
  | 1 =>
    altPushPop 3 1 b.e3 b.e1 8 ++
    [.evWait 1024#32] ++
    pushRange 0 (b.e0 + 8) 8 ++
    popRange 1 (b.e1 + 8) 8 ++
    pushRange 3 (b.e3 + 8) 4 ++
    [.evSet 256#24]
  | 2 => altPushPop 0 2 b.e0 b.e2 8
  | _ => altPopPush 3 1 b.e3 b.e1 8

def sgRoundToks (r : Nat) (cid : CoreId) : List IoTok :=
  let b := x4BaseSg r
  match cid.val with
  | 0 =>
    [.push 1 b.e1, .push 1 (b.e1 + 1), .push 2 b.e2, .push 2 (b.e2 + 1),
     .push 1 (b.e1 + 2), .push 1 (b.e1 + 3), .push 2 (b.e2 + 2), .push 2 (b.e2 + 3),
     .pop 0 b.e0, .evWait 512#32, .evClr 512#24, .pop 3 b.e3, .evSet 128#24]
  | 1 =>
    [.pop 1 b.e1, .pop 1 (b.e1 + 1), .push 0 b.e0, .pop 1 (b.e1 + 2), .pop 1 (b.e1 + 3),
     .evWait 128#32, .evClr 128#24] ++
    if r < 18 then pushRange 3 (b.e3 + 1) 4 ++ [.evSet 256#24] else []
  | 2 =>
    [.evWait 256#32, .evClr 256#24] ++
    popRange 3 (b.e3 - 4) 4 ++
    [.pop 2 b.e2, .pop 2 (b.e2 + 1), .push 3 b.e3, .evSet 512#24,
     .pop 2 (b.e2 + 2), .pop 2 (b.e2 + 3)]
  | _ => []

def sgLoopToks : Nat → CoreId → List IoTok
  | 0, _ => []
  | r + 1, cid => sgLoopToks r cid ++ sgRoundToks r cid

def sgLastToks (cid : CoreId) : List IoTok :=
  let b := x4BaseLast
  match cid.val with
  | 0 =>
    [.push 1 b.e1, .push 1 (b.e1 + 1), .push 2 b.e2, .push 2 (b.e2 + 1), .pop 0 b.e0] ++
    popRange 3 b.e3 8 ++
    pushRange 0 (b.e0 + 1) 8 ++
    popRange 0 (b.e0 + 1) 8 ++
    pushRange 2 (b.e2 + 2) 8 ++
    [.pushAny 3 (b.e3 + 8), .halt]
  | 1 => [.pop 1 b.e1, .pop 1 (b.e1 + 1), .push 0 b.e0]
  | 2 => [.pop 2 b.e2, .pop 2 (b.e2 + 1)] ++ pushRange 3 b.e3 8
  | _ => []

/-- Complete secret-independent IO token sequence for core `cid`. -/
def x4Toks (cid : CoreId) : List IoTok :=
  initToks cid ++ ladLoopToks 255 0 cid ++ finInitToks cid ++ sgLoopToks 19 cid ++ sgLastToks cid

end

/-! ## 4. Pure Subroutine `ioOps` & `ioFlags` Lemmas -/

private theorem ioOps_pure_map {α : Type} (f : α → BitVec 32) (l : List α) :
    ioOps (l.map fun a => (f a, BioIoOp.pure)) = [] := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simp [ioOps, isIoOp]

private theorem ioOps_replicate_pure (n : Nat) (tr : List (BitVec 32 × BioIoOp))
    (h : ioOps tr = []) : ioOps (List.replicate n tr).flatten = [] := by
  induction n with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ, List.flatten_cons, ioOps_append, h, ih]; rfl

private theorem ioOps_reduce512Tr (base : Nat) : ioOps (reduce512Tr base) = [] := by
  unfold reduce512Tr; exact ioOps_pure_map _ _

private theorem ioOps_feSqrBodyTr (base : Nat) : ioOps (feSqrBodyTr base) = [] := by
  unfold feSqrBodyTr; exact ioOps_pure_map _ _

private theorem ioOps_feSqr012Tr (cid : CoreId) : ioOps (feSqr012Tr cid) = [] := by
  unfold feSqr012Tr
  simp only [ioOps_append, ioOps_purePcs, ioOps_feSqrBodyTr, ioOps_reduce512Tr, List.append_nil]

private theorem ioOps_p1Loop7Tr (base : Nat) : ioOps (p1Loop7Tr base) = [] := by
  unfold p1Loop7Tr p1Step3Tr
  simp only [ioOps_append, ioOps_pure_map, List.append_nil]; rfl

private theorem ioOps_p2Loop7Tr (base : Nat) : ioOps (p2Loop7Tr base) = [] := by
  unfold p2Loop7Tr p2Step3Tr
  simp only [ioOps_append, ioOps_pure_map, List.append_nil]; rfl

private theorem ioOps_p1Loop8Tr (base : Nat) : ioOps (p1Loop8Tr base) = [] := by
  unfold p1Loop8Tr p1Step4Tr
  simp only [ioOps_append, ioOps_pure_map, List.append_nil]; rfl

private theorem ioOps_p2Loop8Tr (base : Nat) : ioOps (p2Loop8Tr base) = [] := by
  unfold p2Loop8Tr p2Step4Tr
  simp only [ioOps_append, ioOps_pure_map, List.append_nil]; rfl

private theorem ioOps_c1FeMulTr : ioOps c1FeMulTr = [] := by
  unfold c1FeMulTr
  simp only [ioOps_append, ioOps_purePcs, ioOps_p1Loop8Tr, ioOps_p2Loop8Tr, ioOps_reduce512Tr,
    List.append_nil]

private theorem ioOps_c1FeSubTr : ioOps c1FeSubTr = [] := by
  unfold c1FeSubTr
  simp only [ioOps_append, ioOps_purePcs, List.append_nil]

private theorem ioOps_c1FeMaddA24Tr : ioOps c1FeMaddA24Tr = [] := by
  unfold c1FeMaddA24Tr
  simp only [ioOps_append, ioOps_purePcs, List.append_nil]

private theorem ioOps_c3Reduce512Tr : ioOps c3Reduce512Tr = [] := by
  unfold c3Reduce512Tr; exact ioOps_purePcs _

private theorem ioOps_c0FeFreezeTr : ioOps c0FeFreezeTr = [] := by
  unfold c0FeFreezeTr
  simp only [ioOps_append, ioOps_purePcs, ioOps_replicate_pure _ _ (ioOps_purePcs _),
    List.append_nil]

private theorem ioOps_c0InitPTr : ioOps c0InitPTr = [] := by
  unfold c0InitPTr
  simp only [ioOps_append, ioOps_purePcs, ioOps_replicate_pure _ _ (ioOps_purePcs _),
    List.append_nil]

private theorem ioOps_c0DivstepsNTr (n : Nat) : ioOps (c0DivstepsNTr n) = [] := by
  have hblk : ioOps c0SwarBlockTr = [] := by
    unfold c0SwarBlockTr c0SwarStepTr
    simp only [ioOps_append, ioOps_purePcs, List.append_nil]
  have hhalf : ioOps (c0SwarHalfTr n) = [] := by
    unfold c0SwarHalfTr
    simp only [ioOps_append, ioOps_purePcs, ioOps_replicate_pure _ _ hblk, List.append_nil]
  unfold c0DivstepsNTr
  simp only [ioOps_append, ioOps_purePcs, hhalf, List.append_nil]

private theorem ioOps_c1SgUpdateFgTr (nU : Nat) : ioOps (c1SgUpdateFgTr nU) = [] := by
  unfold c1SgUpdateFgTr
  have hiter : ∀ a b c : List (BitVec 32), ioOps (purePcs a ++ purePcs b ++ purePcs c) = [] := by
    intro a b c; simp only [ioOps_append, ioOps_purePcs, List.append_nil]
  simp only [ioOps_append, ioOps_purePcs, ioOps_replicate_pure _ _ (hiter _ _ _), List.append_nil]

private theorem ioOps_c2SgUpdateDeTr : ioOps c2SgUpdateDeTr = [] := by
  unfold c2SgUpdateDeTr
  simp only [ioOps_append, ioOps_purePcs, ioOps_replicate_pure _ _ (ioOps_purePcs _),
    List.append_nil]

private theorem ioOps_cswap2xTr (pc : Nat) (pf gf : FifoId) (a b : List (BitVec 32))
    (ha : a.length = 8) (hb : b.length = 8) :
    ioOps (cswap2xTr pc pf gf a b) =
      (List.zipWith (fun x y => [BioIoOp.fifoPush pf x, BioIoOp.fifoPop gf y]) a b).flatten := by
  match a, ha, b, hb with
  | [_, _, _, _, _, _, _, _], _, [_, _, _, _, _, _, _, _], _ => rfl

private theorem ioOps_c2Cswap8Tr (x3 x2 : List (BitVec 32)) (h3 : x3.length = 8) (h2 : x2.length =
    8) :
    ioOps (c2Cswap8Tr x3 x2) =
      (List.zipWith (fun x y => [BioIoOp.fifoPush 0 x, BioIoOp.fifoPop 2 y]) x3 x2).flatten := by
  match x3, h3, x2, h2 with
  | [_, _, _, _, _, _, _, _], _, [_, _, _, _, _, _, _, _], _ => rfl

private theorem ioOps_c0FeAddX16HeadTr (x2 z2 a : List (BitVec 32)) (evM : BitVec 32)
    (hx : x2.length = 8) (hz : z2.length = 8) (ha : a.length = 8) :
    ioOps (c0FeAddX16HeadTr x2 z2 a evM) =
      [.fifoPop 0 (z2.getD 7 0#32), .fifoPush 1 (x2.getD 7 0#32),
       .fifoPush 1 (x2.getD 0 0#32), .fifoPop 0 (z2.getD 0 0#32),
       .fifoPush 1 (x2.getD 1 0#32), .fifoPop 0 (z2.getD 1 0#32),
       .fifoPush 1 (x2.getD 2 0#32), .fifoPop 0 (z2.getD 2 0#32),
       .fifoPush 1 (x2.getD 3 0#32), .fifoPop 0 (z2.getD 3 0#32),
       .fifoPush 1 (x2.getD 4 0#32), .fifoPop 0 (z2.getD 4 0#32),
       .fifoPush 1 (x2.getD 5 0#32), .fifoPop 0 (z2.getD 5 0#32),
       .fifoPush 1 (x2.getD 6 0#32), .fifoPop 0 (z2.getD 6 0#32),
       .evWait evM] ++ a.map (.fifoPush 2) := by
  match x2, hx, z2, hz, a, ha with
  | [_, _, _, _, _, _, _, _], _, [_, _, _, _, _, _, _, _], _, [_, _, _, _, _, _, _, _], _ => rfl

private theorem ioOps_c1FeSubX17HeadTr (x2 z2 b : List (BitVec 32)) (evM : BitVec 32)
    (hx : x2.length = 8) (hz : z2.length = 8) (hb : b.length = 8) :
    ioOps (c1FeSubX17HeadTr x2 z2 b evM) =
      [.fifoPush 0 (z2.getD 7 0#32), .fifoPop 1 (x2.getD 7 0#32),
       .fifoPush 0 (z2.getD 0 0#32), .fifoPop 1 (x2.getD 0 0#32),
       .fifoPush 0 (z2.getD 1 0#32), .fifoPop 1 (x2.getD 1 0#32),
       .fifoPush 0 (z2.getD 2 0#32), .fifoPop 1 (x2.getD 2 0#32),
       .fifoPush 0 (z2.getD 3 0#32), .fifoPop 1 (x2.getD 3 0#32),
       .fifoPush 0 (z2.getD 4 0#32), .fifoPop 1 (x2.getD 4 0#32),
       .fifoPush 0 (z2.getD 5 0#32), .fifoPop 1 (x2.getD 5 0#32),
       .fifoPush 0 (z2.getD 6 0#32), .fifoPop 1 (x2.getD 6 0#32),
       .evWait evM] ++ b.map (.fifoPush 3) := by
  match x2, hx, z2, hz, b, hb with
  | [_, _, _, _, _, _, _, _], _, [_, _, _, _, _, _, _, _], _, [_, _, _, _, _, _, _, _], _ => rfl

private theorem ioOps_c2FeSubX18BTr (a b : List (BitVec 32)) (ha : a.length = 8) (hb : b.length =
    8) :
    ioOps (c2FeSubX18BTr a b) =
      [.fifoPop 2 (b.getD 7 0#32), .fifoPush 3 (a.getD 7 0#32),
       .fifoPush 3 (a.getD 0 0#32), .fifoPop 2 (b.getD 0 0#32),
       .fifoPush 3 (a.getD 1 0#32), .fifoPop 2 (b.getD 1 0#32),
       .fifoPush 3 (a.getD 2 0#32), .fifoPop 2 (b.getD 2 0#32),
       .fifoPush 3 (a.getD 3 0#32), .fifoPop 2 (b.getD 3 0#32),
       .fifoPush 3 (a.getD 4 0#32), .fifoPop 2 (b.getD 4 0#32),
       .fifoPush 3 (a.getD 5 0#32), .fifoPop 2 (b.getD 5 0#32),
       .fifoPush 3 (a.getD 6 0#32), .fifoPop 2 (b.getD 6 0#32)] := by
  match a, ha, b, hb with
  | [_, _, _, _, _, _, _, _], _, [_, _, _, _, _, _, _, _], _ => rfl

private theorem ioOps_c3FeAddX19Tr (b a : List (BitVec 32)) (evB : BitVec 24)
    (hb : b.length = 8) (ha : a.length = 8) :
    ioOps (c3FeAddX19Tr b a evB) =
      [.fifoPush 2 (b.getD 7 0#32), .fifoPop 3 (a.getD 7 0#32),
       .fifoPush 2 (b.getD 0 0#32), .fifoPop 3 (a.getD 0 0#32),
       .fifoPush 2 (b.getD 1 0#32), .fifoPop 3 (a.getD 1 0#32),
       .fifoPush 2 (b.getD 2 0#32), .fifoPop 3 (a.getD 2 0#32),
       .fifoPush 2 (b.getD 3 0#32), .fifoPop 3 (a.getD 3 0#32),
       .fifoPush 2 (b.getD 4 0#32), .fifoPop 3 (a.getD 4 0#32),
       .fifoPush 2 (b.getD 5 0#32), .fifoPop 3 (a.getD 5 0#32),
       .fifoPush 2 (b.getD 6 0#32), .fifoPop 3 (a.getD 6 0#32),
       .evSet evB] := by
  match b, hb, a, ha with
  | [_, _, _, _, _, _, _, _], _, [_, _, _, _, _, _, _, _], _ => rfl

private theorem ioOps_c2FeAddX18HeadTr (da cb : List (BitVec 32))
    (ha : da.length = 8) (hb : cb.length = 8) :
    ioOps (c2FeAddX18HeadTr da cb) =
      [.fifoPush 3 (da.getD 7 0#32), .fifoPop 2 (cb.getD 7 0#32),
       .fifoPush 3 (da.getD 0 0#32), .fifoPop 2 (cb.getD 0 0#32),
       .fifoPush 3 (da.getD 1 0#32), .fifoPop 2 (cb.getD 1 0#32),
       .fifoPush 3 (da.getD 2 0#32), .fifoPop 2 (cb.getD 2 0#32),
       .fifoPush 3 (da.getD 3 0#32), .fifoPop 2 (cb.getD 3 0#32),
       .fifoPush 3 (da.getD 4 0#32), .fifoPop 2 (cb.getD 4 0#32),
       .fifoPush 3 (da.getD 5 0#32), .fifoPop 2 (cb.getD 5 0#32),
       .fifoPush 3 (da.getD 6 0#32), .fifoPop 2 (cb.getD 6 0#32)] := by
  match da, ha, cb, hb with
  | [_, _, _, _, _, _, _, _], _, [_, _, _, _, _, _, _, _], _ => rfl

private theorem ioOps_c3FeSubX19AHeadTr (da cb : List (BitVec 32))
    (ha : da.length = 8) (hb : cb.length = 8) :
    ioOps (c3FeSubX19AHeadTr da cb) =
      [.fifoPop 3 (da.getD 7 0#32), .fifoPush 2 (cb.getD 7 0#32),
       .fifoPush 2 (cb.getD 0 0#32), .fifoPop 3 (da.getD 0 0#32),
       .fifoPush 2 (cb.getD 1 0#32), .fifoPop 3 (da.getD 1 0#32),
       .fifoPush 2 (cb.getD 2 0#32), .fifoPop 3 (da.getD 2 0#32),
       .fifoPush 2 (cb.getD 3 0#32), .fifoPop 3 (da.getD 3 0#32),
       .fifoPush 2 (cb.getD 4 0#32), .fifoPop 3 (da.getD 4 0#32),
       .fifoPush 2 (cb.getD 5 0#32), .fifoPop 3 (da.getD 5 0#32),
       .fifoPush 2 (cb.getD 6 0#32), .fifoPop 3 (da.getD 6 0#32)] := by
  match da, ha, cb, hb with
  | [_, _, _, _, _, _, _, _], _, [_, _, _, _, _, _, _, _], _ => rfl

private theorem ioOps_c0FeMulTr (a : List (BitVec 32)) (ha : a.length = 8) :
    ioOps (c0FeMulTr a) = a.map (.fifoPop 0) := by
  match a, ha with
  | [_, _, _, _, _, _, _, _], _ =>
    unfold c0FeMulTr
    simp only [ioOps_append, ioOps_purePcs, ioOps_p2Loop7Tr, ioOps_reduce512Tr, List.append_nil]
    rfl

private theorem ioOps_c2FeMulTr (a : List (BitVec 32)) (ha : a.length = 8) :
    ioOps (c2FeMulTr a) = a.map (.fifoPop 2) := by
  match a, ha with
  | [_, _, _, _, _, _, _, _], _ =>
    unfold c2FeMulTr
    simp only [ioOps_append, ioOps_purePcs, ioOps_pure_map, ioOps_p1Loop7Tr, ioOps_p2Loop7Tr,
      ioOps_reduce512Tr, List.append_nil]; rfl

private theorem ioOps_c3FeMulTr (a : List (BitVec 32)) (ha : a.length = 8) :
    ioOps (c3FeMulTr a) = a.map (.fifoPop 3) := by
  match a, ha with
  | [_, _, _, _, _, _, _, _], _ =>
    unfold c3FeMulTr
    simp only [ioOps_append, ioOps_purePcs, ioOps_pure_map, ioOps_p1Loop7Tr, ioOps_p2Loop7Tr,
      ioOps_c3Reduce512Tr, List.append_nil]; rfl

private theorem ioOps_c3FeSqrStreamTTr (t : List (BitVec 32)) (ht : t.length = 8) :
    ioOps (c3FeSqrStreamTTr t) =
      [.fifoPush 2 (t.getD 2 0#32), .fifoPush 2 (t.getD 3 0#32), .fifoPush 2 (t.getD 4 0#32),
       .fifoPush 0 (t.getD 5 0#32), .fifoPush 0 (t.getD 6 0#32), .fifoPush 0 (t.getD 7 0#32)] := by
  match t, ht with
  | [_, _, _, _, _, _, _, _], _ =>
    unfold c3FeSqrStreamTTr c3RedStreamTTr
    simp only [ioOps_append, ioOps_purePcs, ioOps_feSqrBodyTr, List.append_nil]; rfl

private theorem ioOps_mul3RowsTr (base : Nat) (gf pf : FifoId) (b0 b1 b2 : BitVec 32)
    (outs : List (BitVec 32)) (ho : outs.length = 11) :
    ioOps (mul3RowsTr base gf pf b0 b1 b2 outs) =
      [.fifoPop gf b0, .fifoPop gf b1, .fifoPop gf b2] ++ outs.map (.fifoPush pf) := by
  match outs, ho with
  | [_, _, _, _, _, _, _, _, _, _, _], _ =>
    unfold mul3RowsTr
    simp only [ioOps_append, ioOps_purePcs, List.append_nil]; rfl

private theorem ioOps_c3MulLo2Tr (rMid rHi : List (BitVec 32))
    (hm : rMid.length = 11) (hh : rHi.length = 11) :
    ioOps (c3MulLo2Tr rMid rHi) =
      [.fifoPop 1 (rMid.getD 0 0#32), .fifoPop 1 (rMid.getD 1 0#32), .fifoPop 1 (rMid.getD 2 0#32),
       .fifoPop 1 (rMid.getD 3 0#32), .fifoPop 3 (rHi.getD 0 0#32),
       .fifoPop 1 (rMid.getD 4 0#32), .fifoPop 3 (rHi.getD 1 0#32),
       .fifoPop 1 (rMid.getD 5 0#32), .fifoPop 3 (rHi.getD 2 0#32),
       .fifoPop 1 (rMid.getD 6 0#32), .fifoPop 3 (rHi.getD 3 0#32),
       .fifoPop 1 (rMid.getD 7 0#32), .fifoPop 3 (rHi.getD 4 0#32),
       .fifoPop 1 (rMid.getD 8 0#32), .fifoPop 3 (rHi.getD 5 0#32),
       .fifoPop 1 (rMid.getD 9 0#32), .fifoPop 3 (rHi.getD 6 0#32),
       .fifoPop 1 (rMid.getD 10 0#32), .fifoPop 3 (rHi.getD 7 0#32),
       .fifoPop 3 (rHi.getD 8 0#32), .fifoPop 3 (rHi.getD 9 0#32),
         .fifoPop 3 (rHi.getD 10 0#32)] := by
  match rMid, hm, rHi, hh with
  | [_, _, _, _, _, _, _, _, _, _, _], _, [_, _, _, _, _, _, _, _, _, _, _], _ =>
    unfold c3MulLo2Tr lo2W2Tr lo2M1Tr lo2M2Tr lo2HiTr
    simp only [ioOps_append, ioOps_purePcs, ioOps_c3Reduce512Tr, List.append_nil]; rfl

/-! ## 5. Stream Length & Lookup Lemmas -/

private theorem ladStreamChunk_length {u' : List (BitVec 32)} (hu : u'.length = 8)
    {kt : BitVec 32} {st : Ladder4State}
    (hx2 : st.x2.length = 8) (hz2 : st.z2.length = 8)
    (hx3 : st.x3.length = 8) (hz3 : st.z3.length = 8) (fid : FifoId) :
    (ladStreamChunk st (ladder4Round u' kt st) fid).length =
      match fid.val with | 0 => 27 | 1 => 35 | 2 => 36 | _ => 44 := by
  have hl := drv_ladder4Round_lens hu (kt := kt) hx2 hz2 hx3 hz3
  rcases fid with ⟨f, hf⟩
  match f, hf with
  | 0, _ => simp [ladStreamChunk, rot7, hx3, hl.2.2.2.2.2.2.2.2.2.1]
  | 1, _ => simp [ladStreamChunk, rot7, hz3, hl.2.2.2.2.2.2.2.2.1, hl.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
  | 2, _ => simp [ladStreamChunk, rot7, hx2, hl.2.2.2.2.1]
  | 3, _ => simp [ladStreamChunk, rot7, hz2, hl.2.2.2.2.2.1, hl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]

private theorem ladLoopStream_length (n : Nat) {k' u' : List (BitVec 32)} (hu : u'.length = 8) :
    ∀ {st : Ladder4State},
      st.x2.length = 8 → st.z2.length = 8 → st.x3.length = 8 → st.z3.length = 8 →
      ∀ fid : FifoId,
        (ladLoopStream k' u' n st fid).length =
          n * (match fid.val with | 0 => 27 | 1 => 35 | 2 => 36 | _ => 44) := by
  induction n with
  | zero => intro _ _ _ _ _ fid; simp [ladLoopStream]
  | succ m ih =>
    intro st hx2 hz2 hx3 hz3 fid
    have hl := drv_ladder4Round_lens hu (kt := scalarBitMask k' m) hx2 hz2 hx3 hz3
    simp only [ladLoopStream, List.length_append, ladStreamChunk_length hu hx2 hz2 hx3 hz3 fid,
      ih hl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        hl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 fid]
    rcases fid with ⟨f, hf⟩
    match f, hf with | 0, _ | 1, _ | 2, _ | 3, _ => simp; omega

private theorem fid0_val : (0 : FifoId).val = 0 := rfl
private theorem fid1_val : (1 : FifoId).val = 1 := rfl
private theorem fid2_val : (2 : FifoId).val = 2 := rfl
private theorem fid3_val : (3 : FifoId).val = 3 := rfl

private theorem sgLoopStream_length (n : Nat) (hn : n ≤
    19) (z2fr : List (BitVec 32)) (fid : FifoId) :
    (sgLoopStream z2fr n fid).length =
      match fid.val with
      | 0 => n
      | 1 => 4 * n
      | 2 => 4 * n
      | _ => if n ≤ 18 then 5 * n else 91 := by
  induction n with
  | zero => rcases fid with ⟨f, hf⟩; match f, hf with | 0, _ | 1, _ | 2, _ | 3, _ => rfl
  | succ k ih =>
    have hprev := ih (by omega)
    simp only [sgLoopStream, List.length_append, hprev]
    rcases fid with ⟨f, hf⟩
    match f, hf with
    | 0, _ => simp [sgRoundStreamChunk]
    | 1, _ => simp [sgRoundStreamChunk]; omega
    | 2, _ => simp [sgRoundStreamChunk]; omega
    | 3, _ =>
      by_cases hk : k < 18
      · simp [sgRoundStreamChunk, hk, show k ≤ 18 by omega, show k + 1 ≤ 18 by omega]; omega
      · have hke : k = 18 := by omega
        subst hke; simp [sgRoundStreamChunk]

private theorem getD_append_left' {α : Type} {a b : List α} {i : Nat} {d : α} (h : i < a.length) :
    (a ++ b).getD i d = a.getD i d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

private theorem getD_append_right' {α : Type} {a b : List α} {i : Nat} {d : α} (h : a.length ≤ i) :
    (a ++ b).getD i d = b.getD (i - a.length) d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right h]

private theorem getD_map_some {α : Type} {l : List α} {i : Nat} (h : i < l.length) :
    (l.map some).getD i none = some (l[i]'h) := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]

private theorem getD_map_some_eq {α : Type} (d : α) {l : List α} {i : Nat} (h : i < l.length) :
    (l.map some).getD i none = some (l.getD i d) := by
  rw [getD_map_some h, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl

private theorem tokListMatch_pushRange {S : FifoId → List (Option (BitVec 32))} {fid : FifoId}
    {base : Nat} {ws : List (BitVec 32)}
    (h : ∀ i (hi : i < ws.length), (S fid).getD (base + i) none = some (ws[i]'hi)) :
    TokListMatch S (pushRange fid base ws.length) (ws.map (.fifoPush fid)) := by
  refine ⟨by simp [pushRange], fun i hi1 hi2 => ?_⟩
  have hlt : i < ws.length := by simpa [pushRange] using hi1
  simp only [pushRange, List.getElem_map, List.getElem_range, TokMatch]
  exact ⟨trivial, by simpa only [List.getD_eq_getElem?_getD] using h i hlt⟩

private theorem tokListMatch_popRange {S : FifoId → List (Option (BitVec 32))} {fid : FifoId}
    {base : Nat} {ws : List (BitVec 32)}
    (h : ∀ i (hi : i < ws.length), (S fid).getD (base + i) none = some (ws[i]'hi)) :
    TokListMatch S (popRange fid base ws.length) (ws.map (.fifoPop fid)) := by
  refine ⟨by simp [popRange], fun i hi1 hi2 => ?_⟩
  have hlt : i < ws.length := by simpa [popRange] using hi1
  simp only [popRange, List.getElem_map, List.getElem_range, TokMatch]
  exact ⟨trivial, by simpa only [List.getD_eq_getElem?_getD] using h i hlt⟩

private theorem tlm_halt {S : FifoId → List (Option (BitVec 32))} :
    TokListMatch S [.halt] [.halt] := tokListMatch_cons trivial (tokListMatch_nil S)



private theorem tlm_push {S : FifoId → List (Option (BitVec 32))} {fid : FifoId} {idx : Nat}
    {v : BitVec 32} {ts ops} (hv : (S fid).getD idx none = some v) (h : TokListMatch S ts ops) :
    TokListMatch S (.push fid idx :: ts) (.fifoPush fid v :: ops) :=
  tokListMatch_cons ⟨rfl, hv⟩ h

private theorem tlm_pop {S : FifoId → List (Option (BitVec 32))} {fid : FifoId} {idx : Nat}
    {v : BitVec 32} {ts ops} (hv : (S fid).getD idx none = some v) (h : TokListMatch S ts ops) :
    TokListMatch S (.pop fid idx :: ts) (.fifoPop fid v :: ops) :=
  tokListMatch_cons ⟨rfl, hv⟩ h

private theorem tlm_pushAny {S : FifoId → List (Option (BitVec 32))} {fid : FifoId} {idx : Nat}
    {ts ops} (hlt : idx < (S fid).length) (hn : (S fid).getD idx none = none)
    (h : TokListMatch S ts ops) :
    TokListMatch S (.pushAny fid idx :: ts) (.fifoPushAny fid :: ops) :=
  tokListMatch_cons ⟨rfl, hlt, hn⟩ h

private theorem tlm_pushRangeN {S : FifoId → List (Option (BitVec 32))} (fid : FifoId)
    (base n : Nat) (ws : List (BitVec 32)) (hws : ws.length = n)
    (h : ∀ i (hi : i < n), (S fid).getD (base + i) none = some (ws[i]'(hws ▸ hi))) :
    TokListMatch S (pushRange fid base n) (ws.map (.fifoPush fid)) :=
  hws ▸ tokListMatch_pushRange (fun i hi => h i (hws ▸ hi))

private theorem tlm_popRangeN {S : FifoId → List (Option (BitVec 32))} (fid : FifoId)
    (base n : Nat) (ws : List (BitVec 32)) (hws : ws.length = n)
    (h : ∀ i (hi : i < n), (S fid).getD (base + i) none = some (ws[i]'(hws ▸ hi))) :
    TokListMatch S (popRange fid base n) (ws.map (.fifoPop fid)) :=
  hws ▸ tokListMatch_popRange (fun i hi => h i (hws ▸ hi))

private theorem tlm_evSet {S : FifoId → List (Option (BitVec 32))} (m : BitVec 24) {ts ops}
    (h : TokListMatch S ts ops) : TokListMatch S (.evSet m :: ts) (.evSet m :: ops) :=
  tokListMatch_cons rfl h

private theorem tlm_evClr {S : FifoId → List (Option (BitVec 32))} (m : BitVec 24) {ts ops}
    (h : TokListMatch S ts ops) : TokListMatch S (.evClr m :: ts) (.evClr m :: ops) :=
  tokListMatch_cons rfl h

private theorem tlm_evWait {S : FifoId → List (Option (BitVec 32))} (m : BitVec 32) {ts ops}
    (h : TokListMatch S ts ops) : TokListMatch S (.evWait m :: ts) (.evWait m :: ops) :=
  tokListMatch_cons rfl h

private theorem tokListMatch_altPushPop {S : FifoId → List (Option (BitVec 32))} {pf gf : FifoId}
    {pb gb : Nat} {a b : List (BitVec 32)} (ha : a.length = 8) (hb : b.length = 8)
    (hpa : ∀ i (hi : i < 8), (S pf).getD (pb + i) none = some (a[i]'(ha ▸ hi)))
    (hgb : ∀ i (hi : i < 8), (S gf).getD (gb + i) none = some (b[i]'(hb ▸ hi))) :
    TokListMatch S (altPushPop pf gf pb gb 8)
      ((List.zipWith (fun x y => [BioIoOp.fifoPush pf x, BioIoOp.fifoPop gf y]) a b).flatten) := by
  match a, ha, b, hb with
  | [a0, a1, a2, a3, a4, a5, a6, a7], _, [b0, b1, b2, b3, b4, b5, b6, b7], _ =>
    simp only [altPushPop, List.range_succ, List.range_zero, List.map_cons,
      List.map_nil, List.flatten_cons, List.flatten_nil, List.zipWith,
      List.cons_append, List.nil_append]
    refine tokListMatch_cons ⟨rfl, hpa 0 (by decide)⟩ (tokListMatch_cons ⟨rfl, hgb 0 (by decide)⟩
      (tokListMatch_cons ⟨rfl, hpa 1 (by decide)⟩ (tokListMatch_cons ⟨rfl, hgb 1 (by decide)⟩
      (tokListMatch_cons ⟨rfl, hpa 2 (by decide)⟩ (tokListMatch_cons ⟨rfl, hgb 2 (by decide)⟩
      (tokListMatch_cons ⟨rfl, hpa 3 (by decide)⟩ (tokListMatch_cons ⟨rfl, hgb 3 (by decide)⟩
      (tokListMatch_cons ⟨rfl, hpa 4 (by decide)⟩ (tokListMatch_cons ⟨rfl, hgb 4 (by decide)⟩
      (tokListMatch_cons ⟨rfl, hpa 5 (by decide)⟩ (tokListMatch_cons ⟨rfl, hgb 5 (by decide)⟩
      (tokListMatch_cons ⟨rfl, hpa 6 (by decide)⟩ (tokListMatch_cons ⟨rfl, hgb 6 (by decide)⟩
      (tokListMatch_cons ⟨rfl, hpa 7 (by decide)⟩ (tokListMatch_cons ⟨rfl, hgb 7 (by decide)⟩
      (tokListMatch_nil S))))))))))))))))

private theorem tokListMatch_altPopPush {S : FifoId → List (Option (BitVec 32))} {gf pf : FifoId}
    {gb pb : Nat} {a b : List (BitVec 32)} (ha : a.length = 8) (hb : b.length = 8)
    (hga : ∀ i (hi : i < 8), (S gf).getD (gb + i) none = some (a[i]'(ha ▸ hi)))
    (hpb : ∀ i (hi : i < 8), (S pf).getD (pb + i) none = some (b[i]'(hb ▸ hi))) :
    TokListMatch S (altPopPush gf pf gb pb 8)
      ((List.zipWith (fun y x => [BioIoOp.fifoPop gf x, BioIoOp.fifoPush pf y]) b a).flatten) := by
  match a, ha, b, hb with
  | [a0, a1, a2, a3, a4, a5, a6, a7], _, [b0, b1, b2, b3, b4, b5, b6, b7], _ =>
    simp only [altPopPush, List.range_succ, List.range_zero, List.map_cons,
      List.map_nil, List.flatten_cons, List.flatten_nil, List.zipWith,
      List.cons_append, List.nil_append]
    refine tokListMatch_cons ⟨rfl, hga 0 (by decide)⟩ (tokListMatch_cons ⟨rfl, hpb 0 (by decide)⟩
      (tokListMatch_cons ⟨rfl, hga 1 (by decide)⟩ (tokListMatch_cons ⟨rfl, hpb 1 (by decide)⟩
      (tokListMatch_cons ⟨rfl, hga 2 (by decide)⟩ (tokListMatch_cons ⟨rfl, hpb 2 (by decide)⟩
      (tokListMatch_cons ⟨rfl, hga 3 (by decide)⟩ (tokListMatch_cons ⟨rfl, hpb 3 (by decide)⟩
      (tokListMatch_cons ⟨rfl, hga 4 (by decide)⟩ (tokListMatch_cons ⟨rfl, hpb 4 (by decide)⟩
      (tokListMatch_cons ⟨rfl, hga 5 (by decide)⟩ (tokListMatch_cons ⟨rfl, hpb 5 (by decide)⟩
      (tokListMatch_cons ⟨rfl, hga 6 (by decide)⟩ (tokListMatch_cons ⟨rfl, hpb 6 (by decide)⟩
      (tokListMatch_cons ⟨rfl, hga 7 (by decide)⟩ (tokListMatch_cons ⟨rfl, hpb 7 (by decide)⟩
      (tokListMatch_nil S))))))))))))))))

/-! ## 6. Per-Phase Stream Slice Accessors & `TokListMatch` -/

private theorem stream_get_slice {S : List (Option (BitVec 32))} {pref mid suff : List (Option
    (BitVec 32))}
    (hS : S = pref ++ mid ++ suff) {i : Nat} (hi : i < mid.length) :
    S.getD (pref.length + i) none = mid.getD i none := by
  rw [hS, List.append_assoc, getD_append_right' (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left, getD_append_left' hi]

private theorem x4Stream_init_slice (k u : List (BitVec 32)) (hk : k.length = 8) (hu : u.length =
    8) :
    (∀ i (hi : i < 8), (x4Stream k u 0).getD i none = some (k[i]'(hk ▸ hi))) ∧
    (∀ i (hi : i < 8), (x4Stream k u 1).getD i none = some (u[i]'(hu ▸ hi))) ∧
    (∀ i (hi : i < 8), (x4Stream k u 1).getD (8 + i) none =
      some ((clampK4 k)[i]'((drv_clampK4_len hk) ▸ hi))) ∧
    (∀ i (hi : i < 8), (x4Stream k u 2).getD i none = some ((clearU4 u)[i]'((drv_clearU4_len hu) ▸
      hi))) ∧
    (∀ i (hi : i < 8), (x4Stream k u 3).getD i none = some ((clearU4 u)[i]'((drv_clearU4_len hu) ▸
      hi))) := by
  have hk' := drv_clampK4_len hk
  have hu' := drv_clearU4_len hu
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · unfold x4Stream; simp only [fid0_val, List.append_assoc]
    rw [getD_append_left' (by simp [hk]; omega), getD_map_some (hk ▸ hi)]
  · unfold x4Stream; simp only [fid1_val, List.append_assoc]
    rw [getD_append_left' (by simp [hu, hk']; omega), List.map_append,
      getD_append_left' (by simp [hu]; omega), getD_map_some (hu ▸ hi)]
  · unfold x4Stream; simp only [fid1_val, List.append_assoc]
    rw [getD_append_left' (by simp [hu, hk']; omega), List.map_append,
      getD_append_right' (by simp [hu]), show (u.map some).length = 8 by simp [hu],
      Nat.add_sub_cancel_left, getD_map_some (hk' ▸ hi)]
  · unfold x4Stream; simp only [fid2_val, List.append_assoc]
    rw [getD_append_left' (by simp [hu']; omega), getD_map_some (hu' ▸ hi)]
  · unfold x4Stream; simp only [fid3_val, List.append_assoc]
    rw [getD_append_left' (by simp [hu']; omega), getD_map_some (hu' ▸ hi)]

private theorem tokListMatch_init (k u : List (BitVec 32)) (hk : k.length = 8) (hu : u.length = 8)
    (cid : CoreId) :
    TokListMatch (x4Stream k u) (initToks cid)
      (ioOps (match cid.val with
        | 0 => c0InitTr k u | 1 => c1InitTr (clampK4 k)
        | 2 => c2InitTr (clearU4 u) | _ => c3InitTr (clearU4 u))) := by
  have ⟨h0, h1, h1k, h2, h3⟩ := x4Stream_init_slice k u hk hu
  have hk' := drv_clampK4_len hk
  have hu' := drv_clearU4_len hu
  rcases cid with ⟨c, hc⟩
  match c, hc with
  | 0, _ =>
    dsimp only [initToks, c0InitTr]
    simp only [ioOps_append]
    rw [ioOps_replicate_pure _ _ rfl]
    have hs1 : ioOps ((List.zipWith (fun kw uw =>
        [(0x0c9a#32, BioIoOp.fifoPop 0 kw), (0x0c9c#32, .pure),
         (0x0c9e#32, .fifoPop 1 uw), (0x0ca0#32, .pure),
         (0x0ca2#32, .pure), (0x0ca4#32, .pure), (0x0ca6#32, .pure), (0x0ca8#32,
           .pure)]) k u).flatten) =
        (List.zipWith (fun kw uw => [BioIoOp.fifoPop 0 kw, BioIoOp.fifoPop 1 uw]) k u).flatten := by
      match k, hk, u, hu with
      | [_, _, _, _, _, _, _, _], _, [_, _, _, _, _, _, _, _], _ => rfl
    have hs3 : ioOps ((clearU4 u).map fun w =>
        [(0x0cd2#32, BioIoOp.pure), (0x0cd4#32, .fifoPush 2 w), (0x0cd6#32, .fifoPush 3 w),
         (0x0cd8#32, .pure), (0x0cda#32, .pure), (0x0cdc#32, .pure)]).flatten =
        ((clearU4 u).map fun w => [BioIoOp.fifoPush 2 w, BioIoOp.fifoPush 3 w]).flatten := by
      generalize clearU4 u = u' at hu' ⊢
      match u', hu' with
      | [_, _, _, _, _, _, _, _], _ => rfl
    have hs5 : ioOps ((clampK4 k).map fun w =>
        [(0x0ce0#32, BioIoOp.pure), (0x0ce2#32, .fifoPush 1 w),
         (0x0ce4#32, .pure), (0x0ce6#32, .pure), (0x0ce8#32, .pure)]).flatten =
        (clampK4 k).map (.fifoPush 1) := by
      generalize clampK4 k = k' at hk' ⊢
      match k', hk' with
      | [_, _, _, _, _, _, _, _], _ => rfl
    rw [hs1, hs3, hs5]
    simp only [ioOps, isIoOp, List.map, List.filter, List.nil_append, List.append_nil]
    have hm1 : TokListMatch (x4Stream k u)
        ((List.range 8).map fun i => [IoTok.pop 0 i, IoTok.pop 1 i]).flatten
        ((List.zipWith (fun kw uw =>
          [BioIoOp.fifoPop 0 kw, BioIoOp.fifoPop 1 uw]) k u).flatten) := by
      match k, hk, u, hu with
      | [_, _, _, _, _, _, _, _], _, [_, _, _, _, _, _, _, _], _ =>
        simp only [List.range_succ, List.range_zero, List.map_cons, List.map_nil,
          List.flatten_cons, List.flatten_nil, List.zipWith,
          List.append_nil, List.cons_append, List.nil_append]
        exact tokListMatch_cons ⟨rfl, h0 0 (by decide)⟩ (tokListMatch_cons ⟨rfl, h1 0 (by decide)⟩
          (tokListMatch_cons ⟨rfl, h0 1 (by decide)⟩ (tokListMatch_cons ⟨rfl, h1 1 (by decide)⟩
          (tokListMatch_cons ⟨rfl, h0 2 (by decide)⟩ (tokListMatch_cons ⟨rfl, h1 2 (by decide)⟩
          (tokListMatch_cons ⟨rfl, h0 3 (by decide)⟩ (tokListMatch_cons ⟨rfl, h1 3 (by decide)⟩
          (tokListMatch_cons ⟨rfl, h0 4 (by decide)⟩ (tokListMatch_cons ⟨rfl, h1 4 (by decide)⟩
          (tokListMatch_cons ⟨rfl, h0 5 (by decide)⟩ (tokListMatch_cons ⟨rfl, h1 5 (by decide)⟩
          (tokListMatch_cons ⟨rfl, h0 6 (by decide)⟩ (tokListMatch_cons ⟨rfl, h1 6 (by decide)⟩
          (tokListMatch_cons ⟨rfl, h0 7 (by decide)⟩ (tokListMatch_cons ⟨rfl, h1 7 (by decide)⟩
          (tokListMatch_nil _))))))))))))))))
    have hm3 : TokListMatch (x4Stream k u)
        ((List.range 8).map fun i => [IoTok.push 2 i, IoTok.push 3 i]).flatten
        (((clearU4 u).map fun w => [BioIoOp.fifoPush 2 w, BioIoOp.fifoPush 3 w]).flatten) := by
      have h2' : ∀ i (hi : i < 8), (x4Stream k u 2).getD i none = some ((clearU4 u)[i]'(hu' ▸
        hi)) := h2
      have h3' : ∀ i (hi : i < 8), (x4Stream k u 3).getD i none = some ((clearU4 u)[i]'(hu' ▸
        hi)) := h3
      generalize clearU4 u = u' at hu' h2' h3' ⊢
      match u', hu' with
      | [_, _, _, _, _, _, _, _], _ =>
        simp only [List.range_succ, List.range_zero, List.map_cons, List.map_nil,
          List.flatten_cons, List.flatten_nil, List.append_nil,
          List.cons_append, List.nil_append]
        exact tokListMatch_cons ⟨rfl, h2' 0 (by decide)⟩ (tokListMatch_cons ⟨rfl, h3' 0 (by decide)⟩
          (tokListMatch_cons ⟨rfl, h2' 1 (by decide)⟩ (tokListMatch_cons ⟨rfl, h3' 1 (by decide)⟩
          (tokListMatch_cons ⟨rfl, h2' 2 (by decide)⟩ (tokListMatch_cons ⟨rfl, h3' 2 (by decide)⟩
          (tokListMatch_cons ⟨rfl, h2' 3 (by decide)⟩ (tokListMatch_cons ⟨rfl, h3' 3 (by decide)⟩
          (tokListMatch_cons ⟨rfl, h2' 4 (by decide)⟩ (tokListMatch_cons ⟨rfl, h3' 4 (by decide)⟩
          (tokListMatch_cons ⟨rfl, h2' 5 (by decide)⟩ (tokListMatch_cons ⟨rfl, h3' 5 (by decide)⟩
          (tokListMatch_cons ⟨rfl, h2' 6 (by decide)⟩ (tokListMatch_cons ⟨rfl, h3' 6 (by decide)⟩
          (tokListMatch_cons ⟨rfl, h2' 7 (by decide)⟩ (tokListMatch_cons ⟨rfl, h3' 7 (by decide)⟩
          (tokListMatch_nil _))))))))))))))))
    have hm5 : TokListMatch (x4Stream k u) (pushRange 1 8 8) ((clampK4 k).map (.fifoPush 1)) := by
      simpa [hk'] using tokListMatch_pushRange (S := x4Stream k u) (fid := 1) (base := 8)
        (ws := clampK4 k) (fun i hi => h1k i (hk' ▸ hi))
    have hAll := tokListMatch_append hm1 (tlm_evSet 1#24 (tokListMatch_append hm3 hm5))
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using hAll
  | 1, _ =>
    dsimp only [initToks, c1InitTr, c1PopnX17Tr]
    simp only [ioOps_append]
    rw [ioOps_replicate_pure _ _ rfl]
    have hp : ioOps ((clampK4 k).map fun w =>
        [(0x0ec4#32, BioIoOp.fifoPop 1 w), (0x0ec6#32, .pure), (0x0ec8#32, .pure),
         (0x0eca#32, .pure), (0x0ecc#32, .pure)]).flatten = (clampK4 k).map (.fifoPop 1) := by
      generalize clampK4 k = k' at hk' ⊢
      match k', hk' with | [_, _, _, _, _, _, _, _], _ => rfl
    rw [hp]
    change TokListMatch (x4Stream k u) (.evWait 1#32 :: popRange 1 8 8)
      (ioOps [(0x0000#32, .pure), (0x0004#32, .pure), (0x0c4c#32, .pure), (0x0c4e#32, .pure),
        (0x0c50#32, .pure), (0x0c52#32, .evWait 1#32), (0x0c54#32, .pure), (0x0c56#32, .pure),
        (0x0c58#32, .pure)] ++ ((clampK4 k).map (.fifoPop 1) ++ ioOps [(0x0ece#32, .pure)]) ++
        ioOps [(0x0c5a#32, .pure), (0x0c5c#32, .pure), (0x0c5e#32, .pure)] ++ [] ++
        ioOps [(0x0c6a#32, .pure), (0x0c6c#32, .pure), (0x0c70#32, .pure), (0x0c74#32, .pure),
          (0x0c76#32, .pure), (0x0c78#32, .pure), (0x0c7a#32, .pure), (0x0c7c#32, .pure),
          (0x0c7e#32, .pure), (0x0c80#32, .pure), (0x0c82#32, .pure)])
    simp only [show ioOps [(0x0000#32, .pure), (0x0004#32, .pure), (0x0c4c#32, .pure),
        (0x0c4e#32, .pure), (0x0c50#32, .pure), (0x0c52#32, .evWait 1#32), (0x0c54#32, .pure),
        (0x0c56#32, .pure), (0x0c58#32, .pure)] = [.evWait 1#32] from rfl,
      show ioOps [(0x0ece#32, .pure)] = [] from rfl,
      show ioOps [(0x0c5a#32, .pure), (0x0c5c#32, .pure), (0x0c5e#32, .pure)] = [] from rfl,
      show ioOps [(0x0c6a#32, .pure), (0x0c6c#32, .pure), (0x0c70#32, .pure), (0x0c74#32, .pure),
        (0x0c76#32, .pure), (0x0c78#32, .pure), (0x0c7a#32, .pure), (0x0c7c#32, .pure),
        (0x0c7e#32, .pure), (0x0c80#32, .pure), (0x0c82#32, .pure)] = [] from rfl,
      List.append_nil, List.cons_append, List.nil_append]
    exact tlm_evWait 1#32 (by
      simpa [hk'] using tokListMatch_popRange (S := x4Stream k u) (fid := 1) (base := 8)
        (ws := clampK4 k) (fun i hi => h1k i (hk' ▸ hi)))
  | 2, _ =>
    dsimp only [initToks, c2InitTr]
    simp only [ioOps_append]
    have hp : ioOps ((clearU4 u).map fun w =>
        [(0x0d5e#32, BioIoOp.fifoPop 2 w), (0x0d60#32, .pure), (0x0d62#32, .pure),
         (0x0d64#32, .pure), (0x0d66#32, .pure), (0x0d68#32, .pure)]).flatten =
        (clearU4 u).map (.fifoPop 2) := by
      generalize clearU4 u = u' at hu' ⊢
      match u', hu' with | [_, _, _, _, _, _, _, _], _ => rfl
    rw [hp]
    have h0' : ioOps [(0x0000#32, .pure), (0x0004#32, .pure), (0x0d58#32, .pure),
        (0x0d5a#32, .pure), (0x0d5c#32, .pure)] = [] := rfl
    have h1' : ioOps [(0x0d6c#32, .pure), (0x0d70#32, .pure), (0x0d74#32, .pure),
        (0x0d76#32, .pure)] = [] := rfl
    rw [h0', h1', List.nil_append, List.append_nil]
    simpa [hu'] using tokListMatch_popRange (S := x4Stream k u) (fid := 2) (base := 0)
      (ws := clearU4 u) (fun i hi => by simpa using h2 i (hu' ▸ hi))
  | 3, _ =>
    dsimp only [initToks, c3InitTr]
    simp only [ioOps_append]
    have hp : ioOps ((clearU4 u).map fun w =>
        [(0x0e8c#32, BioIoOp.fifoPop 3 w), (0x0e8e#32, .pure), (0x0e90#32, .pure),
         (0x0e94#32, .pure), (0x0e96#32, .pure), (0x0e98#32, .pure)]).flatten =
        (clearU4 u).map (.fifoPop 3) := by
      generalize clearU4 u = u' at hu' ⊢
      match u', hu' with | [_, _, _, _, _, _, _, _], _ => rfl
    rw [hp]
    have h0' : ioOps [(0x0000#32, .pure), (0x0004#32, .pure), (0x0e84#32, .pure),
        (0x0e88#32, .pure), (0x0e8a#32, .pure)] = [] := rfl
    have h1' : ioOps [(0x0e9a#32, .pure), (0x0e9c#32, .pure), (0x0e9e#32, .pure),
        (0x0ea0#32, .pure), (0x0ea4#32, .pure), (0x0ea8#32, .pure), (0x0eaa#32, .pure)] = [] := rfl
    rw [h0', h1', List.nil_append, List.append_nil]
    simpa [hu'] using tokListMatch_popRange (S := x4Stream k u) (fid := 3) (base := 0)
      (ws := clearU4 u) (fun i hi => by simpa using h3 i (hu' ▸ hi))

private theorem ladChunk_getD_0 {S : List (Option (BitVec 32))} {b : Nat}
    {st : Ladder4State} {rd : Ladder4Round}
    (hx3 : st.x3.length = 8) (hbb : rd.BB.length = 8)
    (hS : ∀ i < 27, S.getD (b + i) none = (ladStreamChunk st rd 0).getD i none) :
    (∀ i (hi : i < 8), S.getD (b + i) none = some (st.x3[i]'(hx3 ▸ hi))) ∧
    (∀ i, i < 8 → S.getD (b + 8 + i) none = some ((rot7 rd.z2s).getD i 0#32)) ∧
    (∀ i (hi : i < 8), S.getD (b + 16 + i) none = some (rd.BB[i]'(hbb ▸ hi))) ∧
    S.getD (b + 24) none = some (rd.tSq.getD 5 0#32) ∧
    S.getD (b + 25) none = some (rd.tSq.getD 6 0#32) ∧
    S.getD (b + 26) none = some (rd.tSq.getD 7 0#32) := by
  have hlen : ∀ {xs : List (BitVec 32)} {i : Nat} (hi : i < xs.length),
      (xs.map some).getD i none = some (xs[i]'hi) := fun hi => getD_map_some hi
  have hr : (rot7 rd.z2s).length = 8 := rfl
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, ?_, ?_, ?_⟩
  · rw [hS i (by omega)]; unfold ladStreamChunk
    simp only [fid0_val, List.map_append, List.append_assoc]
    rw [getD_append_left' (by simp [hx3]; omega), hlen (hx3 ▸ hi)]
  · rw [show b + 8 + i = b + (8 + i) by omega, hS (8 + i) (by omega)]
    unfold ladStreamChunk; simp only [fid0_val, List.map_append, List.append_assoc]
    rw [getD_append_right' (by simp [hx3]; try omega), show (st.x3.map some).length =
      8 by simp [hx3],
      Nat.add_sub_cancel_left, getD_append_left' (by simp [hr]; omega), getD_map_some_eq 0#32 (hr ▸
        hi)]
  · rw [show b + 16 + i = b + (16 + i) by omega, hS (16 + i) (by omega)]
    unfold ladStreamChunk; simp only [fid0_val, List.map_append, List.append_assoc]
    rw [getD_append_right' (by simp [hx3]; try omega), show (st.x3.map some).length =
      8 by simp [hx3],
      getD_append_right' (by simp [hr]; try omega), show ((rot7 rd.z2s).map some).length =
        8 by simp [hr],
      show 16 + i - 8 - 8 = i by omega, getD_append_left' (by simp [hbb]; omega), hlen (hbb ▸ hi)]
  · rw [hS 24 (by omega)]; unfold ladStreamChunk
    simp only [fid0_val, List.map_append, List.append_assoc]
    rw [getD_append_right' (by simp [hx3]; try omega), show (st.x3.map some).length =
      8 by simp [hx3],
      getD_append_right' (by simp [hr]; try omega), show ((rot7 rd.z2s).map some).length =
        8 by simp [hr],
      getD_append_right' (by simp [hbb]; try omega), show (rd.BB.map some).length =
        8 by simp [hbb]]; rfl
  · rw [hS 25 (by omega)]; unfold ladStreamChunk
    simp only [fid0_val, List.map_append, List.append_assoc]
    rw [getD_append_right' (by simp [hx3]; try omega), show (st.x3.map some).length =
      8 by simp [hx3],
      getD_append_right' (by simp [hr]; try omega), show ((rot7 rd.z2s).map some).length =
        8 by simp [hr],
      getD_append_right' (by simp [hbb]; try omega), show (rd.BB.map some).length =
        8 by simp [hbb]]; rfl
  · rw [hS 26 (by omega)]; unfold ladStreamChunk
    simp only [fid0_val, List.map_append, List.append_assoc]
    rw [getD_append_right' (by simp [hx3]; try omega), show (st.x3.map some).length =
      8 by simp [hx3],
      getD_append_right' (by simp [hr]; try omega), show ((rot7 rd.z2s).map some).length =
        8 by simp [hr],
      getD_append_right' (by simp [hbb]; try omega), show (rd.BB.map some).length =
        8 by simp [hbb]]; rfl

private theorem ladChunk_getD_1 {S : List (Option (BitVec 32))} {b : Nat}
    {st : Ladder4State} {rd : Ladder4Round}
    (hz3 : st.z3.length = 8) (haa : rd.AA.length = 8) (hrm : rd.rMid.length = 11)
    (hS : ∀ i < 35, S.getD (b + i) none = (ladStreamChunk st rd 1).getD i none) :
    (∀ i (hi : i < 8), S.getD (b + i) none = some (st.z3[i]'(hz3 ▸ hi))) ∧
    (∀ i, i < 8 → S.getD (b + 8 + i) none = some ((rot7 rd.x2s).getD i 0#32)) ∧
    (∀ i (hi : i < 8), S.getD (b + 16 + i) none = some (rd.AA[i]'(haa ▸ hi))) ∧
    (∀ i (hi : i < 11), S.getD (b + 24 + i) none = some (rd.rMid[i]'(hrm ▸ hi))) := by
  have hr : (rot7 rd.x2s).length = 8 := rfl
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · rw [hS i (by omega)]; unfold ladStreamChunk
    simp only [fid1_val, List.map_append, List.append_assoc]
    rw [getD_append_left' (by simp [hz3]; omega), getD_map_some (hz3 ▸ hi)]
  · rw [show b + 8 + i = b + (8 + i) by omega, hS (8 + i) (by omega)]
    unfold ladStreamChunk; simp only [fid1_val, List.map_append, List.append_assoc]
    rw [getD_append_right' (by simp [hz3]; try omega), show (st.z3.map some).length =
      8 by simp [hz3],
      Nat.add_sub_cancel_left, getD_append_left' (by simp [hr]; omega), getD_map_some_eq 0#32 (hr ▸
        hi)]
  · rw [show b + 16 + i = b + (16 + i) by omega, hS (16 + i) (by omega)]
    unfold ladStreamChunk; simp only [fid1_val, List.map_append, List.append_assoc]
    rw [getD_append_right' (by simp [hz3]; try omega), show (st.z3.map some).length =
      8 by simp [hz3],
      getD_append_right' (by simp [hr]; try omega), show ((rot7 rd.x2s).map some).length =
        8 by simp [hr],
      show 16 + i - 8 - 8 = i by omega, getD_append_left' (by simp [haa]; omega),
        getD_map_some (haa ▸ hi)]
  · rw [show b + 24 + i = b + (24 + i) by omega, hS (24 + i) (by omega)]
    unfold ladStreamChunk; simp only [fid1_val, List.map_append, List.append_assoc]
    rw [getD_append_right' (by simp [hz3]; try omega), show (st.z3.map some).length =
      8 by simp [hz3],
      getD_append_right' (by simp [hr]; try omega), show ((rot7 rd.x2s).map some).length =
        8 by simp [hr],
      getD_append_right' (by simp [haa]; try omega), show (rd.AA.map some).length = 8 by simp [haa],
      show 24 + i - 8 - 8 - 8 = i by omega, getD_map_some (hrm ▸ hi)]

private theorem ladChunk_getD_2 {S : List (Option (BitVec 32))} {b : Nat}
    {st : Ladder4State} {rd : Ladder4Round}
    (hx2 : st.x2.length = 8) (ha : rd.A.length = 8)
    (hS : ∀ i < 36, S.getD (b + i) none = (ladStreamChunk st rd 2).getD i none) :
    S.getD b none = some rd.mask ∧
    (∀ i (hi : i < 8), S.getD (b + 1 + i) none = some (st.x2[i]'(hx2 ▸ hi))) ∧
    (∀ i, i < 8 → S.getD (b + 9 + i) none = some ((rot7 rd.z3s).getD i 0#32)) ∧
    (∀ i (hi : i < 8), S.getD (b + 17 + i) none = some (rd.A[i]'(ha ▸ hi))) ∧
    (∀ i, i < 8 → S.getD (b + 25 + i) none = some ((rot7 rd.CB).getD i 0#32)) ∧
    S.getD (b + 33) none = some (rd.tSq.getD 2 0#32) ∧
    S.getD (b + 34) none = some (rd.tSq.getD 3 0#32) ∧
    S.getD (b + 35) none = some (rd.tSq.getD 4 0#32) := by
  have hr1 : (rot7 rd.z3s).length = 8 := rfl
  have hr2 : (rot7 rd.CB).length = 8 := rfl
  refine ⟨?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, ?_, ?_, ?_⟩
  · have := hS 0 (by omega); simpa [ladStreamChunk] using this
  · rw [show b + 1 + i = b + (1 + i) by omega, hS (1 + i) (by omega)]
    unfold ladStreamChunk; simp only [fid2_val, List.map_append, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append, List.append_assoc]
    rw [show 1 + i = i + 1 by omega]; rw [List.getD_cons_succ]
    rw [getD_append_left' (by simp [hx2]; omega), getD_map_some (hx2 ▸ hi)]
  · rw [show b + 9 + i = b + (9 + i) by omega, hS (9 + i) (by omega)]
    unfold ladStreamChunk; simp only [fid2_val, List.map_append, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append, List.append_assoc]
    rw [show 9 + i = (8 + i) + 1 by omega]; rw [List.getD_cons_succ]
    rw [getD_append_right' (by simp [hx2]; try omega), show (st.x2.map some).length =
      8 by simp [hx2],
      Nat.add_sub_cancel_left, getD_append_left' (by simp [hr1]; omega),
        getD_map_some_eq 0#32 (hr1 ▸ hi)]
  · rw [show b + 17 + i = b + (17 + i) by omega, hS (17 + i) (by omega)]
    unfold ladStreamChunk; simp only [fid2_val, List.map_append, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append, List.append_assoc]
    rw [show 17 + i = (16 + i) + 1 by omega]; rw [List.getD_cons_succ]
    rw [getD_append_right' (by simp [hx2]; try omega), show (st.x2.map some).length =
      8 by simp [hx2],
      getD_append_right' (by simp [hr1]; try omega), show ((rot7 rd.z3s).map some).length =
        8 by simp [hr1],
      show 16 + i - 8 - 8 = i by omega, getD_append_left' (by simp [ha]; omega), getD_map_some (ha ▸
        hi)]
  · rw [show b + 25 + i = b + (25 + i) by omega, hS (25 + i) (by omega)]
    unfold ladStreamChunk; simp only [fid2_val, List.map_append, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append, List.append_assoc]
    rw [show 25 + i = (24 + i) + 1 by omega]; rw [List.getD_cons_succ]
    rw [getD_append_right' (by simp [hx2]; try omega), show (st.x2.map some).length =
      8 by simp [hx2],
      getD_append_right' (by simp [hr1]; try omega), show ((rot7 rd.z3s).map some).length =
        8 by simp [hr1],
      getD_append_right' (by simp [ha]; try omega), show (rd.A.map some).length = 8 by simp [ha],
      show 24 + i - 8 - 8 - 8 = i by omega, getD_append_left' (by simp [hr2]; omega),
      getD_map_some_eq 0#32 (hr2 ▸ hi)]
  · rw [hS 33 (by omega)]; unfold ladStreamChunk
    simp only [fid2_val, List.map_append, List.map_cons, List.map_nil, List.cons_append,
      List.nil_append, List.append_assoc]
    rw [List.getD_cons_succ]
    rw [getD_append_right' (by simp [hx2]; try omega), show (st.x2.map some).length =
      8 by simp [hx2],
      getD_append_right' (by simp [hr1]; try omega), show ((rot7 rd.z3s).map some).length =
        8 by simp [hr1],
      getD_append_right' (by simp [ha]; try omega), show (rd.A.map some).length = 8 by simp [ha],
      getD_append_right' (by simp [hr2]; try omega), show ((rot7 rd.CB).map some).length =
        8 by simp [hr2]]; rfl
  · rw [hS 34 (by omega)]; unfold ladStreamChunk
    simp only [fid2_val, List.map_append, List.map_cons, List.map_nil, List.cons_append,
      List.nil_append, List.append_assoc]
    rw [List.getD_cons_succ]
    rw [getD_append_right' (by simp [hx2]; try omega), show (st.x2.map some).length =
      8 by simp [hx2],
      getD_append_right' (by simp [hr1]; try omega), show ((rot7 rd.z3s).map some).length =
        8 by simp [hr1],
      getD_append_right' (by simp [ha]; try omega), show (rd.A.map some).length = 8 by simp [ha],
      getD_append_right' (by simp [hr2]; try omega), show ((rot7 rd.CB).map some).length =
        8 by simp [hr2]]; rfl
  · rw [hS 35 (by omega)]; unfold ladStreamChunk
    simp only [fid2_val, List.map_append, List.map_cons, List.map_nil, List.cons_append,
      List.nil_append, List.append_assoc]
    rw [List.getD_cons_succ]
    rw [getD_append_right' (by simp [hx2]; try omega), show (st.x2.map some).length =
      8 by simp [hx2],
      getD_append_right' (by simp [hr1]; try omega), show ((rot7 rd.z3s).map some).length =
        8 by simp [hr1],
      getD_append_right' (by simp [ha]; try omega), show (rd.A.map some).length = 8 by simp [ha],
      getD_append_right' (by simp [hr2]; try omega), show ((rot7 rd.CB).map some).length =
        8 by simp [hr2]]; rfl

private theorem ladChunk_getD_3 {S : List (Option (BitVec 32))} {b : Nat}
    {st : Ladder4State} {rd : Ladder4Round}
    (hz2 : st.z2.length = 8) (hb : rd.B.length = 8) (hrh : rd.rHi.length = 11)
    (hS : ∀ i < 44, S.getD (b + i) none = (ladStreamChunk st rd 3).getD i none) :
    S.getD b none = some rd.mask ∧
    (∀ i (hi : i < 8), S.getD (b + 1 + i) none = some (st.z2[i]'(hz2 ▸ hi))) ∧
    (∀ i, i < 8 → S.getD (b + 9 + i) none = some ((rot7 rd.x3s).getD i 0#32)) ∧
    (∀ i (hi : i < 8), S.getD (b + 17 + i) none = some (rd.B[i]'(hb ▸ hi))) ∧
    (∀ i, i < 8 → S.getD (b + 25 + i) none = some ((rot7 rd.DA).getD i 0#32)) ∧
    (∀ i (hi : i < 11), S.getD (b + 33 + i) none = some (rd.rHi[i]'(hrh ▸ hi))) := by
  have hr1 : (rot7 rd.x3s).length = 8 := rfl
  have hr2 : (rot7 rd.DA).length = 8 := rfl
  refine ⟨?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · have := hS 0 (by omega); simpa [ladStreamChunk] using this
  · rw [show b + 1 + i = b + (1 + i) by omega, hS (1 + i) (by omega)]
    unfold ladStreamChunk; simp only [fid3_val, List.map_append, List.map_cons,
      List.cons_append, List.nil_append, List.append_assoc]
    rw [show 1 + i = i + 1 by omega]; rw [List.getD_cons_succ]
    rw [getD_append_left' (by simp [hz2]; omega), getD_map_some (hz2 ▸ hi)]
  · rw [show b + 9 + i = b + (9 + i) by omega, hS (9 + i) (by omega)]
    unfold ladStreamChunk; simp only [fid3_val, List.map_append, List.map_cons,
      List.cons_append, List.nil_append, List.append_assoc]
    rw [show 9 + i = (8 + i) + 1 by omega]; rw [List.getD_cons_succ]
    rw [getD_append_right' (by simp [hz2]; try omega), show (st.z2.map some).length =
      8 by simp [hz2],
      Nat.add_sub_cancel_left, getD_append_left' (by simp [hr1]; omega),
        getD_map_some_eq 0#32 (hr1 ▸ hi)]
  · rw [show b + 17 + i = b + (17 + i) by omega, hS (17 + i) (by omega)]
    unfold ladStreamChunk; simp only [fid3_val, List.map_append, List.map_cons,
      List.cons_append, List.nil_append, List.append_assoc]
    rw [show 17 + i = (16 + i) + 1 by omega]; rw [List.getD_cons_succ]
    rw [getD_append_right' (by simp [hz2]; try omega), show (st.z2.map some).length =
      8 by simp [hz2],
      getD_append_right' (by simp [hr1]; try omega), show ((rot7 rd.x3s).map some).length =
        8 by simp [hr1],
      show 16 + i - 8 - 8 = i by omega, getD_append_left' (by simp [hb]; omega), getD_map_some (hb ▸
        hi)]
  · rw [show b + 25 + i = b + (25 + i) by omega, hS (25 + i) (by omega)]
    unfold ladStreamChunk; simp only [fid3_val, List.map_append, List.map_cons,
      List.cons_append, List.nil_append, List.append_assoc]
    rw [show 25 + i = (24 + i) + 1 by omega]; rw [List.getD_cons_succ]
    rw [getD_append_right' (by simp [hz2]; try omega), show (st.z2.map some).length =
      8 by simp [hz2],
      getD_append_right' (by simp [hr1]; try omega), show ((rot7 rd.x3s).map some).length =
        8 by simp [hr1],
      getD_append_right' (by simp [hb]; try omega), show (rd.B.map some).length = 8 by simp [hb],
      show 24 + i - 8 - 8 - 8 = i by omega, getD_append_left' (by simp [hr2]; omega),
      getD_map_some_eq 0#32 (hr2 ▸ hi)]
  · rw [show b + 33 + i = b + (33 + i) by omega, hS (33 + i) (by omega)]
    unfold ladStreamChunk; simp only [fid3_val, List.map_append, List.map_cons,
      List.cons_append, List.nil_append, List.append_assoc]
    rw [show 33 + i = (32 + i) + 1 by omega]; rw [List.getD_cons_succ]
    rw [getD_append_right' (by simp [hz2]; try omega), show (st.z2.map some).length =
      8 by simp [hz2],
      getD_append_right' (by simp [hr1]; try omega), show ((rot7 rd.x3s).map some).length =
        8 by simp [hr1],
      getD_append_right' (by simp [hb]; try omega), show (rd.B.map some).length = 8 by simp [hb],
      getD_append_right' (by simp [hr2]; try omega), show ((rot7 rd.DA).map some).length =
        8 by simp [hr2],
      show 32 + i - 8 - 8 - 8 - 8 = i by omega, getD_map_some (hrh ▸ hi)]

private theorem getD_eq_getElem' {α : Type} (l : List α) (d : α) {i : Nat} (hi : i < l.length) :
    l.getD i d = l[i]'hi := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl

private theorem tokListMatch_ladRound {S : FifoId → List (Option (BitVec 32))}
    (iter : Nat) (b : Vec4 Nat) {u' : List (BitVec 32)} (hu : u'.length = 8)
    {kt : BitVec 32} {st : Ladder4State}
    (hx2 : st.x2.length = 8) (hz2 : st.z2.length = 8)
    (hx3 : st.x3.length = 8) (hz3 : st.z3.length = 8)
    (hS0 : ∀ i < 27, (S 0).getD (b.e0 + i) none =
      (ladStreamChunk st (ladder4Round u' kt st) 0).getD i none)
    (hS1 : ∀ i < 35, (S 1).getD (b.e1 + i) none =
      (ladStreamChunk st (ladder4Round u' kt st) 1).getD i none)
    (hS2 : ∀ i < 36, (S 2).getD (b.e2 + i) none =
      (ladStreamChunk st (ladder4Round u' kt st) 2).getD i none)
    (hS3 : ∀ i < 44, (S 3).getD (b.e3 + i) none =
      (ladStreamChunk st (ladder4Round u' kt st) 3).getD i none)
    (cid : CoreId) :
    let rd := ladder4Round u' kt st
    TokListMatch S (ladRoundToks iter b cid)
      (ioOps (match cid.val with
        | 0 => c0RoundTr iter st rd | 1 => c1RoundTr iter st rd
        | 2 => c2RoundTr iter st rd | _ => c3RoundTr iter st rd)) := by
  let rd := ladder4Round u' kt st
  have hl := drv_ladder4Round_lens hu (kt := kt) hx2 hz2 hx3 hz3
  have ⟨g0x3, g0z2s, g0bb, g0t5, g0t6, g0t7⟩ :=
    ladChunk_getD_0 hx3 hl.2.2.2.2.2.2.2.2.2.1 hS0
  have ⟨g1z3, g1x2s, g1aa, g1rm⟩ :=
    ladChunk_getD_1 hz3 hl.2.2.2.2.2.2.2.2.1 hl.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hS1
  have ⟨g2m, g2x2, g2z3s, g2a, g2cb, g2t2, g2t3, g2t4⟩ :=
    ladChunk_getD_2 hx2 hl.2.2.2.2.1 hS2
  have ⟨g3m, g3z2, g3x3s, g3b, g3da, g3rh⟩ :=
    ladChunk_getD_3 hz2 hl.2.2.2.2.2.1 hl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hS3
  rcases cid with ⟨c, hc⟩
  match c, hc with
  | 0, _ =>
    dsimp only [ladRoundToks, c0RoundTr]
    have hPushAa : ioOps (c0PushAaTr (ladder4Round u' kt st).AA) =
        (ladder4Round u' kt st).AA.map (.fifoPush 1) := by
      have haa := hl.2.2.2.2.2.2.2.2.1
      generalize (ladder4Round u' kt st).AA = aa at haa ⊢
      match aa, haa with | [_, _, _, _, _, _, _, _], _ => rfl
    have hSh : ioOps (c0ScalarShiftTr iter) = [.evWait (c0BarWaitMask iter)] := by
      unfold c0ScalarShiftTr; simp only [ioOps_append]; split
      · rfl
      · split <;> rfl
    simp only [ioOps_append, ioOps_cswap2xTr _ _ _ _ _ hx2 hx3,
      ioOps_c0FeAddX16HeadTr _ _ _ _ hl.1 hl.2.1 hl.2.2.2.2.1,
      ioOps_feSqr012Tr, hPushAa, ioOps_c0FeMulTr _ hl.2.2.2.2.2.2.2.2.2.1,
      ioOps_mul3RowsTr _ _ _ _ _ _ _ hl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hSh]
    simp only [ioOps, isIoOp, List.map, List.filter, List.nil_append, List.append_nil,
      List.cons_append]
    have hSw := tokListMatch_altPushPop hx2 hx3 g2x2 g0x3
    have hAdd7 : TokListMatch S (altPushPop 1 0 (b.e1 + 9) (b.e0 + 9) 7)
        [.fifoPush 1 (rd.x2s.getD 0 0#32), .fifoPop 0 (rd.z2s.getD 0 0#32),
         .fifoPush 1 (rd.x2s.getD 1 0#32), .fifoPop 0 (rd.z2s.getD 1 0#32),
         .fifoPush 1 (rd.x2s.getD 2 0#32), .fifoPop 0 (rd.z2s.getD 2 0#32),
         .fifoPush 1 (rd.x2s.getD 3 0#32), .fifoPop 0 (rd.z2s.getD 3 0#32),
         .fifoPush 1 (rd.x2s.getD 4 0#32), .fifoPop 0 (rd.z2s.getD 4 0#32),
         .fifoPush 1 (rd.x2s.getD 5 0#32), .fifoPop 0 (rd.z2s.getD 5 0#32),
         .fifoPush 1 (rd.x2s.getD 6 0#32), .fifoPop 0 (rd.z2s.getD 6 0#32)] := by
      simp only [altPushPop, List.range_succ, List.range_zero, List.map_cons,
        List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
        List.cons_append, List.nil_append]
      exact tlm_push (by simpa only [rot7, List.getD_cons_zero, List.getD_cons_succ,
        Nat.add_assoc] using g1x2s 1 (by decide))
        (tlm_pop (by simpa only [rot7, List.getD_cons_zero, List.getD_cons_succ,
          Nat.add_assoc] using g0z2s 1 (by decide))
        (tlm_push (by simpa only [rot7, List.getD_cons_zero, List.getD_cons_succ,
          Nat.add_assoc] using g1x2s 2 (by decide))
        (tlm_pop (by simpa only [rot7, List.getD_cons_zero, List.getD_cons_succ,
          Nat.add_assoc] using g0z2s 2 (by decide))
        (tlm_push (by simpa only [rot7, List.getD_cons_zero, List.getD_cons_succ,
          Nat.add_assoc] using g1x2s 3 (by decide))
        (tlm_pop (by simpa only [rot7, List.getD_cons_zero, List.getD_cons_succ,
          Nat.add_assoc] using g0z2s 3 (by decide))
        (tlm_push (by simpa only [rot7, List.getD_cons_zero, List.getD_cons_succ,
          Nat.add_assoc] using g1x2s 4 (by decide))
        (tlm_pop (by simpa only [rot7, List.getD_cons_zero, List.getD_cons_succ,
          Nat.add_assoc] using g0z2s 4 (by decide))
        (tlm_push (by simpa only [rot7, List.getD_cons_zero, List.getD_cons_succ,
          Nat.add_assoc] using g1x2s 5 (by decide))
        (tlm_pop (by simpa only [rot7, List.getD_cons_zero, List.getD_cons_succ,
          Nat.add_assoc] using g0z2s 5 (by decide))
        (tlm_push (by simpa only [rot7, List.getD_cons_zero, List.getD_cons_succ,
          Nat.add_assoc] using g1x2s 6 (by decide))
        (tlm_pop (by simpa only [rot7, List.getD_cons_zero, List.getD_cons_succ,
          Nat.add_assoc] using g0z2s 6 (by decide))
        (tlm_push (by simpa only [rot7, List.getD_cons_zero, List.getD_cons_succ,
          Nat.add_assoc] using g1x2s 7 (by decide))
        (tlm_pop (by simpa only [rot7, List.getD_cons_zero, List.getD_cons_succ,
          Nat.add_assoc] using g0z2s 7 (by decide))
        (tokListMatch_nil _))))))))))))))
    have hA := tlm_pushRangeN 2 (b.e2 + 17) 8 rd.A hl.2.2.2.2.1 g2a
    have hAA := tlm_pushRangeN 1 (b.e1 + 16) 8 rd.AA hl.2.2.2.2.2.2.2.2.1 g1aa
    have hBB := tlm_popRangeN 0 (b.e0 + 16) 8 rd.BB hl.2.2.2.2.2.2.2.2.2.1 g0bb
    have hT : TokListMatch S (popRange 0 (b.e0 + 24) 3)
        [.fifoPop 0 (rd.tSq.getD 5 0#32), .fifoPop 0 (rd.tSq.getD 6 0#32),
         .fifoPop 0 (rd.tSq.getD 7 0#32)] := by
      simp only [popRange, List.range_succ, List.range_zero, List.map_cons,
        List.map_nil, List.cons_append, List.nil_append]
      exact tlm_pop g0t5 (tlm_pop g0t6 (tlm_pop g0t7 (tokListMatch_nil _)))
    have hRh := tlm_pushRangeN 3 (b.e3 + 33) 11 rd.rHi hl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 g3rh
    have hAll := tlm_push g2m (tokListMatch_append hSw
      (tlm_evSet (c0CswapDoneMask iter)
      (tlm_pop (by simpa only [rot7, List.getD_cons_zero, Nat.add_zero] using g0z2s 0 (by decide))
      (tlm_push (by simpa only [rot7, List.getD_cons_zero, Nat.add_zero] using g1x2s 0 (by decide))
      (tokListMatch_append hAdd7 (tlm_evWait (c0X3WaitMask iter)
      (tokListMatch_append hA (tokListMatch_append hAA (tokListMatch_append hBB
      (tokListMatch_append hT (tokListMatch_append hRh (tlm_evWait (c0BarWaitMask iter)
        (tokListMatch_nil _)))))))))))))
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using hAll
  | 1, _ =>
    dsimp only [ladRoundToks, c1RoundTr]
    have hPushBb : ioOps (c1PushBbTr (ladder4Round u' kt st).BB) =
        (ladder4Round u' kt st).BB.map (.fifoPush 0) := by
      have hbb := hl.2.2.2.2.2.2.2.2.2.1
      generalize (ladder4Round u' kt st).BB = bb at hbb ⊢
      match bb, hbb with | [_, _, _, _, _, _, _, _], _ => rfl
    have hPopAa : ioOps (((ladder4Round u' kt st).AA.map fun w =>
        [(0x0d04#32, BioIoOp.fifoPop 1 w), (0x0d06#32, .pure), (0x0d08#32, .pure),
         (0x0d0a#32, .pure), (0x0d0c#32, .pure)]).flatten) =
        (ladder4Round u' kt st).AA.map (.fifoPop 1) := by
      have haa := hl.2.2.2.2.2.2.2.2.1
      generalize (ladder4Round u' kt st).AA = aa at haa ⊢
      match aa, haa with | [_, _, _, _, _, _, _, _], _ => rfl
    have hSh : ioOps (c1ScalarShiftTr iter) = [.evWait (c1BarWaitMask iter)] := by
      unfold c1ScalarShiftTr; simp only [ioOps_append]; split
      · rfl
      · split <;> rfl
    simp only [ioOps_append, ioOps_cswap2xTr _ _ _ _ _ hz2 hz3,
      ioOps_c1FeSubX17HeadTr _ _ _ _ hl.1 hl.2.1 hl.2.2.2.2.2.1,
      ioOps_feSqr012Tr, hPushBb, hPopAa, ioOps_c1FeSubTr, ioOps_c1FeMaddA24Tr, ioOps_c1FeMulTr, hSh]
    simp only [ioOps, isIoOp, List.map, List.filter, List.nil_append, List.append_nil,
      List.cons_append]
    have hSw := tokListMatch_altPushPop hz2 hz3 g3z2 g1z3
    have hSub : TokListMatch S (altPushPop 0 1 (b.e0 + 8) (b.e1 + 8) 8)
        [.fifoPush 0 (rd.z2s.getD 7 0#32), .fifoPop 1 (rd.x2s.getD 7 0#32),
         .fifoPush 0 (rd.z2s.getD 0 0#32), .fifoPop 1 (rd.x2s.getD 0 0#32),
         .fifoPush 0 (rd.z2s.getD 1 0#32), .fifoPop 1 (rd.x2s.getD 1 0#32),
         .fifoPush 0 (rd.z2s.getD 2 0#32), .fifoPop 1 (rd.x2s.getD 2 0#32),
         .fifoPush 0 (rd.z2s.getD 3 0#32), .fifoPop 1 (rd.x2s.getD 3 0#32),
         .fifoPush 0 (rd.z2s.getD 4 0#32), .fifoPop 1 (rd.x2s.getD 4 0#32),
         .fifoPush 0 (rd.z2s.getD 5 0#32), .fifoPop 1 (rd.x2s.getD 5 0#32),
         .fifoPush 0 (rd.z2s.getD 6 0#32), .fifoPop 1 (rd.x2s.getD 6 0#32)] := by
      have := tokListMatch_altPushPop (S := S) (pf := 0) (gf := 1) (pb := b.e0 + 8) (gb := b.e1 + 8)
        (a := rot7 rd.z2s) (b := rot7 rd.x2s) rfl rfl
        (fun i hi => by
          have h := g0z2s i hi
          rw [getD_eq_getElem' (rot7 (ladder4Round u' kt st).z2s) 0#32 (by simpa [rot7] using
            hi)] at h
          exact h)
        (fun i hi => by
          have h := g1x2s i hi
          rw [getD_eq_getElem' (rot7 (ladder4Round u' kt st).x2s) 0#32 (by simpa [rot7] using
            hi)] at h
          exact h)
      simpa only [rot7, List.zipWith, List.flatten_cons, List.flatten_nil, List.cons_append,
        List.nil_append, List.append_nil] using this
    have hB := tlm_pushRangeN 3 (b.e3 + 17) 8 rd.B hl.2.2.2.2.2.1 g3b
    have hBB := tlm_pushRangeN 0 (b.e0 + 16) 8 rd.BB hl.2.2.2.2.2.2.2.2.2.1 g0bb
    have hAA := tlm_popRangeN 1 (b.e1 + 16) 8 rd.AA hl.2.2.2.2.2.2.2.2.1 g1aa
    have hAll := tlm_push g3m (tokListMatch_append hSw
      (tlm_evWait (c1CswapWaitMask iter) (tokListMatch_append hSub (tlm_evWait (c1X3WaitMask iter)
      (tokListMatch_append hB (tokListMatch_append hBB (tokListMatch_append hAA
      (tlm_evSet (c1AaDoneMask iter) (tlm_evWait (c1BarWaitMask iter) (tokListMatch_nil _))))))))))
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using hAll
  | 2, _ =>
    dsimp only [ladRoundToks, c2RoundTr]
    simp only [ioOps_append, ioOps_c2Cswap8Tr _ _ hx3 hx2,
      ioOps_c2FeSubX18BTr _ _ hl.2.2.1 hl.2.2.2.1,
      ioOps_c2FeMulTr _ hl.2.2.2.2.1,
      ioOps_c2FeAddX18HeadTr _ _ hl.2.2.2.2.2.2.2.2.2.2.1 hl.2.2.2.2.2.2.2.2.2.2.2.1,
      ioOps_feSqr012Tr, ioOps_mul3RowsTr _ _ _ _ _ _ _ hl.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    simp only [ioOps, isIoOp, List.map, List.filter, List.nil_append, List.append_nil,
      List.cons_append]
    have hSw := tokListMatch_altPushPop hx3 hx2 g0x3 g2x2
    have hSub7 : TokListMatch S (altPushPop 3 2 (b.e3 + 10) (b.e2 + 10) 7)
        [.fifoPush 3 (rd.x3s.getD 0 0#32), .fifoPop 2 (rd.z3s.getD 0 0#32),
         .fifoPush 3 (rd.x3s.getD 1 0#32), .fifoPop 2 (rd.z3s.getD 1 0#32),
         .fifoPush 3 (rd.x3s.getD 2 0#32), .fifoPop 2 (rd.z3s.getD 2 0#32),
         .fifoPush 3 (rd.x3s.getD 3 0#32), .fifoPop 2 (rd.z3s.getD 3 0#32),
         .fifoPush 3 (rd.x3s.getD 4 0#32), .fifoPop 2 (rd.z3s.getD 4 0#32),
         .fifoPush 3 (rd.x3s.getD 5 0#32), .fifoPop 2 (rd.z3s.getD 5 0#32),
         .fifoPush 3 (rd.x3s.getD 6 0#32), .fifoPop 2 (rd.z3s.getD 6 0#32)] := by
      simp only [altPushPop, List.range_succ, List.range_zero, List.map_cons,
        List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
        List.cons_append, List.nil_append]
      exact tokListMatch_cons ⟨rfl, (by
          simpa only [rot7, List.getD_cons_zero, List.getD_cons_succ, Nat.add_assoc] using
            g3x3s 1 (by decide))⟩
        (tokListMatch_cons ⟨rfl, (by
          simpa only [rot7, List.getD_cons_zero, List.getD_cons_succ, Nat.add_assoc] using
            g2z3s 1 (by decide))⟩
        (tokListMatch_cons ⟨rfl, (by
          simpa only [rot7, List.getD_cons_zero, List.getD_cons_succ, Nat.add_assoc] using
            g3x3s 2 (by decide))⟩
        (tokListMatch_cons ⟨rfl, (by
          simpa only [rot7, List.getD_cons_zero, List.getD_cons_succ, Nat.add_assoc] using
            g2z3s 2 (by decide))⟩
        (tokListMatch_cons ⟨rfl, (by
          simpa only [rot7, List.getD_cons_zero, List.getD_cons_succ, Nat.add_assoc] using
            g3x3s 3 (by decide))⟩
        (tokListMatch_cons ⟨rfl, (by
          simpa only [rot7, List.getD_cons_zero, List.getD_cons_succ, Nat.add_assoc] using
            g2z3s 3 (by decide))⟩
        (tokListMatch_cons ⟨rfl, (by
          simpa only [rot7, List.getD_cons_zero, List.getD_cons_succ, Nat.add_assoc] using
            g3x3s 4 (by decide))⟩
        (tokListMatch_cons ⟨rfl, (by
          simpa only [rot7, List.getD_cons_zero, List.getD_cons_succ, Nat.add_assoc] using
            g2z3s 4 (by decide))⟩
        (tokListMatch_cons ⟨rfl, (by
          simpa only [rot7, List.getD_cons_zero, List.getD_cons_succ, Nat.add_assoc] using
            g3x3s 5 (by decide))⟩
        (tokListMatch_cons ⟨rfl, (by
          simpa only [rot7, List.getD_cons_zero, List.getD_cons_succ, Nat.add_assoc] using
            g2z3s 5 (by decide))⟩
        (tokListMatch_cons ⟨rfl, (by
          simpa only [rot7, List.getD_cons_zero, List.getD_cons_succ, Nat.add_assoc] using
            g3x3s 6 (by decide))⟩
        (tokListMatch_cons ⟨rfl, (by
          simpa only [rot7, List.getD_cons_zero, List.getD_cons_succ, Nat.add_assoc] using
            g2z3s 6 (by decide))⟩
        (tokListMatch_cons ⟨rfl, (by
          simpa only [rot7, List.getD_cons_zero, List.getD_cons_succ, Nat.add_assoc] using
            g3x3s 7 (by decide))⟩
        (tokListMatch_cons ⟨rfl, (by
          simpa only [rot7, List.getD_cons_zero, List.getD_cons_succ, Nat.add_assoc] using
            g2z3s 7 (by decide))⟩
        (tokListMatch_nil _))))))))))))))
    have hA := tlm_popRangeN 2 (b.e2 + 17) 8 rd.A hl.2.2.2.2.1 g2a
    have hAdd : TokListMatch S (altPushPop 3 2 (b.e3 + 25) (b.e2 + 25) 8)
        [.fifoPush 3 (rd.DA.getD 7 0#32), .fifoPop 2 (rd.CB.getD 7 0#32),
         .fifoPush 3 (rd.DA.getD 0 0#32), .fifoPop 2 (rd.CB.getD 0 0#32),
         .fifoPush 3 (rd.DA.getD 1 0#32), .fifoPop 2 (rd.CB.getD 1 0#32),
         .fifoPush 3 (rd.DA.getD 2 0#32), .fifoPop 2 (rd.CB.getD 2 0#32),
         .fifoPush 3 (rd.DA.getD 3 0#32), .fifoPop 2 (rd.CB.getD 3 0#32),
         .fifoPush 3 (rd.DA.getD 4 0#32), .fifoPop 2 (rd.CB.getD 4 0#32),
         .fifoPush 3 (rd.DA.getD 5 0#32), .fifoPop 2 (rd.CB.getD 5 0#32),
         .fifoPush 3 (rd.DA.getD 6 0#32), .fifoPop 2 (rd.CB.getD 6 0#32)] := by
      have := tokListMatch_altPushPop (S := S) (pf := 3) (gf := 2) (pb := b.e3 + 25) (gb :=
        b.e2 + 25)
        (a := rot7 rd.DA) (b := rot7 rd.CB) rfl rfl
        (fun i hi => by
          have h := g3da i hi
          rw [getD_eq_getElem' (rot7 (ladder4Round u' kt st).DA) 0#32 (by simpa [rot7] using
            hi)] at h
          exact h)
        (fun i hi => by
          have h := g2cb i hi
          rw [getD_eq_getElem' (rot7 (ladder4Round u' kt st).CB) 0#32 (by simpa [rot7] using
            hi)] at h
          exact h)
      simpa only [rot7, List.zipWith, List.flatten_cons, List.flatten_nil, List.cons_append,
        List.nil_append, List.append_nil] using this
    have hT : TokListMatch S (popRange 2 (b.e2 + 33) 3)
        [.fifoPop 2 (rd.tSq.getD 2 0#32), .fifoPop 2 (rd.tSq.getD 3 0#32),
         .fifoPop 2 (rd.tSq.getD 4 0#32)] := by
      simp only [popRange, List.range_succ, List.range_zero, List.map_cons,
        List.map_nil, List.cons_append, List.nil_append]
      exact tlm_pop g2t2 (tlm_pop g2t3 (tlm_pop g2t4 (tokListMatch_nil _)))
    have hRm := tlm_pushRangeN 1 (b.e1 + 24) 11 rd.rMid hl.2.2.2.2.2.2.2.2.2.2.2.2.2.1 g1rm
    have hAll := tlm_pop g2m (tokListMatch_append hSw
      (tlm_pop (by simpa only [rot7, List.getD_cons_zero, Nat.add_zero] using g2z3s 0 (by decide))
      (tlm_push (by simpa only [rot7, List.getD_cons_zero, Nat.add_zero] using g3x3s 0 (by decide))
      (tokListMatch_append hSub7 (tokListMatch_append hA (tlm_evWait (c2AaWaitMask iter)
      (tokListMatch_append hAdd (tokListMatch_append hT (tokListMatch_append hRm
      (tlm_evWait (c2BarWaitMask iter) (tokListMatch_nil _)))))))))))
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using hAll
  | 3, _ =>
    dsimp only [ladRoundToks, c3RoundTr]
    simp only [ioOps_append, ioOps_cswap2xTr _ _ _ _ _ hz3 hz2,
      ioOps_c3FeAddX19Tr _ _ _ hl.2.2.2.1 hl.2.2.1,
      ioOps_c3FeMulTr _ hl.2.2.2.2.2.1,
      ioOps_c3FeSubX19AHeadTr _ _ hl.2.2.2.2.2.2.2.2.2.2.1 hl.2.2.2.2.2.2.2.2.2.2.2.1,
      ioOps_c3FeSqrStreamTTr _ hl.2.2.2.2.2.2.2.2.2.2.2.2.1,
      ioOps_c3MulLo2Tr _ _ hl.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    simp only [ioOps, isIoOp, List.map, List.filter, List.nil_append, List.append_nil,
      List.cons_append]
    have hSw := tokListMatch_altPushPop hz3 hz2 g1z3 g3z2
    have hAdd : TokListMatch S (altPushPop 2 3 (b.e2 + 9) (b.e3 + 9) 8)
        [.fifoPush 2 (rd.z3s.getD 7 0#32), .fifoPop 3 (rd.x3s.getD 7 0#32),
         .fifoPush 2 (rd.z3s.getD 0 0#32), .fifoPop 3 (rd.x3s.getD 0 0#32),
         .fifoPush 2 (rd.z3s.getD 1 0#32), .fifoPop 3 (rd.x3s.getD 1 0#32),
         .fifoPush 2 (rd.z3s.getD 2 0#32), .fifoPop 3 (rd.x3s.getD 2 0#32),
         .fifoPush 2 (rd.z3s.getD 3 0#32), .fifoPop 3 (rd.x3s.getD 3 0#32),
         .fifoPush 2 (rd.z3s.getD 4 0#32), .fifoPop 3 (rd.x3s.getD 4 0#32),
         .fifoPush 2 (rd.z3s.getD 5 0#32), .fifoPop 3 (rd.x3s.getD 5 0#32),
         .fifoPush 2 (rd.z3s.getD 6 0#32), .fifoPop 3 (rd.x3s.getD 6 0#32)] := by
      have := tokListMatch_altPushPop (S := S) (pf := 2) (gf := 3) (pb := b.e2 + 9) (gb := b.e3 + 9)
        (a := rot7 rd.z3s) (b := rot7 rd.x3s) rfl rfl
        (fun i hi => by
          have h := g2z3s i hi
          rw [getD_eq_getElem' (rot7 (ladder4Round u' kt st).z3s) 0#32 (by simpa [rot7] using
            hi)] at h
          exact h)
        (fun i hi => by
          have h := g3x3s i hi
          rw [getD_eq_getElem' (rot7 (ladder4Round u' kt st).x3s) 0#32 (by simpa [rot7] using
            hi)] at h
          exact h)
      simpa only [rot7, List.zipWith, List.flatten_cons, List.flatten_nil, List.cons_append,
        List.nil_append, List.append_nil] using this
    have hB := tlm_popRangeN 3 (b.e3 + 17) 8 rd.B hl.2.2.2.2.2.1 g3b
    have hSub7 : TokListMatch S (altPushPop 2 3 (b.e2 + 26) (b.e3 + 26) 7)
        [.fifoPush 2 (rd.CB.getD 0 0#32), .fifoPop 3 (rd.DA.getD 0 0#32),
         .fifoPush 2 (rd.CB.getD 1 0#32), .fifoPop 3 (rd.DA.getD 1 0#32),
         .fifoPush 2 (rd.CB.getD 2 0#32), .fifoPop 3 (rd.DA.getD 2 0#32),
         .fifoPush 2 (rd.CB.getD 3 0#32), .fifoPop 3 (rd.DA.getD 3 0#32),
         .fifoPush 2 (rd.CB.getD 4 0#32), .fifoPop 3 (rd.DA.getD 4 0#32),
         .fifoPush 2 (rd.CB.getD 5 0#32), .fifoPop 3 (rd.DA.getD 5 0#32),
         .fifoPush 2 (rd.CB.getD 6 0#32), .fifoPop 3 (rd.DA.getD 6 0#32)] := by
      simp only [altPushPop, List.range_succ, List.range_zero, List.map_cons,
        List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
        List.cons_append, List.nil_append]
      have hs1 := fun i hi => by
        simpa only [rot7, List.getD_cons_zero, List.getD_cons_succ, Nat.add_assoc] using g2cb i hi
      have hs2 := fun i hi => by
        simpa only [rot7, List.getD_cons_zero, List.getD_cons_succ, Nat.add_assoc] using g3da i hi
      exact tokListMatch_cons ⟨rfl, hs1 1 (by decide)⟩ (tokListMatch_cons ⟨rfl, hs2 1 (by decide)⟩
        (tokListMatch_cons ⟨rfl, hs1 2 (by decide)⟩ (tokListMatch_cons ⟨rfl, hs2 2 (by decide)⟩
        (tokListMatch_cons ⟨rfl, hs1 3 (by decide)⟩ (tokListMatch_cons ⟨rfl, hs2 3 (by decide)⟩
        (tokListMatch_cons ⟨rfl, hs1 4 (by decide)⟩ (tokListMatch_cons ⟨rfl, hs2 4 (by decide)⟩
        (tokListMatch_cons ⟨rfl, hs1 5 (by decide)⟩ (tokListMatch_cons ⟨rfl, hs2 5 (by decide)⟩
        (tokListMatch_cons ⟨rfl, hs1 6 (by decide)⟩ (tokListMatch_cons ⟨rfl, hs2 6 (by decide)⟩
        (tokListMatch_cons ⟨rfl, hs1 7 (by decide)⟩ (tokListMatch_cons ⟨rfl, hs2 7 (by decide)⟩
        (tokListMatch_nil _))))))))))))))
    have hT2 : TokListMatch S (pushRange 2 (b.e2 + 33) 3)
        [.fifoPush 2 (rd.tSq.getD 2 0#32), .fifoPush 2 (rd.tSq.getD 3 0#32),
         .fifoPush 2 (rd.tSq.getD 4 0#32)] := by
      simp only [pushRange, List.range_succ, List.range_zero, List.map_cons,
        List.map_nil, List.cons_append, List.nil_append]
      exact tokListMatch_cons ⟨rfl, g2t2⟩ (tokListMatch_cons ⟨rfl, g2t3⟩
        (tokListMatch_cons ⟨rfl, g2t4⟩ (tokListMatch_nil _)))
    have hT0 : TokListMatch S (pushRange 0 (b.e0 + 24) 3)
        [.fifoPush 0 (rd.tSq.getD 5 0#32), .fifoPush 0 (rd.tSq.getD 6 0#32),
         .fifoPush 0 (rd.tSq.getD 7 0#32)] := by
      simp only [pushRange, List.range_succ, List.range_zero, List.map_cons,
        List.map_nil, List.cons_append, List.nil_append]
      exact tokListMatch_cons ⟨rfl, g0t5⟩ (tokListMatch_cons ⟨rfl, g0t6⟩
        (tokListMatch_cons ⟨rfl, g0t7⟩ (tokListMatch_nil _)))
    have hm1' : ∀ i (hi : i < 11), (S 1).getD (b.e1 + 24 + i) none = some (rd.rMid.getD i 0#32) :=
      fun i hi => by
        rw [g1rm i hi, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (hl.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸ hi)]
        rfl
    have hh3' : ∀ i (hi : i < 11), (S 3).getD (b.e3 + 33 + i) none = some (rd.rHi.getD i 0#32) :=
      fun i hi => by
        rw [g3rh i hi, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (hl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸ hi)]
        rfl
    have hLo2 : TokListMatch S
        [.pop 1 (b.e1 + 24), .pop 1 (b.e1 + 25), .pop 1 (b.e1 + 26),
         .pop 1 (b.e1 + 27), .pop 3 (b.e3 + 33),
         .pop 1 (b.e1 + 28), .pop 3 (b.e3 + 34),
         .pop 1 (b.e1 + 29), .pop 3 (b.e3 + 35),
         .pop 1 (b.e1 + 30), .pop 3 (b.e3 + 36),
         .pop 1 (b.e1 + 31), .pop 3 (b.e3 + 37),
         .pop 1 (b.e1 + 32), .pop 3 (b.e3 + 38),
         .pop 1 (b.e1 + 33), .pop 3 (b.e3 + 39),
         .pop 1 (b.e1 + 34), .pop 3 (b.e3 + 40),
         .pop 3 (b.e3 + 41), .pop 3 (b.e3 + 42), .pop 3 (b.e3 + 43),
         .evClr (c3ClrMask iter), .evSet (c3BarrierMask iter)]
        [.fifoPop 1 (rd.rMid.getD 0 0#32), .fifoPop 1 (rd.rMid.getD 1 0#32),
          .fifoPop 1 (rd.rMid.getD 2 0#32),
         .fifoPop 1 (rd.rMid.getD 3 0#32), .fifoPop 3 (rd.rHi.getD 0 0#32),
         .fifoPop 1 (rd.rMid.getD 4 0#32), .fifoPop 3 (rd.rHi.getD 1 0#32),
         .fifoPop 1 (rd.rMid.getD 5 0#32), .fifoPop 3 (rd.rHi.getD 2 0#32),
         .fifoPop 1 (rd.rMid.getD 6 0#32), .fifoPop 3 (rd.rHi.getD 3 0#32),
         .fifoPop 1 (rd.rMid.getD 7 0#32), .fifoPop 3 (rd.rHi.getD 4 0#32),
         .fifoPop 1 (rd.rMid.getD 8 0#32), .fifoPop 3 (rd.rHi.getD 5 0#32),
         .fifoPop 1 (rd.rMid.getD 9 0#32), .fifoPop 3 (rd.rHi.getD 6 0#32),
         .fifoPop 1 (rd.rMid.getD 10 0#32), .fifoPop 3 (rd.rHi.getD 7 0#32),
         .fifoPop 3 (rd.rHi.getD 8 0#32), .fifoPop 3 (rd.rHi.getD 9 0#32),
           .fifoPop 3 (rd.rHi.getD 10 0#32),
         .evClr (c3ClrMask iter), .evSet (c3BarrierMask iter)] :=
      tokListMatch_cons ⟨rfl, by simpa [Nat.add_assoc] using hm1' 0 (by decide)⟩
      (tokListMatch_cons ⟨rfl, by simpa [Nat.add_assoc] using hm1' 1 (by decide)⟩
      (tokListMatch_cons ⟨rfl, by simpa [Nat.add_assoc] using hm1' 2 (by decide)⟩
      (tokListMatch_cons ⟨rfl, by simpa [Nat.add_assoc] using hm1' 3 (by decide)⟩
      (tokListMatch_cons ⟨rfl, by simpa [Nat.add_assoc] using hh3' 0 (by decide)⟩
      (tokListMatch_cons ⟨rfl, by simpa [Nat.add_assoc] using hm1' 4 (by decide)⟩
      (tokListMatch_cons ⟨rfl, by simpa [Nat.add_assoc] using hh3' 1 (by decide)⟩
      (tokListMatch_cons ⟨rfl, by simpa [Nat.add_assoc] using hm1' 5 (by decide)⟩
      (tokListMatch_cons ⟨rfl, by simpa [Nat.add_assoc] using hh3' 2 (by decide)⟩
      (tokListMatch_cons ⟨rfl, by simpa [Nat.add_assoc] using hm1' 6 (by decide)⟩
      (tokListMatch_cons ⟨rfl, by simpa [Nat.add_assoc] using hh3' 3 (by decide)⟩
      (tokListMatch_cons ⟨rfl, by simpa [Nat.add_assoc] using hm1' 7 (by decide)⟩
      (tokListMatch_cons ⟨rfl, by simpa [Nat.add_assoc] using hh3' 4 (by decide)⟩
      (tokListMatch_cons ⟨rfl, by simpa [Nat.add_assoc] using hm1' 8 (by decide)⟩
      (tokListMatch_cons ⟨rfl, by simpa [Nat.add_assoc] using hh3' 5 (by decide)⟩
      (tokListMatch_cons ⟨rfl, by simpa [Nat.add_assoc] using hm1' 9 (by decide)⟩
      (tokListMatch_cons ⟨rfl, by simpa [Nat.add_assoc] using hh3' 6 (by decide)⟩
      (tokListMatch_cons ⟨rfl, by simpa [Nat.add_assoc] using hm1' 10 (by decide)⟩
      (tokListMatch_cons ⟨rfl, by simpa [Nat.add_assoc] using hh3' 7 (by decide)⟩
      (tokListMatch_cons ⟨rfl, by simpa [Nat.add_assoc] using hh3' 8 (by decide)⟩
      (tokListMatch_cons ⟨rfl, by simpa [Nat.add_assoc] using hh3' 9 (by decide)⟩
      (tokListMatch_cons ⟨rfl, by simpa [Nat.add_assoc] using hh3' 10 (by decide)⟩
      (tlm_evClr (c3ClrMask iter) (tlm_evSet (c3BarrierMask iter) (tokListMatch_nil
        _))))))))))))))))))))))))
    have hAll := tlm_pop g3m (tokListMatch_append hSw
      (tlm_evWait (c3CswapWaitMask iter) (tokListMatch_append hAdd (tlm_evSet (c3X3DoneMask iter)
      (tokListMatch_append hB
      (tlm_pop (by simpa only [rot7, List.getD_cons_zero, Nat.add_zero] using g3da 0 (by decide))
      (tlm_push (by simpa only [rot7, List.getD_cons_zero, Nat.add_zero] using g2cb 0 (by decide))
      (tokListMatch_append hSub7 (tokListMatch_append hT2 (tokListMatch_append hT0 hLo2))))))))))
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using hAll

private theorem tokListMatch_ladLoop {S : FifoId → List (Option (BitVec 32))}
    {k' u' : List (BitVec 32)} (hu : u'.length = 8) :
    ∀ (n r : Nat) (st : Ladder4State),
      st.x2.length = 8 → st.z2.length = 8 → st.x3.length = 8 → st.z3.length = 8 →
      (∀ fid : FifoId, ∃ pref suff,
        S fid = pref ++ ladLoopStream k' u' n st fid ++ suff ∧
        pref.length = (x4BaseLad r).get fid) →
      ∀ cid : CoreId,
        TokListMatch S (ladLoopToks n r cid)
          (ioOps (match cid.val with
            | 0 => c0LadderLoopTr k' u' n st | 1 => c1LadderLoopTr k' u' n st
            | 2 => c2LadderLoopTr k' u' n st | _ => c3LadderLoopTr k' u' n st)) := by
  intro n
  induction n with
  | zero =>
    intro r st _ _ _ _ _ cid
    rcases cid with ⟨c, hc⟩
    match c, hc with
    | 0, _ | 1, _ | 2, _ | 3, _ => exact tokListMatch_nil S
  | succ m ih =>
    intro r st hx2 hz2 hx3 hz3 hS cid
    have hl := drv_ladder4Round_lens hu (kt := scalarBitMask k' m) hx2 hz2 hx3 hz3
    have hChunk : ∀ fid : FifoId,
        ∀ i < (match fid.val with | 0 => 27 | 1 => 35 | 2 => 36 | _ => 44),
          (S fid).getD ((x4BaseLad r).get fid + i) none =
            (ladStreamChunk st (ladder4Round u' (scalarBitMask k' m) st) fid).getD i none := by
      intro fid i hi
      obtain ⟨pref, suff, hEq, hLen⟩ := hS fid
      rw [← hLen]
      have hL := ladStreamChunk_length hu (kt := scalarBitMask k' m) hx2 hz2 hx3 hz3 fid
      exact stream_get_slice (by simpa [ladLoopStream, List.append_assoc] using hEq) (hL ▸ hi)
    have hNextS : ∀ fid : FifoId, ∃ pref suff,
        S fid = pref ++ ladLoopStream k' u' m (ladder4Round u' (scalarBitMask k' m) st).next fid ++
          suff ∧
        pref.length = (x4BaseLad (r + 1)).get fid := by
      intro fid
      obtain ⟨pref, suff, hEq, hLen⟩ := hS fid
      refine ⟨pref ++ ladStreamChunk st (ladder4Round u' (scalarBitMask k' m) st) fid, suff, ?_, ?_⟩
      · simpa [ladLoopStream, List.append_assoc] using hEq
      · rw [List.length_append, hLen, ladStreamChunk_length hu hx2 hz2 hx3 hz3 fid]
        rcases fid with ⟨f, hf⟩
        match f, hf with
        | 0, _ | 1, _ | 2, _ | 3, _ => simp [x4BaseLad, Vec4.get]; omega
    rcases cid with ⟨c, hc⟩
    match c, hc with
    | 0, _ =>
      have hHead := tokListMatch_ladRound m (x4BaseLad r) hu hx2 hz2 hx3 hz3
        (hChunk 0) (hChunk 1) (hChunk 2) (hChunk 3) 0
      have hTail := ih (r + 1) (ladder4Round u' (scalarBitMask k' m) st).next
        hl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        hl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hNextS 0
      simp only [fid0_val] at hHead hTail
      change TokListMatch S (ladRoundToks m (x4BaseLad r) 0 ++ ladLoopToks m (r + 1) 0)
        (ioOps (c0RoundTr m st (ladder4Round u' (scalarBitMask k' m) st) ++
          c0LadderLoopTr k' u' m (ladder4Round u' (scalarBitMask k' m) st).next))
      rw [ioOps_append]; exact tokListMatch_append hHead hTail
    | 1, _ =>
      have hHead := tokListMatch_ladRound m (x4BaseLad r) hu hx2 hz2 hx3 hz3
        (hChunk 0) (hChunk 1) (hChunk 2) (hChunk 3) 1
      have hTail := ih (r + 1) (ladder4Round u' (scalarBitMask k' m) st).next
        hl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        hl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hNextS 1
      simp only [fid1_val] at hHead hTail
      change TokListMatch S (ladRoundToks m (x4BaseLad r) 1 ++ ladLoopToks m (r + 1) 1)
        (ioOps (c1RoundTr m st (ladder4Round u' (scalarBitMask k' m) st) ++
          c1LadderLoopTr k' u' m (ladder4Round u' (scalarBitMask k' m) st).next))
      rw [ioOps_append]; exact tokListMatch_append hHead hTail
    | 2, _ =>
      have hHead := tokListMatch_ladRound m (x4BaseLad r) hu hx2 hz2 hx3 hz3
        (hChunk 0) (hChunk 1) (hChunk 2) (hChunk 3) 2
      have hTail := ih (r + 1) (ladder4Round u' (scalarBitMask k' m) st).next
        hl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        hl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hNextS 2
      simp only [fid2_val] at hHead hTail
      change TokListMatch S (ladRoundToks m (x4BaseLad r) 2 ++ ladLoopToks m (r + 1) 2)
        (ioOps (c2RoundTr m st (ladder4Round u' (scalarBitMask k' m) st) ++
          c2LadderLoopTr k' u' m (ladder4Round u' (scalarBitMask k' m) st).next))
      rw [ioOps_append]; exact tokListMatch_append hHead hTail
    | 3, _ =>
      have hHead := tokListMatch_ladRound m (x4BaseLad r) hu hx2 hz2 hx3 hz3
        (hChunk 0) (hChunk 1) (hChunk 2) (hChunk 3) 3
      have hTail := ih (r + 1) (ladder4Round u' (scalarBitMask k' m) st).next
        hl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        hl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hNextS 3
      simp only [fid3_val] at hHead hTail
      change TokListMatch S (ladRoundToks m (x4BaseLad r) 3 ++ ladLoopToks m (r + 1) 3)
        (ioOps (c3RoundTr m st (ladder4Round u' (scalarBitMask k' m) st) ++
          c3LadderLoopTr k' u' m (ladder4Round u' (scalarBitMask k' m) st).next))
      rw [ioOps_append]; exact tokListMatch_append hHead hTail

private theorem tokListMatch_finInit {S : FifoId → List (Option (BitVec 32))}
    {st255 : Ladder4State} {z2f z2fr : List (BitVec 32)}
    (hx2 : st255.x2.length = 8) (hz2 : st255.z2.length = 8)
    (hx3 : st255.x3.length = 8) (hz3 : st255.z3.length = 8)
    (hz2f : z2f.length = 8) (hz2fr : z2fr.length = 8)
    (hS : ∀ fid : FifoId, ∃ pref suff,
      S fid = pref ++ finStreamChunk st255 z2f z2fr fid ++ suff ∧
      pref.length = x4BaseFin.get fid)
    (cid : CoreId) :
    TokListMatch S (finInitToks cid)
      (ioOps (match cid.val with
        | 0 => c0FinAndFreezeTr st255.x2 st255.x3 z2f z2fr
        | 1 => c1FinAndSgInitTr st255.z2 st255.z3 z2f z2fr
        | 2 => c2FinalCswapAndE0Tr st255.x3 st255.x2
        | _ => c3FinalCswapTr st255.z3 st255.z2)) := by
  have hF0 : (∀ i (hi : i < 8), (S 0).getD (x4BaseFin.e0 + i) none = some (st255.x3[i]'(hx3 ▸
    hi))) ∧
      (∀ i (hi : i < 8), (S 0).getD (x4BaseFin.e0 + 8 + i) none = some (z2f[i]'(hz2f ▸ hi))) := by
    obtain ⟨pref, suff, hEq, hLen⟩ := hS 0
    simp only [Vec4.get, fid0_val] at hLen
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · have h1 := stream_get_slice hEq (i := i) (by simp [finStreamChunk, hx3, hz2f]; omega)
      rw [hLen] at h1; rw [h1]; simp only [finStreamChunk, fid0_val, List.map_append]
      rw [getD_append_left' (by simp [hx3]; omega), getD_map_some (hx3 ▸ hi)]
    · have h1 := stream_get_slice hEq (i := 8 + i) (by simp [finStreamChunk, hx3, hz2f]; omega)
      rw [hLen] at h1; rw [show x4BaseFin.e0 + 8 + i = x4BaseFin.e0 + (8 + i) by omega, h1]
      simp only [finStreamChunk, fid0_val, List.map_append]
      rw [getD_append_right' (by simp [hx3]; try omega), show (st255.x3.map some).length =
        8 by simp [hx3],
        Nat.add_sub_cancel_left, getD_map_some (hz2f ▸ hi)]
  have hF1 : (∀ i (hi : i < 8), (S 1).getD (x4BaseFin.e1 + i) none = some (st255.z3[i]'(hz3 ▸
    hi))) ∧
      (∀ i (hi : i < 8), (S 1).getD (x4BaseFin.e1 + 8 + i) none = some (z2fr[i]'(hz2fr ▸ hi))) := by
    obtain ⟨pref, suff, hEq, hLen⟩ := hS 1
    simp only [Vec4.get, fid1_val] at hLen
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · have h1 := stream_get_slice hEq (i := i) (by simp [finStreamChunk, hz3, hz2fr]; omega)
      rw [hLen] at h1; rw [h1]; simp only [finStreamChunk, fid1_val, List.map_append]
      rw [getD_append_left' (by simp [hz3]; omega), getD_map_some (hz3 ▸ hi)]
    · have h1 := stream_get_slice hEq (i := 8 + i) (by simp [finStreamChunk, hz3, hz2fr]; omega)
      rw [hLen] at h1; rw [show x4BaseFin.e1 + 8 + i = x4BaseFin.e1 + (8 + i) by omega, h1]
      simp only [finStreamChunk, fid1_val, List.map_append]
      rw [getD_append_right' (by simp [hz3]; try omega), show (st255.z3.map some).length =
        8 by simp [hz3],
        Nat.add_sub_cancel_left, getD_map_some (hz2fr ▸ hi)]
  have hF2 : ∀ i (hi : i < 8), (S 2).getD (x4BaseFin.e2 + i) none = some (st255.x2[i]'(hx2 ▸
    hi)) := by
    obtain ⟨pref, suff, hEq, hLen⟩ := hS 2
    simp only [Vec4.get, fid2_val] at hLen
    intro i hi
    have h1 := stream_get_slice hEq (i := i) (by simp [finStreamChunk, hx2]; omega)
    rw [hLen] at h1; rw [h1]; simp only [finStreamChunk, fid2_val]; exact getD_map_some (hx2 ▸ hi)
  have hF3 : (∀ i (hi : i < 8), (S 3).getD (x4BaseFin.e3 + i) none = some (st255.z2[i]'(hz2 ▸
    hi))) ∧
      (S 3).getD (x4BaseFin.e3 + 8) none = some 0xffffffed#32 ∧
      (S 3).getD (x4BaseFin.e3 + 9) none = some 0xffffffff#32 ∧
      (S 3).getD (x4BaseFin.e3 + 10) none = some (z2fr.getD 0 0#32) ∧
      (S 3).getD (x4BaseFin.e3 + 11) none = some (z2fr.getD 1 0#32) := by
    obtain ⟨pref, suff, hEq, hLen⟩ := hS 3
    simp only [Vec4.get, fid3_val] at hLen
    have hget : ∀ k (hk : k < 12), (S 3).getD (x4BaseFin.e3 + k) none =
        (finStreamChunk st255 z2f z2fr 3).getD k none := fun k hk => by
      have h1 := stream_get_slice hEq (i := k) (by simp [finStreamChunk, fid3_val, hz2]; omega)
      rwa [hLen] at h1
    refine ⟨fun i hi => ?_, ?_, ?_, ?_, ?_⟩
    · rw [hget i (by omega)]; simp only [finStreamChunk, fid3_val, List.map_append]
      rw [getD_append_left' (by simp [hz2]; omega), getD_map_some (hz2 ▸ hi)]
    · rw [hget 8 (by omega)]; simp only [finStreamChunk, fid3_val, List.map_append]
      rw [getD_append_right' (by simp [hz2]; try omega), show (st255.z2.map some).length =
        8 by simp [hz2]]; rfl
    · rw [hget 9 (by omega)]; simp only [finStreamChunk, fid3_val, List.map_append]
      rw [getD_append_right' (by simp [hz2]; try omega), show (st255.z2.map some).length =
        8 by simp [hz2]]; rfl
    · rw [hget 10 (by omega)]; simp only [finStreamChunk, fid3_val, List.map_append]
      rw [getD_append_right' (by simp [hz2]; try omega), show (st255.z2.map some).length =
        8 by simp [hz2]]; rfl
    · rw [hget 11 (by omega)]; simp only [finStreamChunk, fid3_val, List.map_append]
      rw [getD_append_right' (by simp [hz2]; try omega), show (st255.z2.map some).length =
        8 by simp [hz2]]; rfl
  rcases cid with ⟨c, hc⟩
  match c, hc with
  | 0, _ =>
    dsimp only [finInitToks, c0FinAndFreezeTr]
    have hsw : ioOps ((List.zipWith (fun w2 w3 =>
        [(0x0dfe#32, BioIoOp.pure), (0x0e00#32, .fifoPush 2 w2), (0x0e02#32, .fifoPop 0 w3),
         (0x0e04#32, .pure), (0x0e06#32, .pure), (0x0e08#32, .pure), (0x0e0a#32, .pure),
         (0x0e0c#32, .pure), (0x0e0e#32, .pure), (0x0e10#32, .pure)]) st255.x2 st255.x3).flatten) =
        (List.zipWith (fun w2 w3 =>
          [BioIoOp.fifoPush 2 w2, BioIoOp.fifoPop 0 w3]) st255.x2 st255.x3).flatten := by
      rcases st255 with ⟨x2, z2, x3, z3, sw⟩; dsimp only at hx2 hx3 ⊢
      match x2, hx2, x3, hx3 with | [_, _, _, _, _, _, _, _], _, [_, _, _, _, _, _, _, _], _ => rfl
    have hpz : ioOps ((z2f.map fun w =>
        [(0x0e22#32, BioIoOp.fifoPop 0 w), (0x0e24#32, .pure), (0x0e26#32, .pure),
         (0x0e28#32, .pure), (0x0e2a#32, .pure)]).flatten) = z2f.map (.fifoPop 0) := by
      match z2f, hz2f with | [_, _, _, _, _, _, _, _], _ => rfl
    have hsz : ioOps ((z2fr.map fun w =>
        [(0x0e34#32, BioIoOp.pure), (0x0e36#32, .fifoPush 1 w), (0x0e38#32, .pure),
         (0x0e3a#32, .pure), (0x0e3c#32, .pure)]).flatten) = z2fr.map (.fifoPush 1) := by
      match z2fr, hz2fr with | [_, _, _, _, _, _, _, _], _ => rfl
    simp only [ioOps_append, hsw, hpz, hsz, ioOps_c0FeFreezeTr]
    simp only [ioOps, isIoOp, List.map, List.filter, List.nil_append, List.append_nil]
    have hAll := tokListMatch_append (tokListMatch_altPushPop hx2 hx3 hF2 hF0.1)
      (tlm_evClr 128#24 (tlm_evSet 1024#24
      (tokListMatch_append (tlm_popRangeN 0 (x4BaseFin.e0 + 8) 8 z2f hz2f hF0.2)
      (tlm_pushRangeN 1 (x4BaseFin.e1 + 8) 8 z2fr hz2fr hF1.2))))
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using hAll
  | 1, _ =>
    dsimp only [finInitToks, c1FinAndSgInitTr, c1PopnX17Tr]
    have hsw : ioOps ((List.zipWith (fun w2 w3 =>
        [(0x0d9e#32, BioIoOp.pure), (0x0da0#32, .fifoPush 3 w2), (0x0da2#32, .fifoPop 1 w3),
         (0x0da4#32, .pure), (0x0da6#32, .pure), (0x0da8#32, .pure), (0x0daa#32, .pure),
         (0x0dac#32, .pure), (0x0dae#32, .pure), (0x0db0#32, .pure)]) st255.z2 st255.z3).flatten) =
        (List.zipWith (fun w2 w3 =>
          [BioIoOp.fifoPush 3 w2, BioIoOp.fifoPop 1 w3]) st255.z2 st255.z3).flatten := by
      rcases st255 with ⟨x2, z2, x3, z3, sw⟩; dsimp only at hz2 hz3 ⊢
      match z2, hz2, z3, hz3 with | [_, _, _, _, _, _, _, _], _, [_, _, _, _, _, _, _, _], _ => rfl
    have hsz : ioOps ((z2f.map fun w =>
        [(0x0dc0#32, BioIoOp.pure), (0x0dc2#32, .fifoPush 0 w), (0x0dc4#32, .pure),
         (0x0dc6#32, .pure), (0x0dc8#32, .pure)]).flatten) = z2f.map (.fifoPush 0) := by
      match z2f, hz2f with | [_, _, _, _, _, _, _, _], _ => rfl
    have hpz : ioOps ((z2fr.map fun w =>
        [(0x0ec4#32, BioIoOp.fifoPop 1 w), (0x0ec6#32, .pure), (0x0ec8#32, .pure),
         (0x0eca#32, .pure), (0x0ecc#32, .pure)]).flatten) = z2fr.map (.fifoPop 1) := by
      match z2fr, hz2fr with | [_, _, _, _, _, _, _, _], _ => rfl
    simp only [ioOps_append, hsw, hsz, hpz]; rw [ioOps_replicate_pure _ _ rfl]
    simp only [ioOps, isIoOp, List.map, List.filter, List.nil_append, List.append_nil]
    have hFg : TokListMatch S (pushRange 3 (x4BaseFin.e3 + 8) 4)
        [.fifoPush 3 0xffffffed#32, .fifoPush 3 0xffffffff#32,
         .fifoPush 3 (z2fr.getD 0 0#32), .fifoPush 3 (z2fr.getD 1 0#32)] := by
      simp only [pushRange, List.range_succ, List.range_zero, List.map_cons,
        List.map_nil, List.cons_append, List.nil_append]
      exact tokListMatch_cons ⟨rfl, hF3.2.1⟩ (tokListMatch_cons ⟨rfl, hF3.2.2.1⟩
        (tokListMatch_cons ⟨rfl, hF3.2.2.2.1⟩ (tokListMatch_cons ⟨rfl,
          hF3.2.2.2.2⟩ (tokListMatch_nil _))))
    have hAll := tokListMatch_append (tokListMatch_altPushPop hz2 hz3 hF3.1 hF1.1)
      (tlm_evWait 1024#32 (tokListMatch_append
      (tlm_pushRangeN 0 (x4BaseFin.e0 + 8) 8 z2f hz2f hF0.2)
      (tokListMatch_append (tlm_popRangeN 1 (x4BaseFin.e1 + 8) 8 z2fr hz2fr hF1.2)
      (tokListMatch_append hFg (tlm_evSet 256#24 (tokListMatch_nil _))))))
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using hAll
  | 2, _ =>
    dsimp only [finInitToks, c2FinalCswapAndE0Tr]
    have hsw : ioOps ((List.zipWith (fun w3 w2 =>
        [(0x0e34#32, BioIoOp.pure), (0x0e36#32, .fifoPush 0 w3), (0x0e38#32, .fifoPop 2 w2),
         (0x0e3a#32, .pure), (0x0e3e#32, .pure), (0x0e40#32, .pure), (0x0e42#32,
           .pure)]) st255.x3 st255.x2).flatten) =
        (List.zipWith (fun w3 w2 =>
          [BioIoOp.fifoPush 0 w3, BioIoOp.fifoPop 2 w2]) st255.x3 st255.x2).flatten := by
      rcases st255 with ⟨x2, z2, x3, z3, sw⟩; dsimp only at hx2 hx3 ⊢
      match x3, hx3, x2, hx2 with | [_, _, _, _, _, _, _, _], _, [_, _, _, _, _, _, _, _], _ => rfl
    simp only [ioOps_append, hsw]; rw [ioOps_replicate_pure _ _ rfl]
    simp only [ioOps, isIoOp, List.map, List.filter, List.nil_append, List.append_nil]
    exact tokListMatch_altPushPop hx3 hx2 hF0.1 hF2
  | 3, _ =>
    dsimp only [finInitToks, c3FinalCswapTr]
    have hsw : ioOps ((List.zipWith (fun w3 w2 =>
        [(0x0f30#32, BioIoOp.pure), (0x0f32#32, .fifoPop 3 w2), (0x0f34#32, .fifoPush 1 w3),
         (0x0f36#32, .pure), (0x0f38#32, .pure), (0x0f3a#32, .pure)]) st255.z3 st255.z2).flatten) =
        (List.zipWith (fun w3 w2 =>
          [BioIoOp.fifoPop 3 w2, BioIoOp.fifoPush 1 w3]) st255.z3 st255.z2).flatten := by
      rcases st255 with ⟨x2, z2, x3, z3, sw⟩; dsimp only at hz2 hz3 ⊢
      match z3, hz3, z2, hz2 with | [_, _, _, _, _, _, _, _], _, [_, _, _, _, _, _, _, _], _ => rfl
    simp only [ioOps_append, hsw]
    simp only [ioOps, isIoOp, List.map, List.filter, List.nil_append]
    exact tokListMatch_altPopPush hz2 hz3 hF3.1 hF1.1

private theorem tokListMatch_sgLoop {S : FifoId → List (Option (BitVec 32))}
    {z2fr : List (BitVec 32)} (_ : z2fr.length = 8)
    (hF3_init :
      (S 3).getD (x4BaseSg0.e3 - 4) none = some ((sg4Init z2fr).f.getD 0 0#32) ∧
      (S 3).getD (x4BaseSg0.e3 - 3) none = some ((sg4Init z2fr).f.getD 1 0#32) ∧
      (S 3).getD (x4BaseSg0.e3 - 2) none = some ((sg4Init z2fr).g.getD 0 0#32) ∧
      (S 3).getD (x4BaseSg0.e3 - 1) none = some ((sg4Init z2fr).g.getD 1 0#32))
    (hS : ∀ (r : Nat), r < 19 →
      (S 0).getD (x4BaseSg r).e0 none = some (sg4Step r (sg4Run z2fr r)).fNew0 ∧
      (S 1).getD (x4BaseSg r).e1 none = some (sg4Step r (sg4Run z2fr r)).u ∧
      (S 1).getD ((x4BaseSg r).e1 + 1) none = some (sg4Step r (sg4Run z2fr r)).v ∧
      (S 1).getD ((x4BaseSg r).e1 + 2) none = some (sg4Step r (sg4Run z2fr r)).q ∧
      (S 1).getD ((x4BaseSg r).e1 + 3) none = some (sg4Step r (sg4Run z2fr r)).rr ∧
      (S 2).getD (x4BaseSg r).e2 none = some (sg4Step r (sg4Run z2fr r)).q ∧
      (S 2).getD ((x4BaseSg r).e2 + 1) none = some (sg4Step r (sg4Run z2fr r)).rr ∧
      (S 2).getD ((x4BaseSg r).e2 + 2) none = some (sg4Step r (sg4Run z2fr r)).u ∧
      (S 2).getD ((x4BaseSg r).e2 + 3) none = some (sg4Step r (sg4Run z2fr r)).v ∧
      (S 3).getD (x4BaseSg r).e3 none = some (sg4Step r (sg4Run z2fr r)).gNew0 ∧
      (r < 18 →
        (S 3).getD ((x4BaseSg r).e3 + 1) none =
          some ((sg4Step r (sg4Run z2fr r)).next.f.getD 0 0#32) ∧
        (S 3).getD ((x4BaseSg r).e3 + 2) none =
          some ((sg4Step r (sg4Run z2fr r)).next.f.getD 1 0#32) ∧
        (S 3).getD ((x4BaseSg r).e3 + 3) none =
          some ((sg4Step r (sg4Run z2fr r)).next.g.getD 0 0#32) ∧
        (S 3).getD ((x4BaseSg r).e3 + 4) none =
          some ((sg4Step r (sg4Run z2fr r)).next.g.getD 1 0#32))) :
    ∀ (n : Nat), n ≤ 19 → ∀ cid : CoreId,
      TokListMatch S (sgLoopToks n cid)
        (ioOps (match cid.val with
          | 0 => c0SgLoopTr z2fr n | 1 => c1SgLoopTr z2fr n
          | 2 => c2SgLoopTr z2fr n | _ => [])) := by
  intro n
  induction n with
  | zero =>
    intro _ cid; rcases cid with ⟨c, hc⟩
    match c, hc with | 0, _ | 1, _ | 2, _ | 3, _ => exact tokListMatch_nil S
  | succ r ih =>
    intro hr cid
    have hPrev := ih (by omega) cid
    have ⟨hf0, hu1, hv1, hq1, hrr1, hq2, hrr2, hu2, hv2, hg3, hfg3⟩ := hS r (by omega)
    have hFgIn :
        (S 3).getD ((x4BaseSg r).e3 - 4) none = some ((sg4Run z2fr r).f.getD 0 0#32) ∧
        (S 3).getD ((x4BaseSg r).e3 - 3) none = some ((sg4Run z2fr r).f.getD 1 0#32) ∧
        (S 3).getD ((x4BaseSg r).e3 - 2) none = some ((sg4Run z2fr r).g.getD 0 0#32) ∧
        (S 3).getD ((x4BaseSg r).e3 - 1) none = some ((sg4Run z2fr r).g.getD 1 0#32) := by
      cases r with
      | zero => simpa [x4BaseSg, sg4Run] using hF3_init
      | succ k =>
        have hpk := (hS k (by omega)).2.2.2.2.2.2.2.2.2.2 (by omega)
        have h1 : (x4BaseSg (k + 1)).e3 - 4 = (x4BaseSg k).e3 + 1 := by
          simp [x4BaseSg, x4BaseSg0, x4BaseFin, x4BaseLad]; omega
        have h2 : (x4BaseSg (k + 1)).e3 - 3 = (x4BaseSg k).e3 + 2 := by
          simp [x4BaseSg, x4BaseSg0, x4BaseFin, x4BaseLad]; omega
        have h3 : (x4BaseSg (k + 1)).e3 - 2 = (x4BaseSg k).e3 + 3 := by
          simp [x4BaseSg, x4BaseSg0, x4BaseFin, x4BaseLad]; omega
        have h4 : (x4BaseSg (k + 1)).e3 - 1 = (x4BaseSg k).e3 + 4 := by
          simp [x4BaseSg, x4BaseSg0, x4BaseFin, x4BaseLad]; omega
        rw [h1, h2, h3, h4]; exact hpk
    have hRound : TokListMatch S (sgRoundToks r cid)
        (ioOps (match cid.val with
          | 0 => c0SgRoundTr (sg4Step r (sg4Run z2fr r))
          | 1 => c1SgRoundTr r (sg4Step r (sg4Run z2fr r))
          | 2 => c2SgRoundTr r (sg4Run z2fr r) (sg4Step r (sg4Run z2fr r))
          | _ => [])) := by
      rcases cid with ⟨c, hc⟩
      match c, hc with
      | 0, _ =>
        dsimp only [sgRoundToks, c0SgRoundTr]
        simp only [ioOps_append, ioOps_c0DivstepsNTr]
        have h0 : ioOps [(0x0e48#32, .pure), (0x0e4a#32, .pure), (0x0e4c#32, .pure),
            (0x0e4e#32, .pure), (0x0e50#32, .pure), (0x0e52#32, .pure), (0x0e54#32, .pure)] = [] :=
              rfl
        have h1 : ∀ rd : Sg4Round, ioOps [(0x0e56#32, .pure), (0x0e58#32, .pure),
            (0x0e5a#32, .fifoPush 1 rd.u), (0x0e5c#32, .fifoPush 1 rd.v),
            (0x0e5e#32, .fifoPush 2 rd.q), (0x0e60#32, .fifoPush 2 rd.rr),
            (0x0e62#32, .fifoPush 1 rd.q), (0x0e64#32, .fifoPush 1 rd.rr),
            (0x0e66#32, .fifoPush 2 rd.u), (0x0e68#32, .fifoPush 2 rd.v),
            (0x0e6a#32, .fifoPop 0 rd.fNew0), (0x0e6c#32, .pure),
            (0x0e70#32, .pure), (0x0e72#32, .evWait 512#32),
            (0x0e74#32, .evClr 512#24), (0x0e76#32, .fifoPop 3 rd.gNew0),
            (0x0e78#32, .pure), (0x0e7a#32, .evSet 128#24), (0x0e7c#32, .pure)] =
            [.fifoPush 1 rd.u, .fifoPush 1 rd.v, .fifoPush 2 rd.q, .fifoPush 2 rd.rr,
             .fifoPush 1 rd.q, .fifoPush 1 rd.rr, .fifoPush 2 rd.u, .fifoPush 2 rd.v,
             .fifoPop 0 rd.fNew0, .evWait 512#32, .evClr 512#24, .fifoPop 3 rd.gNew0,
             .evSet 128#24] := fun _ => rfl
        have h2 : ioOps [(0x0e7e#32, .pure)] = [] := rfl
        simp only [List.append_nil]
        exact tokListMatch_cons ⟨rfl, hu1⟩ (tokListMatch_cons ⟨rfl, hv1⟩
          (tokListMatch_cons ⟨rfl, hq2⟩ (tokListMatch_cons ⟨rfl, hrr2⟩
          (tokListMatch_cons ⟨rfl, hq1⟩ (tokListMatch_cons ⟨rfl, hrr1⟩
          (tokListMatch_cons ⟨rfl, hu2⟩ (tokListMatch_cons ⟨rfl, hv2⟩
          (tokListMatch_cons ⟨rfl, hf0⟩ (tokListMatch_cons rfl
          (tokListMatch_cons rfl (tokListMatch_cons ⟨rfl, hg3⟩
          (tokListMatch_cons rfl (tokListMatch_nil _)))))))))))))
      | 1, _ =>
        dsimp only [sgRoundToks, c1SgRoundTr]
        have hif8 : ioOps (if r < 8 then [(0x0e58#32, BioIoOp.pure)] else []) = [] := by
          split <;> rfl
        simp only [ioOps_append, hif8, ioOps_c1SgUpdateFgTr]
        rw [ioOps_replicate_pure _ _ rfl]
        have hTail1 : TokListMatch S
            (if r < 18 then pushRange 3 ((x4BaseSg r).e3 + 1) 4 ++ [.evSet 256#24] else [])
            (ioOps (if r < 18 then
              [(0x0e9a#32, .pure), (0x0e9c#32,
                .fifoPush 3 ((sg4Step r (sg4Run z2fr r)).next.f.getD 0 0#32)),
               (0x0e9e#32, .pure), (0x0ea0#32,
                 .fifoPush 3 ((sg4Step r (sg4Run z2fr r)).next.f.getD 1 0#32)),
               (0x0ea2#32, .pure), (0x0ea4#32,
                 .fifoPush 3 ((sg4Step r (sg4Run z2fr r)).next.g.getD 0 0#32)),
               (0x0ea6#32, .pure), (0x0ea8#32,
                 .fifoPush 3 ((sg4Step r (sg4Run z2fr r)).next.g.getD 1 0#32)),
               (0x0eaa#32, .pure), (0x0eac#32, .pure), (0x0eb0#32, .evSet 256#24), (0x0eb2#32,
                 .pure)]
             else [])) := by
          by_cases h18 : r < 18
          · simp only [h18, ↓reduceIte, pushRange, List.range_succ, List.range_zero,
              List.map_cons, List.cons_append, List.nil_append,
              ioOps, isIoOp, List.map, List.filter]
            have ⟨a0, a1, a2, a3⟩ := hfg3 h18
            exact tokListMatch_cons ⟨rfl, by simpa using a0⟩
              (tokListMatch_cons ⟨rfl, by simpa [Nat.add_assoc] using a1⟩
              (tokListMatch_cons ⟨rfl, by simpa [Nat.add_assoc] using a2⟩
              (tokListMatch_cons ⟨rfl, by simpa [Nat.add_assoc] using a3⟩
              (tokListMatch_cons rfl (tokListMatch_nil _)))))
          · simp only [h18, ↓reduceIte]; exact tokListMatch_nil S
        have hAll :=
          tlm_pop hu1 (tlm_pop hv1 (tlm_push hf0 (tlm_pop hq1 (tlm_pop hrr1 (tlm_evWait 128#32
            (tlm_evClr 128#24 hTail1))))))
        have hP0 : ∀ rd : Sg4Round, ioOps [(0x0e08#32, .fifoPop 1 rd.u), (0x0e0a#32,
          .fifoPop 1 rd.v),
            (0x0e0c#32, .pure), (0x0e10#32, .pure),
            (0x0e14#32, .pure), (0x0e18#32, .pure), (0x0e1c#32, .pure), (0x0e20#32, .pure),
            (0x0e24#32, .pure), (0x0e26#32, .pure), (0x0e28#32, .pure), (0x0e2c#32, .pure),
            (0x0e2e#32, .pure), (0x0e30#32, .pure), (0x0e34#32, .pure), (0x0e38#32, .pure),
            (0x0e3a#32, .pure), (0x0e3c#32, .pure), (0x0e3e#32, .pure),
            (0x0e40#32, .fifoPush 0 rd.fNew0),
            (0x0e42#32, .fifoPop 1 rd.q), (0x0e44#32, .fifoPop 1 rd.rr),
            (0x0e46#32, .pure), (0x0e48#32, .pure), (0x0e4a#32, .pure),
            (0x0e4c#32, .pure), (0x0e50#32, .pure), (0x0e52#32, .pure), (0x0e54#32, .pure)] =
            [.fifoPop 1 rd.u, .fifoPop 1 rd.v, .fifoPush 0 rd.fNew0, .fifoPop 1 rd.q,
              .fifoPop 1 rd.rr] := fun _ => rfl
        have hP1 : ioOps [(0x0e5a#32, .pure), (0x0e5c#32, .pure), (0x0e5e#32, .pure),
            (0x0e60#32, .pure), (0x0e62#32, .pure), (0x0e64#32, .pure)] = [] := rfl
        have hP1b : ioOps [(0x0e66#32, .pure), (0x0e68#32, .pure), (0x0e6a#32, .pure),
            (0x0e6c#32, .pure), (0x0e6e#32, .pure), (0x0e70#32, .pure), (0x0e72#32, .pure)] = [] :=
              rfl
        have hP2 : ioOps [(0x0e74#32, .pure), (0x0e76#32, .pure), (0x0e78#32, .pure), (0x0e7a#32,
          .pure)] = [] := rfl
        have hP3 : ioOps [(0x0e88#32, .pure), (0x0e8c#32, .pure), (0x0e8e#32, .evWait 128#32),
            (0x0e90#32, .evClr 128#24), (0x0e92#32, .pure), (0x0e94#32, .pure), (0x0e98#32,
              .pure)] =
            [.evWait 128#32, .evClr 128#24] := rfl
        rw [hP0, hP1, hP1b, hP2, hP3]
        simpa only [List.nil_append, List.append_nil, List.cons_append] using hAll
      | 2, _ =>
        dsimp only [sgRoundToks, c2SgRoundTr]
        have hif18 : ioOps (if r < 18 then [] else [(0x0ee4#32, BioIoOp.pure)]) = [] := by
          split <;> rfl
        simp only [ioOps_append, hif18, ioOps_c2SgUpdateDeTr]
        rw [ioOps_replicate_pure _ _ rfl]
        have hP0 : ∀ (st : Sg4State) (rd : Sg4Round),
            ioOps [(0x0e60#32, .pure), (0x0e64#32, .pure), (0x0e66#32, .evWait 256#32),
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
             (0x0eb4#32, .pure), (0x0eb6#32, .pure), (0x0eb8#32, .pure), (0x0eba#32, .pure)] =
            [.evWait 256#32, .evClr 256#24,
             .fifoPop 3 (st.f.getD 0 0#32), .fifoPop 3 (st.f.getD 1 0#32),
             .fifoPop 3 (st.g.getD 0 0#32), .fifoPop 3 (st.g.getD 1 0#32),
             .fifoPop 2 rd.q, .fifoPop 2 rd.rr, .fifoPush 3 rd.gNew0, .evSet 512#24,
             .fifoPop 2 rd.u, .fifoPop 2 rd.v] := fun _ _ => rfl
        have hP1 : ioOps [(0x0ebc#32, .pure), (0x0ebe#32, .pure), (0x0ec0#32, .pure), (0x0ec2#32,
          .pure),
            (0x0ec4#32, .pure), (0x0ec6#32, .pure), (0x0ec8#32, .pure), (0x0eca#32, .pure),
            (0x0ecc#32, .pure), (0x0ece#32, .pure)] = [] := rfl
        have hP2 : ioOps [(0x0ed0#32, .pure), (0x0ed2#32, .pure)] = [] := rfl
        have hP3 : ioOps [(0x0ee0#32, .pure), (0x0ee2#32, .pure)] = [] := rfl
        rw [hP0, hP1, hP2, hP3]
        simp only [List.nil_append, List.append_nil, List.cons_append, popRange, List.range_succ,
          List.range_zero, List.map_cons, List.map_nil]
        have hb0 : (x4BaseSg r).e3 - 4 + 1 = (x4BaseSg r).e3 - 3 := by
          simp [x4BaseSg, x4BaseSg0, x4BaseFin, x4BaseLad]; omega
        have hb1 : (x4BaseSg r).e3 - 4 + 2 = (x4BaseSg r).e3 - 2 := by
          simp [x4BaseSg, x4BaseSg0, x4BaseFin, x4BaseLad]; omega
        have hb2 : (x4BaseSg r).e3 - 4 + 3 = (x4BaseSg r).e3 - 1 := by
          simp [x4BaseSg, x4BaseSg0, x4BaseFin, x4BaseLad]; omega
        exact tokListMatch_cons rfl (tokListMatch_cons rfl
          (tokListMatch_cons ⟨rfl, by simpa using hFgIn.1⟩
          (tokListMatch_cons ⟨rfl, by rw [hb0]; exact hFgIn.2.1⟩
          (tokListMatch_cons ⟨rfl, by rw [hb1]; exact hFgIn.2.2.1⟩
          (tokListMatch_cons ⟨rfl, by rw [hb2]; exact hFgIn.2.2.2⟩
          (tokListMatch_cons ⟨rfl, hq2⟩ (tokListMatch_cons ⟨rfl, hrr2⟩
          (tokListMatch_cons ⟨rfl, hg3⟩ (tokListMatch_cons rfl
          (tokListMatch_cons ⟨rfl, hu2⟩ (tokListMatch_cons ⟨rfl,
            hv2⟩ (tokListMatch_nil _))))))))))))
      | 3, _ => exact tokListMatch_nil S
    rcases cid with ⟨c, hc⟩
    match c, hc with
    | 0, _ =>
      have hPrev0 : TokListMatch S (sgLoopToks r 0) (ioOps (c0SgLoopTr z2fr r)) := hPrev
      have hRound0 : TokListMatch S (sgRoundToks r 0) (ioOps (c0SgRoundTr (sg4Step r (sg4Run z2fr
        r)))) := hRound
      change TokListMatch S (sgLoopToks r 0 ++ sgRoundToks r 0)
        (ioOps (c0SgLoopTr z2fr r ++ c0SgRoundTr (sg4Step r (sg4Run z2fr r))))
      rw [ioOps_append]; exact tokListMatch_append hPrev0 hRound0
    | 1, _ =>
      have hPrev1 : TokListMatch S (sgLoopToks r 1) (ioOps (c1SgLoopTr z2fr r)) := hPrev
      have hRound1 : TokListMatch S (sgRoundToks r 1) (ioOps (c1SgRoundTr r (sg4Step r (sg4Run z2fr
        r)))) := hRound
      change TokListMatch S (sgLoopToks r 1 ++ sgRoundToks r 1)
        (ioOps (c1SgLoopTr z2fr r ++ c1SgRoundTr r (sg4Step r (sg4Run z2fr r))))
      rw [ioOps_append]; exact tokListMatch_append hPrev1 hRound1
    | 2, _ =>
      have hPrev2 : TokListMatch S (sgLoopToks r 2) (ioOps (c2SgLoopTr z2fr r)) := hPrev
      have hRound2 : TokListMatch S (sgRoundToks r 2) (ioOps (c2SgRoundTr r (sg4Run z2fr r) (sg4Step
        r (sg4Run z2fr r)))) := hRound
      change TokListMatch S (sgLoopToks r 2 ++ sgRoundToks r 2)
        (ioOps (c2SgLoopTr z2fr r ++ c2SgRoundTr r (sg4Run z2fr r) (sg4Step r (sg4Run z2fr r))))
      rw [ioOps_append]; exact tokListMatch_append hPrev2 hRound2
    | 3, _ =>
      have hPrev3 : TokListMatch S (sgLoopToks r 3) (ioOps []) := hPrev
      have hRound3 : TokListMatch S (sgRoundToks r 3) (ioOps []) := hRound
      have hNil : ioOps [] ++ ioOps [] = ioOps [] := rfl
      change TokListMatch S (sgLoopToks r 3 ++ sgRoundToks r 3) (ioOps [])
      rw [← hNil]
      exact tokListMatch_append hPrev3 hRound3

private theorem tokListMatch_sgLast {S : FifoId → List (Option (BitVec 32))}
    (k u : List (BitVec 32)) (hu : u.length = 8)
    (hS : ∀ fid : FifoId, ∃ pref,
      S fid = pref ++ lastStreamChunk k u fid ∧ pref.length = x4BaseLast.get fid)
    (cid : CoreId) :
    let z2fr := feFreeze8 (ladder4FinalZ2 (clampK4 k) (clearU4 u))
    TokListMatch S (sgLastToks cid)
      (ioOps (match cid.val with
        | 0 => c0SgLastAndOutTr k u | 1 => c1SgLastTr z2fr
        | 2 => c2SgLastTr z2fr | _ => [])) := by
  let k' := clampK4 k
  let u' := clearU4 u
  have hu' := drv_clearU4_len hu
  have hl255 := drv_ladder4Loop_lens 255 (k' := k') hu' (st := ladder4Init u') rfl rfl hu' rfl
  have hz2f : (ladder4FinalZ2 k' u').length = 8 := by
    dsimp only [ladder4FinalZ2, ladder4After255]
    rw [cswapWords_length _ _ _ (hl255.2.1.trans hl255.2.2.2.symm), hl255.2.1]
  let z2fr := feFreeze8 (ladder4FinalZ2 k' u')
  have hz2fr : z2fr.length = 8 := (feFreeze8_exact hz2f).1
  have h19 := drv_sg4Run_lens hz2fr 19 (Nat.le_refl 19)
  let st := sg4Run z2fr 19
  let ds := divstepsN_bv32 2 st.m (st.f.getD 0 0#32) (st.g.getD 0 0#32)
  let sf := sg4Final z2fr
  have hdf : sf.2.length = 8 := by
    dsimp only [sf, sg4Final]
    generalize sg4Run z2fr 19 = st' at h19 ⊢
    exact drv_sgUpdateDeBv_len _ _ _ _ h19.2.2.1 h19.2.2.2
  let dInv := condNeg8 (feFreeze8 sf.2) (sf.1.sshiftRight 31)
  have hdInv : dInv.length = 8 := by
    have hfr := (feFreeze8_exact hdf).1
    dsimp only [dInv, condNeg8, p25519Limbs]
    generalize feFreeze8 sf.2 = df at hfr ⊢
    match df, hfr with | [_, _, _, _, _, _, _, _], _ => rfl
  have hout : (protocol4Out k u).length = 8 := by
    unfold protocol4Out
    have hx2f : (ladder4FinalX2 k' u').length = 8 := by
      dsimp only [ladder4FinalX2, ladder4After255]
      rw [cswapWords_length _ _ _ (hl255.1.trans hl255.2.2.1.symm), hl255.1]
    dsimp only [k', u', z2fr, sf, dInv] at hdInv ⊢
    exact (feFreeze8_exact (reduce512_8_mod (win4Mul16_exact hx2f hdInv).1).1).1
  have hF0 : (S 0).getD x4BaseLast.e0 none = some sf.1 ∧
      ∀ i (hi : i < 8), (S 0).getD (x4BaseLast.e0 + 1 + i) none = some (dInv[i]'(hdInv ▸ hi)) := by
    obtain ⟨pref, hEq, hLen⟩ := hS 0
    simp only [Vec4.get, fid0_val] at hLen
    refine ⟨?_, fun i hi => ?_⟩
    · rw [hEq, ← hLen, getD_append_right' (Nat.le_refl _), Nat.sub_self]; rfl
    · rw [hEq, ← hLen, show pref.length + 1 + i = pref.length + (1 + i) by omega,
        getD_append_right' (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
      simp only [lastStreamChunk, fid0_val]
      rw [show 1 + i = i + 1 by omega, List.getD_cons_succ]
      exact getD_map_some (hdInv ▸ hi)
  have hF1 : (S 1).getD x4BaseLast.e1 none = some ds.2.1 ∧
      (S 1).getD (x4BaseLast.e1 + 1) none = some ds.2.2.1 := by
    obtain ⟨pref, hEq, hLen⟩ := hS 1
    simp only [Vec4.get, fid1_val] at hLen
    exact ⟨by rw [hEq, ← hLen, getD_append_right' (Nat.le_refl _), Nat.sub_self]; rfl,
           by
             rw [hEq, ← hLen, getD_append_right' (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
             rfl⟩
  have hF2 : (S 2).getD x4BaseLast.e2 none = some ds.2.1 ∧
      (S 2).getD (x4BaseLast.e2 + 1) none = some ds.2.2.1 ∧
      ∀ i (hi : i < 8), (S 2).getD (x4BaseLast.e2 + 2 + i) none =
        some ((protocol4Out k u)[i]'(hout ▸ hi)) := by
    obtain ⟨pref, hEq, hLen⟩ := hS 2
    simp only [Vec4.get, fid2_val] at hLen
    refine ⟨by rw [hEq, ← hLen, getD_append_right' (Nat.le_refl _), Nat.sub_self]; rfl,
            by
              rw [hEq, ← hLen, getD_append_right' (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
              rfl,
            fun i hi => ?_⟩
    rw [hEq, ← hLen, show pref.length + 2 + i = pref.length + (2 + i) by omega,
      getD_append_right' (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    simp only [lastStreamChunk, fid2_val]
    rw [show 2 + i = (i + 1) + 1 by omega, List.getD_cons_succ, List.getD_cons_succ]
    exact getD_map_some (hout ▸ hi)
  have hF3 : (∀ i (hi : i < 8), (S 3).getD (x4BaseLast.e3 + i) none = some (sf.2[i]'(hdf ▸ hi))) ∧
      x4BaseLast.e3 + 8 < (S 3).length ∧ (S 3).getD (x4BaseLast.e3 + 8) none = none := by
    obtain ⟨pref, hEq, hLen⟩ := hS 3
    simp only [Vec4.get, fid3_val] at hLen
    have hdf' : (sg4Final (feFreeze8 (ladder4FinalZ2 (clampK4 k) (clearU4 u)))).2.length = 8 := hdf
    refine ⟨fun i hi => ?_, ?_, ?_⟩
    · rw [hEq, ← hLen, getD_append_right' (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
      simp only [lastStreamChunk, fid3_val]
      rw [getD_append_left' (by simp [hdf']; omega), getD_map_some (hdf' ▸ hi)]
    · rw [hEq, List.length_append, hLen]; simp [lastStreamChunk, fid3_val, hdf']
    · rw [hEq, ← hLen, getD_append_right' (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
      simp only [lastStreamChunk, fid3_val]
      rw [getD_append_right' (by simp [hdf']),
        show ((sg4Final (feFreeze8 (ladder4FinalZ2 (clampK4 k) (clearU4 u)))).2.map some).length =
          8 by simp [hdf'],
        Nat.sub_self]; rfl
  rcases cid with ⟨c, hc⟩
  match c, hc with
  | 0, _ =>
    have hAux0 : ∀ (u19 v19 fSign : BitVec 32) (df di out : List (BitVec 32))
        (hdf' : df.length = 8) (hdi' : di.length = 8) (hout' : out.length = 8),
        (S 1).getD x4BaseLast.e1 none = some u19 →
        (S 1).getD (x4BaseLast.e1 + 1) none = some v19 →
        (S 2).getD x4BaseLast.e2 none = some u19 →
        (S 2).getD (x4BaseLast.e2 + 1) none = some v19 →
        (S 0).getD x4BaseLast.e0 none = some fSign →
        (∀ i (hi : i < 8), (S 3).getD (x4BaseLast.e3 + i) none = some (df[i]'(hdf' ▸ hi))) →
        (∀ i (hi : i < 8), (S 0).getD (x4BaseLast.e0 + 1 + i) none = some (di[i]'(hdi' ▸ hi))) →
        (∀ i (hi : i < 8), (S 2).getD (x4BaseLast.e2 + 2 + i) none = some (out[i]'(hout' ▸ hi))) →
        TokListMatch S (sgLastToks 0) (ioOps (c0SgLastAndOutTrOf u19 v19 fSign df di out)) := by
      intro u19 v19 fSign df di out hdf' hdi' hout' hu1 hv1 hu2 hv2 hf0' hdfS hdiS houtS
      simp only [sgLastToks, fid0_val]
      dsimp only [c0SgLastAndOutTrOf]
      have hPopDf : ioOps ((df.map fun w =>
          [(0x0e90#32, BioIoOp.fifoPop 3 w), (0x0e92#32, .pure), (0x0e94#32, .pure),
           (0x0e96#32, .pure), (0x0e98#32, .pure)]).flatten) = df.map (.fifoPop 3) := by
        match df, hdf' with | [_, _, _, _, _, _, _, _], _ => rfl
      have hPushDi : ioOps ((di.map fun w =>
          [(0x0ed8#32, BioIoOp.pure), (0x0eda#32, .fifoPush 0 w), (0x0edc#32, .pure),
           (0x0ede#32, .pure), (0x0ee0#32, .pure)]).flatten) = di.map (.fifoPush 0) := by
        match di, hdi' with | [_, _, _, _, _, _, _, _], _ => rfl
      have hPushOut : ioOps ((out.map fun w =>
          [(0x0efe#32, BioIoOp.pure), (0x0f00#32, .fifoPush 2 w), (0x0f02#32, .pure),
           (0x0f04#32, .pure), (0x0f06#32, .pure)]).flatten) = out.map (.fifoPush 2) := by
        match out, hout' with | [_, _, _, _, _, _, _, _], _ => rfl
      simp only [ioOps_append, ioOps_c0DivstepsNTr, hPopDf, ioOps_c0FeFreezeTr, ioOps_c0InitPTr,
        hPushDi, ioOps_c0FeMulTr _ hdi', hPushOut]
      rw [ioOps_replicate_pure _ _ rfl]
      have hL0 : ioOps [(0x0e48#32, .pure), (0x0e4a#32, .pure), (0x0e4c#32, .pure),
          (0x0e4e#32, .pure), (0x0e50#32, .pure), (0x0e52#32, .pure), (0x0e54#32, .pure)] = [] :=
            rfl
      have hL1 : ioOps [(0x0e56#32, .pure), (0x0e58#32, .pure),
          (0x0e80#32, .fifoPush 1 u19), (0x0e82#32, .fifoPush 1 v19),
          (0x0e84#32, .fifoPush 2 u19), (0x0e86#32, .fifoPush 2 v19),
          (0x0e88#32, .fifoPop 0 fSign), (0x0e8a#32, .pure),
          (0x0e8c#32, .pure), (0x0e8e#32, .pure)] =
          [.fifoPush 1 u19, .fifoPush 1 v19, .fifoPush 2 u19, .fifoPush 2 v19, .fifoPop 0 fSign] :=
            rfl
      have hL3 : ioOps [(0x0e9a#32, .pure), (0x0e9c#32, .pure)] = [] := rfl
      have hL4 : ioOps [(0x0e9e#32, .pure)] = [] := rfl
      have hL5 : ioOps [(0x0ea0#32, .pure), (0x0ea2#32, .pure), (0x0ea4#32, .pure),
          (0x0ea6#32, .pure), (0x0ea8#32, .pure), (0x0eaa#32, .pure)] = [] := rfl
      have hL7 : ioOps [(0x0ed4#32, .pure), (0x0ed6#32, .pure)] = [] := rfl
      have hL9 : ioOps [(0x0ee2#32, .pure), (0x0ee4#32, .pure), (0x0ee6#32, .pure),
          (0x0ee8#32, .pure)] = [] := rfl
      have hL10 : ioOps [(0x0eec#32, .pure), (0x0eee#32, .pure)] = [] := rfl
      have hL11 : ioOps [(0x0ef0#32, .readClk), (0x0ef2#32, .pure), (0x0ef4#32, .pure),
          (0x0ef6#32, .pure), (0x0ef8#32, .pure), (0x0efa#32, .pure), (0x0efc#32, .pure)] = [] :=
            rfl
      have hL13 : ioOps [(0x0f08#32, .fifoPushAny 3), (0x0f0a#32, .halt)] =
          [.fifoPushAny 3, .halt] := rfl
      rw [hL0, hL1, hL3, hL4, hL5, hL7, hL9, hL10, hL11, hL13]
      simp only [List.nil_append, List.append_nil, List.cons_append]
      have hPopDfM := tlm_popRangeN 3 x4BaseLast.e3 8 df hdf' hdfS
      have hPushDiM := tlm_pushRangeN 0 (x4BaseLast.e0 + 1) 8 di hdi' hdiS
      have hPopDiM := tlm_popRangeN 0 (x4BaseLast.e0 + 1) 8 di hdi' hdiS
      have hPushOutM := tlm_pushRangeN 2 (x4BaseLast.e2 + 2) 8 out hout' houtS
      have hAll := tlm_push hu1 (tlm_push hv1
        (tlm_push hu2 (tlm_push hv2
        (tlm_pop hf0' (tokListMatch_append hPopDfM
        (tokListMatch_append hPushDiM (tokListMatch_append hPopDiM
        (tokListMatch_append hPushOutM (tlm_pushAny hF3.2.1 hF3.2.2 tlm_halt)))))))))
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using hAll
    exact hAux0 ds.2.1 ds.2.2.1 sf.1 sf.2 dInv (protocol4Out k u) hdf hdInv hout
      hF1.1 hF1.2 hF2.1 hF2.2.1 hF0.1 hF3.1 hF0.2 hF2.2.2
  | 1, _ =>
    have htr1 : ioOps (c1SgLastTr z2fr) = [.fifoPop 1 ds.2.1, .fifoPop 1 ds.2.2.1,
      .fifoPush 0 sf.1] := by
      unfold c1SgLastTr
      dsimp only [sf, sg4Final, ds, st]
      generalize divstepsN_bv32 2 (sg4Run z2fr 19).m ((sg4Run z2fr 19).f.getD 0 0#32)
        ((sg4Run z2fr 19).g.getD 0 0#32) = d
      rcases d with ⟨m', u', v', q', r'⟩
      simp only [ioOps_append, ioOps_c1SgUpdateFgTr, List.append_nil]; rfl
    change TokListMatch S [.pop 1 x4BaseLast.e1, .pop 1 (x4BaseLast.e1 + 1), .push 0 x4BaseLast.e0]
      (ioOps (c1SgLastTr z2fr))
    rw [htr1]
    exact tlm_pop hF1.1 (tlm_pop hF1.2 (tlm_push hF0.1 (tokListMatch_nil _)))
  | 2, _ =>
    have htr2 : ioOps (c2SgLastTr z2fr) =
        [.fifoPop 2 ds.2.1, .fifoPop 2 ds.2.2.1] ++ sf.2.map (.fifoPush 3) := by
      have hPushDf : ∀ l : List (BitVec 32), l.length = 8 →
          ioOps ((l.map fun w =>
            [(0x0eea#32, BioIoOp.pure), (0x0eec#32, .fifoPush 3 w), (0x0eee#32, .pure),
             (0x0ef0#32, .pure), (0x0ef2#32, .pure)]).flatten) = l.map (.fifoPush 3) := by
        intro l hl; match l, hl with | [_, _, _, _, _, _, _, _], _ => rfl
      have hdeLen : ∀ u' v' : BitVec 32,
        (sgUpdateDeBv u' v' (sg4Run z2fr 19).d (sg4Run z2fr 19).e).length = 8 :=
        fun u' v' => drv_sgUpdateDeBv_len u' v' _ _ h19.2.2.1 h19.2.2.2
      unfold c2SgLastTr
      dsimp only [sf, sg4Final, ds, st]
      generalize divstepsN_bv32 2 (sg4Run z2fr 19).m ((sg4Run z2fr 19).f.getD 0 0#32)
        ((sg4Run z2fr 19).g.getD 0 0#32) = d
      rcases d with ⟨m', u', v', q', r'⟩
      have hH : ioOps [(0x0eb0#32, .fifoPop 2 u'), (0x0eb2#32, .fifoPop 2 v'),
          (0x0eb4#32, .pure), (0x0eb6#32, .pure), (0x0eb8#32, .pure), (0x0eba#32, .pure)] =
          [.fifoPop 2 u', .fifoPop 2 v'] := rfl
      have hM : ioOps [(0x0ebc#32, .pure), (0x0ebe#32, .pure), (0x0ee6#32, .pure), (0x0ee8#32,
        .pure)] = [] := rfl
      rw [ioOps_append, ioOps_append, ioOps_append, ioOps_c2SgUpdateDeTr, hH, hM,
        hPushDf _ (hdeLen u' v')]
      simp only [List.append_nil]
    change TokListMatch S ([.pop 2 x4BaseLast.e2, .pop 2 (x4BaseLast.e2 + 1)] ++
      pushRange 3 x4BaseLast.e3 8)
      (ioOps (c2SgLastTr z2fr))
    rw [htr2]
    simp only [List.cons_append, List.nil_append]
    exact tlm_pop hF2.1 (tlm_pop hF2.2.1 (tlm_pushRangeN 3 x4BaseLast.e3 8 sf.2 hdf hF3.1))
  | 3, _ => exact tokListMatch_nil S

public section

/-! ## 7. Top-Level `TokListMatch`, `ioFlags`, & `halt` Theorems -/

/-- Exact global `TokListMatch` across all 4 cores (`c0..c3`) for arbitrary 8-word `(k, u)`. -/
theorem x4TokListMatch (k u : List (BitVec 32)) (hk : k.length = 8) (hu : u.length = 8)
    (cid : CoreId) :
    TokListMatch (x4Stream k u) (x4Toks cid) (ioOps (x4FullTr k u cid)) := by
  let k' := clampK4 k
  let u' := clearU4 u
  have hk' := drv_clampK4_len hk
  have hu' := drv_clearU4_len hu
  have hl255 := drv_ladder4Loop_lens 255 (k' := k') hu' (st := ladder4Init u') rfl rfl hu' rfl
  let st255 := ladder4After255 k' u'
  let z2f := ladder4FinalZ2 k' u'
  let z2fr := feFreeze8 z2f
  have hz2f : z2f.length = 8 := by
    dsimp only [z2f, ladder4FinalZ2, ladder4After255]
    rw [cswapWords_length _ _ _ (hl255.2.1.trans hl255.2.2.2.symm), hl255.2.1]
  have hz2fr : z2fr.length = 8 := (feFreeze8_exact hz2f).1
  let initStream (fid : FifoId) : List (Option (BitVec 32)) :=
    (match fid.val with | 0 => k | 1 => u ++ k' | 2 => u' | _ => u').map some
  have hInitLen : ∀ fid : FifoId, (initStream fid).length = (x4BaseLad 0).get fid := fun fid => by
    rcases fid with ⟨f, hf⟩
    match f, hf with
    | 0, _ => simp [initStream, hk, x4BaseLad, Vec4.get]
    | 1, _ => simp [initStream, k', hu, hk', x4BaseLad, Vec4.get]
    | 2, _ => simp [initStream, u', hu', x4BaseLad, Vec4.get]
    | 3, _ => simp [initStream, u', hu', x4BaseLad, Vec4.get, fid3_val]
  have hLadLen : ∀ fid : FifoId,
      (ladLoopStream k' u' 255 (ladder4Init u') fid).length =
        255 * (match fid.val with | 0 => 27 | 1 => 35 | 2 => 36 | _ => 44) :=
    ladLoopStream_length 255 hu' rfl rfl hu' rfl
  have hFinLen : ∀ fid : FifoId,
      (finStreamChunk st255 z2f z2fr fid).length =
        match fid.val with | 0 => 16 | 1 => 16 | 2 => 8 | _ => 12 := fun fid => by
    rcases fid with ⟨f, hf⟩
    match f, hf with
    | 0, _ => simp [finStreamChunk, st255, ladder4After255, u', hl255.2.2.1, hz2f]
    | 1, _ => simp [finStreamChunk, st255, ladder4After255, u', hl255.2.2.2, hz2fr]
    | 2, _ => simp [finStreamChunk, st255, ladder4After255, u', hl255.1]
    | 3, _ => simp [finStreamChunk, st255, ladder4After255, u', hl255.2.1]
  have h0 := tokListMatch_init k u hk hu cid
  have h1 := tokListMatch_ladLoop (S := x4Stream k u) (k' :=
    k') hu' 255 0 (ladder4Init u') rfl rfl hu' rfl
    (fun fid => ⟨initStream fid,
      finStreamChunk st255 z2f z2fr fid ++ sgLoopStream z2fr 19 fid ++ lastStreamChunk k u fid,
      by unfold x4Stream; simp only [initStream, k', u', st255, z2f, z2fr, List.append_assoc],
      hInitLen fid⟩) cid
  have h2 := tokListMatch_finInit (S := x4Stream k u) (st255 := st255) (z2f := z2f) (z2fr := z2fr)
    hl255.1 hl255.2.1 hl255.2.2.1 hl255.2.2.2 hz2f hz2fr
    (fun fid => ⟨initStream fid ++ ladLoopStream k' u' 255 (ladder4Init u') fid,
      sgLoopStream z2fr 19 fid ++ lastStreamChunk k u fid,
      by unfold x4Stream; simp only [initStream, k', u', st255, z2f, z2fr, List.append_assoc],
      by
        rw [List.length_append, hInitLen fid, hLadLen fid]
        rcases fid with ⟨f, hf⟩
        match f, hf with
        | 0, _ | 1, _ | 2, _ | 3, _ =>
          simp [x4BaseFin, x4BaseLad, Vec4.get]⟩) cid
  have hSgPref : ∀ (r : Nat), r < 19 → ∀ fid : FifoId, ∃ pref suff,
      x4Stream k u fid = pref ++ sgRoundStreamChunk r (sg4Step r (sg4Run z2fr r)) fid ++ suff ∧
      pref.length = (x4BaseSg r).get fid := by
    intro r hr fid
    have hsplit : ∀ (m : Nat), r < m → m ≤ 19 →
        ∃ suf, sgLoopStream z2fr m fid =
          sgLoopStream z2fr r fid ++ sgRoundStreamChunk r (sg4Step r (sg4Run z2fr r)) fid ++
            suf := by
      intro m; induction m with
      | zero => intro hlt; omega
      | succ j ih =>
        intro hlt hle
        by_cases hEq : r = j
        · subst hEq; exact ⟨[], by simp [sgLoopStream]⟩
        · obtain ⟨suf, hs⟩ := ih (by omega) (by omega)
          exact ⟨suf ++ sgRoundStreamChunk j (sg4Step j (sg4Run z2fr j)) fid, by
            simp only [sgLoopStream, hs, List.append_assoc]⟩
    obtain ⟨suf, hsg⟩ := hsplit 19 hr (Nat.le_refl 19)
    refine ⟨initStream fid ++ ladLoopStream k' u' 255 (ladder4Init u') fid ++
        finStreamChunk st255 z2f z2fr fid ++ sgLoopStream z2fr r fid,
      suf ++ lastStreamChunk k u fid, by
      have hEq : x4Stream k u fid = initStream fid ++
        ladLoopStream k' u' 255 (ladder4Init u') fid ++
          finStreamChunk st255 z2f z2fr fid ++ sgLoopStream z2fr 19 fid ++
            lastStreamChunk k u fid := by
        unfold x4Stream; simp only [initStream, k', u', st255, z2f, z2fr, List.append_assoc]
      rw [hEq, hsg]
      simp only [List.append_assoc], ?_⟩
    rw [List.length_append, List.length_append, List.length_append,
      hInitLen fid, hLadLen fid, hFinLen fid, sgLoopStream_length r (by omega) z2fr fid]
    clear suf hsg
    rcases fid with ⟨f, hf⟩
    match f, hf with
    | 0, _ | 1, _ | 2, _ =>
      simp [x4BaseSg, x4BaseSg0, x4BaseFin, x4BaseLad, Vec4.get]
    | 3, _ =>
      simp [show r ≤ 18 by omega, x4BaseSg, x4BaseSg0, x4BaseFin, x4BaseLad, Vec4.get]
  have hF3Init :
      (x4Stream k u 3).getD (x4BaseSg0.e3 - 4) none = some ((sg4Init z2fr).f.getD 0 0#32) ∧
      (x4Stream k u 3).getD (x4BaseSg0.e3 - 3) none = some ((sg4Init z2fr).f.getD 1 0#32) ∧
      (x4Stream k u 3).getD (x4BaseSg0.e3 - 2) none = some ((sg4Init z2fr).g.getD 0 0#32) ∧
      (x4Stream k u 3).getD (x4BaseSg0.e3 - 1) none = some ((sg4Init z2fr).g.getD 1 0#32) := by
    have hEq3 : x4Stream k u 3 =
        ((u'.map some ++ ladLoopStream k' u' 255 (ladder4Init u') 3) ++
          finStreamChunk st255 z2f z2fr 3) ++
        (sgLoopStream z2fr 19 3 ++ lastStreamChunk k u 3) := by
      unfold x4Stream; simp only [k', u', st255, z2f, z2fr, fid3_val, List.append_assoc]
    have hprefLen : (u'.map some ++ ladLoopStream k' u' 255 (ladder4Init u') 3).length =
      x4BaseFin.e3 := by
      rw [List.length_append, show (u'.map some).length = 8 by simp [u', hu'], hLadLen 3]
      simp [x4BaseFin, x4BaseLad]
    have hget : ∀ j < 4, (x4Stream k u 3).getD (x4BaseFin.e3 + 8 + j) none =
        (finStreamChunk st255 z2f z2fr 3).getD (8 + j) none := fun j hj => by
      have h1 := stream_get_slice hEq3 (i := 8 + j) (by rw [hFinLen 3]; simp [fid3_val]; omega)
      rw [hprefLen] at h1; simpa [Nat.add_assoc] using h1
    have hsub0 : x4BaseSg0.e3 - 4 = x4BaseFin.e3 + 8 + 0 := by
      simp [x4BaseSg0, x4BaseFin, x4BaseLad]
    have hsub1 : x4BaseSg0.e3 - 3 = x4BaseFin.e3 + 8 + 1 := by
      simp [x4BaseSg0, x4BaseFin, x4BaseLad]
    have hsub2 : x4BaseSg0.e3 - 2 = x4BaseFin.e3 + 8 + 2 := by
      simp [x4BaseSg0, x4BaseFin, x4BaseLad]
    have hsub3 : x4BaseSg0.e3 - 1 = x4BaseFin.e3 + 8 + 3 := by
      simp [x4BaseSg0, x4BaseFin, x4BaseLad]
    have hg0 : (sg4Init z2fr).g.getD 0 0#32 = z2fr.getD 0 0#32 := by
      match z2fr, hz2fr with | _ :: _ :: _, _ => rfl
    have hg1 : (sg4Init z2fr).g.getD 1 0#32 = z2fr.getD 1 0#32 := by
      match z2fr, hz2fr with | _ :: _ :: _, _ => rfl
    have hz2len : (st255.z2.map some).length = 8 := by simp [st255, ladder4After255, u', hl255.2.1]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hsub0, hget 0 (by decide)]; simp only [finStreamChunk, fid3_val, List.map_append]
      rw [getD_append_right' (by rw [hz2len]; omega), hz2len]; rfl
    · rw [hsub1, hget 1 (by decide)]; simp only [finStreamChunk, fid3_val, List.map_append]
      rw [getD_append_right' (by rw [hz2len]; omega), hz2len]; rfl
    · rw [hsub2, hget 2 (by decide), hg0]; simp only [finStreamChunk, fid3_val, List.map_append]
      rw [getD_append_right' (by rw [hz2len]; omega), hz2len]; rfl
    · rw [hsub3, hget 3 (by decide), hg1]; simp only [finStreamChunk, fid3_val, List.map_append]
      rw [getD_append_right' (by rw [hz2len]; omega), hz2len]; rfl
  have h3 := tokListMatch_sgLoop hz2fr hF3Init (fun r hr => by
    obtain ⟨p0, s0, e0, l0⟩ := hSgPref r hr 0
    obtain ⟨p1, s1, e1, l1⟩ := hSgPref r hr 1
    obtain ⟨p2, s2, e2, l2⟩ := hSgPref r hr 2
    obtain ⟨p3, s3, e3, l3⟩ := hSgPref r hr 3
    simp only [Vec4.get, fid0_val, fid1_val, fid2_val, fid3_val] at l0 l1 l2 l3
    refine ⟨(by
        have := stream_get_slice e0 (i := 0) (by simp [sgRoundStreamChunk])
        rw [l0, Nat.add_zero] at this; exact this),
      (by
        have := stream_get_slice e1 (i := 0) (by simp [sgRoundStreamChunk])
        rw [l1, Nat.add_zero] at this; exact this),
      (by
        have := stream_get_slice e1 (i := 1) (by simp [sgRoundStreamChunk])
        rw [l1] at this; exact this),
      (by
        have := stream_get_slice e1 (i := 2) (by simp [sgRoundStreamChunk])
        rw [l1] at this; exact this),
      (by
        have := stream_get_slice e1 (i := 3) (by simp [sgRoundStreamChunk])
        rw [l1] at this; exact this),
      (by
        have := stream_get_slice e2 (i := 0) (by simp [sgRoundStreamChunk])
        rw [l2, Nat.add_zero] at this; exact this),
      (by
        have := stream_get_slice e2 (i := 1) (by simp [sgRoundStreamChunk])
        rw [l2] at this; exact this),
      (by
        have := stream_get_slice e2 (i := 2) (by simp [sgRoundStreamChunk])
        rw [l2] at this; exact this),
      (by
        have := stream_get_slice e2 (i := 3) (by simp [sgRoundStreamChunk])
        rw [l2] at this; exact this),
      (by
        have := stream_get_slice e3 (i := 0) (by simp [sgRoundStreamChunk, fid3_val])
        rw [l3, Nat.add_zero] at this; exact this),
      fun h18 => ⟨(by
          have := stream_get_slice e3 (i := 1) (by simp [sgRoundStreamChunk, fid3_val, h18])
          rw [l3] at this; simpa [sgRoundStreamChunk, fid3_val, h18] using this),
        (by
          have := stream_get_slice e3 (i := 2) (by simp [sgRoundStreamChunk, fid3_val, h18])
          rw [l3] at this; simpa [sgRoundStreamChunk, fid3_val, h18] using this),
        (by
          have := stream_get_slice e3 (i := 3) (by simp [sgRoundStreamChunk, fid3_val, h18])
          rw [l3] at this; simpa [sgRoundStreamChunk, fid3_val, h18] using this),
        (by
          have := stream_get_slice e3 (i := 4) (by simp [sgRoundStreamChunk, fid3_val, h18])
          rw [l3] at this; simpa [sgRoundStreamChunk, fid3_val, h18] using this)⟩⟩)
    19 (Nat.le_refl 19) cid
  have h4 := tokListMatch_sgLast (S := x4Stream k u) k u hu (fun fid =>
    ⟨initStream fid ++ ladLoopStream k' u' 255 (ladder4Init u') fid ++
        finStreamChunk st255 z2f z2fr fid ++ sgLoopStream z2fr 19 fid,
      by unfold x4Stream; simp only [initStream, k', u', st255, z2f, z2fr, List.append_assoc], by
      simp only [List.length_append, hInitLen fid, hLadLen fid, hFinLen fid,
        sgLoopStream_length 19 (Nat.le_refl 19) z2fr fid]
      rcases fid with ⟨f, hf⟩
      match f, hf with
      | 0, _ | 1, _ | 2, _ | 3, _ =>
        simp [x4BaseLast, x4BaseSg0, x4BaseFin, x4BaseLad, Vec4.get]⟩) cid
  have hAll := tokListMatch_append h0 (tokListMatch_append h1 (tokListMatch_append h2
    (tokListMatch_append h3 h4)))
  clear h0 h1 h2 h3 h4 hSgPref hF3Init hInitLen hLadLen hFinLen
  rcases cid with ⟨c, hc⟩
  match c, hc with
  | 0, _ =>
    simpa only [x4Toks, x4FullTr, fid0_val, c0FullTr, ioOps_append, List.append_assoc] using hAll
  | 1, _ =>
    simpa only [x4Toks, x4FullTr, fid1_val, c1FullTr, ioOps_append, List.append_assoc] using hAll
  | 2, _ =>
    simpa only [x4Toks, x4FullTr, fid2_val, c2FullTr, ioOps_append, List.append_assoc] using hAll
  | 3, _ =>
    have hNil : ioOps [] = [] := rfl
    simpa only [x4Toks, x4FullTr, fid3_val, c3FullTr, ioOps_append, hNil,
      List.append_nil, List.append_assoc] using hAll

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio
