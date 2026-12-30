/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio.ProtocolBlocks
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio.ProtocolModel

/-!
# Full 10-Stage 4-Core Epoch-Chain Assembly & Output Proof (`Ecdh4Bio.ProtocolChain`)

Zero-Kraken-TCB assembly of the complete 4-core Baochip-1x BIO NIST P-256 ECDH Kahn epoch
chain (`ecdh4Chain inp : List ChainEntry`) over `ProtocolBlocks` and `ProtocolModel`:
1. Exact per-stage token-value oracles (`tokVal` for every block from `mkEcdh4Model k px py`).
2. Full chain `ecdh4Chain inp` with static block list `ecdh4Blocks` (`map Prod.fst = ecdh4Blocks`).
3. Unconditional `ecdh4Chain_valid : P256Ecdh4ValidInput inp → ChainValid (ecdh4Chain inp)`
   by structural induction over all 64 windows.
4. Initial shared-state entry `ecdh4Chain_init` from `feedP256Ecdh4Inputs inp bio0` and terminal
   output extraction `ecdh4Chain_done_out` proving `FIFO2 = ecdh4ExpectedOutWords inp` and
   `FIFO3.length = 1` upon Core 0 halt!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective

@[expose] public section

/-! ## 1. Generic Token-Oracle Builder & Per-Phase FIFO Push Streams -/

/-- Build a token-value oracle from per-FIFO flattened word lists. -/
def mkTokVal (ws : FifoId → List (BitVec 32)) (fid : FifoId) (tok : Nat) : BitVec 32 :=
  (ws fid).getD tok 0#32

def catF (a b : FifoId → List (BitVec 32)) (f : FifoId) : List (BitVec 32) := a f ++ b f

def m2hWords (a b : Nat) : List (BitVec 32) := (w8OfNat a).drop 4 ++ w8OfNat b

/-- Stage 1 FIFO push streams (excluding host initial words in `F0, F1, F2`). -/
def pushStage1 (px py : Nat) (s1 : Ecdh4Stage1) (f : FifoId) : List (BitVec 32) :=
  match f.val with
  | 0 => m2hWords px ecdh4R2
  | 1 => mul2HWords px ecdh4R2
  | 2 => w8OfNat py ++ mul2HWords py ecdh4R2
  | _ => m2hWords py ecdh4R2 ++ w8OfNat s1.y2M

/-- Stage 2 (`DBLU`) FIFO push streams. -/
def pushStage2 (s1 : Ecdh4Stage1) (s2 : Ecdh4Stage2) (f : FifoId) : List (BitVec 32) :=
  match f.val with
  | 0 => m2hWords s1.pxM s2.dVal ++ m2hWords s2.mm s2.dX ++ w8OfNat s2.pVal
  | 1 => mul2HWords s1.pxM s2.dVal ++ mul2HWords s2.mm s2.dX
  | 2 => w8OfNat s2.dVal
  | _ => w8OfNat s2.y1p

/-- Stage 3 (`ZADDU`) FIFO push streams. -/
def pushZaddu (zs : Ecdh4ZadduStep) (f : FifoId) : List (BitVec 32) :=
  match f.val with
  | 0 => m2hWords zs.xIn zs.cVal ++ m2hWords zs.rp zs.dW ++ w8OfNat zs.uVal
  | 1 => mul2HWords zs.xIn zs.cVal ++ w8OfNat zs.rp2 ++ w8OfNat zs.rp ++ mul2HWords zs.rp zs.dW
  | 2 => w8OfNat zs.h2 ++ w8OfNat zs.aIn ++ mul2HWords zs.zIn zs.h2 ++ w8OfNat zs.cVal ++
      mul2HWords zs.aIn zs.cVal ++ w8OfNat zs.dVal ++ w8OfNat zs.qyIn ++
      mul2HWords zs.qyIn zs.dVal ++ w8OfNat zs.tVal
  | _ => m2hWords zs.zIn zs.h2 ++ m2hWords zs.aIn zs.cVal ++ w8OfNat zs.w2 ++
      m2hWords zs.qyIn zs.dVal ++ w8OfNat zs.qyNew

/-- Stage 4 / Stage 9 (`SafeGCD`) FIFO push streams. -/
def pushSafeGcd (sg : Ecdh4SgRun) (f : FifoId) : List (BitVec 32) :=
  match f.val with
  | 0 => w8OfNat sg.zFr
  | 1 => w8OfNat sg.dOut
  | 2 => [sg.g0Init] ++
      ((List.range 19).map fun b => [(sg.batches b).f0Out, (sg.batches b).g0Out]).flatten ++
      [sg.fSignW]
  | _ => ((List.range 19).map fun b =>
      [(sg.batches b).u, (sg.batches b).v, (sg.batches b).q, (sg.batches b).r]).flatten ++
      [(sg.batches 19).u, (sg.batches 19).v]

/-- Stage 5 (Backward affine normalization) FIFO push streams. -/
def pushBwd (bs : Ecdh4BwdStep) (h2v : Nat) (isLast : Bool) (f : FifoId) : List (BitVec 32) :=
  match f.val with
  | 0 => m2hWords bs.xIn bs.invZ2 ++ w8OfNat bs.invZ3 ++ m2hWords bs.yIn bs.invZ3 ++ w8OfNat bs.yRaw
  | 1 => w8OfNat bs.invZ2 ++ mul2HWords bs.xIn bs.invZ2 ++ w8OfNat bs.invZ3 ++ w8OfNat bs.yIn ++
      mul2HWords bs.yIn bs.invZ3
  | 2 => mul2HWords bs.invZ2 bs.invZIn ++ if isLast then [] else mul2HWords bs.invZIn h2v
  | _ => m2hWords bs.invZ2 bs.invZIn ++ if isLast then [] else m2hWords bs.invZIn h2v

/-- Stage 6 (Window 64 init) FIFO push streams. -/
def pushWin64 (k : Nat) (f : FifoId) : List (BitVec 32) :=
  let m : BitVec 32 := if (k / 2 ^ 255) % 2 = 1 then 0xffffffff#32 else 0#32
  match f.val with
  | 0 => [m]
  | 2 => [m]
  | _ => []

/-- `do_dbl_n` pre-loop FIFO push streams (leaves `w8OfNat a0` in `F1` at exit!). -/
def pushDblPre (acc : Ecdh4Acc) (scan : Bool) (mag sgn : Nat) (zeroQ : Bool) (a0 : Nat)
    (f : FifoId) : List (BitVec 32) :=
  let (pA, pT) := calcAPre acc.x acc.zsq
  match f.val with
  | 0 => if scan then
      [BitVec.ofNat 32 mag, BitVec.ofNat 32 sgn, if zeroQ then 0xffffffff#32 else 0#32] else []
  | 1 => w8OfNat acc.y ++ w8OfNat a0
  | 2 => w8OfNat acc.x ++ mul2HWords pA pT
  | _ => m2hWords pA pT

/-- Single `do_dbl_n` loop iteration FIFO push streams (starting with `w8OfNat s.aIn` in `F1`). -/
def pushDblIter (s : Ecdh4DblStep) (isLast : Bool) (f : FifoId) : List (BitVec 32) :=
  match f.val with
  | 0 => m2hWords s.dVal s.xIn ++ m2hWords s.aIn s.dX ++ w8OfNat s.pVal
  | 1 => w8OfNat s.aIn ++ w8OfNat s.dVal ++ mul2HWords s.dVal s.xIn ++ mul2HWords s.aIn s.dX ++
      if isLast then [] else w8OfNat s.aNext
  | 2 => mul2HWords s.yIn s.zIn ++ w8OfNat s.dVal ++ w8OfNat s.zsqNew ++ w8OfNat s.xNew ++
      if isLast then [] else mul2HWords s.aPreA s.aPreT ++ w8OfNat s.yNew
  | _ => m2hWords s.yIn s.zIn ++ w8OfNat s.zNew ++ w8OfNat s.y4 ++
      if isLast then [] else m2hWords s.aPreA s.aPreT

/-- `do_madd_2y` Waves 1–3 FIFO push streams. -/
def pushMadd1 (m : Ecdh4Madd) (f : FifoId) : List (BitVec 32) :=
  let zp : BitVec 32 := if m.zeroP then 0xffffffff#32 else 0#32
  let zq : BitVec 32 := if m.zeroQ then 0xffffffff#32 else 0#32
  match f.val with
  | 0 => [zp] ++ m2hWords m.qx m.accIn.zsq ++ m2hWords m.qy m.z1_3 ++ w8OfNat m.s2p
  | 1 => [zp] ++ w8OfNat m.accIn.zsq ++ mul2HWords m.qx m.accIn.zsq ++ w8OfNat m.qy ++
      mul2HWords m.qy m.z1_3
  | 2 => [zq] ++ mul2HWords m.accIn.z m.accIn.zsq ++ w8OfNat m.h2 ++
      mul2HWords m.h2 m.accIn.z ++ w8OfNat m.zsqOut
  | _ => m2hWords m.accIn.z m.accIn.zsq ++ w8OfNat m.z1_3 ++ m2hWords m.h2 m.accIn.z ++
      w8OfNat m.z3

/-- `do_madd_2y` Waves 4–5 FIFO push streams. -/
def pushMadd2 (m : Ecdh4Madd) (f : FifoId) : List (BitVec 32) :=
  match f.val with
  | 0 => m2hWords m.h m.iVal ++ m2hWords m.rVal m.dV ++ w8OfNat m.p1
  | 1 => mul2HWords m.h m.iVal ++ w8OfNat m.r2 ++ w8OfNat m.rVal ++ w8OfNat m.accIn.y ++
      mul2HWords m.rVal m.dV
  | 2 => w8OfNat m.accIn.x ++ w8OfNat m.iVal ++ mul2HWords m.accIn.x m.iVal ++
      w8OfNat m.jVal ++ w8OfNat m.accIn.y ++ mul2HWords m.jVal m.accIn.y ++ w8OfNat m.p2
  | _ => m2hWords m.accIn.x m.iVal ++ w8OfNat m.vVal ++ m2hWords m.jVal m.accIn.y

/-- Stage 8 (`R == Q` check) FIFO push streams. -/
def pushStage8Eq (rZero eqFlag : Bool) (f : FifoId) : List (BitVec 32) :=
  match f.val with
  | 1 => [if eqFlag then 0xffffffff#32 else 0#32]
  | 2 => [if rZero then 0xffffffff#32 else 0#32]
  | _ => []

/-- Stage 10 (Final `shared_x` + freeze + ack + cycles) FIFO push streams. -/
def pushStage10 (M : Ecdh4Model) (f : FifoId) : List (BitVec 32) :=
  match f.val with
  | 0 => m2hWords M.xFin M.d2
  | 1 => w8OfNat M.d2 ++ mul2HWords M.xFin M.d2 ++ [0#32]
  | 2 => w8OfNat M.sharedRaw ++ w8OfNat M.sharedOut
  | _ => [0#32]

/-! ## 2. Full 10-Stage Epoch Chain Builder (`ecdh4Chain`, `ecdh4Blocks`) -/

def zadduStepAt (s1 : Ecdh4Stage1) (s2 : Ecdh4Stage2) (d : Nat) : Ecdh4ZadduStep :=
  let st := ecdh4FwdRun s1 s2 d
  mkZadduStep st.xCur st.aCur st.yCur st.qyCur st.zCur

/-- Build the 5 remaining `ZADDU` blocks (`d = 1..5`, banks `0, 1, 2, 0, 1`). -/
def ecdh4ZadduTail (s1 : Ecdh4Stage1) (s2 : Ecdh4Stage2) : List ChainEntry :=
  [(blkZaddu 0, mkTokVal (pushZaddu (zadduStepAt s1 s2 1))),
   (blkZaddu 1, mkTokVal (pushZaddu (zadduStepAt s1 s2 2))),
   (blkZaddu 2, mkTokVal (pushZaddu (zadduStepAt s1 s2 3))),
   (blkZaddu 0, mkTokVal (pushZaddu (zadduStepAt s1 s2 4))),
   (blkZaddu 1, mkTokVal (pushZaddu (zadduStepAt s1 s2 5)))]

/-- Build the 6 remaining Stage 5 backward normalization blocks (`d = 1..6`, banks `1, 2, 0, 1, 2,
0`). -/
def ecdh4BwdTail (fwd6 : Ecdh4FwdState) (invZ8 : Nat) : List ChainEntry :=
  [(blkBwdMid 1, mkTokVal (pushBwd (ecdh4BwdStepAt fwd6 invZ8 1) (fwd6.h2s 4) false)),
   (blkBwdMid 2, mkTokVal (pushBwd (ecdh4BwdStepAt fwd6 invZ8 2) (fwd6.h2s 3) false)),
   (blkBwdMid 0, mkTokVal (pushBwd (ecdh4BwdStepAt fwd6 invZ8 3) (fwd6.h2s 2) false)),
   (blkBwdMid 1, mkTokVal (pushBwd (ecdh4BwdStepAt fwd6 invZ8 4) (fwd6.h2s 1) false)),
   (blkBwdMid 2, mkTokVal (pushBwd (ecdh4BwdStepAt fwd6 invZ8 5) (fwd6.h2s 0) false)),
   (blkBwdLast,  mkTokVal (pushBwd (ecdh4BwdStepAt fwd6 invZ8 6) 0 true))]

/-- 5 blocks for the body of one main-loop window (`4× DblIter` + `Madd12`), starting at bank `b`
(and exiting at bank `b` since `4 + 2 = 6 ≡ 0 mod 3`!). -/
def ecdh4WinBodyEntries (b : Fin 3) (d4 : Ecdh4Dbl4) (m : Ecdh4Madd) : List ChainEntry :=
  let b1 := nextBank3 b
  let b2 := next2Bank3 b
  [(blkDblIterMid b,   mkTokVal (pushDblIter d4.s0 false)),
   (blkDblIterMid b1,  mkTokVal (pushDblIter d4.s1 false)),
   (blkDblIterMid b2,  mkTokVal (pushDblIter d4.s2 false)),
   (blkDblIterLast b,  mkTokVal (pushDblIter d4.s3 true)),
   (blkMadd12 b1,      mkTokVal (catF (pushMadd1 m) (pushMadd2 m)))]

/-- Remaining `rem` windows (`d = 64 - rem .. 63`) starting at bank `b` (advancing bank by `1` per
window since `1 + 4 + 2 = 7 ≡ 1 mod 3`!). -/
def ecdh4WinRestEntries (k : Nat) (tblX tblY : Nat → Nat) :
    Nat → Fin 3 → List ChainEntry
  | 0, _ => []
  | rem + 1, b =>
    let d := 63 - rem
    let prev := ecdh4MainAcc k tblX tblY d
    let d4 := mkDbl4 k (63 - d) tblX tblY prev
    let m := mkMadd d4.accOut d4.qx d4.qy d4.zeroQ
    (blkDblPreScan b, mkTokVal (pushDblPre prev true d4.mag d4.sgn d4.zeroQ d4.a0)) ::
      ecdh4WinBodyEntries (nextBank3 b) d4 m ++
      ecdh4WinRestEntries k tblX tblY rem (nextBank3 b)

/-- Parameterized 10-stage 4-core epoch chain for input `inp` and model `M`. -/
def ecdh4ChainOf (inp : P256Ecdh4Input) (M : Ecdh4Model) : List ChainEntry :=
  let k := ecdh4WordsVal inp.1
  let px := ecdh4WordsVal inp.2.1
  let py := ecdh4WordsVal inp.2.2
  let initHost : FifoId → List (BitVec 32) := fun f =>
    match f.val with | 0 => inp.1 | 1 => inp.2.1 | 2 => inp.2.2 | _ => []
  let d4_63 := mkDbl4 k 63 M.bwd7.tblX M.bwd7.tblY M.win64
  let m_63 := mkMadd d4_63.accOut d4_63.qx d4_63.qy d4_63.zeroQ
  (blkStage12Z0,
    mkTokVal (catF initHost (catF (catF (pushStage1 px py M.st1) (pushStage2 M.st1 M.st2))
      (pushZaddu (zadduStepAt M.st1 M.st2 0))))) ::
    (ecdh4ZadduTail M.st1 M.st2 ++
    (blkSafeGcd1Bwd0,
      mkTokVal (catF (pushSafeGcd M.sg1)
        (pushBwd (ecdh4BwdStepAt M.fwd6 M.sg1.dOut 0) (M.fwd6.h2s 5) false))) ::
    (ecdh4BwdTail M.fwd6 M.sg1.dOut ++
    (blkWin64DblPre,
      mkTokVal (catF (pushWin64 k)
        (pushDblPre M.win64 true d4_63.mag d4_63.sgn d4_63.zeroQ d4_63.a0))) ::
    (ecdh4WinBodyEntries 0 d4_63 m_63 ++
    (ecdh4WinRestEntries k M.bwd7.tblX M.bwd7.tblY 63 0 ++
    [(blkStage8EqDblPre,
        mkTokVal (catF (pushStage8Eq M.rZero M.eqFlag)
          (pushDblPre M.win0Dbl4.accOut false 0 0 false M.dbl1A0))),
     (blkDblIterLast 2, mkTokVal (pushDblIter M.dbl1Step true)),
     (blkSafeGcd2Stage10, mkTokVal (catF (pushSafeGcd M.sg2) (pushStage10 M)))]))))

/-- Complete 10-stage 4-core epoch chain for input `inp = (kW, pxW, pyW)`. -/
def ecdh4Chain (inp : P256Ecdh4Input) : List ChainEntry :=
  ecdh4ChainOf inp (mkEcdh4Model (ecdh4WordsVal inp.1) (ecdh4WordsVal inp.2.1)
    (ecdh4WordsVal inp.2.2))

/-- Static (input-independent!) list of `EpochBlock4`s matching `(ecdh4Chain inp).map Prod.fst`. -/
def ecdh4WinBodyBlocks (b : Fin 3) : List EpochBlock4 :=
  [blkDblIterMid b, blkDblIterMid (nextBank3 b), blkDblIterMid (next2Bank3 b),
   blkDblIterLast b, blkMadd12 (nextBank3 b)]

def ecdh4WinRestBlocks : Nat → Fin 3 → List EpochBlock4
  | 0, _ => []
  | rem + 1, b =>
    blkDblPreScan b :: ecdh4WinBodyBlocks (nextBank3 b) ++ ecdh4WinRestBlocks rem (nextBank3 b)

def ecdh4Blocks : List EpochBlock4 :=
  [blkStage12Z0, blkZaddu 0, blkZaddu 1, blkZaddu 2, blkZaddu 0, blkZaddu 1,
   blkSafeGcd1Bwd0, blkBwdMid 1, blkBwdMid 2, blkBwdMid 0, blkBwdMid 1, blkBwdMid 2, blkBwdLast,
   blkWin64DblPre] ++
  ecdh4WinBodyBlocks 0 ++
  ecdh4WinRestBlocks 63 0 ++
  [blkStage8EqDblPre, blkDblIterLast 2, blkSafeGcd2Stage10]

theorem ecdh4Chain_map_fst (inp : P256Ecdh4Input) :
    (ecdh4Chain inp).map Prod.fst = ecdh4Blocks := by
  have hrest : ∀ k tblX tblY rem b,
      (ecdh4WinRestEntries k tblX tblY rem b).map Prod.fst = ecdh4WinRestBlocks rem b := by
    intro k tblX tblY rem
    induction rem with
    | zero => intro _; rfl
    | succ r ih =>
      intro b
      simp only [ecdh4WinRestEntries, ecdh4WinRestBlocks, List.map_cons, List.map_nil,
        List.map_append, List.cons_append, ecdh4WinBodyEntries, ecdh4WinBodyBlocks, ih]
  unfold ecdh4Chain ecdh4ChainOf ecdh4Blocks
  simp only [List.map_append, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
    ecdh4ZadduTail, ecdh4BwdTail, ecdh4WinBodyEntries, ecdh4WinBodyBlocks, hrest]

/-! ## 3. `ChainValid (ecdh4Chain inp)` Proof -/

private theorem fin3_cases (b : Fin 3) : b = 0 ∨ b = 1 ∨ b = 2 := by
  rcases b with ⟨n, hn⟩
  match n, hn with
  | 0, _ => exact .inl rfl
  | 1, _ => exact .inr (.inl rfl)
  | 2, _ => exact .inr (.inr rfl)

private theorem mask_subset_of_and_not_eq_zero {a b : BitVec 24}
    (h : (a &&& ~~~b) = 0#24) (bit : Fin 24) (ha : a.getLsbD bit.val = true) :
    b.getLsbD bit.val = true := by
  have h0 := congrArg (fun v : BitVec 24 => v.getLsbD bit.val) h
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, bit.isLt,
    decide_true, ha, Bool.true_and] at h0
  cases hb : b.getLsbD bit.val
  · rw [hb] at h0; cases h0
  · rfl

private theorem chainValid_cons_of_mid {e₁ e₂ : ChainEntry} {rest : List ChainEntry}
    {bNext : Fin 3} {endF : FifoId → Nat}
    (hmid : checkMidBlock e₁.1 bNext endF = true)
    (hstart : checkStartsWaitA e₂.1 bNext = true)
    (hit : ∀ fid : FifoId, e₂.1.initTok fid = endF fid)
    (htok : ∀ fid i, i < e₂.1.initTok fid →
      e₂.2 fid i = e₁.2 fid (blockPops e₁.1 fid e₁.1.endProg + i))
    (hev1 : e₂.1.initEv1 = stdEv1 bNext)
    (hev0 : e₂.1.initEv0 = stdEv0 bNext)
    (hrest : ChainValid (e₂ :: rest)) :
    ChainValid (e₁ :: e₂ :: rest) := by
  unfold checkMidBlock at hmid
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hmid
  rcases hmid with ⟨⟨⟨⟨⟨hchk, hbar⟩, hendF⟩, he1⟩, he0⟩, hno⟩
  refine ⟨hchk, ?_, ?_, ⟨evA bNext, hbar, ?_, htok, ?_, ?_, ?_⟩, hrest⟩
  · intro c k f t hk
    have hc : c ∈ ([0, 1, 2, 3] : List CoreId) := by
      rcases fin4_cases c with rfl | rfl | rfl | rfl <;> simp
    have hmem : BlockOp.push f t true ∈ e₁.1.ops c := List.mem_of_getElem? hk
    have hall := List.all_eq_true.mp (List.all_eq_true.mp hno c hc) _ hmem
    cases hall
  · intro c k hk
    have hc : c ∈ ([0, 1, 2, 3] : List CoreId) := by
      rcases fin4_cases c with rfl | rfl | rfl | rfl <;> simp
    have hmem : BlockOp.halt ∈ e₁.1.ops c := List.mem_of_getElem? hk
    have hall := List.all_eq_true.mp (List.all_eq_true.mp hno c hc) _ hmem
    cases hall
  · intro fid
    have hf : fid ∈ ([0, 1, 2, 3] : List FifoId) := by
      rcases fin4_cases fid with rfl | rfl | rfl | rfl <;> simp
    have heq : e₁.1.endTok fid = endF fid := decide_eq_true_eq.mp (List.all_eq_true.mp hendF fid hf)
    rw [hit fid, heq]
  · intro bit hbit
    rw [hev1] at hbit
    exact mask_subset_of_and_not_eq_zero he1 bit hbit
  · intro bit hbit
    rw [hev0] at hbit
    exact mask_subset_of_and_not_eq_zero he0 bit hbit
  · intro c hcne3
    right
    have hc : c ∈ ([0, 1, 2] : List CoreId) := by
      rcases fin4_cases c with rfl | rfl | rfl | rfl
      · simp
      · simp
      · simp
      · exact absurd rfl hcne3
    have h0 : (e₂.1.ops c)[0]? = some (.evWait (evA bNext)) := by
      have hall := List.all_eq_true.mp hstart c hc
      exact beq_iff_eq.mp (decide_eq_true_eq.mp hall)
    unfold chainIoOps
    simp only [List.map_cons, List.flatten_cons]
    cases hops : e₂.1.ops c with
    | nil => rw [hops] at h0; cases h0
    | cons op tl =>
      rw [hops] at h0
      injection h0 with hop
      subst hop
      rfl

private theorem chainValid_final_entry {e : ChainEntry} (h : checkFinalBlock e.1 = true) :
    ChainValid [e] := by
  unfold checkFinalBlock at h
  simp only [Bool.and_eq_true] at h
  refine ⟨h.1.1.1.1.1.1.1.1, fun c k f t hk c' k' hk' => ?_⟩
  have hc : c ∈ ([0, 1, 2, 3] : List CoreId) := by
    rcases fin4_cases c with rfl | rfl | rfl | rfl <;> simp
  have hc' : c' ∈ ([0, 1, 2, 3] : List CoreId) := by
    rcases fin4_cases c' with rfl | rfl | rfl | rfl <;> simp
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp h.2 c hc) _ (List.mem_of_getElem? hk)
  have h2 := List.all_eq_true.mp (List.all_eq_true.mp h1 c' hc') _ (List.mem_of_getElem? hk')
  simp at h2

private theorem tok_handoff_zero {e₁ e₂ : ChainEntry} (h0 : ∀ f, e₂.1.initTok f = 0) :
    ∀ fid i, i < e₂.1.initTok fid →
      e₂.2 fid i = e₁.2 fid (blockPops e₁.1 fid e₁.1.endProg + i) := by
  intro fid i hi
  rw [h0 fid] at hi
  cases hi

private theorem tok_handoff_f1 {e₁ e₂ : ChainEntry} {ws1 ws2 : List (BitVec 32)} {a : Nat}
    (h1 : e₁.2 1 = fun t => (ws1 ++ w8OfNat a).getD t 0#32)
    (h2 : e₂.2 1 = fun t => (w8OfNat a ++ ws2).getD t 0#32)
    (hpop1 : blockPops e₁.1 1 e₁.1.endProg = ws1.length)
    (hit : e₂.1.initTok = initTokF1) :
    ∀ fid i, i < e₂.1.initTok fid →
      e₂.2 fid i = e₁.2 fid (blockPops e₁.1 fid e₁.1.endProg + i) := by
  intro fid i hi
  rw [hit] at hi
  rcases fin4_cases fid with rfl | rfl | rfl | rfl
  · cases hi
  · have hi8 : i < 8 := hi
    rw [h1, h2, hpop1]
    have hlen : (w8OfNat a).length = 8 := ecdh4NatToWords32_length 8 a
    simp only [List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by omega : i < (w8OfNat a).length),
      List.getElem?_append_right (Nat.le_add_right ws1.length i),
      Nat.add_sub_cancel_left]
  · cases hi
  · cases hi

private theorem w8_len (x : Nat) : (w8OfNat x).length = 8 := ecdh4NatToWords32_length 8 x
private theorem mul2H_len (a b : Nat) : (mul2HWords a b).length = 12 :=
    ecdh4NatToWords32_length 12 _

private theorem blockPops_dblPre_f1 (b : Fin 3) :
    blockPops (blkDblPreScan b) 1 (blkDblPreScan b).endProg = 8 := by
  rcases fin3_cases b with rfl | rfl | rfl <;> decide +kernel

private theorem blockPops_win64DblPre_f1 :
    blockPops blkWin64DblPre 1 blkWin64DblPre.endProg = 8 := by decide +kernel

private theorem blockPops_s8EqDblPre_f1 :
    blockPops blkStage8EqDblPre 1 blkStage8EqDblPre.endProg = 9 := by decide +kernel

private theorem blockPops_dblMid_f1 (b : Fin 3) :
    blockPops (blkDblIterMid b) 1 (blkDblIterMid b).endProg = 40 := by
  rcases fin3_cases b with rfl | rfl | rfl <;> decide +kernel

private theorem split_and_dec {a b : Bool} (h : (a && decide (b = true)) = true) :
    a = true ∧ b = true :=
  let ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
  ⟨ha, decide_eq_true_eq.mp hb⟩

private theorem cert_dblPre_all (b : Fin 3) :
    checkMidBlock (blkDblPreScan b) (nextBank3 b) initTokF1 = true ∧
    checkStartsWaitA (blkDblPreScan b) b = true := by
  rcases fin3_cases b with rfl | rfl | rfl
  · exact split_and_dec cert_dblPre_0
  · exact split_and_dec cert_dblPre_1
  · exact split_and_dec cert_dblPre_2

private theorem cert_dblMid_all (b : Fin 3) :
    checkMidBlock (blkDblIterMid b) (nextBank3 b) initTokF1 = true ∧
    checkStartsWaitA (blkDblIterMid b) b = true := by
  rcases fin3_cases b with rfl | rfl | rfl
  · exact split_and_dec cert_dblMid_0
  · exact split_and_dec cert_dblMid_1
  · exact split_and_dec cert_dblMid_2

private theorem cert_dblLast_all (b : Fin 3) :
    checkMidBlock (blkDblIterLast b) (nextBank3 b) initTok0 = true ∧
    checkStartsWaitA (blkDblIterLast b) b = true := by
  rcases fin3_cases b with rfl | rfl | rfl
  · exact split_and_dec cert_dblLast_0
  · exact split_and_dec cert_dblLast_1
  · exact split_and_dec cert_dblLast_2

private theorem cert_madd12_all (b : Fin 3) :
    checkMidBlock (blkMadd12 b) (next2Bank3 b) initTok0 = true ∧
    checkStartsWaitA (blkMadd12 b) b = true := by
  rcases fin3_cases b with rfl | rfl | rfl
  · rw [show next2Bank3 0 = 2 from rfl]; exact split_and_dec cert_madd12_0
  · rw [show next2Bank3 1 = 0 from rfl]; exact split_and_dec cert_madd12_1
  · rw [show next2Bank3 2 = 1 from rfl]; exact split_and_dec cert_madd12_2

private theorem nextBank3_next2Bank3 (b : Fin 3) : nextBank3 (next2Bank3 b) = b := by
  rcases fin3_cases b with rfl | rfl | rfl <;> rfl

private theorem next2Bank3_nextBank3 (b : Fin 3) : next2Bank3 (nextBank3 b) = b := by
  rcases fin3_cases b with rfl | rfl | rfl <;> rfl

private theorem buildEpochBlock4_initTok (r : CoreId → List RawOp) (t : FifoId → Nat)
    (e1 e0 : BitVec 24) (b : Option (Fin 24)) :
    (buildEpochBlock4 r t e1 e0 b).initTok = t := rfl

private theorem buildEpochBlock4_initEv1 (r : CoreId → List RawOp) (t : FifoId → Nat)
    (e1 e0 : BitVec 24) (b : Option (Fin 24)) :
    (buildEpochBlock4 r t e1 e0 b).initEv1 = e1 := rfl

private theorem buildEpochBlock4_initEv0 (r : CoreId → List RawOp) (t : FifoId → Nat)
    (e1 e0 : BitVec 24) (b : Option (Fin 24)) :
    (buildEpochBlock4 r t e1 e0 b).initEv0 = e0 := rfl

private theorem mkEcdh4ModelAux_dbl1_aIn (d k px py : Nat) :
    (mkEcdh4ModelAux d k px py).dbl1Step.aIn = (mkEcdh4ModelAux d k px py).dbl1A0 := rfl

private def BlkInit0 (B : EpochBlock4) (b : Fin 3) : Prop :=
  (∀ f, B.initTok f = 0) ∧ B.initEv1 = stdEv1 b ∧ B.initEv0 = stdEv0 b

private def BlkInitF1 (B : EpochBlock4) (b : Fin 3) : Prop :=
  B.initTok = initTokF1 ∧ B.initEv1 = stdEv1 b ∧ B.initEv0 = stdEv0 b

private theorem blk_init0_props {r : CoreId → List RawOp} {b : Fin 3} {bar : Option (Fin 24)} :
    BlkInit0 (buildEpochBlock4 r initTok0 (stdEv1 b) (stdEv0 b) bar) b :=
  ⟨fun f => congrFun (buildEpochBlock4_initTok ..) f,
    buildEpochBlock4_initEv1 .., buildEpochBlock4_initEv0 ..⟩

private theorem blk_initF1_props {r : CoreId → List RawOp} {b : Fin 3} {bar : Option (Fin 24)} :
    BlkInitF1 (buildEpochBlock4 r initTokF1 (stdEv1 b) (stdEv0 b) bar) b :=
  ⟨buildEpochBlock4_initTok .., buildEpochBlock4_initEv1 .., buildEpochBlock4_initEv0 ..⟩

private theorem blkMadd12_init (b : Fin 3) : BlkInit0 (blkMadd12 b) b := by
  unfold blkMadd12; exact blk_init0_props

private theorem blkSg2S10_init : BlkInit0 blkSafeGcd2Stage10 0 := by
  unfold blkSafeGcd2Stage10; exact blk_init0_props

private theorem blkDblLast_init (b : Fin 3) : BlkInitF1 (blkDblIterLast b) b := by
  unfold blkDblIterLast; exact blk_initF1_props

private theorem blkS8EqDblPre_init : BlkInit0 blkStage8EqDblPre 0 := by
  unfold blkStage8EqDblPre; exact blk_init0_props

private theorem blkDblPre_init (b : Fin 3) : BlkInit0 (blkDblPreScan b) b := by
  unfold blkDblPreScan; exact blk_init0_props

private theorem blkDblMid_init (b : Fin 3) : BlkInitF1 (blkDblIterMid b) b := by
  unfold blkDblIterMid; exact blk_initF1_props

private theorem blkWin64_init : BlkInit0 blkWin64DblPre 1 := by
  unfold blkWin64DblPre; exact blk_init0_props

private theorem mkEcdh4Model_dbl1_aIn (k px py : Nat) :
    (mkEcdh4Model k px py).dbl1Step.aIn = (mkEcdh4Model k px py).dbl1A0 := by
  rw [mkEcdh4Model]
  exact mkEcdh4ModelAux_dbl1_aIn 63 k px py

private theorem blkBwdLast_init : BlkInit0 blkBwdLast 0 := by
  unfold blkBwdLast; exact blk_init0_props

private theorem blkBwdMid_init (b : Fin 3) : BlkInit0 (blkBwdMid b) b := by
  unfold blkBwdMid; exact blk_init0_props

private theorem blkSg1Bwd0_init : BlkInit0 blkSafeGcd1Bwd0 2 := by
  unfold blkSafeGcd1Bwd0; exact blk_init0_props

private theorem blkZaddu_init (b : Fin 3) : BlkInit0 (blkZaddu b) b := by
  unfold blkZaddu; exact blk_init0_props

private theorem cons_zero_mid {B₁ B₂ : EpochBlock4} {tv₁ tv₂ : FifoId → Nat → BitVec 32}
    {rest : List ChainEntry} {b : Fin 3}
    (h1 : checkMidBlock B₁ b initTok0 = true)
    (h2 : checkStartsWaitA B₂ b = true)
    (hi : BlkInit0 B₂ b)
    (hT : ChainValid ((B₂, tv₂) :: rest)) :
    ChainValid ((B₁, tv₁) :: (B₂, tv₂) :: rest) :=
  chainValid_cons_of_mid (e₁ := (B₁, tv₁)) (e₂ := (B₂, tv₂))
    h1 h2 hi.1 (tok_handoff_zero (e₁ := (B₁, tv₁)) (e₂ := (B₂, tv₂)) hi.1) hi.2.1 hi.2.2 hT

private theorem cons_f1_mid {B₁ B₂ : EpochBlock4} {tv₁ tv₂ : FifoId → Nat → BitVec 32}
    {rest : List ChainEntry} {b : Fin 3} {ws1 ws2 : List (BitVec 32)} {a : Nat}
    (h1 : checkMidBlock B₁ b initTokF1 = true)
    (h2 : checkStartsWaitA B₂ b = true)
    (hi : BlkInitF1 B₂ b)
    (ht1 : tv₁ 1 = fun t => (ws1 ++ w8OfNat a).getD t 0#32)
    (ht2 : tv₂ 1 = fun t => (w8OfNat a ++ ws2).getD t 0#32)
    (hpop1 : blockPops B₁ 1 B₁.endProg = ws1.length)
    (hT : ChainValid ((B₂, tv₂) :: rest)) :
    ChainValid ((B₁, tv₁) :: (B₂, tv₂) :: rest) :=
  chainValid_cons_of_mid (e₁ := (B₁, tv₁)) (e₂ := (B₂, tv₂))
    h1 h2 (fun f => congrFun hi.1 f)
    (tok_handoff_f1 (e₁ := (B₁, tv₁)) (e₂ := (B₂, tv₂)) ht1 ht2 hpop1 hi.1)
    hi.2.1 hi.2.2 hT

private theorem winBody_chainValid (b : Fin 3) (d4 : Ecdh4Dbl4) (m : Ecdh4Madd)
    (ha1 : d4.s1.aIn = d4.s0.aNext) (ha2 : d4.s2.aIn = d4.s1.aNext) (ha3 : d4.s3.aIn = d4.s2.aNext)
    (BNext : EpochBlock4) (tvNext : FifoId → Nat → BitVec 32) (rest : List ChainEntry)
    (hStartNext : checkStartsWaitA BNext b = true)
    (hInitNext : BlkInit0 BNext b)
    (hTail : ChainValid ((BNext, tvNext) :: rest)) :
    ChainValid (ecdh4WinBodyEntries b d4 m ++ (BNext, tvNext) :: rest) := by
  dsimp only [ecdh4WinBodyEntries, List.cons_append, List.nil_append]
  have h1 := cert_dblMid_all b
  have h2 := cert_dblMid_all (nextBank3 b)
  have h3 := cert_dblMid_all (next2Bank3 b)
  have h4 := cert_dblLast_all b
  have h5 := cert_madd12_all (nextBank3 b)
  have hnb1 : nextBank3 (nextBank3 b) = next2Bank3 b := by
    rcases fin3_cases b with rfl | rfl | rfl <;> rfl
  have hnb2 : nextBank3 (next2Bank3 b) = b := nextBank3_next2Bank3 b
  have hnb3 : next2Bank3 (nextBank3 b) = b := next2Bank3_nextBank3 b
  have hlen40 : ∀ s : Ecdh4DblStep,
      (w8OfNat s.aIn ++ w8OfNat s.dVal ++ mul2HWords s.dVal s.xIn ++ mul2HWords s.aIn s.dX).length =
        40 := by
    intro s
    simp [w8_len, mul2H_len]
  have hpushF1 : ∀ (s : Ecdh4DblStep) (isLast : Bool),
      pushDblIter s isLast 1 =
        w8OfNat s.aIn ++ (w8OfNat s.dVal ++ mul2HWords s.dVal s.xIn ++ mul2HWords s.aIn s.dX ++
          if isLast then [] else w8OfNat s.aNext) := by
    intro s isLast
    change w8OfNat s.aIn ++ w8OfNat s.dVal ++ mul2HWords s.dVal s.xIn ++ mul2HWords s.aIn s.dX ++
      (if isLast then [] else w8OfNat s.aNext) = _
    simp only [List.append_assoc]
  have hpushF1End : ∀ (s : Ecdh4DblStep),
      pushDblIter s false 1 =
        (w8OfNat s.aIn ++ w8OfNat s.dVal ++ mul2HWords s.dVal s.xIn ++ mul2HWords s.aIn s.dX) ++
          w8OfNat s.aNext := by
    intro s
    change w8OfNat s.aIn ++ w8OfNat s.dVal ++ mul2HWords s.dVal s.xIn ++ mul2HWords s.aIn s.dX ++
      (if false then [] else w8OfNat s.aNext) = _
    simp only [Bool.false_eq_true, ↓reduceIte, List.append_assoc]
  have h5m : checkMidBlock (blkMadd12 (nextBank3 b)) b initTok0 = true := by
    have h := h5.1; rw [hnb3] at h; exact h
  have h3m : checkMidBlock (blkDblIterMid (next2Bank3 b)) b initTokF1 = true := by
    have h := h3.1; rw [hnb2] at h; exact h
  have h2m : checkMidBlock (blkDblIterMid (nextBank3 b)) (next2Bank3 b) initTokF1 = true := by
    have h := h2.1; rw [hnb1] at h; exact h
  refine cons_f1_mid h1.1 h2.2 (blkDblMid_init (nextBank3 b))
    (ws1 := w8OfNat d4.s0.aIn ++ w8OfNat d4.s0.dVal ++ mul2HWords d4.s0.dVal d4.s0.xIn ++
      mul2HWords d4.s0.aIn d4.s0.dX)
    (ws2 := w8OfNat d4.s1.dVal ++ mul2HWords d4.s1.dVal d4.s1.xIn ++
      mul2HWords d4.s1.aIn d4.s1.dX ++ w8OfNat d4.s1.aNext)
    (a := d4.s0.aNext)
    (by funext t; change (pushDblIter d4.s0 false 1).getD t 0#32 = _; rw [hpushF1End])
    (by funext t; change (pushDblIter d4.s1 false 1).getD t 0#32 = _; rw [hpushF1, ha1]; rfl)
    ((blockPops_dblMid_f1 b).trans (hlen40 d4.s0).symm) ?_
  refine cons_f1_mid h2m h3.2 (blkDblMid_init (next2Bank3 b))
    (ws1 := w8OfNat d4.s1.aIn ++ w8OfNat d4.s1.dVal ++ mul2HWords d4.s1.dVal d4.s1.xIn ++
      mul2HWords d4.s1.aIn d4.s1.dX)
    (ws2 := w8OfNat d4.s2.dVal ++ mul2HWords d4.s2.dVal d4.s2.xIn ++
      mul2HWords d4.s2.aIn d4.s2.dX ++ w8OfNat d4.s2.aNext)
    (a := d4.s1.aNext)
    (by funext t; change (pushDblIter d4.s1 false 1).getD t 0#32 = _; rw [hpushF1End])
    (by funext t; change (pushDblIter d4.s2 false 1).getD t 0#32 = _; rw [hpushF1, ha2]; rfl)
    ((blockPops_dblMid_f1 (nextBank3 b)).trans (hlen40 d4.s1).symm) ?_
  refine cons_f1_mid h3m h4.2 (blkDblLast_init b)
    (ws1 := w8OfNat d4.s2.aIn ++ w8OfNat d4.s2.dVal ++ mul2HWords d4.s2.dVal d4.s2.xIn ++
      mul2HWords d4.s2.aIn d4.s2.dX)
    (ws2 := w8OfNat d4.s3.dVal ++ mul2HWords d4.s3.dVal d4.s3.xIn ++
      mul2HWords d4.s3.aIn d4.s3.dX ++ [])
    (a := d4.s2.aNext)
    (by funext t; change (pushDblIter d4.s2 false 1).getD t 0#32 = _; rw [hpushF1End])
    (by funext t; change (pushDblIter d4.s3 true 1).getD t 0#32 = _; rw [hpushF1, ha3]; rfl)
    ((blockPops_dblMid_f1 (next2Bank3 b)).trans (hlen40 d4.s2).symm) ?_
  refine cons_zero_mid h4.1 h5.2 (blkMadd12_init (nextBank3 b)) ?_
  exact cons_zero_mid h5m hStartNext hInitNext hTail

private theorem winRest_chainValid (k : Nat) (tblX tblY : Nat → Nat)
    (rem : Nat) (b : Fin 3) (BEnd : EpochBlock4) (tvEnd : FifoId → Nat → BitVec 32)
    (rest : List ChainEntry)
    (bEnd : Fin 3) (hbEnd : bEnd = ⟨(b.val + rem) % 3, Nat.mod_lt _ (by decide)⟩)
    (hStartEnd : checkStartsWaitA BEnd bEnd = true)
    (hInitEnd : BlkInit0 BEnd bEnd)
    (hTail : ChainValid ((BEnd, tvEnd) :: rest)) :
    ChainValid (ecdh4WinRestEntries k tblX tblY rem b ++ (BEnd, tvEnd) :: rest) := by
  induction rem generalizing b with
  | zero =>
    have hbEq : bEnd = b := by
      rw [hbEnd]
      apply Fin.ext
      simp only [Nat.add_zero]
      exact Nat.mod_eq_of_lt b.isLt
    subst hbEq
    exact hTail
  | succ r ih =>
    have hnb : bEnd = ⟨((nextBank3 b).val + r) % 3, Nat.mod_lt _ (by decide)⟩ := by
      rw [hbEnd]
      apply Fin.ext
      change (b.val + (r + 1)) % 3 = ((b.val + 1) % 3 + r) % 3
      rw [Nat.add_mod ((b.val + 1) % 3), Nat.mod_mod, ← Nat.add_mod,
        show b.val + 1 + r = b.val + (r + 1) by omega]
    have hRec := ih (nextBank3 b) hnb
    dsimp only [ecdh4WinRestEntries]
    rw [List.append_assoc, List.cons_append]
    have hpre := cert_dblPre_all b
    let prev := ecdh4MainAcc k tblX tblY (63 - r)
    let d4 := mkDbl4 k (63 - (63 - r)) tblX tblY prev
    let m := mkMadd d4.accOut d4.qx d4.qy d4.zeroQ
    have hBodyTail : ChainValid (ecdh4WinBodyEntries (nextBank3 b) d4 m ++
        (ecdh4WinRestEntries k tblX tblY r (nextBank3 b) ++ (BEnd, tvEnd) :: rest)) := by
      cases r with
      | zero =>
        have hbEq : bEnd = nextBank3 b := by
          rw [hnb]
          apply Fin.ext
          simp only [Nat.add_zero]
          exact Nat.mod_eq_of_lt (nextBank3 b).isLt
        subst hbEq
        exact winBody_chainValid
          (nextBank3 b) d4 m rfl rfl rfl BEnd tvEnd rest hStartEnd hInitEnd hTail
      | succ r' =>
        have hpreNext := cert_dblPre_all (nextBank3 b)
        exact winBody_chainValid (nextBank3 b) d4 m rfl rfl rfl (blkDblPreScan (nextBank3 b)) _ _
          hpreNext.2 (blkDblPre_init (nextBank3 b)) hRec
    have hMid := cert_dblMid_all (nextBank3 b)
    exact cons_f1_mid hpre.1 hMid.2 (blkDblMid_init (nextBank3 b))
      (ws1 := w8OfNat prev.y)
      (ws2 := w8OfNat d4.s0.dVal ++ mul2HWords d4.s0.dVal d4.s0.xIn ++
        mul2HWords d4.s0.aIn d4.s0.dX ++ w8OfNat d4.s0.aNext)
      (a := d4.a0)
      (by funext t; rfl)
      (by
        funext t
        change (pushDblIter d4.s0 false 1).getD t 0#32 = _
        unfold pushDblIter
        simp only [Bool.false_eq_true, ↓reduceIte, List.append_assoc]
        rfl)
      ((blockPops_dblPre_f1 b).trans (w8_len prev.y).symm)
      hBodyTail

private theorem checkFinalBlock_extract (B : EpochBlock4) (h : checkFinalBlock B = true) :
    checkEpochBlock4 B = true ∧
    checkStartsWaitA B 0 = true ∧
    0 < (B.ops 0).length ∧
    B.endTok 2 = 8 ∧
    B.endTok 3 = 1 ∧
    blockPops B 2 B.endProg = 48 ∧
    (B.need 0).getD (B.ops 0).length ⟨0, 0, 0, 0⟩ = B.endProg ∧
    ([0, 1, 2, 3] : List CoreId).all (fun c =>
      (B.ops c).all fun | .push 2 _ true => false | _ => true) = true := by
  unfold checkFinalBlock at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, _⟩
  exact ⟨h1, h2, h3, h4, h5, h6, (vec4Eq_iff _ _).mp h7, h8⟩

private theorem winBody_winRest_chainValid (k : Nat) (tblX tblY : Nat → Nat)
    (b : Fin 3) (d4 : Ecdh4Dbl4) (m : Ecdh4Madd)
    (ha1 : d4.s1.aIn = d4.s0.aNext) (ha2 : d4.s2.aIn = d4.s1.aNext) (ha3 : d4.s3.aIn = d4.s2.aNext)
    (r : Nat) (BEnd : EpochBlock4) (tvEnd : FifoId → Nat → BitVec 32) (rest : List ChainEntry)
    (hRec : ChainValid (ecdh4WinRestEntries k tblX tblY (r + 1) b ++ (BEnd, tvEnd) :: rest)) :
    ChainValid (ecdh4WinBodyEntries b d4 m ++
      (ecdh4WinRestEntries k tblX tblY (r + 1) b ++ (BEnd, tvEnd) :: rest)) := by
  have hpreNext := cert_dblPre_all b
  exact winBody_chainValid b d4 m ha1 ha2 ha3 (blkDblPreScan b) _ _ hpreNext.2
    (blkDblPre_init b) hRec

private theorem pushWin64_f1 (k : Nat) : pushWin64 k 1 = [] := rfl

private theorem pushDblPre_f1 (acc : Ecdh4Acc) (scan : Bool) (mag sgn : Nat) (zeroQ : Bool)
    (a0 : Nat) : pushDblPre acc scan mag sgn zeroQ a0 1 = w8OfNat acc.y ++ w8OfNat a0 := by
  unfold pushDblPre
  cases calcAPre acc.x acc.zsq
  rfl

private theorem mkDbl4_s0_aIn (k w : Nat) (tx ty : Nat → Nat) (acc : Ecdh4Acc) :
    (mkDbl4 k w tx ty acc).s0.aIn = (mkDbl4 k w tx ty acc).a0 := rfl

private theorem ecdh4ChainOf_valid (inp : P256Ecdh4Input) (M : Ecdh4Model)
    (hDbl1A : M.dbl1Step.aIn = M.dbl1A0) : ChainValid (ecdh4ChainOf inp M) := by
  unfold ecdh4ChainOf
  simp (config := { zetaHave := true }) only [ecdh4ZadduTail, ecdh4BwdTail,
    List.cons_append, List.nil_append]
  generalize ecdh4WordsVal inp.1 = k
  have hFin : ChainValid [(blkSafeGcd2Stage10,
    mkTokVal (catF (pushSafeGcd M.sg2) (pushStage10 M)))] :=
    chainValid_final_entry cert_sg2Stage10
  have hS8Start : checkStartsWaitA blkSafeGcd2Stage10 0 = true :=
    (checkFinalBlock_extract blkSafeGcd2Stage10 cert_sg2Stage10).2.1
  have hS8Dbl : ChainValid [(blkDblIterLast 2, mkTokVal (pushDblIter M.dbl1Step true)),
      (blkSafeGcd2Stage10, mkTokVal (catF (pushSafeGcd M.sg2) (pushStage10 M)))] :=
    cons_zero_mid (split_and_dec cert_dblLast_2).1 hS8Start blkSg2S10_init hFin
  have hDL2 := blkDblLast_init 2
  have hS8Pre : ChainValid [
      (blkStage8EqDblPre, mkTokVal (catF (pushStage8Eq M.rZero M.eqFlag)
        (pushDblPre M.win0Dbl4.accOut false 0 0 false M.dbl1A0))),
      (blkDblIterLast 2, mkTokVal (pushDblIter M.dbl1Step true)),
      (blkSafeGcd2Stage10, mkTokVal (catF (pushSafeGcd M.sg2) (pushStage10 M)))] :=
    cons_f1_mid (split_and_dec cert_s8EqDblPre).1 (split_and_dec cert_dblLast_2).2 hDL2
      (ws1 := [if M.eqFlag then 0xffffffff#32 else 0#32] ++ w8OfNat M.win0Dbl4.accOut.y)
      (ws2 := w8OfNat M.dbl1Step.dVal ++ mul2HWords M.dbl1Step.dVal M.dbl1Step.xIn ++
        mul2HWords M.dbl1Step.aIn M.dbl1Step.dX ++ [])
      (a := M.dbl1A0)
      (by
        funext t
        change (pushStage8Eq M.rZero M.eqFlag 1 ++
          pushDblPre M.win0Dbl4.accOut false 0 0 false M.dbl1A0 1).getD t 0#32 = _
        rw [pushDblPre_f1]
        change ([if M.eqFlag then 0xffffffff#32 else 0#32] ++
          (w8OfNat M.win0Dbl4.accOut.y ++ w8OfNat M.dbl1A0)).getD t 0#32 = _
        simp only [List.append_assoc])
      (by
        funext t
        change (w8OfNat M.dbl1Step.aIn ++ w8OfNat M.dbl1Step.dVal ++
          mul2HWords M.dbl1Step.dVal M.dbl1Step.xIn ++
          mul2HWords M.dbl1Step.aIn M.dbl1Step.dX ++ []).getD t 0#32 = _
        simp only [List.append_assoc, hDbl1A])
      (blockPops_s8EqDblPre_f1.trans (by simp [w8_len]))
      hS8Dbl
  have hWin63 := winRest_chainValid k M.bwd7.tblX M.bwd7.tblY 63 0
    blkStage8EqDblPre
    (mkTokVal (catF (pushStage8Eq M.rZero M.eqFlag)
      (pushDblPre M.win0Dbl4.accOut false 0 0 false M.dbl1A0)))
    [(blkDblIterLast 2, mkTokVal (pushDblIter M.dbl1Step true)),
     (blkSafeGcd2Stage10, mkTokVal (catF (pushSafeGcd M.sg2) (pushStage10 M)))]
    0 rfl (split_and_dec cert_s8EqDblPre).2 blkS8EqDblPre_init hS8Pre
  have hD4A : (mkDbl4 k 63 M.bwd7.tblX M.bwd7.tblY M.win64).s0.aIn =
      (mkDbl4 k 63 M.bwd7.tblX M.bwd7.tblY M.win64).a0 := mkDbl4_s0_aIn ..
  have hD4A1 : (mkDbl4 k 63 M.bwd7.tblX M.bwd7.tblY M.win64).s1.aIn =
      (mkDbl4 k 63 M.bwd7.tblX M.bwd7.tblY M.win64).s0.aNext := rfl
  have hD4A2 : (mkDbl4 k 63 M.bwd7.tblX M.bwd7.tblY M.win64).s2.aIn =
      (mkDbl4 k 63 M.bwd7.tblX M.bwd7.tblY M.win64).s1.aNext := rfl
  have hD4A3 : (mkDbl4 k 63 M.bwd7.tblX M.bwd7.tblY M.win64).s3.aIn =
      (mkDbl4 k 63 M.bwd7.tblX M.bwd7.tblY M.win64).s2.aNext := rfl
  revert hD4A hD4A1 hD4A2 hD4A3
  generalize mkDbl4 k 63 M.bwd7.tblX M.bwd7.tblY M.win64 = d4_63
  intro hD4A hD4A1 hD4A2 hD4A3
  generalize mkMadd d4_63.accOut d4_63.qx d4_63.qy d4_63.zeroQ = m_63
  have hWin0Body : ChainValid (ecdh4WinBodyEntries 0 d4_63 m_63 ++
      (ecdh4WinRestEntries k M.bwd7.tblX M.bwd7.tblY 63 0 ++
        [(blkStage8EqDblPre, mkTokVal (catF (pushStage8Eq M.rZero M.eqFlag)
            (pushDblPre M.win0Dbl4.accOut false 0 0 false M.dbl1A0))),
         (blkDblIterLast 2, mkTokVal (pushDblIter M.dbl1Step true)),
         (blkSafeGcd2Stage10, mkTokVal (catF (pushSafeGcd M.sg2) (pushStage10 M)))])) :=
    winBody_winRest_chainValid k M.bwd7.tblX M.bwd7.tblY 0 d4_63 m_63
      hD4A1 hD4A2 hD4A3 62 blkStage8EqDblPre _ _ hWin63
  dsimp only [ecdh4WinBodyEntries, List.cons_append, List.nil_append] at hWin0Body ⊢
  have hZ0 := blkZaddu_init 0
  have hZ1 := blkZaddu_init 1
  have hZ2 := blkZaddu_init 2
  have hB0 := blkBwdMid_init 0
  have hB1 := blkBwdMid_init 1
  have hB2 := blkBwdMid_init 2
  have hDM0 := blkDblMid_init 0
  refine cons_zero_mid cert_stage12Z0 (split_and_dec cert_zaddu_0).2 hZ0 ?_
  refine cons_zero_mid (split_and_dec cert_zaddu_0).1 (split_and_dec cert_zaddu_1).2 hZ1 ?_
  refine cons_zero_mid (split_and_dec cert_zaddu_1).1 (split_and_dec cert_zaddu_2).2 hZ2 ?_
  refine cons_zero_mid (split_and_dec cert_zaddu_2).1 (split_and_dec cert_zaddu_0).2 hZ0 ?_
  refine cons_zero_mid (split_and_dec cert_zaddu_0).1 (split_and_dec cert_zaddu_1).2 hZ1 ?_
  refine cons_zero_mid (split_and_dec cert_zaddu_1).1
    (split_and_dec cert_sg1Bwd0).2 blkSg1Bwd0_init ?_
  refine cons_zero_mid (split_and_dec cert_sg1Bwd0).1 (split_and_dec cert_bwdMid_1).2 hB1 ?_
  refine cons_zero_mid (split_and_dec cert_bwdMid_1).1 (split_and_dec cert_bwdMid_2).2 hB2 ?_
  refine cons_zero_mid (split_and_dec cert_bwdMid_2).1 (split_and_dec cert_bwdMid_0).2 hB0 ?_
  refine cons_zero_mid (split_and_dec cert_bwdMid_0).1 (split_and_dec cert_bwdMid_1).2 hB1 ?_
  refine cons_zero_mid (split_and_dec cert_bwdMid_1).1 (split_and_dec cert_bwdMid_2).2 hB2 ?_
  refine cons_zero_mid (split_and_dec cert_bwdMid_2).1
    (split_and_dec cert_bwdLast).2 blkBwdLast_init ?_
  refine cons_zero_mid (split_and_dec cert_bwdLast).1
    (split_and_dec cert_win64DblPre).2 blkWin64_init ?_
  exact cons_f1_mid (split_and_dec cert_win64DblPre).1 (split_and_dec cert_dblMid_0).2
    hDM0
    (ws1 := w8OfNat M.win64.y)
    (ws2 := w8OfNat d4_63.s0.dVal ++ mul2HWords d4_63.s0.dVal d4_63.s0.xIn ++
      mul2HWords d4_63.s0.aIn d4_63.s0.dX ++ w8OfNat d4_63.s0.aNext)
    (a := d4_63.a0)
    (by
      funext t
      change (pushWin64 k 1 ++
        pushDblPre M.win64 true d4_63.mag d4_63.sgn d4_63.zeroQ d4_63.a0 1).getD t 0#32 = _
      rw [pushWin64_f1, pushDblPre_f1, List.nil_append])
    (by
      funext t
      change (pushDblIter d4_63.s0 false 1).getD t 0#32 = _
      unfold pushDblIter
      simp only [Bool.false_eq_true, ↓reduceIte, List.append_assoc]
      exact congrArg (fun x => (w8OfNat x ++ _).getD t 0#32) hD4A)
    (blockPops_win64DblPre_f1.trans (w8_len M.win64.y).symm)
    hWin0Body

/-- **Full 406-Block `ChainValid` Theorem (`ecdh4Chain_valid`):**
Unconditionally certifies arbitrary-interleaving FIFO/event safety, strict 4-core barriers, and
universal deadlock-freedom across ALL 10 stages and ALL 64 Booth windows! -/
theorem ecdh4Chain_valid (inp : P256Ecdh4Input) : ChainValid (ecdh4Chain inp) :=
  ecdh4ChainOf_valid inp
    (mkEcdh4Model (ecdh4WordsVal inp.1) (ecdh4WordsVal inp.2.1) (ecdh4WordsVal inp.2.2))
    (mkEcdh4Model_dbl1_aIn _ _ _)

/-! ## 4. Chain Initial State & Final Output Extraction (`ecdh4Chain_init`,
  `ecdh4Chain_done_out`) -/

theorem ecdh4Chain_ne_nil (inp : P256Ecdh4Input) : ecdh4Chain inp ≠ [] := by
  unfold ecdh4Chain ecdh4ChainOf
  exact List.cons_ne_nil _ _

private theorem ecdh4Chain_head_eq (inp : P256Ecdh4Input) :
    let k := ecdh4WordsVal inp.1
    let px := ecdh4WordsVal inp.2.1
    let py := ecdh4WordsVal inp.2.2
    let M := mkEcdh4Model k px py
    let initHost : FifoId → List (BitVec 32) := fun f =>
      match f.val with | 0 => inp.1 | 1 => inp.2.1 | 2 => inp.2.2 | _ => []
    (ecdh4Chain inp)[0]'(List.length_pos_iff.mpr (ecdh4Chain_ne_nil inp)) =
      (blkStage12Z0,
        mkTokVal (catF initHost (catF (catF (pushStage1 px py M.st1) (pushStage2 M.st1 M.st2))
          (pushZaddu (zadduStepAt M.st1 M.st2 0))))) := rfl

private theorem ecdh4ChainOf_getLast_eq (inp : P256Ecdh4Input) (M : Ecdh4Model) :
    (ecdh4ChainOf inp M).getLast (by unfold ecdh4ChainOf; exact List.cons_ne_nil _ _) =
      (blkSafeGcd2Stage10, mkTokVal (catF (pushSafeGcd M.sg2) (pushStage10 M))) := by
  unfold ecdh4ChainOf
  dsimp (config := { zetaHave := true }) only
  rw [List.getLast_cons (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))]
  rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)]
  rw [List.getLast_cons (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))]
  rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)]
  rw [List.getLast_cons (List.append_ne_nil_of_right_ne_nil _
    (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)))]
  rw [List.getLast_append_of_ne_nil _ (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))]
  rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)]
  rfl

private theorem ecdh4Chain_getLast_eq (inp : P256Ecdh4Input) :
    let k := ecdh4WordsVal inp.1
    let px := ecdh4WordsVal inp.2.1
    let py := ecdh4WordsVal inp.2.2
    let M := mkEcdh4Model k px py
    (ecdh4Chain inp).getLast (ecdh4Chain_ne_nil inp) =
      (blkSafeGcd2Stage10, mkTokVal (catF (pushSafeGcd M.sg2) (pushStage10 M))) :=
  ecdh4ChainOf_getLast_eq inp _

/-- Initial shared-state entry invariant for `ecdh4Chain inp` right after `feedP256Ecdh4Inputs`. -/
theorem ecdh4Chain_init {inp : P256Ecdh4Input} {bio0 : BioSystem}
    {tr : CoreId → List CoreStepSpec}
    (hV : P256Ecdh4ValidInput inp)
    (hR : CryptoBioReadyState 15#4 P256Ecdh4ImemsLoaded bio0) :
    ChainFullInv (ecdh4Chain inp) tr ⟨0, 0, 0, 0⟩ (feedP256Ecdh4Inputs inp bio0).shared := by
  have hp := feedP256Ecdh4Inputs_props inp bio0 ⟨hV.1, hV.2.1, hV.2.2.1⟩ hR
  have hhd := ecdh4Chain_head_eq inp
  have htok0 : blkStage12Z0.initTok = initTokStart := buildEpochBlock4_initTok ..
  have hev10 : blkStage12Z0.initEv1 = 0#24 := buildEpochBlock4_initEv1 ..
  refine chainFullInv_init (ecdh4Chain_valid inp) (ecdh4Chain_ne_nil inp) hp.2.2.2.2.1 ?_ ?_ ?_
  · intro fid
    rw [List.head_eq_getElem, hhd, htok0]
    rcases fin4_cases fid with rfl | rfl | rfl | rfl
    · rw [hp.2.2.2.2.2.1]
      apply List.ext_getElem
      · simp [initTokStart, hV.1]
      · intro i h1 _
        have hi8 : i < 8 := by rw [hV.1] at h1; exact h1
        simp only [List.getElem_map, List.getElem_range]
        change inp.1[i]'h1 = (inp.1 ++ _).getD i 0#32
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left h1,
          List.getElem?_eq_getElem h1, Option.getD_some]
    · rw [hp.2.2.2.2.2.2.1]
      apply List.ext_getElem
      · simp [initTokStart, hV.2.1]
      · intro i h1 _
        have hi8 : i < 8 := by rw [hV.2.1] at h1; exact h1
        simp only [List.getElem_map, List.getElem_range]
        change inp.2.1[i]'h1 = (inp.2.1 ++ _).getD i 0#32
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left h1,
          List.getElem?_eq_getElem h1, Option.getD_some]
    · rw [hp.2.2.2.2.2.2.2.1]
      apply List.ext_getElem
      · simp [initTokStart, hV.2.2.1]
      · intro i h1 _
        have hi8 : i < 8 := by rw [hV.2.2.1] at h1; exact h1
        simp only [List.getElem_map, List.getElem_range]
        change inp.2.2[i]'h1 = (inp.2.2 ++ _).getD i 0#32
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left h1,
          List.getElem?_eq_getElem h1, Option.getD_some]
    · rw [hp.2.2.2.2.2.2.2.2]
      rfl
  · intro b hb
    rw [List.head_eq_getElem, hhd, hev10] at hb
    simp at hb
  · intro b _
    rw [hp.2.2.2.1]
    simp

private theorem chain_done_out_gen {inp : P256Ecdh4Input} {tr : CoreId → List CoreStepSpec}
    {p : Vec4 Nat} {sh : BioSharedState}
    (B : EpochBlock4) (ch : List ChainEntry) (hne' : ch ≠ [])
    (hV : P256Ecdh4ValidInput inp)
    (hp0 : p.get 0 = (tr 0).length)
    (hchkLast : checkEpochBlock4 B = true)
    (hpos0 : 0 < (B.ops 0).length)
    (hend2 : B.endTok 2 = 8) (hend3 : B.endTok 3 = 1)
    (hpop2 : blockPops B 2 B.endProg = 48)
    (hndEnd : (B.need 0).getD (B.ops 0).length ⟨0, 0, 0, 0⟩ = B.endProg)
    (hnoAny2 : ([0, 1, 2, 3] : List CoreId).all (fun c =>
      (B.ops c).all fun | .push 2 _ true => false | _ => true) = true)
    (hlast : ch.getLast hne' =
      (B, mkTokVal (catF (pushSafeGcd (mkEcdh4Model (ecdh4WordsVal inp.1) (ecdh4WordsVal inp.2.1)
        (ecdh4WordsVal inp.2.2)).sg2)
        (pushStage10 (mkEcdh4Model (ecdh4WordsVal inp.1) (ecdh4WordsVal inp.2.1)
          (ecdh4WordsVal inp.2.2))))))
    (hst : ∀ c : CoreId, stripPureOps (tr c) = chainIoOps ch c)
    (hinv' : ChainFullInv ch tr p sh) :
    (sh.fifos.get 2).entries = ecdh4ExpectedOutWords inp ∧
    (ecdh4ExpectedOutWords inp).length = 8 ∧
    (sh.fifos.get 3).entries.length = 1 := by
  rcases hinv' with ⟨idx, hidx, tok', _, _, hremTok, hpreLe, hbi, _⟩
  have hchPos : 0 < ch.length := List.length_pos_iff.mpr hne'
  have hlastIdx : idx = ch.length - 1 := by
    by_cases heq : idx = ch.length - 1
    · exact heq
    · exfalso
      have hio0 : (ioProgOf tr p).get 0 = (chainIoOps ch 0).length := by
        change ioCountOf ((tr 0).take p.e0) = _
        have he0 : p.e0 = (tr 0).length := hp0
        rw [he0, List.take_length, ← stripPureOps_length, hst 0]
      have hleEnd : (ioProgOf tr p).get 0 ≤ chainPrefixLen ch idx 0 + (ch[idx].1.ops 0).length := by
        have h1 := hbi.1 0
        rw [vec4Sub_get, chainPrefixVec_get] at h1
        have h2 := (vec4Le_iff _ _).mp hpreLe 0
        rw [chainPrefixVec_get] at h2
        omega
      have hsplit := chainIoOps_split (chain := ch) (idx := ch.length - 1) (by omega) 0
      have hlastEq : ch[ch.length - 1]'(by omega) = ch.getLast hne' :=
        (List.getLast_eq_getElem hne').symm
      have hgePref : chainPrefixLen ch (idx + 1) 0 ≤ chainPrefixLen ch (ch.length - 1) 0 := by
        unfold chainPrefixLen
        have htake : ch.take (ch.length - 1) =
            ch.take (idx + 1) ++ (ch.take (ch.length - 1)).drop (idx + 1) := by
          have h1 := (List.take_append_drop (idx + 1) (ch.take (ch.length - 1))).symm
          rw [List.take_take] at h1
          rwa [Nat.min_eq_left (show idx + 1 ≤ ch.length - 1 by omega)] at h1
        rw [htake, List.map_append, List.sum_append]
        omega
      have hpos : 0 < ((ch[ch.length - 1]'(by omega)).1.ops 0).length := by
        rw [hlastEq, hlast]; exact hpos0
      rw [chainPrefixLen_succ hidx 0] at hgePref
      rw [hsplit] at hio0
      simp only [List.length_append, List.length_map, chainIoOps_length_eq_prefixLen] at hio0
      omega
  subst hlastIdx
  have hlastEq : ch[ch.length - 1]'(by omega) = ch.getLast hne' :=
    (List.getLast_eq_getElem hne').symm
  let q := vec4Sub (ioProgOf tr p) (chainPrefixVec ch (ch.length - 1))
  have hq0 : q.get 0 = ((ch[ch.length - 1]'(by omega)).1.ops 0).length := by
    have hio0 : (ioProgOf tr p).get 0 = (chainIoOps ch 0).length := by
      change ioCountOf ((tr 0).take p.e0) = _
      have he0 : p.e0 = (tr 0).length := hp0
      rw [he0, List.take_length, ← stripPureOps_length, hst 0]
    have hsplit := chainIoOps_split (chain := ch) (idx := ch.length - 1) (by omega) 0
    have hdropNil : ch.drop (ch.length - 1 + 1) = [] := List.drop_of_length_le (by omega)
    rw [hsplit, show chainIoOps (ch.drop (ch.length - 1 + 1)) 0 = [] by
      simp [hdropNil, chainIoOps]] at hio0
    simp only [List.append_nil, List.length_append, List.length_map,
      chainIoOps_length_eq_prefixLen] at hio0
    rw [vec4Sub_get, chainPrefixVec_get, hio0, Nat.add_sub_cancel_left]
  have hqEnd : q = (ch[ch.length - 1]'(by omega)).1.endProg := by
    have hmn := hbi.2.1 0
    rw [hq0, hlastEq, hlast, hndEnd] at hmn
    apply vec4_ext
    intro c
    have hle := hbi.1 c
    have hge := (vec4Le_iff _ _).mp hmn c
    rw [endProg_get] at hge ⊢
    rw [hlastEq, hlast] at hle ⊢
    exact Nat.le_antisymm hle hge
  have hbiEnd : BlockInv (ch[ch.length - 1]'(by omega)).1 tok'
      (ch[ch.length - 1]'(by omega)).1.endProg sh := hqEnd ▸ hbi
  have hend := blockInv_end_state (hlastEq ▸ hlast ▸ hchkLast) hbiEnd
  have hf3Len : (sh.fifos.get 3).entries.length = 1 := by
    rw [hend.1 3, List.length_map, List.length_range, hlastEq, hlast, hend3]
  have hf2Eq : (sh.fifos.get 2).entries =
      (List.range 8).map (fun i => (ch.getLast hne').2 2 (48 + i)) := by
    rw [hend.1 2, hlastEq, hlast, hend2, hpop2]
    apply List.map_congr_left
    intro i hi
    have hi8 : i < 8 := List.mem_range.mp hi
    have hpu : blockPushes B 2 B.endProg = 56 := by
      have h1 : blockPushes B 2 B.endProg - blockPops B 2 B.endProg = 8 := hend2
      rw [hpop2] at h1
      omega
    have hrem := hremTok 2 (48 + i)
      (by rw [hlastEq, hlast, hpop2]; omega)
      (by rw [hlastEq, hlast, hpu]; omega)
    rcases hrem with ⟨c, k, hk⟩ | heq
    · exfalso
      rw [hlastEq, hlast] at hk
      have hc : c ∈ ([0, 1, 2, 3] : List CoreId) := by
        rcases fin4_cases c with rfl | rfl | rfl | rfl <;> simp
      have hbad :=
        List.all_eq_true.mp (List.all_eq_true.mp hnoAny2 c hc) _ (List.mem_of_getElem? hk)
      cases hbad
    · rw [heq, hlastEq, hlast]
  have hModOut := (ecdh4Model_out_eq_expected hV).2.2
  have hMapEq : (List.range 8).map (fun i => (ch.getLast hne').2 2 (48 + i)) =
      w8OfNat (mkEcdh4Model (ecdh4WordsVal inp.1) (ecdh4WordsVal inp.2.1)
        (ecdh4WordsVal inp.2.2)).sharedOut := by
    rw [hlast]
    let M := mkEcdh4Model (ecdh4WordsVal inp.1) (ecdh4WordsVal inp.2.1) (ecdh4WordsVal inp.2.2)
    have hlen48 : (pushSafeGcd M.sg2 2 ++ w8OfNat M.sharedRaw).length = 48 := by
      have hlen38 : ((List.range 19).map fun b =>
          [(M.sg2.batches b).f0Out, (M.sg2.batches b).g0Out]).flatten.length = 38 := by
        have h2 : ∀ l : List Nat,
            (l.map fun b => [(M.sg2.batches b).f0Out, (M.sg2.batches b).g0Out]).flatten.length =
              2 * l.length := by
          intro l
          induction l with
          | nil => rfl
          | cons _ tl ih => simp [ih]; omega
        rw [h2, List.length_range]
      simp [pushSafeGcd, hlen38, w8_len]
    apply List.ext_getElem
    · simp [w8_len]
    · intro i h1 _
      have hi8 : i < 8 := by simpa using h1
      simp only [List.getElem_map, List.getElem_range]
      change ((pushSafeGcd M.sg2 2 ++ (w8OfNat M.sharedRaw ++ w8OfNat M.sharedOut)).getD
        (48 + i) 0#32) = (w8OfNat M.sharedOut)[i]'(by rw [w8_len]; exact hi8)
      rw [← List.append_assoc, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (by
          omega : (pushSafeGcd M.sg2 2 ++
            w8OfNat M.sharedRaw).length ≤ 48 + i),
        hlen48, Nat.add_sub_cancel_left,
        List.getElem?_eq_getElem (by rw [w8_len]; exact hi8), Option.getD_some]
  exact ⟨hf2Eq.trans (hMapEq.trans hModOut), ecdh4NatToWords32_length 8 _, hf3Len⟩

/-- Final output extraction at Core 0 halt (`p.get 0 = (tr 0).length`):
since Core 0's final `.halt` in `blkSafeGcd2Stage10` causally follows ALL 4 cores' ops
(`need 0 len0 == endProg`), `FIFO2` contains the exact 8 words `ecdh4ExpectedOutWords inp` and
`FIFO3` contains the 1-word cycle count! -/
theorem ecdh4Chain_done_out {inp : P256Ecdh4Input} {tr : CoreId → List CoreStepSpec}
    (hV : P256Ecdh4ValidInput inp)
    (hstrip : ∀ c : CoreId, stripPureOps (tr c) = chainIoOps (ecdh4Chain inp) c)
    {p : Vec4 Nat} {sh : BioSharedState}
    (hp0 : p.get 0 = (tr 0).length)
    (hinv : ChainFullInv (ecdh4Chain inp) tr p sh) :
    (sh.fifos.get 2).entries = ecdh4ExpectedOutWords inp ∧
    (ecdh4ExpectedOutWords inp).length = 8 ∧
    (sh.fifos.get 3).entries.length = 1 := by
  have hcf := checkFinalBlock_extract blkSafeGcd2Stage10 cert_sg2Stage10
  exact chain_done_out_gen blkSafeGcd2Stage10 (ecdh4Chain inp) (ecdh4Chain_ne_nil inp) hV hp0
    hcf.1 hcf.2.2.1 hcf.2.2.2.1 hcf.2.2.2.2.1 hcf.2.2.2.2.2.1 hcf.2.2.2.2.2.2.1 hcf.2.2.2.2.2.2.2
    (ecdh4Chain_getLast_eq inp) hstrip hinv

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio
