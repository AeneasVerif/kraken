/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_4Bio.Common
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_4Bio.FieldMath
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_4Bio.SafeGcdMath
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_4Bio.StepEngine

/-!
# Shared Core 0 / Core 1 Subroutines (`Ed25519_4Bio.SharedFifoAddSub`)

Zero-Kraken-TCB verified `CoreIoExec` specifications proven **once** for BOTH Core 0 and Core 1:
1. `fe_sub_ba_fifo` (`0x0014 -> ret`): FIFO-fused `out = remote - local` (`pfSub8`, in-place safe!).
2. `fe_add_fifo` (`0x0088 -> ret`): FIFO-fused `out = local + remote` (`pfAdd8`, in-place safe!).
3. `sg_update_de` (`0x0586` on C0, `0x0588` on C1): `b30`-centered single-pass SafeGCD `d`/`e`
   update (`sgUpdateDeBv`, in-place safe!).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_4Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
  (readWords readWords_length readWords_getElem imemAgreeOutside imemAgreeOutside_writeWord
   readWords_eq_of_agreeOutside getSReg setSReg bv32_add_carry_eq)

@[expose] public section

/-! ## 1. Shared Combinators & Trace Builders -/

/-- Helper: trace of pure-local PCs. -/
def purePcs (pcs : List (BitVec 32)) : List (BitVec 32 × BioIoOp) :=
  pcs.map (·, .pure)

/-- Monotonicity of `IoStepMatches` in the postcondition `M`. -/
theorem ioStepMatches_mono {cid : CoreId} {op : BioIoOp} {c : BioCoreState} {sh : BioSharedState}
    {M M' : BioCoreState → Imem → Prop} (h : IoStepMatches cid op c sh M)
    (himp : ∀ c' im', M c' im' → M' c' im') : IoStepMatches cid op c sh M' := by
  cases op <;> dsimp only [IoStepMatches] at h ⊢
  · intro env; obtain ⟨c', im', hs, hm⟩ := h env; exact ⟨c', im', hs, himp c' im' hm⟩
  · intro env; obtain ⟨c', hs, hm⟩ := h env; exact ⟨c', hs, himp c' _ hm⟩
  · refine ⟨h.1, fun hw env => ?_⟩
    obtain ⟨c', hs, hm⟩ := h.2 hw env; exact ⟨c', hs, himp c' _ hm⟩
  · refine ⟨h.1, fun hw env => ?_⟩
    obtain ⟨c', v, hs, hm⟩ := h.2 hw env; exact ⟨c', v, hs, himp c' _ hm⟩
  · refine ⟨h.1, fun rest hent env => ?_⟩
    obtain ⟨c', hs, hm⟩ := h.2 rest hent env; exact ⟨c', hs, himp c' _ hm⟩
  · intro env; obtain ⟨c', hs, hm⟩ := h env; exact ⟨c', hs, himp c' _ hm⟩
  · intro env; obtain ⟨c', hs, hm⟩ := h env; exact ⟨c', hs, himp c' _ hm⟩
  · refine ⟨h.1, fun hne env => ?_⟩
    obtain ⟨c', hs, hm⟩ := h.2 hne env; exact ⟨c', hs, himp c' _ hm⟩
  · intro env; exact ⟨(h env).1, himp _ _ (h env).2⟩

/-- Eliminate an existential witness on the precondition of `CoreIoExec`. -/
theorem coreIoExec_exists_left {α : Type} {cid : CoreId} {tr : List (BitVec 32 × BioIoOp)}
    {P : α → BioCoreState → Imem → Prop} {Q : BioCoreState → Imem → Prop}
    (h : ∀ a, CoreIoExec cid tr (P a) Q) :
    CoreIoExec cid tr (fun c im => ∃ a, P a c im) Q := by
  induction tr generalizing P with
  | nil =>
    exact .nil fun c im ⟨a, hpa⟩ => by
      cases h a with | nil hPQ => exact hPQ c im hpa
  | cons hd rest ih =>
    have hstep : ∀ a, ∃ M, (∀ c im sh, P a c im → sh.imems.get cid = im →
        c.pc = hd.1 ∧ c.trapped = false ∧ c.pendingWb = none ∧ coreImemLoaded cid im ∧
        c.pc.toNat < coreTextBytes cid ∧ NoQuantumAccess cid c sh ∧
        NoGpioAccess cid c sh ∧ IoStepMatches cid hd.2 c sh M) ∧
        CoreIoExec cid rest M Q := fun a => by
      cases h a with | step hs hrest => exact ⟨_, hs, hrest⟩
    let M : α → BioCoreState → Imem → Prop := fun a => Classical.choose (hstep a)
    have hMs : ∀ a, ∀ c im sh, P a c im → sh.imems.get cid = im →
        c.pc = hd.1 ∧ c.trapped = false ∧ c.pendingWb = none ∧ coreImemLoaded cid im ∧
        c.pc.toNat < coreTextBytes cid ∧ NoQuantumAccess cid c sh ∧
        NoGpioAccess cid c sh ∧ IoStepMatches cid hd.2 c sh (M a) :=
      fun a => (Classical.choose_spec (hstep a)).1
    have hMr : ∀ a, CoreIoExec cid rest (M a) Q :=
      fun a => (Classical.choose_spec (hstep a)).2
    exact .step (fun c im sh ⟨a, hpa⟩ him => by
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hMs a c im sh hpa him
      exact ⟨h1, h2, h3, h4, h5, h6, h7, ioStepMatches_mono h8 fun c' im' hm => ⟨a, hm⟩⟩) (ih hMr)

/-- Push/pop FIFO IDs for Core 0 (`push=1, pop=0`) and Core 1 (`push=0, pop=1`). -/
def c01Fifos (cid : CoreId) : FifoId × FifoId :=
  if cid = 0 then (1, 0) else (0, 1)

/-- Exact IO trace of one `SUB_BA_FIFO_STEP` starting at `pc`. -/
def subBaFifoStepTr (pc : Nat) (pushFid popFid : FifoId) (loc rem : BitVec 32) :
    List (BitVec 32 × BioIoOp) :=
  [(BitVec.ofNat 32 pc, .pure),
   (BitVec.ofNat 32 (pc + 2), .fifoPush pushFid loc),
   (BitVec.ofNat 32 (pc + 4), .fifoPop popFid rem),
   (BitVec.ofNat 32 (pc + 6), .pure),
   (BitVec.ofNat 32 (pc + 10), .pure),
   (BitVec.ofNat 32 (pc + 14), .pure),
   (BitVec.ofNat 32 (pc + 18), .pure),
   (BitVec.ofNat 32 (pc + 20), .pure),
   (BitVec.ofNat 32 (pc + 22), .pure)]

/-- Exact IO trace of `fe_sub_ba_fifo` (`0x0014 -> ret`) on Core 0 or Core 1. -/
def feSubBaFifoTr (pushFid popFid : FifoId) (loc rem : List (BitVec 32)) :
    List (BitVec 32 × BioIoOp) :=
  match loc, rem with
  | [a0, a1, a2, a3, a4, a5, a6, a7], [b0, b1, b2, b3, b4, b5, b6, b7] =>
    let tail := purePcs ([0x72, 0x74, 0x76, 0x78].map (BitVec.ofNat 32))
    [(0x14#32, .pure), (0x16#32, .fifoPush pushFid a7), (0x18#32, .fifoPop popFid b7)] ++
    purePcs ([0x1a, 0x1c, 0x20, 0x22, 0x24, 0x28, 0x2a, 0x2c, 0x30, 0x34, 0x38, 0x3a, 0x3c,
      0x40].map (BitVec.ofNat 32)) ++
    subBaFifoStepTr 0x5a pushFid popFid a0 b0 ++ tail ++
    subBaFifoStepTr 0x42 pushFid popFid a1 b1 ++
    subBaFifoStepTr 0x5a pushFid popFid a2 b2 ++ tail ++
    subBaFifoStepTr 0x42 pushFid popFid a3 b3 ++
    subBaFifoStepTr 0x5a pushFid popFid a4 b4 ++ tail ++
    subBaFifoStepTr 0x42 pushFid popFid a5 b5 ++
    subBaFifoStepTr 0x5a pushFid popFid a6 b6 ++ tail ++
    purePcs ([0x7a, 0x7c, 0x80, 0x82, 0x84].map (BitVec.ofNat 32))
  | _, _ => []

/-- Exact IO trace of one `ADD_FIFO_STEP_A` (`pc = 0xb4`). -/
def addFifoStepATr (pushFid popFid : FifoId) (loc rem : BitVec 32) :
    List (BitVec 32 × BioIoOp) :=
  [(0xb4#32, .pure), (0xb6#32, .fifoPush pushFid loc), (0xb8#32, .fifoPop popFid rem)] ++
  purePcs ([0xba, 0xbc, 0xc0, 0xc2, 0xc4, 0xc8].map (BitVec.ofNat 32))

/-- Exact IO trace of one `ADD_FIFO_STEP_B` (`pc = 0xca`). -/
def addFifoStepBTr (pushFid popFid : FifoId) (loc rem : BitVec 32) :
    List (BitVec 32 × BioIoOp) :=
  [(0xca#32, .pure), (0xcc#32, .fifoPush pushFid loc), (0xce#32, .fifoPop popFid rem)] ++
  purePcs ([0xd0, 0xd2, 0xd4, 0xd8, 0xdc, 0xde].map (BitVec.ofNat 32))

/-- Exact IO trace of `fe_add_fifo` (`0x0088 -> ret`) on Core 0 or Core 1. -/
def feAddFifoTr (pushFid popFid : FifoId) (loc rem : List (BitVec 32)) :
    List (BitVec 32 × BioIoOp) :=
  match loc, rem with
  | [a0, a1, a2, a3, a4, a5, a6, a7], [b0, b1, b2, b3, b4, b5, b6, b7] =>
    let tail := purePcs ([0xe0, 0xe2, 0xe4, 0xe6].map (BitVec.ofNat 32))
    [(0x88#32, .pure), (0x8a#32, .fifoPush pushFid a7), (0x8c#32, .fifoPop popFid b7)] ++
    purePcs ([0x8e, 0x90, 0x94, 0x98, 0x9c, 0x9e, 0xa0, 0xa4, 0xa8, 0xaa, 0xac, 0xae,
      0xb0].map (BitVec.ofNat 32)) ++
    addFifoStepBTr pushFid popFid a0 b0 ++ tail ++
    addFifoStepATr pushFid popFid a1 b1 ++
    addFifoStepBTr pushFid popFid a2 b2 ++ tail ++
    addFifoStepATr pushFid popFid a3 b3 ++
    addFifoStepBTr pushFid popFid a4 b4 ++ tail ++
    addFifoStepATr pushFid popFid a5 b5 ++
    addFifoStepBTr pushFid popFid a6 b6 ++ tail ++
    purePcs ([0xe8, 0xea, 0x80, 0x82, 0x84].map (BitVec.ofNat 32))
  | _, _ => []

/-- Base PC of `sg_update_de` (`0x0586` on Core 0, `0x0588` on Core 1). -/
def sgDeBase (cid : CoreId) : Nat := if cid = 0 then 0x0586 else 0x0588

/-- Exact pure-PC IO trace of `sg_update_de` (`base -> ret`) on Core 0 or Core 1. -/
def sgDeTr (base : Nat) : List (BitVec 32 × BioIoOp) :=
  let p1 := [4, 6, 8, 12, 16, 20, 24, 26, 28, 32, 34, 36, 40, 44, 46, 48, 50, 52, 54, 56, 58]
  let mid := [62, 64, 66, 70, 72, 74, 76, 80, 82, 84, 86, 88, 90, 92, 94, 98, 102, 104, 106]
  let p2 := [108, 110, 112, 116, 118, 120, 124, 126, 128, 130, 132, 134]
  purePcs (([0, 2] ++ (List.replicate 8 p1).flatten ++ mid ++
    (List.replicate 8 p2).flatten ++ [136]).map fun o => BitVec.ofNat 32 (base + o))

theorem feSubBaFifoTr_pcs (pushFid popFid : FifoId) (loc rem : List (BitVec 32))
    (hl : loc.length = 8) (hr : rem.length = 8) :
    (feSubBaFifoTr pushFid popFid loc rem).map Prod.fst =
      (feSubBaFifoTr pushFid popFid (List.replicate 8 0#32) (List.replicate 8 0#32)).map Prod.fst :=
        by
  rcases loc with _ | ⟨a0,
    _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try cases hl
  rcases rem with _ | ⟨b0,
    _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try cases hr
  simp only [feSubBaFifoTr, subBaFifoStepTr, purePcs, List.replicate, List.map_append,
    List.map_cons, List.map_nil]

theorem feAddFifoTr_pcs (pushFid popFid : FifoId) (loc rem : List (BitVec 32))
    (hl : loc.length = 8) (hr : rem.length = 8) :
    (feAddFifoTr pushFid popFid loc rem).map Prod.fst =
      (feAddFifoTr pushFid popFid (List.replicate 8 0#32) (List.replicate 8 0#32)).map Prod.fst :=
        by
  rcases loc with _ | ⟨a0,
    _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try cases hl
  rcases rem with _ | ⟨b0,
    _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try cases hr
  simp only [feAddFifoTr, addFifoStepATr, addFifoStepBTr, purePcs, List.replicate,
    List.map_append, List.map_cons, List.map_nil]

end

/-! ## 2. Pure BitVec & Memory Helpers -/

private theorem pfAddStepB_comm_eq (a b cin : BitVec 32) :
    pfAddStepB b a cin = pfAddStepA a b cin := by
  have h1 := bv32_add3_step a b cin
  have h2 := bv32_add3_step_comm b a cin
  unfold pfAddStepA pfAddStepB
  dsimp only at h1 h2 ⊢
  have hs : b + cin + a = a + b + cin := by ac_rfl
  rw [hs]
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [hs] at h2
  omega

private theorem pfAddStepA_eq_B (a b cin : BitVec 32) :
    pfAddStepA a b cin = pfAddStepB a b cin := by
  have h1 := bv32_add3_step a b cin
  have h2 := bv32_add3_step_comm a b cin
  unfold pfAddStepA pfAddStepB
  dsimp only at h1 h2 ⊢
  have hs : a + b + cin = a + cin + b := by ac_rfl
  rw [hs]
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [hs] at h1
  omega

private theorem pfAddStep_comm (a b cin : BitVec 32) :
    let a4 := b + cin
    let s1 : BitVec 32 := if a4.ult cin then 1#32 else 0#32
    let a3 := a + a4
    let t0 : BitVec 32 := if a3.ult a4 then 1#32 else 0#32
    (a3, t0 + s1) = pfAddStepA a b cin := by
  have h := pfAddStepB_comm_eq a b cin
  unfold pfAddStepB at h
  dsimp only at h ⊢
  have hs : a + (b + cin) = b + cin + a := BitVec.add_comm a (b + cin)
  have hu : (a + (b + cin)).ult (b + cin) = (b + cin + a).ult a := by
    have h1 := bv32_add_carry_eq a (b + cin)
    have h2 := bv32_add_carry_eq (b + cin) a
    rw [hs] at h1 ⊢
    cases hb1 : (b + cin + a).ult (b + cin) <;> cases hb2 : (b + cin + a).ult a <;>
      simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢ <;> omega
  rw [← h, hu]
  exact congrArg (·, _) hs

public theorem bv32_add_k_toNat (p : BitVec 32) (k : Nat) (h : p.toNat + k < 2 ^ 32) :
    (p + BitVec.ofNat 32 k).toNat = p.toNat + k := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

public theorem bv32_idx_add_k (p : BitVec 32) (k : Nat) (h : p.toNat + 4 * k < 0x1000)
    (hal : p.toNat % 4 = 0) :
    ((p + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10).toNat = p.toNat / 4 + k := by
  rw [BitVec.extractLsb'_toNat, bv32_add_k_toNat p (4 * k) (by omega), Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt (by omega)]
  have : (p.toNat + 4 * k) / 2 ^ 2 = p.toNat / 4 + k := by omega
  exact this

public theorem readWord_of_readWords {im : Imem} {p : BitVec 32} {xs : List (BitVec 32)} {n : Nat}
    (h : readWords im p n = xs) (hhi : p.toNat + 4 * n ≤ 0x1000) (_hal : p.toNat % 4 = 0)
    (k : Nat) (hk : k < n) :
    im.readWord ((p + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10) =
      xs[k]'(by rw [← h, readWords_length]; exact hk) := by
  have he := readWords_getElem im p n k hk hhi
  simp only [h] at he
  exact he.symm

public theorem writeWord_idx_ne {p q : BitVec 32} {i j : Nat}
    (hp : p.toNat + 4 * i < 0x1000) (halp : p.toNat % 4 = 0)
    (hq : q.toNat + 4 * j < 0x1000) (halq : q.toNat % 4 = 0)
    (hne : p.toNat / 4 + i ≠ q.toNat / 4 + j) :
    (p + BitVec.ofNat 32 (4 * i)).extractLsb' 2 10 ≠
      (q + BitVec.ofNat 32 (4 * j)).extractLsb' 2 10 := by
  intro heq
  have ht := congrArg BitVec.toNat heq
  rw [bv32_idx_add_k p i hp halp, bv32_idx_add_k q j hq halq] at ht
  exact hne ht

public theorem readWords_8_eq (im : Imem) (p : BitVec 32) (_hhi : p.toNat + 32 ≤ 0x1000)
    (_hal : p.toNat % 4 = 0) (v0 v1 v2 v3 v4 v5 v6 v7 : BitVec 32)
    (h0 : im.readWord ((p + 0#32).extractLsb' 2 10) = v0)
    (h1 : im.readWord ((p + 4#32).extractLsb' 2 10) = v1)
    (h2 : im.readWord ((p + 8#32).extractLsb' 2 10) = v2)
    (h3 : im.readWord ((p + 12#32).extractLsb' 2 10) = v3)
    (h4 : im.readWord ((p + 16#32).extractLsb' 2 10) = v4)
    (h5 : im.readWord ((p + 20#32).extractLsb' 2 10) = v5)
    (h6 : im.readWord ((p + 24#32).extractLsb' 2 10) = v6)
    (h7 : im.readWord ((p + 28#32).extractLsb' 2 10) = v7) :
    readWords im p 8 = [v0, v1, v2, v3, v4, v5, v6, v7] := by
  have hr : ∀ k : Nat, (p + BitVec.ofNat 32 k + 4#32) = p + BitVec.ofNat 32 (k + 4) := fun k => by
    rw [BitVec.add_assoc]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add]
  simp only [readWords]
  rw [show p = p + 0#32 from (BitVec.add_zero p).symm, h0]
  rw [hr 0, h1, hr 4, h2, hr 8, h3, hr 12, h4, hr 16, h5, hr 20, h6, hr 24, h7]

/-- Write 8 consecutive 32-bit words starting at `p`. -/
@[expose] public def writeWords8 (im0 : Imem) (p : BitVec 32)
  (v0 v1 v2 v3 v4 v5 v6 v7 : BitVec 32) : Imem :=
  let im1 := im0.writeWord ((p + 0#32).extractLsb' 2 10) v0
  let im2 := im1.writeWord ((p + 4#32).extractLsb' 2 10) v1
  let im3 := im2.writeWord ((p + 8#32).extractLsb' 2 10) v2
  let im4 := im3.writeWord ((p + 12#32).extractLsb' 2 10) v3
  let im5 := im4.writeWord ((p + 16#32).extractLsb' 2 10) v4
  let im6 := im5.writeWord ((p + 20#32).extractLsb' 2 10) v5
  let im7 := im6.writeWord ((p + 24#32).extractLsb' 2 10) v6
  im7.writeWord ((p + 28#32).extractLsb' 2 10) v7

public theorem readWords_write8 (im0 : Imem) (p : BitVec 32)
    (hhi : p.toNat + 32 ≤ 0x1000) (hal : p.toNat % 4 = 0)
    (v0 v1 v2 v3 v4 v5 v6 v7 : BitVec 32) :
    let im := writeWords8 im0 p v0 v1 v2 v3 v4 v5 v6 v7
    readWords im p 8 = [v0, v1, v2, v3, v4, v5, v6, v7] ∧
    imemAgreeOutside im0 im (p.toNat / 4) (p.toNat / 4 + 8) := by
  dsimp only [writeWords8]
  have hne : ∀ i j : Nat, i < 8 → j < 8 → i ≠ j →
      ((p + BitVec.ofNat 32 (4 * i)).extractLsb' 2 10 ==
        (p + BitVec.ofNat 32 (4 * j)).extractLsb' 2 10) = false := fun i j hi hj hij =>
    beq_false_of_ne (writeWord_idx_ne (by omega) hal (by omega) hal (by omega))
  have h01 := hne 0 1 (by omega) (by omega) (by omega)
  have h02 := hne 0 2 (by omega) (by omega) (by omega)
  have h03 := hne 0 3 (by omega) (by omega) (by omega)
  have h04 := hne 0 4 (by omega) (by omega) (by omega)
  have h05 := hne 0 5 (by omega) (by omega) (by omega)
  have h06 := hne 0 6 (by omega) (by omega) (by omega)
  have h07 := hne 0 7 (by omega) (by omega) (by omega)
  have h12 := hne 1 2 (by omega) (by omega) (by omega)
  have h13 := hne 1 3 (by omega) (by omega) (by omega)
  have h14 := hne 1 4 (by omega) (by omega) (by omega)
  have h15 := hne 1 5 (by omega) (by omega) (by omega)
  have h16 := hne 1 6 (by omega) (by omega) (by omega)
  have h17 := hne 1 7 (by omega) (by omega) (by omega)
  have h23 := hne 2 3 (by omega) (by omega) (by omega)
  have h24 := hne 2 4 (by omega) (by omega) (by omega)
  have h25 := hne 2 5 (by omega) (by omega) (by omega)
  have h26 := hne 2 6 (by omega) (by omega) (by omega)
  have h27 := hne 2 7 (by omega) (by omega) (by omega)
  have h34 := hne 3 4 (by omega) (by omega) (by omega)
  have h35 := hne 3 5 (by omega) (by omega) (by omega)
  have h36 := hne 3 6 (by omega) (by omega) (by omega)
  have h37 := hne 3 7 (by omega) (by omega) (by omega)
  have h45 := hne 4 5 (by omega) (by omega) (by omega)
  have h46 := hne 4 6 (by omega) (by omega) (by omega)
  have h47 := hne 4 7 (by omega) (by omega) (by omega)
  have h56 := hne 5 6 (by omega) (by omega) (by omega)
  have h57 := hne 5 7 (by omega) (by omega) (by omega)
  have h67 := hne 6 7 (by omega) (by omega) (by omega)
  constructor
  · apply readWords_8_eq _ p hhi hal
    · simp only [readWord_writeWord_ite, h07, h06, h05, h04, h03, h02, h01, beq_self_eq_true,
        Bool.false_eq_true, ↓reduceIte]
    · simp only [readWord_writeWord_ite, h17, h16, h15, h14, h13, h12, beq_self_eq_true,
        Bool.false_eq_true, ↓reduceIte]
    · simp only [readWord_writeWord_ite, h27, h26, h25, h24, h23, beq_self_eq_true,
        Bool.false_eq_true, ↓reduceIte]
    · simp only [readWord_writeWord_ite, h37, h36, h35, h34, beq_self_eq_true, Bool.false_eq_true,
        ↓reduceIte]
    · simp only [readWord_writeWord_ite, h47, h46, h45, beq_self_eq_true, Bool.false_eq_true,
        ↓reduceIte]
    · simp only [readWord_writeWord_ite, h57, h56, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
    · simp only [readWord_writeWord_ite, h67, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
    · simp only [readWord_writeWord_ite, beq_self_eq_true, ↓reduceIte]
  · intro idx hidx
    have hout : ∀ k < 8, idx ≠ (p + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10 := fun k hk heq => by
      have ht := congrArg BitVec.toNat heq
      rw [bv32_idx_add_k p k (by omega) hal] at ht
      omega
    simp only [readWord_writeWord_ite,
      beq_false_of_ne (hout 7 (by omega)), beq_false_of_ne (hout 6 (by omega)),
      beq_false_of_ne (hout 5 (by omega)), beq_false_of_ne (hout 4 (by omega)),
      beq_false_of_ne (hout 3 (by omega)), beq_false_of_ne (hout 2 (by omega)),
      beq_false_of_ne (hout 1 (by omega)), beq_false_of_ne (hout 0 (by omega)),
      Bool.false_eq_true, ↓reduceIte]

public theorem isCoreStackAddr_add {cid : CoreId} {p : BitVec 32} {k : Nat}
    (hlo : coreStackBase cid ≤ p.toNat) (hhi : p.toNat + k < 0x1000)
    (hal : p.toNat % 4 = 0) (hk : k % 4 = 0) :
    isCoreStackAddr cid (p + BitVec.ofNat 32 k) := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [bv32_add_k_toNat p k (by omega)] <;> omega

public theorem isLocalWordAddr_add {p : BitVec 32} {k : Nat}
    (hhi : p.toNat + k < 0x1000) (hal : p.toNat % 4 = 0) (hk : k % 4 = 0) :
    isLocalWordAddr (p + BitVec.ofNat 32 k) := by
  refine ⟨?_, ?_⟩ <;> rw [bv32_add_k_toNat p k (by omega)] <;> omega

private theorem bv32_add_sub_cancel_4 (p : BitVec 32) (k : Nat) :
    p + 0xfffffffc#32 + BitVec.ofNat 32 (k + 4) = p + BitVec.ofNat 32 k := by
  rw [BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem bv32_sub28_add28 (p : BitVec 32) :
    p + 0xfffffffc#32 + 8#32 + 8#32 + 8#32 + 8#32 + 0xffffffe4#32 = p := by
  rw [BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc]
  have h0 : (0xfffffffc#32 : BitVec 32) + (8#32 + (8#32 + (8#32 + (8#32 + 0xffffffe4#32)))) =
    0#32 := by
    decide
  rw [h0, BitVec.add_zero]

public theorem bv32_ofNat_sub1 (k : Nat) (hk : 1 ≤ k) (hlt : k < 2 ^ 32) :
    BitVec.ofNat 32 k + 0xffffffff#32 = BitVec.ofNat 32 (k - 1) := by
  have h1 : (0xffffffff#32 : BitVec 32) = -1#32 := by decide
  rw [h1, ← BitVec.sub_eq_add_neg]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

public theorem imemAgreeOutside_mono {im0 im1 : Imem} {lo hi lo' hi' : Nat}
    (h : imemAgreeOutside im0 im1 lo hi) (hlo : lo' ≤ lo) (hhi : hi ≤ hi') :
    imemAgreeOutside im0 im1 lo' hi' :=
  fun idx hidx => h idx (by omega)

private theorem imemAgreeOutside_write8 {im0 im1 : Imem} {p : BitVec 32}
    (_hhi : p.toNat + 32 ≤ 0x1000) (_hal : p.toNat % 4 = 0)
    (h : ∀ idx : BitVec 10, idx.toNat < p.toNat / 4 ∨ p.toNat / 4 + 8 ≤ idx.toNat →
      im1.readWord idx = im0.readWord idx) :
    imemAgreeOutside im0 im1 (p.toNat / 4) (p.toNat / 4 + 8) := h

/-! ## 3. Shared `fe_sub_ba_fifo` (`0x0014 -> ret`, Core 0 & Core 1) -/

private noncomputable def feSubFifoInit1Ops (pushFid popFid : FifoId) : List
    (Nat × MiniOp4 × Nat) :=
  [(0x14, .lw .x14 .x11 28, 2), (0x16, .fifoPush pushFid .x14, 2),
   (0x18, .fifoPop .x13 popFid, 2), (0x1a, .imm .addi .x9 .x0 19, 2),
   (0x1c, .bin .sltu .x8 .x13 .x14, 4), (0x20, .bin .sub .x13 .x13 .x14, 2),
   (0x22, .imm .slli .x8 .x8 1, 2), (0x24, .imm .srli .x14 .x13 31, 4)]

private noncomputable def feSubFifoInit2Ops : List (Nat × MiniOp4 × Nat) :=
  [(0x28, .bin .sub .x8 .x8 .x14, 2), (0x2a, .imm .addi .x8 .x8 1, 2),
   (0x2c, .bin .mul .x8 .x8 .x9, 4), (0x30, .imm .lui .x5 .x0 524288, 4),
   (0x34, .bin .or .x5 .x5 .x13, 4), (0x38, .imm .addi .x10 .x10 (-4), 2),
   (0x3a, .imm .addi .x11 .x11 (-4), 2), (0x3c, .imm .addi .x15 .x0 4, 4)]

private noncomputable def feSubFifoStepOps (pc : Nat) (ofs : Int64) (pushFid popFid : FifoId) :
    List (Nat × MiniOp4 × Nat) :=
  [(pc, .lw .x14 .x11 ofs, 2), (pc + 2, .fifoPush pushFid .x14, 2),
   (pc + 4, .fifoPop .x13 popFid, 2), (pc + 6, .bin .sltu .x9 .x13 .x8, 4),
   (pc + 10, .bin .sub .x13 .x13 .x8, 4), (pc + 14, .bin .sltu .x8 .x13 .x14, 4),
   (pc + 18, .bin .sub .x13 .x13 .x14, 2), (pc + 20, .sw .x13 .x10 ofs, 2),
   (pc + 22, .bin .add .x8 .x8 .x9, 2)]

private noncomputable def feSubFifoTailOps : List (Nat × MiniOp4 × Nat) :=
  [(0x72, .imm .addi .x10 .x10 8, 2), (0x74, .imm .addi .x11 .x11 8, 2),
   (0x76, .imm .addi .x15 .x15 (-1), 2)]

private noncomputable def feSubFifoEndOps : List (Nat × MiniOp4 × Nat) :=
  [(0x7a, .bin .add .x15 .x0 .x5, 2), (0x7c, .bin .sub .x15 .x15 .x8, 4),
   (0x80, .sw .x15 .x10 0, 2), (0x82, .imm .addi .x10 .x10 (-28), 2)]

private theorem feSubFifo_dec (cid : CoreId) (hcid : cid = 0 ∨ cid = 1) :
    let (pushFid, popFid) := c01Fifos cid
    decodeSLBlock4 cid 0x14 8 = some (feSubFifoInit1Ops pushFid popFid) ∧
    decodeSLBlock4 cid 0x28 8 = some feSubFifoInit2Ops ∧
    checkJal4At cid 0x40 .x0 26 2 = true ∧
    decodeSLBlock4 cid 0x42 9 = some (feSubFifoStepOps 0x42 0 pushFid popFid) ∧
    decodeSLBlock4 cid 0x5a 9 = some (feSubFifoStepOps 0x5a 4 pushFid popFid) ∧
    decodeSLBlock4 cid 0x72 3 = some feSubFifoTailOps ∧
    checkBranch4At cid 0x78 1 .x15 .x0 (-54) 2 = true ∧
    decodeSLBlock4 cid 0x7a 4 = some feSubFifoEndOps ∧
    checkJalr4At cid 0x84 .x1 = true := by
  rcases hcid with rfl | rfl <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem feSubFifoStep_exec (cid : CoreId) (hcid : cid = 0 ∨ cid = 1)
    (pc : Nat) (ofs : Int64) (hpcOk : (pc = 0x42 ∧ ofs = 0) ∨ (pc = 0x5a ∧ ofs = 4))
    (c0 : BioCoreState) (im0 : Imem) (remVal : BitVec 32)
    (hload : coreImemLoaded cid im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = BitVec.ofNat 32 pc)
    (hIn : isLocalWordAddr (c0.regs.X11 + ofs.toBitVec.setWidth 32))
    (hOut : isCoreStackAddr cid (c0.regs.X10 + ofs.toBitVec.setWidth 32)) :
    let (pushFid, popFid) := c01Fifos cid
    let locVal := im0.readWord ((c0.regs.X11 + ofs.toBitVec.setWidth 32).extractLsb' 2 10)
    let st := pfSubStep remVal locVal c0.regs.X8
    ∃ (c1 : BioCoreState) (im1 : Imem),
      CoreIoExec cid (subBaFifoStepTr pc pushFid popFid locVal remVal)
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im1) ∧
      im1 = im0.writeWord ((c0.regs.X10 + ofs.toBitVec.setWidth 32).extractLsb' 2 10) st.1 ∧
      coreImemLoaded cid im1 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      c1.pc = BitVec.ofNat 32 (pc + 24) ∧
      c1.regs.X1 = c0.regs.X1 ∧ c1.regs.X2 = c0.regs.X2 ∧ c1.regs.X5 = c0.regs.X5 ∧
      c1.regs.X8 = st.2 ∧ c1.regs.X10 = c0.regs.X10 ∧ c1.regs.X11 = c0.regs.X11 ∧
      c1.regs.X15 = c0.regs.X15 ∧ c1.gpioMask = c0.gpioMask ∧ c1.eventMask = c0.eventMask := by
  rcases c0 with ⟨pc', ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  dsimp only at hnt hnp hpc hIn hOut ⊢
  subst tr; subst pw; subst pc'
  have hdec := feSubFifo_dec cid hcid
  rcases hpcOk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hB := coreIoExec_of_slBlock4 cid 9 0x42
      (feSubFifoStepOps 0x42 0 (c01Fifos cid).1 (c01Fifos cid).2)
      ⟨0x42#32, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
       gm, em, false, none⟩ im0 [remVal] hdec.2.2.2.1 hload rfl rfl rfl (by
        dsimp only [SLBlock4Pre, feSubFifoStepOps, Mini4Pre, execMini4, getSReg, setSReg,
          BioRegs.get, BioRegs.set]
        exact ⟨hIn, trivial, List.cons_ne_nil _ _, trivial, trivial, trivial, trivial, hOut,
          trivial, trivial⟩)
    dsimp only [evalSLBlock4, feSubFifoStepOps, execMini4, evalBinOp4, getSReg, setSReg,
      BioRegs.get, BioRegs.set, List.headD_cons, List.tail_cons] at hB
    rcases hB with ⟨hex, hld, _, _, _⟩
    exact ⟨_, _, hex, rfl, hld, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · have hB := coreIoExec_of_slBlock4 cid 9 0x5a
      (feSubFifoStepOps 0x5a 4 (c01Fifos cid).1 (c01Fifos cid).2)
      ⟨0x5a#32, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
       gm, em, false, none⟩ im0 [remVal] hdec.2.2.2.2.1 hload rfl rfl rfl (by
        dsimp only [SLBlock4Pre, feSubFifoStepOps, Mini4Pre, execMini4, getSReg, setSReg,
          BioRegs.get, BioRegs.set]
        exact ⟨hIn, trivial, List.cons_ne_nil _ _, trivial, trivial, trivial, trivial, hOut,
          trivial, trivial⟩)
    dsimp only [evalSLBlock4, feSubFifoStepOps, execMini4, evalBinOp4, getSReg, setSReg,
      BioRegs.get, BioRegs.set, List.headD_cons, List.tail_cons] at hB
    rcases hB with ⟨hex, hld, _, _, _⟩
    exact ⟨_, _, hex, rfl, hld, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

public section

/-- **Shared `fe_sub_ba_fifo` (`0x0014 -> ret`, Core 0 & Core 1):**
Computes `out = pfSub8 remote local` (in-place safe when `outPtr = inPtr` OR disjoint!),
streaming `local[7], local[0..6]` to `pushFid` and popping `remote[7], remote[0..6]` from `popFid`.
Preserves `a0 (X10)`, `sp (X2)`, `ra (X1)`, `x26`, `x27`, and all IMEM outside `outPtr[0..7]`. -/
theorem fe_sub_ba_fifo_exec (cid : CoreId) (hcid : cid = 0 ∨ cid = 1)
    (c0 : BioCoreState) (im0 : Imem) (loc rem : List (BitVec 32))
    (hload : coreImemLoaded cid im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x14#32)
    (hInLo : c0.regs.X11.toNat + 32 ≤ 0x1000) (hInAl : c0.regs.X11.toNat % 4 = 0)
    (hOutLo : coreStackBase cid ≤ c0.regs.X10.toNat) (hOutHi : c0.regs.X10.toNat + 32 ≤ 0x1000)
    (hOutAl : c0.regs.X10.toNat % 4 = 0)
    (hAlias : c0.regs.X10 = c0.regs.X11 ∨
      c0.regs.X10.toNat + 32 ≤ c0.regs.X11.toNat ∨ c0.regs.X11.toNat + 32 ≤ c0.regs.X10.toNat)
    (hLoc : readWords im0 c0.regs.X11 8 = loc) (hRemLen : rem.length = 8) :
    let (pushFid, popFid) := c01Fifos cid
    ∃ (c1 : BioCoreState) (im1 : Imem),
      CoreIoExec cid (feSubBaFifoTr pushFid popFid loc rem)
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im1) ∧
      readWords im1 c0.regs.X10 8 = pfSub8 rem loc ∧
      imemAgreeOutside im0 im1 (c0.regs.X10.toNat / 4) (c0.regs.X10.toNat / 4 + 8) ∧
      coreImemLoaded cid im1 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      c1.pc = c0.regs.X1 &&& ~~~1#32 ∧ c1.regs.X1 = c0.regs.X1 ∧ c1.regs.X2 = c0.regs.X2 ∧
      c1.regs.X10 = c0.regs.X10 ∧ c1.gpioMask = c0.gpioMask ∧ c1.eventMask = c0.eventMask := by
  have hLocLen : loc.length = 8 := by rw [← hLoc, readWords_length]
  rcases loc with _ | ⟨a0,
    _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try cases hLocLen
  rcases rem with _ | ⟨b0,
    _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try cases hRemLen
  have hdec := feSubFifo_dec cid hcid
  rcases c0 with ⟨pc', ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  dsimp only at hnt hnp hpc hInLo hInAl hOutLo hOutHi hOutAl hAlias hLoc ⊢
  subst tr; subst pw; subst pc'
  let pF := (c01Fifos cid).1
  let gF := (c01Fifos cid).2
  have hrIn : ∀ k (hk : k < 8), im0.readWord ((x11 + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10) =
      [a0, a1, a2, a3, a4, a5, a6, a7][k]'(by simp; omega) :=
    fun k hk => readWord_of_readWords hLoc hInLo hInAl k hk
  have h28 : (28 : Int64).toBitVec.setWidth 32 = 28#32 := by decide
  have hm4 : (-4 : Int64).toBitVec.setWidth 32 = 0xfffffffc#32 := by decide
  have h0_64 : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
  have h4_64 : (4 : Int64).toBitVec.setWidth 32 = 4#32 := by decide
  have h8_64 : (8 : Int64).toBitVec.setWidth 32 = 8#32 := by decide
  have hm1_64 : (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 := by decide
  have hm28_64 : (-28 : Int64).toBitVec.setWidth 32 = 0xffffffe4#32 := by decide
  -- 1. Init blocks (0x14..0x24, 0x28..0x3c) + j 0x5a (0x40)
  let c0' : BioCoreState :=
    ⟨0x14#32, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
     gm, em, false, none⟩
  have hInit1 := coreIoExec_of_slBlock4 cid 8 0x14 (feSubFifoInit1Ops pF gF) c0' im0 [b7]
    hdec.1 hload rfl rfl rfl (by
      dsimp only [SLBlock4Pre, feSubFifoInit1Ops, Mini4Pre, execMini4, getSReg, BioRegs.get, c0']
      rw [h28]
      exact ⟨isLocalWordAddr_add (by omega) hInAl (by decide), trivial, List.cons_ne_nil _ _,
        trivial, trivial, trivial, trivial, trivial, trivial⟩)
  dsimp only [evalSLBlock4, feSubFifoInit1Ops, execMini4, evalBinOp4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set, List.headD_cons, List.tail_cons, c0'] at hInit1
  rcases hInit1 with ⟨hexInit1, hldInit1, _, _, _⟩
  have ha7 : im0.readWord ((x11 + 28#32).extractLsb' 2 10) = a7 := hrIn 7 (by omega)
  simp only [h28, ha7, show (19 : Int64).toBitVec.setWidth 32 = 19#32 from by decide,
    show (1 : Int64).toBitVec.toNat = 1 from rfl,
    show (31 : Int64).toBitVec.toNat = 31 from rfl, BitVec.zero_add,
    show (0x14#32 : BitVec 32) + 2#32 + 2#32 + 2#32 + 2#32 + 4#32 + 2#32 + 2#32 + 4#32 = 0x28#32
      from by decide] at hexInit1
  let cI1 : BioCoreState :=
    ⟨0x28#32, ⟨x1, x2, x3, x4, x5, x6, x7,
      (if b7.ult a7 then 1#32 else 0#32) <<< 1, 19#32, x10, x11, x12,
      b7 - a7, (b7 - a7).ushiftRight 31, x15⟩, gm, em, false, none⟩
  have hInit2 := coreIoExec_of_slBlock4 cid 8 0x28 feSubFifoInit2Ops cI1 im0 []
    hdec.2.1 hldInit1 rfl rfl rfl (by
      dsimp only [SLBlock4Pre, feSubFifoInit2Ops, Mini4Pre, execMini4]; trivial)
  dsimp only [evalSLBlock4, feSubFifoInit2Ops, execMini4, evalBinOp4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set, cI1] at hInit2
  rcases hInit2 with ⟨hexInit2, hldInit, _, _, _⟩
  simp only [hm4, show (1 : Int64).toBitVec.setWidth 32 = 1#32 from by decide,
    show (524288 : Int64).toBitVec.setWidth 32 <<< 12 = 0x80000000#32 from by decide,
    show (4 : Int64).toBitVec.setWidth 32 = 4#32 from by decide, BitVec.zero_add,
    show (0x28#32 : BitVec 32) + 2#32 + 2#32 + 4#32 + 4#32 + 4#32 + 2#32 + 2#32 + 4#32 = 0x40#32
      from by decide] at hexInit2
  have hexInit := hexInit1.trans hexInit2
  let bor0 := ((if b7.ult a7 then 1#32 else 0#32) <<< 1 - (b7 - a7).ushiftRight 31 + 1#32) * 19#32
  let hi7 := 0x80000000#32 ||| (b7 - a7)
  let cI2 : BioCoreState :=
    ⟨0x40#32, ⟨x1, x2, x3, x4, hi7, x6, x7, bor0, 19#32, x10 + 0xfffffffc#32,
      x11 + 0xfffffffc#32, x12, b7 - a7, (b7 - a7).ushiftRight 31, 4#32⟩, gm, em, false, none⟩
  have hJ := coreIoExec_jal4_tgt cid 0x40 .x0 26 2 0x42#32 0x5a#32 cI2 im0 hdec.2.2.1
    (by decide) (by decide) hldInit rfl rfl rfl
  dsimp only [setSReg] at hJ
  -- Helper for reading `a_j` after writes to `x10 + 4*0 .. x10 + 4*(j-1)`
  have hNoClob : ∀ (i j : Nat), i < j → j < 8 →
      (x10 + BitVec.ofNat 32 (4 * i)).extractLsb' 2 10 ≠
        (x11 + BitVec.ofNat 32 (4 * j)).extractLsb' 2 10 := by
    intro i j hij hj
    apply writeWord_idx_ne (by omega) hOutAl (by omega) hInAl
    rcases hAlias with rfl | hlt | hgt <;> omega
  have hTail : ∀ (cT : BioCoreState) (imT : Imem) (cnt : Nat) (h1 : 1 ≤ cnt) (h4 : cnt ≤ 4),
      coreImemLoaded cid imT → cT.trapped = false → cT.pendingWb = none →
      cT.pc = 0x72#32 → cT.regs.X15 = BitVec.ofNat 32 cnt →
      ∃ cT',
        CoreIoExec cid (purePcs ([0x72, 0x74, 0x76, 0x78].map (BitVec.ofNat 32)))
          (fun c im => c = cT ∧ im = imT) (fun c im => c = cT' ∧ im = imT) ∧
        cT'.trapped = false ∧ cT'.pendingWb = none ∧
        cT'.pc = (if cnt - 1 ≠ 0 then 0x42#32 else 0x7a#32) ∧
        cT'.regs.X1 = cT.regs.X1 ∧ cT'.regs.X2 = cT.regs.X2 ∧ cT'.regs.X5 = cT.regs.X5 ∧
        cT'.regs.X8 = cT.regs.X8 ∧ cT'.regs.X10 = cT.regs.X10 + 8#32 ∧
        cT'.regs.X11 = cT.regs.X11 + 8#32 ∧ cT'.regs.X15 = BitVec.ofNat 32 (cnt - 1) ∧
        cT'.gpioMask = cT.gpioMask ∧ cT'.eventMask = cT.eventMask := by
    intro cT imT cnt h1 h4 hldT hntT hnpT hpcT hcnt
    have hT := coreIoExec_of_slBlock4 cid 3 0x72 feSubFifoTailOps cT imT [] hdec.2.2.2.2.2.1
      hldT hntT hnpT hpcT (by
        dsimp only [SLBlock4Pre, feSubFifoTailOps, Mini4Pre, execMini4]; trivial)
    dsimp only [evalSLBlock4, feSubFifoTailOps, execMini4, evalImmOp4, getSReg, setSReg,
      BioRegs.get, BioRegs.set] at hT
    rcases hT with ⟨hexT, hldT', _, hntT', hnpT'⟩
    have hpc78 : cT.pc + 2#32 + 2#32 + 2#32 = 0x78#32 := by rw [hpcT]; decide
    have hcnt' : cT.regs.X15 + (-1 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 (cnt - 1) := by
      rw [hcnt, hm1_64]
      exact bv32_ofNat_sub1 cnt h1 (by omega)
    let cT1 : BioCoreState :=
      { cT with
        pc := 0x78#32
        regs := { cT.regs with
          X10 := cT.regs.X10 + 8#32
          X11 := cT.regs.X11 + 8#32
          X15 := BitVec.ofNat 32 (cnt - 1) } }
    have hexT' : CoreIoExec cid (purePcs ([0x72, 0x74, 0x76].map (BitVec.ofNat 32)))
        (fun c im => c = cT ∧ im = imT) (fun c im => c = cT1 ∧ im = imT) := by
      simp only [hpc78, hcnt', h8_64] at hexT
      exact hexT
    have hBr := coreIoExec_branch4_tgt cid 0x78 1 .x15 .x0 (-54) 2 0x42#32 0x7a#32
      cT1 imT hdec.2.2.2.2.2.2.1 (by decide) (by decide) hldT' hntT hnpT rfl
    have hcond : (BitVec.ofNat 32 (cnt - 1) != 0#32) = decide (cnt - 1 ≠ 0) := by
      have hcc : cnt = 1 ∨ cnt = 2 ∨ cnt = 3 ∨ cnt = 4 := by omega
      rcases hcc with rfl | rfl | rfl | rfl <;> decide
    have hpcT' : (if (getSReg cT1 .x15 != getSReg cT1 .x0) = true then 0x42#32 else 0x7a#32) =
        (if cnt - 1 ≠ 0 then 0x42#32 else 0x7a#32) := by
      dsimp only [getSReg, BioRegs.get, cT1]
      simp only [hcond]
      by_cases hz : cnt - 1 ≠ 0 <;> simp [hz]
    exact ⟨{ cT1 with pc := (if (getSReg cT1 .x15 != getSReg cT1 .x0) = true
        then 0x42#32 else 0x7a#32) },
      by simpa only [purePcs, List.append_assoc, List.cons_append, List.nil_append, List.map_cons,
        List.map_nil] using hexT'.trans hBr,
      hntT, hnpT, hpcT', rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  -- Step 0 (limb 0, offset 4 at pc=0x5a)
  have hS0 := feSubFifoStep_exec cid hcid 0x5a 4 (.inr ⟨rfl, rfl⟩) { cI2 with pc := 0x5a#32 }
    im0 b0 hldInit rfl rfl rfl
    (by
      dsimp only [cI2]; rw [h4_64, bv32_add_sub_cancel_4 x11 0]; exact isLocalWordAddr_add (by
        omega) hInAl (by decide))
    (by
      dsimp only [cI2]; rw [h4_64, bv32_add_sub_cancel_4 x10 0]; exact isCoreStackAddr_add hOutLo
        (by omega) hOutAl (by decide))
  rcases hS0 with ⟨cS0, im1, hexS0, him1, hld1, hnt1, hnp1, hpc1, h1x1, h1x2, h1x5, h1x8, h1x10,
    h1x11, h1x15, h1gm, h1em⟩
  have hr0 : im0.readWord ((x11 + 0xfffffffc#32 +
    (4 : Int64).toBitVec.setWidth 32).extractLsb' 2 10) = a0 := by
    rw [h4_64, bv32_add_sub_cancel_4 x11 0]; exact hrIn 0 (by omega)
  rw [hr0] at hexS0 him1 h1x8
  rw [h4_64, bv32_add_sub_cancel_4 x10 0] at him1
  rcases hst0 : pfSubStep b0 a0 bor0 with ⟨r0, bor1⟩
  rw [hst0] at him1 h1x8
  have ⟨cT0, hexT0, hntT0, hnpT0, hpcT0, ht0x1, ht0x2, ht0x5, ht0x8, ht0x10, ht0x11, ht0x15, ht0gm,
    ht0em⟩ :=
    hTail cS0 im1 4 (by omega) (by omega) hld1 hnt1 hnp1 hpc1 h1x15
  -- Step 1 (limb 1, offset 0 at pc=0x42) & Step 2 (limb 2, offset 4 at pc=0x5a)
  have h10_1 : cT0.regs.X10 + (0 : Int64).toBitVec.setWidth 32 = x10 + 4#32 := by
    rw [ht0x10, h1x10, h0_64, BitVec.add_zero]; dsimp only [cI2]; exact bv32_add_sub_cancel_4 x10 4
  have h11_1 : cT0.regs.X11 + (0 : Int64).toBitVec.setWidth 32 = x11 + 4#32 := by
    rw [ht0x11, h1x11, h0_64, BitVec.add_zero]; dsimp only [cI2]; exact bv32_add_sub_cancel_4 x11 4
  have h10_2 : cT0.regs.X10 + (4 : Int64).toBitVec.setWidth 32 = x10 + 8#32 := by
    rw [ht0x10, h1x10, h4_64]; dsimp only [cI2]; rw [BitVec.add_assoc, BitVec.add_assoc]; congr 1
  have h11_2 : cT0.regs.X11 + (4 : Int64).toBitVec.setWidth 32 = x11 + 8#32 := by
    rw [ht0x11, h1x11, h4_64]; dsimp only [cI2]; rw [BitVec.add_assoc, BitVec.add_assoc]; congr 1
  have hS1 := feSubFifoStep_exec cid hcid 0x42 0 (.inl ⟨rfl, rfl⟩) cT0 im1 b1 hld1 hntT0 hnpT0
    (by simpa using hpcT0) (h11_1 ▸ isLocalWordAddr_add (by omega) hInAl (by decide))
    (h10_1 ▸ isCoreStackAddr_add hOutLo (by omega) hOutAl (by decide))
  rcases hS1 with ⟨cS1, im2, hexS1, him2, hld2, hnt2, hnp2, hpc2, h2x1, h2x2, h2x5, h2x8, h2x10,
    h2x11, h2x15, h2gm, h2em⟩
  have hr1 : im1.readWord ((cT0.regs.X11 + (0 : Int64).toBitVec.setWidth 32).extractLsb' 2 10) =
    a1 := by
    rw [h11_1, him1, readWord_writeWord_ite,
      beq_false_of_ne (hNoClob 0 1 (by omega) (by omega)).symm]
    exact hrIn 1 (by omega)
  rw [hr1] at hexS1 him2 h2x8
  rw [ht0x8, h1x8] at him2 h2x8
  rw [h10_1] at him2
  rcases hst1 : pfSubStep b1 a1 bor1 with ⟨r1, bor2⟩
  rw [hst1] at him2 h2x8
  have hS2 := feSubFifoStep_exec cid hcid 0x5a 4 (.inr ⟨rfl, rfl⟩) cS1 im2 b2 hld2 hnt2 hnp2 hpc2
    (by rw [h2x11, h11_2]; exact isLocalWordAddr_add (by omega) hInAl (by decide))
    (by rw [h2x10, h10_2]; exact isCoreStackAddr_add hOutLo (by omega) hOutAl (by decide))
  rcases hS2 with ⟨cS2, im3, hexS2, him3, hld3, hnt3, hnp3, hpc3, h3x1, h3x2, h3x5, h3x8, h3x10,
    h3x11, h3x15, h3gm, h3em⟩
  have hr2 : im2.readWord ((cS1.regs.X11 + (4 : Int64).toBitVec.setWidth 32).extractLsb' 2 10) =
    a2 := by
    rw [h2x11, h11_2, him2, him1, readWord_writeWord_ite,
      beq_false_of_ne (hNoClob 1 2 (by omega) (by omega)).symm,
      readWord_writeWord_ite, beq_false_of_ne (hNoClob 0 2 (by omega) (by omega)).symm]
    exact hrIn 2 (by omega)
  rw [hr2] at hexS2 him3 h3x8
  rw [h2x8] at him3 h3x8
  rw [h2x10, h10_2] at him3
  rcases hst2 : pfSubStep b2 a2 bor2 with ⟨r2, bor3⟩
  rw [hst2] at him3 h3x8
  have ⟨cT1, hexT1, hntT1, hnpT1, hpcT1, ht1x1, ht1x2, ht1x5, ht1x8, ht1x10, ht1x11, ht1x15, ht1gm,
    ht1em⟩ :=
    hTail cS2 im3 3 (by omega) (by omega) hld3 hnt3 hnp3 hpc3 (h3x15.trans (h2x15.trans ht0x15))
  -- Step 3 (limb 3, offset 0) & Step 4 (limb 4, offset 4)
  have h10_3 : cT1.regs.X10 + (0 : Int64).toBitVec.setWidth 32 = x10 + 12#32 := by
    rw [ht1x10, h3x10, h2x10, ht0x10, h1x10, h0_64, BitVec.add_zero, BitVec.add_assoc,
      BitVec.add_assoc]; congr 1
  have h11_3 : cT1.regs.X11 + (0 : Int64).toBitVec.setWidth 32 = x11 + 12#32 := by
    rw [ht1x11, h3x11, h2x11, ht0x11, h1x11, h0_64, BitVec.add_zero, BitVec.add_assoc,
      BitVec.add_assoc]; congr 1
  have h10_4 : cT1.regs.X10 + (4 : Int64).toBitVec.setWidth 32 = x10 + 16#32 := by
    rw [ht1x10, h3x10, h2x10, ht0x10, h1x10, h4_64, BitVec.add_assoc, BitVec.add_assoc,
      BitVec.add_assoc]; congr 1
  have h11_4 : cT1.regs.X11 + (4 : Int64).toBitVec.setWidth 32 = x11 + 16#32 := by
    rw [ht1x11, h3x11, h2x11, ht0x11, h1x11, h4_64, BitVec.add_assoc, BitVec.add_assoc,
      BitVec.add_assoc]; congr 1
  have hS3 := feSubFifoStep_exec cid hcid 0x42 0 (.inl ⟨rfl, rfl⟩) cT1 im3 b3 hld3 hntT1 hnpT1
    (by simpa using hpcT1) (h11_3 ▸ isLocalWordAddr_add (by omega) hInAl (by decide))
    (h10_3 ▸ isCoreStackAddr_add hOutLo (by omega) hOutAl (by decide))
  rcases hS3 with ⟨cS3, im4, hexS3, him4, hld4, hnt4, hnp4, hpc4, h4x1, h4x2, h4x5, h4x8, h4x10,
    h4x11, h4x15, h4gm, h4em⟩
  have hr3 : im3.readWord ((cT1.regs.X11 + (0 : Int64).toBitVec.setWidth 32).extractLsb' 2 10) =
    a3 := by
    rw [h11_3, him3, him2, him1]
    simp only [readWord_writeWord_ite,
      beq_false_of_ne (hNoClob 2 3 (by omega) (by omega)).symm,
      beq_false_of_ne (hNoClob 1 3 (by omega) (by omega)).symm,
      beq_false_of_ne (hNoClob 0 3 (by omega) (by omega)).symm, Bool.false_eq_true, ↓reduceIte]
    exact hrIn 3 (by omega)
  rw [hr3] at hexS3 him4 h4x8
  rw [ht1x8, h3x8] at him4 h4x8
  rw [h10_3] at him4
  rcases hst3 : pfSubStep b3 a3 bor3 with ⟨r3, bor4⟩
  rw [hst3] at him4 h4x8
  have hS4 := feSubFifoStep_exec cid hcid 0x5a 4 (.inr ⟨rfl, rfl⟩) cS3 im4 b4 hld4 hnt4 hnp4 hpc4
    (by rw [h4x11, h11_4]; exact isLocalWordAddr_add (by omega) hInAl (by decide))
    (by rw [h4x10, h10_4]; exact isCoreStackAddr_add hOutLo (by omega) hOutAl (by decide))
  rcases hS4 with ⟨cS4, im5, hexS4, him5, hld5, hnt5, hnp5, hpc5, h5x1, h5x2, h5x5, h5x8, h5x10,
    h5x11, h5x15, h5gm, h5em⟩
  have hr4 : im4.readWord ((cS3.regs.X11 + (4 : Int64).toBitVec.setWidth 32).extractLsb' 2 10) =
    a4 := by
    rw [h4x11, h11_4, him4, him3, him2, him1]
    simp only [readWord_writeWord_ite,
      beq_false_of_ne (hNoClob 3 4 (by omega) (by omega)).symm,
      beq_false_of_ne (hNoClob 2 4 (by omega) (by omega)).symm,
      beq_false_of_ne (hNoClob 1 4 (by omega) (by omega)).symm,
      beq_false_of_ne (hNoClob 0 4 (by omega) (by omega)).symm, Bool.false_eq_true, ↓reduceIte]
    exact hrIn 4 (by omega)
  rw [hr4] at hexS4 him5 h5x8
  rw [h4x8] at him5 h5x8
  rw [h4x10, h10_4] at him5
  rcases hst4 : pfSubStep b4 a4 bor4 with ⟨r4, bor5⟩
  rw [hst4] at him5 h5x8
  have ⟨cT2, hexT2, hntT2, hnpT2, hpcT2, ht2x1, ht2x2, ht2x5, ht2x8, ht2x10, ht2x11, ht2x15, ht2gm,
    ht2em⟩ :=
    hTail cS4 im5 2 (by omega) (by omega) hld5 hnt5 hnp5 hpc5 (h5x15.trans (h4x15.trans ht1x15))
  -- Step 5 (limb 5, offset 0) & Step 6 (limb 6, offset 4)
  have h10_5 : cT2.regs.X10 + (0 : Int64).toBitVec.setWidth 32 = x10 + 20#32 := by
    rw [ht2x10, h5x10, h4x10, ht1x10, h3x10, h2x10, ht0x10, h1x10, h0_64, BitVec.add_zero,
      BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc]; congr 1
  have h11_5 : cT2.regs.X11 + (0 : Int64).toBitVec.setWidth 32 = x11 + 20#32 := by
    rw [ht2x11, h5x11, h4x11, ht1x11, h3x11, h2x11, ht0x11, h1x11, h0_64, BitVec.add_zero,
      BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc]; congr 1
  have h10_6 : cT2.regs.X10 + (4 : Int64).toBitVec.setWidth 32 = x10 + 24#32 := by
    rw [ht2x10, h5x10, h4x10, ht1x10, h3x10, h2x10, ht0x10, h1x10, h4_64,
      BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc]; congr 1
  have h11_6 : cT2.regs.X11 + (4 : Int64).toBitVec.setWidth 32 = x11 + 24#32 := by
    rw [ht2x11, h5x11, h4x11, ht1x11, h3x11, h2x11, ht0x11, h1x11, h4_64,
      BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc]; congr 1
  have hS5 := feSubFifoStep_exec cid hcid 0x42 0 (.inl ⟨rfl, rfl⟩) cT2 im5 b5 hld5 hntT2 hnpT2
    (by simpa using hpcT2) (h11_5 ▸ isLocalWordAddr_add (by omega) hInAl (by decide))
    (h10_5 ▸ isCoreStackAddr_add hOutLo (by omega) hOutAl (by decide))
  rcases hS5 with ⟨cS5, im6, hexS5, him6, hld6, hnt6, hnp6, hpc6, h6x1, h6x2, h6x5, h6x8, h6x10,
    h6x11, h6x15, h6gm, h6em⟩
  have hr5 : im5.readWord ((cT2.regs.X11 + (0 : Int64).toBitVec.setWidth 32).extractLsb' 2 10) =
    a5 := by
    rw [h11_5, him5, him4, him3, him2, him1]
    simp only [readWord_writeWord_ite,
      beq_false_of_ne (hNoClob 4 5 (by omega) (by omega)).symm,
      beq_false_of_ne (hNoClob 3 5 (by omega) (by omega)).symm,
      beq_false_of_ne (hNoClob 2 5 (by omega) (by omega)).symm,
      beq_false_of_ne (hNoClob 1 5 (by omega) (by omega)).symm,
      beq_false_of_ne (hNoClob 0 5 (by omega) (by omega)).symm, Bool.false_eq_true, ↓reduceIte]
    exact hrIn 5 (by omega)
  rw [hr5] at hexS5 him6 h6x8
  rw [ht2x8, h5x8] at him6 h6x8
  rw [h10_5] at him6
  rcases hst5 : pfSubStep b5 a5 bor5 with ⟨r5, bor6⟩
  rw [hst5] at him6 h6x8
  have hS6 := feSubFifoStep_exec cid hcid 0x5a 4 (.inr ⟨rfl, rfl⟩) cS5 im6 b6 hld6 hnt6 hnp6 hpc6
    (by rw [h6x11, h11_6]; exact isLocalWordAddr_add (by omega) hInAl (by decide))
    (by rw [h6x10, h10_6]; exact isCoreStackAddr_add hOutLo (by omega) hOutAl (by decide))
  rcases hS6 with ⟨cS6, im7, hexS6, him7, hld7, hnt7, hnp7, hpc7, h7x1, h7x2, h7x5, h7x8, h7x10,
    h7x11, h7x15, h7gm, h7em⟩
  have hr6 : im6.readWord ((cS5.regs.X11 + (4 : Int64).toBitVec.setWidth 32).extractLsb' 2 10) =
    a6 := by
    rw [h6x11, h11_6, him6, him5, him4, him3, him2, him1]
    simp only [readWord_writeWord_ite,
      beq_false_of_ne (hNoClob 5 6 (by omega) (by omega)).symm,
      beq_false_of_ne (hNoClob 4 6 (by omega) (by omega)).symm,
      beq_false_of_ne (hNoClob 3 6 (by omega) (by omega)).symm,
      beq_false_of_ne (hNoClob 2 6 (by omega) (by omega)).symm,
      beq_false_of_ne (hNoClob 1 6 (by omega) (by omega)).symm,
      beq_false_of_ne (hNoClob 0 6 (by omega) (by omega)).symm, Bool.false_eq_true, ↓reduceIte]
    exact hrIn 6 (by omega)
  rw [hr6] at hexS6 him7 h7x8
  rw [h6x8] at him7 h7x8
  rw [h6x10, h10_6] at him7
  rcases hst6 : pfSubStep b6 a6 bor6 with ⟨r6, bor7⟩
  rw [hst6] at him7 h7x8
  have ⟨cT3, hexT3, hntT3, hnpT3, hpcT3, ht3x1, ht3x2, ht3x5, ht3x8, ht3x10, _, _, ht3gm, ht3em⟩ :=
    hTail cS6 im7 1 (by omega) (by omega) hld7 hnt7 hnp7 hpc7 (h7x15.trans (h6x15.trans ht2x15))
  -- End block (0x7a..0x82) + ret (0x84)
  have h10_7 : cT3.regs.X10 + (0 : Int64).toBitVec.setWidth 32 = x10 + 28#32 := by
    rw [ht3x10, h7x10, h6x10, ht2x10, h5x10, h4x10, ht1x10, h3x10, h2x10, ht0x10, h1x10,
      h0_64, BitVec.add_zero, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc,
        BitVec.add_assoc]
    congr 1
  have hEnd := coreIoExec_of_slBlock4 cid 4 0x7a feSubFifoEndOps cT3 im7 [] hdec.2.2.2.2.2.2.2.1
    hld7 hntT3 hnpT3 (by simpa using hpcT3) (by
      dsimp only [SLBlock4Pre, feSubFifoEndOps, Mini4Pre, execMini4, getSReg, setSReg,
        BioRegs.get, BioRegs.set]
      exact ⟨trivial, trivial, h10_7 ▸ isCoreStackAddr_add hOutLo (by omega) hOutAl (by decide),
        trivial, trivial⟩)
  dsimp only [evalSLBlock4, feSubFifoEndOps, execMini4, evalBinOp4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set] at hEnd
  rcases hEnd with ⟨hexEnd, hld8, _, hnt8, hnp8⟩
  let imFin := im7.writeWord ((x10 + 28#32).extractLsb' 2 10)
    (cT3.regs.X5 - cT3.regs.X8)
  let cPreRet : BioCoreState :=
    { cT3 with
      pc := 0x84#32
      regs := { cT3.regs with
        X10 := x10
        X15 := cT3.regs.X5 - cT3.regs.X8 } }
  have h10Fin : cT3.regs.X10 + (-28 : Int64).toBitVec.setWidth 32 = x10 := by
    rw [ht3x10, h7x10, h6x10, ht2x10, h5x10, h4x10, ht1x10, h3x10, h2x10, ht0x10, h1x10, hm28_64]
    exact bv32_sub28_add28 x10
  have hexEnd' : CoreIoExec cid (purePcs ([0x7a, 0x7c, 0x80, 0x82].map (BitVec.ofNat 32)))
      (fun c im => c = cT3 ∧ im = im7) (fun c im => c = cPreRet ∧ im = imFin) := by
    have hpc84 : cT3.pc + 2#32 + 4#32 + 2#32 + 2#32 = 0x84#32 := by
      rw [show cT3.pc = 0x7a#32 by simpa using hpcT3]; decide
    simpa only [hpc84, h10_7, h10Fin, BitVec.zero_add, purePcs, List.map_cons,
      List.map_nil] using hexEnd
  have hld8' : coreImemLoaded cid imFin := by
    simpa only [imFin, h10_7, BitVec.zero_add] using hld8
  have hRet' :=
    coreIoExec_jalr4 cid 0x84 .x1 cPreRet imFin hdec.2.2.2.2.2.2.2.2 hld8' hntT3 hnpT3 rfl
  let cFin : BioCoreState := { cPreRet with pc := cT3.regs.X1 &&& ~~~1#32 }
  have hRet'' : CoreIoExec cid [(0x84#32, .pure)]
      (fun c im => c = cPreRet ∧ im = imFin) (fun c im => c = cFin ∧ im = imFin) := hRet'
  have hx5eq : cT3.regs.X5 = hi7 := by
    rw [ht3x5, h7x5, h6x5, ht2x5, h5x5, h4x5, ht1x5, h3x5, h2x5, ht0x5, h1x5]
  have hx8eq : cT3.regs.X8 = bor7 := by rw [ht3x8, h7x8]
  have hx1eq : cT3.regs.X1 = x1 := by
    rw [ht3x1, h7x1, h6x1, ht2x1, h5x1, h4x1, ht1x1, h3x1, h2x1, ht0x1, h1x1]
  have hx2eq : cT3.regs.X2 = x2 := by
    rw [ht3x2, h7x2, h6x2, ht2x2, h5x2, h4x2, ht1x2, h3x2, h2x2, ht0x2, h1x2]
  have hgmEq : cT3.gpioMask = gm := by
    rw [ht3gm, h7gm, h6gm, ht2gm, h5gm, h4gm, ht1gm, h3gm, h2gm, ht0gm, h1gm]
  have hemEq : cT3.eventMask = em := by
    rw [ht3em, h7em, h6em, ht2em, h5em, h4em, ht1em, h3em, h2em, ht0em, h1em]
  have himFinEq : imFin = writeWords8 im0 x10 r0 r1 r2 r3 r4 r5 r6 (hi7 - bor7) := by
    simp only [imFin, writeWords8, him7, him6, him5, him4, him3, him2, him1, hx5eq, hx8eq]
  have hPfSub : [r0, r1, r2, r3, r4, r5, r6, hi7 - bor7] =
      pfSub8 [b0, b1, b2, b3, b4, b5, b6, b7] [a0, a1, a2, a3, a4, a5, a6, a7] := by
    unfold pfSub8
    dsimp only [bor0, hi7] at hst0 ⊢
    rw [hst0, hst1, hst2, hst3, hst4, hst5, hst6]
  have ⟨hRead8, hAgree8⟩ := readWords_write8 im0 x10 hOutHi hOutAl r0 r1 r2 r3 r4 r5 r6 (hi7 - bor7)
  have hEndRet : CoreIoExec cid
      (purePcs ([0x7a, 0x7c, 0x80, 0x82, 0x84].map (BitVec.ofNat 32)))
      (fun c im => c = cT3 ∧ im = im7) (fun c im => c = cFin ∧ im = imFin) :=
    hexEnd'.trans hRet''
  have hInitJ : CoreIoExec cid
      ([(0x14#32, .pure), (0x16#32, .fifoPush pF a7), (0x18#32, .fifoPop gF b7)] ++
       purePcs ([0x1a, 0x1c, 0x20, 0x22, 0x24, 0x28, 0x2a, 0x2c, 0x30, 0x34, 0x38, 0x3a, 0x3c,
         0x40].map (BitVec.ofNat 32)))
      (fun c im => c = c0' ∧ im = im0) (fun c im => c = { cI2 with pc := 0x5a#32 } ∧ im = im0) :=
    hexInit.trans hJ
  have hFull : CoreIoExec cid
      (feSubBaFifoTr pF gF [a0, a1, a2, a3, a4, a5, a6, a7] [b0, b1, b2, b3, b4, b5, b6, b7])
      (fun c im => c = c0' ∧ im = im0) (fun c im => c = cFin ∧ im = imFin) :=
    (((((((((((hInitJ.trans hexS0).trans hexT0).trans hexS1).trans hexS2).trans hexT1).trans
      hexS3).trans hexS4).trans hexT2).trans hexS5).trans hexS6).trans hexT3).trans hEndRet
  refine ⟨cFin, imFin, hFull, hPfSub ▸ himFinEq.symm ▸ hRead8, himFinEq.symm ▸ hAgree8, hld8',
    hntT3, hnpT3, ?_, hx1eq, hx2eq, rfl, hgmEq, hemEq⟩
  · change cT3.regs.X1 &&& ~~~1#32 = _
    rw [hx1eq]

end

/-! ## 4. Shared `fe_add_fifo` (`0x0088 -> ret`, Core 0 & Core 1) -/

private noncomputable def feAddFifoInit1Ops (pushFid popFid : FifoId) : List
    (Nat × MiniOp4 × Nat) :=
  [(0x88, .lw .x13 .x11 28, 2), (0x8a, .fifoPush pushFid .x13, 2),
   (0x8c, .fifoPop .x14 popFid, 2), (0x8e, .imm .addi .x9 .x0 19, 2),
   (0x90, .bin .add .x15 .x13 .x14, 4), (0x94, .bin .sltu .x5 .x15 .x14, 4),
   (0x98, .imm .srli .x13 .x15 31, 4), (0x9c, .imm .slli .x5 .x5 1, 2)]

private noncomputable def feAddFifoInit2Ops : List (Nat × MiniOp4 × Nat) :=
  [(0x9e, .imm .slli .x15 .x15 1, 2), (0xa0, .bin .or .x5 .x5 .x13, 4),
   (0xa4, .bin .mul .x5 .x5 .x9, 4), (0xa8, .imm .srli .x15 .x15 1, 2),
   (0xaa, .imm .addi .x10 .x10 (-4), 2), (0xac, .imm .addi .x11 .x11 (-4), 2),
   (0xae, .imm .addi .x8 .x0 4, 2)]

private noncomputable def feAddFifoStepAOps (pushFid popFid : FifoId) : List
    (Nat × MiniOp4 × Nat) :=
  [(0xb4, .lw .x13 .x11 0, 2), (0xb6, .fifoPush pushFid .x13, 2),
   (0xb8, .fifoPop .x14 popFid, 2), (0xba, .bin .add .x14 .x14 .x5, 2),
   (0xbc, .bin .sltu .x9 .x14 .x5, 4), (0xc0, .bin .add .x13 .x13 .x14, 2),
   (0xc2, .sw .x13 .x10 0, 2), (0xc4, .bin .sltu .x5 .x13 .x14, 4),
   (0xc8, .bin .add .x5 .x5 .x9, 2)]

private noncomputable def feAddFifoStepBOps (pushFid popFid : FifoId) : List
    (Nat × MiniOp4 × Nat) :=
  [(0xca, .lw .x13 .x11 4, 2), (0xcc, .fifoPush pushFid .x13, 2),
   (0xce, .fifoPop .x14 popFid, 2), (0xd0, .bin .add .x14 .x14 .x5, 2),
   (0xd2, .bin .add .x13 .x13 .x14, 2), (0xd4, .bin .sltu .x5 .x14 .x5, 4),
   (0xd8, .bin .sltu .x9 .x13 .x14, 4), (0xdc, .sw .x13 .x10 4, 2),
   (0xde, .bin .add .x5 .x5 .x9, 2)]

private noncomputable def feAddFifoTailOps : List (Nat × MiniOp4 × Nat) :=
  [(0xe0, .imm .addi .x10 .x10 8, 2), (0xe2, .imm .addi .x11 .x11 8, 2),
   (0xe4, .imm .addi .x8 .x8 (-1), 2)]

private noncomputable def feAddFifoEnd1Ops : List (Nat × MiniOp4 × Nat) :=
  [(0xe8, .bin .add .x15 .x15 .x5, 2)]

private noncomputable def feAddFifoEnd2Ops : List (Nat × MiniOp4 × Nat) :=
  [(0x80, .sw .x15 .x10 0, 2), (0x82, .imm .addi .x10 .x10 (-28), 2)]

private theorem feAddFifo_dec (cid : CoreId) (hcid : cid = 0 ∨ cid = 1) :
    let (pushFid, popFid) := c01Fifos cid
    decodeSLBlock4 cid 0x88 8 = some (feAddFifoInit1Ops pushFid popFid) ∧
    decodeSLBlock4 cid 0x9e 7 = some feAddFifoInit2Ops ∧
    checkJal4At cid 0xb0 .x0 26 4 = true ∧
    decodeSLBlock4 cid 0xb4 9 = some (feAddFifoStepAOps pushFid popFid) ∧
    decodeSLBlock4 cid 0xca 9 = some (feAddFifoStepBOps pushFid popFid) ∧
    decodeSLBlock4 cid 0xe0 3 = some feAddFifoTailOps ∧
    checkBranch4At cid 0xe6 1 .x8 .x0 (-50) 2 = true ∧
    decodeSLBlock4 cid 0xe8 1 = some feAddFifoEnd1Ops ∧
    checkJal4At cid 0xea .x0 (-106) 2 = true ∧
    decodeSLBlock4 cid 0x80 2 = some feAddFifoEnd2Ops ∧
    checkJalr4At cid 0x84 .x1 = true := by
  rcases hcid with rfl | rfl <;>
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem feAddFifoStepA_exec (cid : CoreId) (hcid : cid = 0 ∨ cid = 1)
    (c0 : BioCoreState) (im0 : Imem) (remVal : BitVec 32)
    (hload : coreImemLoaded cid im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0xb4#32)
    (hIn : isLocalWordAddr (c0.regs.X11 + 0#32))
    (hOut : isCoreStackAddr cid (c0.regs.X10 + 0#32)) :
    let (pushFid, popFid) := c01Fifos cid
    let locVal := im0.readWord ((c0.regs.X11 + 0#32).extractLsb' 2 10)
    let st := pfAddStepA locVal remVal c0.regs.X5
    ∃ (c1 : BioCoreState) (im1 : Imem),
      CoreIoExec cid (addFifoStepATr pushFid popFid locVal remVal)
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im1) ∧
      im1 = im0.writeWord ((c0.regs.X10 + 0#32).extractLsb' 2 10) st.1 ∧
      coreImemLoaded cid im1 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      c1.pc = 0xca#32 ∧ c1.regs.X1 = c0.regs.X1 ∧ c1.regs.X2 = c0.regs.X2 ∧
      c1.regs.X5 = st.2 ∧ c1.regs.X8 = c0.regs.X8 ∧ c1.regs.X10 = c0.regs.X10 ∧
      c1.regs.X11 = c0.regs.X11 ∧ c1.regs.X15 = c0.regs.X15 ∧
      c1.gpioMask = c0.gpioMask ∧ c1.eventMask = c0.eventMask := by
  rcases c0 with ⟨pc', ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  dsimp only at hnt hnp hpc hIn hOut ⊢
  subst tr; subst pw; subst pc'
  have hdec := feAddFifo_dec cid hcid
  have h0' : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
  have hB := coreIoExec_of_slBlock4 cid 9 0xb4 (feAddFifoStepAOps (c01Fifos cid).1 (c01Fifos cid).2)
    ⟨0xb4#32, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩, gm, em, false,
      none⟩
    im0 [remVal] hdec.2.2.2.1 hload rfl rfl rfl (by
      dsimp only [SLBlock4Pre, feAddFifoStepAOps, Mini4Pre, execMini4, getSReg, setSReg,
        BioRegs.get, BioRegs.set]
      rw [h0']
      exact ⟨hIn, trivial, List.cons_ne_nil _ _, trivial, trivial, trivial, hOut, trivial,
        trivial, trivial⟩)
  dsimp only [evalSLBlock4, feAddFifoStepAOps, execMini4, evalBinOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set, List.headD_cons, List.tail_cons] at hB
  rcases hB with ⟨hex, hld, _, _, _⟩
  rw [h0'] at hex
  have hst := pfAddStep_comm (im0.readWord ((x11 + 0#32).extractLsb' 2 10)) remVal x5
  dsimp only at hst
  have h1 : (im0.readWord ((x11 + 0#32).extractLsb' 2 10) + (remVal + x5)) =
      (pfAddStepA (im0.readWord ((x11 + 0#32).extractLsb' 2 10)) remVal x5).1 :=
    congrArg Prod.fst hst
  have h2 : ((if (im0.readWord ((x11 + 0#32).extractLsb' 2 10) + (remVal + x5)).ult (remVal + x5)
        then 1#32 else 0#32) + (if (remVal + x5).ult x5 then 1#32 else 0#32)) =
      (pfAddStepA (im0.readWord ((x11 + 0#32).extractLsb' 2 10)) remVal x5).2 :=
    congrArg Prod.snd hst
  exact ⟨_, _, hex, by simp only [h1], hld, rfl, rfl, rfl, rfl, rfl,
    by simp only [h2], rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem feAddFifoStepB_exec (cid : CoreId) (hcid : cid = 0 ∨ cid = 1)
    (c0 : BioCoreState) (im0 : Imem) (remVal : BitVec 32)
    (hload : coreImemLoaded cid im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0xca#32)
    (hIn : isLocalWordAddr (c0.regs.X11 + 4#32))
    (hOut : isCoreStackAddr cid (c0.regs.X10 + 4#32)) :
    let (pushFid, popFid) := c01Fifos cid
    let locVal := im0.readWord ((c0.regs.X11 + 4#32).extractLsb' 2 10)
    let st := pfAddStepA locVal remVal c0.regs.X5
    ∃ (c1 : BioCoreState) (im1 : Imem),
      CoreIoExec cid (addFifoStepBTr pushFid popFid locVal remVal)
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im1) ∧
      im1 = im0.writeWord ((c0.regs.X10 + 4#32).extractLsb' 2 10) st.1 ∧
      coreImemLoaded cid im1 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      c1.pc = 0xe0#32 ∧ c1.regs.X1 = c0.regs.X1 ∧ c1.regs.X2 = c0.regs.X2 ∧
      c1.regs.X5 = st.2 ∧ c1.regs.X8 = c0.regs.X8 ∧ c1.regs.X10 = c0.regs.X10 ∧
      c1.regs.X11 = c0.regs.X11 ∧ c1.regs.X15 = c0.regs.X15 ∧
      c1.gpioMask = c0.gpioMask ∧ c1.eventMask = c0.eventMask := by
  rcases c0 with ⟨pc', ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  dsimp only at hnt hnp hpc hIn hOut ⊢
  subst tr; subst pw; subst pc'
  have hdec := feAddFifo_dec cid hcid
  have h4' : (4 : Int64).toBitVec.setWidth 32 = 4#32 := by decide
  have hB := coreIoExec_of_slBlock4 cid 9 0xca (feAddFifoStepBOps (c01Fifos cid).1 (c01Fifos cid).2)
    ⟨0xca#32, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩, gm, em, false,
      none⟩
    im0 [remVal] hdec.2.2.2.2.1 hload rfl rfl rfl (by
      dsimp only [SLBlock4Pre, feAddFifoStepBOps, Mini4Pre, execMini4, getSReg, setSReg,
        BioRegs.get, BioRegs.set]
      rw [h4']
      exact ⟨hIn, trivial, List.cons_ne_nil _ _, trivial, trivial, trivial, trivial, hOut,
        trivial, trivial⟩)
  dsimp only [evalSLBlock4, feAddFifoStepBOps, execMini4, evalBinOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set, List.headD_cons, List.tail_cons] at hB
  rcases hB with ⟨hex, hld, _, _, _⟩
  rw [h4'] at hex
  have hst := pfAddStep_comm (im0.readWord ((x11 + 4#32).extractLsb' 2 10)) remVal x5
  dsimp only at hst
  have h1 : (im0.readWord ((x11 + 4#32).extractLsb' 2 10) + (remVal + x5)) =
      (pfAddStepA (im0.readWord ((x11 + 4#32).extractLsb' 2 10)) remVal x5).1 :=
    congrArg Prod.fst hst
  have h2 : ((if (remVal + x5).ult x5 then 1#32 else 0#32) +
      (if (im0.readWord ((x11 + 4#32).extractLsb' 2 10) + (remVal + x5)).ult (remVal + x5)
        then 1#32 else 0#32)) =
      (pfAddStepA (im0.readWord ((x11 + 4#32).extractLsb' 2 10)) remVal x5).2 := by
    rw [BitVec.add_comm]
    exact congrArg Prod.snd hst
  exact ⟨_, _, hex, by simp only [h1], hld, rfl, rfl, rfl, rfl, rfl,
    by simp only [h2], rfl, rfl, rfl, rfl, rfl, rfl⟩

public section

/-- **Shared `fe_add_fifo` (`0x0088 -> ret`, Core 0 & Core 1):**
Computes `out = pfAdd8 local remote` (in-place safe when `outPtr = inPtr` OR disjoint!),
streaming `local[7], local[0..6]` to `pushFid` and popping `remote[7], remote[0..6]` from `popFid`.
Preserves `a0 (X10)`, `sp (X2)`, `ra (X1)`, `x26`, `x27`, and all IMEM outside `outPtr[0..7]`. -/
theorem fe_add_fifo_exec (cid : CoreId) (hcid : cid = 0 ∨ cid = 1)
    (c0 : BioCoreState) (im0 : Imem) (loc rem : List (BitVec 32))
    (hload : coreImemLoaded cid im0) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hpc : c0.pc = 0x88#32)
    (hInLo : c0.regs.X11.toNat + 32 ≤ 0x1000) (hInAl : c0.regs.X11.toNat % 4 = 0)
    (hOutLo : coreStackBase cid ≤ c0.regs.X10.toNat) (hOutHi : c0.regs.X10.toNat + 32 ≤ 0x1000)
    (hOutAl : c0.regs.X10.toNat % 4 = 0)
    (hAlias : c0.regs.X10 = c0.regs.X11 ∨
      c0.regs.X10.toNat + 32 ≤ c0.regs.X11.toNat ∨ c0.regs.X11.toNat + 32 ≤ c0.regs.X10.toNat)
    (hLoc : readWords im0 c0.regs.X11 8 = loc) (hRemLen : rem.length = 8) :
    let (pushFid, popFid) := c01Fifos cid
    ∃ (c1 : BioCoreState) (im1 : Imem),
      CoreIoExec cid (feAddFifoTr pushFid popFid loc rem)
        (fun c im => c = c0 ∧ im = im0) (fun c im => c = c1 ∧ im = im1) ∧
      readWords im1 c0.regs.X10 8 = pfAdd8 loc rem ∧
      imemAgreeOutside im0 im1 (c0.regs.X10.toNat / 4) (c0.regs.X10.toNat / 4 + 8) ∧
      coreImemLoaded cid im1 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      c1.pc = c0.regs.X1 &&& ~~~1#32 ∧ c1.regs.X1 = c0.regs.X1 ∧ c1.regs.X2 = c0.regs.X2 ∧
      c1.regs.X10 = c0.regs.X10 ∧ c1.gpioMask = c0.gpioMask ∧ c1.eventMask = c0.eventMask := by
  have hLocLen : loc.length = 8 := by rw [← hLoc, readWords_length]
  rcases loc with _ | ⟨a0,
    _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try cases hLocLen
  rcases rem with _ | ⟨b0,
    _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try cases hRemLen
  have hdec := feAddFifo_dec cid hcid
  rcases c0 with ⟨pc', ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  dsimp only at hnt hnp hpc hInLo hInAl hOutLo hOutHi hOutAl hAlias hLoc ⊢
  subst tr; subst pw; subst pc'
  let pF := (c01Fifos cid).1
  let gF := (c01Fifos cid).2
  have hrIn : ∀ k (hk : k < 8), im0.readWord ((x11 + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10) =
      [a0, a1, a2, a3, a4, a5, a6, a7][k]'(by simp; omega) :=
    fun k hk => readWord_of_readWords hLoc hInLo hInAl k hk
  have h28 : (28 : Int64).toBitVec.setWidth 32 = 28#32 := by decide
  have hm4 : (-4 : Int64).toBitVec.setWidth 32 = 0xfffffffc#32 := by decide
  have h0_64 : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
  have h8_64 : (8 : Int64).toBitVec.setWidth 32 = 8#32 := by decide
  have hm1_64 : (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 := by decide
  have hm28_64 : (-28 : Int64).toBitVec.setWidth 32 = 0xffffffe4#32 := by decide
  let c0' : BioCoreState :=
    ⟨0x88#32, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
     gm, em, false, none⟩
  have hInit1 := coreIoExec_of_slBlock4 cid 8 0x88 (feAddFifoInit1Ops pF gF) c0' im0 [b7]
    hdec.1 hload rfl rfl rfl (by
      dsimp only [SLBlock4Pre, feAddFifoInit1Ops, Mini4Pre, execMini4, getSReg, BioRegs.get, c0']
      rw [h28]
      exact ⟨isLocalWordAddr_add (by omega) hInAl (by decide), trivial, List.cons_ne_nil _ _,
        trivial, trivial, trivial, trivial, trivial, trivial⟩)
  dsimp only [evalSLBlock4, feAddFifoInit1Ops, execMini4, evalBinOp4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set, List.headD_cons, List.tail_cons, c0'] at hInit1
  rcases hInit1 with ⟨hexInit1, hldInit1, _, _, _⟩
  have ha7 : im0.readWord ((x11 + 28#32).extractLsb' 2 10) = a7 := hrIn 7 (by omega)
  simp only [h28, ha7, show (19 : Int64).toBitVec.setWidth 32 = 19#32 from by decide,
    show (1 : Int64).toBitVec.toNat = 1 from rfl,
    show (31 : Int64).toBitVec.toNat = 31 from rfl, BitVec.zero_add,
    show (0x88#32 : BitVec 32) + 2#32 + 2#32 + 2#32 + 2#32 + 4#32 + 4#32 + 4#32 + 2#32 = 0x9e#32
      from by decide] at hexInit1
  let cI1 : BioCoreState :=
    ⟨0x9e#32, ⟨x1, x2, x3, x4, (if (a7 + b7).ult b7 then 1#32 else 0#32) <<< 1, x6, x7, x8, 19#32,
      x10, x11, x12, (a7 + b7).ushiftRight 31, b7, a7 + b7⟩, gm, em, false, none⟩
  have hInit2 := coreIoExec_of_slBlock4 cid 7 0x9e feAddFifoInit2Ops cI1 im0 []
    hdec.2.1 hldInit1 rfl rfl rfl (by
      dsimp only [SLBlock4Pre, feAddFifoInit2Ops, Mini4Pre, execMini4]; trivial)
  dsimp only [evalSLBlock4, feAddFifoInit2Ops, execMini4, evalBinOp4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set, cI1] at hInit2
  rcases hInit2 with ⟨hexInit2, hldInit, _, _, _⟩
  simp only [hm4, show (1 : Int64).toBitVec.toNat = 1 from rfl,
    show (4 : Int64).toBitVec.setWidth 32 = 4#32 from by decide, BitVec.zero_add,
    show (0x9e#32 : BitVec 32) + 2#32 + 4#32 + 4#32 + 2#32 + 2#32 + 2#32 + 2#32 = 0xb0#32
      from by decide] at hexInit2
  have hexInit := hexInit1.trans hexInit2
  let cin0 := ((if (a7 + b7).ult b7 then 1#32 else 0#32) <<< 1 ||| (a7 + b7).ushiftRight 31) * 19#32
  let hi7 := ((a7 + b7) <<< 1).ushiftRight 1
  let cI2 : BioCoreState :=
    ⟨0xb0#32, ⟨x1, x2, x3, x4, cin0, x6, x7, 4#32, 19#32, x10 + 0xfffffffc#32, x11 + 0xfffffffc#32,
      x12, (a7 + b7).ushiftRight 31, b7, hi7⟩, gm, em, false, none⟩
  have hJ := coreIoExec_jal4_tgt cid 0xb0 .x0 26 4 0xb4#32 0xca#32 cI2 im0 hdec.2.2.1
    (by decide) (by decide) hldInit rfl rfl rfl
  dsimp only [setSReg] at hJ
  have hNoClob : ∀ (i j : Nat), i < j → j < 8 →
      (x10 + BitVec.ofNat 32 (4 * i)).extractLsb' 2 10 ≠
        (x11 + BitVec.ofNat 32 (4 * j)).extractLsb' 2 10 := by
    intro i j hij hj
    apply writeWord_idx_ne (by omega) hOutAl (by omega) hInAl
    rcases hAlias with rfl | hlt | hgt <;> omega
  have hTail : ∀ (cT : BioCoreState) (imT : Imem) (cnt : Nat) (h1 : 1 ≤ cnt) (h4 : cnt ≤ 4),
      coreImemLoaded cid imT → cT.trapped = false → cT.pendingWb = none →
      cT.pc = 0xe0#32 → cT.regs.X8 = BitVec.ofNat 32 cnt →
      ∃ cT',
        CoreIoExec cid (purePcs ([0xe0, 0xe2, 0xe4, 0xe6].map (BitVec.ofNat 32)))
          (fun c im => c = cT ∧ im = imT) (fun c im => c = cT' ∧ im = imT) ∧
        cT'.trapped = false ∧ cT'.pendingWb = none ∧
        cT'.pc = (if cnt - 1 ≠ 0 then 0xb4#32 else 0xe8#32) ∧
        cT'.regs.X1 = cT.regs.X1 ∧ cT'.regs.X2 = cT.regs.X2 ∧ cT'.regs.X5 = cT.regs.X5 ∧
        cT'.regs.X8 = BitVec.ofNat 32 (cnt - 1) ∧ cT'.regs.X10 = cT.regs.X10 + 8#32 ∧
        cT'.regs.X11 = cT.regs.X11 + 8#32 ∧ cT'.regs.X15 = cT.regs.X15 ∧
        cT'.gpioMask = cT.gpioMask ∧ cT'.eventMask = cT.eventMask := by
    intro cT imT cnt h1 h4 hldT hntT hnpT hpcT hcnt
    have hT := coreIoExec_of_slBlock4 cid 3 0xe0 feAddFifoTailOps cT imT [] hdec.2.2.2.2.2.1
      hldT hntT hnpT hpcT (by
        dsimp only [SLBlock4Pre, feAddFifoTailOps, Mini4Pre, execMini4]; trivial)
    dsimp only [evalSLBlock4, feAddFifoTailOps, execMini4, evalImmOp4, getSReg, setSReg,
      BioRegs.get, BioRegs.set] at hT
    rcases hT with ⟨hexT, hldT', _, hntT', hnpT'⟩
    have hpcE6 : cT.pc + 2#32 + 2#32 + 2#32 = 0xe6#32 := by rw [hpcT]; decide
    have hcnt' : cT.regs.X8 + (-1 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 (cnt - 1) := by
      rw [hcnt, hm1_64]; exact bv32_ofNat_sub1 cnt h1 (by omega)
    let cT1 : BioCoreState :=
      { cT with
        pc := 0xe6#32
        regs := { cT.regs with
          X8 := BitVec.ofNat 32 (cnt - 1)
          X10 := cT.regs.X10 + 8#32
          X11 := cT.regs.X11 + 8#32 } }
    have hexT' : CoreIoExec cid (purePcs ([0xe0, 0xe2, 0xe4].map (BitVec.ofNat 32)))
        (fun c im => c = cT ∧ im = imT) (fun c im => c = cT1 ∧ im = imT) := by
      simp only [hpcE6, hcnt', h8_64] at hexT
      exact hexT
    have hBr := coreIoExec_branch4_tgt cid 0xe6 1 .x8 .x0 (-50) 2 0xb4#32 0xe8#32
      cT1 imT hdec.2.2.2.2.2.2.1 (by decide) (by decide) hldT' hntT hnpT rfl
    have hcond : (BitVec.ofNat 32 (cnt - 1) != 0#32) = decide (cnt - 1 ≠ 0) := by
      have hcc : cnt = 1 ∨ cnt = 2 ∨ cnt = 3 ∨ cnt = 4 := by omega
      rcases hcc with rfl | rfl | rfl | rfl <;> decide
    have hpcT' : (if (getSReg cT1 .x8 != getSReg cT1 .x0) = true then 0xb4#32 else 0xe8#32) =
        (if cnt - 1 ≠ 0 then 0xb4#32 else 0xe8#32) := by
      dsimp only [getSReg, BioRegs.get, cT1]
      simp only [hcond]
      by_cases hz : cnt - 1 ≠ 0 <;> simp [hz]
    exact ⟨{ cT1 with pc := (if (getSReg cT1 .x8 != getSReg cT1 .x0) = true
        then 0xb4#32 else 0xe8#32) },
      by simpa only [purePcs, List.append_assoc, List.cons_append, List.nil_append, List.map_cons,
        List.map_nil] using hexT'.trans hBr,
      hntT, hnpT, hpcT', rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  -- Step 0 (limb 0, Step B)
  have hS0 := feAddFifoStepB_exec cid hcid { cI2 with pc := 0xca#32 } im0 b0 hldInit rfl rfl rfl
    (by
      dsimp only [cI2]; rw [bv32_add_sub_cancel_4 x11 0]; exact isLocalWordAddr_add (by omega)
        hInAl (by decide))
    (by
      dsimp only [cI2]; rw [bv32_add_sub_cancel_4 x10 0]; exact isCoreStackAddr_add hOutLo (by
        omega) hOutAl (by decide))
  rcases hS0 with ⟨cS0, im1, hexS0, him1, hld1, hnt1, hnp1, hpc1, h1x1, h1x2, h1x5, h1x8, h1x10,
    h1x11, h1x15, h1gm, h1em⟩
  have hr0 : im0.readWord ((x11 + 0xfffffffc#32 + 4#32).extractLsb' 2 10) = a0 := by
    rw [bv32_add_sub_cancel_4 x11 0]; exact hrIn 0 (by omega)
  rw [hr0] at hexS0 him1 h1x5
  rw [bv32_add_sub_cancel_4 x10 0] at him1
  rcases hst0 : pfAddStepA a0 b0 cin0 with ⟨r0, k1⟩
  rw [hst0] at him1 h1x5
  have ⟨cT0, hexT0, hntT0, hnpT0, hpcT0, ht0x1, ht0x2, ht0x5, ht0x8, ht0x10, ht0x11, ht0x15, ht0gm,
    ht0em⟩ :=
    hTail cS0 im1 4 (by omega) (by omega) hld1 hnt1 hnp1 hpc1 h1x8
  -- Steps 1 & 2
  have h10_1 : cT0.regs.X10 + 0#32 = x10 + 4#32 := by
    rw [ht0x10, h1x10, BitVec.add_zero]; dsimp only [cI2]; exact bv32_add_sub_cancel_4 x10 4
  have h11_1 : cT0.regs.X11 + 0#32 = x11 + 4#32 := by
    rw [ht0x11, h1x11, BitVec.add_zero]; dsimp only [cI2]; exact bv32_add_sub_cancel_4 x11 4
  have h10_2 : cT0.regs.X10 + 4#32 = x10 + 8#32 := by
    rw [ht0x10, h1x10]; dsimp only [cI2]; rw [BitVec.add_assoc, BitVec.add_assoc]; congr 1
  have h11_2 : cT0.regs.X11 + 4#32 = x11 + 8#32 := by
    rw [ht0x11, h1x11]; dsimp only [cI2]; rw [BitVec.add_assoc, BitVec.add_assoc]; congr 1
  have hS1 := feAddFifoStepA_exec cid hcid cT0 im1 b1 hld1 hntT0 hnpT0 (by simpa using hpcT0)
    (h11_1 ▸ isLocalWordAddr_add (by omega) hInAl (by decide))
    (h10_1 ▸ isCoreStackAddr_add hOutLo (by omega) hOutAl (by decide))
  rcases hS1 with ⟨cS1, im2, hexS1, him2, hld2, hnt2, hnp2, hpc2, h2x1, h2x2, h2x5, h2x8, h2x10,
    h2x11, h2x15, h2gm, h2em⟩
  have hr1 : im1.readWord ((cT0.regs.X11 + 0#32).extractLsb' 2 10) = a1 := by
    rw [h11_1, him1, readWord_writeWord_ite,
      beq_false_of_ne (hNoClob 0 1 (by omega) (by omega)).symm]
    exact hrIn 1 (by omega)
  rw [hr1] at hexS1 him2 h2x5
  rw [ht0x5, h1x5] at him2 h2x5
  rw [h10_1] at him2
  rcases hst1 : pfAddStepA a1 b1 k1 with ⟨r1, k2⟩
  rw [hst1] at him2 h2x5
  have hS2 := feAddFifoStepB_exec cid hcid cS1 im2 b2 hld2 hnt2 hnp2 hpc2
    (by rw [h2x11, h11_2]; exact isLocalWordAddr_add (by omega) hInAl (by decide))
    (by rw [h2x10, h10_2]; exact isCoreStackAddr_add hOutLo (by omega) hOutAl (by decide))
  rcases hS2 with ⟨cS2, im3, hexS2, him3, hld3, hnt3, hnp3, hpc3, h3x1, h3x2, h3x5, h3x8, h3x10,
    h3x11, h3x15, h3gm, h3em⟩
  have hr2 : im2.readWord ((cS1.regs.X11 + 4#32).extractLsb' 2 10) = a2 := by
    rw [h2x11, h11_2, him2, him1, readWord_writeWord_ite,
      beq_false_of_ne (hNoClob 1 2 (by omega) (by omega)).symm,
      readWord_writeWord_ite, beq_false_of_ne (hNoClob 0 2 (by omega) (by omega)).symm]
    exact hrIn 2 (by omega)
  rw [hr2] at hexS2 him3 h3x5
  rw [h2x5] at him3 h3x5
  rw [h2x10, h10_2] at him3
  rcases hst2 : pfAddStepA a2 b2 k2 with ⟨r2, k3⟩
  rw [hst2] at him3 h3x5
  have ⟨cT1, hexT1, hntT1, hnpT1, hpcT1, ht1x1, ht1x2, ht1x5, ht1x8, ht1x10, ht1x11, ht1x15, ht1gm,
    ht1em⟩ :=
    hTail cS2 im3 3 (by omega) (by omega) hld3 hnt3 hnp3 hpc3 (h3x8.trans (h2x8.trans ht0x8))
  -- Steps 3 & 4
  have h10_3 : cT1.regs.X10 + 0#32 = x10 + 12#32 := by
    rw [ht1x10, h3x10, h2x10, ht0x10, h1x10, BitVec.add_zero, BitVec.add_assoc, BitVec.add_assoc]
    congr 1
  have h11_3 : cT1.regs.X11 + 0#32 = x11 + 12#32 := by
    rw [ht1x11, h3x11, h2x11, ht0x11, h1x11, BitVec.add_zero, BitVec.add_assoc, BitVec.add_assoc]
    congr 1
  have h10_4 : cT1.regs.X10 + 4#32 = x10 + 16#32 := by
    rw [ht1x10, h3x10, h2x10, ht0x10, h1x10, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc]
    congr 1
  have h11_4 : cT1.regs.X11 + 4#32 = x11 + 16#32 := by
    rw [ht1x11, h3x11, h2x11, ht0x11, h1x11, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc]
    congr 1
  have hS3 := feAddFifoStepA_exec cid hcid cT1 im3 b3 hld3 hntT1 hnpT1 (by simpa using hpcT1)
    (h11_3 ▸ isLocalWordAddr_add (by omega) hInAl (by decide))
    (h10_3 ▸ isCoreStackAddr_add hOutLo (by omega) hOutAl (by decide))
  rcases hS3 with ⟨cS3, im4, hexS3, him4, hld4, hnt4, hnp4, hpc4, h4x1, h4x2, h4x5, h4x8, h4x10,
    h4x11, h4x15, h4gm, h4em⟩
  have hr3 : im3.readWord ((cT1.regs.X11 + 0#32).extractLsb' 2 10) = a3 := by
    rw [h11_3, him3, him2, him1]
    simp only [readWord_writeWord_ite,
      beq_false_of_ne (hNoClob 2 3 (by omega) (by omega)).symm,
      beq_false_of_ne (hNoClob 1 3 (by omega) (by omega)).symm,
      beq_false_of_ne (hNoClob 0 3 (by omega) (by omega)).symm, Bool.false_eq_true, ↓reduceIte]
    exact hrIn 3 (by omega)
  rw [hr3] at hexS3 him4 h4x5
  rw [ht1x5, h3x5] at him4 h4x5
  rw [h10_3] at him4
  rcases hst3 : pfAddStepA a3 b3 k3 with ⟨r3, k4⟩
  rw [hst3] at him4 h4x5
  have hS4 := feAddFifoStepB_exec cid hcid cS3 im4 b4 hld4 hnt4 hnp4 hpc4
    (by rw [h4x11, h11_4]; exact isLocalWordAddr_add (by omega) hInAl (by decide))
    (by rw [h4x10, h10_4]; exact isCoreStackAddr_add hOutLo (by omega) hOutAl (by decide))
  rcases hS4 with ⟨cS4, im5, hexS4, him5, hld5, hnt5, hnp5, hpc5, h5x1, h5x2, h5x5, h5x8, h5x10,
    h5x11, h5x15, h5gm, h5em⟩
  have hr4 : im4.readWord ((cS3.regs.X11 + 4#32).extractLsb' 2 10) = a4 := by
    rw [h4x11, h11_4, him4, him3, him2, him1]
    simp only [readWord_writeWord_ite,
      beq_false_of_ne (hNoClob 3 4 (by omega) (by omega)).symm,
      beq_false_of_ne (hNoClob 2 4 (by omega) (by omega)).symm,
      beq_false_of_ne (hNoClob 1 4 (by omega) (by omega)).symm,
      beq_false_of_ne (hNoClob 0 4 (by omega) (by omega)).symm, Bool.false_eq_true, ↓reduceIte]
    exact hrIn 4 (by omega)
  rw [hr4] at hexS4 him5 h5x5
  rw [h4x5] at him5 h5x5
  rw [h4x10, h10_4] at him5
  rcases hst4 : pfAddStepA a4 b4 k4 with ⟨r4, k5⟩
  rw [hst4] at him5 h5x5
  have ⟨cT2, hexT2, hntT2, hnpT2, hpcT2, ht2x1, ht2x2, ht2x5, ht2x8, ht2x10, ht2x11, ht2x15, ht2gm,
    ht2em⟩ :=
    hTail cS4 im5 2 (by omega) (by omega) hld5 hnt5 hnp5 hpc5 (h5x8.trans (h4x8.trans ht1x8))
  -- Steps 5 & 6
  have h10_5 : cT2.regs.X10 + 0#32 = x10 + 20#32 := by
    rw [ht2x10, h5x10, h4x10, ht1x10, h3x10, h2x10, ht0x10, h1x10, BitVec.add_zero,
      BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc]; congr 1
  have h11_5 : cT2.regs.X11 + 0#32 = x11 + 20#32 := by
    rw [ht2x11, h5x11, h4x11, ht1x11, h3x11, h2x11, ht0x11, h1x11, BitVec.add_zero,
      BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc]; congr 1
  have h10_6 : cT2.regs.X10 + 4#32 = x10 + 24#32 := by
    rw [ht2x10, h5x10, h4x10, ht1x10, h3x10, h2x10, ht0x10, h1x10,
      BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc]; congr 1
  have h11_6 : cT2.regs.X11 + 4#32 = x11 + 24#32 := by
    rw [ht2x11, h5x11, h4x11, ht1x11, h3x11, h2x11, ht0x11, h1x11,
      BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc]; congr 1
  have hS5 := feAddFifoStepA_exec cid hcid cT2 im5 b5 hld5 hntT2 hnpT2 (by simpa using hpcT2)
    (h11_5 ▸ isLocalWordAddr_add (by omega) hInAl (by decide))
    (h10_5 ▸ isCoreStackAddr_add hOutLo (by omega) hOutAl (by decide))
  rcases hS5 with ⟨cS5, im6, hexS5, him6, hld6, hnt6, hnp6, hpc6, h6x1, h6x2, h6x5, h6x8, h6x10,
    h6x11, h6x15, h6gm, h6em⟩
  have hr5 : im5.readWord ((cT2.regs.X11 + 0#32).extractLsb' 2 10) = a5 := by
    rw [h11_5, him5, him4, him3, him2, him1]
    simp only [readWord_writeWord_ite,
      beq_false_of_ne (hNoClob 4 5 (by omega) (by omega)).symm,
      beq_false_of_ne (hNoClob 3 5 (by omega) (by omega)).symm,
      beq_false_of_ne (hNoClob 2 5 (by omega) (by omega)).symm,
      beq_false_of_ne (hNoClob 1 5 (by omega) (by omega)).symm,
      beq_false_of_ne (hNoClob 0 5 (by omega) (by omega)).symm, Bool.false_eq_true, ↓reduceIte]
    exact hrIn 5 (by omega)
  rw [hr5] at hexS5 him6 h6x5
  rw [ht2x5, h5x5] at him6 h6x5
  rw [h10_5] at him6
  rcases hst5 : pfAddStepA a5 b5 k5 with ⟨r5, k6⟩
  rw [hst5] at him6 h6x5
  have hS6 := feAddFifoStepB_exec cid hcid cS5 im6 b6 hld6 hnt6 hnp6 hpc6
    (by rw [h6x11, h11_6]; exact isLocalWordAddr_add (by omega) hInAl (by decide))
    (by rw [h6x10, h10_6]; exact isCoreStackAddr_add hOutLo (by omega) hOutAl (by decide))
  rcases hS6 with ⟨cS6, im7, hexS6, him7, hld7, hnt7, hnp7, hpc7, h7x1, h7x2, h7x5, h7x8, h7x10,
    h7x11, h7x15, h7gm, h7em⟩
  have hr6 : im6.readWord ((cS5.regs.X11 + 4#32).extractLsb' 2 10) = a6 := by
    rw [h6x11, h11_6, him6, him5, him4, him3, him2, him1]
    simp only [readWord_writeWord_ite,
      beq_false_of_ne (hNoClob 5 6 (by omega) (by omega)).symm,
      beq_false_of_ne (hNoClob 4 6 (by omega) (by omega)).symm,
      beq_false_of_ne (hNoClob 3 6 (by omega) (by omega)).symm,
      beq_false_of_ne (hNoClob 2 6 (by omega) (by omega)).symm,
      beq_false_of_ne (hNoClob 1 6 (by omega) (by omega)).symm,
      beq_false_of_ne (hNoClob 0 6 (by omega) (by omega)).symm, Bool.false_eq_true, ↓reduceIte]
    exact hrIn 6 (by omega)
  rw [hr6] at hexS6 him7 h7x5
  rw [h6x5] at him7 h7x5
  rw [h6x10, h10_6] at him7
  rcases hst6 : pfAddStepA a6 b6 k6 with ⟨r6, k7⟩
  rw [hst6] at him7 h7x5
  have ⟨cT3, hexT3, hntT3, hnpT3, hpcT3, ht3x1, ht3x2, ht3x5, _, ht3x10, _, ht3x15, ht3gm, ht3em⟩ :=
    hTail cS6 im7 1 (by omega) (by omega) hld7 hnt7 hnp7 hpc7 (h7x8.trans (h6x8.trans ht2x8))
  -- End: 0xe8 (add) -> 0xea (j 0x80) -> 0x80..0x82 -> 0x84 (ret)
  have h10_7 : cT3.regs.X10 + (0 : Int64).toBitVec.setWidth 32 = x10 + 28#32 := by
    rw [ht3x10, h7x10, h6x10, ht2x10, h5x10, h4x10, ht1x10, h3x10, h2x10, ht0x10, h1x10,
      h0_64, BitVec.add_zero, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc,
        BitVec.add_assoc]
    congr 1
  have hE1 := coreIoExec_of_slBlock4 cid 1 0xe8 feAddFifoEnd1Ops cT3 im7 [] hdec.2.2.2.2.2.2.2.1
    hld7 hntT3 hnpT3 (by simpa using hpcT3) (by
      dsimp only [SLBlock4Pre, feAddFifoEnd1Ops, Mini4Pre]; trivial)
  dsimp only [evalSLBlock4, feAddFifoEnd1Ops, execMini4, evalBinOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set] at hE1
  rcases hE1 with ⟨hexE1, hldE1, _, hntE1, hnpE1⟩
  let cE1 : BioCoreState :=
    { cT3 with pc := 0xea#32, regs := { cT3.regs with X15 := cT3.regs.X15 + cT3.regs.X5 } }
  have hexE1' : CoreIoExec cid [(0xe8#32, .pure)]
      (fun c im => c = cT3 ∧ im = im7) (fun c im => c = cE1 ∧ im = im7) := by
    have hpcEa : cT3.pc + 2#32 = 0xea#32 := by
      rw [show cT3.pc = 0xe8#32 by simpa using hpcT3]; decide
    simpa only [hpcEa] using hexE1
  have hJ2 := coreIoExec_jal4_tgt cid 0xea .x0 (-106) 2 0xec#32 0x80#32 cE1 im7
    hdec.2.2.2.2.2.2.2.2.1 (by decide) (by decide) hldE1 hntT3 hnpT3 rfl
  let cJ2 : BioCoreState := { cE1 with pc := 0x80#32 }
  have hE2 := coreIoExec_of_slBlock4 cid 2 0x80 feAddFifoEnd2Ops cJ2 im7 [] hdec.2.2.2.2.2.2.2.2.2.1
    hldE1 hntT3 hnpT3 rfl (by
      dsimp only [SLBlock4Pre, feAddFifoEnd2Ops, Mini4Pre, execMini4, getSReg, setSReg,
        BioRegs.get, BioRegs.set, cJ2, cE1]
      exact ⟨h10_7 ▸ isCoreStackAddr_add hOutLo (by omega) hOutAl (by decide), trivial, trivial⟩)
  dsimp only [evalSLBlock4, feAddFifoEnd2Ops, execMini4, evalImmOp4, getSReg, setSReg,
    BioRegs.get, BioRegs.set, cJ2, cE1] at hE2
  rcases hE2 with ⟨hexE2, hld8, _, hnt8, hnp8⟩
  let imFin := im7.writeWord ((x10 + 28#32).extractLsb' 2 10)
    (cT3.regs.X15 + cT3.regs.X5)
  let cPreRet : BioCoreState :=
    { cT3 with
      pc := 0x84#32
      regs := { cT3.regs with
        X10 := x10
        X15 := cT3.regs.X15 + cT3.regs.X5 } }
  have h10Fin : cT3.regs.X10 + (-28 : Int64).toBitVec.setWidth 32 = x10 := by
    rw [ht3x10, h7x10, h6x10, ht2x10, h5x10, h4x10, ht1x10, h3x10, h2x10, ht0x10, h1x10, hm28_64]
    exact bv32_sub28_add28 x10
  have hexE2' : CoreIoExec cid [(0x80#32, .pure), (0x82#32, .pure)]
      (fun c im => c = cJ2 ∧ im = im7) (fun c im => c = cPreRet ∧ im = imFin) := by
    simpa only [h10_7, h10Fin, show (0x80#32 : BitVec 32) + 2#32 + 2#32 = 0x84#32 from by decide]
      using hexE2
  have hld8' : coreImemLoaded cid imFin := by
    simpa only [imFin, h10_7] using hld8
  have hRet := coreIoExec_jalr4 cid 0x84 .x1 cPreRet imFin hdec.2.2.2.2.2.2.2.2.2.2
    hld8' hntT3 hnpT3 rfl
  let cFin : BioCoreState := { cPreRet with pc := cT3.regs.X1 &&& ~~~1#32 }
  have hRet'' : CoreIoExec cid [(0x84#32, .pure)]
      (fun c im => c = cPreRet ∧ im = imFin) (fun c im => c = cFin ∧ im = imFin) := hRet
  have hx15eq : cT3.regs.X15 = hi7 := by
    rw [ht3x15, h7x15, h6x15, ht2x15, h5x15, h4x15, ht1x15, h3x15, h2x15, ht0x15, h1x15]
  have hx5eq : cT3.regs.X5 = k7 := by rw [ht3x5, h7x5]
  have hx1eq : cT3.regs.X1 = x1 := by
    rw [ht3x1, h7x1, h6x1, ht2x1, h5x1, h4x1, ht1x1, h3x1, h2x1, ht0x1, h1x1]
  have hx2eq : cT3.regs.X2 = x2 := by
    rw [ht3x2, h7x2, h6x2, ht2x2, h5x2, h4x2, ht1x2, h3x2, h2x2, ht0x2, h1x2]
  have hgmEq : cT3.gpioMask = gm := by
    rw [ht3gm, h7gm, h6gm, ht2gm, h5gm, h4gm, ht1gm, h3gm, h2gm, ht0gm, h1gm]
  have hemEq : cT3.eventMask = em := by
    rw [ht3em, h7em, h6em, ht2em, h5em, h4em, ht1em, h3em, h2em, ht0em, h1em]
  have himFinEq : imFin = writeWords8 im0 x10 r0 r1 r2 r3 r4 r5 r6 (hi7 + k7) := by
    simp only [imFin, writeWords8, him7, him6, him5, him4, him3, him2, him1, hx15eq, hx5eq]
  have hPfEq : [r0, r1, r2, r3, r4, r5, r6, hi7 + k7] =
      pfAdd8 [a0, a1, a2, a3, a4, a5, a6, a7] [b0, b1, b2, b3, b4, b5, b6, b7] := by
    unfold pfAdd8
    dsimp only [cin0, hi7] at hst0 ⊢
    rw [hst0, ← pfAddStepA_eq_B, hst1, hst2, ← pfAddStepA_eq_B, hst3, hst4, ← pfAddStepA_eq_B,
      hst5, hst6]
  have ⟨hRead8, hAgree8⟩ := readWords_write8 im0 x10 hOutHi hOutAl r0 r1 r2 r3 r4 r5 r6 (hi7 + k7)
  have hEndRet : CoreIoExec cid
      (purePcs ([0xe8, 0xea, 0x80, 0x82, 0x84].map (BitVec.ofNat 32)))
      (fun c im => c = cT3 ∧ im = im7) (fun c im => c = cFin ∧ im = imFin) :=
    hexE1'.trans (hJ2.trans (hexE2'.trans hRet''))
  have hInitJ : CoreIoExec cid
      ([(0x88#32, .pure), (0x8a#32, .fifoPush pF a7), (0x8c#32, .fifoPop gF b7)] ++
       purePcs ([0x8e, 0x90, 0x94, 0x98, 0x9c, 0x9e, 0xa0, 0xa4, 0xa8, 0xaa, 0xac, 0xae,
         0xb0].map (BitVec.ofNat 32)))
      (fun c im => c = c0' ∧ im = im0) (fun c im => c = { cI2 with pc := 0xca#32 } ∧ im = im0) :=
    hexInit.trans hJ
  have hFull : CoreIoExec cid
      (feAddFifoTr pF gF [a0, a1, a2, a3, a4, a5, a6, a7] [b0, b1, b2, b3, b4, b5, b6, b7])
      (fun c im => c = c0' ∧ im = im0) (fun c im => c = cFin ∧ im = imFin) :=
    (((((((((((hInitJ.trans hexS0).trans hexT0).trans hexS1).trans hexS2).trans hexT1).trans
      hexS3).trans hexS4).trans hexT2).trans hexS5).trans hexS6).trans hexT3).trans hEndRet
  refine ⟨cFin, imFin, hFull, hPfEq ▸ himFinEq.symm ▸ hRead8, himFinEq.symm ▸ hAgree8,
    hld8', hntT3, hnpT3, ?_, hx1eq, hx2eq, rfl, hgmEq, hemEq⟩
  · change cT3.regs.X1 &&& ~~~1#32 = _
    rw [hx1eq]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_4Bio
