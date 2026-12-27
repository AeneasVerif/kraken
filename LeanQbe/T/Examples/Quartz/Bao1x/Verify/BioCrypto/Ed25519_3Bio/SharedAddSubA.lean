/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio.Common
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio.SharedFieldMulSpec
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio.EdwardsMath
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio.StepEngine

/-!
# Shared Field Add / Sub / Dbl Subroutines (`Ed25519_3Bio.SharedAddSub`)

Zero-Kraken-TCB verified `CoreIoExec` specifications for ALL non-mul field linear subroutines
across Cores 0, 1, and 2 of `ed25519_3core_common.inc`:
1. `fe_sub_ba_fifo` (Cores 0 & 1, `0x0008 -> ret`): FIFO-fused `out = remote - local` (`pfSub8`).
2. `fe_add_fifo` (Cores 0 & 1, `0x007c -> ret`): FIFO-fused `out = local + remote` (`pfAdd8`).
3. `fe_sub_s_fifo` (Core 0, `0x00e0 -> ret`): FIFO-popping `out = local - pop(x18)` (`pfSub8`).
4. `fe_dbl` (Core 2, `0x0008 -> ret`): both memory (`a1 ≠ 0`) and FIFO `x19` (`a1 = 0`) pre-fold
   doubling (`pfDbl8`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
  (readWords readWords_length readWords_getElem imemAgreeOutside imemAgreeOutside_writeWord
   readWords_eq_of_agreeOutside)
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency (limbs32Val)
open LeanQbe.T.Examples.Crypto.Ed25519 (p25519)

@[expose] public section

/-! ## 1. Shared Combinators & Exact IO Traces -/

/-- Helper: trace of pure-local PCs. -/
noncomputable def purePcs (pcs : List (BitVec 32)) : List (BitVec 32 × BioIoOp) :=
  pcs.map (·, .pure)

/-- Monotonicity of `IoStepMatches` in the postcondition `M`. -/
theorem ioStepMatches_mono {cid : CoreId} {op : BioIoOp} {c : BioCoreState} {sh : BioSharedState}
    {M M' : BioCoreState → Imem → Prop} (h : IoStepMatches cid op c sh M)
    (himp : ∀ c' im', M c' im' → M' c' im') : IoStepMatches cid op c sh M' := by
  cases op <;> dsimp only [IoStepMatches] at h ⊢
  · intro env
    obtain ⟨c', im', hs, hag, hm⟩ := h env
    exact ⟨c', im', hs, hag, himp c' im' hm⟩
  · intro env
    obtain ⟨c', hs, hm⟩ := h env
    exact ⟨c', hs, himp c' _ hm⟩
  · refine ⟨h.1, fun hw env => ?_⟩
    obtain ⟨c', hs, hm⟩ := h.2 hw env
    exact ⟨c', hs, himp c' _ hm⟩
  · refine ⟨h.1, fun hw env => ?_⟩
    obtain ⟨c', v, hs, hm⟩ := h.2 hw env
    exact ⟨c', v, hs, himp c' _ hm⟩
  · refine ⟨h.1, fun rest hent env => ?_⟩
    obtain ⟨c', hs, hm⟩ := h.2 rest hent env
    exact ⟨c', hs, himp c' _ hm⟩
  · intro env
    obtain ⟨c', hs, hm⟩ := h env
    exact ⟨c', hs, himp c' _ hm⟩
  · intro env
    obtain ⟨c', hs, hm⟩ := h env
    exact ⟨c', hs, himp c' _ hm⟩
  · refine ⟨h.1, fun hne env => ?_⟩
    obtain ⟨c', hs, hm⟩ := h.2 hne env
    exact ⟨c', hs, himp c' _ hm⟩
  · intro env
    exact ⟨(h env).1, himp _ _ (h env).2⟩

/-- Eliminate an existential witness on the precondition of `CoreIoExec`. -/
theorem coreIoExec_exists_left {α : Type} {cid : CoreId} {tr : List (BitVec 32 × BioIoOp)}
    {P : α → BioCoreState → Imem → Prop} {Q : BioCoreState → Imem → Prop}
    (h : ∀ a, CoreIoExec cid tr (P a) Q) :
    CoreIoExec cid tr (fun c im => ∃ a, P a c im) Q := by
  induction tr generalizing P with
  | nil =>
    exact .nil fun c im ⟨a, hpa⟩ => by
      cases h a with
      | nil hPQ => exact hPQ c im hpa
  | cons hd rest ih =>
    have hstep : ∀ a, ∃ M, (∀ c im sh, P a c im → sh.imems.get cid = im →
        c.pc = hd.1 ∧ c.trapped = false ∧ NoQuantumAccess cid c sh ∧
        NoGpioAccess cid c sh ∧ IoStepMatches cid hd.2 c sh M) ∧
        CoreIoExec cid rest M Q := fun a => by
      cases h a with
      | step hs hrest => exact ⟨_, hs, hrest⟩
    let M : α → BioCoreState → Imem → Prop := fun a => Classical.choose (hstep a)
    have hMs : ∀ a, ∀ c im sh, P a c im → sh.imems.get cid = im →
        c.pc = hd.1 ∧ c.trapped = false ∧ NoQuantumAccess cid c sh ∧
        NoGpioAccess cid c sh ∧ IoStepMatches cid hd.2 c sh (M a) :=
      fun a => (Classical.choose_spec (hstep a)).1
    have hMr : ∀ a, CoreIoExec cid rest (M a) Q :=
      fun a => (Classical.choose_spec (hstep a)).2
    exact .step (fun c im sh ⟨a, hpa⟩ him => by
      obtain ⟨h1, h2, h3, h4, h5⟩ := hMs a c im sh hpa him
      exact ⟨h1, h2, h3, h4, ioStepMatches_mono h5 fun c' im' hm => ⟨a, hm⟩⟩) (ih hMr)

/-- Push/pop FIFO IDs for Core 0 (`push=1 (x17), pop=0 (x16)`) and Core 1 (`push=0, pop=1`). -/
def c01Fifos (c : Fin 3) : FifoId × FifoId :=
  if c.val = 0 then (⟨1, by decide⟩, ⟨0, by decide⟩) else (⟨0, by decide⟩, ⟨1, by decide⟩)

/-- Exact IO trace of one `SUB_BA_FIFO_STEP` starting at `pc` (`0x36` or `0x4e`). -/
noncomputable def subBaFifoStepTr (pc : Nat) (pushFid popFid : FifoId) (loc rem : BitVec 32) :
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

/-- Exact IO trace of `fe_sub_ba_fifo` (`0x0008 -> ret`) on Core 0 or Core 1. -/
noncomputable def feSubBaFifoTr (pushFid popFid : FifoId) (loc rem : List (BitVec 32)) :
    List (BitVec 32 × BioIoOp) :=
  match loc, rem with
  | [a0, a1, a2, a3, a4, a5, a6, a7], [b0, b1, b2, b3, b4, b5, b6, b7] =>
    let tail := pureOffsTrace 0 [0x66, 0x68, 0x6a, 0x6c]
    [(0x08#32, .pure), (0x0a#32, .fifoPush pushFid a7), (0x0c#32, .fifoPop popFid b7)] ++
    pureOffsTrace 0
      [0x0e, 0x10, 0x14, 0x16, 0x18, 0x1c, 0x1e, 0x20, 0x24, 0x28, 0x2c, 0x2e, 0x30, 0x34] ++
    subBaFifoStepTr 0x4e pushFid popFid a0 b0 ++ tail ++
    subBaFifoStepTr 0x36 pushFid popFid a1 b1 ++
    subBaFifoStepTr 0x4e pushFid popFid a2 b2 ++ tail ++
    subBaFifoStepTr 0x36 pushFid popFid a3 b3 ++
    subBaFifoStepTr 0x4e pushFid popFid a4 b4 ++ tail ++
    subBaFifoStepTr 0x36 pushFid popFid a5 b5 ++
    subBaFifoStepTr 0x4e pushFid popFid a6 b6 ++ tail ++
    pureOffsTrace 0 [0x6e, 0x70, 0x74, 0x76, 0x78]
  | _, _ => []

/-- Exact IO trace of one `ADD_FIFO_STEP_A` (`pc = 0xa8`). -/
noncomputable def addFifoStepATr (pushFid popFid : FifoId) (loc rem : BitVec 32) :
    List (BitVec 32 × BioIoOp) :=
  [(0xa8#32, .pure), (0xaa#32, .fifoPush pushFid loc), (0xac#32, .fifoPop popFid rem)] ++
  pureOffsTrace 0 [0xae, 0xb0, 0xb4, 0xb6, 0xb8, 0xbc]

/-- Exact IO trace of one `ADD_FIFO_STEP_B` (`pc = 0xbe`). -/
noncomputable def addFifoStepBTr (pushFid popFid : FifoId) (loc rem : BitVec 32) :
    List (BitVec 32 × BioIoOp) :=
  [(0xbe#32, .pure), (0xc0#32, .fifoPush pushFid loc), (0xc2#32, .fifoPop popFid rem)] ++
  pureOffsTrace 0 [0xc4, 0xc6, 0xc8, 0xcc, 0xd0, 0xd2]

/-- Exact IO trace of `fe_add_fifo` (`0x007c -> ret`) on Core 0 or Core 1. -/
noncomputable def feAddFifoTr (pushFid popFid : FifoId) (loc rem : List (BitVec 32)) :
    List (BitVec 32 × BioIoOp) :=
  match loc, rem with
  | [a0, a1, a2, a3, a4, a5, a6, a7], [b0, b1, b2, b3, b4, b5, b6, b7] =>
    let tail := pureOffsTrace 0 [0xd4, 0xd6, 0xd8, 0xda]
    [(0x7c#32, .pure), (0x7e#32, .fifoPush pushFid a7), (0x80#32, .fifoPop popFid b7)] ++
    pureOffsTrace 0
      [0x82, 0x84, 0x88, 0x8c, 0x90, 0x92, 0x94, 0x98, 0x9c, 0x9e, 0xa0, 0xa2, 0xa4] ++
    addFifoStepBTr pushFid popFid a0 b0 ++ tail ++
    addFifoStepATr pushFid popFid a1 b1 ++
    addFifoStepBTr pushFid popFid a2 b2 ++ tail ++
    addFifoStepATr pushFid popFid a3 b3 ++
    addFifoStepBTr pushFid popFid a4 b4 ++ tail ++
    addFifoStepATr pushFid popFid a5 b5 ++
    addFifoStepBTr pushFid popFid a6 b6 ++ tail ++
    pureOffsTrace 0 [0xdc, 0xde, 0x74, 0x76, 0x78]
  | _, _ => []

/-- Exact IO trace of one loop step of Core 0's `fe_sub_s_fifo` (`0x106..0x120`). -/
noncomputable def subSFifoStepTr (s : BitVec 32) : List (BitVec 32 × BioIoOp) :=
  [(0x106#32, .pure), (0x108#32, .pure), (0x10c#32, .fifoPop ⟨2, by decide⟩ s)] ++
  pureOffsTrace 0 [0x10e, 0x110, 0x114, 0x116, 0x118, 0x11a, 0x11c, 0x11e, 0x120]

/-- Exact IO trace of Core 0's `fe_sub_s_fifo` (`0x00e0 -> ret`), popping `S[7], S[0..6]` from
`x18` (FIFO 2). -/
noncomputable def feSubSFifoTr (sVals : List (BitVec 32)) : List (BitVec 32 × BioIoOp) :=
  match sVals with
  | [s0, s1, s2, s3, s4, s5, s6, s7] =>
    [(0xe0#32, .pure), (0xe2#32, .fifoPop ⟨2, by decide⟩ s7)] ++
    pureOffsTrace 0 [0xe4, 0xe8, 0xea, 0xec, 0xf0, 0xf2, 0xf4, 0xf8, 0xfc, 0x100, 0x104] ++
    ([s0, s1, s2, s3, s4, s5, s6].map subSFifoStepTr).flatten ++
    pureOffsTrace 0 [0x122, 0x124, 0x126, 0x74, 0x76, 0x78]
  | _ => []

/-- Exact pure-PC IO trace of Core 2's `fe_dbl` in memory mode (`a1 ≠ 0`, `0x0008 -> ret`). -/
noncomputable def feDblMemTr : List (BitVec 32 × BioIoOp) :=
  let body := [0x24, 0x26, 0x28, 0x2a, 0x2c, 0x2e, 0x30, 0x34, 0x36, 0x38, 0x3a, 0x3c]
  pureOffsTrace 0 ([0x08, 0x0a, 0x0c, 0x10, 0x12, 0x16, 0x1a, 0x1c, 0x1e, 0x20, 0x22] ++
    (List.replicate 7 body).flatten ++ [0x3e, 0x40, 0x42, 0x44])

/-- Exact IO trace of one FIFO loop step of Core 2's `fe_dbl` (`0x48..0x5e`). -/
noncomputable def feDblFifoStepTr (v : BitVec 32) : List (BitVec 32 × BioIoOp) :=
  [(0x48#32, .fifoPop ⟨3, by decide⟩ v)] ++
  pureOffsTrace 0 [0x4a, 0x4c, 0x4e, 0x50, 0x52, 0x54, 0x58, 0x5a, 0x5c, 0x5e]

/-- Exact IO trace of Core 2's `fe_dbl` in FIFO `x19` mode (`a1 = 0`, `0x0008 -> ret`), popping
`xs[7], xs[0..6]` from `x19` (FIFO 3). -/
noncomputable def feDblFifoTr (xs : List (BitVec 32)) : List (BitVec 32 × BioIoOp) :=
  match xs with
  | [x0, x1, x2, x3, x4, x5, x6, x7] =>
    [(0x08#32, .pure), (0x0e#32, .fifoPop ⟨3, by decide⟩ x7)] ++
    pureOffsTrace 0 [0x10, 0x12, 0x16, 0x1a, 0x1c, 0x1e, 0x20] ++
    ([x0, x1, x2, x3, x4, x5, x6].map feDblFifoStepTr).flatten ++
    pureOffsTrace 0 [0x60, 0x3e, 0x40, 0x42, 0x44]
  | _ => []

theorem feSubBaFifoTr_pcs (pushFid popFid : FifoId) (loc rem : List (BitVec 32))
    (hl : loc.length = 8) (hr : rem.length = 8) :
    (feSubBaFifoTr pushFid popFid loc rem).map Prod.fst =
      (feSubBaFifoTr pushFid popFid (List.replicate 8 0#32)
        (List.replicate 8 0#32)).map Prod.fst := by
  rcases loc with
    _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try cases hl
  rcases rem with
    _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try cases hr
  simp only [feSubBaFifoTr, subBaFifoStepTr, pureOffsTrace, List.replicate, List.map_append,
    List.map_cons, List.map_nil]

theorem feAddFifoTr_pcs (pushFid popFid : FifoId) (loc rem : List (BitVec 32))
    (hl : loc.length = 8) (hr : rem.length = 8) :
    (feAddFifoTr pushFid popFid loc rem).map Prod.fst =
      (feAddFifoTr pushFid popFid (List.replicate 8 0#32)
        (List.replicate 8 0#32)).map Prod.fst := by
  rcases loc with
    _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try cases hl
  rcases rem with
    _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try cases hr
  simp only [feAddFifoTr, addFifoStepATr, addFifoStepBTr, pureOffsTrace, List.replicate,
    List.map_append, List.map_cons, List.map_nil]

theorem feSubSFifoTr_pcs (sVals : List (BitVec 32)) (hs : sVals.length = 8) :
    (feSubSFifoTr sVals).map Prod.fst =
      (feSubSFifoTr (List.replicate 8 0#32)).map Prod.fst := by
  rcases sVals with
    _ | ⟨s0, _ | ⟨s1, _ | ⟨s2, _ | ⟨s3, _ | ⟨s4, _ | ⟨s5, _ | ⟨s6, _ | ⟨s7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try cases hs
  simp only [feSubSFifoTr, subSFifoStepTr, pureOffsTrace, List.replicate, List.map_append,
    List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil]

theorem feDblFifoTr_pcs (xs : List (BitVec 32)) (hx : xs.length = 8) :
    (feDblFifoTr xs).map Prod.fst =
      (feDblFifoTr (List.replicate 8 0#32)).map Prod.fst := by
  rcases xs with
    _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | ⟨x6, _ | ⟨x7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try cases hx
  simp only [feDblFifoTr, feDblFifoStepTr, pureOffsTrace, List.replicate, List.map_append,
    List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil]

end

/-! ## 2. Pure BitVec & Memory Helpers -/

private theorem pfAddStep_hw_eq_A (loc rem cin : BitVec 32) :
    let s1 := rem + cin
    let c1 : BitVec 32 := if s1.ult cin then 1#32 else 0#32
    let s2 := loc + s1
    let c2 : BitVec 32 := if s2.ult s1 then 1#32 else 0#32
    (s2, c2 + c1) = pfAddStepA loc rem cin ∧
    (s2, c1 + c2) = pfAddStepA loc rem cin := by
  have h1 := X25519_1Bio.bv32_add_carry_eq rem cin
  have h2 := X25519_1Bio.bv32_add_carry_eq loc (rem + cin)
  have hA := bv32_add3_step loc rem cin
  dsimp only at hA
  have hs : loc + (rem + cin) = loc + rem + cin := (BitVec.add_assoc loc rem cin).symm
  have hb1 : (if (rem + cin).ult cin then (1#32 : BitVec 32) else 0#32).toNat =
      if (rem + cin).ult cin then 1 else 0 := by split <;> rfl
  have hb2 : (if (loc + (rem + cin)).ult (rem + cin) then (1#32 : BitVec 32) else 0#32).toNat =
      if (loc + (rem + cin)).ult (rem + cin) then 1 else 0 := by split <;> rfl
  have hsum : ((if (loc + (rem + cin)).ult (rem + cin) then (1#32 : BitVec 32) else 0#32) +
      if (rem + cin).ult cin then 1#32 else 0#32).toNat =
      (if (loc + (rem + cin)).ult (rem + cin) then 1 else 0) +
      (if (rem + cin).ult cin then 1 else 0) := by
    rw [BitVec.toNat_add, hb1, hb2]
    split <;> split <;> decide
  have hcEq : ((if (loc + (rem + cin)).ult (rem + cin) then (1#32 : BitVec 32) else 0#32) +
      if (rem + cin).ult cin then 1#32 else 0#32) =
      ((if (loc + rem + cin).ult cin then (1#32 : BitVec 32) else 0#32) +
      if (loc + rem).ult rem then 1#32 else 0#32) := by
    apply BitVec.eq_of_toNat_eq
    have hA2 := hA.2.2
    rw [← hs] at hA2
    omega
  exact ⟨(by
    unfold pfAddStepA
    exact Prod.ext hs hcEq),
    (by
      unfold pfAddStepA
      exact Prod.ext hs ((BitVec.add_comm _ _).trans hcEq))⟩

private theorem pfAddStepA_eq_B (a b cin : BitVec 32) :
    pfAddStepA a b cin = pfAddStepB a b cin := by
  have hA := bv32_add3_step a b cin
  have hB := bv32_add3_step_comm a b cin
  dsimp only at hA hB
  have hs : a + b + cin = a + cin + b := by
    rw [BitVec.add_assoc, BitVec.add_comm b cin, ← BitVec.add_assoc]
  unfold pfAddStepA pfAddStepB
  refine Prod.ext hs (BitVec.eq_of_toNat_eq ?_)
  dsimp only
  have h1 := hA.2.2
  have h2 := hB.2.2
  have hst := congrArg BitVec.toNat hs
  omega

public theorem readWord_at_k {im : Imem} {base : BitVec 32} {ws : List (BitVec 32)}
    (hread : readWords im base 8 = ws) (k : Fin 8) :
    im.readWord ((base + BitVec.ofNat 32 (4 * k.val)).extractLsb' 2 10) = ws.getD k.val 0#32 := by
  rw [← hread]
  rcases k with ⟨k, hk⟩
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => simp [readWords, BitVec.add_assoc]

private theorem writeWord_preserves_later {c : Fin 3} {im : Imem} {dst src : BitVec 32}
    (hDst : isCoreStackRange c dst 8) (hSrc : isLocalWordRange src 8)
    (hRel : dst = src ∨ rangesDisjoint dst 32 src 32)
    (k j : Nat) (hk : k < 8) (hj : j < 8) (hgt : k < j) (v : BitVec 32) :
    (im.writeWord ((dst + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10) v).readWord
      ((src + BitVec.ofNat 32 (4 * j)).extractLsb' 2 10) =
    im.readWord ((src + BitVec.ofNat 32 (4 * j)).extractLsb' 2 10) := by
  dsimp only [isCoreStackRange, isLocalWordRange, rangesDisjoint] at hDst hSrc hRel
  apply WordMem.readWord_writeWord_ne
  intro heq
  have h := congrArg BitVec.toNat heq
  have hd : (dst + BitVec.ofNat 32 (4 * k)).toNat = dst.toNat + 4 * k := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hs : (src + BitVec.ofNat 32 (4 * j)).toNat = src.toNat + 4 * j := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, hd, hs] at h
  rcases hRel with rfl | hdisj
  · omega
  · rcases hdisj with hd1 | hd2 <;> omega

public theorem im_writeWords_step (im : Imem) (base : BitVec 32) (xs : List (BitVec 32))
    (w : BitVec 32) :
    (writeWords im base xs).writeWord
      ((base + BitVec.ofNat 32 (4 * xs.length)).extractLsb' 2 10) w =
    writeWords im base (xs ++ [w]) := by
  rw [writeWords_append]
  rfl

public theorem bv32_ofNat_sub1 (n : Nat) (h1 : 1 ≤ n) (hlt : n < 2 ^ 32) :
    BitVec.ofNat 32 n + 0xffffffff#32 = BitVec.ofNat 32 (n - 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, show (0xffffffff#32 : BitVec 32).toNat = 2 ^ 32 - 1 from rfl,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

private theorem bv32_addr_step (p : BitVec 32) (a b : Nat) :
    (p + BitVec.ofNat 32 a) + BitVec.ofNat 32 b = p + BitVec.ofNat 32 (a + b) := by
  rw [BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add]

public theorem localAddr_of_range {src : BitVec 32} (hSrc : isLocalWordRange src 8) (k : Fin 8) :
    isLocalWordAddr (src + BitVec.ofNat 32 (4 * k.val)) := by
  dsimp only [isLocalWordRange] at hSrc
  have hto : (src + BitVec.ofNat 32 (4 * k.val)).toNat = src.toNat + 4 * k.val := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  exact ⟨by omega, by omega⟩

public theorem stackAddr_of_range {c : Fin 3} {dst : BitVec 32} (hDst : isCoreStackRange c dst 8)
    (k : Fin 8) : isCoreStackAddr c (dst + BitVec.ofNat 32 (4 * k.val)) := by
  dsimp only [isCoreStackRange] at hDst
  have hto : (dst + BitVec.ofNat 32 (4 * k.val)).toNat = dst.toNat + 4 * k.val := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  exact ⟨by omega, by omega, by omega⟩

public theorem readAfter_writeWords {c : Fin 3} {im0 : Imem} {dst src : BitVec 32}
    {loc ws : List (BitVec 32)}
    (hDst : isCoreStackRange c dst 8) (hSrc : isLocalWordRange src 8)
    (hRel : dst = src ∨ rangesDisjoint dst 32 src 32)
    (hRead : readWords im0 src 8 = loc) (j : Fin 8) (hj : ws.length ≤ j.val) :
    (writeWords im0 dst ws).readWord ((src + BitVec.ofNat 32 (4 * j.val)).extractLsb' 2 10) =
      loc.getD j.val 0#32 := by
  dsimp only [isCoreStackRange, isLocalWordRange, rangesDisjoint] at hDst hSrc hRel
  have hAg := imemAgreeOutside_writeWords (im := im0) (base := dst) (ws := ws)
    (lo := dst.toNat / 4) (hi := dst.toNat / 4 + ws.length)
    hDst.2.1 (by omega) (by omega) (by omega)
  have hIdx : ((src + BitVec.ofNat 32 (4 * j.val)).extractLsb' 2 10).toNat =
      src.toNat / 4 + j.val := by
    have hto : (src + BitVec.ofNat 32 (4 * j.val)).toNat = src.toNat + 4 * j.val := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, hto]
    omega
  have hOut : ((src + BitVec.ofNat 32 (4 * j.val)).extractLsb' 2 10).toNat < dst.toNat / 4 ∨
      dst.toNat / 4 + ws.length ≤ ((src + BitVec.ofNat 32 (4 * j.val)).extractLsb' 2 10).toNat := by
    rw [hIdx]
    rcases hRel with rfl | hdisj
    · exact .inr (by omega)
    · rcases hdisj with hd1 | hd2
      · exact .inr (by omega)
      · exact .inl (by omega)
  rw [hAg _ hOut, readWord_at_k hRead j]

private theorem feSubBaFifoTr_split (pf qf : FifoId) (a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5
  b6 b7 : BitVec 32) :
    let tailTr := pureOffsTrace 0 [0x66, 0x68, 0x6a, 0x6c]
    feSubBaFifoTr pf qf [a0, a1, a2, a3, a4, a5, a6, a7] [b0, b1, b2, b3, b4, b5, b6, b7] =
      ([(0x08#32, .pure), (0x0a#32, .fifoPush pf a7), (0x0c#32, .fifoPop qf b7)] ++
        pureOffsTrace 0
          [0x0e, 0x10, 0x14, 0x16, 0x18, 0x1c, 0x1e, 0x20, 0x24, 0x28, 0x2c, 0x2e, 0x30]) ++
      ([(0x34#32, .pure)] ++
       (subBaFifoStepTr 0x4e pf qf a0 b0 ++
        (tailTr ++
         ((subBaFifoStepTr 0x36 pf qf a1 b1 ++ (subBaFifoStepTr 0x4e pf qf a2 b2 ++ tailTr)) ++
          ((subBaFifoStepTr 0x36 pf qf a3 b3 ++ (subBaFifoStepTr 0x4e pf qf a4 b4 ++ tailTr)) ++
           ((subBaFifoStepTr 0x36 pf qf a5 b5 ++ (subBaFifoStepTr 0x4e pf qf a6 b6 ++ tailTr)) ++
            (pureOffsTrace 0 [0x6e, 0x70, 0x74, 0x76] ++ [(0x78#32, .pure)]))))))) := by
  simp [feSubBaFifoTr, pureOffsTrace]

private theorem feAddFifoTr_split (pf qf : FifoId) (a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6
  b7 : BitVec 32) :
    let tailTr := pureOffsTrace 0 [0xd4, 0xd6, 0xd8, 0xda]
    feAddFifoTr pf qf [a0, a1, a2, a3, a4, a5, a6, a7] [b0, b1, b2, b3, b4, b5, b6, b7] =
      ([(0x7c#32, .pure), (0x7e#32, .fifoPush pf a7), (0x80#32, .fifoPop qf b7)] ++
        pureOffsTrace 0
          [0x82, 0x84, 0x88, 0x8c, 0x90, 0x92, 0x94, 0x98, 0x9c, 0x9e, 0xa0, 0xa2]) ++
      ([(0xa4#32, .pure)] ++
       (addFifoStepBTr pf qf a0 b0 ++
        (tailTr ++
         ((addFifoStepATr pf qf a1 b1 ++ (addFifoStepBTr pf qf a2 b2 ++ tailTr)) ++
          ((addFifoStepATr pf qf a3 b3 ++ (addFifoStepBTr pf qf a4 b4 ++ tailTr)) ++
           ((addFifoStepATr pf qf a5 b5 ++ (addFifoStepBTr pf qf a6 b6 ++ tailTr)) ++
            ([(0xdc#32, .pure)] ++
             ([(0xde#32, .pure)] ++
              ([(0x74#32, .pure), (0x76#32, .pure)] ++ [(0x78#32, .pure)]))))))))) := by
  simp [feAddFifoTr, pureOffsTrace]

/-! ## 3. Shared `fe_sub_ba_fifo` (Cores 0 & 1, `0x0008 -> ret`) -/

private noncomputable def subBaProlOps (pushFid popFid : FifoId) : List (Nat × MiniOp × Nat) :=
  [(0x08, .lw .x14 .x11 28, 2),
   (0x0a, .fifoPush pushFid .x14, 2),
   (0x0c, .fifoPop .x13 popFid, 2),
   (0x0e, .imm .addi .x9 .x0 19, 2),
   (0x10, .bin .sltu .x8 .x13 .x14, 4),
   (0x14, .bin .sub .x13 .x13 .x14, 2),
   (0x16, .imm .slli .x8 .x8 1, 2),
   (0x18, .imm .srli .x14 .x13 31, 4),
   (0x1c, .bin .sub .x8 .x8 .x14, 2),
   (0x1e, .imm .addi .x8 .x8 1, 2),
   (0x20, .bin .mul .x8 .x8 .x9, 4),
   (0x24, .imm .lui .x5 .x0 524288, 4),
   (0x28, .bin .or .x5 .x5 .x13, 4),
   (0x2c, .imm .addi .x10 .x10 (-4), 2),
   (0x2e, .imm .addi .x11 .x11 (-4), 2),
   (0x30, .imm .addi .x15 .x0 4, 4)]

private noncomputable def subBaStepOps (pc : Nat) (ofs : Int64) (pushFid popFid : FifoId) :
    List (Nat × MiniOp × Nat) :=
  [(pc,      .lw .x14 .x11 ofs, 2),
   (pc + 2,  .fifoPush pushFid .x14, 2),
   (pc + 4,  .fifoPop .x13 popFid, 2),
   (pc + 6,  .bin .sltu .x9 .x13 .x8, 4),
   (pc + 10, .bin .sub .x13 .x13 .x8, 4),
   (pc + 14, .bin .sltu .x8 .x13 .x14, 4),
   (pc + 18, .bin .sub .x13 .x13 .x14, 2),
   (pc + 20, .sw .x13 .x10 ofs, 2),
   (pc + 22, .bin .add .x8 .x8 .x9, 2)]

private noncomputable def subBaTailOps : List (Nat × MiniOp × Nat) :=
  [(0x66, .imm .addi .x10 .x10 8, 2),
   (0x68, .imm .addi .x11 .x11 8, 2),
   (0x6a, .imm .addi .x15 .x15 (-1), 2)]

private noncomputable def subBaEpiOps : List (Nat × MiniOp × Nat) :=
  [(0x6e, .bin .add .x15 .x0 .x5, 2),
   (0x70, .bin .sub .x15 .x15 .x8, 4),
   (0x74, .sw .x15 .x10 0, 2),
   (0x76, .imm .addi .x10 .x10 (-28), 2)]

private theorem feSubBaFifo_dec (c : Fin 3) (hc : c.val = 0 ∨ c.val = 1) :
    decodeSLBlock c 0x08 16 = some (subBaProlOps (c01Fifos c).1 (c01Fifos c).2) ∧
    checkJalAt c 0x34 .x0 26 2 = true ∧
    decodeSLBlock c 0x36 9 = some (subBaStepOps 0x36 0 (c01Fifos c).1 (c01Fifos c).2) ∧
    decodeSLBlock c 0x4e 9 = some (subBaStepOps 0x4e 4 (c01Fifos c).1 (c01Fifos c).2) ∧
    decodeSLBlock c 0x66 3 = some subBaTailOps ∧
    checkBranchAt c 0x6c 1 .x15 .x0 (-54) 2 = true ∧
    decodeSLBlock c 0x6e 4 = some subBaEpiOps ∧
    checkRetAt c 0x78 = true := by
  have h01 : c = ⟨0, by decide⟩ ∨ c = ⟨1, by decide⟩ := by
    rcases c with ⟨n, hn⟩
    rcases hc with rfl | rfl
    · exact .inl rfl
    · exact .inr rfl
  rcases h01 with rfl | rfl
  · dsimp only [c01Fifos]
    exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · dsimp only [c01Fifos]
    exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem subBaStep_exec (c : Fin 3) (hc : c.val = 0 ∨ c.val = 1)
    (pc : Nat) (ofs : Int64) (st : BioCoreState) (im : Imem) (loc rem : BitVec 32)
    (hstep : (pc = 0x36 ∧ ofs = 0) ∨ (pc = 0x4e ∧ ofs = 4))
    (hSrc : isLocalWordAddr (st.regs.X11 + ofs.toBitVec.setWidth 32))
    (hDst : isCoreStackAddr c (st.regs.X10 + ofs.toBitVec.setWidth 32))
    (hRead : im.readWord ((st.regs.X11 + ofs.toBitVec.setWidth 32).extractLsb' 2 10) = loc)
    (hload : coreImemLoaded c im) (hnt : st.trapped = false) (hnp : st.pendingWb = none)
    (hpc : st.pc = BitVec.ofNat 32 pc) :
    let (pf, qf) := c01Fifos c
    let (outW, bor') := pfSubStepE rem loc st.regs.X8
    CoreIoExec (activeCoreId c) (subBaFifoStepTr pc pf qf loc rem)
      (fun s m => s = st ∧ m = im)
      (fun s m =>
        m = im.writeWord ((st.regs.X10 + ofs.toBitVec.setWidth 32).extractLsb' 2 10) outW ∧
        coreImemLoaded c m ∧ s.trapped = false ∧ s.pendingWb = none ∧
        s.pc = BitVec.ofNat 32 (pc + 24) ∧
        s.regs.X1 = st.regs.X1 ∧ s.regs.X2 = st.regs.X2 ∧ s.regs.X3 = st.regs.X3 ∧
        s.regs.X4 = st.regs.X4 ∧ s.regs.X5 = st.regs.X5 ∧ s.regs.X6 = st.regs.X6 ∧
        s.regs.X7 = st.regs.X7 ∧ s.regs.X10 = st.regs.X10 ∧ s.regs.X11 = st.regs.X11 ∧
        s.regs.X12 = st.regs.X12 ∧ s.regs.X15 = st.regs.X15 ∧
        s.gpioMask = st.gpioMask ∧ s.eventMask = st.eventMask ∧
        s.regs.X8 = bor') := by
  have hdec := feSubBaFifo_dec c hc
  rcases hstep with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals
    have hBlk := coreIoExec_of_slBlock c _ 9 _ st im [rem]
      (by first | exact hdec.2.2.1 | exact hdec.2.2.2.1) hload hnt hnp hpc
      (by
        dsimp only [subBaStepOps, SLBlockPre, MiniPre, execMini, X25519_1Bio.getSReg,
          X25519_1Bio.setSReg, BioRegs.get, BioRegs.set, evalBinOp3, evalImmOp3]
        exact ⟨hSrc, trivial, List.cons_ne_nil _ _, trivial, trivial, trivial, trivial, hDst,
          trivial, trivial⟩)
    dsimp only [subBaStepOps, evalSLBlock, execMini, evalBinOp3, evalImmOp3,
      X25519_1Bio.getSReg, X25519_1Bio.setSReg, BioRegs.get, BioRegs.set,
      List.headD, List.tail] at hBlk
    rw [hRead] at hBlk
    refine hBlk.conseq (fun _ _ h => h) fun s m ⟨hs, hm, hld', hnt', hnp'⟩ => ?_
    subst hs
    subst hm
    exact ⟨rfl, hld', hnt', hnp', (by
      dsimp only
      rw [hpc]
      decide), rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem subBaTail_exec (c : Fin 3) (hc : c.val = 0 ∨ c.val = 1)
    (st : BioCoreState) (im : Imem) (cnt : Nat) (hcnt : 1 ≤ cnt ∧ cnt ≤ 4)
    (hload : coreImemLoaded c im) (hnt : st.trapped = false) (hnp : st.pendingWb = none)
    (hpc : st.pc = 0x66#32) (hx15 : st.regs.X15 = BitVec.ofNat 32 cnt) :
    CoreIoExec (activeCoreId c) (pureOffsTrace 0 [0x66, 0x68, 0x6a, 0x6c])
      (fun s m => s = st ∧ m = im)
      (fun s m =>
        m = im ∧ coreImemLoaded c m ∧ s.trapped = false ∧ s.pendingWb = none ∧
        s.pc = (if cnt = 1 then 0x6e#32 else 0x36#32) ∧
        s.regs.X1 = st.regs.X1 ∧ s.regs.X2 = st.regs.X2 ∧ s.regs.X3 = st.regs.X3 ∧
        s.regs.X4 = st.regs.X4 ∧ s.regs.X5 = st.regs.X5 ∧ s.regs.X6 = st.regs.X6 ∧
        s.regs.X7 = st.regs.X7 ∧ s.regs.X8 = st.regs.X8 ∧
        s.regs.X10 = st.regs.X10 + 8#32 ∧ s.regs.X11 = st.regs.X11 + 8#32 ∧
        s.regs.X12 = st.regs.X12 ∧ s.regs.X15 = BitVec.ofNat 32 (cnt - 1) ∧
        s.gpioMask = st.gpioMask ∧ s.eventMask = st.eventMask) := by
  have hBlk := coreIoExec_of_slBlock c 0x66 3 subBaTailOps st im []
    (feSubBaFifo_dec c hc).2.2.2.2.1 hload hnt hnp hpc
    (by
      dsimp [subBaTailOps, SLBlockPre, MiniPre, execMini]
      exact ⟨trivial, trivial, trivial, trivial⟩)
  dsimp only [subBaTailOps, evalSLBlock, execMini, evalImmOp3,
    X25519_1Bio.getSReg, X25519_1Bio.setSReg, BioRegs.get, BioRegs.set] at hBlk
  simp only [show (8 : Int64).toBitVec.setWidth 32 = 8#32 by decide,
    show (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 by decide] at hBlk
  have hTr : pureOffsTrace 0 [0x66, 0x68, 0x6a, 0x6c] =
      [(0x66#32, .pure), (0x68#32, .pure), (0x6a#32, .pure)] ++ [(0x6c#32, .pure)] := rfl
  rw [hTr]
  refine hBlk.bind fun s1 m1 ⟨hs1, hm1, hld1, hnt1, hnp1⟩ => ?_
  subst hs1
  subst hm1
  have hpc1 : st.pc + 2#32 + 2#32 + 2#32 = 0x6c#32 := by
    rw [hpc]
    decide
  have hSub : st.regs.X15 + 0xffffffff#32 = BitVec.ofNat 32 (cnt - 1) := by
    rw [hx15]
    exact bv32_ofNat_sub1 cnt hcnt.1 (by omega)
  have hBr := coreIoExec_branch c 0x6c 1 .x15 .x0 (-54) 2 0x36#32 0x6e#32 _ m1
    (feSubBaFifo_dec c hc).2.2.2.2.2.1 (by decide) (by decide) hld1 hnt1 hnp1 hpc1
  refine hBr.conseq (fun _ _ h => h) fun s2 m2 ⟨hs2, hm2, hld2, hnt2, hnp2⟩ => ?_
  subst hs2
  subst hm2
  dsimp only [branchTaken, X25519_1Bio.getSReg, BioRegs.get]
  rw [hSub]
  have hpcCond : (if (BitVec.ofNat 32 (cnt - 1) != 0#32) = true then 0x36#32 else 0x6e#32) =
      if cnt = 1 then 0x6e#32 else 0x36#32 := by
    rcases (by omega : cnt = 1 ∨ cnt = 2 ∨ cnt = 3 ∨ cnt = 4) with rfl | rfl | rfl | rfl <;> decide
  exact ⟨rfl, hld2, hnt2, hnp2, hpcCond, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl⟩

private theorem subBaPair_exec (c : Fin 3) (hc : c.val = 0 ∨ c.val = 1)
    (st : BioCoreState) (im : Imem) (cnt : Nat) (hcnt : 1 ≤ cnt ∧ cnt ≤ 3)
    (a0 b0 a1 b1 : BitVec 32)
    (hS0 : isLocalWordAddr st.regs.X11) (hS1 : isLocalWordAddr (st.regs.X11 + 4#32))
    (hD0 : isCoreStackAddr c st.regs.X10) (hD1 : isCoreStackAddr c (st.regs.X10 + 4#32))
    (hR0 : im.readWord (st.regs.X11.extractLsb' 2 10) = a0)
    (hR1 : (im.writeWord (st.regs.X10.extractLsb' 2 10) (pfSubStepE b0 a0 st.regs.X8).1).readWord
      ((st.regs.X11 + 4#32).extractLsb' 2 10) = a1)
    (hload : coreImemLoaded c im) (hnt : st.trapped = false) (hnp : st.pendingWb = none)
    (hpc : st.pc = 0x36#32) (hx15 : st.regs.X15 = BitVec.ofNat 32 cnt) :
    let (pf, qf) := c01Fifos c
    let r0 := pfSubStepE b0 a0 st.regs.X8
    let r1 := pfSubStepE b1 a1 r0.2
    CoreIoExec (activeCoreId c)
      (subBaFifoStepTr 0x36 pf qf a0 b0 ++
       (subBaFifoStepTr 0x4e pf qf a1 b1 ++ pureOffsTrace 0 [0x66, 0x68, 0x6a, 0x6c]))
      (fun s m => s = st ∧ m = im)
      (fun s m =>
        m = (im.writeWord (st.regs.X10.extractLsb' 2 10) r0.1).writeWord
          ((st.regs.X10 + 4#32).extractLsb' 2 10) r1.1 ∧
        coreImemLoaded c m ∧ s.trapped = false ∧ s.pendingWb = none ∧
        s.pc = (if cnt = 1 then 0x6e#32 else 0x36#32) ∧
        s.regs.X1 = st.regs.X1 ∧ s.regs.X2 = st.regs.X2 ∧ s.regs.X3 = st.regs.X3 ∧
        s.regs.X4 = st.regs.X4 ∧ s.regs.X5 = st.regs.X5 ∧ s.regs.X6 = st.regs.X6 ∧
        s.regs.X7 = st.regs.X7 ∧ s.regs.X8 = r1.2 ∧
        s.regs.X10 = st.regs.X10 + 8#32 ∧ s.regs.X11 = st.regs.X11 + 8#32 ∧
        s.regs.X12 = st.regs.X12 ∧ s.regs.X15 = BitVec.ofNat 32 (cnt - 1) ∧
        s.gpioMask = st.gpioMask ∧ s.eventMask = st.eventMask) := by
  have h0 : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
  have h4 : (4 : Int64).toBitVec.setWidth 32 = 4#32 := by decide
  have hA := subBaStep_exec c hc 0x36 0 st im a0 b0 (.inl ⟨rfl, rfl⟩)
    (by simpa [h0] using hS0) (by simpa [h0] using hD0) (by simpa [h0] using hR0)
    hload hnt hnp hpc
  refine hA.bind fun s1 m1 h1 => ?_
  rcases h1 with ⟨hm1, hld1, hnt1, hnp1, hpc1, h1_1, h2_1, h3_1, h4_1, h5_1, h6_1, h7_1,
    h10_1, h11_1, h12_1, h15_1, h26_1, h27_1, h8_1⟩
  simp only [h0, BitVec.add_zero] at hm1
  have hB := subBaStep_exec c hc 0x4e 4 s1 m1 a1 b1 (.inr ⟨rfl, rfl⟩)
    (by
      rw [h4, h11_1]
      exact hS1) (by
        rw [h4, h10_1]
        exact hD1)
    (by
      rw [h4, h11_1, hm1]
      exact hR1) hld1 hnt1 hnp1 hpc1
  refine hB.bind fun s2 m2 h2 => ?_
  rcases h2 with ⟨hm2, hld2, hnt2, hnp2, hpc2, h1_2, h2_2, h3_2, h4_2, h5_2, h6_2, h7_2,
    h10_2, h11_2, h12_2, h15_2, h26_2, h27_2, h8_2⟩
  rw [h4, h10_1, hm1, h8_1] at hm2
  rw [h8_1] at h8_2
  have hT := subBaTail_exec c hc s2 m2 cnt (by omega) hld2 hnt2 hnp2 hpc2 (by rw [h15_2, h15_1,
    hx15])
  refine hT.conseq (fun _ _ h => h) fun s3 m3 h3 => ?_
  rcases h3 with ⟨hm3, hld3, hnt3, hnp3, hpc3, h1_3, h2_3, h3_3, h4_3, h5_3, h6_3, h7_3,
    h8_3, h10_3, h11_3, h12_3, h15_3, h26_3, h27_3⟩
  exact ⟨hm3.trans hm2, hld3, hnt3, hnp3, hpc3,
    h1_3.trans (h1_2.trans h1_1), h2_3.trans (h2_2.trans h2_1), h3_3.trans (h3_2.trans h3_1),
    h4_3.trans (h4_2.trans h4_1), h5_3.trans (h5_2.trans h5_1), h6_3.trans (h6_2.trans h6_1),
    h7_3.trans (h7_2.trans h7_1), h8_3.trans h8_2,
    by rw [h10_3, h10_2, h10_1], by rw [h11_3, h11_2, h11_1],
    h12_3.trans (h12_2.trans h12_1), h15_3,
    h26_3.trans (h26_2.trans h26_1), h27_3.trans (h27_2.trans h27_1)⟩

@[expose] public section

/-- Exact zero-Kraken-TCB `CoreIoExec` specification of shared `fe_sub_ba_fifo` (`0x0008 -> ret`)
for BOTH Core 0 and Core 1 (`out = pfSub8 rem loc = remote - local mod p25519`, in-place safe!). -/
theorem fe_sub_ba_fifo_exec (c : Fin 3) (hc : c.val = 0 ∨ c.val = 1)
    (st0 : BioCoreState) (im0 : Imem) (loc rem : List (BitVec 32))
    (hloc : loc.length = 8) (hrem : rem.length = 8)
    (hDst : isCoreStackRange c st0.regs.X10 8)
    (hSrc : isLocalWordRange st0.regs.X11 8)
    (hRel : st0.regs.X10 = st0.regs.X11 ∨ rangesDisjoint st0.regs.X10 32 st0.regs.X11 32)
    (hRead : readWords im0 st0.regs.X11 8 = loc)
    (hload : coreImemLoaded c im0)
    (hnt : st0.trapped = false) (hnp : st0.pendingWb = none)
    (hpc : st0.pc = 0x08#32) :
    let (pf, qf) := c01Fifos c
    CoreIoExec (activeCoreId c) (feSubBaFifoTr pf qf loc rem)
      (fun s m => s = st0 ∧ m = im0)
      (fun s m =>
        m = writeWords im0 st0.regs.X10 (pfSub8 rem loc) ∧
        coreImemLoaded c m ∧ s.trapped = false ∧ s.pendingWb = none ∧
        s.pc = st0.regs.X1 &&& ~~~1#32 ∧
        s.regs.X1 = st0.regs.X1 ∧ s.regs.X2 = st0.regs.X2 ∧ s.regs.X3 = st0.regs.X3 ∧
        s.regs.X4 = st0.regs.X4 ∧ s.regs.X6 = st0.regs.X6 ∧ s.regs.X7 = st0.regs.X7 ∧
        s.regs.X10 = st0.regs.X10 ∧ s.regs.X12 = st0.regs.X12 ∧
        s.gpioMask = st0.gpioMask ∧ s.eventMask = st0.eventMask ∧
        readWords m st0.regs.X10 8 = pfSub8 rem loc ∧
        ((limbs32Val (readWords m st0.regs.X10 8) : Int) % (p25519 : Int)) =
          ((limbs32Val rem : Int) - (limbs32Val loc : Int)) % (p25519 : Int)) := by
  rcases loc with
    _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try cases hloc
  rcases rem with
    _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try cases hrem
  rcases st0 with ⟨pc0, ⟨y1, y2, y3, y4, y5, y6, y7, y8, y9, dst, src, y12, y13, y14, y15⟩,
    gm, em, tr, pw⟩
  dsimp only at hDst hSrc hRel hRead hnt hnp hpc ⊢
  subst tr
  subst pw
  subst pc0
  have hSrcA := localAddr_of_range hSrc
  have hDstA := stackAddr_of_range hDst
  have hReadAfter : ∀ (ws : List (BitVec 32)) (j : Fin 8), ws.length ≤ j.val →
      (writeWords im0 dst ws).readWord ((src + BitVec.ofNat 32 (4 * j.val)).extractLsb' 2 10) =
      [a0, a1, a2, a3, a4, a5, a6, a7].getD j.val 0#32 :=
    fun ws j hj => readAfter_writeWords hDst hSrc hRel hRead j hj
  let st0 : BioCoreState :=
    ⟨0x08#32, ⟨y1, y2, y3, y4, y5, y6, y7, y8, y9, dst, src, y12, y13, y14, y15⟩, gm, em, false,
      none⟩
  have hR7 : im0.readWord ((src + 28#32).extractLsb' 2 10) = a7 :=
    readWord_at_k hRead ⟨7, by decide⟩
  have hProl :=
    coreIoExec_of_slBlock c 0x08 16 _ st0 im0 [b7] (feSubBaFifo_dec c hc).1 hload rfl rfl rfl
    (by
      dsimp only [st0, subBaProlOps, SLBlockPre, MiniPre, execMini, X25519_1Bio.getSReg,
        X25519_1Bio.setSReg, BioRegs.get, BioRegs.set, evalBinOp3, evalImmOp3]
      simp only [show (28 : Int64).toBitVec.setWidth 32 = 28#32 by decide]
      exact ⟨hSrcA ⟨7, by decide⟩, trivial, List.cons_ne_nil _ _, trivial, trivial, trivial,
        trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
        trivial⟩)
  dsimp only [st0, subBaProlOps, evalSLBlock, execMini, evalBinOp3, evalImmOp3,
    X25519_1Bio.getSReg, X25519_1Bio.setSReg, BioRegs.get, BioRegs.set,
    List.headD, List.tail] at hProl
  simp only [show (28 : Int64).toBitVec.setWidth 32 = 28#32 by decide,
    show (19 : Int64).toBitVec.setWidth 32 = 19#32 by decide,
    show (1 : Int64).toBitVec.setWidth 32 = 1#32 by decide,
    show (4 : Int64).toBitVec.setWidth 32 = 4#32 by decide,
    show (-4 : Int64).toBitVec.setWidth 32 = 0xfffffffc#32 by decide,
    show (1 : Int64).toBitVec.toNat = 1 by decide,
    show (31 : Int64).toBitVec.toNat = 31 by decide,
    show (524288 : Int64).toBitVec.setWidth 32 <<< 12 = 0x80000000#32 by decide,
    show (0x08#32 : BitVec 32) + 2#32 + 2#32 + 2#32 + 2#32 + 4#32 + 2#32 + 2#32 + 4#32 + 2#32 +
      2#32 + 4#32 + 4#32 + 4#32 + 2#32 + 2#32 + 4#32 = 0x34#32 by decide,
    BitVec.zero_add, hR7] at hProl
  obtain ⟨bor0, hbor0⟩ : ∃ x,
      x = ((((if b7.ult a7 then 1#32 else 0#32) <<< 1) - (b7 - a7).ushiftRight 31) +
        1#32) * 19#32 :=
    ⟨_, rfl⟩
  obtain ⟨x5v, hx5v⟩ : ∃ x, x = (0x80000000#32 ||| (b7 - a7)) := ⟨_, rfl⟩
  rcases hr0 : pfSubStepE b0 a0 bor0 with ⟨w0, c0⟩
  rcases hr1 : pfSubStepE b1 a1 c0 with ⟨w1, c1⟩
  rcases hr2 : pfSubStepE b2 a2 c1 with ⟨w2, c2⟩
  rcases hr3 : pfSubStepE b3 a3 c2 with ⟨w3, c3⟩
  rcases hr4 : pfSubStepE b4 a4 c3 with ⟨w4, c4⟩
  rcases hr5 : pfSubStepE b5 a5 c4 with ⟨w5, c5⟩
  rcases hr6 : pfSubStepE b6 a6 c5 with ⟨w6, c6⟩
  rw [← hbor0, ← hx5v] at hProl
  rw [feSubBaFifoTr_split]
  refine hProl.bind fun sP mP ⟨hsP, hmP, hldP, hntP, hnpP⟩ => ?_
  rw [hmP] at hldP ⊢
  let stP : BioCoreState :=
    ⟨0x34#32, ⟨y1, y2, y3, y4, x5v, y6, y7, bor0, 19#32, dst + 0xfffffffc#32, src + 0xfffffffc#32,
      y12, b7 - a7, (b7 - a7).ushiftRight 31, 4#32⟩, gm, em, false, none⟩
  have hsP' : sP = stP := hsP
  subst hsP'
  have hJal := coreIoExec_jal c 0x34 .x0 26 2 0x36#32 0x4e#32 stP im0 (feSubBaFifo_dec c hc).2.1
    (by decide)
    (by decide) hldP rfl rfl rfl
  refine hJal.bind fun sJ mJ ⟨hsJ, hmJ, hldJ, hntJ, hnpJ⟩ => ?_
  rw [hmJ] at hldJ ⊢
  dsimp only [X25519_1Bio.setSReg, stP] at hsJ
  let stJ : BioCoreState :=
    ⟨0x4e#32, ⟨y1, y2, y3, y4, x5v, y6, y7, bor0, 19#32, dst + 0xfffffffc#32, src + 0xfffffffc#32,
      y12, b7 - a7, (b7 - a7).ushiftRight 31, 4#32⟩, gm, em, false, none⟩
  have hsJ' : sJ = stJ := hsJ
  subst hsJ'
  have hOff : ∀ (p : BitVec 32), p + 0xfffffffc#32 + 4#32 = p := fun p => by
    rw [BitVec.add_assoc]
    simp
  have hOff1 : ∀ (p : BitVec 32), p + 0xfffffffc#32 + 8#32 = p + 4#32 := fun p => by
    rw [BitVec.add_assoc]
    congr 1
  have hOff3 : ∀ (p : BitVec 32), p + 4#32 + 8#32 = p + 12#32 := fun p => by
    rw [BitVec.add_assoc]
    congr 1
  have hOff5 : ∀ (p : BitVec 32), p + 12#32 + 8#32 = p + 20#32 := fun p => by
    rw [BitVec.add_assoc]
    congr 1
  have hOff7 : ∀ (p : BitVec 32), p + 20#32 + 8#32 = p + 28#32 := fun p => by
    rw [BitVec.add_assoc]
    congr 1
  have hBack28 : dst + 28#32 + (-28 : Int64).toBitVec.setWidth 32 = dst := by
    rw [BitVec.add_assoc]
    simp
  have h4 : (4 : Int64).toBitVec.setWidth 32 = 4#32 := by decide
  -- Limb 0 (0x4e, ofs 4) + Tail 0 (cnt 4 -> 3)
  have hS0 := subBaStep_exec c hc 0x4e 4 stJ im0 a0 b0 (.inr ⟨rfl, rfl⟩)
    (by simpa [stJ, h4, hOff] using hSrcA ⟨0, by decide⟩)
    (by simpa [stJ, h4, hOff] using hDstA ⟨0, by decide⟩)
    (by simpa [stJ, h4, hOff, writeWords] using hReadAfter [] ⟨0, by decide⟩ (by simp))
    hldJ rfl rfl rfl
  refine hS0.bind fun s0 m0 h0 => ?_
  rcases h0 with ⟨hm0, hld0, hnt0, hnp0, hpc0, h1_0, h2_0, h3_0, h4_0, h5_0, h6_0, h7_0,
    h10_0, h11_0, h12_0, h15_0, h26_0, h27_0, h8_0⟩
  change s0.regs.X8 = (pfSubStepE b0 a0 bor0).2 at h8_0
  rw [hr0] at h8_0
  have hm0W : m0 = writeWords im0 dst [w0] := by
    change m0 = im0.writeWord ((dst + 0xfffffffc#32 +
      (4 : Int64).toBitVec.setWidth 32).extractLsb' 2 10)
      (pfSubStepE b0 a0 bor0).1 at hm0
    simpa [h4, hOff, writeWords, hr0] using hm0
  have hT0 := subBaTail_exec c hc s0 m0 4 (by omega) hld0 hnt0 hnp0 hpc0 h15_0
  refine hT0.bind fun st1 m0' ht0 => ?_
  rcases ht0 with ⟨hm0', hld1, hnt1, hnp1, hpc1, h1_1, h2_1, h3_1, h4_1, h5_1, h6_1, h7_1,
    h8_1, h10_1, h11_1, h12_1, h15_1, h26_1, h27_1⟩
  rw [hm0'] at hld1 ⊢
  rw [h10_0, hOff1] at h10_1
  rw [h11_0, hOff1] at h11_1
  rw [h8_0] at h8_1
  have hwStep : ∀ (ws : List (BitVec 32)) (w : BitVec 32) (off : BitVec 32),
      off = BitVec.ofNat 32 (4 * ws.length) →
      (writeWords im0 dst ws).writeWord ((dst + off).extractLsb' 2 10) w =
      writeWords im0 dst (ws ++ [w]) := by
    intro ws w off hoff
    rw [hoff]
    exact im_writeWords_step im0 dst ws w
  -- Pair 1: limbs 1, 2 (cnt 3 -> 2)
  have hP1 := subBaPair_exec c hc st1 m0 3 (by omega) a1 b1 a2 b2
    (by
      rw [h11_1]
      exact hSrcA ⟨1, by decide⟩)
    (by
      rw [h11_1, bv32_addr_step]
      exact hSrcA ⟨2, by decide⟩)
    (by
      rw [h10_1]
      exact hDstA ⟨1, by decide⟩)
    (by
      rw [h10_1, bv32_addr_step]
      exact hDstA ⟨2, by decide⟩)
    (by
      rw [h11_1, hm0W]
      exact hReadAfter [w0] ⟨1, by decide⟩ (by simp))
    (by
      rw [h10_1, h11_1, h8_1, hm0W, hr1, bv32_addr_step]
      rw [hwStep [w0] w1 4#32 (by simp)]
      exact hReadAfter [w0, w1] ⟨2, by decide⟩ (by simp))
    hld1 hnt1 hnp1 hpc1 h15_1
  refine hP1.bind fun st2 m2 hp1 => ?_
  rcases hp1 with ⟨hm2, hld2, hnt2, hnp2, hpc2, h1_2, h2_2, h3_2, h4_2, h5_2, h6_2, h7_2,
    h8_2, h10_2, h11_2, h12_2, h15_2, h26_2, h27_2⟩
  rw [h10_1, hOff3] at h10_2
  rw [h11_1, hOff3] at h11_2
  rw [h8_1, hr1, hr2] at h8_2
  have hm2W : m2 = writeWords im0 dst [w0, w1, w2] := by
    rw [hm2, h10_1, h8_1, hm0W, hr1, hr2]
    rw [hwStep [w0] w1 4#32 (by simp), bv32_addr_step]
    exact hwStep [w0, w1] w2 (BitVec.ofNat 32 (4 + 4)) (by simp)
  -- Pair 2: limbs 3, 4 (cnt 2 -> 1)
  have hP2 := subBaPair_exec c hc st2 m2 2 (by omega) a3 b3 a4 b4
    (by
      rw [h11_2]
      exact hSrcA ⟨3, by decide⟩)
    (by
      rw [h11_2, bv32_addr_step]
      exact hSrcA ⟨4, by decide⟩)
    (by
      rw [h10_2]
      exact hDstA ⟨3, by decide⟩)
    (by
      rw [h10_2, bv32_addr_step]
      exact hDstA ⟨4, by decide⟩)
    (by
      rw [h11_2, hm2W]
      exact hReadAfter [w0, w1, w2] ⟨3, by decide⟩ (by simp))
    (by
      rw [h10_2, h11_2, h8_2, hm2W, hr3, bv32_addr_step]
      rw [hwStep [w0, w1, w2] w3 12#32 (by simp)]
      exact hReadAfter [w0, w1, w2, w3] ⟨4, by decide⟩ (by simp))
    hld2 hnt2 hnp2 hpc2 h15_2
  refine hP2.bind fun st3 m4 hp2 => ?_
  rcases hp2 with ⟨hm4, hld4, hnt4, hnp4, hpc4, h1_4, h2_4, h3_4, h4_4, h5_4, h6_4, h7_4,
    h8_4, h10_4, h11_4, h12_4, h15_4, h26_4, h27_4⟩
  rw [h10_2, hOff5] at h10_4
  rw [h11_2, hOff5] at h11_4
  rw [h8_2, hr3, hr4] at h8_4
  have hm4W : m4 = writeWords im0 dst [w0, w1, w2, w3, w4] := by
    rw [hm4, h10_2, h8_2, hm2W, hr3, hr4]
    rw [hwStep [w0, w1, w2] w3 12#32 (by simp), bv32_addr_step]
    exact hwStep [w0, w1, w2, w3] w4 (BitVec.ofNat 32 (12 + 4)) (by simp)
  -- Pair 3: limbs 5, 6 (cnt 1 -> 0, falls through to 0x6e)
  have hP3 := subBaPair_exec c hc st3 m4 1 (by omega) a5 b5 a6 b6
    (by
      rw [h11_4]
      exact hSrcA ⟨5, by decide⟩)
    (by
      rw [h11_4, bv32_addr_step]
      exact hSrcA ⟨6, by decide⟩)
    (by
      rw [h10_4]
      exact hDstA ⟨5, by decide⟩)
    (by
      rw [h10_4, bv32_addr_step]
      exact hDstA ⟨6, by decide⟩)
    (by
      rw [h11_4, hm4W]
      exact hReadAfter [w0, w1, w2, w3, w4] ⟨5, by decide⟩ (by simp))
    (by
      rw [h10_4, h11_4, h8_4, hm4W, hr5, bv32_addr_step]
      rw [hwStep [w0, w1, w2, w3, w4] w5 20#32 (by simp)]
      exact hReadAfter [w0, w1, w2, w3, w4, w5] ⟨6, by decide⟩ (by simp))
    hld4 hnt4 hnp4 hpc4 h15_4
  refine hP3.bind fun st4 m6 hp3 => ?_
  rcases hp3 with ⟨hm6, hld6, hnt6, hnp6, hpc6, h1_6, h2_6, h3_6, h4_6, h5_6, h6_6, h7_6,
    h8_6, h10_6, _, h12_6, _, h26_6, h27_6⟩
  rw [h10_4, hOff7] at h10_6
  rw [h8_4, hr5, hr6] at h8_6
  have hm6W : m6 = writeWords im0 dst [w0, w1, w2, w3, w4, w5, w6] := by
    rw [hm6, h10_4, h8_4, hm4W, hr5, hr6]
    rw [hwStep [w0, w1, w2, w3, w4] w5 20#32 (by simp), bv32_addr_step]
    exact hwStep [w0, w1, w2, w3, w4, w5] w6 (BitVec.ofNat 32 (20 + 4)) (by simp)
  -- Epilogue (0x6e..0x76 + ret at 0x78)
  have hEpi := coreIoExec_of_slBlock c 0x6e 4 subBaEpiOps st4 m6 [] (feSubBaFifo_dec c
    hc).2.2.2.2.2.2.1
    hld6 hnt6 hnp6 hpc6
    (by
      dsimp only [subBaEpiOps, SLBlockPre, MiniPre, execMini, X25519_1Bio.getSReg,
        X25519_1Bio.setSReg, BioRegs.get, BioRegs.set, evalBinOp3, evalImmOp3]
      simp only [show (0 : Int64).toBitVec.setWidth 32 = 0#32 by decide, BitVec.add_zero, h10_6]
      exact ⟨trivial, trivial, hDstA ⟨7, by decide⟩, trivial, trivial⟩)
  dsimp only [subBaEpiOps, evalSLBlock, execMini, evalBinOp3, evalImmOp3,
    X25519_1Bio.getSReg, X25519_1Bio.setSReg, BioRegs.get, BioRegs.set] at hEpi
  simp only [show (0 : Int64).toBitVec.setWidth 32 = 0#32 by decide, BitVec.zero_add,
    BitVec.add_zero, h10_6, hBack28] at hEpi
  refine hEpi.bind fun sE mE ⟨hsE, hmE, hldE, hntE, hnpE⟩ => ?_
  subst hsE
  subst hmE
  have hpc78 : st4.pc + 2#32 + 4#32 + 2#32 + 2#32 = 0x78#32 := by
    rw [hpc6]
    decide
  have hRet := coreIoExec_ret c 0x78 _ _ (feSubBaFifo_dec c hc).2.2.2.2.2.2.2 hldE hntE hnpE hpc78
  refine hRet.conseq (fun _ _ h => h) fun sF mF ⟨hsF, hmF, hldF, hntF, hnpF⟩ => ?_
  subst hsF
  subst hmF
  have hX5 : st4.regs.X5 = x5v := by rw [h5_6, h5_4, h5_2, h5_1, h5_0]
  have hPfEq : pfSub8 [b0, b1, b2, b3, b4, b5, b6, b7] [a0, a1, a2, a3, a4, a5, a6, a7] =
      [w0, w1, w2, w3, w4, w5, w6, x5v - c6] := by
    unfold pfSub8
    dsimp only
    rw [← hbor0, ← hx5v, hr0, hr1, hr2, hr3, hr4, hr5, hr6]
  have hOutM : m6.writeWord ((dst + 28#32).extractLsb' 2 10) (st4.regs.X5 - st4.regs.X8) =
      writeWords im0 dst (pfSub8 [b0, b1, b2, b3, b4, b5, b6, b7] [a0, a1, a2, a3, a4, a5, a6,
        a7]) := by
    rw [hm6W, hX5, h8_6, hPfEq]
    exact hwStep [w0, w1, w2, w3, w4, w5, w6] (x5v - c6) 28#32 (by simp)
  have hSubMod := pfSub8_mod (a := [b0, b1, b2, b3, b4, b5, b6, b7])
    (b := [a0, a1, a2, a3, a4, a5, a6, a7]) rfl rfl
  have hReadOut : readWords (writeWords im0 dst
      (pfSub8 [b0, b1, b2, b3, b4, b5, b6, b7] [a0, a1, a2, a3, a4, a5, a6, a7])) dst 8 =
      pfSub8 [b0, b1, b2, b3, b4, b5, b6, b7] [a0, a1, a2, a3, a4, a5, a6, a7] := by
    have := readWords_writeWords_same im0 dst
      (pfSub8 [b0, b1, b2, b3, b4, b5, b6, b7] [a0, a1, a2, a3, a4, a5, a6, a7])
      hDst.2.1 (by
        rw [hSubMod.1]
        exact hDst.2.2)
    simpa [hSubMod.1] using this
  have hR1 : st4.regs.X1 = y1 := by rw [h1_6, h1_4, h1_2, h1_1, h1_0]
  have hR2 : st4.regs.X2 = y2 := by rw [h2_6, h2_4, h2_2, h2_1, h2_0]
  have hR3 : st4.regs.X3 = y3 := by rw [h3_6, h3_4, h3_2, h3_1, h3_0]
  have hR4 : st4.regs.X4 = y4 := by rw [h4_6, h4_4, h4_2, h4_1, h4_0]
  have hR6 : st4.regs.X6 = y6 := by rw [h6_6, h6_4, h6_2, h6_1, h6_0]
  have hR7' : st4.regs.X7 = y7 := by rw [h7_6, h7_4, h7_2, h7_1, h7_0]
  have hR12 : st4.regs.X12 = y12 := by rw [h12_6, h12_4, h12_2, h12_1, h12_0]
  have hR26 : st4.gpioMask = gm := by rw [h26_6, h26_4, h26_2, h26_1, h26_0]
  have hR27 : st4.eventMask = em := by rw [h27_6, h27_4, h27_2, h27_1, h27_0]
  dsimp only
  rw [hOutM] at hldF ⊢
  exact ⟨rfl, hldF, hntF, hnpF, by rw [hR1], hR1, hR2, hR3, hR4, hR6, hR7', rfl, hR12, hR26, hR27,
    hReadOut, (by
      rw [hReadOut]
      exact hSubMod.2)⟩

end

/-! ## 4. Shared `fe_add_fifo` (Cores 0 & 1, `0x007c -> ret`) -/

private noncomputable def addFifoProlOps (pushFid popFid : FifoId) : List (Nat × MiniOp × Nat) :=
  [(0x7c, .lw .x13 .x11 28, 2),
   (0x7e, .fifoPush pushFid .x13, 2),
   (0x80, .fifoPop .x14 popFid, 2),
   (0x82, .imm .addi .x9 .x0 19, 2),
   (0x84, .bin .add .x15 .x13 .x14, 4),
   (0x88, .bin .sltu .x5 .x15 .x14, 4),
   (0x8c, .imm .srli .x13 .x15 31, 4),
   (0x90, .imm .slli .x5 .x5 1, 2),
   (0x92, .imm .slli .x15 .x15 1, 2),
   (0x94, .bin .or .x5 .x5 .x13, 4),
   (0x98, .bin .mul .x5 .x5 .x9, 4),
   (0x9c, .imm .srli .x15 .x15 1, 2),
   (0x9e, .imm .addi .x10 .x10 (-4), 2),
   (0xa0, .imm .addi .x11 .x11 (-4), 2),
   (0xa2, .imm .addi .x8 .x0 4, 2)]

private noncomputable def addFifoStepAOps (pushFid popFid : FifoId) : List (Nat × MiniOp × Nat) :=
  [(0xa8, .lw .x13 .x11 0, 2),
   (0xaa, .fifoPush pushFid .x13, 2),
   (0xac, .fifoPop .x14 popFid, 2),
   (0xae, .bin .add .x14 .x14 .x5, 2),
   (0xb0, .bin .sltu .x9 .x14 .x5, 4),
   (0xb4, .bin .add .x13 .x13 .x14, 2),
   (0xb6, .sw .x13 .x10 0, 2),
   (0xb8, .bin .sltu .x5 .x13 .x14, 4),
   (0xbc, .bin .add .x5 .x5 .x9, 2)]

private noncomputable def addFifoStepBOps (pushFid popFid : FifoId) : List (Nat × MiniOp × Nat) :=
  [(0xbe, .lw .x13 .x11 4, 2),
   (0xc0, .fifoPush pushFid .x13, 2),
   (0xc2, .fifoPop .x14 popFid, 2),
   (0xc4, .bin .add .x14 .x14 .x5, 2),
   (0xc6, .bin .add .x13 .x13 .x14, 2),
   (0xc8, .bin .sltu .x5 .x14 .x5, 4),
   (0xcc, .bin .sltu .x9 .x13 .x14, 4),
   (0xd0, .sw .x13 .x10 4, 2),
   (0xd2, .bin .add .x5 .x5 .x9, 2)]

private noncomputable def addFifoTailOps : List (Nat × MiniOp × Nat) :=
  [(0xd4, .imm .addi .x10 .x10 8, 2),
   (0xd6, .imm .addi .x11 .x11 8, 2),
   (0xd8, .imm .addi .x8 .x8 (-1), 2)]

private noncomputable def addSubRetOps : List (Nat × MiniOp × Nat) :=
  [(0x74, .sw .x15 .x10 0, 2),
   (0x76, .imm .addi .x10 .x10 (-28), 2)]

private theorem feAddFifo_dec (c : Fin 3) (hc : c.val = 0 ∨ c.val = 1) :
    decodeSLBlock c 0x7c 15 = some (addFifoProlOps (c01Fifos c).1 (c01Fifos c).2) ∧
    checkJalAt c 0xa4 .x0 26 4 = true ∧
    decodeSLBlock c 0xa8 9 = some (addFifoStepAOps (c01Fifos c).1 (c01Fifos c).2) ∧
    decodeSLBlock c 0xbe 9 = some (addFifoStepBOps (c01Fifos c).1 (c01Fifos c).2) ∧
    decodeSLBlock c 0xd4 3 = some addFifoTailOps ∧
    checkBranchAt c 0xda 1 .x8 .x0 (-50) 2 = true ∧
    decodeSLBlock c 0xdc 1 = some [(0xdc, .bin .add .x15 .x15 .x5, 2)] ∧
    checkJalAt c 0xde .x0 (-106) 2 = true ∧
    decodeSLBlock c 0x74 2 = some addSubRetOps ∧
    checkRetAt c 0x78 = true := by
  have h01 : c = ⟨0, by decide⟩ ∨ c = ⟨1, by decide⟩ := by
    rcases c with ⟨n, hn⟩
    rcases hc with rfl | rfl
    · exact .inl rfl
    · exact .inr rfl
  rcases h01 with rfl | rfl
  · dsimp only [c01Fifos]
    exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel⟩
  · dsimp only [c01Fifos]
    exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel⟩

private theorem addFifoStepA_exec (c : Fin 3) (hc : c.val = 0 ∨ c.val = 1)
    (st : BioCoreState) (im : Imem) (loc rem : BitVec 32)
    (hSrc : isLocalWordAddr st.regs.X11)
    (hDst : isCoreStackAddr c st.regs.X10)
    (hRead : im.readWord (st.regs.X11.extractLsb' 2 10) = loc)
    (hload : coreImemLoaded c im) (hnt : st.trapped = false) (hnp : st.pendingWb = none)
    (hpc : st.pc = 0xa8#32) :
    let (pf, qf) := c01Fifos c
    let (outW, cin') := pfAddStepA loc rem st.regs.X5
    CoreIoExec (activeCoreId c) (addFifoStepATr pf qf loc rem)
      (fun s m => s = st ∧ m = im)
      (fun s m =>
        m = im.writeWord (st.regs.X10.extractLsb' 2 10) outW ∧
        coreImemLoaded c m ∧ s.trapped = false ∧ s.pendingWb = none ∧
        s.pc = 0xbe#32 ∧
        s.regs.X1 = st.regs.X1 ∧ s.regs.X2 = st.regs.X2 ∧ s.regs.X3 = st.regs.X3 ∧
        s.regs.X4 = st.regs.X4 ∧ s.regs.X6 = st.regs.X6 ∧ s.regs.X7 = st.regs.X7 ∧
        s.regs.X8 = st.regs.X8 ∧ s.regs.X10 = st.regs.X10 ∧ s.regs.X11 = st.regs.X11 ∧
        s.regs.X12 = st.regs.X12 ∧ s.regs.X15 = st.regs.X15 ∧
        s.gpioMask = st.gpioMask ∧ s.eventMask = st.eventMask ∧
        s.regs.X5 = cin') := by
  have hdec := feAddFifo_dec c hc
  have hBlk := coreIoExec_of_slBlock c 0xa8 9 _ st im [rem] hdec.2.2.1 hload hnt hnp hpc
    (by
      dsimp only [addFifoStepAOps, SLBlockPre, MiniPre, execMini, X25519_1Bio.getSReg,
        X25519_1Bio.setSReg, BioRegs.get, BioRegs.set, evalBinOp3, evalImmOp3]
      simp only [show (0 : Int64).toBitVec.setWidth 32 = 0#32 by decide, BitVec.add_zero]
      exact ⟨hSrc, trivial, List.cons_ne_nil _ _, trivial, trivial, trivial, hDst, trivial,
        trivial, trivial⟩)
  dsimp only [addFifoStepAOps, evalSLBlock, execMini, evalBinOp3, evalImmOp3,
    X25519_1Bio.getSReg, X25519_1Bio.setSReg, BioRegs.get, BioRegs.set,
    List.headD, List.tail] at hBlk
  simp only [show (0 : Int64).toBitVec.setWidth 32 = 0#32 by decide, BitVec.add_zero, hRead] at hBlk
  refine hBlk.conseq (fun _ _ h => h) fun s m ⟨hs, hm, hld', hnt', hnp'⟩ => ?_
  subst hs
  subst hm
  have hEq := (pfAddStep_hw_eq_A loc rem st.regs.X5).1
  have hpc' : st.pc + 2#32 + 2#32 + 2#32 + 2#32 + 4#32 + 2#32 + 2#32 + 4#32 + 2#32 = 0xbe#32 := by
    rw [hpc]
    decide
  exact ⟨by rw [BitVec.add_assoc], hld', hnt', hnp', hpc', rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, congrArg Prod.snd hEq⟩

private theorem addFifoStepB_exec (c : Fin 3) (hc : c.val = 0 ∨ c.val = 1)
    (st : BioCoreState) (im : Imem) (loc rem : BitVec 32)
    (hSrc : isLocalWordAddr (st.regs.X11 + 4#32))
    (hDst : isCoreStackAddr c (st.regs.X10 + 4#32))
    (hRead : im.readWord ((st.regs.X11 + 4#32).extractLsb' 2 10) = loc)
    (hload : coreImemLoaded c im) (hnt : st.trapped = false) (hnp : st.pendingWb = none)
    (hpc : st.pc = 0xbe#32) :
    let (pf, qf) := c01Fifos c
    let (outW, cin') := pfAddStepA loc rem st.regs.X5
    CoreIoExec (activeCoreId c) (addFifoStepBTr pf qf loc rem)
      (fun s m => s = st ∧ m = im)
      (fun s m =>
        m = im.writeWord ((st.regs.X10 + 4#32).extractLsb' 2 10) outW ∧
        coreImemLoaded c m ∧ s.trapped = false ∧ s.pendingWb = none ∧
        s.pc = 0xd4#32 ∧
        s.regs.X1 = st.regs.X1 ∧ s.regs.X2 = st.regs.X2 ∧ s.regs.X3 = st.regs.X3 ∧
        s.regs.X4 = st.regs.X4 ∧ s.regs.X6 = st.regs.X6 ∧ s.regs.X7 = st.regs.X7 ∧
        s.regs.X8 = st.regs.X8 ∧ s.regs.X10 = st.regs.X10 ∧ s.regs.X11 = st.regs.X11 ∧
        s.regs.X12 = st.regs.X12 ∧ s.regs.X15 = st.regs.X15 ∧
        s.gpioMask = st.gpioMask ∧ s.eventMask = st.eventMask ∧
        s.regs.X5 = cin') := by
  have hdec := feAddFifo_dec c hc
  have hBlk := coreIoExec_of_slBlock c 0xbe 9 _ st im [rem] hdec.2.2.2.1 hload hnt hnp hpc
    (by
      dsimp only [addFifoStepBOps, SLBlockPre, MiniPre, execMini, X25519_1Bio.getSReg,
        X25519_1Bio.setSReg, BioRegs.get, BioRegs.set, evalBinOp3, evalImmOp3]
      simp only [show (4 : Int64).toBitVec.setWidth 32 = 4#32 by decide]
      exact ⟨hSrc, trivial, List.cons_ne_nil _ _, trivial, trivial, trivial, trivial, hDst,
        trivial, trivial⟩)
  dsimp only [addFifoStepBOps, evalSLBlock, execMini, evalBinOp3, evalImmOp3,
    X25519_1Bio.getSReg, X25519_1Bio.setSReg, BioRegs.get, BioRegs.set,
    List.headD, List.tail] at hBlk
  simp only [show (4 : Int64).toBitVec.setWidth 32 = 4#32 by decide, hRead] at hBlk
  refine hBlk.conseq (fun _ _ h => h) fun s m ⟨hs, hm, hld', hnt', hnp'⟩ => ?_
  subst hs
  subst hm
  have hEq := (pfAddStep_hw_eq_A loc rem st.regs.X5).2
  have hpc' : st.pc + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 + 4#32 + 4#32 + 2#32 + 2#32 = 0xd4#32 := by
    rw [hpc]
    decide
  exact ⟨by rw [BitVec.add_assoc], hld', hnt', hnp', hpc', rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, congrArg Prod.snd hEq⟩

private theorem addFifoTail_exec (c : Fin 3) (hc : c.val = 0 ∨ c.val = 1)
    (st : BioCoreState) (im : Imem) (cnt : Nat) (hcnt : 1 ≤ cnt ∧ cnt ≤ 4)
    (hload : coreImemLoaded c im) (hnt : st.trapped = false) (hnp : st.pendingWb = none)
    (hpc : st.pc = 0xd4#32) (hx8 : st.regs.X8 = BitVec.ofNat 32 cnt) :
    CoreIoExec (activeCoreId c) (pureOffsTrace 0 [0xd4, 0xd6, 0xd8, 0xda])
      (fun s m => s = st ∧ m = im)
      (fun s m =>
        m = im ∧ coreImemLoaded c m ∧ s.trapped = false ∧ s.pendingWb = none ∧
        s.pc = (if cnt = 1 then 0xdc#32 else 0xa8#32) ∧
        s.regs.X1 = st.regs.X1 ∧ s.regs.X2 = st.regs.X2 ∧ s.regs.X3 = st.regs.X3 ∧
        s.regs.X4 = st.regs.X4 ∧ s.regs.X5 = st.regs.X5 ∧ s.regs.X6 = st.regs.X6 ∧
        s.regs.X7 = st.regs.X7 ∧ s.regs.X8 = BitVec.ofNat 32 (cnt - 1) ∧
        s.regs.X10 = st.regs.X10 + 8#32 ∧ s.regs.X11 = st.regs.X11 + 8#32 ∧
        s.regs.X12 = st.regs.X12 ∧ s.regs.X15 = st.regs.X15 ∧
        s.gpioMask = st.gpioMask ∧ s.eventMask = st.eventMask) := by
  rcases st with ⟨pc0, ⟨y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15⟩,
    gm, em, tr, pw⟩
  dsimp only at hnt hnp hpc hx8 ⊢
  subst tr
  subst pw
  subst pc0
  subst y8
  let st0 : BioCoreState :=
    ⟨0xd4#32, ⟨y1, y2, y3, y4, y5, y6, y7, BitVec.ofNat 32 cnt, y9, y10, y11, y12, y13, y14, y15⟩,
      gm, em, false, none⟩
  have hBlk := coreIoExec_of_slBlock c 0xd4 3 addFifoTailOps st0 im []
    (feAddFifo_dec c hc).2.2.2.2.1 hload rfl rfl rfl
    (by
      dsimp [st0, addFifoTailOps, SLBlockPre, MiniPre, execMini]
      exact ⟨trivial, trivial, trivial, trivial⟩)
  dsimp only [st0, addFifoTailOps, evalSLBlock, execMini, evalImmOp3,
    X25519_1Bio.getSReg, X25519_1Bio.setSReg, BioRegs.get, BioRegs.set] at hBlk
  simp only [show (8 : Int64).toBitVec.setWidth 32 = 8#32 by decide,
    show (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 by decide,
    show (0xd4#32 : BitVec 32) + 2#32 + 2#32 + 2#32 = 0xda#32 by decide,
    bv32_ofNat_sub1 cnt hcnt.1 (by omega)] at hBlk
  have hTr : pureOffsTrace 0 [0xd4, 0xd6, 0xd8, 0xda] =
      [(0xd4#32, .pure), (0xd6#32, .pure), (0xd8#32, .pure)] ++ [(0xda#32, .pure)] := rfl
  rw [hTr]
  refine hBlk.bind fun s1 m1 ⟨hs1, hm1, hld1, hnt1, hnp1⟩ => ?_
  let st1 : BioCoreState :=
    ⟨0xda#32, ⟨y1, y2, y3, y4, y5, y6, y7, BitVec.ofNat 32 (cnt - 1), y9,
      y10 + 8#32, y11 + 8#32, y12, y13, y14, y15⟩, gm, em, false, none⟩
  have hs1' : s1 = st1 := hs1
  subst hs1'
  rw [hm1] at hld1 ⊢
  have hBr := coreIoExec_branch c 0xda 1 .x8 .x0 (-50) 2 0xa8#32 0xdc#32 st1 im
    (feAddFifo_dec c hc).2.2.2.2.2.1 (by decide) (by decide) hld1 rfl rfl rfl
  refine hBr.conseq (fun _ _ h => h) fun s2 m2 ⟨hs2, hm2, hld2, hnt2, hnp2⟩ => ?_
  rw [hs2, hm2]
  dsimp only [st1, branchTaken, X25519_1Bio.getSReg, BioRegs.get]
  have hpcCond : (if (BitVec.ofNat 32 (cnt - 1) != 0#32) = true then 0xa8#32 else 0xdc#32) =
      if cnt = 1 then 0xdc#32 else 0xa8#32 := by
    rcases (by omega : cnt = 1 ∨ cnt = 2 ∨ cnt = 3 ∨ cnt = 4) with rfl | rfl | rfl | rfl <;> decide
  exact ⟨rfl, hm2 ▸ hld2, rfl, rfl, hpcCond, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl⟩

private theorem addFifoPair_exec (c : Fin 3) (hc : c.val = 0 ∨ c.val = 1)
    (st : BioCoreState) (im : Imem) (cnt : Nat) (hcnt : 1 ≤ cnt ∧ cnt ≤ 3)
    (a0 b0 a1 b1 : BitVec 32)
    (hS0 : isLocalWordAddr st.regs.X11) (hS1 : isLocalWordAddr (st.regs.X11 + 4#32))
    (hD0 : isCoreStackAddr c st.regs.X10) (hD1 : isCoreStackAddr c (st.regs.X10 + 4#32))
    (hR0 : im.readWord (st.regs.X11.extractLsb' 2 10) = a0)
    (hR1 : (im.writeWord (st.regs.X10.extractLsb' 2 10) (pfAddStepB a0 b0 st.regs.X5).1).readWord
      ((st.regs.X11 + 4#32).extractLsb' 2 10) = a1)
    (hload : coreImemLoaded c im) (hnt : st.trapped = false) (hnp : st.pendingWb = none)
    (hpc : st.pc = 0xa8#32) (hx8 : st.regs.X8 = BitVec.ofNat 32 cnt) :
    let (pf, qf) := c01Fifos c
    let r0 := pfAddStepB a0 b0 st.regs.X5
    let r1 := pfAddStepA a1 b1 r0.2
    CoreIoExec (activeCoreId c)
      (addFifoStepATr pf qf a0 b0 ++
       (addFifoStepBTr pf qf a1 b1 ++ pureOffsTrace 0 [0xd4, 0xd6, 0xd8, 0xda]))
      (fun s m => s = st ∧ m = im)
      (fun s m =>
        m = (im.writeWord (st.regs.X10.extractLsb' 2 10) r0.1).writeWord
          ((st.regs.X10 + 4#32).extractLsb' 2 10) r1.1 ∧
        coreImemLoaded c m ∧ s.trapped = false ∧ s.pendingWb = none ∧
        s.pc = (if cnt = 1 then 0xdc#32 else 0xa8#32) ∧
        s.regs.X1 = st.regs.X1 ∧ s.regs.X2 = st.regs.X2 ∧ s.regs.X3 = st.regs.X3 ∧
        s.regs.X4 = st.regs.X4 ∧ s.regs.X5 = r1.2 ∧ s.regs.X6 = st.regs.X6 ∧
        s.regs.X7 = st.regs.X7 ∧ s.regs.X8 = BitVec.ofNat 32 (cnt - 1) ∧
        s.regs.X10 = st.regs.X10 + 8#32 ∧ s.regs.X11 = st.regs.X11 + 8#32 ∧
        s.regs.X12 = st.regs.X12 ∧ s.regs.X15 = st.regs.X15 ∧
        s.gpioMask = st.gpioMask ∧ s.eventMask = st.eventMask) := by
  have hA := addFifoStepA_exec c hc st im a0 b0 hS0 hD0 hR0 hload hnt hnp hpc
  refine hA.bind fun s1 m1 h1 => ?_
  rcases h1 with ⟨hm1, hld1, hnt1, hnp1, hpc1, h1_1, h2_1, h3_1, h4_1, h6_1, h7_1,
    h8_1, h10_1, h11_1, h12_1, h15_1, h26_1, h27_1, h5_1⟩
  change m1 = im.writeWord (st.regs.X10.extractLsb' 2 10) (pfAddStepA a0 b0 st.regs.X5).1 at hm1
  change s1.regs.X5 = (pfAddStepA a0 b0 st.regs.X5).2 at h5_1
  rw [pfAddStepA_eq_B] at hm1 h5_1
  have hB := addFifoStepB_exec c hc s1 m1 a1 b1
    (by
      rw [h11_1]
      exact hS1) (by
        rw [h10_1]
        exact hD1) (by
        rw [h11_1, hm1]
        exact hR1)
    hld1 hnt1 hnp1 hpc1
  refine hB.bind fun s2 m2 h2 => ?_
  rcases h2 with ⟨hm2, hld2, hnt2, hnp2, hpc2, h1_2, h2_2, h3_2, h4_2, h6_2, h7_2,
    h8_2, h10_2, h11_2, h12_2, h15_2, h26_2, h27_2, h5_2⟩
  rw [h10_1, hm1, h5_1] at hm2
  rw [h5_1] at h5_2
  have hT := addFifoTail_exec c hc s2 m2 cnt (by omega) hld2 hnt2 hnp2 hpc2 (by rw [h8_2, h8_1,
    hx8])
  refine hT.conseq (fun _ _ h => h) fun s3 m3 h3 => ?_
  rcases h3 with ⟨hm3, hld3, hnt3, hnp3, hpc3, h1_3, h2_3, h3_3, h4_3, h5_3, h6_3, h7_3,
    h8_3, h10_3, h11_3, h12_3, h15_3, h26_3, h27_3⟩
  exact ⟨hm3.trans hm2, hld3, hnt3, hnp3, hpc3,
    h1_3.trans (h1_2.trans h1_1), h2_3.trans (h2_2.trans h2_1), h3_3.trans (h3_2.trans h3_1),
    h4_3.trans (h4_2.trans h4_1), h5_3.trans h5_2, h6_3.trans (h6_2.trans h6_1),
    h7_3.trans (h7_2.trans h7_1), h8_3,
    by rw [h10_3, h10_2, h10_1], by rw [h11_3, h11_2, h11_1],
    h12_3.trans (h12_2.trans h12_1), h15_3.trans (h15_2.trans h15_1),
    h26_3.trans (h26_2.trans h26_1), h27_3.trans (h27_2.trans h27_1)⟩

@[expose] public section

/-- Exact zero-Kraken-TCB `CoreIoExec` specification of shared `fe_add_fifo` (`0x007c -> ret`)
for BOTH Core 0 and Core 1 (`out = pfAdd8 loc rem = local + remote mod p25519`, in-place safe!). -/
theorem fe_add_fifo_exec (c : Fin 3) (hc : c.val = 0 ∨ c.val = 1)
    (st0 : BioCoreState) (im0 : Imem) (loc rem : List (BitVec 32))
    (hloc : loc.length = 8) (hrem : rem.length = 8)
    (hDst : isCoreStackRange c st0.regs.X10 8)
    (hSrc : isLocalWordRange st0.regs.X11 8)
    (hRel : st0.regs.X10 = st0.regs.X11 ∨ rangesDisjoint st0.regs.X10 32 st0.regs.X11 32)
    (hRead : readWords im0 st0.regs.X11 8 = loc)
    (hload : coreImemLoaded c im0)
    (hnt : st0.trapped = false) (hnp : st0.pendingWb = none)
    (hpc : st0.pc = 0x7c#32) :
    let (pf, qf) := c01Fifos c
    CoreIoExec (activeCoreId c) (feAddFifoTr pf qf loc rem)
      (fun s m => s = st0 ∧ m = im0)
      (fun s m =>
        m = writeWords im0 st0.regs.X10 (pfAdd8 loc rem) ∧
        coreImemLoaded c m ∧ s.trapped = false ∧ s.pendingWb = none ∧
        s.pc = st0.regs.X1 &&& ~~~1#32 ∧
        s.regs.X1 = st0.regs.X1 ∧ s.regs.X2 = st0.regs.X2 ∧ s.regs.X3 = st0.regs.X3 ∧
        s.regs.X4 = st0.regs.X4 ∧ s.regs.X6 = st0.regs.X6 ∧ s.regs.X7 = st0.regs.X7 ∧
        s.regs.X10 = st0.regs.X10 ∧ s.regs.X12 = st0.regs.X12 ∧
        s.gpioMask = st0.gpioMask ∧ s.eventMask = st0.eventMask ∧
        readWords m st0.regs.X10 8 = pfAdd8 loc rem ∧
        limbs32Val (readWords m st0.regs.X10 8) % p25519 =
          (limbs32Val loc + limbs32Val rem) % p25519) := by
  rcases loc with
    _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try cases hloc
  rcases rem with
    _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try cases hrem
  rcases st0 with ⟨pc0, ⟨y1, y2, y3, y4, y5, y6, y7, y8, y9, dst, src, y12, y13, y14, y15⟩,
    gm, em, tr, pw⟩
  dsimp only at hDst hSrc hRel hRead hnt hnp hpc ⊢
  subst tr
  subst pw
  subst pc0
  have hSrcA := localAddr_of_range hSrc
  have hDstA := stackAddr_of_range hDst
  have hReadAfter : ∀ (ws : List (BitVec 32)) (j : Fin 8), ws.length ≤ j.val →
      (writeWords im0 dst ws).readWord ((src + BitVec.ofNat 32 (4 * j.val)).extractLsb' 2 10) =
      [a0, a1, a2, a3, a4, a5, a6, a7].getD j.val 0#32 :=
    fun ws j hj => readAfter_writeWords hDst hSrc hRel hRead j hj
  let st0 : BioCoreState :=
    ⟨0x7c#32, ⟨y1, y2, y3, y4, y5, y6, y7, y8, y9, dst, src, y12, y13, y14, y15⟩, gm, em, false,
      none⟩
  have hR7 : im0.readWord ((src + 28#32).extractLsb' 2 10) = a7 :=
    readWord_at_k hRead ⟨7, by decide⟩
  have hProl :=
    coreIoExec_of_slBlock c 0x7c 15 _ st0 im0 [b7] (feAddFifo_dec c hc).1 hload rfl rfl rfl
    (by
      dsimp only [st0, addFifoProlOps, SLBlockPre, MiniPre, execMini, X25519_1Bio.getSReg,
        X25519_1Bio.setSReg, BioRegs.get, BioRegs.set, evalBinOp3, evalImmOp3]
      simp only [show (28 : Int64).toBitVec.setWidth 32 = 28#32 by decide]
      exact ⟨hSrcA ⟨7, by decide⟩, trivial, List.cons_ne_nil _ _, trivial, trivial, trivial,
        trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩)
  dsimp only [st0, addFifoProlOps, evalSLBlock, execMini, evalBinOp3, evalImmOp3,
    X25519_1Bio.getSReg, X25519_1Bio.setSReg, BioRegs.get, BioRegs.set,
    List.headD, List.tail] at hProl
  simp only [show (28 : Int64).toBitVec.setWidth 32 = 28#32 by decide,
    show (19 : Int64).toBitVec.setWidth 32 = 19#32 by decide,
    show (4 : Int64).toBitVec.setWidth 32 = 4#32 by decide,
    show (-4 : Int64).toBitVec.setWidth 32 = 0xfffffffc#32 by decide,
    show (1 : Int64).toBitVec.toNat = 1 by decide,
    show (31 : Int64).toBitVec.toNat = 31 by decide,
    show (0x7c#32 : BitVec 32) + 2#32 + 2#32 + 2#32 + 2#32 + 4#32 + 4#32 + 4#32 + 2#32 + 2#32 +
      4#32 + 4#32 + 2#32 + 2#32 + 2#32 + 2#32 = 0xa4#32 by decide,
    BitVec.zero_add, hR7] at hProl
  obtain ⟨cin0, hcin0⟩ : ∃ x,
      x = ((((if (a7 + b7).ult b7 then 1#32 else 0#32) <<< 1) ||| (a7 +
        b7).ushiftRight 31)) * 19#32 :=
    ⟨_, rfl⟩
  obtain ⟨x15v, hx15v⟩ : ∃ x, x = ((a7 + b7) <<< 1).ushiftRight 1 := ⟨_, rfl⟩
  rcases hr0 : pfAddStepA a0 b0 cin0 with ⟨w0, c0⟩
  rcases hr1 : pfAddStepB a1 b1 c0 with ⟨w1, c1⟩
  rcases hr2 : pfAddStepA a2 b2 c1 with ⟨w2, c2⟩
  rcases hr3 : pfAddStepB a3 b3 c2 with ⟨w3, c3⟩
  rcases hr4 : pfAddStepA a4 b4 c3 with ⟨w4, c4⟩
  rcases hr5 : pfAddStepB a5 b5 c4 with ⟨w5, c5⟩
  rcases hr6 : pfAddStepA a6 b6 c5 with ⟨w6, c6⟩
  rw [← hcin0, ← hx15v] at hProl
  rw [feAddFifoTr_split]
  refine hProl.bind fun sP mP ⟨hsP, hmP, hldP, hntP, hnpP⟩ => ?_
  rw [hmP] at hldP ⊢
  let stP : BioCoreState :=
    ⟨0xa4#32, ⟨y1, y2, y3, y4, cin0, y6, y7, 4#32, 19#32, dst + 0xfffffffc#32, src + 0xfffffffc#32,
      y12, (a7 + b7).ushiftRight 31, b7, x15v⟩, gm, em, false, none⟩
  have hsP' : sP = stP := hsP
  subst hsP'
  have hJal := coreIoExec_jal c 0xa4 .x0 26 4 0xa8#32 0xbe#32 stP im0 (feAddFifo_dec c hc).2.1
    (by decide)
    (by decide) hldP rfl rfl rfl
  refine hJal.bind fun sJ mJ ⟨hsJ, hmJ, hldJ, hntJ, hnpJ⟩ => ?_
  rw [hmJ] at hldJ ⊢
  dsimp only [X25519_1Bio.setSReg, stP] at hsJ
  let stJ : BioCoreState :=
    ⟨0xbe#32, ⟨y1, y2, y3, y4, cin0, y6, y7, 4#32, 19#32, dst + 0xfffffffc#32, src + 0xfffffffc#32,
      y12, (a7 + b7).ushiftRight 31, b7, x15v⟩, gm, em, false, none⟩
  have hsJ' : sJ = stJ := hsJ
  subst hsJ'
  have hOff : ∀ (p : BitVec 32), p + 0xfffffffc#32 + 4#32 = p := fun p => by
    rw [BitVec.add_assoc]
    simp
  have hOff1 : ∀ (p : BitVec 32), p + 0xfffffffc#32 + 8#32 = p + 4#32 := fun p => by
    rw [BitVec.add_assoc]
    congr 1
  have hOff3 : ∀ (p : BitVec 32), p + 4#32 + 8#32 = p + 12#32 := fun p => by
    rw [BitVec.add_assoc]
    congr 1
  have hOff5 : ∀ (p : BitVec 32), p + 12#32 + 8#32 = p + 20#32 := fun p => by
    rw [BitVec.add_assoc]
    congr 1
  have hOff7 : ∀ (p : BitVec 32), p + 20#32 + 8#32 = p + 28#32 := fun p => by
    rw [BitVec.add_assoc]
    congr 1
  have hBack28 : dst + 28#32 + (-28 : Int64).toBitVec.setWidth 32 = dst := by
    rw [BitVec.add_assoc]
    simp
  -- Limb 0 (0xbe, ofs 4) + Tail 0 (cnt 4 -> 3)
  have hS0 := addFifoStepB_exec c hc stJ im0 a0 b0
    (by simpa [stJ, hOff] using hSrcA ⟨0, by decide⟩)
    (by simpa [stJ, hOff] using hDstA ⟨0, by decide⟩)
    (by simpa [stJ, hOff, writeWords] using hReadAfter [] ⟨0, by decide⟩ (by simp))
    hldJ rfl rfl rfl
  refine hS0.bind fun s0 m0 h0 => ?_
  rcases h0 with ⟨hm0, hld0, hnt0, hnp0, hpc0, h1_0, h2_0, h3_0, h4_0, h6_0, h7_0,
    h8_0, h10_0, h11_0, h12_0, h15_0, h26_0, h27_0, h5_0⟩
  change s0.regs.X5 = (pfAddStepA a0 b0 cin0).2 at h5_0
  rw [hr0] at h5_0
  have hm0W : m0 = writeWords im0 dst [w0] := by
    change m0 = im0.writeWord ((dst + 0xfffffffc#32 + 4#32).extractLsb' 2 10)
      (pfAddStepA a0 b0 cin0).1 at hm0
    simpa [hOff, writeWords, hr0] using hm0
  have hT0 := addFifoTail_exec c hc s0 m0 4 (by omega) hld0 hnt0 hnp0 hpc0 h8_0
  refine hT0.bind fun st1 m0' ht0 => ?_
  rcases ht0 with ⟨hm0', hld1, hnt1, hnp1, hpc1, h1_1, h2_1, h3_1, h4_1, h5_1, h6_1, h7_1,
    h8_1, h10_1, h11_1, h12_1, h15_1, h26_1, h27_1⟩
  rw [hm0'] at hld1 ⊢
  rw [h10_0, hOff1] at h10_1
  rw [h11_0, hOff1] at h11_1
  rw [h5_0] at h5_1
  have hwStep : ∀ (ws : List (BitVec 32)) (w : BitVec 32) (off : BitVec 32),
      off = BitVec.ofNat 32 (4 * ws.length) →
      (writeWords im0 dst ws).writeWord ((dst + off).extractLsb' 2 10) w =
      writeWords im0 dst (ws ++ [w]) := by
    intro ws w off hoff
    rw [hoff]
    exact im_writeWords_step im0 dst ws w
  -- Pair 1: limbs 1, 2 (cnt 3 -> 2)
  have hP1 := addFifoPair_exec c hc st1 m0 3 (by omega) a1 b1 a2 b2
    (by
      rw [h11_1]
      exact hSrcA ⟨1, by decide⟩)
    (by
      rw [h11_1, bv32_addr_step]
      exact hSrcA ⟨2, by decide⟩)
    (by
      rw [h10_1]
      exact hDstA ⟨1, by decide⟩)
    (by
      rw [h10_1, bv32_addr_step]
      exact hDstA ⟨2, by decide⟩)
    (by
      rw [h11_1, hm0W]
      exact hReadAfter [w0] ⟨1, by decide⟩ (by simp))
    (by
      rw [h10_1, h11_1, h5_1, hm0W, hr1, bv32_addr_step]
      rw [hwStep [w0] w1 4#32 (by simp)]
      exact hReadAfter [w0, w1] ⟨2, by decide⟩ (by simp))
    hld1 hnt1 hnp1 hpc1 h8_1
  refine hP1.bind fun st2 m2 hp1 => ?_
  rcases hp1 with ⟨hm2, hld2, hnt2, hnp2, hpc2, h1_2, h2_2, h3_2, h4_2, h5_2, h6_2, h7_2,
    h8_2, h10_2, h11_2, h12_2, h15_2, h26_2, h27_2⟩
  rw [h10_1, hOff3] at h10_2
  rw [h11_1, hOff3] at h11_2
  rw [h5_1, hr1, hr2] at h5_2
  have hm2W : m2 = writeWords im0 dst [w0, w1, w2] := by
    rw [hm2, h10_1, h5_1, hm0W, hr1, hr2]
    rw [hwStep [w0] w1 4#32 (by simp), bv32_addr_step]
    exact hwStep [w0, w1] w2 (BitVec.ofNat 32 (4 + 4)) (by simp)
  -- Pair 2: limbs 3, 4 (cnt 2 -> 1)
  have hP2 := addFifoPair_exec c hc st2 m2 2 (by omega) a3 b3 a4 b4
    (by
      rw [h11_2]
      exact hSrcA ⟨3, by decide⟩)
    (by
      rw [h11_2, bv32_addr_step]
      exact hSrcA ⟨4, by decide⟩)
    (by
      rw [h10_2]
      exact hDstA ⟨3, by decide⟩)
    (by
      rw [h10_2, bv32_addr_step]
      exact hDstA ⟨4, by decide⟩)
    (by
      rw [h11_2, hm2W]
      exact hReadAfter [w0, w1, w2] ⟨3, by decide⟩ (by simp))
    (by
      rw [h10_2, h11_2, h5_2, hm2W, hr3, bv32_addr_step]
      rw [hwStep [w0, w1, w2] w3 12#32 (by simp)]
      exact hReadAfter [w0, w1, w2, w3] ⟨4, by decide⟩ (by simp))
    hld2 hnt2 hnp2 hpc2 h8_2
  refine hP2.bind fun st3 m4 hp2 => ?_
  rcases hp2 with ⟨hm4, hld4, hnt4, hnp4, hpc4, h1_4, h2_4, h3_4, h4_4, h5_4, h6_4, h7_4,
    h8_4, h10_4, h11_4, h12_4, h15_4, h26_4, h27_4⟩
  rw [h10_2, hOff5] at h10_4
  rw [h11_2, hOff5] at h11_4
  rw [h5_2, hr3, hr4] at h5_4
  have hm4W : m4 = writeWords im0 dst [w0, w1, w2, w3, w4] := by
    rw [hm4, h10_2, h5_2, hm2W, hr3, hr4]
    rw [hwStep [w0, w1, w2] w3 12#32 (by simp), bv32_addr_step]
    exact hwStep [w0, w1, w2, w3] w4 (BitVec.ofNat 32 (12 + 4)) (by simp)
  -- Pair 3: limbs 5, 6 (cnt 1 -> 0, falls through to 0xdc)
  have hP3 := addFifoPair_exec c hc st3 m4 1 (by omega) a5 b5 a6 b6
    (by
      rw [h11_4]
      exact hSrcA ⟨5, by decide⟩)
    (by
      rw [h11_4, bv32_addr_step]
      exact hSrcA ⟨6, by decide⟩)
    (by
      rw [h10_4]
      exact hDstA ⟨5, by decide⟩)
    (by
      rw [h10_4, bv32_addr_step]
      exact hDstA ⟨6, by decide⟩)
    (by
      rw [h11_4, hm4W]
      exact hReadAfter [w0, w1, w2, w3, w4] ⟨5, by decide⟩ (by simp))
    (by
      rw [h10_4, h11_4, h5_4, hm4W, hr5, bv32_addr_step]
      rw [hwStep [w0, w1, w2, w3, w4] w5 20#32 (by simp)]
      exact hReadAfter [w0, w1, w2, w3, w4, w5] ⟨6, by decide⟩ (by simp))
    hld4 hnt4 hnp4 hpc4 h8_4
  refine hP3.bind fun st4 m6 hp3 => ?_
  rcases hp3 with ⟨hm6, hld6, hnt6, hnp6, hpc6, h1_6, h2_6, h3_6, h4_6, h5_6, h6_6, h7_6,
    _, h10_6, _, h12_6, h15_6, h26_6, h27_6⟩
  rw [h10_4, hOff7] at h10_6
  rw [h5_4, hr5, hr6] at h5_6
  have hm6W : m6 = writeWords im0 dst [w0, w1, w2, w3, w4, w5, w6] := by
    rw [hm6, h10_4, h5_4, hm4W, hr5, hr6]
    rw [hwStep [w0, w1, w2, w3, w4] w5 20#32 (by simp), bv32_addr_step]
    exact hwStep [w0, w1, w2, w3, w4, w5] w6 (BitVec.ofNat 32 (20 + 4)) (by simp)
  -- Epilogue (0xdc add, 0xde j 0x74, 0x74..0x76, 0x78 ret)
  have hAdd7 := coreIoExec_of_slBlock c 0xdc 1 _ st4 m6 [] (feAddFifo_dec c hc).2.2.2.2.2.2.1
    hld6 hnt6 hnp6 hpc6 (by
      dsimp [SLBlockPre, MiniPre, execMini]
      exact ⟨trivial, trivial⟩)
  dsimp only [evalSLBlock, execMini, evalBinOp3, X25519_1Bio.getSReg, X25519_1Bio.setSReg,
    BioRegs.get, BioRegs.set] at hAdd7
  refine hAdd7.bind fun sA mA ⟨hsA, hmA, hldA, hntA, hnpA⟩ => ?_
  rw [hmA] at hldA ⊢
  subst hsA
  have hpcDE : st4.pc + 2#32 = 0xde#32 := by
    rw [hpc6]
    decide
  have hJalR := coreIoExec_jal c 0xde .x0 (-106) 2 0xe0#32 0x74#32 _ m6
    (feAddFifo_dec c hc).2.2.2.2.2.2.2.1 (by decide) (by decide) hldA hntA hnpA hpcDE
  refine hJalR.bind fun sJR mJR ⟨hsJR, hmJR, hldJR, hntJR, hnpJR⟩ => ?_
  rw [hmJR] at hldJR ⊢
  dsimp only [X25519_1Bio.setSReg] at hsJR
  let stJR : BioCoreState :=
    { st4 with pc := 0x74#32, regs := { st4.regs with X15 := st4.regs.X15 + st4.regs.X5 } }
  have hsJR' : sJR = stJR := hsJR
  subst hsJR'
  have hRetBlk := coreIoExec_of_slBlock c 0x74 2 addSubRetOps stJR m6 []
    (feAddFifo_dec c hc).2.2.2.2.2.2.2.2.1 hldJR hntJR hnpJR rfl
    (by
      dsimp only [stJR, addSubRetOps, SLBlockPre, MiniPre, execMini, X25519_1Bio.getSReg,
        X25519_1Bio.setSReg, BioRegs.get, BioRegs.set, evalImmOp3]
      simp only [show (0 : Int64).toBitVec.setWidth 32 = 0#32 by decide, BitVec.add_zero, h10_6]
      exact ⟨hDstA ⟨7, by decide⟩, trivial, trivial⟩)
  dsimp only [stJR, addSubRetOps, evalSLBlock, execMini, evalImmOp3, X25519_1Bio.getSReg,
    X25519_1Bio.setSReg, BioRegs.get, BioRegs.set] at hRetBlk
  refine hRetBlk.bind fun sE mE ⟨hsE, hmE, hldE, hntE, hnpE⟩ => ?_
  simp only [show (0 : Int64).toBitVec.setWidth 32 = 0#32 by decide, BitVec.add_zero,
    h10_6, hBack28] at hsE hmE
  subst hsE
  subst hmE
  have hpc78 : (0x74#32 : BitVec 32) + 2#32 + 2#32 = 0x78#32 := by decide
  have hRet := coreIoExec_ret c 0x78 _ _ (feAddFifo_dec c hc).2.2.2.2.2.2.2.2.2 hldE hntE hnpE hpc78
  refine hRet.conseq (fun _ _ h => h) fun sF mF ⟨hsF, hmF, hldF, hntF, hnpF⟩ => ?_
  subst hsF
  subst hmF
  have hX15 : st4.regs.X15 = x15v := by rw [h15_6, h15_4, h15_2, h15_1, h15_0]
  have hPfEq : pfAdd8 [a0, a1, a2, a3, a4, a5, a6, a7] [b0, b1, b2, b3, b4, b5, b6, b7] =
      [w0, w1, w2, w3, w4, w5, w6, x15v + c6] := by
    unfold pfAdd8
    dsimp only
    rw [← hcin0, ← hx15v, hr0, hr1, hr2, hr3, hr4, hr5, hr6]
  have hOutM : m6.writeWord ((dst + 28#32).extractLsb' 2 10) (st4.regs.X15 + st4.regs.X5) =
      writeWords im0 dst (pfAdd8 [a0, a1, a2, a3, a4, a5, a6, a7] [b0, b1, b2, b3, b4, b5, b6,
        b7]) := by
    rw [hm6W, hX15, h5_6, hPfEq]
    exact hwStep [w0, w1, w2, w3, w4, w5, w6] (x15v + c6) 28#32 (by simp)
  have hAddMod := pfAdd8_mod (a := [a0, a1, a2, a3, a4, a5, a6, a7])
    (b := [b0, b1, b2, b3, b4, b5, b6, b7]) rfl rfl
  have hReadOut : readWords (writeWords im0 dst
      (pfAdd8 [a0, a1, a2, a3, a4, a5, a6, a7] [b0, b1, b2, b3, b4, b5, b6, b7])) dst 8 =
      pfAdd8 [a0, a1, a2, a3, a4, a5, a6, a7] [b0, b1, b2, b3, b4, b5, b6, b7] := by
    have := readWords_writeWords_same im0 dst
      (pfAdd8 [a0, a1, a2, a3, a4, a5, a6, a7] [b0, b1, b2, b3, b4, b5, b6, b7])
      hDst.2.1 (by
        rw [hAddMod.1]
        exact hDst.2.2)
    simpa [hAddMod.1] using this
  have hR1 : st4.regs.X1 = y1 := by rw [h1_6, h1_4, h1_2, h1_1, h1_0]
  have hR2 : st4.regs.X2 = y2 := by rw [h2_6, h2_4, h2_2, h2_1, h2_0]
  have hR3 : st4.regs.X3 = y3 := by rw [h3_6, h3_4, h3_2, h3_1, h3_0]
  have hR4 : st4.regs.X4 = y4 := by rw [h4_6, h4_4, h4_2, h4_1, h4_0]
  have hR6 : st4.regs.X6 = y6 := by rw [h6_6, h6_4, h6_2, h6_1, h6_0]
  have hR7' : st4.regs.X7 = y7 := by rw [h7_6, h7_4, h7_2, h7_1, h7_0]
  have hR12 : st4.regs.X12 = y12 := by rw [h12_6, h12_4, h12_2, h12_1, h12_0]
  have hR26 : st4.gpioMask = gm := by rw [h26_6, h26_4, h26_2, h26_1, h26_0]
  have hR27 : st4.eventMask = em := by rw [h27_6, h27_4, h27_2, h27_1, h27_0]
  dsimp only
  rw [hOutM] at hldF ⊢
  exact ⟨rfl, hldF, hntF, hnpF, by rw [hR1], hR1, hR2, hR3, hR4, hR6, hR7', rfl, hR12, hR26, hR27,
    hReadOut, (by
      rw [hReadOut]
      exact hAddMod.2)⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio

