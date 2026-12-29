/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzEcdsa1Bio.StepKit
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Shared Memory, Clock-Independent Blocks, `copy_w`/`copy_w8`, & `zero_w8`
(`P256.XyzzEcdsa1Bio.UtilOps`)

Foundational stepping & memory primitives for all `p256_1core_xyzz_ecdsa` subroutines:
1. Clock-independent straight-line block execution (`xyzzRun_block_anyClks`), loop clock-slice
   chunking (`flatMap_chunks_eq`, `chunk_length`), and `ValidRetPc` + `xyzzRun_ret_eq`.
2. Functional word-array memory updates (`memWriteWords`) with read-same, read-disjoint,
   append, and `MemFrameOut` lemmas.
3. Verified `XyzzRun` contracts for `copy_w` (`0x0158`), `copy_w8` (`0x0156`), and
   `zero_w8` (`0x0166`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzEcdsa1Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa

@[expose] public section

/-! ## 1. Clock-Independent Block Execution & Loop Chunking Helpers -/

/-- True iff `fop` never reads the hardware cycle counter (`x31`). -/
noncomputable def isClkIndepOp : XyzzFastOp → Bool
  | .readClk _ => false
  | _ => true

theorem execXyzzOp_clk_indep {fop : XyzzFastOp} (h : isClkIndepOp fop = true)
    (c₁ c₂ : BitVec 30) (sz : Nat) (fs : XyzzFastState) :
    execXyzzOp c₁ fop sz fs = execXyzzOp c₂ fop sz fs := by
  cases fop with
  | readClk _ => cases h
  | _ => rfl

/-- Execute a clock-independent straight-line block using dummy clock `0#30`. -/
noncomputable def execXyzzBlock0 (steps : List (Nat × XyzzFastOp)) (fs : XyzzFastState) :
    XyzzFastState :=
  execXyzzBlock (List.replicate steps.length 0#30) steps fs

/-- Classified CT observation trace of a clock-independent straight-line block. -/
noncomputable def blockObs0 (pc : Nat) (steps : List (Nat × XyzzFastOp)) (fs : XyzzFastState) :
    List XyzzObsStepClass :=
  blockObs pc (List.replicate steps.length 0#30) steps fs

/-- Readiness predicate of a clock-independent straight-line block. -/
def blockReady0 (steps : List (Nat × XyzzFastOp)) (fs : XyzzFastState) : Prop :=
  blockReady (List.replicate steps.length 0#30) steps fs

private theorem execXyzzBlock_clk_indep :
    ∀ (steps : List (Nat × XyzzFastOp)) (clks₁ clks₂ : List (BitVec 30)) (fs : XyzzFastState),
      clks₁.length = steps.length → clks₂.length = steps.length →
      steps.all (fun p => isClkIndepOp p.2) = true →
      execXyzzBlock clks₁ steps fs = execXyzzBlock clks₂ steps fs
  | [], [], [], _, _, _, _ => rfl
  | (sz, fop) :: steps, c₁ :: cs₁, c₂ :: cs₂, fs, h1, h2, hall => by
    simp only [List.all_cons, Bool.and_eq_true] at hall
    simp only [execXyzzBlock]
    rw [execXyzzOp_clk_indep hall.1 c₁ c₂ sz fs]
    exact execXyzzBlock_clk_indep steps cs₁ cs₂ _ (Nat.succ.inj h1) (Nat.succ.inj h2) hall.2

private theorem blockObs_clk_indep :
    ∀ (steps : List (Nat × XyzzFastOp)) (pc : Nat) (clks₁ clks₂ : List (BitVec 30))
      (fs : XyzzFastState),
      clks₁.length = steps.length → clks₂.length = steps.length →
      steps.all (fun p => isClkIndepOp p.2) = true →
      blockObs pc clks₁ steps fs = blockObs pc clks₂ steps fs
  | [], _, [], [], _, _, _, _ => rfl
  | (sz, fop) :: steps, pc, c₁ :: cs₁, c₂ :: cs₂, fs, h1, h2, hall => by
    simp only [List.all_cons, Bool.and_eq_true] at hall
    simp only [blockObs]
    rw [execXyzzOp_clk_indep hall.1 c₁ c₂ sz fs]
    congr 1
    exact blockObs_clk_indep steps (pc + sz) cs₁ cs₂ _ (Nat.succ.inj h1) (Nat.succ.inj h2) hall.2

private theorem blockReady_clk_indep :
    ∀ (steps : List (Nat × XyzzFastOp)) (clks₁ clks₂ : List (BitVec 30)) (fs : XyzzFastState),
      clks₁.length = steps.length → clks₂.length = steps.length →
      steps.all (fun p => isClkIndepOp p.2) = true →
      (blockReady clks₁ steps fs ↔ blockReady clks₂ steps fs)
  | [], [], [], _, _, _, _ => Iff.rfl
  | (sz, fop) :: steps, c₁ :: cs₁, c₂ :: cs₂, fs, h1, h2, hall => by
    simp only [List.all_cons, Bool.and_eq_true] at hall
    simp only [blockReady]
    rw [execXyzzOp_clk_indep hall.1 c₁ c₂ sz fs]
    exact and_congr_right fun _ =>
      blockReady_clk_indep steps cs₁ cs₂ _ (Nat.succ.inj h1) (Nat.succ.inj h2) hall.2

/-- Execute any clock-independent straight-line block under arbitrary `clks` of matching length. -/
theorem xyzzRun_block_anyClks (pc : Nat) (steps : List (Nat × XyzzFastOp))
    (clks : List (BitVec 30)) (fs : XyzzFastState)
    (hpc : fs.pc = BitVec.ofNat 32 pc)
    (hlen : clks.length = steps.length)
    (hnoclk : steps.all (fun p => isClkIndepOp p.2) = true)
    (hchk : checkXyzzBlock pc steps = true)
    (hrdy : blockReady0 steps fs) :
    XyzzRun (blockPcs pc steps) (blockObs0 pc steps fs) fs clks (execXyzzBlock0 steps fs) := by
  have hrep : (List.replicate steps.length 0#30).length = steps.length := List.length_replicate
  have h1 := xyzzRun_block pc steps clks fs hpc hlen hchk
    ((blockReady_clk_indep steps clks _ fs hlen hrep hnoclk).mpr hrdy)
  rw [blockObs_clk_indep steps pc clks _ fs hlen hrep hnoclk,
    execXyzzBlock_clk_indep steps clks _ fs hlen hrep hnoclk] at h1
  exact h1

private theorem list_flatMap_congr {α β : Type} {f g : α → List β} :
    ∀ (xs : List α), (∀ a ∈ xs, f a = g a) → xs.flatMap f = xs.flatMap g
  | [], _ => rfl
  | a :: rest, h => by
    simp only [List.flatMap_cons]
    rw [h a (List.mem_cons_self ..),
      list_flatMap_congr rest (fun x hx => h x (List.mem_cons_of_mem _ hx))]

/-- Split a clock list of length `n * m` into `n` contiguous slices of length `m`. -/
theorem flatMap_chunks_eq {α : Type} (n m : Nat) (xs : List α) (hlen : xs.length = n * m) :
    (List.range n).flatMap (fun i => (xs.drop (i * m)).take m) = xs := by
  induction n generalizing xs with
  | zero =>
    simp only [Nat.zero_mul] at hlen
    cases xs with
    | nil => rfl
    | cons _ _ => simp at hlen
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    have hmul : (k + 1) * m = k * m + m := Nat.succ_mul k m
    have hsplit : xs = xs.take (k * m) ++ xs.drop (k * m) := (List.take_append_drop (k * m) xs).symm
    have hltLen : (xs.take (k * m)).length = k * m := by
      rw [List.length_take, hlen, hmul]; omega
    have hpref : (List.range k).flatMap (fun i => (xs.drop (i * m)).take m) = xs.take (k * m) := by
      have hcongr : ∀ i ∈ List.range k,
          (xs.drop (i * m)).take m = ((xs.take (k * m)).drop (i * m)).take m := by
        intro i hi
        have hik : i < k := List.mem_range.mp hi
        have him : (i + 1) * m ≤ k * m := Nat.mul_le_mul_right m hik
        have him' : i * m + m ≤ k * m := by rwa [Nat.add_mul, Nat.one_mul] at him
        rw [List.drop_take, List.take_take]
        congr 1
        omega
      rw [list_flatMap_congr _ hcongr]
      exact ih (xs.take (k * m)) hltLen
    have htail : (xs.drop (k * m)).take m = xs.drop (k * m) := by
      rw [List.take_of_length_le]
      rw [List.length_drop, hlen, hmul]; omega
    rw [hpref, htail, ← hsplit]

theorem chunk_length {α : Type} {n m i : Nat} {xs : List α}
    (hlen : xs.length = n * m) (hi : i < n) :
    ((xs.drop (i * m)).take m).length = m := by
  have him : (i + 1) * m ≤ n * m := Nat.mul_le_mul_right m hi
  have him' : i * m + m ≤ n * m := by rwa [Nat.add_mul, Nat.one_mul] at him
  rw [List.length_take, List.length_drop, hlen]
  omega

/-- Valid return address predicate for subroutine calls in `p256_1core_xyzz_ecdsa`. -/
def ValidRetPc (ra : BitVec 32) : Prop :=
  ra.getLsbD 0 = false ∧ ra.toNat < 2668 ∧ noQuantaAtPc ra.toNat = true

/-- Single-step helper for `ret` (`jalr x0, ra, 0`) preserving all other state. -/
theorem xyzzRun_ret_eq {pc sz : Nat} {clk : BitVec 30} {fs : XyzzFastState} {ra : BitVec 32}
    (hpc : fs.pc = BitVec.ofNat 32 pc)
    (hra : fs.getR .x1 = ra)
    (hraEv : ra.getLsbD 0 = false)
    (hraLt : ra.toNat < 2668)
    (hraNoQ : noQuantaAtPc ra.toNat = true)
    (hchk : checkXyzzStep pc sz (.jalr .x0 .x1 0#32) = true) :
    XyzzRun [BitVec.ofNat 32 pc]
      [{ pc := BitVec.ofNat 32 pc, memClass := .none, status := some .stepped }]
      fs [clk] { fs with pc := ra } := by
  have hmask : (fs.getR .x1 + 0#32) &&& ~~~1#32 = ra := by
    rw [hra, BitVec.add_zero]
    wnf_omega
  have h := xyzzRun_ret pc sz clk fs hpc hchk (hmask ▸ hraLt) (hmask ▸ hraNoQ)
  rwa [hmask] at h

/-! ## 2. Fast-Memory Word-Array Helpers (`memWriteWords`) & Arithmetic Helpers -/

/-- Functional word-array write into `fs.mem` starting at word index `wIdx`. -/
noncomputable def memWriteWords (m : BitVec 10 → BitVec 32) (wIdx : Nat) :
    List (BitVec 32) → (BitVec 10 → BitVec 32)
  | [] => m
  | v :: vs => memWriteWords (fun a => if a == BitVec.ofNat 10 wIdx then v else m a) (wIdx + 1) vs

theorem memWriteWords_out {m : BitVec 10 → BitVec 32} {wIdx : Nat} {vs : List (BitVec 32)}
    {a : BitVec 10} (hfit : wIdx + vs.length ≤ 1024)
    (hout : a.toNat < wIdx ∨ wIdx + vs.length ≤ a.toNat) :
    memWriteWords m wIdx vs a = m a := by
  induction vs generalizing m wIdx with
  | nil => rfl
  | cons v rest ih =>
    simp only [List.length_cons] at hfit hout
    simp only [memWriteWords]
    rw [ih (by omega) (by omega)]
    have hne : a ≠ BitVec.ofNat 10 wIdx := by
      intro h; have hn := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat] at hn; omega
    simp [hne]

theorem memWriteWords_get {m : BitVec 10 → BitVec 32} {wIdx : Nat} {vs : List (BitVec 32)}
    {k : Nat} (hfit : wIdx + vs.length ≤ 1024) (hk : k < vs.length) :
    memWriteWords m wIdx vs (BitVec.ofNat 10 (wIdx + k)) = vs[k]'hk := by
  induction vs generalizing m wIdx k with
  | nil => cases hk
  | cons v rest ih =>
    simp only [List.length_cons] at hfit hk
    simp only [memWriteWords]
    cases k with
    | zero =>
      rw [memWriteWords_out (by omega) (by
        simp only [BitVec.toNat_ofNat, Nat.add_zero, Nat.mod_eq_of_lt (by omega : wIdx < 1024)]
        omega)]
      simp
    | succ j =>
      rw [show wIdx + (j + 1) = (wIdx + 1) + j by omega]
      exact ih (by omega) (by omega)

theorem fsReadWords_memWriteWords_same (fs : XyzzFastState) (wIdx : Nat) (vs : List (BitVec 32))
    (hfit : wIdx + vs.length ≤ 1024) :
    fsReadWords { fs with mem := memWriteWords fs.mem wIdx vs } wIdx vs.length = vs := by
  apply List.ext_getElem (fsReadWords_length _ _ _)
  intro k hk _
  rw [fsReadWords_length] at hk
  rw [fsReadWords_getElem _ _ _ _ hk]
  exact memWriteWords_get hfit hk

theorem fsReadWords_memWriteWords_disjoint (fs : XyzzFastState) (rIdx n wIdx : Nat)
    (vs : List (BitVec 32)) (hr : rIdx + n ≤ 1024) (hw : wIdx + vs.length ≤ 1024)
    (hdisj : wIdx + vs.length ≤ rIdx ∨ rIdx + n ≤ wIdx) :
    fsReadWords { fs with mem := memWriteWords fs.mem wIdx vs } rIdx n = fsReadWords fs rIdx n := by
  apply fsReadWords_congr
  intro k hk
  refine memWriteWords_out hw ?_
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : rIdx + k < 1024)]
  omega

theorem memWriteWords_append (m : BitVec 10 → BitVec 32) (wIdx : Nat)
    (xs ys : List (BitVec 32)) :
    memWriteWords (memWriteWords m wIdx xs) (wIdx + xs.length) ys =
      memWriteWords m wIdx (xs ++ ys) := by
  induction xs generalizing m wIdx with
  | nil => simp [memWriteWords]
  | cons x rest ih =>
    simp only [List.length_cons, List.cons_append, memWriteWords]
    rw [show wIdx + (rest.length + 1) = (wIdx + 1) + rest.length by omega]
    exact ih _ (wIdx + 1)

theorem memWriteWords_single (m : BitVec 10 → BitVec 32) (wIdx : Nat) (v : BitVec 32) :
    memWriteWords m wIdx [v] = fun a => if a == BitVec.ofNat 10 wIdx then v else m a := rfl

theorem memFrameOut_trans {lo hi : Nat} {a b c : XyzzFastState}
    (h1 : MemFrameOut lo hi b a) (h2 : MemFrameOut lo hi c b) : MemFrameOut lo hi c a :=
  fun addr hout => (h2 addr hout).trans (h1 addr hout)

theorem memFrameOut_weaken {lo₁ hi₁ lo₂ hi₂ : Nat} {a b : XyzzFastState}
    (h : MemFrameOut lo₁ hi₁ b a) (hlo : lo₂ ≤ lo₁) (hhi : hi₁ ≤ hi₂) :
    MemFrameOut lo₂ hi₂ b a :=
  fun addr hout => h addr (by omega)

theorem memFrameOut_memWriteWords {fs : XyzzFastState} {wIdx : Nat} {vs : List (BitVec 32)}
    (hfit : wIdx + vs.length ≤ 1024) :
    MemFrameOut wIdx (wIdx + vs.length) { fs with mem := memWriteWords fs.mem wIdx vs } fs :=
  fun _ hout => memWriteWords_out hfit hout

theorem bv32_add4_ofNat (base : BitVec 32) (k : Nat) :
    base + BitVec.ofNat 32 (4 * k) + 4#32 = base + BitVec.ofNat 32 (4 * (k + 1)) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 4 * k + 4 = 4 * (k + 1) by omega]

theorem bv32_sub1_ofNat (k : Nat) :
    BitVec.ofNat 32 (k + 1) + 0xffffffff#32 = BitVec.ofNat 32 k := by
  rw [show (k + 1 : Nat) = k + 1 from rfl, BitVec.ofNat_add, BitVec.add_assoc,
    show (1#32 + 0xffffffff#32 : BitVec 32) = 0#32 by decide, BitVec.add_zero]

theorem bv32_ofNat_ne_zero {k : Nat} (hpos : 0 < k) (hlt : k < 2 ^ 32) :
    BitVec.ofNat 32 k ≠ 0#32 := by
  intro h; have hn := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at hn
  simp at hn; omega

/-! ## 3. `copy_w` (`0x0158`) & `copy_w8` (`0x0156`) -/

noncomputable def copyWBodySteps : List (Nat × XyzzFastOp) :=
  [ (2, .lw .x13 .x11 0#32)
  , (2, .sw .x13 .x10 0#32)
  , (2, .addi .x10 .x10 4#32)
  , (2, .addi .x11 .x11 4#32)
  , (2, .addi .x12 .x12 0xffffffff#32) ]

private theorem copyWBody_chk : checkXyzzBlock 0x0158 copyWBodySteps = true := by decide +kernel
private theorem copyW_bne_chk :
    checkXyzzStep 0x0162 2 (.bne .x12 .x0 0xfffffff6#32) = true := by decide +kernel
private theorem copyW_ret_chk :
    checkXyzzStep 0x0164 2 (.jalr .x0 .x1 0#32) = true := by decide +kernel
private theorem copyW8_li_chk :
    checkXyzzStep 0x0156 2 (.addi .x12 .x0 8#32) = true := by decide +kernel

/-- Exact PC trace of `copy_w` (`0x0158`) for `n ≥ 1` words (`6 * n + 1` steps). -/
noncomputable def copyWPcs (n : Nat) : List (BitVec 32) :=
  (List.range n).flatMap (fun _ =>
    [0x0158#32, 0x015a#32, 0x015c#32, 0x015e#32, 0x0160#32, 0x0162#32]) ++ [0x0164#32]

/-- Exact classified CT observation trace of `copy_w` (`0x0158`). -/
noncomputable def copyWObs (dst : BitVec 32) (src : BitVec 32) (n : Nat) : List XyzzObsStepClass :=
  (List.range n).flatMap (fun i =>
    [ { pc := 0x0158#32
        memClass := classifyXyzzMemAccess (some (false, src + BitVec.ofNat 32 (4 * i), 4))
        status := some .stepped }
    , { pc := 0x015a#32
        memClass := .exact true (dst + BitVec.ofNat 32 (4 * i)) 4
        status := some .stepped }
    , { pc := 0x015c#32, memClass := .none, status := some .stepped }
    , { pc := 0x015e#32, memClass := .none, status := some .stepped }
    , { pc := 0x0160#32, memClass := .none, status := some .stepped }
    , { pc := 0x0162#32, memClass := .none, status := some .stepped } ]) ++
  [{ pc := 0x0164#32, memClass := .none, status := some .stepped }]

/-- Exact `copy_w` (`0x0158`) contract for `n ≥ 1` non-overlapping words. -/
theorem xyzz_copy_w_spec {fs : XyzzFastState} {dst src ra : BitVec 32} {n : Nat}
    {clks : List (BitVec 30)}
    (hpc : fs.pc = 0x0158#32)
    (hdst : fs.getR .x10 = dst) (hsrc : fs.getR .x11 = src)
    (hcnt : fs.getR .x12 = BitVec.ofNat 32 n) (hra : fs.getR .x1 = ra)
    (hnPos : 1 ≤ n)
    (hdAl : dst.toNat % 4 = 0) (hdLo : 0x0edc ≤ dst.toNat) (hdHi : dst.toNat + 4 * n ≤ 0x1000)
    (hsAl : src.toNat % 4 = 0) (hsHi : src.toNat + 4 * n ≤ 0x1000)
    (hdisj : dst.toNat + 4 * n ≤ src.toNat ∨ src.toNat + 4 * n ≤ dst.toNat)
    (hret : ValidRetPc ra)
    (hclks : clks.length = 6 * n + 1) :
    let ws := fsReadWords fs (src.toNat / 4) n
    ∃ fs' : XyzzFastState,
      XyzzRun (copyWPcs n) (copyWObs dst src n) fs clks fs' ∧
      fs'.pc = ra ∧
      fs'.getR .x1 = ra ∧ fs'.getR .x2 = fs.getR .x2 ∧
      fs'.getR .x8 = fs.getR .x8 ∧ fs'.getR .x9 = fs.getR .x9 ∧
      fs'.getR .x14 = fs.getR .x14 ∧ fs'.getR .x15 = fs.getR .x15 ∧
      fs'.getR .x26 = fs.getR .x26 ∧ fs'.getR .x27 = fs.getR .x27 ∧
      FifosEq fs' fs ∧
      fs'.mem = memWriteWords fs.mem (dst.toNat / 4) ws := by
  intro ws
  have hwsLen : ws.length = n := fsReadWords_length fs _ n
  let S : Nat → XyzzFastState := fun i =>
    let fsW : XyzzFastState :=
      { fs with mem := memWriteWords fs.mem (dst.toNat / 4) (ws.take i) }
    let fsR := (((fsW.setR .x10 (dst + BitVec.ofNat 32 (4 * i))).setR .x11
      (src + BitVec.ofNat 32 (4 * i))).setR .x12 (BitVec.ofNat 32 (n - i)))
    let fsR' := if i = 0 then fsR else fsR.setR .x13 (ws.getD (i - 1) 0#32)
    { fsR' with pc := if i = n then 0x0164#32 else 0x0158#32 }
  have hS0 : S 0 = fs := by
    rcases fs with ⟨pc, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
      x26, x27, mem, f0, f1, f2, f3⟩
    have hne : (0 : Nat) ≠ n := by omega
    simp only [S, hne, ↓reduceIte, List.take_zero, memWriteWords, Nat.mul_zero, BitVec.add_zero,
      Nat.sub_zero]
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hdst hsrc hcnt
    subst hpc hdst hsrc hcnt
    rfl
  let clksLp := clks.take (6 * n)
  let clkRet := clks[6 * n]'(by omega)
  have hclksSplit : clks = clksLp ++ [clkRet] := by
    have h := (List.take_append_drop (6 * n) clks).symm
    have hdrop : clks.drop (6 * n) = [clkRet] := by
      apply List.ext_getElem (by simp [hclks])
      intro k hk _
      simp only [List.length_drop, hclks] at hk
      have hk0 : k = 0 := by omega
      subst hk0; simp [clkRet]
    rwa [hdrop] at h
  have hlpLen : clksLp.length = n * 6 := by simp [clksLp, hclks]; omega
  have hloop : XyzzRun
      ((List.range n).flatMap fun _ =>
        [0x0158#32, 0x015a#32, 0x015c#32, 0x015e#32, 0x0160#32, 0x0162#32])
      ((List.range n).flatMap fun i =>
        [ { pc := 0x0158#32
            memClass := classifyXyzzMemAccess (some (false, src + BitVec.ofNat 32 (4 * i), 4))
            status := some .stepped }
        , { pc := 0x015a#32
            memClass := .exact true (dst + BitVec.ofNat 32 (4 * i)) 4
            status := some .stepped }
        , { pc := 0x015c#32, memClass := .none, status := some .stepped }
        , { pc := 0x015e#32, memClass := .none, status := some .stepped }
        , { pc := 0x0160#32, memClass := .none, status := some .stepped }
        , { pc := 0x0162#32, memClass := .none, status := some .stepped } ])
      (S 0) ((List.range n).flatMap fun i => (clksLp.drop (i * 6)).take 6) (S n) := by
    refine XyzzRun.loop_nat fun i hi => ?_
    let cSlice := (clksLp.drop (i * 6)).take 6
    have hcLen : cSlice.length = 6 := chunk_length hlpLen hi
    let c5 := cSlice.take 5
    let cb := cSlice[5]'(by omega)
    have hcSplit : cSlice = c5 ++ [cb] := by
      have h := (List.take_append_drop 5 cSlice).symm
      have hd : cSlice.drop 5 = [cb] := by
        apply List.ext_getElem (by simp [hcLen])
        intro k hk _
        simp only [List.length_drop, hcLen] at hk
        have hk0 : k = 0 := by omega
        subst hk0; simp [cb]
      rwa [hd] at h
    have hsiPc : (S i).pc = 0x0158#32 := by simp [S, Nat.ne_of_lt hi]
    have hsEx := bv32_aligned_extract hsAl (off := 4 * i) (by omega) (by omega)
    have hdEx := bv32_aligned_extract hdAl (off := 4 * i) (by omega) (by omega)
    have hsrcR : (S i).regs.X11 = src + BitVec.ofNat 32 (4 * i) := by
      dsimp only [S]; split <;> simp [XyzzFastState.setR, SReg.toReg, BioRegs.set]
    have hdstR : (S i).regs.X10 = dst + BitVec.ofNat 32 (4 * i) := by
      dsimp only [S]; split <;> simp [XyzzFastState.setR, SReg.toReg, BioRegs.set]
    have hmemRead : (S i).mem (BitVec.ofNat 10 (src.toNat / 4 + i)) = ws[i]'(by omega) := by
      have htakeLen : (ws.take i).length = i := by rw [List.length_take, hwsLen]; omega
      have hmemEq : (S i).mem = memWriteWords fs.mem (dst.toNat / 4) (ws.take i) := by
        dsimp only [S]; split <;> rfl
      rw [hmemEq, memWriteWords_out (by omega) (by
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : src.toNat / 4 + i < 1024)]
        omega)]
      exact (fsReadWords_getElem fs (src.toNat / 4) n i hi).symm
    have hblk := xyzzRun_block_anyClks 0x0158 copyWBodySteps c5 (S i) hsiPc
      (by simp [c5, copyWBodySteps, hcLen]) rfl copyWBody_chk (by
        simp only [blockReady0, blockReady, copyWBodySteps, List.length_cons, List.length_nil,
          List.replicate, fastOpReady, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR,
          SReg.toReg, BioRegs.get, BioRegs.set, BitVec.add_zero]
        rw [hsrcR, hdstR]
        refine ⟨⟨hsEx.1, hsEx.2.1⟩, ⟨?_, hdEx.1, hdEx.2.1⟩, trivial, trivial, trivial, trivial⟩
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)]
        omega)
    have hmidPc : (execXyzzBlock0 copyWBodySteps (S i)).pc = 0x0162#32 := by
      simp [execXyzzBlock0, execXyzzBlock, copyWBodySteps, execXyzzOp, hsiPc]
    have hbne := xyzzRun_step1 0x0162 2 (.bne .x12 .x0 0xfffffff6#32) cb
      (execXyzzBlock0 copyWBodySteps (S i)) hmidPc copyW_bne_chk
      (fun _ _ _ h => by cases h) trivial
    have hstep := hblk.trans hbne
    have hpcEq : blockPcs 0x0158 copyWBodySteps ++ [0x0162#32] =
        [0x0158#32, 0x015a#32, 0x015c#32, 0x015e#32, 0x0160#32, 0x0162#32] := rfl
    have hobsEq : blockObs0 0x0158 copyWBodySteps (S i) ++
        [fastOpObs 0x0162#32 (.bne .x12 .x0 0xfffffff6#32) (execXyzzBlock0 copyWBodySteps (S i))] =
        [ { pc := 0x0158#32
            memClass := classifyXyzzMemAccess (some (false, src + BitVec.ofNat 32 (4 * i), 4))
            status := some .stepped }
        , { pc := 0x015a#32
            memClass := .exact true (dst + BitVec.ofNat 32 (4 * i)) 4
            status := some .stepped }
        , { pc := 0x015c#32, memClass := .none, status := some .stepped }
        , { pc := 0x015e#32, memClass := .none, status := some .stepped }
        , { pc := 0x0160#32, memClass := .none, status := some .stepped }
        , { pc := 0x0162#32, memClass := .none, status := some .stepped } ] := by
      simp only [blockObs0, blockObs, copyWBodySteps, List.length_cons, List.length_nil,
        List.replicate, fastOpObs, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR,
        SReg.toReg, BioRegs.get, BioRegs.set, BitVec.add_zero, List.cons_append, List.nil_append]
      rw [hsrcR, hdstR]
    have hstEq : execXyzzOp cb (.bne .x12 .x0 0xfffffff6#32) 2
        (execXyzzBlock0 copyWBodySteps (S i)) = S (i + 1) := by
      have htakeSucc : ws.take (i + 1) = ws.take i ++ [ws[i]'(by omega)] := by
        rw [List.take_succ_eq_append_getElem (by omega)]
      have htakeLen : (ws.take i).length = i := by rw [List.length_take, hwsLen]; omega
      have hmemNext : (fun a => if a == BitVec.ofNat 10 (dst.toNat / 4 + i)
          then ws[i]'(by omega) else memWriteWords fs.mem (dst.toNat / 4) (ws.take i) a) =
          memWriteWords fs.mem (dst.toNat / 4) (ws.take (i + 1)) := by
        rw [htakeSucc, ← memWriteWords_append, htakeLen, memWriteWords_single]
      have hgetD : ws.getD i 0#32 = ws[i]'(by omega) := by
        simp [List.getD_eq_getElem?_getD, show i < ws.length by omega]
      have hbnePc : (if (BitVec.ofNat 32 (n - (i + 1)) != 0#32) = true
          then (0x0162#32 + 0xfffffff6#32) &&& ~~~1#32 else (0x0162#32 + 2#32) &&& ~~~1#32) =
          if i + 1 = n then 0x0164#32 else 0x0158#32 := by
        by_cases hlast : i + 1 = n
        · simp [hlast]
        · have hne : BitVec.ofNat 32 (n - (i + 1)) ≠ 0#32 :=
            bv32_ofNat_ne_zero (by omega) (by omega)
          simp [hlast, hne]
      have hsub : n - i = (n - (i + 1)) + 1 := by omega
      have h4i : 4 * i / 4 = i := by omega
      have hiNe : i ≠ n := Nat.ne_of_lt hi
      have hpc5 : (((((((((0x0158#32 + 2#32) &&& ~~~1#32) + 2#32) &&& ~~~1#32) + 2#32)
          &&& ~~~1#32) + 2#32) &&& ~~~1#32) + 2#32) &&& ~~~1#32 = 0x0162#32 := by decide
      have hmRead : memWriteWords fs.mem (dst.toNat / 4) (ws.take i)
          (BitVec.ofNat 10 (src.toNat / 4 + i)) = ws[i]'(by omega) := by
        have hmemEq : (S i).mem = memWriteWords fs.mem (dst.toNat / 4) (ws.take i) := by
          dsimp only [S]; split <;> rfl
        rwa [← hmemEq]
      rcases fs with ⟨pc0, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
        r26, r27, m0, f0, f1, f2, f3⟩
      dsimp only [S]
      by_cases hi0 : i = 0
      · subst hi0
        simp only [↓reduceIte, hiNe, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false,
          Nat.add_sub_cancel, Nat.mul_zero, List.take_zero, memWriteWords, execXyzzBlock0,
          execXyzzBlock, copyWBodySteps, List.length_cons, List.length_nil, List.replicate,
          execXyzzOp, XyzzFastState.getR, XyzzFastState.setR, XyzzFastState.writeMem,
          SReg.toReg, BioRegs.get, BioRegs.set, BitVec.add_zero, hpc5]
        have hsrcEx := hsEx.2.2; have hdstEx := hdEx.2.2
        simp only [Nat.mul_zero, BitVec.add_zero, Nat.zero_div, Nat.add_zero] at hsrcEx hdstEx
        rw [hsrcEx, hdstEx]
        have hm0 : m0 (BitVec.ofNat 10 (src.toNat / 4)) = ws[0]'(by omega) := by
          simpa [List.take_zero, memWriteWords] using hmRead
        have hadd4s : src + 4#32 = src + BitVec.ofNat 32 (4 * 1) := rfl
        have hadd4d : dst + 4#32 = dst + BitVec.ofNat 32 (4 * 1) := rfl
        rw [hm0, hadd4s, hadd4d, show n - 0 = (n - 1) + 1 by omega, bv32_sub1_ofNat, hbnePc,
          hgetD]
        simp only [List.take_zero, memWriteWords, Nat.add_zero] at hmemNext
        rw [hmemNext]
      · simp only [hi0, hiNe, ↓reduceIte, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false,
          Nat.add_sub_cancel, execXyzzBlock0, execXyzzBlock, copyWBodySteps, List.length_cons,
          List.length_nil, List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR,
          XyzzFastState.writeMem, SReg.toReg, BioRegs.get, BioRegs.set, BitVec.add_zero, hpc5]
        rw [hsEx.2.2, hdEx.2.2, h4i, hmRead, bv32_add4_ofNat, bv32_add4_ofNat, hsub,
          bv32_sub1_ofNat, hbnePc, hgetD, hmemNext]
    rw [hpcEq, hobsEq, hstEq, ← hcSplit] at hstep
    exact hstep
  rw [hS0, flatMap_chunks_eq n 6 clksLp hlpLen] at hloop
  have hSnPc : (S n).pc = 0x0164#32 := by simp [S]
  have hSnRa : (S n).getR .x1 = ra := by
    have hne : n ≠ 0 := by omega
    simpa [S, hne, XyzzFastState.getR, XyzzFastState.setR, SReg.toReg, BioRegs.get, BioRegs.set]
      using hra
  have hretStep := xyzzRun_ret_eq (clk := clkRet) hSnPc hSnRa hret.1 hret.2.1 hret.2.2 copyW_ret_chk
  have hfull := hloop.trans hretStep
  rw [← hclksSplit] at hfull
  refine ⟨{ S n with pc := ra }, hfull, rfl, hSnRa, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    have hne : n ≠ 0 := by omega
    simp [S, hne, XyzzFastState.getR, XyzzFastState.setR, SReg.toReg, BioRegs.get, BioRegs.set,
      FifosEq, List.take_of_length_le (Nat.le_of_eq hwsLen)]

/-- Exact `copy_w8` (`0x0156`) contract: `li a2, 8` followed by `copy_w` (`50` steps). -/
noncomputable def copyW8Pcs : List (BitVec 32) := 0x0156#32 :: copyWPcs 8

noncomputable def copyW8Obs (dst src : BitVec 32) : List XyzzObsStepClass :=
  { pc := 0x0156#32, memClass := .none, status := some .stepped } :: copyWObs dst src 8

theorem xyzz_copy_w8_spec {fs : XyzzFastState} {dst src ra : BitVec 32} {clks : List (BitVec 30)}
    (hpc : fs.pc = 0x0156#32) (hdst : fs.getR .x10 = dst) (hsrc : fs.getR .x11 = src)
    (hra : fs.getR .x1 = ra)
    (hdAl : dst.toNat % 4 = 0) (hdLo : 0x0edc ≤ dst.toNat) (hdHi : dst.toNat + 32 ≤ 0x1000)
    (hsAl : src.toNat % 4 = 0) (hsHi : src.toNat + 32 ≤ 0x1000)
    (hdisj : dst.toNat + 32 ≤ src.toNat ∨ src.toNat + 32 ≤ dst.toNat)
    (hret : ValidRetPc ra) (hclks : clks.length = 50) :
    let ws := fsReadWords fs (src.toNat / 4) 8
    ∃ fs' : XyzzFastState,
      XyzzRun copyW8Pcs (copyW8Obs dst src) fs clks fs' ∧
      fs'.pc = ra ∧
      fs'.getR .x1 = ra ∧ fs'.getR .x2 = fs.getR .x2 ∧
      fs'.getR .x8 = fs.getR .x8 ∧ fs'.getR .x9 = fs.getR .x9 ∧
      fs'.getR .x14 = fs.getR .x14 ∧ fs'.getR .x15 = fs.getR .x15 ∧
      fs'.getR .x26 = fs.getR .x26 ∧ fs'.getR .x27 = fs.getR .x27 ∧
      FifosEq fs' fs ∧
      fs'.mem = memWriteWords fs.mem (dst.toNat / 4) ws := by
  cases clks with
  | nil => simp at hclks
  | cons c0 cs =>
    simp only [List.length_cons] at hclks
    have h1 := xyzzRun_step1 0x0156 2 (.addi .x12 .x0 8#32) c0 fs hpc copyW8_li_chk
      (fun _ _ _ h => by cases h) trivial
    let fs1 := execXyzzOp c0 (.addi .x12 .x0 8#32) 2 fs
    have hpc1 : fs1.pc = 0x0158#32 := by simp [fs1, execXyzzOp, hpc]
    have hdst1 : fs1.getR .x10 = dst := by
      simpa [fs1, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR, SReg.toReg, BioRegs.get,
        BioRegs.set] using hdst
    have hsrc1 : fs1.getR .x11 = src := by
      simpa [fs1, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR, SReg.toReg, BioRegs.get,
        BioRegs.set] using hsrc
    have hcnt1 : fs1.getR .x12 = 8#32 := by
      simp [fs1, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR, SReg.toReg, BioRegs.get,
        BioRegs.set]
    have hra1 : fs1.getR .x1 = ra := by
      simpa [fs1, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR, SReg.toReg, BioRegs.get,
        BioRegs.set] using hra
    obtain ⟨fs', h2, hp', hr1, hr2, hr8, hr9, hr14, hr15, hr26, hr27, hf, hm⟩ :=
      xyzz_copy_w_spec (clks := cs) hpc1 hdst1 hsrc1 hcnt1 hra1 (by decide) hdAl hdLo hdHi hsAl hsHi
        hdisj hret (by omega)
    have hcomb := h1.trans h2
    refine ⟨fs', hcomb, hp', hr1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact hr2
    · exact hr8
    · exact hr9
    · exact hr14
    · exact hr15
    · exact hr26
    · exact hr27
    · exact hf
    · exact hm

/-! ## 4. `zero_w8` (`0x0166`) -/

noncomputable def zeroW8InitSteps : List (Nat × XyzzFastOp) :=
  [ (2, .addi .x12 .x0 8#32), (2, .addi .x13 .x0 0#32) ]

noncomputable def zeroW8BodySteps : List (Nat × XyzzFastOp) :=
  [ (2, .sw .x13 .x10 0#32), (2, .addi .x10 .x10 4#32), (2, .addi .x12 .x12 0xffffffff#32) ]

private theorem zeroW8Init_chk : checkXyzzBlock 0x0166 zeroW8InitSteps = true := by decide +kernel
private theorem zeroW8Body_chk : checkXyzzBlock 0x016a zeroW8BodySteps = true := by decide +kernel
private theorem zeroW8_bne_chk :
    checkXyzzStep 0x0170 2 (.bne .x12 .x0 0xfffffffa#32) = true := by decide +kernel
private theorem zeroW8_ret_chk :
    checkXyzzStep 0x0172 2 (.jalr .x0 .x1 0#32) = true := by decide +kernel

/-- Exact PC trace of `zero_w8` (`0x0166`, `35` steps). -/
noncomputable def zeroW8Pcs : List (BitVec 32) :=
  [0x0166#32, 0x0168#32] ++
  (List.range 8).flatMap (fun _ => [0x016a#32, 0x016c#32, 0x016e#32, 0x0170#32]) ++ [0x0172#32]

/-- Exact classified CT observation trace of `zero_w8` (`0x0166`). -/
noncomputable def zeroW8Obs (dst : BitVec 32) : List XyzzObsStepClass :=
  [ { pc := 0x0166#32, memClass := .none, status := some .stepped }
  , { pc := 0x0168#32, memClass := .none, status := some .stepped } ] ++
  (List.range 8).flatMap (fun i =>
    [ { pc := 0x016a#32
        memClass := .exact true (dst + BitVec.ofNat 32 (4 * i)) 4
        status := some .stepped }
    , { pc := 0x016c#32, memClass := .none, status := some .stepped }
    , { pc := 0x016e#32, memClass := .none, status := some .stepped }
    , { pc := 0x0170#32, memClass := .none, status := some .stepped } ]) ++
  [{ pc := 0x0172#32, memClass := .none, status := some .stepped }]

/-- Exact `zero_w8` (`0x0166`) contract: writes `List.replicate 8 0#32` at `dst`. -/
theorem xyzz_zero_w8_spec {fs : XyzzFastState} {dst ra : BitVec 32} {clks : List (BitVec 30)}
    (hpc : fs.pc = 0x0166#32) (hdst : fs.getR .x10 = dst) (hra : fs.getR .x1 = ra)
    (hdAl : dst.toNat % 4 = 0) (hdLo : 0x0edc ≤ dst.toNat) (hdHi : dst.toNat + 32 ≤ 0x1000)
    (hret : ValidRetPc ra) (hclks : clks.length = 35) :
    ∃ fs' : XyzzFastState,
      XyzzRun zeroW8Pcs (zeroW8Obs dst) fs clks fs' ∧
      fs'.pc = ra ∧
      fs'.getR .x1 = ra ∧ fs'.getR .x2 = fs.getR .x2 ∧
      fs'.getR .x8 = fs.getR .x8 ∧ fs'.getR .x9 = fs.getR .x9 ∧
      fs'.getR .x26 = fs.getR .x26 ∧ fs'.getR .x27 = fs.getR .x27 ∧
      FifosEq fs' fs ∧
      fs'.mem = memWriteWords fs.mem (dst.toNat / 4) (List.replicate 8 0#32) := by
  let cInit := clks.take 2
  let cLp := (clks.drop 2).take 32
  let cRet := clks[34]'(by omega)
  have hclksSplit : clks = cInit ++ cLp ++ [cRet] := by
    have h1 := (List.take_append_drop 2 clks).symm
    have h2 := (List.take_append_drop 32 (clks.drop 2)).symm
    have h3 : (clks.drop 2).drop 32 = [cRet] := by
      apply List.ext_getElem (by simp [hclks])
      intro k hk _
      simp only [List.length_drop, hclks] at hk
      have hk0 : k = 0 := by omega
      subst hk0; simp [cRet]
    rw [h3] at h2
    rw [h2, ← List.append_assoc] at h1
    exact h1
  have hinit := xyzzRun_block_anyClks 0x0166 zeroW8InitSteps cInit fs hpc
    (by simp [cInit, zeroW8InitSteps, hclks]) rfl zeroW8Init_chk
    (by simp [blockReady0, blockReady, zeroW8InitSteps, fastOpReady])
  let fs1 := execXyzzBlock0 zeroW8InitSteps fs
  let S : Nat → XyzzFastState := fun i =>
    let fsW : XyzzFastState :=
      { fs1 with mem := memWriteWords fs.mem (dst.toNat / 4) (List.replicate i 0#32) }
    let fsR := (fsW.setR .x10 (dst + BitVec.ofNat 32 (4 * i))).setR .x12 (BitVec.ofNat 32 (8 - i))
    { fsR with pc := if i = 8 then 0x0172#32 else 0x016a#32 }
  have hS0 : S 0 = fs1 := by
    rcases fs with ⟨pc0, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
      r26, r27, m0, f0, f1, f2, f3⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hdst
    subst hpc hdst
    have hpc2 : (((0x0166#32 + 2#32) &&& ~~~1#32) + 2#32) &&& ~~~1#32 = 0x016a#32 := by decide
    simp only [S, fs1, execXyzzBlock0, execXyzzBlock, zeroW8InitSteps, List.length_cons,
      List.length_nil, List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR,
      SReg.toReg, BioRegs.get, BioRegs.set, memWriteWords, Nat.mul_zero, BitVec.add_zero,
      BitVec.zero_add, Nat.sub_zero, hpc2]
    rfl
  have hlpLen : cLp.length = 8 * 4 := by simp [cLp, hclks]
  have hloop : XyzzRun
      ((List.range 8).flatMap fun _ => [0x016a#32, 0x016c#32, 0x016e#32, 0x0170#32])
      ((List.range 8).flatMap fun i =>
        [ { pc := 0x016a#32
            memClass := .exact true (dst + BitVec.ofNat 32 (4 * i)) 4
            status := some .stepped }
        , { pc := 0x016c#32, memClass := .none, status := some .stepped }
        , { pc := 0x016e#32, memClass := .none, status := some .stepped }
        , { pc := 0x0170#32, memClass := .none, status := some .stepped } ])
      (S 0) ((List.range 8).flatMap fun i => (cLp.drop (i * 4)).take 4) (S 8) := by
    refine XyzzRun.loop_nat fun i hi => ?_
    let cSlice := (cLp.drop (i * 4)).take 4
    have hcLen : cSlice.length = 4 := chunk_length hlpLen hi
    let c3 := cSlice.take 3
    let cb := cSlice[3]'(by omega)
    have hcSplit : cSlice = c3 ++ [cb] := by
      have h := (List.take_append_drop 3 cSlice).symm
      have hd : cSlice.drop 3 = [cb] := by
        apply List.ext_getElem (by simp [hcLen])
        intro k hk _
        simp only [List.length_drop, hcLen] at hk
        have hk0 : k = 0 := by omega
        subst hk0; simp [cb]
      rwa [hd] at h
    have hsiPc : (S i).pc = 0x016a#32 := by simp [S, Nat.ne_of_lt hi]
    have hdEx := bv32_aligned_extract hdAl (off := 4 * i) (by omega) (by omega)
    have hblk := xyzzRun_block_anyClks 0x016a zeroW8BodySteps c3 (S i) hsiPc
      (by simp [c3, zeroW8BodySteps, hcLen]) rfl zeroW8Body_chk (by
        simp only [blockReady0, blockReady, zeroW8BodySteps, List.length_cons, List.length_nil,
          List.replicate, fastOpReady, XyzzFastState.getR, SReg.toReg, BioRegs.get, BitVec.add_zero]
        have hr0 : (S i).regs.X10 = dst + BitVec.ofNat 32 (4 * i) := by
          simp [S, XyzzFastState.setR, SReg.toReg, BioRegs.set]
        rw [hr0]
        refine ⟨⟨?_, hdEx.1, hdEx.2.1⟩, trivial, trivial, trivial⟩
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)]
        omega)
    have hmidPc : (execXyzzBlock0 zeroW8BodySteps (S i)).pc = 0x0170#32 := by
      simp [execXyzzBlock0, execXyzzBlock, zeroW8BodySteps, execXyzzOp, hsiPc]
    have hbne := xyzzRun_step1 0x0170 2 (.bne .x12 .x0 0xfffffffa#32) cb
      (execXyzzBlock0 zeroW8BodySteps (S i)) hmidPc zeroW8_bne_chk
      (fun _ _ _ h => by cases h) trivial
    have hstep := hblk.trans hbne
    have hstEq : execXyzzOp cb (.bne .x12 .x0 0xfffffffa#32) 2
        (execXyzzBlock0 zeroW8BodySteps (S i)) = S (i + 1) := by
      have hrepSucc : List.replicate (i + 1) 0#32 = List.replicate i 0#32 ++ [0#32] := by
        rw [List.replicate_succ']
      have hmemNext : (fun a => if a == BitVec.ofNat 10 (dst.toNat / 4 + i)
          then 0#32 else memWriteWords fs.mem (dst.toNat / 4) (List.replicate i 0#32) a) =
          memWriteWords fs.mem (dst.toNat / 4) (List.replicate (i + 1) 0#32) := by
        rw [hrepSucc, ← memWriteWords_append, List.length_replicate, memWriteWords_single]
      have hpc3 : (((((0x016a#32 + 2#32) &&& ~~~1#32) + 2#32) &&& ~~~1#32) + 2#32) &&& ~~~1#32 =
          0x0170#32 := by decide
      have hbnePc : (if (BitVec.ofNat 32 (8 - (i + 1)) != 0#32) = true
          then (0x0170#32 + 0xfffffffa#32) &&& ~~~1#32 else (0x0170#32 + 2#32) &&& ~~~1#32) =
          if i + 1 = 8 then 0x0172#32 else 0x016a#32 := by
        rw [show (0x0170#32 + 0xfffffffa#32) &&& ~~~1#32 = 0x016a#32 by decide,
          show (0x0170#32 + 2#32) &&& ~~~1#32 = 0x0172#32 by decide]
        by_cases hlast : i + 1 = 8
        · simp [hlast]
        · have hne : BitVec.ofNat 32 (8 - (i + 1)) ≠ 0#32 :=
            bv32_ofNat_ne_zero (by omega) (by omega)
          have hneB : (BitVec.ofNat 32 (8 - (i + 1)) != 0#32) = true := bne_iff_ne.mpr hne
          rw [hneB]
          simp [hlast]
      have hsub : 8 - i = (8 - (i + 1)) + 1 := by omega
      have h4i : 4 * i / 4 = i := by omega
      have hiNe : i ≠ 8 := Nat.ne_of_lt hi
      rcases fs with ⟨pc0, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
        r26, r27, m0, f0, f1, f2, f3⟩
      simp only [S, fs1, hiNe, ↓reduceIte, execXyzzBlock0, execXyzzBlock, zeroW8InitSteps,
        zeroW8BodySteps, List.length_cons, List.length_nil, List.replicate, execXyzzOp,
        XyzzFastState.getR, XyzzFastState.setR, XyzzFastState.writeMem, SReg.toReg, BioRegs.get,
        BioRegs.set, BitVec.add_zero, hpc3]
      rw [hdEx.2.2, h4i, bv32_add4_ofNat, hsub, bv32_sub1_ofNat, hbnePc, hmemNext]
      rfl
    have hobsEq : blockObs0 0x016a zeroW8BodySteps (S i) ++
        [fastOpObs 0x0170#32 (.bne .x12 .x0 0xfffffffa#32) (execXyzzBlock0 zeroW8BodySteps (S i))] =
        [ { pc := 0x016a#32
            memClass := .exact true (dst + BitVec.ofNat 32 (4 * i)) 4
            status := some .stepped }
        , { pc := 0x016c#32, memClass := .none, status := some .stepped }
        , { pc := 0x016e#32, memClass := .none, status := some .stepped }
        , { pc := 0x0170#32, memClass := .none, status := some .stepped } ] := by
      simp [blockObs0, blockObs, zeroW8BodySteps, fastOpObs, S,
        XyzzFastState.getR, XyzzFastState.setR, SReg.toReg, BioRegs.get, BioRegs.set]
    rw [hobsEq, hstEq, ← hcSplit] at hstep
    exact hstep
  rw [hS0, flatMap_chunks_eq 8 4 cLp hlpLen] at hloop
  have hS8Ra : (S 8).getR .x1 = ra := by
    simpa [S, fs1, execXyzzBlock0, execXyzzBlock, zeroW8InitSteps, execXyzzOp,
      XyzzFastState.getR, XyzzFastState.setR, SReg.toReg, BioRegs.get, BioRegs.set] using hra
  have hretStep := xyzzRun_ret_eq (clk := cRet) (by simp [S]) hS8Ra hret.1 hret.2.1 hret.2.2
    zeroW8_ret_chk
  have hfull := (hinit.trans hloop).trans hretStep
  rw [← hclksSplit] at hfull
  refine ⟨{ S 8 with pc := ra }, ?_, rfl, hS8Ra, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [zeroW8Pcs, zeroW8Obs, blockPcs, blockObs0, blockObs, zeroW8InitSteps, fastOpObs,
      execXyzzOp] using hfull
  all_goals
    simp [S, fs1, execXyzzBlock0, execXyzzBlock, zeroW8InitSteps, execXyzzOp,
      XyzzFastState.getR, XyzzFastState.setR, SReg.toReg, BioRegs.get, BioRegs.set, FifosEq]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzEcdsa1Bio
