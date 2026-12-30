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
    change execXyzzBlock cs₁ steps (execXyzzOp c₁ fop sz fs) =
      execXyzzBlock cs₂ steps (execXyzzOp c₂ fop sz fs)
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
    change fastOpObs _ fop fs :: blockObs (pc + sz) cs₁ steps (execXyzzOp c₁ fop sz fs) =
      fastOpObs _ fop fs :: blockObs (pc + sz) cs₂ steps (execXyzzOp c₂ fop sz fs)
    rw [execXyzzOp_clk_indep hall.1 c₁ c₂ sz fs]
    exact congrArg (_ :: ·)
      (blockObs_clk_indep steps (pc + sz) cs₁ cs₂ _ (Nat.succ.inj h1) (Nat.succ.inj h2) hall.2)

private theorem blockReady_clk_indep :
    ∀ (steps : List (Nat × XyzzFastOp)) (clks₁ clks₂ : List (BitVec 30)) (fs : XyzzFastState),
      clks₁.length = steps.length → clks₂.length = steps.length →
      steps.all (fun p => isClkIndepOp p.2) = true →
      (blockReady clks₁ steps fs ↔ blockReady clks₂ steps fs)
  | [], [], [], _, _, _, _ => Iff.rfl
  | (sz, fop) :: steps, c₁ :: cs₁, c₂ :: cs₂, fs, h1, h2, hall => by
    simp only [List.all_cons, Bool.and_eq_true] at hall
    change (fastOpReady fop fs ∧ blockReady cs₁ steps (execXyzzOp c₁ fop sz fs)) ↔
      (fastOpReady fop fs ∧ blockReady cs₂ steps (execXyzzOp c₂ fop sz fs))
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
      list_flatMap_congr rest fun x hx => h x (List.mem_cons_of_mem _ hx)]

/-- Split a clock list of length `n * m` into `n` contiguous slices of length `m`. -/
theorem flatMap_chunks_eq {α : Type} (n m : Nat) (xs : List α) (hlen : xs.length = n * m) :
    (List.range n).flatMap (fun i => (xs.drop (i * m)).take m) = xs := by
  induction n generalizing xs with
  | zero =>
    cases xs with
    | nil => rfl
    | cons _ _ => simp at hlen
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    have hmul : (k + 1) * m = k * m + m := Nat.succ_mul k m
    have hpref : (List.range k).flatMap (fun i => (xs.drop (i * m)).take m) = xs.take (k * m) := by
      rw [list_flatMap_congr (g :=
        fun i => ((xs.take (k * m)).drop (i * m)).take m) _ fun i hi => by
        have hik : i < k := List.mem_range.mp hi
        have him : i * m + m ≤ k * m := by
          simpa [Nat.add_mul, Nat.one_mul] using Nat.mul_le_mul_right m hik
        rw [List.drop_take, List.take_take]; congr 1; omega]
      exact ih (xs.take (k * m)) (by rw [List.length_take, hlen, hmul]; omega)
    have htail : (xs.drop (k * m)).take m = xs.drop (k * m) :=
      List.take_of_length_le (by rw [List.length_drop, hlen, hmul]; omega)
    rw [hpref, htail, List.take_append_drop]

theorem chunk_length {α : Type} {n m i : Nat} {xs : List α}
    (hlen : xs.length = n * m) (hi : i < n) :
    ((xs.drop (i * m)).take m).length = m := by
  have him : i * m + m ≤ n * m := by
    simpa [Nat.add_mul, Nat.one_mul] using Nat.mul_le_mul_right m hi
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
  have hmask : (fs.getR .x1 + 0#32) &&& ~~~1#32 = ra := by rw [hra, BitVec.add_zero]; wnf_omega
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
    have hne : a ≠ BitVec.ofNat 10 wIdx := fun h => by
      have hn := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at hn; omega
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
  rw [BitVec.ofNat_add, BitVec.add_assoc,
    show (1#32 + 0xffffffff#32 : BitVec 32) = 0#32 by decide, BitVec.add_zero]

theorem bv32_ofNat_ne_zero {k : Nat} (hpos : 0 < k) (hlt : k < 2 ^ 32) :
    BitVec.ofNat 32 k ≠ 0#32 := fun h => by
  have hn := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at hn
  simp at hn; omega

private theorem list_split_last {α : Type} {xs : List α} {n : Nat} (h : xs.length = n + 1) :
    xs = xs.take n ++ [xs[n]'(by omega)] := by
  have h1 := (List.take_append_drop n xs).symm
  have hd : xs.drop n = [xs[n]'(by omega)] := by
    apply List.ext_getElem (by simp [h])
    intro k hk _
    simp only [List.length_drop, h] at hk
    have hk0 : k = 0 := by omega
    subst hk0; simp
  rwa [hd] at h1

private theorem bne_loop_pc {tgt fall : BitVec 32} {n i : Nat} (hi : i < n)
    (hnLt : n < 2 ^ 32) :
    (if (BitVec.ofNat 32 (n - i) + 0xffffffff#32 != 0#32) = true then tgt else fall) =
      if i + 1 = n then fall else tgt := by
  rw [show n - i = (n - (i + 1)) + 1 by omega, bv32_sub1_ofNat]
  by_cases hlast : i + 1 = n
  · simp [hlast]
  · rw [bne_iff_ne.mpr (bv32_ofNat_ne_zero (by omega) (by omega))]; simp [hlast]

private theorem add_off_lo {dst : BitVec 32} {i : Nat}
    (hdLo : 0x0edc ≤ dst.toNat) (hdHi : dst.toNat + 4 * i < 0x1000) :
    0x0edc ≤ (dst + BitVec.ofNat 32 (4 * i)).toNat := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]
  omega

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
  rcases fs with ⟨pc0, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
    r26, r27, m0, f0, f1, f2, f3⟩
  change pc0 = 0x0158#32 at hpc; change r10 = dst at hdst; change r11 = src at hsrc
  change r12 = BitVec.ofNat 32 n at hcnt; change r1 = ra at hra
  subst pc0 r10 r11 r12 r1
  let fs0 : XyzzFastState :=
    ⟨0x0158#32, ⟨ra, r2, r3, r4, r5, r6, r7, r8, r9, dst, src, BitVec.ofNat 32 n, r13, r14, r15⟩,
      r26, r27, m0, f0, f1, f2, f3⟩
  let S : Nat → XyzzFastState := fun i =>
    ⟨if i = n then 0x0164#32 else 0x0158#32,
     ⟨ra, r2, r3, r4, r5, r6, r7, r8, r9, dst + BitVec.ofNat 32 (4 * i),
      src + BitVec.ofNat 32 (4 * i), BitVec.ofNat 32 (n - i),
      if i = 0 then r13 else ws.getD (i - 1) 0#32, r14, r15⟩,
     r26, r27, memWriteWords m0 (dst.toNat / 4) (ws.take i), f0, f1, f2, f3⟩
  have hS0 : S 0 = fs0 := by
    simp only [S, fs0, show (0 : Nat) ≠ n by omega, ↓reduceIte, Nat.mul_zero, BitVec.add_zero,
      Nat.sub_zero, List.take_zero, memWriteWords]
  let clksLp := clks.take (6 * n)
  let clkRet := clks[6 * n]'(by omega)
  have hlpLen : clksLp.length = n * 6 := by simp [clksLp, hclks]; omega
  have hpc5 : (((((((((0x0158#32 + 2#32) &&& ~~~1#32) + 2#32) &&& ~~~1#32) + 2#32)
      &&& ~~~1#32) + 2#32) &&& ~~~1#32) + 2#32) &&& ~~~1#32 = 0x0162#32 := by decide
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
    have hsEx := bv32_aligned_extract hsAl (off := 4 * i) (by omega) (by omega)
    have hdEx := bv32_aligned_extract hdAl (off := 4 * i) (by omega) (by omega)
    have hloD := add_off_lo hdLo (show dst.toNat + 4 * i < 0x1000 by omega)
    have hs0 : src + BitVec.ofNat 32 (4 * i) + 0#32 = src + BitVec.ofNat 32 (4 * i) :=
      BitVec.add_zero _
    have hd0 : dst + BitVec.ofNat 32 (4 * i) + 0#32 = dst + BitVec.ofNat 32 (4 * i) :=
      BitVec.add_zero _
    have hsiPc : (S i).pc = 0x0158#32 := by simp [S, Nat.ne_of_lt hi]
    have hblk := xyzzRun_block_anyClks 0x0158 copyWBodySteps (cSlice.take 5) (S i) hsiPc
      (by simp [copyWBodySteps, hcLen]) rfl copyWBody_chk (by
        change ((src + BitVec.ofNat 32 (4 * i) + 0#32).toNat < 0x1000 ∧
            (src + BitVec.ofNat 32 (4 * i) + 0#32).extractLsb' 0 2 = 0#2) ∧
          (0x0edc ≤ (dst + BitVec.ofNat 32 (4 * i) + 0#32).toNat ∧
            (dst + BitVec.ofNat 32 (4 * i) + 0#32).toNat < 0x1000 ∧
            (dst + BitVec.ofNat 32 (4 * i) + 0#32).extractLsb' 0 2 = 0#2) ∧
          True ∧ True ∧ True ∧ True
        rw [hs0, hd0]
        exact ⟨⟨hsEx.1, hsEx.2.1⟩, ⟨hloD, hdEx.1, hdEx.2.1⟩, trivial, trivial, trivial, trivial⟩)
    have hmidPc : (execXyzzBlock0 copyWBodySteps (S i)).pc = 0x0162#32 := by
      change ((((((((((S i).pc + 2#32) &&& ~~~1#32) + 2#32) &&& ~~~1#32) + 2#32)
        &&& ~~~1#32) + 2#32) &&& ~~~1#32) + 2#32) &&& ~~~1#32 = 0x0162#32
      rw [hsiPc, hpc5]
    have hstep := hblk.trans (xyzzRun_step1 0x0162 2 (.bne .x12 .x0 0xfffffff6#32)
      (cSlice[5]'(by omega)) _ hmidPc copyW_bne_chk (fun _ _ _ h => by cases h) trivial)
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
      change [XyzzObsStepClass.mk 0x0158#32
        (classifyXyzzMemAccess (some (false, src + BitVec.ofNat 32 (4 * i) + 0#32, 4))) _,
        XyzzObsStepClass.mk 0x015a#32 (.exact true (dst + BitVec.ofNat 32 (4 * i) + 0#32) 4) _,
        _, _, _, _] = _
      rw [hs0, hd0]; rfl
    have hstEq : execXyzzOp (cSlice[5]'(by omega)) (.bne .x12 .x0 0xfffffff6#32) 2
        (execXyzzBlock0 copyWBodySteps (S i)) = S (i + 1) := by
      have htakeLen : (ws.take i).length = i := by rw [List.length_take, hwsLen]; omega
      have hmemRead : memWriteWords m0 (dst.toNat / 4) (ws.take i)
          (BitVec.ofNat 10 (src.toNat / 4 + i)) = ws[i]'(by omega) := by
        rw [memWriteWords_out (by omega) (by
          simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : src.toNat / 4 + i < 1024)]
          omega)]
        exact (fsReadWords_getElem fs0 (src.toNat / 4) n i hi).symm
      have hmemNext : (fun a => if a == BitVec.ofNat 10 (dst.toNat / 4 + i)
          then ws[i]'(by omega) else memWriteWords m0 (dst.toNat / 4) (ws.take i) a) =
          memWriteWords m0 (dst.toNat / 4) (ws.take (i + 1)) := by
        rw [List.take_succ_eq_append_getElem (by omega), ← memWriteWords_append, htakeLen,
          memWriteWords_single]
      have hgetD : ws.getD i 0#32 = ws[i]'(by omega) := by
        simp [List.getD_eq_getElem?_getD, show i < ws.length by omega]
      have h4i : 4 * i / 4 = i := by omega
      change XyzzFastState.mk
        (if (BitVec.ofNat 32 (n - i) + 0xffffffff#32 != 0#32) = true
          then ((execXyzzBlock0 copyWBodySteps (S i)).pc + 0xfffffff6#32) &&& ~~~1#32
          else ((execXyzzBlock0 copyWBodySteps (S i)).pc + 2#32) &&& ~~~1#32)
        ⟨ra, r2, r3, r4, r5, r6, r7, r8, r9,
          dst + BitVec.ofNat 32 (4 * i) + 4#32, src + BitVec.ofNat 32 (4 * i) + 4#32,
          BitVec.ofNat 32 (n - i) + 0xffffffff#32,
          memWriteWords m0 (dst.toNat / 4) (ws.take i)
            ((src + BitVec.ofNat 32 (4 * i) + 0#32).extractLsb' 2 10), r14, r15⟩
        r26 r27
        (fun a => if a == (dst + BitVec.ofNat 32 (4 * i) + 0#32).extractLsb' 2 10
          then memWriteWords m0 (dst.toNat / 4) (ws.take i)
            ((src + BitVec.ofNat 32 (4 * i) + 0#32).extractLsb' 2 10)
          else memWriteWords m0 (dst.toNat / 4) (ws.take i) a)
        f0 f1 f2 f3 = S (i + 1)
      rw [hmidPc, show (0x0162#32 + 0xfffffff6#32) &&& ~~~1#32 = 0x0158#32 by decide,
        show (0x0162#32 + 2#32) &&& ~~~1#32 = 0x0164#32 by decide,
        bne_loop_pc hi (by omega), hs0, hd0, hsEx.2.2, hdEx.2.2, h4i, hmemRead, hmemNext,
        bv32_add4_ofNat, bv32_add4_ofNat,
        show n - i = (n - (i + 1)) + 1 by omega, bv32_sub1_ofNat]
      dsimp only [S]
      simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
        hgetD]
    rw [hobsEq, hstEq, ← list_split_last hcLen] at hstep
    exact hstep
  rw [hS0, flatMap_chunks_eq n 6 clksLp hlpLen] at hloop
  have hfull := hloop.trans (xyzzRun_ret_eq (clk := clkRet) (by simp [S]) rfl
    hret.1 hret.2.1 hret.2.2 copyW_ret_chk)
  rw [← list_split_last hclks] at hfull
  refine ⟨{ S n with pc := ra }, hfull, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    ⟨rfl, rfl, rfl, rfl⟩, ?_⟩
  change memWriteWords m0 (dst.toNat / 4) (ws.take n) = _
  rw [List.take_of_length_le (Nat.le_of_eq hwsLen)]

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
    rcases fs with ⟨pc0, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
      r26, r27, m0, f0, f1, f2, f3⟩
    change pc0 = 0x0156#32 at hpc; change r10 = dst at hdst; change r11 = src at hsrc
    change r1 = ra at hra; subst pc0 r10 r11 r1
    let fs0 : XyzzFastState :=
      ⟨0x0156#32, ⟨ra, r2, r3, r4, r5, r6, r7, r8, r9, dst, src, r12, r13, r14, r15⟩,
        r26, r27, m0, f0, f1, f2, f3⟩
    have h1 := xyzzRun_step1 0x0156 2 (.addi .x12 .x0 8#32) c0 fs0 rfl copyW8_li_chk
      (fun _ _ _ h => by cases h) trivial
    obtain ⟨fs', h2, hp', hr1, hr2, hr8, hr9, hr14, hr15, hr26, hr27, hf, hm⟩ :=
      xyzz_copy_w_spec (fs := execXyzzOp c0 (.addi .x12 .x0 8#32) 2 fs0) (clks := cs)
        (by change (0x0156#32 + 2#32) &&& ~~~1#32 = 0x0158#32; decide)
        rfl rfl (BitVec.zero_add 8#32) rfl (by decide) hdAl hdLo hdHi hsAl hsHi
        hdisj hret (by simp only [List.length_cons] at hclks; omega)
    exact ⟨fs', h1.trans h2, hp', hr1, hr2, hr8, hr9, hr14, hr15, hr26, hr27, hf, hm⟩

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
    have h2 := list_split_last (xs := clks.drop 2) (n := 32) (by rw [List.length_drop, hclks])
    have h3 : (clks.drop 2)[32]'(by rw [List.length_drop, hclks]; omega) = cRet := by simp [cRet]
    rw [h3] at h2
    rw [h2, ← List.append_assoc] at h1
    exact h1
  rcases fs with ⟨pc0, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
    r26, r27, m0, f0, f1, f2, f3⟩
  change pc0 = 0x0166#32 at hpc; change r10 = dst at hdst; change r1 = ra at hra
  subst pc0 r10 r1
  let fs0 : XyzzFastState :=
    ⟨0x0166#32, ⟨ra, r2, r3, r4, r5, r6, r7, r8, r9, dst, r11, r12, r13, r14, r15⟩,
      r26, r27, m0, f0, f1, f2, f3⟩
  have hinit := xyzzRun_block_anyClks 0x0166 zeroW8InitSteps cInit fs0 rfl
    (by simp [cInit, zeroW8InitSteps, hclks]) rfl zeroW8Init_chk ⟨trivial, trivial, trivial⟩
  let S : Nat → XyzzFastState := fun i =>
    ⟨if i = 8 then 0x0172#32 else 0x016a#32,
     ⟨ra, r2, r3, r4, r5, r6, r7, r8, r9, dst + BitVec.ofNat 32 (4 * i), r11,
      BitVec.ofNat 32 (8 - i), 0#32, r14, r15⟩,
     r26, r27, memWriteWords m0 (dst.toNat / 4) (List.replicate i 0#32), f0, f1, f2, f3⟩
  have hS0 : S 0 = execXyzzBlock0 zeroW8InitSteps fs0 := by
    have hpc2 : (((0x0166#32 + 2#32) &&& ~~~1#32) + 2#32) &&& ~~~1#32 = 0x016a#32 := by decide
    change XyzzFastState.mk 0x016a#32
      ⟨ra, r2, r3, r4, r5, r6, r7, r8, r9, dst + 0#32, r11, 8#32, 0#32, r14, r15⟩
      r26 r27 m0 f0 f1 f2 f3 =
      XyzzFastState.mk ((((0x0166#32 + 2#32) &&& ~~~1#32) + 2#32) &&& ~~~1#32)
      ⟨ra, r2, r3, r4, r5, r6, r7, r8, r9, dst, r11, 0#32 + 8#32, 0#32 + 0#32, r14, r15⟩
      r26 r27 m0 f0 f1 f2 f3
    rw [hpc2, BitVec.add_zero, BitVec.zero_add, BitVec.zero_add]
  have hlpLen : cLp.length = 8 * 4 := by simp [cLp, hclks]
  have hpc3 : (((((0x016a#32 + 2#32) &&& ~~~1#32) + 2#32) &&& ~~~1#32) + 2#32) &&& ~~~1#32 =
      0x0170#32 := by decide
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
    have hdEx := bv32_aligned_extract hdAl (off := 4 * i) (by omega) (by omega)
    have hloD := add_off_lo hdLo (show dst.toNat + 4 * i < 0x1000 by omega)
    have hd0 : dst + BitVec.ofNat 32 (4 * i) + 0#32 = dst + BitVec.ofNat 32 (4 * i) :=
      BitVec.add_zero _
    have hsiPc : (S i).pc = 0x016a#32 := by simp [S, Nat.ne_of_lt hi]
    have hblk := xyzzRun_block_anyClks 0x016a zeroW8BodySteps (cSlice.take 3) (S i) hsiPc
      (by simp [zeroW8BodySteps, hcLen]) rfl zeroW8Body_chk (by
        change (0x0edc ≤ (dst + BitVec.ofNat 32 (4 * i) + 0#32).toNat ∧
            (dst + BitVec.ofNat 32 (4 * i) + 0#32).toNat < 0x1000 ∧
            (dst + BitVec.ofNat 32 (4 * i) + 0#32).extractLsb' 0 2 = 0#2) ∧
          True ∧ True ∧ True
        rw [hd0]; exact ⟨⟨hloD, hdEx.1, hdEx.2.1⟩, trivial, trivial, trivial⟩)
    have hmidPc : (execXyzzBlock0 zeroW8BodySteps (S i)).pc = 0x0170#32 := by
      change ((((((S i).pc + 2#32) &&& ~~~1#32) + 2#32) &&& ~~~1#32) + 2#32) &&& ~~~1#32 =
        0x0170#32
      rw [hsiPc, hpc3]
    have hstep := hblk.trans (xyzzRun_step1 0x0170 2 (.bne .x12 .x0 0xfffffffa#32)
      (cSlice[3]'(by omega)) _ hmidPc zeroW8_bne_chk (fun _ _ _ h => by cases h) trivial)
    have hobsEq : blockObs0 0x016a zeroW8BodySteps (S i) ++
        [fastOpObs 0x0170#32 (.bne .x12 .x0 0xfffffffa#32) (execXyzzBlock0 zeroW8BodySteps (S i))] =
        [ { pc := 0x016a#32
            memClass := .exact true (dst + BitVec.ofNat 32 (4 * i)) 4
            status := some .stepped }
        , { pc := 0x016c#32, memClass := .none, status := some .stepped }
        , { pc := 0x016e#32, memClass := .none, status := some .stepped }
        , { pc := 0x0170#32, memClass := .none, status := some .stepped } ] := by
      change [XyzzObsStepClass.mk 0x016a#32 (.exact true (dst + BitVec.ofNat 32 (4 * i) +
        0#32) 4) _,
        _, _, _] = _
      rw [hd0]; rfl
    have hstEq : execXyzzOp (cSlice[3]'(by omega)) (.bne .x12 .x0 0xfffffffa#32) 2
        (execXyzzBlock0 zeroW8BodySteps (S i)) = S (i + 1) := by
      have hmemNext : (fun a => if a == BitVec.ofNat 10 (dst.toNat / 4 + i)
          then 0#32 else memWriteWords m0 (dst.toNat / 4) (List.replicate i 0#32) a) =
          memWriteWords m0 (dst.toNat / 4) (List.replicate (i + 1) 0#32) := by
        rw [List.replicate_succ', ← memWriteWords_append, List.length_replicate,
          memWriteWords_single]
      have h4i : 4 * i / 4 = i := by omega
      change XyzzFastState.mk
        (if (BitVec.ofNat 32 (8 - i) + 0xffffffff#32 != 0#32) = true
          then ((execXyzzBlock0 zeroW8BodySteps (S i)).pc + 0xfffffffa#32) &&& ~~~1#32
          else ((execXyzzBlock0 zeroW8BodySteps (S i)).pc + 2#32) &&& ~~~1#32)
        ⟨ra, r2, r3, r4, r5, r6, r7, r8, r9,
          dst + BitVec.ofNat 32 (4 * i) + 4#32, r11, BitVec.ofNat 32 (8 - i) + 0xffffffff#32,
          0#32, r14, r15⟩
        r26 r27
        (fun a => if a == (dst + BitVec.ofNat 32 (4 * i) + 0#32).extractLsb' 2 10
          then 0#32 else memWriteWords m0 (dst.toNat / 4) (List.replicate i 0#32) a)
        f0 f1 f2 f3 = S (i + 1)
      rw [hmidPc, show (0x0170#32 + 0xfffffffa#32) &&& ~~~1#32 = 0x016a#32 by decide,
        show (0x0170#32 + 2#32) &&& ~~~1#32 = 0x0172#32 by decide,
        bne_loop_pc hi (by decide), hd0, hdEx.2.2, h4i, hmemNext, bv32_add4_ofNat,
        show 8 - i = (8 - (i + 1)) + 1 by omega, bv32_sub1_ofNat]
    rw [hobsEq, hstEq, ← list_split_last hcLen] at hstep
    exact hstep
  rw [hS0, flatMap_chunks_eq 8 4 cLp hlpLen] at hloop
  have hfull := (hinit.trans hloop).trans (xyzzRun_ret_eq (clk := cRet) (by simp [S]) rfl
    hret.1 hret.2.1 hret.2.2 zeroW8_ret_chk)
  rw [← hclksSplit] at hfull
  refine ⟨{ S 8 with pc := ra }, hfull, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    ⟨rfl, rfl, rfl, rfl⟩, rfl⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzEcdsa1Bio
