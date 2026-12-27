/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_1Bio.BioStepper
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_1Bio.RodataCert
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_1Bio.ScalarSBase

/-!
# Compositional Execution Engine & Instruction Certificates for `ed25519_1core`

Provides:
1. 1-shot kernel-checked `WordTree` certificates covering ALL 911 static executable instructions
   (`core1Blk1`, `core1Blk2`, `core1Blk3`) plus the halt trap `c.unimp` at `0x708` of
   `ImageDataEd25519.ed25519_1core`.
2. O(1) slice certification (`checkFastBlockTree_slice` / `checkFastBlockTree_singleton`) so
   every subroutine basic block and control instruction inherits certification with zero extra
   `decide +kernel` work.
3. Compositional `Core1Exec` and clock-independent `Core1Pure` execution judgments with
   `refl`, `trans`, `of_straight`, `of_step`, and `iter` (parametric loop induction), allowing
   ~550,000-step constant-time execution proofs to compose in milliseconds with a closed
   secret-independent PC trace.
4. Abstract `FastState` rewrite & 8-limb memory-slice helpers (`memSlice8`, `memSlice8_val`,
   `memSlice8_frame`, `getR_setR_ite`, `mem_writeMem_ite`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_1Bio

open Kraken.RISCV
open LeanQbe.T.Examples.Crypto.Ed25519
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency
  (limbs32Val words32ToBytes wordToBytesLE littleEndian_words32ToBytes)

@[expose] public section

/-! ## 1. `ed25519_1core` `WordTree` & 1-Shot Static Instruction Certificates -/

/-- Precomputed 1024-word binary lookup tree for `ed25519_1core`. -/
def core1Tree : WordTree := WordTree.ofList 10 (bioImgWords ed25519_1core)

theorem core1Tree_get :
    ∀ i, i < 1024 → core1Tree.get 10 i = (bioImgWords ed25519_1core).getD i 0#32 :=
  fun i hi => WordTree.get_ofList 10 (bioImgWords ed25519_1core) i hi

/-- All 628 executable instructions `[0x000..0x62c)` (`_start` through `jal a0, .Lafter_e0`). -/
def core1Blk1 : List FastEntry := decodeRangeTree core1Tree 0x000 628

/-- All 90 executable instructions `[0x64c..0x708)` (SafeGCD loop + final encode & FIFO push). -/
def core1Blk2 : List FastEntry := decodeRangeTree core1Tree 0x64c 90

/-- All 193 executable instructions `[0x70a..0x8f8)` (cold helpers: `fe_freeze`, SafeGCD, copy). -/
def core1Blk3 : List FastEntry := decodeRangeTree core1Tree 0x70a 193

/-- Exact image size (`0xf18 = 3864` bytes, stack peak `0xf30..0x1000`). -/
theorem core1_imageBytes_eq : ed25519_1core.imageBytes = 3864 := rfl

/-- 1-shot kernel certificate for ALL 911 static executable instructions of `ed25519_1core`. -/
theorem core1_all_instrs_ok :
    checkFastBlockTree core1Tree ed25519_1core.imageBytes core1Blk1 = true ∧
    checkFastBlockTree core1Tree ed25519_1core.imageBytes core1Blk2 = true ∧
    checkFastBlockTree core1Tree ed25519_1core.imageBytes core1Blk3 = true := by
  decide +kernel

/-- Kernel certificate for the halt trap `c.unimp` (`0x0000`) at `pc = 0x708`. -/
theorem core1_trap_ok : checkTrapAt ed25519_1core 0x708 = true := by decide +kernel

theorem checkFastBlockTree_slice (t : WordTree) (n : Nat) (blk : List FastEntry) (i len : Nat)
    (h : checkFastBlockTree t n blk = true) :
    checkFastBlockTree t n ((blk.drop i).take len) = true := by
  simp only [checkFastBlockTree, List.all_eq_true] at h ⊢
  intro x hx
  exact h x (List.mem_of_mem_drop (List.mem_of_mem_take hx))

theorem checkFastBlockTree_singleton (t : WordTree) (n : Nat) (blk : List FastEntry) (i : Nat)
    (e : FastEntry) (he : (blk.drop i).take 1 = [e])
    (h : checkFastBlockTree t n blk = true) :
    checkFastBlockTree t n [e] = true := by
  rw [← he]
  exact checkFastBlockTree_slice t n blk i 1 h

/-! ## 2. Compositional Execution Judgments (`Core1Exec` & `Core1Pure`) -/

/-- True iff `op` does not read the hardware cycle counter (`x31`). -/
def FastOp.isClockFree : FastOp → Bool
  | .readClk _ | .pushClk _ => false
  | _ => true

theorem execFastOp_clockFree (cid : CoreId) (e1 e2 : BioCoreEnv) (op : FastOp) (sz : Nat)
    (fs : FastState) (h : op.isClockFree = true) :
    execFastOp cid e1 op sz fs = execFastOp cid e2 op sz fs := by
  cases op <;> simp_all [FastOp.isClockFree, execFastOp]

/-- Compositional `BioCoreExecPure` execution judgment on `FastState` for `ed25519_1core`. -/
def Core1Exec (cid : CoreId) (pcs : List (BitVec 32))
    (fs fs' : FastState) (envs : List BioCoreEnv) : Prop :=
  envs.length = pcs.length ∧
  ∀ c₀ sh₀, FastRel cid c₀ sh₀ fs → BioImageLoaded cid sh₀ ed25519_1core →
    ∃ c₁ sh₁, BioCoreExecPure cid pcs c₀ sh₀ c₁ sh₁ envs ∧
      FastRel cid c₁ sh₁ fs' ∧
      BioImageLoaded cid sh₁ ed25519_1core ∧
      BioSharedFrame cid sh₀ sh₁

/-- Clock-independent compositional execution judgment (holds for EVERY `envs` of length
`pcs.length`, eliminating manual env-slicing across subroutines and loops). -/
def Core1Pure (cid : CoreId) (pcs : List (BitVec 32)) (fs fs' : FastState) : Prop :=
  ∀ envs : List BioCoreEnv, envs.length = pcs.length → Core1Exec cid pcs fs fs' envs

theorem Core1Exec.refl (cid : CoreId) (fs : FastState) : Core1Exec cid [] fs fs [] :=
  ⟨rfl, fun c₀ sh₀ hRel hLoad => ⟨c₀, sh₀, .nil c₀ sh₀, hRel, hLoad, .refl cid sh₀⟩⟩

theorem Core1Exec.trans {cid pcs₁ pcs₂ fs₀ fs₁ fs₂ envs₁ envs₂}
    (h1 : Core1Exec cid pcs₁ fs₀ fs₁ envs₁)
    (h2 : Core1Exec cid pcs₂ fs₁ fs₂ envs₂) :
    Core1Exec cid (pcs₁ ++ pcs₂) fs₀ fs₂ (envs₁ ++ envs₂) :=
  ⟨by simp [h1.1, h2.1], fun c₀ sh₀ hRel₀ hLoad₀ => by
    have ⟨c₁, sh₁, hex1, hRel₁, hLoad₁, hFr₁⟩ := h1.2 c₀ sh₀ hRel₀ hLoad₀
    have ⟨c₂, sh₂, hex2, hRel₂, hLoad₂, hFr₂⟩ := h2.2 c₁ sh₁ hRel₁ hLoad₁
    exact ⟨c₂, sh₂, hex1.trans hex2, hRel₂, hLoad₂, hFr₁.trans hFr₂⟩⟩

theorem Core1Exec.of_block (cid : CoreId) (blk : List FastEntry) (envs : List BioCoreEnv)
    (fs : FastState)
    (hTree : checkFastBlockTree core1Tree ed25519_1core.imageBytes blk = true)
    (hLen : envs.length = blk.length)
    (hReady : fastBlockReady cid ed25519_1core.imageBytes blk envs fs) :
    Core1Exec cid (fastBlockPcs blk) fs (execFastBlock cid blk envs fs) envs :=
  ⟨by simpa [fastBlockPcs] using hLen, fun c₀ sh₀ hRel hLoad =>
    bioCoreExecPure_of_fastBlock cid ed25519_1core blk envs c₀ sh₀ fs hRel hLoad
      (checkFastBlockTree_sound ed25519_1core core1Tree core1Tree_get blk hTree) hReady⟩

theorem Core1Exec.of_step (cid : CoreId) (off : Nat) (op : FastOp) (sz : Nat)
    (env : BioCoreEnv) (fs : FastState)
    (hTree : checkFastBlockTree core1Tree ed25519_1core.imageBytes [(off, op, sz)] = true)
    (hpc : fs.pc = BitVec.ofNat 32 off)
    (hr : fastOpReady ed25519_1core.imageBytes op fs) :
    Core1Exec cid [BitVec.ofNat 32 off] fs (execFastOp cid env op sz fs) [env] :=
  Core1Exec.of_block cid [(off, op, sz)] [env] fs hTree rfl ⟨hpc, hr, trivial⟩

theorem Core1Pure.refl (cid : CoreId) (fs : FastState) : Core1Pure cid [] fs fs :=
  fun envs hlen => by
    cases envs with
    | nil => exact Core1Exec.refl cid fs
    | cons _ _ => simp at hlen

theorem Core1Pure.trans {cid pcs₁ pcs₂ fs₀ fs₁ fs₂}
    (h1 : Core1Pure cid pcs₁ fs₀ fs₁) (h2 : Core1Pure cid pcs₂ fs₁ fs₂) :
    Core1Pure cid (pcs₁ ++ pcs₂) fs₀ fs₂ := fun envs hlen => by
  have hsp : envs = envs.take pcs₁.length ++ envs.drop pcs₁.length :=
    (List.take_append_drop pcs₁.length envs).symm
  have ht : (envs.take pcs₁.length).length = pcs₁.length := by
    simp only [List.length_take, List.length_append] at hlen ⊢
    omega
  have hd : (envs.drop pcs₁.length).length = pcs₂.length := by
    simp only [List.length_drop, List.length_append] at hlen ⊢
    omega
  rw [hsp]
  exact (h1 _ ht).trans (h2 _ hd)

theorem Core1Pure.of_step (cid : CoreId) (off : Nat) (op : FastOp) (sz : Nat) (fs : FastState)
    (hTree : checkFastBlockTree core1Tree ed25519_1core.imageBytes [(off, op, sz)] = true)
    (hCF : op.isClockFree = true)
    (hpc : fs.pc = BitVec.ofNat 32 off)
    (hr : fastOpReady ed25519_1core.imageBytes op fs) :
    Core1Pure cid [BitVec.ofNat 32 off] fs (execFastOp cid {} op sz fs) := fun envs hlen => by
  rcases envs with _ | ⟨e, _ | _⟩
  · simp at hlen
  · rw [← execFastOp_clockFree cid e {} op sz fs hCF]
    exact Core1Exec.of_step cid off op sz e fs hTree hpc hr
  · simp at hlen

theorem Core1Pure.of_straight (cid : CoreId) (blk : List FastEntry) (startOff endOff : Nat)
    (ops : List FastOp) (fs : FastState)
    (hTree : checkFastBlockTree core1Tree ed25519_1core.imageBytes blk = true)
    (hStr : checkStraightBlock blk startOff endOff = true)
    (hOps : stripNops (blk.map fun e => e.2.1) = ops)
    (hpc : fs.pc = BitVec.ofNat 32 startOff)
    (hr : opsReady ed25519_1core.imageBytes ops fs) :
    Core1Pure cid (fastBlockPcs blk) fs { execOpsPure ops fs with pc := BitVec.ofNat 32 endOff } :=
  fun envs hlen => by
    have hlen' : envs.length = blk.length := by simpa [fastBlockPcs] using hlen
    have hrFull : opsReady ed25519_1core.imageBytes (blk.map fun e => e.2.1) fs := by
      rw [← opsReady_stripNops, hOps]
      exact hr
    have ⟨hR, hEq⟩ :=
      execFastBlock_eq_execOpsPure cid ed25519_1core.imageBytes blk envs fs startOff endOff
        hStr hlen' hpc hrFull
    have hStrip : execOpsPure (blk.map fun e => e.2.1) fs = execOpsPure ops fs := by
      rw [← execOpsPure_stripNops, hOps]
    rw [hStrip] at hEq
    rw [← hEq]
    exact Core1Exec.of_block cid blk envs fs hTree hlen' hR

/-- Parametric loop induction combinator for `Core1Pure`: runs `n` iterations with public
per-iteration PC trace `stepPcs i`, yielding closed secret-independent trace
`(List.range n).flatMap stepPcs`. -/
theorem Core1Pure.iter (cid : CoreId) (stepPcs : Nat → List (BitVec 32))
    (Inv : Nat → FastState → Prop)
    (hStep : ∀ i fs, Inv i fs → ∃ fs', Core1Pure cid (stepPcs i) fs fs' ∧ Inv (i + 1) fs') :
    ∀ n fs, Inv 0 fs →
      ∃ fs', Core1Pure cid ((List.range n).flatMap stepPcs) fs fs' ∧ Inv n fs' := by
  intro n
  induction n with
  | zero =>
    intro fs h0
    exact ⟨fs, Core1Pure.refl cid fs, h0⟩
  | succ k ih =>
    intro fs h0
    have ⟨fs1, hex1, hk⟩ := ih fs h0
    have ⟨fs2, hex2, hk1⟩ := hStep k fs1 hk
    refine ⟨fs2, ?_, hk1⟩
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact hex1.trans hex2

/-- Generic `Core1Pure` loop combinator for fixed-trace loops (`n` iterations). -/
theorem core1_range_loop (cid : CoreId) (stepPcs : List (BitVec 32))
    (Inv : Nat → FastState → Prop) (n : Nat) (s0 : FastState) (h0 : Inv 0 s0)
    (hStep : ∀ i s, i < n → Inv i s → ∃ s', Core1Pure cid stepPcs s s' ∧ Inv (i + 1) s') :
    ∃ s', Core1Pure cid ((List.range n).flatMap fun _ => stepPcs) s0 s' ∧ Inv n s' := by
  suffices ∀ k ≤ n, ∃ s', Core1Pure cid ((List.range k).flatMap fun _ => stepPcs) s0 s' ∧ Inv k s'
    from this n (Nat.le_refl n)
  intro k hk
  induction k with
  | zero => exact ⟨s0, Core1Pure.refl _ _, h0⟩
  | succ m ih =>
    have ⟨sm, hexm, him⟩ := ih (by omega)
    have ⟨sm1, hexm1, him1⟩ := hStep m sm (by omega) him
    refine ⟨sm1, ?_, him1⟩
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact hexm.trans hexm1

/-- Computable `FastOp` equality for fast kernel-checked straight-line block specs. -/
def eqFastOp : FastOp → FastOp → Bool
  | .add a b c, .add a' b' c' | .sub a b c, .sub a' b' c' | .and_ a b c, .and_ a' b' c'
  | .or_ a b c, .or_ a' b' c' | .xor_ a b c, .xor_ a' b' c' | .sltu a b c, .sltu a' b' c'
  | .mul a b c, .mul a' b' c' | .mulh a b c, .mulh a' b' c' | .mulhsu a b c, .mulhsu a' b' c'
  | .mulhu a b c, .mulhu a' b' c' => (a == a') && (b == b') && (c == c')
  | .addi a b i, .addi a' b' i' | .andi a b i, .andi a' b' i' | .xori a b i, .xori a' b' i'
  | .sltiu a b i, .sltiu a' b' i' | .lw a b i, .lw a' b' i' | .sw a b i, .sw a' b' i'
  | .jalr a b i, .jalr a' b' i' | .beq a b i, .beq a' b' i' | .bne a b i, .bne a' b' i'
  | .bge a b i, .bge a' b' i' | .bltu a b i, .bltu a' b' i' => (a == a') && (b == b') && (i == i')
  | .slli a b s, .slli a' b' s' | .srli a b s, .srli a' b' s' | .srai a b s, .srai a' b' s' =>
    (a == a') && (b == b') && (s == s')
  | .lui a i, .lui a' i' | .jal a i, .jal a' i' => (a == a') && (i == i')
  | .fifoPop a f, .fifoPop a' f' => (a == a') && (f == f')
  | .fifoPush f a, .fifoPush f' a' => (f == f') && (a == a')
  | .readClk a, .readClk a' => a == a'
  | .pushClk f, .pushClk f' => f == f'
  | _, _ => false

theorem eqFastOp_eq {a b : FastOp} (h : eqFastOp a b = true) : a = b := by
  cases a <;> cases b <;>
    first
    | exact False.elim (Bool.false_ne_true h)
    | (simp only [eqFastOp, Bool.and_eq_true, beq_iff_eq] at h
       try rcases h with ⟨⟨rfl, rfl⟩, rfl⟩
       try rcases h with ⟨rfl, rfl⟩
       try subst h
       rfl)

def listEqFastOp : List FastOp → List FastOp → Bool
  | [], [] => true
  | x :: xs, y :: ys => eqFastOp x y && listEqFastOp xs ys
  | _, _ => false

theorem listEqFastOp_eq {xs ys : List FastOp} (h : listEqFastOp xs ys = true) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys with | nil => rfl | cons _ _ => exact False.elim (Bool.false_ne_true h)
  | cons x xs ih =>
    cases ys with
    | nil => exact False.elim (Bool.false_ne_true h)
    | cons y ys =>
      simp only [listEqFastOp, Bool.and_eq_true] at h
      rw [eqFastOp_eq h.1, ih h.2]

/-- Single-pass kernel checker for `(off, n, endOff, ops)` straight-line blocks in
`ed25519_1core`. -/
noncomputable def checkBlockSpec (t : WordTree) (s : Nat × Nat × Nat × List FastOp) : Bool :=
  let (off, n, endOff, ops) := s
  let blk := decodeRangeTree t off n
  checkFastBlockTree t ed25519_1core.imageBytes blk &&
  checkStraightBlock blk off endOff &&
  listEqFastOp (stripNops (blk.map fun e => e.2.1)) ops

theorem checkBlockSpec_sound {t off n endOff ops}
    (h : checkBlockSpec t (off, n, endOff, ops) = true) :
    checkFastBlockTree t ed25519_1core.imageBytes (decodeRangeTree t off n) = true ∧
    checkStraightBlock (decodeRangeTree t off n) off endOff = true ∧
    stripNops ((decodeRangeTree t off n).map fun e => e.2.1) = ops := by
  dsimp only [checkBlockSpec] at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  exact ⟨h.1.1, h.1.2, listEqFastOp_eq h.2⟩

theorem Core1Pure.of_blockSpec (cid : CoreId) {off n endOff ops}
    (h : checkBlockSpec core1Tree (off, n, endOff, ops) = true) (fs : FastState)
    (hpc : fs.pc = BitVec.ofNat 32 off) (hr : opsReady ed25519_1core.imageBytes ops fs) :
    Core1Pure cid (fastBlockPcs (decodeRangeTree core1Tree off n)) fs
      { execOpsPure ops fs with pc := BitVec.ofNat 32 endOff } := by
  have hs := checkBlockSpec_sound h
  exact Core1Pure.of_straight cid _ off endOff ops fs hs.1 hs.2.1 hs.2.2 hpc hr

/-! ## 3. Abstract `FastState` Rewrite & 8-Limb Memory Slice Helpers -/

theorem core1_getR_setR_ite (fs : FastState) (rd r : SReg) (v : BitVec 32) :
    (fs.setR rd v).getR r = if r = rd then (if rd = .x0 then 0#32 else v) else fs.getR r := by
  by_cases h : r = rd
  · subst h
    by_cases h0 : r = .x0
    · subst h0
      rfl
    · simp only [↓reduceIte, h0]
      exact getR_setR_same fs r v h0
  · simp only [h, ↓reduceIte]
    exact getR_setR_ne fs rd r v (Ne.symm h)

theorem core1_getR_x0 (fs : FastState) : fs.getR .x0 = 0#32 := rfl

theorem core1_mem_writeMem_ite (fs : FastState) (a b : BitVec 10) (v : BitVec 32) :
    (fs.writeMem a v).mem b = if b = a then v else fs.mem b := by
  by_cases h : b = a
  · subst h
    simp only [↓reduceIte]
    exact mem_writeMem_same fs b v
  · simp only [h, ↓reduceIte]
    exact mem_writeMem_ne fs a b v h

/-- Read an 8-word (256-bit) little-endian slice from `fs.mem` starting at word index `baseW`. -/
def memSlice8 (fs : FastState) (baseW : Nat) : List (BitVec 32) :=
  [fs.mem (BitVec.ofNat 10 baseW), fs.mem (BitVec.ofNat 10 (baseW + 1)),
   fs.mem (BitVec.ofNat 10 (baseW + 2)), fs.mem (BitVec.ofNat 10 (baseW + 3)),
   fs.mem (BitVec.ofNat 10 (baseW + 4)), fs.mem (BitVec.ofNat 10 (baseW + 5)),
   fs.mem (BitVec.ofNat 10 (baseW + 6)), fs.mem (BitVec.ofNat 10 (baseW + 7))]

/-- 256-bit natural value of an 8-word slice in `fs.mem` starting at word index `baseW`. -/
def memVal8 (fs : FastState) (baseW : Nat) : Nat :=
  limbs32Val (memSlice8 fs baseW)

theorem memSlice8_length (fs : FastState) (baseW : Nat) : (memSlice8 fs baseW).length = 8 := rfl

theorem memVal8_lt (fs : FastState) (baseW : Nat) : memVal8 fs baseW < 2 ^ 256 := by
  simpa [memVal8, memSlice8_length] using limbs32Val_lt (memSlice8 fs baseW)

theorem memSlice8_congr {fs1 fs2 : FastState} {baseW : Nat}
    (h : ∀ i : Nat,
      i < 8 → fs1.mem (BitVec.ofNat 10 (baseW + i)) = fs2.mem (BitVec.ofNat 10 (baseW + i))) :
    memSlice8 fs1 baseW = memSlice8 fs2 baseW := by
  have h0 := h 0 (by decide)
  simp only [Nat.add_zero] at h0
  simp only [memSlice8, h0, h 1 (by decide), h 2 (by decide), h 3 (by decide),
    h 4 (by decide), h 5 (by decide), h 6 (by decide), h 7 (by decide)]

theorem memSlice8_frame {fs1 fs2 : FastState} {baseW lo hi : Nat}
    (hb : baseW + 8 ≤ 1024) (hdj : baseW + 8 ≤ lo ∨ hi ≤ baseW)
    (h : ∀ a : BitVec 10, a.toNat < lo ∨ hi ≤ a.toNat → fs1.mem a = fs2.mem a) :
    memSlice8 fs1 baseW = memSlice8 fs2 baseW :=
  memSlice8_congr fun i hi' =>
    h (BitVec.ofNat 10 (baseW + i)) (by
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : baseW + i < 1024)]
      omega)

theorem memVal8_frame {fs1 fs2 : FastState} {baseW lo hi : Nat}
    (hb : baseW + 8 ≤ 1024) (hdj : baseW + 8 ≤ lo ∨ hi ≤ baseW)
    (h : ∀ a : BitVec 10, a.toNat < lo ∨ hi ≤ a.toNat → fs1.mem a = fs2.mem a) :
    memVal8 fs1 baseW = memVal8 fs2 baseW :=
  congrArg limbs32Val (memSlice8_frame hb hdj h)

theorem memVal8_with_pc (fs : FastState) (p : BitVec 32) (baseW : Nat) :
    memVal8 { fs with pc := p } baseW = memVal8 fs baseW := rfl

/-- Helper: word-index extraction from `4 * w + 4 * k` for `w + k < 1024`. -/
theorem extractWordIdx_add (w k : Nat) (_h : w + k < 1024) :
    (BitVec.ofNat 32 (4 * w) + BitVec.ofNat 32 (4 * k)).extractLsb' 2 10 =
      BitVec.ofNat 10 (w + k) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- Helper: aligned pointer addition `4 * w + 4 * k = 4 * (w + k)`. -/
theorem bv32_ptr_add (w k : Nat) (_h : w + k ≤ 1024) :
    BitVec.ofNat 32 (4 * w) + BitVec.ofNat 32 (4 * k) = BitVec.ofNat 32 (4 * (w + k)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- Helper: aligned pointer subtraction `4 * w + (-4 * k) = 4 * (w - k)`. -/
theorem bv32_ptr_sub (w k : Nat) (hk : k ≤ w) (hw : w ≤ 1024) :
    BitVec.ofNat 32 (4 * w) + BitVec.ofNat 32 (2 ^ 32 - 4 * k) =
      BitVec.ofNat 32 (4 * (w - k)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- Hardware 30-bit cycle delta masking (`((cid++clk1) - (cid++clk0)) << 2 >> 2`). -/
theorem core1_clk_delta_30bit (cid : BitVec 2) (c0 c1 : BitVec 30) :
    (((cid ++ c1) - (cid ++ c0)) <<< 2) >>> 2 = (0#2 : BitVec 2) ++ (c1 - c0) := by
  have hcat (c : BitVec 30) : (cid ++ c).toNat = cid.toNat * 2 ^ 30 + c.toNat := by
    rw [BitVec.toNat_append, Nat.shiftLeft_eq]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_or, Nat.mul_comm _ (2 ^ 30), Nat.testBit_two_pow_mul_add _ c.isLt,
      Nat.testBit_two_pow_mul]
    by_cases hi : i < 30
    · simp [hi, show ¬(30 ≤ i) by omega]
    · have hf : c.toNat.testBit i = false :=
        Nat.testBit_lt_two_pow
          (Nat.lt_of_lt_of_le c.isLt (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [hi, show 30 ≤ i by omega, hf]
  apply BitVec.eq_of_toNat_eq
  have hc0 := c0.isLt
  have hc1 := c1.isLt
  have hcid := cid.isLt
  have hcatR : ((0#2 : BitVec 2) ++ (c1 - c0)).toNat = (c1 - c0).toNat := by
    simp [BitVec.toNat_append]
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, BitVec.toNat_sub,
    hcat c0, hcat c1, hcatR, BitVec.toNat_sub]
  simp only [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  omega

/-- Generic `BioCoreExec` + trap wrapper for `ed25519_1core`. -/
theorem Core1Exec.finishTrap {cid pcs fs₀ fs₁ envs}
    (hExec : Core1Exec cid pcs fs₀ fs₁ envs)
    (eTrap : BioCoreEnv) (hPcEnd : fs₁.pc = 0x00000708#32)
    (c₀ : BioCoreState) (sh₀ : BioSharedState)
    (hRel₀ : FastRel cid c₀ sh₀ fs₀)
    (hLoad₀ : BioImageLoaded cid sh₀ ed25519_1core) :
    ∃ c' sh',
      BioCoreExec cid (pcs ++ [0x00000708#32]) c₀ sh₀ c' sh' (envs ++ [eTrap]) ∧
      c'.trapped = true ∧
      c'.pc = 0x00000708#32 ∧
      FastRel cid { c' with trapped := false } sh' fs₁ ∧
      BioImageLoaded cid sh' ed25519_1core ∧
      BioSharedFrame cid sh₀ sh' := by
  have ⟨c₁, sh₁, hex1, hRel₁, hLoad₁, hFr₁⟩ := hExec.2 c₀ sh₀ hRel₀ hLoad₀
  have hTrap := bioCoreExec_trap_of_check cid ed25519_1core c₁ sh₁ eTrap 0x708
    hRel₁.notTrapped hRel₁.noPending (hRel₁.pcEq.trans hPcEnd) hLoad₁ core1_trap_ok
  refine ⟨{ c₁ with trapped := true }, sh₁, hex1.transExec hTrap, rfl,
    hRel₁.pcEq.trans hPcEnd, ?_, hLoad₁, hFr₁⟩
  have hnt := hRel₁.notTrapped
  have hceq : ({ ({ c₁ with trapped := true } : BioCoreState) with trapped := false } :
      BioCoreState) = c₁ := by
    cases c₁
    simp_all
  rw [hceq]
  exact hRel₁

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_1Bio
