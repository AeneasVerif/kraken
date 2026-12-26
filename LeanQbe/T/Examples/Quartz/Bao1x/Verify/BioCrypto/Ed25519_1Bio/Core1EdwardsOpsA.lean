/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_1Bio.Core1Util
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_1Bio.Core1FieldLin
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_1Bio.Core1SubFreeze
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_1Bio.Core1MulSpec
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_1Bio.Core1EdwardsMath

/-!
# Assembly-Level `ext_madd` & `DBL` Verification (`Ed25519_1Bio.Core1EdwardsOps`)

Certifies all Edwards comb instruction blocks/control ops of `ed25519_1core.bin` (`0x43a..0x614`)
in a single `decide +kernel` check, certifies `.rodata` memory reads (`const_L`, `comb_table_0`,
`comb_table_1`), and verifies:
- `core1_ext_madd_spec` (`0x43a..0x4e6`, both `c = 1` / `want_t = 768` and `c = 0` / `want_t = 0`),
- `core1_ed_dbl_spec` (`0x592..0x5e2`, 4S + 4M twisted-Edwards doubling).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_1Bio

open Kraken.RISCV
open LeanQbe.T.Examples.Crypto.Ed25519
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0 (edZMul)
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency (limbs32Val)

@[expose] public section

/-! ## 1. `.rodata` IMEM Agreement Predicate & Certificates -/

/-- IMEM / `.rodata` preservation invariant: every word `< 966` in `fs.mem` matches `core1Tree`. -/
def Core1ImemOk (fs : FastState) : Prop :=
  ∀ w : Nat, w < 966 → fs.mem (BitVec.ofNat 10 w) = core1Tree.get 10 w

theorem core1ImemOk_of_frame {fs1 fs2 : FastState} (h : Core1ImemOk fs1)
    (hf : ∀ a : BitVec 10, a.toNat < 966 → fs2.mem a = fs1.mem a) : Core1ImemOk fs2 :=
  fun w hw =>
    (hf (BitVec.ofNat 10 w) (by rw [BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega)]; exact hw)).trans (h w hw)

theorem core1ImemOk_of_slot {fs1 fs2 : FastState} {lo : Nat} (h : Core1ImemOk fs1) (hlo : 966 ≤ lo)
    (hf : ∀ a : BitVec 10,
      a.toNat < lo ∨ lo + 8 ≤ a.toNat → fs2.mem a = fs1.mem a) : Core1ImemOk fs2 :=
  core1ImemOk_of_frame h (fun a ha => hf a (Or.inl (by omega)))

private noncomputable def checkCore1RodataMem : Bool :=
  let treeW := (List.range 392).map fun i => core1Tree.get 10 (574 + i)
  treeW == ed25519_1core.rodataWords

private theorem checkCore1RodataMem_true : checkCore1RodataMem = true := by decide +kernel

private theorem core1Tree_rodata_word (k : Nat) (hk : k < 392) :
    core1Tree.get 10 (574 + k) = ed25519_1core.rodataWords.getD k 0#32 := by
  have h := beq_iff_eq.mp checkCore1RodataMem_true
  have hget := congrArg (fun l => l.getD k 0#32) h
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk] at hget
  simpa using hget

theorem core1Imem_constL {fs : FastState} (him : Core1ImemOk fs) :
    memVal8 fs 574 = edL := by
  have hlen : ed25519_1core.rodataWords.length = 392 := by decide +kernel
  have hslice : memSlice8 fs 574 = oneCoreConstLWords := by
    have heq : ∀ i, i < 8 → (memSlice8 fs 574).getD i 0#32 = oneCoreConstLWords.getD i 0#32 :=
      fun i hi => by
      have hi392 : i < 392 := by omega
      have h1 : fs.mem (BitVec.ofNat 10 (574 + i)) = ed25519_1core.rodataWords.getD i 0#32 :=
        (him (574 + i) (by omega)).trans (core1Tree_rodata_word i hi392)
      have h2 : oneCoreConstLWords.getD i 0#32 = ed25519_1core.rodataWords.getD i 0#32 := by
        dsimp only [oneCoreConstLWords]
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hi]
      rw [h2, ← h1]
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
      rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
    have hlen1 : (memSlice8 fs 574).length = 8 := rfl
    have hlen2 : oneCoreConstLWords.length = 8 := by decide +kernel
    apply List.ext_getElem (by omega)
    intro i hi1 hi2
    have hgi := heq i (by omega)
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1,
      List.getElem?_eq_getElem hi2,
      Option.getD_some] at hgi
    exact hgi
  rw [memVal8, hslice, oneCore_rodata_constL_eq]

theorem core1Imem_combFe {fs : FastState} (him : Core1ImemOk fs)
    (c : Fin 2) (f : Fin 3) (idx : Fin 8) :
    memVal8 fs (582 + (c.val * 24 + f.val * 8 + idx.val) * 8) = combRodataFe c f idx := by
  let off := 8 + (c.val * 24 + f.val * 8 + idx.val) * 8
  have hoff : off + 8 ≤ 392 := by have := c.isLt; have := f.isLt; have := idx.isLt; omega
  have hlenR : ed25519_1core.rodataWords.length = 392 := by decide +kernel
  have hslice : memSlice8 fs (582 + (c.val * 24 + f.val * 8 + idx.val) * 8) =
      (ed25519_1core.rodataWords.drop off).take 8 := by
    have hlen2 : ((ed25519_1core.rodataWords.drop off).take 8).length = 8 := by
      rw [List.length_take, List.length_drop, hlenR]; omega
    apply List.ext_getElem (by simp [memSlice8, hlen2])
    intro i hi1 hi2
    have hi : i < 8 := by simpa [memSlice8] using hi1
    have h1 : fs.mem (BitVec.ofNat 10 (582 + (c.val * 24 + f.val * 8 + idx.val) * 8 + i)) =
        ed25519_1core.rodataWords.getD (off + i) 0#32 := by
      have hidx : 582 + (c.val * 24 + f.val * 8 + idx.val) * 8 + i = 574 + (off + i) := by omega
      rw [hidx]
      exact (him (574 + (off + i)) (by omega)).trans (core1Tree_rodata_word (off + i) (by omega))
    have h2 : ((ed25519_1core.rodataWords.drop off).take 8)[i] =
      ed25519_1core.rodataWords.getD (off + i) 0#32 := by
      rw [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega : off + i < ed25519_1core.rodataWords.length),
        Option.getD_some, List.getElem_take, List.getElem_drop]
    rw [h2, ← h1]
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  rw [memVal8, hslice]; rfl

/-! ## 2. Single-Pass Certified Instruction Blocks & Control Ops (`0x43a..0x614`) -/

private def eqFastOpEd : FastOp → FastOp → Bool
  | .addi d1 s1 i1, .addi d2 s2 i2 => d1 == d2 && s1 == s2 && i1 == i2
  | .andi d1 s1 i1, .andi d2 s2 i2 => d1 == d2 && s1 == s2 && i1 == i2
  | .xori d1 s1 i1, .xori d2 s2 i2 => d1 == d2 && s1 == s2 && i1 == i2
  | .sltiu d1 s1 i1, .sltiu d2 s2 i2 => d1 == d2 && s1 == s2 && i1 == i2
  | .slli d1 s1 i1, .slli d2 s2 i2 => d1 == d2 && s1 == s2 && i1 == i2
  | .srli d1 s1 i1, .srli d2 s2 i2 => d1 == d2 && s1 == s2 && i1 == i2
  | .srai d1 s1 i1, .srai d2 s2 i2 => d1 == d2 && s1 == s2 && i1 == i2
  | .lui d1 i1, .lui d2 i2 => d1 == d2 && i1 == i2
  | .add d1 a1 b1, .add d2 a2 b2 => d1 == d2 && a1 == a2 && b1 == b2
  | .sub d1 a1 b1, .sub d2 a2 b2 => d1 == d2 && a1 == a2 && b1 == b2
  | .and_ d1 a1 b1, .and_ d2 a2 b2 => d1 == d2 && a1 == a2 && b1 == b2
  | .or_ d1 a1 b1, .or_ d2 a2 b2 => d1 == d2 && a1 == a2 && b1 == b2
  | .xor_ d1 a1 b1, .xor_ d2 a2 b2 => d1 == d2 && a1 == a2 && b1 == b2
  | .sltu d1 a1 b1, .sltu d2 a2 b2 => d1 == d2 && a1 == a2 && b1 == b2
  | .lw d1 s1 i1, .lw d2 s2 i2 => d1 == d2 && s1 == s2 && i1 == i2
  | .sw s1 b1 i1, .sw s2 b2 i2 => s1 == s2 && b1 == b2 && i1 == i2
  | .fifoPop d1 n1, .fifoPop d2 n2 => d1 == d2 && n1 == n2
  | .fifoPush n1 s1, .fifoPush n2 s2 => n1 == n2 && s1 == s2
  | _, _ => false

private theorem sreg_beq_iff {a b : SReg} : (a == b) = true ↔ a = b :=
  ⟨(fun h => by cases a <;> cases b <;> first | rfl | cases h), (fun h => by
    subst h; cases a <;> rfl)⟩

private theorem eqFastOpEd_eq {a b : FastOp} (h : eqFastOpEd a b = true) : a = b := by
  cases a <;> cases b <;>
    simp only [eqFastOpEd, Bool.and_eq_true, beq_iff_eq, sreg_beq_iff] at h <;>
    try contradiction
  all_goals
    first
    | (rcases h with ⟨h1, h2⟩; subst h1; subst h2; rfl)
    | (rcases h with ⟨⟨h1, h2⟩, h3⟩; subst h1; subst h2; subst h3; rfl)

private def listEqFastOpEd : List FastOp → List FastOp → Bool
  | [], [] => true
  | a :: xs, b :: ys => eqFastOpEd a b && listEqFastOpEd xs ys
  | _, _ => false

private theorem listEqFastOpEd_eq {xs ys : List FastOp} (h : listEqFastOpEd xs ys = true) : xs =
    ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [listEqFastOpEd] at h; rfl
  | cons a xs ih =>
    cases ys with
    | nil => simp [listEqFastOpEd] at h
    | cons b ys =>
      simp only [listEqFastOpEd, Bool.and_eq_true] at h
      rw [eqFastOpEd_eq h.1, ih h.2]

-- `ext_madd` straight blocks (each chunk <= 5 ops in proofs!)
def maddSetupOps1 : List FastOp :=
  [.sltiu .x5 .x13 8#32, .sub .x14 .x0 .x5, .xor_ .x13 .x13 .x14, .andi .x13 .x13 7#32]
def maddSetupOps2 : List FastOp :=
  [.lui .x14 1#32, .addi .x14 .x14 0xfffff918#32, .slli .x13 .x13 5, .add .x14 .x14 .x10,
    .add .x14 .x14 .x13]
def maddSetupOps3 : List FastOp :=
  [.add .x15 .x0 .x5, .slli .x15 .x15 8, .add .x8 .x0 .x5, .add .x13 .x14 .x15,
    .xori .x15 .x15 0x100#32]
def maddSetupOps4 : List FastOp :=
  [.fifoPush 1 .x13, .add .x15 .x15 .x14, .addi .x14 .x14 0x200#32, .slli .x8 .x8 6,
    .addi .x9 .x2 0x80#32]
def maddSetupOps5 : List FastOp :=
  [.xor_ .x8 .x8 .x9, .fifoPush 1 .x15, .xori .x9 .x8 0x40#32, .fifoPush 1 .x14, .fifoPush 1 .x10]
def maddSetupOps6 : List FastOp :=
  [.fifoPush 1 .x8, .fifoPush 1 .x9, .fifoPush 1 .x12, .fifoPush 1 .x11]

def core1EdBlockSpecs : List (Nat × Nat × Nat × List FastOp) :=
  [ (0x43a, 2, 0x43e, [.fifoPop .x11 1, .add .x12 .x0 .x1])
  -- 0: madd entry
  , (0x440, 28, 0x488,
    ((((maddSetupOps1 ++ maddSetupOps2) ++ maddSetupOps3) ++ maddSetupOps4) ++ maddSetupOps5) ++
    maddSetupOps6)
  -- 1: madd setup
  , (0x488, 3, 0x48e, [.addi .x10 .x2 0x80#32, .addi .x11 .x2 0x20#32, .add .x12 .x0 .x2])
  -- 2: madd sub1 args
  , (0x494, 2, 0x498, [.addi .x10 .x2 0x80#32, .fifoPop .x12 1])
  -- 3: madd A args
  , (0x49a, 2, 0x49e, [.add .x10 .x0 .x2, .fifoPop .x12 1])
  -- 4: madd B args
  , (0x4a0, 2, 0x4a4, [.addi .x10 .x2 0x60#32, .fifoPop .x12 1])
  -- 5: madd C args
  , (0x4a6, 2, 0x4aa, [.addi .x10 .x2 0x40#32, .add .x11 .x0 .x10])
  -- 6: madd D args
  , (0x4ac, 3, 0x4b2, [.addi .x10 .x2 0x20#32, .add .x11 .x0 .x2, .addi .x12 .x2 0x80#32])
  -- 7: madd H args
  , (0x4b8, 3, 0x4be, [.addi .x10 .x2 0x80#32, .addi .x11 .x2 0x40#32, .addi .x12 .x2 0x60#32])
  -- 8: madd F0 args
  , (0x4c8, 3, 0x4ce, [.addi .x10 .x2 0x60#32, .add .x11 .x0 .x2, .addi .x12 .x2 0x20#32])
  -- 9: madd T3 args
  , (0x4d0, 2, 0x4d4, [.add .x10 .x0 .x2, .fifoPop .x12 1])
  -- 10: madd X3 args
  , (0x4d6, 2, 0x4da, [.addi .x10 .x2 0x20#32, .fifoPop .x12 1])
  -- 11: madd Y3 args
  , (0x4dc, 3, 0x4e2, [.addi .x10 .x2 0x40#32, .addi .x11 .x2 0x80#32, .add .x12 .x0 .x10])
  -- 12: madd Z3 args
  -- DBL blocks
  , (0x592, 3, 0x598, [.addi .x10 .x2 0x60#32, .add .x11 .x0 .x2, .addi .x12 .x2 0x20#32])
  -- 13: dbl T=X+Y
  , (0x5ac, 3, 0x5b2, [.addi .x10 .x2 0x80#32, .add .x11 .x0 .x2, .addi .x12 .x2 0x20#32])
  -- 14: dbl H'=A+B
  , (0x5b8, 3, 0x5be, [.addi .x10 .x2 0x60#32, .addi .x11 .x2 0x80#32, .add .x12 .x0 .x10])
  -- 15: dbl E'=H'-S
  , (0x5c0, 3, 0x5c6, [.addi .x10 .x2 0x40#32, .addi .x11 .x2 0x20#32, .add .x12 .x0 .x10])
  -- 16: dbl F'=G'+C
  , (0x5c8, 3, 0x5ce, [.add .x10 .x0 .x2, .addi .x11 .x2 0x60#32, .addi .x12 .x2 0x40#32])
  -- 17: dbl X3=E'*F'
  , (0x5d0, 2, 0x5d4, [.addi .x10 .x2 0x40#32, .addi .x12 .x2 0x20#32])
  -- 18: dbl Z3=F'*G'
  , (0x5d6, 2, 0x5da, [.addi .x10 .x2 0x20#32, .addi .x12 .x2 0x80#32])
  -- 19: dbl Y3=G'*H'
  , (0x5dc, 2, 0x5e0, [.addi .x10 .x2 0x60#32, .addi .x12 .x2 0x80#32])
  -- 20: dbl T3=E'*H'
  -- Main scalar prep, j=31 init, drain, stash
  , (0x4ee, 7, 0x504, [.andi .x14 .x13 1#32, .addi .x8 .x14 0xffffffff#32, .lui .x11 1#32,
                        .addi .x11 .x11 0xfffff8f8#32, .add .x10 .x0 .x2, .addi .x5 .x0 0#32,
                        .addi .x12 .x0 8#32])
                        -- 21: odd_adj pre
  , (0x508, 11, 0x524, [.lw .x14 .x11 0#32, .and_ .x14 .x14 .x8, .add .x13 .x13 .x14,
                         .sltu .x9 .x13 .x14, .add .x13 .x13 .x5, .sltu .x14 .x13 .x5,
                         .add .x5 .x9 .x14, .sw .x13 .x10 0#32, .addi .x10 .x10 4#32,
                         .addi .x11 .x11 4#32, .addi .x12 .x12 0xffffffff#32])
                         -- 22: odd_adj body
  , (0x526, 4, 0x52e,
    [.addi .x13 .x0 1#32, .sw .x13 .x2 0x20#32, .add .x10 .x0 .x2, .addi .x9 .x0 8#32])
  -- 23: k_shr pre
  , (0x52e, 8, 0x53e,
    [.lw .x13 .x10 0#32, .lw .x14 .x10 4#32, .srli .x13 .x13 1, .slli .x14 .x14 31,
                        .or_ .x13 .x13 .x14, .sw .x13 .x10 0#32, .addi .x10 .x10 4#32,
                        .addi .x9 .x9 0xffffffff#32])
                        -- 24: k_shr body
  , (0x540, 2, 0x544, [.addi .x10 .x2 0x1c#32, .addi .x8 .x0 8#32])
  -- 25: push_k pre
  , (0x544, 4, 0x54c, [.lw .x14 .x10 0#32, .fifoPush 0 .x14, .addi .x10 .x10 0xfffffff8#32,
                        .addi .x8 .x8 0xffffffff#32])
                        -- 26: push_k body
  , (0x556, 7, 0x56c, [.andi .x13 .x13 7#32, .slli .x13 .x13 5, .lui .x14 1#32,
                        .addi .x14 .x14 0xfffffc18#32, .add .x12 .x14 .x13,
                          .addi .x11 .x12 0x100#32,
                        .addi .x10 .x2 0x60#32])
                        -- 27: j31 init pre
  , (0x572, 2, 0x576, [.add .x10 .x0 .x2, .addi .x11 .x2 0x60#32])
  -- 28: j31 X=2*x2
  , (0x578, 2, 0x57c, [.addi .x10 .x2 0x20#32, .addi .x11 .x2 0x80#32])
  -- 29: j31 Y=2*y2
  , (0x582, 4, 0x58a, [.addi .x13 .x0 4#32, .sw .x13 .x2 0x40#32, .addi .x10 .x2 0x60#32,
                        .addi .x12 .x2 0x80#32])
                        -- 30: j31 Z=4, T args
  , (0x58c, 2, 0x590, [.addi .x13 .x0 0xffffffe0#32, .fifoPush 1 .x13])
  -- 31: j31 cnt=-32
  , (0x5ec, 2, 0x5f0, [.fifoPop .x13 1, .addi .x13 .x13 1#32])
  -- 32: loop cnt inc
  , (0x5f8, 2, 0x5fc, [.fifoPop .x13 0, .addi .x9 .x9 0xffffffff#32])
  -- 33: drain_k body
  , (0x602, 2, 0x606, [.add .x10 .x0 .x2, .addi .x9 .x0 8#32])
  -- 34: stash_xy pre
  , (0x606, 6, 0x612, [.lw .x13 .x10 0#32, .fifoPush 0 .x13, .lw .x14 .x10 0x20#32,
                        .fifoPush 1 .x14, .addi .x10 .x10 4#32, .addi .x9 .x9 0xffffffff#32])
                        -- 35: stash_xy body
  ]

def core1EdCtrlSpecs : List FastEntry :=
  [ (0x43e, .jal .x1 0xffffffd6#32, 2)       -- 0: madd -> pop_comb_bits
  , (0x48e, .jal .x1 0xfffffbe6#32, 2)       -- 1: madd -> fe_sub
  , (0x490, .add .x10 .x0 .x2, 2)            -- 2: madd mv a0, sp
  , (0x492, .jal .x1 0xfffffb76#32, 2)       -- 3: madd -> fe_add
  , (0x498, .jal .x1 0xfffffc52#32, 2)       -- 4: madd -> fe_mul_ip (A)
  , (0x49e, .jal .x1 0xfffffc4c#32, 2)       -- 5: madd -> fe_mul_ip (B)
  , (0x4a4, .jal .x1 0xfffffc46#32, 2)       -- 6: madd -> fe_mul_ip (C)
  , (0x4aa, .jal .x1 0xfffffb5c#32, 2)       -- 7: madd -> fe_dbl (D)
  , (0x4b2, .jal .x1 0xfffffb56#32, 2)       -- 8: madd -> fe_add (H)
  , (0x4b4, .add .x10 .x0 .x2, 2)            -- 9: madd mv a0, sp
  , (0x4b6, .jal .x1 0xfffffbbe#32, 2)       -- 10: madd -> fe_sub (E)
  , (0x4be, .jal .x1 0xfffffbb6#32, 2)       -- 11: madd -> fe_sub (F0)
  , (0x4c0, .addi .x10 .x2 0x40#32, 2)       -- 12: madd addi a0, sp, 64
  , (0x4c2, .jal .x1 0xfffffb46#32, 2)       -- 13: madd -> fe_add (G0)
  , (0x4c4, .fifoPop .x13 1, 2)              -- 14: madd pop want_t
  , (0x4c6, .beq .x13 .x0 0xa#32, 2)         -- 15: madd beqz want_t, 0x4d0
  , (0x4ce, .jal .x1 0xfffffc1e#32, 2)       -- 16: madd -> fe_mul (T3)
  , (0x4d4, .jal .x1 0xfffffc16#32, 2)       -- 17: madd -> fe_mul_ip (X3)
  , (0x4da, .jal .x1 0xfffffc10#32, 2)       -- 18: madd -> fe_mul_ip (Y3)
  , (0x4e2, .jal .x1 0xfffffc0a#32, 2)       -- 19: madd -> fe_mul (Z3)
  , (0x4e4, .fifoPop .x1 1, 2)               -- 20: madd pop ra
  , (0x4e6, .jalr .x0 .x1 0#32, 2)           -- 21: madd ret
  -- DBL ctrl
  , (0x598, .jal .x1 0xfffffa70#32, 2)       -- 22: dbl -> fe_add (T=X+Y)
  , (0x59a, .jal .x1 0xfffffb4e#32, 2)       -- 23: dbl -> fe_sqr (S)
  , (0x59c, .add .x10 .x0 .x2, 2)            -- 24: dbl mv a0, sp
  , (0x59e, .jal .x1 0xfffffb4a#32, 2)       -- 25: dbl -> fe_sqr (A)
  , (0x5a0, .addi .x10 .x2 0x20#32, 2)       -- 26: dbl addi a0, sp, 32
  , (0x5a2, .jal .x1 0xfffffb46#32, 2)       -- 27: dbl -> fe_sqr (B)
  , (0x5a4, .addi .x10 .x2 0x40#32, 2)       -- 28: dbl addi a0, sp, 64
  , (0x5a6, .jal .x1 0xfffffb42#32, 2)       -- 29: dbl -> fe_sqr (Z^2)
  , (0x5a8, .add .x11 .x0 .x10, 2)           -- 30: dbl mv a1, a0
  , (0x5aa, .jal .x1 0xfffffa5c#32, 2)       -- 31: dbl -> fe_dbl (C)
  , (0x5b2, .jal .x1 0xfffffa56#32, 2)       -- 32: dbl -> fe_add (H')
  , (0x5b4, .addi .x10 .x2 0x20#32, 2)       -- 33: dbl addi a0, sp, 32
  , (0x5b6, .jal .x1 0xfffffabe#32, 2)       -- 34: dbl -> fe_sub (G')
  , (0x5be, .jal .x1 0xfffffab6#32, 2)       -- 35: dbl -> fe_sub (E')
  , (0x5c6, .jal .x1 0xfffffa42#32, 2)       -- 36: dbl -> fe_add (F')
  , (0x5ce, .jal .x1 0xfffffb1e#32, 2)       -- 37: dbl -> fe_mul (X3)
  , (0x5d4, .jal .x1 0xfffffb16#32, 2)       -- 38: dbl -> fe_mul_ip (Z3)
  , (0x5da, .jal .x1 0xfffffb10#32, 2)       -- 39: dbl -> fe_mul_ip (Y3)
  , (0x5e0, .jal .x1 0xfffffb0a#32, 2)       -- 40: dbl -> fe_mul_ip (T3)
  -- Main & loop ctrl
  , (0x4e8, .addi .x2 .x2 0xffffff60#32, 2)  -- 41: main addi sp, sp, -160
  , (0x4ea, .fifoPop .x13 0, 2)              -- 42: main pop r[0]
  , (0x4ec, .pushClk 3, 2)                   -- 43: main mv x19, x31
  , (0x504, .jal .x0 4#32, 2)                -- 44: j .Lodd_first
  , (0x506, .fifoPop .x13 0, 2)              -- 45: .Lodd_adj pop r[i]
  , (0x524, .bne .x12 .x0 0xffffffe2#32, 2)  -- 46: bnez a2, .Lodd_adj
  , (0x53e, .bne .x9 .x0 0xfffffff0#32, 2)   -- 47: bnez s1, .Lk_shr
  , (0x54c, .bge .x10 .x2 6#32, 4)           -- 48: bge a0, sp, 1f
  , (0x550, .addi .x10 .x2 0x18#32, 2)       -- 49: addi a0, sp, 24
  , (0x552, .bne .x8 .x0 0xfffffff2#32, 2)   -- 50: bnez s0, .Lpush_k
  , (0x554, .jal .x1 0xfffffec0#32, 2)       -- 51: j31 -> pop_comb_bits
  , (0x56c, .jal .x1 0xfffffb08#32, 2)       -- 52: j31 -> fe_sub (x2)
  , (0x56e, .addi .x10 .x2 0x80#32, 2)       -- 53: j31 addi a0, sp, 128
  , (0x570, .jal .x1 0xfffffa98#32, 2)       -- 54: j31 -> fe_add (y2)
  , (0x576, .jal .x1 0xfffffa90#32, 2)       -- 55: j31 -> fe_dbl (X)
  , (0x57c, .jal .x1 0xfffffa8a#32, 2)       -- 56: j31 -> fe_dbl (Y)
  , (0x57e, .addi .x10 .x2 0x40#32, 2)       -- 57: j31 addi a0, sp, 64
  , (0x580, .jal .x1 0xfffffeac#32, 2)       -- 58: j31 -> zero_w8 (Z)
  , (0x58a, .jal .x1 0xfffffb60#32, 2)       -- 59: j31 -> fe_mul_ip (T)
  , (0x590, .jal .x0 0x58#32, 2)             -- 60: j .Lcomb0_madd
  , (0x5e2, .addi .x10 .x0 0x300#32, 4)      -- 61: li a0, 768
  , (0x5e6, .jal .x1 0xfffffe54#32, 2)       -- 62: jal ext_madd (comb 1)
  , (0x5e8, .addi .x10 .x0 0#32, 2)          -- 63: li a0, 0
  , (0x5ea, .jal .x1 0xfffffe50#32, 2)       -- 64: jal ext_madd (comb 0)
  , (0x5f0, .beq .x13 .x0 6#32, 2)           -- 65: beqz a3, .Lcomb_done
  , (0x5f2, .fifoPush 1 .x13, 2)             -- 66: mv x17, a3
  , (0x5f4, .jal .x0 0xffffff9e#32, 2)       -- 67: j .Lcomb_loop
  , (0x5f6, .addi .x9 .x0 8#32, 2)           -- 68: li s1, 8
  , (0x5fc, .bne .x9 .x0 0xfffffffc#32, 2)   -- 69: bnez s1, .Ldrain_k
  , (0x5fe, .addi .x10 .x2 0x40#32, 2)       -- 70: addi a0, sp, 64
  , (0x600, .jal .x1 0x10a#32, 2)            -- 71: jal fe_freeze
  , (0x612, .bne .x9 .x0 0xfffffff4#32, 2)   -- 72: bnez s1, .Lstash_xy
  ]

private noncomputable def checkEdBlockSpec (sp : Nat × Nat × Nat × List FastOp) : Bool :=
  let (off, n, endOff, ops) := sp
  let blk := decodeRangeTree core1Tree off n
  checkFastBlockTree core1Tree ed25519_1core.imageBytes blk &&
  checkStraightBlock blk off endOff &&
  listEqFastOpEd (stripNops (blk.map fun e => e.2.1)) ops

private noncomputable def checkCore1EdAll : Bool :=
  core1EdBlockSpecs.all checkEdBlockSpec &&
  core1EdCtrlSpecs.all (fun e => checkFastBlockTree core1Tree ed25519_1core.imageBytes [e])

private theorem core1_ed_all_ok : checkCore1EdAll = true := by decide +kernel

theorem core1_ed_spec_at (k : Nat) (hk : k < core1EdBlockSpecs.length) :
    let sp := core1EdBlockSpecs[k]
    let blk := decodeRangeTree core1Tree sp.1 sp.2.1
    checkFastBlockTree core1Tree ed25519_1core.imageBytes blk = true ∧
    checkStraightBlock blk sp.1 sp.2.2.1 = true ∧
    stripNops (blk.map fun e => e.2.1) = sp.2.2.2 := by
  have hall := Bool.and_eq_true _ _ |>.mp core1_ed_all_ok
  have hmem := List.all_eq_true.mp hall.1 core1EdBlockSpecs[k] (List.getElem_mem hk)
  dsimp only [checkEdBlockSpec] at hmem
  simp only [Bool.and_eq_true] at hmem
  exact ⟨hmem.1.1, hmem.1.2, listEqFastOpEd_eq hmem.2⟩

theorem core1_ed_ctrl_at (k : Nat) (hk : k < core1EdCtrlSpecs.length) :
    checkFastBlockTree core1Tree ed25519_1core.imageBytes [core1EdCtrlSpecs[k]] = true := by
  have hall := Bool.and_eq_true _ _ |>.mp core1_ed_all_ok
  exact List.all_eq_true.mp hall.2 core1EdCtrlSpecs[k] (List.getElem_mem hk)

theorem cert_ed_blk (k : Nat) (hk : k < core1EdBlockSpecs.length)
    (off n endOff : Nat) (ops : List FastOp) (he : core1EdBlockSpecs[k] = (off, n, endOff, ops)) :
    checkFastBlockTree core1Tree ed25519_1core.imageBytes (decodeRangeTree core1Tree off n) = true ∧
    checkStraightBlock (decodeRangeTree core1Tree off n) off endOff = true ∧
    stripNops ((decodeRangeTree core1Tree off n).map fun e => e.2.1) = ops := by
  have h := core1_ed_spec_at k hk; rwa [he] at h

theorem cert_ed_ctrl (k : Nat) (hk : k < core1EdCtrlSpecs.length)
    (e : FastEntry) (he : core1EdCtrlSpecs[k] = e) :
    checkFastBlockTree core1Tree ed25519_1core.imageBytes [e] = true := by
  have h := core1_ed_ctrl_at k hk; rwa [he] at h

theorem Core1Pure.castPost' {cid pcs fs s₁ s₂} (h : Core1Pure cid pcs fs s₁) (heq : s₁ = s₂) :
    Core1Pure cid pcs fs s₂ := heq ▸ h

/-! ## 3. Closed PC Traces for `ext_madd` and `DBL` -/

def edBlkPcs (k : Nat) (hk : k < core1EdBlockSpecs.length) : List (BitVec 32) :=
  let sp := core1EdBlockSpecs[k]
  fastBlockPcs (decodeRangeTree core1Tree sp.1 sp.2.1)

def extMaddSetupPcs : List (BitVec 32) :=
  fastBlockPcs (decodeRangeTree core1Tree 0x43a 2) ++ [0x0000043e#32] ++
  popCombBitsPcs ++ fastBlockPcs (decodeRangeTree core1Tree 0x440 28)

def extMaddBodyPcs (wantT : Bool) : List (BitVec 32) :=
  fastBlockPcs (decodeRangeTree core1Tree 0x488 3) ++ [0x0000048e#32] ++ feSubPcs ++
  [0x00000490#32, 0x00000492#32] ++ feAddPcs ++
  fastBlockPcs (decodeRangeTree core1Tree 0x494 2) ++ [0x00000498#32] ++ feMulIpPcs ++
  fastBlockPcs (decodeRangeTree core1Tree 0x49a 2) ++ [0x0000049e#32] ++ feMulIpPcs ++
  fastBlockPcs (decodeRangeTree core1Tree 0x4a0 2) ++ [0x000004a4#32] ++ feMulIpPcs ++
  fastBlockPcs (decodeRangeTree core1Tree 0x4a6 2) ++ [0x000004aa#32] ++ feDblPcs ++
  fastBlockPcs (decodeRangeTree core1Tree 0x4ac 3) ++ [0x000004b2#32] ++ feAddPcs ++
  [0x000004b4#32, 0x000004b6#32] ++ feSubPcs ++
  fastBlockPcs (decodeRangeTree core1Tree 0x4b8 3) ++ [0x000004be#32] ++ feSubPcs ++
  [0x000004c0#32, 0x000004c2#32] ++ feAddPcs ++
  [0x000004c4#32, 0x000004c6#32] ++
  (if wantT then fastBlockPcs (decodeRangeTree core1Tree 0x4c8 3) ++ [0x000004ce#32] ++
    feMulPcs else []) ++
  fastBlockPcs (decodeRangeTree core1Tree 0x4d0 2) ++ [0x000004d4#32] ++ feMulIpPcs ++
  fastBlockPcs (decodeRangeTree core1Tree 0x4d6 2) ++ [0x000004da#32] ++ feMulIpPcs ++
  fastBlockPcs (decodeRangeTree core1Tree 0x4dc 3) ++ [0x000004e2#32] ++ feMulPcs ++
  [0x000004e4#32, 0x000004e6#32]

def extMaddPcs (wantT : Bool) : List (BitVec 32) :=
  extMaddSetupPcs ++ extMaddBodyPcs wantT

def edDblPcs : List (BitVec 32) :=
  fastBlockPcs (decodeRangeTree core1Tree 0x592 3) ++ [0x00000598#32] ++ feAddPcs ++
  [0x0000059a#32] ++ feSqrPcs ++
  [0x0000059c#32, 0x0000059e#32] ++ feSqrPcs ++
  [0x000005a0#32, 0x000005a2#32] ++ feSqrPcs ++
  [0x000005a4#32, 0x000005a6#32] ++ feSqrPcs ++
  [0x000005a8#32, 0x000005aa#32] ++ feDblPcs ++
  fastBlockPcs (decodeRangeTree core1Tree 0x5ac 3) ++ [0x000005b2#32] ++ feAddPcs ++
  [0x000005b4#32, 0x000005b6#32] ++ feSubPcs ++
  fastBlockPcs (decodeRangeTree core1Tree 0x5b8 3) ++ [0x000005be#32] ++ feSubPcs ++
  fastBlockPcs (decodeRangeTree core1Tree 0x5c0 3) ++ [0x000005c6#32] ++ feAddPcs ++
  fastBlockPcs (decodeRangeTree core1Tree 0x5c8 3) ++ [0x000005ce#32] ++ feMulPcs ++
  fastBlockPcs (decodeRangeTree core1Tree 0x5d0 2) ++ [0x000005d4#32] ++ feMulIpPcs ++
  fastBlockPcs (decodeRangeTree core1Tree 0x5d6 2) ++ [0x000005da#32] ++ feMulIpPcs ++
  fastBlockPcs (decodeRangeTree core1Tree 0x5dc 2) ++ [0x000005e0#32] ++ feMulIpPcs

/-! ## 4. Compact `jal` & `BioFifo` Step Helpers -/

theorem bioFifo_push_entries_ed {f : BioFifo} {v : BitVec 32} (hw : f.writable = true) :
    (f.push v).entries = f.entries ++ [v] := by simp [BioFifo.push, hw]

theorem bioFifo_writable_of_lt {f : BioFifo} (h : f.entries.length ≤ 8) :
    f.writable = true := by
  dsimp only [BioFifo.writable, bioFifoDepth]; exact decide_eq_true_eq.mpr (by omega)

theorem bioFifo_push_writable {f : BioFifo} {v : BitVec 32} (h : f.entries.length < 8) :
    (f.push v).writable = true := by
  apply bioFifo_writable_of_lt
  rw [bioFifo_push_entries_ed (bioFifo_writable_of_lt (by omega)), List.length_append]
  simp only [List.length_cons, List.length_nil]; omega

theorem bioFifo_pop_of_cons {f : BioFifo} {v : BitVec 32} {xs : List (BitVec 32)}
    (h : f.entries = v :: xs) :
    f.readable = true ∧ f.pop = (v, BioFifo.mk xs v) := by
  cases f with | mk es lr =>
  simp only at h; subst h
  exact ⟨rfl, rfl⟩

theorem bioFifo_push_eq {f : BioFifo} {v : BitVec 32} (hw : f.writable = true) :
    f.push v = BioFifo.mk (f.entries ++ [v]) f.lastRead := by
  cases f with | mk es lr => simp [BioFifo.push, hw]

theorem bioFifo_push_mk {es : List (BitVec 32)} {lr v : BitVec 32} (h : es.length ≤ 8) :
    (BioFifo.mk es lr).push v = BioFifo.mk (es ++ [v]) lr :=
  bioFifo_push_eq (bioFifo_writable_of_lt h)

private theorem bioFifo_push_1 (a lr v : BitVec 32) : (BioFifo.mk [a] lr).push v = BioFifo.mk [a,
    v] lr := bioFifo_push_mk (by simp)
private theorem bioFifo_push_2 (a b lr v : BitVec 32) : (BioFifo.mk [a,
    b] lr).push v = BioFifo.mk [a, b, v] lr := bioFifo_push_mk (by simp)
private theorem bioFifo_push_3 (a b c lr v : BitVec 32) : (BioFifo.mk [a, b,
    c] lr).push v = BioFifo.mk [a, b, c, v] lr := bioFifo_push_mk (by simp)
private theorem bioFifo_push_4 (a b c d lr v : BitVec 32) : (BioFifo.mk [a, b, c,
    d] lr).push v = BioFifo.mk [a, b, c, d, v] lr := bioFifo_push_mk (by simp)
private theorem bioFifo_push_5 (a b c d e lr v : BitVec 32) : (BioFifo.mk [a, b, c, d,
    e] lr).push v = BioFifo.mk [a, b, c, d, e, v] lr := bioFifo_push_mk (by simp)
private theorem bioFifo_push_6 (a b c d e f lr v : BitVec 32) : (BioFifo.mk [a, b, c, d, e,
    f] lr).push v = BioFifo.mk [a, b, c, d, e, f, v] lr := bioFifo_push_mk (by simp)
private theorem bioFifo_push_7 (a b c d e f g lr v : BitVec 32) : (BioFifo.mk [a, b, c, d, e, f,
    g] lr).push v = BioFifo.mk [a, b, c, d, e, f, g, v] lr := bioFifo_push_mk (by simp)

theorem core1_jal_step (cid : CoreId) (k : Nat) (hk : k < core1EdCtrlSpecs.length)
    (off : Nat) (imm target retPc : BitVec 32) (fs : FastState)
    (he : core1EdCtrlSpecs[k] = (off, .jal .x1 imm, 2))
    (hpc : fs.pc = BitVec.ofNat 32 off)
    (htgt : (BitVec.ofNat 32 off + imm) &&& ~~~1#32 = target)
    (hret : (BitVec.ofNat 32 off + 2#32) &&& ~~~1#32 = retPc) :
    Core1Pure cid [BitVec.ofNat 32 off] fs { fs.setR .x1 retPc with pc := target } := by
  have h := Core1Pure.of_step cid off (.jal .x1 imm) 2 fs (cert_ed_ctrl k hk _ he) rfl hpc trivial
  have hEq : execFastOp cid {} (.jal .x1 imm) 2 fs = { fs.setR .x1 retPc with pc := target } := by
    dsimp only [execFastOp]; rw [hpc, htgt, hret]
  exact h.castPost' hEq

theorem core1_single_op_step (cid : CoreId) (k : Nat) (hk : k < core1EdCtrlSpecs.length)
    (off : Nat) (op : FastOp) (sz : Nat) (fs : FastState)
    (he : core1EdCtrlSpecs[k] = (off, op, sz))
    (hpc : fs.pc = BitVec.ofNat 32 off) (hcf : op.isClockFree = true)
    (hr : fastOpReady ed25519_1core.imageBytes op fs) :
    Core1Pure cid [BitVec.ofNat 32 off] fs (execFastOp cid {} op sz fs) :=
  Core1Pure.of_step cid off op sz fs (cert_ed_ctrl k hk _ he) hcf hpc hr

theorem core1_fe_slot_compat (a b : Nat) (h : a = b ∨ a + 8 ≤ b ∨ b + 8 ≤ a) :
    SlotCompat a b := by
  rcases h with rfl | h1 | h2
  · exact Or.inl rfl
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr h2)

theorem memVal8_eq_of_mem_eq {fs1 fs2 : FastState} (h : fs1.mem = fs2.mem) (w : Nat) :
    memVal8 fs1 w = memVal8 fs2 w := by
  simp only [memVal8, memSlice8, h]

theorem memVal8_keep_mul {fs1 fs2 : FastState} {w dstW : Nat}
    (hw : w + 8 ≤ 1024) (hdj1 : w + 8 ≤ 972 ∨ 984 ≤ w) (hdj2 : w + 8 ≤ dstW ∨ dstW + 8 ≤ w)
    (h : ∀ a : BitVec 10, (a.toNat < 972 ∨ 984 ≤ a.toNat) →
      (a.toNat < dstW ∨ dstW + 8 ≤ a.toNat) → fs1.mem a = fs2.mem a) :
    memVal8 fs1 w = memVal8 fs2 w := by
  apply congrArg limbs32Val
  apply memSlice8_congr
  intro k hk
  have hb : (BitVec.ofNat 10 (w + k)).toNat = w + k := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact h _ (by rw [hb]; omega) (by rw [hb]; omega)

theorem core1ImemOk_of_mul {fs1 fs2 : FastState} {dstW : Nat}
    (h : Core1ImemOk fs1) (hd : 966 ≤ dstW)
    (hf : ∀ a : BitVec 10, (a.toNat < 972 ∨ 984 ≤ a.toNat) →
      (a.toNat < dstW ∨ dstW + 8 ≤ a.toNat) → fs2.mem a = fs1.mem a) : Core1ImemOk fs2 :=
  core1ImemOk_of_frame h (fun a ha => hf a (Or.inl (by omega)) (Or.inl (by omega)))

/-! ## 5. `ext_madd` Setup (`0x43a..0x488`) & Body (`0x488..0x4e6`) -/

private theorem bv32_comb_idx_math (d : Nat) (hd : d < 16) (c : Fin 2) :
    let dBv := BitVec.ofNat 32 d
    let negB : Bool := d < 8
    let negV : BitVec 32 := if dBv < 8#32 then 1#32 else 0#32
    let mask : BitVec 32 := 0#32 - negV
    let idxBv : BitVec 32 := (dBv ^^^ mask) &&& 7#32
    let idx : Fin 8 := ⟨(if negB then 7 - d else d - 8) % 8, Nat.mod_lt _ (by decide)⟩
    let baseW := 582 + c.val * 192 + idx.val * 8
    let baseAddr : BitVec 32 :=
      ((1#32 <<< 12) + 0xfffff918#32) + BitVec.ofNat 32 (c.val * 768) + (idxBv <<< 5)
    let sh8 : BitVec 32 := negV <<< 8
    let pA := baseAddr + sh8
    let pB := (sh8 ^^^ 0x100#32) + baseAddr
    let pC := baseAddr + 0x200#32
    let pF := (negV <<< 6) ^^^ (BitVec.ofNat 32 (4 * 984) + 0x80#32)
    let pG := pF ^^^ 0x40#32
    pA = BitVec.ofNat 32 (4 * (baseW + (if negB then 64 else 0))) ∧
    pB = BitVec.ofNat 32 (4 * (baseW + (if negB then 0 else 64))) ∧
    pC = BitVec.ofNat 32 (4 * (baseW + 128)) ∧
    pF = BitVec.ofNat 32 (4 * (if negB then 1000 else 1016)) ∧
    pG = BitVec.ofNat 32 (4 * (if negB then 1016 else 1000)) := by
  cases c with | mk cv hcv =>
  have hc : cv = 0 ∨ cv = 1 := by omega
  have hd16 : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨
      d = 8 ∨ d = 9 ∨ d = 10 ∨ d = 11 ∨ d = 12 ∨ d = 13 ∨ d = 14 ∨ d = 15 := by omega
  rcases hc with rfl | rfl <;>
  · rcases hd16 with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      · dsimp only; decide

/-- `ext_madd` setup (`0x43a..0x488`): pops `loopCnt`, calls `pop_comb_bits`, decodes signed
Niels addresses `(pA, pB, pC)` and swap addresses `(pF, pG)`, and pushes 8 words to FIFO1. -/
theorem core1_ext_madd_setup (cid : CoreId) (fs : FastState)
    (c : Fin 2) (w3 w2 w1 w0 : BitVec 32) (tail : List (BitVec 32))
    (loopCnt retPc : BitVec 32) (htail : tail.length ≤ 4)
    (hpc : fs.pc = 0x0000043a#32)
    (hsp : fs.getR .x2 = BitVec.ofNat 32 (4 * 984))
    (ha0 : fs.getR .x10 = BitVec.ofNat 32 (c.val * 768))
    (hra : fs.getR .x1 = retPc)
    (hf0 : fs.f0.entries = w3 :: w2 :: w1 :: w0 :: tail)
    (hf1 : fs.f1.entries = [loopCnt]) :
    let d := (w3.toNat / 2 ^ 31) * 8 + (w2.toNat / 2 ^ 31) * 4 +
             (w1.toNat / 2 ^ 31) * 2 + (w0.toNat / 2 ^ 31)
    let negB : Bool := d < 8
    let idx : Fin 8 := ⟨(if negB then 7 - d else d - 8) % 8, Nat.mod_lt _ (by decide)⟩
    let baseW := 582 + c.val * 192 + idx.val * 8
    ∃ fs', Core1Pure cid extMaddSetupPcs fs fs' ∧
      fs'.pc = 0x00000488#32 ∧
      fs'.getR .x2 = BitVec.ofNat 32 (4 * 984) ∧
      fs'.mem = fs.mem ∧
      fs'.f0.entries = tail ++ [w3 <<< 1, w2 <<< 1, w1 <<< 1, w0 <<< 1] ∧
      fs'.f1.entries =
        [ BitVec.ofNat 32 (4 * (baseW + (if negB then 64 else 0)))
        , BitVec.ofNat 32 (4 * (baseW + (if negB then 0 else 64)))
        , BitVec.ofNat 32 (4 * (baseW + 128))
        , BitVec.ofNat 32 (c.val * 768)
        , BitVec.ofNat 32 (4 * (if negB then 1000 else 1016))
        , BitVec.ofNat 32 (4 * (if negB then 1016 else 1000))
        , retPc
        , loopCnt ] ∧
      fs'.f2 = fs.f2 ∧ fs'.f3 = fs.f3 := by
  let d := (w3.toNat / 2 ^ 31) * 8 + (w2.toNat / 2 ^ 31) * 4 +
           (w1.toNat / 2 ^ 31) * 2 + (w0.toNat / 2 ^ 31)
  have hd16 : d < 16 := by
    have := w3.isLt; have := w2.isLt; have := w1.isLt; have := w0.isLt; dsimp only [d]; omega
  have ⟨hR1, hPop1⟩ := bioFifo_pop_of_cons hf1
  -- Block 0 (`0x43a..0x43e`): fifoPop .x11 1, mv .x12 .x1
  have hB0C := cert_ed_blk 0 (by decide) _ _ _ _ rfl
  have hB0R : opsReady ed25519_1core.imageBytes [.fifoPop .x11 1, .add .x12 .x0 .x1] fs := by
    dsimp only [opsReady, execOpPure, fastOpReady]
    rw [getFifo_1, hR1]
    exact ⟨rfl, trivial, trivial⟩
  have hB0 := Core1Pure.of_straight cid _ 0x43a 0x43e _ fs hB0C.1 hB0C.2.1 hB0C.2.2 hpc hB0R
  obtain ⟨s0, hs0⟩ : ∃ x, x = execOpsPure [.fifoPop .x11 1, .add .x12 .x0 .x1] fs := ⟨_, rfl⟩
  replace hB0 := hB0.castPost' (by rw [← hs0])
  have hs0R : ∀ r,
    s0.getR r = if r = .x12 then retPc else if r = .x11 then loopCnt else fs.getR r := fun r => by
    rw [hs0]; dsimp only [execOpsPure, execOpPure]
    simp only [core1_getR_setR_ite, getR_setFifo, getFifo_1, hPop1, core1_getR_x0, BitVec.zero_add,
      reduceCtorEq, ↓reduceIte, hra]
  have hs0MF : s0.mem = fs.mem ∧ s0.f0 = fs.f0 ∧ s0.f1 = BioFifo.mk [] loopCnt ∧
      s0.f2 = fs.f2 ∧ s0.f3 = fs.f3 := by
    rw [hs0]; dsimp only [execOpsPure, execOpPure]
    simp only [mem_setR, mem_setFifo, f0_setR, f1_setR, f2_setR, f3_setR,
      f0_setFifo_1, f1_setFifo_1, f2_setFifo_1, f3_setFifo_1, getFifo_1, hPop1, and_self]
  -- Call `pop_comb_bits` (`0x43e -> 0x414 -> 0x440`)
  have hJal := core1_jal_step cid 0 (by decide) 0x43e 0xffffffd6#32 0x414#32 0x440#32
    { s0 with pc := BitVec.ofNat 32 0x43e } rfl rfl (by decide) (by decide)
  obtain ⟨s0c, hs0c⟩ : ∃ x, x = ({ s0.setR .x1 0x440#32 with pc := 0x414#32 } : FastState) :=
    ⟨_, rfl⟩
  replace hJal := hJal.castPost' (by rw [setR_with_pc, ← hs0c])
  have ⟨s1, hPcb, h1pc, h1x13, h1f0, h1x2, _, h1x10, h1x11, h1x12, _, _, h1f1, h1f2, h1f3, h1m⟩ :=
    core1_pop_comb_bits_spec cid s0c w3 w2 w1 w0 tail 0x440#32
      (by rw [hs0c]) (by rw [hs0c, getR_with_pc, getR_setR_same _ .x1 _ (by decide)]) (by decide)
      (by rw [hs0c, f0_with_pc, f0_setR, hs0MF.2.1, hf0]) htail
  have h1regs : s1.getR .x2 = BitVec.ofNat 32 (4 * 984) ∧
      s1.getR .x10 = BitVec.ofNat 32 (c.val * 768) ∧
      s1.getR .x11 = loopCnt ∧ s1.getR .x12 = retPc ∧
      s1.f1 = BioFifo.mk [] loopCnt := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [h1x2, hs0c, getR_with_pc, getR_setR_ne _ .x1 .x2 _ (by decide), hs0R .x2]; exact hsp
    · rw [h1x10, hs0c, getR_with_pc, getR_setR_ne _ .x1 .x10 _ (by decide), hs0R .x10]; exact ha0
    · rw [h1x11, hs0c, getR_with_pc, getR_setR_ne _ .x1 .x11 _ (by decide), hs0R .x11]; rfl
    · rw [h1x12, hs0c, getR_with_pc, getR_setR_ne _ .x1 .x12 _ (by decide), hs0R .x12]; rfl
    · rw [h1f1, hs0c, f1_with_pc, f1_setR, hs0MF.2.2.1]
  -- Block 1 (`0x440..0x488`): execute in 6 chunks (each <= 5 ops!)
  have hB1C := cert_ed_blk 1 (by decide) _ _ _ _ rfl
  let negV : BitVec 32 := if BitVec.ofNat 32 d < 8#32 then 1#32 else 0#32
  let mask : BitVec 32 := 0#32 - negV
  let idxBv : BitVec 32 := (BitVec.ofNat 32 d ^^^ mask) &&& 7#32
  let baseAddr : BitVec 32 :=
    ((1#32 <<< 12) + 0xfffff918#32) + BitVec.ofNat 32 (c.val * 768) + (idxBv <<< 5)
  let sh8 : BitVec 32 := negV <<< 8
  let pA := baseAddr + sh8
  let pB := (sh8 ^^^ 0x100#32) + baseAddr
  let pC := baseAddr + 0x200#32
  let pF := (negV <<< 6) ^^^ (BitVec.ofNat 32 (4 * 984) + 0x80#32)
  let pG := pF ^^^ 0x40#32
  -- Chunk 1: maddSetupOps1
  obtain ⟨u1, hu1⟩ : ∃ x, x = execOpsPure maddSetupOps1 s1 := ⟨_, rfl⟩
  have hu1R : ∀ r, u1.getR r = if r = .x13 then idxBv else if r = .x14 then mask
      else if r = .x5 then negV else s1.getR r := fun r => by
    rw [hu1]; dsimp only [maddSetupOps1, execOpsPure, execOpPure, negV, mask, idxBv, d]
    simp only [core1_getR_setR_ite, core1_getR_x0, reduceCtorEq, ↓reduceIte, h1x13]
    by_cases h0 : r = .x0
    · subst h0; rfl
    · by_cases h1 : r = .x13 <;> simp only [h1, ↓reduceIte]
  have hu1MF : u1.mem = s1.mem ∧ u1.f0 = s1.f0 ∧ u1.f1 = s1.f1 ∧ u1.f2 = s1.f2 ∧ u1.f3 = s1.f3 := by
    rw [hu1]
    dsimp only [maddSetupOps1, execOpsPure, execOpPure]
    simp only [mem_setR, f0_setR, f1_setR, f2_setR, f3_setR, and_self]
  -- Chunk 2: maddSetupOps2
  obtain ⟨u2, hu2⟩ : ∃ x, x = execOpsPure maddSetupOps2 u1 := ⟨_, rfl⟩
  have hu2R : ∀ r,
    u2.getR r = if r = .x14 then baseAddr else if r = .x13 then idxBv <<< 5 else u1.getR r :=
    fun r => by
    rw [hu2]; dsimp only [maddSetupOps2, execOpsPure, execOpPure, baseAddr]
    simp only [core1_getR_setR_ite, reduceCtorEq, ↓reduceIte, hu1R .x13, hu1R .x10, h1regs.2.1]
    by_cases h0 : r = .x0
    · subst h0; rfl
    · by_cases h1 : r = .x14 <;> simp only [h1, ↓reduceIte]
  have hu2MF : u2.mem = s1.mem ∧ u2.f0 = s1.f0 ∧ u2.f1 = s1.f1 ∧ u2.f2 = s1.f2 ∧ u2.f3 = s1.f3 := by
    rw [hu2]; dsimp only [maddSetupOps2, execOpsPure, execOpPure]
    simp only [mem_setR, f0_setR, f1_setR, f2_setR, f3_setR, hu1MF.1, hu1MF.2.1, hu1MF.2.2.1,
      hu1MF.2.2.2.1, hu1MF.2.2.2.2, and_self]
  -- Chunk 3: maddSetupOps3
  obtain ⟨u3, hu3⟩ : ∃ x, x = execOpsPure maddSetupOps3 u2 := ⟨_, rfl⟩
  have hu3R : ∀ r, u3.getR r = if r = .x15 then sh8 ^^^ 0x100#32 else if r = .x13 then pA
      else if r = .x8 then negV else u2.getR r := fun r => by
    rw [hu3]; dsimp only [maddSetupOps3, execOpsPure, execOpPure, sh8, pA]
    simp only [core1_getR_setR_ite, core1_getR_x0, BitVec.zero_add, reduceCtorEq, ↓reduceIte,
      hu2R .x5, hu1R .x5, hu2R .x14]
    by_cases h0 : r = .x0
    · subst h0; rfl
    · by_cases h1 : r = .x15 <;> simp only [h1, ↓reduceIte]
  have hu3MF : u3.mem = s1.mem ∧ u3.f0 = s1.f0 ∧ u3.f1 = s1.f1 ∧ u3.f2 = s1.f2 ∧ u3.f3 = s1.f3 := by
    rw [hu3]; dsimp only [maddSetupOps3, execOpsPure, execOpPure]
    simp only [mem_setR, f0_setR, f1_setR, f2_setR, f3_setR, hu2MF.1, hu2MF.2.1, hu2MF.2.2.1,
      hu2MF.2.2.2.1, hu2MF.2.2.2.2, and_self]
  -- Chunk 4: maddSetupOps4 (1 fifoPush to empty f1)
  have hf1_0 : u3.f1 = BioFifo.mk [] loopCnt := hu3MF.2.2.1.trans h1regs.2.2.2.2
  have hw4 : u3.f1.writable = true := bioFifo_writable_of_lt (by rw [hf1_0]; dsimp only; decide)
  have hR4 : opsReady ed25519_1core.imageBytes maddSetupOps4 u3 := by
    dsimp only [maddSetupOps4, opsReady, execOpPure, fastOpReady]
    rw [getFifo_1, hw4]
    exact ⟨rfl, trivial, trivial, trivial, trivial, trivial⟩
  obtain ⟨u4, hu4⟩ : ∃ x, x = execOpsPure maddSetupOps4 u3 := ⟨_, rfl⟩
  have hu4R : ∀ r, u4.getR r = if r = .x9 then BitVec.ofNat 32 (4 * 984) + 0x80#32
      else if r = .x8 then negV <<< 6 else if r = .x14 then pC else if r =
        .x15 then pB else u3.getR r := fun r => by
    rw [hu4]; dsimp only [maddSetupOps4, execOpsPure, execOpPure, pB, pC]
    simp only [core1_getR_setR_ite, getR_setFifo, reduceCtorEq, ↓reduceIte,
      hu3R .x15, hu3R .x14, hu2R .x14, hu3R .x8, hu3R .x2, hu2R .x2, hu1R .x2, h1regs.1]
  have hu4MF : u4.mem = s1.mem ∧ u4.f0 = s1.f0 ∧ u4.f1 = BioFifo.mk [pA] loopCnt ∧ u4.f2 = s1.f2 ∧
    u4.f3 = s1.f3 := by
    refine ⟨by rw [hu4]; dsimp only [maddSetupOps4, execOpsPure, execOpPure]; rw [mem_setR,
      mem_setR, mem_setR, mem_setR, mem_setFifo, hu3MF.1],
      by rw [hu4]; dsimp only [maddSetupOps4, execOpsPure, execOpPure]; rw [f0_setR, f0_setR,
        f0_setR, f0_setR, f0_setFifo_1, hu3MF.2.1],
      ?_,
      by rw [hu4]; dsimp only [maddSetupOps4, execOpsPure, execOpPure]; rw [f2_setR, f2_setR,
        f2_setR, f2_setR, f2_setFifo_1, hu3MF.2.2.2.1],
      by rw [hu4]; dsimp only [maddSetupOps4, execOpsPure, execOpPure]; rw [f3_setR, f3_setR,
        f3_setR, f3_setR, f3_setFifo_1, hu3MF.2.2.2.2]⟩
    rw [hu4]; dsimp only [maddSetupOps4, execOpsPure, execOpPure]
    have hx13 : u3.getR .x13 = pA := by rw [hu3R .x13]; rfl
    rw [f1_setR, f1_setR, f1_setR, f1_setR, f1_setFifo_1, getFifo_1, hx13, bioFifo_push_eq hw4,
      hf1_0]
    rfl
  -- Chunk 5: maddSetupOps5 (3 fifoPushes -> length 1 -> 2 -> 3 -> 4)
  have hR5 : opsReady ed25519_1core.imageBytes maddSetupOps5 u4 := by
    refine ⟨trivial, ?_, trivial, ?_, ?_, trivial⟩
    · dsimp only [execOpPure, fastOpReady]; rw [getFifo_1, f1_setR, hu4MF.2.2.1]; rfl
    · dsimp only [execOpPure, fastOpReady]
      rw [getFifo_1, f1_setR, f1_setFifo_1, getFifo_1, f1_setR, hu4MF.2.2.1]
      rfl
    · dsimp only [execOpPure, fastOpReady]
      rw [getFifo_1, f1_setFifo_1, getFifo_1, f1_setR, f1_setFifo_1, getFifo_1, f1_setR,
        hu4MF.2.2.1]
      rfl
  obtain ⟨u5, hu5⟩ : ∃ x, x = execOpsPure maddSetupOps5 u4 := ⟨_, rfl⟩
  have hu5R : ∀ r, u5.getR r = if r = .x9 then pG else if r = .x8 then pF else u4.getR r :=
    fun r => by
    rw [hu5]; dsimp only [maddSetupOps5, execOpsPure, execOpPure, pF, pG]
    simp only [core1_getR_setR_ite, getR_setFifo, reduceCtorEq, ↓reduceIte, hu4R .x8, hu4R .x9]
  have hu5MF : u5.mem = s1.mem ∧ u5.f0 = s1.f0 ∧
      u5.f1 = BioFifo.mk [pA, pB, pC, BitVec.ofNat 32 (c.val * 768)] loopCnt ∧
      u5.f2 = s1.f2 ∧ u5.f3 = s1.f3 := by
    refine ⟨by rw [hu5]; dsimp only [maddSetupOps5, execOpsPure, execOpPure]; rw [mem_setFifo,
      mem_setFifo, mem_setR, mem_setFifo, mem_setR, hu4MF.1],
      by rw [hu5]; dsimp only [maddSetupOps5, execOpsPure, execOpPure]; rw [f0_setFifo_1,
        f0_setFifo_1, f0_setR, f0_setFifo_1, f0_setR, hu4MF.2.1],
      ?_,
      by rw [hu5]; dsimp only [maddSetupOps5, execOpsPure, execOpPure]; rw [f2_setFifo_1,
        f2_setFifo_1, f2_setR, f2_setFifo_1, f2_setR, hu4MF.2.2.2.1],
      by rw [hu5]; dsimp only [maddSetupOps5, execOpsPure, execOpPure]; rw [f3_setFifo_1,
        f3_setFifo_1, f3_setR, f3_setFifo_1, f3_setR, hu4MF.2.2.2.2]⟩
    rw [hu5]; dsimp only [maddSetupOps5, execOpsPure, execOpPure]
    have hx15 : u4.getR .x15 = pB := by rw [hu4R .x15]; rfl
    have hx14 : u4.getR .x14 = pC := by rw [hu4R .x14]; rfl
    have hx10 : u4.getR .x10 = BitVec.ofNat 32 (c.val * 768) := by
      rw [hu4R .x10]
      simp only [reduceCtorEq, ↓reduceIte, hu3R .x10, hu2R .x10, hu1R .x10, h1regs.2.1]
    rw [f1_setFifo_1, getFifo_1, f1_setFifo_1, getFifo_1, f1_setR, f1_setFifo_1, getFifo_1, f1_setR,
      hu4MF.2.2.1]
    simp only [getR_setFifo, core1_getR_setR_ite, reduceCtorEq, ↓reduceIte, hx15, hx14, hx10]
    rw [bioFifo_push_1, bioFifo_push_2, bioFifo_push_3]
  -- Chunk 6: maddSetupOps6 (4 fifoPushes -> length 4 -> 5 -> 6 -> 7 -> 8)
  have hR6 : opsReady ed25519_1core.imageBytes maddSetupOps6 u5 := by
    refine ⟨?_, ?_, ?_, ?_, trivial⟩
    · dsimp only [execOpPure, fastOpReady]
      rw [getFifo_1, hu5MF.2.2.1]
      exact bioFifo_writable_of_lt (by simp)
    · dsimp only [execOpPure, fastOpReady]
      rw [getFifo_1, f1_setFifo_1, getFifo_1, hu5MF.2.2.1]
      exact bioFifo_push_writable (by simp)
    · dsimp only [execOpPure, fastOpReady]
      rw [getFifo_1, f1_setFifo_1, getFifo_1, f1_setFifo_1, getFifo_1, hu5MF.2.2.1, bioFifo_push_4]
      exact bioFifo_push_writable (by simp)
    · dsimp only [execOpPure, fastOpReady]
      rw [getFifo_1, f1_setFifo_1, getFifo_1, f1_setFifo_1, getFifo_1, f1_setFifo_1, getFifo_1,
        hu5MF.2.2.1, bioFifo_push_4, bioFifo_push_5]
      exact bioFifo_push_writable (by simp)
  have hB1 := Core1Pure.of_straight cid _ 0x440 0x488 _ s1 hB1C.1 hB1C.2.1 hB1C.2.2 h1pc
    (by simp only [opsReady_append, execOpsPure_append, ← hu1, ← hu2, ← hu3, ← hu4, ← hu5]
        exact ⟨⟨⟨⟨⟨by dsimp only [maddSetupOps1, opsReady, fastOpReady]; exact ⟨trivial, trivial,
          trivial, trivial, trivial⟩,
          by dsimp only [maddSetupOps2, opsReady, fastOpReady]; exact ⟨trivial, trivial, trivial,
            trivial, trivial, trivial⟩⟩,
          by dsimp only [maddSetupOps3, opsReady, fastOpReady]; exact ⟨trivial, trivial, trivial,
            trivial, trivial, trivial⟩⟩,
          hR4⟩, hR5⟩, hR6⟩)
  obtain ⟨u6, hu6⟩ : ∃ x, x = execOpsPure maddSetupOps6 u5 := ⟨_, rfl⟩
  replace hB1 : Core1Pure cid (fastBlockPcs (decodeRangeTree core1Tree 0x440 28)) s1
    { u6 with pc := 0x00000488#32 } :=
    hB1.castPost' (by simp only [execOpsPure_append, ← hu1, ← hu2, ← hu3, ← hu4, ← hu5, ← hu6])
  have hu6x2 : u6.getR .x2 = BitVec.ofNat 32 (4 * 984) := by
    rw [hu6]; dsimp only [maddSetupOps6, execOpsPure, execOpPure]
    rw [getR_setFifo, getR_setFifo, getR_setFifo, getR_setFifo, hu5R .x2]
    simp only [reduceCtorEq, ↓reduceIte, hu4R .x2, hu3R .x2, hu2R .x2, hu1R .x2, h1regs.1]
  have hu6f1 : u6.f1.entries = [pA, pB, pC, BitVec.ofNat 32 (c.val * 768), pF, pG, retPc,
    loopCnt] := by
    rw [hu6]; dsimp only [maddSetupOps6, execOpsPure, execOpPure]
    have hx8 : u5.getR .x8 = pF := by rw [hu5R .x8]; rfl
    have hx9 : u5.getR .x9 = pG := by rw [hu5R .x9]; rfl
    have hx12 : u5.getR .x12 = retPc := by
      rw [hu5R .x12]
      simp only [reduceCtorEq, ↓reduceIte, hu4R .x12, hu3R .x12, hu2R .x12, hu1R .x12,
        h1regs.2.2.2.1]
    have hx11 : u5.getR .x11 = loopCnt := by
      rw [hu5R .x11]
      simp only [reduceCtorEq, ↓reduceIte, hu4R .x11, hu3R .x11, hu2R .x11, hu1R .x11, h1regs.2.2.1]
    rw [f1_setFifo_1, getFifo_1, f1_setFifo_1, getFifo_1, f1_setFifo_1, getFifo_1, f1_setFifo_1,
      getFifo_1, hu5MF.2.2.1]
    simp only [getR_setFifo, hx8, hx9, hx12, hx11]
    rw [bioFifo_push_4, bioFifo_push_5, bioFifo_push_6, bioFifo_push_7]
  have hMath := bv32_comb_idx_math d hd16 c
  refine ⟨{ u6 with pc := 0x00000488#32 }, ((hB0.trans hJal).trans hPcb).trans hB1, rfl,
    by rw [getR_with_pc, hu6x2],
    by rw [mem_with_pc, hu6]; dsimp only [maddSetupOps6, execOpsPure, execOpPure]
       rw [mem_setFifo, mem_setFifo, mem_setFifo, mem_setFifo, hu5MF.1, h1m, hs0c, mem_with_pc,
         mem_setR, hs0MF.1],
    by rw [f0_with_pc, hu6]; dsimp only [maddSetupOps6, execOpsPure, execOpPure]
       rw [f0_setFifo_1, f0_setFifo_1, f0_setFifo_1, f0_setFifo_1, hu5MF.2.1, h1f0],
    by rw [f1_with_pc, hu6f1]
       dsimp only [pA, pB, pC, pF, pG, sh8, baseAddr, idxBv, mask, negV]
       rw [hMath.1, hMath.2.1, hMath.2.2.1, hMath.2.2.2.2, hMath.2.2.2.1],
    by rw [f2_with_pc, hu6]; dsimp only [maddSetupOps6, execOpsPure, execOpPure]
       rw [f2_setFifo_1, f2_setFifo_1, f2_setFifo_1, f2_setFifo_1, hu5MF.2.2.2.1, h1f2, hs0c,
         f2_with_pc, f2_setR, hs0MF.2.2.2.1],
    by rw [f3_with_pc, hu6]; dsimp only [maddSetupOps6, execOpsPure, execOpPure]
       rw [f3_setFifo_1, f3_setFifo_1, f3_setFifo_1, f3_setFifo_1, hu5MF.2.2.2.2, h1f3, hs0c,
         f3_with_pc, f3_setR, hs0MF.2.2.2.2]⟩

/-! ## 6. Uniform Call Wrappers for `sp = 4 * 984` Field Operations -/

theorem ed_call_fe_add (cid : CoreId) (k : Nat) (hk : k < core1EdCtrlSpecs.length)
    (off : Nat) (imm retPc : BitVec 32) (fs : FastState) (dstW src1W src2W : Nat)
    (he : core1EdCtrlSpecs[k] = (off, .jal .x1 imm, 2))
    (htgt : (BitVec.ofNat 32 off + imm) &&& ~~~1#32 = 0x00000008#32)
    (hret : (BitVec.ofNat 32 off + 2#32) &&& ~~~1#32 = retPc)
    (hretAl : retPc &&& ~~~1#32 = retPc)
    (hdLo : 966 ≤ dstW) (hdHi : dstW + 8 ≤ 1024)
    (hs1Lo : 1 ≤ src1W) (hs1Hi : src1W + 8 ≤ 1024) (hs2Lo : 1 ≤ src2W) (hs2Hi : src2W + 8 ≤ 1024)
    (hc1 : SlotCompat dstW src1W) (hc2 : SlotCompat dstW src2W)
    (hpc : fs.pc = BitVec.ofNat 32 off)
    (ha0 : fs.getR .x10 = BitVec.ofNat 32 (4 * dstW))
    (ha1 : fs.getR .x11 = BitVec.ofNat 32 (4 * src1W))
    (ha2 : fs.getR .x12 = BitVec.ofNat 32 (4 * src2W)) :
    ∃ fs', Core1Pure cid ([BitVec.ofNat 32 off] ++ feAddPcs) fs fs' ∧
      fs'.pc = retPc ∧
      memVal8 fs' dstW % p25519 = feAdd (memVal8 fs src1W) (memVal8 fs src2W) ∧
      (∀ a : BitVec 10, a.toNat < dstW ∨ dstW + 8 ≤ a.toNat → fs'.mem a = fs.mem a) ∧
      fs'.getR .x2 = fs.getR .x2 ∧ fs'.getR .x10 = fs.getR .x10 ∧
      fs'.getR .x11 = fs.getR .x11 ∧ fs'.getR .x12 = fs.getR .x12 ∧
      fs'.f0 = fs.f0 ∧ fs'.f1 = fs.f1 ∧ fs'.f2 = fs.f2 ∧ fs'.f3 = fs.f3 := by
  have hJ := core1_jal_step cid k hk off imm 0x8#32 retPc fs he hpc htgt hret
  obtain ⟨s0, hs0⟩ : ∃ x, x = ({ fs.setR .x1 retPc with pc := 0x8#32 } : FastState) := ⟨_, rfl⟩
  replace hJ := hJ.castPost' (by rw [← hs0])
  have ⟨s1, hA, hpc1, hval, hfm, hx2, _, hx10, hx11, hx12, _, _, hf0, hf1, hf2, hf3⟩ :=
    core1_fe_add_spec cid s0 dstW src1W src2W retPc hdLo hdHi hs1Lo hs1Hi hs2Lo hs2Hi hc1 hc2
      (by rw [hs0])
      (by rw [hs0, getR_with_pc, getR_setR_ne _ .x1 .x10 _ (by decide), ha0])
      (by rw [hs0, getR_with_pc, getR_setR_ne _ .x1 .x11 _ (by decide), ha1])
      (by rw [hs0, getR_with_pc, getR_setR_ne _ .x1 .x12 _ (by decide), ha2])
      (by rw [hs0, getR_with_pc, getR_setR_same _ .x1 _ (by decide)]) hretAl
  have hm0 : s0.mem = fs.mem := by rw [hs0, mem_with_pc, mem_setR]
  refine ⟨s1, hJ.trans hA, hpc1, by simp only [memVal8_eq_of_mem_eq hm0] at hval; exact hval,
    fun a ha => (hfm a ha).trans (congrFun hm0 a),
    hx2.trans (by rw [hs0, getR_with_pc, getR_setR_ne _ .x1 .x2 _ (by decide)]),
    hx10.trans (by rw [hs0, getR_with_pc, getR_setR_ne _ .x1 .x10 _ (by decide)]),
    hx11.trans (by rw [hs0, getR_with_pc, getR_setR_ne _ .x1 .x11 _ (by decide)]),
    hx12.trans (by rw [hs0, getR_with_pc, getR_setR_ne _ .x1 .x12 _ (by decide)]),
    hf0.trans (by rw [hs0, f0_with_pc, f0_setR]),
    hf1.trans (by rw [hs0, f1_with_pc, f1_setR]),
    hf2.trans (by rw [hs0, f2_with_pc, f2_setR]),
    hf3.trans (by rw [hs0, f3_with_pc, f3_setR])⟩

theorem ed_call_fe_dbl (cid : CoreId) (k : Nat) (hk : k < core1EdCtrlSpecs.length)
    (off : Nat) (imm retPc : BitVec 32) (fs : FastState) (dstW srcW : Nat)
    (he : core1EdCtrlSpecs[k] = (off, .jal .x1 imm, 2))
    (htgt : (BitVec.ofNat 32 off + imm) &&& ~~~1#32 = 0x00000006#32)
    (hret : (BitVec.ofNat 32 off + 2#32) &&& ~~~1#32 = retPc)
    (hretAl : retPc &&& ~~~1#32 = retPc)
    (hdLo : 966 ≤ dstW) (hdHi : dstW + 8 ≤ 1024) (hsLo : 1 ≤ srcW) (hsHi : srcW + 8 ≤ 1024)
    (hc : SlotCompat dstW srcW)
    (hpc : fs.pc = BitVec.ofNat 32 off)
    (ha0 : fs.getR .x10 = BitVec.ofNat 32 (4 * dstW))
    (ha1 : fs.getR .x11 = BitVec.ofNat 32 (4 * srcW)) :
    ∃ fs', Core1Pure cid ([BitVec.ofNat 32 off] ++ feDblPcs) fs fs' ∧
      fs'.pc = retPc ∧
      memVal8 fs' dstW % p25519 = feAdd (memVal8 fs srcW) (memVal8 fs srcW) ∧
      (∀ a : BitVec 10, a.toNat < dstW ∨ dstW + 8 ≤ a.toNat → fs'.mem a = fs.mem a) ∧
      fs'.getR .x2 = fs.getR .x2 ∧ fs'.getR .x10 = fs.getR .x10 ∧
      fs'.getR .x11 = fs.getR .x11 ∧
      fs'.f0 = fs.f0 ∧ fs'.f1 = fs.f1 ∧ fs'.f2 = fs.f2 ∧ fs'.f3 = fs.f3 := by
  have hJ := core1_jal_step cid k hk off imm 0x6#32 retPc fs he hpc htgt hret
  obtain ⟨s0, hs0⟩ : ∃ x, x = ({ fs.setR .x1 retPc with pc := 0x6#32 } : FastState) := ⟨_, rfl⟩
  replace hJ := hJ.castPost' (by rw [← hs0])
  have ⟨s1, hA, hpc1, hval, hfm, hx2, _, hx10, hx11, _, _, _, hf0, hf1, hf2, hf3⟩ :=
    core1_fe_dbl_spec cid s0 dstW srcW retPc hdLo hdHi hsLo hsHi hc
      (by rw [hs0])
      (by rw [hs0, getR_with_pc, getR_setR_ne _ .x1 .x10 _ (by decide), ha0])
      (by rw [hs0, getR_with_pc, getR_setR_ne _ .x1 .x11 _ (by decide), ha1])
      (by rw [hs0, getR_with_pc, getR_setR_same _ .x1 _ (by decide)]) hretAl
  have hm0 : s0.mem = fs.mem := by rw [hs0, mem_with_pc, mem_setR]
  refine ⟨s1, hJ.trans hA, hpc1, by simp only [memVal8_eq_of_mem_eq hm0] at hval; exact hval,
    fun a ha => (hfm a ha).trans (congrFun hm0 a),
    hx2.trans (by rw [hs0, getR_with_pc, getR_setR_ne _ .x1 .x2 _ (by decide)]),
    hx10.trans (by rw [hs0, getR_with_pc, getR_setR_ne _ .x1 .x10 _ (by decide)]),
    hx11.trans (by rw [hs0, getR_with_pc, getR_setR_ne _ .x1 .x11 _ (by decide)]),
    hf0.trans (by rw [hs0, f0_with_pc, f0_setR]),
    hf1.trans (by rw [hs0, f1_with_pc, f1_setR]),
    hf2.trans (by rw [hs0, f2_with_pc, f2_setR]),
    hf3.trans (by rw [hs0, f3_with_pc, f3_setR])⟩

theorem ed_call_fe_sub (cid : CoreId) (k : Nat) (hk : k < core1EdCtrlSpecs.length)
    (off : Nat) (imm retPc : BitVec 32) (fs : FastState) (dstW src1W src2W : Nat)
    (he : core1EdCtrlSpecs[k] = (off, .jal .x1 imm, 2))
    (htgt : (BitVec.ofNat 32 off + imm) &&& ~~~1#32 = 0x00000074#32)
    (hret : (BitVec.ofNat 32 off + 2#32) &&& ~~~1#32 = retPc)
    (hretAl : retPc &&& ~~~1#32 = retPc)
    (hdLo : 966 ≤ dstW) (hdHi : dstW + 8 ≤ 1024)
    (hs1Lo : 1 ≤ src1W) (hs1Hi : src1W + 8 ≤ 1024) (hs2Lo : 1 ≤ src2W) (hs2Hi : src2W + 8 ≤ 1024)
    (hc1 : SlotCompat dstW src1W) (hc2 : SlotCompat dstW src2W)
    (hpc : fs.pc = BitVec.ofNat 32 off)
    (ha0 : fs.getR .x10 = BitVec.ofNat 32 (4 * dstW))
    (ha1 : fs.getR .x11 = BitVec.ofNat 32 (4 * src1W))
    (ha2 : fs.getR .x12 = BitVec.ofNat 32 (4 * src2W)) :
    ∃ fs', Core1Pure cid ([BitVec.ofNat 32 off] ++ feSubPcs) fs fs' ∧
      fs'.pc = retPc ∧
      memVal8 fs' dstW % p25519 = feSub (memVal8 fs src1W) (memVal8 fs src2W) ∧
      (∀ a : BitVec 10, a.toNat < dstW ∨ dstW + 8 ≤ a.toNat → fs'.mem a = fs.mem a) ∧
      fs'.getR .x2 = fs.getR .x2 ∧ fs'.getR .x10 = fs.getR .x10 ∧
      fs'.getR .x11 = fs.getR .x11 ∧ fs'.getR .x12 = fs.getR .x12 ∧
      fs'.f0 = fs.f0 ∧ fs'.f1 = fs.f1 ∧ fs'.f2 = fs.f2 ∧ fs'.f3 = fs.f3 := by
  have hJ := core1_jal_step cid k hk off imm 0x74#32 retPc fs he hpc htgt hret
  obtain ⟨s0, hs0⟩ : ∃ x, x = ({ fs.setR .x1 retPc with pc := 0x74#32 } : FastState) := ⟨_, rfl⟩
  replace hJ := hJ.castPost' (by rw [← hs0])
  have ⟨s1, hA, hpc1, hval, hfm, hx2, _, hx10, hx11, hx12, _, _, hf0, hf1, hf2, hf3⟩ :=
    core1_fe_sub_spec cid s0 dstW src1W src2W retPc hdLo hdHi hs1Lo hs1Hi hs2Lo hs2Hi hc1 hc2
      (by rw [hs0])
      (by rw [hs0, getR_with_pc, getR_setR_ne _ .x1 .x10 _ (by decide), ha0])
      (by rw [hs0, getR_with_pc, getR_setR_ne _ .x1 .x11 _ (by decide), ha1])
      (by rw [hs0, getR_with_pc, getR_setR_ne _ .x1 .x12 _ (by decide), ha2])
      (by rw [hs0, getR_with_pc, getR_setR_same _ .x1 _ (by decide)]) hretAl
  have hm0 : s0.mem = fs.mem := by rw [hs0, mem_with_pc, mem_setR]
  refine ⟨s1, hJ.trans hA, hpc1, by simp only [memVal8_eq_of_mem_eq hm0] at hval; exact hval,
    fun a ha => (hfm a ha).trans (congrFun hm0 a),
    hx2.trans (by rw [hs0, getR_with_pc, getR_setR_ne _ .x1 .x2 _ (by decide)]),
    hx10.trans (by rw [hs0, getR_with_pc, getR_setR_ne _ .x1 .x10 _ (by decide)]),
    hx11.trans (by rw [hs0, getR_with_pc, getR_setR_ne _ .x1 .x11 _ (by decide)]),
    hx12.trans (by rw [hs0, getR_with_pc, getR_setR_ne _ .x1 .x12 _ (by decide)]),
    hf0.trans (by rw [hs0, f0_with_pc, f0_setR]),
    hf1.trans (by rw [hs0, f1_with_pc, f1_setR]),
    hf2.trans (by rw [hs0, f2_with_pc, f2_setR]),
    hf3.trans (by rw [hs0, f3_with_pc, f3_setR])⟩

theorem ed_call_fe_mul (cid : CoreId) (k : Nat) (hk : k < core1EdCtrlSpecs.length)
    (off : Nat) (imm retPc : BitVec 32) (fs : FastState) (dstW src1W src2W : Nat)
    (he : core1EdCtrlSpecs[k] = (off, .jal .x1 imm, 2))
    (htgt : (BitVec.ofNat 32 off + imm) &&& ~~~1#32 = 0x000000ec#32)
    (hret : (BitVec.ofNat 32 off + 2#32) &&& ~~~1#32 = retPc)
    (hretAl : retPc &&& ~~~1#32 = retPc)
    (hdLo : 984 ≤ dstW) (hdHi : dstW + 8 ≤ 1024)
    (hs1Hi : src1W + 8 ≤ 1024) (hs1Disj : 984 ≤ src1W ∨ src1W + 8 ≤ 972)
    (hs2Hi : src2W + 8 ≤ 1024) (hs2Disj : 984 ≤ src2W ∨ src2W + 8 ≤ 972)
    (hpc : fs.pc = BitVec.ofNat 32 off)
    (hsp : fs.getR .x2 = BitVec.ofNat 32 (4 * 984))
    (ha0 : fs.getR .x10 = BitVec.ofNat 32 (4 * dstW))
    (ha1 : fs.getR .x11 = BitVec.ofNat 32 (4 * src1W))
    (ha2 : fs.getR .x12 = BitVec.ofNat 32 (4 * src2W))
    (hf2 : fs.f2.entries = []) :
    ∃ fs', Core1Pure cid ([BitVec.ofNat 32 off] ++ feMulPcs) fs fs' ∧
      fs'.pc = retPc ∧
      memVal8 fs' dstW % p25519 = feMul (memVal8 fs src1W) (memVal8 fs src2W) ∧
      (∀ a : BitVec 10, (a.toNat < 972 ∨ 984 ≤ a.toNat) →
        (a.toNat < dstW ∨ dstW + 8 ≤ a.toNat) → fs'.mem a = fs.mem a) ∧
      fs'.getR .x2 = BitVec.ofNat 32 (4 * 984) ∧ fs'.getR .x10 = BitVec.ofNat 32 (4 * dstW) ∧
      fs'.f0 = fs.f0 ∧ fs'.f1 = fs.f1 ∧ fs'.f2.entries = [] ∧ fs'.f3 = fs.f3 := by
  have hJ := core1_jal_step cid k hk off imm 0xec#32 retPc fs he hpc htgt hret
  obtain ⟨s0, hs0⟩ : ∃ x, x = ({ fs.setR .x1 retPc with pc := 0xec#32 } : FastState) := ⟨_, rfl⟩
  replace hJ := hJ.castPost' (by rw [← hs0])
  have ⟨s1, hM, hpc1, hval, hfm, hx2, _, hx10, hf0, hf1, hf2', hf3⟩ :=
    core1_fe_mul_spec cid s0 984 dstW src1W src2W retPc (by decide) (by decide)
      (by omega) hdHi hdLo hs1Hi hs1Disj hs2Hi hs2Disj
      (by rw [hs0])
      (by rw [hs0, getR_with_pc, getR_setR_ne _ .x1 .x2 _ (by decide), hsp])
      (by rw [hs0, getR_with_pc, getR_setR_ne _ .x1 .x10 _ (by decide), ha0])
      (by rw [hs0, getR_with_pc, getR_setR_ne _ .x1 .x11 _ (by decide), ha1])
      (by rw [hs0, getR_with_pc, getR_setR_ne _ .x1 .x12 _ (by decide), ha2])
      (by rw [hs0, getR_with_pc, getR_setR_same _ .x1 _ (by decide)]) hretAl
      (by rw [hs0, f2_with_pc, f2_setR, hf2])
  have hm0 : s0.mem = fs.mem := by rw [hs0, mem_with_pc, mem_setR]
  refine ⟨s1, hJ.trans hM, hpc1, by simp only [memVal8_eq_of_mem_eq hm0] at hval; exact hval,
    fun a h1 h2 => (hfm a h1 h2).trans (congrFun hm0 a),
    hx2.trans (by rw [hs0, getR_with_pc, getR_setR_ne _ .x1 .x2 _ (by decide), hsp]),
    hx10.trans (by rw [hs0, getR_with_pc, getR_setR_ne _ .x1 .x10 _ (by decide), ha0]),
    hf0.trans (by rw [hs0, f0_with_pc, f0_setR]),
    hf1.trans (by rw [hs0, f1_with_pc, f1_setR]),
    hf2',
    hf3.trans (by rw [hs0, f3_with_pc, f3_setR])⟩

theorem ed_call_fe_mul_ip (cid : CoreId) (k : Nat) (hk : k < core1EdCtrlSpecs.length)
    (off : Nat) (imm retPc : BitVec 32) (fs : FastState) (dstW src2W : Nat)
    (he : core1EdCtrlSpecs[k] = (off, .jal .x1 imm, 2))
    (htgt : (BitVec.ofNat 32 off + imm) &&& ~~~1#32 = 0x000000ea#32)
    (hret : (BitVec.ofNat 32 off + 2#32) &&& ~~~1#32 = retPc)
    (hretAl : retPc &&& ~~~1#32 = retPc)
    (hdLo : 984 ≤ dstW) (hdHi : dstW + 8 ≤ 1024)
    (hs2Hi : src2W + 8 ≤ 1024) (hs2Disj : 984 ≤ src2W ∨ src2W + 8 ≤ 972)
    (hpc : fs.pc = BitVec.ofNat 32 off)
    (hsp : fs.getR .x2 = BitVec.ofNat 32 (4 * 984))
    (ha0 : fs.getR .x10 = BitVec.ofNat 32 (4 * dstW))
    (ha2 : fs.getR .x12 = BitVec.ofNat 32 (4 * src2W))
    (hf2 : fs.f2.entries = []) :
    ∃ fs', Core1Pure cid ([BitVec.ofNat 32 off] ++ feMulIpPcs) fs fs' ∧
      fs'.pc = retPc ∧
      memVal8 fs' dstW % p25519 = feMul (memVal8 fs dstW) (memVal8 fs src2W) ∧
      (∀ a : BitVec 10, (a.toNat < 972 ∨ 984 ≤ a.toNat) →
        (a.toNat < dstW ∨ dstW + 8 ≤ a.toNat) → fs'.mem a = fs.mem a) ∧
      fs'.getR .x2 = BitVec.ofNat 32 (4 * 984) ∧ fs'.getR .x10 = BitVec.ofNat 32 (4 * dstW) ∧
      fs'.f0 = fs.f0 ∧ fs'.f1 = fs.f1 ∧ fs'.f2.entries = [] ∧ fs'.f3 = fs.f3 := by
  have hJ := core1_jal_step cid k hk off imm 0xea#32 retPc fs he hpc htgt hret
  obtain ⟨s0, hs0⟩ : ∃ x, x = ({ fs.setR .x1 retPc with pc := 0xea#32 } : FastState) := ⟨_, rfl⟩
  replace hJ := hJ.castPost' (by rw [← hs0])
  have ⟨s1, hM, hpc1, hval, hfm, hx2, _, hx10, hf0, hf1, hf2', hf3⟩ :=
    core1_fe_mul_ip_spec cid s0 984 dstW src2W retPc (by decide) (by decide)
      (by omega) hdHi hdLo hs2Hi hs2Disj
      (by rw [hs0])
      (by rw [hs0, getR_with_pc, getR_setR_ne _ .x1 .x2 _ (by decide), hsp])
      (by rw [hs0, getR_with_pc, getR_setR_ne _ .x1 .x10 _ (by decide), ha0])
      (by rw [hs0, getR_with_pc, getR_setR_ne _ .x1 .x12 _ (by decide), ha2])
      (by rw [hs0, getR_with_pc, getR_setR_same _ .x1 _ (by decide)]) hretAl
      (by rw [hs0, f2_with_pc, f2_setR, hf2])
  have hm0 : s0.mem = fs.mem := by rw [hs0, mem_with_pc, mem_setR]
  refine ⟨s1, hJ.trans hM, hpc1, by simp only [memVal8_eq_of_mem_eq hm0] at hval; exact hval,
    fun a h1 h2 => (hfm a h1 h2).trans (congrFun hm0 a),
    hx2.trans (by rw [hs0, getR_with_pc, getR_setR_ne _ .x1 .x2 _ (by decide), hsp]),
    hx10.trans (by rw [hs0, getR_with_pc, getR_setR_ne _ .x1 .x10 _ (by decide), ha0]),
    hf0.trans (by rw [hs0, f0_with_pc, f0_setR]),
    hf1.trans (by rw [hs0, f1_with_pc, f1_setR]),
    hf2',
    hf3.trans (by rw [hs0, f3_with_pc, f3_setR])⟩

theorem ed_call_fe_sqr (cid : CoreId) (k : Nat) (hk : k < core1EdCtrlSpecs.length)
    (off : Nat) (imm retPc : BitVec 32) (fs : FastState) (dstW : Nat)
    (he : core1EdCtrlSpecs[k] = (off, .jal .x1 imm, 2))
    (htgt : (BitVec.ofNat 32 off + imm) &&& ~~~1#32 = 0x000000e8#32)
    (hret : (BitVec.ofNat 32 off + 2#32) &&& ~~~1#32 = retPc)
    (hretAl : retPc &&& ~~~1#32 = retPc)
    (hdLo : 984 ≤ dstW) (hdHi : dstW + 8 ≤ 1024)
    (hpc : fs.pc = BitVec.ofNat 32 off)
    (hsp : fs.getR .x2 = BitVec.ofNat 32 (4 * 984))
    (ha0 : fs.getR .x10 = BitVec.ofNat 32 (4 * dstW))
    (hf2 : fs.f2.entries = []) :
    ∃ fs', Core1Pure cid ([BitVec.ofNat 32 off] ++ feSqrPcs) fs fs' ∧
      fs'.pc = retPc ∧
      memVal8 fs' dstW % p25519 = feSqr (memVal8 fs dstW) ∧
      (∀ a : BitVec 10, (a.toNat < 972 ∨ 984 ≤ a.toNat) →
        (a.toNat < dstW ∨ dstW + 8 ≤ a.toNat) → fs'.mem a = fs.mem a) ∧
      fs'.getR .x2 = BitVec.ofNat 32 (4 * 984) ∧ fs'.getR .x10 = BitVec.ofNat 32 (4 * dstW) ∧
      fs'.f0 = fs.f0 ∧ fs'.f1 = fs.f1 ∧ fs'.f2.entries = [] ∧ fs'.f3 = fs.f3 := by
  have hJ := core1_jal_step cid k hk off imm 0xe8#32 retPc fs he hpc htgt hret
  obtain ⟨s0, hs0⟩ : ∃ x, x = ({ fs.setR .x1 retPc with pc := 0xe8#32 } : FastState) := ⟨_, rfl⟩
  replace hJ := hJ.castPost' (by rw [← hs0])
  have ⟨s1, hM, hpc1, hval, hfm, hx2, _, hx10, hf0, hf1, hf2', hf3⟩ :=
    core1_fe_sqr_spec cid s0 984 dstW retPc (by decide) (by decide) (by omega) hdHi hdLo
      (by rw [hs0])
      (by rw [hs0, getR_with_pc, getR_setR_ne _ .x1 .x2 _ (by decide), hsp])
      (by rw [hs0, getR_with_pc, getR_setR_ne _ .x1 .x10 _ (by decide), ha0])
      (by rw [hs0, getR_with_pc, getR_setR_same _ .x1 _ (by decide)]) hretAl
      (by rw [hs0, f2_with_pc, f2_setR, hf2])
  have hm0 : s0.mem = fs.mem := by rw [hs0, mem_with_pc, mem_setR]
  refine ⟨s1, hJ.trans hM, hpc1, by simp only [memVal8_eq_of_mem_eq hm0] at hval; exact hval,
    fun a h1 h2 => (hfm a h1 h2).trans (congrFun hm0 a),
    hx2.trans (by rw [hs0, getR_with_pc, getR_setR_ne _ .x1 .x2 _ (by decide), hsp]),
    hx10.trans (by rw [hs0, getR_with_pc, getR_setR_ne _ .x1 .x10 _ (by decide), ha0]),
    hf0.trans (by rw [hs0, f0_with_pc, f0_setR]),
    hf1.trans (by rw [hs0, f1_with_pc, f1_setR]),
    hf2',
    hf3.trans (by rw [hs0, f3_with_pc, f3_setR])⟩

/-! ## 7. `ext_madd` Body (`0x488..0x4e6`) & Complete `core1_ext_madd_spec` -/


end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_1Bio
