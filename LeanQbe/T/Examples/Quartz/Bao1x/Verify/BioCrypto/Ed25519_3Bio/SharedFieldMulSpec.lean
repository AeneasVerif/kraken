/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio.Common
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.FeMulWin4Math

/-!
# Shared `fe_mul` / `fe_sqr` / `fe_mul_a_fifo` Pure Specs & Memory Helpers
  (`Ed25519_3Bio.SharedFieldMulSpec`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
  (readWords readWords_length readWords_append readWords_getElem
   imemAgreeOutside imemAgreeOutside_writeWord readWords_eq_of_agreeOutside)
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency (limbs32Val)
open LeanQbe.T.Examples.Crypto.Ed25519 (p25519)

@[expose] public section

/-! ## 1. Parametric Entry Addresses, Pure Spec `feMulWords`, & General Memory Helpers -/

/-- Exact byte entry address of `fe_mul` on active core `c : Fin 3`. -/
def mulBase (c : Fin 3) : Nat :=
  match c.val with
  | 0 => 0x012c
  | 1 => 0x00e4
  | _ => 0x0068

/-- Exact byte entry address of `fe_sqr` on active core `c : Fin 3`. -/
def sqrBase (c : Fin 3) : Nat := mulBase c - 2

/-- Exact byte entry address of `fe_mul_a_fifo` on active core `c : Fin 3`. -/
def mulFifoBase (c : Fin 3) : Nat := mulBase c + 0x31e

/-- Input FIFO bank (`x18 = 2` on Cores 0 & 2, `x19 = 3` on Core 1) for `fe_mul_a_fifo`. -/
def mulFifoId (c : Fin 3) : FifoId :=
  match c.val with
  | 1 => ⟨3, by decide⟩
  | _ => ⟨2, by decide⟩

/-- Exact 8-word output of `fe_mul` / `fe_sqr` / `fe_mul_a_fifo` on 8-word operands `a, b`. -/
noncomputable def feMulWords (a b : List (BitVec 32)) : List (BitVec 32) :=
  (feMulWin4 (a.map BitVec.toNat) (b.map BitVec.toNat)).map (BitVec.ofNat 32)

theorem limbs32Val_eq_evalLimbs32 (ws : List (BitVec 32)) :
    limbs32Val ws = evalLimbs32 (ws.map BitVec.toNat) := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp [limbs32Val, evalLimbs32, ih]

theorem limbs32Bounded_map_toNat (ws : List (BitVec 32)) :
    Limbs32Bounded (ws.map BitVec.toNat) := by
  intro x hx
  obtain ⟨w, _, rfl⟩ := List.mem_map.mp hx
  exact w.isLt

theorem feMulWords_spec (a b : List (BitVec 32)) (ha : a.length = 8) (hb : b.length = 8) :
    let out := feMulWords a b
    out.length = 8 ∧
    (out.getD 7 0#32).toNat ≤ 2 ^ 31 + 38 ∧
    limbs32Val out < 2 ^ 255 + 39 * 2 ^ 224 ∧
    limbs32Val out % p25519 = (limbs32Val a * limbs32Val b) % p25519 := by
  have h := feMulWin4_correct (a.map BitVec.toNat) (b.map BitVec.toNat)
    (by simp [ha]) (by simp [hb]) (limbs32Bounded_map_toNat a) (limbs32Bounded_map_toNat b)
  dsimp only [feMulWords]
  have hmap : ∀ xs : List Nat, Limbs32Bounded xs →
      (xs.map (BitVec.ofNat 32)).map BitVec.toNat = xs := fun xs hbnd => by
    induction xs with
    | nil => rfl
    | cons x rest ih =>
      have hx := hbnd x (.head _)
      simp [Nat.mod_eq_of_lt hx, ih fun y hy => hbnd y (.tail _ hy)]
  have hm := hmap _ h.2.1
  have hlen7 : 7 < (feMulWin4 (a.map BitVec.toNat) (b.map BitVec.toNat)).length := by
    have := h.1; omega
  have hget7 : ((feMulWin4 (a.map BitVec.toNat) (b.map BitVec.toNat)).map
      (BitVec.ofNat 32)).getD 7 0#32 =
      BitVec.ofNat 32 ((feMulWin4 (a.map BitVec.toNat) (b.map BitVec.toNat)).getD 7 0) := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem hlen7, Option.map_some, Option.getD_some]
  refine ⟨by simp [h.1], ?_, ?_, ?_⟩
  · rw [hget7, BitVec.toNat_ofNat]
    have h7 := h.2.2.1
    rw [Nat.mod_eq_of_lt (by omega)]
    exact h7
  · rw [limbs32Val_eq_evalLimbs32, hm]
    exact h.2.2.2.1
  · rw [limbs32Val_eq_evalLimbs32, limbs32Val_eq_evalLimbs32, limbs32Val_eq_evalLimbs32, hm]
    exact h.2.2.2.2

/-- Write `ws` consecutively into `im` starting at word-aligned byte address `base`. -/
def writeWords (im : Imem) (base : BitVec 32) : List (BitVec 32) → Imem
  | [] => im
  | w :: ws => writeWords (im.writeWord (base.extractLsb' 2 10) w) (base + 4#32) ws

theorem imemAgreeOutside_refl (im : Imem) (lo hi : Nat) : imemAgreeOutside im im lo hi :=
  fun _ _ => rfl

theorem imemAgreeOutside_trans {im0 im1 im2 : Imem} {lo hi : Nat}
    (h1 : imemAgreeOutside im0 im1 lo hi) (h2 : imemAgreeOutside im1 im2 lo hi) :
    imemAgreeOutside im0 im2 lo hi :=
  fun idx h => (h2 idx h).trans (h1 idx h)

theorem imemAgreeOutside_weaken {im0 im1 : Imem} {lo lo' hi hi' : Nat}
    (h : imemAgreeOutside im0 im1 lo hi) (hlo : lo' ≤ lo) (hhi : hi ≤ hi') :
    imemAgreeOutside im0 im1 lo' hi' :=
  fun idx hlt => h idx (hlt.elim (fun h1 => .inl (by omega)) (fun h2 => .inr (by omega)))

theorem imemAgreeOutside_writeWords {im : Imem} {base : BitVec 32} {ws : List (BitVec 32)}
    {lo hi : Nat} (halign : base.toNat % 4 = 0)
    (hlo : 4 * lo ≤ base.toNat) (hhi : base.toNat + 4 * ws.length ≤ 4 * hi)
    (hlt : base.toNat + 4 * ws.length ≤ 0x1000) :
    imemAgreeOutside im (writeWords im base ws) lo hi := by
  induction ws generalizing im base with
  | nil => exact imemAgreeOutside_refl im lo hi
  | cons w rest ih =>
    simp only [writeWords, List.length_cons] at hhi hlt ⊢
    have hidx : (base.extractLsb' 2 10).toNat = base.toNat / 4 := by
      simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
      omega
    have h1 := imemAgreeOutside_writeWord (im := im) (lo := lo) (hi := hi)
      (by omega : lo ≤ (base.extractLsb' 2 10).toNat)
      (by omega : (base.extractLsb' 2 10).toNat < hi) w
    have hbase4 : (base + 4#32).toNat = base.toNat + 4 := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    have h2 := ih (im := im.writeWord (base.extractLsb' 2 10) w) (base := base + 4#32)
      (by omega) (by omega) (by omega) (by omega)
    exact imemAgreeOutside_trans h1 h2

theorem readWords_writeWords_same (im : Imem) (base : BitVec 32) (ws : List (BitVec 32))
    (halign : base.toNat % 4 = 0) (hlt : base.toNat + 4 * ws.length ≤ 0x1000) :
    readWords (writeWords im base ws) base ws.length = ws := by
  induction ws generalizing im base with
  | nil => rfl
  | cons w rest ih =>
    simp only [writeWords, readWords, List.length_cons] at hlt ⊢
    have hbase4 : (base + 4#32).toNat = base.toNat + 4 := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    have hidx : (base.extractLsb' 2 10).toNat = base.toNat / 4 := by
      simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
      omega
    have hag := imemAgreeOutside_writeWords (im := im.writeWord (base.extractLsb' 2 10) w)
      (base := base + 4#32) (ws := rest) (lo := base.toNat / 4 + 1) (hi := 1024)
      (by omega) (by omega) (by omega) (by omega)
    have hhead : (writeWords (im.writeWord (base.extractLsb' 2 10) w) (base + 4#32) rest).readWord
        (base.extractLsb' 2 10) = w := by
      rw [hag _ (.inl (by omega)), WordMem.readWord_writeWord_same]
    rw [hhead, ih _ _ (by omega) (by omega)]

/-- Exact `BitVec 32` word range predicate: `[base, base + 4*n)` is word-aligned in local RAM. -/
def isLocalWordRange (base : BitVec 32) (n : Nat) : Prop :=
  base.toNat % 4 = 0 ∧ base.toNat + 4 * n ≤ 0x1000

/-- Exact stack range predicate for core `c`: `[base, base + 4*n)` lies in stack RAM. -/
def isCoreStackRange (c : Fin 3) (base : BitVec 32) (n : Nat) : Prop :=
  coreStackBase c ≤ base.toNat ∧ base.toNat % 4 = 0 ∧ base.toNat + 4 * n ≤ 0x1000

/-- Two byte ranges `[a, a+la)` and `[b, b+lb)` are disjoint. -/
def rangesDisjoint (a : BitVec 32) (la : Nat) (b : BitVec 32) (lb : Nat) : Prop :=
  a.toNat + la ≤ b.toNat ∨ b.toNat + lb ≤ a.toNat

end


@[expose] public section

theorem writeWords_append (im : Imem) (base : BitVec 32) (xs ys : List (BitVec 32)) :
    writeWords im base (xs ++ ys) =
      writeWords (writeWords im base xs) (base + BitVec.ofNat 32 (4 * xs.length)) ys := by
  induction xs generalizing im base with
  | nil => simp [writeWords]
  | cons x xs ih =>
    simp only [List.cons_append, writeWords, List.length_cons, ih]
    congr 1
    rw [BitVec.add_assoc]
    congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega

theorem readWords_split4 (im : Imem) (base : BitVec 32) :
    readWords im base 8 = readWords im base 4 ++ readWords im (base + 16#32) 4 := by
  simp only [readWords, List.cons_append, List.nil_append, BitVec.add_assoc]
  rfl

theorem readWords_writeWords_disj (im : Imem) (pPtr bPtr : BitVec 32) (ws : List (BitVec 32))
    (n : Nat) (hp : pPtr.toNat % 4 = 0 ∧ pPtr.toNat + 4 * ws.length ≤ 0x1000)
    (hb : bPtr.toNat % 4 = 0 ∧ bPtr.toNat + 4 * n ≤ 0x1000)
    (hdisj : rangesDisjoint bPtr (4 * n) pPtr (4 * ws.length)) :
    readWords (writeWords im pPtr ws) bPtr n = readWords im bPtr n := by
  have h1 := imemAgreeOutside_writeWords (im := im) (base := pPtr) (ws := ws)
    (lo := pPtr.toNat / 4) (hi := pPtr.toNat / 4 + ws.length)
    hp.1 (by omega) (by omega) hp.2
  apply readWords_eq_of_agreeOutside (lo := pPtr.toNat / 4) (hi := pPtr.toNat / 4 + ws.length) h1
  · exact hb.2
  · exact hb.1
  · rcases hdisj with hd | hd
    · left; omega
    · right; omega

/-- Pure PC-offset trace helper: maps relative offsets from `b` to `.pure` IO events. -/
noncomputable def pureOffsTrace (b : Nat) (offs : List Nat) : List (BitVec 32 × BioIoOp) :=
  offs.map fun o => (BitVec.ofNat 32 (b + o), .pure)

noncomputable def mulPrologueOffs : List Nat :=
  [0x000, 0x002, 0x004, 0x006, 0x008, 0x00a, 0x00c, 0x00e,
   0x010, 0x012, 0x014, 0x016, 0x018, 0x01a]

noncomputable def mulLoadMemOffs : List Nat := [0x020, 0x022, 0x024, 0x028]

noncomputable def mulPeelAOffs : List Nat :=
  [0x02c, 0x030, 0x034, 0x038, 0x03a, 0x03c, 0x040, 0x042]

noncomputable def mulPeelBOffs : List Nat :=
  [0x044, 0x048, 0x04c, 0x04e, 0x050, 0x054, 0x058, 0x05c,
   0x05e, 0x060, 0x064, 0x068, 0x06c, 0x06e, 0x070, 0x074]

noncomputable def p2StepOff (j : Fin 4) : Nat := 0x078 + 0x68 * j.val

noncomputable def wmacPpOffs (o : Nat) : List Nat :=
  [o, o + 4, o + 8, o + 10, o + 12, o + 16, o + 20, o + 22]

noncomputable def p2HeadOffs (o : Nat) : List Nat :=
  [o, o + 4, o + 8, o + 12, o + 14, o + 16, o + 20, o + 22, o + 24, o + 28, o + 30]

noncomputable def p2StepTrace (b : Nat) (j : Fin 4) : List (BitVec 32 × BioIoOp) :=
  let o := p2StepOff j
  pureOffsTrace b (p2HeadOffs o) ++
  pureOffsTrace b (wmacPpOffs (o + 32)) ++
  pureOffsTrace b (wmacPpOffs (o + 56)) ++
  pureOffsTrace b (wmacPpOffs (o + 80))

noncomputable def mulLoopIncOffs : List Nat := [0x218, 0x21a, 0x21c]
noncomputable def mulPassChkOffs : List Nat := [0x224, 0x228]
noncomputable def mulPass1SaveOffs : List Nat := [0x22c, 0x22e, 0x230, 0x232, 0x234]
noncomputable def mulPass1RstOffs : List Nat := [0x23a, 0x23c]

noncomputable def mulRedTopOffs : List Nat :=
  [0x240, 0x242, 0x244, 0x248, 0x24c, 0x250, 0x252, 0x254, 0x258, 0x25c,
   0x25e, 0x260, 0x264, 0x268, 0x26a, 0x26c, 0x270, 0x274, 0x276]

noncomputable def mulRedLoAOffs : List Nat :=
  [0x278, 0x27a, 0x27c, 0x280, 0x284, 0x286, 0x288, 0x28c, 0x290, 0x292, 0x294]

noncomputable def mulRedLoBOffs : List Nat :=
  [0x296, 0x298, 0x29c, 0x2a0, 0x2a2, 0x2a4, 0x2a8, 0x2aa, 0x2ac, 0x2b0, 0x2b2, 0x2b4, 0x2b6, 0x2b8]

noncomputable def redRegOffs (o : Nat) : List Nat :=
  [o, o + 2, o + 6, o + 10, o + 12, o + 14, o + 18, o + 22, o + 24, o + 26]

noncomputable def mulRedEpiOffs : List Nat := [0x316, 0x318, 0x31a]

noncomputable def mulHalf1Trace (b : Nat) : List (BitVec 32 × BioIoOp) :=
  pureOffsTrace b mulPeelAOffs ++ pureOffsTrace b mulPeelBOffs ++
    [(BitVec.ofNat 32 (b + 0x076), .pure)] ++
  p2StepTrace b 1 ++ p2StepTrace b 2 ++ p2StepTrace b 3 ++
  pureOffsTrace b mulLoopIncOffs ++ [(BitVec.ofNat 32 (b + 0x220), .pure)]

noncomputable def mulHalf2Trace (b : Nat) : List (BitVec 32 × BioIoOp) :=
  p2StepTrace b 0 ++ p2StepTrace b 1 ++ p2StepTrace b 2 ++ p2StepTrace b 3 ++
  pureOffsTrace b mulLoopIncOffs ++ [(BitVec.ofNat 32 (b + 0x220), .pure)]

noncomputable def mulPassBodyTrace (b : Nat) : List (BitVec 32 × BioIoOp) :=
  mulHalf1Trace b ++ mulHalf2Trace b

noncomputable def mulRedTrace (b : Nat) : List (BitVec 32 × BioIoOp) :=
  pureOffsTrace b mulRedTopOffs ++
  pureOffsTrace b mulRedLoAOffs ++ pureOffsTrace b mulRedLoBOffs ++
    [(BitVec.ofNat 32 (b + 0x2bc), .pure)] ++
  pureOffsTrace b mulRedLoAOffs ++ pureOffsTrace b mulRedLoBOffs ++
    [(BitVec.ofNat 32 (b + 0x2bc), .pure)] ++
  [(BitVec.ofNat 32 (b + 0x2c0), .pure)] ++
  pureOffsTrace b (redRegOffs 0x2c2) ++
  pureOffsTrace b (redRegOffs 0x2de) ++
  pureOffsTrace b (redRegOffs 0x2fa) ++
  pureOffsTrace b mulRedEpiOffs ++ [(BitVec.ofNat 32 (b + 0x31c), .pure)]

noncomputable def mulFifoLoadTrace (b : Nat) (fid : FifoId) (w0 w1 w2 w3 : BitVec 32) :
    List (BitVec 32 × BioIoOp) :=
  [(BitVec.ofNat 32 (b + 0x322), .fifoPop fid w0),
   (BitVec.ofNat 32 (b + 0x324), .fifoPop fid w1),
   (BitVec.ofNat 32 (b + 0x326), .fifoPop fid w2),
   (BitVec.ofNat 32 (b + 0x328), .fifoPop fid w3),
   (BitVec.ofNat 32 (b + 0x32a), .pure)]

/-- Exact pure IO trace of `fe_mul` (memory `a`, memory `b`) on active core `c`. -/
noncomputable def feMulMemTrace (c : Fin 3) : List (BitVec 32 × BioIoOp) :=
  let b := mulBase c
  pureOffsTrace b mulPrologueOffs ++
  [(BitVec.ofNat 32 (b + 0x01c), .pure)] ++
  pureOffsTrace b mulLoadMemOffs ++
  mulPassBodyTrace b ++
  pureOffsTrace b mulPassChkOffs ++ [(BitVec.ofNat 32 (b + 0x22a), .pure)] ++
  pureOffsTrace b mulPass1SaveOffs ++ [(BitVec.ofNat 32 (b + 0x236), .pure)] ++
  [(BitVec.ofNat 32 (b + 0x238), .pure)] ++
  pureOffsTrace b mulPass1RstOffs ++ [(BitVec.ofNat 32 (b + 0x23e), .pure)] ++
  [(BitVec.ofNat 32 (b + 0x01c), .pure)] ++
  pureOffsTrace b mulLoadMemOffs ++
  mulPassBodyTrace b ++
  pureOffsTrace b mulPassChkOffs ++ [(BitVec.ofNat 32 (b + 0x22a), .pure)] ++
  mulRedTrace b

/-- Exact pure IO trace of `fe_sqr` (memory `a`) on active core `c`. -/
noncomputable def feSqrTrace (c : Fin 3) : List (BitVec 32 × BioIoOp) :=
  (BitVec.ofNat 32 (sqrBase c), .pure) :: feMulMemTrace c

/-- Exact IO trace of `fe_mul_a_fifo` (8 pops of `a[0..7]` from `mulFifoId c`) on core `c`. -/
noncomputable def feMulFifoTrace (c : Fin 3) (a : List (BitVec 32)) :
    List (BitVec 32 × BioIoOp) :=
  let b := mulBase c
  let fid := mulFifoId c
  [(BitVec.ofNat 32 (mulFifoBase c), .pure), (BitVec.ofNat 32 (b + 0x320), .pure)] ++
  pureOffsTrace b mulPrologueOffs ++
  [(BitVec.ofNat 32 (b + 0x01c), .pure)] ++
  mulFifoLoadTrace b fid (a.getD 0 0#32) (a.getD 1 0#32) (a.getD 2 0#32) (a.getD 3 0#32) ++
  mulPassBodyTrace b ++
  pureOffsTrace b mulPassChkOffs ++ [(BitVec.ofNat 32 (b + 0x22a), .pure)] ++
  pureOffsTrace b mulPass1SaveOffs ++ [(BitVec.ofNat 32 (b + 0x236), .pure)] ++
  pureOffsTrace b mulPass1RstOffs ++ [(BitVec.ofNat 32 (b + 0x23e), .pure)] ++
  [(BitVec.ofNat 32 (b + 0x01c), .pure)] ++
  mulFifoLoadTrace b fid (a.getD 4 0#32) (a.getD 5 0#32) (a.getD 6 0#32) (a.getD 7 0#32) ++
  mulPassBodyTrace b ++
  pureOffsTrace b mulPassChkOffs ++ [(BitVec.ofNat 32 (b + 0x22a), .pure)] ++
  mulRedTrace b

theorem feMulFifoTrace_pcs_indep (c : Fin 3) (a₁ a₂ : List (BitVec 32)) :
    (feMulFifoTrace c a₁).map Prod.fst = (feMulFifoTrace c a₂).map Prod.fst := by
  simp [feMulFifoTrace, mulFifoLoadTrace]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio
