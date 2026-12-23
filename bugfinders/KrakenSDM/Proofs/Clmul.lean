module

public import KrakenSDM.Proofs.Sha
public import KrakenSDM.Proofs.SseImm
public import KrakenSDM.Proofs.Lanes

open Kraken.X64

/-!
# Carry-less multiplication

Kraken's `BitVec.clmul a b` xors the copies of `a` shifted by the set bits of `b`; the spec's
`Carryless_Multiply(x, y)` xors the copies of `y` shifted by the set bits of `x`. Both have bit `k`
equal to the parity of the pairs `i + j = k` with `b[i]` and `a[j]` set (`getLsbD_clmul`), so
`clmul` is commutative (`clmul_comm`), and the spec's function is Kraken's with its arguments
swapped (`Carryless_Multiply_eq`). The spec's `PCLMULQDQ` loop, which multiplies in each 128-bit
block the qword of `src1` that imm8 bit 0 picks by the qword of `src2` that bit 4 picks and ignores
the other bits of imm8, is then Kraken's `clmulQwords` at every vector length
(`Instr_PCLMULQDQ_aw`).
-/

@[expose] public section

namespace KrakenSDM.Spec

/-- The xor of `f i` over the list `l`. -/
def xorSum (l : List Nat) (f : Nat → Bool) : Bool := l.foldl (fun acc i => acc ^^ f i) false

theorem foldl_xor (l : List Nat) (f : Nat → Bool) (b : Bool) :
    l.foldl (fun acc i => acc ^^ f i) b = (b ^^ xorSum l f) := by
  induction l generalizing b with
  | nil => simp [xorSum]
  | cons x l ih =>
    simp only [List.foldl_cons, xorSum] at ih ⊢
    rw [ih, ih (false ^^ f x)]
    simp

theorem xorSum_nil (f : Nat → Bool) : xorSum [] f = false := rfl

theorem xorSum_cons (x : Nat) (l : List Nat) (f : Nat → Bool) : xorSum (x :: l) f = (f x ^^ xorSum l f) := by
  simp only [xorSum, List.foldl_cons]
  rw [foldl_xor]; simp; rfl

theorem xorSum_append_single (l : List Nat) (x : Nat) (f : Nat → Bool) :
    xorSum (l ++ [x]) f = (xorSum l f ^^ f x) := by
  simp [xorSum, List.foldl_append]

theorem xorSum_false (l : List Nat) : xorSum l (fun _ => false) = false := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [xorSum_cons, ih]; rfl

theorem xorSum_congr (l : List Nat) (f g : Nat → Bool) (h : ∀ i ∈ l, f i = g i) : xorSum l f = xorSum l g := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [xorSum_cons, xorSum_cons, h x (by simp), ih (fun i hi => h i (by simp [hi]))]

theorem xorSum_xor (l : List Nat) (f g : Nat → Bool) :
    xorSum l (fun i => f i ^^ g i) = (xorSum l f ^^ xorSum l g) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [xorSum_cons, xorSum_cons, xorSum_cons, ih]
    cases f x <;> cases g x <;> cases xorSum l f <;> cases xorSum l g <;> rfl

theorem xorSum_swap (l₁ l₂ : List Nat) (g : Nat → Nat → Bool) :
    xorSum l₁ (fun i => xorSum l₂ (fun j => g i j)) = xorSum l₂ (fun j => xorSum l₁ (fun i => g i j)) := by
  induction l₁ with
  | nil => simp only [xorSum_nil]; exact (xorSum_false l₂).symm
  | cons x l ih =>
    rw [xorSum_cons, ih]
    simp only [xorSum_cons]
    exact (xorSum_xor l₂ (fun j => g x j) (fun j => xorSum l fun i => g i j)).symm

/-- Over `0, ..., w - 1`, the one `j` with `i + j = k`, if any. -/
theorem xorSum_point (p : Nat → Bool) (i k : Nat) : ∀ w : Nat,
    xorSum (List.range w) (fun j => p j && decide (i + j = k)) = (decide (i ≤ k) && decide (k - i < w) && p (k - i))
  | 0 => by simp [xorSum]
  | w + 1 => by
    rw [List.range_succ, xorSum_append_single, xorSum_point p i k w]
    by_cases h : i + w = k
    · subst h
      simp [show i + w - i = w by omega]
    · by_cases hik : i ≤ k
      · have : (k - i < w + 1) ↔ (k - i < w) := by omega
        simp [h, hik, this]
      · simp [h, hik]

/-- The parity of the pairs `i + j = k`, `i, j < w`, with `b[i]` and `a[j]` set. -/
def clmulBit {w : Nat} (a b : BitVec w) (k : Nat) : Bool :=
  xorSum (List.range w) fun i => xorSum (List.range w) fun j => b.getLsbD i && a.getLsbD j && decide (i + j = k)

theorem getLsbD_clmul_fold {w : Nat} (a b : BitVec w) (k : Nat) : ∀ (l : List Nat) (acc : BitVec (2 * w)),
    (l.foldl (fun acc i => if b.getLsbD i then acc ^^^ (a.setWidth (2 * w) <<< i) else acc) acc).getLsbD k =
      (acc.getLsbD k ^^ xorSum l fun i => b.getLsbD i && (a.setWidth (2 * w) <<< i).getLsbD k)
  | [], acc => by simp [xorSum]
  | x :: l, acc => by
    rw [List.foldl_cons, getLsbD_clmul_fold a b k l, xorSum_cons]
    cases b.getLsbD x <;> simp

theorem getLsbD_clmul {w : Nat} (a b : BitVec w) (k : Nat) (hk : k < 2 * w) :
    (BitVec.clmul a b).getLsbD k = clmulBit a b k := by
  unfold BitVec.clmul clmulBit
  rw [getLsbD_clmul_fold]
  simp only [BitVec.getLsbD_zero, Bool.false_xor]
  apply xorSum_congr
  intro i _
  have hp := xorSum_point (fun j => b.getLsbD i && a.getLsbD j) i k w
  simp only [Bool.and_assoc] at hp ⊢
  rw [hp]
  simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, hk, decide_true, Bool.true_and]
  by_cases hik : i ≤ k
  · by_cases hw : k - i < w
    · simp [hik, hw, show ¬ k < i by omega, show k - i < 2 * w by omega]
    · simp [hik, hw, BitVec.getLsbD_of_ge a (k - i) (by omega)]
  · simp [hik, show k < i by omega]

theorem clmulBit_comm {w : Nat} (a b : BitVec w) (k : Nat) : clmulBit a b k = clmulBit b a k := by
  unfold clmulBit
  rw [xorSum_swap]
  apply xorSum_congr; intro j _
  apply xorSum_congr; intro i _
  rw [Nat.add_comm i j]
  cases b.getLsbD i <;> cases a.getLsbD j <;> rfl

theorem clmul_comm {w : Nat} (a b : BitVec w) : BitVec.clmul a b = BitVec.clmul b a := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  rw [getLsbD_clmul a b k hk, getLsbD_clmul b a k hk, clmulBit_comm]


theorem forIn_yield_Id {β : Type} (B : Int → β → Id (ForInStep β)) (F : Nat → β → β) :
    ∀ (l : List Nat) (b : β), (∀ i ∈ l, ∀ s, B ((0 : Int) + (i : Int)) s = pure (.yield (F i s))) →
      forIn (m := Id) (l.map (fun i : Nat => (0 : Int) + (i : Int))) b B = pure (l.foldl (fun s i => F i s) b)
  | [], b, _ => rfl
  | i :: l, b, h => by
    rw [List.map_cons, List.forIn_cons, List.foldl_cons, h i (by simp),
      ← forIn_yield_Id B F l (F i b) (fun j hj => h j (by simp [hj]))]
    rfl

/-- The spec's `Carryless_Multiply(x, y)` on two `w`-bit values is Kraken's `clmul y x`. -/
theorem Carryless_Multiply_eq {w : Nat} (x y : BitVec w) :
    Carryless_Multiply ⟨w, x⟩ ⟨w, y⟩ = ⟨2 * w, BitVec.clmul y x⟩ := by
  have hw : ((w : Int) + (w : Int)).toNat = 2 * w := by omega
  have hr : Isa.intRange 0 ((w : Int) - 1) = (List.range w).map (fun i : Nat => (0 : Int) + (i : Int)) := by
    simp only [Isa.intRange]; congr 2; omega
  have hz : Isa.Zero ((w : Int) + (w : Int)) = ⟨2 * w, 0#(2 * w)⟩ := by
    simp only [Isa.Zero]; rw [hw]; rfl
  have ht : ∀ i : Nat, Isa.Shift_Left_Logical (Isa.Zero_Extend ⟨w, y⟩ ((w : Int) + (w : Int))) ((0 : Int) + (i : Int)) =
      ⟨2 * w, y.setWidth (2 * w) <<< i⟩ := by
    intro i
    simp only [Isa.Shift_Left_Logical, Isa.Zero_Extend, checked_eq]
    rw [show ((0 : Int) + (i : Int)).toNat = i by omega]
    have key : ∀ n, n = 2 * w → (⟨n, y.setWidth n <<< i⟩ : Bits) = ⟨2 * w, y.setWidth (2 * w) <<< i⟩ := by
      rintro n rfl; rfl
    exact key _ hw
  have hc : ∀ i : Nat, IsaEq.eq (Sliceable.slice (⟨w, x⟩ : Bits) ((0 : Int) + (i : Int)) 1) (Isa.bv 1 1) = x.getLsbD i := by
    intro i
    simp only [Sliceable.slice_mk, IsaEq.eq_bits, Isa.bv, Int.toNat_one]
    rw [show ((0 : Int) + (i : Int)).toNat = i by omega]
    simp only [Bits.mk_inj]
    cases h : x.getLsbD i
    · simp only [decide_eq_false_iff_not]; intro he
      have := congrArg (·.getLsbD 0) he; simp [h] at this
    · simp only [decide_eq_true_eq]
      apply BitVec.eq_of_getLsbD_eq; intro j hj
      have : j = 0 := by omega
      subst this; simp [h]
  let F : Nat → Bits → Bits := fun i s => if x.getLsbD i then Logic.xor s ⟨2 * w, y.setWidth (2 * w) <<< i⟩ else s
  have hgen : ∀ (l : List Nat) (acc : BitVec (2 * w)), l.foldl (fun s i => F i s) ⟨2 * w, acc⟩ =
      ⟨2 * w, l.foldl (fun acc i => if x.getLsbD i then acc ^^^ (y.setWidth (2 * w) <<< i) else acc) acc⟩ := by
    intro l
    induction l with
    | nil => intro acc; rfl
    | cons i l ih =>
      intro acc
      simp only [List.foldl_cons, F]
      cases x.getLsbD i
      · exact ih acc
      · simp only [ite_true, Bits.xor_mk]; exact ih _
  unfold Carryless_Multiply
  simp only [Id.run, hr]
  rw [forIn_yield_Id _ F _ _ (fun i _ s => by simp only [F, hc, ht]; split <;> rfl)]
  rw [hz]
  exact hgen _ _


/-- Qword `j` of a slice of `x`. -/
theorem slice_qword {n : Nat} (x : BitVec n) (j : Nat) :
    Sliceable.slice (⟨n, x⟩ : Bits) ((j : Int) * 64) 64 = ⟨64, x.lane 64 j⟩ := by
  show (⟨64, (x >>> ((j : Int) * 64).toNat).setWidth 64⟩ : Bits) = _
  rw [show ((j : Int) * 64).toNat = 64 * j by omega]
  congr 1
  apply BitVec.eq_of_getLsbD_eq; intro t ht
  simp [BitVec.lane, ht]

theorem imm_bit (imm : BitVec 8) (k : Nat) :
    Isa.Unsigned (Sliceable.slice (⟨8, imm⟩ : Bits) (k : Int) 1) = ((if imm.getLsbD k then 1 else 0 : Nat) : Int) := by
  show (((imm >>> (k : Int).toNat).setWidth 1).toNat : Int) = _
  rw [Int.toNat_natCast]
  cases h : imm.getLsbD k
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have : ((imm >>> k).setWidth 1) = 0#1 := by
      apply BitVec.eq_of_getLsbD_eq; intro j hj
      have : j = 0 := by omega
      subst this; simp [h]
    rw [this]; rfl
  · simp only [↓reduceIte]
    have : ((imm >>> k).setWidth 1) = 1#1 := by
      apply BitVec.eq_of_getLsbD_eq; intro j hj
      have : j = 0 := by omega
      subst this; simp [h]
    rw [this]; rfl

/-- The 128-bit block `blk` of the result: the product of the qwords the immediate picks. -/
def clmulBlock {n : Nat} (x y : BitVec n) (imm : BitVec 8) (blk : Nat) : BitVec 128 :=
  BitVec.clmul (x.lane 64 (2 * blk + if imm.getLsbD 0 then 1 else 0)) (y.lane 64 (2 * blk + if imm.getLsbD 4 then 1 else 0))

theorem Instr_PCLMULQDQ_run (σ : St) (k : Nat) (x y : BitVec (k * 128)) (imm : BitVec 8) :
    (Instr_PCLMULQDQ 64 ((k * 128 : Nat) : Int) ⟨k * 128, x⟩ ⟨k * 128, y⟩ ⟨8, imm⟩).run σ =
      .ok (⟨k * 128, BitVec.ofLaneFn (k * 128) 128 (clmulBlock x y imm)⟩, σ) := by
  have hd : Isa.div ((k * 128 : Nat) : Int) ((2 : Int) * 64) = .ok (k : Int) := by
    simp only [Isa.div]; rw [ite_eq_left (by omega)]; congr 1; omega
  have hr : Isa.intRange 0 ((k : Int) - 1) = (List.range k).map (fun i : Nat => (0 : Int) + (i : Int)) := by
    simp only [Isa.intRange]; congr 2; omega
  have hz : Isa.Zero ((k * 128 : Nat) : Int) = ⟨k * 128, 0#(k * 128)⟩ := by
    simp only [Isa.Zero, Int.toNat_natCast]; rfl
  simp only [Instr_PCLMULQDQ, run_bind, hd, run_lift_ok, Outcome.bind, hr, hz]
  rw [forIn_pure_yield_M]
  simp only [run_pure, Outcome.bind]
  obtain ⟨v, hv, hb⟩ := getLsbD_sliceFold (k * 128) 128 (by decide) ((2 : Int) * 64) rfl
    (fun I => Carryless_Multiply
      (Sliceable.slice (⟨k * 128, x⟩ : Bits) ((2 * I + Isa.Unsigned (Sliceable.slice (⟨8, imm⟩ : Bits) 0 1)) * 64) 64)
      (Sliceable.slice (⟨k * 128, y⟩ : Bits) ((2 * I + Isa.Unsigned (Sliceable.slice (⟨8, imm⟩ : Bits) 4 1)) * 64) 64)) k
  erw [hv]
  congr 3
  apply BitVec.eq_of_getLsbD_eq
  intro b hbk
  rw [hb, getLsbD_ofLaneFn _ _ (by decide)]
  simp only [hbk, show b < 128 * k by omega, show b < 128 * (k * 128 / 128) by omega, decide_true, Bool.true_and]
  have h0 := imm_bit imm 0
  have h4 := imm_bit imm 4
  rw [show ((0 : Nat) : Int) = 0 from rfl] at h0
  rw [show ((4 : Nat) : Int) = 4 from rfl] at h4
  rw [h0, h4]
  have hc : ∀ q c : Nat, (2 * (q : Int) + (c : Int)) * 64 = ((2 * q + c : Nat) : Int) * 64 := by
    intro q c; push_cast; omega
  rw [hc, hc, slice_qword, slice_qword, Carryless_Multiply_eq, clmul_comm]
  rfl

theorem lane128_lane64 {n : Nat} (a : BitVec n) (blk j : Nat) (hj : j < 2) :
    (a.lane 128 blk).extractLsb' (64 * j) 64 = a.lane 64 (2 * blk + j) := by
  apply BitVec.eq_of_getLsbD_eq; intro t ht
  simp only [BitVec.lane, BitVec.getLsbD_extractLsb', ht, decide_true, Bool.true_and,
    show 64 * j + t < 128 by omega]
  congr 1; omega

/-- Kraken's `clmulQwords` block by block. -/
theorem clmulQwords_eq (aw : AvxWidth) (a b : BitVec aw.bits) (imm : BitVec 8) :
    a.clmulQwords b imm = BitVec.ofLaneFn aw.bits 128 (clmulBlock a b imm) := by
  unfold BitVec.clmulQwords
  apply ofLanes_eq_ofLaneFn
  intro i
  simp only [clmulBlock, BitVec.toBitVec64x2]
  have e0 := lane128_lane64 a i 0 (by decide)
  have e1 := lane128_lane64 a i 1 (by decide)
  have f0 := lane128_lane64 b i 0 (by decide)
  have f1 := lane128_lane64 b i 1 (by decide)
  cases imm.getLsbD 0 <;> cases imm.getLsbD 4 <;> simp only [↓reduceIte, Bool.false_eq_true] <;>
    first
    | (rw [← e0, ← f0]; rfl) | (rw [← e0, ← f1]; rfl) | (rw [← e1, ← f0]; rfl) | (rw [← e1, ← f1]; rfl)

/-- The spec's `PCLMULQDQ` loop at vector length `aw` is Kraken's `clmulQwords`. -/
theorem Instr_PCLMULQDQ_aw (aw : AvxWidth) (σ : St) (x y : BitVec aw.bits) (imm : BitVec 8) :
    (Instr_PCLMULQDQ 64 (aw.bits : Int) ⟨aw.bits, x⟩ ⟨aw.bits, y⟩ ⟨8, imm⟩).run σ =
      .ok (⟨aw.bits, x.clmulQwords y imm⟩, σ) := by
  rw [clmulQwords_eq]
  cases aw
  · exact Instr_PCLMULQDQ_run σ 1 x y imm
  · exact Instr_PCLMULQDQ_run σ 2 x y imm
  · exact Instr_PCLMULQDQ_run σ 4 x y imm

end KrakenSDM.Spec
