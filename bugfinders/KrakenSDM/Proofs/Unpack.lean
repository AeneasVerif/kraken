module

public import KrakenSDM.Proofs.Vpshufb

open Kraken.X64

/-!
# The spec's unpack loops

The spec's `UNPCKL`/`UNPCKH` lane loops (`Instr_UNPCKL_lanes`, `Instr_UNPCKH_lanes`) at elements of
`c` bits (8, 16, 32 or 64) and any multiple of 128 bits are `BitVec.unpackN c false`/`true`, Kraken's
`BitVec.unpack` at any width (`unpack_eq_N`) (`Instr_UNPCKL_run_k`, `Instr_UNPCKH_run_k`): in each
16-byte block, the elements of the low (or high) half of `x` and `y` interleaved, those of `x` in
the even lanes. With `k0` the masked loops of the EVEX forms are the same (`Instr_UNPCKL_m_run_k`, `Instr_UNPCKH_m_run_k`). The `_aw` forms state
them at a Kraken `Width` and `AvxWidth`.
-/

@[expose] public section

namespace KrakenSDM.Spec

theorem forIn_range_yield_M {β : Type} (F : Nat → β → β) : ∀ (l : List Nat) (b : β),
    forIn (m := M) l b (fun a s => pure (ForInStep.yield (F a s))) = pure (l.foldl (fun s i => F i s) b)
  | [], b => rfl
  | i :: l, b => by
    rw [List.forIn_cons, List.foldl_cons, ← forIn_range_yield_M F l (F i b)]
    rfl

theorem forIn_map_M {β : Type} (g : Nat → Int) (f : Int → β → M (ForInStep β)) : ∀ (l : List Nat) (b : β),
    forIn (m := M) (l.map g) b f = forIn (m := M) l b (fun a s => f (g a) s)
  | [], b => rfl
  | i :: l, b => by
    rw [List.map_cons, List.forIn_cons, List.forIn_cons]
    congr 1; funext r; cases r
    · rfl
    · exact forIn_map_M g f l _

theorem lift_ok_bind_M {α β : Type} (a : α) (f : α → M β) : ((liftM (Outcome.ok a) : M α) >>= f) = f a := rfl

theorem div_nat_two (a : Nat) : Isa.div ((0 : Int) + (a : Int)) 2 = .ok ((a / 2 : Nat) : Int) := by
  simp only [Isa.div, show (0 ≤ (0 : Int) + (a : Int) ∧ (0 : Int) < 2) from ⟨by omega, by decide⟩, and_self, ↓reduceIte]
  congr 1; omega

theorem c_pos {c h : Nat} (hch : c * h = 64) : 0 < c := Nat.pos_of_ne_zero (by rintro rfl; simp at hch)

theorem c_two_h {c h : Nat} (hch : c * h = 64) : c * (2 * h) = 128 := by
  rw [Nat.mul_left_comm, hch]

theorem div_128 {c h : Nat} (hch : c * h = 64) : Isa.div 128 (c : Int) = .ok ((2 * h : Nat) : Int) := by
  have hc := c_pos hch
  simp only [Isa.div, show (0 ≤ (128 : Int) ∧ (0 : Int) < (c : Int)) from ⟨by decide, by omega⟩, and_self, ↓reduceIte]
  congr 1
  rw [show (128 : Int) = ((128 : Nat) : Int) from rfl, ← Int.natCast_ediv,
    Nat.div_eq_of_eq_mul_left hc (by rw [Nat.mul_comm]; exact (c_two_h hch).symm)]

theorem div_2h (h : Nat) : Isa.div ((2 * h : Nat) : Int) 2 = .ok (h : Int) := by
  simp only [Isa.div, show (0 ≤ ((2 * h : Nat) : Int) ∧ (0 : Int) < 2) from ⟨by omega, by decide⟩, and_self, ↓reduceIte]
  congr 1; omega

theorem isEven_nat (n : Nat) : Isa.Is_Even (n : Int) = (n % 2 == 0) := by
  simp only [Isa.Is_Even]
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · simp [h]; omega
  · simp [h]; omega

/-- A spec loop that sets lane `i` of `c` bits of a 128-bit zero to `E i`, for `i < 2 * h`
(`c * h = 64`), is `BitVec.ofLaneFn`. -/
theorem lane_of_c (c h : Nat) (hch : c * h = 64) (E : Nat → Bits) (f : Nat → BitVec c)
    (hE : ∀ n < 2 * h, (E n).v.setWidth c = f n) :
    (List.range (2 * h)).foldl (fun s (i : Nat) => Isa.setSlice s (((0 : Int) + i) * (c : Int)) (c : Int) (E i))
      (Isa.Zero 128) = ⟨128, BitVec.ofLaneFn 128 c f⟩ := by
  have hc := c_pos hch
  have h2 := c_two_h hch
  have hz : Isa.Zero 128 = ⟨128, 0#128⟩ := rfl
  have hf : (fun s (i : Nat) => Isa.setSlice s (((0 : Int) + i) * (c : Int)) (c : Int) (E i)) =
      (fun s (i : Nat) => Isa.setSlice s (((0 : Int) + i) * c) c ((fun z : Int => E z.toNat) ((0 : Int) + i))) := by
    funext s i; simp only [Int.zero_add, Int.toNat_natCast]
  obtain ⟨v, hv, hb⟩ := getLsbD_sliceFold 128 c hc c rfl (fun z : Int => E z.toNat) (2 * h)
  rw [hz, hf, hv]
  congr 1
  apply BitVec.eq_of_getLsbD_eq; intro b hb'
  have h128 : 128 / c = 2 * h := Nat.div_eq_of_eq_mul_left hc (by rw [Nat.mul_comm]; exact h2.symm)
  rw [hb, BitVec.ofLaneFn, h128, getLsbD_laneFold 128 c hc]
  simp only [Int.toNat_natCast]
  rw [hE (b / c) (Nat.div_lt_of_lt_mul (by omega))]

/-- A spec loop that sets lane `l` of 128 bits of a `k * 128`-bit zero to lanes `2 * h * l` to
`2 * h * l + 2 * h - 1` of `c` bits of `F` is `BitVec.ofLaneFn` of `F`. -/
theorem outer_of_c (c h : Nat) (hch : c * h = 64) (k : Nat) (R : Nat → Bits) (F : Nat → BitVec c)
    (hR : ∀ l < k, R l = ⟨128, BitVec.ofLaneFn 128 c (fun n => F (2 * h * l + n))⟩) :
    (List.range k).foldl (fun s (i : Nat) => Isa.setSlice s (((0 : Int) + i) * 128) 128 (R i))
      (Isa.Zero ((k * 128 : Nat) : Int)) = ⟨k * 128, BitVec.ofLaneFn (k * 128) c F⟩ := by
  have hc := c_pos hch
  have h2 := c_two_h hch
  have hz : Isa.Zero ((k * 128 : Nat) : Int) = ⟨k * 128, 0#(k * 128)⟩ := by simp only [Isa.Zero, Int.toNat_natCast]; rfl
  have hf : (fun s (i : Nat) => Isa.setSlice s (((0 : Int) + i) * 128) 128 (R i)) =
      (fun s (i : Nat) => Isa.setSlice s (((0 : Int) + i) * 128) 128 ((fun z : Int => R z.toNat) ((0 : Int) + i))) := by
    funext s i; simp only [Int.zero_add, Int.toNat_natCast]
  obtain ⟨v, hv, hb⟩ := getLsbD_sliceFold (k * 128) 128 (by decide) 128 rfl (fun z : Int => R z.toNat) k
  rw [hz, hf, hv]
  congr 1
  apply BitVec.eq_of_getLsbD_eq; intro b hb'
  have hck : c * (2 * h * k) = k * 128 := by rw [← Nat.mul_assoc, h2, Nat.mul_comm]
  have hkc : k * 128 / c = 2 * h * k := Nat.div_eq_of_eq_mul_left hc (by rw [Nat.mul_comm _ c, ← hck])
  have h128 : 128 / c = 2 * h := Nat.div_eq_of_eq_mul_left hc (by rw [Nat.mul_comm]; exact h2.symm)
  rw [hb, BitVec.ofLaneFn, hkc, getLsbD_laneFold (k * 128) c hc]
  simp only [Int.toNat_natCast]
  rw [hR (b / 128) (by omega)]
  dsimp only
  rw [BitVec.setWidth_eq, BitVec.ofLaneFn, h128, getLsbD_laneFold 128 c hc]
  have e1 : 2 * h * (b / 128) + b % 128 / c = b / c := by
    have hb2 : b = c * (2 * h * (b / 128)) + b % 128 := by
      rw [← Nat.mul_assoc, h2]; exact (Nat.div_add_mod b 128).symm
    conv => rhs; rw [hb2]
    rw [Nat.mul_add_div hc]
  have e2 : b % 128 % c = b % c := Nat.mod_mod_of_dvd b ⟨2 * h, h2.symm⟩
  rw [e1, e2, h2, hck]
  simp only [hb', show b < 128 * k by omega, show b % 128 < 128 by omega, decide_true, Bool.true_and]

/-- Lane `i` of `c` bits of Kraken's `unpack c high x y`, with `h = 64 / c`. -/
def unpackLane (c h : Nat) (high : Bool) {w : Nat} (x y : BitVec w) (i : Nat) : BitVec c :=
  (if i % 2 == 0 then x else y).lane c (2 * h * (i / (2 * h)) + (if high then h else 0) + i % (2 * h) / 2)

theorem unpack_eq (c h : Nat) (hch : c * h = 64) (high : Bool) {w : Nat} (x y : BitVec w) :
    BitVec.unpackN c high x y = BitVec.ofLaneFn w c (unpackLane c h high x y) := by
  have h64 : 64 / c = h := Nat.div_eq_of_eq_mul_left (c_pos hch) (by rw [Nat.mul_comm]; exact hch.symm)
  simp only [BitVec.unpackN, h64]
  rfl

theorem slice_lane (c h : Nat) (hch : c * h = 64) {w : Nat} (x : BitVec w) (l j : Nat) (hj : j < 2 * h) :
    (Sliceable.slice (Sliceable.slice (⟨w, x⟩ : Bits) ((l : Int) * 128) 128) ((j : Int) * (c : Int)) (c : Int)).v.setWidth c =
      x.lane c (2 * h * l + j) := by
  have h2 := c_two_h hch
  have hjc : j * c + c ≤ 128 := by
    rw [← h2, Nat.mul_comm c (2 * h), ← Nat.succ_mul]; exact Nat.mul_le_mul_right c hj
  have hL : ((l : Int) * 128).toNat = 128 * l := by omega
  have hJ : ((j : Int) * (c : Int)).toNat = j * c := by rw [← Int.natCast_mul, Int.toNat_natCast]
  apply BitVec.eq_of_getLsbD_eq; intro t ht
  simp only [Sliceable.slice_mk, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.lane,
    BitVec.getLsbD_extractLsb', hL, hJ, Int.toNat_natCast, ht, decide_true, Bool.true_and,
    show j * c + t < 128 by omega, Int.reduceToNat]
  congr 1
  rw [Nat.mul_add, ← Nat.mul_assoc, h2]; rw [Nat.mul_comm c j]; omega

/-- Element `n` of lane `l` in the spec's unpack loop, low or high (`hi = h` or `0`). -/
theorem unpck_elem (c h : Nat) (hch : c * h = 64) (high : Bool) {w : Nat} (x y : BitVec w) (l n j : Nat)
    (hn : n < 2 * h) (hjv : j = n / 2 + (if high then h else 0)) :
    (if Isa.Is_Even (n : Int) = true then
        Sliceable.slice (Sliceable.slice (⟨w, x⟩ : Bits) ((l : Int) * 128) 128)
          ((j : Int) * (c : Int)) (c : Int)
      else Sliceable.slice (Sliceable.slice (⟨w, y⟩ : Bits) ((l : Int) * 128) 128)
          ((j : Int) * (c : Int)) (c : Int)).v.setWidth c =
      unpackLane c h high x y (2 * h * l + n) := by
  subst hjv
  have hj : n / 2 + (if high then h else 0) < 2 * h := by split <;> omega
  have hd : (2 * h * l + n) / (2 * h) = l := by
    rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hn, Nat.add_zero]
  have hm : (2 * h * l + n) % (2 * h) = n := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hn]
  have h2 : (2 * h * l + n) % 2 = n % 2 := by rw [Nat.mul_assoc, Nat.mul_add_mod]
  unfold unpackLane
  rw [isEven_nat, hd, hm, h2,
    show 2 * h * l + (if high then h else 0) + n / 2 = 2 * h * l + (n / 2 + (if high then h else 0)) by omega]
  by_cases he : (n % 2 == 0) = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true he), ite_eq_left_of_eq_true _ _ (eq_true he)]; exact slice_lane c h hch x l _ hj
  · rw [ite_eq_right_of_eq_false _ _ (eq_false he), ite_eq_right_of_eq_false _ _ (eq_false he)]; exact slice_lane c h hch y l _ hj


theorem hp2_M (c : Prop) [Decidable c] (s : Bits) (a b : Int) (X Y : Bits) :
    (if c then (pure (ForInStep.yield (Isa.setSlice s a b X)) : M (ForInStep Bits))
      else pure (ForInStep.yield (Isa.setSlice s a b Y))) =
      pure (ForInStep.yield (Isa.setSlice s a b (if c then X else Y))) := by
  split <;> rfl

theorem div_k128 (k : Nat) : Isa.div ((k * 128 : Nat) : Int) 128 = .ok (k : Int) := by
  simp only [Isa.div, show (0 ≤ ((k * 128 : Nat) : Int) ∧ (0 : Int) < 128) from ⟨by omega, by decide⟩, and_self,
    ↓reduceIte]
  congr 1; omega

theorem mask_k0 (h l n : Nat) (hb : 2 * h * l + n < 64) :
    IsaEq.eq (Sliceable.slice (Isa.All_Ones 64) ((l : Int) * ((2 * h : Nat) : Int) + (n : Int)) 1) (Isa.bv 1 1) = true := by
  rw [show (l : Int) * ((2 * h : Nat) : Int) + (n : Int) = ((2 * h * l + n : Nat) : Int) by push_cast; rw [Int.mul_comm],
    show (1 : Int) = ((1 : Nat) : Int) from rfl, slice_allOnes (2 * h * l + n) 1 (by omega)]
  decide

/-- The spec's `UNPCKL` loop at lanes of `c` bits (`c * h = 64`) and any multiple of 128 bits is
Kraken's `unpack c false`. -/
theorem Instr_UNPCKL_run_k (σ : St) (k c h : Nat) (hch : c * h = 64) (x y : BitVec (k * 128)) :
    (Instr_UNPCKL_lanes (c : Int) ((k * 128 : Nat) : Int) ⟨k * 128, x⟩ ⟨k * 128, y⟩).run σ =
      .ok (⟨k * 128, BitVec.unpackN c false x y⟩, σ) := by
  simp only [Instr_UNPCKL_lanes, div_k128, div_128 hch, intRange_nat,
    forIn_map_M, div_nat_two, lift_ok_bind_M, forIn_range_yield_M, bind_pure_M]
  rw [outer_of_c c h hch k _ (unpackLane c h false x y) ?h, unpack_eq c h hch]
  · rfl
  intro l hl
  refine lane_of_c c h hch _ _ (fun n hn => ?_)
  rw [show ((0 : Int) + (l : Int)) = l by omega, show ((0 : Int) + (n : Int)) = n by omega]
  exact unpck_elem c h hch false x y l n (n / 2) hn (by simp)

/-- The spec's `UNPCKH` loop is Kraken's `unpack c true`. -/
theorem Instr_UNPCKH_run_k (σ : St) (k c h : Nat) (hch : c * h = 64) (x y : BitVec (k * 128)) :
    (Instr_UNPCKH_lanes (c : Int) ((k * 128 : Nat) : Int) ⟨k * 128, x⟩ ⟨k * 128, y⟩).run σ =
      .ok (⟨k * 128, BitVec.unpackN c true x y⟩, σ) := by
  simp only [Instr_UNPCKH_lanes, div_k128, div_128 hch, intRange_nat,
    forIn_map_M, div_nat_two, div_2h, lift_ok_bind_M, forIn_range_yield_M, bind_pure_M]
  rw [outer_of_c c h hch k _ (unpackLane c h true x y) ?h, unpack_eq c h hch]
  · rfl
  intro l hl
  refine lane_of_c c h hch _ _ (fun n hn => ?_)
  rw [show ((0 : Int) + (l : Int)) = l by omega, show ((0 : Int) + (n : Int)) = n by omega]
  exact unpck_elem c h hch true x y l n (n / 2 + h) hn (by simp)

/-- With `k0` the masked `UNPCKL` loop is Kraken's `unpack c false`, at up to 64 lanes. -/
theorem Instr_UNPCKL_m_run_k (σ : St) (k c h : Nat) (hch : c * h = 64) (hk : k * (2 * h) ≤ 64) (old : Bits)
    (x y : BitVec (k * 128)) (ctx : Instruction_Context) (md : Bits) :
    (Instr_UNPCKL_lanes_m (c : Int) ((k * 128 : Nat) : Int) old (Isa.All_Ones 64) ⟨k * 128, x⟩ ⟨k * 128, y⟩ ctx md).run σ =
      .ok (⟨k * 128, BitVec.unpackN c false x y⟩, σ) := by
  simp only [Instr_UNPCKL_lanes_m, div_k128, div_128 hch, intRange_nat,
    forIn_map_M, div_nat_two, lift_ok_bind_M, hp2_M, forIn_range_yield_M, bind_pure_M]
  rw [outer_of_c c h hch k _ (unpackLane c h false x y) ?h, unpack_eq c h hch]
  · rfl
  intro l hl
  refine lane_of_c c h hch _ _ (fun n hn => ?_)
  have hb : 2 * h * l + n < 64 := by
    have : 2 * h * l + 2 * h ≤ k * (2 * h) := by
      rw [Nat.mul_comm k, ← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hl
    omega
  rw [show ((0 : Int) + (l : Int)) = l by omega, show ((0 : Int) + (n : Int)) = n by omega]
  rw [mask_k0 h l n hb, ite_eq_left_of_eq_true _ _ (eq_self true)]
  exact unpck_elem c h hch false x y l n (n / 2) hn (by simp)

/-- With `k0` the masked `UNPCKH` loop is Kraken's `unpack c true`, at up to 64 lanes. -/
theorem Instr_UNPCKH_m_run_k (σ : St) (k c h : Nat) (hch : c * h = 64) (hk : k * (2 * h) ≤ 64) (old : Bits)
    (x y : BitVec (k * 128)) (ctx : Instruction_Context) (md : Bits) :
    (Instr_UNPCKH_lanes_m (c : Int) ((k * 128 : Nat) : Int) old (Isa.All_Ones 64) ⟨k * 128, x⟩ ⟨k * 128, y⟩ ctx md).run σ =
      .ok (⟨k * 128, BitVec.unpackN c true x y⟩, σ) := by
  simp only [Instr_UNPCKH_lanes_m, div_k128, div_128 hch, intRange_nat,
    forIn_map_M, div_nat_two, div_2h, lift_ok_bind_M, hp2_M, forIn_range_yield_M, bind_pure_M]
  rw [outer_of_c c h hch k _ (unpackLane c h true x y) ?h, unpack_eq c h hch]
  · rfl
  intro l hl
  refine lane_of_c c h hch _ _ (fun n hn => ?_)
  have hb : 2 * h * l + n < 64 := by
    have : 2 * h * l + 2 * h ≤ k * (2 * h) := by
      rw [Nat.mul_comm k, ← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hl
    omega
  rw [show ((0 : Int) + (l : Int)) = l by omega, show ((0 : Int) + (n : Int)) = n by omega]
  rw [mask_k0 h l n hb, ite_eq_left_of_eq_true _ _ (eq_self true), ← Int.natCast_add]
  exact unpck_elem c h hch true x y l n (n / 2 + h) hn (by simp)

/-- Half the lanes of `n` bits in 128 bits. -/
def widthHalf (n : Width) : Nat := 64 / n.bits

theorem widthHalf_spec (n : Width) : n.bits * widthHalf n = 64 := by cases n <;> rfl

theorem widthHalf_k (n : Width) (k : Nat) (hk : k ≤ 4) : k * (2 * widthHalf n) ≤ 64 :=
  Nat.le_trans (Nat.mul_le_mul hk (show 2 * widthHalf n ≤ 16 by cases n <;> decide)) (by decide)

theorem Instr_UNPCKL_lanes_aw (n : Width) (aw : AvxWidth) (σ : St) (x y : BitVec aw.bits) :
    (Instr_UNPCKL_lanes (n.bits : Int) (aw.bits : Int) ⟨aw.bits, x⟩ ⟨aw.bits, y⟩).run σ =
      .ok (⟨aw.bits, BitVec.unpack n.toLaneWidth false x y⟩, σ) := by
  rw [unpack_eq_N, Width.toLaneWidth_bits']
  cases aw
  · exact Instr_UNPCKL_run_k σ 1 n.bits _ (widthHalf_spec n) x y
  · exact Instr_UNPCKL_run_k σ 2 n.bits _ (widthHalf_spec n) x y
  · exact Instr_UNPCKL_run_k σ 4 n.bits _ (widthHalf_spec n) x y

theorem Instr_UNPCKH_lanes_aw (n : Width) (aw : AvxWidth) (σ : St) (x y : BitVec aw.bits) :
    (Instr_UNPCKH_lanes (n.bits : Int) (aw.bits : Int) ⟨aw.bits, x⟩ ⟨aw.bits, y⟩).run σ =
      .ok (⟨aw.bits, BitVec.unpack n.toLaneWidth true x y⟩, σ) := by
  rw [unpack_eq_N, Width.toLaneWidth_bits']
  cases aw
  · exact Instr_UNPCKH_run_k σ 1 n.bits _ (widthHalf_spec n) x y
  · exact Instr_UNPCKH_run_k σ 2 n.bits _ (widthHalf_spec n) x y
  · exact Instr_UNPCKH_run_k σ 4 n.bits _ (widthHalf_spec n) x y

theorem Instr_UNPCKL_lanes_m_aw (n : Width) (aw : AvxWidth) (σ : St) (old : Bits) (x y : BitVec aw.bits)
    (c : Instruction_Context) (md : Bits) :
    (Instr_UNPCKL_lanes_m (n.bits : Int) (aw.bits : Int) old (Isa.All_Ones 64) ⟨aw.bits, x⟩ ⟨aw.bits, y⟩ c md).run σ =
      .ok (⟨aw.bits, BitVec.unpack n.toLaneWidth false x y⟩, σ) := by
  rw [unpack_eq_N, Width.toLaneWidth_bits']
  cases aw
  · exact Instr_UNPCKL_m_run_k σ 1 n.bits _ (widthHalf_spec n) (widthHalf_k n 1 (by decide)) old x y c md
  · exact Instr_UNPCKL_m_run_k σ 2 n.bits _ (widthHalf_spec n) (widthHalf_k n 2 (by decide)) old x y c md
  · exact Instr_UNPCKL_m_run_k σ 4 n.bits _ (widthHalf_spec n) (widthHalf_k n 4 (by decide)) old x y c md

theorem Instr_UNPCKH_lanes_m_aw (n : Width) (aw : AvxWidth) (σ : St) (old : Bits) (x y : BitVec aw.bits)
    (c : Instruction_Context) (md : Bits) :
    (Instr_UNPCKH_lanes_m (n.bits : Int) (aw.bits : Int) old (Isa.All_Ones 64) ⟨aw.bits, x⟩ ⟨aw.bits, y⟩ c md).run σ =
      .ok (⟨aw.bits, BitVec.unpack n.toLaneWidth true x y⟩, σ) := by
  rw [unpack_eq_N, Width.toLaneWidth_bits']
  cases aw
  · exact Instr_UNPCKH_m_run_k σ 1 n.bits _ (widthHalf_spec n) (widthHalf_k n 1 (by decide)) old x y c md
  · exact Instr_UNPCKH_m_run_k σ 2 n.bits _ (widthHalf_spec n) (widthHalf_k n 2 (by decide)) old x y c md
  · exact Instr_UNPCKH_m_run_k σ 4 n.bits _ (widthHalf_spec n) (widthHalf_k n 4 (by decide)) old x y c md
