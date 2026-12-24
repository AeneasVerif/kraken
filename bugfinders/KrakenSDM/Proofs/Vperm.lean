module

public import KrakenSDM.Coverage
public import KrakenSDM.Proofs.Vpunpck
public import KrakenSDM.Proofs.Vperm2i128
public import KrakenSDM.Proofs.Vpermi2bw
import all Kraken.Mem

open Kraken.X64

/-!
# `vperm`: `vpermb`, `vpermw`, `vpermd`, `vpermq` with a vector of indices

Kraken's `vperm n dst, src1, src2`: lane `i` of the result is the lane of `src2` that lane `i` of
`src1` names, modulo the lane count. Against the spec's forms: AVX2 `vpermd` on ymm registers 0 to
15 (`VEX.256.66.0F38.W0 36 /r`), and EVEX elsewhere: `vpermd` (`EVEX.256/512.66.0F38.W0 36 /r`),
`vpermq` (`EVEX.256/512.66.0F38.W1 36 /r`), `vpermw` (`EVEX.128/256/512.66.0F38.W1 8D /r`) and
`vpermb` (`EVEX.128/256/512.66.0F38.W0 8D /r`), for all 32 vector registers, `src1` in `VEX.vvvv` or
`EVEX.vvvv`, `src2` a register or any memory operand in scope, at both address sizes. `vpermd` and
`vpermq` have no xmm form.

The spec's loops (`Instr_PERM_reg`, with `k0` the masked `Instr_PERM_reg_m`, and `vpermq`'s
`Instr_PERMQ_reg_lanes_m`, which walks 256-bit blocks but picks from the whole table) take the low
`log2 n` bits of each index for `n` lanes, which is Kraken's index modulo the lane count
(`permN`). The EVEX `vpermb`/`vpermw` memory forms have no broadcast and read the whole vector with
`Logical_Mem_Read`; the EVEX `vpermd`/`vpermq` memory forms read it with `Vector_Mem_Read`, the same
read without broadcast. Neither side checks alignment; both clear the destination above the vector
length.
-/

@[expose] public section

namespace KrakenSDM.Spec

/-! ## The permutation -/

/-- Lane `i` of `c` bits of the result is the lane of `tbl` that lane `i` of `idx` names, modulo
the lane count. -/
def permN {w : Nat} (c : Nat) (idx tbl : BitVec w) : BitVec w :=
  BitVec.ofLaneFn w c fun i => tbl.lane c ((idx.lane c i).toNat % (w / c))

/-- An index's low `L` bits, as the spec takes them, are the index modulo `2 ^ L`. -/
theorem perm_index (c n L : Nat) (hn : n = 2 ^ L) (idx : BitVec (c * n)) (q : Nat) :
    Isa.Unsigned (Sliceable.slice (Sliceable.slice (⟨c * n, idx⟩ : Bits) ((q : Int) * c) c) ((0 : Int) * (L : Int)) L) =
      (((idx.lane c q).toNat % n : Nat) : Int) := by
  have hl : ((q : Int) * (c : Int)).toNat = c * q := by
    rw [← Int.natCast_mul, Int.toNat_natCast, Nat.mul_comm]
  simp only [Sliceable.slice_mk, hl, Int.zero_mul, Int.toNat_natCast, Isa.Unsigned, Int.toNat_zero,
    BitVec.ushiftRight_zero, BitVec.toNat_setWidth, BitVec.lane, BitVec.extractLsb'_toNat, BitVec.toNat_ushiftRight, hn]

/-- The lane of the table the spec picks. -/
theorem perm_pick {w : Nat} (c : Nat) (tbl : BitVec w) (x : Nat) :
    ((Sliceable.slice (⟨w, tbl⟩ : Bits) (((x : Nat) : Int) * (c : Int)) c).v).setWidth c = tbl.lane c x := by
  rw [← Int.natCast_mul, slice_nat]
  simp only [BitVec.setWidth_eq, BitVec.lane]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [BitVec.getLsbD_ushiftRight, hi, Nat.mul_comm]

/-- The spec's unmasked `PERM` loop on `n = 2^L` lanes of `c` bits is `permN`. -/
theorem Instr_PERM_reg_run (σ : St) (c n L : Nat) (hc : 0 < c) (hn : n = 2 ^ L) (idx tbl : BitVec (c * n)) :
    (Instr_PERM_reg (c : Int) ((c * n : Nat) : Int) ⟨c * n, idx⟩ ⟨c * n, tbl⟩).run σ =
      .ok (⟨c * n, permN c idx tbl⟩, σ) := by
  have hd : Isa.div ((c * n : Nat) : Int) (c : Int) = .ok (n : Int) := by
    simp only [Isa.div]; rw [ite_eq_left (by omega)]; congr 1
    rw [Int.natCast_mul, Int.mul_ediv_cancel_left _ (by omega)]
  have hlog : Isa.Log2 (n : Int) = (L : Int) := by
    simp only [Isa.Log2, checked_eq, Int.toNat_natCast, hn, Nat.log2_two_pow]
  have hr : Isa.intRange 0 ((n : Int) - 1) = (List.range n).map (fun i : Nat => (0 : Int) + (i : Int)) := by
    simp only [Isa.intRange]; congr 2; omega
  have hz : Isa.Zero ((c * n : Nat) : Int) = ⟨c * n, 0#(c * n)⟩ := by
    simp only [Isa.Zero, Int.toNat_natCast]; rfl
  simp only [Instr_PERM_reg, run_bind, hd, run_lift_ok, Outcome.bind, hlog, hr, hz]
  simp only [forIn_pure_yield_M (fun i : Nat => (0 : Int) + (i : Int))]
  obtain ⟨v, hv, hb⟩ := getLsbD_sliceFold (c * n) c hc c rfl
    (fun i => Sliceable.slice (⟨c * n, tbl⟩ : Bits)
      (Isa.Unsigned (Sliceable.slice (Sliceable.slice (⟨c * n, idx⟩ : Bits) (i * c) c) ((0 : Int) * (L : Int)) L) * c) c) n
  rw [hv]
  simp only [run_pure, Outcome.bind]
  congr 3
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [hb, permN, getLsbD_ofLaneFn _ c hc, Nat.mul_div_cancel_left _ hc]
  simp only [hj, decide_true, Bool.true_and]
  congr 1
  rw [perm_index c n L hn idx, perm_pick]

/-- With `k0` (all lanes selected) the spec's masked `PERM` loop on `n = 2^L` lanes of `c` bits is
`permN`. -/
theorem Instr_PERM_reg_m_run (σ : St) (c n L : Nat) (hc : 0 < c) (hn : n = 2 ^ L) (hn64 : n ≤ 64) (old : Bits)
    (idx tbl : BitVec (c * n)) (ctx : Instruction_Context) (md : Bits) :
    (Instr_PERM_reg_m (c : Int) ((c * n : Nat) : Int) old (Isa.All_Ones 64) ⟨c * n, idx⟩ ⟨c * n, tbl⟩ ctx md).run σ =
      .ok (⟨c * n, permN c idx tbl⟩, σ) := by
  have hd : Isa.div ((c * n : Nat) : Int) (c : Int) = .ok (n : Int) := by
    simp only [Isa.div]; rw [ite_eq_left (by omega)]; congr 1
    rw [Int.natCast_mul, Int.mul_ediv_cancel_left _ (by omega)]
  have hlog : Isa.Log2 (n : Int) = (L : Int) := by
    simp only [Isa.Log2, checked_eq, Int.toNat_natCast, hn, Nat.log2_two_pow]
  have hr : Isa.intRange 0 ((n : Int) - 1) = (List.range n).map (fun i : Nat => (0 : Int) + (i : Int)) := by
    simp only [Isa.intRange]; congr 2; omega
  have hz : Isa.Zero ((c * n : Nat) : Int) = ⟨c * n, 0#(c * n)⟩ := by
    simp only [Isa.Zero, Int.toNat_natCast]; rfl
  have hm : ∀ i ∈ List.range n, IsaEq.eq (Sliceable.slice (Isa.All_Ones 64) ((0 : Int) + (i : Int)) 1)
      (Isa.bv 1 1) = true := fun i hi => by
    simp only [List.mem_range] at hi
    rw [show (0 : Int) + (i : Int) = ((i : Nat) : Int) by omega, show ((1 : Int)) = ((1 : Nat) : Int) from rfl,
      slice_allOnes i 1 (by omega)]
    decide
  simp only [Instr_PERM_reg_m, run_bind, hd, run_lift_ok, Outcome.bind, hlog, hr, hz]
  simp only [forIn_ite_yield_M (fun i : Nat => (0 : Int) + (i : Int))
    (fun i => IsaEq.eq (Sliceable.slice (Isa.All_Ones 64) i 1) (Isa.bv 1 1)) _ _ _ _ hm]
  obtain ⟨v, hv, hb⟩ := getLsbD_sliceFold (c * n) c hc c rfl
    (fun i => Sliceable.slice (⟨c * n, tbl⟩ : Bits)
      (Isa.Unsigned (Sliceable.slice (Sliceable.slice (⟨c * n, idx⟩ : Bits) (i * c) c) ((0 : Int) * (L : Int)) L) * c) c) n
  rw [hv]
  simp only [run_pure, Outcome.bind]
  congr 3
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [hb, permN, getLsbD_ofLaneFn _ c hc, Nat.mul_div_cancel_left _ hc]
  simp only [hj, decide_true, Bool.true_and]
  congr 1
  rw [perm_index c n L hn idx, perm_pick]

/-! ### `vpermq`'s loop, by 256-bit blocks -/

/-- A spec loop that sets lane `i` of 64 bits of a 256-bit zero to `E i`, for `i < 4`, is
`BitVec.ofLaneFn`. -/
theorem lane256_of (E : Nat → Bits) (f : Nat → BitVec 64) (hE : ∀ n < 4, (E n).v.setWidth 64 = f n) :
    (List.range 4).foldl (fun s (i : Nat) => Isa.setSlice s (((0 : Int) + i) * 64) 64 (E i))
      (Isa.Zero 256) = ⟨256, BitVec.ofLaneFn 256 64 f⟩ := by
  have hz : Isa.Zero 256 = ⟨256, 0#256⟩ := rfl
  have hf : (fun s (i : Nat) => Isa.setSlice s (((0 : Int) + i) * 64) 64 (E i)) =
      (fun s (i : Nat) => Isa.setSlice s (((0 : Int) + i) * 64) 64 (E ((0 : Int) + i).toNat)) := by
    funext s i; simp only [Int.zero_add, Int.toNat_natCast]
  obtain ⟨v, hv, hb⟩ := getLsbD_sliceFold 256 64 (by decide) 64 rfl (fun z : Int => E z.toNat) 4
  rw [hz, hf, hv]
  congr 1
  apply BitVec.eq_of_getLsbD_eq; intro b hb'
  rw [hb, BitVec.ofLaneFn, getLsbD_laneFold 256 64 (by decide)]
  simp only [Int.toNat_natCast]
  rw [hE (b / 64) (by omega)]

/-- A spec loop that sets block `l` of 256 bits of a `k * 256`-bit zero to lanes `4 * l` to
`4 * l + 3` of 64 bits of `F` is `BitVec.ofLaneFn` of `F`. -/
theorem outer256_of (k : Nat) (R : Nat → Bits) (F : Nat → BitVec 64)
    (hR : ∀ l < k, R l = ⟨256, BitVec.ofLaneFn 256 64 (fun n => F (4 * l + n))⟩) :
    (List.range k).foldl (fun s (i : Nat) => Isa.setSlice s (((0 : Int) + i) * 256) 256 (R i))
      (Isa.Zero ((k * 256 : Nat) : Int)) = ⟨k * 256, BitVec.ofLaneFn (k * 256) 64 F⟩ := by
  have hz : Isa.Zero ((k * 256 : Nat) : Int) = ⟨k * 256, 0#(k * 256)⟩ := by simp only [Isa.Zero, Int.toNat_natCast]; rfl
  have hf : (fun s (i : Nat) => Isa.setSlice s (((0 : Int) + i) * 256) 256 (R i)) =
      (fun s (i : Nat) => Isa.setSlice s (((0 : Int) + i) * 256) 256 (R ((0 : Int) + i).toNat)) := by
    funext s i; simp only [Int.zero_add, Int.toNat_natCast]
  obtain ⟨v, hv, hb⟩ := getLsbD_sliceFold (k * 256) 256 (by decide) 256 rfl (fun z : Int => R z.toNat) k
  rw [hz, hf, hv]
  congr 1
  apply BitVec.eq_of_getLsbD_eq; intro b hb'
  have hkc : k * 256 / 64 = 4 * k := by omega
  rw [hb, BitVec.ofLaneFn, hkc, getLsbD_laneFold (k * 256) 64 (by decide)]
  simp only [Int.toNat_natCast]
  rw [hR (b / 256) (by omega)]
  dsimp only
  rw [BitVec.setWidth_eq, BitVec.ofLaneFn, getLsbD_laneFold 256 64 (by decide)]
  have e1 : 4 * (b / 256) + b % 256 / 64 = b / 64 := by omega
  have e2 : b % 256 % 64 = b % 64 := by omega
  rw [e1, e2]
  simp only [hb', show b < 64 * (4 * k) by omega, show b % 256 < 256 by omega, show b < 256 * k by omega,
    decide_true, Bool.true_and]

theorem slice256_lane {w : Nat} (x : BitVec w) (l j : Nat) (hj : j < 4) :
    Sliceable.slice (Sliceable.slice (⟨w, x⟩ : Bits) ((l : Int) * 256) 256) ((j : Int) * 64) 64 =
      ⟨64, x.lane 64 (4 * l + j)⟩ := by
  have hL : ((l : Int) * 256).toNat = 256 * l := by omega
  have hJ : ((j : Int) * 64).toNat = 64 * j := by omega
  simp only [Sliceable.slice_mk, hL, hJ, Int.reduceToNat, Bits.mk_inj]
  apply BitVec.eq_of_getLsbD_eq; intro t ht
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.lane,
    BitVec.getLsbD_extractLsb', ht, decide_true, Bool.true_and, show 64 * j + t < 256 by omega]
  congr 1; omega

theorem Instr_PERMQ_run_k (σ : St) (k L : Nat) (hk : 4 * k = 2 ^ L) (hk2 : k ≤ 2) (old : Bits)
    (idx tbl : BitVec (k * 256)) (ctx : Instruction_Context) (md : Bits) :
    (Instr_PERMQ_reg_lanes_m 64 ((k * 256 : Nat) : Int) old (Isa.All_Ones 64) ⟨k * 256, idx⟩ ⟨k * 256, tbl⟩ ctx md).run σ =
      .ok (⟨k * 256, permN 64 idx tbl⟩, σ) := by
  have d1 : Isa.div ((k * 256 : Nat) : Int) 256 = .ok (k : Int) := by
    simp only [Isa.div]; rw [ite_eq_left (by omega)]; congr 1; omega
  have d2 : Isa.div 256 64 = .ok ((4 : Nat) : Int) := rfl
  have d3 : Isa.div ((k * 256 : Nat) : Int) 64 = .ok ((4 * k : Nat) : Int) := by
    simp only [Isa.div]; rw [ite_eq_left (by omega)]; congr 1; omega
  have hlog : Isa.Log2 ((4 * k : Nat) : Int) = (L : Int) := by
    simp only [Isa.Log2, checked_eq, Int.toNat_natCast, hk, Nat.log2_two_pow]
  simp only [Instr_PERMQ_reg_lanes_m, d1, d2, d3, hlog, intRange_nat,
    forIn_map_M, lift_ok_bind_M, hp2_M, forIn_range_yield_M, bind_pure_M]
  rw [outer256_of k _ (fun i => tbl.lane 64 ((idx.lane 64 i).toNat % (4 * k))) ?h]
  · rw [permN, show k * 256 / 64 = 4 * k by omega]; rfl
  intro l hl
  refine lane256_of _ _ (fun n hn => ?_)
  have hm : IsaEq.eq (Sliceable.slice (Isa.All_Ones 64) (((0 : Int) + (l : Int)) * ((4 : Nat) : Int) + ((0 : Int) + (n : Int))) 1)
      (Isa.bv 1 1) = true := by
    rw [show ((0 : Int) + (l : Int)) * ((4 : Nat) : Int) + ((0 : Int) + (n : Int)) = ((4 * l + n : Nat) : Int) by omega,
      show (1 : Int) = ((1 : Nat) : Int) from rfl, slice_allOnes (4 * l + n) 1 (by omega)]
    decide
  rw [ite_eq_left_of_eq_true _ _ (eq_true hm), show ((0 : Int) + (l : Int)) = l by omega, show ((0 : Int) + (n : Int)) = n by omega,
    slice256_lane idx l n hn]
  have hi : Isa.Unsigned (Sliceable.slice (⟨64, idx.lane 64 (4 * l + n)⟩ : Bits) ((0 : Int) * (L : Int)) L) =
      (((idx.lane 64 (4 * l + n)).toNat % (4 * k) : Nat) : Int) := by
    simp only [Sliceable.slice_mk, Int.zero_mul, Int.toNat_natCast, Isa.Unsigned, Int.toNat_zero,
      BitVec.ushiftRight_zero, BitVec.toNat_setWidth, hk]
  rw [hi]; exact perm_pick 64 tbl _

/-! ### At each lane width and vector length -/

/-- The spec's masked loop of `vperm n`: `PERMQ`'s for quadwords, `PERM`'s otherwise. -/
def permLm : Width → Int → Int → Bits → Bits → Bits → Bits → Instruction_Context → Bits → M Bits
  | .W64 => Instr_PERMQ_reg_lanes_m
  | .W8 | .W16 | .W32 => Instr_PERM_reg_m

/-- With `k0` the spec's masked loop of `vperm n` is `permN`, at the vector lengths it has. -/
theorem permLm_aw (n : Width) (aw : AvxWidth) (hw : permWidth n aw = true) (σ : St) (old : Bits)
    (x y : BitVec aw.bits) (c : Instruction_Context) (md : Bits) :
    (permLm n (n.bits : Int) (aw.bits : Int) old (Isa.All_Ones 64) ⟨aw.bits, x⟩ ⟨aw.bits, y⟩ c md).run σ =
      .ok (⟨aw.bits, permN n.bits x y⟩, σ) := by
  cases n <;> cases aw
  · exact Instr_PERM_reg_m_run σ 8 16 4 (by decide) rfl (by decide) old x y c md
  · exact Instr_PERM_reg_m_run σ 8 32 5 (by decide) rfl (by decide) old x y c md
  · exact Instr_PERM_reg_m_run σ 8 64 6 (by decide) rfl (by decide) old x y c md
  · exact Instr_PERM_reg_m_run σ 16 8 3 (by decide) rfl (by decide) old x y c md
  · exact Instr_PERM_reg_m_run σ 16 16 4 (by decide) rfl (by decide) old x y c md
  · exact Instr_PERM_reg_m_run σ 16 32 5 (by decide) rfl (by decide) old x y c md
  · exact absurd hw (by decide)
  · exact Instr_PERM_reg_m_run σ 32 8 3 (by decide) rfl (by decide) old x y c md
  · exact Instr_PERM_reg_m_run σ 32 16 4 (by decide) rfl (by decide) old x y c md
  · exact absurd hw (by decide)
  · exact Instr_PERMQ_run_k σ 1 2 rfl (by decide) old x y c md
  · exact Instr_PERMQ_run_k σ 2 3 rfl (by decide) old x y c md

/-- The spec's unmasked loop of AVX2 `vpermd` on ymm is `permN`. -/
theorem Instr_PERM_reg_ymm (σ : St) (x y : BitVec 256) :
    (Instr_PERM_reg 32 256 ⟨256, x⟩ ⟨256, y⟩).run σ = .ok (⟨256, permN 32 x y⟩, σ) :=
  Instr_PERM_reg_run σ 32 8 3 (by decide) rfl x y

/-! ## Kraken's `vperm` -/

/-- Kraken's lanes of `vperm n` are `permN`. -/
theorem vperm_eq_permN (n : Width) (aw : AvxWidth) (a b : BitVec aw.bits) (h : n.toLaneWidth.bits ≤ aw.bits) :
    BitVec.ofLanes aw n.toLaneWidth (fun i => b.lane n.toLaneWidth.bits ((a.lane n.toLaneWidth.bits i.1).toNat %
      (aw.bits / n.toLaneWidth.bits))) h = permN n.bits a b := by
  rw [ofLanes_eq_ofLaneFn _ _ _ h (fun i => b.lane n.toLaneWidth.bits ((a.lane n.toLaneWidth.bits i).toNat %
      (aw.bits / n.toLaneWidth.bits))) (fun _ => rfl)]
  cases n <;> rfl

theorem toLaneWidth_le (n : Width) (aw : AvxWidth) : n.toLaneWidth.bits ≤ aw.bits := by
  cases n <;> cases aw <;> decide

/-- Kraken's `vperm` on registers. -/
theorem interp_vperm_rr [Labels] (n : Width) {aw : AvxWidth} (d a b : AvxReg aw) (st : MachineData)
    (p : Std.Rco Int64) (post : MachineState → Prop) :
    (Kraken.run (.avx .W64 aw (.vperm n (.avx d) (.avx a) (.avx b))) st p).All post ↔
      post ⟨st.setAvxReg d (permN n.bits (st.zmms.get a) (st.zmms.get b)), p.upper⟩ := by
  rw [← vperm_eq_permN n aw _ _ (toLaneWidth_le n aw)]
  exact Iff.rfl

/-! ## Forms and rows -/

/-- `EVEX.W` of the forms of `vperm n`: `W1` for `vpermw` and `vpermq`, `W0` for `vpermb` and
`vpermd`. -/
def permW : Width → Bool
  | .W16 | .W64 => true
  | .W8 | .W32 => false

/-- The EVEX register form of `vperm n` at vector length `aw`. -/
def vpFormRR (n : Width) (aw : AvxWidth) : FormName := (vpermForms n).evexRR aw

/-- The EVEX memory form of `vperm n` at vector length `aw`. -/
def vpFormM (n : Width) (aw : AvxWidth) : FormName := (vpermForms n).evexRM aw

theorem vpFormRR_ok (n : Width) (aw : AvxWidth) : PermForm (vpFormRR n aw) false (permW n) := by
  cases n <;> cases aw <;> exact ⟨by decide, rfl, rfl, rfl, rfl⟩

theorem vpFormM_ok (n : Width) (aw : AvxWidth) (hw : permWidth n aw = true) :
    PermForm (vpFormM n aw) true (permW n) ∧ (vpFormM n aw).encoding.disp8n = aw.bytes := by
  cases n <;> cases aw <;> first | exact absurd hw (by decide) | exact ⟨⟨by decide, rfl, rfl, rfl, rfl⟩, rfl⟩

theorem vp_feature (n : Width) {ad : Width} {aw : AvxWidth} (d : AvxDst aw) (a b : AvxRegOrMem aw) :
    ∀ F : Features, (Instr.avx ad aw (.vperm n d a b)).features ≤ F → ∀ σ, Inv σ F → VexOn σ :=
  vex_feature (.vperm n d a b) rfl

theorem vp_rows (n : Width) (aw : AvxWidth) (hw : permWidth n aw = true) (dst : AvxDst aw) (a b : AvxRegOrMem aw)
    (val : Val) : rows (.avx .W64 aw (.vperm n dst a b)) val = avx3Rows (vpermForms n) [] aw dst a b := by
  show vpermRows n aw dst a b = _
  simp only [vpermRows, hw, ↓reduceIte]

theorem rows_vp32 (n : Width) (aw : AvxWidth) (dst : AvxDst aw) (a b : AvxRegOrMem aw) (val : Val) :
    rows (.avx .W32 aw (.vperm n dst a b)) val = rows32 (avxMem3? dst a b) (rows (.avx .W64 aw (.vperm n dst a b)) val) :=
  rfl

/-- Only `vpermd` on ymm has a VEX form. -/
theorem vp_vex_some (n : Width) (aw : AvxWidth) (rr rm : FormName) (h : (vpermForms n).vex aw = some (rr, rm)) :
    n = .W32 ∧ aw = .W256 := by
  cases n <;> cases aw <;> first | exact ⟨rfl, rfl⟩ | cases h

/-- The EVEX register shapes: those VEX does not reach. -/
theorem vp_rows_rrE (n : Width) (aw : AvxWidth) (hw : permWidth n aw = true) (d a b : AvxReg aw)
    (hE : ¬ (n = .W32 ∧ aw = .W256 ∧ d.base.num < 16 ∧ a.base.num < 16 ∧ b.base.num < 16)) (val : Val) :
    rows (.avx .W64 aw (.vperm n (.avx d) (.avx a) (.avx b))) val =
      [evexRow (vpFormRR n aw) a.base.num [.reg d.base.num false false, .rmReg b.base.num false false]] := by
  rw [vp_rows n aw hw]
  exact avx3_rrE _ d a b fun rr rm hp h =>
    hE ⟨(vp_vex_some n aw rr rm hp).1, (vp_vex_some n aw rr rm hp).2, h⟩

/-- The EVEX memory shapes at 64 bits: those VEX does not reach. -/
theorem vp_rows_mE (n : Width) (aw : AvxWidth) (hw : permWidth n aw = true) (d a : AvxReg aw)
    (hE : ¬ (n = .W32 ∧ aw = .W256 ∧ d.base.num < 16 ∧ a.base.num < 16)) (m : AddrExpr) (val : Val) :
    rows (.avx .W64 aw (.vperm n (.avx d) (.avx a) (.mem m))) val =
      [evexRow (vpFormM n aw) a.base.num [.reg d.base.num false false, .evexMem (vpFormM n aw) m]] := by
  rw [vp_rows n aw hw]
  exact avx3_mE _ d a m fun rr rm hp h =>
    hE ⟨(vp_vex_some n aw rr rm hp).1, (vp_vex_some n aw rr rm hp).2, h⟩

/-- The EVEX memory shapes at address size `ad`: the EVEX row, with a `67` at 32 bits. -/
theorem vp_rows_mEA {ad : Width} (had : AddrW ad) (n : Width) (aw : AvxWidth) (hw : permWidth n aw = true)
    (d a : AvxReg aw) (hE : ¬ (n = .W32 ∧ aw = .W256 ∧ d.base.num < 16 ∧ a.base.num < 16)) (m : AddrExpr)
    (val : Val) :
    ∀ q ∈ rows (.avx ad aw (.vperm n (.avx d) (.avx a) (.mem m))) val,
      q = (evexRow (vpFormM n aw) a.base.num [.reg d.base.num false false, .evexMem (vpFormM n aw) m]).withAsz
        (ad == .W32) := by
  intro q hq
  rcases had with rfl | rfl
  · rw [rows_vp32, vp_rows_mE n aw hw d a hE m] at hq
    unfold rows32 at hq
    split at hq
    · simp only [List.map_cons, List.map_nil, List.mem_singleton] at hq; exact hq
    · cases hq
  · rw [vp_rows_mE n aw hw d a hE m, List.mem_singleton] at hq
    rw [hq]; rfl

/-! ## EVEX between registers -/

/-- The EVEX register forms of `vperm n` at vector length `aw`. -/
def vpEvexRR (n : Width) (aw : AvxWidth) (dst src1 src2 : Bits) (d : Decode) : M Unit := do
  let old := (← rdW aw dst)
  let k := (← Read_Mask d.context.evex_aaa)
  let s1 := (← rdW aw src1)
  let s2 := (← rdW aw src2)
  if (Logic.not (Logic.and (IsaEq.eq d.context.vex_pp (Isa.bv 2 0x1)) (IsaEq.eq d.context.evex_b (Isa.bv 1 0x0)))) then
    Report_Invalid_Opcode
  else
    pure ()
  if (← cond_LockPrefix d.context) then Isa.raise 6
  if (← cond_ModeRealOrVirtual d.context) then Isa.raise 6
  if (← condW (permW n) d.context) then Isa.raise 6
  if (← cond_CR4_OSXSAVE_0 d.context) then Isa.raise 6
  if (← cond_XCR0_AVX_0 d.context) then Isa.raise 6
  if (← cond_CR0_TS_1 d.context) then Isa.raise 7
  Next_IP_write d.ip
  let result := (← permLm n (n.bits : Int) (aw.bits : Int) old k s1 s2 d.context d.mod)
  wrW aw dst result (Logic.or d.context.vex_prefix_present d.context.evex_prefix_present)

/-- The spec's EVEX `vperm n` on registers. -/
theorem vpEvexRR_run (n : Width) (aw : AvxWidth) (hpw : permWidth n aw = true) (d a b : RegMm) (σ : St) (h : Inv σ)
    (hv : VexOn σ) (dc : Decode) (dst src1 src2 : Bits) (hd : Isa.Unsigned dst = (d.num : Int))
    (ha : Isa.Unsigned src1 = (a.num : Int)) (hb2 : Isa.Unsigned src2 = (b.num : Int))
    (hpp : dc.context.vex_pp = Isa.bv 2 1) (hb : dc.context.evex_b = Isa.bv 1 0)
    (haaa : dc.context.evex_aaa = Isa.bv 3 0) (hl : dc.context.lock_prefix_present = false)
    (hw : dc.context.rex_w = Isa.bv 1 (permW n).toNat)
    (he : dc.context.evex_prefix_present = true) (nip : BitVec 64) (hip : dc.ip = ⟨64, nip⟩) :
    (step (vpEvexRR n aw dst src1 src2 dc)).run σ =
      .ok ((), vexPost d ((permN n.bits ((σ.zmm a.fin).setWidth aw.bits)
        ((σ.zmm b.fin).setWidth aw.bits)).setWidth 512) σ nip) := by
  have hτ := Inv_resetStep σ h
  have hvτ : VexOn (resetStep σ) := hv
  obtain ⟨-, -, c3⟩ := sse_conds _ hτ dc.context
  obtain ⟨m1, m2, m3⟩ := vex_conds _ hτ hvτ dc.context
  simp only [step, vpEvexRR, hip]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl]
  simp only [rdW_run aw _ hτ d dst hd, rdW_run aw _ hτ a src1 ha, rdW_run aw _ hτ b src2 hb2, Outcome.bind, haaa,
    Read_Mask_zero, perm_check _ hpp hb]
  simp only [Outcome.bind, run_bind, cond_LockPrefix_run, hl, m1, m2, m3, c3, condW_run _ _ _ hw,
    Bool.false_eq_true, ite_false, run_Next_IP_write, he, Logic.or_bool, Bool.or_true]
  rw [permLm_aw n aw hpw]
  simp only [Outcome.bind]
  rw [show ({ resetStep σ with nextIp := nip } : St) = popStart σ nip from rfl,
    wrW_run aw _ (popStart_inv σ _ h) hv d dst hd]
  simp only [Outcome.bind, run_Branch_Taken]
  rfl

theorem vpFormRR_run (n : Width) (aw : AvxWidth) (hw : permWidth n aw = true) (dc : Decode) :
    FormName.run (vpFormRR n aw) dc =
      vpEvexRR n aw ((dc.context.rex_r4 ++ dc.context.rex_r3) ++ dc.reg) (dc.context.evex_v4 ++ dc.context.vvvv)
        (Calculate_RM dc.mod dc.rm dc.context) dc := by
  cases n <;> cases aw
  · exact (congrFun FormName.run_VPERMB_XMMu8_MASKmskw_XMMu8_XMMu8_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPERMB_YMMu8_MASKmskw_YMMu8_YMMu8_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPERMB_ZMMu8_MASKmskw_ZMMu8_ZMMu8_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPERMW_XMMu16_MASKmskw_XMMu16_XMMu16_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPERMW_YMMu16_MASKmskw_YMMu16_YMMu16_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPERMW_ZMMu16_MASKmskw_ZMMu16_ZMMu16_AVX512_MASK dc).trans rfl
  · exact absurd hw (by decide)
  · exact (congrFun FormName.run_VPERMD_YMMu32_MASKmskw_YMMu32_YMMu32_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPERMD_ZMMu32_MASKmskw_ZMMu32_ZMMu32_AVX512_MASK dc).trans rfl
  · exact absurd hw (by decide)
  · exact (congrFun FormName.run_VPERMQ_YMMu64_MASKmskw_YMMu64_YMMu64_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPERMQ_ZMMu64_MASKmskw_ZMMu64_ZMMu64_AVX512_MASK dc).trans rfl

/-- What `encode` gives for an EVEX `vperm n` on registers: `src1` in `EVEX.vvvv`. -/
theorem encode_vp_rrE (n : Width) (aw : AvxWidth) (hw : permWidth n aw = true) (d a b : AvxReg aw)
    (hE : ¬ (n = .W32 ∧ aw = .W256 ∧ d.base.num < 16 ∧ a.base.num < 16 ∧ b.base.num < 16))
    (choice : Nat) (val : Val) (e : Enc)
    (he : encode (.avx .W64 aw (.vperm n (.avx d) (.avx a) (.avx b))) choice val = some e) :
    e.form = vpFormRR n aw ∧ EvexLayout e ∧ e.bytes.length = e.ipOffset ∧ e.evexF.vvvv = a.base.num ∧
      e.fields.rexW = permW n ∧ e.fields.rexX = 0 ∧ e.fields.modrm = some (3, d.base.num % 8, b.base.num % 8) ∧
      e.fields.rexR = d.base.num / 8 ∧ e.fields.rexB = b.base.num / 8 ∧ e.evexF.pp = 1 := by
  obtain ⟨r, hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  rw [vp_rows_rrE n aw hw d a b hE] at hr
  simp only [List.mem_singleton] at hr
  subst hr
  have hf := vpFormRR_ok n aw
  have hd := RegMm.num_lt32 d.base
  have ha := RegMm.num_lt32 a.base
  have hb := RegMm.num_lt32 b.base
  have hl := evexRow_layout _ _ _ _ _ e false hm hf.ok ha (by simp [Place.okE, hd, hb]) rfl
    (by simp [hf.digits, hf.modrm, Place.shape, Covers]) (fun _ => by simp [Place.kind, hf.memory])
  simp only [Row.encode, evexRow, hf.digits, List.nil_append, List.foldlM, Place.apply, Option.getD_none,
    Fields.finish, Fields.rex?, hf.w] at hm
  simp at hm
  subst hm
  exact ⟨rfl, hl, by simp, rfl, rfl, rfl, rfl, rfl, rfl, by cases n <;> cases aw <;> rfl⟩

/-- Kraken's `vperm n` on registers matches Intel's spec in the shapes it encodes with EVEX: each lane
of the result is the lane of `src2` its index names, and both clear the destination above the
vector length. -/
theorem vp_rr_matchesE (n : Width) (aw : AvxWidth) (hpw : permWidth n aw = true) (d a b : AvxReg aw)
    (hE : ¬ (n = .W32 ∧ aw = .W256 ∧ d.base.num < 16 ∧ a.base.num < 16 ∧ b.base.num < 16)) :
    MatchesSDM (.avx .W64 aw (.vperm n (.avx d) (.avx a) (.avx b))) := by
  refine matches_of_stepEvex _ _ (vp_feature n _ _ _)
    (fun p choice e he => (encode_vp_rrE n aw hpw d a b hE choice _ e he).2.1)
    fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ hv => ⟨?_⟩
  obtain ⟨hf, -, hlen, hvv, hW, hX, hrm, hR, hB, hpp⟩ := encode_vp_rrE n aw hpw d a b hE choice _ e he
  have hu : p.lower.toBitVec + BitVec.ofNat 64 e.ipOffset = p.upper.toBitVec := by rw [hplaced.len, hlen]
  have ha := RegMm.num_lt32 a.base
  have hb := RegMm.num_lt32 b.base
  generalize hdc : e.decodeE e.evexF p.lower.toBitVec σ.ds σ.cpuidApxF = dc
  have hstep := vpEvexRR_run n aw hpw d.base a.base b.base σ hinv hv dc
    ((dc.context.rex_r4 ++ dc.context.rex_r3) ++ dc.reg) (dc.context.evex_v4 ++ dc.context.vvvv)
    (Calculate_RM dc.mod dc.rm dc.context)
    (by subst hdc; simp only [Enc.decodeE, Enc.decode, ctxE, hrm, hR, Option.getD_some, reg_eidx, eidx_unsigned])
    (by subst hdc; simp only [Enc.decodeE, ctxE, hvv]; exact vidx_unsigned _ ha)
    (by subst hdc; simp only [Enc.decodeE, Enc.decode, hrm, Option.getD_some]
        rw [Calculate_RM_evex _ _ hb (by simp only [ctxE, hB]) (by simp only [ctxE, hX, hB, Nat.zero_add,
          Nat.div_div_eq_div_mul]) rfl, eidx_unsigned])
    (by subst hdc; simp only [Enc.decodeE, ctxE, hpp]) (by subst hdc; rfl) (by subst hdc; rfl) (by subst hdc; rfl)
    (by subst hdc; simp only [Enc.decodeE, ctxE, hW]) (by subst hdc; rfl) p.upper.toBitVec
    (by subst hdc; rw [← hu]; rfl)
  rw [hrel.zmm, hrel.zmm, zmms_get, zmms_get] at hstep
  generalize hw : permN n.bits (s₀.zmms.get a) (s₀.zmms.get b) = w at hstep
  obtain ⟨hV, hk⟩ := zmms_set aw d w s₀.zmms
  have hr := vex_rel d w s₀ σ p.upper _ hinv hrel _ hV hk
  have hrun : Sdm.runAtE e p.lower.toBitVec σ = .ok ((), vexPost d.base (w.setWidth 512) σ p.upper.toBitVec) := by
    simp only [Sdm.runAtE, hf, vpFormRR_run n aw hpw, hdc]; exact hstep
  refine ⟨false, fun _ => _, fun _ => _, ?_, fun _ => ⟨hr.1, rfl, hr.2⟩, fun post => ?_⟩
  · rw [hrun]; exact Outcome.picks_ok false fun _ => ((), vexPost d.base (w.setWidth 512) σ p.upper.toBitVec)
  · rw [interp_vperm_rr, hw]; exact Iff.rfl

/-! ## EVEX with a memory source -/

/-- Kraken's `vperm n` with a memory source: the load must succeed, at any alignment. -/
theorem interp_vperm_mem [Labels] (n : Width) (ad : Width) {aw : AvxWidth} (d a : AvxReg aw)
    (m : AddrExpr) (st : MachineData) (p : Std.Rco Int64) (dp : Int64) (hd : m.disp.interp! p = dp)
    (post : MachineState → Prop) :
    (Kraken.run (.avx ad aw (.vperm n (.avx d) (.avx a) (.mem m))) st p).All post ↔
      ∃ i, Mem.loadInt st.dmem (memAddrA ad st.regs.get64 p.upper.toBitVec m dp) aw.bytes = some i ∧
        post ⟨st.setAvxReg d (permN n.bits (st.zmms.get a) (BitVec.ofInt aw.bits i)), p.upper⟩ := by
  simp only [← vperm_eq_permN n aw _ _ (toLaneWidth_le n aw)]
  simp only [Kraken.run, Instr.interp, AvxOperation.interp, AvxRegOrMem.interp,
    MachineData.setAvx, Kraken.Effects.All]
  simp only [interp_addrA hd, zeroExtend_memAddr, MachineData.loadAvx_eq, Bool.false_and,
    Bool.false_eq_true, ite_false]
  rw [Kraken.Effects.All_require_read_access]
  cases Mem.loadInt st.dmem (memAddrA ad st.regs.get64 p.upper.toBitVec m dp) aw.bytes with
  | none => simp [Kraken.Effects.All]
  | some i => simp only [Option.some.injEq, exists_eq_left']; exact Iff.rfl

/-- The EVEX memory forms of `vpermb` and `vpermw` (no broadcast, `Logical_Mem_Read`) at vector
length `aw`. -/
def vpEvexMemB (n : Width) (aw : AvxWidth) (dst src1 : Bits) (d : Decode) : M Unit := do
  let (ea_offset, segment, next_ip0, is_rip_relative, _) := (← Effective_Address d.address_size d.context d.mod d.rm (aw.bytes : Int) d.ip)
  let old := (← rdW aw dst)
  let k := (← Read_Mask d.context.evex_aaa)
  let s1 := (← rdW aw src1)
  let effective_address := (Handle_RIP_Relative_Address d.address_size is_rip_relative ea_offset next_ip0)
  if (Logic.not (Logic.and (IsaEq.eq d.context.vex_pp (Isa.bv 2 0x1)) (IsaEq.eq d.context.evex_b (Isa.bv 1 0x0)))) then
    Report_Invalid_Opcode
  else
    pure ()
  if (← cond_LockPrefix d.context) then Isa.raise 6
  if (← cond_ModeRealOrVirtual d.context) then Isa.raise 6
  if (← condW (permW n) d.context) then Isa.raise 6
  if (← cond_CR4_OSXSAVE_0 d.context) then Isa.raise 6
  if (← cond_XCR0_AVX_0 d.context) then Isa.raise 6
  if (← cond_CR0_TS_1 d.context) then Isa.raise 7
  let s2 := (← Logical_Mem_Read segment effective_address (aw.bits : Int))
  Next_IP_write next_ip0
  let result := (← permLm n (n.bits : Int) (aw.bits : Int) old k s1 s2 d.context d.mod)
  wrW aw dst result (Logic.or d.context.vex_prefix_present d.context.evex_prefix_present)

/-- The EVEX memory forms of `vpermd` and `vpermq` (`Vector_Mem_Read`, broadcast with `EVEX.b`) at
vector length `aw`. -/
def vpEvexMemD (n : Width) (aw : AvxWidth) (dst src1 : Bits) (d : Decode) : M Unit := do
  let disp8n := (← if (IsaEq.eq d.context.evex_b (Isa.bv 1 0x1)) then (do pure (← Isa.div (n.bits : Int) (8 : Int))) else (do pure (aw.bytes : Int)))
  let (ea_offset, segment, next_ip0, is_rip_relative, _) := (← Effective_Address d.address_size d.context d.mod d.rm disp8n d.ip)
  let old := (← rdW aw dst)
  let k := (← Read_Mask d.context.evex_aaa)
  let s1 := (← rdW aw src1)
  let effective_address := (Handle_RIP_Relative_Address d.address_size is_rip_relative ea_offset next_ip0)
  if (Logic.not (IsaEq.eq d.context.vex_pp (Isa.bv 2 0x1))) then
    Report_Invalid_Opcode
  else
    pure ()
  if (← cond_LockPrefix d.context) then Isa.raise 6
  if (← cond_ModeRealOrVirtual d.context) then Isa.raise 6
  if (← condW (permW n) d.context) then Isa.raise 6
  if (← cond_CR4_OSXSAVE_0 d.context) then Isa.raise 6
  if (← cond_XCR0_AVX_0 d.context) then Isa.raise 6
  if (← cond_CR0_TS_1 d.context) then Isa.raise 7
  let s2 := (← Vector_Mem_Read (aw.bits : Int) (n.bits : Int) (IsaEq.eq d.context.evex_b (Isa.bv 1 0x1)) segment effective_address)
  Next_IP_write next_ip0
  let result := (← permLm n (n.bits : Int) (aw.bits : Int) old k s1 s2 d.context d.mod)
  wrW aw dst result (Logic.or d.context.vex_prefix_present d.context.evex_prefix_present)

/-- The EVEX memory forms of `vperm n` at vector length `aw`. -/
def vpEvexMem : Width → AvxWidth → Bits → Bits → Decode → M Unit
  | .W8 => vpEvexMemB .W8
  | .W16 => vpEvexMemB .W16
  | .W32 => vpEvexMemD .W32
  | .W64 => vpEvexMemD .W64

/-- What EVEX `vperm n` with a memory source does after the read of `v`. -/
def vpEvexMemTail (n : Width) (aw : AvxWidth) (dst old a : Bits) (dc : Decode) (nip : BitVec 64) (v : Bits) :
    M Unit := do
  Next_IP_write ⟨64, nip⟩
  let r ← permLm n (n.bits : Int) (aw.bits : Int) old (Isa.All_Ones 64) a v dc.context dc.mod
  wrW aw dst r true
  unless (← Branch_Taken) do RIP_write (← Next_IP)

theorem vpEvexMemB_step (n : Width) (aw : AvxWidth) (d a : RegMm) (σ : St) (h : Inv σ) (hv : VexOn σ)
    (dc : Decode) (dst src1 : Bits) (hd : Isa.Unsigned dst = (d.num : Int)) (ha : Isa.Unsigned src1 = (a.num : Int))
    (md rm : Nat) (hmod : dc.mod = Isa.bv 2 md) (hrm : dc.rm = Isa.bv 3 rm) {ad : Width}
    (has : dc.address_size = ad.bits) (hpp : dc.context.vex_pp = Isa.bv 2 1) (hb : dc.context.evex_b = Isa.bv 1 0)
    (haaa : dc.context.evex_aaa = Isa.bv 3 0) (hl : dc.context.lock_prefix_present = false)
    (hw : dc.context.rex_w = Isa.bv 1 (permW n).toNat) (he : dc.context.evex_prefix_present = true)
    (ip addr nip : BitVec 64) (hip : dc.ip = ⟨64, ip⟩) {u : Bool}
    (hEA : EAIsNA (resetStep σ) (aw.bytes : Int) ad dc.context md rm ip nip nip addr u) :
    ∃ seg : Segment, NullData seg ∧
      (step (vpEvexMemB n aw dst src1 dc)).run σ =
        ((Logical_Mem_Read seg ⟨64, addr⟩ (aw.bits : Int)).run (resetStep σ)).bind
          fun r => (vpEvexMemTail n aw dst ⟨aw.bits, (σ.zmm d.fin).setWidth aw.bits⟩
            ⟨aw.bits, (σ.zmm a.fin).setWidth aw.bits⟩ dc nip r.1).run r.2 := by
  obtain ⟨ea, seg, rr, hE, hseg, hH⟩ := hEA
  refine ⟨seg, hseg, ?_⟩
  have hτ := Inv_resetStep σ h
  have hvτ : VexOn (resetStep σ) := hv
  obtain ⟨-, -, c3⟩ := sse_conds _ hτ dc.context
  obtain ⟨m1, m2, m3⟩ := vex_conds _ hτ hvτ dc.context
  simp only [step, vpEvexMemB, has, hmod, hrm, hip]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl, hE]
  simp only [Outcome.bind, hH, rdW_run aw _ hτ d dst hd, rdW_run aw _ hτ a src1 ha, haaa, Read_Mask_zero,
    perm_check _ hpp hb]
  simp only [Outcome.bind, run_bind, cond_LockPrefix_run, hl, m1, m2, m3, c3, condW_run _ _ _ hw,
    Bool.false_eq_true, ite_false, he, Logic.or_bool, Bool.or_true, Outcome.bind_assoc, vpEvexMemTail]
  rw [hmod]
  rfl

theorem vpEvexMemD_step (n : Width) (aw : AvxWidth) (d a : RegMm) (σ : St) (h : Inv σ) (hv : VexOn σ)
    (dc : Decode) (dst src1 : Bits) (hd : Isa.Unsigned dst = (d.num : Int)) (ha : Isa.Unsigned src1 = (a.num : Int))
    (md rm : Nat) (hmod : dc.mod = Isa.bv 2 md) (hrm : dc.rm = Isa.bv 3 rm) {ad : Width}
    (has : dc.address_size = ad.bits) (hpp : dc.context.vex_pp = Isa.bv 2 1) (hb : dc.context.evex_b = Isa.bv 1 0)
    (haaa : dc.context.evex_aaa = Isa.bv 3 0) (hl : dc.context.lock_prefix_present = false)
    (hw : dc.context.rex_w = Isa.bv 1 (permW n).toNat) (he : dc.context.evex_prefix_present = true)
    (ip addr nip : BitVec 64) (hip : dc.ip = ⟨64, ip⟩) {u : Bool}
    (hEA : EAIsNA (resetStep σ) (aw.bytes : Int) ad dc.context md rm ip nip nip addr u) :
    ∃ seg : Segment, NullData seg ∧
      (step (vpEvexMemD n aw dst src1 dc)).run σ =
        ((Vector_Mem_Read (aw.bits : Int) (n.bits : Int) false seg ⟨64, addr⟩).run (resetStep σ)).bind
          fun r => (vpEvexMemTail n aw dst ⟨aw.bits, (σ.zmm d.fin).setWidth aw.bits⟩
            ⟨aw.bits, (σ.zmm a.fin).setWidth aw.bits⟩ dc nip r.1).run r.2 := by
  obtain ⟨ea, seg, rr, hE, hseg, hH⟩ := hEA
  refine ⟨seg, hseg, ?_⟩
  have hτ := Inv_resetStep σ h
  have hvτ : VexOn (resetStep σ) := hv
  obtain ⟨-, -, c3⟩ := sse_conds _ hτ dc.context
  obtain ⟨m1, m2, m3⟩ := vex_conds _ hτ hvτ dc.context
  have hb1 : IsaEq.eq dc.context.evex_b (Isa.bv 1 1) = false := by rw [hb]; decide
  have hp1 : Logic.not (IsaEq.eq dc.context.vex_pp (Isa.bv 2 1)) = false := by rw [hpp]; decide
  simp only [step, vpEvexMemD, has, hmod, hrm, hip, hb1]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind, Bool.false_eq_true, ite_false, run_pure]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl, hE]
  simp only [Outcome.bind, hH, rdW_run aw _ hτ d dst hd, rdW_run aw _ hτ a src1 ha, haaa, Read_Mask_zero, hp1]
  simp only [Outcome.bind, run_bind, cond_LockPrefix_run, hl, m1, m2, m3, c3, condW_run _ _ _ hw,
    Bool.false_eq_true, ite_false, he, Logic.or_bool, Bool.or_true, Outcome.bind_assoc, vpEvexMemTail]
  rw [hmod]
  rfl

/-- The spec's EVEX `vperm n` with a memory source, up to the memory read, at every lane width. -/
theorem vpEvexMem_step (n : Width) (aw : AvxWidth) (d a : RegMm) (σ : St) (h : Inv σ) (hv : VexOn σ)
    (dc : Decode) (dst src1 : Bits) (hd : Isa.Unsigned dst = (d.num : Int)) (ha : Isa.Unsigned src1 = (a.num : Int))
    (md rm : Nat) (hmod : dc.mod = Isa.bv 2 md) (hrm : dc.rm = Isa.bv 3 rm) {ad : Width}
    (has : dc.address_size = ad.bits) (hpp : dc.context.vex_pp = Isa.bv 2 1) (hb : dc.context.evex_b = Isa.bv 1 0)
    (haaa : dc.context.evex_aaa = Isa.bv 3 0) (hl : dc.context.lock_prefix_present = false)
    (hw : dc.context.rex_w = Isa.bv 1 (permW n).toNat) (he : dc.context.evex_prefix_present = true)
    (ip addr nip : BitVec 64) (hip : dc.ip = ⟨64, ip⟩) {u : Bool}
    (hEA : EAIsNA (resetStep σ) (aw.bytes : Int) ad dc.context md rm ip nip nip addr u) :
    ∃ seg : Segment, NullData seg ∧
      (step (vpEvexMem n aw dst src1 dc)).run σ =
        ((Logical_Mem_Read seg ⟨64, addr⟩ (aw.bits : Int)).run (resetStep σ)).bind
          fun r => (vpEvexMemTail n aw dst ⟨aw.bits, (σ.zmm d.fin).setWidth aw.bits⟩
            ⟨aw.bits, (σ.zmm a.fin).setWidth aw.bits⟩ dc nip r.1).run r.2 := by
  cases n
  · exact vpEvexMemB_step .W8 aw d a σ h hv dc dst src1 hd ha md rm hmod hrm has hpp hb haaa hl hw he ip addr nip
      hip hEA
  · exact vpEvexMemB_step .W16 aw d a σ h hv dc dst src1 hd ha md rm hmod hrm has hpp hb haaa hl hw he ip addr nip
      hip hEA
  · obtain ⟨seg, hs, hst⟩ := vpEvexMemD_step .W32 aw d a σ h hv dc dst src1 hd ha md rm hmod hrm has hpp hb haaa
      hl hw he ip addr nip hip hEA
    refine ⟨seg, hs, ?_⟩
    rw [show vpEvexMem .W32 = vpEvexMemD .W32 from rfl, hst, unp_vmr .W32 (.inl rfl)]
  · obtain ⟨seg, hs, hst⟩ := vpEvexMemD_step .W64 aw d a σ h hv dc dst src1 hd ha md rm hmod hrm has hpp hb haaa
      hl hw he ip addr nip hip hEA
    refine ⟨seg, hs, ?_⟩
    rw [show vpEvexMem .W64 = vpEvexMemD .W64 from rfl, hst, unp_vmr .W64 (.inr rfl)]

theorem vpEvexMemTail_run (n : Width) (aw : AvxWidth) (hpw : permWidth n aw = true) (d : RegMm) (σ : St) (h : Inv σ)
    (hv : VexOn σ) (dst : Bits) (hd : Isa.Unsigned dst = (d.num : Int)) (dc : Decode) (nip : BitVec 64) (old : Bits)
    (x v : BitVec aw.bits) :
    (vpEvexMemTail n aw dst old ⟨aw.bits, x⟩ dc nip ⟨aw.bits, v⟩).run (resetStep σ) =
      .ok ((), vexPost d ((permN n.bits x v).setWidth 512) σ nip) := by
  simp only [vpEvexMemTail, run_bind, Outcome.bind, run_Next_IP_write, permLm_aw n aw hpw]
  rw [show ({ resetStep σ with nextIp := nip } : St) = popStart σ nip from rfl,
    wrW_run aw _ (popStart_inv σ _ h) hv d dst hd]
  simp only [Outcome.bind, run_Branch_Taken]
  rfl

theorem vpFormM_run (n : Width) (aw : AvxWidth) (hw : permWidth n aw = true) (dc : Decode) :
    FormName.run (vpFormM n aw) dc =
      vpEvexMem n aw ((dc.context.rex_r4 ++ dc.context.rex_r3) ++ dc.reg) (dc.context.evex_v4 ++ dc.context.vvvv) dc := by
  cases n <;> cases aw
  · exact (congrFun FormName.run_VPERMB_XMMu8_MASKmskw_XMMu8_MEMu8_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPERMB_YMMu8_MASKmskw_YMMu8_MEMu8_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPERMB_ZMMu8_MASKmskw_ZMMu8_MEMu8_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPERMW_XMMu16_MASKmskw_XMMu16_MEMu16_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPERMW_YMMu16_MASKmskw_YMMu16_MEMu16_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPERMW_ZMMu16_MASKmskw_ZMMu16_MEMu16_AVX512_MASK dc).trans rfl
  · exact absurd hw (by decide)
  · exact (congrFun FormName.run_VPERMD_YMMu32_MASKmskw_YMMu32_MEMu32_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPERMD_ZMMu32_MASKmskw_ZMMu32_MEMu32_AVX512_MASK dc).trans rfl
  · exact absurd hw (by decide)
  · exact (congrFun FormName.run_VPERMQ_YMMu64_MASKmskw_YMMu64_MEMu64_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPERMQ_ZMMu64_MASKmskw_ZMMu64_MEMu64_AVX512_MASK dc).trans rfl

/-- What `encode` gives for an EVEX `vperm n` with a memory source, at address size `ad` (a `67` at 32
bits). -/
theorem encode_vp_memEA {ad : Width} (had : AddrW ad) (n : Width) (aw : AvxWidth) (hpw : permWidth n aw = true)
    (d a : AvxReg aw) (m : AddrExpr) (hE : ¬ (n = .W32 ∧ aw = .W256 ∧ d.base.num < 16 ∧ a.base.num < 16))
    (choice : Nat) (val : Val) (e : Enc)
    (he : encode (.avx ad aw (.vperm n (.avx d) (.avx a) (.mem m))) choice val = some e) :
    e.form = vpFormM n aw ∧ EvexLayoutA e ∧ e.fields.asz = (ad == .W32) ∧ e.evexF.vvvv = a.base.num ∧
    e.evexF.pp = 1 ∧ e.fields.rexW = permW n ∧
    ∃ wide md rm b x tail, memFieldsN val wide aw.bytes m = some (md, rm, b, x, tail) ∧
      e.fields.modrm = some (md, d.base.num % 8, rm) ∧ e.fields.rexR = d.base.num / 8 ∧ e.fields.rexB = b ∧
      e.fields.rexX = x ∧ b ≤ 1 ∧ ∃ pre : List UInt8, pre.length = e.ipOffset ∧
        e.bytes = pre ++ tail ++ [] ∧ e.bytes.length ≤ 15 := by
  obtain ⟨r, hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  have hr' := vp_rows_mEA had n aw hpw d a hE m val r hr
  generalize (ad == .W32) = asz at hr' ⊢
  subst hr'
  obtain ⟨hf, hn⟩ := vpFormM_ok n aw hpw
  have hd := RegMm.num_lt32 d.base
  have ha := RegMm.num_lt32 a.base
  obtain ⟨hl, hasz⟩ := evexRow_layoutA _ _ _ _ _ asz e true hm hf.ok ha (by simp [Place.okE, Place.evexMem, hd]) rfl
    (by simp [hf.digits, hf.modrm, Place.shape, Place.evexMem, Covers])
    (fun _ => by simp [Place.kind, Place.evexMem, hf.memory])
  simp only [Row.encode, Row.withAsz, evexRow, hf.digits, List.nil_append, Place.evexMem, hn] at hm
  cases hmf : memFieldsN val wide aw.bytes m with
  | none => simp [List.foldlM, Place.apply, hmf] at hm
  | some t =>
    obtain ⟨md, rm, b, x, tail⟩ := t
    obtain ⟨mod', t', hmf', -, ht⟩ := memFieldsN_some val wide _ m md rm b x tail hmf
    obtain ⟨-, -, hb, -⟩ := memFields_bounds val wide m mod' rm b x t' hmf'
    simp only [List.foldlM, Place.apply, hmf, bind, Option.bind, pure, Option.getD_some, Option.getD_none,
      Fields.finish, Fields.rex?, hf.w] at hm
    simp only [Bool.false_eq_true, Bool.or_false, Bool.and_false, ite_false] at hm
    cases hm
    refine ⟨rfl, hl, hasz, rfl, by cases n <;> cases aw <;> rfl, rfl, wide, md, rm, b, x, tail, hmf, rfl, rfl, rfl,
      rfl, hb, _, rfl, by simp, ?_⟩
    unfold Fields.aszBytes
    split <;> simp [Fields.evexBytes] <;> omega

/-- Kraken's `vperm n` with a memory source matches Intel's spec in the shapes it encodes with EVEX,
for every memory operand in scope: both fault when the vector is not mapped, with no alignment
check; otherwise both permute. -/
theorem vp_mem_matchesEA {ad : Width} (had : AddrW ad) (n : Width) (aw : AvxWidth) (hpw : permWidth n aw = true)
    (d a : AvxReg aw) (m : AddrExpr) (hE : ¬ (n = .W32 ∧ aw = .W256 ∧ d.base.num < 16 ∧ a.base.num < 16)) :
    MatchesSDM (.avx ad aw (.vperm n (.avx d) (.avx a) (.mem m))) := by
  refine matches_of_faultEvexA _ _ (vp_feature n _ _ _)
    (fun p choice e he => (encode_vp_memEA had n aw hpw d a m hE choice _ e he).2.1)
    fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ hv => ⟨?_⟩
  obtain ⟨hform, -, hasz, hvv, hpp, hW, wide, md, rm, b, x, tail, hm, hrm, hR, hB, hX, hb1, pre, hpre, hbytes, h15⟩ :=
    encode_vp_memEA had n aw hpw d a m hE choice _ e he
  have ha32 := RegMm.num_lt32 a.base
  obtain ⟨dp, hdp, hEA⟩ := ea_mem_atNG σ hinv e p hplaced hrel _ wide _ m md rm b x tail hm _
    (by rw [← hB, ← hX]; exact MemCtx.ofEncEA e e.evexF p.lower.toBitVec σ.ds σ.cpuidApxF (hB ▸ hb1)) ad had pre []
    hbytes h15
  have hup : p.lower.toBitVec + BitVec.ofNat 64 (pre.length + tail.length) = p.upper.toBitVec := by
    rw [hplaced.len, hbytes]; simp
  rw [hup, hpre] at hEA
  generalize hdc : e.decodeEA e.evexF p.lower.toBitVec σ.ds σ.cpuidApxF = dc at hEA
  have hdst : Isa.Unsigned ((dc.context.rex_r4 ++ dc.context.rex_r3) ++ dc.reg) = (d.base.num : Int) := by
    subst hdc; simp only [Enc.decodeEA, Enc.decode, ctxEA, ctxE, hrm, hR, Option.getD_some, reg_eidx, eidx_unsigned]
  obtain ⟨seg, hseg, hstep⟩ := vpEvexMem_step n aw d.base a.base σ hinv hv dc
    ((dc.context.rex_r4 ++ dc.context.rex_r3) ++ dc.reg) (dc.context.evex_v4 ++ dc.context.vvvv) hdst
    (by subst hdc; simp only [Enc.decodeEA, ctxEA, ctxE, hvv]; exact vidx_unsigned _ ha32) md rm
    (by subst hdc; simp only [Enc.decodeEA, Enc.decode, hrm, Option.getD_some])
    (by subst hdc; simp only [Enc.decodeEA, Enc.decode, hrm, Option.getD_some])
    (by subst hdc; exact Enc.addressSize_eq e had hasz)
    (by subst hdc; simp only [Enc.decodeEA, ctxEA, ctxE, hpp]) (by subst hdc; rfl) (by subst hdc; rfl) (by subst hdc; rfl)
    (by subst hdc; simp only [Enc.decodeEA, ctxEA, ctxE, hW]) (by subst hdc; rfl) _ _ _ (by subst hdc; rfl) hEA
  rw [hrel.zmm, hrel.zmm, zmms_get, zmms_get] at hstep
  generalize hA : memAddrA ad s₀.regs.get64 p.upper.toBitVec m dp = A at hstep
  have hrun : Sdm.runAtEA e p.lower.toBitVec σ =
      (step (FormName.run e.form (e.decodeEA e.evexF p.lower.toBitVec σ.ds σ.cpuidApxF))).run σ := rfl
  rw [hform, vpFormM_run n aw hpw, hdc, hstep] at hrun
  have hK := interp_vperm_mem n ad d a m s₀ p dp hdp
  rw [hA] at hK
  cases hl : Mem.loadInt s₀.dmem A aw.bytes with
  | none =>
    refine ⟨False, false, fun _ => σ, fun _ => ⟨s₀, p.upper⟩, fun post => ?_, fun _ P => ?_, fun h => h.elim⟩
    · rw [hK]; simp [hl]
    · rw [hrun, Outcome.All_bind]
      exact Logical_Mem_Read_faultW aw ⟨s₀, p.lower⟩ _ (Inv_resetStep σ hinv) (Rel_resetStep _ σ hrel) seg hseg A _
        (by simp [hl])
  | some i =>
    generalize hw : permN n.bits (s₀.zmms.get a) (BitVec.ofInt aw.bits i) = w
    obtain ⟨hV, hk⟩ := zmms_set aw d w s₀.zmms
    have hr := vex_rel d w s₀ σ p.upper _ hinv hrel _ hV hk
    refine ⟨True, false, fun _ => vexPost d.base (w.setWidth 512) σ p.upper.toBitVec,
      fun _ => ⟨s₀.setAvxReg d w, p.upper⟩, fun post => ?_, fun hQ => absurd trivial hQ,
      fun _ => ⟨fun P => ?_, fun _ => ⟨hr.1, rfl, hr.2⟩⟩⟩
    · rw [hK]; simp [hl, Pick.all, hw]
    · rw [hrun]
      have hm' := Logical_Mem_Read_detW aw ⟨s₀, p.lower⟩ _ (Inv_resetStep σ hinv) (Rel_resetStep _ _ hrel) seg hseg
        A i hl
      have ht := vpEvexMemTail_run n aw hpw d.base σ hinv hv ((dc.context.rex_r4 ++ dc.context.rex_r3) ++ dc.reg)
        hdst dc p.upper.toBitVec ⟨aw.bits, s₀.zmms.get d⟩ (s₀.zmms.get a) (BitVec.ofInt aw.bits i)
      rw [hw] at ht
      exact (hm'.bind_det (Outcome.det_of_eq ht)).all P

/-! ## AVX2 `vpermd` (VEX, ymm registers 0 to 15) -/

theorem vpd_check (c : Instruction_Context) (hpp : c.vex_pp = Isa.bv 2 1) (hLL : c.vex_LL = Isa.bv 2 1) :
    Logic.not (Logic.and (IsaEq.eq c.vex_pp (Isa.bv 2 0x1)) (IsaEq.eq c.vex_LL (Isa.bv 2 0x1))) = false := by
  rw [hpp, hLL]; decide

/-- The VEX register form of `vpermd`. -/
def vpdRR (dst src1 src2 : Bits) (d : Decode) : M Unit := do
  let s1 := (← rdW .W256 src1)
  let s2 := (← rdW .W256 src2)
  if (Logic.not (Logic.and (IsaEq.eq d.context.vex_pp (Isa.bv 2 0x1)) (IsaEq.eq d.context.vex_LL (Isa.bv 2 0x1)))) then
    Report_Invalid_Opcode
  else
    pure ()
  if (← cond_LockPrefix d.context) then Isa.raise 6
  if (← cond_ModeRealOrVirtual d.context) then Isa.raise 6
  if (← cond_VEX_W_1 d.context) then Isa.raise 6
  if (← cond_CR4_OSXSAVE_0 d.context) then Isa.raise 6
  if (← cond_XCR0_AVX_0 d.context) then Isa.raise 6
  if (← cond_CR0_TS_1 d.context) then Isa.raise 7
  Next_IP_write d.ip
  let result := (← Instr_PERM_reg 32 256 s1 s2)
  wrW .W256 dst result true

theorem form_VPERMD_RR (d : Decode) : Form.VPERMD_YMMqq_YMMqq_YMMqq d =
    vpdRR ((d.context.rex_r4 ++ d.context.rex_r3) ++ d.reg) (d.context.evex_v4 ++ d.context.vvvv)
      (Calculate_RM d.mod d.rm d.context) d := rfl

theorem vpdRR_run (d a b : RegMm) (hd : d.num < 16) (ha : a.num < 16) (hb : b.num < 16)
    (σ : St) (h : Inv σ) (hv : VexOn σ) (dc : Decode)
    (h1 : dc.context.evex_v4 ++ dc.context.vvvv = xidx a.num) (h2 : Calculate_RM dc.mod dc.rm dc.context = xidx b.num)
    (hreg : dc.context.rex_r4 ++ dc.context.rex_r3 ++ dc.reg = xidx d.num)
    (hLL : dc.context.vex_LL = Isa.bv 2 1) (hpp : dc.context.vex_pp = Isa.bv 2 1) (hw : dc.context.rex_w = Isa.bv 1 0)
    (hl : dc.context.lock_prefix_present = false) (nip : BitVec 64) (hip : dc.ip = ⟨64, nip⟩) :
    (step (vpdRR ((dc.context.rex_r4 ++ dc.context.rex_r3) ++ dc.reg) (dc.context.evex_v4 ++ dc.context.vvvv)
        (Calculate_RM dc.mod dc.rm dc.context) dc)).run σ =
      .ok ((), vexPost d ((permN Width.W32.bits ((σ.zmm a.fin).setWidth 256)
        ((σ.zmm b.fin).setWidth 256)).setWidth 512) σ nip) := by
  have hτ := Inv_resetStep σ h
  have hvτ : VexOn (resetStep σ) := hv
  obtain ⟨-, -, c3⟩ := sse_conds _ hτ dc.context
  obtain ⟨m1, m2, m3⟩ := vex_conds _ hτ hvτ dc.context
  simp only [step, vpdRR, hip, h1, h2, hreg]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl]
  simp only [rdW_run .W256 _ hτ a _ (xidx_unsigned_nat _ ha), rdW_run .W256 _ hτ b _ (xidx_unsigned_nat _ hb),
    Outcome.bind, vpd_check _ hpp hLL]
  simp only [Outcome.bind, run_bind, cond_LockPrefix_run, hl, m1, m2, m3, c3, perm2_w1 _ hw,
    Bool.false_eq_true, ite_false, run_Next_IP_write]
  rw [show AvxWidth.bits .W256 = 256 from rfl, Instr_PERM_reg_ymm]
  simp only [Outcome.bind]
  rw [show ({ resetStep σ with nextIp := nip } : St) = popStart σ nip from rfl,
    wrW_run .W256 _ (popStart_inv σ _ h) hv d _ (xidx_unsigned_nat _ hd)]
  simp only [Outcome.bind, run_Branch_Taken]
  rfl

/-- The VEX memory form of `vpermd`. -/
def vpdMem (dst src1 : Bits) (d : Decode) : M Unit := do
  let (ea_offset, segment, next_ip0, is_rip_relative, _) := (← Effective_Address d.address_size d.context d.mod d.rm (1 : Int) d.ip)
  let s1 := (← rdW .W256 src1)
  let effective_address := (Handle_RIP_Relative_Address d.address_size is_rip_relative ea_offset next_ip0)
  if (Logic.not (Logic.and (IsaEq.eq d.context.vex_pp (Isa.bv 2 0x1)) (IsaEq.eq d.context.vex_LL (Isa.bv 2 0x1)))) then
    Report_Invalid_Opcode
  else
    pure ()
  if (← cond_LockPrefix d.context) then Isa.raise 6
  if (← cond_ModeRealOrVirtual d.context) then Isa.raise 6
  if (← cond_VEX_W_1 d.context) then Isa.raise 6
  if (← cond_CR4_OSXSAVE_0 d.context) then Isa.raise 6
  if (← cond_XCR0_AVX_0 d.context) then Isa.raise 6
  if (← cond_CR0_TS_1 d.context) then Isa.raise 7
  let s2 := (← Logical_Mem_Read segment effective_address (256 : Int))
  Next_IP_write next_ip0
  let result := (← Instr_PERM_reg 32 256 s1 s2)
  wrW .W256 dst result true

theorem form_VPERMD_MEM (d : Decode) : Form.VPERMD_YMMqq_YMMqq_MEMqq d =
    vpdMem ((d.context.rex_r4 ++ d.context.rex_r3) ++ d.reg) (d.context.evex_v4 ++ d.context.vvvv) d := rfl

/-- What VEX `vpermd` with a memory source does after the read of `v`. -/
def vpdMemTail (dst a : Bits) (nip : BitVec 64) (v : Bits) : M Unit := do
  Next_IP_write ⟨64, nip⟩
  let r ← Instr_PERM_reg 32 256 a v
  wrW .W256 dst r true
  unless (← Branch_Taken) do RIP_write (← Next_IP)

/-- The spec's VEX `vpermd` with a memory source, up to the memory read. -/
theorem vpdMem_step (a : RegMm) (ha : a.num < 16) (σ : St) (h : Inv σ) (hv : VexOn σ)
    (dc : Decode) (md rm : Nat) (hmod : dc.mod = Isa.bv 2 md) (hrm : dc.rm = Isa.bv 3 rm) {ad : Width}
    (has : dc.address_size = ad.bits) (h1 : dc.context.evex_v4 ++ dc.context.vvvv = xidx a.num)
    (hLL : dc.context.vex_LL = Isa.bv 2 1) (hpp : dc.context.vex_pp = Isa.bv 2 1) (hw : dc.context.rex_w = Isa.bv 1 0)
    (hl : dc.context.lock_prefix_present = false)
    (ip addr nip : BitVec 64) (hip : dc.ip = ⟨64, ip⟩) {u : Bool}
    (hEA : EAIsNA (resetStep σ) 1 ad dc.context md rm ip nip nip addr u) :
    ∃ seg : Segment, NullData seg ∧
      (step (vpdMem ((dc.context.rex_r4 ++ dc.context.rex_r3) ++ dc.reg) (dc.context.evex_v4 ++ dc.context.vvvv)
        dc)).run σ =
        ((Logical_Mem_Read seg ⟨64, addr⟩ (256 : Int)).run (resetStep σ)).bind fun r =>
          (vpdMemTail ((dc.context.rex_r4 ++ dc.context.rex_r3) ++ dc.reg)
            ⟨256, (σ.zmm a.fin).setWidth 256⟩ nip r.1).run r.2 := by
  obtain ⟨ea, seg, rr, hE, hseg, hH⟩ := hEA
  refine ⟨seg, hseg, ?_⟩
  have hτ := Inv_resetStep σ h
  have hvτ : VexOn (resetStep σ) := hv
  obtain ⟨-, -, c3⟩ := sse_conds _ hτ dc.context
  obtain ⟨m1, m2, m3⟩ := vex_conds _ hτ hvτ dc.context
  simp only [step, vpdMem, has, hmod, hrm, hip, h1]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl, hE]
  simp only [Outcome.bind, hH, rdW_run .W256 _ hτ a _ (xidx_unsigned_nat _ ha), vpd_check _ hpp hLL]
  simp only [Outcome.bind, run_bind, cond_LockPrefix_run, hl, m1, m2, m3, c3, perm2_w1 _ hw,
    Bool.false_eq_true, ite_false, Outcome.bind_assoc, vpdMemTail]
  rfl

theorem vpdMemTail_run (d : RegMm) (hd : d.num < 16) (σ : St) (h : Inv σ) (hv : VexOn σ)
    (dst : Bits) (hdst : dst = xidx d.num) (nip : BitVec 64) (x v : BitVec 256) :
    (vpdMemTail dst ⟨256, x⟩ nip ⟨256, v⟩).run (resetStep σ) =
      .ok ((), vexPost d ((permN Width.W32.bits x v).setWidth 512) σ nip) := by
  simp only [vpdMemTail, run_bind, Outcome.bind, run_Next_IP_write, Instr_PERM_reg_ymm]
  rw [show ({ resetStep σ with nextIp := nip } : St) = popStart σ nip from rfl,
    wrW_run .W256 _ (popStart_inv σ _ h) hv d dst (by rw [hdst]; exact xidx_unsigned_nat _ hd)]
  simp only [Outcome.bind, run_Branch_Taken]
  rfl

theorem vpdFormRR_ok : VexShufForm .VPERMD_YMMqq_YMMqq_YMMqq false := ⟨by decide, rfl, rfl, rfl, rfl, rfl⟩
theorem vpdFormM_ok : VexShufForm .VPERMD_YMMqq_YMMqq_MEMqq true := ⟨by decide, rfl, rfl, rfl, rfl, rfl⟩

/-- The rows of a register `vpermd` on ymm registers 0 to 15: the VEX row. -/
theorem vpd_rows_rr (d a b : RegMm) (h16 : d.num < 16 ∧ a.num < 16 ∧ b.num < 16) (val : Val) :
    rows (.avx .W64 .W256 (.vperm .W32 (.avx (.ymm d)) (.avx (.ymm a)) (.avx (.ymm b)))) val =
      [vexRow .VPERMD_YMMqq_YMMqq_YMMqq a.num [.reg d.num false false, .rmReg b.num false false]] := by
  rw [vp_rows .W32 .W256 rfl]
  exact avx3_rrV _ (.ymm d) (.ymm a) (.ymm b) rfl h16

/-- The rows of `vpermd` with a memory source and ymm registers 0 to 15: the VEX row. -/
theorem vpd_rows_m (d a : RegMm) (h16 : d.num < 16 ∧ a.num < 16) (m : AddrExpr) (val : Val) :
    rows (.avx .W64 .W256 (.vperm .W32 (.avx (.ymm d)) (.avx (.ymm a)) (.mem m))) val =
      [vexRow .VPERMD_YMMqq_YMMqq_MEMqq a.num [.reg d.num false false, .rmMem m]] := by
  rw [vp_rows .W32 .W256 rfl]
  exact avx3_mV _ (.ymm d) (.ymm a) m rfl h16

/-- The VEX memory shapes at address size `ad`: the VEX row, with a `67` at 32 bits. -/
theorem vpd_rows_mA {ad : Width} (had : AddrW ad) (d a : RegMm) (h16 : d.num < 16 ∧ a.num < 16) (m : AddrExpr)
    (val : Val) :
    ∀ q ∈ rows (.avx ad .W256 (.vperm .W32 (.avx (.ymm d)) (.avx (.ymm a)) (.mem m))) val,
      q = (vexRow .VPERMD_YMMqq_YMMqq_MEMqq a.num [.reg d.num false false, .rmMem m]).withAsz (ad == .W32) := by
  intro q hq
  rcases had with rfl | rfl
  · rw [rows_vp32, vpd_rows_m d a h16 m] at hq
    unfold rows32 at hq
    split at hq
    · simp only [List.map_cons, List.map_nil, List.mem_singleton] at hq; exact hq
    · cases hq
  · rw [vpd_rows_m d a h16 m, List.mem_singleton] at hq
    rw [hq]; rfl

/-- What `encode` gives for a VEX `vpermd` on registers: `src1` in `VEX.vvvv`. -/
theorem encode_vpd_rr (d a b : RegMm) (h16 : d.num < 16 ∧ a.num < 16 ∧ b.num < 16) (choice : Nat) (val : Val)
    (e : Enc) (he : encode (.avx .W64 .W256 (.vperm .W32 (.avx (.ymm d)) (.avx (.ymm a)) (.avx (.ymm b)))) choice val =
      some e) :
    e.form = .VPERMD_YMMqq_YMMqq_YMMqq ∧ VexLayout e ∧ e.bytes.length = e.ipOffset ∧ e.vexF.vvvv = a.num ∧
      e.vexF.L = 1 ∧ e.vexF.pp = 1 ∧ e.fields.rexW = false ∧ e.fields.modrm = some (3, d.num % 8, b.num % 8) ∧
      e.fields.rexR = d.num / 8 ∧ e.fields.rexB = b.num / 8 := by
  obtain ⟨r, hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  rw [vpd_rows_rr d a b h16, List.mem_singleton] at hr
  subst hr
  have hf := vpdFormRR_ok
  obtain ⟨hd, ha, hb⟩ := h16
  have hl := vexRow_layout _ _ _ _ _ e hm hf.ok ha (by simp [Place.ok, hd, hb]) rfl
    (by simp [hf.digits, hf.modrm, Place.shape, Covers]) (fun _ => by simp [Place.kind, hf.memory])
  simp only [Row.encode, vexRow, hf.digits, List.nil_append, List.foldlM, Place.apply, Option.getD_none,
    Fields.finish, Fields.rex?, hf.w0] at hm
  simp at hm
  subst hm
  exact ⟨rfl, hl, by simp [Fields.vexBytes], rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- What `encode` gives for a VEX `vpermd` with a memory source, at either address size. -/
theorem encode_vpd_mA {ad : Width} (had : AddrW ad) (d a : RegMm) (h16 : d.num < 16 ∧ a.num < 16) (m : AddrExpr)
    (choice : Nat) (val : Val) (e : Enc)
    (he : encode (.avx ad .W256 (.vperm .W32 (.avx (.ymm d)) (.avx (.ymm a)) (.mem m))) choice val = some e) :
    e.form = .VPERMD_YMMqq_YMMqq_MEMqq ∧ VexLayoutA e ∧ e.fields.asz = (ad == .W32) ∧ e.vexF.vvvv = a.num ∧
    e.vexF.L = 1 ∧ e.vexF.pp = 1 ∧ e.fields.rexW = false ∧
    ∃ wide md rm b x tail, memFields val wide m = some (md, rm, b, x, tail) ∧
      e.fields.modrm = some (md, d.num % 8, rm) ∧ e.fields.rexR = d.num / 8 ∧ e.fields.rexB = b ∧
      e.fields.rexX = x ∧ ∃ pre : List UInt8, pre.length = e.ipOffset ∧ e.bytes = pre ++ tail ++ [] ∧
      e.bytes.length ≤ 15 := by
  obtain ⟨rw', hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  have hr' := vpd_rows_mA had d a h16 m val rw' hr
  generalize (ad == .W32) = asz at hr' ⊢
  subst hr'
  have hf := vpdFormM_ok
  obtain ⟨hl, hasz⟩ := vexRow_layoutA _ _ _ _ _ asz e hm hf.ok h16.2 (by simp [Place.ok, h16.1]) rfl
    (by simp [hf.digits, hf.modrm, Place.shape, Covers]) (fun _ => by simp [Place.kind, hf.memory])
  simp only [Row.encode, Row.withAsz, vexRow, hf.digits, List.nil_append] at hm
  cases hmf : memFields val wide m with
  | none => simp [List.foldlM, Place.apply, hmf] at hm
  | some t =>
    obtain ⟨md, rm, b, x, tail⟩ := t
    have ht := (memFields_tail val wide m md rm b x tail hmf).1
    simp only [List.foldlM, Place.apply, hmf, bind, Option.bind, pure, Option.getD_some, Option.getD_none,
      Fields.finish, Fields.rex?] at hm
    simp only [Bool.false_eq_true, Bool.or_false, Bool.and_false, ite_false] at hm
    cases hm
    refine ⟨rfl, hl, hasz, rfl, rfl, rfl, rfl, wide, md, rm, b, x, tail, hmf, rfl, rfl, rfl, rfl, _, rfl, by simp, ?_⟩
    unfold Fields.vexBytes Fields.aszBytes
    split <;> split <;> simp <;> omega

/-- Kraken's `vpermd` on ymm registers 0 to 15 matches Intel's AVX2 form. -/
theorem vpd_rr_matches (d a b : RegMm) (h16 : d.num < 16 ∧ a.num < 16 ∧ b.num < 16) :
    MatchesSDM (.avx .W64 .W256 (.vperm .W32 (.avx (.ymm d)) (.avx (.ymm a)) (.avx (.ymm b)))) := by
  refine matches_of_stepVex _ _ (vp_feature .W32 _ _ _)
    (fun p choice e he => (encode_vpd_rr d a b h16 choice _ e he).2.1)
    fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ hv => ⟨?_⟩
  obtain ⟨hf, -, hlen, hvv, hL, hP, hW, hrm, hR, hB⟩ := encode_vpd_rr d a b h16 choice _ e he
  obtain ⟨hd, ha, hb⟩ := h16
  have hu : p.lower.toBitVec + BitVec.ofNat 64 e.ipOffset = p.upper.toBitVec := by rw [hplaced.len, hlen]
  have hstep := vpdRR_run d a b hd ha hb σ hinv hv (e.decodeV e.vexF p.lower.toBitVec σ.ds)
    (by simp only [Enc.decodeV, ctxV, ctx0, hvv]; exact vvvv_xidx _ ha)
    (by simp only [Enc.decodeV, Enc.decode, hrm, Option.getD_some]
        exact Calculate_RM_reg _ _ hb (by simp only [ctxV, hB]) rfl rfl)
    (by simp only [Enc.decodeV, Enc.decode, ctxV, ctx0, hrm, hR, Option.getD_some, xidx])
    (by simp only [Enc.decodeV, ctxV, hL]) (by simp only [Enc.decodeV, ctxV, hP])
    (by simp only [Enc.decodeV, ctxV, hW]; rfl) rfl p.upper.toBitVec (by rw [← hu]; rfl)
  rw [show (σ.zmm a.fin).setWidth 256 = s₀.zmms.get (.ymm a) by rw [hrel.zmm]; exact zmms_get .W256 (.ymm a) _,
    show (σ.zmm b.fin).setWidth 256 = s₀.zmms.get (.ymm b) by rw [hrel.zmm]; exact zmms_get .W256 (.ymm b) _] at hstep
  generalize hw : permN Width.W32.bits (s₀.zmms.get (.ymm a)) (s₀.zmms.get (.ymm b)) = w at hstep
  obtain ⟨hV, hk⟩ := zmms_set .W256 (.ymm d) w s₀.zmms
  have hr := vex_rel (.ymm d) w s₀ σ p.upper _ hinv hrel _ hV hk
  have hrun : Sdm.runAtV e p.lower.toBitVec σ = .ok ((), vexPost d (w.setWidth 512) σ p.upper.toBitVec) := by
    simp only [Sdm.runAtV, hf]
    rw [FormName.run_VPERMD_YMMqq_YMMqq_YMMqq, form_VPERMD_RR]; exact hstep
  refine ⟨false, fun _ => _, fun _ => _, ?_, fun _ => ⟨hr.1, rfl, hr.2⟩, fun post => ?_⟩
  · rw [hrun]; exact Outcome.picks_ok false fun _ => ((), vexPost d (w.setWidth 512) σ p.upper.toBitVec)
  · rw [interp_vperm_rr, hw]; exact Iff.rfl

/-- Kraken's `vpermd` with a memory source and ymm registers 0 to 15 matches Intel's AVX2 form, for
every memory operand in scope: both fault when the vector is not mapped, with no alignment check;
otherwise both permute. -/
theorem vpd_mem_matchesA {ad : Width} (had : AddrW ad) (d a : RegMm) (h16 : d.num < 16 ∧ a.num < 16) (m : AddrExpr) :
    MatchesSDM (.avx ad .W256 (.vperm .W32 (.avx (.ymm d)) (.avx (.ymm a)) (.mem m))) := by
  refine matches_of_faultVexA _ _ (vp_feature .W32 _ _ _)
    (fun p choice e he => (encode_vpd_mA had d a h16 m choice _ e he).2.1)
    fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ hv => ⟨?_⟩
  obtain ⟨hform, -, hasz, hvv, hL, hpp, hW, wide, md, rm, b, x, tail, hm, hrm, hR, hB, hX, pre, hpre, hbytes, h15⟩ :=
    encode_vpd_mA had d a h16 m choice _ e he
  obtain ⟨dp, hdp, hEA⟩ := ea_mem_atNG σ hinv e p hplaced hrel _ wide 1 m md rm b x tail
    (by rw [memFieldsN_one]; exact hm) _ (by rw [← hB, ← hX]; exact MemCtx.ofEncVA e e.vexF p.lower.toBitVec σ.ds) ad had
    pre [] hbytes h15
  have hup : p.lower.toBitVec + BitVec.ofNat 64 (pre.length + tail.length) = p.upper.toBitVec := by
    rw [hplaced.len, hbytes]; simp
  rw [hup, hpre] at hEA
  generalize hdc : e.decodeVA e.vexF p.lower.toBitVec σ.ds = dc at hEA
  have hreg : (dc.context.rex_r4 ++ dc.context.rex_r3) ++ dc.reg = xidx d.num := by
    subst hdc; simp only [Enc.decodeVA, Enc.decode, ctxVA, ctxV, ctx0, hrm, hR, Option.getD_some, xidx]
  obtain ⟨seg, hseg, hstep⟩ := vpdMem_step a h16.2 σ hinv hv dc md rm
    (by subst hdc; simp only [Enc.decodeVA, Enc.decode, hrm, Option.getD_some])
    (by subst hdc; simp only [Enc.decodeVA, Enc.decode, hrm, Option.getD_some])
    (by subst hdc; exact Enc.addressSize_eq e had hasz)
    (by subst hdc; simp only [Enc.decodeVA, ctxVA, ctxV, ctx0, hvv]; exact vvvv_xidx _ h16.2)
    (by subst hdc; simp only [Enc.decodeVA, ctxVA, ctxV, hL]) (by subst hdc; simp only [Enc.decodeVA, ctxVA, ctxV, hpp])
    (by subst hdc; simp only [Enc.decodeVA, ctxVA, ctxV, hW]; rfl) (by subst hdc; rfl)
    _ _ _ (by subst hdc; rfl) hEA
  rw [show (σ.zmm a.fin).setWidth 256 = s₀.zmms.get (.ymm a) by rw [hrel.zmm]; exact zmms_get .W256 (.ymm a) _] at hstep
  generalize hA : memAddrA ad s₀.regs.get64 p.upper.toBitVec m dp = A at hstep
  have hrun : Sdm.runAtVA e p.lower.toBitVec σ =
      (step (FormName.run e.form (e.decodeVA e.vexF p.lower.toBitVec σ.ds))).run σ := rfl
  rw [hform, FormName.run_VPERMD_YMMqq_YMMqq_MEMqq, form_VPERMD_MEM, hdc, hstep] at hrun
  have hK := interp_vperm_mem .W32 ad (.ymm d) (.ymm a) m s₀ p dp hdp
  rw [hA] at hK
  cases hl : Mem.loadInt s₀.dmem A 32 with
  | none =>
    refine ⟨False, false, fun _ => σ, fun _ => ⟨s₀, p.upper⟩, fun post => ?_, fun _ P => ?_, fun h => h.elim⟩
    · rw [hK]; simp [hl]
    · rw [hrun, Outcome.All_bind]
      exact Logical_Mem_Read_fault_aw .W256 ⟨s₀, p.lower⟩ _ (Inv_resetStep σ hinv) (Rel_resetStep _ σ hrel) seg hseg
        A hl _
  | some i =>
    generalize hw : permN Width.W32.bits (s₀.zmms.get (.ymm a)) (BitVec.ofInt 256 i) = w
    obtain ⟨hV, hk⟩ := zmms_set .W256 (.ymm d) w s₀.zmms
    have hr := vex_rel (.ymm d) w s₀ σ p.upper _ hinv hrel _ hV hk
    refine ⟨True, false, fun _ => vexPost d (w.setWidth 512) σ p.upper.toBitVec,
      fun _ => ⟨s₀.setAvxReg (.ymm d) w, p.upper⟩, fun post => ?_, fun hQ => absurd trivial hQ,
      fun _ => ⟨fun P => ?_, fun _ => ⟨hr.1, rfl, hr.2⟩⟩⟩
    · rw [hK]; simp [hl, Pick.all, hw]
    · rw [hrun]
      have hm' := Logical_Mem_Read_det_aw .W256 ⟨s₀, p.lower⟩ _ (Inv_resetStep σ hinv) (Rel_resetStep _ _ hrel) seg
        hseg A i hl
      have ht := vpdMemTail_run d h16.1 σ hinv hv ((dc.context.rex_r4 ++ dc.context.rex_r3) ++ dc.reg) hreg
        p.upper.toBitVec (s₀.zmms.get (.ymm a)) (BitVec.ofInt 256 i)
      rw [hw] at ht
      exact (hm'.bind_det (Outcome.det_of_eq ht)).all P

/-! ## Every shape -/

/-- Every `vperm n` that `Instr.proved` admits at a 64-bit address size: AVX2 `vpermd` on ymm registers
0 to 15, EVEX elsewhere, at the vector lengths `vperm n` has. -/
theorem vperm_proved (n : Width) (w : AvxWidth) (dst : AvxDst w) (a b : AvxRegOrMem w)
    (h : (permWidth n w && vpadddProved w dst a b) = true) :
    MatchesSDM (.avx .W64 w (.vperm n dst a b)) ∧ Placeable (.avx .W64 w (.vperm n dst a b)) := by
  rw [Bool.and_eq_true] at h
  obtain ⟨hpw, hp⟩ := h
  rcases dst with d | md <;> rcases a with x | ma <;> rcases b with y | mb <;>
    simp only [vpadddProved, Bool.false_eq_true] at hp
  · by_cases hV : n = .W32 ∧ w = .W256 ∧ d.base.num < 16 ∧ x.base.num < 16 ∧ y.base.num < 16
    · obtain ⟨rfl, rfl, h16⟩ := hV
      cases d; cases x; cases y
      exact ⟨vpd_rr_matches _ _ _ h16, placeable_of_one_row _ _ (vpd_rows_rr _ _ _ h16)⟩
    · exact ⟨vp_rr_matchesE n w hpw d x y hV, placeable_of_one_row _ _ (vp_rows_rrE n w hpw d x y hV)⟩
  · by_cases hV : n = .W32 ∧ w = .W256 ∧ d.base.num < 16 ∧ x.base.num < 16
    · obtain ⟨rfl, rfl, h16⟩ := hV
      cases d; cases x
      exact ⟨vpd_mem_matchesA (.inr rfl) _ _ h16 mb, placeable_of_one_row _ _ (vpd_rows_m _ _ h16 mb)⟩
    · exact ⟨vp_mem_matchesEA (.inr rfl) n w hpw d x mb hV, placeable_of_one_row _ _ (vp_rows_mE n w hpw d x hV mb)⟩

/-- `vperm n` at a 32-bit address size: with a memory source in scope there (`avxMem3?`), the rows at
64 bits with a `67`, VEX where it reaches and EVEX elsewhere; otherwise none. -/
theorem vperm32_proved (n : Width) (w : AvxWidth) (dst : AvxDst w) (a b : AvxRegOrMem w) :
    MatchesSDM (.avx .W32 w (.vperm n dst a b)) ∧ Placeable (.avx .W32 w (.vperm n dst a b)) := by
  refine avx32_of_mem _ (avxMem3? dst a b) (rows_vp32 n w dst a b) fun m hm hs => ?_
  rcases dst with d | md <;> rcases a with x | ma <;> rcases b with y | mb <;> cases hm
  cases hpw : permWidth n w
  · refine matches_of_no_rows _ fun val => ?_
    rw [rows_vp32, show rows (.avx .W64 w (.vperm n (.avx d) (.avx x) (.mem m))) val =
      vpermRows n w (.avx d) (.avx x) (.mem m) from rfl]
    simp only [vpermRows, hpw, Bool.false_eq_true, ↓reduceIte, rows32_nil]
  · by_cases hV : n = .W32 ∧ w = .W256 ∧ d.base.num < 16 ∧ x.base.num < 16
    · obtain ⟨rfl, rfl, h16⟩ := hV
      cases d; cases x
      exact ⟨vpd_mem_matchesA (.inl rfl) _ _ h16 m,
        placeable32_of_one_row _ m hs _ (rows_vp32 _ _ _ _ _) (vpd_rows_m _ _ h16 m)⟩
    · exact ⟨vp_mem_matchesEA (.inl rfl) n w hpw d x m hV,
        placeable32_of_one_row _ m hs _ (rows_vp32 n w _ _ _) (vp_rows_mE n w hpw d x hV m)⟩

end KrakenSDM.Spec
