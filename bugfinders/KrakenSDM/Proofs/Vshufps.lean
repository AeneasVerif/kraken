module

public import KrakenSDM.Coverage
public import KrakenSDM.Proofs.EvexPaddd

open Kraken.X64

/-!
# `vshufps`

Kraken's `vshufps dst, src1, src2, imm8` against the spec's VEX forms (`VEX.128/256.0F.WIG C6 /r ib`)
for `xmm0`–`xmm15` and `ymm0`–`ymm15`, and its EVEX forms (`EVEX.128/256/512.0F.W0 C6 /r ib`) in the
shapes VEX does not reach (zmm, or a register from 16 to 31; `avx3Rows`): `src1` in `VEX.vvvv` or
`EVEX.vvvv`, `src2` a register or any memory operand in scope. Although the spec types the elements
as `f32`, its `SHUFP` loop (`Instr_SHUFP_lanes`, and `Instr_SHUFP_lanes_m` under EVEX) is a pure
bit shuffle with no floating-point operation: within each 128-bit lane, dwords 0 and 1 of the
result are picked from `src1` and dwords 2 and 3 from `src2`, each by two bits of the immediate,
which is Kraken's `shuffleDwordPairs` (`Instr_SHUFP_lanes_run`, `Instr_SHUFP_lanes_m_ones`). Kraken
never masks: the EVEX forms run with `k0`. Both sides clear the destination above the vector
length; neither checks alignment, and both fault on an unmapped memory operand.
-/

@[expose] public section

namespace KrakenSDM.Spec

/-! ## The `SHUFP` loop -/

theorem forIn_yield_M {β : Type} (B : Int → β → M (ForInStep β)) (F : Nat → β → β) :
    ∀ (l : List Nat) (b : β), (∀ i ∈ l, ∀ s, B ((0 : Int) + (i : Int)) s = pure (.yield (F i s))) →
      forIn (m := M) (l.map (fun i : Nat => (0 : Int) + (i : Int))) b B = pure (l.foldl (fun s i => F i s) b)
  | [], b, _ => rfl
  | i :: l, b, h => by
    rw [List.map_cons, List.forIn_cons, List.foldl_cons, h i (by simp),
      ← forIn_yield_M B F l (F i b) (fun j hj => h j (by simp [hj]))]
    rfl

/-- Dword `j` of 128-bit lane `lane` of Kraken's `shuffleDwordPairs`. -/
def shufpsElem {w : Nat} (x y : BitVec w) (imm : BitVec 8) (lane j : Nat) : BitVec 32 :=
  if j < 2 then x.lane 32 (4 * lane + (imm.toNat >>> (2 * j)) % 4)
  else y.lane 32 (4 * lane + (imm.toNat >>> (2 * j)) % 4)

theorem slice_slice_lane {w : Nat} (x : BitVec w) (lane idx : Nat) (hidx : idx < 4) :
    Sliceable.slice (Sliceable.slice (⟨w, x⟩ : Bits) (((0 : Int) + (lane : Int)) * 128) 128) ((idx : Int) * 32) 32 =
      ⟨32, x.lane 32 (4 * lane + idx)⟩ := by
  simp only [Sliceable.slice_mk, BitVec.lane]
  rw [show (((0 : Int) + (lane : Int)) * 128).toNat = 128 * lane by omega,
    show ((idx : Int) * 32).toNat = 32 * idx by omega]
  congr 1
  apply BitVec.eq_of_getLsbD_eq; intro t ht
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
  have ht' : t < 32 := ht
  simp only [show Int.toNat 32 = 32 from rfl, show Int.toNat 128 = 128 from rfl, ht',
    show 32 * idx + t < 128 by omega, decide_true, Bool.true_and,
    show 128 * lane + (32 * idx + t) = 32 * (4 * lane + idx) + t by omega]
  simp [ht']

theorem imm_index (imm : BitVec 8) (lane j : Nat) (hj : j < 4) :
    Isa.Unsigned (Sliceable.slice (⟨8, imm⟩ : Bits) ((((0 : Int) + (j : Int) + ((0 : Int) + (lane : Int)) * 4) % 4) * 2) 2) =
      (((imm.toNat >>> (2 * j)) % 4 : Nat) : Int) := by
  simp only [Sliceable.slice_mk, Isa.Unsigned]
  rw [show ((((0 : Int) + (j : Int) + ((0 : Int) + (lane : Int)) * 4) % 4) * 2).toNat = 2 * j by omega]
  simp [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight]

/-- Dword `I` of 128-bit lane `lane`, as the spec's loop sets it. -/
def shufpE {w : Nat} (x y : BitVec w) (imm : BitVec 8) (lane : Nat) (I : Int) : Bits :=
  ⟨32, shufpsElem x y imm lane I.toNat⟩

/-- 128-bit lane `L` of the result, as the spec's inner loop builds it. -/
def shufpLane {w : Nat} (x y : BitVec w) (imm : BitVec 8) (L : Int) : Bits :=
  (List.range 4).foldl (fun s (i : Nat) => Isa.setSlice s (((0 : Int) + (i : Int)) * 32) 32 (shufpE x y imm L.toNat ((0 : Int) + (i : Int))))
    (Isa.Zero 128)

theorem shufpLane_bits {w : Nat} (x y : BitVec w) (imm : BitVec 8) (L : Nat) :
    ∃ u : BitVec 128, shufpLane x y imm (L : Int) = ⟨128, u⟩ ∧
      ∀ j, j < 128 → u.getLsbD j = (shufpsElem x y imm L (j / 32)).getLsbD (j % 32) := by
  obtain ⟨u, hu, hb⟩ := getLsbD_sliceFold 128 32 (by decide) 32 rfl (shufpE x y imm L) 4
  refine ⟨u, ?_, fun j hj => ?_⟩
  · rw [← hu]; simp only [shufpLane, Int.toNat_natCast]; rfl
  · rw [hb]
    simp only [hj, decide_true, Bool.true_and, shufpE, Int.toNat_natCast]
    simp [Nat.mod_lt j (show 0 < 32 by decide)]

theorem shufp_cond (i : Nat) (hi : i < 4) :
    IsaEq.eq (Sliceable.slice (Sliceable.slice ((0 : Int) + (i : Int)) 0 8) (2 - 1) 1) (Isa.bv 1 0) = decide (i < 2) := by
  obtain _|_|_|_|i := i <;> first | decide | omega

theorem M_lift_ok_bind {α β : Type} (a : α) (f : α → M β) : (liftM (Outcome.ok a) >>= f : M β) = f a := rfl

/-! ## Kraken's `shuffleDwordPairs`, dword by dword -/

theorem selectDword_lane {w : Nat} (a : BitVec w) (blk : Nat) (s : BitVec 2) :
    (a.lane 128 blk).selectDword s = a.lane 32 (4 * blk + s.toNat) := by
  have hs := s.isLt
  unfold BitVec.selectDword BitVec.toBitVec32x4
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have key : ∀ k < 4, ((a.lane 128 blk).extractLsb' (32 * k) 32).getLsbD i = (a.lane 32 (4 * blk + k)).getLsbD i := by
    intro k hk
    simp only [BitVec.lane, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
      show 32 * k + i < 128 by omega]
    congr 1; omega
  generalize s.toNat = n at hs ⊢
  match n, hs with
  | 0, _ => exact key 0 (by decide)
  | 1, _ => exact key 1 (by decide)
  | 2, _ => exact key 2 (by decide)
  | 3, _ => exact key 3 (by decide)

theorem getLsbD_ofBitVec32x4 (x0 x1 x2 x3 : BitVec 32) (k : Nat) (hk : k < 128) :
    (BitVec.ofBitVec32x4 (x0, x1, x2, x3)).getLsbD k =
      (match k / 32 with | 0 => x0 | 1 => x1 | 2 => x2 | _ => x3).getLsbD (k % 32) := by
  rw [ofBitVec32x4_eq]
  simp only [BitVec.getLsbD_append]
  by_cases h0 : k < 32
  · rw [show k / 32 = 0 by omega, Nat.mod_eq_of_lt h0]; simp [h0]
  by_cases h1 : k < 64
  · rw [show k / 32 = 1 by omega]; simp [h0, show k - 32 < 32 by omega]; congr 1; omega
  by_cases h2 : k < 96
  · rw [show k / 32 = 2 by omega]; simp [h0]
    rw [ite_eq_right (by omega), ite_eq_left (by omega)]; congr 1; omega
  · rw [show k / 32 = 3 by omega]; simp [h0]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]; congr 1; omega

theorem extract_imm (imm : BitVec 8) (d : Nat) : (imm.extractLsb' (2 * d) 2).toNat = (imm.toNat >>> (2 * d)) % 4 := by
  simp [BitVec.extractLsb'_toNat]

/-- #321's `shuffleDwordPairs` is the earlier per-dword form. -/
theorem shuffleDwordPairs_eq_lanes {w : Nat} (h : w % 128 = 0) (a b : BitVec w) (imm : BitVec 8) :
    a.shuffleDwordPairsN b imm = BitVec.ofLaneFn w 32 fun i =>
      let pick := 4 * (i / 4) + (imm.toNat >>> (2 * (i % 4))) % 4
      if i % 4 < 2 then a.lane 32 pick else b.lane 32 pick := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  unfold BitVec.shuffleDwordPairsN
  rw [BitVec.ofLaneFn, BitVec.ofLaneFn, getLsbD_laneFold w 128 (by decide), getLsbD_laneFold w 32 (by decide)]
  simp only [hj, decide_true, Bool.true_and, show j < 128 * (w / 128) by omega, show j < 32 * (w / 32) by omega]
  rw [getLsbD_ofBitVec32x4 _ _ _ _ _ (Nat.mod_lt _ (by decide))]
  have hd : j % 128 / 32 = j / 32 % 4 := by omega
  have hb : j / 32 / 4 = j / 128 := by omega
  have hm : j % 128 % 32 = j % 32 := by omega
  rw [hd, hm, hb]
  have : j / 32 % 4 < 4 := Nat.mod_lt _ (by decide)
  generalize j / 32 % 4 = d at this ⊢
  match d, this with
  | 0, _ => simp [selectDword_lane, extract_imm imm 0]
  | 1, _ => simp only [selectDword_lane]; rw [show (2:Nat) = 2 * 1 from rfl, extract_imm]; simp
  | 2, _ => simp only [selectDword_lane]; rw [show (4:Nat) = 2 * 2 from rfl, extract_imm]; simp
  | 3, _ => simp only [selectDword_lane]; rw [show (6:Nat) = 2 * 3 from rfl, extract_imm]; simp

/-- The spec's outer loop, once each lane is built, is Kraken's `shuffleDwordPairs`. -/
theorem shufp_fold (k : Nat) (x y : BitVec (k * 128)) (imm : BitVec 8) :
    (List.range k).foldl (fun s (lane : Nat) => Isa.setSlice s (((0 : Int) + (lane : Int)) * 128) 128
      (shufpLane x y imm ((0 : Int) + (lane : Int)))) (⟨k * 128, 0#(k * 128)⟩ : Bits) =
      ⟨k * 128, x.shuffleDwordPairsN y imm⟩ := by
  obtain ⟨v, hv, hb⟩ := getLsbD_sliceFold (k * 128) 128 (by decide) 128 rfl (shufpLane x y imm) k
  rw [hv]
  congr 1
  apply BitVec.eq_of_getLsbD_eq
  intro b hbk
  rw [hb]
  obtain ⟨u, hu, hub⟩ := shufpLane_bits x y imm (b / 128)
  rw [hu]
  simp only [hbk, show b < 128 * k by omega, decide_true, Bool.true_and, BitVec.setWidth_eq,
    hub (b % 128) (Nat.mod_lt _ (by decide))]
  rw [shuffleDwordPairs_eq_lanes (Nat.mul_mod_left k 128), BitVec.ofLaneFn,
    getLsbD_laneFold (k * 128) 32 (by decide)]
  simp only [hbk, show b < 32 * (k * 128 / 32) by omega, decide_true, Bool.true_and, shufpsElem]
  rw [show b % 128 / 32 = b / 32 % 4 by omega, show b / 32 / 4 = b / 128 by omega,
    show b % 128 % 32 = b % 32 by omega]


theorem Instr_SHUFP_lanes_run (σ : St) (k : Nat) (x y : BitVec (k * 128)) (imm : BitVec 8) :
    (Instr_SHUFP_lanes 32 ((k * 128 : Nat) : Int) ⟨k * 128, x⟩ ⟨k * 128, y⟩ ⟨8, imm⟩).run σ =
      .ok (⟨k * 128, x.shuffleDwordPairsN y imm⟩, σ) := by
  have hd : Isa.div ((k * 128 : Nat) : Int) 128 = .ok (k : Int) := by
    simp only [Isa.div]; rw [ite_eq_left (by omega)]; congr 1; omega
  have hd4 : Isa.div 128 32 = .ok 4 := rfl
  have hd2 : Isa.div 8 (Isa.Log2 4) = .ok 4 := rfl
  have hr : Isa.intRange 0 ((k : Int) - 1) = (List.range k).map (fun i : Nat => (0 : Int) + (i : Int)) := by
    simp only [Isa.intRange]; congr 2; omega
  have hr4 : Isa.intRange 0 ((4 : Int) - 1) = (List.range 4).map (fun i : Nat => (0 : Int) + (i : Int)) := rfl
  have hz : Isa.Zero ((k * 128 : Nat) : Int) = ⟨k * 128, 0#(k * 128)⟩ := by
    simp only [Isa.Zero, Int.toNat_natCast]; rfl
  simp only [Instr_SHUFP_lanes, run_bind, hd, hd4, run_lift_ok, Outcome.bind, hr, hr4, hz]
  rw [forIn_yield_M _ (fun lane s => Isa.setSlice s (((0 : Int) + (lane : Int)) * 128) 128
    (shufpLane x y imm ((0 : Int) + (lane : Int)))) _ _ ?outer]
  case outer =>
    intro lane _ s
    rw [forIn_yield_M _ (fun i s => Isa.setSlice s (((0 : Int) + (i : Int)) * 32) 32
      (shufpE x y imm lane ((0 : Int) + (i : Int)))) _ _ ?inner]
    case inner =>
      intro i hi s'
      simp only [List.mem_range] at hi
      have hm : Isa.mod ((0 : Int) + (i : Int) + ((0 : Int) + (lane : Int)) * 4) 4 =
          .ok (((0 : Int) + (i : Int) + ((0 : Int) + (lane : Int)) * 4) % 4) := by
        simp only [Isa.mod]; rw [ite_eq_left (by omega)]
      rw [hd2, M_lift_ok_bind, hm, M_lift_ok_bind, show Isa.Log2 4 = 2 from rfl, shufp_cond i hi, imm_index imm lane i hi,
        slice_slice_lane x _ _ (Nat.mod_lt _ (by decide)), slice_slice_lane y _ _ (Nat.mod_lt _ (by decide))]
      simp only [shufpE, shufpsElem, show ((0 : Int) + (i : Int)).toNat = i by omega]
      by_cases h2 : i < 2 <;> simp [h2]
    simp only [shufpLane, show ((0 : Int) + (lane : Int)).toNat = lane by omega]
    rfl
  simp only [run_pure, Outcome.bind, shufp_fold]

theorem Instr_SHUFP_lanes_m_ones (σ : St) (k : Nat) (hk : k ≤ 16) (old : Bits) (x y : BitVec (k * 128))
    (imm : BitVec 8) (c : Instruction_Context) (md : Bits) :
    (Instr_SHUFP_lanes_m 32 ((k * 128 : Nat) : Int) old (Isa.All_Ones 64) ⟨k * 128, x⟩ ⟨k * 128, y⟩ ⟨8, imm⟩ c md).run σ =
      .ok (⟨k * 128, x.shuffleDwordPairsN y imm⟩, σ) := by
  have hd : Isa.div ((k * 128 : Nat) : Int) 128 = .ok (k : Int) := by
    simp only [Isa.div]; rw [ite_eq_left (by omega)]; congr 1; omega
  have hd4 : Isa.div 128 32 = .ok 4 := rfl
  have hd2 : Isa.div 8 (Isa.Log2 4) = .ok 4 := rfl
  have hr : Isa.intRange 0 ((k : Int) - 1) = (List.range k).map (fun i : Nat => (0 : Int) + (i : Int)) := by
    simp only [Isa.intRange]; congr 2; omega
  have hr4 : Isa.intRange 0 ((4 : Int) - 1) = (List.range 4).map (fun i : Nat => (0 : Int) + (i : Int)) := rfl
  have hz : Isa.Zero ((k * 128 : Nat) : Int) = ⟨k * 128, 0#(k * 128)⟩ := by
    simp only [Isa.Zero, Int.toNat_natCast]; rfl
  simp only [Instr_SHUFP_lanes_m, run_bind, hd, hd4, run_lift_ok, Outcome.bind, hr, hr4, hz]
  rw [forIn_yield_M _ (fun lane s => Isa.setSlice s (((0 : Int) + (lane : Int)) * 128) 128
    (shufpLane x y imm ((0 : Int) + (lane : Int)))) _ _ ?outer]
  case outer =>
    intro lane hl s
    simp only [List.mem_range] at hl
    rw [forIn_yield_M _ (fun i s => Isa.setSlice s (((0 : Int) + (i : Int)) * 32) 32
      (shufpE x y imm lane ((0 : Int) + (i : Int)))) _ _ ?inner]
    case inner =>
      intro i hi s'
      simp only [List.mem_range] at hi
      have hm : Isa.mod ((0 : Int) + (i : Int) + ((0 : Int) + (lane : Int)) * 4) 4 =
          .ok (((0 : Int) + (i : Int) + ((0 : Int) + (lane : Int)) * 4) % 4) := by
        simp only [Isa.mod]; rw [ite_eq_left (by omega)]
      have hk1 : IsaEq.eq (Sliceable.slice (Isa.All_Ones 64) (((0 : Int) + (lane : Int)) * 4 + ((0 : Int) + (i : Int))) 1)
          (Isa.bv 1 1) = true := by
        rw [show ((0 : Int) + (lane : Int)) * 4 + ((0 : Int) + (i : Int)) = ((4 * lane + i : Nat) : Int) by omega,
          show ((1 : Int)) = ((1 : Nat) : Int) from rfl, slice_allOnes _ 1 (by omega)]
        decide
      rw [hk1]
      simp only [↓reduceIte]
      rw [hd2, M_lift_ok_bind, hm, M_lift_ok_bind, show Isa.Log2 4 = 2 from rfl, shufp_cond i hi,
        imm_index imm lane i hi, slice_slice_lane x _ _ (Nat.mod_lt _ (by decide)),
        slice_slice_lane y _ _ (Nat.mod_lt _ (by decide))]
      simp only [shufpE, shufpsElem, show ((0 : Int) + (i : Int)).toNat = i by omega]
      by_cases h2 : i < 2 <;> simp [h2]
    simp only [shufpLane, show ((0 : Int) + (lane : Int)).toNat = lane by omega]
    rfl
  simp only [run_pure, Outcome.bind, shufp_fold]

theorem Instr_SHUFP_lanes_m_aw (aw : AvxWidth) (σ : St) (old : Bits) (x y : BitVec aw.bits) (imm : BitVec 8)
    (c : Instruction_Context) (md : Bits) :
    (Instr_SHUFP_lanes_m 32 (aw.bits : Int) old (Isa.All_Ones 64) ⟨aw.bits, x⟩ ⟨aw.bits, y⟩ ⟨8, imm⟩ c md).run σ =
      .ok (⟨aw.bits, x.shuffleDwordPairs y imm⟩, σ) := by
  rw [shuffleDwordPairs_eq_N]
  cases aw
  · exact Instr_SHUFP_lanes_m_ones σ 1 (by decide) old x y imm c md
  · exact Instr_SHUFP_lanes_m_ones σ 2 (by decide) old x y imm c md
  · exact Instr_SHUFP_lanes_m_ones σ 4 (by decide) old x y imm c md

/-! ## Memory reads -/

theorem Vector_Mem_Read_run (aw : AvxWidth) (σ : St) (seg : Segment) (a : BitVec 64) :
    (Vector_Mem_Read (aw.bits : Int) 32 false seg ⟨64, a⟩).run σ =
      ((Logical_Mem_Read seg ⟨64, a⟩ ((aw.bytes : Nat) * 8)).run σ).bind fun p => .ok p := by
  cases aw <;> rfl

theorem Vector_Mem_Read_det (aw : AvxWidth) (st : MachineState) (σ : St) (h : Inv σ) (hr : Rel st σ) (seg : Segment)
    (hseg : NullData seg) (a : BitVec 64) (i : Int) (hload : Mem.loadInt st.data.dmem a aw.bytes = some i) :
    ((Vector_Mem_Read (aw.bits : Int) 32 false seg ⟨64, a⟩).run σ).Det (⟨aw.bits, BitVec.ofInt aw.bits i⟩, σ) := by
  have hn0 : 0 < aw.bytes := by cases aw <;> decide
  obtain ⟨hl0, hln⟩ := low_of_load _ hr.memLow a aw.bytes hn0 i hload
  rw [← hr.mem] at hload
  have hd := Logical_Mem_Read_det_sz σ h seg hseg a aw.bytes hn0 (by cases aw <;> decide) .Memory_Read
    (by decide) i hload hl0 hln
  have hb : 8 * aw.bytes = aw.bits := by cases aw <;> rfl
  rw [hb] at hd
  rw [Vector_Mem_Read_run]
  exact hd.bind_det (Outcome.det_of_eq rfl)

theorem Vector_Mem_Read_fault (aw : AvxWidth) (st : MachineState) (σ : St) (h : Inv σ) (hr : Rel st σ) (seg : Segment)
    (hseg : NullData seg) (a : BitVec 64) (hload : Mem.loadInt st.data.dmem a aw.bytes = none) (P : Bits × St → Prop) :
    ¬ ((Vector_Mem_Read (aw.bits : Int) 32 false seg ⟨64, a⟩).run σ).All P := by
  have hn0 : 0 < aw.bytes := by cases aw <;> decide
  rw [Vector_Mem_Read_run, Outcome.All_bind]
  exact Logical_Mem_Read_fault σ h seg hseg a aw.bytes hn0 _ (hr.mem ▸ hload) _

/-! ## EVEX forms -/

/-- Whether `vshufps` has a VEX form at vector length `aw` (`Avx3Forms.vshufps`). -/
def shufpsVex : AvxWidth → Bool
  | .W512 => false
  | _ => true

/-- The register-to-register EVEX `vshufps` forms. -/
def shufpsRR (aw : AvxWidth) (dst src1 src2 : Bits) (d : Decode) : M Unit := do
  let old := (← rdW aw dst)
  let k := (← Read_Mask d.context.evex_aaa)
  let s1 := (← rdW aw src1)
  let s2 := (← rdW aw src2)
  let imm8 := (← Mem_Fetch d.ip (8 : Int))
  if (Logic.not (Logic.and (IsaEq.eq d.context.vex_pp (Isa.bv 2 0x0)) (IsaEq.eq d.context.evex_b (Isa.bv 1 0x0)))) then
    Report_Invalid_Opcode
  else
    pure ()
  if (← cond_LockPrefix d.context) then Isa.raise 6
  if (← cond_ModeRealOrVirtual d.context) then Isa.raise 6
  if (← cond_VEX_W_1 d.context) then Isa.raise 6
  if (← cond_CR4_OSXSAVE_0 d.context) then Isa.raise 6
  if (← cond_XCR0_AVX_0 d.context) then Isa.raise 6
  if (← cond_CR0_TS_1 d.context) then Isa.raise 7
  Next_IP_write (d.ip + (1 : Int))
  let result := (← Instr_SHUFP_lanes_m 32 (aw.bits : Int) old k s1 s2 imm8 d.context d.mod)
  wrW aw dst result (Logic.or d.context.vex_prefix_present d.context.evex_prefix_present)

theorem form_VSHUFPS_XMM_XMM (d : Decode) : Form.VSHUFPS_XMMf32_MASKmskw_XMMf32_XMMf32_IMM8_AVX512_MASK d =
    shufpsRR .W128 ((d.context.rex_r4 ++ d.context.rex_r3) ++ d.reg) (d.context.evex_v4 ++ d.context.vvvv)
      (Calculate_RM d.mod d.rm d.context) d := rfl
theorem form_VSHUFPS_YMM_YMM (d : Decode) : Form.VSHUFPS_YMMf32_MASKmskw_YMMf32_YMMf32_IMM8_AVX512_MASK d =
    shufpsRR .W256 ((d.context.rex_r4 ++ d.context.rex_r3) ++ d.reg) (d.context.evex_v4 ++ d.context.vvvv)
      (Calculate_RM d.mod d.rm d.context) d := rfl
theorem form_VSHUFPS_ZMM_ZMM (d : Decode) : Form.VSHUFPS_ZMMf32_MASKmskw_ZMMf32_ZMMf32_IMM8_AVX512_MASK d =
    shufpsRR .W512 ((d.context.rex_r4 ++ d.context.rex_r3) ++ d.reg) (d.context.evex_v4 ++ d.context.vvvv)
      (Calculate_RM d.mod d.rm d.context) d := rfl

theorem shufps_check (c : Instruction_Context) (hpp : c.vex_pp = Isa.bv 2 0) (hb : c.evex_b = Isa.bv 1 0) :
    (Logic.not (Logic.and (IsaEq.eq c.vex_pp (Isa.bv 2 0x0)) (IsaEq.eq c.evex_b (Isa.bv 1 0x0)))) = false := by
  rw [hpp, hb]; decide

/-- The spec's register-to-register EVEX `vshufps`. -/
theorem shufpsRR_run (aw : AvxWidth) (d a b : RegMm) (σ : St) (h : Inv σ) (hv : VexOn σ) (dc : Decode)
    (dst src1 src2 : Bits) (hd : Isa.Unsigned dst = (d.num : Int)) (ha : Isa.Unsigned src1 = (a.num : Int))
    (hb2 : Isa.Unsigned src2 = (b.num : Int)) (hpp : dc.context.vex_pp = Isa.bv 2 0)
    (hb : dc.context.evex_b = Isa.bv 1 0) (haaa : dc.context.evex_aaa = Isa.bv 3 0)
    (hl : dc.context.lock_prefix_present = false) (hw : dc.context.rex_w = Isa.bv 1 0)
    (he : dc.context.evex_prefix_present = true) (ip : BitVec 64) (hip : dc.ip = ⟨64, ip⟩) (x : BitVec 8)
    (hfetch : (Mem_Fetch ⟨64, ip⟩ 8).run (resetStep σ) = .ok (⟨8, x⟩, resetStep σ)) :
    (step (shufpsRR aw dst src1 src2 dc)).run σ =
      .ok ((), vexPost d ((((σ.zmm a.fin).setWidth aw.bits).shuffleDwordPairs ((σ.zmm b.fin).setWidth aw.bits)
        x).setWidth 512) σ (ip + 1#64)) := by
  have hτ := Inv_resetStep σ h
  have hvτ : VexOn (resetStep σ) := hv
  obtain ⟨-, -, c3⟩ := sse_conds _ hτ dc.context
  obtain ⟨m1, m2, m3⟩ := vex_conds _ hτ hvτ dc.context
  have hip1 : (⟨64, ip⟩ : Bits) + (1 : Int) = ⟨64, ip + 1#64⟩ := rfl
  simp only [step, shufpsRR, hip, hip1]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl]
  simp only [rdW_run aw _ hτ d dst hd, rdW_run aw _ hτ a src1 ha, rdW_run aw _ hτ b src2 hb2, Outcome.bind, haaa,
    Read_Mask_zero, hfetch, shufps_check _ hpp hb]
  simp only [Outcome.bind, run_bind, cond_LockPrefix_run, hl, m1, m2, m3, c3, cond_VEX_W_1_run _ _ hw,
    Bool.false_eq_true, ite_false, run_Next_IP_write, he, Logic.or_bool, Bool.or_true]
  rw [Instr_SHUFP_lanes_m_aw]
  simp only [Outcome.bind]
  rw [show ({ resetStep σ with nextIp := ip + 1#64 } : St) = popStart σ (ip + 1#64) from rfl,
    wrW_run aw _ (popStart_inv σ _ h) hv d dst hd]
  simp only [Outcome.bind, run_Branch_Taken]
  rfl

/-- `vshufps`'s EVEX register form at vector length `aw`. -/
def shufpsFormRR (aw : AvxWidth) : FormName := Avx3Forms.vshufps.evexRR aw

theorem shufpsFormRR_ok (aw : AvxWidth) : EvexMovForm (shufpsFormRR aw) false := by
  cases aw <;> exact ⟨by decide, rfl, rfl, rfl, rfl⟩

theorem shufpsFormRR_run (aw : AvxWidth) (dc : Decode) : FormName.run (shufpsFormRR aw) dc =
    shufpsRR aw ((dc.context.rex_r4 ++ dc.context.rex_r3) ++ dc.reg) (dc.context.evex_v4 ++ dc.context.vvvv)
      (Calculate_RM dc.mod dc.rm dc.context) dc := by
  cases aw
  · exact (congrFun FormName.run_VSHUFPS_XMMf32_MASKmskw_XMMf32_XMMf32_IMM8_AVX512_MASK dc).trans
      (form_VSHUFPS_XMM_XMM dc)
  · exact (congrFun FormName.run_VSHUFPS_YMMf32_MASKmskw_YMMf32_YMMf32_IMM8_AVX512_MASK dc).trans
      (form_VSHUFPS_YMM_YMM dc)
  · exact (congrFun FormName.run_VSHUFPS_ZMMf32_MASKmskw_ZMMf32_ZMMf32_IMM8_AVX512_MASK dc).trans
      (form_VSHUFPS_ZMM_ZMM dc)

/-- The rows of an EVEX register `vshufps` (where VEX does not reach). -/
theorem rows_shufps_rrE (aw : AvxWidth) (d a b : AvxReg aw) (c : ConstExpr)
    (hE : ¬ (shufpsVex aw = true ∧ d.base.num < 16 ∧ a.base.num < 16 ∧ b.base.num < 16)) (val : Val) :
    rows (.avx .W64 aw (.vshufps (.avx d) (.avx a) (.avx b) c)) val = match imm8Place val c with
      | some q => [evexRow (shufpsFormRR aw) a.base.num ([.reg d.base.num false false, .rmReg b.base.num false false] ++ [q])]
      | none => [] := by
  show vshufpsRows val aw (.avx d) (.avx a) (.avx b) c = _
  simp only [vshufpsRows]
  cases imm8Place val c with
  | none => rfl
  | some q =>
    cases aw <;> simp only [shufpsVex, true_and] at hE <;>
      simp only [avx3Rows, Avx3Forms.vshufps, shufpsFormRR, hE, ↓reduceIte]

/-- What `encode` gives for an EVEX register `vshufps`: `src1` in `EVEX.vvvv`, the immediate byte last. -/
theorem encode_shufps_rrE (aw : AvxWidth) (d a b : AvxReg aw) (c : ConstExpr)
    (hE : ¬ (shufpsVex aw = true ∧ d.base.num < 16 ∧ a.base.num < 16 ∧ b.base.num < 16)) (choice : Nat) (val : Val)
    (e : Enc) (he : encode (.avx .W64 aw (.vshufps (.avx d) (.avx a) (.avx b) c)) choice val = some e) :
    ∃ v, val c = v ∧ e.form = shufpsFormRR aw ∧ EvexLayout e ∧ e.evexF.vvvv = a.base.num ∧
      e.fields.rexW = false ∧ e.fields.rexX = 0 ∧ e.fields.modrm = some (3, d.base.num % 8, b.base.num % 8) ∧
      e.fields.rexR = d.base.num / 8 ∧ e.fields.rexB = b.base.num / 8 ∧
      e.bytes.drop e.ipOffset = leBytes 1 (v.toInt % 256).toNat ∧ e.bytes.length ≤ 15 ∧
      e.ipOffset ≤ e.bytes.length ∧ e.evexF.pp = 0 := by
  obtain ⟨r, hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  rw [rows_shufps_rrE aw d a b c hE] at hr
  cases hi : imm8Place val c with
  | none => simp [hi] at hr
  | some i =>
  obtain ⟨v, hv, rfl⟩ := imm8Place_some val c i hi
  simp only [hi, List.mem_singleton] at hr
  subst hr
  have hf := shufpsFormRR_ok aw
  have hd := RegMm.num_lt32 d.base
  have ha := RegMm.num_lt32 a.base
  have hb := RegMm.num_lt32 b.base
  have hl := evexRow_layout _ _ _ _ _ e false hm hf.ok ha (by simp [Place.okE, hd, hb]) rfl
    (by simp [hf.digits, hf.modrm, Place.shape, Covers]) (fun _ => by simp [Place.kind, hf.memory])
  simp only [Row.encode, evexRow, hf.digits, List.nil_append, List.cons_append, List.foldlM, Place.apply,
    Option.getD_none, Fields.finish, Fields.rex?, hf.w0] at hm
  simp at hm
  subst hm
  refine ⟨v, hv, rfl, hl, rfl, rfl, rfl, rfl, rfl, rfl, by simp, ?_, by simp, by cases aw <;> rfl⟩
  simp [Fields.evexBytes, leBytes]

/-- Kraken's `vshufps` on registers. -/
theorem interp_shufps_rr [Labels] {aw : AvxWidth} (d a b : AvxReg aw) (c : ConstExpr) (st : MachineData)
    (p : Std.Rco Int64) {v : Int64} (hv : c.interp! p = v) (post : MachineState → Prop) :
    (Kraken.run (.avx .W64 aw (.vshufps (.avx d) (.avx a) (.avx b) c)) st p).All post ↔
      post ⟨st.setAvxReg d ((st.zmms.get a).shuffleDwordPairs (st.zmms.get b) (v.toBitVec.take 8)), p.upper⟩ := by
  rw [← hv]; exact Iff.rfl

/-- Kraken's `vshufps` on registers matches Intel's spec's EVEX form, in the shapes VEX does not reach
(every vector length, all 32 registers) and for any constant that fits a byte. -/
theorem shufps_rr_matchesE (aw : AvxWidth) (d a b : AvxReg aw) (c : ConstExpr)
    (hE : ¬ (shufpsVex aw = true ∧ d.base.num < 16 ∧ a.base.num < 16 ∧ b.base.num < 16)) :
    MatchesSDM (.avx .W64 aw (.vshufps (.avx d) (.avx a) (.avx b) c)) := by
  refine matches_of_stepEvex _ _ (vex_feature _ rfl)
    (fun p choice e he => by obtain ⟨-, -, -, hl, -⟩ := encode_shufps_rrE aw d a b c hE choice _ e he; exact hl)
    fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ hv => ⟨?_⟩
  obtain ⟨v, hval, hf, -, hvv, hW, hX, hrm, hR, hB, hdrop, h15, hle, hpp⟩ := encode_shufps_rrE aw d a b c hE choice _ e he
  have hd := RegMm.num_lt32 d.base
  have ha := RegMm.num_lt32 a.base
  have hb := RegMm.num_lt32 b.base
  have hp' : Placed e p (resetStep σ) := ⟨hplaced.1, hplaced.2, hplaced.3⟩
  obtain ⟨hfe, hup⟩ := fetch_imm e p _ (Inv_resetStep σ hinv) hp' hrel.pc _ 1 8 hdrop (by simp [leBytes]) rfl h15 hle
  generalize hdc : e.decodeE e.evexF p.lower.toBitVec σ.ds σ.cpuidApxF = dc
  have hstep := shufpsRR_run aw d.base a.base b.base σ hinv hv dc
    ((dc.context.rex_r4 ++ dc.context.rex_r3) ++ dc.reg) (dc.context.evex_v4 ++ dc.context.vvvv)
    (Calculate_RM dc.mod dc.rm dc.context) (by subst hdc; simp only [Enc.decodeE, Enc.decode, ctxE, hrm, hR, Option.getD_some, reg_eidx, eidx_unsigned])
    (by subst hdc; simp only [Enc.decodeE, ctxE, hvv]; exact vidx_unsigned _ ha)
    (by subst hdc; simp only [Enc.decodeE, Enc.decode, hrm, Option.getD_some]
        rw [Calculate_RM_evex _ _ hb (by simp only [ctxE, hB]) (by simp only [ctxE, hX, hB, Nat.zero_add,
          Nat.div_div_eq_div_mul]) rfl, eidx_unsigned])
    (by subst hdc; simp only [Enc.decodeE, ctxE, hpp]) (by subst hdc; rfl) (by subst hdc; rfl) (by subst hdc; rfl)
    (by subst hdc; simp only [Enc.decodeE, ctxE, hW]; rfl) (by subst hdc; rfl) _ (by subst hdc; rfl) _ hfe
  rw [imm8_take, ← hup, hrel.zmm, hrel.zmm, zmms_get, zmms_get] at hstep
  generalize hw : (s₀.zmms.get a).shuffleDwordPairs (s₀.zmms.get b) (v.toBitVec.take 8) = w at hstep
  obtain ⟨hV, hk⟩ := zmms_set aw d w s₀.zmms
  have hr := vex_rel d w s₀ σ p.upper _ hinv hrel _ hV hk
  have hrun : Sdm.runAtE e p.lower.toBitVec σ = .ok ((), vexPost d.base (w.setWidth 512) σ p.upper.toBitVec) := by
    simp only [Sdm.runAtE, hf, shufpsFormRR_run, hdc]; exact hstep
  refine ⟨false, fun _ => _, fun _ => _, ?_, fun _ => ⟨hr.1, rfl, hr.2⟩, fun post => ?_⟩
  · rw [hrun]; exact Outcome.picks_ok false fun _ => ((), vexPost d.base (w.setWidth 512) σ p.upper.toBitVec)
  · rw [interp_shufps_rr (hv := hval), hw] <;> exact Iff.rfl

theorem shufps_rr_placeableE (aw : AvxWidth) (d a b : AvxReg aw) (c : ConstExpr)
    (hE : ¬ (shufpsVex aw = true ∧ d.base.num < 16 ∧ a.base.num < 16 ∧ b.base.num < 16)) :
    Placeable (.avx .W64 aw (.vshufps (.avx d) (.avx a) (.avx b) c)) :=
  evexImm_placeable _ c (shufpsFormRR aw) a.base.num [.reg d.base.num false false, .rmReg b.base.num false false]
    (rows_shufps_rrE aw d a b c hE)

/-- The EVEX `vshufps` forms with a memory source. -/
def shufpsMem (aw : AvxWidth) (dst src1 : Bits) (d : Decode) : M Unit := do
  let disp8n := (← if (IsaEq.eq d.context.evex_b (Isa.bv 1 0x1)) then (do pure (← Isa.div (32 : Int) (8 : Int))) else (do pure (aw.bytes : Int)))
  let (ea_offset, segment, next_ip0, is_rip_relative, _) := (← Effective_Address d.address_size d.context d.mod d.rm disp8n d.ip)
  let old := (← rdW aw dst)
  let k := (← Read_Mask d.context.evex_aaa)
  let s1 := (← rdW aw src1)
  let imm8 := (← Mem_Fetch next_ip0 (8 : Int))
  let effective_address := (Handle_RIP_Relative_Address d.address_size is_rip_relative ea_offset (next_ip0 + (1 : Int)))
  if (Logic.not (IsaEq.eq d.context.vex_pp (Isa.bv 2 0x0))) then
    Report_Invalid_Opcode
  else
    pure ()
  if (← cond_LockPrefix d.context) then Isa.raise 6
  if (← cond_ModeRealOrVirtual d.context) then Isa.raise 6
  if (← cond_VEX_W_1 d.context) then Isa.raise 6
  if (← cond_CR4_OSXSAVE_0 d.context) then Isa.raise 6
  if (← cond_XCR0_AVX_0 d.context) then Isa.raise 6
  if (← cond_CR0_TS_1 d.context) then Isa.raise 7
  let s2 := (← Vector_Mem_Read (aw.bits : Int) 32 (IsaEq.eq d.context.evex_b (Isa.bv 1 0x1)) segment effective_address)
  Next_IP_write (next_ip0 + (1 : Int))
  let result := (← Instr_SHUFP_lanes_m 32 (aw.bits : Int) old k s1 s2 imm8 d.context d.mod)
  wrW aw dst result (Logic.or d.context.vex_prefix_present d.context.evex_prefix_present)

theorem form_VSHUFPS_XMM_MEM (d : Decode) : Form.VSHUFPS_XMMf32_MASKmskw_XMMf32_MEMf32_IMM8_AVX512_MASK d =
    shufpsMem .W128 ((d.context.rex_r4 ++ d.context.rex_r3) ++ d.reg) (d.context.evex_v4 ++ d.context.vvvv) d := rfl
theorem form_VSHUFPS_YMM_MEM (d : Decode) : Form.VSHUFPS_YMMf32_MASKmskw_YMMf32_MEMf32_IMM8_AVX512_MASK d =
    shufpsMem .W256 ((d.context.rex_r4 ++ d.context.rex_r3) ++ d.reg) (d.context.evex_v4 ++ d.context.vvvv) d := rfl
theorem form_VSHUFPS_ZMM_MEM (d : Decode) : Form.VSHUFPS_ZMMf32_MASKmskw_ZMMf32_MEMf32_IMM8_AVX512_MASK d =
    shufpsMem .W512 ((d.context.rex_r4 ++ d.context.rex_r3) ++ d.reg) (d.context.evex_v4 ++ d.context.vvvv) d := rfl

/-- What EVEX `vshufps` with a memory source does after the read of `v`. -/
def shufpsMemTail (aw : AvxWidth) (dst old a imm : Bits) (dc : Decode) (nip : BitVec 64) (v : Bits) : M Unit := do
  Next_IP_write ⟨64, nip⟩
  let r ← Instr_SHUFP_lanes_m 32 (aw.bits : Int) old (Isa.All_Ones 64) a v imm dc.context dc.mod
  wrW aw dst r true
  unless (← Branch_Taken) do RIP_write (← Next_IP)

/-- The spec's EVEX `vshufps` with a memory source, up to the memory read. -/
theorem shufpsMem_step (aw : AvxWidth) (d a : RegMm) (σ : St) (h : Inv σ) (hv : VexOn σ) (dc : Decode)
    (dst src1 : Bits) (hd : Isa.Unsigned dst = (d.num : Int)) (ha : Isa.Unsigned src1 = (a.num : Int)) (md rm : Nat)
    (hmod : dc.mod = Isa.bv 2 md) (hrm : dc.rm = Isa.bv 3 rm) {ad : Width}
    (has : dc.address_size = ad.bits)
    (hpp : dc.context.vex_pp = Isa.bv 2 0) (hb : dc.context.evex_b = Isa.bv 1 0)
    (haaa : dc.context.evex_aaa = Isa.bv 3 0) (hl : dc.context.lock_prefix_present = false)
    (hw : dc.context.rex_w = Isa.bv 1 0) (he : dc.context.evex_prefix_present = true)
    (ip addr nip upper : BitVec 64) (hip : dc.ip = ⟨64, ip⟩) {u : Bool}
    (hEA : EAIsNA (resetStep σ) (aw.bytes : Int) ad dc.context md rm ip nip upper addr u) (hup : nip + 1#64 = upper)
    (x : BitVec 8) (hfetch : (Mem_Fetch ⟨64, nip⟩ 8).run (resetStep σ) = .ok (⟨8, x⟩, resetStep σ)) :
    ∃ seg : Segment, NullData seg ∧
      (step (shufpsMem aw dst src1 dc)).run σ =
        ((Vector_Mem_Read (aw.bits : Int) 32 false seg ⟨64, addr⟩).run (resetStep σ)).bind
          fun r => (shufpsMemTail aw dst ⟨aw.bits, (σ.zmm d.fin).setWidth aw.bits⟩
            ⟨aw.bits, (σ.zmm a.fin).setWidth aw.bits⟩ ⟨8, x⟩ dc upper r.1).run r.2 := by
  obtain ⟨ea, seg, rr, hE, hseg, hH⟩ := hEA
  refine ⟨seg, hseg, ?_⟩
  have hτ := Inv_resetStep σ h
  have hvτ : VexOn (resetStep σ) := hv
  obtain ⟨-, -, c3⟩ := sse_conds _ hτ dc.context
  obtain ⟨m1, m2, m3⟩ := vex_conds _ hτ hvτ dc.context
  have hb1 : IsaEq.eq dc.context.evex_b (Isa.bv 1 1) = false := by rw [hb]; decide
  have hp0 : Logic.not (IsaEq.eq dc.context.vex_pp (Isa.bv 2 0)) = false := by rw [hpp]; decide
  have hip1 : (⟨64, nip⟩ : Bits) + (1 : Int) = ⟨64, upper⟩ := by rw [← hup]; rfl
  simp only [step, shufpsMem, has, hmod, hrm, hip, hb1]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind, Bool.false_eq_true, ite_false, run_pure]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl, hE]
  simp only [Outcome.bind, hip1, hH, rdW_run aw _ hτ d dst hd, rdW_run aw _ hτ a src1 ha, haaa, Read_Mask_zero, hfetch,
    hp0]
  simp only [Outcome.bind, run_bind, cond_LockPrefix_run, hl, m1, m2, m3, c3, cond_VEX_W_1_run _ _ hw,
    Bool.false_eq_true, ite_false, he, Logic.or_bool, Bool.or_true, Outcome.bind_assoc, shufpsMemTail]
  rfl

theorem shufpsMemTail_run (aw : AvxWidth) (d : RegMm) (σ : St) (h : Inv σ) (hv : VexOn σ) (dst : Bits)
    (hd : Isa.Unsigned dst = (d.num : Int)) (dc : Decode) (nip : BitVec 64) (o x v : BitVec aw.bits) (imm : BitVec 8) :
    (shufpsMemTail aw dst ⟨aw.bits, o⟩ ⟨aw.bits, x⟩ ⟨8, imm⟩ dc nip ⟨aw.bits, v⟩).run (resetStep σ) =
      .ok ((), vexPost d ((x.shuffleDwordPairs v imm).setWidth 512) σ nip) := by
  simp only [shufpsMemTail, run_bind, Outcome.bind, run_Next_IP_write, Instr_SHUFP_lanes_m_aw]
  rw [show ({ resetStep σ with nextIp := nip } : St) = popStart σ nip from rfl,
    wrW_run aw _ (popStart_inv σ _ h) hv d dst hd]
  simp only [Outcome.bind, run_Branch_Taken]
  rfl

/-- `vshufps`'s EVEX memory form at vector length `aw`. -/
def shufpsFormM (aw : AvxWidth) : FormName := Avx3Forms.vshufps.evexRM aw

theorem shufpsFormM_ok (aw : AvxWidth) : EvexMovForm (shufpsFormM aw) true ∧ (shufpsFormM aw).encoding.disp8n = aw.bytes := by
  cases aw <;> exact ⟨⟨by decide, rfl, rfl, rfl, rfl⟩, rfl⟩

theorem shufpsFormM_run (aw : AvxWidth) (dc : Decode) : FormName.run (shufpsFormM aw) dc =
    shufpsMem aw ((dc.context.rex_r4 ++ dc.context.rex_r3) ++ dc.reg) (dc.context.evex_v4 ++ dc.context.vvvv) dc := by
  cases aw
  · exact (congrFun FormName.run_VSHUFPS_XMMf32_MASKmskw_XMMf32_MEMf32_IMM8_AVX512_MASK dc).trans
      (form_VSHUFPS_XMM_MEM dc)
  · exact (congrFun FormName.run_VSHUFPS_YMMf32_MASKmskw_YMMf32_MEMf32_IMM8_AVX512_MASK dc).trans
      (form_VSHUFPS_YMM_MEM dc)
  · exact (congrFun FormName.run_VSHUFPS_ZMMf32_MASKmskw_ZMMf32_MEMf32_IMM8_AVX512_MASK dc).trans
      (form_VSHUFPS_ZMM_MEM dc)

/-- The rows of an EVEX `vshufps` with a memory source (where VEX does not reach). -/
theorem rows_shufps_memE (aw : AvxWidth) (d a : AvxReg aw) (m : AddrExpr) (c : ConstExpr)
    (hE : ¬ (shufpsVex aw = true ∧ d.base.num < 16 ∧ a.base.num < 16)) (val : Val) :
    rows (.avx .W64 aw (.vshufps (.avx d) (.avx a) (.mem m) c)) val = match imm8Place val c with
      | some q => [evexRow (shufpsFormM aw) a.base.num ([.reg d.base.num false false, .evexMem (shufpsFormM aw) m] ++ [q])]
      | none => [] := by
  show vshufpsRows val aw (.avx d) (.avx a) (.mem m) c = _
  simp only [vshufpsRows]
  cases imm8Place val c with
  | none => rfl
  | some q =>
    cases aw <;> simp only [shufpsVex, true_and] at hE <;>
      simp only [avx3Rows, Avx3Forms.vshufps, shufpsFormM, hE, ↓reduceIte]

/-- What `encode` gives for EVEX `vshufps` with a memory source, at either address size. -/
theorem encode_shufps_memA {ad : Width} (had : AddrW ad) (aw : AvxWidth) (d a : AvxReg aw) (m : AddrExpr) (c : ConstExpr)
    (hE : ¬ (shufpsVex aw = true ∧ d.base.num < 16 ∧ a.base.num < 16)) (choice : Nat) (val : Val)
    (e : Enc) (he : encode (.avx ad aw (.vshufps (.avx d) (.avx a) (.mem m) c)) choice val = some e) :
    ∃ v, val c = v ∧ e.form = shufpsFormM aw ∧ EvexLayoutA e ∧ e.fields.asz = (ad == .W32) ∧
      e.evexF.vvvv = a.base.num ∧ e.evexF.pp = 0 ∧ e.fields.rexW = false ∧
    ∃ wide md rm b x tail, memFieldsN val wide aw.bytes m = some (md, rm, b, x, tail) ∧
      e.fields.modrm = some (md, d.base.num % 8, rm) ∧ e.fields.rexR = d.base.num / 8 ∧ e.fields.rexB = b ∧
      e.fields.rexX = x ∧ b ≤ 1 ∧ ∃ pre : List UInt8, pre.length = e.ipOffset ∧
        e.bytes = pre ++ tail ++ leBytes 1 (v.toInt % 256).toNat ∧ e.bytes.length ≤ 15 := by
  obtain ⟨r, hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  replace hr : r ∈ (rows (.avx .W64 aw (.vshufps (.avx d) (.avx a) (.mem m) c)) val).map (·.withAsz (ad == .W32)) := by
    rcases had with rfl | rfl
    · have h32 : rows (.avx .W32 aw (.vshufps (.avx d) (.avx a) (.mem m) c)) val =
          rows32 (some m) (rows (.avx .W64 aw (.vshufps (.avx d) (.avx a) (.mem m) c)) val) := rfl
      rw [h32] at hr; unfold rows32 at hr
      split at hr
      · exact hr
      · cases hr
    · have h64 : (rows (.avx .W64 aw (.vshufps (.avx d) (.avx a) (.mem m) c)) val).map (·.withAsz false) =
          rows (.avx .W64 aw (.vshufps (.avx d) (.avx a) (.mem m) c)) val := by
        rw [rows_shufps_memE aw d a m c hE]; split <;> rfl
      show r ∈ List.map (fun x : Row => x.withAsz false) _; rw [h64]; exact hr
  rw [rows_shufps_memE aw d a m c hE] at hr
  generalize (ad == .W32) = asz at hr ⊢
  cases hi : imm8Place val c with
  | none => simp [hi] at hr
  | some i =>
  obtain ⟨v, hv, rfl⟩ := imm8Place_some val c i hi
  simp only [hi, List.map_cons, List.map_nil, List.mem_singleton] at hr
  subst hr
  obtain ⟨hf, hn⟩ := shufpsFormM_ok aw
  have hd := RegMm.num_lt32 d.base
  have ha := RegMm.num_lt32 a.base
  change ((evexRow (shufpsFormM aw) a.base.num [.reg d.base.num false false, .evexMem (shufpsFormM aw) m,
    .imm (leBytes 1 (v.toInt % 256).toNat)]).withAsz asz).encode val wide = some e at hm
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
      Fields.finish, Fields.rex?, hf.w0] at hm
    simp only [Bool.false_eq_true, Bool.or_false, Bool.and_false, ite_false] at hm
    cases hm
    refine ⟨v, hv, rfl, hl, hasz, rfl, by cases aw <;> rfl, rfl, wide, md, rm, b, x, tail, hmf, rfl, rfl, rfl, rfl, hb, _,
      rfl, by simp, ?_⟩
    unfold Fields.aszBytes
    split <;> simp [Fields.evexBytes, leBytes] <;> omega

/-- Kraken's `vshufps` with a memory source: the load must succeed. -/
theorem interp_shufps_mem [Labels] (ad : Width) {aw : AvxWidth} (d a : AvxReg aw) (m : AddrExpr) (c : ConstExpr)
    (st : MachineData) (p : Std.Rco Int64) (dp : Int64) (hd : m.disp.interp! p = dp) {v : Int64}
    (hv : c.interp! p = v) (post : MachineState → Prop) :
    (Kraken.run (.avx ad aw (.vshufps (.avx d) (.avx a) (.mem m) c)) st p).All post ↔
      ∃ i, Mem.loadInt st.dmem (memAddrA ad st.regs.get64 p.upper.toBitVec m dp) aw.bytes = some i ∧
        post ⟨st.setAvxReg d ((st.zmms.get a).shuffleDwordPairs (BitVec.ofInt aw.bits i) (v.toBitVec.take 8)),
          p.upper⟩ := by
  rw [← hv]
  simp only [Kraken.run, Instr.interp, AvxOperation.interp, AvxRegOrMem.interp, MachineData.setAvx, Kraken.Effects.All]
  simp only [interp_addrA hd, zeroExtend_memAddr, MachineData.loadAvx_eq, Bool.false_and,
    Bool.false_eq_true, ite_false]
  rw [Kraken.Effects.All_require_read_access]
  cases Mem.loadInt st.dmem (memAddrA ad st.regs.get64 p.upper.toBitVec m dp) aw.bytes with
  | none => simp [Kraken.Effects.All]
  | some i => simp only [Option.some.injEq, exists_eq_left']; exact Iff.rfl

/-- Kraken's `vshufps` with a memory source matches Intel's spec's EVEX form, in the shapes VEX does
not reach, for every memory operand in scope and any constant that fits a byte: both fault when the
vector is not mapped, with no alignment check; otherwise both shuffle. -/
theorem shufps_mem_matchesEA {ad : Width} (had : AddrW ad) (aw : AvxWidth) (d a : AvxReg aw) (m : AddrExpr)
    (c : ConstExpr) (hE : ¬ (shufpsVex aw = true ∧ d.base.num < 16 ∧ a.base.num < 16)) :
    MatchesSDM (.avx ad aw (.vshufps (.avx d) (.avx a) (.mem m) c)) := by
  refine matches_of_faultEvexA _ _ (vex_feature _ rfl)
    (fun p choice e he => by obtain ⟨-, -, -, hl, -⟩ := encode_shufps_memA had aw d a m c hE choice _ e he; exact hl)
    fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ hv => ⟨?_⟩
  obtain ⟨v, hval, hform, -, hasz, hvv, hpp, hW, wide, md, rm, b, x, tail, hm, hrm, hR, hB, hX, hb1, pre, hpre, hbytes, h15⟩ :=
    encode_shufps_memA had aw d a m c hE choice _ e he
  have hd32 := RegMm.num_lt32 d.base
  have ha32 := RegMm.num_lt32 a.base
  obtain ⟨dp, hdp, hEA⟩ := ea_mem_atNG σ hinv e p hplaced hrel _ wide _ m md rm b x tail hm _
    (by rw [← hB, ← hX]; exact MemCtx.ofEncEA e e.evexF p.lower.toBitVec σ.ds σ.cpuidApxF (hB ▸ hb1)) ad had pre _
    hbytes h15
  rw [hpre] at hEA
  have hp' : Placed e p (resetStep σ) := ⟨hplaced.1, hplaced.2, hplaced.3⟩
  obtain ⟨hfe, hup⟩ := fetch_tail e p _ (Inv_resetStep σ hinv) hp' hrel.pc (pre ++ tail) _ 1 8 hbytes
    (by simp [leBytes]) rfl h15
  rw [List.length_append, hpre] at hfe hup
  generalize hdc : e.decodeEA e.evexF p.lower.toBitVec σ.ds σ.cpuidApxF = dc at hEA
  obtain ⟨seg, hseg, hstep⟩ := shufpsMem_step aw d.base a.base σ hinv hv dc
    ((dc.context.rex_r4 ++ dc.context.rex_r3) ++ dc.reg) (dc.context.evex_v4 ++ dc.context.vvvv)
    (by subst hdc; simp only [Enc.decodeEA, Enc.decode, ctxEA, ctxE, hrm, hR, Option.getD_some, reg_eidx, eidx_unsigned])
    (by subst hdc; simp only [Enc.decodeEA, ctxEA, ctxE, hvv]; exact vidx_unsigned _ ha32) md rm
    (by subst hdc; simp only [Enc.decodeEA, Enc.decode, hrm, Option.getD_some])
    (by subst hdc; simp only [Enc.decodeEA, Enc.decode, hrm, Option.getD_some])
    (by subst hdc; exact Enc.addressSize_eq e had hasz)
    (by subst hdc; simp only [Enc.decodeEA, ctxEA, ctxE, hpp]) (by subst hdc; rfl) (by subst hdc; rfl) (by subst hdc; rfl)
    (by subst hdc; simp only [Enc.decodeEA, ctxEA, ctxE, hW]; rfl) (by subst hdc; rfl) _ _ _ _ (by subst hdc; rfl) hEA
    hup.symm _ hfe
  rw [imm8_take, hrel.zmm, hrel.zmm, zmms_get, zmms_get] at hstep
  generalize hA : memAddrA ad s₀.regs.get64 p.upper.toBitVec m dp = A at hstep
  have hrun : Sdm.runAtEA e p.lower.toBitVec σ =
      (step (FormName.run e.form (e.decodeEA e.evexF p.lower.toBitVec σ.ds σ.cpuidApxF))).run σ := rfl
  rw [hform, shufpsFormM_run, hdc, hstep] at hrun
  have hK := interp_shufps_mem ad d a m c s₀ p dp hdp hval
  rw [hA] at hK
  cases hl : Mem.loadInt s₀.dmem A aw.bytes with
  | none =>
    refine ⟨False, false, fun _ => σ, fun _ => ⟨s₀, p.upper⟩, fun post => ?_, fun _ P => ?_, fun h => h.elim⟩
    · rw [hK]; simp [hl]
    · rw [hrun, Outcome.All_bind]
      exact Vector_Mem_Read_fault aw ⟨s₀, p.lower⟩ _ (Inv_resetStep σ hinv) (Rel_resetStep _ σ hrel) seg hseg A hl _
  | some i =>
    generalize hw : (s₀.zmms.get a).shuffleDwordPairs (BitVec.ofInt aw.bits i) (v.toBitVec.take 8) = w
    obtain ⟨hV, hk⟩ := zmms_set aw d w s₀.zmms
    have hr := vex_rel d w s₀ σ p.upper _ hinv hrel _ hV hk
    refine ⟨True, false, fun _ => vexPost d.base (w.setWidth 512) σ p.upper.toBitVec,
      fun _ => ⟨s₀.setAvxReg d w, p.upper⟩, fun post => ?_, fun hQ => absurd trivial hQ,
      fun _ => ⟨fun P => ?_, fun _ => ⟨hr.1, rfl, hr.2⟩⟩⟩
    · rw [hK]
      simp only [hl, Option.some.injEq, exists_eq_left', Pick.all, Bool.false_eq_true, ite_false, true_and]
      rw [hw]
    · rw [hrun]
      have hm' := Vector_Mem_Read_det aw ⟨s₀, p.lower⟩ _ (Inv_resetStep σ hinv) (Rel_resetStep _ _ hrel) seg hseg A i hl
      have ht := shufpsMemTail_run aw d.base σ hinv hv ((dc.context.rex_r4 ++ dc.context.rex_r3) ++ dc.reg)
        (by subst hdc; simp only [Enc.decodeEA, Enc.decode, ctxEA, ctxE, hrm, hR, Option.getD_some, reg_eidx, eidx_unsigned])
        dc p.upper.toBitVec (s₀.zmms.get d) (s₀.zmms.get a) (BitVec.ofInt aw.bits i) (v.toBitVec.take 8)
      rw [hw] at ht
      exact (hm'.bind_det (Outcome.det_of_eq ht)).all P

theorem shufps_mem_placeableE (aw : AvxWidth) (d a : AvxReg aw) (m : AddrExpr) (c : ConstExpr)
    (hE : ¬ (shufpsVex aw = true ∧ d.base.num < 16 ∧ a.base.num < 16)) :
    Placeable (.avx .W64 aw (.vshufps (.avx d) (.avx a) (.mem m) c)) :=
  evexImm_placeable _ c (shufpsFormM aw) a.base.num [.reg d.base.num false false, .evexMem (shufpsFormM aw) m]
    (rows_shufps_memE aw d a m c hE)

/-! ## VEX forms -/

theorem Instr_SHUFP_lanes_aw (aw : AvxWidth) (σ : St) (x y : BitVec aw.bits) (imm : BitVec 8) :
    (Instr_SHUFP_lanes 32 (aw.bits : Int) ⟨aw.bits, x⟩ ⟨aw.bits, y⟩ ⟨8, imm⟩).run σ =
      .ok (⟨aw.bits, x.shuffleDwordPairs y imm⟩, σ) := by
  rw [shuffleDwordPairs_eq_N]
  cases aw
  · exact Instr_SHUFP_lanes_run σ 1 x y imm
  · exact Instr_SHUFP_lanes_run σ 2 x y imm
  · exact Instr_SHUFP_lanes_run σ 4 x y imm

theorem xidx_unsigned_nat (n : Nat) (h : n < 16) : Isa.Unsigned (xidx n) = (n : Int) := by
  rw [xidx_eq _ h]; simp [Isa.Unsigned]; omega

/-- What a VEX form of `vshufps` needs of its encoding string. -/
structure VexImmForm (f : FormName) (mem : Bool) : Prop where
  ok : f.encoding.vexOk = true
  digits : f.digits = []
  modrm : f.encoding.modrm = some none
  memory : f.encoding.memory = mem
  w0 : (f.encoding.vex.getD { L := none, W := none, z := none }).W.getD false = false

/-- The register-to-register VEX `vshufps` forms. -/
def shufpsVexRR (aw : AvxWidth) (dst src1 src2 : Bits) (d : Decode) : M Unit := do
  let s1 := (← rdW aw src1)
  let s2 := (← rdW aw src2)
  let imm8 := (← Mem_Fetch d.ip (8 : Int))
  if (← cond_LockPrefix d.context) then Isa.raise 6
  if (← cond_ModeRealOrVirtual d.context) then Isa.raise 6
  if (← cond_CR4_OSXSAVE_0 d.context) then Isa.raise 6
  if (← cond_XCR0_AVX_0 d.context) then Isa.raise 6
  if (← cond_CR0_TS_1 d.context) then Isa.raise 7
  Next_IP_write (d.ip + (1 : Int))
  let result := (← Instr_SHUFP_lanes 32 (aw.bits : Int) s1 s2 imm8)
  wrW aw dst result (Logic.or d.context.vex_prefix_present d.context.evex_prefix_present)

theorem form_VSHUFPS_XMM_XMM_VEX (d : Decode) : Form.VSHUFPS_XMMdq_XMMdq_XMMdq_IMMb d =
    shufpsVexRR .W128 ((d.context.rex_r4 ++ d.context.rex_r3) ++ d.reg) (d.context.evex_v4 ++ d.context.vvvv)
      (Calculate_RM d.mod d.rm d.context) d := rfl
theorem form_VSHUFPS_YMM_YMM_VEX (d : Decode) : Form.VSHUFPS_YMMqq_YMMqq_YMMqq_IMMb d =
    shufpsVexRR .W256 ((d.context.rex_r4 ++ d.context.rex_r3) ++ d.reg) (d.context.evex_v4 ++ d.context.vvvv)
      (Calculate_RM d.mod d.rm d.context) d := rfl

/-- `vshufps`'s VEX register form at vector length `aw` (xmm or ymm). -/
def shufpsVexFormRR (aw : AvxWidth) : FormName :=
  byWidth .VSHUFPS_XMMdq_XMMdq_XMMdq_IMMb .VSHUFPS_YMMqq_YMMqq_YMMqq_IMMb .VSHUFPS_YMMqq_YMMqq_YMMqq_IMMb aw

theorem shufpsVexFormRR_ok (aw : AvxWidth) : VexImmForm (shufpsVexFormRR aw) false := by
  cases aw <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem shufpsVexFormRR_run (aw : AvxWidth) (hvw : shufpsVex aw = true) (dc : Decode) :
    FormName.run (shufpsVexFormRR aw) dc =
      shufpsVexRR aw ((dc.context.rex_r4 ++ dc.context.rex_r3) ++ dc.reg) (dc.context.evex_v4 ++ dc.context.vvvv)
        (Calculate_RM dc.mod dc.rm dc.context) dc := by
  cases aw
  · exact (congrFun FormName.run_VSHUFPS_XMMdq_XMMdq_XMMdq_IMMb dc).trans (form_VSHUFPS_XMM_XMM_VEX dc)
  · exact (congrFun FormName.run_VSHUFPS_YMMqq_YMMqq_YMMqq_IMMb dc).trans (form_VSHUFPS_YMM_YMM_VEX dc)
  · cases hvw

/-- The spec's register-to-register VEX `vshufps`, for registers 0 to 15. -/
theorem shufpsVexRR_run (aw : AvxWidth) (d a b : RegMm) (hd : d.num < 16) (ha : a.num < 16) (hb : b.num < 16)
    (σ : St) (h : Inv σ) (hv : VexOn σ) (dc : Decode)
    (h1 : dc.context.evex_v4 ++ dc.context.vvvv = xidx a.num) (h2 : Calculate_RM dc.mod dc.rm dc.context = xidx b.num)
    (hreg : dc.context.rex_r4 ++ dc.context.rex_r3 ++ dc.reg = xidx d.num)
    (hl : dc.context.lock_prefix_present = false) (hvex : dc.context.vex_prefix_present = true)
    (ip : BitVec 64) (hip : dc.ip = ⟨64, ip⟩) (x : BitVec 8)
    (hfetch : (Mem_Fetch ⟨64, ip⟩ 8).run (resetStep σ) = .ok (⟨8, x⟩, resetStep σ)) :
    (step (shufpsVexRR aw ((dc.context.rex_r4 ++ dc.context.rex_r3) ++ dc.reg) (dc.context.evex_v4 ++ dc.context.vvvv)
        (Calculate_RM dc.mod dc.rm dc.context) dc)).run σ =
      .ok ((), vexPost d ((((σ.zmm a.fin).setWidth aw.bits).shuffleDwordPairs ((σ.zmm b.fin).setWidth aw.bits)
        x).setWidth 512) σ (ip + 1#64)) := by
  have hτ := Inv_resetStep σ h
  have hvτ : VexOn (resetStep σ) := hv
  obtain ⟨-, -, c3⟩ := sse_conds _ hτ dc.context
  obtain ⟨m1, m2, m3⟩ := vex_conds _ hτ hvτ dc.context
  have hip1 : (⟨64, ip⟩ : Bits) + (1 : Int) = ⟨64, ip + 1#64⟩ := rfl
  simp only [step, shufpsVexRR, hip, hip1, h1, h2, hreg]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl]
  simp only [rdW_run aw _ hτ a _ (xidx_unsigned_nat _ ha), rdW_run aw _ hτ b _ (xidx_unsigned_nat _ hb), Outcome.bind, hfetch]
  simp only [Outcome.bind, run_bind, cond_LockPrefix_run, hl, m1, m2, m3, c3,
    Bool.false_eq_true, ite_false, run_Next_IP_write, hvex, Logic.or_bool, Bool.true_or]
  rw [Instr_SHUFP_lanes_aw]
  simp only [Outcome.bind]
  rw [show ({ resetStep σ with nextIp := ip + 1#64 } : St) = popStart σ (ip + 1#64) from rfl,
    wrW_run aw _ (popStart_inv σ _ h) hv d _ (xidx_unsigned_nat _ hd)]
  simp only [Outcome.bind, run_Branch_Taken]
  rfl

/-- The rows of a VEX register `vshufps` (xmm or ymm, registers 0 to 15). -/
theorem rows_shufps_rrV (aw : AvxWidth) (d a b : AvxReg aw) (c : ConstExpr)
    (hV : shufpsVex aw = true ∧ d.base.num < 16 ∧ a.base.num < 16 ∧ b.base.num < 16) (val : Val) :
    rows (.avx .W64 aw (.vshufps (.avx d) (.avx a) (.avx b) c)) val = match imm8Place val c with
      | some q => [vexRow (shufpsVexFormRR aw) a.base.num ([.reg d.base.num false false, .rmReg b.base.num false false] ++ [q])]
      | none => [] := by
  show vshufpsRows val aw (.avx d) (.avx a) (.avx b) c = _
  simp only [vshufpsRows]
  obtain ⟨hvw, h16⟩ := hV
  cases imm8Place val c with
  | none => rfl
  | some q =>
    cases aw
    · simp only [avx3Rows, Avx3Forms.vshufps, shufpsVexFormRR, byWidth, h16, and_self, ↓reduceIte]
    · simp only [avx3Rows, Avx3Forms.vshufps, shufpsVexFormRR, byWidth, h16, and_self, ↓reduceIte]
    · cases hvw

/-- What `encode` gives for a VEX register `vshufps`: `src1` in `VEX.vvvv`, the immediate byte last. -/
theorem encode_shufps_rrV (aw : AvxWidth) (d a b : AvxReg aw) (c : ConstExpr)
    (hV : shufpsVex aw = true ∧ d.base.num < 16 ∧ a.base.num < 16 ∧ b.base.num < 16) (choice : Nat) (val : Val)
    (e : Enc) (he : encode (.avx .W64 aw (.vshufps (.avx d) (.avx a) (.avx b) c)) choice val = some e) :
    ∃ v, val c = v ∧ e.form = shufpsVexFormRR aw ∧ VexLayout e ∧ e.vexF.vvvv = a.base.num ∧
      e.fields.modrm = some (3, d.base.num % 8, b.base.num % 8) ∧
      e.fields.rexR = d.base.num / 8 ∧ e.fields.rexB = b.base.num / 8 ∧
      e.bytes.drop e.ipOffset = leBytes 1 (v.toInt % 256).toNat ∧ e.bytes.length ≤ 15 ∧
      e.ipOffset ≤ e.bytes.length := by
  obtain ⟨r, hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  rw [rows_shufps_rrV aw d a b c hV] at hr
  cases hi : imm8Place val c with
  | none => simp [hi] at hr
  | some i =>
  obtain ⟨v, hv, rfl⟩ := imm8Place_some val c i hi
  simp only [hi, List.mem_singleton] at hr
  subst hr
  have hf := shufpsVexFormRR_ok aw
  obtain ⟨-, hd, ha, hb⟩ := hV
  have hl := vexRow_layout _ _ _ _ _ e hm hf.ok ha (by simp [Place.ok, hd, hb]) rfl
    (by simp [hf.digits, hf.modrm, Place.shape, Covers]) (fun _ => by simp [Place.kind, hf.memory])
  simp only [Row.encode, vexRow, hf.digits, List.nil_append, List.cons_append, List.foldlM, Place.apply,
    Option.getD_none, Fields.finish, Fields.rex?, hf.w0] at hm
  simp at hm
  subst hm
  refine ⟨v, hv, rfl, hl, rfl, rfl, rfl, rfl, by simp, ?_, by simp⟩
  simp (config := {decide := true}) [leBytes, Fields.vexBytes]
  split <;> simp

/-- Kraken's `vshufps` on registers matches Intel's spec's VEX form, for xmm and ymm registers 0 to 15
and any constant that fits a byte: within each 128-bit lane both pick two dwords of `src1` and two of
`src2` by the immediate, and clear the destination above the vector length. -/
theorem shufps_rr_matchesV (aw : AvxWidth) (d a b : AvxReg aw) (c : ConstExpr)
    (hV : shufpsVex aw = true ∧ d.base.num < 16 ∧ a.base.num < 16 ∧ b.base.num < 16) :
    MatchesSDM (.avx .W64 aw (.vshufps (.avx d) (.avx a) (.avx b) c)) := by
  refine matches_of_stepVex _ _ (vex_feature _ rfl)
    (fun p choice e he => by obtain ⟨-, -, -, hl, -⟩ := encode_shufps_rrV aw d a b c hV choice _ e he; exact hl)
    fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ hv => ⟨?_⟩
  obtain ⟨v, hval, hf, -, hvv, hrm, hR, hB, hdrop, h15, hle⟩ := encode_shufps_rrV aw d a b c hV choice _ e he
  obtain ⟨hvw, hd, ha, hb⟩ := hV
  have hp' : Placed e p (resetStep σ) := ⟨hplaced.1, hplaced.2, hplaced.3⟩
  obtain ⟨hfe, hup⟩ := fetch_imm e p _ (Inv_resetStep σ hinv) hp' hrel.pc _ 1 8 hdrop (by simp [leBytes]) rfl h15 hle
  have hstep := shufpsVexRR_run aw d.base a.base b.base hd ha hb σ hinv hv (e.decodeV e.vexF p.lower.toBitVec σ.ds)
    (by simp only [Enc.decodeV, ctxV, ctx0, hvv]; exact vvvv_xidx _ ha)
    (by simp only [Enc.decodeV, Enc.decode, hrm, Option.getD_some]
        exact Calculate_RM_reg _ _ hb (by simp only [ctxV, hB]) rfl rfl)
    (by simp only [Enc.decodeV, Enc.decode, ctxV, ctx0, hrm, hR, Option.getD_some, xidx]) rfl rfl _ rfl _ hfe
  rw [imm8_take, ← hup, hrel.zmm, hrel.zmm, zmms_get, zmms_get] at hstep
  generalize hw : (s₀.zmms.get a).shuffleDwordPairs (s₀.zmms.get b) (v.toBitVec.take 8) = w at hstep
  obtain ⟨hV, hk⟩ := zmms_set aw d w s₀.zmms
  have hr := vex_rel d w s₀ σ p.upper _ hinv hrel _ hV hk
  have hrun : Sdm.runAtV e p.lower.toBitVec σ = .ok ((), vexPost d.base (w.setWidth 512) σ p.upper.toBitVec) := by
    simp only [Sdm.runAtV, hf, shufpsVexFormRR_run aw hvw]; exact hstep
  refine ⟨false, fun _ => _, fun _ => _, ?_, fun _ => ⟨hr.1, rfl, hr.2⟩, fun post => ?_⟩
  · rw [hrun]; exact Outcome.picks_ok false fun _ => ((), vexPost d.base (w.setWidth 512) σ p.upper.toBitVec)
  · rw [interp_shufps_rr (hv := hval), hw] <;> exact Iff.rfl

/-- The VEX `vshufps` forms with a memory source. -/
def shufpsVexMem (aw : AvxWidth) (dst src1 : Bits) (d : Decode) : M Unit := do
  let (ea_offset, segment, next_ip0, is_rip_relative, _) := (← Effective_Address d.address_size d.context d.mod d.rm (1 : Int) d.ip)
  let s1 := (← rdW aw src1)
  let imm8 := (← Mem_Fetch next_ip0 (8 : Int))
  let effective_address := (Handle_RIP_Relative_Address d.address_size is_rip_relative ea_offset (next_ip0 + (1 : Int)))
  if (← cond_LockPrefix d.context) then Isa.raise 6
  if (← cond_ModeRealOrVirtual d.context) then Isa.raise 6
  if (← cond_CR4_OSXSAVE_0 d.context) then Isa.raise 6
  if (← cond_XCR0_AVX_0 d.context) then Isa.raise 6
  if (← cond_CR0_TS_1 d.context) then Isa.raise 7
  let s2 := (← Logical_Mem_Read segment effective_address (aw.bits : Int))
  Next_IP_write (next_ip0 + (1 : Int))
  let result := (← Instr_SHUFP_lanes 32 (aw.bits : Int) s1 s2 imm8)
  wrW aw dst result (Logic.or d.context.vex_prefix_present d.context.evex_prefix_present)

theorem form_VSHUFPS_XMM_MEM_VEX (d : Decode) : Form.VSHUFPS_XMMdq_XMMdq_MEMdq_IMMb d =
    shufpsVexMem .W128 ((d.context.rex_r4 ++ d.context.rex_r3) ++ d.reg) (d.context.evex_v4 ++ d.context.vvvv) d := rfl
theorem form_VSHUFPS_YMM_MEM_VEX (d : Decode) : Form.VSHUFPS_YMMqq_YMMqq_MEMqq_IMMb d =
    shufpsVexMem .W256 ((d.context.rex_r4 ++ d.context.rex_r3) ++ d.reg) (d.context.evex_v4 ++ d.context.vvvv) d := rfl

/-- `vshufps`'s VEX memory form at vector length `aw` (xmm or ymm). -/
def shufpsVexFormM (aw : AvxWidth) : FormName :=
  byWidth .VSHUFPS_XMMdq_XMMdq_MEMdq_IMMb .VSHUFPS_YMMqq_YMMqq_MEMqq_IMMb .VSHUFPS_YMMqq_YMMqq_MEMqq_IMMb aw

theorem shufpsVexFormM_ok (aw : AvxWidth) : VexImmForm (shufpsVexFormM aw) true := by
  cases aw <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem shufpsVexFormM_run (aw : AvxWidth) (hvw : shufpsVex aw = true) (dc : Decode) :
    FormName.run (shufpsVexFormM aw) dc =
      shufpsVexMem aw ((dc.context.rex_r4 ++ dc.context.rex_r3) ++ dc.reg) (dc.context.evex_v4 ++ dc.context.vvvv) dc := by
  cases aw
  · exact (congrFun FormName.run_VSHUFPS_XMMdq_XMMdq_MEMdq_IMMb dc).trans (form_VSHUFPS_XMM_MEM_VEX dc)
  · exact (congrFun FormName.run_VSHUFPS_YMMqq_YMMqq_MEMqq_IMMb dc).trans (form_VSHUFPS_YMM_MEM_VEX dc)
  · cases hvw

/-- What VEX `vshufps` with a memory source does after the read of `v`. -/
def shufpsVexMemTail (aw : AvxWidth) (dst a imm : Bits) (nip : BitVec 64) (v : Bits) : M Unit := do
  Next_IP_write ⟨64, nip⟩
  let r ← Instr_SHUFP_lanes 32 (aw.bits : Int) a v imm
  wrW aw dst r true
  unless (← Branch_Taken) do RIP_write (← Next_IP)

/-- The spec's VEX `vshufps` with a memory source, up to the memory read. -/
theorem shufpsVexMem_step (aw : AvxWidth) (a : RegMm) (ha : a.num < 16) (σ : St) (h : Inv σ) (hv : VexOn σ)
    (dc : Decode) (md rm : Nat) (hmod : dc.mod = Isa.bv 2 md) (hrm : dc.rm = Isa.bv 3 rm) {ad : Width}
    (has : dc.address_size = ad.bits) (h1 : dc.context.evex_v4 ++ dc.context.vvvv = xidx a.num)
    (hl : dc.context.lock_prefix_present = false) (hvex : dc.context.vex_prefix_present = true)
    (ip addr nip upper : BitVec 64) (hip : dc.ip = ⟨64, ip⟩) {u : Bool}
    (hEA : EAIsNA (resetStep σ) 1 ad dc.context md rm ip nip upper addr u) (hup : nip + 1#64 = upper)
    (x : BitVec 8) (hfetch : (Mem_Fetch ⟨64, nip⟩ 8).run (resetStep σ) = .ok (⟨8, x⟩, resetStep σ)) :
    ∃ seg : Segment, NullData seg ∧
      (step (shufpsVexMem aw ((dc.context.rex_r4 ++ dc.context.rex_r3) ++ dc.reg) (dc.context.evex_v4 ++ dc.context.vvvv)
        dc)).run σ =
        ((Logical_Mem_Read seg ⟨64, addr⟩ (aw.bits : Int)).run (resetStep σ)).bind fun r =>
          (shufpsVexMemTail aw ((dc.context.rex_r4 ++ dc.context.rex_r3) ++ dc.reg)
            ⟨aw.bits, (σ.zmm a.fin).setWidth aw.bits⟩ ⟨8, x⟩ upper r.1).run r.2 := by
  obtain ⟨ea, seg, rr, hE, hseg, hH⟩ := hEA
  refine ⟨seg, hseg, ?_⟩
  have hτ := Inv_resetStep σ h
  have hvτ : VexOn (resetStep σ) := hv
  obtain ⟨-, -, c3⟩ := sse_conds _ hτ dc.context
  obtain ⟨m1, m2, m3⟩ := vex_conds _ hτ hvτ dc.context
  have hip1 : (⟨64, nip⟩ : Bits) + (1 : Int) = ⟨64, upper⟩ := by rw [← hup]; rfl
  simp only [step, shufpsVexMem, has, hmod, hrm, hip, h1]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl, hE]
  simp only [Outcome.bind, hip1, hH, rdW_run aw _ hτ a _ (xidx_unsigned_nat _ ha), hfetch]
  simp only [Outcome.bind, run_bind, cond_LockPrefix_run, hl, m1, m2, m3, c3,
    Bool.false_eq_true, ite_false, hvex, Logic.or_bool, Bool.true_or, Outcome.bind_assoc, shufpsVexMemTail]
  rfl

theorem shufpsVexMemTail_run (aw : AvxWidth) (d : RegMm) (hd : d.num < 16) (σ : St) (h : Inv σ) (hv : VexOn σ)
    (dst : Bits) (hdst : dst = xidx d.num) (nip : BitVec 64) (x v : BitVec aw.bits) (imm : BitVec 8) :
    (shufpsVexMemTail aw dst ⟨aw.bits, x⟩ ⟨8, imm⟩ nip ⟨aw.bits, v⟩).run (resetStep σ) =
      .ok ((), vexPost d ((x.shuffleDwordPairs v imm).setWidth 512) σ nip) := by
  simp only [shufpsVexMemTail, run_bind, Outcome.bind, run_Next_IP_write, Instr_SHUFP_lanes_aw]
  rw [show ({ resetStep σ with nextIp := nip } : St) = popStart σ nip from rfl,
    wrW_run aw _ (popStart_inv σ _ h) hv d dst (by rw [hdst]; exact xidx_unsigned_nat _ hd)]
  simp only [Outcome.bind, run_Branch_Taken]
  rfl

/-- The rows of a VEX `vshufps` with a memory source (xmm or ymm, registers 0 to 15). -/
theorem rows_shufps_memV (aw : AvxWidth) (d a : AvxReg aw) (m : AddrExpr) (c : ConstExpr)
    (hV : shufpsVex aw = true ∧ d.base.num < 16 ∧ a.base.num < 16) (val : Val) :
    rows (.avx .W64 aw (.vshufps (.avx d) (.avx a) (.mem m) c)) val = match imm8Place val c with
      | some q => [vexRow (shufpsVexFormM aw) a.base.num ([.reg d.base.num false false, .rmMem m] ++ [q])]
      | none => [] := by
  show vshufpsRows val aw (.avx d) (.avx a) (.mem m) c = _
  simp only [vshufpsRows]
  obtain ⟨hvw, h16⟩ := hV
  cases imm8Place val c with
  | none => rfl
  | some q =>
    cases aw
    · simp only [avx3Rows, Avx3Forms.vshufps, shufpsVexFormM, byWidth, h16, and_self, ↓reduceIte]
    · simp only [avx3Rows, Avx3Forms.vshufps, shufpsVexFormM, byWidth, h16, and_self, ↓reduceIte]
    · cases hvw

/-- What `encode` gives for VEX `vshufps` with a memory source, at either address size. -/
theorem encode_shufps_memVA {ad : Width} (had : AddrW ad) (aw : AvxWidth) (d a : AvxReg aw) (m : AddrExpr)
    (c : ConstExpr) (hV : shufpsVex aw = true ∧ d.base.num < 16 ∧ a.base.num < 16) (choice : Nat) (val : Val)
    (e : Enc) (he : encode (.avx ad aw (.vshufps (.avx d) (.avx a) (.mem m) c)) choice val = some e) :
    ∃ v, val c = v ∧ e.form = shufpsVexFormM aw ∧ VexLayoutA e ∧ e.fields.asz = (ad == .W32) ∧
      e.vexF.vvvv = a.base.num ∧
    ∃ wide md rm b x tail, memFields val wide m = some (md, rm, b, x, tail) ∧
      e.fields.modrm = some (md, d.base.num % 8, rm) ∧ e.fields.rexR = d.base.num / 8 ∧ e.fields.rexB = b ∧
      e.fields.rexX = x ∧ ∃ pre : List UInt8, pre.length = e.ipOffset ∧
        e.bytes = pre ++ tail ++ leBytes 1 (v.toInt % 256).toNat ∧ e.bytes.length ≤ 15 := by
  obtain ⟨r, hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  replace hr : r ∈ (rows (.avx .W64 aw (.vshufps (.avx d) (.avx a) (.mem m) c)) val).map (·.withAsz (ad == .W32)) := by
    rcases had with rfl | rfl
    · have h32 : rows (.avx .W32 aw (.vshufps (.avx d) (.avx a) (.mem m) c)) val =
          rows32 (some m) (rows (.avx .W64 aw (.vshufps (.avx d) (.avx a) (.mem m) c)) val) := rfl
      rw [h32] at hr; unfold rows32 at hr
      split at hr
      · exact hr
      · cases hr
    · have h64 : (rows (.avx .W64 aw (.vshufps (.avx d) (.avx a) (.mem m) c)) val).map (·.withAsz false) =
          rows (.avx .W64 aw (.vshufps (.avx d) (.avx a) (.mem m) c)) val := by
        rw [rows_shufps_memV aw d a m c hV]; split <;> rfl
      show r ∈ List.map (fun x : Row => x.withAsz false) _; rw [h64]; exact hr
  rw [rows_shufps_memV aw d a m c hV] at hr
  generalize (ad == .W32) = asz at hr ⊢
  cases hi : imm8Place val c with
  | none => simp [hi] at hr
  | some i =>
  obtain ⟨v, hv, rfl⟩ := imm8Place_some val c i hi
  simp only [hi, List.map_cons, List.map_nil, List.mem_singleton] at hr
  subst hr
  have hf := shufpsVexFormM_ok aw
  obtain ⟨-, hd, ha⟩ := hV
  change ((vexRow (shufpsVexFormM aw) a.base.num [.reg d.base.num false false, .rmMem m,
    .imm (leBytes 1 (v.toInt % 256).toNat)]).withAsz asz).encode val wide = some e at hm
  obtain ⟨hl, hasz⟩ := vexRow_layoutA _ _ _ _ _ asz e hm hf.ok ha (by simp [Place.ok, hd]) rfl
    (by simp [hf.digits, hf.modrm, Place.shape, Covers]) (fun _ => by simp [Place.kind, hf.memory])
  simp only [Row.encode, Row.withAsz, vexRow, hf.digits, List.nil_append] at hm
  cases hmf : memFields val wide m with
  | none => simp [List.foldlM, Place.apply, hmf] at hm
  | some t =>
    obtain ⟨md, rm, b, x, tail⟩ := t
    simp only [List.foldlM, Place.apply, hmf, bind, Option.bind, pure, Option.getD_some, Option.getD_none,
      Fields.finish, Fields.rex?, hf.w0] at hm
    simp only [Bool.false_eq_true, Bool.or_false, Bool.and_false, ite_false] at hm
    cases hm
    refine ⟨v, hv, rfl, hl, hasz, rfl, wide, md, rm, b, x, tail, hmf, rfl, rfl, rfl, rfl, _, rfl, by simp, ?_⟩
    have ht := (memFields_tail val wide m md rm b x tail hmf).1
    unfold Fields.vexBytes Fields.aszBytes
    split <;> split <;> simp [leBytes] <;> omega

/-- An `aw`-sized read with the spec's default alignment, where Kraken's load succeeds. -/
theorem Logical_Mem_Read_det_aw (aw : AvxWidth) (st : MachineState) (σ : St) (h : Inv σ) (hr : Rel st σ)
    (seg : Segment) (hseg : NullData seg) (a : BitVec 64) (i : Int) (hload : Mem.loadInt st.data.dmem a aw.bytes = some i) :
    ((Logical_Mem_Read seg ⟨64, a⟩ (aw.bits : Int)).run σ).Det (⟨aw.bits, BitVec.ofInt aw.bits i⟩, σ) := by
  have hn0 : 0 < aw.bytes := by cases aw <;> decide
  obtain ⟨hl0, hln⟩ := low_of_load _ hr.memLow a aw.bytes hn0 i hload
  rw [← hr.mem] at hload
  have hd := Logical_Mem_Read_det_sz σ h seg hseg a aw.bytes hn0 (by cases aw <;> decide) .Memory_Read
    (by decide) i hload hl0 hln
  have hb : 8 * aw.bytes = aw.bits := by cases aw <;> rfl
  have he : ((aw.bytes : Nat) : Int) * 8 = (aw.bits : Int) := by cases aw <;> rfl
  rw [hb, he] at hd
  exact hd

theorem Logical_Mem_Read_fault_aw (aw : AvxWidth) (st : MachineState) (σ : St) (h : Inv σ) (hr : Rel st σ)
    (seg : Segment) (hseg : NullData seg) (a : BitVec 64) (hload : Mem.loadInt st.data.dmem a aw.bytes = none)
    (P : Bits × St → Prop) : ¬ ((Logical_Mem_Read seg ⟨64, a⟩ (aw.bits : Int)).run σ).All P := by
  have hn0 : 0 < aw.bytes := by cases aw <;> decide
  have he : ((aw.bytes : Nat) : Int) * 8 = (aw.bits : Int) := by cases aw <;> rfl
  rw [← he]
  exact Logical_Mem_Read_fault σ h seg hseg a aw.bytes hn0 _ (hr.mem ▸ hload) _

/-- Kraken's `vshufps` with a memory source matches Intel's spec's VEX form, for xmm and ymm registers 0
to 15, every memory operand in scope and any constant that fits a byte: neither checks alignment, both
fault when the address is unmapped, and otherwise both shuffle and clear the destination above the
vector length. -/
theorem shufps_mem_matchesVA {ad : Width} (had : AddrW ad) (aw : AvxWidth) (d a : AvxReg aw) (m : AddrExpr)
    (c : ConstExpr) (hV : shufpsVex aw = true ∧ d.base.num < 16 ∧ a.base.num < 16) :
    MatchesSDM (.avx ad aw (.vshufps (.avx d) (.avx a) (.mem m) c)) := by
  refine matches_of_faultVexA _ _ (vex_feature _ rfl)
    (fun p choice e he => by obtain ⟨-, -, -, hl, -⟩ := encode_shufps_memVA had aw d a m c hV choice _ e he; exact hl)
    fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ hv => ⟨?_⟩
  obtain ⟨v, hval, hform, -, hasz, hvv, wide, md, rm, b, x, tail, hm, hrm, hR, hB, hX, pre, hpre, hbytes, h15⟩ :=
    encode_shufps_memVA had aw d a m c hV choice _ e he
  obtain ⟨hvw, hd, ha⟩ := hV
  obtain ⟨dp, hdp, hEA⟩ := ea_mem_atNG σ hinv e p hplaced hrel _ wide 1 m md rm b x tail
    (by rw [memFieldsN_one]; exact hm) _ (by rw [← hB, ← hX]; exact MemCtx.ofEncVA e e.vexF p.lower.toBitVec σ.ds) ad had
    pre _ hbytes h15
  rw [hpre] at hEA
  have hp' : Placed e p (resetStep σ) := ⟨hplaced.1, hplaced.2, hplaced.3⟩
  obtain ⟨hfe, hup⟩ := fetch_tail e p _ (Inv_resetStep σ hinv) hp' hrel.pc (pre ++ tail) _ 1 8 hbytes
    (by simp [leBytes]) rfl h15
  rw [List.length_append, hpre] at hfe hup
  obtain ⟨seg, hseg, hstep⟩ := shufpsVexMem_step aw a.base ha σ hinv hv
    (e.decodeVA e.vexF p.lower.toBitVec σ.ds) md rm
    (by simp only [Enc.decodeVA, Enc.decode, hrm, Option.getD_some])
    (by simp only [Enc.decodeVA, Enc.decode, hrm, Option.getD_some]) (Enc.addressSize_eq e had hasz)
    (by simp only [Enc.decodeVA, ctxVA, ctxV, ctx0, hvv]; exact vvvv_xidx _ ha) rfl rfl _ _ _ _ rfl hEA hup.symm _ hfe
  rw [imm8_take, hrel.zmm, zmms_get] at hstep
  generalize hA : memAddrA ad s₀.regs.get64 p.upper.toBitVec m dp = A at hstep
  have hrun : Sdm.runAtVA e p.lower.toBitVec σ =
      (step (FormName.run e.form (e.decodeVA e.vexF p.lower.toBitVec σ.ds))).run σ := rfl
  rw [hform, shufpsVexFormM_run aw hvw, hstep] at hrun
  have hK := interp_shufps_mem ad d a m c s₀ p dp hdp hval
  rw [hA] at hK
  cases hl : Mem.loadInt s₀.dmem A aw.bytes with
  | none =>
    refine ⟨False, false, fun _ => σ, fun _ => ⟨s₀, p.upper⟩, fun post => ?_, fun _ P => ?_, fun h => h.elim⟩
    · rw [hK]; simp [hl]
    · rw [hrun, Outcome.All_bind]
      exact Logical_Mem_Read_fault_aw aw ⟨s₀, p.lower⟩ _ (Inv_resetStep σ hinv) (Rel_resetStep _ σ hrel) seg hseg A hl _
  | some i =>
    generalize hw : (s₀.zmms.get a).shuffleDwordPairs (BitVec.ofInt aw.bits i) (v.toBitVec.take 8) = w
    obtain ⟨hV, hk⟩ := zmms_set aw d w s₀.zmms
    have hr := vex_rel d w s₀ σ p.upper _ hinv hrel _ hV hk
    refine ⟨True, false, fun _ => vexPost d.base (w.setWidth 512) σ p.upper.toBitVec,
      fun _ => ⟨s₀.setAvxReg d w, p.upper⟩, fun post => ?_, fun hQ => absurd trivial hQ,
      fun _ => ⟨fun P => ?_, fun _ => ⟨hr.1, rfl, hr.2⟩⟩⟩
    · rw [hK]
      simp only [hl, Option.some.injEq, exists_eq_left', Pick.all, Bool.false_eq_true, ite_false, true_and]
      rw [hw]
    · rw [hrun]
      have hm' := Logical_Mem_Read_det_aw aw ⟨s₀, p.lower⟩ _ (Inv_resetStep σ hinv) (Rel_resetStep _ _ hrel) seg hseg
        A i hl
      have ht := shufpsVexMemTail_run aw d.base hd σ hinv hv
        (((e.decodeVA e.vexF p.lower.toBitVec σ.ds).context.rex_r4 ++
          (e.decodeVA e.vexF p.lower.toBitVec σ.ds).context.rex_r3) ++ (e.decodeVA e.vexF p.lower.toBitVec σ.ds).reg)
        (by simp only [Enc.decodeVA, Enc.decode, ctxVA, ctxV, ctx0, hrm, hR, Option.getD_some, xidx])
        p.upper.toBitVec (s₀.zmms.get a) (BitVec.ofInt aw.bits i) (v.toBitVec.take 8)
      rw [hw] at ht
      exact (hm'.bind_det (Outcome.det_of_eq ht)).all P

/-! ## Placement -/

/-- Whenever a VEX instruction with an 8-bit immediate is encodable, its row encodes and is like
the one for the immediate 0 (`evexImm_row` for VEX). -/
theorem vexImm_row (i : Instr) (c : ConstExpr) (F : FormName) (n : Nat) (ps : List Place)
    (hrows : ∀ val, rows i val = match imm8Place val c with
      | some q => [vexRow F n (ps ++ [q])] | none => []) (val : Val) (hp : (i.inScope && i.isEncodable val) = true) :
    ∃ r ∈ rows i val, r.Like (vexRow F n (ps ++ [.imm (leBytes 1 0)])) ∧ (r.encode val false).isSome := by
  obtain ⟨r, hr, hs⟩ := exists_row i val hp
  refine ⟨r, hr, ?_, hs⟩
  rw [hrows] at hr
  cases h : imm8Place val c with
  | none => rw [h] at hr; exact absurd hr List.not_mem_nil
  | some q =>
    rw [h, List.mem_singleton] at hr
    subst hr
    obtain ⟨v, -, rfl⟩ := imm8Place_some _ _ _ h
    exact ⟨rfl, rfl, rfl, Places.Like.append_left (Places.Like.append_left
      (.cons (.inr ⟨_, _, rfl, rfl, by simp [leBytes]⟩) .nil) _) _⟩

theorem shufps_rr_placeableV (aw : AvxWidth) (d a b : AvxReg aw) (c : ConstExpr)
    (hV : shufpsVex aw = true ∧ d.base.num < 16 ∧ a.base.num < 16 ∧ b.base.num < 16) :
    Placeable (.avx .W64 aw (.vshufps (.avx d) (.avx a) (.avx b) c)) :=
  placeable_of_row _ _ (vexImm_row _ c (shufpsVexFormRR aw) a.base.num
    [.reg d.base.num false false, .rmReg b.base.num false false] (rows_shufps_rrV aw d a b c hV))

theorem shufps_mem_placeableV (aw : AvxWidth) (d a : AvxReg aw) (m : AddrExpr) (c : ConstExpr)
    (hV : shufpsVex aw = true ∧ d.base.num < 16 ∧ a.base.num < 16) :
    Placeable (.avx .W64 aw (.vshufps (.avx d) (.avx a) (.mem m) c)) :=
  placeable_of_row _ _ (vexImm_row _ c (shufpsVexFormM aw) a.base.num [.reg d.base.num false false, .rmMem m]
    (rows_shufps_memV aw d a m c hV))

/-! ## Every shape -/

/-- Every `vshufps` shape `ternProved` admits, at every vector length: VEX where it reaches (xmm and
ymm registers 0 to 15), EVEX elsewhere. -/
theorem vshufps_proved (w : AvxWidth) (dst : AvxDst w) (a b : AvxRegOrMem w) (c : ConstExpr)
    (h : ternProved w dst a b = true) :
    MatchesSDM (.avx .W64 w (.vshufps dst a b c)) ∧ Placeable (.avx .W64 w (.vshufps dst a b c)) := by
  rcases dst with d | md <;> rcases a with x | ma <;> rcases b with y | mb <;>
    simp only [ternProved, Bool.false_eq_true] at h
  · by_cases hV : shufpsVex w = true ∧ d.base.num < 16 ∧ x.base.num < 16 ∧ y.base.num < 16
    · exact ⟨shufps_rr_matchesV w d x y c hV, shufps_rr_placeableV w d x y c hV⟩
    · exact ⟨shufps_rr_matchesE w d x y c hV, shufps_rr_placeableE w d x y c hV⟩
  · by_cases hV : shufpsVex w = true ∧ d.base.num < 16 ∧ x.base.num < 16
    · exact ⟨shufps_mem_matchesVA (.inr rfl) w d x mb c hV, shufps_mem_placeableV w d x mb c hV⟩
    · exact ⟨shufps_mem_matchesEA (.inr rfl) w d x mb c hV, shufps_mem_placeableE w d x mb c hV⟩

/-- `vshufps` at a 32-bit address size: with a memory source in scope there (`avxMem3?`), the row at
64 bits with a `67`, VEX where it reaches and EVEX elsewhere; otherwise none. -/
theorem vshufps32_proved (w : AvxWidth) (dst : AvxDst w) (a b : AvxRegOrMem w) (c : ConstExpr) :
    MatchesSDM (.avx .W32 w (.vshufps dst a b c)) ∧ Placeable (.avx .W32 w (.vshufps dst a b c)) := by
  refine avx32_of_mem _ (avxMem3? dst a b) (fun _ => rfl) fun m hm hs => ?_
  rcases dst with d | md <;> rcases a with x | ma <;> rcases b with y | mb <;> cases hm
  by_cases hV : shufpsVex w = true ∧ d.base.num < 16 ∧ x.base.num < 16
  · exact ⟨shufps_mem_matchesVA (.inl rfl) w d x m c hV,
      placeable_of_row32 _ (.avx .W64 w (.vshufps (.avx d) (.avx x) (.mem m) c)) (some m) _ (fun _ => rfl) rfl
        (fun _ => by cases w <;> rfl) (inScope_of_avxMem3 (.avx d) (.avx x) (.mem m))
        (vexImm_row _ c (shufpsVexFormM w) x.base.num [.reg d.base.num false false, .rmMem m]
          (rows_shufps_memV w d x m c hV))⟩
  · exact ⟨shufps_mem_matchesEA (.inl rfl) w d x m c hV,
      placeable_of_row32 _ (.avx .W64 w (.vshufps (.avx d) (.avx x) (.mem m) c)) (some m) _ (fun _ => rfl) rfl
        (fun _ => by cases w <;> rfl) (inScope_of_avxMem3 (.avx d) (.avx x) (.mem m))
        (evexImm_row _ c (shufpsFormM w) x.base.num [.reg d.base.num false false, .evexMem (shufpsFormM w) m]
          (rows_shufps_memE w d x m c hV))⟩

end KrakenSDM.Spec
