module

public import KrakenSDM.Proofs.EvexPaddd
public import KrakenSDM.Proofs.Shuffle
public import KrakenSDM.Coverage
import all Kraken.Mem

open Kraken.X64

/-!
# AVX `vpshufb`

Soundness and completeness of Kraken's `vpshufb dst, src1, src2` (`VEX.128/256.66.0F38.WIG 00 /r`,
`EVEX.128/256/512.66.0F38.WIG 00 /r`) in every shape the encoder accepts (`avx3Rows`): `src1` in
`VEX.vvvv` or `EVEX.vvvv`, `src2` a register or any memory operand in scope, VEX for xmm and ymm
registers 0 to 15 and EVEX elsewhere (zmm, or a register from 16 to 31), at both address sizes.

The spec's byte-shuffle loop (`Instr_SHUFB_lanes`) is Kraken's `shuffleBytes` at any multiple of 128
bits (`Instr_SHUFB_run_k`): byte `i` of each 16-byte lane is zero when bit 7 of index byte `i` is set
and otherwise the source's byte, in the same lane, numbered by the index's low four bits. With `k0`
the masked loop of the EVEX forms (`Instr_SHUFB_lanes_m`) is the same (`Instr_SHUFB_m_run_k`). Every
form reads the whole memory operand with `Logical_Mem_Read`, with no alignment check, as Kraken
does; both sides clear the destination above the vector length.
-/

@[expose] public section

namespace KrakenSDM.Spec


/-- Byte `i` of a lane in the spec's `SHUFB` loop, from the lane's bytes `s1` and indices `s2`. -/
def shufbElem (s1 s2 : Bits) (i : Int) : Bits :=
  if IsaEq.eq (Sliceable.slice (Sliceable.slice s2 (i * 8) 8) (8 - 1) 1) (Isa.bv 1 1) = true then Isa.Zero 8
  else Sliceable.slice s1 (Isa.Unsigned (Sliceable.slice (Sliceable.slice s2 (i * 8) 8) 0 (Isa.Log2 16)) * 8) 8

/-- Byte `i` of Kraken's `shuffleBytes x y`. -/
def shufbByte {w : Nat} (x y : BitVec w) (i : Nat) : BitVec 8 :=
  if (y.lane 8 i).msb then 0#8 else x.lane 8 (16 * (i / 16) + (y.lane 8 i).toNat % 16)

theorem nat_idx (a L N : Nat) (h : N + 8 ≤ 128) :
    ((((a >>> L) % 2 ^ 128) >>> N) % 2 ^ 8) = ((a >>> (L + N)) % 2 ^ 8) := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases hi : i < 8
  · simp only [hi, decide_true, Bool.true_and, show N + i < 128 by omega, Nat.add_assoc]
  · simp [hi]

theorem shufb_elem (w : Nat) (x y : BitVec w) (l n : Nat) (hn : n < 16) :
    (shufbElem (Sliceable.slice (⟨w, x⟩ : Bits) ((l : Int) * 128) 128)
      (Sliceable.slice (⟨w, y⟩ : Bits) ((l : Int) * 128) 128) (n : Int)).v.setWidth 8 =
      shufbByte x y (16 * l + n) := by
  have hL : ((l : Int) * 128).toNat = 128 * l := by omega
  have h8 : ((n : Int) * 8).toNat = 8 * n := by omega
  have hdiv : (16 * l + n) / 16 = l := by omega
  have hmsb : (BitVec.lane 8 (16 * l + n) y).msb = y.getLsbD (128 * l + 8 * n + 7) := by
    simp only [BitVec.lane, BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_extractLsb']
    simp only [show 8 - 1 < 8 from by decide, decide_true, Bool.true_and]
    congr 1; omega
  have hcond : ∀ Z : BitVec 8, ((⟨1, (Z >>> 7).setWidth 1⟩ : Bits) = ⟨1, 1#1⟩) ↔ Z.getLsbD 7 = true := by
    intro Z; simp only [Bits.mk.injEq, heq_eq_eq, true_and]; constructor
    · intro h; have := congrArg (·.getLsbD 0) h; simpa using this
    · intro h; ext j hj; have : j = 0 := by omega
      subst this; simpa using h
  have hc : IsaEq.eq (Sliceable.slice (Sliceable.slice (Sliceable.slice (⟨w, y⟩ : Bits) ((l : Int) * 128) 128)
      ((n : Int) * 8) 8) (8 - 1) 1) (Isa.bv 1 1) = y.getLsbD (128 * l + 8 * n + 7) := by
    rw [IsaEq.eq_bits, Bool.eq_iff_iff, decide_eq_true_iff, Sliceable.slice_mk, Sliceable.slice_mk, Sliceable.slice_mk]
    refine (hcond _).trans ?_
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, hL, h8, Int.reduceToNat,
      show (7 : Nat) < 8 from by decide, show 8 * n + 7 < 128 by omega, decide_true, Bool.true_and, ← Nat.add_assoc]
  unfold shufbElem shufbByte
  rw [hc, hmsb, hdiv]
  by_cases hb : y.getLsbD (128 * l + 8 * n + 7) = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hb), ite_eq_left_of_eq_true _ _ (eq_true hb)]; rfl
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hb), ite_eq_right_of_eq_false _ _ (eq_false hb)]
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    simp only [Sliceable.slice_mk, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.lane,
      BitVec.getLsbD_extractLsb', Isa.Unsigned, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, hL, h8,
      BitVec.extractLsb'_toNat, Int.reduceToNat, hj, decide_true, Bool.true_and]
    have hlog : (Isa.Log2 16).toNat = 4 := rfl
    rw [hlog, Nat.shiftRight_zero, nat_idx _ _ _ (by omega), show 8 * (16 * l + n) = 128 * l + 8 * n by omega,
      show (16 : Nat) = 2 ^ 4 from rfl]
    generalize hI : y.toNat >>> (128 * l + 8 * n) % 2 ^ 8 % 2 ^ 4 = I
    have hI16 : I < 16 := by rw [← hI]; exact Nat.mod_lt _ (by decide)
    rw [show ((I : Int) * 8).toNat = 8 * I by omega, decide_eq_true (by omega : 8 * I + j < 128), Bool.true_and]
    congr 1; omega

/-- A spec loop that sets byte `i` of a 128-bit zero to `E i`, for `i < 16`, is `BitVec.ofLaneFn`. -/
theorem lane_of (E : Nat → Bits) (f : Nat → BitVec 8) (h : ∀ n < 16, (E n).v.setWidth 8 = f n) :
    (List.range 16).foldl (fun s (i : Nat) => Isa.setSlice s (((0 : Int) + i) * 8) 8 (E i)) (Isa.Zero 128) =
      ⟨128, BitVec.ofLaneFn 128 8 f⟩ := by
  have hf : (fun s (i : Nat) => Isa.setSlice s (((0 : Int) + i) * 8) 8 (E i)) =
      (fun s (i : Nat) => Isa.setSlice s (((0 : Int) + i) * 8) 8 ((fun z : Int => E z.toNat) ((0 : Int) + i))) := by
    funext s i; simp only [Int.zero_add, Int.toNat_natCast]
  rw [hf]
  exact sliceFold_ofLanes (fun z => E z.toNat) f (fun n hn => by simp only [Int.toNat_natCast]; exact h n hn)

/-- A spec loop that sets lane `l` of 128 bits of a `k * 128`-bit zero to bytes `16 * l` to
`16 * l + 15` of `F` is `BitVec.ofLaneFn` of `F`. -/
theorem outer_of (k : Nat) (R : Nat → Bits) (F : Nat → BitVec 8)
    (h : ∀ l < k, R l = ⟨128, BitVec.ofLaneFn 128 8 (fun n => F (16 * l + n))⟩) :
    (List.range k).foldl (fun s (i : Nat) => Isa.setSlice s (((0 : Int) + i) * 128) 128 (R i))
      (Isa.Zero ((k * 128 : Nat) : Int)) = ⟨k * 128, BitVec.ofLaneFn (k * 128) 8 F⟩ := by
  have hz : Isa.Zero ((k * 128 : Nat) : Int) = ⟨k * 128, 0#(k * 128)⟩ := by simp only [Isa.Zero, Int.toNat_natCast]; rfl
  have hf : (fun s (i : Nat) => Isa.setSlice s (((0 : Int) + i) * 128) 128 (R i)) =
      (fun s (i : Nat) => Isa.setSlice s (((0 : Int) + i) * 128) 128 ((fun z : Int => R z.toNat) ((0 : Int) + i))) := by
    funext s i; simp only [Int.zero_add, Int.toNat_natCast]
  obtain ⟨v, hv, hb⟩ := getLsbD_sliceFold (k * 128) 128 (by decide) 128 rfl (fun z : Int => R z.toNat) k
  rw [hz, hf, hv]
  congr 1
  apply BitVec.eq_of_getLsbD_eq; intro b hb'
  rw [hb, BitVec.ofLaneFn, getLsbD_laneFold (k * 128) 8 (by decide)]
  simp only [Int.toNat_natCast]
  rw [h (b / 128) (by omega)]
  dsimp only
  rw [BitVec.setWidth_eq, BitVec.ofLaneFn, getLsbD_laneFold 128 8 (by decide),
    show 16 * (b / 128) + b % 128 / 8 = b / 8 by omega, show b % 128 % 8 = b % 8 by omega]
  simp only [hb', show b < 128 * k by omega, show b % 128 < 128 by omega,
    show b < 8 * (k * 128 / 8) by omega, decide_true, Bool.true_and]

theorem bind_pure_M {α β : Type} (x : α) (f : α → M β) : ((pure x : M α) >>= f) = f x := rfl

/-- The spec's `SHUFB` loop at any multiple of 128 bits is Kraken's `shuffleBytes`. -/
theorem Instr_SHUFB_run_k (σ : St) (k : Nat) (x y : BitVec (k * 128)) :
    (Instr_SHUFB_lanes 8 ((k * 128 : Nat) : Int) ⟨k * 128, x⟩ ⟨k * 128, y⟩).run σ =
      .ok (⟨k * 128, x.shuffleBytesN y⟩, σ) := by
  have hp2 : ∀ (c : Prop) [Decidable c] (s : Bits) (a b : Int) (X Y : Bits),
      (if c then (pure (ForInStep.yield (Isa.setSlice s a b X)) : M (ForInStep Bits))
        else pure (ForInStep.yield (Isa.setSlice s a b Y))) =
        pure (ForInStep.yield (Isa.setSlice s a b (if c then X else Y))) := by
    intro c _ s a b X Y; split <;> rfl
  have hk : Isa.div ((k * 128 : Nat) : Int) 128 = .ok (k : Int) := by
    simp only [Isa.div, show (0 ≤ ((k * 128 : Nat) : Int) ∧ (0 : Int) < 128) from ⟨by omega, by decide⟩]
    congr 1; push_cast; simp
  have d2 : Isa.div 128 8 = .ok 16 := rfl
  have hr : Isa.intRange 0 ((k : Int) - 1) = (List.range k).map (fun i : Nat => (0 : Int) + (i : Int)) := by
    simp only [Isa.intRange]; congr 2; omega
  have r2 : Isa.intRange 0 (16 - 1) = (List.range 16).map (fun i : Nat => (0 : Int) + i) := rfl
  simp only [Instr_SHUFB_lanes, run_bind, hk, d2, hp2, run_lift_ok, Outcome.bind, hr, r2, forIn_pure_yield_M,
    bind_pure_M]
  rw [outer_of k _ (shufbByte x y) ?h]
  · rfl
  intro l hl
  refine lane_of _ _ (fun n hn => ?_)
  rw [show ((0 : Int) + (l : Int)) = l by omega, show ((0 : Int) + (n : Int)) = n by omega]
  exact shufb_elem (k * 128) x y l n hn

/-- With `k0` (all elements selected) the spec's masked `SHUFB` loop is Kraken's `shuffleBytes`, at
up to 512 bits. -/
theorem Instr_SHUFB_m_run_k (σ : St) (k : Nat) (hk4 : k ≤ 4) (old : Bits) (x y : BitVec (k * 128))
    (c : Instruction_Context) (md : Bits) :
    (Instr_SHUFB_lanes_m 8 ((k * 128 : Nat) : Int) old (Isa.All_Ones 64) ⟨k * 128, x⟩ ⟨k * 128, y⟩ c md).run σ =
      .ok (⟨k * 128, x.shuffleBytesN y⟩, σ) := by
  have hp2 : ∀ (c : Prop) [Decidable c] (s : Bits) (a b : Int) (X Y : Bits),
      (if c then (pure (ForInStep.yield (Isa.setSlice s a b X)) : M (ForInStep Bits))
        else pure (ForInStep.yield (Isa.setSlice s a b Y))) =
        pure (ForInStep.yield (Isa.setSlice s a b (if c then X else Y))) := by
    intro c _ s a b X Y; split <;> rfl
  have hk : Isa.div ((k * 128 : Nat) : Int) 128 = .ok (k : Int) := by
    simp only [Isa.div, show (0 ≤ ((k * 128 : Nat) : Int) ∧ (0 : Int) < 128) from ⟨by omega, by decide⟩]
    congr 1; push_cast; simp
  have d2 : Isa.div 128 8 = .ok 16 := rfl
  have hr : Isa.intRange 0 ((k : Int) - 1) = (List.range k).map (fun i : Nat => (0 : Int) + (i : Int)) := by
    simp only [Isa.intRange]; congr 2; omega
  have r2 : Isa.intRange 0 (16 - 1) = (List.range 16).map (fun i : Nat => (0 : Int) + i) := rfl
  simp only [Instr_SHUFB_lanes_m, run_bind, hk, d2, hp2, run_lift_ok, Outcome.bind, hr, r2, forIn_pure_yield_M,
    bind_pure_M]
  rw [outer_of k _ (shufbByte x y) ?h]
  · rfl
  intro l hl
  refine lane_of _ _ (fun n hn => ?_)
  have hm : IsaEq.eq (Sliceable.slice (Isa.All_Ones 64) ((l : Int) * 16 + (n : Int)) 1) (Isa.bv 1 1) = true := by
    rw [show (l : Int) * 16 + (n : Int) = ((16 * l + n : Nat) : Int) by omega,
      show (1 : Int) = ((1 : Nat) : Int) from rfl, slice_allOnes (16 * l + n) 1 (by omega)]
    decide
  rw [show ((0 : Int) + (l : Int)) = l by omega, show ((0 : Int) + (n : Int)) = n by omega, hm, ite_eq_left_of_eq_true _ _ (eq_true rfl)]
  exact shufb_elem (k * 128) x y l n hn


theorem Instr_SHUFB_aw (aw : AvxWidth) (σ : St) (x y : BitVec aw.bits) :
    (Instr_SHUFB_lanes 8 (aw.bits : Int) ⟨aw.bits, x⟩ ⟨aw.bits, y⟩).run σ = .ok (⟨aw.bits, x.shuffleBytes y⟩, σ) := by
  rw [shuffleBytes_eq_N]
  cases aw
  · exact Instr_SHUFB_run_k σ 1 x y
  · exact Instr_SHUFB_run_k σ 2 x y
  · exact Instr_SHUFB_run_k σ 4 x y

theorem Instr_SHUFB_m_aw (aw : AvxWidth) (σ : St) (old : Bits) (x y : BitVec aw.bits) (c : Instruction_Context)
    (md : Bits) :
    (Instr_SHUFB_lanes_m 8 (aw.bits : Int) old (Isa.All_Ones 64) ⟨aw.bits, x⟩ ⟨aw.bits, y⟩ c md).run σ =
      .ok (⟨aw.bits, x.shuffleBytes y⟩, σ) := by
  rw [shuffleBytes_eq_N]
  cases aw
  · exact Instr_SHUFB_m_run_k σ 1 (by decide) old x y c md
  · exact Instr_SHUFB_m_run_k σ 2 (by decide) old x y c md
  · exact Instr_SHUFB_m_run_k σ 4 (by decide) old x y c md

/-- Kraken's register index in `VEX` form, for `xmm0` to `xmm15`. -/
theorem xidx_unsigned (r : RegMm) (h : r.num < 16) : Isa.Unsigned (xidx r.num) = (r.num : Int) := by
  rw [← eidx_unsigned r]
  simp only [xidx, eidx, show r.num / 16 = 0 by omega, show r.num / 8 % 2 = r.num / 8 by omega]

/-! ## Between registers -/

/-- Kraken's `vpshufb` on registers. -/
theorem interp_vpshufb_rr [Labels] {aw : AvxWidth} (d a b : AvxReg aw) (st : MachineData) (p : Std.Rco Int64)
    (post : MachineState → Prop) :
    (Kraken.run (.avx .W64 aw (.vpshufb (.avx d) (.avx a) (.avx b))) st p).All post ↔
      post ⟨st.setAvxReg d ((st.zmms.get a).shuffleBytes (st.zmms.get b)), p.upper⟩ :=
  Iff.rfl

/-- The VEX register forms of `vpshufb` at vector length `aw`. -/
def shufbVexRR (aw : AvxWidth) (dst src1 src2 : Bits) (d : Decode) : M Unit := do
  let s1 := (← rdW aw src1)
  let s2 := (← rdW aw src2)
  if (Logic.not (IsaEq.eq d.context.vex_pp (Isa.bv 2 0x1))) then
    Report_Invalid_Opcode
  else
    pure ()
  if (← cond_LockPrefix d.context) then Isa.raise 6
  if (← cond_ModeRealOrVirtual d.context) then Isa.raise 6
  if (← cond_CR4_OSXSAVE_0 d.context) then Isa.raise 6
  if (← cond_XCR0_AVX_0 d.context) then Isa.raise 6
  if (← cond_CR0_TS_1 d.context) then Isa.raise 7
  Next_IP_write d.ip
  let result := (← Instr_SHUFB_lanes 8 (aw.bits : Int) s1 s2)
  wrW aw dst result (Logic.or d.context.vex_prefix_present d.context.evex_prefix_present)

theorem shufb_pp (c : Instruction_Context) (hpp : c.vex_pp = Isa.bv 2 1) :
    Logic.not (IsaEq.eq c.vex_pp (Isa.bv 2 1)) = false := by
  rw [hpp]; decide

/-- The spec's VEX `vpshufb` on registers. -/
theorem shufbVexRR_run (aw : AvxWidth) (d a b : RegMm) (σ : St) (h : Inv σ) (hv : VexOn σ) (dc : Decode)
    (dst src1 src2 : Bits) (hd : Isa.Unsigned dst = (d.num : Int)) (ha : Isa.Unsigned src1 = (a.num : Int))
    (hb : Isa.Unsigned src2 = (b.num : Int)) (hpp : dc.context.vex_pp = Isa.bv 2 1)
    (hl : dc.context.lock_prefix_present = false) (hvex : dc.context.vex_prefix_present = true)
    (nip : BitVec 64) (hip : dc.ip = ⟨64, nip⟩) :
    (step (shufbVexRR aw dst src1 src2 dc)).run σ =
      .ok ((), vexPost d ((((σ.zmm a.fin).setWidth aw.bits).shuffleBytes
        ((σ.zmm b.fin).setWidth aw.bits)).setWidth 512) σ nip) := by
  have hτ := Inv_resetStep σ h
  have hvτ : VexOn (resetStep σ) := hv
  obtain ⟨-, -, c3⟩ := sse_conds _ hτ dc.context
  obtain ⟨m1, m2, m3⟩ := vex_conds _ hτ hvτ dc.context
  simp only [step, shufbVexRR, hip]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl]
  simp only [rdW_run aw _ hτ a src1 ha, rdW_run aw _ hτ b src2 hb, Outcome.bind, shufb_pp _ hpp]
  simp only [Outcome.bind, run_bind, cond_LockPrefix_run, hl, m1, m2, m3, c3,
    Bool.false_eq_true, ite_false, run_Next_IP_write, hvex, Logic.or_bool, Bool.true_or]
  rw [Instr_SHUFB_aw]
  simp only [Outcome.bind]
  rw [show ({ resetStep σ with nextIp := nip } : St) = popStart σ nip from rfl,
    wrW_run aw _ (popStart_inv σ _ h) hv d dst hd]
  simp only [Outcome.bind, run_Branch_Taken]
  rfl

/-- `vpshufb`'s VEX forms at vector length `aw` (xmm or ymm): register and memory. -/
def shufbVexRRForm (aw : AvxWidth) : FormName :=
  byWidth .VPSHUFB_XMMdq_XMMdq_XMMdq .VPSHUFB_YMMqq_YMMqq_YMMqq .VPSHUFB_YMMqq_YMMqq_YMMqq aw

def shufbVexMForm (aw : AvxWidth) : FormName :=
  byWidth .VPSHUFB_XMMdq_XMMdq_MEMdq .VPSHUFB_YMMqq_YMMqq_MEMqq .VPSHUFB_YMMqq_YMMqq_MEMqq aw

/-- What the encoder needs of a VEX form laid out as `vpshufb`'s. -/
structure VexShufForm (f : FormName) (mem : Bool) : Prop where
  ok : f.encoding.vexOk = true
  digits : f.digits = []
  modrm : f.encoding.modrm = some none
  memory : f.encoding.memory = mem
  w0 : (f.encoding.vex.getD { L := none, W := none, z := none }).W.getD false = false
  pp : ppOf f.encoding.mandatoryPrefix = 1

theorem shufbVexRRForm_ok (aw : AvxWidth) (hw : aw ≠ .W512) : VexShufForm (shufbVexRRForm aw) false := by
  cases aw
  · exact ⟨by decide, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨by decide, rfl, rfl, rfl, rfl, rfl⟩
  · exact absurd rfl hw

theorem shufbVexMForm_ok (aw : AvxWidth) (hw : aw ≠ .W512) : VexShufForm (shufbVexMForm aw) true := by
  cases aw
  · exact ⟨by decide, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨by decide, rfl, rfl, rfl, rfl, rfl⟩
  · exact absurd rfl hw

theorem shufbVexRRForm_run (aw : AvxWidth) (hw : aw ≠ .W512) (dc : Decode) : FormName.run (shufbVexRRForm aw) dc =
    shufbVexRR aw ((dc.context.rex_r4 ++ dc.context.rex_r3) ++ dc.reg) (dc.context.evex_v4 ++ dc.context.vvvv)
      (Calculate_RM dc.mod dc.rm dc.context) dc := by
  cases aw
  · exact (congrFun FormName.run_VPSHUFB_XMMdq_XMMdq_XMMdq dc).trans rfl
  · exact (congrFun FormName.run_VPSHUFB_YMMqq_YMMqq_YMMqq dc).trans rfl
  · exact absurd rfl hw

/-- The VEX register shapes of `vpshufb`: xmm or ymm, registers 0 to 15. -/
theorem shufb_rows_rrV (aw : AvxWidth) (hw : aw ≠ .W512) (d a b : AvxReg aw)
    (h16 : d.base.num < 16 ∧ a.base.num < 16 ∧ b.base.num < 16) (val : Val) :
    rows (.avx .W64 aw (.vpshufb (.avx d) (.avx a) (.avx b))) val =
      [vexRow (shufbVexRRForm aw) a.base.num [.reg d.base.num false false, .rmReg b.base.num false false]] := by
  show avx3Rows .vpshufb [] aw (.avx d) (.avx a) (.avx b) = _
  cases aw
  · simp only [avx3Rows, Avx3Forms.vpshufb, h16.1, h16.2.1, h16.2.2, and_self, ite_true, List.append_nil]; rfl
  · simp only [avx3Rows, Avx3Forms.vpshufb, h16.1, h16.2.1, h16.2.2, and_self, ite_true, List.append_nil]; rfl
  · exact absurd rfl hw

/-- What `encode` gives for a VEX `vpshufb` on registers: `src1` in `VEX.vvvv`. -/
theorem encode_shufb_rrV (aw : AvxWidth) (hw : aw ≠ .W512) (d a b : AvxReg aw)
    (h16 : d.base.num < 16 ∧ a.base.num < 16 ∧ b.base.num < 16) (choice : Nat) (val : Val) (e : Enc)
    (he : encode (.avx .W64 aw (.vpshufb (.avx d) (.avx a) (.avx b))) choice val = some e) :
    e.form = shufbVexRRForm aw ∧ VexLayout e ∧ e.bytes.length = e.ipOffset ∧ e.vexF.vvvv = a.base.num ∧
      e.vexF.pp = 1 ∧ e.fields.modrm = some (3, d.base.num % 8, b.base.num % 8) ∧
      e.fields.rexR = d.base.num / 8 ∧ e.fields.rexB = b.base.num / 8 := by
  obtain ⟨r, hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  rw [shufb_rows_rrV aw hw d a b h16, List.mem_singleton] at hr
  subst hr
  have hf := shufbVexRRForm_ok aw hw
  have hl := vexRow_layout _ _ _ _ _ e hm hf.ok h16.2.1 (by simp [Place.ok, h16.1, h16.2.2]) rfl
    (by simp [hf.digits, hf.modrm, Place.shape, Covers]) (fun _ => by simp [Place.kind, hf.memory])
  simp only [Row.encode, vexRow, hf.digits, List.nil_append, List.foldlM, Place.apply, Option.getD_none,
    Fields.finish, Fields.rex?, hf.w0] at hm
  simp at hm
  subst hm
  exact ⟨rfl, hl, by simp [Fields.vexBytes], rfl, hf.pp, rfl, rfl, rfl⟩

/-- Kraken's `vpshufb` on registers matches Intel's spec in the shapes it encodes with VEX (xmm or ymm,
registers 0 to 15): both shuffle the bytes of each 16-byte lane and clear the destination above the
vector length. -/
theorem shufb_rr_matchesV (aw : AvxWidth) (hw : aw ≠ .W512) (d a b : AvxReg aw)
    (h16 : d.base.num < 16 ∧ a.base.num < 16 ∧ b.base.num < 16) :
    MatchesSDM (.avx .W64 aw (.vpshufb (.avx d) (.avx a) (.avx b))) := by
  refine matches_of_stepVex _ _ (vex_feature _ rfl)
    (fun p choice e he => (encode_shufb_rrV aw hw d a b h16 choice _ e he).2.1)
    fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ hv => ⟨?_⟩
  obtain ⟨hf, -, hlen, hvv, hpp, hrm, hR, hB⟩ := encode_shufb_rrV aw hw d a b h16 choice _ e he
  have hu : p.lower.toBitVec + BitVec.ofNat 64 e.ipOffset = p.upper.toBitVec := by rw [hplaced.len, hlen]
  generalize hdc : e.decodeV e.vexF p.lower.toBitVec σ.ds = dc
  have hstep := shufbVexRR_run aw d.base a.base b.base σ hinv hv dc
    ((dc.context.rex_r4 ++ dc.context.rex_r3) ++ dc.reg) (dc.context.evex_v4 ++ dc.context.vvvv)
    (Calculate_RM dc.mod dc.rm dc.context)
    (by subst hdc; simp only [Enc.decodeV, Enc.decode, ctxV, ctx0, hrm, hR, Option.getD_some]
        exact xidx_unsigned _ h16.1)
    (by subst hdc; simp only [Enc.decodeV, ctxV, ctx0, hvv]; rw [vvvv_xidx _ h16.2.1]; exact xidx_unsigned _ h16.2.1)
    (by subst hdc; simp only [Enc.decodeV, Enc.decode, hrm, Option.getD_some]
        rw [Calculate_RM_reg _ _ h16.2.2 (by simp only [ctxV, hB]) rfl rfl]; exact xidx_unsigned _ h16.2.2)
    (by subst hdc; simp only [Enc.decodeV, ctxV, hpp]) (by subst hdc; rfl) (by subst hdc; rfl) p.upper.toBitVec
    (by subst hdc; rw [← hu]; rfl)
  rw [hrel.zmm, hrel.zmm, zmms_get, zmms_get] at hstep
  generalize hw' : (s₀.zmms.get a).shuffleBytes (s₀.zmms.get b) = w at hstep
  obtain ⟨hV, hk⟩ := zmms_set aw d w s₀.zmms
  have hr := vex_rel d w s₀ σ p.upper _ hinv hrel _ hV hk
  have hrun : Sdm.runAtV e p.lower.toBitVec σ = .ok ((), vexPost d.base (w.setWidth 512) σ p.upper.toBitVec) := by
    simp only [Sdm.runAtV, hf, shufbVexRRForm_run aw hw, hdc]; exact hstep
  refine ⟨false, fun _ => _, fun _ => _, ?_, fun _ => ⟨hr.1, rfl, hr.2⟩, fun post => ?_⟩
  · rw [hrun]; exact Outcome.picks_ok false fun _ => ((), vexPost d.base (w.setWidth 512) σ p.upper.toBitVec)
  · rw [interp_vpshufb_rr, hw']; exact Iff.rfl

/-- The EVEX register forms of `vpshufb` at vector length `aw`. -/
def shufbEvexRR (aw : AvxWidth) (dst src1 src2 : Bits) (d : Decode) : M Unit := do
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
  if (← cond_CR4_OSXSAVE_0 d.context) then Isa.raise 6
  if (← cond_XCR0_AVX_0 d.context) then Isa.raise 6
  if (← cond_CR0_TS_1 d.context) then Isa.raise 7
  Next_IP_write d.ip
  let result := (← Instr_SHUFB_lanes_m 8 (aw.bits : Int) old k s1 s2 d.context d.mod)
  wrW aw dst result (Logic.or d.context.vex_prefix_present d.context.evex_prefix_present)

theorem shufb_checkE (c : Instruction_Context) (hpp : c.vex_pp = Isa.bv 2 1) (hb : c.evex_b = Isa.bv 1 0) :
    Logic.not (Logic.and (IsaEq.eq c.vex_pp (Isa.bv 2 1)) (IsaEq.eq c.evex_b (Isa.bv 1 0))) = false := by
  rw [hpp, hb]; decide

/-- The spec's EVEX `vpshufb` on registers. -/
theorem shufbEvexRR_run (aw : AvxWidth) (d a b : RegMm) (σ : St) (h : Inv σ) (hv : VexOn σ) (dc : Decode)
    (dst src1 src2 : Bits) (hd : Isa.Unsigned dst = (d.num : Int)) (ha : Isa.Unsigned src1 = (a.num : Int))
    (hb2 : Isa.Unsigned src2 = (b.num : Int)) (hpp : dc.context.vex_pp = Isa.bv 2 1)
    (hb : dc.context.evex_b = Isa.bv 1 0) (haaa : dc.context.evex_aaa = Isa.bv 3 0)
    (hl : dc.context.lock_prefix_present = false) (he : dc.context.evex_prefix_present = true)
    (nip : BitVec 64) (hip : dc.ip = ⟨64, nip⟩) :
    (step (shufbEvexRR aw dst src1 src2 dc)).run σ =
      .ok ((), vexPost d ((((σ.zmm a.fin).setWidth aw.bits).shuffleBytes
        ((σ.zmm b.fin).setWidth aw.bits)).setWidth 512) σ nip) := by
  have hτ := Inv_resetStep σ h
  have hvτ : VexOn (resetStep σ) := hv
  obtain ⟨-, -, c3⟩ := sse_conds _ hτ dc.context
  obtain ⟨m1, m2, m3⟩ := vex_conds _ hτ hvτ dc.context
  simp only [step, shufbEvexRR, hip]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl]
  simp only [rdW_run aw _ hτ d dst hd, rdW_run aw _ hτ a src1 ha, rdW_run aw _ hτ b src2 hb2, Outcome.bind, haaa,
    Read_Mask_zero, shufb_checkE _ hpp hb]
  simp only [Outcome.bind, run_bind, cond_LockPrefix_run, hl, m1, m2, m3, c3,
    Bool.false_eq_true, ite_false, run_Next_IP_write, he, Logic.or_bool, Bool.or_true]
  rw [Instr_SHUFB_m_aw]
  simp only [Outcome.bind]
  rw [show ({ resetStep σ with nextIp := nip } : St) = popStart σ nip from rfl,
    wrW_run aw _ (popStart_inv σ _ h) hv d dst hd]
  simp only [Outcome.bind, run_Branch_Taken]
  rfl

/-- `vpshufb`'s EVEX register form at vector length `aw`. -/
def shufbFormRR (aw : AvxWidth) : FormName := Avx3Forms.vpshufb.evexRR aw

theorem shufbFormRR_ok (aw : AvxWidth) : EvexMovForm (shufbFormRR aw) false := by
  cases aw <;> exact ⟨by decide, rfl, rfl, rfl, rfl⟩

theorem shufbFormRR_run (aw : AvxWidth) (dc : Decode) : FormName.run (shufbFormRR aw) dc =
    shufbEvexRR aw ((dc.context.rex_r4 ++ dc.context.rex_r3) ++ dc.reg) (dc.context.evex_v4 ++ dc.context.vvvv)
      (Calculate_RM dc.mod dc.rm dc.context) dc := by
  cases aw
  · exact (congrFun FormName.run_VPSHUFB_XMMu8_MASKmskw_XMMu8_XMMu8_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPSHUFB_YMMu8_MASKmskw_YMMu8_YMMu8_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPSHUFB_ZMMu8_MASKmskw_ZMMu8_ZMMu8_AVX512_MASK dc).trans rfl

/-- The EVEX register shapes of `vpshufb`: those VEX does not reach. -/
theorem shufb_rows_rrE (aw : AvxWidth) (d a b : AvxReg aw)
    (hE : ¬ (aw ≠ .W512 ∧ d.base.num < 16 ∧ a.base.num < 16 ∧ b.base.num < 16)) (val : Val) :
    rows (.avx .W64 aw (.vpshufb (.avx d) (.avx a) (.avx b))) val =
      [evexRow (shufbFormRR aw) a.base.num [.reg d.base.num false false, .rmReg b.base.num false false]] := by
  show avx3Rows .vpshufb [] aw (.avx d) (.avx a) (.avx b) = _
  have hE' : ¬ (d.base.num < 16 ∧ a.base.num < 16 ∧ b.base.num < 16) ∨ aw = .W512 := by
    by_cases h : aw = .W512
    · exact .inr h
    · exact .inl fun h' => hE ⟨h, h'⟩
  cases aw
  · simp only [avx3Rows, Avx3Forms.vpshufb, List.append_nil]
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by simpa using hE'))]; rfl
  · simp only [avx3Rows, Avx3Forms.vpshufb, List.append_nil]
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by simpa using hE'))]; rfl
  · rfl

/-- What `encode` gives for an EVEX `vpshufb` on registers: `src1` in `EVEX.vvvv`. -/
theorem encode_shufb_rrE (aw : AvxWidth) (d a b : AvxReg aw)
    (hE : ¬ (aw ≠ .W512 ∧ d.base.num < 16 ∧ a.base.num < 16 ∧ b.base.num < 16)) (choice : Nat) (val : Val) (e : Enc)
    (he : encode (.avx .W64 aw (.vpshufb (.avx d) (.avx a) (.avx b))) choice val = some e) :
    e.form = shufbFormRR aw ∧ EvexLayout e ∧ e.bytes.length = e.ipOffset ∧ e.evexF.vvvv = a.base.num ∧
      e.fields.rexW = false ∧ e.fields.rexX = 0 ∧ e.fields.modrm = some (3, d.base.num % 8, b.base.num % 8) ∧
      e.fields.rexR = d.base.num / 8 ∧ e.fields.rexB = b.base.num / 8 ∧ e.evexF.pp = 1 := by
  obtain ⟨r, hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  rw [shufb_rows_rrE aw d a b hE, List.mem_singleton] at hr
  subst hr
  have hf := shufbFormRR_ok aw
  have hd := RegMm.num_lt32 d.base
  have ha := RegMm.num_lt32 a.base
  have hb := RegMm.num_lt32 b.base
  have hl := evexRow_layout _ _ _ _ _ e false hm hf.ok ha (by simp [Place.okE, hd, hb]) rfl
    (by simp [hf.digits, hf.modrm, Place.shape, Covers]) (fun _ => by simp [Place.kind, hf.memory])
  simp only [Row.encode, evexRow, hf.digits, List.nil_append, List.foldlM, Place.apply, Option.getD_none,
    Fields.finish, Fields.rex?, hf.w0] at hm
  simp at hm
  subst hm
  exact ⟨rfl, hl, by simp, rfl, rfl, rfl, rfl, rfl, rfl, by cases aw <;> rfl⟩

/-- Kraken's `vpshufb` on registers matches Intel's spec in the shapes it encodes with EVEX (zmm, or a
register from 16 to 31): both shuffle the bytes of each 16-byte lane and clear the destination above
the vector length. -/
theorem shufb_rr_matchesE (aw : AvxWidth) (d a b : AvxReg aw)
    (hE : ¬ (aw ≠ .W512 ∧ d.base.num < 16 ∧ a.base.num < 16 ∧ b.base.num < 16)) :
    MatchesSDM (.avx .W64 aw (.vpshufb (.avx d) (.avx a) (.avx b))) := by
  refine matches_of_stepEvex _ _ (vex_feature _ rfl)
    (fun p choice e he => (encode_shufb_rrE aw d a b hE choice _ e he).2.1)
    fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ hv => ⟨?_⟩
  obtain ⟨hf, -, hlen, hvv, hW, hX, hrm, hR, hB, hpp⟩ := encode_shufb_rrE aw d a b hE choice _ e he
  have hu : p.lower.toBitVec + BitVec.ofNat 64 e.ipOffset = p.upper.toBitVec := by rw [hplaced.len, hlen]
  have ha := RegMm.num_lt32 a.base
  have hb := RegMm.num_lt32 b.base
  generalize hdc : e.decodeE e.evexF p.lower.toBitVec σ.ds σ.cpuidApxF = dc
  have hstep := shufbEvexRR_run aw d.base a.base b.base σ hinv hv dc
    ((dc.context.rex_r4 ++ dc.context.rex_r3) ++ dc.reg) (dc.context.evex_v4 ++ dc.context.vvvv)
    (Calculate_RM dc.mod dc.rm dc.context)
    (by subst hdc; simp only [Enc.decodeE, Enc.decode, ctxE, hrm, hR, Option.getD_some, reg_eidx, eidx_unsigned])
    (by subst hdc; simp only [Enc.decodeE, ctxE, hvv]; exact vidx_unsigned _ ha)
    (by subst hdc; simp only [Enc.decodeE, Enc.decode, hrm, Option.getD_some]
        rw [Calculate_RM_evex _ _ hb (by simp only [ctxE, hB]) (by simp only [ctxE, hX, hB, Nat.zero_add,
          Nat.div_div_eq_div_mul]) rfl, eidx_unsigned])
    (by subst hdc; simp only [Enc.decodeE, ctxE, hpp]) (by subst hdc; rfl) (by subst hdc; rfl) (by subst hdc; rfl)
    (by subst hdc; rfl) p.upper.toBitVec (by subst hdc; rw [← hu]; rfl)
  rw [hrel.zmm, hrel.zmm, zmms_get, zmms_get] at hstep
  generalize hw : (s₀.zmms.get a).shuffleBytes (s₀.zmms.get b) = w at hstep
  obtain ⟨hV, hk⟩ := zmms_set aw d w s₀.zmms
  have hr := vex_rel d w s₀ σ p.upper _ hinv hrel _ hV hk
  have hrun : Sdm.runAtE e p.lower.toBitVec σ = .ok ((), vexPost d.base (w.setWidth 512) σ p.upper.toBitVec) := by
    simp only [Sdm.runAtE, hf, shufbFormRR_run, hdc]; exact hstep
  refine ⟨false, fun _ => _, fun _ => _, ?_, fun _ => ⟨hr.1, rfl, hr.2⟩, fun post => ?_⟩
  · rw [hrun]; exact Outcome.picks_ok false fun _ => ((), vexPost d.base (w.setWidth 512) σ p.upper.toBitVec)
  · rw [interp_vpshufb_rr, hw]; exact Iff.rfl

/-! ## With a memory source -/

/-- Kraken's `vpshufb` with a memory source: the load must succeed, at any alignment. -/
theorem interp_vpshufb_mem [Labels] (ad : Width) {aw : AvxWidth} (d a : AvxReg aw) (m : AddrExpr) (st : MachineData)
    (p : Std.Rco Int64) (dp : Int64) (hd : m.disp.interp! p = dp) (post : MachineState → Prop) :
    (Kraken.run (.avx ad aw (.vpshufb (.avx d) (.avx a) (.mem m))) st p).All post ↔
      ∃ i, Mem.loadInt st.dmem (memAddrA ad st.regs.get64 p.upper.toBitVec m dp) aw.bytes = some i ∧
        post ⟨st.setAvxReg d ((st.zmms.get a).shuffleBytes (BitVec.ofInt aw.bits i)), p.upper⟩ := by
  simp only [Kraken.run, Instr.interp, AvxOperation.interp, AvxRegOrMem.interp, MachineData.setAvx, Kraken.Effects.All]
  simp only [interp_addrA hd, zeroExtend_memAddr, MachineData.loadAvx_eq, Bool.false_and,
    Bool.false_eq_true, ite_false]
  rw [Kraken.Effects.All_require_read_access]
  cases Mem.loadInt st.dmem (memAddrA ad st.regs.get64 p.upper.toBitVec m dp) aw.bytes with
  | none => simp [Kraken.Effects.All]
  | some i => simp; rfl

/-- The spec's read of a whole `aw`-bit vector, where Kraken's load succeeds. -/
theorem Logical_Mem_Read_detW (aw : AvxWidth) (st : MachineState) (σ : St) (h : Inv σ) (hr : Rel st σ)
    (seg : Segment) (hseg : NullData seg) (a : BitVec 64) (i : Int)
    (hload : Mem.loadInt st.data.dmem a aw.bytes = some i) :
    ((Logical_Mem_Read seg ⟨64, a⟩ (aw.bits : Int)).run σ).Det (⟨aw.bits, BitVec.ofInt aw.bits i⟩, σ) := by
  have hn0 : 0 < aw.bytes := by cases aw <;> decide
  obtain ⟨hl0, hln⟩ := low_of_load _ hr.memLow a aw.bytes hn0 i hload
  rw [← hr.mem] at hload
  have := Logical_Mem_Read_det_sz σ h seg hseg a aw.bytes hn0 (by cases aw <;> decide) .Memory_Read
    (by decide) i hload hl0 hln
  cases aw <;> exact this

/-- The spec's read of a whole `aw`-bit vector faults where Kraken's load fails. -/
theorem Logical_Mem_Read_faultW (aw : AvxWidth) (st : MachineState) (σ : St) (h : Inv σ) (hr : Rel st σ)
    (seg : Segment) (hseg : NullData seg) (a : BitVec 64) (P : Bits × St → Prop)
    (hQ : ¬ ∃ i, Mem.loadInt st.data.dmem a aw.bytes = some i) :
    ¬ ((Logical_Mem_Read seg ⟨64, a⟩ (aw.bits : Int)).run σ).All P := by
  rw [aw.bits_int']
  exact Logical_Mem_Read_faultN aw.bytes (by cases aw <;> decide) st σ h hr seg hseg a P hQ

/-! ### VEX -/

/-- The VEX memory forms of `vpshufb` at vector length `aw`. -/
def shufbVexMem (aw : AvxWidth) (dst src1 : Bits) (d : Decode) : M Unit := do
  let (ea_offset, segment, next_ip0, is_rip_relative, _) := (← Effective_Address d.address_size d.context d.mod d.rm (1 : Int) d.ip)
  let s1 := (← rdW aw src1)
  let effective_address := (Handle_RIP_Relative_Address d.address_size is_rip_relative ea_offset next_ip0)
  if (Logic.not (IsaEq.eq d.context.vex_pp (Isa.bv 2 0x1))) then
    Report_Invalid_Opcode
  else
    pure ()
  if (← cond_LockPrefix d.context) then Isa.raise 6
  if (← cond_ModeRealOrVirtual d.context) then Isa.raise 6
  if (← cond_CR4_OSXSAVE_0 d.context) then Isa.raise 6
  if (← cond_XCR0_AVX_0 d.context) then Isa.raise 6
  if (← cond_CR0_TS_1 d.context) then Isa.raise 7
  let s2 := (← Logical_Mem_Read segment effective_address (aw.bits : Int))
  Next_IP_write next_ip0
  let result := (← Instr_SHUFB_lanes 8 (aw.bits : Int) s1 s2)
  wrW aw dst result (Logic.or d.context.vex_prefix_present d.context.evex_prefix_present)

/-- What VEX `vpshufb` with a memory source does after the read of `v`. -/
def shufbVexMemTail (aw : AvxWidth) (dst : Bits) (nip : BitVec 64) (x v : Bits) : M Unit := do
  Next_IP_write ⟨64, nip⟩
  let r ← Instr_SHUFB_lanes 8 (aw.bits : Int) x v
  wrW aw dst r true
  unless (← Branch_Taken) do RIP_write (← Next_IP)

theorem shufbVexMForm_run (aw : AvxWidth) (hw : aw ≠ .W512) (dc : Decode) : FormName.run (shufbVexMForm aw) dc =
    shufbVexMem aw ((dc.context.rex_r4 ++ dc.context.rex_r3) ++ dc.reg) (dc.context.evex_v4 ++ dc.context.vvvv) dc := by
  cases aw
  · exact (congrFun FormName.run_VPSHUFB_XMMdq_XMMdq_MEMdq dc).trans rfl
  · exact (congrFun FormName.run_VPSHUFB_YMMqq_YMMqq_MEMqq dc).trans rfl
  · exact absurd rfl hw

/-- The spec's VEX `vpshufb` with a memory source, up to the memory read. -/
theorem shufbVexMem_step (aw : AvxWidth) (a : RegMm) (σ : St) (h : Inv σ) (hv : VexOn σ) (dc : Decode)
    (dst src1 : Bits) (ha : Isa.Unsigned src1 = (a.num : Int)) (md rm : Nat)
    (hmod : dc.mod = Isa.bv 2 md) (hrm : dc.rm = Isa.bv 3 rm) {ad : Width} (has : dc.address_size = ad.bits)
    (hpp : dc.context.vex_pp = Isa.bv 2 1) (hl : dc.context.lock_prefix_present = false)
    (hvex : dc.context.vex_prefix_present = true)
    (ip addr nip : BitVec 64) (hip : dc.ip = ⟨64, ip⟩) {u : Bool}
    (hEA : EAIsNA (resetStep σ) 1 ad dc.context md rm ip nip nip addr u) :
    ∃ seg : Segment, NullData seg ∧
      (step (shufbVexMem aw dst src1 dc)).run σ =
        ((Logical_Mem_Read seg ⟨64, addr⟩ (aw.bits : Int)).run (resetStep σ)).bind
          fun r => (shufbVexMemTail aw dst nip ⟨aw.bits, (σ.zmm a.fin).setWidth aw.bits⟩ r.1).run r.2 := by
  obtain ⟨ea, seg, rr, hE, hseg, hH⟩ := hEA
  refine ⟨seg, hseg, ?_⟩
  have hτ := Inv_resetStep σ h
  have hvτ : VexOn (resetStep σ) := hv
  obtain ⟨-, -, c3⟩ := sse_conds _ hτ dc.context
  obtain ⟨m1, m2, m3⟩ := vex_conds _ hτ hvτ dc.context
  simp only [step, shufbVexMem, has, hmod, hrm, hip]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl, hE]
  simp only [Outcome.bind, hH, rdW_run aw _ hτ a src1 ha, shufb_pp _ hpp]
  simp only [Outcome.bind, run_bind, cond_LockPrefix_run, hl, m1, m2, m3, c3,
    Bool.false_eq_true, ite_false, hvex, Logic.or_bool, Bool.true_or, Outcome.bind_assoc, shufbVexMemTail]
  rfl

theorem shufbVexMemTail_run (aw : AvxWidth) (d : RegMm) (σ : St) (h : Inv σ) (hv : VexOn σ) (dst : Bits)
    (hd : Isa.Unsigned dst = (d.num : Int)) (nip : BitVec 64) (x v : BitVec aw.bits) :
    (shufbVexMemTail aw dst nip ⟨aw.bits, x⟩ ⟨aw.bits, v⟩).run (resetStep σ) =
      .ok ((), vexPost d ((x.shuffleBytes v).setWidth 512) σ nip) := by
  simp only [shufbVexMemTail, run_bind, Outcome.bind, run_Next_IP_write, Instr_SHUFB_aw]
  rw [show ({ resetStep σ with nextIp := nip } : St) = popStart σ nip from rfl,
    wrW_run aw _ (popStart_inv σ _ h) hv d dst hd]
  simp only [Outcome.bind, run_Branch_Taken]
  rfl

/-- The VEX memory shapes of `vpshufb` at 64 bits: xmm or ymm, registers 0 to 15. -/
theorem shufb_rows_mV (aw : AvxWidth) (hw : aw ≠ .W512) (d a : AvxReg aw)
    (h16 : d.base.num < 16 ∧ a.base.num < 16) (m : AddrExpr) (val : Val) :
    rows (.avx .W64 aw (.vpshufb (.avx d) (.avx a) (.mem m))) val =
      [vexRow (shufbVexMForm aw) a.base.num [.reg d.base.num false false, .rmMem m]] := by
  show avx3Rows .vpshufb [] aw (.avx d) (.avx a) (.mem m) = _
  cases aw
  · simp only [avx3Rows, Avx3Forms.vpshufb, h16.1, h16.2, and_self, ite_true, List.append_nil]; rfl
  · simp only [avx3Rows, Avx3Forms.vpshufb, h16.1, h16.2, and_self, ite_true, List.append_nil]; rfl
  · exact absurd rfl hw

/-- The VEX memory shapes of `vpshufb` at address size `ad`: the VEX row, with a `67` at 32 bits. -/
theorem shufb_rows_mVA {ad : Width} (had : AddrW ad) (aw : AvxWidth) (hw : aw ≠ .W512) (d a : AvxReg aw)
    (h16 : d.base.num < 16 ∧ a.base.num < 16) (m : AddrExpr) (val : Val) :
    ∀ q ∈ rows (.avx ad aw (.vpshufb (.avx d) (.avx a) (.mem m))) val,
      q = (vexRow (shufbVexMForm aw) a.base.num [.reg d.base.num false false, .rmMem m]).withAsz (ad == .W32) := by
  intro q hq
  rcases had with rfl | rfl
  · have hr : rows (.avx .W32 aw (.vpshufb (.avx d) (.avx a) (.mem m))) val =
        rows32 (some m) [vexRow (shufbVexMForm aw) a.base.num [.reg d.base.num false false, .rmMem m]] := by
      rw [← shufb_rows_mV aw hw d a h16 m val]; rfl
    rw [hr] at hq; unfold rows32 at hq
    split at hq
    · simp only [List.map_cons, List.map_nil, List.mem_singleton] at hq; exact hq
    · cases hq
  · rw [shufb_rows_mV aw hw d a h16 m, List.mem_singleton] at hq
    rw [hq]; rfl

/-- Kraken's `vpshufb` with a memory source matches Intel's spec in the shapes it encodes with VEX (xmm
or ymm, registers 0 to 15), for every memory operand in scope: both fault when the vector is not
mapped, with no alignment check; otherwise both shuffle the bytes of each 16-byte lane. -/
theorem shufb_mem_matchesVA {ad : Width} (had : AddrW ad) (aw : AvxWidth) (hw : aw ≠ .W512) (d a : AvxReg aw)
    (h16 : d.base.num < 16 ∧ a.base.num < 16) (m : AddrExpr) :
    MatchesSDM (.avx ad aw (.vpshufb (.avx d) (.avx a) (.mem m))) := by
  have hf := shufbVexMForm_ok aw hw
  refine matches_of_faultVexA _ _ (vex_feature _ rfl)
    (fun p choice e he => (encode_vpaddd_mA _ _ d.base a.base h16.1 h16.2 m choice _ e _
      (shufb_rows_mVA had aw hw d a h16 m _) hf.digits hf.ok hf.modrm hf.memory hf.pp he).2.1)
    fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ hv => ⟨?_⟩
  obtain ⟨hform, -, hasz, hvv, hpp, wide, md, rm, b, x, tail, hm, hrm, hR, hB, hX, pre, hpre, hbytes, h15⟩ :=
    encode_vpaddd_mA _ _ d.base a.base h16.1 h16.2 m choice _ e _ (shufb_rows_mVA had aw hw d a h16 m _) hf.digits
      hf.ok hf.modrm hf.memory hf.pp he
  obtain ⟨dp, hdp, hEA⟩ := ea_mem_atNG σ hinv e p hplaced hrel _ wide 1 m md rm b x tail
    (by rw [memFieldsN_one]; exact hm) _ (by rw [← hB, ← hX]; exact MemCtx.ofEncVA e e.vexF p.lower.toBitVec σ.ds) ad had
    pre [] hbytes h15
  have hup : p.lower.toBitVec + BitVec.ofNat 64 (pre.length + tail.length) = p.upper.toBitVec := by
    rw [hplaced.len, hbytes]; simp
  rw [hup, hpre] at hEA
  generalize hdc : e.decodeVA e.vexF p.lower.toBitVec σ.ds = dc at hEA
  have hdst : Isa.Unsigned ((dc.context.rex_r4 ++ dc.context.rex_r3) ++ dc.reg) = (d.base.num : Int) := by
    subst hdc; simp only [Enc.decodeVA, Enc.decode, ctxVA, ctxV, ctx0, hrm, hR, Option.getD_some]
    exact xidx_unsigned _ h16.1
  obtain ⟨seg, hseg, hstep⟩ := shufbVexMem_step aw a.base σ hinv hv dc
    ((dc.context.rex_r4 ++ dc.context.rex_r3) ++ dc.reg) (dc.context.evex_v4 ++ dc.context.vvvv)
    (by subst hdc; simp only [Enc.decodeVA, ctxVA, ctxV, ctx0, hvv]; rw [vvvv_xidx _ h16.2]
        exact xidx_unsigned _ h16.2) md rm
    (by subst hdc; simp only [Enc.decodeVA, Enc.decode, hrm, Option.getD_some])
    (by subst hdc; simp only [Enc.decodeVA, Enc.decode, hrm, Option.getD_some])
    (by subst hdc; exact Enc.addressSize_eq e had hasz)
    (by subst hdc; simp only [Enc.decodeVA, ctxVA, ctxV, hpp]) (by subst hdc; rfl) (by subst hdc; rfl)
    _ _ _ (by subst hdc; rfl) hEA
  rw [hrel.zmm, zmms_get] at hstep
  generalize hA : memAddrA ad s₀.regs.get64 p.upper.toBitVec m dp = A at hstep
  have hrun : Sdm.runAtVA e p.lower.toBitVec σ =
      (step (FormName.run e.form (e.decodeVA e.vexF p.lower.toBitVec σ.ds))).run σ := rfl
  rw [hform, shufbVexMForm_run aw hw, hdc, hstep] at hrun
  have hK := interp_vpshufb_mem ad d a m s₀ p dp hdp
  rw [hA] at hK
  cases hl : Mem.loadInt s₀.dmem A aw.bytes with
  | none =>
    refine ⟨False, false, fun _ => σ, fun _ => ⟨s₀, p.upper⟩, fun post => ?_, fun _ P => ?_, fun h => h.elim⟩
    · rw [hK]; simp [hl]
    · rw [hrun, Outcome.All_bind]
      exact Logical_Mem_Read_faultW aw ⟨s₀, p.lower⟩ _ (Inv_resetStep σ hinv) (Rel_resetStep _ σ hrel) seg hseg A _
        (by simp [hl])
  | some i =>
    generalize hw' : (s₀.zmms.get a).shuffleBytes (BitVec.ofInt aw.bits i) = w
    obtain ⟨hV, hk⟩ := zmms_set aw d w s₀.zmms
    have hr := vex_rel d w s₀ σ p.upper _ hinv hrel _ hV hk
    refine ⟨True, false, fun _ => vexPost d.base (w.setWidth 512) σ p.upper.toBitVec,
      fun _ => ⟨s₀.setAvxReg d w, p.upper⟩, fun post => ?_, fun hQ => absurd trivial hQ,
      fun _ => ⟨fun P => ?_, fun _ => ⟨hr.1, rfl, hr.2⟩⟩⟩
    · rw [hK]; simp [hl, Pick.all, hw']
    · rw [hrun]
      have hm' := Logical_Mem_Read_detW aw ⟨s₀, p.lower⟩ _ (Inv_resetStep σ hinv) (Rel_resetStep _ _ hrel) seg hseg
        A i hl
      have ht := shufbVexMemTail_run aw d.base σ hinv hv _ hdst p.upper.toBitVec (s₀.zmms.get a)
        (BitVec.ofInt aw.bits i)
      rw [hw'] at ht
      exact (hm'.bind_det (Outcome.det_of_eq ht)).all P

/-! ### EVEX -/

/-- The EVEX memory forms of `vpshufb` at vector length `aw`. -/
def shufbEvexMem (aw : AvxWidth) (dst src1 : Bits) (d : Decode) : M Unit := do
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
  if (← cond_CR4_OSXSAVE_0 d.context) then Isa.raise 6
  if (← cond_XCR0_AVX_0 d.context) then Isa.raise 6
  if (← cond_CR0_TS_1 d.context) then Isa.raise 7
  let s2 := (← Logical_Mem_Read segment effective_address (aw.bits : Int))
  Next_IP_write next_ip0
  let result := (← Instr_SHUFB_lanes_m 8 (aw.bits : Int) old k s1 s2 d.context d.mod)
  wrW aw dst result (Logic.or d.context.vex_prefix_present d.context.evex_prefix_present)

/-- What EVEX `vpshufb` with a memory source does after the read of `v`. -/
def shufbEvexMemTail (aw : AvxWidth) (dst old a : Bits) (dc : Decode) (nip : BitVec 64) (v : Bits) : M Unit := do
  Next_IP_write ⟨64, nip⟩
  let r ← Instr_SHUFB_lanes_m 8 (aw.bits : Int) old (Isa.All_Ones 64) a v dc.context dc.mod
  wrW aw dst r true
  unless (← Branch_Taken) do RIP_write (← Next_IP)

/-- The spec's EVEX `vpshufb` with a memory source, up to the memory read. -/
theorem shufbEvexMem_step (aw : AvxWidth) (d a : RegMm) (σ : St) (h : Inv σ) (hv : VexOn σ) (dc : Decode)
    (dst src1 : Bits) (hd : Isa.Unsigned dst = (d.num : Int)) (ha : Isa.Unsigned src1 = (a.num : Int)) (md rm : Nat)
    (hmod : dc.mod = Isa.bv 2 md) (hrm : dc.rm = Isa.bv 3 rm) {ad : Width} (has : dc.address_size = ad.bits)
    (hpp : dc.context.vex_pp = Isa.bv 2 1) (hb : dc.context.evex_b = Isa.bv 1 0)
    (haaa : dc.context.evex_aaa = Isa.bv 3 0) (hl : dc.context.lock_prefix_present = false)
    (he : dc.context.evex_prefix_present = true)
    (ip addr nip : BitVec 64) (hip : dc.ip = ⟨64, ip⟩) {u : Bool}
    (hEA : EAIsNA (resetStep σ) (aw.bytes : Int) ad dc.context md rm ip nip nip addr u) :
    ∃ seg : Segment, NullData seg ∧
      (step (shufbEvexMem aw dst src1 dc)).run σ =
        ((Logical_Mem_Read seg ⟨64, addr⟩ (aw.bits : Int)).run (resetStep σ)).bind
          fun r => (shufbEvexMemTail aw dst ⟨aw.bits, (σ.zmm d.fin).setWidth aw.bits⟩
            ⟨aw.bits, (σ.zmm a.fin).setWidth aw.bits⟩ dc nip r.1).run r.2 := by
  obtain ⟨ea, seg, rr, hE, hseg, hH⟩ := hEA
  refine ⟨seg, hseg, ?_⟩
  have hτ := Inv_resetStep σ h
  have hvτ : VexOn (resetStep σ) := hv
  obtain ⟨-, -, c3⟩ := sse_conds _ hτ dc.context
  obtain ⟨m1, m2, m3⟩ := vex_conds _ hτ hvτ dc.context
  simp only [step, shufbEvexMem, has, hmod, hrm, hip]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl, hE]
  simp only [Outcome.bind, hH, rdW_run aw _ hτ d dst hd, rdW_run aw _ hτ a src1 ha, haaa, Read_Mask_zero,
    shufb_checkE _ hpp hb]
  simp only [Outcome.bind, run_bind, cond_LockPrefix_run, hl, m1, m2, m3, c3,
    Bool.false_eq_true, ite_false, he, Logic.or_bool, Bool.or_true, Outcome.bind_assoc, shufbEvexMemTail]
  rfl

theorem shufbEvexMemTail_run (aw : AvxWidth) (d : RegMm) (σ : St) (h : Inv σ) (hv : VexOn σ) (dst : Bits)
    (hd : Isa.Unsigned dst = (d.num : Int)) (dc : Decode) (nip : BitVec 64) (old : Bits) (x v : BitVec aw.bits) :
    (shufbEvexMemTail aw dst old ⟨aw.bits, x⟩ dc nip ⟨aw.bits, v⟩).run (resetStep σ) =
      .ok ((), vexPost d ((x.shuffleBytes v).setWidth 512) σ nip) := by
  simp only [shufbEvexMemTail, run_bind, Outcome.bind, run_Next_IP_write, Instr_SHUFB_m_aw]
  rw [show ({ resetStep σ with nextIp := nip } : St) = popStart σ nip from rfl,
    wrW_run aw _ (popStart_inv σ _ h) hv d dst hd]
  simp only [Outcome.bind, run_Branch_Taken]
  rfl

/-- `vpshufb`'s EVEX memory form at vector length `aw`. -/
def shufbFormM (aw : AvxWidth) : FormName := Avx3Forms.vpshufb.evexRM aw

theorem shufbFormM_ok (aw : AvxWidth) :
    EvexMovForm (shufbFormM aw) true ∧ (shufbFormM aw).encoding.disp8n = aw.bytes := by
  cases aw <;> exact ⟨⟨by decide, rfl, rfl, rfl, rfl⟩, rfl⟩

theorem shufbFormM_run (aw : AvxWidth) (dc : Decode) : FormName.run (shufbFormM aw) dc =
    shufbEvexMem aw ((dc.context.rex_r4 ++ dc.context.rex_r3) ++ dc.reg) (dc.context.evex_v4 ++ dc.context.vvvv) dc := by
  cases aw
  · exact (congrFun FormName.run_VPSHUFB_XMMu8_MASKmskw_XMMu8_MEMu8_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPSHUFB_YMMu8_MASKmskw_YMMu8_MEMu8_AVX512_MASK dc).trans rfl
  · exact (congrFun FormName.run_VPSHUFB_ZMMu8_MASKmskw_ZMMu8_MEMu8_AVX512_MASK dc).trans rfl

/-- The EVEX memory shapes of `vpshufb` at 64 bits: those VEX does not reach. -/
theorem shufb_rows_mE (aw : AvxWidth) (d a : AvxReg aw) (hE : ¬ (aw ≠ .W512 ∧ d.base.num < 16 ∧ a.base.num < 16))
    (m : AddrExpr) (val : Val) :
    rows (.avx .W64 aw (.vpshufb (.avx d) (.avx a) (.mem m))) val =
      [evexRow (shufbFormM aw) a.base.num [.reg d.base.num false false, .evexMem (shufbFormM aw) m]] := by
  show avx3Rows .vpshufb [] aw (.avx d) (.avx a) (.mem m) = _
  have hE' : ¬ (d.base.num < 16 ∧ a.base.num < 16) ∨ aw = .W512 := by
    by_cases h : aw = .W512
    · exact .inr h
    · exact .inl fun h' => hE ⟨h, h'⟩
  cases aw
  · simp only [avx3Rows, Avx3Forms.vpshufb, List.append_nil]
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by simpa using hE'))]; rfl
  · simp only [avx3Rows, Avx3Forms.vpshufb, List.append_nil]
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by simpa using hE'))]; rfl
  · rfl

/-- The EVEX memory shapes of `vpshufb` at address size `ad`: the EVEX row, with a `67` at 32 bits. -/
theorem shufb_rows_mEA {ad : Width} (had : AddrW ad) (aw : AvxWidth) (d a : AvxReg aw)
    (hE : ¬ (aw ≠ .W512 ∧ d.base.num < 16 ∧ a.base.num < 16)) (m : AddrExpr) (val : Val) :
    ∀ q ∈ rows (.avx ad aw (.vpshufb (.avx d) (.avx a) (.mem m))) val,
      q = (evexRow (shufbFormM aw) a.base.num [.reg d.base.num false false, .evexMem (shufbFormM aw) m]).withAsz
        (ad == .W32) := by
  intro q hq
  rcases had with rfl | rfl
  · have hr : rows (.avx .W32 aw (.vpshufb (.avx d) (.avx a) (.mem m))) val =
        rows32 (some m) [evexRow (shufbFormM aw) a.base.num [.reg d.base.num false false, .evexMem (shufbFormM aw) m]] := by
      rw [← shufb_rows_mE aw d a hE m val]; rfl
    rw [hr] at hq; unfold rows32 at hq
    split at hq
    · simp only [List.map_cons, List.map_nil, List.mem_singleton] at hq; exact hq
    · cases hq
  · rw [shufb_rows_mE aw d a hE m, List.mem_singleton] at hq
    rw [hq]; rfl

/-- What `encode` gives for an EVEX `vpshufb` with a memory source, at address size `ad` (a `67` at 32
bits). -/
theorem encode_shufb_memEA {ad : Width} (had : AddrW ad) (aw : AvxWidth) (d a : AvxReg aw) (m : AddrExpr)
    (hE : ¬ (aw ≠ .W512 ∧ d.base.num < 16 ∧ a.base.num < 16)) (choice : Nat) (val : Val) (e : Enc)
    (he : encode (.avx ad aw (.vpshufb (.avx d) (.avx a) (.mem m))) choice val = some e) :
    e.form = shufbFormM aw ∧ EvexLayoutA e ∧ e.fields.asz = (ad == .W32) ∧ e.evexF.vvvv = a.base.num ∧
    e.evexF.pp = 1 ∧ e.fields.rexW = false ∧
    ∃ wide md rm b x tail, memFieldsN val wide aw.bytes m = some (md, rm, b, x, tail) ∧
      e.fields.modrm = some (md, d.base.num % 8, rm) ∧ e.fields.rexR = d.base.num / 8 ∧ e.fields.rexB = b ∧
      e.fields.rexX = x ∧ b ≤ 1 ∧ ∃ pre : List UInt8, pre.length = e.ipOffset ∧
        e.bytes = pre ++ tail ++ [] ∧ e.bytes.length ≤ 15 := by
  obtain ⟨r, hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  have hr' := shufb_rows_mEA had aw d a hE m val r hr
  generalize (ad == .W32) = asz at hr' ⊢
  subst hr'
  obtain ⟨hf, hn⟩ := shufbFormM_ok aw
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
      Fields.finish, Fields.rex?, hf.w0] at hm
    simp only [Bool.false_eq_true, Bool.or_false, Bool.and_false, ite_false] at hm
    cases hm
    refine ⟨rfl, hl, hasz, rfl, by cases aw <;> rfl, rfl, wide, md, rm, b, x, tail, hmf, rfl, rfl, rfl, rfl, hb, _,
      rfl, by simp, ?_⟩
    unfold Fields.aszBytes
    split <;> simp [Fields.evexBytes] <;> omega

/-- Kraken's `vpshufb` with a memory source matches Intel's spec in the shapes it encodes with EVEX
(zmm, or a register from 16 to 31), for every memory operand in scope: both fault when the vector is
not mapped, with no alignment check; otherwise both shuffle the bytes of each 16-byte lane. -/
theorem shufb_mem_matchesEA {ad : Width} (had : AddrW ad) (aw : AvxWidth) (d a : AvxReg aw) (m : AddrExpr)
    (hE : ¬ (aw ≠ .W512 ∧ d.base.num < 16 ∧ a.base.num < 16)) :
    MatchesSDM (.avx ad aw (.vpshufb (.avx d) (.avx a) (.mem m))) := by
  refine matches_of_faultEvexA _ _ (vex_feature _ rfl)
    (fun p choice e he => (encode_shufb_memEA had aw d a m hE choice _ e he).2.1)
    fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ hv => ⟨?_⟩
  obtain ⟨hform, -, hasz, hvv, hpp, -, wide, md, rm, b, x, tail, hm, hrm, hR, hB, hX, hb1, pre, hpre, hbytes, h15⟩ :=
    encode_shufb_memEA had aw d a m hE choice _ e he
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
  obtain ⟨seg, hseg, hstep⟩ := shufbEvexMem_step aw d.base a.base σ hinv hv dc
    ((dc.context.rex_r4 ++ dc.context.rex_r3) ++ dc.reg) (dc.context.evex_v4 ++ dc.context.vvvv) hdst
    (by subst hdc; simp only [Enc.decodeEA, ctxEA, ctxE, hvv]; exact vidx_unsigned _ ha32) md rm
    (by subst hdc; simp only [Enc.decodeEA, Enc.decode, hrm, Option.getD_some])
    (by subst hdc; simp only [Enc.decodeEA, Enc.decode, hrm, Option.getD_some])
    (by subst hdc; exact Enc.addressSize_eq e had hasz)
    (by subst hdc; simp only [Enc.decodeEA, ctxEA, ctxE, hpp]) (by subst hdc; rfl) (by subst hdc; rfl) (by subst hdc; rfl)
    (by subst hdc; rfl) _ _ _ (by subst hdc; rfl) hEA
  rw [hrel.zmm, hrel.zmm, zmms_get, zmms_get] at hstep
  generalize hA : memAddrA ad s₀.regs.get64 p.upper.toBitVec m dp = A at hstep
  have hrun : Sdm.runAtEA e p.lower.toBitVec σ =
      (step (FormName.run e.form (e.decodeEA e.evexF p.lower.toBitVec σ.ds σ.cpuidApxF))).run σ := rfl
  rw [hform, shufbFormM_run, hdc, hstep] at hrun
  have hK := interp_vpshufb_mem ad d a m s₀ p dp hdp
  rw [hA] at hK
  cases hl : Mem.loadInt s₀.dmem A aw.bytes with
  | none =>
    refine ⟨False, false, fun _ => σ, fun _ => ⟨s₀, p.upper⟩, fun post => ?_, fun _ P => ?_, fun h => h.elim⟩
    · rw [hK]; simp [hl]
    · rw [hrun, Outcome.All_bind]
      exact Logical_Mem_Read_faultW aw ⟨s₀, p.lower⟩ _ (Inv_resetStep σ hinv) (Rel_resetStep _ σ hrel) seg hseg A _
        (by simp [hl])
  | some i =>
    generalize hw : (s₀.zmms.get a).shuffleBytes (BitVec.ofInt aw.bits i) = w
    obtain ⟨hV, hk⟩ := zmms_set aw d w s₀.zmms
    have hr := vex_rel d w s₀ σ p.upper _ hinv hrel _ hV hk
    refine ⟨True, false, fun _ => vexPost d.base (w.setWidth 512) σ p.upper.toBitVec,
      fun _ => ⟨s₀.setAvxReg d w, p.upper⟩, fun post => ?_, fun hQ => absurd trivial hQ,
      fun _ => ⟨fun P => ?_, fun _ => ⟨hr.1, rfl, hr.2⟩⟩⟩
    · rw [hK]; simp [hl, Pick.all, hw]
    · rw [hrun]
      have hm' := Logical_Mem_Read_detW aw ⟨s₀, p.lower⟩ _ (Inv_resetStep σ hinv) (Rel_resetStep _ _ hrel) seg hseg
        A i hl
      have ht := shufbEvexMemTail_run aw d.base σ hinv hv ((dc.context.rex_r4 ++ dc.context.rex_r3) ++ dc.reg) hdst
        dc p.upper.toBitVec ⟨aw.bits, s₀.zmms.get d⟩ (s₀.zmms.get a) (BitVec.ofInt aw.bits i)
      rw [hw] at ht
      exact (hm'.bind_det (Outcome.det_of_eq ht)).all P

/-! ## Every shape -/

/-- Every `vpshufb` that `vpadddProved` admits, at a 64-bit address size: VEX where it reaches, EVEX
elsewhere. -/
theorem vpshufb_proved (w : AvxWidth) (dst : AvxDst w) (a b : AvxRegOrMem w) (h : vpadddProved w dst a b = true) :
    MatchesSDM (.avx .W64 w (.vpshufb dst a b)) ∧ Placeable (.avx .W64 w (.vpshufb dst a b)) := by
  rcases dst with d | md <;> rcases a with x | ma <;> rcases b with y | mb <;>
    simp only [vpadddProved, Bool.false_eq_true] at h
  · by_cases hV : w ≠ .W512 ∧ d.base.num < 16 ∧ x.base.num < 16 ∧ y.base.num < 16
    · exact ⟨shufb_rr_matchesV w hV.1 d x y hV.2, placeable_of_one_row _ _ (shufb_rows_rrV w hV.1 d x y hV.2)⟩
    · exact ⟨shufb_rr_matchesE w d x y hV, placeable_of_one_row _ _ (shufb_rows_rrE w d x y hV)⟩
  · by_cases hV : w ≠ .W512 ∧ d.base.num < 16 ∧ x.base.num < 16
    · exact ⟨shufb_mem_matchesVA (.inr rfl) w hV.1 d x hV.2 mb,
        placeable_of_one_row _ _ (shufb_rows_mV w hV.1 d x hV.2 mb)⟩
    · exact ⟨shufb_mem_matchesEA (.inr rfl) w d x mb hV, placeable_of_one_row _ _ (shufb_rows_mE w d x hV mb)⟩

/-- `vpshufb` at a 32-bit address size: with a memory source in scope there (`avxMem3?`), the rows at
64 bits with a `67`, VEX where it reaches and EVEX elsewhere; otherwise none. -/
theorem vpshufb32_proved (w : AvxWidth) (dst : AvxDst w) (a b : AvxRegOrMem w) :
    MatchesSDM (.avx .W32 w (.vpshufb dst a b)) ∧ Placeable (.avx .W32 w (.vpshufb dst a b)) := by
  refine avx32_of_mem _ (avxMem3? dst a b) (fun _ => rfl) fun m hm hs => ?_
  rcases dst with d | md <;> rcases a with x | ma <;> rcases b with y | mb <;> cases hm
  by_cases hV : w ≠ .W512 ∧ d.base.num < 16 ∧ x.base.num < 16
  · exact ⟨shufb_mem_matchesVA (.inl rfl) w hV.1 d x hV.2 m,
      placeable32_of_one_row _ m hs _ (fun _ => rfl) (shufb_rows_mV w hV.1 d x hV.2 m)⟩
  · exact ⟨shufb_mem_matchesEA (.inl rfl) w d x m hV,
      placeable32_of_one_row _ m hs _ (fun _ => rfl) (shufb_rows_mE w d x hV m)⟩

end KrakenSDM.Spec
