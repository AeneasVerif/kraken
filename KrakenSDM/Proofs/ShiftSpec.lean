module

public import KrakenSDM.Proofs.EvexPsrld

/-!
# The spec's packed logical shifts at every lane width

The spec's `PSLL`/`PSRL` loops (`Instr_PSLL`, `Instr_PSRL`, and with `k0` their masked versions)
are Kraken's lane-wise shifts (`shLane`) at word, doubleword and quadword lanes, at any multiple of
the lane width, for each shift-count width the forms use: an immediate byte (8), the low quadword
of an xmm register read as 64 bits (`VPSRLW_YMMqq_YMMqq_XMMq`), or a 128-bit xmm or memory count, of
which both read the low 64 bits (`shCount`). A lane shifts to zero once the count reaches its
width.
-/

@[expose] public section

namespace KrakenSDM.Spec

/-- Kraken's lane function of `psll`/`vpsll` (`left`) or `psrl`/`vpsrl` at lane width `e`, by `c`. -/
def shLane : Bool → (e c : Nat) → BitVec e → BitVec e
  | true, e, c => fun x => if c < e then x <<< c else 0
  | false, e, c => fun x => if c < e then x >>> c else 0

/-- Kraken's left shift at lane width `n`, as `shLane` (`mapLanes_shl_toLaneWidth` backwards). -/
theorem lanesMap_shLane_true (n : Width) (c : Nat) {aw : AvxWidth} (a : BitVec aw.bits) :
    BitVec.lanesMap n.bits (shLane true n.bits c) a =
      BitVec.mapLanes n.toLaneWidth (fun x => if c < n.bits then x <<< c else 0) a (Width.toLaneWidth_bits_lt n aw) :=
  (mapLanes_shl_toLaneWidth n c a _).symm

/-- Kraken's right shift at lane width `n`, as `shLane`. -/
theorem lanesMap_shLane_false (n : Width) (c : Nat) {aw : AvxWidth} (a : BitVec aw.bits) :
    BitVec.lanesMap n.bits (shLane false n.bits c) a =
      BitVec.mapLanes n.toLaneWidth (fun x => if c < n.bits then x >>> c else 0) a (Width.toLaneWidth_bits_lt n aw) :=
  (mapLanes_shr_toLaneWidth n c a _).symm

/-- The spec's shift loop, left or right. -/
def instrPS : Bool → Int → Int → Int → Bits → Bits → M Bits
  | true => Instr_PSLL
  | false => Instr_PSRL

/-- The spec's masked shift loop, left or right. -/
def instrPSm : Bool → Int → Int → Int → Bits → Bits → Bits → Bits → Instruction_Context → Bits → M Bits
  | true => Instr_PSLL_m
  | false => Instr_PSRL_m

/-- The count the spec reads from a shift distance of `s` bits: all of it up to 64 bits, else the low
64 (`COUNT_SOURCE[63:0]`). -/
def shCount (s : Nat) (y : BitVec s) : Nat := if s > 64 then (y.setWidth 64).toNat else y.toNat

theorem shCount_eq (s : Nat) (y : BitVec s) :
    (if decide ((s : Int) > 64) = true then Isa.Unsigned (Sliceable.slice (⟨s, y⟩ : Bits) 0 64)
      else Isa.Unsigned (⟨s, y⟩ : Bits)) = ((shCount s y : Nat) : Int) := by
  unfold shCount
  by_cases h : s > 64
  · rw [ite_eq_left_of_eq_true _ _ (by simp; omega), ite_eq_left_of_eq_true _ _ (by simpa using h), Sliceable.slice_mk]
    simp only [Isa.Unsigned]
    congr 2
  · rw [ite_eq_right_of_eq_false _ _ (by simp; omega), ite_eq_right_of_eq_false _ _ (by simpa using h)]; rfl

/-- The spec's shift of one lane, left or right. -/
def specShift : Bool → Bits → Int → Bits
  | true => Isa.Shift_Left_Logical
  | false => Isa.Shift_Right_Logical

theorem specShift_eq (left : Bool) (e : Nat) (z : BitVec e) (c : Nat) :
    specShift left ⟨e, z⟩ (c : Int) = ⟨e, shLane left e c z⟩ := by
  cases left <;> simp only [specShift, Isa.Shift_Left_Logical, Isa.Shift_Right_Logical, checked_eq, shLane,
    Int.toNat_natCast] <;> split
  all_goals first | rfl | (congr 1; first | exact BitVec.shiftLeft_eq_zero (by omega) | exact BitVec.ushiftRight_eq_zero (by omega))

/-- The loop both `Instr_PSLL` and `Instr_PSRL` run. -/
theorem shift_fold (left : Bool) (e k : Nat) (he : 0 < e) (x : BitVec (k * e)) (c : Nat) :
    (List.range k).foldl (fun s (i : Nat) => Isa.setSlice s (((0 : Int) + i) * (e : Int)) (e : Int)
        (specShift left (Sliceable.slice (⟨k * e, x⟩ : Bits) (((0 : Int) + i) * (e : Int)) (e : Int)) (c : Int)))
      (⟨k * e, 0#(k * e)⟩ : Bits) = ⟨k * e, x.lanesMap e (shLane left e c)⟩ := by
  obtain ⟨v, hv, hb⟩ := getLsbD_sliceFold (k * e) e he e rfl
    (fun i => specShift left (Sliceable.slice (⟨k * e, x⟩ : Bits) (i * (e : Int)) (e : Int)) (c : Int)) k
  rw [hv]
  congr 1
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [hb, BitVec.lanesMap, BitVec.ofLanes, getLsbD_laneFold (k * e) e he]
  have hj' : j < e * k := by rw [Nat.mul_comm]; exact hj
  simp only [hj, decide_true, Bool.true_and, hj', show j < e * (k * e / e) by rw [Nat.mul_div_cancel _ he]; exact hj']
  rw [Sliceable.slice_mk, show (((j / e : Nat) : Int) * (e : Int)).toNat = e * (j / e) by
    rw [← Int.natCast_mul, Int.toNat_natCast, Nat.mul_comm], Int.toNat_natCast]
  have h1 : (x >>> (e * (j / e))).setWidth e = x.lane e (j / e) := by
    simp only [BitVec.lane]
    ext i hi; simp [Nat.add_comm]
  rw [h1, specShift_eq]
  simp

/-- The spec's shift loop is Kraken's `lanesMap` of `shLane`, at any multiple of the lane width. -/
theorem instrPS_run (left : Bool) (σ : St) (e k : Nat) (he : 0 < e) (s : Nat) (x : BitVec (k * e)) (y : BitVec s) :
    (instrPS left (e : Int) ((k * e : Nat) : Int) (s : Int) ⟨k * e, x⟩ ⟨s, y⟩).run σ =
      .ok (⟨k * e, x.lanesMap e (shLane left e (shCount s y))⟩, σ) := by
  have hk : Isa.div ((k * e : Nat) : Int) (e : Int) = .ok (k : Int) := by
    simp only [Isa.div]
    rw [if_pos ⟨Int.natCast_nonneg _, by omega⟩]
    congr 1; push_cast; exact Int.mul_ediv_cancel _ (by omega)
  have hr : Isa.intRange 0 ((k : Int) - 1) = (List.range k).map (fun i : Nat => (0 : Int) + (i : Int)) := by
    simp only [Isa.intRange]; congr 2; omega
  have hz : Isa.Zero ((k * e : Nat) : Int) = ⟨k * e, 0#(k * e)⟩ := by
    simp only [Isa.Zero, Int.toNat_natCast]; rfl
  rw [← shift_fold left e k he x (shCount s y)]
  cases left <;>
  · simp only [instrPS, Instr_PSLL, Instr_PSRL, run_bind, hk, run_lift_ok, Outcome.bind, hr, hz]
    simp only [forIn_pure_yield_M, run_pure, Outcome.bind, shCount_eq]
    rfl

/-- With `k0` (all lanes selected) the spec's masked shift loop is the unmasked one. -/
theorem instrPSm_ones (left : Bool) (σ : St) (e k : Nat) (he : 0 < e) (hk : k ≤ 64) (s : Int) (old x y : Bits)
    (c : Instruction_Context) (md : Bits) :
    (instrPSm left (e : Int) ((k * e : Nat) : Int) s old (Isa.All_Ones 64) x y c md).run σ =
      (instrPS left (e : Int) ((k * e : Nat) : Int) s x y).run σ := by
  have hd : Isa.div ((k * e : Nat) : Int) (e : Int) = .ok (k : Int) := by
    simp only [Isa.div]
    rw [if_pos ⟨Int.natCast_nonneg _, by omega⟩]
    congr 1; push_cast; exact Int.mul_ediv_cancel _ (by omega)
  have hr : Isa.intRange 0 ((k : Int) - 1) = (List.range k).map (fun i : Nat => (0 : Int) + (i : Int)) := by
    simp only [Isa.intRange]; congr 2; omega
  have hm : ∀ i ∈ List.range k, IsaEq.eq (Sliceable.slice (Isa.All_Ones 64) ((0 : Int) + (i : Int)) 1)
      (Isa.bv 1 1) = true := fun i hi => by
    simp only [List.mem_range] at hi
    rw [show (0 : Int) + (i : Int) = ((i : Nat) : Int) by omega, show ((1 : Int)) = ((1 : Nat) : Int) from rfl,
      slice_allOnes i 1 (by omega)]
    decide
  cases left <;>
  · simp only [instrPSm, instrPS, Instr_PSLL_m, Instr_PSLL, Instr_PSRL_m, Instr_PSRL, run_bind, hd, run_lift_ok,
      Outcome.bind, hr, forIn_pure_yield_M]
    simp only [forIn_ite_yield_M (fun i : Nat => (0 : Int) + (i : Int))
      (fun i => IsaEq.eq (Sliceable.slice (Isa.All_Ones 64) i 1) (Isa.bv 1 1)) _ _ _ _ hm]

/-- `instrPS_run` at a vector length, for the lane widths of the packed shifts. -/
theorem instrPS_aw (left : Bool) (n : Width) (hn : shiftLane n = true) (aw : AvxWidth) (σ : St) (s : Nat)
    (x : BitVec aw.bits) (y : BitVec s) :
    (instrPS left (n.bits : Int) (aw.bits : Int) (s : Int) ⟨aw.bits, x⟩ ⟨s, y⟩).run σ =
      .ok (⟨aw.bits, x.lanesMap n.bits (shLane left n.bits (shCount s y))⟩, σ) := by
  cases n <;> simp only [shiftLane, Bool.false_eq_true] at hn <;> cases aw
  · exact instrPS_run left σ 16 8 (by decide) s x y
  · exact instrPS_run left σ 16 16 (by decide) s x y
  · exact instrPS_run left σ 16 32 (by decide) s x y
  · exact instrPS_run left σ 32 4 (by decide) s x y
  · exact instrPS_run left σ 32 8 (by decide) s x y
  · exact instrPS_run left σ 32 16 (by decide) s x y
  · exact instrPS_run left σ 64 2 (by decide) s x y
  · exact instrPS_run left σ 64 4 (by decide) s x y
  · exact instrPS_run left σ 64 8 (by decide) s x y

/-- `instrPSm_ones` at a vector length, for the lane widths of the packed shifts. -/
theorem instrPSm_aw (left : Bool) (n : Width) (hn : shiftLane n = true) (aw : AvxWidth) (σ : St) (s : Nat)
    (old : Bits) (x : BitVec aw.bits) (y : BitVec s) (c : Instruction_Context) (md : Bits) :
    (instrPSm left (n.bits : Int) (aw.bits : Int) (s : Int) old (Isa.All_Ones 64) ⟨aw.bits, x⟩ ⟨s, y⟩ c md).run σ =
      .ok (⟨aw.bits, x.lanesMap n.bits (shLane left n.bits (shCount s y))⟩, σ) := by
  rw [← instrPS_aw left n hn aw σ s x y]
  cases n <;> simp only [shiftLane, Bool.false_eq_true] at hn <;> cases aw
  · exact instrPSm_ones left σ 16 8 (by decide) (by decide) _ old _ _ c md
  · exact instrPSm_ones left σ 16 16 (by decide) (by decide) _ old _ _ c md
  · exact instrPSm_ones left σ 16 32 (by decide) (by decide) _ old _ _ c md
  · exact instrPSm_ones left σ 32 4 (by decide) (by decide) _ old _ _ c md
  · exact instrPSm_ones left σ 32 8 (by decide) (by decide) _ old _ _ c md
  · exact instrPSm_ones left σ 32 16 (by decide) (by decide) _ old _ _ c md
  · exact instrPSm_ones left σ 64 2 (by decide) (by decide) _ old _ _ c md
  · exact instrPSm_ones left σ 64 4 (by decide) (by decide) _ old _ _ c md
  · exact instrPSm_ones left σ 64 8 (by decide) (by decide) _ old _ _ c md

/-! ## The instructions -/

/-- `EVEX.W` of the EVEX forms at lane width `n`: `W1` for quadwords, `W0` (or `WIG`, which the
encoder sets to 0) otherwise. -/
def unpW : Width → Bool
  | .W64 => true
  | _ => false

/-- `psll n` (`left`) or `psrl n`. -/
def psOp (left : Bool) (n : Width) {aw : AvxWidth} (d : AvxDst aw) (c : AvxShiftCount) : AvxOperation aw :=
  if left then .psll n d c else .psrl n d c

/-- `vpsll n` (`left`) or `vpsrl n`. -/
def vshOp (left : Bool) (n : Width) {aw : AvxWidth} (d : AvxDst aw) (s : AvxRegOrMem aw) (c : AvxShiftCount) :
    AvxOperation aw :=
  if left then .vpsll n d s c else .vpsrl n d s c

/-- `vpsrld` by an immediate has the rows of the other packed shifts (`vshiftRows`). -/
theorem vpsrldRows_eq (val : Val) (aw : AvxWidth) (dst : AvxDst aw) (src : AvxRegOrMem aw) (c : ConstExpr) :
    vpsrldRows val aw dst src c = vshiftRows ((pshiftForms false .W32).get rfl) val aw dst src (.imm8 c) := by
  simp only [vpsrldRows, vshiftRows]
  have hs : vpsrldVexShape aw dst src = vshiftVexShape aw dst src (.imm8 c) := by
    rcases aw with _ | _ | _ <;> rcases dst with (d | d | d) | md <;> rcases src with (x | x | x) | ms <;>
      simp [vpsrldVexShape, vshiftVexShape]
  rw [hs]
  split
  · rename_i hV
    rcases aw with _ | _ | _ <;> rcases dst with (d | d | d) | md <;> rcases src with (x | x | x) | ms <;>
      simp [vshiftVexShape] at hV <;>
      simp only [vpsrldVexRows, vexShiftRows, vexShiftRow, imm8Place] <;>
      by_cases hv : -128 ≤ (val c).toInt ∧ (val c).toInt < 256 <;> simp [hV, hv, pshiftForms]
  · rcases dst with d | md <;> rcases src with x | ms <;> rfl

/-- The rows of `vpsll n`/`vpsrl n` at a lane width with forms `f`. -/
theorem rows_vsh (left : Bool) (n : Width) {f : PShift} (hf : pshiftForms left n = some f) (aw : AvxWidth)
    (dst : AvxDst aw) (src : AvxRegOrMem aw) (c : AvxShiftCount) (val : Val) :
    rows (.avx .W64 aw (vshOp left n dst src c)) val = vshiftRows f val aw dst src c := by
  cases left
  · show vpsrlRows val n aw dst src c = _
    cases n <;> simp only [pshiftForms, Option.some.injEq, reduceCtorEq] at hf <;> subst hf
    case W32 =>
      cases c
      · rfl
      · exact vpsrldRows_eq val aw dst src _
    all_goals cases c <;> rfl
  · show vpsllRows val n aw dst src c = _
    simp only [vpsllRows, hf]

/-- The rows of `vpsll n`/`vpsrl n` at a 32-bit address size: those at 64 bits with a `67`. -/
theorem rows_vsh32 (left : Bool) (n : Width) (aw : AvxWidth) (dst : AvxDst aw) (src : AvxRegOrMem aw)
    (c : AvxShiftCount) (val : Val) :
    rows (.avx .W32 aw (vshOp left n dst src c)) val =
      rows32 (vshiftMem? dst src c) (rows (.avx .W64 aw (vshOp left n dst src c)) val) := by
  cases left <;> rfl

/-- The rows of `psll n`/`psrl n` at a lane width with forms `f`. -/
theorem rows_psSh (left : Bool) (n : Width) {f : PShift} (hf : pshiftForms left n = some f) (aw : AvxWidth)
    (dst : AvxDst aw) (c : AvxShiftCount) (val : Val) :
    rows (.avx .W64 aw (psOp left n dst c)) val = sseShiftRows f val aw dst c := by
  cases left
  · show psShiftRows false val n aw dst c = _
    simp only [psShiftRows, hf]
  · show psShiftRows true val n aw dst c = _
    simp only [psShiftRows, hf]

/-- The rows of `psll n`/`psrl n` at a 32-bit address size: those at 64 bits with a `67`. -/
theorem rows_psSh32 (left : Bool) (n : Width) (aw : AvxWidth) (dst : AvxDst aw) (c : AvxShiftCount) (val : Val) :
    rows (.avx .W32 aw (psOp left n dst c)) val =
      rows32 (psShiftMem? dst c) (rows (.avx .W64 aw (psOp left n dst c)) val) := by
  cases left <;> rfl

/-- Kraken's `psll`/`psrl` (`psOp`): the destination's lanes shifted by the count. -/
theorem psOp_lane (left : Bool) (n : Width) (c : Nat) :
    (if left then (fun x : BitVec n.bits => if c < n.bits then x <<< c else 0)
      else (fun x : BitVec n.bits => if c < n.bits then x >>> c else 0)) = shLane left n.bits c := by
  cases left <;> rfl

end KrakenSDM.Spec
