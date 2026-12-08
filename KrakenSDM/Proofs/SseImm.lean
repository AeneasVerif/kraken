module

public import KrakenSDM.Proofs.Sse
public import KrakenSDM.Proofs.AddImm
import all Kraken.Mem

/-!
# `palignr` and `pblendw`

Soundness and completeness of Kraken's SSSE3 `palignr xmm, xmm/m128, imm8` (`66 0F 3A 0F /r ib`) and
SSE4.1 `pblendw xmm, xmm/m128, imm8` (`66 0F 3A 0E /r ib`), for `xmm0` to `xmm15`, from a register or
any memory operand in scope, with any constant whose value fits a byte (the encoder emits its low
byte; Kraken reads the low byte of the value).

The spec's element loops are Kraken's `alignBytes` (`Instr_PALIGNR_run`: byte `i` of the result is
byte `i + imm` of the destination above the source, zero past 32) and `blendWords`
(`Instr_BLEND_run`: word `i` comes from the source where bit `i` of the immediate is set). Both
sides keep bits 128 and up of the destination, and both fault on a memory operand that is not
16-byte aligned (the spec's `Explicitly_Aligned` #GP, Kraken's `checkAlign`) or is unmapped.

The memory forms also hold at a 32-bit address size (`67`): the proofs are stated over the address
size (`AddrW aw`, `encode_sseImm_mA`), and `palignr32_proved`, `pblendw32_proved` cover every shape
there (`sseImm_placeable32`).
-/

@[expose] public section

namespace KrakenSDM.Spec

/-! ## The element loops -/


theorem forIn_pure_yield_M {α β : Type} (h : Nat → α) (F : α → β → β) :
    ∀ (l : List Nat) (b : β),
      forIn (m := M) (l.map h) b (fun a s => pure (ForInStep.yield (F a s))) = pure (l.foldl (fun s i => F (h i) s) b)
  | [], b => rfl
  | i :: l, b => by
    rw [List.map_cons, List.forIn_cons, List.foldl_cons, ← forIn_pure_yield_M h F l (F (h i) b)]
    rfl

theorem divmod_split (c : Nat) (hc : 0 < c) (b : Nat) : ∃ q r, r < c ∧ b = c * q + r ∧ b / c = q ∧ b % c = r :=
  ⟨b / c, b % c, Nat.mod_lt _ hc, (Nat.div_add_mod b c).symm, rfl, rfl⟩

theorem getLsbD_laneFold (w c : Nat) (hc : 0 < c) (f : Nat → BitVec c) : ∀ (n b : Nat),
    ((List.range n).foldl (fun acc i => acc ||| ((f i).setWidth w <<< (c * i))) 0#w).getLsbD b =
      (decide (b < w) && decide (b < c * n) && (f (b / c)).getLsbD (b % c))
  | 0, b => by simp
  | n + 1, b => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, BitVec.getLsbD_or,
      getLsbD_laneFold w c hc f n b]
    simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
    obtain ⟨q, r, hr, rfl, hq, hm⟩ := divmod_split c hc b
    rw [hq, hm]
    rcases Nat.lt_trichotomy q n with h | rfl | h
    · have h1 : c * q + r < c * n := by
        have := Nat.mul_le_mul_left c (show q + 1 ≤ n by omega); rw [Nat.mul_add] at this; omega
      have h2 : c * q + r < c * (n + 1) := by rw [Nat.mul_add]; omega
      simp [h1, h2]
    · have h1 : ¬ c * q + r < c * q := by omega
      have h2 : c * q + r < c * (q + 1) := by rw [Nat.mul_add]; omega
      have h3 : c * q + r - c * q = r := by omega
      by_cases hw : c * q + r < w
      · simp [h1, h2, h3, hr, hw, show r < w by omega]
      · simp [hw]
    · have h0 := Nat.mul_le_mul_left c (show n + 1 ≤ q by omega)
      have h1 : ¬ c * q + r < c * n := by rw [Nat.mul_add] at h0; omega
      have h2 : ¬ c * q + r < c * (n + 1) := by omega
      have h3 : ¬ c * q + r - c * n < c := by rw [Nat.mul_add] at h0; omega
      simp only [h1, h2, decide_false, Bool.and_false, Bool.false_and, Bool.false_or]
      rw [BitVec.getLsbD_of_ge _ _ (by omega)]; simp

theorem getLsbD_sliceFold (w c : Nat) (hc : 0 < c) (ci : Int) (hci : ci = (c : Int)) (r : Int → Bits) : ∀ (n : Nat),
    ∃ v : BitVec w, (List.range n).foldl (fun s (i : Nat) => Isa.setSlice s (((0 : Int) + i) * ci) ci (r ((0 : Int) + i)))
        (⟨w, 0#w⟩ : Bits) = ⟨w, v⟩ ∧
      ∀ b, v.getLsbD b = (decide (b < w) && decide (b < c * n) && ((r ((b / c : Nat) : Int)).v.setWidth c).getLsbD (b % c))
  | 0 => ⟨0#w, rfl, fun b => by simp⟩
  | n + 1 => by
    obtain ⟨v, hv, hb⟩ := getLsbD_sliceFold w c hc ci hci r n
    subst hci
    rw [List.range_succ, List.foldl_append, hv, List.foldl_cons, List.foldl_nil, Isa.setSlice_mk]
    refine ⟨_, rfl, fun b => ?_⟩
    have hl : ((n : Int) * (c : Int)).toNat = c * n := by
      rw [← Int.natCast_mul, Int.toNat_natCast, Nat.mul_comm]
    simp only [Int.zero_add]
    simp only [hl, Int.toNat_natCast, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes, hb]
    obtain ⟨q, r', hr, rfl, hq, hm⟩ := divmod_split c hc b
    rw [hq, hm]
    rcases Nat.lt_trichotomy q n with h | rfl | h
    · have h1 : c * q + r' < c * n := by
        have := Nat.mul_le_mul_left c (show q + 1 ≤ n by omega); rw [Nat.mul_add] at this; omega
      have h2 : c * q + r' < c * (n + 1) := by rw [Nat.mul_add]; omega
      by_cases hw : c * q + r' < w <;> simp [h1, h2, hw, hr]
    · have h1 : ¬ c * q + r' < c * q := by omega
      have h2 : c * q + r' < c * (q + 1) := by rw [Nat.mul_add]; omega
      have h3 : c * q + r' - c * q = r' := by omega
      by_cases hw : c * q + r' < w
      · simp [h1, h2, h3, hr, hw, show r' < w by omega]
        congr 3
        all_goals first | omega | (show (0 : Int) + (q : Int) = q; omega) | (rw [show (0 : Int) = ((0 : Nat) : Int) from rfl, ← Int.natCast_add, Nat.zero_add])
      · simp [hw]
    · have h0 := Nat.mul_le_mul_left c (show n + 1 ≤ q by omega)
      have h1 : ¬ c * q + r' < c * n := by rw [Nat.mul_add] at h0; omega
      have h2 : ¬ c * q + r' < c * (n + 1) := by omega
      have h3 : ¬ c * q + r' - c * n < c := by rw [Nat.mul_add] at h0; omega
      by_cases hw : c * q + r' < w <;> simp [h1, h2, h3, hw]

/-- Byte `m` of `hi` above `lo`, zero past both. -/
def palignrLane (hi lo : BitVec 128) (m : Nat) : BitVec 8 :=
  if m < 16 then lo.lane 8 m else if m < 32 then hi.lane 8 (m - 16) else 0#8

theorem Bits.append_mk {a b : Nat} (x : BitVec a) (y : BitVec b) :
    ((⟨a, x⟩ : Bits) ++ (⟨b, y⟩ : Bits)) = ⟨a + b, x ++ y⟩ := rfl

theorem palignr_lhs_lane (x y x' y' : BitVec 128) (hx : x' = x) (hy : y' = y) (e : Int) (m : Nat) (he : e = m) :
    BitVec.setWidth 8 (if 32 ≤ e then ({ w := 8, v := 0#8 } : Bits) else
      Sliceable.slice ({ w := 128, v := x' } ++ { w := 128, v := y' } : Bits) (e * 8) 8).v =
      palignrLane x y m := by
  subst he hx hy
  unfold palignrLane
  rw [Bits.append_mk]
  by_cases h32 : 32 ≤ m
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega)), ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ite_eq_right_of_eq_false _ _ (eq_false (by omega))]; rfl
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), Sliceable.slice_mk]
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    have h8 : (((m : Int) * 8).toNat) = m * 8 := by omega
    simp only [h8, show ((8 : Int)).toNat = 8 from rfl, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
      BitVec.lane, BitVec.getLsbD_append]
    by_cases h16 : m < 16
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h16)]
      simp [hj, show m * 8 + j < 128 by omega, Nat.mul_comm]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h16), ite_eq_left_of_eq_true _ _ (eq_true (show m < 32 by omega))]
      have e1 : ¬ m * 8 + j < 128 := by omega
      have e2 : m * 8 + j - 128 = 8 * (m - 16) + j := by omega
      simp [hj, e1, e2]

theorem foldl_or_congr {w : Nat} (f g : Nat → BitVec w) : ∀ (l : List Nat) (a : BitVec w), (∀ i ∈ l, f i = g i) →
    l.foldl (fun acc i => acc ||| f i) a = l.foldl (fun acc i => acc ||| g i) a
  | [], _, _ => rfl
  | i :: l, a, h => by
    simp only [List.foldl_cons]
    rw [h i (by simp)]
    exact foldl_or_congr f g l _ (fun j hj => h j (by simp [hj]))

theorem alignBytes_128 (hi lo : BitVec 128) (imm : BitVec 8) :
    hi.alignBytes lo imm = BitVec.ofLanes 128 8 (fun i => palignrLane hi lo (i + imm.toNat)) := by
  unfold BitVec.alignBytes BitVec.ofLanes
  apply foldl_or_congr (fun i => _) (fun i => _)
  intro i hi'
  simp only [List.mem_range] at hi'
  have h1 : i % 16 = i := Nat.mod_eq_of_lt (by omega)
  have h2 : i / 16 = 0 := Nat.div_eq_of_lt (by omega)
  simp only [palignrLane, h1, h2, Nat.mul_zero, Nat.zero_add]


theorem slice_full (x : BitVec 128) : Sliceable.slice (⟨128, x⟩ : Bits) (0 * 128) 128 = ⟨128, x⟩ := by
  show (⟨128, BitVec.setWidth 128 (x >>> 0)⟩ : Bits) = ⟨128, x⟩
  rw [BitVec.ushiftRight_zero, BitVec.setWidth_eq]

theorem palignr_lane' (x y : BitVec 128) (X Y : Bits) (hX : X = ⟨128, x⟩) (hY : Y = ⟨128, y⟩) (e : Int) (m : Nat)
    (he : e = m) :
    ((if decide (e ≥ 2 * 16) = true then Isa.Zero 8 else Sliceable.slice (X ++ Y) (e * 8) 8).v.setWidth 8) =
      palignrLane x y m := by
  subst hX hY he
  rw [← palignr_lhs_lane x y x y rfl rfl (m : Int) m rfl]
  by_cases h32 : 32 ≤ m
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (by simp; omega)), ite_eq_left_of_eq_true _ _ (eq_true (by omega))]; rfl
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp; omega)), ite_eq_right_of_eq_false _ _ (eq_false (by omega))]

theorem Instr_PALIGNR_run (σ : St) (x y : BitVec 128) (imm : BitVec 8) :
    (Instr_PALIGNR_lanes 8 128 ⟨128, x⟩ ⟨128, y⟩ ⟨8, imm⟩).run σ = .ok (⟨128, x.alignBytes y imm⟩, σ) := by
  have d1 : Isa.div 128 128 = .ok 1 := rfl
  have d2 : Isa.div 128 8 = .ok 16 := rfl
  have r1 : Isa.intRange 0 (1 - 1) = [0] := rfl
  have r2 : Isa.intRange 0 (16 - 1) = (List.range 16).map (fun i : Nat => (0 : Int) + i) := rfl
  simp only [Instr_PALIGNR_lanes, run_bind, d1, d2]
  simp only [liftM, monadLift, MonadLift.monadLift, run_pure]
  have e1 : ((StateT.lift (Outcome.ok (1 : Int)) : M Int).run σ) = .ok (1, σ) := rfl
  have e2 : ((StateT.lift (Outcome.ok (16 : Int)) : M Int).run σ) = .ok (16, σ) := rfl
  rw [e1]; simp only [Outcome.bind]; rw [e2]; simp only [Outcome.bind]
  have r1' : Isa.intRange 0 (1 - 1) = [0] := rfl
  rw [r1', r2]
  simp only [List.forIn_cons, List.forIn_nil, forIn_pure_yield_M]
  have hR := getLsbD_sliceFold 128 8 (by decide) 8 rfl (fun i => if decide (i + Isa.Unsigned { w := 8, v := imm } ≥ 2 * 16) = true then Isa.Zero 8
                            else
                              Sliceable.slice
                                (Sliceable.slice ({ w := 128, v := x } : Bits) (0 * 128) 128 ++
                                  Sliceable.slice ({ w := 128, v := y } : Bits) (0 * 128) 128)
                                ((i + Isa.Unsigned { w := 8, v := imm }) * 8) 8) 16
  obtain ⟨v, hv, hb⟩ := hR
  rw [show Isa.Zero 128 = (⟨128, 0#128⟩ : Bits) from rfl]
  rw [hv]
  have hs : Isa.setSlice ({ w := 128, v := 0#128 } : Bits) (0 * 128) 128 ⟨128, v⟩ = ⟨128, x.alignBytes y imm⟩ := by
    rw [Isa.setSlice_mk]
    congr 1
    apply BitVec.eq_of_getLsbD_eq
    intro b hb128
    have t0 : ((0 : Int) * 128).toNat = 0 := rfl
    simp only [t0, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_zero, Bool.false_and, Bool.false_or,
      BitVec.shiftLeft_zero]
    rw [show (BitVec.setWidth 128 (BitVec.setWidth (Int.toNat 128) v)).getLsbD b = v.getLsbD b by
      simp only [BitVec.getLsbD_setWidth, hb128, decide_true, Bool.true_and]
      rw [show decide (b < Int.toNat 128) = true from decide_eq_true hb128, Bool.true_and]]
    rw [hb, alignBytes_128, BitVec.ofLanes, getLsbD_laneFold 128 8 (by decide)]
    simp only [hb128, decide_true, Bool.true_and]
    rw [palignr_lane' x y _ _ (slice_full x) (slice_full y) _ (b / 8 + imm.toNat) (by simp [Isa.Unsigned])]
  change Outcome.ok (Isa.setSlice ⟨128, 0#128⟩ (0 * 128) 128 ⟨128, v⟩, σ) = _
  rw [hs]



/-- Word `i` of the spec's blend: from `y` where bit `i` of the immediate is set, else from `x`. -/
theorem blend_lane (x y : BitVec 128) (imm : BitVec 8) (e : Int) (i : Nat) (he : e = i) :
    (if IsaEq.eq (Sliceable.slice (⟨8, imm⟩ : Bits) e 1) (Isa.bv 1 0) = true then
        Sliceable.slice (Sliceable.slice (⟨128, x⟩ : Bits) (0 * 128) 128) (e * 16) 16
      else Sliceable.slice (Sliceable.slice (⟨128, y⟩ : Bits) (0 * 128) 128) (e * 16) 16).v.setWidth 16 =
      if imm.getLsbD i then y.lane 16 i else x.lane 16 i := by
  subst he
  rw [slice_full x, slice_full y]
  have hc : IsaEq.eq (Sliceable.slice (⟨8, imm⟩ : Bits) (i : Int) 1) (Isa.bv 1 0) = !imm.getLsbD i := by
    simp only [IsaEq.eq_bits, Sliceable.slice_mk, Isa.bv, Int.toNat_natCast]
    cases h : imm.getLsbD i
    · simp only [Bool.not_false, decide_eq_true_eq]
      congr 1; ext j hj; have : j = 0 := by omega
      subst this; simp [h]
    · simp only [Bool.not_true, decide_eq_false_iff_not, Bits.mk.injEq, heq_eq_eq]
      intro hh; have := congrArg (fun z : BitVec 1 => z.getLsbD 0) hh.2; simp [h] at this
  rw [hc]
  have hl : ∀ z : BitVec 128, (Sliceable.slice (⟨128, z⟩ : Bits) ((i : Int) * 16) 16).v.setWidth 16 = z.lane 16 i := by
    intro z
    have h16 : ((i : Int) * 16).toNat = 16 * i := by omega
    simp only [Sliceable.slice_mk, h16, BitVec.lane]
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    simp [BitVec.getLsbD_ushiftRight, hj, Nat.add_comm]
  cases imm.getLsbD i
  · exact hl x
  · exact hl y

/-- The spec's `pblendw` loop is Kraken's `blendWords`, word by word (`blend_lane`), as
`Instr_PALIGNR_run`. -/
theorem Instr_BLEND_run (σ : St) (x y : BitVec 128) (imm : BitVec 8) :
    (Instr_BLEND_lanes 16 128 ⟨128, x⟩ ⟨128, y⟩ ⟨8, imm⟩).run σ = .ok (⟨128, x.blendWords y imm⟩, σ) := by
  have d1 : Isa.div 128 128 = .ok 1 := rfl
  have d2 : Isa.div 128 16 = .ok 8 := rfl
  have r2 : Isa.intRange 0 (8 - 1) = (List.range 8).map (fun i : Nat => (0 : Int) + i) := rfl
  simp only [Instr_BLEND_lanes, run_bind, d1, d2]
  simp only [liftM, monadLift, MonadLift.monadLift, run_pure]
  have e1 : ((StateT.lift (Outcome.ok (1 : Int)) : M Int).run σ) = .ok (1, σ) := rfl
  have e2 : ((StateT.lift (Outcome.ok (8 : Int)) : M Int).run σ) = .ok (8, σ) := rfl
  rw [e1]; simp only [Outcome.bind]; rw [e2]; simp only [Outcome.bind]
  have r1' : Isa.intRange 0 (1 - 1) = [0] := rfl
  rw [r1', r2]
  simp only [List.forIn_cons, List.forIn_nil, forIn_pure_yield_M]
  obtain ⟨v, hv, hb⟩ := getLsbD_sliceFold 128 16 (by decide) 16 rfl (fun i =>
    if IsaEq.eq (Sliceable.slice (⟨8, imm⟩ : Bits) i 1) (Isa.bv 1 0) = true then
      Sliceable.slice (Sliceable.slice (⟨128, x⟩ : Bits) (0 * 128) 128) (i * 16) 16
    else Sliceable.slice (Sliceable.slice (⟨128, y⟩ : Bits) (0 * 128) 128) (i * 16) 16) 8
  rw [show Isa.Zero 128 = (⟨128, 0#128⟩ : Bits) from rfl]
  rw [hv]
  have hs : Isa.setSlice ({ w := 128, v := 0#128 } : Bits) (0 * 128) 128 ⟨128, v⟩ = ⟨128, x.blendWords y imm⟩ := by
    rw [Isa.setSlice_mk]
    congr 1
    apply BitVec.eq_of_getLsbD_eq
    intro b hb128
    have t0 : ((0 : Int) * 128).toNat = 0 := rfl
    simp only [t0, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_zero, Bool.false_and, Bool.false_or,
      BitVec.shiftLeft_zero]
    rw [show (BitVec.setWidth 128 (BitVec.setWidth (Int.toNat 128) v)).getLsbD b = v.getLsbD b by
      simp only [BitVec.getLsbD_setWidth, hb128, decide_true, Bool.true_and]
      rw [show decide (b < Int.toNat 128) = true from decide_eq_true hb128, Bool.true_and]]
    rw [hb, BitVec.blendWords, BitVec.ofLanes, getLsbD_laneFold 128 16 (by decide)]
    simp only [hb128, decide_true, Bool.true_and, show 128 / 16 = 8 from rfl, show 16 * 8 = 128 from rfl]
    rw [blend_lane x y imm _ (b / 16) rfl, Nat.mod_eq_of_lt (show b / 16 < 8 by omega)]
  change Outcome.ok (Isa.setSlice ⟨128, 0#128⟩ (0 * 128) 128 ⟨128, v⟩, σ) = _
  rw [hs]


/-- The low byte of a constant that fits a byte, as the encoder lays it out. -/
theorem imm8_take (v : Int64) :
    BitVec.ofNat 8 ((leBytes 1 (v.toInt % 256).toNat).foldr (fun b acc => b.toNat + 256 * acc) 0) =
      v.toBitVec.take 8 := by
  rw [foldr_leBytes1]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, BitVec.take, BitVec.extractLsb'_toNat, Nat.shiftRight_zero]
  have h1 : v.toInt = v.toBitVec.toInt := rfl
  have h2 := BitVec.toInt_eq_toNat_cond v.toBitVec
  have h3 := v.toBitVec.isLt
  rw [h1]
  split at h2 <;> rw [h2] <;> omega

/-! ## The instructions -/


theorem interp_palignr_rr [Labels] (d s : RegMm) (c : ConstExpr) (st : MachineData) (p : Std.Rco Int64)
    {v : Int64} (hv : c.value p = some v) (post : MachineState → Prop) :
    (Kraken.run (.avx .W64 .W128 (.palignr (.avx (.xmm d)) (.avx (.xmm s)) c)) st p).All post ↔
      post ⟨st.setAvxLegacyReg (.xmm d)
        ((st.zmms.get (.xmm d)).alignBytes (st.zmms.get (.xmm s)) (v.toBitVec.take 8)), p.upper⟩ := by
  rw [← interp!_of_value hv]; exact Iff.rfl

theorem interp_palignr_rm [Labels] (aw : Width) (d : RegMm) (m : AddrExpr) (c : ConstExpr) (st : MachineData) (p : Std.Rco Int64) (dp : Int64)
    (hd : m.disp.value p = some dp) {v : Int64} (hv : c.value p = some v) (post : MachineState → Prop) :
    (Kraken.run (.avx aw .W128 (.palignr (.avx (.xmm d)) (.mem m) c)) st p).All post ↔
      (memAddrA aw st.regs.get64 p.upper.toBitVec m dp).toNat % 16 = 0 ∧
      ∃ i, Mem.loadInt st.dmem (memAddrA aw st.regs.get64 p.upper.toBitVec m dp) 16 = some i ∧
      post ⟨st.setAvxLegacyReg (.xmm d)
          ((st.zmms.get (.xmm d)).alignBytes (BitVec.ofInt 128 i) (v.toBitVec.take 8)), p.upper⟩ := by
  rw [← interp!_of_value hv]
  simp only [Kraken.run, Instr.interp, AvxOperation.interp, AvxRegOrMem.interp, Effects.All]
  simp only [interp_addrA hd, zeroExtend_memAddr, MachineData.loadAvx, isAligned]
  by_cases hal : (memAddrA aw st.regs.get64 p.upper.toBitVec m dp).toNat % 16 = 0
  · simp only [hal, show AvxWidth.W128.bytes = 16 from rfl, beq_self_eq_true, Bool.not_true, Bool.and_false,
      Bool.false_eq_true, ite_false, true_and]
    rw [Effects.All_require_read_access]
    cases Mem.loadInt st.dmem (memAddrA aw st.regs.get64 p.upper.toBitVec m dp) 16 with
    | none => simp [Effects.All]
    | some i => simp only [Option.some.injEq, exists_eq_left']; exact Iff.rfl
  · simp_all [Effects.All]

/-- The register form of the spec's `op xmm, xmm, imm8`, with its prefix check `bad` and element loop `lanes`. -/
def sseImmRR (bad : Instruction_Context → Bool) (lanes : Int → Int → Bits → Bits → Bits → M Bits) (es : Int)
    (d : Decode) : M Unit := do
  let src1 := (← Read_XMM ((d.context.rex_r4 ++ d.context.rex_r3) ++ d.reg) (128 : Int))
  let src2 := (← Read_XMM (Calculate_RM d.mod d.rm d.context) (128 : Int))
  let imm8 := (← Mem_Fetch d.ip (8 : Int))
  if bad d.context then
    Report_Invalid_Opcode
  else
    pure ()
  if (← cond_LockPrefix d.context) then Isa.raise 6
  if (← cond_REP_Not0 d.context) then Isa.raise 6
  if (← cond_CR4_OSFXSR_0 d.context) then Isa.raise 6
  if (← cond_CR0_EM_1 d.context) then Isa.raise 6
  if (← cond_CR0_TS_1 d.context) then Isa.raise 7
  Next_IP_write (d.ip + (1 : Int))
  let result := (← lanes es (128 : Int) src1 src2 imm8)
  Write_XMM ((d.context.rex_r4 ++ d.context.rex_r3) ++ d.reg) result
    (Logic.or d.context.vex_prefix_present d.context.evex_prefix_present)

/-- The memory form. -/
def sseImmMem (bad : Instruction_Context → Bool) (lanes : Int → Int → Bits → Bits → Bits → M Bits) (es : Int)
    (d : Decode) : M Unit := do
  let (ea_offset, segment, next_ip0, is_rip_relative, _) :=
    (← Effective_Address d.address_size d.context d.mod d.rm (1 : Int) d.ip)
  let src1 := (← Read_XMM ((d.context.rex_r4 ++ d.context.rex_r3) ++ d.reg) (128 : Int))
  let imm8 := (← Mem_Fetch next_ip0 (8 : Int))
  let effective_address :=
    (Handle_RIP_Relative_Address d.address_size is_rip_relative ea_offset (next_ip0 + (1 : Int)))
  if bad d.context then
    Report_Invalid_Opcode
  else
    pure ()
  if (← cond_LockPrefix d.context) then Isa.raise 6
  if (← cond_REP_Not0 d.context) then Isa.raise 6
  if (← cond_CR4_OSFXSR_0 d.context) then Isa.raise 6
  if (← cond_CR0_EM_1 d.context) then Isa.raise 6
  if (← cond_CR0_TS_1 d.context) then Isa.raise 7
  let src2 := (← Logical_Mem_Read segment effective_address (128 : Int)
    (alignment_type := Memory_Alignment_Type.Explicitly_Aligned))
  Next_IP_write (next_ip0 + (1 : Int))
  let result := (← lanes es (128 : Int) src1 src2 imm8)
  Write_XMM ((d.context.rex_r4 ++ d.context.rex_r3) ++ d.reg) result
    (Logic.or d.context.vex_prefix_present d.context.evex_prefix_present)

/-- `palignr`'s prefix check: no `F2`/`F3`. -/
def palignrBad (c : Instruction_Context) : Bool := Logic.not (IsaEq.eq c.rep_prefix (0 : Int))
/-- `pblendw`'s prefix check: no `F2`/`F3`, and the `66`. -/
def pblendwBad (c : Instruction_Context) : Bool :=
  Logic.not (Logic.and (IsaEq.eq c.rep_prefix (0 : Int)) c.osz_prefix_present)

theorem palignr_form_rr (d : Decode) :
    Form.PALIGNR_XMMdq_XMMdq_IMMb d = sseImmRR palignrBad Instr_PALIGNR_lanes 8 d := rfl
theorem palignr_form_mem (d : Decode) :
    Form.PALIGNR_XMMdq_MEMdq_IMMb d = sseImmMem palignrBad Instr_PALIGNR_lanes 8 d := rfl
theorem pblendw_form_rr (d : Decode) :
    Form.PBLENDW_XMMdq_XMMdq_IMMb d = sseImmRR pblendwBad Instr_BLEND_lanes 16 d := rfl
theorem pblendw_form_mem (d : Decode) :
    Form.PBLENDW_XMMdq_MEMdq_IMMb d = sseImmMem pblendwBad Instr_BLEND_lanes 16 d := rfl

/-- The spec's register form of `op xmm, xmm, imm8`, once the prefix check passes. -/
theorem sseImmRR_run (bad : Instruction_Context → Bool) (lanes : Int → Int → Bits → Bits → Bits → M Bits) (es : Int)
    (f : BitVec 128 → BitVec 128 → BitVec 8 → BitVec 128)
    (hl : ∀ σ x y imm, (lanes es 128 ⟨128, x⟩ ⟨128, y⟩ ⟨8, imm⟩).run σ = .ok (⟨128, f x y imm⟩, σ))
    (d s : RegMm) (hd : d.num < 16) (hs : s.num < 16) (σ : St) (h : Inv σ) (pc : BitVec 64)
    (e : Enc) (hrep0 : e.fields.rep = none) (hbad : bad (e.decode pc σ.ds).context = false)
    (hrm : e.fields.modrm = some (3, d.num % 8, s.num % 8)) (hR : e.fields.rexR = d.num / 8)
    (hB : e.fields.rexB = s.num / 8) (x : BitVec 8)
    (hfetch : (Mem_Fetch ⟨64, pc + BitVec.ofNat 64 e.ipOffset⟩ 8).run (resetStep σ) = .ok (⟨8, x⟩, resetStep σ)) :
    (step (sseImmRR bad lanes es (e.decode pc σ.ds))).run σ =
      .ok ((), xmmPost d (f ((σ.zmm d.fin).setWidth 128) ((σ.zmm s.fin).setWidth 128) x)
        σ (pc + BitVec.ofNat 64 e.ipOffset + 1#64)) := by
  have hdr : (e.decode pc σ.ds).context.rex_r4 ++ (e.decode pc σ.ds).context.rex_r3 ++ (e.decode pc σ.ds).reg =
      xidx d.num := by
    simp only [Enc.decode, Enc.context, hrm, hR, Option.getD_some, xidx]
  have hsr : Calculate_RM (e.decode pc σ.ds).mod (e.decode pc σ.ds).rm (e.decode pc σ.ds).context = xidx s.num := by
    simp only [Enc.decode, hrm, Option.getD_some]
    exact Calculate_RM_reg _ s.num hs (by simp only [Enc.context, hB]) rfl rfl
  have hrep : (e.decode pc σ.ds).context.rep_prefix = 0 := by
    simp only [Enc.decode, Enc.context, Fields.repByte, hrep0]
  have hlock : (e.decode pc σ.ds).context.lock_prefix_present = false := rfl
  have hvex : (e.decode pc σ.ds).context.vex_prefix_present = false := rfl
  have hevex : (e.decode pc σ.ds).context.evex_prefix_present = false := rfl
  have hip : (e.decode pc σ.ds).ip = ⟨64, pc + BitVec.ofNat 64 e.ipOffset⟩ := rfl
  have hip1 : (⟨64, pc + BitVec.ofNat 64 e.ipOffset⟩ : Bits) + (1 : Int) =
      ⟨64, pc + BitVec.ofNat 64 e.ipOffset + 1#64⟩ := rfl
  have hτ := Inv_resetStep σ h
  obtain ⟨c9, c2, c3⟩ := sse_conds _ hτ (e.decode pc σ.ds).context
  simp only [step, sseImmRR, hdr, hsr, hip, hip1]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl]
  simp only [Read_XMM_run _ hτ d hd, Read_XMM_run _ hτ s hs, Outcome.bind, hfetch, hbad, Bool.false_eq_true,
    ite_false, cond_REP_Not0, hrep, bne_self_eq_false]
  simp only [run_bind, run_pure, Outcome.bind, cond_LockPrefix_run, hlock, c9, c2, c3, Bool.false_eq_true, ite_false,
    run_Next_IP_write, hl, hvex, hevex, Logic.or_bool, Bool.or_false]
  rw [show ({ resetStep σ with nextIp := pc + BitVec.ofNat 64 e.ipOffset + 1#64 } : St) =
    popStart σ (pc + BitVec.ofNat 64 e.ipOffset + 1#64) from rfl,
    Write_XMM_run _ (popStart_inv σ _ h) d hd]
  simp only [Outcome.bind, run_Branch_Taken]
  rfl

/-- What `encode` gives for `op xmm, xmm, imm8` (`66 0F 3A op /r ib`). -/
theorem encode_sseImm_rr (rr mem : FormName)
    (hrr : rr = .PALIGNR_XMMdq_XMMdq_IMMb ∧ mem = .PALIGNR_XMMdq_MEMdq_IMMb ∨
      rr = .PBLENDW_XMMdq_XMMdq_IMMb ∧ mem = .PBLENDW_XMMdq_MEMdq_IMMb ∨
      rr = .PSHUFD_XMMdq_XMMdq_IMMb ∧ mem = .PSHUFD_XMMdq_MEMdq_IMMb)
    (i : Instr) (d s : RegMm) (c : ConstExpr) (choice : Nat) (val : Val) (e : Enc)
    (hrows : rows i val = sseImmRows rr mem val .W128 (.avx (.xmm d)) (.avx (.xmm s)) c)
    (he : encode i choice val = some e) :
    ∃ v, val c = some v ∧ d.num < 16 ∧ s.num < 16 ∧ e.form = rr ∧
      e.fields.modrm = some (3, d.num % 8, s.num % 8) ∧ e.fields.rexR = d.num / 8 ∧ e.fields.rexB = s.num / 8 ∧
      e.fields.osz = true ∧ e.bytes.drop e.ipOffset = leBytes 1 (v.toInt % 256).toNat ∧
      e.bytes.length ≤ 15 ∧ e.ipOffset ≤ e.bytes.length := by
  obtain ⟨r, hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  rw [hrows] at hr
  simp only [sseImmRows] at hr
  cases hv : val c with
  | none => simp [hv] at hr
  | some v =>
  simp only [hv] at hr
  by_cases hd : d.num < 16 <;> by_cases hs : s.num < 16 <;> by_cases hr8 : -128 ≤ v.toInt ∧ v.toInt < 256 <;>
    simp only [hd, hs, hr8, and_self, and_false, false_and, ite_true, ite_false, Option.toList, List.map_cons,
      List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
  subst hr
  refine ⟨v, rfl, hd, hs, ?_⟩
  rcases hrr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  · simp [Row.encode, row0, formRow, FormName.opcodeBytes, FormName.digits, FormEncoding.sizeFor,
      form_encoding, escOf, Place.apply, Fields.finish, Fields.rex?, List.foldlM] at hm
    subst hm
    simp (config := {decide := true}) [leBytes]
    have hL : (if 8 ≤ d.num ∨ 8 ≤ s.num then some (64 + 4 * UInt8.ofNat (d.num / 8) + UInt8.ofNat (s.num / 8))
      else none).toList.length ≤ 1 := by split <;> simp
    generalize (if 8 ≤ d.num ∨ 8 ≤ s.num then some (64 + 4 * UInt8.ofNat (d.num / 8) + UInt8.ofNat (s.num / 8))
      else none).toList = L at hL ⊢
    omega

theorem palignr_rr_matches (d s : RegMm) (c : ConstExpr) :
    MatchesSDM (.avx .W64 .W128 (.palignr (.avx (.xmm d)) (.avx (.xmm s)) c)) := by
  refine matches_of_step _ fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ => ⟨?_⟩
  obtain ⟨v, hv, hd, hs, hf, hrm, hR, hB, -, hdrop, h15, hle⟩ :=
    encode_sseImm_rr _ _ (Or.inl ⟨rfl, rfl⟩) _ d s c choice _ e rfl he
  have hrep0 : e.fields.rep = none := by rw [encode_rep he, hf]; rfl
  have hbad : palignrBad (e.decode p.lower.toBitVec σ.ds).context = false := by
    simp only [palignrBad, Enc.decode, Enc.context, Fields.repByte, hrep0, Logic.not_bool, IsaEq.eq_decide,
      decide_true, Bool.not_true]
  have hp' : Placed e p (resetStep σ) := ⟨hplaced.1, hplaced.2, hplaced.3⟩
  obtain ⟨hfe, hup⟩ := fetch_imm e p _ (Inv_resetStep σ hinv) hp' hrel.pc _ 1 8 hdrop (by simp [leBytes]) rfl h15 hle
  have hstep := sseImmRR_run palignrBad Instr_PALIGNR_lanes 8 (fun x y imm => x.alignBytes y imm)
    Instr_PALIGNR_run d s hd hs σ hinv _ e hrep0 hbad hrm hR hB _ hfe
  have hxd : (σ.zmm d.fin).setWidth 128 = s₀.zmms.get (.xmm d) := by rw [RegZmms.get_xmm, hrel.zmm]
  have hxs : (σ.zmm s.fin).setWidth 128 = s₀.zmms.get (.xmm s) := by rw [RegZmms.get_xmm, hrel.zmm]
  rw [imm8_take, ← hup, hxd, hxs] at hstep
  generalize hw : (s₀.zmms.get (.xmm d)).alignBytes (s₀.zmms.get (.xmm s)) (v.toBitVec.take 8) = w at hstep
  have hr := xmm_rel d w s₀ σ p.upper _ hinv hrel
  have hrun : Sdm.runAt e p.lower.toBitVec σ = .ok ((), xmmPost d w σ p.upper.toBitVec) := by
    simp only [Sdm.runAt, hf]; exact hstep
  refine ⟨false, fun _ => _, fun _ => _, ?_, fun _ => ⟨hr.1, rfl, hr.2⟩, fun post => ?_⟩
  · rw [hrun]; exact Outcome.picks_ok false fun _ => ((), xmmPost d w σ p.upper.toBitVec)
  · rw [interp_palignr_rr (hv := hv), hw] <;> exact Iff.rfl

/-- What `op xmm, m128, imm8` does after the read. -/
def sseImmMemTail (lanes : Int → Int → Bits → Bits → Bits → M Bits) (es : Int) (d : RegMm) (nip : BitVec 64)
    (a imm v : Bits) : M Unit := do
  Next_IP_write ⟨64, nip⟩
  let r ← lanes es 128 a v imm
  Write_XMM (xidx d.num) r false
  unless (← Branch_Taken) do RIP_write (← Next_IP)

/-- The spec's memory form of `op xmm, m128, imm8`, up to the memory read. -/
theorem sseImmMem_step (bad : Instruction_Context → Bool) (lanes : Int → Int → Bits → Bits → Bits → M Bits) (es : Int)
    (d : RegMm) (hd : d.num < 16) (σ : St) (h : Inv σ) (pc : BitVec 64) (e : Enc) (hrep0 : e.fields.rep = none)
    (hbad : bad (e.decodeA pc σ.ds).context = false) (md rm : Nat)
    (hmodrm : e.fields.modrm = some (md, d.num % 8, rm)) (hR : e.fields.rexR = d.num / 8)
    {aw : Width} (haw : AddrW aw) (hasz : e.fields.asz = (aw == .W32)) (addr nip upper : BitVec 64) {u : Bool}
    (hEA : EAIsNA (resetStep σ) 1 aw (e.decodeA pc σ.ds).context md rm (pc + BitVec.ofNat 64 e.ipOffset) nip upper addr u)
    (hup : nip + 1#64 = upper) (x : BitVec 8)
    (hfetch : (Mem_Fetch ⟨64, nip⟩ 8).run (resetStep σ) = .ok (⟨8, x⟩, resetStep σ)) :
    ∃ seg : Segment, NullData seg ∧
      (step (sseImmMem bad lanes es (e.decodeA pc σ.ds))).run σ =
        ((Logical_Mem_Read seg ⟨64, addr⟩ 128 .Memory_Read .Explicitly_Aligned).run (resetStep σ)).bind fun r =>
          (sseImmMemTail lanes es d upper ⟨128, (σ.zmm d.fin).setWidth 128⟩ ⟨8, x⟩ r.1).run r.2 := by
  obtain ⟨ea, seg, rr, hE, hseg, hH⟩ := hEA
  refine ⟨seg, hseg, ?_⟩
  have hd_as : (e.decodeA pc σ.ds).address_size = aw.bits := e.addressSize_eq haw hasz
  have hd_mod : (e.decodeA pc σ.ds).mod = Isa.bv 2 md := by simp only [Enc.decodeA, Enc.decode, hmodrm, Option.getD_some]
  have hd_rm : (e.decodeA pc σ.ds).rm = Isa.bv 3 rm := by simp only [Enc.decodeA, Enc.decode, hmodrm, Option.getD_some]
  have hd_ip : (e.decodeA pc σ.ds).ip = ⟨64, pc + BitVec.ofNat 64 e.ipOffset⟩ := rfl
  have hdr : (e.decodeA pc σ.ds).context.rex_r4 ++ (e.decodeA pc σ.ds).context.rex_r3 ++ (e.decodeA pc σ.ds).reg =
      xidx d.num := by
    simp only [Enc.decodeA, Enc.contextA, Enc.decode, Enc.context, hmodrm, hR, Option.getD_some, xidx]
  have hrep : (e.decodeA pc σ.ds).context.rep_prefix = 0 := by
    simp only [Enc.decodeA, Enc.contextA, Enc.decode, Enc.context, Fields.repByte, hrep0]
  have hlock : (e.decodeA pc σ.ds).context.lock_prefix_present = false := rfl
  have hvex : (e.decodeA pc σ.ds).context.vex_prefix_present = false := rfl
  have hevex : (e.decodeA pc σ.ds).context.evex_prefix_present = false := rfl
  have hip : (⟨64, nip⟩ : Bits) + (1 : Int) = ⟨64, upper⟩ := by rw [← hup]; rfl
  have hτ := Inv_resetStep σ h
  obtain ⟨c9, c2, c3⟩ := sse_conds _ hτ (e.decodeA pc σ.ds).context
  simp only [step, sseImmMem, hd_as, hd_mod, hd_rm, hd_ip, hdr]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl, hE]
  simp only [Outcome.bind, Read_XMM_run _ hτ d hd, hfetch, hip, hH, hbad, Bool.false_eq_true, ite_false,
    cond_REP_Not0, hrep, bne_self_eq_false]
  simp only [run_bind, run_pure, Outcome.bind, cond_LockPrefix_run, hlock, c9, c2, c3, Bool.false_eq_true, ite_false,
    hvex, hevex, Logic.or_bool, Bool.or_false, Outcome.bind_assoc, sseImmMemTail]
  rfl

theorem sseImmMemTail_run (lanes : Int → Int → Bits → Bits → Bits → M Bits) (es : Int)
    (f : BitVec 128 → BitVec 128 → BitVec 8 → BitVec 128)
    (hl : ∀ σ x y imm, (lanes es 128 ⟨128, x⟩ ⟨128, y⟩ ⟨8, imm⟩).run σ = .ok (⟨128, f x y imm⟩, σ))
    (d : RegMm) (hd : d.num < 16) (σ : St) (h : Inv σ) (nip : BitVec 64) (x v : BitVec 128) (imm : BitVec 8) :
    (sseImmMemTail lanes es d nip ⟨128, x⟩ ⟨8, imm⟩ ⟨128, v⟩).run (resetStep σ) =
      .ok ((), xmmPost d (f x v imm) σ nip) := by
  simp only [sseImmMemTail, run_bind, Outcome.bind, run_Next_IP_write, hl]
  rw [show ({ resetStep σ with nextIp := nip } : St) = popStart σ nip from rfl, Write_XMM_run _ (popStart_inv σ _ h) d hd]
  simp only [Outcome.bind, run_Branch_Taken]
  rfl

/-- What `encode` gives for `op xmm, m128, imm8` (`66 0F 3A op /r ib`). -/
theorem encode_sseImm_mA {aw : Width} (haw : AddrW aw) {w : AvxWidth} (op : AvxOperation w) (hv : op.vex = false)
    (mm : Option AddrExpr) (h32 : ∀ val, rows (.avx .W32 w op) val = rows32 mm (rows (.avx .W64 w op) val))
    (rr mem : FormName)
    (hrr : rr = .PALIGNR_XMMdq_XMMdq_IMMb ∧ mem = .PALIGNR_XMMdq_MEMdq_IMMb ∨
      rr = .PBLENDW_XMMdq_XMMdq_IMMb ∧ mem = .PBLENDW_XMMdq_MEMdq_IMMb ∨
      rr = .PSHUFD_XMMdq_XMMdq_IMMb ∧ mem = .PSHUFD_XMMdq_MEMdq_IMMb)
    (d : RegMm) (m : AddrExpr) (c : ConstExpr) (choice : Nat) (val : Val) (e : Enc)
    (hrows : ∀ val, rows (.avx .W64 w op) val = sseImmRows rr mem val .W128 (.avx (.xmm d)) (.mem m) c)
    (he : encode (.avx aw w op) choice val = some e) :
    ∃ v, val c = some v ∧ d.num < 16 ∧ e.form = mem ∧ e.fields.osz = true ∧ e.fields.asz = (aw == .W32) ∧
    ∃ wide md rm b x tail, memFields val wide m = some (md, rm, b, x, tail) ∧
      e.fields.modrm = some (md, d.num % 8, rm) ∧ e.fields.rexR = d.num / 8 ∧ e.fields.rexB = b ∧
      e.fields.rexX = x ∧ ∃ pre : List UInt8, pre.length = e.ipOffset ∧
      e.bytes = pre ++ tail ++ leBytes 1 (v.toInt % 256).toNat ∧ e.bytes.length ≤ 15 := by
  obtain ⟨r₁, hr₁, wide, hm⟩ := mem_encodings (mem_of_encode he)
  obtain ⟨r, hr, rfl⟩ := avx_rowsA haw op hv mm val (h32 val) r₁ hr₁
  generalize (aw == .W32) = a at hm ⊢
  rw [hrows] at hr
  simp only [sseImmRows] at hr
  cases hv : val c with
  | none => simp [hv] at hr
  | some v =>
  simp only [hv] at hr
  by_cases hd : d.num < 16 <;> by_cases hr8 : -128 ≤ v.toInt ∧ v.toInt < 256 <;>
    simp only [hd, hr8, and_self, and_false, false_and, ite_true, ite_false, Option.toList, List.map_cons,
      List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
  subst hr
  have hosz : ((row0 mem [.reg d.num false false, .rmMem m, .imm (leBytes 1 (v.toInt % 256).toNat)]).withAsz a).base =
      { opcode := mem.opcodeBytes, osz := true, rexW := false, asz := a } := by
    rcases hrr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  obtain ⟨hform, -, -, md, rm, b, x, tail, hmf, hfl, pre, hpre, hb, h15⟩ :=
    encode_mem_rowA val wide _ _ _ _ a hosz (FormName.opcodeBytes_length _) (.reg d.num false false) trivial m
      (leBytes 1 (v.toInt % 256).toNat) (by cases a <;> simp [leBytes])
      (Or.inr (by rcases hrr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp [Row.withAsz, row0, formRow, FormName.digits, form_encoding])) e hm
  exact ⟨v, rfl, hd, hform, by simp [hfl], by simp [hfl], wide, md, rm, b, x, tail, hmf, by simp [hfl, Place.regBits],
    by simp [hfl, Place.regBits], by simp [hfl], by simp [hfl], pre, hpre, hb, h15⟩

theorem palignr_rm_matches {aw : Width} (haw : AddrW aw) (d : RegMm) (m : AddrExpr) (c : ConstExpr) :
    MatchesSDM (.avx aw .W128 (.palignr (.avx (.xmm d)) (.mem m) c)) := by
  refine matches_of_faultA _ fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ => ⟨?_⟩
  obtain ⟨v, hv, hd, hform, -, hasz, wide, md, rm, b, x, tail, hm, hrm, hR, hB, hX, pre, hpre, hbytes, h15⟩ :=
    encode_sseImm_mA haw _ rfl _ (fun _ => rfl) _ _ (Or.inl ⟨rfl, rfl⟩) d m c choice _ e (fun _ => rfl) he
  have hrep0 : e.fields.rep = none := by rw [encode_rep he, hform]; rfl
  have hbad : palignrBad (e.decodeA p.lower.toBitVec σ.ds).context = false := by
    simp only [palignrBad, Enc.decodeA, Enc.contextA, Enc.decode, Enc.context, Fields.repByte, hrep0, Logic.not_bool, IsaEq.eq_decide,
      decide_true, Bool.not_true]
  obtain ⟨dp, hdp, hEA⟩ := ea_mem_atNA σ hinv e p hplaced hrel _ wide 1 m md rm b x tail
    (by rw [memFieldsN_one]; exact hm) hB hX aw haw pre _ hbytes h15
  rw [hpre] at hEA
  have hp' : Placed e p (resetStep σ) := ⟨hplaced.1, hplaced.2, hplaced.3⟩
  obtain ⟨hfe, hup⟩ := fetch_tail e p _ (Inv_resetStep σ hinv) hp' hrel.pc (pre ++ tail) _ 1 8 hbytes
    (by simp [leBytes]) rfl h15
  rw [List.length_append, hpre] at hfe hup
  obtain ⟨seg, hseg, hstep⟩ := sseImmMem_step palignrBad Instr_PALIGNR_lanes 8 d hd σ hinv p.lower.toBitVec e hrep0
    hbad md rm hrm hR haw hasz _ _ _ hEA hup.symm _ hfe
  rw [imm8_take] at hstep
  generalize hA : memAddrA aw s₀.regs.get64 p.upper.toBitVec m dp = A at hstep
  have hx : (σ.zmm d.fin).setWidth 128 = s₀.zmms.get (.xmm d) := by rw [RegZmms.get_xmm, hrel.zmm]
  rw [hx] at hstep
  have hrun : Sdm.runAtA e p.lower.toBitVec σ =
      ((Logical_Mem_Read seg ⟨64, A⟩ 128 .Memory_Read .Explicitly_Aligned).run (resetStep σ)).bind fun r =>
        (sseImmMemTail Instr_PALIGNR_lanes 8 d p.upper.toBitVec ⟨128, s₀.zmms.get (.xmm d)⟩
          ⟨8, v.toBitVec.take 8⟩ r.1).run r.2 := by
    simp only [Sdm.runAtA, hform]; exact hstep
  have hK := interp_palignr_rm aw d m c s₀ p dp hdp hv
  rw [hA] at hK
  have hfault : ∀ P, ¬ (A.toNat % 16 = 0 ∧ ∃ i, Mem.loadInt s₀.dmem A 16 = some i) →
      ¬ (Sdm.runAtA e p.lower.toBitVec σ).All P := fun P hQ => by
    rw [hrun, Outcome.All_bind]
    exact Logical_Mem_Read_fault16 ⟨s₀, p.lower⟩ _ (Inv_resetStep σ hinv) (Rel_resetStep _ σ hrel) seg hseg A _ hQ
  cases hl : Mem.loadInt s₀.dmem A 16 with
  | none =>
    refine ⟨False, false, fun _ => σ, fun _ => ⟨s₀, p.upper⟩, fun post => ?_, fun _ P => hfault P ?_, fun h => h.elim⟩
    · rw [hK]; simp [hl]
    · simp [hl]
  | some i =>
    generalize hw : (s₀.zmms.get (.xmm d)).alignBytes (BitVec.ofInt 128 i) (v.toBitVec.take 8) = w
    have hr := xmm_rel d w s₀ σ p.upper _ hinv hrel
    refine ⟨A.toNat % 16 = 0, false, fun _ => xmmPost d w σ p.upper.toBitVec,
      fun _ => ⟨s₀.setAvxLegacyReg (.xmm d) w, p.upper⟩, fun post => ?_, fun hQ P => hfault P ?_,
      fun hal => ⟨fun P => ?_, fun _ => ⟨hr.1, rfl, hr.2⟩⟩⟩
    · rw [hK]
      simp only [hl, Option.some.injEq, exists_eq_left', Pick.all]
      rw [hw]; rfl
    · simp [hQ]
    · have hdet := (Logical_Mem_Read_det16 ⟨s₀, p.lower⟩ _ (Inv_resetStep σ hinv) (Rel_resetStep _ σ hrel) seg hseg A
        hal i hl).bind_det (f := fun r => (sseImmMemTail Instr_PALIGNR_lanes 8 d p.upper.toBitVec
          ⟨128, s₀.zmms.get (.xmm d)⟩ ⟨8, v.toBitVec.take 8⟩ r.1).run r.2)
        (b := ((), xmmPost d w σ p.upper.toBitVec))
        (by rw [sseImmMemTail_run _ _ (fun x y imm => x.alignBytes y imm) Instr_PALIGNR_run d hd σ hinv, hw]; rfl)
      rw [hrun]
      exact hdet.all P

theorem interp_pblendw_rr [Labels] (d s : RegMm) (c : ConstExpr) (st : MachineData) (p : Std.Rco Int64)
    {v : Int64} (hv : c.value p = some v) (post : MachineState → Prop) :
    (Kraken.run (.avx .W64 .W128 (.pblendw (.avx (.xmm d)) (.avx (.xmm s)) c)) st p).All post ↔
      post ⟨st.setAvxLegacyReg (.xmm d)
        ((st.zmms.get (.xmm d)).blendWords (st.zmms.get (.xmm s)) (v.toBitVec.take 8)), p.upper⟩ := by
  rw [← interp!_of_value hv]; exact Iff.rfl

theorem interp_pblendw_rm [Labels] (aw : Width) (d : RegMm) (m : AddrExpr) (c : ConstExpr) (st : MachineData) (p : Std.Rco Int64) (dp : Int64)
    (hd : m.disp.value p = some dp) {v : Int64} (hv : c.value p = some v) (post : MachineState → Prop) :
    (Kraken.run (.avx aw .W128 (.pblendw (.avx (.xmm d)) (.mem m) c)) st p).All post ↔
      (memAddrA aw st.regs.get64 p.upper.toBitVec m dp).toNat % 16 = 0 ∧
      ∃ i, Mem.loadInt st.dmem (memAddrA aw st.regs.get64 p.upper.toBitVec m dp) 16 = some i ∧
      post ⟨st.setAvxLegacyReg (.xmm d)
          ((st.zmms.get (.xmm d)).blendWords (BitVec.ofInt 128 i) (v.toBitVec.take 8)), p.upper⟩ := by
  rw [← interp!_of_value hv]
  simp only [Kraken.run, Instr.interp, AvxOperation.interp, AvxRegOrMem.interp, Effects.All]
  simp only [interp_addrA hd, zeroExtend_memAddr, MachineData.loadAvx, isAligned]
  by_cases hal : (memAddrA aw st.regs.get64 p.upper.toBitVec m dp).toNat % 16 = 0
  · simp only [hal, show AvxWidth.W128.bytes = 16 from rfl, beq_self_eq_true, Bool.not_true, Bool.and_false,
      Bool.false_eq_true, ite_false, true_and]
    rw [Effects.All_require_read_access]
    cases Mem.loadInt st.dmem (memAddrA aw st.regs.get64 p.upper.toBitVec m dp) 16 with
    | none => simp [Effects.All]
    | some i => simp only [Option.some.injEq, exists_eq_left']; exact Iff.rfl
  · simp_all [Effects.All]

theorem pblendw_rr_matches (d s : RegMm) (c : ConstExpr) :
    MatchesSDM (.avx .W64 .W128 (.pblendw (.avx (.xmm d)) (.avx (.xmm s)) c)) := by
  refine matches_of_step _ fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ => ⟨?_⟩
  obtain ⟨v, hv, hd, hs, hf, hrm, hR, hB, hosz, hdrop, h15, hle⟩ :=
    encode_sseImm_rr _ _ (Or.inr (Or.inl ⟨rfl, rfl⟩)) _ d s c choice _ e rfl he
  have hrep0 : e.fields.rep = none := by rw [encode_rep he, hf]; rfl
  have hbad : pblendwBad (e.decode p.lower.toBitVec σ.ds).context = false := by
    simp only [pblendwBad, Enc.decode, Enc.context, Fields.repByte, hrep0, hosz, Logic.not_bool, Logic.and_bool,
      IsaEq.eq_decide, decide_true, Bool.true_and, Bool.not_true]
  have hp' : Placed e p (resetStep σ) := ⟨hplaced.1, hplaced.2, hplaced.3⟩
  obtain ⟨hfe, hup⟩ := fetch_imm e p _ (Inv_resetStep σ hinv) hp' hrel.pc _ 1 8 hdrop (by simp [leBytes]) rfl h15 hle
  have hstep := sseImmRR_run pblendwBad Instr_BLEND_lanes 16 (fun x y imm => x.blendWords y imm)
    Instr_BLEND_run d s hd hs σ hinv _ e hrep0 hbad hrm hR hB _ hfe
  have hxd : (σ.zmm d.fin).setWidth 128 = s₀.zmms.get (.xmm d) := by rw [RegZmms.get_xmm, hrel.zmm]
  have hxs : (σ.zmm s.fin).setWidth 128 = s₀.zmms.get (.xmm s) := by rw [RegZmms.get_xmm, hrel.zmm]
  rw [imm8_take, ← hup, hxd, hxs] at hstep
  generalize hw : (s₀.zmms.get (.xmm d)).blendWords (s₀.zmms.get (.xmm s)) (v.toBitVec.take 8) = w at hstep
  have hr := xmm_rel d w s₀ σ p.upper _ hinv hrel
  have hrun : Sdm.runAt e p.lower.toBitVec σ = .ok ((), xmmPost d w σ p.upper.toBitVec) := by
    simp only [Sdm.runAt, hf]; exact hstep
  refine ⟨false, fun _ => _, fun _ => _, ?_, fun _ => ⟨hr.1, rfl, hr.2⟩, fun post => ?_⟩
  · rw [hrun]; exact Outcome.picks_ok false fun _ => ((), xmmPost d w σ p.upper.toBitVec)
  · rw [interp_pblendw_rr (hv := hv), hw] <;> exact Iff.rfl

theorem pblendw_rm_matches {aw : Width} (haw : AddrW aw) (d : RegMm) (m : AddrExpr) (c : ConstExpr) :
    MatchesSDM (.avx aw .W128 (.pblendw (.avx (.xmm d)) (.mem m) c)) := by
  refine matches_of_faultA _ fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ => ⟨?_⟩
  obtain ⟨v, hv, hd, hform, hosz, hasz, wide, md, rm, b, x, tail, hm, hrm, hR, hB, hX, pre, hpre, hbytes, h15⟩ :=
    encode_sseImm_mA haw _ rfl _ (fun _ => rfl) _ _ (Or.inr (Or.inl ⟨rfl, rfl⟩)) d m c choice _ e (fun _ => rfl) he
  have hrep0 : e.fields.rep = none := by rw [encode_rep he, hform]; rfl
  have hbad : pblendwBad (e.decodeA p.lower.toBitVec σ.ds).context = false := by
    simp only [pblendwBad, Enc.decodeA, Enc.contextA, Enc.decode, Enc.context, Fields.repByte, hrep0, hosz, Logic.not_bool, Logic.and_bool,
      IsaEq.eq_decide, decide_true, Bool.true_and, Bool.not_true]
  obtain ⟨dp, hdp, hEA⟩ := ea_mem_atNA σ hinv e p hplaced hrel _ wide 1 m md rm b x tail
    (by rw [memFieldsN_one]; exact hm) hB hX aw haw pre _ hbytes h15
  rw [hpre] at hEA
  have hp' : Placed e p (resetStep σ) := ⟨hplaced.1, hplaced.2, hplaced.3⟩
  obtain ⟨hfe, hup⟩ := fetch_tail e p _ (Inv_resetStep σ hinv) hp' hrel.pc (pre ++ tail) _ 1 8 hbytes
    (by simp [leBytes]) rfl h15
  rw [List.length_append, hpre] at hfe hup
  obtain ⟨seg, hseg, hstep⟩ := sseImmMem_step pblendwBad Instr_BLEND_lanes 16 d hd σ hinv p.lower.toBitVec e hrep0
    hbad md rm hrm hR haw hasz _ _ _ hEA hup.symm _ hfe
  rw [imm8_take] at hstep
  generalize hA : memAddrA aw s₀.regs.get64 p.upper.toBitVec m dp = A at hstep
  have hx : (σ.zmm d.fin).setWidth 128 = s₀.zmms.get (.xmm d) := by rw [RegZmms.get_xmm, hrel.zmm]
  rw [hx] at hstep
  have hrun : Sdm.runAtA e p.lower.toBitVec σ =
      ((Logical_Mem_Read seg ⟨64, A⟩ 128 .Memory_Read .Explicitly_Aligned).run (resetStep σ)).bind fun r =>
        (sseImmMemTail Instr_BLEND_lanes 16 d p.upper.toBitVec ⟨128, s₀.zmms.get (.xmm d)⟩
          ⟨8, v.toBitVec.take 8⟩ r.1).run r.2 := by
    simp only [Sdm.runAtA, hform]; exact hstep
  have hK := interp_pblendw_rm aw d m c s₀ p dp hdp hv
  rw [hA] at hK
  have hfault : ∀ P, ¬ (A.toNat % 16 = 0 ∧ ∃ i, Mem.loadInt s₀.dmem A 16 = some i) →
      ¬ (Sdm.runAtA e p.lower.toBitVec σ).All P := fun P hQ => by
    rw [hrun, Outcome.All_bind]
    exact Logical_Mem_Read_fault16 ⟨s₀, p.lower⟩ _ (Inv_resetStep σ hinv) (Rel_resetStep _ σ hrel) seg hseg A _ hQ
  cases hl : Mem.loadInt s₀.dmem A 16 with
  | none =>
    refine ⟨False, false, fun _ => σ, fun _ => ⟨s₀, p.upper⟩, fun post => ?_, fun _ P => hfault P ?_, fun h => h.elim⟩
    · rw [hK]; simp [hl]
    · simp [hl]
  | some i =>
    generalize hw : (s₀.zmms.get (.xmm d)).blendWords (BitVec.ofInt 128 i) (v.toBitVec.take 8) = w
    have hr := xmm_rel d w s₀ σ p.upper _ hinv hrel
    refine ⟨A.toNat % 16 = 0, false, fun _ => xmmPost d w σ p.upper.toBitVec,
      fun _ => ⟨s₀.setAvxLegacyReg (.xmm d) w, p.upper⟩, fun post => ?_, fun hQ P => hfault P ?_,
      fun hal => ⟨fun P => ?_, fun _ => ⟨hr.1, rfl, hr.2⟩⟩⟩
    · rw [hK]
      simp only [hl, Option.some.injEq, exists_eq_left', Pick.all]
      rw [hw]; rfl
    · simp [hQ]
    · have hdet := (Logical_Mem_Read_det16 ⟨s₀, p.lower⟩ _ (Inv_resetStep σ hinv) (Rel_resetStep _ σ hrel) seg hseg A
        hal i hl).bind_det (f := fun r => (sseImmMemTail Instr_BLEND_lanes 16 d p.upper.toBitVec
          ⟨128, s₀.zmms.get (.xmm d)⟩ ⟨8, v.toBitVec.take 8⟩ r.1).run r.2)
        (b := ((), xmmPost d w σ p.upper.toBitVec))
        (by rw [sseImmMemTail_run _ _ (fun x y imm => x.blendWords y imm) Instr_BLEND_run d hd σ hinv, hw]; rfl)
      rw [hrun]
      exact hdet.all P

/-- Every row of `op xmm, src, imm8` is like the one with immediate 0: the encoding's length does not
depend on the immediate's value. -/
theorem sseImm_placeable (rr mem : FormName) (i : Instr) (d : RegMm) (src : AvxRegOrMem .W128) (c : ConstExpr)
    (q : Place) (form : FormName)
    (hrows : ∀ val, rows i val = sseImmRows rr mem val .W128 (.avx (.xmm d)) src c)
    (hsrc : ∀ val r, r ∈ sseImmRows rr mem val .W128 (.avx (.xmm d)) src c →
      ∃ ib : List UInt8, ib.length = 1 ∧ r = row0 form [.reg d.num false false, q, .imm ib]) :
    Placeable i :=
  placeable_of_row i (row0 form [.reg d.num false false, q, .imm (leBytes 1 0)]) fun val hp => by
    obtain ⟨r, hr, hs⟩ := exists_row i val hp
    refine ⟨r, hr, ?_, hs⟩
    rw [hrows] at hr
    obtain ⟨ib, hib, rfl⟩ := hsrc val r hr
    exact ⟨rfl, rfl, rfl, Places.Like.append_left (.cons (.inl rfl) (.cons (.inl rfl)
      (.cons (.inr ⟨_, _, rfl, rfl, by rw [hib]; rfl⟩) .nil))) _⟩

theorem sseImm_rows_rr (rr mem : FormName) (val : Val) (d s : RegMm) (c : ConstExpr) (r : Row)
    (hr : r ∈ sseImmRows rr mem val .W128 (.avx (.xmm d)) (.avx (.xmm s)) c) :
    ∃ ib : List UInt8, ib.length = 1 ∧ r = row0 rr [.reg d.num false false, .rmReg s.num false false, .imm ib] := by
  simp only [sseImmRows] at hr
  split at hr
  · split at hr
    · by_cases hs : s.num < 16 <;> simp [hs, Option.toList] at hr
      exact ⟨_, by simp [leBytes], hr⟩
    · exact absurd hr List.not_mem_nil
  · exact absurd hr List.not_mem_nil

theorem sseImm_rows_m (rr mem : FormName) (val : Val) (d : RegMm) (m : AddrExpr) (c : ConstExpr) (r : Row)
    (hr : r ∈ sseImmRows rr mem val .W128 (.avx (.xmm d)) (.mem m) c) :
    ∃ ib : List UInt8, ib.length = 1 ∧ r = row0 mem [.reg d.num false false, .rmMem m, .imm ib] := by
  simp only [sseImmRows] at hr
  split at hr
  · split at hr
    · simp [Option.toList] at hr
      exact ⟨_, by simp [leBytes], hr⟩
    · exact absurd hr List.not_mem_nil
  · exact absurd hr List.not_mem_nil

theorem palignr_rr_placeable (d s : RegMm) (c : ConstExpr) :
    Placeable (.avx .W64 .W128 (.palignr (.avx (.xmm d)) (.avx (.xmm s)) c)) :=
  sseImm_placeable .PALIGNR_XMMdq_XMMdq_IMMb .PALIGNR_XMMdq_MEMdq_IMMb _ d _ c _ _ (fun _ => rfl)
    (sseImm_rows_rr _ .PALIGNR_XMMdq_MEMdq_IMMb · d s c)

theorem palignr_rm_placeable (d : RegMm) (m : AddrExpr) (c : ConstExpr) :
    Placeable (.avx .W64 .W128 (.palignr (.avx (.xmm d)) (.mem m) c)) :=
  sseImm_placeable .PALIGNR_XMMdq_XMMdq_IMMb .PALIGNR_XMMdq_MEMdq_IMMb _ d _ c _ _ (fun _ => rfl)
    (sseImm_rows_m .PALIGNR_XMMdq_XMMdq_IMMb _ · d m c)

theorem pblendw_rr_placeable (d s : RegMm) (c : ConstExpr) :
    Placeable (.avx .W64 .W128 (.pblendw (.avx (.xmm d)) (.avx (.xmm s)) c)) :=
  sseImm_placeable .PBLENDW_XMMdq_XMMdq_IMMb .PBLENDW_XMMdq_MEMdq_IMMb _ d _ c _ _ (fun _ => rfl)
    (sseImm_rows_rr _ .PBLENDW_XMMdq_MEMdq_IMMb · d s c)

theorem pblendw_rm_placeable (d : RegMm) (m : AddrExpr) (c : ConstExpr) :
    Placeable (.avx .W64 .W128 (.pblendw (.avx (.xmm d)) (.mem m) c)) :=
  sseImm_placeable .PBLENDW_XMMdq_XMMdq_IMMb .PBLENDW_XMMdq_MEMdq_IMMb _ d _ c _ _ (fun _ => rfl)
    (sseImm_rows_m .PBLENDW_XMMdq_XMMdq_IMMb _ · d m c)

/-- `sseImm_placeable` at a 32-bit address size, for a memory operand `m` in scope there: the rows are
those at 64 bits with a `67` (`rows32`), each like the one with immediate 0. -/
theorem sseImm_placeable32 (rr mem : FormName) {w : AvxWidth} (op : AvxOperation w) (d : RegMm) (m : AddrExpr)
    (c : ConstExpr) (hm : m.inScope32 = true)
    (hrows : ∀ val, rows (.avx .W32 w op) val = rows32 (some m) (sseImmRows rr mem val .W128 (.avx (.xmm d)) (.mem m) c)) :
    Placeable (.avx .W32 w op) :=
  placeable_of_row _ ((row0 mem [.reg d.num false false, .rmMem m, .imm (leBytes 1 0)]).withAsz true) fun val hp => by
    obtain ⟨r, hr, hs⟩ := exists_row _ val hp
    refine ⟨r, hr, ?_, hs⟩
    rw [hrows] at hr; unfold rows32 at hr
    simp only [show memInScope32 (some m) = true from hm, ↓reduceIte] at hr
    obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
    obtain ⟨ib, hib, rfl⟩ := sseImm_rows_m rr mem val d m c r' hr'
    exact ⟨rfl, rfl, rfl, Places.Like.append_left (.cons (.inl rfl) (.cons (.inl rfl)
      (.cons (.inr ⟨_, _, rfl, rfl, by rw [hib]; rfl⟩) .nil))) _⟩

/-- Every `palignr` at a 32-bit address size: from a memory operand in scope there
(`AddrExpr.inScope32`) into `xmm0`..`xmm15`, the 64-bit row with a `67`; otherwise no rows. -/
theorem palignr32_proved (c : ConstExpr) {v : AvxWidth} (dst : AvxDst v) (src : AvxRegOrMem v) :
    MatchesSDM (.avx .W32 v (.palignr dst src c)) ∧ Placeable (.avx .W32 v (.palignr dst src c)) :=
  sse32_proved (fun dst src => .palignr dst src c) (fun _ _ _ => rfl)
    (fun {v'} _ _ _ hv => by cases v' <;> first | exact absurd rfl hv | rfl)
    (fun d m hs => ⟨palignr_rm_matches (.inl rfl) d m c,
      sseImm_placeable32 .PALIGNR_XMMdq_XMMdq_IMMb .PALIGNR_XMMdq_MEMdq_IMMb _ d m c hs fun _ => rfl⟩)
    (fun _ _ _ => avx32_no_rows _ _ (fun _ => rfl) fun _ => rfl) dst src

/-- Every `pblendw` at a 32-bit address size, as `palignr32_proved`. -/
theorem pblendw32_proved (c : ConstExpr) {v : AvxWidth} (dst : AvxDst v) (src : AvxRegOrMem v) :
    MatchesSDM (.avx .W32 v (.pblendw dst src c)) ∧ Placeable (.avx .W32 v (.pblendw dst src c)) :=
  sse32_proved (fun dst src => .pblendw dst src c) (fun _ _ _ => rfl)
    (fun {v'} _ _ _ hv => by cases v' <;> first | exact absurd rfl hv | rfl)
    (fun d m hs => ⟨pblendw_rm_matches (.inl rfl) d m c,
      sseImm_placeable32 .PBLENDW_XMMdq_XMMdq_IMMb .PBLENDW_XMMdq_MEMdq_IMMb _ d m c hs fun _ => rfl⟩)
    (fun _ _ _ => avx32_no_rows _ _ (fun _ => rfl) fun _ => rfl) dst src

end KrakenSDM.Spec
